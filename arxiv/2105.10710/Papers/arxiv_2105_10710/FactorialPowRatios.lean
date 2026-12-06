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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Factorial-Power Ratio Monotonicity (Theorem 3.2(iii))

This file formalizes the sequence `f(x) = x^(x + 1) / ((x - 1)!)^(1/(x - 1))` (`f(0) = 1`,
`f(1) = 2`) and proves strict monotonicity of its consecutive ratios `f(x + 1) / f(x)`, used in
Theorem 3.2(iii) of Addea Gupta, *Diophantus Equations and Partially Ordered Sets*
(`arXiv:2105.10710`).

## Main declarations

* `Papers.arxiv_2105_10710.selfPowDivFactorialRoot`: the sequence `f(0) = 1`, `f(1) = 2`,
  `f(x) = x^(x + 1) / ((x - 1)!)^(1/(x - 1))` for `x ≥ 2`.
* `Papers.arxiv_2105_10710.strictMono_ratio_selfPowDivFactorialRoot`: strict increase of
  consecutive ratios `f(x + 1) / f(x)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_10710

open scoped Nat Real
open Set Filter

/-! ### Sequence 3: `x^(x + 1) / ((x - 1)!)^(1/(x - 1))` (Theorem 3.2(iii)) -/

/-- The sequence `f(0) = 1`, `f(1) = 2`, `f(x) = x^(x + 1) / ((x - 1)!)^(1/(x - 1))` for `x ≥ 2`
(Theorem 3.2(iii)). -/
@[nolint defsWithUnderscore]
def selfPowDivFactorialRoot (x : ℕ) : ℝ :=
  if x = 0 then 1
  else if x = 1 then 2
  else (x : ℝ) ^ (x + 1) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1))

theorem selfPowDivFactorialRoot_def (x : ℕ) :
    selfPowDivFactorialRoot x =
      if x = 0 then 1
      else if x = 1 then 2
      else (x : ℝ) ^ (x + 1) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1)) := by
  rw [selfPowDivFactorialRoot]

@[simp]
theorem selfPowDivFactorialRoot_zero : selfPowDivFactorialRoot 0 = 1 := by
  simp [selfPowDivFactorialRoot]

@[simp]
theorem selfPowDivFactorialRoot_one : selfPowDivFactorialRoot 1 = 2 := by
  simp [selfPowDivFactorialRoot]

theorem selfPowDivFactorialRoot_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    selfPowDivFactorialRoot x = (x : ℝ) ^ (x + 1) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1)) := by
  have hx0 : x ≠ 0 := by omega
  have hx1 : x ≠ 1 := by omega
  simp [selfPowDivFactorialRoot, hx0, hx1]

theorem selfPowDivFactorialRoot_pos (x : ℕ) : 0 < selfPowDivFactorialRoot x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · rcases eq_or_ne x 1 with rfl | hx1
    · norm_num
    · rw [selfPowDivFactorialRoot_of_two_le (by omega)]; positivity

private theorem strictMonoOn_powRatio_log :
    StrictMonoOn (fun t : ℝ ↦ (t + 1) * Real.log t - t * Real.log (t - 1)) (Ici (2 : ℝ)) := by
  let k : ℝ → ℝ := fun u ↦ Real.log u + 1 / u
  have hk_mono : StrictMonoOn k (Ioi (1 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (1 : ℝ)) ?_ ?_
    · intro u hu
      have hu1 : (1 : ℝ) < u := mem_Ioi.mp hu
      exact ((Real.continuousAt_log (by linarith)).add
        (continuousAt_const.div₀ (continuousAt_id' u) (by dsimp; linarith))).continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      have hu1 : (1 : ℝ) < u := mem_Ioi.mp hu
      have hd : HasDerivAt k (1 / u - 1 / u ^ 2) u := by
        dsimp only [k]
        refine ((Real.hasDerivAt_log (by linarith)).add
          ((hasDerivAt_id' u).inv (by linarith))).congr_of_eventuallyEq
            (Eventually.of_forall fun v ↦ by simp [one_div]) |>.congr_deriv ?_
        ring
      rw [hd.deriv]
      have : 1 / u ^ 2 < 1 / u := one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
      linarith
  let h : ℝ → ℝ := fun t ↦ (t + 1) * Real.log t - t * Real.log (t - 1)
  have hh_deriv {t : ℝ} (ht : 2 < t) : HasDerivAt h (k t - k (t - 1)) t := by
    have ht_pos : 0 < t := by linarith
    have ht1_pos : 0 < t - 1 := by linarith
    have h1 := ((hasDerivAt_id' t).add_const (1 : ℝ)).mul (Real.hasDerivAt_log ht_pos.ne')
    have h2 := (hasDerivAt_id' t).mul
      ((Real.hasDerivAt_log ht1_pos.ne').comp t ((hasDerivAt_id' t).sub_const (1 : ℝ)))
    dsimp only [h]
    refine (h1.sub h2).congr_deriv ?_
    dsimp [k]; field_simp [ht_pos.ne', ht1_pos.ne']; ring
  refine strictMonoOn_of_deriv_pos (convex_Ici (2 : ℝ)) ?_ ?_
  · intro t ht
    have ht2 : (2 : ℝ) ≤ t := mem_Ici.mp ht
    exact ((((continuousAt_id' t).add continuousAt_const).mul
      (Real.continuousAt_log (by linarith))).sub
        ((continuousAt_id' t).mul ((Real.continuousAt_log (by simp; linarith)).comp
          ((continuousAt_id' t).sub continuousAt_const)))).continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht2 : (2 : ℝ) < t := mem_Ioi.mp ht
    rw [(hh_deriv ht2).deriv]
    exact sub_pos.mpr
      (hk_mono (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) (by linarith))

private theorem powRatio_strictMono {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ (n + 1) / ((n - 1 : ℕ) : ℝ) ^ n <
      ((n + 1 : ℕ) : ℝ) ^ (n + 2) / (n : ℝ) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hn2_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]
  simp only [Real.log_pow]
  have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast1]
  have hstep := strictMonoOn_powRatio_log
    (mem_Ici.mpr (by exact_mod_cast (by omega : 2 ≤ n) : (2 : ℝ) ≤ n))
    (mem_Ici.mpr (by exact_mod_cast (by omega : 2 ≤ n + 1) : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)))
    (by exact_mod_cast (Nat.lt_succ_self n))
  push_cast at hstep ⊢
  rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring] at hstep
  linarith

private theorem factorial_sq_le_pow {m : ℕ} :
    ((m ! : ℝ) ^ 2) ≤ ((((m : ℝ) + 1) / 2) ^ 2) ^ m := by
  have hfac_prod : (m ! : ℝ) = ∏ i ∈ Finset.range m, ((i : ℝ) + 1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ih, mul_comm]; push_cast; rfl
  have hfac_refl : (m ! : ℝ) = ∏ i ∈ Finset.range m, (((m - 1 - i : ℕ) : ℝ) + 1) := by
    rw [hfac_prod, ← Finset.prod_range_reflect (fun i : ℕ ↦ ((i : ℝ) + 1)) m]
  calc
    (m ! : ℝ) ^ 2 = (m ! : ℝ) * (m ! : ℝ) := sq _
    _ = (∏ i ∈ Finset.range m, ((i : ℝ) + 1)) *
          ∏ i ∈ Finset.range m, (((m - 1 - i : ℕ) : ℝ) + 1) := by
        conv_lhs => arg 1; rw [hfac_prod]
        conv_lhs => arg 2; rw [hfac_refl]
    _ = ∏ i ∈ Finset.range m, (((i : ℝ) + 1) * (((m - 1 - i : ℕ) : ℝ) + 1)) :=
        (Finset.prod_mul_distrib).symm
    _ ≤ ∏ _i ∈ Finset.range m, (((m : ℝ) + 1) / 2) ^ 2 := by
        have hprod_le : ∀ s : Finset ℕ, (∀ i ∈ s, i < m) →
            (∏ i ∈ s, (((i : ℝ) + 1) * (((m - 1 - i : ℕ) : ℝ) + 1))) ≤
              ∏ _i ∈ s, (((m : ℝ) + 1) / 2) ^ 2 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            intro hs
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have ha_lt : a < m := hs a (Finset.mem_insert_self a s)
            have hterm :
                ((a : ℝ) + 1) * (((m - 1 - a : ℕ) : ℝ) + 1) ≤ (((m : ℝ) + 1) / 2) ^ 2 := by
              have h1 : (a : ℝ) + ((m - 1 - a : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : a + (m - 1 - a) = m - 1)
              have h2 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
                exact_mod_cast (by omega : m - 1 + 1 = m)
              have hamgm := two_mul_le_add_sq ((a : ℝ) + 1) (((m - 1 - a : ℕ) : ℝ) + 1)
              nlinarith
            exact mul_le_mul hterm (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
              (Finset.prod_nonneg fun i _ ↦ by positivity) (by positivity)
        exact hprod_le (Finset.range m) fun _ hi ↦ Finset.mem_range.mp hi
    _ = ((((m : ℝ) + 1) / 2) ^ 2) ^ m := by rw [Finset.prod_const, Finset.card_range]

private theorem factorialRoot_ratio_strictMono {n : ℕ} (hn : 3 ≤ n) :
    ((n - 2)! : ℝ) ^ (1 / ((n : ℝ) - 2)) / ((n - 1)! : ℝ) ^ (1 / ((n : ℝ) - 1)) <
      ((n - 1)! : ℝ) ^ (1 / ((n : ℝ) - 1)) / (n ! : ℝ) ^ (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast_n2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  let P : ℕ := n * (n - 1) * (n - 2)
  have hP : 0 < P := by
    have : 0 < n - 1 := by omega
    have : 0 < n - 2 := by omega
    dsimp [P]; positivity
  suffices hpow :
      (((n - 2)! : ℝ) ^ (1 / ((n : ℝ) - 2)) / ((n - 1)! : ℝ) ^ (1 / ((n : ℝ) - 1))) ^ P <
      (((n - 1)! : ℝ) ^ (1 / ((n : ℝ) - 1)) / (n ! : ℝ) ^ (1 / (n : ℝ))) ^ P from
    lt_of_pow_lt_pow_left₀ P (by positivity) hpow
  have hpow2 : (((n - 2)! : ℝ) ^ (1 / ((n : ℝ) - 2))) ^ P = ((n - 2)! : ℝ) ^ (n * (n - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    congr 1; dsimp [P]; push_cast [hcast_n1, hcast_n2]; field_simp [hn2_pos.ne']
  have hpow1 : (((n - 1)! : ℝ) ^ (1 / ((n : ℝ) - 1))) ^ P = ((n - 1)! : ℝ) ^ (n * (n - 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    congr 1; dsimp [P]; push_cast [hcast_n1, hcast_n2]
    rw [one_div_mul_eq_div, div_eq_iff hn1_pos.ne']; ring
  have hpow0 : ((n ! : ℝ) ^ (1 / (n : ℝ))) ^ P = (n ! : ℝ) ^ ((n - 1) * (n - 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    congr 1; dsimp [P]; push_cast [hcast_n1, hcast_n2]
    rw [one_div_mul_eq_div, div_eq_iff hn_pos.ne']; ring
  simp only [div_pow, hpow2, hpow1, hpow0]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hfac1 : ((n - 1)! : ℝ) = ((n : ℝ) - 1) * ((n - 2)! : ℝ) := by
    have : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ]
    push_cast [hcast_n2]; ring
  have hfac0 : (n ! : ℝ) = (n : ℝ) * (((n : ℝ) - 1) * ((n - 2)! : ℝ)) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ]
    push_cast [hcast_n1]; rw [hfac1]; ring
  rw [hfac1, hfac0]; simp only [mul_pow]
  have hexp_lhs : n * (n - 1) + (n - 1) * (n - 2) = 2 + 2 * (n * (n - 2)) := by
    zify [show 1 ≤ n by omega, show 2 ≤ n by omega]; ring
  have hexp_rhs : 2 * (n * (n - 2)) = (n + 1) * (n - 2) + (n - 1) * (n - 2) := by
    zify [show 1 ≤ n by omega, show 2 ≤ n by omega]; ring
  have h1 : ((n - 2)! : ℝ) ^ (n * (n - 1)) * ((n - 2)! : ℝ) ^ ((n - 1) * (n - 2)) =
      ((n - 2)! : ℝ) ^ 2 * ((n - 2)! : ℝ) ^ (2 * (n * (n - 2))) := by
    rw [← pow_add, hexp_lhs, pow_add]
  have h2 : ((n : ℝ) - 1) ^ (n * (n - 2)) * ((n : ℝ) - 1) ^ (n * (n - 2)) =
      ((n : ℝ) - 1) ^ ((n + 1) * (n - 2)) * ((n : ℝ) - 1) ^ ((n - 1) * (n - 2)) := by
    rw [← pow_add, ← two_mul, hexp_rhs, pow_add]
  have h3 : ((n - 2)! : ℝ) ^ (n * (n - 2)) * ((n - 2)! : ℝ) ^ (n * (n - 2)) =
      ((n - 2)! : ℝ) ^ (2 * (n * (n - 2))) := by rw [← pow_add, ← two_mul]
  have hfac_bound : ((n - 2)! : ℝ) ^ 2 ≤ ((((n : ℝ) - 1) / 2) ^ 2) ^ (n - 2) := by
    have h := factorial_sq_le_pow (m := n - 2)
    have hsub : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by linarith
    rwa [hsub] at h
  have hfour_lt : ((n : ℝ) / ((n : ℝ) - 1)) ^ (n - 1) < 4 := by
    have hexp_le : (n : ℝ) / ((n : ℝ) - 1) ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
      rw [show (n : ℝ) / ((n : ℝ) - 1) = 1 + 1 / ((n : ℝ) - 1) by field_simp [hn1_pos.ne']; ring]
      linarith [Real.add_one_le_exp (1 / ((n : ℝ) - 1))]
    have hpow_le := pow_le_pow_left₀ (by positivity) hexp_le (n - 1)
    rw [← Real.exp_nat_mul, show ((n - 1 : ℕ) : ℝ) * (1 / ((n : ℝ) - 1)) = 1 by
      rw [hcast_n1]; field_simp [hn1_pos.ne']] at hpow_le
    linarith [Real.exp_one_lt_three]
  have hstep_base : ((((n : ℝ) - 1) / 2) ^ 2) * (n : ℝ) ^ (n - 1) < ((n : ℝ) - 1) ^ (n + 1) := by
    rw [show (((n : ℝ) - 1) / 2) ^ 2 = ((n : ℝ) - 1) ^ 2 / 4 by ring, div_mul_eq_mul_div,
      div_lt_iff₀ (by norm_num : (0 : ℝ) < 4),
      show ((n : ℝ) - 1) ^ (n + 1) = ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 1) ^ (n - 1) by
        rw [← pow_add]; congr 1; omega]
    have h4 : (n : ℝ) ^ (n - 1) < 4 * ((n : ℝ) - 1) ^ (n - 1) := by
      rw [← div_lt_iff₀ (by positivity), ← div_pow]; exact hfour_lt
    nlinarith [pow_pos hn1_pos 2]
  have hstep_pow : ((((n : ℝ) - 1) / 2) ^ 2) ^ (n - 2) * (n : ℝ) ^ ((n - 1) * (n - 2)) <
      ((n : ℝ) - 1) ^ ((n + 1) * (n - 2)) := by
    rw [pow_mul (n : ℝ), pow_mul ((n : ℝ) - 1), ← mul_pow]
    exact pow_lt_pow_left₀ hstep_base (by positivity) (by omega)
  have hcore : ((n - 2)! : ℝ) ^ 2 * (n : ℝ) ^ ((n - 1) * (n - 2)) <
      ((n : ℝ) - 1) ^ ((n + 1) * (n - 2)) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hfac_bound (by positivity)) hstep_pow
  calc
    _ = (((n - 2)! : ℝ) ^ 2 * (n : ℝ) ^ ((n - 1) * (n - 2))) *
          (((n - 2)! : ℝ) ^ (2 * (n * (n - 2))) * ((n : ℝ) - 1) ^ ((n - 1) * (n - 2))) := by
        linear_combination (n : ℝ) ^ ((n - 1) * (n - 2)) * ((n : ℝ) - 1) ^ ((n - 1) * (n - 2)) * h1
    _ < ((n : ℝ) - 1) ^ ((n + 1) * (n - 2)) *
          (((n - 2)! : ℝ) ^ (2 * (n * (n - 2))) * ((n : ℝ) - 1) ^ ((n - 1) * (n - 2))) :=
        mul_lt_mul_of_pos_right hcore (by positivity)
    _ = _ := by
        linear_combination
          -((n - 2)! : ℝ) ^ (2 * (n * (n - 2))) * h2 -
            ((n : ℝ) - 1) ^ ((n + 1) * (n - 2)) * ((n : ℝ) - 1) ^ ((n - 1) * (n - 2)) * h3

/-- Consecutive ratios `f(x + 1) / f(x)` of `selfPowDivFactorialRoot` are strictly increasing. -/
theorem strictMono_ratio_selfPowDivFactorialRoot :
    StrictMono fun x : ℕ ↦ selfPowDivFactorialRoot (x + 1) / selfPowDivFactorialRoot x := by
  refine strictMono_nat_of_lt_succ fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [Nat.zero_add, selfPowDivFactorialRoot_one, selfPowDivFactorialRoot_zero]
    rw [selfPowDivFactorialRoot_of_two_le le_rfl]; norm_num
  · rcases eq_or_ne x 1 with rfl | hx1
    · simp only [Nat.reduceAdd, selfPowDivFactorialRoot_one,
        selfPowDivFactorialRoot_of_two_le le_rfl,
        selfPowDivFactorialRoot_of_two_le (by decide : 2 ≤ 3)]
      norm_num; rw [← Real.sqrt_eq_rpow]
      have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have hgoal : 4 < 81 / Real.sqrt 2 / 8 ↔ 32 * Real.sqrt 2 < 81 := by
        rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 8), lt_div_iff₀ hsqrt_pos]
        constructor <;> intro h <;> linarith
      rw [hgoal]
      have hsq : (32 * Real.sqrt 2) ^ 2 < (81 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      nlinarith
    · obtain ⟨n, hn_eq⟩ : ∃ n, x + 1 = n := ⟨x + 1, rfl⟩
      have hn : 3 ≤ n := by omega
      have hnx : x = n - 1 := by omega
      have hnx2 : x + 2 = n + 1 := by omega
      rw [hnx2, hn_eq, hnx,
        selfPowDivFactorialRoot_of_two_le (by omega : 2 ≤ n - 1),
        selfPowDivFactorialRoot_of_two_le (by omega : 2 ≤ n),
        selfPowDivFactorialRoot_of_two_le (by omega : 2 ≤ n + 1)]
      have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [show (n - 1) - 1 = n - 2 by omega, show ((n - 1 : ℕ) : ℝ) - 1 = (n : ℝ) - 2 by linarith,
        show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, Nat.add_sub_cancel]
      have hsplit1 :
          (((n : ℝ) ^ (n + 1) / ((n - 1)! : ℝ) ^ (1 / ((n : ℝ) - 1))) /
              (((n - 1 : ℕ) : ℝ) ^ ((n - 1) + 1) / ((n - 2)! : ℝ) ^ (1 / ((n : ℝ) - 2)))) =
            ((n : ℝ) ^ (n + 1) / ((n - 1 : ℕ) : ℝ) ^ n) *
              (((n - 2)! : ℝ) ^ (1 / ((n : ℝ) - 2)) / ((n - 1)! : ℝ) ^ (1 / ((n : ℝ) - 1))) := by
        rw [show (n - 1) + 1 = n by omega]
        simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
      have hsplit2 :
          ((((n + 1 : ℕ) : ℝ) ^ ((n + 1) + 1) / (n ! : ℝ) ^ (1 / (n : ℝ))) /
              ((n : ℝ) ^ (n + 1) / ((n - 1)! : ℝ) ^ (1 / ((n : ℝ) - 1)))) =
            (((n + 1 : ℕ) : ℝ) ^ (n + 2) / (n : ℝ) ^ (n + 1)) *
              (((n - 1)! : ℝ) ^ (1 / ((n : ℝ) - 1)) / (n ! : ℝ) ^ (1 / (n : ℝ))) := by
        simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
      rw [hsplit1, hsplit2]
      exact mul_lt_mul'' (powRatio_strictMono hn) (factorialRoot_ratio_strictMono hn)
        (by positivity) (by positivity)

end Papers.arxiv_2105_10710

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

public import Papers.arxiv_2106_03935.BoundedTetration
public import Papers.arxiv_2106_03935.BoundedTetrationSeries
public import Papers.arxiv_2106_03935.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Fixed-Point Arithmetic and Series Formulas for $\sqrt{2}$ Tetration (`arXiv:2106.03935v1`, §5)

This module proves the global coefficient bound $a_n \le (5/4)^{n-1}$ for the Koenigs inverse
series of $\xi \mapsto (\sqrt{2})^\xi$, derives exact series formulas for $\mathrm{tet}_{\sqrt{2}}$
and its first two real derivatives on $(-1, \infty)$, and verifies pure-`ℕ` fixed-point Horner
arithmetic together with rigorous brackets for $\sqrt{2}$, $\ln 2$, and $-\ln(\ln 2)$ at scale
$D = 10^{11}$.

## Main declarations

* `sqrt_two_gt_one`, `sqrt_two_lt_etaThreshold`, `tetMultiplier_sqrt_two`: standing base-$\sqrt{2}$
  tetration parameters ($\omega_1 = 2$, $\lambda_1 = \ln 2$).
* `tetInvSeriesCoeff_sqrt_two_le`: inductive geometric bound $a_n \le (5/4)^{n-1}$ for $n \ge 1$.
* `tetReal_eq`, `deriv_tetReal_eq`, `deriv2_tetReal_eq`: exact series formulas for
  $\mathrm{tet}_{\sqrt{2}}(x)$ and its first two real derivatives on $(-1, \infty)$.
* `certScale`, `fmulLo`, `fmulHi`, `fdivLo`, `fdivHi`, `expNegHalfHorner15Lo`,
  `expNegHalfHorner15Hi`, `expNegScaledLo`, `expNegScaledHi`: verified fixed-point arithmetic and
  exponential Horner evaluators.
* `sqrt2_mem_Icc`, `ln2_mem_Icc`, `negLogLn2_mem_Icc`: rigorous brackets at scale $10^{11}$.

## Source correspondence

* `arXiv:2106.03935v1`, Section 5 (`main.tex` lines 647–669, `\label{ALGBND}`).
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2106_03935

/-! ### 1. Standing `√2` parameters and inductive bound `a_n ≤ (5/4)^(n-1)` -/

/-- `1 < Real.sqrt 2`. -/
theorem sqrt_two_gt_one : 1 < Real.sqrt 2 := by
  rw [Real.lt_sqrt zero_le_one]; norm_num

/-- `Real.sqrt 2 < etaThreshold`. -/
theorem sqrt_two_lt_etaThreshold : Real.sqrt 2 < etaThreshold := by
  have hsqrt_lt : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have he1 : (0.367 : ℝ) < Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
  have hexp_ge : 1.42 < Real.exp (Real.exp (-1)) := by
    have hexp_mono := Real.exp_le_exp.mpr he1.le
    have hpoly : 1 + (0.367 : ℝ) + (0.367 : ℝ) ^ 2 / 2 < Real.exp (0.367 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (x := (0.367 : ℝ)) (by norm_num) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    linarith
  exact hsqrt_lt.trans (hexp_ge.trans_eq etaThreshold_def.symm)

/-- For $\alpha = \sqrt{2}$, `tetMultiplier (Real.sqrt 2) = Real.log 2`. -/
theorem tetMultiplier_sqrt_two : tetMultiplier (Real.sqrt 2) = Real.log 2 := by
  rw [tetMultiplier_def, tetFixedPt_sqrt_two]

private lemma coeff_pow_eq_zero_of_lt {a : ℕ → ℝ} (ha0 : a 0 = 0) :
    ∀ {k m : ℕ}, m < k → PowerSeries.coeff m (PowerSeries.mk a ^ k) = 0
  | 0, _, hmk => by omega
  | k + 1, m, hmk => by
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rcases eq_or_ne x.1 0 with h0 | h0
    · simp [h0, ha0]
    · rw [coeff_pow_eq_zero_of_lt ha0 (by omega : x.2 < k), mul_zero]

private lemma coeff_pow_mono_of_lt {a b : ℕ → ℝ} (ha0 : a 0 = 0) (hb0 : b 0 = 0) {n : ℕ}
    (ha_nn : ∀ m < n, 0 ≤ a m) (hab : ∀ m < n, a m ≤ b m) :
    ∀ k : ℕ, 1 ≤ k → ∀ m ≤ n,
      (2 ≤ k → m = n →
        PowerSeries.coeff m (PowerSeries.mk a ^ k) ≤
          PowerSeries.coeff m (PowerSeries.mk b ^ k)) ∧
      (m < n →
        0 ≤ PowerSeries.coeff m (PowerSeries.mk a ^ k) ∧
        PowerSeries.coeff m (PowerSeries.mk a ^ k) ≤
          PowerSeries.coeff m (PowerSeries.mk b ^ k)) := by
  intro k _hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro m hm
    rcases k with _ | k
    · simp only [zero_add, pow_one, PowerSeries.coeff_mk]
      exact ⟨fun h2 ↦ by omega, fun hmn ↦ ⟨ha_nn m hmn, hab m hmn⟩⟩
    · have hk_ge1 : 1 ≤ k + 1 := Nat.succ_pos k
      constructor
      · intro _ hmn
        subst hmn
        rw [pow_succ' (PowerSeries.mk a) (k + 1), pow_succ' (PowerSeries.mk b) (k + 1),
          PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_le_sum fun x hx ↦ ?_
        rw [Finset.mem_antidiagonal] at hx
        simp only [PowerSeries.coeff_mk]
        rcases eq_or_ne x.1 0 with h0 | h0
        · simp [h0, ha0, hb0]
        · rcases eq_or_ne x.2 0 with h2 | h2
          · simp [h2, coeff_pow_eq_zero_of_lt ha0 hk_ge1, coeff_pow_eq_zero_of_lt hb0 hk_ge1]
          · have hx1 : x.1 < m := by omega
            have hx2 : x.2 < m := by omega
            have hih := (ih hk_ge1 x.2 hx2.le).2 hx2
            exact mul_le_mul (hab x.1 hx1) hih.2 hih.1 (le_trans (ha_nn x.1 hx1) (hab x.1 hx1))
      · intro hmn
        rw [pow_succ' (PowerSeries.mk a) (k + 1), pow_succ' (PowerSeries.mk b) (k + 1),
          PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        simp only [PowerSeries.coeff_mk]
        constructor
        · refine Finset.sum_nonneg fun x hx ↦ ?_
          rw [Finset.mem_antidiagonal] at hx
          exact mul_nonneg (ha_nn x.1 (by omega)) ((ih hk_ge1 x.2 (by omega)).2 (by omega)).1
        · refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [Finset.mem_antidiagonal] at hx
          have hx1 : x.1 < n := by omega
          have hx2 : x.2 < n := by omega
          have hih := (ih hk_ge1 x.2 hx2.le).2 hx2
          exact mul_le_mul (hab x.1 hx1) hih.2 hih.1 (le_trans (ha_nn x.1 hx1) (hab x.1 hx1))

private lemma sum_Ico_choose (k : ℕ) :
    ∀ m : ℕ, ∑ i ∈ Finset.Ico k m, (i.choose k : ℝ) = (m.choose (k + 1) : ℝ)
  | 0 => by simp
  | m + 1 => by
    rcases lt_or_ge m k with hmk | hkm
    · have h1 : Finset.Ico k (m + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      rw [h1, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · rw [Finset.sum_Ico_succ_top hkm, sum_Ico_choose k m, Nat.choose_succ_succ]
      push_cast; ring

private lemma coeff_unit_pow (k : ℕ) (hk : 1 ≤ k) :
    ∀ m : ℕ, PowerSeries.coeff m ((PowerSeries.mk fun j : ℕ ↦ if j = 0 then (0 : ℝ) else 1) ^ k) =
      if m < k then 0 else ((m - 1).choose (k - 1) : ℝ) := by
  let U : PowerSeries ℝ := PowerSeries.mk fun j : ℕ ↦ if j = 0 then (0 : ℝ) else 1
  induction k with
  | zero => omega
  | succ k ih =>
    intro m
    rcases k with _ | k
    · simp only [zero_add, pow_one, PowerSeries.coeff_mk]
      rcases m with _ | m <;> simp
    · have hk_ge1 : 1 ≤ k + 1 := Nat.succ_pos k
      rcases lt_or_ge m (k + 2) with hlt | hle
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        exact coeff_pow_eq_zero_of_lt (by simp) hlt
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd hle (not_le.mpr h), pow_succ',
          PowerSeries.coeff_mul]
        have hterm : ∀ x ∈ Finset.antidiagonal m,
            PowerSeries.coeff x.1 U * PowerSeries.coeff x.2 (U ^ (k + 1)) =
              if x.1 ≥ 1 ∧ x.2 ≥ k + 1 then ((x.2 - 1).choose k : ℝ) else 0 := fun x _ ↦ by
          rw [PowerSeries.coeff_mk, ih hk_ge1 x.2]
          by_cases hx1 : x.1 = 0 <;> by_cases hx2 : x.2 < k + 1
          · simp [hx1, hx2]
          · simp [hx1, hx2]
          · have hx2' : ¬ k < x.2 := by omega
            simp [hx1, hx2, hx2']
          · have hx1' : 1 ≤ x.1 := Nat.pos_of_ne_zero hx1
            have hx2' : k + 1 ≤ x.2 := le_of_not_gt hx2
            simp [hx1, hx1', hx2, hx2']
        rw [Finset.sum_congr rfl hterm]
        have hbij :
            ∑ x ∈ Finset.antidiagonal m,
                (if x.1 ≥ 1 ∧ x.2 ≥ k + 1 then ((x.2 - 1).choose k : ℝ) else 0) =
              ∑ i ∈ Finset.Ico k (m - 1), (i.choose k : ℝ) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun x _ ↦ x.2 - 1)
            (fun x hx ↦ by
              rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
              exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            (fun x hx y hy hxy ↦ by
              rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx hy
              ext <;> omega)
            (fun i hi ↦ by
              rw [Finset.mem_Ico] at hi
              refine ⟨(m - (i + 1), i + 1), Finset.mem_filter.mpr
                ⟨Finset.mem_antidiagonal.mpr (by omega), by omega, by omega⟩, by omega⟩)
            (fun _ _ ↦ rfl)
        rw [hbij, sum_Ico_choose k (m - 1)]
        congr 2

private lemma coeff_geom_pow (q : ℝ) :
    ∀ (k m : ℕ), PowerSeries.coeff m
        ((PowerSeries.mk fun j : ℕ ↦ if j = 0 then (0 : ℝ) else q ^ (j - 1)) ^ k) =
      q ^ (m - k) * PowerSeries.coeff m
        ((PowerSeries.mk fun j : ℕ ↦ if j = 0 then (0 : ℝ) else (1 : ℝ)) ^ k)
  | 0, m => by
    rcases m with _ | m <;> simp [PowerSeries.coeff_one]
  | k + 1, m => by
    rw [pow_succ', pow_succ', PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rcases eq_or_ne x.1 0 with h0 | h0
    · simp [h0]
    · rcases lt_or_ge x.2 k with hx2 | hx2
      · rw [coeff_pow_eq_zero_of_lt (by simp) hx2, coeff_pow_eq_zero_of_lt (by simp) hx2,
          mul_zero, mul_zero, mul_zero]
      · have hmk : m - (k + 1) = (x.1 - 1) + (x.2 - k) := by omega
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
          ite_eq_right_iff.mpr fun h ↦ absurd h h0, one_mul,
          coeff_geom_pow q k x.2, hmk, pow_add]
        ring

/-- For base $\alpha = \sqrt{2}$, the Koenigs inverse series coefficients satisfy
$a_n \le (5/4)^{n-1}$ for all $n \ge 1$. -/
theorem tetInvSeriesCoeff_sqrt_two_le :
    ∀ {n : ℕ}, 1 ≤ n → tetInvSeriesCoeff (Real.sqrt 2) n ≤ (5 / 4 : ℝ) ^ (n - 1) := by
  have hα1 := sqrt_two_gt_one
  have hαη := sqrt_two_lt_etaThreshold
  have hlam_pos : 0 < tetMultiplier (Real.sqrt 2) := tetMultiplier_pos hα1 hαη
  have hlam_lt : tetMultiplier (Real.sqrt 2) < 5 / 7 := by
    rw [tetMultiplier_sqrt_two]; linarith [Real.log_two_lt_d9]
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [tetInvSeriesCoeff_one]; norm_num
    · have hrec := tetInvSeriesCoeff_rec hα1 hαη hn2
      rw [tetFixedPt_sqrt_two] at hrec
      let b : ℕ → ℝ := fun m ↦ if m = 0 then 0 else (5 / 4 : ℝ) ^ (m - 1)
      have ha_nn : ∀ m < n, 0 ≤ tetInvSeriesCoeff (Real.sqrt 2) m := fun m _ ↦
        tetInvSeriesCoeff_nonneg hα1 hαη m
      have hab : ∀ m < n, tetInvSeriesCoeff (Real.sqrt 2) m ≤ b m := fun m hm ↦ by
        rcases m with _ | m
        · simp [b]
        · simp only [b, Nat.succ_ne_zero, ↓reduceIte]
          exact ih (m + 1) hm (Nat.succ_pos m)
      have hlam_lt1 : tetMultiplier (Real.sqrt 2) < 1 := by linarith
      have hdenom : 0 < 1 - tetMultiplier (Real.sqrt 2) ^ (n - 1) := by
        have hp := pow_lt_one₀ hlam_pos.le hlam_lt1 (Nat.sub_ne_zero_of_lt hn2)
        linarith
      have hsum_le :
          (tetMultiplier (Real.sqrt 2))⁻¹ * ∑ k ∈ Finset.Icc 2 n,
              (tetMultiplier (Real.sqrt 2) ^ n / ((k : ℝ) * (2 : ℝ) ^ (k - 1))) *
                PowerSeries.coeff n (PowerSeries.mk (tetInvSeriesCoeff (Real.sqrt 2)) ^ k) ≤
            (5 / 4 : ℝ) ^ (n - 1) * (1 - tetMultiplier (Real.sqrt 2) ^ (n - 1)) := by
        have hterm_le : ∀ k ∈ Finset.Icc 2 n,
            (tetMultiplier (Real.sqrt 2) ^ n / ((k : ℝ) * (2 : ℝ) ^ (k - 1))) *
              PowerSeries.coeff n (PowerSeries.mk (tetInvSeriesCoeff (Real.sqrt 2)) ^ k) ≤
              (5 / 4 : ℝ) ^ (n - 1) * tetMultiplier (Real.sqrt 2) ^ n *
                (1 / 2 * ((n - 1).choose (k - 1) : ℝ) * (2 / 5 : ℝ) ^ (k - 1)) := by
          intro k hk
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
          have hc := ((coeff_pow_mono_of_lt (tetInvSeriesCoeff_zero _) (by simp [b]) ha_nn hab
            k (by omega) n le_rfl).1 hk2 rfl)
          rw [coeff_geom_pow (5 / 4 : ℝ) k n, coeff_unit_pow k (by omega) n,
            ite_eq_right_iff.mpr fun h ↦ absurd hkn (not_le.mpr h)] at hc
          have hcoef_nn : 0 ≤ tetMultiplier (Real.sqrt 2) ^ n / ((k : ℝ) * (2 : ℝ) ^ (k - 1)) :=
            div_nonneg (pow_nonneg hlam_pos.le _)
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
          have hmul := mul_le_mul_of_nonneg_left hc hcoef_nn
          have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          have hpow_eq : (5 / 4 : ℝ) ^ (n - k) * ((2 : ℝ) ^ (k - 1))⁻¹ =
              (5 / 4 : ℝ) ^ (n - 1) * (2 / 5 : ℝ) ^ (k - 1) := by
            have hsub : n - 1 = (n - k) + (k - 1) := by omega
            rw [hsub, pow_add, mul_assoc, ← inv_pow, ← mul_pow]
            norm_num
          have hinv_k : ((k : ℝ))⁻¹ ≤ 1 / 2 := by
            rw [one_div]; exact inv_anti₀ (by norm_num) hk_ge2
          have hbound_k :
              (tetMultiplier (Real.sqrt 2) ^ n / ((k : ℝ) * (2 : ℝ) ^ (k - 1))) *
                ((5 / 4 : ℝ) ^ (n - k) * ((n - 1).choose (k - 1) : ℝ)) ≤
                (5 / 4 : ℝ) ^ (n - 1) * tetMultiplier (Real.sqrt 2) ^ n *
                  (1 / 2 * ((n - 1).choose (k - 1) : ℝ) * (2 / 5 : ℝ) ^ (k - 1)) := by
            have h1 : (tetMultiplier (Real.sqrt 2) ^ n / ((k : ℝ) * (2 : ℝ) ^ (k - 1))) *
                ((5 / 4 : ℝ) ^ (n - k) * ((n - 1).choose (k - 1) : ℝ)) =
                ((k : ℝ))⁻¹ * ((5 / 4 : ℝ) ^ (n - 1) * tetMultiplier (Real.sqrt 2) ^ n *
                  ((n - 1).choose (k - 1) : ℝ) * (2 / 5 : ℝ) ^ (k - 1)) := by
              rw [div_eq_mul_inv, mul_inv, mul_assoc, mul_assoc]
              calc
                tetMultiplier (Real.sqrt 2) ^ n *
                    (((k : ℝ))⁻¹ * (((2 : ℝ) ^ (k - 1))⁻¹ *
                      ((5 / 4 : ℝ) ^ (n - k) * ((n - 1).choose (k - 1) : ℝ)))) =
                    ((k : ℝ))⁻¹ * (tetMultiplier (Real.sqrt 2) ^ n *
                      ((5 / 4 : ℝ) ^ (n - k) * ((2 : ℝ) ^ (k - 1))⁻¹) *
                      ((n - 1).choose (k - 1) : ℝ)) := by ring
                _ = ((k : ℝ))⁻¹ * ((5 / 4 : ℝ) ^ (n - 1) * tetMultiplier (Real.sqrt 2) ^ n *
                      ((n - 1).choose (k - 1) : ℝ) * (2 / 5 : ℝ) ^ (k - 1)) := by
                    rw [hpow_eq]; ring
            rw [h1]
            have hnn : 0 ≤ (5 / 4 : ℝ) ^ (n - 1) * tetMultiplier (Real.sqrt 2) ^ n *
                ((n - 1).choose (k - 1) : ℝ) * (2 / 5 : ℝ) ^ (k - 1) := by positivity
            exact (mul_le_mul_of_nonneg_right hinv_k hnn).trans_eq (by ring)
          exact hmul.trans hbound_k
        have hsum_Icc :
            ∑ k ∈ Finset.Icc 2 n, ((n - 1).choose (k - 1) : ℝ) * (2 / 5 : ℝ) ^ (k - 1) =
              (7 / 5 : ℝ) ^ (n - 1) - 1 := by
          have hbij :
              ∑ k ∈ Finset.Icc 2 n, ((n - 1).choose (k - 1) : ℝ) * (2 / 5 : ℝ) ^ (k - 1) =
                ∑ j ∈ Finset.Ico 1 n, ((n - 1).choose j : ℝ) * (2 / 5 : ℝ) ^ j := by
            refine Finset.sum_bij (fun k _ ↦ k - 1)
              (fun k hk ↦ Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Icc] at hk; omega,
                by rw [Finset.mem_Icc] at hk; omega⟩)
              (fun a ha b hb hab ↦ by
                rw [Finset.mem_Icc] at ha hb; omega)
              (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Ico] at hj; omega,
                by rw [Finset.mem_Ico] at hj; omega⟩, by omega⟩)
              (fun _ _ ↦ rfl)
          rw [hbij]
          have hbin := (add_pow (2 / 5 : ℝ) (1 : ℝ) (n - 1)).symm
          rw [show (2 / 5 : ℝ) + 1 = 7 / 5 by norm_num,
            Nat.sub_add_cancel (by omega : 1 ≤ n),
            Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ n)] at hbin
          simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at hbin
          have hr : ∑ x ∈ Finset.Ico 1 n, (2 / 5 : ℝ) ^ x * ((n - 1).choose x : ℝ) =
              ∑ j ∈ Finset.Ico 1 n, ((n - 1).choose j : ℝ) * (2 / 5 : ℝ) ^ j :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          linarith
        have hstep1 := Finset.sum_le_sum hterm_le
        rw [← Finset.mul_sum] at hstep1
        have hpull : ∑ k ∈ Finset.Icc 2 n,
              (1 / 2 * ((n - 1).choose (k - 1) : ℝ) * (2 / 5 : ℝ) ^ (k - 1)) =
            1 / 2 * ∑ k ∈ Finset.Icc 2 n,
              ((n - 1).choose (k - 1) : ℝ) * (2 / 5 : ℝ) ^ (k - 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpull, hsum_Icc] at hstep1
        have hmul_inv := mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr hlam_pos.le)
        have hlam_pow : (tetMultiplier (Real.sqrt 2))⁻¹ * tetMultiplier (Real.sqrt 2) ^ n =
            tetMultiplier (Real.sqrt 2) ^ (n - 1) := by
          have hn1 : n = (n - 1) + 1 := by omega
          conv_lhs => rhs; rw [hn1, pow_succ']
          rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
        have hbound_prod : (7 / 5 * tetMultiplier (Real.sqrt 2)) ^ (n - 1) ≤ 1 :=
          pow_le_one₀ (by positivity) (by linarith)
        have h75 : tetMultiplier (Real.sqrt 2) ^ (n - 1) * ((7 / 5 : ℝ) ^ (n - 1) - 1) ≤
            1 - tetMultiplier (Real.sqrt 2) ^ (n - 1) := by
          rw [mul_sub, mul_one, ← mul_pow, mul_comm (tetMultiplier (Real.sqrt 2))]
          linarith
        calc
          (tetMultiplier (Real.sqrt 2))⁻¹ * ∑ k ∈ Finset.Icc 2 n,
              (tetMultiplier (Real.sqrt 2) ^ n / ((k : ℝ) * (2 : ℝ) ^ (k - 1))) *
                PowerSeries.coeff n (PowerSeries.mk (tetInvSeriesCoeff (Real.sqrt 2)) ^ k) ≤
            (tetMultiplier (Real.sqrt 2))⁻¹ *
              ((5 / 4 : ℝ) ^ (n - 1) * tetMultiplier (Real.sqrt 2) ^ n *
                (1 / 2 * ((7 / 5 : ℝ) ^ (n - 1) - 1))) := hmul_inv
          _ = (5 / 4 : ℝ) ^ (n - 1) * (1 / 2) *
              (tetMultiplier (Real.sqrt 2) ^ (n - 1) * ((7 / 5 : ℝ) ^ (n - 1) - 1)) := by
            rw [← hlam_pow]; ring
          _ ≤ (5 / 4 : ℝ) ^ (n - 1) * (1 / 2) * (1 - tetMultiplier (Real.sqrt 2) ^ (n - 1)) := by
            apply mul_le_mul_of_nonneg_left h75; positivity
          _ ≤ (5 / 4 : ℝ) ^ (n - 1) * (1 - tetMultiplier (Real.sqrt 2) ^ (n - 1)) := by
            have hnn : 0 ≤ (5 / 4 : ℝ) ^ (n - 1) * (1 - tetMultiplier (Real.sqrt 2) ^ (n - 1)) :=
              mul_nonneg (by positivity) hdenom.le
            nlinarith
      rw [← hrec, mul_comm ((5 / 4 : ℝ) ^ (n - 1))] at hsum_le
      exact le_of_mul_le_mul_left hsum_le hdenom

/-! ### 2. Exact real `tet` series, derivatives, and geometric tail bounds -/

/-- The positive real series argument $r(x) = v_1 (\ln 2)^x$ for base $\sqrt{2}$ tetration. -/
noncomputable def rCoord (x : ℝ) : ℝ :=
  tetInitCoord (Real.sqrt 2) * Real.exp (x * Real.log (Real.log 2))

/-- Definitional unfolding of `rCoord`. -/
theorem rCoord_def (x : ℝ) :
    rCoord x = tetInitCoord (Real.sqrt 2) * Real.exp (x * Real.log (Real.log 2)) := by rfl

/-- `0 < rCoord x` for all `x : ℝ`. -/
theorem rCoord_pos (x : ℝ) : 0 < rCoord x :=
  mul_pos (tetInitCoord_pos sqrt_two_gt_one sqrt_two_lt_etaThreshold) (Real.exp_pos _)

/-- For `-1 < x`, `rCoord x` lies strictly inside the radius of convergence of `tetInvSeries`. -/
theorem rCoord_rad {x : ℝ} (hx : -1 < x) :
    ENNReal.ofReal (rCoord x) < (tetInvSeries (Real.sqrt 2)).radius := by
  have hlam_pos : 0 < tetMultiplier (Real.sqrt 2) :=
    tetMultiplier_pos sqrt_two_gt_one sqrt_two_lt_etaThreshold
  have hlam_lt : tetMultiplier (Real.sqrt 2) < 1 :=
    tetMultiplier_lt_one sqrt_two_gt_one sqrt_two_lt_etaThreshold
  have hlog_neg : Real.log (Real.log 2) < 0 := by
    rw [← tetMultiplier_sqrt_two]; exact Real.log_neg hlam_pos hlam_lt
  have hexp_lt : Real.exp (x * Real.log (Real.log 2)) < (Real.log 2)⁻¹ := by
    calc Real.exp (x * Real.log (Real.log 2))
        < Real.exp (-Real.log (Real.log 2)) := Real.exp_lt_exp.mpr (by nlinarith)
      _ = (Real.log 2)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log (by rw [← tetMultiplier_sqrt_two]; exact hlam_pos)]
  have hv1 := tetInitCoord_pos sqrt_two_gt_one sqrt_two_lt_etaThreshold
  have hlt : rCoord x < tetInitCoord (Real.sqrt 2) / tetMultiplier (Real.sqrt 2) := by
    rw [rCoord, tetMultiplier_sqrt_two, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left hexp_lt hv1
  have hrad : ENNReal.ofReal (tetInitCoord (Real.sqrt 2) / tetMultiplier (Real.sqrt 2)) <
      (tetInvSeries (Real.sqrt 2)).radius := by
    rw [tetInvSeries_def]
    exact tetInitCoord_div_lt_radius sqrt_two_gt_one sqrt_two_lt_etaThreshold
  exact ((ENNReal.ofReal_lt_ofReal_iff (div_pos hv1 hlam_pos)).mpr hlt).trans hrad

/-- Real tetration base $\sqrt{2}$: `tetReal x = (tet (Real.sqrt 2) (x : ℂ)).re`. -/
noncomputable def tetReal (x : ℝ) : ℝ :=
  (tet (Real.sqrt 2) (x : ℂ)).re

/-- Definitional unfolding of `tetReal`. -/
theorem tetReal_def (x : ℝ) : tetReal x = (tet (Real.sqrt 2) (x : ℂ)).re := by rfl

private lemma exp_coord_ofReal (x : ℝ) :
    Complex.exp ((x : ℂ) * (Real.log (Real.log 2) : ℂ)) *
        (tetInitCoord (Real.sqrt 2) : ℂ) = (rCoord x : ℂ) := by
  rw [rCoord, ← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm (tetInitCoord (Real.sqrt 2)),
    Complex.ofReal_mul]

/-- Exact series representation of `tetReal x` for `-1 < x`. -/
theorem tetReal_eq {x : ℝ} (hx : -1 < x) :
    tetReal x = 2 - tetInvRealSum (Real.sqrt 2) (rCoord x) := by
  have hrad : ENNReal.ofReal |rCoord x| < (tetInvSeries (Real.sqrt 2)).radius := by
    rw [abs_of_nonneg (rCoord_pos x).le]; exact rCoord_rad hx
  have hsum_c : (∑' n : ℕ, (tetInvSeriesCoeff (Real.sqrt 2) n : ℂ) *
      (Complex.exp ((x : ℂ) * (Real.log (tetMultiplier (Real.sqrt 2)) : ℂ)) *
        (tetInitCoord (Real.sqrt 2) : ℂ)) ^ n) =
      tetInvSum (Real.sqrt 2) (rCoord x : ℂ) := by
    rw [tetInvSum_def, tetMultiplier_sqrt_two, exp_coord_ofReal]
  rw [tetReal_def, tet_def, tetFixedPt_sqrt_two, hsum_c,
    tetInvSum_ofReal sqrt_two_gt_one sqrt_two_lt_etaThreshold hrad]
  simp

/-- Summability of `n ↦ n^p * a_n * r^n` for `0 ≤ r` with `(5/4) * r < 1`. -/
theorem summable_pow_mul_coeff {r : ℝ} (hr0 : 0 ≤ r) (hr : 5 / 4 * r < 1) (p : ℕ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ p * tetInvSeriesCoeff (Real.sqrt 2) n * r ^ n := by
  have hnorm : ‖5 / 4 * r‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; exact hr
  have hs := summable_pow_mul_geometric_of_norm_lt_one p hnorm
  refine (hs.mul_left (4 / 5 : ℝ)).of_nonneg_of_le (fun _ ↦ by
    exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (tetInvSeriesCoeff_nonneg sqrt_two_gt_one sqrt_two_lt_etaThreshold _))
      (pow_nonneg hr0 _)) fun n ↦ ?_
  rcases n with _ | n
  · simp
  · have ha := tetInvSeriesCoeff_sqrt_two_le (Nat.succ_pos n)
    have hpow : (4 / 5 : ℝ) * (5 / 4 * r) ^ (n + 1) = (5 / 4 : ℝ) ^ n * r ^ (n + 1) := by
      rw [mul_pow, pow_succ']; ring
    have hmul : ((n + 1 : ℕ) : ℝ) ^ p * tetInvSeriesCoeff (Real.sqrt 2) (n + 1) * r ^ (n + 1) ≤
        ((n + 1 : ℕ) : ℝ) ^ p * (5 / 4 : ℝ) ^ n * r ^ (n + 1) := by
      gcongr; simpa using ha
    calc ((n + 1 : ℕ) : ℝ) ^ p * tetInvSeriesCoeff (Real.sqrt 2) (n + 1) * r ^ (n + 1)
        ≤ ((n + 1 : ℕ) : ℝ) ^ p * ((5 / 4 : ℝ) ^ n * r ^ (n + 1)) := by
          linarith [show ((n + 1 : ℕ) : ℝ) ^ p * (5 / 4 : ℝ) ^ n * r ^ (n + 1) =
            ((n + 1 : ℕ) : ℝ) ^ p * ((5 / 4 : ℝ) ^ n * r ^ (n + 1)) by ring]
      _ = (4 / 5 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ p * (5 / 4 * r) ^ (n + 1)) := by
          rw [← hpow]; ring

private lemma summable_descFactorial_sqrt_two {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ENNReal.ofReal r < (tetInvSeries (Real.sqrt 2)).radius) (n : ℕ) :
    Summable fun k : ℕ ↦ (k.descFactorial n : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) k *
      r ^ (k - n) := by
  let p := tetInvSeries (Real.sqrt 2)
  have hmem : (r : ℂ) ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hr0]; exact hr
  have hsum_c := ContinuousMultilinearMap.hasSum_eval
    ((p.hasFPowerSeriesOnBall_changeOrigin n
      (tetInvRadius_pos sqrt_two_gt_one sqrt_two_lt_etaThreshold)).hasSum hmem)
    fun _ ↦ (1 : ℂ)
  have hsum_r : Summable fun l : ℕ ↦
      ((n + l).choose l : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) (n + l) * r ^ l := by
    refine (Complex.reCLM.hasSum hsum_c).summable.congr fun l ↦ ?_
    have heval : ((p.changeOriginSeries n l (fun _ ↦ (r : ℂ))) fun _ ↦ 1) =
        ((n + l).choose l : ℂ) *
          ((tetInvSeriesCoeff (Real.sqrt 2) (n + l) : ℂ) * (r : ℂ) ^ l) := by
      rw [show p = FormalMultilinearSeries.ofScalars ℂ
        fun k ↦ (tetInvSeriesCoeff (Real.sqrt 2) k : ℂ) from tetInvSeries_def (Real.sqrt 2),
        FormalMultilinearSeries.changeOriginSeries_ofScalars_apply]
      simp [nsmul_eq_mul, smul_eq_mul, mul_comm, mul_left_comm]
    have hcast : ((n + l).choose l : ℂ) *
        ((tetInvSeriesCoeff (Real.sqrt 2) (n + l) : ℂ) * (r : ℂ) ^ l) =
        ((((n + l).choose l : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) (n + l) *
          r ^ l : ℝ) : ℂ) := by
      push_cast; ring
    simp only [Complex.reCLM_apply, heval, hcast, Complex.ofReal_re]
  have hsum_shift : Summable fun l : ℕ ↦
      (((l + n).descFactorial n : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) (l + n) *
        r ^ ((l + n) - n)) := by
    refine (hsum_r.mul_left (n.factorial : ℝ)).congr fun l ↦ ?_
    rw [add_comm l n, Nat.add_sub_cancel_left, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.choose_symm_add]
    push_cast; ring
  refine (Function.Injective.summable_iff (add_left_injective n) fun k hk ↦ ?_).mp hsum_shift
  have hlt : k < n := not_le.mp fun h ↦ hk ⟨k - n, Nat.sub_add_cancel h⟩
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]

private lemma re_iteratedDeriv_tetInvSum_sqrt_two {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ENNReal.ofReal r < (tetInvSeries (Real.sqrt 2)).radius) (n : ℕ) :
    (iteratedDeriv n (tetInvSum (Real.sqrt 2)) (r : ℂ)).re =
      ∑' k : ℕ, (k.descFactorial n : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) k * r ^ (k - n) := by
  have hmem_e : ‖(r : ℂ)‖ₑ < (tetInvSeries (Real.sqrt 2)).radius := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr
  have hfps : HasFPowerSeriesOnBall (tetInvSum (Real.sqrt 2))
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦ (tetInvSeriesCoeff (Real.sqrt 2) k : ℂ))
      0 (tetInvSeries (Real.sqrt 2)).radius := by
    simpa [tetInvSeries_def] using
      hasFPowerSeriesOnBall_tetInvSum sqrt_two_gt_one sqrt_two_lt_etaThreshold
  have hit := hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow hmem_e n
  have hs := summable_descFactorial_sqrt_two hr0 hr n
  have hts : (∑' k : ℕ, (k.descFactorial n : ℂ) * (tetInvSeriesCoeff (Real.sqrt 2) k : ℂ) *
      (r : ℂ) ^ (k - n)) =
      ((∑' k : ℕ, (k.descFactorial n : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) k *
        r ^ (k - n) : ℝ) : ℂ) := by
    simpa using (Complex.ofRealCLM.hasSum hs.hasSum).tsum_eq
  rw [hit, hts, Complex.ofReal_re]

/-- Exact derivative formula for `tetReal` on `(-1, ∞)`. -/
theorem deriv_tetReal_eq {x : ℝ} (hx : -1 < x) :
    deriv tetReal x = (-Real.log (Real.log 2)) *
      ∑' n : ℕ, (n : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) n * (rCoord x) ^ n := by
  have hα1 := sqrt_two_gt_one
  have hαη := sqrt_two_lt_etaThreshold
  have han := analyticOnNhd_tet hα1 hαη
  have hdiff : HasDerivAt tetReal (deriv (tet (Real.sqrt 2)) (x : ℂ)).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (han (x : ℂ) (by simpa using hx)).differentiableAt.hasDerivAt.comp_ofReal
  have hanS := (hasFPowerSeriesOnBall_tetInvSum hα1 hαη).analyticOnNhd
  have hrad := rCoord_rad hx
  have hmem_e : (rCoord x : ℂ) ∈ Metric.eball 0 (tetInvSeries (Real.sqrt 2)).radius := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (rCoord_pos x).le]
    exact hrad
  have hcoord_d : HasDerivAt
      (fun z : ℂ ↦ Complex.exp (z * (Real.log (tetMultiplier (Real.sqrt 2)) : ℂ)) *
        (tetInitCoord (Real.sqrt 2) : ℂ))
      ((Real.log (Real.log 2) : ℂ) * (rCoord x : ℂ)) (x : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ ↦ w * (Real.log (Real.log 2) : ℂ))
        (Real.log (Real.log 2) : ℂ) (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).mul_const _
    have hc := (h1.cexp).mul_const (tetInitCoord (Real.sqrt 2) : ℂ)
    rw [tetMultiplier_sqrt_two]
    refine hc.congr_deriv ?_
    calc Complex.exp ((x : ℂ) * (Real.log (Real.log 2) : ℂ)) * (Real.log (Real.log 2) : ℂ) *
          (tetInitCoord (Real.sqrt 2) : ℂ)
        = (Real.log (Real.log 2) : ℂ) *
          (Complex.exp ((x : ℂ) * (Real.log (Real.log 2) : ℂ)) *
            (tetInitCoord (Real.sqrt 2) : ℂ)) := by ring
      _ = (Real.log (Real.log 2) : ℂ) * (rCoord x : ℂ) := by rw [exp_coord_ofReal]
  have hS_d : HasDerivAt (tetInvSum (Real.sqrt 2))
      (deriv (tetInvSum (Real.sqrt 2)) (rCoord x : ℂ)) (rCoord x : ℂ) :=
    (hanS _ hmem_e).differentiableAt.hasDerivAt
  have hS_d' : HasDerivAt (tetInvSum (Real.sqrt 2))
      (deriv (tetInvSum (Real.sqrt 2)) (rCoord x : ℂ))
      (Complex.exp ((x : ℂ) * (Real.log (tetMultiplier (Real.sqrt 2)) : ℂ)) *
        (tetInitCoord (Real.sqrt 2) : ℂ)) := by
    rwa [tetMultiplier_sqrt_two, exp_coord_ofReal]
  have hcomp_d := (hS_d'.comp (x : ℂ) hcoord_d).const_sub (tetFixedPt (Real.sqrt 2) : ℂ)
  have hfn_eq : (fun z : ℂ ↦ (tetFixedPt (Real.sqrt 2) : ℂ) -
      tetInvSum (Real.sqrt 2)
        (Complex.exp (z * (Real.log (tetMultiplier (Real.sqrt 2)) : ℂ)) *
          (tetInitCoord (Real.sqrt 2) : ℂ))) = tet (Real.sqrt 2) := by
    ext z; rw [tet_def, tetInvSum_def]
  simp_rw [Function.comp_def] at hcomp_d
  rw [hfn_eq] at hcomp_d
  rw [hdiff.deriv, hcomp_d.deriv]
  have hre : -(deriv (tetInvSum (Real.sqrt 2)) (rCoord x : ℂ) *
      ((Real.log (Real.log 2) : ℂ) * (rCoord x : ℂ))) =
      ((-Real.log (Real.log 2) : ℝ) : ℂ) *
        ((rCoord x : ℂ) * deriv (tetInvSum (Real.sqrt 2)) (rCoord x : ℂ)) := by
    push_cast; ring
  rw [hre, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    ← iteratedDeriv_one (f := tetInvSum (Real.sqrt 2)),
    re_iteratedDeriv_tetInvSum_sqrt_two (rCoord_pos x).le hrad 1]
  congr 1
  have hs1d := summable_descFactorial_sqrt_two (rCoord_pos x).le hrad 1
  rw [← hs1d.tsum_mul_left (rCoord x)]
  refine tsum_congr fun n ↦ ?_
  rcases n with _ | n
  · simp
  · simp only [Nat.descFactorial_one, Nat.add_sub_cancel, Nat.cast_succ]
    rw [pow_succ']; ring

/-- Exact second-derivative formula for `tetReal` on `(-1, ∞)`. -/
theorem deriv2_tetReal_eq {x : ℝ} (hx : -1 < x) :
    deriv (deriv tetReal) x = -(Real.log (Real.log 2)) ^ 2 *
      ∑' n : ℕ, (n : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) n * (rCoord x) ^ n := by
  have hα1 := sqrt_two_gt_one
  have hαη := sqrt_two_lt_etaThreshold
  have han := analyticOnNhd_tet hα1 hαη
  have hrad := rCoord_rad hx
  have hS'_re := re_iteratedDeriv_tetInvSum_sqrt_two (rCoord_pos x).le hrad 1
  have hS''_re := re_iteratedDeriv_tetInvSum_sqrt_two (rCoord_pos x).le hrad 2
  rw [iteratedDeriv_one] at hS'_re
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hS''_re
  have hev_d : deriv tetReal =ᶠ[𝓝 x] fun t : ℝ ↦ (deriv (tet (Real.sqrt 2)) (t : ℂ)).re := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (han (t : ℂ) (by simpa using ht)).differentiableAt.hasDerivAt.comp_ofReal).deriv
  have hdiff2 : HasDerivAt (fun z ↦ deriv (tet (Real.sqrt 2)) z)
      (deriv (fun z ↦ deriv (tet (Real.sqrt 2)) z) (x : ℂ)) (x : ℂ) :=
    (han.deriv (x : ℂ) (by simpa using hx)).differentiableAt.hasDerivAt
  have hre2 : HasDerivAt (fun t : ℝ ↦ (deriv (tet (Real.sqrt 2)) (t : ℂ)).re)
      (deriv (fun z ↦ deriv (tet (Real.sqrt 2)) z) (x : ℂ)).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdiff2.comp_ofReal
  have hev_tet_d : (fun z : ℂ ↦ deriv (tet (Real.sqrt 2)) z) =ᶠ[𝓝 (x : ℂ)]
      fun z : ℂ ↦ -(Real.log (Real.log 2) : ℂ) *
        ((Complex.exp (z * (Real.log (Real.log 2) : ℂ)) * (tetInitCoord (Real.sqrt 2) : ℂ)) *
          deriv (tetInvSum (Real.sqrt 2))
            (Complex.exp (z * (Real.log (Real.log 2) : ℂ)) *
              (tetInitCoord (Real.sqrt 2) : ℂ))) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simpa using hx : -1 < (x : ℂ).re)] with z hz
    have hcoord_mem : Complex.exp (z * (Real.log (Real.log 2) : ℂ)) *
        (tetInitCoord (Real.sqrt 2) : ℂ) ∈ Metric.eball 0 (tetInvSeries (Real.sqrt 2)).radius := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_mul, Complex.norm_exp,
        Complex.norm_real, Real.norm_of_nonneg (tetInitCoord_pos hα1 hαη).le,
        show (z * (Real.log (Real.log 2) : ℂ)).re = z.re * Real.log (Real.log 2) by simp]
      have hlog_neg : Real.log (Real.log 2) < 0 :=
        Real.log_neg (by linarith [Real.log_two_gt_d9]) (by linarith [Real.log_two_lt_d9])
      have hexp_lt : Real.exp (z.re * Real.log (Real.log 2)) < (Real.log 2)⁻¹ := by
        calc Real.exp (z.re * Real.log (Real.log 2))
            < Real.exp (-Real.log (Real.log 2)) := Real.exp_lt_exp.mpr (by nlinarith)
          _ = (Real.log 2)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by linarith [Real.log_two_gt_d9])]
      have hlt : Real.exp (z.re * Real.log (Real.log 2)) * tetInitCoord (Real.sqrt 2) <
          tetInitCoord (Real.sqrt 2) / tetMultiplier (Real.sqrt 2) := by
        rw [tetMultiplier_sqrt_two, div_eq_inv_mul]
        exact mul_lt_mul_of_pos_right hexp_lt (tetInitCoord_pos hα1 hαη)
      have hdiv_rad : ENNReal.ofReal (tetInitCoord (Real.sqrt 2) / tetMultiplier (Real.sqrt 2)) <
          (tetInvSeries (Real.sqrt 2)).radius := by
        rw [tetInvSeries_def]
        exact tetInitCoord_div_lt_radius hα1 hαη
      have hdiv_pos : 0 < tetInitCoord (Real.sqrt 2) / tetMultiplier (Real.sqrt 2) :=
        div_pos (tetInitCoord_pos hα1 hαη) (tetMultiplier_pos hα1 hαη)
      exact ((ENNReal.ofReal_lt_ofReal_iff hdiv_pos).mpr hlt).trans hdiv_rad
    have hS_d := ((hasFPowerSeriesOnBall_tetInvSum hα1 hαη).analyticOnNhd _
      hcoord_mem).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun w : ℂ ↦ w * (Real.log (Real.log 2) : ℂ))
        (Real.log (Real.log 2) : ℂ) z := by simpa using (hasDerivAt_id z).mul_const _
    have hc := (h1.cexp).mul_const (tetInitCoord (Real.sqrt 2) : ℂ)
    have hcomp := (hS_d.comp z hc).const_sub (2 : ℂ)
    have hfn : (fun w : ℂ ↦ (2 : ℂ) - tetInvSum (Real.sqrt 2)
        (Complex.exp (w * (Real.log (Real.log 2) : ℂ)) *
          (tetInitCoord (Real.sqrt 2) : ℂ))) = tet (Real.sqrt 2) := by
      ext w; rw [tet_def, tetFixedPt_sqrt_two, tetMultiplier_sqrt_two, tetInvSum_def]
      norm_cast
    simp_rw [Function.comp_def] at hcomp
    rw [hfn] at hcomp
    rw [hcomp.deriv]; ring
  have hanS := (hasFPowerSeriesOnBall_tetInvSum hα1 hαη).analyticOnNhd
  have hmem_e : (rCoord x : ℂ) ∈ Metric.eball 0 (tetInvSeries (Real.sqrt 2)).radius := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (rCoord_pos x).le]
    exact hrad
  have hcoord_d : HasDerivAt
      (fun z : ℂ ↦ Complex.exp (z * (Real.log (Real.log 2) : ℂ)) *
        (tetInitCoord (Real.sqrt 2) : ℂ))
      ((Real.log (Real.log 2) : ℂ) * (rCoord x : ℂ)) (x : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ ↦ w * (Real.log (Real.log 2) : ℂ))
        (Real.log (Real.log 2) : ℂ) (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).mul_const _
    refine ((h1.cexp).mul_const (tetInitCoord (Real.sqrt 2) : ℂ)).congr_deriv ?_
    calc Complex.exp ((x : ℂ) * (Real.log (Real.log 2) : ℂ)) * (Real.log (Real.log 2) : ℂ) *
          (tetInitCoord (Real.sqrt 2) : ℂ)
        = (Real.log (Real.log 2) : ℂ) *
          (Complex.exp ((x : ℂ) * (Real.log (Real.log 2) : ℂ)) *
            (tetInitCoord (Real.sqrt 2) : ℂ)) := by ring
      _ = (Real.log (Real.log 2) : ℂ) * (rCoord x : ℂ) := by rw [exp_coord_ofReal]
  have hS'_d : HasDerivAt (deriv (tetInvSum (Real.sqrt 2)))
      (deriv (deriv (tetInvSum (Real.sqrt 2))) (rCoord x : ℂ))
      (Complex.exp ((x : ℂ) * (Real.log (Real.log 2) : ℂ)) *
        (tetInitCoord (Real.sqrt 2) : ℂ)) := by
    rw [exp_coord_ofReal]
    exact (hanS _ hmem_e).deriv.differentiableAt.hasDerivAt
  have hrhs_d := (hcoord_d.mul (hS'_d.comp (x : ℂ) hcoord_d)).const_mul
    (-(Real.log (Real.log 2) : ℂ))
  have hd2_c : deriv (fun z ↦ deriv (tet (Real.sqrt 2)) z) (x : ℂ) =
      ((-(Real.log (Real.log 2) ^ 2) : ℝ) : ℂ) *
        ((rCoord x : ℂ) * deriv (tetInvSum (Real.sqrt 2)) (rCoord x : ℂ) +
          (rCoord x : ℂ) ^ 2 * deriv (deriv (tetInvSum (Real.sqrt 2))) (rCoord x : ℂ)) := by
    have hd := hrhs_d.deriv
    dsimp only [Pi.mul_apply, Function.comp_apply] at hd
    rw [exp_coord_ofReal] at hd
    rw [hev_tet_d.deriv_eq, hd]; push_cast; ring
  rw [hev_d.deriv_eq, hre2.deriv, hd2_c]
  simp only [Complex.re_ofReal_mul, Complex.add_re, ← Complex.ofReal_pow]
  rw [hS'_re, hS''_re]
  congr 1
  have hs1 := summable_descFactorial_sqrt_two (rCoord_pos x).le hrad 1
  have hs2 := summable_descFactorial_sqrt_two (rCoord_pos x).le hrad 2
  rw [← hs1.tsum_mul_left (rCoord x), ← hs2.tsum_mul_left ((rCoord x) ^ 2),
    ← (hs1.mul_left (rCoord x)).tsum_add (hs2.mul_left ((rCoord x) ^ 2))]
  refine tsum_congr fun k ↦ ?_
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [Nat.descFactorial_one, Nat.descFactorial_succ, Nat.descFactorial_one,
      show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega]
    have hp1 : rCoord x * rCoord x ^ (k + 1) = rCoord x ^ (k + 1 + 1) := by ring
    have hp2 : rCoord x ^ 2 * rCoord x ^ k = rCoord x ^ (k + 1 + 1) := by ring
    push_cast
    calc rCoord x * (((k : ℝ) + 1 + 1) * tetInvSeriesCoeff (Real.sqrt 2) (k + 1 + 1) *
            rCoord x ^ (k + 1)) +
          rCoord x ^ 2 * ((((k : ℝ) + 1) * ((k : ℝ) + 1 + 1)) *
            tetInvSeriesCoeff (Real.sqrt 2) (k + 1 + 1) * rCoord x ^ k)
        = ((k : ℝ) + 1 + 1) * tetInvSeriesCoeff (Real.sqrt 2) (k + 1 + 1) *
            (rCoord x * rCoord x ^ (k + 1)) +
          (((k : ℝ) + 1) * ((k : ℝ) + 1 + 1)) * tetInvSeriesCoeff (Real.sqrt 2) (k + 1 + 1) *
            (rCoord x ^ 2 * rCoord x ^ k) := by ring
      _ = ((k : ℝ) + 1 + 1) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) (k + 1 + 1) *
            rCoord x ^ (k + 1 + 1) := by rw [hp1, hp2]; ring

/-! ### 3. Pure-`ℕ` fixed-point Horner arithmetic and coefficient table certificate -/

/-- Fixed-point denominator $D = 10^{11}$. -/
@[expose] def certScale : ℕ := 100000000000

/-- Fixed-point rounded-down multiplication $\lfloor ab / D \rfloor$. -/
@[expose] def fmulLo (a b : ℕ) : ℕ := (a * b) / certScale

/-- Fixed-point rounded-up multiplication $\lceil ab / D \rceil$. -/
@[expose] def fmulHi (a b : ℕ) : ℕ := (a * b + certScale - 1) / certScale

/-- Fixed-point rounded-down division $\lfloor a D / b \rfloor$. -/
@[expose] def fdivLo (a b : ℕ) : ℕ := (a * certScale) / b

/-- Fixed-point rounded-up division $\lceil a D / b \rceil$. -/
@[expose] def fdivHi (a b : ℕ) : ℕ := (a * certScale + b - 1) / b

/-- Positivity of `certScale` in `ℝ`. -/
theorem certScale_pos : (0 : ℝ) < (certScale : ℝ) := by norm_num [certScale]

/-- Soundness of `fmulLo`: `(fmulLo a b : ℝ) / D ≤ (a / D) * (b / D)`. -/
theorem fmulLo_le (a b : ℕ) :
    (fmulLo a b : ℝ) / certScale ≤ ((a : ℝ) / certScale) * ((b : ℝ) / certScale) := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  rw [div_mul_div_comm, div_le_div_iff₀ hD (mul_pos hD hD)]
  have hdiv : ((fmulLo a b * certScale : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a * b) certScale
  push_cast at hdiv
  nlinarith

/-- Soundness of `fmulHi`: `(a / D) * (b / D) ≤ (fmulHi a b : ℝ) / D`. -/
theorem le_fmulHi (a b : ℕ) :
    ((a : ℝ) / certScale) * ((b : ℝ) / certScale) ≤ (fmulHi a b : ℝ) / certScale := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hD hD) hD]
  have hD_pos : 0 < certScale := by norm_num [certScale]
  have hdiv : a * b ≤ fmulHi a b * certScale := by
    have hlt := Nat.lt_div_mul_add hD_pos (a := a * b + certScale - 1)
    rw [← show fmulHi a b = (a * b + certScale - 1) / certScale from rfl] at hlt
    omega
  have hdivR : ((a * b : ℕ) : ℝ) ≤ ((fmulHi a b * certScale : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  push_cast at hdivR
  nlinarith

/-- Soundness of `fdivLo`: `(fdivLo a b : ℝ) / D ≤ (a / D) / (b / D)` for `0 < b`. -/
theorem fdivLo_le {a b : ℕ} (hb : 0 < b) :
    (fdivLo a b : ℝ) / certScale ≤ ((a : ℝ) / certScale) / ((b : ℝ) / certScale) := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_div_div_cancel_right₀ hD.ne', div_le_div_iff₀ hD hbR]
  have hdiv : ((fdivLo a b * b : ℕ) : ℝ) ≤ ((a * certScale : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a * certScale) b
  push_cast at hdiv
  exact hdiv

/-- Soundness of `fdivHi`: `(a / D) / (b / D) ≤ (fdivHi a b : ℝ) / D` for `0 < b`. -/
theorem le_fdivHi {a b : ℕ} (hb : 0 < b) :
    ((a : ℝ) / certScale) / ((b : ℝ) / certScale) ≤ (fdivHi a b : ℝ) / certScale := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_div_div_cancel_right₀ hD.ne', div_le_div_iff₀ hbR hD]
  have hdiv : a * certScale ≤ fdivHi a b * b := by
    have hlt := Nat.lt_div_mul_add hb (a := a * certScale + b - 1)
    rw [← show fdivHi a b = (a * certScale + b - 1) / b from rfl] at hlt
    omega
  exact_mod_cast hdiv

/-- Lower-bounding Horner iteration step for $\exp(x)$ starting at term $1/k$. -/
@[expose] def expStepLo (u : ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => certScale
  | r + 1 => certScale + (u * expStepLo u (k + 1) r) / (k * certScale)

/-- Upper-bounding Horner iteration step for $\exp(x)$ starting at term $1/k$. -/
@[expose] def expStepHi (u : ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => certScale
  | r + 1 => certScale + (u * expStepHi u (k + 1) r + k * certScale - 1) / (k * certScale)

/-- Lower bound for $\exp(u / D)$ on $[0, 1]$ using 15 Taylor terms. -/
@[expose] def expPosHorner15Lo (u : ℕ) : ℕ := expStepLo u 1 14

/-- Upper bound for $\exp(u / D)$ on $[0, 1]$ using 15 Taylor terms plus Lagrange remainder. -/
@[expose] def expPosHorner15Hi (u : ℕ) : ℕ := expStepHi u 1 14 + 1

/-- Lower bound for $\exp(-u / D)$ on $[0, 1]$. -/
@[expose] def expNegHorner15Lo (u : ℕ) : ℕ := fdivLo certScale (expPosHorner15Hi u)

/-- Upper bound for $\exp(-u / D)$ on $[0, 1]$. -/
@[expose] def expNegHorner15Hi (u : ℕ) : ℕ := fdivHi certScale (expPosHorner15Lo u)

/-- Lower bound for $\exp(-u / D)$ on $[0, 2]$ by halving `exp(-u/2)^2`. -/
@[expose] def expNegHalfHorner15Lo (u : ℕ) : ℕ :=
  let a := expNegHorner15Lo ((u + 1) / 2)
  fmulLo a a

/-- Upper bound for $\exp(-u / D)$ on $[0, 2]$ by halving `exp(-u/2)^2`. -/
@[expose] def expNegHalfHorner15Hi (u : ℕ) : ℕ :=
  let a := expNegHorner15Hi (u / 2)
  fmulHi a a

/-- Lower bound for $\exp(-x u / D^2)$ when $x u / D^2 \in [0, 2]$. -/
@[expose] def expNegScaledLo (xHi uHi : ℕ) : ℕ :=
  expNegHalfHorner15Lo (fmulHi xHi uHi)

/-- Upper bound for $\exp(-x u / D^2)$ when $x u / D^2 \in [0, 2]$. -/
@[expose] def expNegScaledHi (xLo uLo : ℕ) : ℕ :=
  expNegHalfHorner15Hi (fmulLo xLo uLo)

private noncomputable def expHornerReal (x : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => 1 + (x / (k : ℝ)) * expHornerReal x (k + 1) r

private lemma expHornerReal_eq_sum (x : ℝ) :
    ∀ (r k : ℕ), 1 ≤ k →
      expHornerReal x k r =
        ((k - 1).factorial : ℝ) *
          ∑ j ∈ Finset.range (r + 1), x ^ j / ((k - 1 + j).factorial : ℝ)
  | 0, k, hk => by
    simp [expHornerReal, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  | r + 1, k, hk => by
    rw [expHornerReal, expHornerReal_eq_sum x r (k + 1) (by omega), Nat.add_sub_cancel]
    have hfac_k : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      have hnat : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      exact_mod_cast hnat
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc 1 + (x / (k : ℝ)) * (((k.factorial : ℝ)) *
            ∑ j ∈ Finset.range (r + 1), x ^ j / ((k + j).factorial : ℝ))
        = 1 + ((k - 1).factorial : ℝ) *
            ∑ j ∈ Finset.range (r + 1),
              x ^ (j + 1) / ((k - 1 + (j + 1)).factorial : ℝ) := by
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hfac_k, show k - 1 + (j + 1) = k + j by omega, pow_succ]
          field_simp [hk_ne]
      _ = ((k - 1).factorial : ℝ) * (x ^ 0 / ((k - 1 + 0).factorial : ℝ)) +
            ((k - 1).factorial : ℝ) *
              ∑ j ∈ Finset.range (r + 1),
                x ^ (j + 1) / ((k - 1 + (j + 1)).factorial : ℝ) := by
          rw [pow_zero, add_zero, one_div, mul_inv_cancel₀ hfac_ne]
      _ = ((k - 1).factorial : ℝ) *
            ∑ j ∈ Finset.range (r + 2), x ^ j / ((k - 1 + j).factorial : ℝ) := by
          rw [← mul_add, add_comm (x ^ 0 / ((k - 1 + 0).factorial : ℝ))]
          congr 1
          exact (Finset.sum_range_succ' (fun j ↦ x ^ j / ((k - 1 + j).factorial : ℝ)) (r + 1)).symm

private lemma expHornerReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∀ (r k : ℕ), 0 ≤ expHornerReal x k r
  | 0, _ => by simp [expHornerReal]
  | r + 1, k => by
    rw [expHornerReal]
    exact add_nonneg zero_le_one
      (mul_nonneg (div_nonneg hx (Nat.cast_nonneg _)) (expHornerReal_nonneg hx r (k + 1)))

private lemma expStepLo_le {u : ℕ} {x : ℝ} (hx : (u : ℝ) / certScale ≤ x) :
    ∀ (r k : ℕ), 1 ≤ k →
      (expStepLo u k r : ℝ) / certScale ≤ expHornerReal x k r
  | 0, k, _ => by simp [expStepLo, expHornerReal, certScale_pos.ne']
  | r + 1, k, hk => by
    have hD : (0 : ℝ) < certScale := certScale_pos
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have ih := expStepLo_le hx r (k + 1) (by omega)
    have hdiv : (((u * expStepLo u (k + 1) r) / (k * certScale) : ℕ) : ℝ) ≤
        ((u : ℝ) * (expStepLo u (k + 1) r : ℝ)) / ((k : ℝ) * certScale) := by
      have h1 : (((u * expStepLo u (k + 1) r) / (k * certScale) * (k * certScale) : ℕ) : ℝ) ≤
          ((u * expStepLo u (k + 1) r : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self _ _
      push_cast at h1
      exact (le_div_iff₀ (mul_pos hkR hD)).mpr h1
    rw [expStepLo, expHornerReal, Nat.cast_add, add_div, div_self hD.ne']
    have hstep : (((u * expStepLo u (k + 1) r) / (k * certScale) : ℕ) : ℝ) / certScale ≤
        (x / (k : ℝ)) * expHornerReal x (k + 1) r := by
      calc (((u * expStepLo u (k + 1) r) / (k * certScale) : ℕ) : ℝ) / certScale
          ≤ (((u : ℝ) * (expStepLo u (k + 1) r : ℝ)) / ((k : ℝ) * certScale)) / certScale :=
            div_le_div_of_nonneg_right hdiv hD.le
        _ = (((u : ℝ) / certScale) / (k : ℝ)) * ((expStepLo u (k + 1) r : ℝ) / certScale) := by
            ring
        _ ≤ (x / (k : ℝ)) * expHornerReal x (k + 1) r := by
            have hu_nn : 0 ≤ (u : ℝ) / certScale := by positivity
            exact mul_le_mul (div_le_div_of_nonneg_right hx hkR.le) ih (by positivity)
              (div_nonneg (hu_nn.trans hx) hkR.le)
    linarith

private lemma le_expStepHi {u : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ (u : ℝ) / certScale) :
    ∀ (r k : ℕ), 1 ≤ k →
      expHornerReal x k r ≤ (expStepHi u k r : ℝ) / certScale
  | 0, k, _ => by simp [expStepHi, expHornerReal, certScale_pos.ne']
  | r + 1, k, hk => by
    have hD : (0 : ℝ) < certScale := certScale_pos
    have hD_pos : 0 < certScale := by norm_num [certScale]
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have ih := le_expStepHi hx0 hx r (k + 1) (by omega)
    have hdiv : ((u : ℝ) * (expStepHi u (k + 1) r : ℝ)) / ((k : ℝ) * certScale) ≤
        (((u * expStepHi u (k + 1) r + k * certScale - 1) / (k * certScale) : ℕ) : ℝ) := by
      have hkD : 0 < k * certScale := mul_pos hk hD_pos
      have hlt := Nat.lt_div_mul_add hkD (a := u * expStepHi u (k + 1) r + k * certScale - 1)
      have hnat : u * expStepHi u (k + 1) r ≤
          ((u * expStepHi u (k + 1) r + k * certScale - 1) / (k * certScale)) *
            (k * certScale) := by omega
      have hR : ((u * expStepHi u (k + 1) r : ℕ) : ℝ) ≤
          ((((u * expStepHi u (k + 1) r + k * certScale - 1) / (k * certScale)) *
            (k * certScale) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hR
      exact (div_le_iff₀ (mul_pos hkR hD)).mpr hR
    rw [expStepHi, expHornerReal, Nat.cast_add, add_div, div_self hD.ne']
    have hstep : (x / (k : ℝ)) * expHornerReal x (k + 1) r ≤
        (((u * expStepHi u (k + 1) r + k * certScale - 1) / (k * certScale) : ℕ) : ℝ) /
          certScale := by
      calc (x / (k : ℝ)) * expHornerReal x (k + 1) r
          ≤ (((u : ℝ) / certScale) / (k : ℝ)) * ((expStepHi u (k + 1) r : ℝ) / certScale) :=
            mul_le_mul (div_le_div_of_nonneg_right hx hkR.le) ih
              (expHornerReal_nonneg hx0 r (k + 1)) (by positivity)
        _ = (((u : ℝ) * (expStepHi u (k + 1) r : ℝ)) / ((k : ℝ) * certScale)) / certScale := by
            ring
        _ ≤ (((u * expStepHi u (k + 1) r + k * certScale - 1) / (k * certScale) : ℕ) : ℝ) /
              certScale := div_le_div_of_nonneg_right hdiv hD.le
    linarith

private lemma expPosHorner15Lo_le {u : ℕ} {x : ℝ} (hx : (u : ℝ) / certScale ≤ x) :
    (expPosHorner15Lo u : ℝ) / certScale ≤ Real.exp x := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have h1 := expStepLo_le hx 14 1 le_rfl
  rw [expHornerReal_eq_sum x 14 1 le_rfl] at h1
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, zero_add, one_mul] at h1
  exact h1.trans (Real.sum_le_exp_of_nonneg hx0 15)

private lemma le_expPosHorner15Hi {u : ℕ} {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ (u : ℝ) / certScale) (hx1 : x ≤ 1) :
    Real.exp x ≤ (expPosHorner15Hi u : ℝ) / certScale := by
  have hb := Real.exp_bound' hx0 hx1 (n := 15) (by omega)
  have hrem : x ^ 15 * ((15 : ℕ) + 1) / ((15 : ℕ).factorial * (15 : ℕ)) ≤
      (1 : ℝ) / certScale := by
    have hp15 : x ^ 15 ≤ 1 := pow_le_one₀ hx0 hx1
    have hnum : x ^ 15 * (((15 : ℕ) + 1 : ℕ) : ℝ) ≤ 16 := by
      have : (((15 : ℕ) + 1 : ℕ) : ℝ) = 16 := by norm_num
      nlinarith
    have hfac : (16 : ℝ) * certScale ≤ ((15 : ℕ).factorial : ℝ) * ((15 : ℕ) : ℝ) := by
      norm_num [Nat.factorial, certScale]
    rw [div_le_div_iff₀ (by positivity) certScale_pos]
    calc x ^ 15 * ((15 : ℕ) + 1) * certScale
        ≤ 16 * certScale := by push_cast; nlinarith [certScale_pos]
      _ ≤ (15 : ℕ).factorial * (15 : ℕ) := hfac
      _ = 1 * ((15 : ℕ).factorial * (15 : ℕ)) := (one_mul _).symm
  have h1 := le_expStepHi hx0 hx 14 1 le_rfl
  rw [expHornerReal_eq_sum x 14 1 le_rfl] at h1
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, zero_add, one_mul] at h1
  rw [expPosHorner15Hi, Nat.cast_add, Nat.cast_one, add_div]
  linarith

private lemma expPosHorner15Lo_pos (u : ℕ) : 0 < expPosHorner15Lo u := by
  rw [expPosHorner15Lo, expStepLo]; norm_num [certScale]

private lemma expPosHorner15Hi_pos (u : ℕ) : 0 < expPosHorner15Hi u := by
  rw [expPosHorner15Hi]; omega

/-- Soundness of `expNegHorner15`: for `0 ≤ uLo / D ≤ x ≤ uHi / D ≤ 1`,
`expNegHorner15Lo uHi / D ≤ exp (-x) ≤ expNegHorner15Hi uLo / D`. -/
theorem expNegHorner15_bounds {uLo uHi : ℕ} {x : ℝ}
    (hxLo : (uLo : ℝ) / certScale ≤ x) (hxHi : x ≤ (uHi : ℝ) / certScale)
    (huHi : (uHi : ℝ) / certScale ≤ 1) :
    (expNegHorner15Lo uHi : ℝ) / certScale ≤ Real.exp (-x) ∧
      Real.exp (-x) ≤ (expNegHorner15Hi uLo : ℝ) / certScale := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hxLo
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hLo_pos : (0 : ℝ) < (expPosHorner15Lo uLo : ℝ) / certScale :=
    div_pos (by exact_mod_cast expPosHorner15Lo_pos uLo) hD
  have hHi_b := le_expPosHorner15Hi hx0 hxHi (hxHi.trans huHi)
  have hLo_b := expPosHorner15Lo_le hxLo
  rw [Real.exp_neg]
  refine ⟨?_, ?_⟩
  · have hinv : ((expPosHorner15Hi uHi : ℝ) / certScale)⁻¹ ≤ (Real.exp x)⁻¹ :=
      inv_anti₀ hexp_pos hHi_b
    have hf := fdivLo_le (a := certScale) (expPosHorner15Hi_pos uHi)
    rw [div_self hD.ne', one_div] at hf
    exact hf.trans hinv
  · have hinv : (Real.exp x)⁻¹ ≤ ((expPosHorner15Lo uLo : ℝ) / certScale)⁻¹ :=
      inv_anti₀ hLo_pos hLo_b
    have hf := le_fdivHi (a := certScale) (expPosHorner15Lo_pos uLo)
    rw [div_self hD.ne', one_div] at hf
    exact hinv.trans hf

/-- Soundness of `expNegHalfHorner15`: for `0 ≤ uLo / D ≤ x ≤ uHi / D ≤ 2`,
`expNegHalfHorner15Lo uHi / D ≤ exp (-x) ≤ expNegHalfHorner15Hi uLo / D`. -/
theorem expNegHalfHorner15_bounds {uLo uHi : ℕ} {x : ℝ}
    (hxLo : (uLo : ℝ) / certScale ≤ x) (hxHi : x ≤ (uHi : ℝ) / certScale)
    (huHi : uHi ≤ 2 * certScale) :
    (expNegHalfHorner15Lo uHi : ℝ) / certScale ≤ Real.exp (-x) ∧
      Real.exp (-x) ≤ (expNegHalfHorner15Hi uLo : ℝ) / certScale := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hx2Lo : ((uLo / 2 : ℕ) : ℝ) / certScale ≤ x / 2 := by
    have h : ((uLo / 2 : ℕ) : ℝ) ≤ (uLo : ℝ) / 2 := by
      have : ((uLo / 2 * 2 : ℕ) : ℝ) ≤ (uLo : ℝ) := by exact_mod_cast Nat.div_mul_le_self uLo 2
      push_cast at this; linarith
    calc ((uLo / 2 : ℕ) : ℝ) / certScale ≤ ((uLo : ℝ) / 2) / certScale :=
          div_le_div_of_nonneg_right h hD.le
      _ = ((uLo : ℝ) / certScale) / 2 := by ring
      _ ≤ x / 2 := by linarith
  have hx2Hi : x / 2 ≤ (((uHi + 1) / 2 : ℕ) : ℝ) / certScale := by
    have h : (uHi : ℝ) / 2 ≤ (((uHi + 1) / 2 : ℕ) : ℝ) := by
      have hdiv : uHi ≤ ((uHi + 1) / 2) * 2 := by omega
      have : (uHi : ℝ) ≤ ((((uHi + 1) / 2) * 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
      push_cast at this; linarith
    calc x / 2 ≤ ((uHi : ℝ) / certScale) / 2 := by linarith
      _ = ((uHi : ℝ) / 2) / certScale := by ring
      _ ≤ (((uHi + 1) / 2 : ℕ) : ℝ) / certScale := div_le_div_of_nonneg_right h hD.le
  have huHi2 : (((uHi + 1) / 2 : ℕ) : ℝ) / certScale ≤ 1 := by
    rw [div_le_one hD]
    exact_mod_cast (by omega : (uHi + 1) / 2 ≤ certScale)
  have huLo2 : (((uLo / 2 : ℕ) : ℝ) / certScale) ≤ 1 := by
    have hle : uLo ≤ uHi := by
      have : (uLo : ℝ) ≤ (uHi : ℝ) :=
        (div_le_div_iff_of_pos_right hD).mp (hxLo.trans hxHi)
      exact_mod_cast this
    rw [div_le_one hD]
    exact_mod_cast (by omega : uLo / 2 ≤ certScale)
  have hb := expNegHorner15_bounds hx2Lo hx2Hi huHi2
  have hexp_half : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_pos : 0 ≤ Real.exp (-(x / 2)) := (Real.exp_pos _).le
  rw [hexp_half]
  refine ⟨?_, ?_⟩
  · have hm := fmulLo_le (expNegHorner15Lo ((uHi + 1) / 2)) (expNegHorner15Lo ((uHi + 1) / 2))
    exact hm.trans (mul_le_mul hb.1 hb.1 (by positivity) (by positivity))
  · have hm := le_fmulHi (expNegHorner15Hi (uLo / 2)) (expNegHorner15Hi (uLo / 2))
    exact (mul_le_mul hb.2 hb.2 hexp_pos (by positivity)).trans hm

/-- Soundness of `expNegScaledLo`/`expNegScaledHi` for $\exp(-x u)$ when $0 \le x u \le 2$. -/
theorem expNegScaled_bounds {xLo xHi uLo uHi : ℕ} {x u : ℝ}
    (hxLo : (xLo : ℝ) / certScale ≤ x) (hxHi : x ≤ (xHi : ℝ) / certScale)
    (huLo : (uLo : ℝ) / certScale ≤ u) (huHi : u ≤ (uHi : ℝ) / certScale)
    (hprod : fmulHi xHi uHi ≤ 2 * certScale) :
    (expNegScaledLo xHi uHi : ℝ) / certScale ≤ Real.exp (-(x * u)) ∧
      Real.exp (-(x * u)) ≤ (expNegScaledHi xLo uLo : ℝ) / certScale := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hxLo
  have hu0 : 0 ≤ u := le_trans (by positivity) huLo
  have hpLo : (fmulLo xLo uLo : ℝ) / certScale ≤ x * u :=
    (fmulLo_le xLo uLo).trans (mul_le_mul hxLo huLo (by positivity) hx0)
  have hpHi : x * u ≤ (fmulHi xHi uHi : ℝ) / certScale :=
    (mul_le_mul hxHi huHi hu0 (by positivity)).trans (le_fmulHi xHi uHi)
  exact expNegHalfHorner15_bounds hpLo hpHi hprod

/-- Fixed-point lower bound for $\sqrt{2}$ at scale $10^{11}$. -/
@[expose] def sqrt2Lo : ℕ := 141421356237

/-- Fixed-point upper bound for $\sqrt{2}$ at scale $10^{11}$. -/
@[expose] def sqrt2Hi : ℕ := 141421356238

/-- Fixed-point lower bound for $\ln 2$ at scale $10^{11}$. -/
@[expose] def ln2Lo : ℕ := 69314718030

/-- Fixed-point upper bound for $\ln 2$ at scale $10^{11}$. -/
@[expose] def ln2Hi : ℕ := 69314718080

/-- Fixed-point lower bound for $-\ln(\ln 2)$ at scale $10^{11}$. -/
@[expose] def negLogLn2Lo : ℕ := 36651291500

/-- Fixed-point upper bound for $-\ln(\ln 2)$ at scale $10^{11}$. -/
@[expose] def negLogLn2Hi : ℕ := 36651292600

/-- Rigorous bracket for `Real.sqrt 2`. -/
theorem sqrt2_mem_Icc :
    Real.sqrt 2 ∈ Set.Icc ((sqrt2Lo : ℝ) / certScale) ((sqrt2Hi : ℝ) / certScale) := by
  constructor
  · rw [Real.le_sqrt (by norm_num [sqrt2Lo, certScale]) (by norm_num)]
    norm_num [sqrt2Lo, certScale]
  · rw [Real.sqrt_le_iff]
    norm_num [sqrt2Hi, certScale]

/-- Rigorous bracket for `Real.log 2`. -/
theorem ln2_mem_Icc :
    Real.log 2 ∈ Set.Icc ((ln2Lo : ℝ) / certScale) ((ln2Hi : ℝ) / certScale) := by
  constructor
  · have h := Real.log_two_gt_d9
    norm_num [ln2Lo, certScale] at h ⊢; linarith
  · have h := Real.log_two_lt_d9
    norm_num [ln2Hi, certScale] at h ⊢; linarith

private lemma negLogLn2_check_lo : ln2Hi < expNegHorner15Lo negLogLn2Lo := by decide
private lemma negLogLn2_check_hi : expNegHorner15Hi negLogLn2Hi < ln2Lo := by decide

/-- Rigorous bracket for `-Real.log (Real.log 2)`. -/
theorem negLogLn2_mem_Icc :
    -Real.log (Real.log 2) ∈
      Set.Icc ((negLogLn2Lo : ℝ) / certScale) ((negLogLn2Hi : ℝ) / certScale) := by
  have hln2 := ln2_mem_Icc
  have hlog_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hbLo := (expNegHorner15_bounds (x := (negLogLn2Lo : ℝ) / certScale)
    le_rfl le_rfl (by norm_num [negLogLn2Lo, certScale])).1
  have h1 : Real.log 2 < Real.exp (-((negLogLn2Lo : ℝ) / certScale)) := by
    have hlt : (ln2Hi : ℝ) / certScale < (expNegHorner15Lo negLogLn2Lo : ℝ) / certScale :=
      div_lt_div_of_pos_right (by exact_mod_cast negLogLn2_check_lo) hD
    exact hln2.2.trans_lt (hlt.trans_le hbLo)
  have hbHi := (expNegHorner15_bounds (x := (negLogLn2Hi : ℝ) / certScale)
    le_rfl le_rfl (by norm_num [negLogLn2Hi, certScale])).2
  have h2 : Real.exp (-((negLogLn2Hi : ℝ) / certScale)) < Real.log 2 := by
    have hlt : (expNegHorner15Hi negLogLn2Hi : ℝ) / certScale < (ln2Lo : ℝ) / certScale :=
      div_lt_div_of_pos_right (by exact_mod_cast negLogLn2_check_hi) hD
    exact (hbHi.trans_lt hlt).trans_le hln2.1
  constructor
  · have h3 := Real.log_lt_log hlog_pos h1
    rw [Real.log_exp] at h3
    linarith
  · have h3 := Real.log_lt_log (Real.exp_pos _) h2
    rw [Real.log_exp] at h3
    linarith

end Papers.arxiv_2106_03935

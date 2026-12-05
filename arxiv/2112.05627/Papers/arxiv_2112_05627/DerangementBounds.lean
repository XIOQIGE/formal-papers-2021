module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
   "Law of Large Numbers for Permanents of Random Constrained Matrices",
   arXiv:2112.05627 (2021-12-10), https://arxiv.org/abs/2112.05627. Original paper
   copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Derangements.Analytic
public import PaperLib.Combinatorics.Derangements.Rencontre

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Alternating Derangement Sum Tail Bounds

This module proves the alternating reciprocal-factorial partial sum bounds used in Section 2
(`arXiv:2112.05627`, lines 488--533). For $b_j = \sum_{l=0}^j (-1)^l / l! = d_j / j!$, we
establish $0 \le b_j \le 1$, $|b_j - e^{-1}| < 1 / (j + 1)!$, and the uniform sandwich
\[
  e^{\beta - 1} \left(1 - \frac{2e}{n^2}\right)
  \le \sum_{k=0}^n \frac{\beta^k}{k!} b_{n-k}
  \le e^{\beta - 1} \left(1 + \frac{2e}{n^2}\right)
\]
for all sufficiently large $n$ and every $\beta \in [1/2, n/3]$.

## Main declarations

* `Papers.arxiv_2112_05627.altInvFactorialSum`: the alternating reciprocal-factorial partial
  sum $b_j$.
* `Papers.arxiv_2112_05627.abs_altInvFactorialSum_sub_exp_neg_one_lt`:
  $|b_j - e^{-1}| < 1 / (j + 1)!$.
* `Papers.arxiv_2112_05627.exists_nat_altInvFactorialSum_weighted_bounds`: uniform two-sided
  exponential estimate for $\sum_{k=0}^n \frac{\beta^k}{k!} b_{n-k}$ when $1/2 \le \beta \le n / 3$.

## Source correspondence

* `perm_bd_fin.tex`:
  - Section 2 (`\label{bn_est}`, lines 488--533):
    `altInvFactorialSum`, `abs_altInvFactorialSum_sub_exp_neg_one_lt`,
    `exists_nat_altInvFactorialSum_weighted_bounds`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2112_05627

open Asymptotics Filter Finset Real
open scoped Topology

section DerangementSums

/-- Alternating reciprocal-factorial sum $b_j := \sum_{l=0}^j \frac{(-1)^l}{l!}$. -/
noncomputable def altInvFactorialSum (j : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (j + 1), (-1 : ℝ) ^ l / (l.factorial : ℝ)

/-- Definitional unfolding of `altInvFactorialSum`. -/
theorem altInvFactorialSum_def (j : ℕ) :
    altInvFactorialSum j = ∑ l ∈ Finset.range (j + 1), (-1 : ℝ) ^ l / (l.factorial : ℝ) :=
  rfl

/-- `altInvFactorialSum j` equals `(numDerangements j : ℝ) / (j.factorial : ℝ)`. -/
theorem altInvFactorialSum_eq_numDerangements_div (j : ℕ) :
    altInvFactorialSum j = (numDerangements j : ℝ) / (j.factorial : ℝ) := by
  rw [altInvFactorialSum_def, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)),
    mul_comm, ← Nat.numDerangements_eq_factorial_mul_altSum_real j]

/-- `altInvFactorialSum j` is nonnegative for every `j`. -/
theorem altInvFactorialSum_nonneg (j : ℕ) : 0 ≤ altInvFactorialSum j := by
  rw [altInvFactorialSum_eq_numDerangements_div]
  positivity

/-- `altInvFactorialSum j` is at most `1` for every `j`. -/
theorem altInvFactorialSum_le_one (j : ℕ) : altInvFactorialSum j ≤ 1 := by
  rw [altInvFactorialSum_eq_numDerangements_div,
    div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos j))]
  have hle : numDerangements j ≤ j.factorial := by
    calc numDerangements j = Fintype.card (derangements (Fin j)) :=
          card_derangements_fin_eq_numDerangements.symm
      _ ≤ Fintype.card (Equiv.Perm (Fin j)) := Fintype.card_subtype_le _
      _ = j.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast hle

/-- Sharp exponential-tail bound:
$|b_j - e^{-1}| < \frac{1}{(j + 1)!}$ for every $j \in \mathbb{N}$. -/
theorem abs_altInvFactorialSum_sub_exp_neg_one_lt (j : ℕ) :
    |altInvFactorialSum j - Real.exp (-1)| < 1 / ((j + 1).factorial : ℝ) := by
  have hjpos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hrem := Nat.factorial_div_exp_sub_numDerangements_eq_pow_mul_integral j
  have hdiff : altInvFactorialSum j - Real.exp (-1) =
      -(((-1 : ℝ) ^ (j + 1) / (Real.exp 1 * (j.factorial : ℝ))) *
        ∫ t in (0 : ℝ)..1, Real.exp t * t ^ j) := by
    rw [altInvFactorialSum_eq_numDerangements_div, Real.exp_neg]
    have heq : (numDerangements j : ℝ) / (j.factorial : ℝ) - (Real.exp 1)⁻¹ =
        -((j.factorial : ℝ) / Real.exp 1 - (numDerangements j : ℝ)) / (j.factorial : ℝ) := by
      field_simp
      ring
    rw [heq, hrem]
    ring
  have hIpos : 0 < ∫ t in (0 : ℝ)..1, Real.exp t * t ^ j :=
    lt_trans (by positivity) (Nat.one_div_succ_lt_integral_exp_mul_pow_zero_one j)
  have hIlt := Nat.integral_exp_mul_pow_zero_one_lt_exp_div_succ j
  rw [hdiff, abs_neg, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (mul_pos hepos hjpos), abs_of_pos hIpos]
  calc 1 / (Real.exp 1 * (j.factorial : ℝ)) * ∫ t in (0 : ℝ)..1, Real.exp t * t ^ j
      < 1 / (Real.exp 1 * (j.factorial : ℝ)) * (Real.exp 1 / ((j + 1 : ℕ) : ℝ)) := by
        gcongr
    _ = 1 / ((j + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        field_simp

private lemma factorial_ge_pow_half {M k : ℕ} (hk : 2 * M ≤ k) :
    (M : ℝ) ^ k ≤ ((k.factorial : ℝ)) ^ 2 := by
  have hprod : M ^ (k - M) ≤ k.factorial := by
    have hsplit : k.factorial = (∏ i ∈ Finset.Icc 1 M, i) * (∏ i ∈ Finset.Icc (M + 1) k, i) := by
      have hIoc : Finset.Icc 1 k = Finset.Icc 1 M ∪ Finset.Icc (M + 1) k := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) k) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2
        omega
      rw [← Finset.prod_Ico_id_eq_factorial, show Finset.Ico 1 (k + 1) = Finset.Icc 1 k from rfl,
        hIoc, Finset.prod_union hdisj]
    rw [hsplit]
    have h1 : 1 ≤ ∏ i ∈ Finset.Icc 1 M, i :=
      Finset.one_le_prod fun i hi ↦ (Finset.mem_Icc.mp hi).1
    have h2 : M ^ (k - M) ≤ ∏ i ∈ Finset.Icc (M + 1) k, i := by
      have hcard : (Finset.Icc (M + 1) k).card = k - M := by
        rw [Nat.card_Icc]; omega
      calc M ^ (k - M) = ∏ _i ∈ Finset.Icc (M + 1) k, M := by
            rw [Finset.prod_const, hcard]
        _ ≤ ∏ i ∈ Finset.Icc (M + 1) k, i := by
            refine Finset.prod_le_prod fun i hi ↦ ?_
            exact le_trans (Nat.le_succ M) (Finset.mem_Icc.mp hi).1
    exact le_trans (by simpa using h2) (Nat.mul_le_mul h1 le_rfl)
  have hk_le : k ≤ 2 * (k - M) := by omega
  rcases eq_or_ne M 0 with rfl | hM
  · simp only [Nat.mul_zero, Nat.zero_le] at hk
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp [zero_pow hk0]
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    have hpow : (M : ℝ) ^ k ≤ (M : ℝ) ^ (2 * (k - M)) :=
      pow_le_pow_right₀ (by exact_mod_cast hM1) hk_le
    calc (M : ℝ) ^ k ≤ ((M : ℝ) ^ (k - M)) ^ 2 := by
          simpa [pow_mul, mul_comm 2 (k - M)] using hpow
      _ ≤ (k.factorial : ℝ) ^ 2 := by
          gcongr
          exact_mod_cast hprod

private lemma eventually_nat_sq_le_factorial_floor_log :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 ≤ (((Nat.floor (Real.log n) + 1).factorial : ℝ)) := by
  have hM : Real.exp 6 ≤ ((405 : ℕ) : ℝ) := by
    have he := Real.exp_one_lt_d9
    calc Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.7183 : ℝ) ^ 6 := by gcongr; linarith
      _ ≤ ((405 : ℕ) : ℝ) := by norm_num
  filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 810) + 1)] with n hn
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
    exact_mod_cast this
  have hlog : (810 : ℝ) ≤ Real.log n := by
    rw [← Real.log_exp 810]
    refine Real.log_le_log (Real.exp_pos 810) ?_
    have : Real.exp 810 ≤ (Nat.ceil (Real.exp 810) : ℝ) := Nat.le_ceil _
    have hn_ge : (Nat.ceil (Real.exp 810) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hn
    exact this.trans hn_ge
  have hk_ge : 2 * 405 ≤ Nat.floor (Real.log n) + 1 := by
    have hfl : (809 : ℝ) < (Nat.floor (Real.log n) : ℝ) := by
      have := Nat.lt_floor_add_one (Real.log n)
      linarith
    have hnat : 809 < Nat.floor (Real.log n) := by exact_mod_cast hfl
    omega
  have hfac := factorial_ge_pow_half hk_ge
  have hexp_le : (n : ℝ) ^ 6 ≤ ((405 : ℕ) : ℝ) ^ (Nat.floor (Real.log n) + 1) := by
    have hn_eq : (n : ℝ) ^ 6 = Real.exp (6 * Real.log n) := by
      rw [← Real.rpow_natCast (n : ℝ) 6, Real.rpow_def_of_pos (by linarith)]
      congr 1
      ring
    rw [hn_eq]
    have hk_real : Real.log n < ((Nat.floor (Real.log n) + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.log n)
    calc Real.exp (6 * Real.log n)
        ≤ Real.exp (((Nat.floor (Real.log n) + 1 : ℕ) : ℝ) * 6) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 6) ^ (Nat.floor (Real.log n) + 1) := by rw [Real.exp_nat_mul]
      _ ≤ ((405 : ℕ) : ℝ) ^ (Nat.floor (Real.log n) + 1) :=
          pow_le_pow_left₀ (Real.exp_pos 6).le hM _
  have hsq : ((n : ℝ) ^ 3) ^ 2 ≤ (((Nat.floor (Real.log n) + 1).factorial : ℝ)) ^ 2 := by
    calc ((n : ℝ) ^ 3) ^ 2 = (n : ℝ) ^ 6 := by ring
      _ ≤ ((405 : ℕ) : ℝ) ^ (Nat.floor (Real.log n) + 1) := hexp_le
      _ ≤ (((Nat.floor (Real.log n) + 1).factorial : ℝ)) ^ 2 := hfac
  have h3 : (n : ℝ) ^ 3 ≤ ((Nat.floor (Real.log n) + 1).factorial : ℝ) := by
    by_contra! hlt
    have hpow2 : (((Nat.floor (Real.log n) + 1).factorial : ℝ)) ^ 2 < ((n : ℝ) ^ 3) ^ 2 :=
      pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
    linarith
  have h23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    calc (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := by ring
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ 3 := by ring
  exact h23.trans h3

private lemma eventually_log_add_one_le_div_twenty :
    ∀ᶠ n : ℕ in atTop, (Nat.floor (Real.log n) + 1 : ℝ) ≤ (n : ℝ) / 20 := by
  have hlim : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have hnat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    hlim.comp tendsto_natCast_atTop_atTop
  have hev := hnat.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40))
  filter_upwards [hev, eventually_ge_atTop 40] with n hn h40
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (by decide) h40
    exact_mod_cast this
  have hfl : (Nat.floor (Real.log n) : ℝ) ≤ Real.log n := Nat.floor_le (Real.log_nonneg (by
    exact_mod_cast le_trans (by decide : 1 ≤ 40) h40))
  have hlog : Real.log (n : ℝ) < (n : ℝ) / 40 := by
    rw [div_lt_iff₀ hn_pos] at hn
    linarith
  have hn40 : (1 : ℝ) ≤ (n : ℝ) / 40 := by
    have : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h40
    linarith
  linarith

private lemma tail_exp_series_bound {n K : ℕ} {β : ℝ} (hn1 : 1 ≤ n) (hK : n ≤ 2 * K)
    (hK_ge : (19 : ℝ) / 20 * (n : ℝ) ≤ (K : ℝ)) (hβ0 : 0 ≤ β) (hβ : β ≤ (n : ℝ) / 3) :
    (∑' j : ℕ, β ^ (K + j) / (((K + j).factorial : ℝ))) ≤ 25 * (24 / 25 : ℝ) ^ K := by
  have hterm : ∀ j : ℕ, β ^ (K + j) / (((K + j).factorial : ℝ)) ≤ (24 / 25 : ℝ) ^ (K + j) := by
    intro j
    have hk_pos : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by
      have : 1 ≤ K + j := by omega
      exact_mod_cast this
    have hkj_ne : ((K + j : ℕ) : ℝ) ≠ 0 := hk_pos.ne'
    have hexp_fac : ((K + j : ℕ) : ℝ) ^ (K + j) / (((K + j).factorial : ℝ)) ≤
        Real.exp ((K + j : ℕ) : ℝ) :=
      Real.pow_div_factorial_le_exp _ (by positivity) (K + j)
    have hinv_fac : 1 / (((K + j).factorial : ℝ)) ≤
        (Real.exp 1 / ((K + j : ℕ) : ℝ)) ^ (K + j) := by
      have h1 : (1 : ℝ) / (((K + j).factorial : ℝ)) =
          (((K + j : ℕ) : ℝ) ^ (K + j) / (((K + j).factorial : ℝ))) /
            ((K + j : ℕ) : ℝ) ^ (K + j) := by
        field_simp [hkj_ne]
      rw [h1, div_pow, ← Real.exp_nat_mul, mul_one]
      exact div_le_div_of_nonneg_right hexp_fac (by positivity)
    have hmul : β ^ (K + j) / (((K + j).factorial : ℝ)) ≤
        (Real.exp 1 * β / ((K + j : ℕ) : ℝ)) ^ (K + j) := by
      calc β ^ (K + j) / (((K + j).factorial : ℝ))
          = β ^ (K + j) * (1 / (((K + j).factorial : ℝ))) := by ring
        _ ≤ β ^ (K + j) * (Real.exp 1 / ((K + j : ℕ) : ℝ)) ^ (K + j) := by
            gcongr
        _ = (Real.exp 1 * β / ((K + j : ℕ) : ℝ)) ^ (K + j) := by
            rw [← mul_pow]; congr 1; ring
    refine hmul.trans (pow_le_pow_left₀ (by positivity) ?_ (K + j))
    have he_lt : Real.exp 1 ≤ (2.7183 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hK_le : (19 : ℝ) / 20 * (n : ℝ) ≤ ((K + j : ℕ) : ℝ) := by
      have : (K : ℝ) ≤ ((K + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right K j
      exact hK_ge.trans this
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnum_le : Real.exp 1 * β ≤ (2.7183 : ℝ) * ((n : ℝ) / 3) :=
      mul_le_mul he_lt hβ hβ0 (by norm_num)
    calc Real.exp 1 * β / ((K + j : ℕ) : ℝ)
        ≤ (2.7183 : ℝ) * ((n : ℝ) / 3) / ((19 : ℝ) / 20 * (n : ℝ)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hK_le
      _ = (2.7183 * 20 / 57) * ((n : ℝ) / (n : ℝ)) := by ring
      _ = 2.7183 * 20 / 57 := by rw [div_self hn_ne, mul_one]
      _ ≤ (24 / 25 : ℝ) := by norm_num
  have hsum_geom : Summable (fun j : ℕ ↦ (24 / 25 : ℝ) ^ (K + j)) := by
    have hg : Summable (fun j : ℕ ↦ (24 / 25 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_add] using hg.mul_left ((24 / 25 : ℝ) ^ K)
  have hsum_lhs : Summable (fun j : ℕ ↦ β ^ (K + j) / (((K + j).factorial : ℝ))) := by
    simpa [Function.comp_def, Nat.add_comm] using
      ((Real.summable_pow_div_factorial β).comp_injective (add_right_injective K))
  calc ∑' j : ℕ, β ^ (K + j) / (((K + j).factorial : ℝ))
      ≤ ∑' j : ℕ, (24 / 25 : ℝ) ^ (K + j) :=
        hsum_lhs.tsum_le_tsum hterm hsum_geom
    _ = (24 / 25 : ℝ) ^ K * ∑' j : ℕ, (24 / 25 : ℝ) ^ j := by
        simp_rw [pow_add, tsum_mul_left]
    _ = (24 / 25 : ℝ) ^ K * (1 - (24 / 25 : ℝ))⁻¹ := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 25 * (24 / 25 : ℝ) ^ K := by norm_num; ring

private lemma eventually_tail_geom_le_quarter_inv_sq :
    ∀ᶠ n : ℕ in atTop,
      (25 : ℝ) * (24 / 25 : ℝ) ^ (n - (Nat.floor (Real.log n) + 1)) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
  have hr_lt : |√(24 / 25 : ℝ)| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hr_le_one : √(24 / 25 : ℝ) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlim : Tendsto (fun n : ℕ ↦ 100 * (n : ℝ) ^ 2 * (√(24 / 25 : ℝ)) ^ n) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr_lt).const_mul 100
    simpa [mul_assoc] using h0
  have hev := hlim.eventually (gt_mem_nhds one_pos)
  filter_upwards
      [hev, eventually_log_add_one_le_div_twenty, eventually_ge_atTop 20] with n hn hlog h20
  have hK : n ≤ 2 * (n - (Nat.floor (Real.log n) + 1)) := by
    have hle : ((Nat.floor (Real.log n) + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 20 := by
      simpa [Nat.cast_add, Nat.cast_one] using hlog
    have hsub : (Nat.floor (Real.log n) + 1 : ℕ) * 2 ≤ n := by
      exact_mod_cast (by linarith : ((Nat.floor (Real.log n) + 1 : ℕ) : ℝ) * 2 ≤ (n : ℝ))
    omega
  have hpow : (24 / 25 : ℝ) ^ (n - (Nat.floor (Real.log n) + 1)) ≤ (√(24 / 25 : ℝ)) ^ n := by
    have hsq : (24 / 25 : ℝ) = (√(24 / 25 : ℝ)) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    conv_lhs => rw [hsq, ← pow_mul]
    exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) hr_le_one hK
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc (25 : ℝ) * (24 / 25 : ℝ) ^ (n - (Nat.floor (Real.log n) + 1))
      ≤ 25 * (√(24 / 25 : ℝ)) ^ n := by gcongr
    _ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith

/-- **Uniform exponential estimate for weighted derangement sums** (Section 2, lines 488--533):
there exists a universal threshold $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and all
$\beta \in [1/2, n/3]$,
\[
  e^{\beta - 1} \left(1 - \frac{2e}{n^2}\right)
  \le \sum_{k=0}^n \frac{\beta^k}{k!} b_{n-k}
  \le e^{\beta - 1} \left(1 + \frac{2e}{n^2}\right).
\] -/
theorem exists_nat_altInvFactorialSum_weighted_bounds :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ β : ℝ, (1 / 2 : ℝ) ≤ β → β ≤ (n : ℝ) / 3 →
      Real.exp (β - 1) * (1 - 2 * Real.exp 1 / (n : ℝ) ^ 2) ≤
        (∑ k ∈ Finset.range (n + 1), β ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k)) ∧
      (∑ k ∈ Finset.range (n + 1), β ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k)) ≤
        Real.exp (β - 1) * (1 + 2 * Real.exp 1 / (n : ℝ) ^ 2) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧
      (n : ℝ) ^ 2 ≤ (((Nat.floor (Real.log n) + 1).factorial : ℝ)) ∧
      ((Nat.floor (Real.log n) + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 20 ∧
      (25 : ℝ) * (24 / 25 : ℝ) ^ (n - (Nat.floor (Real.log n) + 1)) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 3, eventually_nat_sq_le_factorial_floor_log,
      eventually_log_add_one_le_div_twenty, eventually_tail_geom_le_quarter_inv_sq] with
      n hn2 hfac hlog htail
    exact ⟨by omega, hfac, by simpa [Nat.cast_add, Nat.cast_one] using hlog, htail⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨max N₀ 3, by omega, fun n hn β hβ_low hβ_up ↦ ?_⟩
  obtain ⟨hn2, hfac_n, hlog_n, htail_n⟩ := hN₀ n (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hβ0 : 0 ≤ β := by linarith
  have hexp_ge_one : 1 ≤ Real.exp β := Real.one_le_exp hβ0
  let m : ℕ := Nat.floor (Real.log n) + 1
  have hm_le : (m : ℝ) ≤ (n : ℝ) / 20 := hlog_n
  have hm_nat : m ≤ n := by
    have : (m : ℝ) ≤ (n : ℝ) := hm_le.trans (by linarith)
    exact_mod_cast this
  let K : ℕ := n - m
  have hK_le : K ≤ n := Nat.sub_le n m
  have hK_ge : (19 : ℝ) / 20 * (n : ℝ) ≤ (K : ℝ) := by
    rw [Nat.cast_sub hm_nat]
    linarith
  have hK2 : n ≤ 2 * K := by
    have : (n : ℝ) ≤ 2 * (K : ℝ) := by linarith
    exact_mod_cast this
  have htail : (∑' j : ℕ, β ^ (K + j) / (((K + j).factorial : ℝ))) ≤ 1 / (4 * (n : ℝ) ^ 2) :=
    (tail_exp_series_bound (by omega) hK2 hK_ge hβ0 hβ_up).trans htail_n
  have hsum_tail_fin :
      (∑ k ∈ Finset.Ico K (n + 1), β ^ k / (k.factorial : ℝ)) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have hsum_exp : Summable (fun k : ℕ ↦ β ^ k / (k.factorial : ℝ)) :=
      Real.summable_pow_div_factorial β
    have hle_tsum : (∑ k ∈ Finset.Ico K (n + 1), β ^ k / (k.factorial : ℝ)) ≤
        ∑' j : ℕ, β ^ (K + j) / (((K + j).factorial : ℝ)) := by
      have hshift : ∑ k ∈ Finset.Ico K (n + 1), β ^ k / (k.factorial : ℝ) =
          ∑ j ∈ Finset.range (n + 1 - K), β ^ (K + j) / (((K + j).factorial : ℝ)) := by
        rw [Finset.sum_Ico_eq_sum_range]
      rw [hshift]
      have hsumm_shift : Summable (fun j : ℕ ↦ β ^ (K + j) / (((K + j).factorial : ℝ))) := by
        simpa [Function.comp_def, Nat.add_comm] using
          (hsum_exp.comp_injective (add_right_injective K))
      exact hsumm_shift.sum_le_tsum (Finset.range (n + 1 - K)) (fun j _ ↦ by positivity)
    exact hle_tsum.trans htail
  have hhead_err : ∀ k ∈ Finset.range K,
      |altInvFactorialSum (n - k) - Real.exp (-1)| ≤ 1 / (n : ℝ) ^ 2 := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hm_le_succ : m ≤ n - k + 1 := by omega
    have hfac_mono : (m.factorial : ℝ) ≤ ((n - k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hm_le_succ
    have hlt := abs_altInvFactorialSum_sub_exp_neg_one_lt (n - k)
    have hfac_m_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hdiv1 : 1 / ((n - k + 1).factorial : ℝ) ≤ 1 / (m.factorial : ℝ) :=
      one_div_le_one_div_of_le hfac_m_pos hfac_mono
    have hdiv2 : 1 / (m.factorial : ℝ) ≤ 1 / (n : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hfac_n
    exact hlt.le.trans (hdiv1.trans hdiv2)
  have hexp_tsum : Real.exp β = ∑' k : ℕ, β ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hprefix_sum_le_exp : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, β ^ k / (k.factorial : ℝ) ≤ Real.exp β := by
    intro M
    have hsumm := Real.summable_pow_div_factorial β
    have hle := hsumm.sum_le_tsum (Finset.range M) (fun k _ ↦ by positivity)
    rwa [← hexp_tsum] at hle
  have hprefix_plus_tail :
      ∑ k ∈ Finset.range K, β ^ k / (k.factorial : ℝ) =
        Real.exp β - ∑' j : ℕ, β ^ (K + j) / (((K + j).factorial : ℝ)) := by
    have hsplit := (Real.summable_pow_div_factorial β).sum_add_tsum_nat_add K
    rw [← hexp_tsum] at hsplit
    have hsplit' : (∑ k ∈ Finset.range K, β ^ k / (k.factorial : ℝ)) +
        ∑' j : ℕ, β ^ (K + j) / (((K + j).factorial : ℝ)) = Real.exp β := by
      simpa [add_comm K] using hsplit
    linarith
  have hsplit_main :
      (∑ k ∈ Finset.range (n + 1), β ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k)) =
        (∑ k ∈ Finset.range K, β ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k)) +
        (∑ k ∈ Finset.Ico K (n + 1), β ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k)) := by
    have hrange : Finset.range (n + 1) = Finset.range K ∪ Finset.Ico K (n + 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range K) (Finset.Ico K (n + 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
      omega
    rw [hrange, Finset.sum_union hdisj]
  have hexp_sub : Real.exp (β - 1) = Real.exp β * Real.exp (-1) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_neg_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hinv_e_gt : 1 / (n : ℝ) ^ 2 ≤ Real.exp (-1) := by
    have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      nlinarith
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by positivity) he_pos]
    exact he_lt.le.trans h3
  constructor
  · have htail_nonneg : 0 ≤ ∑ k ∈ Finset.Ico K (n + 1),
        β ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (altInvFactorialSum_nonneg _)
    have hhead_ge :
        (Real.exp (-1) - 1 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.range K, β ^ k / (k.factorial : ℝ) ≤
          ∑ k ∈ Finset.range K, β ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hdiff := (abs_le.mp (hhead_err k hk)).1
      have hcoeff : Real.exp (-1) - 1 / (n : ℝ) ^ 2 ≤ altInvFactorialSum (n - k) := by linarith
      rw [mul_comm (Real.exp (-1) - 1 / (n : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_left hcoeff (by positivity)
    have hsumK_ge : Real.exp β - 1 / (4 * (n : ℝ) ^ 2) ≤
        ∑ k ∈ Finset.range K, β ^ k / (k.factorial : ℝ) := by
      rw [hprefix_plus_tail]
      linarith
    have hprod_ge : (Real.exp (-1) - 1 / (n : ℝ) ^ 2) * (Real.exp β - 1 / (4 * (n : ℝ) ^ 2)) ≤
        (Real.exp (-1) - 1 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.range K, β ^ k / (k.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hsumK_ge (by linarith)
    have hexp_prod : (Real.exp (-1) - 1 / (n : ℝ) ^ 2) * (Real.exp β - 1 / (4 * (n : ℝ) ^ 2)) =
        Real.exp β * Real.exp (-1) - Real.exp β / (n : ℝ) ^ 2 -
          Real.exp (-1) * (1 / (4 * (n : ℝ) ^ 2)) + 1 / (n : ℝ) ^ 2 * (1 / (4 * (n : ℝ) ^ 2)) := by
      ring
    have hexp_id : Real.exp (β - 1) * (1 - 2 * Real.exp 1 / (n : ℝ) ^ 2) =
        Real.exp β * Real.exp (-1) - 2 * Real.exp β / (n : ℝ) ^ 2 := by
      rw [hexp_sub, mul_sub, mul_one]
      have : Real.exp β * Real.exp (-1) * (2 * Real.exp 1 / (n : ℝ) ^ 2) =
          2 * Real.exp β / (n : ℝ) ^ 2 := by
        rw [Real.exp_neg]
        field_simp
      rw [this]
    have h1 : Real.exp (-1) * (1 / (4 * (n : ℝ) ^ 2)) ≤ Real.exp β / (n : ℝ) ^ 2 := by
      have hle1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hle2 : (1 : ℝ) / (4 * (n : ℝ) ^ 2) ≤ Real.exp β / (n : ℝ) ^ 2 := by
        have : (1 / 4 : ℝ) ≤ Real.exp β := by linarith
        calc (1 : ℝ) / (4 * (n : ℝ) ^ 2) = (1 / 4 : ℝ) / (n : ℝ) ^ 2 := by ring
          _ ≤ Real.exp β / (n : ℝ) ^ 2 := by gcongr
      calc Real.exp (-1) * (1 / (4 * (n : ℝ) ^ 2))
          ≤ 1 * (1 / (4 * (n : ℝ) ^ 2)) := by gcongr
        _ = 1 / (4 * (n : ℝ) ^ 2) := one_mul _
        _ ≤ Real.exp β / (n : ℝ) ^ 2 := hle2
    have h2 : 0 ≤ 1 / (n : ℝ) ^ 2 * (1 / (4 * (n : ℝ) ^ 2)) := by positivity
    have hlow_prod : Real.exp β * Real.exp (-1) - 2 * Real.exp β / (n : ℝ) ^ 2 ≤
        (Real.exp (-1) - 1 / (n : ℝ) ^ 2) * (Real.exp β - 1 / (4 * (n : ℝ) ^ 2)) := by
      have hring : Real.exp β * Real.exp (-1) - 2 * Real.exp β / (n : ℝ) ^ 2 =
          Real.exp β * Real.exp (-1) - Real.exp β / (n : ℝ) ^ 2 - Real.exp β / (n : ℝ) ^ 2 := by
        ring
      linarith
    rw [hsplit_main, hexp_id]
    linarith [htail_nonneg, hhead_ge, hprod_ge, hlow_prod]
  · have hhead_le :
        (∑ k ∈ Finset.range K, β ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k)) ≤
          (Real.exp (-1) + 1 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.range K, β ^ k / (k.factorial : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hdiff := (abs_le.mp (hhead_err k hk)).2
      have hcoeff : altInvFactorialSum (n - k) ≤ Real.exp (-1) + 1 / (n : ℝ) ^ 2 := by linarith
      rw [mul_comm (Real.exp (-1) + 1 / (n : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_left hcoeff (by positivity)
    have hsumK_le : ∑ k ∈ Finset.range K, β ^ k / (k.factorial : ℝ) ≤ Real.exp β :=
      hprefix_sum_le_exp K
    have hhead_le_exp :
        (∑ k ∈ Finset.range K, β ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k)) ≤
          Real.exp β * Real.exp (-1) + Real.exp β / (n : ℝ) ^ 2 := by
      have hexp_prod : (Real.exp (-1) + 1 / (n : ℝ) ^ 2) * Real.exp β =
          Real.exp β * Real.exp (-1) + Real.exp β / (n : ℝ) ^ 2 := by ring
      calc (∑ k ∈ Finset.range K, β ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k))
          ≤ (Real.exp (-1) + 1 / (n : ℝ) ^ 2) * Real.exp β :=
            hhead_le.trans (mul_le_mul_of_nonneg_left hsumK_le (by positivity))
        _ = Real.exp β * Real.exp (-1) + Real.exp β / (n : ℝ) ^ 2 := hexp_prod
    have htail_le :
        (∑ k ∈ Finset.Ico K (n + 1), β ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k)) ≤
          Real.exp β / (n : ℝ) ^ 2 := by
      have h1 :
          (∑ k ∈ Finset.Ico K (n + 1), β ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k)) ≤
          ∑ k ∈ Finset.Ico K (n + 1), β ^ k / (k.factorial : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_of_le_one_right (by positivity) (altInvFactorialSum_le_one _)
      have h2 : (1 : ℝ) / (4 * (n : ℝ) ^ 2) ≤ Real.exp β / (n : ℝ) ^ 2 := by
        have : (1 / 4 : ℝ) ≤ Real.exp β := by linarith
        calc (1 : ℝ) / (4 * (n : ℝ) ^ 2) = (1 / 4 : ℝ) / (n : ℝ) ^ 2 := by ring
          _ ≤ Real.exp β / (n : ℝ) ^ 2 := by gcongr
      exact h1.trans (hsum_tail_fin.trans h2)
    have hexp_id : Real.exp (β - 1) * (1 + 2 * Real.exp 1 / (n : ℝ) ^ 2) =
        Real.exp β * Real.exp (-1) + 2 * Real.exp β / (n : ℝ) ^ 2 := by
      rw [hexp_sub, mul_add, mul_one]
      have : Real.exp β * Real.exp (-1) * (2 * Real.exp 1 / (n : ℝ) ^ 2) =
          2 * Real.exp β / (n : ℝ) ^ 2 := by
        rw [Real.exp_neg]
        field_simp
      rw [this]
    have hsum_ub : Real.exp β * Real.exp (-1) + Real.exp β / (n : ℝ) ^ 2 +
        Real.exp β / (n : ℝ) ^ 2 =
        Real.exp β * Real.exp (-1) + 2 * Real.exp β / (n : ℝ) ^ 2 := by ring
    rw [hsplit_main, hexp_id, ← hsum_ub]
    exact add_le_add hhead_le_exp htail_le

end DerangementSums

end Papers.arxiv_2112_05627

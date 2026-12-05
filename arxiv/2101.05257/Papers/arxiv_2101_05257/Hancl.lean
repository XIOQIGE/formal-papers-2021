module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angeliki Koutsoukou-Argyraki, Wenda Li,
   Lawrence C. Paulson, "Irrationality and Transcendence Criteria for Infinite Series in
   Isabelle/HOL", arXiv:2101.05257, https://arxiv.org/abs/2101.05257, DOI:
   https://doi.org/10.1080/10586458.2021.1980465. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Hančl's Irrationality Criterion for Rapidly Convergent Series

Formalization under standard Lean axioms (zero `sorry`, zero custom axioms) of the irrationality
criteria for rapidly convergent infinite series due to Hančl (2002), as presented in Section 4
and the Appendix of Koutsoukou-Argyraki, Li, and Paulson (`arXiv:2101.05257`).

## Main declarations

- `Papers.«arxiv-2101.05257».hancl_tprod_tail_lt_sup`: tail product bound by the reciprocal of the
  running supremum of `(a j) ^ (1 / 2 ^ j)`.
- `Papers.«arxiv-2101.05257».summable_hancl_series`: ratio-test convergence of `∑' n, b n / a n`.
- `Papers.«arxiv-2101.05257».hancl_tail_tsum_le`: eventual tail domination by `2 * b n / a n`.
- `Papers.«arxiv-2101.05257».hancl_thm_3`: Hančl's main irrationality theorem for infinite series.
- `Papers.«arxiv-2101.05257».hancl_cor_2`: explicit geometric specialization with
  `d n = 1 + (2 / 3) ^ n`.
- `Papers.«arxiv-2101.05257».hancl_cor_2_witness`: concrete non-vacuity witness at `A = 2`,
  `b n = 1`, and `a n = max 1 ⌊(2 / (1 + 4 * (2 / 3) ^ n)) ^ (2 ^ n)⌋`.

## Source correspondence

- `main.tex` (Section 4.1, Theorem 4.1 / Hančl [Theorem 3], and
  Appendix): `hancl_thm_3`, `summable_hancl_series`, `hancl_tail_tsum_le`.
- `main.tex` (Section 4.1, Corollary 4.1 / Hančl [Corollary 2]):
  `hancl_cor_2`, `hancl_cor_2_witness`.
- `main.tex` (Section 4.2, `show8`): `hancl_tprod_tail_lt_sup`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_05257

open Filter Topology

/-! ### Infinite-product tail bounds via logarithms -/

private lemma hancl_tprod_ge_one {d : ℕ → ℝ} (hd : ∀ n, 1 < d n) (hconv : Multipliable d) :
    1 ≤ ∏' n, d n :=
  ge_of_tendsto' hconv.hasProd fun _ ↦ Finset.one_le_prod₀ fun n _ ↦ (hd n).le

private lemma hancl_hasSum_log {d : ℕ → ℝ} (hd : ∀ n, 1 < d n) (hconv : Multipliable d) :
    HasSum (fun n ↦ Real.log (d n)) (Real.log (∏' n, d n)) := by
  have hP_pos : 0 < ∏' n, d n := lt_of_lt_of_le zero_lt_one (hancl_tprod_ge_one hd hconv)
  have hlog_eq : (fun s : Finset ℕ ↦ ∑ n ∈ s, Real.log (d n)) =
      fun s : Finset ℕ ↦ Real.log (∏ n ∈ s, d n) := by
    ext s
    exact (Real.log_prod fun n _ ↦ (zero_lt_one.trans (hd n)).ne').symm
  change Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, Real.log (d n)) atTop (𝓝 (Real.log (∏' n, d n)))
  rw [hlog_eq]
  exact (Real.continuousAt_log hP_pos.ne').tendsto.comp hconv.hasProd

private lemma hancl_tprod_nat_add_eq_exp {d : ℕ → ℝ} (hd : ∀ n, 1 < d n)
    (hconv : Multipliable d) (n : ℕ) :
    (∏' j, d (n + j)) = Real.exp (∑' j, Real.log (d (n + j))) := by
  have hsum : Summable (fun j ↦ Real.log (d (n + j))) := by
    simpa only [add_comm] using
      (summable_nat_add_iff n).mpr (hancl_hasSum_log hd hconv).summable
  exact (Real.rexp_tsum_eq_tprod (fun j ↦ zero_lt_one.trans (hd (n + j))) hsum).symm

private lemma hancl_tprod_nat_add_anti {d : ℕ → ℝ} (hd : ∀ n, 1 < d n)
    (hconv : Multipliable d) {k n : ℕ} (hkn : k ≤ n) :
    (∏' j, d (n + j)) ≤ ∏' j, d (k + j) := by
  rw [hancl_tprod_nat_add_eq_exp hd hconv n, hancl_tprod_nat_add_eq_exp hd hconv k]
  refine Real.exp_le_exp.mpr ?_
  have hsum_k : Summable (fun j ↦ Real.log (d (k + j))) := by
    simpa only [add_comm] using
      (summable_nat_add_iff k).mpr (hancl_hasSum_log hd hconv).summable
  have hsplit := hsum_k.sum_add_tsum_nat_add (n - k)
  have htail_eq : (∑' j, Real.log (d (k + (j + (n - k))))) =
      ∑' j, Real.log (d (n + j)) := by
    refine tsum_congr fun j ↦ ?_
    congr 2
    omega
  have hprefix_nonneg : 0 ≤ ∑ i ∈ Finset.range (n - k), Real.log (d (k + i)) :=
    Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (hd (k + i)).le
  linarith

private lemma hancl_tendsto_atTop_one {d : ℕ → ℝ} (hd : ∀ n, 1 < d n)
    (hconv : Multipliable d) : Tendsto d atTop (𝓝 1) := by
  have hlog_zero : Tendsto (fun n ↦ Real.log (d n)) atTop (𝓝 0) :=
    (hancl_hasSum_log hd hconv).summable.tendsto_atTop_zero
  have hexp : Tendsto (fun n ↦ Real.exp (Real.log (d n))) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hlog_zero
  rw [Real.exp_zero] at hexp
  refine hexp.congr fun n ↦ Real.exp_log (zero_lt_one.trans (hd n))

/-- Monotonicity of tail infinite products yields a strict upper bound in terms of the reciprocal
running supremum of `(a j) ^ (1 / 2 ^ j)`. -/
theorem hancl_tprod_tail_lt_sup {A : ℝ} {d : ℕ → ℝ} {a : ℕ → ℤ} {s : ℕ}
    (hA : 1 < A) (hd : ∀ n, 1 < d n) (ha : ∀ n, 0 < a n) (hconv : Multipliable d)
    (hs : ∀ n ≥ s, (∏' j, d (n + j)) < A / (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) :
    ∀ n (hsn : s ≤ n),
      (∏' j, d (j + n)) <
        A / Finset.sup' (Finset.Icc s n) (Finset.nonempty_Icc.mpr hsn)
          (fun j ↦ (a j : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ j)) := by
  intro n hsn
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hsn)
    (fun j ↦ (a j : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ j))
  rw [Finset.mem_Icc] at hk_mem
  have h_comm : (∏' j, d (j + n)) = ∏' j, d (n + j) :=
    tprod_congr fun j ↦ by rw [add_comm]
  have hsup_pos : 0 < Finset.sup' (Finset.Icc s n) (Finset.nonempty_Icc.mpr hsn)
      (fun j ↦ (a j : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ j)) :=
    hk_eq ▸ Real.rpow_pos_of_pos (Int.cast_pos.mpr (ha k)) _
  have hdiv_le : A / (a k : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ k) ≤
      A / Finset.sup' (Finset.Icc s n) (Finset.nonempty_Icc.mpr hsn)
        (fun j ↦ (a j : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ j)) :=
    div_le_div_of_nonneg_left (zero_lt_one.trans hA).le hsup_pos hk_eq.le
  rw [h_comm]
  exact ((hancl_tprod_nat_add_anti hd hconv hk_mem.2).trans_lt (hs k hk_mem.1)).trans_le hdiv_le

/-! ### Ratio test and tail domination for Hančl series -/

private lemma rpow_one_div_pow_two_pow {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (x ^ ((1 : ℝ) / (2 : ℝ) ^ n)) ^ (2 ^ n) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  have hexp : ((1 : ℝ) / (2 : ℝ) ^ n) * ((2 ^ n : ℕ) : ℝ) = 1 := by
    push_cast
    have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    field_simp [hpow]
  rw [hexp, Real.rpow_one]

private lemma pow_two_pow_rpow_one_div {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (2 ^ n)) ^ ((1 : ℝ) / (2 : ℝ) ^ n) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hexp : ((2 ^ n : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n) = 1 := by
    push_cast
    have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    field_simp [hpow]
  rw [hexp, Real.rpow_one]

private lemma hancl_ratio_tendsto_zero {A : ℝ} {d : ℕ → ℝ} {a b : ℕ → ℤ}
    (hA : 1 < A) (hd : ∀ n, 1 < d n) (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hconv : Multipliable d)
    (hlim_a : Tendsto (fun n ↦ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 A))
    (hlim_db : Tendsto (fun n ↦ (d n) ^ (2 ^ n) / (b n : ℝ)) atTop atTop) :
    Tendsto (fun n ↦ ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) / ((b n : ℝ) / (a n : ℝ)))
      atTop (𝓝 0) := by
  let x : ℕ → ℝ := fun n ↦ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)
  let r : ℕ → ℝ := fun n ↦ (d (n + 1)) ^ 2 * x n / (x (n + 1)) ^ 2
  have hd_one : Tendsto (fun n ↦ d (n + 1)) atTop (𝓝 1) :=
    (hancl_tendsto_atTop_one hd hconv).comp (tendsto_add_atTop_nat 1)
  have hx_succ : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 A) :=
    hlim_a.comp (tendsto_add_atTop_nat 1)
  have hr_lim : Tendsto r atTop (𝓝 (1 ^ 2 * A / A ^ 2)) := by
    refine ((hd_one.pow 2).mul hlim_a).div (hx_succ.pow 2) ?_
    exact pow_ne_zero 2 (zero_lt_one.trans hA).ne'
  have hA_inv_eq : (1 : ℝ) ^ 2 * A / A ^ 2 = A⁻¹ := by
    have hAne : A ≠ 0 := (zero_lt_one.trans hA).ne'
    field_simp [hAne]
  rw [hA_inv_eq] at hr_lim
  let c : ℝ := (A⁻¹ + 1) / 2
  have hA_inv_lt : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ hA
  have hA_inv_lt_c : A⁻¹ < c := by dsimp [c]; linarith
  have hc_lt_one : c < 1 := by dsimp [c]; linarith
  have hc_nonneg : 0 ≤ c := by
    have hA_pos : 0 < A := zero_lt_one.trans hA
    dsimp [c]
    positivity
  have hr_le_c : ∀ᶠ n in atTop, r n ≤ c := hr_lim.eventually_le_const hA_inv_lt_c
  have hdb_succ : Tendsto (fun n ↦ (d (n + 1)) ^ (2 ^ (n + 1)) / (b (n + 1) : ℝ))
      atTop atTop := hlim_db.comp (tendsto_add_atTop_nat 1)
  have hb_le_d : ∀ᶠ n in atTop, (b (n + 1) : ℝ) ≤ (d (n + 1)) ^ (2 ^ (n + 1)) := by
    filter_upwards [hdb_succ.eventually_ge_atTop 1] with n hn
    have hbp : (0 : ℝ) < (b (n + 1) : ℝ) := Int.cast_pos.mpr (hb (n + 1))
    rwa [one_le_div hbp] at hn
  have hc_pow_zero : Tendsto (fun n : ℕ ↦ c ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc_pow_zero ?_ ?_
  · filter_upwards with n
    have hap : (0 : ℝ) < (a n : ℝ) := Int.cast_pos.mpr (ha n)
    have hbp : (0 : ℝ) < (b n : ℝ) := Int.cast_pos.mpr (hb n)
    have hap1 : (0 : ℝ) < (a (n + 1) : ℝ) := Int.cast_pos.mpr (ha (n + 1))
    have hbp1 : (0 : ℝ) < (b (n + 1) : ℝ) := Int.cast_pos.mpr (hb (n + 1))
    positivity
  · filter_upwards [hr_le_c, hb_le_d] with n hrc hbd
    have hap : (0 : ℝ) < (a n : ℝ) := Int.cast_pos.mpr (ha n)
    have hap1 : (0 : ℝ) < (a (n + 1) : ℝ) := Int.cast_pos.mpr (ha (n + 1))
    have hbp : (1 : ℝ) ≤ (b n : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr (hb n)
    have hbp1 : (0 : ℝ) < (b (n + 1) : ℝ) := Int.cast_pos.mpr (hb (n + 1))
    have hx_eq : x n ^ (2 ^ n) = (a n : ℝ) := rpow_one_div_pow_two_pow hap n
    have hx1_eq : (x (n + 1) ^ 2) ^ (2 ^ n) = (a (n + 1) : ℝ) := by
      rw [← pow_mul, show 2 * 2 ^ n = 2 ^ (n + 1) by ring]
      exact rpow_one_div_pow_two_pow hap1 (n + 1)
    have hdn1_eq : (d (n + 1) ^ 2) ^ (2 ^ n) = d (n + 1) ^ (2 ^ (n + 1)) := by
      rw [← pow_mul, show 2 * 2 ^ n = 2 ^ (n + 1) by ring]
    have hr_nonneg : 0 ≤ r n := by
      have hd1 : 0 ≤ d (n + 1) := (zero_lt_one.trans (hd (n + 1))).le
      have hxn : 0 ≤ x n := Real.rpow_nonneg hap.le _
      have hxn1 : 0 ≤ x (n + 1) := Real.rpow_nonneg hap1.le _
      dsimp [r]
      positivity
    have hstep1 : ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) / ((b n : ℝ) / (a n : ℝ)) ≤
        (b (n + 1) : ℝ) * (a n : ℝ) / (a (n + 1) : ℝ) := by
      rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div,
        div_le_div_iff₀ (mul_pos hap1 (zero_lt_one.trans_le hbp)) hap1]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hap1.le hbp) (mul_pos hbp1 hap).le
    have hstep2 : (b (n + 1) : ℝ) * (a n : ℝ) / (a (n + 1) : ℝ) ≤
        d (n + 1) ^ (2 ^ (n + 1)) * (a n : ℝ) / (a (n + 1) : ℝ) := by
      gcongr
    have hpow_eq : d (n + 1) ^ (2 ^ (n + 1)) * (a n : ℝ) / (a (n + 1) : ℝ) =
        (r n) ^ (2 ^ n) := by
      rw [← hx_eq, ← hx1_eq, ← hdn1_eq]
      dsimp [r]
      rw [div_pow, mul_pow]
    have hpow_le : (r n) ^ (2 ^ n) ≤ c ^ (2 ^ n) := pow_le_pow_left₀ hr_nonneg hrc (2 ^ n)
    have hpow_geom : c ^ (2 ^ n) ≤ c ^ n :=
      pow_le_pow_of_le_one hc_nonneg hc_lt_one.le (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    linarith [hstep1, hstep2, hpow_eq ▸ hpow_le, hpow_geom]

/-- The Hančl series `∑' n, b n / a n` is summable by the ratio test (with limiting ratio `0`). -/
theorem summable_hancl_series {A : ℝ} {d : ℕ → ℝ} {a b : ℕ → ℤ}
    (hA : 1 < A) (hd : ∀ n, 1 < d n) (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hconv : Multipliable d)
    (hlim_a : Tendsto (fun n ↦ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 A))
    (hlim_db : Tendsto (fun n ↦ (d n) ^ (2 ^ n) / (b n : ℝ)) atTop atTop) :
    Summable (fun n ↦ (b n : ℝ) / (a n : ℝ)) := by
  refine summable_of_ratio_test_tendsto_lt_one zero_lt_one ?_ ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hap : (0 : ℝ) < (a n : ℝ) := Int.cast_pos.mpr (ha n)
    have hbp : (0 : ℝ) < (b n : ℝ) := Int.cast_pos.mpr (hb n)
    exact (div_pos hbp hap).ne'
  · have hnorm : (fun n ↦ ‖(b (n + 1) : ℝ) / (a (n + 1) : ℝ)‖ / ‖(b n : ℝ) / (a n : ℝ)‖) =
        fun n ↦ ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) / ((b n : ℝ) / (a n : ℝ)) := by
      ext n
      have hap : 0 ≤ (a n : ℝ) := (Int.cast_pos.mpr (ha n)).le
      have hbp : 0 ≤ (b n : ℝ) := (Int.cast_pos.mpr (hb n)).le
      have hap1 : 0 ≤ (a (n + 1) : ℝ) := (Int.cast_pos.mpr (ha (n + 1))).le
      have hbp1 : 0 ≤ (b (n + 1) : ℝ) := (Int.cast_pos.mpr (hb (n + 1))).le
      simp [Real.norm_of_nonneg (div_nonneg hbp1 hap1), Real.norm_of_nonneg (div_nonneg hbp hap)]
    rw [hnorm]
    exact hancl_ratio_tendsto_zero hA hd ha hb hconv hlim_a hlim_db

/-- Eventually, each tail of `∑' j, b j / a j` is at most twice its leading term. -/
theorem hancl_tail_tsum_le {A : ℝ} {d : ℕ → ℝ} {a b : ℕ → ℤ}
    (hA : 1 < A) (hd : ∀ n, 1 < d n) (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hconv : Multipliable d)
    (hlim_a : Tendsto (fun n ↦ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 A))
    (hlim_db : Tendsto (fun n ↦ (d n) ^ (2 ^ n) / (b n : ℝ)) atTop atTop) :
    ∀ᶠ n in atTop,
      (∑' j, (b (n + j) : ℝ) / (a (n + j) : ℝ)) ≤ 2 * ((b n : ℝ) / (a n : ℝ)) := by
  have hsum : Summable (fun n ↦ (b n : ℝ) / (a n : ℝ)) :=
    summable_hancl_series hA hd ha hb hconv hlim_a hlim_db
  have hratio : ∀ᶠ n in atTop,
      ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) / ((b n : ℝ) / (a n : ℝ)) ≤ 1 / 2 :=
    (hancl_ratio_tendsto_zero hA hd ha hb hconv hlim_a hlim_db).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 2)
  rw [eventually_atTop] at hratio ⊢
  obtain ⟨N, hN⟩ := hratio
  refine ⟨N, fun n hn ↦ ?_⟩
  have hstep : ∀ m ≥ N,
      (b (m + 1) : ℝ) / (a (m + 1) : ℝ) ≤ (1 / 2 : ℝ) * ((b m : ℝ) / (a m : ℝ)) := by
    intro m hm
    have hap : (0 : ℝ) < (a m : ℝ) := Int.cast_pos.mpr (ha m)
    have hbp : (0 : ℝ) < (b m : ℝ) := Int.cast_pos.mpr (hb m)
    exact (div_le_iff₀ (div_pos hbp hap)).mp (hN m hm)
  have hgeom_le : ∀ j : ℕ,
      (b (n + j) : ℝ) / (a (n + j) : ℝ) ≤ (1 / 2 : ℝ) ^ j * ((b n : ℝ) / (a n : ℝ)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hmj : N ≤ n + j := le_trans hn (Nat.le_add_right n j)
      calc
        (b (n + (j + 1)) : ℝ) / (a (n + (j + 1)) : ℝ)
            = (b ((n + j) + 1) : ℝ) / (a ((n + j) + 1) : ℝ) := by rw [add_assoc]
        _ ≤ (1 / 2 : ℝ) * ((b (n + j) : ℝ) / (a (n + j) : ℝ)) := hstep (n + j) hmj
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * ((b n : ℝ) / (a n : ℝ))) := by
            gcongr
        _ = (1 / 2 : ℝ) ^ (j + 1) * ((b n : ℝ) / (a n : ℝ)) := by
            rw [pow_succ', mul_assoc]
  have hsum_tail : Summable (fun j ↦ (b (n + j) : ℝ) / (a (n + j) : ℝ)) := by
    simpa only [add_comm] using (summable_nat_add_iff n).mpr hsum
  have hsum_geom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * ((b n : ℝ) / (a n : ℝ))) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have htsum_le := hsum_tail.tsum_le_tsum hgeom_le hsum_geom
  have htsum_geom :
      (∑' j : ℕ, (1 / 2 : ℝ) ^ j * ((b n : ℝ) / (a n : ℝ))) = 2 * ((b n : ℝ) / (a n : ℝ)) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact htsum_le.trans_eq htsum_geom

/-! ### Running-supremum growth and `ALPHA` contradiction -/

private noncomputable def hanclMax (a : ℕ → ℤ) (s n : ℕ) : ℝ :=
  Finset.sup' (insert s (Finset.Icc s n)) (Finset.insert_nonempty _ _)
    (fun j ↦ (a j : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ j))

private lemma hanclMax_eq_sup' {a : ℕ → ℤ} {s n : ℕ} (hsn : s ≤ n) :
    hanclMax a s n =
      Finset.sup' (Finset.Icc s n) (Finset.nonempty_Icc.mpr hsn)
        (fun j ↦ (a j : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ j)) := by
  have hmem : s ∈ Finset.Icc s n := Finset.mem_Icc.mpr ⟨le_rfl, hsn⟩
  have hins : insert s (Finset.Icc s n) = Finset.Icc s n := Finset.insert_eq_of_mem hmem
  dsimp [hanclMax]
  congr 1

private lemma le_hanclMax_of_mem {a : ℕ → ℤ} {s n j : ℕ} (hj : j ∈ Finset.Icc s n) :
    (a j : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ j) ≤ hanclMax a s n :=
  Finset.le_sup' (fun i ↦ (a i : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ i)) (Finset.mem_insert_of_mem hj)

private lemma one_le_hanclMax {a : ℕ → ℤ} (ha : ∀ n, 0 < a n) (s n : ℕ) :
    1 ≤ hanclMax a s n := by
  have hs_le : (a s : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ s) ≤ hanclMax a s n :=
    Finset.le_sup' (fun i ↦ (a i : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ i))
      (Finset.mem_insert_self s (Finset.Icc s n))
  have ha_ge : (1 : ℝ) ≤ (a s : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr (ha s)
  exact le_trans (Real.one_le_rpow ha_ge (by positivity)) hs_le

private lemma hanclMax_succ_eq {a : ℕ → ℤ} {s n : ℕ} (hsn : s ≤ n) :
    hanclMax a s (n + 1) =
      max ((a (n + 1) : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ (n + 1))) (hanclMax a s n) := by
  have hsn1 : s ≤ n + 1 := Nat.le_succ_of_le hsn
  rw [hanclMax_eq_sup' hsn1, hanclMax_eq_sup' hsn]
  have hIcc : Finset.Icc s (n + 1) = insert (n + 1) (Finset.Icc s n) := by
    simpa [Nat.succ_eq_add_one] using (Finset.insert_Icc_right_eq_Icc_succ hsn1).symm
  have hne : (Finset.Icc s n).Nonempty := Finset.nonempty_Icc.mpr hsn
  simp_rw [hIcc]
  exact Finset.sup'_insert hne _

private lemma hancl_exists_ge_d_mul_sup_le {A : ℝ} {d : ℕ → ℝ} {a : ℕ → ℤ} {s : ℕ}
    (hd : ∀ n, 1 < d n) (ha : ∀ n, 0 < a n) (hconv : Multipliable d)
    (hlim_a : Tendsto (fun n ↦ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 A))
    (htail : ∀ n, s ≤ n → (∏' j, d (j + n)) < A / hanclMax a s n) :
    ∀ m ≥ s, ∃ n ≥ m,
      d (n + 1) * hanclMax a s n ≤ (a (n + 1) : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ (n + 1)) := by
  intro m hsm
  by_contra! hcontra
  have hstep : ∀ k : ℕ,
      hanclMax a s (m + k) ≤ (∏ i ∈ Finset.range k, d (m + 1 + i)) * hanclMax a s m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsmk : s ≤ m + k := le_trans hsm (Nat.le_add_right m k)
      have hk_lt : (a (m + k + 1) : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ (m + k + 1)) <
          d (m + k + 1) * hanclMax a s (m + k) := hcontra (m + k) (Nat.le_add_right m k)
      have hmax_le : hanclMax a s (m + k + 1) ≤ d (m + k + 1) * hanclMax a s (m + k) := by
        rw [hanclMax_succ_eq hsmk]
        refine max_le hk_lt.le ?_
        have hM_pos : 0 ≤ hanclMax a s (m + k) := (zero_le_one.trans (one_le_hanclMax ha s _))
        exact le_mul_of_one_le_left hM_pos (hd (m + k + 1)).le
      calc
        hanclMax a s (m + (k + 1)) = hanclMax a s (m + k + 1) := by rw [add_assoc]
        _ ≤ d (m + k + 1) * hanclMax a s (m + k) := hmax_le
        _ ≤ d (m + k + 1) * ((∏ i ∈ Finset.range k, d (m + 1 + i)) * hanclMax a s m) := by
            gcongr
            exact (zero_lt_one.trans (hd (m + k + 1))).le
        _ = (∏ i ∈ Finset.range (k + 1), d (m + 1 + i)) * hanclMax a s m := by
            rw [Finset.prod_range_succ, add_right_comm m k 1]
            ring
  have hprod_le : ∀ k : ℕ, (∏ i ∈ Finset.range k, d (m + 1 + i)) ≤ ∏' j, d (j + m) := by
    intro k
    have hlog_sum : ∑ i ∈ Finset.range k, Real.log (d (m + 1 + i)) ≤
        ∑' j, Real.log (d (m + j)) := by
      have hsum_m : Summable (fun j ↦ Real.log (d (m + j))) := by
        simpa only [add_comm] using
          (summable_nat_add_iff m).mpr (hancl_hasSum_log hd hconv).summable
      have hsum_eq : ∑ i ∈ Finset.range k, Real.log (d (m + 1 + i)) =
          ∑ i ∈ Finset.Ico 1 (k + 1), Real.log (d (m + i)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp [add_assoc]
      rw [hsum_eq]
      exact hsum_m.sum_le_tsum (Finset.Ico 1 (k + 1)) fun j _ ↦ Real.log_nonneg (hd (m + j)).le
    have h_pos_prod : 0 < ∏ i ∈ Finset.range k, d (m + 1 + i) :=
      Finset.prod_pos fun i _ ↦ zero_lt_one.trans (hd (m + 1 + i))
    have h_log_prod : Real.log (∏ i ∈ Finset.range k, d (m + 1 + i)) =
        ∑ i ∈ Finset.range k, Real.log (d (m + 1 + i)) :=
      Real.log_prod fun i _ ↦ (zero_lt_one.trans (hd (m + 1 + i))).ne'
    have h_comm : (∏' j, d (j + m)) = ∏' j, d (m + j) :=
      tprod_congr fun j ↦ by rw [add_comm]
    rw [h_comm, hancl_tprod_nat_add_eq_exp hd hconv m, ← Real.exp_log h_pos_prod, h_log_prod]
    exact Real.exp_le_exp.mpr hlog_sum
  have hlim_sub : Tendsto (fun k : ℕ ↦ (a (m + k) : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ (m + k)))
      atTop (𝓝 A) := by
    simpa [Function.comp_def, add_comm] using hlim_a.comp (tendsto_add_atTop_nat m)
  have hbound_k : ∀ k : ℕ,
      (a (m + k) : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ (m + k)) ≤
        (∏' j, d (j + m)) * hanclMax a s m := by
    intro k
    have hM_nonneg : 0 ≤ hanclMax a s m := zero_le_one.trans (one_le_hanclMax ha s m)
    have hmem : m + k ∈ Finset.Icc s (m + k) :=
      Finset.mem_Icc.mpr ⟨le_trans hsm (Nat.le_add_right m k), le_rfl⟩
    calc
      (a (m + k) : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ (m + k)) ≤ hanclMax a s (m + k) :=
          le_hanclMax_of_mem hmem
      _ ≤ (∏ i ∈ Finset.range k, d (m + 1 + i)) * hanclMax a s m := hstep k
      _ ≤ (∏' j, d (j + m)) * hanclMax a s m := mul_le_mul_of_nonneg_right (hprod_le k) hM_nonneg
  have hA_le : A ≤ (∏' j, d (j + m)) * hanclMax a s m := le_of_tendsto hlim_sub
    (Eventually.of_forall hbound_k)
  have hM_pos : 0 < hanclMax a s m := lt_of_lt_of_le zero_lt_one (one_le_hanclMax ha s m)
  have hlt_A : (∏' j, d (j + m)) * hanclMax a s m < A :=
    (lt_div_iff₀ hM_pos).mp (htail m hsm)
  linarith

private lemma hancl_alpha_ge_one {a b : ℕ → ℤ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    {p q : ℤ} (hq : 0 < q)
    (hpq : HasSum (fun n ↦ (b (n + 1) : ℝ) / (a (n + 1) : ℝ)) ((p : ℝ) / (q : ℝ))) (n : ℕ) :
    1 ≤ (q : ℝ) * (∏ j ∈ Finset.Icc 1 n, (a j : ℝ)) *
      (∑' j, (b (j + n + 1) : ℝ) / (a (j + n + 1) : ℝ)) := by
  let f : ℕ → ℝ := fun k ↦ (b (k + 1) : ℝ) / (a (k + 1) : ℝ)
  have hsum_f : Summable f := hpq.summable
  have hsum_tail : Summable (fun j ↦ f (j + n)) := (summable_nat_add_iff n).mpr hsum_f
  have htail_pos : 0 < ∑' j, (b (j + n + 1) : ℝ) / (a (j + n + 1) : ℝ) := by
    have h0 : 0 < f (0 + n) := by
      have hap : (0 : ℝ) < (a (0 + n + 1) : ℝ) := Int.cast_pos.mpr (ha _)
      have hbp : (0 : ℝ) < (b (0 + n + 1) : ℝ) := Int.cast_pos.mpr (hb _)
      exact div_pos hbp hap
    have hnonneg : ∀ j, 0 ≤ f (j + n) := fun j ↦ by
      have hap : (0 : ℝ) < (a (j + n + 1) : ℝ) := Int.cast_pos.mpr (ha _)
      have hbp : (0 : ℝ) < (b (j + n + 1) : ℝ) := Int.cast_pos.mpr (hb _)
      exact (div_pos hbp hap).le
    simpa [f, add_assoc] using hsum_tail.tsum_pos hnonneg 0 h0
  have hprod_pos : 0 < ∏ j ∈ Finset.Icc 1 n, (a j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Int.cast_pos.mpr (ha j)
  have hpos : 0 < (q : ℝ) * (∏ j ∈ Finset.Icc 1 n, (a j : ℝ)) *
      (∑' j, (b (j + n + 1) : ℝ) / (a (j + n + 1) : ℝ)) :=
    mul_pos (mul_pos (Int.cast_pos.mpr hq) hprod_pos) htail_pos
  have hIcc_eq : Finset.Icc 1 n = Finset.Ico 1 (n + 1) :=
    by simpa [Nat.succ_eq_add_one] using (Finset.Ico_succ_right_eq_Icc 1 n).symm
  have hprod_eq : (∏ j ∈ Finset.Icc 1 n, (a j : ℝ)) =
      ((∏ k ∈ Finset.range n, a (k + 1) : ℤ) : ℝ) := by
    rw [hIcc_eq, Finset.prod_Ico_eq_prod_range, Int.cast_prod]
    simp [add_comm]
  have hsplit := hsum_f.sum_add_tsum_nat_add n
  rw [hpq.tsum_eq] at hsplit
  have htail_eq : (∑' j, (b (j + n + 1) : ℝ) / (a (j + n + 1) : ℝ)) =
      (p : ℝ) / (q : ℝ) - ∑ k ∈ Finset.range n, f k := by
    change ∑' j, f (j + n) = (p : ℝ) / (q : ℝ) - ∑ k ∈ Finset.range n, f k
    linarith
  let P : ℤ := ∏ k ∈ Finset.range n, a (k + 1)
  have hsum_int : (P : ℝ) * ∑ k ∈ Finset.range n, f k =
      ((∑ k ∈ Finset.range n, b (k + 1) * ∏ i ∈ (Finset.range n).erase k, a (i + 1) : ℤ) : ℝ) := by
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hP_split : (P : ℝ) =
        (a (k + 1) : ℝ) * ((∏ i ∈ (Finset.range n).erase k, a (i + 1) : ℤ) : ℝ) := by
      dsimp [P]
      rw [Int.cast_prod, Int.cast_prod, ← Finset.mul_prod_erase _ _ hk]
    have ha_ne : (a (k + 1) : ℝ) ≠ 0 := (Int.cast_pos.mpr (ha (k + 1))).ne'
    dsimp [f]
    rw [hP_split]
    push_cast
    field_simp [ha_ne]
  have halpha_int : (q : ℝ) * (∏ j ∈ Finset.Icc 1 n, (a j : ℝ)) *
      (∑' j, (b (j + n + 1) : ℝ) / (a (j + n + 1) : ℝ)) =
      ((p * P - q * ∑ k ∈ Finset.range n,
        b (k + 1) * ∏ i ∈ (Finset.range n).erase k, a (i + 1) : ℤ) : ℝ) := by
    rw [hprod_eq, htail_eq]
    have hq_ne : (q : ℝ) ≠ 0 := (Int.cast_pos.mpr hq).ne'
    have h1 : (q : ℝ) * (P : ℝ) * ((p : ℝ) / (q : ℝ) - ∑ k ∈ Finset.range n, f k) =
        (p : ℝ) * (P : ℝ) - (q : ℝ) * ((P : ℝ) * ∑ k ∈ Finset.range n, f k) := by
      field_simp [hq_ne]
    rw [h1, hsum_int]
    push_cast
    ring
  rw [halpha_int] at hpos ⊢
  exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_pos.mp hpos)

private lemma hancl_alpha_exists_lt_one {d : ℕ → ℝ} {a b : ℕ → ℤ} {s : ℕ} {q : ℤ}
    (hd : ∀ n, 1 < d n) (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hs_pos : 0 < s) (hq : 0 < q)
    (htail_sum : ∀ᶠ n in atTop,
      (∑' j, (b (n + j) : ℝ) / (a (n + j) : ℝ)) ≤ 2 * ((b n : ℝ) / (a n : ℝ)))
    (hshow9 : ∀ m ≥ s, ∃ n ≥ m,
      d (n + 1) * hanclMax a s n ≤ (a (n + 1) : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ (n + 1)))
    (hlim_db : Tendsto (fun n ↦ (d n) ^ (2 ^ n) / (b n : ℝ)) atTop atTop) :
    ∃ n, (q : ℝ) * (∏ j ∈ Finset.Icc 1 n, (a j : ℝ)) *
      (∑' j, (b (j + n + 1) : ℝ) / (a (j + n + 1) : ℝ)) < 1 := by
  let C : ℝ := 2 * (q : ℝ) * ∏ j ∈ Finset.Ico 1 s, (a j : ℝ)
  have hC_pos : 0 < C := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq
    have hprod_pos : 0 < ∏ j ∈ Finset.Ico 1 s, (a j : ℝ) :=
      Finset.prod_pos fun j _ ↦ Int.cast_pos.mpr (ha j)
    dsimp [C]
    positivity
  rw [eventually_atTop] at htail_sum
  obtain ⟨N₁, hN₁⟩ := htail_sum
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlim_db.eventually_gt_atTop C)
  let m : ℕ := max s (max N₁ N₂)
  obtain ⟨n, hmn, hn_ineq⟩ := hshow9 m (le_max_left _ _)
  refine ⟨n, ?_⟩
  have hsn : s ≤ n := le_trans (le_max_left _ _) hmn
  have hN1_n1 : N₁ ≤ n + 1 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right s _)) (Nat.le_succ_of_le hmn)
  have hN2_n1 : N₂ ≤ n + 1 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right s _)) (Nat.le_succ_of_le hmn)
  have htail_bd : (∑' j, (b (j + n + 1) : ℝ) / (a (j + n + 1) : ℝ)) ≤
      2 * ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) := by
    have h_rw : (∑' j, (b (j + n + 1) : ℝ) / (a (j + n + 1) : ℝ)) =
        ∑' j, (b (n + 1 + j) : ℝ) / (a (n + 1 + j) : ℝ) := by
      refine tsum_congr fun j ↦ ?_
      have hj : j + n + 1 = n + 1 + j := by omega
      rw [hj]
    rw [h_rw]
    exact hN₁ (n + 1) hN1_n1
  let M : ℝ := hanclMax a s n
  have hM_ge_one : 1 ≤ M := one_le_hanclMax ha s n
  have hprod_split : (∏ j ∈ Finset.Icc 1 n, (a j : ℝ)) =
      (∏ j ∈ Finset.Ico 1 s, (a j : ℝ)) * (∏ j ∈ Finset.Icc s n, (a j : ℝ)) := by
    have h1 : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
      simpa [Nat.succ_eq_add_one] using (Finset.Ico_succ_right_eq_Icc 1 n).symm
    have h2 : Finset.Icc s n = Finset.Ico s (n + 1) := by
      simpa [Nat.succ_eq_add_one] using (Finset.Ico_succ_right_eq_Icc s n).symm
    rw [h1, h2]
    exact (Finset.prod_Ico_consecutive (fun j ↦ (a j : ℝ)) hs_pos (Nat.le_succ_of_le hsn)).symm
  have hprod_sn : (∏ j ∈ Finset.Icc s n, (a j : ℝ)) ≤ M ^ (2 ^ (n + 1)) := by
    have hterm_le : ∀ j ∈ Finset.Icc s n, (a j : ℝ) ≤ M ^ (2 ^ j) := by
      intro j hj
      have hap : (0 : ℝ) < (a j : ℝ) := Int.cast_pos.mpr (ha j)
      have hx_le : (a j : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ j) ≤ M := le_hanclMax_of_mem hj
      have hx_nonneg : 0 ≤ (a j : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ j) := Real.rpow_nonneg hap.le _
      simpa only [rpow_one_div_pow_two_pow hap j] using pow_le_pow_left₀ hx_nonneg hx_le (2 ^ j)
    have hprod_le1 : (∏ j ∈ Finset.Icc s n, (a j : ℝ)) ≤ ∏ j ∈ Finset.Icc s n, M ^ (2 ^ j) :=
      Finset.prod_le_prod₀ (fun j _ ↦ (Int.cast_pos.mpr (ha j)).le) hterm_le
    have hprod_pow : (∏ j ∈ Finset.Icc s n, M ^ (2 ^ j)) = M ^ (∑ j ∈ Finset.Icc s n, 2 ^ j) :=
      Finset.prod_pow_eq_pow_sum (Finset.Icc s n) (fun j ↦ 2 ^ j) M
    have hsum_exp_le : (∑ j ∈ Finset.Icc s n, 2 ^ j) ≤ 2 ^ (n + 1) := by
      have hsub : Finset.Icc s n ⊆ Finset.range (n + 1) := fun j hj ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
      have hle1 : (∑ j ∈ Finset.Icc s n, 2 ^ j) ≤ ∑ j ∈ Finset.range (n + 1), 2 ^ j :=
        Finset.sum_le_sum_of_subset hsub
      have hrange_lt : ∀ k : ℕ, (∑ j ∈ Finset.range k, 2 ^ j) < 2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega
      exact hle1.trans (hrange_lt (n + 1)).le
    exact hprod_le1.trans (hprod_pow ▸ pow_le_pow_right₀ hM_ge_one hsum_exp_le)
  have hM_pow_le : M ^ (2 ^ (n + 1)) ≤ (a (n + 1) : ℝ) / d (n + 1) ^ (2 ^ (n + 1)) := by
    have hap1 : (0 : ℝ) < (a (n + 1) : ℝ) := Int.cast_pos.mpr (ha (n + 1))
    have hdn1 : 0 < d (n + 1) := zero_lt_one.trans (hd (n + 1))
    have hpow_le := pow_le_pow_left₀ (mul_nonneg hdn1.le (zero_le_one.trans hM_ge_one))
      hn_ineq (2 ^ (n + 1))
    rw [mul_pow, rpow_one_div_pow_two_pow hap1 (n + 1)] at hpow_le
    exact (le_div_iff₀' (pow_pos hdn1 _)).mpr hpow_le
  have hq_nonneg : 0 ≤ (q : ℝ) := (Int.cast_pos.mpr hq).le
  have hprefix_nonneg : 0 ≤ ∏ j ∈ Finset.Ico 1 s, (a j : ℝ) :=
    Finset.prod_nonneg fun j _ ↦ (Int.cast_pos.mpr (ha j)).le
  have hprod_bd : (q : ℝ) * (∏ j ∈ Finset.Icc 1 n, (a j : ℝ)) ≤
      (q : ℝ) * (∏ j ∈ Finset.Ico 1 s, (a j : ℝ)) * M ^ (2 ^ (n + 1)) := by
    rw [hprod_split, mul_assoc]
    gcongr
  have htail_nonneg : 0 ≤ ∑' j, (b (j + n + 1) : ℝ) / (a (j + n + 1) : ℝ) :=
    tsum_nonneg fun j ↦ div_nonneg (Int.cast_pos.mpr (hb _)).le (Int.cast_pos.mpr (ha _)).le
  have h1 : (q : ℝ) * (∏ j ∈ Finset.Icc 1 n, (a j : ℝ)) *
      (∑' j, (b (j + n + 1) : ℝ) / (a (j + n + 1) : ℝ)) ≤
      (q : ℝ) * (∏ j ∈ Finset.Ico 1 s, (a j : ℝ)) * M ^ (2 ^ (n + 1)) *
        (2 * ((b (n + 1) : ℝ) / (a (n + 1) : ℝ))) :=
    mul_le_mul hprod_bd htail_bd htail_nonneg (by positivity)
  have h2 : (q : ℝ) * (∏ j ∈ Finset.Ico 1 s, (a j : ℝ)) * M ^ (2 ^ (n + 1)) *
      (2 * ((b (n + 1) : ℝ) / (a (n + 1) : ℝ))) =
      C * M ^ (2 ^ (n + 1)) * ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) := by
    dsimp [C]
    ring
  have h3 : C * M ^ (2 ^ (n + 1)) * ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) ≤
      C * ((a (n + 1) : ℝ) / d (n + 1) ^ (2 ^ (n + 1))) *
        ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) := by
    have hba_nonneg : 0 ≤ (b (n + 1) : ℝ) / (a (n + 1) : ℝ) :=
      div_nonneg (Int.cast_pos.mpr (hb (n + 1))).le (Int.cast_pos.mpr (ha (n + 1))).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_pow_le hC_pos.le) hba_nonneg
  have ha1_ne : (a (n + 1) : ℝ) ≠ 0 := (Int.cast_pos.mpr (ha (n + 1))).ne'
  have h4 : C * ((a (n + 1) : ℝ) / d (n + 1) ^ (2 ^ (n + 1))) *
      ((b (n + 1) : ℝ) / (a (n + 1) : ℝ)) =
      C * (b (n + 1) : ℝ) / d (n + 1) ^ (2 ^ (n + 1)) := by
    field_simp [ha1_ne]
  have h5 : C * (b (n + 1) : ℝ) / d (n + 1) ^ (2 ^ (n + 1)) < 1 := by
    have hbp1 : (0 : ℝ) < (b (n + 1) : ℝ) := Int.cast_pos.mpr (hb (n + 1))
    have hdp1 : 0 < d (n + 1) ^ (2 ^ (n + 1)) := pow_pos (zero_lt_one.trans (hd (n + 1))) _
    have hdb_gt : C < d (n + 1) ^ (2 ^ (n + 1)) / (b (n + 1) : ℝ) := hN₂ (n + 1) hN2_n1
    rw [div_lt_one hdp1]
    exact (lt_div_iff₀ hbp1).mp hdb_gt
  linarith

/-! ### Main theorems -/

/-- Hančl's irrationality criterion for rapidly convergent series. -/
theorem hancl_thm_3 {A : ℝ} {d : ℕ → ℝ} {a b : ℕ → ℤ}
    (hA : 1 < A) (hd : ∀ n, 1 < d n) (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hconv : Multipliable d)
    (hlim_a : Tendsto (fun n ↦ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 A))
    (hprod : ∀ᶠ n in atTop,
      (∏' j, d (n + j)) < A / (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n))
    (hlim_db : Tendsto (fun n ↦ (d n) ^ (2 ^ n) / (b n : ℝ)) atTop atTop) :
    Irrational (∑' n, (b n : ℝ) / (a n : ℝ)) := by
  by_contra hnot
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hnot
  have hsum : Summable (fun n ↦ (b n : ℝ) / (a n : ℝ)) :=
    summable_hancl_series hA hd ha hb hconv hlim_a hlim_db
  have hsplit := hsum.sum_add_tsum_nat_add 1
  have htail_rat : (∑' n, (b (n + 1) : ℝ) / (a (n + 1) : ℝ)) ∈ Set.range ((↑) : ℚ → ℝ) := by
    refine ⟨r - (b 0 : ℚ) / (a 0 : ℚ), ?_⟩
    have h0 : (∑ i ∈ Finset.range 1, (b i : ℝ) / (a i : ℝ)) = (b 0 : ℝ) / (a 0 : ℝ) := by simp
    push_cast
    linarith [hsplit, hr, h0]
  obtain ⟨r', hr'⟩ := htail_rat
  let q : ℤ := (r'.den : ℤ)
  let p : ℤ := r'.num
  have hq_pos : 0 < q := Int.natCast_pos.mpr r'.pos
  have hpq_eq : (p : ℝ) / (q : ℝ) = ∑' n, (b (n + 1) : ℝ) / (a (n + 1) : ℝ) := by
    rw [← hr', Rat.cast_def]
    dsimp [p, q]
    simp
  have hsum1 : Summable (fun n ↦ (b (n + 1) : ℝ) / (a (n + 1) : ℝ)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hpq : HasSum (fun n ↦ (b (n + 1) : ℝ) / (a (n + 1) : ℝ)) ((p : ℝ) / (q : ℝ)) := by
    rw [hpq_eq]
    exact hsum1.hasSum
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp hprod
  let s : ℕ := max s₀ 1
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htail_sup : ∀ n, s ≤ n → (∏' j, d (j + n)) < A / hanclMax a s n := by
    intro n hsn
    rw [hanclMax_eq_sup' hsn]
    exact hancl_tprod_tail_lt_sup hA hd ha hconv (fun k hk ↦ hs₀ k (le_trans (le_max_left _ _) hk))
      n hsn
  have hshow9 := hancl_exists_ge_d_mul_sup_le hd ha hconv hlim_a htail_sup
  have htail_sum := hancl_tail_tsum_le hA hd ha hb hconv hlim_a hlim_db
  obtain ⟨n, hn_lt⟩ :=
    hancl_alpha_exists_lt_one hd ha hb hs_pos hq_pos htail_sum hshow9 hlim_db
  have hn_ge := hancl_alpha_ge_one ha hb hq_pos hpq n
  linarith

/-- Explicit geometric specialization of Hančl's irrationality criterion using
`d n = 1 + (2 / 3) ^ n`. -/
theorem hancl_cor_2 {A : ℝ} {a b : ℕ → ℤ}
    (hA : 1 < A) (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hlim_a : Tendsto (fun n ↦ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 A))
    (hbound : ∀ᶠ n in atTop,
      (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) * (1 + 4 * (2 / 3 : ℝ) ^ n) ≤ A ∧
        (b n : ℝ) ≤ (2 : ℝ) ^ ((4 / 3 : ℝ) ^ (n - 1))) :
    Irrational (∑' n, (b n : ℝ) / (a n : ℝ)) := by
  let d : ℕ → ℝ := fun n ↦ 1 + (2 / 3 : ℝ) ^ n
  have hd : ∀ n, 1 < d n := fun n ↦ by
    dsimp [d]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2 / 3) n]
  have hsum_geom : Summable (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hconv : Multipliable d := Real.multipliable_one_add_of_summable hsum_geom
  have hgeom_zero : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hprod : ∀ᶠ n in atTop, (∏' j, d (n + j)) < A / (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) := by
    filter_upwards [hbound, hgeom_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 12)]
      with n ⟨hAn, _⟩ hu
    have htail_exp : (∏' j, d (n + j)) ≤ Real.exp (3 * (2 / 3 : ℝ) ^ n) := by
      rw [hancl_tprod_nat_add_eq_exp hd hconv n]
      refine Real.exp_le_exp.mpr ?_
      have hlog_le : ∀ j : ℕ, Real.log (d (n + j)) ≤ (2 / 3 : ℝ) ^ (n + j) := fun j ↦ by
        have hpos : 0 < d (n + j) := zero_lt_one.trans (hd (n + j))
        simpa [d] using Real.log_le_sub_one_of_pos hpos
      have hsum_log : Summable (fun j ↦ Real.log (d (n + j))) := by
        simpa only [add_comm] using
          (summable_nat_add_iff n).mpr (hancl_hasSum_log hd hconv).summable
      have hsum_tail_g : Summable (fun j : ℕ ↦ (2 / 3 : ℝ) ^ (n + j)) := by
        simpa only [add_comm] using (summable_nat_add_iff n).mpr hsum_geom
      have hle_tsum := hsum_log.tsum_le_tsum hlog_le hsum_tail_g
      have htsum_val : (∑' j : ℕ, (2 / 3 : ℝ) ^ (n + j)) = 3 * (2 / 3 : ℝ) ^ n := by
        have h_mul : (fun j : ℕ ↦ (2 / 3 : ℝ) ^ (n + j)) =
            fun j : ℕ ↦ (2 / 3 : ℝ) ^ n * (2 / 3 : ℝ) ^ j := by
          ext j
          rw [pow_add]
        rw [h_mul, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
        ring
      exact hle_tsum.trans_eq htsum_val
    have hu_pos : 0 < (2 / 3 : ℝ) ^ n := by positivity
    have hexp_lt : Real.exp (3 * (2 / 3 : ℝ) ^ n) < 1 + 4 * (2 / 3 : ℝ) ^ n := by
      have h1 : 1 - 3 * (2 / 3 : ℝ) ^ n ≤ Real.exp (- (3 * (2 / 3 : ℝ) ^ n)) := by
        linarith [Real.add_one_le_exp (- (3 * (2 / 3 : ℝ) ^ n))]
      have h_sub_pos : 0 < 1 - 3 * (2 / 3 : ℝ) ^ n := by linarith
      have hexp_le : Real.exp (3 * (2 / 3 : ℝ) ^ n) ≤ (1 - 3 * (2 / 3 : ℝ) ^ n)⁻¹ := by
        rw [Real.exp_neg] at h1
        exact le_inv_of_le_inv₀ h_sub_pos h1
      have hinv_lt : (1 - 3 * (2 / 3 : ℝ) ^ n)⁻¹ < 1 + 4 * (2 / 3 : ℝ) ^ n := by
        rw [inv_lt_iff_one_lt_mul₀ h_sub_pos]
        nlinarith
      exact hexp_le.trans_lt hinv_lt
    have hx_pos : 0 < (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) :=
      Real.rpow_pos_of_pos (Int.cast_pos.mpr (ha n)) _
    have hle_div : 1 + 4 * (2 / 3 : ℝ) ^ n ≤ A / (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) := by
      rw [le_div_iff₀ hx_pos, mul_comm]
      exact hAn
    exact htail_exp.trans_lt (hexp_lt.trans_le hle_div)
  have hlim_db : Tendsto (fun n ↦ (d n) ^ (2 ^ n) / (b n : ℝ)) atTop atTop := by
    let c : ℝ := 2 / 3 - 3 / 4 * Real.log 2
    have hc_pos : 0 < c := by
      have hlog2 := Real.log_two_lt_d9
      dsimp [c]
      linarith
    have hc_tend : Tendsto (fun n : ℕ ↦ Real.exp (c * (4 / 3 : ℝ) ^ n)) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)).const_mul_atTop hc_pos)
    refine tendsto_atTop_mono' atTop ?_ hc_tend
    filter_upwards [hbound, eventually_ge_atTop 1] with n ⟨_, hbn⟩ hn1
    have hbp : (0 : ℝ) < (b n : ℝ) := Int.cast_pos.mpr (hb n)
    have hx_nonneg : 0 ≤ (2 / 3 : ℝ) ^ n := by positivity
    have hx_le_one : (2 / 3 : ℝ) ^ n ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hlog_lb : (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ n ≤ Real.log (d n) := by
      have h1 := Real.le_log_one_add_of_nonneg hx_nonneg
      have hden_pos : 0 < (2 / 3 : ℝ) ^ n + 2 := by linarith
      have hden_le : (2 / 3 : ℝ) ^ n + 2 ≤ 3 := by linarith
      have h2 : (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ n ≤ 2 * (2 / 3 : ℝ) ^ n / ((2 / 3 : ℝ) ^ n + 2) := by
        rw [le_div_iff₀ hden_pos]
        nlinarith
      exact h2.trans h1
    have hnum : Real.exp ((2 / 3 : ℝ) * (4 / 3 : ℝ) ^ n) ≤ (d n) ^ (2 ^ n) := by
      have hd_pos : 0 < d n := zero_lt_one.trans (hd n)
      rw [← Real.exp_log hd_pos, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hmul_eq : ((2 ^ n : ℕ) : ℝ) * ((2 / 3 : ℝ) * (2 / 3 : ℝ) ^ n) =
          (2 / 3 : ℝ) * (4 / 3 : ℝ) ^ n := by
        push_cast
        have hpow : ((2 : ℝ) ^ n) * ((2 / 3 : ℝ) ^ n) = (4 / 3 : ℝ) ^ n := by
          rw [← mul_pow]
          norm_num
        linarith [show ((2 : ℝ) ^ n) * ((2 / 3 : ℝ) * (2 / 3 : ℝ) ^ n) =
          (2 / 3 : ℝ) * (((2 : ℝ) ^ n) * ((2 / 3 : ℝ) ^ n)) by ring, hpow]
      rw [← hmul_eq]
      exact mul_le_mul_of_nonneg_left hlog_lb (Nat.cast_nonneg _)
    have hden_eq : (2 : ℝ) ^ ((4 / 3 : ℝ) ^ (n - 1)) =
        Real.exp ((3 / 4 * Real.log 2) * (4 / 3 : ℝ) ^ n) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      have hpow_sub : (4 / 3 : ℝ) ^ (n - 1) = (3 / 4 : ℝ) * (4 / 3 : ℝ) ^ n := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
        simp only [Nat.add_sub_cancel, pow_succ']
        ring
      rw [hpow_sub]
      ring
    have hden_le : (b n : ℝ) ≤ Real.exp ((3 / 4 * Real.log 2) * (4 / 3 : ℝ) ^ n) :=
      hbn.trans_eq hden_eq
    have hexp_ratio :
        Real.exp (c * (4 / 3 : ℝ) ^ n) =
          Real.exp ((2 / 3 : ℝ) * (4 / 3 : ℝ) ^ n) /
            Real.exp ((3 / 4 * Real.log 2) * (4 / 3 : ℝ) ^ n) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [c]
      ring
    rw [hexp_ratio]
    exact div_le_div₀ (pow_nonneg (zero_lt_one.trans (hd n)).le _) hnum hbp hden_le
  exact hancl_thm_3 hA hd ha hb hconv hlim_a hprod hlim_db

/-- Concrete non-vacuity witness satisfying all hypotheses of `hancl_cor_2` at `A = 2`. -/
theorem hancl_cor_2_witness :
    let a : ℕ → ℤ := fun n ↦
      max 1 ⌊((2 : ℝ) / (1 + 4 * (2 / 3 : ℝ) ^ n)) ^ (2 ^ n)⌋
    let b : ℕ → ℤ := fun _ ↦ 1
    (∀ n, 0 < a n) ∧ (∀ n, 0 < b n) ∧
      Tendsto (fun n ↦ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 2) ∧
      (∀ᶠ n in atTop,
        (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) * (1 + 4 * (2 / 3 : ℝ) ^ n) ≤ 2 ∧
          (b n : ℝ) ≤ (2 : ℝ) ^ ((4 / 3 : ℝ) ^ (n - 1))) ∧
      Irrational (∑' n, (b n : ℝ) / (a n : ℝ)) := by
  intro a b
  have ha : ∀ n, 0 < a n := fun n ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hb : ∀ n, 0 < b n := fun _ ↦ zero_lt_one
  let u : ℕ → ℝ := fun n ↦ (2 : ℝ) / (1 + 4 * (2 / 3 : ℝ) ^ n)
  have hgeom_zero : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu_lim : Tendsto u atTop (𝓝 2) := by
    have hden : Tendsto (fun n : ℕ ↦ 1 + 4 * (2 / 3 : ℝ) ^ n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hgeom_zero)
    have hdiv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (1 + 4 * (2 / 3 : ℝ) ^ n)) atTop (𝓝 ((2 : ℝ) / 1)) :=
      tendsto_const_nhds.div hden one_ne_zero
    simpa [u] using hdiv
  have hu_pos : ∀ n, 0 < u n := fun n ↦ by
    have hden_pos : 0 < 1 + 4 * (2 / 3 : ℝ) ^ n := by positivity
    exact div_pos two_pos hden_pos
  have hu_ge_32 : ∀ᶠ n in atTop, (3 / 2 : ℝ) ≤ u n :=
    hu_lim.eventually_const_le (by norm_num)
  have h_large_u : ∀ᶠ n in atTop, (2 : ℝ) ≤ u n ^ (2 ^ n) := by
    have hpow_32 : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)
    filter_upwards [hu_ge_32, hpow_32.eventually_ge_atTop 2] with n hu32 hpow2
    have hpow_le : (3 / 2 : ℝ) ^ n ≤ (3 / 2 : ℝ) ^ (2 ^ n) :=
      pow_le_pow_right₀ (by norm_num) (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    exact (hpow2.trans hpow_le).trans (pow_le_pow_left₀ (by norm_num) hu32 (2 ^ n))
  have ha_eq_floor : ∀ᶠ n in atTop,
      (a n : ℝ) = (⌊u n ^ (2 ^ n)⌋ : ℝ) := by
    filter_upwards [h_large_u] with n h2
    have h1_le : (1 : ℤ) ≤ ⌊u n ^ (2 ^ n)⌋ :=
      Int.le_floor.mpr (by exact_mod_cast (by linarith : (1 : ℝ) ≤ u n ^ (2 ^ n)))
    dsimp [a, u]
    rw [max_eq_right h1_le]
  have hbound : ∀ᶠ n in atTop,
      (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) * (1 + 4 * (2 / 3 : ℝ) ^ n) ≤ 2 ∧
        (b n : ℝ) ≤ (2 : ℝ) ^ ((4 / 3 : ℝ) ^ (n - 1)) := by
    filter_upwards [ha_eq_floor] with n hfl
    have ha_le : (a n : ℝ) ≤ u n ^ (2 ^ n) := by
      rw [hfl]
      exact Int.floor_le _
    have hpow_le : (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) ≤
        (u n ^ (2 ^ n)) ^ ((1 : ℝ) / (2 : ℝ) ^ n) :=
      Real.rpow_le_rpow (Int.cast_pos.mpr (ha n)).le ha_le (by positivity)
    have hle_u : (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) ≤ u n :=
      hpow_le.trans_eq (pow_two_pow_rpow_one_div (hu_pos n).le n)
    have hden_nonneg : 0 ≤ 1 + 4 * (2 / 3 : ℝ) ^ n := by positivity
    have hpart1 : (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) * (1 + 4 * (2 / 3 : ℝ) ^ n) ≤ 2 := by
      calc
        (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) * (1 + 4 * (2 / 3 : ℝ) ^ n)
            ≤ u n * (1 + 4 * (2 / 3 : ℝ) ^ n) := mul_le_mul_of_nonneg_right hle_u hden_nonneg
        _ = 2 := by
            dsimp [u]
            have hne : 1 + 4 * (2 / 3 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [hne]
    have hpart2 : (b n : ℝ) ≤ (2 : ℝ) ^ ((4 / 3 : ℝ) ^ (n - 1)) := by
      have hexp_nonneg : 0 ≤ (4 / 3 : ℝ) ^ (n - 1) := by positivity
      simpa [b] using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hexp_nonneg
    exact ⟨hpart1, hpart2⟩
  have hlim_a : Tendsto (fun n ↦ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 2) := by
    have h_half_lim : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) * u n)
        atTop (𝓝 (1 * 2)) := by
      have h_exp_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 1) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
        have hcont : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) ^ t) :=
          Real.continuous_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)
        simpa [Function.comp_def] using (hcont.tendsto 0).comp hdiv
      exact h_exp_lim.mul hu_lim
    rw [one_mul] at h_half_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_half_lim hu_lim ?_ ?_
    · filter_upwards [h_large_u, ha_eq_floor] with n h2 hfl
      have h_half_le : (1 / 2 : ℝ) * u n ^ (2 ^ n) ≤ (a n : ℝ) := by
        rw [hfl]
        have hlt := Int.sub_one_lt_floor (u n ^ (2 ^ n))
        linarith
      have hrpow_le := Real.rpow_le_rpow (by positivity) h_half_le
        (by positivity : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ n)
      have hmul_rpow : ((1 / 2 : ℝ) * u n ^ (2 ^ n)) ^ ((1 : ℝ) / (2 : ℝ) ^ n) =
          (1 / 2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) * u n := by
        rw [Real.mul_rpow (by norm_num) (pow_nonneg (hu_pos n).le _),
          pow_two_pow_rpow_one_div (hu_pos n).le n]
      exact hmul_rpow ▸ hrpow_le
    · filter_upwards [ha_eq_floor] with n hfl
      have ha_le : (a n : ℝ) ≤ u n ^ (2 ^ n) := by
        rw [hfl]
        exact Int.floor_le _
      have hrpow_le := Real.rpow_le_rpow (Int.cast_pos.mpr (ha n)).le ha_le
        (by positivity : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ n)
      exact hrpow_le.trans_eq (pow_two_pow_rpow_one_div (hu_pos n).le n)
  exact ⟨ha, hb, hlim_a, hbound, hancl_cor_2 one_lt_two ha hb hlim_a hbound⟩

end Papers.arxiv_2101_05257

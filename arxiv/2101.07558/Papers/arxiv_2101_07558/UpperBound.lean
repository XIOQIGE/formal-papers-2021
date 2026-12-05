module

public import Papers.arxiv_2101_07558.Defs

import PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2101_07558.UpperBoundJensen

/-!
# Sums of Consecutive Prime Squares: Explicit Upper Bound for $x \ge 5000$

This module proves the explicit upper bound
$$\mathrm{scp}(x) < 10.9558 \, \frac{x^{2/3}}{(\log x)^{4/3}}$$
for all real thresholds $x \ge 5000$, formalizing the upper-bound half of the main result of
Tongsomporn, Wananiyakul, and Steuding (`arXiv:2101.07558v1`) on $[5000, \infty)$.

Combining the Jensen–Rosser fixed-length bound `consecPrimeSqLenCount_lt_jensen_rosser` and
vanishing threshold `consecPrimeSqLenCount_eq_zero_of_four_mul_lt` from
`Papers.arxiv_2101_07558.UpperBoundJensen` with the Rosser–Schoenfeld prime-counting upper bound
`Nat.primeCounting_floor_le_125506_mul_div_log` at $m = 1$ (proved under standard Lean axioms), we
apply discrete clamped-bucket telescoping over $2 \le m \le K$ across $\log x \ge 32$ and five
compact intervals covering $\frac{17}{2} < \log x < 32$.

## Main declarations

- `consecPrimeSqCount_lt_upperBound_of_5000_le`: explicit upper bound
  $\mathrm{scp}(x) < 10.9558 \, x^{2/3} / (\log x)^{4/3}$ for all $x \ge 5000$.

## Source correspondence

- `main.tex` (`arXiv:2101.07558v1`), main upper bound on
  $\mathrm{scp}(x)$ restricted to $x \ge 5000$: `consecPrimeSqCount_lt_upperBound_of_5000_le`.

## Formalization Notes

- In `arXiv:2101.07558v1` (Section 2, proof of the upper bound), display `up1` reverses its final
  inequality $\frac{\sqrt{x/m}}{\frac{1}{2}\log(x/m)} \le \frac{2(x/m)^{1/2}}{\log x}$ for $m \ge 2$
  and $x > m$, and substituting $M = \lfloor 108^{1/3} x^{1/3} (\log x)^{-2/3} \rfloor$ (`Mx`) into
  $\frac{1}{12} M^3 (\log M)^2$ falls below $x$ at $x = 5000$ and for all sufficiently large $x$.
  Using `consecPrimeSqLenCount_lt_jensen_rosser` and
  `consecPrimeSqLenCount_eq_zero_of_four_mul_lt`, clamped-bucket telescoping recovers the stated
  constant $10.9558$ for all $x \ge 5000$.
-/

public section

namespace Papers.arxiv_2101_07558

open UpperBoundAux

/-! ### Discrete Clamped-Bucket Telescoping and Interval Certificates -/

private lemma sqrt_eq_of_sq {r s : ℝ} (hs : 0 ≤ s) (h : s ^ 2 = r) : Real.sqrt r = s := by
  rw [← h, Real.sqrt_sq hs]

private lemma log_two_gt : (693147 / 1000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
private lemma log_two_lt : Real.log 2 ≤ 693148 / 1000000 := by linarith [Real.log_two_lt_d9]

private noncomputable def logSqrtDiv (x t : ℝ) : ℝ := (Real.log x - Real.log t) / 2
private noncomputable def denomFn (x t : ℝ) : ℝ := logSqrtDiv x t - Real.log (logSqrtDiv x t)

private lemma logSqrtDiv_eq_log_sqrt {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    logSqrtDiv x t = Real.log (Real.sqrt (x / t)) := by
  rw [Real.log_sqrt (div_pos hx ht).le, Real.log_div hx.ne' ht.ne']; rfl

private lemma logSqrtDiv_top_eq {x : ℝ} (hx : 5000 ≤ x) :
    logSqrtDiv x (4 * lenScale x) =
      (Real.log x + Real.log (Real.log x) - 3 * Real.log 2) / 3 := by
  simp only [logSqrtDiv]
  rw [Real.log_mul (by norm_num) (lenScale_pos hx).ne',
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, log_lenScale hx]
  push_cast; ring

private lemma two_lt_logSqrtDiv {x t : ℝ} (hx : 5000 ≤ x) (ht_pos : 0 < t)
    (ht_le : t ≤ 4 * lenScale x) : 2 < logSqrtDiv x t := by
  have hL : (17 / 2 : ℝ) < Real.log x :=
    log_5000_gt.trans_le (Real.log_le_log (by norm_num) hx)
  have hlogL : 3 * Real.log 2 < Real.log (Real.log x) := by
    rw [show 3 * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) by rw [Real.log_pow]; push_cast; rfl]
    exact Real.log_lt_log (by norm_num) (by linarith)
  have htop : 2 < logSqrtDiv x (4 * lenScale x) := by rw [logSqrtDiv_top_eq hx]; linarith
  exact htop.trans_le (by simp only [logSqrtDiv]; linarith [Real.log_le_log ht_pos ht_le])

private lemma sub_log_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a - Real.log a ≤ b - Real.log b := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have h := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
  rw [Real.log_div hb_pos.ne' ha_pos.ne'] at h
  have hmul := mul_le_mul_of_nonneg_left h ha_pos.le
  rw [show a * (b / a - 1) = b - a by field_simp [ha_pos.ne']] at hmul
  nlinarith

private lemma denomFn_anti {x a b : ℝ} (hx : 5000 ≤ x) (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 4 * lenScale x) : denomFn x b ≤ denomFn x a :=
  sub_log_mono (le_trans (by norm_num) (two_lt_logSqrtDiv hx (ha.trans_le hab) hb).le)
    (by simp only [logSqrtDiv]; linarith [Real.log_le_log ha hab])

private lemma antitoneOn_jensenTerm {x : ℝ} (hx : 5000 ≤ x) :
    AntitoneOn (fun t ↦ Real.sqrt (x / t) / denomFn x t) (Set.Icc 1 (4 * lenScale x)) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · dsimp only
    have hx_pos : 0 < x := by linarith
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha.1
    have hb_pos : 0 < b := ha_pos.trans hlt
    set ua := logSqrtDiv x a; set ub := logSqrtDiv x b
    have hub_gt : 2 < ub := two_lt_logSqrtDiv hx hb_pos hb.2
    have hub_lt_ua : ub < ua := by
      simp only [ua, ub, logSqrtDiv]; linarith [Real.log_lt_log ha_pos hlt]
    let h : ℝ → ℝ := fun u ↦ (u - Real.log u) * Real.exp (-u)
    have hderiv : ∀ s > 0, HasDerivAt h ((1 - s⁻¹ - s + Real.log s) * Real.exp (-s)) s :=
      fun s hs ↦ by
        have hd1 : HasDerivAt (fun u ↦ u - Real.log u) (1 - s⁻¹) s :=
          (hasDerivAt_id s).sub (Real.hasDerivAt_log hs.ne')
        have hd2 : HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
          simpa using (hasDerivAt_neg s).exp
        exact (hd1.mul hd2).congr_deriv (by ring)
    have hcont : ContinuousOn h (Set.Icc ub ua) := fun s hs ↦
      (hderiv s (by linarith [hs.1])).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h _ hub_lt_ua hcont
      (fun s hs ↦ hderiv s (by linarith [hs.1.le]))
    have hc_pos : 0 < c := by linarith [hc.1]
    have hneg : (1 - c⁻¹ - c + Real.log c) * Real.exp (-c) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (by linarith [Real.log_le_sub_one_of_pos hc_pos, inv_pos.mpr hc_pos]) (Real.exp_pos _).le
    rw [eq_div_iff (sub_ne_zero.mpr hub_lt_ua.ne')] at hslope
    have h_le : h ua ≤ h ub := by nlinarith
    have hrew : ∀ t > 0, t ≤ 4 * lenScale x →
        Real.sqrt (x / t) / denomFn x t = 1 / h (logSqrtDiv x t) := fun t ht htle ↦ by
      have hu_gt := two_lt_logSqrtDiv hx ht htle
      have hden_pos : 0 < denomFn x t := by
        simp only [denomFn]
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < logSqrtDiv x t)]
      have hexp_eq : Real.exp (-logSqrtDiv x t) = Real.sqrt (t / x) := by
        rw [show -logSqrtDiv x t = Real.log (t / x) / 2 by
              simp only [logSqrtDiv, Real.log_div ht.ne' hx_pos.ne']; ring,
          ← Real.log_sqrt (div_pos ht hx_pos).le,
          Real.exp_log (Real.sqrt_pos.mpr (div_pos ht hx_pos))]
      have hprod : Real.sqrt (x / t) * Real.sqrt (t / x) = 1 := by
        rw [← Real.sqrt_mul (div_pos hx_pos ht).le,
          show (x / t) * (t / x) = 1 by field_simp [hx_pos.ne', ht.ne'], Real.sqrt_one]
      refine eq_one_div_of_mul_eq_one_left ?_
      simp only [h, hexp_eq]
      change (Real.sqrt (x / t) / denomFn x t) * (denomFn x t * Real.sqrt (t / x)) = 1
      calc (Real.sqrt (x / t) / denomFn x t) * (denomFn x t * Real.sqrt (t / x))
          = (Real.sqrt (x / t) * Real.sqrt (t / x)) * (denomFn x t / denomFn x t) := by ring
        _ = 1 := by rw [hprod, div_self hden_pos.ne', one_mul]
    have hua_pos : 0 < h ua := mul_pos
      (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < ua)]) (Real.exp_pos _)
    rw [hrew a ha_pos ha.2, hrew b hb_pos hb.2]
    exact div_le_div_of_nonneg_left zero_le_one hua_pos h_le

private lemma sum_Icc_two_sub_one_div_two {K : ℕ} (hK : 1 ≤ K) :
    ∑ m ∈ Finset.Icc 2 K, (((m : ℝ) - 1) / 2) = (K : ℝ) ^ 2 / 4 - (K : ℝ) / 4 := by
  induction K with
  | zero => omega
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · rw [show Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih hk]
      push_cast; ring

private lemma consecPrimeSqLenCount_one_le {x : ℝ} (hx : 5000 ≤ x) :
    (consecPrimeSqLenCount 1 x : ℝ) ≤
      (251012 / 100000 : ℝ) * (Real.sqrt (lenScale x)) ^ 3 := by
  rw [consecPrimeSqLenCount_one, sqrt_lenScale_pow_three hx]
  have hx_pos : 0 < x := by linarith
  have hsqrt_gt : 1 < Real.sqrt x := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hpi := Nat.primeCounting_floor_le_125506_mul_div_log hsqrt_gt
  rw [Real.log_sqrt hx_pos.le] at hpi
  have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
  linarith [show (125506 / 100000 : ℝ) * Real.sqrt x / (Real.log x / 2) =
    (251012 / 100000 : ℝ) * (Real.sqrt x / Real.log x) by field_simp [hL_pos.ne']; ring]

private lemma quartic_tangent_le (s s0 : ℝ) :
    -(s ^ 4) / 4 ≤ -(s * s0 ^ 3) + (3 / 4 : ℝ) * s0 ^ 4 := by
  have hnn : 0 ≤ (s - s0) ^ 2 * ((s + s0) ^ 2 + 2 * s0 ^ 2) := by positivity
  linarith [show (s - s0) ^ 2 * ((s + s0) ^ 2 + 2 * s0 ^ 2) =
    s ^ 4 - 4 * s * s0 ^ 3 + 3 * s0 ^ 4 by ring]

/-! #### Regime A: $\log x \ge 32$ -/

private lemma sum_Icc_two_one_div_sqrt_le {K : ℕ} (hK : 1 ≤ K) :
    ∑ m ∈ Finset.Icc 2 K, (1 / Real.sqrt (m : ℝ)) ≤ 2 * (Real.sqrt (K : ℝ) - 1) := by
  induction K with
  | zero => omega
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · rw [show Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
          2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        set a := Real.sqrt (k : ℝ); set b := Real.sqrt ((k + 1 : ℕ) : ℝ)
        have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
        have hdiff : (b - a) * (b + a) = 1 := by
          calc (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
            _ = ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by
                rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            _ = 1 := by push_cast; ring
        rw [div_le_iff₀ hb_pos]
        have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast (show k ≤ k + 1 by omega))
        nlinarith [Real.sqrt_nonneg (k : ℝ)]
      linarith [ih hk]

private lemma consecPrimeSqCount_lt_of_log_ge_32 {x : ℝ} (hx : 5000 ≤ x)
    (hL32 : 32 ≤ Real.log x) {K : ℕ} (hK2 : 2 ≤ K) (hK_le : (K : ℝ) ≤ 4 * lenScale x)
    (hsum_lt : (consecPrimeSqCount x : ℝ) < (consecPrimeSqLenCount 1 x : ℝ) +
      ∑ m ∈ Finset.Icc 2 K, (Real.sqrt (x / m) / denomFn x m) - ((K : ℝ) ^ 2 / 4 - (K : ℝ) / 4)) :
    (consecPrimeSqCount x : ℝ) <
      (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ)) := by
  set L := Real.log x; set M0 := lenScale x
  have hx_pos : 0 < x := by linarith
  have hM0_pos := lenScale_pos hx
  have hsM_gt : 2 < Real.sqrt M0 := by
    rw [← sqrt_eq_of_sq (s := 2) (r := 4) (by norm_num) (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (four_lt_lenScale hx)
  set u_top := logSqrtDiv x (4 * lenScale x)
  set D_top := denomFn x (4 * lenScale x)
  have hlogL_ge : 5 * Real.log 2 ≤ Real.log L := by
    rw [show 5 * Real.log 2 = Real.log ((2 : ℝ) ^ (5 : ℕ)) by rw [Real.log_pow]; push_cast; rfl]
    exact Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ^ (5 : ℕ) ≤ L)
  have hu_ge : (L + 2 * Real.log 2) / 3 ≤ u_top := by
    simp only [u_top]; rw [logSqrtDiv_top_eq hx]; linarith
  have hu_pos : 0 < u_top := lt_of_lt_of_le (by linarith [log_two_gt]) hu_ge
  have hD_ge : (816 / 1000 : ℝ) * (L / 3) ≤ D_top := by
    have htan := Real.log_le_sub_one_of_pos (div_pos hu_pos (by norm_num : (0 : ℝ) < 11))
    rw [Real.log_div hu_pos.ne' (by norm_num)] at htan
    change (816 / 1000 : ℝ) * (L / 3) ≤ u_top - Real.log u_top
    linarith [log_11_lt, log_two_gt]
  have hD_pos : 0 < D_top := lt_of_lt_of_le (by linarith) hD_ge
  have hD_lt : D_top < L / 2 := by
    have hlogL_lt : Real.log (Real.log x) ≤ L / 4 + 2 * Real.log 2 - 1 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < L / 4 by linarith)
      rw [Real.log_div (by linarith) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h
      push_cast at h; linarith
    have hlog_u_pos : 0 < Real.log u_top := Real.log_pos (by linarith [log_two_gt])
    have hu_eq : u_top = (L + Real.log (Real.log x) - 3 * Real.log 2) / 3 := logSqrtDiv_top_eq hx
    have hsub : D_top = u_top - Real.log u_top := rfl
    linarith [log_two_gt]
  set C_top := Real.sqrt x / D_top
  have hC_pos : 0 < C_top := div_pos (Real.sqrt_pos.mpr hx_pos) hD_pos
  have hC_gt : 2 * (Real.sqrt M0) ^ 3 < C_top := by
    rw [sqrt_lenScale_pow_three hx, show 2 * (Real.sqrt x / L) = Real.sqrt x / (L / 2) by ring]
    exact div_lt_div_of_pos_left (Real.sqrt_pos.mpr hx_pos) hD_pos hD_lt
  have hC_le : C_top ≤ (3000 / 816 : ℝ) * (Real.sqrt M0) ^ 3 := by
    rw [sqrt_lenScale_pow_three hx,
      show (3000 / 816 : ℝ) * (Real.sqrt x / L) = Real.sqrt x / ((816 / 1000 : ℝ) * (L / 3)) by
        ring]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg x) (by linarith) hD_ge
  have hterm_le : ∀ m ∈ Finset.Icc 2 K,
      Real.sqrt (x / m) / denomFn x m ≤ C_top * (1 / Real.sqrt m) := fun m hm ↦ by
    have hm_le : (m : ℝ) ≤ 4 * lenScale x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans hK_le
    have hm_pos : (0 : ℝ) < m := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_two (Finset.mem_Icc.mp hm).1)
    rw [Real.sqrt_div hx_pos.le, div_div, mul_one_div, show C_top / Real.sqrt m =
      Real.sqrt x / (Real.sqrt m * D_top) by simp only [C_top, div_div, mul_comm D_top]]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg x)
      (mul_pos (Real.sqrt_pos.mpr hm_pos) hD_pos)
      (mul_le_mul_of_nonneg_left (denomFn_anti hx hm_pos hm_le le_rfl) (Real.sqrt_nonneg m))
  have hsum_le : ∑ m ∈ Finset.Icc 2 K, (Real.sqrt (x / m) / denomFn x m) ≤
      2 * C_top * (Real.sqrt K - 1) := by
    calc ∑ m ∈ Finset.Icc 2 K, (Real.sqrt (x / m) / denomFn x m)
        ≤ ∑ m ∈ Finset.Icc 2 K, (C_top * (1 / Real.sqrt m)) := Finset.sum_le_sum hterm_le
      _ = C_top * ∑ m ∈ Finset.Icc 2 K, (1 / Real.sqrt m) := (Finset.mul_sum _ _ _).symm
      _ ≤ C_top * (2 * (Real.sqrt K - 1)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_two_one_div_sqrt_le (by omega)) hC_pos.le
      _ = 2 * C_top * (Real.sqrt K - 1) := by ring
  set s := Real.sqrt (K : ℝ)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le : s ≤ 2 * Real.sqrt M0 := by
    have hsq4 : Real.sqrt (4 * M0) = 2 * Real.sqrt M0 := by
      rw [Real.sqrt_mul (by norm_num), sqrt_eq_of_sq (s := 2) (by norm_num) (by norm_num)]
    exact hsq4 ▸ Real.sqrt_le_sqrt hK_le
  have hs4 : (K : ℝ) ^ 2 = s ^ 4 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sq_sqrt (Nat.cast_nonneg K)]
  have hsub_neg : (consecPrimeSqLenCount 1 x : ℝ) - 2 * C_top + (K : ℝ) / 4 < 0 := by
    have hm1 := consecPrimeSqLenCount_one_le hx
    have hM3 : 2 * M0 < (Real.sqrt M0) ^ 3 := by
      have hsq : M0 = (Real.sqrt M0) ^ 2 := (Real.sq_sqrt hM0_pos.le).symm
      nlinarith
    linarith
  set s0 := (181 / 100 : ℝ) * Real.sqrt M0
  have hq := quartic_tangent_le s s0
  have hmain : 2 * C_top * s - (K : ℝ) ^ 2 / 4 ≤ (1090 / 100 : ℝ) * M0 ^ 2 := by
    rw [hs4]
    have h1 := mul_le_mul_of_nonneg_right (by linarith : 2 * C_top ≤
      2 * ((3000 / 816 : ℝ) * (Real.sqrt M0) ^ 3)) hs_nn
    have h2 : (2 * (3000 / 816 : ℝ) - (181 / 100 : ℝ) ^ 3) * (Real.sqrt M0) ^ 3 * s ≤
        (2 * (3000 / 816 : ℝ) - (181 / 100 : ℝ) ^ 3) * (Real.sqrt M0) ^ 3 * (2 * Real.sqrt M0) :=
      mul_le_mul_of_nonneg_left hs_le (by positivity)
    have hM2 : (Real.sqrt M0) ^ 4 = M0 ^ 2 := by
      rw [show (Real.sqrt M0) ^ 4 = ((Real.sqrt M0) ^ 2) ^ 2 by ring, Real.sq_sqrt hM0_pos.le]
    have hexp1 : s * s0 ^ 3 = (181 / 100 : ℝ) ^ 3 * (Real.sqrt M0) ^ 3 * s := by
      simp only [s0]; ring
    have hexp2 : s0 ^ 4 = (181 / 100 : ℝ) ^ 4 * M0 ^ 2 := by simp only [s0]; rw [mul_pow, hM2]
    have hexp3 : (Real.sqrt M0) ^ 3 * (2 * Real.sqrt M0) = 2 * M0 ^ 2 := by rw [← hM2]; ring
    linarith
  rw [← lenScale_sq hx]; linarith

/-! #### Regime B: $\frac{17}{2} < \log x < 32$ via 5-Bucket Clamped Telescoping -/

private def clampIcc (a b x : ℝ) : ℝ := min (max x a) b

private lemma clampIcc_eq {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clampIcc a b x = max x a + b - max x b := by
  simp only [clampIcc, min_def, max_def]; split_ifs <;> linarith

private lemma sqrt_clampIcc {a b x : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (clampIcc a b x) = clampIcc (Real.sqrt a) (Real.sqrt b) (Real.sqrt x) := by
  simp only [clampIcc]
  have h1 : Real.sqrt (max x a) = max (Real.sqrt x) (Real.sqrt a) := by
    rcases le_total x a with h | h
    · rw [max_eq_right h, max_eq_right (Real.sqrt_le_sqrt h)]
    · rw [max_eq_left h, max_eq_left (Real.sqrt_le_sqrt h)]
  have h2 : ∀ y ≥ 0, Real.sqrt (min y b) = min (Real.sqrt y) (Real.sqrt b) := fun y _ ↦ by
    rcases le_total y b with h | h
    · rw [min_eq_left h, min_eq_left (Real.sqrt_le_sqrt h)]
    · rw [min_eq_right h, min_eq_right (Real.sqrt_le_sqrt h)]
  rw [h2 (max x a) (le_max_of_le_right ha), h1]

private lemma clampIcc_step_le {f : ℝ → ℝ} {B a b c : ℝ} (ha1 : 1 ≤ a) (hab : a ≤ b)
    (hbB : b ≤ B) (hc : 0 ≤ c) (hanti : AntitoneOn f (Set.Icc 1 B))
    (hf_le : ∀ t ∈ Set.Icc 1 b, f t ≤ c / Real.sqrt t) {m : ℕ} (hm2 : 2 ≤ m)
    (hmB : (m : ℝ) ≤ B) :
    (clampIcc a b (m : ℝ) - clampIcc a b ((m : ℝ) - 1)) * f (m : ℝ) ≤
      2 * c * (Real.sqrt (clampIcc a b (m : ℝ)) - Real.sqrt (clampIcc a b ((m : ℝ) - 1))) := by
  set u := clampIcc a b ((m : ℝ) - 1); set v := clampIcc a b (m : ℝ)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hu_le_v : u ≤ v := min_le_min_right b (max_le_max_right a (by linarith))
  rcases eq_or_lt_of_le hu_le_v with huv | hlt
  · rw [huv]; simp
  · have ha_lt_m : a < (m : ℝ) := by
      by_contra hle
      have hm_le_a : (m : ℝ) ≤ a := not_lt.mp hle
      have hv_eq : v = a := by simp only [v, clampIcc, max_eq_right hm_le_a, min_eq_left hab]
      have hu_eq : u = a := by
        simp only [u, clampIcc, max_eq_right (by linarith : (m : ℝ) - 1 ≤ a), min_eq_left hab]
      linarith
    have hv_eq : v = min (m : ℝ) b := by simp only [v, clampIcc, max_eq_left ha_lt_m.le]
    have hv_ge1 : 1 ≤ v := by rw [hv_eq]; exact le_min hm_ge1 (ha1.trans hab)
    have hv_le_b : v ≤ b := min_le_right _ _
    have hv_le_m : v ≤ (m : ℝ) := by rw [hv_eq]; exact min_le_left _ _
    have hu_nn : 0 ≤ u := le_trans zero_le_one (le_min (le_max_of_le_right ha1) (ha1.trans hab))
    have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv_ge1
    have hfm_le : f (m : ℝ) ≤ c / Real.sqrt v :=
      (hanti ⟨hv_ge1, hv_le_b.trans hbB⟩ ⟨hm_ge1, hmB⟩ hv_le_m).trans (hf_le v ⟨hv_ge1, hv_le_b⟩)
    have hdiff_sqrt : (v - u) / Real.sqrt v ≤ 2 * (Real.sqrt v - Real.sqrt u) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hv_pos)]
      have hsq : v - u = (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) := by
        calc v - u = (Real.sqrt v) ^ 2 - (Real.sqrt u) ^ 2 := by
              rw [Real.sq_sqrt hv_pos.le, Real.sq_sqrt hu_nn]
          _ = (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) := by ring
      nlinarith [Real.sqrt_nonneg u, Real.sqrt_le_sqrt hu_le_v]
    calc (v - u) * f (m : ℝ)
        ≤ (v - u) * (c / Real.sqrt v) := mul_le_mul_of_nonneg_left hfm_le (by linarith)
      _ = c * ((v - u) / Real.sqrt v) := by ring
      _ ≤ c * (2 * (Real.sqrt v - Real.sqrt u)) := mul_le_mul_of_nonneg_left hdiff_sqrt hc
      _ = 2 * c * (Real.sqrt v - Real.sqrt u) := by ring

private lemma sum_Icc_two_sub_pred (Φ : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ m ∈ Finset.Icc 2 K, (Φ m - Φ (m - 1)) = Φ K - Φ 1 := by
  induction K with
  | zero => omega
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · rw [show Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih hk]
      simp only [Nat.add_sub_cancel]; ring

private lemma sum_five_buckets_le {f : ℝ → ℝ} {t1 t2 t3 t4 t5 c1 c2 c3 c4 c5 : ℝ}
    (ht1 : 1 ≤ t1) (ht2 : t1 ≤ t2) (ht3 : t2 ≤ t3) (ht4 : t3 ≤ t4) (ht5 : t4 ≤ t5)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4) (hc5 : 0 ≤ c5)
    (hanti : AntitoneOn f (Set.Icc 1 t5))
    (hf1 : ∀ t ∈ Set.Icc 1 t1, f t ≤ c1 / Real.sqrt t)
    (hf2 : ∀ t ∈ Set.Icc 1 t2, f t ≤ c2 / Real.sqrt t)
    (hf3 : ∀ t ∈ Set.Icc 1 t3, f t ≤ c3 / Real.sqrt t)
    (hf4 : ∀ t ∈ Set.Icc 1 t4, f t ≤ c4 / Real.sqrt t)
    (hf5 : ∀ t ∈ Set.Icc 1 t5, f t ≤ c5 / Real.sqrt t)
    {K : ℕ} (hK1 : 1 ≤ K) (hKt5 : (K : ℝ) ≤ t5) :
    ∑ m ∈ Finset.Icc 2 K, f (m : ℝ) ≤
      2 * c1 * (Real.sqrt (clampIcc 1 t1 K) - 1) +
      2 * c2 * (Real.sqrt (clampIcc t1 t2 K) - Real.sqrt t1) +
      2 * c3 * (Real.sqrt (clampIcc t2 t3 K) - Real.sqrt t2) +
      2 * c4 * (Real.sqrt (clampIcc t3 t4 K) - Real.sqrt t3) +
      2 * c5 * (Real.sqrt (clampIcc t4 t5 K) - Real.sqrt t4) := by
  let Φ : ℕ → ℝ := fun n ↦
    2 * c1 * Real.sqrt (clampIcc 1 t1 n) + 2 * c2 * Real.sqrt (clampIcc t1 t2 n) +
    2 * c3 * Real.sqrt (clampIcc t2 t3 n) + 2 * c4 * Real.sqrt (clampIcc t3 t4 n) +
    2 * c5 * Real.sqrt (clampIcc t4 t5 n)
  have hstep : ∀ m ∈ Finset.Icc 2 K, f (m : ℝ) ≤ Φ m - Φ (m - 1) := fun m hm ↦ by
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm1 : 1 ≤ m := by omega
    have hmt5 : (m : ℝ) ≤ t5 := (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans hKt5
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa only [Nat.cast_one] using Nat.cast_sub hm1
    have hpart : (clampIcc 1 t1 (m : ℝ) - clampIcc 1 t1 ((m : ℝ) - 1)) +
        (clampIcc t1 t2 (m : ℝ) - clampIcc t1 t2 ((m : ℝ) - 1)) +
        (clampIcc t2 t3 (m : ℝ) - clampIcc t2 t3 ((m : ℝ) - 1)) +
        (clampIcc t3 t4 (m : ℝ) - clampIcc t3 t4 ((m : ℝ) - 1)) +
        (clampIcc t4 t5 (m : ℝ) - clampIcc t4 t5 ((m : ℝ) - 1)) = 1 := by
      rw [clampIcc_eq ht1, clampIcc_eq ht1, clampIcc_eq ht2, clampIcc_eq ht2,
        clampIcc_eq ht3, clampIcc_eq ht3, clampIcc_eq ht4, clampIcc_eq ht4,
        clampIcc_eq ht5, clampIcc_eq ht5,
        max_eq_left (by exact_mod_cast hm1),
        max_eq_left (by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm2] : 1 ≤ (m : ℝ) - 1),
        max_eq_right hmt5, max_eq_right (by linarith : (m : ℝ) - 1 ≤ t5)]
      ring
    have s1 := clampIcc_step_le le_rfl ht1 (ht2.trans (ht3.trans (ht4.trans ht5))) hc1 hanti hf1
      hm2 hmt5
    have s2 := clampIcc_step_le ht1 ht2 (ht3.trans (ht4.trans ht5)) hc2 hanti hf2 hm2 hmt5
    have s3 := clampIcc_step_le (ht1.trans ht2) ht3 (ht4.trans ht5) hc3 hanti hf3 hm2 hmt5
    have s4 := clampIcc_step_le (ht1.trans (ht2.trans ht3)) ht4 ht5 hc4 hanti hf4 hm2 hmt5
    have s5 := clampIcc_step_le (ht1.trans (ht2.trans (ht3.trans ht4))) ht5 le_rfl hc5 hanti hf5
      hm2 hmt5
    have hsum_s : ((clampIcc 1 t1 (m : ℝ) - clampIcc 1 t1 ((m : ℝ) - 1)) +
        (clampIcc t1 t2 (m : ℝ) - clampIcc t1 t2 ((m : ℝ) - 1)) +
        (clampIcc t2 t3 (m : ℝ) - clampIcc t2 t3 ((m : ℝ) - 1)) +
        (clampIcc t3 t4 (m : ℝ) - clampIcc t3 t4 ((m : ℝ) - 1)) +
        (clampIcc t4 t5 (m : ℝ) - clampIcc t4 t5 ((m : ℝ) - 1))) * f (m : ℝ) ≤
        Φ m - Φ (m - 1) := by simp only [Φ, hm1_cast]; linarith
    rwa [hpart, one_mul] at hsum_s
  have hΦ1 : Φ 1 = 2 * c1 * 1 + 2 * c2 * Real.sqrt t1 + 2 * c3 * Real.sqrt t2 +
      2 * c4 * Real.sqrt t3 + 2 * c5 * Real.sqrt t4 := by
    simp only [Φ, Nat.cast_one, clampIcc]
    rw [max_self, min_eq_left ht1, Real.sqrt_one, max_eq_right ht1, min_eq_left ht2,
      max_eq_right (ht1.trans ht2), min_eq_left ht3,
      max_eq_right (ht1.trans (ht2.trans ht3)), min_eq_left ht4,
      max_eq_right (ht1.trans (ht2.trans (ht3.trans ht4))), min_eq_left ht5]
  calc ∑ m ∈ Finset.Icc 2 K, f (m : ℝ)
      ≤ ∑ m ∈ Finset.Icc 2 K, (Φ m - Φ (m - 1)) := Finset.sum_le_sum hstep
    _ = Φ K - Φ 1 := sum_Icc_two_sub_pred Φ hK1
    _ = _ := by rw [hΦ1]; simp only [Φ]; ring

private lemma clamped_sqrt_sub_quartic_le {SM R1 R2 R3 R4 R5 s : ℝ} (hSM : 2 < SM)
    (hR1_27 : (27 / 8 : ℝ) ≤ 2 * R1) (hR12 : R1 ≤ R2) (hR23 : R2 ≤ R3) (hR34 : R3 ≤ R4)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * SM) :
    2 * (R1 * SM ^ 3) * (clampIcc 1 ((1 / 2 : ℝ) * SM) s - 1) +
    2 * (R2 * SM ^ 3) * (clampIcc ((1 / 2 : ℝ) * SM) ((3 / 4 : ℝ) * SM) s - (1 / 2 : ℝ) * SM) +
    2 * (R3 * SM ^ 3) * (clampIcc ((3 / 4 : ℝ) * SM) SM s - (3 / 4 : ℝ) * SM) +
    2 * (R4 * SM ^ 3) * (clampIcc SM ((3 / 2 : ℝ) * SM) s - SM) +
    2 * (R5 * SM ^ 3) * (clampIcc ((3 / 2 : ℝ) * SM) (2 * SM) s - (3 / 2 : ℝ) * SM) - s ^ 4 / 4 ≤
      R1 * SM ^ 3 * (SM - 2) + ((1 / 2 : ℝ) * R2 + (1 / 2 : ℝ) * R3 + R4) * SM ^ 3 * SM +
      2 * (R5 * SM ^ 3) * (max s ((3 / 2 : ℝ) * SM) - (3 / 2 : ℝ) * SM) -
      (max s ((3 / 2 : ℝ) * SM)) ^ 4 / 4 := by
  set M32 := SM ^ 3
  have hM32_pos : 0 < M32 := pow_pos (by linarith) 3
  by_cases hge : (3 / 2 : ℝ) * SM ≤ s
  · rw [max_eq_left hge,
      show clampIcc 1 ((1 / 2 : ℝ) * SM) s = (1 / 2 : ℝ) * SM by
        rw [clampIcc, max_eq_left hs1, min_eq_right (by linarith)],
      show clampIcc ((1 / 2 : ℝ) * SM) ((3 / 4 : ℝ) * SM) s = (3 / 4 : ℝ) * SM by
        rw [clampIcc, max_eq_left (by linarith), min_eq_right (by linarith)],
      show clampIcc ((3 / 4 : ℝ) * SM) SM s = SM by
        rw [clampIcc, max_eq_left (by linarith), min_eq_right (by linarith)],
      show clampIcc SM ((3 / 2 : ℝ) * SM) s = (3 / 2 : ℝ) * SM by
        rw [clampIcc, max_eq_left (by linarith), min_eq_right hge],
      show clampIcc ((3 / 2 : ℝ) * SM) (2 * SM) s = s by
        rw [clampIcc, max_eq_left hge, min_eq_left hs2]]
    exact le_of_eq (by ring)
  · push Not at hge
    rw [max_eq_right hge.le,
      show clampIcc ((3 / 2 : ℝ) * SM) (2 * SM) s = (3 / 2 : ℝ) * SM by
        rw [clampIcc, max_eq_right hge.le, min_eq_left (by linarith)]]
    set d1 := (1 / 2 : ℝ) * SM - clampIcc 1 ((1 / 2 : ℝ) * SM) s
    set d2 := (3 / 4 : ℝ) * SM - clampIcc ((1 / 2 : ℝ) * SM) ((3 / 4 : ℝ) * SM) s
    set d3 := SM - clampIcc ((3 / 4 : ℝ) * SM) SM s
    set d4 := (3 / 2 : ℝ) * SM - clampIcc SM ((3 / 2 : ℝ) * SM) s
    have hd2 : 0 ≤ d2 := sub_nonneg.mpr (min_le_right _ _)
    have hd3 : 0 ≤ d3 := sub_nonneg.mpr (min_le_right _ _)
    have hd4 : 0 ≤ d4 := sub_nonneg.mpr (min_le_right _ _)
    have htel_d : d1 + d2 + d3 + d4 = (3 / 2 : ℝ) * SM - s := by
      simp only [d1, d2, d3, d4]
      rw [clampIcc_eq (by linarith), clampIcc_eq (by linarith),
        clampIcc_eq (by linarith), clampIcc_eq (by linarith),
        max_eq_left hs1, max_eq_right hge.le]
      ring
    have hdiff_q : ((3 / 2 : ℝ) * SM) ^ 4 / 4 - s ^ 4 / 4 ≤
        ((3 / 2 : ℝ) * SM - s) * ((27 / 8 : ℝ) * M32) := by
      set b := (3 / 2 : ℝ) * SM
      have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
      have hb_pos : 0 < b := by positivity
      have hs2_lt : s ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hs_pos.le hge.le 2
      have hs3_lt : s ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hs_pos.le hge.le 3
      have hsum_b : b ^ 3 + b ^ 2 * s + b * s ^ 2 + s ^ 3 ≤ 4 * b ^ 3 := by
        have m1 : b ^ 2 * s ≤ b ^ 3 := by
          calc b ^ 2 * s ≤ b ^ 2 * b := mul_le_mul_of_nonneg_left hge.le (sq_nonneg b)
            _ = b ^ 3 := by ring
        have m2 : b * s ^ 2 ≤ b ^ 3 := by
          calc b * s ^ 2 ≤ b * b ^ 2 := mul_le_mul_of_nonneg_left hs2_lt hb_pos.le
            _ = b ^ 3 := by ring
        linarith
      have hmul_b := mul_le_mul_of_nonneg_left hsum_b (sub_nonneg.mpr hge.le)
      rw [show b ^ 4 / 4 - s ^ 4 / 4 =
            (b - s) * (b ^ 3 + b ^ 2 * s + b * s ^ 2 + s ^ 3) / 4 by ring,
        ← show b ^ 3 = (27 / 8 : ℝ) * M32 by simp only [b, M32]; ring]
      linarith
    have hR_gain : 2 * (R1 * M32) * ((3 / 2 : ℝ) * SM - s) ≤
        2 * (R1 * M32) * d1 + 2 * (R2 * M32) * d2 +
        2 * (R3 * M32) * d3 + 2 * (R4 * M32) * d4 := by
      rw [← htel_d, mul_add, mul_add, mul_add]
      have g2 := mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_right hR12 hM32_pos.le] :
          2 * (R1 * M32) ≤ 2 * (R2 * M32)) hd2
      have g3 := mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_right (hR12.trans hR23) hM32_pos.le] :
          2 * (R1 * M32) ≤ 2 * (R3 * M32)) hd3
      have g4 := mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_right (hR12.trans (hR23.trans hR34)) hM32_pos.le] :
          2 * (R1 * M32) ≤ 2 * (R4 * M32)) hd4
      linarith
    have hdom : ((3 / 2 : ℝ) * SM - s) * ((27 / 8 : ℝ) * M32) ≤
        2 * (R1 * M32) * ((3 / 2 : ℝ) * SM - s) := by
      rw [show 2 * (R1 * M32) * ((3 / 2 : ℝ) * SM - s) =
        ((3 / 2 : ℝ) * SM - s) * ((2 * R1) * M32) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR1_27 hM32_pos.le)
        (sub_nonneg.mpr hge.le)
    have halg : 2 * (R1 * M32) * (clampIcc 1 ((1 / 2 : ℝ) * SM) s - 1) +
        2 * (R2 * M32) * (clampIcc ((1 / 2 : ℝ) * SM) ((3 / 4 : ℝ) * SM) s -
          (1 / 2 : ℝ) * SM) +
        2 * (R3 * M32) * (clampIcc ((3 / 4 : ℝ) * SM) SM s - (3 / 4 : ℝ) * SM) +
        2 * (R4 * M32) * (clampIcc SM ((3 / 2 : ℝ) * SM) s - SM) +
        2 * (R5 * M32) * ((3 / 2 : ℝ) * SM - (3 / 2 : ℝ) * SM) =
        R1 * M32 * (SM - 2) + ((1 / 2 : ℝ) * R2 + (1 / 2 : ℝ) * R3 + R4) * M32 * SM -
        (2 * (R1 * M32) * d1 + 2 * (R2 * M32) * d2 +
          2 * (R3 * M32) * d3 + 2 * (R4 * M32) * d4) := by simp only [d1, d2, d3, d4]; ring
    rw [halg]; linarith

private lemma five_buckets_sub_quartic_le {M0 : ℝ} (hM0 : 4 < M0)
    {R1 R2 R3 R4 R5 c_rat : ℝ} (hR1_27 : (27 / 8 : ℝ) ≤ 2 * R1)
    (hR12 : R1 ≤ R2) (hR23 : R2 ≤ R3) (hR34 : R3 ≤ R4) (hcR5 : c_rat ^ 3 ≤ 2 * R5)
    {K : ℕ} (hK1 : 1 ≤ K) (hK_le : (K : ℝ) ≤ 4 * M0) :
    2 * (R1 * (Real.sqrt M0) ^ 3) * (Real.sqrt (clampIcc 1 ((1 / 4 : ℝ) * M0) K) - 1) +
    2 * (R2 * (Real.sqrt M0) ^ 3) *
      (Real.sqrt (clampIcc ((1 / 4 : ℝ) * M0) ((9 / 16 : ℝ) * M0) K) -
        Real.sqrt ((1 / 4 : ℝ) * M0)) +
    2 * (R3 * (Real.sqrt M0) ^ 3) *
      (Real.sqrt (clampIcc ((9 / 16 : ℝ) * M0) M0 K) - Real.sqrt ((9 / 16 : ℝ) * M0)) +
    2 * (R4 * (Real.sqrt M0) ^ 3) *
      (Real.sqrt (clampIcc M0 ((9 / 4 : ℝ) * M0) K) - Real.sqrt M0) +
    2 * (R5 * (Real.sqrt M0) ^ 3) *
      (Real.sqrt (clampIcc ((9 / 4 : ℝ) * M0) (4 * M0) K) -
        Real.sqrt ((9 / 4 : ℝ) * M0)) - (K : ℝ) ^ 2 / 4 ≤
      R1 * (Real.sqrt M0) ^ 3 * (Real.sqrt M0 - 2) +
      ((1 / 2 : ℝ) * R2 + (1 / 2 : ℝ) * R3 + R4 + R5 -
        2 * c_rat ^ 3 + (3 / 4 : ℝ) * c_rat ^ 4) * M0 ^ 2 := by
  set SM := Real.sqrt M0; set M32 := SM ^ 3
  have hM0_pos : 0 < M0 := by linarith
  have hSM_gt2 : 2 < SM := by
    rw [← sqrt_eq_of_sq (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ^ 2 = 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) hM0
  have hM32_pos : 0 < M32 := pow_pos (by linarith) 3
  have hsq1 : Real.sqrt ((1 / 4 : ℝ) * M0) = (1 / 2 : ℝ) * SM := by
    rw [Real.sqrt_mul (by norm_num), sqrt_eq_of_sq (s := 1 / 2) (by norm_num) (by norm_num)]
  have hsq2 : Real.sqrt ((9 / 16 : ℝ) * M0) = (3 / 4 : ℝ) * SM := by
    rw [Real.sqrt_mul (by norm_num), sqrt_eq_of_sq (s := 3 / 4) (by norm_num) (by norm_num)]
  have hsq4 : Real.sqrt ((9 / 4 : ℝ) * M0) = (3 / 2 : ℝ) * SM := by
    rw [Real.sqrt_mul (by norm_num), sqrt_eq_of_sq (s := 3 / 2) (by norm_num) (by norm_num)]
  have hsq5 : Real.sqrt (4 * M0) = 2 * SM := by
    rw [Real.sqrt_mul (by norm_num), sqrt_eq_of_sq (s := 2) (by norm_num) (by norm_num)]
  set s := Real.sqrt (K : ℝ)
  have hs_ge1 : 1 ≤ s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK1)
  have hs_le2 : s ≤ 2 * SM := hsq5 ▸ Real.sqrt_le_sqrt hK_le
  rw [sqrt_clampIcc zero_le_one, sqrt_clampIcc (by positivity), sqrt_clampIcc (by positivity),
    sqrt_clampIcc hM0_pos.le, sqrt_clampIcc (by positivity), Real.sqrt_one, hsq1, hsq2, hsq4, hsq5,
    show (K : ℝ) ^ 2 = s ^ 4 by
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sq_sqrt (Nat.cast_nonneg K)]]
  have hstep := clamped_sqrt_sub_quartic_le (R5 := R5) hSM_gt2 hR1_27 hR12 hR23 hR34 hs_ge1 hs_le2
  set shat := max s ((3 / 2 : ℝ) * SM)
  have hshat_le : shat ≤ 2 * SM := max_le hs_le2 (by linarith)
  have hq := quartic_tangent_le shat (c_rat * SM)
  have hM2 : SM ^ 4 = M0 ^ 2 := by
    rw [show SM ^ 4 = (SM ^ 2) ^ 2 by ring, Real.sq_sqrt hM0_pos.le]
  have hM32_SM : M32 * SM = M0 ^ 2 := by rw [← hM2]; simp only [M32]; ring
  have hopt : 2 * (R5 * M32) * (shat - (3 / 2 : ℝ) * SM) - shat ^ 4 / 4 ≤
      (R5 - 2 * c_rat ^ 3 + (3 / 4 : ℝ) * c_rat ^ 4) * M0 ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hshat_le
      (mul_nonneg (by linarith : 0 ≤ 2 * R5 - c_rat ^ 3) hM32_pos.le)
    have hexp0 : 2 * (R5 * M32) * (shat - (3 / 2 : ℝ) * SM) =
        2 * R5 * M32 * shat - 3 * R5 * (M32 * SM) := by ring
    have hexp1 : shat * (c_rat * SM) ^ 3 = c_rat ^ 3 * M32 * shat := by simp only [M32]; ring
    have hexp2 : (c_rat * SM) ^ 4 = c_rat ^ 4 * M0 ^ 2 := by rw [mul_pow, hM2]
    have hexp3 : (2 * R5 - c_rat ^ 3) * M32 * (2 * SM) =
        2 * (2 * R5 - c_rat ^ 3) * (M32 * SM) := by ring
    rw [hexp0, hM32_SM]
    rw [hexp3, hM32_SM] at h1
    linarith
  linarith [show ((1 / 2 : ℝ) * R2 + (1 / 2 : ℝ) * R3 + R4) * M32 * SM =
    ((1 / 2 : ℝ) * R2 + (1 / 2 : ℝ) * R3 + R4) * M0 ^ 2 by rw [mul_assoc, hM32_SM]]

private lemma div_denomFn_le_of_smooth {x L_lo R s : ℝ} {pL qL po qo p q : ℤ}
    (hx : 5000 ≤ x) (hL_lo : L_lo ≤ Real.log x) (hs : 0 < s) (hs2 : s ≤ 2)
    (hs_log : -Real.log s = po * Real.log 2 + qo * Real.log 3)
    (hpqL : (2 : ℝ) ^ pL * (3 : ℝ) ^ qL ≤ L_lo)
    (ha1 : 1 ≤ (2 : ℝ) ^ p * (3 : ℝ) ^ q) (hR_pos : 0 < R)
    (hlin : Real.log x ≤ R * ((1 - 1 / ((2 : ℝ) ^ p * (3 : ℝ) ^ q)) *
      (Real.log x / 3 + (pL * Real.log 2 + qL * Real.log 3) / 3 +
        po * Real.log 2 + qo * Real.log 3) +
      (1 - p * Real.log 2 - q * Real.log 3))) :
    Real.log x / denomFn x (s ^ 2 * lenScale x) ≤ R := by
  set L := Real.log x; set M0 := lenScale x
  have hM0_pos := lenScale_pos hx
  have hL_pos : 0 < L := lt_trans (by norm_num)
    (log_5000_gt.trans_le (Real.log_le_log (by norm_num) hx))
  set t := s ^ 2 * M0
  have ht_pos : 0 < t := mul_pos (sq_pos_of_pos hs) hM0_pos
  have ht_le : t ≤ 4 * M0 := mul_le_mul_of_nonneg_right (by nlinarith) hM0_pos.le
  set u := logSqrtDiv x t
  have hu_pos : 0 < u := lt_trans (by norm_num) (two_lt_logSqrtDiv hx ht_pos ht_le)
  have hu_eq : u = (L + Real.log L) / 3 + (po * Real.log 2 + qo * Real.log 3) := by
    simp only [u, t, logSqrtDiv]
    rw [Real.log_mul (sq_pos_of_pos hs).ne' hM0_pos.ne', Real.log_pow, log_lenScale hx]
    push_cast; linarith [hs_log]
  have hlogL_ge : pL * Real.log 2 + qL * Real.log 3 ≤ Real.log L := by
    rw [← log_two_zpow_mul_three_zpow]
    exact Real.log_le_log (by positivity) (hpqL.trans hL_lo)
  set a := (2 : ℝ) ^ p * (3 : ℝ) ^ q
  have ha_pos : 0 < a := by positivity
  have h1a_nn : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one ha_pos]; exact ha1
  have htan := Real.log_le_sub_one_of_pos (div_pos hu_pos ha_pos)
  rw [Real.log_div hu_pos.ne' ha_pos.ne', show a = (2 : ℝ) ^ p * (3 : ℝ) ^ q from rfl,
    log_two_zpow_mul_three_zpow] at htan
  have hD_ge : (1 - 1 / a) * (L / 3 + (pL * Real.log 2 + qL * Real.log 3) / 3 +
      po * Real.log 2 + qo * Real.log 3) + (1 - p * Real.log 2 - q * Real.log 3) ≤
      denomFn x t := by
    have hu_ge : L / 3 + (pL * Real.log 2 + qL * Real.log 3) / 3 +
        po * Real.log 2 + qo * Real.log 3 ≤ u := by rw [hu_eq]; linarith
    have hmul := mul_le_mul_of_nonneg_left hu_ge h1a_nn
    have heq : (1 - 1 / a) * u = u - u / a := by ring
    change _ ≤ u - Real.log u; linarith
  have hRD := hlin.trans (mul_le_mul_of_nonneg_left hD_ge hR_pos.le)
  have hD_pos : 0 < denomFn x t := pos_of_mul_pos_right (hL_pos.trans_le hRD) hR_pos.le
  rw [div_le_iff₀ hD_pos]
  linarith [mul_comm R (denomFn x t)]

private lemma sqrt_lenScale_ge_of_log_ge {x L_lo s_lo : ℝ} (hx : 5000 ≤ x)
    (h8 : 8 ≤ L_lo) (hL_lo : L_lo ≤ Real.log x)
    (hpow : s_lo ^ 6 * L_lo ^ 2 ≤ Real.exp L_lo) :
    s_lo ≤ Real.sqrt (lenScale x) := by
  have hM0_pos := lenScale_pos hx
  have hexp_ge8 : 8 ≤ Real.exp L_lo :=
    (by linarith [exp_nat_gt_pow 8] : (8 : ℝ) ≤ Real.exp 8).trans (Real.exp_le_exp.mpr h8)
  have hmono := div_log_sq_mono hexp_ge8 ((Real.le_log_iff_exp_le (by linarith)).mp hL_lo)
  rw [Real.log_exp] at hmono
  have hs6 : s_lo ^ 6 ≤ (Real.sqrt (lenScale x)) ^ 6 := by
    rw [show (Real.sqrt (lenScale x)) ^ 6 = ((Real.sqrt (lenScale x)) ^ 2) ^ 3 by ring,
      Real.sq_sqrt hM0_pos.le, lenScale_pow_three hx]
    exact ((le_div_iff₀ (sq_pos_of_pos (by linarith))).mpr hpow).trans hmono
  by_contra hlt
  linarith [pow_lt_pow_left₀ (not_le.mp hlt) (Real.sqrt_nonneg _) (by decide : 6 ≠ 0)]

private lemma sqrt_lenScale_le_of_log_Icc {x L_lo L_hi s_hi : ℝ} (hx : 5000 ≤ x)
    (hL_pos : 0 < L_lo) (hL_lo : L_lo ≤ Real.log x) (hL_hi : Real.log x ≤ L_hi)
    (hs_nn : 0 ≤ s_hi) (hpow : Real.exp L_hi ≤ s_hi ^ 6 * L_lo ^ 2) :
    Real.sqrt (lenScale x) ≤ s_hi := by
  have hM0_pos := lenScale_pos hx
  have h6 : (Real.sqrt (lenScale x)) ^ 6 ≤ s_hi ^ 6 := by
    rw [show (Real.sqrt (lenScale x)) ^ 6 = ((Real.sqrt (lenScale x)) ^ 2) ^ 3 by ring,
      Real.sq_sqrt hM0_pos.le, lenScale_pow_three hx,
      div_le_iff₀ (sq_pos_of_pos (hL_pos.trans_le hL_lo))]
    exact ((Real.log_le_iff_le_exp (by linarith)).mp hL_hi).trans
      (hpow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_pos.le hL_lo 2) (by positivity)))
  by_contra hgt
  linarith [pow_lt_pow_left₀ (not_le.mp hgt) hs_nn (by decide : 6 ≠ 0)]

private lemma consecPrimeSqCount_lt_on_log_Icc {x L_lo c_rat s_lo s_hi R1 R2 R3 R4 R5 : ℝ}
    {pL qL p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 : ℤ}
    (hx : 5000 ≤ x) (hL_lo : L_lo ≤ Real.log x)
    (hs_lo_le : s_lo ≤ Real.sqrt (lenScale x)) (hs_hi_ge : Real.sqrt (lenScale x) ≤ s_hi)
    (hnum : 2 < s_lo ∧ (2 : ℝ) ^ pL * (3 : ℝ) ^ qL ≤ L_lo ∧
      1 ≤ (2 : ℝ) ^ p1 * (3 : ℝ) ^ q1 ∧ 1 ≤ (2 : ℝ) ^ p2 * (3 : ℝ) ^ q2 ∧
      1 ≤ (2 : ℝ) ^ p3 * (3 : ℝ) ^ q3 ∧ 1 ≤ (2 : ℝ) ^ p4 * (3 : ℝ) ^ q4 ∧
      1 ≤ (2 : ℝ) ^ p5 * (3 : ℝ) ^ q5 ∧ (27 / 8 : ℝ) ≤ 2 * R1 ∧
      R1 ≤ R2 ∧ R2 ≤ R3 ∧ R3 ≤ R4 ∧ R4 ≤ R5 ∧ c_rat ^ 3 ≤ 2 * R5 ∧
      R1 + (251012 / 100000 - 2 * R1) / s_hi + 1 / s_lo ^ 2 +
        (1 / 2 : ℝ) * R2 + (1 / 2 : ℝ) * R3 + R4 + R5 -
        2 * c_rat ^ 3 + (3 / 4 : ℝ) * c_rat ^ 4 ≤ 109558 / 10000)
    (hlin :
      Real.log x ≤ R1 * ((1 - 1 / ((2 : ℝ) ^ p1 * (3 : ℝ) ^ q1)) *
        (Real.log x / 3 + (pL * Real.log 2 + qL * Real.log 3) / 3 +
          (1 : ℤ) * Real.log 2 + (0 : ℤ) * Real.log 3) +
        (1 - p1 * Real.log 2 - q1 * Real.log 3)) ∧
      Real.log x ≤ R2 * ((1 - 1 / ((2 : ℝ) ^ p2 * (3 : ℝ) ^ q2)) *
        (Real.log x / 3 + (pL * Real.log 2 + qL * Real.log 3) / 3 +
          (2 : ℤ) * Real.log 2 + (-1 : ℤ) * Real.log 3) +
        (1 - p2 * Real.log 2 - q2 * Real.log 3)) ∧
      Real.log x ≤ R3 * ((1 - 1 / ((2 : ℝ) ^ p3 * (3 : ℝ) ^ q3)) *
        (Real.log x / 3 + (pL * Real.log 2 + qL * Real.log 3) / 3 +
          (0 : ℤ) * Real.log 2 + (0 : ℤ) * Real.log 3) +
        (1 - p3 * Real.log 2 - q3 * Real.log 3)) ∧
      Real.log x ≤ R4 * ((1 - 1 / ((2 : ℝ) ^ p4 * (3 : ℝ) ^ q4)) *
        (Real.log x / 3 + (pL * Real.log 2 + qL * Real.log 3) / 3 +
          (1 : ℤ) * Real.log 2 + (-1 : ℤ) * Real.log 3) +
        (1 - p4 * Real.log 2 - q4 * Real.log 3)) ∧
      Real.log x ≤ R5 * ((1 - 1 / ((2 : ℝ) ^ p5 * (3 : ℝ) ^ q5)) *
        (Real.log x / 3 + (pL * Real.log 2 + qL * Real.log 3) / 3 +
          (-1 : ℤ) * Real.log 2 + (0 : ℤ) * Real.log 3) +
        (1 - p5 * Real.log 2 - q5 * Real.log 3)))
    {K : ℕ} (hK2 : 2 ≤ K) (hK_le : (K : ℝ) ≤ 4 * lenScale x)
    (hsum_lt : (consecPrimeSqCount x : ℝ) < (consecPrimeSqLenCount 1 x : ℝ) +
      ∑ m ∈ Finset.Icc 2 K, (Real.sqrt (x / m) / denomFn x m) - ((K : ℝ) ^ 2 / 4 - (K : ℝ) / 4)) :
    (consecPrimeSqCount x : ℝ) <
      (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ)) := by
  rcases hnum with ⟨hs_lo_gt, hpqL, ha1, ha2, ha3, ha4, ha5, hR1_27, hR12, hR23, hR34, hR45,
    hcR5, htot⟩
  rcases hlin with ⟨hlin1, hlin2, hlin3, hlin4, hlin5⟩
  set M0 := lenScale x; set SM := Real.sqrt M0
  have hx_pos : 0 < x := by linarith
  have hM0_pos := lenScale_pos hx
  have hSM_pos : 0 < SM := lt_trans (by norm_num) (hs_lo_gt.trans_le hs_lo_le)
  have hs_lo_pos : 0 < s_lo := lt_trans (by norm_num) hs_lo_gt
  have hR1_pos : 0 < R1 := by linarith
  have hd1 := div_denomFn_le_of_smooth hx hL_lo (s := 1 / 2) (by norm_num) (by norm_num)
    (by rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one]; push_cast; ring)
    hpqL ha1 hR1_pos hlin1
  have hd2 := div_denomFn_le_of_smooth hx hL_lo (s := 3 / 4) (by norm_num) (by norm_num)
    (by rw [Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring)
    hpqL ha2 (by linarith) hlin2
  have hd3 := div_denomFn_le_of_smooth hx hL_lo (s := 1) (by norm_num) (by norm_num)
    (by simp) hpqL ha3 (by linarith) hlin3
  have hd4 := div_denomFn_le_of_smooth hx hL_lo (s := 3 / 2) (by norm_num) (by norm_num)
    (by rw [Real.log_div (by norm_num) (by norm_num)]; push_cast; ring)
    hpqL ha4 (by linarith) hlin4
  have hd5 := div_denomFn_le_of_smooth hx hL_lo (s := 2) (by norm_num) (by norm_num)
    (by push_cast; ring) hpqL ha5 (by linarith) hlin5
  rw [show (1 / 2 : ℝ) ^ 2 * M0 = (1 / 4 : ℝ) * M0 by ring] at hd1
  rw [show (3 / 4 : ℝ) ^ 2 * M0 = (9 / 16 : ℝ) * M0 by ring] at hd2
  rw [show (1 : ℝ) ^ 2 * M0 = M0 by ring] at hd3
  rw [show (3 / 2 : ℝ) ^ 2 * M0 = (9 / 4 : ℝ) * M0 by ring] at hd4
  rw [show (2 : ℝ) ^ 2 * M0 = 4 * M0 by ring] at hd5
  have hbucket_bd : ∀ {b R : ℝ}, b ≤ 4 * M0 → Real.log x / denomFn x b ≤ R →
      ∀ t ∈ Set.Icc 1 b, Real.sqrt (x / t) / denomFn x t ≤ (R * SM ^ 3) / Real.sqrt t :=
    fun {b R} hb hR t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hDb_pos : 0 < denomFn x b := by
        have h := two_lt_logSqrtDiv hx (ht_pos.trans_le ht.2) hb
        simp only [denomFn]
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < logSqrtDiv x b)]
      have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hC_le : Real.sqrt x / denomFn x t ≤ R * SM ^ 3 := by
        calc Real.sqrt x / denomFn x t
            ≤ Real.sqrt x / denomFn x b := div_le_div_of_nonneg_left (Real.sqrt_nonneg x) hDb_pos
                (denomFn_anti hx ht_pos ht.2 hb)
          _ = (Real.log x / denomFn x b) * (Real.sqrt x / Real.log x) := by
              field_simp [hL_pos.ne', hDb_pos.ne']
          _ = (Real.log x / denomFn x b) * SM ^ 3 := by rw [sqrt_lenScale_pow_three hx]
          _ ≤ R * SM ^ 3 := mul_le_mul_of_nonneg_right hR (pow_nonneg hSM_pos.le 3)
      rw [Real.sqrt_div hx_pos.le, div_div, mul_comm (Real.sqrt t), ← div_div]
      exact div_le_div_of_nonneg_right hC_le (Real.sqrt_nonneg t)
  have hM32_nn : 0 ≤ SM ^ 3 := pow_nonneg hSM_pos.le 3
  have hsum5 := sum_five_buckets_le
    (t1 := (1 / 4 : ℝ) * M0) (t2 := (9 / 16 : ℝ) * M0) (t3 := M0)
    (t4 := (9 / 4 : ℝ) * M0) (t5 := 4 * M0)
    (c1 := R1 * SM ^ 3) (c2 := R2 * SM ^ 3) (c3 := R3 * SM ^ 3)
    (c4 := R4 * SM ^ 3) (c5 := R5 * SM ^ 3)
    (by linarith [four_lt_lenScale hx]) (by linarith) (by linarith) (by linarith) (by linarith)
    (mul_nonneg hR1_pos.le hM32_nn) (mul_nonneg (by linarith) hM32_nn)
    (mul_nonneg (by linarith) hM32_nn) (mul_nonneg (by linarith) hM32_nn)
    (mul_nonneg (by linarith) hM32_nn) (antitoneOn_jensenTerm hx)
    (hbucket_bd (by linarith) hd1) (hbucket_bd (by linarith) hd2)
    (hbucket_bd (by linarith) hd3) (hbucket_bd (by linarith) hd4)
    (hbucket_bd le_rfl hd5) (by omega) hK_le
  have hquart := five_buckets_sub_quartic_le (four_lt_lenScale hx) hR1_27 hR12 hR23 hR34 hcR5
    (by omega) hK_le
  have hM0_sq_eq : SM ^ 2 = M0 := Real.sq_sqrt hM0_pos.le
  have hsub_le : (251012 / 100000 : ℝ) * SM ^ 3 + R1 * SM ^ 3 * (SM - 2) + M0 ≤
      (R1 + (251012 / 100000 - 2 * R1) / s_hi + 1 / s_lo ^ 2) * M0 ^ 2 := by
    have hterm_hi : (251012 / 100000 - 2 * R1) * (1 / SM) ≤
        (251012 / 100000 - 2 * R1) / s_hi := by
      rw [div_eq_mul_one_div _ s_hi]
      exact mul_le_mul_of_nonpos_left (one_div_le_one_div_of_le hSM_pos hs_hi_ge) (by linarith)
    have hinv_lo : 1 / M0 ≤ 1 / s_lo ^ 2 := by
      rw [← hM0_sq_eq]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hs_lo_pos)
        (pow_le_pow_left₀ hs_lo_pos.le hs_lo_le 2)
    have hrew1 : (251012 / 100000 : ℝ) * SM ^ 3 + R1 * SM ^ 3 * (SM - 2) + M0 =
        (R1 + (251012 / 100000 - 2 * R1) * (1 / SM) + 1 / M0) * M0 ^ 2 := by
      have h4 : M0 ^ 2 = SM ^ 4 := by rw [← hM0_sq_eq]; ring
      have h1_m : (1 / M0) * M0 ^ 2 = M0 := by field_simp [hM0_pos.ne']
      calc (251012 / 100000 : ℝ) * SM ^ 3 + R1 * SM ^ 3 * (SM - 2) + M0
          = R1 * SM ^ 4 + (251012 / 100000 - 2 * R1) * (1 / SM) * SM ^ 4 + M0 := by
              field_simp [hSM_pos.ne']; ring
        _ = R1 * M0 ^ 2 + (251012 / 100000 - 2 * R1) * (1 / SM) * M0 ^ 2 + (1 / M0) * M0 ^ 2 := by
              rw [← h4, h1_m]
        _ = (R1 + (251012 / 100000 - 2 * R1) * (1 / SM) + 1 / M0) * M0 ^ 2 := by ring
    rw [hrew1]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg M0)
  have htot_M := mul_le_mul_of_nonneg_right htot (sq_nonneg M0)
  rw [← lenScale_sq hx]
  linarith [consecPrimeSqLenCount_one_le hx, show (K : ℝ) / 4 ≤ M0 by linarith]

private lemma cert_Icc_1 {x : ℝ} (hx : 5000 ≤ x) (hlo : 17 / 2 ≤ Real.log x)
    (hhi : Real.log x ≤ 10) {K : ℕ} (hK2 : 2 ≤ K) (hK_le : (K : ℝ) ≤ 4 * lenScale x)
    (hsum_lt : (consecPrimeSqCount x : ℝ) < (consecPrimeSqLenCount 1 x : ℝ) +
      ∑ m ∈ Finset.Icc 2 K, (Real.sqrt (x / m) / denomFn x m) - ((K : ℝ) ^ 2 / 4 - (K : ℝ) / 4)) :
    (consecPrimeSqCount x : ℝ) <
      (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ)) := by
  have hs_lo : (101 / 50 : ℝ) ≤ Real.sqrt (lenScale x) := by
    refine sqrt_lenScale_ge_of_log_ge hx (by norm_num) hlo ?_
    have hsq : ((101 / 50 : ℝ) ^ 6 * (17 / 2) ^ 2) ^ 2 ≤ (Real.exp (17 / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (17 / 2 : ℝ) = (17 : ℕ) by norm_num]
      linarith [exp_nat_gt_pow 17,
        show ((101 / 50 : ℝ) ^ 6 * (17 / 2) ^ 2) ^ 2 ≤ (13591 / 5000 : ℝ) ^ 17 by norm_num]
    by_contra hlt
    linarith [pow_lt_pow_left₀ (not_le.mp hlt) (Real.exp_pos _).le (by decide : 2 ≠ 0)]
  have hs_hi : Real.sqrt (lenScale x) ≤ 13 / 5 :=
    sqrt_lenScale_le_of_log_Icc hx (by norm_num) hlo hhi (by norm_num)
      (by rw [show (10 : ℝ) = (10 : ℕ) by norm_num]; linarith [exp_nat_le_pow 10,
        show (27183 / 10000 : ℝ) ^ 10 ≤ (13 / 5 : ℝ) ^ 6 * (17 / 2 : ℝ) ^ 2 by norm_num])
  exact consecPrimeSqCount_lt_on_log_Icc hx hlo hs_lo hs_hi (c_rat := 2)
    (R1 := 3158 / 1000) (R2 := 3508 / 1000) (R3 := 3798 / 1000) (R4 := 4294 / 1000)
    (R5 := 4748 / 1000) (pL := 3) (qL := 0) (p1 := -1) (q1 := 2) (p2 := -1) (q2 := 2)
    (p3 := 2) (q3 := 0) (p4 := -3) (q4 := 3) (p5 := 0) (q5 := 1) (by norm_num)
    (by norm_num; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith [log_two_gt, log_two_lt, log_three_gt, log_three_lt])
    hK2 hK_le hsum_lt

private lemma sqrt_lenScale_bounds_nat {x s_lo s_hi : ℝ} {n_lo n_hi : ℕ} (hx : 5000 ≤ x)
    (h8 : 8 ≤ n_lo) (hlo : (n_lo : ℝ) ≤ Real.log x) (hhi : Real.log x ≤ (n_hi : ℝ))
    (hs_hi_nn : 0 ≤ s_hi) (hpow_lo : s_lo ^ 6 * (n_lo : ℝ) ^ 2 ≤ (13591 / 5000 : ℝ) ^ n_lo)
    (hpow_hi : (27183 / 10000 : ℝ) ^ n_hi ≤ s_hi ^ 6 * (n_lo : ℝ) ^ 2) :
    s_lo ≤ Real.sqrt (lenScale x) ∧ Real.sqrt (lenScale x) ≤ s_hi :=
  ⟨sqrt_lenScale_ge_of_log_ge hx (by exact_mod_cast h8) hlo (hpow_lo.trans (exp_nat_gt_pow n_lo)),
   sqrt_lenScale_le_of_log_Icc hx (by positivity) hlo hhi hs_hi_nn
     ((exp_nat_le_pow n_hi).trans hpow_hi)⟩

private lemma cert_Icc_2 {x : ℝ} (hx : 5000 ≤ x) (hlo : 10 ≤ Real.log x)
    (hhi : Real.log x ≤ 12) {K : ℕ} (hK2 : 2 ≤ K) (hK_le : (K : ℝ) ≤ 4 * lenScale x)
    (hsum_lt : (consecPrimeSqCount x : ℝ) < (consecPrimeSqLenCount 1 x : ℝ) +
      ∑ m ∈ Finset.Icc 2 K, (Real.sqrt (x / m) / denomFn x m) - ((K : ℝ) ^ 2 / 4 - (K : ℝ) / 4)) :
    (consecPrimeSqCount x : ℝ) <
      (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ)) := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_lenScale_bounds_nat (n_lo := 10) (n_hi := 12) hx (by decide)
    (by norm_num; exact hlo) (by norm_num; exact hhi)
    (s_lo := 49 / 20) (s_hi := 343 / 100) (by norm_num) (by norm_num) (by norm_num)
  exact consecPrimeSqCount_lt_on_log_Icc hx hlo hs_lo hs_hi (c_rat := 2)
    (R1 := 3214 / 1000) (R2 := 3525 / 1000) (R3 := 3778 / 1000) (R4 := 4234 / 1000)
    (R5 := 4637 / 1000) (pL := 0) (qL := 2) (p1 := 4) (q1 := -1) (p2 := 4) (q2 := -1)
    (p3 := -1) (q3 := 2) (p4 := 5) (q4 := -2) (p5 := -3) (q5 := 3) (by norm_num)
    (by norm_num; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith [log_two_gt, log_two_lt, log_three_gt, log_three_lt])
    hK2 hK_le hsum_lt

private lemma cert_Icc_3 {x : ℝ} (hx : 5000 ≤ x) (hlo : 12 ≤ Real.log x)
    (hhi : Real.log x ≤ 15) {K : ℕ} (hK2 : 2 ≤ K) (hK_le : (K : ℝ) ≤ 4 * lenScale x)
    (hsum_lt : (consecPrimeSqCount x : ℝ) < (consecPrimeSqLenCount 1 x : ℝ) +
      ∑ m ∈ Finset.Icc 2 K, (Real.sqrt (x / m) / denomFn x m) - ((K : ℝ) ^ 2 / 4 - (K : ℝ) / 4)) :
    (consecPrimeSqCount x : ℝ) <
      (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ)) := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_lenScale_bounds_nat (n_lo := 12) (n_hi := 15) hx (by decide)
    (by norm_num; exact hlo) (by norm_num; exact hhi)
    (s_lo := 161 / 50) (s_hi := 533 / 100) (by norm_num) (by norm_num) (by norm_num)
  exact consecPrimeSqCount_lt_on_log_Icc hx hlo hs_lo hs_hi (c_rat := 198 / 100)
    (R1 := 3229 / 1000) (R2 := 3485 / 1000) (R3 := 3694 / 1000) (R4 := 4088 / 1000)
    (R5 := 4420 / 1000) (pL := 2) (qL := 1) (p1 := -2) (q1 := 3) (p2 := 1) (q2 := 1)
    (p3 := 4) (q3 := -1) (p4 := -1) (q4 := 2) (p5 := 2) (q5 := 0) (by norm_num)
    (by norm_num; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith [log_two_gt, log_two_lt, log_three_gt, log_three_lt])
    hK2 hK_le hsum_lt

private lemma cert_Icc_4 {x : ℝ} (hx : 5000 ≤ x) (hlo : 15 ≤ Real.log x)
    (hhi : Real.log x ≤ 20) {K : ℕ} (hK2 : 2 ≤ K) (hK_le : (K : ℝ) ≤ 4 * lenScale x)
    (hsum_lt : (consecPrimeSqCount x : ℝ) < (consecPrimeSqLenCount 1 x : ℝ) +
      ∑ m ∈ Finset.Icc 2 K, (Real.sqrt (x / m) / denomFn x m) - ((K : ℝ) ^ 2 / 4 - (K : ℝ) / 4)) :
    (consecPrimeSqCount x : ℝ) <
      (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ)) := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_lenScale_bounds_nat (n_lo := 15) (n_hi := 20) hx (by decide)
    (by norm_num; exact hlo) (by norm_num; exact hhi)
    (s_lo := 493 / 100) (s_hi := 1137 / 100) (by norm_num) (by norm_num) (by norm_num)
  exact consecPrimeSqCount_lt_on_log_Icc hx hlo hs_lo hs_hi (c_rat := 194 / 100)
    (R1 := 3261 / 1000) (R2 := 3468 / 1000) (R3 := 3648 / 1000) (R4 := 3971 / 1000)
    (R5 := 4233 / 1000) (pL := 7) (qL := -2) (p1 := 3) (q1 := 0) (p2 := -2) (q2 := 3)
    (p3 := 1) (q3 := 1) (p4 := 4) (q4 := -1) (p5 := 4) (q5 := -1) (by norm_num)
    (by norm_num; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith [log_two_gt, log_two_lt, log_three_gt, log_three_lt])
    hK2 hK_le hsum_lt

private lemma cert_Icc_5 {x : ℝ} (hx : 5000 ≤ x) (hlo : 20 ≤ Real.log x)
    (hhi : Real.log x ≤ 32) {K : ℕ} (hK2 : 2 ≤ K) (hK_le : (K : ℝ) ≤ 4 * lenScale x)
    (hsum_lt : (consecPrimeSqCount x : ℝ) < (consecPrimeSqLenCount 1 x : ℝ) +
      ∑ m ∈ Finset.Icc 2 K, (Real.sqrt (x / m) / denomFn x m) - ((K : ℝ) ^ 2 / 4 - (K : ℝ) / 4)) :
    (consecPrimeSqCount x : ℝ) <
      (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ)) := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_lenScale_bounds_nat (n_lo := 20) (n_hi := 32) hx (by decide)
    (by norm_num; exact hlo) (by norm_num; exact hhi)
    (s_lo := 258 / 25) (s_hi := 7631 / 100) (by norm_num) (by norm_num) (by norm_num)
  exact consecPrimeSqCount_lt_on_log_Icc hx hlo hs_lo hs_hi (c_rat := 184 / 100)
    (R1 := 3257 / 1000) (R2 := 3416 / 1000) (R3 := 3564 / 1000) (R4 := 3803 / 1000)
    (R5 := 3989 / 1000) (pL := 9) (qL := -3) (p1 := 2) (q1 := 1) (p2 := 0) (q2 := 2)
    (p3 := 3) (q3 := 0) (p4 := -2) (q4 := 3) (p5 := -2) (q5 := 3) (by norm_num)
    (by norm_num; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith [log_two_gt, log_two_lt, log_three_gt, log_three_lt])
    hK2 hK_le hsum_lt

private lemma lenCount_lt_denomFn {x : ℝ} (hx : 5000 ≤ x) {m : ℕ} (hm1 : 1 ≤ m)
    (hm_le : (m : ℝ) ≤ 4 * lenScale x) (hm_cnt : 1 ≤ consecPrimeSqLenCount m x) :
    (consecPrimeSqLenCount m x : ℝ) <
      Real.sqrt (x / m) / denomFn x m - ((m : ℝ) - 1) / 2 := by
  have hx_pos : 0 < x := by linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hu_gt2 := two_lt_logSqrtDiv hx hm_pos hm_le
  have hY : Real.exp 1 < Real.sqrt (x / m) := by
    rw [← Real.lt_log_iff_exp_lt (Real.sqrt_pos.mpr (div_pos hx_pos hm_pos)),
      ← logSqrtDiv_eq_log_sqrt hx_pos hm_pos]
    linarith
  have hlt := consecPrimeSqLenCount_lt_jensen_rosser hm1 hm_cnt hY
  rw [← logSqrtDiv_eq_log_sqrt hx_pos hm_pos] at hlt
  exact hlt

/-- For every real threshold `x ≥ 5000`, the consecutive prime square counting function satisfies
`(consecPrimeSqCount x : ℝ) < 10.9558 * x ^ (2 / 3) / (Real.log x) ^ (4 / 3)`. -/
theorem consecPrimeSqCount_lt_upperBound_of_5000_le {x : ℝ} (hx : 5000 ≤ x) :
    (consecPrimeSqCount x : ℝ) <
      (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ)) := by
  classical
  set M0 := lenScale x
  have hM0_pos := lenScale_pos hx
  have hM0_gt4 := four_lt_lenScale hx
  set M_max := Nat.floor (4 * M0)
  have hzero_above : ∀ m : ℕ, M_max < m → consecPrimeSqLenCount m x = 0 := fun m hm ↦
    consecPrimeSqLenCount_eq_zero_of_four_mul_lt hx (by
      have hlt : 4 * M0 < (m : ℝ) :=
        (Nat.lt_floor_add_one (4 * M0)).trans_le (by exact_mod_cast hm)
      simpa only [M0, lenScale_def, mul_assoc] using hlt)
  set S := (Finset.Icc 1 M_max).filter (fun m ↦ 1 ≤ consecPrimeSqLenCount m x)
  by_cases hS : S.Nonempty
  · set K := S.max' hS
    have hK_mem : K ∈ S := Finset.max'_mem S hS
    have hK_Icc : K ∈ Finset.Icc 1 M_max := (Finset.mem_filter.mp hK_mem).1
    have hK1 : 1 ≤ K := (Finset.mem_Icc.mp hK_Icc).1
    have hK_pos_cnt : 1 ≤ consecPrimeSqLenCount K x := (Finset.mem_filter.mp hK_mem).2
    have hK_le : (K : ℝ) ≤ 4 * M0 :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hK_Icc).2).trans (Nat.floor_le (by positivity))
    have hzero_K : ∀ m : ℕ, K < m → consecPrimeSqLenCount m x = 0 := fun m hm ↦ by
      by_cases hm_max : m ≤ M_max
      · by_contra hne
        have hle := Finset.le_max' S m (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hm_max⟩, Nat.one_le_iff_ne_zero.mpr hne⟩)
        omega
      · exact hzero_above m (Nat.lt_of_not_ge hm_max)
    have hunion : (consecPrimeSqCount x : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 K, (consecPrimeSqLenCount m x : ℝ) := by
      exact_mod_cast consecPrimeSqCount_le_sum_consecPrimeSqLenCount hzero_K
    by_cases hK_eq1 : K = 1
    · rw [hK_eq1, Finset.Icc_self, Finset.sum_singleton] at hunion
      have hSM_gt2 : 2 < Real.sqrt M0 := by
        rw [← sqrt_eq_of_sq (s := 2) (r := 4) (by norm_num) (by norm_num)]
        exact Real.sqrt_lt_sqrt (by norm_num) hM0_gt4
      have hM3_lt : (Real.sqrt M0) ^ 3 < (1 / 2 : ℝ) * M0 ^ 2 := by
        rw [← show (Real.sqrt M0) ^ 4 = M0 ^ 2 by
          rw [show (Real.sqrt M0) ^ 4 = ((Real.sqrt M0) ^ 2) ^ 2 by ring, Real.sq_sqrt hM0_pos.le]]
        have hm_lt := mul_lt_mul_of_pos_right hSM_gt2 (pow_pos (by linarith : 0 < Real.sqrt M0) 3)
        linarith [show (Real.sqrt M0) * (Real.sqrt M0) ^ 3 = (Real.sqrt M0) ^ 4 by ring]
      rw [← lenScale_sq hx]; linarith [consecPrimeSqLenCount_one_le hx]
    · have hK2 : 2 ≤ K := by omega
      have hsplit : ∑ m ∈ Finset.Icc 1 K, (consecPrimeSqLenCount m x : ℝ) =
          (consecPrimeSqLenCount 1 x : ℝ) +
          ∑ m ∈ Finset.Icc 2 K, (consecPrimeSqLenCount m x : ℝ) := by
        rw [show Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
      have hsum_strict := Finset.sum_lt_sum_of_nonempty
        ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hK2⟩⟩ fun m hm ↦ by
          have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
          have hmK : m ≤ K := (Finset.mem_Icc.mp hm).2
          exact lenCount_lt_denomFn hx hm1 ((Nat.cast_le.mpr hmK).trans hK_le)
            (hK_pos_cnt.trans (antitoneOn_consecPrimeSqLenCount x hm1 hK1 hmK))
      rw [Finset.sum_sub_distrib, sum_Icc_two_sub_one_div_two hK1] at hsum_strict
      have hsum_lt : (consecPrimeSqCount x : ℝ) <
          (consecPrimeSqLenCount 1 x : ℝ) +
            ∑ m ∈ Finset.Icc 2 K, (Real.sqrt (x / m) / denomFn x m) -
            ((K : ℝ) ^ 2 / 4 - (K : ℝ) / 4) := by linarith
      have hL_gt : (17 / 2 : ℝ) < Real.log x :=
        log_5000_gt.trans_le (Real.log_le_log (by norm_num) hx)
      by_cases hL32 : 32 ≤ Real.log x
      · exact consecPrimeSqCount_lt_of_log_ge_32 hx hL32 hK2 hK_le hsum_lt
      · push Not at hL32
        by_cases hL10 : Real.log x ≤ 10
        · exact cert_Icc_1 hx hL_gt.le hL10 hK2 hK_le hsum_lt
        · push Not at hL10
          by_cases hL12 : Real.log x ≤ 12
          · exact cert_Icc_2 hx hL10.le hL12 hK2 hK_le hsum_lt
          · push Not at hL12
            by_cases hL15 : Real.log x ≤ 15
            · exact cert_Icc_3 hx hL12.le hL15 hK2 hK_le hsum_lt
            · push Not at hL15
              by_cases hL20 : Real.log x ≤ 20
              · exact cert_Icc_4 hx hL15.le hL20 hK2 hK_le hsum_lt
              · push Not at hL20
                exact cert_Icc_5 hx hL20.le hL32.le hK2 hK_le hsum_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hzero_all : ∀ m : ℕ, 0 < m → consecPrimeSqLenCount m x = 0 := fun m hm ↦ by
      by_cases hm_max : m ≤ M_max
      · by_contra hne
        have hmem : m ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hm, hm_max⟩, Nat.one_le_iff_ne_zero.mpr hne⟩
        rw [hS] at hmem; exact Finset.notMem_empty m hmem
      · exact hzero_above m (Nat.lt_of_not_ge hm_max)
    have hcnt0 : consecPrimeSqCount x = 0 := by
      have h := consecPrimeSqCount_le_sum_consecPrimeSqLenCount (M := 0) hzero_all
      simpa using h
    rw [hcnt0, Nat.cast_zero, ← lenScale_sq hx]; positivity

end Papers.arxiv_2101_07558

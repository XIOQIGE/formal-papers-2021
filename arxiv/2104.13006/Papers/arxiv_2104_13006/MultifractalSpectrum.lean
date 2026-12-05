module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Shang and Min Wu,
"On the exponent of convergence of Engel series", arXiv:2104.13006 (v1),
https://arxiv.org/abs/2104.13006. Original paper copyright (c) 2021 Lei Shang and Min Wu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2104_13006.Exponent

import Papers.arxiv_2104_13006.FastGrowthDimension
import Papers.arxiv_2104_13006.PhiRegularization
import Papers.arxiv_2104_13006.PolynomialGrowth
import Papers.arxiv_2104_13006.WindowDimension

/-!
# Multifractal Spectrum of the Exponent of Convergence of Engel Series

This module formalizes under standard Lean axioms the multifractal spectrum of the Engel series
exponent of convergence $\lambda(x)$, the lower polynomial digit-growth rate $D(x)$, the exact
polynomial digit-growth sets, and the sub-logarithmic, logarithmic, and super-logarithmic
$\Lambda_\phi$ growth sets in Section 4 of Lei Shang and Min Wu, *On the exponent of convergence of
Engel series* (`arXiv:2104.13006v1`):

1. **Exact polynomial digit-growth dimension**: For every $\alpha \in [0, \infty]$, the set
   $\{x \in (0, 1) : \lim_{n \to \infty} \frac{\log d_n(x)}{\log n} = \alpha\}$ has Hausdorff
   dimension $0$ when $\alpha < 1$, $(\alpha - 1) / \alpha$ when $1 \le \alpha < \infty$, and $1$
   when $\alpha = \infty$. The upper bound follows from the sublevel polynomial growth bound in
   `PolynomialGrowth`, while the lower bound is established via
   `Papers.arxiv_2104_13006.dimH_engelWindowSet` applied to $t_n = \max(2, n^{\alpha - 1})$ for
   $1 < \alpha < \infty$ and $t_n = 2^n$ for $\alpha = \infty$.
2. **Lower polynomial growth spectrum**: For every $\alpha \in [0, \infty]$, both the level set
   $\{x \in (0, 1) : D(x) = \alpha\}$ and the sublevel set $\{x \in (0, 1) : D(x) \le \alpha\}$ have
   Hausdorff dimension $0$ when $\alpha < 1$, $(\alpha - 1) / \alpha$ when $1 \le \alpha < \infty$,
   and $1$ when $\alpha = \infty$.
3. **Multifractal spectrum of $\lambda(x)$**: Using reciprocal duality $\lambda(x) = D(x)^{-1}$ on
   irrationals in $(0, 1)$ and countability of $(0, 1) \cap \mathbb{Q}$, both the level set
   $\{x \in (0, 1) : \lambda(x) = \alpha\}$ and the superlevel set
   $\{x \in (0, 1) : \lambda(x) \ge \alpha\}$ have Hausdorff dimension $1 - \alpha$ for
   $0 \le \alpha \le 1$ and $0$ for $1 < \alpha \le \infty$.
4. **Sub-logarithmic and logarithmic $\Lambda_\phi$ sets**: When $0 < \phi(n)$ for $n \ge 1$ and
   $\phi(n) / \log n \to 0$, $\dim_{\mathrm{H}} \Lambda_\phi = 0$; when
   $\phi(n) / \log n \to \vartheta \in (0, \infty)$, $\dim_{\mathrm{H}} \Lambda_\phi$ equals $0$ for
   $\vartheta < 1$ and $(\vartheta - 1) / \vartheta$ for $\vartheta \ge 1$.
5. **Super-logarithmic $\Lambda_\phi$ spectrum**: When $\phi : \mathbb{N} \to \mathbb{R}$ is
   positive, non-decreasing, and satisfies $\phi(n) / \log n \to \infty$,
   $\dim_{\mathrm{H}} \Lambda_\phi = A^{-1}$ where
   $\log A = \limsup_{n \to \infty} (\log \phi(n)) / n$.

## Main declarations (in `Papers.arxiv_2104_13006`)

- **Exact and lower polynomial digit-growth dimensions**:
  - `dimH_engelExactGrowthSet`.
  - `dimH_engelLowerGrowth_eq`, `dimH_engelLowerGrowth_le`,
    `dimH_engelLowerGrowth_eq_and_le`.
- **Multifractal spectrum of $\lambda(x)$**:
  - `dimH_engelLevelSet`, `dimH_engelSuperlevelSet`,
    `dimH_engelLevelSet_and_superlevelSet`.
- **Sub-logarithmic, logarithmic, and super-logarithmic $\Lambda_\phi$ dimensions**:
  - `dimH_engelPhiLevelSet_of_tendsto_div_log_zero`,
    `dimH_engelPhiLevelSet_of_tendsto_div_log_pos`,
    `dimH_engelPhiLevelSet_le_inv_engelPhiExpBase`,
    `dimH_engelPhiLevelSet`.

## Source correspondence

- `main.tex` (`arXiv:2104.13006v1`), Section 4:
  - Eq. (6) (`[SW, Theorem 3.2]`, lines 572–583):
    `dimH_engelExactGrowthSet`.
  - Theorem 4.2 (lines 558–569): `dimH_engelLowerGrowth_eq`,
    `dimH_engelLowerGrowth_le`, `dimH_engelLowerGrowth_eq_and_le`.
  - Theorem 4.1 (lines 525–536): `dimH_engelLevelSet`,
    `dimH_engelSuperlevelSet`, `dimH_engelLevelSet_and_superlevelSet`.
  - Sub-logarithmic and logarithmic cases of $\Lambda_\phi$ (lines 814–820):
    `dimH_engelPhiLevelSet_of_tendsto_div_log_zero`,
    `dimH_engelPhiLevelSet_of_tendsto_div_log_pos`.
  - Theorem 4.4 (lines 827–837, 863–973):
    `dimH_engelPhiLevelSet_le_inv_engelPhiExpBase`, `dimH_engelPhiLevelSet`.
-/

@[expose] public section

open Real
open scoped ENNReal

namespace Papers.arxiv_2104_13006

/-! ### 1. Asymptotic and factorial helpers for window-set lower bounds -/

private lemma log_le_two_mul_rpow_half {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 2 : ℝ))
  rw [Real.log_rpow hx] at h1
  linarith

private lemma tendsto_log_add_one_div_atTop_zero :
    Filter.Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  refine h1.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  push_cast; ring

private lemma two_pow_sub_one_le_factorial : ∀ n : ℕ, 2 ^ (n - 1) ≤ n.factorial
  | 0 | 1 => by simp
  | m + 2 => by
    rw [show m + 2 - 1 = m + 1 by omega, Nat.pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (two_pow_sub_one_le_factorial (m + 1))

private lemma half_mul_log_two_le_log_factorial {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) / 2) * Real.log 2 ≤ Real.log (n.factorial : ℝ) := by
  have hlog := Real.log_le_log (by positivity)
    (by exact_mod_cast two_pow_sub_one_le_factorial n : (2 : ℝ) ^ (n - 1) ≤ (n.factorial : ℝ))
  rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hlog
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) / 2 ≤ (n : ℝ) - 1)
    (Real.log_nonneg one_le_two)).trans hlog

private lemma tendsto_log_factorial_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n.factorial : ℝ)) Filter.atTop Filter.atTop := by
  have hlin : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) / 2) * Real.log 2)
      Filter.atTop Filter.atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)).atTop_mul_const
      (Real.log_pos one_lt_two)).congr fun _ ↦ by ring
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact half_mul_log_two_le_log_factorial hn

private lemma tendsto_log_add_one_div_log_factorial_zero :
    Filter.Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n.factorial : ℝ))
      Filter.atTop (nhds 0) := by
  have hbound : Filter.Tendsto
      (fun n : ℕ ↦ (2 / Real.log 2) * (Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_log_add_one_div_atTop_zero.const_mul (2 / Real.log 2)
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n))
      ((mul_pos (by positivity) (Real.log_pos one_lt_two)).trans_le
        (half_mul_log_two_le_log_factorial hn)).le
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    calc Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n.factorial : ℝ)
        ≤ Real.log ((n + 1 : ℕ) : ℝ) / (((n : ℝ) / 2) * Real.log 2) :=
          div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n))
            (by positivity) (half_mul_log_two_le_log_factorial hn)
      _ = (2 / Real.log 2) * (Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
          field_simp [hlog2.ne', hn_pos.ne']

private lemma sum_Icc_log_cast_eq_log_factorial (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ)) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) (fun k ↦ Real.log (k : ℝ)), ih,
      Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), add_comm]

private lemma two_mul_sum_Icc_cast (n : ℕ) :
    2 * (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) = (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) (fun k ↦ (k : ℝ)), mul_add, ih]
    push_cast; ring

private lemma factorial_le_pow : ∀ n : ℕ, n.factorial ≤ n ^ n
  | 0 => by simp
  | m + 1 => by
    rw [Nat.factorial_succ, Nat.pow_succ']
    exact Nat.mul_le_mul_left (m + 1)
      ((factorial_le_pow m).trans (Nat.pow_le_pow_left (Nat.le_succ m) m))

/-! ### 2. Exact polynomial digit-growth set (`dimH_engelExactGrowthSet`) -/

private lemma engelWindowSet_max_rpow_subset {a : ℝ} (ha : 1 < a) :
    engelWindowSet (fun n ↦ max 2 ((n : ℝ) ^ (a - 1))) ⊆
      engelExactGrowthSet (ENNReal.ofReal a) := by
  set t : ℕ → ℝ := fun n ↦ max 2 ((n : ℝ) ^ (a - 1))
  have ht_rpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (a - 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < a - 1)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ht_rpow.eventually_ge_atTop 2)
  set N₀ : ℕ := max 2 N₁
  have ht_eq : ∀ k ≥ N₀, t k = (k : ℝ) ^ (a - 1) := fun k hk ↦
    max_eq_right (hN₁ k ((le_max_right 2 N₁).trans hk))
  intro x hx
  rw [mem_engelWindowSet_iff] at hx
  rw [mem_engelExactGrowthSet_iff]
  refine ⟨hx.1, ?_⟩
  have hlog_inv : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ Real.log 2 * (Real.log (n : ℝ))⁻¹ + a) Filter.atTop (nhds a) := by
    simpa using (hlog_inv.const_mul (Real.log 2)).add tendsto_const_nhds
  have hreal : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (engelDigit n x) / Real.log (n : ℝ)) Filter.atTop (nhds a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      have hn2 : 2 ≤ n := (le_max_left 2 N₁).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hn2)
      have hlo : (n : ℝ) ^ a < (engelDigit n x : ℝ) := by
        have h1 := (hx.2 n (by omega)).1
        rwa [ht_eq n hn, ← Real.rpow_one_add' hn_pos.le (by linarith),
          show 1 + (a - 1) = a by ring] at h1
      have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos hn_pos a) hlo.le
      rw [Real.log_rpow hn_pos] at hlog_le
      exact (le_div_iff₀ hlog_pos).mpr hlog_le
    · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      have hn2 : 2 ≤ n := (le_max_left 2 N₁).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hn2)
      have hd_pos : (0 : ℝ) < (engelDigit n x : ℝ) :=
        (mul_pos hn_pos (zero_lt_two.trans_le (le_max_left 2 _))).trans (hx.2 n (by omega)).1
      have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]
      have hhi : (engelDigit n x : ℝ) ≤ 2 * (n : ℝ) ^ a := by
        calc (engelDigit n x : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ (a - 1) := by
              simpa [ht_eq n hn] using (hx.2 n (by omega)).2
          _ ≤ (2 * (n : ℝ)) * (n : ℝ) ^ (a - 1) :=
              mul_le_mul_of_nonneg_right hn1_le (by positivity)
          _ = 2 * (n : ℝ) ^ a := by
              rw [mul_assoc, ← Real.rpow_one_add' hn_pos.le (by linarith),
                show 1 + (a - 1) = a by ring]
      have hlog_le := Real.log_le_log hd_pos hhi
      rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hn_pos a).ne',
        Real.log_rpow hn_pos] at hlog_le
      calc Real.log (engelDigit n x) / Real.log (n : ℝ)
          ≤ (Real.log 2 + a * Real.log (n : ℝ)) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hlog_pos.le
        _ = Real.log 2 * (Real.log (n : ℝ))⁻¹ + a := by
            rw [add_div, mul_div_cancel_right₀ a hlog_pos.ne', div_eq_mul_inv]
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto a).comp hreal

private lemma engelWindowEta_max_rpow {a : ℝ} (ha : 1 < a) :
    engelWindowEta (fun n ↦ max 2 ((n : ℝ) ^ (a - 1))) = ENNReal.ofReal (1 / (a - 1)) := by
  set t : ℕ → ℝ := fun n ↦ max 2 ((n : ℝ) ^ (a - 1))
  have ht_rpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (a - 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < a - 1)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ht_rpow.eventually_ge_atTop 2)
  set N₀ : ℕ := max 2 N₁
  have ht_eq : ∀ k ≥ N₀, t k = (k : ℝ) ^ (a - 1) := fun k hk ↦
    max_eq_right (hN₁ k ((le_max_right 2 N₁).trans hk))
  rw [engelWindowEta_eq_limsup_sum_log fun k _ ↦ zero_lt_two.trans_le (le_max_left 2 _)]
  set C₀ : ℝ := ∑ k ∈ Finset.Icc 1 N₀, (Real.log (t k) - (a - 1) * Real.log (k : ℝ))
  have hden_eq : ∀ n ≥ N₀, (∑ k ∈ Finset.Icc 1 n, Real.log (t k)) =
      C₀ + (a - 1) * Real.log (n.factorial : ℝ) := fun n hn ↦ by
    have hdiff : (∑ k ∈ Finset.Icc 1 n, (Real.log (t k) - (a - 1) * Real.log (k : ℝ))) = C₀ := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (hn : N₀ ≤ n))
        fun k hk hnot ↦ ?_).symm
      have hkN : N₀ < k := by
        rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
        by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hk1, not_lt.mp hle⟩)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        exact_mod_cast (by have := (le_max_left 2 N₁).trans hkN.le; omega : 0 < k)
      rw [ht_eq k hkN.le, Real.log_rpow hk_pos, sub_self]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Icc_log_cast_eq_log_factorial] at hdiff
    linarith
  have hnum_eq : ∀ n ≥ N₀, Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1)) =
      Real.log (n.factorial : ℝ) + a * Real.log ((n + 1 : ℕ) : ℝ) := fun n hn ↦ by
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
      ht_eq (n + 1) (hn.trans (Nat.le_succ n)), Real.log_rpow (by positivity)]
    ring
  have hc_tend : Filter.Tendsto (fun n : ℕ ↦ C₀ / Real.log (n.factorial : ℝ))
      Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_log_factorial_atTop).const_mul C₀
  have hq_num : Filter.Tendsto
      (fun n : ℕ ↦ 1 + a * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n.factorial : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_log_add_one_div_log_factorial_zero.const_mul a)
  have hq_den : Filter.Tendsto
      (fun n : ℕ ↦ C₀ / Real.log (n.factorial : ℝ) + (a - 1)) Filter.atTop (nhds (a - 1)) := by
    simpa using hc_tend.add tendsto_const_nhds
  have hrat_tend : Filter.Tendsto
      (fun n : ℕ ↦ (Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1))) /
        ∑ k ∈ Finset.Icc 1 n, Real.log (t k))
      Filter.atTop (nhds (1 / (a - 1))) := by
    refine (hq_num.div hq_den (by linarith)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    change (1 + a * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n.factorial : ℝ))) /
        (C₀ / Real.log (n.factorial : ℝ) + (a - 1)) = _
    have hn2 : 2 ≤ n := (le_max_left 2 N₁).trans hn
    have hlf_ne : Real.log (n.factorial : ℝ) ≠ 0 :=
      ((mul_pos (by positivity) (Real.log_pos one_lt_two)).trans_le
        (half_mul_log_two_le_log_factorial hn2)).ne'
    rw [hnum_eq n hn, hden_eq n hn,
      show 1 + a * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n.factorial : ℝ)) =
        (Real.log (n.factorial : ℝ) + a * Real.log ((n + 1 : ℕ) : ℝ)) /
          Real.log (n.factorial : ℝ) by rw [add_div, div_self hlf_ne, mul_div_assoc],
      show C₀ / Real.log (n.factorial : ℝ) + (a - 1) =
        (C₀ + (a - 1) * Real.log (n.factorial : ℝ)) / Real.log (n.factorial : ℝ) by
        rw [add_div, mul_div_cancel_right₀ _ hlf_ne],
      div_div_div_cancel_right₀ hlf_ne]
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hrat_tend).limsup_eq

private lemma le_dimH_engelExactGrowthSet_of_gt_one {a : ℝ} (ha : 1 < a) :
    ENNReal.ofReal ((a - 1) / a) ≤ dimH (engelExactGrowthSet (ENNReal.ofReal a)) := by
  let t : ℕ → ℝ := fun n ↦ max 2 ((n : ℝ) ^ (a - 1))
  have ht_two : 2 ≤ t 1 := le_max_left 2 _
  have ht_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → t m ≤ t n := fun m n _ hmn ↦
    max_le_max_left 2 (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmn) (by linarith))
  have ht_tend : Filter.Tendsto t Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun _ ↦ le_max_right 2 _)
      ((tendsto_rpow_atTop (by linarith : 0 < a - 1)).comp tendsto_natCast_atTop_atTop)
  calc ENNReal.ofReal ((a - 1) / a) = (1 + engelWindowEta t)⁻¹ := by
        rw [engelWindowEta_max_rpow ha, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (div_nonneg zero_le_one (by linarith)),
          ← ENNReal.ofReal_inv_of_pos (add_pos_of_pos_of_nonneg one_pos
            (div_nonneg zero_le_one (by linarith)))]
        congr 1; field_simp [show a - 1 ≠ 0 by linarith]; ring
    _ = dimH (engelWindowSet t) := (dimH_engelWindowSet ht_two ht_mono ht_tend).symm
    _ ≤ dimH (engelExactGrowthSet (ENNReal.ofReal a)) :=
          dimH_mono (engelWindowSet_max_rpow_subset ha)

private lemma le_dimH_engelExactGrowthSet_top :
    1 ≤ dimH (engelExactGrowthSet ⊤) := by
  let t : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  have ht_two : 2 ≤ t 1 := by simp [t]
  have ht_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → t m ≤ t n := fun _ _ _ hmn ↦
    pow_le_pow_right₀ one_le_two hmn
  have ht_tend : Filter.Tendsto t Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hsub : engelWindowSet t ⊆ engelExactGrowthSet ⊤ := by
    intro x hx
    rw [mem_engelWindowSet_iff] at hx
    rw [mem_engelExactGrowthSet_iff]
    refine ⟨hx.1, ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun y ↦ ?_⟩
    have hbase : Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ) * (Real.log 2 / 2)) Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).atTop_mul_const
        (div_pos (Real.log_pos one_lt_two) zero_lt_two)
    have hdiv_atTop : Filter.Tendsto
        (fun n : ℕ ↦ Real.log (engelDigit n x) / Real.log (n : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hbase
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_n_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hn2)
      have hd_gt : (2 : ℝ) ^ n < (engelDigit n x : ℝ) :=
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ n))).trans_lt
          (hx.2 n (by omega)).1
      have hlog_d_ge : (n : ℝ) * Real.log 2 ≤ Real.log (engelDigit n x) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hd_gt.le
      set s : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
      have hs_ne : s ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      have hsq : s * s = (n : ℝ) := by dsimp [s]; rw [← Real.rpow_add hn_pos]; norm_num
      calc s * (Real.log 2 / 2) = ((n : ℝ) * Real.log 2) / (2 * s) := by
            rw [← hsq]; field_simp [hs_ne]
        _ ≤ ((n : ℝ) * Real.log 2) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlog_n_pos (log_le_two_mul_rpow_half hn_pos)
        _ ≤ Real.log (engelDigit n x) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right hlog_d_ge hlog_n_pos.le
    filter_upwards [hdiv_atTop.eventually_gt_atTop ((y : ℝ) + 1)] with n hn
    have hy_lt : (y : ℝ) < Real.log (engelDigit n x) / Real.log (n : ℝ) := by linarith
    exact ENNReal.ofReal_coe_nnreal ▸
      (ENNReal.ofReal_lt_ofReal_iff (y.coe_nonneg.trans_lt hy_lt)).mpr hy_lt
  have heta : engelWindowEta t = 0 := by
    rw [engelWindowEta_eq_limsup_sum_log fun k _ ↦ by positivity]
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun _ ↦ (one_div _).symm
    have hbound : Filter.Tendsto
        (fun n : ℕ ↦ (2 / Real.log 2) * (Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ)) +
          2 * (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_log_add_one_div_atTop_zero.const_mul (2 / Real.log 2)).add
        (hinv.const_mul 2)
    have hrat_zero : Filter.Tendsto
        (fun n : ℕ ↦ (Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1))) /
          ∑ k ∈ Finset.Icc 1 n, Real.log (t k)) Filter.atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ hbound
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact div_nonneg
          (add_nonneg (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos _))
            (Real.log_nonneg (by linarith [ht_two.trans (ht_mono le_rfl (Nat.le_add_left 1 n))])))
          (Finset.sum_nonneg fun k hk ↦
            Real.log_nonneg (by linarith [ht_two.trans (ht_mono le_rfl (Finset.mem_Icc.mp hk).1)]))
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hden_eq : (∑ k ∈ Finset.Icc 1 n, Real.log (t k)) =
            ((n : ℝ) * ((n + 1 : ℕ) : ℝ) / 2) * Real.log 2 := by
          have h1 : (∑ k ∈ Finset.Icc 1 n, Real.log (t k)) =
              (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) * Real.log 2 := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by simp [t, Real.log_pow]
          have h2 : (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) = (n : ℝ) * ((n + 1 : ℕ) : ℝ) / 2 := by
            linarith [two_mul_sum_Icc_cast n]
          rw [h1, h2]
        have hlog_fac : Real.log ((n + 1).factorial : ℝ) ≤
            ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
          simpa [Real.log_pow] using Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _))
            (by exact_mod_cast factorial_le_pow (n + 1) :
              ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1))
        have hnum_le : Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1)) ≤
            ((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) + Real.log 2) := by
          have ht_log : Real.log (t (n + 1)) = ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
            simp [t, Real.log_pow]
          linarith
        rw [hden_eq]
        calc (Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1))) /
              (((n : ℝ) * ((n + 1 : ℕ) : ℝ) / 2) * Real.log 2)
            ≤ (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) + Real.log 2)) /
                (((n : ℝ) * ((n + 1 : ℕ) : ℝ) / 2) * Real.log 2) :=
              div_le_div_of_nonneg_right hnum_le (by positivity)
          _ = (2 / Real.log 2) * (Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ)) + 2 * (1 / (n : ℝ)) := by
              field_simp [hn_pos.ne', hn1_pos.ne', hlog2.ne']
    simpa [Function.comp_def] using
      ((ENNReal.continuous_ofReal.tendsto 0).comp hrat_zero).limsup_eq
  calc (1 : ℝ≥0∞) = (1 + engelWindowEta t)⁻¹ := by simp [heta]
    _ = dimH (engelWindowSet t) := (dimH_engelWindowSet ht_two ht_mono ht_tend).symm
    _ ≤ dimH (engelExactGrowthSet ⊤) := dimH_mono hsub

/-- For every $\alpha \in [0, \infty]$, the exact polynomial Engel digit-growth set
$\{x \in (0, 1) : \lim_{n \to \infty} \frac{\log d_n(x)}{\log n} = \alpha\}$ has Hausdorff dimension
$0$ when $\alpha < 1$, $1$ when $\alpha = \infty$, and $(\alpha - 1) / \alpha$ when
$1 \le \alpha < \infty$. -/
theorem dimH_engelExactGrowthSet (α : ℝ≥0∞) :
    dimH (engelExactGrowthSet α) =
      if α < 1 then 0 else if α = ⊤ then 1 else (α - 1) / α := by
  have hsub_le : engelExactGrowthSet α ⊆ {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ α} :=
    fun _ hx ↦ ⟨hx.1, (engelLowerGrowth_eq_of_mem_engelExactGrowthSet hx).le⟩
  refine le_antisymm ((dimH_mono hsub_le).trans (dimH_engelLowerGrowth_le_upper α)) ?_
  split_ifs with hα1 hα_top
  · exact zero_le
  · subst hα_top; exact le_dimH_engelExactGrowthSet_top
  · rcases eq_or_lt_of_le (not_lt.mp hα1) with rfl | h1_lt
    · simp
    · set a : ℝ := α.toReal
      have ha1 : 1 < a := by simpa using ENNReal.toReal_strict_mono hα_top h1_lt
      have ha_eq : ENNReal.ofReal a = α := ENNReal.ofReal_toReal hα_top
      rw [show (α - 1) / α = ENNReal.ofReal ((a - 1) / a) by
        rw [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_sub a zero_le_one,
          ha_eq, ENNReal.ofReal_one], ← ha_eq]
      exact le_dimH_engelExactGrowthSet_of_gt_one ha1

/-! ### 3. Lower polynomial growth spectrum ($D(x)$) -/

/-- For every $\alpha \in [0, \infty]$, the level set $\{x \in (0, 1) : D(x) = \alpha\}$ of the
lower polynomial Engel digit-growth rate has Hausdorff dimension $0$ when $\alpha < 1$, $1$ when
$\alpha = \infty$, and $(\alpha - 1) / \alpha$ when $1 \le \alpha < \infty$. -/
theorem dimH_engelLowerGrowth_eq (α : ℝ≥0∞) :
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x = α} =
      if α < 1 then 0 else if α = ⊤ then 1 else (α - 1) / α := by
  have hsub_le : {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x = α} ⊆
      {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ α} := fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  refine le_antisymm ((dimH_mono hsub_le).trans (dimH_engelLowerGrowth_le_upper α))
    ((dimH_engelExactGrowthSet α).symm.trans_le
      (dimH_mono (engelExactGrowthSet_subset_engelLowerGrowth_eq α)))

/-- For every $\alpha \in [0, \infty]$, the sublevel set $\{x \in (0, 1) : D(x) \le \alpha\}$ of
the lower polynomial Engel digit-growth rate has Hausdorff dimension $0$ when $\alpha < 1$, $1$
when $\alpha = \infty$, and $(\alpha - 1) / \alpha$ when $1 \le \alpha < \infty$. -/
theorem dimH_engelLowerGrowth_le (α : ℝ≥0∞) :
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ α} =
      if α < 1 then 0 else if α = ⊤ then 1 else (α - 1) / α :=
  le_antisymm (dimH_engelLowerGrowth_le_upper α)
    ((dimH_engelLowerGrowth_eq α).symm.trans_le (dimH_mono fun _ hx ↦ ⟨hx.1, hx.2.le⟩))

/-- Combined Hausdorff dimension formula for the level set $\{x \in (0, 1) : D(x) = \alpha\}$ and
sublevel set $\{x \in (0, 1) : D(x) \le \alpha\}$ of `Real.engelLowerGrowth`. -/
theorem dimH_engelLowerGrowth_eq_and_le (α : ℝ≥0∞) :
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x = α} =
      dimH {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ α} ∧
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ α} =
      (if α < 1 then 0 else if α = ⊤ then 1 else (α - 1) / α) :=
  ⟨(dimH_engelLowerGrowth_eq α).trans (dimH_engelLowerGrowth_le α).symm,
    dimH_engelLowerGrowth_le α⟩

/-! ### 4. Multifractal spectrum of the convergence exponent $\lambda(x)$ -/

private lemma dimH_sep_irrational_eq (P : ℝ → Prop) :
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧ P x} =
      dimH {x ∈ Set.Ioo (0 : ℝ) 1 | P x} := by
  let S_rat : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 | ¬ Irrational x ∧ P x}
  let S_irr : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧ P x}
  have hsplit : {x ∈ Set.Ioo (0 : ℝ) 1 | P x} = S_rat ∪ S_irr := by
    ext x; simp only [S_rat, S_irr, Set.mem_ofPred_eq, Set.mem_union]
    by_cases h : Irrational x <;> tauto
  have hrat : dimH S_rat = 0 := by
    refine Set.Countable.dimH_zero ((Set.countable_range ((↑) : ℚ → ℝ)).mono fun x hx ↦ ?_)
    have hnot : ¬ Irrational x := hx.2.1
    rwa [Irrational, not_not] at hnot
  rw [hsplit, dimH_union, hrat, zero_max]

private lemma inv_lowerGrowth_formula_eq (α : ℝ≥0∞) :
    (if α⁻¹ < 1 then (0 : ℝ≥0∞) else if α⁻¹ = ⊤ then 1 else (α⁻¹ - 1) / α⁻¹) =
      if α ≤ 1 then 1 - α else 0 := by
  rcases le_or_gt α 1 with hle | hgt
  · have hnot_lt : ¬ (α⁻¹ < 1) := not_lt.mpr (ENNReal.one_le_inv.mpr hle)
    rcases eq_or_ne α 0 with rfl | hα0
    · simp
    · have hα_top : α ≠ ⊤ := (hle.trans_lt ENNReal.one_lt_top).ne
      have hinv_top : α⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hα0
      simp only [hnot_lt, hinv_top, hle, ↓reduceIte]
      rw [div_eq_mul_inv, inv_inv, ENNReal.sub_mul (fun _ _ ↦ hα_top),
        ENNReal.inv_mul_cancel hα0 hα_top, one_mul]
  · simp [ENNReal.inv_lt_one.mpr hgt, not_le.mpr hgt]

/-- For every $\alpha \in [0, \infty]$, the level set $\{x \in (0, 1) : \lambda(x) = \alpha\}$ of
the Engel series convergence exponent has Hausdorff dimension $1 - \alpha$ when $0 \le \alpha \le 1$
and $0$ when $1 < \alpha \le \infty$. -/
theorem dimH_engelLevelSet (α : ℝ≥0∞) :
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x = α} =
      if α ≤ 1 then 1 - α else 0 := by
  rw [← dimH_sep_irrational_eq (fun x ↦ engelConvExp x = α)]
  have heq : {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧ engelConvExp x = α} =
      {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧ engelLowerGrowth x = α⁻¹} := by
    ext x; simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hx ↦ and_congr_right fun hirr ↦ ?_
    rw [engelConvExp_eq_inv_engelLowerGrowth_of_irrational hx hirr, inv_eq_iff_eq_inv]
  rw [heq, dimH_sep_irrational_eq (fun x ↦ engelLowerGrowth x = α⁻¹),
    dimH_engelLowerGrowth_eq, inv_lowerGrowth_formula_eq]

/-- For every $\alpha \in [0, \infty]$, the superlevel set
$\{x \in (0, 1) : \lambda(x) \ge \alpha\}$ of the Engel series convergence exponent has Hausdorff
dimension $1 - \alpha$ when $0 \le \alpha \le 1$ and $0$ when $1 < \alpha \le \infty$. -/
theorem dimH_engelSuperlevelSet (α : ℝ≥0∞) :
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 | α ≤ engelConvExp x} =
      if α ≤ 1 then 1 - α else 0 := by
  rw [← dimH_sep_irrational_eq (fun x ↦ α ≤ engelConvExp x)]
  have heq : {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧ α ≤ engelConvExp x} =
      {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧ engelLowerGrowth x ≤ α⁻¹} := by
    ext x; simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hx ↦ and_congr_right fun hirr ↦ ?_
    rw [engelConvExp_eq_inv_engelLowerGrowth_of_irrational hx hirr, ENNReal.le_inv_iff_mul_le,
      ENNReal.le_inv_iff_mul_le, mul_comm]
  rw [heq, dimH_sep_irrational_eq (fun x ↦ engelLowerGrowth x ≤ α⁻¹),
    dimH_engelLowerGrowth_le, inv_lowerGrowth_formula_eq]

/-- Combined multifractal Hausdorff dimension formula for the level set
$\{x \in (0, 1) : \lambda(x) = \alpha\}$ and superlevel set
$\{x \in (0, 1) : \lambda(x) \ge \alpha\}$ of `Real.engelConvExp`. -/
theorem dimH_engelLevelSet_and_superlevelSet (α : ℝ≥0∞) :
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x = α} =
      dimH {x ∈ Set.Ioo (0 : ℝ) 1 | α ≤ engelConvExp x} ∧
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 | α ≤ engelConvExp x} =
      (if α ≤ 1 then 1 - α else 0) :=
  ⟨(dimH_engelLevelSet α).trans (dimH_engelSuperlevelSet α).symm,
    dimH_engelSuperlevelSet α⟩

/-! ### 5. Sub-logarithmic and logarithmic $\Lambda_\phi$ dimension formulas -/

/-- For any sequence $\phi : \mathbb{N} \to \mathbb{R}$ with $0 < \phi(n)$ for all $n \ge 1$ and
$\phi(n) / \log n \to 0$ as $n \to \infty$, the $\phi$-growth level set `Real.engelPhiLevelSet ϕ`
has Hausdorff dimension $0$. -/
theorem dimH_engelPhiLevelSet_of_tendsto_div_log_zero {ϕ : ℕ → ℝ}
    (hϕ_pos : ∀ n ≥ 1, 0 < ϕ n)
    (hϕ : Filter.Tendsto (fun n : ℕ ↦ ϕ n / Real.log (n : ℝ)) Filter.atTop (nhds 0)) :
    dimH (engelPhiLevelSet ϕ) = 0 := by
  refine le_antisymm ?_ zero_le
  have hsub : engelPhiLevelSet ϕ ⊆ {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ 0} := by
    intro x hx
    rw [mem_engelPhiLevelSet_iff] at hx
    refine ⟨hx.1, le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_⟩
    rcases eq_top_or_lt_top z with rfl | hz_top
    · exact le_top
    · set ε : ℝ := z.toReal
      have hε : 0 < ε := ENNReal.toReal_pos hz.ne' hz_top.ne
      rw [← ENNReal.ofReal_toReal hz_top.ne]
      have hlt2 : Filter.liminf
          (fun n : ℕ ↦ ENNReal.ofReal (Real.log (engelDigit n x) / ϕ n)) Filter.atTop <
          ENNReal.ofReal 2 := by
        rw [hx.2, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr one_lt_two
      have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt2
      have hev : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n ∧ ϕ n / Real.log (n : ℝ) < ε / 2 :=
        (Filter.eventually_ge_atTop 2).and (hϕ.eventually (gt_mem_nhds (half_pos hε)))
      have hfreq_le : ∃ᶠ n : ℕ in Filter.atTop,
          ENNReal.ofReal (Real.log (engelDigit n x) / Real.log (n : ℝ)) ≤
            ENNReal.ofReal ε := by
        refine (hfreq.and_eventually hev).mono fun n ⟨hn_lt, hn2, hn_phi⟩ ↦ ?_
        have hϕn : 0 < ϕ n := hϕ_pos n (by omega)
        have hlogn : 0 < Real.log (n : ℝ) :=
          Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hn2)
        have hq_lt : Real.log (engelDigit n x) / ϕ n < 2 := by
          by_contra! hge; exact hn_lt.not_ge (ENNReal.ofReal_le_ofReal hge)
        have hprod_le : (Real.log (engelDigit n x) / ϕ n) * (ϕ n / Real.log (n : ℝ)) ≤ ε := by
          linarith [mul_le_mul hq_lt.le hn_phi.le (div_pos hϕn hlogn).le zero_le_two]
        have hid : (Real.log (engelDigit n x) / ϕ n) * (ϕ n / Real.log (n : ℝ)) =
            Real.log (engelDigit n x) / Real.log (n : ℝ) := by field_simp [hϕn.ne', hlogn.ne']
        exact ENNReal.ofReal_le_ofReal (hid ▸ hprod_le)
      rw [engelLowerGrowth_def]
      exact Filter.liminf_le_of_frequently_le' hfreq_le
  simpa using (dimH_mono hsub).trans_eq (dimH_engelLowerGrowth_le 0)

private lemma liminf_mul_eq_of_tendsto {u c : ℕ → ℝ≥0∞} {c₀ : ℝ≥0∞}
    (hc0 : c₀ ≠ 0) (hc_top : c₀ ≠ ⊤) (hc : Filter.Tendsto c Filter.atTop (nhds c₀)) :
    Filter.liminf (fun n ↦ c n * u n) Filter.atTop = c₀ * Filter.liminf u Filter.atTop := by
  have hsup : Filter.limsup c Filter.atTop = c₀ := hc.limsup_eq
  have hinf : Filter.liminf c Filter.atTop = c₀ := hc.liminf_eq
  refine le_antisymm ?_ ?_
  · simpa [Pi.mul_def, hsup] using
      ENNReal.liminf_mul_le (u := c) (v := u) (f := Filter.atTop)
        (Or.inl (hsup.trans_ne hc0)) (Or.inl (hsup.trans_ne hc_top))
  · simpa [Pi.mul_def, hinf] using ENNReal.le_liminf_mul (u := c) (v := u) (f := Filter.atTop)

/-- When $\phi(n) / \log n \to \vartheta \in (0, \infty)$ as $n \to \infty$, the $\phi$-growth
level set `Real.engelPhiLevelSet ϕ` has Hausdorff dimension $0$ if $\vartheta < 1$ and
$(\vartheta - 1) / \vartheta$ if $\vartheta \ge 1$. -/
theorem dimH_engelPhiLevelSet_of_tendsto_div_log_pos {ϕ : ℕ → ℝ} {ϑ : ℝ}
    (hϑ : 0 < ϑ)
    (hϕ : Filter.Tendsto (fun n : ℕ ↦ ϕ n / Real.log (n : ℝ)) Filter.atTop (nhds ϑ)) :
    dimH (engelPhiLevelSet ϕ) =
      if ϑ < 1 then 0 else ENNReal.ofReal ((ϑ - 1) / ϑ) := by
  set c₀ : ℝ≥0∞ := ENNReal.ofReal ϑ
  have hc0 : c₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hϑ).ne'
  have hc_top : c₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc_tend : Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (ϕ n / Real.log (n : ℝ))) Filter.atTop (nhds c₀) :=
    (ENNReal.continuous_ofReal.tendsto ϑ).comp hϕ
  have hset_eq : engelPhiLevelSet ϕ =
      {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x = c₀} := by
    ext x
    rw [mem_engelPhiLevelSet_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    have hev_prod : ∀ᶠ n : ℕ in Filter.atTop,
        ENNReal.ofReal (Real.log (engelDigit n x) / Real.log (n : ℝ)) =
          ENNReal.ofReal (ϕ n / Real.log (n : ℝ)) *
            ENNReal.ofReal (Real.log (engelDigit n x) / ϕ n) := by
      filter_upwards [Filter.eventually_ge_atTop 2, hϕ.eventually (lt_mem_nhds hϑ)] with n hn2 hq
      have hlogn : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hn2)
      have hϕn : 0 < ϕ n := by
        have := mul_pos hq hlogn; rwa [div_mul_cancel₀ _ hlogn.ne'] at this
      rw [← ENNReal.ofReal_mul hq.le]
      congr 1; field_simp [hϕn.ne', hlogn.ne']
    have hlg : engelLowerGrowth x =
        c₀ * Filter.liminf
          (fun n : ℕ ↦ ENNReal.ofReal (Real.log (engelDigit n x) / ϕ n)) Filter.atTop := by
      rw [engelLowerGrowth_def, Filter.liminf_congr hev_prod,
        liminf_mul_eq_of_tendsto hc0 hc_top hc_tend]
    rw [hlg]
    refine ⟨fun h1 ↦ by rw [h1, mul_one], fun heq ↦ ?_⟩
    exact (ENNReal.mul_right_inj hc0 hc_top).mp (by rwa [mul_one])
  rw [hset_eq, dimH_engelLowerGrowth_eq c₀]
  have hlt_iff : c₀ < 1 ↔ ϑ < 1 := ENNReal.ofReal_lt_one
  simp only [hlt_iff, hc_top, ↓reduceIte]
  split_ifs with hϑ1
  · rfl
  · rw [ENNReal.ofReal_div_of_pos hϑ, ENNReal.ofReal_sub ϑ zero_le_one, ENNReal.ofReal_one]

/-! ### 6. Super-logarithmic $\Lambda_\phi$ Hausdorff dimension formula -/

private lemma limsup_add_div_nat_eq {f g : ℕ → ℝ} {c : ℝ}
    (h : ∀ᶠ n : ℕ in Filter.atTop, f n = c / (n : ℝ) + g n) :
    Filter.limsup (fun n : ℕ ↦ ((f n : ℝ) : EReal)) Filter.atTop =
      Filter.limsup (fun n : ℕ ↦ ((g n : ℝ) : EReal)) Filter.atTop := by
  have hc : Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hle : ∀ {a b : ℕ → ℝ} {d : ℝ},
      (∀ᶠ n : ℕ in Filter.atTop, a n = d / (n : ℝ) + b n) →
      Filter.Tendsto (fun n : ℕ ↦ d / (n : ℝ)) Filter.atTop (nhds 0) →
      Filter.limsup (fun n : ℕ ↦ ((a n : ℝ) : EReal)) Filter.atTop ≤
        Filter.limsup (fun n : ℕ ↦ ((b n : ℝ) : EReal)) Filter.atTop := by
    intro a b d hab hd
    refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
    obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hz
    obtain ⟨r₂, hr₂_gt, hr₂_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hr₁_lt
    have hr_lt : r₁ < r₂ := EReal.coe_lt_coe_iff.mp hr₂_gt
    have hev_b := Filter.eventually_lt_of_limsup_lt hr₁_gt (by isBoundedDefault)
    have hev_d := hd.eventually (gt_mem_nhds (sub_pos.mpr hr_lt))
    refine (Filter.limsup_le_of_le (by isBoundedDefault) ?_).trans hr₂_lt.le
    filter_upwards [hab, hev_b, hev_d] with n hEq hb hd_lt
    have hb_real : b n < r₁ := EReal.coe_lt_coe_iff.mp hb
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  refine le_antisymm (hle (d := c) h hc)
    (hle (d := -c) (h.mono fun n hn ↦ by linarith [neg_div (n : ℝ) c]) ?_)
  simpa [neg_div] using hc.neg

private lemma engelFastGrowthBase_exp_half_mul {ϕ : ℕ → ℝ} (hϕ_pos : ∀ n ≥ 1, 0 < ϕ n) :
    engelFastGrowthBase (fun n ↦ Real.exp ((1 / 2 : ℝ) * ϕ n)) = engelPhiExpBase ϕ := by
  rw [engelFastGrowthBase_def, engelPhiExpBase_def]
  refine congrArg EReal.exp (limsup_add_div_nat_eq (c := Real.log (1 / 2 : ℝ)) ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hϕn : 0 < ϕ n := hϕ_pos n hn
  rw [Real.log_exp, Real.log_mul (by norm_num) hϕn.ne', add_div]

/-- For any positive function $\phi : \mathbb{N} \to \mathbb{R}$ satisfying
$\phi(n) / \log n \to \infty$ as $n \to \infty$, the Hausdorff dimension of
`Real.engelPhiLevelSet ϕ` is at most $(\mathrm{engelPhiExpBase}(\phi))^{-1}$. -/
theorem dimH_engelPhiLevelSet_le_inv_engelPhiExpBase {ϕ : ℕ → ℝ}
    (hϕ_pos : ∀ n ≥ 1, 0 < ϕ n)
    (hϕ_super : Filter.Tendsto (fun n : ℕ ↦ ϕ n / Real.log (n : ℝ))
      Filter.atTop Filter.atTop) :
    dimH (engelPhiLevelSet ϕ) ≤ (engelPhiExpBase ϕ)⁻¹ := by
  let φ : ℕ → ℝ := fun n ↦ Real.exp ((1 / 2 : ℝ) * ϕ n)
  have hϕ_atTop : Filter.Tendsto ϕ Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono' Filter.atTop (by
      filter_upwards [Filter.eventually_ge_atTop 1,
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
        with n hn1 hln using div_le_self (hϕ_pos n hn1).le hln) hϕ_super
  have hφ_atTop : Filter.Tendsto φ Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (hϕ_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have hsub : engelPhiLevelSet ϕ ⊆
      ⋃ N : {N : ℕ // 1 ≤ N}, engelFastGrowthSet φ N.1 := by
    intro x hx
    rw [mem_engelPhiLevelSet_iff] at hx
    have hlt : ENNReal.ofReal (1 / 2 : ℝ) <
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (Real.log (engelDigit n x : ℝ) / ϕ n))
          Filter.atTop := by
      rw [hx.2, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      (Filter.eventually_lt_of_lt_liminf hlt (by isBoundedDefault))
    refine Set.mem_iUnion.mpr ⟨⟨max 1 N₀, le_max_left 1 N₀⟩, hx.1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
    have hϕn : 0 < ϕ n := hϕ_pos n hn1
    have hgt_half : (1 / 2 : ℝ) < Real.log (engelDigit n x : ℝ) / ϕ n := by
      by_contra! hle
      exact (hN₀ n ((le_max_right 1 N₀).trans hn)).not_ge (ENNReal.ofReal_le_ofReal hle)
    have hmul : (1 / 2 : ℝ) * ϕ n < Real.log (engelDigit n x : ℝ) := (lt_div_iff₀ hϕn).mp hgt_half
    have hlog_pos : 0 < Real.log (engelDigit n x : ℝ) := (mul_pos (by norm_num) hϕn).trans hmul
    have hd_pos : (0 : ℝ) < (engelDigit n x : ℝ) :=
      zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg _)).mp hlog_pos)
    exact (Real.exp_le_exp.mpr hmul.le).trans_eq (Real.exp_log hd_pos)
  refine (dimH_mono hsub).trans ((dimH_iUnion _).trans_le (iSup_le fun N ↦ ?_))
  rw [dimH_engelFastGrowthSet_of_tendsto_atTop hφ_atTop N.2,
    engelFastGrowthBase_exp_half_mul hϕ_pos]

/-- For any positive non-decreasing function $\phi : \mathbb{N} \to \mathbb{R}$ satisfying
$\phi(n) / \log n \to \infty$ as $n \to \infty$, the Hausdorff dimension of
`Real.engelPhiLevelSet ϕ` equals $(\mathrm{engelPhiExpBase}(\phi))^{-1}$. -/
theorem dimH_engelPhiLevelSet {ϕ : ℕ → ℝ}
    (hϕ_pos : ∀ n ≥ 1, 0 < ϕ n)
    (hϕ_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → ϕ m ≤ ϕ n)
    (hϕ_super : Filter.Tendsto (fun n : ℕ ↦ ϕ n / Real.log (n : ℝ))
      Filter.atTop Filter.atTop) :
    dimH (engelPhiLevelSet ϕ) = (engelPhiExpBase ϕ)⁻¹ :=
  le_antisymm (dimH_engelPhiLevelSet_le_inv_engelPhiExpBase hϕ_pos hϕ_super)
    (inv_engelPhiExpBase_le_dimH_engelPhiLevelSet hϕ_pos hϕ_mono hϕ_super)

end Papers.arxiv_2104_13006

end

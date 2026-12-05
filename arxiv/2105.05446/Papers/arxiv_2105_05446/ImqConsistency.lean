module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samala Rathan, Deepit Shah, "Construction
   and comparative study of Euler method with adaptive IQ and IMQ-RBFs", arXiv:2105.05446,
   https://arxiv.org/abs/2105.05446, DOI: https://doi.org/10.1007/s40819-022-01423-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05446.LocalTruncationErrors

import Mathlib.Analysis.Calculus.Taylor

/-!
# IMQ-RBF Euler Taylor Expansion and First-Order Consistency (`arXiv:2105.05446`)

This module formalizes the radical/exponential/Taylor remainder helpers, the repaired fifth-order
local truncation error expansion, and first-order $O(h)$ consistency for the adaptive IMQ-RBF
Euler method from Section 3.1 (``) of Samala Rathan and Deepit Shah,
*Construction and comparative study of Euler method with adaptive IQ and IMQ-RBFs*
(`arXiv:2105.05446`, `Adaptive-Euler.tex`):

1. **Radical, exponential, and Taylor remainder helpers**: explicit bounds for $\sqrt{1 + s}$
   (`one_add_pos_of_abs_le`, `sqrt_one_add_ge_half`), $(1 + s)^{-1/2}$, and $e^{-s}$, together with
   uniform Lagrange-remainder estimates on $[a, b]$ and local $C^{n+1}$ IVP neighborhoods
   (`abs_taylor_div_sum_le_of_contDiffOn`, `exists_ivp_nhds_of_contDiffAt`,
   `exists_ivp_nhds_of_contDiffAt_ne_zero`).
2. **IMQ Taylor expansion and first-order consistency (``)**: repaired fifth-order
   expansion `imqTruncTaylorMain`, uniform $O(h^5)$ remainder on $[a, b]$
   (`abs_imqLocalTruncError_sub_taylorMain_le`), pointwise `IsBigO` expansion
   (`imqLocalTruncError_sub_taylorMain_isBigO`), and $O(h)$ consistency under $C^2$ regularity
   (`abs_imqLocalTruncError_le_of_contDiffOn`, `imqLocalTruncError_isBigO_of_contDiffAt`,
   `tendsto_imqLocalTruncError_zero_of_contDiffAt`).

## Main declarations

* `Papers.arxiv_2105_05446.imqTruncTaylorMain`,
  `Papers.arxiv_2105_05446.imqTruncTaylorMain_def`,
  `Papers.arxiv_2105_05446.imqTruncTaylorMain_apply`.
* `Papers.arxiv_2105_05446.abs_imqLocalTruncError_sub_taylorMain_le`,
  `Papers.arxiv_2105_05446.imqLocalTruncError_sub_taylorMain_isBigO`,
  `Papers.arxiv_2105_05446.abs_imqLocalTruncError_le_of_contDiffOn`,
  `Papers.arxiv_2105_05446.imqLocalTruncError_isBigO_of_contDiffAt`,
  `Papers.arxiv_2105_05446.tendsto_imqLocalTruncError_zero_of_contDiffAt`,
  `Papers.arxiv_2105_05446.exp_imq_first_order_sanity`.

## Source correspondence

`Adaptive-Euler.tex`:
* Section 3.1 (``):
  * `` and $O(h)$ consistency: `imqTruncTaylorMain`,
    `abs_imqLocalTruncError_sub_taylorMain_le`, `imqLocalTruncError_sub_taylorMain_isBigO`,
    `abs_imqLocalTruncError_le_of_contDiffOn`, `imqLocalTruncError_isBigO_of_contDiffAt`,
    `tendsto_imqLocalTruncError_zero_of_contDiffAt`.

## Formalization Notes

* Equation `` (line 242): the source prints $+\frac{u_n'}{2}\varepsilon_n^2$ in the
  $h^2$ term and $-\frac{3 u_n'}{8}\varepsilon_n^4$ in the $h^4$ term, whereas the exact Taylor
  expansion has $-\frac{u_n'}{2}\varepsilon_n^2$ and $+\frac{u_n'}{8}\varepsilon_n^4$.
  `Papers.arxiv_2105_05446.imqTruncTaylorMain` adopts the exact signs.
-/

public section

namespace Papers.arxiv_2105_05446

open Filter Asymptotics
open scoped Topology Nat

/-! ### 1. Algebraic Radical, Exponential, and Taylor Remainder Helpers -/

/-- If `0 < d ≤ b` and `|a * b| ≤ c`, then `|a| ≤ c / d`. -/
theorem abs_le_div_of_mul_le {a b c d : ℝ} (hd : 0 < d) (hb : d ≤ b) (hm : |a * b| ≤ c) :
    |a| ≤ c / d := by
  calc |a| ≤ |a| * (b / d) := le_mul_of_one_le_right (abs_nonneg a) ((one_le_div hd).mpr hb)
    _ = |a * b| / d := by rw [abs_mul, abs_of_pos (hd.trans_le hb)]; ring
    _ ≤ c / d := by gcongr

/-- Triangle inequality for `|a - b - c|` given bounds on `|a|`, `|b|`, and `|c|`. -/
theorem abs_sub_sub_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a - b - c| ≤ A + B + C :=
  (abs_sub _ _).trans (by linarith [abs_sub a b])

/-- Positivity of `1 + s` whenever `|s| ≤ 1 / 2`. -/
theorem one_add_pos_of_abs_le {s : ℝ} (hs : |s| ≤ 1 / 2) : 0 < 1 + s := by
  linarith [(abs_le.mp hs).1]

/-- Lower bound `1 / 2 ≤ √(1 + s)` whenever `|s| ≤ 1 / 2`. -/
theorem sqrt_one_add_ge_half {s : ℝ} (hs : |s| ≤ 1 / 2) : 1 / 2 ≤ Real.sqrt (1 + s) :=
  Real.le_sqrt_of_sq_le (by linarith [(abs_le.mp hs).1])

/-- Zero-th order radical remainder bound `|√(1 + s) - 1| ≤ |s|` for `|s| ≤ 1 / 2`. -/
theorem abs_sqrt_one_add_sub_one_le {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |Real.sqrt (1 + s) - 1| ≤ |s| := by
  set r := Real.sqrt (1 + s)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hdiff : (r - 1) * (r + 1) = s := by
    have hsq := Real.sq_sqrt (one_add_pos_of_abs_le hs).le
    linear_combination hsq
  simpa using abs_le_div_of_mul_le one_pos (by linarith : 1 ≤ r + 1) (by rw [hdiff])

/-- First-order Taylor remainder bound for `√(1 + s)` when `|s| ≤ 1 / 2`. -/
theorem abs_sqrt_one_add_sub_taylor1_le {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |Real.sqrt (1 + s) - (1 + s / 2)| ≤ s ^ 2 / 4 := by
  set r := Real.sqrt (1 + s)
  have hr_ge : 1 / 2 ≤ r := sqrt_one_add_ge_half hs
  have hdiff : (r - (1 + s / 2)) * (r + (1 + s / 2)) = -(s ^ 2 / 4) := by
    have hsq := Real.sq_sqrt (one_add_pos_of_abs_le hs).le
    linear_combination hsq
  have hle : |-(s ^ 2 / 4)| ≤ s ^ 2 / 4 := by rw [abs_neg, abs_of_nonneg (by positivity)]
  simpa using abs_le_div_of_mul_le one_pos
    (by linarith [(abs_le.mp hs).1] : 1 ≤ r + (1 + s / 2)) (hdiff ▸ hle)

/-- Second-order Taylor remainder bound for `√(1 + s)` when `|s| ≤ 1 / 2`. -/
theorem abs_sqrt_one_add_sub_taylor2_le {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |Real.sqrt (1 + s) - (1 + s / 2 - s ^ 2 / 8)| ≤ (17 / 128) * |s| ^ 3 := by
  set r := Real.sqrt (1 + s)
  set p := 1 + s / 2 - s ^ 2 / 8
  have hr_ge : 1 / 2 ≤ r := sqrt_one_add_ge_half hs
  have hs_sq : s ^ 2 ≤ 1 / 4 := by
    simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg s) hs 2).trans_eq (by norm_num)
  have hdiff : (r - p) * (r + p) = s ^ 3 / 8 - s ^ 4 / 64 := by
    have hsq := Real.sq_sqrt (one_add_pos_of_abs_le hs).le
    dsimp [p]
    linear_combination hsq
  have hrhs : |s ^ 3 / 8 - s ^ 4 / 64| ≤ (17 / 128) * |s| ^ 3 := by
    calc |s ^ 3 / 8 - s ^ 4 / 64| ≤ |s ^ 3 / 8| + |s ^ 4 / 64| := abs_sub _ _
      _ = |s| ^ 3 * (1 / 8 + |s| / 64) := by simp [abs_div, abs_pow]; ring
      _ ≤ |s| ^ 3 * (1 / 8 + (1 / 2) / 64) := by gcongr
      _ = (17 / 128) * |s| ^ 3 := by ring
  simpa using abs_le_div_of_mul_le one_pos
    (by dsimp [p]; linarith [(abs_le.mp hs).1] : 1 ≤ r + p) (hdiff ▸ hrhs)

/-- Zero-th order reciprocal-radical bound `|(√(1 + s))⁻¹ - 1| ≤ 2 * |s|` for `|s| ≤ 1 / 2`. -/
theorem abs_inv_sqrt_one_add_sub_one_le {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |(Real.sqrt (1 + s))⁻¹ - 1| ≤ 2 * |s| := by
  set r := Real.sqrt (1 + s)
  have hr_ge : 1 / 2 ≤ r := sqrt_one_add_ge_half hs
  have hmul : (r⁻¹ - 1) * r = 1 - r := by field_simp [(by linarith : r ≠ 0)]
  have hle : |1 - r| ≤ |s| := by rw [abs_sub_comm]; exact abs_sqrt_one_add_sub_one_le hs
  simpa [div_eq_mul_inv, mul_comm] using abs_le_div_of_mul_le (by norm_num) hr_ge (hmul ▸ hle)

/-- First-order Taylor remainder bound for `(√(1 + s))⁻¹` when `|s| ≤ 1 / 2`. -/
theorem abs_inv_sqrt_one_add_sub_taylor1_le {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |(Real.sqrt (1 + s))⁻¹ - (1 - s / 2)| ≤ (7 / 4) * s ^ 2 := by
  set r := Real.sqrt (1 + s)
  set q := 1 - s / 2
  have hr_ge : 1 / 2 ≤ r := sqrt_one_add_ge_half hs
  have h1 : 1 ≤ 1 + q * r := by dsimp [q]; nlinarith [(abs_le.mp hs).2]
  have hden : 1 / 2 ≤ r * (1 + q * r) := by nlinarith
  have hmul : (r⁻¹ - q) * (r * (1 + q * r)) = 3 * s ^ 2 / 4 - s ^ 3 / 4 := by
    have hsq := Real.sq_sqrt (one_add_pos_of_abs_le hs).le
    have hring : (r⁻¹ - q) * (r * (1 + q * r)) = 1 - q ^ 2 * r ^ 2 := by
      field_simp [(by linarith : r ≠ 0)]
      ring
    rw [hring, hsq]
    dsimp [q]
    ring
  have hrhs : |3 * s ^ 2 / 4 - s ^ 3 / 4| ≤ (7 / 8) * s ^ 2 := by
    calc |3 * s ^ 2 / 4 - s ^ 3 / 4| ≤ |3 * s ^ 2 / 4| + |s ^ 3 / 4| := abs_sub _ _
      _ = |s| ^ 2 * (3 / 4 + |s| / 4) := by
          rw [abs_div, abs_div, abs_mul, abs_pow, abs_pow,
            abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          ring
      _ ≤ |s| ^ 2 * (3 / 4 + (1 / 2) / 4) := by gcongr
      _ = (7 / 8) * s ^ 2 := by rw [sq_abs]; ring
  simpa using (abs_le_div_of_mul_le (by norm_num : (0 : ℝ) < 1 / 2) hden (hmul ▸ hrhs)).trans_eq
    (by ring)

/-- Second-order Taylor remainder bound for `(√(1 + s))⁻¹` when `|s| ≤ 1 / 2`. -/
theorem abs_inv_sqrt_one_add_sub_taylor2_le {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |(Real.sqrt (1 + s))⁻¹ - (1 - s / 2 + 3 * s ^ 2 / 8)| ≤ 2 * |s| ^ 3 := by
  set r := Real.sqrt (1 + s)
  set q := 1 - s / 2 + 3 * s ^ 2 / 8
  have hr_ge : 1 / 2 ≤ r := sqrt_one_add_ge_half hs
  have hq_ge : 3 / 4 ≤ q := by dsimp [q]; nlinarith [(abs_le.mp hs).2, sq_nonneg s]
  have h1 : 1 ≤ 1 + q * r := by nlinarith
  have hden : 1 / 2 ≤ r * (1 + q * r) := by nlinarith
  have hmul : (r⁻¹ - q) * (r * (1 + q * r)) =
      -5 * s ^ 3 / 8 + 15 * s ^ 4 / 64 - 9 * s ^ 5 / 64 := by
    have hsq := Real.sq_sqrt (one_add_pos_of_abs_le hs).le
    have hring : (r⁻¹ - q) * (r * (1 + q * r)) = 1 - q ^ 2 * r ^ 2 := by
      field_simp [(by linarith : r ≠ 0)]
      ring
    rw [hring, hsq]
    dsimp [q]
    ring
  have hrhs : |-5 * s ^ 3 / 8 + 15 * s ^ 4 / 64 - 9 * s ^ 5 / 64| ≤ |s| ^ 3 := by
    calc |-5 * s ^ 3 / 8 + 15 * s ^ 4 / 64 - 9 * s ^ 5 / 64|
        ≤ (|-5 * s ^ 3 / 8| + |15 * s ^ 4 / 64|) + |9 * s ^ 5 / 64| :=
          (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ = |s| ^ 3 * (5 / 8 + 15 / 64 * |s| + 9 / 64 * |s| ^ 2) := by
          simp only [abs_div, abs_mul, abs_pow, abs_neg]
          norm_num
          rw [← sq_abs s]
          ring
      _ ≤ |s| ^ 3 * (5 / 8 + 15 / 64 * (1 / 2) + 9 / 64 * (1 / 2) ^ 2) := by gcongr
      _ ≤ |s| ^ 3 * 1 := by gcongr; norm_num
      _ = |s| ^ 3 := mul_one _
  simpa using (abs_le_div_of_mul_le (by norm_num : (0 : ℝ) < 1 / 2) hden (hmul ▸ hrhs)).trans_eq
    (by ring)

/-- First-order Taylor remainder bound `|exp (-s) - (1 - s)| ≤ s ^ 2` when `|s| ≤ 1 / 2`. -/
theorem abs_exp_neg_sub_one_sub_le {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |Real.exp (-s) - (1 - s)| ≤ s ^ 2 := by
  have hexp := Real.abs_exp_sub_one_sub_id_le (by rw [abs_neg]; linarith : |-s| ≤ 1)
  have heq : Real.exp (-s) - (1 - s) = Real.exp (-s) - 1 - (-s) := by ring
  rw [heq]
  simpa using hexp

/-- Uniform bound on `|iteratedDerivWithin n u [a, b] y|` over `[a, b]` for $u \in C^n([a, b])$.
-/
theorem exists_bound_iteratedDerivWithin_Icc {u : ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (hab : a < b) (hu : ContDiffOn ℝ n u (Set.Icc a b)) :
    ∃ M ≥ 0, ∀ y ∈ Set.Icc a b, |iteratedDerivWithin n u (Set.Icc a b) y| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab))
  exact ⟨max M 0, le_max_right _ _, fun y hy ↦ by
    simpa [Real.norm_eq_abs] using (hM y hy).trans (le_max_left M 0)⟩

/-- Uniform Lagrange-remainder bound for the difference quotient of $u(t + h)$ minus its order-$n$
Taylor polynomial on $[a, b]$ when $u \in C^{n+1}([a, b])$. -/
theorem abs_taylor_div_sum_le_of_contDiffOn {u : ℝ → ℝ} {a b : ℝ} (n : ℕ)
    (hab : a < b) (hu : ContDiffOn ℝ (n + 1) u (Set.Icc a b)) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ h : ℝ, t + h ∈ Set.Icc a b → h ≠ 0 →
      |(u (t + h) - ∑ k ∈ Finset.range (n + 1),
        (k ! : ℝ)⁻¹ * iteratedDerivWithin k u (Set.Icc a b) t * h ^ k) / h| ≤
        C * |h| ^ n := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_iteratedDerivWithin_Icc hab hu
  refine ⟨M / ((n + 1)! : ℝ), by positivity, fun t ht h hth hh ↦ ?_⟩
  have ht_ne : t ≠ t + h := fun heq ↦ hh (by linarith)
  set s := Set.uIcc t (t + h)
  have hs_sub : s ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht hth
  obtain ⟨c, hc_mem, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := n) ht_ne (hu.mono hs_sub)
  have hc_Ioo : c ∈ Set.Ioo a b :=
    ⟨(le_min ht.1 hth.1).trans_lt hc_mem.1, hc_mem.2.trans_le (max_le ht.2 hth.2)⟩
  have hc_eq : iteratedDeriv (n + 1) u c = iteratedDerivWithin (n + 1) u (Set.Icc a b) c :=
    (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      ((hu c (Set.Ioo_subset_Icc_self hc_Ioo)).contDiffAt (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2))
      (Set.Ioo_subset_Icc_self hc_Ioo)).symm
  have hpoly : taylorWithinEval u n s t (t + h) = ∑ k ∈ Finset.range (n + 1),
      (k ! : ℝ)⁻¹ * iteratedDerivWithin k u (Set.Icc a b) t * h ^ k := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hsub : iteratedDerivWithin k u s t = iteratedDerivWithin k u (Set.Icc a b) t := by
      simp only [iteratedDerivWithin]
      rw [iteratedFDerivWithin_subset hs_sub (uniqueDiffOn_uIcc ht_ne)
        (uniqueDiffOn_Icc hab) (hu.of_le (by exact_mod_cast hk_le)) Set.left_mem_uIcc]
    rw [hsub, add_sub_cancel_left, smul_eq_mul]
    ring
  rw [hpoly, add_sub_cancel_left] at hrem
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hh), hrem, hc_eq, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  have hMc := hM c (Set.Ioo_subset_Icc_self hc_Ioo)
  calc |iteratedDerivWithin (n + 1) u (Set.Icc a b) c| * |h| ^ (n + 1) / ((n + 1)! : ℝ)
      ≤ M * |h| ^ (n + 1) / ((n + 1)! : ℝ) := by gcongr
    _ = M / ((n + 1)! : ℝ) * |h| ^ n * |h| := by ring

/-- Extract a symmetric closed neighborhood `[t - δ, t + δ]` on which $u \in C^{n+1}$ solves
$u' = \mathrm{deriv}\ u$ and `iteratedDerivWithin k u` agrees with `iteratedDeriv k u t` for
$k \le n + 1$. -/
theorem exists_ivp_nhds_of_contDiffAt {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} (n : ℕ)
    (hu : ContDiffAt ℝ (n + 1) u t) (hderiv : HasDerivAt u (f t (u t)) t) :
    ∃ δ > 0, ContDiffOn ℝ (n + 1) u (Set.Icc (t - δ) (t + δ)) ∧
      IsIvpSolutionOn (fun s _ ↦ deriv u s) (t - δ) (t + δ) (u (t - δ)) u ∧
      deriv u t = f t (u t) ∧
      ∀ k ≤ n + 1,
        iteratedDerivWithin k u (Set.Icc (t - δ) (t + δ)) t = iteratedDeriv k u t := by
  obtain ⟨U, hU_nhds, huU⟩ := hu.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let δ := r / 2
  have hδ_eq : δ = r / 2 := rfl
  have hball : ∀ y ∈ Set.Icc (t - δ) (t + δ), y ∈ Metric.ball t r := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, hr_pos, hδ_eq], by linarith [hy.2, hr_pos, hδ_eq]⟩
  have hab : t - δ < t + δ := by linarith
  refine ⟨δ, by positivity, huU.mono fun y hy ↦ hr_sub (hball y hy),
    isIvpSolutionOn_iff.mpr ⟨rfl, fun y hy ↦ ?_⟩, hderiv.deriv,
    fun k hk ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hu.of_le (by exact_mod_cast hk)) ⟨by linarith, by linarith⟩⟩
  have hc := (huU y (hr_sub (hball y hy))).contDiffAt
    (mem_of_superset (Metric.isOpen_ball.mem_nhds (hball y hy)) hr_sub)
  exact ((hc.of_le (by norm_num)).differentiableAt_one.hasDerivAt).hasDerivWithinAt

/-- Refine `exists_ivp_nhds_of_contDiffAt` when $u(t) \ne 0$ to also guarantee
$|u(t)| / 2 \le |u(y)|$ across $[t - \delta, t + \delta]$. -/
theorem exists_ivp_nhds_of_contDiffAt_ne_zero {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} (n : ℕ)
    (hu : ContDiffAt ℝ (n + 1) u t) (hderiv : HasDerivAt u (f t (u t)) t) (hu0 : u t ≠ 0) :
    ∃ δ > 0, ContDiffOn ℝ (n + 1) u (Set.Icc (t - δ) (t + δ)) ∧
      IsIvpSolutionOn (fun s _ ↦ deriv u s) (t - δ) (t + δ) (u (t - δ)) u ∧
      (∀ y ∈ Set.Icc (t - δ) (t + δ), |u t| / 2 ≤ |u y|) ∧ deriv u t = f t (u t) ∧
      ∀ k ≤ n + 1,
        iteratedDerivWithin k u (Set.Icc (t - δ) (t + δ)) t = iteratedDeriv k u t := by
  obtain ⟨δ₀, hδ₀, hu_on, hsol, hdrv, hiter⟩ := exists_ivp_nhds_of_contDiffAt n hu hderiv
  have hlt : |u t| / 2 < |u t| := half_lt_self (abs_pos.mpr hu0)
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (hu.continuousAt.abs.eventually (lt_mem_nhds hlt))
  let δ := min δ₀ (r / 2)
  have hδ1 : δ ≤ δ₀ := min_le_left _ _
  have hδ2 : δ ≤ r / 2 := min_le_right _ _
  have hsub : Set.Icc (t - δ) (t + δ) ⊆ Set.Icc (t - δ₀) (t + δ₀) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hab : t - δ < t + δ := by linarith [lt_min hδ₀ (by positivity : 0 < r / 2)]
  refine ⟨δ, lt_min hδ₀ (by positivity), hu_on.mono hsub,
    isIvpSolutionOn_iff.mpr ⟨rfl, fun y hy ↦ (hsol.hasDerivWithinAt (hsub hy)).mono hsub⟩,
    fun y hy ↦ (hr_sub ?_).le, hdrv,
    fun k hk ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hu.of_le (by exact_mod_cast hk)) ⟨by linarith, by linarith⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Convert a punctured-neighborhood power bound `|g h| ≤ C * |h| ^ k` into `IsBigO` along
`𝓝[≠] 0`. -/
theorem isBigO_nhdsWithin_ne_zero_of_bound {g : ℝ → ℝ} {k : ℕ}
    (hbound : ∃ C ≥ 0, ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| ≤ δ → |g h| ≤ C * |h| ^ k) :
    g =O[𝓝[≠] 0] (fun h ↦ h ^ k) := by
  obtain ⟨C, -, δ, hδ, hle⟩ := hbound
  refine IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) hδ)] with h hne hh
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hh
  simpa [Real.norm_eq_abs, abs_pow] using hle h hne hh

/-- From `Tendsto epsSq (𝓝[≠] 0) (𝓝 L)`, obtain a uniform bound `|epsSq h| ≤ E` and smallness
`|epsSq h * h ^ 2| ≤ 1 / 2` on a punctured neighborhood of `0`. -/
theorem eventually_small_and_bounded_of_tendsto {epsSq : ℝ → ℝ} {L : ℝ}
    (htend : Tendsto epsSq (𝓝[≠] 0) (𝓝 L)) :
    ∃ E ≥ 0, ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| ≤ δ →
      |epsSq h| ≤ E ∧ |epsSq h * h ^ 2| ≤ 1 / 2 := by
  have hev : ∀ᶠ h in 𝓝[≠] 0, |epsSq h| ≤ |L| + 1 := by
    refine (htend.eventually (Metric.closedBall_mem_nhds L zero_lt_one)).mono fun h hh ↦ ?_
    rw [Real.dist_eq] at hh
    calc |epsSq h| = |L + (epsSq h - L)| := by ring_nf
      _ ≤ |L| + |epsSq h - L| := abs_add_le _ _
      _ ≤ |L| + 1 := by gcongr
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hev
  let E := |L| + 1
  have hE0 : 0 ≤ E := by positivity
  let δ := min (r / 2) (1 / (2 * (E + 1)))
  have hδ1 : δ ≤ r / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / (2 * (E + 1)) := min_le_right _ _
  refine ⟨E, hE0, δ, lt_min (by positivity) (by positivity), fun h hne hh ↦ ?_⟩
  have hball : h ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    linarith
  have hh_sq : h ^ 2 ≤ (1 / (2 * (E + 1))) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg h) (hh.trans hδ2) 2
  have hprod : |epsSq h * h ^ 2| ≤ 1 / 2 := by
    rw [abs_mul, abs_pow, sq_abs]
    calc |epsSq h| * h ^ 2 ≤ E * (1 / (2 * (E + 1))) ^ 2 :=
          mul_le_mul (hr hball hne) hh_sq (sq_nonneg h) hE0
      _ ≤ (E + 1) * (1 / (2 * (E + 1))) ^ 2 := by gcongr; linarith
      _ = 1 / (4 * (E + 1)) := by field_simp [(by linarith : E + 1 ≠ 0)]; ring
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact ⟨hr hball hne, hprod⟩

/-- Expansion of the degree-1 Taylor sum over `Finset.range 2` when `derivWithin u s t = u1`. -/
theorem taylor_sum_range_2 {u : ℝ → ℝ} {s : Set ℝ} {t h u1 : ℝ}
    (hu1 : derivWithin u s t = u1) :
    (∑ k ∈ Finset.range 2, (k ! : ℝ)⁻¹ * iteratedDerivWithin k u s t * h ^ k) =
      u t + h * u1 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [iteratedDerivWithin_zero, iteratedDerivWithin_one, hu1]
  norm_num [Nat.factorial]
  ring

/-- Expansion of the degree-2 Taylor sum over `Finset.range 3` when `derivWithin u s t = u1`. -/
theorem taylor_sum_range_3 {u : ℝ → ℝ} {s : Set ℝ} {t h u1 : ℝ}
    (hu1 : derivWithin u s t = u1) :
    (∑ k ∈ Finset.range 3, (k ! : ℝ)⁻¹ * iteratedDerivWithin k u s t * h ^ k) =
      u t + h * u1 + h ^ 2 * iteratedDerivWithin 2 u s t / 2 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [iteratedDerivWithin_zero, iteratedDerivWithin_one, hu1]
  norm_num [Nat.factorial]
  ring

/-- Expansion of the degree-3 Taylor sum over `Finset.range 4` when `derivWithin u s t = u1`. -/
theorem taylor_sum_range_4 {u : ℝ → ℝ} {s : Set ℝ} {t h u1 : ℝ}
    (hu1 : derivWithin u s t = u1) :
    (∑ k ∈ Finset.range 4, (k ! : ℝ)⁻¹ * iteratedDerivWithin k u s t * h ^ k) =
      u t + h * u1 + h ^ 2 * iteratedDerivWithin 2 u s t / 2 +
        h ^ 3 * iteratedDerivWithin 3 u s t / 6 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [iteratedDerivWithin_zero, iteratedDerivWithin_one, hu1]
  norm_num [Nat.factorial]
  ring

/-- Expansion of the degree-5 Taylor sum over `Finset.range 6` when `derivWithin u s t = u1`. -/
theorem taylor_sum_range_6 {u : ℝ → ℝ} {s : Set ℝ} {t h u1 : ℝ}
    (hu1 : derivWithin u s t = u1) :
    (∑ k ∈ Finset.range 6, (k ! : ℝ)⁻¹ * iteratedDerivWithin k u s t * h ^ k) =
      u t + h * u1 + h ^ 2 * iteratedDerivWithin 2 u s t / 2 +
        h ^ 3 * iteratedDerivWithin 3 u s t / 6 +
        h ^ 4 * iteratedDerivWithin 4 u s t / 24 +
        h ^ 5 * iteratedDerivWithin 5 u s t / 120 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [iteratedDerivWithin_zero, iteratedDerivWithin_one, hu1]
  norm_num [Nat.factorial]
  ring

/-- Uniform $O(h^2)$ second-order Taylor remainder bound for an IVP solution $u \in C^3([a, b])$.
-/
theorem exists_taylor2_div_bound_on {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {a b u₀ : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b)) (hsol : IsIvpSolutionOn f a b u₀ u) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ h : ℝ, t + h ∈ Set.Icc a b → h ≠ 0 →
      |(u (t + h) - (u t + h * f t (u t) +
        h ^ 2 * iteratedDerivWithin 2 u (Set.Icc a b) t / 2)) / h| ≤ C * |h| ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := abs_taylor_div_sum_le_of_contDiffOn 2 hab hu
  exact ⟨C, hC0, fun t ht h hth hh ↦ by
    simpa [taylor_sum_range_3 (hsol.derivWithin_eq hab ht)] using hC t ht h hth hh⟩

/-- Split square-root representation of `imqLocalTruncError` whenever `|epsSq * h ^ 2| ≤ 1 / 2`.
-/
theorem imqLocalTruncError_split_eq (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (epsSq h t : ℝ)
    (hs : |epsSq * h ^ 2| ≤ 1 / 2) :
    imqLocalTruncError u f epsSq h t =
      (u (t + h) - (Real.sqrt (1 + epsSq * h ^ 2) * h * f t (u t) +
        u t * (Real.sqrt (1 + epsSq * h ^ 2))⁻¹)) / h := by
  rw [imqLocalTruncError_apply, imqEulerStep_eq_add_sqrt f (one_add_pos_of_abs_le hs) t (u t)]
  simp only [div_eq_mul_inv]

/-! ### 2. Exact $O(h^5)$ Taylor Expansion and First-Order Consistency of IMQ-RBF Euler -/

/-- Repaired fifth-order Taylor main part of the IMQ-RBF Euler local truncation error at step
size $h$ and squared shape parameter $\varepsilon^2$ (``):
$h(u''/2 + u\varepsilon^2/2) + h^2(u'''/6 - u'\varepsilon^2/2) +
h^3(u^{(4)}/24 - 3 u \varepsilon^4 / 8) + h^4(u^{(5)}/120 + u' \varepsilon^4 / 8)$. -/
noncomputable def imqTruncTaylorMain (u u' u'' u''' u4 u5 epsSq h : ℝ) : ℝ :=
  h * (u'' / 2 + u * epsSq / 2) + h ^ 2 * (u''' / 6 - u' * epsSq / 2) +
    h ^ 3 * (u4 / 24 - 3 * u * epsSq ^ 2 / 8) + h ^ 4 * (u5 / 120 + u' * epsSq ^ 2 / 8)

/-- Definitional unfolding of `imqTruncTaylorMain`. -/
theorem imqTruncTaylorMain_def (u u' u'' u''' u4 u5 epsSq h : ℝ) :
    imqTruncTaylorMain u u' u'' u''' u4 u5 epsSq h =
      h * (u'' / 2 + u * epsSq / 2) + h ^ 2 * (u''' / 6 - u' * epsSq / 2) +
        h ^ 3 * (u4 / 24 - 3 * u * epsSq ^ 2 / 8) +
        h ^ 4 * (u5 / 120 + u' * epsSq ^ 2 / 8) := by rfl

/-- Evaluation formula for `imqTruncTaylorMain`. -/
@[simp, grind =]
theorem imqTruncTaylorMain_apply (u u' u'' u''' u4 u5 epsSq h : ℝ) :
    imqTruncTaylorMain u u' u'' u''' u4 u5 epsSq h =
      h * (u'' / 2 + u * epsSq / 2) + h ^ 2 * (u''' / 6 - u' * epsSq / 2) +
        h ^ 3 * (u4 / 24 - 3 * u * epsSq ^ 2 / 8) +
        h ^ 4 * (u5 / 120 + u' * epsSq ^ 2 / 8) := by rfl

private lemma imq_split_ident_5 {uH u0 u1 u2 u3 u4 u5 e h r invr : ℝ} (hh : h ≠ 0) :
    (uH - (r * h * u1 + u0 * invr)) / h - imqTruncTaylorMain u0 u1 u2 u3 u4 u5 e h =
      (uH - (u0 + h * u1 + h ^ 2 * u2 / 2 + h ^ 3 * u3 / 6 + h ^ 4 * u4 / 24 +
        h ^ 5 * u5 / 120)) / h -
        u1 * (r - (1 + (e * h ^ 2) / 2 - (e * h ^ 2) ^ 2 / 8)) -
        (u0 / h) * (invr - (1 - (e * h ^ 2) / 2 + 3 * (e * h ^ 2) ^ 2 / 8)) := by
  rw [imqTruncTaylorMain_apply]
  field_simp [hh]
  ring

/-- Uniform $O(h^5)$ remainder estimate for `imqLocalTruncError` relative to `imqTruncTaylorMain`
on `[a, b]` when $u \in C^6([a, b])$ solves the IVP $u' = f(t, u)$ (``, repaired).
-/
theorem abs_imqLocalTruncError_sub_taylorMain_le
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {a b u₀ : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 6 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (E : ℝ) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ epsSq h : ℝ,
      t + h ∈ Set.Icc a b → h ≠ 0 → |epsSq| ≤ E → |epsSq * h ^ 2| ≤ 1 / 2 →
        |imqLocalTruncError u f epsSq h t -
          imqTruncTaylorMain (u t) (f t (u t))
            (iteratedDerivWithin 2 u (Set.Icc a b) t)
            (iteratedDerivWithin 3 u (Set.Icc a b) t)
            (iteratedDerivWithin 4 u (Set.Icc a b) t)
            (iteratedDerivWithin 5 u (Set.Icc a b) t) epsSq h| ≤ C * |h| ^ 5 := by
  obtain ⟨C₆, hC₆0, hC₆⟩ := abs_taylor_div_sum_le_of_contDiffOn 5 hab hu
  obtain ⟨M₀, hM₀0, hM₀⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 0) (hu.of_le (by norm_num))
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 1) (hu.of_le (by norm_num))
  let E' := max E 0
  have hE'0 : 0 ≤ E' := le_max_right _ _
  refine ⟨C₆ + M₁ * (17 / 128) * E' ^ 3 * (b - a) + 2 * M₀ * E' ^ 3, by positivity, ?_⟩
  intro t ht epsSq h hth hh hE hs
  rw [imqLocalTruncError_split_eq u f epsSq h t hs, imq_split_ident_5 hh]
  have h1 : |(u (t + h) - (u t + h * f t (u t) +
      h ^ 2 * iteratedDerivWithin 2 u (Set.Icc a b) t / 2 +
      h ^ 3 * iteratedDerivWithin 3 u (Set.Icc a b) t / 6 +
      h ^ 4 * iteratedDerivWithin 4 u (Set.Icc a b) t / 24 +
      h ^ 5 * iteratedDerivWithin 5 u (Set.Icc a b) t / 120)) / h| ≤ C₆ * |h| ^ 5 := by
    simpa [taylor_sum_range_6 (hsol.derivWithin_eq hab ht)] using hC₆ t ht h hth hh
  have h_u0 : |u t| ≤ M₀ := by simpa [iteratedDerivWithin_zero] using hM₀ t ht
  have h_u1 : |f t (u t)| ≤ M₁ := by
    simpa [iteratedDerivWithin_one, hsol.derivWithin_eq hab ht] using hM₁ t ht
  have hE' : |epsSq| ≤ E' := hE.trans (le_max_left _ _)
  have h_h : |h| ≤ b - a := abs_le.mpr ⟨by linarith [ht.2, hth.1], by linarith [ht.1, hth.2]⟩
  have h2 : |f t (u t) * (Real.sqrt (1 + epsSq * h ^ 2) -
      (1 + epsSq * h ^ 2 / 2 - (epsSq * h ^ 2) ^ 2 / 8))| ≤
      M₁ * (17 / 128) * E' ^ 3 * (b - a) * |h| ^ 5 := by
    rw [abs_mul]
    calc |f t (u t)| * |Real.sqrt (1 + epsSq * h ^ 2) -
          (1 + epsSq * h ^ 2 / 2 - (epsSq * h ^ 2) ^ 2 / 8)|
        ≤ M₁ * ((17 / 128) * |epsSq * h ^ 2| ^ 3) :=
          mul_le_mul h_u1 (abs_sqrt_one_add_sub_taylor2_le hs) (abs_nonneg _) hM₁0
      _ = M₁ * (17 / 128) * |epsSq| ^ 3 * |h| * |h| ^ 5 := by
          rw [abs_mul, abs_pow, mul_pow]
          ring
      _ ≤ M₁ * (17 / 128) * E' ^ 3 * (b - a) * |h| ^ 5 := by gcongr
  have h3 : |(u t / h) * ((Real.sqrt (1 + epsSq * h ^ 2))⁻¹ -
      (1 - epsSq * h ^ 2 / 2 + 3 * (epsSq * h ^ 2) ^ 2 / 8))| ≤
      2 * M₀ * E' ^ 3 * |h| ^ 5 := by
    rw [abs_mul, abs_div]
    have hne : |h| ≠ 0 := abs_ne_zero.mpr hh
    calc (|u t| / |h|) * |(Real.sqrt (1 + epsSq * h ^ 2))⁻¹ -
          (1 - epsSq * h ^ 2 / 2 + 3 * (epsSq * h ^ 2) ^ 2 / 8)|
        ≤ (M₀ / |h|) * (2 * |epsSq * h ^ 2| ^ 3) :=
          mul_le_mul (by gcongr) (abs_inv_sqrt_one_add_sub_taylor2_le hs) (abs_nonneg _)
            (div_nonneg hM₀0 (abs_nonneg _))
      _ = 2 * M₀ * |epsSq| ^ 3 * |h| ^ 5 := by
          rw [abs_mul, abs_pow, mul_pow]
          field_simp [hne]
      _ ≤ 2 * M₀ * E' ^ 3 * |h| ^ 5 := by gcongr
  exact (abs_sub_sub_le h1 h2 h3).trans_eq (by ring)

/-- Pointwise asymptotic $O(h^5)$ Taylor expansion of `imqLocalTruncError` as $h \to 0$ when
$u$ is $C^6$ at $t$ and $u'(t) = f(t, u(t))$ (``, repaired). -/
theorem imqLocalTruncError_sub_taylorMain_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} (epsSq : ℝ)
    (hu : ContDiffAt ℝ 6 u t) (hderiv : HasDerivAt u (f t (u t)) t) :
    (fun h ↦ imqLocalTruncError u f epsSq h t -
      imqTruncTaylorMain (u t) (f t (u t)) (iteratedDeriv 2 u t)
        (iteratedDeriv 3 u t) (iteratedDeriv 4 u t) (iteratedDeriv 5 u t) epsSq h)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 5) := by
  obtain ⟨δ, hδ, hu_on, hsol, hdrv, hiter⟩ := exists_ivp_nhds_of_contDiffAt 5 hu hderiv
  obtain ⟨C, hC0, hC⟩ := abs_imqLocalTruncError_sub_taylorMain_le (by linarith) hu_on hsol |epsSq|
  obtain ⟨_, _, δ₁, hδ₁, heps⟩ := eventually_small_and_bounded_of_tendsto
    (epsSq := fun _ ↦ epsSq) (L := epsSq) tendsto_const_nhds
  refine isBigO_nhdsWithin_ne_zero_of_bound ⟨C, hC0, min δ δ₁, lt_min hδ hδ₁, fun h hne hh ↦ ?_⟩
  have hh0 := abs_le.mp (hh.trans (min_le_left _ _))
  have h1 := hC t ⟨by linarith, by linarith⟩ epsSq h ⟨by linarith, by linarith⟩ hne le_rfl
    (heps h hne (hh.trans (min_le_right _ _))).2
  simpa only [imqLocalTruncError_apply, imqEulerStep_apply, hdrv,
    hiter 2 (by omega), hiter 3 (by omega), hiter 4 (by omega), hiter 5 (by omega)] using h1

private lemma imq_split_ident_1 {uH u0 u1 h r invr : ℝ} (hh : h ≠ 0) :
    (uH - (r * h * u1 + u0 * invr)) / h =
      (uH - (u0 + h * u1)) / h - u1 * (r - 1) - (u0 / h) * (invr - 1) := by
  field_simp [hh]
  ring

/-- Uniform first-order consistency on `[a, b]`: if $u \in C^2([a, b])$ solves the IVP
$u' = f(t, u)$, then `imqLocalTruncError` is $O(h)$ uniformly for all bounded shape parameters
$\lvert \varepsilon^2 \rvert \le E$ (Section 3.1). -/
theorem abs_imqLocalTruncError_le_of_contDiffOn
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {a b u₀ : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 2 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (E : ℝ) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ epsSq h : ℝ,
      t + h ∈ Set.Icc a b → h ≠ 0 → |epsSq| ≤ E → |epsSq * h ^ 2| ≤ 1 / 2 →
        |imqLocalTruncError u f epsSq h t| ≤ C * |h| := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := abs_taylor_div_sum_le_of_contDiffOn 1 hab hu
  obtain ⟨M₀, hM₀0, hM₀⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 0) (hu.of_le (by norm_num))
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 1) (hu.of_le (by norm_num))
  let E' := max E 0
  have hE'0 : 0 ≤ E' := le_max_right _ _
  refine ⟨C₂ + M₁ * E' * (b - a) + 2 * M₀ * E', by positivity, fun t ht epsSq h hth hh hE hs ↦ ?_⟩
  rw [imqLocalTruncError_split_eq u f epsSq h t hs, imq_split_ident_1 hh]
  have h1 : |(u (t + h) - (u t + h * f t (u t))) / h| ≤ C₂ * |h| := by
    simpa [taylor_sum_range_2 (hsol.derivWithin_eq hab ht)] using hC₂ t ht h hth hh
  have h_u0 : |u t| ≤ M₀ := by simpa [iteratedDerivWithin_zero] using hM₀ t ht
  have h_u1 : |f t (u t)| ≤ M₁ := by
    simpa [iteratedDerivWithin_one, hsol.derivWithin_eq hab ht] using hM₁ t ht
  have hE' : |epsSq| ≤ E' := hE.trans (le_max_left _ _)
  have h_h : |h| ≤ b - a := abs_le.mpr ⟨by linarith [ht.2, hth.1], by linarith [ht.1, hth.2]⟩
  have h2 : |f t (u t) * (Real.sqrt (1 + epsSq * h ^ 2) - 1)| ≤ M₁ * E' * (b - a) * |h| := by
    rw [abs_mul]
    calc |f t (u t)| * |Real.sqrt (1 + epsSq * h ^ 2) - 1|
        ≤ M₁ * |epsSq * h ^ 2| :=
          mul_le_mul h_u1 (abs_sqrt_one_add_sub_one_le hs) (abs_nonneg _) hM₁0
      _ = M₁ * |epsSq| * |h| * |h| := by rw [abs_mul, abs_pow]; ring
      _ ≤ M₁ * E' * (b - a) * |h| := by gcongr
  have h3 : |(u t / h) * ((Real.sqrt (1 + epsSq * h ^ 2))⁻¹ - 1)| ≤ 2 * M₀ * E' * |h| := by
    rw [abs_mul, abs_div]
    have hne : |h| ≠ 0 := abs_ne_zero.mpr hh
    calc (|u t| / |h|) * |(Real.sqrt (1 + epsSq * h ^ 2))⁻¹ - 1|
        ≤ (M₀ / |h|) * (2 * |epsSq * h ^ 2|) :=
          mul_le_mul (by gcongr) (abs_inv_sqrt_one_add_sub_one_le hs) (abs_nonneg _)
            (div_nonneg hM₀0 (abs_nonneg _))
      _ = 2 * M₀ * |epsSq| * |h| := by rw [abs_mul, abs_pow]; field_simp [hne]
      _ ≤ 2 * M₀ * E' * |h| := by gcongr
  exact (abs_sub_sub_le h1 h2 h3).trans_eq (by ring)

/-- Pointwise first-order consistency: if $u$ is $C^2$ at $t$ and $u'(t) = f(t, u(t))$, then
`imqLocalTruncError u f epsSq · t` is $O(h)$ as $h \to 0$ (Section 3.1). -/
theorem imqLocalTruncError_isBigO_of_contDiffAt
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} (epsSq : ℝ)
    (hu : ContDiffAt ℝ 2 u t) (hderiv : HasDerivAt u (f t (u t)) t) :
    (fun h ↦ imqLocalTruncError u f epsSq h t) =O[𝓝[≠] 0] id := by
  obtain ⟨δ, hδ, hu_on, hsol, hdrv, _⟩ := exists_ivp_nhds_of_contDiffAt 1 hu hderiv
  obtain ⟨C, hC0, hC⟩ := abs_imqLocalTruncError_le_of_contDiffOn (by linarith) hu_on hsol |epsSq|
  obtain ⟨_, _, δ₁, hδ₁, heps⟩ := eventually_small_and_bounded_of_tendsto
    (epsSq := fun _ ↦ epsSq) (L := epsSq) tendsto_const_nhds
  rw [show (id : ℝ → ℝ) = fun h ↦ h ^ 1 by ext h; simp]
  refine isBigO_nhdsWithin_ne_zero_of_bound ⟨C, hC0, min δ δ₁, lt_min hδ hδ₁, fun h hne hh ↦ ?_⟩
  have hh0 := abs_le.mp (hh.trans (min_le_left _ _))
  have h1 := hC t ⟨by linarith, by linarith⟩ epsSq h ⟨by linarith, by linarith⟩ hne le_rfl
    (heps h hne (hh.trans (min_le_right _ _))).2
  simpa only [imqLocalTruncError_apply, imqEulerStep_apply, hdrv, pow_one] using h1

/-- Any $C^2$ solution with $u'(t) = f(t, u(t))$ makes the IMQ-RBF Euler method consistent:
`imqLocalTruncError u f epsSq h t → 0` as $h \to 0$ (Section 3.1). -/
theorem tendsto_imqLocalTruncError_zero_of_contDiffAt
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} (epsSq : ℝ)
    (hu : ContDiffAt ℝ 2 u t) (hderiv : HasDerivAt u (f t (u t)) t) :
    Tendsto (fun h ↦ imqLocalTruncError u f epsSq h t) (𝓝[≠] 0) (𝓝 0) :=
  (imqLocalTruncError_isBigO_of_contDiffAt epsSq hu hderiv).trans_tendsto
    (tendsto_id.mono_left nhdsWithin_le_nhds)

/-! ### 3. Non-Vacuity Sanity Check -/

/-- Non-vacuity sanity check on $u(t) = e^t$ solving $u' = u$ on $[0, 1]$: `imqLocalTruncError`
with fixed $\varepsilon^2 = 1$ is $O(h)$ and converges to $0$ as $h \to 0$, while the repaired
`imqTruncTaylorMain` differs at $O(h^2)$ from the formula printed in ``. -/
theorem exp_imq_first_order_sanity :
    IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp ∧
      (fun h ↦ imqLocalTruncError Real.exp (fun _ y ↦ y) 1 h 0) =O[𝓝[≠] 0] id ∧
      Tendsto (fun h ↦ imqLocalTruncError Real.exp (fun _ y ↦ y) 1 h 0) (𝓝[≠] 0) (𝓝 0) ∧
      (∀ h : ℝ,
        (h * (1 / 2 + 1 / 2) + h ^ 2 * (1 / 6 + 1 / 2) + h ^ 3 * (1 / 24 - 3 / 8) +
            h ^ 4 * (1 / 120 - 3 / 8)) -
          imqTruncTaylorMain 1 1 1 1 1 1 1 h = h ^ 2 - h ^ 4 / 2) := by
  have hsol : IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp :=
    isIvpSolutionOn_iff.mpr
      ⟨Real.exp_zero, fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt⟩
  have hcont2 : ContDiffAt ℝ 2 Real.exp 0 := (Real.contDiff_exp (n := 2)).contDiffAt
  have hderiv : HasDerivAt Real.exp (Real.exp 0) 0 := Real.hasDerivAt_exp 0
  refine ⟨hsol, imqLocalTruncError_isBigO_of_contDiffAt 1 hcont2 hderiv,
    tendsto_imqLocalTruncError_zero_of_contDiffAt 1 hcont2 hderiv, fun h ↦ ?_⟩
  simp [imqTruncTaylorMain_apply]
  ring

end Papers.arxiv_2105_05446

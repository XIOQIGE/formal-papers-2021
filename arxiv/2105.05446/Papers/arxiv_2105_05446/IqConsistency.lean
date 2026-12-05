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
# Consistency and Taylor Expansions of Adaptive IQ-RBF Euler Methods (`arXiv:2105.05446`)

This module formalizes the local truncation error Taylor expansions and first-order consistency of
the adaptive inverse-quadratic radial basis function (IQ-RBF) and modified IQ-RBF Euler methods
from Section 3.2 (``) of Samala Rathan and Deepit Shah, *Construction and
comparative study of Euler method with adaptive IQ and IMQ-RBFs* (`arXiv:2105.05446`,
`Adaptive-Euler.tex`), together with reusable Taylor and reciprocal
remainder helpers used in `IqOptimalConsistency.lean`.

## Main declarations

* **IQ-RBF Euler local truncation error expansion (repaired line 365)**:
  `Papers.arxiv_2105_05446.iqTruncTaylorMain`,
  `Papers.arxiv_2105_05446.abs_iqLocalTruncError_sub_taylorMain_le`,
  `Papers.arxiv_2105_05446.iqLocalTruncError_sub_taylorMain_isBigO`,
  `Papers.arxiv_2105_05446.abs_iqLocalTruncError_le_of_contDiffOn`,
  `Papers.arxiv_2105_05446.iqLocalTruncError_isBigO`.
* **Modified IQ-RBF Euler local truncation error expansion (line 417)**:
  `Papers.arxiv_2105_05446.modIqTruncTaylorMain`,
  `Papers.arxiv_2105_05446.abs_modIqLocalTruncError_sub_taylorMain_le`,
  `Papers.arxiv_2105_05446.modIqLocalTruncError_sub_taylorMain_isBigO`.
* **Reusable Taylor and reciprocal remainder helpers**:
  `one_add_ne_zero_of_abs_le`, `abs_sub_le_add`, `abs_inv_term_le`, `exists_max_abs_on_Icc`,
  `abs_sub_taylor_sum_div_le`, `sub_taylor_sum_div_isBigO`, `taylor_sum_one`, `taylor_sum_two`,
  `taylor_sum_three`, `taylor_sum_four`, `taylor_sum_five`, `pow_isBigO_pow_of_le`,
  `tendsto_eventually_abs_le`, `eventually_abs_mul_sq_le_half`, `inv_term_isBigO`.

## Source correspondence

`Adaptive-Euler.tex` (``, Section 3.2):
* Taylor expansion of `` (repaired line 365) and $O(h)$ consistency:
  `iqTruncTaylorMain`, `abs_iqLocalTruncError_sub_taylorMain_le`,
  `iqLocalTruncError_sub_taylorMain_isBigO`, `abs_iqLocalTruncError_le_of_contDiffOn`,
  `iqLocalTruncError_isBigO`.
* Modified IQ-RBF expansion (line 417): `modIqTruncTaylorMain`,
  `abs_modIqLocalTruncError_sub_taylorMain_le`, `modIqLocalTruncError_sub_taylorMain_isBigO`.

## Formalization Notes

* Line 365 (IQ-RBF Euler local truncation error expansion, `arXiv:2105.05446`): the source
  prints the $h^4$ term as $h^4 (u_n^{(5)} / 120 - 3 u_n' \varepsilon_n^4 / 2)$. Canceling
  $(1 + \varepsilon_n^2 h^2)$ in the $f_n$ term of `` yields
  $h (1 + \varepsilon_n^2 h^2 / 2) f_n + u_n / (1 + \varepsilon_n^2 h^2)$, so the exact $h^4$
  coefficient in $\tau_n$ is $u_n^{(5)} / 120$ with no $\varepsilon_n^4$ term
  (`iqTruncTaylorMain`, `abs_iqLocalTruncError_sub_taylorMain_le`).
-/

public section

namespace Papers.arxiv_2105_05446

open Filter
open scoped Nat Topology

/-! ### 1. Algebraic Reciprocal Identities and Taylor Remainder Helpers -/

private lemma inv_one_add_sub_one {s : ℝ} (hs : 1 + s ≠ 0) :
    (1 + s)⁻¹ - 1 = -s / (1 + s) := by field_simp [hs]; ring

private lemma inv_one_add_sub_one_sub {s : ℝ} (hs : 1 + s ≠ 0) :
    (1 + s)⁻¹ - (1 - s) = s ^ 2 / (1 + s) := by field_simp [hs]; ring

private lemma inv_one_add_sub_quadratic {s : ℝ} (hs : 1 + s ≠ 0) :
    (1 + s)⁻¹ - (1 - s + s ^ 2) = -s ^ 3 / (1 + s) := by field_simp [hs]; ring

private lemma one_half_le_one_add_of_abs_le {s : ℝ} (hs : |s| ≤ 1 / 2) : 1 / 2 ≤ 1 + s := by
  linarith [(abs_le.mp hs).1]

/-- If $|s| \le 1 / 2$, then $1 + s \ne 0$. -/
theorem one_add_ne_zero_of_abs_le {s : ℝ} (hs : |s| ≤ 1 / 2) : 1 + s ≠ 0 := by
  linarith [one_half_le_one_add_of_abs_le hs]

private lemma inv_one_add_le_two_of_abs_le {s : ℝ} (hs : |s| ≤ 1 / 2) : (1 + s)⁻¹ ≤ 2 := by
  have hhalf : 1 / 2 ≤ 1 + s := one_half_le_one_add_of_abs_le hs
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

/-- Triangle inequality variant $|x - y| \le |x| + |y|$. -/
theorem abs_sub_le_add (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa [sub_zero, zero_sub, abs_neg] using abs_sub_le x 0 y

/-- Uniform bound on reciprocal remainder terms $|c \cdot (\varepsilon^2)^k h^m / (1 + \varepsilon^2
h^2)| \le 2 M_0 M^k |h|^m$ when $|c| \le M_0$, $|\varepsilon^2| \le M$, and
$|\varepsilon^2 h^2| \le 1 / 2$. -/
theorem abs_inv_term_le {c M₀ epsSq M h : ℝ} {k m : ℕ} (hM₀ : 0 ≤ M₀)
    (hc : |c| ≤ M₀) (heps : |epsSq| ≤ M) (hhalf : |epsSq * h ^ 2| ≤ 1 / 2) :
    |c * epsSq ^ k * h ^ m / (1 + epsSq * h ^ 2)| ≤ 2 * M₀ * M ^ k * |h| ^ m := by
  have hpos : 0 < 1 + epsSq * h ^ 2 := by linarith [one_half_le_one_add_of_abs_le hhalf]
  have hinv : (1 + epsSq * h ^ 2)⁻¹ ≤ 2 := inv_one_add_le_two_of_abs_le hhalf
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hpos, div_eq_mul_inv]
  have hM : 0 ≤ M := (abs_nonneg epsSq).trans heps
  have hck : |c| * |epsSq| ^ k ≤ M₀ * M ^ k :=
    mul_le_mul hc (pow_le_pow_left₀ (abs_nonneg _) heps k) (by positivity) hM₀
  calc |c| * |epsSq| ^ k * |h| ^ m * (1 + epsSq * h ^ 2)⁻¹
      ≤ M₀ * M ^ k * |h| ^ m * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hck (pow_nonneg (abs_nonneg _) m))
          hinv (inv_nonneg.mpr hpos.le) (by positivity)
    _ = 2 * M₀ * M ^ k * |h| ^ m := by ring

/-- Maximum absolute value bound for a continuous function on a nonempty compact interval $[a, b]$.
-/
theorem exists_max_abs_on_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) : ∃ M ≥ 0, ∀ y ∈ Set.Icc a b, |g y| ≤ M := by
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hg.abs
  exact ⟨|g y₀|, abs_nonneg _, fun y hy ↦ hy₀ hy⟩

private lemma iteratedDerivWithin_uIcc_eq_Icc {u : ℝ → ℝ} {a b t h : ℝ} {k m : ℕ}
    (ht : t ∈ Set.Icc a b) (hth : t + h ∈ Set.Icc a b) (hh : h ≠ 0)
    (hu : ContDiffOn ℝ m u (Set.Icc a b)) (hk : k ≤ m) {x : ℝ}
    (hx : x ∈ Set.uIcc t (t + h)) :
    iteratedDerivWithin k u (Set.uIcc t (t + h)) x = iteratedDerivWithin k u (Set.Icc a b) x := by
  have hsub : Set.uIcc t (t + h) ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht hth
  have hne : t ≠ t + h := fun heq ↦ hh (by linarith)
  have hab : a < b := lt_of_le_of_ne (ht.1.trans ht.2) fun heq ↦ by
    subst heq; exact hne ((le_antisymm ht.2 ht.1).trans (le_antisymm hth.2 hth.1).symm)
  rw [iteratedDerivWithin, iteratedDerivWithin,
    iteratedFDerivWithin_subset hsub (uniqueDiffOn_uIcc hne) (uniqueDiffOn_Icc hab)
      (hu.of_le (by exact_mod_cast hk)) hx]

/-- Uniform Lagrange Taylor remainder bound after dividing by $h \ne 0$ for a $C^{n+1}$ function on
$[a, b]$. -/
theorem abs_sub_taylor_sum_div_le {u : ℝ → ℝ} {a b C : ℝ} {n : ℕ}
    (hu : ContDiffOn ℝ (n + 1 : ℕ) u (Set.Icc a b))
    (hC : ∀ y ∈ Set.Icc a b, |iteratedDerivWithin (n + 1) u (Set.Icc a b) y| ≤ C)
    {t h : ℝ} (ht : t ∈ Set.Icc a b) (hth : t + h ∈ Set.Icc a b) (hh : h ≠ 0) :
    |(u (t + h) - ∑ k ∈ Finset.range (n + 1),
        ((k ! : ℝ)⁻¹ * h ^ k) * iteratedDerivWithin k u (Set.Icc a b) t) / h| ≤
      C * |h| ^ n / ((n + 1)! : ℝ) := by
  have hsub : Set.uIcc t (t + h) ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht hth
  have hne : t ≠ t + h := fun heq ↦ hh (by linarith)
  have hu_uIcc : ContDiffOn ℝ (n + 1 : ℕ) u (Set.uIcc t (t + h)) := hu.mono hsub
  have hu_diff : DifferentiableOn ℝ (iteratedDerivWithin n u (Set.uIcc t (t + h)))
      (Set.uIoo t (t + h)) :=
    (hu_uIcc.differentiableOn_iteratedDerivWithin
      (by exact_mod_cast Nat.lt_succ_self n) (uniqueDiffOn_uIcc hne)).mono
      Set.Ioo_subset_Icc_self
  obtain ⟨x', hx'_mem, hx'_eq⟩ := taylor_mean_remainder_lagrange hne
    (hu_uIcc.of_le (by exact_mod_cast Nat.le_succ n)) hu_diff
  have hx'_uIcc : x' ∈ Set.uIcc t (t + h) := Set.Ioo_subset_Icc_self hx'_mem
  have hpoly : taylorWithinEval u n (Set.uIcc t (t + h)) t (t + h) =
      ∑ k ∈ Finset.range (n + 1),
        ((k ! : ℝ)⁻¹ * h ^ k) * iteratedDerivWithin k u (Set.Icc a b) t := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [add_sub_cancel_left, smul_eq_mul,
      iteratedDerivWithin_uIcc_eq_Icc ht hth hh hu hk_le Set.left_mem_uIcc]
  rw [← hpoly, hx'_eq, add_sub_cancel_left,
    iteratedDerivWithin_uIcc_eq_Icc ht hth hh hu le_rfl hx'_uIcc]
  have hfac : (0 : ℝ) < ((n + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
  have hrew :
      (iteratedDerivWithin (n + 1) u (Set.Icc a b) x' * h ^ (n + 1) / ((n + 1)! : ℝ)) / h =
        iteratedDerivWithin (n + 1) u (Set.Icc a b) x' * h ^ n / ((n + 1)! : ℝ) := by
    rw [pow_succ']; field_simp [hh]
  rw [hrew, abs_div, abs_mul, abs_pow, abs_of_pos hfac]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hC x' (hsub hx'_uIcc)) (pow_nonneg (abs_nonneg h) n)) hfac.le

/-- Pointwise asymptotic $O(h^n)$ Taylor remainder estimate after dividing by $h \ne 0$ for a
$C^{n+1}$ function at $t$. -/
theorem sub_taylor_sum_div_isBigO {u : ℝ → ℝ} {t : ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) u t) :
    (fun h ↦ (u (t + h) - ∑ k ∈ Finset.range (n + 1),
        ((k ! : ℝ)⁻¹ * h ^ k) * iteratedDeriv k u t) / h) =O[𝓝[≠] 0] fun h ↦ h ^ n := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hu.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hU_mem
  let r : ℝ := δ / 2
  have hr_def : r = δ / 2 := rfl
  have hr_pos : 0 < r := half_pos hδ_pos
  have hIcc_sub : Set.Icc (t - r) (t + r) ⊆ U := fun y hy ↦ hδ_ball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hy.1, hy.2, hr_def]
  have hab : t - r < t + r := by linarith
  have hcd : ContDiffOn ℝ (n + 1 : ℕ) u (Set.Icc (t - r) (t + r)) := hU_cd.mono hIcc_sub
  have ht_mem : t ∈ Set.Icc (t - r) (t + r) := ⟨by linarith, by linarith⟩
  obtain ⟨M, _, hM_bound⟩ := exists_max_abs_on_Icc hab.le
    (hcd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab))
  refine Asymptotics.isBigO_iff.mpr ⟨M / ((n + 1)! : ℝ), ?_⟩
  have hIoo_mem : Set.Ioo (-r) r ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos)
  filter_upwards [hIoo_mem, self_mem_nhdsWithin] with h hh_Ioo hh_ne
  have hth_mem : t + h ∈ Set.Icc (t - r) (t + r) :=
    ⟨by linarith [hh_Ioo.1], by linarith [hh_Ioo.2]⟩
  have hderiv_eq : ∑ k ∈ Finset.range (n + 1),
      ((k ! : ℝ)⁻¹ * h ^ k) * iteratedDerivWithin k u (Set.Icc (t - r) (t + r)) t =
      ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * h ^ k) * iteratedDeriv k u t := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hu.of_le (by exact_mod_cast hk_le)) ht_mem]
  have hle := abs_sub_taylor_sum_div_le hcd hM_bound ht_mem hth_mem hh_ne
  rw [hderiv_eq] at hle
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, div_mul_eq_mul_div]
  exact hle

/-- Expansion of the degree-$1$ Taylor polynomial sum. -/
theorem taylor_sum_one (g : ℕ → ℝ) (h : ℝ) :
    ∑ k ∈ Finset.range 2, ((k ! : ℝ)⁻¹ * h ^ k) * g k = g 0 + h * g 1 := by
  simp [Finset.sum_range_succ]

/-- Expansion of the degree-$2$ Taylor polynomial sum. -/
theorem taylor_sum_two (g : ℕ → ℝ) (h : ℝ) :
    ∑ k ∈ Finset.range 3, ((k ! : ℝ)⁻¹ * h ^ k) * g k = g 0 + h * g 1 + h ^ 2 * (g 2 / 2) := by
  simp [Finset.sum_range_succ, Nat.factorial]; ring

/-- Expansion of the degree-$3$ Taylor polynomial sum. -/
theorem taylor_sum_three (g : ℕ → ℝ) (h : ℝ) :
    ∑ k ∈ Finset.range 4, ((k ! : ℝ)⁻¹ * h ^ k) * g k =
      g 0 + h * g 1 + h ^ 2 * (g 2 / 2) + h ^ 3 * (g 3 / 6) := by
  simp [Finset.sum_range_succ, Nat.factorial]; ring

/-- Expansion of the degree-$4$ Taylor polynomial sum. -/
theorem taylor_sum_four (g : ℕ → ℝ) (h : ℝ) :
    ∑ k ∈ Finset.range 5, ((k ! : ℝ)⁻¹ * h ^ k) * g k =
      g 0 + h * g 1 + h ^ 2 * (g 2 / 2) + h ^ 3 * (g 3 / 6) + h ^ 4 * (g 4 / 24) := by
  simp [Finset.sum_range_succ, Nat.factorial]; ring

/-- Expansion of the degree-$5$ Taylor polynomial sum. -/
theorem taylor_sum_five (g : ℕ → ℝ) (h : ℝ) :
    ∑ k ∈ Finset.range 6, ((k ! : ℝ)⁻¹ * h ^ k) * g k =
      g 0 + h * g 1 + h ^ 2 * (g 2 / 2) + h ^ 3 * (g 3 / 6) +
        h ^ 4 * (g 4 / 24) + h ^ 5 * (g 5 / 120) := by
  simp [Finset.sum_range_succ, Nat.factorial]; ring

/-- Monotonicity of powers under `IsBigO` near $0$: $h^m = O(h^n)$ whenever $n \le m$. -/
theorem pow_isBigO_pow_of_le {n m : ℕ} (hnm : n ≤ m) :
    (fun h : ℝ ↦ h ^ m) =O[𝓝[≠] 0] fun h ↦ h ^ n := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  have hIoo : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hIoo] with h hh
  have habs : |h| ≤ 1 := abs_le.mpr ⟨hh.1.le, hh.2.le⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow,
    ← Nat.add_sub_of_le hnm, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg h) n) (pow_le_one₀ (abs_nonneg h) habs)

/-- Any function converging to a finite limit along $\mathcal{N}[\ne] 0$ is eventually bounded in
absolute value. -/
theorem tendsto_eventually_abs_le {g : ℝ → ℝ} {L : ℝ}
    (hg : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 L)) : ∃ M ≥ 0, ∀ᶠ h in 𝓝[≠] (0 : ℝ), |g h| ≤ M := by
  refine ⟨|L| + 1, by positivity, ?_⟩
  filter_upwards [hg.eventually (Metric.ball_mem_nhds L zero_lt_one)] with h hh
  rw [Real.dist_eq] at hh
  linarith [abs_sub_abs_le_abs_sub (g h) L]

/-- Any shape parameter schedule $\varepsilon^2(h)$ bounded near $0$ satisfies
$|\varepsilon^2(h) h^2| \le 1 / 2$ eventually along $\mathcal{N}[\ne] 0$. -/
theorem eventually_abs_mul_sq_le_half {epsSq : ℝ → ℝ}
    (heps : ∃ M ≥ 0, ∀ᶠ h in 𝓝[≠] (0 : ℝ), |epsSq h| ≤ M) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), |epsSq h * h ^ 2| ≤ 1 / 2 := by
  obtain ⟨M, _, hbd⟩ := heps
  have hsq : Tendsto (fun h : ℝ ↦ M * h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ ↦ M * h ^ 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hbd, hsq.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    h hh_M hh_lt
  rw [abs_mul, abs_sq]
  exact (mul_le_mul_of_nonneg_right hh_M (sq_nonneg h)).trans hh_lt.le

/-- Asymptotic $O(h^m)$ estimate for reciprocal remainder terms
$c \cdot (\varepsilon^2(h))^k h^m / (1 + \varepsilon^2(h) h^2)$ when $\varepsilon^2(h)$ is
eventually bounded near $0$. -/
theorem inv_term_isBigO {epsSq : ℝ → ℝ}
    (heps : ∃ M ≥ 0, ∀ᶠ h in 𝓝[≠] (0 : ℝ), |epsSq h| ≤ M) (c : ℝ) (k m : ℕ) :
    (fun h ↦ c * (epsSq h) ^ k * h ^ m / (1 + epsSq h * h ^ 2)) =O[𝓝[≠] 0] fun h ↦ h ^ m := by
  obtain ⟨M, hM, hbd⟩ := heps
  refine Asymptotics.isBigO_iff.mpr ⟨2 * |c| * M ^ k, ?_⟩
  filter_upwards [hbd, eventually_abs_mul_sq_le_half ⟨M, hM, hbd⟩] with h hh_M hh_half
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  exact abs_inv_term_le (abs_nonneg c) le_rfl hh_M hh_half

/-! ### 2. IQ-RBF Euler Local Truncation Error Expansion (Repaired Line 365) -/

/-- Leading terms (orders $1$ through $4$) of the Taylor expansion of `iqLocalTruncError`
about $t$ (Section 3.2, repaired line 365: the $h^4$ coefficient is $u^{(5)} / 120$ with no
$\varepsilon^4$ term). -/
noncomputable def iqTruncTaylorMain (u u' u'' u''' u4 u5 epsSq h : ℝ) : ℝ :=
  h * (u'' / 2 + u * epsSq) + h ^ 2 * (u''' / 6 - u' * epsSq / 2) +
    h ^ 3 * (u4 / 24 - u * epsSq ^ 2) + h ^ 4 * (u5 / 120)

/-- Definitional unfolding of `Papers.arxiv_2105_05446.iqTruncTaylorMain`. -/
theorem iqTruncTaylorMain_def (u u' u'' u''' u4 u5 epsSq : ℝ) :
    iqTruncTaylorMain u u' u'' u''' u4 u5 epsSq = fun h ↦
      h * (u'' / 2 + u * epsSq) + h ^ 2 * (u''' / 6 - u' * epsSq / 2) +
        h ^ 3 * (u4 / 24 - u * epsSq ^ 2) + h ^ 4 * (u5 / 120) := by rfl

/-- Evaluation formula for `Papers.arxiv_2105_05446.iqTruncTaylorMain`. -/
@[simp, grind =]
theorem iqTruncTaylorMain_apply (u u' u'' u''' u4 u5 epsSq h : ℝ) :
    iqTruncTaylorMain u u' u'' u''' u4 u5 epsSq h =
      h * (u'' / 2 + u * epsSq) + h ^ 2 * (u''' / 6 - u' * epsSq / 2) +
        h ^ 3 * (u4 / 24 - u * epsSq ^ 2) + h ^ 4 * (u5 / 120) := by rfl

private lemma iqLocalTruncError_sub_taylor1_eq (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    {epsSq h t u1 : ℝ} (hh : h ≠ 0) (h1 : 1 + epsSq * h ^ 2 ≠ 0) (hd : f t (u t) = u1) :
    iqLocalTruncError u f epsSq h t =
      (u (t + h) - (u t + h * u1)) / h - (u1 * epsSq / 2) * h ^ 2 +
        u t * epsSq * h / (1 + epsSq * h ^ 2) := by
  rw [iqLocalTruncError_apply, iqEulerStep_eq_add f h1 t (u t), hd]
  set invY := (1 + epsSq * h ^ 2)⁻¹
  have hinv : invY = 1 - epsSq * h ^ 2 * invY := by
    have h0 := inv_one_add_sub_one h1
    change invY - 1 = -(epsSq * h ^ 2) * invY at h0
    linarith
  change (u (t + h) - ((2 + epsSq * h ^ 2) * h * u1 / 2 + u t * invY)) / h =
    (u (t + h) - (u t + h * u1)) / h - (u1 * epsSq / 2) * h ^ 2 + u t * epsSq * h * invY
  conv_lhs => rw [hinv]
  field_simp [hh]; ring

/-- Order-$2$ algebraic decomposition of `iqLocalTruncError` separating the $O(h)$ leading
coefficient $u'' / 2 + u \varepsilon^2$. -/
theorem iqLocalTruncError_sub_taylor2_eq (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    {epsSq h t u1 u2 : ℝ} (hh : h ≠ 0) (h1 : 1 + epsSq * h ^ 2 ≠ 0) (hd : f t (u t) = u1) :
    iqLocalTruncError u f epsSq h t - h * (u2 / 2 + u t * epsSq) =
      (u (t + h) - (u t + h * u1 + h ^ 2 * (u2 / 2))) / h -
        (u1 * epsSq / 2) * h ^ 2 - u t * epsSq ^ 2 * h ^ 3 / (1 + epsSq * h ^ 2) := by
  rw [iqLocalTruncError_apply, iqEulerStep_eq_add f h1 t (u t), hd]
  set invY := (1 + epsSq * h ^ 2)⁻¹
  have hinv : invY = 1 - epsSq * h ^ 2 + (epsSq * h ^ 2) ^ 2 * invY := by
    have h0 := inv_one_add_sub_one_sub h1
    change invY - (1 - epsSq * h ^ 2) = (epsSq * h ^ 2) ^ 2 * invY at h0
    linarith
  change (u (t + h) - ((2 + epsSq * h ^ 2) * h * u1 / 2 + u t * invY)) / h -
      h * (u2 / 2 + u t * epsSq) =
    (u (t + h) - (u t + h * u1 + h ^ 2 * (u2 / 2))) / h -
      (u1 * epsSq / 2) * h ^ 2 - u t * epsSq ^ 2 * h ^ 3 * invY
  conv_lhs => rw [hinv]
  field_simp [hh]; ring

/-- Order-$3$ algebraic decomposition of `iqLocalTruncError` separating the $h^1$ and $h^2$
leading terms. -/
theorem iqLocalTruncError_sub_taylor3_eq (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    {epsSq h t u1 u2 u3 : ℝ} (hh : h ≠ 0) (h1 : 1 + epsSq * h ^ 2 ≠ 0)
    (hd : f t (u t) = u1) :
    iqLocalTruncError u f epsSq h t -
        (h * (u2 / 2 + u t * epsSq) + h ^ 2 * (u3 / 6 - u1 * epsSq / 2)) =
      (u (t + h) - (u t + h * u1 + h ^ 2 * (u2 / 2) + h ^ 3 * (u3 / 6))) / h -
        u t * epsSq ^ 2 * h ^ 3 / (1 + epsSq * h ^ 2) := by
  have h2 := iqLocalTruncError_sub_taylor2_eq u f hh h1 hd (u2 := u2)
  rw [sub_eq_iff_eq_add] at h2 ⊢
  rw [h2]; field_simp [hh]; ring

/-- Order-$4$ algebraic decomposition of `iqLocalTruncError` separating the $h^1$, $h^2$, and
$h^3$ leading terms. -/
theorem iqLocalTruncError_sub_taylor4_eq (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    {epsSq h t u1 u2 u3 u4 : ℝ} (hh : h ≠ 0) (h1 : 1 + epsSq * h ^ 2 ≠ 0)
    (hd : f t (u t) = u1) :
    iqLocalTruncError u f epsSq h t -
        (h * (u2 / 2 + u t * epsSq) + h ^ 2 * (u3 / 6 - u1 * epsSq / 2) +
          h ^ 3 * (u4 / 24 - u t * epsSq ^ 2)) =
      (u (t + h) - (u t + h * u1 + h ^ 2 * (u2 / 2) + h ^ 3 * (u3 / 6) +
          h ^ 4 * (u4 / 24))) / h +
        u t * epsSq ^ 3 * h ^ 5 / (1 + epsSq * h ^ 2) := by
  rw [iqLocalTruncError_apply, iqEulerStep_eq_add f h1 t (u t), hd]
  set invY := (1 + epsSq * h ^ 2)⁻¹
  have hinv : invY = 1 - epsSq * h ^ 2 + (epsSq * h ^ 2) ^ 2 - (epsSq * h ^ 2) ^ 3 * invY := by
    have h0 := inv_one_add_sub_quadratic h1
    change invY - (1 - epsSq * h ^ 2 + (epsSq * h ^ 2) ^ 2) = -(epsSq * h ^ 2) ^ 3 * invY at h0
    linarith
  change (u (t + h) - ((2 + epsSq * h ^ 2) * h * u1 / 2 + u t * invY)) / h -
      (h * (u2 / 2 + u t * epsSq) + h ^ 2 * (u3 / 6 - u1 * epsSq / 2) +
        h ^ 3 * (u4 / 24 - u t * epsSq ^ 2)) =
    (u (t + h) - (u t + h * u1 + h ^ 2 * (u2 / 2) + h ^ 3 * (u3 / 6) + h ^ 4 * (u4 / 24))) / h +
      u t * epsSq ^ 3 * h ^ 5 * invY
  conv_lhs => rw [hinv]
  field_simp [hh]; ring

private lemma iqLocalTruncError_sub_taylor5_eq (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    {epsSq h t u1 u2 u3 u4 u5 : ℝ} (hh : h ≠ 0) (h1 : 1 + epsSq * h ^ 2 ≠ 0)
    (hd : f t (u t) = u1) :
    iqLocalTruncError u f epsSq h t - iqTruncTaylorMain (u t) u1 u2 u3 u4 u5 epsSq h =
      (u (t + h) - (u t + h * u1 + h ^ 2 * (u2 / 2) + h ^ 3 * (u3 / 6) +
          h ^ 4 * (u4 / 24) + h ^ 5 * (u5 / 120))) / h +
        u t * epsSq ^ 3 * h ^ 5 / (1 + epsSq * h ^ 2) := by
  have h4 := iqLocalTruncError_sub_taylor4_eq u f hh h1 hd (u2 := u2) (u3 := u3) (u4 := u4)
  rw [sub_eq_iff_eq_add] at h4 ⊢
  rw [iqTruncTaylorMain_apply, h4]; field_simp [hh]; ring

/-- Uniform quantitative $O(h^5)$ Taylor remainder bound for `iqLocalTruncError` on $[a, b]$
for any $C^6$ IVP solution (repaired line 365). -/
theorem abs_iqLocalTruncError_sub_taylorMain_le {f : ℝ → ℝ → ℝ} {a b u₀ M : ℝ}
    {u : ℝ → ℝ} (hab : a < b) (hu : ContDiffOn ℝ 6 u (Set.Icc a b))
    (hivp : IsIvpSolutionOn f a b u₀ u) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ epsSq : ℝ, |epsSq| ≤ M →
      ∀ {h : ℝ}, h ≠ 0 → t + h ∈ Set.Icc a b → |epsSq * h ^ 2| ≤ 1 / 2 →
        |iqLocalTruncError u f epsSq h t -
          iqTruncTaylorMain (u t) (derivWithin u (Set.Icc a b) t)
            (iteratedDerivWithin 2 u (Set.Icc a b) t)
            (iteratedDerivWithin 3 u (Set.Icc a b) t)
            (iteratedDerivWithin 4 u (Set.Icc a b) t)
            (iteratedDerivWithin 5 u (Set.Icc a b) t) epsSq h| ≤ C * |h| ^ 5 := by
  have hud := uniqueDiffOn_Icc hab
  obtain ⟨M₀, hM₀_nonneg, hM₀⟩ := exists_max_abs_on_Icc hab.le
    (hu.continuousOn_iteratedDerivWithin (m := 0) (by norm_num) hud)
  obtain ⟨M₆, _, hM₆⟩ := exists_max_abs_on_Icc hab.le
    (hu.continuousOn_iteratedDerivWithin (m := 6) le_rfl hud)
  refine ⟨M₆ / 720 + 2 * M₀ * M ^ 3, by positivity, fun t ht epsSq heps h hh hth hhalf ↦ ?_⟩
  rw [iqLocalTruncError_sub_taylor5_eq u f hh (one_add_ne_zero_of_abs_le hhalf)
    (hivp.derivWithin_eq hab ht).symm]
  have htay := abs_sub_taylor_sum_div_le (n := 5) hu hM₆ ht hth hh
  rw [taylor_sum_five] at htay
  simp only [iteratedDerivWithin_zero, iteratedDerivWithin_one, Nat.reduceAdd] at htay
  rw [show ((6 : ℕ)! : ℝ) = 720 by norm_num [Nat.factorial]] at htay
  have h0' : |u t| ≤ M₀ := by simpa [iteratedDerivWithin_zero] using hM₀ t ht
  have hrem := abs_inv_term_le (k := 3) (m := 5) hM₀_nonneg h0' heps hhalf
  linarith [abs_add_le
    ((u (t + h) - (u t + h * derivWithin u (Set.Icc a b) t +
      h ^ 2 * (iteratedDerivWithin 2 u (Set.Icc a b) t / 2) +
      h ^ 3 * (iteratedDerivWithin 3 u (Set.Icc a b) t / 6) +
      h ^ 4 * (iteratedDerivWithin 4 u (Set.Icc a b) t / 24) +
      h ^ 5 * (iteratedDerivWithin 5 u (Set.Icc a b) t / 120))) / h)
    (u t * epsSq ^ 3 * h ^ 5 / (1 + epsSq * h ^ 2))]

/-- Pointwise asymptotic $O(h^5)$ Taylor expansion of `iqLocalTruncError` as $h \to 0$ within
$\mathcal{N}[\ne] 0$ for any $C^6$ solution (repaired line 365). -/
theorem iqLocalTruncError_sub_taylorMain_isBigO {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 6 u t) (hd : HasDerivAt u (f t (u t)) t) (epsSq : ℝ) :
    (fun h ↦ iqLocalTruncError u f epsSq h t -
      iqTruncTaylorMain (u t) (deriv u t) (iteratedDeriv 2 u t) (iteratedDeriv 3 u t)
        (iteratedDeriv 4 u t) (iteratedDeriv 5 u t) epsSq h) =O[𝓝[≠] 0] fun h ↦ h ^ 5 := by
  have heps : ∃ M ≥ 0, ∀ᶠ _h in 𝓝[≠] (0 : ℝ), |epsSq| ≤ M :=
    ⟨|epsSq|, abs_nonneg _, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩
  have htay : (fun h ↦ (u (t + h) - (u t + h * deriv u t + h ^ 2 * (iteratedDeriv 2 u t / 2) +
      h ^ 3 * (iteratedDeriv 3 u t / 6) + h ^ 4 * (iteratedDeriv 4 u t / 24) +
      h ^ 5 * (iteratedDeriv 5 u t / 120))) / h) =O[𝓝[≠] 0] fun h ↦ h ^ 5 := by
    simpa [taylor_sum_five] using sub_taylor_sum_div_isBigO (n := 5) hu
  refine (htay.add (inv_term_isBigO heps (u t) 3 5)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, eventually_abs_mul_sq_le_half heps] with h hh hhalf
  simpa only [mul_pow] using
    (iqLocalTruncError_sub_taylor5_eq u f hh (one_add_ne_zero_of_abs_le hhalf) hd.deriv.symm).symm

/-- Uniform first-order consistency bound $|{\tau}_{\mathrm{IQ}}| \le C \lvert h \rvert$ on
$[a, b]$ for any $C^2$ IVP solution and bounded shape parameter $\varepsilon^2$. -/
theorem abs_iqLocalTruncError_le_of_contDiffOn {f : ℝ → ℝ → ℝ} {a b u₀ M : ℝ}
    {u : ℝ → ℝ} (hab : a < b) (hu : ContDiffOn ℝ 2 u (Set.Icc a b))
    (hivp : IsIvpSolutionOn f a b u₀ u) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ epsSq : ℝ, |epsSq| ≤ M →
      ∀ {h : ℝ}, h ≠ 0 → t + h ∈ Set.Icc a b → |epsSq * h ^ 2| ≤ 1 / 2 →
        |iqLocalTruncError u f epsSq h t| ≤ C * |h| := by
  have hud := uniqueDiffOn_Icc hab
  obtain ⟨M₀, hM₀_nonneg, hM₀⟩ := exists_max_abs_on_Icc hab.le
    (hu.continuousOn_iteratedDerivWithin (m := 0) (by norm_num) hud)
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := exists_max_abs_on_Icc hab.le
    (hu.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hud)
  obtain ⟨M₂, _, hM₂⟩ := exists_max_abs_on_Icc hab.le
    (hu.continuousOn_iteratedDerivWithin (m := 2) le_rfl hud)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
  refine ⟨M₂ / 2 + M₁ * M * (b - a) / 2 + 2 * M₀ * M, by positivity,
    fun t ht epsSq heps h hh hth hhalf ↦ ?_⟩
  rw [iqLocalTruncError_sub_taylor1_eq u f hh (one_add_ne_zero_of_abs_le hhalf)
    (hivp.derivWithin_eq hab ht).symm]
  have htay := abs_sub_taylor_sum_div_le (n := 1) hu hM₂ ht hth hh
  rw [taylor_sum_one] at htay
  simp only [iteratedDerivWithin_zero, iteratedDerivWithin_one, Nat.reduceAdd, pow_one] at htay
  rw [show ((2 : ℕ)! : ℝ) = 2 by norm_num [Nat.factorial]] at htay
  have h0' : |u t| ≤ M₀ := by simpa [iteratedDerivWithin_zero] using hM₀ t ht
  have h1' : |derivWithin u (Set.Icc a b) t| ≤ M₁ := by
    simpa [iteratedDerivWithin_one] using hM₁ t ht
  have hh_le : |h| ≤ b - a := abs_le.mpr ⟨by linarith [ht.2, hth.1], by linarith [ht.1, hth.2]⟩
  have hmid : |(derivWithin u (Set.Icc a b) t * epsSq / 2) * h ^ 2| ≤
      M₁ * M * (b - a) / 2 * |h| := by
    rw [abs_mul, abs_div, abs_mul, abs_two, abs_sq, ← sq_abs h, sq]
    calc |derivWithin u (Set.Icc a b) t| * |epsSq| / 2 * (|h| * |h|)
        ≤ M₁ * M / 2 * ((b - a) * |h|) :=
          mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul h1' heps (abs_nonneg _) hM₁_nonneg)
            two_pos.le) (mul_le_mul_of_nonneg_right hh_le (abs_nonneg h)) (by positivity)
            (by positivity)
      _ = M₁ * M * (b - a) / 2 * |h| := by ring
  have hrem : |u t * epsSq * h / (1 + epsSq * h ^ 2)| ≤ 2 * M₀ * M * |h| := by
    simpa [pow_one] using abs_inv_term_le (k := 1) (m := 1) hM₀_nonneg h0' heps hhalf
  have htri := abs_add_le
    ((u (t + h) - (u t + h * derivWithin u (Set.Icc a b) t)) / h -
      derivWithin u (Set.Icc a b) t * epsSq / 2 * h ^ 2)
    (u t * epsSq * h / (1 + epsSq * h ^ 2))
  have htri2 := abs_sub_le_add
    ((u (t + h) - (u t + h * derivWithin u (Set.Icc a b) t)) / h)
    (derivWithin u (Set.Icc a b) t * epsSq / 2 * h ^ 2)
  linarith

/-- Pointwise first-order consistency `iqLocalTruncError =O[𝓝[≠] 0] id` for any $C^2$ solution
and fixed shape parameter $\varepsilon^2$. -/
theorem iqLocalTruncError_isBigO {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) (hd : HasDerivAt u (f t (u t)) t) (epsSq : ℝ) :
    (fun h ↦ iqLocalTruncError u f epsSq h t) =O[𝓝[≠] 0] fun h ↦ h := by
  have heps : ∃ M ≥ 0, ∀ᶠ _h in 𝓝[≠] (0 : ℝ), |epsSq| ≤ M :=
    ⟨|epsSq|, abs_nonneg _, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩
  have htay : (fun h ↦ (u (t + h) - (u t + h * deriv u t)) / h) =O[𝓝[≠] 0] fun h ↦ h := by
    simpa [taylor_sum_one] using sub_taylor_sum_div_isBigO (n := 1) hu
  have hmid : (fun h : ℝ ↦ (deriv u t * epsSq / 2) * h ^ 2) =O[𝓝[≠] 0] fun h ↦ h :=
    ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) _).const_mul_left _).trans
      (by simpa using pow_isBigO_pow_of_le (n := 1) (m := 2) (by omega))
  have hrem : (fun h ↦ u t * epsSq * h / (1 + epsSq * h ^ 2)) =O[𝓝[≠] 0] fun h ↦ h := by
    simpa [pow_one] using inv_term_isBigO heps (u t) 1 1
  refine ((htay.sub hmid).add hrem).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, eventually_abs_mul_sq_le_half heps] with h hh hhalf
  exact (iqLocalTruncError_sub_taylor1_eq u f hh (one_add_ne_zero_of_abs_le hhalf)
    hd.deriv.symm).symm

/-! ### 3. Modified IQ-RBF Euler Local Truncation Error Expansion (Line 417) -/

/-- Leading terms (orders $1$ and $2$) of the Taylor expansion of `modIqLocalTruncError` about $t$
(Section 3.2, line 417). -/
noncomputable def modIqTruncTaylorMain (u u' u'' u''' epsSq h : ℝ) : ℝ :=
  h * (u * epsSq + u'' / 2) + h ^ 2 * (u''' / 6 - u' * epsSq / 2)

/-- Definitional unfolding of `Papers.arxiv_2105_05446.modIqTruncTaylorMain`. -/
theorem modIqTruncTaylorMain_def (u u' u'' u''' epsSq : ℝ) :
    modIqTruncTaylorMain u u' u'' u''' epsSq = fun h ↦
      h * (u * epsSq + u'' / 2) + h ^ 2 * (u''' / 6 - u' * epsSq / 2) := by rfl

/-- Evaluation formula for `Papers.arxiv_2105_05446.modIqTruncTaylorMain`. -/
@[simp, grind =]
theorem modIqTruncTaylorMain_apply (u u' u'' u''' epsSq h : ℝ) :
    modIqTruncTaylorMain u u' u'' u''' epsSq h =
      h * (u * epsSq + u'' / 2) + h ^ 2 * (u''' / 6 - u' * epsSq / 2) := by rfl

/-- Order-$2$ algebraic decomposition of `modIqLocalTruncError` separating the $O(h)$ leading
coefficient $u \varepsilon^2 + u'' / 2$. -/
theorem modIqLocalTruncError_sub_taylor2_eq (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    {epsSq h t u1 u2 : ℝ} (hh : h ≠ 0) (hd : f t (u t) = u1) :
    modIqLocalTruncError u f epsSq h t - h * (u t * epsSq + u2 / 2) =
      (u (t + h) - (u t + h * u1 + h ^ 2 * (u2 / 2))) / h -
        (u1 * epsSq / 2) * h ^ 2 + u1 * epsSq ^ 2 * h ^ 4 * (1 + epsSq * h ^ 2 / 2) := by
  rw [modIqLocalTruncError_apply, modIqEulerStep_apply, hd]
  field_simp [hh]; ring

private lemma modIqLocalTruncError_sub_taylor3_eq (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    {epsSq h t u1 u2 u3 : ℝ} (hh : h ≠ 0) (hd : f t (u t) = u1) :
    modIqLocalTruncError u f epsSq h t - modIqTruncTaylorMain (u t) u1 u2 u3 epsSq h =
      (u (t + h) - (u t + h * u1 + h ^ 2 * (u2 / 2) + h ^ 3 * (u3 / 6))) / h +
        u1 * epsSq ^ 2 * h ^ 4 * (1 + epsSq * h ^ 2 / 2) := by
  rw [modIqTruncTaylorMain_apply, modIqLocalTruncError_apply, modIqEulerStep_apply, hd]
  field_simp [hh]; ring

/-- Uniform quantitative $O(h^3)$ Taylor remainder bound for `modIqLocalTruncError` on $[a, b]$
for any $C^4$ IVP solution (line 417). -/
theorem abs_modIqLocalTruncError_sub_taylorMain_le {f : ℝ → ℝ → ℝ} {a b u₀ M : ℝ}
    {u : ℝ → ℝ} (hab : a < b) (hu : ContDiffOn ℝ 4 u (Set.Icc a b))
    (hivp : IsIvpSolutionOn f a b u₀ u) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ epsSq : ℝ, |epsSq| ≤ M →
      ∀ {h : ℝ}, h ≠ 0 → t + h ∈ Set.Icc a b →
        |modIqLocalTruncError u f epsSq h t -
          modIqTruncTaylorMain (u t) (derivWithin u (Set.Icc a b) t)
            (iteratedDerivWithin 2 u (Set.Icc a b) t)
            (iteratedDerivWithin 3 u (Set.Icc a b) t) epsSq h| ≤ C * |h| ^ 3 := by
  have hud := uniqueDiffOn_Icc hab
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := exists_max_abs_on_Icc hab.le
    (hu.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hud)
  obtain ⟨M₄, _, hM₄⟩ := exists_max_abs_on_Icc hab.le
    (hu.continuousOn_iteratedDerivWithin (m := 4) le_rfl hud)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
  refine ⟨M₄ / 24 + M₁ * M ^ 2 * (b - a) * (1 + M * (b - a) ^ 2 / 2), by positivity,
    fun t ht epsSq heps h hh hth ↦ ?_⟩
  rw [modIqLocalTruncError_sub_taylor3_eq u f hh (hivp.derivWithin_eq hab ht).symm]
  have htay := abs_sub_taylor_sum_div_le (n := 3) hu hM₄ ht hth hh
  rw [taylor_sum_three] at htay
  simp only [iteratedDerivWithin_zero, iteratedDerivWithin_one, Nat.reduceAdd] at htay
  rw [show ((4 : ℕ)! : ℝ) = 24 by norm_num [Nat.factorial]] at htay
  have hh_le : |h| ≤ b - a := abs_le.mpr ⟨by linarith [ht.2, hth.1], by linarith [ht.1, hth.2]⟩
  have h1' : |derivWithin u (Set.Icc a b) t| ≤ M₁ := by
    simpa [iteratedDerivWithin_one] using hM₁ t ht
  have hrem_fac : |1 + epsSq * h ^ 2 / 2| ≤ 1 + M * (b - a) ^ 2 / 2 := by
    calc |1 + epsSq * h ^ 2 / 2| ≤ |1| + |epsSq * h ^ 2 / 2| := abs_add_le _ _
      _ = 1 + |epsSq| * |h| ^ 2 / 2 := by rw [abs_one, abs_div, abs_mul, abs_pow, abs_two]
      _ ≤ 1 + M * (b - a) ^ 2 / 2 := by gcongr
  have hrem : |derivWithin u (Set.Icc a b) t * epsSq ^ 2 * h ^ 4 * (1 + epsSq * h ^ 2 / 2)| ≤
      M₁ * M ^ 2 * (b - a) * (1 + M * (b - a) ^ 2 / 2) * |h| ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
    have hpow4 : |h| ^ 4 ≤ (b - a) * |h| ^ 3 := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right hh_le (pow_nonneg (abs_nonneg h) 3)
    calc |derivWithin u (Set.Icc a b) t| * |epsSq| ^ 2 * |h| ^ 4 * |1 + epsSq * h ^ 2 / 2|
        ≤ M₁ * M ^ 2 * ((b - a) * |h| ^ 3) * (1 + M * (b - a) ^ 2 / 2) := by gcongr
      _ = M₁ * M ^ 2 * (b - a) * (1 + M * (b - a) ^ 2 / 2) * |h| ^ 3 := by ring
  linarith [abs_add_le
    ((u (t + h) - (u t + h * derivWithin u (Set.Icc a b) t +
      h ^ 2 * (iteratedDerivWithin 2 u (Set.Icc a b) t / 2) +
      h ^ 3 * (iteratedDerivWithin 3 u (Set.Icc a b) t / 6))) / h)
    (derivWithin u (Set.Icc a b) t * epsSq ^ 2 * h ^ 4 * (1 + epsSq * h ^ 2 / 2))]

/-- Asymptotic $O(h^k)$ bound ($k \le 4$) for the $O(h^4)$ polynomial remainder of
`modIqLocalTruncError` with fixed `epsSq`. -/
theorem modIq_rem_isBigO (u : ℝ → ℝ) (t epsSq : ℝ) {k : ℕ} (hk : k ≤ 4) :
    (fun h : ℝ ↦ deriv u t * epsSq ^ 2 * h ^ 4 * (1 + epsSq * h ^ 2 / 2)) =O[𝓝[≠] 0]
      fun h ↦ h ^ k := by
  have hc : Continuous (fun h : ℝ ↦ deriv u t * epsSq ^ 2 * (1 + epsSq * h ^ 2 / 2)) := by
    fun_prop
  obtain ⟨M, _, hev⟩ := tendsto_eventually_abs_le ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  have h4 : (fun h : ℝ ↦ deriv u t * epsSq ^ 2 * h ^ 4 * (1 + epsSq * h ^ 2 / 2)) =O[𝓝[≠] 0]
      fun h ↦ h ^ 4 := by
    refine Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩
    filter_upwards [hev] with h hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show deriv u t * epsSq ^ 2 * h ^ 4 * (1 + epsSq * h ^ 2 / 2) =
        deriv u t * epsSq ^ 2 * (1 + epsSq * h ^ 2 / 2) * h ^ 4 by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  exact h4.trans (pow_isBigO_pow_of_le hk)

/-- Pointwise asymptotic $O(h^3)$ Taylor expansion of `modIqLocalTruncError` as $h \to 0$
within $\mathcal{N}[\ne] 0$ for any $C^4$ solution (line 417). -/
theorem modIqLocalTruncError_sub_taylorMain_isBigO {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 4 u t) (hd : HasDerivAt u (f t (u t)) t) (epsSq : ℝ) :
    (fun h ↦ modIqLocalTruncError u f epsSq h t -
      modIqTruncTaylorMain (u t) (deriv u t) (iteratedDeriv 2 u t) (iteratedDeriv 3 u t)
        epsSq h) =O[𝓝[≠] 0] fun h ↦ h ^ 3 := by
  have htay : (fun h ↦ (u (t + h) - (u t + h * deriv u t + h ^ 2 * (iteratedDeriv 2 u t / 2) +
      h ^ 3 * (iteratedDeriv 3 u t / 6))) / h) =O[𝓝[≠] 0] fun h ↦ h ^ 3 := by
    simpa [taylor_sum_three] using sub_taylor_sum_div_isBigO (n := 3) hu
  refine (htay.add (modIq_rem_isBigO u t epsSq (by omega))).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (modIqLocalTruncError_sub_taylor3_eq u f hh hd.deriv.symm).symm

/-! ### 4. Non-Vacuity Sanity Check -/

/-- Non-vacuity sanity check: `Real.exp` satisfies the uniform $O(h)$ bound on $[0, 1]$ and
pointwise $O(h)$ consistency at $t = 0$ for `iqLocalTruncError`. -/
theorem iq_first_order_exp_sanity :
    (∃ C ≥ 0, ∀ t ∈ Set.Icc 0 1, ∀ epsSq : ℝ, |epsSq| ≤ 1 →
      ∀ {h : ℝ}, h ≠ 0 → t + h ∈ Set.Icc 0 1 → |epsSq * h ^ 2| ≤ 1 / 2 →
        |iqLocalTruncError Real.exp (fun _ y ↦ y) epsSq h t| ≤ C * |h|) ∧
    (fun h ↦ iqLocalTruncError Real.exp (fun _ y ↦ y) 1 h 0) =O[𝓝[≠] 0] fun h ↦ h := by
  have hcd2 : ContDiffOn ℝ 2 Real.exp (Set.Icc 0 1) :=
    (Real.contDiff_exp.of_le le_top).contDiffOn
  have hivp : IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp :=
    isIvpSolutionOn_iff.mpr
      ⟨Real.exp_zero, fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt⟩
  refine ⟨abs_iqLocalTruncError_le_of_contDiffOn zero_lt_one hcd2 hivp zero_le_one, ?_⟩
  have h2 : ContDiffAt ℝ 2 Real.exp 0 := (Real.contDiff_exp.of_le le_top).contDiffAt
  exact iqLocalTruncError_isBigO h2 (Real.hasDerivAt_exp 0) 1

end Papers.arxiv_2105_05446

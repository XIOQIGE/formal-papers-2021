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

public import Papers.arxiv_2105_05446.AdaptiveParametersAndRollouts
public import Papers.arxiv_2105_05446.IqConsistency

import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Optimal Shape Parameters and Backward-Difference Consistency of IQ-RBF Euler (`arXiv:2105.05446`)

This module formalizes the optimal $O(h^2)$, $O(h^3)$, and $O(h^4)$ shape parameters, the
consistency/inconsistency dichotomy, and the backward-difference $O(h^2)$ consistency for the
adaptive and modified IQ-RBF Euler methods from Section 3.2 (``) and Table 1
(``) of Samala Rathan and Deepit Shah, *Construction and comparative study of Euler
method with adaptive IQ and IMQ-RBFs* (`arXiv:2105.05446`,
`Adaptive-Euler.tex`).

## Main declarations

* **$O(h^2)$ and $O(h^3)$ optimal parameters**: `iqLocalTruncError_isBigO_sq_of_annihilate`,
  `iqLocalTruncError_opt2_isBigO`, `modIqLocalTruncError_opt2_isBigO`,
  `abs_iqLocalTruncError_opt2_le`, `iqOptParam3`, `iqOptParam3_zero_step`,
  `tendsto_iqOptParam3_zero`, `iqOptParam3_annihilates`, `iqLocalTruncError_opt3_isBigO`.
* **$O(h^4)$ parameters and dichotomy (lines 384–398)**: `iqEpsSqPlus`, `iqEpsSqMinus`,
  `iqEpsSqPlus_eq_zero`, `iqEpsSqMinus_eq_zero`, `tendsto_iqEpsSqPlus_of_pos`,
  `tendsto_mul_sq_iqEpsSqMinus_of_pos`, `tendsto_iqEpsSqMinus_of_neg`,
  `tendsto_mul_sq_iqEpsSqPlus_of_neg`, `not_tendsto_iqLocalTruncError_of_tendsto_mul_sq`,
  `iqLocalTruncError_opt4_isBigO_of_pos`, `iqLocalTruncError_opt4_tendsto_zero_of_pos`,
  `not_tendsto_iqLocalTruncError_opt4_neg_of_pos`, `iqLocalTruncError_opt4_isBigO_of_neg`,
  `iqLocalTruncError_opt4_tendsto_zero_of_neg`, `not_tendsto_iqLocalTruncError_opt4_pos_of_neg`.
* **Backward-difference $O(h^2)$ consistency (lines 425, 429 & Table 1 Row 5)**:
  `iqLocalTruncError_fd_isBigO`, `modIqLocalTruncError_fd_isBigO`,
  `modIqFdStep_localTruncError_isBigO`.

## Source correspondence

`Adaptive-Euler.tex` (``, Section 3.2):
* Lines 370–373, 419–422 ($O(h^2)$): `iqLocalTruncError_opt2_isBigO`,
  `modIqLocalTruncError_opt2_isBigO`, `abs_iqLocalTruncError_opt2_le`.
* Repaired lines 374–381 ($O(h^3)$): `iqOptParam3`, `tendsto_iqOptParam3_zero`,
  `iqLocalTruncError_opt3_isBigO`.
* Lines 382–398 ($O(h^4)$ dichotomy): `iqEpsSqPlus`, `iqEpsSqMinus`,
  `iqLocalTruncError_opt4_tendsto_zero_of_pos`, `not_tendsto_iqLocalTruncError_opt4_neg_of_pos`,
  `iqLocalTruncError_opt4_tendsto_zero_of_neg`, `not_tendsto_iqLocalTruncError_opt4_pos_of_neg`.
* Lines 425, 429 & Table 1 (FD $O(h^2)$): `iqLocalTruncError_fd_isBigO`,
  `modIqLocalTruncError_fd_isBigO`, `modIqFdStep_localTruncError_isBigO`.

## Formalization Notes

* Line 376 ($O(h^3)$ optimal shape parameter, `arXiv:2105.05446`): the source prints the
  denominator as $u_n - h u_n'' / 2$, whereas annihilating the $h^1$ and $h^2$ coefficients of
  $\tau_n$ requires $u_n - h u_n' / 2$ (`iqOptParam3`, `iqLocalTruncError_opt3_isBigO`).
* Line 380 (limit of the $O(h^3)$ shape parameter, `arXiv:2105.05446`): the source evaluates
  $\lim_{h \to 0} \varepsilon_n^2 = -u_n'' / (2 u_n)$ using the IMQ formula
  $-(3 u_n'' + h u_n''') / (3 (u_n + h u_n'))$ from Section 3.1 (whose limit is $-u_n'' / u_n$)
  instead of `iqOptParam3`, which converges to $-u_n'' / (2 u_n)$ (`tendsto_iqOptParam3_zero`).
-/

public section

namespace Papers.arxiv_2105_05446

open Filter
open scoped Nat Topology

/-! ### 1. Second-Order Optimal Shape Parameter (``, Lines 372, 421) -/

/-- Whenever a shape parameter $\varepsilon^2$ annihilates the $O(h)$ coefficient
$u''(t) / 2 + u(t) \varepsilon^2 = 0$, the IQ-RBF Euler local truncation error is
$O(h^2)$ as $h \to 0$ within $\mathcal{N}[\ne] 0$. -/
theorem iqLocalTruncError_isBigO_sq_of_annihilate {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t epsSq : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hd : HasDerivAt u (f t (u t)) t)
    (hcanc : iteratedDeriv 2 u t / 2 + u t * epsSq = 0) :
    (fun h ↦ iqLocalTruncError u f epsSq h t) =O[𝓝[≠] 0] fun h ↦ h ^ 2 := by
  have heps : ∃ M ≥ 0, ∀ᶠ _h in 𝓝[≠] (0 : ℝ), |epsSq| ≤ M :=
    ⟨|epsSq|, abs_nonneg _, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩
  have htay : (fun h ↦ (u (t + h) - (u t + h * deriv u t +
      h ^ 2 * (iteratedDeriv 2 u t / 2))) / h) =O[𝓝[≠] 0] fun h ↦ h ^ 2 := by
    simpa [taylor_sum_two] using sub_taylor_sum_div_isBigO (n := 2) hu
  have hmid : (fun h : ℝ ↦ (deriv u t * epsSq / 2) * h ^ 2) =O[𝓝[≠] 0] fun h ↦ h ^ 2 :=
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) _).const_mul_left _
  have hinv : (fun h ↦ u t * epsSq ^ 2 * h ^ 3 / (1 + epsSq * h ^ 2)) =O[𝓝[≠] 0] fun h ↦ h ^ 2 :=
    (inv_term_isBigO heps (u t) 2 3).trans (pow_isBigO_pow_of_le (n := 2) (m := 3) (by omega))
  refine ((htay.sub hmid).sub hinv).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, eventually_abs_mul_sq_le_half heps] with h hh hhalf
  have hde := iqLocalTruncError_sub_taylor2_eq u f hh (one_add_ne_zero_of_abs_le hhalf)
    hd.deriv.symm (u2 := iteratedDeriv 2 u t)
  rw [hcanc, mul_zero, sub_zero] at hde; simpa only [mul_pow] using hde.symm

/-- Second-order consistency: when $u(t) \ne 0$ and
$\varepsilon^2 = \mathrm{iqParamC1}(u(t), u''(t)) = -u''(t) / (2 u(t))$,
`iqLocalTruncError` is $O(h^2)$ (Section 3.2, line 372). -/
theorem iqLocalTruncError_opt2_isBigO {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hd : HasDerivAt u (f t (u t)) t) (hut : u t ≠ 0) :
    (fun h ↦ iqLocalTruncError u f (iqParamC1 (u t) (iteratedDeriv 2 u t)) h t) =O[𝓝[≠] 0]
      fun h ↦ h ^ 2 := by
  refine iqLocalTruncError_isBigO_sq_of_annihilate hu hd ?_
  rw [iqParamC1_of_ne_zero hut]; field_simp [hut]; ring

/-- Second-order consistency for the modified IQ-RBF Euler method: when $u(t) \ne 0$ and
$\varepsilon^2 = \mathrm{iqParamC1}(u(t), u''(t)) = -u''(t) / (2 u(t))$,
`modIqLocalTruncError` is $O(h^2)$ (Section 3.2, line 421). -/
theorem modIqLocalTruncError_opt2_isBigO {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hd : HasDerivAt u (f t (u t)) t) (hut : u t ≠ 0) :
    (fun h ↦ modIqLocalTruncError u f (iqParamC1 (u t) (iteratedDeriv 2 u t)) h t) =O[𝓝[≠] 0]
      fun h ↦ h ^ 2 := by
  set epsSq := iqParamC1 (u t) (iteratedDeriv 2 u t)
  have hcanc : u t * epsSq + iteratedDeriv 2 u t / 2 = 0 := by
    rw [show epsSq = -iteratedDeriv 2 u t / (2 * u t) from iqParamC1_of_ne_zero hut _]
    field_simp [hut]; ring
  have htay : (fun h ↦ (u (t + h) - (u t + h * deriv u t +
      h ^ 2 * (iteratedDeriv 2 u t / 2))) / h) =O[𝓝[≠] 0] fun h ↦ h ^ 2 := by
    simpa [taylor_sum_two] using sub_taylor_sum_div_isBigO (n := 2) hu
  have hmid : (fun h : ℝ ↦ (deriv u t * epsSq / 2) * h ^ 2) =O[𝓝[≠] 0] fun h ↦ h ^ 2 :=
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) _).const_mul_left _
  refine ((htay.sub hmid).add (modIq_rem_isBigO u t epsSq (by omega))).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hde := modIqLocalTruncError_sub_taylor2_eq u f hh hd.deriv.symm
    (epsSq := epsSq) (u2 := iteratedDeriv 2 u t)
  rw [hcanc, mul_zero, sub_zero] at hde; exact hde.symm

/-- Uniform quantitative $O(h^2)$ bound on $[a, b]$ for `iqLocalTruncError` using `iqParamC1`
when $\lvert u(t) \rvert \ge \delta > 0$ on $[a, b]$ and $u$ is $C^3$. -/
theorem abs_iqLocalTruncError_opt2_le {f : ℝ → ℝ → ℝ} {a b u₀ δ : ℝ}
    {u : ℝ → ℝ} (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hivp : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hu_lb : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ t ∈ Set.Icc a b, ∀ {h : ℝ}, h ≠ 0 → |h| ≤ h₀ →
      t + h ∈ Set.Icc a b →
        |iqLocalTruncError u f
          (iqParamC1 (u t) (iteratedDerivWithin 2 u (Set.Icc a b) t)) h t| ≤ C * |h| ^ 2 := by
  have hud := uniqueDiffOn_Icc hab
  obtain ⟨M₀, hM₀_nonneg, hM₀⟩ := exists_max_abs_on_Icc hab.le
    (hu.continuousOn_iteratedDerivWithin (m := 0) (by norm_num) hud)
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := exists_max_abs_on_Icc hab.le
    (hu.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hud)
  obtain ⟨M₂, hM₂_nonneg, hM₂⟩ := exists_max_abs_on_Icc hab.le
    (hu.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hud)
  obtain ⟨M₃, _, hM₃⟩ := exists_max_abs_on_Icc hab.le
    (hu.continuousOn_iteratedDerivWithin (m := 3) le_rfl hud)
  let M : ℝ := M₂ / (2 * δ)
  let h₀ : ℝ := Real.sqrt (δ / (M₂ + 1))
  have hh₀_pos : 0 < h₀ := Real.sqrt_pos.mpr (div_pos hδ (by linarith))
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
  refine ⟨M₃ / 6 + M₁ * M / 2 + 2 * M₀ * M ^ 2 * (b - a), by positivity, h₀, hh₀_pos,
    fun t ht h hh hhle hth ↦ ?_⟩
  have hut : u t ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ (hu_lb t ht))
  set epsSq := iqParamC1 (u t) (iteratedDerivWithin 2 u (Set.Icc a b) t)
  have heps_eq : epsSq = -iteratedDerivWithin 2 u (Set.Icc a b) t / (2 * u t) :=
    iqParamC1_of_ne_zero hut _
  have heps_bd : |epsSq| ≤ M := by
    rw [heps_eq, abs_div, abs_neg, abs_mul, abs_two]
    exact div_le_div₀ hM₂_nonneg (hM₂ t ht) (by positivity)
      (mul_le_mul_of_nonneg_left (hu_lb t ht) two_pos.le)
  have hhalf : |epsSq * h ^ 2| ≤ 1 / 2 := by
    rw [abs_mul, abs_sq]
    have hsq_le : h ^ 2 ≤ δ / (M₂ + 1) := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg h) hhle 2).trans_eq
        (Real.sq_sqrt (div_nonneg hδ.le (by linarith)))
    calc |epsSq| * h ^ 2 ≤ (M₂ / (2 * δ)) * (δ / (M₂ + 1)) :=
          mul_le_mul heps_bd hsq_le (sq_nonneg h) (by positivity)
      _ = M₂ / (2 * (M₂ + 1)) := by field_simp [hδ.ne']
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  have hcanc : iteratedDerivWithin 2 u (Set.Icc a b) t / 2 + u t * epsSq = 0 := by
    rw [heps_eq]; field_simp [hut]; ring
  have hde := iqLocalTruncError_sub_taylor2_eq u f hh (one_add_ne_zero_of_abs_le hhalf)
    (hivp.derivWithin_eq hab ht).symm (epsSq := epsSq)
    (u2 := iteratedDerivWithin 2 u (Set.Icc a b) t)
  rw [hcanc, mul_zero, sub_zero] at hde; rw [hde]
  have htay := abs_sub_taylor_sum_div_le (n := 2) hu hM₃ ht hth hh
  rw [taylor_sum_two] at htay
  simp only [iteratedDerivWithin_zero, iteratedDerivWithin_one, Nat.reduceAdd] at htay
  rw [show ((3 : ℕ)! : ℝ) = 6 by norm_num [Nat.factorial]] at htay
  have h0' : |u t| ≤ M₀ := by simpa [iteratedDerivWithin_zero] using hM₀ t ht
  have h1' : |derivWithin u (Set.Icc a b) t| ≤ M₁ := by
    simpa [iteratedDerivWithin_one] using hM₁ t ht
  have hh_le : |h| ≤ b - a := abs_le.mpr ⟨by linarith [ht.2, hth.1], by linarith [ht.1, hth.2]⟩
  have hmid : |(derivWithin u (Set.Icc a b) t * epsSq / 2) * h ^ 2| ≤ M₁ * M / 2 * |h| ^ 2 := by
    rw [abs_mul, abs_div, abs_mul, abs_two, abs_pow]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul h1' heps_bd (abs_nonneg _) hM₁_nonneg) two_pos.le)
      (sq_nonneg _)
  have hrem : |u t * epsSq ^ 2 * h ^ 3 / (1 + epsSq * h ^ 2)| ≤
      2 * M₀ * M ^ 2 * (b - a) * |h| ^ 2 := by
    have hinv := abs_inv_term_le (k := 2) (m := 3) hM₀_nonneg h0' heps_bd hhalf
    have hpow3 : |h| ^ 3 ≤ (b - a) * |h| ^ 2 := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right hh_le (sq_nonneg _)
    exact (hinv.trans (mul_le_mul_of_nonneg_left hpow3 (by positivity))).trans_eq (by ring)
  linarith [abs_sub_le_add
    ((u (t + h) - (u t + h * derivWithin u (Set.Icc a b) t +
      h ^ 2 * (iteratedDerivWithin 2 u (Set.Icc a b) t / 2))) / h -
      derivWithin u (Set.Icc a b) t * epsSq / 2 * h ^ 2)
    (u t * epsSq ^ 2 * h ^ 3 / (1 + epsSq * h ^ 2)),
    abs_sub_le_add ((u (t + h) - (u t + h * derivWithin u (Set.Icc a b) t +
      h ^ 2 * (iteratedDerivWithin 2 u (Set.Icc a b) t / 2))) / h)
      (derivWithin u (Set.Icc a b) t * epsSq / 2 * h ^ 2)]

/-! ### 2. Third-Order Optimal Shape Parameter (Repaired Lines 376–380) -/

/-- Optimal shape parameter $\varepsilon_n^2$ for third-order accuracy of the IQ-RBF Euler
method (Section 3.2, repaired line 376): $-(u'' / 2 + h u''' / 6) / (u - h u' / 2)$. -/
noncomputable def iqOptParam3 (u u' u'' u''' h : ℝ) : ℝ :=
  -(u'' / 2 + h * u''' / 6) / (u - h * u' / 2)

/-- Definitional unfolding of `iqOptParam3`. -/
theorem iqOptParam3_def (u u' u'' u''' : ℝ) :
    iqOptParam3 u u' u'' u''' = fun h ↦ -(u'' / 2 + h * u''' / 6) / (u - h * u' / 2) := by rfl

/-- Evaluation formula for `iqOptParam3`. -/
@[simp, grind =]
theorem iqOptParam3_apply (u u' u'' u''' h : ℝ) :
    iqOptParam3 u u' u'' u''' h = -(u'' / 2 + h * u''' / 6) / (u - h * u' / 2) := by rfl

/-- At $h = 0$, `iqOptParam3` reduces to $-u'' / (2 u)$. -/
theorem iqOptParam3_zero_step (u u' u'' u''' : ℝ) :
    iqOptParam3 u u' u'' u''' 0 = -u'' / (2 * u) := by rw [iqOptParam3_apply]; ring

/-- As $h \to 0$, `iqOptParam3 u u' u'' u''' h` converges to $-u'' / (2 u)$ whenever $u \ne 0$
(Section 3.2, repaired line 380). -/
theorem tendsto_iqOptParam3_zero {u : ℝ} (hu : u ≠ 0) (u' u'' u''' : ℝ) :
    Tendsto (fun h ↦ iqOptParam3 u u' u'' u''' h) (𝓝 0) (𝓝 (-u'' / (2 * u))) := by
  have hnum : Tendsto (fun h : ℝ ↦ -(u'' / 2 + h * u''' / 6)) (𝓝 0) (𝓝 (-(u'' / 2))) := by
    have hc : Continuous (fun h : ℝ ↦ -(u'' / 2 + h * u''' / 6)) := by fun_prop
    simpa using hc.tendsto 0
  have hden : Tendsto (fun h : ℝ ↦ u - h * u' / 2) (𝓝 0) (𝓝 u) := by
    have hc : Continuous (fun h : ℝ ↦ u - h * u' / 2) := by fun_prop
    simpa using hc.tendsto 0
  have hdiv : Tendsto (fun h : ℝ ↦ -(u'' / 2 + h * u''' / 6) / (u - h * u' / 2)) (𝓝 0)
      (𝓝 (-(u'' / 2) / u)) := hnum.div hden hu
  simpa [iqOptParam3_apply, div_div, mul_comm 2 u, neg_div] using hdiv

/-- Whenever $u - h u' / 2 \ne 0$, `iqOptParam3` annihilates the $h^1$ and $h^2$ terms of
`iqTruncTaylorMain`. -/
theorem iqOptParam3_annihilates {u u' u'' u''' h : ℝ} (hden : u - h * u' / 2 ≠ 0) :
    h * (u'' / 2 + u * iqOptParam3 u u' u'' u''' h) +
      h ^ 2 * (u''' / 6 - u' * iqOptParam3 u u' u'' u''' h / 2) = 0 := by
  have hfact : h * (u'' / 2 + u * iqOptParam3 u u' u'' u''' h) +
      h ^ 2 * (u''' / 6 - u' * iqOptParam3 u u' u'' u''' h / 2) =
      h * ((u'' / 2 + h * u''' / 6) + (u - h * u' / 2) * iqOptParam3 u u' u'' u''' h) := by ring
  rw [hfact, iqOptParam3_apply, mul_div_cancel₀ _ hden]; ring

/-- Third-order consistency: when $u(t) \ne 0$, choosing `iqOptParam3` yields
`iqLocalTruncError =O[𝓝[≠] 0] (fun h ↦ h ^ 3)` (Section 3.2). -/
theorem iqLocalTruncError_opt3_isBigO {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 4 u t) (hd : HasDerivAt u (f t (u t)) t) (hut : u t ≠ 0) :
    (fun h ↦ iqLocalTruncError u f
      (iqOptParam3 (u t) (deriv u t) (iteratedDeriv 2 u t) (iteratedDeriv 3 u t) h) h t)
      =O[𝓝[≠] 0] fun h ↦ h ^ 3 := by
  let epsSq : ℝ → ℝ := fun h ↦
    iqOptParam3 (u t) (deriv u t) (iteratedDeriv 2 u t) (iteratedDeriv 3 u t) h
  have hlim : Tendsto epsSq (𝓝[≠] 0) (𝓝 (-iteratedDeriv 2 u t / (2 * u t))) :=
    (tendsto_iqOptParam3_zero hut _ _ _).mono_left nhdsWithin_le_nhds
  have heps := tendsto_eventually_abs_le hlim
  have hden_lim : Tendsto (fun h : ℝ ↦ u t - h * deriv u t / 2) (𝓝[≠] 0) (𝓝 (u t)) := by
    have hc : Continuous (fun h : ℝ ↦ u t - h * deriv u t / 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have htay : (fun h ↦ (u (t + h) - (u t + h * deriv u t + h ^ 2 * (iteratedDeriv 2 u t / 2) +
      h ^ 3 * (iteratedDeriv 3 u t / 6))) / h) =O[𝓝[≠] 0] fun h ↦ h ^ 3 := by
    simpa [taylor_sum_three] using sub_taylor_sum_div_isBigO (n := 3) hu
  refine (htay.sub (inv_term_isBigO heps (u t) 2 3)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, eventually_abs_mul_sq_le_half heps,
    hden_lim.eventually_ne hut] with h hh hhalf hden
  have hde := iqLocalTruncError_sub_taylor3_eq u f hh (one_add_ne_zero_of_abs_le hhalf)
    hd.deriv.symm (epsSq := epsSq h) (u2 := iteratedDeriv 2 u t) (u3 := iteratedDeriv 3 u t)
  rw [iqOptParam3_annihilates hden, sub_zero] at hde; simpa only [mul_pow] using hde.symm

/-! ### 3. Fourth-Order Shape Parameters and Consistency Dichotomy (Lines 384–398) -/

/-- First root $\varepsilon_n^{2+}$ of the quadratic condition annihilating the $h^1$, $h^2$, and
$h^3$ truncation error terms (Section 3.2, line 384). -/
noncomputable def iqEpsSqPlus (u u' u'' u''' u4 h : ℝ) : ℝ :=
  ((u - h * u' / 2) - Real.sqrt ((u - h * u' / 2) ^ 2 +
    4 * (h ^ 2 * u) * (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24))) / (2 * h ^ 2 * u)

/-- Definitional unfolding of `iqEpsSqPlus`. -/
theorem iqEpsSqPlus_def (u u' u'' u''' u4 : ℝ) :
    iqEpsSqPlus u u' u'' u''' u4 = fun h ↦
      ((u - h * u' / 2) - Real.sqrt ((u - h * u' / 2) ^ 2 +
        4 * (h ^ 2 * u) * (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24))) / (2 * h ^ 2 * u) := by rfl

/-- Evaluation formula for `iqEpsSqPlus`. -/
@[simp, grind =]
theorem iqEpsSqPlus_apply (u u' u'' u''' u4 h : ℝ) :
    iqEpsSqPlus u u' u'' u''' u4 h =
      ((u - h * u' / 2) - Real.sqrt ((u - h * u' / 2) ^ 2 +
        4 * (h ^ 2 * u) * (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24))) / (2 * h ^ 2 * u) := by rfl

/-- Second root $\varepsilon_n^{2-}$ of the quadratic condition annihilating the $h^1$, $h^2$, and
$h^3$ truncation error terms (Section 3.2, line 387). -/
noncomputable def iqEpsSqMinus (u u' u'' u''' u4 h : ℝ) : ℝ :=
  ((u - h * u' / 2) + Real.sqrt ((u - h * u' / 2) ^ 2 +
    4 * (h ^ 2 * u) * (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24))) / (2 * h ^ 2 * u)

/-- Definitional unfolding of `iqEpsSqMinus`. -/
theorem iqEpsSqMinus_def (u u' u'' u''' u4 : ℝ) :
    iqEpsSqMinus u u' u'' u''' u4 = fun h ↦
      ((u - h * u' / 2) + Real.sqrt ((u - h * u' / 2) ^ 2 +
        4 * (h ^ 2 * u) * (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24))) / (2 * h ^ 2 * u) := by rfl

/-- Evaluation formula for `iqEpsSqMinus`. -/
@[simp, grind =]
theorem iqEpsSqMinus_apply (u u' u'' u''' u4 h : ℝ) :
    iqEpsSqMinus u u' u'' u''' u4 h =
      ((u - h * u' / 2) + Real.sqrt ((u - h * u' / 2) ^ 2 +
        4 * (h ^ 2 * u) * (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24))) / (2 * h ^ 2 * u) := by rfl

/-- Quadratic root identity for `iqEpsSqPlus` when the discriminant is nonnegative, $h \ne 0$,
and $u \ne 0$. -/
theorem iqEpsSqPlus_eq_zero {u u' u'' u''' u4 h : ℝ}
    (hD : 0 ≤ (u - h * u' / 2) ^ 2 + 4 * (h ^ 2 * u) * (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24))
    (hh : h ≠ 0) (hu : u ≠ 0) :
    (h ^ 2 * u) * (iqEpsSqPlus u u' u'' u''' u4 h) ^ 2 -
        (u - h * u' / 2) * iqEpsSqPlus u u' u'' u''' u4 h -
        (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24) = 0 := by
  rw [iqEpsSqPlus_apply]
  set B := u - h * u' / 2; set C := u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24
  set s := Real.sqrt (B ^ 2 + 4 * (h ^ 2 * u) * C)
  have hsq : s ^ 2 = B ^ 2 + 4 * (h ^ 2 * u) * C := Real.sq_sqrt hD
  field_simp [hh, hu]; linear_combination hsq

/-- Quadratic root identity for `iqEpsSqMinus` when the discriminant is nonnegative, $h \ne 0$,
and $u \ne 0$. -/
theorem iqEpsSqMinus_eq_zero {u u' u'' u''' u4 h : ℝ}
    (hD : 0 ≤ (u - h * u' / 2) ^ 2 + 4 * (h ^ 2 * u) * (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24))
    (hh : h ≠ 0) (hu : u ≠ 0) :
    (h ^ 2 * u) * (iqEpsSqMinus u u' u'' u''' u4 h) ^ 2 -
        (u - h * u' / 2) * iqEpsSqMinus u u' u'' u''' u4 h -
        (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24) = 0 := by
  rw [iqEpsSqMinus_apply]
  set B := u - h * u' / 2; set C := u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24
  set s := Real.sqrt (B ^ 2 + 4 * (h ^ 2 * u) * C)
  have hsq : s ^ 2 = B ^ 2 + 4 * (h ^ 2 * u) * C := Real.sq_sqrt hD
  field_simp [hh, hu]; linear_combination hsq

private lemma iqEpsSqDisc_tendsto_sq (u u' u'' u''' u4 : ℝ) :
    Tendsto (fun h : ℝ ↦ (u - h * u' / 2) ^ 2 +
        4 * (h ^ 2 * u) * (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24))
      (𝓝[≠] 0) (𝓝 (u ^ 2)) := by
  have hc : Continuous (fun h : ℝ ↦ (u - h * u' / 2) ^ 2 +
      4 * (h ^ 2 * u) * (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24)) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma iqEpsSq_B_and_sgnSqrt_tendsto {u sgn : ℝ} (hsgn2 : sgn ^ 2 = 1)
    (hsgn : sgn * u = |u|) (u' u'' u''' u4 : ℝ) :
    Tendsto (fun h : ℝ ↦ u - h * u' / 2) (𝓝[≠] 0) (𝓝 u) ∧
    Tendsto (fun h : ℝ ↦ sgn * Real.sqrt ((u - h * u' / 2) ^ 2 +
        4 * (h ^ 2 * u) * (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24)))
      (𝓝[≠] 0) (𝓝 u) := by
  have hB : Continuous (fun h : ℝ ↦ u - h * u' / 2) := by fun_prop
  refine ⟨by simpa using (hB.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
  have h0 := ((Real.continuous_sqrt.tendsto (u ^ 2)).comp
    (iqEpsSqDisc_tendsto_sq u u' u'' u''' u4)).const_mul sgn
  have hlim : sgn * Real.sqrt (u ^ 2) = u := by
    rw [Real.sqrt_sq_eq_abs, ← hsgn]; linear_combination u * hsgn2
  simpa [Function.comp_def, hlim] using h0

private lemma tendsto_iqEpsSq_signed_limit {u sgn : ℝ} (hsgn2 : sgn ^ 2 = 1) (hsgn : sgn * u = |u|)
    (hu : u ≠ 0) (u' u'' u''' u4 : ℝ) :
    Tendsto (fun h ↦ ((u - h * u' / 2) - sgn * Real.sqrt ((u - h * u' / 2) ^ 2 +
        4 * (h ^ 2 * u) * (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24))) / (2 * h ^ 2 * u))
      (𝓝[≠] 0) (𝓝 (-u'' / (2 * u))) := by
  let B : ℝ → ℝ := fun h ↦ u - h * u' / 2
  let C : ℝ → ℝ := fun h ↦ u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24
  let D : ℝ → ℝ := fun h ↦ (B h) ^ 2 + 4 * (h ^ 2 * u) * C h
  obtain ⟨hB, hS⟩ := iqEpsSq_B_and_sgnSqrt_tendsto hsgn2 hsgn u' u'' u''' u4
  have hC : Tendsto C (𝓝[≠] 0) (𝓝 (u'' / 2)) := by
    have hc : Continuous C := by fun_prop
    simpa [C] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun h ↦ B h + sgn * Real.sqrt (D h)) (𝓝[≠] 0) (𝓝 (2 * u)) := by
    simpa [two_mul] using hB.add hS
  have hdiv : Tendsto (fun h ↦ -2 * C h / (B h + sgn * Real.sqrt (D h))) (𝓝[≠] 0)
      (𝓝 (-u'' / (2 * u))) := by
    have h0 := (hC.const_mul (-2)).div hsum (mul_ne_zero two_ne_zero hu)
    rwa [show -2 * (u'' / 2) / (2 * u) = -u'' / (2 * u) by ring] at h0
  have hD_pos : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 0 < D h :=
    (iqEpsSqDisc_tendsto_sq u u' u'' u''' u4).eventually (lt_mem_nhds (sq_pos_iff.mpr hu))
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hD_pos,
    hsum.eventually_ne (b₂ := 0) (mul_ne_zero two_ne_zero hu)] with h hh hD hsne
  have hh0 : h ≠ 0 := hh
  change -2 * C h / (B h + sgn * Real.sqrt (D h)) = (B h - sgn * Real.sqrt (D h)) / (2 * h ^ 2 * u)
  rw [div_eq_div_iff hsne (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hh0)) hu)]
  have hprod : (B h - sgn * Real.sqrt (D h)) * (B h + sgn * Real.sqrt (D h)) =
      -4 * h ^ 2 * u * C h := by
    rw [mul_comm, ← sq_sub_sq, mul_pow, hsgn2, one_mul, Real.sq_sqrt hD.le]; dsimp [D]; ring
  linear_combination -hprod

private lemma tendsto_mul_sq_iqEpsSq_signed {u sgn : ℝ} (hsgn2 : sgn ^ 2 = 1)
    (hsgn : sgn * u = |u|) (hu : u ≠ 0) (u' u'' u''' u4 : ℝ) :
    Tendsto (fun h ↦ h ^ 2 * (((u - h * u' / 2) + sgn * Real.sqrt ((u - h * u' / 2) ^ 2 +
        4 * (h ^ 2 * u) * (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24))) / (2 * h ^ 2 * u)))
      (𝓝[≠] 0) (𝓝 1) := by
  let B : ℝ → ℝ := fun h ↦ u - h * u' / 2
  let D : ℝ → ℝ := fun h ↦ (B h) ^ 2 +
    4 * (h ^ 2 * u) * (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24)
  obtain ⟨hB, hS⟩ := iqEpsSq_B_and_sgnSqrt_tendsto hsgn2 hsgn u' u'' u''' u4
  have hdiv : Tendsto (fun h ↦ (B h + sgn * Real.sqrt (D h)) / (2 * u)) (𝓝[≠] 0) (𝓝 1) := by
    have h0 := (hB.add hS).div_const (2 * u)
    rwa [show (u + u) / (2 * u) = 1 by rw [← two_mul, div_self (mul_ne_zero two_ne_zero hu)]]
      at h0
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := hh
  change (B h + sgn * Real.sqrt (D h)) / (2 * u) =
    h ^ 2 * ((B h + sgn * Real.sqrt (D h)) / (2 * h ^ 2 * u))
  field_simp [hh0, hu]

/-- For $u > 0$, `iqEpsSqPlus` converges to $-u'' / (2 u)$ as $h \to 0$ within $\mathcal{N}[\ne] 0$
(Section 3.2, line 391). -/
theorem tendsto_iqEpsSqPlus_of_pos {u : ℝ} (hu : 0 < u) (u' u'' u''' u4 : ℝ) :
    Tendsto (fun h ↦ iqEpsSqPlus u u' u'' u''' u4 h) (𝓝[≠] 0) (𝓝 (-u'' / (2 * u))) := by
  simpa only [iqEpsSqPlus_apply, one_mul] using
    tendsto_iqEpsSq_signed_limit (sgn := 1) (one_pow 2) (by rw [one_mul, abs_of_pos hu]) hu.ne'
      u' u'' u''' u4

/-- For $u > 0$, $h^2 \cdot \mathrm{iqEpsSqMinus}$ converges to $1$ as $h \to 0$ within
$\mathcal{N}[\ne] 0$ (Section 3.2, line 396). -/
theorem tendsto_mul_sq_iqEpsSqMinus_of_pos {u : ℝ} (hu : 0 < u) (u' u'' u''' u4 : ℝ) :
    Tendsto (fun h ↦ h ^ 2 * iqEpsSqMinus u u' u'' u''' u4 h) (𝓝[≠] 0) (𝓝 1) := by
  simpa only [iqEpsSqMinus_apply, one_mul] using
    tendsto_mul_sq_iqEpsSq_signed (sgn := 1) (one_pow 2) (by rw [one_mul, abs_of_pos hu]) hu.ne'
      u' u'' u''' u4

/-- For $u < 0$, `iqEpsSqMinus` converges to $-u'' / (2 u)$ as $h \to 0$ within $\mathcal{N}[\ne] 0$
(Section 3.2). -/
theorem tendsto_iqEpsSqMinus_of_neg {u : ℝ} (hu : u < 0) (u' u'' u''' u4 : ℝ) :
    Tendsto (fun h ↦ iqEpsSqMinus u u' u'' u''' u4 h) (𝓝[≠] 0) (𝓝 (-u'' / (2 * u))) := by
  have h := tendsto_iqEpsSq_signed_limit (sgn := -1) (by norm_num)
    (by rw [neg_one_mul, abs_of_neg hu]) hu.ne u' u'' u''' u4
  simpa only [iqEpsSqMinus_apply, neg_mul, one_mul, sub_neg_eq_add] using h

/-- For $u < 0$, $h^2 \cdot \mathrm{iqEpsSqPlus}$ converges to $1$ as $h \to 0$ within
$\mathcal{N}[\ne] 0$ (Section 3.2). -/
theorem tendsto_mul_sq_iqEpsSqPlus_of_neg {u : ℝ} (hu : u < 0) (u' u'' u''' u4 : ℝ) :
    Tendsto (fun h ↦ h ^ 2 * iqEpsSqPlus u u' u'' u''' u4 h) (𝓝[≠] 0) (𝓝 1) := by
  have h := tendsto_mul_sq_iqEpsSq_signed (sgn := -1) (by norm_num)
    (by rw [neg_one_mul, abs_of_neg hu]) hu.ne u' u'' u''' u4
  simpa only [iqEpsSqPlus_apply, neg_mul, one_mul, ← sub_eq_add_neg] using h

/-- General inconsistency principle for `iqLocalTruncError`: if $u$ is continuous at $t$ with
$u(t) \ne 0$ and $h^2 \varepsilon^2(h) \to 1$ as $h \to 0$ ($h \ne 0$), then
$h\,\tau_{\mathrm{IQ}} \to u(t) / 2 \ne 0$, so `iqLocalTruncError` fails to converge to $0$. -/
theorem not_tendsto_iqLocalTruncError_of_tendsto_mul_sq {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    {epsSq : ℝ → ℝ} (hu : ContinuousAt u t) (hut : u t ≠ 0)
    (heps : Tendsto (fun h ↦ h ^ 2 * epsSq h) (𝓝[≠] 0) (𝓝 1)) :
    ¬ Tendsto (fun h ↦ iqLocalTruncError u f (epsSq h) h t) (𝓝[≠] 0) (𝓝 0) := by
  have hs : Tendsto (fun h ↦ epsSq h * h ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [mul_comm] using heps
  have h1 : Tendsto (fun h ↦ 1 + epsSq h * h ^ 2) (𝓝[≠] 0) (𝓝 2) := by
    simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add hs
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hu_shift : Tendsto (fun h ↦ u (t + h) - u t) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun h : ℝ ↦ u (t + h) - u t) 0 :=
      ((by simpa using hu : ContinuousAt u (t + 0)).comp
        (by fun_prop : ContinuousAt (fun h : ℝ ↦ t + h) 0)).sub continuousAt_const
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hmid : Tendsto (fun h ↦ (2 + epsSq h * h ^ 2) * h * f t (u t) / 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using
      ((((tendsto_const_nhds (x := (2 : ℝ))).add hs).mul hid).mul_const (f t (u t))).div_const 2
  have hlast : Tendsto (fun h ↦ u t * (epsSq h * h ^ 2) / (1 + epsSq h * h ^ 2)) (𝓝[≠] 0)
      (𝓝 (u t / 2)) := by
    simpa [Pi.div_def] using (hs.const_mul (u t)).div h1 two_ne_zero
  have hprod : Tendsto (fun h ↦ h * iqLocalTruncError u f (epsSq h) h t) (𝓝[≠] 0)
      (𝓝 (u t / 2)) := by
    have hsum : Tendsto (fun h ↦ u (t + h) - u t - (2 + epsSq h * h ^ 2) * h * f t (u t) / 2 +
        u t * (epsSq h * h ^ 2) / (1 + epsSq h * h ^ 2)) (𝓝[≠] 0) (𝓝 (u t / 2)) := by
      simpa using (hu_shift.sub hmid).add hlast
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, h1.eventually_ne (b₂ := 0) two_ne_zero] with h hh hne1
    rw [iqLocalTruncError_apply, mul_div_cancel₀ _ hh, iqEulerStep_eq_add f hne1 t (u t)]
    have hne1' : 1 + h ^ 2 * epsSq h ≠ 0 := by rwa [mul_comm]
    field_simp [hne1, hne1']; ring
  intro hzero
  have hzero_prod :
      Tendsto (fun h ↦ h * iqLocalTruncError u f (epsSq h) h t) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hid.mul hzero
  exact hut (by linarith [tendsto_nhds_unique hprod hzero_prod])

private lemma iqEpsSq_annihilates_three_of_quadratic {u u' u'' u''' u4 h eps : ℝ}
    (hq : (h ^ 2 * u) * eps ^ 2 - (u - h * u' / 2) * eps -
      (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24) = 0) :
    h * (u'' / 2 + u * eps) + h ^ 2 * (u''' / 6 - u' * eps / 2) +
      h ^ 3 * (u4 / 24 - u * eps ^ 2) = 0 := by
  have hid : h * (u'' / 2 + u * eps) + h ^ 2 * (u''' / 6 - u' * eps / 2) +
      h ^ 3 * (u4 / 24 - u * eps ^ 2) =
      -h * ((h ^ 2 * u) * eps ^ 2 - (u - h * u' / 2) * eps -
        (u'' / 2 + h * u''' / 6 + h ^ 2 * u4 / 24)) := by ring
  rw [hid, hq, mul_zero]

private lemma iqLocalTruncError_opt4_isBigO_of_tendsto {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    {epsSq : ℝ → ℝ} (hu : ContDiffAt ℝ 5 u t) (hd : HasDerivAt u (f t (u t)) t)
    {L : ℝ} (hlim : Tendsto epsSq (𝓝[≠] 0) (𝓝 L))
    (hcanc : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      h * (iteratedDeriv 2 u t / 2 + u t * epsSq h) +
        h ^ 2 * (iteratedDeriv 3 u t / 6 - deriv u t * epsSq h / 2) +
        h ^ 3 * (iteratedDeriv 4 u t / 24 - u t * (epsSq h) ^ 2) = 0) :
    (fun h ↦ iqLocalTruncError u f (epsSq h) h t) =O[𝓝[≠] 0] fun h ↦ h ^ 4 := by
  have heps := tendsto_eventually_abs_le hlim
  have htay : (fun h ↦ (u (t + h) - (u t + h * deriv u t + h ^ 2 * (iteratedDeriv 2 u t / 2) +
      h ^ 3 * (iteratedDeriv 3 u t / 6) + h ^ 4 * (iteratedDeriv 4 u t / 24))) / h)
      =O[𝓝[≠] 0] fun h ↦ h ^ 4 := by
    simpa [taylor_sum_four] using sub_taylor_sum_div_isBigO (n := 4) hu
  have hinv : (fun h ↦ u t * (epsSq h) ^ 3 * h ^ 5 / (1 + epsSq h * h ^ 2)) =O[𝓝[≠] 0]
      fun h ↦ h ^ 4 :=
    (inv_term_isBigO heps (u t) 3 5).trans (pow_isBigO_pow_of_le (n := 4) (m := 5) (by omega))
  refine (htay.add hinv).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, eventually_abs_mul_sq_le_half heps, hcanc] with
    h hh hhalf h0
  have hde := iqLocalTruncError_sub_taylor4_eq u f hh (one_add_ne_zero_of_abs_le hhalf)
    hd.deriv.symm (epsSq := epsSq h) (u2 := iteratedDeriv 2 u t) (u3 := iteratedDeriv 3 u t)
    (u4 := iteratedDeriv 4 u t)
  rw [h0, sub_zero] at hde; simpa only [mul_pow] using hde.symm

/-- Fourth-order consistency for $u(t) > 0$: selecting `iqEpsSqPlus` gives
`iqLocalTruncError =O[𝓝[≠] 0] (fun h ↦ h ^ 4)` (Section 3.2). -/
theorem iqLocalTruncError_opt4_isBigO_of_pos {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 5 u t) (hd : HasDerivAt u (f t (u t)) t) (hut : 0 < u t) :
    (fun h ↦ iqLocalTruncError u f (iqEpsSqPlus (u t) (deriv u t) (iteratedDeriv 2 u t)
      (iteratedDeriv 3 u t) (iteratedDeriv 4 u t) h) h t) =O[𝓝[≠] 0] fun h ↦ h ^ 4 := by
  have hD_pos : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 0 < (u t - h * deriv u t / 2) ^ 2 +
      4 * (h ^ 2 * u t) * (iteratedDeriv 2 u t / 2 + h * iteratedDeriv 3 u t / 6 +
        h ^ 2 * iteratedDeriv 4 u t / 24) :=
    (iqEpsSqDisc_tendsto_sq (u t) (deriv u t) (iteratedDeriv 2 u t) (iteratedDeriv 3 u t)
      (iteratedDeriv 4 u t)).eventually (lt_mem_nhds (sq_pos_of_pos hut))
  refine iqLocalTruncError_opt4_isBigO_of_tendsto hu hd (tendsto_iqEpsSqPlus_of_pos hut _ _ _ _) ?_
  filter_upwards [self_mem_nhdsWithin, hD_pos] with h hh hD
  exact iqEpsSq_annihilates_three_of_quadratic (iqEpsSqPlus_eq_zero hD.le hh hut.ne')

/-- For $u(t) > 0$, `iqLocalTruncError` with `iqEpsSqPlus` tends to $0$ as $h \to 0$
(consistency of $\varepsilon_n^{2+}$ when $u_n > 0$, line 393). -/
theorem iqLocalTruncError_opt4_tendsto_zero_of_pos {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 5 u t) (hd : HasDerivAt u (f t (u t)) t) (hut : 0 < u t) :
    Tendsto (fun h ↦ iqLocalTruncError u f (iqEpsSqPlus (u t) (deriv u t) (iteratedDeriv 2 u t)
      (iteratedDeriv 3 u t) (iteratedDeriv 4 u t) h) h t) (𝓝[≠] 0) (𝓝 0) :=
  (iqLocalTruncError_opt4_isBigO_of_pos hu hd hut).trans_tendsto
    (by simpa using ((continuous_pow 4).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)

/-- For $u(t) > 0$, `iqLocalTruncError` with `iqEpsSqMinus` fails to converge to $0$ as
$h \to 0$ (inconsistency of $\varepsilon_n^{2-}$ when $u_n > 0$, line 398). -/
theorem not_tendsto_iqLocalTruncError_opt4_neg_of_pos {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 5 u t) (hut : 0 < u t) :
    ¬ Tendsto (fun h ↦ iqLocalTruncError u f (iqEpsSqMinus (u t) (deriv u t) (iteratedDeriv 2 u t)
      (iteratedDeriv 3 u t) (iteratedDeriv 4 u t) h) h t) (𝓝[≠] 0) (𝓝 0) :=
  not_tendsto_iqLocalTruncError_of_tendsto_mul_sq hu.continuousAt hut.ne'
    (tendsto_mul_sq_iqEpsSqMinus_of_pos hut _ _ _ _)

/-- Fourth-order consistency for $u(t) < 0$: selecting `iqEpsSqMinus` gives
`iqLocalTruncError =O[𝓝[≠] 0] (fun h ↦ h ^ 4)` (Section 3.2). -/
theorem iqLocalTruncError_opt4_isBigO_of_neg {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 5 u t) (hd : HasDerivAt u (f t (u t)) t) (hut : u t < 0) :
    (fun h ↦ iqLocalTruncError u f (iqEpsSqMinus (u t) (deriv u t) (iteratedDeriv 2 u t)
      (iteratedDeriv 3 u t) (iteratedDeriv 4 u t) h) h t) =O[𝓝[≠] 0] fun h ↦ h ^ 4 := by
  have hD_pos : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 0 < (u t - h * deriv u t / 2) ^ 2 +
      4 * (h ^ 2 * u t) * (iteratedDeriv 2 u t / 2 + h * iteratedDeriv 3 u t / 6 +
        h ^ 2 * iteratedDeriv 4 u t / 24) :=
    (iqEpsSqDisc_tendsto_sq (u t) (deriv u t) (iteratedDeriv 2 u t) (iteratedDeriv 3 u t)
      (iteratedDeriv 4 u t)).eventually (lt_mem_nhds (sq_pos_of_neg hut))
  refine iqLocalTruncError_opt4_isBigO_of_tendsto hu hd (tendsto_iqEpsSqMinus_of_neg hut _ _ _ _) ?_
  filter_upwards [self_mem_nhdsWithin, hD_pos] with h hh hD
  exact iqEpsSq_annihilates_three_of_quadratic (iqEpsSqMinus_eq_zero hD.le hh hut.ne)

/-- For $u(t) < 0$, `iqLocalTruncError` with `iqEpsSqMinus` tends to $0$ as $h \to 0$
(consistency of $\varepsilon_n^{2-}$ when $u_n < 0$, line 398). -/
theorem iqLocalTruncError_opt4_tendsto_zero_of_neg {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 5 u t) (hd : HasDerivAt u (f t (u t)) t) (hut : u t < 0) :
    Tendsto (fun h ↦ iqLocalTruncError u f (iqEpsSqMinus (u t) (deriv u t) (iteratedDeriv 2 u t)
      (iteratedDeriv 3 u t) (iteratedDeriv 4 u t) h) h t) (𝓝[≠] 0) (𝓝 0) :=
  (iqLocalTruncError_opt4_isBigO_of_neg hu hd hut).trans_tendsto
    (by simpa using ((continuous_pow 4).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)

/-- For $u(t) < 0$, `iqLocalTruncError` with `iqEpsSqPlus` fails to converge to $0$ as
$h \to 0$ (inconsistency of $\varepsilon_n^{2+}$ when $u_n < 0$, line 398). -/
theorem not_tendsto_iqLocalTruncError_opt4_pos_of_neg {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 5 u t) (hut : u t < 0) :
    ¬ Tendsto (fun h ↦ iqLocalTruncError u f (iqEpsSqPlus (u t) (deriv u t) (iteratedDeriv 2 u t)
      (iteratedDeriv 3 u t) (iteratedDeriv 4 u t) h) h t) (𝓝[≠] 0) (𝓝 0) :=
  not_tendsto_iqLocalTruncError_of_tendsto_mul_sq hu.continuousAt hut.ne
    (tendsto_mul_sq_iqEpsSqPlus_of_neg hut _ _ _ _)

/-! ### 4. Backward-Difference $O(h^2)$ Consistency (Lines 425, 429 & Table 1) -/

private lemma iqFdParam_sub_iqParamC1_isBigO {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hd : ∀ᶠ s in 𝓝 t, HasDerivAt u (f s (u s)) s)
    (hut : u t ≠ 0) :
    (fun h ↦ iqFdParam (f (t - h) (u (t - h))) (f t (u t)) h (u t) -
      iqParamC1 (u t) (iteratedDeriv 2 u t)) =O[𝓝[≠] 0] fun h ↦ h := by
  have hdu : ContDiffAt ℝ (1 + 1 : ℕ) (deriv u) t := hu.derivWithin (by norm_num)
  have htay : (fun h ↦ (deriv u (t + h) -
      (deriv u t + h * iteratedDeriv 2 u t)) / h) =O[𝓝[≠] 0] fun h ↦ h := by
    simpa [taylor_sum_one, iteratedDeriv_zero, ← iteratedDeriv_succ'] using
      sub_taylor_sum_div_isBigO (n := 1) hdu
  have htend : Tendsto (fun h : ℝ ↦ -h) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hh ↦ neg_ne_zero.mpr hh)
  have htay_neg :=
    (htay.comp_tendsto htend).trans (Asymptotics.isBigO_neg_left.mpr (Asymptotics.isBigO_refl _ _))
  have ht_sub : Tendsto (fun h : ℝ ↦ t - h) (𝓝[≠] 0) (𝓝 t) := by
    have hc : Continuous (fun h : ℝ ↦ t - h) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hds : ∀ᶠ h in 𝓝[≠] (0 : ℝ), deriv u (t - h) = f (t - h) (u (t - h)) :=
    (ht_sub.eventually hd).mono fun _ hda ↦ hda.deriv
  refine (htay_neg.const_mul_left (-(2 * u t)⁻¹)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, hds] with h hh hderiv
  have hh0 : h ≠ 0 := hh
  dsimp only [Function.comp_def]
  rw [iqFdParam_apply, iqParamC1_of_ne_zero hut, ← hd.self_of_nhds.deriv, ← sub_eq_add_neg, hderiv]
  field_simp [hh0, hut]; ring

private lemma iqFdParam_tendsto_and_mid {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hd : ∀ᶠ s in 𝓝 t, HasDerivAt u (f s (u s)) s)
    (hut : u t ≠ 0) :
    let epsSq : ℝ → ℝ := fun h ↦ iqFdParam (f (t - h) (u (t - h))) (f t (u t)) h (u t)
    (∃ M ≥ 0, ∀ᶠ h in 𝓝[≠] (0 : ℝ), |epsSq h| ≤ M) ∧
    ((fun h : ℝ ↦ (deriv u t * epsSq h / 2) * h ^ 2) =O[𝓝[≠] 0] fun h ↦ h ^ 2) ∧
    ((fun h : ℝ ↦ h * (iteratedDeriv 2 u t / 2 + u t * epsSq h)) =O[𝓝[≠] 0] fun h ↦ h ^ 2) := by
  intro epsSq
  set epsC1 := iqParamC1 (u t) (iteratedDeriv 2 u t)
  have hdiff := iqFdParam_sub_iqParamC1_isBigO hu hd hut
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto epsSq (𝓝[≠] 0) (𝓝 epsC1) := by
    have h0 : Tendsto (fun h ↦ epsSq h - epsC1 + epsC1) (𝓝[≠] 0) (𝓝 (0 + epsC1)) :=
      (hdiff.trans_tendsto hid).add (tendsto_const_nhds (x := epsC1))
    simpa only [sub_add_cancel, zero_add] using h0
  obtain ⟨M, hM, hbd⟩ := tendsto_eventually_abs_le hlim
  have hmid : (fun h : ℝ ↦ (deriv u t * epsSq h / 2) * h ^ 2) =O[𝓝[≠] 0] fun h ↦ h ^ 2 := by
    refine Asymptotics.isBigO_iff.mpr ⟨|deriv u t| * M / 2, ?_⟩
    filter_upwards [hbd] with h hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (abs_nonneg _)) two_pos.le)
      (abs_nonneg _)
  have hlead :
      (fun h : ℝ ↦ h * (iteratedDeriv 2 u t / 2 + u t * epsSq h)) =O[𝓝[≠] 0] fun h ↦ h ^ 2 := by
    have hprod : (fun h : ℝ ↦ h * (epsSq h - epsC1)) =O[𝓝[≠] 0] fun h ↦ h ^ 2 := by
      have h0 := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝[≠] 0)).mul hdiff
      simpa only [sq] using h0
    refine (hprod.const_mul_left (u t)).congr' ?_ EventuallyEq.rfl
    refine Filter.Eventually.of_forall fun h ↦ ?_
    rw [show epsC1 = -iteratedDeriv 2 u t / (2 * u t) from iqParamC1_of_ne_zero hut _]
    field_simp [hut]; ring
  exact ⟨⟨M, hM, hbd⟩, hmid, hlead⟩

/-- Second-order consistency with backward-difference shape parameter `iqFdParam`: when $u$ is
$C^3$ at $t$, $u' = f(\cdot, u)$ near $t$, and $u(t) \ne 0$, evaluating `iqLocalTruncError` at
`iqFdParam (f (t - h) (u (t - h))) (f t (u t)) h (u t)` is $O(h^2)$ (Section 3.2, Table 1). -/
theorem iqLocalTruncError_fd_isBigO {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hd : ∀ᶠ s in 𝓝 t, HasDerivAt u (f s (u s)) s)
    (hut : u t ≠ 0) :
    (fun h ↦ iqLocalTruncError u f
      (iqFdParam (f (t - h) (u (t - h))) (f t (u t)) h (u t)) h t) =O[𝓝[≠] 0]
      fun h ↦ h ^ 2 := by
  let epsSq : ℝ → ℝ := fun h ↦ iqFdParam (f (t - h) (u (t - h))) (f t (u t)) h (u t)
  obtain ⟨heps, hmid, hlead⟩ := iqFdParam_tendsto_and_mid hu hd hut
  have htay : (fun h ↦ (u (t + h) - (u t + h * deriv u t +
      h ^ 2 * (iteratedDeriv 2 u t / 2))) / h) =O[𝓝[≠] 0] fun h ↦ h ^ 2 := by
    simpa [taylor_sum_two] using sub_taylor_sum_div_isBigO (n := 2) hu
  have hinv : (fun h ↦ u t * (epsSq h) ^ 2 * h ^ 3 / (1 + epsSq h * h ^ 2)) =O[𝓝[≠] 0]
      fun h ↦ h ^ 2 :=
    (inv_term_isBigO heps (u t) 2 3).trans (pow_isBigO_pow_of_le (n := 2) (m := 3) (by omega))
  refine (((htay.sub hmid).sub hinv).add hlead).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, eventually_abs_mul_sq_le_half heps] with h hh hhalf
  have hde := iqLocalTruncError_sub_taylor2_eq u f hh (one_add_ne_zero_of_abs_le hhalf)
    hd.self_of_nhds.deriv.symm (epsSq := epsSq h) (u2 := iteratedDeriv 2 u t)
  rw [sub_eq_iff_eq_add] at hde; simpa only [mul_pow] using hde.symm

/-- Second-order consistency of `modIqLocalTruncError` with backward-difference shape parameter
`iqFdParam` (Section 3.2, line 425). -/
theorem modIqLocalTruncError_fd_isBigO {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hd : ∀ᶠ s in 𝓝 t, HasDerivAt u (f s (u s)) s)
    (hut : u t ≠ 0) :
    (fun h ↦ modIqLocalTruncError u f
      (iqFdParam (f (t - h) (u (t - h))) (f t (u t)) h (u t)) h t) =O[𝓝[≠] 0]
      fun h ↦ h ^ 2 := by
  let epsSq : ℝ → ℝ := fun h ↦ iqFdParam (f (t - h) (u (t - h))) (f t (u t)) h (u t)
  obtain ⟨⟨M, hM, hbd⟩, hmid, hlead⟩ := iqFdParam_tendsto_and_mid hu hd hut
  have htay : (fun h ↦ (u (t + h) - (u t + h * deriv u t +
      h ^ 2 * (iteratedDeriv 2 u t / 2))) / h) =O[𝓝[≠] 0] fun h ↦ h ^ 2 := by
    simpa [taylor_sum_two] using sub_taylor_sum_div_isBigO (n := 2) hu
  have hrem : (fun h : ℝ ↦ deriv u t * (epsSq h) ^ 2 * h ^ 4 * (1 + epsSq h * h ^ 2 / 2))
      =O[𝓝[≠] 0] fun h ↦ h ^ 2 := by
    refine Asymptotics.isBigO_iff.mpr ⟨|deriv u t| * M ^ 2 * (1 + M / 2), ?_⟩
    have hIoo : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [hbd, hIoo] with h hh hh_Ioo
    have habs_h : |h| ≤ 1 := abs_le.mpr ⟨hh_Ioo.1.le, hh_Ioo.2.le⟩
    have hfac : |1 + epsSq h * h ^ 2 / 2| ≤ 1 + M / 2 :=
      (abs_add_le _ _).trans <| by
        rw [abs_one, abs_div, abs_mul, abs_pow, abs_two]
        nlinarith [pow_le_one₀ (abs_nonneg h) habs_h (n := 2)]
    have hpow4 : |h| ^ 4 ≤ |h| ^ 2 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) habs_h)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
    exact (by gcongr : |deriv u t| * |epsSq h| ^ 2 * |h| ^ 4 * |1 + epsSq h * h ^ 2 / 2| ≤
      |deriv u t| * M ^ 2 * |h| ^ 2 * (1 + M / 2)).trans_eq (by ring)
  refine (((htay.sub hmid).add hrem).add hlead).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hde := modIqLocalTruncError_sub_taylor2_eq u f hh hd.self_of_nhds.deriv.symm
    (epsSq := epsSq h) (u2 := iteratedDeriv 2 u t)
  rw [sub_eq_iff_eq_add] at hde; rw [hde, add_comm (u t * epsSq h)]

/-- Second-order consistency of the backward-difference modified IQ-RBF Euler step `modIqFdStep`
(Section 3.2, line 429 & Table 1 Row 5). -/
theorem modIqFdStep_localTruncError_isBigO {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hd : ∀ᶠ s in 𝓝 t, HasDerivAt u (f s (u s)) s)
    (hut : u t ≠ 0) :
    (fun h ↦ (u (t + h) -
      modIqFdStep (f (t - h) (u (t - h))) (f t (u t)) h (u t)) / h) =O[𝓝[≠] 0]
        fun h ↦ h ^ 2 := by
  refine (modIqLocalTruncError_fd_isBigO hu hd hut).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [modIqLocalTruncError_apply, modIqFdStep_eq f (t - h) (u (t - h)) t (u t) hh hut]

/-! ### 5. Non-Vacuity and Concrete Sanity Checks -/

/-- Non-vacuity and dichotomy check on the paper's Example 4 solution $u(t) = e^t - 2$
(`u' = u + 2`, ``): at $t = 1$ ($u(1) = e - 2 > 0$), `iqEpsSqPlus` is consistent of
order $O(h^4)$ while `iqEpsSqMinus` fails consistency; at $t = 0$ ($u(0) = -1 < 0$), `iqEpsSqMinus`
is consistent of order $O(h^4)$ while `iqEpsSqPlus` fails consistency. -/
theorem iq_dichotomy_example4_sanity :
    let u : ℝ → ℝ := fun t ↦ Real.exp t - 2
    let f : ℝ → ℝ → ℝ := fun _ y ↦ y + 2
    Tendsto (fun h ↦ iqLocalTruncError u f (iqEpsSqPlus (u 1) (deriv u 1) (iteratedDeriv 2 u 1)
      (iteratedDeriv 3 u 1) (iteratedDeriv 4 u 1) h) h 1) (𝓝[≠] 0) (𝓝 0) ∧
    ¬ Tendsto (fun h ↦ iqLocalTruncError u f (iqEpsSqMinus (u 1) (deriv u 1) (iteratedDeriv 2 u 1)
      (iteratedDeriv 3 u 1) (iteratedDeriv 4 u 1) h) h 1) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun h ↦ iqLocalTruncError u f (iqEpsSqMinus (u 0) (deriv u 0) (iteratedDeriv 2 u 0)
      (iteratedDeriv 3 u 0) (iteratedDeriv 4 u 0) h) h 0) (𝓝[≠] 0) (𝓝 0) ∧
    ¬ Tendsto (fun h ↦ iqLocalTruncError u f (iqEpsSqPlus (u 0) (deriv u 0) (iteratedDeriv 2 u 0)
      (iteratedDeriv 3 u 0) (iteratedDeriv 4 u 0) h) h 0) (𝓝[≠] 0) (𝓝 0) := by
  intro u f
  have hcd : ContDiff ℝ 5 u := (Real.contDiff_exp.sub contDiff_const).of_le le_top
  have hd : ∀ t : ℝ, HasDerivAt u (f t (u t)) t := fun t ↦ by
    simpa [u, f] using (Real.hasDerivAt_exp t).sub_const 2
  have hu1 : 0 < u 1 := by dsimp [u]; linarith [Real.add_one_lt_exp one_ne_zero]
  have hu0 : u 0 < 0 := by norm_num [u]
  refine ⟨iqLocalTruncError_opt4_tendsto_zero_of_pos hcd.contDiffAt (hd 1) hu1,
    not_tendsto_iqLocalTruncError_opt4_neg_of_pos hcd.contDiffAt hu1,
    iqLocalTruncError_opt4_tendsto_zero_of_neg hcd.contDiffAt (hd 0) hu0,
    not_tendsto_iqLocalTruncError_opt4_pos_of_neg hcd.contDiffAt hu0⟩

/-- Concrete sanity check on `u(t) = Real.exp t` over `[0, 1]` for the uniform $O(h^2)$ bound and
the $O(h^5)$ Taylor expansion. -/
theorem iq_exp_consistency_sanity :
    (∃ C ≥ 0, ∃ h₀ > 0, ∀ t ∈ Set.Icc 0 1, ∀ {h : ℝ}, h ≠ 0 → |h| ≤ h₀ →
      t + h ∈ Set.Icc 0 1 →
        |iqLocalTruncError Real.exp (fun _ y ↦ y)
          (iqParamC1 (Real.exp t) (iteratedDerivWithin 2 Real.exp (Set.Icc 0 1) t)) h t| ≤
          C * |h| ^ 2) ∧
    (fun h ↦ iqLocalTruncError Real.exp (fun _ y ↦ y) 1 h 0 -
      iqTruncTaylorMain 1 1 1 1 1 1 1 h) =O[𝓝[≠] 0] fun h ↦ h ^ 5 := by
  have hcd3 : ContDiffOn ℝ 3 Real.exp (Set.Icc 0 1) :=
    (Real.contDiff_exp.of_le le_top).contDiffOn
  have hivp : IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp :=
    isIvpSolutionOn_iff.mpr ⟨Real.exp_zero, fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt⟩
  refine ⟨abs_iqLocalTruncError_opt2_le zero_lt_one hcd3 hivp (Real.exp_pos 0) fun t ht ↦ ?_, ?_⟩
  · rw [abs_of_pos (Real.exp_pos t)]; exact Real.exp_le_exp.mpr ht.1
  · have h6 : ContDiffAt ℝ 6 Real.exp 0 := (Real.contDiff_exp.of_le le_top).contDiffAt
    have hder : ∀ k : ℕ, iteratedDeriv k Real.exp 0 = 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [iteratedDeriv_succ', Real.deriv_exp, ih]
    simpa [Real.exp_zero, hder 2, hder 3, hder 4, hder 5] using
      iqLocalTruncError_sub_taylorMain_isBigO (f := fun _ y ↦ y) h6 (Real.hasDerivAt_exp 0) 1

/-- Concrete sanity check: on `u(t) = Real.exp t` at $t = 0$, both the adaptive IQ-RBF and
backward-difference modified IQ-RBF methods achieve $O(h^2)$ consistency. -/
theorem iq_fd_exp_sanity :
    (fun h ↦ iqLocalTruncError Real.exp (fun _ y ↦ y)
      (iqFdParam (Real.exp (0 - h)) (Real.exp 0) h (Real.exp 0)) h 0) =O[𝓝[≠] 0]
      (fun h ↦ h ^ 2) ∧
    (fun h ↦ (Real.exp (0 + h) -
      modIqFdStep (Real.exp (0 - h)) (Real.exp 0) h (Real.exp 0)) / h) =O[𝓝[≠] 0]
      (fun h ↦ h ^ 2) := by
  have h3 : ContDiffAt ℝ 3 Real.exp 0 := (Real.contDiff_exp.of_le le_top).contDiffAt
  have hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt Real.exp ((fun _ y : ℝ ↦ y) s (Real.exp s)) s :=
    Filter.Eventually.of_forall Real.hasDerivAt_exp
  exact ⟨iqLocalTruncError_fd_isBigO (f := fun _ y ↦ y) h3 hd (Real.exp_ne_zero 0),
    modIqFdStep_localTruncError_isBigO (f := fun _ y ↦ y) h3 hd (Real.exp_ne_zero 0)⟩

end Papers.arxiv_2105_05446

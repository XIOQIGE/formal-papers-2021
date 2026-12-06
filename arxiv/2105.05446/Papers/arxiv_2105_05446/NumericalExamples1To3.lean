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

public import Papers.arxiv_2105_05446.GlobalConvergence

/-!
# Numerical Examples 1–3 (`arXiv:2105.05446`, Section 5)

This module formalizes Examples 1–3 and the corresponding $O(h^2)$ global convergence theorems
from Section 5 and Tables 1–3 of Samala Rathan and Deepit Shah,
*Construction and comparative study of Euler method with adaptive IQ and IMQ-RBFs*
(`arXiv:2105.05446`, `Adaptive-Euler.tex`):

1. **Example 1 (Eq. (5.1), Table 1)**: $u' = -u^2$ on $[0, 1]$, $u(0) = 1$, exact solution
   $(1 + t)^{-1}$, optimal shape parameters, and $O(h^2)$ global convergence (both C1-schedule
   `paramEulerSeq` and self-adaptive finite-difference `adaptiveRbfSeq`).
2. **Example 2 (Eq. (5.2), Table 2)**: $u' = (2 t^2 - u) / (t^2 u - t)$ on $[1, 2]$,
   $u(1) = 2$, exact solution $t^{-1} + \sqrt{t^{-2} + 4t - 4}$, and $O(h^2)$ global convergence
   (both C1-schedule and self-adaptive finite-difference).
3. **Example 3 (Eq. (5.3), Table 3)**: stiff ODE $u' = -4 t^3 u^2$ on $[-10, 0]$,
   $u(-10) = 1 / 10001$, exact solution $(t^4 + 1)^{-1}$, stiff gradient witnesses, and
   $O(h^2)$ global convergence (both C1-schedule and self-adaptive finite-difference).

## Main declarations

* **Example 1 (Eq. (5.1))**: `Papers.arxiv_2105_05446.ex1Sol`,
  `Papers.arxiv_2105_05446.ex1Sol_bounds`, `Papers.arxiv_2105_05446.ex1Sol_hasDerivAt`,
  `Papers.arxiv_2105_05446.ex1Sol_deriv_eq`,
  `Papers.arxiv_2105_05446.ex1Sol_isIvpSolutionOn`,
  `Papers.arxiv_2105_05446.ex1Sol_contDiffOn`,
  `Papers.arxiv_2105_05446.ex1Sol_second_deriv_eq`,
  `Papers.arxiv_2105_05446.ex1_imqParamC1_eq`,
  `Papers.arxiv_2105_05446.ex1_iqParamC1_eq`,
  `Papers.arxiv_2105_05446.ex1_imq_opt2_global_error_le`,
  `Papers.arxiv_2105_05446.ex1_iq_opt2_global_error_le`,
  `Papers.arxiv_2105_05446.ex1_imq_fd_global_error_le`,
  `Papers.arxiv_2105_05446.ex1_iq_fd_global_error_le`.
* **Example 2 (Eq. (5.2))**: `Papers.arxiv_2105_05446.ex2Rhs`,
  `Papers.arxiv_2105_05446.ex2Sol`, `Papers.arxiv_2105_05446.ex2Sol_radicand_pos`,
  `Papers.arxiv_2105_05446.ex2Sol_lower_bound`,
  `Papers.arxiv_2105_05446.ex2Sol_denom_pos`,
  `Papers.arxiv_2105_05446.ex2Sol_isIvpSolutionOn`,
  `Papers.arxiv_2105_05446.ex2Sol_contDiffOn`,
  `Papers.arxiv_2105_05446.ex2_imq_opt2_global_error_le`,
  `Papers.arxiv_2105_05446.ex2_iq_opt2_global_error_le`,
  `Papers.arxiv_2105_05446.ex2_imq_fd_global_error_le`,
  `Papers.arxiv_2105_05446.ex2_iq_fd_global_error_le`.
* **Example 3 (Eq. (5.3))**: `Papers.arxiv_2105_05446.ex3Sol`,
  `Papers.arxiv_2105_05446.ex3Sol_bounds`, `Papers.arxiv_2105_05446.ex3Sol_hasDerivAt`,
  `Papers.arxiv_2105_05446.ex3Sol_isIvpSolutionOn`,
  `Papers.arxiv_2105_05446.ex3Sol_contDiffOn`,
  `Papers.arxiv_2105_05446.ex3Sol_stiff_witness`,
  `Papers.arxiv_2105_05446.ex3_imq_opt2_global_error_le`,
  `Papers.arxiv_2105_05446.ex3_iq_opt2_global_error_le`,
  `Papers.arxiv_2105_05446.ex3_imq_fd_global_error_le`,
  `Papers.arxiv_2105_05446.ex3_iq_fd_global_error_le`.

## Source correspondence

`Adaptive-Euler.tex`, Section 5:
* Example 1 (Eq. (5.1), Table 1): `ex1Sol`, `ex1Sol_isIvpSolutionOn`,
  `ex1_imq_opt2_global_error_le`, `ex1_iq_opt2_global_error_le`,
  `ex1_imq_fd_global_error_le`, `ex1_iq_fd_global_error_le`.
* Example 2 (Eq. (5.2), Table 2): `ex2Rhs`, `ex2Sol`, `ex2Sol_isIvpSolutionOn`,
  `ex2_imq_opt2_global_error_le`, `ex2_iq_opt2_global_error_le`,
  `ex2_imq_fd_global_error_le`, `ex2_iq_fd_global_error_le`.
* Example 3 (Eq. (5.3), Table 3): `ex3Sol`, `ex3Sol_isIvpSolutionOn`,
  `ex3Sol_stiff_witness`, `ex3_imq_opt2_global_error_le`, `ex3_iq_opt2_global_error_le`,
  `ex3_imq_fd_global_error_le`, `ex3_iq_fd_global_error_le`.

## Formalization Notes

For each of Examples 1–3, both the exact-solution C1-schedule bounds (`*_opt2_global_error_le`)
and the closed-loop self-adaptive finite-difference rollout bounds (`*_fd_global_error_le`, via
`adaptiveRbfSeq` with `imqFdParam` / `iqFdParam`) are proved to converge at rate $O(h^2)$ for any
initial shape parameter `eps₀`. Statement discrepancies in Sections 3–4 are documented in the
imported modules and `README.md`.
-/

public section

namespace Papers.arxiv_2105_05446

open scoped Topology

/-! ### 1. Example 1 (``, Table 1): $u' = -u^2$ on $[0, 1]$, $u(0) = 1$ -/

/-- Exact solution $u(t) = (1 + t)^{-1}$ of Example 1 (``). -/
noncomputable def ex1Sol (t : ℝ) : ℝ := (1 + t)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2105_05446.ex1Sol`. -/
theorem ex1Sol_def : ex1Sol = fun t ↦ (1 + t)⁻¹ := by rfl

/-- Evaluation formula for `Papers.arxiv_2105_05446.ex1Sol`. -/
@[simp, grind =]
theorem ex1Sol_apply (t : ℝ) : ex1Sol t = (1 + t)⁻¹ := by rfl

/-- Bounds $1 / 2 \le \mathrm{ex1Sol}\ t \le 1$ on $[0, 1]$. -/
theorem ex1Sol_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ ex1Sol t ∧ ex1Sol t ≤ 1 := by
  rw [ex1Sol_apply]
  refine ⟨?_, inv_le_one_of_one_le₀ (by linarith [ht.1])⟩
  rw [one_div, inv_le_inv₀ (by norm_num) (by linarith [ht.1])]; linarith [ht.2]

/-- `ex1Sol` has derivative `-(ex1Sol t) ^ 2` at every $t > -1$. -/
theorem ex1Sol_hasDerivAt {t : ℝ} (ht : -1 < t) : HasDerivAt ex1Sol (-(ex1Sol t) ^ 2) t := by
  have hne : 1 + t ≠ 0 := by linarith
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
  rw [ex1Sol_def]; convert (hid.const_add 1).fun_inv hne using 1; field_simp [hne]

/-- Explicit derivative formula `deriv ex1Sol t = -1 / (1 + t) ^ 2` for $t > -1$. -/
theorem ex1Sol_deriv_eq {t : ℝ} (ht : -1 < t) : deriv ex1Sol t = -1 / (1 + t) ^ 2 := by
  rw [(ex1Sol_hasDerivAt ht).deriv, ex1Sol_apply]; field_simp [(by linarith : 1 + t ≠ 0)]

/-- `ex1Sol` solves the Example 1 IVP $u' = -u^2$ on $[0, 1]$ with $u(0) = 1$ (``). -/
theorem ex1Sol_isIvpSolutionOn : IsIvpSolutionOn (fun _ u ↦ -u ^ 2) 0 1 1 ex1Sol :=
  isIvpSolutionOn_iff.mpr
    ⟨by norm_num [ex1Sol_apply],
      fun _ ht ↦ (ex1Sol_hasDerivAt (by linarith [ht.1])).hasDerivWithinAt⟩

/-- `ex1Sol` is $C^n$ on $[0, 1]$ for every smoothness order $n$. -/
theorem ex1Sol_contDiffOn (n : WithTop ℕ∞) : ContDiffOn ℝ n ex1Sol (Set.Icc (0 : ℝ) 1) :=
  (contDiffOn_const.add contDiffOn_id).fun_inv fun t ht ↦ by dsimp; linarith [ht.1]

/-- Second derivative formula `iteratedDeriv 2 ex1Sol t = 2 / (1 + t) ^ 3` for $t > -1$. -/
theorem ex1Sol_second_deriv_eq {t : ℝ} (ht : -1 < t) :
    iteratedDeriv 2 ex1Sol t = 2 / (1 + t) ^ 3 := by
  have hne : 1 + t ≠ 0 := by linarith
  have hev : deriv ex1Sol =ᶠ[𝓝 t] fun s : ℝ ↦ -1 / (1 + s) ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; exact ex1Sol_deriv_eq hs
  rw [iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq]
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
  have hpow : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + t) ^ 1 * 1) t :=
    (hid.const_add 1).fun_pow 2
  have hd2 : HasDerivAt (fun s : ℝ ↦ -(((1 + s) ^ 2)⁻¹)) (2 / (1 + t) ^ 3) t := by
    convert (hpow.fun_inv (pow_ne_zero 2 hne)).neg using 1; field_simp [hne]
  simpa only [neg_div, one_div] using hd2.deriv

/-- Optimal $O(h^2)$ IMQ shape parameter for Example 1: `-2 / (1 + t) ^ 2` for $t > -1$. -/
theorem ex1_imqParamC1_eq {t : ℝ} (ht : -1 < t) :
    imqParamC1 (ex1Sol t) (iteratedDeriv 2 ex1Sol t) = -2 / (1 + t) ^ 2 := by
  have hne : 1 + t ≠ 0 := by linarith
  rw [imqParamC1_of_ne_zero (by rw [ex1Sol_apply]; exact inv_ne_zero hne),
    ex1Sol_second_deriv_eq ht, ex1Sol_apply]
  field_simp [hne]

/-- Optimal $O(h^2)$ IQ shape parameter for Example 1: `-1 / (1 + t) ^ 2` for $t > -1$. -/
theorem ex1_iqParamC1_eq {t : ℝ} (ht : -1 < t) :
    iqParamC1 (ex1Sol t) (iteratedDeriv 2 ex1Sol t) = -1 / (1 + t) ^ 2 := by
  rw [iqParamC1_eq_half_imqParamC1, ex1_imqParamC1_eq ht]; ring

private lemma abs_le_two_of_sub_le_one {y u : ℝ} (hu : |u| ≤ 1) (hy : |y - u| ≤ 1) :
    |y| ≤ 2 := calc
  |y| = |(y - u) + u| := by ring_nf
  _ ≤ |y - u| + |u| := abs_add_le _ _
  _ ≤ 2 := by linarith

private lemma ex1_rhs_lipschitzOn_tube :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ y₂ : ℝ,
      |y₁ - ex1Sol t| ≤ 1 → |y₂ - ex1Sol t| ≤ 1 →
      |-y₁ ^ 2 - (-y₂ ^ 2)| ≤ 4 * |y₁ - y₂| := by
  intro t ht y₁ y₂ hy₁ hy₂
  have hex : |ex1Sol t| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(ex1Sol_bounds ht).1], (ex1Sol_bounds ht).2⟩
  have hy1 := abs_le_two_of_sub_le_one hex hy₁
  have hy2 := abs_le_two_of_sub_le_one hex hy₂
  calc |-y₁ ^ 2 - (-y₂ ^ 2)| = |y₁ + y₂| * |y₁ - y₂| := by
        rw [← abs_neg, show -(-y₁ ^ 2 - -y₂ ^ 2) = (y₁ + y₂) * (y₁ - y₂) by ring, abs_mul]
    _ ≤ (|y₁| + |y₂|) * |y₁ - y₂| :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
    _ ≤ 4 * |y₁ - y₂| := by gcongr; linarith

/-- End-to-end $O(h^2)$ global convergence for the adaptive IMQ-RBF Euler method on Example 1
(``, Table 1). -/
theorem ex1_imq_opt2_global_error_le :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (1 - 0) / (N : ℝ)
      let epsSeq : ℕ → ℝ := fun j ↦
        imqParamC1 (ex1Sol (uniformGrid 0 1 N j))
          (iteratedDerivWithin 2 ex1Sol (Set.Icc 0 1) (uniformGrid 0 1 N j))
      h ≤ h₀ → C * h ^ 2 ≤ 1 → ∀ n ≤ N,
        |ex1Sol (uniformGrid 0 1 N n) -
          paramEulerSeq (imqEulerStep fun _ u ↦ -u ^ 2) epsSeq 0 h 1 n| ≤ C * h ^ 2 :=
  imq_opt2_local_lipschitz_global_error_le zero_lt_one (ex1Sol_contDiffOn 3)
    ex1Sol_isIvpSolutionOn (by norm_num) (fun _ ht ↦ (ex1Sol_bounds ht).1.trans (le_abs_self _))
    one_pos (by norm_num) ex1_rhs_lipschitzOn_tube

/-- End-to-end $O(h^2)$ global convergence for the adaptive IQ-RBF Euler method on Example 1
(``, Table 1). -/
theorem ex1_iq_opt2_global_error_le :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (1 - 0) / (N : ℝ)
      let epsSeq : ℕ → ℝ := fun j ↦
        iqParamC1 (ex1Sol (uniformGrid 0 1 N j))
          (iteratedDerivWithin 2 ex1Sol (Set.Icc 0 1) (uniformGrid 0 1 N j))
      h ≤ h₀ → C * h ^ 2 ≤ 1 → ∀ n ≤ N,
        |ex1Sol (uniformGrid 0 1 N n) -
          paramEulerSeq (iqEulerStep fun _ u ↦ -u ^ 2) epsSeq 0 h 1 n| ≤ C * h ^ 2 :=
  iq_opt2_local_lipschitz_global_error_le zero_lt_one (ex1Sol_contDiffOn 3)
    ex1Sol_isIvpSolutionOn (by norm_num) (fun _ ht ↦ (ex1Sol_bounds ht).1.trans (le_abs_self _))
    one_pos (by norm_num) ex1_rhs_lipschitzOn_tube

/-- End-to-end $O(h^2)$ global convergence for the closed-loop self-adaptive finite-difference
IMQ-RBF Euler rollout on Example 1 (Eq. (5.1), Table 1) for any initial parameter `eps₀`. -/
theorem ex1_imq_fd_global_error_le (eps₀ : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (1 - 0) / (N : ℝ)
      h ≤ h₀ → ∀ n ≤ N,
        |ex1Sol (uniformGrid 0 1 N n) -
          adaptiveRbfSeq (imqEulerStep fun _ u ↦ -u ^ 2) imqFdParam
            (fun _ u ↦ -u ^ 2) 0 h 1 eps₀ n| ≤ C * h ^ 2 :=
  imq_fd_local_lipschitz_global_error_le zero_lt_one (ex1Sol_contDiffOn 3)
    ex1Sol_isIvpSolutionOn (by norm_num) (fun _ ht ↦ (ex1Sol_bounds ht).1.trans (le_abs_self _))
    one_pos (by norm_num) ex1_rhs_lipschitzOn_tube eps₀

/-- End-to-end $O(h^2)$ global convergence for the closed-loop self-adaptive finite-difference
IQ-RBF Euler rollout on Example 1 (Eq. (5.1), Table 1) for any initial parameter `eps₀`. -/
theorem ex1_iq_fd_global_error_le (eps₀ : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (1 - 0) / (N : ℝ)
      h ≤ h₀ → ∀ n ≤ N,
        |ex1Sol (uniformGrid 0 1 N n) -
          adaptiveRbfSeq (iqEulerStep fun _ u ↦ -u ^ 2) iqFdParam
            (fun _ u ↦ -u ^ 2) 0 h 1 eps₀ n| ≤ C * h ^ 2 :=
  iq_fd_local_lipschitz_global_error_le zero_lt_one (ex1Sol_contDiffOn 3)
    ex1Sol_isIvpSolutionOn (by norm_num) (fun _ ht ↦ (ex1Sol_bounds ht).1.trans (le_abs_self _))
    one_pos (by norm_num) ex1_rhs_lipschitzOn_tube eps₀

/-! ### 2. Example 2 (``, Table 2): $u' = (2 t^2 - u) / (t^2 u - t)$ on $[1, 2]$ -/

/-- Right-hand side $f(t, u) = (2 t^2 - u) / (t^2 u - t)$ of Example 2 (``). -/
noncomputable def ex2Rhs (t u : ℝ) : ℝ := (2 * t ^ 2 - u) / (t ^ 2 * u - t)

/-- Definitional unfolding of `Papers.arxiv_2105_05446.ex2Rhs`. -/
theorem ex2Rhs_def : ex2Rhs = fun t u ↦ (2 * t ^ 2 - u) / (t ^ 2 * u - t) := by rfl

/-- Evaluation formula for `Papers.arxiv_2105_05446.ex2Rhs`. -/
@[simp, grind =]
theorem ex2Rhs_apply (t u : ℝ) : ex2Rhs t u = (2 * t ^ 2 - u) / (t ^ 2 * u - t) := by rfl

/-- Exact solution $u(t) = t^{-1} + \sqrt{t^{-2} + 4 t - 4}$ of Example 2 (``). -/
noncomputable def ex2Sol (t : ℝ) : ℝ := t⁻¹ + Real.sqrt (t⁻¹ ^ 2 + 4 * t - 4)

/-- Definitional unfolding of `Papers.arxiv_2105_05446.ex2Sol`. -/
theorem ex2Sol_def : ex2Sol = fun t ↦ t⁻¹ + Real.sqrt (t⁻¹ ^ 2 + 4 * t - 4) := by rfl

/-- Evaluation formula for `Papers.arxiv_2105_05446.ex2Sol`. -/
@[simp, grind =]
theorem ex2Sol_apply (t : ℝ) : ex2Sol t = t⁻¹ + Real.sqrt (t⁻¹ ^ 2 + 4 * t - 4) := by rfl

private lemma ex2Sol_radicand_ge_one {t : ℝ} (ht : 1 ≤ t) : 1 ≤ t⁻¹ ^ 2 + 4 * t - 4 := by
  have ht0 : 0 < t := by linarith
  have heq : t ^ 2 * (t⁻¹ ^ 2 + 4 * t - 4 - 1) =
      (t - 1) * (2 + 7 * (t - 1) + 4 * (t - 1) ^ 2) := by field_simp [ht0.ne']; ring
  have hmul : 0 ≤ t ^ 2 * (t⁻¹ ^ 2 + 4 * t - 4 - 1) := by
    rw [heq]; exact mul_nonneg (by linarith) (by positivity)
  nlinarith [sq_pos_of_pos ht0]

/-- Strict positivity of the radicand $t^{-2} + 4t - 4 > 0$ on $[1, 2]$. -/
theorem ex2Sol_radicand_pos {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    0 < t⁻¹ ^ 2 + 4 * t - 4 :=
  lt_of_lt_of_le zero_lt_one (ex2Sol_radicand_ge_one ht.1)

/-- Positive lower bound $1 \le \mathrm{ex2Sol}\ t$ on $[1, 2]$. -/
theorem ex2Sol_lower_bound {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) : 1 ≤ ex2Sol t := by
  rw [ex2Sol_apply]
  have hsqrt : 1 ≤ Real.sqrt (t⁻¹ ^ 2 + 4 * t - 4) :=
    Real.le_sqrt_of_sq_le (by simpa using ex2Sol_radicand_ge_one ht.1)
  linarith [inv_pos.mpr (by linarith [ht.1] : 0 < t)]

private lemma ex2Sol_denom_ge_one {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    1 ≤ t ^ 2 * ex2Sol t - t := by
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hsqrt : 1 ≤ Real.sqrt (t⁻¹ ^ 2 + 4 * t - 4) :=
    Real.le_sqrt_of_sq_le (by simpa using ex2Sol_radicand_ge_one ht.1)
  rw [show t ^ 2 * ex2Sol t - t = t ^ 2 * Real.sqrt (t⁻¹ ^ 2 + 4 * t - 4) by
    rw [ex2Sol_apply]; field_simp [ht0]; ring]
  nlinarith [show 1 ≤ t ^ 2 by nlinarith [ht.1]]

/-- Strict positivity of the Example 2 denominator $t^2 u(t) - t > 0$ on $[1, 2]$. -/
theorem ex2Sol_denom_pos {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) : 0 < t ^ 2 * ex2Sol t - t :=
  lt_of_lt_of_le zero_lt_one (ex2Sol_denom_ge_one ht)

/-- `ex2Sol` solves the Example 2 IVP $u' = (2 t^2 - u) / (t^2 u - t)$ on $[1, 2]$ with
$u(1) = 2$ (``). -/
theorem ex2Sol_isIvpSolutionOn : IsIvpSolutionOn ex2Rhs 1 2 2 ex2Sol := by
  refine isIvpSolutionOn_iff.mpr ⟨by norm_num [ex2Sol_apply], fun t ht ↦ ?_⟩
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hrad : t⁻¹ ^ 2 + 4 * t - 4 ≠ 0 := (ex2Sol_radicand_pos ht).ne'
  set s : ℝ := Real.sqrt (t⁻¹ ^ 2 + 4 * t - 4)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr (ex2Sol_radicand_pos ht)).ne'
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
  have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-1 / t ^ 2) t := by simpa using hid.fun_inv ht0
  have hrad_deriv : HasDerivAt (fun x : ℝ ↦ x⁻¹ ^ 2 + 4 * x - 4)
      (2 * t⁻¹ * (-1 / t ^ 2) + 4) t := by
    simpa using (((hinv.fun_pow 2).add (hid.const_mul 4)).sub_const 4)
  have hfull := hinv.add (hrad_deriv.sqrt hrad)
  have heq : -1 / t ^ 2 + (2 * t⁻¹ * (-1 / t ^ 2) + 4) / (2 * s) = ex2Rhs t (ex2Sol t) := by
    rw [ex2Rhs_apply, ex2Sol_apply]
    change -1 / t ^ 2 + (2 * t⁻¹ * (-1 / t ^ 2) + 4) / (2 * s) =
      (2 * t ^ 2 - (t⁻¹ + s)) / (t ^ 2 * (t⁻¹ + s) - t)
    have hden' : t ^ 2 * (t⁻¹ + s) - t = t ^ 2 * s := by field_simp [ht0]; ring
    rw [hden']; field_simp [ht0, hs0]; ring
  rw [← heq]; exact hfull.hasDerivWithinAt

/-- `ex2Sol` is $C^n$ on $[1, 2]$ for every smoothness order $n$. -/
theorem ex2Sol_contDiffOn (n : WithTop ℕ∞) : ContDiffOn ℝ n ex2Sol (Set.Icc (1 : ℝ) 2) := by
  have hinv : ContDiffOn ℝ n (fun t : ℝ ↦ t⁻¹) (Set.Icc (1 : ℝ) 2) :=
    contDiffOn_id.fun_inv fun t ht ↦ by dsimp; linarith [ht.1]
  have hrad : ContDiffOn ℝ n (fun t : ℝ ↦ t⁻¹ ^ 2 + 4 * t - 4) (Set.Icc (1 : ℝ) 2) :=
    ((hinv.pow 2).add (contDiffOn_const.mul contDiffOn_id)).sub contDiffOn_const
  exact hinv.add (hrad.sqrt fun t ht ↦ (ex2Sol_radicand_pos ht).ne')

private lemma ex2_rhs_lipschitzOn_tube :
    ∀ t ∈ Set.Icc (1 : ℝ) 2, ∀ y₁ y₂ : ℝ,
      |y₁ - ex2Sol t| ≤ 1 / 8 → |y₂ - ex2Sol t| ≤ 1 / 8 →
      |ex2Rhs t y₁ - ex2Rhs t y₂| ≤ 124 * |y₁ - y₂| := by
  intro t ht y₁ y₂ hy₁ hy₂
  have hden0 := ex2Sol_denom_ge_one ht
  have ht2 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
  have hden_ge : ∀ y : ℝ, |y - ex2Sol t| ≤ 1 / 8 → 1 / 2 ≤ t ^ 2 * y - t := fun y hy ↦ by
    have hmul : t ^ 2 * (y - ex2Sol t) ≥ -(1 / 2) := by
      nlinarith [sq_nonneg t, (abs_le.mp hy).1]
    linarith [show t ^ 2 * y - t = (t ^ 2 * ex2Sol t - t) + t ^ 2 * (y - ex2Sol t) by ring]
  have hd1 := hden_ge y₁ hy₁; have hd2 := hden_ge y₂ hy₂
  have hid : ex2Rhs t y₁ - ex2Rhs t y₂ =
      (2 * t ^ 4 - t) * (y₂ - y₁) / ((t ^ 2 * y₁ - t) * (t ^ 2 * y₂ - t)) := by
    rw [ex2Rhs_apply, ex2Rhs_apply, div_sub_div _ _ (by linarith) (by linarith),
      div_eq_div_iff (mul_ne_zero (by linarith) (by linarith))
        (mul_ne_zero (by linarith) (by linarith))]
    ring
  rw [hid, abs_div, abs_mul, abs_mul, abs_sub_comm y₂ y₁]
  have ht4 : t ^ 4 ≤ 16 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  have ht_le4 : t ≤ t ^ 4 := by nlinarith [ht.1, show 1 ≤ t ^ 2 by nlinarith [ht.1]]
  have hnum : |2 * t ^ 4 - t| ≤ 31 := by
    rw [abs_of_nonneg (by linarith [ht.1, ht_le4])]; linarith [ht.1]
  have hden_prod : (1 / 4 : ℝ) ≤ |t ^ 2 * y₁ - t| * |t ^ 2 * y₂ - t| := by
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; nlinarith
  calc |2 * t ^ 4 - t| * |y₁ - y₂| / (|t ^ 2 * y₁ - t| * |t ^ 2 * y₂ - t|)
      ≤ 31 * |y₁ - y₂| / (1 / 4) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum (abs_nonneg _))
          (by norm_num) hden_prod
    _ = 124 * |y₁ - y₂| := by ring

/-- End-to-end $O(h^2)$ global convergence for the adaptive IMQ-RBF Euler method on Example 2
(``, Table 2) via tubular local-Lipschitz convergence on $[1, 2]$. -/
theorem ex2_imq_opt2_global_error_le :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (2 - 1) / (N : ℝ)
      let epsSeq : ℕ → ℝ := fun j ↦
        imqParamC1 (ex2Sol (uniformGrid 1 2 N j))
          (iteratedDerivWithin 2 ex2Sol (Set.Icc 1 2) (uniformGrid 1 2 N j))
      h ≤ h₀ → C * h ^ 2 ≤ 1 / 8 → ∀ n ≤ N,
        |ex2Sol (uniformGrid 1 2 N n) - paramEulerSeq (imqEulerStep ex2Rhs) epsSeq 1 h 2 n| ≤
          C * h ^ 2 :=
  imq_opt2_local_lipschitz_global_error_le (by norm_num) (ex2Sol_contDiffOn 3)
    ex2Sol_isIvpSolutionOn one_pos (fun _ ht ↦ (ex2Sol_lower_bound ht).trans (le_abs_self _))
    (by norm_num) (by norm_num) ex2_rhs_lipschitzOn_tube

/-- End-to-end $O(h^2)$ global convergence for the adaptive IQ-RBF Euler method on Example 2
(``, Table 2) via tubular local-Lipschitz convergence on $[1, 2]$. -/
theorem ex2_iq_opt2_global_error_le :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (2 - 1) / (N : ℝ)
      let epsSeq : ℕ → ℝ := fun j ↦
        iqParamC1 (ex2Sol (uniformGrid 1 2 N j))
          (iteratedDerivWithin 2 ex2Sol (Set.Icc 1 2) (uniformGrid 1 2 N j))
      h ≤ h₀ → C * h ^ 2 ≤ 1 / 8 → ∀ n ≤ N,
        |ex2Sol (uniformGrid 1 2 N n) - paramEulerSeq (iqEulerStep ex2Rhs) epsSeq 1 h 2 n| ≤
          C * h ^ 2 :=
  iq_opt2_local_lipschitz_global_error_le (by norm_num) (ex2Sol_contDiffOn 3)
    ex2Sol_isIvpSolutionOn one_pos (fun _ ht ↦ (ex2Sol_lower_bound ht).trans (le_abs_self _))
    (by norm_num) (by norm_num) ex2_rhs_lipschitzOn_tube

/-- End-to-end $O(h^2)$ global convergence for the closed-loop self-adaptive finite-difference
IMQ-RBF Euler rollout on Example 2 (Eq. (5.2), Table 2) for any initial parameter `eps₀`. -/
theorem ex2_imq_fd_global_error_le (eps₀ : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (2 - 1) / (N : ℝ)
      h ≤ h₀ → ∀ n ≤ N,
        |ex2Sol (uniformGrid 1 2 N n) -
          adaptiveRbfSeq (imqEulerStep ex2Rhs) imqFdParam ex2Rhs 1 h 2 eps₀ n| ≤ C * h ^ 2 :=
  imq_fd_local_lipschitz_global_error_le (by norm_num) (ex2Sol_contDiffOn 3)
    ex2Sol_isIvpSolutionOn one_pos (fun _ ht ↦ (ex2Sol_lower_bound ht).trans (le_abs_self _))
    (by norm_num) (by norm_num) ex2_rhs_lipschitzOn_tube eps₀

/-- End-to-end $O(h^2)$ global convergence for the closed-loop self-adaptive finite-difference
IQ-RBF Euler rollout on Example 2 (Eq. (5.2), Table 2) for any initial parameter `eps₀`. -/
theorem ex2_iq_fd_global_error_le (eps₀ : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (2 - 1) / (N : ℝ)
      h ≤ h₀ → ∀ n ≤ N,
        |ex2Sol (uniformGrid 1 2 N n) -
          adaptiveRbfSeq (iqEulerStep ex2Rhs) iqFdParam ex2Rhs 1 h 2 eps₀ n| ≤ C * h ^ 2 :=
  iq_fd_local_lipschitz_global_error_le (by norm_num) (ex2Sol_contDiffOn 3)
    ex2Sol_isIvpSolutionOn one_pos (fun _ ht ↦ (ex2Sol_lower_bound ht).trans (le_abs_self _))
    (by norm_num) (by norm_num) ex2_rhs_lipschitzOn_tube eps₀

/-! ### 3. Example 3 (``, Table 3): Stiff ODE $u' = -4 t^3 u^2$ on $[-10, 0]$ -/

/-- Exact solution $u(t) = (t^4 + 1)^{-1}$ of Example 3 (``). -/
noncomputable def ex3Sol (t : ℝ) : ℝ := (t ^ 4 + 1)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2105_05446.ex3Sol`. -/
theorem ex3Sol_def : ex3Sol = fun t ↦ (t ^ 4 + 1)⁻¹ := by rfl

/-- Evaluation formula for `Papers.arxiv_2105_05446.ex3Sol`. -/
@[simp, grind =]
theorem ex3Sol_apply (t : ℝ) : ex3Sol t = (t ^ 4 + 1)⁻¹ := by rfl

/-- Bounds $1 / 10001 \le \mathrm{ex3Sol}\ t \le 1$ on $[-10, 0]$. -/
theorem ex3Sol_bounds {t : ℝ} (ht : t ∈ Set.Icc (-10 : ℝ) 0) :
    1 / 10001 ≤ ex3Sol t ∧ ex3Sol t ≤ 1 := by
  rw [ex3Sol_apply]
  have ht4 : t ^ 4 ≤ 10000 := calc
    t ^ 4 = (t ^ 2) ^ 2 := by ring
    _ ≤ 100 ^ 2 := pow_le_pow_left₀ (sq_nonneg t) (by nlinarith [ht.1, ht.2]) 2
    _ = 10000 := by norm_num
  refine ⟨?_, inv_le_one_of_one_le₀ (by linarith [show 0 ≤ t ^ 4 by positivity])⟩
  rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]; linarith

/-- `ex3Sol` has derivative `-4 * t ^ 3 * (ex3Sol t) ^ 2` everywhere on $\mathbb{R}$. -/
theorem ex3Sol_hasDerivAt (t : ℝ) : HasDerivAt ex3Sol (-4 * t ^ 3 * (ex3Sol t) ^ 2) t := by
  have hden : t ^ 4 + 1 ≠ 0 := by positivity
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
  rw [ex3Sol_def]; convert ((hid.fun_pow 4).add_const 1).fun_inv hden using 1
  simp; ring

/-- `ex3Sol` solves the Example 3 IVP $u' = -4 t^3 u^2$ on $[-10, 0]$ with
$u(-10) = 1 / 10001$ (``). -/
theorem ex3Sol_isIvpSolutionOn :
    IsIvpSolutionOn (fun t u ↦ -4 * t ^ 3 * u ^ 2) (-10) 0 (1 / 10001) ex3Sol :=
  isIvpSolutionOn_iff.mpr
    ⟨by norm_num [ex3Sol_apply], fun t _ ↦ (ex3Sol_hasDerivAt t).hasDerivWithinAt⟩

/-- `ex3Sol` is $C^n$ on $[-10, 0]$ for every smoothness order $n$. -/
theorem ex3Sol_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n ex3Sol (Set.Icc (-10 : ℝ) 0) :=
  ((contDiffOn_id.pow 4).add contDiffOn_const).fun_inv fun t _ ↦ by dsimp; positivity

/-- Stiff gradient transition witnesses for Example 3 (``): `ex3Sol` grows from
$1 / 10001$ at $t = -10$ (with slope $4000 / 10001^2$) to slope $1$ at $t = -1$ and value $1$ at
$t = 0$. -/
theorem ex3Sol_stiff_witness :
    ex3Sol (-10) = 1 / 10001 ∧ ex3Sol 0 = 1 ∧
      deriv ex3Sol (-1) = 1 ∧ deriv ex3Sol (-10) = 4000 / 10001 ^ 2 := by
  refine ⟨by norm_num [ex3Sol_apply], by norm_num [ex3Sol_apply], ?_, ?_⟩
  · rw [(ex3Sol_hasDerivAt (-1)).deriv]; norm_num [ex3Sol_apply]
  · rw [(ex3Sol_hasDerivAt (-10)).deriv]; norm_num [ex3Sol_apply]

private lemma ex3_rhs_lipschitzOn_tube :
    ∀ t ∈ Set.Icc (-10 : ℝ) 0, ∀ y₁ y₂ : ℝ,
      |y₁ - ex3Sol t| ≤ 1 → |y₂ - ex3Sol t| ≤ 1 →
      |-4 * t ^ 3 * y₁ ^ 2 - (-4 * t ^ 3 * y₂ ^ 2)| ≤ 16000 * |y₁ - y₂| := by
  intro t ht y₁ y₂ hy₁ hy₂
  have hex : |ex3Sol t| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(ex3Sol_bounds ht).1], (ex3Sol_bounds ht).2⟩
  have hy1 := abs_le_two_of_sub_le_one hex hy₁
  have hy2 := abs_le_two_of_sub_le_one hex hy₂
  have ht3 : |t| ^ 3 ≤ 1000 :=
    (pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩) 3).trans_eq
      (by norm_num)
  calc |-4 * t ^ 3 * y₁ ^ 2 - (-4 * t ^ 3 * y₂ ^ 2)|
      = 4 * |t| ^ 3 * |y₁ + y₂| * |y₁ - y₂| := by
        rw [← abs_neg, show -(-4 * t ^ 3 * y₁ ^ 2 - -4 * t ^ 3 * y₂ ^ 2) =
          4 * t ^ 3 * (y₁ + y₂) * (y₁ - y₂) by ring, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num), abs_pow]
    _ ≤ 4 * 1000 * (|y₁| + |y₂|) * |y₁ - y₂| := by gcongr; exact abs_add_le _ _
    _ ≤ 16000 * |y₁ - y₂| := by gcongr; linarith

/-- End-to-end $O(h^2)$ global convergence for the adaptive IMQ-RBF Euler method on Example 3
(``, Table 3) via tubular local-Lipschitz convergence on $[-10, 0]$. -/
theorem ex3_imq_opt2_global_error_le :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (0 - (-10)) / (N : ℝ)
      let epsSeq : ℕ → ℝ := fun j ↦
        imqParamC1 (ex3Sol (uniformGrid (-10) 0 N j))
          (iteratedDerivWithin 2 ex3Sol (Set.Icc (-10) 0) (uniformGrid (-10) 0 N j))
      h ≤ h₀ → C * h ^ 2 ≤ 1 → ∀ n ≤ N,
        |ex3Sol (uniformGrid (-10) 0 N n) -
          paramEulerSeq (imqEulerStep fun t u ↦ -4 * t ^ 3 * u ^ 2) epsSeq (-10) h
            (1 / 10001) n| ≤ C * h ^ 2 :=
  imq_opt2_local_lipschitz_global_error_le (by norm_num) (ex3Sol_contDiffOn 3)
    ex3Sol_isIvpSolutionOn (by norm_num) (fun _ ht ↦ (ex3Sol_bounds ht).1.trans (le_abs_self _))
    one_pos (by norm_num) ex3_rhs_lipschitzOn_tube

/-- End-to-end $O(h^2)$ global convergence for the adaptive IQ-RBF Euler method on Example 3
(``, Table 3) via tubular local-Lipschitz convergence on $[-10, 0]$. -/
theorem ex3_iq_opt2_global_error_le :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (0 - (-10)) / (N : ℝ)
      let epsSeq : ℕ → ℝ := fun j ↦
        iqParamC1 (ex3Sol (uniformGrid (-10) 0 N j))
          (iteratedDerivWithin 2 ex3Sol (Set.Icc (-10) 0) (uniformGrid (-10) 0 N j))
      h ≤ h₀ → C * h ^ 2 ≤ 1 → ∀ n ≤ N,
        |ex3Sol (uniformGrid (-10) 0 N n) -
          paramEulerSeq (iqEulerStep fun t u ↦ -4 * t ^ 3 * u ^ 2) epsSeq (-10) h
            (1 / 10001) n| ≤ C * h ^ 2 :=
  iq_opt2_local_lipschitz_global_error_le (by norm_num) (ex3Sol_contDiffOn 3)
    ex3Sol_isIvpSolutionOn (by norm_num) (fun _ ht ↦ (ex3Sol_bounds ht).1.trans (le_abs_self _))
    one_pos (by norm_num) ex3_rhs_lipschitzOn_tube

/-- End-to-end $O(h^2)$ global convergence for the closed-loop self-adaptive finite-difference
IMQ-RBF Euler rollout on Example 3 (Eq. (5.3), Table 3) for any initial parameter `eps₀`. -/
theorem ex3_imq_fd_global_error_le (eps₀ : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (0 - (-10)) / (N : ℝ)
      h ≤ h₀ → ∀ n ≤ N,
        |ex3Sol (uniformGrid (-10) 0 N n) -
          adaptiveRbfSeq (imqEulerStep fun t u ↦ -4 * t ^ 3 * u ^ 2) imqFdParam
            (fun t u ↦ -4 * t ^ 3 * u ^ 2) (-10) h (1 / 10001) eps₀ n| ≤ C * h ^ 2 :=
  imq_fd_local_lipschitz_global_error_le (by norm_num) (ex3Sol_contDiffOn 3)
    ex3Sol_isIvpSolutionOn (by norm_num) (fun _ ht ↦ (ex3Sol_bounds ht).1.trans (le_abs_self _))
    one_pos (by norm_num) ex3_rhs_lipschitzOn_tube eps₀

/-- End-to-end $O(h^2)$ global convergence for the closed-loop self-adaptive finite-difference
IQ-RBF Euler rollout on Example 3 (Eq. (5.3), Table 3) for any initial parameter `eps₀`. -/
theorem ex3_iq_fd_global_error_le (eps₀ : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (0 - (-10)) / (N : ℝ)
      h ≤ h₀ → ∀ n ≤ N,
        |ex3Sol (uniformGrid (-10) 0 N n) -
          adaptiveRbfSeq (iqEulerStep fun t u ↦ -4 * t ^ 3 * u ^ 2) iqFdParam
            (fun t u ↦ -4 * t ^ 3 * u ^ 2) (-10) h (1 / 10001) eps₀ n| ≤ C * h ^ 2 :=
  iq_fd_local_lipschitz_global_error_le (by norm_num) (ex3Sol_contDiffOn 3)
    ex3Sol_isIvpSolutionOn (by norm_num) (fun _ ht ↦ (ex3Sol_bounds ht).1.trans (le_abs_self _))
    one_pos (by norm_num) ex3_rhs_lipschitzOn_tube eps₀

end Papers.arxiv_2105_05446

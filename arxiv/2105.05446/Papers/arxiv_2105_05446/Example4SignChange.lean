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

/-!
# Example 4 Sign Change, C1 Blow-Up, and C2 Parameter Bounds (`arXiv:2105.05446`)

This module formalizes the exact solution $u(t) = e^t - 2$ of Example 4 (``,
$u' = u + 2$ on $[0, 1]$, $u(0) = -1$), its sign change at $\ln 2 \in (0, 1)$, the resulting
blow-up of the unregularized C1 shape parameters `imqParamC1` and `iqParamC1` (case NC,
``), and the stepwise and asymptotic $O(h)$ bounds on $\lvert \varepsilon^2 h^2
\rvert$ under C2 regularization (``, ``, $p = 1$) from Section 5
(``) of Samala Rathan and Deepit Shah, *Construction and comparative study of Euler
method with adaptive IQ and IMQ-RBFs*
(`arXiv:2105.05446`, `Adaptive-Euler.tex`).

## Main declarations

* **Example 4 exact solution and sign change (``)**:
  `Papers.arxiv_2105_05446.ex4Sol`, `Papers.arxiv_2105_05446.ex4Sol_def`,
  `Papers.arxiv_2105_05446.ex4Sol_apply`,
  `Papers.arxiv_2105_05446.ex4Sol_isIvpSolutionOn`,
  `Papers.arxiv_2105_05446.ex4Sol_contDiffOn`,
  `Papers.arxiv_2105_05446.ex4Sol_eq_zero_iff`,
  `Papers.arxiv_2105_05446.log_two_mem_Ioo`.
* **Case NC C1 blow-up (``)**:
  `Papers.arxiv_2105_05446.tendsto_abs_imqParamC1_ex4_atTop`,
  `Papers.arxiv_2105_05446.tendsto_abs_iqParamC1_ex4_atTop`.
* **C2 step inequalities and parameter bounds (``, ``)**:
  `Papers.arxiv_2105_05446.abs_real_sign_le_one`,
  `Papers.arxiv_2105_05446.imq_C2_param_step_ineq`,
  `Papers.arxiv_2105_05446.iq_C2_param_step_ineq`,
  `Papers.arxiv_2105_05446.abs_imqParamC2_mul_sq_le`,
  `Papers.arxiv_2105_05446.abs_iqParamC2_mul_sq_le`,
  `Papers.arxiv_2105_05446.tendsto_abs_imqParamC2_mul_sq_zero`,
  `Papers.arxiv_2105_05446.tendsto_abs_iqParamC2_mul_sq_zero`.
* **Sanity check**: `Papers.arxiv_2105_05446.ex4Sol_sign_flip_sanity`.

## Source correspondence

`Adaptive-Euler.tex`:
* Section 5 (``), Example 4 (``, ``–``):
  `ex4Sol`, `ex4Sol_isIvpSolutionOn`, `ex4Sol_eq_zero_iff`, `log_two_mem_Ioo`,
  `tendsto_abs_imqParamC1_ex4_atTop`, `tendsto_abs_iqParamC1_ex4_atTop`,
  `abs_imqParamC2_mul_sq_le`, `abs_iqParamC2_mul_sq_le`,
  `tendsto_abs_imqParamC2_mul_sq_zero`, `tendsto_abs_iqParamC2_mul_sq_zero`.

## Formalization Notes

None (the C1 reference discrepancy for IQ-RBF is documented in
`AdaptiveParametersAndRollouts.lean`).
-/

public section

namespace Papers.arxiv_2105_05446

open Filter
open scoped Topology

/-! ### 1. Example 4 Exact Solution, Sign Change, and C1 Blow-Up (``) -/

/-- Exact solution $u(t) = e^t - 2$ of Example 4 (``). -/
noncomputable def ex4Sol (t : ℝ) : ℝ :=
  Real.exp t - 2

/-- Definitional unfolding of `ex4Sol`. -/
theorem ex4Sol_def : ex4Sol = fun t ↦ Real.exp t - 2 := by rfl

/-- Evaluation formula for `ex4Sol`. -/
@[simp, grind =]
theorem ex4Sol_apply (t : ℝ) : ex4Sol t = Real.exp t - 2 := by rfl

/-- `ex4Sol` solves the Example 4 IVP $u' = u + 2$ on $[0, 1]$ with $u(0) = -1$
(``). -/
theorem ex4Sol_isIvpSolutionOn : IsIvpSolutionOn (fun _ u ↦ u + 2) 0 1 (-1) ex4Sol := by
  rw [ex4Sol_def]
  exact isIvpSolutionOn_exp_sub_two

/-- `ex4Sol` is $C^n$ on $[0, 1]$ for every smoothness order $n$. -/
theorem ex4Sol_contDiffOn (n : WithTop ℕ∞) : ContDiffOn ℝ n ex4Sol (Set.Icc (0 : ℝ) 1) := by
  rw [ex4Sol_def]
  exact ((Real.contDiff_exp.of_le le_top).sub contDiff_const).contDiffOn

/-- Unique zero characterization of `ex4Sol`: `ex4Sol t = 0 ↔ t = Real.log 2`. -/
theorem ex4Sol_eq_zero_iff (t : ℝ) : ex4Sol t = 0 ↔ t = Real.log 2 := by
  rw [ex4Sol_apply, sub_eq_zero]
  exact ⟨fun h ↦ by rw [← h, Real.log_exp], fun h ↦ by rw [h, Real.exp_log (by norm_num)]⟩

/-- The sign-change point $\ln 2$ lies strictly inside $(0, 1)$. -/
theorem log_two_mem_Ioo : Real.log 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨Real.log_pos one_lt_two, ?_⟩
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.add_one_lt_exp one_ne_zero]

private lemma ex4Sol_second_deriv (t : ℝ) : iteratedDeriv 2 ex4Sol t = Real.exp t := by
  have h1 : deriv ex4Sol = Real.exp := by
    ext s
    rw [ex4Sol_def]
    exact ((Real.hasDerivAt_exp s).sub_const 2).deriv
  rw [iteratedDeriv_succ', iteratedDeriv_one, h1, Real.deriv_exp]

private lemma tendsto_abs_ex4_div_atTop :
    Tendsto (fun t ↦ Real.exp t / |ex4Sol t|) (𝓝[≠] (Real.log 2)) atTop := by
  have hcont : Continuous ex4Sol := by
    rw [ex4Sol_def]
    exact Real.continuous_exp.sub continuous_const
  have ht0 : Tendsto (fun t ↦ |ex4Sol t|) (𝓝 (Real.log 2)) (𝓝 0) := by
    simpa [ex4Sol_apply, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
      (hcont.abs.tendsto (Real.log 2))
  have hzero : Tendsto (fun t ↦ |ex4Sol t|) (𝓝[≠] (Real.log 2)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨ht0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact abs_pos.mpr (mt (ex4Sol_eq_zero_iff t).mp ht)
  have h0 : Tendsto Real.exp (𝓝 (Real.log 2)) (𝓝 2) := by
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
      Real.continuous_exp.tendsto (Real.log 2)
  simpa [div_eq_mul_inv] using
    (h0.mono_left nhdsWithin_le_nhds).pos_mul_atTop (by norm_num : (0 : ℝ) < 2)
      hzero.inv_tendsto_nhdsGT_zero

/-- Blow-up of the unregularized IMQ C1 shape parameter at $t = \ln 2$ (case NC):
$\lvert \mathrm{imqParamC1}\ u(t)\ u''(t) \rvert \to \infty$ as $t \to \ln 2$, $t \ne \ln 2$. -/
theorem tendsto_abs_imqParamC1_ex4_atTop :
    Tendsto (fun t ↦ |imqParamC1 (ex4Sol t) (iteratedDeriv 2 ex4Sol t)|)
      (𝓝[≠] (Real.log 2)) atTop := by
  refine tendsto_abs_ex4_div_atTop.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [imqParamC1_of_ne_zero (mt (ex4Sol_eq_zero_iff t).mp ht), ex4Sol_second_deriv t,
    abs_div, abs_neg, abs_of_pos (Real.exp_pos t)]

/-- Blow-up of the unregularized IQ C1 shape parameter at $t = \ln 2$ (case NC):
$\lvert \mathrm{iqParamC1}\ u(t)\ u''(t) \rvert \to \infty$ as $t \to \ln 2$, $t \ne \ln 2$. -/
theorem tendsto_abs_iqParamC1_ex4_atTop :
    Tendsto (fun t ↦ |iqParamC1 (ex4Sol t) (iteratedDeriv 2 ex4Sol t)|)
      (𝓝[≠] (Real.log 2)) atTop := by
  have hhalf := tendsto_const_nhds.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    tendsto_abs_imqParamC1_ex4_atTop
  refine hhalf.congr fun t ↦ ?_
  rw [iqParamC1_eq_half_imqParamC1, abs_div, abs_two]
  ring

/-! ### 2. C2 Regularization Step Inequalities and Parameter Bounds (``, ``) -/

/-- Bound $\lvert \mathrm{Real.sign}\ x \rvert \le 1$ for every real number $x$. -/
theorem abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

/-- Stepwise upper bounds on $\lvert \varepsilon h^2 \rvert$ and $\lvert u \varepsilon h^2 \rvert$
for the IMQ C2 parameter `imqParamC2` with exponent $p = 1$ (``). -/
theorem imq_C2_param_step_ineq {L h : ℝ} (hh : 0 < h) (fPrev fCurr u : ℝ) :
    let eps := imqParamC2 fPrev fCurr h u 1 L
    |eps * h ^ 2| ≤
      (if |u| ≤ h ^ (1 : ℝ) then |L| * h ^ 2 else |fCurr - fPrev| * (h / |u|)) ∧
    |u * (eps * h ^ 2)| ≤
      (if |u| ≤ h ^ (1 : ℝ) then |u| * (|L| * h ^ 2) else |fCurr - fPrev| * h) := by
  intro eps
  by_cases hle : |u| ≤ h ^ (1 : ℝ)
  · simp only [hle, ↓reduceIte]
    have h1 : |eps * h ^ 2| ≤ |L| * h ^ 2 := by
      rw [show eps = Real.sign ((fCurr - fPrev) * h * u) * L from
        imqParamC2_of_abs_le fPrev fCurr h L hle, abs_mul, abs_mul, abs_sq]
      calc |Real.sign ((fCurr - fPrev) * h * u)| * |L| * h ^ 2
          ≤ 1 * |L| * h ^ 2 := by gcongr; exact abs_real_sign_le_one _
        _ = |L| * h ^ 2 := by rw [one_mul]
    exact ⟨h1, by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)⟩
  · simp only [hle, ↓reduceIte]
    have hlt : h ^ (1 : ℝ) < |u| := lt_of_not_ge hle
    have hu_gt : h < |u| := by simpa [Real.rpow_one] using hlt
    have hu_ne : u ≠ 0 := abs_pos.mp (hh.trans hu_gt)
    have heps : eps = -(fCurr - fPrev) / (h * u) := by
      simpa [imqFdParam_apply] using imqParamC2_of_lt_abs fPrev fCurr h L hlt
    refine ⟨?_, ?_⟩
    · rw [heps, abs_mul, abs_div, abs_neg, abs_mul, abs_sq, abs_of_pos hh]
      apply le_of_eq
      field_simp [hh.ne', abs_ne_zero.mpr hu_ne]
    · rw [heps, show u * (-(fCurr - fPrev) / (h * u) * h ^ 2) = -(fCurr - fPrev) * h by
          field_simp [hh.ne', hu_ne], abs_mul, abs_neg, abs_of_pos hh]

/-- Stepwise upper bounds on $\lvert \varepsilon h^2 \rvert$ and $\lvert u \varepsilon h^2 \rvert$
for the IQ C2 parameter `iqParamC2` with exponent $p = 1$ (``). -/
theorem iq_C2_param_step_ineq {L h : ℝ} (hh : 0 < h) (fPrev fCurr u : ℝ) :
    let eps := iqParamC2 fPrev fCurr h u 1 L
    |eps * h ^ 2| ≤
      (if |u| ≤ h ^ (1 : ℝ) then |L| * h ^ 2 else |fCurr - fPrev| * (h / |u|)) ∧
    |u * (eps * h ^ 2)| ≤
      (if |u| ≤ h ^ (1 : ℝ) then |u| * (|L| * h ^ 2) else |fCurr - fPrev| * h) := by
  intro eps
  by_cases hle : |u| ≤ h ^ (1 : ℝ)
  · simp only [hle, ↓reduceIte]
    have h1 : |eps * h ^ 2| ≤ |L| * h ^ 2 := by
      rw [show eps = Real.sign ((fCurr - fPrev) * (2 * h * u)) * L from
        iqParamC2_of_abs_le fPrev fCurr h L hle, abs_mul, abs_mul, abs_sq]
      calc |Real.sign ((fCurr - fPrev) * (2 * h * u))| * |L| * h ^ 2
          ≤ 1 * |L| * h ^ 2 := by gcongr; exact abs_real_sign_le_one _
        _ = |L| * h ^ 2 := by rw [one_mul]
    exact ⟨h1, by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)⟩
  · simp only [hle, ↓reduceIte]
    have hlt : h ^ (1 : ℝ) < |u| := lt_of_not_ge hle
    have hu_gt : h < |u| := by simpa [Real.rpow_one] using hlt
    have hu_ne : u ≠ 0 := abs_pos.mp (hh.trans hu_gt)
    have heps : eps = -(fCurr - fPrev) / (2 * h * u) := by
      simpa [iqFdParam_apply] using iqParamC2_of_lt_abs fPrev fCurr h L hlt
    refine ⟨?_, ?_⟩
    · rw [heps, abs_mul, abs_div, abs_neg, abs_mul, abs_mul, abs_two, abs_sq, abs_of_pos hh]
      calc |fCurr - fPrev| / (2 * h * |u|) * h ^ 2
          = (|fCurr - fPrev| / 2) * (h / |u|) := by field_simp [hh.ne', abs_ne_zero.mpr hu_ne]
        _ ≤ |fCurr - fPrev| * (h / |u|) := by gcongr; linarith [abs_nonneg (fCurr - fPrev)]
    · rw [heps, show u * (-(fCurr - fPrev) / (2 * h * u) * h ^ 2) = -(fCurr - fPrev) * h / 2 by
          field_simp [hh.ne', hu_ne], abs_div, abs_mul, abs_neg, abs_two, abs_of_pos hh]
      linarith [mul_nonneg (abs_nonneg (fCurr - fPrev)) hh.le]

private lemma c2_mul_sq_of_step_ineq {eps h u L C₀ C_L : ℝ} (hh : 0 < h)
    (hf : |eps * h ^ 2| ≤
      (if |u| ≤ h ^ (1 : ℝ) then |L| * h ^ 2 else C₀ * h * (h / |u|)))
    (hL : |L| * h ≤ C_L) (hC₀ : 0 ≤ C₀) :
    |eps * h ^ 2| ≤ max C₀ C_L * h := by
  by_cases hle : |u| ≤ h ^ (1 : ℝ)
  · simp only [hle, ↓reduceIte] at hf
    calc |eps * h ^ 2| ≤ |L| * h ^ 2 := hf
      _ = (|L| * h) * h := by ring
      _ ≤ C_L * h := mul_le_mul_of_nonneg_right hL hh.le
      _ ≤ max C₀ C_L * h := mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le
  · simp only [hle, ↓reduceIte] at hf
    have hu_gt : h < |u| := by simpa [Real.rpow_one] using lt_of_not_ge hle
    calc |eps * h ^ 2| ≤ (C₀ * h) * (h / |u|) := hf
      _ ≤ (C₀ * h) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (hh.trans hu_gt)).mpr hu_gt.le) (by positivity)
      _ ≤ max C₀ C_L * h := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le

/-- Uniform $O(h)$ bound on $\lvert \mathrm{imqParamC2} \rvert h^2$ for $p = 1$ whenever
$\lvert f_{\mathrm{curr}} - f_{\mathrm{prev}} \rvert \le C_0 h$ and $\lvert L \rvert h \le C_L$
(``). -/
theorem abs_imqParamC2_mul_sq_le {fPrev fCurr h u L C₀ C_L : ℝ}
    (hh : 0 < h) (hC₀ : 0 ≤ C₀) (hf : |fCurr - fPrev| ≤ C₀ * h) (hL : |L| * h ≤ C_L) :
    |imqParamC2 fPrev fCurr h u 1 L| * h ^ 2 ≤ max C₀ C_L * h := by
  rw [← abs_sq h, ← abs_mul]
  have h1 := (imq_C2_param_step_ineq (L := L) hh fPrev fCurr u).1
  refine c2_mul_sq_of_step_ineq (u := u) hh (h1.trans ?_) hL hC₀
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right hf (by positivity)

/-- Uniform $O(h)$ bound on $\lvert \mathrm{iqParamC2} \rvert h^2$ for $p = 1$ whenever
$\lvert f_{\mathrm{curr}} - f_{\mathrm{prev}} \rvert \le C_0 h$ and $\lvert L \rvert h \le C_L$
(``). -/
theorem abs_iqParamC2_mul_sq_le {fPrev fCurr h u L C₀ C_L : ℝ}
    (hh : 0 < h) (hC₀ : 0 ≤ C₀) (hf : |fCurr - fPrev| ≤ C₀ * h) (hL : |L| * h ≤ C_L) :
    |iqParamC2 fPrev fCurr h u 1 L| * h ^ 2 ≤ max C₀ C_L * h := by
  rw [← abs_sq h, ← abs_mul]
  have h1 := (iq_C2_param_step_ineq (L := L) hh fPrev fCurr u).1
  refine c2_mul_sq_of_step_ineq (u := u) hh (h1.trans ?_) hL hC₀
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right hf (by positivity)

private lemma tendsto_const_mul_id_nhdsGT (c : ℝ) :
    Tendsto (fun h : ℝ ↦ c * h) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun h : ℝ ↦ c * h) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Pointwise convergence to $0$ of $\lvert \mathrm{imqParamC2} \rvert h^2$ as $h \to 0^+$ for
$p = 1$ whenever $\lvert f_{\mathrm{curr}}(h) - f_{\mathrm{prev}}(h) \rvert \le C_0 h$ and
$\lvert L(h) \rvert h \le C_L$ (``). -/
theorem tendsto_abs_imqParamC2_mul_sq_zero {fPrev fCurr u L : ℝ → ℝ} {C₀ C_L : ℝ}
    (hC₀ : 0 ≤ C₀)
    (hf : ∀ᶠ h in 𝓝[>] (0 : ℝ), |fCurr h - fPrev h| ≤ C₀ * h)
    (hL : ∀ᶠ h in 𝓝[>] (0 : ℝ), |L h| * h ≤ C_L) :
    Tendsto (fun h ↦ |imqParamC2 (fPrev h) (fCurr h) h (u h) 1 (L h)| * h ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_const_mul_id_nhdsGT (max C₀ C_L))
  filter_upwards [self_mem_nhdsWithin, hf, hL] with h hh hfh hLh
  exact abs_imqParamC2_mul_sq_le hh hC₀ hfh hLh

/-- Pointwise convergence to $0$ of $\lvert \mathrm{iqParamC2} \rvert h^2$ as $h \to 0^+$ for
$p = 1$ whenever $\lvert f_{\mathrm{curr}}(h) - f_{\mathrm{prev}}(h) \rvert \le C_0 h$ and
$\lvert L(h) \rvert h \le C_L$ (``). -/
theorem tendsto_abs_iqParamC2_mul_sq_zero {fPrev fCurr u L : ℝ → ℝ} {C₀ C_L : ℝ}
    (hC₀ : 0 ≤ C₀)
    (hf : ∀ᶠ h in 𝓝[>] (0 : ℝ), |fCurr h - fPrev h| ≤ C₀ * h)
    (hL : ∀ᶠ h in 𝓝[>] (0 : ℝ), |L h| * h ≤ C_L) :
    Tendsto (fun h ↦ |iqParamC2 (fPrev h) (fCurr h) h (u h) 1 (L h)| * h ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_const_mul_id_nhdsGT (max C₀ C_L))
  filter_upwards [self_mem_nhdsWithin, hf, hL] with h hh hfh hLh
  exact abs_iqParamC2_mul_sq_le hh hC₀ hfh hLh

/-! ### 3. Non-Vacuity Sanity Check -/

/-- Non-vacuity witness verifying that `ex4Sol` changes sign across $[0, 1]$:
$\mathrm{ex4Sol}(0) < 0 < \mathrm{ex4Sol}(1)$. -/
theorem ex4Sol_sign_flip_sanity : ex4Sol 0 < 0 ∧ 0 < ex4Sol 1 := by
  rw [ex4Sol_apply, ex4Sol_apply, Real.exp_zero]
  refine ⟨by norm_num, ?_⟩
  linarith [Real.add_one_lt_exp one_ne_zero]

end Papers.arxiv_2105_05446

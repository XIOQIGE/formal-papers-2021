module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yogita Mahatekar, Pallavi S. Scindia, "A New family of methods for solving delay differential
equations", arXiv:2102.06925 (2021-02-13), https://arxiv.org/abs/2102.06925. Original paper
copyright (c) 2021 Yogita Mahatekar, Pallavi S. Scindia, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2102_06925.LocalError

/-!
# Error Analysis and Convergence of Improved Implicit Euler ($\theta = 1$)

This module formalizes (under standard Lean axioms) the divided-difference local truncation error,
one-step nodal error identities and delay-coupled recurrence bounds, sharp $O(h)$ truncation bound,
discrete delay Grönwall global error bound, and mesh-refinement convergence as $h \to 0$ for the
improved implicit Euler ($\theta = 1$) member of the NIM $\theta$-method family on arbitrary real
normed spaces `E`, corresponding to Section 4.1 of Yogita Mahatekar and Pallavi S. Scindia,
*A New family of methods for solving delay differential equations* (`arXiv:2102.06925v1`).

## Main declarations

- **Divided-difference truncation error and one-step algebraic identity**:
  `Papers.arxiv_2102_06925.eulerNIMTruncationError` (`_def`, `_zero`, `_of_ne_zero`, `_of_pos`),
  `Papers.arxiv_2102_06925.eulerNIM_one_step_error_eq`.
- **One-step and exact-delay truncation error bounds**:
  `Papers.arxiv_2102_06925.eulerNIM_one_step_error_delay_coupled_le`,
  `Papers.arxiv_2102_06925.eulerNIM_one_step_error_le`,
  `Papers.arxiv_2102_06925.eulerNIM_exactDelay_truncation_le`.
- **Discrete Grönwall global error bound and mesh-refinement convergence**:
  `Papers.arxiv_2102_06925.eulerNIM_geom_sum_bound`,
  `Papers.arxiv_2102_06925.eulerNIM_global_error_le`,
  `Papers.arxiv_2102_06925.eulerNIM_tendsto_zero`,
  `Papers.arxiv_2102_06925.eulerNIM_tendsto_zero_of_contDiffOn`.

## Source correspondence

- `p5familyddewithjpg.tex` (`arXiv:2102.06925v1`), Section 4.1
  (``–``, lines 259–295):
  - Divided-difference truncation error $T_n$ and nodal error identity
    (``–``, lines 263–271):
    `Papers.arxiv_2102_06925.eulerNIMTruncationError`,
    `Papers.arxiv_2102_06925.eulerNIM_one_step_error_eq`.
  - One-step recurrence inequality (``, lines 272–280):
    `Papers.arxiv_2102_06925.eulerNIM_one_step_error_delay_coupled_le`,
    `Papers.arxiv_2102_06925.eulerNIM_one_step_error_le`.
  - Truncation bound, geometric series summation, and $O(h)$ global convergence (lines 281–295):
    `Papers.arxiv_2102_06925.eulerNIM_exactDelay_truncation_le`,
    `Papers.arxiv_2102_06925.eulerNIM_geom_sum_bound`,
    `Papers.arxiv_2102_06925.eulerNIM_global_error_le`,
    `Papers.arxiv_2102_06925.eulerNIM_tendsto_zero`,
    `Papers.arxiv_2102_06925.eulerNIM_tendsto_zero_of_contDiffOn`.

## Formalization Notes

- **Geometric-sum exponent and quadratic-to-exponential bound (lines 286–289)**: Line 286 writes
  numerator exponent $n - 1$ rather than $n$ in the finite geometric series
  $\sum_{j=0}^{n-1} (1 + h L + h^2 L^2)^j =
  \frac{(1 + h L + h^2 L^2)^n - 1}{(1 + h L + h^2 L^2) - 1}$,
  and bounds $(1 + h L_1 + h^2 L_1^2)^n$ above by $e^{n h L_1}$ even though $1 + r + r^2 > e^r$ for
  small $r = h L_1 > 0$. `Papers.arxiv_2102_06925.eulerNIM_geom_sum_bound` establishes the exact
  index-$n$ geometric sum together with $(1 + h L + h^2 L^2)^n \le \exp(t_n L (1 + h L))$.
- **Truncation bound predictor residual and delay coupling (lines 291–293)**: Line 291 bounds
  $|T_n|$ by $\frac{h M_2}{2}$ (where $\|y''\| \le M_2$), overlooking that eq. (`\ref{em23}`)
  evaluates $f$ at the explicit predictor $y(t_n) + h f(t_{n+1}, y(t_n), \nu_{n+1})$ rather than
  $y(t_{n+1})$. This predictor defect contributes the additional $O(h^2)$ residual
  $h^2 L_1 (\frac{1}{2} M_2 + L_1 M_1)$ in
  `Papers.arxiv_2102_06925.eulerNIM_exactDelay_truncation_le` and couples delayed-state errors via
  $L_2$ for $n + 1 \ge m$, yielding the sharp global growth factor $(L_1 + L_2)(1 + h L_1)$ in
  `Papers.arxiv_2102_06925.eulerNIM_global_error_le` and
  `Papers.arxiv_2102_06925.eulerNIM_tendsto_zero`.
-/

public section

namespace Papers.arxiv_2102_06925

open scoped Topology

/-! ### 1. Algebraic Truncation Error and One-Step Error Identity ($\theta = 1$) -/

section EulerNIMAlgebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Divided-difference truncation error $T_n$ of the improved implicit Euler ($\theta = 1$) method
along an analytical curve $y$ and delayed sequence $\nu$:
$$T_n = \frac{y(t_{n+1}) - y(t_n)}{h} -
  f\bigl(t_{n+1}, y(t_n) + h f(t_{n+1}, y(t_n), \nu_{n+1}), \nu_{n+1}\bigr)$$
for $h \ne 0$, and $0$ at $h = 0$. -/
noncomputable def eulerNIMTruncationError (f : ℝ → E → E → E) (y : ℝ → E) (ν : ℕ → E)
    (h : ℝ) (n : ℕ) : E :=
  if h = 0 then 0 else
    h⁻¹ • (y (gridTime h (n + 1)) - y (gridTime h n)) -
      f (gridTime h (n + 1))
        (y (gridTime h n) + h • f (gridTime h (n + 1)) (y (gridTime h n)) (ν (n + 1)))
        (ν (n + 1))

/-- Definitional unfolding of `eulerNIMTruncationError`. -/
theorem eulerNIMTruncationError_def (f : ℝ → E → E → E) (y : ℝ → E) (ν : ℕ → E)
    (h : ℝ) (n : ℕ) :
    eulerNIMTruncationError f y ν h n =
      if h = 0 then 0 else
        h⁻¹ • (y (gridTime h (n + 1)) - y (gridTime h n)) -
          f (gridTime h (n + 1))
            (y (gridTime h n) + h • f (gridTime h (n + 1)) (y (gridTime h n)) (ν (n + 1)))
            (ν (n + 1)) := by rfl

/-- Totalized value of `eulerNIMTruncationError` at $h = 0$. -/
@[simp, grind =] lemma eulerNIMTruncationError_zero (f : ℝ → E → E → E) (y : ℝ → E)
    (ν : ℕ → E) (n : ℕ) :
    eulerNIMTruncationError f y ν 0 n = 0 := by simp [eulerNIMTruncationError_def]

/-- Evaluation of `eulerNIMTruncationError` for nonzero step size $h \ne 0$. -/
@[simp, grind =] lemma eulerNIMTruncationError_of_ne_zero (f : ℝ → E → E → E) (y : ℝ → E)
    (ν : ℕ → E) {h : ℝ} (hh : h ≠ 0) (n : ℕ) :
    eulerNIMTruncationError f y ν h n =
      h⁻¹ • (y (gridTime h (n + 1)) - y (gridTime h n)) -
        f (gridTime h (n + 1))
          (y (gridTime h n) + h • f (gridTime h (n + 1)) (y (gridTime h n)) (ν (n + 1)))
          (ν (n + 1)) := by
  rw [eulerNIMTruncationError_def]
  exact ite_eq_right hh

/-- Evaluation of `eulerNIMTruncationError` for strictly positive step size $h > 0$. -/
theorem eulerNIMTruncationError_of_pos (f : ℝ → E → E → E) (y : ℝ → E) (ν : ℕ → E)
    {h : ℝ} (hh : 0 < h) (n : ℕ) :
    eulerNIMTruncationError f y ν h n =
      h⁻¹ • (y (gridTime h (n + 1)) - y (gridTime h n)) -
        f (gridTime h (n + 1))
          (y (gridTime h n) + h • f (gridTime h (n + 1)) (y (gridTime h n)) (ν (n + 1)))
          (ν (n + 1)) :=
  eulerNIMTruncationError_of_ne_zero f y ν hh.ne' n

/-- **One-step error identity for improved implicit Euler ($\theta = 1$)**: subtracting the
numerical update $y_{n+1} = y_n + h f(t_{n+1}, y_n + h f(t_{n+1}, y_n, \nu_{n+1}), \nu_{n+1})$ from
the analytical truncation definition expresses $T_n$ in terms of the nodal errors
$e_k = y(t_k) - y_k$ ($0 < m$, $0 < h$). -/
theorem eulerNIM_one_step_error_eq (f : ℝ → E → E → E) (φ y : ℝ → E) {h : ℝ} {m : ℕ}
    (hm : 0 < m) (hh : 0 < h) (n : ℕ) :
    let yn := delayThetaSeq f φ h m 1
    let ν := delayApprox φ h m yn
    eulerNIMTruncationError f y ν h n =
      h⁻¹ • ((y (gridTime h (n + 1)) - yn (n + 1)) - (y (gridTime h n) - yn n)) -
        f (gridTime h (n + 1))
          (y (gridTime h n) + h • f (gridTime h (n + 1)) (y (gridTime h n)) (ν (n + 1)))
          (ν (n + 1)) +
        f (gridTime h (n + 1))
          (yn n + h • f (gridTime h (n + 1)) (yn n) (ν (n + 1)))
          (ν (n + 1)) := by
  intro yn ν
  rw [eulerNIMTruncationError_of_pos f y ν hh n]
  have hdiv : h⁻¹ • (yn (n + 1) - yn n) =
      f (gridTime h (n + 1)) (yn n + h • f (gridTime h (n + 1)) (yn n) (ν (n + 1)))
        (ν (n + 1)) := by
    dsimp only [yn, ν]
    rw [delayThetaSeq_succ f φ h hm 1 n, delayThetaStep_one, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hh.ne', one_smul]
  have hsplit : h⁻¹ • ((y (gridTime h (n + 1)) - yn (n + 1)) - (y (gridTime h n) - yn n)) =
      h⁻¹ • (y (gridTime h (n + 1)) - y (gridTime h n)) - h⁻¹ • (yn (n + 1) - yn n) := by module
  rw [hsplit, hdiv]; abel

end EulerNIMAlgebraic

/-! ### 2. Truncation Error Bounds and Global Convergence ($\theta = 1$) -/

section EulerNIMError

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_add_smul_le (a : E) (c : ℝ) (b : E) : ‖a + c • b‖ ≤ ‖a‖ + |c| * ‖b‖ :=
  (norm_add_le a (c • b)).trans_eq (by rw [norm_smul, Real.norm_eq_abs])

/-- **Delay-coupled one-step error inequality for improved implicit Euler ($\theta = 1$)**:
comparing `delayThetaSeq f φ h m 1` against any reference delayed sequence $\nu_{\mathrm{ref}}$
(such as $k \mapsto y(t_k - \tau)$) yields
$$\|e_{n+1}\| \le (1 + h L_1 + h^2 L_1^2) \|e_n\| +
  h(1 + h L_1) L_2 \|\nu_{\mathrm{ref}}(n+1) - \nu_{n+1}\| +
  h \|T_n(\nu_{\mathrm{ref}})\|.$$ -/
theorem eulerNIM_one_step_error_delay_coupled_le {f : ℝ → E → E → E} (φ y : ℝ → E)
    (ν_ref : ℕ → E) {T L₁ L₂ h : ℝ} {m n : ℕ}
    (hm : 0 < m) (hh : 0 < h) (hf : IsDelayLipschitzOn f T L₁ L₂)
    (ht₁ : gridTime h (n + 1) ∈ Set.Icc 0 T) :
    let yn := delayThetaSeq f φ h m 1
    let ν := delayApprox φ h m yn
    ‖y (gridTime h (n + 1)) - yn (n + 1)‖ ≤
      (1 + h * L₁ + h ^ 2 * L₁ ^ 2) * ‖y (gridTime h n) - yn n‖ +
        h * (1 + h * L₁) * L₂ * ‖ν_ref (n + 1) - ν (n + 1)‖ +
        h * ‖eulerNIMTruncationError f y ν_ref h n‖ := by
  intro yn ν
  have hL₁ : 0 ≤ L₁ := hf.nonneg_left
  let t₁ := gridTime h (n + 1)
  let w_ex := y (gridTime h n) + h • f t₁ (y (gridTime h n)) (ν_ref (n + 1))
  let w_num := yn n + h • f t₁ (yn n) (ν (n + 1))
  have hT : h • eulerNIMTruncationError f y ν_ref h n =
      (y t₁ - y (gridTime h n)) - h • f t₁ w_ex (ν_ref (n + 1)) := by
    rw [eulerNIMTruncationError_of_pos f y ν_ref hh n, smul_sub, smul_smul,
      mul_inv_cancel₀ hh.ne', one_smul]
  have hnum : yn (n + 1) = yn n + h • f t₁ w_num (ν (n + 1)) := by
    dsimp only [yn, ν, t₁, w_num]; rw [delayThetaSeq_succ f φ h hm 1 n, delayThetaStep_one]
  have hsplit : y t₁ - yn (n + 1) =
      (y (gridTime h n) - yn n) + h • (f t₁ w_ex (ν_ref (n + 1)) - f t₁ w_num (ν (n + 1))) +
        h • eulerNIMTruncationError f y ν_ref h n := by rw [hnum, hT]; module
  have hw_diff : ‖w_ex - w_num‖ ≤
      (1 + h * L₁) * ‖y (gridTime h n) - yn n‖ + h * L₂ * ‖ν_ref (n + 1) - ν (n + 1)‖ := by
    have hw_eq : w_ex - w_num =
        (y (gridTime h n) - yn n) +
          h • (f t₁ (y (gridTime h n)) (ν_ref (n + 1)) - f t₁ (yn n) (ν (n + 1))) := by
      dsimp only [w_ex, w_num]; module
    rw [hw_eq]
    refine (norm_add_smul_le _ _ _).trans ?_
    rw [abs_of_pos hh]
    exact (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hf.norm_sub_le ht₁ _ _ _ _) hh.le)).trans_eq (by ring)
  rw [hsplit]
  refine (norm_add_smul_le _ _ _).trans ?_
  refine (add_le_add (norm_add_smul_le _ _ _) le_rfl).trans ?_
  rw [abs_of_pos hh]
  have hf_le := mul_le_mul_of_nonneg_left
    ((hf.norm_sub_le ht₁ w_ex w_num (ν_ref (n + 1)) (ν (n + 1))).trans
      (add_le_add (mul_le_mul_of_nonneg_left hw_diff hL₁) le_rfl)) hh.le
  linarith

/-- **Shared-delay one-step error inequality for improved implicit Euler ($\theta = 1$)**: when
$T_n$ is evaluated at $\nu = \mathrm{delayApprox}\,\varphi\,h\,m\,y_{\mathrm{num}}$,
$$\|e_{n+1}\| \le (1 + h L_1 + h^2 L_1^2) \|e_n\| + h \|T_n\|.$$ -/
theorem eulerNIM_one_step_error_le {f : ℝ → E → E → E} (φ y : ℝ → E)
    {T L₁ L₂ h : ℝ} {m n : ℕ}
    (hm : 0 < m) (hh : 0 < h) (hf : IsDelayLipschitzOn f T L₁ L₂)
    (ht₁ : gridTime h (n + 1) ∈ Set.Icc 0 T) :
    let yn := delayThetaSeq f φ h m 1
    let ν := delayApprox φ h m yn
    ‖y (gridTime h (n + 1)) - yn (n + 1)‖ ≤
      (1 + h * L₁ + h ^ 2 * L₁ ^ 2) * ‖y (gridTime h n) - yn n‖ +
        h * ‖eulerNIMTruncationError f y ν h n‖ := by
  intro yn ν
  have h := eulerNIM_one_step_error_delay_coupled_le φ y ν hm hh hf ht₁
  dsimp only at h
  simpa only [yn, ν, sub_self, norm_zero, mul_zero, add_zero] using h

/-- **Sharp $O(h)$ bound on the exact-delay truncation error of improved implicit Euler
($\theta = 1$)**: along a classical DDE solution $y$ on $[0, T]$ that is $C^2$ on
$[t_n, t_{n+1}] \subseteq [0, T]$ ($h > 0$) with $\|y'\| \le M_1$ and $\|y''\| \le M_2$,
$$\|T_n(y(\cdot - \tau))\| \le \frac{h M_2}{2} + h^2 L_1 \left(\frac{M_2}{2} + L_1 M_1\right).$$ -/
theorem eulerNIM_exactDelay_truncation_le {f : ℝ → E → E → E} {φ y : ℝ → E}
    {τ T L₁ L₂ h M₁ M₂ : ℝ} {n : ℕ} (hh : 0 < h)
    (hy : IsDelayODESolOn τ f φ T y) (hf : IsDelayLipschitzOn f T L₁ L₂)
    (ht : Set.Icc (gridTime h n) (gridTime h (n + 1)) ⊆ Set.Icc 0 T)
    (hy_cd : ContDiffOn ℝ 2 y (Set.Icc (gridTime h n) (gridTime h (n + 1))))
    (hM₁ : ∀ t ∈ Set.Icc (gridTime h n) (gridTime h (n + 1)),
      ‖iteratedDerivWithin 1 y (Set.Icc (gridTime h n) (gridTime h (n + 1))) t‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc (gridTime h n) (gridTime h (n + 1)),
      ‖iteratedDerivWithin 2 y (Set.Icc (gridTime h n) (gridTime h (n + 1))) t‖ ≤ M₂) :
    ‖eulerNIMTruncationError f y (fun k ↦ y (gridTime h k - τ)) h n‖ ≤
      h * M₂ / 2 + h ^ 2 * L₁ * (M₂ / 2 + L₁ * M₁) := by
  let t₀ := gridTime h n
  have ht₁_eq : gridTime h (n + 1) = t₀ + h := gridTime_succ h n
  have ht' : Set.Icc t₀ (t₀ + h) ⊆ Set.Icc 0 T := ht₁_eq ▸ ht
  have hy_cd' : ContDiffOn ℝ 2 y (Set.Icc t₀ (t₀ + h)) := ht₁_eq ▸ hy_cd
  have hM₁' : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₁ := ht₁_eq ▸ hM₁
  have hM₂' : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 2 y (Set.Icc t₀ (t₀ + h)) t‖ ≤ M₂ := ht₁_eq ▸ hM₂
  have ht₁_mem : t₀ + h ∈ Set.Icc t₀ (t₀ + h) := ⟨(lt_add_of_pos_right t₀ hh).le, le_rfl⟩
  have hy1_h : iteratedDerivWithin 1 y (Set.Icc t₀ (t₀ + h)) (t₀ + h) =
      f (t₀ + h) (y (t₀ + h)) (y (t₀ + h - τ)) :=
    iteratedDerivWithin_one_eq_delayRHS hh hy ht' ht₁_mem
  have hbwd : ‖y (t₀ + h) - (y t₀ + h • f (t₀ + h) (y (t₀ + h)) (y (t₀ + h - τ)))‖ ≤
      (1 / 2) * M₂ * h ^ 2 :=
    hy1_h ▸ norm_backwardEuler_quad_remainder_le hh hy_cd' hM₂'
  have hmvt : ‖y (t₀ + h) - y t₀‖ ≤ M₁ * h :=
    norm_sub_le_of_iteratedDerivWithin_one_le hh (by norm_num) hy_cd' hM₁'
  let u₁ := y (t₀ + h - τ)
  have hpred : ‖y (t₀ + h) - (y t₀ + h • f (t₀ + h) (y t₀) u₁)‖ ≤
      (1 / 2) * M₂ * h ^ 2 + h ^ 2 * L₁ * M₁ := by
    have hp_eq : y (t₀ + h) - (y t₀ + h • f (t₀ + h) (y t₀) u₁) =
        (y (t₀ + h) - (y t₀ + h • f (t₀ + h) (y (t₀ + h)) u₁)) +
          h • (f (t₀ + h) (y (t₀ + h)) u₁ - f (t₀ + h) (y t₀) u₁) := by module
    rw [hp_eq]
    refine (norm_add_smul_le _ _ _).trans ?_
    rw [abs_of_pos hh]
    exact (add_le_add hbwd
      (mul_le_mul_of_nonneg_left
        ((hf.norm_sub_left_le (ht' ht₁_mem) _ _ _).trans
          (mul_le_mul_of_nonneg_left hmvt hf.nonneg_left)) hh.le)).trans_eq (by ring)
  rw [eulerNIMTruncationError_of_pos f y _ hh n, ht₁_eq]
  have hT_split :
      h⁻¹ • (y (t₀ + h) - y t₀) - f (t₀ + h) (y t₀ + h • f (t₀ + h) (y t₀) u₁) u₁ =
        h⁻¹ • (y (t₀ + h) - (y t₀ + h • f (t₀ + h) (y (t₀ + h)) u₁)) +
          (f (t₀ + h) (y (t₀ + h)) u₁ - f (t₀ + h) (y t₀ + h • f (t₀ + h) (y t₀) u₁) u₁) := by
    have hsmul : h⁻¹ • (h • f (t₀ + h) (y (t₀ + h)) u₁) = f (t₀ + h) (y (t₀ + h)) u₁ := by
      rw [smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
    nth_rw 2 [← hsmul]; module
  rw [hT_split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hbwd (inv_nonneg.mpr hh.le))
    ((hf.norm_sub_left_le (ht' ht₁_mem) _ _ _).trans
      (mul_le_mul_of_nonneg_left hpred hf.nonneg_left))).trans_eq ?_
  have := hh.ne'; field_simp

/-- **Repaired exponential power and geometric-sum bounds for $1 + h L + h^2 L^2$**: for $h > 0$
and $L > 0$, $(1 + h L + h^2 L^2)^n \le \exp(t_n L (1 + h L))$ where $t_n = n h$, the finite
geometric series over $j < n$ has exact numerator $(1 + h L + h^2 L^2)^n - 1$, and multiplying by
$h$ is bounded by $(\exp(t_n L (1 + h L)) - 1) / (L (1 + h L)) \le
(\exp(t_n L (1 + h L)) - 1) / L$. -/
theorem eulerNIM_geom_sum_bound {h L : ℝ} (hh : 0 < h) (hL : 0 < L) (n : ℕ) :
    let q := 1 + h * L + h ^ 2 * L ^ 2
    q ^ n ≤ Real.exp (gridTime h n * L * (1 + h * L)) ∧
      ∑ j ∈ Finset.range n, q ^ j = (q ^ n - 1) / (q - 1) ∧
      h * ∑ j ∈ Finset.range n, q ^ j ≤
        (Real.exp (gridTime h n * L * (1 + h * L)) - 1) / (L * (1 + h * L)) ∧
      (Real.exp (gridTime h n * L * (1 + h * L)) - 1) / (L * (1 + h * L)) ≤
        (Real.exp (gridTime h n * L * (1 + h * L)) - 1) / L := by
  intro q
  have hr_pos : 0 < h * L + h ^ 2 * L ^ 2 := by positivity
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have hq_gt : 1 < q := by dsimp only [q]; linarith
  have hpow : q ^ n ≤ Real.exp (gridTime h n * L * (1 + h * L)) := calc
    q ^ n ≤ (Real.exp (h * L + h ^ 2 * L ^ 2)) ^ n :=
      pow_le_pow_left₀ hq_nn
        (by dsimp only [q]; linarith [Real.add_one_le_exp (h * L + h ^ 2 * L ^ 2)]) n
    _ = Real.exp (gridTime h n * L * (1 + h * L)) := by
      rw [← Real.exp_nat_mul, gridTime_def]; ring_nf
  have hgeom : ∑ j ∈ Finset.range n, q ^ j = (q ^ n - 1) / (q - 1) := geom_sum_eq hq_gt.ne' n
  have hL1_pos : 0 < L * (1 + h * L) := by positivity
  have hsum_le : h * ∑ j ∈ Finset.range n, q ^ j ≤
      (Real.exp (gridTime h n * L * (1 + h * L)) - 1) / (L * (1 + h * L)) := by
    rw [hgeom, show q - 1 = h * (L * (1 + h * L)) by dsimp only [q]; ring,
      show h * ((q ^ n - 1) / (h * (L * (1 + h * L)))) = (q ^ n - 1) / (L * (1 + h * L)) by
        have := hh.ne'; have := hL1_pos.ne'; field_simp]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hpow 1) hL1_pos.le
  have hdiv_le : (Real.exp (gridTime h n * L * (1 + h * L)) - 1) / (L * (1 + h * L)) ≤
      (Real.exp (gridTime h n * L * (1 + h * L)) - 1) / L := by
    have hexp_nn : 0 ≤ Real.exp (gridTime h n * L * (1 + h * L)) - 1 := by
      rw [sub_nonneg, Real.one_le_exp_iff, gridTime_def]; positivity
    exact div_le_div_of_nonneg_left hexp_nn hL (by nlinarith [mul_pos hh hL])
  exact ⟨hpow, hgeom, hsum_le, hdiv_le⟩

/-- **Repaired $O(h)$ global error bound for improved implicit Euler ($\theta = 1$)**: if $m > 0$,
$h > 0$, $m h = \tau$, $N h \le T$, $y$ solves the constant-delay IVP on $[0, T]$ with piecewise
$C^2$ regularity and derivative bounds $M_1, M_2$ on each grid subinterval $[t_k, t_{k+1}]$
($k < N$), and $f$ satisfies `IsDelayLipschitzOn f T L₁ L₂`, then for every $n \le N$,
$$\|y_n - y(t_n)\| \le \psi_{(L_1 + L_2)(1 + h L_1)}(t_n)
  \left(\frac{h M_2}{2} + h^2 L_1 \left(\frac{M_2}{2} + L_1 M_1\right)\right).$$ -/
theorem eulerNIM_global_error_le {f : ℝ → E → E → E} {φ y : ℝ → E}
    {τ T L₁ L₂ h M₁ M₂ : ℝ} {m N n : ℕ}
    (hm : 0 < m) (hh : 0 < h) (hτ : (m : ℝ) * h = τ) (hNT : (N : ℝ) * h ≤ T)
    (hy : IsDelayODESolOn τ f φ T y) (hf : IsDelayLipschitzOn f T L₁ L₂)
    (hy_cd : ∀ k < N, ContDiffOn ℝ 2 y (Set.Icc (gridTime h k) (gridTime h (k + 1))))
    (hM₁ : ∀ k < N, ∀ t ∈ Set.Icc (gridTime h k) (gridTime h (k + 1)),
      ‖iteratedDerivWithin 1 y (Set.Icc (gridTime h k) (gridTime h (k + 1))) t‖ ≤ M₁)
    (hM₂ : ∀ k < N, ∀ t ∈ Set.Icc (gridTime h k) (gridTime h (k + 1)),
      ‖iteratedDerivWithin 2 y (Set.Icc (gridTime h k) (gridTime h (k + 1))) t‖ ≤ M₂)
    (hn : n ≤ N) :
    ‖delayThetaSeq f φ h m 1 n - y (gridTime h n)‖ ≤
      gronwallEnvelope ((L₁ + L₂) * (1 + h * L₁)) (gridTime h n) *
        (h * M₂ / 2 + h ^ 2 * L₁ * (M₂ / 2 + L₁ * M₁)) := by
  have hτ_nn : 0 ≤ τ := by rw [← hτ]; positivity
  rcases n.eq_zero_or_pos with rfl | hn_pos
  · rw [delayThetaSeq_zero, gridTime_zero, hy.apply_zero hτ_nn, sub_self, norm_zero,
      gronwallEnvelope_zero_right, zero_mul]
  have hN_pos : 0 < N := hn_pos.trans_le hn
  have ht0_mem : gridTime h 0 ∈ Set.Icc (gridTime h 0) (gridTime h 1) := by
    rw [gridTime_succ]; exact ⟨le_rfl, (lt_add_of_pos_right _ hh).le⟩
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 hN_pos _ ht0_mem)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 hN_pos _ ht0_mem)
  have hL₁ : 0 ≤ L₁ := hf.nonneg_left; have hL₂ : 0 ≤ L₂ := hf.nonneg_right
  let T_max := h * M₂ / 2 + h ^ 2 * L₁ * (M₂ / 2 + L₁ * M₁)
  have hT_max_nn : 0 ≤ T_max := by dsimp only [T_max]; positivity
  let Λ := (L₁ + L₂) * (1 + h * L₁); have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  let yn := delayThetaSeq f φ h m 1; let ν_ex : ℕ → E := fun k ↦ y (gridTime h k - τ)
  have hBn := delay_geom_sum_induction (e := fun j ↦ ‖yn j - y (gridTime h j)‖)
    (mul_nonneg hh.le hT_max_nn) (by positivity : 0 ≤ 1 + h * Λ)
    (by dsimp only [yn]; rw [delayThetaSeq_zero, gridTime_zero, hy.apply_zero hτ_nn, sub_self,
      norm_zero])
    (fun k hk B hB hprev ↦ by
      have hsub_k := gridTime_Icc_subset hh.le hNT hk
      have htk1 : gridTime h (k + 1) ∈ Set.Icc 0 T :=
        hsub_k ⟨(by rw [gridTime_succ]; linarith), le_rfl⟩
      have honstep := eulerNIM_one_step_error_delay_coupled_le φ y ν_ex hm hh hf htk1
      have htrunc := eulerNIM_exactDelay_truncation_le hh hy hf hsub_k
        (hy_cd k hk) (hM₁ k hk) (hM₂ k hk)
      have hcur : ‖y (gridTime h k) - yn k‖ ≤ B := by rw [norm_sub_rev]; exact hprev k le_rfl
      have hdel : ‖ν_ex (k + 1) - delayApprox φ h m yn (k + 1)‖ ≤ B := by
        dsimp only [ν_ex]; rw [norm_sub_rev]
        exact norm_delayApprox_sub_exact_le_of_bound hh.le hB hτ hy yn fun _ ↦
          hprev (k + 1 - m) (Nat.sub_le_of_le_add (by omega))
      rw [norm_sub_rev]
      exact (honstep.trans (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hcur (by positivity))
          (mul_le_mul_of_nonneg_left hdel (by positivity)))
        (mul_le_mul_of_nonneg_left htrunc hh.le))).trans_eq (by dsimp only [Λ]; ring)) hn
  nth_rw 2 [gridTime_def]
  exact (hBn.trans_eq (show h * T_max * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j =
      (h * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) * T_max by ring)).trans
    (mul_le_mul_of_nonneg_right (mul_geom_sum_le_gronwallEnvelope hh.le hΛ n) hT_max_nn)

/-- **Mesh-refinement convergence of improved implicit Euler ($\theta = 1$) as $h \to 0$**: along
any family of grids with $m_i > 0$, $h_i > 0$, $m_i h_i = \tau$, $N_i h_i \le T$, $n_i \le N_i$,
uniform piecewise $C^2$ derivative bounds $M_1, M_2$, and $h_i \to 0$, the nodal error
$y_{n_i} - y(t_{n_i})$ converges to $0$. -/
theorem eulerNIM_tendsto_zero {ι : Type*} {l : Filter ι} {f : ℝ → E → E → E} {φ y : ℝ → E}
    {τ T L₁ L₂ M₁ M₂ : ℝ} {h : ι → ℝ} {m N n : ι → ℕ}
    (hy : IsDelayODESolOn τ f φ T y) (hf : IsDelayLipschitzOn f T L₁ L₂)
    (hgrid : ∀ᶠ i in l,
      0 < m i ∧ 0 < h i ∧ (m i : ℝ) * h i = τ ∧ (N i : ℝ) * h i ≤ T ∧ n i ≤ N i)
    (hreg : ∀ᶠ i in l, ∀ k < N i,
      ContDiffOn ℝ 2 y (Set.Icc (gridTime (h i) k) (gridTime (h i) (k + 1))) ∧
        (∀ t ∈ Set.Icc (gridTime (h i) k) (gridTime (h i) (k + 1)),
          ‖iteratedDerivWithin 1 y (Set.Icc (gridTime (h i) k) (gridTime (h i) (k + 1))) t‖ ≤ M₁) ∧
        (∀ t ∈ Set.Icc (gridTime (h i) k) (gridTime (h i) (k + 1)),
          ‖iteratedDerivWithin 2 y (Set.Icc (gridTime (h i) k) (gridTime (h i) (k + 1))) t‖ ≤ M₂))
    (hh_lim : Filter.Tendsto h l (𝓝 0)) :
    Filter.Tendsto (fun i ↦ delayThetaSeq f φ (h i) (m i) 1 (n i) - y (gridTime (h i) (n i)))
      l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let M₁' := max M₁ 0; let M₂' := max M₂ 0; let T' := max T 0
  have hL₁ : 0 ≤ L₁ := hf.nonneg_left; have hL₂ : 0 ≤ L₂ := hf.nonneg_right
  have hM₁' : 0 ≤ M₁' := le_max_right _ _; have hM₂' : 0 ≤ M₂' := le_max_right _ _
  let Λ_max := (L₁ + L₂) * (1 + L₁)
  have hΛ_max : 0 ≤ Λ_max := by dsimp only [Λ_max]; positivity
  let G_max := gronwallEnvelope Λ_max T'
  have hh_lt1 : ∀ᶠ i in l, h i < 1 := hh_lim.eventually (Iio_mem_nhds zero_lt_one)
  have hbound : ∀ᶠ i in l,
      ‖delayThetaSeq f φ (h i) (m i) 1 (n i) - y (gridTime (h i) (n i))‖ ≤
        G_max * (|h i| * M₂' / 2 + |h i| ^ 2 * L₁ * (M₂' / 2 + L₁ * M₁')) := by
    filter_upwards [hgrid, hreg, hh_lt1] with i ⟨hm, hh, hτ, hNT, hn⟩ hreg_i hh1
    have herr := eulerNIM_global_error_le (M₁ := M₁') (M₂ := M₂') hm hh hτ hNT hy hf
      (fun k hk ↦ (hreg_i k hk).1)
      (fun k hk t ht ↦ ((hreg_i k hk).2.1 t ht).trans (le_max_left _ _))
      (fun k hk t ht ↦ ((hreg_i k hk).2.2 t ht).trans (le_max_left _ _)) hn
    have hΛ_i : (L₁ + L₂) * (1 + h i * L₁) ≤ Λ_max :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_of_le_one_left hL₁ hh1.le])
        (add_nonneg hL₁ hL₂)
    have hti_le : gridTime (h i) (n i) ≤ T' := by
      rw [gridTime_def]
      exact ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.le).trans hNT).trans
        (le_max_left _ _)
    have henv : gronwallEnvelope ((L₁ + L₂) * (1 + h i * L₁)) (gridTime (h i) (n i)) ≤ G_max :=
      gronwallEnvelope_mono hΛ_i hΛ_max (by rw [gridTime_def]; positivity) hti_le
    rw [abs_of_pos hh]
    exact herr.trans (mul_le_mul_of_nonneg_right henv (by positivity))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
  have habs_lim : Filter.Tendsto (fun i ↦ |h i|) l (𝓝 0) := by simpa using hh_lim.abs
  have hrhs_lim : Filter.Tendsto
      (fun i ↦ G_max * (|h i| * M₂' / 2 + |h i| ^ 2 * L₁ * (M₂' / 2 + L₁ * M₁')))
      l (𝓝 (G_max * (0 * M₂' / 2 + 0 ^ 2 * L₁ * (M₂' / 2 + L₁ * M₁')))) :=
    (((habs_lim.mul_const M₂').div_const 2).add
      (((habs_lim.pow 2).mul_const L₁).mul_const (M₂' / 2 + L₁ * M₁'))).const_mul G_max
  simpa using hrhs_lim

/-- **Mesh-refinement convergence of improved implicit Euler ($\theta = 1$) for globally $C^2$ DDE
solutions**: if $y$ is $C^2$ across $[0, T]$, then along any admissible grid refinement with
$h_i \to 0$, $y_{n_i} - y(t_{n_i}) \to 0$ without requiring explicit derivative bounds. -/
theorem eulerNIM_tendsto_zero_of_contDiffOn {ι : Type*} {l : Filter ι}
    {f : ℝ → E → E → E} {φ y : ℝ → E} {τ T L₁ L₂ : ℝ} {h : ι → ℝ} {m N n : ι → ℕ}
    (hy : IsDelayODESolOn τ f φ T y) (hf : IsDelayLipschitzOn f T L₁ L₂)
    (hy_cd : ContDiffOn ℝ 2 y (Set.Icc 0 T))
    (hgrid : ∀ᶠ i in l,
      0 < m i ∧ 0 < h i ∧ (m i : ℝ) * h i = τ ∧ (N i : ℝ) * h i ≤ T ∧ n i ≤ N i)
    (hh_lim : Filter.Tendsto h l (𝓝 0)) :
    Filter.Tendsto (fun i ↦ delayThetaSeq f φ (h i) (m i) 1 (n i) - y (gridTime (h i) (n i)))
      l (𝓝 0) := by
  by_cases hT : 0 < T
  · obtain ⟨M₁, _, hM₁⟩ := exists_grid_deriv_bound hT hy_cd 1 (by norm_num)
    obtain ⟨M₂, _, hM₂⟩ := exists_grid_deriv_bound hT hy_cd 2 (by norm_num)
    refine eulerNIM_tendsto_zero (M₁ := M₁) (M₂ := M₂) hy hf hgrid ?_ hh_lim
    filter_upwards [hgrid] with i ⟨_, hh, _, hNT, _⟩ k hk
    exact ⟨hy_cd.mono (gridTime_Icc_subset hh.le hNT hk), hM₁ hh hNT hk, hM₂ hh hNT hk⟩
  · refine eulerNIM_tendsto_zero (M₁ := 0) (M₂ := 0) hy hf hgrid ?_ hh_lim
    filter_upwards [hgrid] with i ⟨_, hh, _, hNT, _⟩ k hk
    exact False.elim (Nat.ne_of_gt (Nat.zero_lt_of_lt hk)
      (eq_zero_of_mul_le_nonpos hh hNT (not_lt.mp hT)))

end EulerNIMError

end Papers.arxiv_2102_06925

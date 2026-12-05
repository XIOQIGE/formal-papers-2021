module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yogita Mahatekar, Pallavi S. Scindia, "A New family of methods for solving delay differential
equations", arXiv:2102.06925 (2021-02-13), https://arxiv.org/abs/2102.06925. Original paper
copyright (c) 2021 Yogita Mahatekar, Pallavi S. Scindia, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2102_06925.ErrorAnalysis
public import Papers.arxiv_2102_06925.EulerConvergence
public import Papers.arxiv_2102_06925.Stability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Source Discrepancy Counterexamples and Simultaneous Non-Vacuity Witness

This module formalizes (under standard Lean axioms) exact counterexamples to three analytical
and algebraic discrepancies in the proofs of Sections 4, 4.1, and 5 of Yogita Mahatekar and
Pallavi S. Scindia, *A New family of methods for solving delay differential equations*
(`arXiv:2102.06925v1`), together with a single real-analytic bounded nonlinear delay differential
equation witnessing the simultaneous non-vacuity of the main well-posedness, $O(h^2)$ and $O(h)$
global convergence, mesh-refinement convergence, and zero-stability theorems across Sections 2–5.

## Main declarations

- **Source-discrepancy counterexamples (`README.md#formalization-notes` §§1–3)**:
  `Papers.arxiv_2102_06925.errata_section4_chain_rule_counterexample`,
  `Papers.arxiv_2102_06925.errata_exp_and_geom_index_counterexample`,
  `Papers.arxiv_2102_06925.errata_section4_1_truncation_bound_counterexample`.
- **Simultaneous intended-domain non-vacuity witness (Sections 2–5)**:
  `Papers.arxiv_2102_06925.jointWitnessRHS` (`_def`, `_apply`),
  `Papers.arxiv_2102_06925.joint_main_theorems_nonvacuity_witness`.

## Source correspondence

- `README.md#formalization-notes` and
  `p5familyddewithjpg.tex` (`arXiv:2102.06925v1`), Sections 2–5
  (``–``, lines 233–316):
  - Section 4 chain-rule delayed-derivative factor (lines 233, 240, 246, 255–256;
    `README.md#formalization-notes` §1):
    `Papers.arxiv_2102_06925.errata_section4_chain_rule_counterexample`.
  - Sections 4.1 and 5 geometric-sum exponent, quadratic-to-exponential inequality, and delay
    coupling (lines 286–289, 307–316; `README.md#formalization-notes` §2):
    `Papers.arxiv_2102_06925.errata_exp_and_geom_index_counterexample`.
  - Section 4.1 $\theta = 1$ truncation and global error bound constants (lines 291–293;
    `README.md#formalization-notes` §3):
    `Papers.arxiv_2102_06925.errata_section4_1_truncation_bound_counterexample`.
  - Sections 2–5 simultaneous intended-domain witness:
    `Papers.arxiv_2102_06925.jointWitnessRHS` (`_def`, `_apply`),
    `Papers.arxiv_2102_06925.joint_main_theorems_nonvacuity_witness`.

## Formalization Notes

- **Chain-rule delayed-derivative factor (Section 4, lines 233–256)**: Differentiating
  $y'(t) = f(t, y(t), y(t - \tau))$ yields $y''(t_n) = f_t + f_n f_y + y'(t_n - \tau)\, f_\nu$,
  whereas line 233 omits the delayed-derivative factor $y'(t_n - \tau)$.
  `Papers.arxiv_2102_06925.errata_section4_chain_rule_counterexample` refutes the unscaled
  formula on $f(t, x, u) = \sin x + \sin u$; the repaired proof of Theorem 4.1 holds unconditionally
  in `Papers.arxiv_2102_06925.ErrorAnalysis`.
- **Geometric-sum exponent, quadratic-to-exponential bound, and delay coupling (Sections 4.1 and 5,
  lines 286–289, 307–316)**: Line 286 writes numerator exponent $n - 1$ instead of $n$, lines 286
  and 314 assert $(1 + r + r^2)^n \le e^{n r}$ for $r = h L_1 > 0$, and Section 5 omits the
  $L_2$-coupled delayed-state perturbation when $n \ge m$.
  `Papers.arxiv_2102_06925.errata_exp_and_geom_index_counterexample` refutes all three on
  $f(t, x, u) = \frac{1}{10} \sin x + 10 \sin u$; the repaired bounds hold in
  `Papers.arxiv_2102_06925.EulerConvergence` and `Papers.arxiv_2102_06925.Stability`.
- **$\theta = 1$ truncation and global error bound constants (Section 4.1, lines 291–293)**:
  Line 291 bounds $|T_n| \le \frac{1}{2} h M_2$ where $|y''| \le M_2$, omitting the predictor
  offset term $h^2 L_1 (\frac{1}{2} M_2 + L_1 M_1)$.
  `Papers.arxiv_2102_06925.errata_section4_1_truncation_bound_counterexample` constructs a
  solution with $y'' \equiv 0$ ($M_2 = 0$) yet $|T_0| = 4 > 0$ and $|y(t_1) - y_1| = 2 > 0$; the
  repaired $O(h)$ bounds hold in `Papers.arxiv_2102_06925.EulerConvergence`.
-/

public section

namespace Papers.arxiv_2102_06925

open scoped Topology

private lemma abs_div_one_add_sq_le_half (z : ℝ) : |z / (1 + z ^ 2)| ≤ 1 / 2 := by
  have hden : 0 < 1 + z ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
  nlinarith [sq_nonneg (|z| - 1), sq_abs z]

private lemma abs_div_one_add_sq_sub_le (z₁ z₂ : ℝ) :
    |z₁ / (1 + z₁ ^ 2) - z₂ / (1 + z₂ ^ 2)| ≤ |z₁ - z₂| := by
  have hprod : 0 < (1 + z₁ ^ 2) * (1 + z₂ ^ 2) := mul_pos (by positivity) (by positivity)
  have hident : z₁ / (1 + z₁ ^ 2) - z₂ / (1 + z₂ ^ 2) =
      (z₁ - z₂) * (1 - z₁ * z₂) / ((1 + z₁ ^ 2) * (1 + z₂ ^ 2)) := by field_simp; ring
  have hnum : |1 - z₁ * z₂| ≤ (1 + z₁ ^ 2) * (1 + z₂ ^ 2) :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (z₁ - z₂), sq_nonneg (z₁ * z₂)],
      by nlinarith [sq_nonneg (z₁ + z₂), sq_nonneg (z₁ * z₂)]⟩
  rw [hident, abs_div, abs_mul, abs_of_pos hprod, div_le_iff₀ hprod]
  exact mul_le_mul_of_nonneg_left hnum (abs_nonneg _)

private lemma contDiff_div_one_add_sq {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : ℝ ↦ z / (1 + z ^ 2)) :=
  contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun z ↦ by positivity

/-- **Delayed-derivative chain-rule coefficient counterexample**: for the real-analytic bounded
nonlinear DDE field $f(t, x, u) = \sin x + \sin u$ (`IsDelayLipschitzOn f 1 1 1` with $L_1 = 1 > 0$,
$L_2 = 1 > 0$), zero history $\varphi = 0$, and exact solution $y = 0$ on $[-1, 1]$,
$y''(0) = 0$ and $y'(-1) = 0$, whereas the unscaled second-order Taylor expression
$f_t(0, 0, 0) + f(0, 0, 0) f_y(0, 0, 0) + f_\nu(0, 0, 0)$ evaluates to $1 \ne y''(0)$. -/
theorem errata_section4_chain_rule_counterexample :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ x u ↦ Real.sin x + Real.sin u
    let φ : ℝ → ℝ := 0; let y : ℝ → ℝ := 0
    (¬ ∃ a b c d : ℝ, ∀ t x u : ℝ, f t x u = a * t + b * x + c * u + d) ∧
      (∀ t x u : ℝ, |f t x u| ≤ 2) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∧
      ((0 : ℝ) < 1 ∧ IsDelayLipschitzOn f 1 1 1) ∧
      IsDelayODESolOn 1 f φ 1 y ∧ iteratedDeriv 2 y 0 = 0 ∧ deriv y (-1) = 0 ∧
      deriv (fun t ↦ f t 0 0) 0 + f 0 0 0 * deriv (fun x ↦ f 0 x 0) 0 +
          deriv (fun u ↦ f 0 0 u) 0 = 1 ∧
      deriv (fun t ↦ f t 0 0) 0 + f 0 0 0 * deriv (fun x ↦ f 0 x 0) 0 +
          deriv (fun u ↦ f 0 0 u) 0 ≠ iteratedDeriv 2 y 0 := by
  intro f φ y
  have hf_nonlin : ¬ ∃ a b c d : ℝ, ∀ t x u : ℝ, f t x u = a * t + b * x + c * u + d := by
    rintro ⟨a, b, c, d, hlin⟩
    have h0 := hlin 0 0 0; have h1 := hlin 0 (Real.pi / 2) 0; have h2 := hlin 0 Real.pi 0
    simp only [f, Real.sin_zero, Real.sin_pi_div_two, Real.sin_pi] at h0 h1 h2; linarith
  have hf_bdd : ∀ t x u : ℝ, |f t x u| ≤ 2 := fun _ x u ↦
    (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one x, Real.abs_sin_le_one u])
  have hf_cd : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) :=
    (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd)).add
      (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd))
  have hf_lip : IsDelayLipschitzOn f 1 1 1 := by
    rw [isDelayLipschitzOn_iff]
    refine ⟨zero_le_one, zero_le_one, fun _ _ x₁ x₂ u ↦ ?_, fun _ _ x u₁ u₂ ↦ ?_⟩
    · dsimp only [f]; rw [add_sub_add_right_eq_sub, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact Real.abs_sin_sub_sin_le x₁ x₂
    · dsimp only [f]; rw [add_sub_add_left_eq_sub, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact Real.abs_sin_sub_sin_le u₁ u₂
  have hy_sol : IsDelayODESolOn 1 f φ 1 y := by
    rw [isDelayODESolOn_iff]; refine ⟨fun _ _ ↦ rfl, continuousOn_const, fun t _ ↦ ?_⟩
    have hf0 : f t (y t) (y (t - 1)) = 0 := by simp [f, y]
    rw [hf0]; exact ((hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt).congr (fun _ _ ↦ rfl) rfl
  have hy2 : iteratedDeriv 2 y 0 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv y = 0 := funext fun s ↦ (hasDerivAt_const s (0 : ℝ)).deriv
    rw [hd1]; exact (hasDerivAt_const 0 (0 : ℝ)).deriv
  have hy_neg1 : deriv y (-1) = 0 := (hasDerivAt_const (-1 : ℝ) (0 : ℝ)).deriv
  have hunscaled :
      deriv (fun t ↦ f t 0 0) 0 + f 0 0 0 * deriv (fun x ↦ f 0 x 0) 0 +
        deriv (fun u ↦ f 0 0 u) 0 = 1 := by
    have hft : deriv (fun t ↦ f t 0 0) 0 = 0 := by simp [f]
    have hfy : deriv (fun x ↦ f 0 x 0) 0 = 1 := by simp [f]
    have hfu : deriv (fun u ↦ f 0 0 u) 0 = 1 := by simp [f]
    rw [hft, hfy, hfu]; simp [f]
  exact ⟨hf_nonlin, hf_bdd, hf_cd, ⟨zero_lt_one, hf_lip⟩, hy_sol, hy2, hy_neg1, hunscaled,
    by rw [hunscaled, hy2]; norm_num⟩

/-- **Exponential growth factor, geometric-sum exponent, and delay-coupling counterexample**:
1. At $h = 1/2 > 0$, $L_1 = 1 > 0$, $n = 1$, $(1 + h L_1 + h^2 L_1^2)^n > e^{n h L_1}$;
2. At $n = 1$, $T_{\max} = 1 > 0$, $h = 1/2 > 0$, $L_1 = 1 > 0$, the index-$(n - 1)$ geometric
   numerator vanishes ($0 < T_{\max} h$);
3. For the real-analytic bounded nonlinear DDE $f(t, x, u) = \frac{1}{10}\sin x + 10 \sin u$
   ($L_1 = 1/10 > 0$, $L_2 = 10 > 0$, $T = 1$), at $m = 1, n = 1, h = 1/2$, perturbing
   $\varphi(0) = 0$ by $\varepsilon_0 = 1/10$ ($\varepsilon = 1/10$) yields
   $|y_1 - \tilde y_1| > e^{1 \cdot (1/10)} \cdot (1/10)$. -/
theorem errata_exp_and_geom_index_counterexample :
    let h : ℝ := 1 / 2; let L₁ : ℝ := 1
    let f : ℝ → ℝ → ℝ → ℝ := fun _ x u ↦ (1 / 10 : ℝ) * Real.sin x + 10 * Real.sin u
    let φ_pert : ℝ → ℝ := fun t ↦ if t = 0 then 1 / 10 else 0
    (Real.exp ((1 : ℝ) * h * L₁) < (1 + h * L₁ + h ^ 2 * L₁ ^ 2) ^ (1 : ℕ)) ∧
      (0 < (1 + h * L₁ + h ^ 2 * L₁ ^ 2) - 1 ∧
        ((1 + h * L₁ + h ^ 2 * L₁ ^ 2) ^ (1 - 1 : ℕ) - 1) /
            ((1 + h * L₁ + h ^ 2 * L₁ ^ 2) - 1) * 1 * h = 0 ∧
        0 < (1 : ℝ) * h) ∧
      ((¬ ∃ a b c d : ℝ, ∀ t x u : ℝ, f t x u = a * t + b * x + c * u + d) ∧
        (∀ t x u : ℝ, |f t x u| ≤ 101 / 10) ∧
        ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∧
        (0 < (1 / 10 : ℝ) ∧ 0 < (10 : ℝ) ∧ IsDelayLipschitzOn f 1 (1 / 10) 10) ∧
        (∀ t < 0, φ_pert t = 0) ∧ φ_pert 0 = 0 + 1 / 10 ∧
        Real.exp (1 * (1 / 10 : ℝ)) * (1 / 10) <
          |delayThetaSeq f 0 (1 / 2) 1 1 1 - delayThetaSeq f φ_pert (1 / 2) 1 1 1|) := by
  intro h L₁ f φ_pert
  refine ⟨?_, ⟨by dsimp only [h, L₁]; norm_num, by dsimp only [h, L₁]; norm_num,
    by dsimp only [h, L₁]; norm_num⟩, ?_⟩
  · dsimp only [h, L₁]
    have hexp_sq : (Real.exp ((1 : ℝ) * (1 / 2) * 1)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos ((1 : ℝ) * (1 / 2) * 1), Real.exp_one_lt_d9]
  · have hf_nonlin : ¬ ∃ a b c d : ℝ, ∀ t x u : ℝ, f t x u = a * t + b * x + c * u + d := by
      rintro ⟨a, b, c, d, hlin⟩
      have h0 := hlin 0 0 0; have h1 := hlin 0 0 (Real.pi / 2); have h2 := hlin 0 0 Real.pi
      simp only [f, Real.sin_zero, Real.sin_pi_div_two, Real.sin_pi] at h0 h1 h2; linarith
    have hf_bdd : ∀ t x u : ℝ, |f t x u| ≤ 101 / 10 := fun _ x u ↦ by
      dsimp only [f]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; norm_num
      linarith [Real.abs_sin_le_one x, Real.abs_sin_le_one u]
    have hf_cd : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) :=
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd))).add
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)))
    have hf_lip : IsDelayLipschitzOn f 1 (1 / 10) 10 := by
      rw [isDelayLipschitzOn_iff]
      refine ⟨by norm_num, by norm_num, fun _ _ x₁ x₂ u ↦ ?_, fun _ _ x u₁ u₂ ↦ ?_⟩
      · dsimp only [f]
        rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
        exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le x₁ x₂) (by norm_num)
      · dsimp only [f]
        rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le u₁ u₂) (by norm_num)
    have hy0 : delayThetaSeq f 0 (1 / 2) 1 1 1 = 0 := by
      rw [delayThetaSeq_succ f 0 (1 / 2) zero_lt_one 1 0, delayThetaStep_one, delayThetaSeq_zero,
        delayApprox_of_ge _ _ _ (by decide : 1 ≤ 0 + 1), Nat.sub_self, delayThetaSeq_zero]
      simp [f]
    have hy_pert : delayThetaSeq f φ_pert (1 / 2) 1 1 1 > 1 / 2 := by
      rw [delayThetaSeq_succ f φ_pert (1 / 2) zero_lt_one 1 0, delayThetaStep_one,
        delayThetaSeq_zero, delayApprox_of_ge _ _ _ (by decide : 1 ≤ 0 + 1), Nat.sub_self,
        delayThetaSeq_zero]
      have hφ0 : φ_pert 0 = 1 / 10 := by simp [φ_pert]
      rw [hφ0]; simp only [smul_eq_mul, f]
      have hsin10 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 10)
      have hsin_w := Real.neg_one_le_sin
        ((1 / 10 : ℝ) + (1 / 2) * ((1 / 10 : ℝ) * Real.sin (1 / 10) + 10 * Real.sin (1 / 10)))
      linarith
    have hexp_ub : Real.exp (1 * (1 / 10 : ℝ)) * (1 / 10) < 1 / 2 := by
      linarith [Real.exp_le_exp.mpr (by norm_num : 1 * (1 / 10 : ℝ) ≤ 1), Real.exp_one_lt_d9]
    refine ⟨hf_nonlin, hf_bdd, hf_cd, ⟨by norm_num, by norm_num, hf_lip⟩,
      fun t ht ↦ ite_eq_right ht.ne, by simp [φ_pert], ?_⟩
    rw [hy0, zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith

/-- **Truncation-bound and global-bound counterexample for vanishing second derivative
($M_2 = 0$)**: for the real-analytic bounded nonlinear DDE
$f(t, x, u) = 1 - 10 \frac{x - u - 1}{1 + (x - u - 1)^2}$ (`IsDelayLipschitzOn f 1 10 10` with
$L_1 = L_2 = 10 > 0$), $\varphi(t) = t$, and exact classical solution $y(t) = t$ on $[-1, 1]$,
$y'' \equiv 0$ ($M_2 = 0$), yet at $h = 1/2, m = 2, n = 0$ the truncation error satisfies
$|T_0| = 4 > \frac{1}{2} h M_2 = 0$ and the nodal error satisfies $|y(t_1) - y_1| = 2 > 0$. -/
theorem errata_section4_1_truncation_bound_counterexample :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ x u ↦ 1 - 10 * ((x - u - 1) / (1 + (x - u - 1) ^ 2))
    let φ : ℝ → ℝ := fun t ↦ t; let y : ℝ → ℝ := fun t ↦ t
    (¬ ∃ a b c d : ℝ, ∀ t x u : ℝ, f t x u = a * t + b * x + c * u + d) ∧
      (∀ t x u : ℝ, |f t x u| ≤ 6) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∧
      (0 < (10 : ℝ) ∧ IsDelayLipschitzOn f 1 10 10) ∧
      IsDelayODESolOn 1 f φ 1 y ∧ (∀ t : ℝ, iteratedDeriv 2 y t = 0) ∧
      |eulerNIMTruncationError f y
          (delayApprox φ (1 / 2) 2 (delayThetaSeq f φ (1 / 2) 2 1)) (1 / 2) 0| = 4 ∧
      (1 / 2 : ℝ) * 0 / 2 <
        |eulerNIMTruncationError f y
          (delayApprox φ (1 / 2) 2 (delayThetaSeq f φ (1 / 2) 2 1)) (1 / 2) 0| ∧
      |y (gridTime (1 / 2) 1) - delayThetaSeq f φ (1 / 2) 2 1 1| = 2 := by
  intro f φ y
  have hf_nonlin : ¬ ∃ a b c d : ℝ, ∀ t x u : ℝ, f t x u = a * t + b * x + c * u + d := by
    rintro ⟨a, b, c, d, hlin⟩
    have h1 := hlin 0 1 0; have h2 := hlin 0 2 0; have h3 := hlin 0 3 0
    norm_num [f] at h1 h2 h3; linarith
  have hf_bdd : ∀ t x u : ℝ, |f t x u| ≤ 6 := fun _ x u ↦ by
    dsimp only [f]; refine (abs_sub _ _).trans ?_; rw [abs_mul]; norm_num
    linarith [abs_div_one_add_sq_le_half (x - u - 1)]
  have hf_cd : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_div_one_add_sq.comp
      (((contDiff_fst.comp contDiff_snd).sub (contDiff_snd.comp contDiff_snd)).sub contDiff_const)))
  have hf_lip : IsDelayLipschitzOn f 1 10 10 := by
    rw [isDelayLipschitzOn_iff]
    refine ⟨by norm_num, by norm_num, fun _ _ x₁ x₂ u ↦ ?_, fun _ _ x u₁ u₂ ↦ ?_⟩
    · dsimp only [f]
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show (1 - 10 * ((x₁ - u - 1) / (1 + (x₁ - u - 1) ^ 2))) -
            (1 - 10 * ((x₂ - u - 1) / (1 + (x₂ - u - 1) ^ 2))) =
          -(10 * ((x₁ - u - 1) / (1 + (x₁ - u - 1) ^ 2) -
            (x₂ - u - 1) / (1 + (x₂ - u - 1) ^ 2))) by ring,
        abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      exact mul_le_mul_of_nonneg_left
        ((abs_div_one_add_sq_sub_le _ _).trans_eq (by ring_nf)) (by norm_num)
    · dsimp only [f]
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show (1 - 10 * ((x - u₁ - 1) / (1 + (x - u₁ - 1) ^ 2))) -
            (1 - 10 * ((x - u₂ - 1) / (1 + (x - u₂ - 1) ^ 2))) =
          -(10 * ((x - u₁ - 1) / (1 + (x - u₁ - 1) ^ 2) -
            (x - u₂ - 1) / (1 + (x - u₂ - 1) ^ 2))) by ring,
        abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      refine mul_le_mul_of_nonneg_left ((abs_div_one_add_sq_sub_le _ _).trans_eq ?_) (by norm_num)
      rw [show (x - u₁ - 1) - (x - u₂ - 1) = -(u₁ - u₂) by ring, abs_neg]
  have hy_sol : IsDelayODESolOn 1 f φ 1 y := by
    rw [isDelayODESolOn_iff]; refine ⟨fun _ _ ↦ rfl, continuousOn_id, fun t _ ↦ ?_⟩
    have hf1 : f t (y t) (y (t - 1)) = 1 := by
      dsimp only [f, y]; rw [show t - (t - 1) - 1 = (0 : ℝ) by ring]; norm_num
    rw [hf1]; exact (hasDerivAt_id t).hasDerivWithinAt
  have hy2 : ∀ t : ℝ, iteratedDeriv 2 y t = 0 := fun t ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv y = fun _ : ℝ ↦ (1 : ℝ) := funext fun s ↦ (hasDerivAt_id s).deriv
    rw [hd1]; exact (hasDerivAt_const t (1 : ℝ)).deriv
  have htrunc : |eulerNIMTruncationError f y
      (delayApprox φ (1 / 2) 2 (delayThetaSeq f φ (1 / 2) 2 1)) (1 / 2) 0| = 4 := by
    rw [eulerNIMTruncationError_of_pos f y _ (by norm_num : (0 : ℝ) < 1 / 2) 0,
      delayApprox_of_lt _ _ _ (by decide : 1 < 2), gridTime_succ, gridTime_zero]
    dsimp only [f, y, φ]; norm_num
  have herr : |y (gridTime (1 / 2) 1) - delayThetaSeq f φ (1 / 2) 2 1 1| = 2 := by
    rw [delayThetaSeq_succ f φ (1 / 2) (by decide : 0 < 2) 1 0, delayThetaStep_one,
      delayThetaSeq_zero, delayApprox_of_lt _ _ _ (by decide : 1 < 2), gridTime_succ, gridTime_zero]
    dsimp only [f, y, φ]; norm_num
  exact ⟨hf_nonlin, hf_bdd, hf_cd, ⟨by norm_num, hf_lip⟩, hy_sol, hy2, htrunc,
    by rw [htrunc]; norm_num, herr⟩

/-- Nonautonomous bounded nonlinear real-analytic delay vector field
$$f(t, x, u) = \cos t + \frac{x - \sin t}{1 + (x - \sin t)^2} +
  \frac{u - \sin(t - 1)}{1 + (u - \sin(t - 1))^2}$$
admitting the exact classical solution $y(t) = \sin t$ for every delay $\tau = 1$ and horizon
$T \ge 0$. -/
noncomputable def jointWitnessRHS (t x u : ℝ) : ℝ :=
  Real.cos t + (x - Real.sin t) / (1 + (x - Real.sin t) ^ 2) +
    (u - Real.sin (t - 1)) / (1 + (u - Real.sin (t - 1)) ^ 2)

/-- Definitional unfolding of `jointWitnessRHS`. -/
theorem jointWitnessRHS_def (t x u : ℝ) :
    jointWitnessRHS t x u =
      Real.cos t + (x - Real.sin t) / (1 + (x - Real.sin t) ^ 2) +
        (u - Real.sin (t - 1)) / (1 + (u - Real.sin (t - 1)) ^ 2) := by rfl

/-- Pointwise evaluation of `jointWitnessRHS`. -/
@[simp, grind =] theorem jointWitnessRHS_apply (t x u : ℝ) :
    jointWitnessRHS t x u =
      Real.cos t + (x - Real.sin t) / (1 + (x - Real.sin t) ^ 2) +
        (u - Real.sin (t - 1)) / (1 + (u - Real.sin (t - 1)) ^ 2) := by rfl

/-- **Simultaneous intended-domain non-vacuity witness across well-posedness, convergence, and
zero-stability**: the single system $(\mathrm{jointWitnessRHS}, \varphi = \sin, y = \sin, \tau = 1,
T = 2)$ simultaneously satisfies every standing domain assumption (genuinely nonlinear, bounded by
$2$ on $\mathbb{R}^3$, `ContDiff ℝ ⊤`, and `IsDelayLipschitzOn` with strictly positive constants
$L_1 = L_2 = 1$), admits $y = \sin$ as its unique classical solution on $[-1, 2]$ with
non-vanishing curvature $y''(\pi / 2) \ne 0$ inside $[0, 2]$, and simultaneously realizes:
1. uniform $O(h^2)$ global convergence at $\theta = 1 / 2$;
2. uniform $O(h)$ global convergence across all $\theta \in [0, 1]$;
3. inhabited mesh-refinement convergence to $0$ at $\theta = 1$; and
4. both `IsZeroStableOn` and `IsZeroStablePerturbInit` for every $\theta \in [0, 1]$. -/
theorem joint_main_theorems_nonvacuity_witness :
    (¬ ∃ a b c d : ℝ, ∀ t x u : ℝ, jointWitnessRHS t x u = a * t + b * x + c * u + d) ∧
    (∀ t x u : ℝ, |jointWitnessRHS t x u| ≤ 2) ∧
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ jointWitnessRHS p.1 p.2.1 p.2.2) ∧
    ((0 : ℝ) < 1 ∧ IsDelayLipschitzOn jointWitnessRHS 2 1 1) ∧
    (IsDelayODESolOn 1 jointWitnessRHS Real.sin 2 Real.sin ∧
      (∀ z : ℝ → ℝ, IsDelayODESolOn 1 jointWitnessRHS Real.sin 2 z →
        Set.EqOn z Real.sin (Set.Icc (-1) 2)) ∧
      Real.pi / 2 ∈ Set.Icc (0 : ℝ) 2 ∧ iteratedDeriv 2 Real.sin (Real.pi / 2) ≠ 0) ∧
    (∃ C₂ ≥ 0, ∀ {h : ℝ} {m N n : ℕ},
      0 < m → 0 < h → h ≤ 1 → (m : ℝ) * h = 1 → (N : ℝ) * h ≤ 2 → n ≤ N →
      ‖delayThetaSeq jointWitnessRHS Real.sin h m (1 / 2) n -
          Real.sin (gridTime h n)‖ ≤ C₂ * h ^ 2) ∧
    (∃ C₁ ≥ 0, ∀ {h θ : ℝ} {m N n : ℕ},
      θ ∈ Set.Icc 0 1 → 0 < m → 0 < h → h ≤ 1 → (m : ℝ) * h = 1 → (N : ℝ) * h ≤ 2 → n ≤ N →
      ‖delayThetaSeq jointWitnessRHS Real.sin h m θ n - Real.sin (gridTime h n)‖ ≤ C₁ * h) ∧
    ((∃ (h : ℕ → ℝ) (m N : ℕ → ℕ),
        (∀ i : ℕ, 0 < m i ∧ 0 < h i ∧ (m i : ℝ) * h i = 1 ∧ (N i : ℝ) * h i ≤ 2) ∧
        Filter.Tendsto h Filter.atTop (𝓝 0)) ∧
      ∀ (h : ℕ → ℝ) (m N n : ℕ → ℕ),
        (∀ᶠ i in Filter.atTop,
          0 < m i ∧ 0 < h i ∧ (m i : ℝ) * h i = 1 ∧ (N i : ℝ) * h i ≤ 2 ∧ n i ≤ N i) →
        Filter.Tendsto h Filter.atTop (𝓝 0) →
        Filter.Tendsto
          (fun i ↦ delayThetaSeq jointWitnessRHS Real.sin (h i) (m i) 1 (n i) -
            Real.sin (gridTime (h i) (n i)))
          Filter.atTop (𝓝 0)) ∧
    (∀ θ ∈ Set.Icc (0 : ℝ) 1,
      IsZeroStableOn (fun ψ h m n ↦ delayThetaSeq jointWitnessRHS ψ h m θ n) 2 Real.sin ∧
        IsZeroStablePerturbInit
          (fun ψ h m n ↦ delayThetaSeq jointWitnessRHS ψ h m θ n) 2 Real.sin) := by
  have hf_nonlin :
      ¬ ∃ a b c d : ℝ, ∀ t x u : ℝ, jointWitnessRHS t x u = a * t + b * x + c * u + d := by
    rintro ⟨a, b, c, d, hlin⟩
    have h0 := hlin 0 0 (Real.sin (-1)); have h1 := hlin 0 1 (Real.sin (-1))
    have h2 := hlin 0 2 (Real.sin (-1))
    simp only [jointWitnessRHS_apply, Real.cos_zero, Real.sin_zero, zero_sub, sub_zero,
      sub_self] at h0 h1 h2
    norm_num at h0 h1 h2; linarith
  have hf_bdd : ∀ t x u : ℝ, |jointWitnessRHS t x u| ≤ 2 := fun t x u ↦ by
    rw [jointWitnessRHS_apply]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith [Real.abs_cos_le_one t, abs_div_one_add_sq_le_half (x - Real.sin t),
      abs_div_one_add_sq_le_half (u - Real.sin (t - 1))]
  have hf_cd : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ jointWitnessRHS p.1 p.2.1 p.2.2) :=
    ((Real.contDiff_cos.comp contDiff_fst).add
      (contDiff_div_one_add_sq.comp
        ((contDiff_fst.comp contDiff_snd).sub (Real.contDiff_sin.comp contDiff_fst)))).add
      (contDiff_div_one_add_sq.comp
        ((contDiff_snd.comp contDiff_snd).sub
          (Real.contDiff_sin.comp (contDiff_fst.sub contDiff_const))))
  have hf_lip : IsDelayLipschitzOn jointWitnessRHS 2 1 1 := by
    rw [isDelayLipschitzOn_iff]
    refine ⟨zero_le_one, zero_le_one, fun t _ x₁ x₂ u ↦ ?_, fun t _ x u₁ u₂ ↦ ?_⟩
    · rw [jointWitnessRHS_apply, jointWitnessRHS_apply, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        show (Real.cos t + (x₁ - Real.sin t) / (1 + (x₁ - Real.sin t) ^ 2) +
              (u - Real.sin (t - 1)) / (1 + (u - Real.sin (t - 1)) ^ 2)) -
            (Real.cos t + (x₂ - Real.sin t) / (1 + (x₂ - Real.sin t) ^ 2) +
              (u - Real.sin (t - 1)) / (1 + (u - Real.sin (t - 1)) ^ 2)) =
          (x₁ - Real.sin t) / (1 + (x₁ - Real.sin t) ^ 2) -
            (x₂ - Real.sin t) / (1 + (x₂ - Real.sin t) ^ 2) by ring]
      exact (abs_div_one_add_sq_sub_le _ _).trans_eq (by ring_nf)
    · rw [jointWitnessRHS_apply, jointWitnessRHS_apply, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        show (Real.cos t + (x - Real.sin t) / (1 + (x - Real.sin t) ^ 2) +
              (u₁ - Real.sin (t - 1)) / (1 + (u₁ - Real.sin (t - 1)) ^ 2)) -
            (Real.cos t + (x - Real.sin t) / (1 + (x - Real.sin t) ^ 2) +
              (u₂ - Real.sin (t - 1)) / (1 + (u₂ - Real.sin (t - 1)) ^ 2)) =
          (u₁ - Real.sin (t - 1)) / (1 + (u₁ - Real.sin (t - 1)) ^ 2) -
            (u₂ - Real.sin (t - 1)) / (1 + (u₂ - Real.sin (t - 1)) ^ 2) by ring]
      exact (abs_div_one_add_sq_sub_le _ _).trans_eq (by ring_nf)
  have hy_sol : IsDelayODESolOn 1 jointWitnessRHS Real.sin 2 Real.sin := by
    rw [isDelayODESolOn_iff]; refine ⟨fun _ _ ↦ rfl, Real.continuous_sin.continuousOn, fun t _ ↦ ?_⟩
    have hcos : jointWitnessRHS t (Real.sin t) (Real.sin (t - 1)) = Real.cos t := by
      rw [jointWitnessRHS_apply, sub_self, sub_self]; norm_num
    rw [hcos]; exact (Real.hasDerivAt_sin t).hasDerivWithinAt
  have hpi_mem : Real.pi / 2 ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_lt_four]⟩
  have hcurv : iteratedDeriv 2 Real.sin (Real.pi / 2) ≠ 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin,
      (Real.hasDerivAt_cos (Real.pi / 2)).deriv, Real.sin_pi_div_two]; norm_num
  have hmesh_inh :
      ∃ (h : ℕ → ℝ) (m N : ℕ → ℕ),
        (∀ i : ℕ, 0 < m i ∧ 0 < h i ∧ (m i : ℝ) * h i = 1 ∧ (N i : ℝ) * h i ≤ 2) ∧
        Filter.Tendsto h Filter.atTop (𝓝 0) := by
    refine ⟨fun i ↦ 1 / ((i : ℝ) + 1), fun i ↦ i + 1, fun i ↦ 2 * (i + 1), ⟨fun i ↦ ?_, ?_⟩⟩
    · have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      refine ⟨Nat.succ_pos i, by positivity, by push_cast; field_simp, ?_⟩
      have heq : ((2 * (i + 1) : ℕ) : ℝ) * (1 / ((i : ℝ) + 1)) = 2 := by push_cast; field_simp
      exact heq.le
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨hf_nonlin, hf_bdd, hf_cd, ⟨zero_lt_one, hf_lip⟩,
    ⟨hy_sol, fun z hz ↦ eqOn_of_isDelayODESolOn zero_lt_one hf_lip hz hy_sol, hpi_mem, hcurv⟩,
    delayThetaSeq_global_error_half_le_of_contDiffOn 1 hy_sol hf_lip Real.contDiff_sin.contDiffOn,
    delayThetaSeq_global_error_le_of_contDiffOn 1 hy_sol hf_lip Real.contDiff_sin.contDiffOn,
    ⟨hmesh_inh, fun h m N n hgrid hh_lim ↦
      eulerNIM_tendsto_zero_of_contDiffOn hy_sol hf_lip Real.contDiff_sin.contDiffOn hgrid hh_lim⟩,
    fun θ _ ↦ ⟨delayThetaSeq_zero_stable hf_lip θ Real.sin,
      isZeroStablePerturbInit_delayThetaSeq hf_lip θ Real.sin⟩⟩

end Papers.arxiv_2102_06925

end

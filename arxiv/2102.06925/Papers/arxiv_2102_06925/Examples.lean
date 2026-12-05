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

/-!
# Illustrative Delay Differential Equation Examples

This module formalizes (under standard Lean axioms) the illustrative numerical examples,
algebraic New Iterative Method (NIM) vs. backward Euler comparisons, and three-dimensional
delayed Rössler system discretization corresponding to Section 6 and Section 6.1 of Yogita
Mahatekar and Pallavi S. Scindia, *A New family of methods for solving delay differential
equations* (`arXiv:2102.06925v1`).

## Main declarations

- **Delay logistic equation (Section 6)**:
  `Papers.arxiv_2102_06925.logisticDelayRHS` (`_def`, `_apply`),
  `Papers.arxiv_2102_06925.logisticDelayHist` (`_def`, `_apply`),
  `Papers.arxiv_2102_06925.logisticDelayFirstStepExact` (`_def`, `_of_nonpos`, `_of_pos`),
  `Papers.arxiv_2102_06925.isDelayODESolOn_logisticDelay_firstStep`,
  `Papers.arxiv_2102_06925.logisticDelayRHS_local_lipschitz`,
  `Papers.arxiv_2102_06925.delayThetaSeq_logisticDelay_first_interval`.
- **Linear ODE without delay and NIM truncation comparison (Section 6)**:
  `Papers.arxiv_2102_06925.linearExpRHS` (`_def`, `_apply`),
  `Papers.arxiv_2102_06925.linearExpExact` (`_def`, `_zero`),
  `Papers.arxiv_2102_06925.linearExpHist` (`_def`, `_apply`),
  `Papers.arxiv_2102_06925.hasDerivAt_linearExpExact`,
  `Papers.arxiv_2102_06925.isDelayLipschitzOn_linearExpRHS`,
  `Papers.arxiv_2102_06925.isDelayODESolOn_linearExpExact`,
  `Papers.arxiv_2102_06925.linearExp_global_error_le`,
  `Papers.arxiv_2102_06925.linearExp_global_error_half_le`,
  `Papers.arxiv_2102_06925.linearExp_eulerNIM_tendsto_zero`,
  `Papers.arxiv_2102_06925.isImplicitThetaStep_linearExpRHS_one_iff`,
  `Papers.arxiv_2102_06925.delayThetaStep_linearExpRHS_one`,
  `Papers.arxiv_2102_06925.nimPartialSum_linearExp_four`,
  `Papers.arxiv_2102_06925.linearExp_nim_vs_backwardEuler_comparison`.
- **Rössler system with delay (Section 6.1)**:
  `Papers.arxiv_2102_06925.rosslerDelayRHS` (`_def`, `_zero`, `_one`, `_two`),
  `Papers.arxiv_2102_06925.rosslerDelayHist` (`_def`, `_apply`),
  `Papers.arxiv_2102_06925.rosslerDelayRHS_local_lipschitz`,
  `Papers.arxiv_2102_06925.delayThetaSeq_rosslerDelay_one_step`,
  `Papers.arxiv_2102_06925.delayThetaSeq_rosslerDelay_one_step_theta_one`.

## Source correspondence

- `p5familyddewithjpg.tex` (`arXiv:2102.06925v1`):
  - Section 6, delay logistic equation (``, ``, lines 320–337):
    `Papers.arxiv_2102_06925.logisticDelayRHS`,
    `Papers.arxiv_2102_06925.logisticDelayHist`,
    `Papers.arxiv_2102_06925.logisticDelayFirstStepExact`,
    `Papers.arxiv_2102_06925.isDelayODESolOn_logisticDelay_firstStep`,
    `Papers.arxiv_2102_06925.logisticDelayRHS_local_lipschitz`,
    `Papers.arxiv_2102_06925.delayThetaSeq_logisticDelay_first_interval`.
  - Section 6, linear ODE without delay, Table 1, and Observation (``,
    ``, ``, lines 338–407):
    `Papers.arxiv_2102_06925.linearExpRHS`,
    `Papers.arxiv_2102_06925.linearExpExact`,
    `Papers.arxiv_2102_06925.linearExpHist`,
    `Papers.arxiv_2102_06925.hasDerivAt_linearExpExact`,
    `Papers.arxiv_2102_06925.isDelayLipschitzOn_linearExpRHS`,
    `Papers.arxiv_2102_06925.isDelayODESolOn_linearExpExact`,
    `Papers.arxiv_2102_06925.linearExp_global_error_le`,
    `Papers.arxiv_2102_06925.linearExp_global_error_half_le`,
    `Papers.arxiv_2102_06925.linearExp_eulerNIM_tendsto_zero`,
    `Papers.arxiv_2102_06925.isImplicitThetaStep_linearExpRHS_one_iff`,
    `Papers.arxiv_2102_06925.delayThetaStep_linearExpRHS_one`,
    `Papers.arxiv_2102_06925.nimPartialSum_linearExp_four`,
    `Papers.arxiv_2102_06925.linearExp_nim_vs_backwardEuler_comparison`.
  - Section 6.1, Rössler system with delay (``, ``,
    ``, ``, lines 408–453):
    `Papers.arxiv_2102_06925.rosslerDelayRHS`,
    `Papers.arxiv_2102_06925.rosslerDelayHist`,
    `Papers.arxiv_2102_06925.rosslerDelayRHS_local_lipschitz`,
    `Papers.arxiv_2102_06925.delayThetaSeq_rosslerDelay_one_step`,
    `Papers.arxiv_2102_06925.delayThetaSeq_rosslerDelay_one_step_theta_one`.

## Formalization Notes

- **Section 6, Table 1 typographical notes (lines 386, 397)**: the caption writes `Ex.(8.1)` for
  the second example of Section 6, and the row labeled $t_n = 0.2$ duplicates the numerical
  entries of the $t_n = 0.02$ row;
  `Papers.arxiv_2102_06925.linearExp_nim_vs_backwardEuler_comparison` establishes the exact
  fourth-order per-step agreement
  $|S_{4,\mathrm{NIM}} - S_{\mathrm{BE}}| = \frac{16 h^4}{|1 + 2 h|} |y_0 - g / 2|$ underlying
  the paper's Observation on line 407.
-/

public section

namespace Papers.arxiv_2102_06925

open scoped Topology

/-! ### 1. Delay Logistic Equation -/

section DelayLogistic

/-- Right-hand side $f(t, x, u) = \frac{3}{10} x (1 - u)$ of the Hutchinson–Wright delay logistic
equation $y'(t) = 0.3\, y(t)(1 - y(t - 1))$. -/
noncomputable def logisticDelayRHS (_t x u : ℝ) : ℝ := (3 / 10 : ℝ) * x * (1 - u)

/-- Definitional unfolding of `logisticDelayRHS`. -/
theorem logisticDelayRHS_def (t x u : ℝ) :
    logisticDelayRHS t x u = (3 / 10 : ℝ) * x * (1 - u) := by rfl

/-- Pointwise evaluation of `logisticDelayRHS`. -/
@[simp, grind =] theorem logisticDelayRHS_apply (t x u : ℝ) :
    logisticDelayRHS t x u = (3 / 10 : ℝ) * x * (1 - u) := by rfl

/-- Constant initial history $\varphi(t) = \frac{1}{10}$ on $(-\infty, 0]$ for the delay logistic
equation. -/
noncomputable def logisticDelayHist (_t : ℝ) : ℝ := 1 / 10

/-- Definitional unfolding of `logisticDelayHist`. -/
theorem logisticDelayHist_def (t : ℝ) : logisticDelayHist t = 1 / 10 := by rfl

/-- Pointwise evaluation of `logisticDelayHist`. -/
@[simp, grind =] theorem logisticDelayHist_apply (t : ℝ) : logisticDelayHist t = 1 / 10 := by rfl

/-- Method-of-steps exact solution of the delay logistic equation across $[-1, 1]$: equal to
$\frac{1}{10}$ for $t \le 0$ and $\frac{1}{10} \exp(\frac{27}{100} t)$ for $t > 0$. -/
noncomputable def logisticDelayFirstStepExact (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 / 10 else (1 / 10 : ℝ) * Real.exp ((27 / 100 : ℝ) * t)

/-- Definitional unfolding of `logisticDelayFirstStepExact`. -/
theorem logisticDelayFirstStepExact_def (t : ℝ) :
    logisticDelayFirstStepExact t =
      if t ≤ 0 then 1 / 10 else (1 / 10 : ℝ) * Real.exp ((27 / 100 : ℝ) * t) := by rfl

/-- Evaluation of `logisticDelayFirstStepExact` on $(-\infty, 0]$. -/
@[simp, grind =] theorem logisticDelayFirstStepExact_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    logisticDelayFirstStepExact t = 1 / 10 := ite_eq_left ht

/-- Evaluation of `logisticDelayFirstStepExact` on $(0, \infty)$. -/
@[simp, grind =] theorem logisticDelayFirstStepExact_of_pos {t : ℝ} (ht : 0 < t) :
    logisticDelayFirstStepExact t = (1 / 10 : ℝ) * Real.exp ((27 / 100 : ℝ) * t) :=
  ite_eq_right (not_le.mpr ht)

private lemma logisticDelayFirstStepExact_eq_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    logisticDelayFirstStepExact t = (1 / 10 : ℝ) * Real.exp ((27 / 100 : ℝ) * t) := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · exact logisticDelayFirstStepExact_of_pos hpos

/-- **Exact first-step solution and carrying-capacity bounds for the delay logistic DDE**:
`logisticDelayFirstStepExact` is a classical solution of
$y'(t) = \frac{3}{10} y(t)(1 - y(t - 1))$ on $[0, 1]$ with history $\frac{1}{10}$ on $[-1, 0]$, and
takes values strictly inside $(0, 1)$ across $[-1, 1]$. -/
theorem isDelayODESolOn_logisticDelay_firstStep :
    IsDelayODESolOn 1 logisticDelayRHS logisticDelayHist 1 logisticDelayFirstStepExact ∧
      ∀ t ∈ Set.Icc (-1) 1, logisticDelayFirstStepExact t ∈ Set.Ioo 0 1 := by
  have hexp_eq : Set.EqOn logisticDelayFirstStepExact
      (fun s : ℝ ↦ (1 / 10 : ℝ) * Real.exp ((27 / 100 : ℝ) * s)) (Set.Icc 0 1) :=
    fun _ hs ↦ logisticDelayFirstStepExact_eq_exp_of_nonneg hs.1
  have hhist_eq : Set.EqOn logisticDelayFirstStepExact (fun _ : ℝ ↦ (1 / 10 : ℝ))
      (Set.Icc (-1) 0) := fun _ hs ↦ logisticDelayFirstStepExact_of_nonpos hs.2
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [isDelayODESolOn_iff]
    refine ⟨fun s hs ↦ by simp [hs.2], ?_, fun t ht ↦ ?_⟩
    · rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]
      exact (continuousOn_const.congr hhist_eq).union_of_isClosed
        ((continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.congr
          hexp_eq)
        isClosed_Icc isClosed_Icc
    · have hd : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * Real.exp ((27 / 100 : ℝ) * s))
          ((1 / 10 : ℝ) * (Real.exp ((27 / 100 : ℝ) * t) * (27 / 100 : ℝ))) t := by
        simpa using (((hasDerivAt_id t).const_mul (27 / 100 : ℝ)).exp).const_mul (1 / 10 : ℝ)
      have hrhs : logisticDelayRHS t (logisticDelayFirstStepExact t)
          (logisticDelayFirstStepExact (t - 1)) =
          (1 / 10 : ℝ) * (Real.exp ((27 / 100 : ℝ) * t) * (27 / 100 : ℝ)) := by
        rw [logisticDelayRHS_apply, hexp_eq ht,
          logisticDelayFirstStepExact_of_nonpos (by linarith [ht.2])]
        ring
      rw [hrhs]
      exact hd.hasDerivWithinAt.congr hexp_eq (hexp_eq ht)
  · rcases le_or_gt t 0 with ht0 | ht0
    · rw [logisticDelayFirstStepExact_of_nonpos ht0]
      constructor <;> norm_num
    · rw [logisticDelayFirstStepExact_of_pos ht0]
      refine ⟨by positivity, ?_⟩
      have hexp_le : Real.exp ((27 / 100 : ℝ) * t) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by linarith [ht.2])
      linarith [Real.exp_one_lt_d9]

/-- **Local Lipschitz bounds of `logisticDelayRHS` on bounded boxes**: whenever $|u| \le R$,
$x \mapsto \mathrm{logisticDelayRHS}(t, x, u)$ is $\frac{3}{10}(1 + R)$-Lipschitz, and whenever
$|x| \le R$, $u \mapsto \mathrm{logisticDelayRHS}(t, x, u)$ is $\frac{3}{10} R$-Lipschitz. -/
theorem logisticDelayRHS_local_lipschitz (R t : ℝ) :
    (∀ x₁ x₂ u : ℝ, |u| ≤ R →
      |logisticDelayRHS t x₁ u - logisticDelayRHS t x₂ u| ≤
        (3 / 10 : ℝ) * (1 + R) * |x₁ - x₂|) ∧
    (∀ x u₁ u₂ : ℝ, |x| ≤ R →
      |logisticDelayRHS t x u₁ - logisticDelayRHS t x u₂| ≤
        (3 / 10 : ℝ) * R * |u₁ - u₂|) := by
  refine ⟨fun x₁ x₂ u hu ↦ ?_, fun x u₁ u₂ hx ↦ ?_⟩
  · rw [logisticDelayRHS_apply, logisticDelayRHS_apply,
      show (3 / 10 : ℝ) * x₁ * (1 - u) - (3 / 10 : ℝ) * x₂ * (1 - u) =
        (3 / 10 : ℝ) * (1 - u) * (x₁ - x₂) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)]
    have h1u : |1 - u| ≤ 1 + R := by
      have htri := abs_sub (1 : ℝ) u
      norm_num at htri
      linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1u (by norm_num)) (abs_nonneg _)
  · rw [logisticDelayRHS_apply, logisticDelayRHS_apply,
      show (3 / 10 : ℝ) * x * (1 - u₁) - (3 / 10 : ℝ) * x * (1 - u₂) =
        -((3 / 10 : ℝ) * x * (u₁ - u₂)) by ring,
      abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx (by norm_num)) (abs_nonneg _)

/-- **Closed-form trajectory and $(0, 1)$ invariance of `delayThetaSeq` on the delay logistic
benchmark ($h = 1/100$, $m = 100$, $\theta = 1$)**: across all $101$ grid nodes $0 \le n \le 100$
spanning $[0, 1]$, `delayThetaSeq logisticDelayRHS logisticDelayHist (1 / 100) 100 1 n` equals
$\frac{1}{10}(1 + \frac{27}{10000} + (\frac{27}{10000})^2)^n$ and lies strictly in $(0, 1)$. -/
theorem delayThetaSeq_logisticDelay_first_interval {n : ℕ} (hn : n ≤ 100) :
    delayThetaSeq logisticDelayRHS logisticDelayHist (1 / 100) 100 1 n =
        (1 / 10 : ℝ) * (1 + 27 / 10000 + (27 / 10000 : ℝ) ^ 2) ^ n ∧
      delayThetaSeq logisticDelayRHS logisticDelayHist (1 / 100) 100 1 n ∈ Set.Ioo 0 1 := by
  let r : ℝ := 27 / 10000 + (27 / 10000 : ℝ) ^ 2
  have hform : ∀ k ≤ 100,
      delayThetaSeq logisticDelayRHS logisticDelayHist (1 / 100) 100 1 k =
        (1 / 10 : ℝ) * (1 + r) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ j ih =>
      intro hj1
      have hj : j ≤ 100 := Nat.le_of_succ_le hj1
      have hdel :
          delayApprox logisticDelayHist (1 / 100) 100
            (delayThetaSeq logisticDelayRHS logisticDelayHist (1 / 100) 100 1) (j + 1) =
            1 / 10 := by
        rcases hj1.lt_or_eq with hlt | heq
        · rw [delayApprox_of_lt _ _ _ hlt, logisticDelayHist_apply]
        · rw [heq, delayApprox_of_ge _ _ _ le_rfl, Nat.sub_self, delayThetaSeq_zero,
            logisticDelayHist_apply]
      rw [delayThetaSeq_succ _ _ _ (by decide : 0 < 100) 1 j, delayThetaStep_one, ih hj, hdel]
      dsimp only [r]
      simp only [smul_eq_mul, logisticDelayRHS_apply, pow_succ]
      ring
  have hval : delayThetaSeq logisticDelayRHS logisticDelayHist (1 / 100) 100 1 n =
      (1 / 10 : ℝ) * (1 + 27 / 10000 + (27 / 10000 : ℝ) ^ 2) ^ n := by
    rw [hform n hn]; dsimp only [r]; ring
  refine ⟨hval, ?_⟩
  rw [hform n hn]
  refine ⟨by dsimp only [r]; positivity, ?_⟩
  have hr_pos : 0 ≤ r := by dsimp only [r]; positivity
  have hpow_mono : (1 + r) ^ n ≤ (1 + r) ^ 100 := pow_le_pow_right₀ (by linarith) hn
  have hpow_exp : (1 + r) ^ 100 ≤ Real.exp (100 * r) := calc
    (1 + r) ^ 100 ≤ (Real.exp r) ^ 100 :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) 100
    _ = Real.exp (100 * r) := by rw [← Real.exp_nat_mul]; norm_num
  have h100r : 100 * r ≤ 1 := by dsimp only [r]; norm_num
  have hlt10 : (1 + r) ^ n < 10 := by
    linarith [Real.exp_le_exp.mpr h100r, Real.exp_one_lt_d9]
  exact (mul_lt_mul_of_pos_left hlt10 (by norm_num : (0 : ℝ) < 1 / 10)).trans_eq (by norm_num)

end DelayLogistic

/-! ### 2. Linear ODE Without Delay and NIM Truncation Comparison -/

section LinearExpExample

/-- Delay-independent right-hand side $f(t, x, u) = 2 - e^{-4 t} - 2 x$ of the benchmark initial
value problem $y'(t) = 2 - e^{-4 t} - 2 y(t)$, $y(0) = 1$. -/
noncomputable def linearExpRHS (t x _u : ℝ) : ℝ := 2 - Real.exp (-4 * t) - 2 * x

/-- Definitional unfolding of `linearExpRHS`. -/
theorem linearExpRHS_def (t x u : ℝ) :
    linearExpRHS t x u = 2 - Real.exp (-4 * t) - 2 * x := by rfl

/-- Pointwise evaluation of `linearExpRHS`. -/
@[simp, grind =] theorem linearExpRHS_apply (t x u : ℝ) :
    linearExpRHS t x u = 2 - Real.exp (-4 * t) - 2 * x := by rfl

/-- Closed-form analytical solution $y(t) = 1 + \frac{e^{-4 t} - e^{-2 t}}{2}$ of
$y'(t) = 2 - e^{-4 t} - 2 y(t)$ with $y(0) = 1$. -/
noncomputable def linearExpExact (t : ℝ) : ℝ :=
  1 + (Real.exp (-4 * t) - Real.exp (-2 * t)) / 2

/-- Definitional unfolding of `linearExpExact`. -/
theorem linearExpExact_def (t : ℝ) :
    linearExpExact t = 1 + (Real.exp (-4 * t) - Real.exp (-2 * t)) / 2 := by rfl

/-- Initial value `linearExpExact 0 = 1`. -/
@[simp, grind =] theorem linearExpExact_zero : linearExpExact 0 = 1 := by simp [linearExpExact]

/-- Initial history function $\varphi(t) = 1 + \frac{e^{-4 t} - e^{-2 t}}{2}$ matching
`linearExpExact` with $\varphi(0) = 1$. -/
noncomputable def linearExpHist (t : ℝ) : ℝ :=
  1 + (Real.exp (-4 * t) - Real.exp (-2 * t)) / 2

/-- Definitional unfolding of `linearExpHist`. -/
theorem linearExpHist_def (t : ℝ) :
    linearExpHist t = 1 + (Real.exp (-4 * t) - Real.exp (-2 * t)) / 2 := by rfl

/-- Equivalence of `linearExpHist` with `linearExpExact`. -/
@[simp, grind =] theorem linearExpHist_apply (t : ℝ) : linearExpHist t = linearExpExact t := by rfl

/-- Everywhere differentiability of `linearExpExact` with derivative
$2 - e^{-4 t} - 2\,\mathrm{linearExpExact}(t)$. -/
theorem hasDerivAt_linearExpExact (t : ℝ) :
    HasDerivAt linearExpExact (2 - Real.exp (-4 * t) - 2 * linearExpExact t) t := by
  have hd4 : HasDerivAt (fun s : ℝ ↦ Real.exp (-4 * s)) (Real.exp (-4 * t) * (-4)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-4 : ℝ)).exp
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have hd := ((hasDerivAt_const t (1 : ℝ)).add ((hd4.sub hd2).div_const 2))
  exact hd.congr_deriv (by rw [linearExpExact_def]; ring)

/-- `linearExpRHS` satisfies `IsDelayLipschitzOn` on $[0, T]$ with constants $L_1 = 2$ and
$L_2 = 0$ for every horizon $T \in \mathbb{R}$. -/
theorem isDelayLipschitzOn_linearExpRHS (T : ℝ) :
    IsDelayLipschitzOn linearExpRHS T 2 0 := by
  rw [isDelayLipschitzOn_iff]
  refine ⟨by norm_num, le_rfl, fun t _ x₁ x₂ u ↦ ?_, fun t _ x u₁ u₂ ↦ ?_⟩
  · rw [linearExpRHS_apply, linearExpRHS_apply,
      show (2 - Real.exp (-4 * t) - 2 * x₁) - (2 - Real.exp (-4 * t) - 2 * x₂) =
        (-2 : ℝ) * (x₁ - x₂) by ring,
      norm_mul]
    norm_num
  · simp

private lemma contDiff_linearExpExact {n : WithTop ℕ∞} : ContDiff ℝ n linearExpExact :=
  contDiff_const.add
    (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).div_const 2)

/-- For every delay $\tau > 0$, `linearExpExact` is the unique classical solution on $[0, 10]$ of
the constant-delay IVP defined by `linearExpRHS` and `linearExpExact`. -/
theorem isDelayODESolOn_linearExpExact {τ : ℝ} (hτ : 0 < τ) :
    IsDelayODESolOn τ linearExpRHS linearExpExact 10 linearExpExact ∧
      ∀ z : ℝ → ℝ, IsDelayODESolOn τ linearExpRHS linearExpExact 10 z →
        Set.EqOn z linearExpExact (Set.Icc (-τ) 10) := by
  have hsol : IsDelayODESolOn τ linearExpRHS linearExpExact 10 linearExpExact := by
    rw [isDelayODESolOn_iff]
    refine ⟨fun _ _ ↦ rfl, (contDiff_linearExpExact (n := ⊤)).continuous.continuousOn, fun t _ ↦ ?_⟩
    rw [linearExpRHS_apply]
    exact (hasDerivAt_linearExpExact t).hasDerivWithinAt
  exact ⟨hsol, fun z hz ↦
    eqOn_of_isDelayODESolOn hτ (isDelayLipschitzOn_linearExpRHS 10) hz hsol⟩

/-- **Uniform $O(h)$ convergence of `delayThetaSeq` to `linearExpExact` on $[0, 10]$**: for every
step-size cap $h_0 \in \mathbb{R}$, there exists $C_1 \ge 0$ bounding the nodal error on $[0, 10]$
by $C_1 h$ across all $\theta \in [0, 1]$ (including $\theta = 1$) and admissible grids
$m h = \tau$. -/
theorem linearExp_global_error_le (τ h₀ : ℝ) (hτ : 0 < τ) :
    ∃ C₁ ≥ 0, ∀ {h θ : ℝ} {m N n : ℕ},
      θ ∈ Set.Icc 0 1 → 0 < m → 0 < h → h ≤ h₀ → (m : ℝ) * h = τ → (N : ℝ) * h ≤ 10 → n ≤ N →
      ‖delayThetaSeq linearExpRHS linearExpExact h m θ n -
          linearExpExact (gridTime h n)‖ ≤ C₁ * h :=
  delayThetaSeq_global_error_le_of_contDiffOn h₀ (isDelayODESolOn_linearExpExact hτ).1
    (isDelayLipschitzOn_linearExpRHS 10) contDiff_linearExpExact.contDiffOn

/-- **Uniform $O(h^2)$ convergence of `delayThetaSeq` at $\theta = 1/2$ to `linearExpExact` on
$[0, 10]$**: for every step-size cap $h_0 \in \mathbb{R}$, there exists $C_2 \ge 0$ bounding the
improved trapezoidal nodal error on $[0, 10]$ by $C_2 h^2$. -/
theorem linearExp_global_error_half_le (τ h₀ : ℝ) (hτ : 0 < τ) :
    ∃ C₂ ≥ 0, ∀ {h : ℝ} {m N n : ℕ},
      0 < m → 0 < h → h ≤ h₀ → (m : ℝ) * h = τ → (N : ℝ) * h ≤ 10 → n ≤ N →
      ‖delayThetaSeq linearExpRHS linearExpExact h m (1 / 2) n -
          linearExpExact (gridTime h n)‖ ≤ C₂ * h ^ 2 :=
  delayThetaSeq_global_error_half_le_of_contDiffOn h₀ (isDelayODESolOn_linearExpExact hτ).1
    (isDelayLipschitzOn_linearExpRHS 10) contDiff_linearExpExact.contDiffOn

/-- **Mesh-refinement convergence at $\theta = 1$ for `linearExpRHS` on $[0, 10]$**: along any
admissible grid family with $m_i h_i = \tau$, $N_i h_i \le 10$, $n_i \le N_i$, and $h_i \to 0$,
the nodal error `delayThetaSeq linearExpRHS linearExpExact (h i) (m i) 1 (n i) -
linearExpExact (gridTime (h i) (n i))` converges to $0$. -/
theorem linearExp_eulerNIM_tendsto_zero {ι : Type*} {l : Filter ι} {τ : ℝ} (hτ : 0 < τ)
    {h : ι → ℝ} {m N n : ι → ℕ}
    (hgrid : ∀ᶠ i in l,
      0 < m i ∧ 0 < h i ∧ (m i : ℝ) * h i = τ ∧ (N i : ℝ) * h i ≤ 10 ∧ n i ≤ N i)
    (hh_lim : Filter.Tendsto h l (𝓝 0)) :
    Filter.Tendsto
      (fun i ↦ delayThetaSeq linearExpRHS linearExpExact (h i) (m i) 1 (n i) -
        linearExpExact (gridTime (h i) (n i)))
      l (𝓝 0) :=
  eulerNIM_tendsto_zero_of_contDiffOn (isDelayODESolOn_linearExpExact hτ).1
    (isDelayLipschitzOn_linearExpRHS 10) contDiff_linearExpExact.contDiffOn hgrid hh_lim

/-- **Closed-form implicit backward Euler step for `linearExpRHS`**: whenever $1 + 2 h \ne 0$,
`IsImplicitThetaStep linearExpRHS h 1 t₀ t₁ y₀ u₀ u₁ y₁` holds if and only if
$y_1 = \frac{y_0 + h (2 - e^{-4 t_1})}{1 + 2 h}$. -/
theorem isImplicitThetaStep_linearExpRHS_one_iff {h t₀ t₁ y₀ u₀ u₁ y₁ : ℝ}
    (hh : 1 + 2 * h ≠ 0) :
    IsImplicitThetaStep linearExpRHS h 1 t₀ t₁ y₀ u₀ u₁ y₁ ↔
      y₁ = (y₀ + h * (2 - Real.exp (-4 * t₁))) / (1 + 2 * h) := by
  rw [isImplicitThetaStep_one_iff, smul_eq_mul, linearExpRHS_apply]
  have hlin : y₁ = y₀ + h * (2 - Real.exp (-4 * t₁) - 2 * y₁) ↔
      y₁ * (1 + 2 * h) = y₀ + h * (2 - Real.exp (-4 * t₁)) :=
    ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩
  rw [hlin, eq_div_iff hh]

/-- **Closed-form 3-term NIM ($\theta = 1$) step for `linearExpRHS`**: with
$g = 2 - e^{-4 t_1}$, `delayThetaStep linearExpRHS h 1 t₀ t₁ y₀ u₀ u₁` equals
$(1 - 2 h + 4 h^2) y_0 + (1 - 2 h) h g$. -/
theorem delayThetaStep_linearExpRHS_one (h t₀ t₁ y₀ u₀ u₁ : ℝ) :
    delayThetaStep linearExpRHS h 1 t₀ t₁ y₀ u₀ u₁ =
      (1 - 2 * h + 4 * h ^ 2) * y₀ + (1 - 2 * h) * h * (2 - Real.exp (-4 * t₁)) := by
  rw [delayThetaStep_one]; simp only [smul_eq_mul, linearExpRHS_apply]; ring

/-- **Closed-form 4-term NIM partial sum for the affine implicit Euler step**: for any $h, g, y_0$,
`nimPartialSum y₀ 0 (fun u ↦ h * (g - 2 * u)) 4` equals
$(1 - 2 h + 4 h^2 - 8 h^3) y_0 + (1 - 2 h + 4 h^2) h g$. -/
theorem nimPartialSum_linearExp_four (h g y₀ : ℝ) :
    nimPartialSum y₀ 0 (fun u : ℝ ↦ h * (g - 2 * u)) 4 =
      (1 - 2 * h + 4 * h ^ 2 - 8 * h ^ 3) * y₀ + (1 - 2 * h + 4 * h ^ 2) * h * g := by
  have hzero : ∀ x y : ℝ, (0 : ℝ → ℝ) (x + y) = (0 : ℝ → ℝ) x + (0 : ℝ → ℝ) y :=
    fun _ _ ↦ (add_zero 0).symm
  rw [show (4 : ℕ) = 2 + 2 from rfl,
    nimPartialSum_succ_succ y₀ hzero (fun u : ℝ ↦ h * (g - 2 * u)) 2, nimPartialSum_three_of_zero]
  simp only [Pi.zero_apply, add_zero]; ring

/-- **Algebraic comparison of Backward Euler, 3-term NIM, and 4-term NIM**: for any step size $h$
with $1 + 2 h \ne 0$, source term $g \in \mathbb{R}$, and state $y_0 \in \mathbb{R}$, the 3-term
NIM update differs from Backward Euler $(y_0 + h g)/(1 + 2 h)$ by
$\frac{8 |h|^3}{|1 + 2 h|} |y_0 - g / 2|$, whereas the 4-term NIM update agrees with Backward Euler
to fourth order with exact discrepancy $\frac{16 h^4}{|1 + 2 h|} |y_0 - g / 2|$ (specializing
directly to `linearExpRHS` via $g = 2 - e^{-4 t_1}$). -/
theorem linearExp_nim_vs_backwardEuler_comparison {h : ℝ} (hh : 1 + 2 * h ≠ 0)
    (g t₀ t₁ y₀ u₀ u₁ : ℝ) :
    (delayThetaStep linearExpRHS h 1 t₀ t₁ y₀ u₀ u₁ =
      (1 - 2 * h + 4 * h ^ 2) * y₀ +
        (1 - 2 * h) * h * (2 - Real.exp (-4 * t₁))) ∧
    (nimPartialSum y₀ 0 (fun u : ℝ ↦ h * (g - 2 * u)) 4 =
      (1 - 2 * h + 4 * h ^ 2 - 8 * h ^ 3) * y₀ +
        (1 - 2 * h + 4 * h ^ 2) * h * g) ∧
    (|((1 - 2 * h + 4 * h ^ 2) * y₀ + (1 - 2 * h) * h * g) -
        (y₀ + h * g) / (1 + 2 * h)| =
      8 * |h| ^ 3 / |1 + 2 * h| * |y₀ - g / 2|) ∧
    (|nimPartialSum y₀ 0 (fun u : ℝ ↦ h * (g - 2 * u)) 4 -
        (y₀ + h * g) / (1 + 2 * h)| =
      16 * h ^ 4 / |1 + 2 * h| * |y₀ - g / 2|) := by
  refine ⟨delayThetaStep_linearExpRHS_one h t₀ t₁ y₀ u₀ u₁,
    nimPartialSum_linearExp_four h g y₀, ?_, ?_⟩
  · have hdiff : ((1 - 2 * h + 4 * h ^ 2) * y₀ + (1 - 2 * h) * h * g) -
        (y₀ + h * g) / (1 + 2 * h) = 8 * h ^ 3 * (y₀ - g / 2) / (1 + 2 * h) := by
      field_simp [hh]; ring
    rw [hdiff, abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      mul_div_right_comm]
  · rw [nimPartialSum_linearExp_four]
    have hdiff : ((1 - 2 * h + 4 * h ^ 2 - 8 * h ^ 3) * y₀ + (1 - 2 * h + 4 * h ^ 2) * h * g) -
        (y₀ + h * g) / (1 + 2 * h) = -(16 * h ^ 4 * (y₀ - g / 2) / (1 + 2 * h)) := by
      field_simp [hh]; ring
    have hh4 : 0 ≤ h ^ 4 := by positivity
    rw [hdiff, abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16),
      abs_of_nonneg hh4, mul_div_right_comm]

end LinearExpExample

/-! ### 3. Rössler System With Delay -/

section RosslerDelaySystem

/-- Three-component delayed Rössler vector field
$f(t, (x_0, x_1, x_2), (u_0, u_1, u_2)) = (-x_1 - x_2,\; x_0 + a u_1,\; b + x_2(x_0 - c))$ on
`Fin 3 → ℝ` with parameters $a, b, c \in \mathbb{R}$. -/
def rosslerDelayRHS (a b c : ℝ) (_t : ℝ) (x u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 1 - x 2, x 0 + a * u 1, b + x 2 * (x 0 - c)]

/-- Definitional unfolding of `rosslerDelayRHS`. -/
theorem rosslerDelayRHS_def (a b c t : ℝ) (x u : Fin 3 → ℝ) :
    rosslerDelayRHS a b c t x u = ![-x 1 - x 2, x 0 + a * u 1, b + x 2 * (x 0 - c)] := by rfl

/-- First coordinate $f_0 = -x_1 - x_2$ of `rosslerDelayRHS`. -/
@[simp, grind =] theorem rosslerDelayRHS_zero (a b c t : ℝ) (x u : Fin 3 → ℝ) :
    rosslerDelayRHS a b c t x u 0 = -x 1 - x 2 := by rfl

/-- Second coordinate $f_1 = x_0 + a u_1$ of `rosslerDelayRHS`. -/
@[simp, grind =] theorem rosslerDelayRHS_one (a b c t : ℝ) (x u : Fin 3 → ℝ) :
    rosslerDelayRHS a b c t x u 1 = x 0 + a * u 1 := by rfl

/-- Third coordinate $f_2 = b + x_2(x_0 - c)$ of `rosslerDelayRHS`. -/
@[simp, grind =] theorem rosslerDelayRHS_two (a b c t : ℝ) (x u : Fin 3 → ℝ) :
    rosslerDelayRHS a b c t x u 2 = b + x 2 * (x 0 - c) := by rfl

/-- Constant initial history $\varphi(t) = (10^{-4}, 10^{-4}, 10^{-4})$ for the delayed Rössler
benchmark. -/
noncomputable def rosslerDelayHist (_t : ℝ) : Fin 3 → ℝ :=
  ![(1 / 10000 : ℝ), 1 / 10000, 1 / 10000]

/-- Definitional unfolding of `rosslerDelayHist`. -/
theorem rosslerDelayHist_def (t : ℝ) :
    rosslerDelayHist t = ![(1 / 10000 : ℝ), 1 / 10000, 1 / 10000] := by rfl

/-- Coordinatewise evaluation of `rosslerDelayHist`. -/
@[simp, grind =] theorem rosslerDelayHist_apply (t : ℝ) (i : Fin 3) :
    rosslerDelayHist t i = 1 / 10000 := by fin_cases i <;> rfl

/-- **Local Lipschitz bound of `rosslerDelayRHS` on bounded `Fin 3 → ℝ` balls**: for states
$\|x_1\| \le R$ and $\|x_2\| \le R$, `rosslerDelayRHS a b c t` is $\max(2, 2 R + |c|)$-Lipschitz in
its current-state argument and globally $|a|$-Lipschitz in its delayed-state argument. -/
theorem rosslerDelayRHS_local_lipschitz (a b c R t : ℝ) :
    (∀ x₁ x₂ u : Fin 3 → ℝ, ‖x₁‖ ≤ R → ‖x₂‖ ≤ R →
      ‖rosslerDelayRHS a b c t x₁ u - rosslerDelayRHS a b c t x₂ u‖ ≤
        max 2 (2 * R + |c|) * ‖x₁ - x₂‖) ∧
    (∀ x u₁ u₂ : Fin 3 → ℝ,
      ‖rosslerDelayRHS a b c t x u₁ - rosslerDelayRHS a b c t x u₂‖ ≤
        |a| * ‖u₁ - u₂‖) := by
  refine ⟨fun x₁ x₂ u hx₁ hx₂ ↦ ?_, fun x u₁ u₂ ↦ ?_⟩
  · have hR : 0 ≤ R := (norm_nonneg x₁).trans hx₁
    have hcoeff : 0 ≤ max 2 (2 * R + |c|) := le_trans (by norm_num) (le_max_left 2 _)
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hcoeff (norm_nonneg _))).mpr fun i ↦ ?_
    have hd0 : |x₁ 0 - x₂ 0| ≤ ‖x₁ - x₂‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x₁ - x₂) 0
    have hd1 : |x₁ 1 - x₂ 1| ≤ ‖x₁ - x₂‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x₁ - x₂) 1
    have hd2 : |x₁ 2 - x₂ 2| ≤ ‖x₁ - x₂‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x₁ - x₂) 2
    fin_cases i
    · change |(-x₁ 1 - x₁ 2) - (-x₂ 1 - x₂ 2)| ≤ _
      rw [show (-x₁ 1 - x₁ 2) - (-x₂ 1 - x₂ 2) = -((x₁ 1 - x₂ 1) + (x₁ 2 - x₂ 2)) by ring,
        abs_neg]
      have hsum : |(x₁ 1 - x₂ 1) + (x₁ 2 - x₂ 2)| ≤ 2 * ‖x₁ - x₂‖ :=
        (abs_add_le _ _).trans (by linarith)
      exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · change |(x₁ 0 + a * u 1) - (x₂ 0 + a * u 1)| ≤ _
      rw [add_sub_add_right_eq_sub]
      have hle2 : (1 : ℝ) ≤ max 2 (2 * R + |c|) :=
        le_trans (by norm_num) (le_max_left 2 _)
      exact hd0.trans ((one_mul _).symm.le.trans
        (mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)))
    · change |(b + x₁ 2 * (x₁ 0 - c)) - (b + x₂ 2 * (x₂ 0 - c))| ≤ _
      rw [show (b + x₁ 2 * (x₁ 0 - c)) - (b + x₂ 2 * (x₂ 0 - c)) =
          x₁ 2 * (x₁ 0 - x₂ 0) + (x₂ 0 - c) * (x₁ 2 - x₂ 2) by ring]
      have hx₁2 : |x₁ 2| ≤ R :=
        (Real.norm_eq_abs (x₁ 2)).symm.le.trans ((norm_le_pi_norm x₁ 2).trans hx₁)
      have hx₂0 : |x₂ 0| ≤ R :=
        (Real.norm_eq_abs (x₂ 0)).symm.le.trans ((norm_le_pi_norm x₂ 0).trans hx₂)
      have hx₂c : |x₂ 0 - c| ≤ R + |c| :=
        (abs_sub _ _).trans (by linarith)
      have hquad : |x₁ 2 * (x₁ 0 - x₂ 0) + (x₂ 0 - c) * (x₁ 2 - x₂ 2)| ≤
          (2 * R + |c|) * ‖x₁ - x₂‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have hm1 := mul_le_mul hx₁2 hd0 (abs_nonneg _) hR
        have hm2 := mul_le_mul hx₂c hd2 (abs_nonneg _) (by positivity)
        linarith
      exact hquad.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg a) (norm_nonneg _))).mpr fun i ↦ ?_
    fin_cases i
    · simp [mul_nonneg (abs_nonneg a) (norm_nonneg _)]
    · change |(x 0 + a * u₁ 1) - (x 0 + a * u₂ 1)| ≤ |a| * ‖u₁ - u₂‖
      rw [show (x 0 + a * u₁ 1) - (x 0 + a * u₂ 1) = a * (u₁ 1 - u₂ 1) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (u₁ - u₂) 1)
        (abs_nonneg a)
    · simp [mul_nonneg (abs_nonneg a) (norm_nonneg _)]

/-- **Explicit coordinatewise one-step formula for the delayed Rössler system ($a = b = 1/5$)**:
for any positive delay index $m > 0$, step size $h \in \mathbb{R}$, parameter
$\theta \in \mathbb{R}$, and control parameter $c \in \mathbb{R}$ (in particular
$c \in \{23/10, 29/10, 79/10\}$), `delayThetaStep_pi` yields the exact three-stage state
components at $n = 1$. -/
theorem delayThetaSeq_rosslerDelay_one_step (c h θ : ℝ) {m : ℕ} (hm : 0 < m) :
    let f := rosslerDelayRHS (1 / 5) (1 / 5) c
    let w₁0 := (1 / 10000 : ℝ) - h * (1 - θ) / 5000
    let w₁1 := (1 / 10000 : ℝ) + 3 * h * (1 - θ) / 25000
    let w₁2 := (1 / 10000 : ℝ) + h * (1 - θ) * (1 / 5 + (1 / 10000 : ℝ) * (1 / 10000 - c))
    let w₂0 := w₁0 + h * θ * (-w₁1 - w₁2)
    let w₂1 := w₁1 + h * θ * (w₁0 + 1 / 50000)
    let w₂2 := w₁2 + h * θ * (1 / 5 + w₁2 * (w₁0 - c))
    delayThetaSeq f rosslerDelayHist h m θ 1 0 = w₁0 + h * θ * (-w₂1 - w₂2) ∧
      delayThetaSeq f rosslerDelayHist h m θ 1 1 = w₁1 + h * θ * (w₂0 + 1 / 50000) ∧
      delayThetaSeq f rosslerDelayHist h m θ 1 2 = w₁2 + h * θ * (1 / 5 + w₂2 * (w₂0 - c)) := by
  intro f w₁0 w₁1 w₁2 w₂0 w₂1 w₂2
  have hu₀ : delayApprox rosslerDelayHist h m (delayThetaSeq f rosslerDelayHist h m θ) 0 =
      rosslerDelayHist 0 := by
    ext i; rw [delayApprox_of_lt _ _ _ hm, rosslerDelayHist_apply, rosslerDelayHist_apply]
  have hu₁ : delayApprox rosslerDelayHist h m (delayThetaSeq f rosslerDelayHist h m θ) 1 =
      rosslerDelayHist 0 := by
    ext i
    rcases (Nat.succ_le_of_lt hm).eq_or_lt with hm1 | hlt
    · rw [← hm1, delayApprox_of_ge _ _ _ le_rfl, Nat.sub_self, delayThetaSeq_zero]
    · rw [delayApprox_of_lt _ _ _ hlt, rosslerDelayHist_apply, rosslerDelayHist_apply]
  rw [delayThetaSeq_succ f rosslerDelayHist h hm θ 0, delayThetaSeq_zero, hu₀, hu₁]
  refine ⟨?_, ?_, ?_⟩
  · rw [delayThetaStep_pi, delayThetaK3_pi]; dsimp only [f, w₂1, w₂2, w₁0, w₁1, w₁2]
    simp only [rosslerDelayRHS_zero, delayThetaK1_pi, delayThetaK2_pi,
      rosslerDelayRHS_one, rosslerDelayRHS_two, rosslerDelayHist_apply]; ring
  · rw [delayThetaStep_pi, delayThetaK3_pi]; dsimp only [f, w₂0, w₁0, w₁1, w₁2]
    simp only [rosslerDelayRHS_one, delayThetaK1_pi, delayThetaK2_pi,
      rosslerDelayRHS_zero, rosslerDelayRHS_two, rosslerDelayHist_apply]; ring
  · rw [delayThetaStep_pi, delayThetaK3_pi]; dsimp only [f, w₂0, w₂2, w₁0, w₁2]
    simp only [rosslerDelayRHS_two, delayThetaK1_pi, delayThetaK2_pi,
      rosslerDelayRHS_zero, rosslerDelayRHS_one, rosslerDelayHist_apply]; ring

/-- **Simplified improved implicit Euler ($\theta = 1$) one-step coordinates for the delayed
Rössler benchmark ($a = b = 1/5$, covering $c \in \{23/10, 29/10, 79/10\}$)**: at $\theta = 1$ and
$m > 0$, the first time step evaluates explicitly to quadratic/cubic polynomials in $h$ and $c$. -/
theorem delayThetaSeq_rosslerDelay_one_step_theta_one (c h : ℝ) {m : ℕ} (hm : 0 < m) :
    let f := rosslerDelayRHS (1 / 5) (1 / 5) c
    delayThetaSeq f rosslerDelayHist h m 1 1 0 =
        (1 / 10000 : ℝ) - h / 5000 -
          h ^ 2 * (3 / 25000 + 1 / 5 + (1 / 10000 : ℝ) * (1 / 10000 - c)) ∧
      delayThetaSeq f rosslerDelayHist h m 1 1 1 =
        (1 / 10000 : ℝ) + 3 * h / 25000 - h ^ 2 / 5000 ∧
      delayThetaSeq f rosslerDelayHist h m 1 1 2 =
        (1 / 10000 : ℝ) +
          h * (1 / 5 +
            ((1 / 10000 : ℝ) + h * (1 / 5 + (1 / 10000 : ℝ) * (1 / 10000 - c))) *
              ((1 / 10000 : ℝ) - h / 5000 - c)) := by
  intro f
  obtain ⟨h0, h1, h2⟩ := delayThetaSeq_rosslerDelay_one_step c h 1 hm
  refine ⟨by dsimp only [f]; rw [h0]; ring, by dsimp only [f]; rw [h1]; ring,
    by dsimp only [f]; rw [h2]; ring⟩

end RosslerDelaySystem

end Papers.arxiv_2102_06925

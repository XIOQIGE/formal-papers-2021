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

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2105_05446.AdaptiveEulerSchemes

/-!
# Adaptive Shape Parameters, Regularization C1/C2, and Rollouts (`arXiv:2105.05446`)

This module formalizes the optimal $O(h^2)$ shape parameters under condition C1, the
backward-difference finite-difference shape parameters and modified backward-difference updates,
regularization condition C2, and adaptive rollout sequences from Section 3 (``,
``) and Table 1 (``) of Samala Rathan and Deepit Shah,
*Construction and comparative study of Euler method with adaptive IQ and IMQ-RBFs*
(`arXiv:2105.05446`, `Adaptive-Euler.tex`).

## Main declarations

* **Exact C1 shape parameters (``, Section 3.2)**:
  `Papers.arxiv_2105_05446.imqParamC1`, `Papers.arxiv_2105_05446.iqParamC1`,
  `Papers.arxiv_2105_05446.iqParamC1_eq_half_imqParamC1`.
* **Backward-difference parameters and modified steps (``)**:
  `Papers.arxiv_2105_05446.imqFdParam`, `Papers.arxiv_2105_05446.iqFdParam`,
  `Papers.arxiv_2105_05446.iqFdParam_eq_half_imqFdParam`,
  `Papers.arxiv_2105_05446.modImqFdStep`, `Papers.arxiv_2105_05446.modImqFdStep_eq`,
  `Papers.arxiv_2105_05446.modIqFdStep`, `Papers.arxiv_2105_05446.modIqFdStep_eq`.
* **Regularized C2 parameters (``, ``) and rollouts**:
  `Papers.arxiv_2105_05446.imqParamC2`, `Papers.arxiv_2105_05446.iqParamC2`,
  `Papers.arxiv_2105_05446.paramEulerSeq`, `Papers.arxiv_2105_05446.adaptiveRbfSeq`,
  `Papers.arxiv_2105_05446.adaptiveRbfSeq_eq_paramEulerSeq`.

## Source correspondence

`Adaptive-Euler.tex`:
* Section 3.1 (``):
  * Backward-difference parameter and modified step (lines 325, 329): `imqFdParam`,
    `modImqFdStep`, `modImqFdStep_eq`.
  * ``, ``: `imqParamC1`, `imqParamC2`.
* Section 3.2 (``):
  * Backward-difference parameter and modified step (lines 425, 429): `iqFdParam`,
    `modIqFdStep`, `modIqFdStep_eq`.
  * IQ optimal parameter (line 372, ``): `iqParamC1`, `iqParamC2`.
* Table 1 (``): `imqFdParam`, `iqFdParam`, `paramEulerSeq`, `adaptiveRbfSeq`.

## Formalization Notes

* Line 329 (backward-difference modified IMQ-RBF Euler method): the source prints
  $u_{n+1} = (1 + h(f_n - f_{n-1}) / (2 u_n)) ((1 - h^2(f_n - f_{n-1}) / u_n) f_n + u_n)$,
  placing $h^2$ inside $(1 - \dots)$ and omitting the outer factor $h$ multiplying $f_n$.
  Substituting $\varepsilon_n^2 = -(f_n - f_{n-1}) / (h u_n)$ into `` instead
  yields $(1 + h(f_n - f_{n-1}) / (2 u_n)) ((1 - h(f_n - f_{n-1}) / u_n) h f_n + u_n)$, which
  `modImqFdStep` adopts and `modImqFdStep_eq` verifies.
* Line 431 (regularization condition C1 for IQ-RBF): the source writes verbatim that
  condition C1 in `` is the same for IQ-RBF. However, `` gives
  $\varepsilon_n^2 = -u_n'' / u_n$ for IMQ, whereas IQ's $O(h^2)$ condition in Section 3.2 is
  $\varepsilon_n^2 = -u_n'' / (2 u_n)$ (matching ``'s finite-difference quotient
  $-(f_n - f_{n-1}) / (2 h u_n)$). `iqParamC1` uses $-u'' / (2 u)$ for $u \ne 0$.
-/

public section

namespace Papers.arxiv_2105_05446

/-! ### 1. Condition C1 and Backward-Difference Shape Parameters -/

/-- Exact-limit optimal shape parameter $\varepsilon_n^2$ for IMQ-RBF Euler under condition C1:
$0$ when $u = 0$ and $-u'' / u$ otherwise (``). -/
noncomputable def imqParamC1 (u u'' : ℝ) : ℝ :=
  if u = 0 then 0 else -u'' / u

/-- Definitional unfolding of `imqParamC1`. -/
theorem imqParamC1_def (u u'' : ℝ) :
    imqParamC1 u u'' = if u = 0 then 0 else -u'' / u := by rfl

/-- At $u = 0$, `imqParamC1` evaluates to $0$. -/
@[simp, grind =]
theorem imqParamC1_zero_left (u'' : ℝ) : imqParamC1 0 u'' = 0 := by
  simp [imqParamC1_def]

/-- For $u \ne 0$, `imqParamC1 u u'' = -u'' / u`. -/
@[simp, grind =]
theorem imqParamC1_of_ne_zero {u : ℝ} (hu : u ≠ 0) (u'' : ℝ) :
    imqParamC1 u u'' = -u'' / u := by
  simp [imqParamC1_def, hu]

/-- Exact-limit optimal shape parameter $\varepsilon_n^2$ for IQ-RBF Euler under condition C1:
$0$ when $u = 0$ and $-u'' / (2 u)$ otherwise (Section 3.2). -/
noncomputable def iqParamC1 (u u'' : ℝ) : ℝ :=
  if u = 0 then 0 else -u'' / (2 * u)

/-- Definitional unfolding of `iqParamC1`. -/
theorem iqParamC1_def (u u'' : ℝ) :
    iqParamC1 u u'' = if u = 0 then 0 else -u'' / (2 * u) := by rfl

/-- At $u = 0$, `iqParamC1` evaluates to $0$. -/
@[simp, grind =]
theorem iqParamC1_zero_left (u'' : ℝ) : iqParamC1 0 u'' = 0 := by
  simp [iqParamC1_def]

/-- For $u \ne 0$, `iqParamC1 u u'' = -u'' / (2 * u)`. -/
@[simp, grind =]
theorem iqParamC1_of_ne_zero {u : ℝ} (hu : u ≠ 0) (u'' : ℝ) :
    iqParamC1 u u'' = -u'' / (2 * u) := by
  simp [iqParamC1_def, hu]

/-- `iqParamC1` is half of `imqParamC1` for all `u` and `u''`. -/
theorem iqParamC1_eq_half_imqParamC1 (u u'' : ℝ) :
    iqParamC1 u u'' = imqParamC1 u u'' / 2 := by
  by_cases hu : u = 0
  · simp [hu]
  · simp only [iqParamC1_of_ne_zero hu, imqParamC1_of_ne_zero hu]
    ring

/-- Backward-difference shape parameter $\varepsilon_n^2 = -(f_n - f_{n-1}) / (h u_n)$ for
IMQ-RBF Euler (Section 3.1, ``). -/
noncomputable def imqFdParam (fPrev fCurr h u : ℝ) : ℝ :=
  -(fCurr - fPrev) / (h * u)

/-- Definitional unfolding of `imqFdParam`. -/
theorem imqFdParam_def (fPrev fCurr : ℝ) :
    imqFdParam fPrev fCurr = fun h u ↦ -(fCurr - fPrev) / (h * u) := by rfl

/-- Evaluation formula for `imqFdParam`. -/
@[simp, grind =]
theorem imqFdParam_apply (fPrev fCurr h u : ℝ) :
    imqFdParam fPrev fCurr h u = -(fCurr - fPrev) / (h * u) := by rfl

/-- Backward-difference shape parameter $\varepsilon_n^2 = -(f_n - f_{n-1}) / (2 h u_n)$ for
IQ-RBF Euler (Section 3.2, ``). -/
noncomputable def iqFdParam (fPrev fCurr h u : ℝ) : ℝ :=
  -(fCurr - fPrev) / (2 * h * u)

/-- Definitional unfolding of `iqFdParam`. -/
theorem iqFdParam_def (fPrev fCurr : ℝ) :
    iqFdParam fPrev fCurr = fun h u ↦ -(fCurr - fPrev) / (2 * h * u) := by rfl

/-- Evaluation formula for `iqFdParam`. -/
@[simp, grind =]
theorem iqFdParam_apply (fPrev fCurr h u : ℝ) :
    iqFdParam fPrev fCurr h u = -(fCurr - fPrev) / (2 * h * u) := by rfl

/-- `iqFdParam` is half of `imqFdParam`. -/
theorem iqFdParam_eq_half_imqFdParam (fPrev fCurr h u : ℝ) :
    iqFdParam fPrev fCurr h u = imqFdParam fPrev fCurr h u / 2 := by
  simp only [iqFdParam_apply, imqFdParam_apply]
  ring

/-! ### 2. Regularized Condition C2 and Modified Backward-Difference Steps -/

/-- Regularized backward-difference shape parameter for IMQ-RBF Euler under condition C2
(``). -/
noncomputable def imqParamC2 (fPrev fCurr h u p L : ℝ) : ℝ :=
  if |u| ≤ h ^ p then Real.sign ((fCurr - fPrev) * h * u) * L else -(fCurr - fPrev) / (h * u)

/-- Definitional unfolding of `imqParamC2`. -/
theorem imqParamC2_def (fPrev fCurr h u p L : ℝ) :
    imqParamC2 fPrev fCurr h u p L =
      if |u| ≤ h ^ p then Real.sign ((fCurr - fPrev) * h * u) * L
      else -(fCurr - fPrev) / (h * u) := by rfl

/-- Regularized branch of `imqParamC2` when $\lvert u \rvert \le h^p$. -/
@[simp, grind =]
theorem imqParamC2_of_abs_le (fPrev fCurr h : ℝ) {u p : ℝ} (L : ℝ) (hle : |u| ≤ h ^ p) :
    imqParamC2 fPrev fCurr h u p L = Real.sign ((fCurr - fPrev) * h * u) * L := by
  simp [imqParamC2_def, hle]

/-- Unregularized finite-difference branch of `imqParamC2` when $h^p < \lvert u \rvert$. -/
@[simp, grind =]
theorem imqParamC2_of_lt_abs (fPrev fCurr h : ℝ) {u p : ℝ} (L : ℝ) (hlt : h ^ p < |u|) :
    imqParamC2 fPrev fCurr h u p L = imqFdParam fPrev fCurr h u := by
  simp [imqParamC2_def, imqFdParam_apply, not_le_of_gt hlt]

/-- At $u = 0$ with $0 \le h$, `imqParamC2` vanishes. -/
theorem imqParamC2_zero_u (fPrev fCurr : ℝ) {h p : ℝ} (hh : 0 ≤ h) (L : ℝ) :
    imqParamC2 fPrev fCurr h 0 p L = 0 := by
  have hle : |0| ≤ h ^ p := by
    simpa [abs_zero] using Real.rpow_nonneg hh p
  simp [imqParamC2_of_abs_le fPrev fCurr h L hle]

/-- Regularized backward-difference shape parameter for IQ-RBF Euler under condition C2
(``). -/
noncomputable def iqParamC2 (fPrev fCurr h u p L : ℝ) : ℝ :=
  if |u| ≤ h ^ p then Real.sign ((fCurr - fPrev) * (2 * h * u)) * L
  else -(fCurr - fPrev) / (2 * h * u)

/-- Definitional unfolding of `iqParamC2`. -/
theorem iqParamC2_def (fPrev fCurr h u p L : ℝ) :
    iqParamC2 fPrev fCurr h u p L =
      if |u| ≤ h ^ p then Real.sign ((fCurr - fPrev) * (2 * h * u)) * L
      else -(fCurr - fPrev) / (2 * h * u) := by rfl

/-- Regularized branch of `iqParamC2` when $\lvert u \rvert \le h^p$. -/
@[simp, grind =]
theorem iqParamC2_of_abs_le (fPrev fCurr h : ℝ) {u p : ℝ} (L : ℝ) (hle : |u| ≤ h ^ p) :
    iqParamC2 fPrev fCurr h u p L = Real.sign ((fCurr - fPrev) * (2 * h * u)) * L := by
  simp [iqParamC2_def, hle]

/-- Unregularized finite-difference branch of `iqParamC2` when $h^p < \lvert u \rvert$. -/
@[simp, grind =]
theorem iqParamC2_of_lt_abs (fPrev fCurr h : ℝ) {u p : ℝ} (L : ℝ) (hlt : h ^ p < |u|) :
    iqParamC2 fPrev fCurr h u p L = iqFdParam fPrev fCurr h u := by
  simp [iqParamC2_def, iqFdParam_apply, not_le_of_gt hlt]

/-- At $u = 0$ with $0 \le h$, `iqParamC2` vanishes. -/
theorem iqParamC2_zero_u (fPrev fCurr : ℝ) {h p : ℝ} (hh : 0 ≤ h) (L : ℝ) :
    iqParamC2 fPrev fCurr h 0 p L = 0 := by
  have hle : |0| ≤ h ^ p := by
    simpa [abs_zero] using Real.rpow_nonneg hh p
  simp [iqParamC2_of_abs_le fPrev fCurr h L hle]

/-- Backward-difference modified IMQ-RBF Euler step (consistent algebraic substitution into
``). -/
noncomputable def modImqFdStep (fPrev fCurr h u : ℝ) : ℝ :=
  (1 + h * (fCurr - fPrev) / (2 * u)) * ((1 - h * (fCurr - fPrev) / u) * h * fCurr + u)

/-- Definitional unfolding of `modImqFdStep`. -/
theorem modImqFdStep_def (fPrev fCurr : ℝ) :
    modImqFdStep fPrev fCurr = fun h u ↦
      (1 + h * (fCurr - fPrev) / (2 * u)) *
        ((1 - h * (fCurr - fPrev) / u) * h * fCurr + u) := by rfl

/-- Evaluation formula for `modImqFdStep`. -/
@[simp, grind =]
theorem modImqFdStep_apply (fPrev fCurr h u : ℝ) :
    modImqFdStep fPrev fCurr h u =
      (1 + h * (fCurr - fPrev) / (2 * u)) *
        ((1 - h * (fCurr - fPrev) / u) * h * fCurr + u) := by rfl

/-- When $h \ne 0$ and $u \ne 0$, substituting `imqFdParam` into `modImqEulerStep` equals
`modImqFdStep`. -/
theorem modImqFdStep_eq (f : ℝ → ℝ → ℝ) (tPrev uPrev tCurr u : ℝ) {h : ℝ} (hh : h ≠ 0)
    (hu : u ≠ 0) :
    modImqEulerStep f (imqFdParam (f tPrev uPrev) (f tCurr u) h u) h tCurr u =
      modImqFdStep (f tPrev uPrev) (f tCurr u) h u := by
  have hhu : h * u ≠ 0 := mul_ne_zero hh hu
  rw [modImqEulerStep_apply, imqFdParam_apply, modImqFdStep_apply]
  have h1 : -(f tCurr u - f tPrev uPrev) / (h * u) * h ^ 2 =
      -(h * (f tCurr u - f tPrev uPrev)) / u := by
    field_simp [hhu, hu]
  rw [h1]
  ring

/-- Backward-difference modified IQ-RBF Euler step (Section 3.2). -/
noncomputable def modIqFdStep (fPrev fCurr h u : ℝ) : ℝ :=
  (1 + (fCurr - fPrev) * h / (2 * u)) *
    (h / 2 * (1 - (fCurr - fPrev) * h / (2 * u)) * (2 - (fCurr - fPrev) * h / (2 * u)) * fCurr + u)

/-- Definitional unfolding of `modIqFdStep`. -/
theorem modIqFdStep_def (fPrev fCurr : ℝ) :
    modIqFdStep fPrev fCurr = fun h u ↦
      (1 + (fCurr - fPrev) * h / (2 * u)) *
        (h / 2 * (1 - (fCurr - fPrev) * h / (2 * u)) *
          (2 - (fCurr - fPrev) * h / (2 * u)) * fCurr + u) := by rfl

/-- Evaluation formula for `modIqFdStep`. -/
@[simp, grind =]
theorem modIqFdStep_apply (fPrev fCurr h u : ℝ) :
    modIqFdStep fPrev fCurr h u =
      (1 + (fCurr - fPrev) * h / (2 * u)) *
        (h / 2 * (1 - (fCurr - fPrev) * h / (2 * u)) *
          (2 - (fCurr - fPrev) * h / (2 * u)) * fCurr + u) := by rfl

/-- When $h \ne 0$ and $u \ne 0$, substituting `iqFdParam` into `modIqEulerStep` equals
`modIqFdStep`. -/
theorem modIqFdStep_eq (f : ℝ → ℝ → ℝ) (tPrev uPrev tCurr u : ℝ) {h : ℝ} (hh : h ≠ 0)
    (hu : u ≠ 0) :
    modIqEulerStep f (iqFdParam (f tPrev uPrev) (f tCurr u) h u) h tCurr u =
      modIqFdStep (f tPrev uPrev) (f tCurr u) h u := by
  have h2hu : 2 * h * u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hh) hu
  rw [modIqEulerStep_apply, iqFdParam_apply, modIqFdStep_apply]
  have h1 : -(f tCurr u - f tPrev uPrev) / (2 * h * u) * h ^ 2 =
      -((f tCurr u - f tPrev uPrev) * h / (2 * u)) := by
    field_simp [h2hu, hu]
  rw [h1]
  ring

/-! ### 3. Parameterized and Adaptive Rollout Sequences -/

/-- Numerical sequence generated by a parameterized one-step integrator `step` driven by a
shape-parameter schedule `epsSeq : ℕ → ℝ` starting from $u(0) = u_0$ at time $a$ with step
size $h$. -/
noncomputable def paramEulerSeq (step : ℝ → ℝ → ℝ → ℝ → ℝ) (epsSeq : ℕ → ℝ)
    (a h u₀ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | n + 1 => step (epsSeq n) h (a + (n : ℝ) * h) (paramEulerSeq step epsSeq a h u₀ n)

/-- Initial iterate of `paramEulerSeq` at $n = 0$. -/
@[simp, grind =]
theorem paramEulerSeq_zero (step : ℝ → ℝ → ℝ → ℝ → ℝ) (epsSeq : ℕ → ℝ) (a h u₀ : ℝ) :
    paramEulerSeq step epsSeq a h u₀ 0 = u₀ := by
  rw [paramEulerSeq]

/-- Recursive update of `paramEulerSeq` at $n + 1$. -/
@[simp, grind =]
theorem paramEulerSeq_succ (step : ℝ → ℝ → ℝ → ℝ → ℝ) (epsSeq : ℕ → ℝ) (a h u₀ : ℝ) (n : ℕ) :
    paramEulerSeq step epsSeq a h u₀ (n + 1) =
      step (epsSeq n) h (a + (n : ℝ) * h) (paramEulerSeq step epsSeq a h u₀ n) := by
  rw [paramEulerSeq]

/-- First iterate of `paramEulerSeq` at $n = 1$. -/
theorem paramEulerSeq_one (step : ℝ → ℝ → ℝ → ℝ → ℝ) (epsSeq : ℕ → ℝ) (a h u₀ : ℝ) :
    paramEulerSeq step epsSeq a h u₀ 1 = step (epsSeq 0) h a u₀ := by
  simp

/-- Two-step adaptive rollout sequence advancing $u_1 = \mathrm{step}\ \varepsilon_0\ h\ a\ u_0$
and $u_{n+2} = \mathrm{step}\ (\mathrm{param}\ f_n\ f_{n+1}\ h\ u_{n+1})\ h\ t_{n+1}\ u_{n+1}$.
-/
noncomputable def adaptiveRbfSeq (step : ℝ → ℝ → ℝ → ℝ → ℝ) (param : ℝ → ℝ → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (a h u₀ eps₀ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | 1 => step eps₀ h a u₀
  | n + 2 =>
    step
      (param
        (f (a + (n : ℝ) * h) (adaptiveRbfSeq step param f a h u₀ eps₀ n))
        (f (a + ((n : ℝ) + 1) * h) (adaptiveRbfSeq step param f a h u₀ eps₀ (n + 1)))
        h (adaptiveRbfSeq step param f a h u₀ eps₀ (n + 1)))
      h (a + ((n : ℝ) + 1) * h) (adaptiveRbfSeq step param f a h u₀ eps₀ (n + 1))

/-- Initial iterate of `adaptiveRbfSeq` at $n = 0$. -/
@[simp, grind =]
theorem adaptiveRbfSeq_zero (step : ℝ → ℝ → ℝ → ℝ → ℝ) (param : ℝ → ℝ → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (a h u₀ eps₀ : ℝ) :
    adaptiveRbfSeq step param f a h u₀ eps₀ 0 = u₀ := by
  rw [adaptiveRbfSeq]

/-- First iterate of `adaptiveRbfSeq` at $n = 1$. -/
@[simp, grind =]
theorem adaptiveRbfSeq_one (step : ℝ → ℝ → ℝ → ℝ → ℝ) (param : ℝ → ℝ → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (a h u₀ eps₀ : ℝ) :
    adaptiveRbfSeq step param f a h u₀ eps₀ 1 = step eps₀ h a u₀ := by
  rw [adaptiveRbfSeq]

/-- Recursive update of `adaptiveRbfSeq` at $n + 2$. -/
@[simp, grind =]
theorem adaptiveRbfSeq_succ (step : ℝ → ℝ → ℝ → ℝ → ℝ) (param : ℝ → ℝ → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (a h u₀ eps₀ : ℝ) (n : ℕ) :
    adaptiveRbfSeq step param f a h u₀ eps₀ (n + 2) =
      step
        (param
          (f (a + (n : ℝ) * h) (adaptiveRbfSeq step param f a h u₀ eps₀ n))
          (f (a + ((n : ℝ) + 1) * h) (adaptiveRbfSeq step param f a h u₀ eps₀ (n + 1)))
          h (adaptiveRbfSeq step param f a h u₀ eps₀ (n + 1)))
        h (a + ((n : ℝ) + 1) * h) (adaptiveRbfSeq step param f a h u₀ eps₀ (n + 1)) := by
  rw [adaptiveRbfSeq]

/-- `adaptiveRbfSeq` equals `paramEulerSeq` for any schedule `epsSeq` matching `eps₀` at $0$ and
the backward-difference parameter update at $n + 1$. -/
theorem adaptiveRbfSeq_eq_paramEulerSeq (step : ℝ → ℝ → ℝ → ℝ → ℝ)
    (param : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (a h u₀ eps₀ : ℝ) (epsSeq : ℕ → ℝ)
    (h0 : epsSeq 0 = eps₀)
    (hsucc : ∀ n : ℕ, epsSeq (n + 1) =
      param (f (a + (n : ℝ) * h) (adaptiveRbfSeq step param f a h u₀ eps₀ n))
        (f (a + ((n : ℝ) + 1) * h) (adaptiveRbfSeq step param f a h u₀ eps₀ (n + 1)))
        h (adaptiveRbfSeq step param f a h u₀ eps₀ (n + 1))) (n : ℕ) :
    adaptiveRbfSeq step param f a h u₀ eps₀ n = paramEulerSeq step epsSeq a h u₀ n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp [h0]
      | succ j =>
        have hj := ih j (by omega)
        have hj1 := ih (j + 1) (by omega)
        rw [adaptiveRbfSeq_succ, paramEulerSeq_succ, hsucc j, hj1]
        push_cast
        rfl

/-- Concrete sanity check: `imqParamC1` and `iqParamC1` distinguish nonzero and zero solution
values at $u = -1, u'' = 1$ and $u = 0, u'' = 1$. -/
theorem paramC1_sanity :
    imqParamC1 (-1) 1 = 1 ∧ iqParamC1 (-1) 1 = 1 / 2 ∧
      imqParamC1 0 1 = 0 ∧ iqParamC1 0 1 = 0 := by
  simp [div_neg, neg_div]

end Papers.arxiv_2105_05446

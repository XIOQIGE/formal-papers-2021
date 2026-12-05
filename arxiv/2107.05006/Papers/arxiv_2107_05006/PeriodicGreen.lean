module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Lucía López-Somoza,
   Mouhcine Yousfi, "Green's function related to a n order linear differential equation coupled
   to arbitrary linear non local boundary conditions", arXiv:2107.05006v1,
   https://arxiv.org/abs/2107.05006. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Perturbed First-Order Periodic Green's Function

This module formalizes the explicit Green's functions, reflection symmetry, parameter monotonicity,
boundary integral relation, and complete constant-sign parameter characterizations for the perturbed
first-order periodic boundary value problem
$$u'(t) + M u(t) = \sigma(t), \quad t \in [0, 1], \qquad
  u(0) - u(1) = \delta \int_0^1 u(s)\, ds$$
under standard Lean axioms.

## Main declarations

- `greenHomPeriodic`, `greenHomPeriodicLeftDiag`: right-continuous and left-continuous diagonal
  conventions for the homogeneous periodic Green's function $g_M(t, s)$ ($M \neq 0$).
- `omegaPeriodic`: normalized homogeneous solution $\omega_1(t) = e^{-M t} / (1 - e^{-M})$.
- `greenPeriodic`, `greenPeriodicLeftDiag`: right-continuous and left-continuous diagonal
  conventions for the perturbed periodic Green's function $G(t, s, \delta, M)$ ($M \neq 0$,
  $\delta \neq M$).
- `greenPeriodicZero`, `greenPeriodicZeroLeftDiag`: Green's function for the degenerate eigenvalue
  case $M = 0$ ($\delta \neq 0$).
- `integral_greenHomPeriodic_eq`, `greenHomPeriodic_jump`, `greenPeriodic_jump`: normalization
  integral $\int_0^1 g_M(t, s)\, dt = 1/M$ and diagonal unit jump relations.
- `greenPeriodic_symm_of_ne`, `greenPeriodic_symm_leftDiag`, `greenPeriodicZero_symm_of_ne`,
  `greenPeriodicZero_symm_leftDiag`: reflection symmetries under $(t, s, \delta, M) \mapsto
  (1 - t, 1 - s, -\delta, -M)$.
- `hasDerivAt_greenPeriodic_delta`, `strictMonoOn_greenPeriodic_delta`,
  `greenPeriodic_boundary_diff`: strict monotonicity in $\delta$ away from $\delta = M$ and
  nonlocal boundary identity.
- `greenPeriodic_pos_iff_of_pos`, `greenPeriodicLeftDiag_pos_iff_of_pos`,
  `greenPeriodic_crit_pos_of_pos`, `greenPeriodic_neg_iff_of_pos`,
  `greenPeriodicLeftDiag_neg_iff_of_pos`, `greenPeriodic_crit_neg_of_pos`: exact constant-sign
  regions and critical thresholds for $M > 0$.
- `greenPeriodic_neg_iff_of_neg`, `greenPeriodicLeftDiag_neg_iff_of_neg`,
  `greenPeriodic_crit_neg_of_neg`, `greenPeriodic_pos_iff_of_neg`,
  `greenPeriodicLeftDiag_pos_iff_of_neg`, `greenPeriodic_crit_pos_of_neg`: exact constant-sign
  regions and critical thresholds for $M < 0$.
- `greenPeriodicZero_neg_iff`, `greenPeriodicZero_pos_iff`, `greenPeriodicZeroLeftDiag_pos_iff`,
  `greenPeriodicZero_one`, `greenPeriodicZero_neg_one`: exact sign characterizations for $M = 0$.
- `greenPeriodic_constant_sign_plane`: master characterization of the positive and negative sign
  regions across the entire $(M, \delta)$-plane.
- `not_greenPeriodic_eq_zero_lower_crit_pos`, `greenPeriodic_upper_crit_neg_counterexample`,
  `not_greenPeriodic_eq_zero_crit_of_neg`: concrete counterexamples on $M = 1$, $M = -1$, and
  $M = 0$ documenting the critical-threshold discrepancies in `README.md#formalization-notes`.

## Source correspondence

Formalizes Section 3 of Alberto Cabada, Lucía López-Somoza, and Mouhcine Yousfi,
*Green's function related to a $n$ order linear differential equation coupled to arbitrary linear
non local boundary conditions* (`arXiv:2107.05006v1`), corresponding to equations `\eqref{e-per}`,
`\eqref{16}`, `\eqref{e-gM}`, `\eqref{dadah}`, `\eqref{e-G-per}`, `\eqref{derivada-G-delta}`,
`\eqref{G0-G1}`, the $M = 0$ analysis, and `\label{Fig:reg_signo_cte}`.

## Formalization Notes

In `arXiv:2107.05006v1` Section 3, the constant-sign characterizations contain three statement
discrepancies that are repaired here (with concrete counterexamples in
`not_greenPeriodic_eq_zero_lower_crit_pos`, `greenPeriodic_upper_crit_neg_counterexample`, and
`not_greenPeriodic_eq_zero_crit_of_neg`):
1. **Diagonal convention and lower critical threshold ($\delta = M / (1 - e^M)$ for $M \neq 0$,
   and $\delta = -1$ for $M = 0$)**: the preprint states that at $\delta = M / (1 - e^M)$ the
   Green's function vanishes on $[0, s)$ and is positive on $[s, 1]$. In fact, for the
   right-continuous diagonal convention (`s ≤ t`), $G(t, s, \delta, M) > 0$ on all of $[0, 1]^2$
   (taking value $M e^M / ((e^M - 1)(M - \delta)) > 0$ at $(0, 0)$), so strict positivity on
   $[0, 1]^2$ holds on the half-closed interval $[M / (1 - e^M), M)$. For the left-continuous
   diagonal convention (`s < t`), strict positivity holds on $(M / (1 - e^M), M)$, while at
   $\delta = M / (1 - e^M)$ it vanishes only at $(0, 0)$ and is strictly positive on
   $[0, 1]^2 \setminus \{(0, 0)\}$. Analogously, for $M = 0$ and $\delta = -1$,
   `greenPeriodicZero (-1)` is strictly positive on all of $[0, 1]^2$ (taking value $1$ at
   $(0, 0)$), whereas `greenPeriodicZeroLeftDiag (-1)` vanishes at $(0, 0)$ and is strictly
   positive on $[0, 1]^2 \setminus \{(0, 0)\}$.
2. **Upper critical threshold for $M > 0$**: the preprint misprints the upper endpoint as
   $M e^M / (1 - e^M) < 0$ instead of $M e^M / (e^M - 1) > M$ (as derived immediately before the
   statement), and states that at the critical value $G$ vanishes on $[s, 1]$ and is negative on
   $[0, s)$. In fact, at $\delta = M e^M / (e^M - 1)$, `greenPeriodic` vanishes only at $(1, 1)$
   and is strictly negative on $[0, 1]^2 \setminus \{(1, 1)\}$.
3. **Sign intervals and critical behavior for $M < 0$**: by reflection symmetry, for $M < 0$ the
   strict negativity interval for `greenPeriodic` is $(M, M e^M / (e^M - 1))$ and at
   $\delta = M e^M / (e^M - 1)$ it vanishes only at $(1, 1)$ and is strictly negative on
   $[0, 1]^2 \setminus \{(1, 1)\}$; the strict positivity interval is $[M / (1 - e^M), M)$ for
   `greenPeriodic` and $(M / (1 - e^M), M)$ for `greenPeriodicLeftDiag`, with the critical
   value $\delta = M / (1 - e^M)$ positive everywhere for `greenPeriodic` and vanishing only at
   $(0, 0)$ for `greenPeriodicLeftDiag`.
-/

@[expose] public section

namespace Papers.arxiv_2107_05006

/-! ### Definitions -/

/-- Homogeneous periodic Green's function $g_M(t, s)$ with right-continuous diagonal convention
(`s ≤ t`). -/
noncomputable def greenHomPeriodic (M t s : ℝ) : ℝ :=
  (1 / (1 - Real.exp (-M))) *
    (if s ≤ t then Real.exp (-M * (t - s)) else Real.exp (-M * (t - s + 1)))

/-- Homogeneous periodic Green's function $g_M(t, s)$ with left-continuous diagonal convention
(`s < t`). -/
noncomputable def greenHomPeriodicLeftDiag (M t s : ℝ) : ℝ :=
  (1 / (1 - Real.exp (-M))) *
    (if s < t then Real.exp (-M * (t - s)) else Real.exp (-M * (t - s + 1)))

/-- Normalized homogeneous periodic solution $\omega_1(t) = e^{-M t} / (1 - e^{-M})$. -/
noncomputable def omegaPeriodic (M t : ℝ) : ℝ :=
  Real.exp (-M * t) / (1 - Real.exp (-M))

/-- Perturbed periodic Green's function $G(t, s, \delta, M)$ with right-continuous diagonal
convention (`s ≤ t`). -/
noncomputable def greenPeriodic (δ M t s : ℝ) : ℝ :=
  (δ / (M - δ)) * (Real.exp (-M * t) / (1 - Real.exp (-M))) + greenHomPeriodic M t s

/-- Perturbed periodic Green's function $G(t, s, \delta, M)$ with left-continuous diagonal
convention (`s < t`). -/
noncomputable def greenPeriodicLeftDiag (δ M t s : ℝ) : ℝ :=
  (δ / (M - δ)) * (Real.exp (-M * t) / (1 - Real.exp (-M))) + greenHomPeriodicLeftDiag M t s

/-- Perturbed periodic Green's function $G(t, s, \delta)$ for the degenerate eigenvalue $M = 0$
with right-continuous diagonal convention (`s ≤ t`). -/
noncomputable def greenPeriodicZero (δ t s : ℝ) : ℝ :=
  if s ≤ t then s - 1 / δ else s - 1 / δ - 1

/-- Perturbed periodic Green's function $G(t, s, \delta)$ for the degenerate eigenvalue $M = 0$
with left-continuous diagonal convention (`s < t`). -/
noncomputable def greenPeriodicZeroLeftDiag (δ t s : ℝ) : ℝ :=
  if s < t then s - 1 / δ else s - 1 / δ - 1

/-- Definitional unfolding lemma for `greenHomPeriodic`. -/
theorem greenHomPeriodic_def (M t s : ℝ) :
    greenHomPeriodic M t s =
      (1 / (1 - Real.exp (-M))) *
        (if s ≤ t then Real.exp (-M * (t - s)) else Real.exp (-M * (t - s + 1))) :=
  rfl

/-- Definitional unfolding lemma for `greenHomPeriodicLeftDiag`. -/
theorem greenHomPeriodicLeftDiag_def (M t s : ℝ) :
    greenHomPeriodicLeftDiag M t s =
      (1 / (1 - Real.exp (-M))) *
        (if s < t then Real.exp (-M * (t - s)) else Real.exp (-M * (t - s + 1))) :=
  rfl

/-- Definitional unfolding lemma for `omegaPeriodic`. -/
theorem omegaPeriodic_def (M t : ℝ) :
    omegaPeriodic M t = Real.exp (-M * t) / (1 - Real.exp (-M)) :=
  rfl

/-- Definitional unfolding lemma for `greenPeriodic`. -/
theorem greenPeriodic_def (δ M t s : ℝ) :
    greenPeriodic δ M t s =
      (δ / (M - δ)) * (Real.exp (-M * t) / (1 - Real.exp (-M))) + greenHomPeriodic M t s :=
  rfl

/-- Definitional unfolding lemma for `greenPeriodicLeftDiag`. -/
theorem greenPeriodicLeftDiag_def (δ M t s : ℝ) :
    greenPeriodicLeftDiag δ M t s =
      (δ / (M - δ)) * (Real.exp (-M * t) / (1 - Real.exp (-M))) +
        greenHomPeriodicLeftDiag M t s :=
  rfl

/-- Definitional unfolding lemma for `greenPeriodicZero`. -/
theorem greenPeriodicZero_def (δ t s : ℝ) :
    greenPeriodicZero δ t s = if s ≤ t then s - 1 / δ else s - 1 / δ - 1 :=
  rfl

/-- Definitional unfolding lemma for `greenPeriodicZeroLeftDiag`. -/
theorem greenPeriodicZeroLeftDiag_def (δ t s : ℝ) :
    greenPeriodicZeroLeftDiag δ t s = if s < t then s - 1 / δ else s - 1 / δ - 1 :=
  rfl

/-! ### Private Algebraic Helpers -/

private lemma ite_le_of_le {a b x y : ℝ} (h : a ≤ b) : (if a ≤ b then x else y) = x := by
  split_ifs
  rfl

private lemma ite_le_of_lt {a b x y : ℝ} (h : b < a) : (if a ≤ b then x else y) = y := by
  split_ifs with h'
  · exact absurd h (not_lt.mpr h')
  · rfl

private lemma ite_lt_of_lt {a b x y : ℝ} (h : a < b) : (if a < b then x else y) = x := by
  split_ifs
  rfl

private lemma ite_lt_of_le {a b x y : ℝ} (h : b ≤ a) : (if a < b then x else y) = y := by
  split_ifs with h'
  · exact absurd h (not_le.mpr h')
  · rfl

private lemma exp_sub_one_ne_zero {M : ℝ} (hM : M ≠ 0) : Real.exp M - 1 ≠ 0 := by
  intro h
  have h1 : Real.exp M = 1 := sub_eq_zero.mp h
  rw [Real.exp_eq_one_iff] at h1
  exact hM h1

private lemma one_sub_exp_neg_ne_zero {M : ℝ} (hM : M ≠ 0) : 1 - Real.exp (-M) ≠ 0 := by
  intro h
  have h1 : Real.exp (-M) = 1 := by linarith
  rw [Real.exp_eq_one_iff] at h1
  exact hM (neg_eq_zero.mp h1)

private lemma hasDerivAt_const_mul_exp_neg_mul_sub {c M a : ℝ} (hM : M ≠ 0) (t : ℝ) :
    HasDerivAt (fun x ↦ c * ((-1 / M) * Real.exp (-M * (x - a))))
      (c * Real.exp (-M * (t - a))) t := by
  have h1 : HasDerivAt (fun x ↦ -M * (x - a)) (-M) t := by
    simpa using ((hasDerivAt_id t).sub_const a).const_mul (-M)
  have h2 := (Real.hasDerivAt_exp (-M * (t - a))).comp t h1
  change HasDerivAt (fun x ↦ Real.exp (-M * (x - a))) (Real.exp (-M * (t - a)) * -M) t at h2
  have h3 := (h2.const_mul (-1 / M)).const_mul c
  have hval : c * ((-1 / M) * (Real.exp (-M * (t - a)) * -M)) = c * Real.exp (-M * (t - a)) := by
    field_simp
  exact hval ▸ h3

/-! ### Basic and Integral Identities -/

/-- For $t \ge 0$, $\omega_1(t)$ coincides with $g_M(t, 0)$. -/
theorem omegaPeriodic_eq_greenHomPeriodic_zero (M : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    omegaPeriodic M t = greenHomPeriodic M t 0 := by
  rw [omegaPeriodic_def, greenHomPeriodic_def, ite_le_of_le ht]
  ring_nf

/-- For $M > 0$, the homogeneous periodic Green's function is everywhere strictly positive. -/
theorem greenHomPeriodic_pos {M : ℝ} (hM : 0 < M) (t s : ℝ) :
    0 < greenHomPeriodic M t s := by
  rw [greenHomPeriodic_def]
  have hexp : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine mul_pos (one_div_pos.mpr (by linarith)) ?_
  split_ifs <;> exact Real.exp_pos _

/-- For $M < 0$, the homogeneous periodic Green's function is everywhere strictly negative. -/
theorem greenHomPeriodic_neg {M : ℝ} (hM : M < 0) (t s : ℝ) :
    greenHomPeriodic M t s < 0 := by
  rw [greenHomPeriodic_def]
  have hexp : 1 < Real.exp (-M) := Real.one_lt_exp_iff.mpr (by linarith)
  refine mul_neg_of_neg_of_pos (one_div_neg.mpr (by linarith)) ?_
  split_ifs <;> exact Real.exp_pos _

/-- Normalization integral $\int_0^1 g_M(t, s)\, dt = 1 / M$ for $M \neq 0$ and $s \in [0, 1]$. -/
theorem integral_greenHomPeriodic_eq {M s : ℝ} (hM : M ≠ 0) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, greenHomPeriodic M t s) = 1 / M := by
  set c : ℝ := 1 / (1 - Real.exp (-M))
  set f1 : ℝ → ℝ := fun t ↦ c * Real.exp (-M * (t - s + 1))
  set f2 : ℝ → ℝ := fun t ↦ c * Real.exp (-M * (t - s))
  have hf1_cont : Continuous f1 := by fun_prop
  have hf2_cont : Continuous f2 := by fun_prop
  have heq1 : Set.EqOn (fun t ↦ greenHomPeriodic M t s) f1 (Set.uIoo 0 s) := by
    intro t ht
    rw [Set.uIoo_of_le hs.1] at ht
    simp only [greenHomPeriodic_def, ite_le_of_lt ht.2, f1, c]
  have heq2 : Set.EqOn (fun t ↦ greenHomPeriodic M t s) f2 (Set.uIoo s 1) := by
    intro t ht
    rw [Set.uIoo_of_le hs.2] at ht
    simp only [greenHomPeriodic_def, ite_le_of_le ht.1.le, f2, c]
  have hint1 : IntervalIntegrable (fun t ↦ greenHomPeriodic M t s) MeasureTheory.volume 0 s :=
    (intervalIntegrable_congr_uIoo heq1).mpr (hf1_cont.intervalIntegrable 0 s)
  have hint2 : IntervalIntegrable (fun t ↦ greenHomPeriodic M t s) MeasureTheory.volume s 1 :=
    (intervalIntegrable_congr_uIoo heq2).mpr (hf2_cont.intervalIntegrable s 1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  rw [intervalIntegral.integral_congr_uIoo heq1, intervalIntegral.integral_congr_uIoo heq2]
  have hI1 : (∫ t in (0 : ℝ)..s, f1 t) =
      c * ((-1 / M) * Real.exp (-M * (s - (s - 1)))) -
        c * ((-1 / M) * Real.exp (-M * (0 - (s - 1)))) := by
    have hcongr : Set.EqOn f1 (fun t ↦ c * Real.exp (-M * (t - (s - 1)))) (Set.uIcc 0 s) := by
      intro t _
      dsimp only [f1]
      ring_nf
    rw [intervalIntegral.integral_congr hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_const_mul_exp_neg_mul_sub hM t)
      ((by fun_prop : Continuous fun t ↦ c * Real.exp (-M * (t - (s - 1)))).intervalIntegrable 0 s)
  have hI2 : (∫ t in s..1, f2 t) =
      c * ((-1 / M) * Real.exp (-M * (1 - s))) -
        c * ((-1 / M) * Real.exp (-M * (s - s))) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_const_mul_exp_neg_mul_sub hM t)
      (hf2_cont.intervalIntegrable s 1)
  rw [hI1, hI2]
  have hexpM : 1 - Real.exp (-M) ≠ 0 := one_sub_exp_neg_ne_zero hM
  have hsimp1 : -M * (s - (s - 1)) = -M := by ring
  have hsimp2 : -M * (0 - (s - 1)) = -M * (1 - s) := by ring
  have hsimp3 : -M * (s - s) = 0 := by ring
  rw [hsimp1, hsimp2, hsimp3, Real.exp_zero]
  simp only [c]
  field_simp
  ring

/-- Unit upward diagonal jump of the homogeneous periodic Green's function for $M \neq 0$. -/
theorem greenHomPeriodic_jump {M : ℝ} (hM : M ≠ 0) (s : ℝ) :
    greenHomPeriodic M s s - greenHomPeriodicLeftDiag M s s = 1 := by
  rw [greenHomPeriodic_def, greenHomPeriodicLeftDiag_def, ite_le_of_le le_rfl,
    ite_lt_of_le le_rfl]
  have hexpM : 1 - Real.exp (-M) ≠ 0 := one_sub_exp_neg_ne_zero hM
  have ha : -M * (s - s) = 0 := by ring
  have hb : -M * (s - s + 1) = -M := by ring
  rw [ha, hb, Real.exp_zero]
  field_simp

/-- Unit upward diagonal jump of the perturbed periodic Green's function for $M \neq 0$ and
$\delta \neq M$. -/
theorem greenPeriodic_jump {δ M : ℝ} (hM : M ≠ 0) (hδM : δ ≠ M) (s : ℝ) :
    greenPeriodic δ M s s - greenPeriodicLeftDiag δ M s s = 1 := by
  rw [greenPeriodic_def, greenPeriodicLeftDiag_def, greenHomPeriodic_def,
    greenHomPeriodicLeftDiag_def, ite_le_of_le le_rfl, ite_lt_of_le le_rfl]
  have hsub : M - δ ≠ 0 := sub_ne_zero.mpr hδM.symm
  have hexpM : 1 - Real.exp (-M) ≠ 0 := one_sub_exp_neg_ne_zero hM
  have ha : -M * (s - s) = 0 := by ring
  have hb : -M * (s - s + 1) = -M := by ring
  rw [ha, hb, Real.exp_zero]
  field_simp
  ring

/-! ### Reflection Symmetries -/

/-- Reflection symmetry $G(t, s, \delta, M) = -G_{\mathrm{LD}}(1 - t, 1 - s, -\delta, -M)$
for all $\delta, M, t, s \in \mathbb{R}$. -/
theorem greenPeriodic_symm_leftDiag (δ M t s : ℝ) :
    greenPeriodic δ M t s = -greenPeriodicLeftDiag (-δ) (-M) (1 - t) (1 - s) := by
  rw [greenPeriodic_def, greenPeriodicLeftDiag_def, greenHomPeriodic_def,
    greenHomPeriodicLeftDiag_def]
  by_cases hst : s ≤ t
  · have hnot : 1 - t ≤ 1 - s := by linarith
    rw [ite_le_of_le hst, ite_lt_of_le hnot]
    have e1 : -M * t = -(M * t) := by ring
    have e2 : -M * (t - s) = -(M * (t - s)) := by ring
    have h2 : -(-M) * (1 - t) = M - M * t := by ring
    have h3 : -(-M) * (1 - t - (1 - s) + 1) = M - M * (t - s) := by ring
    have h1 : -(-M) = M := neg_neg M
    rw [e1, e2, h2, h3, h1, Real.exp_sub, Real.exp_sub, Real.exp_neg, Real.exp_neg, Real.exp_neg]
    by_cases hM1 : Real.exp M = 1
    · simp [hM1]
    · have hM0 : Real.exp M ≠ 0 := Real.exp_ne_zero M
      have hM1' : 1 - Real.exp M ≠ 0 := sub_ne_zero.mpr (Ne.symm hM1)
      have hM1'' : 1 - (Real.exp M)⁻¹ ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr hM1))
      by_cases hδM : M - δ = 0
      · have hδM' : -M - -δ = 0 := by linarith
        simp [hδM, hδM']
        field_simp
        ring
      · have hδM' : -M - -δ ≠ 0 := by intro h; exact hδM (by linarith)
        field_simp
        ring
  · have hts : t < s := lt_of_not_ge hst
    have hyes : 1 - s < 1 - t := by linarith
    rw [ite_le_of_lt hts, ite_lt_of_lt hyes]
    have e1 : -M * t = -(M * t) := by ring
    have e2 : -M * (t - s + 1) = -(M * (t - s + 1)) := by ring
    have h2 : -(-M) * (1 - t) = M - M * t := by ring
    have h3 : -(-M) * (1 - t - (1 - s)) = M - M * (t - s + 1) := by ring
    have h1 : -(-M) = M := neg_neg M
    rw [e1, e2, h2, h3, h1, Real.exp_sub, Real.exp_sub, Real.exp_neg, Real.exp_neg, Real.exp_neg]
    by_cases hM1 : Real.exp M = 1
    · simp [hM1]
    · have hM0 : Real.exp M ≠ 0 := Real.exp_ne_zero M
      have hM1' : 1 - Real.exp M ≠ 0 := sub_ne_zero.mpr (Ne.symm hM1)
      have hM1'' : 1 - (Real.exp M)⁻¹ ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr hM1))
      by_cases hδM : M - δ = 0
      · have hδM' : -M - -δ = 0 := by linarith
        simp [hδM, hδM']
        field_simp
        ring
      · have hδM' : -M - -δ ≠ 0 := by intro h; exact hδM (by linarith)
        field_simp
        ring

private lemma greenPeriodicLeftDiag_symm (δ M t s : ℝ) :
    greenPeriodicLeftDiag δ M t s = -greenPeriodic (-δ) (-M) (1 - t) (1 - s) := by
  have h := greenPeriodic_symm_leftDiag (-δ) (-M) (1 - t) (1 - s)
  simp only [neg_neg, sub_sub_cancel] at h
  linarith

/-- Reflection symmetry $G(t, s, \delta, M) = -G(1 - t, 1 - s, -\delta, -M)$ off the diagonal
($t \neq s$). -/
theorem greenPeriodic_symm_of_ne (δ M : ℝ) {t s : ℝ} (h : t ≠ s) :
    greenPeriodic δ M t s = -greenPeriodic (-δ) (-M) (1 - t) (1 - s) := by
  rw [greenPeriodic_symm_leftDiag]
  congr 1
  rw [greenPeriodicLeftDiag_def, greenPeriodic_def, greenHomPeriodicLeftDiag_def,
    greenHomPeriodic_def]
  have hne : 1 - t ≠ 1 - s := fun h1 ↦ h (by linarith)
  have hiff : (1 - s < 1 - t) ↔ (1 - s ≤ 1 - t) := lt_iff_le_and_ne.trans
    (and_iff_left (Ne.symm hne))
  simp only [hiff]

/-- Reflection symmetry $G(t, s, \delta) = -G_{\mathrm{LD}}(1 - t, 1 - s, -\delta)$
for $M = 0$ and all $\delta, t, s \in \mathbb{R}$. -/
theorem greenPeriodicZero_symm_leftDiag (δ t s : ℝ) :
    greenPeriodicZero δ t s = -greenPeriodicZeroLeftDiag (-δ) (1 - t) (1 - s) := by
  rw [greenPeriodicZero_def, greenPeriodicZeroLeftDiag_def]
  have hinv : (1 : ℝ) / (-δ) = -(1 / δ) := div_neg (1 : ℝ)
  by_cases hst : s ≤ t
  · have hle : 1 - t ≤ 1 - s := by linarith
    rw [ite_le_of_le hst, ite_lt_of_le hle, hinv]
    ring
  · have hts : t < s := lt_of_not_ge hst
    have hlt : 1 - s < 1 - t := by linarith
    rw [ite_le_of_lt hts, ite_lt_of_lt hlt, hinv]
    ring

/-- Reflection symmetry for $M = 0$ off the diagonal ($t \neq s$):
$G(t, s, \delta) = -G(1 - t, 1 - s, -\delta)$. -/
theorem greenPeriodicZero_symm_of_ne (δ : ℝ) {t s : ℝ} (h : t ≠ s) :
    greenPeriodicZero δ t s = -greenPeriodicZero (-δ) (1 - t) (1 - s) := by
  rw [greenPeriodicZero_symm_leftDiag]
  congr 1
  rw [greenPeriodicZeroLeftDiag_def, greenPeriodicZero_def]
  have hne : 1 - t ≠ 1 - s := fun h1 ↦ h (by linarith)
  have hiff : (1 - s < 1 - t) ↔ (1 - s ≤ 1 - t) := lt_iff_le_and_ne.trans
    (and_iff_left (Ne.symm hne))
  simp only [hiff]

/-! ### Parameter Derivative, Monotonicity, and Boundary Relation -/

/-- Derivative of $\delta \mapsto G(t, s, \delta, M)$ for $M \neq 0$ and $\delta \neq M$. -/
theorem hasDerivAt_greenPeriodic_delta {δ M : ℝ} (hM : M ≠ 0) (hδM : δ ≠ M) (t s : ℝ) :
    HasDerivAt (fun d ↦ greenPeriodic d M t s)
      ((M / (M - δ) ^ 2) * (Real.exp (-M * t) / (1 - Real.exp (-M)))) δ := by
  have hsub : M - δ ≠ 0 := sub_ne_zero.mpr hδM.symm
  have hexpM : 1 - Real.exp (-M) ≠ 0 := one_sub_exp_neg_ne_zero hM
  have hden_ne : (M - δ) * (1 - Real.exp (-M)) ≠ 0 := mul_ne_zero hsub hexpM
  have hnum : HasDerivAt (fun d : ℝ ↦ d * Real.exp (-M * t)) (1 * Real.exp (-M * t)) δ :=
    (hasDerivAt_id δ).mul_const (Real.exp (-M * t))
  have hden : HasDerivAt (fun d : ℝ ↦ (M - d) * (1 - Real.exp (-M)))
      (-1 * (1 - Real.exp (-M))) δ :=
    ((hasDerivAt_id δ).const_sub M).mul_const (1 - Real.exp (-M))
  have hquot := hnum.mul (hden.inv hden_ne)
  have hfn : (fun d : ℝ ↦ d * Real.exp (-M * t)) * (fun d : ℝ ↦ (M - d) * (1 - Real.exp (-M)))⁻¹ =
      fun d : ℝ ↦ (d / (M - d)) * (Real.exp (-M * t) / (1 - Real.exp (-M))) := by
    ext d
    simp only [Pi.mul_apply, Pi.inv_apply, mul_inv]
    ring
  have hval : (1 * ((fun d : ℝ ↦ (M - d) * (1 - Real.exp (-M)))⁻¹) δ * Real.exp (-M * t) +
      δ * Real.exp (-M * t) * (-(-1 * (1 - Real.exp (-M))) /
        ((M - δ) * (1 - Real.exp (-M))) ^ 2)) =
      (M / (M - δ) ^ 2) * (Real.exp (-M * t) / (1 - Real.exp (-M))) := by
    simp only [Pi.inv_apply]
    field_simp
    ring
  have hquot' : HasDerivAt (fun d : ℝ ↦ (d / (M - d)) * (Real.exp (-M * t) / (1 - Real.exp (-M))))
      ((M / (M - δ) ^ 2) * (Real.exp (-M * t) / (1 - Real.exp (-M)))) δ := by
    rw [← hfn, ← hval]
    convert hquot using 2
    ring
  simpa [greenPeriodic_def] using hquot'.add_const (greenHomPeriodic M t s)

/-- Strict monotonicity of $\delta \mapsto G(t, s, \delta, M)$ on any convex set not containing
$M$ when $M > 0$. -/
theorem strictMonoOn_greenPeriodic_delta {M : ℝ} (hM : 0 < M) {S : Set ℝ}
    (hconv : Convex ℝ S) (hMS : M ∉ S) (t s : ℝ) :
    StrictMonoOn (fun d ↦ greenPeriodic d M t s) S := by
  have hderiv : ∀ d ∈ S, HasDerivAt (fun x ↦ greenPeriodic x M t s)
      ((M / (M - d) ^ 2) * (Real.exp (-M * t) / (1 - Real.exp (-M)))) d :=
    fun d hd ↦ hasDerivAt_greenPeriodic_delta hM.ne' (fun h ↦ hMS (h ▸ hd)) t s
  refine strictMonoOn_of_hasDerivWithinAt_pos hconv
    (fun d hd ↦ (hderiv d hd).continuousAt.continuousWithinAt)
    (fun d hd ↦ (hderiv d (interior_subset hd)).hasDerivWithinAt) ?_
  intro d hd
  have hdM : d ≠ M := fun h ↦ hMS (h ▸ interior_subset hd)
  have hsq : 0 < (M - d) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hdM.symm)
  have hexp : 0 < 1 - Real.exp (-M) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  exact mul_pos (div_pos hM hsq) (div_pos (Real.exp_pos _) hexp)

/-- Boundary difference relation
$G(0, s, \delta, M) - G(1, s, \delta, M) = \delta \int_0^1 G(t, s, \delta, M)\, dt$
for $M \neq 0$, $\delta \neq M$, and $s \in (0, 1)$. -/
theorem greenPeriodic_boundary_diff {δ M s : ℝ} (hM : M ≠ 0) (hδM : δ ≠ M)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    greenPeriodic δ M 0 s - greenPeriodic δ M 1 s =
      δ * ∫ t in (0 : ℝ)..1, greenPeriodic δ M t s := by
  have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hs
  have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set c : ℝ := δ / (M - δ)
  have heq : Set.EqOn (fun t ↦ c * (Real.exp (-M * t) / (1 - Real.exp (-M))))
      (fun t ↦ c * greenHomPeriodic M t 0) (Set.uIoo 0 1) := by
    intro t ht
    rw [Set.uIoo_of_le zero_le_one] at ht
    simp only [← omegaPeriodic_def, omegaPeriodic_eq_greenHomPeriodic_zero M ht.1.le]
  have hint1 : IntervalIntegrable
      (fun t ↦ c * (Real.exp (-M * t) / (1 - Real.exp (-M)))) MeasureTheory.volume 0 1 := by
    have hcont : Continuous (fun t ↦ c * (Real.exp (-M * t) / (1 - Real.exp (-M)))) := by fun_prop
    exact hcont.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t ↦ greenHomPeriodic M t s) MeasureTheory.volume 0 1 := by
    have h1 : IntervalIntegrable (fun t ↦ greenHomPeriodic M t s) MeasureTheory.volume 0 s :=
      (intervalIntegrable_congr_uIoo (fun t ht ↦ by
        rw [Set.uIoo_of_le hs.1.le] at ht
        simp only [greenHomPeriodic_def, ite_le_of_lt ht.2])).mpr
        ((by fun_prop : Continuous fun t ↦
          (1 / (1 - Real.exp (-M))) * Real.exp (-M * (t - s + 1))).intervalIntegrable 0 s)
    have h2 : IntervalIntegrable (fun t ↦ greenHomPeriodic M t s) MeasureTheory.volume s 1 :=
      (intervalIntegrable_congr_uIoo (fun t ht ↦ by
        rw [Set.uIoo_of_le hs.2.le] at ht
        simp only [greenHomPeriodic_def, ite_le_of_le ht.1.le])).mpr
        ((by fun_prop : Continuous fun t ↦
          (1 / (1 - Real.exp (-M))) * Real.exp (-M * (t - s))).intervalIntegrable s 1)
    exact h1.trans h2
  have hInt : (∫ t in (0 : ℝ)..1, greenPeriodic δ M t s) =
      c * (1 / M) + (1 / M) := by
    simp only [greenPeriodic_def]
    rw [intervalIntegral.integral_add hint1 hint2]
    rw [intervalIntegral.integral_congr_uIoo heq, intervalIntegral.integral_const_mul]
    rw [integral_greenHomPeriodic_eq hM h0Icc, integral_greenHomPeriodic_eq hM hsIcc]
  rw [hInt, greenPeriodic_def, greenPeriodic_def, greenHomPeriodic_def, greenHomPeriodic_def]
  rw [ite_le_of_lt hs.1, ite_le_of_le hs.2.le]
  have hsub : M - δ ≠ 0 := sub_ne_zero.mpr hδM.symm
  have hexpM : 1 - Real.exp (-M) ≠ 0 := one_sub_exp_neg_ne_zero hM
  have h0s : -M * (0 - s + 1) = -M * (1 - s) := by ring
  rw [mul_zero, Real.exp_zero, h0s]
  simp only [c]
  field_simp
  ring

/-! ### Factored Forms for Sign Analysis -/

private lemma greenPeriodic_eq_of_le {δ M t s : ℝ} (hM : M ≠ 0) (hδM : δ ≠ M) (hst : s ≤ t) :
    greenPeriodic δ M t s =
      (Real.exp (M * (1 - t)) / ((Real.exp M - 1) * (M - δ))) *
        (δ + (M - δ) * Real.exp (M * s)) := by
  rw [greenPeriodic_def, greenHomPeriodic_def, ite_le_of_le hst]
  have h1 : Real.exp M - 1 ≠ 0 := exp_sub_one_ne_zero hM
  have h2 : M - δ ≠ 0 := sub_ne_zero.mpr hδM.symm
  have h3 : 1 - Real.exp (-M) ≠ 0 := one_sub_exp_neg_ne_zero hM
  have h4 : Real.exp (M * t) ≠ 0 := Real.exp_ne_zero _
  have h5 : Real.exp M ≠ 0 := Real.exp_ne_zero _
  have e1 : -M * t = -(M * t) := by ring
  have e2 : -M * (t - s) = M * s - M * t := by ring
  have e3 : M * (1 - t) = M - M * t := by ring
  rw [e1, e2, e3, Real.exp_neg, Real.exp_neg, Real.exp_sub, Real.exp_sub]
  field_simp

private lemma greenPeriodic_eq_of_lt {δ M t s : ℝ} (hM : M ≠ 0) (hδM : δ ≠ M) (hts : t < s) :
    greenPeriodic δ M t s =
      (Real.exp (-M * t) / ((Real.exp M - 1) * (M - δ))) *
        (δ * Real.exp M + (M - δ) * Real.exp (M * s)) := by
  rw [greenPeriodic_def, greenHomPeriodic_def, ite_le_of_lt hts]
  have h1 : Real.exp M - 1 ≠ 0 := exp_sub_one_ne_zero hM
  have h2 : M - δ ≠ 0 := sub_ne_zero.mpr hδM.symm
  have h3 : 1 - Real.exp (-M) ≠ 0 := one_sub_exp_neg_ne_zero hM
  have h4 : Real.exp M ≠ 0 := Real.exp_ne_zero _
  have e1 : -M * (t - s + 1) = -M * t + M * s - M := by ring
  rw [e1, Real.exp_sub, Real.exp_add, Real.exp_neg]
  field_simp

private lemma greenPeriodicLeftDiag_eq_of_lt {δ M t s : ℝ} (hM : M ≠ 0) (hδM : δ ≠ M)
    (hst : s < t) :
    greenPeriodicLeftDiag δ M t s =
      (Real.exp (M * (1 - t)) / ((Real.exp M - 1) * (M - δ))) *
        (δ + (M - δ) * Real.exp (M * s)) := by
  have h1 := greenPeriodic_eq_of_le hM hδM hst.le
  rw [greenPeriodic_def, greenHomPeriodic_def, ite_le_of_le hst.le] at h1
  rw [greenPeriodicLeftDiag_def, greenHomPeriodicLeftDiag_def, ite_lt_of_lt hst]
  exact h1

private lemma greenPeriodicLeftDiag_eq_of_le {δ M t s : ℝ} (hM : M ≠ 0) (hδM : δ ≠ M)
    (hts : t ≤ s) :
    greenPeriodicLeftDiag δ M t s =
      (Real.exp (-M * t) / ((Real.exp M - 1) * (M - δ))) *
        (δ * Real.exp M + (M - δ) * Real.exp (M * s)) := by
  rw [greenPeriodicLeftDiag_def, greenHomPeriodicLeftDiag_def, ite_lt_of_le hts]
  have h1 : Real.exp M - 1 ≠ 0 := exp_sub_one_ne_zero hM
  have h2 : M - δ ≠ 0 := sub_ne_zero.mpr hδM.symm
  have h3 : 1 - Real.exp (-M) ≠ 0 := one_sub_exp_neg_ne_zero hM
  have h4 : Real.exp M ≠ 0 := Real.exp_ne_zero _
  have e1 : -M * (t - s + 1) = -M * t + M * s - M := by ring
  rw [e1, Real.exp_sub, Real.exp_add, Real.exp_neg]
  field_simp

/-! ### Exact Sign Characterizations for `M > 0` -/

private lemma lt_of_greenPeriodic_pos_at_corner {δ M : ℝ} (hM : 0 < M) (hδM : δ ≠ M)
    (h01 : 0 < greenPeriodic δ M 0 1) : δ < M := by
  rw [greenPeriodic_eq_of_lt hM.ne' hδM zero_lt_one, mul_zero, mul_one, Real.exp_zero] at h01
  have hexp : 0 < Real.exp M - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hM)
  have hnum : δ * Real.exp M + (M - δ) * Real.exp M = M * Real.exp M := by ring
  rw [hnum] at h01
  by_contra hge
  have hlt : M - δ < 0 := sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hge) hδM.symm)
  have hden : (Real.exp M - 1) * (M - δ) < 0 := mul_neg_of_pos_of_neg hexp hlt
  have hneg : 1 / ((Real.exp M - 1) * (M - δ)) * (M * Real.exp M) < 0 :=
    mul_neg_of_neg_of_pos (one_div_neg.mpr hden) (mul_pos hM (Real.exp_pos M))
  linarith

private lemma greenPeriodic_pos_of_le_of_pos {δ M : ℝ} (hM : 0 < M) (hδM : δ < M)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : 0 < greenPeriodic δ M t s := by
  rw [greenPeriodic_eq_of_le hM.ne' hδM.ne hst]
  have hexp : 0 < Real.exp M - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hM)
  have hden : 0 < (Real.exp M - 1) * (M - δ) := mul_pos hexp (sub_pos.mpr hδM)
  have hes : 1 ≤ Real.exp (M * s) := Real.one_le_exp (mul_nonneg hM.le hs)
  have hnum : 0 < δ + (M - δ) * Real.exp (M * s) := by nlinarith
  exact mul_pos (div_pos (Real.exp_pos _) hden) hnum

private lemma greenPeriodic_crit_pos_aux {δ M : ℝ} (hM : 0 < M)
    (hlow : M / (1 - Real.exp M) ≤ δ) (hhigh : δ < M) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodic δ M t s) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (t, s) ≠ (0, 0) → 0 < greenPeriodicLeftDiag δ M t s) := by
  have hexp1 : Real.exp M - 1 > 0 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hM)
  have hden : 0 < (Real.exp M - 1) * (M - δ) := mul_pos hexp1 (sub_pos.mpr hhigh)
  have hcrit : 0 ≤ δ * Real.exp M + (M - δ) := by
    have h1 : 1 - Real.exp M < 0 := by linarith
    have h2 : δ * (1 - Real.exp M) ≤ M := (div_le_iff_of_neg h1).mp hlow
    linarith
  refine ⟨fun t ht s hs ↦ ?_, fun t ht s hs hne ↦ ?_⟩
  · by_cases hst : s ≤ t
    · exact greenPeriodic_pos_of_le_of_pos hM hhigh hs.1 hst
    · have hts : t < s := lt_of_not_ge hst
      have hspos : 0 < s := lt_of_le_of_lt ht.1 hts
      rw [greenPeriodic_eq_of_lt hM.ne' hhigh.ne hts]
      have hes : 1 < Real.exp (M * s) := Real.one_lt_exp_iff.mpr (mul_pos hM hspos)
      have hnum : 0 < δ * Real.exp M + (M - δ) * Real.exp (M * s) := by nlinarith
      exact mul_pos (div_pos (Real.exp_pos _) hden) hnum
  · by_cases hst : s < t
    · have h1 := greenPeriodic_pos_of_le_of_pos hM hhigh hs.1 hst.le
      rw [greenPeriodic_eq_of_le hM.ne' hhigh.ne hst.le] at h1
      rwa [greenPeriodicLeftDiag_eq_of_lt hM.ne' hhigh.ne hst]
    · have hts : t ≤ s := not_lt.mp hst
      have hspos : 0 < s := by
        by_contra hle
        have hs0 : s = 0 := le_antisymm (not_lt.mp hle) hs.1
        have ht0 : t = 0 := le_antisymm (hts.trans hs0.le) ht.1
        exact hne (Prod.ext ht0 hs0)
      rw [greenPeriodicLeftDiag_eq_of_le hM.ne' hhigh.ne hts]
      have hes : 1 < Real.exp (M * s) := Real.one_lt_exp_iff.mpr (mul_pos hM hspos)
      have hnum : 0 < δ * Real.exp M + (M - δ) * Real.exp (M * s) := by nlinarith
      exact mul_pos (div_pos (Real.exp_pos _) hden) hnum

/-- Exact positivity characterization for `greenPeriodic` when $M > 0$ and $\delta \neq M$:
$G(t, s, \delta, M) > 0$ on $[0, 1]^2$ if and only if $M / (1 - e^M) \le \delta < M$. -/
theorem greenPeriodic_pos_iff_of_pos {δ M : ℝ} (hM : 0 < M) (hδM : δ ≠ M) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodic δ M t s) ↔
      M / (1 - Real.exp M) ≤ δ ∧ δ < M := by
  constructor
  · intro hpos
    have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hhigh : δ < M := lt_of_greenPeriodic_pos_at_corner hM hδM (hpos 0 h01 1 h11)
    refine ⟨?_, hhigh⟩
    by_contra hlow
    have hlt : δ < M / (1 - Real.exp M) := not_le.mp hlow
    have hexp1 : 1 - Real.exp M < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr hM)
    have hcrit : δ * Real.exp M + (M - δ) < 0 := by
      have h1 : M < δ * (1 - Real.exp M) := (lt_div_iff_of_neg hexp1).mp hlt
      linarith
    have hMD : 0 < M - δ := sub_pos.mpr hhigh
    have hratio : 1 < -δ * Real.exp M / (M - δ) := by
      rw [one_lt_div hMD]
      linarith
    set s0 : ℝ := min 1 (Real.log (-δ * Real.exp M / (M - δ)) / M)
    have hs0_pos : 0 < s0 :=
      lt_min zero_lt_one (div_pos (Real.log_pos hratio) hM)
    have hs0_le1 : s0 ≤ 1 := min_le_left _ _
    have hs0_Icc : s0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0_pos.le, hs0_le1⟩
    have hG := hpos 0 h01 s0 hs0_Icc
    rw [greenPeriodic_eq_of_lt hM.ne' hδM hs0_pos, mul_zero, Real.exp_zero] at hG
    have hMs : M * s0 ≤ Real.log (-δ * Real.exp M / (M - δ)) := by
      have hle : s0 ≤ Real.log (-δ * Real.exp M / (M - δ)) / M := min_le_right _ _
      calc
        M * s0 ≤ M * (Real.log (-δ * Real.exp M / (M - δ)) / M) :=
          mul_le_mul_of_nonneg_left hle hM.le
        _ = Real.log (-δ * Real.exp M / (M - δ)) := mul_div_cancel₀ _ hM.ne'
    have hexp_le : Real.exp (M * s0) ≤ -δ * Real.exp M / (M - δ) :=
      calc
        Real.exp (M * s0) ≤ Real.exp (Real.log (-δ * Real.exp M / (M - δ))) :=
          Real.exp_le_exp.mpr hMs
        _ = -δ * Real.exp M / (M - δ) := Real.exp_log (by positivity)
    have hnum_le : δ * Real.exp M + (M - δ) * Real.exp (M * s0) ≤ 0 := by
      have h1 : (M - δ) * Real.exp (M * s0) ≤ -δ * Real.exp M :=
        (le_div_iff₀' hMD).mp hexp_le
      linarith
    have hden_pos : 0 < (Real.exp M - 1) * (M - δ) := mul_pos (by linarith) hMD
    have hG_le : 1 / ((Real.exp M - 1) * (M - δ)) *
        (δ * Real.exp M + (M - δ) * Real.exp (M * s0)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hden_pos.le) hnum_le
    linarith
  · rintro ⟨hlow, hhigh⟩
    exact (greenPeriodic_crit_pos_aux hM hlow hhigh).1

/-- Exact positivity characterization for `greenPeriodicLeftDiag` when $M > 0$ and
$\delta \neq M$: $G_{\mathrm{LD}}(t, s, \delta, M) > 0$ on $[0, 1]^2$ if and only if
$M / (1 - e^M) < \delta < M$. -/
theorem greenPeriodicLeftDiag_pos_iff_of_pos {δ M : ℝ} (hM : 0 < M) (hδM : δ ≠ M) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodicLeftDiag δ M t s) ↔
      M / (1 - Real.exp M) < δ ∧ δ < M := by
  have hexp1 : Real.exp M - 1 > 0 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hM)
  constructor
  · intro hpos
    have h00 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hG01 : 0 < greenPeriodic δ M 0 1 := by
      have h := hpos 0 h00 1 h11
      rw [greenPeriodicLeftDiag_eq_of_le hM.ne' hδM zero_le_one] at h
      rwa [greenPeriodic_eq_of_lt hM.ne' hδM zero_lt_one]
    have hhigh : δ < M := lt_of_greenPeriodic_pos_at_corner hM hδM hG01
    refine ⟨?_, hhigh⟩
    have h00' := hpos 0 h00 0 h00
    rw [greenPeriodicLeftDiag_eq_of_le hM.ne' hδM le_rfl] at h00'
    simp only [mul_zero, Real.exp_zero, mul_one] at h00'
    have hden : 0 < (Real.exp M - 1) * (M - δ) := mul_pos hexp1 (sub_pos.mpr hhigh)
    have hnum : 0 < δ * Real.exp M + (M - δ) := by
      by_contra hle
      have hnonpos : 1 / ((Real.exp M - 1) * (M - δ)) * (δ * Real.exp M + (M - δ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hden.le) (not_lt.mp hle)
      linarith
    have h1 : 1 - Real.exp M < 0 := by linarith
    exact (div_lt_iff_of_neg h1).mpr (by linarith)
  · rintro ⟨hlow, hhigh⟩
    have hden : 0 < (Real.exp M - 1) * (M - δ) := mul_pos hexp1 (sub_pos.mpr hhigh)
    intro t ht s hs
    by_cases hne : (t, s) = (0, 0)
    · rcases Prod.mk.inj hne with ⟨rfl, rfl⟩
      rw [greenPeriodicLeftDiag_eq_of_le hM.ne' hhigh.ne le_rfl]
      simp only [mul_zero, Real.exp_zero, mul_one]
      have h1 : 1 - Real.exp M < 0 := by linarith
      have h2 : δ * (1 - Real.exp M) < M := (div_lt_iff_of_neg h1).mp hlow
      have hnum : 0 < δ * Real.exp M + (M - δ) := by linarith
      exact mul_pos (one_div_pos.mpr hden) hnum
    · exact (greenPeriodic_crit_pos_aux hM hlow.le hhigh).2 t ht s hs hne

/-- Critical lower threshold behavior for $M > 0$ at $\delta = M / (1 - e^M)$:
`greenPeriodic` remains strictly positive on all of $[0, 1]^2$, while `greenPeriodicLeftDiag`
vanishes at $(0, 0)$ and is strictly positive on $[0, 1]^2 \setminus \{(0, 0)\}$. -/
theorem greenPeriodic_crit_pos_of_pos {δ M : ℝ} (hM : 0 < M)
    (hδ : δ = M / (1 - Real.exp M)) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodic δ M t s) ∧
      greenPeriodicLeftDiag δ M 0 0 = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (t, s) ≠ (0, 0) → 0 < greenPeriodicLeftDiag δ M t s := by
  have hexp1 : 1 - Real.exp M < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr hM)
  have hhigh : δ < M := by
    rw [hδ, div_lt_iff_of_neg hexp1]
    have hexp_pos : 0 < Real.exp M := Real.exp_pos M
    nlinarith
  have haux := greenPeriodic_crit_pos_aux hM hδ.ge hhigh
  refine ⟨haux.1, ?_, haux.2⟩
  rw [greenPeriodicLeftDiag_eq_of_le hM.ne' hhigh.ne le_rfl]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have hnum : δ * Real.exp M + (M - δ) = 0 := by
    rw [hδ]
    field_simp [hexp1.ne]
    ring
  rw [hnum, mul_zero]

private lemma greenPeriodic_neg_of_lt_of_pos {δ M : ℝ} (hM : 0 < M) (hδM : M < δ)
    {t s : ℝ} (hs : s ≤ 1) (hts : t < s) : greenPeriodic δ M t s < 0 := by
  rw [greenPeriodic_eq_of_lt hM.ne' hδM.ne' hts]
  have hexp1 : 0 < Real.exp M - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hM)
  have hden : (Real.exp M - 1) * (M - δ) < 0 := mul_neg_of_pos_of_neg hexp1 (sub_neg.mpr hδM)
  have hes : Real.exp (M * s) ≤ Real.exp M :=
    Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left hs hM.le)
  have hnum : 0 < δ * Real.exp M + (M - δ) * Real.exp (M * s) := by
    have h1 : (M - δ) * Real.exp M ≤ (M - δ) * Real.exp (M * s) :=
      mul_le_mul_of_nonpos_left hes (sub_neg.mpr hδM).le
    have h2 : δ * Real.exp M + (M - δ) * Real.exp M = M * Real.exp M := by ring
    have h3 : 0 < M * Real.exp M := mul_pos hM (Real.exp_pos M)
    linarith
  exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (Real.exp_pos _) hden) hnum

private lemma greenPeriodic_crit_neg_aux {δ M : ℝ} (hM : 0 < M)
    (hlow : M < δ) (hhigh : δ ≤ M * Real.exp M / (Real.exp M - 1)) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (t, s) ≠ (1, 1) → greenPeriodic δ M t s < 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      greenPeriodicLeftDiag δ M t s < 0) := by
  have hexp1 : 0 < Real.exp M - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hM)
  have hden : (Real.exp M - 1) * (M - δ) < 0 := mul_neg_of_pos_of_neg hexp1 (sub_neg.mpr hlow)
  have hcrit : 0 ≤ δ + (M - δ) * Real.exp M := by
    have h1 : δ * (Real.exp M - 1) ≤ M * Real.exp M := (le_div_iff₀ hexp1).mp hhigh
    linarith
  refine ⟨fun t ht s hs hne ↦ ?_, fun t ht s hs ↦ ?_⟩
  · by_cases hts : t < s
    · exact greenPeriodic_neg_of_lt_of_pos hM hlow hs.2 hts
    · have hst : s ≤ t := not_lt.mp hts
      have hslt : s < 1 := by
        by_contra hge
        have hs1 : s = 1 := le_antisymm hs.2 (not_lt.mp hge)
        have ht1 : t = 1 := le_antisymm ht.2 (hs1 ▸ hst)
        exact hne (Prod.ext ht1 hs1)
      rw [greenPeriodic_eq_of_le hM.ne' hlow.ne' hst]
      have hes : Real.exp (M * s) < Real.exp M :=
        Real.exp_lt_exp.mpr (by simpa using mul_lt_mul_of_pos_left hslt hM)
      have hnum : 0 < δ + (M - δ) * Real.exp (M * s) := by
        have h1 : (M - δ) * Real.exp M < (M - δ) * Real.exp (M * s) :=
          mul_lt_mul_of_neg_left hes (sub_neg.mpr hlow)
        linarith
      exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (Real.exp_pos _) hden) hnum
  · by_cases hts : t ≤ s
    · rw [greenPeriodicLeftDiag_eq_of_le hM.ne' hlow.ne' hts]
      have hes : Real.exp (M * s) ≤ Real.exp M :=
        Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left hs.2 hM.le)
      have hnum : 0 < δ * Real.exp M + (M - δ) * Real.exp (M * s) := by
        have h1 : (M - δ) * Real.exp M ≤ (M - δ) * Real.exp (M * s) :=
          mul_le_mul_of_nonpos_left hes (sub_neg.mpr hlow).le
        have h2 : δ * Real.exp M + (M - δ) * Real.exp M = M * Real.exp M := by ring
        have h3 : 0 < M * Real.exp M := mul_pos hM (Real.exp_pos M)
        linarith
      exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (Real.exp_pos _) hden) hnum
    · have hst : s < t := not_le.mp hts
      have hslt : s < 1 := lt_of_lt_of_le hst ht.2
      rw [greenPeriodicLeftDiag_eq_of_lt hM.ne' hlow.ne' hst]
      have hes : Real.exp (M * s) < Real.exp M :=
        Real.exp_lt_exp.mpr (by simpa using mul_lt_mul_of_pos_left hslt hM)
      have hnum : 0 < δ + (M - δ) * Real.exp (M * s) := by
        have h1 : (M - δ) * Real.exp M < (M - δ) * Real.exp (M * s) :=
          mul_lt_mul_of_neg_left hes (sub_neg.mpr hlow)
        linarith
      exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (Real.exp_pos _) hden) hnum

/-- Exact negativity characterization for `greenPeriodic` when $M > 0$ and $\delta \neq M$:
$G(t, s, \delta, M) < 0$ on $[0, 1]^2$ if and only if $M < \delta < M e^M / (e^M - 1)$. -/
theorem greenPeriodic_neg_iff_of_pos {δ M : ℝ} (hM : 0 < M) (hδM : δ ≠ M) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, greenPeriodic δ M t s < 0) ↔
      M < δ ∧ δ < M * Real.exp M / (Real.exp M - 1) := by
  have hexp1 : 0 < Real.exp M - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hM)
  constructor
  · intro hneg
    have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hG01 := hneg 0 h01 1 h11
    rw [greenPeriodic_eq_of_lt hM.ne' hδM zero_lt_one, mul_zero, mul_one, Real.exp_zero] at hG01
    have hnum01 : δ * Real.exp M + (M - δ) * Real.exp M = M * Real.exp M := by ring
    rw [hnum01] at hG01
    have hlow : M < δ := by
      by_contra hle
      have hlt : 0 < M - δ := sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hle) hδM)
      have hden : 0 < (Real.exp M - 1) * (M - δ) := mul_pos hexp1 hlt
      have hpos : 0 < 1 / ((Real.exp M - 1) * (M - δ)) * (M * Real.exp M) :=
        mul_pos (one_div_pos.mpr hden) (mul_pos hM (Real.exp_pos M))
      linarith
    refine ⟨hlow, ?_⟩
    have hG11 := hneg 1 h11 1 h11
    rw [greenPeriodic_eq_of_le hM.ne' hδM le_rfl, sub_self, mul_zero, Real.exp_zero, mul_one]
      at hG11
    have hden : (Real.exp M - 1) * (M - δ) < 0 := mul_neg_of_pos_of_neg hexp1 (sub_neg.mpr hlow)
    have hnum11 : 0 < δ + (M - δ) * Real.exp M := by
      by_contra hle
      have hnonneg : 0 ≤ 1 / ((Real.exp M - 1) * (M - δ)) * (δ + (M - δ) * Real.exp M) :=
        mul_nonneg_of_nonpos_of_nonpos (one_div_nonpos.mpr hden.le) (not_lt.mp hle)
      linarith
    exact (lt_div_iff₀ hexp1).mpr (by linarith)
  · rintro ⟨hlow, hhigh⟩
    have hden : (Real.exp M - 1) * (M - δ) < 0 := mul_neg_of_pos_of_neg hexp1 (sub_neg.mpr hlow)
    intro t ht s hs
    by_cases hne : (t, s) = (1, 1)
    · rcases Prod.mk.inj hne with ⟨rfl, rfl⟩
      rw [greenPeriodic_eq_of_le hM.ne' hlow.ne' le_rfl, sub_self, mul_zero, Real.exp_zero, mul_one]
      have h1 : δ * (Real.exp M - 1) < M * Real.exp M := (lt_div_iff₀ hexp1).mp hhigh
      have hnum : 0 < δ + (M - δ) * Real.exp M := by linarith
      exact mul_neg_of_neg_of_pos (one_div_neg.mpr hden) hnum
    · exact (greenPeriodic_crit_neg_aux hM hlow hhigh.le).1 t ht s hs hne

/-- Exact negativity characterization for `greenPeriodicLeftDiag` when $M > 0$ and
$\delta \neq M$: $G_{\mathrm{LD}}(t, s, \delta, M) < 0$ on $[0, 1]^2$ if and only if
$M < \delta \le M e^M / (e^M - 1)$. -/
theorem greenPeriodicLeftDiag_neg_iff_of_pos {δ M : ℝ} (hM : 0 < M) (hδM : δ ≠ M) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, greenPeriodicLeftDiag δ M t s < 0) ↔
      M < δ ∧ δ ≤ M * Real.exp M / (Real.exp M - 1) := by
  have hexp1 : 0 < Real.exp M - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hM)
  constructor
  · intro hneg
    have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hG01 := hneg 0 h01 1 h11
    rw [greenPeriodicLeftDiag_eq_of_le hM.ne' hδM zero_le_one, mul_zero, mul_one, Real.exp_zero]
      at hG01
    have hnum01 : δ * Real.exp M + (M - δ) * Real.exp M = M * Real.exp M := by ring
    rw [hnum01] at hG01
    have hlow : M < δ := by
      by_contra hle
      have hlt : 0 < M - δ := sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hle) hδM)
      have hden : 0 < (Real.exp M - 1) * (M - δ) := mul_pos hexp1 hlt
      have hpos : 0 < 1 / ((Real.exp M - 1) * (M - δ)) * (M * Real.exp M) :=
        mul_pos (one_div_pos.mpr hden) (mul_pos hM (Real.exp_pos M))
      linarith
    refine ⟨hlow, ?_⟩
    by_contra hhigh
    have hgt : M * Real.exp M / (Real.exp M - 1) < δ := not_le.mp hhigh
    have hDM : 0 < δ - M := sub_pos.mpr hlow
    have hcrit : δ + (M - δ) * Real.exp M < 0 := by
      have h1 : M * Real.exp M < δ * (Real.exp M - 1) := (div_lt_iff₀ hexp1).mp hgt
      linarith
    have hlt_exp : δ / (δ - M) < Real.exp M := by
      rw [div_lt_iff₀ hDM]
      linarith
    have h1_lt : 1 < δ / (δ - M) := by
      rw [one_lt_div hDM]
      linarith
    set s0 : ℝ := max 0 (Real.log (δ / (δ - M)) / M)
    have hs0_nonneg : 0 ≤ s0 := le_max_left _ _
    have hs0_lt1 : s0 < 1 := by
      refine max_lt zero_lt_one ?_
      rw [div_lt_one hM]
      exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hlt_exp
    have hs0_Icc : s0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0_nonneg, hs0_lt1.le⟩
    have hG := hneg 1 h11 s0 hs0_Icc
    rw [greenPeriodicLeftDiag_eq_of_lt hM.ne' hδM hs0_lt1, sub_self, mul_zero, Real.exp_zero]
      at hG
    have hMs : Real.log (δ / (δ - M)) ≤ M * s0 := by
      have hle : Real.log (δ / (δ - M)) / M ≤ s0 := le_max_right _ _
      calc
        Real.log (δ / (δ - M)) = M * (Real.log (δ / (δ - M)) / M) :=
          (mul_div_cancel₀ _ hM.ne').symm
        _ ≤ M * s0 := mul_le_mul_of_nonneg_left hle hM.le
    have hexp_ge : δ / (δ - M) ≤ Real.exp (M * s0) :=
      calc
        δ / (δ - M) = Real.exp (Real.log (δ / (δ - M))) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (M * s0) := Real.exp_le_exp.mpr hMs
    have hnum_le : δ + (M - δ) * Real.exp (M * s0) ≤ 0 := by
      have h1 : δ ≤ (δ - M) * Real.exp (M * s0) := (div_le_iff₀' hDM).mp hexp_ge
      linarith
    have hden : (Real.exp M - 1) * (M - δ) < 0 := mul_neg_of_pos_of_neg hexp1 (sub_neg.mpr hlow)
    have hG_nonneg : 0 ≤ 1 / ((Real.exp M - 1) * (M - δ)) *
        (δ + (M - δ) * Real.exp (M * s0)) :=
      mul_nonneg_of_nonpos_of_nonpos (one_div_nonpos.mpr hden.le) hnum_le
    linarith
  · rintro ⟨hlow, hhigh⟩
    exact (greenPeriodic_crit_neg_aux hM hlow hhigh).2

/-- Critical upper threshold behavior for $M > 0$ at $\delta = M e^M / (e^M - 1)$:
$G(1, 1, \delta, M) = 0$ and $G(t, s, \delta, M) < 0$ on $[0, 1]^2 \setminus \{(1, 1)\}$. -/
theorem greenPeriodic_crit_neg_of_pos {δ M : ℝ} (hM : 0 < M)
    (hδ : δ = M * Real.exp M / (Real.exp M - 1)) :
    greenPeriodic δ M 1 1 = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (t, s) ≠ (1, 1) → greenPeriodic δ M t s < 0 := by
  have hexp1 : 0 < Real.exp M - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hM)
  have hlow : M < δ := by
    rw [hδ, lt_div_iff₀ hexp1]
    have hexp_pos : 0 < Real.exp M := Real.exp_pos M
    nlinarith
  refine ⟨?_, (greenPeriodic_crit_neg_aux hM hlow hδ.le).1⟩
  rw [greenPeriodic_eq_of_le hM.ne' hlow.ne' le_rfl, sub_self, mul_zero, Real.exp_zero, mul_one]
  have hnum : δ + (M - δ) * Real.exp M = 0 := by
    rw [hδ]
    field_simp [hexp1.ne']
    ring
  rw [hnum, mul_zero]

/-! ### Exact Sign Characterizations for `M < 0` -/

private lemma neg_crit_pos_eq {M : ℝ} (hM : M ≠ 0) :
    -(M / (1 - Real.exp M)) = (-M) * Real.exp (-M) / (Real.exp (-M) - 1) := by
  have h1 : 1 - Real.exp M ≠ 0 := by
    intro h
    have h' : Real.exp M = 1 := by linarith
    rw [Real.exp_eq_one_iff] at h'
    exact hM h'
  have h2 : Real.exp (-M) - 1 ≠ 0 := exp_sub_one_ne_zero (neg_ne_zero.mpr hM)
  rw [Real.exp_neg]
  field_simp

private lemma neg_crit_neg_eq {M : ℝ} (hM : M ≠ 0) :
    -(M * Real.exp M / (Real.exp M - 1)) = (-M) / (1 - Real.exp (-M)) := by
  have h1 : Real.exp M - 1 ≠ 0 := exp_sub_one_ne_zero hM
  have h2 : 1 - Real.exp (-M) ≠ 0 := one_sub_exp_neg_ne_zero hM
  rw [Real.exp_neg]
  field_simp

private lemma one_sub_mem_Icc {t : ℝ} : 1 - t ∈ Set.Icc (0 : ℝ) 1 ↔ t ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Exact negativity characterization for `greenPeriodic` when $M < 0$ and $\delta \neq M$:
$G(t, s, \delta, M) < 0$ on $[0, 1]^2$ if and only if $M < \delta < M e^M / (e^M - 1)$. -/
theorem greenPeriodic_neg_iff_of_neg {δ M : ℝ} (hM : M < 0) (hδM : δ ≠ M) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, greenPeriodic δ M t s < 0) ↔
      M < δ ∧ δ < M * Real.exp M / (Real.exp M - 1) := by
  have hsymm : (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, greenPeriodic δ M t s < 0) ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        0 < greenPeriodicLeftDiag (-δ) (-M) t s) := by
    constructor
    · intro h t ht s hs
      have h1 := h (1 - t) (one_sub_mem_Icc.mpr ht) (1 - s) (one_sub_mem_Icc.mpr hs)
      rw [greenPeriodicLeftDiag_symm]
      simp only [neg_neg]
      linarith
    · intro h t ht s hs
      rw [greenPeriodic_symm_leftDiag]
      have h1 := h (1 - t) (one_sub_mem_Icc.mpr ht) (1 - s) (one_sub_mem_Icc.mpr hs)
      linarith
  have hδM' : -δ ≠ -M := fun h ↦ hδM (neg_inj.mp h)
  rw [hsymm, greenPeriodicLeftDiag_pos_iff_of_pos (neg_pos.mpr hM) hδM']
  rw [← neg_crit_neg_eq hM.ne]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Critical upper threshold behavior for $M < 0$ at $\delta = M e^M / (e^M - 1)$:
$G(1, 1, \delta, M) = 0$ and $G(t, s, \delta, M) < 0$ on $[0, 1]^2 \setminus \{(1, 1)\}$. -/
theorem greenPeriodic_crit_neg_of_neg {δ M : ℝ} (hM : M < 0)
    (hδ : δ = M * Real.exp M / (Real.exp M - 1)) :
    greenPeriodic δ M 1 1 = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (t, s) ≠ (1, 1) → greenPeriodic δ M t s < 0 := by
  have hδ' : -δ = (-M) / (1 - Real.exp (-M)) := by
    rw [hδ, neg_crit_neg_eq hM.ne]
  have hpos := greenPeriodic_crit_pos_of_pos (neg_pos.mpr hM) hδ'
  refine ⟨?_, fun t ht s hs hne ↦ ?_⟩
  · rw [greenPeriodic_symm_leftDiag]
    simp [hpos.2.1]
  · rw [greenPeriodic_symm_leftDiag]
    have hne' : (1 - t, 1 - s) ≠ (0, 0) := by
      intro h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact hne (Prod.ext (by linarith) (by linarith))
    have h1 := hpos.2.2 (1 - t) (one_sub_mem_Icc.mpr ht) (1 - s) (one_sub_mem_Icc.mpr hs) hne'
    linarith

/-- Exact positivity characterization for `greenPeriodic` when $M < 0$ and $\delta \neq M$:
$G(t, s, \delta, M) > 0$ on $[0, 1]^2$ if and only if $M / (1 - e^M) \le \delta < M$. -/
theorem greenPeriodic_pos_iff_of_neg {δ M : ℝ} (hM : M < 0) (hδM : δ ≠ M) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodic δ M t s) ↔
      M / (1 - Real.exp M) ≤ δ ∧ δ < M := by
  have hsymm : (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodic δ M t s) ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        greenPeriodicLeftDiag (-δ) (-M) t s < 0) := by
    constructor
    · intro h t ht s hs
      have h1 := h (1 - t) (one_sub_mem_Icc.mpr ht) (1 - s) (one_sub_mem_Icc.mpr hs)
      rw [greenPeriodicLeftDiag_symm]
      simp only [neg_neg]
      linarith
    · intro h t ht s hs
      rw [greenPeriodic_symm_leftDiag]
      have h1 := h (1 - t) (one_sub_mem_Icc.mpr ht) (1 - s) (one_sub_mem_Icc.mpr hs)
      linarith
  have hδM' : -δ ≠ -M := fun h ↦ hδM (neg_inj.mp h)
  rw [hsymm, greenPeriodicLeftDiag_neg_iff_of_pos (neg_pos.mpr hM) hδM']
  rw [← neg_crit_pos_eq hM.ne]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Exact positivity characterization for `greenPeriodicLeftDiag` when $M < 0$ and
$\delta \neq M$: $G_{\mathrm{LD}}(t, s, \delta, M) > 0$ on $[0, 1]^2$ if and only if
$M / (1 - e^M) < \delta < M$. -/
theorem greenPeriodicLeftDiag_pos_iff_of_neg {δ M : ℝ} (hM : M < 0) (hδM : δ ≠ M) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodicLeftDiag δ M t s) ↔
      M / (1 - Real.exp M) < δ ∧ δ < M := by
  have hsymm : (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      0 < greenPeriodicLeftDiag δ M t s) ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, greenPeriodic (-δ) (-M) t s < 0) := by
    constructor
    · intro h t ht s hs
      have h1 := h (1 - t) (one_sub_mem_Icc.mpr ht) (1 - s) (one_sub_mem_Icc.mpr hs)
      rw [greenPeriodic_symm_leftDiag]
      simp only [neg_neg]
      linarith
    · intro h t ht s hs
      rw [greenPeriodicLeftDiag_symm]
      have h1 := h (1 - t) (one_sub_mem_Icc.mpr ht) (1 - s) (one_sub_mem_Icc.mpr hs)
      linarith
  have hδM' : -δ ≠ -M := fun h ↦ hδM (neg_inj.mp h)
  rw [hsymm, greenPeriodic_neg_iff_of_pos (neg_pos.mpr hM) hδM']
  rw [← neg_crit_pos_eq hM.ne]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Critical lower threshold behavior for $M < 0$ at $\delta = M / (1 - e^M)$:
`greenPeriodic` remains strictly positive on all of $[0, 1]^2$, while `greenPeriodicLeftDiag`
vanishes at $(0, 0)$ and is strictly positive on $[0, 1]^2 \setminus \{(0, 0)\}$. -/
theorem greenPeriodic_crit_pos_of_neg {δ M : ℝ} (hM : M < 0)
    (hδ : δ = M / (1 - Real.exp M)) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodic δ M t s) ∧
      greenPeriodicLeftDiag δ M 0 0 = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (t, s) ≠ (0, 0) → 0 < greenPeriodicLeftDiag δ M t s := by
  have hδ' : -δ = (-M) * Real.exp (-M) / (Real.exp (-M) - 1) := by
    rw [hδ, neg_crit_pos_eq hM.ne]
  have hM' : 0 < -M := neg_pos.mpr hM
  have hexp1 : 0 < Real.exp (-M) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hM')
  have hlow : -M < -δ := by
    rw [hδ', lt_div_iff₀ hexp1]
    have hexp_pos : 0 < Real.exp (-M) := Real.exp_pos (-M)
    nlinarith
  have haux := greenPeriodic_crit_neg_aux hM' hlow hδ'.le
  have hneg := greenPeriodic_crit_neg_of_pos hM' hδ'
  refine ⟨fun t ht s hs ↦ ?_, ?_, fun t ht s hs hne ↦ ?_⟩
  · rw [greenPeriodic_symm_leftDiag]
    have h1 := haux.2 (1 - t) (one_sub_mem_Icc.mpr ht) (1 - s) (one_sub_mem_Icc.mpr hs)
    linarith
  · rw [greenPeriodicLeftDiag_symm]
    simp [hneg.1]
  · rw [greenPeriodicLeftDiag_symm]
    have hne' : (1 - t, 1 - s) ≠ (1, 1) := by
      intro h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact hne (Prod.ext (by linarith) (by linarith))
    have h1 := hneg.2 (1 - t) (one_sub_mem_Icc.mpr ht) (1 - s) (one_sub_mem_Icc.mpr hs) hne'
    linarith

/-! ### Exact Sign Characterizations for `M = 0` -/

/-- Exact negativity characterization for `greenPeriodicZero` ($M = 0$):
$G(t, s, \delta) < 0$ on $[0, 1]^2$ if and only if $0 < \delta < 1$. -/
theorem greenPeriodicZero_neg_iff (δ : ℝ) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, greenPeriodicZero δ t s < 0) ↔
      0 < δ ∧ δ < 1 := by
  constructor
  · intro hneg
    have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hG01 := hneg 0 h01 1 h11
    rw [greenPeriodicZero_def, ite_le_of_lt zero_lt_one] at hG01
    have hinv_pos : 0 < 1 / δ := by linarith
    have hδ_pos : 0 < δ := one_div_pos.mp hinv_pos
    have hG11 := hneg 1 h11 1 h11
    rw [greenPeriodicZero_def, ite_le_of_le le_rfl] at hG11
    have h1_lt : 1 < 1 / δ := by linarith
    exact ⟨hδ_pos, by simpa using (lt_div_iff₀ hδ_pos).mp h1_lt⟩
  · rintro ⟨hδ_pos, hδ_lt⟩ t ht s hs
    have h1_lt : 1 < 1 / δ := (lt_div_iff₀ hδ_pos).mpr (by linarith)
    rw [greenPeriodicZero_def]
    split_ifs <;> linarith [ht.1, ht.2, hs.1, hs.2]

/-- Exact positivity characterization for `greenPeriodicZero` ($M = 0$):
$G(t, s, \delta) > 0$ on $[0, 1]^2$ if and only if $-1 \le \delta < 0$. -/
theorem greenPeriodicZero_pos_iff (δ : ℝ) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodicZero δ t s) ↔
      -1 ≤ δ ∧ δ < 0 := by
  have hinv : (1 : ℝ) / (-δ) = -(1 / δ) := div_neg (1 : ℝ)
  constructor
  · intro hpos
    have h00 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hG00 := hpos 0 h00 0 h00
    rw [greenPeriodicZero_def, ite_le_of_le le_rfl] at hG00
    have hinv_neg : 1 / δ < 0 := by linarith
    have hδ_neg : δ < 0 := one_div_neg.mp hinv_neg
    refine ⟨?_, hδ_neg⟩
    by_contra hlt
    have hδ_lt : δ < -1 := not_le.mp hlt
    have hinv_gt : -1 < 1 / δ := by
      have h1 : 0 < -δ := neg_pos.mpr hδ_neg
      have h2 : 1 / (-δ) < 1 := (div_lt_one h1).mpr (by linarith)
      rw [hinv] at h2
      linarith
    set s0 : ℝ := min (1 / 2) (1 + 1 / δ)
    have hs0_pos : 0 < s0 := lt_min (by norm_num) (by linarith)
    have hs0_le1 : s0 ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hG := hpos 0 h00 s0 ⟨hs0_pos.le, hs0_le1⟩
    rw [greenPeriodicZero_def, ite_le_of_lt hs0_pos] at hG
    have hs0_le : s0 ≤ 1 + 1 / δ := min_le_right _ _
    linarith
  · rintro ⟨hδ_ge, hδ_neg⟩ t ht s hs
    have hinv_le : 1 / δ ≤ -1 := by
      have h1 : 0 < -δ := neg_pos.mpr hδ_neg
      have h2 : 1 ≤ 1 / (-δ) := (le_div_iff₀ h1).mpr (by linarith)
      rw [hinv] at h2
      linarith
    rw [greenPeriodicZero_def]
    split_ifs with hst
    · linarith [hs.1]
    · have hspos : 0 < s := lt_of_le_of_lt ht.1 (lt_of_not_ge hst)
      linarith

/-- Exact positivity characterization for `greenPeriodicZeroLeftDiag` ($M = 0$):
$G_{\mathrm{LD}}(t, s, \delta) > 0$ on $[0, 1]^2$ if and only if $-1 < \delta < 0$. -/
theorem greenPeriodicZeroLeftDiag_pos_iff (δ : ℝ) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodicZeroLeftDiag δ t s) ↔
      -1 < δ ∧ δ < 0 := by
  have hinv : (1 : ℝ) / (-δ) = -(1 / δ) := div_neg (1 : ℝ)
  constructor
  · intro hpos
    have h00 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hG00 := hpos 0 h00 0 h00
    rw [greenPeriodicZeroLeftDiag_def, ite_lt_of_le le_rfl] at hG00
    have hinv_lt : 1 / δ < -1 := by linarith
    have hδ_neg : δ < 0 := one_div_neg.mp (by linarith)
    have h1 : 0 < -δ := neg_pos.mpr hδ_neg
    have h2 : 1 < 1 / (-δ) := by rw [hinv]; linarith
    exact ⟨by linarith [(lt_div_iff₀ h1).mp h2], hδ_neg⟩
  · rintro ⟨hδ_gt, hδ_neg⟩ t ht s hs
    have h1 : 0 < -δ := neg_pos.mpr hδ_neg
    have h2 : 1 < 1 / (-δ) := (lt_div_iff₀ h1).mpr (by linarith)
    have hinv_lt : 1 / δ < -1 := by rw [hinv] at h2; linarith
    rw [greenPeriodicZeroLeftDiag_def]
    split_ifs <;> linarith [ht.1, ht.2, hs.1, hs.2]

/-- Critical upper threshold behavior for $M = 0$ at $\delta = 1$:
$G(1, 1, 1) = 0$ and $G(t, s, 1) < 0$ on $[0, 1]^2 \setminus \{(1, 1)\}$. -/
theorem greenPeriodicZero_one :
    greenPeriodicZero 1 1 1 = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (t, s) ≠ (1, 1) → greenPeriodicZero 1 t s < 0 := by
  refine ⟨?_, fun t ht s hs hne ↦ ?_⟩
  · rw [greenPeriodicZero_def, ite_le_of_le le_rfl]
    norm_num
  · rw [greenPeriodicZero_def]
    split_ifs with hst
    · have hslt : s < 1 := by
        by_contra hge
        have hs1 : s = 1 := le_antisymm hs.2 (not_lt.mp hge)
        have ht1 : t = 1 := le_antisymm ht.2 (hs1 ▸ hst)
        exact hne (Prod.ext ht1 hs1)
      linarith
    · linarith [hs.2]

/-- Critical lower threshold behavior for $M = 0$ at $\delta = -1$:
`greenPeriodicZero (-1)` is strictly positive on all of $[0, 1]^2$, while
`greenPeriodicZeroLeftDiag (-1)` vanishes at $(0, 0)$ and is strictly positive on
$[0, 1]^2 \setminus \{(0, 0)\}$. -/
theorem greenPeriodicZero_neg_one :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodicZero (-1) t s) ∧
      greenPeriodicZeroLeftDiag (-1) 0 0 = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (t, s) ≠ (0, 0) → 0 < greenPeriodicZeroLeftDiag (-1) t s := by
  refine ⟨(greenPeriodicZero_pos_iff (-1)).mpr ⟨le_rfl, by norm_num⟩, ?_, fun t ht s hs hne ↦ ?_⟩
  · rw [greenPeriodicZeroLeftDiag_def, ite_lt_of_le le_rfl]
    norm_num
  · rw [greenPeriodicZeroLeftDiag_def]
    split_ifs with hst
    · linarith [hs.1]
    · have hspos : 0 < s := by
        by_contra hle
        have hs0 : s = 0 := le_antisymm (not_lt.mp hle) hs.1
        have ht0 : t = 0 := le_antisymm ((not_lt.mp hst).trans hs0.le) ht.1
        exact hne (Prod.ext ht0 hs0)
      linarith

/-- Exact negativity characterization for `greenPeriodicLeftDiag` when $M < 0$ and
$\delta \neq M$: $G_{\mathrm{LD}}(t, s, \delta, M) < 0$ on $[0, 1]^2$ if and only if
$M < \delta \le M e^M / (e^M - 1)$. -/
theorem greenPeriodicLeftDiag_neg_iff_of_neg {δ M : ℝ} (hM : M < 0) (hδM : δ ≠ M) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, greenPeriodicLeftDiag δ M t s < 0) ↔
      M < δ ∧ δ ≤ M * Real.exp M / (Real.exp M - 1) := by
  have hsymm : (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      greenPeriodicLeftDiag δ M t s < 0) ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodic (-δ) (-M) t s) := by
    constructor
    · intro h t ht s hs
      have h1 := h (1 - t) (one_sub_mem_Icc.mpr ht) (1 - s) (one_sub_mem_Icc.mpr hs)
      rw [greenPeriodic_symm_leftDiag]
      simp only [neg_neg]
      linarith
    · intro h t ht s hs
      rw [greenPeriodicLeftDiag_symm]
      have h1 := h (1 - t) (one_sub_mem_Icc.mpr ht) (1 - s) (one_sub_mem_Icc.mpr hs)
      linarith
  have hδM' : -δ ≠ -M := fun h ↦ hδM (neg_inj.mp h)
  rw [hsymm, greenPeriodic_pos_iff_of_pos (neg_pos.mpr hM) hδM', ← neg_crit_neg_eq hM.ne]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Master constant-sign characterization across the $(M, \delta)$-plane.** For every $M \neq 0$
and $\delta \neq M$, the constant-sign regions of `greenPeriodic` and `greenPeriodicLeftDiag` on
$[0, 1]^2$ are governed uniformly across $M > 0$ and $M < 0$ by the curves
$\delta = M / (1 - e^M)$, $\delta = M$, and $\delta = M e^M / (e^M - 1)$. -/
theorem greenPeriodic_constant_sign_plane {δ M : ℝ} (hM : M ≠ 0) (hδM : δ ≠ M) :
    ((∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodic δ M t s) ↔
      M / (1 - Real.exp M) ≤ δ ∧ δ < M) ∧
    ((∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodicLeftDiag δ M t s) ↔
      M / (1 - Real.exp M) < δ ∧ δ < M) ∧
    ((∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, greenPeriodic δ M t s < 0) ↔
      M < δ ∧ δ < M * Real.exp M / (Real.exp M - 1)) ∧
    ((∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, greenPeriodicLeftDiag δ M t s < 0) ↔
      M < δ ∧ δ ≤ M * Real.exp M / (Real.exp M - 1)) := by
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · exact ⟨greenPeriodic_pos_iff_of_neg hneg hδM, greenPeriodicLeftDiag_pos_iff_of_neg hneg hδM,
      greenPeriodic_neg_iff_of_neg hneg hδM, greenPeriodicLeftDiag_neg_iff_of_neg hneg hδM⟩
  · exact ⟨greenPeriodic_pos_iff_of_pos hpos hδM, greenPeriodicLeftDiag_pos_iff_of_pos hpos hδM,
      greenPeriodic_neg_iff_of_pos hpos hδM, greenPeriodicLeftDiag_neg_iff_of_pos hpos hδM⟩

/-! ### Concrete Counterexamples for Critical-Threshold Discrepancies
(`README.md#formalization-notes`) -/

/-- Concrete counterexample for the lower critical positivity threshold ($M = 1 > 0$,
$\delta = 1 / (1 - e)$ and $M = 0$, $\delta = -1$):
1. At $s = 1 / 2 \in (0, 1)$ and $t = 0 \in [0, s)$, neither `greenPeriodic` nor
   `greenPeriodicLeftDiag` vanishes at $\delta = 1 / (1 - e)$; both are strictly positive.
2. Under the right-continuous diagonal convention, `greenPeriodic (1 / (1 - e)) 1` is strictly
   positive on all of $[0, 1]^2$, even though $1 / (1 - e) \notin (1 / (1 - e), 1)$.
3. For $M = 0$ and $\delta = -1$, `greenPeriodicZero (-1) 0 0 = 1 > 0`. -/
theorem not_greenPeriodic_eq_zero_lower_crit_pos :
    let δ₁ : ℝ := 1 / (1 - Real.exp 1)
    0 < greenPeriodic δ₁ 1 0 (1 / 2) ∧
    0 < greenPeriodicLeftDiag δ₁ 1 0 (1 / 2) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodic δ₁ 1 t s) ∧
    δ₁ ∉ Set.Ioo δ₁ 1 ∧
    greenPeriodicZero (-1) 0 0 = 1 := by
  intro δ₁
  have hcrit := greenPeriodic_crit_pos_of_pos zero_lt_one (rfl : δ₁ = 1 / (1 - Real.exp 1))
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hne : ((0 : ℝ), (1 / 2 : ℝ)) ≠ (0, 0) := fun h ↦ by
    have := (Prod.mk.inj h).2; norm_num at this
  refine ⟨hcrit.1 0 h0 (1 / 2) hhalf, hcrit.2.2 0 h0 (1 / 2) hhalf hne, hcrit.1,
    fun hmem ↦ lt_irrefl δ₁ hmem.1, ?_⟩
  rw [greenPeriodicZero_def, ite_le_of_le le_rfl]
  norm_num

/-- Concrete counterexample for the upper critical negativity threshold ($M = 1 > 0$):
1. The misprinted open interval $(1, e / (1 - e))$ is empty, whereas at the midpoint
   $\delta_{\mathrm{mid}} = (1 + e / (e - 1)) / 2 \neq 1$, `greenPeriodic δ_mid 1` is strictly
   negative on all of $[0, 1]^2$.
2. At the true critical root $\delta_{\mathrm{crit}} = e / (e - 1)$, for $s = 1 / 2 \in (0, 1)$
   and $t = 1 \in [s, 1]$, both `greenPeriodic` and `greenPeriodicLeftDiag` are strictly negative
   (rather than vanishing on $[s, 1]$). -/
theorem greenPeriodic_upper_crit_neg_counterexample :
    let δ_mid : ℝ := (1 + 1 * Real.exp 1 / (Real.exp 1 - 1)) / 2
    let δ_crit : ℝ := 1 * Real.exp 1 / (Real.exp 1 - 1)
    Set.Ioo (1 : ℝ) (1 * Real.exp 1 / (1 - Real.exp 1)) = ∅ ∧
    (δ_mid ≠ 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, greenPeriodic δ_mid 1 t s < 0) ∧
    greenPeriodic δ_crit 1 1 (1 / 2) < 0 ∧
    greenPeriodicLeftDiag δ_crit 1 1 (1 / 2) < 0 := by
  intro δ_mid δ_crit
  have hexp1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have h1_lt_crit : 1 < δ_crit := by
    dsimp only [δ_crit]
    rw [one_lt_div hexp1]
    linarith
  have hempty : Set.Ioo (1 : ℝ) (1 * Real.exp 1 / (1 - Real.exp 1)) = ∅ := by
    rw [Set.Ioo_eq_empty_iff]
    push Not
    have hneg : 1 * Real.exp 1 / (1 - Real.exp 1) < 0 :=
      div_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith
  have hmid_low : 1 < δ_mid := by dsimp only [δ_mid]; linarith
  have hmid_high : δ_mid < δ_crit := by dsimp only [δ_mid]; linarith
  have hmid_neg := (greenPeriodic_neg_iff_of_pos zero_lt_one hmid_low.ne').mpr ⟨hmid_low, hmid_high⟩
  have hcrit := greenPeriodic_crit_neg_of_pos zero_lt_one (rfl : δ_crit = _)
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hne : ((1 : ℝ), (1 / 2 : ℝ)) ≠ (1, 1) := fun h ↦ by
    have := (Prod.mk.inj h).2; norm_num at this
  have hld_neg :=
    (greenPeriodicLeftDiag_neg_iff_of_pos zero_lt_one h1_lt_crit.ne').mpr ⟨h1_lt_crit, le_rfl⟩
  exact ⟨hempty, ⟨hmid_low.ne', hmid_neg⟩, hcrit.2 1 h1 (1 / 2) hhalf hne,
    hld_neg 1 h1 (1 / 2) hhalf⟩

/-- Concrete counterexample for the reflected $M = -1 < 0$ critical thresholds:
1. The misprinted expression $(-1) e^{-1} / (1 - e^{-1})$ is strictly negative, whereas the upper
   negativity endpoint $(-1) e^{-1} / (e^{-1} - 1)$ is strictly positive; moreover, at
   $\delta_{\mathrm{mis}} = (-1) e^{-1} / (1 - e^{-1}) \in (-1, (-1) e^{-1} / (e^{-1} - 1))$,
   `greenPeriodic δ_mis (-1)` is strictly negative on all of $[0, 1]^2$ (including $(1, 1)$).
2. At the true upper negativity threshold $\delta_{\mathrm{up}} = (-1) e^{-1} / (e^{-1} - 1)$ and
   $s = 1 / 2, t = 1 \in [s, 1]$, `greenPeriodic δ_up (-1) 1 (1 / 2) < 0`.
3. At the lower positivity threshold $\delta_{\mathrm{low}} = (-1) / (1 - e^{-1})$ and
   $s = 1 / 2, t = 0 \in [0, s)$, both `greenPeriodic` and `greenPeriodicLeftDiag` are strictly
   positive (and `greenPeriodic δ_low (-1) > 0` on all of $[0, 1]^2$). -/
theorem not_greenPeriodic_eq_zero_crit_of_neg :
    let δ_mis : ℝ := (-1 : ℝ) * Real.exp (-1) / (1 - Real.exp (-1))
    let δ_up : ℝ := (-1 : ℝ) * Real.exp (-1) / (Real.exp (-1) - 1)
    let δ_low : ℝ := (-1 : ℝ) / (1 - Real.exp (-1))
    (δ_mis < 0 ∧ 0 < δ_up ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, greenPeriodic δ_mis (-1) t s < 0) ∧
    greenPeriodic δ_up (-1) 1 (1 / 2) < 0 ∧
    0 < greenPeriodic δ_low (-1) 0 (1 / 2) ∧
    0 < greenPeriodicLeftDiag δ_low (-1) 0 (1 / 2) := by
  intro δ_mis δ_up δ_low
  have hM : (-1 : ℝ) < 0 := by norm_num
  have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr hM
  have h2exp : 2 * Real.exp (-1) < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (x := 1) one_ne_zero
      linarith
    have hmul : 2 * Real.exp (-1) < Real.exp 1 * Real.exp (-1) :=
      mul_lt_mul_of_pos_right h2 (Real.exp_pos (-1))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have h1_sub : 0 < 1 - Real.exp (-1) := sub_pos.mpr hexp_lt1
  have hmis_neg : δ_mis < 0 :=
    div_neg_of_neg_of_pos (by nlinarith [Real.exp_pos (-1)]) h1_sub
  have hup_pos : 0 < δ_up :=
    div_pos_of_neg_of_neg (by nlinarith [Real.exp_pos (-1)]) (sub_neg.mpr hexp_lt1)
  have hmis_gt_neg1 : -1 < δ_mis := by
    dsimp only [δ_mis]
    rw [lt_div_iff₀ h1_sub]
    linarith
  have hmis_all_neg := (greenPeriodic_neg_iff_of_neg hM hmis_gt_neg1.ne').mpr
    ⟨hmis_gt_neg1, hmis_neg.trans hup_pos⟩
  have hcrit_up := greenPeriodic_crit_neg_of_neg hM (rfl : δ_up = _)
  have hcrit_low := greenPeriodic_crit_pos_of_neg hM (rfl : δ_low = _)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hne1 : ((1 : ℝ), (1 / 2 : ℝ)) ≠ (1, 1) := fun h ↦ by
    have := (Prod.mk.inj h).2; norm_num at this
  have hne0 : ((0 : ℝ), (1 / 2 : ℝ)) ≠ (0, 0) := fun h ↦ by
    have := (Prod.mk.inj h).2; norm_num at this
  exact ⟨⟨hmis_neg, hup_pos, hmis_all_neg⟩, hcrit_up.2 1 h1 (1 / 2) hhalf hne1,
    hcrit_low.1 0 h0 (1 / 2) hhalf, hcrit_low.2.2 0 h0 (1 / 2) hhalf hne0⟩

end Papers.arxiv_2107_05006

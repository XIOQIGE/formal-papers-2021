module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail T. Huseynov, Nazim I. Mahmudov,
   "Perturbation theory and linear partial differential equations with delay", arXiv:2110.12515,
   https://arxiv.org/abs/2110.12515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Core Definitions for Delay Evolution Equations and Delayed Dyson–Phillips Series

This module defines the shared mathematical objects of Huseynov and Mahmudov
(`arXiv:2110.12515`), built directly on canonical `TauCeti` and `Mathlib` carriers:
- `delayIndicator`, `posPart`: the step indicator $\mathbf{1}_{t \ge n\tau}$ and positive part
  $(t)_+ = \max(t, 0)$ (Section 2).
- `pureDelayedExpReal`, `pureDelayedExpScaled`, `pureDelayedExpOp`: the scalar and
  operator-valued pure delayed exponential functions $\exp_\tau(t)$, $\exp_\tau(c t)$, and
  $\exp_\tau(B t)$ (Sections 3–5).
- `dysonTerm`, `dysonSeries`: the delayed Dyson–Phillips iterates $S_n(t, n\tau)$ and series
  $\mathcal{S}(t; \tau) = \sum_{n=0}^\infty S_n(t, n\tau)\mathbf{1}_{t \ge n\tau}$ for a
  `TauCeti.Semigroups.StronglyContinuousSemigroup` and bounded delay operator $A_1$ (Section 3).
- `IsFundamentalSolution`, `IsMildHomSolution`, `IsClassicalHomSolution`,
  `IsMildNonHomSolution`, `IsClassicalNonHomSolution`: solution predicates for the abstract
  delay evolution equations (Section 3).
- `qOp`: the non-commutative operator kernel $\mathcal{Q}_k(l\tau)$ for bounded linear operators
  $A_0, A_1 \in \mathcal{L}(X)$ (Section 4).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2110_12515

/-! ## Step Indicators, Positive Part, and Pure Delayed Exponentials -/

/-- The step indicator function $\mathbf{1}_{t \ge n\tau}$. -/
def delayIndicator (τ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if (n : ℝ) * τ ≤ t then 1 else 0

/-- Unfolding lemma for `delayIndicator`. -/
theorem delayIndicator_def (τ : ℝ) (n : ℕ) (t : ℝ) :
    delayIndicator τ n t = if (n : ℝ) * τ ≤ t then 1 else 0 := by rfl

/-- `delayIndicator τ n t = 1` when `n * τ ≤ t`. -/
@[simp]
theorem delayIndicator_of_le {τ : ℝ} {n : ℕ} {t : ℝ} (h : (n : ℝ) * τ ≤ t) :
    delayIndicator τ n t = 1 := by
  simp [delayIndicator, h]

/-- `delayIndicator τ n t = 0` when `t < n * τ`. -/
@[simp]
theorem delayIndicator_of_lt {τ : ℝ} {n : ℕ} {t : ℝ} (h : t < (n : ℝ) * τ) :
    delayIndicator τ n t = 0 := by
  simp [delayIndicator, not_le.mpr h]

/-- The positive part (ramp) function $(t)_+ = \max(t, 0)$. -/
def posPart (t : ℝ) : ℝ := max t 0

/-- Unfolding lemma for `posPart`. -/
theorem posPart_def (t : ℝ) : posPart t = max t 0 := by rfl

/-- `posPart t = t` for `0 ≤ t`. -/
@[simp]
theorem posPart_of_nonneg {t : ℝ} (ht : 0 ≤ t) : posPart t = t :=
  max_eq_left ht

/-- `posPart t = 0` for `t ≤ 0`. -/
@[simp]
theorem posPart_of_nonpos {t : ℝ} (ht : t ≤ 0) : posPart t = 0 :=
  max_eq_right ht

/-- `posPart t` is always nonnegative. -/
theorem posPart_nonneg (t : ℝ) : 0 ≤ posPart t :=
  le_max_right t 0

/-- `posPart` is continuous. -/
theorem continuous_posPart : Continuous posPart :=
  continuous_id.max continuous_const

/-- The real-valued pure delayed exponential function $\exp_\tau(t) = \sum_{n=0}^{\infty}
\frac{(t - n\tau)^n}{n!} \mathbf{1}_{t \ge n\tau}$ for $t \ge 0$ and $0$ for $t < 0$. -/
def pureDelayedExpReal (τ : ℝ) (t : ℝ) : ℝ :=
  if t < 0 then 0
  else ∑' n : ℕ, ((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * delayIndicator τ n t

/-- Unfolding lemma for `pureDelayedExpReal`. -/
theorem pureDelayedExpReal_def (τ : ℝ) (t : ℝ) :
    pureDelayedExpReal τ t =
      if t < 0 then 0
      else ∑' n : ℕ, ((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * delayIndicator τ n t := by rfl

/-- `pureDelayedExpReal τ t = 0` for `t < 0`. -/
@[simp]
theorem pureDelayedExpReal_of_neg {τ t : ℝ} (ht : t < 0) :
    pureDelayedExpReal τ t = 0 := by
  simp [pureDelayedExpReal, ht]

/-- For `0 < τ` and `t ≤ (N + 1) * τ`, `pureDelayedExpReal τ t` is a finite sum on `t ≥ 0`. -/
theorem pureDelayedExpReal_eq_sum {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) {N : ℕ}
    (hN : t ≤ ((N + 1 : ℕ) : ℝ) * τ) :
    pureDelayedExpReal τ t =
      ∑ n ∈ Finset.range (N + 1),
        ((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * delayIndicator τ n t := by
  rw [pureDelayedExpReal_def, ite_eq_right (fun h => absurd h (not_lt.mpr ht))]
  refine tsum_eq_sum fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rcases eq_or_lt_of_le hN with hEq | hlt'
    · rw [hEq, sub_self, zero_pow (Nat.succ_ne_zero N), zero_div, zero_mul]
    · rw [delayIndicator_of_lt hlt', mul_zero]
  · have hlt' : t < (n : ℝ) * τ := by
      calc t ≤ ((N + 1 : ℕ) : ℝ) * τ := hN
        _ < (n : ℝ) * τ := mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hτ
    rw [delayIndicator_of_lt hlt', mul_zero]

/-- `pureDelayedExpReal τ 0 = 1` for `0 < τ`. -/
@[simp]
theorem pureDelayedExpReal_zero {τ : ℝ} (hτ : 0 < τ) :
    pureDelayedExpReal τ 0 = 1 := by
  rw [pureDelayedExpReal_eq_sum hτ le_rfl (N := 0) (by positivity)]
  simp

/-- Scaled real-valued pure delayed exponential
$\exp_\tau(c t) = \sum_{k=0}^\infty c^k \frac{(t - k\tau)^k}{k!} \mathbf{1}_{t \ge k\tau}$
for $t \ge 0$ and $0$ for $t < 0$ (used in Sections 3 and 5). -/
def pureDelayedExpScaled (τ c : ℝ) (t : ℝ) : ℝ :=
  if t < 0 then 0
  else ∑' k : ℕ, c ^ k * ((t - (k : ℝ) * τ) ^ k / (k.factorial : ℝ)) * delayIndicator τ k t

/-- Unfolding lemma for `pureDelayedExpScaled`. -/
theorem pureDelayedExpScaled_def (τ c t : ℝ) :
    pureDelayedExpScaled τ c t =
      if t < 0 then 0
      else ∑' k : ℕ, c ^ k * ((t - (k : ℝ) * τ) ^ k / (k.factorial : ℝ)) *
        delayIndicator τ k t := by rfl

/-- `pureDelayedExpScaled τ c t = 0` for `t < 0`. -/
@[simp]
theorem pureDelayedExpScaled_of_neg {τ c t : ℝ} (ht : t < 0) :
    pureDelayedExpScaled τ c t = 0 := by
  simp [pureDelayedExpScaled, ht]

/-- Finite-sum formula for `pureDelayedExpScaled` on `[0, (N + 1) * τ]`. -/
theorem pureDelayedExpScaled_eq_sum {τ c t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) {N : ℕ}
    (hN : t ≤ ((N + 1 : ℕ) : ℝ) * τ) :
    pureDelayedExpScaled τ c t =
      ∑ k ∈ Finset.range (N + 1),
        c ^ k * ((t - (k : ℝ) * τ) ^ k / (k.factorial : ℝ)) * delayIndicator τ k t := by
  rw [pureDelayedExpScaled_def, ite_eq_right (fun h => absurd h (not_lt.mpr ht))]
  refine tsum_eq_sum fun k hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rcases eq_or_lt_of_le hN with hEq | hlt'
    · rw [hEq, sub_self, zero_pow (Nat.succ_ne_zero N), zero_div, mul_zero, zero_mul]
    · rw [delayIndicator_of_lt hlt', mul_zero]
  · have hlt' : t < (k : ℝ) * τ := by
      calc t ≤ ((N + 1 : ℕ) : ℝ) * τ := hN
        _ < (k : ℝ) * τ := mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hτ
    rw [delayIndicator_of_lt hlt', mul_zero]

/-- `pureDelayedExpScaled τ c 0 = 1` for `0 < τ`. -/
@[simp]
theorem pureDelayedExpScaled_zero {τ c : ℝ} (hτ : 0 < τ) :
    pureDelayedExpScaled τ c 0 = 1 := by
  rw [pureDelayedExpScaled_eq_sum hτ le_rfl (N := 0) (by positivity)]
  simp

/-- On `n * τ < t ≤ (n + 1) * τ`, `pureDelayedExpScaled τ c t` drops the indicator factors. -/
theorem pureDelayedExpScaled_eq_sum_of_Ioc {τ c t : ℝ} (hτ : 0 < τ) {n : ℕ}
    (hlo : (n : ℝ) * τ < t) (hhi : t ≤ ((n + 1 : ℕ) : ℝ) * τ) :
    pureDelayedExpScaled τ c t =
      ∑ k ∈ Finset.range (n + 1), c ^ k * ((t - (k : ℝ) * τ) ^ k / (k.factorial : ℝ)) := by
  have ht : 0 ≤ t := le_trans (by positivity) hlo.le
  rw [pureDelayedExpScaled_eq_sum hτ ht hhi]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hle : (k : ℝ) * τ ≤ t := by
    calc (k : ℝ) * τ ≤ (n : ℝ) * τ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ hk) hτ.le
      _ ≤ t := hlo.le
  rw [delayIndicator_of_le hle, mul_one]

/-- Positive-part series representation of `pureDelayedExpScaled τ c t` for `t ≥ 0`. -/
theorem pureDelayedExpScaled_eq_tsum_posPart {τ c t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    pureDelayedExpScaled τ c t =
      ∑' k : ℕ, c ^ k * (posPart (t - (k : ℝ) * τ) ^ k / (k.factorial : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t / τ)
  have hle : t ≤ ((N + 1 : ℕ) : ℝ) * τ := by
    have h1 : t < (N : ℝ) * τ := (div_lt_iff₀ hτ).mp hN
    have h2 : (N : ℝ) * τ ≤ ((N + 1 : ℕ) : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hτ.le
    linarith
  rw [pureDelayedExpScaled_eq_sum hτ ht hle]
  symm
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (k : ℝ) * τ ≤ t
    · rw [delayIndicator_of_le hk, mul_one, posPart_of_nonneg (sub_nonneg.mpr hk)]
    · push Not at hk
      rw [delayIndicator_of_lt hk, mul_zero, posPart_of_nonpos (sub_nonpos.mpr hk.le)]
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp only [Nat.cast_zero, zero_mul] at hk
        linarith
      rw [zero_pow hk0, zero_div, mul_zero]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hle' : t ≤ (k : ℝ) * τ := by
      calc t ≤ ((N + 1 : ℕ) : ℝ) * τ := hle
        _ ≤ (k : ℝ) * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ.le
    rw [posPart_of_nonpos (sub_nonpos.mpr hle'), zero_pow (by omega), zero_div, mul_zero]

/-- The operator-valued pure delayed exponential function $\exp_\tau(B t)$: equal to `0` for
`t < 0`, `id` for `t = 0`, and $\sum_{l=0}^{\infty} \frac{(t - l\tau)^l}{l!} \mathbf{1}_{t \ge
l\tau} B^l$ for `t ≥ 0`. -/
def pureDelayedExpOp {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (τ : ℝ) (B : X →L[𝕜] X) (t : ℝ) : X →L[𝕜] X :=
  if t < 0 then 0
  else ∑' l : ℕ,
    (algebraMap ℝ 𝕜 (((t - (l : ℝ) * τ) ^ l / (l.factorial : ℝ)) * delayIndicator τ l t)) •
      (B ^ l)

/-- Unfolding lemma for `pureDelayedExpOp`. -/
theorem pureDelayedExpOp_def {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (τ : ℝ) (B : X →L[𝕜] X) (t : ℝ) :
    pureDelayedExpOp τ B t =
      if t < 0 then 0
      else ∑' l : ℕ,
        (algebraMap ℝ 𝕜 (((t - (l : ℝ) * τ) ^ l / (l.factorial : ℝ)) * delayIndicator τ l t)) •
          (B ^ l) := by rfl

/-- `pureDelayedExpOp τ B t = 0` for `t < 0`. -/
@[simp]
theorem pureDelayedExpOp_of_neg {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {τ t : ℝ} (B : X →L[𝕜] X) (ht : t < 0) :
    pureDelayedExpOp τ B t = 0 := by
  simp [pureDelayedExpOp, ht]

/-- Finite-sum formula for `pureDelayedExpOp` on `[0, (N + 1) * τ]`. -/
theorem pureDelayedExpOp_eq_sum {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {τ t : ℝ} (B : X →L[𝕜] X) (hτ : 0 < τ) (ht : 0 ≤ t) {N : ℕ}
    (hN : t ≤ ((N + 1 : ℕ) : ℝ) * τ) :
    pureDelayedExpOp τ B t =
      ∑ l ∈ Finset.range (N + 1),
        (algebraMap ℝ 𝕜 (((t - (l : ℝ) * τ) ^ l / (l.factorial : ℝ)) * delayIndicator τ l t)) •
          (B ^ l) := by
  rw [pureDelayedExpOp_def, ite_eq_right (fun h => absurd h (not_lt.mpr ht))]
  refine tsum_eq_sum fun l hl => ?_
  rw [Finset.mem_range, not_lt] at hl
  rcases eq_or_lt_of_le hl with rfl | hlt
  · rcases eq_or_lt_of_le hN with hEq | hlt'
    · rw [hEq, sub_self, zero_pow (Nat.succ_ne_zero N), zero_div, zero_mul, map_zero, zero_smul]
    · rw [delayIndicator_of_lt hlt', mul_zero, map_zero, zero_smul]
  · have hlt' : t < (l : ℝ) * τ := by
      calc t ≤ ((N + 1 : ℕ) : ℝ) * τ := hN
        _ < (l : ℝ) * τ := mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hτ
    rw [delayIndicator_of_lt hlt', mul_zero, map_zero, zero_smul]

/-- `pureDelayedExpOp τ B 0 = 1` for `0 < τ`. -/
@[simp]
theorem pureDelayedExpOp_zero {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {τ : ℝ} (B : X →L[𝕜] X) (hτ : 0 < τ) :
    pureDelayedExpOp τ B 0 = 1 := by
  rw [pureDelayedExpOp_eq_sum B hτ le_rfl (N := 0) (by positivity)]
  simp

/-- Piecewise formula for `pureDelayedExpOp` on `n * τ < t ≤ (n + 1) * τ`. -/
theorem pureDelayedExpOp_eq_sum_of_Ioc {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {τ t : ℝ} (B : X →L[𝕜] X) (hτ : 0 < τ) {n : ℕ}
    (hlo : (n : ℝ) * τ < t) (hhi : t ≤ ((n + 1 : ℕ) : ℝ) * τ) :
    pureDelayedExpOp τ B t =
      ∑ l ∈ Finset.range (n + 1),
        (algebraMap ℝ 𝕜 ((t - (l : ℝ) * τ) ^ l / (l.factorial : ℝ))) • (B ^ l) := by
  have ht : 0 ≤ t := le_trans (by positivity) hlo.le
  rw [pureDelayedExpOp_eq_sum B hτ ht hhi]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  have hle : (l : ℝ) * τ ≤ t := by
    calc (l : ℝ) * τ ≤ (n : ℝ) * τ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ hl) hτ.le
      _ ≤ t := hlo.le
  rw [delayIndicator_of_le hle, mul_one]

/-- On `0 ≤ t ≤ τ`, `pureDelayedExpOp τ B t = 1`. -/
theorem pureDelayedExpOp_of_Icc {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {τ t : ℝ} (B : X →L[𝕜] X) (hτ : 0 < τ) (h0 : 0 ≤ t) (h1 : t ≤ τ) :
    pureDelayedExpOp τ B t = 1 := by
  rw [pureDelayedExpOp_eq_sum B hτ h0 (N := 0) (by simpa using h1)]
  simp [h0]

/-! ## Delayed Dyson–Phillips Iterates and Series -/

section DysonSeries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise recursive definition of the delayed Dyson–Phillips iterates $S_n(t, n\tau) x$
(extended by `0` for `t < n * τ`). -/
def dysonTermApply (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) : ℕ → ℝ → X → X
  | 0, t, x => if t < 0 then 0 else T.realOperator t x
  | n + 1, t, x =>
    if t < ((n + 1 : ℕ) : ℝ) * τ then 0
    else ∫ s in (((n + 1 : ℕ) : ℝ) * τ)..t,
      T.realOperator (t - s) (A₁ (dysonTermApply T A₁ τ n (s - τ) x))

/-- Unfolding lemma for `dysonTermApply` at `n = 0`. -/
@[simp]
theorem dysonTermApply_zero (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ t : ℝ) (x : X) :
    dysonTermApply T A₁ τ 0 t x = if t < 0 then 0 else T.realOperator t x := by rfl

/-- Unfolding lemma for `dysonTermApply` at `n + 1`. -/
theorem dysonTermApply_succ (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (n : ℕ) (t : ℝ) (x : X) :
    dysonTermApply T A₁ τ (n + 1) t x =
      if t < ((n + 1 : ℕ) : ℝ) * τ then 0
      else ∫ s in (((n + 1 : ℕ) : ℝ) * τ)..t,
        T.realOperator (t - s) (A₁ (dysonTermApply T A₁ τ n (s - τ) x)) := by rfl

/-- `dysonTermApply` vanishes for `t < n * τ`. -/
theorem dysonTermApply_of_lt (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (n : ℕ) {t : ℝ} (ht : t < (n : ℝ) * τ) (x : X) :
    dysonTermApply T A₁ τ n t x = 0 := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at ht
    simp [dysonTermApply_zero, ht]
  | succ n =>
    simp only [dysonTermApply_succ, ht, ite_true]

/-- `dysonTermApply` at `t = (n + 1) * τ` vanishes for `n + 1 ≥ 1`. -/
theorem dysonTermApply_succ_self (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (n : ℕ) (x : X) :
    dysonTermApply T A₁ τ (n + 1) (((n + 1 : ℕ) : ℝ) * τ) x = 0 := by
  rw [dysonTermApply_succ, ite_eq_right (fun h => absurd h (lt_irrefl _)),
    intervalIntegral.integral_same]

variable [CompleteSpace X]

/-- Joint strong continuity of `dysonTermApply T A₁ τ n t x` on `t ≥ n * τ` and exponential
growth estimate, proved simultaneously by induction on `n`. -/
private theorem dysonTermApply_props (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ ω M : ℝ} (hb : T.HasGrowthBound ω M) (n : ℕ) :
    (∀ x : X, ContinuousOn (fun t => dysonTermApply T A₁ τ n t x) (Set.Ici ((n : ℝ) * τ))) ∧
    (∀ t, ∀ x y : X,
      dysonTermApply T A₁ τ n t (x + y) =
        dysonTermApply T A₁ τ n t x + dysonTermApply T A₁ τ n t y) ∧
    (∀ t, ∀ (c : ℝ) (x : X),
      dysonTermApply T A₁ τ n t (c • x) = c • dysonTermApply T A₁ τ n t x) ∧
    (∀ t, (n : ℝ) * τ ≤ t → ∀ x : X,
      ‖dysonTermApply T A₁ τ n t x‖ ≤
        M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n *
          ((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * Real.exp (ω * t) * ‖x‖) := by
  induction n with
  | zero =>
    refine ⟨fun x => ?_, fun t x y => ?_, fun t c x => ?_, fun t ht x => ?_⟩
    · simp only [Nat.cast_zero, zero_mul]
      have h0 : ContinuousOn (fun t : ℝ => T.realOperator t x) (Set.Ici 0) :=
        T.continuousOn_realOperator_apply continuousOn_id continuousOn_const
      refine h0.congr fun t ht => ?_
      have hnot : ¬ t < 0 := not_lt.mpr ht
      simp [dysonTermApply_zero, hnot]
    · by_cases ht : t < 0
      · simp [ht]
      · simp [ht, map_add]
    · by_cases ht : t < 0
      · simp [ht]
      · simp [ht, map_smul]
    · simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one] at ht ⊢
      have hnot : ¬ t < 0 := not_lt.mpr ht
      simp only [dysonTermApply_zero, hnot, ite_false]
      calc ‖T.realOperator t x‖ ≤ ‖T.realOperator t‖ * ‖x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * Real.exp (ω * t)) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg x)
  | succ n ih =>
    rcases ih with ⟨hcont_n, hadd_n, hsmul_n, hbound_n⟩
    have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
    have hint_cont : ∀ (t : ℝ), ((n + 1 : ℕ) : ℝ) * τ ≤ t → ∀ x : X,
        ContinuousOn (fun s => T.realOperator (t - s) (A₁ (dysonTermApply T A₁ τ n (s - τ) x)))
          (Set.Icc (((n + 1 : ℕ) : ℝ) * τ) t) := by
      intro t _ x
      have hsub : ContinuousOn (fun s => dysonTermApply T A₁ τ n (s - τ) x)
          (Set.Icc (((n + 1 : ℕ) : ℝ) * τ) t) := by
        refine (hcont_n x).comp (continuousOn_id.sub continuousOn_const) fun s hs => ?_
        have hs1 : ((n + 1 : ℕ) : ℝ) * τ ≤ s := hs.1
        change (n : ℝ) * τ ≤ s - τ
        push_cast at hs1; linarith
      exact T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
        (A₁.continuous.comp_continuousOn hsub)
    have hint_int : ∀ (t : ℝ), ((n + 1 : ℕ) : ℝ) * τ ≤ t → ∀ x : X,
        IntervalIntegrable
          (fun s => T.realOperator (t - s) (A₁ (dysonTermApply T A₁ τ n (s - τ) x)))
          volume (((n + 1 : ℕ) : ℝ) * τ) t := fun t ht x =>
      (hint_cont t ht x).intervalIntegrable_of_Icc ht
    have hbound_succ : ∀ t, ((n + 1 : ℕ) : ℝ) * τ ≤ t → ∀ x : X,
        ‖dysonTermApply T A₁ τ (n + 1) t x‖ ≤
          M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ (n + 1) *
            ((t - ((n + 1 : ℕ) : ℝ) * τ) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
            Real.exp (ω * t) * ‖x‖ := by
      intro t ht x
      have hnot : ¬ t < ((n + 1 : ℕ) : ℝ) * τ := not_lt.mpr ht
      simp only [dysonTermApply_succ, hnot, ite_false]
      set a := ((n + 1 : ℕ) : ℝ) * τ
      set C := M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ (n + 1) * Real.exp (ω * t) * ‖x‖
      have hpoint : ∀ s ∈ Set.Icc a t,
          ‖T.realOperator (t - s) (A₁ (dysonTermApply T A₁ τ n (s - τ) x))‖ ≤
            C * ((s - a) ^ n / (n.factorial : ℝ)) := by
        intro s hs
        have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
        have hsn : (n : ℝ) * τ ≤ s - τ := by
          have hs1 : a ≤ s := hs.1
          simp only [a, Nat.cast_add, Nat.cast_one] at hs1
          linarith
        have hsub_eq : s - τ - (n : ℝ) * τ = s - a := by
          simp only [a, Nat.cast_add, Nat.cast_one]; ring
        have hexp_eq : Real.exp (ω * (t - s)) * Real.exp (ω * (s - τ)) =
            Real.exp (-ω * τ) * Real.exp (ω * t) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc ‖T.realOperator (t - s) (A₁ (dysonTermApply T A₁ τ n (s - τ) x))‖
            ≤ ‖T.realOperator (t - s)‖ * ‖A₁ (dysonTermApply T A₁ τ n (s - τ) x)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (M * Real.exp (ω * (t - s))) * (‖A₁‖ * ‖dysonTermApply T A₁ τ n (s - τ) x‖) := by
              gcongr
              · exact hb.bound (t - s) hts
              · exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ (M * Real.exp (ω * (t - s))) *
                (‖A₁‖ * (M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n *
                  ((s - τ - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) *
                  Real.exp (ω * (s - τ)) * ‖x‖)) := by
              gcongr
              exact hbound_n (s - τ) hsn x
          _ = C * ((s - a) ^ n / (n.factorial : ℝ)) := by
              rw [hsub_eq]
              simp only [C, pow_succ]
              calc M * Real.exp (ω * (t - s)) *
                    (‖A₁‖ * (M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n *
                      ((s - a) ^ n / (n.factorial : ℝ)) * Real.exp (ω * (s - τ)) * ‖x‖))
                  = M * ((M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n * (M * ‖A₁‖)) *
                      (Real.exp (ω * (t - s)) * Real.exp (ω * (s - τ))) *
                      ‖x‖ * ((s - a) ^ n / (n.factorial : ℝ)) := by ring
                _ = M * ((M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n * (M * ‖A₁‖)) *
                      (Real.exp (-ω * τ) * Real.exp (ω * t)) *
                      ‖x‖ * ((s - a) ^ n / (n.factorial : ℝ)) := by rw [hexp_eq]
                _ = M * ((M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n * (M * ‖A₁‖ * Real.exp (-ω * τ))) *
                      Real.exp (ω * t) * ‖x‖ * ((s - a) ^ n / (n.factorial : ℝ)) := by ring
      have hmono : ‖∫ s in a..t,
            T.realOperator (t - s) (A₁ (dysonTermApply T A₁ τ n (s - τ) x))‖ ≤
          ∫ s in a..t, C * ((s - a) ^ n / (n.factorial : ℝ)) := by
        calc ‖∫ s in a..t,
              T.realOperator (t - s) (A₁ (dysonTermApply T A₁ τ n (s - τ) x))‖
            ≤ ∫ s in a..t,
              ‖T.realOperator (t - s) (A₁ (dysonTermApply T A₁ τ n (s - τ) x))‖ :=
              intervalIntegral.norm_integral_le_integral_norm ht
          _ ≤ ∫ s in a..t, C * ((s - a) ^ n / (n.factorial : ℝ)) := by
              refine intervalIntegral.integral_mono_on ht
                ((hint_int t ht x).norm) ?_ hpoint
              exact (continuous_const.mul
                (((continuous_id.sub continuous_const).pow n).div_const _)).intervalIntegrable _ _
      have hint_eval : ∫ s in a..t, C * ((s - a) ^ n / (n.factorial : ℝ)) =
          C * ((t - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
          intervalIntegral.integral_comp_sub_right (fun u => u ^ n) a, sub_self, integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one]
        field_simp
      rw [hint_eval] at hmono
      calc ‖∫ s in a..t, T.realOperator (t - s) (A₁ (dysonTermApply T A₁ τ n (s - τ) x))‖
          ≤ C * ((t - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) := hmono
        _ = M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ (n + 1) *
              ((t - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) * Real.exp (ω * t) * ‖x‖ := by
            simp only [C]; ring
    have hadd_succ : ∀ t x y,
        dysonTermApply T A₁ τ (n + 1) t (x + y) =
          dysonTermApply T A₁ τ (n + 1) t x + dysonTermApply T A₁ τ (n + 1) t y := by
      intro t x y
      by_cases ht : t < ((n + 1 : ℕ) : ℝ) * τ
      · rw [dysonTermApply_of_lt T A₁ τ (n + 1) ht, dysonTermApply_of_lt T A₁ τ (n + 1) ht,
          dysonTermApply_of_lt T A₁ τ (n + 1) ht, add_zero]
      · push Not at ht
        simp only [dysonTermApply_succ, not_lt.mpr ht, ite_false]
        simp_rw [hadd_n, map_add]
        exact intervalIntegral.integral_add (hint_int t ht x) (hint_int t ht y)
    have hsmul_succ : ∀ t (c : ℝ) (x : X),
        dysonTermApply T A₁ τ (n + 1) t (c • x) = c • dysonTermApply T A₁ τ (n + 1) t x := by
      intro t c x
      by_cases ht : t < ((n + 1 : ℕ) : ℝ) * τ
      · rw [dysonTermApply_of_lt T A₁ τ (n + 1) ht, dysonTermApply_of_lt T A₁ τ (n + 1) ht,
          smul_zero]
      · push Not at ht
        simp only [dysonTermApply_succ, not_lt.mpr ht, ite_false]
        simp_rw [hsmul_n, map_smul]
        exact intervalIntegral.integral_smul c _
    have hcont_succ : ∀ x : X,
        ContinuousOn (fun t => dysonTermApply T A₁ τ (n + 1) t x)
          (Set.Ici (((n + 1 : ℕ) : ℝ) * τ)) := by
      intro x
      set a := ((n + 1 : ℕ) : ℝ) * τ
      intro t₀ ht₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      set R := t₀ + 1
      have haR : a ≤ R := by linarith [ht₀.out]
      have hA1_cont : ContinuousOn (fun s => A₁ (dysonTermApply T A₁ τ n (s - τ) x))
          (Set.Icc a R) := by
        refine A₁.continuous.comp_continuousOn
          ((hcont_n x).comp (continuousOn_id.sub continuousOn_const) fun s hs => ?_)
        have hs1 : a ≤ s := hs.1
        change (n : ℝ) * τ ≤ s - τ
        simp only [a, Nat.cast_add, Nat.cast_one] at hs1; linarith
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA1_cont
      set K' := max K 0
      set M_T := M * Real.exp (max ω 0 * (R - a))
      have hM_T_pos : 0 < M_T := mul_pos (lt_of_lt_of_le zero_lt_one hb.one_le) (Real.exp_pos _)
      have hjoint : ContinuousOn
          (fun p : ℝ × ℝ => T.realOperator (p.1 - p.2) (A₁ (dysonTermApply T A₁ τ n (p.2 - τ) x)))
          (Set.Icc a R ×ˢ Set.Icc a R) := by
        refine T.continuousOn_realOperator_apply
          (continuousOn_fst.sub continuousOn_snd) (hA1_cont.comp continuousOn_snd fun _ hp => hp.2)
      have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hjoint
      rw [Metric.uniformContinuousOn_iff] at hunif
      set L := max (t₀ - a) 1
      have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif (ε / (2 * L)) (div_pos hε (by positivity))
      set δ₂ := ε / (2 * (M_T * K' + 1))
      have hδ₂_pos : 0 < δ₂ := div_pos hε (by positivity)
      refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁_pos hδ₂_pos) zero_lt_one, fun t ht hdist => ?_⟩
      have ht_ge : a ≤ t := ht
      have ht_le_R : t ≤ R := by
        have : |t - t₀| < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
        linarith [(abs_lt.mp this).2]
      have ht₀_le_R : t₀ ≤ R := by linarith
      have hdist1 : |t - t₀| < δ₁ :=
        lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
      have hdist2 : |t - t₀| < δ₂ :=
        lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
      have hnot_t : ¬ t < a := not_lt.mpr ht_ge
      have hnot_t₀ : ¬ t₀ < a := not_lt.mpr ht₀
      rw [dist_eq_norm, dysonTermApply_succ, dysonTermApply_succ]
      simp only [show ((n + 1 : ℕ) : ℝ) * τ = a from rfl, hnot_t, hnot_t₀, ite_false]
      set f := fun r s => T.realOperator (r - s) (A₁ (dysonTermApply T A₁ τ n (s - τ) x))
      have hsplit : (∫ s in a..t, f t s) - (∫ s in a..t₀, f t₀ s) =
          (∫ s in a..t₀, (f t s - f t₀ s)) + (∫ s in t₀..t, f t s) := by
        have hft_int_at₀ : IntervalIntegrable (f t) volume a t₀ := by
          refine (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
            (hA1_cont.mono (Set.Icc_subset_Icc_right ht₀_le_R))).intervalIntegrable_of_Icc ht₀
        have hft_int_t₀t : IntervalIntegrable (f t) volume t₀ t := by
          have hsub : Set.uIcc t₀ t ⊆ Set.Icc a R := by
            intro s hs
            exact ⟨le_trans (le_min ht₀ ht_ge) hs.1, le_trans hs.2 (max_le ht₀_le_R ht_le_R)⟩
          exact (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
            (hA1_cont.mono hsub)).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hft_int_at₀ hft_int_t₀t,
          intervalIntegral.integral_sub hft_int_at₀ (hint_int t₀ ht₀ x)]
        abel
      rw [hsplit]
      have h1 : ‖∫ s in a..t₀, (f t s - f t₀ s)‖ ≤ (ε / (2 * L)) * (t₀ - a) := by
        have hbound_diff : ∀ s ∈ Set.uIoc a t₀, ‖f t s - f t₀ s‖ ≤ ε / (2 * L) := by
          intro s hs
          rw [Set.uIoc_of_le ht₀] at hs
          have hp1 : (t, s) ∈ Set.Icc a R ×ˢ Set.Icc a R :=
            ⟨⟨ht_ge, ht_le_R⟩, ⟨hs.1.le, le_trans hs.2 ht₀_le_R⟩⟩
          have hp2 : (t₀, s) ∈ Set.Icc a R ×ˢ Set.Icc a R :=
            ⟨⟨ht₀, ht₀_le_R⟩, ⟨hs.1.le, le_trans hs.2 ht₀_le_R⟩⟩
          have hdp : dist (t, s) (t₀, s) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
            exact hdist1
          rw [← dist_eq_norm]
          exact (hδ₁ (t, s) hp1 (t₀, s) hp2 hdp).le
        have hle' := intervalIntegral.norm_integral_le_of_norm_le_const hbound_diff
        rwa [abs_of_nonneg (sub_nonneg.mpr ht₀)] at hle'
      have h1' : (ε / (2 * L)) * (t₀ - a) ≤ ε / 2 := by
        calc (ε / (2 * L)) * (t₀ - a) ≤ (ε / (2 * L)) * L :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
          _ = ε / 2 := by field_simp [hL_pos.ne']
      have h2 : ‖∫ s in t₀..t, f t s‖ ≤ (M_T * K') * |t - t₀| := by
        have hbound_f : ∀ s ∈ Set.uIoc t₀ t, ‖f t s‖ ≤ M_T * K' := by
          intro s hs
          have hs_mem : s ∈ Set.Icc a R := by
            have hs' := Set.uIoc_subset_uIcc hs
            exact ⟨le_trans (le_min ht₀ ht_ge) hs'.1, le_trans hs'.2 (max_le ht₀_le_R ht_le_R)⟩
          have hT_le : ‖T.realOperator (t - s)‖ ≤ M_T := by
            by_cases hts : 0 ≤ t - s
            · exact hb.norm_le_mul_exp_max_zero_mul_of_le hts (by linarith [hs_mem.1])
            · push Not at hts
              rw [T.realOperator_of_nonpos hts.le]
              calc ‖ContinuousLinearMap.id ℝ X‖ ≤ 1 := ContinuousLinearMap.norm_id_le
                _ ≤ M := hb.one_le
                _ = M * Real.exp 0 := by rw [Real.exp_zero, mul_one]
                _ ≤ M_T := mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr (mul_nonneg (le_max_right ω 0) (sub_nonneg.mpr haR))) hM0
          calc ‖f t s‖ ≤ ‖T.realOperator (t - s)‖ * ‖A₁ (dysonTermApply T A₁ τ n (s - τ) x)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ M_T * K' := mul_le_mul hT_le ((hK s hs_mem).trans (le_max_left _ _))
                (norm_nonneg _) hM_T_pos.le
        simpa [abs_sub_comm] using intervalIntegral.norm_integral_le_of_norm_le_const hbound_f
      have h2' : (M_T * K') * |t - t₀| < ε / 2 := by
        calc (M_T * K') * |t - t₀|
            ≤ (M_T * K' + 1) * |t - t₀| := by
              gcongr; linarith
          _ < (M_T * K' + 1) * δ₂ :=
              mul_lt_mul_of_pos_left hdist2 (by positivity)
          _ = ε / 2 := by
              simp only [δ₂]
              have hpos : (M_T * K' + 1 : ℝ) ≠ 0 := by positivity
              field_simp [hpos]
      calc ‖(∫ s in a..t₀, (f t s - f t₀ s)) + (∫ s in t₀..t, f t s)‖
          ≤ ‖∫ s in a..t₀, (f t s - f t₀ s)‖ + ‖∫ s in t₀..t, f t s‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (h1.trans h1') (h2.trans_lt h2')
        _ = ε := add_halves ε
    exact ⟨hcont_succ, hadd_succ, hsmul_succ, hbound_succ⟩

/-- The `n`-th delayed Dyson–Phillips operator $S_n(t, n\tau) \mathbf{1}_{t \ge n\tau} \in
\mathcal{L}(X)$ (vanishing for `t < n * τ`, or for `τ ≤ 0`). -/
def dysonTerm (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (n : ℕ) (t : ℝ) : X →L[ℝ] X :=
  if 0 < τ then
    if ht : (n : ℝ) * τ ≤ t then
      let hb := T.existsGrowthBound
      LinearMap.mkContinuous
        { toFun := dysonTermApply T A₁ τ n t
          map_add' := (dysonTermApply_props T A₁ hb.choose_spec.choose_spec n).2.1 t
          map_smul' := fun c x =>
            (dysonTermApply_props T A₁ hb.choose_spec.choose_spec n).2.2.1 t c x }
        (hb.choose_spec.choose *
          (hb.choose_spec.choose * ‖A₁‖ * Real.exp (-hb.choose * τ)) ^ n *
          ((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * Real.exp (hb.choose * t))
        ((dysonTermApply_props T A₁ hb.choose_spec.choose_spec n).2.2.2 t ht)
    else 0
  else 0

/-- Pointwise evaluation of `dysonTerm` equals `dysonTermApply` when `0 < τ`. -/
@[simp]
theorem dysonTerm_apply (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (t : ℝ) (x : X) :
    dysonTerm T A₁ τ n t x = dysonTermApply T A₁ τ n t x := by
  simp only [dysonTerm, hτ, ite_true]
  split_ifs with ht
  · rfl
  · simp [dysonTermApply_of_lt T A₁ τ n (not_le.mp ht)]

/-- `dysonTerm` vanishes for `t < n * τ`. -/
theorem dysonTerm_of_lt (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) {t : ℝ} (ht : t < (n : ℝ) * τ) :
    dysonTerm T A₁ τ n t = 0 := by
  ext x
  simp [dysonTerm_apply T A₁ hτ, dysonTermApply_of_lt T A₁ τ n ht]

/-- `dysonTerm` at `n = 0` for `t ≥ 0` is `T.realOperator t`. -/
theorem dysonTerm_zero_of_nonneg (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) {t : ℝ} (ht : 0 ≤ t) :
    dysonTerm T A₁ τ 0 t = T.realOperator t := by
  ext x
  have hnot : ¬ t < 0 := not_lt.mpr ht
  simp [dysonTerm_apply T A₁ hτ, dysonTermApply_zero, hnot]

/-- `dysonTerm` at `n + 1` and `t = (n + 1) * τ` vanishes. -/
theorem dysonTerm_succ_self (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    dysonTerm T A₁ τ (n + 1) (((n + 1 : ℕ) : ℝ) * τ) = 0 := by
  ext x
  rw [dysonTerm_apply T A₁ hτ, dysonTermApply_succ_self]
  rfl

/-- Recursive integral formula for `dysonTerm`. -/
theorem dysonTerm_succ_apply (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) {t : ℝ}
    (ht : ((n + 1 : ℕ) : ℝ) * τ ≤ t) (x : X) :
    dysonTerm T A₁ τ (n + 1) t x =
      ∫ s in (((n + 1 : ℕ) : ℝ) * τ)..t,
        T.realOperator (t - s) (A₁ (dysonTerm T A₁ τ n (s - τ) x)) := by
  have hnot : ¬ t < ((n + 1 : ℕ) : ℝ) * τ := not_lt.mpr ht
  rw [dysonTerm_apply T A₁ hτ, dysonTermApply_succ]
  simp only [hnot, ite_false]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [dysonTerm_apply T A₁ hτ]

/-- Strong continuity of `t ↦ dysonTerm T A₁ τ n t x` on `[n * τ, ∞)`. -/
theorem continuousOn_dysonTerm_apply_Ici (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (x : X) :
    ContinuousOn (fun t => dysonTerm T A₁ τ n t x) (Set.Ici ((n : ℝ) * τ)) := by
  obtain ⟨ω, M, hb⟩ := T.existsGrowthBound
  exact ((dysonTermApply_props T A₁ hb n).1 x).congr fun t _ => dysonTerm_apply T A₁ hτ n t x

/-- Strong continuity of `t ↦ dysonTerm T A₁ τ (n + 1) t x` on all of `ℝ`
(since it vanishes on `(-∞, (n + 1) * τ]` and is continuous on `[(n + 1) * τ, ∞)`). -/
theorem continuous_dysonTerm_succ_apply (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (x : X) :
    Continuous (fun t => dysonTerm T A₁ τ (n + 1) t x) := by
  set a := ((n + 1 : ℕ) : ℝ) * τ
  have h1 : ContinuousOn (fun t => dysonTerm T A₁ τ (n + 1) t x) (Set.Iic a) := by
    refine (continuousOn_const (c := (0 : X))).congr fun t ht => ?_
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [show a = ((n + 1 : ℕ) : ℝ) * τ from rfl, dysonTerm_succ_self T A₁ hτ n]
      rfl
    · simp [dysonTerm_of_lt T A₁ hτ (n + 1) hlt]
  have h2 := continuousOn_dysonTerm_apply_Ici T A₁ hτ (n + 1) x
  have hU : ContinuousOn (fun t => dysonTerm T A₁ τ (n + 1) t x) Set.univ := by
    rw [← Set.Iic_union_Ici (a := a)]
    exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici
  exact continuousOn_univ.mp hU

/-- Strong continuity of `t ↦ dysonTerm T A₁ τ n t x` on `[0, ∞)` for every `n : ℕ`. -/
theorem continuousOn_dysonTerm_apply_Ici_zero (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (x : X) :
    ContinuousOn (fun t => dysonTerm T A₁ τ n t x) (Set.Ici 0) := by
  cases n with
  | zero =>
    simpa using continuousOn_dysonTerm_apply_Ici T A₁ hτ 0 x
  | succ n =>
    exact (continuous_dysonTerm_succ_apply T A₁ hτ n x).continuousOn

/-- Exponential norm estimate for `dysonTerm`: `‖S_n(t, nτ)‖ ≤ M * (M * ‖A₁‖ * exp (-ω * τ)) ^ n
* ((t - nτ)^n / n!) * exp (ω * t)`. -/
theorem norm_dysonTerm_le (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ ω M : ℝ} (hτ : 0 < τ) (hb : T.HasGrowthBound ω M) (n : ℕ)
    {t : ℝ} (ht : (n : ℝ) * τ ≤ t) :
    ‖dysonTerm T A₁ τ n t‖ ≤
      M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n *
        ((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * Real.exp (ω * t) := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  have hC : 0 ≤ M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n *
      ((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * Real.exp (ω * t) := by
    have hts : 0 ≤ t - (n : ℝ) * τ := sub_nonneg.mpr ht
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  rw [dysonTerm_apply T A₁ hτ]
  exact (dysonTermApply_props T A₁ hb n).2.2.2 t ht x

/-- The delayed Dyson–Phillips series: $\mathcal{S}(t; \tau) = \sum_{n=0}^{\infty} S_n(t,
n\tau)\mathbf{1}_{t \ge n\tau}$ for $t \ge 0$, and `0` for $t < 0$. -/
def dysonSeries (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (t : ℝ) : X →L[ℝ] X :=
  if t < 0 then 0 else ∑' n : ℕ, dysonTerm T A₁ τ n t

/-- Unfolding lemma for `dysonSeries`. -/
theorem dysonSeries_def (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ t : ℝ) :
    dysonSeries T A₁ τ t = if t < 0 then 0 else ∑' n : ℕ, dysonTerm T A₁ τ n t := by rfl

/-- `dysonSeries T A₁ τ t = 0` for `t < 0`. -/
@[simp]
theorem dysonSeries_of_neg (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) {t : ℝ} (ht : t < 0) :
    dysonSeries T A₁ τ t = 0 := by
  simp [dysonSeries, ht]

/-- Finite-sum collapse of `dysonSeries` on `[0, (N + 1) * τ]`: for `0 < τ` and
`0 ≤ t ≤ (N + 1) * τ`, only the terms `0 ≤ n ≤ N` can be nonzero. -/
theorem dysonSeries_eq_sum (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) {N : ℕ}
    (hN : t ≤ ((N + 1 : ℕ) : ℝ) * τ) :
    dysonSeries T A₁ τ t = ∑ n ∈ Finset.range (N + 1), dysonTerm T A₁ τ n t := by
  have hnot : ¬ t < 0 := not_lt.mpr ht
  rw [dysonSeries_def]
  simp only [hnot, ite_false]
  refine tsum_eq_sum fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rcases eq_or_lt_of_le hN with hEq | hlt'
    · rw [hEq]; exact dysonTerm_succ_self T A₁ hτ N
    · exact dysonTerm_of_lt T A₁ hτ (N + 1) hlt'
  · have hlt' : t < (n : ℝ) * τ := by
      calc t ≤ ((N + 1 : ℕ) : ℝ) * τ := hN
        _ < (n : ℝ) * τ := mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hτ
    exact dysonTerm_of_lt T A₁ hτ n hlt'

/-- `dysonSeries T A₁ τ 0 = id` for `0 < τ`. -/
@[simp]
theorem dysonSeries_zero (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) :
    dysonSeries T A₁ τ 0 = ContinuousLinearMap.id ℝ X := by
  rw [dysonSeries_eq_sum T A₁ hτ le_rfl (N := 0) (by positivity)]
  simp [dysonTerm_zero_of_nonneg T A₁ hτ le_rfl]

/-- On `[0, τ]`, `dysonSeries T A₁ τ t = T.realOperator t`. -/
theorem dysonSeries_eq_realOperator_of_Icc (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ t : ℝ} (hτ : 0 < τ) (h0 : 0 ≤ t) (h1 : t ≤ τ) :
    dysonSeries T A₁ τ t = T.realOperator t := by
  rw [dysonSeries_eq_sum T A₁ hτ h0 (N := 0) (by simpa using h1)]
  simp [dysonTerm_zero_of_nonneg T A₁ hτ h0]

/-- Strong continuity of `t ↦ dysonSeries T A₁ τ t x` on `[0, ∞)`. -/
theorem continuousOn_dysonSeries_apply (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) (x : X) :
    ContinuousOn (fun t => dysonSeries T A₁ τ t x) (Set.Ici 0) := by
  intro t₀ ht₀
  obtain ⟨N, hN⟩ := exists_nat_gt ((t₀ + 1) / τ)
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) (t₀ + 1), t ≤ ((N + 1 : ℕ) : ℝ) * τ := by
    intro t ht
    have h1 : t₀ + 1 < (N : ℝ) * τ := (div_lt_iff₀ hτ).mp hN
    have h2 : (N : ℝ) * τ ≤ ((N + 1 : ℕ) : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hτ.le
    linarith [ht.2]
  have hsum_cont : ContinuousOn
      (fun t => ∑ n ∈ Finset.range (N + 1), dysonTerm T A₁ τ n t x) (Set.Ici 0) := by
    induction N + 1 with
    | zero => simpa using continuousOn_const (c := (0 : X))
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (continuousOn_dysonTerm_apply_Ici_zero T A₁ hτ m x)
  refine (hsum_cont t₀ ht₀).congr_of_eventuallyEq ?_ ?_
  · have hmem : Set.Iio (t₀ + 1) ∈ 𝓝 t₀ := Iio_mem_nhds (by linarith)
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht1 ht0
    rw [dysonSeries_eq_sum T A₁ hτ ht0 (hle t ⟨ht0, ht1.le⟩), FunLike.coe_sum, Finset.sum_apply]
  · rw [dysonSeries_eq_sum T A₁ hτ ht₀ (hle t₀ ⟨ht₀, by linarith⟩),
      FunLike.coe_sum, Finset.sum_apply]

end DysonSeries

/-! ## Solution Predicates for Abstract Delay Evolution Equations (Section 3) -/

section SolutionPredicates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A fundamental solution $\mathcal{S}(\cdot; \tau): [-\tau, \infty) \to \mathcal{L}(X)$ of the
linear homogeneous delay evolution equation:
- initial conditions $\mathcal{S}(t; \tau) = 0$ for $-\tau \le t < 0$ and
$\mathcal{S}(0; \tau) = I$,
- strongly continuous on $[0, \infty)$,
- for every $x \in \mathcal{D}(A_0)$ and $t \ge 0$, $\mathcal{S}(t; \tau) x \in
  \mathcal{D}(A_0)$
and $t \mapsto \mathcal{S}(t; \tau) x$ has right derivative $A_0 \mathcal{S}(t; \tau) x + A_1
\mathcal{S}(t - \tau; \tau) x$ at $t$ (and two-sided derivative on $(0, \tau) \cup (\tau,
\infty)$). -/
structure IsFundamentalSolution (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (S : ℝ → X →L[ℝ] X) : Prop where
  /-- Vanishes on `[-\tau, 0)`. -/
  eq_zero_of_Ico : ∀ t, -τ ≤ t → t < 0 → S t = 0
  /-- Equals the identity at `t = 0`. -/
  eq_id_zero : S 0 = ContinuousLinearMap.id ℝ X
  /-- Strongly continuous on `[0, \infty)`. -/
  strongCont : ∀ x : X, ContinuousOn (fun t => S t x) (Set.Ici 0)
  /-- Preserves the generator domain `D(A₀)` on `[0, \infty)`. -/
  mem_domain : ∀ t, 0 ≤ t → ∀ x ∈ T.domain, S t x ∈ T.domain
  /-- Satisfies the delay differential equation in the right-derivative sense for all `t ≥ 0`
  and `x ∈ D(A₀)`. -/
  hasDerivRight : ∀ (t : ℝ) (ht : 0 ≤ t) (x : X) (hx : x ∈ T.domain),
    HasDerivWithinAt (fun s => S s x)
      (T.generator ⟨S t x, by rw [T.generator_domain]; exact mem_domain t ht x hx⟩ +
        A₁ (S (t - τ) x))
      (Set.Ici t) t
  /-- Satisfies the delay differential equation with a two-sided derivative on
  `(0, τ) ∪ (τ, ∞)` for `x ∈ D(A₀)`. -/
  hasDerivAt_of_ne : ∀ (t : ℝ) (ht : 0 < t), t ≠ τ → ∀ (x : X) (hx : x ∈ T.domain),
    HasDerivAt (fun s => S s x)
      (T.generator ⟨S t x, by rw [T.generator_domain]; exact mem_domain t ht.le x hx⟩ +
        A₁ (S (t - τ) x))
      t

/-- A mild solution $u: [-\tau, \infty) \to X$ of the linear non-homogeneous delay evolution
equation with initial history $\varphi$ and forcing term $g$. -/
structure IsMildNonHomSolution (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (φ g : ℝ → X) (u : ℝ → X) : Prop where
  /-- Continuous on `[-\tau, \infty)`. -/
  cont : ContinuousOn u (Set.Ici (-τ))
  /-- Matches initial history on `[-\tau, 0]`. -/
  init : ∀ t, -τ ≤ t → t ≤ 0 → u t = φ t
  /-- Satisfies the mild Volterra integral equation for all `t ≥ 0`. -/
  volterra : ∀ t, 0 ≤ t →
    u t = T.realOperator t (φ 0) +
      ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (A₁ (u (s - τ)) + g s)

/-- A classical (strong) solution $u: [-\tau, \infty) \to X$ of the linear non-homogeneous delay
evolution equation with initial history $\varphi$ and forcing term $g$. -/
structure IsClassicalNonHomSolution (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (φ g : ℝ → X) (u : ℝ → X) : Prop where
  /-- Continuous on `[-\tau, \infty)`. -/
  cont : ContinuousOn u (Set.Ici (-τ))
  /-- Matches initial history on `[-\tau, 0]`. -/
  init : ∀ t, -τ ≤ t → t ≤ 0 → u t = φ t
  /-- Lies in the generator domain `D(A₀)` for all `t ≥ 0`. -/
  mem_domain : ∀ t, 0 ≤ t → u t ∈ T.domain
  /-- Continuously differentiable on `[0, \infty)` satisfying the DDE. -/
  hasDeriv : ∀ (t : ℝ) (ht : 0 ≤ t),
    HasDerivWithinAt u
      (T.generator ⟨u t, by rw [T.generator_domain]; exact mem_domain t ht⟩ +
        A₁ (u (t - τ)) + g t)
      (Set.Ici 0) t
  /-- The derivative on `[0, \infty)` is continuous. -/
  contDeriv : ContinuousOn (fun t => derivWithin u (Set.Ici 0) t) (Set.Ici 0)

/-- A mild solution of the homogeneous delay evolution equation (the case `g = 0` of
`IsMildNonHomSolution`). -/
def IsMildHomSolution (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (φ u : ℝ → X) : Prop :=
  IsMildNonHomSolution T A₁ τ φ 0 u

/-- Unfolding lemma for `IsMildHomSolution`. -/
@[simp] theorem isMildHomSolution_iff (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (φ u : ℝ → X) :
    IsMildHomSolution T A₁ τ φ u ↔ IsMildNonHomSolution T A₁ τ φ 0 u :=
  Iff.rfl

/-- A classical (strong) solution of the homogeneous delay evolution equation (the case `g = 0`
of `IsClassicalNonHomSolution`). -/
def IsClassicalHomSolution (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (φ u : ℝ → X) : Prop :=
  IsClassicalNonHomSolution T A₁ τ φ 0 u

/-- Unfolding lemma for `IsClassicalHomSolution`. -/
@[simp] theorem isClassicalHomSolution_iff (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (φ u : ℝ → X) :
    IsClassicalHomSolution T A₁ τ φ u ↔ IsClassicalNonHomSolution T A₁ τ φ 0 u :=
  Iff.rfl

end SolutionPredicates

/-! ## Non-Commutative Operator Kernel $\mathcal{Q}_k(l\tau)$ (Section 4) -/

section QKernel

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The non-commutative operator kernel $\mathcal{Q}_k(l\tau) \in \mathcal{L}(X)$:
- `qOp A₀ A₁ 0 l = 0` ($\mathcal{Q}_0(l\tau) = \Theta$),
- `qOp A₀ A₁ (k + 1) 0 = A₀ ^ k` ($\mathcal{Q}_{k+1}(0) = A_0^k$),
- `qOp A₀ A₁ (k + 1) (l + 1) = ∑ m ∈ Icc (l + 1) k, A₀ ^ (k - m) * A₁ * qOp A₀ A₁ m l`.
Note that the kernel depends only on `(A₀, A₁, k, l)` and not on `τ`. -/
def qOp (A₀ A₁ : X →L[𝕜] X) : ℕ → ℕ → X →L[𝕜] X
  | 0, _ => 0
  | k + 1, 0 => A₀ ^ k
  | k + 1, l + 1 =>
    ∑ m ∈ Finset.Icc (l + 1) k, A₀ ^ (k - m) * A₁ * qOp A₀ A₁ m l

/-- `qOp A₀ A₁ 0 l = 0` ($\mathcal{Q}_0(l\tau) = \Theta$). -/
@[simp]
theorem qOp_zero_left (A₀ A₁ : X →L[𝕜] X) (l : ℕ) : qOp A₀ A₁ 0 l = 0 := by
  cases l <;> rfl

/-- `qOp A₀ A₁ (k + 1) 0 = A₀ ^ k` ($\mathcal{Q}_{k+1}(0) = A_0^k$). -/
@[simp]
theorem qOp_succ_zero (A₀ A₁ : X →L[𝕜] X) (k : ℕ) : qOp A₀ A₁ (k + 1) 0 = A₀ ^ k := by rfl

/-- Recursive definition of `qOp A₀ A₁ (k + 1) (l + 1)`. -/
theorem qOp_succ_succ (A₀ A₁ : X →L[𝕜] X) (k l : ℕ) :
    qOp A₀ A₁ (k + 1) (l + 1) =
      ∑ m ∈ Finset.Icc (l + 1) k, A₀ ^ (k - m) * A₁ * qOp A₀ A₁ m l := by rfl

/-- Lower-triangularity: `qOp A₀ A₁ (k + 1) l = 0` whenever `k < l`. -/
theorem qOp_succ_of_lt (A₀ A₁ : X →L[𝕜] X) {k l : ℕ} (h : k < l) :
    qOp A₀ A₁ (k + 1) l = 0 := by
  cases l with
  | zero => exact absurd h (Nat.not_lt_zero k)
  | succ l =>
    rw [qOp_succ_succ, Finset.Icc_eq_empty (not_le.mpr h), Finset.sum_empty]

end QKernel

end Papers.arxiv_2110_12515

end

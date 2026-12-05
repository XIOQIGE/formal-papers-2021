module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dorothy, Dipankar Maity, Daigo
   Shishika, Alexander Von Moll, "One Apollonius Circle is Enough for Many Pursuit-Evasion
   Games", arXiv:2111.09205, https://arxiv.org/abs/2111.09205. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_2111_09205.Kinematics

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Apollonius Circles, Capture Disks, and Control Geometry

This module develops the Euclidean geometry and algebraic identities for Apollonius disks,
inflated capture disks, clearance functions, control vectors, and speed-ratio monotonicity
in any real inner product space `E` (including the planar space `EuclideanSpace ℝ (Fin 2)` and
three-dimensional space `EuclideanSpace ℝ (Fin 3)`).

## Main declarations

* `apAlpha`, `apGamma`, `apBeta`: Apollonius parameters `α(ν) = (1 - ν²)⁻¹`, `γ(ν) = ν α(ν)`,
  and `β(ν) = ν² α(ν)` for speed ratio `ν ∈ [0, 1)`.
* `apCenter`, `apRadius`, `apDisk`, `apCircle`: the Apollonius center `α x_E - β x_P`, radius
  `γ ‖x_E - x_P‖`, closed disk, and boundary sphere, together with the fundamental locus
  characterizations `mem_apDisk_iff_norm_le` and `mem_interior_apDisk_iff_norm_lt`.
* `captureCenter`, `captureRadius`, `captureDisk`: the fixed inflated capture disk of radius
  `R_A(t₀) + δ` centered at `x_A(t₀)`.
* `centerShift`, `dMin`, `dMax`, `lyapV`: the center offset `y = x_A - x_C`, minimum and
  maximum clearances to `∂C`, Lyapunov function `V = d_max d_min = (R_C - R_A)² - ‖y‖²`, and
  the containment equivalence `dMin_pos_iff_apDisk_subset_interior_captureDisk`.
* `unitVec`, `zPursuer`, `zEvader`: normalized direction vectors, pursuer and evader control
  vectors, the squared-norm difference identity `norm_zPursuer_sq_sub_norm_zEvader_sq`, upper
  bounds, nonvanishing contradiction step `dMin_le_zero_of_zPursuer_eq_zero`, and continuity.
* `apDisk_subset_apDisk_of_le`, `apDisk_subset_interior_apDisk_of_lt`,
  `dist_apCenter_add_apRadius_sub`, `captureDisk_subset_interior_captureDisk_of_lt`: speed-ratio
  monotonicity and strict nesting of Apollonius and capture disks.

## Source correspondence

Formalizes the geometric setup, Lyapunov quantities, control-vector algebraic identities, and
disk nesting properties from the Main Results and Implications sections of
`arXiv:2111.09205`, generalized from `ℝ²` to an arbitrary real inner product space
`E` and verified under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2111_09205

/-! ### Section 1: Apollonius Parameters -/

/-- Apollonius center weight `α(ν) = (1 - ν²)⁻¹` for speed ratio `ν`. -/
def apAlpha (ν : ℝ) : ℝ :=
  (1 - ν ^ 2)⁻¹

/-- Apollonius radius multiplier `γ(ν) = ν * (1 - ν²)⁻¹` for speed ratio `ν`. -/
def apGamma (ν : ℝ) : ℝ :=
  ν * apAlpha ν

/-- Apollonius pursuer weight `β(ν) = ν² * (1 - ν²)⁻¹` for speed ratio `ν`. -/
def apBeta (ν : ℝ) : ℝ :=
  ν ^ 2 * apAlpha ν

/-- Definitional unfolding of `apAlpha`. -/
theorem apAlpha_def (ν : ℝ) : apAlpha ν = (1 - ν ^ 2)⁻¹ :=
  rfl

/-- Definitional unfolding of `apGamma`. -/
theorem apGamma_def (ν : ℝ) : apGamma ν = ν * apAlpha ν :=
  rfl

/-- Definitional unfolding of `apBeta`. -/
theorem apBeta_def (ν : ℝ) : apBeta ν = ν ^ 2 * apAlpha ν :=
  rfl

/-- At `ν = 0`, `apAlpha 0 = 1`. -/
@[simp, grind =]
theorem apAlpha_zero : apAlpha 0 = 1 := by
  simp [apAlpha_def]

/-- At `ν = 0`, `apGamma 0 = 0`. -/
@[simp, grind =]
theorem apGamma_zero : apGamma 0 = 0 := by
  simp [apGamma_def]

/-- At `ν = 0`, `apBeta 0 = 0`. -/
@[simp, grind =]
theorem apBeta_zero : apBeta 0 = 0 := by
  simp [apBeta_def]

/-- Expression for `apGamma` as `ν * apAlpha ν`. -/
theorem apGamma_eq_nu_mul_apAlpha (ν : ℝ) : apGamma ν = ν * apAlpha ν :=
  rfl

/-- Expression for `apBeta` as `ν * apGamma ν`. -/
theorem apBeta_eq_nu_mul_apGamma (ν : ℝ) : apBeta ν = ν * apGamma ν := by
  rw [apBeta_def, apGamma_def]
  ring

/-- Expression for `apBeta` as `ν² * apAlpha ν`. -/
theorem apBeta_eq_nu_sq_mul_apAlpha (ν : ℝ) : apBeta ν = ν ^ 2 * apAlpha ν :=
  rfl

/-- Geometric-mean relation `γ(ν)² = α(ν) β(ν)`. -/
theorem apGamma_sq (ν : ℝ) : apGamma ν ^ 2 = apAlpha ν * apBeta ν := by
  rw [apGamma_def, apBeta_def]
  ring

/-- For `ν ∈ [0, 1)`, the denominator `1 - ν²` is strictly positive. -/
theorem one_sub_sq_pos {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) : 0 < 1 - ν ^ 2 := by
  have hsq : ν ^ 2 < 1 := by nlinarith
  linarith

/-- For `ν ∈ [0, 1)`, the denominator `1 - ν²` is nonzero. -/
theorem one_sub_sq_ne_zero {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) : 1 - ν ^ 2 ≠ 0 :=
  (one_sub_sq_pos hν₀ hν₁).ne'

/-- Multiplying `apAlpha ν` by `1 - ν²` yields `1` when `1 - ν² ≠ 0`. -/
theorem one_sub_sq_mul_apAlpha {ν : ℝ} (hν : 1 - ν ^ 2 ≠ 0) :
    (1 - ν ^ 2) * apAlpha ν = 1 := by
  rw [apAlpha_def]
  exact mul_inv_cancel₀ hν

/-- Multiplying `apGamma ν` by `1 - ν²` yields `ν` when `1 - ν² ≠ 0`. -/
theorem one_sub_sq_mul_apGamma {ν : ℝ} (hν : 1 - ν ^ 2 ≠ 0) :
    (1 - ν ^ 2) * apGamma ν = ν := by
  rw [apGamma_def, mul_left_comm, one_sub_sq_mul_apAlpha hν, mul_one]

/-- Multiplying `apBeta ν` by `1 - ν²` yields `ν²` when `1 - ν² ≠ 0`. -/
theorem one_sub_sq_mul_apBeta {ν : ℝ} (hν : 1 - ν ^ 2 ≠ 0) :
    (1 - ν ^ 2) * apBeta ν = ν ^ 2 := by
  rw [apBeta_def, mul_left_comm, one_sub_sq_mul_apAlpha hν, mul_one]

/-- Difference `α(ν) - β(ν) = 1` whenever `1 - ν² ≠ 0`. -/
theorem apAlpha_sub_apBeta_of_ne {ν : ℝ} (hν : 1 - ν ^ 2 ≠ 0) :
    apAlpha ν - apBeta ν = 1 := by
  rw [apBeta_def, ← one_sub_mul, apAlpha_def]
  exact mul_inv_cancel₀ hν

/-- Difference `α(ν) - β(ν) = 1` for `ν ∈ [0, 1)`. -/
theorem apAlpha_sub_apBeta {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) :
    apAlpha ν - apBeta ν = 1 :=
  apAlpha_sub_apBeta_of_ne (one_sub_sq_ne_zero hν₀ hν₁)

/-- Identity `α(ν) = 1 + β(ν)` for `ν ∈ [0, 1)`. -/
theorem apAlpha_eq_one_add_apBeta {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) :
    apAlpha ν = 1 + apBeta ν := by
  linarith [apAlpha_sub_apBeta hν₀ hν₁]

/-- Positivity `0 < α(ν)` for `ν ∈ [0, 1)`. -/
theorem apAlpha_pos {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) : 0 < apAlpha ν := by
  rw [apAlpha_def]
  exact inv_pos.mpr (one_sub_sq_pos hν₀ hν₁)

/-- Lower bound `1 ≤ α(ν)` for `ν ∈ [0, 1)`. -/
theorem one_le_apAlpha {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) : 1 ≤ apAlpha ν := by
  rw [apAlpha_def, one_le_inv₀ (one_sub_sq_pos hν₀ hν₁)]
  nlinarith

/-- Nonnegativity `0 ≤ β(ν)` for `ν ∈ [0, 1)`. -/
theorem apBeta_nonneg {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) : 0 ≤ apBeta ν := by
  rw [apBeta_def]
  exact mul_nonneg (sq_nonneg ν) (apAlpha_pos hν₀ hν₁).le

/-- Strict positivity `0 < β(ν)` for `ν ∈ (0, 1)`. -/
theorem apBeta_pos {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) : 0 < apBeta ν := by
  rw [apBeta_def]
  exact mul_pos (sq_pos_of_pos hν₀) (apAlpha_pos hν₀.le hν₁)

/-- Nonnegativity `0 ≤ γ(ν)` for `ν ∈ [0, 1)`. -/
theorem apGamma_nonneg {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) : 0 ≤ apGamma ν := by
  rw [apGamma_def]
  exact mul_nonneg hν₀ (apAlpha_pos hν₀ hν₁).le

/-- Strict positivity `0 < γ(ν)` for `ν ∈ (0, 1)`. -/
theorem apGamma_pos {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) : 0 < apGamma ν := by
  rw [apGamma_def]
  exact mul_pos hν₀ (apAlpha_pos hν₀.le hν₁)

/-- Ordering `β(ν) ≤ γ(ν)` for `ν ∈ [0, 1)`. -/
theorem apBeta_le_apGamma {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) : apBeta ν ≤ apGamma ν := by
  rw [apBeta_def, apGamma_def]
  have hν : ν ^ 2 ≤ ν := by nlinarith
  exact mul_le_mul_of_nonneg_right hν (apAlpha_pos hν₀ hν₁).le

/-- Ordering `γ(ν) ≤ α(ν)` for `ν ∈ [0, 1)`. -/
theorem apGamma_le_apAlpha {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) : apGamma ν ≤ apAlpha ν := by
  rw [apGamma_def]
  exact mul_le_of_le_one_left (apAlpha_pos hν₀ hν₁).le hν₁.le

/-- Ordering `β(ν) ≤ α(ν)` for `ν ∈ [0, 1)`. -/
theorem apBeta_le_apAlpha {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) : apBeta ν ≤ apAlpha ν :=
  (apBeta_le_apGamma hν₀ hν₁).trans (apGamma_le_apAlpha hν₀ hν₁)

/-- Exact identity `α(ν) - γ(ν) = (1 + ν)⁻¹` for `ν ≠ 1`. -/
theorem apAlpha_sub_apGamma {ν : ℝ} (hν : ν ≠ 1) : apAlpha ν - apGamma ν = (1 + ν)⁻¹ := by
  rw [apGamma_def, apAlpha_def]
  by_cases h1 : 1 + ν = 0
  · have hνm : ν = -1 := by linarith
    subst hνm
    norm_num
  · have hsub : 1 - ν ≠ 0 := sub_ne_zero.mpr hν.symm
    have hsq : 1 - ν ^ 2 ≠ 0 := by
      have : 1 - ν ^ 2 = (1 - ν) * (1 + ν) := by ring
      rw [this]
      exact mul_ne_zero hsub h1
    field_simp
    ring

/-- Exact identity `α(ν) + γ(ν) = (1 - ν)⁻¹` for `ν ≠ -1`. -/
theorem apAlpha_add_apGamma {ν : ℝ} (hν : ν ≠ -1) : apAlpha ν + apGamma ν = (1 - ν)⁻¹ := by
  rw [apGamma_def, apAlpha_def]
  by_cases h1 : 1 - ν = 0
  · have hν1 : ν = 1 := by linarith
    subst hν1
    norm_num
  · have hadd : 1 + ν ≠ 0 := by
      intro h
      exact hν (by linarith)
    have hsq : 1 - ν ^ 2 ≠ 0 := by
      have : 1 - ν ^ 2 = (1 - ν) * (1 + ν) := by ring
      rw [this]
      exact mul_ne_zero h1 hadd
    field_simp
    ring

/-- Quadratic identity `α(ν)² - γ(ν)² = α(ν)` for `ν ∈ [0, 1)`. -/
theorem apAlpha_sq_sub_apGamma_sq {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) :
    apAlpha ν ^ 2 - apGamma ν ^ 2 = apAlpha ν := by
  rw [apGamma_def]
  have h1 : (1 - ν ^ 2) * apAlpha ν = 1 := one_sub_sq_mul_apAlpha (one_sub_sq_ne_zero hν₀ hν₁)
  calc
    apAlpha ν ^ 2 - (ν * apAlpha ν) ^ 2 = ((1 - ν ^ 2) * apAlpha ν) * apAlpha ν := by ring
    _ = apAlpha ν := by rw [h1, one_mul]

/-- Monotonicity of `α` on `[0, 1)`. -/
theorem apAlpha_le_apAlpha {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (hle : ν₁ ≤ ν₂) (h₂ : ν₂ < 1) :
    apAlpha ν₁ ≤ apAlpha ν₂ := by
  rw [apAlpha_def, apAlpha_def]
  refine inv_anti₀ (one_sub_sq_pos (h₁.trans hle) h₂) ?_
  nlinarith

/-- Strict monotonicity of `α` on `[0, 1)`. -/
theorem apAlpha_lt_apAlpha {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (hlt : ν₁ < ν₂) (h₂ : ν₂ < 1) :
    apAlpha ν₁ < apAlpha ν₂ := by
  rw [apAlpha_def, apAlpha_def]
  refine inv_strictAnti₀ (one_sub_sq_pos (h₁.trans hlt.le) h₂) ?_
  nlinarith

/-- Monotonicity of `γ` on `[0, 1)`. -/
theorem apGamma_le_apGamma {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (hle : ν₁ ≤ ν₂) (h₂ : ν₂ < 1) :
    apGamma ν₁ ≤ apGamma ν₂ := by
  rw [apGamma_def, apGamma_def]
  exact mul_le_mul hle (apAlpha_le_apAlpha h₁ hle h₂) (apAlpha_pos h₁ (hle.trans_lt h₂)).le
    (h₁.trans hle)

/-- Strict monotonicity of `γ` on `[0, 1)`. -/
theorem apGamma_lt_apGamma {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (hlt : ν₁ < ν₂) (h₂ : ν₂ < 1) :
    apGamma ν₁ < apGamma ν₂ := by
  rw [apGamma_def, apGamma_def]
  have hα₁ : 0 < apAlpha ν₁ := apAlpha_pos h₁ (hlt.trans h₂)
  have hα₂ : 0 < apAlpha ν₂ := apAlpha_pos (h₁.trans hlt.le) h₂
  have hαle : apAlpha ν₁ ≤ apAlpha ν₂ := apAlpha_le_apAlpha h₁ hlt.le h₂
  nlinarith

/-- Monotonicity of `β` on `[0, 1)`. -/
theorem apBeta_le_apBeta {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (hle : ν₁ ≤ ν₂) (h₂ : ν₂ < 1) :
    apBeta ν₁ ≤ apBeta ν₂ := by
  rw [apBeta_eq_nu_mul_apGamma, apBeta_eq_nu_mul_apGamma]
  exact mul_le_mul hle (apGamma_le_apGamma h₁ hle h₂) (apGamma_nonneg h₁ (hle.trans_lt h₂))
    (h₁.trans hle)

/-- Strict monotonicity of `β` on `[0, 1)`. -/
theorem apBeta_lt_apBeta {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (hlt : ν₁ < ν₂) (h₂ : ν₂ < 1) :
    apBeta ν₁ < apBeta ν₂ := by
  rw [apBeta_eq_nu_mul_apGamma, apBeta_eq_nu_mul_apGamma]
  have hg₁ : 0 ≤ apGamma ν₁ := apGamma_nonneg h₁ (hlt.trans h₂)
  have hg₂ : 0 < apGamma ν₂ := apGamma_pos (h₁.trans_lt hlt) h₂
  have hgle : apGamma ν₁ ≤ apGamma ν₂ := apGamma_le_apGamma h₁ hlt.le h₂
  nlinarith

/-- Exact parameter clearance identity
`γ(ν₂) - (α(ν₂) - α(ν₁) + γ(ν₁)) = (ν₂ - ν₁) / ((1 + ν₁)(1 + ν₂))`. -/
theorem apGamma_sub_apAlpha_diff {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (h₁' : ν₁ < 1)
    (h₂ : 0 ≤ ν₂) (h₂' : ν₂ < 1) :
    apGamma ν₂ - (apAlpha ν₂ - apAlpha ν₁ + apGamma ν₁) =
      (ν₂ - ν₁) / ((1 + ν₁) * (1 + ν₂)) := by
  have hsub₁ := apAlpha_sub_apGamma h₁'.ne
  have hsub₂ := apAlpha_sub_apGamma h₂'.ne
  have hpos₁ : 0 < 1 + ν₁ := by linarith
  have hpos₂ : 0 < 1 + ν₂ := by linarith
  calc
    apGamma ν₂ - (apAlpha ν₂ - apAlpha ν₁ + apGamma ν₁)
        = (apAlpha ν₁ - apGamma ν₁) - (apAlpha ν₂ - apGamma ν₂) := by ring
    _ = (1 + ν₁)⁻¹ - (1 + ν₂)⁻¹ := by rw [hsub₁, hsub₂]
    _ = (ν₂ - ν₁) / ((1 + ν₁) * (1 + ν₂)) := by
        field_simp [hpos₁.ne', hpos₂.ne']
        ring

/-! ### Section 2: Apollonius Center, Radius, Disk, and Circle -/

section RadiusDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Radius of the Apollonius disk `R_A(ν) = γ(ν) ‖x_E - x_P‖`. -/
def apRadius (ν : ℝ) (xE xP : E) : ℝ :=
  apGamma ν * ‖xE - xP‖

/-- Definitional unfolding of `apRadius`. -/
theorem apRadius_def (ν : ℝ) (xE xP : E) :
    apRadius ν xE xP = apGamma ν * ‖xE - xP‖ :=
  rfl

/-- At `ν = 0`, the Apollonius radius is `0`. -/
@[simp, grind =]
theorem apRadius_zero (xE xP : E) : apRadius 0 xE xP = 0 := by
  simp [apRadius_def]

/-- When `x_E = x_P`, the Apollonius radius is `0`. -/
@[simp, grind =]
theorem apRadius_self (ν : ℝ) (x : E) : apRadius ν x x = 0 := by
  simp [apRadius_def]

/-- Nonnegativity of `apRadius` for `ν ∈ [0, 1)`. -/
theorem apRadius_nonneg {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE xP : E) :
    0 ≤ apRadius ν xE xP :=
  mul_nonneg (apGamma_nonneg hν₀ hν₁) (norm_nonneg _)

/-- Strict positivity of `apRadius` for `ν ∈ (0, 1)` and distinct agents. -/
theorem apRadius_pos {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) {xE xP : E} (hne : xE ≠ xP) :
    0 < apRadius ν xE xP :=
  mul_pos (apGamma_pos hν₀ hν₁) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))

/-- Characterization of strictly positive `apRadius` for `ν ∈ [0, 1)`. -/
theorem apRadius_pos_iff {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) {xE xP : E} :
    0 < apRadius ν xE xP ↔ 0 < ν ∧ xE ≠ xP := by
  rw [apRadius_def]
  constructor
  · intro h
    rcases mul_pos_iff.mp h with ⟨hγ, hr⟩ | ⟨hγ, _⟩
    · refine ⟨?_, sub_ne_zero.mp (norm_pos_iff.mp hr)⟩
      by_contra hν
      have h0 : ν = 0 := le_antisymm (not_lt.mp hν) hν₀
      subst h0
      simp at hγ
    · exfalso
      linarith [apGamma_nonneg hν₀ hν₁]
  · rintro ⟨hν, hne⟩
    exact apRadius_pos hν hν₁ hne

/-- Radius `R_C = R_A(t₀) + δ` of the fixed capture disk. -/
def captureRadius (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) : ℝ :=
  apRadius ν xE₀ xP₀ + δ

/-- Definitional unfolding of `captureRadius`. -/
theorem captureRadius_def (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) :
    captureRadius ν xE₀ xP₀ δ = apRadius ν xE₀ xP₀ + δ :=
  rfl

/-- Strict positivity of the capture radius `R_C = R_A(t₀) + δ` for `ν ∈ [0, 1)` and `δ > 0`. -/
theorem captureRadius_pos {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE₀ xP₀ : E)
    {δ : ℝ} (hδ : 0 < δ) : 0 < captureRadius ν xE₀ xP₀ δ := by
  rw [captureRadius_def]
  linarith [apRadius_nonneg hν₀ hν₁ xE₀ xP₀]

/-- Continuity of `apRadius` in `(x_E, x_P)`. -/
theorem continuous_apRadius (ν : ℝ) : Continuous (fun p : E × E => apRadius ν p.1 p.2) := by
  change Continuous (fun p : E × E => apGamma ν * ‖p.1 - p.2‖)
  exact continuous_const.mul (continuous_fst.sub continuous_snd).norm

end RadiusDefs

section NormedGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Center of the Apollonius disk `x_A(ν) = α(ν) x_E - β(ν) x_P`. -/
def apCenter (ν : ℝ) (xE xP : E) : E :=
  apAlpha ν • xE - apBeta ν • xP

/-- Closed Apollonius disk `{x | dist x (apCenter ν xE xP) ≤ apRadius ν xE xP}`. -/
def apDisk (ν : ℝ) (xE xP : E) : Set E :=
  Metric.closedBall (apCenter ν xE xP) (apRadius ν xE xP)

/-- Boundary Apollonius circle/sphere `{x | dist x (apCenter ν xE xP) = apRadius ν xE xP}`. -/
def apCircle (ν : ℝ) (xE xP : E) : Set E :=
  Metric.sphere (apCenter ν xE xP) (apRadius ν xE xP)

/-- Definitional unfolding of `apCenter`. -/
theorem apCenter_def (ν : ℝ) (xE xP : E) :
    apCenter ν xE xP = apAlpha ν • xE - apBeta ν • xP :=
  rfl

/-- Definitional unfolding of `apDisk`. -/
theorem apDisk_def (ν : ℝ) (xE xP : E) :
    apDisk ν xE xP = Metric.closedBall (apCenter ν xE xP) (apRadius ν xE xP) :=
  rfl

/-- Definitional unfolding of `apCircle`. -/
theorem apCircle_def (ν : ℝ) (xE xP : E) :
    apCircle ν xE xP = Metric.sphere (apCenter ν xE xP) (apRadius ν xE xP) :=
  rfl

/-- At `ν = 0`, the Apollonius center is the evader position `x_E`. -/
@[simp, grind =]
theorem apCenter_zero (xE xP : E) : apCenter 0 xE xP = xE := by
  simp [apCenter_def]

/-- When `x_E = x_P` and `1 - ν² ≠ 0`, the Apollonius center coincides with `x`. -/
theorem apCenter_self_of_ne {ν : ℝ} (hν : 1 - ν ^ 2 ≠ 0) (x : E) :
    apCenter ν x x = x := by
  rw [apCenter_def, ← sub_smul, apAlpha_sub_apBeta_of_ne hν, one_smul]

/-- When `x_E = x_P` and `ν ∈ [0, 1)`, the Apollonius center coincides with `x`. -/
theorem apCenter_self {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (x : E) :
    apCenter ν x x = x :=
  apCenter_self_of_ne (one_sub_sq_ne_zero hν₀ hν₁) x

/-- Displacement from the evader to the Apollonius center: `x_A - x_E = β(ν) (x_E - x_P)`. -/
theorem apCenter_sub_evader_of_ne {ν : ℝ} (hν : 1 - ν ^ 2 ≠ 0) (xE xP : E) :
    apCenter ν xE xP - xE = apBeta ν • (xE - xP) := by
  rw [apCenter_def]
  have h : apAlpha ν = 1 + apBeta ν := by linarith [apAlpha_sub_apBeta_of_ne hν]
  rw [h]
  module

/-- Displacement from the evader to the Apollonius center for `ν ∈ [0, 1)`. -/
theorem apCenter_sub_evader {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE xP : E) :
    apCenter ν xE xP - xE = apBeta ν • (xE - xP) :=
  apCenter_sub_evader_of_ne (one_sub_sq_ne_zero hν₀ hν₁) xE xP

/-- Displacement from the pursuer to the Apollonius center: `x_A - x_P = α(ν) (x_E - x_P)`. -/
theorem apCenter_sub_pursuer_of_ne {ν : ℝ} (hν : 1 - ν ^ 2 ≠ 0) (xE xP : E) :
    apCenter ν xE xP - xP = apAlpha ν • (xE - xP) := by
  rw [apCenter_def]
  have h : apBeta ν = apAlpha ν - 1 := by linarith [apAlpha_sub_apBeta_of_ne hν]
  rw [h]
  module

/-- Displacement from the pursuer to the Apollonius center for `ν ∈ [0, 1)`. -/
theorem apCenter_sub_pursuer {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE xP : E) :
    apCenter ν xE xP - xP = apAlpha ν • (xE - xP) :=
  apCenter_sub_pursuer_of_ne (one_sub_sq_ne_zero hν₀ hν₁) xE xP

/-- Affine formula `x_A = x_E + β(ν) (x_E - x_P)` for `ν ∈ [0, 1)`. -/
theorem apCenter_eq_add_apBeta_smul {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE xP : E) :
    apCenter ν xE xP = xE + apBeta ν • (xE - xP) := by
  rw [← apCenter_sub_evader hν₀ hν₁ xE xP]
  module

/-- Affine formula `x_A = x_P + α(ν) (x_E - x_P)` for `ν ∈ [0, 1)`. -/
theorem apCenter_eq_add_apAlpha_smul {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE xP : E) :
    apCenter ν xE xP = xP + apAlpha ν • (xE - xP) := by
  rw [← apCenter_sub_pursuer hν₀ hν₁ xE xP]
  module

/-- Distance from the evader to the Apollonius center is `β(ν) ‖x_E - x_P‖`. -/
theorem norm_apCenter_sub_evader {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE xP : E) :
    ‖apCenter ν xE xP - xE‖ = apBeta ν * ‖xE - xP‖ := by
  rw [apCenter_sub_evader hν₀ hν₁, norm_smul, Real.norm_of_nonneg (apBeta_nonneg hν₀ hν₁)]

/-- Distance from the pursuer to the Apollonius center is `α(ν) ‖x_E - x_P‖`. -/
theorem norm_apCenter_sub_pursuer {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE xP : E) :
    ‖apCenter ν xE xP - xP‖ = apAlpha ν * ‖xE - xP‖ := by
  rw [apCenter_sub_pursuer hν₀ hν₁, norm_smul, Real.norm_of_nonneg (apAlpha_pos hν₀ hν₁).le]

/-- Membership characterization of `apDisk` in terms of `apCenter` and `apRadius`. -/
theorem mem_apDisk_iff {ν : ℝ} {x xE xP : E} :
    x ∈ apDisk ν xE xP ↔ ‖x - apCenter ν xE xP‖ ≤ apRadius ν xE xP :=
  mem_closedBall_iff_norm

/-- Membership characterization of `apCircle` in terms of `apCenter` and `apRadius`. -/
theorem mem_apCircle_iff {ν : ℝ} {x xE xP : E} :
    x ∈ apCircle ν xE xP ↔ ‖x - apCenter ν xE xP‖ = apRadius ν xE xP :=
  mem_sphere_iff_norm

/-- In a nontrivial real normed space, the interior of `apDisk` is the open ball. -/
theorem interior_apDisk_of_nontrivial [Nontrivial E] (ν : ℝ) (xE xP : E) :
    interior (apDisk ν xE xP) = Metric.ball (apCenter ν xE xP) (apRadius ν xE xP) :=
  interior_closedBall' _ _

/-- When `ν ∈ (0, 1)` and `x_E ≠ x_P`, the interior of `apDisk` is the open ball. -/
theorem interior_apDisk_of_pos {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) {xE xP : E}
    (hne : xE ≠ xP) :
    interior (apDisk ν xE xP) = Metric.ball (apCenter ν xE xP) (apRadius ν xE xP) :=
  interior_closedBall _ (apRadius_pos hν₀ hν₁ hne).ne'

/-- In a nontrivial real normed space, the frontier of `apDisk` is `apCircle`. -/
theorem frontier_apDisk [Nontrivial E] (ν : ℝ) (xE xP : E) :
    frontier (apDisk ν xE xP) = apCircle ν xE xP :=
  frontier_closedBall' _ _

/-- The Apollonius center lies in `apDisk` whenever `ν ∈ [0, 1)`. -/
theorem apCenter_mem_apDisk {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE xP : E) :
    apCenter ν xE xP ∈ apDisk ν xE xP :=
  mem_closedBall_self (apRadius_nonneg hν₀ hν₁ xE xP)

/-- The evader position `x_E` lies in `apDisk` whenever `ν ∈ [0, 1)`. -/
theorem evader_mem_apDisk {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE xP : E) :
    xE ∈ apDisk ν xE xP := by
  rw [mem_apDisk_iff, norm_sub_rev, norm_apCenter_sub_evader hν₀ hν₁, apRadius_def]
  exact mul_le_mul_of_nonneg_right (apBeta_le_apGamma hν₀ hν₁) (norm_nonneg _)

/-- For `ν ∈ (0, 1)` and `x_E ≠ x_P`, the evader position lies in the interior of `apDisk`. -/
theorem evader_mem_interior_apDisk {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) {xE xP : E}
    (hne : xE ≠ xP) : xE ∈ interior (apDisk ν xE xP) := by
  rw [interior_apDisk_of_pos hν₀ hν₁ hne, mem_ball_iff_norm, norm_sub_rev,
    norm_apCenter_sub_evader hν₀.le hν₁, apRadius_def]
  have hβγ : apBeta ν < apGamma ν := by
    rw [apBeta_eq_nu_mul_apGamma]
    exact mul_lt_of_lt_one_left (apGamma_pos hν₀ hν₁) hν₁
  exact mul_lt_mul_of_pos_right hβγ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))

/-- Nonemptiness of `apDisk` for `ν ∈ [0, 1)`. -/
theorem apDisk_nonempty {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE xP : E) :
    (apDisk ν xE xP).Nonempty :=
  ⟨xE, evader_mem_apDisk hν₀ hν₁ xE xP⟩

/-- For `ν ∈ [0, 1)` and `x_E ≠ x_P`, the pursuer position lies outside `apDisk`. -/
theorem pursuer_not_mem_apDisk {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) {xE xP : E}
    (hne : xE ≠ xP) : xP ∉ apDisk ν xE xP := by
  rw [mem_apDisk_iff, norm_sub_rev, norm_apCenter_sub_pursuer hν₀ hν₁, apRadius_def]
  have hγα : apGamma ν < apAlpha ν := by
    rw [apGamma_def]
    exact mul_lt_of_lt_one_left (apAlpha_pos hν₀ hν₁) hν₁
  exact not_le_of_gt (mul_lt_mul_of_pos_right hγα (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

/-- Closedness of `apDisk`. -/
theorem isClosed_apDisk (ν : ℝ) (xE xP : E) : IsClosed (apDisk ν xE xP) :=
  isClosed_closedBall

/-- Compactness of `apDisk` in any proper normed space (such as `ℝⁿ`). -/
theorem isCompact_apDisk [ProperSpace E] (ν : ℝ) (xE xP : E) : IsCompact (apDisk ν xE xP) :=
  ProperSpace.isCompact_closedBall _ _

/-- Convexity of `apDisk`. -/
theorem convex_apDisk (ν : ℝ) (xE xP : E) : Convex ℝ (apDisk ν xE xP) :=
  _root_.convex_closedBall _ _

/-! ### Section 3: Inflated Capture Disk, Clearance Quantities, and Lyapunov Function -/

/-- Center `x_C = x_A(t₀)` of the fixed capture disk. -/
def captureCenter (ν : ℝ) (xE₀ xP₀ : E) : E :=
  apCenter ν xE₀ xP₀

/-- Fixed inflated capture disk `C = {x | ‖x - x_C‖ ≤ R_C}`. -/
def captureDisk (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) : Set E :=
  Metric.closedBall (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ)

/-- Displacement `y = x_A - x_C` between the current Apollonius center and the capture center. -/
def centerShift (ν : ℝ) (xC xE xP : E) : E :=
  apCenter ν xE xP - xC

/-- Minimum clearance `d_min = R_C - (R_A + ‖y‖)` from `A` to `∂C`. -/
def dMin (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) : ℝ :=
  RC - (apRadius ν xE xP + ‖centerShift ν xC xE xP‖)

/-- Maximum clearance `d_max = R_C - (R_A - ‖y‖)` from `A` to `∂C`. -/
def dMax (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) : ℝ :=
  RC - (apRadius ν xE xP - ‖centerShift ν xC xE xP‖)

/-- Lyapunov function `V = d_max * d_min = (R_C - R_A)² - ‖y‖²`. -/
def lyapV (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) : ℝ :=
  dMax ν xC RC xE xP * dMin ν xC RC xE xP

/-- Definitional unfolding of `captureCenter`. -/
theorem captureCenter_def (ν : ℝ) (xE₀ xP₀ : E) :
    captureCenter ν xE₀ xP₀ = apCenter ν xE₀ xP₀ :=
  rfl

/-- Definitional unfolding of `captureDisk`. -/
theorem captureDisk_def (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) :
    captureDisk ν xE₀ xP₀ δ =
      Metric.closedBall (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) :=
  rfl

/-- Definitional unfolding of `centerShift`. -/
theorem centerShift_def (ν : ℝ) (xC xE xP : E) :
    centerShift ν xC xE xP = apCenter ν xE xP - xC :=
  rfl

/-- Definitional unfolding of `dMin`. -/
theorem dMin_def (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) :
    dMin ν xC RC xE xP = RC - (apRadius ν xE xP + ‖centerShift ν xC xE xP‖) :=
  rfl

/-- Definitional unfolding of `dMax`. -/
theorem dMax_def (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) :
    dMax ν xC RC xE xP = RC - (apRadius ν xE xP - ‖centerShift ν xC xE xP‖) :=
  rfl

/-- Definitional unfolding of `lyapV`. -/
theorem lyapV_def (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) :
    lyapV ν xC RC xE xP = dMax ν xC RC xE xP * dMin ν xC RC xE xP :=
  rfl

/-- Interior of `captureDisk` is the open ball when `ν ∈ [0, 1)` and `δ > 0`. -/
theorem interior_captureDisk {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE₀ xP₀ : E)
    {δ : ℝ} (hδ : 0 < δ) :
    interior (captureDisk ν xE₀ xP₀ δ) =
      Metric.ball (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) :=
  interior_closedBall _ (captureRadius_pos hν₀ hν₁ xE₀ xP₀ hδ).ne'

/-- Closedness of `captureDisk`. -/
theorem isClosed_captureDisk (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) :
    IsClosed (captureDisk ν xE₀ xP₀ δ) :=
  isClosed_closedBall

/-- Compactness of `captureDisk` in any proper normed space. -/
theorem isCompact_captureDisk [ProperSpace E] (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) :
    IsCompact (captureDisk ν xE₀ xP₀ δ) :=
  ProperSpace.isCompact_closedBall _ _

/-- Convexity of `captureDisk`. -/
theorem convex_captureDisk (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) :
    Convex ℝ (captureDisk ν xE₀ xP₀ δ) :=
  _root_.convex_closedBall _ _

/-- The initial Apollonius disk lies in the capture disk when `δ ≥ 0`. -/
theorem apDisk_subset_captureDisk_initial (ν : ℝ) (xE₀ xP₀ : E) {δ : ℝ} (hδ : 0 ≤ δ) :
    apDisk ν xE₀ xP₀ ⊆ captureDisk ν xE₀ xP₀ δ :=
  Metric.closedBall_subset_closedBall (by rw [captureRadius_def]; linarith)

/-- The initial Apollonius disk lies in the interior of the capture disk when `δ > 0`. -/
theorem apDisk_subset_interior_captureDisk_initial {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (xE₀ xP₀ : E) {δ : ℝ} (hδ : 0 < δ) :
    apDisk ν xE₀ xP₀ ⊆ interior (captureDisk ν xE₀ xP₀ δ) := by
  rw [interior_captureDisk hν₀ hν₁ xE₀ xP₀ hδ, apDisk_def, captureCenter_def, captureRadius_def]
  exact Metric.closedBall_subset_ball (by linarith)

/-- Difference-of-squares expansion `V = (R_C - R_A)² - ‖y‖²`. -/
theorem lyapV_eq_sub_sq (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) :
    lyapV ν xC RC xE xP = (RC - apRadius ν xE xP) ^ 2 - ‖centerShift ν xC xE xP‖ ^ 2 := by
  rw [lyapV_def, dMax_def, dMin_def]
  ring

/-- Ordering `d_min ≤ d_max`. -/
theorem dMin_le_dMax (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) :
    dMin ν xC RC xE xP ≤ dMax ν xC RC xE xP := by
  rw [dMin_def, dMax_def]
  linarith [norm_nonneg (centerShift ν xC xE xP)]

/-- Bound `d_min ≤ R_C - R_A`. -/
theorem dMin_le_sub (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) :
    dMin ν xC RC xE xP ≤ RC - apRadius ν xE xP := by
  rw [dMin_def]
  linarith [norm_nonneg (centerShift ν xC xE xP)]

/-- Bound `R_C - R_A ≤ d_max`. -/
theorem sub_le_dMax (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) :
    RC - apRadius ν xE xP ≤ dMax ν xC RC xE xP := by
  rw [dMax_def]
  linarith [norm_nonneg (centerShift ν xC xE xP)]

/-- Sum identity `d_min + d_max = 2 (R_C - R_A)`. -/
theorem dMin_add_dMax (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) :
    dMin ν xC RC xE xP + dMax ν xC RC xE xP = 2 * (RC - apRadius ν xE xP) := by
  rw [dMin_def, dMax_def]
  ring

/-- Positivity of `d_min` implies positivity of `d_max`. -/
theorem dMax_pos_of_dMin_pos {ν : ℝ} {xC : E} {RC : ℝ} {xE xP : E}
    (h : 0 < dMin ν xC RC xE xP) : 0 < dMax ν xC RC xE xP :=
  h.trans_le (dMin_le_dMax ν xC RC xE xP)

/-- Positivity of `d_min` implies `0 < R_C - R_A`. -/
theorem sub_apRadius_pos_of_dMin_pos {ν : ℝ} {xC : E} {RC : ℝ} {xE xP : E}
    (h : 0 < dMin ν xC RC xE xP) : 0 < RC - apRadius ν xE xP :=
  h.trans_le (dMin_le_sub ν xC RC xE xP)

/-- Nonnegativity of `d_min` implies `0 ≤ R_C - R_A`. -/
theorem sub_apRadius_nonneg_of_dMin_nonneg {ν : ℝ} {xC : E} {RC : ℝ} {xE xP : E}
    (h : 0 ≤ dMin ν xC RC xE xP) : 0 ≤ RC - apRadius ν xE xP :=
  h.trans (dMin_le_sub ν xC RC xE xP)

/-- Positivity of `d_min` implies `R_A < R_C`. -/
theorem apRadius_lt_of_dMin_pos {ν : ℝ} {xC : E} {RC : ℝ} {xE xP : E}
    (h : 0 < dMin ν xC RC xE xP) : apRadius ν xE xP < RC :=
  sub_pos.mp (sub_apRadius_pos_of_dMin_pos h)

/-- Nonnegativity of `d_min` implies `R_A ≤ R_C`. -/
theorem apRadius_le_of_dMin_nonneg {ν : ℝ} {xC : E} {RC : ℝ} {xE xP : E}
    (h : 0 ≤ dMin ν xC RC xE xP) : apRadius ν xE xP ≤ RC :=
  sub_nonneg.mp (sub_apRadius_nonneg_of_dMin_nonneg h)

/-- Nonnegativity of `d_min` bounds `‖y‖ ≤ R_C - R_A`. -/
theorem norm_centerShift_le_of_dMin_nonneg {ν : ℝ} {xC : E} {RC : ℝ} {xE xP : E}
    (h : 0 ≤ dMin ν xC RC xE xP) : ‖centerShift ν xC xE xP‖ ≤ RC - apRadius ν xE xP := by
  rw [dMin_def] at h
  linarith

/-- Positivity of `d_min` implies strict positivity of `lyapV`. -/
theorem lyapV_pos_of_dMin_pos {ν : ℝ} {xC : E} {RC : ℝ} {xE xP : E}
    (h : 0 < dMin ν xC RC xE xP) : 0 < lyapV ν xC RC xE xP :=
  mul_pos (dMax_pos_of_dMin_pos h) h

/-- Positivity of `lyapV` together with `0 ≤ d_max` implies `0 < d_min`. -/
theorem dMin_pos_of_lyapV_pos_of_dMax_nonneg {ν : ℝ} {xC : E} {RC : ℝ} {xE xP : E}
    (hV : 0 < lyapV ν xC RC xE xP) (hmax : 0 ≤ dMax ν xC RC xE xP) :
    0 < dMin ν xC RC xE xP := by
  rw [lyapV_def] at hV
  rcases mul_pos_iff.mp hV with ⟨_, hmin⟩ | ⟨hmax_neg, _⟩
  · exact hmin
  · exact absurd hmax (not_le_of_gt hmax_neg)

/-- Positivity of `lyapV` together with `R_A ≤ R_C` implies `0 < d_min`. -/
theorem dMin_pos_of_lyapV_pos_of_apRadius_le {ν : ℝ} {xC : E} {RC : ℝ} {xE xP : E}
    (hV : 0 < lyapV ν xC RC xE xP) (hR : apRadius ν xE xP ≤ RC) :
    0 < dMin ν xC RC xE xP :=
  dMin_pos_of_lyapV_pos_of_dMax_nonneg hV
    ((sub_nonneg.mpr hR).trans (sub_le_dMax ν xC RC xE xP))

/-- Upper bound `lyapV ≤ R_C²` whenever `ν ∈ [0, 1)` and `0 ≤ d_min`. -/
theorem lyapV_le_sq {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) {xC : E} {RC : ℝ} {xE xP : E}
    (h : 0 ≤ dMin ν xC RC xE xP) : lyapV ν xC RC xE xP ≤ RC ^ 2 := by
  have hR0 : 0 ≤ apRadius ν xE xP := apRadius_nonneg hν₀ hν₁ xE xP
  have hsub : 0 ≤ RC - apRadius ν xE xP := sub_apRadius_nonneg_of_dMin_nonneg h
  have hle : RC - apRadius ν xE xP ≤ RC := by linarith
  rw [lyapV_eq_sub_sq]
  have hsq : (RC - apRadius ν xE xP) ^ 2 ≤ RC ^ 2 :=
    sq_le_sq' (by linarith) hle
  linarith [sq_nonneg ‖centerShift ν xC xE xP‖]

/-- Saturation `lyapV = R_C²` under `ν ∈ (0, 1)` and `0 ≤ d_min` forces capture `x_E = x_P` and
center alignment `x_A = x_C`. -/
theorem eq_of_lyapV_eq_sq {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) {xC : E} {RC : ℝ} {xE xP : E}
    (h : 0 ≤ dMin ν xC RC xE xP) (heq : lyapV ν xC RC xE xP = RC ^ 2) :
    xE = xP ∧ apCenter ν xE xP = xC := by
  have hR0 : 0 ≤ apRadius ν xE xP := apRadius_nonneg hν₀.le hν₁ xE xP
  have hsub : 0 ≤ RC - apRadius ν xE xP := sub_apRadius_nonneg_of_dMin_nonneg h
  have hle : RC - apRadius ν xE xP ≤ RC := by linarith
  have hsq : (RC - apRadius ν xE xP) ^ 2 ≤ RC ^ 2 :=
    sq_le_sq' (by linarith) hle
  rw [lyapV_eq_sub_sq] at heq
  have hy0 : ‖centerShift ν xC xE xP‖ = 0 := by
    have : ‖centerShift ν xC xE xP‖ ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
  have hsub_sq : (RC - apRadius ν xE xP) ^ 2 = RC ^ 2 := by
    nlinarith [hy0]
  have hsub_eq : RC - apRadius ν xE xP = RC := by
    have hRC0 : 0 ≤ RC := hsub.trans hle
    exact (sq_eq_sq₀ hsub hRC0).mp hsub_sq
  have hRzero : apRadius ν xE xP = 0 := by linarith
  have hγpos : 0 < apGamma ν := apGamma_pos hν₀ hν₁
  have hnorm0 : ‖xE - xP‖ = 0 := by
    rw [apRadius_def] at hRzero
    exact (mul_eq_zero.mp hRzero).resolve_left hγpos.ne'
  refine ⟨sub_eq_zero.mp (norm_eq_zero.mp hnorm0), ?_⟩
  exact sub_eq_zero.mp (norm_eq_zero.mp hy0)

/-- In a nontrivial real normed space, `closedBall x r ⊆ ball y s ↔ r + dist x y < s`
for `0 ≤ r`. -/
private lemma closedBall_subset_ball_iff [Nontrivial E] {x y : E} {r s : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall x r ⊆ Metric.ball y s ↔ r + dist x y < s := by
  refine ⟨fun h => ?_, Metric.closedBall_subset_ball'⟩
  obtain ⟨v, hv, hxyv⟩ : ∃ v : E, ‖v‖ = r ∧ ‖x - y + v‖ = ‖x - y‖ + r := by
    rcases eq_or_ne x y with rfl | hxy
    · obtain ⟨v, hv⟩ := exists_norm_eq E hr
      exact ⟨v, hv, by simp [hv]⟩
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      refine ⟨(r / ‖x - y‖) • (x - y), ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
      · nth_rw 1 [← one_smul ℝ (x - y)]
        rw [← add_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
  have hmem := h (Metric.mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left, hv]))
  rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm, hxyv] at hmem
  rwa [dist_eq_norm, add_comm]

/-- In a nontrivial real normed space, `closedBall x r ⊆ interior (closedBall y s)` iff
`r + dist x y < s` for `0 ≤ r`. -/
private lemma closedBall_subset_interior_closedBall_iff [Nontrivial E] {x y : E} {r s : ℝ}
    (hr : 0 ≤ r) :
    Metric.closedBall x r ⊆ interior (Metric.closedBall y s) ↔ r + dist x y < s := by
  rw [interior_closedBall' y s, closedBall_subset_ball_iff hr]

/-- Forward containment: `0 < d_min` implies `A ⊆ interior (closedBall x_C R_C)` without
requiring `[Nontrivial E]`. -/
theorem apDisk_subset_interior_closedBall_of_dMin_pos {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {xC : E} {RC : ℝ} {xE xP : E} (h : 0 < dMin ν xC RC xE xP) :
    apDisk ν xE xP ⊆ interior (Metric.closedBall xC RC) := by
  have hRC : 0 < RC := by
    have hR := apRadius_nonneg hν₀ hν₁ xE xP
    have hy := norm_nonneg (centerShift ν xC xE xP)
    rw [dMin_def] at h
    linarith
  rw [interior_closedBall xC hRC.ne', apDisk_def]
  refine Metric.closedBall_subset_ball' ?_
  rw [dist_eq_norm, ← centerShift_def]
  rw [dMin_def] at h
  linarith

/-- Equivalence `0 < d_min ↔ A ⊆ interior (closedBall x_C R_C)` in any nontrivial real normed
space. -/
theorem dMin_pos_iff_apDisk_subset_interior_closedBall [Nontrivial E] {ν : ℝ} (hν₀ : 0 ≤ ν)
    (hν₁ : ν < 1) {xC : E} {RC : ℝ} {xE xP : E} :
    0 < dMin ν xC RC xE xP ↔ apDisk ν xE xP ⊆ interior (Metric.closedBall xC RC) := by
  rw [apDisk_def, closedBall_subset_interior_closedBall_iff (apRadius_nonneg hν₀ hν₁ xE xP),
    dist_eq_norm, ← centerShift_def, dMin_def]
  constructor <;> intro h <;> linarith

/-- Equivalence `0 ≤ d_min ↔ A ⊆ closedBall x_C R_C` in any nontrivial real normed space. -/
theorem dMin_nonneg_iff_apDisk_subset_closedBall [Nontrivial E] {ν : ℝ} (hν₀ : 0 ≤ ν)
    (hν₁ : ν < 1) {xC : E} {RC : ℝ} {xE xP : E} :
    0 ≤ dMin ν xC RC xE xP ↔ apDisk ν xE xP ⊆ Metric.closedBall xC RC := by
  rw [apDisk_def, TauCeti.closedBall_subset_closedBall_iff (apRadius_nonneg hν₀ hν₁ xE xP),
    dist_eq_norm, ← centerShift_def, dMin_def]
  constructor <;> intro h <;> linarith

/-- Forward containment into the interior of `captureDisk` from `0 < d_min`. -/
theorem apDisk_subset_interior_captureDisk_of_dMin_pos {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {xE₀ xP₀ : E} {δ : ℝ} {xE xP : E}
    (h : 0 < dMin ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) xE xP) :
    apDisk ν xE xP ⊆ interior (captureDisk ν xE₀ xP₀ δ) :=
  apDisk_subset_interior_closedBall_of_dMin_pos hν₀ hν₁ h

/-- Algebraic containment equivalence `0 < d_min ↔ A ⊆ interior C` in any nontrivial real normed
space. -/
theorem dMin_pos_iff_apDisk_subset_interior_captureDisk [Nontrivial E] {ν : ℝ} (hν₀ : 0 ≤ ν)
    (hν₁ : ν < 1) {xE₀ xP₀ : E} {δ : ℝ} {xE xP : E} :
    0 < dMin ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) xE xP ↔
      apDisk ν xE xP ⊆ interior (captureDisk ν xE₀ xP₀ δ) :=
  dMin_pos_iff_apDisk_subset_interior_closedBall hν₀ hν₁

/-- Algebraic containment equivalence `0 < d_min ↔ A ⊆ interior C` whenever `x_E ≠ x_P`. -/
theorem dMin_pos_iff_apDisk_subset_interior_captureDisk_of_ne {ν : ℝ} (hν₀ : 0 ≤ ν)
    (hν₁ : ν < 1) {xE₀ xP₀ : E} {δ : ℝ} {xE xP : E} (hne : xE ≠ xP) :
    0 < dMin ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) xE xP ↔
      apDisk ν xE xP ⊆ interior (captureDisk ν xE₀ xP₀ δ) := by
  have : Nontrivial E := ⟨⟨xE, xP, hne⟩⟩
  exact dMin_pos_iff_apDisk_subset_interior_captureDisk hν₀ hν₁

/-- When `0 < d_min`, the evader position lies in the interior of the enclosing disk. -/
theorem evader_mem_interior_closedBall_of_dMin_pos {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {xC : E} {RC : ℝ} {xE xP : E} (h : 0 < dMin ν xC RC xE xP) :
    xE ∈ interior (Metric.closedBall xC RC) :=
  apDisk_subset_interior_closedBall_of_dMin_pos hν₀ hν₁ h (evader_mem_apDisk hν₀ hν₁ xE xP)

/-! ### Section 4: Control Vectors, Initial Values, and Continuity -/

/-- Pursuer auxiliary control vector `z_P = (R_C - R_A) r̂ + ν y`. -/
def zPursuer (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) : E :=
  (RC - apRadius ν xE xP) • unitVec (xE - xP) + ν • (apCenter ν xE xP - xC)

/-- Evader auxiliary control vector `z_E = ν (R_C - R_A) r̂ + y`. -/
def zEvader (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) : E :=
  (ν * (RC - apRadius ν xE xP)) • unitVec (xE - xP) + (apCenter ν xE xP - xC)

/-- Definitional unfolding of `zPursuer`. -/
theorem zPursuer_def (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) :
    zPursuer ν xC RC xE xP =
      (RC - apRadius ν xE xP) • unitVec (xE - xP) + ν • (apCenter ν xE xP - xC) :=
  rfl

/-- Definitional unfolding of `zEvader`. -/
theorem zEvader_def (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) :
    zEvader ν xC RC xE xP =
      (ν * (RC - apRadius ν xE xP)) • unitVec (xE - xP) + (apCenter ν xE xP - xC) :=
  rfl

/-- Expression for `zPursuer` using `centerShift`. -/
theorem zPursuer_eq (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) :
    zPursuer ν xC RC xE xP =
      (RC - apRadius ν xE xP) • unitVec (xE - xP) + ν • centerShift ν xC xE xP :=
  rfl

/-- Expression for `zEvader` using `centerShift`. -/
theorem zEvader_eq (ν : ℝ) (xC : E) (RC : ℝ) (xE xP : E) :
    zEvader ν xC RC xE xP =
      (ν * (RC - apRadius ν xE xP)) • unitVec (xE - xP) + centerShift ν xC xE xP :=
  rfl

/-- Scaling `unitVec x` by `‖x‖` recovers `x`. -/
theorem norm_smul_unitVec (x : E) : ‖x‖ • unitVec x = x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [unitVec_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

/-- Sharp upper bound `‖z_P‖ ≤ (1 + ν) (R_C - R_A)` when `ν ≥ 0` and `0 ≤ d_min`. -/
theorem norm_zPursuer_le_mul_sub {ν : ℝ} (hν₀ : 0 ≤ ν) {xC : E} {RC : ℝ} {xE xP : E}
    (h : 0 ≤ dMin ν xC RC xE xP) :
    ‖zPursuer ν xC RC xE xP‖ ≤ (1 + ν) * (RC - apRadius ν xE xP) := by
  have hsub : 0 ≤ RC - apRadius ν xE xP := sub_apRadius_nonneg_of_dMin_nonneg h
  have hy : ‖centerShift ν xC xE xP‖ ≤ RC - apRadius ν xE xP :=
    norm_centerShift_le_of_dMin_nonneg h
  rw [zPursuer_eq]
  calc
    ‖(RC - apRadius ν xE xP) • unitVec (xE - xP) + ν • centerShift ν xC xE xP‖
        ≤ ‖(RC - apRadius ν xE xP) • unitVec (xE - xP)‖ + ‖ν • centerShift ν xC xE xP‖ :=
      norm_add_le _ _
    _ = (RC - apRadius ν xE xP) * ‖unitVec (xE - xP)‖ + ν * ‖centerShift ν xC xE xP‖ := by
      rw [norm_smul_of_nonneg hsub, norm_smul_of_nonneg hν₀]
    _ ≤ (RC - apRadius ν xE xP) * 1 + ν * (RC - apRadius ν xE xP) := by
      gcongr
      exact norm_unitVec_le_one _
    _ = (1 + ν) * (RC - apRadius ν xE xP) := by ring

/-- Sharp upper bound `‖z_E‖ ≤ (1 + ν) (R_C - R_A)` when `ν ≥ 0` and `0 ≤ d_min`. -/
theorem norm_zEvader_le_mul_sub {ν : ℝ} (hν₀ : 0 ≤ ν) {xC : E} {RC : ℝ} {xE xP : E}
    (h : 0 ≤ dMin ν xC RC xE xP) :
    ‖zEvader ν xC RC xE xP‖ ≤ (1 + ν) * (RC - apRadius ν xE xP) := by
  have hsub : 0 ≤ RC - apRadius ν xE xP := sub_apRadius_nonneg_of_dMin_nonneg h
  have hy : ‖centerShift ν xC xE xP‖ ≤ RC - apRadius ν xE xP :=
    norm_centerShift_le_of_dMin_nonneg h
  rw [zEvader_eq]
  calc
    ‖(ν * (RC - apRadius ν xE xP)) • unitVec (xE - xP) + centerShift ν xC xE xP‖
        ≤ ‖(ν * (RC - apRadius ν xE xP)) • unitVec (xE - xP)‖ + ‖centerShift ν xC xE xP‖ :=
      norm_add_le _ _
    _ = (ν * (RC - apRadius ν xE xP)) * ‖unitVec (xE - xP)‖ + ‖centerShift ν xC xE xP‖ := by
      rw [norm_smul_of_nonneg (mul_nonneg hν₀ hsub)]
    _ ≤ (ν * (RC - apRadius ν xE xP)) * 1 + (RC - apRadius ν xE xP) := by
      gcongr
      exact norm_unitVec_le_one _
    _ = (1 + ν) * (RC - apRadius ν xE xP) := by ring

/-- Upper bound `‖z_P‖ ≤ (1 + ν) R_C` when `ν ∈ [0, 1)` and `0 ≤ d_min`. -/
theorem norm_zPursuer_le {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) {xC : E} {RC : ℝ} {xE xP : E}
    (h : 0 ≤ dMin ν xC RC xE xP) : ‖zPursuer ν xC RC xE xP‖ ≤ (1 + ν) * RC := by
  have hR : 0 ≤ apRadius ν xE xP := apRadius_nonneg hν₀ hν₁ xE xP
  calc
    ‖zPursuer ν xC RC xE xP‖ ≤ (1 + ν) * (RC - apRadius ν xE xP) :=
      norm_zPursuer_le_mul_sub hν₀ h
    _ ≤ (1 + ν) * RC := by
      gcongr
      linarith

/-- Upper bound `‖z_E‖ ≤ (1 + ν) R_C` when `ν ∈ [0, 1)` and `0 ≤ d_min`. -/
theorem norm_zEvader_le {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) {xC : E} {RC : ℝ} {xE xP : E}
    (h : 0 ≤ dMin ν xC RC xE xP) : ‖zEvader ν xC RC xE xP‖ ≤ (1 + ν) * RC := by
  have hR : 0 ≤ apRadius ν xE xP := apRadius_nonneg hν₀ hν₁ xE xP
  calc
    ‖zEvader ν xC RC xE xP‖ ≤ (1 + ν) * (RC - apRadius ν xE xP) :=
      norm_zEvader_le_mul_sub hν₀ h
    _ ≤ (1 + ν) * RC := by
      gcongr
      linarith

/-- Quantitative lower bound `d_min ≤ ‖z_P‖` for `x_E ≠ x_P` and `ν ∈ [0, 1]`. -/
theorem dMin_le_norm_zPursuer {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {xC : E} {RC : ℝ} {xE xP : E} (hne : xE ≠ xP) :
    dMin ν xC RC xE xP ≤ ‖zPursuer ν xC RC xE xP‖ := by
  by_cases hsub : RC - apRadius ν xE xP < 0
  · have hd : dMin ν xC RC xE xP < 0 := by
      rw [dMin_def]
      linarith [norm_nonneg (centerShift ν xC xE xP)]
    exact hd.le.trans (norm_nonneg _)
  · have hsub0 : 0 ≤ RC - apRadius ν xE xP := not_lt.mp hsub
    have hr : ‖unitVec (xE - xP)‖ = 1 := norm_unitVec (sub_ne_zero.mpr hne)
    have h1 : ‖(RC - apRadius ν xE xP) • unitVec (xE - xP)‖ = RC - apRadius ν xE xP := by
      rw [norm_smul_of_nonneg hsub0, hr, mul_one]
    have h2 : ‖ν • centerShift ν xC xE xP‖ = ν * ‖centerShift ν xC xE xP‖ :=
      norm_smul_of_nonneg hν₀ _
    have htri := norm_add_le (zPursuer ν xC RC xE xP) (-(ν • centerShift ν xC xE xP))
    rw [zPursuer_eq, add_neg_cancel_right, norm_neg, h1, h2, ← zPursuer_eq] at htri
    rw [dMin_def]
    nlinarith [norm_nonneg (centerShift ν xC xE xP)]

/-- Positivity of `d_min` with `x_E ≠ x_P` and `ν ∈ [0, 1]` guarantees `z_P ≠ 0`. -/
theorem zPursuer_ne_zero_of_dMin_pos {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {xC : E} {RC : ℝ} {xE xP : E} (hne : xE ≠ xP) (hd : 0 < dMin ν xC RC xE xP) :
    zPursuer ν xC RC xE xP ≠ 0 := by
  intro hz
  have hle := dMin_le_norm_zPursuer (xC := xC) (RC := RC) hν₀ hν₁ hne
  rw [hz, norm_zero] at hle
  linarith

/-- At the initial state `(x_E₀, x_P₀)`, the center shift `y(t₀)` vanishes. -/
@[simp, grind =]
theorem centerShift_init (ν : ℝ) (xE₀ xP₀ : E) :
    centerShift ν (captureCenter ν xE₀ xP₀) xE₀ xP₀ = 0 := by
  simp [centerShift_def, captureCenter_def]

/-- At the initial state `(x_E₀, x_P₀)`, `d_min(t₀) = δ`. -/
@[simp, grind =]
theorem dMin_init (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) :
    dMin ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) xE₀ xP₀ = δ := by
  simp [dMin_def, captureRadius_def]

/-- At the initial state `(x_E₀, x_P₀)`, `d_max(t₀) = δ`. -/
@[simp, grind =]
theorem dMax_init (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) :
    dMax ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) xE₀ xP₀ = δ := by
  simp [dMax_def, captureRadius_def]

/-- At the initial state `(x_E₀, x_P₀)`, `V(t₀) = δ²`. -/
@[simp, grind =]
theorem lyapV_init (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) :
    lyapV ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) xE₀ xP₀ = δ ^ 2 := by
  simp [lyapV_def, sq]

/-- At the initial state `(x_E₀, x_P₀)`, `z_P(t₀) = δ r̂(t₀)`. -/
theorem zPursuer_init (ν : ℝ) (xE₀ xP₀ : E) (δ : ℝ) :
    zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) xE₀ xP₀ =
      δ • unitVec (xE₀ - xP₀) := by
  simp [zPursuer_eq, captureRadius_def]

/-- At the initial state with `x_E₀ ≠ x_P₀` and `δ ≥ 0`, `‖z_P(t₀)‖ = δ`. -/
theorem norm_zPursuer_init (ν : ℝ) {xE₀ xP₀ : E} (hne : xE₀ ≠ xP₀) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) xE₀ xP₀‖ = δ := by
  rw [zPursuer_init, norm_smul_of_nonneg hδ, norm_unitVec (sub_ne_zero.mpr hne), mul_one]

/-- At the initial state with `x_E₀ ≠ x_P₀` and `δ ≠ 0`, `z_P(t₀) ≠ 0`. -/
theorem zPursuer_init_ne_zero (ν : ℝ) {xE₀ xP₀ : E} (hne : xE₀ ≠ xP₀) {δ : ℝ} (hδ : δ ≠ 0) :
    zPursuer ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) xE₀ xP₀ ≠ 0 := by
  rw [zPursuer_init]
  exact smul_ne_zero hδ (by
    intro h
    have h1 := norm_unitVec (sub_ne_zero.mpr hne)
    rw [h, norm_zero] at h1
    exact zero_ne_one h1)

/-- Continuity of `apCenter` in `(x_E, x_P)`. -/
theorem continuous_apCenter (ν : ℝ) : Continuous (fun p : E × E => apCenter ν p.1 p.2) := by
  change Continuous (fun p : E × E => apAlpha ν • p.1 - apBeta ν • p.2)
  exact (continuous_const.smul continuous_fst).sub (continuous_const.smul continuous_snd)

/-- Continuity of `centerShift` in `(x_E, x_P)`. -/
theorem continuous_centerShift (ν : ℝ) (xC : E) :
    Continuous (fun p : E × E => centerShift ν xC p.1 p.2) :=
  (continuous_apCenter ν).sub continuous_const

/-- Continuity of `dMin` in `(x_E, x_P)`. -/
theorem continuous_dMin (ν : ℝ) (xC : E) (RC : ℝ) :
    Continuous (fun p : E × E => dMin ν xC RC p.1 p.2) :=
  continuous_const.sub ((continuous_apRadius ν).add (continuous_centerShift ν xC).norm)

/-- Continuity of `dMax` in `(x_E, x_P)`. -/
theorem continuous_dMax (ν : ℝ) (xC : E) (RC : ℝ) :
    Continuous (fun p : E × E => dMax ν xC RC p.1 p.2) :=
  continuous_const.sub ((continuous_apRadius ν).sub (continuous_centerShift ν xC).norm)

/-- Continuity of `lyapV` in `(x_E, x_P)`. -/
theorem continuous_lyapV (ν : ℝ) (xC : E) (RC : ℝ) :
    Continuous (fun p : E × E => lyapV ν xC RC p.1 p.2) :=
  (continuous_dMax ν xC RC).mul (continuous_dMin ν xC RC)

/-- Continuity of `zPursuer` at any non-capture state `(x_E, x_P)` with `x_E ≠ x_P`. -/
theorem continuousAt_zPursuer (ν : ℝ) (xC : E) (RC : ℝ) {p : E × E} (hp : p.1 ≠ p.2) :
    ContinuousAt (fun q : E × E => zPursuer ν xC RC q.1 q.2) p := by
  have hdiff : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
  have hu : ContinuousAt (fun q : E × E => unitVec (q.1 - q.2)) p :=
    ContinuousAt.comp (f := fun q : E × E => q.1 - q.2) (continuousAt_unitVec hdiff)
      (continuous_fst.sub continuous_snd).continuousAt
  have hr : ContinuousAt (fun q : E × E => RC - apRadius ν q.1 q.2) p :=
    continuousAt_const.sub (continuous_apRadius ν).continuousAt
  have hy : ContinuousAt (fun q : E × E => ν • centerShift ν xC q.1 q.2) p :=
    continuousAt_const.smul (continuous_centerShift ν xC).continuousAt
  exact (hr.smul hu).add hy

/-- Continuity of the feedback law `unitVec (z_P)` at any non-capture state where `z_P ≠ 0`. -/
theorem continuousAt_pursuitLaw (ν : ℝ) (xC : E) (RC : ℝ) {p : E × E} (hp : p.1 ≠ p.2)
    (hz : zPursuer ν xC RC p.1 p.2 ≠ 0) :
    ContinuousAt (fun q : E × E => unitVec (zPursuer ν xC RC q.1 q.2)) p :=
  ContinuousAt.comp (f := fun q : E × E => zPursuer ν xC RC q.1 q.2) (continuousAt_unitVec hz)
    (continuousAt_zPursuer ν xC RC hp)

/-! ### Section 5: Speed-Ratio Monotonicity and Disk Nesting -/

/-- Displacement between Apollonius centers at two speed ratios `ν₁` and `ν₂`:
`x_A(ν₂) - x_A(ν₁) = (α(ν₂) - α(ν₁)) (x_E - x_P)`. -/
theorem apCenter_sub_apCenter {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (h₁' : ν₁ < 1)
    (h₂ : 0 ≤ ν₂) (h₂' : ν₂ < 1) (xE xP : E) :
    apCenter ν₂ xE xP - apCenter ν₁ xE xP = (apAlpha ν₂ - apAlpha ν₁) • (xE - xP) := by
  rw [apCenter_eq_add_apAlpha_smul h₁ h₁', apCenter_eq_add_apAlpha_smul h₂ h₂']
  module

/-- Distance between Apollonius centers for `0 ≤ ν₁ ≤ ν₂ < 1`. -/
theorem dist_apCenter_eq {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (hle : ν₁ ≤ ν₂) (h₂ : ν₂ < 1)
    (xE xP : E) :
    dist (apCenter ν₂ xE xP) (apCenter ν₁ xE xP) = (apAlpha ν₂ - apAlpha ν₁) * ‖xE - xP‖ := by
  rw [dist_eq_norm, apCenter_sub_apCenter h₁ (hle.trans_lt h₂) (h₁.trans hle) h₂,
    norm_smul_of_nonneg (sub_nonneg.mpr (apAlpha_le_apAlpha h₁ hle h₂))]

/-- Exact clearance equality between nested Apollonius disks:
`dist (x_A(ν₂), x_A(ν₁)) + R_A(ν₁) + ((ν₂ - ν₁) / ((1 + ν₁)(1 + ν₂))) ‖x_E - x_P‖ = R_A(ν₂)`. -/
theorem dist_apCenter_add_apRadius_add_clearance {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (hle : ν₁ ≤ ν₂)
    (h₂ : ν₂ < 1) (xE xP : E) :
    dist (apCenter ν₂ xE xP) (apCenter ν₁ xE xP) + apRadius ν₁ xE xP +
        (ν₂ - ν₁) / ((1 + ν₁) * (1 + ν₂)) * ‖xE - xP‖ =
      apRadius ν₂ xE xP := by
  rw [dist_apCenter_eq h₁ hle h₂, apRadius_def, apRadius_def]
  have hparam := apGamma_sub_apAlpha_diff h₁ (hle.trans_lt h₂) (h₁.trans hle) h₂
  calc
    (apAlpha ν₂ - apAlpha ν₁) * ‖xE - xP‖ + apGamma ν₁ * ‖xE - xP‖ +
        (ν₂ - ν₁) / ((1 + ν₁) * (1 + ν₂)) * ‖xE - xP‖
        = ((apAlpha ν₂ - apAlpha ν₁ + apGamma ν₁) +
            (apGamma ν₂ - (apAlpha ν₂ - apAlpha ν₁ + apGamma ν₁))) * ‖xE - xP‖ := by
          rw [← hparam]
          ring
    _ = apGamma ν₂ * ‖xE - xP‖ := by ring

/-- Exact clearance formula for `R_A(ν₂) - (dist (x_A(ν₂), x_A(ν₁)) + R_A(ν₁))`. -/
theorem dist_apCenter_add_apRadius_sub {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (hle : ν₁ ≤ ν₂)
    (h₂ : ν₂ < 1) (xE xP : E) :
    apRadius ν₂ xE xP - (dist (apCenter ν₂ xE xP) (apCenter ν₁ xE xP) + apRadius ν₁ xE xP) =
      (ν₂ - ν₁) / ((1 + ν₁) * (1 + ν₂)) * ‖xE - xP‖ := by
  linarith [dist_apCenter_add_apRadius_add_clearance h₁ hle h₂ xE xP]

/-- Strict interior nesting of Apollonius disks: for `0 ≤ ν₁ < ν₂ < 1` and `x_E ≠ x_P`,
`A(ν₁) ⊆ interior (A(ν₂))`. -/
theorem apDisk_subset_interior_apDisk_of_lt {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (hlt : ν₁ < ν₂)
    (h₂ : ν₂ < 1) {xE xP : E} (hne : xE ≠ xP) :
    apDisk ν₁ xE xP ⊆ interior (apDisk ν₂ xE xP) := by
  rw [interior_apDisk_of_pos (h₁.trans_lt hlt) h₂ hne, apDisk_def]
  refine Metric.closedBall_subset_ball' ?_
  have h₂0 : 0 ≤ ν₂ := h₁.trans hlt.le
  have hclear : 0 < (ν₂ - ν₁) / ((1 + ν₁) * (1 + ν₂)) * ‖xE - xP‖ := by
    have hnum : 0 < ν₂ - ν₁ := sub_pos.mpr hlt
    have hden : 0 < (1 + ν₁) * (1 + ν₂) := by positivity
    have hnorm : 0 < ‖xE - xP‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  rw [dist_comm]
  linarith [dist_apCenter_add_apRadius_add_clearance h₁ hlt.le h₂ xE xP]

/-- If the inflation `δ` is smaller than the exact speed-ratio clearance, the inflated capture
disk `C(ν₁)` remains inside `interior (A(ν₂))`. -/
theorem captureDisk_subset_interior_apDisk_of_lt {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (hlt : ν₁ < ν₂)
    (h₂ : ν₂ < 1) {xE xP : E} (hne : xE ≠ xP) {δ : ℝ}
    (hδ : δ < (ν₂ - ν₁) / ((1 + ν₁) * (1 + ν₂)) * ‖xE - xP‖) :
    captureDisk ν₁ xE xP δ ⊆ interior (apDisk ν₂ xE xP) := by
  rw [interior_apDisk_of_pos (h₁.trans_lt hlt) h₂ hne, captureDisk_def, captureCenter_def,
    captureRadius_def]
  refine Metric.closedBall_subset_ball' ?_
  rw [dist_comm]
  linarith [dist_apCenter_add_apRadius_add_clearance h₁ hlt.le h₂ xE xP]

/-- Monotonicity of closed capture disks for `0 ≤ ν₁ ≤ ν₂ < 1`. -/
theorem captureDisk_subset_captureDisk_of_le {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (hle : ν₁ ≤ ν₂)
    (h₂ : ν₂ < 1) (xE xP : E) (δ : ℝ) :
    captureDisk ν₁ xE xP δ ⊆ captureDisk ν₂ xE xP δ := by
  rw [captureDisk_def, captureDisk_def, captureCenter_def, captureCenter_def,
    captureRadius_def, captureRadius_def]
  refine Metric.closedBall_subset_closedBall' ?_
  have h₂0 : 0 ≤ ν₂ := h₁.trans hle
  have hclear : 0 ≤ (ν₂ - ν₁) / ((1 + ν₁) * (1 + ν₂)) * ‖xE - xP‖ := by
    have hnum : 0 ≤ ν₂ - ν₁ := sub_nonneg.mpr hle
    have hden : 0 < (1 + ν₁) * (1 + ν₂) := by positivity
    positivity
  rw [dist_comm]
  linarith [dist_apCenter_add_apRadius_add_clearance h₁ hle h₂ xE xP]

/-- Monotonicity of open capture regions `C°(ν₁) ⊆ C°(ν₂)` for `0 ≤ ν₁ ≤ ν₂ < 1` and `δ > 0`. -/
theorem interior_captureDisk_subset_interior_captureDisk_of_le {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁)
    (hle : ν₁ ≤ ν₂) (h₂ : ν₂ < 1) (xE xP : E) {δ : ℝ} (hδ : 0 < δ) :
    interior (captureDisk ν₁ xE xP δ) ⊆ interior (captureDisk ν₂ xE xP δ) := by
  rw [interior_captureDisk h₁ (hle.trans_lt h₂) xE xP hδ,
    interior_captureDisk (h₁.trans hle) h₂ xE xP hδ,
    captureCenter_def, captureCenter_def, captureRadius_def, captureRadius_def]
  refine Metric.ball_subset_ball' ?_
  have h₂0 : 0 ≤ ν₂ := h₁.trans hle
  have hclear : 0 ≤ (ν₂ - ν₁) / ((1 + ν₁) * (1 + ν₂)) * ‖xE - xP‖ := by
    have hnum : 0 ≤ ν₂ - ν₁ := sub_nonneg.mpr hle
    have hden : 0 < (1 + ν₁) * (1 + ν₂) := by positivity
    positivity
  rw [dist_comm]
  linarith [dist_apCenter_add_apRadius_add_clearance h₁ hle h₂ xE xP]

/-- Strict nesting `C(ν₁) ⊆ interior (C(ν₂))` for `0 ≤ ν₁ < ν₂ < 1`, `δ > 0`, and `x_E ≠ x_P`. -/
theorem captureDisk_subset_interior_captureDisk_of_lt {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (hlt : ν₁ < ν₂)
    (h₂ : ν₂ < 1) {xE xP : E} (hne : xE ≠ xP) {δ : ℝ} (hδ : 0 < δ) :
    captureDisk ν₁ xE xP δ ⊆ interior (captureDisk ν₂ xE xP δ) := by
  rw [interior_captureDisk (h₁.trans hlt.le) h₂ xE xP hδ, captureDisk_def,
    captureCenter_def, captureCenter_def, captureRadius_def, captureRadius_def]
  refine Metric.closedBall_subset_ball' ?_
  have h₂0 : 0 ≤ ν₂ := h₁.trans hlt.le
  have hclear : 0 < (ν₂ - ν₁) / ((1 + ν₁) * (1 + ν₂)) * ‖xE - xP‖ := by
    have hnum : 0 < ν₂ - ν₁ := sub_pos.mpr hlt
    have hden : 0 < (1 + ν₁) * (1 + ν₂) := by positivity
    have hnorm : 0 < ‖xE - xP‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  rw [dist_comm]
  linarith [dist_apCenter_add_apRadius_add_clearance h₁ hlt.le h₂ xE xP]

/-- Strict inclusion of open capture regions `C°(ν₁) ⊂ C°(ν₂)` for `0 ≤ ν₁ < ν₂ < 1`, `δ > 0`,
and `x_E ≠ x_P`. -/
theorem interior_captureDisk_ssubset_interior_captureDisk_of_lt {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁)
    (hlt : ν₁ < ν₂) (h₂ : ν₂ < 1) {xE xP : E} (hne : xE ≠ xP) {δ : ℝ} (hδ : 0 < δ) :
    interior (captureDisk ν₁ xE xP δ) ⊂ interior (captureDisk ν₂ xE xP δ) := by
  refine ⟨interior_captureDisk_subset_interior_captureDisk_of_le h₁ hlt.le h₂ xE xP hδ, ?_⟩
  intro hsub
  set p := captureCenter ν₁ xE xP + (captureRadius ν₁ xE xP δ) • unitVec (xE - xP)
  have hp_mem : p ∈ captureDisk ν₁ xE xP δ := by
    rw [captureDisk_def, mem_closedBall_iff_norm, add_sub_cancel_left]
    have hr : 0 ≤ captureRadius ν₁ xE xP δ :=
      (captureRadius_pos h₁ (hlt.trans h₂) xE xP hδ).le
    rw [norm_smul_of_nonneg hr, norm_unitVec (sub_ne_zero.mpr hne), mul_one]
  have hp_not : p ∉ interior (captureDisk ν₁ xE xP δ) := by
    rw [interior_captureDisk h₁ (hlt.trans h₂) xE xP hδ, mem_ball_iff_norm, add_sub_cancel_left]
    have hr : 0 ≤ captureRadius ν₁ xE xP δ :=
      (captureRadius_pos h₁ (hlt.trans h₂) xE xP hδ).le
    rw [norm_smul_of_nonneg hr, norm_unitVec (sub_ne_zero.mpr hne), mul_one]
    exact lt_irrefl _
  exact hp_not (hsub (captureDisk_subset_interior_captureDisk_of_lt h₁ hlt h₂ hne hδ hp_mem))

end NormedGeometry

section InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact squared-distance identity underlying the Apollonius locus:
`‖x - x_E‖² - ν² ‖x - x_P‖² = (1 - ν²) (‖x - x_A‖² - R_A²)`. -/
theorem apollonius_norm_sq_identity {ν : ℝ} (hν : 1 - ν ^ 2 ≠ 0) (x xE xP : E) :
    ‖x - xE‖ ^ 2 - ν ^ 2 * ‖x - xP‖ ^ 2 =
      (1 - ν ^ 2) * (‖x - apCenter ν xE xP‖ ^ 2 - apRadius ν xE xP ^ 2) := by
  set u := x - apCenter ν xE xP
  set r := xE - xP
  have hxE : x - xE = u + apBeta ν • r := by
    dsimp [u, r]
    rw [← apCenter_sub_evader_of_ne hν xE xP]
    module
  have hxP : x - xP = u + apAlpha ν • r := by
    dsimp [u, r]
    rw [← apCenter_sub_pursuer_of_ne hν xE xP]
    module
  rw [hxE, hxP, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    real_inner_smul_right, real_inner_smul_right, apRadius_def]
  have hβ : apBeta ν = ν ^ 2 * apAlpha ν := rfl
  have hγ : apGamma ν = ν * apAlpha ν := rfl
  rw [hβ, hγ]
  ring

/-- Fundamental Apollonius locus equivalence for the closed disk:
for `ν ∈ [0, 1)`, `x ∈ apDisk ν xE xP ↔ ‖x - x_E‖ ≤ ν ‖x - x_P‖`. -/
theorem mem_apDisk_iff_norm_le {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) {x xE xP : E} :
    x ∈ apDisk ν xE xP ↔ ‖x - xE‖ ≤ ν * ‖x - xP‖ := by
  have h1 : 0 < 1 - ν ^ 2 := one_sub_sq_pos hν₀ hν₁
  have hR : 0 ≤ apRadius ν xE xP := apRadius_nonneg hν₀ hν₁ xE xP
  have hνr : 0 ≤ ν * ‖x - xP‖ := mul_nonneg hν₀ (norm_nonneg _)
  rw [mem_apDisk_iff, ← sq_le_sq₀ (norm_nonneg _) hR, ← sq_le_sq₀ (norm_nonneg _) hνr, mul_pow]
  have hid := apollonius_norm_sq_identity h1.ne' x xE xP
  constructor <;> intro h <;> nlinarith

/-- Fundamental Apollonius locus equivalence for the circle/sphere:
for `ν ∈ [0, 1)`, `x ∈ apCircle ν xE xP ↔ ‖x - x_E‖ = ν ‖x - x_P‖`. -/
theorem mem_apCircle_iff_norm_eq {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) {x xE xP : E} :
    x ∈ apCircle ν xE xP ↔ ‖x - xE‖ = ν * ‖x - xP‖ := by
  have h1 : 0 < 1 - ν ^ 2 := one_sub_sq_pos hν₀ hν₁
  have hR : 0 ≤ apRadius ν xE xP := apRadius_nonneg hν₀ hν₁ xE xP
  have hνr : 0 ≤ ν * ‖x - xP‖ := mul_nonneg hν₀ (norm_nonneg _)
  rw [mem_apCircle_iff, ← sq_eq_sq₀ (norm_nonneg _) hR, ← sq_eq_sq₀ (norm_nonneg _) hνr, mul_pow]
  have hid := apollonius_norm_sq_identity h1.ne' x xE xP
  constructor <;> intro h <;> nlinarith

/-- Strict Apollonius locus equivalence for the open ball about `apCenter`. -/
theorem mem_ball_apCenter_iff_norm_lt {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) {x xE xP : E} :
    x ∈ Metric.ball (apCenter ν xE xP) (apRadius ν xE xP) ↔ ‖x - xE‖ < ν * ‖x - xP‖ := by
  have h1 : 0 < 1 - ν ^ 2 := one_sub_sq_pos hν₀ hν₁
  have hR : 0 ≤ apRadius ν xE xP := apRadius_nonneg hν₀ hν₁ xE xP
  have hνr : 0 ≤ ν * ‖x - xP‖ := mul_nonneg hν₀ (norm_nonneg _)
  rw [mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg _) hR, ← sq_lt_sq₀ (norm_nonneg _) hνr, mul_pow]
  have hid := apollonius_norm_sq_identity h1.ne' x xE xP
  constructor <;> intro h <;> nlinarith

/-- Strict interior locus equivalence `x ∈ interior (apDisk ν xE xP) ↔ ‖x - x_E‖ < ν ‖x - x_P‖`
in any nontrivial real inner product space. -/
theorem mem_interior_apDisk_iff_norm_lt [Nontrivial E] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {x xE xP : E} :
    x ∈ interior (apDisk ν xE xP) ↔ ‖x - xE‖ < ν * ‖x - xP‖ := by
  rw [interior_apDisk_of_nontrivial, mem_ball_apCenter_iff_norm_lt hν₀ hν₁]

/-- Strict interior locus equivalence when `ν ∈ (0, 1)` and `x_E ≠ x_P`. -/
theorem mem_interior_apDisk_iff_norm_lt_of_pos {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    {x xE xP : E} (hne : xE ≠ xP) :
    x ∈ interior (apDisk ν xE xP) ↔ ‖x - xE‖ < ν * ‖x - xP‖ := by
  rw [interior_apDisk_of_pos hν₀ hν₁ hne, mem_ball_apCenter_iff_norm_lt hν₀.le hν₁]

/-- Monotonicity of closed Apollonius disks: for `0 ≤ ν₁ ≤ ν₂ < 1`, `A(ν₁) ⊆ A(ν₂)`. -/
theorem apDisk_subset_apDisk_of_le {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (hle : ν₁ ≤ ν₂) (h₂ : ν₂ < 1)
    (xE xP : E) : apDisk ν₁ xE xP ⊆ apDisk ν₂ xE xP := by
  intro x hx
  rw [mem_apDisk_iff_norm_le h₁ (hle.trans_lt h₂)] at hx
  rw [mem_apDisk_iff_norm_le (h₁.trans hle) h₂]
  exact hx.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- Monotonicity of closed Apollonius disks for strict speed-ratio ordering `0 ≤ ν₁ < ν₂ < 1`. -/
theorem apDisk_subset_apDisk_of_lt {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (hlt : ν₁ < ν₂) (h₂ : ν₂ < 1)
    (xE xP : E) : apDisk ν₁ xE xP ⊆ apDisk ν₂ xE xP :=
  apDisk_subset_apDisk_of_le h₁ hlt.le h₂ xE xP

/-- Self inner product `⟪unitVec x, unitVec x⟫ = 1` for `x ≠ 0`. -/
theorem inner_unitVec_self {x : E} (hx : x ≠ 0) : ⟪unitVec x, unitVec x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitVec hx, one_pow]

/-- Cauchy-Schwarz bound `|⟪unitVec x, y⟫| ≤ ‖y‖`. -/
theorem abs_inner_unitVec_le (x y : E) : |⟪unitVec x, y⟫| ≤ ‖y‖ := by
  calc
    |⟪unitVec x, y⟫| ≤ ‖unitVec x‖ * ‖y‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right (norm_unitVec_le_one x) (norm_nonneg y)
    _ = ‖y‖ := one_mul _

/-- Key squared-norm difference identity: for `x_E ≠ x_P`,
`‖z_P‖² - ‖z_E‖² = (1 - ν²) V`. -/
theorem norm_zPursuer_sq_sub_norm_zEvader_sq (ν : ℝ) (xC : E) (RC : ℝ) {xE xP : E}
    (hne : xE ≠ xP) :
    ‖zPursuer ν xC RC xE xP‖ ^ 2 - ‖zEvader ν xC RC xE xP‖ ^ 2 =
      (1 - ν ^ 2) * lyapV ν xC RC xE xP := by
  set a := RC - apRadius ν xE xP
  set rhat := unitVec (xE - xP)
  set y := centerShift ν xC xE xP
  have hr : ‖rhat‖ = 1 := norm_unitVec (sub_ne_zero.mpr hne)
  rw [zPursuer_eq, zEvader_eq, lyapV_eq_sub_sq]
  change ‖a • rhat + ν • y‖ ^ 2 - ‖(ν * a) • rhat + y‖ ^ 2 =
    (1 - ν ^ 2) * (a ^ 2 - ‖y‖ ^ 2)
  rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, hr, mul_one, mul_one,
    mul_pow, sq_abs, sq_abs, sq_abs]
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

/-- Radial projection `⟪r̂, z_P⟫ = R_C - R_A + ν ⟪r̂, y⟫` for `x_E ≠ x_P`. -/
theorem inner_unitVec_zPursuer (ν : ℝ) (xC : E) (RC : ℝ) {xE xP : E} (hne : xE ≠ xP) :
    ⟪unitVec (xE - xP), zPursuer ν xC RC xE xP⟫ =
      (RC - apRadius ν xE xP) + ν * ⟪unitVec (xE - xP), centerShift ν xC xE xP⟫ := by
  rw [zPursuer_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_unitVec_self (sub_ne_zero.mpr hne), mul_one]

/-- Contradiction step: if `z_P = 0` with `x_E ≠ x_P` and `ν ∈ [0, 1]`, then `d_min ≤ 0`. -/
theorem dMin_le_zero_of_zPursuer_eq_zero {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {xC : E} {RC : ℝ} {xE xP : E} (hne : xE ≠ xP) (hz : zPursuer ν xC RC xE xP = 0) :
    dMin ν xC RC xE xP ≤ 0 := by
  have hproj : (RC - apRadius ν xE xP) +
      ν * ⟪unitVec (xE - xP), centerShift ν xC xE xP⟫ = 0 := by
    rw [← inner_unitVec_zPursuer ν xC RC hne, hz, inner_zero_right]
  have hcs : -‖centerShift ν xC xE xP‖ ≤ ⟪unitVec (xE - xP), centerShift ν xC xE xP⟫ :=
    (abs_le.mp (abs_inner_unitVec_le _ _)).1
  have hsub : RC - apRadius ν xE xP ≤ ν * ‖centerShift ν xC xE xP‖ := by
    nlinarith
  rw [dMin_def]
  have hy : 0 ≤ ‖centerShift ν xC xE xP‖ := norm_nonneg _
  nlinarith

end InnerProductGeometry

section EuclideanSpaces

/-- Planar specialization (`ℝ²`): compactness of the Apollonius disk. -/
theorem isCompact_apDisk_fin2 (ν : ℝ) (xE xP : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (apDisk ν xE xP) :=
  isCompact_apDisk ν xE xP

/-- Planar specialization (`ℝ²`): strict interior locus equivalence. -/
theorem mem_interior_apDisk_fin2_iff {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {x xE xP : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interior (apDisk ν xE xP) ↔ ‖x - xE‖ < ν * ‖x - xP‖ :=
  mem_interior_apDisk_iff_norm_lt hν₀ hν₁

/-- Planar specialization (`ℝ²`): algebraic containment equivalence `0 < d_min ↔ A ⊆ interior C`. -/
theorem dMin_pos_iff_apDisk_subset_interior_captureDisk_fin2 {ν : ℝ} (hν₀ : 0 ≤ ν)
    (hν₁ : ν < 1) {xE₀ xP₀ xE xP : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} :
    0 < dMin ν (captureCenter ν xE₀ xP₀) (captureRadius ν xE₀ xP₀ δ) xE xP ↔
      apDisk ν xE xP ⊆ interior (captureDisk ν xE₀ xP₀ δ) :=
  dMin_pos_iff_apDisk_subset_interior_captureDisk hν₀ hν₁

/-- Three-dimensional specialization (`ℝ³`): compactness of the Apollonius sphere ball. -/
theorem isCompact_apDisk_fin3 (ν : ℝ) (xE xP : EuclideanSpace ℝ (Fin 3)) :
    IsCompact (apDisk ν xE xP) :=
  isCompact_apDisk ν xE xP

/-- Three-dimensional specialization (`ℝ³`): strict interior locus equivalence. -/
theorem mem_interior_apDisk_fin3_iff {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {x xE xP : EuclideanSpace ℝ (Fin 3)} :
    x ∈ interior (apDisk ν xE xP) ↔ ‖x - xE‖ < ν * ‖x - xP‖ :=
  mem_interior_apDisk_iff_norm_lt hν₀ hν₁

end EuclideanSpaces

end Papers.arxiv_2111_09205

end

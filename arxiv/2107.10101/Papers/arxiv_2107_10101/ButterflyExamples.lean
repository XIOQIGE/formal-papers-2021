/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Vasquez-Beltran, B. Jayawardhana, R.
   Peletier, "Modeling and analysis of Duhem hysteresis operators with butterfly loops",
   arXiv:2107.10101v1, https://arxiv.org/abs/2107.10101. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10101.ButterflyModel

import Papers.arxiv_2107_10101.Accommodation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Set.Finite.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cubic Butterfly and Sinusoidal Multi-Loop Duhem Examples

This module formalizes Subsections IV-A–IV-C (`main.tex`, lines
1106–1207, Eqs. (32)–(41)) of M. A. Vasquez-Beltran, B. Jayawardhana, and R. Peletier, *Modeling
and analysis of Duhem hysteresis operators with butterfly loops* (`arXiv:2107.10101v1`) under
standard Lean axioms:

* **Subsection IV-A (`CubicButterflyExample`)**: cubic butterfly zero-level curves and vector
  fields (`cubicCurve₁`, `cubicCurve₂`, `cubicButterflyF₁`, `cubicButterflyF₂`,
  ``, ``,
  ``, ``), asymptotic slope dominance,
  three-point intersecting butterfly periodic orbit existence (`cubicButterfly_exists_orbit`),
  global periodic attraction (`cubicButterfly_attracts_all`), and concrete unit parameter
  instantiations (`cubicButterfly_unit_example`, `cubicButterfly_unit_attracts_all`).
* **Subsection IV-B (`OppositeCubicButterflyExample`)**: opposite-orientation cubic butterfly
  vector fields (`oppCubicButterflyF₁`, `oppCubicButterflyF₂`,
  ``, ``) via
  reflection conjugacy `γ ↦ -γ`, positive invariance, reversed-orientation butterfly periodic
  orbit existence and attraction (`oppCubicButterfly_exists_orbit`,
  `oppCubicButterfly_attracts_all`), and concrete unit instantiation
  (`oppCubicButterfly_unit_example`).
* **Subsection IV-C (`SinusoidalMultiLoopExample`)**: sinusoidal multi-loop zero-level curves and
  vector fields (`sinMultiCurve₁`, `sinMultiCurve₂`, `sinMultiF₁`, `sinMultiF₂`,
  ``, ``, ``,
  ``), global accommodation (`sinMulti_unique_periodic_attractor`),
  closed-form ascending and descending branch solutions on `[-12, 12]` (`sinMulti_upBranch_eq`,
  `sinMulti_downBranch_eq`), existence of at least 12 interior branch crossings on the unique
  periodic orbit (`sinMulti_periodicOrbit_multiloop`), and infinitely many zero-level curve
  crossings (`sinMulti_crossings_infinite`).
* **Definitional API lemmas**: `cubicCurve₁_def`, `cubicCurve₂_def`, `cubicButterflyF₁_def`,
  `cubicButterflyF₂_def`, `oppCubicButterflyF₁_def`, `oppCubicButterflyF₂_def`,
  `sinMultiCurve₁_def`, `sinMultiCurve₂_def`, `sinMultiF₁_def`, `sinMultiF₂_def`,
  `sinMultiA₁_def`, and `sinMultiA₂_def`.
-/

@[expose] public section

namespace Papers.arxiv_2107_10101

open DuhemHysteresis Filter Function MeasureTheory Set
open scoped Topology

section CubicButterflyExample

/-- Cubic ascending zero-level curve `c₁ v = a₁ + a₂ v + a₃ v³`
(``). -/
def cubicCurve₁ (a₁ a₂ a₃ v : ℝ) : ℝ := a₁ + a₂ * v + a₃ * v ^ 3

theorem cubicCurve₁_def (a₁ a₂ a₃ : ℝ) :
    cubicCurve₁ a₁ a₂ a₃ = fun v ↦ a₁ + a₂ * v + a₃ * v ^ 3 := rfl

@[simp, grind =] theorem cubicCurve₁_apply (a₁ a₂ a₃ v : ℝ) :
    cubicCurve₁ a₁ a₂ a₃ v = a₁ + a₂ * v + a₃ * v ^ 3 := rfl

/-- Cubic descending zero-level curve `c₂ v = -b₁ - b₂ v - b₃ v³`
(``). -/
def cubicCurve₂ (b₁ b₂ b₃ v : ℝ) : ℝ := -b₁ - b₂ * v - b₃ * v ^ 3

theorem cubicCurve₂_def (b₁ b₂ b₃ : ℝ) :
    cubicCurve₂ b₁ b₂ b₃ = fun v ↦ -b₁ - b₂ * v - b₃ * v ^ 3 := rfl

@[simp, grind =] theorem cubicCurve₂_apply (b₁ b₂ b₃ v : ℝ) :
    cubicCurve₂ b₁ b₂ b₃ v = -b₁ - b₂ * v - b₃ * v ^ 3 := rfl

/-- Cubic butterfly ascending vector field `f₁ v γ = a₁ + a₂ v + a₃ v³ - γ`
(``). -/
def cubicButterflyF₁ (a₁ a₂ a₃ v γ : ℝ) : ℝ :=
  signedDistanceField₁ (cubicCurve₁ a₁ a₂ a₃) v γ

theorem cubicButterflyF₁_def (a₁ a₂ a₃ : ℝ) :
    cubicButterflyF₁ a₁ a₂ a₃ = signedDistanceField₁ (cubicCurve₁ a₁ a₂ a₃) := rfl

@[simp, grind =] theorem cubicButterflyF₁_apply (a₁ a₂ a₃ v γ : ℝ) :
    cubicButterflyF₁ a₁ a₂ a₃ v γ = a₁ + a₂ * v + a₃ * v ^ 3 - γ := rfl

/-- Cubic butterfly descending vector field `f₂ v γ = b₁ + b₂ v + b₃ v³ + γ`
(``). -/
def cubicButterflyF₂ (b₁ b₂ b₃ v γ : ℝ) : ℝ :=
  signedDistanceField₂ (cubicCurve₂ b₁ b₂ b₃) v γ

theorem cubicButterflyF₂_def (b₁ b₂ b₃ : ℝ) :
    cubicButterflyF₂ b₁ b₂ b₃ = signedDistanceField₂ (cubicCurve₂ b₁ b₂ b₃) := rfl

@[simp, grind =] theorem cubicButterflyF₂_apply (b₁ b₂ b₃ v γ : ℝ) :
    cubicButterflyF₂ b₁ b₂ b₃ v γ = b₁ + b₂ * v + b₃ * v ^ 3 + γ := by
  simp only [cubicButterflyF₂, signedDistanceField₂_apply, cubicCurve₂_apply]; ring

/-- Explicit continuous anhysteresis curve for `(cubicButterflyF₁, cubicButterflyF₂)`. -/
noncomputable def cubicAnhysteresis (a₁ a₂ a₃ b₁ b₂ b₃ v : ℝ) : ℝ :=
  ((a₁ - b₁) + (a₂ - b₂) * v + (a₃ - b₃) * v ^ 3) / 2

theorem cubicAnhysteresis_def (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    cubicAnhysteresis a₁ a₂ a₃ b₁ b₂ b₃ =
      fun v ↦ ((a₁ - b₁) + (a₂ - b₂) * v + (a₃ - b₃) * v ^ 3) / 2 := rfl

@[simp, grind =] theorem cubicAnhysteresis_apply (a₁ a₂ a₃ b₁ b₂ b₃ v : ℝ) :
    cubicAnhysteresis a₁ a₂ a₃ b₁ b₂ b₃ v =
      ((a₁ - b₁) + (a₂ - b₂) * v + (a₃ - b₃) * v ^ 3) / 2 := rfl

theorem cubicButterfly_isAnhysteresis (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    IsAnhysteresisFunction (cubicButterflyF₁ a₁ a₂ a₃) (cubicButterflyF₂ b₁ b₂ b₃)
      (cubicAnhysteresis a₁ a₂ a₃ b₁ b₂ b₃) :=
  ⟨by rw [cubicAnhysteresis_def]; fun_prop, fun v ↦ by
    simp only [cubicButterflyF₁_apply, cubicButterflyF₂_apply, cubicAnhysteresis_apply]; ring⟩

theorem cubicCurve₁_mono {a₁ a₂ a₃ : ℝ} (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) :
    Monotone (cubicCurve₁ a₁ a₂ a₃) := fun _ _ hxy ↦ by
  have := (by decide : Odd 3).pow_le_pow.mpr hxy; simp only [cubicCurve₁_apply]; nlinarith

theorem cubicCurve₁_strictMono {a₁ a₂ a₃ : ℝ} (ha₂ : 0 ≤ a₂) (ha₃ : 0 < a₃) :
    StrictMono (cubicCurve₁ a₁ a₂ a₃) := fun _ _ hxy ↦ by
  have := (by decide : Odd 3).pow_lt_pow.mpr hxy; simp only [cubicCurve₁_apply]; nlinarith

theorem cubicCurve₂_anti {b₁ b₂ b₃ : ℝ} (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) :
    Antitone (cubicCurve₂ b₁ b₂ b₃) := fun _ _ hxy ↦ by
  have := (by decide : Odd 3).pow_le_pow.mpr hxy; simp only [cubicCurve₂_apply]; nlinarith

theorem cubicCurve₂_strictAnti {b₁ b₂ b₃ : ℝ} (hb₂ : 0 ≤ b₂) (hb₃ : 0 < b₃) :
    StrictAnti (cubicCurve₂ b₁ b₂ b₃) := fun _ _ hxy ↦ by
  have := (by decide : Odd 3).pow_lt_pow.mpr hxy; simp only [cubicCurve₂_apply]; nlinarith

theorem cubicButterfly_isDuhemButterflySystem {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) :
    IsDuhemButterflySystem (cubicButterflyF₁ a₁ a₂ a₃) (cubicButterflyF₂ b₁ b₂ b₃)
      (cubicCurve₁ a₁ a₂ a₃) (cubicCurve₂ b₁ b₂ b₃) :=
  signedDistance_isDuhemButterflySystem (by rw [cubicCurve₁_def]; fun_prop)
    (by rw [cubicCurve₂_def]; fun_prop) (cubicCurve₁_mono ha₂ ha₃) (cubicCurve₂_anti hb₂ hb₃)

theorem cubicButterfly_existsUnique_crossing {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (hab₂ : 0 ≤ a₂ + b₂) (hab₃ : 0 < a₃ + b₃) :
    ∃! v_f : ℝ, cubicCurve₁ a₁ a₂ a₃ v_f = cubicCurve₂ b₁ b₂ b₃ v_f := by
  let p : ℝ → ℝ := fun v ↦ (a₁ + b₁) + (a₂ + b₂) * v + (a₃ + b₃) * v ^ 3
  have hp_iff (v : ℝ) : p v = 0 ↔ cubicCurve₁ a₁ a₂ a₃ v = cubicCurve₂ b₁ b₂ b₃ v := by
    simp only [p, cubicCurve₁_apply, cubicCurve₂_apply]; constructor <;> intro h <;> linarith
  set R : ℝ := max 1 ((|a₁ + b₁| + 1) / (a₃ + b₃))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : |a₁ + b₁| + 1 ≤ (a₃ + b₃) * R := by
    have hm := mul_le_mul_of_nonneg_left (le_max_right 1 ((|a₁ + b₁| + 1) / (a₃ + b₃))) hab₃.le
    rwa [mul_div_cancel₀ _ hab₃.ne'] at hm
  have hR3 : R ≤ R ^ 3 := by have : 1 ≤ R ^ 2 := (by nlinarith); nlinarith
  have hpos : 0 ≤ p R := by
    have := mul_le_mul_of_nonneg_left hR3 hab₃.le
    have := mul_nonneg hab₂ (by linarith : 0 ≤ R)
    dsimp only [p]; linarith [neg_abs_le (a₁ + b₁)]
  have hneg : p (-R) ≤ 0 := by
    have : (a₃ + b₃) * (-R) ^ 3 ≤ (a₃ + b₃) * (-R) := by
      rw [show (-R) ^ 3 = -(R ^ 3) by ring]; nlinarith
    have := mul_nonpos_of_nonneg_of_nonpos hab₂ (by linarith : -R ≤ 0)
    dsimp only [p]; linarith [le_abs_self (a₁ + b₁)]
  obtain ⟨v_f, _, hv_f⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
    (by fun_prop : Continuous p).continuousOn ⟨hneg, hpos⟩
  exact ⟨v_f, (hp_iff v_f).mp hv_f, fun w hw ↦
    (cubicCurve₁_strictMono hab₂ hab₃).injective (((hp_iff w).mpr hw).trans hv_f.symm)⟩

private lemma integral_cubic_poly (c₀ c₁ c₃ a b : ℝ) :
    ∫ s in a..b, (c₀ + c₁ * s + c₃ * s ^ 3) =
      (c₀ * b + (c₁ / 2) * b ^ 2 + (c₃ / 4) * b ^ 4) -
      (c₀ * a + (c₁ / 2) * a ^ 2 + (c₃ / 4) * a ^ 4) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ c₀ * s + (c₁ / 2) * s ^ 2 + (c₃ / 4) * s ^ 4)
    (fun s _ ↦ ((((hasDerivAt_id s).const_mul c₀).congr_deriv (mul_one _)).add
      ((hasDerivAt_pow 2 s).const_mul (c₁ / 2))).add ((hasDerivAt_pow 4 s).const_mul (c₃ / 4))
      |>.congr_deriv (by ring))
    ((by fun_prop : Continuous fun s : ℝ ↦ c₀ + c₁ * s + c₃ * s ^ 3).intervalIntegrable a b)

private lemma tendsto_quartic_atTop {c₄ c₃ c₂ c₁ c₀ : ℝ} (hc₄ : 0 < c₄) :
    Tendsto (fun v : ℝ ↦ c₄ * v ^ 4 + c₃ * v ^ 3 + c₂ * v ^ 2 + c₁ * v + c₀) atTop atTop := by
  set K : ℝ := |c₃| + |c₂| + |c₁| + |c₀|
  rw [tendsto_atTop_atTop]
  refine fun M ↦ ⟨max 1 ((K + |M| + 1) / c₄), fun v hv ↦ ?_⟩
  have hv1 : 1 ≤ v := (le_max_left _ _).trans hv
  have hv2 : K + |M| + 1 ≤ c₄ * v := by
    have hm := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hv) hc₄.le
    rwa [mul_div_cancel₀ _ hc₄.ne'] at hm
  have hv_sq : 1 ≤ v ^ 2 := by nlinarith
  have hv3 : 1 ≤ v ^ 3 := by nlinarith
  have h3 : -(|c₃| * v ^ 3) ≤ c₃ * v ^ 3 := by nlinarith [neg_abs_le c₃]
  have h2 : -(|c₂| * v ^ 3) ≤ c₂ * v ^ 2 := by
    have : v ^ 2 ≤ v ^ 3 := (by nlinarith); nlinarith [neg_abs_le c₂, abs_nonneg c₂]
  have h1 : -(|c₁| * v ^ 3) ≤ c₁ * v := by
    have : v ≤ v ^ 3 := (by nlinarith); nlinarith [neg_abs_le c₁, abs_nonneg c₁]
  have h0 : -(|c₀| * v ^ 3) ≤ c₀ := by nlinarith [neg_abs_le c₀, abs_nonneg c₀]
  have hlead :=
    mul_le_mul hv3 (by linarith : |M| + 1 ≤ c₄ * v - K) (by positivity) (by positivity)
  linarith [le_abs_self M, show v ^ 3 * (c₄ * v - K) = c₄ * v ^ 4 - K * v ^ 3 by ring]

theorem cubicButterfly_dom_left {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} (ha₃ : 0 < a₃) (v_a γ_a : ℝ) :
    Tendsto (fun v : ℝ ↦ (cubicCurve₂ b₁ b₂ b₃ v_a - cubicCurve₂ b₁ b₂ b₃ v) -
      ∫ s in v..v_a, cubicButterflyF₁ a₁ a₂ a₃ s γ_a) atBot atTop := by
  set C₀ := (a₃ / 4) * v_a ^ 4 + b₃ * v_a ^ 3 + (a₂ / 2) * v_a ^ 2 + (a₁ - γ_a + b₂) * v_a
  have heq : (fun v : ℝ ↦ (cubicCurve₂ b₁ b₂ b₃ v_a - cubicCurve₂ b₁ b₂ b₃ v) -
      ∫ s in v..v_a, cubicButterflyF₁ a₁ a₂ a₃ s γ_a) =
      fun v ↦ (a₃ / 4) * (-v) ^ 4 + (-b₃) * (-v) ^ 3 + (a₂ / 2) * (-v) ^ 2 +
        (-(a₁ - γ_a + b₂)) * (-v) + (-C₀) := by
    ext v
    rw [show (fun s ↦ cubicButterflyF₁ a₁ a₂ a₃ s γ_a) =
        fun s ↦ (a₁ - γ_a) + a₂ * s + a₃ * s ^ 3 from
        funext fun s ↦ by simp only [cubicButterflyF₁_apply]; ring,
      integral_cubic_poly, cubicCurve₂_apply, cubicCurve₂_apply]
    simp only [C₀]; ring
  exact heq ▸ (tendsto_quartic_atTop (by positivity : 0 < a₃ / 4)).comp tendsto_neg_atBot_atTop

theorem cubicButterfly_dom_right {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} (hb₃ : 0 < b₃) (v_a ζ_a : ℝ) :
    Tendsto (fun v : ℝ ↦ (cubicCurve₁ a₁ a₂ a₃ v_a - cubicCurve₁ a₁ a₂ a₃ v) +
      ∫ s in v_a..v, cubicButterflyF₂ b₁ b₂ b₃ s ζ_a) atTop atTop := by
  set C₀ := (b₃ / 4) * v_a ^ 4 - a₃ * v_a ^ 3 + (b₂ / 2) * v_a ^ 2 + (b₁ + ζ_a - a₂) * v_a
  have heq : (fun v : ℝ ↦ (cubicCurve₁ a₁ a₂ a₃ v_a - cubicCurve₁ a₁ a₂ a₃ v) +
      ∫ s in v_a..v, cubicButterflyF₂ b₁ b₂ b₃ s ζ_a) =
      fun v ↦ (b₃ / 4) * v ^ 4 + (-a₃) * v ^ 3 + (b₂ / 2) * v ^ 2 +
        (b₁ + ζ_a - a₂) * v + (-C₀) := by
    ext v
    rw [show (fun s ↦ cubicButterflyF₂ b₁ b₂ b₃ s ζ_a) =
        fun s ↦ (b₁ + ζ_a) + b₂ * s + b₃ * s ^ 3 from
        funext fun s ↦ by simp only [cubicButterflyF₂_apply]; ring,
      integral_cubic_poly, cubicCurve₁_apply, cubicCurve₁_apply]
    simp only [C₀]; ring
  exact heq ▸ tendsto_quartic_atTop (by positivity : 0 < b₃ / 4)

private lemma cubicCurve₂_unbdd_below {b₁ b₂ b₃ : ℝ} (hb₂ : 0 ≤ b₂) (hb₃ : 0 < b₃) (M : ℝ) :
    ∃ v : ℝ, cubicCurve₂ b₁ b₂ b₃ v < M := by
  set v := max 1 ((|M| + |b₁| + 1) / b₃)
  have hv1 : 1 ≤ v := le_max_left _ _
  have hv3 : v ≤ v ^ 3 := by have : 1 ≤ v ^ 2 := (by nlinarith); nlinarith
  have hm := mul_le_mul_of_nonneg_left (le_max_right 1 ((|M| + |b₁| + 1) / b₃)) hb₃.le
  rw [mul_div_cancel₀ _ hb₃.ne'] at hm
  have : |M| + |b₁| + 1 ≤ b₃ * v ^ 3 := by nlinarith
  have := mul_nonneg hb₂ (by linarith : 0 ≤ v)
  exact ⟨v, by simp only [cubicCurve₂_apply]; linarith [neg_abs_le M, neg_abs_le b₁]⟩

theorem cubicButterfly_exists_orbit {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha₂ : 0 ≤ a₂) (ha₃ : 0 < a₃) (hb₂ : 0 ≤ b₂) (hb₃ : 0 < b₃)
    {v_f : ℝ} (hcross : cubicCurve₁ a₁ a₂ a₃ v_f = cubicCurve₂ b₁ b₂ b₃ v_f)
    {v_a_plus : ℝ} (ha_plus : v_a_plus < v_f) :
    ∃ v_a_minus v_min v_x v_max : ℝ,
      v_f < v_a_minus ∧
      v_min < v_a_plus ∧ v_a_plus < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max ∧
      let f₁ := cubicButterflyF₁ a₁ a₂ a₃
      let f₂ := cubicButterflyF₂ b₁ b₂ b₃
      let γ₁ := globalUpBranch f₁ f₂ v_a_plus (cubicCurve₁ a₁ a₂ a₃ v_a_plus)
      let γ₂ := globalDownBranch f₁ f₂ v_a_minus (cubicCurve₂ b₁ b₂ b₃ v_a_minus)
      γ₁ v_min = γ₂ v_min ∧ γ₁ v_x = γ₂ v_x ∧ γ₁ v_max = γ₂ v_max ∧
      poincareMap f₁ f₂ v_min v_max (γ₁ v_min) = γ₁ v_min :=
  duhem_butterfly_orbit (cubicButterfly_isDuhemButterflySystem ha₂ ha₃.le hb₂ hb₃.le)
    (cubicCurve₁_strictMono ha₂ ha₃) (cubicCurve₂_strictAnti hb₂ hb₃) hcross
    (cubicCurve₂_unbdd_below hb₂ hb₃) (cubicButterfly_dom_left ha₃)
    (cubicButterfly_dom_right hb₃) ha_plus

theorem cubicButterfly_attracts_all {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha₂ : 0 ≤ a₂) (ha₃ : 0 < a₃) (hb₂ : 0 ≤ b₂) (hb₃ : 0 < b₃)
    {v_f : ℝ} (hcross : cubicCurve₁ a₁ a₂ a₃ v_f = cubicCurve₂ b₁ b₂ b₃ v_f)
    {v_a_plus : ℝ} (ha_plus : v_a_plus < v_f) :
    ∃ v_a_minus v_min v_x v_max : ℝ,
      v_f < v_a_minus ∧
      v_min < v_a_plus ∧ v_a_plus < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max ∧
      let f₁ := cubicButterflyF₁ a₁ a₂ a₃
      let f₂ := cubicButterflyF₂ b₁ b₂ b₃
      let γ₁ := globalUpBranch f₁ f₂ v_a_plus (cubicCurve₁ a₁ a₂ a₃ v_a_plus)
      let γ₂ := globalDownBranch f₁ f₂ v_a_minus (cubicCurve₂ b₁ b₂ b₃ v_a_minus)
      γ₁ v_min = γ₂ v_min ∧ γ₁ v_x = γ₂ v_x ∧ γ₁ v_max = γ₂ v_max ∧
      AttractsToButterflyOrbit f₁ f₂ v_min v_max γ₁ γ₂ :=
  duhem_butterfly_periodic_attractor (cubicButterfly_isDuhemButterflySystem ha₂ ha₃.le hb₂ hb₃.le)
    (cubicCurve₁_strictMono ha₂ ha₃) (cubicCurve₂_strictAnti hb₂ hb₃) hcross
    (cubicCurve₂_unbdd_below hb₂ hb₃) (cubicButterfly_dom_left ha₃)
    (cubicButterfly_dom_right hb₃) (cubicButterfly_isAnhysteresis a₁ a₂ a₃ b₁ b₂ b₃) ha_plus

/-- Concrete unit cubic butterfly instantiation (`a₁ = 0, a₂ = 1, a₃ = 1, b₁ = 0, b₂ = 1,
b₃ = 1, v_f = 0, v_{a+} = -1`). -/
theorem cubicButterfly_unit_example :
    ∃ v_a_minus v_min v_x v_max : ℝ,
      0 < v_a_minus ∧
      v_min < -1 ∧ -1 < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max ∧
      let f₁ := cubicButterflyF₁ 0 1 1
      let f₂ := cubicButterflyF₂ 0 1 1
      let γ₁ := globalUpBranch f₁ f₂ (-1) (cubicCurve₁ 0 1 1 (-1))
      let γ₂ := globalDownBranch f₁ f₂ v_a_minus (cubicCurve₂ 0 1 1 v_a_minus)
      γ₁ v_min = γ₂ v_min ∧ γ₁ v_x = γ₂ v_x ∧ γ₁ v_max = γ₂ v_max ∧
      poincareMap f₁ f₂ v_min v_max (γ₁ v_min) = γ₁ v_min :=
  cubicButterfly_exists_orbit (a₁ := 0) (a₂ := 1) (a₃ := 1) (b₁ := 0) (b₂ := 1) (b₃ := 1)
    zero_le_one zero_lt_one zero_le_one zero_lt_one
    (by norm_num : cubicCurve₁ 0 1 1 0 = cubicCurve₂ 0 1 1 0) (by norm_num : (-1 : ℝ) < 0)

/-- Concrete unit cubic butterfly global attraction instantiation (`a₁ = 0, a₂ = 1, a₃ = 1,
b₁ = 0, b₂ = 1, b₃ = 1, v_f = 0, v_{a+} = -1`). -/
theorem cubicButterfly_unit_attracts_all :
    ∃ v_a_minus v_min v_x v_max : ℝ,
      0 < v_a_minus ∧
      v_min < -1 ∧ -1 < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max ∧
      let f₁ := cubicButterflyF₁ 0 1 1
      let f₂ := cubicButterflyF₂ 0 1 1
      let γ₁ := globalUpBranch f₁ f₂ (-1) (cubicCurve₁ 0 1 1 (-1))
      let γ₂ := globalDownBranch f₁ f₂ v_a_minus (cubicCurve₂ 0 1 1 v_a_minus)
      γ₁ v_min = γ₂ v_min ∧ γ₁ v_x = γ₂ v_x ∧ γ₁ v_max = γ₂ v_max ∧
      AttractsToButterflyOrbit f₁ f₂ v_min v_max γ₁ γ₂ :=
  cubicButterfly_attracts_all (a₁ := 0) (a₂ := 1) (a₃ := 1) (b₁ := 0) (b₂ := 1) (b₃ := 1)
    zero_le_one zero_lt_one zero_le_one zero_lt_one
    (by norm_num : cubicCurve₁ 0 1 1 0 = cubicCurve₂ 0 1 1 0) (by norm_num : (-1 : ℝ) < 0)

end CubicButterflyExample

section OppositeCubicButterflyExample

/-- Opposite-orientation cubic ascending field `f₁ v γ = -a₁ - a₂ v - a₃ v³ - γ`
(``). -/
def oppCubicButterflyF₁ (a₁ a₂ a₃ v γ : ℝ) : ℝ := -cubicCurve₁ a₁ a₂ a₃ v - γ

theorem oppCubicButterflyF₁_def (a₁ a₂ a₃ : ℝ) :
    oppCubicButterflyF₁ a₁ a₂ a₃ = fun v γ ↦ -cubicCurve₁ a₁ a₂ a₃ v - γ := rfl

@[simp, grind =] theorem oppCubicButterflyF₁_apply (a₁ a₂ a₃ v γ : ℝ) :
    oppCubicButterflyF₁ a₁ a₂ a₃ v γ = -a₁ - a₂ * v - a₃ * v ^ 3 - γ := by
  simp only [oppCubicButterflyF₁, cubicCurve₁_apply]; ring

/-- Opposite-orientation cubic descending field `f₂ v γ = -b₁ - b₂ v - b₃ v³ + γ`
(``). -/
def oppCubicButterflyF₂ (b₁ b₂ b₃ v γ : ℝ) : ℝ := -(-cubicCurve₂ b₁ b₂ b₃ v - γ)

theorem oppCubicButterflyF₂_def (b₁ b₂ b₃ : ℝ) :
    oppCubicButterflyF₂ b₁ b₂ b₃ = fun v γ ↦ -(-cubicCurve₂ b₁ b₂ b₃ v - γ) := rfl

@[simp, grind =] theorem oppCubicButterflyF₂_apply (b₁ b₂ b₃ v γ : ℝ) :
    oppCubicButterflyF₂ b₁ b₂ b₃ v γ = -b₁ - b₂ * v - b₃ * v ^ 3 + γ := by
  simp only [oppCubicButterflyF₂, cubicCurve₂_apply]; ring

private lemma oppCubicButterflyF₁_eq_negConj (a₁ a₂ a₃ : ℝ) :
    oppCubicButterflyF₁ a₁ a₂ a₃ = negConjField (cubicButterflyF₁ a₁ a₂ a₃) := by
  ext v γ; simp only [oppCubicButterflyF₁_apply, negConjField_apply, cubicButterflyF₁_apply]; ring

private lemma oppCubicButterflyF₂_eq_negConj (b₁ b₂ b₃ : ℝ) :
    oppCubicButterflyF₂ b₁ b₂ b₃ = negConjField (cubicButterflyF₂ b₁ b₂ b₃) := by
  ext v γ; simp only [oppCubicButterflyF₂_apply, negConjField_apply, cubicButterflyF₂_apply]; ring

private lemma oppCubicButterfly_isBabuskaMonotone (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    IsBabuskaMonotone (oppCubicButterflyF₁ a₁ a₂ a₃) (oppCubicButterflyF₂ b₁ b₂ b₃) :=
  ⟨fun _ _ _ h ↦ by simp only [oppCubicButterflyF₁_apply]; linarith,
   fun _ _ _ h ↦ by simp only [oppCubicButterflyF₂_apply]; linarith⟩

private lemma cubicButterfly_branch_data (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    Continuous (Function.uncurry (cubicButterflyF₁ a₁ a₂ a₃)) ∧
    Continuous (Function.uncurry (cubicButterflyF₂ b₁ b₂ b₃)) ∧
    IsDuhemOneSidedLipschitz (cubicButterflyF₁ a₁ a₂ a₃) (cubicButterflyF₂ b₁ b₂ b₃)
      (fun _ ↦ 0) (fun _ ↦ 0) ∧
    IsDuhemBackwardLipschitz (cubicButterflyF₁ a₁ a₂ a₃) (cubicButterflyF₂ b₁ b₂ b₃)
      (fun _ ↦ 1) (fun _ ↦ 1) :=
  ⟨(by fun_prop : Continuous fun p : ℝ × ℝ ↦ a₁ + a₂ * p.1 + a₃ * p.1 ^ 3 - p.2),
   (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 - (-b₁ - b₂ * p.1 - b₃ * p.1 ^ 3)),
   ⟨fun _ _ _ ↦ by simp only [cubicButterflyF₁_apply]; nlinarith,
    fun _ _ _ ↦ by simp only [cubicButterflyF₂_apply]; nlinarith⟩,
   ⟨fun _ _ _ ↦ by simp only [cubicButterflyF₁_apply]; nlinarith,
    fun _ _ _ ↦ by simp only [cubicButterflyF₂_apply]; nlinarith⟩⟩

theorem oppCubicButterfly_upBranch_eq (a₁ a₂ a₃ b₁ b₂ b₃ v₀ γ₀ v : ℝ) :
    globalUpBranch (oppCubicButterflyF₁ a₁ a₂ a₃) (oppCubicButterflyF₂ b₁ b₂ b₃) v₀ γ₀ v =
      -globalUpBranch (cubicButterflyF₁ a₁ a₂ a₃) (cubicButterflyF₂ b₁ b₂ b₃) v₀ (-γ₀) v := by
  obtain ⟨hf₁, hf₂, hLip, hBack⟩ := cubicButterfly_branch_data a₁ a₂ a₃ b₁ b₂ b₃
  simpa only [oppCubicButterflyF₁_eq_negConj, oppCubicButterflyF₂_eq_negConj, neg_neg] using
    globalUpBranch_negConjField hf₁ hf₂ hLip continuous_const continuous_const hBack
      continuous_const continuous_const v₀ (-γ₀) v

theorem oppCubicButterfly_downBranch_eq (a₁ a₂ a₃ b₁ b₂ b₃ v₀ ζ₀ v : ℝ) :
    globalDownBranch (oppCubicButterflyF₁ a₁ a₂ a₃) (oppCubicButterflyF₂ b₁ b₂ b₃) v₀ ζ₀ v =
      -globalDownBranch (cubicButterflyF₁ a₁ a₂ a₃) (cubicButterflyF₂ b₁ b₂ b₃) v₀ (-ζ₀) v := by
  obtain ⟨hf₁, hf₂, hLip, hBack⟩ := cubicButterfly_branch_data a₁ a₂ a₃ b₁ b₂ b₃
  simpa only [oppCubicButterflyF₁_eq_negConj, oppCubicButterflyF₂_eq_negConj, neg_neg] using
    globalDownBranch_negConjField hf₁ hf₂ hLip continuous_const continuous_const hBack
      continuous_const continuous_const v₀ (-ζ₀) v

theorem oppCubicButterfly_poincareMap_eq {a₁ a₂ a₃ b₁ b₂ b₃ v_min v_max : ℝ}
    (hv : v_min ≤ v_max) (γ : ℝ) :
    poincareMap (oppCubicButterflyF₁ a₁ a₂ a₃) (oppCubicButterflyF₂ b₁ b₂ b₃) v_min v_max γ =
      -poincareMap (cubicButterflyF₁ a₁ a₂ a₃) (cubicButterflyF₂ b₁ b₂ b₃) v_min v_max (-γ) := by
  obtain ⟨hf₁, hf₂, hLip, _⟩ := cubicButterfly_branch_data a₁ a₂ a₃ b₁ b₂ b₃
  simpa only [oppCubicButterflyF₁_eq_negConj, oppCubicButterflyF₂_eq_negConj, neg_neg] using
    poincareMap_negConjField hf₁ hf₂ hLip continuous_const continuous_const hv (-γ)

theorem oppCubicButterfly_positive_invariance_up {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (uPlus : ℝ → ℝ) {γ₀ : ℝ}
    (hinit : (uPlus 0, γ₀) ∈ superlevelSet₁ (fun v ↦ -cubicCurve₁ a₁ a₂ a₃ v)) :
    ∀ v : ℝ, uPlus 0 ≤ v →
      (v, upParam (oppCubicButterflyF₁ a₁ a₂ a₃) (oppCubicButterflyF₂ b₁ b₂ b₃) uPlus v γ₀) ∈
        superlevelSet₁ (fun v ↦ -cubicCurve₁ a₁ a₂ a₃ v) := by
  obtain ⟨hf₁, hf₂, _, _⟩ := cubicButterfly_branch_data a₁ a₂ a₃ b₁ b₂ b₃
  exact sol_positive_invariance_up_opposite
    (oppCubicButterflyF₁_eq_negConj a₁ a₂ a₃ ▸ continuous_negConjField hf₁)
    (oppCubicButterflyF₂_eq_negConj b₁ b₂ b₃ ▸ continuous_negConjField hf₂)
    (oppCubicButterfly_isBabuskaMonotone ..)
    (by rw [cubicCurve₁_def]; fun_prop : Continuous (fun v ↦ -cubicCurve₁ a₁ a₂ a₃ v))
    (fun _ _ h ↦ neg_le_neg (cubicCurve₁_mono ha₂ ha₃ h))
    (fun w ↦ by simp only [oppCubicButterflyF₁_apply, cubicCurve₁_apply]; ring) uPlus hinit

theorem oppCubicButterfly_positive_invariance_down {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) (uMinus : ℝ → ℝ) {ζ₀ : ℝ}
    (hinit : (uMinus 0, ζ₀) ∈ superlevelSet₂ (fun v ↦ -cubicCurve₂ b₁ b₂ b₃ v)) :
    ∀ v : ℝ, v ≤ uMinus 0 →
      (v, downParam (oppCubicButterflyF₁ a₁ a₂ a₃) (oppCubicButterflyF₂ b₁ b₂ b₃) uMinus v ζ₀) ∈
        superlevelSet₂ (fun v ↦ -cubicCurve₂ b₁ b₂ b₃ v) := by
  obtain ⟨hf₁, hf₂, _, _⟩ := cubicButterfly_branch_data a₁ a₂ a₃ b₁ b₂ b₃
  exact sol_positive_invariance_down_opposite
    (oppCubicButterflyF₁_eq_negConj a₁ a₂ a₃ ▸ continuous_negConjField hf₁)
    (oppCubicButterflyF₂_eq_negConj b₁ b₂ b₃ ▸ continuous_negConjField hf₂)
    (oppCubicButterfly_isBabuskaMonotone ..)
    (by rw [cubicCurve₂_def]; fun_prop : Continuous (fun v ↦ -cubicCurve₂ b₁ b₂ b₃ v))
    (fun _ _ h ↦ neg_le_neg (cubicCurve₂_anti hb₂ hb₃ h))
    (fun w ↦ by simp only [oppCubicButterflyF₂_apply, cubicCurve₂_apply]; ring) uMinus hinit

theorem oppCubicButterfly_exists_orbit {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha₂ : 0 ≤ a₂) (ha₃ : 0 < a₃) (hb₂ : 0 ≤ b₂) (hb₃ : 0 < b₃)
    {v_f : ℝ} (hcross : cubicCurve₁ a₁ a₂ a₃ v_f = cubicCurve₂ b₁ b₂ b₃ v_f)
    {v_a_plus : ℝ} (ha_plus : v_a_plus < v_f) :
    ∃ v_a_minus v_min v_x v_max : ℝ,
      v_f < v_a_minus ∧
      v_min < v_a_plus ∧ v_a_plus < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max ∧
      let f₁ := oppCubicButterflyF₁ a₁ a₂ a₃
      let f₂ := oppCubicButterflyF₂ b₁ b₂ b₃
      let γ₁ := globalUpBranch f₁ f₂ v_a_plus (-cubicCurve₁ a₁ a₂ a₃ v_a_plus)
      let γ₂ := globalDownBranch f₁ f₂ v_a_minus (-cubicCurve₂ b₁ b₂ b₃ v_a_minus)
      γ₁ v_min = γ₂ v_min ∧ γ₁ v_x = γ₂ v_x ∧ γ₁ v_max = γ₂ v_max ∧
      γ₂ v_a_plus < γ₁ v_a_plus ∧ γ₁ v_a_minus < γ₂ v_a_minus ∧
      poincareMap f₁ f₂ v_min v_max (γ₁ v_min) = γ₁ v_min := by
  have hSys := cubicButterfly_isDuhemButterflySystem (a₁ := a₁) (b₁ := b₁) ha₂ ha₃.le hb₂ hb₃.le
  obtain ⟨v_a_minus, v_min, v_x, v_max, hfa, hmin_ap, hap_x, hx_am, ham_max,
    h_eq_min, h_eq_x, h_eq_max, hfix⟩ :=
    cubicButterfly_exists_orbit ha₂ ha₃ hb₂ hb₃ hcross ha_plus
  set γ₁p := globalUpBranch (cubicButterflyF₁ a₁ a₂ a₃) (cubicButterflyF₂ b₁ b₂ b₃) v_a_plus
    (cubicCurve₁ a₁ a₂ a₃ v_a_plus)
  set γ₂p := globalDownBranch (cubicButterflyF₁ a₁ a₂ a₃) (cubicButterflyF₂ b₁ b₂ b₃) v_a_minus
    (cubicCurve₂ b₁ b₂ b₃ v_a_minus)
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
  have hLip := hSys.isDuhemOneSidedLipschitz
  have hγ₁p_mono : StrictMonoOn γ₁p (Ici v_a_plus) := fun a ha b _ hab ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope γ₁p
      (fun w ↦ cubicButterflyF₁ a₁ a₂ a₃ w (γ₁p w)) hab
      (continuous_globalUpBranch hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
        hBack hν₁ hν₂ _ _).continuousOn fun w _ ↦ hasDerivAt_globalUpBranch hSys.hf₁ hSys.hf₂
          hLip continuous_const continuous_const hBack hν₁ hν₂ _ _ w
    have hf₁_pos := hSys.f₁_pos_of_lt (globalUpBranch_lt_levelCurve hSys (ha.trans_lt hξ.1)
      le_rfl (cubicCurve₁_strictMono ha₂ ha₃ (ha.trans_lt hξ.1)))
    rw [eq_div_iff (sub_pos.mpr hab).ne'] at hslope; linarith [mul_pos hf₁_pos (sub_pos.mpr hab)]
  have hγ₂p_anti : StrictAntiOn γ₂p (Iic v_a_minus) := fun a _ b hb hab ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope γ₂p
      (fun w ↦ cubicButterflyF₂ b₁ b₂ b₃ w (γ₂p w)) hab
      (continuous_globalDownBranch hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
        hBack hν₁ hν₂ _ _).continuousOn fun w _ ↦ hasDerivAt_globalDownBranch hSys.hf₁ hSys.hf₂
          hLip continuous_const continuous_const hBack hν₁ hν₂ _ _ w
    have hf₂_neg := hSys.f₂_neg_of_lt (globalDownBranch_lt_levelCurve hSys (hξ.2.trans_le hb)
      le_rfl (cubicCurve₂_strictAnti hb₂ hb₃ (hξ.2.trans_le hb)))
    rw [eq_div_iff (sub_pos.mpr hab).ne'] at hslope; nlinarith
  have hp_ap := (hγ₁p_mono le_rfl hap_x.le hap_x).trans
    (h_eq_x.trans_lt (hγ₂p_anti (hap_x.trans hx_am).le hx_am.le hap_x))
  have hp_am := (hγ₂p_anti hx_am.le le_rfl hx_am).trans
    (h_eq_x.symm.trans_lt (hγ₁p_mono hap_x.le (hap_x.trans hx_am).le hx_am))
  refine ⟨v_a_minus, v_min, v_x, v_max, hfa, hmin_ap, hap_x, hx_am, ham_max, ?_⟩
  simp only [oppCubicButterfly_upBranch_eq, oppCubicButterfly_downBranch_eq, neg_neg]
  refine ⟨congrArg Neg.neg h_eq_min, congrArg Neg.neg h_eq_x, congrArg Neg.neg h_eq_max,
    neg_lt_neg hp_ap, neg_lt_neg hp_am, ?_⟩
  rw [oppCubicButterfly_poincareMap_eq (hmin_ap.trans (hap_x.trans (hx_am.trans ham_max))).le,
    neg_neg, hfix]

theorem oppCubicButterfly_attracts_all {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha₂ : 0 ≤ a₂) (ha₃ : 0 < a₃) (hb₂ : 0 ≤ b₂) (hb₃ : 0 < b₃)
    {v_f : ℝ} (hcross : cubicCurve₁ a₁ a₂ a₃ v_f = cubicCurve₂ b₁ b₂ b₃ v_f)
    {v_a_plus : ℝ} (ha_plus : v_a_plus < v_f) :
    ∃ v_a_minus v_min v_x v_max : ℝ,
      v_f < v_a_minus ∧
      v_min < v_a_plus ∧ v_a_plus < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max ∧
      let f₁ := oppCubicButterflyF₁ a₁ a₂ a₃
      let f₂ := oppCubicButterflyF₂ b₁ b₂ b₃
      let γ₁ := globalUpBranch f₁ f₂ v_a_plus (-cubicCurve₁ a₁ a₂ a₃ v_a_plus)
      let γ₂ := globalDownBranch f₁ f₂ v_a_minus (-cubicCurve₂ b₁ b₂ b₃ v_a_minus)
      γ₁ v_min = γ₂ v_min ∧ γ₁ v_x = γ₂ v_x ∧ γ₁ v_max = γ₂ v_max ∧
      AttractsToButterflyOrbit f₁ f₂ v_min v_max γ₁ γ₂ := by
  obtain ⟨hf₁, hf₂, hLip, _⟩ := cubicButterfly_branch_data a₁ a₂ a₃ b₁ b₂ b₃
  obtain ⟨v_a_minus, v_min, v_x, v_max, hfa, hmin_ap, hap_x, hx_am, ham_max,
    h_eq_min, h_eq_x, h_eq_max, hattract⟩ :=
    cubicButterfly_attracts_all ha₂ ha₃ hb₂ hb₃ hcross ha_plus
  refine ⟨v_a_minus, v_min, v_x, v_max, hfa, hmin_ap, hap_x, hx_am, ham_max, ?_⟩
  simp only [attractsToButterflyOrbit_iff, oppCubicButterfly_upBranch_eq,
    oppCubicButterfly_downBranch_eq, neg_neg]
  refine ⟨congrArg Neg.neg h_eq_min, congrArg Neg.neg h_eq_x, congrArg Neg.neg h_eq_max,
    fun {u T t₁} hu hu0 hut1 γ₀ ↦ ?_⟩
  have hv_mm := (hmin_ap.trans (hap_x.trans (hx_am.trans ham_max))).le
  obtain ⟨htend_γ, htend_ζ, hper, hup, hdown, hunif⟩ := hattract hu hu0 hut1 (-γ₀)
  have hpg (n : ℕ) : poincareGamma (oppCubicButterflyF₁ a₁ a₂ a₃) (oppCubicButterflyF₂ b₁ b₂ b₃)
      v_min v_max γ₀ n = -poincareGamma (cubicButterflyF₁ a₁ a₂ a₃)
        (cubicButterflyF₂ b₁ b₂ b₃) v_min v_max (-γ₀) n := by
    simpa only [oppCubicButterflyF₁_eq_negConj, oppCubicButterflyF₂_eq_negConj, neg_neg] using
      poincareGamma_negConjField hf₁ hf₂ hLip continuous_const continuous_const hv_mm (-γ₀) n
  have hpz (n : ℕ) : poincareZeta (oppCubicButterflyF₁ a₁ a₂ a₃) (oppCubicButterflyF₂ b₁ b₂ b₃)
      v_min v_max γ₀ n = -poincareZeta (cubicButterflyF₁ a₁ a₂ a₃)
        (cubicButterflyF₂ b₁ b₂ b₃) v_min v_max (-γ₀) n := by
    simpa only [oppCubicButterflyF₁_eq_negConj, oppCubicButterflyF₂_eq_negConj, neg_neg] using
      poincareZeta_negConjField hf₁ hf₂ hLip continuous_const continuous_const hv_mm (-γ₀) n
  have hout (s y : ℝ) (hs : 0 ≤ s) :
      outputMap (oppCubicButterflyF₁ a₁ a₂ a₃) (oppCubicButterflyF₂ b₁ b₂ b₃) u s y =
      -outputMap (cubicButterflyF₁ a₁ a₂ a₃) (cubicButterflyF₂ b₁ b₂ b₃) u s (-y) := by
    simpa only [outputMap_apply, oppCubicButterflyF₁_eq_negConj, oppCubicButterflyF₂_eq_negConj,
      neg_neg] using duhemOp_negConjField hf₁ hf₂ hLip continuous_const continuous_const hu.1
      (-y) hs
  have hT_pos : 0 < T := hu.2.1.trans hu.2.2.1
  refine ⟨(funext hpg) ▸ htend_γ.neg, (funext hpz) ▸ htend_ζ.neg,
    fun t ht ↦ by rw [hout (t + T) _ (by linarith), hout t _ ht, neg_neg, hper t ht],
    fun t ht ↦ by rw [hout t _ ht.1, neg_neg, hup t ht],
    fun t ht ↦ by rw [hout t _ (hu.2.1.le.trans ht.1), neg_neg, hdown t ht],
    fun ε hε ↦ let ⟨N, hN⟩ := hunif ε hε; ⟨N, fun n hn t ht ↦ ?_⟩⟩
  rw [hout (t + (n : ℝ) * T) _ (add_nonneg ht.1 (mul_nonneg (Nat.cast_nonneg n) hT_pos.le)),
    hout t _ ht.1, neg_neg, neg_sub_neg, abs_sub_comm]
  exact hN n hn t ht

/-- Concrete unit opposite-orientation cubic butterfly instantiation (`a₁ = 0, a₂ = 1, a₃ = 1,
b₁ = 0, b₂ = 1, b₃ = 1, v_f = 0, v_{a+} = -1`). -/
theorem oppCubicButterfly_unit_example :
    ∃ v_a_minus v_min v_x v_max : ℝ,
      0 < v_a_minus ∧
      v_min < -1 ∧ -1 < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max ∧
      let f₁ := oppCubicButterflyF₁ 0 1 1
      let f₂ := oppCubicButterflyF₂ 0 1 1
      let γ₁ := globalUpBranch f₁ f₂ (-1) (-cubicCurve₁ 0 1 1 (-1))
      let γ₂ := globalDownBranch f₁ f₂ v_a_minus (-cubicCurve₂ 0 1 1 v_a_minus)
      γ₁ v_min = γ₂ v_min ∧ γ₁ v_x = γ₂ v_x ∧ γ₁ v_max = γ₂ v_max ∧
      γ₂ (-1) < γ₁ (-1) ∧ γ₁ v_a_minus < γ₂ v_a_minus ∧
      poincareMap f₁ f₂ v_min v_max (γ₁ v_min) = γ₁ v_min :=
  oppCubicButterfly_exists_orbit (a₁ := 0) (a₂ := 1) (a₃ := 1) (b₁ := 0) (b₂ := 1) (b₃ := 1)
    zero_le_one zero_lt_one zero_le_one zero_lt_one
    (by norm_num : cubicCurve₁ 0 1 1 0 = cubicCurve₂ 0 1 1 0) (by norm_num : (-1 : ℝ) < 0)

end OppositeCubicButterflyExample

section SinusoidalMultiLoopExample

/-- Sinusoidal multi-loop zero-level curve `c₁ v = 10 * sin(6πv + π/8)`
(``). -/
noncomputable def sinMultiCurve₁ (v : ℝ) : ℝ := 10 * Real.sin (6 * Real.pi * v + Real.pi / 8)

theorem sinMultiCurve₁_def :
    sinMultiCurve₁ = fun v ↦ 10 * Real.sin (6 * Real.pi * v + Real.pi / 8) := rfl

@[simp, grind =] theorem sinMultiCurve₁_apply (v : ℝ) :
    sinMultiCurve₁ v = 10 * Real.sin (6 * Real.pi * v + Real.pi / 8) := rfl

/-- Sinusoidal multi-loop zero-level curve `c₂ v = -8 * sin(6πv - π/8)`
(``). -/
noncomputable def sinMultiCurve₂ (v : ℝ) : ℝ := -8 * Real.sin (6 * Real.pi * v - Real.pi / 8)

theorem sinMultiCurve₂_def :
    sinMultiCurve₂ = fun v ↦ -8 * Real.sin (6 * Real.pi * v - Real.pi / 8) := rfl

@[simp, grind =] theorem sinMultiCurve₂_apply (v : ℝ) :
    sinMultiCurve₂ v = -8 * Real.sin (6 * Real.pi * v - Real.pi / 8) := rfl

/-- Sinusoidal multi-loop ascending vector field `f₁ v γ = 10 * sin(6πv + π/8) - γ`
(``). -/
noncomputable def sinMultiF₁ (v γ : ℝ) : ℝ := sinMultiCurve₁ v - γ

theorem sinMultiF₁_def : sinMultiF₁ = fun v γ ↦ sinMultiCurve₁ v - γ := rfl

@[simp, grind =] theorem sinMultiF₁_apply (v γ : ℝ) :
    sinMultiF₁ v γ = 10 * Real.sin (6 * Real.pi * v + Real.pi / 8) - γ := rfl

/-- Intended sinusoidal multi-loop descending field `f₂ v γ = 8 * sin(6πv - π/8) + γ`
(repairing the `-γ` sign misprint in ``). -/
noncomputable def sinMultiF₂ (v γ : ℝ) : ℝ := -(sinMultiCurve₂ v - γ)

theorem sinMultiF₂_def : sinMultiF₂ = fun v γ ↦ -(sinMultiCurve₂ v - γ) := rfl

@[simp, grind =] theorem sinMultiF₂_apply (v γ : ℝ) :
    sinMultiF₂ v γ = 8 * Real.sin (6 * Real.pi * v - Real.pi / 8) + γ := by
  simp only [sinMultiF₂, sinMultiCurve₂_apply]; ring

/-- Explicit continuous anhysteresis curve `α v = 5 * sin(6πv + π/8) - 4 * sin(6πv - π/8)`
for `(sinMultiF₁, sinMultiF₂)`. -/
noncomputable def sinMultiAnhysteresis (v : ℝ) : ℝ :=
  5 * Real.sin (6 * Real.pi * v + Real.pi / 8) - 4 * Real.sin (6 * Real.pi * v - Real.pi / 8)

theorem sinMultiAnhysteresis_def : sinMultiAnhysteresis = fun v ↦
    5 * Real.sin (6 * Real.pi * v + Real.pi / 8) - 4 * Real.sin (6 * Real.pi * v - Real.pi / 8) :=
  rfl

@[simp, grind =] theorem sinMultiAnhysteresis_apply (v : ℝ) : sinMultiAnhysteresis v =
    5 * Real.sin (6 * Real.pi * v + Real.pi / 8) - 4 * Real.sin (6 * Real.pi * v - Real.pi / 8) :=
  rfl

theorem sinMulti_isAnhysteresis :
    IsAnhysteresisFunction sinMultiF₁ sinMultiF₂ sinMultiAnhysteresis :=
  ⟨by rw [sinMultiAnhysteresis_def]; fun_prop, fun v ↦ by
    simp only [sinMultiF₁_apply, sinMultiF₂_apply, sinMultiAnhysteresis_apply]; ring⟩

theorem sinMulti_isBabuskaStrictMonotone :
    IsBabuskaStrictMonotone sinMultiF₁ sinMultiF₂ :=
  ⟨fun v _ _ h ↦ by simp only [sinMultiF₁_apply]; linarith,
   fun v _ _ h ↦ by simp only [sinMultiF₂_apply]; linarith⟩

theorem sinMulti_isDuhemBackwardLipschitz :
    IsDuhemBackwardLipschitz sinMultiF₁ sinMultiF₂ (fun _ ↦ 1) (fun _ ↦ 1) :=
  ⟨fun v γ₁ γ₂ ↦ by simp only [sinMultiF₁_apply]; nlinarith,
   fun v γ₁ γ₂ ↦ by simp only [sinMultiF₂_apply]; nlinarith⟩

/-- Global convergence of the sinusoidal multi-loop Duhem operator to a unique periodic orbit
under every simple periodic input (`main.tex` lines 1180–1181). -/
theorem sinMulti_unique_periodic_attractor {u : ℝ → ℝ} {T t₁ : ℝ}
    (hu : IsSimplePeriodicInput u T t₁) :
    ∃! γ_star : ℝ,
      poincareMap sinMultiF₁ sinMultiF₂ (u 0) (u t₁) γ_star = γ_star ∧
      ∀ γ₀ : ℝ,
        Tendsto (poincareGamma sinMultiF₁ sinMultiF₂ (u 0) (u t₁) γ₀) atTop (𝓝 γ_star) ∧
        Tendsto (poincareZeta sinMultiF₁ sinMultiF₂ (u 0) (u t₁) γ₀) atTop
          (𝓝 (duhemUpBranch sinMultiF₁ sinMultiF₂ (u 0) γ_star (u t₁))) ∧
        (∀ t : ℝ, 0 ≤ t →
          outputMap sinMultiF₁ sinMultiF₂ u (t + T) γ_star =
            outputMap sinMultiF₁ sinMultiF₂ u t γ_star) ∧
        ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
          |outputMap sinMultiF₁ sinMultiF₂ u (t + (n : ℝ) * T) γ₀ -
            outputMap sinMultiF₁ sinMultiF₂ u t γ_star| ≤ ε := by
  have hf₁ : Continuous (Function.uncurry sinMultiF₁) := (by fun_prop :
    Continuous fun p : ℝ × ℝ ↦ 10 * Real.sin (6 * Real.pi * p.1 + Real.pi / 8) - p.2)
  have hf₂ : Continuous (Function.uncurry sinMultiF₂) := (by fun_prop :
    Continuous fun p : ℝ × ℝ ↦ -(-8 * Real.sin (6 * Real.pi * p.1 - Real.pi / 8) - p.2))
  have hBab := sinMulti_isBabuskaStrictMonotone.isBabuskaMonotone
  obtain ⟨γ_star, _, _, hfix_star, _, _⟩ :=
    duhem_accommodation hf₁ hf₂ hBab sinMulti_isAnhysteresis hu 0
  have huniq {γ : ℝ} (hfix : poincareMap sinMultiF₁ sinMultiF₂ (u 0) (u t₁) γ = γ) :
      γ = γ_star := by
    refine returnMap_fixedPoint_unique_of_strictMono hf₁ hf₂ sinMulti_isBabuskaStrictMonotone
      hu.2.1.le hu.2.2.1.le hu.2.2.2.2.2.2.1 ?_ ?_
    · rwa [returnMap_eq_poincareMap sinMultiF₁ sinMultiF₂ hu.2.1.le hu.2.2.1.le]
    · rwa [returnMap_eq_poincareMap sinMultiF₁ sinMultiF₂ hu.2.1.le hu.2.2.1.le]
  refine ⟨γ_star, ⟨hfix_star, fun γ₀ ↦ ?_⟩, fun _ ⟨hfix', _⟩ ↦ huniq hfix'⟩
  obtain ⟨γ_lim, htend_γ, htend_ζ, hfix_lim, hper, hunif⟩ :=
    duhem_accommodation hf₁ hf₂ hBab sinMulti_isAnhysteresis hu γ₀
  rw [huniq hfix_lim] at htend_γ htend_ζ hper hunif
  exact ⟨htend_γ, htend_ζ, hper, hunif⟩

/-- Particular steady-state periodic solution `A₁` of `y'(v) + y(v) = 10 sin(6πv + π/8)`. -/
noncomputable def sinMultiA₁ (v : ℝ) : ℝ :=
  (10 / (1 + (6 * Real.pi) ^ 2)) *
    (Real.sin (6 * Real.pi * v + Real.pi / 8) - 6 * Real.pi * Real.cos (6 * Real.pi * v +
      Real.pi / 8))

theorem sinMultiA₁_def : sinMultiA₁ = fun v ↦
    (10 / (1 + (6 * Real.pi) ^ 2)) *
      (Real.sin (6 * Real.pi * v + Real.pi / 8) -
        6 * Real.pi * Real.cos (6 * Real.pi * v + Real.pi / 8)) := rfl

@[simp, grind =] theorem sinMultiA₁_apply (v : ℝ) : sinMultiA₁ v =
    (10 / (1 + (6 * Real.pi) ^ 2)) *
      (Real.sin (6 * Real.pi * v + Real.pi / 8) -
        6 * Real.pi * Real.cos (6 * Real.pi * v + Real.pi / 8)) := rfl

/-- Particular steady-state periodic solution `A₂` of `z'(v) - z(v) = 8 sin(6πv - π/8)`. -/
noncomputable def sinMultiA₂ (v : ℝ) : ℝ :=
  -(8 / (1 + (6 * Real.pi) ^ 2)) *
    (Real.sin (6 * Real.pi * v - Real.pi / 8) +
      6 * Real.pi * Real.cos (6 * Real.pi * v - Real.pi / 8))

theorem sinMultiA₂_def : sinMultiA₂ = fun v ↦
    -(8 / (1 + (6 * Real.pi) ^ 2)) *
      (Real.sin (6 * Real.pi * v - Real.pi / 8) +
        6 * Real.pi * Real.cos (6 * Real.pi * v - Real.pi / 8)) := rfl

@[simp, grind =] theorem sinMultiA₂_apply (v : ℝ) : sinMultiA₂ v =
    -(8 / (1 + (6 * Real.pi) ^ 2)) *
      (Real.sin (6 * Real.pi * v - Real.pi / 8) +
        6 * Real.pi * Real.cos (6 * Real.pi * v - Real.pi / 8)) := rfl

private lemma hasDerivAt_sinMultiA₁ (v : ℝ) :
    HasDerivAt sinMultiA₁ (10 * Real.sin (6 * Real.pi * v + Real.pi / 8) - sinMultiA₁ v) v := by
  have hθ : HasDerivAt (fun x : ℝ ↦ 6 * Real.pi * x + Real.pi / 8) (6 * Real.pi) v := by
    simpa only [mul_one, add_zero] using
      ((hasDerivAt_id' v).const_mul (6 * Real.pi)).add_const _
  have hsin := hθ.sin
  have hcos := hθ.cos
  have hcomb := (hsin.sub (hcos.const_mul (6 * Real.pi))).const_mul
    (10 / (1 + (6 * Real.pi) ^ 2))
  have hD : 1 + (6 * Real.pi) ^ 2 ≠ 0 := by positivity
  refine hcomb.congr_deriv ?_
  simp only [sinMultiA₁_apply]
  field_simp
  ring

private lemma hasDerivAt_sinMultiA₂ (v : ℝ) :
    HasDerivAt sinMultiA₂ (8 * Real.sin (6 * Real.pi * v - Real.pi / 8) + sinMultiA₂ v) v := by
  have hθ : HasDerivAt (fun x : ℝ ↦ 6 * Real.pi * x - Real.pi / 8) (6 * Real.pi) v := by
    simpa only [mul_one, sub_zero] using
      ((hasDerivAt_id' v).const_mul (6 * Real.pi)).sub_const _
  have hsin := hθ.sin
  have hcos := hθ.cos
  have hcomb := (hsin.add (hcos.const_mul (6 * Real.pi))).const_mul
    (-(8 / (1 + (6 * Real.pi) ^ 2)))
  have hD : 1 + (6 * Real.pi) ^ 2 ≠ 0 := by positivity
  refine hcomb.congr_deriv ?_
  simp only [sinMultiA₂_apply]
  field_simp
  ring

/-- Closed-form ascending branch on `[-12, ∞)` starting from `(-12, γ₀)`. -/
theorem sinMulti_upBranch_eq (γ₀ : ℝ) {v : ℝ} (hv : -12 ≤ v) :
    duhemUpBranch sinMultiF₁ sinMultiF₂ (-12) γ₀ v =
      sinMultiA₁ v + (γ₀ - sinMultiA₁ (-12)) * Real.exp (-(v + 12)) := by
  let y : ℝ → ℝ := fun x ↦ sinMultiA₁ x + (γ₀ - sinMultiA₁ (-12)) * Real.exp (-(x + 12))
  have hf₁ : Continuous (Function.uncurry sinMultiF₁) := (by fun_prop :
    Continuous fun p : ℝ × ℝ ↦ 10 * Real.sin (6 * Real.pi * p.1 + Real.pi / 8) - p.2)
  have hf₂ : Continuous (Function.uncurry sinMultiF₂) := (by fun_prop :
    Continuous fun p : ℝ × ℝ ↦ -(-8 * Real.sin (6 * Real.pi * p.1 - Real.pi / 8) - p.2))
  have hLip := sinMulti_isBabuskaStrictMonotone.isBabuskaMonotone.isDuhemOneSidedLipschitz
  have hy_cont : ContinuousOn y (Ici (-12)) := by
    have hc : Continuous y := by
      rw [show y = fun x ↦ sinMultiA₁ x + (γ₀ - sinMultiA₁ (-12)) * Real.exp (-(x + 12)) from rfl]
      rw [sinMultiA₁_def]; fun_prop
    exact hc.continuousOn
  have hy_init : y (-12) = γ₀ := by
    simp only [y, neg_add_cancel, neg_zero, Real.exp_zero, mul_one, add_sub_cancel]
  have hy_deriv : ∀ x ∈ Ioi (-12 : ℝ), HasDerivAt y (sinMultiF₁ x (y x)) x := fun x _ ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t + 12))) (-Real.exp (-(x + 12))) x := by
      have harg : HasDerivAt (fun t : ℝ ↦ -(t + 12)) (-1) x :=
        (((hasDerivAt_id' x).add_const (12 : ℝ)).neg.congr_of_eventuallyEq
          (f₁ := fun t : ℝ ↦ -(t + 12)) (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      simpa only [mul_neg, mul_one] using harg.exp
    have hsum := (hasDerivAt_sinMultiA₁ x).add (hexp.const_mul (γ₀ - sinMultiA₁ (-12)))
    refine hsum.congr_deriv ?_
    simp only [y, sinMultiF₁_apply]; ring
  exact (eqOn_Ici_duhemUpBranch_of_hasDerivAt hf₁ hf₂ hLip continuous_const continuous_const
    hy_cont hy_init hy_deriv hv).symm

/-- Closed-form descending branch on `(-∞, 12]` starting from `(12, ζ₀)`. -/
theorem sinMulti_downBranch_eq (ζ₀ : ℝ) {v : ℝ} (hv : v ≤ 12) :
    duhemDownBranch sinMultiF₁ sinMultiF₂ 12 ζ₀ v =
      sinMultiA₂ v + (ζ₀ - sinMultiA₂ 12) * Real.exp (v - 12) := by
  let z : ℝ → ℝ := fun x ↦ sinMultiA₂ x + (ζ₀ - sinMultiA₂ 12) * Real.exp (x - 12)
  set w : ℝ → ℝ := duhemDownBranch sinMultiF₁ sinMultiF₂ 12 ζ₀
  have hf₁ : Continuous (Function.uncurry sinMultiF₁) := (by fun_prop :
    Continuous fun p : ℝ × ℝ ↦ 10 * Real.sin (6 * Real.pi * p.1 + Real.pi / 8) - p.2)
  have hf₂ : Continuous (Function.uncurry sinMultiF₂) := (by fun_prop :
    Continuous fun p : ℝ × ℝ ↦ -(-8 * Real.sin (6 * Real.pi * p.1 - Real.pi / 8) - p.2))
  have hLip := sinMulti_isBabuskaStrictMonotone.isBabuskaMonotone.isDuhemOneSidedLipschitz
  have hz_cont : Continuous z := by
    rw [show z = fun x ↦ sinMultiA₂ x + (ζ₀ - sinMultiA₂ 12) * Real.exp (x - 12) from rfl]
    rw [sinMultiA₂_def]; fun_prop
  have hw_cont : ContinuousOn w (Iic 12) :=
    continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const 12 ζ₀
  have hz_deriv : ∀ x : ℝ, HasDerivAt z (sinMultiF₂ x (z x)) x := fun x ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t - 12)) (Real.exp (x - 12)) x := by
      have harg : HasDerivAt (fun t : ℝ ↦ t - 12) 1 x := (hasDerivAt_id' x).sub_const 12
      simpa only [mul_one] using harg.exp
    have hsum := (hasDerivAt_sinMultiA₂ x).add (hexp.const_mul (ζ₀ - sinMultiA₂ 12))
    refine hsum.congr_deriv ?_
    simp only [z, sinMultiF₂_apply]; ring
  rcases hv.eq_or_lt with rfl | hlt
  · simp only [w, duhemDownBranch_self, sub_self, Real.exp_zero, mul_one, add_sub_cancel]
  · let φ : ℝ → ℝ := fun x ↦ (z x - w x) ^ 2
    have hφ_cont : ContinuousOn φ (Icc v 12) :=
      ((hz_cont.continuousOn.sub (hw_cont.mono Icc_subset_Iic_self)).pow 2)
    have hφ_deriv : ∀ x ∈ Ioo v (12 : ℝ), HasDerivAt φ (2 * (z x - w x) ^ 2) x := fun x hx ↦ by
      have hw_x := hasDerivAt_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const 12 ζ₀
        hx.2
      have hdiff := (hz_deriv x).sub hw_x
      have hpow : HasDerivAt (fun t ↦ (z t - w t) ^ 2)
          (2 * (z x - w x) ^ (2 - 1) * (sinMultiF₂ x (z x) - sinMultiF₂ x (w x))) x :=
        hdiff.pow 2
      refine hpow.congr_deriv ?_
      simp only [sinMultiF₂_apply]; ring
    obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun x ↦ 2 * (z x - w x) ^ 2) hlt
      hφ_cont hφ_deriv
    have hpos : 0 < 12 - v := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hslope
    have hφ12 : φ 12 = 0 := by
      simp only [φ, w, duhemDownBranch_self, z, sub_self, Real.exp_zero, mul_one, add_sub_cancel,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hnonneg : 0 ≤ 2 * (z ξ - w ξ) ^ 2 * (12 - v) := mul_nonneg (by positivity) hpos.le
    have hφv_le : φ v ≤ 0 := by linarith [hslope, hφ12, hnonneg]
    have hsq_nonneg : 0 ≤ (z v - w v) ^ 2 := sq_nonneg _
    have hzero : z v - w v = 0 := sq_eq_zero_iff.mp (le_antisymm hφv_le hsq_nonneg)
    exact (sub_eq_zero.mp hzero).symm

private noncomputable def sinMultiCosInput (t : ℝ) : ℝ := -12 * Real.cos (Real.pi * t)

private lemma abs_cos_sub_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  wlog hxy : x ≤ y with hsym
  · rw [abs_sub_comm (Real.cos x), abs_sub_comm x y]; exact hsym y x (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hlt
  · simp only [sub_self, abs_zero, le_rfl]
  · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t ↦ -Real.sin t) hlt
      Real.continuous_cos.continuousOn fun t _ ↦ Real.hasDerivAt_cos t
    have hpos : 0 < y - x := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hslope
    have hdiff : Real.cos y - Real.cos x = -Real.sin ξ * (y - x) := hslope.symm
    rw [abs_sub_comm (Real.cos x), abs_sub_comm x y, hdiff, abs_mul, abs_neg, abs_of_pos hpos]
    nlinarith [Real.abs_sin_le_one ξ]

private lemma sinMultiCosInput_isSimplePeriodic :
    IsSimplePeriodicInput sinMultiCosInput 2 1 ∧
      sinMultiCosInput 0 = -12 ∧ sinMultiCosInput 1 = 12 := by
  have hLip : LipschitzWith ⟨12 * Real.pi, by positivity⟩ sinMultiCosInput := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    simp only [Real.dist_eq, sinMultiCosInput]
    have heq : -12 * Real.cos (Real.pi * s) - -12 * Real.cos (Real.pi * t) =
        12 * (Real.cos (Real.pi * t) - Real.cos (Real.pi * s)) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    have hc := abs_cos_sub_le (Real.pi * t) (Real.pi * s)
    rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos, abs_sub_comm t s] at hc
    change 12 * |Real.cos (Real.pi * t) - Real.cos (Real.pi * s)| ≤ (12 * Real.pi) * |s - t|
    nlinarith [Real.pi_pos]
  have hac : LocallyACOnNonneg sinMultiCosInput :=
    fun _ _ _ _ ↦ hLip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hper : ∀ t : ℝ, 0 ≤ t → sinMultiCosInput (t + 2) = sinMultiCosInput t := fun t _ ↦ by
    simp only [sinMultiCosInput, show Real.pi * (t + 2) = Real.pi * t + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hmono : MonotoneOn sinMultiCosInput (Icc 0 1) := fun s hs t ht hst ↦ by
    have hcos := Real.antitoneOn_cos ⟨mul_nonneg Real.pi_pos.le hs.1,
      by nlinarith [Real.pi_pos, hs.2]⟩ ⟨mul_nonneg Real.pi_pos.le ht.1,
      by nlinarith [Real.pi_pos, ht.2]⟩ (mul_le_mul_of_nonneg_left hst Real.pi_pos.le)
    simp only [sinMultiCosInput]; linarith
  have hanti : AntitoneOn sinMultiCosInput (Icc 1 2) := fun s hs t ht hst ↦ by
    have hs' : Real.cos (Real.pi * s) = Real.cos (Real.pi * (2 - s)) := by
      rw [show Real.pi * (2 - s) = 2 * Real.pi - Real.pi * s by ring, Real.cos_two_pi_sub]
    have ht' : Real.cos (Real.pi * t) = Real.cos (Real.pi * (2 - t)) := by
      rw [show Real.pi * (2 - t) = 2 * Real.pi - Real.pi * t by ring, Real.cos_two_pi_sub]
    have hpi_t : Real.pi * (2 - t) ≤ Real.pi := by
      have := mul_le_mul_of_nonneg_left (by linarith [ht.1] : 2 - t ≤ 1) Real.pi_pos.le
      linarith
    have hpi_s : Real.pi * (2 - s) ≤ Real.pi := by
      have := mul_le_mul_of_nonneg_left (by linarith [hs.1] : 2 - s ≤ 1) Real.pi_pos.le
      linarith
    have hcos := Real.antitoneOn_cos
      ⟨mul_nonneg Real.pi_pos.le (by linarith [ht.2]), hpi_t⟩
      ⟨mul_nonneg Real.pi_pos.le (by linarith [hs.2]), hpi_s⟩
      (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
    simp only [sinMultiCosInput, hs', ht']; linarith
  have h0 : sinMultiCosInput 0 = -12 := by
    simp only [sinMultiCosInput, mul_zero, Real.cos_zero, mul_one]
  have h1 : sinMultiCosInput 1 = 12 := by
    simp only [sinMultiCosInput, mul_one, Real.cos_pi]; ring
  have h2 : sinMultiCosInput 2 = sinMultiCosInput 0 := by
    simpa only [zero_add] using hper 0 le_rfl
  exact ⟨⟨hac, zero_lt_one, one_lt_two, hper, hmono, hanti, by linarith, h2⟩, h0, h1⟩

private lemma abs_sinMultiA₁_le_one (v : ℝ) : |sinMultiA₁ v| ≤ 1 := by
  have hD : 0 < 1 + (6 * Real.pi) ^ 2 := by positivity
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsin := Real.abs_sin_le_one (6 * Real.pi * v + Real.pi / 8)
  have hcos := Real.abs_cos_le_one (6 * Real.pi * v + Real.pi / 8)
  have habs_diff : |Real.sin (6 * Real.pi * v + Real.pi / 8) -
      6 * Real.pi * Real.cos (6 * Real.pi * v + Real.pi / 8)| ≤ 1 + 6 * Real.pi := by
    calc
      |Real.sin (6 * Real.pi * v + Real.pi / 8) -
          6 * Real.pi * Real.cos (6 * Real.pi * v + Real.pi / 8)|
        ≤ |Real.sin (6 * Real.pi * v + Real.pi / 8)| +
            |6 * Real.pi * Real.cos (6 * Real.pi * v + Real.pi / 8)| := abs_sub _ _
      _ = |Real.sin (6 * Real.pi * v + Real.pi / 8)| +
            6 * Real.pi * |Real.cos (6 * Real.pi * v + Real.pi / 8)| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 6 * Real.pi)]
      _ ≤ 1 + 6 * Real.pi * 1 := by nlinarith [Real.pi_pos]
      _ = 1 + 6 * Real.pi := by ring
  simp only [sinMultiA₁_apply, abs_mul, abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 10) hD)]
  rw [div_mul_eq_mul_div, div_le_one hD]
  nlinarith

private lemma abs_sinMultiA₂_le_one (v : ℝ) : |sinMultiA₂ v| ≤ 1 := by
  have hD : 0 < 1 + (6 * Real.pi) ^ 2 := by positivity
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsin := Real.abs_sin_le_one (6 * Real.pi * v - Real.pi / 8)
  have hcos := Real.abs_cos_le_one (6 * Real.pi * v - Real.pi / 8)
  have habs_sum : |Real.sin (6 * Real.pi * v - Real.pi / 8) +
      6 * Real.pi * Real.cos (6 * Real.pi * v - Real.pi / 8)| ≤ 1 + 6 * Real.pi := by
    calc
      |Real.sin (6 * Real.pi * v - Real.pi / 8) +
          6 * Real.pi * Real.cos (6 * Real.pi * v - Real.pi / 8)|
        ≤ |Real.sin (6 * Real.pi * v - Real.pi / 8)| +
            |6 * Real.pi * Real.cos (6 * Real.pi * v - Real.pi / 8)| := abs_add_le _ _
      _ = |Real.sin (6 * Real.pi * v - Real.pi / 8)| +
            6 * Real.pi * |Real.cos (6 * Real.pi * v - Real.pi / 8)| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 6 * Real.pi)]
      _ ≤ 1 + 6 * Real.pi * 1 := by nlinarith [Real.pi_pos]
      _ = 1 + 6 * Real.pi := by ring
  simp only [sinMultiA₂_apply, abs_mul, abs_neg,
    abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 8) hD)]
  rw [div_mul_eq_mul_div, div_le_one hD]
  nlinarith

private lemma exp_neg_le_inv_656 {x : ℝ} (hx : 8 ≤ x) : Real.exp (-x) ≤ 1 / 656 := by
  have hhalf : (3 : ℝ) / 2 ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hpow : ((3 : ℝ) / 2) ^ 16 ≤ Real.exp 8 := by
    calc
      ((3 : ℝ) / 2) ^ 16 ≤ (Real.exp (1 / 2)) ^ 16 := pow_le_pow_left₀ (by norm_num) hhalf 16
      _ = Real.exp ((16 : ℕ) * (1 / 2 : ℝ)) := (Real.exp_nat_mul (1 / 2) 16).symm
      _ = Real.exp 8 := by norm_num
  have hexp8 : (656 : ℝ) ≤ Real.exp 8 := by
    linarith [show (656 : ℝ) ≤ ((3 : ℝ) / 2) ^ 16 by norm_num]
  have hexpx : (656 : ℝ) ≤ Real.exp x := hexp8.trans (Real.exp_le_exp.mpr hx)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) hexpx

private lemma sinMultiA_diff_neg_at_third (k : ℕ) :
    sinMultiA₁ ((k : ℝ) / 3) - sinMultiA₂ ((k : ℝ) / 3) < -(23 / 577) := by
  have hsin_eq1 : Real.sin (6 * Real.pi * ((k : ℝ) / 3) + Real.pi / 8) =
    Real.sin (Real.pi / 8) := by
    rw [show 6 * Real.pi * ((k : ℝ) / 3) + Real.pi / 8 =
      Real.pi / 8 + (k : ℤ) * (2 * Real.pi) by push_cast; ring, Real.sin_add_int_mul_two_pi]
  have hcos_eq1 : Real.cos (6 * Real.pi * ((k : ℝ) / 3) + Real.pi / 8) =
    Real.cos (Real.pi / 8) := by
    rw [show 6 * Real.pi * ((k : ℝ) / 3) + Real.pi / 8 =
      Real.pi / 8 + (k : ℤ) * (2 * Real.pi) by push_cast; ring, Real.cos_add_int_mul_two_pi]
  have hsin_eq2 : Real.sin (6 * Real.pi * ((k : ℝ) / 3) - Real.pi / 8) =
    -Real.sin (Real.pi / 8) := by
    rw [show 6 * Real.pi * ((k : ℝ) / 3) - Real.pi / 8 =
      -(Real.pi / 8) + (k : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg]
  have hcos_eq2 : Real.cos (6 * Real.pi * ((k : ℝ) / 3) - Real.pi / 8) =
    Real.cos (Real.pi / 8) := by
    rw [show 6 * Real.pi * ((k : ℝ) / 3) - Real.pi / 8 =
      -(Real.pi / 8) + (k : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hsin_lt : Real.sin (Real.pi / 8) ≤ 1 := Real.sin_le_one _
  have hcos_pi4 : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_pi8_pos : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_sq : 1 / 2 < Real.cos (Real.pi / 8) ^ 2 := by
    have h2 := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at h2
    linarith
  have hcos_gt : 7 / 10 < Real.cos (Real.pi / 8) := by
    nlinarith
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hD_pos : 0 < 1 + (6 * Real.pi) ^ 2 := by positivity
  have hD_lt : 1 + (6 * Real.pi) ^ 2 < 577 := by nlinarith
  have hnum : 2 * Real.sin (Real.pi / 8) - 12 * Real.pi * Real.cos (Real.pi / 8) < -23 := by
    nlinarith
  have hdiff_eq : sinMultiA₁ ((k : ℝ) / 3) - sinMultiA₂ ((k : ℝ) / 3) =
      (2 * Real.sin (Real.pi / 8) - 12 * Real.pi * Real.cos (Real.pi / 8)) /
        (1 + (6 * Real.pi) ^ 2) := by
    simp only [sinMultiA₁_apply, sinMultiA₂_apply, hsin_eq1, hcos_eq1, hsin_eq2, hcos_eq2]
    ring
  rw [hdiff_eq, show -(23 / 577 : ℝ) = (-23) / 577 by ring,
    div_lt_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 577)]
  nlinarith

private lemma sinMultiA_diff_pos_at_half_period (k : ℕ) :
    23 / 577 < sinMultiA₁ ((k : ℝ) / 3 + 1 / 6) - sinMultiA₂ ((k : ℝ) / 3 + 1 / 6) := by
  have hhalf_eq : sinMultiA₁ ((k : ℝ) / 3 + 1 / 6) - sinMultiA₂ ((k : ℝ) / 3 + 1 / 6) =
      -(sinMultiA₁ ((k : ℝ) / 3) - sinMultiA₂ ((k : ℝ) / 3)) := by
    simp only [sinMultiA₁_apply, sinMultiA₂_apply,
      show 6 * Real.pi * ((k : ℝ) / 3 + 1 / 6) + Real.pi / 8 =
        (6 * Real.pi * ((k : ℝ) / 3) + Real.pi / 8) + Real.pi by ring,
      show 6 * Real.pi * ((k : ℝ) / 3 + 1 / 6) - Real.pi / 8 =
        (6 * Real.pi * ((k : ℝ) / 3) - Real.pi / 8) + Real.pi by ring,
      Real.sin_add_pi, Real.cos_add_pi]
    ring
  linarith [sinMultiA_diff_neg_at_third k]

/-- Existence of a unique periodic orbit `(γ_star, ζ_star)` on `[-12, 12]` for
`(sinMultiF₁, sinMultiF₂)` whose ascending and descending branches intersect at least 12 times
inside `(-12, 12)`, exhibiting genuine multi-loop hysteresis (`main.tex` lines 1180–1205,
Fig. 10). -/
theorem sinMulti_periodicOrbit_multiloop :
    ∃! γ_star : ℝ,
      poincareMap sinMultiF₁ sinMultiF₂ (-12) 12 γ_star = γ_star ∧
      let ζ_star := duhemUpBranch sinMultiF₁ sinMultiF₂ (-12) γ_star 12
      ∃ s : Fin 12 → ℝ, StrictMono s ∧ ∀ i : Fin 12,
        s i ∈ Ioo (-12) 12 ∧
        duhemUpBranch sinMultiF₁ sinMultiF₂ (-12) γ_star (s i) =
          duhemDownBranch sinMultiF₁ sinMultiF₂ 12 ζ_star (s i) := by
  obtain ⟨hu_per, hu0, hu1⟩ := sinMultiCosInput_isSimplePeriodic
  obtain ⟨γ_star, ⟨hfix_star, _⟩, _⟩ := sinMulti_unique_periodic_attractor hu_per
  rw [hu0, hu1] at hfix_star
  have hf₁ : Continuous (Function.uncurry sinMultiF₁) := (by fun_prop :
    Continuous fun p : ℝ × ℝ ↦ 10 * Real.sin (6 * Real.pi * p.1 + Real.pi / 8) - p.2)
  have hf₂ : Continuous (Function.uncurry sinMultiF₂) := (by fun_prop :
    Continuous fun p : ℝ × ℝ ↦ -(-8 * Real.sin (6 * Real.pi * p.1 - Real.pi / 8) - p.2))
  refine ⟨γ_star, ⟨hfix_star, ?_⟩, fun γ' ⟨hfix', _⟩ ↦ ?_⟩
  · dsimp only
    set ζ_star := duhemUpBranch sinMultiF₁ sinMultiF₂ (-12) γ_star 12
    have hζ_eq : ζ_star = sinMultiA₁ 12 + (γ_star - sinMultiA₁ (-12)) * Real.exp (-24) := by
      simpa only [ζ_star, show -((12 : ℝ) + 12) = -24 by norm_num] using
        sinMulti_upBranch_eq γ_star (by norm_num : (-12 : ℝ) ≤ 12)
    have hγ_eq : γ_star = sinMultiA₂ (-12) + (ζ_star - sinMultiA₂ 12) * Real.exp (-24) := by
      have hdown := sinMulti_downBranch_eq ζ_star (by norm_num : (-12 : ℝ) ≤ 12)
      have hpm : poincareMap sinMultiF₁ sinMultiF₂ (-12) 12 γ_star =
          duhemDownBranch sinMultiF₁ sinMultiF₂ 12 ζ_star (-12) := rfl
      rw [← hpm, hfix_star, show (-12 : ℝ) - 12 = -24 by norm_num] at hdown
      exact hdown
    have he24_le : Real.exp (-24) ≤ 1 / 2 :=
      (exp_neg_le_inv_656 (by norm_num : (8 : ℝ) ≤ 24)).trans (by norm_num)
    have he24_pos : 0 < Real.exp (-24) := Real.exp_pos _
    have hA_diff1 : |sinMultiA₁ 12 - sinMultiA₂ 12| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [abs_sinMultiA₁_le_one 12, abs_sinMultiA₂_le_one 12])
    have hA_diff2 : |sinMultiA₂ (-12) - sinMultiA₁ (-12)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [abs_sinMultiA₂_le_one (-12), abs_sinMultiA₁_le_one (-12)])
    have hγ_bd : |γ_star - sinMultiA₁ (-12)| ≤ 5 := by
      have h1 : |γ_star - sinMultiA₂ (-12)| ≤ |ζ_star - sinMultiA₂ 12| * (1 / 2) := by
        rw [hγ_eq, add_sub_cancel_left, abs_mul, abs_of_pos he24_pos]
        exact mul_le_mul_of_nonneg_left he24_le (abs_nonneg _)
      have h2 : |ζ_star - sinMultiA₁ 12| ≤ |γ_star - sinMultiA₁ (-12)| * (1 / 2) := by
        rw [hζ_eq, add_sub_cancel_left, abs_mul, abs_of_pos he24_pos]
        exact mul_le_mul_of_nonneg_left he24_le (abs_nonneg _)
      have h3 : |γ_star - sinMultiA₁ (-12)| ≤ |γ_star - sinMultiA₂ (-12)| + 2 := by
        linarith [abs_sub_le γ_star (sinMultiA₂ (-12)) (sinMultiA₁ (-12)), hA_diff2]
      have h4 : |ζ_star - sinMultiA₂ 12| ≤ |ζ_star - sinMultiA₁ 12| + 2 := by
        linarith [abs_sub_le ζ_star (sinMultiA₁ 12) (sinMultiA₂ 12), hA_diff1]
      linarith
    have hζ_bd : |ζ_star - sinMultiA₂ 12| ≤ 5 := by
      have h2 : |ζ_star - sinMultiA₁ 12| ≤ |γ_star - sinMultiA₁ (-12)| * (1 / 2) := by
        rw [hζ_eq, add_sub_cancel_left, abs_mul, abs_of_pos he24_pos]
        exact mul_le_mul_of_nonneg_left he24_le (abs_nonneg _)
      linarith [abs_sub_le ζ_star (sinMultiA₁ 12) (sinMultiA₂ 12), hA_diff1, hγ_bd]
    let g : ℝ → ℝ := fun v ↦
      duhemUpBranch sinMultiF₁ sinMultiF₂ (-12) γ_star v -
        duhemDownBranch sinMultiF₁ sinMultiF₂ 12 ζ_star v
    have hg_cont : ContinuousOn g (Icc (-12) 12) := by
      have hLip := sinMulti_isBabuskaStrictMonotone.isBabuskaMonotone.isDuhemOneSidedLipschitz
      exact ((continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip continuous_const continuous_const (-12)
          γ_star).mono Icc_subset_Ici_self).sub
        ((continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const 12
          ζ_star).mono Icc_subset_Iic_self)
    have hg_err : ∀ v ∈ Icc (0 : ℝ) 4, |g v - (sinMultiA₁ v - sinMultiA₂ v)| ≤ 10 / 656 := by
      intro v hv
      have hv12 : -12 ≤ v ∧ v ≤ 12 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hup := sinMulti_upBranch_eq γ_star hv12.1
      have hdown := sinMulti_downBranch_eq ζ_star hv12.2
      have he1 : Real.exp (-(v + 12)) ≤ 1 / 656 := exp_neg_le_inv_656 (by linarith [hv.1])
      have he2 : Real.exp (v - 12) ≤ 1 / 656 := by
        rw [show v - 12 = -(12 - v) by ring]
        exact exp_neg_le_inv_656 (by linarith [hv.2])
      have heq : g v - (sinMultiA₁ v - sinMultiA₂ v) =
          (γ_star - sinMultiA₁ (-12)) * Real.exp (-(v + 12)) -
            (ζ_star - sinMultiA₂ 12) * Real.exp (v - 12) := by
        simp only [g, hup, hdown]; ring
      rw [heq]
      calc
        |(γ_star - sinMultiA₁ (-12)) * Real.exp (-(v + 12)) -
            (ζ_star - sinMultiA₂ 12) * Real.exp (v - 12)|
          ≤ |(γ_star - sinMultiA₁ (-12)) * Real.exp (-(v + 12))| +
              |(ζ_star - sinMultiA₂ 12) * Real.exp (v - 12)| := abs_sub _ _
        _ = |γ_star - sinMultiA₁ (-12)| * Real.exp (-(v + 12)) +
              |ζ_star - sinMultiA₂ 12| * Real.exp (v - 12) := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        _ ≤ 5 * (1 / 656) + 5 * (1 / 656) := by
          nlinarith [Real.exp_pos (-(v + 12)), Real.exp_pos (v - 12)]
        _ = 10 / 656 := by norm_num
    have hex_root (i : Fin 12) :
        ∃ x ∈ Icc ((i.1 : ℝ) / 3) ((i.1 : ℝ) / 3 + 1 / 6), g x = 0 := by
      let a : ℝ := (i.1 : ℝ) / 3
      let b : ℝ := (i.1 : ℝ) / 3 + 1 / 6
      have hi_le : (i.1 : ℝ) ≤ 11 := by exact_mod_cast Nat.le_pred_of_lt i.2
      have ha_mem : a ∈ Icc (0 : ℝ) 4 :=
        ⟨by dsimp only [a]; positivity, by dsimp only [a]; linarith⟩
      have hb_mem : b ∈ Icc (0 : ℝ) 4 :=
        ⟨by dsimp only [b]; positivity, by dsimp only [b]; linarith⟩
      have hab : a ≤ b := by dsimp only [a, b]; linarith
      have hsub : Icc a b ⊆ Icc (-12) 12 :=
        Icc_subset_Icc (by linarith [ha_mem.1]) (by linarith [hb_mem.2])
      have hga : g a ≤ 0 := by
        have h1 := (le_abs_self (g a - (sinMultiA₁ a - sinMultiA₂ a))).trans (hg_err a ha_mem)
        linarith [sinMultiA_diff_neg_at_third i.1]
      have hgb : 0 ≤ g b := by
        have h1 := neg_abs_le (g b - (sinMultiA₁ b - sinMultiA₂ b))
        have h2 := hg_err b hb_mem
        linarith [sinMultiA_diff_pos_at_half_period i.1]
      exact intermediate_value_Icc hab (hg_cont.mono hsub) ⟨hga, hgb⟩
    let s : Fin 12 → ℝ := fun i ↦ Classical.choose (hex_root i)
    have hs_spec (i : Fin 12) := Classical.choose_spec (hex_root i)
    refine ⟨s, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hij' : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
      linarith [(hs_spec i).1.2, (hs_spec j).1.1]
    · have hi_lt : (i.1 : ℝ) < 12 := by exact_mod_cast i.2
      refine ⟨⟨by linarith [(hs_spec i).1.1, (show (0 : ℝ) ≤ (i.1 : ℝ) / 3 by positivity)],
        by linarith [(hs_spec i).1.2]⟩, sub_eq_zero.mp (hs_spec i).2⟩
  · refine returnMap_fixedPoint_unique_of_strictMono hf₁ hf₂ sinMulti_isBabuskaStrictMonotone
      (u_p := sinMultiCosInput) (T := 2) (t₁ := 1) zero_le_one one_le_two
      (by rw [hu0, hu1]; norm_num) ?_ ?_
    · rw [returnMap_eq_poincareMap sinMultiF₁ sinMultiF₂ zero_le_one one_le_two, hu0, hu1]
      exact hfix'
    · rw [returnMap_eq_poincareMap sinMultiF₁ sinMultiF₂ zero_le_one one_le_two, hu0, hu1]
      exact hfix_star

theorem sinMultiCurve₁_not_monotone : ¬ Monotone sinMultiCurve₁ := fun hmono ↦ by
  have hm := hmono (by norm_num : (1 : ℝ) / 16 ≤ 11 / 48)
  simp only [sinMultiCurve₁_apply] at hm
  rw [show 6 * Real.pi * ((1 : ℝ) / 16) + Real.pi / 8 = Real.pi / 2 by ring,
    show 6 * Real.pi * ((11 : ℝ) / 48) + Real.pi / 8 = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two] at hm; linarith

theorem sinMultiCurve₂_not_antitone : ¬ Antitone sinMultiCurve₂ := fun hanti ↦ by
  have ha := hanti (by norm_num : (5 : ℝ) / 48 ≤ 13 / 48)
  simp only [sinMultiCurve₂_apply] at ha
  rw [show 6 * Real.pi * ((5 : ℝ) / 48) - Real.pi / 8 = Real.pi / 2 by ring,
    show 6 * Real.pi * ((13 : ℝ) / 48) - Real.pi / 8 = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two] at ha; linarith

private lemma exists_sinMulti_crossing_in_period (k : ℤ) :
    ∃ v ∈ Icc ((k : ℝ) / 3 + 1 / 16) ((k : ℝ) / 3 + 11 / 48),
      sinMultiCurve₁ v = sinMultiCurve₂ v := by
  let a : ℝ := (k : ℝ) / 3 + 1 / 16
  let b : ℝ := (k : ℝ) / 3 + 11 / 48
  let g : ℝ → ℝ := fun v ↦ sinMultiCurve₁ v - sinMultiCurve₂ v
  have hsin4 : 0 ≤ Real.sin (Real.pi / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have ha_pos : 0 ≤ g a := by
    simp only [g, sinMultiCurve₁_apply, sinMultiCurve₂_apply, a]
    rw [show 6 * Real.pi * ((k : ℝ) / 3 + 1 / 16) + Real.pi / 8 =
        Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by ring,
      show 6 * Real.pi * ((k : ℝ) / 3 + 1 / 16) - Real.pi / 8 =
        Real.pi / 4 + (k : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]; linarith
  have hb_neg : g b ≤ 0 := by
    simp only [g, sinMultiCurve₁_apply, sinMultiCurve₂_apply, b]
    rw [show 6 * Real.pi * ((k : ℝ) / 3 + 11 / 48) + Real.pi / 8 =
        (Real.pi / 2 + Real.pi) + (k : ℝ) * (2 * Real.pi) by ring,
      show 6 * Real.pi * ((k : ℝ) / 3 + 11 / 48) - Real.pi / 8 =
        (Real.pi / 4 + Real.pi) + (k : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.sin_add_pi, Real.sin_add_pi,
      Real.sin_pi_div_two]; linarith
  have hg_cont : Continuous g := (by fun_prop : Continuous fun v : ℝ ↦
    10 * Real.sin (6 * Real.pi * v + Real.pi / 8) -
      (-8 * Real.sin (6 * Real.pi * v - Real.pi / 8)))
  obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc' (by dsimp only [a, b]; norm_num : a ≤ b)
    hg_cont.continuousOn ⟨hb_neg, ha_pos⟩
  exact ⟨v, hv_mem, sub_eq_zero.mp hv_eq⟩

/-- Infinitely many crossings of `sinMultiCurve₁` and `sinMultiCurve₂`. -/
theorem sinMulti_crossings_infinite :
    {v : ℝ | sinMultiCurve₁ v = sinMultiCurve₂ v}.Infinite := by
  let vseq : ℤ → ℝ := fun k ↦ Classical.choose (exists_sinMulti_crossing_in_period k)
  have hv_spec (k : ℤ) := Classical.choose_spec (exists_sinMulti_crossing_in_period k)
  have hv_strict : StrictMono vseq := fun k₁ k₂ hk ↦ by
    have : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast Int.add_one_le_of_lt hk
    linarith [(hv_spec k₁).1.2, (hv_spec k₂).1.1]
  exact Set.infinite_of_injective_forall_mem hv_strict.injective fun k ↦ (hv_spec k).2

theorem sinMulti_exists_gt_crossing (M : ℝ) :
    ∃ v : ℝ, M < v ∧ sinMultiCurve₁ v = sinMultiCurve₂ v := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * M)
  obtain ⟨v, hv_mem, hv_eq⟩ := exists_sinMulti_crossing_in_period (k : ℤ)
  exact ⟨v, by linarith [hv_mem.1, (by exact_mod_cast hk : 3 * M < ((k : ℤ) : ℝ))], hv_eq⟩

end SinusoidalMultiLoopExample

end Papers.arxiv_2107_10101

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Balisacan, Monique Chyba, Corey
   Shanbrom, George Wilkens, "Geometric methods for efficient planar swimming of copepod
   nauplii", arXiv:2104.09610 (v1), https://arxiv.org/abs/2104.09610, DOI:
   https://doi.org/10.3390/mi12060706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09610.Model
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Leg No-Go Theorem and Two-Leg Triangular Rotation Stroke

This module formalizes Theorem 3.1 (the one-legged no-net-rotation / no-net-displacement theorem
and two-legged net-rotation existence) and Example 3.2 (`\label{ex: triangle}`, the explicit
piecewise-linear triangular stroke with net rotation `-π / 6` and mechanical energy `6π`) from
Section 3 of `arXiv:2104.09610v1`.

## Main declarations
- `Papers.arxiv_2104_09610.oneLeg_mobility_explicit`: solves `M₁ · v = K₁` for `n = 1`, yielding
  `v = ((4/9) sin α, -(4/9) cos α, -1/9)^T`.
- `Papers.arxiv_2104_09610.oneLeg_stroke_zero_rotation_and_displacement`: first part of
  Theorem 3.1 proving that any periodic stroke (`θ(0) = θ(T)`) of a one-legged copepod produces
  `φ(T) = φ(0)`, `x(T) = x(0)`, and `y(T) = y(0)`.
- `Papers.arxiv_2104_09610.triangleTheta1`, `Papers.arxiv_2104_09610.triangleTheta2`,
  `Papers.arxiv_2104_09610.trianglePhi`: explicit piecewise-linear leg trajectories and
  closed-form orientation trajectory of Example 3.2.
- `Papers.arxiv_2104_09610.triangleStroke_net_rotation`,
  `Papers.arxiv_2104_09610.triangleStroke_energy`: proves `φ(2π) - φ(0) = -π / 6` and
  mechanical energy `∫_0^{2π} (u₁² + u₂²) dt = 6π`.
- `Papers.arxiv_2104_09610.twoLeg_exists_stroke_nonzero_rotation`: second part of Theorem 3.1.

## Source correspondence
- `copepod_draft_v.arxiv.afterreviews.tex`: Section 3, Theorem 3.1 (lines 369–410) and
  Example 3.2 (`\label{ex: triangle}`, lines 415–476).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2104_09610

open Real MeasureTheory intervalIntegral

public section

/-- Explicit mobility velocity vector `M₁⁻¹ K₁ = ((4/9) sin α, -(4/9) cos α, -1/9)^T` for a
one-legged copepod (`n = 1`) at inertial leg angle `α = θ + φ`. -/
noncomputable def oneLegMobility (α : ℝ) : Fin 3 → ℝ :=
  ![(4 / 9 : ℝ) * Real.sin α, -(4 / 9 : ℝ) * Real.cos α, -(1 / 9 : ℝ)]

/-- Verification that `resistanceMatrix φ ![θ] · oneLegMobility (θ + φ) = forceVector φ ![θ] 0`
for a one-legged copepod (`Theorem 3.1`). -/
theorem oneLeg_mobility_explicit (φ θ : ℝ) :
    (resistanceMatrix φ ![θ]).mulVec (oneLegMobility (θ + φ)) = forceVector φ ![θ] 0 := by
  ext r
  fin_cases r <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one,
      resistanceMatrix_def, oneLegMobility, forceVector_zero, forceVector_one,
      forceVector_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk]
  · linear_combination (4 / 9 : ℝ) * Real.sin (θ + φ) * Real.sin_sq_add_cos_sq (θ + φ)
  · linear_combination -(4 / 9 : ℝ) * Real.cos (θ + φ) * Real.sin_sq_add_cos_sq (θ + φ)
  · calc
      _ = -(2 / 9 : ℝ) - (4 / 9 : ℝ) * (Real.sin (θ + φ) ^ 2 + Real.cos (θ + φ) ^ 2) := by ring
      _ = -(2 / 3 : ℝ) := by rw [Real.sin_sq_add_cos_sq]; ring

private lemma const_on_Icc_of_hasDerivAt_zero {T : ℝ} {g : ℝ → ℝ}
    (hd : ∀ s ∈ Set.Icc 0 T, HasDerivAt g 0 s) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    g t = g 0 := by
  have hint : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 t := intervalIntegrable_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hd s ⟨by rw [Set.uIcc_of_le ht.1] at hs; exact hs.1,
      by rw [Set.uIcc_of_le ht.1] at hs; exact hs.2.trans ht.2⟩) hint
  simp only [intervalIntegral.integral_zero] at hftc
  linarith

/-- **Theorem 3.1 (Part 1, One-Leg No-Go Theorem)**: A one-legged copepod moving in a periodic
stroke (`θ(0) = θ(T)`) produces neither net rotation (`φ(T) = φ(0)`) nor net planar displacement
(`x(T) = x(0)` and `y(T) = y(0)`). -/
theorem oneLeg_stroke_zero_rotation_and_displacement
    {T : ℝ} (hT : 0 ≤ T) {x y φ θ : ℝ → ℝ}
    (hx : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt x ((4 / 9 : ℝ) * Real.sin (θ t + φ t) * deriv θ t) t)
    (hy : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt y (-(4 / 9 : ℝ) * Real.cos (θ t + φ t) * deriv θ t) t)
    (hφ : ∀ t ∈ Set.Icc 0 T, HasDerivAt φ (-(1 / 9 : ℝ) * deriv θ t) t)
    (hθ : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ θ t)
    (hstroke : θ T = θ 0) :
    φ T = φ 0 ∧ x T = x 0 ∧ y T = y 0 := by
  have hφ_eq : ∀ t ∈ Set.Icc 0 T, φ t = φ 0 - (1 / 9 : ℝ) * (θ t - θ 0) := by
    intro t ht
    have hd : ∀ s ∈ Set.Icc 0 T,
        HasDerivAt (fun τ ↦ φ τ + (1 / 9 : ℝ) * θ τ) 0 s := by
      intro s hs
      have h1 := (hφ s hs).add ((hθ s hs).hasDerivAt.const_mul (1 / 9 : ℝ))
      convert h1 using 1
      ring
    have hconst := const_on_Icc_of_hasDerivAt_zero hd ht
    linarith
  have hφT : φ T = φ 0 := by
    rw [hφ_eq T (Set.right_mem_Icc.mpr hT), hstroke]
    ring
  have hα_eq : ∀ t ∈ Set.Icc 0 T,
      θ t + φ t = (8 / 9 : ℝ) * θ t + φ 0 + (1 / 9 : ℝ) * θ 0 := by
    intro t ht
    rw [hφ_eq t ht]
    ring
  have hx_eq : ∀ t ∈ Set.Icc 0 T,
      x t = x 0 - (1 / 2 : ℝ) * Real.cos ((8 / 9 : ℝ) * θ t + φ 0 + (1 / 9 : ℝ) * θ 0) +
        (1 / 2 : ℝ) * Real.cos (θ 0 + φ 0) := by
    intro t ht
    let g : ℝ → ℝ := fun τ ↦
      x τ + (1 / 2 : ℝ) * Real.cos ((8 / 9 : ℝ) * θ τ + φ 0 + (1 / 9 : ℝ) * θ 0)
    have hd : ∀ s ∈ Set.Icc 0 T, HasDerivAt g 0 s := by
      intro s hs
      have harg : HasDerivAt (fun τ ↦ (8 / 9 : ℝ) * θ τ + φ 0 + (1 / 9 : ℝ) * θ 0)
          ((8 / 9 : ℝ) * deriv θ s) s := by
        simpa using (((hθ s hs).hasDerivAt.const_mul (8 / 9 : ℝ)).add_const (φ 0)).add_const
          ((1 / 9 : ℝ) * θ 0)
      have hcos := (Real.hasDerivAt_cos _).comp s harg
      have hsum := (hx s hs).add (hcos.const_mul (1 / 2 : ℝ))
      convert hsum using 1
      · ext τ
        simp [g]
      · rw [hα_eq s hs]
        ring
    have hconst := const_on_Icc_of_hasDerivAt_zero hd ht
    dsimp only [g] at hconst
    have h0 : (8 / 9 : ℝ) * θ 0 + φ 0 + (1 / 9 : ℝ) * θ 0 = θ 0 + φ 0 := by ring
    rw [h0] at hconst
    linarith
  have hy_eq : ∀ t ∈ Set.Icc 0 T,
      y t = y 0 - (1 / 2 : ℝ) * Real.sin ((8 / 9 : ℝ) * θ t + φ 0 + (1 / 9 : ℝ) * θ 0) +
        (1 / 2 : ℝ) * Real.sin (θ 0 + φ 0) := by
    intro t ht
    let g : ℝ → ℝ := fun τ ↦
      y τ + (1 / 2 : ℝ) * Real.sin ((8 / 9 : ℝ) * θ τ + φ 0 + (1 / 9 : ℝ) * θ 0)
    have hd : ∀ s ∈ Set.Icc 0 T, HasDerivAt g 0 s := by
      intro s hs
      have harg : HasDerivAt (fun τ ↦ (8 / 9 : ℝ) * θ τ + φ 0 + (1 / 9 : ℝ) * θ 0)
          ((8 / 9 : ℝ) * deriv θ s) s := by
        simpa using (((hθ s hs).hasDerivAt.const_mul (8 / 9 : ℝ)).add_const (φ 0)).add_const
          ((1 / 9 : ℝ) * θ 0)
      have hsin := (Real.hasDerivAt_sin _).comp s harg
      have hsum := (hy s hs).add (hsin.const_mul (1 / 2 : ℝ))
      convert hsum using 1
      · ext τ
        simp [g]
      · rw [hα_eq s hs]
        ring
    have hconst := const_on_Icc_of_hasDerivAt_zero hd ht
    dsimp only [g] at hconst
    have h0 : (8 / 9 : ℝ) * θ 0 + φ 0 + (1 / 9 : ℝ) * θ 0 = θ 0 + φ 0 := by ring
    rw [h0] at hconst
    linarith
  have hxT : x T = x 0 := by
    rw [hx_eq T (Set.right_mem_Icc.mpr hT), hstroke]
    have h0 : (8 / 9 : ℝ) * θ 0 + φ 0 + (1 / 9 : ℝ) * θ 0 = θ 0 + φ 0 := by ring
    rw [h0]; ring
  have hyT : y T = y 0 := by
    rw [hy_eq T (Set.right_mem_Icc.mpr hT), hstroke]
    have h0 : (8 / 9 : ℝ) * θ 0 + φ 0 + (1 / 9 : ℝ) * θ 0 = θ 0 + φ 0 := by ring
    rw [h0]; ring
  exact ⟨hφT, hxT, hyT⟩

/-! ### Example 3.2: Triangular Stroke for the Two-Legged Copepod -/

/-- First leg angle `θ₁(t)` in Example 3.2. -/
noncomputable def triangleTheta1 (t : ℝ) : ℝ :=
  if t < Real.pi then t
  else if t < 3 * Real.pi / 2 then -2 * t + 3 * Real.pi
  else 0

/-- Second leg angle `θ₂(t)` in Example 3.2. -/
noncomputable def triangleTheta2 (t : ℝ) : ℝ :=
  if t < Real.pi then t + Real.pi
  else if t < 3 * Real.pi / 2 then 2 * Real.pi
  else -2 * t + 5 * Real.pi

/-- Control `u₁(t) = θ̇₁(t)` in Example 3.2. -/
noncomputable def triangleU1 (t : ℝ) : ℝ :=
  if t < Real.pi then 1
  else if t < 3 * Real.pi / 2 then -2
  else 0

/-- Control `u₂(t) = θ̇₂(t)` in Example 3.2. -/
noncomputable def triangleU2 (t : ℝ) : ℝ :=
  if t < Real.pi then 1
  else if t < 3 * Real.pi / 2 then 0
  else -2

/-- Explicit closed-form orientation `φ(t)` in Example 3.2. -/
noncomputable def trianglePhi (t : ℝ) : ℝ :=
  if t < Real.pi then -(2 / 3 : ℝ) * t
  else (1 / 12 : ℝ) * Real.sin (2 * t) + (1 / 2 : ℝ) * t - 7 * Real.pi / 6

lemma triangleTheta1_leg1 {t : ℝ} (ht : t < Real.pi) : triangleTheta1 t = t := by
  simp only [triangleTheta1, ht, ↓reduceIte]

lemma triangleTheta1_leg2 {t : ℝ} (ht1 : Real.pi ≤ t) (ht2 : t < 3 * Real.pi / 2) :
    triangleTheta1 t = -2 * t + 3 * Real.pi := by
  have h1 : ¬ t < Real.pi := not_lt.mpr ht1
  simp only [triangleTheta1, h1, ht2, ↓reduceIte]

lemma triangleTheta1_leg3 {t : ℝ} (ht : 3 * Real.pi / 2 ≤ t) :
    triangleTheta1 t = 0 := by
  have h1 : ¬ t < Real.pi := by linarith [Real.pi_pos]
  have h2 : ¬ t < 3 * Real.pi / 2 := not_lt.mpr ht
  simp only [triangleTheta1, h1, h2, ↓reduceIte]

lemma triangleTheta2_leg1 {t : ℝ} (ht : t < Real.pi) : triangleTheta2 t = t + Real.pi := by
  simp only [triangleTheta2, ht, ↓reduceIte]

lemma triangleTheta2_leg2 {t : ℝ} (ht1 : Real.pi ≤ t) (ht2 : t < 3 * Real.pi / 2) :
    triangleTheta2 t = 2 * Real.pi := by
  have h1 : ¬ t < Real.pi := not_lt.mpr ht1
  simp only [triangleTheta2, h1, ht2, ↓reduceIte]

lemma triangleTheta2_leg3 {t : ℝ} (ht : 3 * Real.pi / 2 ≤ t) :
    triangleTheta2 t = -2 * t + 5 * Real.pi := by
  have h1 : ¬ t < Real.pi := by linarith [Real.pi_pos]
  have h2 : ¬ t < 3 * Real.pi / 2 := not_lt.mpr ht
  simp only [triangleTheta2, h1, h2, ↓reduceIte]

lemma triangleU1_leg1 {t : ℝ} (ht : t < Real.pi) : triangleU1 t = 1 := by
  simp only [triangleU1, ht, ↓reduceIte]

lemma triangleU1_leg2 {t : ℝ} (ht1 : Real.pi ≤ t) (ht2 : t < 3 * Real.pi / 2) :
    triangleU1 t = -2 := by
  have h1 : ¬ t < Real.pi := not_lt.mpr ht1
  simp only [triangleU1, h1, ht2, ↓reduceIte]

lemma triangleU1_leg3 {t : ℝ} (ht : 3 * Real.pi / 2 ≤ t) : triangleU1 t = 0 := by
  have h1 : ¬ t < Real.pi := by linarith [Real.pi_pos]
  have h2 : ¬ t < 3 * Real.pi / 2 := not_lt.mpr ht
  simp only [triangleU1, h1, h2, ↓reduceIte]

lemma triangleU2_leg1 {t : ℝ} (ht : t < Real.pi) : triangleU2 t = 1 := by
  simp only [triangleU2, ht, ↓reduceIte]

lemma triangleU2_leg2 {t : ℝ} (ht1 : Real.pi ≤ t) (ht2 : t < 3 * Real.pi / 2) :
    triangleU2 t = 0 := by
  have h1 : ¬ t < Real.pi := not_lt.mpr ht1
  simp only [triangleU2, h1, ht2, ↓reduceIte]

lemma triangleU2_leg3 {t : ℝ} (ht : 3 * Real.pi / 2 ≤ t) : triangleU2 t = -2 := by
  have h1 : ¬ t < Real.pi := by linarith [Real.pi_pos]
  have h2 : ¬ t < 3 * Real.pi / 2 := not_lt.mpr ht
  simp only [triangleU2, h1, h2, ↓reduceIte]

lemma trianglePhi_leg1 {t : ℝ} (ht : t < Real.pi) : trianglePhi t = -(2 / 3 : ℝ) * t := by
  simp only [trianglePhi, ht, ↓reduceIte]

lemma trianglePhi_leg23 {t : ℝ} (ht : Real.pi ≤ t) :
    trianglePhi t = (1 / 12 : ℝ) * Real.sin (2 * t) + (1 / 2 : ℝ) * t - 7 * Real.pi / 6 := by
  have h1 : ¬ t < Real.pi := not_lt.mpr ht
  simp only [trianglePhi, h1, ↓reduceIte]

/-- Initial and terminal leg angles of Example 3.2 match (`θ₁(0) = θ₁(2π) = 0`,
`θ₂(0) = θ₂(2π) = π`), confirming that the motion is a periodic stroke. -/
theorem triangleStroke_periodic :
    triangleTheta1 0 = 0 ∧ triangleTheta1 (2 * Real.pi) = 0 ∧
      triangleTheta2 0 = Real.pi ∧ triangleTheta2 (2 * Real.pi) = Real.pi := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [triangleTheta1, hpi]
  · rw [triangleTheta1_leg3 (by linarith)]
  · simp [triangleTheta2, hpi]
  · rw [triangleTheta2_leg3 (by linarith)]; ring

/-- The triangular stroke in Example 3.2 remains inside the two-legged constraint box
`0 ≤ θ₁(t) ≤ π ≤ θ₂(t) ≤ 2π` (`eq: constraint 2 legs`) for all `t ∈ [0, 2π]`. -/
theorem triangleStroke_in_box {t : ℝ} (ht0 : 0 ≤ t) (ht2pi : t ≤ 2 * Real.pi) :
    0 ≤ triangleTheta1 t ∧ triangleTheta1 t ≤ Real.pi ∧
      Real.pi ≤ triangleTheta2 t ∧ triangleTheta2 t ≤ 2 * Real.pi := by
  by_cases h1 : t < Real.pi
  · rw [triangleTheta1_leg1 h1, triangleTheta2_leg1 h1]
    exact ⟨ht0, h1.le, by linarith, by linarith⟩
  · push Not at h1
    by_cases h2 : t < 3 * Real.pi / 2
    · rw [triangleTheta1_leg2 h1 h2, triangleTheta2_leg2 h1 h2]
      exact ⟨by linarith, by linarith, by linarith [Real.pi_pos], le_rfl⟩
    · push Not at h2
      rw [triangleTheta1_leg3 h2, triangleTheta2_leg3 h2]
      exact ⟨le_rfl, Real.pi_pos.le, by linarith, by linarith⟩

/-- Continuity of `triangleTheta1`, `triangleTheta2`, and `trianglePhi` on `ℝ` (matching
across the switching corners `t = π` and `t = 3π/2`). -/
theorem triangleStroke_continuous :
    Continuous triangleTheta1 ∧ Continuous triangleTheta2 ∧ Continuous trianglePhi := by
  have h1_inner : ContinuousOn
      (fun t : ℝ ↦ if t < 3 * Real.pi / 2 then -2 * t + 3 * Real.pi else 0)
      (Set.Ici Real.pi) := by
    refine ContinuousOn.if ?_ (by fun_prop) (by fun_prop)
    intro t ht
    rw [show {a : ℝ | a < 3 * Real.pi / 2} = Set.Iio (3 * Real.pi / 2) from rfl,
      frontier_Iio] at ht
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff] at ht
    linarith [ht.2]
  have h1 : Continuous triangleTheta1 := by
    rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := Real.pi)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · refine (continuous_id.continuousOn).congr fun t ht ↦ ?_
      by_cases hlt : t < Real.pi
      · exact triangleTheta1_leg1 hlt
      · have heq : t = Real.pi := le_antisymm ht (not_lt.mp hlt)
        subst heq
        rw [triangleTheta1_leg2 le_rfl (by linarith [Real.pi_pos]), id_eq]
        ring
    · refine h1_inner.congr fun t ht ↦ ?_
      have hnot : ¬ t < Real.pi := not_lt.mpr ht
      simp only [triangleTheta1, hnot, ↓reduceIte]
  have h2_inner : ContinuousOn
      (fun t : ℝ ↦ if t < 3 * Real.pi / 2 then 2 * Real.pi else -2 * t + 5 * Real.pi)
      (Set.Ici Real.pi) := by
    refine ContinuousOn.if ?_ (by fun_prop) (by fun_prop)
    intro t ht
    rw [show {a : ℝ | a < 3 * Real.pi / 2} = Set.Iio (3 * Real.pi / 2) from rfl,
      frontier_Iio] at ht
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff] at ht
    linarith [ht.2]
  have h2 : Continuous triangleTheta2 := by
    rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := Real.pi)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · refine (by fun_prop : Continuous fun t : ℝ ↦ t + Real.pi).continuousOn.congr fun t ht ↦ ?_
      by_cases hlt : t < Real.pi
      · exact triangleTheta2_leg1 hlt
      · have heq : t = Real.pi := le_antisymm ht (not_lt.mp hlt)
        subst heq
        rw [triangleTheta2_leg2 le_rfl (by linarith [Real.pi_pos])]
        ring
    · refine h2_inner.congr fun t ht ↦ ?_
      have hnot : ¬ t < Real.pi := not_lt.mpr ht
      simp only [triangleTheta2, hnot, ↓reduceIte]
  have hphi : Continuous trianglePhi := by
    rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := Real.pi)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · refine (by fun_prop : Continuous fun t : ℝ ↦ -(2 / 3 : ℝ) * t).continuousOn.congr
        fun t ht ↦ ?_
      by_cases hlt : t < Real.pi
      · exact trianglePhi_leg1 hlt
      · have heq : t = Real.pi := le_antisymm ht (not_lt.mp hlt)
        subst heq
        rw [trianglePhi_leg23 le_rfl, Real.sin_two_pi]
        ring
    · refine (by fun_prop : Continuous fun t : ℝ ↦
          (1 / 12 : ℝ) * Real.sin (2 * t) + (1 / 2 : ℝ) * t - 7 * Real.pi / 6).continuousOn.congr
        fun t ht ↦ trianglePhi_leg23 ht
  exact ⟨h1, h2, hphi⟩

/-- Verification that `trianglePhi` solves the orientation ODE
`φ̇(t) = u₁(t) F_{1,φ}(q(t)) + u₂(t) F_{2,φ}(q(t))` on the three open segments
`(0, π)`, `(π, 3π/2)`, and `(3π/2, 2π)` of Example 3.2. -/
theorem triangleStroke_phi_ode {t : ℝ}
    (ht : t ∈ Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (3 * Real.pi / 2) ∪
      Set.Ioo (3 * Real.pi / 2) (2 * Real.pi)) :
    HasDerivAt trianglePhi
      (triangleU1 t * ((Real.cos (triangleTheta1 t - triangleTheta2 t) - 3) / 12) +
        triangleU2 t * ((Real.cos (triangleTheta1 t - triangleTheta2 t) - 3) / 12)) t := by
  rcases ht with (ht1 | ht2) | ht3
  · have hev : trianglePhi =ᶠ[nhds t] fun s ↦ -(2 / 3 : ℝ) * s :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds ht1.2) fun s hs ↦ trianglePhi_leg1 hs
    rw [triangleTheta1_leg1 ht1.2, triangleTheta2_leg1 ht1.2,
      triangleU1_leg1 ht1.2, triangleU2_leg1 ht1.2]
    have hcos : Real.cos (t - (t + Real.pi)) = -1 := by
      rw [show t - (t + Real.pi) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
    rw [hcos]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd : HasDerivAt (fun s : ℝ ↦ -(2 / 3 : ℝ) * s) (-(2 / 3 : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(2 / 3 : ℝ))
    convert hd using 1
    ring
  · have hev : trianglePhi =ᶠ[nhds t]
        fun s ↦ (1 / 12 : ℝ) * Real.sin (2 * s) + (1 / 2 : ℝ) * s - 7 * Real.pi / 6 :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht2.1) fun s hs ↦ trianglePhi_leg23 hs.le
    rw [triangleTheta1_leg2 ht2.1.le ht2.2, triangleTheta2_leg2 ht2.1.le ht2.2,
      triangleU1_leg2 ht2.1.le ht2.2, triangleU2_leg2 ht2.1.le ht2.2]
    have hcos : Real.cos (-2 * t + 3 * Real.pi - 2 * Real.pi) = -Real.cos (2 * t) := by
      rw [show -2 * t + 3 * Real.pi - 2 * Real.pi = -(2 * t) + Real.pi by ring,
        Real.cos_add_pi, Real.cos_neg]
    rw [hcos]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd : HasDerivAt
        (fun s : ℝ ↦ (1 / 12 : ℝ) * Real.sin (2 * s) + (1 / 2 : ℝ) * s - 7 * Real.pi / 6)
        ((1 / 12 : ℝ) * (Real.cos (2 * t) * 2) + (1 / 2 : ℝ)) t := by
      have h2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have hsin := (Real.hasDerivAt_sin (2 * t)).comp t h2t
      simpa using
        ((hsin.const_mul (1 / 12 : ℝ)).add ((hasDerivAt_id t).const_mul (1 / 2 : ℝ))).sub_const
          (7 * Real.pi / 6)
    convert hd using 1
    ring
  · have hpi : Real.pi < t := by linarith [Real.pi_pos, ht3.1]
    have hev : trianglePhi =ᶠ[nhds t]
        fun s ↦ (1 / 12 : ℝ) * Real.sin (2 * s) + (1 / 2 : ℝ) * s - 7 * Real.pi / 6 :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpi) fun s hs ↦ trianglePhi_leg23 hs.le
    rw [triangleTheta1_leg3 ht3.1.le, triangleTheta2_leg3 ht3.1.le,
      triangleU1_leg3 ht3.1.le, triangleU2_leg3 ht3.1.le]
    have hcos : Real.cos (0 - (-2 * t + 5 * Real.pi)) = -Real.cos (2 * t) := by
      rw [show 0 - (-2 * t + 5 * Real.pi) = ((2 * t - Real.pi) - 2 * Real.pi) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi, Real.cos_sub_two_pi, Real.cos_sub_pi]
    rw [hcos]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd : HasDerivAt
        (fun s : ℝ ↦ (1 / 12 : ℝ) * Real.sin (2 * s) + (1 / 2 : ℝ) * s - 7 * Real.pi / 6)
        ((1 / 12 : ℝ) * (Real.cos (2 * t) * 2) + (1 / 2 : ℝ)) t := by
      have h2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have hsin := (Real.hasDerivAt_sin (2 * t)).comp t h2t
      simpa using
        ((hsin.const_mul (1 / 12 : ℝ)).add ((hasDerivAt_id t).const_mul (1 / 2 : ℝ))).sub_const
          (7 * Real.pi / 6)
    convert hd using 1
    ring

/-- The net rotation produced by the two-legged triangular stroke in Example 3.2 is
`φ(2π) - φ(0) = -π / 6 ≠ 0`. -/
theorem triangleStroke_net_rotation :
    trianglePhi (2 * Real.pi) - trianglePhi 0 = -(Real.pi / 6) ∧
      trianglePhi (2 * Real.pi) - trianglePhi 0 ≠ 0 := by
  have h0 : trianglePhi 0 = 0 := by simp [trianglePhi, Real.pi_pos]
  have h2pi : trianglePhi (2 * Real.pi) = -(Real.pi / 6) := by
    rw [trianglePhi_leg23 (by linarith [Real.pi_pos])]
    have hsin : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi 4
    rw [hsin]
    ring
  rw [h0, h2pi, sub_zero]
  exact ⟨rfl, neg_ne_zero.mpr (div_ne_zero Real.pi_ne_zero (by norm_num))⟩

private lemma triangleEnergy_ae_eq_of_Ioo {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Ioo a b, triangleU1 t ^ 2 + triangleU2 t ^ 2 = c) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → triangleU1 t ^ 2 + triangleU2 t ^ 2 = c := by
  have hne : ∀ᵐ t ∂volume, t ≠ b := ae_iff.mpr (by simp)
  filter_upwards [hne] with t htb ht
  rw [Set.uIoc_of_le hab] at ht
  exact h t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩

/-- The mechanical energy `∫_0^{2π} (u₁(t)² + u₂(t)²) dt` of the triangular stroke in
Example 3.2 equals `6π`. -/
theorem triangleStroke_energy :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (triangleU1 t ^ 2 + triangleU2 t ^ 2) = 6 * Real.pi := by
  have hpi := Real.pi_pos
  have hae1 : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 Real.pi →
      triangleU1 t ^ 2 + triangleU2 t ^ 2 = (2 : ℝ) := by
    refine triangleEnergy_ae_eq_of_Ioo hpi.le fun t ht ↦ ?_
    rw [triangleU1_leg1 ht.2, triangleU2_leg1 ht.2]
    norm_num
  have hae2 : ∀ᵐ t ∂volume, t ∈ Set.uIoc Real.pi (3 * Real.pi / 2) →
      triangleU1 t ^ 2 + triangleU2 t ^ 2 = (4 : ℝ) := by
    refine triangleEnergy_ae_eq_of_Ioo (by linarith) fun t ht ↦ ?_
    rw [triangleU1_leg2 ht.1.le ht.2, triangleU2_leg2 ht.1.le ht.2]
    norm_num
  have hae3 : ∀ᵐ t ∂volume, t ∈ Set.uIoc (3 * Real.pi / 2) (2 * Real.pi) →
      triangleU1 t ^ 2 + triangleU2 t ^ 2 = (4 : ℝ) := by
    refine triangleEnergy_ae_eq_of_Ioo (by linarith) fun t ht ↦ ?_
    rw [triangleU1_leg3 ht.1.le, triangleU2_leg3 ht.1.le]
    norm_num
  have h1 : ∫ t in (0 : ℝ)..Real.pi, (triangleU1 t ^ 2 + triangleU2 t ^ 2) = 2 * Real.pi := by
    rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h2 :
      ∫ t in Real.pi..(3 * Real.pi / 2), (triangleU1 t ^ 2 + triangleU2 t ^ 2) = 2 * Real.pi := by
    rw [intervalIntegral.integral_congr_ae hae2, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h3 :
      ∫ t in (3 * Real.pi / 2)..(2 * Real.pi), (triangleU1 t ^ 2 + triangleU2 t ^ 2) =
        2 * Real.pi := by
    rw [intervalIntegral.integral_congr_ae hae3, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hint1 : IntervalIntegrable (fun t ↦ triangleU1 t ^ 2 + triangleU2 t ^ 2) volume 0 Real.pi :=
    (intervalIntegrable_const (c := (2 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae1.mono fun _ h ht ↦ (h ht).symm))
  have hint2 : IntervalIntegrable (fun t ↦ triangleU1 t ^ 2 + triangleU2 t ^ 2) volume
      Real.pi (3 * Real.pi / 2) :=
    (intervalIntegrable_const (c := (4 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae2.mono fun _ h ht ↦ (h ht).symm))
  have hint3 : IntervalIntegrable (fun t ↦ triangleU1 t ^ 2 + triangleU2 t ^ 2) volume
      (3 * Real.pi / 2) (2 * Real.pi) :=
    (intervalIntegrable_const (c := (4 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae3.mono fun _ h ht ↦ (h ht).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2, h3]
  ring

/-- **Theorem 3.1 (Part 2)**: A two-legged copepod moving in a periodic stroke inside the
constraint box `0 ≤ θ₁ ≤ π ≤ θ₂ ≤ 2π` can produce nonzero net rotation (`φ(2π) - φ(0) = -π/6 ≠ 0`),
witnessed by Example 3.2. -/
theorem twoLeg_exists_stroke_nonzero_rotation :
    ∃ (θ₁ θ₂ φ u₁ u₂ : ℝ → ℝ),
      Continuous θ₁ ∧ Continuous θ₂ ∧ Continuous φ ∧
      θ₁ 0 = θ₁ (2 * Real.pi) ∧ θ₂ 0 = θ₂ (2 * Real.pi) ∧
      (∀ t ∈ Set.Icc 0 (2 * Real.pi),
        0 ≤ θ₁ t ∧ θ₁ t ≤ Real.pi ∧ Real.pi ≤ θ₂ t ∧ θ₂ t ≤ 2 * Real.pi) ∧
      (∀ t ∈ Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (3 * Real.pi / 2) ∪
        Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
        HasDerivAt θ₁ (u₁ t) t ∧ HasDerivAt θ₂ (u₂ t) t ∧
          HasDerivAt φ
            (u₁ t * ((Real.cos (θ₁ t - θ₂ t) - 3) / 12) +
              u₂ t * ((Real.cos (θ₁ t - θ₂ t) - 3) / 12)) t) ∧
      φ (2 * Real.pi) - φ 0 ≠ 0 := by
  refine ⟨triangleTheta1, triangleTheta2, trianglePhi, triangleU1, triangleU2,
    triangleStroke_continuous.1, triangleStroke_continuous.2.1, triangleStroke_continuous.2.2,
    ?_, ?_, fun t ht ↦ triangleStroke_in_box ht.1 ht.2, ?_, triangleStroke_net_rotation.2⟩
  · exact triangleStroke_periodic.1.trans triangleStroke_periodic.2.1.symm
  · exact triangleStroke_periodic.2.2.1.trans triangleStroke_periodic.2.2.2.symm
  · intro t ht
    refine ⟨?_, ?_, triangleStroke_phi_ode ht⟩
    · rcases ht with (ht1 | ht2) | ht3
      · have hev : triangleTheta1 =ᶠ[nhds t] fun s ↦ s :=
          Filter.eventuallyEq_of_mem (Iio_mem_nhds ht1.2) fun s hs ↦ triangleTheta1_leg1 hs
        rw [triangleU1_leg1 ht1.2]
        exact (hasDerivAt_id t).congr_of_eventuallyEq hev
      · have hev : triangleTheta1 =ᶠ[nhds t] fun s ↦ -2 * s + 3 * Real.pi :=
          Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht2.1 ht2.2) fun s hs ↦
            triangleTheta1_leg2 hs.1.le hs.2
        rw [triangleU1_leg2 ht2.1.le ht2.2]
        refine HasDerivAt.congr_of_eventuallyEq ?_ hev
        simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).add_const (3 * Real.pi)
      · have hev : triangleTheta1 =ᶠ[nhds t] fun _ ↦ (0 : ℝ) :=
          Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht3.1) fun s hs ↦ triangleTheta1_leg3 hs.le
        rw [triangleU1_leg3 ht3.1.le]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · rcases ht with (ht1 | ht2) | ht3
      · have hev : triangleTheta2 =ᶠ[nhds t] fun s ↦ s + Real.pi :=
          Filter.eventuallyEq_of_mem (Iio_mem_nhds ht1.2) fun s hs ↦ triangleTheta2_leg1 hs
        rw [triangleU2_leg1 ht1.2]
        refine HasDerivAt.congr_of_eventuallyEq ?_ hev
        simpa using (hasDerivAt_id t).add_const Real.pi
      · have hev : triangleTheta2 =ᶠ[nhds t] fun _ ↦ 2 * Real.pi :=
          Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht2.1 ht2.2) fun s hs ↦
            triangleTheta2_leg2 hs.1.le hs.2
        rw [triangleU2_leg2 ht2.1.le ht2.2]
        exact (hasDerivAt_const t (2 * Real.pi)).congr_of_eventuallyEq hev
      · have hev : triangleTheta2 =ᶠ[nhds t] fun s ↦ -2 * s + 5 * Real.pi :=
          Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht3.1) fun s hs ↦ triangleTheta2_leg3 hs.le
        rw [triangleU2_leg3 ht3.1.le]
        refine HasDerivAt.congr_of_eventuallyEq ?_ hev
        simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).add_const (5 * Real.pi)

end

end Papers.arxiv_2104_09610

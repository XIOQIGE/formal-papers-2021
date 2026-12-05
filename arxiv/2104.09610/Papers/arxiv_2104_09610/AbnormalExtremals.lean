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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2104_09610.AbnormalHamiltonian
public import Papers.arxiv_2104_09610.Controllability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Singular Abnormal Extremals and Stroke No-Go Theorem

This module formalizes Proposition 3.5 and Corollary 3.6
from Section 3.2 of `arXiv:2104.09610v1`, constructing the explicit
families of abnormal extremals `(q¹, p¹±)` along `S₁` and `(q², p²)` along `S₂`, proving their
uniform circular planar projections and Hamilton/abnormal equations, and establishing that no
periodic stroke tangent to `F₁ + F₂` in `S = S₁ ∪ S₂` produces net rotation or displacement.

## Main declarations
- `Papers.arxiv_2104_09610.abnormalCurveQ1`, `Papers.arxiv_2104_09610.abnormalCostateP1Plus`,
  `Papers.arxiv_2104_09610.abnormalCostateP1Minus`, `Papers.arxiv_2104_09610.abnormalCurveQ2`,
  `Papers.arxiv_2104_09610.abnormalCostateP2`: state and costate trajectories along `S₁` and `S₂`.
- `Papers.arxiv_2104_09610.abnormalCurveQ1_plus_isAbnormal`,
  `Papers.arxiv_2104_09610.abnormalCurveQ1_minus_isAbnormal`,
  `Papers.arxiv_2104_09610.abnormalCurveQ2_isAbnormal`: verification of circular planar motion,
  tangency to `F₁ + F₂`, and full abnormal extremal conditions (Proposition 3.5).
- `Papers.arxiv_2104_09610.singular_abnormal_stroke_zero_displacement_and_rotation`,
  `Papers.arxiv_2104_09610.singular_stroke_zero_displacement_and_rotation`:
  no-net-rotation and no-net-displacement theorems for periodic strokes in `S₁ ∪ S₂`
  (Corollary 3.6).

## Source correspondence
- `copepod_draft_v.arxiv.afterreviews.tex`: Section 3.2 (`\label{subsec: abnormal}`,
  Proposition 3.5 `\label{prop: explicit abnormals}` and Corollary 3.6, lines 554–612).

## Formalization Notes
- In Proposition 3.5 (`\label{prop: explicit abnormals}`, line 570), the coefficient of
  `sin((2/5)t + φ₀)` in the fifth coordinate of `p¹(t)` is printed as `-102 c₂` in the source
  preprint; differentiating `p¹_5(t)` against the adjoint equation `ṗ¹_5 = -∂H_a/∂θ₂` shows the
  exact coefficient is `-10 c₂` (matching `p¹_4 + p¹_5 = p¹_3`).
- Proposition 3.5 prints a single covector `p¹(t)` for both branches `θ₂ = t ± 2 arctan 2 - 2π n`,
  whereas `p¹(t)` solves the `+` branch and `abnormalCostateP1Minus` solves the `-` branch.
-/

namespace Papers.arxiv_2104_09610

open Filter MeasureTheory Real Set
open scoped Topology

public section

private lemma inner_euclidean5_eq_sum (x y : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ x y = ∑ i : Fin 5, x i * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma sum_coord_smul_single (v : EuclideanSpace ℝ (Fin 5)) :
    (∑ i : Fin 5, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_five, EuclideanSpace.single]

private lemma inner_single_one_left (i : Fin 5) (v : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) v = v i := by
  rw [inner_euclidean5_eq_sum, Fin.sum_univ_five]
  fin_cases i <;> simp [EuclideanSpace.single]

private lemma hasDerivAt_coord5 {q : ℝ → EuclideanSpace ℝ (Fin 5)}
    {v : EuclideanSpace ℝ (Fin 5)} {t : ℝ} (hq : HasDerivAt q v t) (i : Fin 5) :
    HasDerivAt (fun τ ↦ q τ i) (v i) t := by
  have h := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t hq
  simpa only [Function.comp_def, innerSL_apply_apply, inner_single_one_left] using h

private lemma hasDerivAt_euclidean5 {q : ℝ → EuclideanSpace ℝ (Fin 5)}
    {v : EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (h : ∀ i : Fin 5, HasDerivAt (fun τ ↦ q τ i) (v i) t) :
    HasDerivAt q v t := by
  have hs := HasDerivAt.sum (u := Finset.univ) fun i _ ↦
    (h i).smul_const (EuclideanSpace.single i (1 : ℝ))
  have hfun : (∑ i : Fin 5, fun τ ↦ q τ i • EuclideanSpace.single i (1 : ℝ)) = q :=
    funext fun τ ↦ by simp only [Finset.sum_apply, sum_coord_smul_single]
  rwa [hfun, sum_coord_smul_single] at hs

/-! ### Proposition 3.5: Explicit Singular Abnormal Extremals on `S₁` and `S₂` -/

/-- State curve `q¹(t)` along the singular stratum `S₁` (`θ₂ = θ₁ ± 2 arctan 2 - 2π n`,
Proposition 3.5 `\label{prop: explicit abnormals}`). -/
@[expose] noncomputable def abnormalCurveQ1 (sgn : ℝ) (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    EuclideanSpace ℝ (Fin 5) :=
  let cx := x₀ + (Real.sqrt 5 / 6) * Real.cos (sgn * Real.arctan 2 + φ₀)
  let cy := y₀ + (Real.sqrt 5 / 6) * Real.sin (sgn * Real.arctan 2 + φ₀)
  mkState5
    (-(Real.sqrt 5 / 6) * Real.cos ((2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀) + cx)
    (-(Real.sqrt 5 / 6) * Real.sin ((2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀) + cy)
    (-(3 / 5 : ℝ) * t + φ₀)
    t
    (t + sgn * (2 * Real.arctan 2) - 2 * Real.pi * n)

/-- Definitional unfolding of `abnormalCurveQ1`. -/
theorem abnormalCurveQ1_def (sgn : ℝ) (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    abnormalCurveQ1 sgn n x₀ y₀ φ₀ t =
      let cx := x₀ + (Real.sqrt 5 / 6) * Real.cos (sgn * Real.arctan 2 + φ₀)
      let cy := y₀ + (Real.sqrt 5 / 6) * Real.sin (sgn * Real.arctan 2 + φ₀)
      mkState5
        (-(Real.sqrt 5 / 6) * Real.cos ((2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀) + cx)
        (-(Real.sqrt 5 / 6) * Real.sin ((2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀) + cy)
        (-(3 / 5 : ℝ) * t + φ₀)
        t
        (t + sgn * (2 * Real.arctan 2) - 2 * Real.pi * n) :=
  rfl

/-- Two-parameter abnormal costate `p¹⁺(t)` paired with `abnormalCurveQ1 1 n x₀ y₀ φ₀`
(Proposition 3.5, `+` branch; using the repaired `-10 * c₂` coefficient in coordinate 5). -/
@[expose] noncomputable def abnormalCostateP1Plus (c₁ c₂ φ₀ t : ℝ) :
    EuclideanSpace ℝ (Fin 5) :=
  let u := (2 / 5 : ℝ) * t + φ₀
  mkState5
    c₁
    c₂
    ((1 / 6 : ℝ) * ((-2 * c₁ + c₂) * Real.cos u - (c₁ + 2 * c₂) * Real.sin u))
    ((1 / 36 : ℝ) * ((-2 * c₁ + 11 * c₂) * Real.cos u - (11 * c₁ + 2 * c₂) * Real.sin u))
    ((1 / 36 : ℝ) * ((-10 * c₁ - 5 * c₂) * Real.cos u + (5 * c₁ - 10 * c₂) * Real.sin u))

/-- Definitional unfolding of `abnormalCostateP1Plus`. -/
theorem abnormalCostateP1Plus_def (c₁ c₂ φ₀ t : ℝ) :
    abnormalCostateP1Plus c₁ c₂ φ₀ t =
      let u := (2 / 5 : ℝ) * t + φ₀
      mkState5
        c₁
        c₂
        ((1 / 6 : ℝ) * ((-2 * c₁ + c₂) * Real.cos u - (c₁ + 2 * c₂) * Real.sin u))
        ((1 / 36 : ℝ) * ((-2 * c₁ + 11 * c₂) * Real.cos u - (11 * c₁ + 2 * c₂) * Real.sin u))
        ((1 / 36 : ℝ) * ((-10 * c₁ - 5 * c₂) * Real.cos u + (5 * c₁ - 10 * c₂) * Real.sin u)) :=
  rfl

/-- Two-parameter abnormal costate `p¹⁻(t)` paired with `abnormalCurveQ1 (-1) n x₀ y₀ φ₀`
(Proposition 3.5, `-` branch `θ₂ = t - 2 arctan 2 - 2π n`). -/
@[expose] noncomputable def abnormalCostateP1Minus (c₁ c₂ φ₀ t : ℝ) :
    EuclideanSpace ℝ (Fin 5) :=
  let u := (2 / 5 : ℝ) * t + φ₀
  mkState5
    c₁
    c₂
    ((1 / 6 : ℝ) * ((2 * c₁ + c₂) * Real.cos u + (-c₁ + 2 * c₂) * Real.sin u))
    ((1 / 36 : ℝ) * ((2 * c₁ + 11 * c₂) * Real.cos u + (-11 * c₁ + 2 * c₂) * Real.sin u))
    ((1 / 36 : ℝ) * ((10 * c₁ - 5 * c₂) * Real.cos u + (5 * c₁ + 10 * c₂) * Real.sin u))

/-- Definitional unfolding of `abnormalCostateP1Minus`. -/
theorem abnormalCostateP1Minus_def (c₁ c₂ φ₀ t : ℝ) :
    abnormalCostateP1Minus c₁ c₂ φ₀ t =
      let u := (2 / 5 : ℝ) * t + φ₀
      mkState5
        c₁
        c₂
        ((1 / 6 : ℝ) * ((2 * c₁ + c₂) * Real.cos u + (-c₁ + 2 * c₂) * Real.sin u))
        ((1 / 36 : ℝ) * ((2 * c₁ + 11 * c₂) * Real.cos u + (-11 * c₁ + 2 * c₂) * Real.sin u))
        ((1 / 36 : ℝ) * ((10 * c₁ - 5 * c₂) * Real.cos u + (5 * c₁ + 10 * c₂) * Real.sin u)) :=
  rfl

private noncomputable def abnormalCostateP1 (sgn c₁ c₂ φ₀ t : ℝ) :
    EuclideanSpace ℝ (Fin 5) :=
  let u := (2 / 5 : ℝ) * t + φ₀
  mkState5
    c₁
    c₂
    ((1 / 6 : ℝ) * ((-2 * sgn * c₁ + c₂) * Real.cos u - (c₁ + 2 * sgn * c₂) * Real.sin u))
    ((1 / 36 : ℝ) *
      ((-2 * sgn * c₁ + 11 * c₂) * Real.cos u - (11 * c₁ + 2 * sgn * c₂) * Real.sin u))
    ((1 / 36 : ℝ) *
      ((-10 * sgn * c₁ - 5 * c₂) * Real.cos u + (5 * c₁ - 10 * sgn * c₂) * Real.sin u))

private lemma abnormalCostateP1Plus_eq (c₁ c₂ φ₀ t : ℝ) :
    abnormalCostateP1Plus c₁ c₂ φ₀ t = abnormalCostateP1 1 c₁ c₂ φ₀ t := by
  apply state5_ext <;>
    dsimp only [abnormalCostateP1Plus, abnormalCostateP1, mkState5_apply_zero, mkState5_apply_one,
      mkState5_apply_two, mkState5_apply_three, mkState5_apply_four] <;> ring

private lemma abnormalCostateP1Minus_eq (c₁ c₂ φ₀ t : ℝ) :
    abnormalCostateP1Minus c₁ c₂ φ₀ t = abnormalCostateP1 (-1) c₁ c₂ φ₀ t := by
  apply state5_ext <;>
    dsimp only [abnormalCostateP1Minus, abnormalCostateP1, mkState5_apply_zero, mkState5_apply_one,
      mkState5_apply_two, mkState5_apply_three, mkState5_apply_four] <;> ring

/-- State curve `q²(t)` along the singular stratum `S₂` (`θ₂ = θ₁ - 2π n`, Proposition 3.5). -/
@[expose] noncomputable def abnormalCurveQ2 (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    EuclideanSpace ℝ (Fin 5) :=
  mkState5
    (-(1 / 2 : ℝ) * Real.cos ((2 / 3 : ℝ) * t + φ₀) + x₀ + (1 / 2 : ℝ) * Real.cos φ₀)
    (-(1 / 2 : ℝ) * Real.sin ((2 / 3 : ℝ) * t + φ₀) + y₀ + (1 / 2 : ℝ) * Real.sin φ₀)
    (-(t / 3) + φ₀)
    t
    (t - 2 * Real.pi * n)

/-- Definitional unfolding of `abnormalCurveQ2`. -/
theorem abnormalCurveQ2_def (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    abnormalCurveQ2 n x₀ y₀ φ₀ t =
      mkState5
        (-(1 / 2 : ℝ) * Real.cos ((2 / 3 : ℝ) * t + φ₀) + x₀ + (1 / 2 : ℝ) * Real.cos φ₀)
        (-(1 / 2 : ℝ) * Real.sin ((2 / 3 : ℝ) * t + φ₀) + y₀ + (1 / 2 : ℝ) * Real.sin φ₀)
        (-(t / 3) + φ₀)
        t
        (t - 2 * Real.pi * n) :=
  rfl

/-- Constant abnormal costate `p² = (0, 0, 6, 1, 1)` paired with `abnormalCurveQ2`
(Proposition 3.5). -/
@[expose] noncomputable def abnormalCostateP2 : EuclideanSpace ℝ (Fin 5) :=
  mkState5 0 0 6 1 1

/-- Definitional unfolding of `abnormalCostateP2`. -/
theorem abnormalCostateP2_def : abnormalCostateP2 = mkState5 0 0 6 1 1 :=
  rfl

private lemma copepodF1_add_copepodF2_eq_bisectorVF (q : EuclideanSpace ℝ (Fin 5)) :
    copepodF1 q + copepodF2 q =
      bisectorVF (fun _ ↦ 0) (fun ψ ↦ -Real.cos (ψ / 2) / 3)
        (fun ψ ↦ -(2 - Real.cos (ψ / 2) ^ 2) / 3) 1 1 q := by
  rw [copepodF1_eq_bisectorVF, copepodF2_eq_bisectorVF, bisectorVF_add]
  apply state5_ext <;>
    simp only [bisectorVF_apply_zero, bisectorVF_apply_one, bisectorVF_apply_two,
      bisectorVF_apply_three, bisectorVF_apply_four] <;> ring

private lemma fderiv_copepodF1_add_F2_apply (q v : EuclideanSpace ℝ (Fin 5)) :
    let ψ := q 3 - q 4
    let χ := (q 3 + q 4) / 2 + q 2
    let dψ := v 3 - v 4
    let dχ := (v 3 + v 4) / 2 + v 2
    let dwx := dχ * Real.cos (ψ / 2) / 3
    let dwy := Real.sin (ψ / 2) / 6 * dψ
    fderiv ℝ copepodF1 q v + fderiv ℝ copepodF2 q v =
      mkState5
        (Real.cos χ * dwx - Real.sin χ * dwy)
        (Real.sin χ * dwx + Real.cos χ * dwy)
        (-Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3 * dψ)
        0
        0 := by
  have hd1 : DifferentiableAt ℝ copepodF1 q := contDiff_copepodF1.differentiable (by simp) q
  have hd2 : DifferentiableAt ℝ copepodF2 q := contDiff_copepodF2.differentiable (by simp) q
  have hsum_fn : copepodF1 + copepodF2 =
      bisectorVF (fun _ ↦ 0) (fun ψ ↦ -Real.cos (ψ / 2) / 3)
        (fun ψ ↦ -(2 - Real.cos (ψ / 2) ^ 2) / 3) 1 1 :=
    funext copepodF1_add_copepodF2_eq_bisectorVF
  rw [← add_apply, ← fderiv_add hd1 hd2, hsum_fn]
  let E := EuclideanSpace ℝ (Fin 5)
  let p : Fin 5 → E →L[ℝ] ℝ := fun i ↦ innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hp : ∀ i : Fin 5, HasFDerivAt (fun x : E ↦ x i) (p i) q := fun i ↦
    (p i).hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
      (inner_single_one_left i x).symm)
  let Lψ : E →L[ℝ] ℝ := p 3 - p 4
  let Lχ : E →L[ℝ] ℝ := (1 / 2 : ℝ) • (p 3 + p 4) + p 2
  have hψ : HasFDerivAt (fun x : E ↦ x 3 - x 4) Lψ q := (hp 3).sub (hp 4)
  have hχ : HasFDerivAt (fun x : E ↦ (x 3 + x 4) / 2 + x 2) Lχ q := by
    have h1 : HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * (x 3 + x 4) + x 2) Lχ q :=
      (((hp 3).add (hp 4)).const_smul (1 / 2 : ℝ)).add (hp 2)
    convert h1 using 1; ext x; ring
  let ψ := q 3 - q 4
  let χ := (q 3 + q 4) / 2 + q 2
  have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) ψ := by
    simpa only [div_eq_inv_mul, one_div, id_eq, mul_one] using
      (hasDerivAt_id ψ).const_mul (1 / 2 : ℝ)
  have hwy_d : HasDerivAt (fun s : ℝ ↦ -Real.cos (s / 2) / 3) (Real.sin (ψ / 2) / 6) ψ := by
    convert (((Real.hasDerivAt_cos (ψ / 2)).comp ψ hhalf).neg).div_const 3 using 1
    · ext s; simp [div_eq_inv_mul, mul_comm]
    · ring
  have hom_d : HasDerivAt (fun s : ℝ ↦ -(2 - Real.cos (s / 2) ^ 2) / 3)
      (-Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3) ψ := by
    have hc := (Real.hasDerivAt_cos (ψ / 2)).comp ψ hhalf
    convert (((hasDerivAt_const ψ (2 : ℝ)).sub (hc.pow 2)).neg).div_const 3 using 1
    · ext s; simp [div_eq_inv_mul, mul_comm]
    · dsimp [Function.comp_def]; ring
  have hwy' : HasFDerivAt (fun x : E ↦ -Real.cos ((x 3 - x 4) / 2) / 3)
      ((Real.sin (ψ / 2) / 6) • Lψ) q := by
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using hwy_d.comp_hasFDerivAt q hψ
  have hom' : HasFDerivAt (fun x : E ↦ -(2 - Real.cos ((x 3 - x 4) / 2) ^ 2) / 3)
      ((-Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3) • Lψ) q := by
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using hom_d.comp_hasFDerivAt q hψ
  have hcos : HasFDerivAt (fun x : E ↦ Real.cos ((x 3 + x 4) / 2 + x 2))
      ((-Real.sin χ) • Lχ) q := by
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
      (Real.hasDerivAt_cos χ).comp_hasFDerivAt q hχ
  have hsin : HasFDerivAt (fun x : E ↦ Real.sin ((x 3 + x 4) / 2 + x 2))
      ((Real.cos χ) • Lχ) q := by
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
      (Real.hasDerivAt_sin χ).comp_hasFDerivAt q hχ
  let wy0 : ℝ := -Real.cos (ψ / 2) / 3
  let L0 : E →L[ℝ] ℝ :=
    -((Real.sin χ • ((Real.sin (ψ / 2) / 6) • Lψ)) + wy0 • ((Real.cos χ) • Lχ))
  let L1 : E →L[ℝ] ℝ :=
    (Real.cos χ • ((Real.sin (ψ / 2) / 6) • Lψ)) + wy0 • ((-Real.sin χ) • Lχ)
  let L2 : E →L[ℝ] ℝ := (-Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3) • Lψ
  have h0 : HasFDerivAt (fun x : E ↦
      bisectorVF (fun _ ↦ 0) (fun s ↦ -Real.cos (s / 2) / 3)
        (fun s ↦ -(2 - Real.cos (s / 2) ^ 2) / 3) 1 1 x 0) L0 q := by
    convert (hsin.mul hwy').neg using 1
    ext x
    simp only [bisectorVF_apply_zero, Pi.neg_apply, Pi.mul_apply]; ring
  have h1 : HasFDerivAt (fun x : E ↦
      bisectorVF (fun _ ↦ 0) (fun s ↦ -Real.cos (s / 2) / 3)
        (fun s ↦ -(2 - Real.cos (s / 2) ^ 2) / 3) 1 1 x 1) L1 q := by
    convert hcos.mul hwy' using 1
    ext x
    simp only [bisectorVF_apply_one, Pi.mul_apply]; ring
  let Ls : Fin 5 → E →L[ℝ] ℝ := ![L0, L1, L2, 0, 0]
  have hpi : HasFDerivAt (fun x : E ↦
      EuclideanSpace.equiv (Fin 5) ℝ
        (bisectorVF (fun _ ↦ 0) (fun s ↦ -Real.cos (s / 2) / 3)
          (fun s ↦ -(2 - Real.cos (s / 2) ^ 2) / 3) 1 1 x))
      (ContinuousLinearMap.pi (φ := fun _ : Fin 5 ↦ ℝ) Ls) q := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact h0
    · exact h1
    · exact hom'
    · exact hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) q
    · exact hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) q
  have htot : HasFDerivAt
      (bisectorVF (fun _ ↦ 0) (fun s ↦ -Real.cos (s / 2) / 3)
        (fun s ↦ -(2 - Real.cos (s / 2) ^ 2) / 3) 1 1)
      ((EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi (φ := fun _ : Fin 5 ↦ ℝ) Ls)) q :=
    (EuclideanSpace.equiv (Fin 5) ℝ).symm.hasFDerivAt.comp q hpi
  rw [htot.fderiv]
  have hp_eval : ∀ (i : Fin 5) (w : E), p i w = w i := fun i w ↦
    inner_single_one_left i w
  apply state5_ext
  · change L0 v = _; dsimp [L0, Lψ, Lχ, wy0]
    simp only [hp_eval, neg_apply, add_apply, sub_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]; ring
  · change L1 v = _; dsimp [L1, Lψ, Lχ, wy0]
    simp only [hp_eval, add_apply, sub_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]; ring
  · change L2 v = _; dsimp [L2, Lψ]
    simp only [hp_eval, sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  · change (0 : E →L[ℝ] ℝ) v = 0; simp only [zero_apply]
  · change (0 : E →L[ℝ] ℝ) v = 0; simp only [zero_apply]

private lemma inner_fderiv_F1_add_F2_single (q p : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    let ψ := q 3 - q 4
    let χ := (q 3 + q 4) / 2 + q 2
    let e := EuclideanSpace.single i (1 : ℝ)
    let dψ := e 3 - e 4
    let dχ := (e 3 + e 4) / 2 + e 2
    let dwx := dχ * Real.cos (ψ / 2) / 3
    let dwy := Real.sin (ψ / 2) / 6 * dψ
    inner ℝ p (fderiv ℝ copepodF1 q e) + inner ℝ p (fderiv ℝ copepodF2 q e) =
      p 0 * (Real.cos χ * dwx - Real.sin χ * dwy) +
        p 1 * (Real.sin χ * dwx + Real.cos χ * dwy) +
        p 2 * (-Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3 * dψ) := by
  dsimp only
  rw [← inner_add_right, fderiv_copepodF1_add_F2_apply, inner_euclidean5_eq_sum, Fin.sum_univ_five]
  simp only [mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two, mkState5_apply_three,
    mkState5_apply_four, mul_zero, add_zero]

private lemma cos_sin_arctan_two :
    Real.cos (Real.arctan 2) = 1 / Real.sqrt 5 ∧
      Real.sin (Real.arctan 2) = 2 / Real.sqrt 5 := by
  have hmem := Real.arctan_mem_Ioo 2
  have hcos_pos : 0 < Real.cos (Real.arctan 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have htan : Real.tan (Real.arctan 2) = 2 := Real.tan_arctan 2
  rw [Real.tan_eq_sin_div_cos] at htan
  have hsin_eq : Real.sin (Real.arctan 2) = 2 * Real.cos (Real.arctan 2) :=
    (div_eq_iff (ne_of_gt hcos_pos)).mp htan
  have hpyth := Real.sin_sq_add_cos_sq (Real.arctan 2)
  rw [hsin_eq] at hpyth
  have hcsq : Real.cos (Real.arctan 2) ^ 2 = 1 / 5 := by linarith
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_pos : 0 < 1 / Real.sqrt 5 := one_div_pos.mpr hsqrt_pos
  have hinv_sq : (1 / Real.sqrt 5) ^ 2 = 1 / 5 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hcos : Real.cos (Real.arctan 2) = 1 / Real.sqrt 5 := by
    nlinarith [sq_nonneg (Real.cos (Real.arctan 2) - 1 / Real.sqrt 5)]
  exact ⟨hcos, by rw [hsin_eq, hcos]; ring⟩

private lemma cos_sub_int_mul_pi (x : ℝ) (n : ℤ) :
    Real.cos (x - (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.cos x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : x - (((k : ℤ) + 1 : ℤ) : ℝ) * Real.pi = (x - ((k : ℤ) : ℝ) * Real.pi) - Real.pi := by
      push_cast; ring
    rw [h1, Real.cos_sub_pi, ih, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
  | pred k ih =>
    have h1 : x - ((-(k : ℤ) - 1 : ℤ) : ℝ) * Real.pi =
        (x - ((-(k : ℤ) : ℤ) : ℝ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [h1, Real.cos_add_pi, ih, zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring

private lemma sin_sub_int_mul_pi (x : ℝ) (n : ℤ) :
    Real.sin (x - (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.sin x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : x - (((k : ℤ) + 1 : ℤ) : ℝ) * Real.pi = (x - ((k : ℤ) : ℝ) * Real.pi) - Real.pi := by
      push_cast; ring
    rw [h1, Real.sin_sub_pi, ih, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
  | pred k ih =>
    have h1 : x - ((-(k : ℤ) - 1 : ℤ) : ℝ) * Real.pi =
        (x - ((-(k : ℤ) : ℤ) : ℝ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [h1, Real.sin_add_pi, ih, zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring

private lemma neg_one_zpow_mul_self (n : ℤ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul]
  exact Even.neg_one_zpow ⟨n, two_mul n⟩

private lemma neg_one_zpow_neg (n : ℤ) : (-1 : ℝ) ^ (-n) = (-1 : ℝ) ^ n := by
  calc
    (-1 : ℝ) ^ (-n) = (-1 : ℝ) ^ (-n) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) := by
      rw [neg_one_zpow_mul_self, mul_one]
    _ = ((-1 : ℝ) ^ (-n) * (-1 : ℝ) ^ n) * (-1 : ℝ) ^ n := by ring
    _ = (-1 : ℝ) ^ n := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, one_mul]

private lemma zpow_inv_sqrt5_mul (n : ℤ) (a b : ℝ) :
    ((-1 : ℝ) ^ n * (a * (1 / Real.sqrt 5))) * ((-1 : ℝ) ^ n * (b * (1 / Real.sqrt 5))) =
      a * b / 5 := by
  have h5_ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := neg_one_zpow_mul_self n
  calc
    ((-1 : ℝ) ^ n * (a * (1 / Real.sqrt 5))) * ((-1 : ℝ) ^ n * (b * (1 / Real.sqrt 5))) =
        ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (a * b / Real.sqrt 5 ^ 2) := by
      field_simp [h5_ne]
    _ = a * b / 5 := by rw [hnn, hsq5]; ring

private lemma abnormalCurveQ1_trig_eval {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    let q := abnormalCurveQ1 sgn n x₀ y₀ φ₀ t
    let u := (2 / 5 : ℝ) * t + φ₀
    Real.cos ((q 3 - q 4) / 2) = (-1 : ℝ) ^ n * (1 * (1 / Real.sqrt 5)) ∧
      Real.sin ((q 3 - q 4) / 2) = (-1 : ℝ) ^ n * ((-2 * sgn) * (1 / Real.sqrt 5)) ∧
      Real.cos ((q 3 + q 4) / 2 + q 2) =
        (-1 : ℝ) ^ n * ((Real.cos u - 2 * sgn * Real.sin u) * (1 / Real.sqrt 5)) ∧
      Real.sin ((q 3 + q 4) / 2 + q 2) =
        (-1 : ℝ) ^ n * ((Real.sin u + 2 * sgn * Real.cos u) * (1 / Real.sqrt 5)) := by
  obtain ⟨hcos_a, hsin_a⟩ := cos_sin_arctan_two
  have hcos_sa : Real.cos (sgn * Real.arctan 2) = 1 / Real.sqrt 5 := by
    rcases hsgn with rfl | rfl <;> simp [hcos_a]
  have hsin_sa : Real.sin (sgn * Real.arctan 2) = sgn * (2 / Real.sqrt 5) := by
    rcases hsgn with rfl | rfl <;> simp [hsin_a]
  dsimp only [abnormalCurveQ1, mkState5_apply_two, mkState5_apply_three, mkState5_apply_four]
  have hψ :
      (t - (t + sgn * (2 * Real.arctan 2) - 2 * Real.pi * (n : ℝ))) / 2 =
        -(sgn * Real.arctan 2) - ((-n : ℤ) : ℝ) * Real.pi := by
    push_cast; ring
  have hχ :
      (t + (t + sgn * (2 * Real.arctan 2) - 2 * Real.pi * (n : ℝ))) / 2 +
          (-(3 / 5 : ℝ) * t + φ₀) =
        ((2 / 5 : ℝ) * t + φ₀ + sgn * Real.arctan 2) - (n : ℝ) * Real.pi := by ring
  rw [hψ, hχ, cos_sub_int_mul_pi, sin_sub_int_mul_pi, cos_sub_int_mul_pi, sin_sub_int_mul_pi,
    neg_one_zpow_neg, Real.cos_neg, Real.sin_neg,
    Real.cos_add ((2 / 5 : ℝ) * t + φ₀), Real.sin_add ((2 / 5 : ℝ) * t + φ₀),
    hcos_sa, hsin_sa]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

private lemma abnormalCurveQ1_isAbnormal_branch {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {c₁ c₂ : ℝ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (n : ℤ) (x₀ y₀ φ₀ : ℝ) :
    (∀ t : ℝ,
      Real.cos ((abnormalCurveQ1 sgn n x₀ y₀ φ₀ t 3 -
        abnormalCurveQ1 sgn n x₀ y₀ φ₀ t 4) / 2) ^ 2 = 1 / 5) ∧
    (∀ t : ℝ,
      (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t 0 -
          (x₀ + (Real.sqrt 5 / 6) * Real.cos (sgn * Real.arctan 2 + φ₀))) ^ 2 +
        (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t 1 -
          (y₀ + (Real.sqrt 5 / 6) * Real.sin (sgn * Real.arctan 2 + φ₀))) ^ 2 =
        (Real.sqrt 5 / 6) ^ 2) ∧
    (∀ t : ℝ,
      HasDerivAt (abnormalCurveQ1 sgn n x₀ y₀ φ₀)
        (copepodF1 (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t) +
          copepodF2 (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t)) t) ∧
    IsAbnormalExtremalOn (abnormalCurveQ1 sgn n x₀ y₀ φ₀)
      (abnormalCostateP1 sgn c₁ c₂ φ₀) (fun _ ↦ (1, 1)) Set.univ := by
  obtain ⟨hcos_a, hsin_a⟩ := cos_sin_arctan_two
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hcos_sa : Real.cos (sgn * Real.arctan 2) = 1 / Real.sqrt 5 := by
    rcases hsgn with rfl | rfl <;> simp [hcos_a]
  have hsin_sa : Real.sin (sgn * Real.arctan 2) = sgn * (2 / Real.sqrt 5) := by
    rcases hsgn with rfl | rfl <;> simp [hsin_a]
  have hS1 : ∀ t : ℝ,
      Real.cos ((abnormalCurveQ1 sgn n x₀ y₀ φ₀ t 3 -
        abnormalCurveQ1 sgn n x₀ y₀ φ₀ t 4) / 2) ^ 2 = 1 / 5 := by
    intro t
    obtain ⟨hcψ, _, _, _⟩ := abnormalCurveQ1_trig_eval hsgn n x₀ y₀ φ₀ t
    rw [hcψ, sq, zpow_inv_sqrt5_mul]; ring
  have hcirc : ∀ t : ℝ,
      (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t 0 -
          (x₀ + (Real.sqrt 5 / 6) * Real.cos (sgn * Real.arctan 2 + φ₀))) ^ 2 +
        (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t 1 -
          (y₀ + (Real.sqrt 5 / 6) * Real.sin (sgn * Real.arctan 2 + φ₀))) ^ 2 =
        (Real.sqrt 5 / 6) ^ 2 := by
    intro t
    dsimp only [abnormalCurveQ1, mkState5_apply_zero, mkState5_apply_one]
    have hpyth := Real.cos_sq_add_sin_sq ((2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀)
    calc
      (-(Real.sqrt 5 / 6) * Real.cos ((2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀) +
            (x₀ + (Real.sqrt 5 / 6) * Real.cos (sgn * Real.arctan 2 + φ₀)) -
          (x₀ + (Real.sqrt 5 / 6) * Real.cos (sgn * Real.arctan 2 + φ₀))) ^ 2 +
        (-(Real.sqrt 5 / 6) * Real.sin ((2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀) +
            (y₀ + (Real.sqrt 5 / 6) * Real.sin (sgn * Real.arctan 2 + φ₀)) -
          (y₀ + (Real.sqrt 5 / 6) * Real.sin (sgn * Real.arctan 2 + φ₀))) ^ 2 =
        (Real.sqrt 5 / 6) ^ 2 *
          (Real.cos ((2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀) ^ 2 +
            Real.sin ((2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀) ^ 2) := by ring
      _ = (Real.sqrt 5 / 6) ^ 2 := by rw [hpyth, mul_one]
  have hvf : ∀ t : ℝ,
      copepodF1 (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t) +
          copepodF2 (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t) =
        mkState5
          ((Real.sqrt 5 / 15) * Real.sin ((2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀))
          (-(Real.sqrt 5 / 15) * Real.cos ((2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀))
          (-(3 / 5 : ℝ))
          1
          1 := by
    intro t
    obtain ⟨hcψ, _, hcχ, hsχ⟩ := abnormalCurveQ1_trig_eval hsgn n x₀ y₀ φ₀ t
    rw [copepodF1_add_copepodF2_eq_bisectorVF]
    apply state5_ext <;>
      simp only [bisectorVF_apply_zero, bisectorVF_apply_one, bisectorVF_apply_two,
        bisectorVF_apply_three, bisectorVF_apply_four, mkState5_apply_zero, mkState5_apply_one,
        mkState5_apply_two, mkState5_apply_three, mkState5_apply_four]
    · rw [hcχ, hsχ, hcψ]
      calc
        (-1 : ℝ) ^ n * ((Real.cos ((2 / 5 : ℝ) * t + φ₀) -
              2 * sgn * Real.sin ((2 / 5 : ℝ) * t + φ₀)) * (1 / Real.sqrt 5)) * 0 -
            (-1 : ℝ) ^ n * ((Real.sin ((2 / 5 : ℝ) * t + φ₀) +
              2 * sgn * Real.cos ((2 / 5 : ℝ) * t + φ₀)) * (1 / Real.sqrt 5)) *
              (-((-1 : ℝ) ^ n * (1 * (1 / Real.sqrt 5))) / 3) =
          ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Real.sqrt 5 / (3 * Real.sqrt 5 ^ 2)) *
            (Real.sin ((2 / 5 : ℝ) * t + φ₀) * (1 / Real.sqrt 5) +
              Real.cos ((2 / 5 : ℝ) * t + φ₀) * (sgn * (2 / Real.sqrt 5))) := by
          field_simp [h5_ne]; ring
        _ = (Real.sqrt 5 / 15) * Real.sin ((2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀) := by
          rw [neg_one_zpow_mul_self, hsq5, ← hcos_sa, ← hsin_sa,
            show (2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀ =
              ((2 / 5 : ℝ) * t + φ₀) + sgn * Real.arctan 2 by ring,
            Real.sin_add ((2 / 5 : ℝ) * t + φ₀)]; ring
    · rw [hcχ, hsχ, hcψ]
      calc
        (-1 : ℝ) ^ n * ((Real.sin ((2 / 5 : ℝ) * t + φ₀) +
              2 * sgn * Real.cos ((2 / 5 : ℝ) * t + φ₀)) * (1 / Real.sqrt 5)) * 0 +
            (-1 : ℝ) ^ n * ((Real.cos ((2 / 5 : ℝ) * t + φ₀) -
              2 * sgn * Real.sin ((2 / 5 : ℝ) * t + φ₀)) * (1 / Real.sqrt 5)) *
              (-((-1 : ℝ) ^ n * (1 * (1 / Real.sqrt 5))) / 3) =
          -((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Real.sqrt 5 / (3 * Real.sqrt 5 ^ 2)) *
            (Real.cos ((2 / 5 : ℝ) * t + φ₀) * (1 / Real.sqrt 5) -
              Real.sin ((2 / 5 : ℝ) * t + φ₀) * (sgn * (2 / Real.sqrt 5))) := by
          field_simp [h5_ne]; ring
        _ = -(Real.sqrt 5 / 15) * Real.cos ((2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀) := by
          rw [neg_one_zpow_mul_self, hsq5, ← hcos_sa, ← hsin_sa,
            show (2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀ =
              ((2 / 5 : ℝ) * t + φ₀) + sgn * Real.arctan 2 by ring,
            Real.cos_add ((2 / 5 : ℝ) * t + φ₀)]; ring
    · rw [hS1 t]; ring
  have hq_deriv : ∀ t : ℝ,
      HasDerivAt (abnormalCurveQ1 sgn n x₀ y₀ φ₀)
        (copepodF1 (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t) +
          copepodF2 (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t)) t := by
    intro t
    rw [hvf t]
    let cx := x₀ + (Real.sqrt 5 / 6) * Real.cos (sgn * Real.arctan 2 + φ₀)
    let cy := y₀ + (Real.sqrt 5 / 6) * Real.sin (sgn * Real.arctan 2 + φ₀)
    have harg : HasDerivAt (fun τ : ℝ ↦ (2 / 5 : ℝ) * τ + sgn * Real.arctan 2 + φ₀)
        (2 / 5 : ℝ) t := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id t).const_mul (2 / 5 : ℝ)).add_const (sgn * Real.arctan 2)).add_const φ₀
    refine hasDerivAt_euclidean5 fun i ↦ ?_
    fin_cases i
    · convert (((Real.hasDerivAt_cos _).comp t harg).const_mul (-(Real.sqrt 5 / 6))).add_const cx
        using 1
      · ext τ; rfl
      · change (√5 / 15 * Real.sin (2 / 5 * t + sgn * Real.arctan 2 + φ₀)) = _; ring
    · convert (((Real.hasDerivAt_sin _).comp t harg).const_mul (-(Real.sqrt 5 / 6))).add_const cy
        using 1
      · ext τ; rfl
      · change (-(√5 / 15) * Real.cos (2 / 5 * t + sgn * Real.arctan 2 + φ₀)) = _; ring
    · convert ((hasDerivAt_id t).const_mul (-(3 / 5 : ℝ))).add_const φ₀ using 1
      · ext τ; rfl
      · change (-(3 / 5 : ℝ)) = _; ring
    · exact hasDerivAt_id t
    · convert ((hasDerivAt_id t).add_const (sgn * (2 * Real.arctan 2))).sub_const
        (2 * Real.pi * (n : ℝ)) using 1
      · ext τ; dsimp [abnormalCurveQ1]
      · rfl
  refine ⟨hS1, hcirc, hq_deriv, fun t _ ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp0
    rcases hc with hc1 | hc2
    · exact hc1 (congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) hp0)
    · exact hc2 (congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 1) hp0)
  · simpa only [one_smul] using hq_deriv t
  · obtain ⟨hcψ', hsψ', hcχ', hsχ'⟩ := abnormalCurveQ1_trig_eval hsgn n x₀ y₀ φ₀ t
    set u := (2 / 5 : ℝ) * t + φ₀
    have harg_u : HasDerivAt (fun τ : ℝ ↦ (2 / 5 : ℝ) * τ + φ₀) (2 / 5 : ℝ) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (2 / 5 : ℝ)).add_const φ₀
    have hcos_u := (Real.hasDerivAt_cos u).comp t harg_u
    have hsin_u := (Real.hasDerivAt_sin u).comp t harg_u
    have hnn2 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      calc ((-1 : ℝ) ^ n) ^ 2 = (-1 : ℝ) ^ n * (-1 : ℝ) ^ n := by ring
        _ = 1 := neg_one_zpow_mul_self n
    have hinv5 : (Real.sqrt 5)⁻¹ ^ 2 = 1 / 5 := by
      rw [inv_pow, hsq5]; ring
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    intro i
    rw [one_mul, one_mul, inner_fderiv_F1_add_F2_single]
    fin_cases i
    · convert hasDerivAt_const t c₁ using 1
      · dsimp [abnormalCostateP1]
      · simp
    · convert hasDerivAt_const t c₂ using 1
      · dsimp [abnormalCostateP1]
      · simp
    · have hd :=
        ((hcos_u.const_mul (-2 * sgn * c₁ + c₂)).sub
          (hsin_u.const_mul (c₁ + 2 * sgn * c₂))).const_mul (1 / 6 : ℝ)
      convert hd using 1
      · ext τ; dsimp [abnormalCostateP1]
      · simp only [abnormalCostateP1, mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two,
          PiLp.single_apply, Fin.isValue, EuclideanSpace.single]
        repeat first | rw [ite_eq_right (by decide)] | rw [ite_eq_left (by decide)]
        rw [hcχ', hsχ', hcψ']
        symm
        calc
          ((1 / 6 : ℝ) * ((-2 * sgn * c₁ + c₂) * (-Real.sin u * (2 / 5 : ℝ)) -
                (c₁ + 2 * sgn * c₂) * (Real.cos u * (2 / 5 : ℝ)))) =
            -(c₁ * (((Real.cos u - 2 * sgn * Real.sin u) * 1 / 5) / 3) +
                c₂ * (((Real.sin u + 2 * sgn * Real.cos u) * 1 / 5) / 3)) := by
            rcases hsgn with rfl | rfl <;> ring
          _ = _ := by
            dsimp only [u]
            ring_nf
            rw [hnn2, hinv5]
            rcases hsgn with rfl | rfl <;> ring
    · have hd :=
        ((hcos_u.const_mul (-2 * sgn * c₁ + 11 * c₂)).sub
          (hsin_u.const_mul (11 * c₁ + 2 * sgn * c₂))).const_mul (1 / 36 : ℝ)
      convert hd using 1
      · ext τ; dsimp [abnormalCostateP1]
      · dsimp only
        simp only [abnormalCostateP1, mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two,
          PiLp.single_apply, Fin.isValue, EuclideanSpace.single]
        repeat first | rw [ite_eq_right (by decide)] | rw [ite_eq_left (by decide)]
        rw [hcχ', hsχ', hcψ', hsψ']
        symm
        calc
          ((1 / 36 : ℝ) * ((-2 * sgn * c₁ + 11 * c₂) * (-Real.sin u * (2 / 5 : ℝ)) -
                (11 * c₁ + 2 * sgn * c₂) * (Real.cos u * (2 / 5 : ℝ)))) =
            -(c₁ * (((Real.cos u - 2 * sgn * Real.sin u) * 1 / 5) / 6 -
                  ((Real.sin u + 2 * sgn * Real.cos u) * (-2 * sgn) / 5) / 6) +
                c₂ * (((Real.sin u + 2 * sgn * Real.cos u) * 1 / 5) / 6 +
                  ((Real.cos u - 2 * sgn * Real.sin u) * (-2 * sgn) / 5) / 6) +
                (1 / 6 : ℝ) * ((-2 * sgn * c₁ + c₂) * Real.cos u -
                  (c₁ + 2 * sgn * c₂) * Real.sin u) * (-((-2 * sgn) * 1 / 5) / 3)) := by
            rcases hsgn with rfl | rfl <;> ring
          _ = _ := by
            dsimp only [u]
            ring_nf
            rw [hnn2, hinv5, hsgn2]
            rcases hsgn with rfl | rfl <;> ring
    · have hd :=
        ((hcos_u.const_mul (-10 * sgn * c₁ - 5 * c₂)).add
          (hsin_u.const_mul (5 * c₁ - 10 * sgn * c₂))).const_mul (1 / 36 : ℝ)
      convert hd using 1
      · ext τ; dsimp [abnormalCostateP1]
      · dsimp only
        simp only [abnormalCostateP1, mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two,
          PiLp.single_apply, Fin.isValue, EuclideanSpace.single]
        repeat first | rw [ite_eq_right (by decide)] | rw [ite_eq_left (by decide)]
        rw [hcχ', hsχ', hcψ', hsψ']
        symm
        calc
          ((1 / 36 : ℝ) * ((-10 * sgn * c₁ - 5 * c₂) * (-Real.sin u * (2 / 5 : ℝ)) +
                (5 * c₁ - 10 * sgn * c₂) * (Real.cos u * (2 / 5 : ℝ)))) =
            -(c₁ * (((Real.cos u - 2 * sgn * Real.sin u) * 1 / 5) / 6 +
                  ((Real.sin u + 2 * sgn * Real.cos u) * (-2 * sgn) / 5) / 6) +
                c₂ * (((Real.sin u + 2 * sgn * Real.cos u) * 1 / 5) / 6 -
                  ((Real.cos u - 2 * sgn * Real.sin u) * (-2 * sgn) / 5) / 6) +
                (1 / 6 : ℝ) * ((-2 * sgn * c₁ + c₂) * Real.cos u -
                  (c₁ + 2 * sgn * c₂) * Real.sin u) * (((-2 * sgn) * 1 / 5) / 3)) := by
            rcases hsgn with rfl | rfl <;> ring
          _ = _ := by
            dsimp only [u]
            ring_nf
            rw [hnn2, hinv5, hsgn2]
            rcases hsgn with rfl | rfl <;> ring
  · obtain ⟨hcψ', hsψ', hcχ', hsχ'⟩ := abnormalCurveQ1_trig_eval hsgn n x₀ y₀ φ₀ t
    set u := (2 / 5 : ℝ) * t + φ₀
    have hF1 : inner ℝ (abnormalCostateP1 sgn c₁ c₂ φ₀ t)
        (copepodF1 (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t)) = 0 := by
      rw [inner_euclidean5_eq_sum, Fin.sum_univ_five, copepodF1_eq_bisectorVF]
      dsimp only [abnormalCostateP1, bisectorVF_apply_zero, bisectorVF_apply_one,
        bisectorVF_apply_two, bisectorVF_apply_three, bisectorVF_apply_four,
        mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two, mkState5_apply_three,
        mkState5_apply_four]
      rw [hcχ', hsχ', hcψ', hsψ']
      have hden : 2 * (2 - ((-1 : ℝ) ^ n * (1 * (1 / Real.sqrt 5))) ^ 2) = 18 / 5 := by
        rw [sq, zpow_inv_sqrt5_mul]; ring
      rw [hden]
      have h1 : ((-1 : ℝ) ^ n * ((Real.cos u - 2 * sgn * Real.sin u) * (1 / Real.sqrt 5))) *
          ((-1 : ℝ) ^ n * ((-2 * sgn) * (1 / Real.sqrt 5)) / (18 / 5)) =
          ((Real.cos u - 2 * sgn * Real.sin u) * (-2 * sgn) / 5) / (18 / 5) := by
        rw [div_eq_mul_one_div _ (18 / 5), ← mul_assoc, zpow_inv_sqrt5_mul]; ring
      have h2 : ((-1 : ℝ) ^ n * ((Real.sin u + 2 * sgn * Real.cos u) * (1 / Real.sqrt 5))) *
          (-((-1 : ℝ) ^ n * (1 * (1 / Real.sqrt 5))) / 6) =
          -((Real.sin u + 2 * sgn * Real.cos u) * 1 / 5) / 6 := by
        rw [neg_div, mul_neg, div_eq_mul_one_div _ 6, ← mul_assoc, zpow_inv_sqrt5_mul]; ring
      have h3 : ((-1 : ℝ) ^ n * ((Real.sin u + 2 * sgn * Real.cos u) * (1 / Real.sqrt 5))) *
          ((-1 : ℝ) ^ n * ((-2 * sgn) * (1 / Real.sqrt 5)) / (18 / 5)) =
          ((Real.sin u + 2 * sgn * Real.cos u) * (-2 * sgn) / 5) / (18 / 5) := by
        rw [div_eq_mul_one_div _ (18 / 5), ← mul_assoc, zpow_inv_sqrt5_mul]; ring
      have h4 : ((-1 : ℝ) ^ n * ((Real.cos u - 2 * sgn * Real.sin u) * (1 / Real.sqrt 5))) *
          (-((-1 : ℝ) ^ n * (1 * (1 / Real.sqrt 5))) / 6) =
          -((Real.cos u - 2 * sgn * Real.sin u) * 1 / 5) / 6 := by
        rw [neg_div, mul_neg, div_eq_mul_one_div _ 6, ← mul_assoc, zpow_inv_sqrt5_mul]; ring
      have hc2 : ((-1 : ℝ) ^ n * (1 * (1 / Real.sqrt 5))) ^ 2 = 1 / 5 := by
        rw [sq, zpow_inv_sqrt5_mul]; ring
      rw [h1, h2, h3, h4, hc2]
      rcases hsgn with rfl | rfl <;> ring
    have hF12 : inner ℝ (abnormalCostateP1 sgn c₁ c₂ φ₀ t)
        (copepodF1 (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t) +
          copepodF2 (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t)) = 0 := by
      rw [hvf t, inner_euclidean5_eq_sum, Fin.sum_univ_five]
      dsimp only [abnormalCostateP1, mkState5_apply_zero, mkState5_apply_one,
        mkState5_apply_two, mkState5_apply_three, mkState5_apply_four]
      rw [show (2 / 5 : ℝ) * t + sgn * Real.arctan 2 + φ₀ = u + sgn * Real.arctan 2 by ring,
        Real.sin_add u, Real.cos_add u, hcos_sa, hsin_sa]
      have h1 : Real.sqrt 5 / 15 * (Real.sin u * (1 / Real.sqrt 5) +
          Real.cos u * (sgn * (2 / Real.sqrt 5))) =
          (Real.sin u + 2 * sgn * Real.cos u) / 15 := by
        field_simp [h5_ne]
      have h2 : -(Real.sqrt 5 / 15) * (Real.cos u * (1 / Real.sqrt 5) -
          Real.sin u * (sgn * (2 / Real.sqrt 5))) =
          -(Real.cos u - 2 * sgn * Real.sin u) / 15 := by
        field_simp [h5_ne]
      rw [h1, h2]
      rcases hsgn with rfl | rfl <;> ring
    have hF2 : inner ℝ (abnormalCostateP1 sgn c₁ c₂ φ₀ t)
        (copepodF2 (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t)) = 0 := by
      rw [inner_add_right] at hF12; linarith
    have hF3 : inner ℝ (abnormalCostateP1 sgn c₁ c₂ φ₀ t)
        (copepodF3 (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t)) = 0 := by
      rw [inner_euclidean5_eq_sum, Fin.sum_univ_five, copepodF3_eq_bisectorVF]
      dsimp only [abnormalCostateP1, bisectorVF_apply_zero, bisectorVF_apply_one,
        bisectorVF_apply_two, bisectorVF_apply_three, bisectorVF_apply_four,
        mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two, mkState5_apply_three,
        mkState5_apply_four]
      rw [hcχ', hsχ', hcψ', hsψ']
      have hden : 6 * (2 - ((-1 : ℝ) ^ n * (1 * (1 / Real.sqrt 5))) ^ 2) = 54 / 5 := by
        rw [sq, zpow_inv_sqrt5_mul]; ring
      have hc2 : ((-1 : ℝ) ^ n * (1 * (1 / Real.sqrt 5))) ^ 2 = 1 / 5 := by
        rw [sq, zpow_inv_sqrt5_mul]; ring
      rw [hden, hc2]
      have h1 : ((-1 : ℝ) ^ n * ((Real.sin u + 2 * sgn * Real.cos u) * (1 / Real.sqrt 5))) *
          ((-1 : ℝ) ^ n * ((-2 * sgn) * (1 / Real.sqrt 5)) * (1 - 2 * (1 / 5 : ℝ)) / (54 / 5)) =
          ((Real.sin u + 2 * sgn * Real.cos u) * (-2 * sgn) / 5) *
            (1 - 2 * (1 / 5 : ℝ)) / (54 / 5) := by
        rw [div_eq_mul_one_div _ (54 / 5), mul_div_assoc, ← mul_assoc, ← mul_assoc,
          zpow_inv_sqrt5_mul]; ring
      have h2 : ((-1 : ℝ) ^ n * ((Real.cos u - 2 * sgn * Real.sin u) * (1 / Real.sqrt 5))) *
          ((-1 : ℝ) ^ n * ((-2 * sgn) * (1 / Real.sqrt 5)) * (1 - 2 * (1 / 5 : ℝ)) / (54 / 5)) =
          ((Real.cos u - 2 * sgn * Real.sin u) * (-2 * sgn) / 5) *
            (1 - 2 * (1 / 5 : ℝ)) / (54 / 5) := by
        rw [div_eq_mul_one_div _ (54 / 5), mul_div_assoc, ← mul_assoc, ← mul_assoc,
          zpow_inv_sqrt5_mul]; ring
      have h3 : -((-1 : ℝ) ^ n * ((-2 * sgn) * (1 / Real.sqrt 5))) *
          ((-1 : ℝ) ^ n * (1 * (1 / Real.sqrt 5))) / 3 = -((-2 * sgn) * 1 / 5) / 3 := by
        rw [neg_div, neg_mul, zpow_inv_sqrt5_mul]; ring
      rw [h1, h2, h3]
      rcases hsgn with rfl | rfl <;> ring
    have hF45 :
        (1 : ℝ) * inner ℝ (abnormalCostateP1 sgn c₁ c₂ φ₀ t)
            (copepodF4 (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t)) +
          (1 : ℝ) * inner ℝ (abnormalCostateP1 sgn c₁ c₂ φ₀ t)
            (copepodF5 (abnormalCurveQ1 sgn n x₀ y₀ φ₀ t)) = 0 := by
      rw [one_mul, one_mul, ← inner_add_right,
        copepodF4_add_copepodF5_eq_zero_of_S1 _ (hS1 t), inner_zero_right]
    exact ⟨hF1, hF2, hF3, hF45⟩

/-- **Proposition 3.5 (`+` branch on `S₁`)**: for any `(c₁, c₂) ≠ (0, 0)`, `n ∈ ℤ`, and initial
state `(x₀, y₀, φ₀)`, the curve `(q¹(t), p¹⁺(t))` lies in `S₁`, traces a circle of radius
`√5 / 6` in `(x, y)`, is an integral curve of `F₁ + F₂` (`u = (1, 1)`), and defines an abnormal
extremal on `ℝ`. -/
theorem abnormalCurveQ1_plus_isAbnormal {c₁ c₂ : ℝ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0)
    (n : ℤ) (x₀ y₀ φ₀ : ℝ) :
    (∀ t : ℝ,
      Real.cos ((abnormalCurveQ1 1 n x₀ y₀ φ₀ t 3 -
        abnormalCurveQ1 1 n x₀ y₀ φ₀ t 4) / 2) ^ 2 = 1 / 5) ∧
    (∀ t : ℝ,
      (abnormalCurveQ1 1 n x₀ y₀ φ₀ t 0 -
          (x₀ + (Real.sqrt 5 / 6) * Real.cos (Real.arctan 2 + φ₀))) ^ 2 +
        (abnormalCurveQ1 1 n x₀ y₀ φ₀ t 1 -
          (y₀ + (Real.sqrt 5 / 6) * Real.sin (Real.arctan 2 + φ₀))) ^ 2 =
        (Real.sqrt 5 / 6) ^ 2) ∧
    (∀ t : ℝ,
      HasDerivAt (abnormalCurveQ1 1 n x₀ y₀ φ₀)
        (copepodF1 (abnormalCurveQ1 1 n x₀ y₀ φ₀ t) +
          copepodF2 (abnormalCurveQ1 1 n x₀ y₀ φ₀ t)) t) ∧
    IsAbnormalExtremalOn (abnormalCurveQ1 1 n x₀ y₀ φ₀)
      (abnormalCostateP1Plus c₁ c₂ φ₀) (fun _ ↦ (1, 1)) Set.univ := by
  obtain ⟨hS1, hcirc, hq_deriv, hext⟩ :=
    abnormalCurveQ1_isAbnormal_branch (Or.inl rfl) hc n x₀ y₀ φ₀
  rw [one_mul] at hcirc
  have hp_eq : abnormalCostateP1Plus c₁ c₂ φ₀ = abnormalCostateP1 1 c₁ c₂ φ₀ :=
    funext (abnormalCostateP1Plus_eq c₁ c₂ φ₀)
  rw [hp_eq]
  exact ⟨hS1, hcirc, hq_deriv, hext⟩

/-- **Proposition 3.5 (`-` branch on `S₁`)**: for any `(c₁, c₂) ≠ (0, 0)`, `n ∈ ℤ`, and initial
state `(x₀, y₀, φ₀)`, the curve `(q¹(t), p¹⁻(t))` (`sgn = -1`) lies in `S₁`, traces a circle of
radius `√5 / 6` in `(x, y)`, is an integral curve of `F₁ + F₂` (`u = (1, 1)`), and defines an
abnormal extremal on `ℝ`. -/
theorem abnormalCurveQ1_minus_isAbnormal {c₁ c₂ : ℝ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0)
    (n : ℤ) (x₀ y₀ φ₀ : ℝ) :
    (∀ t : ℝ,
      Real.cos ((abnormalCurveQ1 (-1) n x₀ y₀ φ₀ t 3 -
        abnormalCurveQ1 (-1) n x₀ y₀ φ₀ t 4) / 2) ^ 2 = 1 / 5) ∧
    (∀ t : ℝ,
      (abnormalCurveQ1 (-1) n x₀ y₀ φ₀ t 0 -
          (x₀ + (Real.sqrt 5 / 6) * Real.cos (-Real.arctan 2 + φ₀))) ^ 2 +
        (abnormalCurveQ1 (-1) n x₀ y₀ φ₀ t 1 -
          (y₀ + (Real.sqrt 5 / 6) * Real.sin (-Real.arctan 2 + φ₀))) ^ 2 =
        (Real.sqrt 5 / 6) ^ 2) ∧
    (∀ t : ℝ,
      HasDerivAt (abnormalCurveQ1 (-1) n x₀ y₀ φ₀)
        (copepodF1 (abnormalCurveQ1 (-1) n x₀ y₀ φ₀ t) +
          copepodF2 (abnormalCurveQ1 (-1) n x₀ y₀ φ₀ t)) t) ∧
    IsAbnormalExtremalOn (abnormalCurveQ1 (-1) n x₀ y₀ φ₀)
      (abnormalCostateP1Minus c₁ c₂ φ₀) (fun _ ↦ (1, 1)) Set.univ := by
  obtain ⟨hS1, hcirc, hq_deriv, hext⟩ :=
    abnormalCurveQ1_isAbnormal_branch (Or.inr rfl) hc n x₀ y₀ φ₀
  rw [neg_one_mul] at hcirc
  have hp_eq : abnormalCostateP1Minus c₁ c₂ φ₀ = abnormalCostateP1 (-1) c₁ c₂ φ₀ :=
    funext (abnormalCostateP1Minus_eq c₁ c₂ φ₀)
  rw [hp_eq]
  exact ⟨hS1, hcirc, hq_deriv, hext⟩

/-- **Proposition 3.5 (`S₂` branch)**: for any `n ∈ ℤ` and initial state `(x₀, y₀, φ₀)`, the curve
`(q²(t), p²)` with constant costate `p² = (0, 0, 6, 1, 1)` lies in `S₂`, traces a circle of
radius `1 / 2` in `(x, y)`, is an integral curve of `F₁ + F₂` (`u = (1, 1)`), satisfies
`∂H_a/∂q = 0`, and defines an abnormal extremal on `ℝ`. -/
theorem abnormalCurveQ2_isAbnormal (n : ℤ) (x₀ y₀ φ₀ : ℝ) :
    (∀ t : ℝ,
      Real.sin ((abnormalCurveQ2 n x₀ y₀ φ₀ t 3 -
        abnormalCurveQ2 n x₀ y₀ φ₀ t 4) / 2) = 0) ∧
    (∀ t : ℝ,
      (abnormalCurveQ2 n x₀ y₀ φ₀ t 0 - (x₀ + (1 / 2 : ℝ) * Real.cos φ₀)) ^ 2 +
        (abnormalCurveQ2 n x₀ y₀ φ₀ t 1 - (y₀ + (1 / 2 : ℝ) * Real.sin φ₀)) ^ 2 =
        (1 / 2 : ℝ) ^ 2) ∧
    (∀ t : ℝ,
      HasDerivAt (abnormalCurveQ2 n x₀ y₀ φ₀)
        (copepodF1 (abnormalCurveQ2 n x₀ y₀ φ₀ t) +
          copepodF2 (abnormalCurveQ2 n x₀ y₀ φ₀ t)) t) ∧
    (∀ t : ℝ,
      fderiv ℝ (fun q ↦ abnormalHamiltonian q abnormalCostateP2 (1, 1))
        (abnormalCurveQ2 n x₀ y₀ φ₀ t) = 0) ∧
    IsAbnormalExtremalOn (abnormalCurveQ2 n x₀ y₀ φ₀)
      (fun _ ↦ abnormalCostateP2) (fun _ ↦ (1, 1)) Set.univ := by
  have hS2 : ∀ t : ℝ,
      Real.sin ((abnormalCurveQ2 n x₀ y₀ φ₀ t 3 -
        abnormalCurveQ2 n x₀ y₀ φ₀ t 4) / 2) = 0 := by
    intro t
    dsimp only [abnormalCurveQ2, mkState5_apply_three, mkState5_apply_four]
    have hψ : (t - (t - 2 * Real.pi * (n : ℝ))) / 2 = 0 - ((-n : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [hψ, sin_sub_int_mul_pi, Real.sin_zero, mul_zero]
  have hcirc : ∀ t : ℝ,
      (abnormalCurveQ2 n x₀ y₀ φ₀ t 0 - (x₀ + (1 / 2 : ℝ) * Real.cos φ₀)) ^ 2 +
        (abnormalCurveQ2 n x₀ y₀ φ₀ t 1 - (y₀ + (1 / 2 : ℝ) * Real.sin φ₀)) ^ 2 =
        (1 / 2 : ℝ) ^ 2 := by
    intro t
    dsimp only [abnormalCurveQ2, mkState5_apply_zero, mkState5_apply_one]
    have hpyth := Real.cos_sq_add_sin_sq ((2 / 3 : ℝ) * t + φ₀)
    calc
      (-(1 / 2 : ℝ) * Real.cos ((2 / 3 : ℝ) * t + φ₀) + x₀ + (1 / 2 : ℝ) * Real.cos φ₀ -
          (x₀ + (1 / 2 : ℝ) * Real.cos φ₀)) ^ 2 +
        (-(1 / 2 : ℝ) * Real.sin ((2 / 3 : ℝ) * t + φ₀) + y₀ + (1 / 2 : ℝ) * Real.sin φ₀ -
          (y₀ + (1 / 2 : ℝ) * Real.sin φ₀)) ^ 2 =
        (1 / 2 : ℝ) ^ 2 *
          (Real.cos ((2 / 3 : ℝ) * t + φ₀) ^ 2 + Real.sin ((2 / 3 : ℝ) * t + φ₀) ^ 2) := by ring
      _ = (1 / 2 : ℝ) ^ 2 := by rw [hpyth, mul_one]
  have htrig : ∀ t : ℝ,
      let q := abnormalCurveQ2 n x₀ y₀ φ₀ t
      Real.cos ((q 3 - q 4) / 2) = (-1 : ℝ) ^ n ∧
        Real.cos ((q 3 + q 4) / 2 + q 2) = (-1 : ℝ) ^ n * Real.cos ((2 / 3 : ℝ) * t + φ₀) ∧
        Real.sin ((q 3 + q 4) / 2 + q 2) = (-1 : ℝ) ^ n * Real.sin ((2 / 3 : ℝ) * t + φ₀) := by
    intro t
    dsimp only [abnormalCurveQ2, mkState5_apply_two, mkState5_apply_three, mkState5_apply_four]
    have hψ : (t - (t - 2 * Real.pi * (n : ℝ))) / 2 = 0 - ((-n : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    have hχ : (t + (t - 2 * Real.pi * (n : ℝ))) / 2 + (-(t / 3) + φ₀) =
        ((2 / 3 : ℝ) * t + φ₀) - (n : ℝ) * Real.pi := by ring
    rw [hψ, hχ, cos_sub_int_mul_pi, cos_sub_int_mul_pi, sin_sub_int_mul_pi,
      neg_one_zpow_neg, Real.cos_zero, mul_one]
    exact ⟨rfl, rfl, rfl⟩
  have hvf : ∀ t : ℝ,
      copepodF1 (abnormalCurveQ2 n x₀ y₀ φ₀ t) +
          copepodF2 (abnormalCurveQ2 n x₀ y₀ φ₀ t) =
        mkState5
          ((1 / 3 : ℝ) * Real.sin ((2 / 3 : ℝ) * t + φ₀))
          (-(1 / 3 : ℝ) * Real.cos ((2 / 3 : ℝ) * t + φ₀))
          (-(1 / 3 : ℝ))
          1
          1 := by
    intro t
    obtain ⟨hcψ, hcχ, hsχ⟩ := htrig t
    have hnn := neg_one_zpow_mul_self n
    rw [copepodF1_add_copepodF2_eq_bisectorVF]
    apply state5_ext <;>
      simp only [bisectorVF_apply_zero, bisectorVF_apply_one, bisectorVF_apply_two,
        bisectorVF_apply_three, bisectorVF_apply_four, mkState5_apply_zero, mkState5_apply_one,
        mkState5_apply_two, mkState5_apply_three, mkState5_apply_four]
    · rw [hcχ, hsχ, hcψ]
      calc
        (-1 : ℝ) ^ n * Real.cos ((2 / 3 : ℝ) * t + φ₀) * 0 -
            (-1 : ℝ) ^ n * Real.sin ((2 / 3 : ℝ) * t + φ₀) * (-(-1 : ℝ) ^ n / 3) =
          ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((1 / 3 : ℝ) * Real.sin ((2 / 3 : ℝ) * t + φ₀)) := by
          ring
        _ = (1 / 3 : ℝ) * Real.sin ((2 / 3 : ℝ) * t + φ₀) := by rw [hnn, one_mul]
    · rw [hcχ, hsχ, hcψ]
      calc
        (-1 : ℝ) ^ n * Real.sin ((2 / 3 : ℝ) * t + φ₀) * 0 +
            (-1 : ℝ) ^ n * Real.cos ((2 / 3 : ℝ) * t + φ₀) * (-(-1 : ℝ) ^ n / 3) =
          ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (-(1 / 3 : ℝ) * Real.cos ((2 / 3 : ℝ) * t + φ₀)) := by
          ring
        _ = -(1 / 3 : ℝ) * Real.cos ((2 / 3 : ℝ) * t + φ₀) := by rw [hnn, one_mul]
    · rw [hcψ]
      calc
        -(2 - ((-1 : ℝ) ^ n) ^ 2) / 3 = -(2 - (-1 : ℝ) ^ n * (-1 : ℝ) ^ n) / 3 := by ring
        _ = -(1 / 3 : ℝ) := by rw [hnn]; ring
  have hq_deriv : ∀ t : ℝ,
      HasDerivAt (abnormalCurveQ2 n x₀ y₀ φ₀)
        (copepodF1 (abnormalCurveQ2 n x₀ y₀ φ₀ t) +
          copepodF2 (abnormalCurveQ2 n x₀ y₀ φ₀ t)) t := by
    intro t
    rw [hvf t]
    have harg : HasDerivAt (fun τ : ℝ ↦ (2 / 3 : ℝ) * τ + φ₀) (2 / 3 : ℝ) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (2 / 3 : ℝ)).add_const φ₀
    refine hasDerivAt_euclidean5 fun i ↦ ?_
    fin_cases i
    · convert ((((Real.hasDerivAt_cos _).comp t harg).const_mul (-(1 / 2 : ℝ))).add_const
        x₀).add_const ((1 / 2 : ℝ) * Real.cos φ₀) using 1
      · ext τ; rfl
      · change (1 / 3 * Real.sin (2 / 3 * t + φ₀)) = _; ring
    · convert ((((Real.hasDerivAt_sin _).comp t harg).const_mul (-(1 / 2 : ℝ))).add_const
        y₀).add_const ((1 / 2 : ℝ) * Real.sin φ₀) using 1
      · ext τ; rfl
      · change (-(1 / 3) * Real.cos (2 / 3 * t + φ₀)) = _; ring
    · change HasDerivAt (fun τ : ℝ ↦ (abnormalCurveQ2 n x₀ y₀ φ₀ τ) 2) (-(1 / 3 : ℝ)) t
      have h2 : (fun τ : ℝ ↦ (abnormalCurveQ2 n x₀ y₀ φ₀ τ) 2) = fun τ ↦ -(1 / 3 : ℝ) * τ + φ₀ := by
        ext τ; dsimp [abnormalCurveQ2]; ring
      rw [h2]
      have hd := ((hasDerivAt_id t).const_mul (-(1 / 3 : ℝ))).add_const φ₀
      convert hd using 1
      · ext τ; dsimp
      · ring
    · exact hasDerivAt_id t
    · change HasDerivAt (fun τ : ℝ ↦ (abnormalCurveQ2 n x₀ y₀ φ₀ τ) 4) 1 t
      have h4 : (fun τ : ℝ ↦ (abnormalCurveQ2 n x₀ y₀ φ₀ τ) 4) =
          fun τ ↦ τ - 2 * Real.pi * (n : ℝ) := by
        ext τ; dsimp [abnormalCurveQ2]
      rw [h4]
      have hd := (hasDerivAt_id t).sub_const (2 * Real.pi * (n : ℝ))
      convert hd using 1
      ext τ; rfl
  have hdH : ∀ t : ℝ,
      fderiv ℝ (fun q ↦ abnormalHamiltonian q abnormalCostateP2 (1, 1))
        (abnormalCurveQ2 n x₀ y₀ φ₀ t) = 0 := by
    intro t
    ext v
    have h1 : (fun q ↦ abnormalHamiltonian q abnormalCostateP2 (1, 1)) =
        fun q ↦ inner ℝ abnormalCostateP2 (copepodF1 q) +
          inner ℝ abnormalCostateP2 (copepodF2 q) := by
      ext q; simp only [abnormalHamiltonian_apply, one_mul]
    have hd1 : DifferentiableAt ℝ copepodF1 (abnormalCurveQ2 n x₀ y₀ φ₀ t) :=
      contDiff_copepodF1.differentiable (by simp) _
    have hd2 : DifferentiableAt ℝ copepodF2 (abnormalCurveQ2 n x₀ y₀ φ₀ t) :=
      contDiff_copepodF2.differentiable (by simp) _
    have hf1 : HasFDerivAt (fun q ↦ inner ℝ abnormalCostateP2 (copepodF1 q))
        ((innerSL ℝ abnormalCostateP2).comp (fderiv ℝ copepodF1 (abnormalCurveQ2 n x₀ y₀ φ₀ t)))
        (abnormalCurveQ2 n x₀ y₀ φ₀ t) :=
      (innerSL ℝ abnormalCostateP2).hasFDerivAt.comp _ hd1.hasFDerivAt
    have hf2 : HasFDerivAt (fun q ↦ inner ℝ abnormalCostateP2 (copepodF2 q))
        ((innerSL ℝ abnormalCostateP2).comp (fderiv ℝ copepodF2 (abnormalCurveQ2 n x₀ y₀ φ₀ t)))
        (abnormalCurveQ2 n x₀ y₀ φ₀ t) :=
      (innerSL ℝ abnormalCostateP2).hasFDerivAt.comp _ hd2.hasFDerivAt
    rw [h1, fderiv_fun_add hf1.differentiableAt hf2.differentiableAt, hf1.fderiv, hf2.fderiv]
    simp only [add_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, innerSL_apply_apply, zero_apply]
    rw [← inner_add_right, fderiv_copepodF1_add_F2_apply,
      inner_euclidean5_eq_sum, Fin.sum_univ_five]
    dsimp only [abnormalCostateP2, mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two,
      mkState5_apply_three, mkState5_apply_four]
    rw [hS2 t]; ring
  refine ⟨hS2, hcirc, hq_deriv, hdH, fun t _ ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp0
    have h2 : abnormalCostateP2 2 = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 2) hp0
    dsimp only [abnormalCostateP2, mkState5_apply_two] at h2
    norm_num at h2
  · simpa only [one_smul] using hq_deriv t
  · intro i
    convert hasDerivAt_const t (abnormalCostateP2 i) using 1
    rw [one_mul, one_mul, inner_fderiv_F1_add_F2_single]
    dsimp only [abnormalCostateP2, mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two]
    rw [hS2 t]; ring
  · obtain ⟨hcψ, _, _⟩ := htrig t
    have hnn := neg_one_zpow_mul_self n
    have hF1 : inner ℝ abnormalCostateP2 (copepodF1 (abnormalCurveQ2 n x₀ y₀ φ₀ t)) = 0 := by
      rw [inner_euclidean5_eq_sum, Fin.sum_univ_five, copepodF1_eq_bisectorVF]
      dsimp only [abnormalCostateP2, bisectorVF_apply_two, bisectorVF_apply_three,
        bisectorVF_apply_four, mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two,
        mkState5_apply_three, mkState5_apply_four]
      rw [hcψ]
      calc
        0 * _ + 0 * _ + 6 * (-(2 - ((-1 : ℝ) ^ n) ^ 2) / 6) + 1 * 1 + 1 * 0 =
          (-1 : ℝ) ^ n * (-1 : ℝ) ^ n - 1 := by ring
        _ = 0 := by rw [hnn]; ring
    have hF2 : inner ℝ abnormalCostateP2 (copepodF2 (abnormalCurveQ2 n x₀ y₀ φ₀ t)) = 0 := by
      rw [inner_euclidean5_eq_sum, Fin.sum_univ_five, copepodF2_eq_bisectorVF]
      dsimp only [abnormalCostateP2, bisectorVF_apply_two, bisectorVF_apply_three,
        bisectorVF_apply_four, mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two,
        mkState5_apply_three, mkState5_apply_four]
      rw [hcψ]
      calc
        0 * _ + 0 * _ + 6 * (-(2 - ((-1 : ℝ) ^ n) ^ 2) / 6) + 1 * 0 + 1 * 1 =
          (-1 : ℝ) ^ n * (-1 : ℝ) ^ n - 1 := by ring
        _ = 0 := by rw [hnn]; ring
    have hF3 : inner ℝ abnormalCostateP2 (copepodF3 (abnormalCurveQ2 n x₀ y₀ φ₀ t)) = 0 := by
      rw [copepodF3_eq_zero_of_S2 _ (hS2 t), inner_zero_right]
    have hF45 :
        (1 : ℝ) * inner ℝ abnormalCostateP2 (copepodF4 (abnormalCurveQ2 n x₀ y₀ φ₀ t)) +
          (1 : ℝ) * inner ℝ abnormalCostateP2 (copepodF5 (abnormalCurveQ2 n x₀ y₀ φ₀ t)) = 0 := by
      rw [one_mul, one_mul, ← inner_add_right,
        copepodF4_add_copepodF5_eq_zero_of_S2 _ (hS2 t), inner_zero_right]
    exact ⟨hF1, hF2, hF3, hF45⟩

/-! ### Corollary 3.6: Zero Rotation and Displacement for Singular Abnormal Strokes -/

private lemma const_on_Icc_of_hasDerivAt_zero_abn {T : ℝ} {g : ℝ → ℝ}
    (hd : ∀ s ∈ Set.Icc 0 T, HasDerivAt g 0 s) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    g t = g 0 := by
  have hint : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 t := intervalIntegrable_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hd s ⟨by rw [Set.uIcc_of_le ht.1] at hs; exact hs.1,
      by rw [Set.uIcc_of_le ht.1] at hs; exact hs.2.trans ht.2⟩) hint
  simp only [intervalIntegral.integral_zero] at hftc
  linarith

/-- **Corollary 3.6**: any periodic stroke `q(t)` (`θ₁(T) = θ₁(0)`) tangent to `F₁ + F₂`
(`q̇(t) = u(t) (F₁(q(t)) + F₂(q(t)))`) inside the singular set `S = S₁ ∪ S₂` produces zero net
rotation (`φ(T) = φ(0)`) and zero net displacement (`x(T) = x(0)` and `y(T) = y(0)`). -/
theorem singular_abnormal_stroke_zero_displacement_and_rotation
    {T : ℝ} (hT : 0 ≤ T) {q : ℝ → EuclideanSpace ℝ (Fin 5)} {u : ℝ → ℝ}
    (hq : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt q (u t • (copepodF1 (q t) + copepodF2 (q t))) t)
    (hS : Real.sin ((q 0 3 - q 0 4) / 2) = 0 ∨
      Real.cos ((q 0 3 - q 0 4) / 2) ^ 2 = 1 / 5)
    (hstroke : q T 3 = q 0 3) :
    q T 2 = q 0 2 ∧ q T 0 = q 0 0 ∧ q T 1 = q 0 1 := by
  have hcoord : ∀ (i : Fin 5) (t : ℝ), t ∈ Set.Icc 0 T →
      HasDerivAt (fun τ ↦ q τ i) (u t * (copepodF1 (q t) + copepodF2 (q t)) i) t :=
    fun i t ht ↦ hasDerivAt_coord5 (hq t ht) i
  have hθ1 : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun τ ↦ q τ 3) (u t) t := by
    intro t ht
    have h := hcoord 3 t ht
    simp only [WithLp.ofLp_add, Pi.add_apply, copepodF1_apply_three, copepodF2_apply_three,
      add_zero, mul_one] at h
    exact h
  have hθ2 : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun τ ↦ q τ 4) (u t) t := by
    intro t ht
    have h := hcoord 4 t ht
    simp only [WithLp.ofLp_add, Pi.add_apply, copepodF1_apply_four, copepodF2_apply_four,
      zero_add, mul_one] at h
    exact h
  set ψ₀ : ℝ := q 0 3 - q 0 4
  have hψ_eq : ∀ t ∈ Set.Icc 0 T, q t 3 - q t 4 = ψ₀ := by
    intro t ht
    refine const_on_Icc_of_hasDerivAt_zero_abn (g := fun τ ↦ q τ 3 - q τ 4) (fun s hs ↦ ?_) ht
    convert (hθ1 s hs).sub (hθ2 s hs) using 1; ring
  have hφ_ode : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ q τ 2) (u t * (-(2 - Real.cos (ψ₀ / 2) ^ 2) / 3)) t := by
    intro t ht
    have h := hcoord 2 t ht
    rw [copepodF1_add_copepodF2_eq_bisectorVF, bisectorVF_apply_two, hψ_eq t ht] at h
    exact h
  have hx_ode : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ q τ 0)
        (u t * (Real.sin ((q t 3 + q t 4) / 2 + q t 2) * (Real.cos (ψ₀ / 2) / 3))) t := by
    intro t ht
    have h := hcoord 0 t ht
    rw [copepodF1_add_copepodF2_eq_bisectorVF, bisectorVF_apply_zero, hψ_eq t ht] at h
    convert h using 2; ring
  have hy_ode : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ q τ 1)
        (u t * (-Real.cos ((q t 3 + q t 4) / 2 + q t 2) * (Real.cos (ψ₀ / 2) / 3))) t := by
    intro t ht
    have h := hcoord 1 t ht
    rw [copepodF1_add_copepodF2_eq_bisectorVF, bisectorVF_apply_one, hψ_eq t ht] at h
    convert h using 2; ring
  have hsolve : ∀ (a b : ℝ),
      -(2 - Real.cos (ψ₀ / 2) ^ 2) / 3 = a →
      (1 + a) * b = 1 →
      q T 2 = q 0 2 ∧ q T 0 = q 0 0 ∧ q T 1 = q 0 1 := by
    intro a b ha hab
    have hφ_eq : ∀ t ∈ Set.Icc 0 T, q t 2 = q 0 2 + a * (q t 3 - q 0 3) := by
      intro t ht
      have hc := const_on_Icc_of_hasDerivAt_zero_abn (g := fun τ ↦ q τ 2 - a * q τ 3)
        (fun s hs ↦ by
          have h1 := (hφ_ode s hs).sub ((hθ1 s hs).const_mul a)
          rw [ha] at h1; convert h1 using 1; ring) ht
      linarith
    have hφT : q T 2 = q 0 2 := by rw [hφ_eq T (Set.right_mem_Icc.mpr hT), hstroke]; ring
    have hχ_eq : ∀ t ∈ Set.Icc 0 T,
        (q t 3 + q t 4) / 2 + q t 2 = (1 + a) * q t 3 + (q 0 2 - a * q 0 3 - ψ₀ / 2) := by
      intro t ht
      have h4 : q t 4 = q t 3 - ψ₀ := by linarith [hψ_eq t ht]
      rw [h4, hφ_eq t ht]; ring
    have hχ_deriv : ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun τ ↦ (1 + a) * q τ 3 + (q 0 2 - a * q 0 3 - ψ₀ / 2))
          ((1 + a) * u t) t := fun t ht ↦ by
      simpa only [id_eq] using ((hθ1 t ht).const_mul (1 + a)).add_const (q 0 2 - a * q 0 3 - ψ₀ / 2)
    have hx_eq : ∀ t ∈ Set.Icc 0 T,
        q t 0 + (b * Real.cos (ψ₀ / 2) / 3) *
            Real.cos ((1 + a) * q t 3 + (q 0 2 - a * q 0 3 - ψ₀ / 2)) =
          q 0 0 + (b * Real.cos (ψ₀ / 2) / 3) *
            Real.cos ((1 + a) * q 0 3 + (q 0 2 - a * q 0 3 - ψ₀ / 2)) := by
      intro t ht
      refine const_on_Icc_of_hasDerivAt_zero_abn
        (g := fun τ ↦ q τ 0 + (b * Real.cos (ψ₀ / 2) / 3) *
          Real.cos ((1 + a) * q τ 3 + (q 0 2 - a * q 0 3 - ψ₀ / 2)))
        (fun s hs ↦ ?_) ht
      have hcos := (Real.hasDerivAt_cos _).comp s (hχ_deriv s hs)
      have hsum := (hx_ode s hs).add (hcos.const_mul (b * Real.cos (ψ₀ / 2) / 3))
      convert hsum using 1
      · ext τ; rfl
      · symm; rw [hχ_eq s hs]
        calc
          u s * (Real.sin ((1 + a) * q s 3 + (q 0 2 - a * q 0 3 - ψ₀ / 2)) *
                (Real.cos (ψ₀ / 2) / 3)) +
              b * Real.cos (ψ₀ / 2) / 3 *
                (-Real.sin ((1 + a) * q s 3 + (q 0 2 - a * q 0 3 - ψ₀ / 2)) * ((1 + a) * u s)) =
            (1 - (1 + a) * b) *
              (u s * Real.sin ((1 + a) * q s 3 + (q 0 2 - a * q 0 3 - ψ₀ / 2)) *
                (Real.cos (ψ₀ / 2) / 3)) := by ring
          _ = 0 := by rw [hab]; ring
    have hy_eq : ∀ t ∈ Set.Icc 0 T,
        q t 1 + (b * Real.cos (ψ₀ / 2) / 3) *
            Real.sin ((1 + a) * q t 3 + (q 0 2 - a * q 0 3 - ψ₀ / 2)) =
          q 0 1 + (b * Real.cos (ψ₀ / 2) / 3) *
            Real.sin ((1 + a) * q 0 3 + (q 0 2 - a * q 0 3 - ψ₀ / 2)) := by
      intro t ht
      refine const_on_Icc_of_hasDerivAt_zero_abn
        (g := fun τ ↦ q τ 1 + (b * Real.cos (ψ₀ / 2) / 3) *
          Real.sin ((1 + a) * q τ 3 + (q 0 2 - a * q 0 3 - ψ₀ / 2)))
        (fun s hs ↦ ?_) ht
      have hsin := (Real.hasDerivAt_sin _).comp s (hχ_deriv s hs)
      have hsum := (hy_ode s hs).add (hsin.const_mul (b * Real.cos (ψ₀ / 2) / 3))
      convert hsum using 1
      · ext τ; rfl
      · symm; rw [hχ_eq s hs]
        calc
          u s * (-Real.cos ((1 + a) * q s 3 + (q 0 2 - a * q 0 3 - ψ₀ / 2)) *
                (Real.cos (ψ₀ / 2) / 3)) +
              b * Real.cos (ψ₀ / 2) / 3 *
                (Real.cos ((1 + a) * q s 3 + (q 0 2 - a * q 0 3 - ψ₀ / 2)) * ((1 + a) * u s)) =
            ((1 + a) * b - 1) *
              (u s * Real.cos ((1 + a) * q s 3 + (q 0 2 - a * q 0 3 - ψ₀ / 2)) *
                (Real.cos (ψ₀ / 2) / 3)) := by ring
          _ = 0 := by rw [hab]; ring
    have hxT := hx_eq T (Set.right_mem_Icc.mpr hT)
    have hyT := hy_eq T (Set.right_mem_Icc.mpr hT)
    rw [hstroke] at hxT hyT
    exact ⟨hφT, by linarith, by linarith⟩
  rcases hS with hS2 | hS1
  · have hc2 : Real.cos (ψ₀ / 2) ^ 2 = 1 := by
      have hpyth := Real.sin_sq_add_cos_sq (ψ₀ / 2); rw [hS2] at hpyth; linarith
    exact hsolve (-(1 / 3 : ℝ)) (3 / 2 : ℝ) (by rw [hc2]; ring) (by norm_num)
  · exact hsolve (-(3 / 5 : ℝ)) (5 / 2 : ℝ) (by rw [hS1]; ring) (by norm_num)

private lemma const_on_Icc_of_finite_range {T : ℝ} {f : ℝ → ℝ} {S : Set ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hS : S.Finite)
    (hmem : ∀ t ∈ Set.Icc 0 T, f t ∈ S) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    f t = f 0 := by
  by_contra hne
  have hinf : (Set.Ioo (min (f 0) (f t)) (max (f 0) (f t))).Infinite :=
    Set.Ioo_infinite (min_lt_max.mpr (Ne.symm hne))
  obtain ⟨m, hm_ioo, hm_not_S⟩ := (hinf.sdiff hS).nonempty
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  rcases le_total (f 0) (f t) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hm_ioo
    obtain ⟨s, hs, hfs⟩ :=
      intermediate_value_Icc ht.1 (hf.mono hsub) ⟨hm_ioo.1.le, hm_ioo.2.le⟩
    exact hm_not_S (hfs ▸ hmem s (hsub hs))
  · rw [min_eq_right hle, max_eq_left hle] at hm_ioo
    obtain ⟨s, hs, hfs⟩ :=
      intermediate_value_Icc' ht.1 (hf.mono hsub) ⟨hm_ioo.1.le, hm_ioo.2.le⟩
    exact hm_not_S (hfs ▸ hmem s (hsub hs))

/-- **Corollary 3.6 (General Singular-Set Formulation)**: any periodic stroke `q(t)`
(`θ₁(T) = θ₁(0)`) solving the copepod control system `q̇(t) = u₁(t) F₁(q(t)) + u₂(t) F₂(q(t))`
and remaining inside the singular set `S = S₁ ∪ S₂` on `[0, T]` (`0 ≤ T`) must satisfy
`u₁(t) = u₂(t)` on `[0, T]` (whenever `0 < T`) and produce zero net rotation (`φ(T) = φ(0)`) and
zero net displacement (`x(T) = x(0)` and `y(T) = y(0)`). -/
theorem singular_stroke_zero_displacement_and_rotation
    {T : ℝ} (hT : 0 ≤ T) {q : ℝ → EuclideanSpace ℝ (Fin 5)} {u₁ u₂ : ℝ → ℝ}
    (hq : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt q (u₁ t • copepodF1 (q t) + u₂ t • copepodF2 (q t)) t)
    (hS : ∀ t ∈ Set.Icc 0 T, q t ∈ singularSet)
    (hstroke : q T 3 = q 0 3) :
    (0 < T → ∀ t ∈ Set.Icc 0 T, u₁ t = u₂ t) ∧
      q T 2 = q 0 2 ∧ q T 0 = q 0 0 ∧ q T 1 = q 0 1 := by
  have hq_cont : ContinuousOn q (Set.Icc 0 T) :=
    fun t ht ↦ (hq t ht).continuousAt.continuousWithinAt
  have hψ_cont : ContinuousOn (fun t ↦ (q t 3 - q t 4) / 2) (Set.Icc 0 T) := by
    have h3 : ContinuousOn (fun t ↦ q t 3) (Set.Icc 0 T) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).continuous.comp_continuousOn hq_cont
    have h4 : ContinuousOn (fun t ↦ q t 4) (Set.Icc 0 T) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).continuous.comp_continuousOn hq_cont
    exact (h3.sub h4).div_const 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hmem_trig : ∀ t ∈ Set.Icc 0 T,
      Real.sin ((q t 3 - q t 4) / 2) ∈
          ({0, 2 / Real.sqrt 5, -(2 / Real.sqrt 5)} : Set ℝ) ∧
        Real.cos ((q t 3 - q t 4) / 2) ∈
          ({1, -1, 1 / Real.sqrt 5, -(1 / Real.sqrt 5)} : Set ℝ) := by
    intro t ht
    have hpyth := Real.sin_sq_add_cos_sq ((q t 3 - q t 4) / 2)
    rcases hS t ht with hS1 | hS2
    · rw [mem_singularSetS1_iff] at hS1
      have hsin_sq : Real.sin ((q t 3 - q t 4) / 2) ^ 2 = (2 / Real.sqrt 5) ^ 2 := by
        rw [div_pow, hsq5]; linarith
      have hcos_sq : Real.cos ((q t 3 - q t 4) / 2) ^ 2 = (1 / Real.sqrt 5) ^ 2 := by
        rw [div_pow, hsq5]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hs | hs <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcos_sq with hc | hc <;>
        simp [hs, hc]
    · rw [mem_singularSetS2_iff] at hS2
      have hcos_sq : Real.cos ((q t 3 - q t 4) / 2) ^ 2 = (1 : ℝ) ^ 2 := by
        rw [hS2] at hpyth; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcos_sq with hc | hc <;>
        simp [hS2, hc]
  have hsin_const : ∀ t ∈ Set.Icc 0 T,
      Real.sin ((q t 3 - q t 4) / 2) = Real.sin ((q 0 3 - q 0 4) / 2) :=
    fun t ht ↦ const_on_Icc_of_finite_range (Real.continuous_sin.comp_continuousOn hψ_cont)
      (by simp) (fun s hs ↦ (hmem_trig s hs).1) ht
  have hcos_const : ∀ t ∈ Set.Icc 0 T,
      Real.cos ((q t 3 - q t 4) / 2) = Real.cos ((q 0 3 - q 0 4) / 2) :=
    fun t ht ↦ const_on_Icc_of_finite_range (Real.continuous_cos.comp_continuousOn hψ_cont)
      (by simp) (fun s hs ↦ (hmem_trig s hs).2) ht
  have hu_eq : 0 < T → ∀ t ∈ Set.Icc 0 T, u₁ t = u₂ t := by
    intro hTpos t ht
    have hud := uniqueDiffOn_Icc hTpos t ht
    have hψ_deriv : HasDerivAt (fun τ ↦ (q τ 3 - q τ 4) / 2) ((u₁ t - u₂ t) / 2) t := by
      have h3 := hasDerivAt_coord5 (hq t ht) 3
      have h4 := hasDerivAt_coord5 (hq t ht) 4
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        copepodF1_apply_three, copepodF2_apply_three, copepodF1_apply_four, copepodF2_apply_four,
        mul_one, mul_zero, add_zero, zero_add] at h3 h4
      exact (h3.sub h4).div_const 2
    have hds1 : HasDerivWithinAt (fun τ ↦ Real.sin ((q τ 3 - q τ 4) / 2)) 0 (Set.Icc 0 T) t :=
      (hasDerivWithinAt_const t (Set.Icc 0 T) (Real.sin ((q 0 3 - q 0 4) / 2))).congr
        (fun s hs ↦ hsin_const s hs) (hsin_const t ht)
    have hds2 : HasDerivWithinAt (fun τ ↦ Real.sin ((q τ 3 - q τ 4) / 2))
        (Real.cos ((q t 3 - q t 4) / 2) * ((u₁ t - u₂ t) / 2)) (Set.Icc 0 T) t :=
      ((Real.hasDerivAt_sin _).comp t hψ_deriv).hasDerivWithinAt
    have hdc1 : HasDerivWithinAt (fun τ ↦ Real.cos ((q τ 3 - q τ 4) / 2)) 0 (Set.Icc 0 T) t :=
      (hasDerivWithinAt_const t (Set.Icc 0 T) (Real.cos ((q 0 3 - q 0 4) / 2))).congr
        (fun s hs ↦ hcos_const s hs) (hcos_const t ht)
    have hdc2 : HasDerivWithinAt (fun τ ↦ Real.cos ((q τ 3 - q τ 4) / 2))
        (-Real.sin ((q t 3 - q t 4) / 2) * ((u₁ t - u₂ t) / 2)) (Set.Icc 0 T) t :=
      ((Real.hasDerivAt_cos _).comp t hψ_deriv).hasDerivWithinAt
    have h1 := hud.eq_deriv (Set.Icc 0 T) hds2 hds1
    have h2 := hud.eq_deriv (Set.Icc 0 T) hdc2 hdc1
    have hpyth := Real.sin_sq_add_cos_sq ((q t 3 - q t 4) / 2)
    have hdiff : u₁ t - u₂ t = 0 := by
      linear_combination -(u₁ t - u₂ t) * hpyth +
        2 * Real.cos ((q t 3 - q t 4) / 2) * h1 - 2 * Real.sin ((q t 3 - q t 4) / 2) * h2
    exact sub_eq_zero.mp hdiff
  refine ⟨hu_eq, ?_⟩
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · exact ⟨rfl, rfl, rfl⟩
  · have hq' : ∀ t ∈ Set.Icc 0 T,
        HasDerivAt q (u₁ t • (copepodF1 (q t) + copepodF2 (q t))) t := by
      intro t ht
      have h := hq t ht
      rw [← hu_eq hTpos t ht, ← smul_add] at h
      exact h
    have hS0 : Real.sin ((q 0 3 - q 0 4) / 2) = 0 ∨
        Real.cos ((q 0 3 - q 0 4) / 2) ^ 2 = 1 / 5 := by
      rcases hS 0 (Set.left_mem_Icc.mpr hT) with hS1 | hS2
      · exact Or.inr ((mem_singularSetS1_iff _).mp hS1)
      · exact Or.inl ((mem_singularSetS2_iff _).mp hS2)
    exact singular_abnormal_stroke_zero_displacement_and_rotation hT hq' hS0 hstroke

end

end Papers.arxiv_2104_09610

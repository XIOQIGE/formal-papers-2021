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
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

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
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterated Lie Brackets and Singular Locus Analysis for the Two-Legged Copepod

This module defines the iterated Lie brackets `F₃, …, F₁₀` of the two-legged copepod control
vector fields `F₁, F₂` (`Papers.arxiv_2104_09610.copepodF1`, `copepodF2`) on
`EuclideanSpace ℝ (Fin 5)` using `VectorField.lieBracket ℝ` and relates them to the manifold
Lie bracket `VectorField.mlieBracket` from `TauCeti`. It develops a bisector-frame
differentiation calculus to derive closed-form trigonometric-rational expressions for
`F₃, …, F₁₀`, computes the `5 × 5` frame determinants on the regular locus and the singular
strata `S₁` (`cos²(ψ/2) = 1/5`) and `S₂` (`sin(ψ/2) = 0`), and establishes the `4 × 4`
top-coordinate nondegeneracy of `(F₁, F₃, F₄, F₆)` when `sin ψ ≠ 0`.

## Main declarations
- `Papers.arxiv_2104_09610.copepodF3` .. `Papers.arxiv_2104_09610.copepodF10`: iterated Lie
  brackets `F₃ = [F₁, F₂]`, `F₄ = [F₁, F₃]`, `F₅ = [F₂, F₃]`, `F₆ = [F₁, F₄]`,
  `F₇ = [F₁, F₅]`, `F₈ = [F₂, F₄]`, `F₉ = [F₂, F₅]`, `F₁₀ = [F₁, F₆]`.
- `Papers.arxiv_2104_09610.bisectorVF`, `Papers.arxiv_2104_09610.lieBracket_bisectorVF`:
  bisector-frame vector field parametrization and closed-form Lie bracket formula.
- `Papers.arxiv_2104_09610.frameDet5_F1_F2_F3_F4_F5`,
  `Papers.arxiv_2104_09610.frameDet5_F1_F2_F3_F4_F5_eq_zero_iff`: `5 × 5` determinant formula
  (`eq: det1`) and singular locus characterization `S₁ ∪ S₂`.
- `Papers.arxiv_2104_09610.copepodF4_add_copepodF5_eq_zero_of_S1`,
  `Papers.arxiv_2104_09610.frameDet5_F1_F2_F3_F4_F6_ne_zero_of_S1`: Lie bracket relations and
  rank-5 bracket nondegeneracy along `S₁`.
- `Papers.arxiv_2104_09610.copepodF3_eq_zero_of_S2`,
  `Papers.arxiv_2104_09610.frameDet5_F1_F2_F4_F6_F10_of_S2`: Lie bracket degeneracies and
  rank-5 bracket nondegeneracy along `S₂`.
- `Papers.arxiv_2104_09610.top4Det_F1_F3_F4_F6_ne_zero`: nonvanishing of the `4 × 4`
  determinant of the first four coordinates of `(F₁, F₃, F₄, F₆)` away from `sin ψ = 0`.

## Source correspondence
- `copepod_draft_v.arxiv.afterreviews.tex`: Section 3.1 (`\label{section-controllability}`,
  `eq: det1`), Section 3.2.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2104_09610

open Real Matrix
open scoped Manifold

public section

/-! ### Iterated Lie brackets `F₃, …, F₁₀` -/

/-- First iterated Lie bracket `F₃ = [F₁, F₂]` on `EuclideanSpace ℝ (Fin 5)`. -/
@[expose] noncomputable def copepodF3 : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
  VectorField.lieBracket ℝ copepodF1 copepodF2

/-- Definitional unfolding of `copepodF3`. -/
lemma copepodF3_def : copepodF3 = VectorField.lieBracket ℝ copepodF1 copepodF2 := rfl

/-- Second iterated Lie bracket `F₄ = [F₁, F₃]` on `EuclideanSpace ℝ (Fin 5)`. -/
@[expose] noncomputable def copepodF4 : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
  VectorField.lieBracket ℝ copepodF1 copepodF3

/-- Definitional unfolding of `copepodF4`. -/
lemma copepodF4_def : copepodF4 = VectorField.lieBracket ℝ copepodF1 copepodF3 := rfl

/-- Second iterated Lie bracket `F₅ = [F₂, F₃]` on `EuclideanSpace ℝ (Fin 5)`. -/
@[expose] noncomputable def copepodF5 : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
  VectorField.lieBracket ℝ copepodF2 copepodF3

/-- Definitional unfolding of `copepodF5`. -/
lemma copepodF5_def : copepodF5 = VectorField.lieBracket ℝ copepodF2 copepodF3 := rfl

/-- Third iterated Lie bracket `F₆ = [F₁, F₄]` on `EuclideanSpace ℝ (Fin 5)`. -/
@[expose] noncomputable def copepodF6 : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
  VectorField.lieBracket ℝ copepodF1 copepodF4

/-- Definitional unfolding of `copepodF6`. -/
lemma copepodF6_def : copepodF6 = VectorField.lieBracket ℝ copepodF1 copepodF4 := rfl

/-- Third iterated Lie bracket `F₇ = [F₁, F₅]` on `EuclideanSpace ℝ (Fin 5)`. -/
@[expose] noncomputable def copepodF7 : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
  VectorField.lieBracket ℝ copepodF1 copepodF5

/-- Definitional unfolding of `copepodF7`. -/
lemma copepodF7_def : copepodF7 = VectorField.lieBracket ℝ copepodF1 copepodF5 := rfl

/-- Third iterated Lie bracket `F₈ = [F₂, F₄]` on `EuclideanSpace ℝ (Fin 5)`. -/
@[expose] noncomputable def copepodF8 : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
  VectorField.lieBracket ℝ copepodF2 copepodF4

/-- Definitional unfolding of `copepodF8`. -/
lemma copepodF8_def : copepodF8 = VectorField.lieBracket ℝ copepodF2 copepodF4 := rfl

/-- Third iterated Lie bracket `F₉ = [F₂, F₅]` on `EuclideanSpace ℝ (Fin 5)`. -/
@[expose] noncomputable def copepodF9 : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
  VectorField.lieBracket ℝ copepodF2 copepodF5

/-- Definitional unfolding of `copepodF9`. -/
lemma copepodF9_def : copepodF9 = VectorField.lieBracket ℝ copepodF2 copepodF5 := rfl

/-- Fourth iterated Lie bracket `F₁₀ = [F₁, F₆]` on `EuclideanSpace ℝ (Fin 5)`. -/
@[expose] noncomputable def copepodF10 : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
  VectorField.lieBracket ℝ copepodF1 copepodF6

/-- Definitional unfolding of `copepodF10`. -/
lemma copepodF10_def : copepodF10 = VectorField.lieBracket ℝ copepodF1 copepodF6 := rfl

/-- Identification of `copepodF3` with the manifold Lie bracket on
`EuclideanSpace ℝ (Fin 5)`. -/
theorem copepodF3_eq_mlieBracket :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodF1 copepodF2 = copepodF3 :=
  VectorField.mlieBracket_eq_lieBracket

/-- Identification of `copepodF4` with the manifold Lie bracket on
`EuclideanSpace ℝ (Fin 5)`. -/
theorem copepodF4_eq_mlieBracket :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodF1 copepodF3 = copepodF4 :=
  VectorField.mlieBracket_eq_lieBracket

/-- Identification of `copepodF5` with the manifold Lie bracket on
`EuclideanSpace ℝ (Fin 5)`. -/
theorem copepodF5_eq_mlieBracket :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodF2 copepodF3 = copepodF5 :=
  VectorField.mlieBracket_eq_lieBracket

/-- Identification of `copepodF6` with the manifold Lie bracket on
`EuclideanSpace ℝ (Fin 5)`. -/
theorem copepodF6_eq_mlieBracket :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodF1 copepodF4 = copepodF6 :=
  VectorField.mlieBracket_eq_lieBracket

/-- Identification of `copepodF7` with the manifold Lie bracket on
`EuclideanSpace ℝ (Fin 5)`. -/
theorem copepodF7_eq_mlieBracket :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodF1 copepodF5 = copepodF7 :=
  VectorField.mlieBracket_eq_lieBracket

/-- Identification of `copepodF8` with the manifold Lie bracket on
`EuclideanSpace ℝ (Fin 5)`. -/
theorem copepodF8_eq_mlieBracket :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodF2 copepodF4 = copepodF8 :=
  VectorField.mlieBracket_eq_lieBracket

/-- Identification of `copepodF9` with the manifold Lie bracket on
`EuclideanSpace ℝ (Fin 5)`. -/
theorem copepodF9_eq_mlieBracket :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodF2 copepodF5 = copepodF9 :=
  VectorField.mlieBracket_eq_lieBracket

/-- Identification of `copepodF10` with the manifold Lie bracket on
`EuclideanSpace ℝ (Fin 5)`. -/
theorem copepodF10_eq_mlieBracket :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodF1 copepodF6 = copepodF10 :=
  VectorField.mlieBracket_eq_lieBracket

/-! ### Bisector-frame vector fields and Lie bracket differentiation engine -/

/-- A vector field on `EuclideanSpace ℝ (Fin 5)` expressed in the leg-bisector frame
`χ = (θ₁ + θ₂) / 2 + φ` as a function of the relative leg angle `ψ = θ₁ - θ₂`, with
constant joint-angle rates `(a, b)`. -/
@[expose] noncomputable def bisectorVF (wx wy ω : ℝ → ℝ) (a b : ℝ)
    (q : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  let ψ := q 3 - q 4
  let χ := (q 3 + q 4) / 2 + q 2
  mkState5
    (Real.cos χ * wx ψ - Real.sin χ * wy ψ)
    (Real.sin χ * wx ψ + Real.cos χ * wy ψ)
    (ω ψ)
    a
    b

/-- Definitional unfolding of `bisectorVF`. -/
lemma bisectorVF_def (wx wy ω : ℝ → ℝ) (a b : ℝ) :
    bisectorVF wx wy ω a b = fun q : EuclideanSpace ℝ (Fin 5) ↦
      let ψ := q 3 - q 4
      let χ := (q 3 + q 4) / 2 + q 2
      mkState5
        (Real.cos χ * wx ψ - Real.sin χ * wy ψ)
        (Real.sin χ * wx ψ + Real.cos χ * wy ψ)
        (ω ψ)
        a
        b :=
  rfl

@[simp]
lemma bisectorVF_apply_zero (wx wy ω : ℝ → ℝ) (a b : ℝ) (q : EuclideanSpace ℝ (Fin 5)) :
    bisectorVF wx wy ω a b q 0 =
      Real.cos ((q 3 + q 4) / 2 + q 2) * wx (q 3 - q 4) -
        Real.sin ((q 3 + q 4) / 2 + q 2) * wy (q 3 - q 4) :=
  rfl

@[simp]
lemma bisectorVF_apply_one (wx wy ω : ℝ → ℝ) (a b : ℝ) (q : EuclideanSpace ℝ (Fin 5)) :
    bisectorVF wx wy ω a b q 1 =
      Real.sin ((q 3 + q 4) / 2 + q 2) * wx (q 3 - q 4) +
        Real.cos ((q 3 + q 4) / 2 + q 2) * wy (q 3 - q 4) :=
  rfl

@[simp]
lemma bisectorVF_apply_two (wx wy ω : ℝ → ℝ) (a b : ℝ) (q : EuclideanSpace ℝ (Fin 5)) :
    bisectorVF wx wy ω a b q 2 = ω (q 3 - q 4) :=
  rfl

@[simp]
lemma bisectorVF_apply_three (wx wy ω : ℝ → ℝ) (a b : ℝ) (q : EuclideanSpace ℝ (Fin 5)) :
    bisectorVF wx wy ω a b q 3 = a :=
  rfl

@[simp]
lemma bisectorVF_apply_four (wx wy ω : ℝ → ℝ) (a b : ℝ) (q : EuclideanSpace ℝ (Fin 5)) :
    bisectorVF wx wy ω a b q 4 = b :=
  rfl

/-- Pointwise addition of two bisector-frame vector fields. -/
lemma bisectorVF_add (wx₁ wy₁ ω₁ : ℝ → ℝ) (a₁ b₁ : ℝ) (wx₂ wy₂ ω₂ : ℝ → ℝ) (a₂ b₂ : ℝ)
    (q : EuclideanSpace ℝ (Fin 5)) :
    bisectorVF wx₁ wy₁ ω₁ a₁ b₁ q + bisectorVF wx₂ wy₂ ω₂ a₂ b₂ q =
      bisectorVF (fun ψ ↦ wx₁ ψ + wx₂ ψ) (fun ψ ↦ wy₁ ψ + wy₂ ψ) (fun ψ ↦ ω₁ ψ + ω₂ ψ)
        (a₁ + a₂) (b₁ + b₂) q := by
  apply state5_ext <;> simp only [WithLp.ofLp_add, Pi.add_apply, bisectorVF_apply_zero,
    bisectorVF_apply_one, bisectorVF_apply_two, bisectorVF_apply_three,
    bisectorVF_apply_four] <;> ring

/-- Vanishing criterion for a bisector-frame vector field at a point `q`. -/
lemma bisectorVF_eq_zero {wx wy ω : ℝ → ℝ} {a b : ℝ} {q : EuclideanSpace ℝ (Fin 5)}
    (hx : wx (q 3 - q 4) = 0) (hy : wy (q 3 - q 4) = 0) (hω : ω (q 3 - q 4) = 0)
    (ha : a = 0) (hb : b = 0) :
    bisectorVF wx wy ω a b q = 0 := by
  apply state5_ext <;> simp [hx, hy, hω, ha, hb]

private lemma fderiv_bisectorVF_apply {wx wy ω : ℝ → ℝ} (a b : ℝ)
    (q v : EuclideanSpace ℝ (Fin 5))
    (hwx : DifferentiableAt ℝ wx (q 3 - q 4))
    (hwy : DifferentiableAt ℝ wy (q 3 - q 4))
    (hω : DifferentiableAt ℝ ω (q 3 - q 4)) :
    let ψ := q 3 - q 4
    let χ := (q 3 + q 4) / 2 + q 2
    let dψ := v 3 - v 4
    let dχ := (v 3 + v 4) / 2 + v 2
    let dwx := deriv wx ψ * dψ - dχ * wy ψ
    let dwy := dχ * wx ψ + deriv wy ψ * dψ
    fderiv ℝ (bisectorVF wx wy ω a b) q v =
      mkState5
        (Real.cos χ * dwx - Real.sin χ * dwy)
        (Real.sin χ * dwx + Real.cos χ * dwy)
        (deriv ω ψ * dψ)
        0
        0 := by
  let E := EuclideanSpace ℝ (Fin 5)
  let p : Fin 5 → E →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  have hp : ∀ i : Fin 5, HasFDerivAt (fun x : E ↦ x i) (p i) q := fun i ↦
    (p i).hasFDerivAt
  let Lψ : E →L[ℝ] ℝ := p 3 - p 4
  let Lχ : E →L[ℝ] ℝ := (1 / 2 : ℝ) • (p 3 + p 4) + p 2
  have hψ : HasFDerivAt (fun x : E ↦ x 3 - x 4) Lψ q := (hp 3).sub (hp 4)
  have hχ : HasFDerivAt (fun x : E ↦ (x 3 + x 4) / 2 + x 2) Lχ q := by
    have h1 : HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * (x 3 + x 4) + x 2) Lχ q :=
      (((hp 3).add (hp 4)).const_smul (1 / 2 : ℝ)).add (hp 2)
    convert h1 using 1; ext x; ring
  let ψ := q 3 - q 4
  let χ := (q 3 + q 4) / 2 + q 2
  have hwx' : HasFDerivAt (fun x : E ↦ wx (x 3 - x 4)) (deriv wx ψ • Lψ) q := by
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
      hwx.hasDerivAt.comp_hasFDerivAt q hψ
  have hwy' : HasFDerivAt (fun x : E ↦ wy (x 3 - x 4)) (deriv wy ψ • Lψ) q := by
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
      hwy.hasDerivAt.comp_hasFDerivAt q hψ
  have hω' : HasFDerivAt (fun x : E ↦ ω (x 3 - x 4)) (deriv ω ψ • Lψ) q := by
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
      hω.hasDerivAt.comp_hasFDerivAt q hψ
  have hcos : HasFDerivAt (fun x : E ↦ Real.cos ((x 3 + x 4) / 2 + x 2))
      ((-Real.sin χ) • Lχ) q := by
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
      (Real.hasDerivAt_cos χ).comp_hasFDerivAt q hχ
  have hsin : HasFDerivAt (fun x : E ↦ Real.sin ((x 3 + x 4) / 2 + x 2))
      ((Real.cos χ) • Lχ) q := by
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
      (Real.hasDerivAt_sin χ).comp_hasFDerivAt q hχ
  let L0 : E →L[ℝ] ℝ :=
    ((Real.cos χ • (deriv wx ψ • Lψ) + wx ψ • ((-Real.sin χ) • Lχ)) -
      (Real.sin χ • (deriv wy ψ • Lψ) + wy ψ • ((Real.cos χ) • Lχ)))
  let L1 : E →L[ℝ] ℝ :=
    ((Real.sin χ • (deriv wx ψ • Lψ) + wx ψ • ((Real.cos χ) • Lχ)) +
      (Real.cos χ • (deriv wy ψ • Lψ) + wy ψ • ((-Real.sin χ) • Lχ)))
  let L2 : E →L[ℝ] ℝ := deriv ω ψ • Lψ
  have h0 : HasFDerivAt (fun x : E ↦ bisectorVF wx wy ω a b x 0) L0 q :=
    (hcos.mul hwx').sub (hsin.mul hwy')
  have h1 : HasFDerivAt (fun x : E ↦ bisectorVF wx wy ω a b x 1) L1 q :=
    (hsin.mul hwx').add (hcos.mul hwy')
  have h2 : HasFDerivAt (fun x : E ↦ bisectorVF wx wy ω a b x 2) L2 q := hω'
  have h3 : HasFDerivAt (fun x : E ↦ bisectorVF wx wy ω a b x 3) 0 q :=
    hasFDerivAt_const (𝕜 := ℝ) a q
  have h4 : HasFDerivAt (fun x : E ↦ bisectorVF wx wy ω a b x 4) 0 q :=
    hasFDerivAt_const (𝕜 := ℝ) b q
  let Ls : Fin 5 → E →L[ℝ] ℝ := ![L0, L1, L2, 0, 0]
  have hpi : HasFDerivAt (fun x : E ↦ EuclideanSpace.equiv (Fin 5) ℝ (bisectorVF wx wy ω a b x))
      (ContinuousLinearMap.pi (φ := fun _ : Fin 5 ↦ ℝ) Ls) q := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have htot : HasFDerivAt (bisectorVF wx wy ω a b)
      ((EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi (φ := fun _ : Fin 5 ↦ ℝ) Ls)) q :=
    (EuclideanSpace.equiv (Fin 5) ℝ).symm.hasFDerivAt.comp q hpi
  rw [htot.fderiv]
  have proj_apply_eq : ∀ (i : Fin 5) (w : E), EuclideanSpace.proj (𝕜 := ℝ) i w = w i :=
    fun _ _ ↦ rfl
  apply state5_ext
  · change L0 v = _
    dsimp [L0, Lψ, Lχ, p]
    simp only [proj_apply_eq, add_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    ring
  · change L1 v = _
    dsimp [L1, Lψ, Lχ, p]
    simp only [proj_apply_eq, add_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    ring
  · change L2 v = _
    dsimp [L2, Lψ, p]
    simp only [proj_apply_eq, sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · change (0 : E →L[ℝ] ℝ) v = 0; simp
  · change (0 : E →L[ℝ] ℝ) v = 0; simp

/-- General Lie bracket formula for two bisector-frame vector fields with arbitrary constant
joint-angle rates `(a₁, b₁)` and `(a₂, b₂)`. -/
theorem lieBracket_bisectorVF_general
    {wx₁ wy₁ ω₁ wx₂ wy₂ ω₂ : ℝ → ℝ} (a₁ b₁ a₂ b₂ : ℝ)
    (q : EuclideanSpace ℝ (Fin 5))
    (hwx₁ : DifferentiableAt ℝ wx₁ (q 3 - q 4))
    (hwy₁ : DifferentiableAt ℝ wy₁ (q 3 - q 4))
    (hω₁ : DifferentiableAt ℝ ω₁ (q 3 - q 4))
    (hwx₂ : DifferentiableAt ℝ wx₂ (q 3 - q 4))
    (hwy₂ : DifferentiableAt ℝ wy₂ (q 3 - q 4))
    (hω₂ : DifferentiableAt ℝ ω₂ (q 3 - q 4)) :
    VectorField.lieBracket ℝ (bisectorVF wx₁ wy₁ ω₁ a₁ b₁) (bisectorVF wx₂ wy₂ ω₂ a₂ b₂) q =
      bisectorVF
        (fun ψ ↦
          ((a₁ - b₁) * deriv wx₂ ψ - ((a₁ + b₁) / 2 + ω₁ ψ) * wy₂ ψ) -
            ((a₂ - b₂) * deriv wx₁ ψ - ((a₂ + b₂) / 2 + ω₂ ψ) * wy₁ ψ))
        (fun ψ ↦
          (((a₁ + b₁) / 2 + ω₁ ψ) * wx₂ ψ + (a₁ - b₁) * deriv wy₂ ψ) -
            (((a₂ + b₂) / 2 + ω₂ ψ) * wx₁ ψ + (a₂ - b₂) * deriv wy₁ ψ))
        (fun ψ ↦ (a₁ - b₁) * deriv ω₂ ψ - (a₂ - b₂) * deriv ω₁ ψ)
        0
        0
        q := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  have hd2 := fderiv_bisectorVF_apply a₂ b₂ q (bisectorVF wx₁ wy₁ ω₁ a₁ b₁ q) hwx₂ hwy₂ hω₂
  have hd1 := fderiv_bisectorVF_apply a₁ b₁ q (bisectorVF wx₂ wy₂ ω₂ a₂ b₂ q) hwx₁ hwy₁ hω₁
  rw [hd2, hd1]
  apply state5_ext <;> simp only [WithLp.ofLp_sub, Pi.sub_apply, mkState5_apply_zero,
    mkState5_apply_one, mkState5_apply_two, mkState5_apply_three, mkState5_apply_four,
    bisectorVF_apply_zero, bisectorVF_apply_one, bisectorVF_apply_two, bisectorVF_apply_three,
    bisectorVF_apply_four] <;> ring

/-- Lie bracket formula `lieBracket_bisectorVF` when the second vector field has zero
joint-angle rates (`a₂ = 0`, `b₂ = 0`). -/
theorem lieBracket_bisectorVF
    {wx₁ wy₁ ω₁ wx₂ wy₂ ω₂ : ℝ → ℝ} (a₁ b₁ : ℝ)
    (q : EuclideanSpace ℝ (Fin 5))
    (hwx₁ : DifferentiableAt ℝ wx₁ (q 3 - q 4))
    (hwy₁ : DifferentiableAt ℝ wy₁ (q 3 - q 4))
    (hω₁ : DifferentiableAt ℝ ω₁ (q 3 - q 4))
    (hwx₂ : DifferentiableAt ℝ wx₂ (q 3 - q 4))
    (hwy₂ : DifferentiableAt ℝ wy₂ (q 3 - q 4))
    (hω₂ : DifferentiableAt ℝ ω₂ (q 3 - q 4)) :
    VectorField.lieBracket ℝ (bisectorVF wx₁ wy₁ ω₁ a₁ b₁) (bisectorVF wx₂ wy₂ ω₂ 0 0) q =
      bisectorVF
        (fun ψ ↦
          -(((a₁ + b₁) / 2 + ω₁ ψ) * wy₂ ψ) + (a₁ - b₁) * deriv wx₂ ψ + ω₂ ψ * wy₁ ψ)
        (fun ψ ↦
          ((a₁ + b₁) / 2 + ω₁ ψ) * wx₂ ψ + (a₁ - b₁) * deriv wy₂ ψ - ω₂ ψ * wx₁ ψ)
        (fun ψ ↦ (a₁ - b₁) * deriv ω₂ ψ)
        0
        0
        q := by
  rw [lieBracket_bisectorVF_general a₁ b₁ 0 0 q hwx₁ hwy₁ hω₁ hwx₂ hwy₂ hω₂]
  apply state5_ext <;> simp only [bisectorVF_apply_zero, bisectorVF_apply_one,
    bisectorVF_apply_two, bisectorVF_apply_three, bisectorVF_apply_four] <;> ring

/-! ### Closed-form bisector-frame representations of `F₁, …, F₁₀` -/

private noncomputable def halfDenom (ψ : ℝ) : ℝ := 2 - Real.cos (ψ / 2) ^ 2

private lemma halfDenom_pos (ψ : ℝ) : 0 < halfDenom ψ := by
  dsimp [halfDenom]
  have h1 : Real.cos (ψ / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one (ψ / 2)
  linarith

private lemma halfDenom_ne_zero (ψ : ℝ) : halfDenom ψ ≠ 0 := ne_of_gt (halfDenom_pos ψ)

private lemma cos_sub_three_eq (ψ : ℝ) : Real.cos ψ - 3 = -2 * halfDenom ψ := by
  dsimp [halfDenom]
  have h1 : Real.cos ψ = 2 * Real.cos (ψ / 2) ^ 2 - 1 := by
    conv_lhs => rw [show ψ = ψ / 2 + ψ / 2 by ring]
    rw [Real.cos_add]
    linear_combination -Real.sin_sq_add_cos_sq (ψ / 2)
  linarith

private lemma hasDerivAt_halfSin (ψ : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (t / 2)) (Real.cos (ψ / 2) / 2) ψ := by
  have hd : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) ψ := by
    simpa only [div_eq_inv_mul, one_div, id_eq, mul_one] using
      (hasDerivAt_id ψ).const_mul (1 / 2 : ℝ)
  simpa only [Function.comp_def, mul_one_div] using (Real.hasDerivAt_sin (ψ / 2)).comp ψ hd

private lemma hasDerivAt_halfCos (ψ : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (t / 2)) (-Real.sin (ψ / 2) / 2) ψ := by
  have hd : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) ψ := by
    simpa only [div_eq_inv_mul, one_div, id_eq, mul_one] using
      (hasDerivAt_id ψ).const_mul (1 / 2 : ℝ)
  simpa only [Function.comp_def, neg_mul, mul_one_div] using
    (Real.hasDerivAt_cos (ψ / 2)).comp ψ hd

private lemma hasDerivAt_halfDenom (ψ : ℝ) :
    HasDerivAt halfDenom (Real.sin (ψ / 2) * Real.cos (ψ / 2)) ψ := by
  have hcsq : HasDerivAt (fun t ↦ Real.cos (t / 2) ^ 2)
      (2 * Real.cos (ψ / 2) * (-Real.sin (ψ / 2) / 2)) ψ := by
    convert (hasDerivAt_halfCos ψ).mul (hasDerivAt_halfCos ψ) using 1
    · ext t; simp only [Pi.mul_apply]; ring
    · ring
  have hsub : HasDerivAt (fun t ↦ 2 - Real.cos (t / 2) ^ 2)
      (0 - 2 * Real.cos (ψ / 2) * (-Real.sin (ψ / 2) / 2)) ψ :=
    (hasDerivAt_const ψ (2 : ℝ)).sub hcsq
  convert hsub using 1
  · ext t; dsimp [halfDenom]
  · ring

private lemma sin_sq_eq (θ : ℝ) : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
  linear_combination Real.sin_sq_add_cos_sq θ

private lemma sin_half_mul_sq (ψ : ℝ) :
    Real.sin (ψ * (1 / 2)) ^ 2 = 1 - Real.cos (ψ * (1 / 2)) ^ 2 := by
  linear_combination Real.sin_sq_add_cos_sq (ψ * (1 / 2))

private lemma hasDerivAt_div_halfDenomPow {num : ℝ → ℝ} {num' : ℝ} {k : ℕ} (hk : 1 ≤ k) {ψ : ℝ}
    (hnum : HasDerivAt num num' ψ) :
    HasDerivAt (fun t ↦ num t / halfDenom t ^ k)
      ((num' * halfDenom ψ - num ψ * (k : ℝ) * Real.sin (ψ / 2) * Real.cos (ψ / 2)) /
        halfDenom ψ ^ (k + 1)) ψ := by
  have hpow : HasDerivAt (fun t ↦ halfDenom t ^ k)
      ((k : ℝ) * halfDenom ψ ^ (k - 1) * (Real.sin (ψ / 2) * Real.cos (ψ / 2))) ψ :=
    (hasDerivAt_halfDenom ψ).pow k
  have hdiv := hnum.div hpow (pow_ne_zero k (halfDenom_ne_zero ψ))
  convert hdiv using 1
  have hd : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
  have hpow_split : halfDenom ψ ^ k = halfDenom ψ ^ (k - 1) * halfDenom ψ := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]; rw [pow_succ]
  have hpow_succ : halfDenom ψ ^ (k + 1) = halfDenom ψ ^ (k - 1) * halfDenom ψ ^ 2 := by
    conv_lhs => rw [show k + 1 = (k - 1) + 2 by omega]; rw [pow_add]
  rw [hpow_split, hpow_succ]
  have hne1 : halfDenom ψ ^ (k - 1) ≠ 0 := pow_ne_zero _ hd
  field_simp [hd, hne1]

private noncomputable def w1x (ψ : ℝ) : ℝ := Real.sin (ψ / 2) / (2 * halfDenom ψ)
private noncomputable def w1y (ψ : ℝ) : ℝ := -Real.cos (ψ / 2) / 6
private noncomputable def om1 (ψ : ℝ) : ℝ := -halfDenom ψ / 6

private noncomputable def w2x (ψ : ℝ) : ℝ := -Real.sin (ψ / 2) / (2 * halfDenom ψ)
private noncomputable def w2y (ψ : ℝ) : ℝ := -Real.cos (ψ / 2) / 6
private noncomputable def om2 (ψ : ℝ) : ℝ := -halfDenom ψ / 6

private noncomputable def w3x (_ψ : ℝ) : ℝ := 0
private noncomputable def w3y (ψ : ℝ) : ℝ :=
  Real.sin (ψ / 2) * (1 - 2 * Real.cos (ψ / 2) ^ 2) / (6 * halfDenom ψ)
private noncomputable def om3 (ψ : ℝ) : ℝ := -Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3

private noncomputable def w4x (ψ : ℝ) : ℝ :=
  Real.sin (ψ / 2) * (-1 + 5 * Real.cos (ψ / 2) ^ 2) / (36 * halfDenom ψ)
private noncomputable def w4y (ψ : ℝ) : ℝ :=
  Real.cos (ψ / 2) * (12 - 17 * Real.cos (ψ / 2) ^ 2 + 4 * Real.cos (ψ / 2) ^ 4) /
    (12 * halfDenom ψ ^ 2)
private noncomputable def om4 (ψ : ℝ) : ℝ := (1 - 2 * Real.cos (ψ / 2) ^ 2) / 6

private noncomputable def w5x (ψ : ℝ) : ℝ := w4x ψ
private noncomputable def w5y (ψ : ℝ) : ℝ := -w4y ψ
private noncomputable def om5 (ψ : ℝ) : ℝ := -om4 ψ

private noncomputable def w6x (ψ : ℝ) : ℝ :=
  Real.cos (ψ / 2) * (-20 + 29 * Real.cos (ψ / 2) ^ 2 - 5 * Real.cos (ψ / 2) ^ 4) /
    (36 * halfDenom ψ ^ 2)
private noncomputable def w6y (ψ : ℝ) : ℝ :=
  Real.sin (ψ / 2) *
      (-292 + 830 * Real.cos (ψ / 2) ^ 2 - 366 * Real.cos (ψ / 2) ^ 4 +
        56 * Real.cos (ψ / 2) ^ 6 + 5 * Real.cos (ψ / 2) ^ 8) /
    (216 * halfDenom ψ ^ 3)
private noncomputable def om6 (ψ : ℝ) : ℝ := Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3

private noncomputable def w7x (_ψ : ℝ) : ℝ := 0
private noncomputable def w7y (ψ : ℝ) : ℝ :=
  Real.sin (ψ / 2) *
      (284 - 790 * Real.cos (ψ / 2) ^ 2 + 372 * Real.cos (ψ / 2) ^ 4 -
        88 * Real.cos (ψ / 2) ^ 6 + 5 * Real.cos (ψ / 2) ^ 8) /
    (216 * halfDenom ψ ^ 3)
private noncomputable def om7 (ψ : ℝ) : ℝ := -Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3

private noncomputable def w8x (ψ : ℝ) : ℝ := w7x ψ
private noncomputable def w8y (ψ : ℝ) : ℝ := w7y ψ
private noncomputable def om8 (ψ : ℝ) : ℝ := om7 ψ

private noncomputable def w9x (ψ : ℝ) : ℝ := -w6x ψ
private noncomputable def w9y (ψ : ℝ) : ℝ := w6y ψ
private noncomputable def om9 (ψ : ℝ) : ℝ := om6 ψ

private noncomputable def w10x (ψ : ℝ) : ℝ :=
  Real.sin (ψ / 2) *
      (1012 - 3166 * Real.cos (ψ / 2) ^ 2 + 778 * Real.cos (ψ / 2) ^ 4 -
        212 * Real.cos (ψ / 2) ^ 6 + 11 * Real.cos (ψ / 2) ^ 8 - 5 * Real.cos (ψ / 2) ^ 10) /
    (1296 * halfDenom ψ ^ 3)
private noncomputable def w10y (ψ : ℝ) : ℝ :=
  Real.cos (ψ / 2) *
      (-2888 + 4800 * Real.cos (ψ / 2) ^ 2 - 2326 * Real.cos (ψ / 2) ^ 4 +
        628 * Real.cos (ψ / 2) ^ 6 + 60 * Real.cos (ψ / 2) ^ 8 - 25 * Real.cos (ψ / 2) ^ 10) /
    (432 * halfDenom ψ ^ 4)
private noncomputable def om10 (ψ : ℝ) : ℝ := (-1 + 2 * Real.cos (ψ / 2) ^ 2) / 6

private lemma hasDerivAt_w1x (ψ : ℝ) :
    HasDerivAt w1x (Real.cos (ψ / 2) ^ 3 / (4 * halfDenom ψ ^ 2)) ψ := by
  have heq : w1x = fun t ↦ (Real.sin (t / 2) / 2) / halfDenom t ^ 1 := by
    ext t; dsimp [w1x]; rw [pow_one]; ring
  rw [heq]
  convert hasDerivAt_div_halfDenomPow (le_rfl) ((hasDerivAt_halfSin ψ).div_const 2) using 1
  have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
  dsimp [halfDenom] at hdne ⊢; field_simp [hdne]
  rw [sin_sq_eq]; ring

private lemma hasDerivAt_w1y (ψ : ℝ) : HasDerivAt w1y (Real.sin (ψ / 2) / 12) ψ := by
  convert ((hasDerivAt_halfCos ψ).neg).div_const 6 using 1
  · ext t; dsimp [w1y]
  · ring

private lemma hasDerivAt_om1 (ψ : ℝ) :
    HasDerivAt om1 (-Real.sin (ψ / 2) * Real.cos (ψ / 2) / 6) ψ := by
  convert ((hasDerivAt_halfDenom ψ).neg).div_const 6 using 1
  · ext t; dsimp [om1]
  · ring

private lemma hasDerivAt_w2x (ψ : ℝ) :
    HasDerivAt w2x (-Real.cos (ψ / 2) ^ 3 / (4 * halfDenom ψ ^ 2)) ψ := by
  have heq : w2x = fun t ↦ -w1x t := by ext t; dsimp [w2x, w1x]; ring
  rw [heq]; convert (hasDerivAt_w1x ψ).neg using 1; ring

private lemma hasDerivAt_w2y (ψ : ℝ) : HasDerivAt w2y (Real.sin (ψ / 2) / 12) ψ :=
  hasDerivAt_w1y ψ

private lemma hasDerivAt_om2 (ψ : ℝ) :
    HasDerivAt om2 (-Real.sin (ψ / 2) * Real.cos (ψ / 2) / 6) ψ :=
  hasDerivAt_om1 ψ

private lemma hasDerivAt_w3y (ψ : ℝ) :
    HasDerivAt w3y
      (Real.cos (ψ / 2) * (8 - 11 * Real.cos (ψ / 2) ^ 2 + 2 * Real.cos (ψ / 2) ^ 4) /
        (12 * halfDenom ψ ^ 2)) ψ := by
  have heq : w3y = fun t ↦
      (Real.sin (t / 2) * (1 - 2 * Real.cos (t / 2) ^ 2) / 6) / halfDenom t ^ 1 := by
    ext t; dsimp [w3y]; rw [pow_one]; ring
  rw [heq]
  have hp := (hasDerivAt_const ψ (1 : ℝ)).sub (((hasDerivAt_halfCos ψ).pow 2).const_mul 2)
  convert hasDerivAt_div_halfDenomPow (le_rfl) (((hasDerivAt_halfSin ψ).mul hp).div_const 6)
    using 1
  have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
  dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring_nf; rw [sin_half_mul_sq]; ring

private lemma hasDerivAt_om3 (ψ : ℝ) :
    HasDerivAt om3 ((1 - 2 * Real.cos (ψ / 2) ^ 2) / 6) ψ := by
  convert (((hasDerivAt_halfSin ψ).neg).mul (hasDerivAt_halfCos ψ)).div_const 3 using 1
  · ext t; dsimp [om3]
  · dsimp; ring_nf; rw [sin_sq_eq]; ring

private lemma hasDerivAt_w4x (ψ : ℝ) :
    HasDerivAt w4x
      (Real.cos (ψ / 2) * (-20 + 29 * Real.cos (ψ / 2) ^ 2 - 5 * Real.cos (ψ / 2) ^ 4) /
        (72 * halfDenom ψ ^ 2)) ψ := by
  have heq : w4x = fun t ↦
      (Real.sin (t / 2) * (-1 + 5 * Real.cos (t / 2) ^ 2) / 36) / halfDenom t ^ 1 := by
    ext t; dsimp [w4x]; rw [pow_one]; ring
  rw [heq]
  have hp := (hasDerivAt_const ψ (-1 : ℝ)).add (((hasDerivAt_halfCos ψ).pow 2).const_mul 5)
  convert hasDerivAt_div_halfDenomPow (le_rfl) (((hasDerivAt_halfSin ψ).mul hp).div_const 36)
    using 1
  have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
  dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring_nf; rw [sin_half_mul_sq]; ring

private lemma hasDerivAt_w4y (ψ : ℝ) :
    HasDerivAt w4y
      (Real.sin (ψ / 2) * (-24 + 66 * Real.cos (ψ / 2) ^ 2 - 23 * Real.cos (ψ / 2) ^ 4 +
          4 * Real.cos (ψ / 2) ^ 6) /
        (24 * halfDenom ψ ^ 3)) ψ := by
  have heq : w4y = fun t ↦
      (Real.cos (t / 2) * (12 - 17 * Real.cos (t / 2) ^ 2 + 4 * Real.cos (t / 2) ^ 4) / 12) /
        halfDenom t ^ 2 := by
    ext t; dsimp [w4y]; ring
  rw [heq]
  have hc := hasDerivAt_halfCos ψ
  have hp := ((hasDerivAt_const ψ (12 : ℝ)).sub ((hc.pow 2).const_mul 17)).add
    ((hc.pow 4).const_mul 4)
  convert hasDerivAt_div_halfDenomPow (by decide : 1 ≤ 2) ((hc.mul hp).div_const 12) using 1
  have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
  dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring

private lemma hasDerivAt_om4 (ψ : ℝ) :
    HasDerivAt om4 (Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3) ψ := by
  have hp := (hasDerivAt_const ψ (1 : ℝ)).sub (((hasDerivAt_halfCos ψ).pow 2).const_mul 2)
  convert hp.div_const 6 using 1
  · ext t; dsimp [om4]
  · ring

private lemma hasDerivAt_w6x (ψ : ℝ) :
    HasDerivAt w6x
      (Real.sin (ψ / 2) * (40 - 114 * Real.cos (ψ / 2) ^ 2 + 21 * Real.cos (ψ / 2) ^ 4 -
          5 * Real.cos (ψ / 2) ^ 6) /
        (72 * halfDenom ψ ^ 3)) ψ := by
  have heq : w6x = fun t ↦
      (Real.cos (t / 2) * (-20 + 29 * Real.cos (t / 2) ^ 2 - 5 * Real.cos (t / 2) ^ 4) / 36) /
        halfDenom t ^ 2 := by
    ext t; dsimp [w6x]; ring
  rw [heq]
  have hc := hasDerivAt_halfCos ψ
  have hp := ((hasDerivAt_const ψ (-20 : ℝ)).add ((hc.pow 2).const_mul 29)).sub
    ((hc.pow 4).const_mul 5)
  convert hasDerivAt_div_halfDenomPow (by decide : 1 ≤ 2) ((hc.mul hp).div_const 36) using 1
  have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
  dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring

private lemma hasDerivAt_w6y (ψ : ℝ) :
    HasDerivAt w6y
      (Real.cos (ψ / 2) * (-2152 + 3128 * Real.cos (ψ / 2) ^ 2 - 1110 * Real.cos (ψ / 2) ^ 4 +
          338 * Real.cos (ψ / 2) ^ 6 + 44 * Real.cos (ψ / 2) ^ 8 - 15 * Real.cos (ψ / 2) ^ 10) /
        (432 * halfDenom ψ ^ 4)) ψ := by
  have heq : w6y = fun t ↦
      (Real.sin (t / 2) *
          (-292 + 830 * Real.cos (t / 2) ^ 2 - 366 * Real.cos (t / 2) ^ 4 +
            56 * Real.cos (t / 2) ^ 6 + 5 * Real.cos (t / 2) ^ 8) / 216) /
        halfDenom t ^ 3 := by
    ext t; dsimp [w6y]; ring
  rw [heq]
  have hc := hasDerivAt_halfCos ψ
  have hp := ((((hasDerivAt_const ψ (-292 : ℝ)).add ((hc.pow 2).const_mul 830)).sub
    ((hc.pow 4).const_mul 366)).add ((hc.pow 6).const_mul 56)).add ((hc.pow 8).const_mul 5)
  convert hasDerivAt_div_halfDenomPow (by decide : 1 ≤ 3)
    (((hasDerivAt_halfSin ψ).mul hp).div_const 216) using 1
  have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
  dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring_nf; rw [sin_half_mul_sq]; ring

private lemma hasDerivAt_om6 (ψ : ℝ) :
    HasDerivAt om6 ((-1 + 2 * Real.cos (ψ / 2) ^ 2) / 6) ψ := by
  have heq : om6 = fun t ↦ -om3 t := by ext t; dsimp [om6, om3]; ring
  rw [heq]; convert (hasDerivAt_om3 ψ).neg using 1; ring

/-- Bisector-frame representation of `copepodF1`. -/
theorem copepodF1_eq_bisectorVF :
    copepodF1 =
      bisectorVF
        (fun ψ ↦ Real.sin (ψ / 2) / (2 * (2 - Real.cos (ψ / 2) ^ 2)))
        (fun ψ ↦ -Real.cos (ψ / 2) / 6)
        (fun ψ ↦ -(2 - Real.cos (ψ / 2) ^ 2) / 6)
        1
        0 := by
  ext q : 1
  have hcomp := copepodF1_bisector_components q
  have hcd := cos_sub_three_eq (q 3 - q 4)
  have hdne : halfDenom (q 3 - q 4) ≠ 0 := halfDenom_ne_zero (q 3 - q 4)
  have hwx : -Real.sin ((q 3 - q 4) / 2) / (Real.cos (q 3 - q 4) - 3) =
      Real.sin ((q 3 - q 4) / 2) / (2 * (2 - Real.cos ((q 3 - q 4) / 2) ^ 2)) := by
    rw [hcd]; dsimp [halfDenom] at hdne ⊢; field_simp [hdne]
  apply state5_ext
  · rw [hcomp.1, bisectorVF_apply_zero, hwx]
  · rw [hcomp.2, bisectorVF_apply_one, hwx]
  · rw [copepodF1_apply_two, bisectorVF_apply_two, hcd]; dsimp [halfDenom]; ring
  · rfl
  · rfl

/-- Bisector-frame representation of `copepodF2`. -/
theorem copepodF2_eq_bisectorVF :
    copepodF2 =
      bisectorVF
        (fun ψ ↦ -Real.sin (ψ / 2) / (2 * (2 - Real.cos (ψ / 2) ^ 2)))
        (fun ψ ↦ -Real.cos (ψ / 2) / 6)
        (fun ψ ↦ -(2 - Real.cos (ψ / 2) ^ 2) / 6)
        0
        1 := by
  ext q : 1
  have hcomp := copepodF2_bisector_components q
  have hcd := cos_sub_three_eq (q 3 - q 4)
  have hdne : halfDenom (q 3 - q 4) ≠ 0 := halfDenom_ne_zero (q 3 - q 4)
  have hwx : Real.sin ((q 3 - q 4) / 2) / (Real.cos (q 3 - q 4) - 3) =
      -Real.sin ((q 3 - q 4) / 2) / (2 * (2 - Real.cos ((q 3 - q 4) / 2) ^ 2)) := by
    rw [hcd]; dsimp [halfDenom] at hdne ⊢; field_simp [hdne]
  apply state5_ext
  · rw [hcomp.1, bisectorVF_apply_zero, hwx]
  · rw [hcomp.2, bisectorVF_apply_one, hwx]
  · rw [copepodF2_apply_two, bisectorVF_apply_two, hcd]; dsimp [halfDenom]; ring
  · rfl
  · rfl

private lemma lieBracket_bisectorVF_eq_of_components
    {wx₁ wy₁ ω₁ wx₂ wy₂ ω₂ wx₃ wy₃ ω₃ : ℝ → ℝ} (a₁ b₁ : ℝ)
    (hwx₁ : ∀ ψ, DifferentiableAt ℝ wx₁ ψ) (hwy₁ : ∀ ψ, DifferentiableAt ℝ wy₁ ψ)
    (hω₁ : ∀ ψ, DifferentiableAt ℝ ω₁ ψ) (hwx₂ : ∀ ψ, DifferentiableAt ℝ wx₂ ψ)
    (hwy₂ : ∀ ψ, DifferentiableAt ℝ wy₂ ψ) (hω₂ : ∀ ψ, DifferentiableAt ℝ ω₂ ψ)
    (hx : ∀ ψ, -(((a₁ + b₁) / 2 + ω₁ ψ) * wy₂ ψ) + (a₁ - b₁) * deriv wx₂ ψ + ω₂ ψ * wy₁ ψ =
      wx₃ ψ)
    (hy : ∀ ψ, ((a₁ + b₁) / 2 + ω₁ ψ) * wx₂ ψ + (a₁ - b₁) * deriv wy₂ ψ - ω₂ ψ * wx₁ ψ =
      wy₃ ψ)
    (hω : ∀ ψ, (a₁ - b₁) * deriv ω₂ ψ = ω₃ ψ) :
    VectorField.lieBracket ℝ (bisectorVF wx₁ wy₁ ω₁ a₁ b₁) (bisectorVF wx₂ wy₂ ω₂ 0 0) =
      bisectorVF wx₃ wy₃ ω₃ 0 0 := by
  ext q : 1
  rw [lieBracket_bisectorVF a₁ b₁ q (hwx₁ _) (hwy₁ _) (hω₁ _) (hwx₂ _) (hwy₂ _) (hω₂ _)]
  have h1 : (fun ψ ↦ -(((a₁ + b₁) / 2 + ω₁ ψ) * wy₂ ψ) +
      (a₁ - b₁) * deriv wx₂ ψ + ω₂ ψ * wy₁ ψ) = wx₃ := funext hx
  have h2 : (fun ψ ↦ ((a₁ + b₁) / 2 + ω₁ ψ) * wx₂ ψ +
      (a₁ - b₁) * deriv wy₂ ψ - ω₂ ψ * wx₁ ψ) = wy₃ := funext hy
  have h3 : (fun ψ ↦ (a₁ - b₁) * deriv ω₂ ψ) = ω₃ := funext hω
  rw [h1, h2, h3]

/-- Closed-form bisector-frame representation of `copepodF3 = [F₁, F₂]`. -/
theorem copepodF3_eq_bisectorVF :
    copepodF3 =
      bisectorVF
        (fun _ ↦ 0)
        (fun ψ ↦
          Real.sin (ψ / 2) * (1 - 2 * Real.cos (ψ / 2) ^ 2) /
            (6 * (2 - Real.cos (ψ / 2) ^ 2)))
        (fun ψ ↦ -Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3)
        0
        0 := by
  ext q : 1
  change VectorField.lieBracket ℝ copepodF1 copepodF2 q = bisectorVF w3x w3y om3 0 0 q
  have hf1 : copepodF1 = bisectorVF w1x w1y om1 1 0 := copepodF1_eq_bisectorVF
  have hf2 : copepodF2 = bisectorVF w2x w2y om2 0 1 := copepodF2_eq_bisectorVF
  rw [hf1, hf2, lieBracket_bisectorVF_general 1 0 0 1 q
    (hasDerivAt_w1x _).differentiableAt (hasDerivAt_w1y _).differentiableAt
    (hasDerivAt_om1 _).differentiableAt (hasDerivAt_w2x _).differentiableAt
    (hasDerivAt_w2y _).differentiableAt (hasDerivAt_om2 _).differentiableAt]
  congr 1
  · ext ψ
    rw [(hasDerivAt_w1x ψ).deriv, (hasDerivAt_w2x ψ).deriv]
    dsimp [w1x, w1y, om1, w2x, w2y, om2, w3x]; ring
  · ext ψ
    rw [(hasDerivAt_w1y ψ).deriv, (hasDerivAt_w2y ψ).deriv]
    dsimp [w1x, w1y, om1, w2x, w2y, om2, w3y]
    have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
    dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring
  · ext ψ
    rw [(hasDerivAt_om1 ψ).deriv, (hasDerivAt_om2 ψ).deriv]; dsimp [om3]; ring

/-- Closed-form bisector-frame representation of `copepodF4 = [F₁, F₃]`. -/
theorem copepodF4_eq_bisectorVF :
    copepodF4 =
      bisectorVF
        (fun ψ ↦
          Real.sin (ψ / 2) * (-1 + 5 * Real.cos (ψ / 2) ^ 2) /
            (36 * (2 - Real.cos (ψ / 2) ^ 2)))
        (fun ψ ↦
          Real.cos (ψ / 2) * (12 - 17 * Real.cos (ψ / 2) ^ 2 + 4 * Real.cos (ψ / 2) ^ 4) /
            (12 * (2 - Real.cos (ψ / 2) ^ 2) ^ 2))
        (fun ψ ↦ (1 - 2 * Real.cos (ψ / 2) ^ 2) / 6)
        0
        0 := by
  change VectorField.lieBracket ℝ copepodF1 copepodF3 = bisectorVF w4x w4y om4 0 0
  have hf1 : copepodF1 = bisectorVF w1x w1y om1 1 0 := copepodF1_eq_bisectorVF
  have hf3 : copepodF3 = bisectorVF w3x w3y om3 0 0 := copepodF3_eq_bisectorVF
  rw [hf1, hf3]
  refine lieBracket_bisectorVF_eq_of_components 1 0
    (fun ψ ↦ (hasDerivAt_w1x ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_w1y ψ).differentiableAt)
    (fun ψ ↦ (hasDerivAt_om1 ψ).differentiableAt) (fun _ ↦ differentiableAt_const (0 : ℝ))
    (fun ψ ↦ (hasDerivAt_w3y ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_om3 ψ).differentiableAt)
    ?_ ?_ ?_
  · intro ψ
    rw [show deriv w3x ψ = 0 from deriv_const ψ (0 : ℝ)]
    dsimp [w1x, w1y, om1, w3y, om3, w4x]
    have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
    dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring
  · intro ψ
    rw [(hasDerivAt_w3y ψ).deriv]
    dsimp [w1x, w1y, om1, w3x, w3y, om3, w4y]
    have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
    dsimp [halfDenom] at hdne ⊢; field_simp [hdne]
    simp only [sin_sq_eq]; ring
  · intro ψ
    rw [(hasDerivAt_om3 ψ).deriv]; dsimp [om4]; ring

/-- Closed-form bisector-frame representation of `copepodF5 = [F₂, F₃]`. -/
theorem copepodF5_eq_bisectorVF :
    copepodF5 =
      bisectorVF
        (fun ψ ↦
          Real.sin (ψ / 2) * (-1 + 5 * Real.cos (ψ / 2) ^ 2) /
            (36 * (2 - Real.cos (ψ / 2) ^ 2)))
        (fun ψ ↦
          -Real.cos (ψ / 2) * (12 - 17 * Real.cos (ψ / 2) ^ 2 + 4 * Real.cos (ψ / 2) ^ 4) /
            (12 * (2 - Real.cos (ψ / 2) ^ 2) ^ 2))
        (fun ψ ↦ (-1 + 2 * Real.cos (ψ / 2) ^ 2) / 6)
        0
        0 := by
  have hmain : VectorField.lieBracket ℝ copepodF2 copepodF3 = bisectorVF w5x w5y om5 0 0 := by
    have hf2 : copepodF2 = bisectorVF w2x w2y om2 0 1 := copepodF2_eq_bisectorVF
    have hf3 : copepodF3 = bisectorVF w3x w3y om3 0 0 := copepodF3_eq_bisectorVF
    rw [hf2, hf3]
    refine lieBracket_bisectorVF_eq_of_components 0 1
      (fun ψ ↦ (hasDerivAt_w2x ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_w2y ψ).differentiableAt)
      (fun ψ ↦ (hasDerivAt_om2 ψ).differentiableAt) (fun _ ↦ differentiableAt_const (0 : ℝ))
      (fun ψ ↦ (hasDerivAt_w3y ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_om3 ψ).differentiableAt)
      ?_ ?_ ?_
    · intro ψ
      rw [show deriv w3x ψ = 0 from deriv_const ψ (0 : ℝ)]
      dsimp [w2x, w2y, om2, w3y, om3, w5x, w4x]
      have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
      dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring
    · intro ψ
      rw [(hasDerivAt_w3y ψ).deriv]
      dsimp [w2x, w2y, om2, w3x, w3y, om3, w5y, w4y]
      have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
      dsimp [halfDenom] at hdne ⊢; field_simp [hdne]
      simp only [sin_sq_eq]; ring
    · intro ψ
      rw [(hasDerivAt_om3 ψ).deriv]; dsimp [om5, om4]; ring
  convert hmain using 2
  · rfl
  · rfl
  · ext ψ; dsimp [w5y, w4y, halfDenom]; ring
  · ext ψ; dsimp [om5, om4]; ring

/-- Closed-form bisector-frame representation of `copepodF6 = [F₁, F₄]`. -/
theorem copepodF6_eq_bisectorVF :
    copepodF6 =
      bisectorVF
        (fun ψ ↦
          Real.cos (ψ / 2) * (-20 + 29 * Real.cos (ψ / 2) ^ 2 - 5 * Real.cos (ψ / 2) ^ 4) /
            (36 * (2 - Real.cos (ψ / 2) ^ 2) ^ 2))
        (fun ψ ↦
          Real.sin (ψ / 2) *
              (-292 + 830 * Real.cos (ψ / 2) ^ 2 - 366 * Real.cos (ψ / 2) ^ 4 +
                56 * Real.cos (ψ / 2) ^ 6 + 5 * Real.cos (ψ / 2) ^ 8) /
            (216 * (2 - Real.cos (ψ / 2) ^ 2) ^ 3))
        (fun ψ ↦ Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3)
        0
        0 := by
  change VectorField.lieBracket ℝ copepodF1 copepodF4 = bisectorVF w6x w6y om6 0 0
  have hf1 : copepodF1 = bisectorVF w1x w1y om1 1 0 := copepodF1_eq_bisectorVF
  have hf4 : copepodF4 = bisectorVF w4x w4y om4 0 0 := copepodF4_eq_bisectorVF
  rw [hf1, hf4]
  refine lieBracket_bisectorVF_eq_of_components 1 0
    (fun ψ ↦ (hasDerivAt_w1x ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_w1y ψ).differentiableAt)
    (fun ψ ↦ (hasDerivAt_om1 ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_w4x ψ).differentiableAt)
    (fun ψ ↦ (hasDerivAt_w4y ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_om4 ψ).differentiableAt)
    ?_ ?_ ?_
  · intro ψ
    rw [(hasDerivAt_w4x ψ).deriv]
    dsimp [w1x, w1y, om1, w4x, w4y, om4, w6x]
    have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
    dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring
  · intro ψ
    rw [(hasDerivAt_w4y ψ).deriv]
    dsimp [w1x, w1y, om1, w4x, w4y, om4, w6y]
    have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
    dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring
  · intro ψ
    rw [(hasDerivAt_om4 ψ).deriv]; dsimp [om6]; ring

private lemma hasDerivAt_w5x (ψ : ℝ) :
    HasDerivAt w5x
      (Real.cos (ψ / 2) * (-20 + 29 * Real.cos (ψ / 2) ^ 2 - 5 * Real.cos (ψ / 2) ^ 4) /
        (72 * halfDenom ψ ^ 2)) ψ :=
  hasDerivAt_w4x ψ

private lemma hasDerivAt_w5y (ψ : ℝ) :
    HasDerivAt w5y
      (-(Real.sin (ψ / 2) * (-24 + 66 * Real.cos (ψ / 2) ^ 2 - 23 * Real.cos (ψ / 2) ^ 4 +
          4 * Real.cos (ψ / 2) ^ 6) /
        (24 * halfDenom ψ ^ 3))) ψ :=
  (hasDerivAt_w4y ψ).neg

private lemma hasDerivAt_om5 (ψ : ℝ) :
    HasDerivAt om5 (-(Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3)) ψ :=
  (hasDerivAt_om4 ψ).neg

/-- Closed-form bisector-frame representation of `copepodF7 = [F₁, F₅]`. -/
theorem copepodF7_eq_bisectorVF :
    copepodF7 =
      bisectorVF
        (fun _ ↦ 0)
        (fun ψ ↦
          Real.sin (ψ / 2) *
              (284 - 790 * Real.cos (ψ / 2) ^ 2 + 372 * Real.cos (ψ / 2) ^ 4 -
                88 * Real.cos (ψ / 2) ^ 6 + 5 * Real.cos (ψ / 2) ^ 8) /
            (216 * (2 - Real.cos (ψ / 2) ^ 2) ^ 3))
        (fun ψ ↦ -Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3)
        0
        0 := by
  change VectorField.lieBracket ℝ copepodF1 copepodF5 = bisectorVF w7x w7y om7 0 0
  have hf1 : copepodF1 = bisectorVF w1x w1y om1 1 0 := copepodF1_eq_bisectorVF
  have hf5 : copepodF5 = bisectorVF w5x w5y om5 0 0 := by
    rw [copepodF5_eq_bisectorVF]
    congr 1 <;> (ext ψ; dsimp [w5y, w4y, om5, om4, halfDenom]; ring)
  rw [hf1, hf5]
  refine lieBracket_bisectorVF_eq_of_components 1 0
    (fun ψ ↦ (hasDerivAt_w1x ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_w1y ψ).differentiableAt)
    (fun ψ ↦ (hasDerivAt_om1 ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_w5x ψ).differentiableAt)
    (fun ψ ↦ (hasDerivAt_w5y ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_om5 ψ).differentiableAt)
    ?_ ?_ ?_
  · intro ψ
    rw [(hasDerivAt_w5x ψ).deriv]
    dsimp [w1x, w1y, om1, w5x, w5y, om5, w4x, w4y, om4, w7x]
    have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
    dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring
  · intro ψ
    rw [(hasDerivAt_w5y ψ).deriv]
    dsimp [w1x, w1y, om1, w5x, w5y, om5, w4x, w4y, om4, w7y]
    have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
    dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring
  · intro ψ
    rw [(hasDerivAt_om5 ψ).deriv]; dsimp [om7]; ring

/-- Closed-form bisector-frame representation of `copepodF8 = [F₂, F₄]`, showing `F₈ = F₇`. -/
theorem copepodF8_eq_bisectorVF :
    copepodF8 =
      bisectorVF
        (fun _ ↦ 0)
        (fun ψ ↦
          Real.sin (ψ / 2) *
              (284 - 790 * Real.cos (ψ / 2) ^ 2 + 372 * Real.cos (ψ / 2) ^ 4 -
                88 * Real.cos (ψ / 2) ^ 6 + 5 * Real.cos (ψ / 2) ^ 8) /
            (216 * (2 - Real.cos (ψ / 2) ^ 2) ^ 3))
        (fun ψ ↦ -Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3)
        0
        0 := by
  change VectorField.lieBracket ℝ copepodF2 copepodF4 = bisectorVF w8x w8y om8 0 0
  have hf2 : copepodF2 = bisectorVF w2x w2y om2 0 1 := copepodF2_eq_bisectorVF
  have hf4 : copepodF4 = bisectorVF w4x w4y om4 0 0 := copepodF4_eq_bisectorVF
  rw [hf2, hf4]
  refine lieBracket_bisectorVF_eq_of_components 0 1
    (fun ψ ↦ (hasDerivAt_w2x ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_w2y ψ).differentiableAt)
    (fun ψ ↦ (hasDerivAt_om2 ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_w4x ψ).differentiableAt)
    (fun ψ ↦ (hasDerivAt_w4y ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_om4 ψ).differentiableAt)
    ?_ ?_ ?_
  · intro ψ
    rw [(hasDerivAt_w4x ψ).deriv]
    dsimp [w2x, w2y, om2, w4x, w4y, om4, w8x, w7x]
    have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
    dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring
  · intro ψ
    rw [(hasDerivAt_w4y ψ).deriv]
    dsimp [w2x, w2y, om2, w4x, w4y, om4, w8y, w7y]
    have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
    dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring
  · intro ψ
    rw [(hasDerivAt_om4 ψ).deriv]; dsimp [om8, om7]; ring

/-- Closed-form bisector-frame representation of `copepodF9 = [F₂, F₅]`. -/
theorem copepodF9_eq_bisectorVF :
    copepodF9 =
      bisectorVF
        (fun ψ ↦
          Real.cos (ψ / 2) * (20 - 29 * Real.cos (ψ / 2) ^ 2 + 5 * Real.cos (ψ / 2) ^ 4) /
            (36 * (2 - Real.cos (ψ / 2) ^ 2) ^ 2))
        (fun ψ ↦
          Real.sin (ψ / 2) *
              (-292 + 830 * Real.cos (ψ / 2) ^ 2 - 366 * Real.cos (ψ / 2) ^ 4 +
                56 * Real.cos (ψ / 2) ^ 6 + 5 * Real.cos (ψ / 2) ^ 8) /
            (216 * (2 - Real.cos (ψ / 2) ^ 2) ^ 3))
        (fun ψ ↦ Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3)
        0
        0 := by
  have hmain : VectorField.lieBracket ℝ copepodF2 copepodF5 = bisectorVF w9x w9y om9 0 0 := by
    have hf2 : copepodF2 = bisectorVF w2x w2y om2 0 1 := copepodF2_eq_bisectorVF
    have hf5 : copepodF5 = bisectorVF w5x w5y om5 0 0 := by
      rw [copepodF5_eq_bisectorVF]
      congr 1 <;> (ext ψ; dsimp [w5y, w4y, om5, om4, halfDenom]; ring)
    rw [hf2, hf5]
    refine lieBracket_bisectorVF_eq_of_components 0 1
      (fun ψ ↦ (hasDerivAt_w2x ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_w2y ψ).differentiableAt)
      (fun ψ ↦ (hasDerivAt_om2 ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_w5x ψ).differentiableAt)
      (fun ψ ↦ (hasDerivAt_w5y ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_om5 ψ).differentiableAt)
      ?_ ?_ ?_
    · intro ψ
      rw [(hasDerivAt_w5x ψ).deriv]
      dsimp [w2x, w2y, om2, w5x, w5y, om5, w4x, w4y, om4, w9x, w6x]
      have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
      dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring
    · intro ψ
      rw [(hasDerivAt_w5y ψ).deriv]
      dsimp [w2x, w2y, om2, w5x, w5y, om5, w4x, w4y, om4, w9y, w6y]
      have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
      dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring
    · intro ψ
      rw [(hasDerivAt_om5 ψ).deriv]; dsimp [om9, om6]; ring
  convert hmain using 2
  · rfl
  · ext ψ; dsimp [w9x, w6x, halfDenom]; ring
  · rfl
  · rfl

/-- Closed-form bisector-frame representation of `copepodF10 = [F₁, F₆]`. -/
theorem copepodF10_eq_bisectorVF :
    copepodF10 =
      bisectorVF
        (fun ψ ↦
          Real.sin (ψ / 2) *
              (1012 - 3166 * Real.cos (ψ / 2) ^ 2 + 778 * Real.cos (ψ / 2) ^ 4 -
                212 * Real.cos (ψ / 2) ^ 6 + 11 * Real.cos (ψ / 2) ^ 8 -
                5 * Real.cos (ψ / 2) ^ 10) /
            (1296 * (2 - Real.cos (ψ / 2) ^ 2) ^ 3))
        (fun ψ ↦
          Real.cos (ψ / 2) *
              (-2888 + 4800 * Real.cos (ψ / 2) ^ 2 - 2326 * Real.cos (ψ / 2) ^ 4 +
                628 * Real.cos (ψ / 2) ^ 6 + 60 * Real.cos (ψ / 2) ^ 8 -
                25 * Real.cos (ψ / 2) ^ 10) /
            (432 * (2 - Real.cos (ψ / 2) ^ 2) ^ 4))
        (fun ψ ↦ (-1 + 2 * Real.cos (ψ / 2) ^ 2) / 6)
        0
        0 := by
  change VectorField.lieBracket ℝ copepodF1 copepodF6 = bisectorVF w10x w10y om10 0 0
  have hf1 : copepodF1 = bisectorVF w1x w1y om1 1 0 := copepodF1_eq_bisectorVF
  have hf6 : copepodF6 = bisectorVF w6x w6y om6 0 0 := copepodF6_eq_bisectorVF
  rw [hf1, hf6]
  refine lieBracket_bisectorVF_eq_of_components 1 0
    (fun ψ ↦ (hasDerivAt_w1x ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_w1y ψ).differentiableAt)
    (fun ψ ↦ (hasDerivAt_om1 ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_w6x ψ).differentiableAt)
    (fun ψ ↦ (hasDerivAt_w6y ψ).differentiableAt) (fun ψ ↦ (hasDerivAt_om6 ψ).differentiableAt)
    ?_ ?_ ?_
  · intro ψ
    rw [(hasDerivAt_w6x ψ).deriv]
    dsimp [w1x, w1y, om1, w6x, w6y, om6, w10x]
    have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
    dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; ring
  · intro ψ
    rw [(hasDerivAt_w6y ψ).deriv]
    dsimp [w1x, w1y, om1, w6x, w6y, om6, w10y]
    have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
    dsimp [halfDenom] at hdne ⊢; field_simp [hdne]
    simp only [sin_sq_eq]; ring
  · intro ψ
    rw [(hasDerivAt_om6 ψ).deriv]; dsimp [om10]; ring

/-! ### Determinant and singular locus theorems -/

/-- `5 × 5` determinant of five tangent vectors in `EuclideanSpace ℝ (Fin 5)` arranged as
columns. -/
@[expose] noncomputable def frameDet5 (V₁ V₂ V₃ V₄ V₅ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 5 ↦ (![V₁, V₂, V₃, V₄, V₅] j) i)

/-- `4 × 4` determinant of the first four coordinates `(x, y, φ, θ₁)` of four tangent vectors in
`EuclideanSpace ℝ (Fin 5)` arranged as columns. -/
@[expose] noncomputable def top4Det (V₁ V₂ V₃ V₄ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 4 ↦ (![V₁, V₂, V₃, V₄] j) i.castSucc)

private lemma frameDet5_eq_three_block (V₁ V₂ V₃ V₄ V₅ : EuclideanSpace ℝ (Fin 5))
    (h13 : V₁ 3 = 1) (h14 : V₁ 4 = 0) (_h23 : V₂ 3 = 0) (h24 : V₂ 4 = 1)
    (h33 : V₃ 3 = 0) (h34 : V₃ 4 = 0) (h43 : V₄ 3 = 0) (h44 : V₄ 4 = 0)
    (h53 : V₅ 3 = 0) (h54 : V₅ 4 = 0) :
    frameDet5 V₁ V₂ V₃ V₄ V₅ =
      V₃ 0 * (V₄ 1 * V₅ 2 - V₅ 1 * V₄ 2) -
        V₄ 0 * (V₃ 1 * V₅ 2 - V₅ 1 * V₃ 2) +
        V₅ 0 * (V₃ 1 * V₄ 2 - V₄ 1 * V₃ 2) := by
  dsimp [frameDet5]
  rw [Matrix.det_succ_row _ 4]
  simp only [Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, h14, h24, h34, h44, h54, zero_mul, mul_zero, zero_add]
  rw [Matrix.det_succ_row _ 3]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply]
  simp only [Fin.succAbove, Fin.lt_def]
  norm_num
  rw [h13, h33, h43, h53]
  ring

private theorem frameDet5_bisector_basis
    (wx₁ wy₁ ω₁ wx₂ wy₂ ω₂ wx₃ wy₃ ω₃ wx₄ wy₄ ω₄ wx₅ wy₅ ω₅ : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 5)) :
    let ψ := q 3 - q 4
    frameDet5
      (bisectorVF wx₁ wy₁ ω₁ 1 0 q)
      (bisectorVF wx₂ wy₂ ω₂ 0 1 q)
      (bisectorVF wx₃ wy₃ ω₃ 0 0 q)
      (bisectorVF wx₄ wy₄ ω₄ 0 0 q)
      (bisectorVF wx₅ wy₅ ω₅ 0 0 q) =
      wx₃ ψ * (wy₄ ψ * ω₅ ψ - wy₅ ψ * ω₄ ψ) -
        wx₄ ψ * (wy₃ ψ * ω₅ ψ - wy₅ ψ * ω₃ ψ) +
        wx₅ ψ * (wy₃ ψ * ω₄ ψ - wy₄ ψ * ω₃ ψ) := by
  dsimp only
  rw [frameDet5_eq_three_block _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  simp only [bisectorVF_apply_zero, bisectorVF_apply_one, bisectorVF_apply_two]
  set χ := (q 3 + q 4) / 2 + q 2
  set ψ := q 3 - q 4
  have hrot : Real.cos χ ^ 2 + Real.sin χ ^ 2 = 1 := Real.cos_sq_add_sin_sq χ
  linear_combination
    (wx₃ ψ * (wy₄ ψ * ω₅ ψ - wy₅ ψ * ω₄ ψ) -
      wx₄ ψ * (wy₃ ψ * ω₅ ψ - wy₅ ψ * ω₃ ψ) +
      wx₅ ψ * (wy₃ ψ * ω₄ ψ - wy₄ ψ * ω₃ ψ)) * hrot

private lemma copepodF5_bisector_internal : copepodF5 = bisectorVF w5x w5y om5 0 0 := by
  rw [copepodF5_eq_bisectorVF]
  congr 1
  · ext ψ; dsimp [w5y, w4y, halfDenom]; ring
  · ext ψ; dsimp [om5, om4]; ring

private lemma copepodF9_bisector_internal : copepodF9 = bisectorVF w9x w9y om9 0 0 := by
  rw [copepodF9_eq_bisectorVF]
  congr 1
  ext ψ; dsimp [w9x, w6x, halfDenom]; ring

private lemma cos_eq_two_cos_half_sq_sub_one (ψ : ℝ) :
    Real.cos ψ = 2 * Real.cos (ψ / 2) ^ 2 - 1 := by
  conv_lhs => rw [show ψ = ψ / 2 + ψ / 2 by ring]
  rw [Real.cos_add]
  linear_combination -Real.sin_sq_add_cos_sq (ψ / 2)

private lemma cos_two_mul_eq_cos_half (ψ : ℝ) :
    Real.cos (2 * ψ) = 8 * Real.cos (ψ / 2) ^ 4 - 8 * Real.cos (ψ / 2) ^ 2 + 1 := by
  have hcos1 := cos_eq_two_cos_half_sq_sub_one ψ
  conv_lhs => rw [show 2 * ψ = ψ + ψ by ring]
  rw [Real.cos_add, hcos1]
  have hsin1 : Real.sin ψ ^ 2 = 1 - Real.cos ψ ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq ψ
  linear_combination -hsin1 + (Real.cos ψ + 2 * Real.cos (ψ / 2) ^ 2 - 1) * hcos1

/-- Closed-form `5 × 5` determinant of `(F₁, F₂, F₃, F₄, F₅)` (`eq: det1`). Because
`VectorField.lieBracket` uses the differential-geometric sign `[V, W] = DW(V) - DV(W)`,
this determinant equals the negative of the control-convention expression in `eq: det1`. -/
theorem frameDet5_F1_F2_F3_F4_F5 (q : EuclideanSpace ℝ (Fin 5)) :
    frameDet5 (copepodF1 q) (copepodF2 q) (copepodF3 q) (copepodF4 q) (copepodF5 q) =
      Real.sin ((q 3 - q 4) / 2) ^ 4 *
          (25 * Real.cos (2 * (q 3 - q 4)) + 120 * Real.cos (q 3 - q 4) + 79) /
        (5184 * (2 - Real.cos ((q 3 - q 4) / 2) ^ 2) ^ 3) := by
  have hf1 : copepodF1 = bisectorVF w1x w1y om1 1 0 := copepodF1_eq_bisectorVF
  have hf2 : copepodF2 = bisectorVF w2x w2y om2 0 1 := copepodF2_eq_bisectorVF
  have hf3 : copepodF3 = bisectorVF w3x w3y om3 0 0 := copepodF3_eq_bisectorVF
  have hf4 : copepodF4 = bisectorVF w4x w4y om4 0 0 := copepodF4_eq_bisectorVF
  have hf5 : copepodF5 = bisectorVF w5x w5y om5 0 0 := copepodF5_bisector_internal
  rw [hf1, hf2, hf3, hf4, hf5, frameDet5_bisector_basis]
  set ψ := q 3 - q 4
  have hcos1 := cos_eq_two_cos_half_sq_sub_one ψ
  have hcos2 := cos_two_mul_eq_cos_half ψ
  have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
  have hsc : Real.sin (ψ / 2) ^ 2 = 1 - Real.cos (ψ / 2) ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq (ψ / 2)
  dsimp [w3x, w3y, om3, w4x, w4y, om4, w5x, w5y, om5]
  rw [hcos2, hcos1]
  change _ =
    Real.sin (ψ / 2) ^ 4 *
        (25 * (8 * Real.cos (ψ / 2) ^ 4 - 8 * Real.cos (ψ / 2) ^ 2 + 1) +
          120 * (2 * Real.cos (ψ / 2) ^ 2 - 1) + 79) /
      (5184 * halfDenom ψ ^ 3)
  dsimp [halfDenom] at hdne ⊢; field_simp [hdne]
  have hsin4 : Real.sin (ψ / 2) ^ 4 = (1 - Real.cos (ψ / 2) ^ 2) * Real.sin (ψ / 2) ^ 2 := by
    calc Real.sin (ψ / 2) ^ 4 = Real.sin (ψ / 2) ^ 2 * Real.sin (ψ / 2) ^ 2 := by ring
      _ = (1 - Real.cos (ψ / 2) ^ 2) * Real.sin (ψ / 2) ^ 2 := by rw [hsc]
  rw [hsin4]; ring

/-- Characterization of the singular locus `S₁ ∪ S₂` where `(F₁, F₂, F₃, F₄, F₅)` fails to
span the 5-dimensional tangent space (`eq: det1`). -/
theorem frameDet5_F1_F2_F3_F4_F5_eq_zero_iff (q : EuclideanSpace ℝ (Fin 5)) :
    frameDet5 (copepodF1 q) (copepodF2 q) (copepodF3 q) (copepodF4 q) (copepodF5 q) = 0 ↔
      Real.sin ((q 3 - q 4) / 2) = 0 ∨ Real.cos ((q 3 - q 4) / 2) ^ 2 = 1 / 5 := by
  rw [frameDet5_F1_F2_F3_F4_F5]
  set ψ := q 3 - q 4
  have hfac :
      25 * Real.cos (2 * ψ) + 120 * Real.cos ψ + 79 =
        8 * (5 * Real.cos (ψ / 2) ^ 2 - 1) * (5 * Real.cos (ψ / 2) ^ 2 + 2) := by
    rw [cos_two_mul_eq_cos_half ψ, cos_eq_two_cos_half_sq_sub_one ψ]; ring
  have hden : 5184 * (2 - Real.cos (ψ / 2) ^ 2) ^ 3 ≠ 0 := by
    have hp := halfDenom_pos ψ; dsimp [halfDenom] at hp; positivity
  have hpos2 : 5 * Real.cos (ψ / 2) ^ 2 + 2 ≠ 0 := by
    have hsq : 0 ≤ Real.cos (ψ / 2) ^ 2 := sq_nonneg _; linarith
  rw [hfac, div_eq_zero_iff]
  simp only [hden, or_false]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hs4 | hrest
    · exact Or.inl ((pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hs4)
    · rcases mul_eq_zero.mp hrest with h1 | h2
      · rcases mul_eq_zero.mp h1 with h8 | hc
        · norm_num at h8
        · right; linarith
      · exact False.elim (hpos2 h2)
  · rintro (hs | hc)
    · rw [hs]; ring
    · have hc1 : 5 * Real.cos (ψ / 2) ^ 2 - 1 = 0 := by linarith
      rw [hc1]; ring

/-! ### Singular stratum `S₁`: `cos²(ψ/2) = 1/5` -/

/-- Along the singular stratum `S₁` (`cos²((θ₁ - θ₂)/2) = 1/5`), `F₄ + F₅ = 0`. -/
theorem copepodF4_add_copepodF5_eq_zero_of_S1 (q : EuclideanSpace ℝ (Fin 5))
    (hS1 : Real.cos ((q 3 - q 4) / 2) ^ 2 = 1 / 5) :
    copepodF4 q + copepodF5 q = 0 := by
  have hf4 : copepodF4 = bisectorVF w4x w4y om4 0 0 := copepodF4_eq_bisectorVF
  have hf5 : copepodF5 = bisectorVF w5x w5y om5 0 0 := copepodF5_bisector_internal
  rw [hf4, hf5, bisectorVF_add]
  apply bisectorVF_eq_zero
  · dsimp [w4x, w5x]; rw [hS1]; ring
  · dsimp [w4y, w5y]; ring
  · dsimp [om4, om5]; ring
  · ring
  · ring

/-- Exact `5 × 5` determinant of `(F₁, F₂, F₃, F₄, F₆)` along `S₁`. -/
theorem frameDet5_F1_F2_F3_F4_F6_of_S1 (q : EuclideanSpace ℝ (Fin 5))
    (hS1 : Real.cos ((q 3 - q 4) / 2) ^ 2 = 1 / 5) :
    frameDet5 (copepodF1 q) (copepodF2 q) (copepodF3 q) (copepodF4 q) (copepodF6 q) =
      -(50 / 19683 : ℝ) * Real.sin ((q 3 - q 4) / 2) * Real.cos ((q 3 - q 4) / 2) := by
  have hf1 : copepodF1 = bisectorVF w1x w1y om1 1 0 := copepodF1_eq_bisectorVF
  have hf2 : copepodF2 = bisectorVF w2x w2y om2 0 1 := copepodF2_eq_bisectorVF
  have hf3 : copepodF3 = bisectorVF w3x w3y om3 0 0 := copepodF3_eq_bisectorVF
  have hf4 : copepodF4 = bisectorVF w4x w4y om4 0 0 := copepodF4_eq_bisectorVF
  have hf6 : copepodF6 = bisectorVF w6x w6y om6 0 0 := copepodF6_eq_bisectorVF
  rw [hf1, hf2, hf3, hf4, hf6, frameDet5_bisector_basis]
  set ψ := q 3 - q 4
  have hc4 : Real.cos (ψ / 2) ^ 4 = 1 / 25 := by
    calc Real.cos (ψ / 2) ^ 4 = (Real.cos (ψ / 2) ^ 2) ^ 2 := by ring
      _ = (1 / 5) ^ 2 := by rw [hS1]
      _ = 1 / 25 := by norm_num
  have hden : halfDenom ψ = 9 / 5 := by dsimp [halfDenom]; linarith
  dsimp [w3x, w3y, om3, w4x, w4y, om4, w6x, w6y, om6]
  rw [hden]
  have hw4x0 : Real.sin (ψ / 2) * (-1 + 5 * Real.cos (ψ / 2) ^ 2) / (36 * (9 / 5 : ℝ)) = 0 := by
    rw [hS1]; ring
  rw [hw4x0]
  have h1 :
      Real.cos (ψ / 2) * (-20 + 29 * Real.cos (ψ / 2) ^ 2 - 5 * Real.cos (ψ / 2) ^ 4) /
          (36 * (9 / 5 : ℝ) ^ 2) =
        -(10 / 81 : ℝ) * Real.cos (ψ / 2) := by
    rw [hS1, hc4]; ring
  have h2 :
      Real.sin (ψ / 2) * (1 - 2 * Real.cos (ψ / 2) ^ 2) / (6 * (9 / 5 : ℝ)) *
          ((1 - 2 * Real.cos (ψ / 2) ^ 2) / 6) -
        Real.cos (ψ / 2) * (12 - 17 * Real.cos (ψ / 2) ^ 2 + 4 * Real.cos (ψ / 2) ^ 4) /
          (12 * (9 / 5 : ℝ) ^ 2) * (-Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3) =
        (5 / 243 : ℝ) * Real.sin (ψ / 2) := by
    calc
      Real.sin (ψ / 2) * (1 - 2 * Real.cos (ψ / 2) ^ 2) / (6 * (9 / 5 : ℝ)) *
          ((1 - 2 * Real.cos (ψ / 2) ^ 2) / 6) -
        Real.cos (ψ / 2) * (12 - 17 * Real.cos (ψ / 2) ^ 2 + 4 * Real.cos (ψ / 2) ^ 4) /
          (12 * (9 / 5 : ℝ) ^ 2) * (-Real.sin (ψ / 2) * Real.cos (ψ / 2) / 3) =
          Real.sin (ψ / 2) *
            ((1 - 2 * Real.cos (ψ / 2) ^ 2) ^ 2 / (36 * (9 / 5 : ℝ)) +
              Real.cos (ψ / 2) ^ 2 *
                (12 - 17 * Real.cos (ψ / 2) ^ 2 + 4 * Real.cos (ψ / 2) ^ 4) /
                (36 * (9 / 5 : ℝ) ^ 2)) := by ring
      _ = (5 / 243 : ℝ) * Real.sin (ψ / 2) := by rw [hS1, hc4]; ring
  rw [h1, h2]; ring

/-- Nonvanishing of `frameDet5 (F₁, F₂, F₃, F₄, F₆)` along `S₁` (Theorem 3.2, `S₁` case). -/
theorem frameDet5_F1_F2_F3_F4_F6_ne_zero_of_S1 (q : EuclideanSpace ℝ (Fin 5))
    (hS1 : Real.cos ((q 3 - q 4) / 2) ^ 2 = 1 / 5) :
    frameDet5 (copepodF1 q) (copepodF2 q) (copepodF3 q) (copepodF4 q) (copepodF6 q) ≠ 0 := by
  rw [frameDet5_F1_F2_F3_F4_F6_of_S1 q hS1]
  have hc_ne : Real.cos ((q 3 - q 4) / 2) ≠ 0 := by
    intro h0; rw [h0] at hS1; norm_num at hS1
  have hs_sq : Real.sin ((q 3 - q 4) / 2) ^ 2 = 4 / 5 := by
    have h1 := Real.sin_sq_add_cos_sq ((q 3 - q 4) / 2); linarith
  have hs_ne : Real.sin ((q 3 - q 4) / 2) ≠ 0 := by
    intro h0; rw [h0] at hs_sq; norm_num at hs_sq
  exact mul_ne_zero (mul_ne_zero (by norm_num) hs_ne) hc_ne

/-! ### Singular stratum `S₂`: `sin(ψ/2) = 0` -/

/-- Along `S₂` (`sin((θ₁ - θ₂)/2) = 0`), `F₃ = [F₁, F₂] = 0`. -/
theorem copepodF3_eq_zero_of_S2 (q : EuclideanSpace ℝ (Fin 5))
    (hS2 : Real.sin ((q 3 - q 4) / 2) = 0) :
    copepodF3 q = 0 := by
  rw [copepodF3_eq_bisectorVF]; apply bisectorVF_eq_zero <;> simp [hS2]

/-- Along `S₂` (`sin((θ₁ - θ₂)/2) = 0`), `F₇ = [F₁, F₅] = 0`. -/
theorem copepodF7_eq_zero_of_S2 (q : EuclideanSpace ℝ (Fin 5))
    (hS2 : Real.sin ((q 3 - q 4) / 2) = 0) :
    copepodF7 q = 0 := by
  rw [copepodF7_eq_bisectorVF]; apply bisectorVF_eq_zero <;> simp [hS2]

/-- Along `S₂` (`sin((θ₁ - θ₂)/2) = 0`), `F₈ = [F₂, F₄] = 0`. -/
theorem copepodF8_eq_zero_of_S2 (q : EuclideanSpace ℝ (Fin 5))
    (hS2 : Real.sin ((q 3 - q 4) / 2) = 0) :
    copepodF8 q = 0 := by
  rw [copepodF8_eq_bisectorVF]; apply bisectorVF_eq_zero <;> simp [hS2]

/-- Along `S₂` (`sin((θ₁ - θ₂)/2) = 0`), `F₄ + F₅ = 0`. -/
theorem copepodF4_add_copepodF5_eq_zero_of_S2 (q : EuclideanSpace ℝ (Fin 5))
    (hS2 : Real.sin ((q 3 - q 4) / 2) = 0) :
    copepodF4 q + copepodF5 q = 0 := by
  have hf4 : copepodF4 = bisectorVF w4x w4y om4 0 0 := copepodF4_eq_bisectorVF
  have hf5 : copepodF5 = bisectorVF w5x w5y om5 0 0 := copepodF5_bisector_internal
  rw [hf4, hf5, bisectorVF_add]
  apply bisectorVF_eq_zero
  · dsimp [w4x, w5x]; simp [hS2]
  · dsimp [w4y, w5y]; ring
  · dsimp [om4, om5]; ring
  · ring
  · ring

/-- Along `S₂` (`sin((θ₁ - θ₂)/2) = 0`), `F₆ + F₉ = 0`. -/
theorem copepodF6_add_copepodF9_eq_zero_of_S2 (q : EuclideanSpace ℝ (Fin 5))
    (hS2 : Real.sin ((q 3 - q 4) / 2) = 0) :
    copepodF6 q + copepodF9 q = 0 := by
  have hf6 : copepodF6 = bisectorVF w6x w6y om6 0 0 := copepodF6_eq_bisectorVF
  have hf9 : copepodF9 = bisectorVF w9x w9y om9 0 0 := copepodF9_bisector_internal
  rw [hf6, hf9, bisectorVF_add]
  apply bisectorVF_eq_zero
  · dsimp [w6x, w9x]; ring
  · dsimp [w6y, w9y]; simp [hS2]
  · dsimp [om6, om9]; simp [hS2]
  · ring
  · ring

/-- Exact `5 × 5` determinant of `(F₁, F₂, F₄, F₆, F₁₀)` along `S₂` (Theorem 3.2, `S₂` case). -/
theorem frameDet5_F1_F2_F4_F6_F10_of_S2 (q : EuclideanSpace ℝ (Fin 5))
    (hS2 : Real.sin ((q 3 - q 4) / 2) = 0) :
    frameDet5 (copepodF1 q) (copepodF2 q) (copepodF4 q) (copepodF6 q) (copepodF10 q) =
      -(71 / 7776 : ℝ) := by
  have hf1 : copepodF1 = bisectorVF w1x w1y om1 1 0 := copepodF1_eq_bisectorVF
  have hf2 : copepodF2 = bisectorVF w2x w2y om2 0 1 := copepodF2_eq_bisectorVF
  have hf4 : copepodF4 = bisectorVF w4x w4y om4 0 0 := copepodF4_eq_bisectorVF
  have hf6 : copepodF6 = bisectorVF w6x w6y om6 0 0 := copepodF6_eq_bisectorVF
  have hf10 : copepodF10 = bisectorVF w10x w10y om10 0 0 := copepodF10_eq_bisectorVF
  rw [hf1, hf2, hf4, hf6, hf10, frameDet5_bisector_basis]
  set ψ := q 3 - q 4
  have hc2 : Real.cos (ψ / 2) ^ 2 = 1 := by
    have h1 := Real.sin_sq_add_cos_sq (ψ / 2); rw [hS2] at h1; linarith
  have hc4 : Real.cos (ψ / 2) ^ 4 = 1 := by
    calc Real.cos (ψ / 2) ^ 4 = (Real.cos (ψ / 2) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hc2]; norm_num
  have hc6 : Real.cos (ψ / 2) ^ 6 = 1 := by
    calc Real.cos (ψ / 2) ^ 6 = Real.cos (ψ / 2) ^ 4 * Real.cos (ψ / 2) ^ 2 := by ring
      _ = 1 := by rw [hc4, hc2]; norm_num
  have hc8 : Real.cos (ψ / 2) ^ 8 = 1 := by
    calc Real.cos (ψ / 2) ^ 8 = (Real.cos (ψ / 2) ^ 4) ^ 2 := by ring
      _ = 1 := by rw [hc4]; norm_num
  have hc10 : Real.cos (ψ / 2) ^ 10 = 1 := by
    calc Real.cos (ψ / 2) ^ 10 = Real.cos (ψ / 2) ^ 8 * Real.cos (ψ / 2) ^ 2 := by ring
      _ = 1 := by rw [hc8, hc2]; norm_num
  have hden : halfDenom ψ = 1 := by dsimp [halfDenom]; linarith
  dsimp [w4x, w4y, om4, w6x, w6y, om6, w10x, w10y, om10]
  rw [hden, hS2]
  simp only [zero_mul, zero_div, zero_sub, sub_zero, one_pow, mul_one]
  have hy4 : Real.cos (ψ / 2) * (12 - 17 * Real.cos (ψ / 2) ^ 2 + 4 * Real.cos (ψ / 2) ^ 4) / 12 =
      -Real.cos (ψ / 2) / 12 := by rw [hc2, hc4]; ring
  have hom4 : (1 - 2 * Real.cos (ψ / 2) ^ 2) / 6 = -(1 / 6 : ℝ) := by rw [hc2]; ring
  have hx6 : Real.cos (ψ / 2) * (-20 + 29 * Real.cos (ψ / 2) ^ 2 - 5 * Real.cos (ψ / 2) ^ 4) / 36 =
      Real.cos (ψ / 2) / 9 := by rw [hc2, hc4]; ring
  have hy10 :
      Real.cos (ψ / 2) *
          (-2888 + 4800 * Real.cos (ψ / 2) ^ 2 - 2326 * Real.cos (ψ / 2) ^ 4 +
            628 * Real.cos (ψ / 2) ^ 6 + 60 * Real.cos (ψ / 2) ^ 8 -
            25 * Real.cos (ψ / 2) ^ 10) / 432 =
        83 * Real.cos (ψ / 2) / 144 := by rw [hc2, hc4, hc6, hc8, hc10]; ring
  have hom10 : (-1 + 2 * Real.cos (ψ / 2) ^ 2) / 6 = 1 / 6 := by rw [hc2]; ring
  rw [hy4, hom4, hx6, hy10, hom10]
  calc
    -(Real.cos (ψ / 2) / 9 *
        (-Real.cos (ψ / 2) / 12 * (1 / 6) - 83 * Real.cos (ψ / 2) / 144 * -(1 / 6))) + 0 =
      -(71 / 7776 : ℝ) * Real.cos (ψ / 2) ^ 2 := by ring
    _ = -(71 / 7776 : ℝ) := by rw [hc2]; ring

/-- Nonvanishing of `frameDet5 (F₁, F₂, F₄, F₆, F₁₀)` along `S₂`. -/
theorem frameDet5_F1_F2_F4_F6_F10_ne_zero_of_S2 (q : EuclideanSpace ℝ (Fin 5))
    (hS2 : Real.sin ((q 3 - q 4) / 2) = 0) :
    frameDet5 (copepodF1 q) (copepodF2 q) (copepodF4 q) (copepodF6 q) (copepodF10 q) ≠ 0 := by
  rw [frameDet5_F1_F2_F4_F6_F10_of_S2 q hS2]; norm_num

/-! ### Top `4 × 4` nondegeneracy of `(F₁, F₃, F₄, F₆)` for `sin ψ ≠ 0` -/

private lemma top4Det_eq_neg_frameDet5 (V₁ V₂ V₃ V₄ V₅ : EuclideanSpace ℝ (Fin 5))
    (h14 : V₁ 4 = 0) (h24 : V₂ 4 = 1) (h34 : V₃ 4 = 0) (h44 : V₄ 4 = 0) (h54 : V₅ 4 = 0) :
    top4Det V₁ V₃ V₄ V₅ = -frameDet5 V₁ V₂ V₃ V₄ V₅ := by
  dsimp [frameDet5, top4Det]
  conv_rhs => rw [Matrix.det_succ_row _ 4]
  simp only [Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, h14, h24, h34, h44, h54, zero_mul, mul_zero, zero_add, add_zero]
  have hsub :
      (Matrix.of fun i j : Fin 5 ↦ (![V₁, V₂, V₃, V₄, V₅] j) i).submatrix (Fin.succAbove 4)
          (Fin.succAbove 1) =
        Matrix.of fun i j : Fin 4 ↦ (![V₁, V₃, V₄, V₅] j) i.castSucc := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hsub]; norm_num

/-- Relation between the `4 × 4` determinant of the first four coordinates of
`(F₁, F₃, F₄, F₆)` and the `5 × 5` determinant of `(F₁, F₂, F₃, F₄, F₆)`. -/
theorem top4Det_F1_F3_F4_F6_eq_neg_frameDet5 (q : EuclideanSpace ℝ (Fin 5)) :
    top4Det (copepodF1 q) (copepodF3 q) (copepodF4 q) (copepodF6 q) =
      -frameDet5 (copepodF1 q) (copepodF2 q) (copepodF3 q) (copepodF4 q) (copepodF6 q) :=
  top4Det_eq_neg_frameDet5 _ _ _ _ _ rfl rfl
    (by rw [copepodF3_eq_bisectorVF]; rfl)
    (by rw [copepodF4_eq_bisectorVF]; rfl)
    (by rw [copepodF6_eq_bisectorVF]; rfl)

/-- Away from `sin(θ₁ - θ₂) = 0`, the first four coordinates of `(F₁, F₃, F₄, F₆)` have
nonzero `4 × 4` determinant (Proposition 3.7). -/
theorem top4Det_F1_F3_F4_F6_ne_zero (q : EuclideanSpace ℝ (Fin 5))
    (hsin : Real.sin (q 3 - q 4) ≠ 0) :
    top4Det (copepodF1 q) (copepodF3 q) (copepodF4 q) (copepodF6 q) ≠ 0 := by
  have hf1 : copepodF1 = bisectorVF w1x w1y om1 1 0 := copepodF1_eq_bisectorVF
  have hf2 : copepodF2 = bisectorVF w2x w2y om2 0 1 := copepodF2_eq_bisectorVF
  have hf3 : copepodF3 = bisectorVF w3x w3y om3 0 0 := copepodF3_eq_bisectorVF
  have hf4 : copepodF4 = bisectorVF w4x w4y om4 0 0 := copepodF4_eq_bisectorVF
  have hf6 : copepodF6 = bisectorVF w6x w6y om6 0 0 := copepodF6_eq_bisectorVF
  rw [top4Det_F1_F3_F4_F6_eq_neg_frameDet5, neg_ne_zero, hf1, hf2, hf3, hf4, hf6,
    frameDet5_bisector_basis]
  set ψ := q 3 - q 4
  have hsin_half : Real.sin ψ = 2 * Real.sin (ψ / 2) * Real.cos (ψ / 2) := by
    convert Real.sin_two_mul (ψ / 2) using 2; ring
  have hs_ne : Real.sin (ψ / 2) ≠ 0 := fun hs0 ↦ hsin (by rw [hsin_half, hs0]; ring)
  have hc_ne : Real.cos (ψ / 2) ≠ 0 := fun hc0 ↦ hsin (by rw [hsin_half, hc0]; ring)
  have hdne : halfDenom ψ ≠ 0 := halfDenom_ne_zero ψ
  have hsc : Real.sin (ψ / 2) ^ 2 = 1 - Real.cos (ψ / 2) ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq (ψ / 2)
  have hdet_eq :
      w3x ψ * (w4y ψ * om6 ψ - w6y ψ * om4 ψ) -
        w4x ψ * (w3y ψ * om6 ψ - w6y ψ * om3 ψ) +
        w6x ψ * (w3y ψ * om4 ψ - w4y ψ * om3 ψ) =
      Real.sin (ψ / 2) ^ 3 * Real.cos (ψ / 2) *
          (25 * Real.cos (ψ / 2) ^ 8 - 35 * Real.cos (ψ / 2) ^ 6 +
            186 * Real.cos (ψ / 2) ^ 4 - 26 * Real.cos (ψ / 2) ^ 2 - 434) /
        (23328 * halfDenom ψ ^ 3) := by
    dsimp [w3x, w3y, om3, w4x, w4y, om4, w6x, w6y, om6]
    dsimp [halfDenom] at hdne ⊢; field_simp [hdne]; rw [hsc]; ring
  rw [hdet_eq]
  have hc_sq_nonneg : 0 ≤ Real.cos (ψ / 2) ^ 2 := sq_nonneg _
  have hc_sq_le : Real.cos (ψ / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one (ψ / 2)
  have hc4_le : Real.cos (ψ / 2) ^ 4 ≤ 1 := by nlinarith [sq_nonneg (Real.cos (ψ / 2) ^ 2)]
  have hc6_nonneg : 0 ≤ Real.cos (ψ / 2) ^ 6 := by positivity
  have hc8_le : Real.cos (ψ / 2) ^ 8 ≤ 1 := by nlinarith [sq_nonneg (Real.cos (ψ / 2) ^ 4)]
  have hpoly_ne :
      25 * Real.cos (ψ / 2) ^ 8 - 35 * Real.cos (ψ / 2) ^ 6 +
        186 * Real.cos (ψ / 2) ^ 4 - 26 * Real.cos (ψ / 2) ^ 2 - 434 ≠ 0 := by linarith
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hs_ne) hc_ne) hpoly_ne)
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hdne))

end

end Papers.arxiv_2104_09610

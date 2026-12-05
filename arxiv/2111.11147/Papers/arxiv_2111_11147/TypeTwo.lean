module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, "Loxodromes on
   Twisted Surfaces in Lorentz-Minkowski 3-Space", arXiv:2111.11147,
   https://arxiv.org/abs/2111.11147. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11147.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Type-II Twisted Surfaces and Loxodromes (`arXiv:2111.11147`, §3.2)

Formalizes Section 3.2 of Kazan–Altın on Type-II twisted surfaces `\label{tip2}` / `(18)` in
Lorentz-Minkowski 3-space $E_1^3$, including the rotation decomposition, differentiability,
coordinate partial derivatives, the first fundamental form `(19)`, Theorem 3 `(20)` (repaired),
and the `b = 0` specialization `(21)`–`(24)`.

## Main declarations

- `typeIISurface`, `typeIISurface_eq_rot`, `typeIISurface_differentiableAt`: parametrization
  `(18)`, rotation formula, and Fréchet differentiability.
- `typeIIS`, `coordPartial_zero_typeIISurface`, `coordPartial_one_typeIISurface`, `typeII_g11`,
  `typeII_g12`, `typeII_g22`, `typeII_surfaceDet`: partial derivatives and first fundamental form
  `(19)`.
- `typeII_loxodrome_ode`: repaired Theorem 3 `(20)`.
- `typeII_g11_b_zero`, `typeII_g12_b_zero`, `typeII_surfaceDet_b_zero`,
  `typeII_meridian_spacelike_b_zero`, `typeII_spacelike_b_zero`, `typeII_timelike_b_zero`,
  `typeII_loxodrome_b_zero_eq22`, `typeII_loxodrome_b_zero_eq23`,
  `typeII_loxodrome_b_zero_eq24`: the `b = 0` specialization `(21)`–`(24)`.

## Source correspondence

- Source TeX under `arXiv:2111.11147`
  (`Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex`):
  - Eq. `\label{tip2}` (lines 190–196) and Section 3.2, eqs. `(18)`–`(24)` & Theorem 3
    (lines 515–634).

## Formalization Notes (repaired here)

- In Theorem 3 `(20)` (lines 570–593), the printed radicand flips the inner sign and mis-factors
  `typeIIS` out of the `2 b^2 (f' g - f g')^2` term, and the printed denominator likewise
  mis-factors `typeIIS` out of `2 b^2 (f' g - f g')^2`. The true radicand is
  `√(p * ((f'^2 - g'^2) * typeIIS - 2 * b^2 * (f' * g - f * g')^2) / 2)` and the true denominator
  is `2 * b^2 * (f' * g - f * g')^2 - q * r * (f'^2 - g'^2) * (-p * A^2 + q * r) * typeIIS`.
-/

public section

noncomputable section

open Matrix PseudoEuclidean

namespace Papers.arxiv_2111_11147

/-! ### 1. Type-II Parametrization and Differentiability -/

section TypeIIParametrization

/-- Type-II twisted surface parametrization in `E_1^3` obtained by rotating `(f(y), 0, g(y))`
about the line through `(0, 0, a)` parallel to the `y`-axis with rate `b` followed by hyperbolic
rotation about the `x`-axis. -/
def typeIISurface (f g : ℝ → ℝ) (a b : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let x := p 0; let y := p 1
  ![f y * Real.cosh (b * x) + g y * Real.sinh (b * x),
    (a + f y * Real.sinh (b * x) + g y * Real.cosh (b * x)) * Real.sinh x,
    (a + f y * Real.sinh (b * x) + g y * Real.cosh (b * x)) * Real.cosh x]

lemma typeIISurface_def :
    typeIISurface = fun f g a b p ↦
      ![f (p 1) * Real.cosh (b * p 0) + g (p 1) * Real.sinh (b * p 0),
        (a + f (p 1) * Real.sinh (b * p 0) + g (p 1) * Real.cosh (b * p 0)) * Real.sinh (p 0),
        (a + f (p 1) * Real.sinh (b * p 0) + g (p 1) * Real.cosh (b * p 0)) *
          Real.cosh (p 0)] := by
  funext f g a b p
  rw [typeIISurface]

@[simp]
lemma typeIISurface_apply (f g : ℝ → ℝ) (a b : ℝ) (p : Fin 2 → ℝ) :
    typeIISurface f g a b p =
      ![f (p 1) * Real.cosh (b * p 0) + g (p 1) * Real.sinh (b * p 0),
        (a + f (p 1) * Real.sinh (b * p 0) + g (p 1) * Real.cosh (b * p 0)) * Real.sinh (p 0),
        (a + f (p 1) * Real.sinh (b * p 0) + g (p 1) * Real.cosh (b * p 0)) *
          Real.cosh (p 0)] := by
  rw [typeIISurface]

/-- Rotation matrix form of the Type-II twisted surface parametrization. -/
theorem typeIISurface_eq_rot (f g : ℝ → ℝ) (a b x y : ℝ) :
    typeIISurface f g a b ![x, y] =
      rotX x *ᵥ (![0, 0, a] + rotY (b * x) *ᵥ ![f y, 0, g y]) := by
  simp only [typeIISurface_apply, rotY_mulVec, rotX_mulVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply,
    Matrix.cons_val_fin_one, zero_add]
  ext i
  fin_cases i <;> simp <;> ring

/-- If `f` and `g` are differentiable at `y`, then `typeIISurface f g a b` is Fréchet
differentiable at `![x, y]`. -/
theorem typeIISurface_differentiableAt {f g : ℝ → ℝ} {a b x y : ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    DifferentiableAt ℝ (typeIISurface f g a b) ![x, y] := by
  rw [differentiableAt_pi]
  have hp0 : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ p 0) ![x, y] :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ p 1) ![x, y] :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).differentiableAt
  have hf1 : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ f (p 1)) ![x, y] := hf.comp ![x, y] hp1
  have hg1 : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ g (p 1)) ![x, y] := hg.comp ![x, y] hp1
  have hcosh : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ Real.cosh (b * p 0)) ![x, y] :=
    (hp0.const_mul b).cosh
  have hsinh : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ Real.sinh (b * p 0)) ![x, y] :=
    (hp0.const_mul b).sinh
  have hR : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦
      a + f (p 1) * Real.sinh (b * p 0) + g (p 1) * Real.cosh (b * p 0)) ![x, y] := by
    convert ((differentiableAt_const a).add (hf1.mul hsinh)).add (hg1.mul hcosh) using 1
  intro i
  fin_cases i
  · convert (hf1.mul hcosh).add (hg1.mul hsinh) using 1; ext p; simp [typeIISurface_apply]
  · convert hR.mul hp0.sinh using 1; ext p; simp [typeIISurface_apply]
  · convert hR.mul hp0.cosh using 1; ext p; simp [typeIISurface_apply]

end TypeIIParametrization

/-! ### 2. Partial Derivatives and First Fundamental Form -/

section TypeIIMetric

/-- Auxiliary metric factor `S(x, y) = 2 g₁₁(x, y)` for the Type-II twisted surface. -/
def typeIIS (f g : ℝ → ℝ) (a b x y : ℝ) : ℝ :=
  2 * a ^ 2 + (-1 - 2 * b ^ 2 + Real.cosh (2 * b * x)) * f y ^ 2 +
  (1 + 2 * b ^ 2 + Real.cosh (2 * b * x)) * g y ^ 2 +
  4 * a * g y * Real.cosh (b * x) +
  4 * f y * Real.sinh (b * x) * (a + g y * Real.cosh (b * x))

lemma typeIIS_def :
    typeIIS = fun f g a b x y ↦
      2 * a ^ 2 + (-1 - 2 * b ^ 2 + Real.cosh (2 * b * x)) * f y ^ 2 +
      (1 + 2 * b ^ 2 + Real.cosh (2 * b * x)) * g y ^ 2 +
      4 * a * g y * Real.cosh (b * x) +
      4 * f y * Real.sinh (b * x) * (a + g y * Real.cosh (b * x)) := by
  funext f g a b x y
  rw [typeIIS]

lemma typeIIS_apply (f g : ℝ → ℝ) (a b x y : ℝ) :
    typeIIS f g a b x y =
      2 * a ^ 2 + (-1 - 2 * b ^ 2 + Real.cosh (2 * b * x)) * f y ^ 2 +
      (1 + 2 * b ^ 2 + Real.cosh (2 * b * x)) * g y ^ 2 +
      4 * a * g y * Real.cosh (b * x) +
      4 * f y * Real.sinh (b * x) * (a + g y * Real.cosh (b * x)) := by
  rw [typeIIS]

@[simp]
lemma typeIIS_b_zero (f g : ℝ → ℝ) (a x y : ℝ) :
    typeIIS f g a 0 x y = 2 * (a + g y) ^ 2 := by
  simp only [typeIIS_apply, mul_zero, zero_mul, Real.cosh_zero, Real.sinh_zero]
  ring

private lemma hasDerivAt_typeIISurface_x (f g : ℝ → ℝ) (a b x y : ℝ) :
    HasDerivAt (fun t ↦ typeIISurface f g a b ![t, y])
      ![b * (f y * Real.sinh (b * x) + g y * Real.cosh (b * x)),
        (b * (f y * Real.cosh (b * x) + g y * Real.sinh (b * x))) * Real.sinh x +
          (a + f y * Real.sinh (b * x) + g y * Real.cosh (b * x)) * Real.cosh x,
        (b * (f y * Real.cosh (b * x) + g y * Real.sinh (b * x))) * Real.cosh x +
          (a + f y * Real.sinh (b * x) + g y * Real.cosh (b * x)) * Real.sinh x] x := by
  have hbx : HasDerivAt (fun t ↦ b * t) b x := by
    simpa using (hasDerivAt_id' x).const_mul b
  have hcosh : HasDerivAt (fun t ↦ Real.cosh (b * t)) (Real.sinh (b * x) * b) x :=
    (Real.hasDerivAt_cosh (b * x)).comp x hbx
  have hsinh : HasDerivAt (fun t ↦ Real.sinh (b * t)) (Real.cosh (b * x) * b) x :=
    (Real.hasDerivAt_sinh (b * x)).comp x hbx
  have hU : HasDerivAt (fun t ↦ f y * Real.cosh (b * t) + g y * Real.sinh (b * t))
      (b * (f y * Real.sinh (b * x) + g y * Real.cosh (b * x))) x := by
    convert (hcosh.const_mul (f y)).add (hsinh.const_mul (g y)) using 1
    ring
  have hR : HasDerivAt (fun t ↦ a + f y * Real.sinh (b * t) + g y * Real.cosh (b * t))
      (b * (f y * Real.cosh (b * x) + g y * Real.sinh (b * x))) x := by
    convert ((hasDerivAt_const x a).add (hsinh.const_mul (f y))).add (hcosh.const_mul (g y))
      using 1
    ring
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [typeIISurface_apply] using hU
  · convert hR.mul (Real.hasDerivAt_sinh x) using 1
    · ext t; simp [typeIISurface_apply]
    · simp
  · convert hR.mul (Real.hasDerivAt_cosh x) using 1
    · ext t; simp [typeIISurface_apply]
    · simp

/-- First coordinate partial `Ω_x(x, y)` of the Type-II twisted surface. -/
theorem coordPartial_zero_typeIISurface (f g : ℝ → ℝ) (a b x y : ℝ) :
    coordPartial 0 (typeIISurface f g a b) ![x, y] =
      ![b * (f y * Real.sinh (b * x) + g y * Real.cosh (b * x)),
        (b * (f y * Real.cosh (b * x) + g y * Real.sinh (b * x))) * Real.sinh x +
          (a + f y * Real.sinh (b * x) + g y * Real.cosh (b * x)) * Real.cosh x,
        (b * (f y * Real.cosh (b * x) + g y * Real.sinh (b * x))) * Real.cosh x +
          (a + f y * Real.sinh (b * x) + g y * Real.cosh (b * x)) * Real.sinh x] := by
  rw [coordPartial_zero_pair, (hasDerivAt_typeIISurface_x f g a b x y).deriv]

private lemma hasDerivAt_typeIISurface_y {f g : ℝ → ℝ} {a b x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    HasDerivAt (fun t ↦ typeIISurface f g a b ![x, t])
      ![f' * Real.cosh (b * x) + g' * Real.sinh (b * x),
        (f' * Real.sinh (b * x) + g' * Real.cosh (b * x)) * Real.sinh x,
        (f' * Real.sinh (b * x) + g' * Real.cosh (b * x)) * Real.cosh x] y := by
  have hU : HasDerivAt (fun t ↦ f t * Real.cosh (b * x) + g t * Real.sinh (b * x))
      (f' * Real.cosh (b * x) + g' * Real.sinh (b * x)) y := by
    convert (hf.mul_const (Real.cosh (b * x))).add (hg.mul_const (Real.sinh (b * x))) using 1
  have hR : HasDerivAt (fun t ↦ a + f t * Real.sinh (b * x) + g t * Real.cosh (b * x))
      (f' * Real.sinh (b * x) + g' * Real.cosh (b * x)) y := by
    convert ((hasDerivAt_const y a).add (hf.mul_const (Real.sinh (b * x)))).add
      (hg.mul_const (Real.cosh (b * x))) using 1
    ring
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [typeIISurface_apply] using hU
  · simpa [typeIISurface_apply] using hR.mul_const (Real.sinh x)
  · simpa [typeIISurface_apply] using hR.mul_const (Real.cosh x)

/-- Second coordinate partial `Ω_y(x, y)` of the Type-II twisted surface. -/
theorem coordPartial_one_typeIISurface {f g : ℝ → ℝ} {a b x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    coordPartial 1 (typeIISurface f g a b) ![x, y] =
      ![f' * Real.cosh (b * x) + g' * Real.sinh (b * x),
        (f' * Real.sinh (b * x) + g' * Real.cosh (b * x)) * Real.sinh x,
        (f' * Real.sinh (b * x) + g' * Real.cosh (b * x)) * Real.cosh x] := by
  rw [coordPartial_one_pair, (hasDerivAt_typeIISurface_y (a := a) (b := b) (x := x) hf hg).deriv]

/-- First fundamental form coefficient `g₁₁(x, y) = typeIIS f g a b x y / 2`. -/
theorem typeII_g11 (f g : ℝ → ℝ) (a b x y : ℝ) :
    g11 (typeIISurface f g a b) x y = typeIIS f g a b x y / 2 := by
  rw [g11_eq_inner, coordPartial_zero_typeIISurface, minkowski3Inner_apply, typeIIS_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set A := b * (f y * Real.sinh (b * x) + g y * Real.cosh (b * x))
  set B := b * (f y * Real.cosh (b * x) + g y * Real.sinh (b * x))
  set C := a + f y * Real.sinh (b * x) + g y * Real.cosh (b * x)
  have hhyp : (B * Real.sinh x + C * Real.cosh x) * (B * Real.sinh x + C * Real.cosh x) -
      (B * Real.cosh x + C * Real.sinh x) * (B * Real.cosh x + C * Real.sinh x) =
      C ^ 2 - B ^ 2 := by
    linear_combination (C ^ 2 - B ^ 2) * Real.cosh_sq_sub_sinh_sq x
  have hcosh2 : Real.cosh (2 * b * x) = Real.cosh (b * x) ^ 2 + Real.sinh (b * x) ^ 2 := by
    rw [show 2 * b * x = 2 * (b * x) by ring, Real.cosh_two_mul]
  have hchb := Real.cosh_sq_sub_sinh_sq (b * x)
  have htrig : A ^ 2 + C ^ 2 - B ^ 2 =
      (2 * a ^ 2 + (-1 - 2 * b ^ 2 + Real.cosh (2 * b * x)) * f y ^ 2 +
        (1 + 2 * b ^ 2 + Real.cosh (2 * b * x)) * g y ^ 2 +
        4 * a * g y * Real.cosh (b * x) +
        4 * f y * Real.sinh (b * x) * (a + g y * Real.cosh (b * x))) / 2 := by
    rw [hcosh2]
    dsimp only [A, B, C]
    linear_combination ((2 * b ^ 2 + 1) * (g y ^ 2 - f y ^ 2) / 2) * hchb
  linarith

/-- First fundamental form coefficient `g₁₂(x, y) = b * (f'(y) g(y) - f(y) g'(y))`. -/
theorem typeII_g12 {f g : ℝ → ℝ} {a b x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    g12 (typeIISurface f g a b) x y = b * (f' * g y - f y * g') := by
  rw [g12_eq_inner, coordPartial_zero_typeIISurface, coordPartial_one_typeIISurface hf hg,
    minkowski3Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hch := Real.cosh_sq_sub_sinh_sq x
  have hchb := Real.cosh_sq_sub_sinh_sq (b * x)
  set A := b * (f y * Real.sinh (b * x) + g y * Real.cosh (b * x))
  set B := b * (f y * Real.cosh (b * x) + g y * Real.sinh (b * x))
  set C := a + f y * Real.sinh (b * x) + g y * Real.cosh (b * x)
  set D := f' * Real.cosh (b * x) + g' * Real.sinh (b * x)
  set E := f' * Real.sinh (b * x) + g' * Real.cosh (b * x)
  have hhyp : (B * Real.sinh x + C * Real.cosh x) * (E * Real.sinh x) -
      (B * Real.cosh x + C * Real.sinh x) * (E * Real.cosh x) = -B * E := by
    linear_combination -B * E * hch
  have htrig : A * D - B * E = b * (f' * g y - f y * g') := by
    dsimp only [A, B, D, E]
    linear_combination b * (f' * g y - f y * g') * hchb
  linarith

/-- First fundamental form coefficient `g₂₂(x, y) = f'(y)² - g'(y)²`. -/
theorem typeII_g22 {f g : ℝ → ℝ} {a b x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    g22 (typeIISurface f g a b) x y = f' ^ 2 - g' ^ 2 := by
  rw [g22_eq_inner, coordPartial_one_typeIISurface hf hg, minkowski3Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hch := Real.cosh_sq_sub_sinh_sq x
  have hchb := Real.cosh_sq_sub_sinh_sq (b * x)
  set D := f' * Real.cosh (b * x) + g' * Real.sinh (b * x)
  set E := f' * Real.sinh (b * x) + g' * Real.cosh (b * x)
  have hhyp : (E * Real.sinh x) * (E * Real.sinh x) -
      (E * Real.cosh x) * (E * Real.cosh x) = -E ^ 2 := by
    linear_combination -E ^ 2 * hch
  have htrig : D ^ 2 - E ^ 2 = f' ^ 2 - g' ^ 2 := by
    dsimp only [D, E]
    linear_combination (f' ^ 2 - g' ^ 2) * hchb
  linarith

/-- Induced metric determinant `g₁₁ g₂₂ - g₁₂²` of the Type-II twisted surface. -/
theorem typeII_surfaceDet {f g : ℝ → ℝ} {a b x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    surfaceDet (typeIISurface f g a b) x y =
      ((f' ^ 2 - g' ^ 2) * typeIIS f g a b x y - 2 * b ^ 2 * (f' * g y - f y * g') ^ 2) / 2 := by
  rw [surfaceDet_def, typeII_g11, typeII_g12 hf hg, typeII_g22 hf hg]
  ring

end TypeIIMetric

/-! ### 3. Repaired Theorem 3 -/

section TypeIITheorem3

/-- Repaired loxodrome differential equation of causal signature `(p, q, r)` and angle `θ` on
the Type-II twisted surface. -/
theorem typeII_loxodrome_ode {f g y : ℝ → ℝ} {a b x y' f' g' p q r θ : ℝ}
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) (hr : r = 1 ∨ r = -1)
    (hf : HasDerivAt f f' (y x)) (hg : HasDerivAt g g' (y x)) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt (typeIISurface f g a b) y x p q r θ)
    (hden : 2 * b ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 -
      q * r * (f' ^ 2 - g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r) *
        typeIIS f g a b x (y x) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      y' = (-p * q * r * b * (f' * g (y x) - f (y x) * g') * loxodromeA p q r θ ^ 2 *
          typeIIS f g a b x (y x) +
        s * (loxodromeB p θ / 2) * typeIIS f g a b x (y x) *
          Real.sqrt (p * ((f' ^ 2 - g' ^ 2) * typeIIS f g a b x (y x) -
            2 * b ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2) / 2)) /
        (2 * b ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 -
          q * r * (f' ^ 2 - g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r) *
            typeIIS f g a b x (y x)) := by
  have hΩ : DifferentiableAt ℝ (typeIISurface f g a b) ![x, y x] :=
    typeIISurface_differentiableAt hf.differentiableAt hg.differentiableAt
  have hg11 := typeII_g11 f g a b x (y x)
  have hg12 := typeII_g12 (a := a) (b := b) (x := x) hf hg
  have hg22 := typeII_g22 (a := a) (b := b) (x := x) hf hg
  set S := typeIIS f g a b x (y x)
  set W := f' * g (y x) - f (y x) * g'
  set D₂ := f' ^ 2 - g' ^ 2
  have hden' : g12 (typeIISurface f g a b) x (y x) ^ 2 -
      q * r * g11 (typeIISurface f g a b) x (y x) * g22 (typeIISurface f g a b) x (y x) *
        (-p * loxodromeA p q r θ ^ 2 + q * r) ≠ 0 := by
    rw [hg11, hg12, hg22]
    have heq : (b * W) ^ 2 - q * r * (S / 2) * D₂ * (-p * loxodromeA p q r θ ^ 2 + q * r) =
        (2 * b ^ 2 * W ^ 2 - q * r * D₂ * (-p * loxodromeA p q r θ ^ 2 + q * r) * S) / 2 := by
      ring
    rw [heq]
    exact div_ne_zero hden two_ne_zero
  obtain ⟨s, hs, hy'⟩ := general_loxodrome_ode hp hq hr hΩ hy hlox hden'
  refine ⟨s, hs, ?_⟩
  rw [hy', generalLoxodromeRHS_def, hg11, hg12, hg22]
  have hrad : p * (S / 2 * D₂ - (b * W) ^ 2) = p * (D₂ * S - 2 * b ^ 2 * W ^ 2) / 2 := by ring
  have hnum : -2 * p * q * r * (S / 2) * (b * W) * loxodromeA p q r θ ^ 2 +
      s * (S / 2) * Real.sqrt (p * (D₂ * S - 2 * b ^ 2 * W ^ 2) / 2) * loxodromeB p θ =
      -p * q * r * b * W * loxodromeA p q r θ ^ 2 * S +
        s * (loxodromeB p θ / 2) * S * Real.sqrt (p * (D₂ * S - 2 * b ^ 2 * W ^ 2) / 2) := by
    ring
  have hden_eq :
      2 * ((b * W) ^ 2 - q * r * (S / 2) * D₂ * (-p * loxodromeA p q r θ ^ 2 + q * r)) =
        2 * b ^ 2 * W ^ 2 - q * r * D₂ * (-p * loxodromeA p q r θ ^ 2 + q * r) * S := by
    ring
  rw [hrad, hnum, hden_eq]

end TypeIITheorem3

/-! ### 4. The `b = 0` Specialization -/

section TypeIIBZero

/-- When `b = 0`, `g₁₁(x, y) = (a + g(y))²`. -/
theorem typeII_g11_b_zero (f g : ℝ → ℝ) (a x y : ℝ) :
    g11 (typeIISurface f g a 0) x y = (a + g y) ^ 2 := by
  rw [typeII_g11, typeIIS_b_zero]; ring

/-- When `b = 0`, the Type-II twisted surface is orthogonal (`g₁₂ = 0`), unconditionally without
differentiability assumptions on `f` or `g`. -/
theorem typeII_g12_b_zero (f g : ℝ → ℝ) (a x y : ℝ) :
    g12 (typeIISurface f g a 0) x y = 0 := by
  rw [g12_eq_inner, coordPartial_zero_typeIISurface, coordPartial_one_pair, minkowski3Inner_apply]
  simp only [zero_mul, add_zero, Real.sinh_zero, Real.cosh_zero, mul_zero, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set F : ℝ → Fin 3 → ℝ := fun t ↦ typeIISurface f g a 0 ![x, t]
  by_cases hdiff : DifferentiableAt ℝ F y
  · have hpi := hasDerivAt_pi.mp hdiff.hasDerivAt
    have h1 : HasDerivAt (fun t ↦ F t 1) (deriv F y 1) y := hpi 1
    have h2 : HasDerivAt (fun t ↦ F t 2) (deriv F y 2) y := hpi 2
    have hF1 : (fun t ↦ F t 1) = fun t ↦ F t 2 * (Real.sinh x / Real.cosh x) := by
      ext t
      simp only [F, typeIISurface_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, Real.sinh_zero,
        Real.cosh_zero, mul_zero, add_zero, mul_one]
      have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
      field_simp [hcosh]
    have h1' : HasDerivAt (fun t ↦ F t 1) (deriv F y 2 * (Real.sinh x / Real.cosh x)) y := by
      rw [hF1]; exact h2.mul_const (Real.sinh x / Real.cosh x)
    have hrel : deriv F y 1 = deriv F y 2 * (Real.sinh x / Real.cosh x) := h1.unique h1'
    simp only [zero_add]
    rw [hrel]
    have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    field_simp [hcosh]
    ring
  · have hzero : deriv F y = 0 := deriv_zero_of_not_differentiableAt hdiff
    simp only [zero_add]
    rw [hzero]
    simp

/-- When `b = 0`, `surfaceDet = (a + g(y))² (f'(y)² - g'(y)²)`. -/
theorem typeII_surfaceDet_b_zero {f g : ℝ → ℝ} {a x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    surfaceDet (typeIISurface f g a 0) x y = (a + g y) ^ 2 * (f' ^ 2 - g' ^ 2) := by
  rw [surfaceDet_def, typeII_g11_b_zero, typeII_g12_b_zero]
  rw [typeII_g22 (a := a) (b := 0) (x := x) hf hg]
  ring

/-- When `b = 0` and `a + g(y₀) ≠ 0`, the meridian `x ↦ Ω(x, y₀)` is spacelike (never timelike)
at `x`. -/
theorem typeII_meridian_spacelike_b_zero {f g : ℝ → ℝ} {a x y₀ : ℝ} (ha : a + g y₀ ≠ 0) :
    IsSpacelikeMeridianAt (typeIISurface f g a 0) x y₀ ∧
      ¬ IsTimelikeMeridianAt (typeIISurface f g a 0) x y₀ := by
  have hg11 : 0 < g11 (typeIISurface f g a 0) x y₀ := by
    rw [typeII_g11_b_zero]
    exact sq_pos_of_ne_zero ha
  rw [isSpacelikeMeridianAt_iff, isTimelikeMeridianAt_iff]
  exact ⟨hg11, not_lt.mpr hg11.le⟩

/-- When `b = 0`, `a + g(y) ≠ 0`, and `g'(y)² < f'(y)²`, the Type-II twisted surface is
spacelike at `(x, y)`. -/
theorem typeII_spacelike_b_zero {f g : ℝ → ℝ} {a x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y)
    (ha : a + g y ≠ 0) (hfg : g' ^ 2 < f' ^ 2) :
    IsSpacelikeSurfaceAt (typeIISurface f g a 0) x y := by
  rw [isSpacelikeSurfaceAt_iff, typeII_g11_b_zero, typeII_surfaceDet_b_zero hf hg]
  have ha2 : 0 < (a + g y) ^ 2 := sq_pos_of_ne_zero ha
  exact ⟨ha2, mul_pos ha2 (sub_pos.mpr hfg)⟩

/-- When `b = 0`, `a + g(y) ≠ 0`, and `f'(y)² < g'(y)²`, the Type-II twisted surface is timelike
(never spacelike) at `(x, y)`. -/
theorem typeII_timelike_b_zero {f g : ℝ → ℝ} {a x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y)
    (ha : a + g y ≠ 0) (hfg : f' ^ 2 < g' ^ 2) :
    IsTimelikeSurfaceAt (typeIISurface f g a 0) x y ∧
      ¬ IsSpacelikeSurfaceAt (typeIISurface f g a 0) x y := by
  have hdet : surfaceDet (typeIISurface f g a 0) x y < 0 := by
    rw [typeII_surfaceDet_b_zero hf hg]
    have ha2 : 0 < (a + g y) ^ 2 := sq_pos_of_ne_zero ha
    nlinarith
  refine ⟨isTimelikeSurfaceAt_of_surfaceDet_neg hdet, ?_⟩
  rw [isSpacelikeSurfaceAt_iff]
  rintro ⟨_, hpos⟩
  exact lt_asymm hdet hpos

private lemma abs_eq_sign_mul (z : ℝ) :
    |z| = (if 0 < z then (1 : ℝ) else -1) * z := by
  split_ifs with hz
  · rw [one_mul, abs_of_pos hz]
  · rw [neg_one_mul, abs_of_nonpos (not_lt.mp hz)]

/-- Spacelike loxodrome (`q = 1`) with spacelike meridian (`r = 1`) on the spacelike `b = 0`
Type-II twisted surface (`p = 1`). -/
theorem typeII_loxodrome_b_zero_eq22 {f g y : ℝ → ℝ} {a x y' f' g' θ : ℝ}
    (hf : HasDerivAt f f' (y x)) (hg : HasDerivAt g g' (y x)) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt (typeIISurface f g a 0) y x 1 1 1 θ)
    (hcos : Real.cos θ ≠ 0) (ha : a + g (y x) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Real.sqrt (f' ^ 2 - g' ^ 2) / (a + g (y x)) * y' = s * Real.tan θ := by
  have hΩ : DifferentiableAt ℝ (typeIISurface f g a 0) ![x, y x] :=
    typeIISurface_differentiableAt hf.differentiableAt hg.differentiableAt
  have hrad : (1 : ℝ) * 1 - 1 * loxodromeA 1 1 1 θ ^ 2 = Real.cos θ ^ 2 := by
    rw [loxodromeA_one]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hA_den : (1 : ℝ) * 1 - 1 * loxodromeA 1 1 1 θ ^ 2 ≠ 0 := by
    rw [hrad]
    exact pow_ne_zero 2 hcos
  obtain ⟨s₀, hs₀, heq⟩ := general_loxodrome_ode_of_g12_zero (by norm_num) (by norm_num)
    (by norm_num) hΩ hy hlox (typeII_g12_b_zero f g a x (y x)) hA_den
  rw [typeII_g11_b_zero, typeII_g22 (a := a) (b := 0) (x := x) hf hg, hrad, loxodromeA_one] at heq
  simp only [one_mul, Real.sqrt_sq_eq_abs] at heq
  set s₁ : ℝ := if 0 < a + g (y x) then 1 else -1
  set s₂ : ℝ := if 0 < Real.cos θ then 1 else -1
  refine ⟨s₀ * s₁ * s₂, ?_, ?_⟩
  · rcases hs₀ with rfl | rfl <;> dsimp only [s₁, s₂] <;> split_ifs <;> norm_num
  · have ha_abs : |a + g (y x)| = s₁ * (a + g (y x)) := abs_eq_sign_mul (a + g (y x))
    have hcos_abs : |Real.cos θ| = s₂ * Real.cos θ := abs_eq_sign_mul (Real.cos θ)
    have hs₂_ne : s₂ ≠ 0 := by dsimp only [s₂]; split_ifs <;> norm_num
    have hs₂2 : s₂ ^ 2 = 1 := by dsimp only [s₂]; split_ifs <;> norm_num
    rw [ha_abs, hcos_abs] at heq
    rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, heq]
    field_simp [ha, hcos, hs₂_ne]
    rw [hs₂2]; ring

/-- Spacelike loxodrome (`q = 1`) with spacelike meridian (`r = 1`) on the timelike `b = 0`
Type-II twisted surface (`p = -1`). -/
theorem typeII_loxodrome_b_zero_eq23 {f g y : ℝ → ℝ} {a x y' f' g' θ : ℝ}
    (hf : HasDerivAt f f' (y x)) (hg : HasDerivAt g g' (y x)) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt (typeIISurface f g a 0) y x (-1) 1 1 θ)
    (ha : a + g (y x) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Real.sqrt (-f' ^ 2 + g' ^ 2) / (a + g (y x)) * y' = s * Real.tanh θ := by
  have hΩ : DifferentiableAt ℝ (typeIISurface f g a 0) ![x, y x] :=
    typeIISurface_differentiableAt hf.differentiableAt hg.differentiableAt
  have hqr : (1 : ℝ) * 1 = 1 := by norm_num
  have hA : loxodromeA (-1) 1 1 θ = Real.sinh θ := loxodromeA_neg_one_pos hqr θ
  have hrad : (1 : ℝ) * 1 - (-1) * loxodromeA (-1) 1 1 θ ^ 2 = Real.cosh θ ^ 2 := by
    rw [hA]
    linear_combination -Real.cosh_sq_sub_sinh_sq θ
  have hcosh_pos : 0 < Real.cosh θ := Real.cosh_pos θ
  have hA_den : (1 : ℝ) * 1 - (-1) * loxodromeA (-1) 1 1 θ ^ 2 ≠ 0 := by
    rw [hrad]
    exact pow_ne_zero 2 hcosh_pos.ne'
  obtain ⟨s₀, hs₀, heq⟩ := general_loxodrome_ode_of_g12_zero (by norm_num) (by norm_num)
    (by norm_num) hΩ hy hlox (typeII_g12_b_zero f g a x (y x)) hA_den
  rw [typeII_g11_b_zero, typeII_g22 (a := a) (b := 0) (x := x) hf hg, hrad, hA] at heq
  have hsqrt1 : (-1 : ℝ) * 1 * (f' ^ 2 - g' ^ 2) = -f' ^ 2 + g' ^ 2 := by ring
  rw [hsqrt1, one_mul, Real.sqrt_sq_eq_abs, Real.sqrt_sq hcosh_pos.le] at heq
  set s₁ : ℝ := if 0 < a + g (y x) then 1 else -1
  refine ⟨s₀ * s₁, ?_, ?_⟩
  · rcases hs₀ with rfl | rfl <;> dsimp only [s₁] <;> split_ifs <;> norm_num
  · have ha_abs : |a + g (y x)| = s₁ * (a + g (y x)) := abs_eq_sign_mul (a + g (y x))
    rw [ha_abs] at heq
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, heq]
    field_simp [ha]

/-- Timelike loxodrome (`q = -1`) with spacelike meridian (`r = 1`) on the timelike `b = 0`
Type-II twisted surface (`p = -1`). -/
theorem typeII_loxodrome_b_zero_eq24 {f g y : ℝ → ℝ} {a x y' f' g' θ : ℝ}
    (hf : HasDerivAt f f' (y x)) (hg : HasDerivAt g g' (y x)) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt (typeIISurface f g a 0) y x (-1) (-1) 1 θ)
    (hsinh : Real.sinh θ ≠ 0) (ha : a + g (y x) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Real.sqrt (-f' ^ 2 + g' ^ 2) / (a + g (y x)) * y' = s * (Real.cosh θ / Real.sinh θ) := by
  have hΩ : DifferentiableAt ℝ (typeIISurface f g a 0) ![x, y x] :=
    typeIISurface_differentiableAt hf.differentiableAt hg.differentiableAt
  have hqr : (-1 : ℝ) * 1 = -1 := by norm_num
  have hA : loxodromeA (-1) (-1) 1 θ = Real.cosh θ := loxodromeA_neg_one_neg hqr θ
  have hrad : (-1 : ℝ) * 1 - (-1) * loxodromeA (-1) (-1) 1 θ ^ 2 = Real.sinh θ ^ 2 := by
    rw [hA]
    linear_combination Real.cosh_sq_sub_sinh_sq θ
  have hA_den : (-1 : ℝ) * 1 - (-1) * loxodromeA (-1) (-1) 1 θ ^ 2 ≠ 0 := by
    rw [hrad]
    exact pow_ne_zero 2 hsinh
  obtain ⟨s₀, hs₀, heq⟩ := general_loxodrome_ode_of_g12_zero (by norm_num) (by norm_num)
    (by norm_num) hΩ hy hlox (typeII_g12_b_zero f g a x (y x)) hA_den
  rw [typeII_g11_b_zero, typeII_g22 (a := a) (b := 0) (x := x) hf hg, hrad, hA] at heq
  have hsqrt1 : (-1 : ℝ) * 1 * (f' ^ 2 - g' ^ 2) = -f' ^ 2 + g' ^ 2 := by ring
  rw [hsqrt1, one_mul, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at heq
  set s₁ : ℝ := if 0 < a + g (y x) then 1 else -1
  set s₂ : ℝ := if 0 < Real.sinh θ then 1 else -1
  refine ⟨s₀ * s₁ * s₂, ?_, ?_⟩
  · rcases hs₀ with rfl | rfl <;> dsimp only [s₁, s₂] <;> split_ifs <;> norm_num
  · have ha_abs : |a + g (y x)| = s₁ * (a + g (y x)) := abs_eq_sign_mul (a + g (y x))
    have hsh_abs : |Real.sinh θ| = s₂ * Real.sinh θ := abs_eq_sign_mul (Real.sinh θ)
    have hs₂_ne : s₂ ≠ 0 := by dsimp only [s₂]; split_ifs <;> norm_num
    have hs₂2 : s₂ ^ 2 = 1 := by dsimp only [s₂]; split_ifs <;> norm_num
    rw [ha_abs, hsh_abs] at heq
    rw [div_mul_eq_mul_div, heq]
    field_simp [ha, hsinh, hs₂_ne]
    rw [hs₂2]; ring

end TypeIIBZero

end Papers.arxiv_2111_11147

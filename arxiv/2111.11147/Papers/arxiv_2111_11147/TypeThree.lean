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
# Type-III Twisted Surfaces and Loxodromes (`arXiv:2111.11147`, §3.3)

Formalizes Section 3.3 of Kazan–Altın on Type-III twisted surfaces `\label{tip3}` / `(25)` in
Lorentz-Minkowski 3-space $E_1^3$, including the rotation decomposition, differentiability,
coordinate partial derivatives, the first fundamental form `(26)` (repaired), Theorem 4 `(27)`
(repaired), and the `b = 0` specialization `(28)`–`(30)`.

## Main declarations

- `typeIIISurface`, `typeIIISurface_eq_rot`, `typeIIISurface_differentiableAt`: parametrization
  `(25)`, rotation formula, and Fréchet differentiability.
- `typeIIIS`, `coordPartial_zero_typeIIISurface`, `coordPartial_one_typeIIISurface`, `typeIII_g11`,
  `typeIII_g12`, `typeIII_g22`, `typeIII_surfaceDet`: partial derivatives and first fundamental form
  `(26)` (repaired).
- `typeIII_loxodrome_ode`: repaired Theorem 4 `(27)`.
- `typeIII_g11_b_zero`, `typeIII_g12_b_zero`, `typeIII_surfaceDet_b_zero`,
  `typeIII_timelike_b_zero`, `typeIII_meridian_timelike_b_zero`,
  `typeIII_loxodrome_b_zero_eq29`, `typeIII_loxodrome_b_zero_eq30`: the `b = 0` specialization
  `(28)`–`(30)`.

## Source correspondence

- `Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex`:
  - Eq. `\label{tip3}` (lines 204–207) and Section 3.3, eqs. `(25)`–`(30)` & Theorem 4
    (lines 637–751).

## Formalization Notes (repaired here)

- In `(26)` (line 657) and Theorem 4 `(27)` (lines 681, 689, 698, 713), the last term of the
  factor `typeIIIS` is printed as `4 f cos(bx) (-a + g cosh(bx))`; the true identity is
  `4 f cos(bx) (-a + g sin(bx))`.
- In Theorem 4 `(27)` (lines 692–715), the printed radicand omits the factor `S` on
  `f'² + g'²` and flips the inner sign, and the printed denominator factors `S` out of the
  `2 b² (f g' - f' g)²` term. The true radicand is
  `√(p * ((f'^2 + g'^2) * S - 2 * b^2 * (f * g' - f' * g)^2) / 2)` and the true denominator is
  `2 * b^2 * (f * g' - f' * g)^2 - q * r * (f'^2 + g'^2) * (-p * A^2 + q * r) * S`.
-/

public section

noncomputable section

open Matrix PseudoEuclidean

namespace Papers.arxiv_2111_11147

/-! ### 1. Type-III Parametrization and Differentiability (`\ref{tip3}`, `(25)`) -/

section TypeIIIParametrization

/-- Type-III twisted surface parametrization `(25)` in `E_1^3` obtained by
rotating `(f(y), g(y), 0)` about the line through `(a, 0, 0)` parallel to the `z`-axis with
rate `b` followed by hyperbolic rotation about the `y`-axis. -/
def typeIIISurface (f g : ℝ → ℝ) (a b : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let x := p 0; let y := p 1
  ![(a + f y * Real.cos (b * x) - g y * Real.sin (b * x)) * Real.cosh x,
    f y * Real.sin (b * x) + g y * Real.cos (b * x),
    (a + f y * Real.cos (b * x) - g y * Real.sin (b * x)) * Real.sinh x]

lemma typeIIISurface_def :
    typeIIISurface = fun f g a b p ↦
      ![(a + f (p 1) * Real.cos (b * p 0) - g (p 1) * Real.sin (b * p 0)) * Real.cosh (p 0),
        f (p 1) * Real.sin (b * p 0) + g (p 1) * Real.cos (b * p 0),
        (a + f (p 1) * Real.cos (b * p 0) - g (p 1) * Real.sin (b * p 0)) * Real.sinh (p 0)] := by
  funext f g a b p
  rw [typeIIISurface]

@[simp]
lemma typeIIISurface_apply (f g : ℝ → ℝ) (a b : ℝ) (p : Fin 2 → ℝ) :
    typeIIISurface f g a b p =
      ![(a + f (p 1) * Real.cos (b * p 0) - g (p 1) * Real.sin (b * p 0)) * Real.cosh (p 0),
        f (p 1) * Real.sin (b * p 0) + g (p 1) * Real.cos (b * p 0),
        (a + f (p 1) * Real.cos (b * p 0) - g (p 1) * Real.sin (b * p 0)) * Real.sinh (p 0)] := by
  rw [typeIIISurface]

/-- Rotation matrix form `\ref{tip3}` of the Type-III twisted surface `(25)`. -/
theorem typeIIISurface_eq_rot (f g : ℝ → ℝ) (a b x y : ℝ) :
    typeIIISurface f g a b ![x, y] =
      rotY x *ᵥ (![a, 0, 0] + rotZ (b * x) *ᵥ ![f y, g y, 0]) := by
  simp only [typeIIISurface_apply, rotZ_mulVec, rotY_mulVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply,
    Matrix.cons_val_fin_one, mul_zero, add_zero]
  ext i
  fin_cases i <;> simp <;> ring

/-- If `f` and `g` are differentiable at `y`, then `typeIIISurface f g a b` is Fréchet
differentiable at `![x, y]`. -/
theorem typeIIISurface_differentiableAt {f g : ℝ → ℝ} {a b x y : ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    DifferentiableAt ℝ (typeIIISurface f g a b) ![x, y] := by
  rw [differentiableAt_pi]
  have hp0 : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ p 0) ![x, y] :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ p 1) ![x, y] :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).differentiableAt
  have hf1 : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ f (p 1)) ![x, y] := hf.comp ![x, y] hp1
  have hg1 : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ g (p 1)) ![x, y] := hg.comp ![x, y] hp1
  have hcos : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ Real.cos (b * p 0)) ![x, y] :=
    (hp0.const_mul b).cos
  have hsin : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ Real.sin (b * p 0)) ![x, y] :=
    (hp0.const_mul b).sin
  have hR : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦
      a + f (p 1) * Real.cos (b * p 0) - g (p 1) * Real.sin (b * p 0)) ![x, y] := by
    convert ((differentiableAt_const a).add (hf1.mul hcos)).sub (hg1.mul hsin) using 1
  intro i
  fin_cases i
  · convert hR.mul hp0.cosh using 1; ext p; simp [typeIIISurface_apply]
  · convert (hf1.mul hsin).add (hg1.mul hcos) using 1; ext p; simp [typeIIISurface_apply]
  · convert hR.mul hp0.sinh using 1; ext p; simp [typeIIISurface_apply]

end TypeIIIParametrization

/-! ### 2. Partial Derivatives and First Fundamental Form (Repaired Eq. `(26)`) -/

section TypeIIIMetric

/-- Repaired auxiliary metric factor `S(x, y) = 2 g₁₁(x, y)` for the Type-III twisted surface
`(25)` (`4 f cos(bx) (-a + g sin(bx))` replacing the printed `cosh(bx)` typo). -/
def typeIIIS (f g : ℝ → ℝ) (a b x y : ℝ) : ℝ :=
  -2 * a ^ 2 - (1 - 2 * b ^ 2 + Real.cos (2 * b * x)) * f y ^ 2 +
  (2 * b ^ 2 - 1 + Real.cos (2 * b * x)) * g y ^ 2 +
  4 * a * g y * Real.sin (b * x) + 4 * f y * Real.cos (b * x) * (-a + g y * Real.sin (b * x))

lemma typeIIIS_def :
    typeIIIS = fun f g a b x y ↦
      -2 * a ^ 2 - (1 - 2 * b ^ 2 + Real.cos (2 * b * x)) * f y ^ 2 +
      (2 * b ^ 2 - 1 + Real.cos (2 * b * x)) * g y ^ 2 +
      4 * a * g y * Real.sin (b * x) +
      4 * f y * Real.cos (b * x) * (-a + g y * Real.sin (b * x)) := by
  funext f g a b x y
  rw [typeIIIS]

lemma typeIIIS_apply (f g : ℝ → ℝ) (a b x y : ℝ) :
    typeIIIS f g a b x y =
      -2 * a ^ 2 - (1 - 2 * b ^ 2 + Real.cos (2 * b * x)) * f y ^ 2 +
      (2 * b ^ 2 - 1 + Real.cos (2 * b * x)) * g y ^ 2 +
      4 * a * g y * Real.sin (b * x) +
      4 * f y * Real.cos (b * x) * (-a + g y * Real.sin (b * x)) := by
  rw [typeIIIS]

@[simp]
lemma typeIIIS_b_zero (f g : ℝ → ℝ) (a x y : ℝ) :
    typeIIIS f g a 0 x y = -2 * (a + f y) ^ 2 := by
  simp only [typeIIIS_apply, mul_zero, zero_mul, Real.cos_zero, Real.sin_zero]
  ring

private lemma hasDerivAt_typeIIISurface_x (f g : ℝ → ℝ) (a b x y : ℝ) :
    HasDerivAt (fun t ↦ typeIIISurface f g a b ![t, y])
      ![(-b * (f y * Real.sin (b * x) + g y * Real.cos (b * x))) * Real.cosh x +
          (a + f y * Real.cos (b * x) - g y * Real.sin (b * x)) * Real.sinh x,
        b * (f y * Real.cos (b * x) - g y * Real.sin (b * x)),
        (-b * (f y * Real.sin (b * x) + g y * Real.cos (b * x))) * Real.sinh x +
          (a + f y * Real.cos (b * x) - g y * Real.sin (b * x)) * Real.cosh x] x := by
  have hbx : HasDerivAt (fun t ↦ b * t) b x := by
    simpa using (hasDerivAt_id' x).const_mul b
  have hcos : HasDerivAt (fun t ↦ Real.cos (b * t)) (-Real.sin (b * x) * b) x :=
    (Real.hasDerivAt_cos (b * x)).comp x hbx
  have hsin : HasDerivAt (fun t ↦ Real.sin (b * t)) (Real.cos (b * x) * b) x :=
    (Real.hasDerivAt_sin (b * x)).comp x hbx
  have hR : HasDerivAt (fun t ↦ a + f y * Real.cos (b * t) - g y * Real.sin (b * t))
      (-b * (f y * Real.sin (b * x) + g y * Real.cos (b * x))) x := by
    convert ((hasDerivAt_const x a).add (hcos.const_mul (f y))).sub (hsin.const_mul (g y))
      using 1
    ring
  have hU : HasDerivAt (fun t ↦ f y * Real.sin (b * t) + g y * Real.cos (b * t))
      (b * (f y * Real.cos (b * x) - g y * Real.sin (b * x))) x := by
    convert (hsin.const_mul (f y)).add (hcos.const_mul (g y)) using 1
    ring
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · convert hR.mul (Real.hasDerivAt_cosh x) using 1
    · ext t; simp [typeIIISurface_apply]
    · simp
  · simpa [typeIIISurface_apply] using hU
  · convert hR.mul (Real.hasDerivAt_sinh x) using 1
    · ext t; simp [typeIIISurface_apply]
    · simp

/-- First coordinate partial `Ω_x(x, y)` of the Type-III twisted surface `(25)`. -/
theorem coordPartial_zero_typeIIISurface (f g : ℝ → ℝ) (a b x y : ℝ) :
    coordPartial 0 (typeIIISurface f g a b) ![x, y] =
      ![(-b * (f y * Real.sin (b * x) + g y * Real.cos (b * x))) * Real.cosh x +
          (a + f y * Real.cos (b * x) - g y * Real.sin (b * x)) * Real.sinh x,
        b * (f y * Real.cos (b * x) - g y * Real.sin (b * x)),
        (-b * (f y * Real.sin (b * x) + g y * Real.cos (b * x))) * Real.sinh x +
          (a + f y * Real.cos (b * x) - g y * Real.sin (b * x)) * Real.cosh x] := by
  rw [coordPartial_zero_pair, (hasDerivAt_typeIIISurface_x f g a b x y).deriv]

private lemma hasDerivAt_typeIIISurface_y {f g : ℝ → ℝ} {a b x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    HasDerivAt (fun t ↦ typeIIISurface f g a b ![x, t])
      ![(f' * Real.cos (b * x) - g' * Real.sin (b * x)) * Real.cosh x,
        f' * Real.sin (b * x) + g' * Real.cos (b * x),
        (f' * Real.cos (b * x) - g' * Real.sin (b * x)) * Real.sinh x] y := by
  have hR : HasDerivAt (fun t ↦ a + f t * Real.cos (b * x) - g t * Real.sin (b * x))
      (f' * Real.cos (b * x) - g' * Real.sin (b * x)) y := by
    convert ((hasDerivAt_const y a).add (hf.mul_const (Real.cos (b * x)))).sub
      (hg.mul_const (Real.sin (b * x))) using 1
    ring
  have hU : HasDerivAt (fun t ↦ f t * Real.sin (b * x) + g t * Real.cos (b * x))
      (f' * Real.sin (b * x) + g' * Real.cos (b * x)) y := by
    convert (hf.mul_const (Real.sin (b * x))).add (hg.mul_const (Real.cos (b * x))) using 1
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [typeIIISurface_apply] using hR.mul_const (Real.cosh x)
  · simpa [typeIIISurface_apply] using hU
  · simpa [typeIIISurface_apply] using hR.mul_const (Real.sinh x)

/-- Second coordinate partial `Ω_y(x, y)` of the Type-III twisted surface `(25)`. -/
theorem coordPartial_one_typeIIISurface {f g : ℝ → ℝ} {a b x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    coordPartial 1 (typeIIISurface f g a b) ![x, y] =
      ![(f' * Real.cos (b * x) - g' * Real.sin (b * x)) * Real.cosh x,
        f' * Real.sin (b * x) + g' * Real.cos (b * x),
        (f' * Real.cos (b * x) - g' * Real.sin (b * x)) * Real.sinh x] := by
  rw [coordPartial_one_pair, (hasDerivAt_typeIIISurface_y (a := a) (b := b) (x := x) hf hg).deriv]

/-- **Repaired equation `(26)` (`g₁₁`):** `g₁₁ = typeIIIS f g a b x y / 2`. -/
theorem typeIII_g11 (f g : ℝ → ℝ) (a b x y : ℝ) :
    g11 (typeIIISurface f g a b) x y = typeIIIS f g a b x y / 2 := by
  rw [g11_eq_inner, coordPartial_zero_typeIIISurface, minkowski3Inner_apply, typeIIIS_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set A := -b * (f y * Real.sin (b * x) + g y * Real.cos (b * x))
  set B := a + f y * Real.cos (b * x) - g y * Real.sin (b * x)
  have hhyp : (A * Real.cosh x + B * Real.sinh x) * (A * Real.cosh x + B * Real.sinh x) -
      (A * Real.sinh x + B * Real.cosh x) * (A * Real.sinh x + B * Real.cosh x) =
      A ^ 2 - B ^ 2 := by
    linear_combination (A ^ 2 - B ^ 2) * Real.cosh_sq_sub_sinh_sq x
  have hcos2 : Real.cos (2 * b * x) = 2 * Real.cos (b * x) ^ 2 - 1 := by
    rw [show 2 * b * x = 2 * (b * x) by ring, Real.cos_two_mul]
  have hsc := Real.sin_sq_add_cos_sq (b * x)
  have htrig : A ^ 2 - B ^ 2 +
      b * (f y * Real.cos (b * x) - g y * Real.sin (b * x)) *
        (b * (f y * Real.cos (b * x) - g y * Real.sin (b * x))) =
      (-2 * a ^ 2 - (1 - 2 * b ^ 2 + Real.cos (2 * b * x)) * f y ^ 2 +
        (2 * b ^ 2 - 1 + Real.cos (2 * b * x)) * g y ^ 2 +
        4 * a * g y * Real.sin (b * x) +
        4 * f y * Real.cos (b * x) * (-a + g y * Real.sin (b * x))) / 2 := by
    rw [hcos2]
    dsimp only [A, B]
    linear_combination (b ^ 2 * f y ^ 2 + (b ^ 2 - 1) * g y ^ 2) * hsc
  linarith

/-- **Equation `(26)` (`g₁₂`):** `g₁₂ = b * (f(y) g'(y) - f'(y) g(y))`. -/
theorem typeIII_g12 {f g : ℝ → ℝ} {a b x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    g12 (typeIIISurface f g a b) x y = b * (f y * g' - f' * g y) := by
  rw [g12_eq_inner, coordPartial_zero_typeIIISurface, coordPartial_one_typeIIISurface hf hg,
    minkowski3Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hch := Real.cosh_sq_sub_sinh_sq x
  have hsc := Real.sin_sq_add_cos_sq (b * x)
  set A := -b * (f y * Real.sin (b * x) + g y * Real.cos (b * x))
  set B := a + f y * Real.cos (b * x) - g y * Real.sin (b * x)
  set C := f' * Real.cos (b * x) - g' * Real.sin (b * x)
  have hhyp : (A * Real.cosh x + B * Real.sinh x) * (C * Real.cosh x) -
      (A * Real.sinh x + B * Real.cosh x) * (C * Real.sinh x) = A * C := by
    linear_combination A * C * hch
  have htrig : A * C + b * (f y * Real.cos (b * x) - g y * Real.sin (b * x)) *
      (f' * Real.sin (b * x) + g' * Real.cos (b * x)) = b * (f y * g' - f' * g y) := by
    dsimp only [A, C]
    linear_combination b * (f y * g' - f' * g y) * hsc
  linarith

/-- **Equation `(26)` (`g₂₂`):** `g₂₂ = f'(y)² + g'(y)²`. -/
theorem typeIII_g22 {f g : ℝ → ℝ} {a b x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    g22 (typeIIISurface f g a b) x y = f' ^ 2 + g' ^ 2 := by
  rw [g22_eq_inner, coordPartial_one_typeIIISurface hf hg, minkowski3Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hch := Real.cosh_sq_sub_sinh_sq x
  have hsc := Real.sin_sq_add_cos_sq (b * x)
  set C := f' * Real.cos (b * x) - g' * Real.sin (b * x)
  have hhyp : (C * Real.cosh x) * (C * Real.cosh x) -
      (C * Real.sinh x) * (C * Real.sinh x) = C ^ 2 := by
    linear_combination C ^ 2 * hch
  have htrig : C ^ 2 + (f' * Real.sin (b * x) + g' * Real.cos (b * x)) *
      (f' * Real.sin (b * x) + g' * Real.cos (b * x)) = f' ^ 2 + g' ^ 2 := by
    dsimp only [C]
    linear_combination (f' ^ 2 + g' ^ 2) * hsc
  linarith

/-- Induced metric determinant `g₁₁ g₂₂ - g₁₂²` of the Type-III twisted surface `(25)`. -/
theorem typeIII_surfaceDet {f g : ℝ → ℝ} {a b x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    surfaceDet (typeIIISurface f g a b) x y =
      ((f' ^ 2 + g' ^ 2) * typeIIIS f g a b x y - 2 * b ^ 2 * (f y * g' - f' * g y) ^ 2) / 2 := by
  rw [surfaceDet_def, typeIII_g11, typeIII_g12 hf hg, typeIII_g22 hf hg]
  ring

end TypeIIIMetric

/-! ### 3. Repaired Theorem 4 (`(27)`) -/

section TypeIIITheorem4

/-- **Repaired Theorem 4 (`(27)`):** differential equation of a loxodrome of causal signature
`(p, q, r)` and angle `θ` on the Type-III twisted surface `(25)`. -/
theorem typeIII_loxodrome_ode {f g y : ℝ → ℝ} {a b x y' f' g' p q r θ : ℝ}
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) (hr : r = 1 ∨ r = -1)
    (hf : HasDerivAt f f' (y x)) (hg : HasDerivAt g g' (y x)) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt (typeIIISurface f g a b) y x p q r θ)
    (hden : 2 * b ^ 2 * (f (y x) * g' - f' * g (y x)) ^ 2 -
      q * r * (f' ^ 2 + g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r) *
        typeIIIS f g a b x (y x) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      y' = (-p * q * r * b * (f (y x) * g' - f' * g (y x)) * loxodromeA p q r θ ^ 2 *
          typeIIIS f g a b x (y x) +
        s * (loxodromeB p θ / 2) * typeIIIS f g a b x (y x) *
          Real.sqrt (p * ((f' ^ 2 + g' ^ 2) * typeIIIS f g a b x (y x) -
            2 * b ^ 2 * (f (y x) * g' - f' * g (y x)) ^ 2) / 2)) /
        (2 * b ^ 2 * (f (y x) * g' - f' * g (y x)) ^ 2 -
          q * r * (f' ^ 2 + g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r) *
            typeIIIS f g a b x (y x)) := by
  have hΩ : DifferentiableAt ℝ (typeIIISurface f g a b) ![x, y x] :=
    typeIIISurface_differentiableAt hf.differentiableAt hg.differentiableAt
  have hg11 := typeIII_g11 f g a b x (y x)
  have hg12 := typeIII_g12 (a := a) (b := b) (x := x) hf hg
  have hg22 := typeIII_g22 (a := a) (b := b) (x := x) hf hg
  set S := typeIIIS f g a b x (y x)
  set W := f (y x) * g' - f' * g (y x)
  set D₂ := f' ^ 2 + g' ^ 2
  have hden' : g12 (typeIIISurface f g a b) x (y x) ^ 2 -
      q * r * g11 (typeIIISurface f g a b) x (y x) * g22 (typeIIISurface f g a b) x (y x) *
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

end TypeIIITheorem4

/-! ### 4. The `b = 0` Specialization (`(28)`–`(30)`) -/

section TypeIIIBZero

/-- When `b = 0`, `g₁₁(x, y) = -(a + f(y))²`. -/
theorem typeIII_g11_b_zero (f g : ℝ → ℝ) (a x y : ℝ) :
    g11 (typeIIISurface f g a 0) x y = -(a + f y) ^ 2 := by
  rw [typeIII_g11, typeIIIS_b_zero]; ring

/-- When `b = 0`, the Type-III twisted surface is orthogonal (`g₁₂ = 0`), unconditionally without
differentiability assumptions on `f` or `g`. -/
theorem typeIII_g12_b_zero (f g : ℝ → ℝ) (a x y : ℝ) :
    g12 (typeIIISurface f g a 0) x y = 0 := by
  rw [g12_eq_inner, coordPartial_zero_typeIIISurface, coordPartial_one_pair, minkowski3Inner_apply]
  simp only [zero_mul, neg_zero, add_zero, Real.sin_zero, Real.cos_zero, mul_one, mul_zero,
    sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set F : ℝ → Fin 3 → ℝ := fun t ↦ typeIIISurface f g a 0 ![x, t]
  by_cases hdiff : DifferentiableAt ℝ F y
  · have hpi := hasDerivAt_pi.mp hdiff.hasDerivAt
    have h0 : HasDerivAt (fun t ↦ F t 0) (deriv F y 0) y := hpi 0
    have h2 : HasDerivAt (fun t ↦ F t 2) (deriv F y 2) y := hpi 2
    have hF2 : (fun t ↦ F t 2) = fun t ↦ F t 0 * (Real.sinh x / Real.cosh x) := by
      ext t
      simp only [F, typeIIISurface_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, Real.cos_zero,
        Real.sin_zero, mul_one, mul_zero, sub_zero]
      have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
      field_simp [hcosh]
    have h2' : HasDerivAt (fun t ↦ F t 2) (deriv F y 0 * (Real.sinh x / Real.cosh x)) y := by
      rw [hF2]; exact h0.mul_const (Real.sinh x / Real.cosh x)
    have hrel : deriv F y 2 = deriv F y 0 * (Real.sinh x / Real.cosh x) := h2.unique h2'
    simp only [zero_add]
    rw [hrel]
    have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    field_simp [hcosh]
    ring
  · have hzero : deriv F y = 0 := deriv_zero_of_not_differentiableAt hdiff
    simp only [zero_add]
    rw [hzero]
    simp

/-- When `b = 0`, `surfaceDet = -(a + f(y))² (f'(y)² + g'(y)²)`. -/
theorem typeIII_surfaceDet_b_zero {f g : ℝ → ℝ} {a x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    surfaceDet (typeIIISurface f g a 0) x y = -(a + f y) ^ 2 * (f' ^ 2 + g' ^ 2) := by
  rw [surfaceDet_def, typeIII_g11_b_zero, typeIII_g12_b_zero]
  rw [typeIII_g22 (a := a) (b := 0) (x := x) hf hg]
  ring

/-- When `b = 0`, `a + f(y) ≠ 0`, and `f'(y)² + g'(y)² ≠ 0`, the Type-III twisted surface is
timelike (never spacelike) at `(x, y)`. -/
theorem typeIII_timelike_b_zero {f g : ℝ → ℝ} {a x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y)
    (ha : a + f y ≠ 0) (hfg : f' ^ 2 + g' ^ 2 ≠ 0) :
    IsTimelikeSurfaceAt (typeIIISurface f g a 0) x y ∧
      ¬ IsSpacelikeSurfaceAt (typeIIISurface f g a 0) x y := by
  have hdet : surfaceDet (typeIIISurface f g a 0) x y < 0 := by
    rw [typeIII_surfaceDet_b_zero hf hg]
    have ha2 : 0 < (a + f y) ^ 2 := sq_pos_of_ne_zero ha
    have hfg_pos : 0 < f' ^ 2 + g' ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hfg)
    nlinarith
  refine ⟨isTimelikeSurfaceAt_of_surfaceDet_neg hdet, ?_⟩
  rw [isSpacelikeSurfaceAt_iff]
  rintro ⟨_, hpos⟩
  exact lt_asymm hdet hpos

/-- When `b = 0` and `a + f(y₀) ≠ 0`, the meridian `x ↦ Ω(x, y₀)` (`(28)`) is timelike (never
spacelike) at `x` (so `p = 1` or `r = 1` cannot occur when `b = 0`). -/
theorem typeIII_meridian_timelike_b_zero {f g : ℝ → ℝ} {a x y₀ : ℝ} (ha : a + f y₀ ≠ 0) :
    IsTimelikeMeridianAt (typeIIISurface f g a 0) x y₀ ∧
      ¬ IsSpacelikeMeridianAt (typeIIISurface f g a 0) x y₀ := by
  have hg11 : g11 (typeIIISurface f g a 0) x y₀ < 0 := by
    rw [typeIII_g11_b_zero]
    linarith [sq_pos_of_ne_zero ha]
  rw [isTimelikeMeridianAt_iff, isSpacelikeMeridianAt_iff]
  exact ⟨hg11, not_lt.mpr hg11.le⟩

private lemma abs_eq_sign_mul (z : ℝ) :
    |z| = (if 0 < z then (1 : ℝ) else -1) * z := by
  split_ifs with hz
  · rw [one_mul, abs_of_pos hz]
  · rw [neg_one_mul, abs_of_nonpos (not_lt.mp hz)]

/-- **Equation `(29)`:** spacelike loxodrome (`q = 1`) with timelike meridian (`r = -1`) on the
timelike `b = 0` Type-III twisted surface (`p = -1`). -/
theorem typeIII_loxodrome_b_zero_eq29 {f g y : ℝ → ℝ} {a x y' f' g' θ : ℝ}
    (hf : HasDerivAt f f' (y x)) (hg : HasDerivAt g g' (y x)) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt (typeIIISurface f g a 0) y x (-1) 1 (-1) θ)
    (hsinh : Real.sinh θ ≠ 0) (ha : a + f (y x) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Real.sqrt (f' ^ 2 + g' ^ 2) / (a + f (y x)) * y' = s * (Real.cosh θ / Real.sinh θ) := by
  have hΩ : DifferentiableAt ℝ (typeIIISurface f g a 0) ![x, y x] :=
    typeIIISurface_differentiableAt hf.differentiableAt hg.differentiableAt
  have hqr : (1 : ℝ) * (-1) = -1 := by norm_num
  have hA : loxodromeA (-1) 1 (-1) θ = Real.cosh θ := loxodromeA_neg_one_neg hqr θ
  have hrad : (1 : ℝ) * (-1) - (-1) * loxodromeA (-1) 1 (-1) θ ^ 2 = Real.sinh θ ^ 2 := by
    rw [hA]
    linear_combination Real.cosh_sq_sub_sinh_sq θ
  have hA_den : (1 : ℝ) * (-1) - (-1) * loxodromeA (-1) 1 (-1) θ ^ 2 ≠ 0 := by
    rw [hrad]
    exact pow_ne_zero 2 hsinh
  obtain ⟨s₀, hs₀, heq⟩ := general_loxodrome_ode_of_g12_zero (by norm_num) (by norm_num)
    (by norm_num) hΩ hy hlox (typeIII_g12_b_zero f g a x (y x)) hA_den
  rw [typeIII_g11_b_zero, typeIII_g22 (a := a) (b := 0) (x := x) hf hg, hrad, hA] at heq
  have hsqrt1 : (-1 : ℝ) * (-1) * (f' ^ 2 + g' ^ 2) = f' ^ 2 + g' ^ 2 := by ring
  have hsqrt2 : (-1 : ℝ) * -(a + f (y x)) ^ 2 = (a + f (y x)) ^ 2 := by ring
  rw [hsqrt1, hsqrt2, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at heq
  set s₁ : ℝ := if 0 < a + f (y x) then 1 else -1
  set s₂ : ℝ := if 0 < Real.sinh θ then 1 else -1
  refine ⟨s₀ * s₁ * s₂, ?_, ?_⟩
  · rcases hs₀ with rfl | rfl <;> dsimp only [s₁, s₂] <;> split_ifs <;> norm_num
  · have ha_abs : |a + f (y x)| = s₁ * (a + f (y x)) := abs_eq_sign_mul (a + f (y x))
    have hsh_abs : |Real.sinh θ| = s₂ * Real.sinh θ := abs_eq_sign_mul (Real.sinh θ)
    have hs₂_ne : s₂ ≠ 0 := by dsimp only [s₂]; split_ifs <;> norm_num
    have hs₂2 : s₂ ^ 2 = 1 := by dsimp only [s₂]; split_ifs <;> norm_num
    rw [ha_abs, hsh_abs] at heq
    have heq' : Real.sqrt (f' ^ 2 + g' ^ 2) * y' / (a + f (y x)) =
        s₀ * s₁ * s₂ * (Real.cosh θ / Real.sinh θ) := by
      rw [heq]
      field_simp [ha, hsinh, hs₂_ne]
      rw [hs₂2]
      ring
    linarith [show Real.sqrt (f' ^ 2 + g' ^ 2) / (a + f (y x)) * y' =
      Real.sqrt (f' ^ 2 + g' ^ 2) * y' / (a + f (y x)) by ring]

/-- **Equation `(30)`:** timelike loxodrome (`q = -1`) with timelike meridian (`r = -1`) on the
timelike `b = 0` Type-III twisted surface (`p = -1`). -/
theorem typeIII_loxodrome_b_zero_eq30 {f g y : ℝ → ℝ} {a x y' f' g' θ : ℝ}
    (hf : HasDerivAt f f' (y x)) (hg : HasDerivAt g g' (y x)) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt (typeIIISurface f g a 0) y x (-1) (-1) (-1) θ)
    (ha : a + f (y x) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Real.sqrt (f' ^ 2 + g' ^ 2) / (a + f (y x)) * y' = s * Real.tanh θ := by
  have hΩ : DifferentiableAt ℝ (typeIIISurface f g a 0) ![x, y x] :=
    typeIIISurface_differentiableAt hf.differentiableAt hg.differentiableAt
  have hqr : (-1 : ℝ) * (-1) = 1 := by norm_num
  have hA : loxodromeA (-1) (-1) (-1) θ = Real.sinh θ := loxodromeA_neg_one_pos hqr θ
  have hrad : (-1 : ℝ) * (-1) - (-1) * loxodromeA (-1) (-1) (-1) θ ^ 2 = Real.cosh θ ^ 2 := by
    rw [hA]
    linear_combination -Real.cosh_sq_sub_sinh_sq θ
  have hcosh_pos : 0 < Real.cosh θ := Real.cosh_pos θ
  have hA_den : (-1 : ℝ) * (-1) - (-1) * loxodromeA (-1) (-1) (-1) θ ^ 2 ≠ 0 := by
    rw [hrad]
    exact pow_ne_zero 2 hcosh_pos.ne'
  obtain ⟨s₀, hs₀, heq⟩ := general_loxodrome_ode_of_g12_zero (by norm_num) (by norm_num)
    (by norm_num) hΩ hy hlox (typeIII_g12_b_zero f g a x (y x)) hA_den
  rw [typeIII_g11_b_zero, typeIII_g22 (a := a) (b := 0) (x := x) hf hg, hrad, hA] at heq
  have hsqrt1 : (-1 : ℝ) * (-1) * (f' ^ 2 + g' ^ 2) = f' ^ 2 + g' ^ 2 := by ring
  have hsqrt2 : (-1 : ℝ) * -(a + f (y x)) ^ 2 = (a + f (y x)) ^ 2 := by ring
  rw [hsqrt1, hsqrt2, Real.sqrt_sq_eq_abs, Real.sqrt_sq hcosh_pos.le] at heq
  set s₁ : ℝ := if 0 < a + f (y x) then 1 else -1
  refine ⟨s₀ * s₁, ?_, ?_⟩
  · rcases hs₀ with rfl | rfl <;> dsimp only [s₁] <;> split_ifs <;> norm_num
  · have ha_abs : |a + f (y x)| = s₁ * (a + f (y x)) := abs_eq_sign_mul (a + f (y x))
    rw [ha_abs] at heq
    rw [Real.tanh_eq_sinh_div_cosh]
    have heq' : Real.sqrt (f' ^ 2 + g' ^ 2) * y' / (a + f (y x)) =
        s₀ * s₁ * (Real.sinh θ / Real.cosh θ) := by
      rw [heq]
      field_simp [ha]
    linarith [show Real.sqrt (f' ^ 2 + g' ^ 2) / (a + f (y x)) * y' =
      Real.sqrt (f' ^ 2 + g' ^ 2) * y' / (a + f (y x)) by ring]

end TypeIIIBZero

end Papers.arxiv_2111_11147

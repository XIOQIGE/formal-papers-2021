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
# Type-I Twisted Surfaces and Loxodromes (`arXiv:2111.11147`, §3.1)

Formalizes Section 3.1 of Kazan–Altın on Type-I twisted surfaces `\label{tip1}` / `(11)` in
Lorentz-Minkowski 3-space $E_1^3$, including the rotation decomposition, differentiability,
coordinate partial derivatives, the first fundamental form `(12)`, Theorem 2 `(13)` (repaired),
and the `b = 0` specialization `(14)`–`(17)`.

## Main declarations

- `typeISurface`, `typeISurface_eq_rot`, `typeISurface_differentiableAt`: parametrization
  `(11)`, rotation formula, and Fréchet differentiability.
- `typeIS`, `coordPartial_zero_typeISurface`, `coordPartial_one_typeISurface`, `typeI_g11`,
  `typeI_g12`, `typeI_g22`, `typeI_surfaceDet`: partial derivatives and first fundamental form
  `(12)`.
- `typeI_loxodrome_ode`: repaired Theorem 2 `(13)`.
- `typeI_g11_b_zero`, `typeI_g12_b_zero`, `typeI_surfaceDet_b_zero`,
  `typeI_meridian_spacelike_b_zero`, `typeI_spacelike_b_zero`, `typeI_timelike_b_zero`,
  `typeI_loxodrome_b_zero_eq15`, `typeI_loxodrome_b_zero_eq16`, `typeI_loxodrome_b_zero_eq17`:
  the `b = 0` specialization `(14)`–`(17)`.

## Source correspondence

- Source file in `arXiv:2111.11147`:
  `Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex` — Eq. `\label{tip1}`
  (lines 184–187) and Section 3.1, eqs. `(11)`–`(17)` & Theorem 2 (lines 396–512).

## Formalization Notes (repaired here)

- In Theorem 2 `(13)` (lines 429–472), the printed radicand flips the inner sign and mis-factors
  `typeIS` out of `2 b² (f' g - f g')²`, and the printed denominator likewise factors `typeIS` out
  of `2 b² (f' g - f g')²`. The true radicand is
  `√(p * ((f'^2 - g'^2) * S - 2 * b^2 * (f' * g - f * g')^2) / 2)` and the true denominator is
  `2 * b^2 * (f' * g - f * g')^2 - q * r * (f'^2 - g'^2) * (-p * A^2 + q * r) * S`.
-/

public section

noncomputable section

open Matrix PseudoEuclidean

namespace Papers.arxiv_2111_11147

/-! ### 1. Type-I Parametrization and Differentiability (`\ref{tip1}`, `(11)`) -/

section TypeIParametrization

/-- Type-I twisted surface parametrization `(11)` in `E_1^3` obtained by
hyperbolic rotation of `(f(y), 0, g(y))` about the line through `(a, 0, 0)` parallel to the
`y`-axis with rate `b` followed by rotation about the `z`-axis. -/
def typeISurface (f g : ℝ → ℝ) (a b : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let x := p 0; let y := p 1
  ![(a + f y * Real.cosh (b * x) + g y * Real.sinh (b * x)) * Real.cos x,
    (a + f y * Real.cosh (b * x) + g y * Real.sinh (b * x)) * Real.sin x,
    f y * Real.sinh (b * x) + g y * Real.cosh (b * x)]

lemma typeISurface_def :
    typeISurface = fun f g a b p ↦
      ![(a + f (p 1) * Real.cosh (b * p 0) + g (p 1) * Real.sinh (b * p 0)) * Real.cos (p 0),
        (a + f (p 1) * Real.cosh (b * p 0) + g (p 1) * Real.sinh (b * p 0)) * Real.sin (p 0),
        f (p 1) * Real.sinh (b * p 0) + g (p 1) * Real.cosh (b * p 0)] := by
  funext f g a b p
  rw [typeISurface]

@[simp]
lemma typeISurface_apply (f g : ℝ → ℝ) (a b : ℝ) (p : Fin 2 → ℝ) :
    typeISurface f g a b p =
      ![(a + f (p 1) * Real.cosh (b * p 0) + g (p 1) * Real.sinh (b * p 0)) * Real.cos (p 0),
        (a + f (p 1) * Real.cosh (b * p 0) + g (p 1) * Real.sinh (b * p 0)) * Real.sin (p 0),
        f (p 1) * Real.sinh (b * p 0) + g (p 1) * Real.cosh (b * p 0)] := by
  rw [typeISurface]

/-- Rotation matrix form `\ref{tip1}` of the Type-I twisted surface `(11)`. -/
theorem typeISurface_eq_rot (f g : ℝ → ℝ) (a b x y : ℝ) :
    typeISurface f g a b ![x, y] =
      rotZ x *ᵥ (![a, 0, 0] + rotY (b * x) *ᵥ ![f y, 0, g y]) := by
  simp only [typeISurface_apply, rotZ_mulVec, rotY_mulVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply,
    Matrix.cons_val_fin_one, mul_zero, add_zero, sub_zero]
  ext i
  fin_cases i <;> simp <;> ring

/-- If `f` and `g` are differentiable at `y`, then `typeISurface f g a b` is Fréchet
differentiable at `![x, y]`. -/
theorem typeISurface_differentiableAt {f g : ℝ → ℝ} {a b x y : ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    DifferentiableAt ℝ (typeISurface f g a b) ![x, y] := by
  rw [differentiableAt_pi]
  have hp0 : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ p 0) ![x, y] :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ p 1) ![x, y] :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).differentiableAt
  have hf1 : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ f (p 1)) ![x, y] := hf.comp ![x, y] hp1
  have hg1 : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ g (p 1)) ![x, y] := hg.comp ![x, y] hp1
  have hch : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ Real.cosh (b * p 0)) ![x, y] :=
    (hp0.const_mul b).cosh
  have hsh : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ Real.sinh (b * p 0)) ![x, y] :=
    (hp0.const_mul b).sinh
  have hR : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦
      a + f (p 1) * Real.cosh (b * p 0) + g (p 1) * Real.sinh (b * p 0)) ![x, y] := by
    convert ((differentiableAt_const a).add (hf1.mul hch)).add (hg1.mul hsh) using 1
  intro i
  fin_cases i
  · convert hR.mul hp0.cos using 1; ext p; simp [typeISurface_apply]
  · convert hR.mul hp0.sin using 1; ext p; simp [typeISurface_apply]
  · convert (hf1.mul hsh).add (hg1.mul hch) using 1; ext p; simp [typeISurface_apply]

end TypeIParametrization

/-! ### 2. Partial Derivatives and First Fundamental Form (`(12)`) -/

section TypeIMetric

/-- Auxiliary metric factor `S(x, y) = 2 g₁₁(x, y)` for the Type-I twisted surface `(11)`. -/
def typeIS (f g : ℝ → ℝ) (a b x y : ℝ) : ℝ :=
  2 * a ^ 2 + (1 - 2 * b ^ 2 + Real.cosh (2 * b * x)) * f y ^ 2 +
  (2 * b ^ 2 - 1 + Real.cosh (2 * b * x)) * g y ^ 2 +
  4 * a * g y * Real.sinh (b * x) + 4 * f y * Real.cosh (b * x) * (a + g y * Real.sinh (b * x))

lemma typeIS_def :
    typeIS = fun f g a b x y ↦
      2 * a ^ 2 + (1 - 2 * b ^ 2 + Real.cosh (2 * b * x)) * f y ^ 2 +
      (2 * b ^ 2 - 1 + Real.cosh (2 * b * x)) * g y ^ 2 +
      4 * a * g y * Real.sinh (b * x) +
      4 * f y * Real.cosh (b * x) * (a + g y * Real.sinh (b * x)) := by
  funext f g a b x y
  rw [typeIS]

lemma typeIS_apply (f g : ℝ → ℝ) (a b x y : ℝ) :
    typeIS f g a b x y =
      2 * a ^ 2 + (1 - 2 * b ^ 2 + Real.cosh (2 * b * x)) * f y ^ 2 +
      (2 * b ^ 2 - 1 + Real.cosh (2 * b * x)) * g y ^ 2 +
      4 * a * g y * Real.sinh (b * x) +
      4 * f y * Real.cosh (b * x) * (a + g y * Real.sinh (b * x)) := by
  rw [typeIS]

@[simp]
lemma typeIS_b_zero (f g : ℝ → ℝ) (a x y : ℝ) :
    typeIS f g a 0 x y = 2 * (a + f y) ^ 2 := by
  simp only [typeIS_apply, mul_zero, zero_mul, Real.cosh_zero, Real.sinh_zero]
  ring

private lemma hasDerivAt_typeISurface_x (f g : ℝ → ℝ) (a b x y : ℝ) :
    HasDerivAt (fun t ↦ typeISurface f g a b ![t, y])
      ![(b * (f y * Real.sinh (b * x) + g y * Real.cosh (b * x))) * Real.cos x -
          (a + f y * Real.cosh (b * x) + g y * Real.sinh (b * x)) * Real.sin x,
        (b * (f y * Real.sinh (b * x) + g y * Real.cosh (b * x))) * Real.sin x +
          (a + f y * Real.cosh (b * x) + g y * Real.sinh (b * x)) * Real.cos x,
        b * (f y * Real.cosh (b * x) + g y * Real.sinh (b * x))] x := by
  have hbx : HasDerivAt (fun t ↦ b * t) b x := by
    simpa using (hasDerivAt_id' x).const_mul b
  have hch : HasDerivAt (fun t ↦ Real.cosh (b * t)) (Real.sinh (b * x) * b) x :=
    (Real.hasDerivAt_cosh (b * x)).comp x hbx
  have hsh : HasDerivAt (fun t ↦ Real.sinh (b * t)) (Real.cosh (b * x) * b) x :=
    (Real.hasDerivAt_sinh (b * x)).comp x hbx
  have hR : HasDerivAt (fun t ↦ a + f y * Real.cosh (b * t) + g y * Real.sinh (b * t))
      (b * (f y * Real.sinh (b * x) + g y * Real.cosh (b * x))) x := by
    convert ((hasDerivAt_const x a).add (hch.const_mul (f y))).add (hsh.const_mul (g y))
      using 1
    ring
  have hZ : HasDerivAt (fun t ↦ f y * Real.sinh (b * t) + g y * Real.cosh (b * t))
      (b * (f y * Real.cosh (b * x) + g y * Real.sinh (b * x))) x := by
    convert (hsh.const_mul (f y)).add (hch.const_mul (g y)) using 1
    ring
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · convert hR.mul (Real.hasDerivAt_cos x) using 1
    · ext t; simp [typeISurface_apply]
    · simp; ring
  · convert hR.mul (Real.hasDerivAt_sin x) using 1
    · ext t; simp [typeISurface_apply]
    · simp
  · simpa [typeISurface_apply] using hZ

/-- First coordinate partial `Ω_x(x, y)` of the Type-I twisted surface `(11)`. -/
theorem coordPartial_zero_typeISurface (f g : ℝ → ℝ) (a b x y : ℝ) :
    coordPartial 0 (typeISurface f g a b) ![x, y] =
      ![(b * (f y * Real.sinh (b * x) + g y * Real.cosh (b * x))) * Real.cos x -
          (a + f y * Real.cosh (b * x) + g y * Real.sinh (b * x)) * Real.sin x,
        (b * (f y * Real.sinh (b * x) + g y * Real.cosh (b * x))) * Real.sin x +
          (a + f y * Real.cosh (b * x) + g y * Real.sinh (b * x)) * Real.cos x,
        b * (f y * Real.cosh (b * x) + g y * Real.sinh (b * x))] := by
  rw [coordPartial_zero_pair, (hasDerivAt_typeISurface_x f g a b x y).deriv]

private lemma hasDerivAt_typeISurface_y {f g : ℝ → ℝ} {a b x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    HasDerivAt (fun t ↦ typeISurface f g a b ![x, t])
      ![(f' * Real.cosh (b * x) + g' * Real.sinh (b * x)) * Real.cos x,
        (f' * Real.cosh (b * x) + g' * Real.sinh (b * x)) * Real.sin x,
        f' * Real.sinh (b * x) + g' * Real.cosh (b * x)] y := by
  have hR : HasDerivAt (fun t ↦ a + f t * Real.cosh (b * x) + g t * Real.sinh (b * x))
      (f' * Real.cosh (b * x) + g' * Real.sinh (b * x)) y := by
    convert ((hasDerivAt_const y a).add (hf.mul_const (Real.cosh (b * x)))).add
      (hg.mul_const (Real.sinh (b * x))) using 1
    ring
  have hZ : HasDerivAt (fun t ↦ f t * Real.sinh (b * x) + g t * Real.cosh (b * x))
      (f' * Real.sinh (b * x) + g' * Real.cosh (b * x)) y :=
    (hf.mul_const (Real.sinh (b * x))).add (hg.mul_const (Real.cosh (b * x)))
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [typeISurface_apply] using hR.mul_const (Real.cos x)
  · simpa [typeISurface_apply] using hR.mul_const (Real.sin x)
  · simpa [typeISurface_apply] using hZ

/-- Second coordinate partial `Ω_y(x, y)` of the Type-I twisted surface `(11)`. -/
theorem coordPartial_one_typeISurface {f g : ℝ → ℝ} {a b x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    coordPartial 1 (typeISurface f g a b) ![x, y] =
      ![(f' * Real.cosh (b * x) + g' * Real.sinh (b * x)) * Real.cos x,
        (f' * Real.cosh (b * x) + g' * Real.sinh (b * x)) * Real.sin x,
        f' * Real.sinh (b * x) + g' * Real.cosh (b * x)] := by
  rw [coordPartial_one_pair, (hasDerivAt_typeISurface_y (a := a) (b := b) (x := x) hf hg).deriv]

/-- **Equation `(12)` (`g₁₁`):** `g₁₁ = typeIS f g a b x y / 2`. -/
theorem typeI_g11 (f g : ℝ → ℝ) (a b x y : ℝ) :
    g11 (typeISurface f g a b) x y = typeIS f g a b x y / 2 := by
  rw [g11_eq_inner, coordPartial_zero_typeISurface, minkowski3Inner_apply, typeIS_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set A := b * (f y * Real.sinh (b * x) + g y * Real.cosh (b * x))
  set B := a + f y * Real.cosh (b * x) + g y * Real.sinh (b * x)
  have htrig : (A * Real.cos x - B * Real.sin x) * (A * Real.cos x - B * Real.sin x) +
      (A * Real.sin x + B * Real.cos x) * (A * Real.sin x + B * Real.cos x) =
      A ^ 2 + B ^ 2 := by
    linear_combination (A ^ 2 + B ^ 2) * Real.sin_sq_add_cos_sq x
  have hch2 : Real.cosh (2 * b * x) = Real.cosh (b * x) ^ 2 + Real.sinh (b * x) ^ 2 := by
    rw [show 2 * b * x = 2 * (b * x) by ring, Real.cosh_two_mul]
  have hch := Real.cosh_sq_sub_sinh_sq (b * x)
  have hhyp : A ^ 2 + B ^ 2 -
      b * (f y * Real.cosh (b * x) + g y * Real.sinh (b * x)) *
        (b * (f y * Real.cosh (b * x) + g y * Real.sinh (b * x))) =
      (2 * a ^ 2 + (1 - 2 * b ^ 2 + Real.cosh (2 * b * x)) * f y ^ 2 +
        (2 * b ^ 2 - 1 + Real.cosh (2 * b * x)) * g y ^ 2 +
        4 * a * g y * Real.sinh (b * x) +
        4 * f y * Real.cosh (b * x) * (a + g y * Real.sinh (b * x))) / 2 := by
    rw [hch2]
    dsimp only [A, B]
    linear_combination ((1 / 2 - b ^ 2) * f y ^ 2 + (b ^ 2 - 1 / 2) * g y ^ 2) * hch
  linarith

/-- **Equation `(12)` (`g₁₂`):** `g₁₂ = b * (f'(y) g(y) - f(y) g'(y))`. -/
theorem typeI_g12 {f g : ℝ → ℝ} {a b x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    g12 (typeISurface f g a b) x y = b * (f' * g y - f y * g') := by
  rw [g12_eq_inner, coordPartial_zero_typeISurface, coordPartial_one_typeISurface hf hg,
    minkowski3Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hsc := Real.sin_sq_add_cos_sq x
  have hch := Real.cosh_sq_sub_sinh_sq (b * x)
  set A := b * (f y * Real.sinh (b * x) + g y * Real.cosh (b * x))
  set B := a + f y * Real.cosh (b * x) + g y * Real.sinh (b * x)
  set C := f' * Real.cosh (b * x) + g' * Real.sinh (b * x)
  have htrig : (A * Real.cos x - B * Real.sin x) * (C * Real.cos x) +
      (A * Real.sin x + B * Real.cos x) * (C * Real.sin x) = A * C := by
    linear_combination A * C * hsc
  have hhyp : A * C - b * (f y * Real.cosh (b * x) + g y * Real.sinh (b * x)) *
      (f' * Real.sinh (b * x) + g' * Real.cosh (b * x)) = b * (f' * g y - f y * g') := by
    dsimp only [A, C]
    linear_combination b * (f' * g y - f y * g') * hch
  linarith

/-- **Equation `(12)` (`g₂₂`):** `g₂₂ = f'(y)² - g'(y)²`. -/
theorem typeI_g22 {f g : ℝ → ℝ} {a b x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    g22 (typeISurface f g a b) x y = f' ^ 2 - g' ^ 2 := by
  rw [g22_eq_inner, coordPartial_one_typeISurface hf hg, minkowski3Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hsc := Real.sin_sq_add_cos_sq x
  have hch := Real.cosh_sq_sub_sinh_sq (b * x)
  set C := f' * Real.cosh (b * x) + g' * Real.sinh (b * x)
  have htrig : (C * Real.cos x) * (C * Real.cos x) +
      (C * Real.sin x) * (C * Real.sin x) = C ^ 2 := by
    linear_combination C ^ 2 * hsc
  have hhyp : C ^ 2 - (f' * Real.sinh (b * x) + g' * Real.cosh (b * x)) *
      (f' * Real.sinh (b * x) + g' * Real.cosh (b * x)) = f' ^ 2 - g' ^ 2 := by
    dsimp only [C]
    linear_combination (f' ^ 2 - g' ^ 2) * hch
  linarith

/-- Induced metric determinant `g₁₁ g₂₂ - g₁₂²` of the Type-I twisted surface `(11)`. -/
theorem typeI_surfaceDet {f g : ℝ → ℝ} {a b x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    surfaceDet (typeISurface f g a b) x y =
      ((f' ^ 2 - g' ^ 2) * typeIS f g a b x y - 2 * b ^ 2 * (f' * g y - f y * g') ^ 2) / 2 := by
  rw [surfaceDet_def, typeI_g11, typeI_g12 hf hg, typeI_g22 hf hg]
  ring

end TypeIMetric

/-! ### 3. Repaired Theorem 2 (`(13)`) -/

section TypeITheorem2

/-- **Repaired Theorem 2 (`(13)`):** differential equation of a loxodrome of causal signature
`(p, q, r)` and angle `θ` on the Type-I twisted surface `(11)`. -/
theorem typeI_loxodrome_ode {f g y : ℝ → ℝ} {a b x y' f' g' p q r θ : ℝ}
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) (hr : r = 1 ∨ r = -1)
    (hf : HasDerivAt f f' (y x)) (hg : HasDerivAt g g' (y x)) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt (typeISurface f g a b) y x p q r θ)
    (hden : 2 * b ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 -
      q * r * (f' ^ 2 - g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r) *
        typeIS f g a b x (y x) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      y' = (-p * q * r * b * (f' * g (y x) - f (y x) * g') * loxodromeA p q r θ ^ 2 *
          typeIS f g a b x (y x) +
        s * (loxodromeB p θ / 2) * typeIS f g a b x (y x) *
          Real.sqrt (p * ((f' ^ 2 - g' ^ 2) * typeIS f g a b x (y x) -
            2 * b ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2) / 2)) /
        (2 * b ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 -
          q * r * (f' ^ 2 - g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r) *
            typeIS f g a b x (y x)) := by
  have hΩ : DifferentiableAt ℝ (typeISurface f g a b) ![x, y x] :=
    typeISurface_differentiableAt hf.differentiableAt hg.differentiableAt
  have hg11 := typeI_g11 f g a b x (y x)
  have hg12 := typeI_g12 (a := a) (b := b) (x := x) hf hg
  have hg22 := typeI_g22 (a := a) (b := b) (x := x) hf hg
  set S := typeIS f g a b x (y x)
  set W := f' * g (y x) - f (y x) * g'
  set D₂ := f' ^ 2 - g' ^ 2
  have hden' : g12 (typeISurface f g a b) x (y x) ^ 2 -
      q * r * g11 (typeISurface f g a b) x (y x) * g22 (typeISurface f g a b) x (y x) *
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

end TypeITheorem2

/-! ### 4. The `b = 0` Specialization (`(14)`–`(17)`) -/

section TypeIBZero

/-- When `b = 0`, `g₁₁(x, y) = (a + f(y))²`. -/
theorem typeI_g11_b_zero (f g : ℝ → ℝ) (a x y : ℝ) :
    g11 (typeISurface f g a 0) x y = (a + f y) ^ 2 := by
  rw [typeI_g11, typeIS_b_zero]; ring

/-- When `b = 0`, the Type-I twisted surface is orthogonal (`g₁₂ = 0`), unconditionally without
differentiability assumptions on `f` or `g`. -/
theorem typeI_g12_b_zero (f g : ℝ → ℝ) (a x y : ℝ) :
    g12 (typeISurface f g a 0) x y = 0 := by
  rw [g12_eq_inner, coordPartial_zero_typeISurface, coordPartial_one_pair, minkowski3Inner_apply]
  simp only [zero_mul, Real.sinh_zero, Real.cosh_zero, mul_zero, mul_one, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set F : ℝ → Fin 3 → ℝ := fun t ↦ typeISurface f g a 0 ![x, t]
  by_cases hdiff : DifferentiableAt ℝ F y
  · have hpi := hasDerivAt_pi.mp hdiff.hasDerivAt
    have h0 : HasDerivAt (fun t ↦ F t 0) (deriv F y 0) y := hpi 0
    have h1 : HasDerivAt (fun t ↦ F t 1) (deriv F y 1) y := hpi 1
    have hcomb : (fun t ↦ F t 0 * Real.sin x - F t 1 * Real.cos x) = fun _ ↦ (0 : ℝ) := by
      ext t
      simp only [F, typeISurface_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
        Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, add_zero]
      ring
    have hcomb' : HasDerivAt (fun t ↦ F t 0 * Real.sin x - F t 1 * Real.cos x)
        (deriv F y 0 * Real.sin x - deriv F y 1 * Real.cos x) y :=
      (h0.mul_const (Real.sin x)).sub (h1.mul_const (Real.cos x))
    rw [hcomb] at hcomb'
    have hrel : deriv F y 0 * Real.sin x - deriv F y 1 * Real.cos x = 0 :=
      hcomb'.unique (hasDerivAt_const y (0 : ℝ))
    linear_combination -(a + f y) * hrel
  · rw [deriv_zero_of_not_differentiableAt hdiff]; simp

/-- When `b = 0`, `surfaceDet = (a + f(y))² (f'(y)² - g'(y)²)`. -/
theorem typeI_surfaceDet_b_zero {f g : ℝ → ℝ} {a x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) :
    surfaceDet (typeISurface f g a 0) x y = (a + f y) ^ 2 * (f' ^ 2 - g' ^ 2) := by
  rw [surfaceDet_def, typeI_g11_b_zero, typeI_g12_b_zero,
    typeI_g22 (a := a) (b := 0) (x := x) hf hg]
  ring

/-- When `b = 0` and `a + f(y₀) ≠ 0`, the meridian `x ↦ Ω(x, y₀)` (`(14)`) is spacelike (never
timelike) at `x` (so `r = -1` cannot occur when `b = 0`). -/
theorem typeI_meridian_spacelike_b_zero {f g : ℝ → ℝ} {a x y₀ : ℝ} (ha : a + f y₀ ≠ 0) :
    IsSpacelikeMeridianAt (typeISurface f g a 0) x y₀ ∧
      ¬ IsTimelikeMeridianAt (typeISurface f g a 0) x y₀ := by
  have hg11 : 0 < g11 (typeISurface f g a 0) x y₀ := by
    rw [typeI_g11_b_zero]; exact sq_pos_of_ne_zero ha
  rw [isSpacelikeMeridianAt_iff, isTimelikeMeridianAt_iff]
  exact ⟨hg11, not_lt.mpr hg11.le⟩

/-- When `b = 0`, `a + f(y) ≠ 0`, and `g'(y)² < f'(y)²`, the Type-I twisted surface is spacelike
at `(x, y)`. -/
theorem typeI_spacelike_b_zero {f g : ℝ → ℝ} {a x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y)
    (ha : a + f y ≠ 0) (hfg : g' ^ 2 < f' ^ 2) :
    IsSpacelikeSurfaceAt (typeISurface f g a 0) x y := by
  rw [isSpacelikeSurfaceAt_iff, typeI_g11_b_zero, typeI_surfaceDet_b_zero hf hg]
  have ha2 : 0 < (a + f y) ^ 2 := sq_pos_of_ne_zero ha
  exact ⟨ha2, mul_pos ha2 (sub_pos.mpr hfg)⟩

/-- When `b = 0`, `a + f(y) ≠ 0`, and `f'(y)² < g'(y)²`, the Type-I twisted surface is timelike
(never spacelike) at `(x, y)`. -/
theorem typeI_timelike_b_zero {f g : ℝ → ℝ} {a x y f' g' : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y)
    (ha : a + f y ≠ 0) (hfg : f' ^ 2 < g' ^ 2) :
    IsTimelikeSurfaceAt (typeISurface f g a 0) x y ∧
      ¬ IsSpacelikeSurfaceAt (typeISurface f g a 0) x y := by
  have hdet : surfaceDet (typeISurface f g a 0) x y < 0 := by
    rw [typeI_surfaceDet_b_zero hf hg]
    have ha2 : 0 < (a + f y) ^ 2 := sq_pos_of_ne_zero ha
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

/-- **Equation `(15)`:** spacelike loxodrome (`q = 1`) with spacelike meridian (`r = 1`) on the
spacelike `b = 0` Type-I twisted surface (`p = 1`). -/
theorem typeI_loxodrome_b_zero_eq15 {f g y : ℝ → ℝ} {a x y' f' g' θ : ℝ}
    (hf : HasDerivAt f f' (y x)) (hg : HasDerivAt g g' (y x)) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt (typeISurface f g a 0) y x 1 1 1 θ)
    (hcos : Real.cos θ ≠ 0) (ha : a + f (y x) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Real.sqrt (f' ^ 2 - g' ^ 2) / (a + f (y x)) * y' = s * Real.tan θ := by
  have hΩ : DifferentiableAt ℝ (typeISurface f g a 0) ![x, y x] :=
    typeISurface_differentiableAt hf.differentiableAt hg.differentiableAt
  have hA : loxodromeA 1 1 1 θ = Real.sin θ := loxodromeA_one 1 1 θ
  have hrad : (1 : ℝ) * 1 - 1 * loxodromeA 1 1 1 θ ^ 2 = Real.cos θ ^ 2 := by
    rw [hA]; linarith [Real.sin_sq_add_cos_sq θ]
  have hA_den : (1 : ℝ) * 1 - 1 * loxodromeA 1 1 1 θ ^ 2 ≠ 0 := hrad ▸ pow_ne_zero 2 hcos
  obtain ⟨s₀, hs₀, heq⟩ := general_loxodrome_ode_of_g12_zero (by norm_num) (by norm_num)
    (by norm_num) hΩ hy hlox (typeI_g12_b_zero f g a x (y x)) hA_den
  rw [typeI_g11_b_zero, typeI_g22 (a := a) (b := 0) (x := x) hf hg, hrad, hA] at heq
  have hsqrt1 : (1 : ℝ) * 1 * (f' ^ 2 - g' ^ 2) = f' ^ 2 - g' ^ 2 := by ring
  have hsqrt2 : (1 : ℝ) * (a + f (y x)) ^ 2 = (a + f (y x)) ^ 2 := by ring
  rw [hsqrt1, hsqrt2, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at heq
  set s₁ : ℝ := if 0 < a + f (y x) then 1 else -1
  set s₂ : ℝ := if 0 < Real.cos θ then 1 else -1
  refine ⟨s₀ * s₁ * s₂, ?_, ?_⟩
  · rcases hs₀ with rfl | rfl <;> dsimp only [s₁, s₂] <;> split_ifs <;> norm_num
  · have ha_abs : |a + f (y x)| = s₁ * (a + f (y x)) := abs_eq_sign_mul (a + f (y x))
    have hcos_abs : |Real.cos θ| = s₂ * Real.cos θ := abs_eq_sign_mul (Real.cos θ)
    have hs₂_ne : s₂ ≠ 0 := by dsimp only [s₂]; split_ifs <;> norm_num
    have hs₂2 : s₂ ^ 2 = 1 := by dsimp only [s₂]; split_ifs <;> norm_num
    rw [ha_abs, hcos_abs] at heq
    rw [Real.tan_eq_sin_div_cos]
    have heq' : Real.sqrt (f' ^ 2 - g' ^ 2) * y' / (a + f (y x)) =
        s₀ * s₁ * s₂ * (Real.sin θ / Real.cos θ) := by
      rw [heq]; field_simp [ha, hcos, hs₂_ne]; rw [hs₂2]; ring
    linarith [show Real.sqrt (f' ^ 2 - g' ^ 2) / (a + f (y x)) * y' =
      Real.sqrt (f' ^ 2 - g' ^ 2) * y' / (a + f (y x)) by ring]

/-- **Equation `(16)`:** spacelike loxodrome (`q = 1`) with spacelike meridian (`r = 1`) on the
timelike `b = 0` Type-I twisted surface (`p = -1`). -/
theorem typeI_loxodrome_b_zero_eq16 {f g y : ℝ → ℝ} {a x y' f' g' θ : ℝ}
    (hf : HasDerivAt f f' (y x)) (hg : HasDerivAt g g' (y x)) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt (typeISurface f g a 0) y x (-1) 1 1 θ)
    (ha : a + f (y x) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Real.sqrt (-f' ^ 2 + g' ^ 2) / (a + f (y x)) * y' = s * Real.tanh θ := by
  have hΩ : DifferentiableAt ℝ (typeISurface f g a 0) ![x, y x] :=
    typeISurface_differentiableAt hf.differentiableAt hg.differentiableAt
  have hqr : (1 : ℝ) * 1 = 1 := by norm_num
  have hA : loxodromeA (-1) 1 1 θ = Real.sinh θ := loxodromeA_neg_one_pos hqr θ
  have hrad : (1 : ℝ) * 1 - (-1) * loxodromeA (-1) 1 1 θ ^ 2 = Real.cosh θ ^ 2 := by
    rw [hA]; linear_combination -Real.cosh_sq_sub_sinh_sq θ
  have hcosh_pos : 0 < Real.cosh θ := Real.cosh_pos θ
  have hA_den : (1 : ℝ) * 1 - (-1) * loxodromeA (-1) 1 1 θ ^ 2 ≠ 0 :=
    hrad ▸ pow_ne_zero 2 hcosh_pos.ne'
  obtain ⟨s₀, hs₀, heq⟩ := general_loxodrome_ode_of_g12_zero (by norm_num) (by norm_num)
    (by norm_num) hΩ hy hlox (typeI_g12_b_zero f g a x (y x)) hA_den
  rw [typeI_g11_b_zero, typeI_g22 (a := a) (b := 0) (x := x) hf hg, hrad, hA] at heq
  have hsqrt1 : (-1 : ℝ) * 1 * (f' ^ 2 - g' ^ 2) = -f' ^ 2 + g' ^ 2 := by ring
  have hsqrt2 : (1 : ℝ) * (a + f (y x)) ^ 2 = (a + f (y x)) ^ 2 := by ring
  rw [hsqrt1, hsqrt2, Real.sqrt_sq_eq_abs, Real.sqrt_sq hcosh_pos.le] at heq
  set s₁ : ℝ := if 0 < a + f (y x) then 1 else -1
  refine ⟨s₀ * s₁, ?_, ?_⟩
  · rcases hs₀ with rfl | rfl <;> dsimp only [s₁] <;> split_ifs <;> norm_num
  · have ha_abs : |a + f (y x)| = s₁ * (a + f (y x)) := abs_eq_sign_mul (a + f (y x))
    rw [ha_abs] at heq
    rw [Real.tanh_eq_sinh_div_cosh]
    have heq' : Real.sqrt (-f' ^ 2 + g' ^ 2) * y' / (a + f (y x)) =
        s₀ * s₁ * (Real.sinh θ / Real.cosh θ) := by rw [heq]; field_simp [ha]
    linarith [show Real.sqrt (-f' ^ 2 + g' ^ 2) / (a + f (y x)) * y' =
      Real.sqrt (-f' ^ 2 + g' ^ 2) * y' / (a + f (y x)) by ring]

/-- **Equation `(17)`:** timelike loxodrome (`q = -1`) with spacelike meridian (`r = 1`) on the
timelike `b = 0` Type-I twisted surface (`p = -1`). -/
theorem typeI_loxodrome_b_zero_eq17 {f g y : ℝ → ℝ} {a x y' f' g' θ : ℝ}
    (hf : HasDerivAt f f' (y x)) (hg : HasDerivAt g g' (y x)) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt (typeISurface f g a 0) y x (-1) (-1) 1 θ)
    (hsinh : Real.sinh θ ≠ 0) (ha : a + f (y x) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Real.sqrt (-f' ^ 2 + g' ^ 2) / (a + f (y x)) * y' = s * (Real.cosh θ / Real.sinh θ) := by
  have hΩ : DifferentiableAt ℝ (typeISurface f g a 0) ![x, y x] :=
    typeISurface_differentiableAt hf.differentiableAt hg.differentiableAt
  have hqr : (-1 : ℝ) * 1 = -1 := by norm_num
  have hA : loxodromeA (-1) (-1) 1 θ = Real.cosh θ := loxodromeA_neg_one_neg hqr θ
  have hrad : (-1 : ℝ) * 1 - (-1) * loxodromeA (-1) (-1) 1 θ ^ 2 = Real.sinh θ ^ 2 := by
    rw [hA]; linear_combination Real.cosh_sq_sub_sinh_sq θ
  have hA_den : (-1 : ℝ) * 1 - (-1) * loxodromeA (-1) (-1) 1 θ ^ 2 ≠ 0 :=
    hrad ▸ pow_ne_zero 2 hsinh
  obtain ⟨s₀, hs₀, heq⟩ := general_loxodrome_ode_of_g12_zero (by norm_num) (by norm_num)
    (by norm_num) hΩ hy hlox (typeI_g12_b_zero f g a x (y x)) hA_den
  rw [typeI_g11_b_zero, typeI_g22 (a := a) (b := 0) (x := x) hf hg, hrad, hA] at heq
  have hsqrt1 : (-1 : ℝ) * 1 * (f' ^ 2 - g' ^ 2) = -f' ^ 2 + g' ^ 2 := by ring
  have hsqrt2 : (1 : ℝ) * (a + f (y x)) ^ 2 = (a + f (y x)) ^ 2 := by ring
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
    have heq' : Real.sqrt (-f' ^ 2 + g' ^ 2) * y' / (a + f (y x)) =
        s₀ * s₁ * s₂ * (Real.cosh θ / Real.sinh θ) := by
      rw [heq]; field_simp [ha, hsinh, hs₂_ne]; rw [hs₂2]; ring
    linarith [show Real.sqrt (-f' ^ 2 + g' ^ 2) / (a + f (y x)) * y' =
      Real.sqrt (-f' ^ 2 + g' ^ 2) * y' / (a + f (y x)) by ring]

end TypeIBZero

end Papers.arxiv_2111_11147

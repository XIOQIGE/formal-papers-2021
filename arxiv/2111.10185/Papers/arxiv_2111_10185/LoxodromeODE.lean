module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Altin, "Loxodromes on Twisted
   Surfaces in Euclidean 3-Space", arXiv:2111.10185, https://arxiv.org/abs/2111.10185. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10185.TwistedSurface

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Meridian and Parallel Loxodrome Differential Equations on Twisted Surfaces

First-order loxodrome ODEs from Section 2 of Mustafa Altin, *Loxodromes on Twisted Surfaces in
Euclidean 3-Space* (`arXiv:2111.10185`):

- Coordinate curves `meridianCurve`, `parallelCurve` and constant-angle predicates
  `IsMeridianLoxodromeOn`, `IsParallelLoxodromeOn`.
- Meridian loxodrome equations `(10)`–`(12')` (`cos_angle_meridian_eq`,
  `meridian_loxodrome_quadratic_iff`, `IsMeridianLoxodromeOn.quadratic_eq`,
  `isMeridianLoxodromeOn_of_cos_eq_and_quadratic`, `meridianSlope12'`,
  `meridian_quadratic_iff_slope12'`) and `(12)` (`meridianSlope12Literal`,
  `meridianSlope12Repaired`, Erratum 1 refutations and repairs on Examples 1 and 2).
- Parallel loxodrome equations `(23)`–`(24')` and `(25)` (`cos_angle_parallel_eq`,
  `parallel_loxodrome_quadratic_iff`, `IsParallelLoxodromeOn.quadratic_eq`,
  `isParallelLoxodromeOn_of_cos_eq_and_quadratic`, `parallelSlope24'`, `parallelSlope25`,
  `parallelSlope25_eq_parallelSlope24'`, `parallel_quadratic_iff_slope25`).

## Source correspondence

`LOXODROMES_ON_TWISTED_SURFACES_IN_EUCLIDEAN_3-SPACE.tex`: `\label{10}`, `\label{25}`.

## Formalization Notes

**Erratum 1 (`\label{12}`, lines 301–352):** Pulling `-` to the front of `(12')` failed to flip
`\mp` to `\pm` in front of `2 \cos \phi \sqrt{...}`, swapping the `-` and `+` branches of
`(12')`. Thus the `-` branch of literal `(12)` disagrees with Examples 1 and 2, whereas
`meridianSlope12Repaired` agrees with `(12')` and both examples (see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2111_10185

open MeasureTheory ParametricSurface Real Set WithLp
open scoped RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Meridians, parallels, and loxodrome predicates -/

section LoxodromePredicates

/-- Meridian coordinate curve `x ↦ twistedSurface f g a b (toLp 2 ![x, y₀])`. -/
def meridianCurve (f g : ℝ → ℝ) (a b y₀ x : ℝ) : ℝ³ :=
  twistedSurface f g a b (toLp 2 ![x, y₀])

/-- Defining formula for `meridianCurve`. -/
theorem meridianCurve_def (f g : ℝ → ℝ) (a b y₀ x : ℝ) :
    meridianCurve f g a b y₀ x = twistedSurface f g a b (toLp 2 ![x, y₀]) := by rw [meridianCurve]

/-- Parallel coordinate curve `y ↦ twistedSurface f g a b (toLp 2 ![x₀, y])`. -/
def parallelCurve (f g : ℝ → ℝ) (a b x₀ y : ℝ) : ℝ³ :=
  twistedSurface f g a b (toLp 2 ![x₀, y])

/-- Defining formula for `parallelCurve`. -/
theorem parallelCurve_def (f g : ℝ → ℝ) (a b x₀ y : ℝ) :
    parallelCurve f g a b x₀ y = twistedSurface f g a b (toLp 2 ![x₀, y]) := by rw [parallelCurve]

/-- The derivative of `x ↦ meridianCurve f g a b y₀ x` is the coordinate tangent `T_x`. -/
theorem deriv_meridianCurve {f g : ℝ → ℝ} {a b y₀ x : ℝ}
    (hf : DifferentiableAt ℝ f y₀) (hg : DifferentiableAt ℝ g y₀) :
    deriv (meridianCurve f g a b y₀) x =
      paramTangent (twistedSurface f g a b) (toLp 2 ![x, y₀]) 0 := by
  have hfun : meridianCurve f g a b y₀ = fun s ↦ twistedSurface f g a b (toLp 2 ![s, y₀]) :=
    funext (meridianCurve_def f g a b y₀)
  have hd := hasDerivAt_curveOnSurface (a := a) (b := b)
    (hasDerivAt_id x) (hasDerivAt_const x y₀) hf.hasDerivAt hg.hasDerivAt
  rw [hfun]; simpa using hd.deriv

/-- The derivative of `y ↦ parallelCurve f g a b x₀ y` is the coordinate tangent `T_y`. -/
theorem deriv_parallelCurve {f g : ℝ → ℝ} {a b x₀ y : ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    deriv (parallelCurve f g a b x₀) y =
      paramTangent (twistedSurface f g a b) (toLp 2 ![x₀, y]) 1 := by
  have hfun : parallelCurve f g a b x₀ = fun s ↦ twistedSurface f g a b (toLp 2 ![x₀, s]) :=
    funext (parallelCurve_def f g a b x₀)
  have hd := hasDerivAt_curveOnSurface (a := a) (b := b)
    (hasDerivAt_const y x₀) (hasDerivAt_id y) hf.hasDerivAt hg.hasDerivAt
  rw [hfun]; simpa using hd.deriv

/-- A curve `t ↦ twistedSurface f g a b (toLp 2 ![x t, y t])` is a **meridian loxodrome** on
`s` at constant angle `φ` if along `s` the curve and profile are differentiable, `T_x ≠ 0`,
`γ'(t) ≠ 0`, and `angle(γ'(t), T_x) = φ`. -/
def IsMeridianLoxodromeOn (f g : ℝ → ℝ) (a b φ : ℝ) (x y : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t ∧ DifferentiableAt ℝ f (y t) ∧
    DifferentiableAt ℝ g (y t) ∧
    paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 0 ≠ 0 ∧
    deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t ≠ 0 ∧
    InnerProductGeometry.angle (deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t)
      (paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 0) = φ

/-- Defining formula for `IsMeridianLoxodromeOn`. -/
theorem isMeridianLoxodromeOn_def (f g : ℝ → ℝ) (a b φ : ℝ) (x y : ℝ → ℝ) (s : Set ℝ) :
    IsMeridianLoxodromeOn f g a b φ x y s = (∀ t ∈ s, DifferentiableAt ℝ x t ∧
      DifferentiableAt ℝ y t ∧ DifferentiableAt ℝ f (y t) ∧ DifferentiableAt ℝ g (y t) ∧
      paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 0 ≠ 0 ∧
      deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t ≠ 0 ∧
      InnerProductGeometry.angle (deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t)
        (paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 0) = φ) := by
  rw [IsMeridianLoxodromeOn]

/-- Pointwise characterization of `IsMeridianLoxodromeOn`. -/
@[simp]
theorem isMeridianLoxodromeOn_iff (f g : ℝ → ℝ) (a b φ : ℝ) (x y : ℝ → ℝ) (s : Set ℝ) :
    IsMeridianLoxodromeOn f g a b φ x y s ↔ ∀ t ∈ s, DifferentiableAt ℝ x t ∧
      DifferentiableAt ℝ y t ∧ DifferentiableAt ℝ f (y t) ∧ DifferentiableAt ℝ g (y t) ∧
      paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 0 ≠ 0 ∧
      deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t ≠ 0 ∧
      InnerProductGeometry.angle (deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t)
        (paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 0) = φ := by
  rw [isMeridianLoxodromeOn_def]

/-- A curve `t ↦ twistedSurface f g a b (toLp 2 ![x t, y t])` is a **parallel loxodrome** on
`s` at constant angle `θ` if along `s` the curve and profile are differentiable, `T_y ≠ 0`,
`γ'(t) ≠ 0`, and `angle(γ'(t), T_y) = θ`. -/
def IsParallelLoxodromeOn (f g : ℝ → ℝ) (a b θ : ℝ) (x y : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t ∧ DifferentiableAt ℝ f (y t) ∧
    DifferentiableAt ℝ g (y t) ∧
    paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 1 ≠ 0 ∧
    deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t ≠ 0 ∧
    InnerProductGeometry.angle (deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t)
      (paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 1) = θ

/-- Defining formula for `IsParallelLoxodromeOn`. -/
theorem isParallelLoxodromeOn_def (f g : ℝ → ℝ) (a b θ : ℝ) (x y : ℝ → ℝ) (s : Set ℝ) :
    IsParallelLoxodromeOn f g a b θ x y s = (∀ t ∈ s, DifferentiableAt ℝ x t ∧
      DifferentiableAt ℝ y t ∧ DifferentiableAt ℝ f (y t) ∧ DifferentiableAt ℝ g (y t) ∧
      paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 1 ≠ 0 ∧
      deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t ≠ 0 ∧
      InnerProductGeometry.angle (deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t)
        (paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 1) = θ) := by
  rw [IsParallelLoxodromeOn]

/-- Pointwise characterization of `IsParallelLoxodromeOn`. -/
@[simp]
theorem isParallelLoxodromeOn_iff (f g : ℝ → ℝ) (a b θ : ℝ) (x y : ℝ → ℝ) (s : Set ℝ) :
    IsParallelLoxodromeOn f g a b θ x y s ↔ ∀ t ∈ s, DifferentiableAt ℝ x t ∧
      DifferentiableAt ℝ y t ∧ DifferentiableAt ℝ f (y t) ∧ DifferentiableAt ℝ g (y t) ∧
      paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 1 ≠ 0 ∧
      deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t ≠ 0 ∧
      InnerProductGeometry.angle (deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t)
        (paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 1) = θ := by
  rw [isParallelLoxodromeOn_def]

end LoxodromePredicates

/-! ### Private algebraic and sign-recovery helpers -/

section Helpers

private lemma twistedG11_pos_iff_ne_zero {f g : ℝ → ℝ} {f' g' a b x₀ y₀ : ℝ}
    (hf : HasDerivAt f f' y₀) (hg : HasDerivAt g g' y₀) :
    0 < twistedG11 f g a b x₀ y₀ ↔
      paramTangent (twistedSurface f g a b) (toLp 2 ![x₀, y₀]) 0 ≠ 0 := by
  have hff := firstFundForm_twistedSurface_zero_zero (a := a) (b := b)
    (p := toLp 2 ![x₀, y₀]) hf hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hff
  rw [← hff, firstFundForm_apply, real_inner_self_eq_norm_sq, sq_pos_iff, norm_ne_zero_iff]

private lemma twistedG22_pos_iff_ne_zero {f g : ℝ → ℝ} {f' g' a b x₀ y₀ : ℝ}
    (hf : HasDerivAt f f' y₀) (hg : HasDerivAt g g' y₀) :
    0 < twistedG22 f' g' ↔
      paramTangent (twistedSurface f g a b) (toLp 2 ![x₀, y₀]) 1 ≠ 0 := by
  have hff := firstFundForm_twistedSurface_one_one (a := a) (b := b)
    (p := toLp 2 ![x₀, y₀]) hf hg
  rw [← hff, firstFundForm_apply, real_inner_self_eq_norm_sq, sq_pos_iff, norm_ne_zero_iff]

private lemma angle_eq_of_cos_sq_and_sign {u v : ℝ³} {φ num den : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ π)
    (hsq : cos (InnerProductGeometry.angle u v) ^ 2 = cos φ ^ 2)
    (hcos_eq : cos (InnerProductGeometry.angle u v) = num / √den)
    (hsign : 0 ≤ cos φ * num) : InnerProductGeometry.angle u v = φ := by
  have hmul : 0 ≤ cos φ * cos (InnerProductGeometry.angle u v) := by
    rw [hcos_eq, ← mul_div_assoc]; exact div_nonneg hsign (Real.sqrt_nonneg _)
  have hcos : cos (InnerProductGeometry.angle u v) = cos φ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · have heq : cos φ * cos (InnerProductGeometry.angle u v) = -(cos φ ^ 2) := by rw [h]; ring
      have h0 : cos φ = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      rw [h, h0, neg_zero]
  exact angle_eq_of_cos_eq hφ0 hφπ (by rw [← hcos, cos_angle_eq_inner_div_norm])

private lemma quadratic_eq_zero_iff_eq_roots {A B C R z : ℝ} (hA : A ≠ 0)
    (hdisc : B ^ 2 - 4 * A * C = R ^ 2) :
    A * z ^ 2 + B * z + C = 0 ↔
      z = (-B + (-1 : ℝ) * R) / (2 * A) ∨ z = (-B + (1 : ℝ) * R) / (2 * A) := by
  have h4A : 4 * A ≠ 0 := mul_ne_zero (by norm_num) hA
  have h2A : 2 * A ≠ 0 := mul_ne_zero (by norm_num) hA
  rw [← mul_eq_zero_iff_left h4A, show 4 * A * (A * z ^ 2 + B * z + C) =
      (2 * A * z + B - (-1 : ℝ) * R) * (2 * A * z + B - (1 : ℝ) * R) from by
    linear_combination -hdisc, mul_eq_zero]
  simp only [sub_eq_zero]
  exact ⟨fun h ↦ h.imp (fun h1 ↦ eq_div_of_mul_eq h2A (by linear_combination h1))
    (fun h2 ↦ eq_div_of_mul_eq h2A (by linear_combination h2)),
    fun h ↦ h.imp (fun h1 ↦ by rw [h1]; field_simp; ring)
      (fun h2 ↦ by rw [h2]; field_simp; ring)⟩

private lemma twistedG11_inner_eq (f g : ℝ → ℝ) (a b x y : ℝ) :
    a ^ 2 - 2 * a * g y * sin (b * x) + 2 * f y * cos (b * x) * (a - g y * sin (b * x)) +
      (1 / 2 : ℝ) * ((1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
        (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2) = twistedG11 f g a b x y := by
  rw [twistedG11_def]; ring

private lemma twistedG12_sq_eq (f g : ℝ → ℝ) (f' g' b y : ℝ) :
    b ^ 2 * (g y * f' - f y * g') ^ 2 = twistedG12 f g f' g' b y ^ 2 := by
  rw [twistedG12_def]; ring

end Helpers

/-! ### Meridian loxodrome differential equations `(10)`, `(11)`, `(12')`, and `(12)` -/

section MeridianLoxodromeODE

/-- Cosine of the angle between `γ'(t)` and the meridian tangent `T_x` (Equation `(10)`). -/
theorem cos_angle_meridian_eq {f g x y : ℝ → ℝ} {f' g' x' y' a b t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hf : HasDerivAt f f' (y t)) (hg : HasDerivAt g g' (y t)) :
    cos (InnerProductGeometry.angle
      (deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t)
      (paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 0)) =
      (twistedG11 f g a b (x t) (y t) * x' + twistedG12 f g f' g' b (y t) * y') /
        √(twistedG11 f g a b (x t) (y t) ^ 2 * x' ^ 2 +
          2 * twistedG11 f g a b (x t) (y t) * twistedG12 f g f' g' b (y t) * x' * y' +
          twistedG11 f g a b (x t) (y t) * twistedG22 f' g' * y' ^ 2) := by
  let p : ℝ² := toLp 2 ![x t, y t]
  have hγ := (hasDerivAt_curveOnSurface (a := a) (b := b) hx hy hf hg).deriv
  have h00 := firstFundForm_twistedSurface_zero_zero (a := a) (b := b) (p := p) hf hg
  have h10 := firstFundForm_twistedSurface_one_zero (a := a) (b := b) (p := p) hf hg
  simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h10
  rw [cos_angle_eq_inner_div_norm, show ⟪deriv (fun u ↦ twistedSurface f g a b
        (toLp 2 ![x u, y u])) t, paramTangent (twistedSurface f g a b) p 0⟫ =
      twistedG11 f g a b (x t) (y t) * x' + twistedG12 f g f' g' b (y t) * y' from by
      rw [hγ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        ← firstFundForm_apply, ← firstFundForm_apply, h00, h10]; ring,
    show ‖paramTangent (twistedSurface f g a b) p 0‖ = √(twistedG11 f g a b (x t) (y t)) from by
      rw [norm_eq_sqrt_inner_self, ← firstFundForm_apply, h00],
    norm_deriv_curveOnSurface_eq (a := a) (b := b) hx hy hf hg,
    mul_comm √_ (√(twistedG11 f g a b (x t) (y t))),
    ← Real.sqrt_mul (twistedG11_nonneg f g a b (x t) (y t))]
  congr 2; ring

/-- Equivalence between `cos²(angle(γ', T_x)) = cos² φ` and the meridian loxodrome quadratic
equation `(11)` when `g₁₁ > 0` and `γ'(t) ≠ 0`. -/
theorem meridian_loxodrome_quadratic_iff {f g x y : ℝ → ℝ} {f' g' x' y' a b φ t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hf : HasDerivAt f f' (y t)) (hg : HasDerivAt g g' (y t))
    (hg11 : 0 < twistedG11 f g a b (x t) (y t))
    (hγ : deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t ≠ 0) :
    cos (InnerProductGeometry.angle
      (deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t)
      (paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 0)) ^ 2 = cos φ ^ 2 ↔
      twistedG11 f g a b (x t) (y t) ^ 2 * sin φ ^ 2 * x' ^ 2 +
        2 * twistedG11 f g a b (x t) (y t) * twistedG12 f g f' g' b (y t) *
          sin φ ^ 2 * x' * y' +
        (twistedG12 f g f' g' b (y t) ^ 2 -
          twistedG11 f g a b (x t) (y t) * twistedG22 f' g' * cos φ ^ 2) * y' ^ 2 = 0 := by
  let g11 := twistedG11 f g a b (x t) (y t)
  let g12 := twistedG12 f g f' g' b (y t)
  let g22 := twistedG22 f' g'
  let D := g11 ^ 2 * x' ^ 2 + 2 * g11 * g12 * x' * y' + g11 * g22 * y' ^ 2
  have hQ : 0 < g11 * x' ^ 2 + 2 * g12 * x' * y' + g22 * y' ^ 2 := by
    rw [← twistedSurface_lineElement (a := a) (b := b) hx hy hf hg]
    exact sq_pos_of_pos (norm_pos_iff.mpr hγ)
  have hD : 0 < D := by
    rw [show D = g11 * (g11 * x' ^ 2 + 2 * g12 * x' * y' + g22 * y' ^ 2) by simp [D]; ring]
    exact mul_pos hg11 hQ
  rw [cos_angle_meridian_eq (a := a) (b := b) hx hy hf hg, div_pow, Real.sq_sqrt hD.le,
    div_eq_iff hD.ne', ← sub_eq_zero, show (g11 * x' + g12 * y') ^ 2 - cos φ ^ 2 * D =
      g11 ^ 2 * sin φ ^ 2 * x' ^ 2 + 2 * g11 * g12 * sin φ ^ 2 * x' * y' +
        (g12 ^ 2 - g11 * g22 * cos φ ^ 2) * y' ^ 2 from by
      simp only [D]
      linear_combination -(g11 ^ 2 * x' ^ 2 + 2 * g11 * g12 * x' * y') * Real.cos_sq_add_sin_sq φ]

/-- Any meridian loxodrome satisfies the quadratic equation `(11)` at every point of `s`. -/
theorem IsMeridianLoxodromeOn.quadratic_eq {f g x y : ℝ → ℝ} {a b φ : ℝ} {s : Set ℝ}
    (h : IsMeridianLoxodromeOn f g a b φ x y s) {t x' y' f' g' : ℝ} (ht : t ∈ s)
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hf : HasDerivAt f f' (y t)) (hg : HasDerivAt g g' (y t)) :
    twistedG11 f g a b (x t) (y t) ^ 2 * sin φ ^ 2 * x' ^ 2 +
      2 * twistedG11 f g a b (x t) (y t) * twistedG12 f g f' g' b (y t) *
        sin φ ^ 2 * x' * y' +
      (twistedG12 f g f' g' b (y t) ^ 2 -
        twistedG11 f g a b (x t) (y t) * twistedG22 f' g' * cos φ ^ 2) * y' ^ 2 = 0 := by
  rcases (isMeridianLoxodromeOn_iff f g a b φ x y s).mp h t ht with ⟨_, _, _, _, hTx, hγ, hang⟩
  have hg11 := (twistedG11_pos_iff_ne_zero (a := a) (b := b) (x₀ := x t) hf hg).mpr hTx
  exact (meridian_loxodrome_quadratic_iff (a := a) (b := b) (φ := φ) hx hy hf hg hg11 hγ).mp
    (by rw [hang])

/-- Angle recovery for meridian loxodromes from `0 ≤ φ ≤ π`, `0 < g₁₁`, `γ'(t) ≠ 0`,
`0 ≤ cos φ * (g₁₁ x' + g₁₂ y')`, and the quadratic equation `(11)`. -/
theorem isMeridianLoxodromeOn_of_cos_eq_and_quadratic
    {f g x y f' g' x' y' : ℝ → ℝ} {a b φ : ℝ} {s : Set ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ π)
    (hx : ∀ t ∈ s, HasDerivAt x (x' t) t) (hy : ∀ t ∈ s, HasDerivAt y (y' t) t)
    (hf : ∀ t ∈ s, HasDerivAt f (f' (y t)) (y t)) (hg : ∀ t ∈ s, HasDerivAt g (g' (y t)) (y t))
    (hg11 : ∀ t ∈ s, 0 < twistedG11 f g a b (x t) (y t))
    (hγ : ∀ t ∈ s, deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t ≠ 0)
    (hsign : ∀ t ∈ s, 0 ≤ cos φ * (twistedG11 f g a b (x t) (y t) * x' t +
      twistedG12 f g (f' (y t)) (g' (y t)) b (y t) * y' t))
    (hquad : ∀ t ∈ s, twistedG11 f g a b (x t) (y t) ^ 2 * sin φ ^ 2 * x' t ^ 2 +
      2 * twistedG11 f g a b (x t) (y t) * twistedG12 f g (f' (y t)) (g' (y t)) b (y t) *
        sin φ ^ 2 * x' t * y' t +
      (twistedG12 f g (f' (y t)) (g' (y t)) b (y t) ^ 2 -
        twistedG11 f g a b (x t) (y t) * twistedG22 (f' (y t)) (g' (y t)) * cos φ ^ 2) *
        y' t ^ 2 = 0) :
    IsMeridianLoxodromeOn f g a b φ x y s := by
  rw [isMeridianLoxodromeOn_iff]; intro t ht
  exact ⟨(hx t ht).differentiableAt, (hy t ht).differentiableAt, (hf t ht).differentiableAt,
    (hg t ht).differentiableAt, (twistedG11_pos_iff_ne_zero (a := a) (b := b) (x₀ := x t)
      (hf t ht) (hg t ht)).mp (hg11 t ht), hγ t ht,
    angle_eq_of_cos_sq_and_sign hφ0 hφπ ((meridian_loxodrome_quadratic_iff (a := a) (b := b)
      (φ := φ) (hx t ht) (hy t ht) (hf t ht) (hg t ht) (hg11 t ht) (hγ t ht)).mpr (hquad t ht))
      (cos_angle_meridian_eq (a := a) (b := b) (hx t ht) (hy t ht) (hf t ht) (hg t ht))
      (hsign t ht)⟩

/-- Explicit slope expression for `dy / dx` in terms of `g₁₁, g₁₂, g₂₂` (Equation `(12')`),
with branch sign `s ∈ {-1, 1}` representing `∓` (`s = -1` for `-` and `s = 1` for `+`). -/
def meridianSlope12' (g11 g12 g22 φ s : ℝ) : ℝ :=
  (-2 * g11 * g12 * sin φ ^ 2 + s * g11 * √(g11 * g22 - g12 ^ 2) * sin (2 * φ)) /
    (2 * (g12 ^ 2 - g11 * g22 * cos φ ^ 2))

/-- Defining formula for `meridianSlope12'`. -/
theorem meridianSlope12'_def (g11 g12 g22 φ s : ℝ) :
    meridianSlope12' g11 g12 g22 φ s =
      (-2 * g11 * g12 * sin φ ^ 2 + s * g11 * √(g11 * g22 - g12 ^ 2) * sin (2 * φ)) /
        (2 * (g12 ^ 2 - g11 * g22 * cos φ ^ 2)) := by rw [meridianSlope12']

/-- Equivalence between the meridian quadratic equation `(11)` at `x' = 1` and the two slope
branches `(12')` when `g₁₂² - g₁₁ g₂₂ cos² φ ≠ 0` and `0 ≤ g₁₁ g₂₂ - g₁₂²`. -/
theorem meridian_quadratic_iff_slope12' {g11 g12 g22 φ y' : ℝ}
    (hden : g12 ^ 2 - g11 * g22 * cos φ ^ 2 ≠ 0) (hdisc : 0 ≤ g11 * g22 - g12 ^ 2) :
    g11 ^ 2 * sin φ ^ 2 + 2 * g11 * g12 * sin φ ^ 2 * y' +
        (g12 ^ 2 - g11 * g22 * cos φ ^ 2) * y' ^ 2 = 0 ↔
      y' = meridianSlope12' g11 g12 g22 φ (-1) ∨ y' = meridianSlope12' g11 g12 g22 φ 1 := by
  have hB : (2 * g11 * g12 * sin φ ^ 2) ^ 2 -
      4 * (g12 ^ 2 - g11 * g22 * cos φ ^ 2) * (g11 ^ 2 * sin φ ^ 2) =
      (g11 * √(g11 * g22 - g12 ^ 2) * sin (2 * φ)) ^ 2 := by
    rw [Real.sin_two_mul, show (g11 * √(g11 * g22 - g12 ^ 2) * (2 * sin φ * cos φ)) ^ 2 =
        g11 ^ 2 * √(g11 * g22 - g12 ^ 2) ^ 2 * (2 * sin φ * cos φ) ^ 2 by ring,
      Real.sq_sqrt hdisc]
    linear_combination (4 * g11 ^ 2 * g12 ^ 2 * sin φ ^ 2) * Real.cos_sq_add_sin_sq φ
  rw [show g11 ^ 2 * sin φ ^ 2 + 2 * g11 * g12 * sin φ ^ 2 * y' +
      (g12 ^ 2 - g11 * g22 * cos φ ^ 2) * y' ^ 2 = (g12 ^ 2 - g11 * g22 * cos φ ^ 2) * y' ^ 2 +
        (2 * g11 * g12 * sin φ ^ 2) * y' + g11 ^ 2 * sin φ ^ 2 by ring,
    quadratic_eq_zero_iff_eq_roots (z := y') hden hB]
  simp only [meridianSlope12'_def, neg_mul, one_mul, mul_assoc]

/-- Literal coordinate-expanded formula for `dy / dx` printed in Equation `(12)` of the
source paper (`\label{12}`, lines 301–352), with `s ∈ {-1, 1}` representing `∓`. -/
def meridianSlope12Literal (f g : ℝ → ℝ) (f' g' a b x y φ s : ℝ) : ℝ :=
  -((2 * b * sin φ * (f y * g' - g y * f') + s * 2 * cos φ *
      √(-(b ^ 2 * (g y * f' - f y * g') ^ 2) + (a ^ 2 - 2 * a * g y * sin (b * x) +
        2 * f y * cos (b * x) * (a - g y * sin (b * x)) + (1 / 2 : ℝ) *
        ((1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
          (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2)) * (f' ^ 2 + g' ^ 2))) *
      (2 * a ^ 2 + (1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
        (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2 - 4 * a * g y * sin (b * x) +
        4 * f y * cos (b * x) * (a - g y * sin (b * x))) * sin φ) /
    (4 * (b ^ 2 * (g y * f' - f y * g') ^ 2 - (a ^ 2 - 2 * a * g y * sin (b * x) +
      2 * f y * cos (b * x) * (a - g y * sin (b * x)) + (1 / 2 : ℝ) *
      ((1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
        (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2)) * (f' ^ 2 + g' ^ 2) * cos φ ^ 2))

/-- Defining formula for `meridianSlope12Literal`. -/
theorem meridianSlope12Literal_def (f g : ℝ → ℝ) (f' g' a b x y φ s : ℝ) :
    meridianSlope12Literal f g f' g' a b x y φ s =
      -((2 * b * sin φ * (f y * g' - g y * f') + s * 2 * cos φ *
          √(-(b ^ 2 * (g y * f' - f y * g') ^ 2) + (a ^ 2 - 2 * a * g y * sin (b * x) +
            2 * f y * cos (b * x) * (a - g y * sin (b * x)) + (1 / 2 : ℝ) *
            ((1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
              (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2)) * (f' ^ 2 + g' ^ 2))) *
          (2 * a ^ 2 + (1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
            (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2 - 4 * a * g y * sin (b * x) +
            4 * f y * cos (b * x) * (a - g y * sin (b * x))) * sin φ) /
        (4 * (b ^ 2 * (g y * f' - f y * g') ^ 2 - (a ^ 2 - 2 * a * g y * sin (b * x) +
          2 * f y * cos (b * x) * (a - g y * sin (b * x)) + (1 / 2 : ℝ) *
          ((1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
            (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2)) * (f' ^ 2 + g' ^ 2) * cos φ ^ 2)) := by
  rw [meridianSlope12Literal]

/-- Repaired coordinate-expanded formula for `(12)` (Erratum 1), correcting `\mp` to `\pm`
inside the outer minus sign (`- s * 2 * cos φ * √(...)`, so `s = -1` matches `(12')`). -/
def meridianSlope12Repaired (f g : ℝ → ℝ) (f' g' a b x y φ s : ℝ) : ℝ :=
  -((2 * b * sin φ * (f y * g' - g y * f') - s * 2 * cos φ *
      √(-(b ^ 2 * (g y * f' - f y * g') ^ 2) + (a ^ 2 - 2 * a * g y * sin (b * x) +
        2 * f y * cos (b * x) * (a - g y * sin (b * x)) + (1 / 2 : ℝ) *
        ((1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
          (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2)) * (f' ^ 2 + g' ^ 2))) *
      (2 * a ^ 2 + (1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
        (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2 - 4 * a * g y * sin (b * x) +
        4 * f y * cos (b * x) * (a - g y * sin (b * x))) * sin φ) /
    (4 * (b ^ 2 * (g y * f' - f y * g') ^ 2 - (a ^ 2 - 2 * a * g y * sin (b * x) +
      2 * f y * cos (b * x) * (a - g y * sin (b * x)) + (1 / 2 : ℝ) *
      ((1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
        (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2)) * (f' ^ 2 + g' ^ 2) * cos φ ^ 2))

/-- Defining formula for `meridianSlope12Repaired`. -/
theorem meridianSlope12Repaired_def (f g : ℝ → ℝ) (f' g' a b x y φ s : ℝ) :
    meridianSlope12Repaired f g f' g' a b x y φ s =
      -((2 * b * sin φ * (f y * g' - g y * f') - s * 2 * cos φ *
          √(-(b ^ 2 * (g y * f' - f y * g') ^ 2) + (a ^ 2 - 2 * a * g y * sin (b * x) +
            2 * f y * cos (b * x) * (a - g y * sin (b * x)) + (1 / 2 : ℝ) *
            ((1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
              (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2)) * (f' ^ 2 + g' ^ 2))) *
          (2 * a ^ 2 + (1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
            (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2 - 4 * a * g y * sin (b * x) +
            4 * f y * cos (b * x) * (a - g y * sin (b * x))) * sin φ) /
        (4 * (b ^ 2 * (g y * f' - f y * g') ^ 2 - (a ^ 2 - 2 * a * g y * sin (b * x) +
          2 * f y * cos (b * x) * (a - g y * sin (b * x)) + (1 / 2 : ℝ) *
          ((1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
            (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2)) * (f' ^ 2 + g' ^ 2) * cos φ ^ 2)) := by
  rw [meridianSlope12Repaired]

/-- Repaired `(12)` agrees identically, branch for branch, with `(12')`. -/
theorem meridianSlope12Repaired_eq_meridianSlope12' (f g : ℝ → ℝ) (f' g' a b x y φ s : ℝ) :
    meridianSlope12Repaired f g f' g' a b x y φ s =
      meridianSlope12' (twistedG11 f g a b x y) (twistedG12 f g f' g' b y)
        (twistedG22 f' g') φ s := by
  rw [meridianSlope12Repaired_def, meridianSlope12'_def, twistedG11_inner_eq, twistedG12_sq_eq,
    ← twistedG22_def]
  set g11 := twistedG11 f g a b x y
  set g12 := twistedG12 f g f' g' b y
  set g22 := twistedG22 f' g'
  have hg11b : 2 * a ^ 2 + (1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
      (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2 - 4 * a * g y * sin (b * x) +
      4 * f y * cos (b * x) * (a - g y * sin (b * x)) = 2 * g11 := by
    change _ = 2 * twistedG11 f g a b x y; rw [twistedG11_def]; ring
  have hfg : b * (f y * g' - g y * f') = g12 := by
    change _ = twistedG12 f g f' g' b y; rw [twistedG12_def]; ring
  rw [hg11b, show -((2 * b * sin φ * (f y * g' - g y * f') -
      s * 2 * cos φ * √(-(g12 ^ 2) + g11 * g22)) * (2 * g11) * sin φ) =
      2 * (-2 * g11 * g12 * sin φ ^ 2 + s * g11 * √(g11 * g22 - g12 ^ 2) * sin (2 * φ)) from by
      rw [Real.sin_two_mul, show -(g12 ^ 2) + g11 * g22 = g11 * g22 - g12 ^ 2 by ring]
      linear_combination -(4 * g11 * sin φ ^ 2) * hfg,
    show 4 * (g12 ^ 2 - g11 * g22 * cos φ ^ 2) =
      2 * (2 * (g12 ^ 2 - g11 * g22 * cos φ ^ 2)) by ring]
  exact mul_div_mul_left _ _ two_ne_zero

/-- Literal TeX `(12)` swaps the `-` and `+` branches of `(12')`. -/
theorem meridianSlope12Literal_eq_meridianSlope12'_neg (f g : ℝ → ℝ) (f' g' a b x y φ s : ℝ) :
    meridianSlope12Literal f g f' g' a b x y φ s =
      meridianSlope12' (twistedG11 f g a b x y) (twistedG12 f g f' g' b y)
        (twistedG22 f' g') φ (-s) := by
  have h : meridianSlope12Literal f g f' g' a b x y φ s =
      meridianSlope12Repaired f g f' g' a b x y φ (-s) := by
    rw [meridianSlope12Literal_def, meridianSlope12Repaired_def]; simp [neg_mul]
  rw [h, meridianSlope12Repaired_eq_meridianSlope12']

/-! ### Erratum 1: Literal `(12)` branch reversal vs. Examples 1 and 2 -/

private lemma ex1_slope12'_eq (s : ℝ) :
    meridianSlope12' (twistedG11 id 0 0 (1 / 2) 0 1) (twistedG12 id 0 1 0 (1 / 2) 1)
      (twistedG22 1 0) (π / 6) s = -(s * (√(2 * cos 0 + 3) * tan (π / 6) / 2)) := by
  have hg11 : twistedG11 id 0 0 (1 / 2) 0 1 = 5 / 4 := by rw [twistedG11_eq]; norm_num
  have hg12 : twistedG12 id 0 1 0 (1 / 2) 1 = 0 := by rw [twistedG12_def]; norm_num
  have hg22 : twistedG22 1 0 = 1 := by rw [twistedG22_def]; norm_num
  have hsin2 : sin (2 * (π / 6)) = √3 / 2 := by
    rw [show (2 : ℝ) * (π / 6) = π / 3 by ring, sin_pi_div_three]
  have hsqrt54 : √((5 : ℝ) / 4 * 1 - 0 ^ 2) = √5 / 2 := by
    rw [mul_one, zero_pow two_ne_zero, sub_zero, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcos2 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [meridianSlope12'_def, hg11, hg12, hg22, hsin2, cos_pi_div_six, sin_pi_div_six,
    tan_pi_div_six, cos_zero, hsqrt54, show (2 : ℝ) * 1 + 3 = 5 by norm_num, hcos2]
  field_simp
  rw [show 5 * 4 * √3 * (-(2 * 0) + s * √5 * √3) = 20 * s * √5 * (√3 * √3) by ring,
    Real.mul_self_sqrt (by norm_num)]; ring

/-- **Erratum 1 (Example 1, repaired):** Taking the `-` branch (`s = -1`) in repaired `(12)`
reproduces Equation `(14)` of Example 1 at `y = 1, x = 0, φ = π / 6`. -/
theorem erratum1_repaired12_neg_eq_ex1 :
    meridianSlope12Repaired id 0 1 0 0 (1 / 2) 0 1 (π / 6) (-1) =
      1 * √(2 * cos 0 + 3) * tan (π / 6) / 2 := by
  rw [meridianSlope12Repaired_eq_meridianSlope12', ex1_slope12'_eq]; ring

/-- **Erratum 1 (Example 1, disproof):** Taking the `-` branch (`s = -1`) in literal TeX `(12)`
disagrees with Equation `(14)` of Example 1 at `y = 1, x = 0, φ = π / 6`. -/
theorem erratum1_literal12_neg_ne_ex1 :
    meridianSlope12Literal id 0 1 0 0 (1 / 2) 0 1 (π / 6) (-1) ≠
      1 * √(2 * cos 0 + 3) * tan (π / 6) / 2 := by
  rw [meridianSlope12Literal_eq_meridianSlope12'_neg, ex1_slope12'_eq]
  have hpos : 0 < 1 * √(2 * cos 0 + 3) * tan (π / 6) / 2 := by
    rw [cos_zero, tan_pi_div_six]; positivity
  linarith

private lemma ex2_slope12'_eq (s : ℝ) :
    meridianSlope12' (twistedG11 cos sin 1 0 0 0) (twistedG12 cos sin 0 1 0 0)
      (twistedG22 0 1) (π / 4) s = -(2 * s) := by
  have hg11 : twistedG11 cos sin 1 0 0 0 = 4 := by rw [twistedG11_eq]; norm_num
  have hg12 : twistedG12 cos sin 0 1 0 0 = 0 := by rw [twistedG12_def]; norm_num
  have hg22 : twistedG22 0 1 = 1 := by rw [twistedG22_def]; norm_num
  have hsin2 : sin (2 * (π / 4)) = 1 := by
    rw [show (2 : ℝ) * (π / 4) = π / 2 by ring, sin_pi_div_two]
  have hsqrt4 : √((4 : ℝ) * 1 - 0 ^ 2) = 2 := by
    rw [mul_one, zero_pow two_ne_zero, sub_zero, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hcos2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [meridianSlope12'_def, hg11, hg12, hg22, hsin2, cos_pi_div_four, sin_pi_div_four,
    hsqrt4, hcos2]
  field_simp; ring

/-- **Erratum 1 (Example 2, repaired):** Taking the `-` branch (`s = -1`) in repaired `(12)`
reproduces Equation `(19)` (`2`) of Example 2 at `y = 0, x = 0, φ = π / 4`. -/
theorem erratum1_repaired12_neg_eq_ex2 :
    meridianSlope12Repaired cos sin 0 1 1 0 0 0 (π / 4) (-1) =
      2 * cos (0 / 2) ^ 2 * tan (π / 4) := by
  rw [meridianSlope12Repaired_eq_meridianSlope12', ex2_slope12'_eq, zero_div, cos_zero,
    tan_pi_div_four]; norm_num

/-- **Erratum 1 (Example 2, disproof):** Taking the `-` branch (`s = -1`) in literal TeX `(12)`
evaluates to `-2`, contradicting Equation `(19)` (`2`) of Example 2 at `y = 0, x = 0, φ = π / 4`.
-/
theorem erratum1_literal12_neg_ne_ex2 :
    meridianSlope12Literal cos sin 0 1 1 0 0 0 (π / 4) (-1) ≠
      2 * cos (0 / 2) ^ 2 * tan (π / 4) := by
  rw [meridianSlope12Literal_eq_meridianSlope12'_neg, ex2_slope12'_eq, zero_div, cos_zero,
    tan_pi_div_four]; norm_num

end MeridianLoxodromeODE

/-! ### Parallel loxodrome differential equations `(23)`, `(24)`, `(24')`, and `(25)` -/

section ParallelLoxodromeODE

/-- Cosine of the angle between `γ'(t)` and the parallel tangent `T_y` (Equation `(23)`). -/
theorem cos_angle_parallel_eq {f g x y : ℝ → ℝ} {f' g' x' y' a b t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hf : HasDerivAt f f' (y t)) (hg : HasDerivAt g g' (y t)) :
    cos (InnerProductGeometry.angle
      (deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t)
      (paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 1)) =
      (twistedG12 f g f' g' b (y t) * x' + twistedG22 f' g' * y') /
        √(twistedG11 f g a b (x t) (y t) * twistedG22 f' g' * x' ^ 2 +
          2 * twistedG12 f g f' g' b (y t) * twistedG22 f' g' * x' * y' +
          twistedG22 f' g' ^ 2 * y' ^ 2) := by
  let p : ℝ² := toLp 2 ![x t, y t]
  have hγ := (hasDerivAt_curveOnSurface (a := a) (b := b) hx hy hf hg).deriv
  have h01 := firstFundForm_twistedSurface_zero_one (a := a) (b := b) (p := p) hf hg
  have h11 := firstFundForm_twistedSurface_one_one (a := a) (b := b) (p := p) hf hg
  simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero] at h01
  simp only [p] at h11
  rw [cos_angle_eq_inner_div_norm, show ⟪deriv (fun u ↦ twistedSurface f g a b
        (toLp 2 ![x u, y u])) t, paramTangent (twistedSurface f g a b) p 1⟫ =
      twistedG12 f g f' g' b (y t) * x' + twistedG22 f' g' * y' from by
      rw [hγ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        ← firstFundForm_apply, ← firstFundForm_apply, h01, h11]; ring,
    show ‖paramTangent (twistedSurface f g a b) p 1‖ = √(twistedG22 f' g') from by
      rw [norm_eq_sqrt_inner_self, ← firstFundForm_apply, h11],
    norm_deriv_curveOnSurface_eq (a := a) (b := b) hx hy hf hg,
    mul_comm √_ (√(twistedG22 f' g')), ← Real.sqrt_mul (twistedG22_nonneg f' g')]
  congr 2; ring

/-- Equivalence between `cos²(angle(γ', T_y)) = cos² θ` and the parallel loxodrome quadratic
equation `(24)` when `g₂₂ > 0` and `γ'(t) ≠ 0`. -/
theorem parallel_loxodrome_quadratic_iff {f g x y : ℝ → ℝ} {f' g' x' y' a b θ t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hf : HasDerivAt f f' (y t)) (hg : HasDerivAt g g' (y t))
    (hg22 : 0 < twistedG22 f' g')
    (hγ : deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t ≠ 0) :
    cos (InnerProductGeometry.angle
      (deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t)
      (paramTangent (twistedSurface f g a b) (toLp 2 ![x t, y t]) 1)) ^ 2 = cos θ ^ 2 ↔
      (twistedG11 f g a b (x t) (y t) * twistedG22 f' g' * cos θ ^ 2 -
        twistedG12 f g f' g' b (y t) ^ 2) * x' ^ 2 -
        2 * twistedG12 f g f' g' b (y t) * twistedG22 f' g' * sin θ ^ 2 * x' * y' -
        twistedG22 f' g' ^ 2 * sin θ ^ 2 * y' ^ 2 = 0 := by
  let g11 := twistedG11 f g a b (x t) (y t)
  let g12 := twistedG12 f g f' g' b (y t)
  let g22 := twistedG22 f' g'
  let D := g11 * g22 * x' ^ 2 + 2 * g12 * g22 * x' * y' + g22 ^ 2 * y' ^ 2
  have hQ : 0 < g11 * x' ^ 2 + 2 * g12 * x' * y' + g22 * y' ^ 2 := by
    rw [← twistedSurface_lineElement (a := a) (b := b) hx hy hf hg]
    exact sq_pos_of_pos (norm_pos_iff.mpr hγ)
  have hD : 0 < D := by
    rw [show D = g22 * (g11 * x' ^ 2 + 2 * g12 * x' * y' + g22 * y' ^ 2) by simp [D]; ring]
    exact mul_pos hg22 hQ
  rw [cos_angle_parallel_eq (a := a) (b := b) hx hy hf hg, div_pow, Real.sq_sqrt hD.le,
    div_eq_iff hD.ne', eq_comm, ← sub_eq_zero, show cos θ ^ 2 * D - (g12 * x' + g22 * y') ^ 2 =
      (g11 * g22 * cos θ ^ 2 - g12 ^ 2) * x' ^ 2 -
        2 * g12 * g22 * sin θ ^ 2 * x' * y' - g22 ^ 2 * sin θ ^ 2 * y' ^ 2 from by
      simp only [D]
      linear_combination (2 * g12 * g22 * x' * y' + g22 ^ 2 * y' ^ 2) * Real.cos_sq_add_sin_sq θ]

/-- Any parallel loxodrome satisfies the quadratic equation `(24)` at every point of `s`. -/
theorem IsParallelLoxodromeOn.quadratic_eq {f g x y : ℝ → ℝ} {a b θ : ℝ} {s : Set ℝ}
    (h : IsParallelLoxodromeOn f g a b θ x y s) {t x' y' f' g' : ℝ} (ht : t ∈ s)
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hf : HasDerivAt f f' (y t)) (hg : HasDerivAt g g' (y t)) :
    (twistedG11 f g a b (x t) (y t) * twistedG22 f' g' * cos θ ^ 2 -
      twistedG12 f g f' g' b (y t) ^ 2) * x' ^ 2 -
      2 * twistedG12 f g f' g' b (y t) * twistedG22 f' g' * sin θ ^ 2 * x' * y' -
      twistedG22 f' g' ^ 2 * sin θ ^ 2 * y' ^ 2 = 0 := by
  rcases (isParallelLoxodromeOn_iff f g a b θ x y s).mp h t ht with ⟨_, _, _, _, hTy, hγ, hang⟩
  have hg22 := (twistedG22_pos_iff_ne_zero (a := a) (b := b) (x₀ := x t) hf hg).mpr hTy
  exact (parallel_loxodrome_quadratic_iff (a := a) (b := b) (θ := θ) hx hy hf hg hg22 hγ).mp
    (by rw [hang])

/-- Angle recovery for parallel loxodromes from `0 ≤ θ ≤ π`, `0 < g₂₂`, `γ'(t) ≠ 0`,
`0 ≤ cos θ * (g₁₂ x' + g₂₂ y')`, and the quadratic equation `(24)`. -/
theorem isParallelLoxodromeOn_of_cos_eq_and_quadratic
    {f g x y f' g' x' y' : ℝ → ℝ} {a b θ : ℝ} {s : Set ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π)
    (hx : ∀ t ∈ s, HasDerivAt x (x' t) t) (hy : ∀ t ∈ s, HasDerivAt y (y' t) t)
    (hf : ∀ t ∈ s, HasDerivAt f (f' (y t)) (y t)) (hg : ∀ t ∈ s, HasDerivAt g (g' (y t)) (y t))
    (hg22 : ∀ t ∈ s, 0 < twistedG22 (f' (y t)) (g' (y t)))
    (hγ : ∀ t ∈ s, deriv (fun u ↦ twistedSurface f g a b (toLp 2 ![x u, y u])) t ≠ 0)
    (hsign : ∀ t ∈ s, 0 ≤ cos θ * (twistedG12 f g (f' (y t)) (g' (y t)) b (y t) * x' t +
      twistedG22 (f' (y t)) (g' (y t)) * y' t))
    (hquad : ∀ t ∈ s, (twistedG11 f g a b (x t) (y t) * twistedG22 (f' (y t)) (g' (y t)) *
        cos θ ^ 2 - twistedG12 f g (f' (y t)) (g' (y t)) b (y t) ^ 2) * x' t ^ 2 -
      2 * twistedG12 f g (f' (y t)) (g' (y t)) b (y t) *
        twistedG22 (f' (y t)) (g' (y t)) * sin θ ^ 2 * x' t * y' t -
      twistedG22 (f' (y t)) (g' (y t)) ^ 2 * sin θ ^ 2 * y' t ^ 2 = 0) :
    IsParallelLoxodromeOn f g a b θ x y s := by
  rw [isParallelLoxodromeOn_iff]; intro t ht
  exact ⟨(hx t ht).differentiableAt, (hy t ht).differentiableAt, (hf t ht).differentiableAt,
    (hg t ht).differentiableAt, (twistedG22_pos_iff_ne_zero (a := a) (b := b) (x₀ := x t)
      (hf t ht) (hg t ht)).mp (hg22 t ht), hγ t ht,
    angle_eq_of_cos_sq_and_sign hθ0 hθπ ((parallel_loxodrome_quadratic_iff (a := a) (b := b)
      (θ := θ) (hx t ht) (hy t ht) (hf t ht) (hg t ht) (hg22 t ht) (hγ t ht)).mpr (hquad t ht))
      (cos_angle_parallel_eq (a := a) (b := b) (hx t ht) (hy t ht) (hf t ht) (hg t ht))
      (hsign t ht)⟩

/-- Explicit slope expression for `dx / dy` in terms of `g₁₁, g₁₂, g₂₂` (Equation `(24')`),
with branch sign `s ∈ {-1, 1}` representing `∓` (`s = -1` for `-` and `s = 1` for `+`). -/
def parallelSlope24' (g11 g12 g22 θ s : ℝ) : ℝ :=
  (-2 * g12 * g22 * sin θ ^ 2 + s * g22 * √(g11 * g22 - g12 ^ 2) * sin (2 * θ)) /
    (2 * (g12 ^ 2 - g11 * g22 * cos θ ^ 2))

/-- Defining formula for `parallelSlope24'`. -/
theorem parallelSlope24'_def (g11 g12 g22 θ s : ℝ) :
    parallelSlope24' g11 g12 g22 θ s =
      (-2 * g12 * g22 * sin θ ^ 2 + s * g22 * √(g11 * g22 - g12 ^ 2) * sin (2 * θ)) /
        (2 * (g12 ^ 2 - g11 * g22 * cos θ ^ 2)) := by rw [parallelSlope24']

/-- Equivalence between the parallel quadratic equation `(24)` at `y' = 1` and the two slope
branches `(24')` when `g₁₂² - g₁₁ g₂₂ cos² θ ≠ 0` and `0 ≤ g₁₁ g₂₂ - g₁₂²`. -/
theorem parallel_quadratic_iff_slope24' {g11 g12 g22 θ x' : ℝ}
    (hden : g12 ^ 2 - g11 * g22 * cos θ ^ 2 ≠ 0) (hdisc : 0 ≤ g11 * g22 - g12 ^ 2) :
    (g11 * g22 * cos θ ^ 2 - g12 ^ 2) * x' ^ 2 -
        2 * g12 * g22 * sin θ ^ 2 * x' - g22 ^ 2 * sin θ ^ 2 = 0 ↔
      x' = parallelSlope24' g11 g12 g22 θ (-1) ∨ x' = parallelSlope24' g11 g12 g22 θ 1 := by
  have hB : (2 * g12 * g22 * sin θ ^ 2) ^ 2 -
      4 * (g12 ^ 2 - g11 * g22 * cos θ ^ 2) * (g22 ^ 2 * sin θ ^ 2) =
      (g22 * √(g11 * g22 - g12 ^ 2) * sin (2 * θ)) ^ 2 := by
    rw [Real.sin_two_mul, show (g22 * √(g11 * g22 - g12 ^ 2) * (2 * sin θ * cos θ)) ^ 2 =
        g22 ^ 2 * √(g11 * g22 - g12 ^ 2) ^ 2 * (2 * sin θ * cos θ) ^ 2 by ring,
      Real.sq_sqrt hdisc]
    linear_combination (4 * g12 ^ 2 * g22 ^ 2 * sin θ ^ 2) * Real.cos_sq_add_sin_sq θ
  have hneg : ((g11 * g22 * cos θ ^ 2 - g12 ^ 2) * x' ^ 2 -
      2 * g12 * g22 * sin θ ^ 2 * x' - g22 ^ 2 * sin θ ^ 2 = 0) ↔
      ((g12 ^ 2 - g11 * g22 * cos θ ^ 2) * x' ^ 2 +
        (2 * g12 * g22 * sin θ ^ 2) * x' + g22 ^ 2 * sin θ ^ 2 = 0) := by
    rw [← neg_eq_zero]; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [hneg, quadratic_eq_zero_iff_eq_roots (z := x') hden hB]
  simp only [parallelSlope24'_def, neg_mul, one_mul, mul_assoc]

/-- Coordinate-expanded formula for `dx / dy` in Equation `(25)` of the source paper
(`\label{25}`, lines 493–531), with `s ∈ {-1, 1}` representing `∓`. -/
def parallelSlope25 (f g : ℝ → ℝ) (f' g' a b x y θ s : ℝ) : ℝ :=
  ((2 * b * sin θ * (f' * g y - f y * g') + s * 2 * cos θ *
      √(-(b ^ 2 * (g y * f' - f y * g') ^ 2) + (a ^ 2 - 2 * a * g y * sin (b * x) +
        2 * f y * cos (b * x) * (a - g y * sin (b * x)) + (1 / 2 : ℝ) *
        ((1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
          (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2)) * (f' ^ 2 + g' ^ 2))) *
      (f' ^ 2 + g' ^ 2) * sin θ) /
    (2 * b ^ 2 * (g y * f' - f y * g') ^ 2 - (2 * a ^ 2 - 4 * a * g y * sin (b * x) +
      4 * f y * cos (b * x) * (a - g y * sin (b * x)) +
      (1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
      (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2) * (f' ^ 2 + g' ^ 2) * cos θ ^ 2)

/-- Defining formula for `parallelSlope25`. -/
theorem parallelSlope25_def (f g : ℝ → ℝ) (f' g' a b x y θ s : ℝ) :
    parallelSlope25 f g f' g' a b x y θ s =
      ((2 * b * sin θ * (f' * g y - f y * g') + s * 2 * cos θ *
          √(-(b ^ 2 * (g y * f' - f y * g') ^ 2) + (a ^ 2 - 2 * a * g y * sin (b * x) +
            2 * f y * cos (b * x) * (a - g y * sin (b * x)) + (1 / 2 : ℝ) *
            ((1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
              (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2)) * (f' ^ 2 + g' ^ 2))) *
          (f' ^ 2 + g' ^ 2) * sin θ) /
        (2 * b ^ 2 * (g y * f' - f y * g') ^ 2 - (2 * a ^ 2 - 4 * a * g y * sin (b * x) +
          4 * f y * cos (b * x) * (a - g y * sin (b * x)) +
          (1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
          (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2) * (f' ^ 2 + g' ^ 2) * cos θ ^ 2) := by
  rw [parallelSlope25]

/-- Equation `(25)` agrees identically, branch for branch, with Equation `(24')`. -/
theorem parallelSlope25_eq_parallelSlope24' (f g : ℝ → ℝ) (f' g' a b x y θ s : ℝ) :
    parallelSlope25 f g f' g' a b x y θ s =
      parallelSlope24' (twistedG11 f g a b x y) (twistedG12 f g f' g' b y)
        (twistedG22 f' g') θ s := by
  rw [parallelSlope25_def, parallelSlope24'_def, twistedG11_inner_eq, mul_assoc 2 (b ^ 2),
    twistedG12_sq_eq, ← twistedG22_def]
  set g11 := twistedG11 f g a b x y
  set g12 := twistedG12 f g f' g' b y
  set g22 := twistedG22 f' g'
  have hg11b : 2 * a ^ 2 - 4 * a * g y * sin (b * x) +
      4 * f y * cos (b * x) * (a - g y * sin (b * x)) +
      (1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
      (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2 = 2 * g11 := by
    change _ = 2 * twistedG11 f g a b x y; rw [twistedG11_def]; ring
  have hfg : b * (f' * g y - f y * g') = -g12 := by
    change _ = -twistedG12 f g f' g' b y; rw [twistedG12_def]; ring
  rw [hg11b, show (2 * b * sin θ * (f' * g y - f y * g') +
      s * 2 * cos θ * √(-(g12 ^ 2) + g11 * g22)) * g22 * sin θ =
      -2 * g12 * g22 * sin θ ^ 2 + s * g22 * √(g11 * g22 - g12 ^ 2) * sin (2 * θ) from by
      rw [Real.sin_two_mul, show -(g12 ^ 2) + g11 * g22 = g11 * g22 - g12 ^ 2 by ring]
      linear_combination (2 * g22 * sin θ ^ 2) * hfg,
    show 2 * g12 ^ 2 - 2 * g11 * g22 * cos θ ^ 2 =
      2 * (g12 ^ 2 - g11 * g22 * cos θ ^ 2) by ring]

/-- Coordinate-expanded equivalence between the parallel quadratic equation `(24)` at `y' = 1`
and the two slope branches `(25)` when `g₁₂² - g₁₁ g₂₂ cos² θ ≠ 0`. -/
theorem parallel_quadratic_iff_slope25 {f g : ℝ → ℝ} {f' g' a b x y θ x' : ℝ}
    (hden : twistedG12 f g f' g' b y ^ 2 -
      twistedG11 f g a b x y * twistedG22 f' g' * cos θ ^ 2 ≠ 0) :
    (twistedG11 f g a b x y * twistedG22 f' g' * cos θ ^ 2 -
        twistedG12 f g f' g' b y ^ 2) * x' ^ 2 -
      2 * twistedG12 f g f' g' b y * twistedG22 f' g' * sin θ ^ 2 * x' -
      twistedG22 f' g' ^ 2 * sin θ ^ 2 = 0 ↔
      x' = parallelSlope25 f g f' g' a b x y θ (-1) ∨
        x' = parallelSlope25 f g f' g' a b x y θ 1 := by
  rw [parallel_quadratic_iff_slope24' hden (twistedDiscr_nonneg f g f' g' a b x y),
    parallelSlope25_eq_parallelSlope24', parallelSlope25_eq_parallelSlope24']

end ParallelLoxodromeODE

end

end Papers.arxiv_2111_10185

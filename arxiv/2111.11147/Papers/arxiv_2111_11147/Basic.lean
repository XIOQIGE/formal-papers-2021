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

public import PaperLib.Geometry.PseudoRiemannian.LorentzianAngle
public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Theory of Loxodromes in Lorentz-Minkowski 3-Space (`arXiv:2111.11147`, §§1–2)

Formalizes the Lorentz-Minkowski $3$-space $E_1^3 = (\mathbb{R}^3, x_1 y_1 + x_2 y_2 - x_3 y_3)$
infrastructure, the three Lorentzian rotation matrices about the $z$-, $x$-, and $y$-axes, curve
arc length, the four $E_1^3$ Lorentzian angle formulas `(a1)`–`(a4)`, the first fundamental form and
causal classification of parametric surfaces and their meridians, and the general loxodrome
differential equations `(1)`–`(10)` together with Theorem 1.

## Main declarations

- Ambient $E_1^3$ and rotations (`Papers.arxiv_2111_11147`): `minkowski3Sign`, `minkowski3Bilin`,
  `minkowski3Inner`, `minkowski3Norm`, `rotZ`, `rotX`, `rotY`, `arcLength`, `IsUnitSpeedCurve3`.
- Lorentzian angles in $E_1^3$ (`(a1)`–`(a4)`): `existsUnique_angle_spacelike_spacelike`,
  `existsUnique_angle_spacelike_timelikeSpan`, `existsUnique_angle_spacelike_timelike`,
  `existsUnique_angle_timelike_timelike`.
- Surface first fundamental form & causal character: `g11`, `g12`, `g22`, `surfaceDet`,
  `IsSpacelikeSurfaceAt`, `IsTimelikeSurfaceAt`, `IsSpacelikeMeridianAt`, `IsTimelikeMeridianAt`.
- General loxodrome equations (§2): `loxodromeA`, `loxodromeB`, `generalLoxodromeRHS`,
  `IsLoxodromeAt`, `spacelike_spacelike_loxodrome_eq_iff`,
  `timelike_same_causal_loxodrome_eq_iff`, `timelike_mixed_loxodrome_eq_iff`,
  `loxodrome_ode_eq4`, `loxodrome_ode_eq6`, `loxodrome_ode_eq8`, `loxodrome_ode_eq10`,
  `general_loxodrome_ode` (Theorem 1), and `general_loxodrome_ode_of_g12_zero`.

## Source correspondence

- `Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex`:
  - Section 1 (lines 126–177, 218–279): `minkowski3Inner`, `minkowski3Norm`, `arcLength`,
    `rotZ`, `rotX`, `rotY`, and `(a1)`–`(a4)` Lorentzian angle specializations.
  - Section 2, equations `(1)`–`(10)` (lines 284–360) and Theorem 1 `\label{teo1}` /
    `\label{genfor}` / `\label{yyy}` (lines 369–388): `loxodrome_ode_eq4`, `loxodrome_ode_eq6`,
    `loxodrome_ode_eq8`, `loxodrome_ode_eq10`, and `general_loxodrome_ode`.

## Formalization Notes

None in this module (the background sign conventions of `\ref{a2}`–`\ref{a4}` are handled via
`PaperLib.Geometry.PseudoRiemannian.LorentzianAngle`, matching equations `(5)`, `(7)`, `(9)`).
-/

public section

noncomputable section

open Matrix PseudoEuclidean TauCeti.Manifold

namespace Papers.arxiv_2111_11147

/-! ### 1. Lorentz-Minkowski 3-Space `E_1^3`, Rotations, Arc Length, and Angles -/

section AmbientMinkowski3

/-- Canonical Lorentz-Minkowski `3`-space signature vector `![1, 1, -1]`. -/
@[expose] def minkowski3Sign : Fin 3 → ℝ := pseudoEuclideanSign 3 1

lemma minkowski3Sign_def : minkowski3Sign = pseudoEuclideanSign 3 1 := rfl

@[simp, grind =]
lemma minkowski3Sign_eq : minkowski3Sign = ![1, 1, -1] := by
  ext i; fin_cases i <;> norm_num [minkowski3Sign, pseudoEuclideanSign_apply]

/-- Bilinear form for Lorentz-Minkowski `3`-space `E_1^3`. -/
@[expose] def minkowski3Bilin : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  signedBilinForm minkowski3Sign

lemma minkowski3Bilin_def : minkowski3Bilin = signedBilinForm minkowski3Sign := rfl

/-- Lorentz-Minkowski `3`-space inner product `u 0 * v 0 + u 1 * v 1 - u 2 * v 2`. -/
@[expose] def minkowski3Inner (u v : Fin 3 → ℝ) : ℝ := pseudoEuclideanInner 3 1 u v

lemma minkowski3Inner_def (u v : Fin 3 → ℝ) :
    minkowski3Inner u v = pseudoEuclideanInner 3 1 u v := rfl

@[simp, grind =]
lemma minkowski3Inner_apply (u v : Fin 3 → ℝ) :
    minkowski3Inner u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 := by
  rw [minkowski3Inner_def, pseudoEuclideanInner_apply, Fin.sum_univ_three]
  norm_num; ring

lemma minkowski3Inner_eq_signedInner (u v : Fin 3 → ℝ) :
    minkowski3Inner u v = signedInner minkowski3Sign u v := rfl

lemma minkowski3Bilin_apply (u v : Fin 3 → ℝ) :
    minkowski3Bilin u v = minkowski3Inner u v := rfl

lemma minkowski3Inner_comm (u v : Fin 3 → ℝ) :
    minkowski3Inner u v = minkowski3Inner v u := by
  simp only [minkowski3Inner_apply]; ring

/-- Pseudo-Euclidean norm `√|minkowski3Inner u u|` in `E_1^3`. -/
@[expose] def minkowski3Norm (u : Fin 3 → ℝ) : ℝ := signedNorm minkowski3Sign u

lemma minkowski3Norm_def (u : Fin 3 → ℝ) :
    minkowski3Norm u = signedNorm minkowski3Sign u := rfl

@[simp, grind =]
lemma minkowski3Norm_apply (u : Fin 3 → ℝ) :
    minkowski3Norm u = Real.sqrt |u 0 * u 0 + u 1 * u 1 - u 2 * u 2| := by
  rw [minkowski3Norm_def, signedNorm_def, ← minkowski3Inner_eq_signedInner, minkowski3Inner_apply]

lemma sq_minkowski3Norm (u : Fin 3 → ℝ) :
    minkowski3Norm u ^ 2 = |minkowski3Inner u u| := by
  rw [minkowski3Norm_def, sq_signedNorm, minkowski3Inner_eq_signedInner]

lemma isSpacelikeVec_minkowski3_iff (u : Fin 3 → ℝ) :
    IsSpacelikeVec minkowski3Bilin u ↔ 0 < minkowski3Inner u u :=
  isSpacelikeVec_iff minkowski3Bilin u

lemma isTimelikeVec_minkowski3_iff (u : Fin 3 → ℝ) :
    IsTimelikeVec minkowski3Bilin u ↔ minkowski3Inner u u < 0 :=
  isTimelikeVec_iff minkowski3Bilin u

lemma isNullVec_minkowski3_iff (u : Fin 3 → ℝ) :
    IsNullVec minkowski3Bilin u ↔ minkowski3Inner u u = 0 :=
  isNullVec_iff minkowski3Bilin u

/-- Rotation matrix about the timelike `z`-axis in `E_1^3`. -/
@[expose] def rotZ (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos x, -Real.sin x, 0],
              ![Real.sin x,  Real.cos x, 0],
              ![0,           0,          1]]

/-- Hyperbolic rotation matrix about the spacelike `x`-axis in `E_1^3`. -/
@[expose] def rotX (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0,           0],
              ![0, Real.cosh x, Real.sinh x],
              ![0, Real.sinh x, Real.cosh x]]

/-- Hyperbolic rotation matrix about the spacelike `y`-axis in `E_1^3`. -/
@[expose] def rotY (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cosh x, 0, Real.sinh x],
              ![0,           1, 0],
              ![Real.sinh x, 0, Real.cosh x]]

@[simp]
lemma rotZ_mulVec (x : ℝ) (u : Fin 3 → ℝ) :
    rotZ x *ᵥ u = ![Real.cos x * u 0 - Real.sin x * u 1,
                    Real.sin x * u 0 + Real.cos x * u 1, u 2] := by
  ext i; fin_cases i <;>
    simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three] ; ring

@[simp]
lemma rotX_mulVec (x : ℝ) (u : Fin 3 → ℝ) :
    rotX x *ᵥ u = ![u 0, Real.cosh x * u 1 + Real.sinh x * u 2,
                    Real.sinh x * u 1 + Real.cosh x * u 2] := by
  ext i; fin_cases i <;>
    simp [rotX, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
lemma rotY_mulVec (x : ℝ) (u : Fin 3 → ℝ) :
    rotY x *ᵥ u = ![Real.cosh x * u 0 + Real.sinh x * u 2, u 1,
                    Real.sinh x * u 0 + Real.cosh x * u 2] := by
  ext i; fin_cases i <;>
    simp [rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `rotZ x` preserves the Lorentz-Minkowski inner product. -/
theorem minkowski3Inner_rotZ (x : ℝ) (u v : Fin 3 → ℝ) :
    minkowski3Inner (rotZ x *ᵥ u) (rotZ x *ᵥ v) = minkowski3Inner u v := by
  simp only [rotZ_mulVec, minkowski3Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hsc := Real.sin_sq_add_cos_sq x
  linear_combination (u 0 * v 0 + u 1 * v 1) * hsc

/-- `rotX x` preserves the Lorentz-Minkowski inner product. -/
theorem minkowski3Inner_rotX (x : ℝ) (u v : Fin 3 → ℝ) :
    minkowski3Inner (rotX x *ᵥ u) (rotX x *ᵥ v) = minkowski3Inner u v := by
  simp only [rotX_mulVec, minkowski3Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hch := Real.cosh_sq_sub_sinh_sq x
  linear_combination (u 1 * v 1 - u 2 * v 2) * hch

/-- `rotY x` preserves the Lorentz-Minkowski inner product. -/
theorem minkowski3Inner_rotY (x : ℝ) (u v : Fin 3 → ℝ) :
    minkowski3Inner (rotY x *ᵥ u) (rotY x *ᵥ v) = minkowski3Inner u v := by
  simp only [rotY_mulVec, minkowski3Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hch := Real.cosh_sq_sub_sinh_sq x
  linear_combination (u 0 * v 0 - u 2 * v 2) * hch

/-- Arc-length function `s(t) = ∫ τ in t₀..t, minkowski3Norm (deriv α τ)` of a curve in `E_1^3`. -/
@[expose] def arcLength (α : ℝ → Fin 3 → ℝ) (t₀ t : ℝ) : ℝ :=
  ∫ τ in t₀..t, minkowski3Norm (deriv α τ)

lemma arcLength_def (α : ℝ → Fin 3 → ℝ) (t₀ t : ℝ) :
    arcLength α t₀ t = ∫ τ in t₀..t, minkowski3Norm (deriv α τ) := rfl

/-- A curve `α : ℝ → Fin 3 → ℝ` is unit speed on `I` if `minkowski3Norm (deriv α t) = 1`
for all `t ∈ I`. -/
@[expose] def IsUnitSpeedCurve3 (α : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, minkowski3Norm (deriv α t) = 1

lemma isUnitSpeedCurve3_def (α : ℝ → Fin 3 → ℝ) (I : Set ℝ) :
    IsUnitSpeedCurve3 α I = (∀ t ∈ I, minkowski3Norm (deriv α t) = 1) := rfl

@[simp, grind =]
lemma isUnitSpeedCurve3_iff (α : ℝ → Fin 3 → ℝ) (I : Set ℝ) :
    IsUnitSpeedCurve3 α I ↔ ∀ t ∈ I, minkowski3Norm (deriv α t) = 1 := Iff.rfl

/-- Arc length of a unit-speed curve on `[a, b]` equals `b - a`. -/
theorem arcLength_eq_sub_of_isUnitSpeed {α : ℝ → Fin 3 → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hunit : IsUnitSpeedCurve3 α (Set.Icc a b)) :
    arcLength α a b = b - a := by
  rw [arcLength_def]
  have hcongr :
      Set.EqOn (fun τ ↦ minkowski3Norm (deriv α τ)) (fun _ ↦ (1 : ℝ)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact fun τ hτ ↦ hunit τ hτ
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
    mul_one]

/-- Angle formula `(a1)` in `E_1^3`: spacelike vectors spanning a spacelike subspace. -/
theorem existsUnique_angle_spacelike_spacelike {a b : Fin 3 → ℝ}
    (ha : IsSpacelikeVec minkowski3Bilin a) (hb : IsSpacelikeVec minkowski3Bilin b)
    (hsp : IsSpacelikeSubspace2 minkowski3Bilin a b) :
    ∃! θ : ℝ, θ ∈ Set.Icc 0 Real.pi ∧
      minkowski3Inner a b = minkowski3Norm a * minkowski3Norm b * Real.cos θ := by
  have hdet : 0 ≤ gramDet2 minkowski3Bilin a b :=
    ((isSpacelikeSubspace2_iff_gramDet2_pos (isSymm_signedBilinForm minkowski3Sign) a b).mp
      hsp).2.le
  exact existsUnique_lorentzianAngle_spacelike_spacelike ha hb hdet

/-- Angle formula `(a2)` in `E_1^3`: spacelike vectors spanning a timelike subspace. -/
theorem existsUnique_angle_spacelike_timelikeSpan {a b : Fin 3 → ℝ}
    (ha : IsSpacelikeVec minkowski3Bilin a) (hb : IsSpacelikeVec minkowski3Bilin b)
    (htim : HasTimelikeSpan2 minkowski3Bilin a b) :
    ∃! θ : ℝ, 0 < θ ∧
      |minkowski3Inner a b| = minkowski3Norm a * minkowski3Norm b * Real.cosh θ :=
  existsUnique_lorentzianAngle_spacelike_timelikeSpan ha hb htim

/-- Angle formula `(a3)` in `E_1^3`: spacelike vector and timelike vector. -/
theorem existsUnique_angle_spacelike_timelike {a b : Fin 3 → ℝ}
    (ha : IsSpacelikeVec minkowski3Bilin a) (hb : IsTimelikeVec minkowski3Bilin b) :
    ∃! θ : ℝ, 0 ≤ θ ∧
      |minkowski3Inner a b| = minkowski3Norm a * minkowski3Norm b * Real.sinh θ :=
  existsUnique_lorentzianAngle_spacelike_timelike_nonneg ha hb

/-- Angle formula `(a4)` in `E_1^3`: linearly independent timelike vectors in the same
time-cone. -/
theorem existsUnique_angle_timelike_timelike {a b : Fin 3 → ℝ}
    (ha : IsTimelikeVec minkowski3Bilin a) (hb : IsTimelikeVec minkowski3Bilin b)
    (hli : ∀ c : ℝ, b ≠ c • a) (hneg : minkowski3Inner a b < 0) :
    ∃! θ : ℝ, 0 < θ ∧
      minkowski3Inner a b = -(minkowski3Norm a * minkowski3Norm b * Real.cosh θ) :=
  existsUnique_lorentzianAngle_timelike_timelike_neg ha hb hli hneg

end AmbientMinkowski3

/-! ### 2. First Fundamental Form, Causal Character, and Coordinate Chain Rule -/

section SurfaceForms

/-- Coefficient `g₁₁(x, y) = ⟨Ω_x, Ω_x⟩` of the first fundamental form of `Ω`. -/
@[expose] def g11 (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y : ℝ) : ℝ :=
  firstFundForm minkowski3Sign Ω ![x, y] 0 0

/-- Coefficient `g₁₂(x, y) = ⟨Ω_x, Ω_y⟩` of the first fundamental form of `Ω`. -/
@[expose] def g12 (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y : ℝ) : ℝ :=
  firstFundForm minkowski3Sign Ω ![x, y] 0 1

/-- Coefficient `g₂₂(x, y) = ⟨Ω_y, Ω_y⟩` of the first fundamental form of `Ω`. -/
@[expose] def g22 (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y : ℝ) : ℝ :=
  firstFundForm minkowski3Sign Ω ![x, y] 1 1

lemma g11_eq_inner (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y : ℝ) :
    g11 Ω x y = minkowski3Inner (coordPartial 0 Ω ![x, y]) (coordPartial 0 Ω ![x, y]) := rfl

lemma g12_eq_inner (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y : ℝ) :
    g12 Ω x y = minkowski3Inner (coordPartial 0 Ω ![x, y]) (coordPartial 1 Ω ![x, y]) := rfl

lemma g22_eq_inner (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y : ℝ) :
    g22 Ω x y = minkowski3Inner (coordPartial 1 Ω ![x, y]) (coordPartial 1 Ω ![x, y]) := rfl

lemma coordPartial_zero_pair (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y : ℝ) :
    coordPartial 0 Ω ![x, y] = deriv (fun t ↦ Ω ![t, y]) x := by
  rw [coordPartial_def]
  have hfun : (fun t ↦ Ω (Function.update ![x, y] 0 t)) = fun t ↦ Ω ![t, y] := by
    ext t a; congr 1; ext j; fin_cases j <;> simp
  rw [hfun]; rfl

lemma coordPartial_one_pair (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y : ℝ) :
    coordPartial 1 Ω ![x, y] = deriv (fun t ↦ Ω ![x, t]) y := by
  rw [coordPartial_def]
  have hfun : (fun t ↦ Ω (Function.update ![x, y] 1 t)) = fun t ↦ Ω ![x, t] := by
    ext t a; congr 1; ext j; fin_cases j <;> simp
  rw [hfun]; rfl

lemma hasDerivAt_pair_zero (x y : ℝ) :
    HasDerivAt (fun t ↦ (![t, y] : Fin 2 → ℝ)) (Pi.single 0 1) x := by
  rw [hasDerivAt_pi]
  intro j; fin_cases j
  · simpa using hasDerivAt_id' x
  · simpa using hasDerivAt_const x y

lemma hasDerivAt_pair_one (x y : ℝ) :
    HasDerivAt (fun t ↦ (![x, t] : Fin 2 → ℝ)) (Pi.single 1 1) y := by
  rw [hasDerivAt_pi]
  intro j; fin_cases j
  · simpa using hasDerivAt_const y x
  · simpa using hasDerivAt_id' y

/-- If `Ω` is Fréchet-differentiable at `![x, y x]` and `y` has derivative `y'` at `x`, then
`t ↦ Ω ![t, y t]` has derivative `coordPartial 0 Ω ![x, y x] + y' • coordPartial 1 Ω ![x, y x]`. -/
theorem hasDerivAt_surface_curve {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    {y : ℝ → ℝ} {y' x : ℝ}
    (hΩ : DifferentiableAt ℝ Ω ![x, y x]) (hy : HasDerivAt y y' x) :
    HasDerivAt (fun t ↦ Ω ![t, y t])
      (coordPartial 0 Ω ![x, y x] + y' • coordPartial 1 Ω ![x, y x]) x := by
  have hF := hΩ.hasFDerivAt
  have h0 : coordPartial 0 Ω ![x, y x] = fderiv ℝ Ω ![x, y x] (Pi.single 0 1) := by
    rw [coordPartial_zero_pair]
    exact (hF.comp_hasDerivAt x (hasDerivAt_pair_zero x (y x))).deriv
  have h1 : coordPartial 1 Ω ![x, y x] = fderiv ℝ Ω ![x, y x] (Pi.single 1 1) := by
    rw [coordPartial_one_pair]
    exact (hF.comp_hasDerivAt (y x) (hasDerivAt_pair_one x (y x))).deriv
  have hpair : HasDerivAt (fun t ↦ (![t, y t] : Fin 2 → ℝ))
      (Pi.single 0 1 + y' • Pi.single 1 1) x := by
    rw [hasDerivAt_pi]
    intro j; fin_cases j
    · simpa using hasDerivAt_id' x
    · simpa using hy
  have hcomp := hF.comp_hasDerivAt x hpair
  have hlin : fderiv ℝ Ω ![x, y x] (Pi.single 0 1 + y' • Pi.single 1 1) =
      coordPartial 0 Ω ![x, y x] + y' • coordPartial 1 Ω ![x, y x] := by
    rw [map_add, map_smul, h0, h1]
  rw [hlin] at hcomp
  exact hcomp

/-- Induced metric determinant `g₁₁ g₂₂ - g₁₂²` of `Ω` at `(x, y)`. -/
@[expose] def surfaceDet (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y : ℝ) : ℝ :=
  g11 Ω x y * g22 Ω x y - g12 Ω x y ^ 2

lemma surfaceDet_def (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y : ℝ) :
    surfaceDet Ω x y = g11 Ω x y * g22 Ω x y - g12 Ω x y ^ 2 := rfl

lemma surfaceDet_eq_gramDet2 (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y : ℝ) :
    surfaceDet Ω x y =
      gramDet2 minkowski3Bilin (coordPartial 0 Ω ![x, y]) (coordPartial 1 Ω ![x, y]) := rfl

/-- `Ω` is spacelike at `(x, y)` iff its tangent plane is strictly spacelike (`p = 1`). -/
def IsSpacelikeSurfaceAt (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y : ℝ) : Prop :=
  IsSpacelikeSubspace2 minkowski3Bilin (coordPartial 0 Ω ![x, y]) (coordPartial 1 Ω ![x, y])

/-- `Ω` is timelike at `(x, y)` iff its tangent plane contains a timelike vector (`p = -1`). -/
def IsTimelikeSurfaceAt (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y : ℝ) : Prop :=
  HasTimelikeSpan2 minkowski3Bilin (coordPartial 0 Ω ![x, y]) (coordPartial 1 Ω ![x, y])

lemma isSpacelikeSurfaceAt_iff (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y : ℝ) :
    IsSpacelikeSurfaceAt Ω x y ↔ 0 < g11 Ω x y ∧ 0 < surfaceDet Ω x y := by
  rw [IsSpacelikeSurfaceAt, minkowski3Bilin_def,
    isSpacelikeSubspace2_iff_gramDet2_pos (isSymm_signedBilinForm minkowski3Sign)]
  rfl

/-- Any point with negative metric determinant `surfaceDet Ω x y < 0` is timelike. -/
theorem isTimelikeSurfaceAt_of_surfaceDet_neg {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {x y : ℝ}
    (hdet : surfaceDet Ω x y < 0) : IsTimelikeSurfaceAt Ω x y := by
  rw [IsTimelikeSurfaceAt, minkowski3Bilin_def]
  by_cases hg11_pos : 0 < g11 Ω x y
  · rw [hasTimelikeSpan2_iff_gramDet2_neg_of_spacelike (isSymm_signedBilinForm minkowski3Sign)]
    · exact hdet
    · exact (isSpacelikeVec_iff _ _).mpr hg11_pos
  · by_cases hg11_neg : g11 Ω x y < 0
    · refine ⟨1, 0, ?_⟩
      rw [one_smul, zero_smul, add_zero]
      exact hg11_neg
    · have hg11_zero : g11 Ω x y = 0 := le_antisymm (not_lt.mp hg11_pos) (not_lt.mp hg11_neg)
      rw [surfaceDet_def, hg11_zero, zero_mul, zero_sub] at hdet
      have hg12_ne : g12 Ω x y ≠ 0 := fun h0 ↦ by rw [h0] at hdet; norm_num at hdet
      let c : ℝ := -(g22 Ω x y + 1) / (2 * g12 Ω x y)
      refine ⟨c, 1, ?_⟩
      rw [one_smul]
      change signedInner minkowski3Sign
        (c • coordPartial 0 Ω ![x, y] + coordPartial 1 Ω ![x, y])
        (c • coordPartial 0 Ω ![x, y] + coordPartial 1 Ω ![x, y]) < 0
      rw [signedInner_add_left, signedInner_add_right, signedInner_add_right,
        signedInner_smul_left, signedInner_smul_left, signedInner_smul_right,
        signedInner_smul_right,
        signedInner_comm minkowski3Sign (coordPartial 1 Ω ![x, y]) (coordPartial 0 Ω ![x, y])]
      have h11 : signedInner minkowski3Sign (coordPartial 0 Ω ![x, y])
          (coordPartial 0 Ω ![x, y]) = g11 Ω x y := rfl
      have h12 : signedInner minkowski3Sign (coordPartial 0 Ω ![x, y])
          (coordPartial 1 Ω ![x, y]) = g12 Ω x y := rfl
      have h22 : signedInner minkowski3Sign (coordPartial 1 Ω ![x, y])
          (coordPartial 1 Ω ![x, y]) = g22 Ω x y := rfl
      rw [h11, h12, h22, hg11_zero]
      have hcalc : c * (c * 0 + g12 Ω x y) + (c * g12 Ω x y + g22 Ω x y) = -1 := by
        dsimp only [c]; field_simp [hg12_ne]; ring
      linarith

/-- Equivalence `IsTimelikeSurfaceAt ↔ surfaceDet < 0` when `0 < g11 Ω x y`. -/
lemma isTimelikeSurfaceAt_iff_of_g11_pos {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {x y : ℝ}
    (hg11 : 0 < g11 Ω x y) :
    IsTimelikeSurfaceAt Ω x y ↔ surfaceDet Ω x y < 0 := by
  rw [IsTimelikeSurfaceAt, minkowski3Bilin_def]
  exact hasTimelikeSpan2_iff_gramDet2_neg_of_spacelike (isSymm_signedBilinForm minkowski3Sign)
    ((isSpacelikeVec_iff _ _).mpr hg11)

/-- If `surfaceDet Ω x y ≤ 0`, the surface is not spacelike at `(x, y)`. -/
lemma not_isSpacelikeSurfaceAt_of_surfaceDet_nonpos {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {x y : ℝ}
    (hdet : surfaceDet Ω x y ≤ 0) : ¬ IsSpacelikeSurfaceAt Ω x y := by
  rw [isSpacelikeSurfaceAt_iff]
  rintro ⟨_, hpos⟩
  exact not_lt.mpr hdet hpos

/-- The meridian `t ↦ Ω ![t, y₀]` is spacelike at `x` iff `0 < g11 Ω x y₀`. -/
def IsSpacelikeMeridianAt (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y₀ : ℝ) : Prop :=
  IsSpacelikeVec minkowski3Bilin (coordPartial 0 Ω ![x, y₀])

/-- The meridian `t ↦ Ω ![t, y₀]` is timelike at `x` iff `g11 Ω x y₀ < 0`. -/
def IsTimelikeMeridianAt (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y₀ : ℝ) : Prop :=
  IsTimelikeVec minkowski3Bilin (coordPartial 0 Ω ![x, y₀])

@[simp, grind =]
lemma isSpacelikeMeridianAt_iff (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y₀ : ℝ) :
    IsSpacelikeMeridianAt Ω x y₀ ↔ 0 < g11 Ω x y₀ :=
  isSpacelikeVec_iff minkowski3Bilin _

@[simp, grind =]
lemma isTimelikeMeridianAt_iff (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x y₀ : ℝ) :
    IsTimelikeMeridianAt Ω x y₀ ↔ g11 Ω x y₀ < 0 :=
  isTimelikeVec_iff minkowski3Bilin _

/-- Causal character sign `p ∈ {1, -1}` of surface tangent plane matches `0 < p * surfaceDet`. -/
lemma surface_sign_det_pos {p g₁₁ g₁₂ g₂₂ : ℝ} (hp : p = 1 ∨ p = -1)
    (h1 : p = 1 → 0 < g₁₁ * g₂₂ - g₁₂ ^ 2) (h2 : p = -1 → g₁₁ * g₂₂ - g₁₂ ^ 2 < 0) :
    0 < p * (g₁₁ * g₂₂ - g₁₂ ^ 2) := by
  rcases hp with rfl | rfl
  · simpa using h1 rfl
  · linarith [h2 rfl]

end SurfaceForms

/-! ### 3. General Loxodrome Differential Equations (§2, Eqs. `(1)`–`(10)` and Theorem 1) -/

section GeneralLoxodromes

/-- Auxiliary function `A(p, q, r, θ)` defined in Theorem 1. -/
def loxodromeA (p q r θ : ℝ) : ℝ :=
  if p = 1 then Real.sin θ
  else if q * r = 1 then Real.sinh θ
  else Real.cosh θ

/-- Auxiliary function `B(p, θ)` defined in Theorem 1. -/
def loxodromeB (p θ : ℝ) : ℝ :=
  if p = 1 then Real.sin (2 * θ) else Real.sinh (2 * θ)

@[simp]
lemma loxodromeA_one (q r θ : ℝ) : loxodromeA 1 q r θ = Real.sin θ := by
  simp [loxodromeA]

@[simp]
lemma loxodromeA_neg_one_pos {q r : ℝ} (hqr : q * r = 1) (θ : ℝ) :
    loxodromeA (-1) q r θ = Real.sinh θ := by
  have h1 : (-1 : ℝ) ≠ 1 := by norm_num
  simp [loxodromeA, h1, hqr]

@[simp]
lemma loxodromeA_neg_one_neg {q r : ℝ} (hqr : q * r = -1) (θ : ℝ) :
    loxodromeA (-1) q r θ = Real.cosh θ := by
  rw [loxodromeA]
  have h1 : (-1 : ℝ) ≠ 1 := by norm_num
  have h2 : q * r ≠ 1 := by rw [hqr]; norm_num
  simp [h1, h2]

@[simp]
lemma loxodromeB_one (θ : ℝ) : loxodromeB 1 θ = Real.sin (2 * θ) := by
  simp [loxodromeB]

@[simp]
lemma loxodromeB_neg_one (θ : ℝ) : loxodromeB (-1) θ = Real.sinh (2 * θ) := by
  have h1 : (-1 : ℝ) ≠ 1 := by norm_num
  simp [loxodromeB, h1]

/-- Right-hand side of Theorem 1 with sign parameter `s ∈ {1, -1}` (`∓`). -/
def generalLoxodromeRHS (p q r g₁₁ g₁₂ g₂₂ θ s : ℝ) : ℝ :=
  (-2 * p * q * r * g₁₁ * g₁₂ * loxodromeA p q r θ ^ 2 +
      s * g₁₁ * Real.sqrt (p * (g₁₁ * g₂₂ - g₁₂ ^ 2)) * loxodromeB p θ) /
    (2 * (g₁₂ ^ 2 - q * r * g₁₁ * g₂₂ * (-p * loxodromeA p q r θ ^ 2 + q * r)))

lemma generalLoxodromeRHS_def (p q r g₁₁ g₁₂ g₂₂ θ s : ℝ) :
    generalLoxodromeRHS p q r g₁₁ g₁₂ g₂₂ θ s =
      (-2 * p * q * r * g₁₁ * g₁₂ * loxodromeA p q r θ ^ 2 +
          s * g₁₁ * Real.sqrt (p * (g₁₁ * g₂₂ - g₁₂ ^ 2)) * loxodromeB p θ) /
        (2 * (g₁₂ ^ 2 - q * r * g₁₁ * g₂₂ * (-p * loxodromeA p q r θ ^ 2 + q * r))) := by
  rw [generalLoxodromeRHS]

private lemma quad_roots_iff {a b c d u : ℝ} (ha : a ≠ 0) (hdisc : b ^ 2 - 4 * a * c = d ^ 2) :
    a * u ^ 2 + b * u + c = 0 ↔
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ u = (-b + s * d) / (2 * a) := by
  constructor
  · intro heq
    have hcomp : (2 * a * u + b) ^ 2 = d ^ 2 := by
      rw [← hdisc]; linear_combination 4 * a * heq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcomp with hpos | hneg
    · refine ⟨1, Or.inl rfl, ?_⟩; field_simp [ha]; linarith
    · refine ⟨-1, Or.inr rfl, ?_⟩; field_simp [ha]; linarith
  · rintro ⟨s, hs, rfl⟩
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have h2a : (2 * a) ≠ 0 := mul_ne_zero two_ne_zero ha
    have hnum : a * (-b + s * d) ^ 2 + b * (-b + s * d) * (2 * a) + c * (2 * a) ^ 2 = 0 := by
      linear_combination a * d ^ 2 * hs2 - a * hdisc
    have hfrac : a * ((-b + s * d) / (2 * a)) ^ 2 + b * ((-b + s * d) / (2 * a)) + c =
        (a * (-b + s * d) ^ 2 + b * (-b + s * d) * (2 * a) + c * (2 * a) ^ 2) / (2 * a) ^ 2 := by
      field_simp [h2a]
    rw [hfrac, hnum, zero_div]

/-- **Case 1 (`\ref{1}`–`\ref{4}`):** spacelike loxodrome with spacelike meridian on a spacelike
surface (`p = q = r = 1`). Solving the squared cosine equation `(2)`/`(3)` is equivalent to
`(4)`. -/
theorem spacelike_spacelike_loxodrome_eq_iff {g₁₁ g₁₂ g₂₂ θ u : ℝ}
    (hdet : 0 ≤ g₁₁ * g₂₂ - g₁₂ ^ 2)
    (hden : g₁₂ ^ 2 - g₁₁ * g₂₂ * Real.cos θ ^ 2 ≠ 0) :
    Real.cos θ ^ 2 * (g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * u + g₁₁ * g₂₂ * u ^ 2) =
        (g₁₁ + g₁₂ * u) ^ 2 ↔
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        u = (-2 * g₁₁ * g₁₂ * Real.sin θ ^ 2 +
          s * g₁₁ * Real.sqrt (g₁₁ * g₂₂ - g₁₂ ^ 2) * Real.sin (2 * θ)) /
          (2 * (g₁₂ ^ 2 - g₁₁ * g₂₂ * Real.cos θ ^ 2)) := by
  have hsc := Real.sin_sq_add_cos_sq θ
  have hquad_iff :
      Real.cos θ ^ 2 * (g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * u + g₁₁ * g₂₂ * u ^ 2) =
          (g₁₁ + g₁₂ * u) ^ 2 ↔
        (g₁₂ ^ 2 - g₁₁ * g₂₂ * Real.cos θ ^ 2) * u ^ 2 +
          (2 * g₁₁ * g₁₂ * Real.sin θ ^ 2) * u + g₁₁ ^ 2 * Real.sin θ ^ 2 = 0 := by
    constructor <;> intro h
    · linear_combination -h + (g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * u) * hsc
    · linear_combination -h + (g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * u) * hsc
  rw [hquad_iff]
  have hdisc :
      (2 * g₁₁ * g₁₂ * Real.sin θ ^ 2) ^ 2 -
        4 * (g₁₂ ^ 2 - g₁₁ * g₂₂ * Real.cos θ ^ 2) * (g₁₁ ^ 2 * Real.sin θ ^ 2) =
        (g₁₁ * Real.sqrt (g₁₁ * g₂₂ - g₁₂ ^ 2) * Real.sin (2 * θ)) ^ 2 := by
    have hsq : Real.sqrt (g₁₁ * g₂₂ - g₁₂ ^ 2) ^ 2 = g₁₁ * g₂₂ - g₁₂ ^ 2 := Real.sq_sqrt hdet
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    rw [hsin2]
    linear_combination -4 * g₁₁ ^ 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 * hsq +
      4 * g₁₁ ^ 2 * g₁₂ ^ 2 * Real.sin θ ^ 2 * hsc
  simpa only [mul_assoc, neg_mul] using quad_roots_iff hden hdisc

/-- **Cases 2 & 4 (`\ref{5}`–`\ref{6}` and `\ref{9}`–`\ref{10}`):** on a timelike surface (`p = -1`)
when loxodrome and meridian share the same causal character (`q * r = 1`), the squared `cosh`
equation is equivalent to `(6)`/`(10)`. -/
theorem timelike_same_causal_loxodrome_eq_iff {g₁₁ g₁₂ g₂₂ θ u : ℝ}
    (hdet : 0 ≤ g₁₂ ^ 2 - g₁₁ * g₂₂)
    (hden : g₁₂ ^ 2 - g₁₁ * g₂₂ * Real.cosh θ ^ 2 ≠ 0) :
    Real.cosh θ ^ 2 * (g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * u + g₁₁ * g₂₂ * u ^ 2) =
        (g₁₁ + g₁₂ * u) ^ 2 ↔
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        u = (2 * g₁₁ * g₁₂ * Real.sinh θ ^ 2 +
          s * g₁₁ * Real.sqrt (g₁₂ ^ 2 - g₁₁ * g₂₂) * Real.sinh (2 * θ)) /
          (2 * (g₁₂ ^ 2 - g₁₁ * g₂₂ * Real.cosh θ ^ 2)) := by
  have hch := Real.cosh_sq_sub_sinh_sq θ
  have hquad_iff :
      Real.cosh θ ^ 2 * (g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * u + g₁₁ * g₂₂ * u ^ 2) =
          (g₁₁ + g₁₂ * u) ^ 2 ↔
        (g₁₂ ^ 2 - g₁₁ * g₂₂ * Real.cosh θ ^ 2) * u ^ 2 +
          (-2 * g₁₁ * g₁₂ * Real.sinh θ ^ 2) * u + (-(g₁₁ ^ 2 * Real.sinh θ ^ 2)) = 0 := by
    constructor <;> intro h
    · linear_combination -h + (g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * u) * hch
    · linear_combination -h + (g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * u) * hch
  rw [hquad_iff]
  have hdisc :
      (-2 * g₁₁ * g₁₂ * Real.sinh θ ^ 2) ^ 2 -
        4 * (g₁₂ ^ 2 - g₁₁ * g₂₂ * Real.cosh θ ^ 2) * (-(g₁₁ ^ 2 * Real.sinh θ ^ 2)) =
        (g₁₁ * Real.sqrt (g₁₂ ^ 2 - g₁₁ * g₂₂) * Real.sinh (2 * θ)) ^ 2 := by
    have hsq : Real.sqrt (g₁₂ ^ 2 - g₁₁ * g₂₂) ^ 2 = g₁₂ ^ 2 - g₁₁ * g₂₂ := Real.sq_sqrt hdet
    have hsh2 : Real.sinh (2 * θ) = 2 * Real.sinh θ * Real.cosh θ := Real.sinh_two_mul θ
    rw [hsh2]
    linear_combination -4 * g₁₁ ^ 2 * Real.sinh θ ^ 2 * Real.cosh θ ^ 2 * hsq -
      4 * g₁₁ ^ 2 * g₁₂ ^ 2 * Real.sinh θ ^ 2 * hch
  simpa only [neg_mul, neg_neg, mul_assoc] using quad_roots_iff hden hdisc

/-- **Case 3 (`\ref{7}`–`\ref{8}`, also valid for `q = -1, r = 1`):** on a timelike surface
(`p = -1`) when loxodrome and meridian have opposite causal characters (`q * r = -1`), the squared
`sinh` equation is equivalent to `(8)`. -/
theorem timelike_mixed_loxodrome_eq_iff {g₁₁ g₁₂ g₂₂ θ u : ℝ}
    (hdet : 0 ≤ g₁₂ ^ 2 - g₁₁ * g₂₂)
    (hden : g₁₂ ^ 2 + g₁₁ * g₂₂ * Real.sinh θ ^ 2 ≠ 0) :
    Real.sinh θ ^ 2 * (-(g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * u + g₁₁ * g₂₂ * u ^ 2)) =
        (g₁₁ + g₁₂ * u) ^ 2 ↔
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        u = (-2 * g₁₁ * g₁₂ * Real.cosh θ ^ 2 +
          s * g₁₁ * Real.sqrt (g₁₂ ^ 2 - g₁₁ * g₂₂) * Real.sinh (2 * θ)) /
          (2 * (g₁₂ ^ 2 + g₁₁ * g₂₂ * Real.sinh θ ^ 2)) := by
  have hch := Real.cosh_sq_sub_sinh_sq θ
  have hquad_iff :
      Real.sinh θ ^ 2 * (-(g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * u + g₁₁ * g₂₂ * u ^ 2)) =
          (g₁₁ + g₁₂ * u) ^ 2 ↔
        (g₁₂ ^ 2 + g₁₁ * g₂₂ * Real.sinh θ ^ 2) * u ^ 2 +
          (2 * g₁₁ * g₁₂ * Real.cosh θ ^ 2) * u + g₁₁ ^ 2 * Real.cosh θ ^ 2 = 0 := by
    constructor <;> intro h
    · linear_combination -h + (g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * u) * hch
    · linear_combination -h + (g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * u) * hch
  rw [hquad_iff]
  have hdisc :
      (2 * g₁₁ * g₁₂ * Real.cosh θ ^ 2) ^ 2 -
        4 * (g₁₂ ^ 2 + g₁₁ * g₂₂ * Real.sinh θ ^ 2) * (g₁₁ ^ 2 * Real.cosh θ ^ 2) =
        (g₁₁ * Real.sqrt (g₁₂ ^ 2 - g₁₁ * g₂₂) * Real.sinh (2 * θ)) ^ 2 := by
    have hsq : Real.sqrt (g₁₂ ^ 2 - g₁₁ * g₂₂) ^ 2 = g₁₂ ^ 2 - g₁₁ * g₂₂ := Real.sq_sqrt hdet
    have hsh2 : Real.sinh (2 * θ) = 2 * Real.sinh θ * Real.cosh θ := Real.sinh_two_mul θ
    rw [hsh2]
    linear_combination -4 * g₁₁ ^ 2 * Real.sinh θ ^ 2 * Real.cosh θ ^ 2 * hsq +
      4 * g₁₁ ^ 2 * g₁₂ ^ 2 * Real.cosh θ ^ 2 * hch
  simpa only [mul_assoc, neg_mul] using quad_roots_iff hden hdisc

/-- **Loxodrome condition at `(x, y x)` along `t ↦ Ω ![t, y t]`:**
a curve `t ↦ Ω ![t, y t]` cuts the meridian `t ↦ Ω ![t, y x]` at causal type `(p, q, r)` and
Lorentzian angle `θ` at `x`. -/
def IsLoxodromeAt (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (y : ℝ → ℝ) (x p q r θ : ℝ) : Prop :=
  let vₘ := coordPartial 0 Ω ![x, y x]
  let v_c := deriv (fun t ↦ Ω ![t, y t]) x
  0 < p * surfaceDet Ω x (y x) ∧
  0 < r * minkowski3Inner vₘ vₘ ∧
  0 < q * minkowski3Inner v_c v_c ∧
  (p = 1 → q = 1 ∧ r = 1 ∧
    minkowski3Inner v_c vₘ = minkowski3Norm v_c * minkowski3Norm vₘ * Real.cos θ) ∧
  (p = -1 → q * r = 1 →
    |minkowski3Inner v_c vₘ| = minkowski3Norm v_c * minkowski3Norm vₘ * Real.cosh θ) ∧
  (p = -1 → q * r = -1 →
    |minkowski3Inner v_c vₘ| = minkowski3Norm v_c * minkowski3Norm vₘ * Real.sinh θ)

lemma inner_curve_meridian {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    {y : ℝ → ℝ} {y' x : ℝ}
    (hΩ : DifferentiableAt ℝ Ω ![x, y x]) (hy : HasDerivAt y y' x) :
    minkowski3Inner (deriv (fun t ↦ Ω ![t, y t]) x) (coordPartial 0 Ω ![x, y x]) =
      g11 Ω x (y x) + g12 Ω x (y x) * y' := by
  rw [(hasDerivAt_surface_curve hΩ hy).deriv, minkowski3Inner_eq_signedInner, signedInner_add_left,
    signedInner_smul_left, signedInner_comm minkowski3Sign (coordPartial 1 Ω ![x, y x])]
  have h11 : signedInner minkowski3Sign (coordPartial 0 Ω ![x, y x])
      (coordPartial 0 Ω ![x, y x]) = g11 Ω x (y x) := rfl
  have h12 : signedInner minkowski3Sign (coordPartial 0 Ω ![x, y x])
      (coordPartial 1 Ω ![x, y x]) = g12 Ω x (y x) := rfl
  rw [h11, h12]; ring

lemma inner_curve_self {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    {y : ℝ → ℝ} {y' x : ℝ}
    (hΩ : DifferentiableAt ℝ Ω ![x, y x]) (hy : HasDerivAt y y' x) :
    minkowski3Inner (deriv (fun t ↦ Ω ![t, y t]) x) (deriv (fun t ↦ Ω ![t, y t]) x) =
      g11 Ω x (y x) + 2 * g12 Ω x (y x) * y' + g22 Ω x (y x) * y' ^ 2 := by
  rw [(hasDerivAt_surface_curve hΩ hy).deriv, minkowski3Inner_eq_signedInner, signedInner_add_left,
    signedInner_add_right, signedInner_add_right, signedInner_smul_left, signedInner_smul_left,
    signedInner_smul_right, signedInner_smul_right,
    signedInner_comm minkowski3Sign (coordPartial 1 Ω ![x, y x])]
  have h11 : signedInner minkowski3Sign (coordPartial 0 Ω ![x, y x])
      (coordPartial 0 Ω ![x, y x]) = g11 Ω x (y x) := rfl
  have h12 : signedInner minkowski3Sign (coordPartial 0 Ω ![x, y x])
      (coordPartial 1 Ω ![x, y x]) = g12 Ω x (y x) := rfl
  have h22 : signedInner minkowski3Sign (coordPartial 1 Ω ![x, y x])
      (coordPartial 1 Ω ![x, y x]) = g22 Ω x (y x) := rfl
  rw [h11, h12, h22]; ring

/-- Definitional equivalence for `IsLoxodromeAt`. -/
lemma isLoxodromeAt_iff (Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (y : ℝ → ℝ) (x p q r θ : ℝ) :
    IsLoxodromeAt Ω y x p q r θ ↔
      0 < p * surfaceDet Ω x (y x) ∧
      0 < r * minkowski3Inner (coordPartial 0 Ω ![x, y x]) (coordPartial 0 Ω ![x, y x]) ∧
      0 < q * minkowski3Inner (deriv (fun t ↦ Ω ![t, y t]) x)
        (deriv (fun t ↦ Ω ![t, y t]) x) ∧
      (p = 1 → q = 1 ∧ r = 1 ∧
        minkowski3Inner (deriv (fun t ↦ Ω ![t, y t]) x) (coordPartial 0 Ω ![x, y x]) =
          minkowski3Norm (deriv (fun t ↦ Ω ![t, y t]) x) *
            minkowski3Norm (coordPartial 0 Ω ![x, y x]) * Real.cos θ) ∧
      (p = -1 → q * r = 1 →
        |minkowski3Inner (deriv (fun t ↦ Ω ![t, y t]) x) (coordPartial 0 Ω ![x, y x])| =
          minkowski3Norm (deriv (fun t ↦ Ω ![t, y t]) x) *
            minkowski3Norm (coordPartial 0 Ω ![x, y x]) * Real.cosh θ) ∧
      (p = -1 → q * r = -1 →
        |minkowski3Inner (deriv (fun t ↦ Ω ![t, y t]) x) (coordPartial 0 Ω ![x, y x])| =
          minkowski3Norm (deriv (fun t ↦ Ω ![t, y t]) x) *
            minkowski3Norm (coordPartial 0 Ω ![x, y x]) * Real.sinh θ) :=
  Iff.rfl

/-- Pseudo-Euclidean speed `minkowski3Norm (deriv (fun t ↦ Ω ![t, y t]) x)` via the first
fundamental form. -/
lemma minkowski3Norm_deriv_surface_curve {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    {y : ℝ → ℝ} {y' x : ℝ}
    (hΩ : DifferentiableAt ℝ Ω ![x, y x]) (hy : HasDerivAt y y' x) :
    minkowski3Norm (deriv (fun t ↦ Ω ![t, y t]) x) =
      Real.sqrt |g11 Ω x (y x) + 2 * g12 Ω x (y x) * y' + g22 Ω x (y x) * y' ^ 2| := by
  rw [minkowski3Norm_def, signedNorm_def, ← minkowski3Inner_eq_signedInner, inner_curve_self hΩ hy]

/-- Coordinate form of `IsLoxodromeAt` given differentiability of `Ω` and `HasDerivAt y y' x`. -/
lemma isLoxodromeAt_iff_of_hasDerivAt {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    {y : ℝ → ℝ} {y' x p q r θ : ℝ}
    (hΩ : DifferentiableAt ℝ Ω ![x, y x]) (hy : HasDerivAt y y' x) :
    IsLoxodromeAt Ω y x p q r θ ↔
      0 < p * surfaceDet Ω x (y x) ∧
      0 < r * g11 Ω x (y x) ∧
      0 < q * (g11 Ω x (y x) + 2 * g12 Ω x (y x) * y' + g22 Ω x (y x) * y' ^ 2) ∧
      (p = 1 → q = 1 ∧ r = 1 ∧
        g11 Ω x (y x) + g12 Ω x (y x) * y' =
          Real.sqrt |g11 Ω x (y x) + 2 * g12 Ω x (y x) * y' + g22 Ω x (y x) * y' ^ 2| *
            Real.sqrt |g11 Ω x (y x)| * Real.cos θ) ∧
      (p = -1 → q * r = 1 →
        |g11 Ω x (y x) + g12 Ω x (y x) * y'| =
          Real.sqrt |g11 Ω x (y x) + 2 * g12 Ω x (y x) * y' + g22 Ω x (y x) * y' ^ 2| *
            Real.sqrt |g11 Ω x (y x)| * Real.cosh θ) ∧
      (p = -1 → q * r = -1 →
        |g11 Ω x (y x) + g12 Ω x (y x) * y'| =
          Real.sqrt |g11 Ω x (y x) + 2 * g12 Ω x (y x) * y' + g22 Ω x (y x) * y' ^ 2| *
            Real.sqrt |g11 Ω x (y x)| * Real.sinh θ) := by
  rw [isLoxodromeAt_iff, ← g11_eq_inner, inner_curve_self hΩ hy, inner_curve_meridian hΩ hy,
    minkowski3Norm_deriv_surface_curve hΩ hy]
  have hnorm0 : minkowski3Norm (coordPartial 0 Ω ![x, y x]) = Real.sqrt |g11 Ω x (y x)| := by
    rw [minkowski3Norm_def, signedNorm_def, ← minkowski3Inner_eq_signedInner, ← g11_eq_inner]
  rw [hnorm0]

/-- Orthogonal-surface (`g₁₂ = 0`) constructor for `IsLoxodromeAt` from the squared separated
loxodrome ODE `p * r * g₂₂ * y' ^ 2 * (q * r - p * A ^ 2) = r * g₁₁ * A ^ 2`. -/
theorem isLoxodromeAt_of_g12_zero {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    {y : ℝ → ℝ} {y' x p q r θ : ℝ}
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) (hr : r = 1 ∨ r = -1)
    (hΩ : DifferentiableAt ℝ Ω ![x, y x]) (hy : HasDerivAt y y' x)
    (hg12 : g12 Ω x (y x) = 0)
    (hdet : 0 < p * surfaceDet Ω x (y x))
    (hmer : 0 < r * g11 Ω x (y x))
    (hp1 : p = 1 → q = 1 ∧ r = 1 ∧ 0 ≤ Real.cos θ)
    (hmix : p = -1 → q * r = -1 → 0 ≤ Real.sinh θ)
    (hA_den : q * r - p * loxodromeA p q r θ ^ 2 ≠ 0)
    (hode : p * r * g22 Ω x (y x) * y' ^ 2 * (q * r - p * loxodromeA p q r θ ^ 2) =
      r * g11 Ω x (y x) * loxodromeA p q r θ ^ 2) :
    IsLoxodromeAt Ω y x p q r θ := by
  set g₁₁ := g11 Ω x (y x)
  set g₂₂ := g22 Ω x (y x)
  have hden_pos : 0 < q * r - p * loxodromeA p q r θ ^ 2 := by
    rcases hp with rfl | rfl
    · obtain ⟨rfl, rfl, _⟩ := hp1 rfl
      rw [loxodromeA_one] at hA_den ⊢
      have hco : 1 * 1 - 1 * Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [hco] at hA_den ⊢
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hA_den)
    · rcases (show q * r = 1 ∨ q * r = -1 by
        rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> norm_num) with hqr | hqr
      · rw [loxodromeA_neg_one_pos hqr, hqr]
        have : (1 : ℝ) - -1 * Real.sinh θ ^ 2 = Real.cosh θ ^ 2 := by
          linarith [Real.cosh_sq_sub_sinh_sq θ]
        rw [this]; exact sq_pos_of_pos (Real.cosh_pos θ)
      · rw [loxodromeA_neg_one_neg hqr, hqr] at hA_den ⊢
        have : (-1 : ℝ) - -1 * Real.cosh θ ^ 2 = Real.sinh θ ^ 2 := by
          linarith [Real.cosh_sq_sub_sinh_sq θ]
        rw [this] at hA_den ⊢
        exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hA_den)
  have hcur_eq : q * (g₁₁ + g₂₂ * y' ^ 2) * (q * r - p * loxodromeA p q r θ ^ 2) =
      r * g₁₁ := by
    rcases hp with rfl | rfl
    · obtain ⟨rfl, rfl, _⟩ := hp1 rfl
      rw [loxodromeA_one] at hode ⊢
      linear_combination hode
    · rcases hq with rfl | rfl <;> rcases hr with rfl | rfl
      · have hqr : (1 : ℝ) * 1 = 1 := by norm_num
        rw [loxodromeA_neg_one_pos hqr] at hode ⊢
        linear_combination -hode
      · have hqr : (1 : ℝ) * (-1) = -1 := by norm_num
        rw [loxodromeA_neg_one_neg hqr] at hode ⊢
        linear_combination hode
      · have hqr : (-1 : ℝ) * 1 = -1 := by norm_num
        rw [loxodromeA_neg_one_neg hqr] at hode ⊢
        linear_combination hode
      · have hqr : (-1 : ℝ) * (-1) = 1 := by norm_num
        rw [loxodromeA_neg_one_pos hqr] at hode ⊢
        linear_combination -hode
  have hcur_pos : 0 < q * (g₁₁ + g₂₂ * y' ^ 2) := by
    have hmul : 0 < q * (g₁₁ + g₂₂ * y' ^ 2) * (q * r - p * loxodromeA p q r θ ^ 2) := by
      rw [hcur_eq]; exact hmer
    exact pos_of_mul_pos_left hmul hden_pos.le
  rw [isLoxodromeAt_iff_of_hasDerivAt hΩ hy, hg12]
  simp only [mul_zero, zero_mul, add_zero]
  refine ⟨hdet, hmer, hcur_pos, ?_, ?_, ?_⟩
  · intro hp_eq
    subst hp_eq
    obtain ⟨rfl, rfl, hcos⟩ := hp1 rfl
    refine ⟨rfl, rfl, ?_⟩
    rw [loxodromeA_one] at hcur_eq
    have h11 : 0 < g₁₁ := by simpa using hmer
    have hcur1 : 0 < g₁₁ + g₂₂ * y' ^ 2 := by simpa using hcur_pos
    have hco : (1 : ℝ) * 1 - 1 * Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [one_mul, hco] at hcur_eq
    have hsq : (Real.sqrt |g₁₁ + g₂₂ * y' ^ 2| * Real.sqrt |g₁₁| * Real.cos θ) ^ 2 =
        g₁₁ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _),
        abs_of_pos hcur1, abs_of_pos h11]
      linear_combination g₁₁ * hcur_eq
    have hrhs_nn : 0 ≤ Real.sqrt |g₁₁ + g₂₂ * y' ^ 2| * Real.sqrt |g₁₁| * Real.cos θ :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hcos
    exact (sq_eq_sq₀ h11.le hrhs_nn).mp hsq.symm
  · intro hp_eq hqr
    subst hp_eq
    rw [loxodromeA_neg_one_pos hqr, hqr] at hcur_eq
    have hch : (1 : ℝ) - -1 * Real.sinh θ ^ 2 = Real.cosh θ ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq θ]
    rw [hch] at hcur_eq
    have habs_eq : |g₁₁ + g₂₂ * y' ^ 2| * Real.cosh θ ^ 2 = |g₁₁| := by
      have h1 : |q * (g₁₁ + g₂₂ * y' ^ 2) * Real.cosh θ ^ 2| = |r * g₁₁| :=
        congrArg abs hcur_eq
      have hq1 : |q| = 1 := by rcases hq with rfl | rfl <;> norm_num
      have hr1 : |r| = 1 := by rcases hr with rfl | rfl <;> norm_num
      rwa [abs_mul, abs_mul, abs_mul, hq1, hr1, one_mul, one_mul,
        abs_of_nonneg (sq_nonneg (Real.cosh θ))] at h1
    have hsq : (Real.sqrt |g₁₁ + g₂₂ * y' ^ 2| * Real.sqrt |g₁₁| * Real.cosh θ) ^ 2 =
        |g₁₁| ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]
      linear_combination |g₁₁| * habs_eq
    have hrhs_nn : 0 ≤ Real.sqrt |g₁₁ + g₂₂ * y' ^ 2| * Real.sqrt |g₁₁| * Real.cosh θ :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.cosh_pos θ).le
    exact (sq_eq_sq₀ (abs_nonneg _) hrhs_nn).mp hsq.symm
  · intro hp_eq hqr
    subst hp_eq
    have hsh := hmix rfl hqr
    rw [loxodromeA_neg_one_neg hqr, hqr] at hcur_eq
    have hch : (-1 : ℝ) - -1 * Real.cosh θ ^ 2 = Real.sinh θ ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq θ]
    rw [hch] at hcur_eq
    have habs_eq : |g₁₁ + g₂₂ * y' ^ 2| * Real.sinh θ ^ 2 = |g₁₁| := by
      have h1 : |q * (g₁₁ + g₂₂ * y' ^ 2) * Real.sinh θ ^ 2| = |r * g₁₁| :=
        congrArg abs hcur_eq
      have hq1 : |q| = 1 := by rcases hq with rfl | rfl <;> norm_num
      have hr1 : |r| = 1 := by rcases hr with rfl | rfl <;> norm_num
      rwa [abs_mul, abs_mul, abs_mul, hq1, hr1, one_mul, one_mul,
        abs_of_nonneg (sq_nonneg (Real.sinh θ))] at h1
    have hsq : (Real.sqrt |g₁₁ + g₂₂ * y' ^ 2| * Real.sqrt |g₁₁| * Real.sinh θ) ^ 2 =
        |g₁₁| ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]
      linear_combination |g₁₁| * habs_eq
    have hrhs_nn : 0 ≤ Real.sqrt |g₁₁ + g₂₂ * y' ^ 2| * Real.sqrt |g₁₁| * Real.sinh θ :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsh
    exact (sq_eq_sq₀ (abs_nonneg _) hrhs_nn).mp hsq.symm


/-- **Equation `(4)`:** spacelike loxodrome with spacelike meridian on a spacelike surface
(`p = q = r = 1`). -/
theorem loxodrome_ode_eq4 {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {y : ℝ → ℝ} {y' x θ : ℝ}
    (hΩ : DifferentiableAt ℝ Ω ![x, y x]) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt Ω y x 1 1 1 θ)
    (hden : g12 Ω x (y x) ^ 2 - g11 Ω x (y x) * g22 Ω x (y x) * Real.cos θ ^ 2 ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      y' = (-2 * g11 Ω x (y x) * g12 Ω x (y x) * Real.sin θ ^ 2 +
        s * g11 Ω x (y x) * Real.sqrt (g11 Ω x (y x) * g22 Ω x (y x) - g12 Ω x (y x) ^ 2) *
          Real.sin (2 * θ)) /
        (2 * (g12 Ω x (y x) ^ 2 - g11 Ω x (y x) * g22 Ω x (y x) * Real.cos θ ^ 2)) := by
  rcases hlox with ⟨hdet_pos, hmer_pos, hcur_pos, h1, _, _⟩
  obtain ⟨_, _, hcos⟩ := h1 rfl
  set g₁₁ := g11 Ω x (y x)
  set g₁₂ := g12 Ω x (y x)
  set g₂₂ := g22 Ω x (y x)
  have hdet : 0 ≤ g₁₁ * g₂₂ - g₁₂ ^ 2 := by
    rw [one_mul, surfaceDet_def] at hdet_pos; exact hdet_pos.le
  have hmer : 0 < g₁₁ := by rw [one_mul] at hmer_pos; exact hmer_pos
  have hvc_inner := inner_curve_self hΩ hy
  have hvcm_inner := inner_curve_meridian hΩ hy
  have hcur : 0 < g₁₁ + 2 * g₁₂ * y' + g₂₂ * y' ^ 2 := by
    rw [one_mul, hvc_inner] at hcur_pos; exact hcur_pos
  have hsq : Real.cos θ ^ 2 * (g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * y' + g₁₁ * g₂₂ * y' ^ 2) =
      (g₁₁ + g₁₂ * y') ^ 2 := by
    have hsq' : minkowski3Inner (deriv (fun t ↦ Ω ![t, y t]) x) (coordPartial 0 Ω ![x, y x]) ^ 2 =
        minkowski3Norm (deriv (fun t ↦ Ω ![t, y t]) x) ^ 2 *
          minkowski3Norm (coordPartial 0 Ω ![x, y x]) ^ 2 * Real.cos θ ^ 2 := by
      rw [hcos]; ring
    rw [sq_minkowski3Norm, sq_minkowski3Norm, hvcm_inner, hvc_inner] at hsq'
    have hsq'' : (g₁₁ + g₁₂ * y') ^ 2 =
        |g₁₁ + 2 * g₁₂ * y' + g₂₂ * y' ^ 2| * |g₁₁| * Real.cos θ ^ 2 := hsq'
    rw [abs_of_pos hcur, abs_of_pos hmer] at hsq''
    linarith [show (g₁₁ + 2 * g₁₂ * y' + g₂₂ * y' ^ 2) * g₁₁ =
      g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * y' + g₁₁ * g₂₂ * y' ^ 2 by ring]
  exact (spacelike_spacelike_loxodrome_eq_iff hdet hden).mp hsq

/-- **Equations `(6)` and `(10)`:** loxodrome on a timelike surface (`p = -1`) with same causal
character as the meridian (`q * r = 1`). -/
theorem loxodrome_ode_eq6_eq10 {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {y : ℝ → ℝ} {y' x q r θ : ℝ}
    (hqr : q * r = 1) (hΩ : DifferentiableAt ℝ Ω ![x, y x]) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt Ω y x (-1) q r θ)
    (hden : g12 Ω x (y x) ^ 2 - g11 Ω x (y x) * g22 Ω x (y x) * Real.cosh θ ^ 2 ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      y' = (2 * g11 Ω x (y x) * g12 Ω x (y x) * Real.sinh θ ^ 2 +
        s * g11 Ω x (y x) * Real.sqrt (g12 Ω x (y x) ^ 2 - g11 Ω x (y x) * g22 Ω x (y x)) *
          Real.sinh (2 * θ)) /
        (2 * (g12 Ω x (y x) ^ 2 - g11 Ω x (y x) * g22 Ω x (y x) * Real.cosh θ ^ 2)) := by
  rcases hlox with ⟨hdet_pos, hmer_pos, hcur_pos, _, h2, _⟩
  have hcosh := h2 rfl hqr
  set g₁₁ := g11 Ω x (y x)
  set g₁₂ := g12 Ω x (y x)
  set g₂₂ := g22 Ω x (y x)
  have hdet : 0 ≤ g₁₂ ^ 2 - g₁₁ * g₂₂ := by rw [surfaceDet_def] at hdet_pos; linarith
  have hvc_inner := inner_curve_self hΩ hy
  have hvcm_inner := inner_curve_meridian hΩ hy
  have hprod_pos : 0 < (g₁₁ + 2 * g₁₂ * y' + g₂₂ * y' ^ 2) * g₁₁ := by
    have h1 : 0 < r * g₁₁ := hmer_pos
    have h2' : 0 < q * (g₁₁ + 2 * g₁₂ * y' + g₂₂ * y' ^ 2) := by
      rw [hvc_inner] at hcur_pos; exact hcur_pos
    have hmul := mul_pos h1 h2'
    have heq : (r * g₁₁) * (q * (g₁₁ + 2 * g₁₂ * y' + g₂₂ * y' ^ 2)) =
        (q * r) * ((g₁₁ + 2 * g₁₂ * y' + g₂₂ * y' ^ 2) * g₁₁) := by ring
    rw [heq, hqr, one_mul] at hmul; exact hmul
  have hsq : Real.cosh θ ^ 2 * (g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * y' + g₁₁ * g₂₂ * y' ^ 2) =
      (g₁₁ + g₁₂ * y') ^ 2 := by
    have hsq' : |minkowski3Inner (deriv (fun t ↦ Ω ![t, y t]) x) (coordPartial 0 Ω ![x, y x])| ^ 2 =
        minkowski3Norm (deriv (fun t ↦ Ω ![t, y t]) x) ^ 2 *
          minkowski3Norm (coordPartial 0 Ω ![x, y x]) ^ 2 * Real.cosh θ ^ 2 := by
      rw [hcosh]; ring
    rw [sq_abs, sq_minkowski3Norm, sq_minkowski3Norm, hvcm_inner, hvc_inner] at hsq'
    have hsq'' : (g₁₁ + g₁₂ * y') ^ 2 =
        |g₁₁ + 2 * g₁₂ * y' + g₂₂ * y' ^ 2| * |g₁₁| * Real.cosh θ ^ 2 := hsq'
    rw [← abs_mul, abs_of_pos hprod_pos] at hsq''
    linarith [show (g₁₁ + 2 * g₁₂ * y' + g₂₂ * y' ^ 2) * g₁₁ =
      g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * y' + g₁₁ * g₂₂ * y' ^ 2 by ring]
  exact (timelike_same_causal_loxodrome_eq_iff hdet hden).mp hsq

/-- **Equation `(6)`:** spacelike loxodrome with spacelike meridian on a timelike surface. -/
theorem loxodrome_ode_eq6 {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {y : ℝ → ℝ} {y' x θ : ℝ}
    (hΩ : DifferentiableAt ℝ Ω ![x, y x]) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt Ω y x (-1) 1 1 θ)
    (hden : g12 Ω x (y x) ^ 2 - g11 Ω x (y x) * g22 Ω x (y x) * Real.cosh θ ^ 2 ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      y' = (2 * g11 Ω x (y x) * g12 Ω x (y x) * Real.sinh θ ^ 2 +
        s * g11 Ω x (y x) * Real.sqrt (g12 Ω x (y x) ^ 2 - g11 Ω x (y x) * g22 Ω x (y x)) *
          Real.sinh (2 * θ)) /
        (2 * (g12 Ω x (y x) ^ 2 - g11 Ω x (y x) * g22 Ω x (y x) * Real.cosh θ ^ 2)) :=
  loxodrome_ode_eq6_eq10 (by norm_num) hΩ hy hlox hden

/-- **Equation `(10)`:** timelike loxodrome with timelike meridian on a timelike surface. -/
theorem loxodrome_ode_eq10 {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {y : ℝ → ℝ} {y' x θ : ℝ}
    (hΩ : DifferentiableAt ℝ Ω ![x, y x]) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt Ω y x (-1) (-1) (-1) θ)
    (hden : g12 Ω x (y x) ^ 2 - g11 Ω x (y x) * g22 Ω x (y x) * Real.cosh θ ^ 2 ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      y' = (2 * g11 Ω x (y x) * g12 Ω x (y x) * Real.sinh θ ^ 2 +
        s * g11 Ω x (y x) * Real.sqrt (g12 Ω x (y x) ^ 2 - g11 Ω x (y x) * g22 Ω x (y x)) *
          Real.sinh (2 * θ)) /
        (2 * (g12 Ω x (y x) ^ 2 - g11 Ω x (y x) * g22 Ω x (y x) * Real.cosh θ ^ 2)) :=
  loxodrome_ode_eq6_eq10 (by norm_num) hΩ hy hlox hden

/-- **Equation `(8)`:** loxodrome on a timelike surface (`p = -1`) with opposite causal character
to the meridian (`q * r = -1`). -/
theorem loxodrome_ode_eq8 {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {y : ℝ → ℝ} {y' x q r θ : ℝ}
    (hqr : q * r = -1) (hΩ : DifferentiableAt ℝ Ω ![x, y x]) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt Ω y x (-1) q r θ)
    (hden : g12 Ω x (y x) ^ 2 + g11 Ω x (y x) * g22 Ω x (y x) * Real.sinh θ ^ 2 ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      y' = (-2 * g11 Ω x (y x) * g12 Ω x (y x) * Real.cosh θ ^ 2 +
        s * g11 Ω x (y x) * Real.sqrt (g12 Ω x (y x) ^ 2 - g11 Ω x (y x) * g22 Ω x (y x)) *
          Real.sinh (2 * θ)) /
        (2 * (g12 Ω x (y x) ^ 2 + g11 Ω x (y x) * g22 Ω x (y x) * Real.sinh θ ^ 2)) := by
  rcases hlox with ⟨hdet_pos, hmer_pos, hcur_pos, _, _, h3⟩
  have hsinh := h3 rfl hqr
  set g₁₁ := g11 Ω x (y x)
  set g₁₂ := g12 Ω x (y x)
  set g₂₂ := g22 Ω x (y x)
  have hdet : 0 ≤ g₁₂ ^ 2 - g₁₁ * g₂₂ := by rw [surfaceDet_def] at hdet_pos; linarith
  have hvc_inner := inner_curve_self hΩ hy
  have hvcm_inner := inner_curve_meridian hΩ hy
  have hprod_neg : (g₁₁ + 2 * g₁₂ * y' + g₂₂ * y' ^ 2) * g₁₁ < 0 := by
    have h1 : 0 < r * g₁₁ := hmer_pos
    have h2' : 0 < q * (g₁₁ + 2 * g₁₂ * y' + g₂₂ * y' ^ 2) := by
      rw [hvc_inner] at hcur_pos; exact hcur_pos
    have hmul := mul_pos h1 h2'
    have heq : (r * g₁₁) * (q * (g₁₁ + 2 * g₁₂ * y' + g₂₂ * y' ^ 2)) =
        (q * r) * ((g₁₁ + 2 * g₁₂ * y' + g₂₂ * y' ^ 2) * g₁₁) := by ring
    rw [heq, hqr] at hmul; linarith
  have hsq : Real.sinh θ ^ 2 * (-(g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * y' + g₁₁ * g₂₂ * y' ^ 2)) =
      (g₁₁ + g₁₂ * y') ^ 2 := by
    have hsq' : |minkowski3Inner (deriv (fun t ↦ Ω ![t, y t]) x) (coordPartial 0 Ω ![x, y x])| ^ 2 =
        minkowski3Norm (deriv (fun t ↦ Ω ![t, y t]) x) ^ 2 *
          minkowski3Norm (coordPartial 0 Ω ![x, y x]) ^ 2 * Real.sinh θ ^ 2 := by
      rw [hsinh]; ring
    rw [sq_abs, sq_minkowski3Norm, sq_minkowski3Norm, hvcm_inner, hvc_inner] at hsq'
    have hsq'' : (g₁₁ + g₁₂ * y') ^ 2 =
        |g₁₁ + 2 * g₁₂ * y' + g₂₂ * y' ^ 2| * |g₁₁| * Real.sinh θ ^ 2 := hsq'
    rw [← abs_mul, abs_of_neg hprod_neg] at hsq''
    linarith [show (g₁₁ + 2 * g₁₂ * y' + g₂₂ * y' ^ 2) * g₁₁ =
      g₁₁ ^ 2 + 2 * g₁₁ * g₁₂ * y' + g₁₁ * g₂₂ * y' ^ 2 by ring]
  exact (timelike_mixed_loxodrome_eq_iff hdet hden).mp hsq

/-- **Theorem 1:**
the general differential equation of a loxodrome of causal signature `(p, q, r)` and angle `θ` on a
surface `Ω` in `E_1^3`. -/
theorem general_loxodrome_ode {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    {y : ℝ → ℝ} {y' x p q r θ : ℝ}
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) (hr : r = 1 ∨ r = -1)
    (hΩ : DifferentiableAt ℝ Ω ![x, y x]) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt Ω y x p q r θ)
    (hden : g12 Ω x (y x) ^ 2 - q * r * g11 Ω x (y x) * g22 Ω x (y x) *
      (-p * loxodromeA p q r θ ^ 2 + q * r) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      y' = generalLoxodromeRHS p q r (g11 Ω x (y x)) (g12 Ω x (y x)) (g22 Ω x (y x)) θ s := by
  set g₁₁ := g11 Ω x (y x)
  set g₁₂ := g12 Ω x (y x)
  set g₂₂ := g22 Ω x (y x)
  rcases hp with rfl | rfl
  · obtain ⟨rfl, rfl, _⟩ := hlox.2.2.2.1 rfl
    have hsc := Real.sin_sq_add_cos_sq θ
    have hco : -1 * Real.sin θ ^ 2 + 1 * 1 = Real.cos θ ^ 2 := by linarith
    have hden' : g₁₂ ^ 2 - g₁₁ * g₂₂ * Real.cos θ ^ 2 ≠ 0 := by
      rw [loxodromeA_one, hco] at hden
      simpa only [one_mul] using hden
    obtain ⟨s, hs, hy'⟩ := loxodrome_ode_eq4 hΩ hy hlox hden'
    refine ⟨s, hs, ?_⟩
    rw [hy', generalLoxodromeRHS_def, loxodromeA_one, loxodromeB_one, hco]
    simp only [one_mul, mul_one]
    rfl
  · have hch := Real.cosh_sq_sub_sinh_sq θ
    have hqr_cases : q * r = 1 ∨ q * r = -1 := by
      rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> norm_num
    rcases hqr_cases with hqr | hqr
    · have hid_den : g₁₂ ^ 2 - q * r * g₁₁ * g₂₂ * (-(-1) * Real.sinh θ ^ 2 + q * r) =
          g₁₂ ^ 2 - g₁₁ * g₂₂ * Real.cosh θ ^ 2 := by
        linear_combination -g₁₁ * g₂₂ * (Real.sinh θ ^ 2 + q * r + 1) * hqr +
          g₁₁ * g₂₂ * hch
      have hden' : g₁₂ ^ 2 - g₁₁ * g₂₂ * Real.cosh θ ^ 2 ≠ 0 := by
        rw [loxodromeA_neg_one_pos hqr, hid_den] at hden; exact hden
      obtain ⟨s, hs, hy'⟩ := loxodrome_ode_eq6_eq10 hqr hΩ hy hlox hden'
      refine ⟨s, hs, ?_⟩
      rw [hy', generalLoxodromeRHS_def, loxodromeA_neg_one_pos hqr, loxodromeB_neg_one, hid_den]
      have hid1 : -2 * (-1 : ℝ) * q * r * g₁₁ * g₁₂ * Real.sinh θ ^ 2 =
          2 * g₁₁ * g₁₂ * Real.sinh θ ^ 2 := by
        linear_combination 2 * g₁₁ * g₁₂ * Real.sinh θ ^ 2 * hqr
      have hid2 : (-1 : ℝ) * (g₁₁ * g₂₂ - g₁₂ ^ 2) = g₁₂ ^ 2 - g₁₁ * g₂₂ := by ring
      rw [hid1, hid2]
    · have hid_den : g₁₂ ^ 2 - q * r * g₁₁ * g₂₂ * (-(-1) * Real.cosh θ ^ 2 + q * r) =
          g₁₂ ^ 2 + g₁₁ * g₂₂ * Real.sinh θ ^ 2 := by
        linear_combination -g₁₁ * g₂₂ * (Real.cosh θ ^ 2 + q * r - 1) * hqr +
          g₁₁ * g₂₂ * hch
      have hden' : g₁₂ ^ 2 + g₁₁ * g₂₂ * Real.sinh θ ^ 2 ≠ 0 := by
        rw [loxodromeA_neg_one_neg hqr, hid_den] at hden; exact hden
      obtain ⟨s, hs, hy'⟩ := loxodrome_ode_eq8 hqr hΩ hy hlox hden'
      refine ⟨s, hs, ?_⟩
      rw [hy', generalLoxodromeRHS_def, loxodromeA_neg_one_neg hqr, loxodromeB_neg_one, hid_den]
      have hid1 : -2 * (-1 : ℝ) * q * r * g₁₁ * g₁₂ * Real.cosh θ ^ 2 =
          -2 * g₁₁ * g₁₂ * Real.cosh θ ^ 2 := by
        linear_combination 2 * g₁₁ * g₁₂ * Real.cosh θ ^ 2 * hqr
      have hid2 : (-1 : ℝ) * (g₁₁ * g₂₂ - g₁₂ ^ 2) = g₁₂ ^ 2 - g₁₁ * g₂₂ := by ring
      rw [hid1, hid2]

/-- Simplified form of Theorem 1 when the surface is orthogonal (`g₁₂ = 0`):
`√(p * r * g₂₂) * y' = ± √(r * g₁₁) * A / √(qr - p A²)`. -/
theorem general_loxodrome_ode_of_g12_zero {Ω : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    {y : ℝ → ℝ} {y' x p q r θ : ℝ}
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) (hr : r = 1 ∨ r = -1)
    (hΩ : DifferentiableAt ℝ Ω ![x, y x]) (hy : HasDerivAt y y' x)
    (hlox : IsLoxodromeAt Ω y x p q r θ)
    (hg12 : g12 Ω x (y x) = 0)
    (hA_den : q * r - p * loxodromeA p q r θ ^ 2 ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Real.sqrt (p * r * g22 Ω x (y x)) * y' =
        s * Real.sqrt (r * g11 Ω x (y x)) *
          (loxodromeA p q r θ / Real.sqrt (q * r - p * loxodromeA p q r θ ^ 2)) := by
  set g₁₁ := g11 Ω x (y x)
  set g₂₂ := g22 Ω x (y x)
  have hrg11 : 0 < r * g₁₁ := hlox.2.1
  have hpdet : 0 < p * (g₁₁ * g₂₂) := by
    have h := hlox.1; rw [surfaceDet_def, hg12] at h; simpa using h
  have hr2 : r ^ 2 = 1 := by rcases hr with rfl | rfl <;> norm_num
  have hprg22 : 0 < p * r * g₂₂ := by
    have hmul : (r * g₁₁) * (p * r * g₂₂) = p * (g₁₁ * g₂₂) := by
      linear_combination p * g₁₁ * g₂₂ * hr2
    exact pos_of_mul_pos_right (hmul ▸ hpdet) hrg11.le
  have hg11_ne : g₁₁ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hrg11; exact lt_irrefl 0 hrg11
  have hg22_ne : g₂₂ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hprg22; exact lt_irrefl 0 hprg22
  have hqr_ne : q * r ≠ 0 := by rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> norm_num
  have hden : g12 Ω x (y x) ^ 2 - q * r * g₁₁ * g₂₂ *
      (-p * loxodromeA p q r θ ^ 2 + q * r) ≠ 0 := by
    rw [hg12]
    have hEq : (0 : ℝ) ^ 2 - q * r * g₁₁ * g₂₂ * (-p * loxodromeA p q r θ ^ 2 + q * r) =
        -(q * r * g₁₁ * g₂₂ * (q * r - p * loxodromeA p q r θ ^ 2)) := by ring
    rw [hEq]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hqr_ne hg11_ne) hg22_ne) hA_den)
  obtain ⟨s, hs, hy'⟩ := general_loxodrome_ode hp hq hr hΩ hy hlox hden
  have hsq_rad : 0 < q * r - p * loxodromeA p q r θ ^ 2 := by
    rcases hp with rfl | rfl
    · obtain ⟨rfl, rfl, _⟩ := hlox.2.2.2.1 rfl
      rw [loxodromeA_one] at hA_den ⊢
      have hco : 1 * 1 - 1 * Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [hco] at hA_den ⊢
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hA_den)
    · rcases (show q * r = 1 ∨ q * r = -1 by
        rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> norm_num) with hqr | hqr
      · rw [loxodromeA_neg_one_pos hqr, hqr]
        have : (1 : ℝ) - -1 * Real.sinh θ ^ 2 = Real.cosh θ ^ 2 := by
          linarith [Real.cosh_sq_sub_sinh_sq θ]
        rw [this]; exact sq_pos_of_pos (Real.cosh_pos θ)
      · rw [loxodromeA_neg_one_neg hqr, hqr] at hA_den ⊢
        have : (-1 : ℝ) - -1 * Real.cosh θ ^ 2 = Real.sinh θ ^ 2 := by
          linarith [Real.cosh_sq_sub_sinh_sq θ]
        rw [this] at hA_den ⊢
        exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hA_den)
  have hBsq : loxodromeB p θ ^ 2 =
      4 * loxodromeA p q r θ ^ 2 * (q * r - p * loxodromeA p q r θ ^ 2) := by
    rcases hp with rfl | rfl
    · obtain ⟨rfl, rfl, _⟩ := hlox.2.2.2.1 rfl
      rw [loxodromeA_one, loxodromeB_one, Real.sin_two_mul]
      linear_combination 4 * Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq θ
    · rcases (show q * r = 1 ∨ q * r = -1 by
        rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> norm_num) with hqr | hqr
      · rw [loxodromeA_neg_one_pos hqr, loxodromeB_neg_one, hqr, Real.sinh_two_mul]
        linear_combination 4 * Real.sinh θ ^ 2 * Real.cosh_sq_sub_sinh_sq θ
      · rw [loxodromeA_neg_one_neg hqr, loxodromeB_neg_one, hqr, Real.sinh_two_mul]
        linear_combination -4 * Real.cosh θ ^ 2 * Real.cosh_sq_sub_sinh_sq θ
  have hy'_sq : (Real.sqrt (p * r * g₂₂) * y') ^ 2 =
      (Real.sqrt (r * g₁₁) *
        (loxodromeA p q r θ / Real.sqrt (q * r - p * loxodromeA p q r θ ^ 2))) ^ 2 := by
    rw [hy', generalLoxodromeRHS_def, hg12]
    have hqr2 : (q * r) ^ 2 = 1 := by
      rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> norm_num
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hdet_simp : p * (g₁₁ * g₂₂ - 0 ^ 2) = p * (g₁₁ * g₂₂) := by ring
    rw [hdet_simp]
    rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt hprg22.le, Real.sq_sqrt hrg11.le,
      Real.sq_sqrt hsq_rad.le]
    have hnum_simp :
        (-2 * p * q * r * g₁₁ * 0 * loxodromeA p q r θ ^ 2 +
            s * g₁₁ * Real.sqrt (p * (g₁₁ * g₂₂)) * loxodromeB p θ) ^ 2 =
          s ^ 2 * g₁₁ ^ 2 * (p * (g₁₁ * g₂₂)) * loxodromeB p θ ^ 2 := by
      have hsq1 : Real.sqrt (p * (g₁₁ * g₂₂)) ^ 2 = p * (g₁₁ * g₂₂) := Real.sq_sqrt hpdet.le
      calc (-2 * p * q * r * g₁₁ * 0 * loxodromeA p q r θ ^ 2 +
              s * g₁₁ * Real.sqrt (p * (g₁₁ * g₂₂)) * loxodromeB p θ) ^ 2
          = s ^ 2 * g₁₁ ^ 2 * Real.sqrt (p * (g₁₁ * g₂₂)) ^ 2 * loxodromeB p θ ^ 2 := by ring
        _ = s ^ 2 * g₁₁ ^ 2 * (p * (g₁₁ * g₂₂)) * loxodromeB p θ ^ 2 := by rw [hsq1]
    have hden_simp :
        (2 * (0 ^ 2 - q * r * g₁₁ * g₂₂ * (-p * loxodromeA p q r θ ^ 2 + q * r))) ^ 2 =
          4 * (q * r) ^ 2 * g₁₁ ^ 2 * g₂₂ ^ 2 * (q * r - p * loxodromeA p q r θ ^ 2) ^ 2 := by
      ring
    rw [hnum_simp, hden_simp, hBsq, hs2, hqr2]
    rcases hp with rfl | rfl <;> field_simp [hg11_ne, hg22_ne, hA_den]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy'_sq with hpos | hneg
  · exact ⟨1, Or.inl rfl, by simpa using hpos⟩
  · exact ⟨-1, Or.inr rfl, by simpa using hneg⟩

end GeneralLoxodromes

end Papers.arxiv_2111_11147

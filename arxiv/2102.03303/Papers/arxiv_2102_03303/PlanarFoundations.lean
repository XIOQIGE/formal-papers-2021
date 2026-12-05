module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Yu. Uteshev and Elizaveta A. Semenova,
   "Length of a Full Steiner Tree as a Function of Terminal Coordinates", arXiv:2102.03303 (v1),
   https://arxiv.org/abs/2102.03303 (2021). Original paper copyright (c) 2021 Alexei Yu. Uteshev
   and Elizaveta A. Semenova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import PaperLib.Geometry.Euclidean.VisibilityReflection

import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Sphere.Ptolemy

/-!
# Planar–Complex Isometric Bridge, Roots of Unity, Ptolemy's Theorem, and Torricelli Geometry

This module establishes the planar Euclidean and complex-analytic foundations for expressing full
Steiner tree lengths and Steiner point coordinates in terms of Cartesian terminal coordinates:

1. **Plane–complex isometric and clockwise-angle bridge**: the Cartesian coordinate constructor
   `planarCoord`, the $\mathbb{R}$-linear isometry equivalence `planarToComplex` (bridging to the
   canonical `EuclideanGeometry.planarComplexEquiv`) between `EuclideanSpace ℝ (Fin 2)` and `ℂ`,
   and the clockwise oriented angle `clockwiseAngle` between planar vectors together with its
   unit-vector complex conjugate product characterization.
2. **Sixth and third roots of unity**: the explicit trigonometric families `sixthRoot` and
   `thirdRoot`, their exact radical evaluations, unit-norm and cyclotomic power identities,
   modular addition law, and mutual sign relations.
3. **Ptolemy's inequality and Ptolemy's theorem**: the planar Ptolemy inequality
   `planar_mul_dist_le_mul_dist_add_mul_dist` (specializing `mul_dist_le_mul_dist_add_mul_dist`
   with cyclic opposite-side order), convex planar quadrilaterals `IsConvexPlanarQuad`, and the
   biconditional characterization `cospherical_iff_ptolemy` of concyclicity via diagonal and
   opposite-side products.
4. **Torricelli–Simpson $3$-terminal construction, complex Steiner point formula, and Melzak
   $4$-terminal identities**: the equilateral auxiliary point `torricelliAuxPoint` and its complex
   counterpart `torricelliAuxComplex`, the van Schooten identity on the circumcircle, the closed
   complex radical formula `steinerPointComplex` / `steinerPointPlanar` with complete geometric
   verification ($120^\circ$ angles, segment intersection, length formula, and global
   Fermat–Torricelli optimality), and the four-terminal complex norm identities.

## Main declarations

* `Papers.«arxiv-2102.03303».planarCoord`: Cartesian pair `(x, y)` in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.«arxiv-2102.03303».planarToComplex`: $\mathbb{R}$-linear isometric equivalence
  `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` (aliasing `EuclideanGeometry.planarComplexEquiv`).
* `Papers.«arxiv-2102.03303».clockwiseAngle`: oriented angle from `u` to `v` counted clockwise.
* `Papers.«arxiv-2102.03303».sixthRoot`, `Papers.«arxiv-2102.03303».thirdRoot`: $6$th and $3$rd
  roots of unity.
* `Papers.«arxiv-2102.03303».planar_mul_dist_le_mul_dist_add_mul_dist`: Ptolemy's inequality in
  `EuclideanSpace ℝ (Fin 2)` with cyclically ordered opposite sides.
* `Papers.«arxiv-2102.03303».IsConvexPlanarQuad`,
  `Papers.«arxiv-2102.03303».cospherical_iff_ptolemy`: biconditional Ptolemy theorem for convex
  planar quadrilaterals.
* `Papers.«arxiv-2102.03303».torricelliAuxPoint`,
  `Papers.«arxiv-2102.03303».torricelliAuxComplex`: equilateral Torricelli–Simpson auxiliary
  vertex.
* `Papers.«arxiv-2102.03303».steinerPointComplex`,
  `Papers.«arxiv-2102.03303».steinerPointPlanar`: closed complex formula for the Steiner
  (Fermat–Torricelli) point of a counterclockwise triangle with angles strictly less than
  $2\pi / 3$, together with concyclicity, $2\pi / 3$ angle equalities, exact total length
  `‖z₃ + thirdRoot 2 * z₁ + thirdRoot 1 * z₂‖`, and global optimality.

## Source correspondence

* Section 1 (`\label{Roots_6}`, `\label{Roots_3}`): `planarCoord`, `planarToComplex`,
  `clockwiseAngle`, `sixthRoot`, `thirdRoot`, and their algebraic relations.
* Section 1 (`\label{ThPtolemy}`): `planar_mul_dist_le_mul_dist_add_mul_dist`, `IsConvexPlanarQuad`,
  `cospherical_iff_ptolemy`.
* Section 2 (`\label{SHints}`, `\label{Q1}`, `\label{Length3}`, `\label{Ex0}`, `\label{St41}`,
  `\label{Ex1}`): `torricelliAuxPoint`, `torricelliAuxComplex`,
  `dist_torricelliAuxPoint_eq_add_dist`, three- and four-terminal complex length identities, and
  concrete terminal evaluations.
* Section 6, item 1 (complex Steiner point formula): `steinerPointComplex`, `steinerPointPlanar`,
  and their full geometric and variational properties.

## Formalization Notes

* In Section 6, item 1 of `arXiv:2102.03303v1` (p. 19), when rationalizing
  `(454 + 250√3 + i(262 + 150√3)) / (112 + 60√3)` for the three-terminal configuration
  `P₁ = (4, 4)`, `P₂ = (2, 1)`, `P₃ = (7, 1)`, the intermediate rationalized denominator is
  printed as `1703` rather than `218` (`(56² - 3 · 30²) / 2 = 218`), whereas both the unsimplified
  quotient and the numerical approximation `4.108004 + 2.416637 i` correspond to denominator `218`;
  see `steinerPointComplex_example_three_terminals` and
  `steinerPointComplex_example_three_terminals_ne_printed_denom`.
-/

@[expose] public section

open scoped EuclideanGeometry RealInnerProductSpace
open EuclideanGeometry

namespace Papers.arxiv_2102_03303

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Section 1: Plane–Complex Isometric and Clockwise-Angle Bridge -/

/-- Cartesian coordinate constructor mapping `(x, y)` to `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCoord (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Explicit unfolding formula for `planarCoord`. -/
theorem planarCoord_def (x y : ℝ) : planarCoord x y = WithLp.toLp 2 ![x, y] := rfl

@[simp, grind =] theorem planarCoord_zero (x y : ℝ) : planarCoord x y 0 = x := rfl

@[simp, grind =] theorem planarCoord_one (x y : ℝ) : planarCoord x y 1 = y := rfl

@[simp, grind =]
theorem planarCoord_eta (p : EuclideanSpace ℝ (Fin 2)) : planarCoord (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

/-- Euclidean norm of `planarCoord x y` in terms of its Cartesian coordinates. -/
theorem norm_planarCoord (x y : ℝ) : ‖planarCoord x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, sq]

/-- Euclidean distance between `planarCoord x₁ y₁` and `planarCoord x₂ y₂`. -/
theorem dist_planarCoord (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planarCoord x₁ y₁) (planarCoord x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Canonical $\mathbb{R}$-linear isometric equivalence identifying `EuclideanSpace ℝ (Fin 2)`
with `ℂ` via `p ↦ (p 0 : ℂ) + Complex.I * (p 1 : ℂ)`, reusing
`EuclideanGeometry.planarComplexEquiv`. -/
noncomputable def planarToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  EuclideanGeometry.planarComplexEquiv

/-- Explicit coordinate formula for `planarToComplex`. -/
theorem planarToComplex_def (p : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex p = (p 0 : ℂ) + Complex.I * (p 1 : ℂ) := by
  rw [planarToComplex, EuclideanGeometry.planarComplexEquiv_apply]; ring

/-- Evaluation of `planarToComplex` in terms of coordinates `(p 0, p 1)`. -/
@[grind =]
theorem planarToComplex_apply (p : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex p = (p 0 : ℂ) + Complex.I * (p 1 : ℂ) :=
  planarToComplex_def p

@[simp, grind =]
theorem planarToComplex_re (p : EuclideanSpace ℝ (Fin 2)) : (planarToComplex p).re = p 0 := by
  simp [planarToComplex_def]

@[simp, grind =]
theorem planarToComplex_im (p : EuclideanSpace ℝ (Fin 2)) : (planarToComplex p).im = p 1 := by
  simp [planarToComplex_def]

@[simp, grind =]
theorem planarToComplex_planarCoord (x y : ℝ) :
    planarToComplex (planarCoord x y) = (x : ℂ) + Complex.I * (y : ℂ) := by
  simp [planarToComplex_def]

@[simp, grind =]
theorem planarToComplex_symm_apply_zero (z : ℂ) : planarToComplex.symm z 0 = z.re := by
  rw [planarToComplex, EuclideanGeometry.planarComplexEquiv_symm_apply]; rfl

@[simp, grind =]
theorem planarToComplex_symm_apply_one (z : ℂ) : planarToComplex.symm z 1 = z.im := by
  rw [planarToComplex, EuclideanGeometry.planarComplexEquiv_symm_apply]; rfl

/-- `planarToComplex` preserves Euclidean distances. -/
theorem dist_planarToComplex (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (planarToComplex p) (planarToComplex q) = dist p q :=
  planarToComplex.dist_map p q

/-- `planarToComplex` preserves Euclidean norms. -/
theorem norm_planarToComplex (p : EuclideanSpace ℝ (Fin 2)) : ‖planarToComplex p‖ = ‖p‖ :=
  planarToComplex.norm_map p

/-- Real inner product in `EuclideanSpace ℝ (Fin 2)` equals the real part of the complex Hermitian
product `planarToComplex p * conj (planarToComplex q)`. -/
theorem inner_eq_re_mul_conj_planarToComplex (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫ = (planarToComplex p * starRingEnd ℂ (planarToComplex q)).re := by
  rw [← planarToComplex.inner_map_map p q, Complex.inner]; simp [mul_comm]

/-- Oriented angle in `Real.Angle` from `u` to `v` counted clockwise, defined as the standard
counterclockwise angle from `planarToComplex v` to `planarToComplex u` in `ℂ`. -/
noncomputable def clockwiseAngle (u v : EuclideanSpace ℝ (Fin 2)) : Real.Angle :=
  Complex.orientation.oangle (planarToComplex v) (planarToComplex u)

/-- Explicit unfolding of `clockwiseAngle`. -/
theorem clockwiseAngle_def (u v : EuclideanSpace ℝ (Fin 2)) :
    clockwiseAngle u v = Complex.orientation.oangle (planarToComplex v) (planarToComplex u) := rfl

@[simp, grind =]
theorem clockwiseAngle_self (u : EuclideanSpace ℝ (Fin 2)) : clockwiseAngle u u = 0 :=
  Complex.orientation.oangle_self _

/-- Reversing the order of two vectors negates their clockwise angle. -/
theorem clockwiseAngle_rev (u v : EuclideanSpace ℝ (Fin 2)) :
    clockwiseAngle v u = -clockwiseAngle u v :=
  Complex.orientation.oangle_rev _ _

/-- Additivity (Chasles relation) for clockwise angles between nonzero planar vectors. -/
theorem clockwiseAngle_add {u v w : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    clockwiseAngle u v + clockwiseAngle v w = clockwiseAngle u w := by
  rw [clockwiseAngle_def, clockwiseAngle_def, clockwiseAngle_def, add_comm]
  exact Complex.orientation.oangle_add (planarToComplex.map_ne_zero_iff.mpr hw)
    (planarToComplex.map_ne_zero_iff.mpr hv) (planarToComplex.map_ne_zero_iff.mpr hu)

/-- Negating the first vector shifts `clockwiseAngle` by `π` in `Real.Angle`. -/
theorem clockwiseAngle_neg_left {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0) :
    clockwiseAngle (-u) v = clockwiseAngle u v + Real.pi := by
  rw [clockwiseAngle_def, clockwiseAngle_def, map_neg]
  exact Complex.orientation.oangle_neg_right (planarToComplex.map_ne_zero_iff.mpr hv)
    (planarToComplex.map_ne_zero_iff.mpr hu)

/-- Negating the second vector shifts `clockwiseAngle` by `π` in `Real.Angle`. -/
theorem clockwiseAngle_neg_right {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0) :
    clockwiseAngle u (-v) = clockwiseAngle u v + Real.pi := by
  rw [clockwiseAngle_def, clockwiseAngle_def, map_neg]
  exact Complex.orientation.oangle_neg_left (planarToComplex.map_ne_zero_iff.mpr hv)
    (planarToComplex.map_ne_zero_iff.mpr hu)

@[simp]
theorem clockwiseAngle_smul_left_of_pos {u v : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) :
    clockwiseAngle (r • u) v = clockwiseAngle u v := by
  rw [clockwiseAngle_def, clockwiseAngle_def, map_smul]
  exact Complex.orientation.oangle_smul_right_of_pos _ _ hr

@[simp]
theorem clockwiseAngle_smul_right_of_pos {u v : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) :
    clockwiseAngle u (r • v) = clockwiseAngle u v := by
  rw [clockwiseAngle_def, clockwiseAngle_def, map_smul]
  exact Complex.orientation.oangle_smul_left_of_pos _ _ hr

/-- For unit vectors `u, v`, the unit-circle exponential of `clockwiseAngle u v` equals
`planarToComplex u * conj (planarToComplex v)`. -/
theorem toCircle_clockwiseAngle {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ((clockwiseAngle u v).toCircle : ℂ) =
      planarToComplex u * starRingEnd ℂ (planarToComplex v) := by
  rw [clockwiseAngle_def, Complex.oangle, Real.Angle.toCircle_coe, Circle.coe_exp,
    mul_comm (starRingEnd ℂ (planarToComplex v))]
  set w : ℂ := planarToComplex u * starRingEnd ℂ (planarToComplex v)
  have hw : ‖w‖ = 1 := by simp [w, hu, hv]
  have hexp := Complex.norm_mul_exp_arg_mul_I w
  rwa [hw, Complex.ofReal_one, one_mul] at hexp

/-- For unit vectors `u, v` and any real angle `β`, `clockwiseAngle u v = (β : Real.Angle)` holds
if and only if `planarToComplex u * conj (planarToComplex v) = cos β + I * sin β`. -/
theorem planarToComplex_mul_conj_eq_exp_clockwiseAngle {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (β : ℝ) :
    clockwiseAngle u v = (β : Real.Angle) ↔
      planarToComplex u * starRingEnd ℂ (planarToComplex v) =
        Real.cos β + Complex.I * Real.sin β := by
  rw [← toCircle_clockwiseAngle hu hv]
  have hβ : (((β : Real.Angle).toCircle : Circle) : ℂ) = Real.cos β + Complex.I * Real.sin β := by
    rw [Real.Angle.toCircle_coe, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]; ring
  rw [← hβ]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  simpa only [Real.Angle.arg_toCircle] using congr_arg (fun z : ℂ ↦ (Complex.arg z : Real.Angle)) h

/-! ### Section 2: Sixth and Third Roots of Unity -/

/-- The $6$th roots of unity $\upsilon_k = \cos(\pi k / 3) + i \sin(\pi k / 3)$
for $k \in \mathrm{Fin}\,6$. -/
noncomputable def sixthRoot (k : Fin 6) : ℂ :=
  Real.cos (Real.pi * (k : ℝ) / 3) + Complex.I * Real.sin (Real.pi * (k : ℝ) / 3)

/-- Explicit trigonometric formula for `sixthRoot`. -/
theorem sixthRoot_def (k : Fin 6) :
    sixthRoot k =
      Real.cos (Real.pi * (k : ℝ) / 3) + Complex.I * Real.sin (Real.pi * (k : ℝ) / 3) := rfl

/-- Exponential representation `sixthRoot k = exp((π k / 3) I)`. -/
theorem sixthRoot_eq_exp (k : Fin 6) :
    sixthRoot k = Complex.exp ((Real.pi * (k : ℝ) / 3 : ℝ) * Complex.I) := by
  rw [sixthRoot_def, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

@[simp, grind =] theorem sixthRoot_zero : sixthRoot 0 = 1 := by simp [sixthRoot_def]

@[simp, grind =]
theorem sixthRoot_one : sixthRoot 1 = 1 / 2 + Complex.I * (Real.sqrt 3 / 2) := by
  rw [sixthRoot_def]
  simp only [Fin.val_one, Nat.cast_one, mul_one, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

@[simp, grind =]
theorem sixthRoot_two : sixthRoot 2 = -1 / 2 + Complex.I * (Real.sqrt 3 / 2) := by
  rw [sixthRoot_def]
  have h : Real.pi * ((2 : Fin 6) : ℝ) / 3 = Real.pi - Real.pi / 3 := by
    simp only [Fin.val_two, Nat.cast_ofNat]; ring
  rw [h, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

@[simp, grind =]
theorem sixthRoot_three : sixthRoot 3 = -1 := by
  rw [sixthRoot_def]
  have h : Real.pi * ((3 : Fin 6) : ℝ) / 3 = Real.pi := by
    change Real.pi * (3 : ℝ) / 3 = Real.pi; ring
  rw [h, Real.cos_pi, Real.sin_pi]; simp

@[simp, grind =]
theorem sixthRoot_four : sixthRoot 4 = -1 / 2 - Complex.I * (Real.sqrt 3 / 2) := by
  rw [sixthRoot_def]
  have h : Real.pi * ((4 : Fin 6) : ℝ) / 3 = Real.pi / 3 + Real.pi := by
    change Real.pi * (4 : ℝ) / 3 = Real.pi / 3 + Real.pi; ring
  rw [h, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

@[simp, grind =]
theorem sixthRoot_five : sixthRoot 5 = 1 / 2 - Complex.I * (Real.sqrt 3 / 2) := by
  rw [sixthRoot_def]
  have h : Real.pi * ((5 : Fin 6) : ℝ) / 3 = 2 * Real.pi - Real.pi / 3 := by
    change Real.pi * (5 : ℝ) / 3 = 2 * Real.pi - Real.pi / 3; ring
  rw [h, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

/-- Every `sixthRoot k` lies on the complex unit circle. -/
@[simp, grind =]
theorem norm_sixthRoot (k : Fin 6) : ‖sixthRoot k‖ = 1 := by
  rw [sixthRoot_eq_exp]; exact Complex.norm_exp_ofReal_mul_I _

/-- Every `sixthRoot k` satisfies `(sixthRoot k) ^ 6 = 1`. -/
@[simp, grind =]
theorem sixthRoot_pow_six (k : Fin 6) : sixthRoot k ^ 6 = 1 := by
  rw [sixthRoot_eq_exp, ← Complex.exp_nat_mul]
  have h : ((6 : ℕ) : ℂ) * (((Real.pi * (k : ℝ) / 3 : ℝ) : ℂ) * Complex.I) =
      (k : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h]; exact Complex.exp_nat_mul_two_pi_mul_I k

/-- The family `sixthRoot : Fin 6 → ℂ` is injective. -/
theorem sixthRoot_injective : Function.Injective sixthRoot := by
  intro j k h
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hre := congr_arg Complex.re h
  have him := congr_arg Complex.im h
  fin_cases j <;> fin_cases k <;> simp at hre him ⊢ <;> linarith

/-- The real part of `sixthRoot k` belongs to `{1, -1, 1/2, -1/2}`. -/
theorem sixthRoot_re_mem (k : Fin 6) :
    (sixthRoot k).re ∈ ({1, -1, (1 : ℝ) / 2, -(1 : ℝ) / 2} : Set ℝ) := by
  fin_cases k <;> simp [neg_div]

/-- The imaginary part of `sixthRoot k` belongs to `{0, √3 / 2, -√3 / 2}`. -/
theorem sixthRoot_im_mem (k : Fin 6) :
    (sixthRoot k).im ∈ ({0, Real.sqrt 3 / 2, -Real.sqrt 3 / 2} : Set ℝ) := by
  fin_cases k <;> simp [neg_div]

/-- The real and imaginary parts of `sixthRoot k` satisfy `re² + im² = 1`. -/
theorem sixthRoot_re_sq_add_im_sq (k : Fin 6) :
    (sixthRoot k).re ^ 2 + (sixthRoot k).im ^ 2 = 1 := by
  have h := norm_sixthRoot k
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply] at h
  linear_combination h

/-- Modular index addition in `Fin 6` corresponds to multiplication of $6$th roots of unity. -/
theorem sixthRoot_add_mod (j k : Fin 6) : sixthRoot (j + k) = sixthRoot j * sixthRoot k := by
  rw [sixthRoot_eq_exp, sixthRoot_eq_exp, sixthRoot_eq_exp, ← Complex.exp_add]
  by_cases hlt : (j : ℕ) + (k : ℕ) < 6
  · have hval : ((j + k : Fin 6) : ℕ) = (j : ℕ) + (k : ℕ) := by
      rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
    congr 1; rw [hval]; push_cast; ring
  · have hval : ((j + k : Fin 6) : ℕ) + 6 = (j : ℕ) + (k : ℕ) := by rw [Fin.val_add]; omega
    have hexp : (((Real.pi * (j : ℝ) / 3 : ℝ) : ℂ) * Complex.I +
        ((Real.pi * (k : ℝ) / 3 : ℝ) : ℂ) * Complex.I) =
        ((Real.pi * ((j + k : Fin 6) : ℝ) / 3 : ℝ) : ℂ) * Complex.I +
          2 * Real.pi * Complex.I := by
      have hcast : ((j : ℂ) + (k : ℂ)) = ((j + k : Fin 6) : ℂ) + 6 := by exact_mod_cast hval.symm
      push_cast; linear_combination (Real.pi * Complex.I / 3) * hcast
    rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

@[simp, grind =]
theorem sixthRoot_neg (k : Fin 6) : sixthRoot (-k) = starRingEnd ℂ (sixthRoot k) := by
  have hmul : sixthRoot (-k) * sixthRoot k = 1 := by
    rw [← sixthRoot_add_mod, neg_add_cancel, sixthRoot_zero]
  have hconj : starRingEnd ℂ (sixthRoot k) * sixthRoot k = 1 := by
    rw [mul_comm, Complex.mul_conj', norm_sixthRoot, Complex.ofReal_one, one_pow]
  exact mul_right_cancel₀ (by have := norm_sixthRoot k; aesop) (hmul.trans hconj.symm)

/-- Modular index subtraction corresponds to multiplying by the conjugate root. -/
theorem sixthRoot_sub_mod (j k : Fin 6) :
    sixthRoot (j - k) = sixthRoot j * starRingEnd ℂ (sixthRoot k) := by
  rw [sub_eq_add_neg, sixthRoot_add_mod, sixthRoot_neg]

/-- The $3$rd roots of unity $\varepsilon_m = \cos(2\pi m / 3) + i \sin(2\pi m / 3)$ for
$m \in \mathrm{Fin}\,3$. -/
noncomputable def thirdRoot (m : Fin 3) : ℂ :=
  Real.cos (2 * Real.pi * (m : ℝ) / 3) + Complex.I * Real.sin (2 * Real.pi * (m : ℝ) / 3)

/-- Explicit trigonometric formula for `thirdRoot`. -/
theorem thirdRoot_def (m : Fin 3) :
    thirdRoot m =
      Real.cos (2 * Real.pi * (m : ℝ) / 3) + Complex.I * Real.sin (2 * Real.pi * (m : ℝ) / 3) :=
  rfl

/-- Each `thirdRoot m` equals `sixthRoot ⟨2 * m, _⟩`. -/
theorem thirdRoot_eq_sixthRoot (m : Fin 3) :
    thirdRoot m = sixthRoot ⟨2 * m.val, by omega⟩ := by
  rw [thirdRoot_def, sixthRoot_def]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring_nf

@[simp, grind =] theorem thirdRoot_zero : thirdRoot 0 = 1 := by
  rw [thirdRoot_eq_sixthRoot]; exact sixthRoot_zero

@[simp, grind =]
theorem thirdRoot_one : thirdRoot 1 = -1 / 2 + Complex.I * (Real.sqrt 3 / 2) := by
  rw [thirdRoot_eq_sixthRoot]; exact sixthRoot_two

@[simp, grind =]
theorem thirdRoot_two : thirdRoot 2 = -1 / 2 - Complex.I * (Real.sqrt 3 / 2) := by
  rw [thirdRoot_eq_sixthRoot]; exact sixthRoot_four

@[simp, grind =]
theorem norm_thirdRoot (m : Fin 3) : ‖thirdRoot m‖ = 1 := by
  rw [thirdRoot_eq_sixthRoot, norm_sixthRoot]

@[simp, grind =]
theorem thirdRoot_pow_three (m : Fin 3) : thirdRoot m ^ 3 = 1 := by
  rw [thirdRoot_eq_sixthRoot, sixthRoot_eq_exp, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (((Real.pi * ((2 * m.val : ℕ) : ℝ) / 3 : ℝ) : ℂ) * Complex.I) =
      (m.val : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h]; exact Complex.exp_nat_mul_two_pi_mul_I m.val

/-- The sum of the three cube roots of unity vanishes: `ε₀ + ε₁ + ε₂ = 0`. -/
theorem sum_thirdRoot_eq_zero : thirdRoot 0 + thirdRoot 1 + thirdRoot 2 = 0 := by
  simp only [thirdRoot_zero, thirdRoot_one, thirdRoot_two]; ring

/-- Sign relation `υ₀ = -υ₃`. -/
theorem sixthRoot_zero_eq_neg_sixthRoot_three : sixthRoot 0 = -sixthRoot 3 := by simp

/-- Sign relation `υ₁ = -υ₄`. -/
theorem sixthRoot_one_eq_neg_sixthRoot_four : sixthRoot 1 = -sixthRoot 4 := by
  simp only [sixthRoot_one, sixthRoot_four]; ring

/-- Sign relation `υ₁ = -ε₂`. -/
theorem sixthRoot_one_eq_neg_thirdRoot_two : sixthRoot 1 = -thirdRoot 2 := by
  simp only [sixthRoot_one, thirdRoot_two]; ring

/-- Sign relation `υ₂ = -υ₅`. -/
theorem sixthRoot_two_eq_neg_sixthRoot_five : sixthRoot 2 = -sixthRoot 5 := by
  simp only [sixthRoot_two, sixthRoot_five]; ring

/-- Equality `υ₂ = ε₁`. -/
theorem sixthRoot_two_eq_thirdRoot_one : sixthRoot 2 = thirdRoot 1 := by
  simp only [sixthRoot_two, thirdRoot_one]

/-- Product identity `ε₁ * ε₂ = 1`. -/
theorem thirdRoot_one_mul_thirdRoot_two : thirdRoot 1 * thirdRoot 2 = 1 := by
  rw [thirdRoot_eq_sixthRoot, thirdRoot_eq_sixthRoot]
  change sixthRoot 2 * sixthRoot 4 = 1
  rw [← sixthRoot_add_mod]; exact sixthRoot_zero

/-! ### Section 3: Ptolemy's Inequality and Ptolemy's Theorem -/

/-- **Ptolemy's inequality** in `EuclideanSpace ℝ (Fin 2)` with opposite-side distances ordered
cyclically (`dist d a`): `dist a c * dist b d ≤ dist a b * dist c d + dist b c * dist d a`. -/
theorem planar_mul_dist_le_mul_dist_add_mul_dist (a b c d : EuclideanSpace ℝ (Fin 2)) :
    dist a c * dist b d ≤ dist a b * dist c d + dist b c * dist d a := by
  rw [← dist_planarToComplex a c, ← dist_planarToComplex b d, ← dist_planarToComplex a b,
    ← dist_planarToComplex c d, ← dist_planarToComplex b c, ← dist_planarToComplex d a]
  simp only [dist_eq_norm]
  set za := planarToComplex a; set zb := planarToComplex b
  set zc := planarToComplex c; set zd := planarToComplex d
  have hid : (za - zc) * (zb - zd) = (za - zb) * (zc - zd) + (zb - zc) * (za - zd) := by ring
  calc
    ‖za - zc‖ * ‖zb - zd‖ = ‖(za - zc) * (zb - zd)‖ := (norm_mul _ _).symm
    _ = ‖(za - zb) * (zc - zd) + (zb - zc) * (za - zd)‖ := by rw [hid]
    _ ≤ ‖(za - zb) * (zc - zd)‖ + ‖(zb - zc) * (za - zd)‖ := norm_add_le _ _
    _ = ‖za - zb‖ * ‖zc - zd‖ + ‖zb - zc‖ * ‖zd - za‖ := by
      rw [norm_mul, norm_mul, norm_sub_rev za zd]

/-- A planar quadrilateral `(a, b, c, d)` in `EuclideanSpace ℝ (Fin 2)` is strictly convex when
`a, b, c` are non-collinear and the open diagonals `ac` and `bd` intersect strictly at a common
point `p`. -/
def IsConvexPlanarQuad (a b c d : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ∃ p, Sbtw ℝ a p c ∧ Sbtw ℝ b p d

/-- Explicit unfolding of `IsConvexPlanarQuad`. -/
theorem isConvexPlanarQuad_def (a b c d : EuclideanSpace ℝ (Fin 2)) :
    IsConvexPlanarQuad a b c d ↔
      ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∃ p, Sbtw ℝ a p c ∧ Sbtw ℝ b p d := Iff.rfl

@[simp, grind =]
theorem isConvexPlanarQuad_iff (a b c d : EuclideanSpace ℝ (Fin 2)) :
    IsConvexPlanarQuad a b c d ↔
      ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∃ p, Sbtw ℝ a p c ∧ Sbtw ℝ b p d := Iff.rfl

private noncomputable local instance : Module.Oriented ℝ ℂ (Fin 2) := ⟨Complex.orientation⟩

private lemma not_collinear_abd_of_isConvexPlanarQuad {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hq : IsConvexPlanarQuad a b c d) :
    ¬ Collinear ℝ ({a, b, d} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rcases hq with ⟨hnotcol, p, hapc, hbpd⟩
  intro hcol; apply hnotcol
  have ha_mem_bd : a ∈ line[ℝ, b, d] :=
    hcol.mem_affineSpan_of_mem_of_ne
      (Set.mem_insert_of_mem a (Set.mem_insert b _))
      (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton d)))
      (Set.mem_insert a _) hbpd.left_ne_right
  have hc_mem_bd : c ∈ line[ℝ, b, d] :=
    (affineSpan_pair_le_of_mem_of_mem ha_mem_bd hbpd.wbtw.mem_affineSpan) hapc.right_mem_affineSpan
  refine (collinear_insert_insert_of_mem_affineSpan_pair ha_mem_bd hc_mem_bd).subset ?_
  intro x hx; rcases hx with rfl | rfl | rfl <;> simp

private lemma eq_pos_real_mul_of_norm_add_eq {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hnorm : ‖w₁ + w₂‖ = ‖w₁‖ + ‖w₂‖) :
    ∃ r : ℝ, 0 < r ∧ w₁ = (r : ℂ) * w₂ := by
  set q : ℂ := w₁ / w₂
  have hq_ne : q ≠ 0 := div_ne_zero hw₁ hw₂
  have hw₁_eq : w₁ = q * w₂ := (div_mul_cancel₀ w₁ hw₂).symm
  have hsum : w₁ + w₂ = (q + 1) * w₂ := by rw [hw₁_eq]; ring
  have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂
  have hq_norm : ‖q + 1‖ = ‖q‖ + 1 := by
    rw [hsum, hw₁_eq, norm_mul, norm_mul] at hnorm; nlinarith
  have hsq : ‖q + 1‖ ^ 2 = (‖q‖ + 1) ^ 2 := by rw [hq_norm]
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  have hq_sq : q.re * q.re + q.im * q.im = ‖q‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hsq
  have hre : q.re = ‖q‖ := by nlinarith
  have him_sq : q.im * q.im = 0 := by nlinarith
  have him : q.im = 0 := mul_self_eq_zero.mp him_sq
  refine ⟨‖q‖, norm_pos_iff.mpr hq_ne, ?_⟩
  rw [hw₁_eq]; congr 1
  apply Complex.ext
  · simpa using hre
  · simpa using him

/-- **Ptolemy's theorem** for convex planar quadrilaterals: four points `a, b, c, d` forming a
convex planar quadrilateral are cospherical (concyclic) if and only if the product of the lengths
of the diagonals equals the sum of the products of the lengths of opposite sides. -/
theorem cospherical_iff_ptolemy {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hq : IsConvexPlanarQuad a b c d) :
    Cospherical ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      dist a c * dist b d = dist a b * dist c d + dist b c * dist d a := by
  constructor
  · intro hcosph
    rcases hq with ⟨_, p, hapc, hbpd⟩
    exact (mul_dist_add_mul_dist_eq_mul_dist_of_cospherical hcosph
      hapc.angle₁₂₃_eq_pi hbpd.angle₁₂₃_eq_pi).symm
  · intro hptol
    have hnotcol_abd : ¬ Collinear ℝ ({a, b, d} : Set (EuclideanSpace ℝ (Fin 2))) :=
      not_collinear_abd_of_isConvexPlanarQuad hq
    have hnotcol_cbd : ¬ Collinear ℝ ({c, b, d} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rcases hq with ⟨hnotcol_abc, p, hapc, hbpd⟩
      have hperm1 : ({c, b, a} : Set (EuclideanSpace ℝ (Fin 2))) = {a, b, c} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact not_collinear_abd_of_isConvexPlanarQuad ⟨hperm1 ▸ hnotcol_abc, p, hapc.symm, hbpd⟩
    have hab : a ≠ b := ne₁₂_of_not_collinear hq.1
    have hbc : b ≠ c := ne₂₃_of_not_collinear hq.1
    have hac : a ≠ c := ne₁₃_of_not_collinear hq.1
    have had : a ≠ d := ne₁₃_of_not_collinear hnotcol_abd
    have hcd : c ≠ d := ne₁₃_of_not_collinear hnotcol_cbd
    set za := planarToComplex a; set zb := planarToComplex b
    set zc := planarToComplex c; set zd := planarToComplex d
    have hza_zb : za - zb ≠ 0 := sub_ne_zero.mpr (planarToComplex.injective.ne hab)
    have hzb_zc : zb - zc ≠ 0 := sub_ne_zero.mpr (planarToComplex.injective.ne hbc)
    have hzc_zd : zc - zd ≠ 0 := sub_ne_zero.mpr (planarToComplex.injective.ne hcd)
    have hza_zd : za - zd ≠ 0 := sub_ne_zero.mpr (planarToComplex.injective.ne had)
    have hza_zc : za - zc ≠ 0 := sub_ne_zero.mpr (planarToComplex.injective.ne hac)
    set w₁ : ℂ := (za - zb) * (zc - zd)
    set w₂ : ℂ := (zb - zc) * (za - zd)
    have hw_sum : w₁ + w₂ = (za - zc) * (zb - zd) := by dsimp [w₁, w₂]; ring
    have hw_norm : ‖w₁ + w₂‖ = ‖w₁‖ + ‖w₂‖ := by
      have hp : dist za zc * dist zb zd = dist za zb * dist zc zd + dist zb zc * dist zd za := by
        simpa only [← dist_planarToComplex] using hptol
      simp only [dist_eq_norm] at hp
      rw [hw_sum, norm_mul]
      dsimp only [w₁, w₂]
      rw [norm_mul, norm_mul, norm_sub_rev za zd]
      exact hp
    obtain ⟨r, hr_pos, hr_eq⟩ :=
      eq_pos_real_mul_of_norm_add_eq (mul_ne_zero hza_zb hzc_zd) (mul_ne_zero hzb_zc hza_zd) hw_norm
    have hrel2 : ((r + 1 : ℝ) : ℂ) * ((za - zb) * (zd - zc)) =
        (r : ℂ) * ((za - zc) * (zd - zb)) := by
      have hrel : ((r + 1 : ℝ) : ℂ) * ((za - zb) * (zc - zd)) =
          (r : ℂ) * ((za - zb) * (zc - zd) + (zb - zc) * (za - zd)) := by
        rw [hr_eq]; push_cast; ring
      have hsum' : (za - zb) * (zc - zd) + (zb - zc) * (za - zd) = (za - zc) * (zb - zd) := by ring
      rw [hsum'] at hrel
      push_cast at hrel ⊢
      linear_combination -hrel
    have hconj_eq :
        (((r + 1) * ‖za - zb‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (za - zc) * (zd - zc)) =
          ((r * ‖za - zc‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (za - zb) * (zd - zb)) := by
      have hm := congr_arg (fun z ↦ starRingEnd ℂ (za - zb) * starRingEnd ℂ (za - zc) * z) hrel2
      have h1 : (za - zb) * starRingEnd ℂ (za - zb) = ((‖za - zb‖ ^ 2 : ℝ) : ℂ) := by
        simpa using Complex.mul_conj' (za - zb)
      have h2 : (za - zc) * starRingEnd ℂ (za - zc) = ((‖za - zc‖ ^ 2 : ℝ) : ℂ) := by
        simpa using Complex.mul_conj' (za - zc)
      push_cast
      calc
        ((r : ℂ) + 1) * ((‖za - zb‖ : ℂ) ^ 2) * (starRingEnd ℂ (za - zc) * (zd - zc))
            = ((r : ℂ) + 1) * ((za - zb) * starRingEnd ℂ (za - zb)) *
                (starRingEnd ℂ (za - zc) * (zd - zc)) := by rw [h1]; push_cast; rfl
        _ = starRingEnd ℂ (za - zb) * starRingEnd ℂ (za - zc) *
              (((r + 1 : ℝ) : ℂ) * ((za - zb) * (zd - zc))) := by push_cast; ring
        _ = starRingEnd ℂ (za - zb) * starRingEnd ℂ (za - zc) *
              ((r : ℂ) * ((za - zc) * (zd - zb))) := hm
        _ = (r : ℂ) * ((za - zc) * starRingEnd ℂ (za - zc)) *
              (starRingEnd ℂ (za - zb) * (zd - zb)) := by ring
        _ = (r : ℂ) * ((‖za - zc‖ : ℂ) ^ 2) * (starRingEnd ℂ (za - zb) * (zd - zb)) := by
              rw [h2]; push_cast; rfl
    have hc1 : 0 < (r + 1) * ‖za - zb‖ ^ 2 := by
      have := norm_pos_iff.mpr hza_zb; positivity
    have hc2 : 0 < r * ‖za - zc‖ ^ 2 := by
      have := norm_pos_iff.mpr hza_zc; positivity
    have harg : Complex.arg (starRingEnd ℂ (za - zc) * (zd - zc)) =
        Complex.arg (starRingEnd ℂ (za - zb) * (zd - zb)) := by
      have harg1 := congr_arg Complex.arg hconj_eq
      rwa [Complex.arg_real_mul _ hc1, Complex.arg_real_mul _ hc2] at harg1
    have hoangle : ∡ za zb zd = ∡ za zc zd := by
      change Complex.orientation.oangle (za - zb) (zd - zb) =
        Complex.orientation.oangle (za - zc) (zd - zc)
      rw [Complex.oangle, Complex.oangle, harg]
    have hnotcol_C : ¬ Collinear ℝ ({za, zb, zd} : Set ℂ) := by
      intro hcolC
      apply hnotcol_abd
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hcolC ⊢
      rcases hcolC with ⟨p₀, v, hv⟩
      refine ⟨planarToComplex.symm p₀, planarToComplex.symm v, ?_⟩
      intro x hx
      have hxC : planarToComplex x ∈ ({za, zb, zd} : Set ℂ) := by
        rcases hx with rfl | rfl | rfl <;> simp [za, zb, zd]
      rcases hv (planarToComplex x) hxC with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hsym := congr_arg planarToComplex.symm ht
      simpa only [planarToComplex.symm_apply_apply, vadd_eq_add, map_add, map_smul] using hsym
    have hcosph_C : Cospherical ({za, zb, zc, zd} : Set ℂ) :=
      cospherical_of_two_zsmul_oangle_eq_of_not_collinear
        (congr_arg ((2 : ℤ) • ·) hoangle) hnotcol_C
    rcases hcosph_C with ⟨center, radius, hcr⟩
    refine ⟨planarToComplex.symm center, radius, ?_⟩
    intro x hx
    rw [← dist_planarToComplex, planarToComplex.apply_symm_apply]
    rcases hx with rfl | rfl | rfl | rfl <;> exact hcr _ (by simp [za, zb, zc, zd])

/-! ### Section 4: Torricelli–Simpson Construction, Steiner Point Formula & Melzak Identities -/

/-- Auxiliary equilateral vertex `Q₁` of the Torricelli–Simpson construction on `P₁, P₂` in
`EuclideanSpace ℝ (Fin 2)` (placed on the side of `P₁ P₂` opposite to `P₃` when `P₁ P₂ P₃` is
counterclockwise). -/
noncomputable def torricelliAuxPoint (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarCoord
    ((1 / 2) * P₁ 0 + (1 / 2) * P₂ 0 - (Real.sqrt 3 / 2) * P₁ 1 + (Real.sqrt 3 / 2) * P₂ 1)
    ((Real.sqrt 3 / 2) * P₁ 0 - (Real.sqrt 3 / 2) * P₂ 0 + (1 / 2) * P₁ 1 + (1 / 2) * P₂ 1)

/-- Explicit Cartesian coordinate definition of `torricelliAuxPoint`. -/
theorem torricelliAuxPoint_def (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    torricelliAuxPoint P₁ P₂ =
      planarCoord
        ((1 / 2) * P₁ 0 + (1 / 2) * P₂ 0 - (Real.sqrt 3 / 2) * P₁ 1 + (Real.sqrt 3 / 2) * P₂ 1)
        ((Real.sqrt 3 / 2) * P₁ 0 - (Real.sqrt 3 / 2) * P₂ 0 + (1 / 2) * P₁ 1 + (1 / 2) * P₂ 1) :=
  rfl

/-- Complex representation `υ₁ z₁ + υ₅ z₂` of the Torricelli–Simpson auxiliary vertex. -/
noncomputable def torricelliAuxComplex (z₁ z₂ : ℂ) : ℂ :=
  sixthRoot 1 * z₁ + sixthRoot 5 * z₂

/-- Explicit unfolding of `torricelliAuxComplex`. -/
theorem torricelliAuxComplex_def (z₁ z₂ : ℂ) :
    torricelliAuxComplex z₁ z₂ = sixthRoot 1 * z₁ + sixthRoot 5 * z₂ := rfl

@[simp, grind =]
theorem planarToComplex_torricelliAuxPoint (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (torricelliAuxPoint P₁ P₂) =
      torricelliAuxComplex (planarToComplex P₁) (planarToComplex P₂) := by
  rw [torricelliAuxPoint_def, torricelliAuxComplex_def, sixthRoot_one, sixthRoot_five,
    planarToComplex_planarCoord, planarToComplex_def, planarToComplex_def]
  apply Complex.ext <;> simp <;> ring

/-- Cube-root form `torricelliAuxComplex z₁ z₂ = -ε₂ z₁ - ε₁ z₂`. -/
theorem torricelliAuxComplex_eq_neg_thirdRoot (z₁ z₂ : ℂ) :
    torricelliAuxComplex z₁ z₂ = -thirdRoot 2 * z₁ - thirdRoot 1 * z₂ := by
  rw [torricelliAuxComplex_def, sixthRoot_one, sixthRoot_five, thirdRoot_one, thirdRoot_two]; ring

@[simp, grind =]
theorem dist_left_torricelliAuxPoint (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    dist P₁ (torricelliAuxPoint P₁ P₂) = dist P₁ P₂ := by
  rw [← dist_planarToComplex, ← dist_planarToComplex, planarToComplex_torricelliAuxPoint,
    torricelliAuxComplex_def, dist_eq_norm, dist_eq_norm]
  have h : planarToComplex P₁ - (sixthRoot 1 * planarToComplex P₁ +
      sixthRoot 5 * planarToComplex P₂) =
      sixthRoot 5 * (planarToComplex P₁ - planarToComplex P₂) := by
    rw [sixthRoot_one, sixthRoot_five]; ring
  rw [h, norm_mul, norm_sixthRoot, one_mul]

@[simp, grind =]
theorem dist_right_torricelliAuxPoint (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    dist P₂ (torricelliAuxPoint P₁ P₂) = dist P₁ P₂ := by
  rw [← dist_planarToComplex, ← dist_planarToComplex, planarToComplex_torricelliAuxPoint,
    torricelliAuxComplex_def, dist_eq_norm, dist_eq_norm]
  have h : planarToComplex P₂ - (sixthRoot 1 * planarToComplex P₁ +
      sixthRoot 5 * planarToComplex P₂) =
      -(sixthRoot 1 * (planarToComplex P₁ - planarToComplex P₂)) := by
    rw [sixthRoot_one, sixthRoot_five]; ring
  rw [h, norm_neg, norm_mul, norm_sixthRoot, one_mul]

/-- **Van Schooten / Ptolemy identity** for the Torricelli auxiliary triangle: if `S₁` lies on the
circumcircle of `P₁, P₂, Q₁` such that the diagonals `Q₁ S₁` and `P₁ P₂` intersect at a point `p`
with `Sbtw ℝ Q₁ p S₁` and `Sbtw ℝ P₁ p P₂`, then `dist Q₁ S₁ = dist P₁ S₁ + dist P₂ S₁`. -/
theorem dist_torricelliAuxPoint_eq_add_dist {P₁ P₂ S₁ p : EuclideanSpace ℝ (Fin 2)}
    (hcosph : Cospherical ({P₁, P₂, torricelliAuxPoint P₁ P₂, S₁} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hQS : Sbtw ℝ (torricelliAuxPoint P₁ P₂) p S₁) (hPP : Sbtw ℝ P₁ p P₂) :
    dist (torricelliAuxPoint P₁ P₂) S₁ = dist P₁ S₁ + dist P₂ S₁ := by
  set Q₁ := torricelliAuxPoint P₁ P₂
  have hd_pos : 0 < dist P₁ P₂ := dist_pos.mpr hPP.left_ne_right
  have hcosph' : Cospherical ({Q₁, P₁, S₁, P₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine hcosph.subset ?_
    intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp [Q₁]
  have hptol := mul_dist_add_mul_dist_eq_mul_dist_of_cospherical hcosph'
    hQS.angle₁₂₃_eq_pi hPP.angle₁₂₃_eq_pi
  have hQ₁P₁ : dist Q₁ P₁ = dist P₁ P₂ := by rw [dist_comm, dist_left_torricelliAuxPoint]
  have hQ₁P₂ : dist P₂ Q₁ = dist P₁ P₂ := dist_right_torricelliAuxPoint P₁ P₂
  rw [hQ₁P₁, hQ₁P₂, dist_comm S₁ P₂] at hptol
  nlinarith

/-- Three-terminal complex length identity in terms of $6$th roots of unity:
`dist (torricelliAuxPoint P₁ P₂) P₃ = ‖υ₄ z₁ + υ₂ z₂ + z₃‖`. -/
theorem dist_torricelliAuxPoint_eq_norm_sixthRoot (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    dist (torricelliAuxPoint P₁ P₂) P₃ =
      ‖sixthRoot 4 * planarToComplex P₁ + sixthRoot 2 * planarToComplex P₂ +
          planarToComplex P₃‖ := by
  rw [dist_comm, ← dist_planarToComplex, planarToComplex_torricelliAuxPoint, dist_eq_norm]
  congr 1
  rw [torricelliAuxComplex_def, sixthRoot_one, sixthRoot_five, sixthRoot_four, sixthRoot_two]; ring

/-- Three-terminal complex length identity in terms of cube roots of unity:
`dist (torricelliAuxPoint P₁ P₂) P₃ = ‖z₃ + ε₂ z₁ + ε₁ z₂‖`. -/
theorem dist_torricelliAuxPoint_eq_norm_thirdRoot (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    dist (torricelliAuxPoint P₁ P₂) P₃ =
      ‖planarToComplex P₃ + thirdRoot 2 * planarToComplex P₁ +
          thirdRoot 1 * planarToComplex P₂‖ := by
  rw [dist_torricelliAuxPoint_eq_norm_sixthRoot]
  congr 1
  rw [sixthRoot_four, sixthRoot_two, thirdRoot_one, thirdRoot_two]; ring

/-- Closed-form complex expression for the Steiner (Fermat–Torricelli) point of a counterclockwise
triangle `(z₁, z₂, z₃)` with angles strictly less than `2π / 3`. -/
noncomputable def steinerPointComplex (z₁ z₂ z₃ : ℂ) : ℂ :=
  (Complex.I / Real.sqrt 3) *
    (thirdRoot 2 * z₂ - thirdRoot 1 * z₁ +
      (starRingEnd ℂ z₁ - starRingEnd ℂ z₂) * (z₃ + thirdRoot 2 * z₁ + thirdRoot 1 * z₂) /
        starRingEnd ℂ (z₃ + thirdRoot 2 * z₁ + thirdRoot 1 * z₂))

/-- Explicit unfolding of `steinerPointComplex`. -/
theorem steinerPointComplex_def (z₁ z₂ z₃ : ℂ) :
    steinerPointComplex z₁ z₂ z₃ =
      (Complex.I / Real.sqrt 3) *
        (thirdRoot 2 * z₂ - thirdRoot 1 * z₁ +
          (starRingEnd ℂ z₁ - starRingEnd ℂ z₂) * (z₃ + thirdRoot 2 * z₁ + thirdRoot 1 * z₂) /
            starRingEnd ℂ (z₃ + thirdRoot 2 * z₁ + thirdRoot 1 * z₂)) := rfl

/-- Closed-form planar expression for the Steiner (Fermat–Torricelli) point of `(P₁, P₂, P₃)` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def steinerPointPlanar (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarToComplex.symm
    (steinerPointComplex (planarToComplex P₁) (planarToComplex P₂) (planarToComplex P₃))

/-- Explicit unfolding of `steinerPointPlanar`. -/
theorem steinerPointPlanar_def (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    steinerPointPlanar P₁ P₂ P₃ =
      planarToComplex.symm
        (steinerPointComplex (planarToComplex P₁) (planarToComplex P₂) (planarToComplex P₃)) := rfl

@[simp, grind =]
theorem planarToComplex_steinerPointPlanar (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (steinerPointPlanar P₁ P₂ P₃) =
      steinerPointComplex (planarToComplex P₁) (planarToComplex P₂) (planarToComplex P₃) :=
  planarToComplex.apply_symm_apply _

private noncomputable def steinerWeight (u v : ℂ) : ℝ :=
  Real.sqrt 3 * (starRingEnd ℂ u * v).re + (starRingEnd ℂ u * v).im

private lemma area_cyclic_eq (z₁ z₂ z₃ : ℂ) :
    (starRingEnd ℂ (z₃ - z₂) * (z₁ - z₂)).im = (starRingEnd ℂ (z₂ - z₁) * (z₃ - z₁)).im ∧
      (starRingEnd ℂ (z₁ - z₃) * (z₂ - z₃)).im = (starRingEnd ℂ (z₂ - z₁) * (z₃ - z₁)).im := by
  constructor <;> simp [Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring

private lemma steinerWeight_pos_of_angle_lt {u v : EuclideanSpace ℝ (Fin 2)}
    (harea : 0 < (starRingEnd ℂ (planarToComplex u) * planarToComplex v).im)
    (hang : InnerProductGeometry.angle u v < 2 * Real.pi / 3) :
    0 < steinerWeight (planarToComplex u) (planarToComplex v) := by
  set zu := planarToComplex u
  set zv := planarToComplex v
  have hzu_ne : zu ≠ 0 := by rintro h0; simp [h0] at harea
  have hzv_ne : zv ≠ 0 := by rintro h0; simp [h0] at harea
  have hu_ne : u ≠ 0 := planarToComplex.map_ne_zero_iff.mp hzu_ne
  have hv_ne : v ≠ 0 := planarToComplex.map_ne_zero_iff.mp hzv_ne
  have hre : (starRingEnd ℂ zu * zv).re = ⟪u, v⟫ := by
    rw [inner_eq_re_mul_conj_planarToComplex]; simp [zu, zv, Complex.mul_re]
  have hnorm_sq : ‖u‖ ^ 2 * ‖v‖ ^ 2 = ⟪u, v⟫ ^ 2 + (starRingEnd ℂ zu * zv).im ^ 2 := by
    have hn : ‖starRingEnd ℂ zu * zv‖ ^ 2 = ‖zu‖ ^ 2 * ‖zv‖ ^ 2 := by
      rw [norm_mul, Complex.norm_conj, mul_pow]
    rw [← norm_planarToComplex u, ← norm_planarToComplex v]
    change ‖zu‖ ^ 2 * ‖zv‖ ^ 2 = _
    rw [← hn, Complex.sq_norm, Complex.normSq_apply, hre]; ring
  have hsin_eq : (starRingEnd ℂ zu * zv).im =
      Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) := by
    have hsin_sq : (Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖)) ^ 2 =
        (starRingEnd ℂ zu * zv).im ^ 2 := by
      rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm]
      have hsub : ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪u, v⟫ = (starRingEnd ℂ zu * zv).im ^ 2 := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; linarith
      rw [hsub, Real.sq_sqrt (sq_nonneg _)]
    have hsin_nonneg : 0 ≤ Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) :=
      mul_nonneg (InnerProductGeometry.sin_angle_nonneg u v) (by positivity)
    nlinarith [sq_nonneg ((starRingEnd ℂ zu * zv).im -
      Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖))]
  have hcos_eq : ⟪u, v⟫ = Real.cos (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) :=
    (InnerProductGeometry.cos_angle_mul_norm_mul_norm u v).symm
  rw [steinerWeight, hre, hcos_eq, hsin_eq]
  have hprod_pos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu_ne) (norm_pos_iff.mpr hv_ne)
  have htrig : 0 < Real.sqrt 3 * Real.cos (InnerProductGeometry.angle u v) +
      Real.sin (InnerProductGeometry.angle u v) := by
    have hcomb : Real.sqrt 3 * Real.cos (InnerProductGeometry.angle u v) +
        Real.sin (InnerProductGeometry.angle u v) =
        2 * Real.sin (2 * Real.pi / 3 - InnerProductGeometry.angle u v) := by
      have hp : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [Real.sin_sub, hp, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_three,
        Real.cos_pi_div_three]; ring
    rw [hcomb]
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hang)
      (by linarith [InnerProductGeometry.angle_nonneg u v, Real.pi_pos]))
  nlinarith

private lemma steinerWeight_sum_eq (z₁ z₂ z₃ : ℂ) :
    steinerWeight (z₂ - z₁) (z₃ - z₁) + steinerWeight (z₃ - z₂) (z₁ - z₂) +
      steinerWeight (z₁ - z₃) (z₂ - z₃) =
      Real.sqrt 3 * ‖z₃ + thirdRoot 2 * z₁ + thirdRoot 1 * z₂‖ ^ 2 := by
  dsimp [steinerWeight]
  rw [Complex.sq_norm, Complex.normSq_apply, thirdRoot_one, thirdRoot_two]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_cube : (Real.sqrt 3 : ℝ) ^ 3 = (Real.sqrt 3 : ℝ) * 3 := by
    calc (Real.sqrt 3 : ℝ) ^ 3 = (Real.sqrt 3 : ℝ) * (Real.sqrt 3 : ℝ) ^ 2 := by ring
      _ = (Real.sqrt 3 : ℝ) * 3 := by rw [hs3_sq]
  ring_nf
  simp only [hs3_sq, hs3_cube]
  ring

private lemma steiner_complex_ray_identities (z₁ z₂ z₃ : ℂ)
    (hL : z₃ + thirdRoot 2 * z₁ + thirdRoot 1 * z₂ ≠ 0) :
    let L := z₃ + thirdRoot 2 * z₁ + thirdRoot 1 * z₂
    let d : ℝ := Real.sqrt 3 * ‖L‖ ^ 2
    let f₁ := steinerWeight (z₂ - z₁) (z₃ - z₁)
    let f₂ := steinerWeight (z₃ - z₂) (z₁ - z₂)
    let f₃ := steinerWeight (z₁ - z₃) (z₂ - z₃)
    let s₁ := steinerPointComplex z₁ z₂ z₃
    let q₁ := torricelliAuxComplex z₁ z₂
    (d : ℂ) * (z₁ - s₁) = (f₁ : ℂ) * thirdRoot 1 * L ∧
      (d : ℂ) * (z₂ - s₁) = (f₂ : ℂ) * thirdRoot 2 * L ∧
      (d : ℂ) * (z₃ - s₁) = (f₃ : ℂ) * L ∧
      (d : ℂ) * (s₁ - q₁) = ((f₁ + f₂ : ℝ) : ℂ) * L := by
  intro L d f₁ f₂ f₃ s₁ q₁
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hcL_ne : starRingEnd ℂ L ≠ 0 := star_ne_zero.mpr hL
  have hLL : L * starRingEnd ℂ L = ((‖L‖ ^ 2 : ℝ) : ℂ) := by simpa using Complex.mul_conj' L
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_csq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by exact_mod_cast hs3_sq
  have hd_eq : (d : ℂ) = (Real.sqrt 3 : ℂ) * (L * starRingEnd ℂ L) := by
    dsimp [d]; rw [hLL]; push_cast; rfl
  have hs₁_mul : (d : ℂ) * s₁ =
      Complex.I * ((thirdRoot 2 * z₂ - thirdRoot 1 * z₁) * starRingEnd ℂ L +
        (starRingEnd ℂ z₁ - starRingEnd ℂ z₂) * L) * L := by
    rw [hd_eq]
    have hs₁_def : s₁ = (Complex.I / Real.sqrt 3) *
        (thirdRoot 2 * z₂ - thirdRoot 1 * z₁ +
          (starRingEnd ℂ z₁ - starRingEnd ℂ z₂) * L / starRingEnd ℂ L) := rfl
    rw [hs₁_def]
    field_simp [hs3_ne, hcL_ne]
  have hsum : f₁ + f₂ + f₃ = d := steinerWeight_sum_eq z₁ z₂ z₃
  have h1 : (d : ℂ) * (z₁ - s₁) = (f₁ : ℂ) * thirdRoot 1 * L := by
    rw [mul_sub, hs₁_mul, hd_eq]
    have hcore : (Real.sqrt 3 : ℂ) * z₁ * starRingEnd ℂ L -
        Complex.I * ((thirdRoot 2 * z₂ - thirdRoot 1 * z₁) * starRingEnd ℂ L +
          (starRingEnd ℂ z₁ - starRingEnd ℂ z₂) * L) = (f₁ : ℂ) * thirdRoot 1 := by
      dsimp [f₁, steinerWeight, L]; rw [thirdRoot_one, thirdRoot_two]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
          Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
      · ring
      · ring_nf; rw [hs3_sq]; ring
    linear_combination L * hcore
  have h2 : (d : ℂ) * (z₂ - s₁) = (f₂ : ℂ) * thirdRoot 2 * L := by
    rw [mul_sub, hs₁_mul, hd_eq]
    have hcore : (Real.sqrt 3 : ℂ) * z₂ * starRingEnd ℂ L -
        Complex.I * ((thirdRoot 2 * z₂ - thirdRoot 1 * z₁) * starRingEnd ℂ L +
          (starRingEnd ℂ z₁ - starRingEnd ℂ z₂) * L) = (f₂ : ℂ) * thirdRoot 2 := by
      dsimp [f₂, steinerWeight, L]; rw [thirdRoot_one, thirdRoot_two]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
          Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
      · ring
      · ring_nf; rw [hs3_sq]; ring
    linear_combination L * hcore
  have h3 : (d : ℂ) * (z₃ - s₁) = (f₃ : ℂ) * L := by
    have hL_def : z₃ = L - thirdRoot 2 * z₁ - thirdRoot 1 * z₂ := by dsimp [L]; ring
    have hd_sum : (d : ℂ) = (f₁ : ℂ) + (f₂ : ℂ) + (f₃ : ℂ) := by exact_mod_cast hsum.symm
    have he12 : thirdRoot 1 * thirdRoot 2 = 1 := thirdRoot_one_mul_thirdRoot_two
    have he_sum : 1 + thirdRoot 1 + thirdRoot 2 = 0 := by simpa using sum_thirdRoot_eq_zero
    calc
      (d : ℂ) * (z₃ - s₁)
          = (d : ℂ) * L - thirdRoot 2 * ((d : ℂ) * (z₁ - s₁)) -
              thirdRoot 1 * ((d : ℂ) * (z₂ - s₁)) -
              (d : ℂ) * (1 + thirdRoot 1 + thirdRoot 2) * s₁ := by rw [hL_def]; ring
      _ = ((f₁ : ℂ) + (f₂ : ℂ) + (f₃ : ℂ)) * L -
            thirdRoot 2 * ((f₁ : ℂ) * thirdRoot 1 * L) -
            thirdRoot 1 * ((f₂ : ℂ) * thirdRoot 2 * L) -
            ((f₁ : ℂ) + (f₂ : ℂ) + (f₃ : ℂ)) * 0 * s₁ := by rw [h1, h2, he_sum, hd_sum]
      _ = (f₃ : ℂ) * L := by linear_combination -(((f₁ : ℂ) + (f₂ : ℂ)) * L) * he12
  have h4 : (d : ℂ) * (s₁ - q₁) = ((f₁ + f₂ : ℝ) : ℂ) * L := by
    have hq_eq : z₃ - q₁ = L := by
      dsimp [q₁, L]; rw [torricelliAuxComplex_eq_neg_thirdRoot]; ring
    have hd_sum : (d : ℂ) = (f₁ : ℂ) + (f₂ : ℂ) + (f₃ : ℂ) := by exact_mod_cast hsum.symm
    calc
      (d : ℂ) * (s₁ - q₁) = (d : ℂ) * (z₃ - q₁) - (d : ℂ) * (z₃ - s₁) := by ring
      _ = ((f₁ : ℂ) + (f₂ : ℂ) + (f₃ : ℂ)) * L - (f₃ : ℂ) * L := by rw [hq_eq, h3, hd_sum]
      _ = ((f₁ + f₂ : ℝ) : ℂ) * L := by push_cast; ring
  exact ⟨h1, h2, h3, h4⟩

private lemma angle_eq_two_pi_div_three_of_complex_mul {u v : EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} {L : ℂ} (ha : 0 < a) (hb : 0 < b) (hL : L ≠ 0) {ω₁ ω₂ : ℂ}
    (hω₁ : ‖ω₁‖ = 1) (hω₂ : ‖ω₂‖ = 1) (hdot : (starRingEnd ℂ ω₁ * ω₂).re = -(1 / 2))
    (hu : planarToComplex u = (a : ℂ) * ω₁ * L)
    (hv : planarToComplex v = (b : ℂ) * ω₂ * L) :
    InnerProductGeometry.angle u v = 2 * Real.pi / 3 := by
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hu_norm : ‖u‖ = a * ‖L‖ := by
    rw [← norm_planarToComplex, hu, norm_mul, norm_mul, Complex.norm_of_nonneg ha.le, hω₁, mul_one]
  have hv_norm : ‖v‖ = b * ‖L‖ := by
    rw [← norm_planarToComplex, hv, norm_mul, norm_mul, Complex.norm_of_nonneg hb.le, hω₂, mul_one]
  have hinner : ⟪u, v⟫ = -(1 / 2) * (a * b * ‖L‖ ^ 2) := by
    rw [inner_eq_re_mul_conj_planarToComplex, hu, hv]
    have hprod : ((a : ℂ) * ω₁ * L) * starRingEnd ℂ ((b : ℂ) * ω₂ * L) =
        ((a * b * ‖L‖ ^ 2 : ℝ) : ℂ) * (ω₁ * starRingEnd ℂ ω₂) := by
      simp only [map_mul, Complex.conj_ofReal]
      have hLL : L * starRingEnd ℂ L = ((‖L‖ ^ 2 : ℝ) : ℂ) := by simpa using Complex.mul_conj' L
      calc
        (a : ℂ) * ω₁ * L * ((b : ℂ) * starRingEnd ℂ ω₂ * starRingEnd ℂ L)
            = (a : ℂ) * (b : ℂ) * (L * starRingEnd ℂ L) * (ω₁ * starRingEnd ℂ ω₂) := by ring
        _ = ((a * b * ‖L‖ ^ 2 : ℝ) : ℂ) * (ω₁ * starRingEnd ℂ ω₂) := by rw [hLL]; push_cast; ring
    have hre_symm : (ω₁ * starRingEnd ℂ ω₂).re = (starRingEnd ℂ ω₁ * ω₂).re := by
      simp [Complex.mul_re]
    rw [hprod, Complex.re_ofReal_mul, hre_symm, hdot]; ring
  rw [InnerProductGeometry.angle, hinner, hu_norm, hv_norm]
  have hquot : -(1 / 2) * (a * b * ‖L‖ ^ 2) / (a * ‖L‖ * (b * ‖L‖)) = -(1 / 2) := by
    field_simp [ha.ne', hb.ne', hL_pos.ne']
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have hp : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hp, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [hquot, ← hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private lemma steiner_cospherical_aux (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2))
    (hL_ne : planarToComplex P₃ + thirdRoot 2 * planarToComplex P₁ +
      thirdRoot 1 * planarToComplex P₂ ≠ 0) :
    Cospherical ({P₁, P₂, torricelliAuxPoint P₁ P₂, steinerPointPlanar P₁ P₂ P₃} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  set z₁ := planarToComplex P₁; set z₂ := planarToComplex P₂; set z₃ := planarToComplex P₃
  set L := z₃ + thirdRoot 2 * z₁ + thirdRoot 1 * z₂
  set c : ℂ := (Complex.I / Real.sqrt 3) * (thirdRoot 2 * z₂ - thirdRoot 1 * z₁)
  set r : ℝ := ‖z₁ - z₂‖ / Real.sqrt 3
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3_pos.ne'
  have hs3_csq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by exact_mod_cast hs3_sq
  refine ⟨planarToComplex.symm c, r, ?_⟩
  intro x hx
  rw [← dist_planarToComplex, planarToComplex.apply_symm_apply, dist_eq_norm]
  rcases hx with rfl | rfl | rfl | rfl
  · have hz₁c : z₁ - c = ((1 / 2 : ℝ) - Complex.I * (1 / (2 * Real.sqrt 3) : ℝ)) * (z₁ - z₂) := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs3_ne)
      dsimp [c]; rw [thirdRoot_one, thirdRoot_two]; push_cast; field_simp [hs3_ne]
      linear_combination ((Real.sqrt 3 : ℂ) * (z₁ + z₂)) * Complex.I_sq
    have hmod : ‖((1 / 2 : ℝ) - Complex.I * (1 / (2 * Real.sqrt 3) : ℝ) : ℂ)‖ =
        1 / Real.sqrt 3 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
      simp; field_simp [hs3_pos.ne']; nlinarith [hs3_sq]
    rw [hz₁c, norm_mul, hmod]; ring
  · have hz₂c : z₂ - c = (-(1 / 2 : ℝ) - Complex.I * (1 / (2 * Real.sqrt 3) : ℝ)) * (z₁ - z₂) := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs3_ne)
      dsimp [c]; rw [thirdRoot_one, thirdRoot_two]; push_cast; field_simp [hs3_ne]
      linear_combination ((Real.sqrt 3 : ℂ) * (z₁ + z₂)) * Complex.I_sq
    have hmod : ‖(-(1 / 2 : ℝ) - Complex.I * (1 / (2 * Real.sqrt 3) : ℝ) : ℂ)‖ =
        1 / Real.sqrt 3 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
      simp; field_simp [hs3_pos.ne']; nlinarith [hs3_sq]
    rw [hz₂c, norm_mul, hmod]; ring
  · rw [planarToComplex_torricelliAuxPoint]
    have hqc : torricelliAuxComplex z₁ z₂ - c = (Complex.I / Real.sqrt 3) * (z₁ - z₂) := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs3_ne)
      dsimp [c]; rw [torricelliAuxComplex_eq_neg_thirdRoot, thirdRoot_one, thirdRoot_two]
      field_simp [hs3_ne]
      linear_combination (Complex.I * (z₁ - z₂)) * hs3_csq +
        ((Real.sqrt 3 : ℂ) * (z₁ + z₂)) * Complex.I_sq
    rw [hqc, norm_mul, norm_div, Complex.norm_I, Complex.norm_of_nonneg hs3_pos.le]; ring
  · rw [planarToComplex_steinerPointPlanar]
    have hsc : steinerPointComplex z₁ z₂ z₃ - c =
        (Complex.I / Real.sqrt 3) * (starRingEnd ℂ (z₁ - z₂) * L / starRingEnd ℂ L) := by
      dsimp [c, L]; rw [steinerPointComplex_def, map_sub]; ring
    rw [hsc, norm_mul, norm_div, norm_div, norm_mul, Complex.norm_I,
      Complex.norm_of_nonneg hs3_pos.le, Complex.norm_conj, Complex.norm_conj,
      mul_div_cancel_right₀ _ (norm_pos_iff.mpr hL_ne).ne']
    ring

/-- **Complete geometric and variational characterization of `steinerPointPlanar`**:
for any counterclockwise planar triangle `P₁ P₂ P₃` whose three interior angles are strictly less
than `2π / 3`, letting `S₁ := steinerPointPlanar P₁ P₂ P₃` and `Q₁ := torricelliAuxPoint P₁ P₂`:
1. `S₁` is strictly distinct from all three terminals `P₁, P₂, P₃`;
2. `S₁` lies strictly between `Q₁` and `P₃`, and `{P₁, P₂, Q₁, S₁}` is concyclic;
3. the three edges at `S₁` meet at exact `2π / 3` (`120°`) angles;
4. the total length `dist P₁ S₁ + dist P₂ S₁ + dist P₃ S₁` equals `dist Q₁ P₃` (and hence
   `‖z₃ + thirdRoot 2 * z₁ + thirdRoot 1 * z₂‖`);
5. `S₁` globally minimizes `S ↦ dist P₁ S + dist P₂ S + dist P₃ S` over `EuclideanSpace ℝ (Fin 2)`.
-/
theorem steinerPointPlanar_spec {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)}
    (horient : 0 < (starRingEnd ℂ (planarToComplex P₂ - planarToComplex P₁) *
      (planarToComplex P₃ - planarToComplex P₁)).im)
    (hang₁ : ∠ P₂ P₁ P₃ < 2 * Real.pi / 3)
    (hang₂ : ∠ P₁ P₂ P₃ < 2 * Real.pi / 3)
    (hang₃ : ∠ P₁ P₃ P₂ < 2 * Real.pi / 3) :
    let S₁ := steinerPointPlanar P₁ P₂ P₃
    let Q₁ := torricelliAuxPoint P₁ P₂
    (S₁ ≠ P₁ ∧ S₁ ≠ P₂ ∧ S₁ ≠ P₃) ∧
      (Sbtw ℝ Q₁ S₁ P₃ ∧ Cospherical ({P₁, P₂, Q₁, S₁} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∠ P₁ S₁ P₂ = 2 * Real.pi / 3 ∧ ∠ P₂ S₁ P₃ = 2 * Real.pi / 3 ∧
        ∠ P₃ S₁ P₁ = 2 * Real.pi / 3) ∧
      (dist P₁ S₁ + dist P₂ S₁ + dist P₃ S₁ = dist Q₁ P₃ ∧
        dist P₁ S₁ + dist P₂ S₁ + dist P₃ S₁ =
          ‖planarToComplex P₃ + thirdRoot 2 * planarToComplex P₁ +
              thirdRoot 1 * planarToComplex P₂‖) ∧
      (∀ S : EuclideanSpace ℝ (Fin 2),
        dist P₁ S₁ + dist P₂ S₁ + dist P₃ S₁ ≤ dist P₁ S + dist P₂ S + dist P₃ S) := by
  intro S₁ Q₁
  have hP₁P₂_ne : P₁ ≠ P₂ := by
    intro h12; rw [h12, sub_self, map_zero, zero_mul] at horient; simp at horient
  set z₁ := planarToComplex P₁; set z₂ := planarToComplex P₂; set z₃ := planarToComplex P₃
  set L := z₃ + thirdRoot 2 * z₁ + thirdRoot 1 * z₂
  have harea := area_cyclic_eq z₁ z₂ z₃
  have hf₁ : 0 < steinerWeight (z₂ - z₁) (z₃ - z₁) := by
    have hmap1 : z₂ - z₁ = planarToComplex (P₂ - P₁) := (map_sub planarToComplex P₂ P₁).symm
    have hmap2 : z₃ - z₁ = planarToComplex (P₃ - P₁) := (map_sub planarToComplex P₃ P₁).symm
    rw [hmap1, hmap2]
    exact steinerWeight_pos_of_angle_lt (by rwa [← hmap1, ← hmap2]) hang₁
  have hf₂ : 0 < steinerWeight (z₃ - z₂) (z₁ - z₂) := by
    have hmap1 : z₃ - z₂ = planarToComplex (P₃ - P₂) := (map_sub planarToComplex P₃ P₂).symm
    have hmap2 : z₁ - z₂ = planarToComplex (P₁ - P₂) := (map_sub planarToComplex P₁ P₂).symm
    rw [hmap1, hmap2]
    have hang₂' : InnerProductGeometry.angle (P₃ - P₂) (P₁ - P₂) < 2 * Real.pi / 3 := by
      rw [InnerProductGeometry.angle_comm]; exact hang₂
    exact steinerWeight_pos_of_angle_lt (by rwa [← hmap1, ← hmap2, harea.1]) hang₂'
  have hf₃ : 0 < steinerWeight (z₁ - z₃) (z₂ - z₃) := by
    have hmap1 : z₁ - z₃ = planarToComplex (P₁ - P₃) := (map_sub planarToComplex P₁ P₃).symm
    have hmap2 : z₂ - z₃ = planarToComplex (P₂ - P₃) := (map_sub planarToComplex P₂ P₃).symm
    rw [hmap1, hmap2]
    exact steinerWeight_pos_of_angle_lt (by rwa [← hmap1, ← hmap2, harea.2]) hang₃
  have hsum := steinerWeight_sum_eq z₁ z₂ z₃
  have hL_ne : L ≠ 0 := by
    intro h0
    have hd0 : Real.sqrt 3 * ‖L‖ ^ 2 = 0 := by simp [h0]
    linarith
  obtain ⟨hray₁, hray₂, hray₃, hrayQ⟩ := steiner_complex_ray_identities z₁ z₂ z₃ hL_ne
  set d : ℝ := Real.sqrt 3 * ‖L‖ ^ 2
  have hd_pos : 0 < d := by linarith
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  set f₁ := steinerWeight (z₂ - z₁) (z₃ - z₁)
  set f₂ := steinerWeight (z₃ - z₂) (z₁ - z₂)
  set f₃ := steinerWeight (z₁ - z₃) (z₂ - z₃)
  have hu₁ : planarToComplex (P₁ - S₁) = ((f₁ / d : ℝ) : ℂ) * thirdRoot 1 * L := by
    rw [map_sub, planarToComplex_steinerPointPlanar]
    apply mul_left_cancel₀ hd_ne
    rw [hray₁]; dsimp [L]; push_cast; field_simp [hd_ne]
  have hu₂ : planarToComplex (P₂ - S₁) = ((f₂ / d : ℝ) : ℂ) * thirdRoot 2 * L := by
    rw [map_sub, planarToComplex_steinerPointPlanar]
    apply mul_left_cancel₀ hd_ne
    rw [hray₂]; dsimp [L]; push_cast; field_simp [hd_ne]
  have hu₃ : planarToComplex (P₃ - S₁) = ((f₃ / d : ℝ) : ℂ) * 1 * L := by
    rw [map_sub, planarToComplex_steinerPointPlanar]
    apply mul_left_cancel₀ hd_ne
    rw [hray₃]; dsimp [L]; push_cast; field_simp [hd_ne]
  have hS₁P₁ : S₁ ≠ P₁ := by
    intro h; rw [h, sub_self, map_zero] at hu₁
    exact (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hf₁ hd_pos).ne')
      (by have := norm_thirdRoot 1; aesop)) hL_ne) hu₁.symm
  have hS₁P₂ : S₁ ≠ P₂ := by
    intro h; rw [h, sub_self, map_zero] at hu₂
    exact (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hf₂ hd_pos).ne')
      (by have := norm_thirdRoot 2; aesop)) hL_ne) hu₂.symm
  have hS₁P₃ : S₁ ≠ P₃ := by
    intro h; rw [h, sub_self, map_zero] at hu₃
    exact (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hf₃ hd_pos).ne')
      one_ne_zero) hL_ne) hu₃.symm
  have hsbtw_QS₁P₃ : Sbtw ℝ Q₁ S₁ P₃ := by
    set t : ℝ := (f₁ + f₂) / d
    have ht_pos : 0 < t := div_pos (add_pos hf₁ hf₂) hd_pos
    have ht_lt_one : t < 1 := (div_lt_one hd_pos).mpr (by linarith)
    have hQP₃ : z₃ - torricelliAuxComplex z₁ z₂ = L := by
      dsimp [L]; rw [torricelliAuxComplex_eq_neg_thirdRoot]; ring
    have hline : AffineMap.lineMap Q₁ P₃ t = S₁ := by
      apply planarToComplex.injective
      rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul,
        planarToComplex_torricelliAuxPoint, planarToComplex_steinerPointPlanar,
        Complex.real_smul, Complex.real_smul]
      apply mul_left_cancel₀ hd_ne
      have ht_d : (d : ℂ) * (t : ℂ) = ((f₁ + f₂ : ℝ) : ℂ) := by
        dsimp [t]; push_cast; field_simp [hd_ne]
      have hrayQ' : (d : ℂ) * (steinerPointComplex z₁ z₂ z₃ - torricelliAuxComplex z₁ z₂) =
          ((f₁ + f₂ : ℝ) : ℂ) * L := hrayQ
      push_cast
      linear_combination -hrayQ' + L * ht_d + (d : ℂ) * (t : ℂ) * hQP₃
    refine ⟨⟨t, ⟨ht_pos.le, ht_lt_one.le⟩, hline⟩, ?_, hS₁P₃⟩
    intro hS₁Q₁
    have h0 : steinerPointComplex z₁ z₂ z₃ - torricelliAuxComplex z₁ z₂ = 0 := by
      have hmap := congr_arg planarToComplex hS₁Q₁
      dsimp [S₁, Q₁] at hmap
      rw [planarToComplex_steinerPointPlanar, planarToComplex_torricelliAuxPoint] at hmap
      exact sub_eq_zero.mpr hmap
    have h0' : (d : ℂ) * (steinerPointComplex z₁ z₂ z₃ - torricelliAuxComplex z₁ z₂) =
        ((f₁ + f₂ : ℝ) : ℂ) * L := hrayQ
    rw [h0, mul_zero] at h0'
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (add_pos hf₁ hf₂).ne') hL_ne) h0'.symm
  have hcosph := steiner_cospherical_aux P₁ P₂ P₃ hL_ne
  have hc_e1 : starRingEnd ℂ (thirdRoot 1) = thirdRoot 2 := by
    rw [thirdRoot_eq_sixthRoot, ← sixthRoot_neg, thirdRoot_eq_sixthRoot]; rfl
  have hc_e2 : starRingEnd ℂ (thirdRoot 2) = thirdRoot 1 := by
    rw [thirdRoot_eq_sixthRoot, ← sixthRoot_neg, thirdRoot_eq_sixthRoot]; rfl
  have he2_sq : thirdRoot 2 * thirdRoot 2 = thirdRoot 1 := by
    rw [thirdRoot_eq_sixthRoot 2, ← sixthRoot_add_mod, thirdRoot_eq_sixthRoot 1]
    rfl
  have hang_S₁_12 : ∠ P₁ S₁ P₂ = 2 * Real.pi / 3 := by
    refine angle_eq_two_pi_div_three_of_complex_mul (div_pos hf₁ hd_pos) (div_pos hf₂ hd_pos)
      hL_ne (norm_thirdRoot 1) (norm_thirdRoot 2) ?_ hu₁ hu₂
    rw [hc_e1, he2_sq, thirdRoot_one]; simp; ring
  have hang_S₁_23 : ∠ P₂ S₁ P₃ = 2 * Real.pi / 3 := by
    refine angle_eq_two_pi_div_three_of_complex_mul (div_pos hf₂ hd_pos) (div_pos hf₃ hd_pos)
      hL_ne (norm_thirdRoot 2) norm_one ?_ hu₂ hu₃
    rw [hc_e2, mul_one, thirdRoot_one]; simp; ring
  have hang_S₁_31 : ∠ P₃ S₁ P₁ = 2 * Real.pi / 3 := by
    refine angle_eq_two_pi_div_three_of_complex_mul (div_pos hf₃ hd_pos) (div_pos hf₁ hd_pos)
      hL_ne norm_one (norm_thirdRoot 1) ?_ hu₃ hu₁
    rw [map_one, one_mul, thirdRoot_one]; simp; ring
  have hdist₁ : dist P₁ S₁ = (f₁ / d) * ‖L‖ := by
    rw [dist_eq_norm, ← norm_planarToComplex, hu₁, norm_mul, norm_mul,
      Complex.norm_of_nonneg (div_pos hf₁ hd_pos).le, norm_thirdRoot, mul_one]
  have hdist₂ : dist P₂ S₁ = (f₂ / d) * ‖L‖ := by
    rw [dist_eq_norm, ← norm_planarToComplex, hu₂, norm_mul, norm_mul,
      Complex.norm_of_nonneg (div_pos hf₂ hd_pos).le, norm_thirdRoot, mul_one]
  have hdist₃ : dist P₃ S₁ = (f₃ / d) * ‖L‖ := by
    rw [dist_eq_norm, ← norm_planarToComplex, hu₃, norm_mul, norm_mul,
      Complex.norm_of_nonneg (div_pos hf₃ hd_pos).le, norm_one, mul_one]
  have hlen_norm : dist P₁ S₁ + dist P₂ S₁ + dist P₃ S₁ = ‖L‖ := by
    rw [hdist₁, hdist₂, hdist₃]
    have hdiv : f₁ / d + f₂ / d + f₃ / d = 1 := by
      rw [← add_div, ← add_div, hsum, div_self hd_pos.ne']
    calc
      f₁ / d * ‖L‖ + f₂ / d * ‖L‖ + f₃ / d * ‖L‖ = (f₁ / d + f₂ / d + f₃ / d) * ‖L‖ := by ring
      _ = ‖L‖ := by rw [hdiv, one_mul]
  have hlen_Q : dist P₁ S₁ + dist P₂ S₁ + dist P₃ S₁ = dist Q₁ P₃ := by
    rw [hlen_norm, dist_torricelliAuxPoint_eq_norm_thirdRoot]
  have hopt : ∀ S : EuclideanSpace ℝ (Fin 2),
      dist P₁ S₁ + dist P₂ S₁ + dist P₃ S₁ ≤ dist P₁ S + dist P₂ S + dist P₃ S := by
    intro S
    rw [hlen_Q]
    have hd12_pos : 0 < dist P₁ P₂ := dist_pos.mpr hP₁P₂_ne
    have hptol_S := planar_mul_dist_le_mul_dist_add_mul_dist Q₁ P₁ S P₂
    have hQP₁ : dist Q₁ P₁ = dist P₁ P₂ := by rw [dist_comm, dist_left_torricelliAuxPoint]
    have hQP₂ : dist P₂ Q₁ = dist P₁ P₂ := dist_right_torricelliAuxPoint P₁ P₂
    rw [hQP₁, hQP₂, dist_comm S P₂] at hptol_S
    have hQS_le : dist Q₁ S ≤ dist P₁ S + dist P₂ S := by nlinarith
    have htri : dist Q₁ P₃ ≤ dist Q₁ S + dist S P₃ := dist_triangle Q₁ S P₃
    rw [dist_comm S P₃] at htri
    linarith
  exact ⟨⟨hS₁P₁, hS₁P₂, hS₁P₃⟩, ⟨hsbtw_QS₁P₃, hcosph⟩, ⟨hang_S₁_12, hang_S₁_23, hang_S₁_31⟩,
    ⟨hlen_Q, hlen_norm⟩, hopt⟩

/-- Concrete three-terminal length evaluation for `P₁ = (4, 4)`, `P₂ = (2, 1)`, `P₃ = (7, 1)`
(`\label{Ex0}`): `‖z₃ + ε₂ z₁ + ε₁ z₂‖ = √(28 + 15√3)`. -/
theorem length_example_three_terminals :
    let z₁ : ℂ := 4 + 4 * Complex.I
    let z₂ : ℂ := 2 + Complex.I
    let z₃ : ℂ := 7 + Complex.I
    ‖z₃ + thirdRoot 2 * z₁ + thirdRoot 1 * z₂‖ = Real.sqrt (28 + 15 * Real.sqrt 3) := by
  intro z₁ z₂ z₃
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : z₃ + thirdRoot 2 * z₁ + thirdRoot 1 * z₂ =
      ((4 + 3 * Real.sqrt 3 / 2 : ℝ) : ℂ) - Complex.I * ((3 / 2 + Real.sqrt 3 : ℝ) : ℂ) := by
    dsimp [z₁, z₂, z₃]; rw [thirdRoot_one, thirdRoot_two]
    apply Complex.ext <;> simp <;> ring
  rw [hval, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Complex.sq_norm,
    Complex.normSq_apply, Real.sq_sqrt (by positivity)]
  simp; nlinarith [hs3_sq]

/-- Exact complex Steiner point evaluation for `P₁ = (4, 4)`, `P₂ = (2, 1)`, `P₃ = (7, 1)`
(Section 6, item 1), confirming both the unsimplified radical quotient and the rationalized
denominator `218`. -/
theorem steinerPointComplex_example_three_terminals :
    let z₁ : ℂ := 4 + 4 * Complex.I
    let z₂ : ℂ := 2 + Complex.I
    let z₃ : ℂ := 7 + Complex.I
    steinerPointComplex z₁ z₂ z₃ =
      ((454 + 250 * Real.sqrt 3 : ℝ) + Complex.I * (262 + 150 * Real.sqrt 3 : ℝ)) /
        (112 + 60 * Real.sqrt 3 : ℝ) ∧
    steinerPointComplex z₁ z₂ z₃ =
      ((731 + 95 * Real.sqrt 3 : ℝ) / 218 : ℝ) +
        Complex.I * (((293 + 135 * Real.sqrt 3 : ℝ) / 218 : ℝ) : ℂ) := by
  intro z₁ z₂ z₃
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden_pos : (0 : ℝ) < 112 + 60 * Real.sqrt 3 := by positivity
  have hden_ne : ((112 + 60 * Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3_pos.ne'
  set L : ℂ := ((4 + 3 * Real.sqrt 3 / 2 : ℝ) : ℂ) - Complex.I * ((3 / 2 + Real.sqrt 3 : ℝ) : ℂ)
  have hL : z₃ + thirdRoot 2 * z₁ + thirdRoot 1 * z₂ = L := by
    dsimp [z₁, z₂, z₃, L]; rw [thirdRoot_one, thirdRoot_two]
    apply Complex.ext <;> simp <;> ring
  have hcL : starRingEnd ℂ L =
      ((4 + 3 * Real.sqrt 3 / 2 : ℝ) : ℂ) + Complex.I * ((3 / 2 + Real.sqrt 3 : ℝ) : ℂ) := by
    dsimp [L]
    rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hcL_ne : starRingEnd ℂ L ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    rw [hcL] at hre; simp at hre; linarith
  have hfirst : steinerPointComplex z₁ z₂ z₃ =
      ((454 + 250 * Real.sqrt 3 : ℝ) + Complex.I * (262 + 150 * Real.sqrt 3 : ℝ)) /
        (112 + 60 * Real.sqrt 3 : ℝ) := by
    rw [steinerPointComplex_def, hL]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hs3_ne hcL_ne) hden_ne)
    field_simp [hs3_ne, hcL_ne, hden_ne]
    have hs3_csq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by exact_mod_cast hs3_sq
    have hs3_ccube : ((Real.sqrt 3 : ℂ)) ^ 3 = (Real.sqrt 3 : ℂ) * 3 := by
      calc ((Real.sqrt 3 : ℂ)) ^ 3 = (Real.sqrt 3 : ℂ) * ((Real.sqrt 3 : ℂ)) ^ 2 := by ring
        _ = (Real.sqrt 3 : ℂ) * 3 := by rw [hs3_csq]
    have hI3 : Complex.I ^ 3 = -Complex.I := by simp [pow_three]
    have hI4 : Complex.I ^ 4 = 1 := by simp
    rw [hcL]; dsimp [z₁, z₂, L]; rw [thirdRoot_one, thirdRoot_two]
    simp only [map_add, map_mul, Complex.conj_I, map_ofNat]
    push_cast
    ring_nf
    simp only [hs3_csq, hs3_ccube, Complex.I_sq, hI3, hI4]
    ring
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  apply mul_left_cancel₀ (mul_ne_zero hden_ne (by norm_num : (218 : ℂ) ≠ 0))
  field_simp [hden_ne]
  apply Complex.ext <;> simp <;> nlinarith [hs3_sq]

/-- Counterexample witnessing the source erratum in Section 6, item 1 of `arXiv:2102.03303v1`:
for `P₁ = (4, 4)`, `P₂ = (2, 1)`, `P₃ = (7, 1)`, the Steiner point does not equal the expression
printed with denominator `1703`. -/
theorem steinerPointComplex_example_three_terminals_ne_printed_denom :
    let z₁ : ℂ := 4 + 4 * Complex.I
    let z₂ : ℂ := 2 + Complex.I
    let z₃ : ℂ := 7 + Complex.I
    steinerPointComplex z₁ z₂ z₃ ≠
      ((731 + 95 * Real.sqrt 3 : ℝ) / 1703 : ℝ) +
        Complex.I * (((293 + 135 * Real.sqrt 3 : ℝ) / 1703 : ℝ) : ℂ) := by
  intro z₁ z₂ z₃ h
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have heq := (steinerPointComplex_example_three_terminals.2).symm.trans h
  have hre := congr_arg Complex.re heq
  simp at hre; linarith

/-! ### Four-Terminal Melzak Complex Length Identities -/

/-- Complex difference identity for `q₁ = torricelliAuxComplex z₁ z₂` and
`q₂ = torricelliAuxComplex z₃ z₄` in terms of `sixthRoot` and `thirdRoot`. -/
theorem torricelliAuxComplex_sub_eq (z₁ z₂ z₃ z₄ : ℂ) :
    torricelliAuxComplex z₁ z₂ - torricelliAuxComplex z₃ z₄ =
      sixthRoot 1 * z₁ + sixthRoot 5 * z₂ + sixthRoot 4 * z₃ + sixthRoot 2 * z₄ ∧
    torricelliAuxComplex z₁ z₂ - torricelliAuxComplex z₃ z₄ =
      thirdRoot 2 * (z₃ - z₁) + thirdRoot 1 * (z₄ - z₂) := by
  constructor
  · rw [torricelliAuxComplex_def, torricelliAuxComplex_def, sixthRoot_one, sixthRoot_five,
      sixthRoot_four, sixthRoot_two]; ring
  · rw [torricelliAuxComplex_eq_neg_thirdRoot, torricelliAuxComplex_eq_neg_thirdRoot]; ring

/-- Equivalent four-terminal complex norm formulas (`\label{St41}`):
`‖q₁ - q₂‖ = ‖(z₁ - z₃) + (z₂ - z₄) ε₂‖ = ‖(z₂ - z₄) + (z₁ - z₃) ε₁‖`. -/
theorem norm_torricelliAuxComplex_sub_eq (z₁ z₂ z₃ z₄ : ℂ) :
    ‖torricelliAuxComplex z₁ z₂ - torricelliAuxComplex z₃ z₄‖ =
      ‖(z₁ - z₃) + (z₂ - z₄) * thirdRoot 2‖ ∧
    ‖torricelliAuxComplex z₁ z₂ - torricelliAuxComplex z₃ z₄‖ =
      ‖(z₂ - z₄) + (z₁ - z₃) * thirdRoot 1‖ := by
  rw [(torricelliAuxComplex_sub_eq z₁ z₂ z₃ z₄).2]
  have he12 : thirdRoot 1 * thirdRoot 2 = 1 := thirdRoot_one_mul_thirdRoot_two
  have he1_sq : thirdRoot 1 * thirdRoot 1 = thirdRoot 2 := by
    calc
      thirdRoot 1 * thirdRoot 1 = thirdRoot 1 ^ 3 * thirdRoot 2 := by
        linear_combination -(thirdRoot 1 ^ 2) * he12
      _ = thirdRoot 2 := by rw [thirdRoot_pow_three, one_mul]
  have he2_sq : thirdRoot 2 * thirdRoot 2 = thirdRoot 1 := by
    calc
      thirdRoot 2 * thirdRoot 2 = thirdRoot 2 ^ 3 * thirdRoot 1 := by
        linear_combination -(thirdRoot 2 ^ 2) * he12
      _ = thirdRoot 1 := by rw [thirdRoot_pow_three, one_mul]
  constructor
  · have hmul : -(thirdRoot 1) * (thirdRoot 2 * (z₃ - z₁) + thirdRoot 1 * (z₄ - z₂)) =
        (z₁ - z₃) + (z₂ - z₄) * thirdRoot 2 := by
      linear_combination (z₁ - z₃) * he12 - (z₄ - z₂) * he1_sq
    rw [← hmul, norm_mul, norm_neg, norm_thirdRoot, one_mul]
  · have hmul : -(thirdRoot 2) * (thirdRoot 2 * (z₃ - z₁) + thirdRoot 1 * (z₄ - z₂)) =
        (z₂ - z₄) + (z₁ - z₃) * thirdRoot 1 := by
      linear_combination (z₂ - z₄) * he12 - (z₃ - z₁) * he2_sq
    rw [← hmul, norm_mul, norm_neg, norm_thirdRoot, one_mul]

/-- Planar Euclidean distance between `torricelliAuxPoint P₁ P₂` and `torricelliAuxPoint P₃ P₄`
equals `‖(z₁ - z₃) + (z₂ - z₄) * thirdRoot 2‖` and `‖(z₂ - z₄) + (z₁ - z₃) * thirdRoot 1‖`. -/
theorem dist_torricelliAuxPoint_torricelliAuxPoint (P₁ P₂ P₃ P₄ : EuclideanSpace ℝ (Fin 2)) :
    dist (torricelliAuxPoint P₁ P₂) (torricelliAuxPoint P₃ P₄) =
      ‖(planarToComplex P₁ - planarToComplex P₃) +
          (planarToComplex P₂ - planarToComplex P₄) * thirdRoot 2‖ ∧
    dist (torricelliAuxPoint P₁ P₂) (torricelliAuxPoint P₃ P₄) =
      ‖(planarToComplex P₂ - planarToComplex P₄) +
          (planarToComplex P₁ - planarToComplex P₃) * thirdRoot 1‖ := by
  rw [← dist_planarToComplex, planarToComplex_torricelliAuxPoint,
    planarToComplex_torricelliAuxPoint, dist_eq_norm]
  exact norm_torricelliAuxComplex_sub_eq _ _ _ _

/-- Alternative four-terminal topology complex norm identity (pairing `(z₄, z₁)` and `(z₂, z₃)`):
`‖torricelliAuxComplex z₄ z₁ - torricelliAuxComplex z₂ z₃‖ =
‖(z₁ - z₃) + (z₄ - z₂) * thirdRoot 1‖`. -/
theorem norm_torricelliAuxComplex_alt_eq (z₁ z₂ z₃ z₄ : ℂ) :
    ‖torricelliAuxComplex z₄ z₁ - torricelliAuxComplex z₂ z₃‖ =
      ‖(z₁ - z₃) + (z₄ - z₂) * thirdRoot 1‖ :=
  (norm_torricelliAuxComplex_sub_eq z₄ z₁ z₂ z₃).2

/-- Concrete four-terminal length evaluation for `P₁ = (2, 6)`, `P₂ = (1, 1)`, `P₃ = (9, 2)`,
`P₄ = (6, 7)` (`\label{Ex1}`): `‖(z₁ - z₃) + (z₂ - z₄) * thirdRoot 2‖ = √(115 + 62√3)`. -/
theorem length_example_four_terminals :
    let z₁ : ℂ := 2 + 6 * Complex.I
    let z₂ : ℂ := 1 + Complex.I
    let z₃ : ℂ := 9 + 2 * Complex.I
    let z₄ : ℂ := 6 + 7 * Complex.I
    ‖(z₁ - z₃) + (z₂ - z₄) * thirdRoot 2‖ = Real.sqrt (115 + 62 * Real.sqrt 3) := by
  intro z₁ z₂ z₃ z₄
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : (z₁ - z₃) + (z₂ - z₄) * thirdRoot 2 =
      ((-9 / 2 - 3 * Real.sqrt 3 : ℝ) : ℂ) + Complex.I * ((7 + 5 * Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    dsimp [z₁, z₂, z₃, z₄]; rw [thirdRoot_two]
    apply Complex.ext <;> simp <;> ring
  rw [hval, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Complex.sq_norm,
    Complex.normSq_apply, Real.sq_sqrt (by positivity)]
  simp; nlinarith [hs3_sq]

end Papers.arxiv_2102_03303

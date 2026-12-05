module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Munshi, Rongwei Yang, "Maxwell's
   Equations in Complex Variables", arXiv:2101.09534, https://arxiv.org/abs/2101.09534. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Spacetime Coordinates, Identification $\mathbb{R}^4 \simeq \mathbb{C}^2$, and Wirtinger Operators

This module establishes the coordinate identification $\mathbb{R}^4 \simeq \mathbb{C}^2$, real and
complex partial differential operators ($\partial_1, \partial_2, \bar{\partial}_1,
\bar{\partial}_2$), symmetry of mixed second partial derivatives, holomorphy/conjugate-holomorphy
predicates, the Euclidean Laplacian $\nabla^2$, and the complex form of the Minkowski d'Alembertian
$\Box$.

## Main declarations

- `Spacetime`, `C2`, `Vec3R`, `Vec3C`: canonical Euclidean carriers for $\mathbb{R}^4$,
  $\mathbb{C}^2$, $\mathbb{R}^3$, and $\mathbb{C}^3$.
- `spacetimeToC2`: the $\mathbb{R}$-linear isometric equivalence
  $(x_0, x_1, x_2, x_3) \mapsto (x_0 + i x_1, x_2 + i x_3)$ between `Spacetime` and `C2`.
- `dx0Op`, `dx1Op`, `dx2Op`, `dx3Op`: real coordinate partial derivative operators on `C2 → ℂ`.
- `del1`, `del2`, `delBar1`, `delBar2`: complex Wirtinger partial derivative operators built on
  `TauCeti.wirtingerDeriv` and `TauCeti.conjWirtingerDeriv`.
- `IsHolomorphicC2`, `IsAntiHolomorphicC2`, `IsRealPotential`: holomorphy, conjugate-holomorphy,
  and reality conditions on potential coefficient functions.
- `euclLaplacian`, `IsEuclHarmonic`, `dAlembertReal`, `dAlembert`, `IsMHarmonic`: Euclidean
  Laplacian $\nabla^2$ and Minkowski d'Alembertian $\Box$.
- `dAlembertReal_eq_dAlembert`: complex-variable expression
  $\Box = 2(\partial_1^2 + \bar{\partial}_1^2 - 2\partial_2\bar{\partial}_2)$.

## Source correspondence

- `main.tex` (`arXiv:2101.09534`):
  - Section 1 & Section 2 (`\mathbb{R}^4 \simeq \mathbb{C}^2`): `Spacetime`, `C2`,
    `spacetimeToC2`, `e0`, `e1`, `e2`, `e3`, `ez1`, `ez2`.
  - Section 2.1 (`\bar{\partial} f = 0`, holomorphic / conjugate-holomorphic functions):
    `del1`, `del2`, `delBar1`, `delBar2`, `IsHolomorphicC2`, `IsAntiHolomorphicC2`.
  - Section 4.1 (`\nabla^2 := 4(\partial_1\bar{\partial}_1 + \partial_2\bar{\partial}_2)`):
    `euclLaplacian`, `euclLaplacian_eq_real`, `IsEuclHarmonic`.
  - Section 4.2, Equations `(4.20)`–`(4.22)` & Lemma 4.8 (`\label{eq:3.19b}`–`\label{eq:3.19d}`):
    `del1_eq`, `delBar1_eq`, `del2_eq`, `delBar2_eq`, `dAlembertReal`, `dAlembert`,
    `dAlembertReal_eq_dAlembert`, `IsMHarmonic`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate
open scoped ContDiff

namespace Papers.arxiv_2101_09534

/-! ### 1. Canonical Carriers and the Identification $\mathbb{R}^4 \simeq \mathbb{C}^2$ -/

section Carriers

/-- Four-dimensional real spacetime $\mathbb{R}^4$ with coordinates $(x_0, x_1, x_2, x_3)$. -/
abbrev Spacetime : Type := EuclideanSpace ℝ (Fin 4)

/-- Two-dimensional complex coordinate space $\mathbb{C}^2$ with coordinates $(z_1, z_2)$. -/
abbrev C2 : Type := EuclideanSpace ℂ (Fin 2)

/-- Three-dimensional real spatial vector space $\mathbb{R}^3$. -/
abbrev Vec3R : Type := Fin 3 → ℝ

/-- Three-dimensional complex spatial vector space $\mathbb{C}^3$. -/
abbrev Vec3C : Type := Fin 3 → ℂ

/-- Construct a spacetime point $(x_0, x_1, x_2, x_3) \in \mathbb{R}^4$. -/
def spacetimePt (x₀ x₁ x₂ x₃ : ℝ) : Spacetime := WithLp.toLp 2 ![x₀, x₁, x₂, x₃]

/-- Construct a point $(z_1, z_2) \in \mathbb{C}^2$. -/
def c2Pt (z₁ z₂ : ℂ) : C2 := WithLp.toLp 2 ![z₁, z₂]

/-- Real coordinate $x_0 = c t$ (with $c = 1$). -/
def x0 (x : Spacetime) : ℝ := x.ofLp 0

/-- Real spatial coordinate $x_1$. -/
def x1 (x : Spacetime) : ℝ := x.ofLp 1

/-- Real spatial coordinate $x_2$. -/
def x2 (x : Spacetime) : ℝ := x.ofLp 2

/-- Real spatial coordinate $x_3$. -/
def x3 (x : Spacetime) : ℝ := x.ofLp 3

/-- First complex coordinate $z_1 = x_0 + i x_1$. -/
def z1 (z : C2) : ℂ := z.ofLp 0

/-- Second complex coordinate $z_2 = x_2 + i x_3$. -/
def z2 (z : C2) : ℂ := z.ofLp 1

@[simp, grind =] theorem x0_spacetimePt (a b c d : ℝ) : x0 (spacetimePt a b c d) = a := rfl
@[simp, grind =] theorem x1_spacetimePt (a b c d : ℝ) : x1 (spacetimePt a b c d) = b := rfl
@[simp, grind =] theorem x2_spacetimePt (a b c d : ℝ) : x2 (spacetimePt a b c d) = c := rfl
@[simp, grind =] theorem x3_spacetimePt (a b c d : ℝ) : x3 (spacetimePt a b c d) = d := rfl
@[simp, grind =] theorem z1_c2Pt (w₁ w₂ : ℂ) : z1 (c2Pt w₁ w₂) = w₁ := rfl
@[simp, grind =] theorem z2_c2Pt (w₁ w₂ : ℂ) : z2 (c2Pt w₁ w₂) = w₂ := rfl

@[simp] theorem z1_add (u v : C2) : z1 (u + v) = z1 u + z1 v := rfl
@[simp] theorem z1_sub (u v : C2) : z1 (u - v) = z1 u - z1 v := rfl
@[simp] theorem z1_neg (u : C2) : z1 (-u) = -z1 u := rfl
@[simp] theorem z1_zero : z1 (0 : C2) = 0 := rfl
@[simp] theorem z1_smul_real (r : ℝ) (u : C2) : z1 (r • u) = (r : ℂ) * z1 u := by
  simp [z1, real_smul]
@[simp] theorem z1_smul_complex (c : ℂ) (u : C2) : z1 (c • u) = c * z1 u := rfl

@[simp] theorem z2_add (u v : C2) : z2 (u + v) = z2 u + z2 v := rfl
@[simp] theorem z2_sub (u v : C2) : z2 (u - v) = z2 u - z2 v := rfl
@[simp] theorem z2_neg (u : C2) : z2 (-u) = -z2 u := rfl
@[simp] theorem z2_zero : z2 (0 : C2) = 0 := rfl
@[simp] theorem z2_smul_real (r : ℝ) (u : C2) : z2 (r • u) = (r : ℂ) * z2 u := by
  simp [z2, real_smul]
@[simp] theorem z2_smul_complex (c : ℂ) (u : C2) : z2 (c • u) = c * z2 u := rfl

/-- Standard unit tangent vector $\partial/\partial x_0$ in `Spacetime`. -/
def e0 : Spacetime := spacetimePt 1 0 0 0

/-- Standard unit tangent vector $\partial/\partial x_1$ in `Spacetime`. -/
def e1 : Spacetime := spacetimePt 0 1 0 0

/-- Standard unit tangent vector $\partial/\partial x_2$ in `Spacetime`. -/
def e2 : Spacetime := spacetimePt 0 0 1 0

/-- Standard unit tangent vector $\partial/\partial x_3$ in `Spacetime`. -/
def e3 : Spacetime := spacetimePt 0 0 0 1

/-- First standard complex coordinate vector $(1, 0) \in \mathbb{C}^2$. -/
def ez1 : C2 := c2Pt 1 0

/-- Second standard complex coordinate vector $(0, 1) \in \mathbb{C}^2$. -/
def ez2 : C2 := c2Pt 0 1

/-- Definitional unfolding for `c2Pt`. -/
theorem c2Pt_def (z₁ z₂ : ℂ) : c2Pt z₁ z₂ = WithLp.toLp 2 ![z₁, z₂] := rfl

/-- Definitional unfolding for `z1`. -/
theorem z1_def (z : C2) : z1 z = z.ofLp 0 := rfl

/-- Definitional unfolding for `z2`. -/
theorem z2_def (z : C2) : z2 z = z.ofLp 1 := rfl

/-- Definitional unfolding for `ez1`. -/
theorem ez1_def : ez1 = c2Pt 1 0 := rfl

/-- Definitional unfolding for `ez2`. -/
theorem ez2_def : ez2 = c2Pt 0 1 := rfl

@[simp] theorem z1_ez1 : z1 ez1 = 1 := rfl
@[simp] theorem z1_ez2 : z1 ez2 = 0 := rfl
@[simp] theorem z2_ez1 : z2 ez1 = 0 := rfl
@[simp] theorem z2_ez2 : z2 ez2 = 1 := rfl

/-- The canonical $\mathbb{R}$-linear isometric equivalence $\mathbb{R}^4 \simeq \mathbb{C}^2$
sending $(x_0, x_1, x_2, x_3) \mapsto (x_0 + i x_1, x_2 + i x_3)$. -/
def spacetimeToC2 : Spacetime ≃ₗᵢ[ℝ] C2 where
  toFun x :=
    c2Pt ((x0 x : ℂ) + Complex.I * (x1 x : ℂ)) ((x2 x : ℂ) + Complex.I * (x3 x : ℂ))
  invFun z := spacetimePt (z1 z).re (z1 z).im (z2 z).re (z2 z).im
  left_inv x := by
    ext i
    fin_cases i <;> simp [spacetimePt, c2Pt, x0, x1, x2, x3, z1, z2]
  right_inv z := by
    ext i
    fin_cases i <;>
      · suffices (z.ofLp _).re + Complex.I * (z.ofLp _).im = z.ofLp _ by
          simpa [spacetimePt, c2Pt, x0, x1, x2, x3, z1, z2] using this
        rw [mul_comm Complex.I]
        exact Complex.re_add_im _
  map_add' x y := by
    ext i
    fin_cases i <;>
      simp [c2Pt, x0, x1, x2, x3] <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;>
      simp [c2Pt, x0, x1, x2, x3] <;> ring
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_four]
    dsimp only
    simp only [c2Pt, x0, x1, x2, x3, Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, sq]
    ring

@[simp] theorem spacetimeToC2_apply (x : Spacetime) :
    spacetimeToC2 x =
      c2Pt ((x0 x : ℂ) + Complex.I * (x1 x : ℂ)) ((x2 x : ℂ) + Complex.I * (x3 x : ℂ)) := rfl

theorem spacetimeToC2_e0 : spacetimeToC2 e0 = ez1 := by
  ext i; fin_cases i <;> simp [e0, ez1, spacetimePt, c2Pt, x0, x1, x2, x3]

theorem spacetimeToC2_e1 : spacetimeToC2 e1 = Complex.I • ez1 := by
  ext i; fin_cases i <;> simp [e1, ez1, spacetimePt, c2Pt, x0, x1, x2, x3]

theorem spacetimeToC2_e2 : spacetimeToC2 e2 = ez2 := by
  ext i; fin_cases i <;> simp [e2, ez2, spacetimePt, c2Pt, x0, x1, x2, x3]

theorem spacetimeToC2_e3 : spacetimeToC2 e3 = Complex.I • ez2 := by
  ext i; fin_cases i <;> simp [e3, ez2, spacetimePt, c2Pt, x0, x1, x2, x3]

theorem z1_spacetimeToC2 (x : Spacetime) :
    z1 (spacetimeToC2 x) = (x0 x : ℂ) + Complex.I * (x1 x : ℂ) := rfl

theorem z2_spacetimeToC2 (x : Spacetime) :
    z2 (spacetimeToC2 x) = (x2 x : ℂ) + Complex.I * (x3 x : ℂ) := rfl

/-- Decomposition of any vector `v : C2` in the real basis `{ez1, I • ez1, ez2, I • ez2}`. -/
theorem c2_eq_real_basis (v : C2) :
    v = (z1 v).re • ez1 + (z1 v).im • (Complex.I • ez1) +
      (z2 v).re • ez2 + (z2 v).im • (Complex.I • ez2) := by
  ext i
  fin_cases i
  · simp [z1, ez1, ez2, c2Pt]
  · simp [z2, ez1, ez2, c2Pt]

/-- Decomposition of any vector `v : C2` in the complex basis `{ez1, ez2}`. -/
theorem c2_eq_complex_basis (v : C2) : v = z1 v • ez1 + z2 v • ez2 := by
  ext i
  fin_cases i <;> simp [z1, z2, ez1, ez2, c2Pt]

end Carriers

/-! ### 2. Real and Complex Partial Differential Operators on `C2` -/

section PartialDerivatives

/-- Real directional derivative $\partial f / \partial x_0$ on `C2 → ℂ`. -/
def dx0Op (f : C2 → ℂ) (z : C2) : ℂ := fderiv ℝ f z ez1

/-- Real directional derivative $\partial f / \partial x_1$ on `C2 → ℂ`. -/
def dx1Op (f : C2 → ℂ) (z : C2) : ℂ := fderiv ℝ f z (Complex.I • ez1)

/-- Real directional derivative $\partial f / \partial x_2$ on `C2 → ℂ`. -/
def dx2Op (f : C2 → ℂ) (z : C2) : ℂ := fderiv ℝ f z ez2

/-- Real directional derivative $\partial f / \partial x_3$ on `C2 → ℂ`. -/
def dx3Op (f : C2 → ℂ) (z : C2) : ℂ := fderiv ℝ f z (Complex.I • ez2)

theorem dx0Op_apply (f : C2 → ℂ) (z : C2) : dx0Op f z = fderiv ℝ f z ez1 := rfl
theorem dx1Op_apply (f : C2 → ℂ) (z : C2) : dx1Op f z = fderiv ℝ f z (Complex.I • ez1) := rfl
theorem dx2Op_apply (f : C2 → ℂ) (z : C2) : dx2Op f z = fderiv ℝ f z ez2 := rfl
theorem dx3Op_apply (f : C2 → ℂ) (z : C2) : dx3Op f z = fderiv ℝ f z (Complex.I • ez2) := rfl

/-- Wirtinger partial derivative $\partial_1 f = \partial f / \partial z_1$. -/
def del1 (f : C2 → ℂ) (z : C2) : ℂ := TauCeti.wirtingerDeriv f z ez1

/-- Wirtinger partial derivative $\partial_2 f = \partial f / \partial z_2$. -/
def del2 (f : C2 → ℂ) (z : C2) : ℂ := TauCeti.wirtingerDeriv f z ez2

/-- Conjugate Wirtinger partial derivative $\bar{\partial}_1 f = \partial f / \partial \bar{z}_1$.
-/
def delBar1 (f : C2 → ℂ) (z : C2) : ℂ := TauCeti.conjWirtingerDeriv f z ez1

/-- Conjugate Wirtinger partial derivative $\bar{\partial}_2 f = \partial f / \partial \bar{z}_2$.
-/
def delBar2 (f : C2 → ℂ) (z : C2) : ℂ := TauCeti.conjWirtingerDeriv f z ez2

theorem del1_apply (f : C2 → ℂ) (z : C2) : del1 f z = TauCeti.wirtingerDeriv f z ez1 := rfl
theorem del2_apply (f : C2 → ℂ) (z : C2) : del2 f z = TauCeti.wirtingerDeriv f z ez2 := rfl
theorem delBar1_apply (f : C2 → ℂ) (z : C2) :
    delBar1 f z = TauCeti.conjWirtingerDeriv f z ez1 := rfl
theorem delBar2_apply (f : C2 → ℂ) (z : C2) :
    delBar2 f z = TauCeti.conjWirtingerDeriv f z ez2 := rfl

/-- Equation `(4.21)` (`\label{eq:3.19c}`):
$\partial_1 = \frac{1}{2}(\partial_{x_0} - i \partial_{x_1})$. -/
theorem del1_eq (f : C2 → ℂ) (z : C2) :
    del1 f z = (dx0Op f z - Complex.I * dx1Op f z) / 2 := by
  rw [del1, TauCeti.wirtingerDeriv_apply, dx0Op, dx1Op, smul_eq_mul, smul_eq_mul]
  ring

/-- Equation `(4.21)` (`\label{eq:3.19c}`):
$\bar{\partial}_1 = \frac{1}{2}(\partial_{x_0} + i \partial_{x_1})$. -/
theorem delBar1_eq (f : C2 → ℂ) (z : C2) :
    delBar1 f z = (dx0Op f z + Complex.I * dx1Op f z) / 2 := by
  rw [delBar1, TauCeti.conjWirtingerDeriv_apply, dx0Op, dx1Op, smul_eq_mul, smul_eq_mul]
  ring

/-- Equation `(4.21)` (`\label{eq:3.19c}`):
$\partial_2 = \frac{1}{2}(\partial_{x_2} - i \partial_{x_3})$. -/
theorem del2_eq (f : C2 → ℂ) (z : C2) :
    del2 f z = (dx2Op f z - Complex.I * dx3Op f z) / 2 := by
  rw [del2, TauCeti.wirtingerDeriv_apply, dx2Op, dx3Op, smul_eq_mul, smul_eq_mul]
  ring

/-- Equation `(4.21)` (`\label{eq:3.19c}`):
$\bar{\partial}_2 = \frac{1}{2}(\partial_{x_2} + i \partial_{x_3})$. -/
theorem delBar2_eq (f : C2 → ℂ) (z : C2) :
    delBar2 f z = (dx2Op f z + Complex.I * dx3Op f z) / 2 := by
  rw [delBar2, TauCeti.conjWirtingerDeriv_apply, dx2Op, dx3Op, smul_eq_mul, smul_eq_mul]
  ring

theorem dx0Op_eq_del (f : C2 → ℂ) (z : C2) : dx0Op f z = del1 f z + delBar1 f z := by
  rw [del1_eq, delBar1_eq]; ring

theorem dx1Op_eq_del (f : C2 → ℂ) (z : C2) :
    dx1Op f z = Complex.I * (del1 f z - delBar1 f z) := by
  rw [del1_eq, delBar1_eq]
  linear_combination Complex.I_sq * dx1Op f z

theorem dx2Op_eq_del (f : C2 → ℂ) (z : C2) : dx2Op f z = del2 f z + delBar2 f z := by
  rw [del2_eq, delBar2_eq]; ring

theorem dx3Op_eq_del (f : C2 → ℂ) (z : C2) :
    dx3Op f z = Complex.I * (del2 f z - delBar2 f z) := by
  rw [del2_eq, delBar2_eq]
  linear_combination Complex.I_sq * dx3Op f z

/-- Total real differential expressed in Wirtinger partial derivatives:
$Df(z)(v) = \partial_1 f(z) v_1 + \partial_2 f(z) v_2 + \bar{\partial}_1 f(z) \bar{v}_1 +
\bar{\partial}_2 f(z) \bar{v}_2$. -/
theorem fderiv_apply_eq_wirtinger (f : C2 → ℂ) (z : C2) (v : C2) :
    fderiv ℝ f z v = del1 f z * z1 v + del2 f z * z2 v +
      delBar1 f z * star (z1 v) + delBar2 f z * star (z2 v) := by
  have h1 : fderiv ℝ f z v =
      TauCeti.wirtingerDeriv f z v + TauCeti.conjWirtingerDeriv f z v := by
    rw [← TauCeti.wirtingerDeriv_add_conjWirtingerDeriv f z v]
  rw [h1]
  conv_lhs => rw [c2_eq_complex_basis v]
  rw [map_add, map_add, map_smul, map_smul, map_smulₛₗ, map_smulₛₗ,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp only [del1, del2, delBar1, delBar2, Complex.star_def]
  ring

/-! #### Linearity and Conjugation Identities -/

section Linearity

variable {f g : C2 → ℂ} {z : C2}

theorem dx0Op_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx0Op (fun y ↦ f y + g y) z = dx0Op f z + dx0Op g z := by
  simp [dx0Op, fderiv_fun_add hf hg]

theorem dx1Op_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx1Op (fun y ↦ f y + g y) z = dx1Op f z + dx1Op g z := by
  simp [dx1Op, fderiv_fun_add hf hg]

theorem dx2Op_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx2Op (fun y ↦ f y + g y) z = dx2Op f z + dx2Op g z := by
  simp [dx2Op, fderiv_fun_add hf hg]

theorem dx3Op_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx3Op (fun y ↦ f y + g y) z = dx3Op f z + dx3Op g z := by
  simp [dx3Op, fderiv_fun_add hf hg]

theorem del1_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    del1 (fun y ↦ f y + g y) z = del1 f z + del1 g z := by
  simp only [del1_eq, dx0Op_add hf hg, dx1Op_add hf hg]; ring

theorem del2_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    del2 (fun y ↦ f y + g y) z = del2 f z + del2 g z := by
  simp only [del2_eq, dx2Op_add hf hg, dx3Op_add hf hg]; ring

theorem delBar1_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    delBar1 (fun y ↦ f y + g y) z = delBar1 f z + delBar1 g z := by
  simp only [delBar1_eq, dx0Op_add hf hg, dx1Op_add hf hg]; ring

theorem delBar2_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    delBar2 (fun y ↦ f y + g y) z = delBar2 f z + delBar2 g z := by
  simp only [delBar2_eq, dx2Op_add hf hg, dx3Op_add hf hg]; ring

theorem del1_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    del1 (fun y ↦ f y - g y) z = del1 f z - del1 g z := by
  simp only [del1_eq, dx0Op, dx1Op, fderiv_fun_sub hf hg, sub_apply]; ring

theorem del2_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    del2 (fun y ↦ f y - g y) z = del2 f z - del2 g z := by
  simp only [del2_eq, dx2Op, dx3Op, fderiv_fun_sub hf hg, sub_apply]; ring

theorem delBar1_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    delBar1 (fun y ↦ f y - g y) z = delBar1 f z - delBar1 g z := by
  simp only [delBar1_eq, dx0Op, dx1Op, fderiv_fun_sub hf hg, sub_apply]; ring

theorem delBar2_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    delBar2 (fun y ↦ f y - g y) z = delBar2 f z - delBar2 g z := by
  simp only [delBar2_eq, dx2Op, dx3Op, fderiv_fun_sub hf hg, sub_apply]; ring

theorem del1_const_smul (c : ℂ) (hf : DifferentiableAt ℝ f z) :
    del1 (fun y ↦ c * f y) z = c * del1 f z := by
  have h : (fun y ↦ c * f y) = fun y ↦ c • f y := rfl
  simp only [del1_eq, dx0Op, dx1Op, h, fderiv_fun_const_smul hf c,
    smul_apply, smul_eq_mul]; ring

theorem del2_const_smul (c : ℂ) (hf : DifferentiableAt ℝ f z) :
    del2 (fun y ↦ c * f y) z = c * del2 f z := by
  have h : (fun y ↦ c * f y) = fun y ↦ c • f y := rfl
  simp only [del2_eq, dx2Op, dx3Op, h, fderiv_fun_const_smul hf c,
    smul_apply, smul_eq_mul]; ring

theorem delBar1_const_smul (c : ℂ) (hf : DifferentiableAt ℝ f z) :
    delBar1 (fun y ↦ c * f y) z = c * delBar1 f z := by
  have h : (fun y ↦ c * f y) = fun y ↦ c • f y := rfl
  simp only [delBar1_eq, dx0Op, dx1Op, h, fderiv_fun_const_smul hf c,
    smul_apply, smul_eq_mul]; ring

theorem delBar2_const_smul (c : ℂ) (hf : DifferentiableAt ℝ f z) :
    delBar2 (fun y ↦ c * f y) z = c * delBar2 f z := by
  have h : (fun y ↦ c * f y) = fun y ↦ c • f y := rfl
  simp only [delBar2_eq, dx2Op, dx3Op, h, fderiv_fun_const_smul hf c,
    smul_apply, smul_eq_mul]; ring

@[simp] theorem del1_const (c : ℂ) (z : C2) : del1 (fun _ ↦ c) z = 0 := by
  simp [del1_eq, dx0Op, dx1Op]

@[simp] theorem del2_const (c : ℂ) (z : C2) : del2 (fun _ ↦ c) z = 0 := by
  simp [del2_eq, dx2Op, dx3Op]

@[simp] theorem delBar1_const (c : ℂ) (z : C2) : delBar1 (fun _ ↦ c) z = 0 := by
  simp [delBar1_eq, dx0Op, dx1Op]

@[simp] theorem delBar2_const (c : ℂ) (z : C2) : delBar2 (fun _ ↦ c) z = 0 := by
  simp [delBar2_eq, dx2Op, dx3Op]

private lemma fderiv_star_apply (hf : DifferentiableAt ℝ f z) (w : C2) :
    fderiv ℝ (fun y ↦ star (f y)) z w = star (fderiv ℝ f z w) := by
  have hc : HasFDerivAt (fun y ↦ star (f y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z)) z :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp z hf.hasFDerivAt
  rw [hc.fderiv]; rfl

/-- Complex conjugation swaps $\partial_k$ and $\bar{\partial}_k$:
$\partial_k \bar{f} = \overline{\bar{\partial}_k f}$ and
$\bar{\partial}_k \bar{f} = \overline{\partial_k f}$. -/
theorem del1_conj (hf : DifferentiableAt ℝ f z) :
    del1 (fun y ↦ star (f y)) z = star (delBar1 f z) := by
  rw [del1_eq, delBar1_eq]
  simp only [dx0Op, dx1Op, fderiv_star_apply hf]
  simp only [star_div₀, star_add, star_mul, Complex.star_def, Complex.conj_I, map_ofNat]
  norm_num
  ring

theorem delBar1_conj (hf : DifferentiableAt ℝ f z) :
    delBar1 (fun y ↦ star (f y)) z = star (del1 f z) := by
  have hstar : DifferentiableAt ℝ (fun y ↦ star (f y)) z :=
    (Complex.conjCLE.toContinuousLinearMap.differentiableAt).comp z hf
  have h := del1_conj hstar
  simp only [star_star] at h
  have h' := congr_arg star h
  simp only [star_star] at h'
  exact h'.symm

theorem del2_conj (hf : DifferentiableAt ℝ f z) :
    del2 (fun y ↦ star (f y)) z = star (delBar2 f z) := by
  rw [del2_eq, delBar2_eq]
  simp only [dx2Op, dx3Op, fderiv_star_apply hf]
  simp only [star_div₀, star_add, star_mul, Complex.star_def, Complex.conj_I, map_ofNat]
  norm_num
  ring

theorem delBar2_conj (hf : DifferentiableAt ℝ f z) :
    delBar2 (fun y ↦ star (f y)) z = star (del2 f z) := by
  have hstar : DifferentiableAt ℝ (fun y ↦ star (f y)) z :=
    (Complex.conjCLE.toContinuousLinearMap.differentiableAt).comp z hf
  have h := del2_conj hstar
  simp only [star_star] at h
  have h' := congr_arg star h
  simp only [star_star] at h'
  exact h'.symm

end Linearity

/-! #### Symmetry of Mixed Second Partial Derivatives -/

section SecondOrder

private lemma dirDeriv_comm {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) (u v : C2) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) z u = fderiv ℝ (fun y ↦ fderiv ℝ f y u) z v := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hev : ∀ w₁ w₂ : C2,
      fderiv ℝ (fun y ↦ fderiv ℝ f y w₂) z w₁ = fderiv ℝ (fderiv ℝ f) z w₁ w₂ := by
    intro w₁ w₂
    have h : HasFDerivAt (fun y ↦ fderiv ℝ f y w₂)
        ((ContinuousLinearMap.apply ℝ ℂ w₂).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
      (ContinuousLinearMap.apply ℝ ℂ w₂).hasFDerivAt.comp z hdf.hasFDerivAt
    rw [h.fderiv]; rfl
  rw [hev u v, hev v u]
  exact hf.isSymmSndFDerivAt (by norm_num) u v

private lemma diffAt_dirDeriv {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) (v : C2) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y v) z := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h : HasFDerivAt (fun y ↦ fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hdf.hasFDerivAt
  exact h.differentiableAt

private lemma fderiv_half_sub {a b : C2 → ℂ} {z : C2}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (w : C2) :
    fderiv ℝ (fun y ↦ (a y - Complex.I * b y) / 2) z w =
      (fderiv ℝ a z w - Complex.I * fderiv ℝ b z w) / 2 := by
  have hb' : DifferentiableAt ℝ (Complex.I • b) z := hb.const_smul Complex.I
  have h1 : (fun y ↦ (a y - Complex.I * b y) / 2) =
      ((2 : ℂ)⁻¹) • (a - Complex.I • b) := by
    ext y; simp [div_eq_mul_inv, mul_comm]
  rw [h1, fderiv_const_smul (ha.sub hb') ((2 : ℂ)⁻¹), smul_apply,
    fderiv_sub ha hb', sub_apply, fderiv_const_smul hb Complex.I, smul_apply]
  simp [div_eq_mul_inv, mul_comm]

private lemma fderiv_half_add {a b : C2 → ℂ} {z : C2}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (w : C2) :
    fderiv ℝ (fun y ↦ (a y + Complex.I * b y) / 2) z w =
      (fderiv ℝ a z w + Complex.I * fderiv ℝ b z w) / 2 := by
  have hb' : DifferentiableAt ℝ (Complex.I • b) z := hb.const_smul Complex.I
  have h1 : (fun y ↦ (a y + Complex.I * b y) / 2) =
      ((2 : ℂ)⁻¹) • (a + Complex.I • b) := by
    ext y; simp [div_eq_mul_inv, mul_comm]
  rw [h1, fderiv_const_smul (ha.add hb') ((2 : ℂ)⁻¹), smul_apply,
    fderiv_add ha hb', add_apply, fderiv_const_smul hb Complex.I, smul_apply]
  simp [div_eq_mul_inv, mul_comm]

private lemma del1_fun_eq (f : C2 → ℂ) :
    del1 f = fun y ↦ (fderiv ℝ f y ez1 - Complex.I * fderiv ℝ f y (Complex.I • ez1)) / 2 :=
  funext (del1_eq f)

private lemma delBar1_fun_eq (f : C2 → ℂ) :
    delBar1 f = fun y ↦ (fderiv ℝ f y ez1 + Complex.I * fderiv ℝ f y (Complex.I • ez1)) / 2 :=
  funext (delBar1_eq f)

private lemma del2_fun_eq (f : C2 → ℂ) :
    del2 f = fun y ↦ (fderiv ℝ f y ez2 - Complex.I * fderiv ℝ f y (Complex.I • ez2)) / 2 :=
  funext (del2_eq f)

private lemma delBar2_fun_eq (f : C2 → ℂ) :
    delBar2 f = fun y ↦ (fderiv ℝ f y ez2 + Complex.I * fderiv ℝ f y (Complex.I • ez2)) / 2 :=
  funext (delBar2_eq f)

theorem del1_delBar1_comm {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    del1 (delBar1 f) z = delBar1 (del1 f) z := by
  have hd0 := diffAt_dirDeriv hf ez1
  have hd1 := diffAt_dirDeriv hf (Complex.I • ez1)
  have h01 := dirDeriv_comm hf ez1 (Complex.I • ez1)
  rw [del1_eq, delBar1_eq, dx0Op, dx1Op, dx0Op, dx1Op, delBar1_fun_eq, del1_fun_eq,
    fderiv_half_add hd0 hd1 ez1, fderiv_half_add hd0 hd1 (Complex.I • ez1),
    fderiv_half_sub hd0 hd1 ez1, fderiv_half_sub hd0 hd1 (Complex.I • ez1)]
  linear_combination (Complex.I / 2) * h01

private lemma dirDeriv_comm_four {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y ez1) z ∧
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (Complex.I • ez1)) z ∧
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y ez2) z ∧
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (Complex.I • ez2)) z ∧
    fderiv ℝ (fun y ↦ fderiv ℝ f y ez1) z ez2 = fderiv ℝ (fun y ↦ fderiv ℝ f y ez2) z ez1 ∧
    fderiv ℝ (fun y ↦ fderiv ℝ f y ez1) z (Complex.I • ez2) =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (Complex.I • ez2)) z ez1 ∧
    fderiv ℝ (fun y ↦ fderiv ℝ f y (Complex.I • ez1)) z ez2 =
      fderiv ℝ (fun y ↦ fderiv ℝ f y ez2) z (Complex.I • ez1) ∧
    fderiv ℝ (fun y ↦ fderiv ℝ f y (Complex.I • ez1)) z (Complex.I • ez2) =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (Complex.I • ez2)) z (Complex.I • ez1) :=
  ⟨diffAt_dirDeriv hf ez1, diffAt_dirDeriv hf (Complex.I • ez1),
   diffAt_dirDeriv hf ez2, diffAt_dirDeriv hf (Complex.I • ez2),
   dirDeriv_comm hf ez2 ez1, dirDeriv_comm hf (Complex.I • ez2) ez1,
   dirDeriv_comm hf ez2 (Complex.I • ez1),
   dirDeriv_comm hf (Complex.I • ez2) (Complex.I • ez1)⟩

theorem del1_del2_comm {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    del1 (del2 f) z = del2 (del1 f) z := by
  obtain ⟨hd0, hd1, hd2, hd3, h02, h03, h12, h13⟩ := dirDeriv_comm_four hf
  rw [del1_eq, del2_eq, dx0Op, dx1Op, dx2Op, dx3Op, del2_fun_eq, del1_fun_eq,
    fderiv_half_sub hd2 hd3 ez1, fderiv_half_sub hd2 hd3 (Complex.I • ez1),
    fderiv_half_sub hd0 hd1 ez2, fderiv_half_sub hd0 hd1 (Complex.I • ez2)]
  ring_nf
  simp only [Complex.I_sq]
  linear_combination -(1 / 4 : ℂ) * h02 + (Complex.I / 4) * h03 +
    (Complex.I / 4) * h12 + (1 / 4 : ℂ) * h13

theorem del1_delBar2_comm {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    del1 (delBar2 f) z = delBar2 (del1 f) z := by
  obtain ⟨hd0, hd1, hd2, hd3, h02, h03, h12, h13⟩ := dirDeriv_comm_four hf
  rw [del1_eq, delBar2_eq, dx0Op, dx1Op, dx2Op, dx3Op, delBar2_fun_eq, del1_fun_eq,
    fderiv_half_add hd2 hd3 ez1, fderiv_half_add hd2 hd3 (Complex.I • ez1),
    fderiv_half_sub hd0 hd1 ez2, fderiv_half_sub hd0 hd1 (Complex.I • ez2)]
  ring_nf
  simp only [Complex.I_sq]
  linear_combination -(1 / 4 : ℂ) * h02 - (Complex.I / 4) * h03 +
    (Complex.I / 4) * h12 - (1 / 4 : ℂ) * h13

theorem del2_delBar1_comm {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    del2 (delBar1 f) z = delBar1 (del2 f) z := by
  obtain ⟨hd0, hd1, hd2, hd3, h02, h03, h12, h13⟩ := dirDeriv_comm_four hf
  rw [del2_eq, delBar1_eq, dx0Op, dx1Op, dx2Op, dx3Op, delBar1_fun_eq, del2_fun_eq,
    fderiv_half_add hd0 hd1 ez2, fderiv_half_add hd0 hd1 (Complex.I • ez2),
    fderiv_half_sub hd2 hd3 ez1, fderiv_half_sub hd2 hd3 (Complex.I • ez1)]
  ring_nf
  simp only [Complex.I_sq]
  linear_combination (1 / 4 : ℂ) * h02 - (Complex.I / 4) * h03 +
    (Complex.I / 4) * h12 + (1 / 4 : ℂ) * h13

theorem del2_delBar2_comm {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    del2 (delBar2 f) z = delBar2 (del2 f) z := by
  have hd2 := diffAt_dirDeriv hf ez2
  have hd3 := diffAt_dirDeriv hf (Complex.I • ez2)
  have h23 := dirDeriv_comm hf ez2 (Complex.I • ez2)
  rw [del2_eq, delBar2_eq, dx2Op, dx3Op, dx2Op, dx3Op, delBar2_fun_eq, del2_fun_eq,
    fderiv_half_add hd2 hd3 ez2, fderiv_half_add hd2 hd3 (Complex.I • ez2),
    fderiv_half_sub hd2 hd3 ez2, fderiv_half_sub hd2 hd3 (Complex.I • ez2)]
  linear_combination (Complex.I / 2) * h23

theorem delBar1_delBar2_comm {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    delBar1 (delBar2 f) z = delBar2 (delBar1 f) z := by
  obtain ⟨hd0, hd1, hd2, hd3, h02, h03, h12, h13⟩ := dirDeriv_comm_four hf
  rw [delBar1_eq, delBar2_eq, dx0Op, dx1Op, dx2Op, dx3Op, delBar2_fun_eq, delBar1_fun_eq,
    fderiv_half_add hd2 hd3 ez1, fderiv_half_add hd2 hd3 (Complex.I • ez1),
    fderiv_half_add hd0 hd1 ez2, fderiv_half_add hd0 hd1 (Complex.I • ez2)]
  ring_nf
  simp only [Complex.I_sq]
  linear_combination -(1 / 4 : ℂ) * h02 - (Complex.I / 4) * h03 -
    (Complex.I / 4) * h12 + (1 / 4 : ℂ) * h13

end SecondOrder

end PartialDerivatives

/-! ### 3. Holomorphy, Conjugate Holomorphy, Euclidean Laplacian, and d'Alembertian -/

section DifferentialEquations

/-- A function $f : \mathbb{C}^2 \to \mathbb{C}$ is **holomorphic** if it is real-differentiable
and satisfies $\bar{\partial}_1 f = 0$ and $\bar{\partial}_2 f = 0$ everywhere. -/
def IsHolomorphicC2 (f : C2 → ℂ) : Prop :=
  Differentiable ℝ f ∧ delBar1 f = 0 ∧ delBar2 f = 0

/-- A function $f : \mathbb{C}^2 \to \mathbb{C}$ is **conjugate holomorphic** (anti-holomorphic) if
it is real-differentiable and satisfies $\partial_1 f = 0$ and $\partial_2 f = 0$ everywhere. -/
def IsAntiHolomorphicC2 (f : C2 → ℂ) : Prop :=
  Differentiable ℝ f ∧ del1 f = 0 ∧ del2 f = 0

/-- Complex differentiability on `C2` implies `IsHolomorphicC2`. -/
theorem isHolomorphicC2_of_differentiable {f : C2 → ℂ} (hf : Differentiable ℂ f) :
    IsHolomorphicC2 f := by
  refine ⟨hf.restrictScalars ℝ, funext fun z ↦ ?_, funext fun z ↦ ?_⟩
  · simp [delBar1, (hf z).conjWirtingerDeriv_eq_zero]
  · simp [delBar2, (hf z).conjWirtingerDeriv_eq_zero]

/-- Conversely, `IsHolomorphicC2 f` implies `Differentiable ℂ f`. -/
theorem isHolomorphicC2_iff_differentiable {f : C2 → ℂ} :
    IsHolomorphicC2 f ↔ Differentiable ℂ f := by
  refine ⟨fun ⟨hr, hb1, hb2⟩ z ↦ ?_, isHolomorphicC2_of_differentiable⟩
  rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero (hr z)]
  ext v
  rw [c2_eq_complex_basis v, map_add, map_smulₛₗ, map_smulₛₗ]
  have h1 : TauCeti.conjWirtingerDeriv f z ez1 = 0 := congr_fun hb1 z
  have h2 : TauCeti.conjWirtingerDeriv f z ez2 = 0 := congr_fun hb2 z
  simp [h1, h2]

/-- Complex conjugation turns holomorphic functions into conjugate-holomorphic functions. -/
theorem isAntiHolomorphicC2_conj_iff {f : C2 → ℂ} :
    IsAntiHolomorphicC2 (fun z ↦ star (f z)) ↔ IsHolomorphicC2 f := by
  constructor
  · rintro ⟨hr, h1, h2⟩
    have hr' : Differentiable ℝ f := by
      have : f = fun z ↦ star (star (f z)) := by ext z; simp
      rw [this]; exact Complex.conjCLE.differentiable.comp hr
    refine ⟨hr', funext fun z ↦ ?_, funext fun z ↦ ?_⟩
    · have := congr_fun h1 z
      simp only [Pi.zero_apply, del1_conj (hr' z), star_eq_zero] at this
      exact this
    · have := congr_fun h2 z
      simp only [Pi.zero_apply, del2_conj (hr' z), star_eq_zero] at this
      exact this
  · rintro ⟨hr, hb1, hb2⟩
    refine ⟨Complex.conjCLE.differentiable.comp hr, funext fun z ↦ ?_, funext fun z ↦ ?_⟩
    · simp only [Pi.zero_apply, del1_conj (hr z), congr_fun hb1 z, star_zero]
    · simp only [Pi.zero_apply, del2_conj (hr z), congr_fun hb2 z, star_zero]

/-- Reality condition $f_{\bar{j}} = \overline{f_j}$ ($j = 1, 2$) for a complex potential. -/
def IsRealPotential (f₁ f₂ fb₁ fb₂ : C2 → ℂ) : Prop :=
  (∀ z, fb₁ z = star (f₁ z)) ∧ (∀ z, fb₂ z = star (f₂ z))

/-- Every holomorphic function on $\mathbb{C}^2$ is real-smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_of_isHolomorphicC2 {f : C2 → ℂ} (hf : IsHolomorphicC2 f) :
    ContDiff ℝ ⊤ f :=
  ((isHolomorphicC2_iff_differentiable.mp hf).contDiff_of_finiteDimensional).restrict_scalars ℝ

/-- Every conjugate-holomorphic function on $\mathbb{C}^2$ is real-smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_of_isAntiHolomorphicC2 {f : C2 → ℂ} (hf : IsAntiHolomorphicC2 f) :
    ContDiff ℝ ⊤ f := by
  have heq : f = fun z ↦ star (star (f z)) := funext fun z ↦ (star_star (f z)).symm
  have hc : ContDiff ℝ ⊤ (fun z ↦ star (f z)) :=
    contDiff_of_isHolomorphicC2 (isAntiHolomorphicC2_conj_iff.mp (heq ▸ hf))
  rw [heq]
  exact Complex.conjCLE.contDiff.comp hc

/-- A real-differentiable function on $\mathbb{C}^2$ with vanishing Wirtinger derivatives
$\partial_1 g = \bar{\partial}_1 g = \partial_2 g = \bar{\partial}_2 g = 0$ is constant. -/
theorem isConst_of_wirtinger_eq_zero {g : C2 → ℂ}
    (hg : Differentiable ℝ g)
    (h1 : ∀ z, del1 g z = 0) (hb1 : ∀ z, delBar1 g z = 0)
    (h2 : ∀ z, del2 g z = 0) (hb2 : ∀ z, delBar2 g z = 0) :
    ∀ z : C2, g z = g 0 := fun z ↦ by
  refine is_const_of_fderiv_eq_zero hg (fun y ↦ ?_) z 0
  ext v
  rw [fderiv_apply_eq_wirtinger g y v, h1 y, hb1 y, h2 y, hb2 y]
  simp

theorem differentiableAt_del1 {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (del1 f) z := by
  have hd0 := diffAt_dirDeriv hf ez1
  have hd1 := diffAt_dirDeriv hf (Complex.I • ez1)
  rw [del1_fun_eq]
  have h1 : (fun y ↦ (fderiv ℝ f y ez1 - Complex.I * fderiv ℝ f y (Complex.I • ez1)) / 2) =
      ((2 : ℂ)⁻¹) • ((fun y ↦ fderiv ℝ f y ez1) -
        Complex.I • (fun y ↦ fderiv ℝ f y (Complex.I • ez1))) := by
    ext y; simp [div_eq_mul_inv, mul_comm]
  rw [h1]
  exact (hd0.sub (hd1.const_smul Complex.I)).const_smul _

theorem differentiableAt_del2 {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (del2 f) z := by
  have hd2 := diffAt_dirDeriv hf ez2
  have hd3 := diffAt_dirDeriv hf (Complex.I • ez2)
  rw [del2_fun_eq]
  have h1 : (fun y ↦ (fderiv ℝ f y ez2 - Complex.I * fderiv ℝ f y (Complex.I • ez2)) / 2) =
      ((2 : ℂ)⁻¹) • ((fun y ↦ fderiv ℝ f y ez2) -
        Complex.I • (fun y ↦ fderiv ℝ f y (Complex.I • ez2))) := by
    ext y; simp [div_eq_mul_inv, mul_comm]
  rw [h1]
  exact (hd2.sub (hd3.const_smul Complex.I)).const_smul _

theorem differentiableAt_delBar1 {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (delBar1 f) z := by
  have hd0 := diffAt_dirDeriv hf ez1
  have hd1 := diffAt_dirDeriv hf (Complex.I • ez1)
  rw [delBar1_fun_eq]
  have h1 : (fun y ↦ (fderiv ℝ f y ez1 + Complex.I * fderiv ℝ f y (Complex.I • ez1)) / 2) =
      ((2 : ℂ)⁻¹) • ((fun y ↦ fderiv ℝ f y ez1) +
        Complex.I • (fun y ↦ fderiv ℝ f y (Complex.I • ez1))) := by
    ext y; simp [div_eq_mul_inv, mul_comm]
  rw [h1]
  exact (hd0.add (hd1.const_smul Complex.I)).const_smul _

theorem differentiableAt_delBar2 {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (delBar2 f) z := by
  have hd2 := diffAt_dirDeriv hf ez2
  have hd3 := diffAt_dirDeriv hf (Complex.I • ez2)
  rw [delBar2_fun_eq]
  have h1 : (fun y ↦ (fderiv ℝ f y ez2 + Complex.I * fderiv ℝ f y (Complex.I • ez2)) / 2) =
      ((2 : ℂ)⁻¹) • ((fun y ↦ fderiv ℝ f y ez2) +
        Complex.I • (fun y ↦ fderiv ℝ f y (Complex.I • ez2))) := by
    ext y; simp [div_eq_mul_inv, mul_comm]
  rw [h1]
  exact (hd2.add (hd3.const_smul Complex.I)).const_smul _

private lemma contDiff_dirDeriv {f : C2 → ℂ} (hf : ContDiff ℝ 3 f) (v : C2) :
    ContDiff ℝ 2 (fun y ↦ fderiv ℝ f y v) := by
  have hdf : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (m := (2 : ℕ)) (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp hdf

theorem contDiff_del1 {f : C2 → ℂ} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 (del1 f) := by
  rw [del1_fun_eq]
  have h1 : (fun y ↦ (fderiv ℝ f y ez1 - Complex.I * fderiv ℝ f y (Complex.I • ez1)) / 2) =
      ((2 : ℂ)⁻¹) • ((fun y ↦ fderiv ℝ f y ez1) -
        Complex.I • (fun y ↦ fderiv ℝ f y (Complex.I • ez1))) := by
    ext y; simp [div_eq_mul_inv, mul_comm]
  rw [h1]
  exact ((contDiff_dirDeriv hf ez1).sub
    ((contDiff_dirDeriv hf (Complex.I • ez1)).const_smul (R := ℂ) Complex.I)).const_smul (R := ℂ) _

theorem contDiff_del2 {f : C2 → ℂ} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 (del2 f) := by
  rw [del2_fun_eq]
  have h1 : (fun y ↦ (fderiv ℝ f y ez2 - Complex.I * fderiv ℝ f y (Complex.I • ez2)) / 2) =
      ((2 : ℂ)⁻¹) • ((fun y ↦ fderiv ℝ f y ez2) -
        Complex.I • (fun y ↦ fderiv ℝ f y (Complex.I • ez2))) := by
    ext y; simp [div_eq_mul_inv, mul_comm]
  rw [h1]
  exact ((contDiff_dirDeriv hf ez2).sub
    ((contDiff_dirDeriv hf (Complex.I • ez2)).const_smul (R := ℂ) Complex.I)).const_smul (R := ℂ) _

theorem contDiff_delBar1 {f : C2 → ℂ} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 (delBar1 f) := by
  rw [delBar1_fun_eq]
  have h1 : (fun y ↦ (fderiv ℝ f y ez1 + Complex.I * fderiv ℝ f y (Complex.I • ez1)) / 2) =
      ((2 : ℂ)⁻¹) • ((fun y ↦ fderiv ℝ f y ez1) +
        Complex.I • (fun y ↦ fderiv ℝ f y (Complex.I • ez1))) := by
    ext y; simp [div_eq_mul_inv, mul_comm]
  rw [h1]
  exact ((contDiff_dirDeriv hf ez1).add
    ((contDiff_dirDeriv hf (Complex.I • ez1)).const_smul (R := ℂ) Complex.I)).const_smul (R := ℂ) _

theorem contDiff_delBar2 {f : C2 → ℂ} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 (delBar2 f) := by
  rw [delBar2_fun_eq]
  have h1 : (fun y ↦ (fderiv ℝ f y ez2 + Complex.I * fderiv ℝ f y (Complex.I • ez2)) / 2) =
      ((2 : ℂ)⁻¹) • ((fun y ↦ fderiv ℝ f y ez2) +
        Complex.I • (fun y ↦ fderiv ℝ f y (Complex.I • ez2))) := by
    ext y; simp [div_eq_mul_inv, mul_comm]
  rw [h1]
  exact ((contDiff_dirDeriv hf ez2).add
    ((contDiff_dirDeriv hf (Complex.I • ez2)).const_smul (R := ℂ) Complex.I)).const_smul (R := ℂ) _

/-- The Euclidean Laplacian on $\mathbb{C}^2$:
$\nabla^2 f := 4(\partial_1 \bar{\partial}_1 + \partial_2 \bar{\partial}_2) f$. -/
def euclLaplacian (f : C2 → ℂ) (z : C2) : ℂ :=
  4 * (del1 (delBar1 f) z + del2 (delBar2 f) z)

theorem euclLaplacian_apply (f : C2 → ℂ) (z : C2) :
    euclLaplacian f z = 4 * (del1 (delBar1 f) z + del2 (delBar2 f) z) := rfl

/-- A function $f : \mathbb{C}^2 \to \mathbb{C}$ is **harmonic** (with respect to the Euclidean
metric) if $\nabla^2 f = 0$ everywhere on $\mathbb{C}^2$. -/
def IsEuclHarmonic (f : C2 → ℂ) : Prop :=
  ∀ z : C2, euclLaplacian f z = 0

/-- Real-coordinate expression for the Euclidean Laplacian:
$\nabla^2 f = \partial_{x_0}^2 f + \partial_{x_1}^2 f + \partial_{x_2}^2 f + \partial_{x_3}^2 f$. -/
theorem euclLaplacian_eq_real {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    euclLaplacian f z =
      dx0Op (dx0Op f) z + dx1Op (dx1Op f) z + dx2Op (dx2Op f) z + dx3Op (dx3Op f) z := by
  have hd0 := diffAt_dirDeriv hf ez1
  have hd1 := diffAt_dirDeriv hf (Complex.I • ez1)
  have hd2 := diffAt_dirDeriv hf ez2
  have hd3 := diffAt_dirDeriv hf (Complex.I • ez2)
  have h01 := dirDeriv_comm hf ez1 (Complex.I • ez1)
  have h23 := dirDeriv_comm hf ez2 (Complex.I • ez2)
  have h0 : dx0Op (dx0Op f) z = fderiv ℝ (fun y ↦ fderiv ℝ f y ez1) z ez1 := rfl
  have h1 : dx1Op (dx1Op f) z =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (Complex.I • ez1)) z (Complex.I • ez1) := rfl
  have h2 : dx2Op (dx2Op f) z = fderiv ℝ (fun y ↦ fderiv ℝ f y ez2) z ez2 := rfl
  have h3 : dx3Op (dx3Op f) z =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (Complex.I • ez2)) z (Complex.I • ez2) := rfl
  rw [h0, h1, h2, h3, euclLaplacian, del1_eq, del2_eq,
    delBar1_fun_eq, delBar2_fun_eq]
  simp only [dx0Op, dx1Op, dx2Op, dx3Op]
  rw [fderiv_half_add hd0 hd1 ez1, fderiv_half_add hd0 hd1 (Complex.I • ez1),
    fderiv_half_add hd2 hd3 ez2, fderiv_half_add hd2 hd3 (Complex.I • ez2)]
  ring_nf
  simp only [Complex.I_sq]
  linear_combination Complex.I * h01 + Complex.I * h23

/-- Every holomorphic function on $\mathbb{C}^2$ is Euclidean harmonic. -/
theorem IsHolomorphicC2.isEuclHarmonic {f : C2 → ℂ} (hf : IsHolomorphicC2 f) :
    IsEuclHarmonic f := fun z ↦ by
  have hz : (0 : C2 → ℂ) = fun _ ↦ 0 := rfl
  rw [euclLaplacian, hf.2.1, hf.2.2, hz, del1_const, del2_const]
  ring

/-- Every conjugate-holomorphic function on $\mathbb{C}^2$ is Euclidean harmonic. -/
theorem IsAntiHolomorphicC2.isEuclHarmonic {f : C2 → ℂ}
    (hf : ContDiff ℝ 2 f) (ha : IsAntiHolomorphicC2 f) : IsEuclHarmonic f := fun z ↦ by
  have hz : (0 : C2 → ℂ) = fun _ ↦ 0 := rfl
  rw [euclLaplacian, del1_delBar1_comm (hf.contDiffAt), del2_delBar2_comm (hf.contDiffAt),
    ha.2.1, ha.2.2, hz, delBar1_const, delBar2_const]
  ring

/-- Real-coordinate Minkowski d'Alembertian (wave operator), Equation `(4.20)` (`\label{eq:3.19b}`):
$\Box_{\mathbb{R}} f := \partial_{x_0}^2 f - \partial_{x_1}^2 f - \partial_{x_2}^2 f -
\partial_{x_3}^2 f$. -/
def dAlembertReal (f : C2 → ℂ) (z : C2) : ℂ :=
  dx0Op (dx0Op f) z - dx1Op (dx1Op f) z - dx2Op (dx2Op f) z - dx3Op (dx3Op f) z

theorem dAlembertReal_apply (f : C2 → ℂ) (z : C2) :
    dAlembertReal f z =
      dx0Op (dx0Op f) z - dx1Op (dx1Op f) z - dx2Op (dx2Op f) z - dx3Op (dx3Op f) z := rfl

/-- Complex-variable Minkowski d'Alembertian, Equation `(4.22)` (`\label{eq:3.19d}`):
$\Box f := 2(\partial_1^2 f + \bar{\partial}_1^2 f - 2\partial_2 \bar{\partial}_2 f)$. -/
def dAlembert (f : C2 → ℂ) (z : C2) : ℂ :=
  2 * (del1 (del1 f) z + delBar1 (delBar1 f) z - 2 * del2 (delBar2 f) z)

theorem dAlembert_apply (f : C2 → ℂ) (z : C2) :
    dAlembert f z = 2 * (del1 (del1 f) z + delBar1 (delBar1 f) z - 2 * del2 (delBar2 f) z) := rfl

/-- **Lemma 4.8** (Equation `(4.22)`, `\label{eq:3.19d}`): In terms of complex variables, the
d'Alembertian in the Minkowski metric is given by
$\Box = 2(\partial_1^2 + \bar{\partial}_1^2 - 2\partial_2 \bar{\partial}_2)$. -/
theorem dAlembertReal_eq_dAlembert {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    dAlembertReal f z = dAlembert f z := by
  have hd0 := diffAt_dirDeriv hf ez1
  have hd1 := diffAt_dirDeriv hf (Complex.I • ez1)
  have hd2 := diffAt_dirDeriv hf ez2
  have hd3 := diffAt_dirDeriv hf (Complex.I • ez2)
  have h23 := dirDeriv_comm hf ez2 (Complex.I • ez2)
  have h0 : dx0Op (dx0Op f) z = fderiv ℝ (fun y ↦ fderiv ℝ f y ez1) z ez1 := rfl
  have h1 : dx1Op (dx1Op f) z =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (Complex.I • ez1)) z (Complex.I • ez1) := rfl
  have h2 : dx2Op (dx2Op f) z = fderiv ℝ (fun y ↦ fderiv ℝ f y ez2) z ez2 := rfl
  have h3 : dx3Op (dx3Op f) z =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (Complex.I • ez2)) z (Complex.I • ez2) := rfl
  rw [dAlembertReal, h0, h1, h2, h3, dAlembert, del1_eq, delBar1_eq, del2_eq,
    del1_fun_eq, delBar1_fun_eq, delBar2_fun_eq]
  simp only [dx0Op, dx1Op, dx2Op, dx3Op]
  rw [fderiv_half_sub hd0 hd1 ez1, fderiv_half_sub hd0 hd1 (Complex.I • ez1),
    fderiv_half_add hd0 hd1 ez1, fderiv_half_add hd0 hd1 (Complex.I • ez1),
    fderiv_half_add hd2 hd3 ez2, fderiv_half_add hd2 hd3 (Complex.I • ez2)]
  ring_nf
  simp only [Complex.I_sq]
  linear_combination Complex.I * h23

/-- **Definition 4.9** (part 1): A function $f : \mathbb{C}^2 \to \mathbb{C}$ is **$M$-harmonic**
if $\Box f = 0$ everywhere on $\mathbb{C}^2$. -/
def IsMHarmonic (f : C2 → ℂ) : Prop :=
  ∀ z : C2, dAlembert f z = 0

end DifferentialEquations

end Papers.arxiv_2101_09534

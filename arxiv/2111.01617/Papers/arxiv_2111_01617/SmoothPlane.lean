module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Marquette, C. Quesne, "Algebraic
   construction of associated functions of nondiagonalizable models with anharmonic oscillator
   complex interaction", arXiv:2111.01617 (v3), https://arxiv.org/abs/2111.01617. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ComplexHermite
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth Planar Functions, Wirtinger Derivations, and Planar Laplacian Bridge

This module sets up the `ℂ`-algebra `SmoothPlane` of smooth (`ContDiff ℝ ∞`) planar maps
`ℂ → ℂ`, the Wirtinger derivations `dz` (`∂_z`) and `dzBar` (`∂_{\bar z}`), the parity and
anti-linear reflection operators `P₂` and `P₂T`, and the equivalence between the real-variable
two-dimensional Schrödinger operator (Eq. (2)) and its complex Wirtinger form (Eq. (3)) in
Section 2.1 of I. Marquette and C. Quesne, `arXiv:2111.01617v3`.

## Main declarations

- `Papers.arxiv_2111_01617.SmoothPlane`: smooth (`ContDiff ℝ ∞`) complex-valued functions on
  `ℂ` as a commutative `ℂ`-algebra.
- `Papers.arxiv_2111_01617.dz`, `Papers.arxiv_2111_01617.dzBar`: `ℂ`-derivations on
  `SmoothPlane` corresponding to `Complex.planarWirtingerDeriv` and
  `Complex.planarWirtingerDerivBar`.
- `Papers.arxiv_2111_01617.p2Op`, `Papers.arxiv_2111_01617.p2TOp`: reflection `z ↦ conj z`
  and antilinear reflection `f ↦ (z ↦ conj (f (conj z)))`.
- `Papers.arxiv_2111_01617.four_mul_planarWirtingerDeriv_planarWirtingerDerivBar_eq_laplacian`,
  `Papers.arxiv_2111_01617.quadSchrodinger_eq_wirtinger`,
  `Papers.arxiv_2111_01617.erratum_eq2_3_literal_ne`: identification of `-Δ + V(x₁, x₂)`
  with `-4 ∂_z ∂_{\bar z} + 4a² z\bar z + 8ab \bar z²` for `b = -g / (8a)`, together with a
  counterexample showing the printed sign `b = g / (8a)` in Eq. (3) differs when `ω₁ ≠ ω₂`.

## Source correspondence

- `main.tex`, Section 2.1 (`\label{eq:SE}`, `\label{eq:HO}`, Eqs. (1)–(3))
  and Section 3.1 (definition of `P₂T`).

## Formalization Notes

- Equation (3) (`main.tex:96-99`) writes `b = g / (8a)` alongside `g = -(\omega_1^2 -
  \omega_2^2)/2`, which disagrees with Eq. (2) (`main.tex:90-92`) unless `b = -g / (8a)`
  (and line 101 prints `\bar z = x_1 - i z_2` for `x_1 - i x_2`).
-/

public section

namespace Papers.arxiv_2111_01617

open Complex Polynomial
open scoped ComplexConjugate ContDiff Laplacian

/-! ### Smooth planar function algebra -/

/-- Smooth (`C^∞`) complex-valued functions on `ℂ`. -/
structure SmoothPlane where
  /-- Underlying planar function `ℂ → ℂ`. -/
  toFun : ℂ → ℂ
  /-- Smoothness (`ContDiff ℝ ∞`) on `ℂ`. -/
  contDiff' : ContDiff ℝ ∞ toFun

instance : CoeFun SmoothPlane (fun _ ↦ ℂ → ℂ) where
  coe := SmoothPlane.toFun

/-- Extensionality for `SmoothPlane` via pointwise equality. -/
@[ext]
theorem SmoothPlane.ext {f g : SmoothPlane} (h : ∀ z : ℂ, f z = g z) : f = g := by
  cases f
  cases g
  congr 1
  exact funext h

namespace SmoothPlane

/-- Pointwise evaluation of a `SmoothPlane.mk` constructor. -/
@[simp]
lemma coe_mk (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    (⟨f, hf⟩ : SmoothPlane) z = f z := by rfl

/-- Underlying smoothness of a `SmoothPlane` element. -/
lemma contDiff (f : SmoothPlane) : ContDiff ℝ ∞ (f : ℂ → ℂ) := f.contDiff'

/-- Every `SmoothPlane` element is `ℝ`-differentiable at every point. -/
lemma differentiableAt (f : SmoothPlane) (z : ℂ) : DifferentiableAt ℝ (f : ℂ → ℂ) z :=
  (f.contDiff.differentiable (by simp)) z

/-- Every `SmoothPlane` element is globally `ℝ`-differentiable. -/
lemma differentiable (f : SmoothPlane) : Differentiable ℝ (f : ℂ → ℂ) :=
  f.contDiff.differentiable (by simp)

instance : CommRing SmoothPlane where
  zero := ⟨0, contDiff_const⟩
  one := ⟨1, contDiff_const⟩
  add f g := ⟨f + g, f.contDiff.add g.contDiff⟩
  neg f := ⟨-f, f.contDiff.neg⟩
  sub f g := ⟨f - g, f.contDiff.sub g.contDiff⟩
  mul f g := ⟨f * g, f.contDiff.mul g.contDiff⟩
  nsmul n f := ⟨fun z ↦ (n : ℂ) * f z, contDiff_const.mul f.contDiff⟩
  zsmul n f := ⟨fun z ↦ (n : ℂ) * f z, contDiff_const.mul f.contDiff⟩
  npow n f := ⟨fun z ↦ f z ^ n, f.contDiff.pow n⟩
  add_assoc a b c := by
    apply SmoothPlane.ext; intro z
    change (a z + b z) + c z = a z + (b z + c z); ring
  zero_add a := by
    apply SmoothPlane.ext; intro z
    change 0 + a z = a z; ring
  add_zero a := by
    apply SmoothPlane.ext; intro z
    change a z + 0 = a z; ring
  nsmul_zero a := by
    apply SmoothPlane.ext; intro z
    change ((0 : ℕ) : ℂ) * a z = 0; simp
  nsmul_succ n a := by
    apply SmoothPlane.ext; intro z
    change ((n + 1 : ℕ) : ℂ) * a z = ((n : ℕ) : ℂ) * a z + a z
    push_cast; ring
  zsmul_zero' a := by
    apply SmoothPlane.ext; intro z
    change ((0 : ℤ) : ℂ) * a z = 0; simp
  zsmul_succ' n a := by
    apply SmoothPlane.ext; intro z
    change ((n.succ : ℤ) : ℂ) * a z = ((n : ℤ) : ℂ) * a z + a z
    push_cast; ring
  zsmul_neg' n a := by
    apply SmoothPlane.ext; intro z
    change ((Int.negSucc n : ℤ) : ℂ) * a z = -(((n.succ : ℕ) : ℂ) * a z)
    push_cast; ring
  neg_add_cancel a := by
    apply SmoothPlane.ext; intro z
    change -a z + a z = 0; ring
  add_comm a b := by
    apply SmoothPlane.ext; intro z
    change a z + b z = b z + a z; ring
  mul_assoc a b c := by
    apply SmoothPlane.ext; intro z
    change (a z * b z) * c z = a z * (b z * c z); ring
  one_mul a := by
    apply SmoothPlane.ext; intro z
    change 1 * a z = a z; ring
  mul_one a := by
    apply SmoothPlane.ext; intro z
    change a z * 1 = a z; ring
  zero_mul a := by
    apply SmoothPlane.ext; intro z
    change 0 * a z = 0; ring
  mul_zero a := by
    apply SmoothPlane.ext; intro z
    change a z * 0 = 0; ring
  left_distrib a b c := by
    apply SmoothPlane.ext; intro z
    change a z * (b z + c z) = a z * b z + a z * c z; ring
  right_distrib a b c := by
    apply SmoothPlane.ext; intro z
    change (a z + b z) * c z = a z * c z + b z * c z; ring
  mul_comm a b := by
    apply SmoothPlane.ext; intro z
    change a z * b z = b z * a z; ring
  npow_zero a := by
    apply SmoothPlane.ext; intro z
    change a z ^ 0 = 1; simp
  npow_succ n a := by
    apply SmoothPlane.ext; intro z
    change a z ^ (n + 1) = a z ^ n * a z; simp [pow_succ]
  sub_eq_add_neg a b := by
    apply SmoothPlane.ext; intro z
    change a z - b z = a z + -b z; ring

instance : SMul ℂ SmoothPlane := ⟨fun c f ↦ ⟨fun z ↦ c * f z, contDiff_const.mul f.contDiff⟩⟩

@[simp] lemma coe_zero (z : ℂ) : (0 : SmoothPlane) z = 0 := by rfl
@[simp] lemma coe_one (z : ℂ) : (1 : SmoothPlane) z = 1 := by rfl
@[simp] lemma coe_add (f g : SmoothPlane) (z : ℂ) : (f + g) z = f z + g z := by rfl
@[simp] lemma coe_neg (f : SmoothPlane) (z : ℂ) : (-f) z = -f z := by rfl
@[simp] lemma coe_sub (f g : SmoothPlane) (z : ℂ) : (f - g) z = f z - g z := by rfl
@[simp] lemma coe_mul (f g : SmoothPlane) (z : ℂ) : (f * g) z = f z * g z := by rfl
@[simp] lemma coe_smul (c : ℂ) (f : SmoothPlane) (z : ℂ) : (c • f) z = c * f z := by rfl
@[simp] lemma coe_pow (f : SmoothPlane) (n : ℕ) (z : ℂ) : (f ^ n) z = f z ^ n := by rfl

lemma coe_add_fun (f g : SmoothPlane) : ((f + g : SmoothPlane) : ℂ → ℂ) = fun z ↦ f z + g z := by
  ext z; simp

lemma coe_smul_fun (c : ℂ) (f : SmoothPlane) :
    ((c • f : SmoothPlane) : ℂ → ℂ) = fun z ↦ c * f z := by
  ext z; simp

lemma coe_mul_fun (f g : SmoothPlane) : ((f * g : SmoothPlane) : ℂ → ℂ) = fun z ↦ f z * g z := by
  ext z; simp

lemma coe_one_fun : ((1 : SmoothPlane) : ℂ → ℂ) = fun _ ↦ 1 := by
  ext z; simp

instance : Algebra ℂ SmoothPlane where
  algebraMap :=
    { toFun := fun c ↦ ⟨fun _ ↦ c, contDiff_const⟩
      map_one' := by ext z; simp
      map_mul' := fun x y ↦ by ext z; simp
      map_zero' := by ext z; simp
      map_add' := fun x y ↦ by ext z; simp }
  commutes' c f := by
    ext z
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coe_mul]
    ring
  smul_def' c f := by
    ext z
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coe_smul, coe_mul]

@[simp]
lemma algebraMap_apply (c z : ℂ) : (algebraMap ℂ SmoothPlane c) z = c := by rfl

@[simp]
lemma coe_natCast (n : ℕ) (z : ℂ) : (n : SmoothPlane) z = (n : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; simp [ih]

end SmoothPlane

/-- Holomorphic coordinate function `z ↦ z` in `SmoothPlane`. -/
def zCoord : SmoothPlane := ⟨fun z ↦ z, contDiff_id⟩

/-- Conjugate coordinate function `z ↦ conj z` in `SmoothPlane`. -/
def zBarCoord : SmoothPlane := ⟨fun z ↦ conj z, conjCLE.contDiff⟩

@[simp] lemma zCoord_apply (z : ℂ) : zCoord z = z := by rfl
@[simp] lemma zBarCoord_apply (z : ℂ) : zBarCoord z = conj z := by rfl

lemma zCoord_fun : (zCoord : ℂ → ℂ) = fun z ↦ z := by ext z; simp
lemma zBarCoord_fun : (zBarCoord : ℂ → ℂ) = fun z ↦ conj z := by ext z; simp

private lemma contDiff_polyEval (P : Polynomial ℂ) :
    ContDiff ℝ ∞ (fun z : ℂ ↦ P.eval z) := by
  have h : (fun z : ℂ ↦ P.eval z) = fun z ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
      P.coeff k * z ^ k := by
    ext z
    exact P.eval_eq_sum_range (x := z)
  rw [h]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow k)

/-- Polynomial evaluated at `z` as an element of `SmoothPlane`. -/
def polyZ (P : Polynomial ℂ) : SmoothPlane :=
  ⟨fun z ↦ P.eval z, contDiff_polyEval P⟩

/-- Polynomial evaluated at `conj z` as an element of `SmoothPlane`. -/
def polyZBar (P : Polynomial ℂ) : SmoothPlane :=
  ⟨fun z ↦ P.eval (conj z), (contDiff_polyEval P).comp conjCLE.contDiff⟩

@[simp] lemma polyZ_apply (P : Polynomial ℂ) (z : ℂ) : polyZ P z = P.eval z := by rfl
@[simp] lemma polyZBar_apply (P : Polynomial ℂ) (z : ℂ) :
    polyZBar P z = P.eval (conj z) := by rfl

@[simp] lemma polyZ_C (c : ℂ) : polyZ (Polynomial.C c) = algebraMap ℂ SmoothPlane c := by
  ext z; simp

@[simp] lemma polyZBar_C (c : ℂ) : polyZBar (Polynomial.C c) = algebraMap ℂ SmoothPlane c := by
  ext z; simp

@[simp] lemma polyZ_X : polyZ Polynomial.X = zCoord := by ext z; simp
@[simp] lemma polyZBar_X : polyZBar Polynomial.X = zBarCoord := by ext z; simp

@[simp] lemma polyZBar_add (P Q : Polynomial ℂ) :
    polyZBar (P + Q) = polyZBar P + polyZBar Q := by
  ext z; simp

@[simp] lemma polyZBar_sub (P Q : Polynomial ℂ) :
    polyZBar (P - Q) = polyZBar P - polyZBar Q := by
  ext z; simp

@[simp] lemma polyZBar_mul (P Q : Polynomial ℂ) :
    polyZBar (P * Q) = polyZBar P * polyZBar Q := by
  ext z; simp

@[simp] lemma polyZBar_smul (c : ℂ) (P : Polynomial ℂ) :
    polyZBar (c • P) = c • polyZBar P := by
  ext z; simp [Polynomial.smul_eq_C_mul]

private lemma polyZBar_monomial_fun (n : ℕ) (a : ℂ) :
    (polyZBar (Polynomial.monomial n a) : ℂ → ℂ) = fun w ↦ a * conj w ^ n := by
  ext w; simp

/-- Smooth exponential `z ↦ Complex.exp (f z)` of `f : SmoothPlane`. -/
noncomputable def cexpOf (f : SmoothPlane) : SmoothPlane :=
  ⟨fun z ↦ Complex.exp (f z), f.contDiff.cexp⟩

@[simp] lemma cexpOf_apply (f : SmoothPlane) (z : ℂ) :
    cexpOf f z = Complex.exp (f z) := by rfl

lemma cexpOf_fun (f : SmoothPlane) :
    (cexpOf f : ℂ → ℂ) = Complex.exp ∘ (f : ℂ → ℂ) := by
  ext z; simp

lemma cexpOf_add (f g : SmoothPlane) : cexpOf (f + g) = cexpOf f * cexpOf g := by
  ext z; simp [Complex.exp_add]

lemma cexpOf_zero : cexpOf 0 = 1 := by
  ext z; simp

/-! ### Wirtinger derivations on `SmoothPlane` -/

/-- Holomorphic Wirtinger derivation `∂_z` on `SmoothPlane`. -/
noncomputable def dz : Derivation ℂ SmoothPlane SmoothPlane where
  toFun f := ⟨Complex.planarWirtingerDeriv f, f.contDiff.planarWirtingerDeriv⟩
  map_add' f g := by
    ext z
    simp only [SmoothPlane.coe_add, SmoothPlane.coe_add_fun]
    exact Complex.planarWirtingerDeriv_add (f.differentiableAt z) (g.differentiableAt z)
  map_smul' c f := by
    ext z
    simp only [SmoothPlane.coe_smul, SmoothPlane.coe_smul_fun, RingHom.id_apply]
    exact Complex.planarWirtingerDeriv_const_mul c f z
  map_one_eq_zero' := by
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, SmoothPlane.coe_mk, SmoothPlane.coe_zero]
    rw [SmoothPlane.coe_one_fun]
    exact Complex.planarWirtingerDeriv_const 1 z
  leibniz' f g := by
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, SmoothPlane.coe_mk, SmoothPlane.coe_mul_fun,
      SmoothPlane.coe_add, smul_eq_mul, SmoothPlane.coe_mul]
    rw [Complex.planarWirtingerDeriv_fun_mul (f.differentiableAt z) (g.differentiableAt z)]
    ring

/-- Antiholomorphic Wirtinger derivation `∂_{\bar z}` on `SmoothPlane`. -/
noncomputable def dzBar : Derivation ℂ SmoothPlane SmoothPlane where
  toFun f := ⟨Complex.planarWirtingerDerivBar f, f.contDiff.planarWirtingerDerivBar⟩
  map_add' f g := by
    ext z
    simp only [SmoothPlane.coe_add, SmoothPlane.coe_add_fun]
    exact Complex.planarWirtingerDerivBar_add (f.differentiableAt z) (g.differentiableAt z)
  map_smul' c f := by
    ext z
    simp only [SmoothPlane.coe_smul, SmoothPlane.coe_smul_fun, RingHom.id_apply]
    exact Complex.planarWirtingerDerivBar_const_mul c f z
  map_one_eq_zero' := by
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, SmoothPlane.coe_mk, SmoothPlane.coe_zero]
    rw [SmoothPlane.coe_one_fun]
    exact Complex.planarWirtingerDerivBar_const 1 z
  leibniz' f g := by
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, SmoothPlane.coe_mk, SmoothPlane.coe_mul_fun,
      SmoothPlane.coe_add, smul_eq_mul, SmoothPlane.coe_mul]
    rw [Complex.planarWirtingerDerivBar_fun_mul (f.differentiableAt z) (g.differentiableAt z)]
    ring

@[simp]
lemma dz_apply (f : SmoothPlane) (z : ℂ) :
    dz f z = Complex.planarWirtingerDeriv f z := by rfl

@[simp]
lemma dzBar_apply (f : SmoothPlane) (z : ℂ) :
    dzBar f z = Complex.planarWirtingerDerivBar f z := by rfl

@[simp] lemma dz_zCoord : dz zCoord = 1 := by
  ext z; simp [zCoord_fun]

@[simp] lemma dz_zBarCoord : dz zBarCoord = 0 := by
  ext z; simp [zBarCoord_fun]

@[simp] lemma dzBar_zCoord : dzBar zCoord = 0 := by
  ext z; simp [zCoord_fun]

@[simp] lemma dzBar_zBarCoord : dzBar zBarCoord = 1 := by
  ext z; simp [zBarCoord_fun]

@[simp]
lemma dz_polyZBar (P : Polynomial ℂ) : dz (polyZBar P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [polyZBar_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    ext z
    simp only [SmoothPlane.coe_zero, dz_apply, polyZBar_monomial_fun]
    rw [Complex.planarWirtingerDeriv_const_mul, Complex.planarWirtingerDeriv_conj_pow, mul_zero]

@[simp]
lemma dzBar_polyZBar (P : Polynomial ℂ) :
    dzBar (polyZBar P) = polyZBar (Polynomial.derivative P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [polyZBar_add, map_add, hp, hq, Polynomial.derivative_add, polyZBar_add]
  | monomial n a =>
    ext z
    simp only [dzBar_apply, polyZBar_monomial_fun, Polynomial.derivative_monomial, polyZBar_apply,
      Polynomial.eval_monomial]
    rw [Complex.planarWirtingerDerivBar_const_mul, Complex.planarWirtingerDerivBar_conj_pow]
    ring

@[simp]
lemma dz_cexpOf (f : SmoothPlane) : dz (cexpOf f) = cexpOf f * dz f := by
  ext z
  simp only [dz_apply, cexpOf_fun, SmoothPlane.coe_mul, cexpOf_apply]
  rw [Complex.planarWirtingerDeriv_comp_of_differentiableAt_left
    (Complex.differentiableAt_exp) (f.differentiableAt z), Complex.deriv_exp]

@[simp]
lemma dzBar_cexpOf (f : SmoothPlane) : dzBar (cexpOf f) = cexpOf f * dzBar f := by
  ext z
  simp only [dzBar_apply, cexpOf_fun, SmoothPlane.coe_mul, cexpOf_apply]
  rw [Complex.planarWirtingerDerivBar_comp_of_differentiableAt_left
    (Complex.differentiableAt_exp) (f.differentiableAt z), Complex.deriv_exp]

/-- Symmetry of mixed Wirtinger derivatives on `SmoothPlane`: `∂_z ∂_{\bar z} = ∂_{\bar z} ∂_z`. -/
theorem dz_dzBar_comm (f : SmoothPlane) : dz (dzBar f) = dzBar (dz f) := by
  ext z
  exact Complex.planarWirtingerDeriv_planarWirtingerDerivBar_apply_comm
    ((f.contDiff.of_le (by simp)).contDiffAt (x := z))

/-- Operator-level commutation between `∂_z` and `∂_{\bar z}` on `SmoothPlane`. -/
theorem commute_dz_dzBar :
    Commute (dz.toLinearMap : Module.End ℂ SmoothPlane) dzBar.toLinearMap :=
  LinearMap.ext fun f ↦ dz_dzBar_comm f

/-! ### Reflections `P₂` and `P₂T` -/

/-- Parity reflection operator `P₂(f)(z) = f(conj z)` sending `(x₁, x₂) ↦ (x₁, -x₂)`. -/
def p2Op : SmoothPlane →ₐ[ℂ] SmoothPlane where
  toFun f := ⟨fun z ↦ f (conj z), f.contDiff.comp conjCLE.contDiff⟩
  map_one' := by ext z; simp
  map_mul' f g := by ext z; simp
  map_zero' := by ext z; simp
  map_add' f g := by ext z; simp
  commutes' c := by ext z; simp

@[simp] lemma p2Op_apply (f : SmoothPlane) (z : ℂ) : p2Op f z = f (conj z) := by rfl

lemma p2Op_fun (f : SmoothPlane) : (p2Op f : ℂ → ℂ) = (f : ℂ → ℂ) ∘ conj := by
  ext z; simp

@[simp] lemma p2Op_p2Op (f : SmoothPlane) : p2Op (p2Op f) = f := by
  ext z; simp

@[simp] lemma p2Op_zCoord : p2Op zCoord = zBarCoord := by ext z; simp
@[simp] lemma p2Op_zBarCoord : p2Op zBarCoord = zCoord := by ext z; simp

lemma dz_p2Op (f : SmoothPlane) : dz (p2Op f) = p2Op (dzBar f) := by
  ext z
  simp only [dz_apply, p2Op_fun, p2Op_apply, dzBar_apply]
  rw [Complex.planarWirtingerDeriv_comp (f.differentiableAt (conj z)) conjCLE.differentiableAt]
  simp

lemma dzBar_p2Op (f : SmoothPlane) : dzBar (p2Op f) = p2Op (dz f) := by
  have h := congrArg p2Op (dz_p2Op (p2Op f))
  simpa using h.symm

/-- Antilinear `P₂T` operator `(P₂T f)(z) = conj (f (conj z))`. -/
def p2TOp (f : SmoothPlane) : SmoothPlane :=
  ⟨fun z ↦ conj (f (conj z)), conjCLE.contDiff.comp (f.contDiff.comp conjCLE.contDiff)⟩

@[simp] lemma p2TOp_apply (f : SmoothPlane) (z : ℂ) :
    p2TOp f z = conj (f (conj z)) := by rfl

@[simp] lemma p2TOp_p2TOp (f : SmoothPlane) : p2TOp (p2TOp f) = f := by
  ext z; simp

lemma p2TOp_add (f g : SmoothPlane) : p2TOp (f + g) = p2TOp f + p2TOp g := by
  ext z; simp

lemma p2TOp_mul (f g : SmoothPlane) : p2TOp (f * g) = p2TOp f * p2TOp g := by
  ext z; simp

lemma p2TOp_smul (c : ℂ) (f : SmoothPlane) : p2TOp (c • f) = conj c • p2TOp f := by
  ext z; simp

@[simp] lemma p2TOp_zCoord : p2TOp zCoord = zCoord := by ext z; simp
@[simp] lemma p2TOp_zBarCoord : p2TOp zBarCoord = zBarCoord := by ext z; simp

lemma p2TOp_cexpOf (f : SmoothPlane) : p2TOp (cexpOf f) = cexpOf (p2TOp f) := by
  ext z; simp [Complex.exp_conj]

lemma p2TOp_polyZBar {P : Polynomial ℂ} (hP : ∀ k, (P.coeff k).im = 0) :
    p2TOp (polyZBar P) = polyZBar P := by
  ext z
  simp only [p2TOp_apply, polyZBar_apply, conj_conj]
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, Complex.conj_eq_iff_im.mpr (hP k)]

lemma dz_p2TOp (f : SmoothPlane) : dz (p2TOp f) = p2TOp (dz f) := by
  ext z
  have hfun : (p2TOp f : ℂ → ℂ) = fun w ↦ conj ((p2Op f) w) := by ext w; simp
  simp only [dz_apply, hfun, p2TOp_apply]
  rw [Complex.planarWirtingerDeriv_conj_comp, ← dzBar_apply, dzBar_p2Op, p2Op_apply, dz_apply]

lemma dzBar_p2TOp (f : SmoothPlane) : dzBar (p2TOp f) = p2TOp (dzBar f) := by
  ext z
  have hfun : (p2TOp f : ℂ → ℂ) = fun w ↦ conj ((p2Op f) w) := by ext w; simp
  simp only [dzBar_apply, hfun, p2TOp_apply]
  rw [Complex.planarWirtingerDerivBar_conj_comp, ← dz_apply, dz_p2Op, p2Op_apply, dzBar_apply]

/-! ### Planar Laplacian and real-coordinate Schrödinger bridge (Eqs. (2)–(3)) -/

/-- Exact relation `4 ∂_z ∂_{\bar z} f = Δ f` for `C²` planar functions. -/
theorem four_mul_planarWirtingerDeriv_planarWirtingerDerivBar_eq_laplacian
    {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    (4 : ℂ) * Complex.planarWirtingerDeriv (Complex.planarWirtingerDerivBar f) z = Δ f z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt (fun y ↦ fderiv ℝ f y 1) ((fderiv ℝ (fderiv ℝ f) z).flip 1) z := by
    simpa using hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)
  have hI : HasFDerivAt (fun y ↦ fderiv ℝ f y I) ((fderiv ℝ (fderiv ℝ f) z).flip I) z := by
    simpa using hD.hasFDerivAt.clm_apply (hasFDerivAt_const I z)
  have hdubar : Complex.planarWirtingerDerivBar f =
      fun y ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f y 1 + I * fderiv ℝ f y I) :=
    funext (Complex.planarWirtingerDerivBar_eq_fderiv f)
  have hsymm : fderiv ℝ (fderiv ℝ f) z I 1 = fderiv ℝ (fderiv ℝ f) z 1 I :=
    hf.isSymmSndFDerivAt (by simp) I 1
  have hlap : Δ f z = fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z I I := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    dsimp only
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp
  rw [Complex.planarWirtingerDeriv_eq_fderiv, hdubar,
    ((h1.fun_add (hI.const_mul I)).const_mul (2 : ℂ)⁻¹).fderiv, hlap]
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hsymm]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Real-coordinate two-dimensional complex oscillator Schrödinger operator
`-Δ f + (ω₁² x₁² + ω₂² x₂² + 2 i g x₁ x₂) f`. -/
noncomputable def quadSchrodingerOp (ω₁ ω₂ g : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -Δ f z + ((ω₁ ^ 2 * z.re ^ 2 + ω₂ ^ 2 * z.im ^ 2 : ℝ) +
    2 * I * (g : ℂ) * (z.re : ℂ) * (z.im : ℂ)) * f z

@[simp]
lemma quadSchrodingerOp_apply (ω₁ ω₂ g : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    quadSchrodingerOp ω₁ ω₂ g f z = -Δ f z + ((ω₁ ^ 2 * z.re ^ 2 + ω₂ ^ 2 * z.im ^ 2 : ℝ) +
      2 * I * (g : ℂ) * (z.re : ℂ) * (z.im : ℂ)) * f z := by rfl

/-- Complex-coordinate Wirtinger quadratic Hamiltonian
`-4 ∂_z ∂_{\bar z} f + (4a² z \bar z + 8ab \bar z²) f`. -/
noncomputable def quadWirtingerOp (a b : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -4 * Complex.planarWirtingerDeriv (Complex.planarWirtingerDerivBar f) z +
    (4 * a ^ 2 * z * conj z + 8 * a * b * conj z ^ 2) * f z

@[simp]
lemma quadWirtingerOp_apply (a b : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    quadWirtingerOp a b f z =
      -4 * Complex.planarWirtingerDeriv (Complex.planarWirtingerDerivBar f) z +
        (4 * a ^ 2 * z * conj z + 8 * a * b * conj z ^ 2) * f z := by rfl

/-- Equivalence of the real-variable quadratic Schrödinger operator and the Wirtinger quadratic
Hamiltonian under `g = -(ω₁² - ω₂²)/2`, `(2a)² = (ω₁² + ω₂²)/2`, and `b = -g / (8a)`. -/
theorem quadSchrodinger_eq_wirtinger {ω₁ ω₂ : ℝ} {a : ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (ha_ne : a ≠ 0)
    (ha : (2 * a) ^ 2 = (((ω₁ ^ 2 + ω₂ ^ 2) / 2 : ℝ) : ℂ)) :
    let g : ℝ := -((ω₁ ^ 2 - ω₂ ^ 2) / 2)
    let b : ℂ := -(g : ℂ) / (8 * a)
    quadSchrodingerOp ω₁ ω₂ g f z = quadWirtingerOp a b f z := by
  intro g b
  have hlap := four_mul_planarWirtingerDeriv_planarWirtingerDerivBar_eq_laplacian hf
  have ha2 : 4 * a ^ 2 = (((ω₁ ^ 2 + ω₂ ^ 2) / 2 : ℝ) : ℂ) := by
    calc 4 * a ^ 2 = (2 * a) ^ 2 := by ring
      _ = _ := ha
  have hab : 8 * a * b = -(g : ℂ) := by
    dsimp only [b]
    field_simp [ha_ne]
  have hzzb : z * conj z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_apply]
    push_cast; ring
  have hzb2 : conj z ^ 2 = ((z.re ^ 2 - z.im ^ 2 : ℝ) : ℂ) -
      2 * I * (z.re : ℂ) * (z.im : ℂ) := by
    apply Complex.ext
    · simp [sq]
    · simp [sq]; ring
  have hpot : 4 * a ^ 2 * z * conj z + 8 * a * b * conj z ^ 2 =
      ((ω₁ ^ 2 * z.re ^ 2 + ω₂ ^ 2 * z.im ^ 2 : ℝ) : ℂ) +
        2 * I * (g : ℂ) * (z.re : ℂ) * (z.im : ℂ) := by
    rw [mul_assoc (4 * a ^ 2), ha2, hab, hzzb, hzb2]
    have hg : (g : ℂ) = -(((ω₁ ^ 2 - ω₂ ^ 2) / 2 : ℝ) : ℂ) := by
      simp only [g]; push_cast; ring
    rw [hg]
    push_cast
    ring
  rw [quadSchrodingerOp, quadWirtingerOp, ← hlap, hpot]
  ring

/-- Counterexample showing that `b = +g / (8a)` fails to match the real-variable quadratic
Schrödinger operator when `ω₁ = 2` and `ω₂ = 0`. -/
theorem erratum_eq2_3_literal_ne :
    let ω₁ : ℝ := 2
    let ω₂ : ℝ := 0
    let g : ℝ := -((ω₁ ^ 2 - ω₂ ^ 2) / 2)
    let a : ℂ := ((Real.sqrt ((ω₁ ^ 2 + ω₂ ^ 2) / 2) / 2 : ℝ) : ℂ)
    let bLit : ℂ := (g : ℂ) / (8 * a)
    quadSchrodingerOp ω₁ ω₂ g (fun _ ↦ (1 : ℂ)) (1 : ℂ) ≠
      quadWirtingerOp a bLit (fun _ ↦ (1 : ℂ)) (1 : ℂ) := by
  intro ω₁ ω₂ g a bLit
  have hsq : Real.sqrt ((ω₁ ^ 2 + ω₂ ^ 2) / 2) = Real.sqrt 2 := by
    norm_num [ω₁, ω₂]
  have ha_ne : a ≠ 0 := by
    dsimp only [a]
    rw [hsq]
    norm_num
  have ha2 : 4 * a ^ 2 = (2 : ℂ) := by
    dsimp only [a]
    rw [hsq]
    norm_cast
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hab : 8 * a * bLit = (-2 : ℂ) := by
    dsimp only [bLit, g]
    have hg : (((-((ω₁ ^ 2 - ω₂ ^ 2) / 2 : ℝ)) : ℝ) : ℂ) = (-2 : ℂ) := by
      norm_num [ω₁, ω₂]
    rw [hg]
    field_simp [ha_ne]
  have h1 : quadSchrodingerOp ω₁ ω₂ g (fun _ ↦ (1 : ℂ)) (1 : ℂ) = 4 := by
    simp only [quadSchrodingerOp, InnerProductSpace.laplacian_const, Pi.zero_apply, one_re, one_im,
      mul_one, ω₁, ω₂, g]
    norm_num
  have h2 : quadWirtingerOp a bLit (fun _ ↦ (1 : ℂ)) (1 : ℂ) = 0 := by
    have hbar : Complex.planarWirtingerDerivBar (fun _ : ℂ ↦ (1 : ℂ)) = 0 :=
      funext (Complex.planarWirtingerDerivBar_const 1)
    simp only [quadWirtingerOp, hbar, Complex.planarWirtingerDeriv_zero, map_one, one_pow, mul_one]
    rw [ha2, hab]
    norm_num
  rw [h1, h2]
  norm_num

end Papers.arxiv_2111_01617

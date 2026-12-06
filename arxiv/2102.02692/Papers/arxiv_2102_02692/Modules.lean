module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. P. Fatelo, N. Martins-Ferreira,
   "Mobility spaces and geodesics for the n-sphere", arXiv:2102.02692v1,
   https://arxiv.org/abs/2102.02692v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2102_02692.MobiSpace
import Mathlib.Tactic.NoncommRing

/-!
# Comparison with Modules over a Ring

This module formalizes Section 5 of Fatelo and Martins-Ferreira,
*Mobility spaces and geodesics for the n-sphere* (`arXiv:2102.02692v1`), establishing the mutual
equivalence between unitary rings containing `(1 + 1)⁻¹` (respectively modules over such rings)
and mobi algebras containing `2` with `p(0, 1/2, 2) = 1` (respectively pointed affine mobi
spaces over such mobi algebras), together with the projectile module isomorphism.

## Main declarations

- `Papers.arxiv_2102_02692.MobiAlgebra.ofRing`: a unitary ring `A` containing `half` with
  `(1 + 1) * half = 1` is a mobi algebra under `p(a, b, c) = a + b * c - b * a`.
- `Papers.arxiv_2102_02692.AffineMobiSpace.ofModule`: Theorem 5.1,
  a left `A`-module `X` is an affine mobi space under `q(x, a, y) = (1 - a) • x + a • y`.
- `Papers.arxiv_2102_02692.ringOfMobiAlgebra`: Theorem 5.2, ring
  structure on a mobi algebra `A` containing `two` with `p(0, half, two) = 1`.
- `Papers.arxiv_2102_02692.addCommGroupOfAffineMobiSpace`,
  `Papers.arxiv_2102_02692.moduleOfAffineMobiSpace`: Theorem 5.2,
  abelian group and left `A`-module structures on a pointed affine `A`-mobi space `(X, q, e)`.
- `Papers.arxiv_2102_02692.module_to_mobi_to_module`: Proposition 5.3.
- `Papers.arxiv_2102_02692.mobi_to_module_to_mobi`: Proposition 5.4.
- `Papers.arxiv_2102_02692.affineMobiSpaceProjectileReal`,
  `Papers.arxiv_2102_02692.projectileAddGroup`, `Papers.arxiv_2102_02692.projectileModule`,
  `Papers.arxiv_2102_02692.projectileAddGroup_add_eq`,
  `Papers.arxiv_2102_02692.projectileModule_smul_eq`,
  `Papers.arxiv_2102_02692.projectile_module_to_mobi`,
  `Papers.arxiv_2102_02692.projectileEquiv`,
  `Papers.arxiv_2102_02692.projectileEquiv_intertwines_derived`: derivation of the projectile
  module from Theorem 5.2 on the `ℝ`-extended projectile affine mobi space, Theorem 5.1 roundtrip,
  and isomorphism `f(x, s) = (x + (s² - s) • k, s)` to `EuclideanSpace ℝ (Fin n) × ℝ`.

## Source correspondence

- Theorem 5.1
- Theorem 5.2
- Proposition 5.3
- Proposition 5.4
- Projectile module example (Section 5, following Proposition 5.4)
-/

public section

namespace Papers.arxiv_2102_02692

open MobiAlgebra MobiSpace

section ModuleToMobi

variable {A : Type*} [Ring A]

private lemma half_add_half_eq_one {half : A} (hhalf : (1 + 1) * half = 1) :
    half + half = 1 := by
  simpa [add_mul] using hhalf

private lemma half_comm_ring {half : A} (hhalf : (1 + 1) * half = 1) (x : A) :
    half * x = x * half := by
  have h1 : half + half = 1 := half_add_half_eq_one hhalf
  have h2 : (half + half) * x = x * (half + half) := by rw [h1, one_mul, mul_one]
  have h3 : half * x + half * x = x * half + x * half := by
    simpa [add_mul, mul_add] using h2
  calc
    half * x = half * ((half + half) * x) := by rw [h1, one_mul]
    _ = half * (half * x + half * x) := by rw [add_mul]
    _ = half * (x * half + x * half) := congrArg (half * ·) h3
    _ = (half * x) * half + (half * x) * half := by simp only [mul_add, mul_assoc]
    _ = (half * x + half * x) * half := by rw [add_mul]
    _ = (x * half + x * half) * half := congrArg (· * half) h3
    _ = (x * (half + half)) * half := by rw [mul_add]
    _ = x * half := by rw [h1, mul_one]

private lemma one_sub_half_comm_ring {half : A} (hhalf : (1 + 1) * half = 1) (x : A) :
    (1 - half) * x = x * (1 - half) := by
  calc
    (1 - half) * x = x - half * x := by noncomm_ring
    _ = x - x * half := by rw [half_comm_ring hhalf x]
    _ = x * (1 - half) := by noncomm_ring

/-- Theorem 5.1, algebra part: any unitary ring `A` containing
`half` with `(1 + 1) * half = 1` forms a mobi algebra under `p(a, b, c) = a + b * c - b * a`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def MobiAlgebra.ofRing (half : A) (hhalf : (1 + 1) * half = 1) : MobiAlgebra A where
  p a b c := a + b * c - b * a
  zero := 0
  half := half
  one := 1
  alg_mu := by
    have h1 := half_add_half_eq_one hhalf
    rw [mul_zero, add_zero, mul_one]
    exact sub_eq_of_eq_add h1.symm
  alg_01 a := by simp
  alg_idem a b := by simp
  alg_0 a b := by simp
  alg_1 a b := by simp
  alg_cancel {a b₁ b₂} h := by
    have h1 : half * b₁ = half * b₂ := by
      have hsub := congrArg (fun z ↦ z - a + half * a) h
      simpa [sub_add_cancel] using hsub
    have h2 : (1 + 1) * (half * b₁) = (1 + 1) * (half * b₂) :=
      congrArg ((1 + 1) * ·) h1
    simpa [← mul_assoc, hhalf] using h2
  alg_homo a b c₁ c₂ c₃ := by
    noncomm_ring
  alg_medial a₁ a₂ b₁ b₂ c := by
    have hc1 := half_comm_ring hhalf a₁
    have hc2 := half_comm_ring hhalf a₂
    have hc3 := half_comm_ring hhalf b₁
    have hc4 := half_comm_ring hhalf b₂
    have hc5 := half_comm_ring hhalf c
    calc
      a₁ + c * b₁ - c * a₁ + half * (a₂ + c * b₂ - c * a₂) - half * (a₁ + c * b₁ - c * a₁)
        = a₁ + c * b₁ - c * a₁ + (half * c) * b₂ - (half * c) * a₂ +
            half * a₂ - half * a₁ - (half * c) * b₁ + (half * c) * a₁ := by
          noncomm_ring
      _ = a₁ + c * b₁ - c * a₁ + c * (half * b₂) - c * (half * a₂) +
            half * a₂ - half * a₁ - c * (half * b₁) + c * (half * a₁) := by
          rw [hc5]
          noncomm_ring
      _ = a₁ + half * a₂ - half * a₁ + c * (b₁ + half * b₂ - half * b₁) -
            c * (a₁ + half * a₂ - half * a₁) := by
          rw [hc1, hc2, hc3, hc4]
          noncomm_ring

/-- Theorem 5.1: any left `A`-module `X` over a unitary ring `A`
containing `half` with `(1 + 1) * half = 1` is an affine mobi space over
`MobiAlgebra.ofRing half hhalf` with `q(x, a, y) = (1 - a) • x + a • y`. -/
@[instance_reducible, nolint defsWithUnderscore]
def AffineMobiSpace.ofModule (half : A) (hhalf : (1 + 1) * half = 1)
    (X : Type*) [AddCommGroup X] [Module A X] :
    @AffineMobiSpace A (MobiAlgebra.ofRing half hhalf) X :=
  let _ : MobiAlgebra A := MobiAlgebra.ofRing half hhalf
  { q := fun x a y ↦ (1 - a) • x + a • y
    space_0 := fun x y ↦ by
      change (1 - (0 : A)) • x + (0 : A) • y = x
      simp
    space_1 := fun x y ↦ by
      change (1 - (1 : A)) • x + (1 : A) • y = y
      simp
    space_idem := fun x a ↦ by
      rw [← add_smul, sub_add_cancel, one_smul]
    space_cancel := fun {x y₁ y₂} h ↦ by
      change (1 - half) • x + half • y₁ = (1 - half) • x + half • y₂ at h
      have h1 : half • y₁ = half • y₂ := add_left_cancel h
      have h2 : ((1 + 1) * half) • y₁ = ((1 + 1) * half) • y₂ := by
        simpa only [mul_smul] using congrArg ((1 + 1) • ·) h1
      rwa [hhalf, one_smul, one_smul] at h2
    space_homo := fun x y a b c ↦ by
      change (1 - b) • ((1 - a) • x + a • y) + b • ((1 - c) • x + c • y) =
        (1 - (a + b * c - b * a)) • x + (a + b * c - b * a) • y
      simp only [sub_smul, add_smul, smul_add, smul_sub, mul_smul, one_smul]
      abel
    space_affine := fun x₁ x₂ y₁ y₂ a ↦ by
      have hcomm : half * a = a * half := half_comm_ring hhalf a
      have hcomm1 : (1 - half) * (1 - a) = (1 - a) * (1 - half) :=
        one_sub_half_comm_ring hhalf (1 - a)
      have hcomm2 : half * (1 - a) = (1 - a) * half :=
        half_comm_ring hhalf (1 - a)
      have hcomm3 : (1 - half) * a = a * (1 - half) :=
        one_sub_half_comm_ring hhalf a
      change (1 - half) • ((1 - a) • x₁ + a • y₁) + half • ((1 - a) • x₂ + a • y₂) =
        (1 - a) • ((1 - half) • x₁ + half • x₂) + a • ((1 - half) • y₁ + half • y₂)
      simp only [smul_add, ← mul_smul, hcomm, hcomm1, ← hcomm2, hcomm3]
      abel }

/-- Ring-homomorphism formulation of Theorem 5.1: given a ring
homomorphism `φ : A →+* AddMonoid.End X`, `q(x, a, y) = φ (1 - a) x + φ a y` defines an affine
mobi space structure on `X`. -/
@[instance_reducible, nolint defsWithUnderscore]
def AffineMobiSpace.ofRingHom (half : A) (hhalf : (1 + 1) * half = 1)
    {X : Type*} [AddCommGroup X] (φ : A →+* AddMonoid.End X) :
    @AffineMobiSpace A (MobiAlgebra.ofRing half hhalf) X :=
  let _ : Module A X := Module.compHom X φ
  AffineMobiSpace.ofModule half hhalf X

end ModuleToMobi

section MobiToModule

variable {A : Type*} [MobiAlgebra A]

/-- Addition `a + b = p(0, 2, p(a, half, b))` induced on a mobi algebra `A` by an element `two`
with `p(0, half, two) = 1`. -/
@[nolint defsWithUnderscore]
def mobiAdd (two : A) (a b : A) : A :=
  p zero two (p a half b)

/-- Negation `-a = p(0, p(1, 2, 0), a)` induced on a mobi algebra `A`. -/
@[nolint defsWithUnderscore]
def mobiNeg (two : A) (a : A) : A :=
  p zero (p one two zero) a

/-- Vector addition `x + y = q(e, 2, q(x, half, y))` on a pointed affine `A`-mobi space
(Theorem 5.2). -/
@[nolint defsWithUnderscore]
def affineMobiAdd {X : Type*} [MobiSpace A X] (two : A) (e : X) (x y : X) : X :=
  MobiSpace.q (A := A) e two (MobiSpace.q (A := A) x half y)

/-- Negation `-x = q(e, p(1, 2, 0), x)` on a pointed affine `A`-mobi space. -/
@[nolint defsWithUnderscore]
def affineMobiNeg {X : Type*} [MobiSpace A X] (two : A) (e : X) (x : X) : X :=
  MobiSpace.q (A := A) e (p one two zero) x

/-- Scalar action `φ_a(x) = q(e, a, x)` on a pointed affine `A`-mobi space. -/
@[nolint defsWithUnderscore]
def affineMobiSmul {X : Type*} [MobiSpace A X] (e : X) (a : A) (x : X) : X :=
  MobiSpace.q (A := A) e a x

section AffineSpaceLaws

local notation "q(" x ", " a ", " y ")" => MobiSpace.q (A := A) x a y

lemma q_e_half_add (two : A) (htwo : p zero half two = one)
    {X : Type*} [AffineMobiSpace A X] (e x y : X) :
    q(e, (half : A), affineMobiAdd two e x y) = q(x, (half : A), y) := by
  calc
    q(e, (half : A), q(e, two, q(x, (half : A), y)))
      = q(e, mobiMul (half : A) two, q(x, (half : A), y)) :=
        q_right_mobiMul (A := A) e (q(x, (half : A), y)) (half : A) two
    _ = q(e, one, q(x, (half : A), y)) := by rw [mobiMul_def, htwo]
    _ = q(x, (half : A), y) := space_1 (A := A) e (q(x, (half : A), y))

lemma affineMobiAdd_assoc (two : A) (htwo : p zero half two = one)
    {X : Type*} [AffineMobiSpace A X] (e x y z : X) :
    affineMobiAdd two e (affineMobiAdd two e x y) z =
      affineMobiAdd two e x (affineMobiAdd two e y z) := by
  apply space_cancel (A := A) (x := e)
  apply space_cancel (A := A) (x := e)
  calc
    q(e, (half : A), q(e, (half : A), affineMobiAdd two e (affineMobiAdd two e x y) z))
      = q(q(e, (half : A), e), (half : A), q(affineMobiAdd two e x y, (half : A), z)) := by
        rw [space_idem (A := A), q_e_half_add two htwo e]
    _ = q(q(e, (half : A), affineMobiAdd two e x y), (half : A), q(e, (half : A), z)) :=
        AffineMobiSpace.space_affine e (affineMobiAdd two e x y) e z (half : A)
    _ = q(q(x, (half : A), y), (half : A), q(e, (half : A), z)) := by
        rw [q_e_half_add two htwo e]
    _ = q(q(x, (half : A), e), (half : A), q(y, (half : A), z)) :=
        AffineMobiSpace.space_affine x e y z (half : A)
    _ = q(q(e, (half : A), x), (half : A), q(e, (half : A), affineMobiAdd two e y z)) := by
        rw [q_half_comm (A := A) x e, q_e_half_add two htwo e]
    _ = q(q(e, (half : A), e), (half : A), q(x, (half : A), affineMobiAdd two e y z)) :=
        (AffineMobiSpace.space_affine e x e (affineMobiAdd two e y z) (half : A)).symm
    _ = q(e, (half : A), q(e, (half : A), affineMobiAdd two e x (affineMobiAdd two e y z))) := by
        rw [space_idem (A := A), q_e_half_add two htwo e]

lemma zero_affineMobiAdd (two : A) (htwo : p zero half two = one)
    {X : Type*} [AffineMobiSpace A X] (e x : X) :
    affineMobiAdd two e e x = x := by
  apply space_cancel (A := A) (x := e)
  exact q_e_half_add two htwo e e x

lemma affineMobiAdd_comm (two : A) (htwo : p zero half two = one)
    {X : Type*} [AffineMobiSpace A X] (e x y : X) :
    affineMobiAdd two e x y = affineMobiAdd two e y x := by
  apply space_cancel (A := A) (x := e)
  calc
    q(e, (half : A), affineMobiAdd two e x y) = q(x, (half : A), y) := q_e_half_add two htwo e x y
    _ = q(y, (half : A), x) := (q_half_comm (A := A) x y).symm
    _ = q(e, (half : A), affineMobiAdd two e y x) := (q_e_half_add two htwo e y x).symm

lemma affineMobiAdd_zero (two : A) (htwo : p zero half two = one)
    {X : Type*} [AffineMobiSpace A X] (e x : X) :
    affineMobiAdd two e x e = x :=
  (affineMobiAdd_comm two htwo e x e).trans (zero_affineMobiAdd two htwo e x)

lemma neg_affineMobiAdd (two : A) (htwo : p zero half two = one)
    {X : Type*} [AffineMobiSpace A X] (e x : X) :
    affineMobiAdd two e (affineMobiNeg two e x) x = e := by
  apply space_cancel (A := A) (x := e)
  have hp1 : p (p one two zero) half one = p one (p two half zero) zero := by
    calc
      p (p one two zero) half one = p (p one two zero) half (p one zero zero) := by rw [alg_0]
      _ = p one (p two half zero) zero := (alg_homo one zero two half zero).symm
  have hp2 : p two half zero = one := by
    rw [p_comm_compl, compl_half, htwo]
  calc
    q(e, (half : A), affineMobiAdd two e (affineMobiNeg two e x) x)
      = q(q(e, p one two zero, x), (half : A), x) :=
        q_e_half_add two htwo e (affineMobiNeg two e x) x
    _ = q(q(e, p one two zero, x), (half : A), q(e, one, x)) := by simp only [space_1]
    _ = q(e, p (p one two zero) half one, x) := space_homo e x (p one two zero) half one
    _ = q(e, p one (p two half zero) zero, x) := by rw [hp1]
    _ = q(e, zero, x) := by rw [hp2, alg_1]
    _ = q(e, (half : A), e) := by simp only [space_0, space_idem]

lemma affineMobiSmul_add (two : A) (htwo : p zero half two = one)
    {X : Type*} [AffineMobiSpace A X] (e : X) (a : A) (x y : X) :
    affineMobiSmul e a (affineMobiAdd two e x y) =
      affineMobiAdd two e (affineMobiSmul e a x) (affineMobiSmul e a y) := by
  apply space_cancel (A := A) (x := e)
  calc
    q(e, (half : A), q(e, a, affineMobiAdd two e x y))
      = q(q(e, a, e), (half : A), q(e, a, affineMobiAdd two e x y)) := by simp only [space_idem]
    _ = q(q(e, (half : A), e), a, q(e, (half : A), affineMobiAdd two e x y)) :=
        AffineMobiSpace.space_affine e e e (affineMobiAdd two e x y) a
    _ = q(q(e, (half : A), e), a, q(x, (half : A), y)) := by
        rw [space_idem (A := A), q_e_half_add two htwo e]
    _ = q(q(e, a, x), (half : A), q(e, a, y)) :=
        (AffineMobiSpace.space_affine e e x y a).symm
    _ = q(e, (half : A), affineMobiAdd two e (affineMobiSmul e a x) (affineMobiSmul e a y)) :=
        (q_e_half_add two htwo e (affineMobiSmul e a x) (affineMobiSmul e a y)).symm

lemma add_affineMobiSmul (two : A) (htwo : p zero half two = one)
    {X : Type*} [AffineMobiSpace A X] (e : X) (a b : A) (x : X) :
    affineMobiSmul e (mobiAdd two a b) x =
      affineMobiAdd two e (affineMobiSmul e a x) (affineMobiSmul e b x) := by
  have hp : p zero half (mobiAdd two a b) = p a half b :=
    q_e_half_add two htwo (zero : A) a b
  apply space_cancel (A := A) (x := e)
  calc
    q(e, (half : A), q(e, mobiAdd two a b, x))
      = q(q(e, zero, x), (half : A), q(e, mobiAdd two a b, x)) := by simp only [space_0]
    _ = q(e, p zero half (mobiAdd two a b), x) :=
        space_homo e x zero half (mobiAdd two a b)
    _ = q(e, p a half b, x) := by rw [hp]
    _ = q(q(e, a, x), (half : A), q(e, b, x)) := (space_homo e x a half b).symm
    _ = q(e, (half : A), affineMobiAdd two e (affineMobiSmul e a x) (affineMobiSmul e b x)) :=
        (q_e_half_add two htwo e (affineMobiSmul e a x) (affineMobiSmul e b x)).symm

lemma mul_affineMobiSmul {X : Type*} [MobiSpace A X] (e : X) (a b : A) (x : X) :
    affineMobiSmul e (mobiMul a b) x = affineMobiSmul e a (affineMobiSmul e b x) :=
  (q_right_mobiMul (A := A) e x a b).symm

lemma one_affineMobiSmul {X : Type*} [MobiSpace A X] (e x : X) :
    affineMobiSmul e (one : A) x = x :=
  space_1 (A := A) e x

lemma zero_affineMobiSmul {X : Type*} [MobiSpace A X] (e x : X) :
    affineMobiSmul e (zero : A) x = e :=
  space_0 (A := A) e x

lemma affineMobiSmul_zero {X : Type*} [MobiSpace A X] (e : X) (a : A) :
    affineMobiSmul e a e = e :=
  space_idem (A := A) e a

/-- Theorem 5.2, abelian group structure on `(X, q, e)`. -/
@[instance_reducible, nolint defsWithUnderscore]
def addCommGroupOfAffineMobiSpace (two : A) (htwo : p zero half two = one)
    {X : Type*} [AffineMobiSpace A X] (e : X) : AddCommGroup X :=
  let instZero : Zero X := ⟨e⟩
  let instAdd : Add X := ⟨affineMobiAdd two e⟩
  let instNeg : Neg X := ⟨affineMobiNeg two e⟩
  { add := affineMobiAdd two e
    add_assoc := affineMobiAdd_assoc two htwo e
    zero := e
    zero_add := zero_affineMobiAdd two htwo e
    add_zero := affineMobiAdd_zero two htwo e
    neg := affineMobiNeg two e
    neg_add_cancel := neg_affineMobiAdd two htwo e
    add_comm := affineMobiAdd_comm two htwo e
    nsmul := nsmulRec
    zsmul := zsmulRec }

/-- Theorem 5.2, ring structure on a mobi algebra `A` containing `two`
with `p(0, half, two) = 1`. -/
@[instance_reducible, nolint defsWithUnderscore]
def ringOfMobiAlgebra (two : A) (htwo : p zero half two = one) : Ring A :=
  let _ : AddCommGroup A := addCommGroupOfAffineMobiSpace two htwo (zero : A)
  { toAddCommGroup := inferInstance
    mul := mobiMul
    mul_assoc := fun a b c ↦ by
      change affineMobiSmul (zero : A) (mobiMul a b) c =
        affineMobiSmul (zero : A) a (affineMobiSmul (zero : A) b c)
      exact mul_affineMobiSmul (zero : A) a b c
    one := one
    one_mul := fun a ↦ by
      change affineMobiSmul (zero : A) (one : A) a = a
      exact one_affineMobiSmul (zero : A) a
    mul_one := fun a ↦ by
      change p zero a one = a
      exact alg_01 (A := A) a
    left_distrib := fun a b c ↦ affineMobiSmul_add two htwo (zero : A) a b c
    right_distrib := fun a b c ↦ add_affineMobiSmul two htwo (zero : A) a b c
    zero_mul := fun a ↦ by
      change affineMobiSmul (zero : A) (zero : A) a = (zero : A)
      exact zero_affineMobiSmul (zero : A) a
    mul_zero := fun a ↦ affineMobiSmul_zero (zero : A) a }

/-- Theorem 5.2: left `A`-module structure on a pointed affine
`A`-mobi space `(X, q, e)` over `ringOfMobiAlgebra two htwo`. -/
@[instance_reducible, nolint defsWithUnderscore]
def moduleOfAffineMobiSpace (two : A) (htwo : p zero half two = one)
    {X : Type*} [AffineMobiSpace A X] (e : X) :
    @Module A X (ringOfMobiAlgebra two htwo).toSemiring
      (addCommGroupOfAffineMobiSpace two htwo e).toAddCommMonoid :=
  let _ : Ring A := ringOfMobiAlgebra two htwo
  let _ : AddCommGroup X := addCommGroupOfAffineMobiSpace two htwo e
  { smul := affineMobiSmul e
    one_smul := one_affineMobiSmul e
    mul_smul := mul_affineMobiSmul e
    smul_zero := affineMobiSmul_zero e
    smul_add := affineMobiSmul_add two htwo e
    add_smul := add_affineMobiSmul two htwo e
    zero_smul := zero_affineMobiSmul e }

end AffineSpaceLaws

end MobiToModule

section RoundTrip

/-- Proposition 5.3: converting a left `A`-module `X` (where
`(1 + 1) * half = 1`) into an affine mobi space via Theorem 5.1 and back into a module via
Theorem 5.2 with `two = 1 + 1` and `e = 0` recovers the original ring and module operations. -/
theorem module_to_mobi_to_module {A : Type*} [Ring A] (half : A) (hhalf : (1 + 1) * half = 1)
    {X : Type*} [AddCommGroup X] [Module A X] :
    let _ : MobiAlgebra A := MobiAlgebra.ofRing half hhalf
    let _ : AffineMobiSpace A X := AffineMobiSpace.ofModule half hhalf X
    have htwo : MobiAlgebra.p (0 : A) half (1 + 1) = (1 : A) := by
      change 0 + half * (1 + 1) - half * 0 = 1
      rw [mul_zero, sub_zero, zero_add, half_comm_ring hhalf]
      exact hhalf
    (∀ a b : A, (ringOfMobiAlgebra (1 + 1) htwo).add a b = a + b) ∧
    (∀ a b : A, (ringOfMobiAlgebra (1 + 1) htwo).mul a b = a * b) ∧
    (∀ x y : X, (addCommGroupOfAffineMobiSpace (1 + 1) htwo (0 : X)).add x y = x + y) ∧
    (∀ (a : A) (x : X),
      (moduleOfAffineMobiSpace (1 + 1) htwo (0 : X)).smul a x = a • x) := by
  let _ : MobiAlgebra A := MobiAlgebra.ofRing half hhalf
  let _ : AffineMobiSpace A X := AffineMobiSpace.ofModule half hhalf X
  have htwo : MobiAlgebra.p (0 : A) half (1 + 1) = (1 : A) := by
    change 0 + half * (1 + 1) - half * 0 = 1
    rw [mul_zero, sub_zero, zero_add, half_comm_ring hhalf]
    exact hhalf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    change 0 + (1 + 1) * (a + half * b - half * a) - (1 + 1) * 0 = a + b
    calc
      0 + (1 + 1) * (a + half * b - half * a) - (1 + 1) * 0
        = (1 + 1) * a + ((1 + 1) * half) * b - ((1 + 1) * half) * a := by
          noncomm_ring
      _ = (1 + 1) * a + 1 * b - 1 * a := by rw [hhalf]
      _ = a + b := by noncomm_ring
  · intro a b
    change 0 + a * b - a * 0 = a * b
    simp
  · intro x y
    change (1 - (1 + 1 : A)) • (0 : X) + (1 + 1 : A) • ((1 - half) • x + half • y) = x + y
    have h1 : (1 + 1 : A) • ((1 - half) • x + half • y) = x + y := by
      have hsub : (1 + 1) * (1 - half) = 1 := by
        calc
          (1 + 1) * (1 - half) = (1 + 1) - (1 + 1) * half := by noncomm_ring
          _ = (1 + 1) - 1 := by rw [hhalf]
          _ = 1 := by noncomm_ring
      calc
        (1 + 1 : A) • ((1 - half) • x + half • y)
          = ((1 + 1) * (1 - half)) • x + ((1 + 1) * half) • y := by
            rw [smul_add, ← mul_smul, ← mul_smul]
        _ = (1 : A) • x + (1 : A) • y := by rw [hsub, hhalf]
        _ = x + y := by simp
    simpa using h1
  · intro a x
    change (1 - a) • (0 : X) + a • x = a • x
    simp

private lemma mobi_to_module_to_mobi_aux {A : Type*} [MobiAlgebra A]
    (two : A) (htwo : p zero half two = one)
    {Y : Type*} [AffineMobiSpace A Y] (f : Y) (x y : Y) (a : A) :
    let _ : Ring A := ringOfMobiAlgebra two htwo
    let _ : AddCommGroup Y := addCommGroupOfAffineMobiSpace two htwo f
    let _ : Module A Y := moduleOfAffineMobiSpace two htwo f
    have hhalf : (1 + 1 : A) * half = 1 := by
      change mobiMul (mobiAdd two one one) half = one
      rw [mobiMul_half_eq_half_mobiMul, mobiMul_def]
      exact (q_e_half_add two htwo (zero : A) one one).trans (alg_idem one half)
    (AffineMobiSpace.ofModule (half : A) hhalf Y).q x a y = MobiSpace.q (A := A) x a y := by
  let _ : Ring A := ringOfMobiAlgebra two htwo
  let _ : AddCommGroup Y := addCommGroupOfAffineMobiSpace two htwo f
  let _ : Module A Y := moduleOfAffineMobiSpace two htwo f
  have hhalf : (1 + 1 : A) * half = 1 := by
    change mobiMul (mobiAdd two one one) half = one
    rw [mobiMul_half_eq_half_mobiMul, mobiMul_def]
    exact (q_e_half_add two htwo (zero : A) one one).trans (alg_idem one half)
  have h1a : (1 - a : A) = compl a := by
    apply space_cancel_left (A := A) (y := a)
    have hadd := q_e_half_add two htwo (zero : A) (1 - a : A) a
    have hsub : (1 - a : A) + a = 1 := sub_add_cancel (1 : A) a
    change p zero half ((1 - a : A) + a) = p (1 - a : A) half a at hadd
    rw [hsub] at hadd
    change p zero half one = p (1 - a : A) half a at hadd
    rw [alg_01] at hadd
    exact hadd.symm.trans (p_compl_half_self a).symm
  change affineMobiAdd two f (affineMobiSmul f (1 - a : A) x) (affineMobiSmul f a y) =
    MobiSpace.q (A := A) x a y
  apply space_cancel (A := A) (x := f)
  calc
    MobiSpace.q (A := A) f half
        (affineMobiAdd two f (affineMobiSmul f (1 - a : A) x) (affineMobiSmul f a y))
      = MobiSpace.q (A := A) (MobiSpace.q (A := A) f (compl a) x) half
          (MobiSpace.q (A := A) f a y) := by
        rw [q_e_half_add two htwo f, affineMobiSmul, affineMobiSmul, h1a]
    _ = MobiSpace.q (A := A) (MobiSpace.q (A := A) x a f) half
          (MobiSpace.q (A := A) f a y) := by
        rw [← q_comm_compl (A := A) f x a]
    _ = MobiSpace.q (A := A) (MobiSpace.q (A := A) x half f) a
          (MobiSpace.q (A := A) f half y) :=
        AffineMobiSpace.space_affine x f f y a
    _ = MobiSpace.q (A := A) (MobiSpace.q (A := A) f half x) a
          (MobiSpace.q (A := A) f half y) := by
        rw [q_half_comm (A := A) f x]
    _ = MobiSpace.q (A := A) f half (MobiSpace.q (A := A) x a y) := by
        have h5 := AffineMobiSpace.space_affine f x f y a
        calc
          MobiSpace.q (A := A) (MobiSpace.q (A := A) f half x) a
              (MobiSpace.q (A := A) f half y)
            = MobiSpace.q (A := A) (MobiSpace.q (A := A) f a f) half
                (MobiSpace.q (A := A) x a y) := h5.symm
          _ = MobiSpace.q (A := A) f half (MobiSpace.q (A := A) x a y) := by
              rw [space_idem (A := A)]

/-- Proposition 5.4: converting a pointed affine `A`-mobi space `(X, q, e)`
(where `p(0, half, two) = 1`) into a module via Theorem 5.2 and back into an affine mobi space via
Theorem 5.1 recovers the original mobi algebra operation `p` and mobi space operation `q`. -/
theorem mobi_to_module_to_mobi {A : Type*} [MobiAlgebra A]
    {X : Type*} [AffineMobiSpace A X] (two : A) (htwo : p zero half two = one) (e : X) :
    let _ : Ring A := ringOfMobiAlgebra two htwo
    let _ : AddCommGroup X := addCommGroupOfAffineMobiSpace two htwo e
    let _ : Module A X := moduleOfAffineMobiSpace two htwo e
    have hhalf : (1 + 1 : A) * half = 1 := by
      change mobiMul (mobiAdd two one one) half = one
      rw [mobiMul_half_eq_half_mobiMul, mobiMul_def]
      exact (q_e_half_add two htwo (zero : A) one one).trans (alg_idem one half)
    (∀ a b c : A, (MobiAlgebra.ofRing (half : A) hhalf).p a b c = p a b c) ∧
    (∀ (x y : X) (a : A),
      (AffineMobiSpace.ofModule (half : A) hhalf X).q x a y = MobiSpace.q (A := A) x a y) := by
  let _ : Ring A := ringOfMobiAlgebra two htwo
  let _ : AddCommGroup X := addCommGroupOfAffineMobiSpace two htwo e
  let _ : Module A X := moduleOfAffineMobiSpace two htwo e
  have hhalf : (1 + 1 : A) * half = 1 := by
    change mobiMul (mobiAdd two one one) half = one
    rw [mobiMul_half_eq_half_mobiMul, mobiMul_def]
    exact (q_e_half_add two htwo (zero : A) one one).trans (alg_idem one half)
  refine ⟨fun a b c ↦ ?_, fun x y a ↦ ?_⟩
  · have hA := mobi_to_module_to_mobi_aux two htwo (zero : A) a c b
    calc
      (MobiAlgebra.ofRing (half : A) hhalf).p a b c
        = a + b * c - b * a := rfl
      _ = (1 - b) * a + b * c := by noncomm_ring
      _ = p a b c := hA
  · exact mobi_to_module_to_mobi_aux two htwo e x y a

end RoundTrip

section ProjectileModule

lemma half_real_spec : (1 + 1 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num

/-- Extension of the projectile affine mobi space from `[0, 1]` to the
mobi algebra `(ℝ, p, 0, 1/2, 1)`. -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def affineMobiSpaceProjectileReal {n : ℕ} (k : EuclideanSpace ℝ (Fin n)) :
    @AffineMobiSpace ℝ (MobiAlgebra.ofRing (1 / 2 : ℝ) half_real_spec)
      (EuclideanSpace ℝ (Fin n) × ℝ) :=
  let _ : MobiAlgebra ℝ := MobiAlgebra.ofRing (1 / 2 : ℝ) half_real_spec
  { q := fun p₁ a p₂ ↦
      (p₁.1 + a • (p₂.1 - p₁.1) + (a * (1 - a) * (p₂.2 - p₁.2) ^ 2) • k,
        p₁.2 + a * (p₂.2 - p₁.2))
    space_0 := fun p₁ p₂ ↦ by
      apply Prod.ext
      · change p₁.1 + (0 : ℝ) • (p₂.1 - p₁.1) +
            ((0 : ℝ) * (1 - 0) * (p₂.2 - p₁.2) ^ 2) • k = p₁.1
        simp
      · change p₁.2 + (0 : ℝ) * (p₂.2 - p₁.2) = p₁.2
        simp
    space_1 := fun p₁ p₂ ↦ by
      apply Prod.ext
      · change p₁.1 + (1 : ℝ) • (p₂.1 - p₁.1) +
            ((1 : ℝ) * (1 - 1) * (p₂.2 - p₁.2) ^ 2) • k = p₂.1
        simp
      · change p₁.2 + (1 : ℝ) * (p₂.2 - p₁.2) = p₂.2
        simp
    space_idem := fun p₁ a ↦ by
      apply Prod.ext <;> { dsimp; simp }
    space_cancel := fun {p₁ p₂ p₂'} heq ↦ by
      have hs : p₂.2 = p₂'.2 := by
        have h2 := congrArg Prod.snd heq
        change p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2) = p₁.2 + (1 / 2 : ℝ) * (p₂'.2 - p₁.2) at h2
        linarith
      have hx := congrArg Prod.fst heq
      dsimp at hx
      rw [hs] at hx
      have h1 : (1 / 2 : ℝ) • (p₂.1 - p₁.1) = (1 / 2 : ℝ) • (p₂'.1 - p₁.1) :=
        add_left_cancel (add_right_cancel hx)
      have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • (p₂.1 - p₁.1)) =
          (2 : ℝ) • ((1 / 2 : ℝ) • (p₂'.1 - p₁.1)) := congrArg ((2 : ℝ) • ·) h1
      simp only [smul_smul] at h2
      norm_num at h2
      exact Prod.ext h2 hs
    space_homo := fun p₁ p₂ a b c ↦ by
      apply Prod.ext
      · change p₁.1 + a • (p₂.1 - p₁.1) + (a * (1 - a) * (p₂.2 - p₁.2) ^ 2) • k +
            b • (p₁.1 + c • (p₂.1 - p₁.1) + (c * (1 - c) * (p₂.2 - p₁.2) ^ 2) • k -
              (p₁.1 + a • (p₂.1 - p₁.1) + (a * (1 - a) * (p₂.2 - p₁.2) ^ 2) • k)) +
            (b * (1 - b) * (p₁.2 + c * (p₂.2 - p₁.2) - (p₁.2 + a * (p₂.2 - p₁.2))) ^ 2) • k =
          p₁.1 + (a + b * c - b * a) • (p₂.1 - p₁.1) +
            ((a + b * c - b * a) * (1 - (a + b * c - b * a)) * (p₂.2 - p₁.2) ^ 2) • k
        have hring : (a + b * c - b * a) * (1 - (a + b * c - b * a)) * (p₂.2 - p₁.2) ^ 2 =
            (1 - b) * (a * (1 - a) * (p₂.2 - p₁.2) ^ 2) +
            b * (c * (1 - c) * (p₂.2 - p₁.2) ^ 2) +
            b * (1 - b) * (p₁.2 + c * (p₂.2 - p₁.2) - (p₁.2 + a * (p₂.2 - p₁.2))) ^ 2 := by
          ring
        rw [hring]
        module
      · change p₁.2 + a * (p₂.2 - p₁.2) +
            b * (p₁.2 + c * (p₂.2 - p₁.2) - (p₁.2 + a * (p₂.2 - p₁.2))) =
          p₁.2 + (a + b * c - b * a) * (p₂.2 - p₁.2)
        ring
    space_affine := fun p₁ p₂ r₁ r₂ a ↦ by
      apply Prod.ext
      · change p₁.1 + a • (r₁.1 - p₁.1) + (a * (1 - a) * (r₁.2 - p₁.2) ^ 2) • k +
            (1 / 2 : ℝ) • (p₂.1 + a • (r₂.1 - p₂.1) + (a * (1 - a) * (r₂.2 - p₂.2) ^ 2) • k -
              (p₁.1 + a • (r₁.1 - p₁.1) + (a * (1 - a) * (r₁.2 - p₁.2) ^ 2) • k)) +
            ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) *
              ((p₂.2 + a * (r₂.2 - p₂.2)) - (p₁.2 + a * (r₁.2 - p₁.2))) ^ 2) • k =
          p₁.1 + (1 / 2 : ℝ) • (p₂.1 - p₁.1) +
            ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (p₂.2 - p₁.2) ^ 2) • k +
            a • (r₁.1 + (1 / 2 : ℝ) • (r₂.1 - r₁.1) +
              ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (r₂.2 - r₁.2) ^ 2) • k -
              (p₁.1 + (1 / 2 : ℝ) • (p₂.1 - p₁.1) +
                ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (p₂.2 - p₁.2) ^ 2) • k)) +
            (a * (1 - a) * ((r₁.2 + (1 / 2 : ℝ) * (r₂.2 - r₁.2)) -
              (p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2))) ^ 2) • k
        have hk : ((1 - (1 / 2 : ℝ)) * (a * (1 - a) * (r₁.2 - p₁.2) ^ 2) +
            (1 / 2 : ℝ) * (a * (1 - a) * (r₂.2 - p₂.2) ^ 2) +
            (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) *
              ((p₂.2 + a * (r₂.2 - p₂.2)) - (p₁.2 + a * (r₁.2 - p₁.2))) ^ 2) • k =
          ((1 - a) * ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (p₂.2 - p₁.2) ^ 2) +
          a * ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (r₂.2 - r₁.2) ^ 2) +
          a * (1 - a) * ((r₁.2 + (1 / 2 : ℝ) * (r₂.2 - r₁.2)) -
            (p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2))) ^ 2) • k := by
          congr 1
          ring
        calc
          p₁.1 + a • (r₁.1 - p₁.1) + (a * (1 - a) * (r₁.2 - p₁.2) ^ 2) • k +
                (1 / 2 : ℝ) • (p₂.1 + a • (r₂.1 - p₂.1) + (a * (1 - a) * (r₂.2 - p₂.2) ^ 2) • k -
                  (p₁.1 + a • (r₁.1 - p₁.1) + (a * (1 - a) * (r₁.2 - p₁.2) ^ 2) • k)) +
                ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) *
                  ((p₂.2 + a * (r₂.2 - p₂.2)) - (p₁.2 + a * (r₁.2 - p₁.2))) ^ 2) • k
            = (p₁.1 + a • (r₁.1 - p₁.1) +
                (1 / 2 : ℝ) • ((p₂.1 + a • (r₂.1 - p₂.1)) - (p₁.1 + a • (r₁.1 - p₁.1)))) +
              ((1 - (1 / 2 : ℝ)) * (a * (1 - a) * (r₁.2 - p₁.2) ^ 2) +
                (1 / 2 : ℝ) * (a * (1 - a) * (r₂.2 - p₂.2) ^ 2) +
                (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) *
                  ((p₂.2 + a * (r₂.2 - p₂.2)) - (p₁.2 + a * (r₁.2 - p₁.2))) ^ 2) • k := by
              module
          _ = (p₁.1 + (1 / 2 : ℝ) • (p₂.1 - p₁.1) +
                a • ((r₁.1 + (1 / 2 : ℝ) • (r₂.1 - r₁.1)) -
                  (p₁.1 + (1 / 2 : ℝ) • (p₂.1 - p₁.1)))) +
              ((1 - a) * ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (p₂.2 - p₁.2) ^ 2) +
                a * ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (r₂.2 - r₁.2) ^ 2) +
                a * (1 - a) * ((r₁.2 + (1 / 2 : ℝ) * (r₂.2 - r₁.2)) -
                  (p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2))) ^ 2) • k := by
              rw [hk]
              module
          _ = p₁.1 + (1 / 2 : ℝ) • (p₂.1 - p₁.1) +
                ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (p₂.2 - p₁.2) ^ 2) • k +
                a • (r₁.1 + (1 / 2 : ℝ) • (r₂.1 - r₁.1) +
                  ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (r₂.2 - r₁.2) ^ 2) • k -
                  (p₁.1 + (1 / 2 : ℝ) • (p₂.1 - p₁.1) +
                    ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (p₂.2 - p₁.2) ^ 2) • k)) +
                (a * (1 - a) * ((r₁.2 + (1 / 2 : ℝ) * (r₂.2 - r₁.2)) -
                  (p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2))) ^ 2) • k := by
              module
      · change p₁.2 + a * (r₁.2 - p₁.2) +
            (1 / 2 : ℝ) * (p₂.2 + a * (r₂.2 - p₂.2) - (p₁.2 + a * (r₁.2 - p₁.2))) =
          p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2) +
            a * (r₁.2 + (1 / 2 : ℝ) * (r₂.2 - r₁.2) - (p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2)))
        ring }

lemma two_real_spec :
    @MobiAlgebra.p ℝ (MobiAlgebra.ofRing (1 / 2 : ℝ) half_real_spec) 0 (1 / 2 : ℝ) 2 = 1 := by
  change (0 : ℝ) + (1 / 2 : ℝ) * 2 - (1 / 2 : ℝ) * 0 = 1
  norm_num

/-- Abelian group structure on `EuclideanSpace ℝ (Fin n) × ℝ` obtained by applying Theorem 5.2
(`addCommGroupOfAffineMobiSpace`) to `affineMobiSpaceProjectileReal k` at origin `(0, 0)`. -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def projectileAddGroup {n : ℕ} (k : EuclideanSpace ℝ (Fin n)) :
    AddCommGroup (EuclideanSpace ℝ (Fin n) × ℝ) :=
  let _ : MobiAlgebra ℝ := MobiAlgebra.ofRing (1 / 2 : ℝ) half_real_spec
  let _ : AffineMobiSpace ℝ (EuclideanSpace ℝ (Fin n) × ℝ) := affineMobiSpaceProjectileReal k
  addCommGroupOfAffineMobiSpace (2 : ℝ) two_real_spec (0, 0)

/-- Left module structure on `EuclideanSpace ℝ (Fin n) × ℝ` obtained by applying Theorem 5.2
(`moduleOfAffineMobiSpace`) to `affineMobiSpaceProjectileReal k` at origin `(0, 0)`. -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def projectileModule {n : ℕ} (k : EuclideanSpace ℝ (Fin n)) :
    @Module ℝ (EuclideanSpace ℝ (Fin n) × ℝ)
      (@ringOfMobiAlgebra ℝ (MobiAlgebra.ofRing (1 / 2 : ℝ) half_real_spec)
        (2 : ℝ) two_real_spec).toSemiring
      (projectileAddGroup k).toAddCommMonoid :=
  let _ : MobiAlgebra ℝ := MobiAlgebra.ofRing (1 / 2 : ℝ) half_real_spec
  let _ : AffineMobiSpace ℝ (EuclideanSpace ℝ (Fin n) × ℝ) := affineMobiSpaceProjectileReal k
  moduleOfAffineMobiSpace (2 : ℝ) two_real_spec (0, 0)

/-- The ring induced by Theorem 5.2 (`ringOfMobiAlgebra`) on `(ℝ, p, 0, 1/2, 1)` coincides with
the standard real field operations `(+, *)` (via Proposition 5.3). -/
theorem projectileRing_eq_real :
    let _ : MobiAlgebra ℝ := MobiAlgebra.ofRing (1 / 2 : ℝ) half_real_spec
    (∀ a b : ℝ, (ringOfMobiAlgebra (2 : ℝ) two_real_spec).add a b = a + b) ∧
    (∀ a b : ℝ, (ringOfMobiAlgebra (2 : ℝ) two_real_spec).mul a b = a * b) := by
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · change (0 : ℝ) + 2 * (a + (1 / 2 : ℝ) * b - (1 / 2 : ℝ) * a) - 2 * 0 = a + b
    ring
  · change (0 : ℝ) + a * b - a * 0 = a * b
    ring

/-- Projectile addition `(x, s) + (y, t) = (x + y - 2 s t • k, s + t)` on
`EuclideanSpace ℝ (Fin n) × ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def projectileAdd {n : ℕ} (k : EuclideanSpace ℝ (Fin n))
    (p₁ p₂ : EuclideanSpace ℝ (Fin n) × ℝ) : EuclideanSpace ℝ (Fin n) × ℝ :=
  (p₁.1 + p₂.1 - (2 * p₁.2 * p₂.2) • k, p₁.2 + p₂.2)

/-- Projectile scalar multiplication `a • (x, s) = (a • x + a (1 - a) s² • k, a * s)` on
`EuclideanSpace ℝ (Fin n) × ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def projectileSmul {n : ℕ} (k : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (p₁ : EuclideanSpace ℝ (Fin n) × ℝ) : EuclideanSpace ℝ (Fin n) × ℝ :=
  (a • p₁.1 + (a * (1 - a) * p₁.2 ^ 2) • k, a * p₁.2)

/-- Theorem 5.2 applied to `affineMobiSpaceProjectileReal k` produces `projectileAdd k`
(`(x, s) + (y, t) = (x + y - 2 k s t, s + t)`). -/
theorem projectileAddGroup_add_eq {n : ℕ} (k : EuclideanSpace ℝ (Fin n))
    (p₁ p₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    (projectileAddGroup k).add p₁ p₂ = projectileAdd k p₁ p₂ := by
  apply Prod.ext
  · change (0 : EuclideanSpace ℝ (Fin n)) +
        (2 : ℝ) • ((p₁.1 + (1 / 2 : ℝ) • (p₂.1 - p₁.1) +
            ((1 / 2 : ℝ) * (1 - 1 / 2) * (p₂.2 - p₁.2) ^ 2) • k) - 0) +
        ((2 : ℝ) * (1 - 2) * ((p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2)) - 0) ^ 2) • k =
      p₁.1 + p₂.1 - (2 * p₁.2 * p₂.2) • k
    have hk : ((2 : ℝ) * (1 - 2) * ((p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2)) - 0) ^ 2 +
        (2 : ℝ) * ((1 / 2 : ℝ) * (1 - 1 / 2) * (p₂.2 - p₁.2) ^ 2)) • k =
        (-(2 * p₁.2 * p₂.2)) • k := by
      congr 1
      ring
    calc
      (0 : EuclideanSpace ℝ (Fin n)) +
            (2 : ℝ) • ((p₁.1 + (1 / 2 : ℝ) • (p₂.1 - p₁.1) +
                ((1 / 2 : ℝ) * (1 - 1 / 2) * (p₂.2 - p₁.2) ^ 2) • k) - 0) +
            ((2 : ℝ) * (1 - 2) * ((p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2)) - 0) ^ 2) • k
        = (2 : ℝ) • (p₁.1 + (1 / 2 : ℝ) • (p₂.1 - p₁.1)) +
            ((2 : ℝ) * (1 - 2) * ((p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2)) - 0) ^ 2 +
              (2 : ℝ) * ((1 / 2 : ℝ) * (1 - 1 / 2) * (p₂.2 - p₁.2) ^ 2)) • k := by
          module
      _ = (p₁.1 + p₂.1) + (-(2 * p₁.2 * p₂.2)) • k := by
          rw [hk]
          module
      _ = p₁.1 + p₂.1 - (2 * p₁.2 * p₂.2) • k := by
          rw [neg_smul, sub_eq_add_neg]
  · change (0 : ℝ) + (2 : ℝ) * ((p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2)) - 0) = p₁.2 + p₂.2
    ring

/-- Theorem 5.2 applied to `affineMobiSpaceProjectileReal k` produces `projectileSmul k`
(`φ_a(x, s) = (a x + k a (1 - a) s², a s)`). -/
theorem projectileModule_smul_eq {n : ℕ} (k : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (p₁ : EuclideanSpace ℝ (Fin n) × ℝ) :
    (projectileModule k).smul a p₁ = projectileSmul k a p₁ := by
  apply Prod.ext
  · change (0 : EuclideanSpace ℝ (Fin n)) + a • (p₁.1 - 0) +
        (a * (1 - a) * (p₁.2 - 0) ^ 2) • k =
      a • p₁.1 + (a * (1 - a) * p₁.2 ^ 2) • k
    simp
  · change (0 : ℝ) + a * (p₁.2 - 0) = a * p₁.2
    ring

/-- Theorem 5.1 applied to the Theorem 5.2 module `(projectileAddGroup k, projectileModule k)`
recovers `affineMobiSpaceProjectileReal k` (via Proposition 5.4). -/
theorem projectile_module_to_mobi {n : ℕ} (k : EuclideanSpace ℝ (Fin n)) :
    ∀ p₁ a p₂,
      (@AffineMobiSpace.ofModule ℝ
        (@ringOfMobiAlgebra ℝ (MobiAlgebra.ofRing (1 / 2 : ℝ) half_real_spec)
          (2 : ℝ) two_real_spec)
        (1 / 2 : ℝ)
        (by
          let _ : MobiAlgebra ℝ := MobiAlgebra.ofRing (1 / 2 : ℝ) half_real_spec
          have hring := projectileRing_eq_real
          change (ringOfMobiAlgebra (2 : ℝ) two_real_spec).mul
            ((ringOfMobiAlgebra (2 : ℝ) two_real_spec).add 1 1) (1 / 2 : ℝ) = 1
          rw [hring.1, hring.2]
          norm_num)
        (EuclideanSpace ℝ (Fin n) × ℝ)
        (projectileAddGroup k) (projectileModule k)).q p₁ a p₂ =
      (affineMobiSpaceProjectileReal k).q p₁ a p₂ := by
  intro p₁ a p₂
  let _ : MobiAlgebra ℝ := MobiAlgebra.ofRing (1 / 2 : ℝ) half_real_spec
  let _ : AffineMobiSpace ℝ (EuclideanSpace ℝ (Fin n) × ℝ) := affineMobiSpaceProjectileReal k
  exact (mobi_to_module_to_mobi (A := ℝ) (X := EuclideanSpace ℝ (Fin n) × ℝ)
    (2 : ℝ) two_real_spec (0, 0)).2 p₁ p₂ a

/-- Bijection `f(x, s) = (x + (s² - s) • k, s)` on `EuclideanSpace ℝ (Fin n) × ℝ`
(Section 5). -/
@[nolint defsWithUnderscore]
noncomputable def projectileEquiv {n : ℕ} (k : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃ (EuclideanSpace ℝ (Fin n) × ℝ) where
  toFun p₁ := (p₁.1 + (p₁.2 ^ 2 - p₁.2) • k, p₁.2)
  invFun p₁ := (p₁.1 - (p₁.2 ^ 2 - p₁.2) • k, p₁.2)
  left_inv p₁ := by
    apply Prod.ext <;> simp
  right_inv p₁ := by
    apply Prod.ext <;> simp

/-- `projectileEquiv` intertwines `projectileAdd` with standard addition and
`projectileSmul` with standard scalar multiplication. -/
theorem projectileEquiv_intertwines {n : ℕ} (k : EuclideanSpace ℝ (Fin n)) :
    (∀ p₁ p₂, projectileEquiv k (projectileAdd k p₁ p₂) =
      projectileEquiv k p₁ + projectileEquiv k p₂) ∧
    (∀ (a : ℝ) p₁, projectileEquiv k (projectileSmul k a p₁) =
      a • projectileEquiv k p₁) := by
  refine ⟨fun p₁ p₂ ↦ ?_, fun a p₁ ↦ ?_⟩
  · apply Prod.ext
    · dsimp [projectileEquiv, projectileAdd]
      have hring : (p₁.2 + p₂.2) ^ 2 - (p₁.2 + p₂.2) =
          (p₁.2 ^ 2 - p₁.2) + (p₂.2 ^ 2 - p₂.2) + 2 * p₁.2 * p₂.2 := by ring
      rw [hring, add_smul, add_smul]
      abel
    · rfl
  · apply Prod.ext
    · dsimp [projectileEquiv, projectileSmul]
      have hring : (a * p₁.2) ^ 2 - a * p₁.2 =
          a * (p₁.2 ^ 2 - p₁.2) - a * (1 - a) * p₁.2 ^ 2 := by ring
      rw [hring, sub_smul, mul_smul a, smul_add]
      abel
    · rfl

/-- `projectileEquiv` is a module isomorphism from the Theorem 5.2 module
`(projectileAddGroup k, projectileModule k)` to the standard product module
`EuclideanSpace ℝ (Fin n) × ℝ`. -/
theorem projectileEquiv_intertwines_derived {n : ℕ} (k : EuclideanSpace ℝ (Fin n)) :
    (∀ p₁ p₂, projectileEquiv k ((projectileAddGroup k).add p₁ p₂) =
      projectileEquiv k p₁ + projectileEquiv k p₂) ∧
    (∀ (a : ℝ) p₁, projectileEquiv k ((projectileModule k).smul a p₁) =
      a • projectileEquiv k p₁) := by
  refine ⟨fun p₁ p₂ ↦ ?_, fun a p₁ ↦ ?_⟩
  · rw [projectileAddGroup_add_eq]
    exact (projectileEquiv_intertwines k).1 p₁ p₂
  · rw [projectileModule_smul_eq]
    exact (projectileEquiv_intertwines k).2 a p₁

end ProjectileModule

end Papers.arxiv_2102_02692

end

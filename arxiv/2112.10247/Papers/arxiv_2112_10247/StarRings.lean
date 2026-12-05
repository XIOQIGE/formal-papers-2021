module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "Towards a Singular Value
   Decomposition and spectral theory for all rings", arXiv:2112.10247,
   https://arxiv.org/abs/2112.10247. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Star-Ring Carriers (`arXiv:2112.10247`, §§1–4)

This module defines the five concrete `*-ring` carriers used across Theorems 2, 3, and 4 of Ran
Gutin, *"Towards a Singular Value Decomposition and spectral theory for all rings"*
(`arXiv:2112.10247v1`, `svds_via_monoids.tex`), without adding orphan global `StarRing` instances on
`Mathlib` types:

1. `TrivialStar R`: a commutative (semi)ring `R` equipped with the trivial involution `z* = z`
   (used for `(ℂ, z* = z)`, `(ℝ[ε]/(ε²), z* = z)`, and `(ℝ × ℝ, z* = z)`).
2. `SwapProd R`: the direct sum `R ⊕ R` of a commutative (semi)ring `R` equipped with the swap
   involution `(a, b)* = (b, a)` (used in Theorem 2 for commutative rings, Theorem 3 Row 6, and
   Theorem 4 Row 6).
3. `SwapOpProd R`: the direct sum `R ⊕ Rᵐᵒᵖ` of an arbitrary (possibly non-commutative) (semi)ring
   `R` equipped with the anti-involution `(a, op b)* = (b, op a)` (used in the non-commutative
   generalization of Theorem 2).
4. `ConjDualNumber`: the real dual numbers `ℝ[ε]/(ε²)` equipped with the non-trivial involution
   `(a + bε)* = a - bε` (used in Theorem 3 Row 5 and Theorem 4 Row 5).
5. `Row8Ring`: the 4-dimensional real `*-subalgebra` `span_ℝ(1, i, εj, εk) ⊂ ℍ[ε]/(ε²)` equipped
   with `(a + bi + cεj + dεk)* = a - bi - cεj - dεk` (used in Theorem 3 Row 8 and Theorem 4 Row 8),
   with its injective `*-ring` embedding into `DualNumber (Quaternion ℝ)` onto that span.

## Main declarations

- `Papers.arxiv_2112_10247.TrivialStar`, `Papers.arxiv_2112_10247.TrivialStar.ringEquiv`
- `Papers.arxiv_2112_10247.SwapProd`, `Papers.arxiv_2112_10247.SwapProd.ringEquiv`
- `Papers.arxiv_2112_10247.SwapOpProd`, `Papers.arxiv_2112_10247.SwapOpProd.ringEquiv`
- `Papers.arxiv_2112_10247.ConjDualNumber`, `Papers.arxiv_2112_10247.ConjDualNumber.ringEquiv`
- `Papers.arxiv_2112_10247.Row8Ring`, `Papers.arxiv_2112_10247.Row8Ring.toDualQuat`,
  `Papers.arxiv_2112_10247.Row8Ring.range_toDualQuat`

## Source correspondence

- §2 (`svds_via_monoids.tex:205-208`): `TrivialStar`.
- §4, Theorem 2 (`svds_via_monoids.tex:306-317`): `SwapProd`, `SwapOpProd`.
- §4, Theorems 3–4 Rows 4–5 (`svds_via_monoids.tex:361-366, 445-449`): `TrivialStar (DualNumber ℝ)`,
  `ConjDualNumber`.
- §4, Theorems 3–4 Row 8 (`svds_via_monoids.tex:374-380, 454-457`): `Row8Ring`.
- §4, Theorem 4 Row 10 (`svds_via_monoids.tex:459`): `TrivialStar ℂ`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_10247

universe u v

/-! ### 1. Trivial Involution Wrapper `TrivialStar R` -/

/-- Wrapper equipping a ring `R` with the trivial involution `star x = x`, without defining an
orphan global `StarRing` instance on `R`. -/
structure TrivialStar (R : Type u) where
  /-- Underlying element of `R`. -/
  val : R

namespace TrivialStar

/-- Extensionality for `TrivialStar`. -/
@[ext]
theorem ext {R : Type u} {a b : TrivialStar R} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance instZero {R : Type u} [Zero R] : Zero (TrivialStar R) := ⟨⟨0⟩⟩
instance instOne {R : Type u} [One R] : One (TrivialStar R) := ⟨⟨1⟩⟩
instance instAdd {R : Type u} [Add R] : Add (TrivialStar R) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
instance instNeg {R : Type u} [Neg R] : Neg (TrivialStar R) := ⟨fun a ↦ ⟨-a.val⟩⟩
instance instSub {R : Type u} [Sub R] : Sub (TrivialStar R) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
instance instMul {R : Type u} [Mul R] : Mul (TrivialStar R) := ⟨fun a b ↦ ⟨a.val * b.val⟩⟩
instance instStar {R : Type u} : Star (TrivialStar R) := ⟨fun a ↦ a⟩

@[simp] theorem zero_val {R : Type u} [Zero R] : (0 : TrivialStar R).val = 0 := by rfl
@[simp] theorem one_val {R : Type u} [One R] : (1 : TrivialStar R).val = 1 := by rfl
@[simp] theorem add_val {R : Type u} [Add R] (a b : TrivialStar R) :
    (a + b).val = a.val + b.val := by rfl
@[simp] theorem neg_val {R : Type u} [Neg R] (a : TrivialStar R) : (-a).val = -a.val := by rfl
@[simp] theorem sub_val {R : Type u} [Sub R] (a b : TrivialStar R) :
    (a - b).val = a.val - b.val := by rfl
@[simp] theorem mul_val {R : Type u} [Mul R] (a b : TrivialStar R) :
    (a * b).val = a.val * b.val := by rfl
@[simp] theorem star_eq {R : Type u} (a : TrivialStar R) : star a = a := by rfl

instance instCommSemiring {R : Type u} [CommSemiring R] : CommSemiring (TrivialStar R) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  add_comm a b := ext (add_comm a.val b.val)
  nsmul := nsmulRec
  left_distrib a b c := ext (left_distrib a.val b.val c.val)
  right_distrib a b c := ext (right_distrib a.val b.val c.val)
  zero_mul a := ext (zero_mul a.val)
  mul_zero a := ext (mul_zero a.val)
  mul_assoc a b c := ext (mul_assoc a.val b.val c.val)
  one_mul a := ext (one_mul a.val)
  mul_one a := ext (mul_one a.val)
  mul_comm a b := ext (mul_comm a.val b.val)
  npow := npowRec

instance instCommRing {R : Type u} [CommRing R] : CommRing (TrivialStar R) where
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := ext (neg_add_cancel a.val)
  zsmul := zsmulRec

instance instStarRing {R : Type u} [CommSemiring R] : StarRing (TrivialStar R) where
  star_involutive _ := rfl
  star_mul a b := ext (mul_comm a.val b.val)
  star_add _ _ := rfl

/-- Canonical ring isomorphism `TrivialStar R ≃+* R`. -/
def ringEquiv (R : Type u) [CommSemiring R] : TrivialStar R ≃+* R where
  toFun a := a.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem ringEquiv_apply {R : Type u} [CommSemiring R] (a : TrivialStar R) :
    ringEquiv R a = a.val := by rfl

@[simp]
theorem ringEquiv_symm_apply {R : Type u} [CommSemiring R] (x : R) :
    (ringEquiv R).symm x = ⟨x⟩ := by rfl

end TrivialStar

/-! ### 2. Direct Sum `R ⊕ R` with Swap Involution (`SwapProd R`) -/

/-- Wrapper equipping `R × R` (for a commutative ring `R`) with the swap involution
`(a, b)* = (b, a)`. -/
structure SwapProd (R : Type u) where
  /-- First coordinate. -/
  fst : R
  /-- Second coordinate. -/
  snd : R

namespace SwapProd

/-- Extensionality for `SwapProd`. -/
@[ext]
theorem ext {R : Type u} {a b : SwapProd R} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) :
    a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance instZero {R : Type u} [Zero R] : Zero (SwapProd R) := ⟨⟨0, 0⟩⟩
instance instOne {R : Type u} [One R] : One (SwapProd R) := ⟨⟨1, 1⟩⟩
instance instAdd {R : Type u} [Add R] : Add (SwapProd R) :=
  ⟨fun a b ↦ ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
instance instNeg {R : Type u} [Neg R] : Neg (SwapProd R) := ⟨fun a ↦ ⟨-a.fst, -a.snd⟩⟩
instance instSub {R : Type u} [Sub R] : Sub (SwapProd R) :=
  ⟨fun a b ↦ ⟨a.fst - b.fst, a.snd - b.snd⟩⟩
instance instMul {R : Type u} [Mul R] : Mul (SwapProd R) :=
  ⟨fun a b ↦ ⟨a.fst * b.fst, a.snd * b.snd⟩⟩
instance instStar {R : Type u} : Star (SwapProd R) := ⟨fun a ↦ ⟨a.snd, a.fst⟩⟩

@[simp] theorem zero_fst {R : Type u} [Zero R] : (0 : SwapProd R).fst = 0 := by rfl
@[simp] theorem zero_snd {R : Type u} [Zero R] : (0 : SwapProd R).snd = 0 := by rfl
@[simp] theorem one_fst {R : Type u} [One R] : (1 : SwapProd R).fst = 1 := by rfl
@[simp] theorem one_snd {R : Type u} [One R] : (1 : SwapProd R).snd = 1 := by rfl
@[simp] theorem add_fst {R : Type u} [Add R] (a b : SwapProd R) :
    (a + b).fst = a.fst + b.fst := by rfl
@[simp] theorem add_snd {R : Type u} [Add R] (a b : SwapProd R) :
    (a + b).snd = a.snd + b.snd := by rfl
@[simp] theorem neg_fst {R : Type u} [Neg R] (a : SwapProd R) : (-a).fst = -a.fst := by rfl
@[simp] theorem neg_snd {R : Type u} [Neg R] (a : SwapProd R) : (-a).snd = -a.snd := by rfl
@[simp] theorem sub_fst {R : Type u} [Sub R] (a b : SwapProd R) :
    (a - b).fst = a.fst - b.fst := by rfl
@[simp] theorem sub_snd {R : Type u} [Sub R] (a b : SwapProd R) :
    (a - b).snd = a.snd - b.snd := by rfl
@[simp] theorem mul_fst {R : Type u} [Mul R] (a b : SwapProd R) :
    (a * b).fst = a.fst * b.fst := by rfl
@[simp] theorem mul_snd {R : Type u} [Mul R] (a b : SwapProd R) :
    (a * b).snd = a.snd * b.snd := by rfl
@[simp] theorem star_fst {R : Type u} (a : SwapProd R) : (star a).fst = a.snd := by rfl
@[simp] theorem star_snd {R : Type u} (a : SwapProd R) : (star a).snd = a.fst := by rfl

instance instCommSemiring {R : Type u} [CommSemiring R] : CommSemiring (SwapProd R) where
  add_assoc a b c := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := ext (zero_add _) (zero_add _)
  add_zero a := ext (add_zero _) (add_zero _)
  add_comm a b := ext (add_comm _ _) (add_comm _ _)
  nsmul := nsmulRec
  left_distrib a b c := ext (left_distrib _ _ _) (left_distrib _ _ _)
  right_distrib a b c := ext (right_distrib _ _ _) (right_distrib _ _ _)
  zero_mul a := ext (zero_mul _) (zero_mul _)
  mul_zero a := ext (mul_zero _) (mul_zero _)
  mul_assoc a b c := ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul a := ext (one_mul _) (one_mul _)
  mul_one a := ext (mul_one _) (mul_one _)
  mul_comm a b := ext (mul_comm _ _) (mul_comm _ _)
  npow := npowRec

instance instCommRing {R : Type u} [CommRing R] : CommRing (SwapProd R) where
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel a := ext (neg_add_cancel _) (neg_add_cancel _)
  zsmul := zsmulRec

instance instStarRing {R : Type u} [CommSemiring R] : StarRing (SwapProd R) where
  star_involutive _ := rfl
  star_mul a b := ext (mul_comm a.snd b.snd) (mul_comm a.fst b.fst)
  star_add _ _ := rfl

/-- Canonical ring isomorphism `SwapProd R ≃+* R × R`. -/
def ringEquiv (R : Type u) [CommSemiring R] : SwapProd R ≃+* R × R where
  toFun a := (a.fst, a.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Functorial `*-ring` map `SwapProd R →+* SwapProd S` induced by `f : R →+* S`. -/
def map {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S] (f : R →+* S) :
    SwapProd R →+* SwapProd S where
  toFun a := ⟨f a.fst, f a.snd⟩
  map_one' := ext f.map_one f.map_one
  map_mul' _ _ := ext (f.map_mul _ _) (f.map_mul _ _)
  map_zero' := ext f.map_zero f.map_zero
  map_add' _ _ := ext (f.map_add _ _) (f.map_add _ _)

@[simp]
theorem map_fst {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (a : SwapProd R) : (map f a).fst = f a.fst := by rfl

@[simp]
theorem map_snd {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (a : SwapProd R) : (map f a).snd = f a.snd := by rfl

theorem map_star {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (a : SwapProd R) : map f (star a) = star (map f a) := by rfl

end SwapProd

/-! ### 3. Direct Sum `R ⊕ Rᵐᵒᵖ` with Swap Anti-Involution (`SwapOpProd R`) -/

/-- Wrapper equipping `R × Rᵐᵒᵖ` (for an arbitrary, possibly non-commutative ring `R`) with the
swap anti-involution `(a, op b)* = (b, op a)`. -/
structure SwapOpProd (R : Type u) where
  /-- First coordinate in `R`. -/
  fst : R
  /-- Second coordinate in `Rᵐᵒᵖ`. -/
  snd : Rᵐᵒᵖ

namespace SwapOpProd

/-- Extensionality for `SwapOpProd`. -/
@[ext]
theorem ext {R : Type u} {a b : SwapOpProd R} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) :
    a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance instZero {R : Type u} [Zero R] : Zero (SwapOpProd R) := ⟨⟨0, 0⟩⟩
instance instOne {R : Type u} [One R] : One (SwapOpProd R) := ⟨⟨1, 1⟩⟩
instance instAdd {R : Type u} [Add R] : Add (SwapOpProd R) :=
  ⟨fun a b ↦ ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
instance instNeg {R : Type u} [Neg R] : Neg (SwapOpProd R) := ⟨fun a ↦ ⟨-a.fst, -a.snd⟩⟩
instance instSub {R : Type u} [Sub R] : Sub (SwapOpProd R) :=
  ⟨fun a b ↦ ⟨a.fst - b.fst, a.snd - b.snd⟩⟩
instance instMul {R : Type u} [Mul R] : Mul (SwapOpProd R) :=
  ⟨fun a b ↦ ⟨a.fst * b.fst, a.snd * b.snd⟩⟩
instance instStar {R : Type u} : Star (SwapOpProd R) :=
  ⟨fun a ↦ ⟨MulOpposite.unop a.snd, MulOpposite.op a.fst⟩⟩

@[simp] theorem zero_fst {R : Type u} [Zero R] : (0 : SwapOpProd R).fst = 0 := by rfl
@[simp] theorem zero_snd {R : Type u} [Zero R] : (0 : SwapOpProd R).snd = 0 := by rfl
@[simp] theorem one_fst {R : Type u} [One R] : (1 : SwapOpProd R).fst = 1 := by rfl
@[simp] theorem one_snd {R : Type u} [One R] : (1 : SwapOpProd R).snd = 1 := by rfl
@[simp] theorem add_fst {R : Type u} [Add R] (a b : SwapOpProd R) :
    (a + b).fst = a.fst + b.fst := by rfl
@[simp] theorem add_snd {R : Type u} [Add R] (a b : SwapOpProd R) :
    (a + b).snd = a.snd + b.snd := by rfl
@[simp] theorem neg_fst {R : Type u} [Neg R] (a : SwapOpProd R) : (-a).fst = -a.fst := by rfl
@[simp] theorem neg_snd {R : Type u} [Neg R] (a : SwapOpProd R) : (-a).snd = -a.snd := by rfl
@[simp] theorem sub_fst {R : Type u} [Sub R] (a b : SwapOpProd R) :
    (a - b).fst = a.fst - b.fst := by rfl
@[simp] theorem sub_snd {R : Type u} [Sub R] (a b : SwapOpProd R) :
    (a - b).snd = a.snd - b.snd := by rfl
@[simp] theorem mul_fst {R : Type u} [Mul R] (a b : SwapOpProd R) :
    (a * b).fst = a.fst * b.fst := by rfl
@[simp] theorem mul_snd {R : Type u} [Mul R] (a b : SwapOpProd R) :
    (a * b).snd = a.snd * b.snd := by rfl
@[simp] theorem star_fst {R : Type u} (a : SwapOpProd R) :
    (star a).fst = MulOpposite.unop a.snd := by rfl
@[simp] theorem star_snd {R : Type u} (a : SwapOpProd R) :
    (star a).snd = MulOpposite.op a.fst := by rfl

instance instSemiring {R : Type u} [Semiring R] : Semiring (SwapOpProd R) where
  add_assoc a b c := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := ext (zero_add _) (zero_add _)
  add_zero a := ext (add_zero _) (add_zero _)
  add_comm a b := ext (add_comm _ _) (add_comm _ _)
  nsmul := nsmulRec
  left_distrib a b c := ext (left_distrib _ _ _) (left_distrib _ _ _)
  right_distrib a b c := ext (right_distrib _ _ _) (right_distrib _ _ _)
  zero_mul a := ext (zero_mul _) (zero_mul _)
  mul_zero a := ext (mul_zero _) (mul_zero _)
  mul_assoc a b c := ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul a := ext (one_mul _) (one_mul _)
  mul_one a := ext (mul_one _) (mul_one _)
  npow := npowRec

instance instRing {R : Type u} [Ring R] : Ring (SwapOpProd R) where
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel a := ext (neg_add_cancel _) (neg_add_cancel _)
  zsmul := zsmulRec

instance instStarRing {R : Type u} [Semiring R] : StarRing (SwapOpProd R) where
  star_involutive _ := rfl
  star_mul a b := ext (MulOpposite.unop_mul a.snd b.snd) (MulOpposite.op_mul a.fst b.fst)
  star_add _ _ := rfl

/-- Canonical ring isomorphism `SwapOpProd R ≃+* R × Rᵐᵒᵖ`. -/
def ringEquiv (R : Type u) [Semiring R] : SwapOpProd R ≃+* R × Rᵐᵒᵖ where
  toFun a := (a.fst, a.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Functorial `*-ring` map `SwapOpProd R →+* SwapOpProd S` induced by `f : R →+* S`. -/
def map {R : Type u} {S : Type v} [Semiring R] [Semiring S] (f : R →+* S) :
    SwapOpProd R →+* SwapOpProd S where
  toFun a := ⟨f a.fst, MulOpposite.op (f (MulOpposite.unop a.snd))⟩
  map_one' := ext f.map_one (congrArg MulOpposite.op f.map_one)
  map_mul' a b := by
    refine ext (f.map_mul _ _) ?_
    simp [MulOpposite.unop_mul, MulOpposite.op_mul, f.map_mul]
  map_zero' := ext f.map_zero (congrArg MulOpposite.op f.map_zero)
  map_add' a b := by
    refine ext (f.map_add _ _) ?_
    simp [MulOpposite.unop_add, MulOpposite.op_add, f.map_add]

@[simp]
theorem map_fst {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (f : R →+* S) (a : SwapOpProd R) : (map f a).fst = f a.fst := by rfl

@[simp]
theorem map_snd {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (f : R →+* S) (a : SwapOpProd R) :
    (map f a).snd = MulOpposite.op (f (MulOpposite.unop a.snd)) := by rfl

theorem map_star {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (f : R →+* S) (a : SwapOpProd R) : map f (star a) = star (map f a) := by rfl

end SwapOpProd

/-! ### 4. Dual Numbers with Conjugation `(a + bε)* = a - bε` (`ConjDualNumber`) -/

/-- The real dual numbers `ℝ[ε]/(ε²)` equipped with the non-trivial involution
`(a + bε)* = a - bε`. -/
structure ConjDualNumber where
  /-- Underlying element of `DualNumber ℝ`. -/
  val : DualNumber ℝ

namespace ConjDualNumber

/-- Extensionality for `ConjDualNumber`. -/
@[ext]
theorem ext {a b : ConjDualNumber} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance instZero : Zero ConjDualNumber := ⟨⟨0⟩⟩
instance instOne : One ConjDualNumber := ⟨⟨1⟩⟩
instance instAdd : Add ConjDualNumber := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
instance instNeg : Neg ConjDualNumber := ⟨fun a ↦ ⟨-a.val⟩⟩
instance instSub : Sub ConjDualNumber := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
instance instMul : Mul ConjDualNumber := ⟨fun a b ↦ ⟨a.val * b.val⟩⟩
instance instStar : Star ConjDualNumber := ⟨fun a ↦ ⟨⟨a.val.fst, -a.val.snd⟩⟩⟩

@[simp] theorem zero_val : (0 : ConjDualNumber).val = 0 := by rfl
@[simp] theorem one_val : (1 : ConjDualNumber).val = 1 := by rfl
@[simp] theorem add_val (a b : ConjDualNumber) : (a + b).val = a.val + b.val := by rfl
@[simp] theorem neg_val (a : ConjDualNumber) : (-a).val = -a.val := by rfl
@[simp] theorem sub_val (a b : ConjDualNumber) : (a - b).val = a.val - b.val := by rfl
@[simp] theorem mul_val (a b : ConjDualNumber) : (a * b).val = a.val * b.val := by rfl
@[simp] theorem star_val_fst (a : ConjDualNumber) : (star a).val.fst = a.val.fst := by rfl
@[simp] theorem star_val_snd (a : ConjDualNumber) : (star a).val.snd = -a.val.snd := by rfl

instance instCommRing : CommRing ConjDualNumber where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  add_comm a b := ext (add_comm a.val b.val)
  nsmul := nsmulRec
  left_distrib a b c := ext (left_distrib a.val b.val c.val)
  right_distrib a b c := ext (right_distrib a.val b.val c.val)
  zero_mul a := ext (zero_mul a.val)
  mul_zero a := ext (mul_zero a.val)
  mul_assoc a b c := ext (mul_assoc a.val b.val c.val)
  one_mul a := ext (one_mul a.val)
  mul_one a := ext (mul_one a.val)
  mul_comm a b := ext (mul_comm a.val b.val)
  npow := npowRec
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := ext (neg_add_cancel a.val)
  zsmul := zsmulRec

instance instStarRing : StarRing ConjDualNumber where
  star_involutive a := by
    apply ext
    apply TrivSqZeroExt.ext
    · rfl
    · simp
  star_mul a b := by
    apply ext
    apply TrivSqZeroExt.ext
    · simp [mul_comm]
    · simp [mul_comm, add_comm]
  star_add a b := by
    apply ext
    apply TrivSqZeroExt.ext
    · rfl
    · simp [add_comm]

/-- Canonical ring isomorphism `ConjDualNumber ≃+* DualNumber ℝ`. -/
def ringEquiv : ConjDualNumber ≃+* DualNumber ℝ where
  toFun a := a.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Construct `x + yε` in `ConjDualNumber`. -/
def mkPair (x y : ℝ) : ConjDualNumber := ⟨⟨x, y⟩⟩

@[simp] theorem mkPair_val_fst (x y : ℝ) : (mkPair x y).val.fst = x := by rfl
@[simp] theorem mkPair_val_snd (x y : ℝ) : (mkPair x y).val.snd = y := by rfl

@[simp]
theorem star_mkPair (x y : ℝ) : star (mkPair x y) = mkPair x (-y) := by rfl

end ConjDualNumber

/-! ### 5. The Row-8 `*-Subalgebra` `span_ℝ(1, i, εj, εk) ⊂ ℍ[ε]/(ε²)` (`Row8Ring`) -/

/-- The 4-dimensional real `*-subalgebra` `span_ℝ(1, i, εj, εk) ⊂ ℍ[ε]/(ε²)`, parameterized by
`z + w(εj)` with `z, w ∈ ℂ` (where `w(εj) = w.re · εj + w.im · εk`), multiplication
`(z₁, w₁) * (z₂, w₂) = (z₁ z₂, z₁ w₂ + w₁ conj(z₂))`, and involution `(z, w)* = (conj(z), -w)`. -/
structure Row8Ring where
  /-- Complex part `a + bi` (`1, i` components). -/
  fst : ℂ
  /-- Dual-quaternionic part `c + di` representing `cεj + dεk`. -/
  snd : ℂ

namespace Row8Ring

/-- Extensionality for `Row8Ring`. -/
@[ext]
theorem ext {a b : Row8Ring} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance instZero : Zero Row8Ring := ⟨⟨0, 0⟩⟩
instance instOne : One Row8Ring := ⟨⟨1, 0⟩⟩
instance instAdd : Add Row8Ring := ⟨fun a b ↦ ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
instance instNeg : Neg Row8Ring := ⟨fun a ↦ ⟨-a.fst, -a.snd⟩⟩
instance instSub : Sub Row8Ring := ⟨fun a b ↦ ⟨a.fst - b.fst, a.snd - b.snd⟩⟩
instance instMul : Mul Row8Ring :=
  ⟨fun a b ↦ ⟨a.fst * b.fst, a.fst * b.snd + a.snd * star b.fst⟩⟩
instance instStar : Star Row8Ring := ⟨fun a ↦ ⟨star a.fst, -a.snd⟩⟩

@[simp] theorem zero_fst : (0 : Row8Ring).fst = 0 := by rfl
@[simp] theorem zero_snd : (0 : Row8Ring).snd = 0 := by rfl
@[simp] theorem one_fst : (1 : Row8Ring).fst = 1 := by rfl
@[simp] theorem one_snd : (1 : Row8Ring).snd = 0 := by rfl
@[simp] theorem add_fst (a b : Row8Ring) : (a + b).fst = a.fst + b.fst := by rfl
@[simp] theorem add_snd (a b : Row8Ring) : (a + b).snd = a.snd + b.snd := by rfl
@[simp] theorem neg_fst (a : Row8Ring) : (-a).fst = -a.fst := by rfl
@[simp] theorem neg_snd (a : Row8Ring) : (-a).snd = -a.snd := by rfl
@[simp] theorem sub_fst (a b : Row8Ring) : (a - b).fst = a.fst - b.fst := by rfl
@[simp] theorem sub_snd (a b : Row8Ring) : (a - b).snd = a.snd - b.snd := by rfl
@[simp] theorem mul_fst (a b : Row8Ring) : (a * b).fst = a.fst * b.fst := by rfl
@[simp] theorem mul_snd (a b : Row8Ring) :
    (a * b).snd = a.fst * b.snd + a.snd * star b.fst := by rfl
@[simp] theorem star_fst (a : Row8Ring) : (star a).fst = star a.fst := by rfl
@[simp] theorem star_snd (a : Row8Ring) : (star a).snd = -a.snd := by rfl

instance instRing : Ring Row8Ring where
  add_assoc a b c := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := ext (zero_add _) (zero_add _)
  add_zero a := ext (add_zero _) (add_zero _)
  add_comm a b := ext (add_comm _ _) (add_comm _ _)
  nsmul := nsmulRec
  left_distrib a b c := by
    refine ext (left_distrib _ _ _) ?_
    simp [star_add]
    ring
  right_distrib a b c := by
    refine ext (right_distrib _ _ _) ?_
    simp
    ring
  zero_mul a := ext (zero_mul _) (by simp)
  mul_zero a := ext (mul_zero _) (by simp)
  mul_assoc a b c := by
    refine ext (mul_assoc _ _ _) ?_
    simp [star_mul]
    ring
  one_mul a := ext (one_mul _) (by simp)
  mul_one a := ext (mul_one _) (by simp)
  npow := npowRec
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel a := ext (neg_add_cancel _) (neg_add_cancel _)
  zsmul := zsmulRec

instance instStarRing : StarRing Row8Ring where
  star_involutive a := ext (star_star a.fst) (neg_neg a.snd)
  star_mul a b := by
    refine ext (star_mul a.fst b.fst) ?_
    simp
    ring
  star_add a b := ext (star_add _ _) (neg_add _ _)

/-- Embedding of a real scalar `x ∈ ℝ` as `x · 1 ∈ Row8Ring`. -/
def ofReal (x : ℝ) : Row8Ring := ⟨(x : ℂ), 0⟩

/-- The basis element `εj ∈ Row8Ring`. -/
def epsJ : Row8Ring := ⟨0, 1⟩

/-- The basis element `εk ∈ Row8Ring`. -/
def epsK : Row8Ring := ⟨0, Complex.I⟩

@[simp] theorem ofReal_fst (x : ℝ) : (ofReal x).fst = (x : ℂ) := by rfl
@[simp] theorem ofReal_snd (x : ℝ) : (ofReal x).snd = 0 := by rfl
@[simp] theorem star_ofReal (x : ℝ) : star (ofReal x) = ofReal x := by
  apply ext <;> simp [ofReal]

@[simp] theorem epsJ_fst : epsJ.fst = 0 := by rfl
@[simp] theorem epsJ_snd : epsJ.snd = 1 := by rfl
@[simp] theorem epsK_fst : epsK.fst = 0 := by rfl
@[simp] theorem epsK_snd : epsK.snd = Complex.I := by rfl

/-- Characterization of square-zero elements in `Row8Ring`: `δ ^ 2 = 0 ↔ δ.fst = 0`. -/
theorem sq_eq_zero_iff (δ : Row8Ring) : δ ^ 2 = 0 ↔ δ.fst = 0 := by
  rw [sq]
  constructor
  · intro h
    have h1 : δ.fst * δ.fst = 0 := congrArg Row8Ring.fst h
    exact mul_self_eq_zero.mp h1
  · intro h
    apply ext
    · simp [h]
    · simp [h]

/-- Canonical `*-ring` homomorphism `Row8Ring →+* DualNumber (Quaternion ℝ)` identifying
`Row8Ring` with `span_ℝ(1, i, εj, εk) ⊂ ℍ[ε]/(ε²)`. -/
def toDualQuat : Row8Ring →+* DualNumber (Quaternion ℝ) where
  toFun a :=
    TrivSqZeroExt.inl ⟨a.fst.re, a.fst.im, 0, 0⟩ +
      TrivSqZeroExt.inr ⟨0, 0, a.snd.re, a.snd.im⟩
  map_one' := by
    apply TrivSqZeroExt.ext <;> apply Quaternion.ext <;> simp
  map_mul' a b := by
    apply TrivSqZeroExt.ext <;> apply Quaternion.ext <;>
      simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring
  map_zero' := by
    apply TrivSqZeroExt.ext <;> apply Quaternion.ext <;> simp
  map_add' a b := by
    apply TrivSqZeroExt.ext <;> apply Quaternion.ext <;>
      simp [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]

@[simp]
theorem toDualQuat_fst (a : Row8Ring) :
    (toDualQuat a).fst = ⟨a.fst.re, a.fst.im, 0, 0⟩ := by
  simp [toDualQuat]

@[simp]
theorem toDualQuat_snd (a : Row8Ring) :
    (toDualQuat a).snd = ⟨0, 0, a.snd.re, a.snd.im⟩ := by
  simp [toDualQuat]

/-- `toDualQuat` is injective. -/
theorem toDualQuat_injective : Function.Injective toDualQuat := by
  intro a b h
  have h1 : (toDualQuat a).fst = (toDualQuat b).fst := congrArg TrivSqZeroExt.fst h
  have h2 : (toDualQuat a).snd = (toDualQuat b).snd := congrArg TrivSqZeroExt.snd h
  simp only [toDualQuat_fst, toDualQuat_snd] at h1 h2
  apply ext
  · apply Complex.ext
    · exact congrArg QuaternionAlgebra.re h1
    · exact congrArg QuaternionAlgebra.imI h1
  · apply Complex.ext
    · exact congrArg QuaternionAlgebra.imJ h2
    · exact congrArg QuaternionAlgebra.imK h2

/-- `toDualQuat` intertwines the involution on `Row8Ring` with componentwise quaternion conjugation
on `DualNumber (Quaternion ℝ)`. -/
theorem toDualQuat_star (a : Row8Ring) :
    toDualQuat (star a) =
      TrivSqZeroExt.inl (star (toDualQuat a).fst) +
        TrivSqZeroExt.inr (star (toDualQuat a).snd) := by
  apply TrivSqZeroExt.ext <;> apply Quaternion.ext <;> simp

/-- The image of `toDualQuat` is precisely the real linear span of `{1, i, εj, εk}` inside
`DualNumber (Quaternion ℝ)`. -/
theorem range_toDualQuat :
    Set.range toDualQuat =
      (Submodule.span ℝ
        ({(TrivSqZeroExt.inl ⟨1, 0, 0, 0⟩ : DualNumber (Quaternion ℝ)),
          TrivSqZeroExt.inl ⟨0, 1, 0, 0⟩,
          TrivSqZeroExt.inr ⟨0, 0, 1, 0⟩,
          TrivSqZeroExt.inr ⟨0, 0, 0, 1⟩} : Set (DualNumber (Quaternion ℝ))) :
        Set (DualNumber (Quaternion ℝ))) := by
  let e1 : DualNumber (Quaternion ℝ) := TrivSqZeroExt.inl ⟨1, 0, 0, 0⟩
  let ei : DualNumber (Quaternion ℝ) := TrivSqZeroExt.inl ⟨0, 1, 0, 0⟩
  let eεj : DualNumber (Quaternion ℝ) := TrivSqZeroExt.inr ⟨0, 0, 1, 0⟩
  let eεk : DualNumber (Quaternion ℝ) := TrivSqZeroExt.inr ⟨0, 0, 0, 1⟩
  change Set.range toDualQuat = (Submodule.span ℝ ({e1, ei, eεj, eεk} : Set _) : Set _)
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    have hlin : toDualQuat a =
        a.fst.re • e1 + a.fst.im • ei + a.snd.re • eεj + a.snd.im • eεk := by
      apply TrivSqZeroExt.ext <;> apply Quaternion.ext <;> simp [e1, ei, eεj, eεk]
    rw [hlin]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert e1 _))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert ei _)))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert eεj _))))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
  · intro hx
    have hmem : ∀ y ∈ Submodule.span ℝ ({e1, ei, eεj, eεk} : Set (DualNumber (Quaternion ℝ))),
        y.fst.imJ = 0 ∧ y.fst.imK = 0 ∧ y.snd.re = 0 ∧ y.snd.imI = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> simp [e1, ei, eεj, eεk]
      · simp
      · intro u v _ _ hu hv
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2,
          hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
      · intro r u _ hu
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
    rcases hmem x hx with ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨x.fst.re, x.fst.imI⟩, ⟨x.snd.imJ, x.snd.imK⟩⟩, ?_⟩
    apply TrivSqZeroExt.ext <;> apply Quaternion.ext <;> simp [h1, h2, h3, h4]

end Row8Ring

end Papers.arxiv_2112_10247

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyar Kozybaev, Ualbai Umirbaev, Viktor
   Zhelyabin, "Some examples of nonassociative coalgebras and supercoalgebras",
   arXiv:2111.13765, https://arxiv.org/abs/2111.13765, DOI:
   https://doi.org/10.1016/j.laa.2022.02.031. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Papers.arxiv_2111_13765.Defs

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Non-Locally Finite Differential, Novikov, and Lie Coalgebras

Section 3 ("Examples of non locally finite differential, Novikov, and Lie coalgebras") of Kozybaev,
Umirbaev, and Zhelyabin (`arXiv:2111.13765`) under standard Lean axioms:

1. **Left-symmetric and Novikov coalgebras and Gel'fand–Dorfman algebras**:
   `IsLeftSymmetricCoalgebra`, `IsNovikovCoalgebra` (``, ``, ``),
   bridges to `LeftPreLieRing`, `LeftPreLieAlgebra`, `LieAdmissibleRing`, `LeftNovikovRing`, and
   `LeftNovikovAlgebra` on `DualAlgebra Δ`, and `NonUnitalGelfandDorfman` with `GelfandDorfman D 0`
   bridge.
2. **Proposition 1 (``, ``, ``)**: `swapRight23`, `rho3_swapRight23`,
   and `prop1_isNovikovCoalgebra_iff`.
3. **Coalgebra Gel'fand–Dorfman construction and Proposition 2 (``)**: `commutatorComul`,
   `novikovComul`, `lieComul`, `dualAlgebraNovikovEquiv`, `prop2_novikovCoalgebra`, and
   `prop2_lieCoalgebra`.
4. **Examples 1–3, Lemma 3 (``), Proposition 3 (``), Theorems 1–2 (``,
   ``)**: `Ex1Space`, `ex1E`, `ex1F`, `ex1Comul`, `ex1Coderiv`,
   `lemma3_ex1_diffCoalgebra`, `prop3_ex1_not_locallyFinite_and_identity`, `ex2Comul`,
   `thm1_ex2_novikov`, `ex3Comul`, `thm2_ex3_lie`, and `thm2_ex3_lie_bracket`.

## Main declarations

- `Papers.arxiv_2111_13765.IsLeftSymmetricCoalgebra`,
  `Papers.arxiv_2111_13765.IsNovikovCoalgebra`,
  `Papers.arxiv_2111_13765.NonUnitalGelfandDorfman`,
  `Papers.arxiv_2111_13765.NonUnitalGelfandDorfman.toGelfandDorfmanEquiv`.
- `Papers.arxiv_2111_13765.swapRight23`,
  `Papers.arxiv_2111_13765.prop1_isNovikovCoalgebra_iff`.
- `Papers.arxiv_2111_13765.commutatorComul`, `Papers.arxiv_2111_13765.novikovComul`,
  `Papers.arxiv_2111_13765.lieComul`, `Papers.arxiv_2111_13765.dualAlgebraNovikovEquiv`,
  `Papers.arxiv_2111_13765.prop2_novikovCoalgebra`,
  `Papers.arxiv_2111_13765.prop2_lieCoalgebra`.
- `Papers.arxiv_2111_13765.Ex1Space`, `Papers.arxiv_2111_13765.ex1Comul`,
  `Papers.arxiv_2111_13765.ex1Coderiv`, `Papers.arxiv_2111_13765.lemma3_ex1_diffCoalgebra`,
  `Papers.arxiv_2111_13765.prop3_ex1_not_locallyFinite_and_identity`,
  `Papers.arxiv_2111_13765.ex2Comul`, `Papers.arxiv_2111_13765.thm1_ex2_novikov`,
  `Papers.arxiv_2111_13765.ex3Comul`, `Papers.arxiv_2111_13765.thm2_ex3_lie`,
  `Papers.arxiv_2111_13765.thm2_ex3_lie_bracket`.

## Source correspondence
- `main.tex` (`arXiv:2111.13765`), Section 3 (lines 294–521):
  ``, ``, ``, ``, ``, ``, ``,
  Example 1, ``, ``, Example 2, ``, Example 3, ``.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2111_13765
open TensorProduct

/-! ### 1. Left-symmetric coalgebras, Novikov coalgebras, and Gel'fand–Dorfman algebras -/

section NovikovCoalgebras
variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]

/-- A coalgebra `(C, Δ)` is *left-symmetric* if `DualAlgebra Δ` satisfies
`associator f g h = associator g f h`. -/
def IsLeftSymmetricCoalgebra (Δ : C →ₗ[R] C ⊗[R] C) : Prop :=
  ∀ f g h : DualAlgebra Δ, associator f g h = associator g f h
theorem isLeftSymmetricCoalgebra_def (Δ : C →ₗ[R] C ⊗[R] C) :
    IsLeftSymmetricCoalgebra Δ =
      (∀ f g h : DualAlgebra Δ, associator f g h = associator g f h) := by rfl
@[simp, grind =] theorem isLeftSymmetricCoalgebra_iff (Δ : C →ₗ[R] C ⊗[R] C) :
    IsLeftSymmetricCoalgebra Δ ↔
      ∀ f g h : DualAlgebra Δ, associator f g h = associator g f h := Iff.rfl

private lemma leftSymmetric_sub_iff_associator {A : Type*} [NonUnitalNonAssocRing A] (x y z : A) :
    x * (y * z) - (x * y) * z = y * (x * z) - (y * x) * z ↔
      associator x y z = associator y x z := by
  have hx : x * (y * z) - (x * y) * z = -associator x y z := by rw [associator_apply, neg_sub]
  have hy : y * (x * z) - (y * x) * z = -associator y x z := by rw [associator_apply, neg_sub]
  rw [hx, hy, neg_inj]

/-- Equivalence between `f (g h) - (f g) h = g (f h) - (g f) h` and
`associator f g h = associator g f h` on `DualAlgebra Δ`. -/
theorem isLeftSymmetricCoalgebra_iff_sub (Δ : C →ₗ[R] C ⊗[R] C) :
    IsLeftSymmetricCoalgebra Δ ↔
      ∀ f g h : DualAlgebra Δ, f * (g * h) - (f * g) * h = g * (f * h) - (g * f) * h :=
  forall₃_congr fun f g h ↦ (leftSymmetric_sub_iff_associator f g h).symm

/-- Canonical `LeftPreLieRing` structure on `DualAlgebra Δ` when `(C, Δ)` is left-symmetric. -/
@[instance_reducible] def IsLeftSymmetricCoalgebra.leftPreLieRing {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsLeftSymmetricCoalgebra Δ) : LeftPreLieRing (DualAlgebra Δ) :=
  { DualAlgebra.instNonUnitalNonAssocRing with assoc_symm' := h }
/-- Canonical `LeftPreLieAlgebra R` structure on `DualAlgebra Δ` when `(C, Δ)` is left-symmetric. -/
@[instance_reducible] def IsLeftSymmetricCoalgebra.leftPreLieAlgebra {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsLeftSymmetricCoalgebra Δ) : @LeftPreLieAlgebra R _ (DualAlgebra Δ) h.leftPreLieRing :=
  @LeftPreLieAlgebra.mk R _ (DualAlgebra Δ) h.leftPreLieRing
    DualAlgebra.instModule DualAlgebra.instIsScalarTower DualAlgebra.instSMulCommClass
/-- Canonical `LieAdmissibleRing` structure on `DualAlgebra Δ` for left-symmetric `(C, Δ)`. -/
@[instance_reducible] def IsLeftSymmetricCoalgebra.lieAdmissibleRing {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsLeftSymmetricCoalgebra Δ) : LieAdmissibleRing (DualAlgebra Δ) :=
  @LeftPreLieRing.instLieAdmissibleRing (DualAlgebra Δ) h.leftPreLieRing
/-- Canonical `LieAdmissibleAlgebra R` structure on `DualAlgebra Δ` for left-symmetric `(C, Δ)`. -/
@[instance_reducible] def IsLeftSymmetricCoalgebra.lieAdmissibleAlgebra {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsLeftSymmetricCoalgebra Δ) :
    @LieAdmissibleAlgebra R (DualAlgebra Δ) _ h.lieAdmissibleRing :=
  @LeftPreLieAlgebra.instLieAdmissibleAlgebra R (DualAlgebra Δ) _
    h.leftPreLieRing h.leftPreLieAlgebra
/-- Commutator `LieRing` structure `A^{(-)}` on `DualAlgebra Δ` with `⁅f, g⁆ = f * g - g * f`. -/
@[instance_reducible] def IsLeftSymmetricCoalgebra.commutatorLieRing {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsLeftSymmetricCoalgebra Δ) : LieRing (DualAlgebra Δ) :=
  @LieAdmissibleRing.instLieRing (DualAlgebra Δ) h.lieAdmissibleRing
/-- Commutator `LieAlgebra R` structure on `DualAlgebra Δ` for left-symmetric `(C, Δ)`. -/
@[instance_reducible] def IsLeftSymmetricCoalgebra.commutatorLieAlgebra {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsLeftSymmetricCoalgebra Δ) : @LieAlgebra R (DualAlgebra Δ) _ h.commutatorLieRing :=
  @LieAdmissibleAlgebra.instLieAlgebra R (DualAlgebra Δ) _
    h.lieAdmissibleRing h.lieAdmissibleAlgebra
@[simp, grind =] theorem IsLeftSymmetricCoalgebra.commutatorLieRing_bracket {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsLeftSymmetricCoalgebra Δ) (f g : DualAlgebra Δ) :
    @Bracket.bracket (DualAlgebra Δ) (DualAlgebra Δ) h.commutatorLieRing.toBracket f g =
      f * g - g * f := by rfl

private lemma associator_congr_inst {A : Type*} {r₁ r₂ : NonUnitalNonAssocRing A} (hr : r₁ = r₂)
    (x y z : A) : @associator A r₁ x y z = @associator A r₂ x y z := by subst hr; rfl

/-- `IsLeftSymmetricCoalgebra Δ` holds iff `DualAlgebra Δ` admits a `LeftPreLieRing` structure
extending its convolution `NonUnitalNonAssocRing`. -/
theorem isLeftSymmetricCoalgebra_iff_leftPreLieRing (Δ : C →ₗ[R] C ⊗[R] C) :
    IsLeftSymmetricCoalgebra Δ ↔ ∃ inst : LeftPreLieRing (DualAlgebra Δ),
      inst.toNonUnitalNonAssocRing = DualAlgebra.instNonUnitalNonAssocRing := by
  refine ⟨fun h ↦ ⟨h.leftPreLieRing, rfl⟩, fun ⟨inst, hring⟩ f g h ↦ ?_⟩
  have ha := @LeftPreLieRing.assoc_symm (DualAlgebra Δ) inst f g h
  rwa [associator_congr_inst hring, associator_congr_inst hring] at ha

/-- A coalgebra `(C, Δ)` is a *(left) Novikov coalgebra* if `DualAlgebra Δ` satisfies
`f (g h) - (f g) h = g (f h) - (g f) h` and `(f g) h = (f h) g`. -/
def IsNovikovCoalgebra (Δ : C →ₗ[R] C ⊗[R] C) : Prop :=
  (∀ f g h : DualAlgebra Δ, f * (g * h) - (f * g) * h = g * (f * h) - (g * f) * h) ∧
    (∀ f g h : DualAlgebra Δ, (f * g) * h = (f * h) * g)
theorem isNovikovCoalgebra_def (Δ : C →ₗ[R] C ⊗[R] C) :
    IsNovikovCoalgebra Δ =
      ((∀ f g h : DualAlgebra Δ, f * (g * h) - (f * g) * h = g * (f * h) - (g * f) * h) ∧
        (∀ f g h : DualAlgebra Δ, (f * g) * h = (f * h) * g)) := by rfl
@[simp, grind =] theorem isNovikovCoalgebra_iff (Δ : C →ₗ[R] C ⊗[R] C) :
    IsNovikovCoalgebra Δ ↔
      (∀ f g h : DualAlgebra Δ, f * (g * h) - (f * g) * h = g * (f * h) - (g * f) * h) ∧
        (∀ f g h : DualAlgebra Δ, (f * g) * h = (f * h) * g) := Iff.rfl

/-- Equivalence of `IsNovikovCoalgebra Δ` with `associator f g h = associator g f h` and
`(f g) h = (f h) g`. -/
theorem isNovikovCoalgebra_iff_associator (Δ : C →ₗ[R] C ⊗[R] C) :
    IsNovikovCoalgebra Δ ↔ (∀ f g h : DualAlgebra Δ, associator f g h = associator g f h) ∧
      (∀ f g h : DualAlgebra Δ, (f * g) * h = (f * h) * g) := by
  rw [isNovikovCoalgebra_iff, ← isLeftSymmetricCoalgebra_iff_sub, isLeftSymmetricCoalgebra_iff]

/-- Every Novikov coalgebra is left-symmetric. -/
theorem IsNovikovCoalgebra.isLeftSymmetricCoalgebra {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsNovikovCoalgebra Δ) : IsLeftSymmetricCoalgebra Δ :=
  (isLeftSymmetricCoalgebra_iff_sub Δ).mpr h.1

/-- Right-commutativity `(f * g) * k = (f * k) * g` in the dual algebra of a Novikov coalgebra. -/
theorem IsNovikovCoalgebra.mul_right_comm {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsNovikovCoalgebra Δ) (f g k : DualAlgebra Δ) : (f * g) * k = (f * k) * g := h.2 f g k

/-- Canonical `LeftNovikovRing` structure on `DualAlgebra Δ` when `(C, Δ)` is Novikov. -/
@[instance_reducible] def IsNovikovCoalgebra.leftNovikovRing {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsNovikovCoalgebra Δ) : LeftNovikovRing (DualAlgebra Δ) :=
  { h.isLeftSymmetricCoalgebra.leftPreLieRing with mul_right_comm' := h.2 }
/-- Canonical `LeftNovikovAlgebra R` structure on `DualAlgebra Δ` when `(C, Δ)` is Novikov. -/
@[instance_reducible] def IsNovikovCoalgebra.leftNovikovAlgebra {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsNovikovCoalgebra Δ) : @LeftNovikovAlgebra R (DualAlgebra Δ) _ h.leftNovikovRing :=
  @LeftNovikovAlgebra.mk R (DualAlgebra Δ) _ h.leftNovikovRing
    h.isLeftSymmetricCoalgebra.leftPreLieAlgebra

/-- `IsNovikovCoalgebra Δ` holds iff `DualAlgebra Δ` admits a `LeftNovikovRing` structure extending
its convolution `NonUnitalNonAssocRing`. -/
theorem isNovikovCoalgebra_iff_leftNovikovRing (Δ : C →ₗ[R] C ⊗[R] C) :
    IsNovikovCoalgebra Δ ↔ ∃ inst : LeftNovikovRing (DualAlgebra Δ),
      inst.toNonUnitalNonAssocRing = DualAlgebra.instNonUnitalNonAssocRing := by
  refine ⟨fun h ↦ ⟨h.leftNovikovRing, rfl⟩, fun ⟨inst, hring⟩ ↦ ?_⟩
  rw [isNovikovCoalgebra_iff_associator]; refine ⟨fun f g h ↦ ?_, fun f g h ↦ ?_⟩
  · have ha := @LeftPreLieRing.assoc_symm (DualAlgebra Δ) inst.toLeftPreLieRing f g h
    rwa [associator_congr_inst hring, associator_congr_inst hring] at ha
  · have hm := @LeftNovikovRing.mul_right_comm (DualAlgebra Δ) inst f g h
    have hmul : @Mul.mul (DualAlgebra Δ) inst.toMul = DualAlgebra.instMul.mul :=
      congrArg (fun r : NonUnitalNonAssocRing (DualAlgebra Δ) ↦ r.toMul.mul) hring
    simpa only [HMul.hMul, hmul] using hm
end NovikovCoalgebras

/-! ### 1b. Non-unital Gel'fand–Dorfman differential construction -/

/-- Non-unital Gel'fand–Dorfman algebra `(A, ∘)` attached to `d : A →ₗ[R] A`, with product
`x ∘ y = x * d y`. -/
@[ext] structure NonUnitalGelfandDorfman (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    (d : A →ₗ[R] A) where
  /-- Underlying element of `A`. -/
  val : A

namespace NonUnitalGelfandDorfman
section Additive
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {d : A →ₗ[R] A}
/-- Zero element of `NonUnitalGelfandDorfman R A d`. -/
instance instZero : Zero (NonUnitalGelfandDorfman R A d) := ⟨⟨0⟩⟩
/-- Inhabitation of `NonUnitalGelfandDorfman R A d` by `0`. -/
instance instInhabited : Inhabited (NonUnitalGelfandDorfman R A d) := ⟨0⟩
/-- Addition on `NonUnitalGelfandDorfman R A d` inherited from `A`. -/
instance instAdd : Add (NonUnitalGelfandDorfman R A d) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `NonUnitalGelfandDorfman R A d` inherited from `A`. -/
instance instNeg : Neg (NonUnitalGelfandDorfman R A d) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `NonUnitalGelfandDorfman R A d` inherited from `A`. -/
instance instSub : Sub (NonUnitalGelfandDorfman R A d) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Scalar action on `NonUnitalGelfandDorfman R A d` inherited from `A`. -/
instance instSMul {S : Type*} [SMul S A] : SMul S (NonUnitalGelfandDorfman R A d) :=
  ⟨fun s x ↦ ⟨s • x.val⟩⟩
@[simp, grind =] theorem zero_val : (0 : NonUnitalGelfandDorfman R A d).val = 0 := by rfl
@[simp, grind =] theorem add_val (x y : NonUnitalGelfandDorfman R A d) :
    (x + y).val = x.val + y.val := by rfl
@[simp, grind =] theorem neg_val (x : NonUnitalGelfandDorfman R A d) : (-x).val = -x.val := by rfl
@[simp, grind =] theorem sub_val (x y : NonUnitalGelfandDorfman R A d) :
    (x - y).val = x.val - y.val := by rfl
@[simp, grind =] theorem smul_val {S : Type*} [SMul S A] (s : S)
    (x : NonUnitalGelfandDorfman R A d) : (s • x).val = s • x.val := by rfl
/-- Additive commutative group structure on `NonUnitalGelfandDorfman R A d`. -/
instance instAddCommGroup : AddCommGroup (NonUnitalGelfandDorfman R A d) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ NonUnitalGelfandDorfman.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `R`-module structure on `NonUnitalGelfandDorfman R A d`. -/
instance instModule : Module R (NonUnitalGelfandDorfman R A d) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ NonUnitalGelfandDorfman.ext) (fun _ _ ↦ rfl)
variable (R A d) in
/-- Canonical `R`-linear equivalence wrapping `A` into `NonUnitalGelfandDorfman R A d`. -/
def ofLinear : A ≃ₗ[R] NonUnitalGelfandDorfman R A d :=
  { toFun := fun a ↦ ⟨a⟩, invFun := val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem ofLinear_val (a : A) : (ofLinear R A d a).val = a := by rfl
@[simp, grind =] theorem ofLinear_symm_apply (x : NonUnitalGelfandDorfman R A d) :
    (ofLinear R A d).symm x = x.val := by rfl
end Additive

section Mul
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A] {d : A →ₗ[R] A}
/-- Gel'fand–Dorfman multiplication `x * y = x.val * d y.val` on `NonUnitalGelfandDorfman R A d`. -/
instance instMul : Mul (NonUnitalGelfandDorfman R A d) := ⟨fun x y ↦ ⟨x.val * d y.val⟩⟩
@[simp, grind =] theorem mul_val (x y : NonUnitalGelfandDorfman R A d) :
    (x * y).val = x.val * d y.val := by rfl
/-- Distributive non-unital nonassociative ring structure on `NonUnitalGelfandDorfman R A d`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (NonUnitalGelfandDorfman R A d) where
  __ := instAddCommGroup
  left_distrib x y z := NonUnitalGelfandDorfman.ext <| by
    change x.val * d (y.val + z.val) = x.val * d y.val + x.val * d z.val; rw [map_add, mul_add]
  right_distrib x y z := NonUnitalGelfandDorfman.ext <| by
    change (x.val + y.val) * d z.val = x.val * d z.val + y.val * d z.val; rw [add_mul]
  zero_mul x := NonUnitalGelfandDorfman.ext <| zero_mul (d x.val)
  mul_zero x := NonUnitalGelfandDorfman.ext <| by change x.val * d 0 = 0; rw [map_zero, mul_zero]
/-- Left scalar-tower compatibility `(r • x) * y = r • (x * y)`. -/
instance instIsScalarTower [IsScalarTower R A A] :
    IsScalarTower R (NonUnitalGelfandDorfman R A d) (NonUnitalGelfandDorfman R A d) where
  smul_assoc r x y := NonUnitalGelfandDorfman.ext <| smul_mul_assoc r x.val (d y.val)
/-- Right scalar commutativity `r • (x * y) = x * (r • y)`. -/
instance instSMulCommClass [SMulCommClass R A A] :
    SMulCommClass R (NonUnitalGelfandDorfman R A d) (NonUnitalGelfandDorfman R A d) where
  smul_comm r x y := NonUnitalGelfandDorfman.ext <| by
    change r • (x.val * d y.val) = x.val * d (r • y.val); rw [map_smul, mul_smul_comm]
end Mul

section CommDiff
variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A] {d : A →ₗ[R] A}
/-- Associator formula `(x, y, z) = -(x * y * d (d z))` in `NonUnitalGelfandDorfman R A d`. -/
theorem associator_val (hd : ∀ x y : A, d (x * y) = d x * y + x * d y)
    (x y z : NonUnitalGelfandDorfman R A d) :
    (associator x y z).val = -(x.val * y.val * d (d z.val)) := by
  rw [associator_apply]
  change (x.val * d y.val) * d z.val - x.val * d (y.val * d z.val) = -(x.val * y.val * d (d z.val))
  rw [hd y.val (d z.val), mul_add, ← mul_assoc, ← mul_assoc, sub_add_eq_sub_sub, sub_self, zero_sub]
/-- Non-unital Gel'fand–Dorfman `LeftNovikovRing` structure on `(A, ∘)`. -/
@[instance_reducible] def leftNovikovRing (hd : ∀ x y : A, d (x * y) = d x * y + x * d y) :
    LeftNovikovRing (NonUnitalGelfandDorfman R A d) where
  __ := instNonUnitalNonAssocRing
  assoc_symm' x y z := NonUnitalGelfandDorfman.ext <| by
    rw [associator_val hd, associator_val hd, mul_comm x.val y.val]
  mul_right_comm' x y z := NonUnitalGelfandDorfman.ext <| mul_right_comm x.val (d y.val) (d z.val)
/-- Non-unital Gel'fand–Dorfman `LeftNovikovAlgebra R` structure on `(A, ∘)`. -/
@[instance_reducible] def leftNovikovAlgebra [IsScalarTower R A A] [SMulCommClass R A A]
    (hd : ∀ x y : A, d (x * y) = d x * y + x * d y) :
    @LeftNovikovAlgebra R (NonUnitalGelfandDorfman R A d) _ (leftNovikovRing hd) :=
  @LeftNovikovAlgebra.mk R (NonUnitalGelfandDorfman R A d) _ (leftNovikovRing hd)
    (@LeftPreLieAlgebra.mk R _ (NonUnitalGelfandDorfman R A d)
      (leftNovikovRing hd).toLeftPreLieRing instModule instIsScalarTower instSMulCommClass)
/-- Wronskian commutator `LieRing` on `NonUnitalGelfandDorfman R A d`. -/
@[instance_reducible] def commutatorLieRing (hd : ∀ x y : A, d (x * y) = d x * y + x * d y) :
    LieRing (NonUnitalGelfandDorfman R A d) :=
  @LieAdmissibleRing.instLieRing _
    (@LeftPreLieRing.instLieAdmissibleRing _ (leftNovikovRing hd).toLeftPreLieRing)
/-- Wronskian commutator Lie bracket `[x, y] = x d(y) - y d(x)` on `NonUnitalGelfandDorfman`. -/
@[simp, grind =] theorem commutator_bracket_val (hd : ∀ x y : A, d (x * y) = d x * y + x * d y)
    (x y : NonUnitalGelfandDorfman R A d) :
    (@Bracket.bracket _ _ (commutatorLieRing hd).toBracket x y).val =
      x.val * d y.val - y.val * d x.val := by rfl
end CommDiff

section UnitalBridge
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
/-- Canonical non-unital `R`-algebra isomorphism from `NonUnitalGelfandDorfman R A D.toLinearMap`
to `GelfandDorfman D 0` for unital commutative `A` and `D : Derivation R A A`. -/
def toGelfandDorfmanEquiv (D : Derivation R A A) :
    NonUnitalGelfandDorfman R A D.toLinearMap ≃ₙₐ[R] GelfandDorfman D 0 where
  toFun x := GelfandDorfman.ofGelfandDorfman x.val
  invFun y := ⟨GelfandDorfman.toGelfandDorfman y⟩
  left_inv x := NonUnitalGelfandDorfman.ext <|
    GelfandDorfman.toGelfandDorfman_ofGelfandDorfman x.val
  right_inv y := GelfandDorfman.ofGelfandDorfman_toGelfandDorfman y
  map_mul' x y := GelfandDorfman.toGelfandDorfman.injective <| by simp [mul_val]
  map_add' x y := GelfandDorfman.toGelfandDorfman.injective <| by simp [add_val]
  map_smul' r x := GelfandDorfman.toGelfandDorfman.injective <| by simp [smul_val]
@[simp, grind =] theorem toGelfandDorfmanEquiv_apply (D : Derivation R A A)
    (x : NonUnitalGelfandDorfman R A D.toLinearMap) :
    GelfandDorfman.toGelfandDorfman (toGelfandDorfmanEquiv D x) = x.val :=
  GelfandDorfman.toGelfandDorfman_ofGelfandDorfman x.val
@[simp, grind =] theorem toGelfandDorfmanEquiv_symm_val (D : Derivation R A A)
    (y : GelfandDorfman D 0) :
    ((toGelfandDorfmanEquiv D).symm y).val = GelfandDorfman.toGelfandDorfman y := by rfl
end UnitalBridge
end NonUnitalGelfandDorfman

/-! ### 2. Co-identity characterization of Novikov coalgebras (Proposition 1) -/

section Prop1
/-- Right-leg tensor flip `id ⊗ τ : (C ⊗ C) ⊗ C ≃ₗ[R] (C ⊗ C) ⊗ C` sending
`(x ⊗ₜ y) ⊗ₜ z` to `(x ⊗ₜ z) ⊗ₜ y`. -/
def swapRight23 (R C : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C] :
    (C ⊗[R] C) ⊗[R] C ≃ₗ[R] (C ⊗[R] C) ⊗[R] C :=
  (TensorProduct.assoc R C C C).trans
    (((TensorProduct.comm R C C).lTensor C).trans (TensorProduct.assoc R C C C).symm)
theorem swapRight23_def (R C : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C] :
    swapRight23 R C = (TensorProduct.assoc R C C C).trans
      (((TensorProduct.comm R C C).lTensor C).trans (TensorProduct.assoc R C C C).symm) := by rfl
@[simp, grind =] theorem swapRight23_tmul {R C : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] (x y z : C) :
    swapRight23 R C ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = (x ⊗ₜ[R] z) ⊗ₜ[R] y := by rfl
@[simp, grind =] theorem rho3_swapRight23 {R C : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] (f g h : Module.Dual R C) (t : (C ⊗[R] C) ⊗[R] C) :
    rho3 R C ((f ⊗ₜ[R] g) ⊗ₜ[R] h) (swapRight23 R C t) =
      rho3 R C ((f ⊗ₜ[R] h) ⊗ₜ[R] g) t := by
  have heq : (rho3 R C ((f ⊗ₜ[R] g) ⊗ₜ[R] h)) ∘ₗ (swapRight23 R C).toLinearMap =
      rho3 R C ((f ⊗ₜ[R] h) ⊗ₜ[R] g) :=
    TensorProduct.ext_threefold fun x y z ↦ by simp [mul_assoc, mul_comm (g z) (h y)]
  exact congr($heq t)

private lemma linearEquiv_rTensor_comm_toLinearMap (R C : Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] :
    ((TensorProduct.comm R C C).rTensor C).toLinearMap =
      (TensorProduct.comm R C C).toLinearMap.rTensor C :=
  TensorProduct.ext_threefold fun _ _ _ ↦ rfl

private lemma dualAlgebra_mul3_apply {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    (Δ : C →ₗ[R] C ⊗[R] C) (f g h : DualAlgebra Δ) (c : C) :
    ((f * g) * h) c = rho3 R C ((f.toDual ⊗ₜ[R] g.toDual) ⊗ₜ[R] h.toDual) (Δ.rTensor C (Δ c)) := by
  rw [DualAlgebra.mul_apply, DualAlgebra.toDual_mul, ← rho3_rTensor_comul]

private lemma forall_dualAlgebra_eq_iff_linearMap_eq {F C : Type*} [Field F] [AddCommGroup C]
    [Module F C] {Δ : C →ₗ[F] C ⊗[F] C} {P Q : DualAlgebra Δ → DualAlgebra Δ → DualAlgebra Δ →
      DualAlgebra Δ} {L₁ L₂ : C →ₗ[F] (C ⊗[F] C) ⊗[F] C}
    (hP : ∀ f g k c, P f g k c = rho3 F C ((f.toDual ⊗ₜ[F] g.toDual) ⊗ₜ[F] k.toDual) (L₁ c))
    (hQ : ∀ f g k c, Q f g k c = rho3 F C ((f.toDual ⊗ₜ[F] g.toDual) ⊗ₜ[F] k.toDual) (L₂ c)) :
    (∀ f g k, P f g k = Q f g k) ↔ L₁ = L₂ := by
  refine ⟨fun h ↦ LinearMap.ext fun c ↦ eq_of_forall_dual_tmul3_eq fun α β γ ↦ ?_,
    fun h f g k ↦ DualAlgebra.ext fun c ↦ by rw [hP, hQ, congr($h c)]⟩
  simpa only [hP, hQ, DualAlgebra.toDual_ofDual] using
    DFunLike.congr_fun (h (.ofDual Δ α) (.ofDual Δ β) (.ofDual Δ γ)) c

/-- Over a field `F`, `(C, Δ)` is left-symmetric iff its coassociator is invariant under
`τ ⊗ id`. -/
theorem isLeftSymmetricCoalgebra_iff_coassociator {F C : Type*} [Field F] [AddCommGroup C]
    [Module F C] (Δ : C →ₗ[F] C ⊗[F] C) :
    IsLeftSymmetricCoalgebra Δ ↔
      coassociator Δ = ((TensorProduct.comm F C C).rTensor C).toLinearMap ∘ₗ coassociator Δ :=
  forall_dualAlgebra_eq_iff_linearMap_eq (rho3_coassociator Δ) fun _ _ _ _ ↦ by
    rw [rho3_coassociator, LinearMap.comp_apply, linearEquiv_rTensor_comm_toLinearMap,
      rho3_rTensor_comm]

/-- Over a field `F`, `(C, Δ)` is a Novikov coalgebra if and only if
`(Δ ⊗ id - id ⊗ Δ) Δ = (τ ⊗ id) (Δ ⊗ id - id ⊗ Δ) Δ` and
`(Δ ⊗ id) Δ = (id ⊗ τ) (Δ ⊗ id) Δ`. -/
theorem prop1_isNovikovCoalgebra_iff {F C : Type*} [Field F] [AddCommGroup C] [Module F C]
    (Δ : C →ₗ[F] C ⊗[F] C) :
    IsNovikovCoalgebra Δ ↔
      coassociator Δ = ((TensorProduct.comm F C C).rTensor C).toLinearMap ∘ₗ coassociator Δ ∧
        Δ.rTensor C ∘ₗ Δ = (swapRight23 F C).toLinearMap ∘ₗ (Δ.rTensor C ∘ₗ Δ) := by
  rw [isNovikovCoalgebra_iff_associator, ← isLeftSymmetricCoalgebra_iff,
    isLeftSymmetricCoalgebra_iff_coassociator]
  exact and_congr_right' <| forall_dualAlgebra_eq_iff_linearMap_eq (dualAlgebra_mul3_apply Δ)
    fun _ _ _ _ ↦ by
      rw [dualAlgebra_mul3_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        rho3_swapRight23]
end Prop1

/-! ### 3. Coalgebra Gel'fand–Dorfman construction and Proposition 2 -/

section Prop2
variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]

/-- Commutator comultiplication `Δ^{(-)} = (1 - τ) ∘ Δ` on `C`. -/
def commutatorComul (Δ : C →ₗ[R] C ⊗[R] C) : C →ₗ[R] C ⊗[R] C :=
  Δ - (TensorProduct.comm R C C).toLinearMap ∘ₗ Δ
theorem commutatorComul_def (Δ : C →ₗ[R] C ⊗[R] C) :
    commutatorComul Δ = Δ - (TensorProduct.comm R C C).toLinearMap ∘ₗ Δ := by rfl
@[simp, grind =] theorem commutatorComul_apply (Δ : C →ₗ[R] C ⊗[R] C) (a : C) :
    commutatorComul Δ a = Δ a - TensorProduct.comm R C C (Δ a) := by rfl
/-- Expansion of `commutatorComul Δ a` when `Δ a = x ⊗ₜ y`. -/
theorem commutatorComul_of_eq_tmul {Δ : C →ₗ[R] C ⊗[R] C} {a x y : C} (h : Δ a = x ⊗ₜ[R] y) :
    commutatorComul Δ a = x ⊗ₜ[R] y - y ⊗ₜ[R] x := by
  rw [commutatorComul_apply, h, TensorProduct.comm_tmul]

@[simp, grind =] theorem dualMul_commutatorComul (Δ : C →ₗ[R] C ⊗[R] C) (α β : Module.Dual R C) :
    dualMul (commutatorComul Δ) α β = dualMul Δ α β - dualMul Δ β α := by
  ext a; rw [LinearMap.sub_apply, dualMul_apply, commutatorComul_apply, map_sub,
    TensorProduct.dualDistrib_apply_comm, TensorProduct.comm_tmul, dualMul_apply, dualMul_apply]
/-- Convolution multiplication in `DualAlgebra (commutatorComul Δ)` as a commutator. -/
@[grind =] theorem dualAlgebra_commutatorComul_mul_apply (Δ : C →ₗ[R] C ⊗[R] C)
    (f g : DualAlgebra (commutatorComul Δ)) (a : C) :
    (f * g) a = (DualAlgebra.ofDual Δ f.toDual * DualAlgebra.ofDual Δ g.toDual -
      DualAlgebra.ofDual Δ g.toDual * DualAlgebra.ofDual Δ f.toDual) a := by
  rw [← DualAlgebra.toDual_apply, DualAlgebra.toDual_mul, dualMul_commutatorComul]
  simp [← DualAlgebra.toDual_apply]
/-- Convolution of `DualAlgebra Δ` elements in `DualAlgebra (commutatorComul Δ)`. -/
@[grind =] theorem dualAlgebra_commutatorComul_ofDual_mul (Δ : C →ₗ[R] C ⊗[R] C)
    (α β : DualAlgebra Δ) :
    (DualAlgebra.ofDual (commutatorComul Δ) α.toDual *
      DualAlgebra.ofDual (commutatorComul Δ) β.toDual).toDual = (α * β - β * α).toDual := by simp

/-- If `(C, Δ)` is a left-symmetric coalgebra, then `(C, commutatorComul Δ)` is a Lie coalgebra. -/
theorem IsLeftSymmetricCoalgebra.isLieCoalgebra_commutatorComul {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsLeftSymmetricCoalgebra Δ) : IsLieCoalgebra (commutatorComul Δ) := by
  let _ : LieRing (DualAlgebra Δ) := h.commutatorLieRing
  have hbr : ∀ u v : DualAlgebra (commutatorComul Δ), DualAlgebra.ofDual Δ (u * v).toDual =
      ⁅DualAlgebra.ofDual Δ u.toDual, DualAlgebra.ofDual Δ v.toDual⁆ := fun u v ↦
    DualAlgebra.ext fun a ↦ by
      rw [h.commutatorLieRing_bracket, DualAlgebra.ofDual_apply, DualAlgebra.toDual_apply,
        dualAlgebra_commutatorComul_mul_apply]
  rw [isLieCoalgebra_iff]
  refine ⟨fun f ↦ (DualAlgebra.toDualEquiv _).injective ((DualAlgebra.ofDual Δ).injective ?_),
    fun f g k ↦ (DualAlgebra.toDualEquiv _).injective ((DualAlgebra.ofDual Δ).injective ?_)⟩
  · simp only [DualAlgebra.toDualEquiv_apply, hbr, lie_self, map_zero]
  · simp only [DualAlgebra.toDualEquiv_apply, map_add, hbr, map_zero, lie_jacobi]

/-- Coalgebra Gel'fand–Dorfman comultiplication `Δ_N = (id ⊗ d) ∘ Δ` on `C`. -/
def novikovComul (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) : C →ₗ[R] C ⊗[R] C := d.lTensor C ∘ₗ Δ
theorem novikovComul_def (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) :
    novikovComul Δ d = d.lTensor C ∘ₗ Δ := by rfl
@[simp, grind =] theorem novikovComul_apply (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) (a : C) :
    novikovComul Δ d a = d.lTensor C (Δ a) := by rfl
/-- Expansion of `novikovComul Δ d a` when `Δ a = x ⊗ₜ y`. -/
theorem novikovComul_of_eq_tmul {Δ : C →ₗ[R] C ⊗[R] C} (d : C →ₗ[R] C) {a x y : C}
    (h : Δ a = x ⊗ₜ[R] y) : novikovComul Δ d a = x ⊗ₜ[R] d y := by
  rw [novikovComul_apply, h, LinearMap.lTensor_tmul]

private lemma dualDistrib_lTensor_apply (d : C →ₗ[R] C) (f g : Module.Dual R C) (t : C ⊗[R] C) :
    TensorProduct.dualDistrib R C C (f ⊗ₜ[R] g) (d.lTensor C t) =
      TensorProduct.dualDistrib R C C (f ⊗ₜ[R] d.dualMap g) t := by
  induction t using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ h₁ h₂ => simp [h₁, h₂]

@[simp, grind =] theorem dualMul_novikovComul (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C)
    (α β : Module.Dual R C) :
    dualMul (novikovComul Δ d) α β = dualMul Δ α (d.dualMap β) := by
  ext a; rw [dualMul_apply, novikovComul_apply, dualDistrib_lTensor_apply, dualMul_apply]
/-- Convolution in `DualAlgebra (novikovComul Δ d)` equals `α * dualDeriv Δ d β`. -/
@[grind =] theorem dualAlgebra_novikovComul_ofDual_mul (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C)
    (α β : DualAlgebra Δ) :
    (DualAlgebra.ofDual (novikovComul Δ d) α.toDual *
      DualAlgebra.ofDual (novikovComul Δ d) β.toDual).toDual = (α * dualDeriv Δ d β).toDual := by
  simp

/-- Canonical non-unital `R`-algebra isomorphism between `DualAlgebra (novikovComul Δ d)` and the
Gel'fand–Dorfman algebra `NonUnitalGelfandDorfman R (DualAlgebra Δ) (dualDeriv Δ d)`. -/
def dualAlgebraNovikovEquiv (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) :
    DualAlgebra (novikovComul Δ d) ≃ₙₐ[R]
      NonUnitalGelfandDorfman R (DualAlgebra Δ) (dualDeriv Δ d) where
  toFun f := ⟨DualAlgebra.ofDual Δ f.toDual⟩
  invFun x := DualAlgebra.ofDual (novikovComul Δ d) x.val.toDual
  left_inv f := by simp
  right_inv x := NonUnitalGelfandDorfman.ext <| by simp
  map_mul' f g := NonUnitalGelfandDorfman.ext <| (DualAlgebra.toDualEquiv Δ).injective <| by
    simp [dualMul_novikovComul]
  map_add' f g := NonUnitalGelfandDorfman.ext <| by simp
  map_smul' r f := NonUnitalGelfandDorfman.ext <| by simp
@[simp, grind =] theorem dualAlgebraNovikovEquiv_val (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C)
    (f : DualAlgebra (novikovComul Δ d)) :
    (dualAlgebraNovikovEquiv Δ d f).val = DualAlgebra.ofDual Δ f.toDual := by rfl
@[simp, grind =] theorem dualAlgebraNovikovEquiv_symm_apply (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C)
    (x : NonUnitalGelfandDorfman R (DualAlgebra Δ) (dualDeriv Δ d)) :
    (dualAlgebraNovikovEquiv Δ d).symm x = DualAlgebra.ofDual (novikovComul Δ d) x.val.toDual := by
  rfl

/-- Coalgebra Gel'fand–Dorfman Lie comultiplication `Δ_L = Δ_N^{(-)} = (1 - τ) ∘ (id ⊗ d) ∘ Δ`. -/
def lieComul (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) : C →ₗ[R] C ⊗[R] C :=
  commutatorComul (novikovComul Δ d)
theorem lieComul_def (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) :
    lieComul Δ d = commutatorComul (novikovComul Δ d) := by rfl
@[simp, grind =] theorem lieComul_apply (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) (a : C) :
    lieComul Δ d a = d.lTensor C (Δ a) - TensorProduct.comm R C C (d.lTensor C (Δ a)) := by rfl
/-- Expansion of `lieComul Δ d a` when `Δ a = x ⊗ₜ y`. -/
theorem lieComul_of_eq_tmul {Δ : C →ₗ[R] C ⊗[R] C} (d : C →ₗ[R] C) {a x y : C}
    (h : Δ a = x ⊗ₜ[R] y) : lieComul Δ d a = x ⊗ₜ[R] d y - d y ⊗ₜ[R] x := by
  rw [lieComul_def, commutatorComul_of_eq_tmul (novikovComul_of_eq_tmul d h)]

/-- If `(C, Δ, d)` is a coassociative, cocommutative differential coalgebra, then
`(C, novikovComul Δ d)` is a Novikov coalgebra whose dual product is
`α ∘ β = α * dualDeriv Δ d β`. -/
theorem prop2_novikovCoalgebra {Δ : C →ₗ[R] C ⊗[R] C} {d : C →ₗ[R] C}
    (ha : IsCoassociative Δ) (hc : IsCocommutative Δ) (hd : IsCoderivation Δ d) :
    IsNovikovCoalgebra (novikovComul Δ d) ∧ ∀ α β : DualAlgebra Δ,
      (DualAlgebra.ofDual (novikovComul Δ d) α.toDual *
        DualAlgebra.ofDual (novikovComul Δ d) β.toDual).toDual = (α * dualDeriv Δ d β).toDual := by
  refine ⟨?_, dualAlgebra_novikovComul_ofDual_mul Δ d⟩
  let _ : NonUnitalCommRing (DualAlgebra Δ) :=
    { DualAlgebra.instNonUnitalNonAssocRing with
      mul_assoc := ha.mul_assoc, mul_comm := hc.mul_comm }
  let _ : LeftNovikovRing (NonUnitalGelfandDorfman R (DualAlgebra Δ) (dualDeriv Δ d)) :=
    NonUnitalGelfandDorfman.leftNovikovRing (lemma1_dualDeriv_mul hd)
  let e := dualAlgebraNovikovEquiv Δ d
  rw [isNovikovCoalgebra_iff_associator]
  refine ⟨fun f g k ↦ EquivLike.injective e ?_, fun f g k ↦ EquivLike.injective e ?_⟩
  · have hsymm := LeftPreLieRing.assoc_symm (e f) (e g) (e k)
    simp only [associator_apply, map_sub, map_mul] at hsymm ⊢; exact hsymm
  · simp only [map_mul, LeftNovikovRing.mul_right_comm]

/-- If `(C, Δ, d)` is a coassociative, cocommutative differential coalgebra, then
`(C, lieComul Δ d)` is a Lie coalgebra whose dual bracket is
`[α, β] = α * dualDeriv Δ d β - dualDeriv Δ d α * β`. -/
theorem prop2_lieCoalgebra {Δ : C →ₗ[R] C ⊗[R] C} {d : C →ₗ[R] C}
    (ha : IsCoassociative Δ) (hc : IsCocommutative Δ) (hd : IsCoderivation Δ d) :
    IsLieCoalgebra (lieComul Δ d) ∧ ∀ α β : DualAlgebra Δ,
      (DualAlgebra.ofDual (lieComul Δ d) α.toDual *
        DualAlgebra.ofDual (lieComul Δ d) β.toDual).toDual =
        (α * dualDeriv Δ d β - dualDeriv Δ d α * β).toDual := by
  have hN := (prop2_novikovCoalgebra ha hc hd).1
  refine ⟨hN.isLeftSymmetricCoalgebra.isLieCoalgebra_commutatorComul, fun α β ↦ ?_⟩
  rw [lieComul_def, DualAlgebra.toDual_mul, DualAlgebra.toDual_ofDual, DualAlgebra.toDual_ofDual,
    dualMul_commutatorComul, dualMul_novikovComul, dualMul_novikovComul, ← dualDeriv_toDual,
    ← dualDeriv_toDual, ← DualAlgebra.toDual_mul, ← DualAlgebra.toDual_mul,
    hc.mul_comm β (dualDeriv Δ d α), DualAlgebra.toDual_sub]

/-- Convolution `LieRing` structure on `DualAlgebra Δ` with exposed bracket `⁅f, g⁆ = f * g`. -/
@[instance_reducible] def IsLieCoalgebra.convLieRing {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsLieCoalgebra Δ) : LieRing (DualAlgebra Δ) where
  bracket f g := f * g
  add_lie := add_mul
  lie_add := mul_add
  lie_self f := ((isLieCoalgebra_iff Δ).mp h).1 f
  leibniz_lie f g k := by
    have hj := ((isLieCoalgebra_iff Δ).mp h).2 f g k
    rw [h.mul_swap k f, mul_neg, h.mul_swap k (f * g)] at hj
    exact eq_of_sub_eq_zero ((by abel : f * (g * k) - (f * g * k + g * (f * k)) =
      f * (g * k) + -(g * (f * k)) + -(f * g * k)).trans hj)
@[simp, grind =] theorem IsLieCoalgebra.convLieRing_bracket {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsLieCoalgebra Δ) (f g : DualAlgebra Δ) :
    @Bracket.bracket (DualAlgebra Δ) (DualAlgebra Δ) h.convLieRing.toBracket f g = f * g := by rfl
end Prop2

/-! ### 4. Examples 1–3, Lemma 3, Proposition 3, Theorem 1, and Theorem 2 -/

section Examples123

/-- Underlying module `Option ℕ →₀ R` with basis `e, f_1, f_2, ...`. -/
abbrev Ex1Space (R : Type*) [Semiring R] : Type _ := Option ℕ →₀ R
/-- Basis vector `e` (`none`) of `Ex1Space R`. -/
noncomputable def ex1E (R : Type*) [Semiring R] : Option ℕ →₀ R := Finsupp.single none 1
theorem ex1E_def (R : Type*) [Semiring R] : ex1E R = Finsupp.single none 1 := by rfl
/-- Basis vector `f_{i+1}` (`some i`, 0-indexed by `i : ℕ`) of `Ex1Space R`. -/
noncomputable def ex1F (R : Type*) [Semiring R] (i : ℕ) : Option ℕ →₀ R := Finsupp.single (some i) 1
theorem ex1F_def (R : Type*) [Semiring R] (i : ℕ) : ex1F R i = Finsupp.single (some i) 1 := by rfl

private lemma ex1_hom_ext {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {φ ψ : (Option ℕ →₀ R) →ₗ[R] M} (he : φ (ex1E R) = ψ (ex1E R))
    (hf : ∀ i : ℕ, φ (ex1F R i) = ψ (ex1F R i)) : φ = ψ :=
  Finsupp.lhom_ext' fun o ↦ LinearMap.ext_ring <| by cases o with | none => exact he | some i =>
    exact hf i

private lemma ex1_dualAlgebra_ext {R : Type*} [CommRing R]
    {Δ : (Option ℕ →₀ R) →ₗ[R] (Option ℕ →₀ R) ⊗[R] (Option ℕ →₀ R)}
    {x y : DualAlgebra Δ} (he : x (ex1E R) = y (ex1E R))
    (hf : ∀ i : ℕ, x (ex1F R i) = y (ex1F R i)) : x = y := by
  apply (DualAlgebra.toDualEquiv Δ).injective
  rw [DualAlgebra.toDualEquiv_apply, DualAlgebra.toDualEquiv_apply]; exact ex1_hom_ext he hf

private lemma ex1_submodule_eq_top {R : Type*} [Semiring R] {B : Submodule R (Option ℕ →₀ R)}
    (he : ex1E R ∈ B) (hf : ∀ i : ℕ, ex1F R i ∈ B) : B = ⊤ := by
  rw [eq_top_iff, ← (Finsupp.basisSingleOne (R := R) (ι := Option ℕ)).span_eq, Submodule.span_le]
  rintro _ ⟨o, rfl⟩; cases o with
  | none => simpa [ex1E_def] using he
  | some i => simpa [ex1F_def] using hf i

private lemma ex1_eq_top_of_step {R : Type*} [Semiring R] {B : Submodule R (Option ℕ →₀ R)}
    (hf0 : ex1F R 0 ∈ B) (hstep : ∀ i : ℕ, ex1F R i ∈ B → ex1E R ∈ B ∧ ex1F R (i + 1) ∈ B) :
    B = ⊤ :=
  ex1_submodule_eq_top (hstep 0 hf0).1 fun i ↦ by
    induction i with | zero => exact hf0 | succ i ih => exact (hstep i ih).2

private lemma ex1E_ne_zero (R : Type*) [Semiring R] [Nontrivial R] : ex1E R ≠ 0 := by
  simp [ex1E_def]
private lemma ex1F_ne_zero (R : Type*) [Semiring R] [Nontrivial R] (i : ℕ) : ex1F R i ≠ 0 := by
  simp [ex1F_def]

private lemma linearIndependent_ex1_pair {F : Type*} [Field F] {o₁ o₂ : Option ℕ} (hne : o₁ ≠ o₂) :
    LinearIndependent F ![Finsupp.single o₁ (1 : F), Finsupp.single o₂ (1 : F)] := by
  have hinj : Function.Injective ![o₁, o₂] := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [hne.symm]
  have hfun : ![Finsupp.single o₁ (1 : F), Finsupp.single o₂ (1 : F)] =
      (Finsupp.basisSingleOne (R := F) (ι := Option ℕ)) ∘ ![o₁, o₂] :=
    funext fun k ↦ by fin_cases k <;> simp
  rw [hfun]; exact (Finsupp.basisSingleOne (R := F) (ι := Option ℕ)).linearIndependent.comp _ hinj

/-- `Option ℕ →₀ F` is infinite-dimensional over any field `F`. -/
theorem ex1Space_not_moduleFinite (F : Type*) [Field F] : ¬ Module.Finite F (Option ℕ →₀ F) := by
  intro _
  have _ : Finite (Option ℕ) :=
    (Finsupp.basisSingleOne (R := F) (ι := Option ℕ)).linearIndependent.finite
  exact not_finite (Option ℕ)

private lemma not_locallyFinite_of_eq_top {F : Type*} [Field F]
    {Δ : (Option ℕ →₀ F) →ₗ[F] (Option ℕ →₀ F) ⊗[F] (Option ℕ →₀ F)}
    {x : Option ℕ →₀ F} (htop : subcoalgebraGenerated Δ {x} = ⊤) : ¬ IsLocallyFinite Δ := by
  intro hlf; have hfin := (isLocallyFinite_iff Δ).mp hlf {x} (Set.finite_singleton x)
  rw [htop] at hfin; exact ex1Space_not_moduleFinite F (Module.Finite.equiv Submodule.topEquiv)

/-- Comultiplication `Δ` on `Option ℕ →₀ R` with `Δ(e) = e ⊗ e` and
`Δ(f_i) = f_i ⊗ e + e ⊗ f_i`. -/
noncomputable def ex1Comul (R : Type*) [CommRing R] :
    (Option ℕ →₀ R) →ₗ[R] (Option ℕ →₀ R) ⊗[R] (Option ℕ →₀ R) :=
  Finsupp.linearCombination R fun
    | none => ex1E R ⊗ₜ[R] ex1E R
    | some i => ex1F R i ⊗ₜ[R] ex1E R + ex1E R ⊗ₜ[R] ex1F R i
@[simp, grind =] theorem ex1Comul_e (R : Type*) [CommRing R] :
    ex1Comul R (ex1E R) = ex1E R ⊗ₜ[R] ex1E R := by simp [ex1Comul, ex1E_def]
@[simp, grind =] theorem ex1Comul_f (R : Type*) [CommRing R] (i : ℕ) :
    ex1Comul R (ex1F R i) = ex1F R i ⊗ₜ[R] ex1E R + ex1E R ⊗ₜ[R] ex1F R i := by
  simp [ex1Comul, ex1F_def]

/-- Coderivation `d` on `Option ℕ →₀ R` with `d(e) = 0` and `d(f_i) = f_{i+1}`. -/
noncomputable def ex1Coderiv (R : Type*) [CommRing R] :
    (Option ℕ →₀ R) →ₗ[R] (Option ℕ →₀ R) :=
  Finsupp.linearCombination R fun | none => 0 | some i => ex1F R (i + 1)
@[simp, grind =] theorem ex1Coderiv_e (R : Type*) [CommRing R] :
    ex1Coderiv R (ex1E R) = 0 := by simp [ex1Coderiv, ex1E_def]
@[simp, grind =] theorem ex1Coderiv_f (R : Type*) [CommRing R] (i : ℕ) :
    ex1Coderiv R (ex1F R i) = ex1F R (i + 1) := by simp [ex1Coderiv, ex1F_def]

/-- `(Ex1Space R, ex1Comul R, ex1Coderiv R)` is a coassociative, cocommutative differential
coalgebra. -/
theorem lemma3_ex1_diffCoalgebra (R : Type*) [CommRing R] :
    IsCoassociative (ex1Comul R) ∧ IsCocommutative (ex1Comul R) ∧
      IsCoderivation (ex1Comul R) (ex1Coderiv R) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isCoassociative_def]; refine ex1_hom_ext (by simp [coassociator_apply]) fun i ↦ ?_
    rw [coassociator_apply, LinearMap.zero_apply, ex1Comul_f]
    simp only [map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, ex1Comul_e, ex1Comul_f,
      add_tmul, tmul_add, TensorProduct.assoc_symm_tmul]; abel
  · rw [isCocommutative_def]; exact ex1_hom_ext (by simp) fun _ ↦ by simp [add_comm]
  · rw [isCoderivation_def]; exact ex1_hom_ext (by simp) fun _ ↦ by simp

/-- Over a field `F`, the differential subcoalgebra generated by `f_1` (`ex1F F 0`) is all
of `Option ℕ →₀ F`. -/
theorem ex1_diffSubcoalgebraGenerated_f0_eq_top (F : Type*) [Field F] :
    diffSubcoalgebraGenerated (ex1Comul F) (ex1Coderiv F) {ex1F F 0} = ⊤ := by
  set B := diffSubcoalgebraGenerated (ex1Comul F) (ex1Coderiv F) {ex1F F 0}
  have hB := (isDiffSubcoalgebra_iff _ _ B).mp
    (isDiffSubcoalgebra_diffSubcoalgebraGenerated (ex1Comul F) (ex1Coderiv F) {ex1F F 0})
  have hf0 : ex1F F 0 ∈ B :=
    subset_diffSubcoalgebraGenerated (ex1Comul F) (ex1Coderiv F) {ex1F F 0} rfl
  have hf : ∀ i : ℕ, ex1F F i ∈ B := fun i ↦ by
    induction i with | zero => exact hf0 | succ i ih =>
      simpa only [ex1Coderiv_f] using hB.2 (ex1F F i) ih
  have hmem : ∑ k : Fin 2, (![ex1F F 0, ex1E F] k) ⊗ₜ[F] (![ex1E F, ex1F F 0] k) ∈
      LinearMap.range (TensorProduct.map B.subtype B.subtype) := by
    rw [Fin.sum_univ_two]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← ex1Comul_f]
      using (isSubcoalgebra_iff (ex1Comul F) B).mp hB.1 (ex1F F 0) hf0
  have hli : LinearIndependent F ![ex1F F 0, ex1E F] :=
    linearIndependent_ex1_pair (by simp : (some 0 : Option ℕ) ≠ none)
  exact ex1_submodule_eq_top (lemma2_right_mem hli hmem 0) hf

/-- Differential identity `x' * y' = 0` on `DualAlgebra (ex1Comul R)`. -/
theorem ex1_dualDeriv_mul_dualDeriv_eq_zero {R : Type*} [CommRing R]
    (x y : DualAlgebra (ex1Comul R)) :
    dualDeriv (ex1Comul R) (ex1Coderiv R) x * dualDeriv (ex1Comul R) (ex1Coderiv R) y = 0 := by
  refine ex1_dualAlgebra_ext ?_ fun i ↦ by simp [DualAlgebra.mul_apply]
  rw [DualAlgebra.mul_apply_of_eq_tmul _ _ (ex1Comul_e R), dualDeriv_apply, ex1Coderiv_e,
    map_zero, zero_mul, DualAlgebra.zero_apply]

/-- `(Ex1Space F, ex1Comul F, ex1Coderiv F)` is not locally finite, and its dual
differential algebra satisfies `x' * y' = 0`. -/
theorem prop3_ex1_not_locallyFinite_and_identity (F : Type*) [Field F] :
    ¬ IsLocallyFiniteDiff (ex1Comul F) (ex1Coderiv F) ∧ ∀ x y : DualAlgebra (ex1Comul F),
      dualDeriv (ex1Comul F) (ex1Coderiv F) x * dualDeriv (ex1Comul F) (ex1Coderiv F) y = 0 := by
  refine ⟨fun hlf ↦ ?_, ex1_dualDeriv_mul_dualDeriv_eq_zero⟩
  have hfin := (isLocallyFiniteDiff_iff _ _).mp hlf {ex1F F 0} (Set.finite_singleton _)
  rw [ex1_diffSubcoalgebraGenerated_f0_eq_top F] at hfin
  exact ex1Space_not_moduleFinite F (Module.Finite.equiv Submodule.topEquiv)

/-- Novikov comultiplication `Δ_N = (id ⊗ d) ∘ Δ` on `Option ℕ →₀ R`. -/
noncomputable def ex2Comul (R : Type*) [CommRing R] :
    (Option ℕ →₀ R) →ₗ[R] (Option ℕ →₀ R) ⊗[R] (Option ℕ →₀ R) :=
  novikovComul (ex1Comul R) (ex1Coderiv R)
theorem ex2Comul_def (R : Type*) [CommRing R] :
    ex2Comul R = novikovComul (ex1Comul R) (ex1Coderiv R) := by rfl
@[simp, grind =] theorem ex2Comul_e (R : Type*) [CommRing R] : ex2Comul R (ex1E R) = 0 := by
  rw [ex2Comul_def, novikovComul_of_eq_tmul (ex1Coderiv R) (ex1Comul_e R), ex1Coderiv_e, tmul_zero]
@[simp, grind =] theorem ex2Comul_f (R : Type*) [CommRing R] (i : ℕ) :
    ex2Comul R (ex1F R i) = ex1E R ⊗ₜ[R] ex1F R (i + 1) := by
  rw [ex2Comul_def, novikovComul_apply, ex1Comul_f, map_add, LinearMap.lTensor_tmul,
    LinearMap.lTensor_tmul, ex1Coderiv_e, ex1Coderiv_f, tmul_zero, zero_add]

/-- `(Option ℕ →₀ R, ex2Comul R)` is a Novikov coalgebra. -/
theorem ex2_isNovikovCoalgebra (R : Type*) [CommRing R] : IsNovikovCoalgebra (ex2Comul R) := by
  obtain ⟨ha, hc, hd⟩ := lemma3_ex1_diffCoalgebra R; exact (prop2_novikovCoalgebra ha hc hd).1

/-- Over a field `F`, the `ex2Comul F`-subcoalgebra generated by `f_1` (`ex1F F 0`) is `⊤`. -/
theorem ex2_subcoalgebraGenerated_f0_eq_top (F : Type*) [Field F] :
    subcoalgebraGenerated (ex2Comul F) {ex1F F 0} = ⊤ := by
  set B := subcoalgebraGenerated (ex2Comul F) {ex1F F 0}
  have hB := (isSubcoalgebra_iff (ex2Comul F) B).mp
    (isSubcoalgebra_subcoalgebraGenerated (ex2Comul F) {ex1F F 0})
  refine ex1_eq_top_of_step (subset_subcoalgebraGenerated (ex2Comul F) {ex1F F 0} rfl)
    fun i hfi ↦ ?_
  have hmem := hB (ex1F F i) hfi; rw [ex2Comul_f] at hmem
  exact tmul_mem_range_subtype_imp (ex1E_ne_zero F) (ex1F_ne_zero F (i + 1)) hmem

/-- Nilpotency identity `(x * y) * z = 0` in `DualAlgebra (ex2Comul R)`. -/
theorem ex2_mul_mul_eq_zero {R : Type*} [CommRing R] (x y z : DualAlgebra (ex2Comul R)) :
    (x * y) * z = 0 := by
  have hxye : (x * y) (ex1E R) = 0 := by simp [DualAlgebra.mul_apply]
  refine ex1_dualAlgebra_ext (by simp [DualAlgebra.mul_apply]) fun i ↦ ?_
  rw [DualAlgebra.mul_apply_of_eq_tmul (x * y) z (ex2Comul_f R i), hxye, zero_mul,
    DualAlgebra.zero_apply]

/-- The Novikov coalgebra `(Option ℕ →₀ F, ex2Comul F)` is not locally finite, and its dual
Novikov algebra satisfies `(x * y) * z = 0`. -/
theorem thm1_ex2_novikov (F : Type*) [Field F] :
    IsNovikovCoalgebra (ex2Comul F) ∧ ¬ IsLocallyFinite (ex2Comul F) ∧
      ∀ x y z : DualAlgebra (ex2Comul F), (x * y) * z = 0 :=
  ⟨ex2_isNovikovCoalgebra F, not_locallyFinite_of_eq_top (ex2_subcoalgebraGenerated_f0_eq_top F),
    ex2_mul_mul_eq_zero⟩

/-- Lie comultiplication `Δ_L = Δ_N^{(-)}` on `Option ℕ →₀ R`. -/
noncomputable def ex3Comul (R : Type*) [CommRing R] :
    (Option ℕ →₀ R) →ₗ[R] (Option ℕ →₀ R) ⊗[R] (Option ℕ →₀ R) :=
  lieComul (ex1Comul R) (ex1Coderiv R)
theorem ex3Comul_def (R : Type*) [CommRing R] :
    ex3Comul R = lieComul (ex1Comul R) (ex1Coderiv R) := by rfl
@[simp, grind =] theorem ex3Comul_e (R : Type*) [CommRing R] : ex3Comul R (ex1E R) = 0 := by
  rw [ex3Comul_def, lieComul_def, commutatorComul_apply, ← ex2Comul_def, ex2Comul_e, map_zero,
    sub_zero]
@[simp, grind =] theorem ex3Comul_f (R : Type*) [CommRing R] (i : ℕ) :
    ex3Comul R (ex1F R i) = ex1E R ⊗ₜ[R] ex1F R (i + 1) - ex1F R (i + 1) ⊗ₜ[R] ex1E R := by
  rw [ex3Comul_def, lieComul_def, ← ex2Comul_def, commutatorComul_of_eq_tmul (ex2Comul_f R i)]

/-- `(Option ℕ →₀ R, ex3Comul R)` is a Lie coalgebra. -/
theorem ex3_isLieCoalgebra (R : Type*) [CommRing R] : IsLieCoalgebra (ex3Comul R) := by
  obtain ⟨ha, hc, hd⟩ := lemma3_ex1_diffCoalgebra R; exact (prop2_lieCoalgebra ha hc hd).1

/-- Over a field `F`, the `ex3Comul F`-subcoalgebra generated by `f_1` (`ex1F F 0`) is `⊤`. -/
theorem ex3_subcoalgebraGenerated_f0_eq_top (F : Type*) [Field F] :
    subcoalgebraGenerated (ex3Comul F) {ex1F F 0} = ⊤ := by
  set B := subcoalgebraGenerated (ex3Comul F) {ex1F F 0}
  have hB := (isSubcoalgebra_iff (ex3Comul F) B).mp
    (isSubcoalgebra_subcoalgebraGenerated (ex3Comul F) {ex1F F 0})
  refine ex1_eq_top_of_step (subset_subcoalgebraGenerated (ex3Comul F) {ex1F F 0} rfl)
    fun i hfi ↦ ?_
  have hmem : ∑ k : Fin 2,
      (![ex1E F, ex1F F (i + 1)] k) ⊗ₜ[F] (![ex1F F (i + 1), -ex1E F] k) ∈
      LinearMap.range (TensorProduct.map B.subtype B.subtype) := by
    rw [Fin.sum_univ_two]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, tmul_neg,
      ← sub_eq_add_neg, ← ex3Comul_f] using hB (ex1F F i) hfi
  have hli : LinearIndependent F ![ex1E F, ex1F F (i + 1)] :=
    linearIndependent_ex1_pair (by simp : (none : Option ℕ) ≠ some (i + 1))
  have hlr := lemma2_right_mem hli hmem
  exact ⟨B.neg_mem_iff.mp (by simpa using hlr 1), by simpa using hlr 0⟩

/-- Metabelian identity `(x * y) * (z * t) = 0` in `DualAlgebra (ex3Comul R)`. -/
theorem ex3_mul_mul_eq_zero {R : Type*} [CommRing R] (x y z t : DualAlgebra (ex3Comul R)) :
    (x * y) * (z * t) = 0 :=
  ex1_dualAlgebra_ext (by simp [DualAlgebra.mul_apply]) fun _ ↦ by simp [DualAlgebra.mul_apply]

/-- The Lie coalgebra `(Option ℕ →₀ F, ex3Comul F)` is not locally finite, and its dual Lie
algebra satisfies `(x * y) * (z * t) = 0`. -/
theorem thm2_ex3_lie (F : Type*) [Field F] :
    IsLieCoalgebra (ex3Comul F) ∧ ¬ IsLocallyFinite (ex3Comul F) ∧
      ∀ x y z t : DualAlgebra (ex3Comul F), (x * y) * (z * t) = 0 :=
  ⟨ex3_isLieCoalgebra F, not_locallyFinite_of_eq_top (ex3_subcoalgebraGenerated_f0_eq_top F),
    ex3_mul_mul_eq_zero⟩

/-- Lie-bracket formulation `⁅⁅x, y⁆, ⁅z, t⁆⁆ = 0` on `DualAlgebra (ex3Comul F)`. -/
theorem thm2_ex3_lie_bracket (F : Type*) [Field F] (x y z t : DualAlgebra (ex3Comul F)) :
    @Bracket.bracket _ _ (ex3_isLieCoalgebra F).convLieRing.toBracket
      (@Bracket.bracket _ _ (ex3_isLieCoalgebra F).convLieRing.toBracket x y)
      (@Bracket.bracket _ _ (ex3_isLieCoalgebra F).convLieRing.toBracket z t) = 0 := by
  simp [ex3_mul_mul_eq_zero]

end Examples123
end Papers.arxiv_2111_13765

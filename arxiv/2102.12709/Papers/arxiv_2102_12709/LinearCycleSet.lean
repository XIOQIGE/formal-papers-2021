module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeriy Bardakov, Mahender Singh, "A Wells
   type exact sequence for non-degenerate unitary solutions of the Yang--Baxter equation",
   arXiv:2102.12709, https://arxiv.org/abs/2102.12709. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeftBrace.CycleSetBridge
public import Mathlib.GroupTheory.GroupExtension.Defs

import Mathlib.Algebra.Group.Ext
import Mathlib.Tactic.Abel

/-!
# Linear Cycle Sets, Rump Equivalence, and Central Extensions

This module formalizes left linear cycle sets (`LinearCycleSet`), their explicit correspondence
with left braces (`LinearCycleSet.toLeftBrace`, `LeftBrace.toLinearCycleSet`), trivial linear
cycle sets (`TrivialLinearCycleSet`), the concrete four-element nontrivial linear cycle set on
$\mathbb{Z}/4\mathbb{Z}$ (`ZMod4LinearCycleSet`), morphisms, kernels, isomorphisms, automorphism
groups (`LinearCycleSetHom`, `LinearCycleSetEquiv`, `Aut`), central subsets (`IsCentralSubset`),
central extensions (`CentralExtension`), equivalences of central extensions, and extension classes
`Ext`.

## Main declarations

- `LinearCycleSet`, `LinearCycleSet.ext`, `LinearCycleSet.isNondegenerate`,
  `LinearCycleSet.IsTrivial`: linear cycle set axioms, extensionality, non-degeneracy, and
  triviality.
- `LinearCycleSet.toLeftBrace`, `LeftBrace.toLinearCycleSet`,
  `LinearCycleSet.toLeftBrace_toLinearCycleSet_eq`,
  `LeftBrace.toLinearCycleSet_toLeftBrace_eq`: Rump's mutual equivalence between linear cycle sets
  and left braces.
- `TrivialLinearCycleSet`, `ZMod4LinearCycleSet`: trivial and four-element nontrivial linear cycle
  sets.
- `LinearCycleSetHom`, `LinearCycleSetEquiv`, `Aut`, `Aut.toAddAutHom`: morphisms, kernels,
  isomorphisms, automorphism group, and embedding into additive automorphisms.
- `IsCentralSubset`, `CentralExtension`, `CentralExtension.toAddGroupExtension`,
  `CentralExtension.Equiv`, `BundledCentralExtension`, `EquivSetoid`, `Ext`: central subsets,
  central extensions, equivalences, and extension classes.
-/

@[expose] public section

namespace Papers.arxiv_2102_12709

section LinearCycleSetClass

/-- A (left) **linear cycle set** is an additive abelian group $(X, +)$ equipped with a cycle
set structure $\sigma_x(y) = x \cdot y$ satisfying $x \cdot (y + z) = x \cdot y + x \cdot z$ and
$(x + y) \cdot z = (x \cdot y) \cdot (x \cdot z)$ for all $x, y, z \in X$. -/
class LinearCycleSet (X : Type*) extends AddCommGroup X, YangBaxter.CycleSet X where
  /-- Left multiplication $\sigma_x$ is additive in the second argument. -/
  sigma_add : ∀ x y z : X, YangBaxter.CycleSet.sigma x (y + z) =
    YangBaxter.CycleSet.sigma x y + YangBaxter.CycleSet.sigma x z
  /-- Addition in the first argument satisfies $(x + y) \cdot z = (x \cdot y) \cdot (x \cdot z)$. -/
  add_sigma : ∀ x y z : X, YangBaxter.CycleSet.sigma (x + y) z =
    YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma x y) (YangBaxter.CycleSet.sigma x z)

namespace LinearCycleSet

/-- Two `LinearCycleSet` structures on $X$ coincide iff their additions and left multiplications
agree. -/
@[ext]
theorem ext {X : Type*} {c₁ c₂ : LinearCycleSet X}
    (hadd : ∀ x y : X, (let _ := c₁.toAddCommGroup; x + y) =
      (let _ := c₂.toAddCommGroup; x + y))
    (hsigma : ∀ x y : X, @YangBaxter.CycleSet.sigma X c₁.toCycleSet x y =
      @YangBaxter.CycleSet.sigma X c₂.toCycleSet x y) : c₁ = c₂ := by
  have ha : c₁.toAddCommGroup = c₂.toAddCommGroup :=
    AddCommGroup.ext (funext fun x ↦ funext fun y ↦ hadd x y)
  have hs : c₁.toCycleSet = c₂.toCycleSet := YangBaxter.CycleSet.ext hsigma
  cases c₁
  cases c₂
  simp only [] at ha hs
  cases ha
  cases hs
  rfl

section Identities

variable {X : Type*} [LinearCycleSet X]

/-- In any linear cycle set $X$, $x \cdot 0 = 0$. -/
@[simp, grind =]
theorem sigma_zero_right (x : X) : YangBaxter.CycleSet.sigma x 0 = 0 := by
  have h := sigma_add x (0 : X) 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- In any linear cycle set $X$, $x \cdot (-y) = -(x \cdot y)$. -/
@[simp, grind =]
theorem sigma_neg_right (x y : X) :
    YangBaxter.CycleSet.sigma x (-y) = -YangBaxter.CycleSet.sigma x y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← sigma_add, neg_add_cancel, sigma_zero_right]

/-- In any linear cycle set $X$, $x \cdot (y - z) = x \cdot y - x \cdot z$. -/
@[simp, grind =]
theorem sigma_sub_right (x y z : X) :
    YangBaxter.CycleSet.sigma x (y - z) =
      YangBaxter.CycleSet.sigma x y - YangBaxter.CycleSet.sigma x z := by
  rw [sub_eq_add_neg, sigma_add, sigma_neg_right, ← sub_eq_add_neg]

/-- In any linear cycle set $X$, $0 \cdot y = y$. -/
@[simp, grind =]
theorem sigma_zero_left (y : X) : YangBaxter.CycleSet.sigma (0 : X) y = y := by
  have h := add_sigma (0 : X) 0 y
  rw [add_zero, sigma_zero_right] at h
  exact ((YangBaxter.CycleSet.sigma (0 : X)).injective h).symm

/-- In any linear cycle set $X$, $\sigma_0^{-1}(y) = y$. -/
@[simp, grind =]
theorem sigma_symm_zero_left (y : X) : (YangBaxter.CycleSet.sigma (0 : X)).symm y = y :=
  (YangBaxter.CycleSet.sigma (0 : X)).symm_apply_eq.mpr (sigma_zero_left y).symm

/-- In any linear cycle set $X$, $\sigma_x^{-1}(0) = 0$. -/
@[simp, grind =]
theorem sigma_symm_zero_right (x : X) : (YangBaxter.CycleSet.sigma x).symm 0 = 0 :=
  (YangBaxter.CycleSet.sigma x).symm_apply_eq.mpr (sigma_zero_right x).symm

/-- In any linear cycle set $X$, $\sigma_x^{-1}(y + z) = \sigma_x^{-1}(y) + \sigma_x^{-1}(z)$. -/
@[simp, grind =]
theorem sigma_symm_add (x y z : X) :
    (YangBaxter.CycleSet.sigma x).symm (y + z) =
      (YangBaxter.CycleSet.sigma x).symm y + (YangBaxter.CycleSet.sigma x).symm z :=
  (YangBaxter.CycleSet.sigma x).injective (by
    rw [sigma_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

/-- In any linear cycle set $X$, $\sigma_x^{-1}(-y) = -\sigma_x^{-1}(y)$. -/
@[simp, grind =]
theorem sigma_symm_neg (x y : X) :
    (YangBaxter.CycleSet.sigma x).symm (-y) = -(YangBaxter.CycleSet.sigma x).symm y :=
  (YangBaxter.CycleSet.sigma x).injective (by
    rw [sigma_neg_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

/-- In any linear cycle set $X$, $\sigma_x^{-1}(y - z) = \sigma_x^{-1}(y) - \sigma_x^{-1}(z)$. -/
@[simp, grind =]
theorem sigma_symm_sub (x y z : X) :
    (YangBaxter.CycleSet.sigma x).symm (y - z) =
      (YangBaxter.CycleSet.sigma x).symm y - (YangBaxter.CycleSet.sigma x).symm z :=
  (YangBaxter.CycleSet.sigma x).injective (by
    rw [sigma_sub_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

/-- In any linear cycle set $X$,
$\sigma_{x + y}^{-1}(z) = \sigma_x^{-1}(\sigma_{x \cdot y}^{-1}(z))$. -/
theorem sigma_add_symm (x y z : X) :
    (YangBaxter.CycleSet.sigma (x + y)).symm z =
      (YangBaxter.CycleSet.sigma x).symm
        ((YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma x y)).symm z) :=
  (YangBaxter.CycleSet.sigma (x + y)).injective (by
    rw [Equiv.apply_symm_apply, add_sigma, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

/-- In any linear cycle set $X$, $(x \cdot (-x)) \cdot (x \cdot (-x)) = -x$. -/
theorem sigma_neg_self (x : X) :
    YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma x (-x))
      (YangBaxter.CycleSet.sigma x (-x)) = -x := by
  rw [← add_sigma, add_neg_cancel, sigma_zero_left]

/-- In any linear cycle set $X$, $\sigma_{x \cdot (-x)}^{-1}(x) = -(x \cdot (-x))$. -/
theorem sigma_symm_sigma_neg_self (x : X) :
    (YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma x (-x))).symm x =
      -(YangBaxter.CycleSet.sigma x (-x)) := by
  rw [Equiv.symm_apply_eq, sigma_neg_right, sigma_neg_self, neg_neg]

end Identities

/-- Every linear cycle set is non-degenerate: the squaring map $x \mapsto x \cdot x$ has explicit
inverse $y \mapsto (-y) \cdot y$. -/
theorem isNondegenerate (X : Type*) [LinearCycleSet X] :
    YangBaxter.CycleSet.IsNondegenerate X := by
  refine ⟨⟨fun a ↦ YangBaxter.CycleSet.sigma a a, fun b ↦ YangBaxter.CycleSet.sigma (-b) b,
    fun a ↦ ?_, fun b ↦ ?_⟩ |> Equiv.bijective⟩
  · dsimp only
    rw [← sigma_neg_right, ← add_sigma, add_neg_cancel, sigma_zero_left]
  · dsimp only
    rw [← add_sigma, neg_add_cancel, sigma_zero_left]

end LinearCycleSet

end LinearCycleSetClass

section RumpCorrespondence

namespace LinearCycleSet

variable (X : Type*) [LinearCycleSet X]

/-- Rump's left brace associated to a linear cycle set $X$, with multiplication
$x \circ y = x + \sigma_x^{-1}(y)$, identity $1 = 0$, and inverse $x^{-1} = x \cdot (-x)$. -/
@[instance_reducible]
def toLeftBrace : _root_.LeftBrace X where
  toAddCommGroup := inferInstance
  one := 0
  mul x y := x + (YangBaxter.CycleSet.sigma x).symm y
  inv x := YangBaxter.CycleSet.sigma x (-x)
  mul_assoc x y z := by
    change x + (YangBaxter.CycleSet.sigma x).symm y +
        (YangBaxter.CycleSet.sigma (x + (YangBaxter.CycleSet.sigma x).symm y)).symm z =
      x + (YangBaxter.CycleSet.sigma x).symm (y + (YangBaxter.CycleSet.sigma y).symm z)
    rw [sigma_add_symm, Equiv.apply_symm_apply, add_assoc, sigma_symm_add]
  one_mul x := by
    change 0 + (YangBaxter.CycleSet.sigma (0 : X)).symm x = x
    rw [sigma_symm_zero_left, zero_add]
  mul_one x := by
    change x + (YangBaxter.CycleSet.sigma x).symm 0 = x
    rw [sigma_symm_zero_right, add_zero]
  inv_mul_cancel x := by
    change YangBaxter.CycleSet.sigma x (-x) +
      (YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma x (-x))).symm x = 0
    rw [sigma_symm_sigma_neg_self, add_neg_cancel]
  mul_add_add_self x y z := by
    change x + (YangBaxter.CycleSet.sigma x).symm (y + z) + x =
      x + (YangBaxter.CycleSet.sigma x).symm y + (x + (YangBaxter.CycleSet.sigma x).symm z)
    rw [sigma_symm_add]
    abel

variable {X}

/-- Definitional equality for `LinearCycleSet.toLeftBrace`. -/
theorem toLeftBrace_def :
    toLeftBrace X =
      { toAddCommGroup := inferInstance
        one := 0
        mul := fun x y ↦ x + (YangBaxter.CycleSet.sigma x).symm y
        inv := fun x ↦ YangBaxter.CycleSet.sigma x (-x)
        mul_assoc := fun x y z ↦ (toLeftBrace X).mul_assoc x y z
        one_mul := fun x ↦ (toLeftBrace X).one_mul x
        mul_one := fun x ↦ (toLeftBrace X).mul_one x
        inv_mul_cancel := fun x ↦ (toLeftBrace X).inv_mul_cancel x
        mul_add_add_self := fun x y z ↦ (toLeftBrace X).mul_add_add_self x y z } :=
  rfl

/-- Multiplication in `LinearCycleSet.toLeftBrace` $X$ is $x \circ y = x + \sigma_x^{-1}(y)$. -/
@[simp, grind =]
theorem toLeftBrace_mul (x y : X) :
    (let _ := toLeftBrace X; x * y) = x + (YangBaxter.CycleSet.sigma x).symm y :=
  rfl

/-- Multiplicative identity in `LinearCycleSet.toLeftBrace` $X$ is $0$. -/
@[simp, grind =]
theorem toLeftBrace_one :
    (let _ := toLeftBrace X; (1 : X)) = (0 : X) :=
  rfl

/-- Multiplicative inverse in `LinearCycleSet.toLeftBrace` $X$ is $x \cdot (-x)$. -/
@[simp, grind =]
theorem toLeftBrace_inv (x : X) :
    (let _ := toLeftBrace X; x⁻¹) = YangBaxter.CycleSet.sigma x (-x) :=
  rfl

/-- The $\lambda$-action of `LinearCycleSet.toLeftBrace` $X$ satisfies
$\lambda_x(y) = \sigma_x^{-1}(y)$. -/
@[simp, grind =]
theorem toLeftBrace_lambda_apply (x y : X) :
    @_root_.LeftBrace.lambda X (toLeftBrace X) x y = (YangBaxter.CycleSet.sigma x).symm y := by
  rw [@_root_.LeftBrace.lambda_apply X (toLeftBrace X), toLeftBrace_mul, neg_add_cancel_left]

/-- The canonical cycle set of `LinearCycleSet.toLeftBrace` $X$ recovers the original $\sigma$. -/
theorem toLeftBrace_sigma_apply (x y : X) :
    @YangBaxter.CycleSet.sigma X (@_root_.LeftBrace.instCycleSet X (toLeftBrace X)) x y =
      YangBaxter.CycleSet.sigma x y := by
  rw [@_root_.LeftBrace.sigma_apply X (toLeftBrace X), toLeftBrace_inv, toLeftBrace_lambda_apply,
    Equiv.symm_apply_eq, ← add_sigma, add_neg_cancel, sigma_zero_left]

end LinearCycleSet

section LeftBraceToLinear

private lemma leftBrace_eq_of_mul {A : Type*} {b₁ b₂ : _root_.LeftBrace A}
    (hadd : b₁.toAddCommGroup = b₂.toAddCommGroup)
    (hmul : ∀ a b : A, (let _ := b₁; a * b) = (let _ := b₂; a * b)) :
    b₁ = b₂ := by
  have hg : b₁.toGroup = b₂.toGroup := Group.ext (funext fun a ↦ funext fun b ↦ hmul a b)
  cases b₁
  cases b₂
  simp only [] at hadd hg
  cases hadd
  cases hg
  rfl

/-- Linear cycle set associated to a left brace $A$, inheriting `(A, +)` and
`LeftBrace.instCycleSet` ($\sigma_a(b) = \lambda_{a^{-1}}(b)$). -/
@[instance_reducible]
def LeftBrace.toLinearCycleSet (A : Type*) [_root_.LeftBrace A] : LinearCycleSet A where
  toAddCommGroup := inferInstance
  toCycleSet := @_root_.LeftBrace.instCycleSet A _
  sigma_add a b c := by
    rw [_root_.LeftBrace.sigma_apply, _root_.LeftBrace.sigma_apply,
      _root_.LeftBrace.sigma_apply, map_add]
  add_sigma a b c := by
    rw [_root_.LeftBrace.sigma_apply, _root_.LeftBrace.sigma_apply,
      _root_.LeftBrace.sigma_apply, _root_.LeftBrace.sigma_apply,
      ← _root_.LeftBrace.lambda_mul_apply, ← mul_inv_rev,
      ← _root_.LeftBrace.add_eq_mul_lambda_inv]

/-- Definitional equality for `LeftBrace.toLinearCycleSet`. -/
theorem LeftBrace.toLinearCycleSet_def (A : Type*) [_root_.LeftBrace A] :
    (LeftBrace.toLinearCycleSet A).toCycleSet = @_root_.LeftBrace.instCycleSet A _ :=
  rfl

/-- Left multiplication in `LeftBrace.toLinearCycleSet` $A$ is $\lambda_{a^{-1}}(b)$. -/
@[simp, grind =]
theorem LeftBrace.toLinearCycleSet_sigma_apply {A : Type*} [_root_.LeftBrace A] (a b : A) :
    @YangBaxter.CycleSet.sigma A (LeftBrace.toLinearCycleSet A).toCycleSet a b =
      _root_.LeftBrace.lambda a⁻¹ b :=
  rfl

/-- Inverse left multiplication in `LeftBrace.toLinearCycleSet` $A$ is $\lambda_a(b)$. -/
@[simp, grind =]
theorem LeftBrace.toLinearCycleSet_sigma_symm_apply {A : Type*} [_root_.LeftBrace A] (a b : A) :
    (@YangBaxter.CycleSet.sigma A (LeftBrace.toLinearCycleSet A).toCycleSet a).symm b =
      _root_.LeftBrace.lambda a b :=
  rfl

/-- Converting a linear cycle set $X$ to a left brace and back yields the original linear cycle
set. -/
theorem LinearCycleSet.toLeftBrace_toLinearCycleSet_eq (X : Type*) [inst : LinearCycleSet X] :
    @LeftBrace.toLinearCycleSet X (LinearCycleSet.toLeftBrace X) = inst := by
  ext x y
  · rfl
  · exact LinearCycleSet.toLeftBrace_sigma_apply x y

/-- Converting a left brace $A$ to a linear cycle set and back yields the original left brace. -/
theorem LeftBrace.toLinearCycleSet_toLeftBrace_eq (A : Type*) [inst : _root_.LeftBrace A] :
    @LinearCycleSet.toLeftBrace A (@LeftBrace.toLinearCycleSet A inst) = inst := by
  refine leftBrace_eq_of_mul rfl fun a b ↦ ?_
  rw [@LinearCycleSet.toLeftBrace_mul A (@LeftBrace.toLinearCycleSet A inst),
    LeftBrace.toLinearCycleSet_sigma_symm_apply, ← _root_.LeftBrace.mul_eq_add_lambda]

end LeftBraceToLinear

end RumpCorrespondence

section TrivialAndZMod4

namespace LinearCycleSet

variable (X : Type*) [LinearCycleSet X]

/-- A linear cycle set $X$ is **trivial** if $x \cdot y = y$ for all $x, y \in X$. -/
def IsTrivial : Prop := ∀ x y : X, YangBaxter.CycleSet.sigma x y = y

/-- Definitional equality for `LinearCycleSet.IsTrivial`. -/
theorem isTrivial_def : IsTrivial X = (∀ x y : X, YangBaxter.CycleSet.sigma x y = y) := rfl

variable {X} in
/-- Unfolding characterization of `LinearCycleSet.IsTrivial`. -/
@[simp, grind =]
theorem isTrivial_iff : IsTrivial X ↔ ∀ x y : X, YangBaxter.CycleSet.sigma x y = y := Iff.rfl

end LinearCycleSet

/-- Type wrapper equipping an additive commutative group $G$ with the **trivial linear cycle
set** structure $x \cdot y = y$. -/
structure TrivialLinearCycleSet (G : Type*) where
  /-- Wrap an element of $G$ into `TrivialLinearCycleSet` $G$. -/
  ofAdd ::
  /-- Extract the underlying element of $G$ from `TrivialLinearCycleSet` $G$. -/
  toAdd : G

namespace TrivialLinearCycleSet

variable {G : Type*}

/-- Extensionality for `TrivialLinearCycleSet` $G$. -/
@[ext]
theorem ext {x y : TrivialLinearCycleSet G} (h : x.toAdd = y.toAdd) : x = y := by
  cases x
  cases y
  cases h
  rfl

variable (G) in
/-- Equivalence between `TrivialLinearCycleSet` $G$ and the underlying type $G$. -/
def equiv : TrivialLinearCycleSet G ≃ G := ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (G) in
/-- Definitional equality for `TrivialLinearCycleSet.equiv`. -/
theorem equiv_def : equiv G = ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `TrivialLinearCycleSet.equiv`. -/
@[simp, grind =]
theorem equiv_apply (x : TrivialLinearCycleSet G) : equiv G x = x.toAdd := rfl

/-- Evaluation of the inverse of `TrivialLinearCycleSet.equiv`. -/
@[simp, grind =]
theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofAdd g := rfl

/-- Additive commutative group structure on `TrivialLinearCycleSet` $G$ inherited from $G$. -/
instance instAddCommGroup [AddCommGroup G] : AddCommGroup (TrivialLinearCycleSet G) where
  zero := ofAdd 0
  add x y := ofAdd (x.toAdd + y.toAdd)
  neg x := ofAdd (-x.toAdd)
  sub x y := ofAdd (x.toAdd - y.toAdd)
  nsmul n x := ofAdd (n • x.toAdd)
  zsmul n x := ofAdd (n • x.toAdd)
  add_assoc x y z := ext (add_assoc x.toAdd y.toAdd z.toAdd)
  zero_add x := ext (zero_add x.toAdd)
  add_zero x := ext (add_zero x.toAdd)
  neg_add_cancel x := ext (neg_add_cancel x.toAdd)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toAdd y.toAdd)
  nsmul_zero x := ext (zero_nsmul x.toAdd)
  nsmul_succ n x := ext (succ_nsmul x.toAdd n)
  zsmul_zero' x := ext (zero_zsmul x.toAdd)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toAdd)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toAdd)
  add_comm x y := ext (add_comm x.toAdd y.toAdd)

/-- Underlying value of $0$ in `TrivialLinearCycleSet` $G$. -/
@[simp, grind =]
theorem toAdd_zero [AddCommGroup G] : (0 : TrivialLinearCycleSet G).toAdd = 0 := rfl

/-- Underlying value of a sum in `TrivialLinearCycleSet` $G$. -/
@[simp, grind =]
theorem toAdd_add [AddCommGroup G] (x y : TrivialLinearCycleSet G) :
    (x + y).toAdd = x.toAdd + y.toAdd := rfl

/-- Underlying value of a negation in `TrivialLinearCycleSet` $G$. -/
@[simp, grind =]
theorem toAdd_neg [AddCommGroup G] (x : TrivialLinearCycleSet G) : (-x).toAdd = -x.toAdd := rfl

/-- Underlying value of a difference in `TrivialLinearCycleSet` $G$. -/
@[simp, grind =]
theorem toAdd_sub [AddCommGroup G] (x y : TrivialLinearCycleSet G) :
    (x - y).toAdd = x.toAdd - y.toAdd := rfl

variable (G) in
/-- Additive group isomorphism `TrivialLinearCycleSet` $G \simeq_+ G$. -/
def addEquiv [AddCommGroup G] : TrivialLinearCycleSet G ≃+ G where
  toEquiv := equiv G
  map_add' _ _ := rfl

@[simp, grind =]
theorem addEquiv_apply [AddCommGroup G] (x : TrivialLinearCycleSet G) :
    addEquiv G x = x.toAdd := rfl

@[simp, grind =]
theorem addEquiv_symm_apply [AddCommGroup G] (g : G) :
    (addEquiv G).symm g = ofAdd g := rfl

/-- Trivial linear cycle set structure on `TrivialLinearCycleSet` $G$ with $x \cdot y = y$. -/
instance instLinearCycleSet [AddCommGroup G] : LinearCycleSet (TrivialLinearCycleSet G) where
  sigma _ := 1
  cycle_eq _ _ _ := rfl
  sigma_add _ _ _ := rfl
  add_sigma _ _ _ := rfl

/-- Left multiplication in `TrivialLinearCycleSet` $G$ is the identity. -/
@[simp, grind =]
theorem sigma_apply [AddCommGroup G] (x y : TrivialLinearCycleSet G) :
    YangBaxter.CycleSet.sigma x y = y := rfl

/-- For every abelian group $G$, `TrivialLinearCycleSet` $G$ is trivial. -/
theorem isTrivial [AddCommGroup G] : LinearCycleSet.IsTrivial (TrivialLinearCycleSet G) :=
  fun _ _ ↦ rfl

instance instNontrivial [Nontrivial G] : Nontrivial (TrivialLinearCycleSet G) :=
  (equiv G).symm.injective.nontrivial

instance instFintype [Fintype G] : Fintype (TrivialLinearCycleSet G) :=
  Fintype.ofEquiv G (equiv G).symm

instance instFinite [Finite G] : Finite (TrivialLinearCycleSet G) :=
  Finite.of_equiv G (equiv G).symm

end TrivialLinearCycleSet

/-- Concrete four-element nontrivial linear cycle set on `ZMod 4` with
$\sigma_a(b) = (1 + 2a)b \pmod 4$. -/
structure ZMod4LinearCycleSet where
  /-- Construct an element of `ZMod4LinearCycleSet` from `ZMod 4`. -/
  mk ::
  /-- Underlying residue in `ZMod 4`. -/
  val : ZMod 4
  deriving DecidableEq

namespace ZMod4LinearCycleSet

/-- Extensionality for `ZMod4LinearCycleSet`. -/
@[ext]
theorem ext {x y : ZMod4LinearCycleSet} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Equivalence between `ZMod4LinearCycleSet` and `ZMod 4`. -/
def equiv : ZMod4LinearCycleSet ≃ ZMod 4 := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional equality for `ZMod4LinearCycleSet.equiv`. -/
theorem equiv_def : equiv = ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equiv_apply (x : ZMod4LinearCycleSet) : equiv x = x.val := rfl

@[simp, grind =]
theorem equiv_symm_apply (z : ZMod 4) : equiv.symm z = mk z := rfl

instance instFintype : Fintype ZMod4LinearCycleSet := Fintype.ofEquiv (ZMod 4) equiv.symm

instance instNontrivial : Nontrivial ZMod4LinearCycleSet := ⟨⟨mk 0, mk 1, by decide⟩⟩

instance instAddCommGroup : AddCommGroup ZMod4LinearCycleSet where
  zero := mk 0
  add x y := mk (x.val + y.val)
  neg x := mk (-x.val)
  sub x y := mk (x.val - y.val)
  nsmul n x := mk (n • x.val)
  zsmul n x := mk (n • x.val)
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add_cancel := by decide
  sub_eq_add_neg := by decide
  nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ n x := ext (succ_nsmul x.val n)
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  add_comm := by decide

/-- Nontrivial linear cycle set structure on `ZMod4LinearCycleSet` with
$\sigma_a(b) = (1 + 2a)b \pmod 4$. -/
instance instLinearCycleSet : LinearCycleSet ZMod4LinearCycleSet where
  sigma a :=
    { toFun := fun b ↦ mk ((1 + 2 * a.val) * b.val)
      invFun := fun b ↦ mk ((1 + 2 * a.val) * b.val)
      left_inv := by revert a; decide
      right_inv := by revert a; decide }
  cycle_eq := by decide
  sigma_add := by decide
  add_sigma := by decide

@[simp, grind =]
theorem val_zero : (0 : ZMod4LinearCycleSet).val = 0 := rfl

@[simp, grind =]
theorem val_add (a b : ZMod4LinearCycleSet) : (a + b).val = a.val + b.val := rfl

@[simp, grind =]
theorem val_neg (a : ZMod4LinearCycleSet) : (-a).val = -a.val := rfl

@[simp, grind =]
theorem val_sub (a b : ZMod4LinearCycleSet) : (a - b).val = a.val - b.val := rfl

@[simp, grind =]
theorem val_sigma (a b : ZMod4LinearCycleSet) :
    (YangBaxter.CycleSet.sigma a b).val = (1 + 2 * a.val) * b.val := rfl

/-- `ZMod4LinearCycleSet` is not trivial since $\sigma_1(1) = 3 \ne 1$. -/
theorem not_isTrivial : ¬ LinearCycleSet.IsTrivial ZMod4LinearCycleSet := by
  intro h
  have h1 := h (mk 1) (mk 1)
  revert h1
  decide

end ZMod4LinearCycleSet

/-- Positive witness of a nontrivial linear cycle set satisfying `LinearCycleSet.IsTrivial`. -/
theorem LinearCycleSet.exists_nontrivial_isTrivial :
    ∃ (X : Type) (inst : LinearCycleSet X), Nontrivial X ∧ @LinearCycleSet.IsTrivial X inst :=
  ⟨TrivialLinearCycleSet ℤ, inferInstance, inferInstance, TrivialLinearCycleSet.isTrivial⟩

/-- Negative witness of a nontrivial linear cycle set not satisfying `LinearCycleSet.IsTrivial`. -/
theorem LinearCycleSet.exists_nontrivial_not_isTrivial :
    ∃ (X : Type) (inst : LinearCycleSet X), Nontrivial X ∧ ¬ @LinearCycleSet.IsTrivial X inst :=
  ⟨ZMod4LinearCycleSet, inferInstance, inferInstance, ZMod4LinearCycleSet.not_isTrivial⟩

end TrivialAndZMod4

section MorphismsAndAutomorphisms

/-- A morphism of linear cycle sets $X \to Y$ is a map preserving both $+$ and $\sigma$. -/
structure LinearCycleSetHom (X Y : Type*) [LinearCycleSet X] [LinearCycleSet Y]
    extends X →+ Y, YangBaxter.CycleSetHom X Y

/-- Reinterpret a `LinearCycleSetHom` as an `AddMonoidHom`. -/
add_decl_doc LinearCycleSetHom.toAddMonoidHom

/-- Reinterpret a `LinearCycleSetHom` as a `YangBaxter.CycleSetHom`. -/
add_decl_doc LinearCycleSetHom.toCycleSetHom

namespace LinearCycleSetHom

variable {X Y Z W : Type*} [LinearCycleSet X] [LinearCycleSet Y] [LinearCycleSet Z]
  [LinearCycleSet W]

instance instFunLike : FunLike (LinearCycleSetHom X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

instance instAddMonoidHomClass : AddMonoidHomClass (LinearCycleSetHom X Y) X Y where
  map_add f := f.map_add'
  map_zero f := f.map_zero'

/-- Extensionality for linear cycle set morphisms. -/
@[ext]
theorem ext {f₁ f₂ : LinearCycleSetHom X Y} (h : ∀ x : X, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

@[simp, grind =]
theorem toAddMonoidHom_apply (f : LinearCycleSetHom X Y) (x : X) : f.toAddMonoidHom x = f x := rfl

@[simp, grind =]
theorem toCycleSetHom_apply (f : LinearCycleSetHom X Y) (x : X) : f.toCycleSetHom x = f x := rfl

@[simp, grind =]
theorem map_sigma (f : LinearCycleSetHom X Y) (x y : X) :
    f (YangBaxter.CycleSet.sigma x y) = YangBaxter.CycleSet.sigma (f x) (f y) := f.map_sigma' x y

@[simp, grind =]
theorem map_sigma_symm (f : LinearCycleSetHom X Y) (x y : X) :
    f ((YangBaxter.CycleSet.sigma x).symm y) = (YangBaxter.CycleSet.sigma (f x)).symm (f y) :=
  f.toCycleSetHom.map_sigma_symm x y

/-- The kernel $\varphi^{-1}(0)$ of a linear cycle set morphism as an additive subgroup of $X$. -/
def ker (f : LinearCycleSetHom X Y) : AddSubgroup X := f.toAddMonoidHom.ker

/-- Definitional equality for `LinearCycleSetHom.ker`. -/
theorem ker_def (f : LinearCycleSetHom X Y) : f.ker = f.toAddMonoidHom.ker := rfl

@[simp, grind =]
theorem mem_ker (f : LinearCycleSetHom X Y) (x : X) : x ∈ f.ker ↔ f x = 0 := Iff.rfl

variable (X) in
/-- Identity morphism of a linear cycle set $X$. -/
def id : LinearCycleSetHom X X where
  toAddMonoidHom := AddMonoidHom.id X
  map_sigma' _ _ := rfl

variable (X) in
/-- Definitional equality for `LinearCycleSetHom.id`. -/
theorem id_def : (LinearCycleSetHom.id X : X → X) = _root_.id := rfl

@[simp, grind =]
theorem id_apply (x : X) : LinearCycleSetHom.id X x = x := rfl

/-- Composition of linear cycle set morphisms. -/
def comp (g : LinearCycleSetHom Y Z) (f : LinearCycleSetHom X Y) : LinearCycleSetHom X Z where
  toAddMonoidHom := g.toAddMonoidHom.comp f.toAddMonoidHom
  map_sigma' x y := by
    change g (f (YangBaxter.CycleSet.sigma x y)) = YangBaxter.CycleSet.sigma (g (f x)) (g (f y))
    rw [map_sigma, map_sigma]

/-- Definitional equality for `LinearCycleSetHom.comp`. -/
theorem comp_def (g : LinearCycleSetHom Y Z) (f : LinearCycleSetHom X Y) :
    (g.comp f : X → Z) = g ∘ f := rfl

@[simp, grind =]
theorem comp_apply (g : LinearCycleSetHom Y Z) (f : LinearCycleSetHom X Y) (x : X) :
    (g.comp f) x = g (f x) := rfl

@[simp, grind =]
theorem comp_id (f : LinearCycleSetHom X Y) : f.comp (LinearCycleSetHom.id X) = f :=
  ext fun _ ↦ rfl

@[simp, grind =]
theorem id_comp (f : LinearCycleSetHom X Y) : (LinearCycleSetHom.id Y).comp f = f :=
  ext fun _ ↦ rfl

theorem comp_assoc (h : LinearCycleSetHom Z W) (g : LinearCycleSetHom Y Z)
    (f : LinearCycleSetHom X Y) : h.comp (g.comp f) = (h.comp g).comp f :=
  ext fun _ ↦ rfl

end LinearCycleSetHom

/-- An isomorphism of linear cycle sets $X \simeq Y$ is a bijection preserving $+$ and $\sigma$. -/
structure LinearCycleSetEquiv (X Y : Type*) [LinearCycleSet X] [LinearCycleSet Y]
    extends X ≃+ Y, YangBaxter.CycleSetEquiv X Y

/-- Reinterpret a `LinearCycleSetEquiv` as an `AddEquiv`. -/
add_decl_doc LinearCycleSetEquiv.toAddEquiv

/-- Reinterpret a `LinearCycleSetEquiv` as a `YangBaxter.CycleSetEquiv`. -/
add_decl_doc LinearCycleSetEquiv.toCycleSetEquiv

namespace LinearCycleSetEquiv

variable {X Y Z : Type*} [LinearCycleSet X] [LinearCycleSet Y] [LinearCycleSet Z]

instance instEquivLike : EquivLike (LinearCycleSetEquiv X Y) X Y where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr
    exact AddEquiv.ext (congr_fun h₁)

instance instAddEquivClass : AddEquivClass (LinearCycleSetEquiv X Y) X Y where
  map_add e := e.map_add'

/-- Extensionality for linear cycle set isomorphisms. -/
@[ext]
theorem ext {e₁ e₂ : LinearCycleSetEquiv X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem toAddEquiv_apply (e : LinearCycleSetEquiv X Y) (x : X) : e.toAddEquiv x = e x := rfl

theorem toAddEquiv_symm_apply (e : LinearCycleSetEquiv X Y) (y : Y) :
    e.toAddEquiv.symm y = e.invFun y := rfl

@[simp, grind =]
theorem toCycleSetEquiv_apply (e : LinearCycleSetEquiv X Y) (x : X) :
    e.toCycleSetEquiv x = e x := rfl

theorem toCycleSetEquiv_symm_apply (e : LinearCycleSetEquiv X Y) (y : Y) :
    e.toCycleSetEquiv.symm y = e.invFun y := rfl

/-- Underlying `LinearCycleSetHom` of a linear cycle set isomorphism. -/
def toLinearCycleSetHom (e : LinearCycleSetEquiv X Y) : LinearCycleSetHom X Y where
  toAddMonoidHom := e.toAddEquiv.toAddMonoidHom
  map_sigma' := e.map_sigma'

/-- Definitional equality for `LinearCycleSetEquiv.toLinearCycleSetHom`. -/
theorem toLinearCycleSetHom_def (e : LinearCycleSetEquiv X Y) :
    (e.toLinearCycleSetHom : X → Y) = e := rfl

@[simp, grind =]
theorem toLinearCycleSetHom_apply (e : LinearCycleSetEquiv X Y) (x : X) :
    e.toLinearCycleSetHom x = e x := rfl

@[simp, grind =]
theorem map_sigma (e : LinearCycleSetEquiv X Y) (x y : X) :
    e (YangBaxter.CycleSet.sigma x y) = YangBaxter.CycleSet.sigma (e x) (e y) := e.map_sigma' x y

@[simp, grind =]
theorem map_sigma_symm (e : LinearCycleSetEquiv X Y) (x y : X) :
    e ((YangBaxter.CycleSet.sigma x).symm y) = (YangBaxter.CycleSet.sigma (e x)).symm (e y) :=
  e.toCycleSetEquiv.map_sigma_symm x y

variable (X) in
/-- Identity isomorphism of a linear cycle set $X$. -/
def refl : LinearCycleSetEquiv X X where
  toAddEquiv := AddEquiv.refl X
  map_sigma' _ _ := rfl

variable (X) in
/-- Definitional equality for `LinearCycleSetEquiv.refl`. -/
theorem refl_def : (LinearCycleSetEquiv.refl X).toAddEquiv = AddEquiv.refl X := rfl

@[simp, grind =]
theorem refl_apply (x : X) : LinearCycleSetEquiv.refl X x = x := rfl

/-- Inverse of a linear cycle set isomorphism $e : X \simeq Y$. -/
def symm (e : LinearCycleSetEquiv X Y) : LinearCycleSetEquiv Y X where
  toAddEquiv := e.toAddEquiv.symm
  map_sigma' := e.toCycleSetEquiv.symm.map_sigma'

/-- Definitional equality for `LinearCycleSetEquiv.symm`. -/
theorem symm_def (e : LinearCycleSetEquiv X Y) : e.symm.toAddEquiv = e.toAddEquiv.symm := rfl

@[simp, grind =]
theorem refl_symm : (LinearCycleSetEquiv.refl X).symm = LinearCycleSetEquiv.refl X := rfl

@[simp, grind =]
theorem apply_symm_apply (e : LinearCycleSetEquiv X Y) (y : Y) : e (e.symm y) = y :=
  e.toAddEquiv.apply_symm_apply y

@[simp, grind =]
theorem symm_apply_apply (e : LinearCycleSetEquiv X Y) (x : X) : e.symm (e x) = x :=
  e.toAddEquiv.symm_apply_apply x

@[simp, grind =]
theorem symm_symm (e : LinearCycleSetEquiv X Y) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Composition of linear cycle set isomorphisms $e_1 : X \simeq Y$ and $e_2 : Y \simeq Z$. -/
def trans (e₁ : LinearCycleSetEquiv X Y) (e₂ : LinearCycleSetEquiv Y Z) :
    LinearCycleSetEquiv X Z where
  toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
  map_sigma' := (e₁.toCycleSetEquiv.trans e₂.toCycleSetEquiv).map_sigma'

/-- Definitional equality for `LinearCycleSetEquiv.trans`. -/
theorem trans_def (e₁ : LinearCycleSetEquiv X Y) (e₂ : LinearCycleSetEquiv Y Z) :
    (e₁.trans e₂).toAddEquiv = e₁.toAddEquiv.trans e₂.toAddEquiv := rfl

@[simp, grind =]
theorem trans_apply (e₁ : LinearCycleSetEquiv X Y) (e₂ : LinearCycleSetEquiv Y Z) (x : X) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp, grind =]
theorem trans_symm_apply (e₁ : LinearCycleSetEquiv X Y) (e₂ : LinearCycleSetEquiv Y Z) (z : Z) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

@[simp, grind =]
theorem self_trans_symm (e : LinearCycleSetEquiv X Y) :
    e.trans e.symm = LinearCycleSetEquiv.refl X :=
  ext fun x ↦ e.symm_apply_apply x

@[simp, grind =]
theorem symm_trans_self (e : LinearCycleSetEquiv X Y) :
    e.symm.trans e = LinearCycleSetEquiv.refl Y :=
  ext fun y ↦ e.apply_symm_apply y

end LinearCycleSetEquiv

/-- The automorphism group $\mathrm{Aut}(X)$ of a linear cycle set $X$. -/
abbrev Aut (X : Type*) [LinearCycleSet X] := LinearCycleSetEquiv X X

namespace Aut

variable {X : Type*} [LinearCycleSet X]

instance instGroupAut : Group (Aut X) where
  mul e₁ e₂ := e₂.trans e₁
  one := LinearCycleSetEquiv.refl X
  inv := LinearCycleSetEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := LinearCycleSetEquiv.self_trans_symm

theorem mul_def (e₁ e₂ : Aut X) : e₁ * e₂ = e₂.trans e₁ := rfl

theorem one_def : (1 : Aut X) = LinearCycleSetEquiv.refl X := rfl

theorem inv_def (e : Aut X) : e⁻¹ = e.symm := rfl

@[simp, grind =]
theorem mul_apply (e₁ e₂ : Aut X) (x : X) : (e₁ * e₂) x = e₁ (e₂ x) := rfl

@[simp, grind =]
theorem one_apply (x : X) : (1 : Aut X) x = x := rfl

@[simp, grind =]
theorem inv_apply (e : Aut X) (x : X) : e⁻¹ x = e.symm x := rfl

variable (X) in
/-- Forgetful group homomorphism $\mathrm{Aut}(X) \to \mathrm{Aut}(X, +)$ into additive group
automorphisms. -/
def toAddAutHom : Aut X →* Multiplicative (AddAut X) where
  toFun e := Multiplicative.ofAdd e.toAddEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional equality for `Aut.toAddAutHom`. -/
theorem toAddAutHom_def (e : Aut X) :
    toAddAutHom X e = Multiplicative.ofAdd e.toAddEquiv := rfl

@[simp, grind =]
theorem toAddAutHom_apply (e : Aut X) (x : X) : (toAddAutHom X e).toAdd x = e x := rfl

/-- The forgetful homomorphism `Aut.toAddAutHom` is injective. -/
theorem toAddAutHom_injective : Function.Injective (toAddAutHom X) := by
  intro e₁ e₂ h
  have hadd : e₁.toAddEquiv = e₂.toAddEquiv := Multiplicative.ofAdd.injective h
  exact LinearCycleSetEquiv.ext fun x ↦ congrArg (fun f : AddAut X ↦ f x) hadd

instance instMulAction : MulAction (Aut X) X where
  smul e x := e x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp, grind =]
theorem smul_def (e : Aut X) (x : X) : e • x = e x := rfl

end Aut

end MorphismsAndAutomorphisms

section CentralExtensions

/-- A subset $S$ of a linear cycle set $X$ is **central** if $x \cdot s = s$ and $s \cdot x = x$
for all $x \in X$ and $s \in S$. -/
def IsCentralSubset (X : Type*) [LinearCycleSet X] (S : Set X) : Prop :=
  ∀ x : X, ∀ x' ∈ S, YangBaxter.CycleSet.sigma x x' = x' ∧ YangBaxter.CycleSet.sigma x' x = x

/-- Definitional equality for `IsCentralSubset`. -/
theorem isCentralSubset_def (X : Type*) [LinearCycleSet X] (S : Set X) :
    IsCentralSubset X S =
      (∀ x : X, ∀ x' ∈ S,
        YangBaxter.CycleSet.sigma x x' = x' ∧ YangBaxter.CycleSet.sigma x' x = x) :=
  rfl

@[simp, grind =]
theorem isCentralSubset_iff {X : Type*} [LinearCycleSet X] (S : Set X) :
    IsCentralSubset X S ↔
      ∀ x : X, ∀ x' ∈ S,
        YangBaxter.CycleSet.sigma x x' = x' ∧ YangBaxter.CycleSet.sigma x' x = x :=
  Iff.rfl

/-- Elements of a central subset are fixed by inverse left translations $\sigma_x^{-1}$ and induce
trivial inverse left translations $\sigma_{x'}^{-1}$. -/
theorem IsCentralSubset.sigma_symm {X : Type*} [LinearCycleSet X] {S : Set X}
    (hS : IsCentralSubset X S) {x x' : X} (hx' : x' ∈ S) :
    (YangBaxter.CycleSet.sigma x).symm x' = x' ∧
      (YangBaxter.CycleSet.sigma x').symm x = x :=
  ⟨(YangBaxter.CycleSet.sigma x).symm_apply_eq.mpr (hS x x' hx').1.symm,
    (YangBaxter.CycleSet.sigma x').symm_apply_eq.mpr (hS x x' hx').2.symm⟩

/-- A **central extension** of a linear cycle set $X$ by an abelian group $A$ is a short exact
sequence $0 \to A \xrightarrow{i} E \xrightarrow{\pi} X \to 0$ of linear cycle sets (where $A$ has
the trivial structure) such that $i(A)$ is central in $E$. -/
structure CentralExtension (X A E : Type*) [LinearCycleSet X] [AddCommGroup A]
    [LinearCycleSet E] where
  /-- Inclusion morphism $i : A \to E$ from the trivial linear cycle set on $A$. -/
  inl : LinearCycleSetHom (TrivialLinearCycleSet A) E
  /-- Projection morphism $\pi : E \to X$. -/
  rightHom : LinearCycleSetHom E X
  /-- The inclusion $i$ is injective. -/
  inl_injective : Function.Injective inl
  /-- Exactness in the middle: $\mathrm{im}(i) = \ker(\pi)$. -/
  range_inl_eq_ker_rightHom : inl.toAddMonoidHom.range = rightHom.toAddMonoidHom.ker
  /-- The projection $\pi$ is surjective. -/
  rightHom_surjective : Function.Surjective rightHom
  /-- The image $i(A)$ is central in $E$. -/
  inl_central : IsCentralSubset E (Set.range inl)

namespace CentralExtension

section Basic

variable {X A E : Type*} [LinearCycleSet X] [AddCommGroup A] [LinearCycleSet E]
  (S : CentralExtension X A E)

@[simp, grind =]
theorem rightHom_inl (a : TrivialLinearCycleSet A) : S.rightHom (S.inl a) = 0 := by
  change S.rightHom.toAddMonoidHom (S.inl.toAddMonoidHom a) = 0
  rw [← AddMonoidHom.mem_ker, ← S.range_inl_eq_ker_rightHom]
  exact ⟨a, rfl⟩

theorem mem_range_inl_iff_rightHom_eq_zero (e : E) :
    e ∈ Set.range S.inl ↔ S.rightHom e = 0 := by
  change e ∈ S.inl.toAddMonoidHom.range ↔ e ∈ S.rightHom.toAddMonoidHom.ker
  rw [S.range_inl_eq_ker_rightHom]

@[simp, grind =]
theorem sigma_inl_right (e : E) (a : TrivialLinearCycleSet A) :
    YangBaxter.CycleSet.sigma e (S.inl a) = S.inl a :=
  (S.inl_central e (S.inl a) ⟨a, rfl⟩).1

@[simp, grind =]
theorem sigma_inl_left (a : TrivialLinearCycleSet A) (e : E) :
    YangBaxter.CycleSet.sigma (S.inl a) e = e :=
  (S.inl_central e (S.inl a) ⟨a, rfl⟩).2

@[simp, grind =]
theorem sigma_symm_inl_right (e : E) (a : TrivialLinearCycleSet A) :
    (YangBaxter.CycleSet.sigma e).symm (S.inl a) = S.inl a :=
  (S.inl_central.sigma_symm ⟨a, rfl⟩).1

@[simp, grind =]
theorem sigma_symm_inl_left (a : TrivialLinearCycleSet A) (e : E) :
    (YangBaxter.CycleSet.sigma (S.inl a)).symm e = e :=
  (S.inl_central.sigma_symm ⟨a, rfl⟩).2

/-- Underlying extension of abelian groups $0 \to A \to E \to X \to 0$. -/
def toAddGroupExtension : AddGroupExtension A E X where
  inl := S.inl.toAddMonoidHom.comp (TrivialLinearCycleSet.addEquiv A).symm.toAddMonoidHom
  rightHom := S.rightHom.toAddMonoidHom
  inl_injective := S.inl_injective.comp (TrivialLinearCycleSet.addEquiv A).symm.injective
  range_inl_eq_ker_rightHom := by
    ext x
    rw [← S.range_inl_eq_ker_rightHom, AddMonoidHom.mem_range, AddMonoidHom.mem_range]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨(TrivialLinearCycleSet.addEquiv A).symm a, ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨TrivialLinearCycleSet.addEquiv A a, by simpa using ha⟩⟩
  rightHom_surjective := S.rightHom_surjective

@[simp, grind =]
theorem toAddGroupExtension_inl_apply (a : A) :
    S.toAddGroupExtension.inl a = S.inl (TrivialLinearCycleSet.ofAdd a) := rfl

@[simp, grind =]
theorem toAddGroupExtension_rightHom_apply (e : E) :
    S.toAddGroupExtension.rightHom e = S.rightHom e := rfl

end Basic

/-- Equivalence between two central extensions of $X$ by $A$ commuting with the inclusions and
projections. -/
structure Equiv {X A E : Type*} [LinearCycleSet X] [AddCommGroup A] [LinearCycleSet E]
    (S : CentralExtension X A E) {E' : Type*} [LinearCycleSet E']
    (S' : CentralExtension X A E') extends LinearCycleSetEquiv E E' where
  /-- Commutativity with the inclusions $i$ and $i'$. -/
  inl_comm : ∀ a : TrivialLinearCycleSet A, toLinearCycleSetEquiv (S.inl a) = S'.inl a
  /-- Commutativity with the projections $\pi$ and $\pi'$. -/
  rightHom_comm : ∀ e : E, S'.rightHom (toLinearCycleSetEquiv e) = S.rightHom e

namespace Equiv

variable {X A E E' E'' : Type*} [LinearCycleSet X] [AddCommGroup A] [LinearCycleSet E]
  [LinearCycleSet E'] [LinearCycleSet E''] {S : CentralExtension X A E}
  {S' : CentralExtension X A E'} {S'' : CentralExtension X A E''}

instance instEquivLike : EquivLike (S.Equiv S') E E' where
  coe e := e.toLinearCycleSetEquiv
  inv e := e.toLinearCycleSetEquiv.symm
  left_inv e := e.toLinearCycleSetEquiv.left_inv
  right_inv e := e.toLinearCycleSetEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁
    cases e₂
    congr
    exact DFunLike.coe_injective h

instance instAddEquivClass : AddEquivClass (S.Equiv S') E E' where
  map_add e := map_add e.toLinearCycleSetEquiv

/-- Extensionality for equivalences of central extensions. -/
@[ext]
theorem ext {e₁ e₂ : S.Equiv S'} (h : ∀ x : E, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem map_inl (e : S.Equiv S') (a : TrivialLinearCycleSet A) : e (S.inl a) = S'.inl a :=
  e.inl_comm a

@[simp, grind =]
theorem rightHom_map (e : S.Equiv S') (x : E) : S'.rightHom (e x) = S.rightHom x :=
  e.rightHom_comm x

variable (S) in
/-- Reflexivity of central extension equivalence. -/
def refl : S.Equiv S where
  toLinearCycleSetEquiv := LinearCycleSetEquiv.refl E
  inl_comm _ := rfl
  rightHom_comm _ := rfl

/-- Symmetry of central extension equivalence. -/
def symm (e : S.Equiv S') : S'.Equiv S where
  toLinearCycleSetEquiv := e.toLinearCycleSetEquiv.symm
  inl_comm a := (e.toLinearCycleSetEquiv.symm_apply_eq).mpr (e.inl_comm a).symm
  rightHom_comm y := by
    conv_rhs => rw [← e.toLinearCycleSetEquiv.apply_symm_apply y, e.rightHom_comm]

/-- Transitivity of central extension equivalence. -/
def trans (e₁ : S.Equiv S') (e₂ : S'.Equiv S'') : S.Equiv S'' where
  toLinearCycleSetEquiv := e₁.toLinearCycleSetEquiv.trans e₂.toLinearCycleSetEquiv
  inl_comm a := by simp only [LinearCycleSetEquiv.trans_apply, e₁.inl_comm, e₂.inl_comm]
  rightHom_comm x := by
    simp only [LinearCycleSetEquiv.trans_apply, e₂.rightHom_comm, e₁.rightHom_comm]

/-- Induced equivalence on underlying additive group extensions. -/
def toAddGroupExtensionEquiv (e : S.Equiv S') :
    S.toAddGroupExtension.Equiv S'.toAddGroupExtension where
  toAddEquiv := e.toLinearCycleSetEquiv.toAddEquiv
  inl_comm := funext fun a ↦ e.inl_comm (TrivialLinearCycleSet.ofAdd a)
  rightHom_comm := funext fun x ↦ e.rightHom_comm x

end Equiv

end CentralExtension

universe u v

/-- A bundled central extension of $X$ by $A$ with middle linear cycle set $E$ in
`Type (max u v)`. -/
structure BundledCentralExtension (X : Type u) (A : Type v)
    [LinearCycleSet X] [AddCommGroup A] where
  /-- The extension carrier type. -/
  E : Type (max u v)
  /-- The linear cycle set structure on `E`. -/
  instLinearCycleSet : LinearCycleSet E
  /-- The central extension structure $0 \to A \to E \to X \to 0$. -/
  ext : @CentralExtension X A E _ _ instLinearCycleSet

attribute [local instance] BundledCentralExtension.instLinearCycleSet

/-- Setoid of equivalence of bundled central extensions of $X$ by $A$. -/
def EquivSetoid (X : Type u) (A : Type v) [LinearCycleSet X] [AddCommGroup A] :
    Setoid (BundledCentralExtension X A) where
  r b₁ b₂ := Nonempty (b₁.ext.Equiv b₂.ext)
  iseqv :=
    { refl := fun b ↦ ⟨CentralExtension.Equiv.refl b.ext⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- The set $\mathrm{Ext}(X, A)$ of equivalence classes of central extensions of $X$ by $A$. -/
def Ext (X : Type u) (A : Type v) [LinearCycleSet X] [AddCommGroup A] : Type (max u v + 1) :=
  Quotient (EquivSetoid X A)

/-- Non-degenerate, non-trivial central extension
$0 \to \mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}/4\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z} \to 0$
with middle linear cycle set `ZMod4LinearCycleSet`. -/
def zmod4CentralExtension :
    CentralExtension (TrivialLinearCycleSet (ZMod 2)) (ZMod 2) ZMod4LinearCycleSet where
  inl :=
    { toFun := fun a ↦ ZMod4LinearCycleSet.mk (2 * a.toAdd.val)
      map_zero' := rfl
      map_add' := by intro ⟨a⟩ ⟨b⟩; ext; revert a b; decide
      map_sigma' := by intro ⟨a⟩ ⟨b⟩; ext; revert a b; decide }
  rightHom :=
    { toFun := fun e ↦ TrivialLinearCycleSet.ofAdd (ZMod.cast e.val)
      map_zero' := rfl
      map_add' := by intro x y; ext; revert x y; decide
      map_sigma' := by intro x y; ext; revert x y; decide }
  inl_injective := by
    intro ⟨a⟩ ⟨b⟩ h
    congr 1
    have h' : (2 * a.val : ZMod 4) = 2 * b.val := congrArg ZMod4LinearCycleSet.val h
    revert a b h'
    decide
  range_inl_eq_ker_rightHom := by
    ext x
    change (∃ a : TrivialLinearCycleSet (ZMod 2),
        ZMod4LinearCycleSet.mk (2 * a.toAdd.val) = x) ↔
      TrivialLinearCycleSet.ofAdd (ZMod.cast x.val : ZMod 2) = 0
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨a⟩, rfl⟩
      ext
      revert a
      decide
    · intro hx
      have hx' : (ZMod.cast x.val : ZMod 2) = 0 := congrArg TrivialLinearCycleSet.toAdd hx
      have hex : ∃ a : ZMod 2, ZMod4LinearCycleSet.mk (2 * a.val) = x := by
        clear hx
        revert x hx'
        decide
      obtain ⟨a, ha⟩ := hex
      exact ⟨TrivialLinearCycleSet.ofAdd a, ha⟩
  rightHom_surjective := by
    rintro ⟨y⟩
    have hex : ∃ x : ZMod4LinearCycleSet, (ZMod.cast x.val : ZMod 2) = y := by
      revert y
      decide
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, TrivialLinearCycleSet.ext hx⟩
  inl_central := by
    rintro x _ ⟨⟨a⟩, rfl⟩
    revert x a
    decide

/-- Non-vacuity witness: `Ext (TrivialLinearCycleSet (ZMod 2)) (ZMod 2)` is nonempty. -/
theorem nonempty_ext_zmod2 :
    Nonempty (Ext (TrivialLinearCycleSet (ZMod 2)) (ZMod 2)) :=
  ⟨Quotient.mk (EquivSetoid _ _) ⟨ZMod4LinearCycleSet, inferInstance, zmod4CentralExtension⟩⟩

end CentralExtensions

end Papers.arxiv_2102_12709

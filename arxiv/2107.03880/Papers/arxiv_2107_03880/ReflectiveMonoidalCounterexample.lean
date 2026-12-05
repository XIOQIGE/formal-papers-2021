module
/- Source paper attribution (adapted work):
   Authors: Chase Ford, Stefan Milius, and Lutz Schröder.
   Title: "Monads on Categories of Relational Structures", arXiv:2107.03880 (v1),
   https://arxiv.org/abs/2107.03880.
   Copyright © Matthew C. Ford and Stefan Milius and Lutz Schröder (2021),
   retained under CC BY 4.0.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 disclaimer of warranties).
   Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: this adapted work does not imply endorsement by the authors or licensor. -/

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.ULift
public import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Non-Symmetric Reflective Closed Monoidal Categories

In `monad-presentations.tex` (`arXiv:2107.03880v1`,
`monad-presentations.tex:2265–2271`), Proposition `P:closed` asserts that if `ι : C' ⥤ C` is a
full reflective subcategory (with reflector `R : C ⥤ C'`) of a closed monoidal category
`(C, ⊗, I)` such that `[C, D]` lies in `C'` for all `C, D ∈ C'`, then `C'` is also closed
monoidal with monoidal product `R(X ⊗ Y)`.

Unlike the paper's symmetric setting (`RelStr sig`, `P:closedmonoidal`, `c:tensor-refl`, repaired
in `MonoidalClosed.lean` via `[SymmetricCategory C]`), the literal non-symmetric statement fails on
finite left-closed (in fact biclosed) monoidal posets:

1. **Four-element non-unital counterexample (`Fin4Biclosed`)**: `(Fin 4, ≤)` carries an associative
   monoidal product `T₄(x, y)` with unit `2` that is biclosed (`(x ⊗ -) ⊣ [x, -]_L` and
   `(- ⊗ x)` also has a right adjoint), and its full reflective subcategory `{0, 1, 3}` (reflector
   `R₄ = (0, 1, 3, 3)`) contains every left internal hom `[c, d]_L` for `c, d ∈ {0, 1, 3}`. Yet
   **no** object of `{0, 1, 3}` can serve as a two-sided unit for `R₄(ι x ⊗ ι y)`.
2. **Five-element unit-preserving non-associative counterexample (`Fin5Biclosed`)**: `(Fin 5, ≤)`
   with unit `4` carries an associative biclosed monoidal product `T₅(x, y)` and a full reflective
   subcategory `{0, 2, 3, 4}` (containing the unit `4` itself and all left internal homs `[c, d]_L`)
   for which the induced operation `x ⊗' y := R₅(ι x ⊗ ι y)` has unit `4` yet still fails
   associativity: `(2 ⊗' 3) ⊗' 3 = 2 ≠ 0 = 2 ⊗' (3 ⊗' 3)`.

In `Mathlib`'s `MonoidalClosed C`, `ihom X` is right adjoint to `tensorLeft X = (X ⊗ -)`. For
`tensorRight X = (- ⊗ X)` as written in `monad-presentations.tex:2277`, the transposed tables
`(x, y) ↦ T₄(y, x)` and `(x, y) ↦ T₅(y, x)` yield the exact mirror refutations for right internal
homs `[C, D]_R` (`Fin4RightBiclosed`, `Fin5RightBiclosed`).

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `Fin4Biclosed`, `Fin4Sub`: 4-element biclosed monoidal poset and full reflective subcategory
  `{0, 1, 3}`.
- `fin4SubReflectAdj`, `instReflectiveFin4SubIncl`, `fin4Sub_closed_under_ihom`: proof that
  `Fin4Sub` is reflective and closed under all `[ι X, ι Y]` (`ihom`).
- `not_exists_monoidalCategory_fin4Sub_with_reflectiveTensor`: proof that no `MonoidalCategory
  Fin4Sub` can have tensor product isomorphic to `R₄(ι x ⊗ ι y)` (no two-sided unit exists).
- `Fin5Biclosed`, `Fin5Sub`: 5-element biclosed monoidal poset with unit `4 ∈ Fin5Sub`.
- `fin5SubReflectAdj`, `instReflectiveFin5SubIncl`, `fin5Sub_closed_under_ihom`,
  `fin5Sub_unit_mem`, `fin5Sub_reflectiveTensor_not_assoc`,
  `not_exists_monoidalCategory_fin5Sub_with_reflectiveTensor`: even when `R₅(𝟙_ C)` is a
  two-sided unit, associativity fails for `R₅(ι x ⊗ ι y)`.
- `Fin4RightBiclosed`, `Fin4RightSub`, `instReflectiveFin4RightSubIncl`,
  `fin4RightSub_closed_under_rightHom`,
  `not_exists_monoidalCategory_fin4RightSub_with_reflectiveTensor`: mirror refutation directly
  matching `(- ⊗ X) ⊣ [X, -]_R`.
-/

universe u

@[expose] public section

namespace Papers.arxiv_2107_03880

open CategoryTheory MonoidalCategory MonoidalClosed

/-! ### 1. Four-Element Biclosed Poset Counterexample (`Fin 4`, Failure of Unit Existence) -/

/-- Carrier `(Fin 4, ≤)` wrapped in `ULift.{u}` for the 4-element non-symmetric biclosed
monoidal poset counterexample. -/
structure Fin4Biclosed : Type u where
  /-- Underlying element of `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

instance instPreorderFin4Biclosed : Preorder Fin4Biclosed.{u} where
  le a b := a.val ≤ b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ := le_trans

instance instPartialOrderFin4Biclosed : PartialOrder Fin4Biclosed.{u} :=
  { instPreorderFin4Biclosed with
    le_antisymm := fun _ _ h₁ h₂ ↦ by
      cases ‹Fin4Biclosed›; cases ‹Fin4Biclosed›
      exact congrArg Fin4Biclosed.mk (le_antisymm h₁ h₂) }

@[ext]
lemma Fin4Biclosed.ext {a b : Fin4Biclosed.{u}} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg Fin4Biclosed.mk h

/-- Non-commutative monoidal product on `Fin 4`:
`0` is absorbing, `2` is the unit, `3` acts on `{1, 3}` on the left as `3` while `1` acts on the
left as `1` (so `1 ⊗ 3 = 1` whereas `3 ⊗ 1 = 3`). -/
def fin4TensorFn (x y : Fin 4) : Fin 4 :=
  if x == 0 || y == 0 then 0
  else if x == 2 then y
  else if y == 2 then x
  else x

/-- Left internal hom `ihom_L x z = max {y | fin4TensorFn x y ≤ z}` on `Fin 4`. -/
def fin4IhomFn (x z : Fin 4) : Fin 4 :=
  if x == 0 then 3
  else if x == 1 then if z == 0 then 0 else 3
  else if x == 2 then z
  else if z == 3 then 3 else 0

lemma fin4Tensor_mono_left {x₁ x₂ y : Fin 4} (h : x₁ ≤ x₂) :
    fin4TensorFn x₁ y ≤ fin4TensorFn x₂ y := by
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y <;> revert h <;> decide

lemma fin4Tensor_mono_right {x y₁ y₂ : Fin 4} (h : y₁ ≤ y₂) :
    fin4TensorFn x y₁ ≤ fin4TensorFn x y₂ := by
  fin_cases x <;> fin_cases y₁ <;> fin_cases y₂ <;> revert h <;> decide

lemma fin4Tensor_assoc (x y z : Fin 4) :
    fin4TensorFn (fin4TensorFn x y) z = fin4TensorFn x (fin4TensorFn y z) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

lemma fin4Tensor_left_unit (x : Fin 4) : fin4TensorFn 2 x = x := by
  fin_cases x <;> decide

lemma fin4Tensor_right_unit (x : Fin 4) : fin4TensorFn x 2 = x := by
  fin_cases x <;> decide

lemma fin4Ihom_mono {x z₁ z₂ : Fin 4} (h : z₁ ≤ z₂) :
    fin4IhomFn x z₁ ≤ fin4IhomFn x z₂ := by
  fin_cases x <;> fin_cases z₁ <;> fin_cases z₂ <;> revert h <;> decide

lemma fin4Tensor_le_iff_le_ihom (x y z : Fin 4) :
    fin4TensorFn x y ≤ z ↔ y ≤ fin4IhomFn x z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

@[instance_reducible]
noncomputable instance instMonoidalCategoryFin4Biclosed :
    MonoidalCategory Fin4Biclosed.{u} where
  tensorObj x y := ⟨fin4TensorFn x.val y.val⟩
  whiskerLeft _ _ _ f := homOfLE (fin4Tensor_mono_right f.le)
  whiskerRight f _ := homOfLE (fin4Tensor_mono_left f.le)
  tensorHom f g := homOfLE ((fin4Tensor_mono_left f.le).trans (fin4Tensor_mono_right g.le))
  tensorUnit := ⟨2⟩
  associator x y z :=
    ⟨homOfLE (le_of_eq (congrArg Fin4Biclosed.mk (fin4Tensor_assoc x.val y.val z.val))),
      homOfLE (le_of_eq (congrArg Fin4Biclosed.mk (fin4Tensor_assoc x.val y.val z.val).symm)),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  leftUnitor x :=
    ⟨homOfLE (le_of_eq (congrArg Fin4Biclosed.mk (fin4Tensor_left_unit x.val))),
      homOfLE (le_of_eq (congrArg Fin4Biclosed.mk (fin4Tensor_left_unit x.val).symm)),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rightUnitor x :=
    ⟨homOfLE (le_of_eq (congrArg Fin4Biclosed.mk (fin4Tensor_right_unit x.val))),
      homOfLE (le_of_eq (congrArg Fin4Biclosed.mk (fin4Tensor_right_unit x.val).symm)),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- `Fin4Biclosed` is monoidal closed (with `ihom x` right adjoint to `x ⊗ -`). -/
noncomputable instance instMonoidalClosedFin4Biclosed :
    MonoidalClosed Fin4Biclosed.{u} where
  closed x :=
    { rightAdj :=
        { obj z := ⟨fin4IhomFn x.val z.val⟩
          map f := homOfLE (fin4Ihom_mono f.le) }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv y z :=
            { toFun f := homOfLE ((fin4Tensor_le_iff_le_ihom x.val y.val z.val).1 f.le)
              invFun g := homOfLE ((fin4Tensor_le_iff_le_ihom x.val y.val z.val).2 g.le)
              left_inv _ := Subsingleton.elim _ _
              right_inv _ := Subsingleton.elim _ _ }
          homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
          homEquiv_naturality_right _ _ := Subsingleton.elim _ _ } }

/-- Right internal hom map `max {y | fin4TensorFn y x ≤ z}` on `Fin 4`. -/
def fin4RhomFn (x z : Fin 4) : Fin 4 :=
  if x == 0 then 3
  else if x == 2 then z
  else if x == 1 then if z == 0 then 0 else if z == 3 then 3 else 2
  else if z == 0 then 0 else if z == 3 then 3 else 1

lemma fin4Rhom_mono {x z₁ z₂ : Fin 4} (h : z₁ ≤ z₂) :
    fin4RhomFn x z₁ ≤ fin4RhomFn x z₂ := by
  fin_cases x <;> fin_cases z₁ <;> fin_cases z₂ <;> revert h <;> decide

lemma fin4Tensor_right_le_iff (x y z : Fin 4) :
    fin4TensorFn y x ≤ z ↔ y ≤ fin4RhomFn x z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

/-- Moreover, `Fin4Biclosed` is right-closed (i.e. biclosed): `(- ⊗ x)` also has a right adjoint
on `Fin4Biclosed`. -/
theorem fin4Biclosed_tensorRight_isLeftAdjoint (x : Fin4Biclosed.{u}) :
    (MonoidalCategory.tensorRight x).IsLeftAdjoint := by
  let R : Fin4Biclosed.{u} ⥤ Fin4Biclosed.{u} :=
    { obj z := ⟨fin4RhomFn x.val z.val⟩
      map f := homOfLE (fin4Rhom_mono f.le) }
  exact ⟨R, ⟨Adjunction.mkOfHomEquiv
    { homEquiv y z :=
        { toFun f := homOfLE ((fin4Tensor_right_le_iff x.val y.val z.val).1 f.le)
          invFun g := homOfLE ((fin4Tensor_right_le_iff x.val y.val z.val).2 g.le)
          left_inv _ := Subsingleton.elim _ _
          right_inv _ := Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }⟩⟩

/-- Full reflective subcategory `Fin4Sub = {0, 1, 3} ⊆ Fin4Biclosed`. -/
abbrev Fin4Sub : Type u := { x : Fin4Biclosed.{u} // x.val ≠ 2 }

instance instPreorderFin4Sub : Preorder Fin4Sub.{u} := Subtype.preorder _

/-- Reflection map on `Fin 4` sending `2 ↦ 3` and fixing `{0, 1, 3}`. -/
def fin4ReflectFn (x : Fin 4) : Fin 4 := if x == 2 then 3 else x

lemma fin4Reflect_ne_two (x : Fin 4) : fin4ReflectFn x ≠ 2 := by
  fin_cases x <;> decide

lemma fin4Reflect_mono {x y : Fin 4} (h : x ≤ y) : fin4ReflectFn x ≤ fin4ReflectFn y := by
  fin_cases x <;> fin_cases y <;> revert h <;> decide

lemma fin4_le_reflect_iff (x y : Fin 4) (hy : y ≠ 2) :
    fin4ReflectFn x ≤ y ↔ x ≤ y := by
  fin_cases x <;> fin_cases y <;> revert hy <;> decide

/-- Full inclusion `Fin4Sub ⥤ Fin4Biclosed`. -/
def fin4SubIncl : Fin4Sub.{u} ⥤ Fin4Biclosed.{u} where
  obj x := x.1
  map f := homOfLE f.le

instance instFullFin4SubIncl : fin4SubIncl.{u}.Full where
  map_surjective f := ⟨homOfLE f.le, Subsingleton.elim _ _⟩

instance instFaithfulFin4SubIncl : fin4SubIncl.{u}.Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- Reflector functor `Fin4Biclosed ⥤ Fin4Sub` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 3, 3 ↦ 3`). -/
def fin4Reflector : Fin4Biclosed.{u} ⥤ Fin4Sub.{u} where
  obj x := ⟨⟨fin4ReflectFn x.val⟩, fin4Reflect_ne_two x.val⟩
  map f := homOfLE (fin4Reflect_mono f.le)

/-- `fin4Reflector ⊣ fin4SubIncl`, exhibiting `Fin4Sub` as a full reflective subcategory of
`Fin4Biclosed`. -/
def fin4SubReflectAdj : fin4Reflector.{u} ⊣ fin4SubIncl.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv x y :=
        { toFun f := homOfLE ((fin4_le_reflect_iff x.val y.1.val y.2).1 f.le)
          invFun g := homOfLE ((fin4_le_reflect_iff x.val y.1.val y.2).2 g.le)
          left_inv _ := Subsingleton.elim _ _
          right_inv _ := Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }

/-- `CategoryTheory.Reflective` witness for `fin4SubIncl`. -/
instance instReflectiveFin4SubIncl : Reflective fin4SubIncl.{u} where
  L := fin4Reflector.{u}
  adj := fin4SubReflectAdj.{u}

/-- `Fin4Sub` is strictly closed under internal homs `[ι x, ι y]` in `Fin4Biclosed`. -/
theorem fin4Sub_closed_under_ihom (x y : Fin4Sub.{u}) :
    fin4SubIncl.essImage ((ihom (fin4SubIncl.obj x)).obj (fin4SubIncl.obj y)) := by
  have hne : fin4IhomFn x.1.val y.1.val ≠ 2 := by
    rcases x with ⟨⟨x⟩, hx⟩; rcases y with ⟨⟨y⟩, hy⟩
    fin_cases x <;> fin_cases y <;> revert hx hy <;> decide
  exact ⟨⟨⟨fin4IhomFn x.1.val y.1.val⟩, hne⟩, ⟨Iso.refl _⟩⟩

private lemma fin4Sub_no_unit_aux (u : Fin4Sub.{u}) :
    ¬ ((fin4Reflector.obj (fin4SubIncl.obj u ⊗ fin4SubIncl.obj ⟨⟨1⟩, by decide⟩) =
        ⟨⟨1⟩, by decide⟩) ∧
      (fin4Reflector.obj (fin4SubIncl.obj u ⊗ fin4SubIncl.obj ⟨⟨3⟩, by decide⟩) =
        ⟨⟨3⟩, by decide⟩) ∧
      (fin4Reflector.obj (fin4SubIncl.obj ⟨⟨3⟩, by decide⟩ ⊗ fin4SubIncl.obj u) =
        ⟨⟨3⟩, by decide⟩) ∧
      (fin4Reflector.obj (fin4SubIncl.obj ⟨⟨1⟩, by decide⟩ ⊗ fin4SubIncl.obj u) =
        ⟨⟨1⟩, by decide⟩)) := by
  rcases u with ⟨⟨u⟩, hu⟩
  intro ⟨h1, h2, h3, h4⟩
  have c1 : fin4ReflectFn (fin4TensorFn u 1) = 1 := congrArg (fun z : Fin4Sub => z.1.val) h1
  have c2 : fin4ReflectFn (fin4TensorFn u 3) = 3 := congrArg (fun z : Fin4Sub => z.1.val) h2
  have c3 : fin4ReflectFn (fin4TensorFn 3 u) = 3 := congrArg (fun z : Fin4Sub => z.1.val) h3
  have c4 : fin4ReflectFn (fin4TensorFn 1 u) = 1 := congrArg (fun z : Fin4Sub => z.1.val) h4
  fin_cases u <;> revert hu c1 c2 c3 c4 <;> decide

/-- **Refutation of literal `P:closed` (4-element unit obstruction)**: in `Fin4Biclosed` (which is
biclosed monoidal) with full reflective exponential-closed subcategory `Fin4Sub`, **no** object
`u : Fin4Sub` is a two-sided unit for `R(ι x ⊗ ι y)`. Consequently, `Fin4Sub` admits **no**
`MonoidalCategory` structure whose tensor product `⊗'` satisfies `x ⊗' y ≅ R(ι x ⊗ ι y)`. -/
theorem not_exists_monoidalCategory_fin4Sub_with_reflectiveTensor :
    ¬ ∃ (mc : MonoidalCategory Fin4Sub.{u}),
      ∀ x y : Fin4Sub.{u},
        Nonempty (mc.toMonoidalCategoryStruct.tensorObj x y ≅
          fin4Reflector.obj (fin4SubIncl.obj x ⊗ fin4SubIncl.obj y)) := by
  rintro ⟨mc, htensor⟩
  let u : Fin4Sub.{u} := mc.toMonoidalCategoryStruct.tensorUnit
  have iso_eq : ∀ a b : Fin4Sub.{u}, Nonempty (a ≅ b) → a = b := by
    intro a b ⟨e⟩
    exact Subtype.ext (Fin4Biclosed.ext (le_antisymm e.hom.le e.inv.le))
  let x1 : Fin4Sub.{u} := ⟨⟨1⟩, by decide⟩
  let x3 : Fin4Sub.{u} := ⟨⟨3⟩, by decide⟩
  have h1 : fin4Reflector.obj (fin4SubIncl.obj u ⊗ fin4SubIncl.obj x1) = x1 := by
    obtain ⟨eT⟩ := htensor u x1
    exact iso_eq _ _ ⟨eT.symm ≪≫ mc.toMonoidalCategoryStruct.leftUnitor x1⟩
  have h2 : fin4Reflector.obj (fin4SubIncl.obj u ⊗ fin4SubIncl.obj x3) = x3 := by
    obtain ⟨eT⟩ := htensor u x3
    exact iso_eq _ _ ⟨eT.symm ≪≫ mc.toMonoidalCategoryStruct.leftUnitor x3⟩
  have h3 : fin4Reflector.obj (fin4SubIncl.obj x3 ⊗ fin4SubIncl.obj u) = x3 := by
    obtain ⟨eT⟩ := htensor x3 u
    exact iso_eq _ _ ⟨eT.symm ≪≫ mc.toMonoidalCategoryStruct.rightUnitor x3⟩
  have h4 : fin4Reflector.obj (fin4SubIncl.obj x1 ⊗ fin4SubIncl.obj u) = x1 := by
    obtain ⟨eT⟩ := htensor x1 u
    exact iso_eq _ _ ⟨eT.symm ≪≫ mc.toMonoidalCategoryStruct.rightUnitor x1⟩
  exact fin4Sub_no_unit_aux u ⟨h1, h2, h3, h4⟩

/-! ### 2. Five-Element Biclosed Poset (`Fin 5`, Unit Preserved, Non-Associative) -/

/-- Carrier `(Fin 5, ≤)` wrapped in `Type u` for the 5-element non-symmetric biclosed
monoidal poset counterexample where the monoidal unit already belongs to `Fin5Sub`, yet
associativity of `R(ι x ⊗ ι y)` still fails. -/
structure Fin5Biclosed : Type u where
  /-- Underlying element of `Fin 5`. -/
  val : Fin 5
  deriving DecidableEq

instance instPreorderFin5Biclosed : Preorder Fin5Biclosed.{u} where
  le a b := a.val ≤ b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ := le_trans

instance instPartialOrderFin5Biclosed : PartialOrder Fin5Biclosed.{u} :=
  { instPreorderFin5Biclosed with
    le_antisymm := fun _ _ h₁ h₂ ↦ by
      cases ‹Fin5Biclosed›; cases ‹Fin5Biclosed›
      exact congrArg Fin5Biclosed.mk (le_antisymm h₁ h₂) }

@[ext]
lemma Fin5Biclosed.ext {a b : Fin5Biclosed.{u}} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg Fin5Biclosed.mk h

/-- Non-commutative associative biclosed monoidal product on `Fin 5` with unit `4`:
`0` is absorbing, `4` is the unit, and on `{1, 2, 3}`:
`1 ⊗ _ = 0` (`_ ≤ 3`), `2 ⊗ {1, 2} = 0`, `2 ⊗ 3 = 1`, `3 ⊗ {1, 2} = 0`, `3 ⊗ 3 = 1`. -/
def fin5TensorFn (x y : Fin 5) : Fin 5 :=
  if x == 0 || y == 0 then 0
  else if x == 4 then y
  else if y == 4 then x
  else if x == 1 then 0
  else if y == 3 then 1
  else 0

/-- Left internal hom `ihom_L x z = max {y | fin5TensorFn x y ≤ z}` on `Fin 5`. -/
def fin5IhomFn (x z : Fin 5) : Fin 5 :=
  if x == 0 then 4
  else if x == 1 then if z == 0 then 3 else 4
  else if x == 4 then z
  else if x == 2 then if z == 0 then 2 else if z == 1 then 3 else 4
  else if z == 0 then 2 else if z ≤ 2 then 3 else 4

lemma fin5Tensor_mono_left {x₁ x₂ y : Fin 5} (h : x₁ ≤ x₂) :
    fin5TensorFn x₁ y ≤ fin5TensorFn x₂ y := by
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y <;> revert h <;> decide

lemma fin5Tensor_mono_right {x y₁ y₂ : Fin 5} (h : y₁ ≤ y₂) :
    fin5TensorFn x y₁ ≤ fin5TensorFn x y₂ := by
  fin_cases x <;> fin_cases y₁ <;> fin_cases y₂ <;> revert h <;> decide

lemma fin5Tensor_assoc (x y z : Fin 5) :
    fin5TensorFn (fin5TensorFn x y) z = fin5TensorFn x (fin5TensorFn y z) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

lemma fin5Tensor_left_unit (x : Fin 5) : fin5TensorFn 4 x = x := by
  fin_cases x <;> decide

lemma fin5Tensor_right_unit (x : Fin 5) : fin5TensorFn x 4 = x := by
  fin_cases x <;> decide

lemma fin5Ihom_mono {x z₁ z₂ : Fin 5} (h : z₁ ≤ z₂) :
    fin5IhomFn x z₁ ≤ fin5IhomFn x z₂ := by
  fin_cases x <;> fin_cases z₁ <;> fin_cases z₂ <;> revert h <;> decide

lemma fin5Tensor_le_iff_le_ihom (x y z : Fin 5) :
    fin5TensorFn x y ≤ z ↔ y ≤ fin5IhomFn x z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

@[instance_reducible]
noncomputable instance instMonoidalCategoryFin5Biclosed :
    MonoidalCategory Fin5Biclosed.{u} where
  tensorObj x y := ⟨fin5TensorFn x.val y.val⟩
  whiskerLeft _ _ _ f := homOfLE (fin5Tensor_mono_right f.le)
  whiskerRight f _ := homOfLE (fin5Tensor_mono_left f.le)
  tensorHom f g := homOfLE ((fin5Tensor_mono_left f.le).trans (fin5Tensor_mono_right g.le))
  tensorUnit := ⟨4⟩
  associator x y z :=
    ⟨homOfLE (le_of_eq (congrArg Fin5Biclosed.mk (fin5Tensor_assoc x.val y.val z.val))),
      homOfLE (le_of_eq (congrArg Fin5Biclosed.mk (fin5Tensor_assoc x.val y.val z.val).symm)),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  leftUnitor x :=
    ⟨homOfLE (le_of_eq (congrArg Fin5Biclosed.mk (fin5Tensor_left_unit x.val))),
      homOfLE (le_of_eq (congrArg Fin5Biclosed.mk (fin5Tensor_left_unit x.val).symm)),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rightUnitor x :=
    ⟨homOfLE (le_of_eq (congrArg Fin5Biclosed.mk (fin5Tensor_right_unit x.val))),
      homOfLE (le_of_eq (congrArg Fin5Biclosed.mk (fin5Tensor_right_unit x.val).symm)),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- `Fin5Biclosed` is monoidal closed (with `ihom x` right adjoint to `x ⊗ -`). -/
noncomputable instance instMonoidalClosedFin5Biclosed :
    MonoidalClosed Fin5Biclosed.{u} where
  closed x :=
    { rightAdj :=
        { obj z := ⟨fin5IhomFn x.val z.val⟩
          map f := homOfLE (fin5Ihom_mono f.le) }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv y z :=
            { toFun f := homOfLE ((fin5Tensor_le_iff_le_ihom x.val y.val z.val).1 f.le)
              invFun g := homOfLE ((fin5Tensor_le_iff_le_ihom x.val y.val z.val).2 g.le)
              left_inv _ := Subsingleton.elim _ _
              right_inv _ := Subsingleton.elim _ _ }
          homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
          homEquiv_naturality_right _ _ := Subsingleton.elim _ _ } }

/-- Right internal hom map `max {y | fin5TensorFn y x ≤ z}` on `Fin 5`. -/
def fin5RhomFn (x z : Fin 5) : Fin 5 :=
  if x == 0 then 4
  else if x == 1 then if z == 0 then 3 else 4
  else if x == 4 then z
  else if x == 2 then if z ≤ 1 then 3 else 4
  else if z == 0 then 1 else if z ≤ 2 then 3 else 4

private lemma fin5Rhom_mono {x z₁ z₂ : Fin 5} (h : z₁ ≤ z₂) :
    fin5RhomFn x z₁ ≤ fin5RhomFn x z₂ := by
  fin_cases x <;> fin_cases z₁ <;> fin_cases z₂ <;> revert h <;> decide

private lemma fin5Tensor_right_le_iff (x y z : Fin 5) :
    fin5TensorFn y x ≤ z ↔ y ≤ fin5RhomFn x z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

/-- Moreover, `Fin5Biclosed` is right-closed (biclosed): `(- ⊗ x)` also admits a right adjoint. -/
theorem fin5Biclosed_tensorRight_isLeftAdjoint (x : Fin5Biclosed.{u}) :
    (MonoidalCategory.tensorRight x).IsLeftAdjoint := by
  let R : Fin5Biclosed.{u} ⥤ Fin5Biclosed.{u} :=
    { obj z := ⟨fin5RhomFn x.val z.val⟩
      map f := homOfLE (fin5Rhom_mono f.le) }
  exact ⟨R, ⟨Adjunction.mkOfHomEquiv
    { homEquiv y z :=
        { toFun f := homOfLE ((fin5Tensor_right_le_iff x.val y.val z.val).1 f.le)
          invFun g := homOfLE ((fin5Tensor_right_le_iff x.val y.val z.val).2 g.le)
          left_inv _ := Subsingleton.elim _ _
          right_inv _ := Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }⟩⟩

/-- Full reflective subcategory `Fin5Sub = {0, 2, 3, 4} ⊆ Fin5Biclosed`. -/
abbrev Fin5Sub : Type u := { x : Fin5Biclosed.{u} // x.val ≠ 1 }

instance instPreorderFin5Sub : Preorder Fin5Sub.{u} := Subtype.preorder _

/-- Reflection map on `Fin 5` sending `1 ↦ 2` and fixing `{0, 2, 3, 4}`. -/
def fin5ReflectFn (x : Fin 5) : Fin 5 := if x == 1 then 2 else x

lemma fin5Reflect_ne_one (x : Fin 5) : fin5ReflectFn x ≠ 1 := by
  fin_cases x <;> decide

lemma fin5Reflect_mono {x y : Fin 5} (h : x ≤ y) : fin5ReflectFn x ≤ fin5ReflectFn y := by
  fin_cases x <;> fin_cases y <;> revert h <;> decide

lemma fin5_le_reflect_iff (x y : Fin 5) (hy : y ≠ 1) :
    fin5ReflectFn x ≤ y ↔ x ≤ y := by
  fin_cases x <;> fin_cases y <;> revert hy <;> decide

/-- Full inclusion `Fin5Sub ⥤ Fin5Biclosed`. -/
def fin5SubIncl : Fin5Sub.{u} ⥤ Fin5Biclosed.{u} where
  obj x := x.1
  map f := homOfLE f.le

instance instFullFin5SubIncl : fin5SubIncl.{u}.Full where
  map_surjective f := ⟨homOfLE f.le, Subsingleton.elim _ _⟩

instance instFaithfulFin5SubIncl : fin5SubIncl.{u}.Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- Reflector functor `Fin5Biclosed ⥤ Fin5Sub` (`1 ↦ 2`, identity on `{0, 2, 3, 4}`). -/
def fin5Reflector : Fin5Biclosed.{u} ⥤ Fin5Sub.{u} where
  obj x := ⟨⟨fin5ReflectFn x.val⟩, fin5Reflect_ne_one x.val⟩
  map f := homOfLE (fin5Reflect_mono f.le)

/-- `fin5Reflector ⊣ fin5SubIncl`, exhibiting `Fin5Sub` as a full reflective subcategory of
`Fin5Biclosed`. -/
def fin5SubReflectAdj : fin5Reflector.{u} ⊣ fin5SubIncl.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv x y :=
        { toFun f := homOfLE ((fin5_le_reflect_iff x.val y.1.val y.2).1 f.le)
          invFun g := homOfLE ((fin5_le_reflect_iff x.val y.1.val y.2).2 g.le)
          left_inv _ := Subsingleton.elim _ _
          right_inv _ := Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }

/-- `CategoryTheory.Reflective` witness for `fin5SubIncl`. -/
instance instReflectiveFin5SubIncl : Reflective fin5SubIncl.{u} where
  L := fin5Reflector.{u}
  adj := fin5SubReflectAdj.{u}

/-- The monoidal unit `4` of `Fin5Biclosed` already lies in `Fin5Sub`. -/
theorem fin5Sub_unit_mem : fin5SubIncl.{u}.essImage (𝟙_ Fin5Biclosed.{u}) :=
  ⟨⟨⟨4⟩, by decide⟩, ⟨Iso.refl _⟩⟩

/-- `Fin5Sub` is strictly closed under internal homs `[ι x, ι y]` in `Fin5Biclosed`. -/
theorem fin5Sub_closed_under_ihom (x y : Fin5Sub.{u}) :
    fin5SubIncl.essImage ((ihom (fin5SubIncl.obj x)).obj (fin5SubIncl.obj y)) := by
  have hne : fin5IhomFn x.1.val y.1.val ≠ 1 := by
    rcases x with ⟨⟨x⟩, hx⟩; rcases y with ⟨⟨y⟩, hy⟩
    fin_cases x <;> fin_cases y <;> revert hx hy <;> decide
  exact ⟨⟨⟨fin5IhomFn x.1.val y.1.val⟩, hne⟩, ⟨Iso.refl _⟩⟩

/-- Reflected monoidal product `R₅(ι x ⊗ ι y)` on `Fin5Sub`. -/
noncomputable def fin5ReflTensor (x y : Fin5Sub.{u}) : Fin5Sub.{u} :=
  fin5Reflector.obj (fin5SubIncl.obj x ⊗ fin5SubIncl.obj y)

/-- Even though `Fin5Sub` contains the unit `4` and all left internal homs `[ι x, ι y]`,
the reflected tensor `x ⊗' y := R₅(ι x ⊗ ι y)` fails associativity at `(2, 3, 3)`:
`(2 ⊗' 3) ⊗' 3 = 2 ≠ 0 = 2 ⊗' (3 ⊗' 3)`. -/
theorem fin5Sub_reflectiveTensor_not_assoc :
    let x2 : Fin5Sub.{u} := ⟨⟨2⟩, ne_of_beq_false rfl⟩
    let x3 : Fin5Sub.{u} := ⟨⟨3⟩, ne_of_beq_false rfl⟩
    fin5ReflTensor (fin5ReflTensor x2 x3) x3 ≠ fin5ReflTensor x2 (fin5ReflTensor x3 x3) := by
  intro x2 x3 h
  have hc : (2 : Fin 5) = 0 := congrArg (fun z : Fin5Sub.{u} => z.1.val) h
  revert hc; decide

/-- Consequently, `Fin5Sub` admits no `MonoidalCategory` structure whose tensor product `⊗'`
satisfies `x ⊗' y ≅ R₅(ι x ⊗ ι y)`. -/
theorem not_exists_monoidalCategory_fin5Sub_with_reflectiveTensor :
    ¬ ∃ (mc : MonoidalCategory Fin5Sub.{u}),
      ∀ x y : Fin5Sub.{u},
        Nonempty (mc.toMonoidalCategoryStruct.tensorObj x y ≅ fin5ReflTensor x y) := by
  rintro ⟨mc, htensor⟩
  let x2 : Fin5Sub.{u} := ⟨⟨2⟩, ne_of_beq_false rfl⟩
  let x3 : Fin5Sub.{u} := ⟨⟨3⟩, ne_of_beq_false rfl⟩
  have iso_eq : ∀ a b : Fin5Sub.{u}, Nonempty (a ≅ b) → a = b := by
    intro a b ⟨e⟩
    exact Subtype.ext (Fin5Biclosed.ext (le_antisymm e.hom.le e.inv.le))
  obtain ⟨e1⟩ := htensor x2 x3
  obtain ⟨e2⟩ := htensor (mc.toMonoidalCategoryStruct.tensorObj x2 x3) x3
  obtain ⟨e3⟩ := htensor x3 x3
  obtain ⟨e4⟩ := htensor x2 (mc.toMonoidalCategoryStruct.tensorObj x3 x3)
  have hL : mc.toMonoidalCategoryStruct.tensorObj
      (mc.toMonoidalCategoryStruct.tensorObj x2 x3) x3 =
      fin5ReflTensor (fin5ReflTensor x2 x3) x3 := by
    have h12 : mc.toMonoidalCategoryStruct.tensorObj x2 x3 = fin5ReflTensor x2 x3 :=
      iso_eq _ _ ⟨e1⟩
    exact (iso_eq _ _ ⟨e2⟩).trans (by rw [h12])
  have hR : mc.toMonoidalCategoryStruct.tensorObj x2
      (mc.toMonoidalCategoryStruct.tensorObj x3 x3) =
      fin5ReflTensor x2 (fin5ReflTensor x3 x3) := by
    have h34 : mc.toMonoidalCategoryStruct.tensorObj x3 x3 = fin5ReflTensor x3 x3 :=
      iso_eq _ _ ⟨e3⟩
    exact (iso_eq _ _ ⟨e4⟩).trans (by rw [h34])
  have hassoc := iso_eq _ _ ⟨mc.toMonoidalCategoryStruct.associator x2 x3 x3⟩
  exact fin5Sub_reflectiveTensor_not_assoc.{u} (hL.symm.trans (hassoc.trans hR))

/-! ### 3. Mirror Refutation for `(- ⊗ X) ⊣ [X, -]_R` (`monad-presentations.tex:2277`) -/

/-- Mirror carrier `(Fin 4, ≤)` wrapped in `Type u` equipped with the transposed product
`fin4OpTensorFn x y := fin4TensorFn y x`, so that `(- ⊗ X)` has right adjoint `[X, -]_R`
literally matching the adjunction convention in `monad-presentations.tex:2277`. -/
structure Fin4RightBiclosed : Type u where
  /-- Underlying element of `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

instance instPreorderFin4RightBiclosed : Preorder Fin4RightBiclosed.{u} where
  le a b := a.val ≤ b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ := le_trans

instance instPartialOrderFin4RightBiclosed : PartialOrder Fin4RightBiclosed.{u} :=
  { instPreorderFin4RightBiclosed with
    le_antisymm := fun _ _ h₁ h₂ ↦ by
      cases ‹Fin4RightBiclosed›; cases ‹Fin4RightBiclosed›
      exact congrArg Fin4RightBiclosed.mk (le_antisymm h₁ h₂) }

@[ext]
lemma Fin4RightBiclosed.ext {a b : Fin4RightBiclosed.{u}} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg Fin4RightBiclosed.mk h

/-- Transposed monoidal product on `Fin 4`. -/
def fin4OpTensorFn (x y : Fin 4) : Fin 4 := fin4TensorFn y x

/-- Full reflective subcategory `Fin4RightSub = {0, 1, 3} ⊆ Fin4RightBiclosed`, closed under
`fin4RightHom x` (`[x, z]_R`) for all `x, z ∈ Fin4RightSub`. -/
abbrev Fin4RightSub : Type u := { x : Fin4RightBiclosed.{u} // x.val ≠ 2 }

instance instPreorderFin4RightSub : Preorder Fin4RightSub.{u} := Subtype.preorder _

/-- Monoidal category instance on `Fin4RightBiclosed` with `x ⊗ y = fin4TensorFn y x`. -/
@[instance_reducible]
noncomputable instance instMonoidalCategoryFin4RightBiclosed :
    MonoidalCategory Fin4RightBiclosed.{u} where
  tensorObj x y := ⟨fin4OpTensorFn x.val y.val⟩
  whiskerLeft _ _ _ f := homOfLE (fin4Tensor_mono_left f.le)
  whiskerRight f _ := homOfLE (fin4Tensor_mono_right f.le)
  tensorHom f g := homOfLE ((fin4Tensor_mono_left g.le).trans (fin4Tensor_mono_right f.le))
  tensorUnit := ⟨2⟩
  associator x y z :=
    ⟨homOfLE (le_of_eq (congrArg Fin4RightBiclosed.mk (fin4Tensor_assoc z.val y.val x.val).symm)),
      homOfLE (le_of_eq (congrArg Fin4RightBiclosed.mk (fin4Tensor_assoc z.val y.val x.val))),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  leftUnitor x :=
    ⟨homOfLE (le_of_eq (congrArg Fin4RightBiclosed.mk (fin4Tensor_right_unit x.val))),
      homOfLE (le_of_eq (congrArg Fin4RightBiclosed.mk (fin4Tensor_right_unit x.val).symm)),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rightUnitor x :=
    ⟨homOfLE (le_of_eq (congrArg Fin4RightBiclosed.mk (fin4Tensor_left_unit x.val))),
      homOfLE (le_of_eq (congrArg Fin4RightBiclosed.mk (fin4Tensor_left_unit x.val).symm)),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- `Fin4RightBiclosed` is left-closed (`(x ⊗ -) ⊣ fin4Rhom`). -/
noncomputable instance instMonoidalClosedFin4RightBiclosed :
    MonoidalClosed Fin4RightBiclosed.{u} where
  closed x :=
    { rightAdj :=
        { obj z := ⟨fin4RhomFn x.val z.val⟩
          map f := homOfLE (fin4Rhom_mono f.le) }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv y z :=
            { toFun f := homOfLE ((fin4Tensor_right_le_iff x.val y.val z.val).1 f.le)
              invFun g := homOfLE ((fin4Tensor_right_le_iff x.val y.val z.val).2 g.le)
              left_inv _ := Subsingleton.elim _ _
              right_inv _ := Subsingleton.elim _ _ }
          homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
          homEquiv_naturality_right _ _ := Subsingleton.elim _ _ } }

/-- Right internal hom `[x, -]_R` for `Fin4RightBiclosed` (right adjoint to `- ⊗ x`), matching
`C(Y ⊗ X, Z) ≅ C(Y, [X, Z])` in `monad-presentations.tex:2277`. -/
def fin4RightHom (x : Fin4RightBiclosed.{u}) : Fin4RightBiclosed.{u} ⥤ Fin4RightBiclosed.{u} where
  obj z := ⟨fin4IhomFn x.val z.val⟩
  map f := homOfLE (fin4Ihom_mono f.le)

/-- Explicit adjunction `(- ⊗ x) ⊣ fin4RightHom x` on `Fin4RightBiclosed`. -/
noncomputable def fin4RightHomAdj (x : Fin4RightBiclosed.{u}) :
    MonoidalCategory.tensorRight x ⊣ fin4RightHom x :=
  Adjunction.mkOfHomEquiv
    { homEquiv y z :=
        { toFun f := homOfLE ((fin4Tensor_le_iff_le_ihom x.val y.val z.val).1 f.le)
          invFun g := homOfLE ((fin4Tensor_le_iff_le_ihom x.val y.val z.val).2 g.le)
          left_inv _ := Subsingleton.elim _ _
          right_inv _ := Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }

/-- Full inclusion `Fin4RightSub ⥤ Fin4RightBiclosed`. -/
def fin4RightSubIncl : Fin4RightSub.{u} ⥤ Fin4RightBiclosed.{u} where
  obj x := x.1
  map f := homOfLE f.le

instance instFullFin4RightSubIncl : fin4RightSubIncl.{u}.Full where
  map_surjective f := ⟨homOfLE f.le, Subsingleton.elim _ _⟩

instance instFaithfulFin4RightSubIncl : fin4RightSubIncl.{u}.Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- Reflector functor `Fin4RightBiclosed ⥤ Fin4RightSub` (`2 ↦ 3`, fixing `{0, 1, 3}`). -/
def fin4RightReflector : Fin4RightBiclosed.{u} ⥤ Fin4RightSub.{u} where
  obj x := ⟨⟨fin4ReflectFn x.val⟩, fin4Reflect_ne_two x.val⟩
  map f := homOfLE (fin4Reflect_mono f.le)

/-- `fin4RightReflector ⊣ fin4RightSubIncl`, exhibiting `Fin4RightSub` as a full reflective
subcategory of `Fin4RightBiclosed`. -/
def fin4RightSubReflectAdj : fin4RightReflector.{u} ⊣ fin4RightSubIncl.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv x y :=
        { toFun f := homOfLE ((fin4_le_reflect_iff x.val y.1.val y.2).1 f.le)
          invFun g := homOfLE ((fin4_le_reflect_iff x.val y.1.val y.2).2 g.le)
          left_inv _ := Subsingleton.elim _ _
          right_inv _ := Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }

/-- `CategoryTheory.Reflective` witness for `fin4RightSubIncl`. -/
instance instReflectiveFin4RightSubIncl : Reflective fin4RightSubIncl.{u} where
  L := fin4RightReflector.{u}
  adj := fin4RightSubReflectAdj.{u}

/-- Strict closure of `Fin4RightSub` under `fin4RightHom` (`[ι x, ι z]_R`). -/
theorem fin4RightSub_closed_under_rightHom (x z : Fin4RightSub.{u}) :
    fin4RightSubIncl.essImage ((fin4RightHom (fin4RightSubIncl.obj x)).obj
      (fin4RightSubIncl.obj z)) := by
  have hne : fin4IhomFn x.1.val z.1.val ≠ 2 := by
    rcases x with ⟨⟨x⟩, hx⟩; rcases z with ⟨⟨z⟩, hz⟩
    fin_cases x <;> fin_cases z <;> revert hx hz <;> decide
  exact ⟨⟨⟨fin4IhomFn x.1.val z.1.val⟩, hne⟩, ⟨Iso.refl _⟩⟩

/-- Mirror refutation: no monoidal structure on `Fin4RightSub` can have tensor product isomorphic
to `R(ι x ⊗ ι y)` for `fin4OpTensorFn` (even when `(- ⊗ X) ⊣ [X, -]_R` and `[C, D]_R ∈ C'`). -/
theorem not_exists_monoidalCategory_fin4RightSub_with_reflectiveTensor :
    ¬ ∃ (mc : MonoidalCategory Fin4RightSub.{u}),
      ∀ x y : Fin4RightSub.{u},
        Nonempty (mc.toMonoidalCategoryStruct.tensorObj x y ≅
          fin4RightReflector.obj (fin4RightSubIncl.obj x ⊗ fin4RightSubIncl.obj y)) := by
  rintro ⟨mc, htensor⟩
  let u : Fin4RightSub.{u} := mc.toMonoidalCategoryStruct.tensorUnit
  have iso_eq : ∀ a b : Fin4RightSub.{u}, Nonempty (a ≅ b) → a = b := by
    intro a b ⟨e⟩
    exact Subtype.ext (Fin4RightBiclosed.ext (le_antisymm e.hom.le e.inv.le))
  let x1 : Fin4RightSub.{u} := ⟨⟨1⟩, by decide⟩
  let x3 : Fin4RightSub.{u} := ⟨⟨3⟩, by decide⟩
  have h1 : fin4ReflectFn (fin4OpTensorFn u.1.val 1) = 1 := by
    obtain ⟨eT⟩ := htensor u x1
    exact congrArg (fun z : Fin4RightSub => z.1.val)
      (iso_eq _ _ ⟨eT.symm ≪≫ mc.toMonoidalCategoryStruct.leftUnitor x1⟩)
  have h2 : fin4ReflectFn (fin4OpTensorFn u.1.val 3) = 3 := by
    obtain ⟨eT⟩ := htensor u x3
    exact congrArg (fun z : Fin4RightSub => z.1.val)
      (iso_eq _ _ ⟨eT.symm ≪≫ mc.toMonoidalCategoryStruct.leftUnitor x3⟩)
  have h3 : fin4ReflectFn (fin4OpTensorFn 3 u.1.val) = 3 := by
    obtain ⟨eT⟩ := htensor x3 u
    exact congrArg (fun z : Fin4RightSub => z.1.val)
      (iso_eq _ _ ⟨eT.symm ≪≫ mc.toMonoidalCategoryStruct.rightUnitor x3⟩)
  have h4 : fin4ReflectFn (fin4OpTensorFn 1 u.1.val) = 1 := by
    obtain ⟨eT⟩ := htensor x1 u
    exact congrArg (fun z : Fin4RightSub => z.1.val)
      (iso_eq _ _ ⟨eT.symm ≪≫ mc.toMonoidalCategoryStruct.rightUnitor x1⟩)
  rcases u with ⟨⟨u⟩, hu⟩
  fin_cases u <;> revert hu h1 h2 h3 h4 <;> decide

end Papers.arxiv_2107_03880

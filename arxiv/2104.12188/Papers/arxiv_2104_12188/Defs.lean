module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Neal Broodryk, "Characterization of
   coextensive varieties of universal algebras II", arXiv:2104.12188,
   https://arxiv.org/abs/2104.12188. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Core Definitions for Coextensive Categories and Varieties of Universal Algebras

Shared categorical and universal-algebraic definitions for D. N. Broodryk, *Characterization of
coextensive varieties of universal algebras II* (`arXiv:2104.12188`).

## Main declarations

* `Papers.arxiv_2104_12188.underProdFunctor`: canonical coslice product functor
  `Under X × Under Y ⥤ Under (X ⨯ Y)` sending `(f, g)` to `f × g`.
* `Papers.arxiv_2104_12188.IsCoextensive`, `Papers.arxiv_2104_12188.CoextensivityForHom`,
  `Papers.arxiv_2104_12188.CoextensivityAt`, `Papers.arxiv_2104_12188.IsLeftCoextensive`,
  `Papers.arxiv_2104_12188.IsRightCoextensive`,
  `Papers.arxiv_2104_12188.HasCoUniversalProducts`,
  `Papers.arxiv_2104_12188.HasCoDisjointProducts`: categorical coextensivity conditions from
  Section 1.
* `Papers.arxiv_2104_12188.DiagonalisingTerm`,
  `Papers.arxiv_2104_12188.DiagonalisingTerm.HoldsIn`,
  `Papers.arxiv_2104_12188.SatisfiesDiagonalisingTerm`,
  `Papers.arxiv_2104_12188.HasDiagonalisingTerm`: syntactic diagonalising terms for equational
  varieties.
* `Papers.arxiv_2104_12188.varietyInitial`, `Papers.arxiv_2104_12188.varietyFree`,
  `Papers.arxiv_2104_12188.diagramSixLeftProj`, `Papers.arxiv_2104_12188.diagramSixRightProj`,
  `Papers.arxiv_2104_12188.etaHom`, `Papers.arxiv_2104_12188.deltaMap`: Diagram (6)
  free-algebra pushout projections, comparison morphism `η_X`, and diagonalising section `δ_X`.

## Source correspondence

* `coextensive.tex` (`arXiv:2104.12188`):
  - Section 1 (`coextensive.tex:63–236`): `underProdFunctor`, `IsCoextensive`,
    `CoextensivityForHom`, `CoextensivityAt`, `IsLeftCoextensive`, `IsRightCoextensive`,
    `HasCoUniversalProducts`, `HasCoDisjointProducts`.
  - Section 2 (`coextensive.tex:283–326`): `DiagonalisingTerm`, `SatisfiesDiagonalisingTerm`,
    `HasDiagonalisingTerm`, `varietyInitial`, `varietyFree`, `diagramSixLeftProj`,
    `diagramSixRightProj`, `etaHom`, `deltaMap`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 3 items).
-/

public section

namespace Papers.arxiv_2104_12188

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language

/-! ### Section 1: Categorical Coextensivity Definitions -/

section CategoricalDefs

universe v u

/-- The canonical coslice product functor `× : X/C × Y/C ⥤ (X ⨯ Y)/C` sending a pair of morphisms
`(f : X ⟶ A, g : Y ⟶ B)` to `prod.map f g : X ⨯ Y ⟶ A ⨯ B`. -/
@[expose] noncomputable def underProdFunctor (C : Type u) [Category.{v} C] [HasBinaryProducts C]
    (X Y : C) : Under X × Under Y ⥤ Under (X ⨯ Y) where
  obj p := Under.mk (Limits.prod.map p.1.hom p.2.hom)
  map {p q} φ := Under.homMk (Limits.prod.map φ.1.right φ.2.right) (by
    simp only [Under.mk_right, Under.mk_hom, Limits.prod.map_map, Under.w])
  map_id p := by
    ext
    simp
  map_comp f g := by
    ext
    simp [Limits.prod.map_map]

@[simp, grind =]
theorem underProdFunctor_obj_right {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : C) (p : Under X × Under Y) :
    ((underProdFunctor C X Y).obj p).right = (p.1.right ⨯ p.2.right) := by
  rfl

@[simp, grind =]
theorem underProdFunctor_obj_hom {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : C) (p : Under X × Under Y) :
    ((underProdFunctor C X Y).obj p).hom = Limits.prod.map p.1.hom p.2.hom := by
  rfl

@[simp, grind =]
theorem underProdFunctor_map_right {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : C) {p q : Under X × Under Y} (φ : p ⟶ q) :
    ((underProdFunctor C X Y).map φ).right = Limits.prod.map φ.1.right φ.2.right := by
  rfl

/-- A category `C` with finite products is coextensive if for all objects `X, Y : C`, the canonical
coslice product functor `underProdFunctor C X Y : Under X × Under Y ⥤ Under (X ⨯ Y)` is an
equivalence of categories (`coextensive.tex:60, 65`). -/
def IsCoextensive (C : Type u) [Category.{v} C] [HasFiniteProducts C] : Prop :=
  ∀ X Y : C, (underProdFunctor C X Y).IsEquivalence

theorem isCoextensive_def (C : Type u) [Category.{v} C] [HasFiniteProducts C] :
    IsCoextensive C = ∀ X Y : C, (underProdFunctor C X Y).IsEquivalence := by
  rfl

@[simp, grind =]
theorem isCoextensive_iff (C : Type u) [Category.{v} C] [HasFiniteProducts C] :
    IsCoextensive C ↔ ∀ X Y : C, (underProdFunctor C X Y).IsEquivalence := by
  rfl

/-- The diagram coextensivity condition along a fixed morphism `h : X ⨯ Y ⟶ Z`
(`coextensive.tex:145–165`, Diagram 3): for every commutative double square with top projections
`X ← X ⨯ Y → Y` and bottom span `A' ← Z → B'`, the bottom row is a binary product cone if and only
if both squares are pushouts. -/
def CoextensivityForHom {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {X Y Z : C} (h : X ⨯ Y ⟶ Z) : Prop :=
  ∀ ⦃A' B' : C⦄ (f : X ⟶ A') (g : Y ⟶ B') (p₁ : Z ⟶ A') (p₂ : Z ⟶ B'),
    Limits.prod.fst ≫ f = h ≫ p₁ →
    Limits.prod.snd ≫ g = h ≫ p₂ →
    (Nonempty (IsLimit (BinaryFan.mk p₁ p₂)) ↔
      IsPushout Limits.prod.fst h f p₁ ∧ IsPushout Limits.prod.snd h g p₂)

theorem coextensivityForHom_def {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {X Y Z : C} (h : X ⨯ Y ⟶ Z) :
    CoextensivityForHom h =
      ∀ ⦃A' B' : C⦄ (f : X ⟶ A') (g : Y ⟶ B') (p₁ : Z ⟶ A') (p₂ : Z ⟶ B'),
        Limits.prod.fst ≫ f = h ≫ p₁ →
        Limits.prod.snd ≫ g = h ≫ p₂ →
        (Nonempty (IsLimit (BinaryFan.mk p₁ p₂)) ↔
          IsPushout Limits.prod.fst h f p₁ ∧ IsPushout Limits.prod.snd h g p₂) := by
  rfl

@[simp, grind =]
theorem coextensivityForHom_iff {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {X Y Z : C} {h : X ⨯ Y ⟶ Z} :
    CoextensivityForHom h ↔
      ∀ ⦃A' B' : C⦄ (f : X ⟶ A') (g : Y ⟶ B') (p₁ : Z ⟶ A') (p₂ : Z ⟶ B'),
        Limits.prod.fst ≫ f = h ≫ p₁ →
        Limits.prod.snd ≫ g = h ≫ p₂ →
        (Nonempty (IsLimit (BinaryFan.mk p₁ p₂)) ↔
          IsPushout Limits.prod.fst h f p₁ ∧ IsPushout Limits.prod.snd h g p₂) := by
  rfl

/-- A category `C` satisfies the coextensivity condition for objects `X` and `Y` if
`CoextensivityForHom h` holds for every morphism `h : X ⨯ Y ⟶ Z` (`coextensive.tex:165`). -/
def CoextensivityAt (C : Type u) [Category.{v} C] [HasBinaryProducts C] (X Y : C) : Prop :=
  ∀ ⦃Z : C⦄ (h : X ⨯ Y ⟶ Z), CoextensivityForHom h

theorem coextensivityAt_def (C : Type u) [Category.{v} C] [HasBinaryProducts C] (X Y : C) :
    CoextensivityAt C X Y = ∀ ⦃Z : C⦄ (h : X ⨯ Y ⟶ Z), CoextensivityForHom h := by
  rfl

@[simp, grind =]
theorem coextensivityAt_iff {C : Type u} [Category.{v} C] [HasBinaryProducts C] {X Y : C} :
    CoextensivityAt C X Y ↔ ∀ ⦃Z : C⦄ (h : X ⨯ Y ⟶ Z), CoextensivityForHom h := by
  rfl

/-- A category `C` is left coextensive (`coextensive.tex:210, 214`) if in every commutative
diagram over `X ← X ⨯ Y → Y`, whenever the bottom row `A' ← Z → B'` is a product diagram, both
squares are pushouts. -/
def IsLeftCoextensive (C : Type u) [Category.{v} C] [HasBinaryProducts C] : Prop :=
  ∀ ⦃X Y A' Z B' : C⦄ (f : X ⟶ A') (h : X ⨯ Y ⟶ Z) (g : Y ⟶ B')
    (p₁ : Z ⟶ A') (p₂ : Z ⟶ B'),
    Limits.prod.fst ≫ f = h ≫ p₁ →
    Limits.prod.snd ≫ g = h ≫ p₂ →
    Nonempty (IsLimit (BinaryFan.mk p₁ p₂)) →
    IsPushout Limits.prod.fst h f p₁ ∧ IsPushout Limits.prod.snd h g p₂

theorem isLeftCoextensive_def (C : Type u) [Category.{v} C] [HasBinaryProducts C] :
    IsLeftCoextensive C =
      ∀ ⦃X Y A' Z B' : C⦄ (f : X ⟶ A') (h : X ⨯ Y ⟶ Z) (g : Y ⟶ B')
        (p₁ : Z ⟶ A') (p₂ : Z ⟶ B'),
        Limits.prod.fst ≫ f = h ≫ p₁ →
        Limits.prod.snd ≫ g = h ≫ p₂ →
        Nonempty (IsLimit (BinaryFan.mk p₁ p₂)) →
        IsPushout Limits.prod.fst h f p₁ ∧ IsPushout Limits.prod.snd h g p₂ := by
  rfl

@[simp, grind =]
theorem isLeftCoextensive_iff (C : Type u) [Category.{v} C] [HasBinaryProducts C] :
    IsLeftCoextensive C ↔
      ∀ ⦃X Y A' Z B' : C⦄ (f : X ⟶ A') (h : X ⨯ Y ⟶ Z) (g : Y ⟶ B')
        (p₁ : Z ⟶ A') (p₂ : Z ⟶ B'),
        Limits.prod.fst ≫ f = h ≫ p₁ →
        Limits.prod.snd ≫ g = h ≫ p₂ →
        Nonempty (IsLimit (BinaryFan.mk p₁ p₂)) →
        IsPushout Limits.prod.fst h f p₁ ∧ IsPushout Limits.prod.snd h g p₂ := by
  rfl

/-- A category `C` with finite products is right coextensive (`coextensive.tex:211, 214`, also
called having co-universal products) if pushouts along binary product projections exist and in every
commutative diagram over `X ← X ⨯ Y → Y`, whenever both squares are pushouts, the bottom row is a
product diagram. -/
def IsRightCoextensive (C : Type u) [Category.{v} C] [HasFiniteProducts C] : Prop :=
  (∀ {X Y Z : C} (h : X ⨯ Y ⟶ Z), HasPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h) ∧
  ∀ ⦃X Y A' Z B' : C⦄ (f : X ⟶ A') (h : X ⨯ Y ⟶ Z) (g : Y ⟶ B')
    (p₁ : Z ⟶ A') (p₂ : Z ⟶ B'),
    IsPushout Limits.prod.fst h f p₁ →
    IsPushout Limits.prod.snd h g p₂ →
    Nonempty (IsLimit (BinaryFan.mk p₁ p₂))

theorem isRightCoextensive_def (C : Type u) [Category.{v} C] [HasFiniteProducts C] :
    IsRightCoextensive C =
      ((∀ {X Y Z : C} (h : X ⨯ Y ⟶ Z), HasPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h) ∧
      ∀ ⦃X Y A' Z B' : C⦄ (f : X ⟶ A') (h : X ⨯ Y ⟶ Z) (g : Y ⟶ B')
        (p₁ : Z ⟶ A') (p₂ : Z ⟶ B'),
        IsPushout Limits.prod.fst h f p₁ →
        IsPushout Limits.prod.snd h g p₂ →
        Nonempty (IsLimit (BinaryFan.mk p₁ p₂))) := by
  rfl

@[simp, grind =]
theorem isRightCoextensive_iff (C : Type u) [Category.{v} C] [HasFiniteProducts C] :
    IsRightCoextensive C ↔
      (∀ {X Y Z : C} (h : X ⨯ Y ⟶ Z), HasPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h) ∧
      ∀ ⦃X Y A' Z B' : C⦄ (f : X ⟶ A') (h : X ⨯ Y ⟶ Z) (g : Y ⟶ B')
        (p₁ : Z ⟶ A') (p₂ : Z ⟶ B'),
        IsPushout Limits.prod.fst h f p₁ →
        IsPushout Limits.prod.snd h g p₂ →
        Nonempty (IsLimit (BinaryFan.mk p₁ p₂)) := by
  rfl

/-- Having co-universal products is synonymous with right coextensivity (`coextensive.tex:217`). -/
def HasCoUniversalProducts (C : Type u) [Category.{v} C] [HasFiniteProducts C] : Prop :=
  IsRightCoextensive C

theorem hasCoUniversalProducts_def (C : Type u) [Category.{v} C] [HasFiniteProducts C] :
    HasCoUniversalProducts C = IsRightCoextensive C := by
  rfl

@[simp, grind =]
theorem hasCoUniversalProducts_iff (C : Type u) [Category.{v} C] [HasFiniteProducts C] :
    HasCoUniversalProducts C ↔ IsRightCoextensive C := by
  rfl

/-- A category `C` with finite products has co-disjoint products (`coextensive.tex:218–232`,
Diagram 5) if all binary product projections are epimorphisms and for all `X, Y : C`, the square
from `X ⨯ Y` to `X` and `Y` over the terminal object `⊤_ C` is a pushout. -/
def HasCoDisjointProducts (C : Type u) [Category.{v} C] [HasFiniteProducts C] : Prop :=
  (∀ X Y : C, Epi (Limits.prod.fst : X ⨯ Y ⟶ X) ∧ Epi (Limits.prod.snd : X ⨯ Y ⟶ Y)) ∧
  ∀ X Y : C, IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) (Limits.prod.snd : X ⨯ Y ⟶ Y)
    (terminal.from X) (terminal.from Y)

theorem hasCoDisjointProducts_def (C : Type u) [Category.{v} C] [HasFiniteProducts C] :
    HasCoDisjointProducts C =
      ((∀ X Y : C, Epi (Limits.prod.fst : X ⨯ Y ⟶ X) ∧ Epi (Limits.prod.snd : X ⨯ Y ⟶ Y)) ∧
      ∀ X Y : C, IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) (Limits.prod.snd : X ⨯ Y ⟶ Y)
        (terminal.from X) (terminal.from Y)) := by
  rfl

@[simp, grind =]
theorem hasCoDisjointProducts_iff (C : Type u) [Category.{v} C] [HasFiniteProducts C] :
    HasCoDisjointProducts C ↔
      (∀ X Y : C, Epi (Limits.prod.fst : X ⨯ Y ⟶ X) ∧ Epi (Limits.prod.snd : X ⨯ Y ⟶ Y)) ∧
      ∀ X Y : C, IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) (Limits.prod.snd : X ⨯ Y ⟶ Y)
        (terminal.from X) (terminal.from Y) := by
  rfl

end CategoricalDefs

/-! ### Section 2: Diagonalising Terms and Diagram (6) on Varieties -/

section UniversalAlgebraDefs

universe u v w

/-- A syntactic diagonalising term datum over a first-order language `L`
(`coextensive.tex:312–326`): an integer `k ≥ 1`, a `(2 + k)`-ary term `t(x, y, z₁, …, zₖ)` indexed
by `Fin 2 ⊕ Fin k`, and two `k`-tuples of closed constant terms `e₁, …, eₖ` and `e₁', …, eₖ'`. -/
structure DiagonalisingTerm (L : Language.{u, v}) : Type u where
  /-- Number `k ≥ 1` of constant-term parameters. -/
  k : ℕ
  /-- Positivity constraint `1 ≤ k` (`coextensive.tex:312`). -/
  k_pos : 1 ≤ k
  /-- The `(k + 2)`-ary term `t(x, y, z₁, …, zₖ)` on variables `Fin 2 ⊕ Fin k`. -/
  term : L.Term (Fin 2 ⊕ Fin k)
  /-- First `k`-tuple of closed constant terms `e₁, …, eₖ`. -/
  leftConst : Fin k → L.Term Empty
  /-- Second `k`-tuple of closed constant terms `e₁', …, eₖ'`. -/
  rightConst : Fin k → L.Term Empty

namespace DiagonalisingTerm

variable {L : Language.{u, v}}

/-- Evaluating `dt.term` in an `L`-structure `M` on `x, y : M` and parameter tuple
`z : Fin dt.k → M`. -/
def eval (dt : DiagonalisingTerm L) {M : Type w} [L.Structure M]
    (x y : M) (z : Fin dt.k → M) : M :=
  dt.term.realize (Sum.elim ![x, y] z)

theorem eval_def (dt : DiagonalisingTerm L) {M : Type w} [L.Structure M]
    (x y : M) (z : Fin dt.k → M) :
    dt.eval x y z = dt.term.realize (Sum.elim ![x, y] z) := by
  rfl

/-- Realization of `dt.leftConst i` in an `L`-structure `M`. -/
def leftVal (dt : DiagonalisingTerm L) (M : Type w) [L.Structure M] (i : Fin dt.k) : M :=
  (dt.leftConst i).realize Empty.elim

theorem leftVal_def (dt : DiagonalisingTerm L) (M : Type w) [L.Structure M] (i : Fin dt.k) :
    dt.leftVal M i = (dt.leftConst i).realize Empty.elim := by
  rfl

/-- Realization of `dt.rightConst i` in an `L`-structure `M`. -/
def rightVal (dt : DiagonalisingTerm L) (M : Type w) [L.Structure M] (i : Fin dt.k) : M :=
  (dt.rightConst i).realize Empty.elim

theorem rightVal_def (dt : DiagonalisingTerm L) (M : Type w) [L.Structure M] (i : Fin dt.k) :
    dt.rightVal M i = (dt.rightConst i).realize Empty.elim := by
  rfl

/-- `dt` holds in `M` if `t(x, y, e₁, …, eₖ) = x` and `t(x, y, e₁', …, eₖ') = y` for all
`x, y : M` (`coextensive.tex:314–315`). -/
def HoldsIn (dt : DiagonalisingTerm L) (M : Type w) [L.Structure M] : Prop :=
  (∀ x y : M, dt.eval x y (dt.leftVal M) = x) ∧
  (∀ x y : M, dt.eval x y (dt.rightVal M) = y)

theorem holdsIn_def (dt : DiagonalisingTerm L) (M : Type w) [L.Structure M] :
    dt.HoldsIn M =
      ((∀ x y : M, dt.eval x y (dt.leftVal M) = x) ∧
       (∀ x y : M, dt.eval x y (dt.rightVal M) = y)) := by
  rfl

@[simp, grind =]
theorem holdsIn_iff (dt : DiagonalisingTerm L) (M : Type w) [L.Structure M] :
    dt.HoldsIn M ↔
      (∀ x y : M, dt.eval x y (dt.leftVal M) = x) ∧
      (∀ x y : M, dt.eval x y (dt.rightVal M) = y) := by
  rfl

theorem HoldsIn.eval_left {dt : DiagonalisingTerm L} {M : Type w} [L.Structure M]
    (h : dt.HoldsIn M) (x y : M) : dt.eval x y (dt.leftVal M) = x :=
  h.1 x y

theorem HoldsIn.eval_right {dt : DiagonalisingTerm L} {M : Type w} [L.Structure M]
    (h : dt.HoldsIn M) (x y : M) : dt.eval x y (dt.rightVal M) = y :=
  h.2 x y

/-- Every `L`-homomorphism commutes with `DiagonalisingTerm.leftVal`. -/
@[simp]
theorem map_leftVal {M : Type w} {N : Type*} [L.Structure M] [L.Structure N]
    (dt : DiagonalisingTerm L) (φ : M →[L] N) (i : Fin dt.k) :
    φ (dt.leftVal M i) = dt.leftVal N i := by
  simp only [leftVal_def, ← HomClass.realize_term φ]
  congr 1
  funext e
  exact e.elim

/-- Every `L`-homomorphism commutes with `DiagonalisingTerm.rightVal`. -/
@[simp]
theorem map_rightVal {M : Type w} {N : Type*} [L.Structure M] [L.Structure N]
    (dt : DiagonalisingTerm L) (φ : M →[L] N) (i : Fin dt.k) :
    φ (dt.rightVal M i) = dt.rightVal N i := by
  simp only [rightVal_def, ← HomClass.realize_term φ]
  congr 1
  funext e
  exact e.elim

/-- Every `L`-homomorphism commutes with `DiagonalisingTerm.eval`. -/
theorem map_eval {M : Type w} {N : Type*} [L.Structure M] [L.Structure N]
    (dt : DiagonalisingTerm L) (φ : M →[L] N) (x y : M) (z : Fin dt.k → M) :
    φ (dt.eval x y z) = dt.eval (φ x) (φ y) (φ ∘ z) := by
  simp only [eval_def, ← HomClass.realize_term φ]
  congr 1
  funext s
  cases s with
  | inl j => fin_cases j <;> rfl
  | inr i => rfl

/-- Evaluating `dt.eval` in a binary product `M × N` computes `dt.eval` coordinatewise. -/
@[simp]
theorem eval_prod {M : Type w} {N : Type*} [L.Structure M] [L.Structure N]
    (dt : DiagonalisingTerm L) (x y : M × N) (z : Fin dt.k → M × N) :
    dt.eval x y z = (dt.eval x.1 y.1 (Prod.fst ∘ z), dt.eval x.2 y.2 (Prod.snd ∘ z)) := by
  ext
  · exact dt.map_eval (Language.Hom.fst L M N) x y z
  · exact dt.map_eval (Language.Hom.snd L M N) x y z

/-- Any `L`-structure over a language possessing a `DiagonalisingTerm` is nonempty (`k ≥ 1`). -/
theorem nonempty_of_term (dt : DiagonalisingTerm L) (M : Type w) [L.Structure M] :
    Nonempty M :=
  ⟨dt.leftVal M ⟨0, dt.k_pos⟩⟩

end DiagonalisingTerm

/-- A variety `V` satisfies a diagonalising term `dt` if `dt.HoldsIn M` holds for every model `M`
of `V` in `Type u` (which transfers to all carrier universes via `freeObj`). -/
def SatisfiesDiagonalisingTerm {L : Language.{u, v}} (V : L.Variety)
    (dt : DiagonalisingTerm L) : Prop :=
  ∀ (M : Type u) [L.Structure M], V.Models M → dt.HoldsIn M

theorem satisfiesDiagonalisingTerm_def {L : Language.{u, v}} (V : L.Variety)
    (dt : DiagonalisingTerm L) :
    SatisfiesDiagonalisingTerm V dt =
      ∀ (M : Type u) [L.Structure M], V.Models M → dt.HoldsIn M := by
  rfl

@[simp, grind =]
theorem satisfiesDiagonalisingTerm_iff {L : Language.{u, v}} {V : L.Variety}
    {dt : DiagonalisingTerm L} :
    SatisfiesDiagonalisingTerm V dt ↔
      ∀ (M : Type u) [L.Structure M], V.Models M → dt.HoldsIn M := by
  rfl

/-- Universe-polymorphic transfer of `SatisfiesDiagonalisingTerm` to any carrier universe `w`. -/
theorem SatisfiesDiagonalisingTerm.holdsIn {L : Language.{u, v}} {V : L.Variety}
    {dt : DiagonalisingTerm L} (h : SatisfiesDiagonalisingTerm V dt)
    (M : Type w) [L.Structure M] (hM : V.Models M) : dt.HoldsIn M := by
  let Q := V.toQuasivariety
  let F2 := Q.freeObj (Fin 2)
  have hF2 : dt.HoldsIn F2 := h F2 ((V.toQuasivariety_models_iff F2).mp F2.models)
  let B : Quasivariety.ModelCat.{u, v, w} Q := ⟨M, (V.toQuasivariety_models_iff M).mpr hM⟩
  let g0 := Q.freeVar (Fin 2) 0
  let g1 := Q.freeVar (Fin 2) 1
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · let φ : F2 →[L] B := Quasivariety.freeLift (B := B) ![x, y]
    have h0 := congrArg φ (hF2.eval_left g0 g1)
    have hcomp : φ ∘ dt.leftVal F2 = dt.leftVal M := funext (dt.map_leftVal φ)
    rwa [dt.map_eval, hcomp, Quasivariety.freeLift_freeVar (B := B) ![x, y] 0,
      Quasivariety.freeLift_freeVar (B := B) ![x, y] 1] at h0
  · let φ : F2 →[L] B := Quasivariety.freeLift (B := B) ![x, y]
    have h0 := congrArg φ (hF2.eval_right g0 g1)
    have hcomp : φ ∘ dt.rightVal F2 = dt.rightVal M := funext (dt.map_rightVal φ)
    rwa [dt.map_eval, hcomp, Quasivariety.freeLift_freeVar (B := B) ![x, y] 0,
      Quasivariety.freeLift_freeVar (B := B) ![x, y] 1] at h0

/-- A variety `V` has a diagonalising term if `SatisfiesDiagonalisingTerm V dt` holds for some
`dt : DiagonalisingTerm L` (`coextensive.tex:326`). -/
def HasDiagonalisingTerm {L : Language.{u, v}} (V : L.Variety) : Prop :=
  ∃ dt : DiagonalisingTerm L, SatisfiesDiagonalisingTerm V dt

theorem hasDiagonalisingTerm_def {L : Language.{u, v}} (V : L.Variety) :
    HasDiagonalisingTerm V = ∃ dt : DiagonalisingTerm L, SatisfiesDiagonalisingTerm V dt := by
  rfl

@[simp, grind =]
theorem hasDiagonalisingTerm_iff {L : Language.{u, v}} {V : L.Variety} :
    HasDiagonalisingTerm V ↔ ∃ dt : DiagonalisingTerm L, SatisfiesDiagonalisingTerm V dt := by
  rfl

section FreeObjects

variable {L : Language.{u, v}}

/-- The initial algebra `F(∅)` in `Variety.ModelCat.{u, v, max u w} V`. -/
abbrev varietyInitial (V : L.Variety) : Variety.ModelCat.{u, v, max u w} V :=
  V.toQuasivariety.freeObj PEmpty.{w + 1}

theorem varietyInitial_def (V : L.Variety) :
    varietyInitial.{u, v, w} V = V.toQuasivariety.freeObj PEmpty.{w + 1} := by
  rfl

/-- Initiality of `varietyInitial V` in `Variety.ModelCat.{u, v, max u w} V`. -/
def isInitialVarietyInitial (V : L.Variety) : IsInitial (varietyInitial.{u, v, w} V) :=
  V.toQuasivariety.isInitialFreeEmpty

/-- The binary product `F(∅) ⨯ F(∅)` in `Variety.ModelCat.{u, v, max u w} V`. -/
noncomputable abbrev varietyInitialSq (V : L.Variety) : Variety.ModelCat.{u, v, max u w} V :=
  varietyInitial.{u, v, w} V ⨯ varietyInitial.{u, v, w} V

/-- The free `V`-algebra `F(X)` on a generator type `X : Type (max u w)` in
`Variety.ModelCat.{u, v, max u w} V`. -/
abbrev varietyFree (V : L.Variety) (X : Type (max u w)) : Variety.ModelCat.{u, v, max u w} V :=
  V.toQuasivariety.freeObj X

theorem varietyFree_def (V : L.Variety) (X : Type (max u w)) :
    varietyFree V X = V.toQuasivariety.freeObj X := by
  rfl

/-- Generator insertion `X → varietyFree V X`. -/
def varietyFreeVar (V : L.Variety) (X : Type (max u w)) (x : X) : varietyFree V X :=
  V.toQuasivariety.freeVar X x

theorem varietyFreeVar_def (V : L.Variety) (X : Type (max u w)) (x : X) :
    varietyFreeVar V X x = V.toQuasivariety.freeVar X x := by
  rfl

end FreeObjects

section DiagramSix

variable {L : Language.{u, v}} [L.IsAlgebraic]

/-- The central object `F(X) ⨿ (F(∅) ⨯ F(∅))` of Diagram (6) (`coextensive.tex:291`). -/
noncomputable abbrev diagramSixObj (V : L.Variety) (X : Type (max u w)) :
    Variety.ModelCat.{u, v, max u w} V :=
  varietyFree V X ⨿ varietyInitialSq.{u, v, w} V

/-- Left projection `[id, π₁]` of Diagram (6) (`coextensive.tex:286–307`):
`F(X) ⨿ (F(∅) ⨯ F(∅)) ⟶ F(X)`. -/
noncomputable def diagramSixLeftProj (V : L.Variety) (X : Type (max u w)) :
    diagramSixObj V X ⟶ varietyFree V X :=
  coprod.desc (𝟙 (varietyFree V X))
    (Limits.prod.fst ≫ (isInitialVarietyInitial.{u, v, w} V).to (varietyFree V X))

@[simp, reassoc]
theorem inl_diagramSixLeftProj (V : L.Variety) (X : Type (max u w)) :
    coprod.inl ≫ diagramSixLeftProj V X = 𝟙 (varietyFree V X) :=
  coprod.inl_desc _ _

@[simp, reassoc]
theorem inr_diagramSixLeftProj (V : L.Variety) (X : Type (max u w)) :
    coprod.inr ≫ diagramSixLeftProj V X =
      Limits.prod.fst ≫ (isInitialVarietyInitial.{u, v, w} V).to (varietyFree V X) :=
  coprod.inr_desc _ _

/-- Right projection `[id, π₂]` of Diagram (6) (`coextensive.tex:286–307`):
`F(X) ⨿ (F(∅) ⨯ F(∅)) ⟶ F(X)`. -/
noncomputable def diagramSixRightProj (V : L.Variety) (X : Type (max u w)) :
    diagramSixObj V X ⟶ varietyFree V X :=
  coprod.desc (𝟙 (varietyFree V X))
    (Limits.prod.snd ≫ (isInitialVarietyInitial.{u, v, w} V).to (varietyFree V X))

@[simp, reassoc]
theorem inl_diagramSixRightProj (V : L.Variety) (X : Type (max u w)) :
    coprod.inl ≫ diagramSixRightProj V X = 𝟙 (varietyFree V X) :=
  coprod.inl_desc _ _

@[simp, reassoc]
theorem inr_diagramSixRightProj (V : L.Variety) (X : Type (max u w)) :
    coprod.inr ≫ diagramSixRightProj V X =
      Limits.prod.snd ≫ (isInitialVarietyInitial.{u, v, w} V).to (varietyFree V X) :=
  coprod.inr_desc _ _

/-- The canonical comparison morphism `η_X : F(X) ⨿ (F(∅) ⨯ F(∅)) ⟶ F(X) ⨯ F(X)` in Diagram (6)
(`coextensive.tex:304, 310`). -/
noncomputable def etaHom (V : L.Variety) (X : Type (max u w)) :
    diagramSixObj V X ⟶ (varietyFree V X ⨯ varietyFree V X : Variety.ModelCat.{u, v, max u w} V) :=
  Limits.prod.lift (diagramSixLeftProj V X) (diagramSixRightProj V X)

@[simp, reassoc]
theorem etaHom_fst (V : L.Variety) (X : Type (max u w)) :
    etaHom V X ≫ Limits.prod.fst = diagramSixLeftProj V X :=
  Limits.prod.lift_fst _ _

@[simp, reassoc]
theorem etaHom_snd (V : L.Variety) (X : Type (max u w)) :
    etaHom V X ≫ Limits.prod.snd = diagramSixRightProj V X :=
  Limits.prod.lift_snd _ _

end DiagramSix

section InitialConstPair

variable {L : Language.{u, v}}

/-- Pair of closed constant realizations `(eᵢ, eᵢ')` inside the categorical binary product
`varietyInitial V ⨯ varietyInitial V`. -/
noncomputable def initialConstPair (V : L.Variety) (dt : DiagonalisingTerm L) (i : Fin dt.k) :
    (varietyInitialSq.{u, v, w} V).carrier :=
  let F₀ := varietyInitial.{u, v, w} V
  let P : Variety.ModelCat.{u, v, max u w} V :=
    Quasivariety.ModelCat.of V.toQuasivariety (F₀.carrier × F₀.carrier) (F₀.models.prod F₀.models)
  let liftP : P ⟶ varietyInitialSq.{u, v, w} V :=
    Limits.prod.lift (Quasivariety.ModelCat.ofHom (Language.Hom.fst L F₀.carrier F₀.carrier))
      (Quasivariety.ModelCat.ofHom (Language.Hom.snd L F₀.carrier F₀.carrier))
  liftP.hom (dt.leftVal F₀.carrier i, dt.rightVal F₀.carrier i)

@[simp]
theorem fst_initialConstPair (V : L.Variety) (dt : DiagonalisingTerm L) (i : Fin dt.k) :
    (Limits.prod.fst : varietyInitialSq.{u, v, w} V ⟶ varietyInitial.{u, v, w} V).hom
        (initialConstPair.{u, v, w} V dt i) =
      dt.leftVal (varietyInitial.{u, v, w} V).carrier i := by
  let F₀ := varietyInitial.{u, v, w} V
  let P : Variety.ModelCat.{u, v, max u w} V :=
    Quasivariety.ModelCat.of V.toQuasivariety (F₀.carrier × F₀.carrier) (F₀.models.prod F₀.models)
  let fstP : P ⟶ F₀ := Quasivariety.ModelCat.ofHom (Language.Hom.fst L F₀.carrier F₀.carrier)
  let sndP : P ⟶ F₀ := Quasivariety.ModelCat.ofHom (Language.Hom.snd L F₀.carrier F₀.carrier)
  let pair : P.carrier := (dt.leftVal F₀.carrier i, dt.rightVal F₀.carrier i)
  exact Quasivariety.ModelCat.congr_hom (Limits.prod.lift_fst fstP sndP) pair

@[simp]
theorem snd_initialConstPair (V : L.Variety) (dt : DiagonalisingTerm L) (i : Fin dt.k) :
    (Limits.prod.snd : varietyInitialSq.{u, v, w} V ⟶ varietyInitial.{u, v, w} V).hom
        (initialConstPair.{u, v, w} V dt i) =
      dt.rightVal (varietyInitial.{u, v, w} V).carrier i := by
  let F₀ := varietyInitial.{u, v, w} V
  let P : Variety.ModelCat.{u, v, max u w} V :=
    Quasivariety.ModelCat.of V.toQuasivariety (F₀.carrier × F₀.carrier) (F₀.models.prod F₀.models)
  let fstP : P ⟶ F₀ := Quasivariety.ModelCat.ofHom (Language.Hom.fst L F₀.carrier F₀.carrier)
  let sndP : P ⟶ F₀ := Quasivariety.ModelCat.ofHom (Language.Hom.snd L F₀.carrier F₀.carrier)
  let pair : P.carrier := (dt.leftVal F₀.carrier i, dt.rightVal F₀.carrier i)
  exact Quasivariety.ModelCat.congr_hom (Limits.prod.lift_snd fstP sndP) pair

end InitialConstPair

section DeltaMap

variable {L : Language.{u, v}} [L.IsAlgebraic]

/-- The map `δ_X : F(X) × F(X) → F(X) ⨿ (F(∅) ⨯ F(∅))` induced by a diagonalising term `dt`,
sending `(x, y)` to `t(inl x, inl y, inr (e₁, e₁'), …, inr (eₖ, eₖ'))` (`coextensive.tex:326`). -/
noncomputable def deltaMap (V : L.Variety) (dt : DiagonalisingTerm L) (X : Type (max u w))
    (p : (varietyFree V X).carrier × (varietyFree V X).carrier) :
    (diagramSixObj V X).carrier :=
  dt.eval ((coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom p.1)
    ((coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom p.2)
    (fun i ↦ (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X).hom
      (initialConstPair.{u, v, w} V dt i))

theorem deltaMap_def (V : L.Variety) (dt : DiagonalisingTerm L) (X : Type (max u w))
    (p : (varietyFree V X).carrier × (varietyFree V X).carrier) :
    deltaMap V dt X p =
      dt.eval ((coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom p.1)
        ((coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom p.2)
        (fun i ↦ (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X).hom
          (initialConstPair.{u, v, w} V dt i)) := by
  rfl

end DeltaMap

end UniversalAlgebraDefs

end Papers.arxiv_2104_12188

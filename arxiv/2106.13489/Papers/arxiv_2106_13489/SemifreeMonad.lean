module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Petrişan, Ralph Sarkis,
   "Semialgebras and Weak Distributive Laws", arXiv:2106.13489,
   https://arxiv.org/abs/2106.13489, DOI: https://doi.org/10.4204/EPTCS.351.14. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monad.Semialgebra
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# The Semifree Monad and Monadic Characterization of Semialgebras

This module formalizes Section 3 (`semifree.tex`) and the monad-morphism inclusion remark of
Section 6 (`conclusion.tex`) of Petrişan and Sarkis (`arXiv:2106.13489`), constructing for any
monad `M : Monad C` on a category `C` with binary coproducts the semifree monad `semifree M` on
`id_C + M` and proving the strict isomorphism of categories `EM(M^s) ≅ EM_s(M)` over `C` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_13489.semifreeFunctor`,
  `Papers.arxiv_2106_13489.semifreeη`,
  `Papers.arxiv_2106_13489.semifreeμRight`,
  `Papers.arxiv_2106_13489.semifreeμ`: endofunctor `id_C + M`, unit `inl`, right-summand
  multiplication `inr ∘ μ ∘ M[η, id_M]`, and full multiplication `[id, μ^{s,r}]`.
- `Papers.arxiv_2106_13489.semifree_right_unit`,
  `Papers.arxiv_2106_13489.semifree_left_unit`,
  `Papers.arxiv_2106_13489.semifree_paving_cell_a`,
  `Papers.arxiv_2106_13489.semifree_assoc`,
  `Papers.arxiv_2106_13489.semifree`: unit laws, associativity (including diagram paving cell
  (a)), and the semifree monad `(M^s, η^s, μ^s)`.
- `Papers.arxiv_2106_13489.semifree_algebra_iff_semialgebra`,
  `Papers.arxiv_2106_13489.semialgebraToSemifreeAlgebra`,
  `Papers.arxiv_2106_13489.semifreeAlgebraToSemialgebra`,
  `Papers.arxiv_2106_13489.semifreeAlgebraIsoSemialgebra`,
  `Papers.arxiv_2106_13489.semialgebraIsoSemifreeAlgebra`,
  `Papers.arxiv_2106_13489.semifreeAlgebraEquivSemialgebra`,
  `Papers.arxiv_2106_13489.semialgebraEquivSemialgebra`: strict isomorphism `EM(M^s) ≅ EM_s(M)`
  and strict commutation with forgetful functors.
- `Papers.arxiv_2106_13489.semialgebra_unit_comp_idempotent`: idempotence of `a ∘ η_X`.
- `Papers.arxiv_2106_13489.semifreeToMonad`,
  `Papers.arxiv_2106_13489.algebraToSemifreeAlgebra`: canonical monad morphism
  `[η^M, id_M] : M^s ⟹ M` and induced algebra inclusion `EM(M) ⥤ EM(M^s)`.

## Source correspondence

Corresponds to `semifree.tex` and `conclusion.tex`
(`arXiv:2106.13489`):
- ``, ``: `semifree_right_unit`, `semifree_left_unit`.
- ``, ``: `semifree_paving_cell_a`,
  `semifree_assoc_inr`, `semifree_assoc`.
- ``: `semifree`.
- ``, ``: `semifree_algebra_iff_semialgebra`,
  `semialgebraToSemifreeAlgebra`, `semifreeAlgebraToSemialgebra`,
  `semialgebraToSemifreeAlgebra_comp_inv`, `semifreeAlgebraToSemialgebra_comp_to`,
  `semifreeAlgebraIsoSemialgebra`, `semialgebraIsoSemifreeAlgebra`,
  `semifreeAlgebraEquivSemialgebra`, `semialgebraEquivSemifreeAlgebra`.
- ``: `semialgebra_unit_comp_idempotent`.
- `conclusion.tex:50-55`: `semifreeToMonad`, `algebraToSemifreeAlgebra`,
  `algebraToSemifreeAlgebra_eq_ofAlgebra_comp`, `algebraToSemifreeAlgebra_comp_forget`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_13489

open CategoryTheory CategoryTheory.Limits CategoryTheory.Monad

universe v u

section SemifreeConstruction

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C]

/-- Underlying endofunctor `M^s = id_C + M` of the semifree monad on `M : Monad C`. -/
@[simps]
noncomputable def semifreeFunctor (M : Monad C) : C ⥤ C where
  obj X := X ⨿ M.obj X
  map f := coprod.map f (M.map f)

attribute [local grind =] semifreeFunctor_obj semifreeFunctor_map

/-- Unit natural transformation `η^s = inl : id_C ⟹ M^s` of the semifree monad on `M`. -/
@[simps]
noncomputable def semifreeη (M : Monad C) : 𝟭 C ⟶ semifreeFunctor M where
  app _ := coprod.inl
  naturality _ _ _ := by dsimp [semifreeFunctor]; rw [coprod.inl_map]

attribute [local grind =] semifreeη_app

/-- Canonical retraction-like morphism `[η_X, id_{M X}] : X ⨿ M X ⟶ M X`. -/
noncomputable def semifreeCollapse (M : Monad C) (X : C) : (X ⨿ M.obj X) ⟶ M.obj X :=
  coprod.desc (M.η.app X) (𝟙 (M.obj X))

lemma semifreeCollapse_def (M : Monad C) (X : C) :
    semifreeCollapse M X = coprod.desc (M.η.app X) (𝟙 (M.obj X)) := rfl

@[reassoc (attr := simp), grind =]
lemma inl_semifreeCollapse (M : Monad C) (X : C) :
    (coprod.inl : X ⟶ X ⨿ M.obj X) ≫ semifreeCollapse M X = M.η.app X :=
  coprod.inl_desc _ _

@[reassoc (attr := simp), grind =]
lemma inr_semifreeCollapse (M : Monad C) (X : C) :
    (coprod.inr : M.obj X ⟶ X ⨿ M.obj X) ≫ semifreeCollapse M X = 𝟙 (M.obj X) :=
  coprod.inr_desc _ _

@[reassoc]
lemma semifreeCollapse_naturality (M : Monad C) {X Y : C} (f : X ⟶ Y) :
    coprod.map f (M.map f) ≫ semifreeCollapse M Y = semifreeCollapse M X ≫ M.map f := by
  rw [semifreeCollapse_def, semifreeCollapse_def, coprod.map_desc, coprod.desc_comp,
    Category.comp_id, Category.id_comp, Monad.unit_naturality C M f]; rfl

/-- Right-summand component `μ^{s,r}_X = inr ∘ μ_X ∘ M[η_X, id_{M X}] : M(X ⨿ M X) ⟶ X ⨿ M X`
of the semifree monad multiplication. -/
noncomputable def semifreeμRight (M : Monad C) (X : C) :
    M.obj (X ⨿ M.obj X) ⟶ X ⨿ M.obj X :=
  M.map (semifreeCollapse M X) ≫ M.μ.app X ≫ coprod.inr

lemma semifreeμRight_def (M : Monad C) (X : C) :
    semifreeμRight M X = M.map (semifreeCollapse M X) ≫ M.μ.app X ≫ coprod.inr := rfl

@[reassoc]
lemma semifreeμRight_naturality (M : Monad C) {X Y : C} (f : X ⟶ Y) :
    M.map (coprod.map f (M.map f)) ≫ semifreeμRight M Y =
      semifreeμRight M X ≫ coprod.map f (M.map f) := by
  rw [semifreeμRight_def, semifreeμRight_def, ← (M : C ⥤ C).map_comp_assoc,
    semifreeCollapse_naturality, (M : C ⥤ C).map_comp_assoc,
    reassoc_of% Monad.mu_naturality C M f]
  simp only [Category.assoc, coprod.inr_map]

/-- Multiplication natural transformation `μ^s = [id_{M^s}, inr ∘ μ ∘ M[η, id_M]] : M^s M^s ⟹ M^s`
of the semifree monad on `M`. -/
@[simps]
noncomputable def semifreeμ (M : Monad C) :
    semifreeFunctor M ⋙ semifreeFunctor M ⟶ semifreeFunctor M where
  app X := coprod.desc (𝟙 (X ⨿ M.obj X)) (semifreeμRight M X)
  naturality _ _ f := by
    change coprod.map (coprod.map f (M.map f)) (M.map (coprod.map f (M.map f))) ≫
        coprod.desc (𝟙 _) (semifreeμRight M _) =
      coprod.desc (𝟙 _) (semifreeμRight M _) ≫ coprod.map f (M.map f)
    rw [coprod.map_desc, coprod.desc_comp, Category.comp_id, Category.id_comp,
      semifreeμRight_naturality M f]

attribute [local grind =] semifreeμ_app

/-- Right unit law `M^s η^s ≫ μ^s = id_{M^s}` for the semifree multiplication `semifreeμ M`. -/
@[reassoc]
theorem semifree_right_unit (M : Monad C) (X : C) :
    (semifreeFunctor M).map ((semifreeη M).app X) ≫ (semifreeμ M).app X =
      𝟙 ((semifreeFunctor M).obj X) := by
  change coprod.map (coprod.inl : X ⟶ X ⨿ M.obj X) (M.map coprod.inl) ≫
      coprod.desc (𝟙 (X ⨿ M.obj X)) (semifreeμRight M X) =
    𝟙 (X ⨿ M.obj X)
  have hru : M.map (M.η.app X) ≫ M.μ.app X = 𝟙 (M.obj X) := M.right_unit X
  rw [coprod.map_desc, Category.comp_id, semifreeμRight_def, ← (M : C ⥤ C).map_comp_assoc,
    inl_semifreeCollapse, reassoc_of% hru, coprod.desc_inl_inr]

/-- Left unit law `η^s M^s ≫ μ^s = id_{M^s}` for the semifree multiplication `semifreeμ M`. -/
@[reassoc]
theorem semifree_left_unit (M : Monad C) (X : C) :
    (semifreeη M).app ((semifreeFunctor M).obj X) ≫ (semifreeμ M).app X =
      𝟙 ((semifreeFunctor M).obj X) := by
  change (coprod.inl : (X ⨿ M.obj X) ⟶ (X ⨿ M.obj X) ⨿ M.obj (X ⨿ M.obj X)) ≫
      coprod.desc (𝟙 (X ⨿ M.obj X)) (semifreeμRight M X) =
    𝟙 (X ⨿ M.obj X)
  exact coprod.inl_desc _ _

/-- Diagram-paving identity
`[η_{M^s X}, id_{M M^s X}] ≫ M[η_X, id_{M X}] ≫ μ_X = [[η_X, id_{M X}], M[η_X, id_{M X}] ≫ μ_X]`. -/
theorem semifree_paving_cell_a (M : Monad C) (X : C) :
    semifreeCollapse M (X ⨿ M.obj X) ≫
        M.map (semifreeCollapse M X) ≫ M.μ.app X =
      coprod.desc (semifreeCollapse M X) (M.map (semifreeCollapse M X) ≫ M.μ.app X) := by
  have hlu : M.η.app (M.obj X) ≫ M.μ.app X = 𝟙 (M.obj X) := M.left_unit X
  rw [semifreeCollapse_def M (X ⨿ M.obj X), coprod.desc_comp, Category.id_comp,
    ← Monad.unit_naturality_assoc C M (semifreeCollapse M X), hlu, Category.comp_id]; rfl

/-- Right-summand associativity identity for `semifreeμRight M`. -/
theorem semifree_assoc_inr (M : Monad C) (X : C) :
    M.map (semifreeCollapse M (X ⨿ M.obj X)) ≫
        M.μ.app (X ⨿ M.obj X) ≫ semifreeμRight M X =
      M.map (coprod.desc (semifreeCollapse M X)
        (M.map (semifreeCollapse M X) ≫ M.μ.app X)) ≫ M.μ.app X ≫ coprod.inr := by
  have hassoc : M.map (M.μ.app X) ≫ M.μ.app X = M.μ.app (M.obj X) ≫ M.μ.app X := M.assoc X
  have hmu : M.map (M.map (semifreeCollapse M X)) ≫ M.μ.app (M.obj X) =
      M.μ.app (X ⨿ M.obj X) ≫ M.map (semifreeCollapse M X) :=
    Monad.mu_naturality C M (semifreeCollapse M X)
  calc
    M.map (semifreeCollapse M (X ⨿ M.obj X)) ≫
        M.μ.app (X ⨿ M.obj X) ≫ semifreeμRight M X
      = M.map (semifreeCollapse M (X ⨿ M.obj X)) ≫
          M.μ.app (X ⨿ M.obj X) ≫ M.map (semifreeCollapse M X) ≫ M.μ.app X ≫ coprod.inr := rfl
    _ = M.map (semifreeCollapse M (X ⨿ M.obj X)) ≫
          M.map (M.map (semifreeCollapse M X)) ≫
          M.μ.app (M.obj X) ≫ M.μ.app X ≫ coprod.inr := by rw [← reassoc_of% hmu]
    _ = M.map (semifreeCollapse M (X ⨿ M.obj X)) ≫
          M.map (M.map (semifreeCollapse M X)) ≫
          M.map (M.μ.app X) ≫ M.μ.app X ≫ coprod.inr := by rw [reassoc_of% hassoc]
    _ = M.map (semifreeCollapse M (X ⨿ M.obj X) ≫
          M.map (semifreeCollapse M X) ≫ M.μ.app X) ≫ M.μ.app X ≫ coprod.inr := by
          rw [← (M : C ⥤ C).map_comp_assoc, ← (M : C ⥤ C).map_comp_assoc]
          simp only [Category.assoc]
    _ = M.map (coprod.desc (semifreeCollapse M X)
          (M.map (semifreeCollapse M X) ≫ M.μ.app X)) ≫ M.μ.app X ≫ coprod.inr := by
          rw [semifree_paving_cell_a]

/-- Associativity `M^s μ^s ≫ μ^s = μ^s M^s ≫ μ^s` of the semifree multiplication `semifreeμ M`. -/
@[reassoc]
theorem semifree_assoc (M : Monad C) (X : C) :
    (semifreeFunctor M).map ((semifreeμ M).app X) ≫ (semifreeμ M).app X =
      (semifreeμ M).app ((semifreeFunctor M).obj X) ≫ (semifreeμ M).app X := by
  let μ₀ := coprod.desc (𝟙 (X ⨿ M.obj X)) (semifreeμRight M X)
  change coprod.map μ₀ (M.map μ₀) ≫ μ₀ =
    coprod.desc (𝟙 ((X ⨿ M.obj X) ⨿ M.obj (X ⨿ M.obj X))) (semifreeμRight M (X ⨿ M.obj X)) ≫ μ₀
  rw [coprod.map_desc, Category.comp_id, coprod.desc_comp, Category.id_comp]
  congr 1
  calc
    M.map μ₀ ≫ semifreeμRight M X
      = M.map (μ₀ ≫ semifreeCollapse M X) ≫ M.μ.app X ≫ coprod.inr := by
          rw [semifreeμRight_def, (M : C ⥤ C).map_comp_assoc]
    _ = M.map (coprod.desc (semifreeCollapse M X)
          (M.map (semifreeCollapse M X) ≫ M.μ.app X)) ≫ M.μ.app X ≫ coprod.inr := by
          rw [coprod.desc_comp, Category.id_comp, semifreeμRight_def, Category.assoc,
            Category.assoc, inr_semifreeCollapse, Category.comp_id]
    _ = M.map (semifreeCollapse M (X ⨿ M.obj X)) ≫
          M.μ.app (X ⨿ M.obj X) ≫ semifreeμRight M X := (semifree_assoc_inr M X).symm
    _ = semifreeμRight M (X ⨿ M.obj X) ≫ μ₀ := by
          dsimp only [semifreeμRight, μ₀]
          simp only [Category.assoc, coprod.inr_desc]

/-- The semifree monad `(M^s, η^s, μ^s)` on `M : Monad C` with underlying functor `id_C + M`. -/
noncomputable def semifree (M : Monad C) : Monad C where
  toFunctor := semifreeFunctor M
  η := semifreeη M
  μ := semifreeμ M
  assoc := semifree_assoc M
  left_unit := semifree_left_unit M
  right_unit := semifree_right_unit M

@[simp, grind =]
lemma semifree_obj (M : Monad C) (X : C) : (semifree M).obj X = (X ⨿ M.obj X) := rfl

@[simp, grind =]
lemma semifree_map (M : Monad C) {X Y : C} (f : X ⟶ Y) :
    (semifree M).map f = coprod.map f (M.map f) := rfl

@[simp, grind =]
lemma semifree_η_app (M : Monad C) (X : C) : (semifree M).η.app X = coprod.inl := rfl

@[simp, grind =]
lemma semifree_μ_app (M : Monad C) (X : C) :
    (semifree M).μ.app X = coprod.desc (𝟙 (X ⨿ M.obj X)) (semifreeμRight M X) := rfl

end SemifreeConstruction

section SemialgebraEquivalence

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C]

/-- A morphism `a : M.obj X ⟶ X` satisfies `M[id_X, a] ≫ a = M[η_X, id_{M X}] ≫ μ_X ≫ a` if and
only if `(X, a)` satisfies the semialgebra associativity law `μ_X ≫ a = M.map a ≫ a`. -/
theorem semifree_algebra_iff_semialgebra (M : Monad C) {X : C} (a : M.obj X ⟶ X) :
    M.map (coprod.desc (𝟙 X) a) ≫ a =
        M.map (semifreeCollapse M X) ≫ M.μ.app X ≫ a ↔
      M.μ.app X ≫ a = M.map a ≫ a := by
  constructor
  · intro h
    have hinr := congrArg (fun φ ↦ M.map (coprod.inr : M.obj X ⟶ X ⨿ M.obj X) ≫ φ) h
    rw [← (M : C ⥤ C).map_comp_assoc, coprod.inr_desc, ← (M : C ⥤ C).map_comp_assoc,
      inr_semifreeCollapse, (M : C ⥤ C).map_id, Category.id_comp] at hinr
    exact hinr.symm
  · intro hassoc
    let S : M.Semialgebra := { A := X, a := a, assoc := hassoc }
    have hdesc : coprod.desc (𝟙 X) a ≫ (M.η.app X ≫ a) = semifreeCollapse M X ≫ a := by
      rw [semifreeCollapse_def, coprod.desc_comp, coprod.desc_comp, Category.id_comp,
        Category.id_comp, S.a_comp_η_comp_a]; rfl
    calc
      M.map (coprod.desc (𝟙 X) a) ≫ a
        = M.map (coprod.desc (𝟙 X) a) ≫ M.map (M.η.app X) ≫ M.map a ≫ a := by
            rw [S.map_η_comp_map_a_comp_a]
      _ = M.map (coprod.desc (𝟙 X) a ≫ (M.η.app X ≫ a)) ≫ a := by
            rw [(M : C ⥤ C).map_comp_assoc, (M : C ⥤ C).map_comp_assoc]
      _ = M.map (semifreeCollapse M X ≫ a) ≫ a := by rw [hdesc]
      _ = M.map (semifreeCollapse M X) ≫ M.map a ≫ a := by
            rw [(M : C ⥤ C).map_comp_assoc]
      _ = M.map (semifreeCollapse M X) ≫ M.μ.app X ≫ a := by rw [← hassoc]

/-- Canonical functor `EM_s(M) ⥤ EM(M^s)` sending `(X, a)` to `(X, [id_X, a])`. -/
@[simps]
noncomputable def semialgebraToSemifreeAlgebra (M : Monad C) :
    M.Semialgebra ⥤ (semifree M).Algebra where
  obj X :=
    { A := X.A
      a := coprod.desc (𝟙 X.A) X.a
      unit := coprod.inl_desc _ _
      assoc := by
        let α := coprod.desc (𝟙 X.A) X.a
        change coprod.desc (𝟙 (X.A ⨿ M.obj X.A)) (semifreeμRight M X.A) ≫ α =
          coprod.map α (M.map α) ≫ α
        rw [coprod.desc_comp, Category.id_comp, coprod.map_desc, Category.comp_id]
        congr 1
        rw [semifreeμRight_def, Category.assoc, Category.assoc, coprod.inr_desc]
        exact ((semifree_algebra_iff_semialgebra M X.a).mpr X.assoc).symm }
  map f :=
    { f := f.f
      h := by
        change coprod.map f.f (M.map f.f) ≫ coprod.desc (𝟙 _) _ =
          coprod.desc (𝟙 _) _ ≫ f.f
        rw [coprod.map_desc, coprod.desc_comp, Category.comp_id, Category.id_comp, f.h] }

attribute [local grind =] semialgebraToSemifreeAlgebra_obj_A semialgebraToSemifreeAlgebra_obj_a
  semialgebraToSemifreeAlgebra_map_f

/-- Canonical functor `EM(M^s) ⥤ EM_s(M)` sending `(X, α)` to `(X, α ∘ inr)`. -/
@[simps]
noncomputable def semifreeAlgebraToSemialgebra (M : Monad C) :
    (semifree M).Algebra ⥤ M.Semialgebra where
  obj Y :=
    { A := Y.A
      a := (coprod.inr : M.obj Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ Y.a
      assoc := by
        let α : Y.A ⨿ M.obj Y.A ⟶ Y.A := Y.a
        have hassoc : coprod.desc (𝟙 (Y.A ⨿ M.obj Y.A)) (semifreeμRight M Y.A) ≫ α =
            coprod.map α (M.map α) ≫ α := Y.assoc
        calc M.μ.app Y.A ≫ (coprod.inr : M.obj Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ α
            = M.map (coprod.inr : M.obj Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫
                (M.map (semifreeCollapse M Y.A) ≫ M.μ.app Y.A ≫ coprod.inr) ≫ α := by
              simp only [Category.assoc]
              rw [← (M : C ⥤ C).map_comp_assoc, inr_semifreeCollapse, (M : C ⥤ C).map_id,
                Category.id_comp]
          _ = M.map (coprod.inr : M.obj Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫
                ((coprod.inr : M.obj (Y.A ⨿ M.obj Y.A) ⟶
                  (Y.A ⨿ M.obj Y.A) ⨿ M.obj (Y.A ⨿ M.obj Y.A)) ≫
                  coprod.desc (𝟙 (Y.A ⨿ M.obj Y.A)) (semifreeμRight M Y.A)) ≫ α := by
              rw [coprod.inr_desc]; rfl
          _ = M.map (coprod.inr : M.obj Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫
                (coprod.inr : M.obj (Y.A ⨿ M.obj Y.A) ⟶
                  (Y.A ⨿ M.obj Y.A) ⨿ M.obj (Y.A ⨿ M.obj Y.A)) ≫
                  coprod.map α (M.map α) ≫ α := by
              rw [Category.assoc, hassoc]
          _ = M.map ((coprod.inr : M.obj Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ α) ≫
                (coprod.inr : M.obj Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ α := by
              rw [coprod.inr_map_assoc, ← (M : C ⥤ C).map_comp_assoc] }
  map {Y₁ Y₂} g :=
    { f := g.f
      h := by
        let α₁ : Y₁.A ⨿ M.obj Y₁.A ⟶ Y₁.A := Y₁.a
        let α₂ : Y₂.A ⨿ M.obj Y₂.A ⟶ Y₂.A := Y₂.a
        have hg : coprod.map g.f (M.map g.f) ≫ α₂ = α₁ ≫ g.f := g.h
        change M.map g.f ≫ coprod.inr ≫ α₂ = (coprod.inr ≫ α₁) ≫ g.f
        rw [← coprod.inr_map_assoc g.f (M.map g.f), hg, Category.assoc] }

attribute [local grind =] semifreeAlgebraToSemialgebra_obj_A semifreeAlgebraToSemialgebra_obj_a
  semifreeAlgebraToSemialgebra_map_f

omit [HasBinaryCoproducts C] in
private lemma semialgebra_eqToHom_f {M : Monad C} {X Y : M.Semialgebra} (h : X = Y) :
    (eqToHom h).f = eqToHom (congrArg Semialgebra.A h) := by
  subst h; rfl

omit [HasBinaryCoproducts C] in
private lemma algebra_eqToHom_f {T : Monad C} {X Y : T.Algebra} (h : X = Y) :
    (eqToHom h).f = eqToHom (congrArg Algebra.A h) := by
  subst h; rfl

/-- Strict inverse identity
`semialgebraToSemifreeAlgebra M ⋙ semifreeAlgebraToSemialgebra M = 𝟭 _`. -/
theorem semialgebraToSemifreeAlgebra_comp_inv (M : Monad C) :
    semialgebraToSemifreeAlgebra M ⋙ semifreeAlgebraToSemialgebra M = 𝟭 M.Semialgebra := by
  have hobj : ∀ X : M.Semialgebra,
      (semifreeAlgebraToSemialgebra M).obj ((semialgebraToSemifreeAlgebra M).obj X) = X := by
    intro X
    cases X with | mk A a _ =>
    dsimp [semifreeAlgebraToSemialgebra, semialgebraToSemifreeAlgebra]
    congr 1
    exact coprod.inr_desc (𝟙 A) a
  refine CategoryTheory.Functor.ext hobj fun X Y f ↦ ?_
  ext
  simp only [Functor.comp_map, semifreeAlgebraToSemialgebra_map_f,
    semialgebraToSemifreeAlgebra_map_f, Functor.id_map, Semialgebra.comp_f, semialgebra_eqToHom_f]
  change f.f = 𝟙 X.A ≫ f.f ≫ 𝟙 Y.A
  rw [Category.id_comp, Category.comp_id]

/-- Strict inverse identity
`semifreeAlgebraToSemialgebra M ⋙ semialgebraToSemifreeAlgebra M = 𝟭 _`. -/
theorem semifreeAlgebraToSemialgebra_comp_to (M : Monad C) :
    semifreeAlgebraToSemialgebra M ⋙ semialgebraToSemifreeAlgebra M =
      𝟭 (semifree M).Algebra := by
  have hobj : ∀ Y : (semifree M).Algebra,
      (semialgebraToSemifreeAlgebra M).obj ((semifreeAlgebraToSemialgebra M).obj Y) = Y := by
    intro Y
    cases Y with | mk A α hunit _ =>
    have hunit' : (coprod.inl : A ⟶ A ⨿ M.obj A) ≫ α = 𝟙 A := hunit
    dsimp [semialgebraToSemifreeAlgebra, semifreeAlgebraToSemialgebra]
    congr 1
    refine coprod.hom_ext ?_ (coprod.inr_desc _ _)
    rw [coprod.inl_desc, hunit']
  refine CategoryTheory.Functor.ext hobj fun X Y g ↦ ?_
  ext
  simp only [Functor.comp_map, semialgebraToSemifreeAlgebra_map_f,
    semifreeAlgebraToSemialgebra_map_f, Functor.id_map, Algebra.comp_f, algebra_eqToHom_f]
  change g.f = 𝟙 X.A ≫ g.f ≫ 𝟙 Y.A
  rw [Category.id_comp, Category.comp_id]

/-- Strict isomorphism of categories `Cat.of (semifree M).Algebra ≅ Cat.of M.Semialgebra`. -/
@[simps]
noncomputable def semifreeAlgebraIsoSemialgebra (M : Monad C) :
    Cat.of (semifree M).Algebra ≅ Cat.of M.Semialgebra where
  hom := (semifreeAlgebraToSemialgebra M).toCatHom
  inv := (semialgebraToSemifreeAlgebra M).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (semifreeAlgebraToSemialgebra_comp_to M)
  inv_hom_id := congrArg Functor.toCatHom (semialgebraToSemifreeAlgebra_comp_inv M)

/-- Symmetric strict isomorphism of categories
`Cat.of M.Semialgebra ≅ Cat.of (semifree M).Algebra`. -/
@[simps!]
noncomputable def semialgebraIsoSemifreeAlgebra (M : Monad C) :
    Cat.of M.Semialgebra ≅ Cat.of (semifree M).Algebra :=
  (semifreeAlgebraIsoSemialgebra M).symm

/-- Equivalence of categories `M.Semialgebra ≌ (semifree M).Algebra`. -/
@[simps! functor inverse]
noncomputable def semialgebraEquivSemifreeAlgebra (M : Monad C) :
    M.Semialgebra ≌ (semifree M).Algebra :=
  CategoryTheory.Equivalence.mk (semialgebraToSemifreeAlgebra M) (semifreeAlgebraToSemialgebra M)
    (NatIso.ofComponents
      (fun X ↦ Semialgebra.isoMk (Iso.refl _) (by
        change M.map (𝟙 X.A) ≫ coprod.inr ≫ coprod.desc (𝟙 X.A) X.a = X.a ≫ 𝟙 X.A
        rw [(M : C ⥤ C).map_id, Category.id_comp, Category.comp_id, coprod.inr_desc]))
      (fun f ↦ by ext; exact (Category.comp_id f.f).trans (Category.id_comp f.f).symm))
    (NatIso.ofComponents
      (fun Y ↦ Algebra.isoMk (Iso.refl _) (by
        change (semifree M).map (𝟙 Y.A) ≫ Y.a =
          coprod.desc (𝟙 Y.A) ((coprod.inr : M.obj Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ Y.a) ≫ 𝟙 Y.A
        rw [(semifree M : C ⥤ C).map_id, Category.id_comp, Category.comp_id]
        refine coprod.hom_ext ?_ (coprod.inr_desc _ _).symm
        have hunit' : (coprod.inl : Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ Y.a = 𝟙 Y.A := Y.unit
        rw [coprod.inl_desc, hunit']))
      (fun g ↦ by ext; exact (Category.comp_id g.f).trans (Category.id_comp g.f).symm))

/-- Equivalence of categories `(semifree M).Algebra ≌ M.Semialgebra`. -/
@[simps! functor inverse]
noncomputable def semifreeAlgebraEquivSemialgebra (M : Monad C) :
    (semifree M).Algebra ≌ M.Semialgebra :=
  (semialgebraEquivSemifreeAlgebra M).symm

/-- `semialgebraToSemifreeAlgebra M` commutes strictly with the forgetful functors to `C`. -/
@[simp, grind =]
theorem semialgebraToSemifreeAlgebra_comp_forget (M : Monad C) :
    semialgebraToSemifreeAlgebra M ⋙ (semifree M).forget = Semialgebra.forget M := rfl

/-- `semifreeAlgebraToSemialgebra M` commutes strictly with the forgetful functors to `C`. -/
@[simp, grind =]
theorem semifreeAlgebraToSemialgebra_comp_forget (M : Monad C) :
    semifreeAlgebraToSemialgebra M ⋙ Semialgebra.forget M = (semifree M).forget := rfl

omit [HasBinaryCoproducts C] in
/-- For any `M`-semialgebra `X`, the composite `M.η.app X.A ≫ X.a : X.A ⟶ X.A` is idempotent. -/
@[reassoc]
theorem semialgebra_unit_comp_idempotent {M : Monad C} (X : M.Semialgebra) :
    (M.η.app X.A ≫ X.a) ≫ (M.η.app X.A ≫ X.a) = M.η.app X.A ≫ X.a :=
  X.idempotent

/-- Canonical monad morphism `[η^M, id_M] : semifree M ⟶ M`. -/
noncomputable def semifreeToMonad (M : Monad C) : semifree M ⟶ M where
  app X := semifreeCollapse M X
  naturality _ _ f := semifreeCollapse_naturality M f
  app_η X := coprod.inl_desc _ _
  app_μ X := by
    let p := semifreeCollapse M X
    change coprod.desc (𝟙 (X ⨿ M.obj X)) (semifreeμRight M X) ≫ p =
      (coprod.map p (M.map p) ≫ semifreeCollapse M (M.obj X)) ≫ M.μ.app X
    have hlu : M.η.app (M.obj X) ≫ M.μ.app X = 𝟙 (M.obj X) := M.left_unit X
    rw [coprod.desc_comp, Category.id_comp, semifreeCollapse_def M (M.obj X), coprod.map_desc,
      coprod.desc_comp, Category.assoc, hlu, Category.comp_id, Category.comp_id,
      semifreeμRight_def, Category.assoc, Category.assoc, inr_semifreeCollapse, Category.comp_id]

@[simp, grind =]
lemma semifreeToMonad_app (M : Monad C) (X : C) :
    (semifreeToMonad M).app X = semifreeCollapse M X := rfl

/-- Inclusion functor `M.Algebra ⥤ (semifree M).Algebra` induced by `semifreeToMonad M`. -/
noncomputable def algebraToSemifreeAlgebra (M : Monad C) : M.Algebra ⥤ (semifree M).Algebra :=
  Monad.algebraFunctorOfMonadHom (semifreeToMonad M)

/-- Under the isomorphism `M.Semialgebra ≅ (semifree M).Algebra`, the monad-morphism inclusion
`algebraToSemifreeAlgebra M` equals `Semialgebra.ofAlgebra M ⋙ semialgebraToSemifreeAlgebra M`. -/
theorem algebraToSemifreeAlgebra_eq_ofAlgebra_comp (M : Monad C) :
    algebraToSemifreeAlgebra M = Semialgebra.ofAlgebra M ⋙ semialgebraToSemifreeAlgebra M := by
  have hobj : ∀ A : M.Algebra,
      (algebraToSemifreeAlgebra M).obj A =
        (semialgebraToSemifreeAlgebra M).obj ((Semialgebra.ofAlgebra M).obj A) := by
    intro A
    cases A with | mk X a hunit _ =>
    dsimp [algebraToSemifreeAlgebra, Monad.algebraFunctorOfMonadHom, semifreeToMonad,
      semifreeCollapse, semialgebraToSemifreeAlgebra]
    congr 1
    rw [coprod.desc_comp, hunit, Category.id_comp]; rfl
  refine CategoryTheory.Functor.ext hobj fun X Y f ↦ ?_
  ext
  simp only [Functor.comp_map, semialgebraToSemifreeAlgebra_map_f, Semialgebra.ofAlgebra_map_f,
    Algebra.comp_f, algebra_eqToHom_f]
  change f.f = 𝟙 X.A ≫ f.f ≫ 𝟙 Y.A
  rw [Category.id_comp, Category.comp_id]

/-- `algebraToSemifreeAlgebra M` commutes strictly with the forgetful functors to `C`. -/
@[simp, grind =]
theorem algebraToSemifreeAlgebra_comp_forget (M : Monad C) :
    algebraToSemifreeAlgebra M ⋙ (semifree M).forget = M.forget := rfl

end SemialgebraEquivalence

section ConcreteWitness

/-- Non-degenerate `(semifree (Monad.id (Type 0)))`-algebra on `Bool` corresponding under
`semialgebraToSemifreeAlgebra` to the constant-`true` semialgebra `constTrueIdSemialgebra`. -/
noncomputable def constTrueIdSemifreeAlgebra : (semifree (Monad.id (Type 0))).Algebra :=
  (semialgebraToSemifreeAlgebra (Monad.id (Type 0))).obj constTrueIdSemialgebra

/-- `constTrueIdSemifreeAlgebra` does not lie in the essential image of
`algebraToSemifreeAlgebra (Monad.id (Type 0))`, witnessing that `EM(M^s)` strictly extends
`EM(M)`. -/
theorem not_mem_essImage_algebraToSemifreeAlgebra_constTrue :
    ¬ (algebraToSemifreeAlgebra (Monad.id (Type 0))).essImage constTrueIdSemifreeAlgebra := by
  rintro ⟨A, ⟨e⟩⟩
  let M₀ := Monad.id (Type 0)
  have hL : (semifreeAlgebraToSemialgebra M₀).obj ((algebraToSemifreeAlgebra M₀).obj A) =
      (Semialgebra.ofAlgebra M₀).obj A := by
    rw [algebraToSemifreeAlgebra_eq_ofAlgebra_comp]
    exact congrArg (fun F ↦ F.obj A)
      (Functor.assoc (Semialgebra.ofAlgebra M₀) (semialgebraToSemifreeAlgebra M₀)
        (semifreeAlgebraToSemialgebra M₀) ▸
        congrArg (fun G ↦ Semialgebra.ofAlgebra M₀ ⋙ G) (semialgebraToSemifreeAlgebra_comp_inv M₀))
  have hR : (semifreeAlgebraToSemialgebra M₀).obj constTrueIdSemifreeAlgebra =
      constTrueIdSemialgebra :=
    congrArg (fun F ↦ F.obj constTrueIdSemialgebra) (semialgebraToSemifreeAlgebra_comp_inv M₀)
  exact not_mem_essImage_ofAlgebra_constTrueIdSemialgebra
    ⟨A, ⟨eqToIso hL.symm ≪≫ (semifreeAlgebraToSemialgebra M₀).mapIso e ≪≫ eqToIso hR⟩⟩

end ConcreteWitness

end Papers.arxiv_2106_13489

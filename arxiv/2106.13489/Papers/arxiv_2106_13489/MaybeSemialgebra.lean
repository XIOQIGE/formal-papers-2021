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
public import PaperLib.CategoryTheory.Monad.TypeDistributiveLaw
public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import PaperLib.ModelTheory.UniversalAlgebra.SemialgebraPresentation
public import Papers.arxiv_2106_13489.SemifreeMonad

import Mathlib.Tactic.FinCases

/-!
# Algebraic Presentation of Semialgebras for the Maybe Monad

This module formalizes Section 5.1 (`exmps.tex`) of Petrişan and Sarkis (`arXiv:2106.13489`),
establishing both the pointed-set algebraic presentation of the maybe monad `X ↦ X ⊕ PUnit` on
`Type u` (`exmps.tex:10`) and the equational presentation of its Eilenberg–Moore semialgebras
(``) over `FirstOrder.Language.Variety.ModelCat` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2106_13489.maybeTypeMonad`,
  `Papers.arxiv_2106_13489.maybeTypeMonadIsoExceptPUnit`:
  the maybe monad `X ↦ X ⊕ PUnit` on `Type u` with `η = Sum.inl` and
  `μ = Sum.elim id (fun _ ↦ Sum.inr PUnit.unit)`, together with its monad isomorphism to
  `exceptTypeMonad PUnit`.
- `Papers.arxiv_2106_13489.MaybeAlgFunc`,
  `Papers.arxiv_2106_13489.maybeAlgLanguage`,
  `Papers.arxiv_2106_13489.maybeAlgVariety`,
  `Papers.arxiv_2106_13489.maybeAlgVariety_presentsMonad`:
  signature `{pt : 0}` and empty-equation variety of pointed sets presenting `maybeTypeMonad`.
- `Papers.arxiv_2106_13489.MaybeSemiFunc`,
  `Papers.arxiv_2106_13489.maybeSemiLanguage`,
  `Papers.arxiv_2106_13489.MaybeSemiAxiom`,
  `Papers.arxiv_2106_13489.maybeSemiVariety`:
  signature `Σ^s_{+1} = {a : 1, pt : 0}` and equational theory
  `E^s_{+1} = {a(a x) = a x, a(pt) = pt}` over `FirstOrder.Language`.
- `Papers.arxiv_2106_13489.maybeSemiModelCatToSemialgebra`,
  `Papers.arxiv_2106_13489.maybeSemiSemialgebraToModelCat`,
  `Papers.arxiv_2106_13489.maybeSemiModelCatIsoSemialgebra`,
  `Papers.arxiv_2106_13489.maybeSemiModelCatEquivSemialgebra`,
  `Papers.arxiv_2106_13489.maybeSemiVariety_presentsSemialgebra`,
  `Papers.arxiv_2106_13489.maybeSemiModelCatIsoSemifreeAlgebra`:
  strict isomorphism of categories `Cat.of (Variety.ModelCat maybeSemiVariety) ≅
  Cat.of maybeTypeMonad.Semialgebra` over `Type u`, equivalence of categories, strict forgetful
  commutation via `Variety.modelCatForget`, concrete semialgebra presentation, and strict
  isomorphism to `(semifree maybeTypeMonad).Algebra`.
- `Papers.arxiv_2106_13489.boolMaybeSemialgebra`,
  `Papers.arxiv_2106_13489.not_mem_essImage_ofAlgebra_boolMaybeSemialgebra`:
  concrete nontrivial `(Σ^s_{+1}, E^s_{+1})`-model and `maybeTypeMonad`-semialgebra on `Bool`
  that is not isomorphic to any `maybeTypeMonad`-algebra.

## Source correspondence

Corresponds to `exmps.tex` (Section 5.1, Maybe Monad):
- `exmps.tex:5`: `maybeTypeMonad`, `maybeTypeMonadIsoExceptPUnit`.
- `exmps.tex:10`: `MaybeAlgFunc`, `maybeAlgLanguage`, `maybeAlgVariety`,
  `maybeAlgModelCatToAlgebra`, `maybeAlgAlgebraToModelCat`, `maybeAlgVariety_presentsMonad`,
  `maybeTypeMonad_semialgebra_assoc_iff`.
- ``: `MaybeSemiFunc`, `maybeSemiLanguage`, `maybeSemiVariety`,
  `maybeSemiModelCatToSemialgebra`, `maybeSemiSemialgebraToModelCat`,
  `maybeSemiModelCatToSemialgebra_comp_inv`, `maybeSemiSemialgebraToModelCat_comp_to`,
  `maybeSemiModelCatIsoSemialgebra`, `maybeSemiModelCatEquivSemialgebra`,
  `maybeSemiVariety_presentsSemialgebra`, `maybeSemiModelCatIsoSemifreeAlgebra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_13489

open CategoryTheory CategoryTheory.Monad FirstOrder FirstOrder.Language

universe u

section MaybeMonad

/-- The maybe monad `X ↦ X ⊕ PUnit` on `Type u`, with unit `Sum.inl` and multiplication
`Sum.elim id (fun _ ↦ Sum.inr PUnit.unit)`. -/
def maybeTypeMonad : Monad (Type u) where
  toFunctor :=
    { obj X := X ⊕ PUnit.{u + 1}
      map f := ↾(Sum.map f _root_.id)
      map_id _ := by ext s; cases s <;> rfl
      map_comp _ _ := by ext s; cases s <;> rfl }
  η :=
    { app _ := ↾Sum.inl
      naturality _ _ _ := rfl }
  μ :=
    { app _ := ↾(Sum.elim _root_.id (fun _ ↦ Sum.inr PUnit.unit))
      naturality _ _ _ := by ext s; rcases s with (x | ⟨⟩) | ⟨⟩ <;> rfl }
  assoc _ := by ext s; rcases s with ((x | ⟨⟩) | ⟨⟩) | ⟨⟩ <;> rfl
  left_unit _ := rfl
  right_unit _ := by ext s; rcases s with x | ⟨⟩ <;> rfl

@[simp, grind =]
lemma maybeTypeMonad_obj (X : Type u) :
    maybeTypeMonad.obj X = (X ⊕ PUnit.{u + 1}) := rfl

@[simp, grind =]
lemma maybeTypeMonad_map_apply {X Y : Type u} (f : X ⟶ Y) (s : X ⊕ PUnit.{u + 1}) :
    (dsimp% maybeTypeMonad.map f s) = Sum.map f _root_.id s := rfl

@[simp, grind =]
lemma maybeTypeMonad_η_app_apply (X : Type u) (x : X) :
    (dsimp% maybeTypeMonad.η.app X x) = (Sum.inl x : X ⊕ PUnit.{u + 1}) := rfl

@[simp, grind =]
lemma maybeTypeMonad_μ_app_apply (X : Type u) (s : (X ⊕ PUnit.{u + 1}) ⊕ PUnit.{u + 1}) :
    (dsimp% maybeTypeMonad.μ.app X s) = Sum.elim _root_.id (fun _ ↦ Sum.inr PUnit.unit) s := rfl

/-- Canonical monad isomorphism `maybeTypeMonad ≅ exceptTypeMonad PUnit` swapping the left and
right summands of the coproduct. -/
def maybeTypeMonadIsoExceptPUnit : maybeTypeMonad.{u} ≅ exceptTypeMonad PUnit.{u + 1} :=
  MonadIso.mk
    (NatIso.ofComponents
      (fun _ ↦
        { hom := ↾Sum.swap
          inv := ↾Sum.swap
          hom_inv_id := by ext s; cases s <;> rfl
          inv_hom_id := by ext s; cases s <;> rfl })
      (fun _ ↦ by ext s; cases s <;> rfl))
    (fun _ ↦ rfl)
    (fun _ ↦ by ext s; rcases s with (x | ⟨⟩) | ⟨⟩ <;> rfl)

@[simp, grind =]
lemma maybeTypeMonadIsoExceptPUnit_hom_app_apply (X : Type u) (s : X ⊕ PUnit.{u + 1}) :
    (dsimp% maybeTypeMonadIsoExceptPUnit.hom.app X s) = Sum.swap s := rfl

@[simp, grind =]
lemma maybeTypeMonadIsoExceptPUnit_inv_app_apply (X : Type u) (s : PUnit.{u + 1} ⊕ X) :
    (dsimp% maybeTypeMonadIsoExceptPUnit.inv.app X s) = Sum.swap s := rfl

/-- Characterization of `maybeTypeMonad`-semialgebras `a : X ⊕ PUnit → X`: associativity holds
if and only if `a ∘ Sum.inl` is idempotent and fixes `a (Sum.inr PUnit.unit)`. -/
theorem maybeTypeMonad_semialgebra_assoc_iff {X : Type u} (a : X ⊕ PUnit.{u + 1} ⟶ X) :
    maybeTypeMonad.μ.app X ≫ a = maybeTypeMonad.map a ≫ a ↔
      (∀ x : X, a (Sum.inl (a (Sum.inl x))) = a (Sum.inl x)) ∧
        a (Sum.inl (a (Sum.inr PUnit.unit))) = a (Sum.inr PUnit.unit) := by
  constructor
  · intro h
    refine ⟨fun x ↦ ?_, ?_⟩
    · exact (congrArg (fun φ : (X ⊕ PUnit.{u + 1}) ⊕ PUnit.{u + 1} ⟶ X ↦
        φ (Sum.inl (Sum.inl x))) h).symm
    · exact (congrArg (fun φ : (X ⊕ PUnit.{u + 1}) ⊕ PUnit.{u + 1} ⟶ X ↦
        φ (Sum.inl (Sum.inr PUnit.unit))) h).symm
  · rintro ⟨ha, hpt⟩
    ext s
    rcases s with (x | ⟨⟩) | ⟨⟩
    · exact (ha x).symm
    · exact hpt.symm
    · rfl

end MaybeMonad

section PointedSetsPresentation

/-- Function symbols for the algebraic theory of pointed sets: a constant symbol `pt : 0`. -/
inductive MaybeAlgFunc : ℕ → Type
  | pt : MaybeAlgFunc 0
  deriving DecidableEq

/-- First-order algebraic signature `{pt : 0}` of pointed sets with empty relations. -/
def maybeAlgLanguage : Language.{0, 0} where
  Functions := MaybeAlgFunc
  Relations _ := Empty

/-- `maybeAlgLanguage` has empty relations and is therefore algebraic. -/
instance instIsAlgebraicMaybeAlgLanguage : maybeAlgLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- The nullary constant symbol `pt` in `maybeAlgLanguage`. -/
abbrev maybeAlgPtFunc : maybeAlgLanguage.Functions 0 := MaybeAlgFunc.pt

/-- Extracted basepoint `pt : A` of a `maybeAlgLanguage`-structure `A`. -/
def maybeAlgPtOp (A : Type u) [maybeAlgLanguage.Structure A] : A :=
  Structure.funMap maybeAlgPtFunc ![]

lemma maybeAlgPtOp_def (A : Type u) [maybeAlgLanguage.Structure A] :
    maybeAlgPtOp A = Structure.funMap maybeAlgPtFunc ![] := rfl

/-- Equational variety of pointed sets over `maybeAlgLanguage` with empty equation set `∅`. -/
def maybeAlgVariety : maybeAlgLanguage.Variety := ⟨∅⟩

lemma maybeAlgVariety_def : maybeAlgVariety = ⟨∅⟩ := rfl

/-- Every `maybeAlgLanguage`-structure models `maybeAlgVariety`. -/
theorem models_maybeAlgVariety (A : Type u) [maybeAlgLanguage.Structure A] :
    maybeAlgVariety.Models A := by
  rw [Variety.models_iff]
  intro _ he
  exact False.elim he

/-- Build a `maybeAlgLanguage.Structure` on `A` from a basepoint `ptOp : A`. -/
@[instance_reducible]
def maybeAlgStructureOfPt {A : Type u} (ptOp : A) : maybeAlgLanguage.Structure A where
  funMap := fun {_} f _ ↦ match f with | .pt => ptOp
  RelMap := fun {_} r _ ↦ Empty.elim r

private lemma maybeAlgStructure_eq_of_pt {A : Variety.ModelCat.{0, 0, u} maybeAlgVariety} :
    maybeAlgStructureOfPt (maybeAlgPtOp A) = A.str := by
  apply Language.Structure.ext
  · funext n op v
    cases op
    exact congrArg (A.str.funMap .pt) (funext fun i ↦ Fin.elim0 i)
  · funext n r
    exact Empty.elim r

/-- Forward functor from pointed sets (`Variety.ModelCat maybeAlgVariety`) to
`maybeTypeMonad`-algebras, sending `(A, pt)` to `(A, Sum.elim id (fun _ ↦ pt))`. -/
@[simps obj_A obj_a map_f]
def maybeAlgModelCatToAlgebra :
    Variety.ModelCat.{0, 0, u} maybeAlgVariety ⥤ maybeTypeMonad.{u}.Algebra where
  obj A :=
    { A := A
      a := ↾(Sum.elim _root_.id (fun _ ↦ maybeAlgPtOp A))
      unit := rfl
      assoc := by ext s; rcases s with (x | ⟨⟩) | ⟨⟩ <;> rfl }
  map f :=
    { f := ↾f.hom
      h := by
        ext s
        rcases s with x | ⟨⟩
        · rfl
        · have hpt := f.hom.map_fun MaybeAlgFunc.pt ![]
          have hf : (⇑f.hom ∘ (![] : Fin 0 → _)) = ![] := funext fun i ↦ Fin.elim0 i
          rw [hf] at hpt
          exact hpt.symm }

/-- Inverse functor from `maybeTypeMonad`-algebras to pointed sets, extracting
`pt := X.a (Sum.inr PUnit.unit)`. -/
@[simps! obj_carrier map_hom]
def maybeAlgAlgebraToModelCat :
    maybeTypeMonad.{u}.Algebra ⥤ Variety.ModelCat.{0, 0, u} maybeAlgVariety where
  obj X :=
    @Variety.ModelCat.of maybeAlgLanguage maybeAlgVariety X.A
      (maybeAlgStructureOfPt (X.a (Sum.inr PUnit.unit)))
      (@models_maybeAlgVariety X.A (maybeAlgStructureOfPt (X.a (Sum.inr PUnit.unit))))
  map {X Y} f :=
    Quasivariety.ModelCat.ofHom
      { toFun := f.f
        map_fun' := by
          intro _ op _
          cases op
          exact (congrArg (fun φ : X.A ⊕ PUnit.{u + 1} ⟶ Y.A ↦ φ (Sum.inr PUnit.unit)) f.h).symm
        map_rel' := fun {_} r _ ↦ Empty.elim r }

private lemma maybeAlg_modelCat_eqToHom_hom {A B : Variety.ModelCat.{0, 0, u} maybeAlgVariety}
    (h : A = B) (x : A) :
    (eqToHom h).hom x = cast (congrArg Quasivariety.ModelCat.carrier h) x := by
  subst h; rfl

private lemma maybeAlg_algebra_eqToHom_f {X Y : maybeTypeMonad.{u}.Algebra}
    (h : X = Y) (x : X.A) :
    (eqToHom h).f x = cast (congrArg Monad.Algebra.A h) x := by
  subst h; rfl

/-- The variety `maybeAlgVariety` of pointed sets concretely presents `maybeTypeMonad`. -/
theorem maybeAlgVariety_presentsMonad :
    Variety.PresentsMonad.{0, 0, u} maybeAlgVariety maybeTypeMonad.{u} := by
  refine ⟨maybeAlgModelCatToAlgebra, maybeAlgAlgebraToModelCat, ?_, ?_, rfl⟩
  · have hobj : ∀ A : Variety.ModelCat.{0, 0, u} maybeAlgVariety,
        maybeAlgAlgebraToModelCat.obj (maybeAlgModelCatToAlgebra.obj A) = A := by
      intro A
      have hstr : maybeAlgStructureOfPt (maybeAlgPtOp A) = A.str := maybeAlgStructure_eq_of_pt
      cases A with | mk carrier models =>
      rename_i str
      dsimp only [maybeAlgAlgebraToModelCat, maybeAlgModelCatToAlgebra] at hstr ⊢
      rw [Variety.ModelCat.of_def, Quasivariety.ModelCat.of_def]
      congr 1
      exact proof_irrel_heq _ _
    refine CategoryTheory.Functor.ext hobj fun A B f ↦ ?_
    ext x
    change f.hom x = (eqToHom (hobj B).symm).hom (f.hom ((eqToHom (hobj A)).hom x))
    rw [maybeAlg_modelCat_eqToHom_hom, maybeAlg_modelCat_eqToHom_hom]
    rfl
  · have hobj : ∀ X : maybeTypeMonad.{u}.Algebra,
        maybeAlgModelCatToAlgebra.obj (maybeAlgAlgebraToModelCat.obj X) = X := by
      intro X
      cases X with | mk A a hunit hassoc =>
      dsimp only [maybeAlgModelCatToAlgebra, maybeAlgAlgebraToModelCat]
      congr 1
      ext s
      rcases s with x | ⟨⟩
      · exact (congrArg (fun φ : A ⟶ A ↦ φ x) hunit).symm
      · rfl
    refine CategoryTheory.Functor.ext hobj fun X Y f ↦ ?_
    ext x
    change f.f x = (eqToHom (hobj Y).symm).f (f.f ((eqToHom (hobj X)).f x))
    rw [maybeAlg_algebra_eqToHom_f, maybeAlg_algebra_eqToHom_f]
    rfl

end PointedSetsPresentation

section AlgebraicPresentation

/-- Function symbols for the algebraic theory of maybe-semialgebras: a unary operation `a : 1`
and a constant symbol `pt : 0`. -/
inductive MaybeSemiFunc : ℕ → Type
  | a : MaybeSemiFunc 1
  | pt : MaybeSemiFunc 0
  deriving DecidableEq

/-- First-order algebraic signature `Σ^s_{+1} = {a : 1, pt : 0}` with empty relations. -/
def maybeSemiLanguage : Language.{0, 0} where
  Functions := MaybeSemiFunc
  Relations _ := Empty

/-- `maybeSemiLanguage` has empty relations and is therefore algebraic. -/
instance instIsAlgebraicMaybeSemiLanguage : maybeSemiLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- The unary operation symbol `a` in `maybeSemiLanguage`. -/
abbrev maybeSemiAFunc : maybeSemiLanguage.Functions 1 := MaybeSemiFunc.a

/-- The nullary constant symbol `pt` in `maybeSemiLanguage`. -/
abbrev maybeSemiPtFunc : maybeSemiLanguage.Functions 0 := MaybeSemiFunc.pt

/-- Extracted unary operation `a : A → A` of a `maybeSemiLanguage`-structure `A`. -/
def maybeSemiAOp (A : Type u) [maybeSemiLanguage.Structure A] (x : A) : A :=
  Structure.funMap maybeSemiAFunc ![x]

lemma maybeSemiAOp_def (A : Type u) [maybeSemiLanguage.Structure A] (x : A) :
    maybeSemiAOp A x = Structure.funMap maybeSemiAFunc ![x] := rfl

/-- Extracted constant `pt : A` of a `maybeSemiLanguage`-structure `A`. -/
def maybeSemiPtOp (A : Type u) [maybeSemiLanguage.Structure A] : A :=
  Structure.funMap maybeSemiPtFunc ![]

lemma maybeSemiPtOp_def (A : Type u) [maybeSemiLanguage.Structure A] :
    maybeSemiPtOp A = Structure.funMap maybeSemiPtFunc ![] := rfl

/-- Enumeration of the two equational axioms of `E^s_{+1}`: idempotence of `a` (`a(a(x)) = a(x)`)
and preservation of the constant `pt` (`a(pt) = pt`). -/
inductive MaybeSemiAxiom : Type
  | idempA : MaybeSemiAxiom
  | fixPt : MaybeSemiAxiom
  deriving DecidableEq

/-- The finitary equation in `maybeSemiLanguage` corresponding to each `MaybeSemiAxiom`. -/
def MaybeSemiAxiom.toFinEquation : MaybeSemiAxiom → maybeSemiLanguage.FinEquation
  | .idempA =>
      ⟨1, maybeSemiAFunc.apply₁ (maybeSemiAFunc.apply₁ (Term.var 0)),
          maybeSemiAFunc.apply₁ (Term.var 0)⟩
  | .fixPt =>
      ⟨0, maybeSemiAFunc.apply₁ maybeSemiPtFunc.term, maybeSemiPtFunc.term⟩

/-- The equational variety `E^s_{+1}` over `maybeSemiLanguage` generated by `a(a(x)) = a(x)` and
`a(pt) = pt`. -/
def maybeSemiVariety : maybeSemiLanguage.Variety :=
  ⟨Set.range MaybeSemiAxiom.toFinEquation⟩

lemma maybeSemiVariety_def :
    maybeSemiVariety = ⟨Set.range MaybeSemiAxiom.toFinEquation⟩ := rfl

/-- Characterization of models of `maybeSemiVariety`: a `maybeSemiLanguage`-structure `A` models
`maybeSemiVariety` if and only if `a` is idempotent and fixes `pt`. -/
@[grind =]
theorem maybeSemiVariety_models_iff (A : Type u) [maybeSemiLanguage.Structure A] :
    maybeSemiVariety.Models A ↔
      (∀ x : A, maybeSemiAOp A (maybeSemiAOp A x) = maybeSemiAOp A x) ∧
        maybeSemiAOp A (maybeSemiPtOp A) = maybeSemiPtOp A := by
  rw [Variety.models_iff, maybeSemiVariety_def]
  constructor
  · intro h
    refine ⟨fun x ↦ ?_, ?_⟩
    · have hid := h MaybeSemiAxiom.idempA.toFinEquation ⟨.idempA, rfl⟩ (fun _ ↦ x)
      simpa [MaybeSemiAxiom.toFinEquation, maybeSemiAOp] using hid
    · have hpt := h MaybeSemiAxiom.fixPt.toFinEquation ⟨.fixPt, rfl⟩ Fin.elim0
      simpa [MaybeSemiAxiom.toFinEquation, maybeSemiAOp, maybeSemiPtOp, Matrix.empty_eq] using hpt
  · rintro ⟨ha, hpt⟩ e ⟨ax, rfl⟩ v
    cases ax
    · dsimp only [MaybeSemiAxiom.toFinEquation] at v ⊢
      simpa [maybeSemiAOp] using ha (v 0)
    · dsimp only [MaybeSemiAxiom.toFinEquation] at v ⊢
      simpa [maybeSemiAOp, maybeSemiPtOp, Matrix.empty_eq] using hpt

/-- Build a `maybeSemiLanguage.Structure` from a unary operation `aOp : A → A` and constant
`ptOp : A`. -/
@[instance_reducible]
def maybeSemiStructureOfOps {A : Type u} (aOp : A → A) (ptOp : A) :
    maybeSemiLanguage.Structure A where
  funMap := fun {n} f v ↦ match n, f with
    | _, .a => aOp (v 0)
    | _, .pt => ptOp
  RelMap := fun {_} r _ ↦ Empty.elim r

/-- Characterization of `maybeSemiLanguage`-homomorphisms between structures. -/
theorem maybeSemiLanguage_hom_iff {A B : Type u}
    [maybeSemiLanguage.Structure A] [maybeSemiLanguage.Structure B] (f : A → B) :
    (∀ {n} (op : maybeSemiLanguage.Functions n) (v : Fin n → A),
      f (Structure.funMap op v) = Structure.funMap op (f ∘ v)) ↔
      (∀ x : A, f (maybeSemiAOp A x) = maybeSemiAOp B (f x)) ∧
        f (maybeSemiPtOp A) = maybeSemiPtOp B := by
  constructor
  · intro h
    refine ⟨fun x ↦ ?_, ?_⟩
    · have ha := h MaybeSemiFunc.a ![x]
      have hf : f ∘ ![x] = ![f x] := funext fun i ↦ by fin_cases i; rfl
      simpa [maybeSemiAOp_def, hf] using ha
    · have hpt := h MaybeSemiFunc.pt ![]
      have hf : f ∘ (![] : Fin 0 → A) = ![] := funext fun i ↦ Fin.elim0 i
      simpa [maybeSemiPtOp_def, hf] using hpt
  · rintro ⟨ha, hpt⟩ n op v
    cases op with
    | a =>
      have hv : ![v 0] = v := funext fun i ↦ by fin_cases i; rfl
      have hfv : f ∘ ![v 0] = ![f (v 0)] := funext fun i ↦ by fin_cases i; rfl
      rw [← hv, hfv]
      exact ha (v 0)
    | pt =>
      have hv : ![] = v := funext fun i ↦ Fin.elim0 i
      have hfv : f ∘ (![] : Fin 0 → A) = ![] := funext fun i ↦ Fin.elim0 i
      rw [← hv, hfv]
      exact hpt

private lemma maybeSemiStructure_eq_of_ops {A : Variety.ModelCat.{0, 0, u} maybeSemiVariety} :
    maybeSemiStructureOfOps (maybeSemiAOp A) (maybeSemiPtOp A) = A.str := by
  apply Language.Structure.ext
  · funext n op v
    cases op with
    | a => exact congrArg (A.str.funMap .a) (funext fun i ↦ by fin_cases i; rfl)
    | pt => exact congrArg (A.str.funMap .pt) (funext fun i ↦ Fin.elim0 i)
  · funext n r
    exact Empty.elim r

/-- Forward functor from `(Σ^s_{+1}, E^s_{+1})`-algebras (`Variety.ModelCat maybeSemiVariety`) to
`maybeTypeMonad`-semialgebras, sending `(A, a, pt)` to `(A, Sum.elim a (fun _ ↦ pt))`. -/
@[simps obj_A obj_a map_f]
def maybeSemiModelCatToSemialgebra :
    Variety.ModelCat.{0, 0, u} maybeSemiVariety ⥤ maybeTypeMonad.{u}.Semialgebra where
  obj A :=
    { A := A
      a := ↾(Sum.elim (maybeSemiAOp A) (fun _ ↦ maybeSemiPtOp A))
      assoc := by
        let a : maybeTypeMonad.obj A.carrier ⟶ A.carrier :=
          ↾(Sum.elim (maybeSemiAOp A) (fun _ ↦ maybeSemiPtOp A))
        exact (maybeTypeMonad_semialgebra_assoc_iff a).mpr
          ((maybeSemiVariety_models_iff A).mp A.models_variety) }
  map f :=
    { f := ↾f.hom
      h := by
        have hhom := (maybeSemiLanguage_hom_iff f.hom).mp (fun op v ↦ f.hom.map_fun op v)
        ext s
        cases s with
        | inl x => exact (hhom.1 x).symm
        | inr u => cases u; exact hhom.2.symm }

attribute [local grind =] maybeSemiModelCatToSemialgebra_obj_A
  maybeSemiModelCatToSemialgebra_obj_a maybeSemiModelCatToSemialgebra_map_f

/-- Inverse functor from `maybeTypeMonad`-semialgebras to `(Σ^s_{+1}, E^s_{+1})`-algebras,
extracting `a x := X.a (Sum.inl x)` and `pt := X.a (Sum.inr PUnit.unit)`. -/
@[simps! obj_carrier map_hom]
def maybeSemiSemialgebraToModelCat :
    maybeTypeMonad.{u}.Semialgebra ⥤ Variety.ModelCat.{0, 0, u} maybeSemiVariety where
  obj X :=
    @Variety.ModelCat.of maybeSemiLanguage maybeSemiVariety X.A
      (maybeSemiStructureOfOps (fun x ↦ X.a (Sum.inl x)) (X.a (Sum.inr PUnit.unit)))
      (by
        let _ := maybeSemiStructureOfOps (fun x ↦ X.a (Sum.inl x)) (X.a (Sum.inr PUnit.unit))
        exact (maybeSemiVariety_models_iff X.A).mpr
          ((maybeTypeMonad_semialgebra_assoc_iff X.a).mp X.assoc))
  map {X Y} f :=
    Quasivariety.ModelCat.ofHom
      { toFun := f.f
        map_fun' := by
          let strX := maybeSemiStructureOfOps (fun x ↦ X.a (Sum.inl x)) (X.a (Sum.inr PUnit.unit))
          let strY := maybeSemiStructureOfOps (fun x ↦ Y.a (Sum.inl x)) (Y.a (Sum.inr PUnit.unit))
          intro _ op v
          refine (@maybeSemiLanguage_hom_iff X.A Y.A strX strY f.f).mpr ⟨fun x ↦ ?_, ?_⟩ op v
          · exact (congrArg (fun φ : X.A ⊕ PUnit.{u + 1} ⟶ Y.A ↦ φ (Sum.inl x)) f.h).symm
          · exact (congrArg (fun φ : X.A ⊕ PUnit.{u + 1} ⟶ Y.A ↦ φ (Sum.inr PUnit.unit)) f.h).symm
        map_rel' := fun {_} r _ ↦ Empty.elim r }

attribute [local grind =] maybeSemiSemialgebraToModelCat_obj_carrier
  maybeSemiSemialgebraToModelCat_map_hom

private lemma maybeSemi_modelCat_eqToHom_hom {A B : Variety.ModelCat.{0, 0, u} maybeSemiVariety}
    (h : A = B) (x : A) :
    (eqToHom h).hom x = cast (congrArg Quasivariety.ModelCat.carrier h) x := by
  subst h; rfl

private lemma maybeSemi_semialgebra_eqToHom_f {X Y : maybeTypeMonad.{u}.Semialgebra}
    (h : X = Y) (x : X.A) :
    (eqToHom h).f x = cast (congrArg Semialgebra.A h) x := by
  subst h; rfl

/-- Strict left-inverse identity `maybeSemiModelCatToSemialgebra ⋙
maybeSemiSemialgebraToModelCat = 𝟭 (Variety.ModelCat maybeSemiVariety)`. -/
theorem maybeSemiModelCatToSemialgebra_comp_inv :
    maybeSemiModelCatToSemialgebra.{u} ⋙ maybeSemiSemialgebraToModelCat.{u} =
      𝟭 (Variety.ModelCat.{0, 0, u} maybeSemiVariety) := by
  have hobj : ∀ A : Variety.ModelCat.{0, 0, u} maybeSemiVariety,
      maybeSemiSemialgebraToModelCat.obj (maybeSemiModelCatToSemialgebra.obj A) = A := by
    intro A
    have hstr : maybeSemiStructureOfOps (maybeSemiAOp A) (maybeSemiPtOp A) = A.str :=
      maybeSemiStructure_eq_of_ops
    cases A with | mk carrier models =>
    rename_i str
    dsimp only [maybeSemiSemialgebraToModelCat, maybeSemiModelCatToSemialgebra] at hstr ⊢
    rw [Variety.ModelCat.of_def, Quasivariety.ModelCat.of_def]
    congr 1
    exact proof_irrel_heq _ _
  refine CategoryTheory.Functor.ext hobj fun A B f ↦ ?_
  ext x
  change f.hom x = (eqToHom (hobj B).symm).hom (f.hom ((eqToHom (hobj A)).hom x))
  rw [maybeSemi_modelCat_eqToHom_hom, maybeSemi_modelCat_eqToHom_hom]
  rfl

/-- Strict right-inverse identity `maybeSemiSemialgebraToModelCat ⋙
maybeSemiModelCatToSemialgebra = 𝟭 maybeTypeMonad.Semialgebra`. -/
theorem maybeSemiSemialgebraToModelCat_comp_to :
    maybeSemiSemialgebraToModelCat.{u} ⋙ maybeSemiModelCatToSemialgebra.{u} =
      𝟭 maybeTypeMonad.{u}.Semialgebra := by
  have hobj : ∀ X : maybeTypeMonad.{u}.Semialgebra,
      maybeSemiModelCatToSemialgebra.obj (maybeSemiSemialgebraToModelCat.obj X) = X := by
    intro X
    cases X with | mk A a hassoc =>
    dsimp only [maybeSemiModelCatToSemialgebra, maybeSemiSemialgebraToModelCat]
    congr 1
    ext s
    cases s with
    | inl _ => rfl
    | inr u => cases u; rfl
  refine CategoryTheory.Functor.ext hobj fun X Y f ↦ ?_
  apply Semialgebra.hom_ext
  ext x
  change f.f x = (eqToHom (hobj Y).symm).f (f.f ((eqToHom (hobj X)).f x))
  rw [maybeSemi_semialgebra_eqToHom_f, maybeSemi_semialgebra_eqToHom_f]
  rfl

/-- Strict isomorphism of categories between `(Σ^s_{+1}, E^s_{+1})`-algebras and
`maybeTypeMonad`-semialgebras (`Cat.of (Variety.ModelCat maybeSemiVariety) ≅
Cat.of maybeTypeMonad.Semialgebra`). -/
@[simps]
def maybeSemiModelCatIsoSemialgebra :
    Cat.of.{u, u + 1} (Variety.ModelCat.{0, 0, u} maybeSemiVariety) ≅
      Cat.of.{u, u + 1} maybeTypeMonad.{u}.Semialgebra where
  hom := maybeSemiModelCatToSemialgebra.toCatHom
  inv := maybeSemiSemialgebraToModelCat.toCatHom
  hom_inv_id := congrArg CategoryTheory.Functor.toCatHom maybeSemiModelCatToSemialgebra_comp_inv
  inv_hom_id := congrArg CategoryTheory.Functor.toCatHom maybeSemiSemialgebraToModelCat_comp_to

/-- Equivalence of categories `Variety.ModelCat maybeSemiVariety ≌ maybeTypeMonad.Semialgebra`
induced by the strict isomorphism over `Type u`. -/
@[simps! functor inverse]
noncomputable def maybeSemiModelCatEquivSemialgebra :
    Variety.ModelCat.{0, 0, u} maybeSemiVariety ≌ maybeTypeMonad.{u}.Semialgebra :=
  CategoryTheory.Equivalence.mk maybeSemiModelCatToSemialgebra maybeSemiSemialgebraToModelCat
    (eqToIso maybeSemiModelCatToSemialgebra_comp_inv.symm)
    (eqToIso maybeSemiSemialgebraToModelCat_comp_to)

/-- `maybeSemiModelCatToSemialgebra` commutes strictly with the forgetful functors to `Type u`. -/
@[simp, grind =]
theorem maybeSemiModelCatToSemialgebra_comp_forget :
    maybeSemiModelCatToSemialgebra.{u} ⋙ Semialgebra.forget maybeTypeMonad =
      maybeSemiVariety.modelCatForget :=
  rfl

/-- `maybeSemiSemialgebraToModelCat` commutes strictly with the forgetful functors to `Type u`. -/
@[simp, grind =]
theorem maybeSemiSemialgebraToModelCat_comp_forget :
    maybeSemiSemialgebraToModelCat.{u} ⋙ maybeSemiVariety.modelCatForget =
      Semialgebra.forget maybeTypeMonad :=
  rfl

/-- `maybeSemiVariety` concretely presents the semialgebras of `maybeTypeMonad` over `Type u`. -/
theorem maybeSemiVariety_presentsSemialgebra :
    Variety.PresentsSemialgebra.{0, 0, u} maybeSemiVariety maybeTypeMonad.{u} :=
  ⟨maybeSemiModelCatToSemialgebra, maybeSemiSemialgebraToModelCat,
    maybeSemiModelCatToSemialgebra_comp_inv, maybeSemiSemialgebraToModelCat_comp_to,
    maybeSemiModelCatToSemialgebra_comp_forget⟩

/-- Strict isomorphism of categories between `(Σ^s_{+1}, E^s_{+1})`-algebras and Eilenberg–Moore
algebras for the semifree monad `semifree maybeTypeMonad`. -/
noncomputable def maybeSemiModelCatIsoSemifreeAlgebra :
    Cat.of.{u, u + 1} (Variety.ModelCat.{0, 0, u} maybeSemiVariety) ≅
      Cat.of.{u, u + 1} (semifree maybeTypeMonad.{u}).Algebra :=
  maybeSemiModelCatIsoSemialgebra ≪≫ semialgebraIsoSemifreeAlgebra maybeTypeMonad.{u}

end AlgebraicPresentation

section ConcreteWitness

/-- `maybeSemiLanguage`-structure on `Bool` given by constant `true` for both `a` and `pt`. -/
@[instance_reducible]
def boolMaybeSemiStructure : maybeSemiLanguage.Structure Bool :=
  maybeSemiStructureOfOps (fun _ ↦ true) true

/-- `Bool` with constant-`true` operations models `maybeSemiVariety`. -/
theorem bool_models_maybeSemiVariety :
    @Variety.Models maybeSemiLanguage maybeSemiVariety Bool boolMaybeSemiStructure := by
  let _ := boolMaybeSemiStructure
  rw [maybeSemiVariety_models_iff]
  exact ⟨fun _ ↦ rfl, rfl⟩

/-- Concrete nontrivial `(Σ^s_{+1}, E^s_{+1})`-algebra on `Bool`. -/
def boolMaybeSemiModel : Variety.ModelCat.{0, 0, 0} maybeSemiVariety :=
  @Variety.ModelCat.of maybeSemiLanguage maybeSemiVariety Bool boolMaybeSemiStructure
    bool_models_maybeSemiVariety

/-- The corresponding `maybeTypeMonad`-semialgebra on `Bool` under
`maybeSemiModelCatToSemialgebra`. -/
def boolMaybeSemialgebra : maybeTypeMonad.{0}.Semialgebra :=
  maybeSemiModelCatToSemialgebra.obj boolMaybeSemiModel

@[simp, grind =]
lemma boolMaybeSemialgebra_A : boolMaybeSemialgebra.A = Bool := rfl

@[simp, grind =]
lemma boolMaybeSemialgebra_a_inl (b : Bool) :
    (dsimp% boolMaybeSemialgebra.a (Sum.inl b)) = true := rfl

@[simp, grind =]
lemma boolMaybeSemialgebra_a_inr (u : PUnit) :
    (dsimp% boolMaybeSemialgebra.a (Sum.inr u)) = true := rfl

/-- `boolMaybeSemialgebra` fails the pointed-set algebra unit law `η ≫ a = 𝟙 Bool` at `false`. -/
theorem boolMaybeSemialgebra_unit_ne :
    maybeTypeMonad.η.app Bool ≫
      (boolMaybeSemialgebra.a : maybeTypeMonad.obj Bool ⟶ Bool) ≠ 𝟙 Bool := by
  intro h
  have hfalse := congrArg (fun φ : Bool ⟶ Bool ↦ φ false) h
  cases hfalse

/-- Separating witness: `boolMaybeSemialgebra` does not lie in the essential image of
`Semialgebra.ofAlgebra maybeTypeMonad`, so `maybeTypeMonad`-semialgebras strictly extend pointed
sets (`maybeTypeMonad`-algebras). -/
theorem not_mem_essImage_ofAlgebra_boolMaybeSemialgebra :
    ¬ (Semialgebra.ofAlgebra maybeTypeMonad).essImage boolMaybeSemialgebra := by
  rintro ⟨A, ⟨e⟩⟩
  let f : A.A ⟶ Bool := e.hom.f
  let g : Bool ⟶ A.A := e.inv.f
  have hgf : f (g false) = false :=
    congrArg (fun φ : Bool ⟶ Bool ↦ φ false) (congrArg Semialgebra.Hom.f e.inv_hom_id)
  have hunit : A.a (Sum.inl (g false)) = g false :=
    congrArg (fun φ : A.A ⟶ A.A ↦ φ (g false)) A.unit
  have hh : boolMaybeSemialgebra.a (Sum.inl (f (g false))) = f (A.a (Sum.inl (g false))) :=
    congrArg (fun φ : A.A ⊕ PUnit ⟶ Bool ↦ φ (Sum.inl (g false))) e.hom.h
  have hfalse : true = false := (hh.trans (congrArg f hunit)).trans hgf
  cases hfalse

end ConcreteWitness

end Papers.arxiv_2106_13489

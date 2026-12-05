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
public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import PaperLib.ModelTheory.UniversalAlgebra.SemialgebraPresentation
public import Mathlib.Algebra.Free
public import Mathlib.CategoryTheory.Monad.Types
public import Papers.arxiv_2106_13489.SemifreeMonad

import Mathlib.Tactic.FinCases

/-!
# Algebraic Presentation of Semialgebras for the Semigroup Monad

This module formalizes Section 5.2 (`exmps.tex`) and `appendix.tex:201-273` of Petrişan and Sarkis
(`arXiv:2106.13489`), establishing both the semigroup variety presentation of the non-empty words
monad `FreeSemigroup` on `Type u` (`exmps.tex:36`) and the equational presentation of its
Eilenberg–Moore semialgebras (``) over
`FirstOrder.Language.Variety.ModelCat` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_13489.semigroupTypeMonad`: non-empty words monad on `Type u`.
- `Papers.arxiv_2106_13489.SemigroupAlgFunc`, `Papers.arxiv_2106_13489.semigroupAlgLanguage`,
  `Papers.arxiv_2106_13489.semigroupAlgVariety`,
  `Papers.arxiv_2106_13489.semigroupAlgVariety_presentsMonad`: semigroup presentation of
  `semigroupTypeMonad`.
- `Papers.arxiv_2106_13489.SemigroupSemiFunc`,
  `Papers.arxiv_2106_13489.semigroupSemiLanguage`,
  `Papers.arxiv_2106_13489.SemigroupSemiAxiom`,
  `Papers.arxiv_2106_13489.semigroupSemiVariety`: signature `Σ^s_+ = {a : 1, · : 2}` and
  equational variety `E^s_+`.
- `Papers.arxiv_2106_13489.semigroupSemiEval`,
  `Papers.arxiv_2106_13489.aOp_semigroupSemiEval`,
  `Papers.arxiv_2106_13489.semigroupSemiEval_length_ge_two`: word evaluation and length-`≥ 2`
  induction identity.
- `Papers.arxiv_2106_13489.semigroupSemiModelCatToSemialgebra`,
  `Papers.arxiv_2106_13489.semigroupSemiSemialgebraToModelCat`,
  `Papers.arxiv_2106_13489.semigroupSemiModelCatIsoSemialgebra`,
  `Papers.arxiv_2106_13489.semigroupSemiModelCatEquivSemialgebra`,
  `Papers.arxiv_2106_13489.semigroupSemiVariety_presentsSemialgebra`,
  `Papers.arxiv_2106_13489.semigroupSemiModelCatIsoSemifreeAlgebra`: strict isomorphism and
  equivalence `Variety.ModelCat semigroupSemiVariety ≅ semigroupTypeMonad.Semialgebra` over
  `Type u`, `PresentsSemialgebra`, and isomorphism to `(semifree semigroupTypeMonad).Algebra`.
- `Papers.arxiv_2106_13489.intSemigroupSemialgebra`,
  `Papers.arxiv_2106_13489.not_mem_essImage_ofAlgebra_intSemigroupSemialgebra`: separating
  `(Σ^s_+, E^s_+)`-model on `ℤ` (`a n = |n|`, `x · y = |x| + |y|`).

## Source correspondence

Corresponds to `exmps.tex` and `appendix.tex:201-273`:
- `exmps.tex:35-36`: `semigroupTypeMonad`, `semigroupAlgVariety`,
  `semigroupAlgVariety_presentsMonad`.
- ``, `exmps.tex:49`, `appendix.tex:236-244`: `semigroupSemiVariety`,
  `semigroupSemiEval`, `aOp_semigroupSemiEval`, `semigroupSemiEval_length_ge_two`,
  `semigroupSemiModelCatIsoSemialgebra`, `semigroupSemiModelCatEquivSemialgebra`,
  `semigroupSemiVariety_presentsSemialgebra`, `semigroupSemiModelCatIsoSemifreeAlgebra`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2106_13489

open CategoryTheory CategoryTheory.Monad FirstOrder FirstOrder.Language

universe u

section SemigroupMonad

/-- The semigroup (non-empty finite words) monad `X ↦ FreeSemigroup X` on `Type u`. -/
def semigroupTypeMonad : Monad (Type u) := ofTypeMonad FreeSemigroup.{u}
lemma semigroupTypeMonad_def : semigroupTypeMonad.{u} = ofTypeMonad FreeSemigroup.{u} := rfl

@[simp, grind =] lemma semigroupTypeMonad_obj (X : Type u) :
    semigroupTypeMonad.obj X = FreeSemigroup X := rfl
@[simp, grind =] lemma semigroupTypeMonad_η_app_apply (X : Type u) (x : X) :
    (dsimp% semigroupTypeMonad.η.app X x) = FreeSemigroup.of x := rfl
@[simp, grind =] lemma semigroupTypeMonad_μ_app_apply (X : Type u)
    (L : FreeSemigroup (FreeSemigroup X)) :
    (dsimp% semigroupTypeMonad.μ.app X L) = FreeSemigroup.lift _root_.id L := rfl

@[simp, grind =] lemma semigroupTypeMonad_map_apply {X Y : Type u} (f : X ⟶ Y)
    (w : FreeSemigroup X) : (dsimp% semigroupTypeMonad.map f w) = FreeSemigroup.map f w := by
  change (f <$> w : FreeSemigroup Y) = FreeSemigroup.map f w
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ ihx ihw => rw [FreeSemigroup.map_mul', map_mul, ihx, ihw]

/-- On any `semigroupTypeMonad`-semialgebra `X`, flattening `L` and applying `X.a` equals mapping
`X.a` over `L` and applying `X.a`. -/
theorem semigroupSemialgebra_a_lift_id (X : semigroupTypeMonad.{u}.Semialgebra)
    (L : FreeSemigroup (FreeSemigroup X.A)) :
    X.a (FreeSemigroup.lift (_root_.id : FreeSemigroup X.A → FreeSemigroup X.A) L) =
      X.a (FreeSemigroup.map (X.a : FreeSemigroup X.A → X.A) L) := by
  have h := congrArg (fun φ : semigroupTypeMonad.obj (semigroupTypeMonad.obj X.A) ⟶ X.A ↦ φ L)
    X.assoc
  exact (congrArg X.a (semigroupTypeMonad_μ_app_apply X.A L)).symm.trans
    (h.trans (congrArg X.a (semigroupTypeMonad_map_apply X.a L)))

/-- Applying `X.a` to `[X.a w]` equals `X.a w` for every `w : FreeSemigroup X.A`. -/
theorem semigroupSemialgebra_a_of_a (X : semigroupTypeMonad.{u}.Semialgebra)
    (w : FreeSemigroup X.A) : X.a (FreeSemigroup.of (X.a w)) = X.a w :=
  (semigroupSemialgebra_a_lift_id X (FreeSemigroup.of w)).symm

/-- Applying `X.a` to `[X.a w₁, X.a w₂]` equals `X.a (w₁ * w₂)`. -/
theorem semigroupSemialgebra_a_of_mul_of (X : semigroupTypeMonad.{u}.Semialgebra)
    (w₁ w₂ : FreeSemigroup X.A) :
    X.a (FreeSemigroup.of (X.a w₁) * FreeSemigroup.of (X.a w₂)) = X.a (w₁ * w₂) :=
  (semigroupSemialgebra_a_lift_id X (FreeSemigroup.of w₁ * FreeSemigroup.of w₂)).symm

/-- Applying `X.a` to `[X.a w₁] * w₂` equals `X.a (w₁ * w₂)`. -/
theorem semigroupSemialgebra_a_of_mul_left (X : semigroupTypeMonad.{u}.Semialgebra)
    (w₁ w₂ : FreeSemigroup X.A) : X.a (FreeSemigroup.of (X.a w₁) * w₂) = X.a (w₁ * w₂) := by
  have h1 := semigroupSemialgebra_a_of_mul_of X (FreeSemigroup.of (X.a w₁)) w₂
  rw [semigroupSemialgebra_a_of_a X w₁] at h1
  exact h1.symm.trans (semigroupSemialgebra_a_of_mul_of X w₁ w₂)

/-- Applying `X.a` to `w₁ * [X.a w₂]` equals `X.a (w₁ * w₂)`. -/
theorem semigroupSemialgebra_a_mul_of_right (X : semigroupTypeMonad.{u}.Semialgebra)
    (w₁ w₂ : FreeSemigroup X.A) : X.a (w₁ * FreeSemigroup.of (X.a w₂)) = X.a (w₁ * w₂) := by
  have h1 := semigroupSemialgebra_a_of_mul_of X w₁ (FreeSemigroup.of (X.a w₂))
  rw [semigroupSemialgebra_a_of_a X w₂] at h1
  exact h1.symm.trans (semigroupSemialgebra_a_of_mul_of X w₁ w₂)

private lemma semigroupSemialgebra_pair_assoc (X : semigroupTypeMonad.{u}.Semialgebra)
    (x y z : X.A) :
    X.a (FreeSemigroup.of (X.a (FreeSemigroup.of x * FreeSemigroup.of y)) * FreeSemigroup.of z) =
      X.a (FreeSemigroup.of x *
        FreeSemigroup.of (X.a (FreeSemigroup.of y * FreeSemigroup.of z))) := by
  rw [semigroupSemialgebra_a_of_mul_left X, semigroupSemialgebra_a_mul_of_right X, mul_assoc]

private lemma semigroupMap_comm_word {X Y : Type u} {aX : semigroupTypeMonad.obj X ⟶ X}
    {aY : semigroupTypeMonad.obj Y ⟶ Y} {f : X ⟶ Y}
    (hf : semigroupTypeMonad.map f ≫ aY = aX ≫ f) (w : FreeSemigroup X) :
    f (aX w) = aY (FreeSemigroup.map f w) :=
  ((congrArg aY (semigroupTypeMonad_map_apply f w)).symm.trans
    (congrArg (fun φ : semigroupTypeMonad.obj X ⟶ Y ↦ φ w) hf)).symm

/-- Evaluation of a non-empty word `FreeSemigroup A → A` using an associative operation `mulOp`
and generator map `f : A → A`. -/
def semigroupSemiWordLift {A : Type u} (mulOp : A → A → A)
    (hmul : ∀ x y z : A, mulOp (mulOp x y) z = mulOp x (mulOp y z))
    (f : A → A) : FreeSemigroup A → A :=
  let inst : Semigroup A := { mul := mulOp, mul_assoc := hmul }
  @FreeSemigroup.lift A A inst f

@[simp, grind =] lemma semigroupSemiWordLift_of {A : Type u} (mulOp : A → A → A)
    (hmul : ∀ x y z : A, mulOp (mulOp x y) z = mulOp x (mulOp y z)) (f : A → A) (x : A) :
    semigroupSemiWordLift mulOp hmul f (FreeSemigroup.of x) = f x := rfl

@[simp, grind =] lemma semigroupSemiWordLift_mul {A : Type u} (mulOp : A → A → A)
    (hmul : ∀ x y z : A, mulOp (mulOp x y) z = mulOp x (mulOp y z))
    (f : A → A) (w₁ w₂ : FreeSemigroup A) :
    semigroupSemiWordLift mulOp hmul f (w₁ * w₂) =
      mulOp (semigroupSemiWordLift mulOp hmul f w₁) (semigroupSemiWordLift mulOp hmul f w₂) := by
  let inst : Semigroup A := { mul := mulOp, mul_assoc := hmul }
  exact (@FreeSemigroup.lift A A inst f).map_mul' w₁ w₂

private lemma wordLift_semialgebra_eq (X : semigroupTypeMonad.{u}.Semialgebra)
    (hmul : ∀ x y z : X.A,
      X.a (FreeSemigroup.of (X.a (FreeSemigroup.of x * FreeSemigroup.of y)) *
          FreeSemigroup.of z) =
        X.a (FreeSemigroup.of x *
          FreeSemigroup.of (X.a (FreeSemigroup.of y * FreeSemigroup.of z))))
    (w : FreeSemigroup X.A) :
    semigroupSemiWordLift (fun a b ↦ X.a (FreeSemigroup.of a * FreeSemigroup.of b)) hmul
      (fun x ↦ X.a (FreeSemigroup.of x)) w = X.a w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 x w _ ihw =>
    rw [semigroupSemiWordLift_mul, semigroupSemiWordLift_of, ihw]
    exact semigroupSemialgebra_a_of_mul_of X (FreeSemigroup.of x) w

private lemma modelCat_eqToHom_hom {L : Language.{0, 0}} {V : L.Variety}
    {P Q : Variety.ModelCat.{0, 0, u} V} (h : P = Q) (z : P) :
    (eqToHom h).hom z = cast (congrArg Quasivariety.ModelCat.carrier h) z := by subst h; rfl

end SemigroupMonad

section SemigroupAlgPresentation

/-- Function symbols for the algebraic theory of semigroups: a binary operation `mul : 2`. -/
inductive SemigroupAlgFunc : ℕ → Type | mul : SemigroupAlgFunc 2 deriving DecidableEq

/-- First-order algebraic signature `{· : 2}` of semigroups with empty relations. -/
def semigroupAlgLanguage : Language.{0, 0} where
  Functions := SemigroupAlgFunc
  Relations _ := Empty

/-- `semigroupAlgLanguage` has empty relations and is therefore algebraic. -/
instance instIsAlgebraicSemigroupAlgLanguage : semigroupAlgLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- The binary operation symbol `·` in `semigroupAlgLanguage`. -/
abbrev semigroupAlgMulFunc : semigroupAlgLanguage.Functions 2 := SemigroupAlgFunc.mul

/-- Extracted binary operation `· : A → A → A` of a `semigroupAlgLanguage`-structure `A`. -/
def semigroupAlgMulOp (A : Type u) [semigroupAlgLanguage.Structure A] (x y : A) : A :=
  Structure.funMap semigroupAlgMulFunc ![x, y]
lemma semigroupAlgMulOp_def (A : Type u) [semigroupAlgLanguage.Structure A] (x y : A) :
    semigroupAlgMulOp A x y = Structure.funMap semigroupAlgMulFunc ![x, y] := rfl

/-- Associativity equation `(x · y) · z = x · (y · z)` over `semigroupAlgLanguage`. -/
def semigroupAlgAssocEq : semigroupAlgLanguage.FinEquation :=
  ⟨3, semigroupAlgMulFunc.apply₂
        (semigroupAlgMulFunc.apply₂ (Term.var 0) (Term.var 1)) (Term.var 2),
      semigroupAlgMulFunc.apply₂ (Term.var 0)
        (semigroupAlgMulFunc.apply₂ (Term.var 1) (Term.var 2))⟩

/-- Equational variety of semigroups `{(x · y) · z = x · (y · z)}` over `semigroupAlgLanguage`. -/
def semigroupAlgVariety : semigroupAlgLanguage.Variety := ⟨{semigroupAlgAssocEq}⟩
lemma semigroupAlgVariety_def : semigroupAlgVariety = ⟨{semigroupAlgAssocEq}⟩ := rfl

/-- A `semigroupAlgLanguage`-structure models `semigroupAlgVariety` iff `·` is associative. -/
@[grind =] theorem semigroupAlgVariety_models_iff (A : Type u)
    [semigroupAlgLanguage.Structure A] :
    semigroupAlgVariety.Models A ↔ ∀ x y z : A,
      semigroupAlgMulOp A (semigroupAlgMulOp A x y) z =
        semigroupAlgMulOp A x (semigroupAlgMulOp A y z) := by
  rw [Variety.models_iff, semigroupAlgVariety_def]
  refine ⟨fun h x y z ↦ ?_, fun has _ h v ↦ ?_⟩
  · simpa [semigroupAlgAssocEq, semigroupAlgMulOp] using h semigroupAlgAssocEq rfl ![x, y, z]
  · subst h; dsimp only [semigroupAlgAssocEq] at v ⊢
    simpa [semigroupAlgMulOp] using has (v 0) (v 1) (v 2)

@[instance_reducible] private def semigroupAlgStructureOfMul {A : Type u} (mulOp : A → A → A) :
    semigroupAlgLanguage.Structure A where
  funMap := fun {_} f v ↦ match f with | .mul => mulOp (v 0) (v 1)
  RelMap := fun {_} r _ ↦ Empty.elim r

private def semigroupAlgEval (A : Variety.ModelCat.{0, 0, u} semigroupAlgVariety) :
    FreeSemigroup A → A :=
  semigroupSemiWordLift (semigroupAlgMulOp A)
    ((semigroupAlgVariety_models_iff A).mp A.models_variety) _root_.id

private lemma semigroupAlgEval_assoc (A : Variety.ModelCat.{0, 0, u} semigroupAlgVariety)
    (L : FreeSemigroup (FreeSemigroup A)) :
    semigroupAlgEval A (FreeSemigroup.lift _root_.id L) =
      semigroupAlgEval A (FreeSemigroup.map (semigroupAlgEval A) L) := by
  induction L using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ ihL =>
    dsimp only [semigroupAlgEval] at ihL ⊢
    rw [FreeSemigroup.lift_of_mul, id_eq, map_mul, FreeSemigroup.map_of,
      semigroupSemiWordLift_mul, semigroupSemiWordLift_mul, semigroupSemiWordLift_of, id_eq, ihL]

private def semigroupAlgModelCatToAlgebra :
    Variety.ModelCat.{0, 0, u} semigroupAlgVariety ⥤ semigroupTypeMonad.{u}.Algebra where
  obj A :=
    { A := A, a := ↾(semigroupAlgEval A), unit := rfl
      assoc := by
        ext (L : FreeSemigroup (FreeSemigroup A.carrier))
        exact (congrArg (semigroupAlgEval A) (semigroupTypeMonad_μ_app_apply A.carrier L)).trans
          ((semigroupAlgEval_assoc A L).trans (congrArg (semigroupAlgEval A)
            (semigroupTypeMonad_map_apply (↾(semigroupAlgEval A)) L)).symm) }
  map {A B} f :=
    { f := ↾f.hom
      h := by
        have hm : ∀ x y : A, f.hom (semigroupAlgMulOp A x y) =
            semigroupAlgMulOp B (f.hom x) (f.hom y) := fun x y ↦ by
          have hf : (⇑f.hom ∘ ![x, y]) = ![f.hom x, f.hom y] :=
            funext fun i ↦ by fin_cases i <;> rfl
          rw [semigroupAlgMulOp_def, semigroupAlgMulOp_def, ← hf]
          exact f.hom.map_fun SemigroupAlgFunc.mul ![x, y]
        ext (w : FreeSemigroup A.carrier)
        refine (congrArg (semigroupAlgEval B)
          (semigroupTypeMonad_map_apply (↾f.hom) w)).trans ?_
        change semigroupAlgEval B (FreeSemigroup.map f.hom w) = f.hom (semigroupAlgEval A w)
        induction w using FreeSemigroup.recOnMul with
        | ih1 _ => rfl
        | ih2 _ _ _ ihw =>
          dsimp only [semigroupAlgEval] at ihw ⊢
          rw [map_mul, FreeSemigroup.map_of, semigroupSemiWordLift_mul, semigroupSemiWordLift_mul,
            semigroupSemiWordLift_of, semigroupSemiWordLift_of, id_eq, id_eq, ihw, hm] }

private def semigroupAlgAlgebraToModelCat :
    semigroupTypeMonad.{u}.Algebra ⥤ Variety.ModelCat.{0, 0, u} semigroupAlgVariety where
  obj X :=
    @Variety.ModelCat.of semigroupAlgLanguage semigroupAlgVariety X.A
      (semigroupAlgStructureOfMul fun x y ↦ X.a (FreeSemigroup.of x * FreeSemigroup.of y))
      (by
        let X₀ : semigroupTypeMonad.Semialgebra := { A := X.A, a := X.a, assoc := X.assoc }
        let _ := semigroupAlgStructureOfMul
          fun x y ↦ X.a (FreeSemigroup.of x * FreeSemigroup.of y)
        exact (semigroupAlgVariety_models_iff X.A).mpr (semigroupSemialgebra_pair_assoc X₀))
  map f :=
    Quasivariety.ModelCat.ofHom
      { toFun := f.f
        map_fun' := fun {_} op v ↦ by
          cases op
          exact semigroupMap_comm_word f.h (FreeSemigroup.of (v 0) * FreeSemigroup.of (v 1))
        map_rel' := fun {_} r _ ↦ Empty.elim r }

/-- The variety `semigroupAlgVariety` of semigroups concretely presents `semigroupTypeMonad`. -/
theorem semigroupAlgVariety_presentsMonad :
    Variety.PresentsMonad.{0, 0, u} semigroupAlgVariety semigroupTypeMonad.{u} := by
  refine ⟨semigroupAlgModelCatToAlgebra, semigroupAlgAlgebraToModelCat, ?_, ?_, rfl⟩
  · have hobj : ∀ A : Variety.ModelCat.{0, 0, u} semigroupAlgVariety,
        semigroupAlgAlgebraToModelCat.obj (semigroupAlgModelCatToAlgebra.obj A) = A := fun A ↦ by
      have hstr : semigroupAlgStructureOfMul
          (fun x y : A ↦ semigroupAlgEval A (FreeSemigroup.of x * FreeSemigroup.of y)) =
            A.str := by
        refine Language.Structure.ext (funext fun _ ↦ funext fun op ↦ funext fun v ↦ ?_)
          (funext fun _ ↦ funext fun r ↦ Empty.elim r)
        cases op
        exact (semigroupSemiWordLift_mul _ _ _ (FreeSemigroup.of (v 0))
          (FreeSemigroup.of (v 1))).trans
            (congrArg (A.str.funMap .mul) (funext fun i ↦ by fin_cases i <;> rfl))
      cases A with | mk _ _ =>
      rename_i str
      dsimp only [semigroupAlgAlgebraToModelCat, semigroupAlgModelCatToAlgebra] at hstr ⊢
      rw [Variety.ModelCat.of_def, Quasivariety.ModelCat.of_def]
      congr 1; exact proof_irrel_heq _ _
    refine CategoryTheory.Functor.ext hobj fun A B f ↦ ?_
    ext x; change f.hom x = (eqToHom (hobj B).symm).hom (f.hom ((eqToHom (hobj A)).hom x))
    rw [modelCat_eqToHom_hom, modelCat_eqToHom_hom]; rfl
  · have hobj : ∀ X : semigroupTypeMonad.{u}.Algebra,
        semigroupAlgModelCatToAlgebra.obj (semigroupAlgAlgebraToModelCat.obj X) = X := fun X ↦ by
      let X₀ : semigroupTypeMonad.Semialgebra := { A := X.A, a := X.a, assoc := X.assoc }
      have hfn : (fun x : X.A ↦ X.a (FreeSemigroup.of x)) = _root_.id :=
        funext fun x ↦ congrArg (fun φ : X.A ⟶ X.A ↦ φ x) X.unit
      have ha : ∀ w : FreeSemigroup X.A,
          semigroupAlgEval (semigroupAlgAlgebraToModelCat.obj X) w = X.a w := fun w ↦ by
        have h := wordLift_semialgebra_eq X₀ (semigroupSemialgebra_pair_assoc X₀) w
        rw [hfn] at h; exact h
      cases X with | mk _ _ _ _ =>
      dsimp only [semigroupAlgModelCatToAlgebra]; congr 1; ext w; exact ha w
    refine CategoryTheory.Functor.ext hobj fun X Y f ↦ ?_
    ext x
    have eqToHom_f : ∀ {P Q : semigroupTypeMonad.{u}.Algebra} (h : P = Q) (z : P.A),
        (eqToHom h).f z = cast (congrArg Monad.Algebra.A h) z := by intro _ _ h _; subst h; rfl
    change f.f x = (eqToHom (hobj Y).symm).f (f.f ((eqToHom (hobj X)).f x))
    rw [eqToHom_f, eqToHom_f]; rfl

end SemigroupAlgPresentation

section AlgebraicPresentation

/-- Function symbols for the algebraic theory of semigroup-semialgebras: `a : 1` and `mul : 2`. -/
inductive SemigroupSemiFunc : ℕ → Type
  | a : SemigroupSemiFunc 1
  | mul : SemigroupSemiFunc 2
  deriving DecidableEq

/-- First-order algebraic signature `Σ^s_+ = {a : 1, · : 2}` with empty relations. -/
def semigroupSemiLanguage : Language.{0, 0} where
  Functions := SemigroupSemiFunc
  Relations _ := Empty

/-- `semigroupSemiLanguage` has empty relations and is therefore algebraic. -/
instance instIsAlgebraicSemigroupSemiLanguage : semigroupSemiLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- The unary operation symbol `a` in `semigroupSemiLanguage`. -/
abbrev semigroupSemiAFunc : semigroupSemiLanguage.Functions 1 := SemigroupSemiFunc.a
/-- The binary operation symbol `·` in `semigroupSemiLanguage`. -/
abbrev semigroupSemiMulFunc : semigroupSemiLanguage.Functions 2 := SemigroupSemiFunc.mul

/-- Extracted unary operation `a : A → A` of a `semigroupSemiLanguage`-structure `A`. -/
def semigroupSemiAOp (A : Type u) [semigroupSemiLanguage.Structure A] (x : A) : A :=
  Structure.funMap semigroupSemiAFunc ![x]
lemma semigroupSemiAOp_def (A : Type u) [semigroupSemiLanguage.Structure A] (x : A) :
    semigroupSemiAOp A x = Structure.funMap semigroupSemiAFunc ![x] := rfl

/-- Extracted binary operation `· : A → A → A` of a `semigroupSemiLanguage`-structure `A`. -/
def semigroupSemiMulOp (A : Type u) [semigroupSemiLanguage.Structure A] (x y : A) : A :=
  Structure.funMap semigroupSemiMulFunc ![x, y]
lemma semigroupSemiMulOp_def (A : Type u) [semigroupSemiLanguage.Structure A] (x y : A) :
    semigroupSemiMulOp A x y = Structure.funMap semigroupSemiMulFunc ![x, y] := rfl

/-- Enumeration of the four equational axioms of `E^s_+`:
`a(a(x)) = a(x)`, `a(x · y) = x · y`, `a(x) · a(y) = x · y`, and `(x · y) · z = x · (y · z)`. -/
inductive SemigroupSemiAxiom : Type | idempA | aMul | mulA | mulAssoc deriving DecidableEq

/-- Finitary equation in `semigroupSemiLanguage` corresponding to each `SemigroupSemiAxiom`. -/
def SemigroupSemiAxiom.toFinEquation : SemigroupSemiAxiom → semigroupSemiLanguage.FinEquation
  | .idempA => ⟨1, semigroupSemiAFunc.apply₁ (semigroupSemiAFunc.apply₁ (Term.var 0)),
      semigroupSemiAFunc.apply₁ (Term.var 0)⟩
  | .aMul => ⟨2,
      semigroupSemiAFunc.apply₁ (semigroupSemiMulFunc.apply₂ (Term.var 0) (Term.var 1)),
      semigroupSemiMulFunc.apply₂ (Term.var 0) (Term.var 1)⟩
  | .mulA => ⟨2, semigroupSemiMulFunc.apply₂ (semigroupSemiAFunc.apply₁ (Term.var 0))
      (semigroupSemiAFunc.apply₁ (Term.var 1)),
      semigroupSemiMulFunc.apply₂ (Term.var 0) (Term.var 1)⟩
  | .mulAssoc => ⟨3, semigroupSemiMulFunc.apply₂
      (semigroupSemiMulFunc.apply₂ (Term.var 0) (Term.var 1)) (Term.var 2),
      semigroupSemiMulFunc.apply₂ (Term.var 0)
        (semigroupSemiMulFunc.apply₂ (Term.var 1) (Term.var 2))⟩

/-- The equational variety `E^s_+` over `semigroupSemiLanguage`. -/
def semigroupSemiVariety : semigroupSemiLanguage.Variety :=
  ⟨Set.range SemigroupSemiAxiom.toFinEquation⟩
lemma semigroupSemiVariety_def :
    semigroupSemiVariety = ⟨Set.range SemigroupSemiAxiom.toFinEquation⟩ := rfl

/-- Characterization of models of `semigroupSemiVariety`. -/
@[grind =] theorem semigroupSemiVariety_models_iff (A : Type u)
    [semigroupSemiLanguage.Structure A] :
    semigroupSemiVariety.Models A ↔
      (∀ x : A, semigroupSemiAOp A (semigroupSemiAOp A x) = semigroupSemiAOp A x) ∧
      (∀ x y : A, semigroupSemiAOp A (semigroupSemiMulOp A x y) = semigroupSemiMulOp A x y) ∧
      (∀ x y : A, semigroupSemiMulOp A (semigroupSemiAOp A x) (semigroupSemiAOp A y) =
        semigroupSemiMulOp A x y) ∧
      (∀ x y z : A, semigroupSemiMulOp A (semigroupSemiMulOp A x y) z =
        semigroupSemiMulOp A x (semigroupSemiMulOp A y z)) := by
  rw [Variety.models_iff, semigroupSemiVariety_def]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩, ?_⟩
  · simpa [SemigroupSemiAxiom.toFinEquation, semigroupSemiAOp] using
      h SemigroupSemiAxiom.idempA.toFinEquation ⟨.idempA, rfl⟩ (fun _ ↦ x)
  · simpa [SemigroupSemiAxiom.toFinEquation, semigroupSemiAOp, semigroupSemiMulOp] using
      h SemigroupSemiAxiom.aMul.toFinEquation ⟨.aMul, rfl⟩ ![x, y]
  · simpa [SemigroupSemiAxiom.toFinEquation, semigroupSemiAOp, semigroupSemiMulOp] using
      h SemigroupSemiAxiom.mulA.toFinEquation ⟨.mulA, rfl⟩ ![x, y]
  · simpa [SemigroupSemiAxiom.toFinEquation, semigroupSemiMulOp] using
      h SemigroupSemiAxiom.mulAssoc.toFinEquation ⟨.mulAssoc, rfl⟩ ![x, y, z]
  · rintro ⟨ha, ham, hma, has⟩ _ ⟨ax, rfl⟩ v
    cases ax <;> dsimp only [SemigroupSemiAxiom.toFinEquation] at v ⊢
    · simpa [semigroupSemiAOp] using ha (v 0)
    · simpa [semigroupSemiAOp, semigroupSemiMulOp] using ham (v 0) (v 1)
    · simpa [semigroupSemiAOp, semigroupSemiMulOp] using hma (v 0) (v 1)
    · simpa [semigroupSemiMulOp] using has (v 0) (v 1) (v 2)

/-- Build a `semigroupSemiLanguage.Structure` from `aOp : A → A` and `mulOp : A → A → A`. -/
@[instance_reducible]
def semigroupSemiStructureOfOps {A : Type u} (aOp : A → A) (mulOp : A → A → A) :
    semigroupSemiLanguage.Structure A where
  funMap := fun {n} f v ↦ match n, f with | _, .a => aOp (v 0) | _, .mul => mulOp (v 0) (v 1)
  RelMap := fun {_} r _ ↦ Empty.elim r

/-- Characterization of `semigroupSemiLanguage`-homomorphisms between structures. -/
theorem semigroupSemiLanguage_hom_iff {A B : Type u}
    [semigroupSemiLanguage.Structure A] [semigroupSemiLanguage.Structure B] (f : A → B) :
    (∀ {n} (op : semigroupSemiLanguage.Functions n) (v : Fin n → A),
      f (Structure.funMap op v) = Structure.funMap op (f ∘ v)) ↔
      (∀ x : A, f (semigroupSemiAOp A x) = semigroupSemiAOp B (f x)) ∧
        (∀ x y : A, f (semigroupSemiMulOp A x y) = semigroupSemiMulOp B (f x) (f y)) := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun x y ↦ ?_⟩, ?_⟩
  · have hf : f ∘ ![x] = ![f x] := funext fun i ↦ by fin_cases i; rfl
    rw [semigroupSemiAOp_def, semigroupSemiAOp_def, ← hf]; exact h SemigroupSemiFunc.a ![x]
  · have hf : f ∘ ![x, y] = ![f x, f y] := funext fun i ↦ by fin_cases i <;> rfl
    rw [semigroupSemiMulOp_def, semigroupSemiMulOp_def, ← hf]
    exact h SemigroupSemiFunc.mul ![x, y]
  · rintro ⟨ha, hm⟩ _ op v
    cases op with
    | a =>
      have hv : ![v 0] = v := funext fun i ↦ by fin_cases i; rfl
      have hfv : f ∘ ![v 0] = ![f (v 0)] := funext fun i ↦ by fin_cases i; rfl
      rw [← hv, hfv]; exact ha (v 0)
    | mul =>
      have hv : ![v 0, v 1] = v := funext fun i ↦ by fin_cases i <;> rfl
      have hfv : f ∘ ![v 0, v 1] = ![f (v 0), f (v 1)] := funext fun i ↦ by fin_cases i <;> rfl
      rw [← hv, hfv]; exact hm (v 0) (v 1)

private lemma semigroupSemiStructure_eq_of_ops
    {A : Variety.ModelCat.{0, 0, u} semigroupSemiVariety} :
    semigroupSemiStructureOfOps (semigroupSemiAOp A) (semigroupSemiMulOp A) = A.str := by
  refine Language.Structure.ext (funext fun _ ↦ funext fun op ↦ funext fun v ↦ ?_)
    (funext fun _ ↦ funext fun r ↦ Empty.elim r)
  cases op with
  | a => exact congrArg (A.str.funMap .a) (funext fun i ↦ by fin_cases i; rfl)
  | mul => exact congrArg (A.str.funMap .mul) (funext fun i ↦ by fin_cases i <;> rfl)

/-- Evaluation map `FreeSemigroup A → A` of a `(Σ^s_+, E^s_+)`-model `A`, sending
`[x₁, ..., xₙ]` to `a(x₁) · ... · a(xₙ)`. -/
def semigroupSemiEval (A : Variety.ModelCat.{0, 0, u} semigroupSemiVariety) :
    FreeSemigroup A → A :=
  semigroupSemiWordLift (semigroupSemiMulOp A)
    ((semigroupSemiVariety_models_iff A).mp A.models_variety).2.2.2 (semigroupSemiAOp A)

lemma semigroupSemiEval_def (A : Variety.ModelCat.{0, 0, u} semigroupSemiVariety) :
    semigroupSemiEval A = semigroupSemiWordLift (semigroupSemiMulOp A)
      ((semigroupSemiVariety_models_iff A).mp A.models_variety).2.2.2 (semigroupSemiAOp A) := rfl

@[simp, grind =] lemma semigroupSemiEval_of (A : Variety.ModelCat.{0, 0, u} semigroupSemiVariety)
    (x : A) : semigroupSemiEval A (FreeSemigroup.of x) = semigroupSemiAOp A x := rfl
@[simp, grind =] lemma semigroupSemiEval_mul (A : Variety.ModelCat.{0, 0, u} semigroupSemiVariety)
    (w₁ w₂ : FreeSemigroup A) :
    semigroupSemiEval A (w₁ * w₂) =
      semigroupSemiMulOp A (semigroupSemiEval A w₁) (semigroupSemiEval A w₂) :=
  semigroupSemiWordLift_mul _ _ _ w₁ w₂

/-- For every non-empty word `w : FreeSemigroup A` in a `(Σ^s_+, E^s_+)`-model `A`,
`a (semigroupSemiEval A w) = semigroupSemiEval A w`. -/
theorem aOp_semigroupSemiEval (A : Variety.ModelCat.{0, 0, u} semigroupSemiVariety)
    (w : FreeSemigroup A) :
    semigroupSemiAOp A (semigroupSemiEval A w) = semigroupSemiEval A w := by
  have hmod := (semigroupSemiVariety_models_iff A).mp A.models_variety
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => exact hmod.1 x
  | ih2 _ _ _ _ => rw [semigroupSemiEval_mul]; exact hmod.2.1 _ _

/-- For every word `w : FreeSemigroup A` of length `≥ 2` in a `(Σ^s_+, E^s_+)`-model `A`,
evaluating `a(x₁) · ... · a(xₙ)` equals both the bare product `x₁ · ... · xₙ` and
`a(x₁ · ... · xₙ)`. -/
theorem semigroupSemiEval_length_ge_two (A : Variety.ModelCat.{0, 0, u} semigroupSemiVariety)
    (w : FreeSemigroup A) (hw : 2 ≤ w.length) :
    let rawEval : FreeSemigroup A → A :=
      semigroupSemiWordLift (semigroupSemiMulOp A)
        ((semigroupSemiVariety_models_iff A).mp A.models_variety).2.2.2 _root_.id
    semigroupSemiEval A w = rawEval w ∧ semigroupSemiAOp A (rawEval w) = rawEval w := by
  intro rawEval
  have hmod := (semigroupSemiVariety_models_iff A).mp A.models_variety
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => simp at hw
  | ih2 x w _ ihw =>
    rcases w with ⟨y, _ | ⟨z, zs⟩⟩
    · change semigroupSemiEval A (FreeSemigroup.of x * FreeSemigroup.of y) =
          rawEval (FreeSemigroup.of x * FreeSemigroup.of y) ∧
        semigroupSemiAOp A (rawEval (FreeSemigroup.of x * FreeSemigroup.of y)) =
          rawEval (FreeSemigroup.of x * FreeSemigroup.of y)
      dsimp only [rawEval]
      rw [semigroupSemiEval_mul, semigroupSemiEval_of, semigroupSemiEval_of,
        semigroupSemiWordLift_mul, semigroupSemiWordLift_of, semigroupSemiWordLift_of, id_eq]
      exact ⟨hmod.2.2.1 x y, hmod.2.1 x y⟩
    · obtain ⟨ih1, ih2⟩ := ihw (by simp [FreeSemigroup.length])
      rw [semigroupSemiEval_mul, semigroupSemiEval_of, ih1]
      dsimp only [rawEval] at ih2 ⊢
      rw [semigroupSemiWordLift_mul, semigroupSemiWordLift_of, id_eq]
      exact ⟨(congrArg (semigroupSemiMulOp A (semigroupSemiAOp A x)) ih2.symm).trans
        (hmod.2.2.1 _ _), hmod.2.1 _ _⟩

/-- Associativity law for `semigroupSemiEval A`: `semigroupSemiEval A` is a
`semigroupTypeMonad`-semialgebra structure on `A`. -/
theorem semigroupSemiEval_assoc (A : Variety.ModelCat.{0, 0, u} semigroupSemiVariety)
    (L : FreeSemigroup (FreeSemigroup A)) :
    semigroupSemiEval A (FreeSemigroup.lift _root_.id L) =
      semigroupSemiEval A (FreeSemigroup.map (semigroupSemiEval A) L) := by
  induction L using FreeSemigroup.recOnMul with
  | ih1 _ =>
    rw [FreeSemigroup.lift_of, id_eq, FreeSemigroup.map_of, semigroupSemiEval_of,
      aOp_semigroupSemiEval]
  | ih2 _ _ _ ihL =>
    rw [FreeSemigroup.lift_of_mul, id_eq, map_mul, FreeSemigroup.map_of, semigroupSemiEval_mul,
      semigroupSemiEval_mul, semigroupSemiEval_of, aOp_semigroupSemiEval, ihL]

/-- Forward functor from `(Σ^s_+, E^s_+)`-algebras (`Variety.ModelCat semigroupSemiVariety`) to
`semigroupTypeMonad`-semialgebras, sending `(A, a, ·)` to `(A, semigroupSemiEval A)`. -/
@[simps obj_A obj_a map_f]
def semigroupSemiModelCatToSemialgebra :
    Variety.ModelCat.{0, 0, u} semigroupSemiVariety ⥤ semigroupTypeMonad.{u}.Semialgebra where
  obj A :=
    { A := A, a := ↾(semigroupSemiEval A)
      assoc := by
        ext (L : FreeSemigroup (FreeSemigroup A.carrier))
        exact (congrArg (semigroupSemiEval A) (semigroupTypeMonad_μ_app_apply A.carrier L)).trans
          ((semigroupSemiEval_assoc A L).trans (congrArg (semigroupSemiEval A)
            (semigroupTypeMonad_map_apply (↾(semigroupSemiEval A)) L)).symm) }
  map {A B} f :=
    { f := ↾f.hom
      h := by
        have hhom := (semigroupSemiLanguage_hom_iff f.hom).mp (fun op v ↦ f.hom.map_fun op v)
        ext (w : FreeSemigroup A.carrier)
        refine (congrArg (semigroupSemiEval B) (semigroupTypeMonad_map_apply (↾f.hom) w)).trans ?_
        change semigroupSemiEval B (FreeSemigroup.map f.hom w) = f.hom (semigroupSemiEval A w)
        induction w using FreeSemigroup.recOnMul with
        | ih1 x => rw [FreeSemigroup.map_of, semigroupSemiEval_of, semigroupSemiEval_of, hhom.1]
        | ih2 x _ _ ihw =>
          rw [map_mul, FreeSemigroup.map_of, semigroupSemiEval_mul, semigroupSemiEval_mul,
            semigroupSemiEval_of, semigroupSemiEval_of, (hhom.1 x).symm, ihw, (hhom.2 _ _).symm] }

attribute [local grind =] semigroupSemiModelCatToSemialgebra_obj_A
  semigroupSemiModelCatToSemialgebra_obj_a semigroupSemiModelCatToSemialgebra_map_f

/-- Extracting `X.a [x]` and `X.a [x, y]` from a `semigroupTypeMonad`-semialgebra `X` yields a
model of `semigroupSemiVariety`. -/
theorem semigroupSemialgebra_models_variety (X : semigroupTypeMonad.{u}.Semialgebra) :
    let strX := semigroupSemiStructureOfOps (fun x ↦ X.a (FreeSemigroup.of x))
      (fun x y ↦ X.a (FreeSemigroup.of x * FreeSemigroup.of y))
    @Variety.Models semigroupSemiLanguage semigroupSemiVariety X.A strX := by
  let _ := semigroupSemiStructureOfOps (fun x ↦ X.a (FreeSemigroup.of x))
    (fun x y ↦ X.a (FreeSemigroup.of x * FreeSemigroup.of y))
  exact (semigroupSemiVariety_models_iff X.A).mpr
    ⟨fun x ↦ semigroupSemialgebra_a_of_a X (FreeSemigroup.of x),
      fun x y ↦ semigroupSemialgebra_a_of_a X (FreeSemigroup.of x * FreeSemigroup.of y),
      fun x y ↦ semigroupSemialgebra_a_of_mul_of X (FreeSemigroup.of x) (FreeSemigroup.of y),
      semigroupSemialgebra_pair_assoc X⟩

/-- Inverse functor from `semigroupTypeMonad`-semialgebras to `(Σ^s_+, E^s_+)`-algebras,
extracting `a x := X.a [x]` and `x · y := X.a [x, y]`. -/
@[simps! obj_carrier map_hom]
def semigroupSemiSemialgebraToModelCat :
    semigroupTypeMonad.{u}.Semialgebra ⥤ Variety.ModelCat.{0, 0, u} semigroupSemiVariety where
  obj X :=
    @Variety.ModelCat.of semigroupSemiLanguage semigroupSemiVariety X.A
      (semigroupSemiStructureOfOps (fun x ↦ X.a (FreeSemigroup.of x))
        (fun x y ↦ X.a (FreeSemigroup.of x * FreeSemigroup.of y)))
      (semigroupSemialgebra_models_variety X)
  map {X Y} f :=
    Quasivariety.ModelCat.ofHom
      { toFun := f.f
        map_fun' := by
          let strX := semigroupSemiStructureOfOps (fun x ↦ X.a (FreeSemigroup.of x))
            (fun x y ↦ X.a (FreeSemigroup.of x * FreeSemigroup.of y))
          let strY := semigroupSemiStructureOfOps (fun x ↦ Y.a (FreeSemigroup.of x))
            (fun x y ↦ Y.a (FreeSemigroup.of x * FreeSemigroup.of y))
          intro _ op v
          exact (@semigroupSemiLanguage_hom_iff X.A Y.A strX strY f.f).mpr
            ⟨fun x ↦ semigroupMap_comm_word f.h (FreeSemigroup.of x),
              fun x y ↦ semigroupMap_comm_word f.h (FreeSemigroup.of x * FreeSemigroup.of y)⟩ op v
        map_rel' := fun {_} r _ ↦ Empty.elim r }

attribute [local grind =] semigroupSemiSemialgebraToModelCat_obj_carrier
  semigroupSemiSemialgebraToModelCat_map_hom

private lemma semigroupSemi_semialgebra_eqToHom_f
    {X Y : semigroupTypeMonad.{u}.Semialgebra} (h : X = Y) (x : X.A) :
    (eqToHom h).f x = cast (congrArg Semialgebra.A h) x := by subst h; rfl

/-- Strict left-inverse identity `semigroupSemiModelCatToSemialgebra ⋙
semigroupSemiSemialgebraToModelCat = 𝟭 (Variety.ModelCat semigroupSemiVariety)`. -/
theorem semigroupSemiModelCatToSemialgebra_comp_inv :
    semigroupSemiModelCatToSemialgebra.{u} ⋙ semigroupSemiSemialgebraToModelCat.{u} =
      𝟭 (Variety.ModelCat.{0, 0, u} semigroupSemiVariety) := by
  have hobj : ∀ A : Variety.ModelCat.{0, 0, u} semigroupSemiVariety,
      semigroupSemiSemialgebraToModelCat.obj (semigroupSemiModelCatToSemialgebra.obj A) = A := by
    intro A
    have hmul : (fun x y : A ↦ semigroupSemiEval A (FreeSemigroup.of x * FreeSemigroup.of y)) =
        semigroupSemiMulOp A := funext fun x ↦ funext fun y ↦
      (semigroupSemiEval_mul A (FreeSemigroup.of x) (FreeSemigroup.of y)).trans
        (((semigroupSemiVariety_models_iff A).mp A.models_variety).2.2.1 x y)
    have hstr : semigroupSemiStructureOfOps
        (fun x : A ↦ semigroupSemiEval A (FreeSemigroup.of x))
        (fun x y : A ↦ semigroupSemiEval A (FreeSemigroup.of x * FreeSemigroup.of y)) = A.str :=
      hmul ▸ semigroupSemiStructure_eq_of_ops
    cases A with | mk _ _ =>
    rename_i str
    dsimp only [semigroupSemiSemialgebraToModelCat, semigroupSemiModelCatToSemialgebra] at hstr ⊢
    rw [Variety.ModelCat.of_def, Quasivariety.ModelCat.of_def]
    congr 1; exact proof_irrel_heq _ _
  refine CategoryTheory.Functor.ext hobj fun A B f ↦ ?_
  ext x; change f.hom x = (eqToHom (hobj B).symm).hom (f.hom ((eqToHom (hobj A)).hom x))
  rw [modelCat_eqToHom_hom, modelCat_eqToHom_hom]; rfl

/-- Strict right-inverse identity `semigroupSemiSemialgebraToModelCat ⋙
semigroupSemiModelCatToSemialgebra = 𝟭 semigroupTypeMonad.Semialgebra`. -/
theorem semigroupSemiSemialgebraToModelCat_comp_to :
    semigroupSemiSemialgebraToModelCat.{u} ⋙ semigroupSemiModelCatToSemialgebra.{u} =
      𝟭 semigroupTypeMonad.{u}.Semialgebra := by
  have hobj : ∀ X : semigroupTypeMonad.{u}.Semialgebra,
      semigroupSemiModelCatToSemialgebra.obj (semigroupSemiSemialgebraToModelCat.obj X) = X := by
    intro X
    have ha : ∀ w : FreeSemigroup X.A,
        semigroupSemiEval (semigroupSemiSemialgebraToModelCat.obj X) w = X.a w :=
      wordLift_semialgebra_eq X _
    cases X with | mk _ _ _ =>
    dsimp only [semigroupSemiModelCatToSemialgebra]; congr 1; ext w; exact ha w
  refine CategoryTheory.Functor.ext hobj fun X Y f ↦ ?_
  apply Semialgebra.hom_ext; ext x
  change f.f x = (eqToHom (hobj Y).symm).f (f.f ((eqToHom (hobj X)).f x))
  rw [semigroupSemi_semialgebra_eqToHom_f, semigroupSemi_semialgebra_eqToHom_f]; rfl

/-- Strict isomorphism of categories between `(Σ^s_+, E^s_+)`-algebras and
`semigroupTypeMonad`-semialgebras. -/
@[simps] def semigroupSemiModelCatIsoSemialgebra :
    Cat.of.{u, u + 1} (Variety.ModelCat.{0, 0, u} semigroupSemiVariety) ≅
      Cat.of.{u, u + 1} semigroupTypeMonad.{u}.Semialgebra where
  hom := semigroupSemiModelCatToSemialgebra.toCatHom
  inv := semigroupSemiSemialgebraToModelCat.toCatHom
  hom_inv_id := congrArg Functor.toCatHom semigroupSemiModelCatToSemialgebra_comp_inv
  inv_hom_id := congrArg Functor.toCatHom semigroupSemiSemialgebraToModelCat_comp_to

/-- Equivalence of categories `Variety.ModelCat semigroupSemiVariety ≌
semigroupTypeMonad.Semialgebra` induced by the strict isomorphism over `Type u`. -/
@[simps! functor inverse] noncomputable def semigroupSemiModelCatEquivSemialgebra :
    Variety.ModelCat.{0, 0, u} semigroupSemiVariety ≌ semigroupTypeMonad.{u}.Semialgebra :=
  CategoryTheory.Equivalence.mk
    semigroupSemiModelCatToSemialgebra semigroupSemiSemialgebraToModelCat
    (eqToIso semigroupSemiModelCatToSemialgebra_comp_inv.symm)
    (eqToIso semigroupSemiSemialgebraToModelCat_comp_to)

/-- `semigroupSemiModelCatToSemialgebra` commutes strictly with the forgetful functors. -/
@[simp, grind =] theorem semigroupSemiModelCatToSemialgebra_comp_forget :
    semigroupSemiModelCatToSemialgebra.{u} ⋙ Semialgebra.forget semigroupTypeMonad =
      semigroupSemiVariety.modelCatForget := rfl

/-- `semigroupSemiSemialgebraToModelCat` commutes strictly with the forgetful functors. -/
@[simp, grind =] theorem semigroupSemiSemialgebraToModelCat_comp_forget :
    semigroupSemiSemialgebraToModelCat.{u} ⋙ semigroupSemiVariety.modelCatForget =
      Semialgebra.forget semigroupTypeMonad := rfl

/-- `semigroupSemiVariety` concretely presents the semialgebras of `semigroupTypeMonad`. -/
theorem semigroupSemiVariety_presentsSemialgebra :
    Variety.PresentsSemialgebra.{0, 0, u} semigroupSemiVariety semigroupTypeMonad.{u} :=
  ⟨semigroupSemiModelCatToSemialgebra, semigroupSemiSemialgebraToModelCat,
    semigroupSemiModelCatToSemialgebra_comp_inv, semigroupSemiSemialgebraToModelCat_comp_to,
    semigroupSemiModelCatToSemialgebra_comp_forget⟩

/-- Strict isomorphism of categories between `(Σ^s_+, E^s_+)`-algebras and Eilenberg–Moore
algebras for the semifree monad `semifree semigroupTypeMonad`. -/
noncomputable def semigroupSemiModelCatIsoSemifreeAlgebra :
    Cat.of.{u, u + 1} (Variety.ModelCat.{0, 0, u} semigroupSemiVariety) ≅
      Cat.of.{u, u + 1} (semifree semigroupTypeMonad.{u}).Algebra :=
  semigroupSemiModelCatIsoSemialgebra ≪≫ semialgebraIsoSemifreeAlgebra semigroupTypeMonad.{u}

end AlgebraicPresentation

section ConcreteWitness

/-- `semigroupSemiLanguage`-structure on `ℤ` with `a n := |n|` and `x · y := |x| + |y|`. -/
@[instance_reducible] def intSemigroupSemiStructure : semigroupSemiLanguage.Structure ℤ :=
  semigroupSemiStructureOfOps (fun n ↦ (n.natAbs : ℤ))
    (fun x y ↦ (x.natAbs : ℤ) + (y.natAbs : ℤ))

/-- `(ℤ, |·|, |·| + |·|)` models `semigroupSemiVariety`. -/
theorem int_models_semigroupSemiVariety :
    @Variety.Models semigroupSemiLanguage semigroupSemiVariety ℤ intSemigroupSemiStructure := by
  let _ := intSemigroupSemiStructure
  rw [semigroupSemiVariety_models_iff]
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · change ((x.natAbs : ℤ).natAbs : ℤ) = (x.natAbs : ℤ)
    exact_mod_cast Int.natAbs_natCast x.natAbs
  · change (((x.natAbs : ℤ) + (y.natAbs : ℤ)).natAbs : ℤ) = (x.natAbs : ℤ) + (y.natAbs : ℤ)
    exact_mod_cast Int.natAbs_natCast (x.natAbs + y.natAbs)
  · change (((x.natAbs : ℤ).natAbs : ℤ) + ((y.natAbs : ℤ).natAbs : ℤ)) = _
    simp only [Int.natAbs_natCast]; rfl
  · change ((((x.natAbs : ℤ) + (y.natAbs : ℤ)).natAbs : ℤ) + (z.natAbs : ℤ)) =
      (x.natAbs : ℤ) + (((y.natAbs : ℤ) + (z.natAbs : ℤ)).natAbs : ℤ)
    simp only [← Int.natCast_add, Int.natAbs_natCast, Nat.add_assoc]

/-- Concrete nontrivial `(Σ^s_+, E^s_+)`-algebra on `ℤ`. -/
def intSemigroupSemiModel : Variety.ModelCat.{0, 0, 0} semigroupSemiVariety :=
  @Variety.ModelCat.of semigroupSemiLanguage semigroupSemiVariety ℤ intSemigroupSemiStructure
    int_models_semigroupSemiVariety

/-- Corresponding `semigroupTypeMonad`-semialgebra on `ℤ`. -/
def intSemigroupSemialgebra : semigroupTypeMonad.{0}.Semialgebra :=
  semigroupSemiModelCatToSemialgebra.obj intSemigroupSemiModel

@[simp, grind =] lemma intSemigroupSemialgebra_A : intSemigroupSemialgebra.A = ℤ := rfl
@[simp, grind =] lemma intSemigroupSemialgebra_a_of (n : ℤ) :
    (dsimp% intSemigroupSemialgebra.a (FreeSemigroup.of n)) = (n.natAbs : ℤ) := rfl

/-- `intSemigroupSemialgebra` fails the semigroup-algebra unit law `η ≫ a = 𝟙 ℤ` at `-1`. -/
theorem intSemigroupSemialgebra_unit_ne :
    semigroupTypeMonad.η.app ℤ ≫
      (intSemigroupSemialgebra.a : semigroupTypeMonad.obj ℤ ⟶ ℤ) ≠ 𝟙 ℤ := by
  intro h; cases congrArg (fun φ : ℤ ⟶ ℤ ↦ φ (-1)) h

/-- The binary operation of `intSemigroupSemiModel` is non-constant (`1 · 2 ≠ 0 · 0`). -/
theorem intSemigroupSemiModel_mul_nontrivial :
    @semigroupSemiMulOp ℤ intSemigroupSemiStructure 1 2 ≠
      @semigroupSemiMulOp ℤ intSemigroupSemiStructure 0 0 := by decide

/-- Separating witness: `intSemigroupSemialgebra` does not lie in the essential image of
`Semialgebra.ofAlgebra semigroupTypeMonad`. -/
theorem not_mem_essImage_ofAlgebra_intSemigroupSemialgebra :
    ¬ (Semialgebra.ofAlgebra semigroupTypeMonad).essImage intSemigroupSemialgebra := by
  rintro ⟨A, ⟨e⟩⟩
  let f : A.A ⟶ ℤ := e.hom.f
  let g : ℤ ⟶ A.A := e.inv.f
  have hgf : f (g (-1)) = -1 :=
    congrArg (fun φ : ℤ ⟶ ℤ ↦ φ (-1)) (congrArg Semialgebra.Hom.f e.inv_hom_id)
  have hunit : A.a (FreeSemigroup.of (g (-1))) = g (-1) :=
    congrArg (fun φ : A.A ⟶ A.A ↦ φ (g (-1))) A.unit
  have hh := (semigroupMap_comm_word e.hom.h (FreeSemigroup.of (g (-1)))).symm
  change intSemigroupSemialgebra.a (FreeSemigroup.of (f (g (-1)))) =
    f (A.a (FreeSemigroup.of (g (-1)))) at hh
  rw [hgf, hunit, hgf] at hh; change (1 : ℤ) = -1 at hh; cases hh

end ConcreteWitness

end Papers.arxiv_2106_13489

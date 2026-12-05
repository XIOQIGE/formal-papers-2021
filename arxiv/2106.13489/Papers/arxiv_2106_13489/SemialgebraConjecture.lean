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

public import PaperLib.ModelTheory.UniversalAlgebra.SemialgebraPresentation
public import Papers.arxiv_2106_13489.DistributionSemialgebra
public import Papers.arxiv_2106_13489.MaybeSemialgebra
public import Papers.arxiv_2106_13489.SemifreeMonad
public import Papers.arxiv_2106_13489.SemigroupSemialgebra
public import Papers.arxiv_2106_13489.WeakDistributiveLaw

import Mathlib.Tactic.FinCases

/-!
# Algebraic Presentation Conjecture for Semifree Monads

This module formalizes Section 5.4 (`exmps.tex:74-82`, ``) and the
conjecture-consequence remark of Section 6 (`conclusion.tex:63-68`) of Petrişan and Sarkis
(`arXiv:2106.13489`) under standard Lean axioms:

1. Equivalence between presenting `M.Semialgebra` (`Variety.PresentsSemialgebra V M`) and
   presenting `EM(M^s)` (`Variety.PresentsMonad V (semifree M)`), showing that
   `Variety.SemialgebraPresentationConjecture` matches Conjecture 5.4 on `M^s`.
2. Unconditional verification of `V.semialgebraVariety` presenting both `M.Semialgebra` and
   `semifree M` for all three examples of Section 5:
   - the maybe monad (`maybeAlgVariety.semialgebraVariety` ≅ `maybeSemiVariety`),
   - the semigroup monad (`semigroupAlgVariety.semialgebraVariety` ≅ `semigroupSemiVariety`),
   - the finite distribution monad (`distAlgVariety.semialgebraVariety` ≅ `distSemiVariety`).
3. Conditional consequences under `Variety.SemialgebraPresentationConjecture`, connecting any
   algebraic presentation of `M` to an algebraic presentation of `semifree M` and the weak
   distributive law correspondence (`weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw`).

## Main declarations

- `Papers.arxiv_2106_13489.presentsSemialgebra_iff_presentsMonad_semifree`:
  `V.PresentsSemialgebra M ↔ V.PresentsMonad (semifree M)`.
- `Papers.arxiv_2106_13489.semialgebraPresentationConjecture_iff_semifree`: equivalence between
  `Variety.SemialgebraPresentationConjecture` and presentations of `semifree M`.
- `Papers.arxiv_2106_13489.maybeAlgVariety_semialgebraVariety_presentsSemialgebra`,
  `Papers.arxiv_2106_13489.maybeAlgVariety_semialgebraVariety_presentsMonad_semifree`:
  unconditional confirmation of the conjecture for `maybeAlgVariety`.
- `Papers.arxiv_2106_13489.semigroupAlgVariety_semialgebraVariety_presentsSemialgebra`,
  `Papers.arxiv_2106_13489.semigroupAlgVariety_semialgebraVariety_presentsMonad_semifree`:
  unconditional confirmation of the conjecture for `semigroupAlgVariety`.
- `Papers.arxiv_2106_13489.distAlgVariety_semialgebraVariety_presentsSemialgebra`,
  `Papers.arxiv_2106_13489.distAlgVariety_semialgebraVariety_presentsMonad_semifree`:
  unconditional confirmation of the conjecture for `distAlgVariety`.
- `Papers.arxiv_2106_13489.presentsMonad_semifree_of_conjecture`,
  `Papers.arxiv_2106_13489.restrictedSemifreeDistributiveLaw_lifts_to_semialgebraVariety`:
  conditional corollaries assuming `Variety.SemialgebraPresentationConjecture`.

## Source correspondence

Corresponds to `exmps.tex:74-82` and `conclusion.tex:63-68`
(`arXiv:2106.13489`):
- `` (`exmps.tex:75-82`):
  `presentsSemialgebra_iff_presentsMonad_semifree`,
  `semialgebraPresentationConjecture_iff_semifree`,
  `maybeAlgVariety_semialgebraVariety_presentsSemialgebra`,
  `maybeAlgVariety_semialgebraVariety_presentsMonad_semifree`,
  `semigroupAlgVariety_semialgebraVariety_presentsSemialgebra`,
  `semigroupAlgVariety_semialgebraVariety_presentsMonad_semifree`,
  `distAlgVariety_semialgebraVariety_presentsSemialgebra`,
  `distAlgVariety_semialgebraVariety_presentsMonad_semifree`.
- `conclusion.tex:63-68`:
  `presentsMonad_semifree_of_conjecture`,
  `restrictedSemifreeDistributiveLaw_lifts_to_semialgebraVariety`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_13489

open CategoryTheory CategoryTheory.Monad FirstOrder FirstOrder.Language

universe u v w

private lemma modelCat_eqToHom_apply {L : Language.{u, v}} {V : L.Variety}
    {P Q : Variety.ModelCat.{u, v, w} V} (h : P = Q) (x : P) :
    (eqToHom h).hom x = cast (congrArg Quasivariety.ModelCat.carrier h) x := by
  subst h
  rfl

private lemma modelCat_of_eq {L : Language.{u, v}} {V : L.Variety}
    (A : Variety.ModelCat.{u, v, w} V) (str' : L.Structure A.carrier)
    (hm : @Variety.Models L V A.carrier str') (hstr : str' = A.str) :
    @Variety.ModelCat.of L V A.carrier str' hm = A := by
  cases A with | mk carrier models =>
  rw [Variety.ModelCat.of_def, Quasivariety.ModelCat.of_def]
  congr 1
  exact proof_irrel_heq _ _

private lemma modelCat_functor_comp_id {L : Language.{u, v}} {V : L.Variety}
    {H : Variety.ModelCat.{u, v, w} V ⥤ Variety.ModelCat.{u, v, w} V}
    (hobj : ∀ A : Variety.ModelCat.{u, v, w} V, H.obj A = A)
    (hmap : ∀ {A B : Variety.ModelCat.{u, v, w} V} (f : A ⟶ B) (x : (H.obj A).carrier),
      (H.map f).hom x = cast (congrArg Quasivariety.ModelCat.carrier (hobj B).symm)
        (f.hom (cast (congrArg Quasivariety.ModelCat.carrier (hobj A)) x))) :
    H = 𝟭 (Variety.ModelCat.{u, v, w} V) := by
  refine CategoryTheory.Functor.ext hobj fun A B f ↦ ?_
  ext x
  change (H.map f).hom x = (eqToHom (hobj B).symm).hom (f.hom ((eqToHom (hobj A)).hom x))
  rw [modelCat_eqToHom_apply, modelCat_eqToHom_apply]
  exact hmap f x

private lemma funMap_idem_pair {L : Language.{u, v}} {M : Type w}
    [L.withIdempotentUnary.Structure M] (op : L.Functions 2) (x y : M)
    (h : Structure.funMap (L := L.withIdempotentUnary) (.of op) ![x, y] =
      Structure.funMap (L := L.withIdempotentUnary) (.of op) fun i ↦ idemOp L M (![x, y] i)) :
    Structure.funMap (L := L.withIdempotentUnary) (.of op) ![idemOp L M x, idemOp L M y] =
      Structure.funMap (L := L.withIdempotentUnary) (.of op) ![x, y] := by
  have hvec : (fun i : Fin 2 ↦ idemOp L M (![x, y] i)) = ![idemOp L M x, idemOp L M y] :=
    funext fun i ↦ by fin_cases i <;> rfl
  exact (congrArg (Structure.funMap (L := L.withIdempotentUnary) (.of op)) hvec.symm).trans h.symm

private lemma funMap_idem_pair_rev {L : Language.{u, v}} {M : Type w}
    [L.withIdempotentUnary.Structure M] (op : L.Functions 2) (v : Fin 2 → M)
    (h : Structure.funMap (L := L.withIdempotentUnary) (.of op)
        ![idemOp L M (v 0), idemOp L M (v 1)] =
      Structure.funMap (L := L.withIdempotentUnary) (.of op) ![v 0, v 1]) :
    Structure.funMap (L := L.withIdempotentUnary) (.of op) v =
      Structure.funMap (L := L.withIdempotentUnary) (.of op) fun i ↦ idemOp L M (v i) := by
  have hv : ![v 0, v 1] = v := funext fun i ↦ by fin_cases i <;> rfl
  have hfv : (fun i : Fin 2 ↦ idemOp L M (v i)) = ![idemOp L M (v 0), idemOp L M (v 1)] :=
    funext fun i ↦ by fin_cases i <;> rfl
  exact (congrArg (Structure.funMap (L := L.withIdempotentUnary) (.of op)) hv.symm).trans
    (h.symm.trans (congrArg (Structure.funMap (L := L.withIdempotentUnary) (.of op)) hfv.symm))

private lemma presentsSemialgebra_of_strict_iso {L₁ L₂ : Language.{u, v}}
    {V₁ : L₁.Variety} {V₂ : L₂.Variety} {M : Monad (Type w)}
    (F : Variety.ModelCat.{u, v, w} V₁ ⥤ Variety.ModelCat.{u, v, w} V₂)
    (G : Variety.ModelCat.{u, v, w} V₂ ⥤ Variety.ModelCat.{u, v, w} V₁)
    (hFG : F ⋙ G = 𝟭 (Variety.ModelCat.{u, v, w} V₁))
    (hGF : G ⋙ F = 𝟭 (Variety.ModelCat.{u, v, w} V₂))
    (hforget : F ⋙ V₂.modelCatForget = V₁.modelCatForget)
    (hpres : Variety.PresentsSemialgebra.{u, v, w} V₂ M) :
    Variety.PresentsSemialgebra.{u, v, w} V₁ M := by
  rcases hpres with ⟨P, Q, hPQ, hQP, hPforget⟩
  refine ⟨F ⋙ P, Q ⋙ G, ?_, ?_, ?_⟩
  · calc (F ⋙ P) ⋙ (Q ⋙ G) = F ⋙ (P ⋙ Q) ⋙ G := rfl
      _ = F ⋙ 𝟭 _ ⋙ G := by rw [hPQ]
      _ = F ⋙ G := rfl
      _ = 𝟭 _ := hFG
  · calc (Q ⋙ G) ⋙ (F ⋙ P) = Q ⋙ (G ⋙ F) ⋙ P := rfl
      _ = Q ⋙ 𝟭 _ ⋙ P := by rw [hGF]
      _ = Q ⋙ P := rfl
      _ = 𝟭 _ := hQP
  · calc (F ⋙ P) ⋙ Semialgebra.forget M = F ⋙ (P ⋙ Semialgebra.forget M) := rfl
      _ = F ⋙ V₂.modelCatForget := by rw [hPforget]
      _ = V₁.modelCatForget := hforget

section ConjectureEquivalence

/-- An equational variety `V` concretely presents the semialgebras of `M : Monad (Type w)` if
and only if it concretely presents the Eilenberg–Moore algebras of the semifree monad
`semifree M`. -/
theorem presentsSemialgebra_iff_presentsMonad_semifree {L : Language.{u, v}}
    (V : L.Variety) (M : Monad (Type w)) :
    Variety.PresentsSemialgebra.{u, v, w} V M ↔
      Variety.PresentsMonad.{u, v, w} V (semifree M) := by
  constructor
  · rintro ⟨F, G, hFG, hGF, hforget⟩
    refine ⟨F ⋙ semialgebraToSemifreeAlgebra M,
      semifreeAlgebraToSemialgebra M ⋙ G, ?_, ?_, ?_⟩
    · calc (F ⋙ semialgebraToSemifreeAlgebra M) ⋙ (semifreeAlgebraToSemialgebra M ⋙ G)
          = F ⋙ (semialgebraToSemifreeAlgebra M ⋙ semifreeAlgebraToSemialgebra M) ⋙ G := rfl
        _ = F ⋙ 𝟭 M.Semialgebra ⋙ G := by rw [semialgebraToSemifreeAlgebra_comp_inv]
        _ = F ⋙ G := rfl
        _ = 𝟭 (Variety.ModelCat.{u, v, w} V) := hFG
    · calc (semifreeAlgebraToSemialgebra M ⋙ G) ⋙ (F ⋙ semialgebraToSemifreeAlgebra M)
          = semifreeAlgebraToSemialgebra M ⋙ (G ⋙ F) ⋙ semialgebraToSemifreeAlgebra M := rfl
        _ = semifreeAlgebraToSemialgebra M ⋙ 𝟭 M.Semialgebra ⋙
              semialgebraToSemifreeAlgebra M := by rw [hGF]
        _ = semifreeAlgebraToSemialgebra M ⋙ semialgebraToSemifreeAlgebra M := rfl
        _ = 𝟭 (semifree M).Algebra := semifreeAlgebraToSemialgebra_comp_to M
    · calc (F ⋙ semialgebraToSemifreeAlgebra M) ⋙ (semifree M).forget
          = F ⋙ (semialgebraToSemifreeAlgebra M ⋙ (semifree M).forget) := rfl
        _ = F ⋙ Semialgebra.forget M := by rw [semialgebraToSemifreeAlgebra_comp_forget]
        _ = V.modelCatForget := hforget
  · rintro ⟨F, G, hFG, hGF, hforget⟩
    refine ⟨F ⋙ semifreeAlgebraToSemialgebra M,
      semialgebraToSemifreeAlgebra M ⋙ G, ?_, ?_, ?_⟩
    · calc (F ⋙ semifreeAlgebraToSemialgebra M) ⋙ (semialgebraToSemifreeAlgebra M ⋙ G)
          = F ⋙ (semifreeAlgebraToSemialgebra M ⋙ semialgebraToSemifreeAlgebra M) ⋙ G := rfl
        _ = F ⋙ 𝟭 (semifree M).Algebra ⋙ G := by rw [semifreeAlgebraToSemialgebra_comp_to]
        _ = F ⋙ G := rfl
        _ = 𝟭 (Variety.ModelCat.{u, v, w} V) := hFG
    · calc (semialgebraToSemifreeAlgebra M ⋙ G) ⋙ (F ⋙ semifreeAlgebraToSemialgebra M)
          = semialgebraToSemifreeAlgebra M ⋙ (G ⋙ F) ⋙ semifreeAlgebraToSemialgebra M := rfl
        _ = semialgebraToSemifreeAlgebra M ⋙ 𝟭 (semifree M).Algebra ⋙
              semifreeAlgebraToSemialgebra M := by rw [hGF]
        _ = semialgebraToSemifreeAlgebra M ⋙ semifreeAlgebraToSemialgebra M := rfl
        _ = 𝟭 M.Semialgebra := semialgebraToSemifreeAlgebra_comp_inv M
    · calc (F ⋙ semifreeAlgebraToSemialgebra M) ⋙ Semialgebra.forget M
          = F ⋙ (semifreeAlgebraToSemialgebra M ⋙ Semialgebra.forget M) := rfl
        _ = F ⋙ (semifree M).forget := by rw [semifreeAlgebraToSemialgebra_comp_forget]
        _ = V.modelCatForget := hforget

/-- `Variety.SemialgebraPresentationConjecture` is equivalent to asserting that whenever an
algebraic variety `V` concretely presents `M : Monad (Type w)`, its syntactic semialgebra variety
`V.semialgebraVariety` concretely presents `semifree M`. -/
theorem semialgebraPresentationConjecture_iff_semifree :
    Variety.SemialgebraPresentationConjecture.{u, w} ↔
      ∀ {L : Language.{u, 0}} [L.IsAlgebraic] (V : L.Variety) (M : Monad (Type w)),
        Variety.PresentsMonad.{u, 0, w} V M →
          Variety.PresentsMonad.{u, 0, w} V.semialgebraVariety (semifree M) := by
  rw [Variety.semialgebraPresentationConjecture_iff]
  refine ⟨fun h {L} _ V M hV ↦
      (presentsSemialgebra_iff_presentsMonad_semifree V.semialgebraVariety M).mp (h V M hV),
    fun h {L} _ V M hV ↦
      (presentsSemialgebra_iff_presentsMonad_semifree V.semialgebraVariety M).mpr (h V M hV)⟩

end ConjectureEquivalence

section MaybeExample

@[instance_reducible]
private def maybeAlgSemiStructureOfOps {A : Type w} (aOp : A → A) (ptOp : A) :
    maybeAlgLanguage.withIdempotentUnary.Structure A where
  funMap := fun {_} f v ↦ match f with
    | .of .pt => ptOp
    | .idem => aOp (v 0)
  RelMap := fun {_} r _ ↦ Empty.elim r

private lemma maybeAlgSemiStructure_eq {A : Type w}
    (str : maybeAlgLanguage.withIdempotentUnary.Structure A) :
    maybeAlgSemiStructureOfOps (idemOp maybeAlgLanguage A)
        (Structure.funMap (L := maybeAlgLanguage.withIdempotentUnary)
          (.of MaybeAlgFunc.pt) ![]) = str := by
  refine Language.Structure.ext (funext fun n ↦ funext fun op ↦ funext fun v ↦ ?_)
    (funext fun _ ↦ funext fun r ↦ Empty.elim r)
  cases op with
  | of f => cases f; exact congrArg (str.funMap (.of .pt)) (funext fun i ↦ Fin.elim0 i)
  | idem => exact congrArg (str.funMap .idem) (funext fun i ↦ by fin_cases i; rfl)

private lemma models_maybeAlgSemi_iff {A : Type w}
    [maybeAlgLanguage.withIdempotentUnary.Structure A] :
    maybeAlgVariety.semialgebraVariety.Models A ↔
      (∀ x : A, idemOp maybeAlgLanguage A (idemOp maybeAlgLanguage A x) =
        idemOp maybeAlgLanguage A x) ∧
        idemOp maybeAlgLanguage A
            (Structure.funMap (L := maybeAlgLanguage.withIdempotentUnary)
              (.of MaybeAlgFunc.pt) ![]) =
          Structure.funMap (L := maybeAlgLanguage.withIdempotentUnary)
            (.of MaybeAlgFunc.pt) ![] := by
  rw [Variety.semialgebraVariety_models_iff]
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun n op v ↦ ?_, fun n op v ↦ ?_, fun e he ↦ ?_⟩⟩
  · exact h.2.1 0 MaybeAlgFunc.pt ![]
  · cases op
    have hv : v = ![] := funext fun i ↦ Fin.elim0 i
    simpa [hv] using h2
  · cases op
    congr 1
    funext i
    exact Fin.elim0 i
  · rw [maybeAlgVariety_def] at he
    exact False.elim he

private def maybeAlgSemiToMaybeSemi :
    Variety.ModelCat.{0, 0, w} maybeAlgVariety.semialgebraVariety ⥤
      Variety.ModelCat.{0, 0, w} maybeSemiVariety where
  obj A :=
    @Variety.ModelCat.of maybeSemiLanguage maybeSemiVariety A.carrier
      (maybeSemiStructureOfOps (idemOp maybeAlgLanguage A)
        (Structure.funMap (L := maybeAlgLanguage.withIdempotentUnary)
          (.of MaybeAlgFunc.pt) ![]))
      (by
        let _ := maybeSemiStructureOfOps (idemOp maybeAlgLanguage A)
          (Structure.funMap (L := maybeAlgLanguage.withIdempotentUnary)
            (.of MaybeAlgFunc.pt) ![])
        rw [maybeSemiVariety_models_iff]
        exact models_maybeAlgSemi_iff.mp A.models_variety)
  map {A B} f :=
    Quasivariety.ModelCat.ofHom
      { toFun := f.hom
        map_fun' := by
          let strA := maybeSemiStructureOfOps (idemOp maybeAlgLanguage A)
            (Structure.funMap (L := maybeAlgLanguage.withIdempotentUnary)
              (.of MaybeAlgFunc.pt) ![])
          let strB := maybeSemiStructureOfOps (idemOp maybeAlgLanguage B)
            (Structure.funMap (L := maybeAlgLanguage.withIdempotentUnary)
              (.of MaybeAlgFunc.pt) ![])
          intro _ op v
          refine (@maybeSemiLanguage_hom_iff A.carrier B.carrier strA strB f.hom).mpr
            ⟨fun x ↦ ?_, ?_⟩ op v
          · have ha := f.hom.map_fun (L := maybeAlgLanguage.withIdempotentUnary) .idem ![x]
            have hf : ⇑f.hom ∘ ![x] = ![f.hom x] := funext fun i ↦ by fin_cases i; rfl
            rw [hf] at ha
            exact ha
          · have hpt := f.hom.map_fun (L := maybeAlgLanguage.withIdempotentUnary)
              (.of MaybeAlgFunc.pt) ![]
            have hf : ⇑f.hom ∘ (![] : Fin 0 → A.carrier) = ![] := funext fun i ↦ Fin.elim0 i
            rw [hf] at hpt
            exact hpt
        map_rel' := fun {_} r _ ↦ Empty.elim r }

private def maybeSemiToMaybeAlgSemi :
    Variety.ModelCat.{0, 0, w} maybeSemiVariety ⥤
      Variety.ModelCat.{0, 0, w} maybeAlgVariety.semialgebraVariety where
  obj B :=
    @Variety.ModelCat.of maybeAlgLanguage.withIdempotentUnary
      maybeAlgVariety.semialgebraVariety B.carrier
      (maybeAlgSemiStructureOfOps (maybeSemiAOp B) (maybeSemiPtOp B))
      (by
        let _ := maybeAlgSemiStructureOfOps (maybeSemiAOp B) (maybeSemiPtOp B)
        rw [models_maybeAlgSemi_iff]
        exact (maybeSemiVariety_models_iff B).mp B.models_variety)
  map {A B} f :=
    Quasivariety.ModelCat.ofHom
      { toFun := f.hom
        map_fun' := fun {n} op v ↦ by
          have hhom := (maybeSemiLanguage_hom_iff f.hom).mp (fun op v ↦ f.hom.map_fun op v)
          cases op with
          | of g =>
            cases g
            exact hhom.2
          | idem =>
            exact hhom.1 (v 0)
        map_rel' := fun {_} r _ ↦ Empty.elim r }

private lemma maybeAlgSemi_comp_inv :
    maybeAlgSemiToMaybeSemi.{w} ⋙ maybeSemiToMaybeAlgSemi.{w} =
      𝟭 (Variety.ModelCat.{0, 0, w} maybeAlgVariety.semialgebraVariety) :=
  modelCat_functor_comp_id
    (fun A ↦ by
      dsimp only [Functor.comp_obj, maybeSemiToMaybeAlgSemi, maybeAlgSemiToMaybeSemi]
      exact modelCat_of_eq A _ _ (maybeAlgSemiStructure_eq A.str))
    (fun _ _ ↦ rfl)

private lemma maybeSemi_comp_to :
    maybeSemiToMaybeAlgSemi.{w} ⋙ maybeAlgSemiToMaybeSemi.{w} =
      𝟭 (Variety.ModelCat.{0, 0, w} maybeSemiVariety) :=
  modelCat_functor_comp_id
    (fun B ↦ by
      dsimp only [Functor.comp_obj, maybeAlgSemiToMaybeSemi, maybeSemiToMaybeAlgSemi]
      refine modelCat_of_eq B _ _ (Language.Structure.ext
        (funext fun _ ↦ funext fun op ↦ funext fun v ↦ ?_)
        (funext fun _ ↦ funext fun r ↦ Empty.elim r))
      cases op with
      | a => exact congrArg (B.str.funMap .a) (funext fun i ↦ by fin_cases i; rfl)
      | pt => exact congrArg (B.str.funMap .pt) (funext fun i ↦ Fin.elim0 i))
    (fun _ _ ↦ rfl)

/-- Unconditional confirmation of the Semialgebra Presentation Conjecture for the maybe monad:
`maybeAlgVariety.semialgebraVariety` concretely presents `maybeTypeMonad.Semialgebra` over
`Type w`. -/
theorem maybeAlgVariety_semialgebraVariety_presentsSemialgebra :
    Variety.PresentsSemialgebra.{0, 0, w} maybeAlgVariety.semialgebraVariety maybeTypeMonad.{w} :=
  presentsSemialgebra_of_strict_iso maybeAlgSemiToMaybeSemi.{w} maybeSemiToMaybeAlgSemi.{w}
    maybeAlgSemi_comp_inv maybeSemi_comp_to rfl maybeSemiVariety_presentsSemialgebra

/-- `maybeAlgVariety.semialgebraVariety` concretely presents the algebras of the semifree monad
`semifree maybeTypeMonad` over `Type w`. -/
theorem maybeAlgVariety_semialgebraVariety_presentsMonad_semifree :
    Variety.PresentsMonad.{0, 0, w} maybeAlgVariety.semialgebraVariety
      (semifree maybeTypeMonad.{w}) :=
  (presentsSemialgebra_iff_presentsMonad_semifree _ _).mp
    maybeAlgVariety_semialgebraVariety_presentsSemialgebra

end MaybeExample

section SemigroupExample

private def semigroupAlgSemiMulOp (A : Type w)
    [semigroupAlgLanguage.withIdempotentUnary.Structure A] (x y : A) : A :=
  Structure.funMap (L := semigroupAlgLanguage.withIdempotentUnary)
    (.of semigroupAlgMulFunc) ![x, y]

@[instance_reducible]
private def semigroupAlgSemiStructureOfOps {A : Type w} (aOp : A → A) (mulOp : A → A → A) :
    semigroupAlgLanguage.withIdempotentUnary.Structure A where
  funMap := fun {_} f v ↦ match f with
    | .of .mul => mulOp (v 0) (v 1)
    | .idem => aOp (v 0)
  RelMap := fun {_} r _ ↦ Empty.elim r

private lemma semigroupAlgSemiStructure_eq {A : Type w}
    (str : semigroupAlgLanguage.withIdempotentUnary.Structure A) :
    semigroupAlgSemiStructureOfOps (idemOp semigroupAlgLanguage A)
        (semigroupAlgSemiMulOp A) = str := by
  refine Language.Structure.ext (funext fun _ ↦ funext fun op ↦ funext fun v ↦ ?_)
    (funext fun _ ↦ funext fun r ↦ Empty.elim r)
  cases op with
  | of f =>
    cases f
    exact congrArg (str.funMap (.of .mul)) (funext fun i ↦ by fin_cases i <;> rfl)
  | idem => exact congrArg (str.funMap .idem) (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_reduct_semigroupAlgMulFunc {M : Type w}
    [semigroupAlgLanguage.withIdempotentUnary.Structure M] {α : Type*} (v : α → M)
    (t₁ t₂ : semigroupAlgLanguage.Term α) :
    @Term.realize semigroupAlgLanguage M (reductIdempotentUnary semigroupAlgLanguage M) α v
        (semigroupAlgMulFunc.apply₂ t₁ t₂) =
      Structure.funMap (L := semigroupAlgLanguage.withIdempotentUnary) (.of semigroupAlgMulFunc)
        ![@Term.realize semigroupAlgLanguage M (reductIdempotentUnary semigroupAlgLanguage M)
            α v t₁,
          @Term.realize semigroupAlgLanguage M (reductIdempotentUnary semigroupAlgLanguage M)
            α v t₂] := by
  rw [← realize_embedIdempotentUnary]
  change Term.realize v ((Term.func semigroupAlgMulFunc ![t₁, t₂]).embedIdempotentUnary) = _
  rw [Term.embedIdempotentUnary_func]
  change Structure.funMap (L := semigroupAlgLanguage.withIdempotentUnary) (.of semigroupAlgMulFunc)
    (fun i ↦ Term.realize v ((![t₁, t₂] i).embedIdempotentUnary)) = _
  congr 1; funext i; fin_cases i
  · exact realize_embedIdempotentUnary v t₁
  · exact realize_embedIdempotentUnary v t₂

private lemma satisfies_semigroupAlgAssocEq_iff {M : Type w}
    [semigroupAlgLanguage.withIdempotentUnary.Structure M] :
    (∀ v : Fin semigroupAlgAssocEq.1 → M,
      @Term.realize semigroupAlgLanguage M (reductIdempotentUnary semigroupAlgLanguage M)
          (Fin semigroupAlgAssocEq.1) (fun i ↦ idemOp semigroupAlgLanguage M (v i))
          semigroupAlgAssocEq.2.1 =
        @Term.realize semigroupAlgLanguage M (reductIdempotentUnary semigroupAlgLanguage M)
          (Fin semigroupAlgAssocEq.1) (fun i ↦ idemOp semigroupAlgLanguage M (v i))
          semigroupAlgAssocEq.2.2) ↔
      ∀ x y z : M,
        let aOp := idemOp semigroupAlgLanguage M
        let mulOp := semigroupAlgSemiMulOp M
        mulOp (mulOp (aOp x) (aOp y)) (aOp z) =
          mulOp (aOp x) (mulOp (aOp y) (aOp z)) := by
  change (∀ v : Fin 3 → M,
      @Term.realize semigroupAlgLanguage M (reductIdempotentUnary semigroupAlgLanguage M)
          (Fin 3) (fun i ↦ idemOp semigroupAlgLanguage M (v i))
          (semigroupAlgMulFunc.apply₂
            (semigroupAlgMulFunc.apply₂ (Term.var 0) (Term.var 1)) (Term.var 2)) =
        @Term.realize semigroupAlgLanguage M (reductIdempotentUnary semigroupAlgLanguage M)
          (Fin 3) (fun i ↦ idemOp semigroupAlgLanguage M (v i))
          (semigroupAlgMulFunc.apply₂ (Term.var 0)
            (semigroupAlgMulFunc.apply₂ (Term.var 1) (Term.var 2)))) ↔ _
  constructor
  · intro h x y z
    have hv := h ![x, y, z]
    rw [realize_reduct_semigroupAlgMulFunc, realize_reduct_semigroupAlgMulFunc,
      realize_reduct_semigroupAlgMulFunc, realize_reduct_semigroupAlgMulFunc] at hv
    exact hv
  · intro h v
    rw [realize_reduct_semigroupAlgMulFunc, realize_reduct_semigroupAlgMulFunc,
      realize_reduct_semigroupAlgMulFunc, realize_reduct_semigroupAlgMulFunc]
    exact h (v 0) (v 1) (v 2)

private lemma models_semigroupAlgSemi_iff {A : Type w}
    [semigroupAlgLanguage.withIdempotentUnary.Structure A] :
    semigroupAlgVariety.semialgebraVariety.Models A ↔
      let aOp := idemOp semigroupAlgLanguage A
      let mulOp := semigroupAlgSemiMulOp A
      (∀ x : A, aOp (aOp x) = aOp x) ∧
      (∀ x y : A, aOp (mulOp x y) = mulOp x y) ∧
      (∀ x y : A, mulOp (aOp x) (aOp y) = mulOp x y) ∧
      (∀ x y z : A, mulOp (mulOp x y) z = mulOp x (mulOp y z)) := by
  let aOp := idemOp semigroupAlgLanguage A
  let mulOp := semigroupAlgSemiMulOp A
  change semigroupAlgVariety.semialgebraVariety.Models A ↔
    (∀ x : A, aOp (aOp x) = aOp x) ∧
    (∀ x y : A, aOp (mulOp x y) = mulOp x y) ∧
    (∀ x y : A, mulOp (aOp x) (aOp y) = mulOp x y) ∧
    (∀ x y z : A, mulOp (mulOp x y) z = mulOp x (mulOp y z))
  rw [Variety.semialgebraVariety_models_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h2' : ∀ x y : A, aOp (mulOp x y) = mulOp x y :=
      fun x y ↦ h2 2 semigroupAlgMulFunc ![x, y]
    have h3' : ∀ x y : A, mulOp (aOp x) (aOp y) = mulOp x y :=
      fun x y ↦ funMap_idem_pair semigroupAlgMulFunc x y (h3 2 semigroupAlgMulFunc ![x, y])
    refine ⟨h1, h2', h3', fun x y z ↦ ?_⟩
    have hassoc := satisfies_semigroupAlgAssocEq_iff.mp
      (h4 semigroupAlgAssocEq (by rw [semigroupAlgVariety_def]; rfl)) x y z
    have hL : mulOp (mulOp x y) z = mulOp (mulOp (aOp x) (aOp y)) (aOp z) := by
      calc mulOp (mulOp x y) z = mulOp (aOp (mulOp x y)) (aOp z) := (h3' (mulOp x y) z).symm
        _ = mulOp (mulOp x y) (aOp z) := by rw [h2' x y]
        _ = mulOp (mulOp (aOp x) (aOp y)) (aOp z) := by rw [h3' x y]
    have hR : mulOp x (mulOp y z) = mulOp (aOp x) (mulOp (aOp y) (aOp z)) := by
      calc mulOp x (mulOp y z) = mulOp (aOp x) (aOp (mulOp y z)) := (h3' x (mulOp y z)).symm
        _ = mulOp (aOp x) (mulOp y z) := by rw [h2' y z]
        _ = mulOp (aOp x) (mulOp (aOp y) (aOp z)) := by rw [h3' y z]
    exact hL.trans (hassoc.trans hR.symm)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun n op v ↦ ?_, fun n op v ↦ ?_, fun e he v ↦ ?_⟩
    · cases op
      have h := h2 (v 0) (v 1)
      have hv : ![v 0, v 1] = v := funext fun i ↦ by fin_cases i <;> rfl
      change aOp (Structure.funMap (L := semigroupAlgLanguage.withIdempotentUnary)
          (.of semigroupAlgMulFunc) ![v 0, v 1]) =
        Structure.funMap (L := semigroupAlgLanguage.withIdempotentUnary)
          (.of semigroupAlgMulFunc) ![v 0, v 1] at h
      rw [hv] at h
      exact h
    · cases op
      exact funMap_idem_pair_rev semigroupAlgMulFunc v (h3 (v 0) (v 1))
    · rw [semigroupAlgVariety_def] at he
      rcases he with rfl
      exact satisfies_semigroupAlgAssocEq_iff.mpr (fun x y z ↦ h4 (aOp x) (aOp y) (aOp z)) v

private def semigroupAlgSemiToSemigroupSemi :
    Variety.ModelCat.{0, 0, w} semigroupAlgVariety.semialgebraVariety ⥤
      Variety.ModelCat.{0, 0, w} semigroupSemiVariety where
  obj A :=
    @Variety.ModelCat.of semigroupSemiLanguage semigroupSemiVariety A.carrier
      (semigroupSemiStructureOfOps (idemOp semigroupAlgLanguage A) (semigroupAlgSemiMulOp A))
      (by
        let _ := semigroupSemiStructureOfOps
          (idemOp semigroupAlgLanguage A) (semigroupAlgSemiMulOp A)
        rw [semigroupSemiVariety_models_iff]
        exact models_semigroupAlgSemi_iff.mp A.models_variety)
  map {A B} f :=
    Quasivariety.ModelCat.ofHom
      { toFun := f.hom
        map_fun' := fun {_} op v ↦ by
          cases op with
          | a =>
            have ha := f.hom.map_fun (L := semigroupAlgLanguage.withIdempotentUnary) .idem ![v 0]
            have hf : ⇑f.hom ∘ ![v 0] = ![f.hom (v 0)] := funext fun i ↦ by fin_cases i; rfl
            rw [hf] at ha
            exact ha
          | mul =>
            have hm := f.hom.map_fun (L := semigroupAlgLanguage.withIdempotentUnary)
              (.of semigroupAlgMulFunc) ![v 0, v 1]
            have hf : ⇑f.hom ∘ ![v 0, v 1] = ![f.hom (v 0), f.hom (v 1)] :=
              funext fun i ↦ by fin_cases i <;> rfl
            rw [hf] at hm
            exact hm
        map_rel' := fun {_} r _ ↦ Empty.elim r }

private def semigroupSemiToSemigroupAlgSemi :
    Variety.ModelCat.{0, 0, w} semigroupSemiVariety ⥤
      Variety.ModelCat.{0, 0, w} semigroupAlgVariety.semialgebraVariety where
  obj B :=
    @Variety.ModelCat.of semigroupAlgLanguage.withIdempotentUnary
      semigroupAlgVariety.semialgebraVariety B.carrier
      (semigroupAlgSemiStructureOfOps (semigroupSemiAOp B) (semigroupSemiMulOp B))
      (by
        let _ := semigroupAlgSemiStructureOfOps (semigroupSemiAOp B) (semigroupSemiMulOp B)
        rw [models_semigroupAlgSemi_iff]
        exact (semigroupSemiVariety_models_iff B).mp B.models_variety)
  map {A B} f :=
    Quasivariety.ModelCat.ofHom
      { toFun := f.hom
        map_fun' := fun {n} op v ↦ by
          have hhom := (semigroupSemiLanguage_hom_iff f.hom).mp (fun op v ↦ f.hom.map_fun op v)
          cases op with
          | of g =>
            cases g
            exact hhom.2 (v 0) (v 1)
          | idem =>
            exact hhom.1 (v 0)
        map_rel' := fun {_} r _ ↦ Empty.elim r }

private lemma semigroupAlgSemi_comp_inv :
    semigroupAlgSemiToSemigroupSemi.{w} ⋙ semigroupSemiToSemigroupAlgSemi.{w} =
      𝟭 (Variety.ModelCat.{0, 0, w} semigroupAlgVariety.semialgebraVariety) :=
  modelCat_functor_comp_id
    (fun A ↦ by
      dsimp only [Functor.comp_obj, semigroupSemiToSemigroupAlgSemi,
        semigroupAlgSemiToSemigroupSemi]
      exact modelCat_of_eq A _ _ (semigroupAlgSemiStructure_eq A.str))
    (fun _ _ ↦ rfl)

private lemma semigroupSemi_comp_to :
    semigroupSemiToSemigroupAlgSemi.{w} ⋙ semigroupAlgSemiToSemigroupSemi.{w} =
      𝟭 (Variety.ModelCat.{0, 0, w} semigroupSemiVariety) :=
  modelCat_functor_comp_id
    (fun B ↦ by
      dsimp only [Functor.comp_obj, semigroupAlgSemiToSemigroupSemi,
        semigroupSemiToSemigroupAlgSemi]
      refine modelCat_of_eq B _ _ (Language.Structure.ext
        (funext fun _ ↦ funext fun op ↦ funext fun v ↦ ?_)
        (funext fun _ ↦ funext fun r ↦ Empty.elim r))
      cases op with
      | a => exact congrArg (B.str.funMap .a) (funext fun i ↦ by fin_cases i; rfl)
      | mul => exact congrArg (B.str.funMap .mul) (funext fun i ↦ by fin_cases i <;> rfl))
    (fun _ _ ↦ rfl)

/-- Unconditional confirmation of the Semialgebra Presentation Conjecture for the semigroup
monad: `semigroupAlgVariety.semialgebraVariety` concretely presents
`semigroupTypeMonad.Semialgebra` over `Type w`. -/
theorem semigroupAlgVariety_semialgebraVariety_presentsSemialgebra :
    Variety.PresentsSemialgebra.{0, 0, w}
      semigroupAlgVariety.semialgebraVariety semigroupTypeMonad.{w} :=
  presentsSemialgebra_of_strict_iso
    semigroupAlgSemiToSemigroupSemi.{w} semigroupSemiToSemigroupAlgSemi.{w}
    semigroupAlgSemi_comp_inv semigroupSemi_comp_to rfl semigroupSemiVariety_presentsSemialgebra

/-- `semigroupAlgVariety.semialgebraVariety` concretely presents the algebras of the semifree monad
`semifree semigroupTypeMonad` over `Type w`. -/
theorem semigroupAlgVariety_semialgebraVariety_presentsMonad_semifree :
    Variety.PresentsMonad.{0, 0, w} semigroupAlgVariety.semialgebraVariety
      (semifree semigroupTypeMonad.{w}) :=
  (presentsSemialgebra_iff_presentsMonad_semifree _ _).mp
    semigroupAlgVariety_semialgebraVariety_presentsSemialgebra

end SemigroupExample

section DistributionExample

private def distAlgBaryFunc (p : OpenUnitInterval) : distAlgLanguage.Functions 2 :=
  DistAlgFunc.bary p

private def distAlgSemiBaryOp (M : Type w) [distAlgLanguage.withIdempotentUnary.Structure M]
    (p : OpenUnitInterval) (x y : M) : M :=
  Structure.funMap (L := distAlgLanguage.withIdempotentUnary) (.of (distAlgBaryFunc p)) ![x, y]

@[instance_reducible]
private def distAlgSemiStructureOfOps {M : Type w} (a : M → M)
    (b : OpenUnitInterval → M → M → M) : distAlgLanguage.withIdempotentUnary.Structure M where
  funMap := fun {_} op v ↦ match op with
    | .of (.bary p) => b p (v 0) (v 1)
    | .idem => a (v 0)
  RelMap := fun {_} r _ ↦ Empty.elim r

private lemma distAlgSemiStructure_eq {M : Type w}
    (str : distAlgLanguage.withIdempotentUnary.Structure M) :
    distAlgSemiStructureOfOps (idemOp distAlgLanguage M) (distAlgSemiBaryOp M) = str := by
  refine Language.Structure.ext (funext fun _ ↦ funext fun op ↦ funext fun v ↦ ?_)
    (funext fun _ ↦ funext fun r ↦ Empty.elim r)
  cases op with
  | of f =>
    cases f with
    | bary p =>
      exact congrArg (str.funMap (.of (.bary p))) (funext fun i ↦ by fin_cases i <;> rfl)
  | idem => exact congrArg (str.funMap .idem) (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_reduct_var {L : Language.{u, v}} {M : Type w}
    [L.withIdempotentUnary.Structure M] {α : Type*} (v : α → M) (x : α) :
    @Term.realize L M (reductIdempotentUnary L M) α v (.var x) = v x := rfl

private lemma realize_reduct_distAlgBaryTerm {M : Type w}
    [distAlgLanguage.withIdempotentUnary.Structure M] {α : Type*} (w : α → M)
    (p : OpenUnitInterval) (t₁ t₂ : distAlgLanguage.Term α) :
    @Term.realize distAlgLanguage M (reductIdempotentUnary distAlgLanguage M) α w
        (distAlgBaryTerm p t₁ t₂) =
      Structure.funMap (L := distAlgLanguage.withIdempotentUnary) (.of (distAlgBaryFunc p))
        ![@Term.realize distAlgLanguage M (reductIdempotentUnary distAlgLanguage M) α w t₁,
          @Term.realize distAlgLanguage M (reductIdempotentUnary distAlgLanguage M) α w t₂] := by
  rw [← realize_embedIdempotentUnary]
  change Term.realize w ((Term.func (distAlgBaryFunc p) ![t₁, t₂]).embedIdempotentUnary) = _
  rw [Term.embedIdempotentUnary_func]
  change Structure.funMap (L := distAlgLanguage.withIdempotentUnary) (.of (distAlgBaryFunc p))
    (fun i ↦ Term.realize w ((![t₁, t₂] i).embedIdempotentUnary)) = _
  congr 1; funext i; fin_cases i
  · exact realize_embedIdempotentUnary w t₁
  · exact realize_embedIdempotentUnary w t₂

private lemma models_distAlgSemi_iff {M : Type w}
    [distAlgLanguage.withIdempotentUnary.Structure M] :
    distAlgVariety.semialgebraVariety.Models M ↔
      let aOp := idemOp distAlgLanguage M
      let baryOp := distAlgSemiBaryOp M
      (∀ x : M, aOp (aOp x) = aOp x) ∧
      (∀ p (x y : M), aOp (baryOp p x y) = baryOp p x y) ∧
      (∀ p (x y : M), baryOp p (aOp x) (aOp y) = baryOp p x y) ∧
      (∀ p (x : M), baryOp p x x = aOp x) ∧
      (∀ p (x y : M), baryOp p x y = baryOp (unitCompl p) y x) ∧
      (∀ p q (x y z : M), baryOp p (baryOp q x y) z =
        baryOp (unitMul p q) x (baryOp (unitSkewRight p q) y z)) := by
  let aOp := idemOp distAlgLanguage M
  let baryOp := distAlgSemiBaryOp M
  change distAlgVariety.semialgebraVariety.Models M ↔
    (∀ x : M, aOp (aOp x) = aOp x) ∧
    (∀ p (x y : M), aOp (baryOp p x y) = baryOp p x y) ∧
    (∀ p (x y : M), baryOp p (aOp x) (aOp y) = baryOp p x y) ∧
    (∀ p (x : M), baryOp p x x = aOp x) ∧
    (∀ p (x y : M), baryOp p x y = baryOp (unitCompl p) y x) ∧
    (∀ p q (x y z : M), baryOp p (baryOp q x y) z =
      baryOp (unitMul p q) x (baryOp (unitSkewRight p q) y z))
  rw [Variety.semialgebraVariety_models_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h2' : ∀ p (x y : M), aOp (baryOp p x y) = baryOp p x y :=
      fun p x y ↦ h2 2 (distAlgBaryFunc p) ![x, y]
    have h3' : ∀ p (x y : M), baryOp p (aOp x) (aOp y) = baryOp p x y :=
      fun p x y ↦ funMap_idem_pair (distAlgBaryFunc p) x y (h3 2 (distAlgBaryFunc p) ![x, y])
    refine ⟨h1, h2', h3', fun p x ↦ ?_, fun p x y ↦ ?_, fun p q x y z ↦ ?_⟩
    · have hidem := h4 ⟨1, (distAlgBaryTerm p (.var 0) (.var 0), .var 0)⟩
        (by rw [distAlgVariety_def, distAlgEquations_def]; exact Or.inl (Or.inl ⟨p, rfl⟩)) ![x]
      dsimp only at hidem
      rw [realize_reduct_distAlgBaryTerm, realize_reduct_var] at hidem
      exact (h3' p x x).symm.trans hidem
    · have hcomm := h4 ⟨2, (distAlgBaryTerm p (.var 0) (.var 1),
          distAlgBaryTerm (unitCompl p) (.var 1) (.var 0))⟩
        (by rw [distAlgVariety_def, distAlgEquations_def]; exact Or.inl (Or.inr ⟨p, rfl⟩)) ![x, y]
      dsimp only at hcomm
      rw [realize_reduct_distAlgBaryTerm, realize_reduct_distAlgBaryTerm,
        realize_reduct_var, realize_reduct_var] at hcomm
      exact (h3' p x y).symm.trans (hcomm.trans (h3' (unitCompl p) y x))
    · have hassoc := h4 ⟨3, (distAlgBaryTerm p (distAlgBaryTerm q (.var 0) (.var 1)) (.var 2),
          distAlgBaryTerm (unitMul p q) (.var 0)
            (distAlgBaryTerm (unitSkewRight p q) (.var 1) (.var 2)))⟩
        (by rw [distAlgVariety_def, distAlgEquations_def]; exact Or.inr ⟨p, q, rfl⟩) ![x, y, z]
      dsimp only at hassoc
      rw [realize_reduct_distAlgBaryTerm, realize_reduct_distAlgBaryTerm,
        realize_reduct_distAlgBaryTerm, realize_reduct_distAlgBaryTerm,
        realize_reduct_var, realize_reduct_var, realize_reduct_var] at hassoc
      have hL : baryOp p (baryOp q x y) z = baryOp p (baryOp q (aOp x) (aOp y)) (aOp z) := by
        calc baryOp p (baryOp q x y) z
            = baryOp p (aOp (baryOp q x y)) (aOp z) := (h3' p _ _).symm
          _ = baryOp p (baryOp q x y) (aOp z) := by rw [h2' q x y]
          _ = baryOp p (baryOp q (aOp x) (aOp y)) (aOp z) := by rw [h3' q x y]
      have hR : baryOp (unitMul p q) x (baryOp (unitSkewRight p q) y z) =
          baryOp (unitMul p q) (aOp x) (baryOp (unitSkewRight p q) (aOp y) (aOp z)) := by
        calc baryOp (unitMul p q) x (baryOp (unitSkewRight p q) y z)
            = baryOp (unitMul p q) (aOp x) (aOp (baryOp (unitSkewRight p q) y z)) :=
                (h3' (unitMul p q) _ _).symm
          _ = baryOp (unitMul p q) (aOp x) (baryOp (unitSkewRight p q) y z) := by
                rw [h2' (unitSkewRight p q) y z]
          _ = baryOp (unitMul p q) (aOp x) (baryOp (unitSkewRight p q) (aOp y) (aOp z)) := by
                rw [h3' (unitSkewRight p q) y z]
      exact hL.trans (hassoc.trans hR.symm)
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, fun n op v ↦ ?_, fun n op v ↦ ?_, fun e he v ↦ ?_⟩
    · cases op with
      | bary p =>
        have h := h2 p (v 0) (v 1)
        have hv : ![v 0, v 1] = v := funext fun i ↦ by fin_cases i <;> rfl
        change aOp (Structure.funMap (L := distAlgLanguage.withIdempotentUnary)
            (.of (distAlgBaryFunc p)) ![v 0, v 1]) =
          Structure.funMap (L := distAlgLanguage.withIdempotentUnary)
            (.of (distAlgBaryFunc p)) ![v 0, v 1] at h
        rw [hv] at h
        exact h
    · cases op with
      | bary p => exact funMap_idem_pair_rev (distAlgBaryFunc p) v (h3 p (v 0) (v 1))
    · rw [distAlgVariety_def, distAlgEquations_def] at he
      rcases he with (⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, q, rfl⟩
      · dsimp only
        rw [realize_reduct_distAlgBaryTerm, realize_reduct_var]
        exact (h4 p (aOp (v 0))).trans (h1 (v 0))
      · dsimp only
        rw [realize_reduct_distAlgBaryTerm, realize_reduct_distAlgBaryTerm,
          realize_reduct_var, realize_reduct_var]
        exact h5 p (aOp (v 0)) (aOp (v 1))
      · dsimp only
        rw [realize_reduct_distAlgBaryTerm, realize_reduct_distAlgBaryTerm,
          realize_reduct_distAlgBaryTerm, realize_reduct_distAlgBaryTerm,
          realize_reduct_var, realize_reduct_var, realize_reduct_var]
        exact h6 p q (aOp (v 0)) (aOp (v 1)) (aOp (v 2))

private def distAlgSemiToDistSemi :
    Variety.ModelCat.{0, 0, w} distAlgVariety.semialgebraVariety ⥤
      Variety.ModelCat.{0, 0, w} distSemiVariety where
  obj A :=
    @Variety.ModelCat.of distSemiLanguage distSemiVariety A.carrier
      (distSemiStructureOfOps (idemOp distAlgLanguage A) (distAlgSemiBaryOp A))
      (by
        let _ := distSemiStructureOfOps (idemOp distAlgLanguage A) (distAlgSemiBaryOp A)
        rw [distSemiVariety_models_iff]
        exact models_distAlgSemi_iff.mp A.models_variety)
  map {A B} f :=
    Quasivariety.ModelCat.ofHom
      { toFun := f.hom
        map_fun' := fun {n} op v ↦ by
          cases op with
          | aOp =>
            have ha := f.hom.map_fun (L := distAlgLanguage.withIdempotentUnary) .idem ![v 0]
            have hf : ⇑f.hom ∘ ![v 0] = ![f.hom (v 0)] := funext fun i ↦ by fin_cases i; rfl
            rw [hf] at ha
            exact ha
          | bary p =>
            have hb := f.hom.map_fun (L := distAlgLanguage.withIdempotentUnary)
              (.of (distAlgBaryFunc p)) ![v 0, v 1]
            have hf : ⇑f.hom ∘ ![v 0, v 1] = ![f.hom (v 0), f.hom (v 1)] :=
              funext fun i ↦ by fin_cases i <;> rfl
            rw [hf] at hb
            exact hb
        map_rel' := fun {_} r _ ↦ Empty.elim r }

private def distSemiToDistAlgSemi :
    Variety.ModelCat.{0, 0, w} distSemiVariety ⥤
      Variety.ModelCat.{0, 0, w} distAlgVariety.semialgebraVariety where
  obj B :=
    @Variety.ModelCat.of distAlgLanguage.withIdempotentUnary
      distAlgVariety.semialgebraVariety B.carrier
      (distAlgSemiStructureOfOps (distSemiAOp B) (distSemiBary B))
      (by
        let _ := distAlgSemiStructureOfOps (distSemiAOp B) (distSemiBary B)
        rw [models_distAlgSemi_iff]
        exact (distSemiVariety_models_iff B).mp B.models_variety)
  map {A B} f :=
    Quasivariety.ModelCat.ofHom
      { toFun := f.hom
        map_fun' := fun {n} op v ↦ by
          cases op with
          | of g =>
            cases g with
            | bary p =>
              have hb := f.hom.map_fun (L := distSemiLanguage) (.bary p) ![v 0, v 1]
              have hf : ⇑f.hom ∘ ![v 0, v 1] = ![f.hom (v 0), f.hom (v 1)] :=
                funext fun i ↦ by fin_cases i <;> rfl
              rw [hf] at hb
              exact hb
          | idem =>
            have ha := f.hom.map_fun (L := distSemiLanguage) .aOp ![v 0]
            have hf : ⇑f.hom ∘ ![v 0] = ![f.hom (v 0)] := funext fun i ↦ by fin_cases i; rfl
            rw [hf] at ha
            exact ha
        map_rel' := fun {_} r _ ↦ Empty.elim r }

private lemma distAlgSemi_comp_inv :
    distAlgSemiToDistSemi.{w} ⋙ distSemiToDistAlgSemi.{w} =
      𝟭 (Variety.ModelCat.{0, 0, w} distAlgVariety.semialgebraVariety) :=
  modelCat_functor_comp_id
    (fun A ↦ by
      dsimp only [Functor.comp_obj, distSemiToDistAlgSemi, distAlgSemiToDistSemi]
      exact modelCat_of_eq A _ _ (distAlgSemiStructure_eq A.str))
    (fun _ _ ↦ rfl)

private lemma distSemi_comp_to :
    distSemiToDistAlgSemi.{w} ⋙ distAlgSemiToDistSemi.{w} =
      𝟭 (Variety.ModelCat.{0, 0, w} distSemiVariety) :=
  modelCat_functor_comp_id
    (fun B ↦ by
      dsimp only [Functor.comp_obj, distAlgSemiToDistSemi, distSemiToDistAlgSemi]
      exact modelCat_of_eq B _ _ (distSemiStructure_eq B.str))
    (fun _ _ ↦ rfl)

/-- Unconditional confirmation of the Semialgebra Presentation Conjecture for the finite
distribution monad: `distAlgVariety.semialgebraVariety` concretely presents
`distTypeMonad.Semialgebra` over `Type w`. -/
theorem distAlgVariety_semialgebraVariety_presentsSemialgebra :
    Variety.PresentsSemialgebra.{0, 0, w} distAlgVariety.semialgebraVariety distTypeMonad.{w} :=
  presentsSemialgebra_of_strict_iso distAlgSemiToDistSemi.{w} distSemiToDistAlgSemi.{w}
    distAlgSemi_comp_inv distSemi_comp_to rfl distSemiVariety_presentsSemialgebra

/-- `distAlgVariety.semialgebraVariety` concretely presents the algebras of the semifree monad
`semifree distTypeMonad` over `Type w`. -/
theorem distAlgVariety_semialgebraVariety_presentsMonad_semifree :
    Variety.PresentsMonad.{0, 0, w} distAlgVariety.semialgebraVariety
      (semifree distTypeMonad.{w}) :=
  (presentsSemialgebra_iff_presentsMonad_semifree _ _).mp
    distAlgVariety_semialgebraVariety_presentsSemialgebra

end DistributionExample

section ConditionalConsequences

/-- Conditional corollary of `Variety.SemialgebraPresentationConjecture`: if `V` concretely
presents `M : Monad (Type w)`, then `V.semialgebraVariety` concretely presents `semifree M`. -/
theorem presentsMonad_semifree_of_conjecture
    (hConj : Variety.SemialgebraPresentationConjecture.{0, w})
    {L : Language.{0, 0}} [L.IsAlgebraic] (V : L.Variety) (M : Monad (Type w))
    (hV : Variety.PresentsMonad.{0, 0, w} V M) :
    Variety.PresentsMonad.{0, 0, w} V.semialgebraVariety (semifree M) :=
  semialgebraPresentationConjecture_iff_semifree.mp hConj V M hV

/-- Conditional corollary combining `Variety.SemialgebraPresentationConjecture` with
`weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw` (`conclusion.tex:63-68`): given an
algebraic presentation `V` of `M`, every weak distributive law `l : WeakDistributiveLaw M T`
corresponds to a restricted strong Beck distributive law `δ : DistributiveLaw (semifree M) T`
whose lifted monad `δ.liftedMonad` on `(semifree M).Algebra` transfers to a category strictly
isomorphic over `Type w` to `Variety.ModelCat V.semialgebraVariety`. -/
theorem restrictedSemifreeDistributiveLaw_lifts_to_semialgebraVariety
    (hConj : Variety.SemialgebraPresentationConjecture.{0, w})
    {L : Language.{0, 0}} [L.IsAlgebraic] (V : L.Variety) (M T : Monad (Type w))
    (hV : Variety.PresentsMonad.{0, 0, w} V M) (l : WeakDistributiveLaw M T) :
    let δ : DistributiveLaw (semifree M) T :=
      (weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw M T l).1
    IsRestrictedSemifreeDistributiveLaw δ ∧
      Nonempty (Cat.of.{w, w + 1} (Variety.ModelCat.{0, 0, w} V.semialgebraVariety) ≅
        Cat.of.{w, w + 1} (semifree M).Algebra) ∧
      (∃ Lmon : AlgebraMonadLifting (semifree M) T, Lmon.lifted = δ.liftedMonad) := by
  have hpres : Variety.PresentsMonad.{0, 0, w} V.semialgebraVariety (semifree M) :=
    presentsMonad_semifree_of_conjecture hConj V M hV
  let δ := (weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw M T l).1
  refine ⟨(weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw M T l).2,
    hpres.nonempty_catIso,
    ⟨distributiveLawEquivMonadLifting (semifree M) T δ,
      distributiveLawEquivMonadLifting_apply_lifted δ⟩⟩

end ConditionalConsequences

end Papers.arxiv_2106_13489

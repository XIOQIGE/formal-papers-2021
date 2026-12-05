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
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Monad.Algebra
public import Papers.arxiv_2106_13489.SemifreeMonad

import Mathlib.SetTheory.Cardinal.Defs

/-!
# Garner's Adjunctions and Comparison Triangles for Semifree Algebras

This module formalizes Section 6 (`conclusion.tex:29-55`) of Petrişan and Sarkis
(`arXiv:2106.13489`), transferring Garner's adjunctions (Lemma 12) between `EM(M)` and `EM_s(M)`
across the strict isomorphism `EM(M^s) ≅ EM_s(M)` to adjunctions between `EM(M)` and `EM(M^s)`
under standard Lean axioms whenever `C` has binary coproducts and split idempotents
(`IsIdempotentComplete C`):

1. **Idempotent-splitting reflector `K : EM(M^s) ⥤ EM(M)`**: for each `(semifree M)`-algebra
   `(Y, α)`, splitting the canonical idempotent `p_Y = M.η_Y ≫ coprod.inr ≫ α` yields an
   `M`-algebra `K(Y)` together with `semifreeAlgebraReflector M : (semifree M).Algebra ⥤
   M.Algebra` and transferred `semialgebraReflector M : M.Semialgebra ⥤ M.Algebra`.
2. **Simultaneous left and right adjunctions `K ⊣ I` and `I ⊣ K`**: proving both
   `semifreeAlgebraReflectorAdj : K ⊣ I` (`K ⊣ algebraToSemifreeAlgebra M`) and
   `algebraToSemifreeAlgebraAdj : I ⊣ K` (`algebraToSemifreeAlgebra M ⊣ K`), where `I` is the
   monad-morphism inclusion induced by `[η^M, id_M] : M^s ⟹ M`, together with Garner's
   adjunctions between `M.Semialgebra` and `M.Algebra`, `I ⋙ K ≅ 𝟭 M.Algebra`, and full
   faithfulness of `I`.
3. **Triangle identities, strict canonical splitting, and Case-1 disproof**: combining
   `U^{M^s} ∘ I = U^M` (`algebraToSemifreeAlgebra_comp_forget` in `SemifreeMonad.lean`, noting
   the syntactic slip `$I \circ U^M = U^{M^s}$` at `conclusion.tex:51`) with
   `(semifree M).free ⋙ K ≅ M.free` unconditionally from `[IsIdempotentComplete C]`; proving
   under `(hinj : Function.Injective (fun X : C ↦ (semifree M).free.obj X))` that
   `(M.obj X, coprod.inr, semifreeCollapse M X)` yields `(semifree M).free ⋙ K = M.free`
   (inhabited on a non-discrete two-object poset); and refuting the un-repaired strict equality
   claim at `conclusion.tex:52-54` without an object-injectivity assumption (even when `C` has
   all small coproducts and split idempotents).
4. **Counterexamples for the non-commuting triangles**: witnessing on `M₀ = Monad.id (Type 0)`
   that NO left or right adjoint `K` to `I` can satisfy `K ⋙ M₀.forget ≅ (semifree M₀).forget`
   and that `M₀.free ⋙ I ≇ (semifree M₀).free`.

## Main declarations

- `Papers.arxiv_2106_13489.semifreeAlgebraIdem`,
  `Papers.arxiv_2106_13489.semifreeAlgebraIdem_idem`,
  `Papers.arxiv_2106_13489.semifreeAlgebraIdem_naturality`: natural idempotent `η ≫ inr ≫ α`
  on every `(semifree M)`-algebra.
- `Papers.arxiv_2106_13489.semifreeAlgebraReflector`,
  `Papers.arxiv_2106_13489.semifreeAlgebraReflectorAdj`,
  `Papers.arxiv_2106_13489.algebraToSemifreeAlgebraAdj`,
  `Papers.arxiv_2106_13489.algebraToSemifreeAlgebraCompReflectorIso`,
  `Papers.arxiv_2106_13489.fullyFaithfulAlgebraToSemifreeAlgebra`: the idempotent-splitting
  reflector `K` and both adjunctions `K ⊣ I` and `I ⊣ K`.
- `Papers.arxiv_2106_13489.semialgebraReflector`,
  `Papers.arxiv_2106_13489.semialgebraReflectorAdj`,
  `Papers.arxiv_2106_13489.ofAlgebraAdjSemialgebraReflector`: Garner Lemma 12 adjunctions between
  `M.Semialgebra` and `M.Algebra`.
- `Papers.arxiv_2106_13489.semifreeFreeCompReflectorIso`,
  `Papers.arxiv_2106_13489.semifreeAlgebraIdem_free`,
  `Papers.arxiv_2106_13489.canonicalFreeSplitting_algebra_eq`,
  `Papers.arxiv_2106_13489.exists_semifreeAlgebraReflector_free_eq_of_obj_inj`,
  `Papers.arxiv_2106_13489.nonempty_exists_semifreeAlgebraReflector_free_eq_witness`,
  `Papers.arxiv_2106_13489.not_exists_semifreeAlgebraReflector_free_eq`,
  `Papers.arxiv_2106_13489.not_exists_semifreeAlgebraReflector_free_eq_small`: isomorphism
  `K ∘ F^{M^s} ≅ F^M`, sharp strict-equality repair under object-injectivity, non-vacuity
  witness, and counterexamples refuting the un-repaired strict equality claim.
- `Papers.arxiv_2106_13489.not_nonempty_iso_forget_of_leftAdjoint`,
  `Papers.arxiv_2106_13489.not_nonempty_iso_forget_of_rightAdjoint`,
  `Papers.arxiv_2106_13489.semifreeAlgebraReflector_comp_forget_not_iso`,
  `Papers.arxiv_2106_13489.exists_reflector_comp_forget_ne`,
  `Papers.arxiv_2106_13489.free_comp_algebraToSemifreeAlgebra_not_iso`,
  `Papers.arxiv_2106_13489.free_comp_algebraToSemifreeAlgebra_ne`: non-commutation of the other
  two triangles on `Monad.id (Type 0)`.

## Source correspondence

Corresponds to `conclusion.tex:29-55` (`arXiv:2106.13489`):
- `conclusion.tex:29-49`: `semifreeAlgebraReflector`, `semifreeAlgebraReflectorAdj`,
  `algebraToSemifreeAlgebraAdj`, `semialgebraReflectorAdj`, `ofAlgebraAdjSemialgebraReflector`,
  `conclusion_adjunctions_and_commutation`.
- `conclusion.tex:50-54`: `semifreeFreeCompReflectorIso`, `canonicalFreeSplitting_algebra_eq`,
  `exists_semifreeAlgebraReflector_free_eq_of_obj_inj`,
  `nonempty_exists_semifreeAlgebraReflector_free_eq_witness`,
  `not_exists_semifreeAlgebraReflector_free_eq`,
  `not_exists_semifreeAlgebraReflector_free_eq_small` (with `algebraToSemifreeAlgebra_comp_forget`
  from `SemifreeMonad.lean`).
- `conclusion.tex:54-55`: `not_nonempty_iso_forget_of_leftAdjoint`,
  `not_nonempty_iso_forget_of_rightAdjoint`, `semifreeAlgebraReflector_comp_forget_not_iso`,
  `exists_reflector_comp_forget_ne`, `free_comp_algebraToSemifreeAlgebra_not_iso`,
  `free_comp_algebraToSemifreeAlgebra_ne`.

## Formalization Notes

- At `conclusion.tex:52-54`, the strict equality claim $K \circ F^{M^s} = F^M$ requires an
  additional assumption ensuring that $X \mapsto F^{M^s} X$ does not collapse distinct objects
  on which $F^M$ differs (such as object-injectivity of `F^{M^s}`, or an explicit choice of
  binary coproduct objects disjoint from existing objects; see `README.md#formalization-notes`).
  `not_exists_semifreeAlgebraReflector_free_eq` and
  `not_exists_semifreeAlgebraReflector_free_eq_small` refute the un-repaired statement, while
  `exists_semifreeAlgebraReflector_free_eq_of_obj_inj` gives the sharp Case-1 repair.
- At `conclusion.tex:51`, `$I \circ U^M = U^{M^s}$` is a minor composition-order typographical
  slip for `$U^{M^s} \circ I = U^M$`, proved as `algebraToSemifreeAlgebra_comp_forget` in
  `SemifreeMonad.lean`.
-/

public section

namespace Papers.arxiv_2106_13489

open CategoryTheory CategoryTheory.Limits CategoryTheory.Monad

universe v u

section IdempotentSplittingReflector

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C]

/-- Canonical underlying `M`-action `inr ≫ Y.a : M.obj Y.A ⟶ Y.A` of a `(semifree M)`-algebra
`Y`, typed directly on `Y.A` for clean definitional transparency. -/
private noncomputable def semialgebraAction (M : Monad C) (Y : (semifree M).Algebra) :
    M.obj Y.A ⟶ Y.A :=
  (coprod.inr : M.obj Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ Y.a

/-- Canonical endomorphism `M.η.app Y.A ≫ ((semifreeAlgebraToSemialgebra M).obj Y).a` on the
carrier of a `(semifree M)`-algebra `Y`, equal to `M.η.app Y.A ≫ inr ≫ Y.a`. -/
@[expose]
noncomputable def semifreeAlgebraIdem (M : Monad C) (Y : (semifree M).Algebra) :
    Y.A ⟶ Y.A :=
  M.η.app Y.A ≫ ((semifreeAlgebraToSemialgebra M).obj Y).a

lemma semifreeAlgebraIdem_def (M : Monad C) (Y : (semifree M).Algebra) :
    semifreeAlgebraIdem M Y = M.η.app Y.A ≫ ((semifreeAlgebraToSemialgebra M).obj Y).a := rfl

lemma semifreeAlgebraIdem_eq_inr (M : Monad C) (Y : (semifree M).Algebra) :
    semifreeAlgebraIdem M Y =
      M.η.app Y.A ≫ (coprod.inr : M.obj Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ Y.a := rfl

private lemma semifreeAlgebraIdem_eq_action (M : Monad C) (Y : (semifree M).Algebra) :
    semifreeAlgebraIdem M Y = M.η.app Y.A ≫ semialgebraAction M Y := rfl

private lemma semialgebraAction_assoc (M : Monad C) (Y : (semifree M).Algebra) :
    M.μ.app Y.A ≫ semialgebraAction M Y =
      M.map (semialgebraAction M Y) ≫ semialgebraAction M Y :=
  ((semifreeAlgebraToSemialgebra M).obj Y).assoc

@[reassoc]
private lemma map_eta_comp_map_action_comp_action (M : Monad C) (Y : (semifree M).Algebra) :
    M.map (M.η.app Y.A) ≫ M.map (semialgebraAction M Y) ≫ semialgebraAction M Y =
      semialgebraAction M Y :=
  ((semifreeAlgebraToSemialgebra M).obj Y).map_η_comp_map_a_comp_a

@[reassoc]
private lemma idem_comp_semialgebraAction (M : Monad C) (Y : (semifree M).Algebra) :
    M.map (semifreeAlgebraIdem M Y) ≫ semialgebraAction M Y = semialgebraAction M Y := by
  rw [semifreeAlgebraIdem_eq_action, (M : C ⥤ C).map_comp_assoc]
  exact map_eta_comp_map_action_comp_action M Y

@[reassoc]
private lemma semialgebraAction_comp_idem (M : Monad C) (Y : (semifree M).Algebra) :
    semialgebraAction M Y ≫ semifreeAlgebraIdem M Y = semialgebraAction M Y :=
  ((semifreeAlgebraToSemialgebra M).obj Y).a_comp_η_comp_a

@[reassoc]
private lemma semialgebraAction_naturality (M : Monad C) {Y₁ Y₂ : (semifree M).Algebra}
    (g : Y₁ ⟶ Y₂) :
    M.map g.f ≫ semialgebraAction M Y₂ = semialgebraAction M Y₁ ≫ g.f :=
  ((semifreeAlgebraToSemialgebra M).map g).h

/-- `semifreeAlgebraIdem M Y` is idempotent for every `(semifree M)`-algebra `Y`. -/
@[reassoc (attr := simp)]
theorem semifreeAlgebraIdem_idem (M : Monad C) (Y : (semifree M).Algebra) :
    semifreeAlgebraIdem M Y ≫ semifreeAlgebraIdem M Y = semifreeAlgebraIdem M Y :=
  semialgebra_unit_comp_idempotent ((semifreeAlgebraToSemialgebra M).obj Y)

/-- Every `(semifree M)`-algebra morphism `g : Y₁ ⟶ Y₂` commutes with the canonical idempotents. -/
@[reassoc]
theorem semifreeAlgebraIdem_naturality (M : Monad C) {Y₁ Y₂ : (semifree M).Algebra}
    (g : Y₁ ⟶ Y₂) :
    semifreeAlgebraIdem M Y₁ ≫ g.f = g.f ≫ semifreeAlgebraIdem M Y₂ := by
  rw [semifreeAlgebraIdem_eq_action, semifreeAlgebraIdem_eq_action, Category.assoc,
    ← semialgebraAction_naturality M g, ← Category.assoc (M.η.app Y₁.A),
    ← Monad.unit_naturality C M g.f, Category.assoc]

/-- Splitting data `(pt, ι, π)` for `semifreeAlgebraIdem M Y`. -/
private structure IdemSplit (M : Monad C) (Y : (semifree M).Algebra) where
  pt : C
  ι : pt ⟶ Y.A
  π : Y.A ⟶ pt
  ι_π : ι ≫ π = 𝟙 pt
  π_ι : π ≫ ι = semifreeAlgebraIdem M Y

private lemma algebraToSemifree_comp_toSemialgebra (M : Monad C) :
    algebraToSemifreeAlgebra M ⋙ semifreeAlgebraToSemialgebra M = Semialgebra.ofAlgebra M := by
  rw [algebraToSemifreeAlgebra_eq_ofAlgebra_comp, Functor.assoc,
    semialgebraToSemifreeAlgebra_comp_inv, Functor.comp_id]

private lemma toSemialgebra_algebraToSemifree_a (M : Monad C) (A : M.Algebra) :
    ((semifreeAlgebraToSemialgebra M).obj ((algebraToSemifreeAlgebra M).obj A)).a = A.a := by
  change (coprod.inr : M.obj A.A ⟶ A.A ⨿ M.obj A.A) ≫ semifreeCollapse M A.A ≫ A.a = A.a
  rw [inr_semifreeCollapse_assoc]

private lemma semialgebraAction_algebraToSemifree (M : Monad C) (A : M.Algebra) :
    semialgebraAction M ((algebraToSemifreeAlgebra M).obj A) = A.a :=
  toSemialgebra_algebraToSemifree_a M A

private lemma algebraToSemifree_idem (M : Monad C) (A : M.Algebra) :
    semifreeAlgebraIdem M ((algebraToSemifreeAlgebra M).obj A) =
      𝟙 ((algebraToSemifreeAlgebra M).obj A).A := by
  rw [semifreeAlgebraIdem_def]
  change M.η.app A.A ≫ ((semifreeAlgebraToSemialgebra M).obj
    ((algebraToSemifreeAlgebra M).obj A)).a = 𝟙 A.A
  rw [toSemialgebra_algebraToSemifree_a]
  exact A.unit

private noncomputable def algebraOfSplit {M : Monad C} {Y : (semifree M).Algebra}
    (s : IdemSplit M Y) : M.Algebra where
  A := s.pt
  a := M.map s.ι ≫ semialgebraAction M Y ≫ s.π
  unit := by
    rw [← Category.assoc, ← Monad.unit_naturality C M s.ι, Category.assoc,
      ← Category.assoc (M.η.app Y.A), ← semifreeAlgebraIdem_eq_action, ← s.π_ι,
      Category.assoc s.π, ← Category.assoc s.ι, s.ι_π, Category.id_comp]
  assoc := by
    calc
      M.μ.app s.pt ≫ M.map s.ι ≫ semialgebraAction M Y ≫ s.π
        = M.map (M.map s.ι) ≫ M.μ.app Y.A ≫ semialgebraAction M Y ≫ s.π := by
          rw [← Monad.mu_naturality_assoc C M s.ι]
      _ = M.map (M.map s.ι) ≫ M.map (semialgebraAction M Y) ≫ semialgebraAction M Y ≫ s.π := by
          rw [← Category.assoc (M.μ.app Y.A), semialgebraAction_assoc, Category.assoc]
      _ = M.map (M.map s.ι) ≫ M.map (semialgebraAction M Y) ≫
            M.map (M.η.app Y.A) ≫ M.map (semialgebraAction M Y) ≫ semialgebraAction M Y ≫ s.π := by
          rw [map_eta_comp_map_action_comp_action_assoc M Y s.π]
      _ = M.map (M.map s.ι ≫ semialgebraAction M Y ≫ s.π) ≫
            M.map s.ι ≫ semialgebraAction M Y ≫ s.π := by
          rw [(M : C ⥤ C).map_comp, (M : C ⥤ C).map_comp, Category.assoc, Category.assoc,
            ← (M : C ⥤ C).map_comp_assoc s.π s.ι, s.π_ι, semifreeAlgebraIdem_eq_action,
            (M : C ⥤ C).map_comp_assoc]

private noncomputable def reflectorOf (M : Monad C)
    (split : ∀ Y : (semifree M).Algebra, IdemSplit M Y) :
    (semifree M).Algebra ⥤ M.Algebra where
  obj Y := algebraOfSplit (split Y)
  map {Y₁ Y₂} g :=
    { f := (split Y₁).ι ≫ g.f ≫ (split Y₂).π
      h := by
        let s₁ := split Y₁
        let s₂ := split Y₂
        dsimp only [algebraOfSplit]
        calc
          M.map (s₁.ι ≫ g.f ≫ s₂.π) ≫ M.map s₂.ι ≫ semialgebraAction M Y₂ ≫ s₂.π
            = M.map s₁.ι ≫ M.map g.f ≫ M.map (s₂.π ≫ s₂.ι) ≫ semialgebraAction M Y₂ ≫ s₂.π := by
              rw [(M : C ⥤ C).map_comp, (M : C ⥤ C).map_comp, (M : C ⥤ C).map_comp]
              simp only [Category.assoc]
          _ = M.map s₁.ι ≫ M.map g.f ≫ semialgebraAction M Y₂ ≫ s₂.π := by
              rw [s₂.π_ι, idem_comp_semialgebraAction_assoc]
          _ = M.map s₁.ι ≫ (semialgebraAction M Y₁ ≫ g.f) ≫ s₂.π := by
              rw [← Category.assoc (M.map g.f), semialgebraAction_naturality M g, Category.assoc]
          _ = (M.map s₁.ι ≫ semialgebraAction M Y₁ ≫ s₁.π) ≫ s₁.ι ≫ g.f ≫ s₂.π := by
              simp only [Category.assoc]
              rw [← Category.assoc s₁.π s₁.ι, s₁.π_ι, semialgebraAction_comp_idem_assoc] }
  map_id Y := by
    ext
    dsimp only [Algebra.id_f, algebraOfSplit]
    rw [Category.id_comp, (split Y).ι_π]
  map_comp {Y₁ Y₂ Y₃} g h := by
    ext
    dsimp only [Algebra.comp_f]
    refine Eq.symm (calc
      ((split Y₁).ι ≫ g.f ≫ (split Y₂).π) ≫ (split Y₂).ι ≫ h.f ≫ (split Y₃).π
        = (split Y₁).ι ≫ g.f ≫ ((split Y₂).π ≫ (split Y₂).ι) ≫ h.f ≫ (split Y₃).π := by
          simp only [Category.assoc]
      _ = (split Y₁).ι ≫ g.f ≫ h.f ≫ semifreeAlgebraIdem M Y₃ ≫ (split Y₃).π := by
          rw [(split Y₂).π_ι, semifreeAlgebraIdem_naturality_assoc M h]
      _ = (split Y₁).ι ≫ (g.f ≫ h.f) ≫ (split Y₃).π := by
          rw [← (split Y₃).π_ι, Category.assoc, (split Y₃).ι_π, Category.comp_id,
            ← Category.assoc g.f h.f])

private lemma algebraToSemifree_algebraOfSplit_a {M : Monad C} {Y : (semifree M).Algebra}
    (s : IdemSplit M Y) :
    ((algebraToSemifreeAlgebra M).obj (algebraOfSplit s)).a =
      coprod.desc (𝟙 s.pt) (M.map s.ι ≫ semialgebraAction M Y ≫ s.π) := by
  change coprod.desc (M.η.app s.pt) (𝟙 (M.obj s.pt)) ≫
      (M.map s.ι ≫ semialgebraAction M Y ≫ s.π) = _
  rw [coprod.desc_comp, Category.id_comp, ← Category.assoc,
    ← Monad.unit_naturality C M s.ι, Category.assoc, ← Category.assoc (M.η.app Y.A),
    ← semifreeAlgebraIdem_eq_action, ← s.π_ι, Category.assoc s.π, ← Category.assoc s.ι, s.ι_π,
    Category.id_comp]
  rfl

private noncomputable def inclOf (M : Monad C)
    (split : ∀ Y : (semifree M).Algebra, IdemSplit M Y) (Y : (semifree M).Algebra) :
    (algebraToSemifreeAlgebra M).obj ((reflectorOf M split).obj Y) ⟶ Y where
  f := (split Y).ι
  h := by
    let s := split Y
    let α : Y.A ⨿ M.obj Y.A ⟶ Y.A := Y.a
    have hdesc : coprod.map s.ι (M.map s.ι) ≫ α =
        coprod.desc (𝟙 s.pt) (M.map s.ι ≫ semialgebraAction M Y ≫ s.π) ≫ s.ι := by
      refine coprod.hom_ext ?_ ?_
      · have hunit : (coprod.inl : Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ α = 𝟙 Y.A := Y.unit
        rw [coprod.inl_map_assoc, hunit, Category.comp_id, coprod.inl_desc_assoc, Category.id_comp]
      · have hinr : (coprod.inr : M.obj Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ α = semialgebraAction M Y :=
          rfl
        rw [coprod.inr_map_assoc, hinr, coprod.inr_desc_assoc, Category.assoc,
          Category.assoc (semialgebraAction M Y) s.π s.ι, s.π_ι, semialgebraAction_comp_idem]
    exact hdesc.trans (congrArg (· ≫ s.ι) (algebraToSemifree_algebraOfSplit_a s)).symm

private lemma inclOf_f (M : Monad C) (split : ∀ Y, IdemSplit M Y) (Y : (semifree M).Algebra) :
    (inclOf M split Y).f = (split Y).ι := rfl

private noncomputable def projOf (M : Monad C)
    (split : ∀ Y : (semifree M).Algebra, IdemSplit M Y) (Y : (semifree M).Algebra) :
    Y ⟶ (algebraToSemifreeAlgebra M).obj ((reflectorOf M split).obj Y) where
  f := (split Y).π
  h := by
    let s := split Y
    let α : Y.A ⨿ M.obj Y.A ⟶ Y.A := Y.a
    have hdesc : coprod.map s.π (M.map s.π) ≫
          coprod.desc (𝟙 s.pt) (M.map s.ι ≫ semialgebraAction M Y ≫ s.π) =
        α ≫ s.π := by
      refine coprod.hom_ext ?_ ?_
      · have hunit : (coprod.inl : Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ α = 𝟙 Y.A := Y.unit
        rw [coprod.inl_map_assoc, coprod.inl_desc, Category.comp_id,
          ← Category.assoc (coprod.inl : Y.A ⟶ _), hunit, Category.id_comp]
      · have hinr : (coprod.inr : M.obj Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ α = semialgebraAction M Y :=
          rfl
        rw [coprod.inr_map_assoc, coprod.inr_desc, ← (M : C ⥤ C).map_comp_assoc, s.π_ι,
          idem_comp_semialgebraAction_assoc,
          ← Category.assoc (coprod.inr : M.obj Y.A ⟶ _), hinr]
    exact (congrArg (coprod.map s.π (M.map s.π) ≫ ·)
      (algebraToSemifree_algebraOfSplit_a s)).trans hdesc

private lemma projOf_f (M : Monad C) (split : ∀ Y, IdemSplit M Y) (Y : (semifree M).Algebra) :
    (projOf M split Y).f = (split Y).π := rfl

private noncomputable def algebraCounitOf (M : Monad C)
    (split : ∀ Y : (semifree M).Algebra, IdemSplit M Y) (A : M.Algebra) :
    (reflectorOf M split).obj ((algebraToSemifreeAlgebra M).obj A) ⟶ A where
  f := (split ((algebraToSemifreeAlgebra M).obj A)).ι
  h := by
    let Y := (algebraToSemifreeAlgebra M).obj A
    let s := split Y
    have hs : s.π ≫ s.ι = 𝟙 Y.A := s.π_ι.trans (algebraToSemifree_idem M A)
    have hmain : M.map s.ι ≫ semialgebraAction M Y =
        (M.map s.ι ≫ semialgebraAction M Y ≫ s.π) ≫ s.ι := by
      rw [Category.assoc, Category.assoc, hs, Category.comp_id]
    have hleft : M.map s.ι ≫ semialgebraAction M Y = M.map s.ι ≫ A.a :=
      congrArg (M.map s.ι ≫ ·) (semialgebraAction_algebraToSemifree M A)
    dsimp only [reflectorOf, algebraOfSplit]
    exact hleft.symm.trans hmain

private noncomputable def algebraUnitOf (M : Monad C)
    (split : ∀ Y : (semifree M).Algebra, IdemSplit M Y) (A : M.Algebra) :
    A ⟶ (reflectorOf M split).obj ((algebraToSemifreeAlgebra M).obj A) where
  f := (split ((algebraToSemifreeAlgebra M).obj A)).π
  h := by
    let Y := (algebraToSemifreeAlgebra M).obj A
    let s := split Y
    have hs : s.π ≫ s.ι = 𝟙 Y.A := s.π_ι.trans (algebraToSemifree_idem M A)
    have hmain : M.map s.π ≫ M.map s.ι ≫ semialgebraAction M Y ≫ s.π =
        semialgebraAction M Y ≫ s.π := by
      rw [← (M : C ⥤ C).map_comp_assoc, hs, (M : C ⥤ C).map_id, Category.id_comp]
    have hright : semialgebraAction M Y ≫ s.π = A.a ≫ s.π :=
      congrArg (· ≫ s.π) (semialgebraAction_algebraToSemifree M A)
    dsimp only [reflectorOf, algebraOfSplit]
    exact hmain.trans hright

private noncomputable def adjLeftOf (M : Monad C)
    (split : ∀ Y : (semifree M).Algebra, IdemSplit M Y) :
    reflectorOf M split ⊣ algebraToSemifreeAlgebra M where
  unit :=
    { app := projOf M split
      naturality := fun {Y₁ Y₂} g ↦ by
        ext
        dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
          Algebra.comp_f, reflectorOf, algebraOfSplit]
        have h1 : g.f ≫ (split Y₂).π = (split Y₁).π ≫ (split Y₁).ι ≫ g.f ≫ (split Y₂).π := by
          rw [← Category.assoc (split Y₁).π, (split Y₁).π_ι,
            semifreeAlgebraIdem_naturality_assoc M g, ← (split Y₂).π_ι,
            Category.assoc (split Y₂).π, (split Y₂).ι_π, Category.comp_id]
        have hL : g.f ≫ (projOf M split Y₂).f = g.f ≫ (split Y₂).π :=
          congrArg (g.f ≫ ·) (projOf_f M split Y₂)
        have hR : (projOf M split Y₁).f ≫ (split Y₁).ι ≫ g.f ≫ (split Y₂).π =
            (split Y₁).π ≫ (split Y₁).ι ≫ g.f ≫ (split Y₂).π :=
          congrArg (· ≫ (split Y₁).ι ≫ g.f ≫ (split Y₂).π) (projOf_f M split Y₁)
        exact hL.trans (h1.trans hR.symm) }
  counit :=
    { app := algebraCounitOf M split
      naturality := fun {A₁ A₂} f ↦ by
        ext
        dsimp only [algebraCounitOf, reflectorOf, algebraOfSplit, Functor.comp_obj,
          Functor.comp_map, Functor.id_obj, Functor.id_map, Algebra.comp_f]
        let Y₁ := (algebraToSemifreeAlgebra M).obj A₁
        let Y₂ := (algebraToSemifreeAlgebra M).obj A₂
        let g := (algebraToSemifreeAlgebra M).map f
        have hidem : (split Y₂).π ≫ (split Y₂).ι = 𝟙 Y₂.A :=
          (split Y₂).π_ι.trans (algebraToSemifree_idem M A₂)
        have h1 : ((split Y₁).ι ≫ g.f ≫ (split Y₂).π) ≫ (split Y₂).ι = (split Y₁).ι ≫ g.f := by
          rw [Category.assoc, Category.assoc, hidem, Category.comp_id]
        exact h1 }
  left_triangle_components Y := by
    ext
    dsimp only [Functor.comp_obj, Functor.id_obj, Algebra.comp_f, Algebra.id_f, algebraCounitOf]
    let A := (reflectorOf M split).obj Y
    let Y' := (algebraToSemifreeAlgebra M).obj A
    have hidem : (split Y').π ≫ (split Y').ι = 𝟙 Y'.A :=
      (split Y').π_ι.trans (algebraToSemifree_idem M A)
    have h1 : ((split Y).ι ≫ (projOf M split Y).f ≫ (split Y').π) ≫ (split Y').ι =
        (split Y).ι ≫ (projOf M split Y).f := by
      rw [Category.assoc, Category.assoc, hidem, Category.comp_id]
    have h2 : (split Y).ι ≫ (projOf M split Y).f = 𝟙 (split Y).pt :=
      (congrArg ((split Y).ι ≫ ·) (projOf_f M split Y)).trans (split Y).ι_π
    exact h1.trans h2
  right_triangle_components A := by
    ext
    dsimp only [Functor.comp_obj, Functor.id_obj, Algebra.comp_f, Algebra.id_f, algebraCounitOf]
    let Y := (algebraToSemifreeAlgebra M).obj A
    have h1 : (projOf M split Y).f ≫ (split Y).ι = 𝟙 Y.A :=
      (congrArg (· ≫ (split Y).ι) (projOf_f M split Y)).trans
        ((split Y).π_ι.trans (algebraToSemifree_idem M A))
    exact h1

private noncomputable def adjRightOf (M : Monad C)
    (split : ∀ Y : (semifree M).Algebra, IdemSplit M Y) :
    algebraToSemifreeAlgebra M ⊣ reflectorOf M split where
  unit :=
    { app := algebraUnitOf M split
      naturality := fun {A₁ A₂} f ↦ by
        ext
        dsimp only [algebraUnitOf, reflectorOf, algebraOfSplit, Functor.id_obj, Functor.id_map,
          Functor.comp_obj, Functor.comp_map, Algebra.comp_f]
        let Y₁ := (algebraToSemifreeAlgebra M).obj A₁
        let Y₂ := (algebraToSemifreeAlgebra M).obj A₂
        let g := (algebraToSemifreeAlgebra M).map f
        have hidem : (split Y₁).π ≫ (split Y₁).ι = 𝟙 Y₁.A :=
          (split Y₁).π_ι.trans (algebraToSemifree_idem M A₁)
        have h1 : g.f ≫ (split Y₂).π = (split Y₁).π ≫ (split Y₁).ι ≫ g.f ≫ (split Y₂).π := by
          rw [← Category.assoc, hidem, Category.id_comp]
        exact h1 }
  counit :=
    { app := inclOf M split
      naturality := fun {Y₁ Y₂} g ↦ by
        ext
        dsimp only [reflectorOf, algebraOfSplit, Functor.comp_obj, Functor.comp_map,
          Functor.id_obj, Functor.id_map, Algebra.comp_f]
        have h1 : ((split Y₁).ι ≫ g.f ≫ (split Y₂).π) ≫ (split Y₂).ι = (split Y₁).ι ≫ g.f := by
          rw [Category.assoc, Category.assoc, (split Y₂).π_ι,
            ← semifreeAlgebraIdem_naturality M g, ← (split Y₁).π_ι,
            Category.assoc (split Y₁).π, ← Category.assoc (split Y₁).ι, (split Y₁).ι_π,
            Category.id_comp]
        have hL : ((split Y₁).ι ≫ g.f ≫ (split Y₂).π) ≫ (inclOf M split Y₂).f =
            ((split Y₁).ι ≫ g.f ≫ (split Y₂).π) ≫ (split Y₂).ι :=
          congrArg (((split Y₁).ι ≫ g.f ≫ (split Y₂).π) ≫ ·) (inclOf_f M split Y₂)
        have hR : (inclOf M split Y₁).f ≫ g.f = (split Y₁).ι ≫ g.f :=
          congrArg (· ≫ g.f) (inclOf_f M split Y₁)
        exact hL.trans (h1.trans hR.symm) }
  left_triangle_components A := by
    ext
    dsimp only [Functor.comp_obj, Functor.id_obj, Algebra.comp_f, Algebra.id_f, algebraUnitOf]
    let Y := (algebraToSemifreeAlgebra M).obj A
    have h1 : (split Y).π ≫ (inclOf M split Y).f = 𝟙 Y.A :=
      (congrArg ((split Y).π ≫ ·) (inclOf_f M split Y)).trans
        ((split Y).π_ι.trans (algebraToSemifree_idem M A))
    exact h1
  right_triangle_components Y := by
    ext
    dsimp only [Functor.comp_obj, Functor.id_obj, Algebra.comp_f, Algebra.id_f, algebraUnitOf]
    let A := (reflectorOf M split).obj Y
    let Y' := (algebraToSemifreeAlgebra M).obj A
    have hidem : (split Y').π ≫ (split Y').ι = 𝟙 Y'.A :=
      (split Y').π_ι.trans (algebraToSemifree_idem M A)
    have h1 : (split Y').π ≫ (split Y').ι ≫ (inclOf M split Y).f ≫ (split Y).π =
        (inclOf M split Y).f ≫ (split Y).π := by
      rw [← Category.assoc, hidem, Category.id_comp]
    have h2 : (inclOf M split Y).f ≫ (split Y).π = 𝟙 (split Y).pt :=
      (congrArg (· ≫ (split Y).π) (inclOf_f M split Y)).trans (split Y).ι_π
    exact h1.trans h2

private noncomputable def algebraToSemifreeCompReflectorIsoOf (M : Monad C)
    (split : ∀ Y : (semifree M).Algebra, IdemSplit M Y) :
    algebraToSemifreeAlgebra M ⋙ reflectorOf M split ≅ 𝟭 M.Algebra :=
  NatIso.ofComponents
    (fun A ↦
      { hom := algebraCounitOf M split A
        inv := algebraUnitOf M split A
        hom_inv_id := by ext; exact (split _).ι_π
        inv_hom_id := by
          ext
          exact ((split _).π_ι.trans (algebraToSemifree_idem M A)) })
    (fun f ↦ (adjLeftOf M split).counit.naturality f)

private lemma toSemialgebra_semifree_free_a (M : Monad C) (X : C) :
    ((semifreeAlgebraToSemialgebra M).obj ((semifree M).free.obj X)).a =
      M.map (semifreeCollapse M X) ≫ M.μ.app X ≫ coprod.inr := by
  change (coprod.inr : M.obj (X ⨿ M.obj X) ⟶ _) ≫
      coprod.desc (𝟙 (X ⨿ M.obj X)) (semifreeμRight M X) = _
  rw [coprod.inr_desc]; rfl

/-- Canonical splitting `(M.obj X, coprod.inr, semifreeCollapse M X)` of the idempotent on
`((semifree M).free.obj X)`. -/
private noncomputable def canonicalFreeSplit (M : Monad C) (X : C) :
    IdemSplit M ((semifree M).free.obj X) where
  pt := M.obj X
  ι := coprod.inr
  π := semifreeCollapse M X
  ι_π := inr_semifreeCollapse M X
  π_ι := by
    rw [semifreeAlgebraIdem_def, toSemialgebra_semifree_free_a]
    change semifreeCollapse M X ≫ coprod.inr =
      M.η.app (X ⨿ M.obj X) ≫ M.map (semifreeCollapse M X) ≫ M.μ.app X ≫ coprod.inr
    rw [← Monad.unit_naturality_assoc C M (semifreeCollapse M X), M.left_unit_assoc X]

private noncomputable def splitAlgebraIso {M : Monad C} {Y : (semifree M).Algebra}
    (s₁ s₂ : IdemSplit M Y) : algebraOfSplit s₁ ≅ algebraOfSplit s₂ where
  hom :=
    { f := s₁.ι ≫ s₂.π
      h := by
        dsimp only [algebraOfSplit]
        calc
          M.map (s₁.ι ≫ s₂.π) ≫ M.map s₂.ι ≫ semialgebraAction M Y ≫ s₂.π
            = M.map s₁.ι ≫ M.map (s₂.π ≫ s₂.ι) ≫ semialgebraAction M Y ≫ s₂.π := by
              rw [(M : C ⥤ C).map_comp, (M : C ⥤ C).map_comp]; simp only [Category.assoc]
          _ = M.map s₁.ι ≫ semialgebraAction M Y ≫ s₂.π := by
              rw [s₂.π_ι, idem_comp_semialgebraAction_assoc]
          _ = (M.map s₁.ι ≫ semialgebraAction M Y ≫ s₁.π) ≫ s₁.ι ≫ s₂.π := by
              simp only [Category.assoc]
              rw [← Category.assoc s₁.π s₁.ι, s₁.π_ι, semialgebraAction_comp_idem_assoc] }
  inv :=
    { f := s₂.ι ≫ s₁.π
      h := by
        dsimp only [algebraOfSplit]
        calc
          M.map (s₂.ι ≫ s₁.π) ≫ M.map s₁.ι ≫ semialgebraAction M Y ≫ s₁.π
            = M.map s₂.ι ≫ M.map (s₁.π ≫ s₁.ι) ≫ semialgebraAction M Y ≫ s₁.π := by
              rw [(M : C ⥤ C).map_comp, (M : C ⥤ C).map_comp]; simp only [Category.assoc]
          _ = M.map s₂.ι ≫ semialgebraAction M Y ≫ s₁.π := by
              rw [s₁.π_ι, idem_comp_semialgebraAction_assoc]
          _ = (M.map s₂.ι ≫ semialgebraAction M Y ≫ s₂.π) ≫ s₂.ι ≫ s₁.π := by
              simp only [Category.assoc]
              rw [← Category.assoc s₂.π s₂.ι, s₂.π_ι, semialgebraAction_comp_idem_assoc] }
  hom_inv_id := by
    ext
    dsimp only [Algebra.comp_f, Algebra.id_f, algebraOfSplit]
    rw [Category.assoc, ← Category.assoc s₂.π, s₂.π_ι, ← s₁.π_ι, Category.assoc s₁.π,
      ← Category.assoc s₁.ι, s₁.ι_π, Category.id_comp]
  inv_hom_id := by
    ext
    dsimp only [Algebra.comp_f, Algebra.id_f, algebraOfSplit]
    rw [Category.assoc, ← Category.assoc s₁.π, s₁.π_ι, ← s₂.π_ι, Category.assoc s₂.π,
      ← Category.assoc s₂.ι, s₂.ι_π, Category.id_comp]

private lemma canonicalFreeSplit_algebra_eq (M : Monad C) (X : C) :
    M.map (canonicalFreeSplit M X).ι ≫
        semialgebraAction M ((semifree M).free.obj X) ≫
          (canonicalFreeSplit M X).π =
      M.μ.app X := by
  have ha : semialgebraAction M ((semifree M).free.obj X) =
      M.map (semifreeCollapse M X) ≫ M.μ.app X ≫ coprod.inr :=
    toSemialgebra_semifree_free_a M X
  have hrhs : M.map (coprod.inr : M.obj X ⟶ X ⨿ M.obj X) ≫
      (M.map (semifreeCollapse M X) ≫ M.μ.app X ≫ coprod.inr) ≫ semifreeCollapse M X =
      M.μ.app X := by
    simp only [Category.assoc]
    rw [inr_semifreeCollapse, Category.comp_id, ← (M : C ⥤ C).map_comp_assoc,
      inr_semifreeCollapse, (M : C ⥤ C).map_id, Category.id_comp]
  exact (congrArg (fun φ : M.obj (X ⨿ M.obj X) ⟶ X ⨿ M.obj X ↦
    M.map (coprod.inr : M.obj X ⟶ _) ≫ φ ≫ semifreeCollapse M X) ha).trans hrhs

private lemma canonicalFreeSplit_naturality (M : Monad C) {X Y : C} (f : X ⟶ Y) :
    ((semifree M).free.map f).f ≫ (canonicalFreeSplit M Y).π =
      (canonicalFreeSplit M X).π ≫ (M.free.map f).f := by
  change coprod.map f (M.map f) ≫ semifreeCollapse M Y = semifreeCollapse M X ≫ M.map f
  exact semifreeCollapse_naturality M f

private noncomputable def semifreeFreeCompReflectorIsoOf (M : Monad C)
    (split : ∀ Y : (semifree M).Algebra, IdemSplit M Y) :
    (semifree M).free ⋙ reflectorOf M split ≅ M.free :=
  NatIso.ofComponents
    (fun X ↦
      let s := split ((semifree M).free.obj X)
      let cf := canonicalFreeSplit M X
      let e := splitAlgebraIso s cf
      { hom :=
          { f := s.ι ≫ cf.π
            h := (congrArg (M.map (s.ι ≫ cf.π) ≫ ·)
              (canonicalFreeSplit_algebra_eq M X).symm).trans e.hom.h }
        inv :=
          { f := cf.ι ≫ s.π
            h := e.inv.h.trans
              (congrArg (· ≫ cf.ι ≫ s.π) (canonicalFreeSplit_algebra_eq M X)) }
        hom_inv_id := e.hom_inv_id
        inv_hom_id := by
          ext
          dsimp only [Algebra.comp_f, Algebra.id_f]
          have h1 : (cf.ι ≫ s.π) ≫ s.ι ≫ cf.π = 𝟙 cf.pt := by
            rw [Category.assoc, ← Category.assoc s.π, s.π_ι, ← cf.π_ι, Category.assoc cf.π,
              ← Category.assoc cf.ι, cf.ι_π, Category.id_comp]
          exact h1 })
    (fun {X Y} f ↦ by
      ext
      dsimp only [Functor.comp_obj, Functor.comp_map, Algebra.comp_f, reflectorOf]
      let sX := split ((semifree M).free.obj X)
      let sY := split ((semifree M).free.obj Y)
      let cfX := canonicalFreeSplit M X
      let cfY := canonicalFreeSplit M Y
      have hπY : sY.π ≫ sY.ι = cfY.π ≫ cfY.ι := sY.π_ι.trans cfY.π_ι.symm
      have h1 : (sX.ι ≫ ((semifree M).free.map f).f ≫ sY.π) ≫ sY.ι ≫ cfY.π =
          sX.ι ≫ ((semifree M).free.map f).f ≫ cfY.π := by
        rw [Category.assoc, Category.assoc, ← Category.assoc sY.π, hπY,
          Category.assoc cfY.π, cfY.ι_π, Category.comp_id]
      have h2 : sX.ι ≫ ((semifree M).free.map f).f ≫ cfY.π =
          (sX.ι ≫ cfX.π) ≫ (M.free.map f).f :=
        (congrArg (sX.ι ≫ ·) (canonicalFreeSplit_naturality M f)).trans
          (Category.assoc _ _ _).symm
      exact h1.trans h2)

private noncomputable def chosenSplit (M : Monad C) [IsIdempotentComplete C]
    (Y : (semifree M).Algebra) : IdemSplit M Y :=
  let h := IsIdempotentComplete.idempotents_split Y.A (semifreeAlgebraIdem M Y)
    (semifreeAlgebraIdem_idem M Y)
  { pt := Classical.choose h
    ι := Classical.choose (Classical.choose_spec h)
    π := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    ι_π := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).1
    π_ι := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2 }

/-- Garner's idempotent-splitting reflector `K : EM(M^s) ⥤ EM(M)` assuming
`[IsIdempotentComplete C]`. Sends `(Y, α)` to the splitting of `η_Y ≫ inr ≫ α` endowed with the
induced `M`-algebra structure. -/
noncomputable def semifreeAlgebraReflector (M : Monad C) [IsIdempotentComplete C] :
    (semifree M).Algebra ⥤ M.Algebra :=
  reflectorOf M (chosenSplit M)

/-- Canonical `(semifree M)`-algebra inclusion `I(K Y) ⟶ Y` (counit of `I ⊣ K`). -/
noncomputable def semifreeAlgebraReflectorIncl (M : Monad C) [IsIdempotentComplete C]
    (Y : (semifree M).Algebra) :
    (algebraToSemifreeAlgebra M).obj ((semifreeAlgebraReflector M).obj Y) ⟶ Y :=
  inclOf M (chosenSplit M) Y

/-- Canonical `(semifree M)`-algebra retraction `Y ⟶ I(K Y)` (unit of `K ⊣ I`). -/
noncomputable def semifreeAlgebraReflectorProj (M : Monad C) [IsIdempotentComplete C]
    (Y : (semifree M).Algebra) :
    Y ⟶ (algebraToSemifreeAlgebra M).obj ((semifreeAlgebraReflector M).obj Y) :=
  projOf M (chosenSplit M) Y

/-- Splitting identity `ι ≫ π = 𝟙` for `semifreeAlgebraReflectorIncl` and
`semifreeAlgebraReflectorProj`. -/
@[reassoc (attr := simp)]
theorem semifreeAlgebraReflectorIncl_comp_proj (M : Monad C) [IsIdempotentComplete C]
    (Y : (semifree M).Algebra) :
    (semifreeAlgebraReflectorIncl M Y).f ≫ (semifreeAlgebraReflectorProj M Y).f =
      𝟙 ((semifreeAlgebraReflector M).obj Y).A := by
  rw [semifreeAlgebraReflectorIncl, semifreeAlgebraReflectorProj, inclOf_f, projOf_f]
  exact (chosenSplit M Y).ι_π

/-- Splitting identity `π ≫ ι = η_Y ≫ inr ≫ Y.a` for `semifreeAlgebraReflectorProj` and
`semifreeAlgebraReflectorIncl`. -/
@[reassoc (attr := simp)]
theorem semifreeAlgebraReflectorProj_comp_incl (M : Monad C) [IsIdempotentComplete C]
    (Y : (semifree M).Algebra) :
    (semifreeAlgebraReflectorProj M Y).f ≫ (semifreeAlgebraReflectorIncl M Y).f =
      semifreeAlgebraIdem M Y := by
  rw [semifreeAlgebraReflectorIncl, semifreeAlgebraReflectorProj, inclOf_f, projOf_f]
  exact (chosenSplit M Y).π_ι

/-- Left adjunction `K ⊣ I` (`semifreeAlgebraReflector M ⊣ algebraToSemifreeAlgebra M`). -/
noncomputable def semifreeAlgebraReflectorAdj (M : Monad C) [IsIdempotentComplete C] :
    semifreeAlgebraReflector M ⊣ algebraToSemifreeAlgebra M :=
  adjLeftOf M (chosenSplit M)

/-- Right adjunction `I ⊣ K` (`algebraToSemifreeAlgebra M ⊣ semifreeAlgebraReflector M`). -/
noncomputable def algebraToSemifreeAlgebraAdj (M : Monad C) [IsIdempotentComplete C] :
    algebraToSemifreeAlgebra M ⊣ semifreeAlgebraReflector M :=
  adjRightOf M (chosenSplit M)

/-- Natural isomorphism `I ⋙ K ≅ 𝟭 M.Algebra` (`algebraToSemifreeAlgebra M` is a full
reflective and coreflective embedding). -/
noncomputable def algebraToSemifreeAlgebraCompReflectorIso (M : Monad C)
    [IsIdempotentComplete C] :
    algebraToSemifreeAlgebra M ⋙ semifreeAlgebraReflector M ≅ 𝟭 M.Algebra :=
  algebraToSemifreeCompReflectorIsoOf M (chosenSplit M)

/-- `algebraToSemifreeAlgebra M` is fully faithful (unconditionally, via
`EM(M^s) ≅ EM_s(M)` and `Semialgebra.fullyFaithfulOfAlgebra M`). -/
noncomputable def fullyFaithfulAlgebraToSemifreeAlgebra (M : Monad C) :
    (algebraToSemifreeAlgebra M).FullyFaithful where
  preimage {A B} g :=
    (Semialgebra.fullyFaithfulOfAlgebra M).preimage
      { f := g.f
        h := by
          have hg := ((semifreeAlgebraToSemialgebra M).map g).h
          change M.map g.f ≫ B.a = A.a ≫ g.f
          have h1 : M.map g.f ≫ ((semifreeAlgebraToSemialgebra M).obj
              ((algebraToSemifreeAlgebra M).obj B)).a = M.map g.f ≫ B.a :=
            congrArg (M.map g.f ≫ ·) (toSemialgebra_algebraToSemifree_a M B)
          have h2 : ((semifreeAlgebraToSemialgebra M).obj
              ((algebraToSemifreeAlgebra M).obj A)).a ≫ g.f = A.a ≫ g.f :=
            congrArg (· ≫ g.f) (toSemialgebra_algebraToSemifree_a M A)
          exact h1.symm.trans (hg.trans h2) }
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Natural isomorphism `(semifree M).free ⋙ semifreeAlgebraReflector M ≅ M.free`
(`K ∘ F^{M^s} ≅ F^M`). -/
noncomputable def semifreeFreeCompReflectorIso (M : Monad C) [IsIdempotentComplete C] :
    (semifree M).free ⋙ semifreeAlgebraReflector M ≅ M.free :=
  semifreeFreeCompReflectorIsoOf M (chosenSplit M)

end IdempotentSplittingReflector

section SemialgebraGarnerAdjunctions

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C] [IsIdempotentComplete C]

/-- Garner's reflector `M.Semialgebra ⥤ M.Algebra` (`EM_s(M) ⥤ EM(M)`) obtained by composing
`semialgebraToSemifreeAlgebra M` with `semifreeAlgebraReflector M`. -/
noncomputable def semialgebraReflector (M : Monad C) : M.Semialgebra ⥤ M.Algebra :=
  semialgebraToSemifreeAlgebra M ⋙ semifreeAlgebraReflector M

/-- Left adjunction of Garner (Lemma 12) between `M.Semialgebra` and `M.Algebra`:
`semialgebraReflector M ⊣ Semialgebra.ofAlgebra M`. -/
noncomputable def semialgebraReflectorAdj (M : Monad C) :
    semialgebraReflector M ⊣ Semialgebra.ofAlgebra M :=
  Adjunction.ofNatIsoRight
    ((semialgebraEquivSemifreeAlgebra M).toAdjunction.comp (semifreeAlgebraReflectorAdj M))
    (eqToIso (algebraToSemifree_comp_toSemialgebra M))

/-- Right adjunction of Garner (Lemma 12) between `M.Semialgebra` and `M.Algebra`:
`Semialgebra.ofAlgebra M ⊣ semialgebraReflector M`. -/
noncomputable def ofAlgebraAdjSemialgebraReflector (M : Monad C) :
    Semialgebra.ofAlgebra M ⊣ semialgebraReflector M :=
  Adjunction.ofNatIsoLeft
    ((algebraToSemifreeAlgebraAdj M).comp (semialgebraEquivSemifreeAlgebra M).toAdjunction')
    (eqToIso (algebraToSemifree_comp_toSemialgebra M))

end SemialgebraGarnerAdjunctions

section CanonicalFreeSplitting

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C]

/-- On a free `(semifree M)`-algebra `(semifree M).free.obj X`, the canonical idempotent equals
`semifreeCollapse M X ≫ coprod.inr`, which canonically splits through `M.obj X`. -/
theorem semifreeAlgebraIdem_free (M : Monad C) (X : C) :
    semifreeAlgebraIdem M ((semifree M).free.obj X) = semifreeCollapse M X ≫ coprod.inr :=
  (canonicalFreeSplit M X).π_ι.symm

/-- Splitting `(M.obj X, coprod.inr, semifreeCollapse M X)` produces the exact `M`-algebra
multiplication `M.μ.app X` on `M.obj X`. -/
theorem canonicalFreeSplitting_algebra_eq (M : Monad C) (X : C) :
    M.map (coprod.inr : M.obj X ⟶ X ⨿ M.obj X) ≫
        ((semifreeAlgebraToSemialgebra M).obj ((semifree M).free.obj X)).a ≫
          semifreeCollapse M X =
      M.μ.app X :=
  canonicalFreeSplit_algebra_eq M X

/-- Under the canonical free splitting `(M.obj X, coprod.inr, semifreeCollapse M X)`, the
induced morphism for `(semifree M).free.map f` equals `(M.free.map f).f = M.map f`. -/
theorem canonicalFreeSplitting_map_eq (M : Monad C) {X Y : C} (f : X ⟶ Y) :
    (coprod.inr : M.obj X ⟶ X ⨿ M.obj X) ≫
        ((semifree M).free.map f).f ≫ semifreeCollapse M Y =
      (M.free.map f).f := by
  change (coprod.inr : M.obj X ⟶ _) ≫ coprod.map f (M.map f) ≫ semifreeCollapse M Y = M.map f
  rw [coprod.inr_map_assoc, inr_semifreeCollapse, Category.comp_id]

private noncomputable def freeOverrideSplit (M : Monad C) [IsIdempotentComplete C]
    (Y : (semifree M).Algebra) : IdemSplit M Y := by
  classical
  exact if h : ∃ X : C, Y = (semifree M).free.obj X then
    h.choose_spec.symm ▸ canonicalFreeSplit M h.choose
  else chosenSplit M Y

private lemma freeOverrideSplit_free (M : Monad C) [IsIdempotentComplete C]
    (hinj : Function.Injective (fun X : C ↦ (semifree M).free.obj X)) (X : C) :
    freeOverrideSplit M ((semifree M).free.obj X) = canonicalFreeSplit M X := by
  classical
  have hex : ∃ X₀ : C, (semifree M).free.obj X = (semifree M).free.obj X₀ := ⟨X, rfl⟩
  rw [freeOverrideSplit, dite_eq_left hex]
  have hX : hex.choose = X := (hinj hex.choose_spec).symm
  have haux : ∀ {X₀ X : C} (hX : X₀ = X)
      (hY : (semifree M).free.obj X₀ = (semifree M).free.obj X),
      hY ▸ canonicalFreeSplit M X₀ = canonicalFreeSplit M X := by
    intro X₀ X hX hY
    subst hX
    rfl
  exact haux hX hex.choose_spec.symm

/-- Under `[IsIdempotentComplete C]`, whenever `(semifree M).free` is injective on objects, there
exists a splitting choice for `K : EM(M^s) ⥤ EM(M)` giving both adjunctions `K ⊣ I` and `I ⊣ K`
together with strict functor equality `(semifree M).free ⋙ K = M.free`. -/
theorem exists_semifreeAlgebraReflector_free_eq_of_obj_inj (M : Monad C)
    [IsIdempotentComplete C]
    (hinj : Function.Injective (fun X : C ↦ (semifree M).free.obj X)) :
    ∃ K : (semifree M).Algebra ⥤ M.Algebra,
      Nonempty (K ⊣ algebraToSemifreeAlgebra M) ∧
        Nonempty (algebraToSemifreeAlgebra M ⊣ K) ∧
        (semifree M).free ⋙ K = M.free := by
  let split := freeOverrideSplit M
  let K := reflectorOf M split
  have hobj : ∀ X : C, K.obj ((semifree M).free.obj X) = M.free.obj X := by
    intro X
    dsimp only [K, split, reflectorOf, algebraOfSplit]
    rw [freeOverrideSplit_free M hinj X]
    change (Algebra.mk (M.obj X) _ _ _) = M.free.obj X
    congr 1
    exact canonicalFreeSplitting_algebra_eq M X
  refine ⟨K, ⟨adjLeftOf M split⟩, ⟨adjRightOf M split⟩, CategoryTheory.Functor.ext hobj ?_⟩
  intro X Y f
  have heq : ∀ {A B : M.Algebra} (h : A = B),
      (eqToHom h).f = eqToHom (congrArg Algebra.A h) := by rintro A _ rfl; rfl
  ext
  simp only [Functor.comp_map, Algebra.comp_f, heq]
  have hmap_aux : ∀ {sX : IdemSplit M ((semifree M).free.obj X)}
      {sY : IdemSplit M ((semifree M).free.obj Y)}
      (hsX : sX = canonicalFreeSplit M X) (hsY : sY = canonicalFreeSplit M Y)
      (hAX : algebraOfSplit sX = M.free.obj X) (hAY : algebraOfSplit sY = M.free.obj Y),
      sX.ι ≫ ((semifree M).free.map f).f ≫ sY.π =
        eqToHom (congrArg Algebra.A hAX) ≫ (M.free.map f).f ≫
          eqToHom (congrArg Algebra.A hAY.symm) := by
    intro sX sY hsX hsY hAX hAY
    subst hsX; subst hsY
    change (coprod.inr : M.obj X ⟶ _) ≫ ((semifree M).free.map f).f ≫ semifreeCollapse M Y =
      eqToHom (rfl : M.obj X = M.obj X) ≫ (M.free.map f).f ≫ eqToHom (rfl : M.obj Y = M.obj Y)
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
      canonicalFreeSplitting_map_eq M f]
  exact hmap_aux (freeOverrideSplit_free M hinj X) (freeOverrideSplit_free M hinj Y)
    (hobj X) (hobj Y)

end CanonicalFreeSplitting

section TriangleCommutationAndCounterexamples

/-- Bundled statement of the four adjunctions and two commuting triangles of Section 6
(`conclusion.tex:29-54`): `F^M ⊣ U^M`, `F^{M^s} ⊣ U^{M^s}`, `K ⊣ I`, `I ⊣ K`, together with
strict forgetful commutation `U^{M^s} ∘ I = U^M` and free-functor commutation
`K ∘ F^{M^s} ≅ F^M`. -/
theorem conclusion_adjunctions_and_commutation {C : Type u} [Category.{v} C]
    [HasBinaryCoproducts C] [IsIdempotentComplete C] (M : Monad C) :
    Nonempty (M.free ⊣ M.forget) ∧
      Nonempty ((semifree M).free ⊣ (semifree M).forget) ∧
      Nonempty (semifreeAlgebraReflector M ⊣ algebraToSemifreeAlgebra M) ∧
      Nonempty (algebraToSemifreeAlgebra M ⊣ semifreeAlgebraReflector M) ∧
      (algebraToSemifreeAlgebra M ⋙ (semifree M).forget = M.forget) ∧
      Nonempty ((semifree M).free ⋙ semifreeAlgebraReflector M ≅ M.free) :=
  ⟨⟨M.adj⟩, ⟨(semifree M).adj⟩, ⟨semifreeAlgebraReflectorAdj M⟩, ⟨algebraToSemifreeAlgebraAdj M⟩,
    algebraToSemifreeAlgebra_comp_forget M, ⟨semifreeFreeCompReflectorIso M⟩⟩

/-- Canonical idempotent completeness of `Type u` (splitting `p : X → X` via fixed points
`{x : X // p x = x}`), kept private to avoid polluting global instances on `Type u`. -/
private theorem typeIsIdempotentComplete : IsIdempotentComplete (Type u) where
  idempotents_split X p hp :=
    ⟨{x : X // p x = x},
      TypeCat.ofHom Subtype.val,
      TypeCat.ofHom (fun x ↦ ⟨p x, congrArg (fun φ : X ⟶ X ↦ φ x) hp⟩),
      by ext x; exact x.2,
      rfl⟩

/-- No left adjoint `K` to `I = algebraToSemifreeAlgebra (Monad.id (Type 0))` can commute with the
forgetful functors even up to natural isomorphism (`K ⋙ U^M ≇ U^{M^s}`): evaluating at
`constTrueIdSemifreeAlgebra` yields a subsingleton carrier instead of `Bool`. -/
theorem not_nonempty_iso_forget_of_leftAdjoint
    (K : (semifree (Monad.id (Type 0))).Algebra ⥤ (Monad.id (Type 0)).Algebra)
    (adj : K ⊣ algebraToSemifreeAlgebra (Monad.id (Type 0))) :
    IsEmpty (K ⋙ (Monad.id (Type 0)).forget ≅ (semifree (Monad.id (Type 0))).forget) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  let M₀ := Monad.id (Type 0)
  let Y := constTrueIdSemifreeAlgebra
  let B : M₀.Algebra := M₀.free.obj Bool
  let x₀ : (K.obj Y).A := (e.inv.app Y) false
  let x₁ : (K.obj Y).A := (e.inv.app Y) true
  have haK : (K.obj Y).a = 𝟙 (K.obj Y).A := (K.obj Y).unit
  have haB : B.a = 𝟙 B.A := B.unit
  let mkHom : ((K.obj Y).A → Bool) → (K.obj Y ⟶ B) := fun φ ↦
    { f := TypeCat.ofHom φ
      h := by
        have hcomp : TypeCat.ofHom φ ≫ 𝟙 B.A = 𝟙 (K.obj Y).A ≫ TypeCat.ofHom φ :=
          (Category.comp_id _).trans (Category.id_comp _).symm
        change M₀.map (TypeCat.ofHom φ) ≫ B.a = (K.obj Y).a ≫ TypeCat.ofHom φ
        rw [haB, haK]; exact hcomp }
  let f₀ : K.obj Y ⟶ B := mkHom (fun _ ↦ false)
  let f₁ : K.obj Y ⟶ B := mkHom (fun _ ↦ true)
  let f₂ : K.obj Y ⟶ B := mkHom (fun x ↦ (e.hom.app Y) x)
  have hf01 : f₀ ≠ f₁ := fun h ↦ by cases congrArg (fun φ ↦ φ.f x₀) h
  have hf02 : f₀ ≠ f₂ := fun h ↦ by
    have h1 : (e.hom.app Y) x₁ = true :=
      congrArg (fun φ : Bool ⟶ Bool ↦ φ true) (e.inv_hom_id_app Y)
    have := (congrArg (fun φ ↦ φ.f x₁) h).trans h1
    cases this
  have hf12 : f₁ ≠ f₂ := fun h ↦ by
    have h0 : (e.hom.app Y) x₀ = false :=
      congrArg (fun φ : Bool ⟶ Bool ↦ φ false) (e.inv_hom_id_app Y)
    have := (congrArg (fun φ ↦ φ.f x₀) h).trans h0
    cases this
  let g₀ := (adj.homEquiv Y B) f₀
  let g₁ := (adj.homEquiv Y B) f₁
  let g₂ := (adj.homEquiv Y B) f₂
  have hg01 : g₀ ≠ g₁ := fun h ↦ hf01 ((adj.homEquiv Y B).injective h)
  have hg02 : g₀ ≠ g₂ := fun h ↦ hf02 ((adj.homEquiv Y B).injective h)
  have hg12 : g₁ ≠ g₂ := fun h ↦ hf12 ((adj.homEquiv Y B).injective h)
  have hconst : ∀ g : Y ⟶ (algebraToSemifreeAlgebra M₀).obj B, g.f false = g.f true := by
    intro g
    have hsem := ((semifreeAlgebraToSemialgebra M₀).map g).h
    have hY : ((semifreeAlgebraToSemialgebra M₀).obj Y).a = constTrueIdSemialgebra.a := by
      change (coprod.inr : M₀.obj Bool ⟶ Bool ⨿ M₀.obj Bool) ≫
          coprod.desc (𝟙 Bool) constTrueIdSemialgebra.a = constTrueIdSemialgebra.a
      exact coprod.inr_desc _ _
    have hB : ((semifreeAlgebraToSemialgebra M₀).obj ((algebraToSemifreeAlgebra M₀).obj B)).a =
        B.a := by
      rw [toSemialgebra_algebraToSemifree_a]
    have hfn := congrArg (fun φ : Bool ⟶ Bool ↦ φ false) hsem
    change (((semifreeAlgebraToSemialgebra M₀).obj ((algebraToSemifreeAlgebra M₀).obj B)).a)
        (g.f false) =
      g.f (((semifreeAlgebraToSemialgebra M₀).obj Y).a false) at hfn
    rw [hB, hY, haB] at hfn
    exact hfn
  have hext : ∀ {a b : Y ⟶ (algebraToSemifreeAlgebra M₀).obj B},
      a.f true = b.f true → a = b := by
    intro a b hab
    ext x
    cases x
    · exact (hconst a).trans (hab.trans (hconst b).symm)
    · exact hab
  cases h0 : g₀.f true <;> cases h1 : g₁.f true <;> cases h2 : g₂.f true
  · exact hg01 (hext (h0.trans h1.symm))
  · exact hg01 (hext (h0.trans h1.symm))
  · exact hg02 (hext (h0.trans h2.symm))
  · exact hg12 (hext (h1.trans h2.symm))
  · exact hg12 (hext (h1.trans h2.symm))
  · exact hg02 (hext (h0.trans h2.symm))
  · exact hg01 (hext (h0.trans h1.symm))
  · exact hg01 (hext (h0.trans h1.symm))

/-- No right adjoint `K` to `I = algebraToSemifreeAlgebra (Monad.id (Type 0))` can commute with the
forgetful functors even up to natural isomorphism (`K ⋙ U^M ≇ U^{M^s}`). -/
theorem not_nonempty_iso_forget_of_rightAdjoint
    (K : (semifree (Monad.id (Type 0))).Algebra ⥤ (Monad.id (Type 0)).Algebra)
    (adj : algebraToSemifreeAlgebra (Monad.id (Type 0)) ⊣ K) :
    IsEmpty (K ⋙ (Monad.id (Type 0)).forget ≅ (semifree (Monad.id (Type 0))).forget) := by
  refine ⟨fun e ↦ ?_⟩
  let M₀ := Monad.id (Type 0)
  let Y := constTrueIdSemifreeAlgebra
  let B : M₀.Algebra := M₀.free.obj PUnit
  let x₀ : (K.obj Y).A := (e.inv.app Y) false
  let x₁ : (K.obj Y).A := (e.inv.app Y) true
  have hxne : x₀ ≠ x₁ := by
    intro h
    have happ := congrArg (fun x ↦ (e.hom.app Y) x) h
    have h0 : (e.hom.app Y) x₀ = false :=
      congrArg (fun φ : Bool ⟶ Bool ↦ φ false) (e.inv_hom_id_app Y)
    have h1 : (e.hom.app Y) x₁ = true :=
      congrArg (fun φ : Bool ⟶ Bool ↦ φ true) (e.inv_hom_id_app Y)
    rw [h0, h1] at happ
    cases happ
  have haK : (K.obj Y).a = 𝟙 (K.obj Y).A := (K.obj Y).unit
  have haB : B.a = 𝟙 B.A := B.unit
  let mkHom : (K.obj Y).A → (B ⟶ K.obj Y) := fun x ↦
    { f := TypeCat.ofHom (fun _ ↦ x)
      h := by
        have hcomp : TypeCat.ofHom (fun _ : B.A ↦ x) ≫ 𝟙 (K.obj Y).A =
            𝟙 B.A ≫ TypeCat.ofHom (fun _ ↦ x) :=
          (Category.comp_id _).trans (Category.id_comp _).symm
        change M₀.map (TypeCat.ofHom (fun _ ↦ x)) ≫ (K.obj Y).a =
          B.a ≫ TypeCat.ofHom (fun _ ↦ x)
        rw [haK, haB]; exact hcomp }
  let f₀ : B ⟶ K.obj Y := mkHom x₀
  let f₁ : B ⟶ K.obj Y := mkHom x₁
  have hfne : f₀ ≠ f₁ := fun h ↦ hxne (congrArg (fun φ ↦ φ.f PUnit.unit) h)
  let g₀ := (adj.homEquiv B Y).symm f₀
  let g₁ := (adj.homEquiv B Y).symm f₁
  have hgne : g₀ ≠ g₁ := fun h ↦ hfne ((adj.homEquiv B Y).symm.injective h)
  have htrue : ∀ g : (algebraToSemifreeAlgebra M₀).obj B ⟶ Y, g.f PUnit.unit = true := by
    intro g
    have hsem := ((semifreeAlgebraToSemialgebra M₀).map g).h
    have hY : ((semifreeAlgebraToSemialgebra M₀).obj Y).a = constTrueIdSemialgebra.a := by
      change (coprod.inr : M₀.obj Bool ⟶ Bool ⨿ M₀.obj Bool) ≫
          coprod.desc (𝟙 Bool) constTrueIdSemialgebra.a = constTrueIdSemialgebra.a
      exact coprod.inr_desc _ _
    have hB : ((semifreeAlgebraToSemialgebra M₀).obj ((algebraToSemifreeAlgebra M₀).obj B)).a =
        B.a := by
      rw [toSemialgebra_algebraToSemifree_a]
    have hfn := congrArg (fun φ : PUnit ⟶ Bool ↦ φ PUnit.unit) hsem
    change (((semifreeAlgebraToSemialgebra M₀).obj Y).a) (g.f PUnit.unit) =
      g.f (((semifreeAlgebraToSemialgebra M₀).obj
        ((algebraToSemifreeAlgebra M₀).obj B)).a PUnit.unit) at hfn
    rw [hB, hY, haB] at hfn
    exact hfn.symm
  exact hgne (by ext x; cases x; exact (htrue g₀).trans (htrue g₁).symm)

/-- For any idempotent-completeness structure on `Type 0`, `semifreeAlgebraReflector` does not
commute with the forgetful functors, even up to natural isomorphism. -/
theorem semifreeAlgebraReflector_comp_forget_not_iso (inst : IsIdempotentComplete (Type 0)) :
    IsEmpty (@semifreeAlgebraReflector (Type 0) _ _ (Monad.id (Type 0)) inst ⋙
      (Monad.id (Type 0)).forget ≅ (semifree (Monad.id (Type 0))).forget) :=
  not_nonempty_iso_forget_of_leftAdjoint
    (@semifreeAlgebraReflector (Type 0) _ _ (Monad.id (Type 0)) inst)
    (@semifreeAlgebraReflectorAdj (Type 0) _ _ (Monad.id (Type 0)) inst)

/-- Strict non-commutation `U^M ∘ K ≠ U^{M^s}` on `Monad.id (Type 0)`. -/
theorem semifreeAlgebraReflector_comp_forget_ne (inst : IsIdempotentComplete (Type 0)) :
    @semifreeAlgebraReflector (Type 0) _ _ (Monad.id (Type 0)) inst ⋙
      (Monad.id (Type 0)).forget ≠
      (semifree (Monad.id (Type 0))).forget := fun h ↦
  (semifreeAlgebraReflector_comp_forget_not_iso inst).false (eqToIso h)

/-- Concrete non-vacuity: `Type 0` is idempotent complete and exhibits strict non-commutation
`U^M ∘ K ≠ U^{M^s}` for `semifreeAlgebraReflector (Monad.id (Type 0))`. -/
theorem exists_reflector_comp_forget_ne :
    ∃ (inst : IsIdempotentComplete (Type 0)),
      @semifreeAlgebraReflector (Type 0) _ _ (Monad.id (Type 0)) inst ⋙
        (Monad.id (Type 0)).forget ≠
        (semifree (Monad.id (Type 0))).forget :=
  ⟨typeIsIdempotentComplete.{0},
    semifreeAlgebraReflector_comp_forget_ne typeIsIdempotentComplete.{0}⟩

/-- The free-functor inclusion triangle `M.free ⋙ I = (semifree M).free` fails even up to
natural isomorphism on `M₀ = Monad.id (Type 0)`. -/
theorem free_comp_algebraToSemifreeAlgebra_not_iso :
    IsEmpty ((Monad.id (Type 0)).free ⋙ algebraToSemifreeAlgebra (Monad.id (Type 0)) ≅
      (semifree (Monad.id (Type 0))).free) := by
  refine ⟨fun e ↦ ?_⟩
  let M₀ := Monad.id (Type 0)
  let eF := ((semifree M₀).forget).mapIso (e.app PUnit)
  let S : Type 0 := (semifree M₀).forget.obj ((semifree M₀).free.obj PUnit)
  let disc : S ⟶ Bool :=
    coprod.desc (TypeCat.ofHom (fun _ ↦ false)) (TypeCat.ofHom (fun _ ↦ true))
  let ptInl : PUnit ⟶ S := (coprod.inl : PUnit ⟶ PUnit ⨿ M₀.obj PUnit)
  let ptInr : PUnit ⟶ S := (coprod.inr : M₀.obj PUnit ⟶ PUnit ⨿ M₀.obj PUnit)
  have hsub : ptInl ≫ eF.inv = ptInr ≫ eF.inv := by ext x; rfl
  have heq : ptInl = ptInr := by
    calc ptInl = ptInl ≫ eF.inv ≫ eF.hom := by rw [eF.inv_hom_id, Category.comp_id]
      _ = (ptInl ≫ eF.inv) ≫ eF.hom := (Category.assoc _ _ _).symm
      _ = (ptInr ≫ eF.inv) ≫ eF.hom := by rw [hsub]
      _ = ptInr ≫ eF.inv ≫ eF.hom := Category.assoc _ _ _
      _ = ptInr := by rw [eF.inv_hom_id, Category.comp_id]
  have hdisc := congrArg (fun φ : PUnit ⟶ S ↦ (φ ≫ disc) PUnit.unit) heq
  have hinl : (ptInl ≫ disc) PUnit.unit = false :=
    congrArg (fun φ : PUnit ⟶ Bool ↦ φ PUnit.unit) (coprod.inl_desc _ _)
  have hinr : (ptInr ≫ disc) PUnit.unit = true :=
    congrArg (fun φ : PUnit ⟶ Bool ↦ φ PUnit.unit) (coprod.inr_desc _ _)
  rw [hinl, hinr] at hdisc
  cases hdisc

/-- Strict non-commutation `I ∘ F^M ≠ F^{M^s}` on `Monad.id (Type 0)`. -/
theorem free_comp_algebraToSemifreeAlgebra_ne :
    (Monad.id (Type 0)).free ⋙ algebraToSemifreeAlgebra (Monad.id (Type 0)) ≠
      (semifree (Monad.id (Type 0))).free := fun h ↦
  free_comp_algebraToSemifreeAlgebra_not_iso.false (eqToIso h)

end TriangleCommutationAndCounterexamples

section StrictFreeEqualityCounterexamples

private lemma algebra_eq_of_eqToHom {C : Type u} [Category.{v} C] {M : Monad C}
    {Y₁ Y₂ : M.Algebra} (hA : Y₁.A = Y₂.A)
    (ha : M.map (eqToHom hA.symm) ≫ Y₁.a ≫ eqToHom hA = Y₂.a) : Y₁ = Y₂ := by
  cases Y₁; cases Y₂; dsimp at hA; subst hA
  simp only [eqToHom_refl, (M : C ⥤ C).map_id, Category.id_comp, Category.comp_id] at ha
  subst ha; rfl

private lemma algebra_eq_of_free_eq {C : Type u} [Category.{v} C] [HasBinaryCoproducts C]
    {X₁ X₂ : C} (hA : (X₁ ⨿ X₁) = (X₂ ⨿ X₂))
    (ha : coprod.map (eqToHom hA.symm) (eqToHom hA.symm) ≫
      coprod.desc (𝟙 (X₁ ⨿ X₁))
        (coprod.desc (𝟙 X₁) (𝟙 X₁) ≫ (coprod.inr : X₁ ⟶ X₁ ⨿ X₁)) ≫ eqToHom hA =
      coprod.desc (𝟙 (X₂ ⨿ X₂))
        (coprod.desc (𝟙 X₂) (𝟙 X₂) ≫ (coprod.inr : X₂ ⟶ X₂ ⨿ X₂))) :
    (semifree (Monad.id C)).free.obj X₁ = (semifree (Monad.id C)).free.obj X₂ := by
  refine algebra_eq_of_eqToHom hA ?_
  have hs : ∀ X : C, semifreeμRight (Monad.id C) X =
      coprod.desc (𝟙 X) (𝟙 X) ≫ (coprod.inr : X ⟶ X ⨿ X) := fun X ↦ by
    change coprod.desc (𝟙 X) (𝟙 X) ≫ 𝟙 X ≫ (coprod.inr : X ⟶ X ⨿ X) = _
    rw [Category.id_comp]
  exact (congrArg (fun φ ↦ coprod.map (eqToHom hA.symm) (eqToHom hA.symm) ≫
      coprod.desc (𝟙 (X₁ ⨿ X₁)) φ ≫ eqToHom hA) (hs X₁)).trans
    (ha.trans (congrArg (fun φ ↦ coprod.desc (𝟙 (X₂ ⨿ X₂)) φ) (hs X₂)).symm)

private lemma semifree_id_free_obj_eq {C : Type u} [Category.{v} C] [HasBinaryCoproducts C]
    {X₁ X₂ Z : C} (h1 : (X₁ ⨿ X₁) = Z) (h2 : (X₂ ⨿ X₂) = Z) (u : X₁ ⟶ X₂)
    (hsub : Subsingleton (Z ⟶ X₂))
    (hinr : (coprod.inr : X₁ ⟶ X₁ ⨿ X₁) ≫ eqToHom h1 =
      u ≫ (coprod.inr : X₂ ⟶ X₂ ⨿ X₂) ≫ eqToHom h2) :
    (semifree (Monad.id C)).free.obj X₁ = (semifree (Monad.id C)).free.obj X₂ := by
  have hA : (X₁ ⨿ X₁) = (X₂ ⨿ X₂) := h1.trans h2.symm
  refine algebra_eq_of_free_eq hA (coprod.hom_ext ?_ ?_)
  · rw [coprod.inl_map_assoc, coprod.inl_desc_assoc, coprod.inl_desc, Category.id_comp,
      eqToHom_trans, eqToHom_refl]
  · refine (cancel_epi (eqToHom h2.symm)).mp ((cancel_mono (eqToHom h2)).mp ?_)
    simp only [Category.assoc]
    rw [coprod.inr_map_assoc, coprod.inr_desc_assoc, coprod.inr_desc_assoc]
    rw [← Category.assoc (eqToHom h2.symm) (eqToHom hA.symm), eqToHom_trans,
      Category.assoc (coprod.desc (𝟙 X₁) (𝟙 X₁)), eqToHom_trans, hinr,
      ← Category.assoc (eqToHom h1.symm) (coprod.desc (𝟙 X₁) (𝟙 X₁)),
      ← Category.assoc (eqToHom h1.symm ≫ coprod.desc (𝟙 X₁) (𝟙 X₁)) u,
      Category.assoc (coprod.desc (𝟙 X₂) (𝟙 X₂)) (coprod.inr : X₂ ⟶ X₂ ⨿ X₂) (eqToHom h2),
      ← Category.assoc (eqToHom h2.symm) (coprod.desc (𝟙 X₂) (𝟙 X₂))]
    exact congrArg (· ≫ (coprod.inr : X₂ ⟶ X₂ ⨿ X₂) ≫ eqToHom h2)
      (@Subsingleton.elim _ hsub _ _)

private lemma not_exists_reflector_free_eq_of_triad {C : Type u} [Category.{v} C]
    [HasBinaryCoproducts C] (one : Fin 3 → C) (one_inj : Function.Injective one) (Z : C)
    (hA : ∀ i, (one i ⨿ one i) = Z) (hsub : ∀ i, Subsingleton (Z ⟶ one i))
    (u : ∀ i j, one i ⟶ one j) (b : Fin 3 → Bool)
    (hbin : ∀ i j, b i = b j →
      (coprod.inr : one i ⟶ one i ⨿ one i) ≫ eqToHom (hA i) =
        u i j ≫ (coprod.inr : one j ⟶ one j ⨿ one j) ≫ eqToHom (hA j)) :
    ¬ ∃ K : (semifree (Monad.id C)).Algebra ⥤ (Monad.id C).Algebra,
      Nonempty (K ⊣ algebraToSemifreeAlgebra (Monad.id C)) ∧
        Nonempty (algebraToSemifreeAlgebra (Monad.id C) ⊣ K) ∧
        (semifree (Monad.id C)).free ⋙ K = (Monad.id C).free := by
  have hpig : ∃ i j : Fin 3, i ≠ j ∧ b i = b j := by
    cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2
    · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
    · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
    · exact ⟨0, 2, by decide, h0.trans h2.symm⟩
    · exact ⟨1, 2, by decide, h1.trans h2.symm⟩
    · exact ⟨1, 2, by decide, h1.trans h2.symm⟩
    · exact ⟨0, 2, by decide, h0.trans h2.symm⟩
    · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
    · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
  rcases hpig with ⟨i, j, hij, hbij⟩
  have hfree : (semifree (Monad.id C)).free.obj (one i) =
      (semifree (Monad.id C)).free.obj (one j) :=
    semifree_id_free_obj_eq (hA i) (hA j) (u i j) (hsub j) (hbin i j hbij)
  rintro ⟨K, _, _, hK⟩
  apply hij
  apply one_inj
  have h1 := congrArg (fun F : C ⥤ (Monad.id C).Algebra ↦ (F.obj (one i)).A) hK
  have h2 := congrArg (fun F : C ⥤ (Monad.id C).Algebra ↦ (F.obj (one j)).A) hK
  exact h1.symm.trans ((congrArg (fun Y ↦ (K.obj Y).A) hfree).trans h2)

private structure TwoPoset : Type 0 where
  val : Bool
  deriving DecidableEq

private instance : Category.{0} TwoPoset where
  Hom x y := PLift (x.val = false ∨ y.val = true)
  id x := ⟨by cases hx : x.val <;> simp⟩
  comp {x y z} f g := ⟨by
    rcases f with ⟨hf⟩; rcases g with ⟨hg⟩
    cases hx : x.val <;> cases hy : y.val <;> cases hz : z.val <;> simp_all⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private instance {x y : TwoPoset} : Subsingleton (x ⟶ y) :=
  ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

private instance {x y : TwoPoset} : HasColimit (pair x y) :=
  ⟨⟨{ cocone := BinaryCofan.mk (show x ⟶ ⟨x.val || y.val⟩ from
          ⟨by cases x.val <;> cases y.val <;> simp⟩)
        (show y ⟶ ⟨x.val || y.val⟩ from ⟨by cases x.val <;> cases y.val <;> simp⟩)
      isColimit := BinaryCofan.IsColimit.mk _
        (fun {T} f g ↦ ⟨by
          rcases f with ⟨hf⟩; rcases g with ⟨hg⟩
          rcases T with ⟨_ | _⟩ <;> rcases x with ⟨_ | _⟩ <;>
            rcases y with ⟨_ | _⟩ <;> simp_all⟩)
        (fun _ _ ↦ Subsingleton.elim _ _)
        (fun _ _ ↦ Subsingleton.elim _ _)
        (fun _ _ _ _ _ ↦ Subsingleton.elim _ _) }⟩⟩

private instance : HasBinaryCoproducts TwoPoset :=
  hasBinaryCoproducts_of_hasColimit_pair TwoPoset

private theorem twoPosetIsIdempotentComplete : IsIdempotentComplete TwoPoset where
  idempotents_split X _ _ := ⟨X, 𝟙 X, 𝟙 X, Category.id_comp _, Subsingleton.elim _ _⟩

/-- Joint non-vacuity witness for `exists_semifreeAlgebraReflector_free_eq_of_obj_inj`: a
non-discrete two-object poset category with binary coproducts, split idempotents, and
object-injective `(semifree (Monad.id C)).free`, yielding `K` with `K ⊣ I`, `I ⊣ K`, and strict
equality `K ∘ F^{M^s} = F^M`. -/
theorem nonempty_exists_semifreeAlgebraReflector_free_eq_witness :
    ∃ (C : Type 0) (_ : Category.{0} C) (_ : HasBinaryCoproducts C)
      (_ : IsIdempotentComplete C) (M : Monad C),
      (∃ X Y : C, X ≠ Y ∧ Nonempty (X ⟶ Y) ∧ IsEmpty (Y ⟶ X)) ∧
      Function.Injective (fun X : C ↦ (semifree M).free.obj X) ∧
      ∃ K : (semifree M).Algebra ⥤ M.Algebra,
        Nonempty (K ⊣ algebraToSemifreeAlgebra M) ∧
          Nonempty (algebraToSemifreeAlgebra M ⊣ K) ∧
          (semifree M).free ⋙ K = M.free := by
  let M := Monad.id TwoPoset
  have hinj : Function.Injective (fun X : TwoPoset ↦ (semifree M).free.obj X) := by
    intro x y hxy
    have hA : (x ⨿ x) = (y ⨿ y) := congrArg Monad.Algebra.A hxy
    have hantisymm : ∀ {a b : TwoPoset}, Nonempty (a ⟶ b) → Nonempty (b ⟶ a) → a = b := by
      rintro ⟨a⟩ ⟨b⟩ ⟨⟨hab⟩⟩ ⟨⟨hba⟩⟩
      cases a <;> cases b <;> simp_all
    exact (hantisymm ⟨coprod.inl⟩ ⟨coprod.desc (𝟙 x) (𝟙 x)⟩).trans
      (hA.trans (hantisymm ⟨coprod.inl⟩ ⟨coprod.desc (𝟙 y) (𝟙 y)⟩).symm)
  have hempty : IsEmpty ((⟨true⟩ : TwoPoset) ⟶ ⟨false⟩) :=
    ⟨fun ⟨h⟩ ↦ by cases h with | inl h1 => cases h1 | inr h2 => cases h2⟩
  refine ⟨TwoPoset, inferInstance, inferInstance, twoPosetIsIdempotentComplete, M,
    ⟨⟨false⟩, ⟨true⟩, by decide, ⟨⟨.inr rfl⟩⟩, hempty⟩, hinj,
    @exists_semifreeAlgebraReflector_free_eq_of_obj_inj TwoPoset _ _ M
      twoPosetIsIdempotentComplete hinj⟩

private inductive AlmostSkelObj : Type 1
  | one (i : Fin 3) : AlmostSkelObj
  | other (κ : Cardinal.{0}) (hκ : κ ≠ 1) : AlmostSkelObj

private def AlmostSkelObj.carrier : AlmostSkelObj → Type 0
  | .one _ => PUnit
  | .other κ _ => κ.out

private instance : Category.{0} AlmostSkelObj where
  Hom X Y := X.carrier → Y.carrier
  id _ x := x
  comp f g x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private lemma cardinal_mk_bool_ne_one : Cardinal.mk Bool ≠ 1 := by
  intro h
  rw [← Cardinal.mk_eq_one PUnit.{1}] at h
  rcases Cardinal.eq.mp h with ⟨e⟩
  cases e.injective (Subsingleton.elim (e false) (e true))

private noncomputable def almostSkelObjWithEquiv (α : Type 0) :
    Σ Z : AlmostSkelObj, Z.carrier ≃ α := by
  classical
  exact if h : Cardinal.mk α = 1 then
    ⟨.one 0, Classical.choice (Cardinal.eq.mp ((Cardinal.mk_eq_one PUnit.{1}).trans h.symm))⟩
  else
    ⟨.other (Cardinal.mk α) h, Cardinal.outMkEquiv⟩

private theorem almostSkelObjHasCoproducts : HasCoproducts.{0} AlmostSkelObj :=
  hasCoproducts_of_colimit_cofans
    (fun {J : Type 0} (f : J → AlmostSkelObj) ↦
      let p := almostSkelObjWithEquiv (Σ j : J, (f j).carrier)
      Cofan.mk p.1 (fun j x ↦ p.2.symm ⟨j, x⟩))
    (fun {J : Type 0} (f : J → AlmostSkelObj) ↦
      let p := almostSkelObjWithEquiv (Σ j : J, (f j).carrier)
      Cofan.IsColimit.mk _
        (fun s z ↦ (s.inj (p.2 z).1) (p.2 z).2)
        (fun s j ↦ funext fun x ↦ by
          change s.inj (p.2 (p.2.symm ⟨j, x⟩)).1 (p.2 (p.2.symm ⟨j, x⟩)).2 = s.inj j x
          rw [p.2.apply_symm_apply])
        (fun s m hm ↦ funext fun z ↦ by
          have hz := congrArg (fun φ : f (p.2 z).1 ⟶ s.pt ↦ φ (p.2 z).2) (hm (p.2 z).1)
          change m (p.2.symm ⟨(p.2 z).1, (p.2 z).2⟩) = (s.inj (p.2 z).1) (p.2 z).2 at hz
          rw [p.2.symm_apply_apply] at hz; exact hz))

private theorem almostSkelObjIsIdempotentComplete : IsIdempotentComplete AlmostSkelObj where
  idempotents_split X p hp := by
    let S := {x : X.carrier // p x = x}
    let q := almostSkelObjWithEquiv S
    refine ⟨q.1, (fun y ↦ (q.2 y).1),
      (fun x ↦ q.2.symm ⟨p x, congrArg (fun φ : X ⟶ X ↦ φ x) hp⟩), ?_, ?_⟩
    · refine funext fun y ↦ ?_
      have hsub : (⟨p (q.2 y).1, congrArg (fun φ : X ⟶ X ↦ φ (q.2 y).1) hp⟩ : S) = q.2 y :=
        Subtype.ext (q.2 y).2
      exact (congrArg q.2.symm hsub).trans (q.2.symm_apply_apply y)
    · exact funext fun x ↦ congrArg Subtype.val (q.2.apply_symm_apply _)

private lemma almostSkelObj_eq_other_of_iso {W : AlmostSkelObj} {κ : Cardinal.{0}} (hκ : κ ≠ 1)
    (e : W ≅ .other κ hκ) : W = .other κ hκ := by
  have he : W.carrier ≃ (AlmostSkelObj.other κ hκ).carrier :=
    ⟨e.hom, e.inv, congrFun e.hom_inv_id, congrFun e.inv_hom_id⟩
  have hcard : Cardinal.mk W.carrier = κ := (Cardinal.mk_congr he).trans (Cardinal.mk_out κ)
  cases W with
  | one i => exact False.elim (hκ ((Cardinal.mk_eq_one PUnit.{1}).symm.trans hcard).symm)
  | other κ' hκ' => have hkk : κ' = κ := (Cardinal.mk_out κ').symm.trans hcard; subst hkk; rfl

/-- Compiling Case-1 disproof of the un-repaired strict equality `K ∘ F^{M^s} = F^M` claimed at
`conclusion.tex:52-54` (`arXiv:2106.13489`), even assuming all small coproducts
`HasCoproducts.{0} C` and split idempotents `IsIdempotentComplete C`. -/
theorem not_exists_semifreeAlgebraReflector_free_eq :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasCoproducts.{0} C)
      (_ : IsIdempotentComplete C) (M : Monad C),
      ¬ ∃ K : (semifree M).Algebra ⥤ M.Algebra,
        Nonempty (K ⊣ algebraToSemifreeAlgebra M) ∧
          Nonempty (algebraToSemifreeAlgebra M ⊣ K) ∧
          (semifree M).free ⋙ K = M.free := by
  have : HasCoproducts.{0} AlmostSkelObj := almostSkelObjHasCoproducts
  let Z : AlmostSkelObj := .other (Cardinal.mk Bool) cardinal_mk_bool_ne_one
  let eZ : Z.carrier ≃ Bool := Cardinal.outMkEquiv
  let cZ : ∀ i : Fin 3, IsColimit (BinaryCofan.mk
      (show AlmostSkelObj.one i ⟶ Z from fun _ ↦ eZ.symm false)
      (show AlmostSkelObj.one i ⟶ Z from fun _ ↦ eZ.symm true)) := fun i ↦
    BinaryCofan.IsColimit.mk _
      (fun {T} (f g : AlmostSkelObj.one i ⟶ T) z ↦ if eZ z then g .unit else f .unit)
      (fun {T} f g ↦ funext fun ⟨⟩ ↦ by
        change (if eZ (eZ.symm false) then g .unit else f .unit) = f .unit
        rw [eZ.apply_symm_apply]; rfl)
      (fun {T} f g ↦ funext fun ⟨⟩ ↦ by
        change (if eZ (eZ.symm true) then g .unit else f .unit) = g .unit
        rw [eZ.apply_symm_apply]; rfl)
      (fun {T} f g m h1 h2 ↦ funext fun z ↦ by
        rcases hb : eZ z with _ | _
        · have hz : z = eZ.symm false := by rw [← hb, eZ.symm_apply_apply]
          subst hz; exact congrArg (fun φ : AlmostSkelObj.one i ⟶ T ↦ φ .unit) h1
        · have hz : z = eZ.symm true := by rw [← hb, eZ.symm_apply_apply]
          subst hz; exact congrArg (fun φ : AlmostSkelObj.one i ⟶ T ↦ φ .unit) h2)
  have hA : ∀ i : Fin 3, (AlmostSkelObj.one i ⨿ AlmostSkelObj.one i) = Z := fun i ↦
    almostSkelObj_eq_other_of_iso cardinal_mk_bool_ne_one
      ((coprodIsCoprod _ _).coconePointUniqueUpToIso (cZ i))
  refine ⟨AlmostSkelObj, inferInstance, almostSkelObjHasCoproducts,
    almostSkelObjIsIdempotentComplete, Monad.id AlmostSkelObj,
    not_exists_reflector_free_eq_of_triad AlmostSkelObj.one
      (fun _ _ h ↦ AlmostSkelObj.one.inj h) Z hA
      (fun _ ↦ ⟨fun _ _ ↦ funext fun _ ↦ rfl⟩) (fun _ _ _ ↦ .unit)
      (fun i ↦ eZ (((coprod.inr : AlmostSkelObj.one i ⟶
        AlmostSkelObj.one i ⨿ AlmostSkelObj.one i) ≫ eqToHom (hA i)) .unit))
      (fun _ _ hbij ↦ funext fun ⟨⟩ ↦ eZ.injective hbij)⟩

private inductive AlmostSkelFinObj : Type 0
  | one (i : Fin 3) : AlmostSkelFinObj
  | other (n : ℕ) (hn : n ≠ 1) : AlmostSkelFinObj

private def AlmostSkelFinObj.carrier : AlmostSkelFinObj → Type 0
  | .one _ => PUnit
  | .other n _ => Fin n

private def AlmostSkelFinObj.card : AlmostSkelFinObj → ℕ
  | .one _ => 1
  | .other n _ => n

private def AlmostSkelFinObj.carrierEquivFin : (X : AlmostSkelFinObj) → X.carrier ≃ Fin X.card
  | .one _ =>
      { toFun := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
        invFun := fun _ ↦ .unit
        left_inv := fun _ ↦ rfl
        right_inv := fun k ↦ Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp k.isLt)).symm }
  | .other _ _ => Equiv.refl _

private def finSumEquivFin (m n : ℕ) : Fin m ⊕ Fin n ≃ Fin (m + n) where
  toFun
    | .inl i => ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩
    | .inr j => ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩
  invFun k :=
    if h : k.1 < m then .inl ⟨k.1, h⟩
    else .inr ⟨k.1 - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) k.2⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.2]
    | inr j => simp [Nat.not_lt.mpr (Nat.le_add_right m j.1)]
  right_inv k := by
    by_cases h : k.1 < m
    · simp [h]
    · simp [h, Nat.add_sub_cancel' (Nat.not_lt.mp h)]

private instance : Category.{0} AlmostSkelFinObj where
  Hom X Y := X.carrier → Y.carrier
  id _ x := x
  comp f g x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private def almostSkelFinObjOfNat (n : ℕ) : Σ Z : AlmostSkelFinObj, Z.carrier ≃ Fin n :=
  if h : n = 1 then ⟨.one 0, h ▸ AlmostSkelFinObj.carrierEquivFin (.one 0)⟩
  else ⟨.other n h, Equiv.refl (Fin n)⟩

private instance {X Y : AlmostSkelFinObj} : HasColimit (pair X Y) :=
  let p := almostSkelFinObjOfNat (X.card + Y.card)
  let eSum : X.carrier ⊕ Y.carrier ≃ p.1.carrier :=
    ((Equiv.sumCongr X.carrierEquivFin Y.carrierEquivFin).trans
      (finSumEquivFin X.card Y.card)).trans p.2.symm
  ⟨⟨{ cocone := BinaryCofan.mk (show X ⟶ p.1 from fun x ↦ eSum (.inl x))
        (show Y ⟶ p.1 from fun y ↦ eSum (.inr y))
      isColimit := BinaryCofan.IsColimit.mk _
        (fun {T} (f : X ⟶ T) (g : Y ⟶ T) z ↦
          match eSum.symm z with | .inl x => f x | .inr y => g y)
        (fun {T} f g ↦ funext fun x ↦ by
          change (match eSum.symm (eSum (.inl x)) with | .inl a => f a | .inr b => g b) = f x
          rw [eSum.symm_apply_apply])
        (fun {T} f g ↦ funext fun y ↦ by
          change (match eSum.symm (eSum (.inr y)) with | .inl a => f a | .inr b => g b) = g y
          rw [eSum.symm_apply_apply])
        (fun {T} f g m h1 h2 ↦ funext fun z ↦ by
          cases hz : eSum.symm z with
          | inl x =>
              have hx : z = eSum (.inl x) := by rw [← hz, eSum.apply_symm_apply]
              subst hx; exact congrArg (fun φ : X ⟶ T ↦ φ x) h1
          | inr y =>
              have hy : z = eSum (.inr y) := by rw [← hz, eSum.apply_symm_apply]
              subst hy; exact congrArg (fun φ : Y ⟶ T ↦ φ y) h2) }⟩⟩

private instance : HasBinaryCoproducts AlmostSkelFinObj :=
  hasBinaryCoproducts_of_hasColimit_pair AlmostSkelFinObj

private theorem almostSkelFinObj_isIdempotentComplete :
    IsIdempotentComplete AlmostSkelFinObj where
  idempotents_split X p hp := by
    have hsplit : ∀ {n : ℕ} (e : X.carrier ≃ Fin n),
        ∃ (Y : AlmostSkelFinObj) (i : Y ⟶ X) (r : X ⟶ Y),
          i ≫ r = 𝟙 Y ∧ r ≫ i = p := by
      intro n e
      let S := {k : Fin n // e (p (e.symm k)) = k}
      let q := almostSkelFinObjOfNat (Fintype.card S)
      let eS : q.1.carrier ≃ S := q.2.trans (Fintype.equivFin S).symm
      refine ⟨q.1, (fun y ↦ e.symm (eS y).1),
        (fun x ↦ eS.symm ⟨e (p x), by
          rw [e.symm_apply_apply]
          exact congrArg (fun φ : X ⟶ X ↦ e (φ x)) hp⟩), ?_, ?_⟩
      · refine funext fun y ↦ ?_
        have hsub : (⟨e (p (e.symm (eS y).1)), by
            rw [e.symm_apply_apply]
            exact congrArg (fun φ : X ⟶ X ↦ e (φ (e.symm (eS y).1))) hp⟩ : S) = eS y :=
          Subtype.ext (eS y).2
        exact (congrArg eS.symm hsub).trans (eS.symm_apply_apply y)
      · refine funext fun x ↦ ?_
        change e.symm (eS (eS.symm ⟨e (p x), _⟩)).1 = p x
        rw [eS.apply_symm_apply]
        exact e.symm_apply_apply (p x)
    exact hsplit X.carrierEquivFin

private lemma almostSkelFinObj_eq_other_of_iso {W : AlmostSkelFinObj} {n : ℕ} (hn : n ≠ 1)
    (e : W ≅ .other n hn) : W = .other n hn := by
  have he : Fin W.card ≃ Fin n :=
    W.carrierEquivFin.symm.trans ⟨e.hom, e.inv, congrFun e.hom_inv_id, congrFun e.inv_hom_id⟩
  have hcard : W.card = n := Fin.equiv_iff_eq.mp ⟨he⟩
  cases W with
  | one i => exact False.elim (hn hcard.symm)
  | other m hm => have hmn : m = n := hcard; subst hmn; rfl

/-- Small-category (`C : Type 0`) Case-1 disproof of the un-repaired strict equality
`K ∘ F^{M^s} = F^M` claimed at `conclusion.tex:52-54` (`arXiv:2106.13489`) under
`[HasBinaryCoproducts C]` and `[IsIdempotentComplete C]`. -/
theorem not_exists_semifreeAlgebraReflector_free_eq_small :
    ∃ (C : Type 0) (_ : Category.{0} C) (_ : HasBinaryCoproducts C)
      (_ : IsIdempotentComplete C) (M : Monad C),
      ¬ ∃ K : (semifree M).Algebra ⥤ M.Algebra,
        Nonempty (K ⊣ algebraToSemifreeAlgebra M) ∧
          Nonempty (algebraToSemifreeAlgebra M ⊣ K) ∧
          (semifree M).free ⋙ K = M.free := by
  have h2 : (2 : ℕ) ≠ 1 := by decide
  let Z : AlmostSkelFinObj := .other 2 h2
  let eZ : (AlmostSkelFinObj.other 2 h2).carrier ≃ Bool :=
    { toFun := fun k ↦ if k.1 = 0 then false else true
      invFun := fun b ↦ if b then (1 : Fin 2) else (0 : Fin 2)
      left_inv := by
        rintro ⟨k, hk⟩
        match k with | 0 => rfl | 1 => rfl | _ + 2 => exact absurd hk (by omega)
      right_inv := fun b ↦ by cases b <;> rfl }
  let cZ : ∀ i : Fin 3, IsColimit (BinaryCofan.mk
      (show AlmostSkelFinObj.one i ⟶ Z from fun _ ↦ eZ.symm false)
      (show AlmostSkelFinObj.one i ⟶ Z from fun _ ↦ eZ.symm true)) := fun i ↦
    BinaryCofan.IsColimit.mk _
      (fun {T} (f g : AlmostSkelFinObj.one i ⟶ T) z ↦ if eZ z then g .unit else f .unit)
      (fun {T} f g ↦ funext fun ⟨⟩ ↦ by
        change (if eZ (eZ.symm false) then g .unit else f .unit) = f .unit
        rw [eZ.apply_symm_apply]; rfl)
      (fun {T} f g ↦ funext fun ⟨⟩ ↦ by
        change (if eZ (eZ.symm true) then g .unit else f .unit) = g .unit
        rw [eZ.apply_symm_apply]; rfl)
      (fun {T} f g m h1 h2 ↦ funext fun z ↦ by
        rcases hb : eZ z with _ | _
        · have hz : z = eZ.symm false := by rw [← hb, eZ.symm_apply_apply]
          subst hz; exact congrArg (fun φ : AlmostSkelFinObj.one i ⟶ T ↦ φ .unit) h1
        · have hz : z = eZ.symm true := by rw [← hb, eZ.symm_apply_apply]
          subst hz; exact congrArg (fun φ : AlmostSkelFinObj.one i ⟶ T ↦ φ .unit) h2)
  have hA : ∀ i : Fin 3, (AlmostSkelFinObj.one i ⨿ AlmostSkelFinObj.one i) = Z := fun i ↦
    almostSkelFinObj_eq_other_of_iso h2
      ((coprodIsCoprod _ _).coconePointUniqueUpToIso (cZ i))
  refine ⟨AlmostSkelFinObj, inferInstance, inferInstance,
    almostSkelFinObj_isIdempotentComplete, Monad.id AlmostSkelFinObj,
    not_exists_reflector_free_eq_of_triad AlmostSkelFinObj.one
      (fun _ _ h ↦ AlmostSkelFinObj.one.inj h) Z hA
      (fun _ ↦ ⟨fun _ _ ↦ funext fun _ ↦ rfl⟩) (fun _ _ _ ↦ .unit)
      (fun i ↦ eZ (((coprod.inr : AlmostSkelFinObj.one i ⟶
        AlmostSkelFinObj.one i ⨿ AlmostSkelFinObj.one i) ≫ eqToHom (hA i)) .unit))
      (fun _ _ hbij ↦ funext fun ⟨⟩ ↦ eZ.injective hbij)⟩

end StrictFreeEqualityCounterexamples

end Papers.arxiv_2106_13489

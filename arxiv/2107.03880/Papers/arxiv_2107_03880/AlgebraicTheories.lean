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

public import PaperLib.CategoryTheory.Monad.Endofunctor.AccessibleAlgebra
public import Papers.arxiv_2107_03880.InternalPresentability

/-!
# Relational Algebraic Signatures, `Σ`-Algebras, Terms, Partial Evaluation, and Varieties

We formalize `κ`-ary algebraic signatures over a Horn theory `H` with internally `κ`-presentable
operation arities, `S₀`-algebras, homomorphisms, subalgebras, the concrete equivalence over
`HornModel H` with algebras for `sigFunctor S₀ = ∐_σ [arity(σ), -]`, limit/colimit creation,
local `λ`-presentability, free `S₀`-algebras, `S₀`-terms, substitutions, subterms, partial term
evaluation with homomorphism and substitution lemmas, and relational algebraic theories/varieties.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `AlgSignature`, `AlgSignature.ofPres`, `AlgSigma`, `AlgHom`, `AlgSigma.forget`,
  `isIso_algSigma_iff`, `AlgHom.IsSubalgebra`, `AlgSigma.inducedSubalgebra`,
  `AlgSigma.inducedSubalgebraHom`, `AlgSigma.isSubalgebra_inducedSubalgebraHom`.
- `sigFunctor`, `isCardinalAccessible_sigFunctor`, `isEnrichedFunctor_sigFunctor`,
  `algSigmaEquivEndofunctorAlgebra`, `algSigmaEquivEndofunctorAlgebra_forget`,
  `instCreatesLimitsOfSizeAlgSigmaForget`, `instHasLimitsOfSizeAlgSigma`, `AlgSigma.piAlg`,
  `AlgSigma.isLimitPiAlgCone`, `instCreatesCardinalFilteredColimitsAlgSigmaForget`,
  `instHasCardinalFilteredColimitsAlgSigma`, `instIsCardinalAccessibleAlgSigmaForget`,
  `instCreatesColimitOfIsSplitPairAlgSigmaForget`, `isCardinalLocallyPresentable_algSigma`,
  `AlgSigma.free`, `AlgSigma.freeAdj`, `instHasColimitsOfSizeAlgSigma`.
- `Term`, `Term.subst`, `genericOpTerm`, `Term.subterms`, `Term.tupleSubterms`, `Eval`,
  `Eval.unique`, `EvalDefined`, `evalVal`, `Eval.map_hom`, `EvalDefined.of_isSubalgebra`,
  `Eval.of_mem_subterms_subst`, `eval_subst_iff`, `evalDefined_subst_iff`, `evalVal_subst`,
  `models_subst_iff`, `mem_edges_evalVal_subst_iff`.
- `SigmaRelation`, `AlgSigma.SatisfiesJudgment`, `AlgSigma.Satisfies`, `RelAlgTheory`,
  `RelAlgTheory.IsModel`, `Variety`, `Variety.incl`, `Variety.forget`.

## Source correspondence

Corresponds to `monad-presentations.tex` (`arXiv:2107.03880v1`),
Section 4 (`sec:algebras`), Section 5 (`N:operation`), Appendix C (`sec:app-algebras`), and
Appendix D (`L:substitution`, `L:subs`, `C:subs`):
- `AlgSignature`, `AlgSigma`, `AlgHom`, `AlgHom.IsSubalgebra`, `AlgSigma.inducedSubalgebra` ↔
  Definition 4.1 (`1249–1284`).
- `sigFunctor`, `algSigmaEquivEndofunctorAlgebra`, `AlgSigma.piAlg`, `AlgSigma.freeAdj`,
  `isCardinalLocallyPresentable_algSigma` ↔ Definition 4.2 (`1290–1297`), `P:algebra-iso`
  (`2783–2849`), and `rem:alg-sigma-props` items 1–4 (`1304–1352`).
- `Term`, `Term.subst`, `Term.subterms`, `genericOpTerm`, `Eval`, `EvalDefined`, `evalVal` ↔
  `def:subst` (`1371–1399`), `N:operation` (`1849–1854`), and `D:evaluation` (`1405–1425`).
- `Eval.map_hom`, `EvalDefined.of_isSubalgebra`, `Eval.of_mem_subterms_subst`,
  `evalDefined_subst_iff`, `evalVal_subst`, `models_subst_iff` ↔ `L:homomorphism` (`2870–2946`),
  `L:substitution` (`3894–3930`), `L:subs` (`3951–4015`), and `C:subs` (`4017–4025`).
- `SigmaRelation`, `AlgSigma.Satisfies`, `RelAlgTheory`, `Variety` ↔ `D:relational-theory`
  (`1429–1452`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_03880

open CategoryTheory Limits MonoidalCategory MonoidalClosed

universe u v v'

/-! ### 1. Signatures, `Σ`-Algebras, Homomorphisms, and Subalgebras -/

/-- A `κ`-ary algebraic signature over `H` with internally `κ`-presentable operation arities. -/
structure AlgSignature {sig : RelSignature.{u}} {lam : Cardinal.{u}} (H : HornTheory sig lam)
    (κ : Cardinal.{u}) [Fact κ.IsRegular] : Type (u + 1) where
  /-- Type of operation symbols in the signature. -/
  Op : Type u
  /-- Arity object in `HornModel H` assigned to each operation symbol. -/
  arity : Op → HornModel H
  /-- Every operation arity is internally `κ`-presentable in `HornModel H`. -/
  isInternallyPresentable_arity : ∀ σ : Op, IsInternallyPresentable H κ (arity σ)

section AlgSigmaBasic
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  {κ : Cardinal.{u}} [Fact κ.IsRegular]

/-- Construct an `AlgSignature H κ` from arities indexed in `presSmallModel H κ`. -/
@[expose] noncomputable def AlgSignature.ofPres (Op : Type u)
    (arityIdx : Op → presSmallModel H κ) : AlgSignature H κ :=
  ⟨Op, fun σ ↦ (presInclusion H κ).obj (arityIdx σ),
    fun σ ↦ isInternallyPresentable_presInclusion_obj H κ (arityIdx σ)⟩
@[grind =] lemma AlgSignature.ofPres_arity (Op : Type u) (arityIdx : Op → presSmallModel H κ)
    (σ : Op) : (AlgSignature.ofPres (H := H) (κ := κ) Op arityIdx).arity σ =
      (presInclusion H κ).obj (arityIdx σ) := by rfl

/-- The internal hom functor `[S₀.arity σ, -]` of each operation symbol is `κ`-accessible. -/
instance AlgSignature.instIsCardinalAccessibleArity (S₀ : AlgSignature H κ) (σ : S₀.Op) :
    (hornInternalHom H (S₀.arity σ)).IsCardinalAccessible κ := S₀.isInternallyPresentable_arity σ

/-- An `S₀`-algebra `(A, (σ_A)_{σ ∈ S₀})` over `HornModel H`. -/
structure AlgSigma (S₀ : AlgSignature H κ) : Type (u + 1) where
  /-- Underlying `HornModel H` object of the algebra. -/
  carrier : HornModel H
  /-- Interpretation morphism `[S₀.arity σ, carrier] ⟶ carrier` for each `σ : S₀.Op`. -/
  interp : ∀ σ : S₀.Op, (hornInternalHom H (S₀.arity σ)).obj carrier ⟶ carrier

/-- Coercion from an `S₀`-algebra to its underlying `Type u` carrier. -/
instance AlgSigma.instCoeSort (S₀ : AlgSignature H κ) : CoeSort (AlgSigma S₀) (Type u) :=
  ⟨fun A ↦ A.carrier⟩

variable {S₀ : AlgSignature H κ}

/-- A homomorphism of `S₀`-algebras `A → B` commuting with all operation interpretations. -/
@[ext] structure AlgHom (A B : AlgSigma S₀) : Type u where
  /-- Underlying morphism `A.carrier ⟶ B.carrier` in `HornModel H`. -/
  hom : A.carrier ⟶ B.carrier
  /-- Naturality square `σ_A ≫ hom = [arity(σ), hom] ≫ σ_B` for every `σ : S₀.Op`. -/
  comm : ∀ σ : S₀.Op, A.interp σ ≫ hom = (hornInternalHom H (S₀.arity σ)).map hom ≫ B.interp σ

/-- `FunLike` instance coercing an `S₀`-algebra homomorphism to its underlying carrier map. -/
instance AlgHom.instFunLike {A B : AlgSigma S₀} : FunLike (AlgHom A B) A B where
  coe h := h.hom.hom
  coe_injective _ _ heq := by ext1; ext1; exact DFunLike.coe_injective heq
@[simp, grind =] lemma AlgHom.comm_apply {A B : AlgSigma S₀} (h : AlgHom A B) (σ : S₀.Op)
    (g : (S₀.arity σ).obj ⟶ A.carrier.obj) :
    h.hom.hom ((A.interp σ).hom g) = (B.interp σ).hom (g ≫ h.hom.hom) :=
  DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (h.comm σ)) g

/-- Category structure on `AlgSigma S₀` with `S₀`-algebra homomorphisms as morphisms. -/
instance AlgSigma.instCategory (S₀ : AlgSignature H κ) : Category.{u} (AlgSigma S₀) where
  Hom := AlgHom
  id A := ⟨𝟙 A.carrier, fun _ ↦ by
    rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun σ ↦ by
    rw [← Category.assoc, f.comm σ, Category.assoc, g.comm σ,
      CategoryTheory.Functor.map_comp_assoc]⟩

/-- `FunLike` instance on categorical morphisms `A ⟶ B` in `AlgSigma S₀`. -/
instance AlgSigma.instFunLikeHom {A B : AlgSigma S₀} : FunLike (A ⟶ B) A B := AlgHom.instFunLike
@[simp, grind =] lemma AlgSigma.id_hom (A : AlgSigma S₀) :
    (𝟙 A : A ⟶ A).hom = 𝟙 A.carrier := by rfl
@[simp, grind =, reassoc] lemma AlgSigma.comp_hom {A B C : AlgSigma S₀} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom := by rfl
@[simp, grind =] lemma AlgSigma.id_apply (A : AlgSigma S₀) (a : A) : (𝟙 A : A ⟶ A) a = a := by rfl
@[simp, grind =] lemma AlgSigma.comp_apply {A B C : AlgSigma S₀} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) := by rfl
@[simp, grind =] lemma AlgSigma.hom_apply_interp {A B : AlgSigma S₀} (h : A ⟶ B) (σ : S₀.Op)
    (g : (S₀.arity σ).obj ⟶ A.carrier.obj) :
    h ((A.interp σ).hom g) = (B.interp σ).hom (g ≫ h.hom.hom) := h.comm_apply σ g
@[ext] lemma AlgSigma.hom_ext {A B : AlgSigma S₀} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  AlgHom.ext h

/-- Underlying `HornModel H` forgetful functor `AlgSigma S₀ ⥤ HornModel H`. -/
@[expose] def AlgSigma.forget (S₀ : AlgSignature H κ) : AlgSigma S₀ ⥤ HornModel H where
  obj A := A.carrier
  map h := h.hom
@[grind =] lemma AlgSigma.forget_obj (A : AlgSigma S₀) :
    (AlgSigma.forget S₀).obj A = A.carrier := by rfl
@[simp, grind =] lemma AlgSigma.forget_map {A B : AlgSigma S₀} (h : A ⟶ B) :
    (AlgSigma.forget S₀).map h = h.hom := by rfl
/-- `AlgSigma.forget S₀` is faithful. -/
instance AlgSigma.instFaithfulForget (S₀ : AlgSignature H κ) : (AlgSigma.forget S₀).Faithful where
  map_injective h := AlgSigma.hom_ext h

/-- Construct an isomorphism in `AlgSigma S₀` from a commuting `HornModel H` isomorphism. -/
@[expose] def AlgSigma.isoMk {A B : AlgSigma S₀} (e : A.carrier ≅ B.carrier)
    (hcomm : ∀ σ : S₀.Op,
      A.interp σ ≫ e.hom = (hornInternalHom H (S₀.arity σ)).map e.hom ≫ B.interp σ) : A ≅ B where
  hom := ⟨e.hom, hcomm⟩
  inv := ⟨e.inv, fun σ ↦ by
    rw [← cancel_mono e.hom, Category.assoc, e.inv_hom_id, Category.comp_id,
      ← cancel_epi ((hornInternalHom H (S₀.arity σ)).map e.hom), ← Category.assoc,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp, e.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact (hcomm σ).symm⟩
  hom_inv_id := AlgSigma.hom_ext e.hom_inv_id
  inv_hom_id := AlgSigma.hom_ext e.inv_hom_id

/-- `h : A ⟶ B` in `AlgSigma S₀` is an isomorphism iff `h.hom` is an isomorphism. -/
theorem isIso_algSigma_iff {A B : AlgSigma S₀} (h : A ⟶ B) : IsIso h ↔ IsIso h.hom :=
  ⟨fun _ ↦ inferInstanceAs (IsIso ((AlgSigma.forget S₀).map h)),
    fun _ ↦ (AlgSigma.isoMk (asIso h.hom) h.comm).isIso_hom⟩
/-- `AlgSigma.forget S₀` reflects isomorphisms. -/
instance AlgSigma.instReflectsIsomorphismsForget (S₀ : AlgSignature H κ) :
    (AlgSigma.forget S₀).ReflectsIsomorphisms where
  reflects h _ := (isIso_algSigma_iff h).2 ‹_›

/-- `h : A ⟶ B` exhibits `A` as a subalgebra of `B` if `h.hom.hom` is an embedding in `RelStr`. -/
def AlgHom.IsSubalgebra {A B : AlgSigma S₀} (h : A ⟶ B) : Prop := h.hom.hom.IsEmbedding
lemma AlgHom.isSubalgebra_def {A B : AlgSigma S₀} (h : A ⟶ B) :
    h.IsSubalgebra ↔ h.hom.hom.IsEmbedding := by rfl
@[simp, grind =] theorem AlgHom.isSubalgebra_iff {A B : AlgSigma S₀} (h : A ⟶ B) :
    h.IsSubalgebra ↔ h.hom.hom.IsEmbedding := by rfl

/-- Subalgebra of `A : AlgSigma S₀` induced on an operation-closed subset `S : Set A`. -/
@[expose] def AlgSigma.inducedSubalgebra (A : AlgSigma S₀) (S : Set A)
    (hclosed : ∀ (σ : S₀.Op) (g : (S₀.arity σ).obj ⟶ A.carrier.obj),
      (∀ i, g i ∈ S) → (A.interp σ).hom g ∈ S) : AlgSigma S₀ where
  carrier := ⟨A.carrier.obj.induced S Subtype.val,
    A.carrier.property.induced Subtype.val_injective⟩
  interp σ := ObjectProperty.homMk
    { toFun := fun (g₀ : (S₀.arity σ).obj ⟶ A.carrier.obj.induced S Subtype.val) ↦
        ⟨(A.interp σ).hom (g₀ ≫ A.carrier.obj.inducedHom S Subtype.val),
          hclosed σ _ fun i ↦ (g₀ i).2⟩
      map_edges' := by
        rintro ⟨_, _⟩ he
        exact (((hornInternalHom H (S₀.arity σ)).map
          (ObjectProperty.homMk (A.carrier.obj.inducedHom S Subtype.val)) ≫
            A.interp σ).hom).map_edges he }

/-- Canonical embedding homomorphism `A.inducedSubalgebra S hclosed ⟶ A`. -/
@[expose] def AlgSigma.inducedSubalgebraHom (A : AlgSigma S₀) (S : Set A)
    (hclosed : ∀ (σ : S₀.Op) (g : (S₀.arity σ).obj ⟶ A.carrier.obj),
      (∀ i, g i ∈ S) → (A.interp σ).hom g ∈ S) : A.inducedSubalgebra S hclosed ⟶ A where
  hom := ObjectProperty.homMk (A.carrier.obj.inducedHom S Subtype.val)
  comm _ := by ext1; ext g₀; rfl
@[simp, grind =] lemma AlgSigma.inducedSubalgebraHom_apply (A : AlgSigma S₀) (S : Set A)
    (hclosed : ∀ (σ : S₀.Op) (g : (S₀.arity σ).obj ⟶ A.carrier.obj),
      (∀ i, g i ∈ S) → (A.interp σ).hom g ∈ S) (x : A.inducedSubalgebra S hclosed) :
    A.inducedSubalgebraHom S hclosed x = x.1 := by rfl

/-- The canonical inclusion `A.inducedSubalgebraHom S hclosed` is a subalgebra embedding. -/
theorem AlgSigma.isSubalgebra_inducedSubalgebraHom (A : AlgSigma S₀) (S : Set A)
    (hclosed : ∀ (σ : S₀.Op) (g : (S₀.arity σ).obj ⟶ A.carrier.obj),
      (∀ i, g i ∈ S) → (A.interp σ).hom g ∈ S) :
    (A.inducedSubalgebraHom S hclosed).IsSubalgebra :=
  RelHom.isEmbedding_inducedHom A.carrier.obj S Subtype.val_injective
alias isSubalgebra_inducedSubalgebraHom := AlgSigma.isSubalgebra_inducedSubalgebraHom

end AlgSigmaBasic

/-! ### 2. Signature Endofunctor `H_Σ`, Algebra Equivalence, and Categorical Properties -/

section SigFunctorAndProps
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  {κ : Cardinal.{u}} [Fact κ.IsRegular]

/-- The signature endofunctor `H_{S₀} = ∐_{σ : S₀.Op} [S₀.arity σ, -]` on `HornModel H`. -/
noncomputable def sigFunctor (S₀ : AlgSignature H κ) : HornModel H ⥤ HornModel H :=
  ∐ fun σ : S₀.Op ↦ hornInternalHom H (S₀.arity σ)
lemma sigFunctor_def (S₀ : AlgSignature H κ) :
    sigFunctor S₀ = ∐ fun σ : S₀.Op ↦ hornInternalHom H (S₀.arity σ) := by rfl

/-- Canonical coproduct injection `[S₀.arity σ, -] ⟶ sigFunctor S₀`. -/
noncomputable def sigFunctorInj (S₀ : AlgSignature H κ) (σ : S₀.Op) :
    hornInternalHom H (S₀.arity σ) ⟶ sigFunctor S₀ :=
  Sigma.ι (fun σ : S₀.Op ↦ hornInternalHom H (S₀.arity σ)) σ

/-- The signature endofunctor `sigFunctor S₀` is `κ`-accessible. -/
theorem isCardinalAccessible_sigFunctor (S₀ : AlgSignature H κ) :
    (sigFunctor S₀).IsCardinalAccessible κ :=
  PaperLib.CategoryTheory.Functor.isCardinalAccessible_sigma
    (fun σ : S₀.Op ↦ hornInternalHom H (S₀.arity σ)) κ
/-- `IsCardinalAccessible` instance on `sigFunctor S₀`. -/
instance instIsCardinalAccessibleSigFunctor (S₀ : AlgSignature H κ) :
    (sigFunctor S₀).IsCardinalAccessible κ := isCardinalAccessible_sigFunctor S₀

private noncomputable abbrev sigFunctorEvalCocone (S₀ : AlgSignature H κ) (X : HornModel H) :
    Cocone (Discrete.functor (fun σ : S₀.Op ↦ hornInternalHom H (S₀.arity σ)) ⋙
      (evaluation (HornModel H) (HornModel H)).obj X) :=
  ⟨(sigFunctor S₀).obj X, Discrete.natTrans fun ⟨σ⟩ ↦ (sigFunctorInj S₀ σ).app X⟩

private noncomputable def isColimitSigFunctorEval (S₀ : AlgSignature H κ) (X : HornModel H) :
    IsColimit (sigFunctorEvalCocone S₀ X) :=
  IsColimit.ofIsoColimit
    (isColimitOfPreserves ((evaluation (HornModel H) (HornModel H)).obj X)
      (colimit.isColimit (Discrete.functor fun σ : S₀.Op ↦ hornInternalHom H (S₀.arity σ))))
    (Cocone.ext (Iso.refl _) fun ⟨_⟩ ↦ Category.comp_id _)

private lemma isEnrichedFunctor_hornInternalHom (Z : HornModel H) :
    IsEnrichedFunctor (hornInternalHom H Z) := by
  rw [isEnrichedFunctor_iff]; rintro X Y ⟨rel, args⟩ he
  exact (mem_relInternalHom_edges_iff _ _ _).2 fun (g : Z.obj ⟶ X.obj) ↦
    (mem_relInternalHom_edges_iff _ _ _).2 fun z ↦
      (mem_relInternalHom_edges_iff X.obj Y.obj ⟨rel, args⟩).1 he (g z)

/-- The signature endofunctor `sigFunctor S₀` is an enriched functor on `HornModel H`. -/
theorem isEnrichedFunctor_sigFunctor (S₀ : AlgSignature H κ) :
    IsEnrichedFunctor (sigFunctor S₀) := by
  rw [isEnrichedFunctor_iff]; rintro X Y ⟨rel, args⟩ he
  refine (mem_relInternalHom_edges_iff _ _ _).2 fun q ↦ ?_
  obtain ⟨⟨σ⟩, g, rfl⟩ :=
    hornModel_jointly_surjective_of_isColimit H (isColimitSigFunctorEval S₀ X) q
  have hg := (mem_relInternalHom_edges_iff _ _ _).1
    ((isEnrichedFunctor_iff _).1 (isEnrichedFunctor_hornInternalHom (S₀.arity σ)) X Y he) g
  let f_i (i : Fin (sig.arity rel)) : X ⟶ Y := ObjectProperty.homMk (args i)
  have hnat (i : Fin (sig.arity rel)) :
      ((sigFunctor S₀).map (f_i i)).hom (((sigFunctorInj S₀ σ).app X).hom g) =
      ((sigFunctorInj S₀ σ).app Y).hom (((hornInternalHom H (S₀.arity σ)).map (f_i i)).hom g) :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom
      ((sigFunctorInj S₀ σ).naturality (f_i i))).symm g
  let eL : RelEdge sig ((sigFunctor S₀).obj Y) :=
    ⟨rel, fun i ↦ ((sigFunctor S₀).map (f_i i)).hom (((sigFunctorInj S₀ σ).app X).hom g)⟩
  let eR : RelEdge sig ((hornInternalHom H (S₀.arity σ)).obj Y) :=
    ⟨rel, fun i ↦ ((hornInternalHom H (S₀.arity σ)).map (f_i i)).hom g⟩
  have hmap : eL = eR.map ((sigFunctorInj S₀ σ).app Y).hom := RelEdge.mk_eq_mk_iff.2 (funext hnat)
  change eL ∈ ((sigFunctor S₀).obj Y).obj.edges
  rw [hmap]; exact ((sigFunctorInj S₀ σ).app Y).hom.map_edges hg

private noncomputable abbrev sigFunctorCoconeOfInterp (S₀ : AlgSignature H κ) (X : HornModel H)
    (f : ∀ σ : S₀.Op, (hornInternalHom H (S₀.arity σ)).obj X ⟶ X) :
    Cocone (Discrete.functor (fun σ : S₀.Op ↦ hornInternalHom H (S₀.arity σ)) ⋙
      (evaluation (HornModel H) (HornModel H)).obj X) := ⟨X, Discrete.natTrans fun ⟨σ⟩ ↦ f σ⟩

/-- Equivalence `AlgSigma S₀ ≌ Endofunctor.Algebra (sigFunctor S₀)` over `HornModel H`. -/
noncomputable def algSigmaEquivEndofunctorAlgebra (S₀ : AlgSignature H κ) :
    AlgSigma S₀ ≌ Endofunctor.Algebra (sigFunctor S₀) where
  functor :=
    { obj A := ⟨A.carrier, (isColimitSigFunctorEval S₀ A.carrier).desc
        (sigFunctorCoconeOfInterp S₀ A.carrier A.interp)⟩
      map {A B} h :=
        { f := h.hom
          h := (isColimitSigFunctorEval S₀ A.carrier).hom_ext fun ⟨σ⟩ ↦ by
            let hcA := isColimitSigFunctorEval S₀ A.carrier
            let hcB := isColimitSigFunctorEval S₀ B.carrier
            let cA := sigFunctorCoconeOfInterp S₀ A.carrier A.interp
            let cB := sigFunctorCoconeOfInterp S₀ B.carrier B.interp
            have hfacA : (sigFunctorInj S₀ σ).app A.carrier ≫ hcA.desc cA = A.interp σ :=
              hcA.fac cA ⟨σ⟩
            have hfacB : (sigFunctorInj S₀ σ).app B.carrier ≫ hcB.desc cB = B.interp σ :=
              hcB.fac cB ⟨σ⟩
            change (sigFunctorInj S₀ σ).app A.carrier ≫ (sigFunctor S₀).map h.hom ≫ hcB.desc cB =
              (sigFunctorInj S₀ σ).app A.carrier ≫ hcA.desc cA ≫ h.hom
            rw [← (sigFunctorInj S₀ σ).naturality_assoc h.hom, hfacB, ← Category.assoc, hfacA,
              h.comm σ] }
      map_id _ := Endofunctor.Algebra.Hom.ext rfl
      map_comp _ _ := Endofunctor.Algebra.Hom.ext rfl }
  inverse :=
    { obj B := ⟨B.a, fun σ ↦ (sigFunctorInj S₀ σ).app B.a ≫ B.str⟩
      map {_ B₂} φ := ⟨φ.f, fun σ ↦ by
        dsimp; rw [Category.assoc, ← φ.h, ← (sigFunctorInj S₀ σ).naturality_assoc φ.f B₂.str]⟩
      map_id _ := AlgSigma.hom_ext rfl
      map_comp _ _ := AlgSigma.hom_ext rfl }
  unitIso := NatIso.ofComponents
    (fun A ↦ AlgSigma.isoMk (Iso.refl A.carrier) fun σ ↦ by
      dsimp; rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
      exact ((isColimitSigFunctorEval S₀ A.carrier).fac
        (sigFunctorCoconeOfInterp S₀ A.carrier A.interp) ⟨σ⟩).symm)
    (fun h ↦ AlgSigma.hom_ext ((Category.comp_id h.hom).trans (Category.id_comp h.hom).symm))
  counitIso := NatIso.ofComponents
    (fun B ↦ Endofunctor.Algebra.isoMk (Iso.refl B.a) <|
      (isColimitSigFunctorEval S₀ B.a).hom_ext fun ⟨σ⟩ ↦ by
        let cB := sigFunctorCoconeOfInterp S₀ B.a fun σ ↦ (sigFunctorInj S₀ σ).app B.a ≫ B.str
        change (sigFunctorInj S₀ σ).app B.a ≫ (sigFunctor S₀).map (𝟙 B.a) ≫ B.str =
          (sigFunctorInj S₀ σ).app B.a ≫ (isColimitSigFunctorEval S₀ B.a).desc cB ≫ 𝟙 B.a
        rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        exact ((isColimitSigFunctorEval S₀ B.a).fac cB ⟨σ⟩).symm)
    (fun φ ↦ Endofunctor.Algebra.Hom.ext
      ((Category.comp_id φ.f).trans (Category.id_comp φ.f).symm))
  functor_unitIso_comp A := Endofunctor.Algebra.Hom.ext (Category.id_comp (𝟙 A.carrier))

/-- `algSigmaEquivEndofunctorAlgebra S₀` commutes strictly with the forgetful functors. -/
@[simp, grind =] theorem algSigmaEquivEndofunctorAlgebra_forget (S₀ : AlgSignature H κ) :
    (algSigmaEquivEndofunctorAlgebra S₀).functor ⋙
      Endofunctor.Algebra.forget (sigFunctor S₀) = AlgSigma.forget S₀ := by rfl
/-- `(algSigmaEquivEndofunctorAlgebra S₀).inverse` commutes strictly with `forget`. -/
@[simp, grind =] theorem algSigmaEquivEndofunctorAlgebra_inverse_forget (S₀ : AlgSignature H κ) :
    (algSigmaEquivEndofunctorAlgebra S₀).inverse ⋙ AlgSigma.forget S₀ =
      Endofunctor.Algebra.forget (sigFunctor S₀) := by rfl

/-- The forward functor of any equivalence creates limits of any diagram `K`. -/
@[instance_reducible] noncomputable def Equivalence.createsLimitFunctor {C D : Type (u + 1)}
    [Category.{u} C] [Category.{u} D] (e : C ≌ D) {J : Type v'} [Category.{v} J] (K : J ⥤ C) :
    CreatesLimit K e.functor :=
  createsLimitOfReflectsIso fun c hc ↦
    let coneC : Cone K := ⟨e.inverse.obj c.pt,
      ⟨fun j ↦ e.functor.preimage ((e.counitIso.app c.pt).hom ≫ c.π.app j),
        fun _ _ u ↦ e.functor.map_injective (by simpa using (c.w u).symm)⟩⟩
    have hi : e.functor.mapCone coneC ≅ c :=
      Cone.ext (e.counitIso.app c.pt) fun _ ↦ by simp [coneC]
    ⟨⟨coneC, hi⟩, isLimitOfReflects e.functor (IsLimit.ofIsoLimit hc hi.symm)⟩
/-- The forward functor of any equivalence creates colimits of any diagram `K`. -/
@[instance_reducible] noncomputable def Equivalence.createsColimitFunctor {C D : Type (u + 1)}
    [Category.{u} C] [Category.{u} D] (e : C ≌ D) {J : Type v'} [Category.{v} J] (K : J ⥤ C) :
    CreatesColimit K e.functor :=
  createsColimitOfReflectsIso fun c hc ↦
    let coconeC : Cocone K := ⟨e.inverse.obj c.pt,
      ⟨fun j ↦ e.functor.preimage (c.ι.app j ≫ (e.counitIso.app c.pt).inv), fun _ _ u ↦
        e.functor.map_injective (by
          simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.map_comp,
            CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.const_obj_obj,
            CategoryTheory.Functor.const_obj_map, Category.comp_id]
          rw [← Category.assoc]; exact congrArg (· ≫ (e.counitIso.app c.pt).inv) (c.w u))⟩⟩
    have hi : e.functor.mapCocone coconeC ≅ c :=
      Cocone.ext (e.counitIso.app c.pt) fun _ ↦ by simp [coconeC]
    ⟨⟨coconeC, hi⟩, isColimitOfReflects e.functor (IsColimit.ofIsoColimit hc hi.symm)⟩

/-- `AlgSigma.forget S₀` creates limits of every diagram shape `J`. -/
noncomputable instance instCreatesLimitsOfShapeAlgSigmaForget (S₀ : AlgSignature H κ)
    (J : Type v') [Category.{v} J] : CreatesLimitsOfShape J (AlgSigma.forget S₀) where
  CreatesLimit {K} :=
    let _ := Equivalence.createsLimitFunctor (algSigmaEquivEndofunctorAlgebra S₀) K
    createsLimitOfNatIso (eqToIso (algSigmaEquivEndofunctorAlgebra_forget S₀))
/-- `AlgSigma.forget S₀` creates all limits of size `{v, v'}`. -/
noncomputable instance instCreatesLimitsOfSizeAlgSigmaForget (S₀ : AlgSignature H κ) :
    CreatesLimitsOfSize.{v, v'} (AlgSigma.forget S₀) where
/-- `AlgSigma S₀` has limits of any shape `J` for which `HornModel H` has `J`-limits. -/
instance instHasLimitsOfShapeAlgSigma (S₀ : AlgSignature H κ) (J : Type v') [Category.{v} J]
    [HasLimitsOfShape J (HornModel H)] : HasLimitsOfShape J (AlgSigma S₀) :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (AlgSigma.forget S₀)
/-- `AlgSigma S₀` is `{u, u}`-complete. -/
instance instHasLimitsOfSizeAlgSigma (S₀ : AlgSignature H κ) :
    HasLimitsOfSize.{u, u} (AlgSigma S₀) :=
  hasLimits_of_hasLimits_createsLimits (AlgSigma.forget S₀)
/-- Relation-reflection characterization of edges in `{u, u}`-limit cones in `AlgSigma S₀`. -/
theorem AlgSigma.mem_isLimit_edges_iff {S₀ : AlgSignature H κ} {J : Type u} [Category.{u} J]
    {D : J ⥤ AlgSigma S₀} {c : Cone D} (hc : IsLimit c) (e : RelEdge sig c.pt) :
    e ∈ c.pt.carrier.obj.edges ↔ ∀ j : J, e.map (c.π.app j) ∈ (D.obj j).carrier.obj.edges :=
  RelStr.mem_isLimit_edges_iff
    (isLimitOfPreserves (HornModel.incl H) (isLimitOfPreserves (AlgSigma.forget S₀) hc)) e

/-- Explicit `I`-indexed product model in `HornModel H` on carrier `∀ i : I, fam i`. -/
@[expose] def AlgSigma.piCarrier {S₀ : AlgSignature H κ} {I : Type u} (fam : I → AlgSigma S₀) :
    HornModel H where
  obj := ⟨∀ i : I, fam i, {e | ∀ i : I, e.map (fun x ↦ x i) ∈ (fam i).carrier.obj.edges}⟩
  property := by
    rintro ⟨prem, hlt, c | ⟨u, v⟩⟩ hφ κ₀ hprem
    · intro i; change (c.map κ₀).map (fun x : ∀ j, fam j ↦ x i) ∈ (fam i).carrier.obj.edges
      rw [RelEdge.map_comp]
      refine (fam i).carrier.property _ hφ (fun w ↦ κ₀ w i) fun e he ↦ ?_
      have hi : (e.map κ₀).map (fun x : ∀ j, fam j ↦ x i) ∈ _ := hprem e he i
      rwa [RelEdge.map_comp] at hi
    · refine funext fun i ↦ (fam i).carrier.property _ hφ (fun w ↦ κ₀ w i) fun e he ↦ ?_
      have hi : (e.map κ₀).map (fun x : ∀ j, fam j ↦ x i) ∈ _ := hprem e he i
      rwa [RelEdge.map_comp] at hi

/-- `i`-th relational projection `(AlgSigma.piCarrier fam).obj ⟶ (fam i).carrier.obj`. -/
@[expose] def AlgSigma.piCarrierProj {S₀ : AlgSignature H κ} {I : Type u}
    (fam : I → AlgSigma S₀) (i : I) : (AlgSigma.piCarrier fam).obj ⟶ (fam i).carrier.obj :=
  ⟨fun (x : ∀ j, fam j) ↦ x i, fun _ he ↦ he i⟩
/-- Explicit `I`-indexed product `S₀`-algebra `∏ᵢ fam i` on carrier `∀ i : I, fam i`. -/
@[expose] def AlgSigma.piAlg {S₀ : AlgSignature H κ} {I : Type u} (fam : I → AlgSigma S₀) :
    AlgSigma S₀ where
  carrier := AlgSigma.piCarrier fam
  interp σ := ObjectProperty.homMk
    { toFun := fun (g : (S₀.arity σ).obj ⟶ (AlgSigma.piCarrier fam).obj) i ↦
        ((fam i).interp σ).hom (g ≫ AlgSigma.piCarrierProj fam i)
      map_edges' := fun ⟨_, _⟩ he i ↦ (((hornInternalHom H (S₀.arity σ)).map
        (ObjectProperty.homMk (AlgSigma.piCarrierProj fam i)) ≫
          (fam i).interp σ).hom).map_edges he }
@[simp, grind =] lemma AlgSigma.mem_piAlg_edges_iff {S₀ : AlgSignature H κ} {I : Type u}
    (fam : I → AlgSigma S₀) (e : RelEdge sig (AlgSigma.piAlg fam)) :
    e ∈ (AlgSigma.piAlg fam).carrier.obj.edges ↔
      ∀ i : I, e.map (fun (x : ∀ j, fam j) ↦ x i) ∈ (fam i).carrier.obj.edges := by rfl
/-- `i`-th projection homomorphism `AlgSigma.piAlg fam ⟶ fam i`. -/
@[expose] def AlgSigma.piProj {S₀ : AlgSignature H κ} {I : Type u} (fam : I → AlgSigma S₀)
    (i : I) : AlgSigma.piAlg fam ⟶ fam i :=
  ⟨ObjectProperty.homMk (AlgSigma.piCarrierProj fam i), fun _ ↦ by ext1; ext g; rfl⟩
@[simp, grind =] lemma AlgSigma.piProj_apply {S₀ : AlgSignature H κ} {I : Type u}
    (fam : I → AlgSigma S₀) (i : I) (x : ∀ j, fam j) : AlgSigma.piProj fam i x = x i := by rfl
@[simp, grind =] lemma AlgSigma.piAlg_interp_apply {S₀ : AlgSignature H κ} {I : Type u}
    (fam : I → AlgSigma S₀) (σ : S₀.Op)
    (g : (S₀.arity σ).obj ⟶ (AlgSigma.piAlg fam).carrier.obj) (i : I) :
    ((AlgSigma.piAlg fam).interp σ).hom g i =
      ((fam i).interp σ).hom (g ≫ (AlgSigma.piProj fam i).hom.hom) := by rfl
/-- Product fan exhibiting `AlgSigma.piAlg fam` with projections `AlgSigma.piProj fam`. -/
@[expose] noncomputable def AlgSigma.piCone {S₀ : AlgSignature H κ} {I : Type u}
    (fam : I → AlgSigma S₀) : Fan fam := Fan.mk (AlgSigma.piAlg fam) (AlgSigma.piProj fam)
/-- `AlgSigma.piCone fam` is a limit cone in `AlgSigma S₀`. -/
noncomputable def AlgSigma.isLimitPiAlgCone {S₀ : AlgSignature H κ} {I : Type u}
    (fam : I → AlgSigma S₀) : IsLimit (AlgSigma.piCone fam) :=
  Fan.IsLimit.mk (AlgSigma.piCone fam)
    (fun s ↦ ⟨ObjectProperty.homMk
        (⟨fun w i ↦ s.proj i w, fun _ he i ↦ (s.proj i).hom.hom.map_edges he⟩ :
          s.pt.carrier.obj ⟶ (AlgSigma.piAlg fam).carrier.obj),
      fun σ ↦ by ext1; ext g; funext i; exact (s.proj i).comm_apply σ g⟩)
    (fun _ _ ↦ AlgSigma.hom_ext (by ext1; ext w; rfl))
    (fun s m hm ↦ AlgSigma.hom_ext (by
      ext1; ext w; funext i; exact DFunLike.congr_fun (congrArg (fun k ↦ k.hom.hom) (hm i)) w))

/-- `AlgSigma.forget S₀` creates `κ`-filtered colimits. -/
noncomputable instance instCreatesCardinalFilteredColimitsAlgSigmaForget (S₀ : AlgSignature H κ)
    (J : Type u) [SmallCategory J] [IsCardinalFiltered J κ] :
    CreatesColimitsOfShape J (AlgSigma.forget S₀) where
  CreatesColimit {K} :=
    have _ := (sigFunctor S₀).preservesColimitsOfShape_of_isCardinalAccessible κ J
    let _ := Equivalence.createsColimitFunctor (algSigmaEquivEndofunctorAlgebra S₀) K
    createsColimitOfNatIso (eqToIso (algSigmaEquivEndofunctorAlgebra_forget S₀))
/-- `AlgSigma S₀` admits all `κ`-filtered colimits. -/
instance instHasCardinalFilteredColimitsAlgSigma (S₀ : AlgSignature H κ) :
    HasCardinalFilteredColimits.{u} (AlgSigma S₀) κ where
  hasColimitsOfShape' _ _ _ :=
    hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (AlgSigma.forget S₀)
/-- `AlgSigma.forget S₀` is `κ`-accessible. -/
instance instIsCardinalAccessibleAlgSigmaForget (S₀ : AlgSignature H κ) :
    (AlgSigma.forget S₀).IsCardinalAccessible κ where
  preservesColimitOfShape _ _ _ :=
    preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape (AlgSigma.forget S₀)
/-- Transport `(AlgSigma.forget S₀).IsSplitPair` across `algSigmaEquivEndofunctorAlgebra S₀`. -/
theorem isSplitPair_algSigmaEquiv {S₀ : AlgSignature H κ} {A B : AlgSigma S₀} (f g : A ⟶ B)
    [(AlgSigma.forget S₀).IsSplitPair f g] :
    (Endofunctor.Algebra.forget (sigFunctor S₀)).IsSplitPair
      ((parallelPair f g ⋙ (algSigmaEquivEndofunctorAlgebra S₀).functor).map .left)
      ((parallelPair f g ⋙ (algSigmaEquivEndofunctorAlgebra S₀).functor).map .right) := ‹_›
/-- `AlgSigma.forget S₀` creates coequalizers of `(AlgSigma.forget S₀)`-split parallel pairs. -/
noncomputable instance instCreatesColimitOfIsSplitPairAlgSigmaForget (S₀ : AlgSignature H κ) :
    Monad.CreatesColimitOfIsSplitPair (AlgSigma.forget S₀) where
  out f g _ :=
    let e := algSigmaEquivEndofunctorAlgebra S₀
    let G := Endofunctor.Algebra.forget (sigFunctor S₀)
    have _ := isSplitPair_algSigmaEquiv f g
    let _ := createsColimitOfIsoDiagram G
      (diagramIsoParallelPair (parallelPair f g ⋙ e.functor)).symm
    let _ := Equivalence.createsColimitFunctor e (parallelPair f g)
    createsColimitOfNatIso (eqToIso (algSigmaEquivEndofunctorAlgebra_forget S₀))
/-- When `lam` is regular and `κ ≤ lam`, `AlgSigma S₀` is locally `lam`-presentable. -/
theorem isCardinalLocallyPresentable_algSigma [Fact lam.IsRegular] (S₀ : AlgSignature H κ)
    (hκ : κ ≤ lam) : IsCardinalLocallyPresentable (AlgSigma S₀) lam :=
  have _ :=
    PaperLib.CategoryTheory.Endofunctor.Algebra.isCardinalLocallyPresentable_of_le
      (sigFunctor S₀) hκ
  (algSigmaEquivEndofunctorAlgebra S₀).symm.isCardinalLocallyPresentable lam
/-- For a `lam`-ary signature `S₀ : AlgSignature H lam`, `AlgSigma S₀` is locally presentable. -/
instance instIsCardinalLocallyPresentableAlgSigma [Fact lam.IsRegular] (S₀ : AlgSignature H lam) :
    IsCardinalLocallyPresentable (AlgSigma S₀) lam :=
  isCardinalLocallyPresentable_algSigma S₀ le_rfl
/-- Free `S₀`-algebra functor `F_{S₀} : HornModel H ⥤ AlgSigma S₀`. -/
noncomputable def AlgSigma.free (S₀ : AlgSignature H κ) : HornModel H ⥤ AlgSigma S₀ :=
  let _ (X : HornModel H) :
      HasInitial (Endofunctor.Algebra (Endofunctor.freeAlgEndofunctor (sigFunctor S₀) X)) :=
    Endofunctor.hasInitial_algebra_of_isCardinalAccessible
      (Endofunctor.freeAlgEndofunctor (sigFunctor S₀) X) κ
  Endofunctor.freeAlgFunctor (sigFunctor S₀) ⋙ (algSigmaEquivEndofunctorAlgebra S₀).inverse
/-- Free–forgetful adjunction `AlgSigma.free S₀ ⊣ AlgSigma.forget S₀`. -/
noncomputable def AlgSigma.freeAdj (S₀ : AlgSignature H κ) :
    AlgSigma.free S₀ ⊣ AlgSigma.forget S₀ :=
  let _ (X : HornModel H) :
      HasInitial (Endofunctor.Algebra (Endofunctor.freeAlgEndofunctor (sigFunctor S₀) X)) :=
    Endofunctor.hasInitial_algebra_of_isCardinalAccessible
      (Endofunctor.freeAlgEndofunctor (sigFunctor S₀) X) κ
  ((Endofunctor.freeAlgAdjunction (sigFunctor S₀)).comp
    (algSigmaEquivEndofunctorAlgebra S₀).symm.toAdjunction).ofNatIsoRight
    (eqToIso (algSigmaEquivEndofunctorAlgebra_forget S₀))
/-- `AlgSigma.forget S₀` is a right adjoint. -/
instance AlgSigma.instIsRightAdjointForget (S₀ : AlgSignature H κ) :
    (AlgSigma.forget S₀).IsRightAdjoint := (AlgSigma.freeAdj S₀).isRightAdjoint
/-- `AlgSigma S₀` is `{u, u}`-cocomplete. -/
instance instHasColimitsOfSizeAlgSigma (S₀ : AlgSignature H κ) :
    HasColimitsOfSize.{u, u} (AlgSigma S₀) :=
  have _ :=
    PaperLib.CategoryTheory.Endofunctor.Algebra.hasColimitsOfSize_of_isCardinalAccessible
      (sigFunctor S₀) κ
  let e := algSigmaEquivEndofunctorAlgebra S₀
  let _ : Reflective e.functor := { L := e.inverse, adj := e.symm.toAdjunction }
  hasColimits_of_reflective e.functor

end SigFunctorAndProps

/-! ### 3. `Σ`-Terms, Substitution, Subterms, and Partial Evaluation -/

/-- Inductive type `T_{S₀}(V)` of `S₀`-terms over a variable type `V : Type u`. -/
inductive Term {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
    {κ : Cardinal.{u}} [Fact κ.IsRegular] (S₀ : AlgSignature H κ) (V : Type u) : Type u
  /-- Variable term `x : V`. -/
  | var : V → Term S₀ V
  /-- Operation application term `σ(f)` for `σ : S₀.Op` and `f : S₀.arity σ → Term S₀ V`. -/
  | op : (σ : S₀.Op) → (S₀.arity σ → Term S₀ V) → Term S₀ V

section TermsAndEval
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  {κ : Cardinal.{u}} [Fact κ.IsRegular] {S₀ : AlgSignature H κ}

namespace Term

/-- Simultaneous substitution `t.subst τ` extending `τ : V → Term S₀ W` to `Term S₀ V`. -/
def subst {V W : Type u} (τ : V → Term S₀ W) : Term S₀ V → Term S₀ W
  | .var x => τ x
  | .op σ f => .op σ fun i ↦ (f i).subst τ
@[simp, grind =] lemma subst_var {V W : Type u} (τ : V → Term S₀ W) (x : V) :
    (Term.var x : Term S₀ V).subst τ = τ x := by rfl
@[simp, grind =] lemma subst_op {V W : Type u} (τ : V → Term S₀ W) (σ : S₀.Op)
    (f : S₀.arity σ → Term S₀ V) : (Term.op σ f).subst τ = .op σ fun i ↦ (f i).subst τ := by rfl
@[simp, grind =] theorem subst_id {V : Type u} (t : Term S₀ V) : t.subst Term.var = t := by
  induction t with | var _ => rfl | op _ _ ih => simp [ih]
theorem subst_comp {U V W : Type u} (τ₁ : U → Term S₀ V) (τ₂ : V → Term S₀ W) (t : Term S₀ U) :
    (t.subst τ₁).subst τ₂ = t.subst fun x ↦ (τ₁ x).subst τ₂ := by
  induction t with | var _ => rfl | op _ _ ih => simp [ih]

/-- Set of syntactic subterms of `t : Term S₀ V` (including `t` itself). -/
def subterms {V : Type u} : Term S₀ V → Set (Term S₀ V)
  | .var x => {.var x}
  | .op σ f => {.op σ f} ∪ ⋃ i, (f i).subterms
@[simp, grind =] lemma subterms_var {V : Type u} (x : V) :
    (Term.var x : Term S₀ V).subterms = {.var x} := by rfl
@[simp, grind =] lemma subterms_op {V : Type u} (σ : S₀.Op) (f : S₀.arity σ → Term S₀ V) :
    (Term.op σ f).subterms = {.op σ f} ∪ ⋃ i, (f i).subterms := by rfl
@[simp] theorem mem_subterms_self {V : Type u} (t : Term S₀ V) : t ∈ t.subterms := by
  cases t <;> simp
lemma mem_subterms_op_arg {V : Type u} (σ : S₀.Op) (f : S₀.arity σ → Term S₀ V)
    (i : S₀.arity σ) : f i ∈ (Term.op σ f).subterms :=
  Or.inr (Set.mem_iUnion.2 ⟨i, mem_subterms_self (f i)⟩)

/-- Transitivity of the subterm relation `u ∈ s.subterms → s ∈ t.subterms → u ∈ t.subterms`. -/
theorem subterms_trans {V : Type u} {u₀ s t : Term S₀ V} (hu : u₀ ∈ s.subterms)
    (hs : s ∈ t.subterms) : u₀ ∈ t.subterms := by
  induction t with
  | var _ => rw [subterms_var, Set.mem_singleton_iff] at hs; rwa [← hs]
  | op _ _ ih =>
    exact hs.elim (fun h ↦ h ▸ hu) fun hs' ↦
      let ⟨i, hi⟩ := Set.mem_iUnion.1 hs'; Or.inr (Set.mem_iUnion.2 ⟨i, ih i hi⟩)

/-- Substituting `τ` preserves subterm membership. -/
theorem subst_mem_subterms {V W : Type u} {s t : Term S₀ V} (hs : s ∈ t.subterms)
    (τ : V → Term S₀ W) : s.subst τ ∈ (t.subst τ).subterms := by
  induction t with
  | var _ => rw [subterms_var, Set.mem_singleton_iff] at hs; rw [hs]; exact mem_subterms_self _
  | op _ _ ih =>
    exact hs.elim (fun h ↦ h ▸ mem_subterms_self _) fun hs' ↦
      let ⟨i, hi⟩ := Set.mem_iUnion.1 hs'; Or.inr (Set.mem_iUnion.2 ⟨i, ih i hi⟩)
lemma var_mem_subterms_subst {V W : Type u} {x : V} {t : Term S₀ V}
    (hx : Term.var x ∈ t.subterms) (τ : V → Term S₀ W) : τ x ∈ (t.subst τ).subterms := by
  simpa only [subst_var] using subst_mem_subterms hx τ

/-- Union of subterm sets across an indexed tuple `f : I → Term S₀ V`. -/
def tupleSubterms {I : Type*} {V : Type u} (f : I → Term S₀ V) : Set (Term S₀ V) :=
  ⋃ i, (f i).subterms
@[simp, grind =] lemma mem_tupleSubterms_iff {I : Type*} {V : Type u} (f : I → Term S₀ V)
    (s : Term S₀ V) : s ∈ tupleSubterms f ↔ ∃ i, s ∈ (f i).subterms := Set.mem_iUnion

end Term

/-- Generic operation term `σ(var) : Term S₀ (S₀.arity σ)`. -/
def genericOpTerm (S₀ : AlgSignature H κ) (σ : S₀.Op) : Term S₀ (S₀.arity σ) := Term.op σ Term.var
@[simp, grind =] lemma genericOpTerm_subst {V : Type u} (S₀ : AlgSignature H κ) (σ : S₀.Op)
    (f : S₀.arity σ → Term S₀ V) : (genericOpTerm S₀ σ).subst f = Term.op σ f := by rfl

/-- Inductive graph of partial evaluation `e₀^♯ : Term S₀ V ⇀ A` under `e₀ : V → A`. -/
inductive Eval (A : AlgSigma S₀) {V : Type u} (e₀ : V → A) : Term S₀ V → A → Prop
  /-- Variable evaluation `e₀^♯(x) = e₀(x)`. -/
  | var (x : V) : Eval A e₀ (.var x) (e₀ x)
  /-- Operation evaluation `e₀^♯(σ(f)) = σ_A(vals)` when `vals` preserves arity edges. -/
  | op (σ : S₀.Op) (f : S₀.arity σ → Term S₀ V) (vals : S₀.arity σ → A)
      (hdef : ∀ i, Eval A e₀ (f i) (vals i))
      (hedges : ∀ ⦃a : RelEdge sig (S₀.arity σ)⦄,
        a ∈ (S₀.arity σ).obj.edges → a.map vals ∈ A.carrier.obj.edges) :
      Eval A e₀ (.op σ f) ((A.interp σ).hom ⟨vals, hedges⟩)

/-- Determinism of partial term evaluation: each term evaluates to at most one element of `A`. -/
theorem Eval.unique {A : AlgSigma S₀} {V : Type u} {e₀ : V → A} {t : Term S₀ V} {a₁ a₂ : A}
    (h₁ : Eval A e₀ t a₁) (h₂ : Eval A e₀ t a₂) : a₁ = a₂ := by
  induction h₁ generalizing a₂ with
  | var _ => cases h₂; rfl
  | op _ _ vals₁ _ _ ih =>
    cases h₂ with | op _ _ vals₂ hdef₂ _ =>
      have hv : vals₁ = vals₂ := funext fun i ↦ ih i (hdef₂ i); subst hv; rfl

/-- Definedness predicate for the partial evaluation of `t : Term S₀ V` in `A` under `e₀`. -/
def EvalDefined (A : AlgSigma S₀) {V : Type u} (e₀ : V → A) (t : Term S₀ V) : Prop :=
  ∃ a : A, Eval A e₀ t a
lemma evalDefined_def (A : AlgSigma S₀) {V : Type u} (e₀ : V → A) (t : Term S₀ V) :
    EvalDefined A e₀ t ↔ ∃ a : A, Eval A e₀ t a := by rfl

/-- Unique evaluation value `e₀^♯(t) : A` of a defined term `t : Term S₀ V`. -/
noncomputable def evalVal (A : AlgSigma S₀) {V : Type u} (e₀ : V → A) (t : Term S₀ V)
    (h : EvalDefined A e₀ t) : A := Classical.choose h
/-- `evalVal A e₀ t h` satisfies the evaluation relation `Eval A e₀ t`. -/
theorem evalVal_spec (A : AlgSigma S₀) {V : Type u} (e₀ : V → A) (t : Term S₀ V)
    (h : EvalDefined A e₀ t) : Eval A e₀ t (evalVal A e₀ t h) := Classical.choose_spec h
theorem Eval.evalDefined {A : AlgSigma S₀} {V : Type u} {e₀ : V → A} {t : Term S₀ V} {a : A}
    (h : Eval A e₀ t a) : EvalDefined A e₀ t := ⟨a, h⟩
theorem Eval.evalVal_eq {A : AlgSigma S₀} {V : Type u} {e₀ : V → A} {t : Term S₀ V} {a : A}
    (h : Eval A e₀ t a) {hd : EvalDefined A e₀ t} : evalVal A e₀ t hd = a :=
  (evalVal_spec A e₀ t hd).unique h
@[simp, grind =] lemma eval_var_iff (A : AlgSigma S₀) {V : Type u} (e₀ : V → A) (x : V) (a : A) :
    Eval A e₀ (.var x) a ↔ a = e₀ x := ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .var x⟩
@[simp] theorem evalDefined_var (A : AlgSigma S₀) {V : Type u} (e₀ : V → A) (x : V) :
    EvalDefined A e₀ (.var x) := ⟨e₀ x, .var x⟩
@[simp, grind =] theorem evalVal_var (A : AlgSigma S₀) {V : Type u} (e₀ : V → A) (x : V)
    (h : EvalDefined A e₀ (.var x)) : evalVal A e₀ (.var x) h = e₀ x := (Eval.var x).evalVal_eq

lemma EvalDefined.op_arg {A : AlgSigma S₀} {V : Type u} {e₀ : V → A} {σ : S₀.Op}
    {f : S₀.arity σ → Term S₀ V} (h : EvalDefined A e₀ (.op σ f)) (i : S₀.arity σ) :
    EvalDefined A e₀ (f i) := by
  obtain ⟨_, ha⟩ := h; cases ha with | op _ _ vals hdef _ => exact ⟨vals i, hdef i⟩
lemma EvalDefined.op_edges {A : AlgSigma S₀} {V : Type u} {e₀ : V → A} {σ : S₀.Op}
    {f : S₀.arity σ → Term S₀ V} (h : EvalDefined A e₀ (.op σ f)) :
    ∀ ⦃a : RelEdge sig (S₀.arity σ)⦄, a ∈ (S₀.arity σ).obj.edges →
      a.map (fun i ↦ evalVal A e₀ (f i) (h.op_arg i)) ∈ A.carrier.obj.edges := by
  obtain ⟨_, ha⟩ := h; cases ha with | op _ _ vals hdef hedges =>
    have hv : (fun i ↦ evalVal A e₀ (f i) (EvalDefined.op_arg ⟨_, .op _ _ vals hdef hedges⟩ i)) =
        vals := funext fun i ↦ (hdef i).evalVal_eq
    rwa [hv]
lemma EvalDefined.op {A : AlgSigma S₀} {V : Type u} {e₀ : V → A} {σ : S₀.Op}
    {f : S₀.arity σ → Term S₀ V} (hdef : ∀ i, EvalDefined A e₀ (f i))
    (hedges : ∀ ⦃a : RelEdge sig (S₀.arity σ)⦄, a ∈ (S₀.arity σ).obj.edges →
      a.map (fun i ↦ evalVal A e₀ (f i) (hdef i)) ∈ A.carrier.obj.edges) :
    EvalDefined A e₀ (.op σ f) :=
  ⟨_, .op σ f (fun i ↦ evalVal A e₀ (f i) (hdef i))
    (fun i ↦ evalVal_spec A e₀ (f i) (hdef i)) hedges⟩

/-- Characterization of `EvalDefined A e₀ (.op σ f)` via subterm definedness and edge validity. -/
theorem evalDefined_op_iff (A : AlgSigma S₀) {V : Type u} (e₀ : V → A) (σ : S₀.Op)
    (f : S₀.arity σ → Term S₀ V) :
    EvalDefined A e₀ (.op σ f) ↔ ∃ hdef : ∀ i, EvalDefined A e₀ (f i),
      ∀ ⦃a : RelEdge sig (S₀.arity σ)⦄, a ∈ (S₀.arity σ).obj.edges →
        a.map (fun i ↦ evalVal A e₀ (f i) (hdef i)) ∈ A.carrier.obj.edges :=
  ⟨fun h ↦ ⟨h.op_arg, h.op_edges⟩, fun ⟨hdef, hedges⟩ ↦ .op hdef hedges⟩

/-- Value of a defined operation term `evalVal A e₀ (.op σ f) h`. -/
theorem evalVal_op (A : AlgSigma S₀) {V : Type u} (e₀ : V → A) (σ : S₀.Op)
    (f : S₀.arity σ → Term S₀ V) (h : EvalDefined A e₀ (.op σ f)) :
    evalVal A e₀ (.op σ f) h =
      (A.interp σ).hom ⟨fun i ↦ evalVal A e₀ (f i) (h.op_arg i), h.op_edges⟩ :=
  (Eval.op σ f (fun i ↦ evalVal A e₀ (f i) (h.op_arg i))
    (fun i ↦ evalVal_spec A e₀ (f i) (h.op_arg i)) h.op_edges).evalVal_eq

/-- Definedness of partial evaluation is inherited by all syntactic subterms. -/
theorem EvalDefined.of_mem_subterms {A : AlgSigma S₀} {V : Type u} {e₀ : V → A}
    {t s : Term S₀ V} (ht : EvalDefined A e₀ t) (hs : s ∈ t.subterms) : EvalDefined A e₀ s := by
  induction t with
  | var _ => rw [Term.subterms_var, Set.mem_singleton_iff] at hs; rwa [hs]
  | op _ _ ih =>
    exact hs.elim (fun h ↦ h ▸ ht) fun hs' ↦
      let ⟨i, hi⟩ := Set.mem_iUnion.1 hs'; ih i (ht.op_arg i) hi

/-- Homomorphisms of `S₀`-algebras preserve partial evaluation. -/
theorem Eval.map_hom {A B : AlgSigma S₀} (h : A ⟶ B) {V : Type u} {e₀ : V → A}
    {t : Term S₀ V} {a : A} (ht : Eval A e₀ t a) : Eval B (h ∘ e₀) t (h a) := by
  induction ht with
  | var x => exact .var x
  | op σ f vals _ hedges ih =>
    have hedgesB : ∀ ⦃e : RelEdge sig (S₀.arity σ)⦄,
        e ∈ (S₀.arity σ).obj.edges → e.map (h ∘ vals) ∈ B.carrier.obj.edges := fun e he ↦ by
      change e.map (h.hom.hom ∘ vals) ∈ B.carrier.obj.edges
      rw [← RelEdge.map_comp]; exact h.hom.hom.map_edges (hedges he)
    exact (AlgSigma.hom_apply_interp h σ ⟨vals, hedges⟩) ▸ Eval.op σ f (h ∘ vals) ih hedgesB
/-- Homomorphisms of `S₀`-algebras preserve definedness of partial evaluation. -/
theorem EvalDefined.map_hom {A B : AlgSigma S₀} (h : A ⟶ B) {V : Type u} {e₀ : V → A}
    {t : Term S₀ V} (ht : EvalDefined A e₀ t) : EvalDefined B (h ∘ e₀) t :=
  let ⟨a, ha⟩ := ht; ⟨h a, ha.map_hom h⟩
/-- Homomorphism compatibility `evalVal B (h ∘ e₀) t _ = h (evalVal A e₀ t ht)`. -/
theorem evalVal_map_hom {A B : AlgSigma S₀} (h : A ⟶ B) {V : Type u} (e₀ : V → A)
    (t : Term S₀ V) (ht : EvalDefined A e₀ t) (htB : EvalDefined B (h ∘ e₀) t := ht.map_hom h) :
    evalVal B (h ∘ e₀) t htB = h (evalVal A e₀ t ht) :=
  ((evalVal_spec A e₀ t ht).map_hom h).evalVal_eq
/-- Subalgebra embeddings reflect definedness of partial evaluation. -/
theorem EvalDefined.of_isSubalgebra {A B : AlgSigma S₀} {h : A ⟶ B} (hh : h.IsSubalgebra)
    {V : Type u} {e₀ : V → A} {t : Term S₀ V} (ht : EvalDefined B (h ∘ e₀) t) :
    EvalDefined A e₀ t := by
  induction t with
  | var x => exact evalDefined_var A e₀ x
  | op σ f ih =>
    have hdefA : ∀ i, EvalDefined A e₀ (f i) := fun i ↦ ih i (ht.op_arg i)
    refine EvalDefined.op hdefA fun a ha ↦ ?_
    have heq : (fun i ↦ h (evalVal A e₀ (f i) (hdefA i))) =
        fun i ↦ evalVal B (h ∘ e₀) (f i) (ht.op_arg i) :=
      funext fun i ↦ (evalVal_map_hom h e₀ (f i) (hdefA i) (ht.op_arg i)).symm
    have haB := heq ▸ ht.op_edges ha
    change (a.map fun i ↦ evalVal A e₀ (f i) (hdefA i)).map h.hom.hom ∈ B.carrier.obj.edges at haB
    exact hh.2 _ haB

/-- Subterm-scoped substitution lemma: if `t.subst τ` is defined in `A` under `e₀`, then every
`s ∈ t.subterms` evaluates under `e_τ` to `evalVal A e₀ (s.subst τ) _` whenever `e_τ` agrees with
`evalVal A e₀ (τ x) _` on variables occurring in `t`. -/
theorem Eval.of_mem_subterms_subst {A : AlgSigma S₀} {V W : Type u} {e₀ : W → A}
    {τ : V → Term S₀ W} {t : Term S₀ V} (ht : EvalDefined A e₀ (t.subst τ)) {e_τ : V → A}
    (he_τ : ∀ (x : V) (hx : Term.var x ∈ t.subterms),
      e_τ x = evalVal A e₀ (τ x) (ht.of_mem_subterms (Term.var_mem_subterms_subst hx τ)))
    {s : Term S₀ V} (hs : s ∈ t.subterms) :
    Eval A e_τ s
      (evalVal A e₀ (s.subst τ) (ht.of_mem_subterms (Term.subst_mem_subterms hs τ))) := by
  induction s with
  | var x =>
    have hx := he_τ x hs; change Eval A e_τ (.var x) (evalVal A e₀ (τ x) _)
    rw [← hx]; exact .var x
  | op σ f ih =>
    let h_op : EvalDefined A e₀ (.op σ fun i ↦ (f i).subst τ) :=
      ht.of_mem_subterms (Term.subst_mem_subterms hs τ)
    change Eval A e_τ (.op σ f) (evalVal A e₀ (.op σ fun i ↦ (f i).subst τ) h_op)
    rw [evalVal_op A e₀ σ (fun i ↦ (f i).subst τ) h_op]
    exact Eval.op σ f (fun i ↦ evalVal A e₀ ((f i).subst τ) (h_op.op_arg i))
      (fun i ↦ ih i (Term.subterms_trans (Term.mem_subterms_op_arg σ f i) hs)) h_op.op_edges

/-- Full substitution equivalence for `Eval` when `τ x` is defined under `e₀` for all `x : V`. -/
theorem eval_subst_iff (A : AlgSigma S₀) {V W : Type u} (e₀ : W → A) (τ : V → Term S₀ W)
    (hτ : ∀ x : V, EvalDefined A e₀ (τ x)) (t : Term S₀ V) (a : A) :
    Eval A e₀ (t.subst τ) a ↔ Eval A (fun x ↦ evalVal A e₀ (τ x) (hτ x)) t a := by
  induction t generalizing a with
  | var x =>
    rw [Term.subst_var, eval_var_iff]
    exact ⟨fun h ↦ h.evalVal_eq.symm, fun h ↦ h ▸ evalVal_spec A e₀ (τ x) (hτ x)⟩
  | op σ f ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> (cases h with | op _ _ vals hdef hedges => ?_)
    · exact .op σ f vals (fun i ↦ (ih i (vals i)).1 (hdef i)) hedges
    · exact .op σ (fun i ↦ (f i).subst τ) vals (fun i ↦ (ih i (vals i)).2 (hdef i)) hedges
/-- Substitution lemma for definedness when `τ x` is defined under `e₀` for all `x : V`. -/
theorem evalDefined_subst_iff (A : AlgSigma S₀) {V W : Type u} (e₀ : W → A) (τ : V → Term S₀ W)
    (hτ : ∀ x : V, EvalDefined A e₀ (τ x)) (t : Term S₀ V) :
    EvalDefined A e₀ (t.subst τ) ↔ EvalDefined A (fun x ↦ evalVal A e₀ (τ x) (hτ x)) t :=
  exists_congr (eval_subst_iff A e₀ τ hτ t)
/-- Substitution lemma for values when `τ x` is defined under `e₀` for all `x : V`. -/
theorem evalVal_subst (A : AlgSigma S₀) {V W : Type u} (e₀ : W → A) (τ : V → Term S₀ W)
    (hτ : ∀ x : V, EvalDefined A e₀ (τ x)) (t : Term S₀ V) (ht₁ : EvalDefined A e₀ (t.subst τ))
    (ht₂ : EvalDefined A (fun x ↦ evalVal A e₀ (τ x) (hτ x)) t :=
      (evalDefined_subst_iff A e₀ τ hτ t).1 ht₁) :
    evalVal A e₀ (t.subst τ) ht₁ = evalVal A (fun x ↦ evalVal A e₀ (τ x) (hτ x)) t ht₂ :=
  ((eval_subst_iff A e₀ τ hτ t _).1 (evalVal_spec A e₀ (t.subst τ) ht₁)).evalVal_eq.symm
/-- Edge satisfaction under substitution (`Eval` formulation) when `τ` is defined under `e₀`. -/
theorem models_subst_iff (A : AlgSigma S₀) {V W : Type u} (e₀ : W → A) (τ : V → Term S₀ W)
    (hτ : ∀ x : V, EvalDefined A e₀ (τ x)) (α : sig.Symbol)
    (f : Fin (sig.arity α) → Term S₀ V) :
    (∃ vals : Fin (sig.arity α) → A,
      (∀ i, Eval A e₀ ((f i).subst τ) (vals i)) ∧ ⟨α, vals⟩ ∈ A.carrier.obj.edges) ↔
    (∃ vals : Fin (sig.arity α) → A,
      (∀ i, Eval A (fun x ↦ evalVal A e₀ (τ x) (hτ x)) (f i) (vals i)) ∧
        ⟨α, vals⟩ ∈ A.carrier.obj.edges) :=
  exists_congr fun vals ↦ and_congr_left fun _ ↦
    forall_congr' fun i ↦ eval_subst_iff A e₀ τ hτ (f i) (vals i)
/-- Edge satisfaction under substitution (`evalVal` formulation) when all terms are defined. -/
theorem mem_edges_evalVal_subst_iff (A : AlgSigma S₀) {V W : Type u} (e₀ : W → A)
    (τ : V → Term S₀ W) (hτ : ∀ x : V, EvalDefined A e₀ (τ x)) (α : sig.Symbol)
    (f : Fin (sig.arity α) → Term S₀ V) (hf₁ : ∀ i, EvalDefined A e₀ ((f i).subst τ))
    (hf₂ : ∀ i, EvalDefined A (fun x ↦ evalVal A e₀ (τ x) (hτ x)) (f i) :=
      fun i ↦ (evalDefined_subst_iff A e₀ τ hτ (f i)).1 (hf₁ i)) :
    (⟨α, fun i ↦ evalVal A e₀ ((f i).subst τ) (hf₁ i)⟩ : RelEdge sig A) ∈ A.carrier.obj.edges ↔
    (⟨α, fun i ↦ evalVal A (fun x ↦ evalVal A e₀ (τ x) (hτ x)) (f i) (hf₂ i)⟩ :
      RelEdge sig A) ∈ A.carrier.obj.edges := by
  have heq : (fun i ↦ evalVal A e₀ ((f i).subst τ) (hf₁ i)) =
      fun i ↦ evalVal A (fun x ↦ evalVal A e₀ (τ x) (hτ x)) (f i) (hf₂ i) :=
    funext fun i ↦ evalVal_subst A e₀ τ hτ (f i) (hf₁ i) (hf₂ i)
  rw [heq]
end TermsAndEval

/-! ### 4. `Σ`-Relations, Relational Algebraic Theories, and Varieties -/

/-- An `S₀`-relation `ctx ⊢ edge` with context `ctx : HornModel H` and edge over `Term S₀ ctx`. -/
@[ext] structure SigmaRelation {sig : RelSignature.{u}} {lam : Cardinal.{u}}
    {H : HornTheory sig lam} {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (S₀ : AlgSignature H κ) : Type (u + 1) where
  /-- Context object `X : HornModel H` of the `S₀`-relation. -/
  ctx : HornModel H
  /-- Relational conclusion edge over `Term S₀ ctx`. -/
  edge : RelEdge sig (Term S₀ ctx)

section RelationsSatisfaction
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  {κ : Cardinal.{u}} [Fact κ.IsRegular]

/-- Semantic satisfaction of a relational judgment `X ⊢ e_edge` (`X : RelStr sig`) in `A`. -/
def AlgSigma.SatisfiesJudgment {S₀ : AlgSignature H κ} (A : AlgSigma S₀) (X : RelStr sig)
    (e_edge : RelEdge sig (Term S₀ X)) : Prop :=
  ∀ v : X ⟶ A.carrier.obj, ∃ hdef : ∀ i, EvalDefined A v (e_edge.args i),
    (⟨e_edge.rel, fun i ↦ evalVal A v (e_edge.args i) (hdef i)⟩ : RelEdge sig A) ∈
      A.carrier.obj.edges
lemma AlgSigma.satisfiesJudgment_def {S₀ : AlgSignature H κ} (A : AlgSigma S₀) (X : RelStr sig)
    (e_edge : RelEdge sig (Term S₀ X)) : A.SatisfiesJudgment X e_edge ↔
      ∀ v : X ⟶ A.carrier.obj, ∃ hdef : ∀ i, EvalDefined A v (e_edge.args i),
        (⟨e_edge.rel, fun i ↦ evalVal A v (e_edge.args i) (hdef i)⟩ : RelEdge sig A) ∈
          A.carrier.obj.edges := by rfl
/-- Equivalent `Eval`-tuple formulation of `AlgSigma.SatisfiesJudgment`. -/
theorem AlgSigma.satisfiesJudgment_iff_exists_vals {S₀ : AlgSignature H κ} (A : AlgSigma S₀)
    (X : RelStr sig) (e_edge : RelEdge sig (Term S₀ X)) :
    A.SatisfiesJudgment X e_edge ↔ ∀ v : X ⟶ A.carrier.obj,
      ∃ vals : Fin (sig.arity e_edge.rel) → A,
        (∀ i, Eval A v (e_edge.args i) (vals i)) ∧
          (⟨e_edge.rel, vals⟩ : RelEdge sig A) ∈ A.carrier.obj.edges := by
  refine forall_congr' fun v ↦ ⟨fun ⟨hdef, hedge⟩ ↦
    ⟨fun i ↦ evalVal A v (e_edge.args i) (hdef i),
      fun i ↦ evalVal_spec A v (e_edge.args i) (hdef i), hedge⟩,
    fun ⟨vals, hvals, hedge⟩ ↦ ⟨fun i ↦ (hvals i).evalDefined, ?_⟩⟩
  have hv : (fun i ↦ evalVal A v (e_edge.args i) (hvals i).evalDefined) = vals :=
    funext fun i ↦ (hvals i).evalVal_eq
  rwa [hv]
/-- Satisfaction of relational judgments is invariant under isomorphism in `AlgSigma S₀`. -/
theorem AlgSigma.SatisfiesJudgment.of_iso {S₀ : AlgSignature H κ} {A B : AlgSigma S₀}
    {X : RelStr sig} {e_edge : RelEdge sig (Term S₀ X)} (hA : A.SatisfiesJudgment X e_edge)
    (e : A ≅ B) : B.SatisfiesJudgment X e_edge := by
  rw [AlgSigma.satisfiesJudgment_iff_exists_vals] at hA ⊢; intro v
  obtain ⟨vals, hvals, hedge⟩ := hA (v ≫ e.inv.hom.hom)
  have hcomp : (e.hom ∘ ⇑(v ≫ e.inv.hom.hom)) = ⇑v := funext fun x ↦
    DFunLike.congr_fun (congrArg (fun k ↦ k.hom.hom) e.inv_hom_id) (v x)
  exact ⟨e.hom ∘ vals, fun i ↦ hcomp ▸ (hvals i).map_hom e.hom, e.hom.hom.hom.map_edges hedge⟩

/-- Satisfaction of an `S₀`-relation `r` (`r.ctx ⊢ r.edge`) in an `S₀`-algebra `A`. -/
def AlgSigma.Satisfies {S₀ : AlgSignature H κ} (A : AlgSigma S₀) (r : SigmaRelation S₀) : Prop :=
  A.SatisfiesJudgment r.ctx.obj r.edge
lemma AlgSigma.satisfies_def {S₀ : AlgSignature H κ} (A : AlgSigma S₀) (r : SigmaRelation S₀) :
    A.Satisfies r ↔ A.SatisfiesJudgment r.ctx.obj r.edge := by rfl
/-- Characterization of `A.Satisfies r` over `HornModel H` morphisms `v : r.ctx ⟶ A.carrier`. -/
@[simp, grind =] theorem AlgSigma.satisfies_iff {S₀ : AlgSignature H κ} (A : AlgSigma S₀)
    (r : SigmaRelation S₀) : A.Satisfies r ↔ ∀ v : r.ctx ⟶ A.carrier,
      ∃ hdef : ∀ i, EvalDefined A v.hom (r.edge.args i),
        (⟨r.edge.rel, fun i ↦ evalVal A v.hom (r.edge.args i) (hdef i)⟩ : RelEdge sig A) ∈
          A.carrier.obj.edges :=
  ⟨fun h v ↦ h v.hom, fun h v₀ ↦ h (ObjectProperty.homMk v₀)⟩
/-- Equivalent `Eval`-tuple characterization of `A.Satisfies r` over `v : r.ctx ⟶ A.carrier`. -/
theorem AlgSigma.satisfies_iff_exists_vals {S₀ : AlgSignature H κ} (A : AlgSigma S₀)
    (r : SigmaRelation S₀) : A.Satisfies r ↔ ∀ v : r.ctx ⟶ A.carrier,
      ∃ vals : Fin (sig.arity r.edge.rel) → A,
        (∀ i, Eval A v.hom (r.edge.args i) (vals i)) ∧
          (⟨r.edge.rel, vals⟩ : RelEdge sig A) ∈ A.carrier.obj.edges :=
  (AlgSigma.satisfiesJudgment_iff_exists_vals A r.ctx.obj r.edge).trans
    ⟨fun h v ↦ h v.hom, fun h v₀ ↦ h (ObjectProperty.homMk v₀)⟩
/-- Satisfaction of an `S₀`-relation is invariant under isomorphism in `AlgSigma S₀`. -/
theorem AlgSigma.Satisfies.of_iso {S₀ : AlgSignature H κ} {A B : AlgSigma S₀}
    {r : SigmaRelation S₀} (hA : A.Satisfies r) (e : A ≅ B) : B.Satisfies r :=
  AlgSigma.SatisfiesJudgment.of_iso hA e
end RelationsSatisfaction

/-- A `κ`-ary relational algebraic theory `(Σ, E)` over `H` with internally `κ`-presentable axiom
contexts. -/
structure RelAlgTheory {sig : RelSignature.{u}} {lam : Cardinal.{u}} (H : HornTheory sig lam)
    (κ : Cardinal.{u}) [Fact κ.IsRegular] : Type (u + 2) where
  /-- Underlying `κ`-ary algebraic signature `Σ`. -/
  signature : AlgSignature H κ
  /-- Set `E` of `Σ`-relation axioms of the theory. -/
  axioms : Set (SigmaRelation signature)
  /-- Every axiom context `r.ctx` (`r ∈ axioms`) is internally `κ`-presentable. -/
  isInternallyPresentable_ctx : ∀ ⦃r : SigmaRelation signature⦄,
    r ∈ axioms → IsInternallyPresentable H κ r.ctx

section VarietyAPI
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  {κ : Cardinal.{u}} [Fact κ.IsRegular]

/-- Object property on `AlgSigma T.signature` selecting models satisfying all axioms of `T`. -/
def RelAlgTheory.IsModel (T : RelAlgTheory H κ) : ObjectProperty (AlgSigma T.signature) :=
  fun A ↦ ∀ ⦃r : SigmaRelation T.signature⦄, r ∈ T.axioms → A.Satisfies r
lemma RelAlgTheory.isModel_def (T : RelAlgTheory H κ) (A : AlgSigma T.signature) :
    T.IsModel A ↔ ∀ ⦃r : SigmaRelation T.signature⦄, r ∈ T.axioms → A.Satisfies r := by rfl
@[simp, grind =] theorem RelAlgTheory.isModel_iff (T : RelAlgTheory H κ)
    (A : AlgSigma T.signature) :
    T.IsModel A ↔ ∀ ⦃r : SigmaRelation T.signature⦄, r ∈ T.axioms → A.Satisfies r := by rfl
/-- `T.IsModel` is closed under isomorphisms in `AlgSigma T.signature`. -/
instance RelAlgTheory.instIsClosedUnderIsomorphismsIsModel (T : RelAlgTheory H κ) :
    (T.IsModel).IsClosedUnderIsomorphisms where
  of_iso e hA _ hr := (hA hr).of_iso e

/-- Variety `Alg(Σ, E)` of models of a relational algebraic theory `T`. -/
abbrev Variety (T : RelAlgTheory H κ) : Type (u + 1) := ObjectProperty.FullSubcategory T.IsModel
/-- Coercion from `A : Variety T` to its underlying `Type u` carrier. -/
instance Variety.instCoeSort (T : RelAlgTheory H κ) : CoeSort (Variety T) (Type u) :=
  ⟨fun A ↦ A.obj⟩
/-- Full subcategory inclusion functor `Variety T ⥤ AlgSigma T.signature`. -/
abbrev Variety.incl (T : RelAlgTheory H κ) : Variety T ⥤ AlgSigma T.signature := T.IsModel.ι
/-- Forgetful functor `Variety T ⥤ HornModel H` sending a model to its underlying Horn model. -/
@[expose] def Variety.forget (T : RelAlgTheory H κ) : Variety T ⥤ HornModel H :=
  Variety.incl T ⋙ AlgSigma.forget T.signature
@[grind =] lemma Variety.forget_obj (T : RelAlgTheory H κ) (A : Variety T) :
    (Variety.forget T).obj A = A.obj.carrier := by rfl
@[simp, grind =] lemma Variety.forget_map (T : RelAlgTheory H κ) {A B : Variety T} (h : A ⟶ B) :
    (Variety.forget T).map h = h.hom.hom := by rfl
/-- `Variety.forget T` is faithful. -/
instance Variety.instFaithfulForget (T : RelAlgTheory H κ) : (Variety.forget T).Faithful :=
  inferInstanceAs ((Variety.incl T ⋙ AlgSigma.forget T.signature).Faithful)
/-- `Variety.forget T` reflects isomorphisms. -/
instance Variety.instReflectsIsomorphismsForget (T : RelAlgTheory H κ) :
    (Variety.forget T).ReflectsIsomorphisms :=
  inferInstanceAs ((Variety.incl T ⋙ AlgSigma.forget T.signature).ReflectsIsomorphisms)
end VarietyAPI

end Papers.arxiv_2107_03880
end

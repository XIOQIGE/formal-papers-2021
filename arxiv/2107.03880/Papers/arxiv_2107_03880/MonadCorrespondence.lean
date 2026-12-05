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

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Papers.arxiv_2107_03880.VarietyMonadicity

/-!
# Enriched Accessible Monads, Kleisli Triples, and the Monad–Theory Correspondence

We establish the monad-to-theory direction of the relational algebraic correspondence over a
`lam`-ary Horn theory `H` expressing equality (`[Fact lam.IsRegular] [H.ExpressesEquality]`).
First, we formalize Kleisli triples on an arbitrary category `C` and construct the bijective
equivalence `monadEquivKleisliTriple C : Monad C ≃ KleisliTriple C`. Next, for any monad `T` on
`HornModel H`, we construct its induced `lam`-ary signature `inducedSignature T`, induced axiom
set `InducedAxiom T`, induced relational algebraic theory `inducedTheory T`, and induced variety
`InducedVariety T`. When `T` is enriched (`IsEnrichedMonad T`), each `T.obj X` carries a canonical
`inducedSignature T`-algebra structure `canonicalAlg T hEnr X` lying in `InducedVariety T`, with
Kleisli extensions giving variety homomorphisms `canonicalKleisliHom T hEnr h`. When `T` is also
`lam`-accessible, we prove that `(canonicalVarietyObj T hEnr X, T.η.app X)` is the free algebra in
`InducedVariety T` on every `X : HornModel H`—first for `lam`-presentable objects and then for all
objects via `lam`-filtered colimits—yielding `canonicalAdjunction T hEnr`, the equality
`(canonicalAdjunction T hEnr).toMonad = T`, the monad isomorphism
`monadIsoFreeVarietyMonad T hEnr : T ≅ freeVarietyMonad (inducedTheory T)`, and the concrete
Eilenberg–Moore equivalence
`monadAlgebraEquivInducedVariety T hEnr : T.Algebra ≌ InducedVariety T`.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `KleisliTriple`, `KleisliTriple.ofMonad`, `KleisliTriple.toMonad`, `monadEquivKleisliTriple`,
  `monad_eq_of_kleisli_eq`, `adjunctionToMonadIso`.
- `InducedOp`, `inducedSignature`, `InducedAxiom`, `inducedTheory`, `InducedVariety`.
- `eval_genericOpTerm`, `evalDefined_genericOpTerm`, `evalVal_genericOpTerm`, `canonicalAlg`,
  `eval_genericOpTerm_canonicalAlg`, `evalDefined_genericOpTerm_canonicalAlg`,
  `evalVal_genericOpTerm_canonicalAlg`, `isModel_canonicalAlg`, `canonicalVarietyObj`,
  `canonicalKleisliAlgHom`, `canonicalKleisliHom`, `canonicalFunctor`, `canonicalFunctor_forget`.
- `existsUnique_hom_canonicalVarietyObj_pres`,
  `existsUnique_hom_canonicalVarietyObj_of_isCardinalPresentable`,
  `isColimit_canonicalFunctor_mapCocone`, `existsUnique_hom_canonicalVarietyObj`,
  `canonicalAdjunction`, `canonicalAdjunction_unit`, `canonicalFunctorIsoVarietyFree`,
  `canonicalAdjunction_toMonad_eq`, `canonicalAdjunctionToMonadIso`, `monadIsoFreeVarietyMonad`,
  `inducedVarietyEquivMonadAlgebra`, `inducedVarietyEquivMonadAlgebra_forget`,
  `monadAlgebraEquivInducedVariety`, `monadAlgebraEquivInducedVariety_inverse_forget`,
  `monadAlgebraEquivInducedVarietyForgetIso`,
  `exists_relAlgTheory_of_enriched_accessible_monad`.

## Source correspondence

Corresponds to `monad-presentations.tex` (`arXiv:2107.03880v1`),
Section 5 (`S:monad-theory`, `1800–1904`) and Appendix D (`4176–4458`):
- `KleisliTriple` ↔ Definition 5.1 (`1818–1833`, `eq:kleisli-laws`).
- `KleisliTriple.ofMonad`, `KleisliTriple.toMonad`, `monadEquivKleisliTriple` ↔ Remark 5.2
  (`R:kleisli-mnd`, `1835–1846`).
- `eval_genericOpTerm`, `evalVal_genericOpTerm` ↔ Notation 5.3 (`N:operation`, `1849–1854`).
- `InducedOp`, `inducedSignature`, `InducedAxiom`, `inducedTheory`, `InducedVariety` ↔
  Definition 5.4 (`D:inducedtheory`, `1856–1878`).
- `canonicalAlg`, `eval_genericOpTerm_canonicalAlg`, `isModel_canonicalAlg`, `canonicalVarietyObj`
  ↔ Lemma 5.5 (`L:TX-in-VT`, `1885–1895`, `4178–4274`, `P:canonical-eq`).
- `canonicalKleisliHom`, `canonicalFunctor`, `canonicalAdjunction`,
  `canonicalFunctorIsoVarietyFree`, `canonicalAdjunction_toMonad_eq`, `monadIsoFreeVarietyMonad`,
  `monadAlgebraEquivInducedVariety`, `exists_relAlgTheory_of_enriched_accessible_monad` ↔
  Theorem 5.6 (`T:monad-theory`, `1897–1904`, `4276–4456`; note at `4443`, `f : \Gamma \to TY`
  is a proof-variable typo for `f : \Gamma \to TX` per diagram `4429–4441` and `4445`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_03880

open CategoryTheory Limits MonoidalCategory MonoidalClosed

universe u v₁ u₁

/-! ### 1. Kleisli Triples and Bijective Equivalence with Monads -/

/-- A Kleisli triple `(obj, eta, ext)` on a category `C`. -/
structure KleisliTriple (C : Type u₁) [Category.{v₁} C] : Type (max u₁ v₁) where
  /-- Object mapping `T : C → C`. -/
  obj : C → C
  /-- Unit morphism `η_X : X ⟶ obj X` for each object `X : C`. -/
  eta : ∀ X : C, X ⟶ obj X
  /-- Kleisli extension `f^* : obj X ⟶ obj Y` of each `f : X ⟶ obj Y`. -/
  ext : ∀ {X Y : C}, (X ⟶ obj Y) → (obj X ⟶ obj Y)
  /-- Right-unit Kleisli law `(η_X)^* = 𝟙 (obj X)`. -/
  ext_eta : ∀ X : C, ext (eta X) = 𝟙 (obj X)
  /-- Left-unit Kleisli law `η_X ≫ f^* = f`. -/
  eta_comp_ext : ∀ {X Y : C} (f : X ⟶ obj Y), eta X ≫ ext f = f
  /-- Associativity Kleisli law `f^* ≫ g^* = (f ≫ g^*)^*`. -/
  ext_comp_ext : ∀ {X Y Z : C} (f : X ⟶ obj Y) (g : Y ⟶ obj Z),
    ext f ≫ ext g = ext (f ≫ ext g)

section KleisliEquiv
variable {C : Type u₁} [Category.{v₁} C]

/-- Extensionality principle for `KleisliTriple C`. -/
@[ext] theorem KleisliTriple.ext' {K₁ K₂ : KleisliTriple C} (hobj : K₁.obj = K₂.obj)
    (heta : HEq K₁.eta K₂.eta)
    (hext : HEq (@KleisliTriple.ext C _ K₁) (@KleisliTriple.ext C _ K₂)) : K₁ = K₂ := by
  rcases K₁ with ⟨obj₁, eta₁, ext₁, _, _, _⟩
  rcases K₂ with ⟨obj₂, eta₂, ext₂, _, _, _⟩
  subst hobj; subst heta; subst hext; rfl

/-- Kleisli triple associated to a monad `T : Monad C`, with `ext f = T.map f ≫ T.μ.app _`. -/
@[expose] def KleisliTriple.ofMonad (T : Monad C) : KleisliTriple C where
  obj := T.obj
  eta := T.η.app
  ext f := T.map f ≫ T.μ.app _
  ext_eta X := T.right_unit X
  eta_comp_ext f := by
    rw [← Category.assoc, ← T.η.naturality f, Category.assoc, T.left_unit]
    simp
  ext_comp_ext {X Y Z} f g := by
    rw [Category.assoc, ← Category.assoc (T.μ.app Y), ← T.μ.naturality g]
    dsimp
    rw [Category.assoc, ← T.assoc Z, ← Category.assoc (T.map f), ← T.map_comp,
      ← Category.assoc (T.map _), ← T.map_comp, Category.assoc]

@[simp, grind =] lemma KleisliTriple.ofMonad_obj (T : Monad C) (X : C) :
    (KleisliTriple.ofMonad T).obj X = T.obj X := by rfl

@[simp, grind =] lemma KleisliTriple.ofMonad_eta (T : Monad C) (X : C) :
    (KleisliTriple.ofMonad T).eta X = T.η.app X := by rfl

@[simp, grind =] lemma KleisliTriple.ofMonad_ext (T : Monad C) {X Y : C} (f : X ⟶ T.obj Y) :
    (KleisliTriple.ofMonad T).ext f = T.map f ≫ T.μ.app Y := by rfl

/-- Underlying endofunctor `C ⥤ C` induced by a Kleisli triple `K : KleisliTriple C`. -/
@[expose] def KleisliTriple.toFunctor (K : KleisliTriple C) : C ⥤ C where
  obj := K.obj
  map g := K.ext (g ≫ K.eta _)
  map_id X := by rw [Category.id_comp, K.ext_eta]
  map_comp f g := by rw [K.ext_comp_ext, Category.assoc, Category.assoc, K.eta_comp_ext]

/-- Monad on `C` reconstructed from a Kleisli triple `K : KleisliTriple C`. -/
@[expose] def KleisliTriple.toMonad (K : KleisliTriple C) : Monad C where
  toFunctor := K.toFunctor
  η :=
    { app := K.eta
      naturality _ _ f := (K.eta_comp_ext (f ≫ K.eta _)).symm }
  μ :=
    { app X := K.ext (𝟙 (K.obj X))
      naturality _ _ f := by
        dsimp [KleisliTriple.toFunctor]
        rw [K.ext_comp_ext, Category.assoc, K.eta_comp_ext, Category.comp_id, K.ext_comp_ext,
          Category.id_comp] }
  assoc X := by
    dsimp [KleisliTriple.toFunctor]
    rw [K.ext_comp_ext, Category.assoc, K.eta_comp_ext, Category.comp_id, K.ext_comp_ext,
      Category.id_comp]
  left_unit X := K.eta_comp_ext (𝟙 (K.obj X))
  right_unit X := by
    dsimp [KleisliTriple.toFunctor]
    rw [K.ext_comp_ext, Category.assoc, K.eta_comp_ext, Category.comp_id, K.ext_eta]

@[simp, grind =] lemma KleisliTriple.toMonad_obj (K : KleisliTriple C) (X : C) :
    K.toMonad.obj X = K.obj X := by rfl

@[simp, grind =] lemma KleisliTriple.toMonad_map (K : KleisliTriple C) {X Y : C} (g : X ⟶ Y) :
    K.toMonad.map g = K.ext (g ≫ K.eta Y) := by rfl

@[simp, grind =] lemma KleisliTriple.toMonad_η_app (K : KleisliTriple C) (X : C) :
    K.toMonad.η.app X = K.eta X := by rfl

@[simp, grind =] lemma KleisliTriple.toMonad_μ_app (K : KleisliTriple C) (X : C) :
    K.toMonad.μ.app X = K.ext (𝟙 (K.obj X)) := by rfl

private lemma monad_eq_of_toFunctor_eq {T₁ T₂ : Monad C}
    (hF : T₁.toFunctor = T₂.toFunctor)
    (hη : ∀ X, HEq (T₁.η.app X) (T₂.η.app X))
    (hμ : ∀ X, HEq (T₁.μ.app X) (T₂.μ.app X)) :
    T₁ = T₂ := by
  rcases T₁ with ⟨F₁, η₁, μ₁, _, _, _⟩
  rcases T₂ with ⟨F₂, η₂, μ₂, _, _, _⟩
  dsimp at hF
  subst hF
  congr 1
  · ext X; exact eq_of_heq (hη X)
  · ext X; exact eq_of_heq (hμ X)

/-- Bijective correspondence `Monad C ≃ KleisliTriple C` between monads and Kleisli triples on any
category `C`. -/
def monadEquivKleisliTriple (C : Type u₁) [Category.{v₁} C] : Monad C ≃ KleisliTriple C where
  toFun := KleisliTriple.ofMonad
  invFun := KleisliTriple.toMonad
  left_inv T := by
    refine monad_eq_of_toFunctor_eq ?_
      (fun X ↦ heq_of_eq (by
        dsimp [KleisliTriple.ofMonad, KleisliTriple.toMonad, KleisliTriple.toFunctor]))
      (fun X ↦ heq_of_eq (by
        dsimp [KleisliTriple.ofMonad, KleisliTriple.toMonad, KleisliTriple.toFunctor]
        rw [T.map_id, Category.id_comp]))
    refine CategoryTheory.Functor.ext (fun _ ↦ by rfl) fun X Y g ↦ ?_
    have h1 : (KleisliTriple.ofMonad T).toMonad.toFunctor.map g = T.map g := by
      dsimp [KleisliTriple.ofMonad, KleisliTriple.toMonad, KleisliTriple.toFunctor]
      rw [T.map_comp, Category.assoc, T.right_unit Y, Category.comp_id]
    exact h1.trans (show T.map g =
        eqToHom rfl ≫ T.map g ≫ eqToHom rfl from by simp)
  right_inv K := by
    rcases K with ⟨obj, eta, ext_fn, ext_eta, eta_comp_ext, ext_comp_ext⟩
    dsimp [KleisliTriple.ofMonad, KleisliTriple.toMonad, KleisliTriple.toFunctor]
    congr 1
    ext X Y f
    rw [ext_comp_ext, Category.assoc, eta_comp_ext, Category.comp_id]

@[simp, grind =] lemma monadEquivKleisliTriple_apply (T : Monad C) :
    monadEquivKleisliTriple C T = KleisliTriple.ofMonad T := by rfl

@[simp, grind =] lemma monadEquivKleisliTriple_symm_apply (K : KleisliTriple C) :
    (monadEquivKleisliTriple C).symm K = K.toMonad := by rfl

/-- Two monads on `C` with equal associated Kleisli triples are equal. -/
theorem monad_eq_of_kleisli_eq {T₁ T₂ : Monad C}
    (h : KleisliTriple.ofMonad T₁ = KleisliTriple.ofMonad T₂) : T₁ = T₂ :=
  (monadEquivKleisliTriple C).injective h

/-- Two adjunctions `adj₁ : L₁ ⊣ R` and `adj₂ : L₂ ⊣ R` sharing the same right adjoint `R` induce
canonically isomorphic monads `adj₁.toMonad ≅ adj₂.toMonad` via `Adjunction.leftAdjointUniq`. -/
noncomputable def adjunctionToMonadIso {D : Type*} [Category* D] {L₁ L₂ : C ⥤ D} {R : D ⥤ C}
    (adj₁ : L₁ ⊣ R) (adj₂ : L₂ ⊣ R) : adj₁.toMonad ≅ adj₂.toMonad :=
  let u := Adjunction.leftAdjointUniq adj₁ adj₂
  MonadIso.mk (Functor.isoWhiskerRight u R)
    (fun X ↦ Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ X)
    (fun X ↦ by
      dsimp [Adjunction.toMonad]
      rw [← R.map_comp, Category.assoc, ← R.map_comp, ← R.map_comp]
      congr 1
      rw [Adjunction.leftAdjointUniq_hom_app_counit adj₁ adj₂ (L₂.obj X)]
      exact (adj₁.counit.naturality (u.hom.app X)).symm)

end KleisliEquiv

/-! ### 2. Induced Signature `Σ_T` and Induced Relational Algebraic Theory `(Σ_T, E_T)` -/

/-- Disjoint union `∐_{γ : presSmallModel H lam} T((presInclusion H lam).obj γ)` of operation
symbols of the signature induced by a monad `T` on `HornModel H`. -/
abbrev InducedOp {sig : RelSignature.{u}} {lam : Cardinal.{u}} [Fact lam.IsRegular]
    {H : HornTheory sig lam} (T : Monad (HornModel H)) : Type u :=
  Σ γ : presSmallModel H lam, T.obj ((presInclusion H lam).obj γ)

/-- The `lam`-ary algebraic signature `Σ_T` induced by `T : Monad (HornModel H)`, where each
operation `⟨γ, σ⟩` has arity `(presInclusion H lam).obj γ`. -/
@[expose] noncomputable def inducedSignature {sig : RelSignature.{u}} {lam : Cardinal.{u}}
    [Fact lam.IsRegular] {H : HornTheory sig lam} (T : Monad (HornModel H)) :
    AlgSignature H lam :=
  AlgSignature.ofPres (InducedOp T) Sigma.fst

/-- Inductive predicate carving out the three families of `Σ_T`-axioms `E_T` of the relational
algebraic theory induced by `T : Monad (HornModel H)`. -/
inductive InducedAxiom {sig : RelSignature.{u}} {lam : Cardinal.{u}} [Fact lam.IsRegular]
    {H : HornTheory sig lam} [H.ExpressesEquality] (T : Monad (HornModel H)) :
    SigmaRelation (inducedSignature T) → Prop
  /-- Relation-preservation axiom `Γ ⊢ α(σ_1, ..., σ_n)` for each edge `e ∈ (T Γ).edges`. -/
  | relEdge (γ : presSmallModel H lam)
      {e : RelEdge sig (T.obj ((presInclusion H lam).obj γ))}
      (he : e ∈ (T.obj ((presInclusion H lam).obj γ)).obj.edges) :
      InducedAxiom T
        ⟨(presInclusion H lam).obj γ,
          ⟨e.rel, fun i ↦ genericOpTerm (inducedSignature T) ⟨γ, e.args i⟩⟩⟩
  /-- Kleisli-extension axiom `Γ ⊢ f^*(σ) = σ(f)` instantiated across `eqEdges`. -/
  | kleisli (δ γ : presSmallModel H lam)
      (f : (presInclusion H lam).obj δ ⟶ T.obj ((presInclusion H lam).obj γ))
      (σ : T.obj ((presInclusion H lam).obj δ))
      {ψ : RelEdge sig Bool} (hψ : ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H)) :
      InducedAxiom T
        ⟨(presInclusion H lam).obj γ,
          ψ.map (substPair
            (genericOpTerm (inducedSignature T)
              ⟨γ, (T.map f ≫ T.μ.app ((presInclusion H lam).obj γ)).hom σ⟩)
            (Term.op ⟨δ, σ⟩ fun d ↦ genericOpTerm (inducedSignature T) ⟨γ, f.hom d⟩))⟩
  /-- Unit axiom `Γ ⊢ η_Γ(x) = x` instantiated across `eqEdges`. -/
  | unit (γ : presSmallModel H lam) (x : (presInclusion H lam).obj γ)
      {ψ : RelEdge sig Bool} (hψ : ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H)) :
      InducedAxiom T
        ⟨(presInclusion H lam).obj γ,
          ψ.map (substPair
            (genericOpTerm (inducedSignature T)
              ⟨γ, (T.η.app ((presInclusion H lam).obj γ)).hom x⟩)
            (Term.var x))⟩

section InducedTheoryDefs
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} [Fact lam.IsRegular]
  {H : HornTheory sig lam} [H.ExpressesEquality]

/-- The `lam`-ary relational algebraic theory `(Σ_T, E_T)` induced by
`T : Monad (HornModel H)`. -/
@[expose] noncomputable def inducedTheory (T : Monad (HornModel H)) : RelAlgTheory H lam where
  signature := inducedSignature T
  axioms := { r | InducedAxiom T r }
  isInternallyPresentable_ctx := by
    rintro _ (⟨γ, _⟩ | ⟨_, γ, _, _, _⟩ | ⟨γ, _, _⟩) <;>
      exact isInternallyPresentable_presInclusion_obj H lam γ

/-- The variety `V_T = Alg(Σ_T, E_T)` of models of `inducedTheory T`. -/
abbrev InducedVariety (T : Monad (HornModel H)) : Type (u + 1) :=
  Variety (inducedTheory T)

end InducedTheoryDefs

/-! ### 3. Generic Operation Evaluation, Canonical Algebras `T X`, and Kleisli Homomorphisms -/

section GenericEval
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  {κ : Cardinal.{u}} [Fact κ.IsRegular]

/-- In any `S₀`-algebra `A`, the generic operation term `genericOpTerm S₀ op` is defined under
any relation-preserving map `f : (S₀.arity op).obj ⟶ A.carrier.obj` and evaluates to
`(A.interp op).hom f`. -/
theorem eval_genericOpTerm {S₀ : AlgSignature H κ} (A : AlgSigma S₀) (op : S₀.Op)
    (f : (S₀.arity op).obj ⟶ A.carrier.obj) :
    Eval A f (genericOpTerm S₀ op) ((A.interp op).hom f) := by
  have hop : genericOpTerm S₀ op = Term.op op Term.var :=
    (Term.subst_id (genericOpTerm S₀ op)).symm.trans (genericOpTerm_subst S₀ op Term.var)
  rw [hop]
  exact Eval.op op Term.var f (fun d ↦ Eval.var d) fun _ ha ↦ f.map_edges ha

/-- Definedness of `genericOpTerm S₀ op` under `f : (S₀.arity op).obj ⟶ A.carrier.obj`. -/
theorem evalDefined_genericOpTerm {S₀ : AlgSignature H κ} (A : AlgSigma S₀) (op : S₀.Op)
    (f : (S₀.arity op).obj ⟶ A.carrier.obj) :
    EvalDefined A f (genericOpTerm S₀ op) :=
  (eval_genericOpTerm A op f).evalDefined

/-- Value `evalVal A f (genericOpTerm S₀ op) _ = (A.interp op).hom f`. -/
@[simp, grind =] theorem evalVal_genericOpTerm {S₀ : AlgSignature H κ} (A : AlgSigma S₀)
    (op : S₀.Op) (f : (S₀.arity op).obj ⟶ A.carrier.obj)
    (h : EvalDefined A f (genericOpTerm S₀ op) := evalDefined_genericOpTerm A op f) :
    evalVal A f (genericOpTerm S₀ op) h = (A.interp op).hom f :=
  (eval_genericOpTerm A op f).evalVal_eq

end GenericEval

section CanonicalAlgebra
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} [Fact lam.IsRegular]
  {H : HornTheory sig lam}

/-- Canonical `inducedSignature T`-algebra structure on `T.obj X` for an enriched monad `T` on
`HornModel H`, interpreting `⟨γ, σ⟩` as `f ↦ (T.map f ≫ T.μ.app X) σ`. -/
@[expose] noncomputable def canonicalAlg (T : Monad (HornModel H)) (hEnr : IsEnrichedMonad T)
    (X : HornModel H) : AlgSigma (inducedSignature T) where
  carrier := T.obj X
  interp op :=
    hEnr.kleisliInternalHom ((presInclusion H lam).obj op.1) X ≫
      ObjectProperty.homMk
        (relEvalProj (T.obj ((presInclusion H lam).obj op.1)).obj (T.obj X).obj op.2)

@[grind =] lemma canonicalAlg_carrier (T : Monad (HornModel H)) (hEnr : IsEnrichedMonad T)
    (X : HornModel H) : (canonicalAlg T hEnr X).carrier = T.obj X := by rfl

@[simp, grind =] lemma canonicalAlg_interp_apply (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) (X : HornModel H) (γ : presSmallModel H lam)
    (σ : T.obj ((presInclusion H lam).obj γ))
    (g : ((presInclusion H lam).obj γ).obj ⟶ (T.obj X).obj) :
    ((canonicalAlg T hEnr X).interp ⟨γ, σ⟩).hom g =
      (T.map (ObjectProperty.homMk g) ≫ T.μ.app X).hom σ := by
  have hk : (hEnr.kleisliInternalHom ((presInclusion H lam).obj γ) X).hom g =
      (T.map (ObjectProperty.homMk g) ≫ T.μ.app X).hom :=
    IsEnrichedMonad.kleisliInternalHom_hom_apply hEnr ((presInclusion H lam).obj γ) X g
  have hcomp : ((canonicalAlg T hEnr X).interp ⟨γ, σ⟩).hom g =
      relEvalProj (T.obj ((presInclusion H lam).obj γ)).obj (T.obj X).obj σ
        ((hEnr.kleisliInternalHom ((presInclusion H lam).obj γ) X).hom g) := rfl
  rw [hcomp, hk]
  rfl

/-- Canonical evaluation identity `f^♯(σ) = f^*(σ)` in `canonicalAlg T hEnr X`. -/
theorem eval_genericOpTerm_canonicalAlg (T : Monad (HornModel H)) (hEnr : IsEnrichedMonad T)
    (X : HornModel H) (γ : presSmallModel H lam) (σ : T.obj ((presInclusion H lam).obj γ))
    (f : (presInclusion H lam).obj γ ⟶ T.obj X) :
    Eval (canonicalAlg T hEnr X) f.hom (genericOpTerm (inducedSignature T) ⟨γ, σ⟩)
      ((T.map f ≫ T.μ.app X).hom σ) := by
  have heq : ((canonicalAlg T hEnr X).interp ⟨γ, σ⟩).hom f.hom =
      (T.map f ≫ T.μ.app X).hom σ :=
    canonicalAlg_interp_apply T hEnr X γ σ f.hom
  exact heq ▸ eval_genericOpTerm (canonicalAlg T hEnr X) ⟨γ, σ⟩ f.hom

/-- Definedness of `genericOpTerm (inducedSignature T) ⟨γ, σ⟩` in `canonicalAlg T hEnr X`. -/
theorem evalDefined_genericOpTerm_canonicalAlg (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) (X : HornModel H) (γ : presSmallModel H lam)
    (σ : T.obj ((presInclusion H lam).obj γ))
    (f : (presInclusion H lam).obj γ ⟶ T.obj X) :
    EvalDefined (canonicalAlg T hEnr X) f.hom (genericOpTerm (inducedSignature T) ⟨γ, σ⟩) :=
  (eval_genericOpTerm_canonicalAlg T hEnr X γ σ f).evalDefined

/-- Value `evalVal` of `genericOpTerm (inducedSignature T) ⟨γ, σ⟩` in `canonicalAlg T hEnr X`. -/
@[simp, grind =] theorem evalVal_genericOpTerm_canonicalAlg (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) (X : HornModel H) (γ : presSmallModel H lam)
    (σ : T.obj ((presInclusion H lam).obj γ)) (f : (presInclusion H lam).obj γ ⟶ T.obj X)
    (h : EvalDefined (canonicalAlg T hEnr X) f.hom (genericOpTerm (inducedSignature T) ⟨γ, σ⟩) :=
      evalDefined_genericOpTerm_canonicalAlg T hEnr X γ σ f) :
    evalVal (canonicalAlg T hEnr X) f.hom (genericOpTerm (inducedSignature T) ⟨γ, σ⟩) h =
      (T.map f ≫ T.μ.app X).hom σ :=
  (eval_genericOpTerm_canonicalAlg T hEnr X γ σ f).evalVal_eq

/-- For any `h : X ⟶ T.obj Y` in `HornModel H`, the Kleisli extension
`T.map h ≫ T.μ.app Y : T.obj X ⟶ T.obj Y` is an `inducedSignature T`-algebra homomorphism
`canonicalAlg T hEnr X ⟶ canonicalAlg T hEnr Y`. -/
@[expose] noncomputable def canonicalKleisliAlgHom (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) {X Y : HornModel H} (h : X ⟶ T.obj Y) :
    canonicalAlg T hEnr X ⟶ canonicalAlg T hEnr Y where
  hom := T.map h ≫ T.μ.app Y
  comm := fun ⟨γ, σ⟩ ↦ by
    ext1; ext g
    let g₀ : ((presInclusion H lam).obj γ).obj ⟶ (T.obj X).obj := g
    have hlhs : ((canonicalAlg T hEnr X).interp ⟨γ, σ⟩ ≫ (T.map h ≫ T.μ.app Y)).hom g =
        (T.map h ≫ T.μ.app Y).hom
          ((T.map (ObjectProperty.homMk g₀) ≫ T.μ.app X).hom σ) := by
      have h1 : ((canonicalAlg T hEnr X).interp ⟨γ, σ⟩ ≫ (T.map h ≫ T.μ.app Y)).hom g =
          (T.map h ≫ T.μ.app Y).hom (((canonicalAlg T hEnr X).interp ⟨γ, σ⟩).hom g₀) := rfl
      exact h1.trans (congrArg (T.map h ≫ T.μ.app Y).hom
        (canonicalAlg_interp_apply T hEnr X γ σ g₀))
    have hrhs : ((hornInternalHom H ((inducedSignature T).arity ⟨γ, σ⟩)).map
        (T.map h ≫ T.μ.app Y) ≫ (canonicalAlg T hEnr Y).interp ⟨γ, σ⟩).hom g =
        (T.map (ObjectProperty.homMk g₀ ≫ (T.map h ≫ T.μ.app Y)) ≫ T.μ.app Y).hom σ := by
      have h1 : ((hornInternalHom H ((inducedSignature T).arity ⟨γ, σ⟩)).map
          (T.map h ≫ T.μ.app Y) ≫ (canonicalAlg T hEnr Y).interp ⟨γ, σ⟩).hom g =
          ((canonicalAlg T hEnr Y).interp ⟨γ, σ⟩).hom
            (g₀ ≫ (T.map h ≫ T.μ.app Y).hom) := rfl
      exact h1.trans (canonicalAlg_interp_apply T hEnr Y γ σ _)
    have hkleisli := DFunLike.congr_fun (congrArg InducedCategory.Hom.hom
      ((KleisliTriple.ofMonad T).ext_comp_ext (ObjectProperty.homMk g₀) h)) σ
    exact hlhs.trans (hkleisli.trans hrhs.symm)

section WithEquality
variable [H.ExpressesEquality]

private lemma mem_edges_eqEdge_of_eval_eq {S₀ : AlgSignature H lam} {A : AlgSigma S₀}
    {V : Type u} {e₀ : V → A} {lhs rhs : Term S₀ V} {a : A}
    (hlhs : Eval A e₀ lhs a) (hrhs : Eval A e₀ rhs a)
    {ψ : RelEdge sig Bool} (hψ : ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H)) :
    ∃ vals : Fin (sig.arity ψ.rel) → A,
      (∀ i, Eval A e₀ ((ψ.map (substPair lhs rhs)).args i) (vals i)) ∧
        (⟨ψ.rel, vals⟩ : RelEdge sig A) ∈ A.carrier.obj.edges := by
  refine ⟨fun _ ↦ a, fun i ↦ ?_, ?_⟩
  · change Eval A e₀ (substPair lhs rhs (ψ.args i)) a
    cases ψ.args i <;> assumption
  · have hrefl := (HornTheory.models_eqEdges_iff_eq H A.carrier a a).2 rfl ψ hψ
    rw [RelStr.models_iff] at hrefl
    have hmap : ψ.map (substPair a a) = (⟨ψ.rel, fun _ ↦ a⟩ : RelEdge sig A) := by
      rcases ψ with ⟨_, _⟩
      exact RelEdge.mk_eq_mk_iff.2 (funext fun i ↦ congrFun (substPair_self a) _)
    rwa [← hmap]

private lemma eq_of_satisfies_eqEdges {S₀ : AlgSignature H lam} {A : AlgSigma S₀}
    {Γ : HornModel H} {v : Γ ⟶ A.carrier} {lhs rhs : Term S₀ Γ} {a₁ a₂ : A}
    (hlhs : Eval A v.hom lhs a₁) (hrhs : Eval A v.hom rhs a₂)
    (hsat : ∀ ⦃ψ : RelEdge sig Bool⦄, ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H) →
      A.Satisfies ⟨Γ, ψ.map (substPair lhs rhs)⟩) : a₁ = a₂ := by
  refine (HornTheory.models_eqEdges_iff_eq H A.carrier a₁ a₂).1 fun ψ hψ ↦ ?_
  rw [RelStr.models_iff]
  obtain ⟨vals, hvals, hedge⟩ := (AlgSigma.satisfies_iff_exists_vals A _).1 (hsat hψ) v
  have hpair (i : Fin (sig.arity ψ.rel)) :
      Eval A v.hom ((ψ.map (substPair lhs rhs)).args i) (substPair a₁ a₂ (ψ.args i)) := by
    change Eval A v.hom (substPair lhs rhs (ψ.args i)) (substPair a₁ a₂ (ψ.args i))
    cases ψ.args i
    · exact hlhs
    · exact hrhs
  have hveq : vals = fun i ↦ substPair a₁ a₂ (ψ.args i) :=
    funext fun i ↦ (hvals i).unique (hpair i)
  have hmap : ψ.map (substPair a₁ a₂) = ⟨ψ.rel, vals⟩ := by
    rcases ψ with ⟨_, _⟩
    exact RelEdge.mk_eq_mk_iff.2 hveq.symm
  rwa [hmap]

/-- Every canonical algebra `canonicalAlg T hEnr X` of an enriched monad `T` on `HornModel H`
satisfies all axioms of `inducedTheory T` and therefore lies in `InducedVariety T`. -/
theorem isModel_canonicalAlg (T : Monad (HornModel H)) (hEnr : IsEnrichedMonad T)
    (X : HornModel H) : (inducedTheory T).IsModel (canonicalAlg T hEnr X) := by
  rw [RelAlgTheory.isModel_iff (inducedTheory T) (canonicalAlg T hEnr X)]
  change ∀ ⦃r : SigmaRelation (inducedSignature T)⦄,
    InducedAxiom T r → (canonicalAlg T hEnr X).Satisfies r
  intro r hr
  cases hr with
  | @relEdge γ e he =>
    rw [AlgSigma.satisfies_iff_exists_vals]; intro m
    refine ⟨fun i ↦ (T.map m ≫ T.μ.app X).hom (e.args i),
      fun i ↦ eval_genericOpTerm_canonicalAlg T hEnr X γ (e.args i) m, ?_⟩
    change e.map (T.map m ≫ T.μ.app X).hom ∈ (T.obj X).obj.edges
    exact (T.map m ≫ T.μ.app X).hom.map_edges he
  | @kleisli δ γ f σ ψ hψ =>
    rw [AlgSigma.satisfies_iff_exists_vals]; intro m
    let Γ := (presInclusion H lam).obj γ
    let mExt : T.obj Γ ⟶ T.obj X := T.map m ≫ T.μ.app X
    let val : T.obj X := (T.map (f ≫ mExt) ≫ T.μ.app X).hom σ
    have hlhs : Eval (canonicalAlg T hEnr X) m.hom
        (genericOpTerm (inducedSignature T) ⟨γ, (T.map f ≫ T.μ.app Γ).hom σ⟩) val := by
      have hcomp : mExt.hom ((T.map f ≫ T.μ.app Γ).hom σ) = val :=
        DFunLike.congr_fun (congrArg InducedCategory.Hom.hom
          ((KleisliTriple.ofMonad T).ext_comp_ext f m)) σ
      exact hcomp ▸ eval_genericOpTerm_canonicalAlg T hEnr X γ ((T.map f ≫ T.μ.app Γ).hom σ) m
    have hrhs : Eval (canonicalAlg T hEnr X) m.hom
        (Term.op ⟨δ, σ⟩ fun d ↦ genericOpTerm (inducedSignature T) ⟨γ, f.hom d⟩) val := by
      let op : (inducedSignature T).Op := ⟨δ, σ⟩
      have heq : ((canonicalAlg T hEnr X).interp op).hom (f ≫ mExt).hom = val :=
        canonicalAlg_interp_apply T hEnr X δ σ (f ≫ mExt).hom
      have hEval : Eval (canonicalAlg T hEnr X) m.hom
          (Term.op op fun d ↦ genericOpTerm (inducedSignature T) ⟨γ, f.hom d⟩)
          (((canonicalAlg T hEnr X).interp op).hom (f ≫ mExt).hom) := by
        let vals : ((inducedSignature T).arity op).obj ⟶ (canonicalAlg T hEnr X).carrier.obj :=
          (f ≫ mExt).hom
        refine Eval.op (A := canonicalAlg T hEnr X) (e₀ := m.hom) op
          (fun d : ((inducedSignature T).arity op).obj ↦
            genericOpTerm (inducedSignature T) ⟨γ, f.hom d⟩)
          vals
          (fun d ↦ eval_genericOpTerm_canonicalAlg T hEnr X γ (f.hom d) m)
          fun _ ha ↦ vals.map_edges ha
      exact heq ▸ hEval
    exact mem_edges_eqEdge_of_eval_eq hlhs hrhs hψ
  | @unit γ x ψ hψ =>
    rw [AlgSigma.satisfies_iff_exists_vals]; intro m
    let Γ := (presInclusion H lam).obj γ
    have hlhs : Eval (canonicalAlg T hEnr X) m.hom
        (genericOpTerm (inducedSignature T) ⟨γ, (T.η.app Γ).hom x⟩) (m.hom x) := by
      have hunit : (T.map m ≫ T.μ.app X).hom ((T.η.app Γ).hom x) = m.hom x :=
        DFunLike.congr_fun (congrArg InducedCategory.Hom.hom
          ((KleisliTriple.ofMonad T).eta_comp_ext m)) x
      exact hunit ▸ eval_genericOpTerm_canonicalAlg T hEnr X γ ((T.η.app Γ).hom x) m
    exact mem_edges_eqEdge_of_eval_eq hlhs (Eval.var x) hψ

/-- Canonical object `T X` viewed in the induced variety `InducedVariety T`. -/
@[expose] noncomputable def canonicalVarietyObj (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) (X : HornModel H) : InducedVariety T :=
  ⟨canonicalAlg T hEnr X, isModel_canonicalAlg T hEnr X⟩

@[simp, grind =] lemma canonicalVarietyObj_obj (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) (X : HornModel H) :
    (canonicalVarietyObj T hEnr X).obj = canonicalAlg T hEnr X := rfl

/-- For any `h : X ⟶ T.obj Y` in `HornModel H`, the Kleisli extension `T.map h ≫ T.μ.app Y` lifts
to a morphism `canonicalVarietyObj T hEnr X ⟶ canonicalVarietyObj T hEnr Y` in
`InducedVariety T`. -/
@[expose] noncomputable def canonicalKleisliHom (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) {X Y : HornModel H} (h : X ⟶ T.obj Y) :
    canonicalVarietyObj T hEnr X ⟶ canonicalVarietyObj T hEnr Y :=
  ObjectProperty.homMk (canonicalKleisliAlgHom T hEnr h)

lemma canonicalKleisliHom_forget_map (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) {X Y : HornModel H} (h : X ⟶ T.obj Y) :
    (Variety.forget (inducedTheory T)).map (canonicalKleisliHom T hEnr h) =
      T.map h ≫ T.μ.app Y := by
  rw [Variety.forget_map]; rfl

/-- Functor `HornModel H ⥤ InducedVariety T` equipping each `X` with
`canonicalVarietyObj T hEnr X` and lifting morphisms via `T.map`. -/
@[expose] noncomputable def canonicalFunctor (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) : HornModel H ⥤ InducedVariety T where
  obj X := canonicalVarietyObj T hEnr X
  map {X Y} g := ObjectProperty.homMk
    { hom := T.map g
      comm := fun op ↦ by
        let op' : (inducedSignature T).Op := op
        have hmap : T.map (g ≫ T.η.app Y) ≫ T.μ.app Y = T.map g := by
          rw [T.map_comp, Category.assoc, T.right_unit Y, Category.comp_id]
        have hc := (canonicalKleisliAlgHom T hEnr (g ≫ T.η.app Y)).comm op'
        dsimp only [canonicalKleisliAlgHom] at hc
        exact hmap ▸ hc }
  map_id X := ObjectProperty.hom_ext _ (AlgSigma.hom_ext (T.map_id X))
  map_comp f g := ObjectProperty.hom_ext _ (AlgSigma.hom_ext (T.map_comp f g))

@[simp, grind =] lemma canonicalFunctor_obj (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) (X : HornModel H) :
    (canonicalFunctor T hEnr).obj X = canonicalVarietyObj T hEnr X := rfl

/-- `canonicalFunctor T hEnr` composed with `Variety.forget (inducedTheory T)` equals the
underlying endofunctor of `T` on the nose. -/
@[simp, grind =] theorem canonicalFunctor_forget (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) :
    canonicalFunctor T hEnr ⋙ Variety.forget (inducedTheory T) =
      (T : HornModel H ⥤ HornModel H) := by rfl

/-! ### 4. Universal Property of Canonical Algebras and Monad–Theory Equivalence -/

/-- Step 1 (small representatives `Γ = (presInclusion H lam).obj γ`): for every
`A : InducedVariety T` and `f : Γ ⟶ (Variety.forget (inducedTheory T)).obj A`, there is a unique
morphism `g : canonicalVarietyObj T hEnr Γ ⟶ A` satisfying `T.η.app Γ ≫ V.map g = f`. -/
theorem existsUnique_hom_canonicalVarietyObj_pres (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) (γ : presSmallModel H lam) (A : InducedVariety T)
    (f : (presInclusion H lam).obj γ ⟶ (Variety.forget (inducedTheory T)).obj A) :
    ∃! g : canonicalVarietyObj T hEnr ((presInclusion H lam).obj γ) ⟶ A,
      T.η.app ((presInclusion H lam).obj γ) ≫
        (Variety.forget (inducedTheory T)).map g = f := by
  let Γ := (presInclusion H lam).obj γ
  let barFun : T.obj Γ → A := fun σ ↦ (A.obj.interp ⟨γ, σ⟩).hom f.hom
  have hA := (RelAlgTheory.isModel_iff (inducedTheory T) A.obj).1 A.property
  have hbase (x : Γ) : barFun ((T.η.app Γ).hom x) = f.hom x :=
    eq_of_satisfies_eqEdges
      (eval_genericOpTerm A.obj ⟨γ, (T.η.app Γ).hom x⟩ f.hom) (Eval.var x)
      fun _ hψ ↦ hA (InducedAxiom.unit γ x hψ)
  have hedges : ∀ ⦃e : RelEdge sig (T.obj Γ)⦄,
      e ∈ (T.obj Γ).obj.edges → e.map barFun ∈ A.obj.carrier.obj.edges := fun e he ↦ by
    obtain ⟨vals, hvals, hedge⟩ :=
      (AlgSigma.satisfies_iff_exists_vals A.obj _).1 (hA (InducedAxiom.relEdge γ he)) f
    have hveq : vals = fun i ↦ barFun (e.args i) :=
      funext fun i ↦ (hvals i).unique (eval_genericOpTerm A.obj ⟨γ, e.args i⟩ f.hom)
    have hmap : e.map barFun = ⟨e.rel, vals⟩ := by
      rcases e with ⟨_, _⟩
      exact RelEdge.mk_eq_mk_iff.2 hveq.symm
    rwa [hmap]
  let barRelHom : (T.obj Γ).obj ⟶ A.obj.carrier.obj := ⟨barFun, hedges⟩
  let barAlgHom : canonicalAlg T hEnr Γ ⟶ A.obj :=
    { hom := ObjectProperty.homMk barRelHom
      comm := fun ⟨δ, τ⟩ ↦ by
        ext1; ext m
        let op : (inducedSignature T).Op := ⟨δ, τ⟩
        let A₀ : AlgSigma (inducedSignature T) := A.obj
        let m₀ : ((inducedSignature T).arity op).obj ⟶ (T.obj Γ).obj := m
        let mHom : (presInclusion H lam).obj δ ⟶ T.obj Γ := ObjectProperty.homMk m₀
        have hlhs : ((canonicalAlg T hEnr Γ).interp op ≫
            ObjectProperty.homMk barRelHom).hom m =
            barFun ((T.map mHom ≫ T.μ.app Γ).hom τ) :=
          congrArg barFun (canonicalAlg_interp_apply T hEnr Γ δ τ m₀)
        have hrhs : ((hornInternalHom H ((inducedSignature T).arity op)).map
            (ObjectProperty.homMk barRelHom) ≫ A₀.interp op).hom m =
            (A₀.interp op).hom (m₀ ≫ barRelHom) := rfl
        let vals : ((inducedSignature T).arity op).obj ⟶ A₀.carrier.obj := m₀ ≫ barRelHom
        have hvals : (⟨⇑vals, fun _ ha ↦ vals.map_edges ha⟩ :
            ((inducedSignature T).arity op).obj ⟶ A₀.carrier.obj) = vals :=
          RelStr.hom_ext fun _ ↦ rfl
        have heval : Eval A₀ f.hom
            (Term.op op fun d ↦ genericOpTerm (inducedSignature T) ⟨γ, m₀ d⟩)
            ((A₀.interp op).hom vals) :=
          hvals ▸ Eval.op (e₀ := f.hom) op
            (fun d ↦ genericOpTerm (inducedSignature T) ⟨γ, m₀ d⟩)
            vals (fun d ↦ eval_genericOpTerm A₀ ⟨γ, m₀ d⟩ f.hom)
            fun _ ha ↦ vals.map_edges ha
        have heq := eq_of_satisfies_eqEdges
          (eval_genericOpTerm A₀ ⟨γ, (T.map mHom ≫ T.μ.app Γ).hom τ⟩ f.hom)
          heval fun _ hψ ↦ hA (InducedAxiom.kleisli δ γ mHom τ hψ)
        exact hlhs.trans (heq.trans hrhs.symm) }
  refine ⟨ObjectProperty.homMk barAlgHom, by ext1; ext x; exact hbase x, fun g hg ↦ ?_⟩
  refine ObjectProperty.hom_ext _ (AlgSigma.hom_ext ?_)
  ext1; ext σ
  let σ' : T.obj Γ := σ
  have hη_id : ((canonicalVarietyObj T hEnr ((presInclusion H lam).obj γ)).obj.interp
      ⟨γ, σ'⟩).hom (T.η.app Γ).hom = σ' := by
    change ((canonicalAlg T hEnr Γ).interp ⟨γ, σ'⟩).hom (T.η.app Γ).hom = σ'
    rw [canonicalAlg_interp_apply]
    have hη_eq : ObjectProperty.homMk (T.η.app Γ).hom = T.η.app Γ := rfl
    rw [hη_eq, T.right_unit Γ]
    rfl
  have hcomm := g.hom.comm_apply ⟨γ, σ'⟩ (T.η.app Γ).hom
  rw [hη_id] at hcomm
  have hfg : (T.η.app Γ).hom ≫ g.hom.hom.hom = f.hom := congrArg InducedCategory.Hom.hom hg
  exact hcomm.trans (congrArg (A.obj.interp ⟨γ, σ'⟩).hom hfg)

/-- Monad unit `T.η` typed directly as a natural transformation
`𝟭 (HornModel H) ⟶ canonicalFunctor T hEnr ⋙ Variety.forget (inducedTheory T)`. -/
private noncomputable def canonicalUnit (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) :
    𝟭 (HornModel H) ⟶ canonicalFunctor T hEnr ⋙ Variety.forget (inducedTheory T) :=
  T.η

private lemma canonicalUnit_naturality {T : Monad (HornModel H)} (hEnr : IsEnrichedMonad T)
    {X Y : HornModel H} (f : X ⟶ Y) :
    f ≫ (canonicalUnit T hEnr).app Y =
      (canonicalUnit T hEnr).app X ≫
        (Variety.forget (inducedTheory T)).map ((canonicalFunctor T hEnr).map f) :=
  (canonicalUnit T hEnr).naturality f

private theorem existsUnique_hom_canonicalFunctorObj_of_isCardinalPresentable
    (T : Monad (HornModel H)) (hEnr : IsEnrichedMonad T) (P : HornModel H)
    [IsCardinalPresentable P lam] (A : InducedVariety T)
    (f : P ⟶ (Variety.forget (inducedTheory T)).obj A) :
    ∃! g : (canonicalFunctor T hEnr).obj P ⟶ A,
      (canonicalUnit T hEnr).app P ≫ (Variety.forget (inducedTheory T)).map g = f := by
  obtain ⟨γ, ⟨e⟩⟩ :=
    exists_iso_presInclusion_obj H lam (isInternallyPresentable_of_isCardinalPresentable H P)
  obtain ⟨g₀, hg₀, huniq₀⟩ := existsUnique_hom_canonicalVarietyObj_pres T hEnr γ A (e.inv ≫ f)
  let ηU := canonicalUnit T hEnr
  let g₀' : (canonicalFunctor T hEnr).obj ((presInclusion H lam).obj γ) ⟶ A := g₀
  have hg₀' : ηU.app ((presInclusion H lam).obj γ) ≫
      (Variety.forget (inducedTheory T)).map g₀' = e.inv ≫ f := hg₀
  refine ⟨(canonicalFunctor T hEnr).map e.hom ≫ g₀', ?_, fun g' hg' ↦ ?_⟩
  · dsimp only
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
      ← canonicalUnit_naturality hEnr e.hom, Category.assoc, hg₀', Iso.hom_inv_id_assoc]
  · let g_inv : canonicalVarietyObj T hEnr ((presInclusion H lam).obj γ) ⟶ A :=
      (canonicalFunctor T hEnr).map e.inv ≫ g'
    have hg'_inv : g_inv = g₀ := by
      refine huniq₀ g_inv ?_
      change ηU.app ((presInclusion H lam).obj γ) ≫
          (Variety.forget (inducedTheory T)).map
            ((canonicalFunctor T hEnr).map e.inv ≫ g') = e.inv ≫ f
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
        ← canonicalUnit_naturality hEnr e.inv, Category.assoc]
      exact congrArg (e.inv ≫ ·) hg'
    calc
      g' = 𝟙 ((canonicalFunctor T hEnr).obj P) ≫ g' := (Category.id_comp g').symm
      _ = ((canonicalFunctor T hEnr).map e.hom ≫ (canonicalFunctor T hEnr).map e.inv) ≫ g' := by
          rw [← CategoryTheory.Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id]
      _ = (canonicalFunctor T hEnr).map e.hom ≫ g₀' := by
          rw [Category.assoc]
          exact congrArg _ hg'_inv

/-- Universal free-algebra property of `canonicalVarietyObj T hEnr P` for every externally
`lam`-presentable object `P : HornModel H`. -/
theorem existsUnique_hom_canonicalVarietyObj_of_isCardinalPresentable (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) (P : HornModel H) [IsCardinalPresentable P lam]
    (A : InducedVariety T) (f : P ⟶ (Variety.forget (inducedTheory T)).obj A) :
    ∃! g : canonicalVarietyObj T hEnr P ⟶ A,
      T.η.app P ≫ (Variety.forget (inducedTheory T)).map g = f :=
  existsUnique_hom_canonicalFunctorObj_of_isCardinalPresentable T hEnr P A f

/-- Step 2 (colimit lifting): when `T` is `lam`-accessible, `canonicalFunctor T hEnr` preserves
all small `lam`-filtered colimits. -/
noncomputable def isColimit_canonicalFunctor_mapCocone (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam]
    {J : Type u} [SmallCategory J] [IsCardinalFiltered J lam]
    {D : J ⥤ HornModel H} {c : Cocone D} (hc : IsColimit c) :
    IsColimit ((canonicalFunctor T hEnr).mapCocone c) := by
  let L := canonicalFunctor T hEnr
  let V := Variety.forget (inducedTheory T)
  have _ : HasColimitsOfShape J (InducedVariety T) :=
    HasCardinalFilteredColimits.hasColimitsOfShape (InducedVariety T) lam J
  have _ := V.preservesColimitsOfShape_of_isCardinalAccessible lam J
  have _ := (T : HornModel H ⥤ HornModel H).preservesColimitsOfShape_of_isCardinalAccessible lam J
  let cV := colimit.cocone (D ⋙ L)
  let hcV := colimit.isColimit (D ⋙ L)
  let φ : cV.pt ⟶ L.obj c.pt := hcV.desc (L.mapCocone c)
  have hcVH : IsColimit (V.mapCocone cV) := isColimitOfPreserves V hcV
  have hcTH : IsColimit (V.mapCocone (L.mapCocone c)) :=
    isColimitOfPreserves (T : HornModel H ⥤ HornModel H) hc
  have hφ_eq : V.map φ = (hcVH.coconePointUniqueUpToIso hcTH).hom :=
    hcVH.uniq (V.mapCocone (L.mapCocone c)) (V.map φ) fun j ↦ by
      change V.map (cV.ι.app j) ≫ V.map φ = V.map (L.map (c.ι.app j))
      rw [← V.map_comp, hcV.fac (L.mapCocone c) j]
      rfl
  have _ : IsIso (V.map φ) := hφ_eq ▸ inferInstance
  have _ : IsIso φ := isIso_of_reflects_iso φ V
  exact IsColimit.ofIsoColimit hcV (Cocone.ext (asIso φ) fun j ↦ hcV.fac (L.mapCocone c) j)

private theorem existsUnique_hom_canonicalFunctorObj (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam]
    (X : HornModel H) (A : InducedVariety T)
    (f : X ⟶ (Variety.forget (inducedTheory T)).obj A) :
    ∃! g : (canonicalFunctor T hEnr).obj X ⟶ A,
      (canonicalUnit T hEnr).app X ≫ (Variety.forget (inducedTheory T)).map g = f := by
  let ηU := canonicalUnit T hEnr
  obtain ⟨J, _, _, ⟨p⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable (HornModel H) lam).exists_colimitsOfShape X
  have hcL : IsColimit ((canonicalFunctor T hEnr).mapCocone p.cocone) :=
    isColimit_canonicalFunctor_mapCocone T hEnr p.isColimit
  have hj (j : J) : ∃! g_j : (canonicalFunctor T hEnr).obj (p.diag.obj j) ⟶ A,
      ηU.app (p.diag.obj j) ≫ (Variety.forget (inducedTheory T)).map g_j =
        p.cocone.ι.app j ≫ f := by
    have _ : IsCardinalPresentable (p.diag.obj j) lam := p.prop_diag_obj j
    exact existsUnique_hom_canonicalFunctorObj_of_isCardinalPresentable T hEnr _ A _
  choose g_j hg_j huniq_j using hj
  let coconeA : Cocone (p.diag ⋙ canonicalFunctor T hEnr) :=
    { pt := A
      ι :=
        { app := g_j
          naturality := fun i j u ↦ by
            dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
              Functor.const_obj_map]
            rw [Category.comp_id]
            refine huniq_j i ((canonicalFunctor T hEnr).map (p.diag.map u) ≫ g_j j) ?_
            dsimp only
            rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
              ← canonicalUnit_naturality hEnr (p.diag.map u), Category.assoc, hg_j j,
              ← Category.assoc, p.cocone.w u] } }
  let g : (canonicalFunctor T hEnr).obj X ⟶ A := hcL.desc coconeA
  refine ⟨g, ?_, fun g' hg' ↦ hcL.hom_ext fun j ↦ ?_⟩
  · refine p.isColimit.hom_ext fun j ↦ ?_
    let ιj : p.diag.obj j ⟶ X := p.cocone.ι.app j
    change (ιj ≫ ηU.app X) ≫ (Variety.forget (inducedTheory T)).map g = ιj ≫ f
    have hfac : (canonicalFunctor T hEnr).map ιj ≫ g = g_j j := hcL.fac coconeA j
    rw [canonicalUnit_naturality hEnr ιj, Category.assoc,
      ← CategoryTheory.Functor.map_comp, hfac]
    exact hg_j j
  · rw [hcL.fac coconeA j]
    let ιj : p.diag.obj j ⟶ X := p.cocone.ι.app j
    refine huniq_j j ((canonicalFunctor T hEnr).map ιj ≫ g') ?_
    dsimp only
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
      ← canonicalUnit_naturality hEnr ιj, Category.assoc]
    exact congrArg (ιj ≫ ·) hg'

/-- Universal free-algebra property of `canonicalVarietyObj T hEnr X` for every `X : HornModel H`
when `T` is an enriched `lam`-accessible monad. -/
theorem existsUnique_hom_canonicalVarietyObj (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam]
    (X : HornModel H) (A : InducedVariety T)
    (f : X ⟶ (Variety.forget (inducedTheory T)).obj A) :
    ∃! g : canonicalVarietyObj T hEnr X ⟶ A,
      T.η.app X ≫ (Variety.forget (inducedTheory T)).map g = f :=
  existsUnique_hom_canonicalFunctorObj T hEnr X A f

private noncomputable def canonicalFreeLift (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam]
    {X : HornModel H} {A : InducedVariety T}
    (f : X ⟶ (Variety.forget (inducedTheory T)).obj A) :
    (canonicalFunctor T hEnr).obj X ⟶ A :=
  Classical.choose (existsUnique_hom_canonicalFunctorObj T hEnr X A f).exists

private lemma canonicalFreeLift_spec (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam]
    {X : HornModel H} {A : InducedVariety T}
    (f : X ⟶ (Variety.forget (inducedTheory T)).obj A) :
    (canonicalUnit T hEnr).app X ≫
        (Variety.forget (inducedTheory T)).map (canonicalFreeLift T hEnr f) = f :=
  Classical.choose_spec (existsUnique_hom_canonicalFunctorObj T hEnr X A f).exists

private lemma canonicalFreeLift_unique (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam]
    {X : HornModel H} {A : InducedVariety T}
    {f : X ⟶ (Variety.forget (inducedTheory T)).obj A}
    {g : (canonicalFunctor T hEnr).obj X ⟶ A}
    (hg : (canonicalUnit T hEnr).app X ≫ (Variety.forget (inducedTheory T)).map g = f) :
    g = canonicalFreeLift T hEnr f := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_hom_canonicalFunctorObj T hEnr X A f
  exact (huniq g hg).trans (huniq (canonicalFreeLift T hEnr f)
    (canonicalFreeLift_spec T hEnr f)).symm

/-- Free–forgetful adjunction `canonicalFunctor T hEnr ⊣ Variety.forget (inducedTheory T)` with
unit `T.η`. -/
noncomputable def canonicalAdjunction (T : Monad (HornModel H)) (hEnr : IsEnrichedMonad T)
    [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam] :
    canonicalFunctor T hEnr ⊣ Variety.forget (inducedTheory T) :=
  let ηU := canonicalUnit T hEnr
  Adjunction.mkOfHomEquiv
    { homEquiv X A :=
        { toFun g := ηU.app X ≫ (Variety.forget (inducedTheory T)).map g
          invFun f := canonicalFreeLift T hEnr f
          left_inv g := (canonicalFreeLift_unique T hEnr rfl).symm
          right_inv f := canonicalFreeLift_spec T hEnr f }
      homEquiv_naturality_left_symm {X' X A} h f := by
        refine (canonicalFreeLift_unique T hEnr ?_).symm
        rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
          ← canonicalUnit_naturality hEnr h, Category.assoc]
        exact congrArg (h ≫ ·) (canonicalFreeLift_spec T hEnr f)
      homEquiv_naturality_right {X A A'} g k := by
        change ηU.app X ≫ (Variety.forget (inducedTheory T)).map (g ≫ k) =
          (ηU.app X ≫ (Variety.forget (inducedTheory T)).map g) ≫
            (Variety.forget (inducedTheory T)).map k
        rw [CategoryTheory.Functor.map_comp, Category.assoc] }

/-- The unit of `canonicalAdjunction T hEnr` equals `T.η` on the nose. -/
@[simp, grind =] theorem canonicalAdjunction_unit (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam] :
    (canonicalAdjunction T hEnr).unit = T.η := by
  ext X : 2
  have h1 : (canonicalAdjunction T hEnr).unit.app X =
      (canonicalUnit T hEnr).app X ≫
        (Variety.forget (inducedTheory T)).map (𝟙 ((canonicalFunctor T hEnr).obj X)) := rfl
  have h2 : (canonicalUnit T hEnr).app X ≫
        (Variety.forget (inducedTheory T)).map (𝟙 ((canonicalFunctor T hEnr).obj X)) =
      (canonicalUnit T hEnr).app X := by
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  exact h1.trans h2

/-- For any `h : X ⟶ T.obj Y`, the transposed morphism under `canonicalAdjunction T hEnr` is
`canonicalKleisliHom T hEnr h`. -/
theorem canonicalAdjunction_homEquiv_symm_canonicalVarietyObj (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam]
    {X Y : HornModel H} (h : X ⟶ T.obj Y) :
    ((canonicalAdjunction T hEnr).homEquiv X (canonicalVarietyObj T hEnr Y)).symm h =
      canonicalKleisliHom T hEnr h := by
  let eqv := (canonicalAdjunction T hEnr).homEquiv X ((canonicalFunctor T hEnr).obj Y)
  let h' : X ⟶ (Variety.forget (inducedTheory T)).obj ((canonicalFunctor T hEnr).obj Y) := h
  refine eqv.injective ?_
  have hlhs : eqv (eqv.symm h') = h' := eqv.apply_symm_apply h'
  have hrhs : eqv (canonicalKleisliHom T hEnr h) =
      (canonicalUnit T hEnr).app X ≫
        (Variety.forget (inducedTheory T)).map (canonicalKleisliHom T hEnr h) := rfl
  have hmap : (canonicalUnit T hEnr).app X ≫
        (Variety.forget (inducedTheory T)).map (canonicalKleisliHom T hEnr h) = h' := by
    have hm : (Variety.forget (inducedTheory T)).map (canonicalKleisliHom T hEnr h) =
        T.map h ≫ T.μ.app Y := canonicalKleisliHom_forget_map T hEnr h
    change T.η.app X ≫ (Variety.forget (inducedTheory T)).map (canonicalKleisliHom T hEnr h) = h
    rw [hm]
    exact (KleisliTriple.ofMonad T).eta_comp_ext h
  exact hlhs.trans (hrhs.trans hmap).symm

/-- The monad induced by `canonicalAdjunction T hEnr` equals `T` on the nose (proved via Kleisli
triple agreement `monad_eq_of_kleisli_eq`). -/
theorem canonicalAdjunction_toMonad_eq (T : Monad (HornModel H)) (hEnr : IsEnrichedMonad T)
    [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam] :
    (canonicalAdjunction T hEnr).toMonad = T := by
  refine monad_eq_of_kleisli_eq ?_
  have hunit (X : HornModel H) :
      (KleisliTriple.ofMonad (canonicalAdjunction T hEnr).toMonad).eta X =
        (KleisliTriple.ofMonad T).eta X := by
    change (canonicalAdjunction T hEnr).unit.app X = T.η.app X
    rw [canonicalAdjunction_unit]
  have hext {X Y : HornModel H} (h : X ⟶ T.obj Y) :
      (KleisliTriple.ofMonad (canonicalAdjunction T hEnr).toMonad).ext h =
        (KleisliTriple.ofMonad T).ext h := by
    let adj := canonicalAdjunction T hEnr
    let h' : X ⟶ (Variety.forget (inducedTheory T)).obj ((canonicalFunctor T hEnr).obj Y) := h
    have hsymm : (canonicalFunctor T hEnr).map h' ≫
        adj.counit.app ((canonicalFunctor T hEnr).obj Y) =
        (adj.homEquiv X ((canonicalFunctor T hEnr).obj Y)).symm h' :=
      (adj.homEquiv_counit X ((canonicalFunctor T hEnr).obj Y) h').symm
    change (Variety.forget (inducedTheory T)).map ((canonicalFunctor T hEnr).map h') ≫
      (Variety.forget (inducedTheory T)).map
        (adj.counit.app ((canonicalFunctor T hEnr).obj Y)) = T.map h ≫ T.μ.app Y
    rw [← CategoryTheory.Functor.map_comp, hsymm]
    exact (congrArg (Variety.forget (inducedTheory T)).map
      (canonicalAdjunction_homEquiv_symm_canonicalVarietyObj T hEnr h)).trans
      (canonicalKleisliHom_forget_map T hEnr h)
  ext : 1
  · rfl
  · exact heq_of_eq (funext hunit)
  · exact heq_of_eq (funext fun X ↦ funext fun Y ↦ funext fun h ↦ hext h)

/-- Canonical monad isomorphism `T ≅ (canonicalAdjunction T hEnr).toMonad` carried by the identity
natural isomorphism on `T`. -/
noncomputable def canonicalAdjunctionToMonadIso (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam] :
    T ≅ (canonicalAdjunction T hEnr).toMonad :=
  eqToIso (canonicalAdjunction_toMonad_eq T hEnr).symm

/-- Natural isomorphism `canonicalFunctor T hEnr ≅ Variety.free (inducedTheory T)` witnessing that
the free `InducedVariety T`-algebra on `X` is given up to canonical isomorphism by `T X`. -/
noncomputable def canonicalFunctorIsoVarietyFree (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam] :
    canonicalFunctor T hEnr ≅ Variety.free (inducedTheory T) :=
  Adjunction.leftAdjointUniq (canonicalAdjunction T hEnr) (Variety.freeAdj (inducedTheory T))

/-- Every enriched `lam`-accessible monad `T` on `HornModel H` is canonically isomorphic as a
monad to the free-algebra monad `freeVarietyMonad (inducedTheory T)` of its induced variety. -/
noncomputable def monadIsoFreeVarietyMonad (T : Monad (HornModel H)) (hEnr : IsEnrichedMonad T)
    [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam] :
    T ≅ freeVarietyMonad (inducedTheory T) :=
  canonicalAdjunctionToMonadIso T hEnr ≪≫
    adjunctionToMonadIso (canonicalAdjunction T hEnr) (Variety.freeAdj (inducedTheory T))

/-- Concrete equivalence `InducedVariety T ≌ T.Algebra` commuting strictly on the nose with the
forgetful functors to `HornModel H`. -/
noncomputable def inducedVarietyEquivMonadAlgebra (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam] :
    InducedVariety T ≌ T.Algebra :=
  (varietyEquivMonadAlgebra (inducedTheory T)).trans
    (Monad.algebraEquivOfIsoMonads (monadIsoFreeVarietyMonad T hEnr).symm)

/-- `inducedVarietyEquivMonadAlgebra T hEnr` commutes strictly with the forgetful functors to
`HornModel H`. -/
@[simp, grind =] theorem inducedVarietyEquivMonadAlgebra_forget (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam] :
    (inducedVarietyEquivMonadAlgebra T hEnr).functor ⋙ T.forget =
      Variety.forget (inducedTheory T) :=
  varietyEquivMonadAlgebra_forget (inducedTheory T)

/-- Concrete equivalence `T.Algebra ≌ InducedVariety T` between Eilenberg–Moore algebras of `T`
and models of the induced relational algebraic theory `inducedTheory T`. -/
noncomputable def monadAlgebraEquivInducedVariety (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam] :
    T.Algebra ≌ InducedVariety T :=
  (inducedVarietyEquivMonadAlgebra T hEnr).symm

/-- `(monadAlgebraEquivInducedVariety T hEnr).inverse` commutes strictly on the nose with the
forgetful functors to `HornModel H`. -/
@[simp, grind =] theorem monadAlgebraEquivInducedVariety_inverse_forget (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam] :
    (monadAlgebraEquivInducedVariety T hEnr).inverse ⋙ T.forget =
      Variety.forget (inducedTheory T) :=
  inducedVarietyEquivMonadAlgebra_forget T hEnr

/-- Natural isomorphism witnessing compatibility of
`(monadAlgebraEquivInducedVariety T hEnr).functor` with the forgetful functors to
`HornModel H`. -/
noncomputable def monadAlgebraEquivInducedVarietyForgetIso (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam] :
    (monadAlgebraEquivInducedVariety T hEnr).functor ⋙ Variety.forget (inducedTheory T) ≅
      T.forget :=
  Functor.isoWhiskerLeft (monadAlgebraEquivInducedVariety T hEnr).functor
      (eqToIso (inducedVarietyEquivMonadAlgebra_forget T hEnr).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (inducedVarietyEquivMonadAlgebra T hEnr).counitIso T.forget ≪≫
    Functor.leftUnitor T.forget

/-- Summary theorem for the monad-to-theory direction: every enriched `lam`-accessible monad `T`
on `HornModel H` (`lam` regular, `H` expressing equality) is presented by a `lam`-ary relational
algebraic theory `Th = inducedTheory T` via a monad isomorphism `T ≅ freeVarietyMonad Th` and a
concrete equivalence `Variety Th ≌ T.Algebra` over `HornModel H`. -/
theorem exists_relAlgTheory_of_enriched_accessible_monad (T : Monad (HornModel H))
    (hEnr : IsEnrichedMonad T) [(T : HornModel H ⥤ HornModel H).IsCardinalAccessible lam] :
    ∃ (Th : RelAlgTheory H lam) (_ : T ≅ freeVarietyMonad Th) (e : Variety Th ≌ T.Algebra),
      e.functor ⋙ T.forget = Variety.forget Th :=
  ⟨inducedTheory T, monadIsoFreeVarietyMonad T hEnr, inducedVarietyEquivMonadAlgebra T hEnr,
    inducedVarietyEquivMonadAlgebra_forget T hEnr⟩

end WithEquality
end CanonicalAlgebra

end Papers.arxiv_2107_03880
end

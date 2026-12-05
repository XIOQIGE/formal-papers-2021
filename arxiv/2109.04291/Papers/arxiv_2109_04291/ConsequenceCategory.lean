module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyuan Ye, "Syntax and Consequence
   Relations -- A Categorical Perspective", arXiv:2109.04291, https://arxiv.org/abs/2109.04291.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2109_04291.AlgebraicSemantics
public import Papers.arxiv_2109_04291.FunctorialConsequence

/-!
# Category of Consequence Relations and Equivalence of Logics

This module formalizes Section 5 ("Category of Consequence Relations", lines 725–845 of
`algebraisation.tex`) of Lingyuan Ye, *Syntax and Consequence Relations — A Categorical
Perspective* (`arXiv:2109.04291`), under standard Lean axioms:

1. **Algebraically induced structural consequence relations**: Bundling `algSupConsequenceRel 𝒦`
   into `algStructuralConsequenceRel 𝒦 : StructuralConsequenceRel (powerEqFunctor S)` and its
   canonical quotient surjection `algClosedTheoriesNatTrans 𝒦`.
2. **The category `QuoCat` of surjections in `Type u ⥤ SupLat.{u}`**: Surjective functorial
   morphisms `q : 𝒜 ↠ ℬ`, commutative-square morphisms `(τ, ρ)`, uniqueness of `ρ` given `τ`,
   and consequence-theoretic lifting criteria (`QuoCat.exists_ρ_iff_entails`).
3. **Functorial image factorizations and faithful representations**: Componentwise transport of
   suplattice image factorizations (`funcImage`, `funcFactorSurj`, `funcFactorInj`), essential
   uniqueness (`funcImageFactorizationIso`), and the equivalence among faithful representations,
   image factorizations, and injectivity/monomorphicity of `ρ` (`QuoCat.Hom.tfae_isFaithfulRep`).
4. **Equivalence of consequence relations**: Bundled equivalences `QuoEquiv` and `ConsequenceEquiv`
   via tuples `(τ, δ, ρ)` with `ρ` an isomorphism, image-factorization criteria (`InducesQuoEquiv`),
   mutual entailment `MutuallyEntails`, and consequence-level characterizations
   (`inducesConsequenceEquiv_iff_left`, `inducesConsequenceEquiv_iff_right`).
5. **Algebraisable logics and benchmarks**: `IsAlgebraisableBy` and `IsAlgebraisable`, negative
   separation witnesses (`not_areEquivalentConsequence_top_botRel`,
   `not_isAlgebraisable_botRel_emptyAlgSignature`), and algebraisability of `boolPropConsequenceRel`
   over `{boolPropMonadAlg}`.

## Main declarations

- `Papers.arxiv_2109_04291.algStructuralConsequenceRel`,
  `Papers.arxiv_2109_04291.algClosedTheoriesNatTrans`
- `Papers.arxiv_2109_04291.QuoCat`, `Papers.arxiv_2109_04291.QuoCat.Hom`,
  `Papers.arxiv_2109_04291.StructuralConsequenceRel.toQuoObj`,
  `Papers.arxiv_2109_04291.QuoCat.toStructuralConsequenceRel`,
  `Papers.arxiv_2109_04291.QuoCat.exists_ρ_iff_entails`
- `Papers.arxiv_2109_04291.funcImage`, `Papers.arxiv_2109_04291.funcFactorSurj`,
  `Papers.arxiv_2109_04291.funcFactorInj`, `Papers.arxiv_2109_04291.IsFuncImageFactorization`,
  `Papers.arxiv_2109_04291.ExhibitsFuncImage`,
  `Papers.arxiv_2109_04291.QuoCat.Hom.IsFaithfulRep`,
  `Papers.arxiv_2109_04291.QuoCat.Hom.tfae_isFaithfulRep`
- `Papers.arxiv_2109_04291.QuoEquiv`, `Papers.arxiv_2109_04291.InducesQuoEquiv`,
  `Papers.arxiv_2109_04291.AreEquivalentQuo`, `Papers.arxiv_2109_04291.ConsequenceEquiv`,
  `Papers.arxiv_2109_04291.InducesConsequenceEquiv`,
  `Papers.arxiv_2109_04291.AreEquivalentConsequence`,
  `Papers.arxiv_2109_04291.StructuralConsequenceRel.MutuallyEntails`
- `Papers.arxiv_2109_04291.IsAlgebraisableBy`, `Papers.arxiv_2109_04291.IsAlgebraisable`,
  `Papers.arxiv_2109_04291.not_isAlgebraisable_botRel_emptyAlgSignature`,
  `Papers.arxiv_2109_04291.isAlgebraisableBy_boolPropConsequenceRel`

## Source correspondence

- Algebraically induced consequence relations (`algebraisation.tex` lines 727–729):
  `algStructuralConsequenceRel`, `algStructuralConsequenceRel_entails_iff`,
  `algClosedTheoriesNatTrans`.
- Category `Quo` of surjections and consequence translation (lines 731–745, reading
  `q_{1,X}^*(y) \le q_{1,X}^*(x)` on line 740): `QuoCat`, `QuoCat.Hom`, `QuoCat.Hom.ext_τ`,
  `QuoCat.Hom.entails_map`, `QuoCat.exists_ρ_iff_entails`, `IsConsequenceTranslation`.
- Functorial image factorization and Lemma 5.1 (`lem:repinj`, lines 764–794): `funcImage`,
  `funcFactorSurj`, `funcFactorInj`, `funcFactorSurj_comp_funcFactorInj`,
  `IsFuncImageFactorization`, `ExhibitsFuncImage`, `funcImageFactorizationIso`,
  `funcImageFactorizationIso_unique`, `QuoCat.Hom.IsFaithfulRep`, `IsFaithfulConsequenceRep`,
  `QuoCat.Hom.isFaithfulRep_iff_isFuncImageFactorization`,
  `QuoCat.Hom.isFuncImageFactorization_iff_isFuncInjection`,
  `QuoCat.Hom.isFaithfulRep_iff_isFuncInjection`, `QuoCat.Hom.isFaithfulRep_iff_mono`,
  `QuoCat.Hom.tfae_isFaithfulRep`.
- Equivalence of consequence relations and Lemma 5.2 (`lem:equivcons`, lines 796–820, reading
  `\delta \cps q_1` on line 818): `QuoEquiv`, `InducesQuoEquiv`, `AreEquivalentQuo`,
  `ConsequenceEquiv`, `InducesConsequenceEquiv`, `AreEquivalentConsequence`,
  `inducesQuoEquiv_iff_left`, `inducesQuoEquiv_iff_right`, `exhibitsFuncImage_and_comp_comm`,
  `inducesQuoEquiv_iff_or`.
- Corollary 5.3 (`cor:equivcons`, lines 823–840): `StructuralConsequenceRel.MutuallyEntails`,
  `QuoCat.mutuallyEntails_toStructuralConsequenceRel_iff`, `inducesQuoEquiv_iff_entails_left`,
  `inducesQuoEquiv_iff_entails_right`, `inducesConsequenceEquiv_iff_left`,
  `inducesConsequenceEquiv_iff_right`.
- Algebraisable logics (line 844): `IsAlgebraisableBy`, `IsAlgebraisable`,
  `not_areEquivalentConsequence_top_botRel`, `not_areEquivalentConsequence_prop_top_botRel`,
  `not_isAlgebraisable_botRel_emptyAlgSignature`, `isAlgebraisableBy_boolPropConsequenceRel`,
  `isAlgebraisable_boolPropConsequenceRel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_04291

open CategoryTheory Order Function Set

universe u

/-! ### Part 1: Algebraically Induced Structural Consequence Relations -/

/-- Structural consequence relation `⊨_𝒦` on `powerEqFunctor S` generated by a subclass
`𝒦 : Set ((syntacticMonad S).Algebra)` of syntactic algebras. -/
def algStructuralConsequenceRel {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) : StructuralConsequenceRel (powerEqFunctor S) where
  comp := algSupConsequenceRel 𝒦
  structural {_ _} f {_ _} h := algSupConsequenceRel_map 𝒦 f h

/-- Component consequence relation of `algStructuralConsequenceRel 𝒦` at `X`. -/
theorem algStructuralConsequenceRel_comp {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u) :
    (algStructuralConsequenceRel 𝒦).comp X = algSupConsequenceRel 𝒦 X := rfl

/-- Entailment in `algStructuralConsequenceRel 𝒦` coincides with `AlgEntails 𝒦 X E F`. -/
@[simp, grind =] theorem algStructuralConsequenceRel_entails_iff {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u) (E F : (powerEqFunctor S).obj X) :
    (algStructuralConsequenceRel 𝒦).Entails X E F ↔ AlgEntails 𝒦 X E F := Iff.rfl

/-- `algStructuralConsequenceRel` is antitone with respect to inclusion of algebra classes. -/
theorem algStructuralConsequenceRel_anti {S : AlgSignature.{u}}
    {𝒦₁ 𝒦₂ : Set ((syntacticMonad S).Algebra)} (h : 𝒦₁ ⊆ 𝒦₂) :
    algStructuralConsequenceRel 𝒦₂ ≤ algStructuralConsequenceRel 𝒦₁ :=
  fun _ _ _ hEnt 𝔸 h𝔸 => hEnt 𝔸 (h h𝔸)

/-- Over the empty class of algebras, `algStructuralConsequenceRel ∅` equals `⊤`. -/
@[simp] theorem algStructuralConsequenceRel_empty (S : AlgSignature.{u}) :
    algStructuralConsequenceRel (∅ : Set ((syntacticMonad S).Algebra)) = ⊤ :=
  le_antisymm le_top fun _ _ _ _ _ h𝔸 => False.elim h𝔸

/-- Canonical closed-theory quotient surjection associated to `algStructuralConsequenceRel 𝒦`. -/
def algClosedTheoriesNatTrans {S : AlgSignature.{u}} (𝒦 : Set ((syntacticMonad S).Algebra)) :
    powerEqFunctor S ⟶ closedTheoriesFunctor (algStructuralConsequenceRel 𝒦) :=
  closedTheoriesNatTrans (algStructuralConsequenceRel 𝒦)

/-- Definitional unfolding of `algClosedTheoriesNatTrans`. -/
theorem algClosedTheoriesNatTrans_def {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) :
    algClosedTheoriesNatTrans 𝒦 = closedTheoriesNatTrans (algStructuralConsequenceRel 𝒦) := rfl

/-- `algClosedTheoriesNatTrans 𝒦` is a functorial surjection in `Type u ⥤ SupLat.{u}`. -/
theorem isFuncSurjection_algClosedTheoriesNatTrans {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) : IsFuncSurjection (algClosedTheoriesNatTrans 𝒦) :=
  isFuncSurjection_closedTheoriesNatTrans (algStructuralConsequenceRel 𝒦)

/-- Categorical epimorphism instance on `algClosedTheoriesNatTrans 𝒦`. -/
instance instEpiAlgClosedTheoriesNatTrans {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) : Epi (algClosedTheoriesNatTrans 𝒦) :=
  instEpiClosedTheoriesNatTrans (algStructuralConsequenceRel 𝒦)

/-! ### Part 2: Category `QuoCat` of Surjections in `Type u ⥤ SupLat.{u}` -/

/-- Bundled objects of the category `Quo` of functorial surjections `q : 𝒜 ↠ ℬ` in
`Type u ⥤ SupLat.{u}`. -/
structure QuoCat : Type (u + 2) where
  /-- Domain functor `𝒜 : Type u ⥤ SupLat.{u}`. -/
  src : Type u ⥤ SupLat.{u}
  /-- Codomain quotient functor `ℬ : Type u ⥤ SupLat.{u}`. -/
  tgt : Type u ⥤ SupLat.{u}
  /-- Underlying surjective natural transformation `q : src ⟶ tgt`. -/
  hom : src ⟶ tgt
  /-- Componentwise surjectivity of `hom`. -/
  surj : IsFuncSurjection hom

namespace QuoCat

/-- Every `q : QuoCat.{u}` has an epimorphic underlying natural transformation `q.hom`. -/
instance instEpiHom (q : QuoCat.{u}) : Epi q.hom := (isFuncSurjection_iff_epi q.hom).mp q.surj

/-- Every component `q.hom.app X` of `q : QuoCat.{u}` is an epimorphism in `SupLat.{u}`. -/
instance instEpiHomApp (q : QuoCat.{u}) (X : Type u) : Epi (q.hom.app X) :=
  (SupLat.epi_iff_surjective (q.hom.app X)).mpr (q.surj X)

/-- Identity surjection `𝟙 𝒜 : 𝒜 ↠ 𝒜` as an object of `QuoCat.{u}`. -/
@[simps]
def idObj (𝒜 : Type u ⥤ SupLat.{u}) : QuoCat.{u} where
  src := 𝒜
  tgt := 𝒜
  hom := 𝟙 𝒜
  surj _ b := ⟨b, rfl⟩

/-- Structural consequence relation on `q.src` induced by `q : QuoCat.{u}`. -/
def toStructuralConsequenceRel (q : QuoCat.{u}) : StructuralConsequenceRel q.src :=
  StructuralConsequenceRel.ofNatTrans q.hom

/-- Definitional unfolding of `QuoCat.toStructuralConsequenceRel`. -/
theorem toStructuralConsequenceRel_def (q : QuoCat.{u}) :
    q.toStructuralConsequenceRel = StructuralConsequenceRel.ofNatTrans q.hom := rfl

/-- Entailment in `q.toStructuralConsequenceRel` holds iff `(q.hom.app X) y ≤ (q.hom.app X) x`. -/
@[simp, grind =] theorem toStructuralConsequenceRel_entails_iff (q : QuoCat.{u})
    (X : Type u) (x y : q.src.obj X) :
    q.toStructuralConsequenceRel.Entails X x y ↔ (q.hom.app X) y ≤ (q.hom.app X) x :=
  StructuralConsequenceRel.ofNatTrans_entails_iff q.hom X x y

/-- `idObj 𝒜` induces `StructuralConsequenceRel.botRel 𝒜`. -/
@[simp] theorem idObj_toStructuralConsequenceRel (𝒜 : Type u ⥤ SupLat.{u}) :
    (idObj 𝒜).toStructuralConsequenceRel = StructuralConsequenceRel.botRel 𝒜 := by
  change StructuralConsequenceRel.ofNatTrans (𝟙 𝒜) = StructuralConsequenceRel.botRel 𝒜
  rw [StructuralConsequenceRel.ext_iff_entails]; intro X x y
  rw [StructuralConsequenceRel.ofNatTrans_entails_iff,
    StructuralConsequenceRel.botRel_entails_iff]; rfl

/-- Isomorphism class of surjections `FuncQuotient q.src` represented by `q : QuoCat.{u}`. -/
def toFuncQuotient (q : QuoCat.{u}) : FuncQuotient q.src := FuncQuotient.mk q.hom q.surj

end QuoCat

/-- Canonical `QuoCat.{u}` object `closedTheoriesNatTrans C : 𝒜 ↠ closedTheoriesFunctor C`. -/
@[simps]
def StructuralConsequenceRel.toQuoObj {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) : QuoCat.{u} where
  src := 𝒜
  tgt := closedTheoriesFunctor C
  hom := closedTheoriesNatTrans C
  surj := isFuncSurjection_closedTheoriesNatTrans C

/-- Recovering `toStructuralConsequenceRel` from `C.toQuoObj` returns `C`. -/
@[simp] theorem StructuralConsequenceRel.toQuoObj_toStructuralConsequenceRel
    {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜) :
    C.toQuoObj.toStructuralConsequenceRel = C :=
  (structuralConsequenceRelEquivFuncQuotient 𝒜).left_inv C

namespace QuoCat

/-- Morphisms in `QuoCat.{u}` from `q₁` to `q₂`: pairs `(τ, ρ)` with `q₁.hom ≫ ρ = τ ≫ q₂.hom`. -/
@[ext]
structure Hom (q₁ q₂ : QuoCat.{u}) : Type (u + 1) where
  /-- Domain translation `τ : q₁.src ⟶ q₂.src`. -/
  τ : q₁.src ⟶ q₂.src
  /-- Induced quotient morphism `ρ : q₁.tgt ⟶ q₂.tgt`. -/
  ρ : q₁.tgt ⟶ q₂.tgt
  /-- Commutativity of `q₁.hom ≫ ρ = τ ≫ q₂.hom`. -/
  comm : q₁.hom ≫ ρ = τ ≫ q₂.hom := by cat_disch

attribute [reassoc] Hom.comm

/-- Large category structure on `QuoCat.{u}` with componentwise composition of squares. -/
instance instLargeCategory : LargeCategory.{u + 1} QuoCat.{u} where
  Hom := Hom
  id q := { τ := 𝟙 q.src, ρ := 𝟙 q.tgt, comm := by rw [Category.comp_id, Category.id_comp] }
  comp f g :=
    { τ := f.τ ≫ g.τ
      ρ := f.ρ ≫ g.ρ
      comm := by rw [← Category.assoc, f.comm, Category.assoc, g.comm, Category.assoc] }
  id_comp f := Hom.ext (Category.id_comp f.τ) (Category.id_comp f.ρ)
  comp_id f := Hom.ext (Category.comp_id f.τ) (Category.comp_id f.ρ)
  assoc f g h := Hom.ext (Category.assoc f.τ g.τ h.τ) (Category.assoc f.ρ g.ρ h.ρ)

/-- Extensionality for morphisms `q₁ ⟶ q₂` in `QuoCat.{u}`. -/
@[ext] theorem hom_ext {q₁ q₂ : QuoCat.{u}} {m₁ m₂ : q₁ ⟶ q₂}
    (hτ : m₁.τ = m₂.τ) (hρ : m₁.ρ = m₂.ρ) : m₁ = m₂ := Hom.ext hτ hρ

/-- Domain component of `𝟙 q` in `QuoCat.{u}`. -/
@[simp, grind =] theorem id_τ (q : QuoCat.{u}) : (𝟙 q : q ⟶ q).τ = 𝟙 q.src := rfl
/-- Codomain component of `𝟙 q` in `QuoCat.{u}`. -/
@[simp, grind =] theorem id_ρ (q : QuoCat.{u}) : (𝟙 q : q ⟶ q).ρ = 𝟙 q.tgt := rfl
/-- Domain component of composition in `QuoCat.{u}`. -/
@[simp, grind =] theorem comp_τ {q₁ q₂ q₃ : QuoCat.{u}} (f : q₁ ⟶ q₂) (g : q₂ ⟶ q₃) :
    (f ≫ g).τ = f.τ ≫ g.τ := rfl
/-- Codomain component of composition in `QuoCat.{u}`. -/
@[simp, grind =] theorem comp_ρ {q₁ q₂ q₃ : QuoCat.{u}} (f : q₁ ⟶ q₂) (g : q₂ ⟶ q₃) :
    (f ≫ g).ρ = f.ρ ≫ g.ρ := rfl

/-- Componentwise commutative square `q₁.hom.app X ≫ m.ρ.app X = m.τ.app X ≫ q₂.hom.app X`. -/
theorem Hom.comm_app {q₁ q₂ : QuoCat.{u}} (m : q₁ ⟶ q₂) (X : Type u) :
    q₁.hom.app X ≫ m.ρ.app X = m.τ.app X ≫ q₂.hom.app X := NatTrans.congr_app m.comm X

/-- Pointwise evaluation `(m.ρ.app X) ((q₁.hom.app X) x) = (q₂.hom.app X) ((m.τ.app X) x)`. -/
theorem Hom.comm_app_apply {q₁ q₂ : QuoCat.{u}} (m : q₁ ⟶ q₂) (X : Type u) (x : q₁.src.obj X) :
    (m.ρ.app X) ((q₁.hom.app X) x) = (q₂.hom.app X) ((m.τ.app X) x) :=
  ConcreteCategory.congr_hom (m.comm_app X) x

/-- Because `q₁.hom` is epimorphic, `ρ` is uniquely determined by `τ` whenever it exists. -/
theorem hom_ρ_unique {q₁ q₂ : QuoCat.{u}} {τ : q₁.src ⟶ q₂.src} {ρ₁ ρ₂ : q₁.tgt ⟶ q₂.tgt}
    (h₁ : q₁.hom ≫ ρ₁ = τ ≫ q₂.hom) (h₂ : q₁.hom ≫ ρ₂ = τ ≫ q₂.hom) : ρ₁ = ρ₂ :=
  (cancel_epi q₁.hom).mp (h₁.trans h₂.symm)

/-- A morphism `(τ, ρ)` in `QuoCat.{u}` is uniquely determined by its domain component `τ`. -/
theorem Hom.ext_τ {q₁ q₂ : QuoCat.{u}} {m₁ m₂ : q₁ ⟶ q₂} (hτ : m₁.τ = m₂.τ) : m₁ = m₂ :=
  hom_ext hτ (hom_ρ_unique m₁.comm (hτ ▸ m₂.comm))

/-- Domain projection functor `QuoCat.{u} ⥤ (Type u ⥤ SupLat.{u})`. -/
@[simps] def srcFunctor : QuoCat.{u} ⥤ Type u ⥤ SupLat.{u} where obj q := q.src; map m := m.τ

/-- `QuoCat.srcFunctor` is faithful. -/
instance instFaithfulSrcFunctor : srcFunctor.{u}.Faithful where map_injective := Hom.ext_τ

/-- Codomain projection functor `QuoCat.{u} ⥤ (Type u ⥤ SupLat.{u})`. -/
@[simps] def tgtFunctor : QuoCat.{u} ⥤ Type u ⥤ SupLat.{u} where obj q := q.tgt; map m := m.ρ

/-- Every morphism `m : q₁ ⟶ q₂` in `QuoCat.{u}` translates consequence entailments along `m.τ`. -/
theorem Hom.entails_map {q₁ q₂ : QuoCat.{u}} (m : q₁ ⟶ q₂) (X : Type u) {x y : q₁.src.obj X}
    (h : q₁.toStructuralConsequenceRel.Entails X x y) :
    q₂.toStructuralConsequenceRel.Entails X ((m.τ.app X) x) ((m.τ.app X) y) := by
  rw [toStructuralConsequenceRel_entails_iff] at h ⊢
  rw [← m.comm_app_apply X y, ← m.comm_app_apply X x]; exact SupLat.hom_monotone (m.ρ.app X) h

private def liftQuotientHom {q₁ q₂ : QuoCat.{u}} (τ : q₁.src ⟶ q₂.src)
    (h : ∀ (X : Type u) (x y : q₁.src.obj X),
      q₁.toStructuralConsequenceRel.Entails X x y →
        q₂.toStructuralConsequenceRel.Entails X ((τ.app X) x) ((τ.app X) y)) :
    q₁.tgt ⟶ q₂.tgt where
  app X := SupLat.ofHom
    { toFun := fun b => (q₂.hom.app X) ((τ.app X) (SupLat.homRightAdj (q₁.hom.app X) b))
      map_sSup' := fun B => by
        let r₁ := SupLat.homRightAdj (q₁.hom.app X)
        let a₁ : q₁.src.obj X := r₁ (sSup B); let a₂ : q₁.src.obj X := sSup (r₁ '' B)
        have hq₁_a₁ : (q₁.hom.app X) a₁ = sSup B :=
          apply_rightAdj_of_surjective (q₁.surj X) (sSup B)
        have hq₁_a₂ : (q₁.hom.app X) a₂ = sSup B := by
          change (q₁.hom.app X) (sSup (r₁ '' B)) = sSup B
          rw [SupLat.hom_map_sSup, Set.image_image]
          have hid : (fun b => (q₁.hom.app X) (r₁ b)) = id :=
            funext fun b => apply_rightAdj_of_surjective (q₁.surj X) b
          rw [hid, Set.image_id]
        have h₁₂ : (q₂.hom.app X) ((τ.app X) a₂) ≤ (q₂.hom.app X) ((τ.app X) a₁) :=
          (toStructuralConsequenceRel_entails_iff q₂ X _ _).mp
            (h X a₁ a₂ ((toStructuralConsequenceRel_entails_iff q₁ X a₁ a₂).mpr
              (hq₁_a₂.trans_le hq₁_a₁.symm.le)))
        have h₂₁ : (q₂.hom.app X) ((τ.app X) a₁) ≤ (q₂.hom.app X) ((τ.app X) a₂) :=
          (toStructuralConsequenceRel_entails_iff q₂ X _ _).mp
            (h X a₂ a₁ ((toStructuralConsequenceRel_entails_iff q₁ X a₂ a₁).mpr
              (hq₁_a₁.trans_le hq₁_a₂.symm.le)))
        change (q₂.hom.app X) ((τ.app X) a₁) =
          sSup ((fun b => (q₂.hom.app X) ((τ.app X) (r₁ b))) '' B)
        rw [le_antisymm h₂₁ h₁₂]; change (q₂.hom.app X) ((τ.app X) (sSup (r₁ '' B))) = _
        rw [SupLat.hom_map_sSup (τ.app X), SupLat.hom_map_sSup (q₂.hom.app X),
          Set.image_image, Set.image_image] }
  naturality {X Y} f := by
    have hcomm : ∀ Z : Type u, ∀ x : q₁.src.obj Z,
        (q₂.hom.app Z) ((τ.app Z) (SupLat.homRightAdj (q₁.hom.app Z) ((q₁.hom.app Z) x))) =
          (q₂.hom.app Z) ((τ.app Z) x) := fun Z x => by
      let rx := SupLat.homRightAdj (q₁.hom.app Z) ((q₁.hom.app Z) x)
      have hqx : (q₁.hom.app Z) rx = (q₁.hom.app Z) x :=
        apply_rightAdj_of_surjective (q₁.surj Z) ((q₁.hom.app Z) x)
      exact le_antisymm
        ((toStructuralConsequenceRel_entails_iff q₂ Z _ _).mp
          (h Z x rx ((toStructuralConsequenceRel_entails_iff q₁ Z x rx).mpr hqx.le)))
        ((toStructuralConsequenceRel_entails_iff q₂ Z _ _).mp
          (h Z rx x ((toStructuralConsequenceRel_entails_iff q₁ Z rx x).mpr hqx.ge)))
    refine (cancel_epi (q₁.hom.app X)).mp ?_; ext x
    change (q₂.hom.app Y) ((τ.app Y)
        (SupLat.homRightAdj (q₁.hom.app Y) ((q₁.tgt.map f) ((q₁.hom.app X) x)))) =
      (q₂.tgt.map f)
        ((q₂.hom.app X) ((τ.app X) (SupLat.homRightAdj (q₁.hom.app X) ((q₁.hom.app X) x))))
    rw [hcomm X x, natTrans_map_app_apply q₁.hom f x, hcomm Y ((q₁.src.map f) x),
      natTrans_map_app_apply q₂.hom f ((τ.app X) x), natTrans_map_app_apply τ f x]

/-- `τ : q₁.src ⟶ q₂.src` extends to a morphism in `QuoCat.{u}` iff `τ` preserves consequence
entailments componentwise. -/
theorem exists_ρ_iff_entails {q₁ q₂ : QuoCat.{u}} (τ : q₁.src ⟶ q₂.src) :
    (∃ ρ : q₁.tgt ⟶ q₂.tgt, q₁.hom ≫ ρ = τ ≫ q₂.hom) ↔
      ∀ (X : Type u) (x y : q₁.src.obj X),
        q₁.toStructuralConsequenceRel.Entails X x y →
          q₂.toStructuralConsequenceRel.Entails X ((τ.app X) x) ((τ.app X) y) := by
  refine ⟨fun ⟨ρ, hcomm⟩ X _ _ hxy => (Hom.mk τ ρ hcomm).entails_map X hxy, fun h => ?_⟩
  refine ⟨liftQuotientHom τ h, ?_⟩; ext X x
  let rx := SupLat.homRightAdj (q₁.hom.app X) ((q₁.hom.app X) x)
  have hqx : (q₁.hom.app X) rx = (q₁.hom.app X) x :=
    apply_rightAdj_of_surjective (q₁.surj X) ((q₁.hom.app X) x)
  exact le_antisymm
    ((toStructuralConsequenceRel_entails_iff q₂ X _ _).mp
      (h X x rx ((toStructuralConsequenceRel_entails_iff q₁ X x rx).mpr hqx.le)))
    ((toStructuralConsequenceRel_entails_iff q₂ X _ _).mp
      (h X rx x ((toStructuralConsequenceRel_entails_iff q₁ X rx x).mpr hqx.ge)))

/-- Unique existence version of `QuoCat.exists_ρ_iff_entails`. -/
theorem existsUnique_ρ_iff_entails {q₁ q₂ : QuoCat.{u}} (τ : q₁.src ⟶ q₂.src) :
    (∃! ρ : q₁.tgt ⟶ q₂.tgt, q₁.hom ≫ ρ = τ ≫ q₂.hom) ↔
      ∀ (X : Type u) (x y : q₁.src.obj X),
        q₁.toStructuralConsequenceRel.Entails X x y →
          q₂.toStructuralConsequenceRel.Entails X ((τ.app X) x) ((τ.app X) y) :=
  ⟨fun ⟨ρ, hcomm, _⟩ => (exists_ρ_iff_entails τ).mp ⟨ρ, hcomm⟩, fun h =>
    let ⟨ρ, hcomm⟩ := (exists_ρ_iff_entails τ).mpr h
    ⟨ρ, hcomm, fun _ hcomm' => hom_ρ_unique hcomm' hcomm⟩⟩

end QuoCat

/-- `τ : 𝒜₁ ⟶ 𝒜₂` is a consequence translation from `C₁` to `C₂` when `x ⊢₁ y` implies
`(τ.app X) x ⊢₂ (τ.app X) y` for all `X` and `x, y : 𝒜₁.obj X`. -/
def IsConsequenceTranslation {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂) (τ : 𝒜₁ ⟶ 𝒜₂) : Prop :=
  ∀ (X : Type u) (x y : 𝒜₁.obj X), C₁.Entails X x y → C₂.Entails X ((τ.app X) x) ((τ.app X) y)

/-- Definitional unfolding of `IsConsequenceTranslation`. -/
theorem isConsequenceTranslation_def {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂) (τ : 𝒜₁ ⟶ 𝒜₂) :
    IsConsequenceTranslation C₁ C₂ τ ↔
      ∀ (X : Type u) (x y : 𝒜₁.obj X),
        C₁.Entails X x y → C₂.Entails X ((τ.app X) x) ((τ.app X) y) := Iff.rfl

/-- `τ : 𝒜₁ ⟶ 𝒜₂` is a consequence translation iff there is a unique `ρ` commuting with
`closedTheoriesNatTrans`. -/
theorem existsUnique_closedTheories_hom_iff_isConsequenceTranslation
    {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}} (C₁ : StructuralConsequenceRel 𝒜₁)
    (C₂ : StructuralConsequenceRel 𝒜₂) (τ : 𝒜₁ ⟶ 𝒜₂) :
    (∃! ρ : closedTheoriesFunctor C₁ ⟶ closedTheoriesFunctor C₂,
        closedTheoriesNatTrans C₁ ≫ ρ = τ ≫ closedTheoriesNatTrans C₂) ↔
      IsConsequenceTranslation C₁ C₂ τ := by
  have hiff := QuoCat.existsUnique_ρ_iff_entails (q₁ := C₁.toQuoObj) (q₂ := C₂.toQuoObj) τ
  dsimp only [StructuralConsequenceRel.toQuoObj_src, StructuralConsequenceRel.toQuoObj_tgt,
    StructuralConsequenceRel.toQuoObj_hom] at hiff
  rwa [StructuralConsequenceRel.toQuoObj_toStructuralConsequenceRel,
    StructuralConsequenceRel.toQuoObj_toStructuralConsequenceRel] at hiff

/-! ### Part 3: Functorial Image Factorization and Faithful Representations -/

/-- A morphism `g : 𝒜 ⟶ ℬ` in `Type u ⥤ SupLat.{u}` is an isomorphism iff it is both a functorial
surjection and a functorial injection. -/
theorem isIso_iff_isFuncSurjection_and_isFuncInjection {𝒜 ℬ : Type u ⥤ SupLat.{u}}
    (g : 𝒜 ⟶ ℬ) : IsIso g ↔ IsFuncSurjection g ∧ IsFuncInjection g := by
  refine ⟨fun _ => ⟨fun X b => ⟨(inv g).app X b,
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id g) X) b⟩, fun X a₁ a₂ ha =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id g) X) a₁).symm.trans
        ((congrArg ((inv g).app X) ha).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id g) X) a₂))⟩, ?_⟩
  rintro ⟨hsurj, hinj⟩
  have _ : ∀ X : Type u, IsIso (g.app X) := fun X =>
    (SupLat.isIso_iff_bijective (g.app X)).mpr ⟨hinj X, hsurj X⟩
  exact NatIso.isIso_of_isIso_app g

/-- Functorial image `funcImage f : Type u ⥤ SupLat.{u}` of `f : 𝒜 ⟶ ℬ`, sending each `X` to
`imageSupLat (f.app X)`. -/
@[simps obj]
def funcImage {𝒜 ℬ : Type u ⥤ SupLat.{u}} (f : 𝒜 ⟶ ℬ) : Type u ⥤ SupLat.{u} where
  obj X := imageSupLat (f.app X)
  map {X Y} g := SupLat.ofHom
    { toFun := fun w => factorSurj (f.app Y) ((𝒜.map g) w.1)
      map_sSup' := fun S => by
        apply factorInj_injective (f.app Y)
        have hcomp : ∀ w : imageSupLat (f.app X),
            factorInj (f.app Y) (factorSurj (f.app Y) ((𝒜.map g) w.1)) =
              (ℬ.map g) (factorInj (f.app X) w) := fun w => by
          change (factorSurj (f.app Y) ≫ factorInj (f.app Y)) ((𝒜.map g) w.1) =
            (ℬ.map g) ((f.app X) w.1)
          rw [factorSurj_comp_factorInj, natTrans_map_app_apply f g w.1]
        rw [hcomp (sSup S), SupLat.hom_map_sSup (factorInj (f.app X)) S,
          SupLat.hom_map_sSup (ℬ.map g) _, SupLat.hom_map_sSup (factorInj (f.app Y)) _,
          Set.image_image, Set.image_image]
        congr 1; ext b; simp only [Set.mem_image]
        exact exists_congr fun w => and_congr_right fun _ => by rw [hcomp w] }
  map_id X := by
    apply SupLat.hom_ext; intro w; apply factorInj_injective (f.app X)
    change (factorSurj (f.app X) ≫ factorInj (f.app X)) ((𝒜.map (𝟙 X)) w.1) =
      factorInj (f.app X) w
    rw [factorSurj_comp_factorInj, 𝒜.map_id, SupLat.id_apply]; rfl
  map_comp {_ Y Z} g₁ g₂ := by
    apply SupLat.hom_ext; intro w; apply factorInj_injective (f.app Z)
    change (factorSurj (f.app Z) ≫ factorInj (f.app Z)) ((𝒜.map (g₁ ≫ g₂)) w.1) =
      (factorSurj (f.app Z) ≫ factorInj (f.app Z))
        ((𝒜.map g₂) (factorSurj (f.app Y) ((𝒜.map g₁) w.1)).1)
    rw [factorSurj_comp_factorInj, 𝒜.map_comp, SupLat.comp_apply,
      ← natTrans_map_app_apply f g₂ ((𝒜.map g₁) w.1),
      ← natTrans_map_app_apply f g₂ (factorSurj (f.app Y) ((𝒜.map g₁) w.1)).1]
    exact congrArg (ℬ.map g₂)
      (ConcreteCategory.congr_hom (factorSurj_comp_factorInj (f.app Y)) ((𝒜.map g₁) w.1)).symm

/-- Morphism action of `funcImage f` along `g : X ⟶ Y`. -/
@[simp, grind =] theorem funcImage_map_apply {𝒜 ℬ : Type u ⥤ SupLat.{u}} (f : 𝒜 ⟶ ℬ)
    {X Y : Type u} (g : X ⟶ Y) (w : (kerClosure (f.app X)).Closeds) :
    (dsimp% (funcImage f).map g w) = factorSurj (f.app Y) ((𝒜.map g) w.1) := rfl

/-- Canonical surjective factor `funcFactorSurj f : 𝒜 ⟶ funcImage f` of `f : 𝒜 ⟶ ℬ`. -/
def funcFactorSurj {𝒜 ℬ : Type u ⥤ SupLat.{u}} (f : 𝒜 ⟶ ℬ) : 𝒜 ⟶ funcImage f where
  app X := factorSurj (f.app X)
  naturality {X Y} g := by
    apply SupLat.hom_ext; intro x; apply factorInj_injective (f.app Y)
    change (factorSurj (f.app Y) ≫ factorInj (f.app Y)) ((𝒜.map g) x) =
      (factorSurj (f.app Y) ≫ factorInj (f.app Y))
        ((𝒜.map g) (factorSurj (f.app X) x).1)
    rw [factorSurj_comp_factorInj, ← natTrans_map_app_apply f g x, ← natTrans_map_app_apply f g _]
    exact congrArg (ℬ.map g)
      (ConcreteCategory.congr_hom (factorSurj_comp_factorInj (f.app X)) x).symm

/-- Component of `funcFactorSurj f` at `X` is `factorSurj (f.app X)`. -/
@[simp, grind =] theorem funcFactorSurj_app {𝒜 ℬ : Type u ⥤ SupLat.{u}} (f : 𝒜 ⟶ ℬ) (X : Type u) :
    (funcFactorSurj f).app X = factorSurj (f.app X) := rfl

/-- `funcFactorSurj f` is a functorial surjection. -/
theorem isFuncSurjection_funcFactorSurj {𝒜 ℬ : Type u ⥤ SupLat.{u}} (f : 𝒜 ⟶ ℬ) :
    IsFuncSurjection (funcFactorSurj f) := fun X => factorSurj_surjective (f.app X)

/-- Categorical epimorphism instance on `funcFactorSurj f`. -/
instance instEpiFuncFactorSurj {𝒜 ℬ : Type u ⥤ SupLat.{u}} (f : 𝒜 ⟶ ℬ) :
    Epi (funcFactorSurj f) :=
  (isFuncSurjection_iff_epi (funcFactorSurj f)).mp (isFuncSurjection_funcFactorSurj f)

/-- Canonical injective factor `funcFactorInj f : funcImage f ⟶ ℬ` of `f : 𝒜 ⟶ ℬ`. -/
def funcFactorInj {𝒜 ℬ : Type u ⥤ SupLat.{u}} (f : 𝒜 ⟶ ℬ) : funcImage f ⟶ ℬ where
  app X := factorInj (f.app X)
  naturality {X Y} g := by
    ext w
    change (factorSurj (f.app Y) ≫ factorInj (f.app Y)) ((𝒜.map g) w.1) =
      (ℬ.map g) ((f.app X) w.1)
    rw [factorSurj_comp_factorInj, natTrans_map_app_apply f g w.1]

/-- Component of `funcFactorInj f` at `X` is `factorInj (f.app X)`. -/
@[simp, grind =] theorem funcFactorInj_app {𝒜 ℬ : Type u ⥤ SupLat.{u}} (f : 𝒜 ⟶ ℬ) (X : Type u) :
    (funcFactorInj f).app X = factorInj (f.app X) := rfl

/-- `funcFactorInj f` is a functorial injection. -/
theorem isFuncInjection_funcFactorInj {𝒜 ℬ : Type u ⥤ SupLat.{u}} (f : 𝒜 ⟶ ℬ) :
    IsFuncInjection (funcFactorInj f) := fun X => factorInj_injective (f.app X)

/-- Categorical monomorphism instance on `funcFactorInj f`. -/
instance instMonoFuncFactorInj {𝒜 ℬ : Type u ⥤ SupLat.{u}} (f : 𝒜 ⟶ ℬ) :
    Mono (funcFactorInj f) :=
  (isFuncInjection_iff_mono (funcFactorInj f)).mp (isFuncInjection_funcFactorInj f)

/-- Functorial image factorization identity `funcFactorSurj f ≫ funcFactorInj f = f`. -/
@[simp, reassoc]
theorem funcFactorSurj_comp_funcFactorInj {𝒜 ℬ : Type u ⥤ SupLat.{u}} (f : 𝒜 ⟶ ℬ) :
    funcFactorSurj f ≫ funcFactorInj f = f := by
  ext X x; exact ConcreteCategory.congr_hom (factorSurj_comp_factorInj (f.app X)) x

/-- `(q, i)` is a functorial image factorization of `f : 𝒜 ⟶ ℬ` when `q` is a functorial
surjection, `i` is a functorial injection, and `q ≫ i = f`. -/
def IsFuncImageFactorization {𝒜 ℐ ℬ : Type u ⥤ SupLat.{u}}
    (q : 𝒜 ⟶ ℐ) (i : ℐ ⟶ ℬ) (f : 𝒜 ⟶ ℬ) : Prop :=
  IsFuncSurjection q ∧ IsFuncInjection i ∧ q ≫ i = f

/-- Definitional unfolding of `IsFuncImageFactorization`. -/
theorem isFuncImageFactorization_def {𝒜 ℐ ℬ : Type u ⥤ SupLat.{u}}
    (q : 𝒜 ⟶ ℐ) (i : ℐ ⟶ ℬ) (f : 𝒜 ⟶ ℬ) :
    IsFuncImageFactorization q i f ↔ IsFuncSurjection q ∧ IsFuncInjection i ∧ q ≫ i = f := Iff.rfl

/-- `(funcFactorSurj f, funcFactorInj f)` is a functorial image factorization of `f`. -/
theorem isFuncImageFactorization_canonical {𝒜 ℬ : Type u ⥤ SupLat.{u}} (f : 𝒜 ⟶ ℬ) :
    IsFuncImageFactorization (funcFactorSurj f) (funcFactorInj f) f :=
  ⟨isFuncSurjection_funcFactorSurj f, isFuncInjection_funcFactorInj f,
    funcFactorSurj_comp_funcFactorInj f⟩

/-- `q : 𝒜 ⟶ ℐ` exhibits `ℐ` as the functorial image of `f : 𝒜 ⟶ ℬ`. -/
def ExhibitsFuncImage {𝒜 ℐ ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℐ) (f : 𝒜 ⟶ ℬ) : Prop :=
  IsFuncSurjection q ∧ ∃ i : ℐ ⟶ ℬ, IsFuncInjection i ∧ q ≫ i = f

/-- Definitional unfolding of `ExhibitsFuncImage`. -/
theorem exhibitsFuncImage_def {𝒜 ℐ ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℐ) (f : 𝒜 ⟶ ℬ) :
    ExhibitsFuncImage q f ↔
      IsFuncSurjection q ∧ ∃ i : ℐ ⟶ ℬ, IsFuncInjection i ∧ q ≫ i = f := Iff.rfl

/-- `ExhibitsFuncImage q f` holds iff `∃ i : ℐ ⟶ ℬ, IsFuncImageFactorization q i f`. -/
theorem exhibitsFuncImage_iff_exists {𝒜 ℐ ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℐ) (f : 𝒜 ⟶ ℬ) :
    ExhibitsFuncImage q f ↔ ∃ i : ℐ ⟶ ℬ, IsFuncImageFactorization q i f :=
  ⟨fun ⟨hq, i, hi, hqi⟩ => ⟨i, hq, hi, hqi⟩, fun ⟨i, hq, hi, hqi⟩ => ⟨hq, i, hi, hqi⟩⟩

/-- `funcFactorSurj f` canonically exhibits `funcImage f` as the image of `f`. -/
theorem exhibitsFuncImage_funcFactorSurj {𝒜 ℬ : Type u ⥤ SupLat.{u}} (f : 𝒜 ⟶ ℬ) :
    ExhibitsFuncImage (funcFactorSurj f) f :=
  ⟨isFuncSurjection_funcFactorSurj f, funcFactorInj f, isFuncInjection_funcFactorInj f,
    funcFactorSurj_comp_funcFactorInj f⟩

/-- Essential uniqueness of functorial image factorizations: any `IsFuncImageFactorization q i f`
admits a natural isomorphism `iso : ℐ ≅ funcImage f` commuting with both triangles. -/
def funcImageFactorizationIso {𝒜 ℐ ℬ : Type u ⥤ SupLat.{u}}
    {q : 𝒜 ⟶ ℐ} {i : ℐ ⟶ ℬ} {f : 𝒜 ⟶ ℬ} (h : IsFuncImageFactorization q i f) :
    {iso : ℐ ≅ funcImage f // q ≫ iso.hom = funcFactorSurj f ∧ iso.hom ≫ funcFactorInj f = i} :=
  let compPkg (X : Type u) :=
    imageFactorization_iso (f.app X) (q.app X) (i.app X) (h.1 X) (h.2.1 X)
      (NatTrans.congr_app h.2.2 X)
  have hqIso : ∀ X : Type u, q.app X ≫ (compPkg X).1.inv = factorSurj (f.app X) := fun X => by
    have h1 : factorSurj (f.app X) ≫ (compPkg X).1.hom = q.app X := (compPkg X).2.1
    refine (cancel_mono (compPkg X).1.hom).mp ?_
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, h1]
  have hiIso : ∀ X : Type u, (compPkg X).1.inv ≫ factorInj (f.app X) = i.app X := fun X => by
    have h2 : (compPkg X).1.hom ≫ i.app X = factorInj (f.app X) := (compPkg X).2.2
    refine (cancel_epi (compPkg X).1.hom).mp ?_
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, h2]
  let appIso : ∀ X : Type u, ℐ.obj X ≅ (funcImage f).obj X := fun X => (compPkg X).1.symm
  ⟨NatIso.ofComponents appIso (by
      intro X Y g
      have : Epi (q.app X) := (SupLat.epi_iff_surjective (q.app X)).mpr (h.1 X)
      refine (cancel_epi (q.app X)).mp ?_
      have hnatSurj : 𝒜.map g ≫ (funcFactorSurj f).app Y =
          (funcFactorSurj f).app X ≫ (funcImage f).map g := (funcFactorSurj f).naturality g
      have hqY : q.app Y ≫ (appIso Y).hom = (funcFactorSurj f).app Y := hqIso Y
      have hqX : q.app X ≫ (appIso X).hom = (funcFactorSurj f).app X := hqIso X
      rw [← Category.assoc, ← q.naturality g, Category.assoc, hqY, hnatSurj, ← hqX,
        Category.assoc]),
    by exact NatTrans.ext (funext hqIso),
    by exact NatTrans.ext (funext hiIso)⟩

/-- Uniqueness of the mediating natural isomorphism `ℐ ≅ funcImage f`. -/
theorem funcImageFactorizationIso_unique {𝒜 ℐ ℬ : Type u ⥤ SupLat.{u}}
    {q : 𝒜 ⟶ ℐ} {i : ℐ ⟶ ℬ} {f : 𝒜 ⟶ ℬ} (h : IsFuncImageFactorization q i f)
    {iso₁ iso₂ : ℐ ≅ funcImage f}
    (h₁ : q ≫ iso₁.hom = funcFactorSurj f) (h₂ : q ≫ iso₂.hom = funcFactorSurj f) :
    iso₁ = iso₂ := by
  have : Epi q := (isFuncSurjection_iff_epi q).mp h.1
  exact Iso.ext ((cancel_epi q).mp (h₁.trans h₂.symm))

/-- Unique existence of the mediating natural isomorphism `ℐ ≅ funcImage f`. -/
theorem existsUnique_funcImageFactorizationIso {𝒜 ℐ ℬ : Type u ⥤ SupLat.{u}}
    {q : 𝒜 ⟶ ℐ} {i : ℐ ⟶ ℬ} {f : 𝒜 ⟶ ℬ} (h : IsFuncImageFactorization q i f) :
    ∃! iso : ℐ ≅ funcImage f,
      q ≫ iso.hom = funcFactorSurj f ∧ iso.hom ≫ funcFactorInj f = i := by
  obtain ⟨iso, htri₁, htri₂⟩ := funcImageFactorizationIso h
  exact ⟨iso, ⟨htri₁, htri₂⟩, fun _ ⟨h₁', _⟩ => funcImageFactorizationIso_unique h h₁' htri₁⟩

namespace QuoCat

/-- A morphism `m : q₁ ⟶ q₂` in `QuoCat.{u}` is a faithful representation when
`x ⊢₁ y ↔ (m.τ.app X) x ⊢₂ (m.τ.app X) y` for all `X` and `x, y : q₁.src.obj X`. -/
def Hom.IsFaithfulRep {q₁ q₂ : QuoCat.{u}} (m : q₁ ⟶ q₂) : Prop :=
  ∀ (X : Type u) (x y : q₁.src.obj X),
    q₁.toStructuralConsequenceRel.Entails X x y ↔
      q₂.toStructuralConsequenceRel.Entails X ((m.τ.app X) x) ((m.τ.app X) y)

/-- Definitional unfolding of `QuoCat.Hom.IsFaithfulRep`. -/
theorem Hom.isFaithfulRep_def {q₁ q₂ : QuoCat.{u}} (m : q₁ ⟶ q₂) :
    m.IsFaithfulRep ↔
      ∀ (X : Type u) (x y : q₁.src.obj X),
        q₁.toStructuralConsequenceRel.Entails X x y ↔
          q₂.toStructuralConsequenceRel.Entails X ((m.τ.app X) x) ((m.τ.app X) y) := Iff.rfl

/-- Identity morphisms in `QuoCat.{u}` are faithful representations. -/
theorem Hom.IsFaithfulRep.id (q : QuoCat.{u}) : (𝟙 q : q ⟶ q).IsFaithfulRep :=
  fun _ _ _ => Iff.rfl

/-- Faithful representations in `QuoCat.{u}` are closed under composition. -/
theorem Hom.IsFaithfulRep.comp {q₁ q₂ q₃ : QuoCat.{u}} {m₁ : q₁ ⟶ q₂} {m₂ : q₂ ⟶ q₃}
    (h₁ : m₁.IsFaithfulRep) (h₂ : m₂.IsFaithfulRep) : (m₁ ≫ m₂).IsFaithfulRep :=
  fun X x y => (h₁ X x y).trans (h₂ X ((m₁.τ.app X) x) ((m₁.τ.app X) y))

/-- For `m : q₁ ⟶ q₂` in `QuoCat.{u}`, `(q₁.hom, m.ρ)` is a functorial image factorization of
`m.τ ≫ q₂.hom` iff `m.ρ` is a functorial injection. -/
theorem Hom.isFuncImageFactorization_iff_isFuncInjection {q₁ q₂ : QuoCat.{u}} (m : q₁ ⟶ q₂) :
    IsFuncImageFactorization q₁.hom m.ρ (m.τ ≫ q₂.hom) ↔ IsFuncInjection m.ρ :=
  ⟨fun h => h.2.1, fun hinj => ⟨q₁.surj, hinj, m.comm⟩⟩

/-- `m : q₁ ⟶ q₂` in `QuoCat.{u}` is a faithful representation iff `m.ρ` is a functorial
injection. -/
theorem Hom.isFaithfulRep_iff_isFuncInjection {q₁ q₂ : QuoCat.{u}} (m : q₁ ⟶ q₂) :
    m.IsFaithfulRep ↔ IsFuncInjection m.ρ := by
  constructor
  · intro hfaith X
    rw [injective_iff_orderEmbedding_of_galoisConnection_left
      (SupLat.galoisConnection_homRightAdj (m.ρ.app X))]
    intro a b; obtain ⟨y, rfl⟩ := q₁.surj X a; obtain ⟨x, rfl⟩ := q₁.surj X b
    refine ⟨fun hle => ?_, fun hle => SupLat.hom_monotone (m.ρ.app X) hle⟩
    rw [m.comm_app_apply X y, m.comm_app_apply X x,
      ← toStructuralConsequenceRel_entails_iff q₂] at hle
    exact (toStructuralConsequenceRel_entails_iff q₁ X x y).mp ((hfaith X x y).mpr hle)
  · intro hinj X x y
    have hemb := (injective_iff_orderEmbedding_of_galoisConnection_left
      (SupLat.galoisConnection_homRightAdj (m.ρ.app X))).mp (hinj X)
    rw [toStructuralConsequenceRel_entails_iff, toStructuralConsequenceRel_entails_iff,
      ← hemb, m.comm_app_apply X y, m.comm_app_apply X x]

/-- `m : q₁ ⟶ q₂` in `QuoCat.{u}` is a faithful representation iff `q₁.hom` and `m.ρ` form a
functorial image factorization of `m.τ ≫ q₂.hom`. -/
theorem Hom.isFaithfulRep_iff_isFuncImageFactorization {q₁ q₂ : QuoCat.{u}} (m : q₁ ⟶ q₂) :
    m.IsFaithfulRep ↔ IsFuncImageFactorization q₁.hom m.ρ (m.τ ≫ q₂.hom) :=
  (m.isFaithfulRep_iff_isFuncInjection).trans (m.isFuncImageFactorization_iff_isFuncInjection).symm

/-- `m : q₁ ⟶ q₂` in `QuoCat.{u}` is a faithful representation iff `m.ρ` is a monomorphism. -/
theorem Hom.isFaithfulRep_iff_mono {q₁ q₂ : QuoCat.{u}} (m : q₁ ⟶ q₂) :
    m.IsFaithfulRep ↔ Mono m.ρ :=
  (m.isFaithfulRep_iff_isFuncInjection).trans (isFuncInjection_iff_mono m.ρ)

/-- Four-way equivalence for `m : q₁ ⟶ q₂` in `QuoCat.{u}` among faithful representation,
functorial image factorization of `m.τ ≫ q₂.hom`, functorial injectivity of `m.ρ`, and `Mono m.ρ`.
-/
theorem Hom.tfae_isFaithfulRep {q₁ q₂ : QuoCat.{u}} (m : q₁ ⟶ q₂) :
    List.TFAE [m.IsFaithfulRep, IsFuncImageFactorization q₁.hom m.ρ (m.τ ≫ q₂.hom),
      IsFuncInjection m.ρ, Mono m.ρ] := by
  have hiff : ∀ r ∈ [m.IsFaithfulRep, IsFuncImageFactorization q₁.hom m.ρ (m.τ ≫ q₂.hom),
      IsFuncInjection m.ρ, Mono m.ρ], r ↔ m.IsFaithfulRep := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Iff.rfl
    · exact m.isFaithfulRep_iff_isFuncImageFactorization.symm
    · exact m.isFaithfulRep_iff_isFuncInjection.symm
    · exact m.isFaithfulRep_iff_mono.symm
  exact fun p hp q hq => (hiff p hp).trans (hiff q hq).symm

/-- `q₁.hom` exhibits `q₁.tgt` as the functorial image of `τ ≫ q₂.hom` iff `τ` faithfully
represents `q₁.toStructuralConsequenceRel` in `q₂.toStructuralConsequenceRel`. -/
theorem exhibitsFuncImage_iff_faithful_entails {q₁ q₂ : QuoCat.{u}} (τ : q₁.src ⟶ q₂.src) :
    ExhibitsFuncImage q₁.hom (τ ≫ q₂.hom) ↔
      ∀ (X : Type u) (x y : q₁.src.obj X),
        q₁.toStructuralConsequenceRel.Entails X x y ↔
          q₂.toStructuralConsequenceRel.Entails X ((τ.app X) x) ((τ.app X) y) := by
  refine ⟨fun ⟨_, ρ, hinj, hcomm⟩ =>
    (Hom.isFaithfulRep_iff_isFuncInjection (Hom.mk τ ρ hcomm)).mpr hinj, fun hfaith => ?_⟩
  obtain ⟨ρ, hcomm⟩ := (exists_ρ_iff_entails τ).mpr fun X x y => (hfaith X x y).mp
  exact ⟨q₁.surj, ρ, (Hom.isFaithfulRep_iff_isFuncInjection (Hom.mk τ ρ hcomm)).mp hfaith, hcomm⟩

end QuoCat

/-- `τ : 𝒜₁ ⟶ 𝒜₂` is a faithful consequence representation of `C₁` in `C₂`. -/
def IsFaithfulConsequenceRep {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂) (τ : 𝒜₁ ⟶ 𝒜₂) : Prop :=
  ∀ (X : Type u) (x y : 𝒜₁.obj X), C₁.Entails X x y ↔ C₂.Entails X ((τ.app X) x) ((τ.app X) y)

/-- Definitional unfolding of `IsFaithfulConsequenceRep`. -/
theorem isFaithfulConsequenceRep_def {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂) (τ : 𝒜₁ ⟶ 𝒜₂) :
    IsFaithfulConsequenceRep C₁ C₂ τ ↔
      ∀ (X : Type u) (x y : 𝒜₁.obj X),
        C₁.Entails X x y ↔ C₂.Entails X ((τ.app X) x) ((τ.app X) y) := Iff.rfl

/-- `τ : 𝒜₁ ⟶ 𝒜₂` faithfully represents `C₁` in `C₂` iff `closedTheoriesNatTrans C₁` exhibits
`closedTheoriesFunctor C₁` as the functorial image of `τ ≫ closedTheoriesNatTrans C₂`. -/
theorem isFaithfulConsequenceRep_iff_exhibitsFuncImage {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂) (τ : 𝒜₁ ⟶ 𝒜₂) :
    IsFaithfulConsequenceRep C₁ C₂ τ ↔
      ExhibitsFuncImage (closedTheoriesNatTrans C₁) (τ ≫ closedTheoriesNatTrans C₂) := by
  have hiff := QuoCat.exhibitsFuncImage_iff_faithful_entails
    (q₁ := C₁.toQuoObj) (q₂ := C₂.toQuoObj) τ
  dsimp only [StructuralConsequenceRel.toQuoObj_src, StructuralConsequenceRel.toQuoObj_hom] at hiff
  rw [StructuralConsequenceRel.toQuoObj_toStructuralConsequenceRel,
    StructuralConsequenceRel.toQuoObj_toStructuralConsequenceRel] at hiff
  exact hiff.symm

/-! ### Part 4: Equivalence of Consequence Relations -/

/-- An equivalence between two quotients `q₁, q₂ : QuoCat.{u}`: back-and-forth translations
`τ : q₁.src ⟶ q₂.src`, `δ : q₂.src ⟶ q₁.src` and an isomorphism `ρ : q₁.tgt ≅ q₂.tgt` such that
`(τ, ρ.hom) : q₁ ⟶ q₂` and `(δ, ρ.inv) : q₂ ⟶ q₁` in `QuoCat.{u}`. -/
structure QuoEquiv (q₁ q₂ : QuoCat.{u}) : Type (u + 1) where
  /-- Forward translation `τ : q₁.src ⟶ q₂.src`. -/
  τ : q₁.src ⟶ q₂.src
  /-- Backward translation `δ : q₂.src ⟶ q₁.src`. -/
  δ : q₂.src ⟶ q₁.src
  /-- Natural isomorphism `ρ : q₁.tgt ≅ q₂.tgt` between quotient functors. -/
  ρ : q₁.tgt ≅ q₂.tgt
  /-- Forward square commutativity `q₁.hom ≫ ρ.hom = τ ≫ q₂.hom`. -/
  comm_hom : q₁.hom ≫ ρ.hom = τ ≫ q₂.hom := by cat_disch
  /-- Backward square commutativity `q₂.hom ≫ ρ.inv = δ ≫ q₁.hom`. -/
  comm_inv : q₂.hom ≫ ρ.inv = δ ≫ q₁.hom := by cat_disch

attribute [reassoc] QuoEquiv.comm_hom QuoEquiv.comm_inv

namespace QuoEquiv

/-- Two `QuoEquiv` witnesses with the same translations `τ` and `δ` are equal. -/
@[ext] theorem ext {q₁ q₂ : QuoCat.{u}} {e₁ e₂ : QuoEquiv q₁ q₂}
    (hτ : e₁.τ = e₂.τ) (hδ : e₁.δ = e₂.δ) : e₁ = e₂ := by
  have hρ : e₁.ρ = e₂.ρ := Iso.ext (QuoCat.hom_ρ_unique e₁.comm_hom (hτ ▸ e₂.comm_hom))
  rcases e₁ with ⟨_, _, _, _, _⟩; rcases e₂ with ⟨_, _, _, _, _⟩
  dsimp at hτ hδ hρ; subst hτ hδ hρ; rfl

/-- Underlying forward `QuoCat` morphism `(e.τ, e.ρ.hom) : q₁ ⟶ q₂`. -/
@[simps]
def toHom {q₁ q₂ : QuoCat.{u}} (e : QuoEquiv q₁ q₂) : q₁ ⟶ q₂ where
  τ := e.τ
  ρ := e.ρ.hom
  comm := e.comm_hom

/-- Underlying backward `QuoCat` morphism `(e.δ, e.ρ.inv) : q₂ ⟶ q₁`. -/
@[simps]
def toInv {q₁ q₂ : QuoCat.{u}} (e : QuoEquiv q₁ q₂) : q₂ ⟶ q₁ where
  τ := e.δ
  ρ := e.ρ.inv
  comm := e.comm_inv

/-- In any `e : QuoEquiv q₁ q₂`, `(e.τ, e.ρ.hom)` is a faithful representation. -/
theorem isFaithfulRep_toHom {q₁ q₂ : QuoCat.{u}} (e : QuoEquiv q₁ q₂) : e.toHom.IsFaithfulRep :=
  (e.toHom.isFaithfulRep_iff_mono).mpr (by dsimp [toHom]; infer_instance)

/-- In any `e : QuoEquiv q₁ q₂`, `(e.δ, e.ρ.inv)` is a faithful representation. -/
theorem isFaithfulRep_toInv {q₁ q₂ : QuoCat.{u}} (e : QuoEquiv q₁ q₂) : e.toInv.IsFaithfulRep :=
  (e.toInv.isFaithfulRep_iff_mono).mpr (by dsimp [toInv]; infer_instance)

/-- Reflexive `QuoEquiv q q`. -/
@[simps]
def refl (q : QuoCat.{u}) : QuoEquiv q q :=
  ⟨𝟙 q.src, 𝟙 q.src, Iso.refl q.tgt,
    by rw [Iso.refl_hom, Category.comp_id, Category.id_comp],
    by rw [Iso.refl_inv, Category.comp_id, Category.id_comp]⟩

/-- Symmetric `QuoEquiv q₂ q₁` obtained by swapping `(τ, δ)` and inverting `ρ`. -/
@[simps]
def symm {q₁ q₂ : QuoCat.{u}} (e : QuoEquiv q₁ q₂) : QuoEquiv q₂ q₁ :=
  ⟨e.δ, e.τ, e.ρ.symm, e.comm_inv, e.comm_hom⟩

/-- Transitive composition `QuoEquiv q₁ q₃` of `e₁ : QuoEquiv q₁ q₂` and `e₂ : QuoEquiv q₂ q₃`. -/
@[simps]
def trans {q₁ q₂ q₃ : QuoCat.{u}} (e₁ : QuoEquiv q₁ q₂) (e₂ : QuoEquiv q₂ q₃) :
    QuoEquiv q₁ q₃ :=
  ⟨e₁.τ ≫ e₂.τ, e₂.δ ≫ e₁.δ, e₁.ρ ≪≫ e₂.ρ,
    by rw [Iso.trans_hom, ← Category.assoc, e₁.comm_hom, Category.assoc, e₂.comm_hom,
      Category.assoc],
    by rw [Iso.trans_inv, ← Category.assoc, e₂.comm_inv, Category.assoc, e₁.comm_inv,
      Category.assoc]⟩

end QuoEquiv

/-- Canonical `QuoEquiv` between any `q : QuoCat.{u}` and `q.toStructuralConsequenceRel.toQuoObj`.
-/
def QuoCat.quoEquivToQuoObj (q : QuoCat.{u}) :
    QuoEquiv q q.toStructuralConsequenceRel.toQuoObj where
  τ := 𝟙 q.src
  δ := 𝟙 q.src
  ρ := surjectionNatIsoClosedTheories q.hom q.surj
  comm_hom := by
    change q.hom ≫ (surjectionNatIsoClosedTheories q.hom q.surj).hom =
      𝟙 q.src ≫ closedTheoriesNatTrans (StructuralConsequenceRel.ofNatTrans q.hom)
    rw [Category.id_comp]; exact comp_surjectionNatIsoClosedTheories_hom q.hom q.surj
  comm_inv := by
    change closedTheoriesNatTrans (StructuralConsequenceRel.ofNatTrans q.hom) ≫
      (surjectionNatIsoClosedTheories q.hom q.surj).inv = 𝟙 q.src ≫ q.hom
    rw [Category.id_comp, ← cancel_mono (surjectionNatIsoClosedTheories q.hom q.surj).hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (comp_surjectionNatIsoClosedTheories_hom q.hom q.surj).symm

/-- `τ : q₁.src ⟶ q₂.src` and `δ : q₂.src ⟶ q₁.src` induce a `QuoEquiv` between `q₁` and `q₂`. -/
def InducesQuoEquiv (q₁ q₂ : QuoCat.{u}) (τ : q₁.src ⟶ q₂.src) (δ : q₂.src ⟶ q₁.src) : Prop :=
  Nonempty {ρ : q₁.tgt ≅ q₂.tgt // q₁.hom ≫ ρ.hom = τ ≫ q₂.hom ∧ q₂.hom ≫ ρ.inv = δ ≫ q₁.hom}

/-- Definitional unfolding of `InducesQuoEquiv`. -/
theorem inducesQuoEquiv_def (q₁ q₂ : QuoCat.{u}) (τ : q₁.src ⟶ q₂.src) (δ : q₂.src ⟶ q₁.src) :
    InducesQuoEquiv q₁ q₂ τ δ ↔
      Nonempty
        {ρ : q₁.tgt ≅ q₂.tgt // q₁.hom ≫ ρ.hom = τ ≫ q₂.hom ∧ q₂.hom ≫ ρ.inv = δ ≫ q₁.hom} :=
  Iff.rfl

/-- `InducesQuoEquiv q₁ q₂ τ δ` holds iff some `e : QuoEquiv q₁ q₂` has `(e.τ, e.δ) = (τ, δ)`. -/
theorem inducesQuoEquiv_iff_exists_quoEquiv (q₁ q₂ : QuoCat.{u}) (τ : q₁.src ⟶ q₂.src)
    (δ : q₂.src ⟶ q₁.src) :
    InducesQuoEquiv q₁ q₂ τ δ ↔ ∃ e : QuoEquiv q₁ q₂, e.τ = τ ∧ e.δ = δ :=
  ⟨fun ⟨⟨ρ, h₁, h₂⟩⟩ => ⟨⟨τ, δ, ρ, h₁, h₂⟩, rfl, rfl⟩,
   fun ⟨e, hτ, hδ⟩ => ⟨⟨e.ρ, hτ ▸ e.comm_hom, hδ ▸ e.comm_inv⟩⟩⟩

/-- Symmetry of `InducesQuoEquiv`. -/
theorem InducesQuoEquiv.symm {q₁ q₂ : QuoCat.{u}} {τ : q₁.src ⟶ q₂.src} {δ : q₂.src ⟶ q₁.src}
    (h : InducesQuoEquiv q₁ q₂ τ δ) : InducesQuoEquiv q₂ q₁ δ τ :=
  let ⟨⟨ρ, h₁, h₂⟩⟩ := h; ⟨⟨ρ.symm, h₂, h₁⟩⟩

/-- Symmetric equivalence `InducesQuoEquiv q₁ q₂ τ δ ↔ InducesQuoEquiv q₂ q₁ δ τ`. -/
theorem inducesQuoEquiv_comm (q₁ q₂ : QuoCat.{u}) (τ : q₁.src ⟶ q₂.src) (δ : q₂.src ⟶ q₁.src) :
    InducesQuoEquiv q₁ q₂ τ δ ↔ InducesQuoEquiv q₂ q₁ δ τ :=
  ⟨InducesQuoEquiv.symm, InducesQuoEquiv.symm⟩

/-- Propositional equivalence relation between objects of `QuoCat.{u}`. -/
def AreEquivalentQuo (q₁ q₂ : QuoCat.{u}) : Prop := Nonempty (QuoEquiv q₁ q₂)

/-- Definitional unfolding of `AreEquivalentQuo`. -/
theorem areEquivalentQuo_def (q₁ q₂ : QuoCat.{u}) :
    AreEquivalentQuo q₁ q₂ ↔ Nonempty (QuoEquiv q₁ q₂) := Iff.rfl

/-- Reflexivity of `AreEquivalentQuo`. -/
theorem AreEquivalentQuo.refl (q : QuoCat.{u}) : AreEquivalentQuo q q := ⟨QuoEquiv.refl q⟩

/-- Symmetry of `AreEquivalentQuo`. -/
theorem AreEquivalentQuo.symm {q₁ q₂ : QuoCat.{u}} (h : AreEquivalentQuo q₁ q₂) :
    AreEquivalentQuo q₂ q₁ := h.map QuoEquiv.symm

/-- Transitivity of `AreEquivalentQuo`. -/
theorem AreEquivalentQuo.trans {q₁ q₂ q₃ : QuoCat.{u}}
    (h₁ : AreEquivalentQuo q₁ q₂) (h₂ : AreEquivalentQuo q₂ q₃) : AreEquivalentQuo q₁ q₃ :=
  Nonempty.map2 QuoEquiv.trans h₁ h₂

/-- `AreEquivalentQuo` is an equivalence relation on `QuoCat.{u}`. -/
theorem equivalence_areEquivalentQuo : Equivalence AreEquivalentQuo.{u} :=
  ⟨AreEquivalentQuo.refl, AreEquivalentQuo.symm, AreEquivalentQuo.trans⟩

/-- Equivalent quotients in `QuoCat.{u}` have naturally isomorphic codomain functors. -/
theorem AreEquivalentQuo.nonempty_tgt_iso {q₁ q₂ : QuoCat.{u}} (h : AreEquivalentQuo q₁ q₂) :
    Nonempty (q₁.tgt ≅ q₂.tgt) := h.map QuoEquiv.ρ

/-- Bundled equivalence between two structural consequence relations `C₁` and `C₂`. -/
abbrev ConsequenceEquiv {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂) : Type (u + 1) :=
  QuoEquiv C₁.toQuoObj C₂.toQuoObj

/-- Reflexive `ConsequenceEquiv C C`. -/
def ConsequenceEquiv.refl {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜) :
    ConsequenceEquiv C C := QuoEquiv.refl C.toQuoObj

/-- Symmetric `ConsequenceEquiv C₂ C₁`. -/
def ConsequenceEquiv.symm {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    {C₁ : StructuralConsequenceRel 𝒜₁} {C₂ : StructuralConsequenceRel 𝒜₂}
    (e : ConsequenceEquiv C₁ C₂) : ConsequenceEquiv C₂ C₁ := QuoEquiv.symm e

/-- Transitive composition of `ConsequenceEquiv`. -/
def ConsequenceEquiv.trans {𝒜₁ 𝒜₂ 𝒜₃ : Type u ⥤ SupLat.{u}}
    {C₁ : StructuralConsequenceRel 𝒜₁} {C₂ : StructuralConsequenceRel 𝒜₂}
    {C₃ : StructuralConsequenceRel 𝒜₃}
    (e₁ : ConsequenceEquiv C₁ C₂) (e₂ : ConsequenceEquiv C₂ C₃) : ConsequenceEquiv C₁ C₃ :=
  QuoEquiv.trans e₁ e₂

/-- `τ : 𝒜₁ ⟶ 𝒜₂` and `δ : 𝒜₂ ⟶ 𝒜₁` induce an equivalence between `C₁` and `C₂`. -/
def InducesConsequenceEquiv {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂)
    (τ : 𝒜₁ ⟶ 𝒜₂) (δ : 𝒜₂ ⟶ 𝒜₁) : Prop :=
  InducesQuoEquiv C₁.toQuoObj C₂.toQuoObj τ δ

/-- Definitional unfolding of `InducesConsequenceEquiv`. -/
theorem inducesConsequenceEquiv_def {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂)
    (τ : 𝒜₁ ⟶ 𝒜₂) (δ : 𝒜₂ ⟶ 𝒜₁) :
    InducesConsequenceEquiv C₁ C₂ τ δ ↔ InducesQuoEquiv C₁.toQuoObj C₂.toQuoObj τ δ := Iff.rfl

/-- Symmetry of `InducesConsequenceEquiv`. -/
theorem inducesConsequenceEquiv_comm {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂)
    (τ : 𝒜₁ ⟶ 𝒜₂) (δ : 𝒜₂ ⟶ 𝒜₁) :
    InducesConsequenceEquiv C₁ C₂ τ δ ↔ InducesConsequenceEquiv C₂ C₁ δ τ :=
  inducesQuoEquiv_comm C₁.toQuoObj C₂.toQuoObj τ δ

/-- Propositional equivalence of structural consequence relations `C₁` and `C₂`. -/
def AreEquivalentConsequence {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂) : Prop :=
  Nonempty (ConsequenceEquiv C₁ C₂)

/-- Definitional unfolding of `AreEquivalentConsequence`. -/
theorem areEquivalentConsequence_def {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂) :
    AreEquivalentConsequence C₁ C₂ ↔ Nonempty (ConsequenceEquiv C₁ C₂) := Iff.rfl

/-- Reflexivity of `AreEquivalentConsequence`. -/
theorem AreEquivalentConsequence.refl {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) : AreEquivalentConsequence C C := ⟨ConsequenceEquiv.refl C⟩

/-- Symmetry of `AreEquivalentConsequence`. -/
theorem AreEquivalentConsequence.symm {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    {C₁ : StructuralConsequenceRel 𝒜₁} {C₂ : StructuralConsequenceRel 𝒜₂}
    (h : AreEquivalentConsequence C₁ C₂) : AreEquivalentConsequence C₂ C₁ :=
  h.map ConsequenceEquiv.symm

/-- Transitivity of `AreEquivalentConsequence`. -/
theorem AreEquivalentConsequence.trans {𝒜₁ 𝒜₂ 𝒜₃ : Type u ⥤ SupLat.{u}}
    {C₁ : StructuralConsequenceRel 𝒜₁} {C₂ : StructuralConsequenceRel 𝒜₂}
    {C₃ : StructuralConsequenceRel 𝒜₃}
    (h₁ : AreEquivalentConsequence C₁ C₂) (h₂ : AreEquivalentConsequence C₂ C₃) :
    AreEquivalentConsequence C₁ C₃ :=
  Nonempty.map2 ConsequenceEquiv.trans h₁ h₂

/-- Two quotients `q₁, q₂ : QuoCat.{u}` are equivalent iff their induced structural consequence
relations are equivalent. -/
theorem areEquivalentQuo_iff_areEquivalentConsequence (q₁ q₂ : QuoCat.{u}) :
    AreEquivalentQuo q₁ q₂ ↔
      AreEquivalentConsequence q₁.toStructuralConsequenceRel q₂.toStructuralConsequenceRel :=
  ⟨fun h => AreEquivalentQuo.trans ⟨q₁.quoEquivToQuoObj.symm⟩
      (AreEquivalentQuo.trans h ⟨q₂.quoEquivToQuoObj⟩),
   fun h => AreEquivalentQuo.trans ⟨q₁.quoEquivToQuoObj⟩
      (AreEquivalentQuo.trans h ⟨q₂.quoEquivToQuoObj.symm⟩)⟩

/-- First image-factorization criterion for `InducesQuoEquiv`: `q₁.hom` exhibits `q₁.tgt` as the
image of `τ ≫ q₂.hom` and `δ ≫ τ ≫ q₂.hom = q₂.hom`. -/
theorem inducesQuoEquiv_iff_left {q₁ q₂ : QuoCat.{u}} (τ : q₁.src ⟶ q₂.src)
    (δ : q₂.src ⟶ q₁.src) :
    InducesQuoEquiv q₁ q₂ τ δ ↔
      ExhibitsFuncImage q₁.hom (τ ≫ q₂.hom) ∧ δ ≫ τ ≫ q₂.hom = q₂.hom := by
  constructor
  · rintro ⟨⟨ρ, hhom, hinv⟩⟩
    refine ⟨⟨q₁.surj, ρ.hom, (isFuncInjection_iff_mono ρ.hom).mpr inferInstance, hhom⟩, ?_⟩
    rw [← hhom, ← Category.assoc, ← hinv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rintro ⟨⟨_, ρ₀, hinj, hcomm⟩, hδτ⟩
    have hsurj : IsFuncSurjection ρ₀ := fun X y => by
      obtain ⟨x, rfl⟩ := q₂.surj X y
      refine ⟨(q₁.hom.app X) ((δ.app X) x), ?_⟩
      calc
        (ρ₀.app X) ((q₁.hom.app X) ((δ.app X) x))
            = (q₁.hom ≫ ρ₀).app X ((δ.app X) x) := rfl
        _ = (τ ≫ q₂.hom).app X ((δ.app X) x) := by rw [hcomm]
        _ = (δ ≫ τ ≫ q₂.hom).app X x := rfl
        _ = (q₂.hom.app X) x := ConcreteCategory.congr_hom (NatTrans.congr_app hδτ X) x
    have : IsIso ρ₀ := (isIso_iff_isFuncSurjection_and_isFuncInjection ρ₀).mpr ⟨hsurj, hinj⟩
    let ρ : q₁.tgt ≅ q₂.tgt := asIso ρ₀
    have hinv : q₂.hom ≫ ρ.inv = δ ≫ q₁.hom :=
      (cancel_mono ρ.hom).mp (by
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
        exact hδτ.symm.trans (congrArg (δ ≫ ·) hcomm.symm))
    exact ⟨⟨ρ, hcomm, hinv⟩⟩

/-- Second image-factorization criterion for `InducesQuoEquiv`: `q₂.hom` exhibits `q₂.tgt` as the
image of `δ ≫ q₁.hom` and `τ ≫ δ ≫ q₁.hom = q₁.hom`. -/
theorem inducesQuoEquiv_iff_right {q₁ q₂ : QuoCat.{u}} (τ : q₁.src ⟶ q₂.src)
    (δ : q₂.src ⟶ q₁.src) :
    InducesQuoEquiv q₁ q₂ τ δ ↔
      ExhibitsFuncImage q₂.hom (δ ≫ q₁.hom) ∧ τ ≫ δ ≫ q₁.hom = q₁.hom :=
  (inducesQuoEquiv_comm q₁ q₂ τ δ).trans (inducesQuoEquiv_iff_left δ τ)

/-- Equivalence between the two asymmetric image-factorization conditions for `(τ, δ)`. -/
theorem exhibitsFuncImage_and_comp_comm {q₁ q₂ : QuoCat.{u}} (τ : q₁.src ⟶ q₂.src)
    (δ : q₂.src ⟶ q₁.src) :
    (ExhibitsFuncImage q₁.hom (τ ≫ q₂.hom) ∧ δ ≫ τ ≫ q₂.hom = q₂.hom) ↔
      (ExhibitsFuncImage q₂.hom (δ ≫ q₁.hom) ∧ τ ≫ δ ≫ q₁.hom = q₁.hom) :=
  (inducesQuoEquiv_iff_left τ δ).symm.trans (inducesQuoEquiv_iff_right τ δ)

/-- Disjunctive image-factorization characterization of `InducesQuoEquiv`: `τ` and `δ` induce an
equivalence iff one of the two image-factorization conditions holds. -/
theorem inducesQuoEquiv_iff_or {q₁ q₂ : QuoCat.{u}} (τ : q₁.src ⟶ q₂.src)
    (δ : q₂.src ⟶ q₁.src) :
    InducesQuoEquiv q₁ q₂ τ δ ↔
      (ExhibitsFuncImage q₁.hom (τ ≫ q₂.hom) ∧ δ ≫ τ ≫ q₂.hom = q₂.hom) ∨
        (ExhibitsFuncImage q₂.hom (δ ≫ q₁.hom) ∧ τ ≫ δ ≫ q₁.hom = q₁.hom) :=
  ⟨fun h => Or.inl ((inducesQuoEquiv_iff_left τ δ).mp h),
   fun h => h.elim (inducesQuoEquiv_iff_left τ δ).mpr (inducesQuoEquiv_iff_right τ δ).mpr⟩

/-- Mutual entailment `x ⊣⊢_X y` under `C : StructuralConsequenceRel 𝒜`. -/
def StructuralConsequenceRel.MutuallyEntails {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) (X : Type u) (x y : 𝒜.obj X) : Prop :=
  C.Entails X x y ∧ C.Entails X y x

namespace StructuralConsequenceRel

/-- Definitional unfolding of `StructuralConsequenceRel.MutuallyEntails`. -/
theorem mutuallyEntails_def {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜)
    (X : Type u) (x y : 𝒜.obj X) :
    C.MutuallyEntails X x y ↔ C.Entails X x y ∧ C.Entails X y x := Iff.rfl

/-- Reflexivity of `MutuallyEntails`. -/
@[simp] theorem mutuallyEntails_refl {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜)
    (X : Type u) (x : 𝒜.obj X) : C.MutuallyEntails X x x := ⟨(C.comp X).refl x, (C.comp X).refl x⟩

/-- Symmetry of `MutuallyEntails`. -/
theorem MutuallyEntails.symm {𝒜 : Type u ⥤ SupLat.{u}} {C : StructuralConsequenceRel 𝒜}
    {X : Type u} {x y : 𝒜.obj X} (h : C.MutuallyEntails X x y) : C.MutuallyEntails X y x :=
  ⟨h.2, h.1⟩

/-- Transitivity of `MutuallyEntails`. -/
theorem MutuallyEntails.trans {𝒜 : Type u ⥤ SupLat.{u}} {C : StructuralConsequenceRel 𝒜}
    {X : Type u} {x y z : 𝒜.obj X}
    (h₁ : C.MutuallyEntails X x y) (h₂ : C.MutuallyEntails X y z) : C.MutuallyEntails X x z :=
  ⟨(C.comp X).trans h₁.1 h₂.1, (C.comp X).trans h₂.2 h₁.2⟩

/-- `x` and `y` mutually entail each other under `C` iff they have the same closure. -/
theorem mutuallyEntails_iff_closure_eq {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜)
    (X : Type u) (x y : 𝒜.obj X) :
    C.MutuallyEntails X x y ↔
      (C.comp X).toClosureOperator x = (C.comp X).toClosureOperator y := by
  let j := (C.comp X).toClosureOperator
  rw [mutuallyEntails_def, entails_def, entails_def, (C.comp X).rel_iff_le_toClosureOperator,
    (C.comp X).rel_iff_le_toClosureOperator]
  exact ⟨fun ⟨hyx, hxy⟩ => le_antisymm
      ((j.monotone hxy).trans_eq (j.idempotent y)) ((j.monotone hyx).trans_eq (j.idempotent x)),
    fun heq => ⟨(j.le_closure y).trans_eq heq.symm, (j.le_closure x).trans_eq heq⟩⟩

end StructuralConsequenceRel

/-- Under `q.toStructuralConsequenceRel`, `x ⊣⊢_X y` holds iff `(q.hom.app X) x = (q.hom.app X) y`.
-/
theorem QuoCat.mutuallyEntails_toStructuralConsequenceRel_iff (q : QuoCat.{u})
    (X : Type u) (x y : q.src.obj X) :
    q.toStructuralConsequenceRel.MutuallyEntails X x y ↔ (q.hom.app X) x = (q.hom.app X) y := by
  rw [StructuralConsequenceRel.mutuallyEntails_def, toStructuralConsequenceRel_entails_iff,
    toStructuralConsequenceRel_entails_iff]
  exact ⟨fun ⟨h₁, h₂⟩ => le_antisymm h₂ h₁, fun h => ⟨h.ge, h.le⟩⟩

/-- `δ ≫ τ ≫ q₂.hom = q₂.hom` iff `z ⊣⊢_X (τ.app X) ((δ.app X) z)` for all `X` and `z`. -/
theorem QuoCat.comp_hom_eq_iff_forall_mutuallyEntails {q₁ q₂ : QuoCat.{u}}
    (τ : q₁.src ⟶ q₂.src) (δ : q₂.src ⟶ q₁.src) :
    δ ≫ τ ≫ q₂.hom = q₂.hom ↔
      ∀ (X : Type u) (z : q₂.src.obj X),
        q₂.toStructuralConsequenceRel.MutuallyEntails X z ((τ.app X) ((δ.app X) z)) :=
  ⟨fun hEq X z => (QuoCat.mutuallyEntails_toStructuralConsequenceRel_iff q₂ X z _).mpr
      (ConcreteCategory.congr_hom (NatTrans.congr_app hEq X) z).symm,
   fun hMut => by
     ext X z
     exact ((QuoCat.mutuallyEntails_toStructuralConsequenceRel_iff q₂ X z _).mp (hMut X z)).symm⟩

/-- First consequence-level characterization of `InducesQuoEquiv`. -/
theorem inducesQuoEquiv_iff_entails_left {q₁ q₂ : QuoCat.{u}} (τ : q₁.src ⟶ q₂.src)
    (δ : q₂.src ⟶ q₁.src) :
    InducesQuoEquiv q₁ q₂ τ δ ↔
      (∀ (X : Type u) (x y : q₁.src.obj X),
        q₁.toStructuralConsequenceRel.Entails X x y ↔
          q₂.toStructuralConsequenceRel.Entails X ((τ.app X) x) ((τ.app X) y)) ∧
      (∀ (X : Type u) (z : q₂.src.obj X),
        q₂.toStructuralConsequenceRel.MutuallyEntails X z ((τ.app X) ((δ.app X) z))) := by
  rw [inducesQuoEquiv_iff_left, QuoCat.exhibitsFuncImage_iff_faithful_entails,
    QuoCat.comp_hom_eq_iff_forall_mutuallyEntails]

/-- Second consequence-level characterization of `InducesQuoEquiv`. -/
theorem inducesQuoEquiv_iff_entails_right {q₁ q₂ : QuoCat.{u}} (τ : q₁.src ⟶ q₂.src)
    (δ : q₂.src ⟶ q₁.src) :
    InducesQuoEquiv q₁ q₂ τ δ ↔
      (∀ (X : Type u) (x y : q₂.src.obj X),
        q₂.toStructuralConsequenceRel.Entails X x y ↔
          q₁.toStructuralConsequenceRel.Entails X ((δ.app X) x) ((δ.app X) y)) ∧
      (∀ (X : Type u) (z : q₁.src.obj X),
        q₁.toStructuralConsequenceRel.MutuallyEntails X z ((δ.app X) ((τ.app X) z))) :=
  (inducesQuoEquiv_comm q₁ q₂ τ δ).trans (inducesQuoEquiv_iff_entails_left δ τ)

/-- First consequence-theoretic characterization of `InducesConsequenceEquiv`. -/
theorem inducesConsequenceEquiv_iff_left {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂)
    (τ : 𝒜₁ ⟶ 𝒜₂) (δ : 𝒜₂ ⟶ 𝒜₁) :
    InducesConsequenceEquiv C₁ C₂ τ δ ↔
      (∀ (X : Type u) (x y : 𝒜₁.obj X),
        C₁.Entails X x y ↔ C₂.Entails X ((τ.app X) x) ((τ.app X) y)) ∧
      (∀ (X : Type u) (z : 𝒜₂.obj X),
        C₂.MutuallyEntails X z ((τ.app X) ((δ.app X) z))) := by
  have h := inducesQuoEquiv_iff_entails_left (q₁ := C₁.toQuoObj) (q₂ := C₂.toQuoObj) τ δ
  dsimp only [StructuralConsequenceRel.toQuoObj_src] at h
  rwa [← inducesConsequenceEquiv_def,
    StructuralConsequenceRel.toQuoObj_toStructuralConsequenceRel,
    StructuralConsequenceRel.toQuoObj_toStructuralConsequenceRel] at h

/-- Second consequence-theoretic characterization of `InducesConsequenceEquiv`. -/
theorem inducesConsequenceEquiv_iff_right {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂)
    (τ : 𝒜₁ ⟶ 𝒜₂) (δ : 𝒜₂ ⟶ 𝒜₁) :
    InducesConsequenceEquiv C₁ C₂ τ δ ↔
      (∀ (X : Type u) (x y : 𝒜₂.obj X),
        C₂.Entails X x y ↔ C₁.Entails X ((δ.app X) x) ((δ.app X) y)) ∧
      (∀ (X : Type u) (z : 𝒜₁.obj X),
        C₁.MutuallyEntails X z ((δ.app X) ((τ.app X) z))) :=
  (inducesConsequenceEquiv_comm C₁ C₂ τ δ).trans (inducesConsequenceEquiv_iff_left C₂ C₁ δ τ)

/-! ### Part 5: Algebraisable Logics and Non-Vacuity Benchmarks -/

/-- `C` on `powerFormulaFunctor S` is *algebraised by* `𝒦 : Set ((syntacticMonad S).Algebra)` when
`C` is equivalent to `algStructuralConsequenceRel 𝒦`. -/
def IsAlgebraisableBy {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S))
    (𝒦 : Set ((syntacticMonad S).Algebra)) : Prop :=
  AreEquivalentConsequence C (algStructuralConsequenceRel 𝒦)

/-- Definitional unfolding of `IsAlgebraisableBy`. -/
theorem isAlgebraisableBy_def {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S))
    (𝒦 : Set ((syntacticMonad S).Algebra)) :
    IsAlgebraisableBy C 𝒦 ↔ AreEquivalentConsequence C (algStructuralConsequenceRel 𝒦) := Iff.rfl

/-- `C` on `powerFormulaFunctor S` is *algebraisable* when algebraised by some class `𝒦`. -/
def IsAlgebraisable {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S)) : Prop :=
  ∃ 𝒦 : Set ((syntacticMonad S).Algebra), IsAlgebraisableBy C 𝒦

/-- Definitional unfolding of `IsAlgebraisable`. -/
theorem isAlgebraisable_def {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S)) :
    IsAlgebraisable C ↔ ∃ 𝒦 : Set ((syntacticMonad S).Algebra), IsAlgebraisableBy C 𝒦 := Iff.rfl

/-- Whenever `𝒜.obj X` is nontrivial for some `X`, `⊤` and `botRel 𝒜` are not equivalent. -/
theorem not_areEquivalentConsequence_top_botRel {𝒜 : Type u ⥤ SupLat.{u}} (X : Type u)
    [Nontrivial (𝒜.obj X)] :
    ¬ AreEquivalentConsequence
        (⊤ : StructuralConsequenceRel 𝒜) (StructuralConsequenceRel.botRel 𝒜) := by
  rintro ⟨e⟩; obtain ⟨a, b, hab⟩ := exists_pair_ne (𝒜.obj X)
  have hClosedA : ((StructuralConsequenceRel.botRel 𝒜).comp X).toClosureOperator.IsClosed a :=
    (((StructuralConsequenceRel.botRel 𝒜).comp X).isClosed_iff_forall_entails_le a).mpr fun _ h => h
  have hClosedB : ((StructuralConsequenceRel.botRel 𝒜).comp X).toClosureOperator.IsClosed b :=
    (((StructuralConsequenceRel.botRel 𝒜).comp X).isClosed_iff_forall_entails_le b).mpr fun _ h => h
  let wa : (closedTheoriesFunctor (StructuralConsequenceRel.botRel 𝒜)).obj X := ⟨a, hClosedA⟩
  let wb : (closedTheoriesFunctor (StructuralConsequenceRel.botRel 𝒜)).obj X := ⟨b, hClosedB⟩
  have hwab : wa ≠ wb := fun h => hab (congrArg Subtype.val h)
  let oe := SupLat.isoToOrderIso (e.ρ.app X)
  have hTopEq : ∀ u v : (closedTheoriesFunctor (⊤ : StructuralConsequenceRel 𝒜)).obj X,
      u = v := fun u v => Subtype.ext <|
    (top_unique ((((⊤ : StructuralConsequenceRel 𝒜).comp X).isClosed_iff_forall_entails_le u.1).mp
      u.2 ⊤ fun _ h => h.elim)).trans
    (top_unique ((((⊤ : StructuralConsequenceRel 𝒜).comp X).isClosed_iff_forall_entails_le v.1).mp
      v.2 ⊤ fun _ h => h.elim)).symm
  exact hwab (oe.symm.injective (hTopEq (oe.symm wa) (oe.symm wb)))

/-- On `powerFormulaFunctor propSignature`, `⊤` and `botRel` are not equivalent. -/
theorem not_areEquivalentConsequence_prop_top_botRel :
    ¬ AreEquivalentConsequence
        (⊤ : StructuralConsequenceRel (powerFormulaFunctor propSignature))
        (StructuralConsequenceRel.botRel (powerFormulaFunctor propSignature)) := by
  have : Nontrivial ((powerFormulaFunctor propSignature).obj PEmpty) :=
    ⟨⟨(∅ : Set (Formula propSignature PEmpty)),
      ({propBot PEmpty} : Set (Formula propSignature PEmpty)),
      fun h => Set.notMem_empty (propBot PEmpty) (h ▸ Set.mem_singleton _)⟩⟩
  exact not_areEquivalentConsequence_top_botRel PEmpty

/-- Non-algebraisability witness: `botRel (powerFormulaFunctor emptyAlgSignature)` is not
algebraisable by any class of algebras `𝒦`. -/
theorem not_isAlgebraisable_botRel_emptyAlgSignature :
    ¬ IsAlgebraisable
        (StructuralConsequenceRel.botRel (powerFormulaFunctor emptyAlgSignature.{u})) := by
  rintro ⟨𝒦, ⟨e⟩⟩
  let X : Type u := PUnit.{u + 1}
  let v₀ : Formula emptyAlgSignature.{u} X := Formula.var PUnit.unit
  have hFormEq : ∀ φ : Formula emptyAlgSignature.{u} X, φ = v₀ := fun φ => by
    cases φ with | var x => cases x; rfl | app op _ => exact op.elim
  let C₀ := StructuralConsequenceRel.botRel (powerFormulaFunctor emptyAlgSignature.{u})
  let bElem := formulaSet (∅ : Set (Formula emptyAlgSignature.{u} X))
  let tElem := formulaSet (Set.univ : Set (Formula emptyAlgSignature.{u} X))
  have hClosedB : (C₀.comp X).toClosureOperator.IsClosed bElem :=
    ((C₀.comp X).isClosed_iff_forall_entails_le bElem).mpr fun _ h => h
  have hClosedT : (C₀.comp X).toClosureOperator.IsClosed tElem :=
    ((C₀.comp X).isClosed_iff_forall_entails_le tElem).mpr fun _ h => h
  let w₀ : (closedTheoriesFunctor C₀).obj X := ⟨bElem, hClosedB⟩
  let w₁ : (closedTheoriesFunctor C₀).obj X := ⟨tElem, hClosedT⟩
  have hw₀₁ : w₀ ≠ w₁ := fun h => by
    have hbt : (∅ : Set (Formula emptyAlgSignature.{u} X)) = Set.univ := congrArg Subtype.val h
    exact Set.notMem_empty v₀ (hbt.symm ▸ Set.mem_univ v₀)
  have hAlgSub : ∀ u₁ u₂ : (closedTheoriesFunctor (algStructuralConsequenceRel 𝒦)).obj X,
      u₁ = u₂ := by
    have hTop : ∀ u : (closedTheoriesFunctor (algStructuralConsequenceRel 𝒦)).obj X,
        (u.1 : (powerEqFunctor emptyAlgSignature.{u}).obj X) = ⊤ := fun u => by
      have huClosed := (((algStructuralConsequenceRel 𝒦).comp X).isClosed_iff_forall_entails_le
        u.1).mp u.2
      have hEntTop : ((algStructuralConsequenceRel 𝒦).comp X).Entails u.1 ⊤ := by
        intro 𝔸 _ val _ ⟨φ, ψ⟩ _
        rw [AlgebraicModel.satisfiesPair_iff, hFormEq φ, hFormEq ψ]
      exact top_unique (huClosed ⊤ hEntTop)
    exact fun u₁ u₂ => Subtype.ext ((hTop u₁).trans (hTop u₂).symm)
  let oe := SupLat.isoToOrderIso (e.ρ.app X)
  exact hw₀₁ (oe.injective (hAlgSub (oe w₀) (oe w₁)))

/-- Propositional bi-implication `(φ → ψ) ∧ (ψ → φ)` in `Formula propSignature X`. -/
def propBiImp {X : Type} (φ ψ : Formula propSignature X) : Formula propSignature X :=
  propConj (propImp φ ψ) (propImp ψ φ)

private theorem propTop_substMap {X Y : Type} (f : X → Y) :
    (propTop X).substMap f = propTop Y :=
  congrArg (Formula.app (S := propSignature) PropOp.top) (funext fun i => Fin.elim0 i)

private theorem propBiImp_substMap {X Y : Type} (f : X → Y) (φ ψ : Formula propSignature X) :
    (propBiImp φ ψ).substMap f = propBiImp (φ.substMap f) (ψ.substMap f) := by
  have himp : ∀ a b : Formula propSignature X,
      (propImp a b).substMap f = propImp (a.substMap f) (b.substMap f) := fun a b =>
    congrArg (Formula.app (S := propSignature) PropOp.imp) (funext fun i => by
      change (if i.1 = 0 then a else b).substMap f = _; split_ifs <;> rfl)
  have hconj : ∀ a b : Formula propSignature X,
      (propConj a b).substMap f = propConj (a.substMap f) (b.substMap f) := fun a b =>
    congrArg (Formula.app (S := propSignature) PropOp.conj) (funext fun i => by
      change (if i.1 = 0 then a else b).substMap f = _; split_ifs <;> rfl)
  exact (hconj (propImp φ ψ) (propImp ψ φ)).trans (by rw [himp, himp]; rfl)

/-- Blok–Pigozzi formula-to-equation translation `φ ↦ (φ, ⊤)` on `propSignature`. -/
def propToEqNatTrans : powerFormulaFunctor propSignature ⟶ powerEqFunctor propSignature where
  app X := SupLat.ofHom
    { toFun := Set.image (fun φ : Formula propSignature X => (φ, propTop X))
      map_sSup' := fun _ => Set.image_sUnion }
  naturality {X Y} f := by
    ext Φ; apply Set.ext; intro (q : Formula propSignature Y × Formula propSignature Y)
    let Φs : Set (Formula propSignature X) := Φ
    change q ∈ (fun ψ : Formula propSignature Y => (ψ, propTop Y)) '' substSet f Φs ↔
      q ∈ substEqSet f ((fun φ : Formula propSignature X => (φ, propTop X)) '' Φs)
    rw [substEqSet_def, substSet_def, Set.image_image, Set.image_image]
    simp only [Set.mem_image, substEqPair_mk, propTop_substMap]

/-- Blok–Pigozzi equation-to-formula translation `(φ, ψ) ↦ propBiImp φ ψ` on `propSignature`. -/
def eqToPropNatTrans : powerEqFunctor propSignature ⟶ powerFormulaFunctor propSignature where
  app X := SupLat.ofHom
    { toFun := Set.image (fun p : Formula propSignature X × Formula propSignature X =>
        propBiImp p.1 p.2)
      map_sSup' := fun _ => Set.image_sUnion }
  naturality {X Y} f := by
    ext E; apply Set.ext; intro (ψ : Formula propSignature Y)
    let Es : Set (Formula propSignature X × Formula propSignature X) := E
    change ψ ∈ (fun q : Formula propSignature Y × Formula propSignature Y =>
        propBiImp q.1 q.2) '' substEqSet f Es ↔
      ψ ∈ substSet f ((fun p : Formula propSignature X × Formula propSignature X =>
        propBiImp p.1 p.2) '' Es)
    rw [substEqSet_def, substSet_def, Set.image_image, Set.image_image]
    simp only [Set.mem_image, substEqPair_fst, substEqPair_snd, propBiImp_substMap]

private theorem boolPropMonadAlg_satisfiesPair_iff {X : Type} (v : X → Bool)
    (p : Formula propSignature X × Formula propSignature X) :
    (AlgebraicModel.mk boolPropMonadAlg v).SatisfiesPair p ↔
      boolPropAlg.evalWith v p.1 = boolPropAlg.evalWith v p.2 := by
  rw [AlgebraicModel.satisfiesPair_iff]
  exact Eq.congr ((AlgebraicModel.mk boolPropMonadAlg v).eval_eq_evalWith p.1)
    ((AlgebraicModel.mk boolPropMonadAlg v).eval_eq_evalWith p.2)

private theorem boolPropMonadAlg_satisfiesPair_top_iff {X : Type} (v : X → Bool)
    (φ : Formula propSignature X) :
    (AlgebraicModel.mk boolPropMonadAlg v).SatisfiesPair (φ, propTop X) ↔
      boolPropAlg.evalWith v φ = true :=
  (boolPropMonadAlg_satisfiesPair_iff v (φ, propTop X)).trans
    (Eq.congr rfl (boolPropAlg_evalWith_top v))

private theorem boolPropAlg_evalWith_biImp_eq_true_iff {X : Type} (v : X → Bool)
    (φ ψ : Formula propSignature X) :
    boolPropAlg.evalWith v (propBiImp φ ψ) = true ↔
      boolPropAlg.evalWith v φ = boolPropAlg.evalWith v ψ := by
  change boolPropAlg.evalWith v (propConj (propImp φ ψ) (propImp ψ φ)) = true ↔ _
  rw [boolPropAlg_evalWith_conj, boolPropAlg_evalWith_imp, boolPropAlg_evalWith_imp]
  cases boolPropAlg.evalWith v φ <;> cases boolPropAlg.evalWith v ψ <;> simp

/-- `propToEqNatTrans` and `eqToPropNatTrans` induce an equivalence between
`boolPropConsequenceRel` and `algStructuralConsequenceRel {boolPropMonadAlg}`. -/
theorem inducesConsequenceEquiv_boolProp_alg :
    InducesConsequenceEquiv boolPropConsequenceRel
      (algStructuralConsequenceRel {boolPropMonadAlg}) propToEqNatTrans eqToPropNatTrans := by
  rw [inducesConsequenceEquiv_iff_left]
  refine ⟨fun X Φ Ψ => ?_, fun X E => ?_⟩
  · let Φs : Set (Formula propSignature X) := Φ
    let Ψs : Set (Formula propSignature X) := Ψ
    rw [algStructuralConsequenceRel_entails_iff]
    constructor
    · intro hEnt 𝔸 h𝔸 v hSatΦ
      rcases Set.mem_singleton_iff.mp h𝔸 with rfl
      let vB : X → Bool := v
      have hvΦ : ∀ φ ∈ Φs, boolPropAlg.evalWith vB φ = true := fun φ hφ => by
        have hmem : (φ, propTop X) ∈
            ((fun ψ : Formula propSignature X => (ψ, propTop X)) '' Φs) := ⟨φ, hφ, rfl⟩
        exact (boolPropMonadAlg_satisfiesPair_top_iff vB φ).mp (hSatΦ (φ, propTop X) hmem)
      intro (q : Formula propSignature X × Formula propSignature X) hq
      have hq' : q ∈ (fun ψ : Formula propSignature X => (ψ, propTop X)) '' Ψs := hq
      rcases hq' with ⟨ψ, hψ, rfl⟩
      exact (boolPropMonadAlg_satisfiesPair_top_iff vB ψ).mpr (hEnt vB hvΦ ψ hψ)
    · intro hAlg v hvΦ ψ hψ
      have hSatΦ : (AlgebraicModel.mk boolPropMonadAlg v).SatisfiesSet
          ((propToEqNatTrans.app X) Φ) := by
        intro (q : Formula propSignature X × Formula propSignature X) hq
        have hq' : q ∈ (fun φ : Formula propSignature X => (φ, propTop X)) '' Φs := hq
        rcases hq' with ⟨φ, hφ, rfl⟩
        exact (boolPropMonadAlg_satisfiesPair_top_iff v φ).mpr (hvΦ φ hφ)
      have hmemΨ : (ψ, propTop X) ∈
          ((fun φ : Formula propSignature X => (φ, propTop X)) '' Ψs) := ⟨ψ, hψ, rfl⟩
      have hp := hAlg boolPropMonadAlg (Set.mem_singleton _) v hSatΦ (ψ, propTop X) hmemΨ
      exact (boolPropMonadAlg_satisfiesPair_top_iff v ψ).mp hp
  · let Es : Set (Formula propSignature X × Formula propSignature X) := E
    rw [StructuralConsequenceRel.mutuallyEntails_def, algStructuralConsequenceRel_entails_iff,
      algStructuralConsequenceRel_entails_iff]
    refine ⟨fun 𝔸 h𝔸 v hSatE => ?_, fun 𝔸 h𝔸 v hSatImg => ?_⟩
    · rcases Set.mem_singleton_iff.mp h𝔸 with rfl
      let vB : X → Bool := v
      intro (q : Formula propSignature X × Formula propSignature X) hq
      have hq' : q ∈ (fun φ : Formula propSignature X => (φ, propTop X)) ''
          ((fun p : Formula propSignature X × Formula propSignature X =>
            propBiImp p.1 p.2) '' Es) := hq
      rcases hq' with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [boolPropMonadAlg_satisfiesPair_top_iff vB, boolPropAlg_evalWith_biImp_eq_true_iff]
      exact (boolPropMonadAlg_satisfiesPair_iff vB p).mp (hSatE p hp)
    · rcases Set.mem_singleton_iff.mp h𝔸 with rfl
      let vB : X → Bool := v
      intro (p : Formula propSignature X × Formula propSignature X) hp
      have hpE : p ∈ Es := hp
      have hmem : (propBiImp p.1 p.2, propTop X) ∈
          (fun φ : Formula propSignature X => (φ, propTop X)) ''
            ((fun r : Formula propSignature X × Formula propSignature X =>
              propBiImp r.1 r.2) '' Es) := ⟨_, ⟨p, hpE, rfl⟩, rfl⟩
      have hImg := hSatImg (propBiImp p.1 p.2, propTop X) hmem
      rw [boolPropMonadAlg_satisfiesPair_top_iff vB,
        boolPropAlg_evalWith_biImp_eq_true_iff] at hImg
      exact (boolPropMonadAlg_satisfiesPair_iff vB p).mpr hImg

/-- Classical propositional consequence `boolPropConsequenceRel` is algebraised by
`{boolPropMonadAlg}`. -/
theorem isAlgebraisableBy_boolPropConsequenceRel :
    IsAlgebraisableBy boolPropConsequenceRel {boolPropMonadAlg} := by
  rcases inducesConsequenceEquiv_boolProp_alg with ⟨⟨ρ, h₁, h₂⟩⟩
  exact ⟨⟨propToEqNatTrans, eqToPropNatTrans, ρ, h₁, h₂⟩⟩

/-- Classical propositional consequence `boolPropConsequenceRel` is algebraisable. -/
theorem isAlgebraisable_boolPropConsequenceRel :
    IsAlgebraisable boolPropConsequenceRel :=
  ⟨{boolPropMonadAlg}, isAlgebraisableBy_boolPropConsequenceRel⟩

end Papers.arxiv_2109_04291

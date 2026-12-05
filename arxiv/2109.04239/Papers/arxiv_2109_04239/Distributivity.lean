module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "From the Sigma-type to the
   Grothendieck construction", arXiv:2109.04239, https://arxiv.org/abs/2109.04239. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.FiberedCategory.IndexedBundle
public import Papers.arxiv_2109_04239.PresheafProductSet

/-!
# Distributivity of $\Pi$ over $\Sigma$ and the Grothendieck Construction

This module formalizes Section 3 of Iosif Petrakis, *From the Sigma-type to the Grothendieck
construction* (`arXiv:2109.04239v1`), developing the contravariant Grothendieck construction on
$\mathbf{Cat}$-valued presheaves, its specialization to discrete categories and constant
presheaves, the symmetry isomorphism $\Sigma(\mathcal{C}, \Sigma^{\mathcal{D}, R}) \cong
\Sigma(\mathcal{D}, \Sigma^{\mathcal{C}, R})$, the dependent product set of a
$\mathbf{Cat}$-valued presheaf, associate functors, the product category
$\Pi(\mathcal{C}, \Sigma^{\mathcal{D}, R})$, and the categorical distributivity isomorphism
$\Pi(\mathcal{C}, \Sigma^{\mathcal{D}, R}) \cong \Sigma(\mathrm{Fun}(\mathcal{C}, \mathcal{D}),
\Pi R)$, under standard Lean axioms at full universe polymorphism.

## Main declarations

- `Papers.arxiv_2109_04239.indexedBundleToPresheafElements`,
  `Papers.arxiv_2109_04239.presheafElementsToIndexedBundle`,
  `Papers.arxiv_2109_04239.indexedBundleTypeToCatIso`,
  `Papers.arxiv_2109_04239.indexedBundleTypeToCatEquiv`: specialization of the contravariant
  Grothendieck construction `CategoryTheory.IndexedBundle` along `typeToCat` to
  `PresheafElements`.
- `Papers.arxiv_2109_04239.constCatPresheaf`,
  `Papers.arxiv_2109_04239.indexedBundleConstIso`,
  `Papers.arxiv_2109_04239.indexedBundleConstEquiv`: strict isomorphism identifying
  $\Sigma(\mathcal{C}, \mathcal{P}^{\mathcal{D}})$ with the product category $\mathcal{C} \times
  \mathcal{D}$.
- `Papers.arxiv_2109_04239.fiberRightPresheaf`,
  `Papers.arxiv_2109_04239.fiberLeftPresheaf`,
  `Papers.arxiv_2109_04239.sigmaRightReindex`,
  `Papers.arxiv_2109_04239.sigmaRightCatPresheaf`,
  `Papers.arxiv_2109_04239.sigmaLeftReindex`,
  `Papers.arxiv_2109_04239.sigmaLeftCatPresheaf`,
  `Papers.arxiv_2109_04239.sigmaRightLeftIso`,
  `Papers.arxiv_2109_04239.sigmaRightLeftEquiv`: fiber presheaves $R^a$ and ${}^x R$,
  $\mathbf{Cat}$-valued presheaves $\Sigma^{\mathcal{D}, R}$ and $\Sigma^{\mathcal{C}, R}$, and
  strict symmetry isomorphism $\Sigma(\mathcal{C}, \Sigma^{\mathcal{D}, R}) \cong
  \Sigma(\mathcal{D}, \Sigma^{\mathcal{C}, R})$.
- `Papers.arxiv_2109_04239.catPresheafProductSet`,
  `Papers.arxiv_2109_04239.mem_catPresheafProductSet_sigmaRight_iff`: dependent product set
  $\prod_{a \in \mathrm{Ob}_{\mathcal{C}}} \mathcal{P}_0(a)$ of a $\mathbf{Cat}$-valued presheaf
  and its explicit characterization for $\Sigma^{\mathcal{D}, R}$.
- `Papers.arxiv_2109_04239.IsAssociate`,
  `Papers.arxiv_2109_04239.ProductCategory`,
  `Papers.arxiv_2109_04239.ProductCategory.instCategory`,
  `Papers.arxiv_2109_04239.ProductCategory.functorProj`: associate functors $F^\Phi :
  \mathcal{C} \to \mathcal{D}$ and the product category $\Pi(\mathcal{C}, \Sigma^{\mathcal{D},
  R})$.
- `Papers.arxiv_2109_04239.acFunctor`,
  `Papers.arxiv_2109_04239.caFunctor`,
  `Papers.arxiv_2109_04239.productCategoryIso`,
  `Papers.arxiv_2109_04239.productCategoryEquiv`: mutually inverse functors $\mathrm{AC}$ and
  $\mathrm{CA}$ establishing the strict isomorphism $\Pi(\mathcal{C}, \Sigma^{\mathcal{D}, R})
  \cong \Sigma(\mathrm{Fun}(\mathcal{C}, \mathcal{D}), \Pi R)$.

## Source correspondence

All references below refer to `main.tex` (`arXiv:2109.04239v1`, Section 3):
- Definition 3.1 and inline bridges (`main.tex`, lines 1159–1193): modeled canonically via
  `CategoryTheory.IndexedBundle`, `CategoryTheory.IndexedBundle.forget`, and
  `CategoryTheory.IndexedBundle.instIsFiberedForget`, specialized to discrete categories and
  constant presheaves in `Papers.arxiv_2109_04239.indexedBundleToPresheafElements`,
  `Papers.arxiv_2109_04239.presheafElementsToIndexedBundle`,
  `Papers.arxiv_2109_04239.indexedBundleTypeToCatIso`,
  `Papers.arxiv_2109_04239.indexedBundleTypeToCatEquiv`,
  `Papers.arxiv_2109_04239.constCatPresheaf`,
  `Papers.arxiv_2109_04239.indexedBundleConstToProd`,
  `Papers.arxiv_2109_04239.prodToIndexedBundleConst`,
  `Papers.arxiv_2109_04239.indexedBundleConstIso`,
  `Papers.arxiv_2109_04239.indexedBundleConstEquiv`.
- Proposition 3.2 (`main.tex`, lines 1201–1266):
  - (i) `Papers.arxiv_2109_04239.fiberRightPresheaf`,
  - (ii) `Papers.arxiv_2109_04239.fiberLeftPresheaf`,
  - (iii) `Papers.arxiv_2109_04239.sigmaRightReindex`,
    `Papers.arxiv_2109_04239.sigmaRightCatPresheaf`,
  - (iv) `Papers.arxiv_2109_04239.sigmaLeftReindex`,
    `Papers.arxiv_2109_04239.sigmaLeftCatPresheaf`,
  - (v) `Papers.arxiv_2109_04239.sigmaRightToLeft`,
    `Papers.arxiv_2109_04239.sigmaLeftToRight`,
    `Papers.arxiv_2109_04239.sigmaRightToLeft_comp_leftToRight`,
    `Papers.arxiv_2109_04239.sigmaLeftToRight_comp_rightToLeft`,
    `Papers.arxiv_2109_04239.sigmaRightLeftIso`,
    `Papers.arxiv_2109_04239.sigmaRightLeftEquiv`.
- Definition 3.3 and inline characterization (`main.tex`, lines 1274–1314):
  `Papers.arxiv_2109_04239.catPresheafProductSet`,
  `Papers.arxiv_2109_04239.mem_catPresheafProductSet_typeToCat_iff`,
  `Papers.arxiv_2109_04239.catPresheafProductSetTypeToCatEquiv`,
  `Papers.arxiv_2109_04239.mem_catPresheafProductSet_sigmaRight_iff`.
- Definition 3.4 (`main.tex`, lines 1326–1337):
  `Papers.arxiv_2109_04239.IsAssociate`, `Papers.arxiv_2109_04239.isAssociate_iff`,
  `Papers.arxiv_2109_04239.IsAssociate.fiberHom`,
  `Papers.arxiv_2109_04239.IsAssociate.map_prod_val`,
  `Papers.arxiv_2109_04239.IsAssociate.graphPresheaf_map_val`.
- Definition 3.5 (`main.tex`, lines 1342–1386):
  `Papers.arxiv_2109_04239.ProductCategory`, `Papers.arxiv_2109_04239.ProductCategory.Hom`,
  `Papers.arxiv_2109_04239.ProductCategory.instCategory`,
  `Papers.arxiv_2109_04239.ProductCategory.functorProj`.
- Theorem 3.6 (`main.tex`, lines 1389–1465):
  `Papers.arxiv_2109_04239.acFunctor`, `Papers.arxiv_2109_04239.caFunctor`,
  `Papers.arxiv_2109_04239.acFunctor_comp_caFunctor`,
  `Papers.arxiv_2109_04239.caFunctor_comp_acFunctor`,
  `Papers.arxiv_2109_04239.productCategoryIso`,
  `Papers.arxiv_2109_04239.productCategoryEquiv`,
  `Papers.arxiv_2109_04239.acFunctor_comp_fst`.
-/

@[expose] public section

namespace Papers.arxiv_2109_04239

open CategoryTheory Opposite CategoryTheory.Prod

universe w v₁ u₁ v₂ u₂

/-! ### Discrete-category and constant-presheaf specializations of `IndexedBundle` -/

section GrothendieckBridges

variable {C : Type u₁} [Category.{v₁} C]

/-- Comparison functor from the contravariant Grothendieck bundle `IndexedBundle (P ⋙ typeToCat)`
of a discrete-category-valued presheaf to the category of elements `PresheafElements P`. -/
@[implicit_reducible, simps]
def indexedBundleToPresheafElements (P : Cᵒᵖ ⥤ Type w) :
    IndexedBundle (P ⋙ typeToCat) ⥤ PresheafElements P where
  obj X := ⟨X.base, X.fiber.as⟩
  map f :=
    { hom := f.base
      map_val := (Discrete.eq_of_hom f.fiber).symm }
  map_id X := PresheafElements.hom_ext (by simp)
  map_comp f g := PresheafElements.hom_ext (by simp)

/-- Definitional expansion of `indexedBundleToPresheafElements`. -/
lemma indexedBundleToPresheafElements_def (P : Cᵒᵖ ⥤ Type w) :
    indexedBundleToPresheafElements P =
      { obj := fun X ↦ ⟨X.base, X.fiber.as⟩
        map := fun f ↦ { hom := f.base, map_val := (Discrete.eq_of_hom f.fiber).symm }
        map_id := (indexedBundleToPresheafElements P).map_id
        map_comp := (indexedBundleToPresheafElements P).map_comp } := rfl

/-- Comparison functor from `PresheafElements P` to `IndexedBundle (P ⋙ typeToCat)` viewing fibers
as discrete categories. -/
@[implicit_reducible, simps!]
def presheafElementsToIndexedBundle (P : Cᵒᵖ ⥤ Type w) :
    PresheafElements P ⥤ IndexedBundle (P ⋙ typeToCat) where
  obj x := ⟨x.base, Discrete.mk x.val⟩
  map f :=
    { base := f.hom
      fiber := Discrete.eqToHom f.map_val.symm }
  map_id _ := IndexedBundle.hom_ext (by simp) Discrete.hom_eq
  map_comp _ _ := IndexedBundle.hom_ext (by simp) Discrete.hom_eq

/-- Definitional expansion of `presheafElementsToIndexedBundle`. -/
lemma presheafElementsToIndexedBundle_def (P : Cᵒᵖ ⥤ Type w) :
    presheafElementsToIndexedBundle P =
      { obj := fun x ↦ ⟨x.base, Discrete.mk x.val⟩
        map := fun f ↦ { base := f.hom, fiber := Discrete.eqToHom f.map_val.symm }
        map_id := (presheafElementsToIndexedBundle P).map_id
        map_comp := (presheafElementsToIndexedBundle P).map_comp } := rfl

private lemma eq_eqToHom_comp_eqToHom {E : Type*} [Category E] {X Y : E}
    (f g : X ⟶ Y) (h : f = g) : f = eqToHom rfl ≫ g ≫ eqToHom rfl := by
  simp [h]

/-- Composing `indexedBundleToPresheafElements` with `presheafElementsToIndexedBundle` yields the
identity functor on `IndexedBundle (P ⋙ typeToCat)`. -/
@[simp, grind =]
theorem indexedBundleToPresheafElements_comp_presheafElementsToIndexedBundle
    (P : Cᵒᵖ ⥤ Type w) :
    indexedBundleToPresheafElements P ⋙ presheafElementsToIndexedBundle P =
      𝟭 (IndexedBundle (P ⋙ typeToCat)) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
    eq_eqToHom_comp_eqToHom _ _ (IndexedBundle.hom_ext rfl Discrete.hom_eq)

/-- Composing `presheafElementsToIndexedBundle` with `indexedBundleToPresheafElements` yields the
identity functor on `PresheafElements P`. -/
@[simp, grind =]
theorem presheafElementsToIndexedBundle_comp_indexedBundleToPresheafElements
    (P : Cᵒᵖ ⥤ Type w) :
    presheafElementsToIndexedBundle P ⋙ indexedBundleToPresheafElements P =
      𝟭 (PresheafElements P) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ PresheafElements.hom_ext (by simp))

/-- `indexedBundleToPresheafElements P` commutes strictly with the base projections to `C`. -/
@[simp, grind =]
theorem indexedBundleToPresheafElements_comp_fst (P : Cᵒᵖ ⥤ Type w) :
    indexedBundleToPresheafElements P ⋙ PresheafElements.fst P =
      IndexedBundle.forget (P ⋙ typeToCat) := rfl

/-- `presheafElementsToIndexedBundle P` commutes strictly with the base projections to `C`. -/
@[simp, grind =]
theorem presheafElementsToIndexedBundle_comp_forget (P : Cᵒᵖ ⥤ Type w) :
    presheafElementsToIndexedBundle P ⋙ IndexedBundle.forget (P ⋙ typeToCat) =
      PresheafElements.fst P := rfl

/-- Strict isomorphism in `Cat` between `IndexedBundle (P ⋙ typeToCat)` and `PresheafElements P`
for a locally hom-sized presheaf `P : Cᵒᵖ ⥤ Type v₁`. -/
@[simps]
def indexedBundleTypeToCatIso (P : Cᵒᵖ ⥤ Type v₁) :
    Cat.of (IndexedBundle (P ⋙ typeToCat)) ≅ Cat.of (PresheafElements P) where
  hom := (indexedBundleToPresheafElements P).toCatHom
  inv := (presheafElementsToIndexedBundle P).toCatHom
  hom_inv_id := congrArg Functor.toCatHom
    (indexedBundleToPresheafElements_comp_presheafElementsToIndexedBundle P)
  inv_hom_id := congrArg Functor.toCatHom
    (presheafElementsToIndexedBundle_comp_indexedBundleToPresheafElements P)

/-- Definitional expansion of `indexedBundleTypeToCatIso`. -/
lemma indexedBundleTypeToCatIso_def (P : Cᵒᵖ ⥤ Type v₁) :
    indexedBundleTypeToCatIso P =
      { hom := (indexedBundleToPresheafElements P).toCatHom
        inv := (presheafElementsToIndexedBundle P).toCatHom
        hom_inv_id := (indexedBundleTypeToCatIso P).hom_inv_id
        inv_hom_id := (indexedBundleTypeToCatIso P).inv_hom_id } := rfl

/-- Categorical equivalence between `IndexedBundle (P ⋙ typeToCat)` and `PresheafElements P` for a
presheaf `P : Cᵒᵖ ⥤ Type w` at arbitrary fiber universe `w`. -/
@[simps functor inverse]
noncomputable def indexedBundleTypeToCatEquiv (P : Cᵒᵖ ⥤ Type w) :
    IndexedBundle (P ⋙ typeToCat) ≌ PresheafElements P where
  functor := indexedBundleToPresheafElements P
  inverse := presheafElementsToIndexedBundle P
  unitIso := eqToIso
    (indexedBundleToPresheafElements_comp_presheafElementsToIndexedBundle P).symm
  counitIso := eqToIso
    (presheafElementsToIndexedBundle_comp_indexedBundleToPresheafElements P)
  functor_unitIso_comp X := by
    refine PresheafElements.hom_ext ?_
    simp

/-- Constant $\mathbf{Cat}$-valued presheaf $\mathcal{P}^{\mathcal{D}} : \mathcal{C}^{\mathrm{op}}
\to \mathbf{Cat}$ taking value `Cat.of D` at every object and `𝟙 (Cat.of D)` at every morphism. -/
@[implicit_reducible]
def constCatPresheaf (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    Cᵒᵖ ⥤ Cat.{v₂, u₂} :=
  (Functor.const Cᵒᵖ).obj (Cat.of D)

/-- Definitional expansion of `constCatPresheaf`. -/
lemma constCatPresheaf_def (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    constCatPresheaf C D = (Functor.const Cᵒᵖ).obj (Cat.of D) := rfl

/-- Object evaluation of `constCatPresheaf C D`. -/
@[simp, grind =]
lemma constCatPresheaf_obj (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    (X : Cᵒᵖ) : (constCatPresheaf C D).obj X = Cat.of D := rfl

/-- Morphism action of `constCatPresheaf C D`. -/
@[simp, grind =]
lemma constCatPresheaf_map (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    {X Y : Cᵒᵖ} (f : X ⟶ Y) : (constCatPresheaf C D).map f = 𝟙 (Cat.of D) := rfl

/-- Canonical functor from `IndexedBundle (constCatPresheaf C D)` to the product category
`C × D`. -/
@[implicit_reducible, simps]
def indexedBundleConstToProd (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    IndexedBundle (constCatPresheaf C D) ⥤ C × D where
  obj X := (X.base, X.fiber)
  map f := (f.base, f.fiber)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

/-- Definitional expansion of `indexedBundleConstToProd`. -/
lemma indexedBundleConstToProd_def (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] :
    indexedBundleConstToProd C D =
      { obj := fun X ↦ (X.base, X.fiber)
        map := fun f ↦ (f.base, f.fiber)
        map_id := (indexedBundleConstToProd C D).map_id
        map_comp := (indexedBundleConstToProd C D).map_comp } := rfl

/-- Canonical functor from the product category `C × D` to
`IndexedBundle (constCatPresheaf C D)`. -/
@[implicit_reducible, simps]
def prodToIndexedBundleConst (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    C × D ⥤ IndexedBundle (constCatPresheaf C D) where
  obj p := ⟨p.1, p.2⟩
  map φ := ⟨φ.1, φ.2⟩
  map_id _ := IndexedBundle.hom_ext (by simp) (by simp)
  map_comp _ _ := IndexedBundle.hom_ext (by simp) (by simp)

/-- Definitional expansion of `prodToIndexedBundleConst`. -/
lemma prodToIndexedBundleConst_def (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] :
    prodToIndexedBundleConst C D =
      { obj := fun p ↦ ⟨p.1, p.2⟩
        map := fun φ ↦ ⟨φ.1, φ.2⟩
        map_id := (prodToIndexedBundleConst C D).map_id
        map_comp := (prodToIndexedBundleConst C D).map_comp } := rfl

/-- `indexedBundleConstToProd` followed by `prodToIndexedBundleConst` is the identity functor. -/
@[simp, grind =]
theorem indexedBundleConstToProd_comp_prodToIndexedBundleConst
    (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    indexedBundleConstToProd C D ⋙ prodToIndexedBundleConst C D =
      𝟭 (IndexedBundle (constCatPresheaf C D)) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ IndexedBundle.hom_ext (by simp) (by simp))

/-- `prodToIndexedBundleConst` followed by `indexedBundleConstToProd` is the identity functor. -/
@[simp, grind =]
theorem prodToIndexedBundleConst_comp_indexedBundleConstToProd
    (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    prodToIndexedBundleConst C D ⋙ indexedBundleConstToProd C D = 𝟭 (C × D) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by ext <;> simp)

/-- `indexedBundleConstToProd C D` commutes strictly with first projections to `C`. -/
@[simp, grind =]
theorem indexedBundleConstToProd_comp_fst
    (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    indexedBundleConstToProd C D ⋙ CategoryTheory.Prod.fst C D =
      IndexedBundle.forget (constCatPresheaf C D) := rfl

/-- Strict isomorphism in `Cat` identifying $\Sigma(\mathcal{C}, \mathcal{P}^{\mathcal{D}})$ with
$\mathcal{C} \times \mathcal{D}$. -/
@[simps]
def indexedBundleConstIso (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    Cat.of (IndexedBundle (constCatPresheaf C D)) ≅ Cat.of (C × D) where
  hom := (indexedBundleConstToProd C D).toCatHom
  inv := (prodToIndexedBundleConst C D).toCatHom
  hom_inv_id := congrArg Functor.toCatHom
    (indexedBundleConstToProd_comp_prodToIndexedBundleConst C D)
  inv_hom_id := congrArg Functor.toCatHom
    (prodToIndexedBundleConst_comp_indexedBundleConstToProd C D)

/-- Definitional expansion of `indexedBundleConstIso`. -/
lemma indexedBundleConstIso_def (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] :
    indexedBundleConstIso C D =
      { hom := (indexedBundleConstToProd C D).toCatHom
        inv := (prodToIndexedBundleConst C D).toCatHom
        hom_inv_id := (indexedBundleConstIso C D).hom_inv_id
        inv_hom_id := (indexedBundleConstIso C D).inv_hom_id } := rfl

/-- Categorical equivalence between `IndexedBundle (constCatPresheaf C D)` and `C × D`. -/
@[simps!]
noncomputable def indexedBundleConstEquiv (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] :
    IndexedBundle (constCatPresheaf C D) ≌ C × D :=
  Cat.equivOfIso (indexedBundleConstIso C D)

end GrothendieckBridges

/-! ### Fibered element presheaves and symmetry $\Sigma(\mathcal{C}, \Sigma^{\mathcal{D}, R})
\cong \Sigma(\mathcal{D}, \Sigma^{\mathcal{C}, R})$ -/

section SymmetryOfSigma

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

private lemma prod_map_swap_comp {a b : C} {x y : D} (f : a ⟶ b) (ϕ : x ⟶ y) :
    (𝟙 a ×ₘ ϕ) ≫ (f ×ₘ 𝟙 y) = f ×ₘ ϕ := by
  ext <;> simp

private lemma prod_map_comp_swap {a b : C} {x y : D} (f : a ⟶ b) (ϕ : x ⟶ y) :
    (f ×ₘ 𝟙 x) ≫ (𝟙 b ×ₘ ϕ) = f ×ₘ ϕ := by
  ext <;> simp

private lemma map_id_prod_apply (R : (C × D)ᵒᵖ ⥤ Type w) (a : C) (x : D)
    (u : R.obj (op (a, x))) : R.map (𝟙 a ×ₘ 𝟙 x).op u = u := by
  have h : 𝟙 a ×ₘ 𝟙 x = 𝟙 (a, x) := rfl
  rw [h, op_id, R.map_id, types_id_apply]

/-- Right-slice presheaf $R^a : \mathcal{D}^{\mathrm{op}} \to \mathbf{Set}$ obtained from
`R : (C × D)ᵒᵖ ⥤ Type w` by fixing `a : C`, sending `op x` to `R.obj (op (a, x))` and `ϕ.op` to
`R.map (𝟙 a ×ₘ ϕ).op`. -/
@[implicit_reducible, simps -isSimp]
def fiberRightPresheaf (R : (C × D)ᵒᵖ ⥤ Type w) (a : C) : Dᵒᵖ ⥤ Type w where
  obj x := R.obj (op (a, unop x))
  map ϕ := R.map (𝟙 a ×ₘ ϕ.unop).op
  map_id x := by
    have h : 𝟙 a ×ₘ (𝟙 x).unop = 𝟙 (a, unop x) := by
      rw [unop_id]
      rfl
    rw [h, op_id, R.map_id]
  map_comp ϕ ψ := by
    have h : 𝟙 a ×ₘ (ϕ ≫ ψ).unop = (𝟙 a ×ₘ ψ.unop) ≫ (𝟙 a ×ₘ ϕ.unop) := by
      ext <;> simp
    rw [h, op_comp, R.map_comp]

/-- Definitional expansion of `fiberRightPresheaf`. -/
lemma fiberRightPresheaf_def (R : (C × D)ᵒᵖ ⥤ Type w) (a : C) :
    fiberRightPresheaf R a =
      { obj := fun x ↦ R.obj (op (a, unop x))
        map := fun ϕ ↦ R.map (𝟙 a ×ₘ ϕ.unop).op
        map_id := (fiberRightPresheaf R a).map_id
        map_comp := (fiberRightPresheaf R a).map_comp } := rfl

/-- Object evaluation of `fiberRightPresheaf R a` on `op x`. -/
@[simp, grind =]
lemma fiberRightPresheaf_obj_op (R : (C × D)ᵒᵖ ⥤ Type w) (a : C) (x : D) :
    (fiberRightPresheaf R a).obj (op x) = R.obj (op (a, x)) := rfl

/-- Morphism action of `fiberRightPresheaf R a` on `ϕ.op`. -/
@[simp, grind =]
lemma fiberRightPresheaf_map_op (R : (C × D)ᵒᵖ ⥤ Type w) (a : C) {x y : D} (ϕ : x ⟶ y) :
    (fiberRightPresheaf R a).map ϕ.op = R.map (𝟙 a ×ₘ ϕ).op := rfl

/-- Left-slice presheaf ${}^x R : \mathcal{C}^{\mathrm{op}} \to \mathbf{Set}$ obtained from
`R : (C × D)ᵒᵖ ⥤ Type w` by fixing `x : D`, sending `op a` to `R.obj (op (a, x))` and `f.op` to
`R.map (f ×ₘ 𝟙 x).op`. -/
@[implicit_reducible, simps -isSimp]
def fiberLeftPresheaf (R : (C × D)ᵒᵖ ⥤ Type w) (x : D) : Cᵒᵖ ⥤ Type w where
  obj a := R.obj (op (unop a, x))
  map f := R.map (f.unop ×ₘ 𝟙 x).op
  map_id a := by
    have h : (𝟙 a).unop ×ₘ 𝟙 x = 𝟙 (unop a, x) := by
      rw [unop_id]
      rfl
    rw [h, op_id, R.map_id]
  map_comp f g := by
    have h : (f ≫ g).unop ×ₘ 𝟙 x = (g.unop ×ₘ 𝟙 x) ≫ (f.unop ×ₘ 𝟙 x) := by
      ext <;> simp
    rw [h, op_comp, R.map_comp]

/-- Definitional expansion of `fiberLeftPresheaf`. -/
lemma fiberLeftPresheaf_def (R : (C × D)ᵒᵖ ⥤ Type w) (x : D) :
    fiberLeftPresheaf R x =
      { obj := fun a ↦ R.obj (op (unop a, x))
        map := fun f ↦ R.map (f.unop ×ₘ 𝟙 x).op
        map_id := (fiberLeftPresheaf R x).map_id
        map_comp := (fiberLeftPresheaf R x).map_comp } := rfl

/-- Object evaluation of `fiberLeftPresheaf R x` on `op a`. -/
@[simp, grind =]
lemma fiberLeftPresheaf_obj_op (R : (C × D)ᵒᵖ ⥤ Type w) (x : D) (a : C) :
    (fiberLeftPresheaf R x).obj (op a) = R.obj (op (a, x)) := rfl

/-- Morphism action of `fiberLeftPresheaf R x` on `f.op`. -/
@[simp, grind =]
lemma fiberLeftPresheaf_map_op (R : (C × D)ᵒᵖ ⥤ Type w) (x : D) {a b : C} (f : a ⟶ b) :
    (fiberLeftPresheaf R x).map f.op = R.map (f ×ₘ 𝟙 x).op := rfl

/-- Contravariant reindexing functor $\Sigma^{\mathcal{D}, R}_1(f) : \Sigma(\mathcal{D}, R^b) \to
\Sigma(\mathcal{D}, R^a)$ along `f : a ⟶ b`, mapping `(x, u)` to `(x, R.map (f ×ₘ 𝟙 x).op u)`
and preserving underlying morphisms in `D`. -/
@[implicit_reducible, simps!]
def sigmaRightReindex (R : (C × D)ᵒᵖ ⥤ Type w) {a b : C} (f : a ⟶ b) :
    PresheafElements (fiberRightPresheaf R b) ⥤ PresheafElements (fiberRightPresheaf R a) where
  obj p := ⟨p.base, R.map (f ×ₘ 𝟙 p.base).op p.val⟩
  map {p q} ϕ :=
    { hom := ϕ.hom
      map_val := by
        have hval : R.map (𝟙 b ×ₘ ϕ.hom).op q.val = p.val := ϕ.map_val
        rw [fiberRightPresheaf_map_op, ← types_comp_apply (R.map (f ×ₘ 𝟙 q.base).op),
          ← R.map_comp, ← op_comp, prod_map_swap_comp f ϕ.hom,
          ← prod_map_comp_swap f ϕ.hom, op_comp, R.map_comp, types_comp_apply, hval] }
  map_id _ := PresheafElements.hom_ext (by simp)
  map_comp _ _ := PresheafElements.hom_ext (by simp)

/-- Definitional expansion of `sigmaRightReindex`. -/
lemma sigmaRightReindex_def (R : (C × D)ᵒᵖ ⥤ Type w) {a b : C} (f : a ⟶ b) :
    sigmaRightReindex R f =
      { obj := fun p ↦ ⟨p.base, R.map (f ×ₘ 𝟙 p.base).op p.val⟩
        map := fun ϕ ↦ { hom := ϕ.hom, map_val := ((sigmaRightReindex R f).map ϕ).map_val }
        map_id := (sigmaRightReindex R f).map_id
        map_comp := (sigmaRightReindex R f).map_comp } := rfl

/-- `sigmaRightReindex R` sends the identity morphism `𝟙 a` to the identity functor. -/
@[simp, grind =]
theorem sigmaRightReindex_id (R : (C × D)ᵒᵖ ⥤ Type w) (a : C) :
    sigmaRightReindex R (𝟙 a) = 𝟭 (PresheafElements (fiberRightPresheaf R a)) := by
  have hobj : ∀ p : PresheafElements (fiberRightPresheaf R a),
      (sigmaRightReindex R (𝟙 a)).obj p = p := fun p ↦
    PresheafElements.ext rfl (by
      simp only [eqToHom_refl, CategoryTheory.Functor.map_id, types_id_apply,
        sigmaRightReindex_obj_val]
      exact map_id_prod_apply R a p.base p.val)
  refine CategoryTheory.Functor.ext hobj (fun p q ϕ ↦ ?_)
  refine PresheafElements.hom_ext ?_
  simp

/-- `sigmaRightReindex R` is contravariantly functorial with respect to composition in `C`. -/
@[simp, grind =]
theorem sigmaRightReindex_comp (R : (C × D)ᵒᵖ ⥤ Type w) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    sigmaRightReindex R (f ≫ g) = sigmaRightReindex R g ⋙ sigmaRightReindex R f := by
  have hobj : ∀ p : PresheafElements (fiberRightPresheaf R c),
      (sigmaRightReindex R (f ≫ g)).obj p =
        (sigmaRightReindex R g ⋙ sigmaRightReindex R f).obj p := fun p ↦
    PresheafElements.ext rfl (by
      simp only [eqToHom_refl, CategoryTheory.Functor.map_id, types_id_apply,
        CategoryTheory.Functor.comp_obj, sigmaRightReindex_obj_base, sigmaRightReindex_obj_val]
      have h : (f ≫ g) ×ₘ 𝟙 p.base = (f ×ₘ 𝟙 p.base) ≫ (g ×ₘ 𝟙 p.base) := by
        ext <;> simp
      rw [h, op_comp, R.map_comp, types_comp_apply])
  refine CategoryTheory.Functor.ext hobj (fun p q ϕ ↦ ?_)
  refine PresheafElements.hom_ext ?_
  simp

/-- Right-fibered $\mathbf{Cat}$-valued presheaf $\Sigma^{\mathcal{D}, R} :
\mathcal{C}^{\mathrm{op}} \to \mathbf{Cat}$ sending `op a` to
`Cat.of (PresheafElements (fiberRightPresheaf R a))` and `f.op` to
`(sigmaRightReindex R f).toCatHom`. -/
@[implicit_reducible, simps -isSimp]
def sigmaRightCatPresheaf (R : (C × D)ᵒᵖ ⥤ Type w) : Cᵒᵖ ⥤ Cat.{v₂, max u₂ w} where
  obj a := Cat.of (PresheafElements (fiberRightPresheaf R (unop a)))
  map f := (sigmaRightReindex R f.unop).toCatHom
  map_id a := congrArg Functor.toCatHom (sigmaRightReindex_id R (unop a))
  map_comp f g := congrArg Functor.toCatHom (sigmaRightReindex_comp R g.unop f.unop)

/-- Definitional expansion of `sigmaRightCatPresheaf`. -/
lemma sigmaRightCatPresheaf_def (R : (C × D)ᵒᵖ ⥤ Type w) :
    sigmaRightCatPresheaf R =
      { obj := fun a ↦ Cat.of (PresheafElements (fiberRightPresheaf R (unop a)))
        map := fun f ↦ (sigmaRightReindex R f.unop).toCatHom
        map_id := (sigmaRightCatPresheaf R).map_id
        map_comp := (sigmaRightCatPresheaf R).map_comp } := rfl

/-- Object evaluation of `sigmaRightCatPresheaf R` on `op a`. -/
@[simp, grind =]
lemma sigmaRightCatPresheaf_obj_op (R : (C × D)ᵒᵖ ⥤ Type w) (a : C) :
    (sigmaRightCatPresheaf R).obj (op a) = Cat.of (PresheafElements (fiberRightPresheaf R a)) :=
  rfl

/-- Morphism action of `sigmaRightCatPresheaf R` on `f.op`. -/
@[simp, grind =]
lemma sigmaRightCatPresheaf_map_op (R : (C × D)ᵒᵖ ⥤ Type w) {a b : C} (f : a ⟶ b) :
    (sigmaRightCatPresheaf R).map f.op = (sigmaRightReindex R f).toCatHom := rfl

/-- Contravariant reindexing functor $\Sigma^{\mathcal{C}, R}_1(\phi) : \Sigma(\mathcal{C}, {}^y R)
\to \Sigma(\mathcal{C}, {}^x R)$ along `ϕ : x ⟶ y`, mapping `(a, u)` to
`(a, R.map (𝟙 a ×ₘ ϕ).op u)` and preserving underlying morphisms in `C`. -/
@[implicit_reducible, simps!]
def sigmaLeftReindex (R : (C × D)ᵒᵖ ⥤ Type w) {x y : D} (ϕ : x ⟶ y) :
    PresheafElements (fiberLeftPresheaf R y) ⥤ PresheafElements (fiberLeftPresheaf R x) where
  obj p := ⟨p.base, R.map (𝟙 p.base ×ₘ ϕ).op p.val⟩
  map {p q} f :=
    { hom := f.hom
      map_val := by
        have hval : R.map (f.hom ×ₘ 𝟙 y).op q.val = p.val := f.map_val
        rw [fiberLeftPresheaf_map_op, ← types_comp_apply (R.map (𝟙 q.base ×ₘ ϕ).op),
          ← R.map_comp, ← op_comp, prod_map_comp_swap f.hom ϕ,
          ← prod_map_swap_comp f.hom ϕ, op_comp, R.map_comp, types_comp_apply, hval] }
  map_id _ := PresheafElements.hom_ext (by simp)
  map_comp _ _ := PresheafElements.hom_ext (by simp)

/-- Definitional expansion of `sigmaLeftReindex`. -/
lemma sigmaLeftReindex_def (R : (C × D)ᵒᵖ ⥤ Type w) {x y : D} (ϕ : x ⟶ y) :
    sigmaLeftReindex R ϕ =
      { obj := fun p ↦ ⟨p.base, R.map (𝟙 p.base ×ₘ ϕ).op p.val⟩
        map := fun f ↦ { hom := f.hom, map_val := ((sigmaLeftReindex R ϕ).map f).map_val }
        map_id := (sigmaLeftReindex R ϕ).map_id
        map_comp := (sigmaLeftReindex R ϕ).map_comp } := rfl

/-- `sigmaLeftReindex R` sends the identity morphism `𝟙 x` to the identity functor. -/
@[simp, grind =]
theorem sigmaLeftReindex_id (R : (C × D)ᵒᵖ ⥤ Type w) (x : D) :
    sigmaLeftReindex R (𝟙 x) = 𝟭 (PresheafElements (fiberLeftPresheaf R x)) := by
  have hobj : ∀ p : PresheafElements (fiberLeftPresheaf R x),
      (sigmaLeftReindex R (𝟙 x)).obj p = p := fun p ↦
    PresheafElements.ext rfl (by
      simp only [eqToHom_refl, CategoryTheory.Functor.map_id, types_id_apply,
        sigmaLeftReindex_obj_val]
      exact map_id_prod_apply R p.base x p.val)
  refine CategoryTheory.Functor.ext hobj (fun p q f ↦ ?_)
  refine PresheafElements.hom_ext ?_
  simp

/-- `sigmaLeftReindex R` is contravariantly functorial with respect to composition in `D`. -/
@[simp, grind =]
theorem sigmaLeftReindex_comp (R : (C × D)ᵒᵖ ⥤ Type w) {x y z : D} (ϕ : x ⟶ y) (ψ : y ⟶ z) :
    sigmaLeftReindex R (ϕ ≫ ψ) = sigmaLeftReindex R ψ ⋙ sigmaLeftReindex R ϕ := by
  have hobj : ∀ p : PresheafElements (fiberLeftPresheaf R z),
      (sigmaLeftReindex R (ϕ ≫ ψ)).obj p =
        (sigmaLeftReindex R ψ ⋙ sigmaLeftReindex R ϕ).obj p := fun p ↦
    PresheafElements.ext rfl (by
      simp only [eqToHom_refl, CategoryTheory.Functor.map_id, types_id_apply,
        CategoryTheory.Functor.comp_obj, sigmaLeftReindex_obj_base, sigmaLeftReindex_obj_val]
      have h : 𝟙 p.base ×ₘ (ϕ ≫ ψ) = (𝟙 p.base ×ₘ ϕ) ≫ (𝟙 p.base ×ₘ ψ) := by
        ext <;> simp
      rw [h, op_comp, R.map_comp, types_comp_apply])
  refine CategoryTheory.Functor.ext hobj (fun p q f ↦ ?_)
  refine PresheafElements.hom_ext ?_
  simp

/-- Left-fibered $\mathbf{Cat}$-valued presheaf $\Sigma^{\mathcal{C}, R} :
\mathcal{D}^{\mathrm{op}} \to \mathbf{Cat}$ sending `op x` to
`Cat.of (PresheafElements (fiberLeftPresheaf R x))` and `ϕ.op` to
`(sigmaLeftReindex R ϕ).toCatHom`. -/
@[implicit_reducible, simps -isSimp]
def sigmaLeftCatPresheaf (R : (C × D)ᵒᵖ ⥤ Type w) : Dᵒᵖ ⥤ Cat.{v₁, max u₁ w} where
  obj x := Cat.of (PresheafElements (fiberLeftPresheaf R (unop x)))
  map ϕ := (sigmaLeftReindex R ϕ.unop).toCatHom
  map_id x := congrArg Functor.toCatHom (sigmaLeftReindex_id R (unop x))
  map_comp ϕ ψ := congrArg Functor.toCatHom (sigmaLeftReindex_comp R ψ.unop ϕ.unop)

/-- Definitional expansion of `sigmaLeftCatPresheaf`. -/
lemma sigmaLeftCatPresheaf_def (R : (C × D)ᵒᵖ ⥤ Type w) :
    sigmaLeftCatPresheaf R =
      { obj := fun x ↦ Cat.of (PresheafElements (fiberLeftPresheaf R (unop x)))
        map := fun ϕ ↦ (sigmaLeftReindex R ϕ.unop).toCatHom
        map_id := (sigmaLeftCatPresheaf R).map_id
        map_comp := (sigmaLeftCatPresheaf R).map_comp } := rfl

/-- Object evaluation of `sigmaLeftCatPresheaf R` on `op x`. -/
@[simp, grind =]
lemma sigmaLeftCatPresheaf_obj_op (R : (C × D)ᵒᵖ ⥤ Type w) (x : D) :
    (sigmaLeftCatPresheaf R).obj (op x) = Cat.of (PresheafElements (fiberLeftPresheaf R x)) := rfl

/-- Morphism action of `sigmaLeftCatPresheaf R` on `ϕ.op`. -/
@[simp, grind =]
lemma sigmaLeftCatPresheaf_map_op (R : (C × D)ᵒᵖ ⥤ Type w) {x y : D} (ϕ : x ⟶ y) :
    (sigmaLeftCatPresheaf R).map ϕ.op = (sigmaLeftReindex R ϕ).toCatHom := rfl

private lemma catOf_presheafElements_comp_eqToHom_hom {E : Type*} [Category E] {P : Eᵒᵖ ⥤ Type w}
    {a b : E} (f : a ⟶ b) (u v : P.obj (op b))
    (h : (⟨b, u⟩ : Cat.of (PresheafElements P)) = ⟨b, v⟩) :
    f = f ≫ (@eqToHom (Cat.of (PresheafElements P)) _ ⟨b, u⟩ ⟨b, v⟩ h).hom := by
  cases h
  exact (Category.comp_id f).symm

/-- Symmetry functor $\Sigma(\mathcal{C}, \Sigma^{\mathcal{D}, R}) \to
\Sigma(\mathcal{D}, \Sigma^{\mathcal{C}, R})$ swapping base and fiber coordinates `(a, (x, u)) ↦
(x, (a, u))` and `(f, ϕ*) ↦ (ϕ, f*)`. -/
@[implicit_reducible, simps!]
def sigmaRightToLeft (R : (C × D)ᵒᵖ ⥤ Type w) :
    IndexedBundle (sigmaRightCatPresheaf R) ⥤ IndexedBundle (sigmaLeftCatPresheaf R) where
  obj X := ⟨X.fiber.base, ⟨X.base, X.fiber.val⟩⟩
  map {X Y} m :=
    { base := m.fiber.hom
      fiber :=
        { hom := m.base
          map_val := by
            have hm : R.map (𝟙 X.base ×ₘ m.fiber.hom).op
                (R.map (m.base ×ₘ 𝟙 Y.fiber.base).op Y.fiber.val) = X.fiber.val := m.fiber.map_val
            rw [fiberLeftPresheaf_map_op]
            change R.map (m.base ×ₘ 𝟙 X.fiber.base).op
              (R.map (𝟙 Y.base ×ₘ m.fiber.hom).op Y.fiber.val) = X.fiber.val
            rw [← types_comp_apply (R.map (𝟙 Y.base ×ₘ m.fiber.hom).op), ← R.map_comp, ← op_comp,
              prod_map_comp_swap m.base m.fiber.hom,
              ← prod_map_swap_comp m.base m.fiber.hom, op_comp, R.map_comp, types_comp_apply]
            exact hm } }
  map_id _ := IndexedBundle.hom_ext (by simp) (PresheafElements.hom_ext (by simp))
  map_comp _ _ := IndexedBundle.hom_ext (by simp)
    (PresheafElements.hom_ext (by
      simp only [sigmaLeftCatPresheaf_obj_op, Cat.of_α, sigmaRightCatPresheaf_obj_op,
        IndexedBundle.comp_base, op_comp, IndexedBundle.comp_fiber, sigmaRightCatPresheaf_map_op,
        Functor.toCatHom_toFunctor, PresheafElements.comp_hom, sigmaRightReindex_obj_base,
        sigmaRightReindex_map_hom, sigmaLeftCatPresheaf_map_op, Category.assoc,
        sigmaLeftReindex_obj_base, sigmaLeftReindex_map_hom, PresheafElements.eqToHom_hom,
        eqToHom_refl, Category.id_comp]
      exact congrArg (_ ≫ ·)
        (catOf_presheafElements_comp_eqToHom_hom (P := fiberLeftPresheaf R _) _ _ _ _)))

/-- Definitional expansion of `sigmaRightToLeft`. -/
lemma sigmaRightToLeft_def (R : (C × D)ᵒᵖ ⥤ Type w) :
    sigmaRightToLeft R =
      { obj := fun X ↦ ⟨X.fiber.base, ⟨X.base, X.fiber.val⟩⟩
        map := fun m ↦
          { base := m.fiber.hom
            fiber := { hom := m.base, map_val := ((sigmaRightToLeft R).map m).fiber.map_val } }
        map_id := (sigmaRightToLeft R).map_id
        map_comp := (sigmaRightToLeft R).map_comp } := rfl

/-- Inverse symmetry functor $\Sigma(\mathcal{D}, \Sigma^{\mathcal{C}, R}) \to
\Sigma(\mathcal{C}, \Sigma^{\mathcal{D}, R})$ swapping `(x, (a, u)) ↦ (a, (x, u))` and
`(ϕ, f*) ↦ (f, ϕ*)`. -/
@[implicit_reducible, simps!]
def sigmaLeftToRight (R : (C × D)ᵒᵖ ⥤ Type w) :
    IndexedBundle (sigmaLeftCatPresheaf R) ⥤ IndexedBundle (sigmaRightCatPresheaf R) where
  obj Y := ⟨Y.fiber.base, ⟨Y.base, Y.fiber.val⟩⟩
  map {Y Z} n :=
    { base := n.fiber.hom
      fiber :=
        { hom := n.base
          map_val := by
            have hn : R.map (n.fiber.hom ×ₘ 𝟙 Y.base).op
                (R.map (𝟙 Z.fiber.base ×ₘ n.base).op Z.fiber.val) = Y.fiber.val := n.fiber.map_val
            rw [fiberRightPresheaf_map_op]
            change R.map (𝟙 Y.fiber.base ×ₘ n.base).op
              (R.map (n.fiber.hom ×ₘ 𝟙 Z.base).op Z.fiber.val) = Y.fiber.val
            rw [← types_comp_apply (R.map (n.fiber.hom ×ₘ 𝟙 Z.base).op), ← R.map_comp, ← op_comp,
              prod_map_swap_comp n.fiber.hom n.base,
              ← prod_map_comp_swap n.fiber.hom n.base, op_comp, R.map_comp, types_comp_apply]
            exact hn } }
  map_id _ := IndexedBundle.hom_ext (by simp) (PresheafElements.hom_ext (by simp))
  map_comp _ _ := IndexedBundle.hom_ext (by simp)
    (PresheafElements.hom_ext (by
      simp only [sigmaRightCatPresheaf_obj_op, Cat.of_α, sigmaLeftCatPresheaf_obj_op,
        IndexedBundle.comp_base, op_comp, IndexedBundle.comp_fiber, sigmaLeftCatPresheaf_map_op,
        Functor.toCatHom_toFunctor, PresheafElements.comp_hom, sigmaLeftReindex_obj_base,
        sigmaLeftReindex_map_hom, sigmaRightCatPresheaf_map_op, Category.assoc,
        sigmaRightReindex_obj_base, sigmaRightReindex_map_hom, PresheafElements.eqToHom_hom,
        eqToHom_refl, Category.id_comp]
      exact congrArg (_ ≫ ·)
        (catOf_presheafElements_comp_eqToHom_hom (P := fiberRightPresheaf R _) _ _ _ _)))

/-- Definitional expansion of `sigmaLeftToRight`. -/
lemma sigmaLeftToRight_def (R : (C × D)ᵒᵖ ⥤ Type w) :
    sigmaLeftToRight R =
      { obj := fun Y ↦ ⟨Y.fiber.base, ⟨Y.base, Y.fiber.val⟩⟩
        map := fun n ↦
          { base := n.fiber.hom
            fiber := { hom := n.base, map_val := ((sigmaLeftToRight R).map n).fiber.map_val } }
        map_id := (sigmaLeftToRight R).map_id
        map_comp := (sigmaLeftToRight R).map_comp } := rfl

/-- `sigmaRightToLeft R` followed by `sigmaLeftToRight R` is strictly the identity functor. -/
@[simp, grind =]
theorem sigmaRightToLeft_comp_leftToRight (R : (C × D)ᵒᵖ ⥤ Type w) :
    sigmaRightToLeft R ⋙ sigmaLeftToRight R = 𝟭 (IndexedBundle (sigmaRightCatPresheaf R)) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
    eq_eqToHom_comp_eqToHom _ _ (IndexedBundle.hom_ext rfl (PresheafElements.hom_ext (by simp)))

/-- `sigmaLeftToRight R` followed by `sigmaRightToLeft R` is strictly the identity functor. -/
@[simp, grind =]
theorem sigmaLeftToRight_comp_rightToLeft (R : (C × D)ᵒᵖ ⥤ Type w) :
    sigmaLeftToRight R ⋙ sigmaRightToLeft R = 𝟭 (IndexedBundle (sigmaLeftCatPresheaf R)) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
    eq_eqToHom_comp_eqToHom _ _ (IndexedBundle.hom_ext rfl (PresheafElements.hom_ext (by simp)))

/-- Strict isomorphism in `Cat` between $\Sigma(\mathcal{C}, \Sigma^{\mathcal{D}, R})$ and
$\Sigma(\mathcal{D}, \Sigma^{\mathcal{C}, R})$. -/
@[simps]
def sigmaRightLeftIso (R : (C × D)ᵒᵖ ⥤ Type w) :
    Cat.of (IndexedBundle (sigmaRightCatPresheaf R)) ≅
      Cat.of (IndexedBundle (sigmaLeftCatPresheaf R)) where
  hom := (sigmaRightToLeft R).toCatHom
  inv := (sigmaLeftToRight R).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (sigmaRightToLeft_comp_leftToRight R)
  inv_hom_id := congrArg Functor.toCatHom (sigmaLeftToRight_comp_rightToLeft R)

/-- Definitional expansion of `sigmaRightLeftIso`. -/
lemma sigmaRightLeftIso_def (R : (C × D)ᵒᵖ ⥤ Type w) :
    sigmaRightLeftIso R =
      { hom := (sigmaRightToLeft R).toCatHom
        inv := (sigmaLeftToRight R).toCatHom
        hom_inv_id := (sigmaRightLeftIso R).hom_inv_id
        inv_hom_id := (sigmaRightLeftIso R).inv_hom_id } := rfl

/-- Categorical equivalence between $\Sigma(\mathcal{C}, \Sigma^{\mathcal{D}, R})$ and
$\Sigma(\mathcal{D}, \Sigma^{\mathcal{C}, R})$ induced by `sigmaRightLeftIso`. -/
@[simps!]
noncomputable def sigmaRightLeftEquiv (R : (C × D)ᵒᵖ ⥤ Type w) :
    IndexedBundle (sigmaRightCatPresheaf R) ≌ IndexedBundle (sigmaLeftCatPresheaf R) :=
  Cat.equivOfIso (sigmaRightLeftIso R)

end SymmetryOfSigma

/-! ### Dependent product set of a $\mathbf{Cat}$-valued presheaf and associate functors -/

section CatProductSetAndAssociate

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Dependent product set $\prod_{a \in \mathrm{Ob}_{\mathcal{C}}} \mathcal{P}_0(a)$ of a
$\mathbf{Cat}$-valued presheaf `P : Cᵒᵖ ⥤ Cat`, consisting of object families
`Φ : ∀ a : C, P.obj (op a)` such that for every base morphism `f : a ⟶ b` there exists a fiber
morphism `Φ a ⟶ (P.map f.op).toFunctor.obj (Φ b)`. -/
@[implicit_reducible]
def catPresheafProductSet (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) : Set (∀ a : C, P.obj (op a)) :=
  { Φ | ∀ ⦃a b : C⦄ (f : a ⟶ b), Nonempty (Φ a ⟶ (P.map f.op).toFunctor.obj (Φ b)) }

/-- Definitional expansion of `catPresheafProductSet`. -/
lemma catPresheafProductSet_def (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) :
    catPresheafProductSet P =
      { Φ | ∀ ⦃a b : C⦄ (f : a ⟶ b), Nonempty (Φ a ⟶ (P.map f.op).toFunctor.obj (Φ b)) } := rfl

/-- Characterization of membership in `catPresheafProductSet P`. -/
@[simp, grind =]
lemma mem_catPresheafProductSet_iff {P : Cᵒᵖ ⥤ Cat.{v₂, u₂}} {Φ : ∀ a : C, P.obj (op a)} :
    Φ ∈ catPresheafProductSet P ↔
      ∀ ⦃a b : C⦄ (f : a ⟶ b), Nonempty (Φ a ⟶ (P.map f.op).toFunctor.obj (Φ b)) := Iff.rfl

/-- Pointwise extensionality for elements of `catPresheafProductSet P`. -/
@[ext]
lemma catPresheafProductSet_ext {P : Cᵒᵖ ⥤ Cat.{v₂, u₂}} {Φ Ψ : catPresheafProductSet P}
    (h : ∀ a : C, Φ.1 a = Ψ.1 a) : Φ = Ψ :=
  Subtype.ext (funext h)

/-- Compatibility of `catPresheafProductSet` with `presheafProductSet` under the discrete-category
embedding `typeToCat`. -/
@[grind =]
theorem mem_catPresheafProductSet_typeToCat_iff (P : Cᵒᵖ ⥤ Type w)
    {Φ : ∀ a : C, (P ⋙ typeToCat).obj (op a)} :
    Φ ∈ catPresheafProductSet (P ⋙ typeToCat) ↔
      (fun a ↦ (Φ a).as) ∈ presheafProductSet P := by
  simp only [mem_catPresheafProductSet_iff, mem_presheafProductSet_iff]
  exact forall₂_congr fun a b ↦ forall_congr' fun f ↦
    ⟨fun ⟨h⟩ ↦ (Discrete.eq_of_hom h).symm, fun h ↦ ⟨Discrete.eqToHom h.symm⟩⟩

/-- Canonical bijection between `catPresheafProductSet (P ⋙ typeToCat)` and
`presheafProductSet P`. -/
@[simps]
def catPresheafProductSetTypeToCatEquiv (P : Cᵒᵖ ⥤ Type w) :
    catPresheafProductSet (P ⋙ typeToCat) ≃ presheafProductSet P where
  toFun Φ := ⟨fun a ↦ (Φ.1 a).as, (mem_catPresheafProductSet_typeToCat_iff P).mp Φ.2⟩
  invFun Ψ := ⟨fun a ↦ Discrete.mk (Ψ.1 a), (mem_catPresheafProductSet_typeToCat_iff P).mpr Ψ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit characterization of membership in `catPresheafProductSet (sigmaRightCatPresheaf R)`
via existence of a morphism `ϕ : (Φ a).base ⟶ (Φ b).base` in `D` transporting the second
projection `PresheafElements.sndFamily` along `f ×ₘ ϕ`. -/
theorem mem_catPresheafProductSet_sigmaRight_iff (R : (C × D)ᵒᵖ ⥤ Type w)
    {Φ : ∀ a : C, (sigmaRightCatPresheaf R).obj (op a)} :
    Φ ∈ catPresheafProductSet (sigmaRightCatPresheaf R) ↔
      ∀ ⦃a b : C⦄ (f : a ⟶ b), ∃ ϕ : (Φ a).base ⟶ (Φ b).base,
        R.map (f ×ₘ ϕ).op (PresheafElements.sndFamily (fiberRightPresheaf R b) (Φ b)) =
          PresheafElements.sndFamily (fiberRightPresheaf R a) (Φ a) := by
  simp only [mem_catPresheafProductSet_iff, PresheafElements.sndFamily_apply]
  refine forall₂_congr fun a b ↦ forall_congr' fun f ↦ ⟨fun ⟨m⟩ ↦ ?_, fun ⟨ϕ, hϕ⟩ ↦ ?_⟩
  · rcases (m : PresheafElements.Hom (Φ a) ((sigmaRightReindex R f).obj (Φ b))) with ⟨ϕ, hm⟩
    let ϕ' : (Φ a).base ⟶ (Φ b).base := ϕ
    refine ⟨ϕ', ?_⟩
    change R.map (𝟙 a ×ₘ ϕ').op (R.map (f ×ₘ 𝟙 (Φ b).base).op (Φ b).val) = (Φ a).val at hm
    rw [← types_comp_apply (R.map (f ×ₘ 𝟙 (Φ b).base).op), ← R.map_comp, ← op_comp,
      prod_map_swap_comp f ϕ'] at hm
    exact hm
  · refine ⟨⟨ϕ, ?_⟩⟩
    change R.map (𝟙 a ×ₘ ϕ).op (R.map (f ×ₘ 𝟙 (Φ b).base).op (Φ b).val) = (Φ a).val
    rw [← types_comp_apply (R.map (f ×ₘ 𝟙 (Φ b).base).op), ← R.map_comp, ← op_comp,
      prod_map_swap_comp f ϕ]
    exact hϕ

/-- Predicate expressing that a functor `F : C ⥤ D` is an associate for an element `Φ` of the
product set `catPresheafProductSet (sigmaRightCatPresheaf R)`, realizing the first projections on
objects and fiber morphisms on arrows. -/
structure IsAssociate (R : (C × D)ᵒᵖ ⥤ Type w)
    (Φ : catPresheafProductSet (sigmaRightCatPresheaf R)) (F : C ⥤ D) : Prop where
  /-- Pointwise agreement of `F.obj a` with the first projection `(Φ.1 a).base`. -/
  obj_eq : ∀ a : C, F.obj a = (Φ.1 a).base
  /-- Compatibility of `F.map f` with the fiber elements of `Φ` over every morphism `f : a ⟶ b`
  in `C`. -/
  map_compat : ∀ ⦃a b : C⦄ (f : a ⟶ b),
    (fiberRightPresheaf R a).map (eqToHom (obj_eq a).symm ≫ F.map f ≫ eqToHom (obj_eq b)).op
      (((sigmaRightCatPresheaf R).map f.op).toFunctor.obj (Φ.1 b)).val = (Φ.1 a).val

/-- Unfolded characterization of `IsAssociate R Φ F`. -/
@[grind =]
lemma isAssociate_iff {R : (C × D)ᵒᵖ ⥤ Type w}
    {Φ : catPresheafProductSet (sigmaRightCatPresheaf R)} {F : C ⥤ D} :
    IsAssociate R Φ F ↔
      ∃ h : ∀ a : C, F.obj a = (Φ.1 a).base,
        ∀ ⦃a b : C⦄ (f : a ⟶ b),
          (fiberRightPresheaf R a).map (eqToHom (h a).symm ≫ F.map f ≫ eqToHom (h b)).op
            (((sigmaRightCatPresheaf R).map f.op).toFunctor.obj (Φ.1 b)).val = (Φ.1 a).val :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Bundled fiber morphism `Φ.1 a ⟶ ((sigmaRightCatPresheaf R).map f.op).toFunctor.obj (Φ.1 b)`
witnessed by an associate functor `F` at `f : a ⟶ b`. -/
@[simps]
def IsAssociate.fiberHom {R : (C × D)ᵒᵖ ⥤ Type w}
    {Φ : catPresheafProductSet (sigmaRightCatPresheaf R)} {F : C ⥤ D}
    (h : IsAssociate R Φ F) {a b : C} (f : a ⟶ b) :
    Φ.1 a ⟶ ((sigmaRightCatPresheaf R).map f.op).toFunctor.obj (Φ.1 b) where
  hom := eqToHom (h.obj_eq a).symm ≫ F.map f ≫ eqToHom (h.obj_eq b)
  map_val := h.map_compat f

/-- Product-morphism action equation satisfied by an associate functor `F` for `Φ`. -/
theorem IsAssociate.map_prod_val {R : (C × D)ᵒᵖ ⥤ Type w}
    {Φ : catPresheafProductSet (sigmaRightCatPresheaf R)} {F : C ⥤ D}
    (h : IsAssociate R Φ F) {a b : C} (f : a ⟶ b) :
    R.map (f ×ₘ (eqToHom (h.obj_eq a).symm ≫ F.map f ≫ eqToHom (h.obj_eq b))).op
      (Φ.1 b).val = (Φ.1 a).val := by
  have hmc := h.map_compat f
  rw [fiberRightPresheaf_map_op] at hmc
  change R.map (𝟙 a ×ₘ (eqToHom (h.obj_eq a).symm ≫ F.map f ≫ eqToHom (h.obj_eq b))).op
    (R.map (f ×ₘ 𝟙 (Φ.1 b).base).op (Φ.1 b).val) = (Φ.1 a).val at hmc
  rw [← types_comp_apply (R.map (f ×ₘ 𝟙 (Φ.1 b).base).op), ← R.map_comp, ← op_comp,
    prod_map_swap_comp] at hmc
  exact hmc

/-- Compatibility of the transported fiber elements of `Φ` with the graph-pullback presheaf
`graphPresheaf R F` of an associate functor `F`. -/
theorem IsAssociate.graphPresheaf_map_val {R : (C × D)ᵒᵖ ⥤ Type w}
    {Φ : catPresheafProductSet (sigmaRightCatPresheaf R)} {F : C ⥤ D}
    (h : IsAssociate R Φ F) {a b : C} (f : a ⟶ b) :
    (graphPresheaf R F).map f.op (R.map (𝟙 b ×ₘ eqToHom (h.obj_eq b)).op (Φ.1 b).val) =
      R.map (𝟙 a ×ₘ eqToHom (h.obj_eq a)).op (Φ.1 a).val := by
  rw [graphPresheaf_map_op, ← h.map_prod_val f,
    ← types_comp_apply (R.map (𝟙 b ×ₘ eqToHom (h.obj_eq b)).op),
    ← types_comp_apply (R.map _), ← R.map_comp, ← R.map_comp, ← op_comp, ← op_comp]
  congr 2
  ext; simp

end CatProductSetAndAssociate

/-! ### The product category $\Pi(\mathcal{C}, \Sigma^{\mathcal{D}, R})$ -/

section ProductCategoryDef

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Object of the product category $\Pi(\mathcal{C}, \Sigma^{\mathcal{D}, R})$ associated to
`R : (C × D)ᵒᵖ ⥤ Type w`, consisting of a family `family` in
`catPresheafProductSet (sigmaRightCatPresheaf R)` equipped with an associate functor
`functor : C ⥤ D`. -/
structure ProductCategory (R : (C × D)ᵒᵖ ⥤ Type w) : Type (max u₁ v₁ u₂ v₂ w) where
  /-- Dependent family in the product set of `sigmaRightCatPresheaf R`. -/
  family : catPresheafProductSet (sigmaRightCatPresheaf R)
  /-- Associate functor realizing the base components and reindexing morphisms of `family`. -/
  functor : C ⥤ D
  /-- Proof that `functor` is an associate for `family`. -/
  isAssociate : IsAssociate R family functor

namespace ProductCategory

/-- Extensionality for objects of `ProductCategory R` via equality of underlying families and
associate functors. -/
@[ext]
lemma ext {R : (C × D)ᵒᵖ ⥤ Type w} {X Y : ProductCategory R}
    (h₁ : X.family = Y.family) (h₂ : X.functor = Y.functor) : X = Y := by
  rcases X with ⟨fam₁, F₁, _⟩
  rcases Y with ⟨fam₂, F₂, _⟩
  dsimp only at h₁ h₂
  subst h₁ h₂
  rfl

/-- Morphism `X ⟶ Y` in `ProductCategory R`: a natural transformation
`natTrans : X.functor ⟶ Y.functor` compatible componentwise with `R` on the second projections of
`X.family` and `Y.family`. -/
@[ext]
structure Hom {R : (C × D)ᵒᵖ ⥤ Type w} (X Y : ProductCategory R) : Type (max u₁ v₂) where
  /-- Underlying natural transformation between associate functors. -/
  natTrans : X.functor ⟶ Y.functor
  /-- Pointwise compatibility of `natTrans` with the fiber elements of `X.family` and
  `Y.family`. -/
  compat : ∀ a : C,
    R.map (𝟙 a ×ₘ (eqToHom (X.isAssociate.obj_eq a).symm ≫ natTrans.app a ≫
      eqToHom (Y.isAssociate.obj_eq a))).op (Y.family.1 a).val = (X.family.1 a).val := by
    cat_disch

attribute [simp, grind =] Hom.compat

/-- Category structure on `ProductCategory R` with identities and composition inherited from
natural transformations in `C ⥤ D`. -/
instance instCategory (R : (C × D)ᵒᵖ ⥤ Type w) : Category.{max u₁ v₂} (ProductCategory R) where
  Hom := Hom
  id X :=
    { natTrans := 𝟙 X.functor
      compat := fun a ↦ by
        have h : 𝟙 a ×ₘ (eqToHom (X.isAssociate.obj_eq a).symm ≫
            NatTrans.app (𝟙 X.functor) a ≫
            eqToHom (X.isAssociate.obj_eq a)) = 𝟙 (a, (X.family.1 a).base) := by
          ext <;> simp
        rw [h, op_id, R.map_id, types_id_apply] }
  comp {X Y Z} f g :=
    { natTrans := f.natTrans ≫ g.natTrans
      compat := fun a ↦ by
        have h : 𝟙 a ×ₘ (eqToHom (X.isAssociate.obj_eq a).symm ≫
            NatTrans.app (f.natTrans ≫ g.natTrans) a ≫
            eqToHom (Z.isAssociate.obj_eq a)) =
          (𝟙 a ×ₘ (eqToHom (X.isAssociate.obj_eq a).symm ≫ f.natTrans.app a ≫
            eqToHom (Y.isAssociate.obj_eq a))) ≫
          (𝟙 a ×ₘ (eqToHom (Y.isAssociate.obj_eq a).symm ≫ g.natTrans.app a ≫
            eqToHom (Z.isAssociate.obj_eq a))) := by
          ext <;> simp
        rw [h, op_comp, R.map_comp, types_comp_apply, g.compat a, f.compat a] }
  id_comp f := Hom.ext (Category.id_comp f.natTrans)
  comp_id f := Hom.ext (Category.comp_id f.natTrans)
  assoc f g h := Hom.ext (Category.assoc f.natTrans g.natTrans h.natTrans)

/-- Underlying natural transformation of the identity morphism in `ProductCategory R`. -/
@[simp, grind =]
lemma id_natTrans {R : (C × D)ᵒᵖ ⥤ Type w} (X : ProductCategory R) :
    (𝟙 X : X ⟶ X).natTrans = 𝟙 X.functor := rfl

/-- Underlying natural transformation of a composite morphism in `ProductCategory R`. -/
@[simp, grind =]
lemma comp_natTrans {R : (C × D)ᵒᵖ ⥤ Type w} {X Y Z : ProductCategory R}
    (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).natTrans = f.natTrans ≫ g.natTrans := rfl

/-- Constructor for morphisms in `ProductCategory R`. -/
abbrev homMk {R : (C × D)ᵒᵖ ⥤ Type w} {X Y : ProductCategory R} (η : X.functor ⟶ Y.functor)
    (hη : ∀ a : C, R.map (𝟙 a ×ₘ (eqToHom (X.isAssociate.obj_eq a).symm ≫ η.app a ≫
      eqToHom (Y.isAssociate.obj_eq a))).op (Y.family.1 a).val = (X.family.1 a).val := by
      cat_disch) : X ⟶ Y :=
  ⟨η, hη⟩

/-- Extensionality for morphisms in `ProductCategory R` via their underlying natural
transformations. -/
@[ext]
lemma hom_ext {R : (C × D)ᵒᵖ ⥤ Type w} {X Y : ProductCategory R} {f g : X ⟶ Y}
    (h : f.natTrans = g.natTrans) : f = g :=
  Hom.ext h

/-- Underlying natural transformation of `eqToHom` in `ProductCategory R`. -/
@[simp, grind =]
lemma eqToHom_natTrans {R : (C × D)ᵒᵖ ⥤ Type w} {X Y : ProductCategory R} (h : X = Y) :
    (eqToHom h).natTrans = eqToHom (congrArg ProductCategory.functor h) := by
  subst h
  rfl

/-- Construct an isomorphism in `ProductCategory R` from a natural isomorphism of associate
functors compatible with `R`. -/
@[simps!]
def isoMk {R : (C × D)ᵒᵖ ⥤ Type w} {X Y : ProductCategory R} (e : X.functor ≅ Y.functor)
    (he : ∀ a : C, R.map (𝟙 a ×ₘ (eqToHom (X.isAssociate.obj_eq a).symm ≫ e.hom.app a ≫
      eqToHom (Y.isAssociate.obj_eq a))).op (Y.family.1 a).val = (X.family.1 a).val := by
      cat_disch) : X ≅ Y where
  hom := ⟨e.hom, he⟩
  inv :=
    { natTrans := e.inv
      compat := fun a ↦ by
        rw [← he a, ← types_comp_apply (R.map _) (R.map _), ← R.map_comp, ← op_comp]
        have h : (𝟙 a ×ₘ (eqToHom (Y.isAssociate.obj_eq a).symm ≫ e.inv.app a ≫
            eqToHom (X.isAssociate.obj_eq a))) ≫
          (𝟙 a ×ₘ (eqToHom (X.isAssociate.obj_eq a).symm ≫ e.hom.app a ≫
            eqToHom (Y.isAssociate.obj_eq a))) = 𝟙 (a, (Y.family.1 a).base) := by
          ext <;> simp
        rw [h, op_id, R.map_id, types_id_apply] }
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- Forgetful functor $\Pi(\mathcal{C}, \Sigma^{\mathcal{D}, R}) \to \mathrm{Fun}(\mathcal{C},
\mathcal{D})$ projecting onto the associate functor. -/
@[implicit_reducible, simps]
def functorProj (R : (C × D)ᵒᵖ ⥤ Type w) : ProductCategory R ⥤ (C ⥤ D) where
  obj X := X.functor
  map f := f.natTrans

/-- Definitional expansion of `ProductCategory.functorProj`. -/
lemma functorProj_def (R : (C × D)ᵒᵖ ⥤ Type w) :
    functorProj R = { obj := fun X ↦ X.functor, map := fun f ↦ f.natTrans } := rfl

/-- Characterization of isomorphisms in `ProductCategory R` via their underlying natural
transformations. -/
theorem isIso_iff_isIso_natTrans {R : (C × D)ᵒᵖ ⥤ Type w} {X Y : ProductCategory R} (f : X ⟶ Y) :
    IsIso f ↔ IsIso f.natTrans :=
  ⟨fun ⟨⟨g, hfg, hgf⟩⟩ ↦ ⟨⟨g.natTrans, congrArg Hom.natTrans hfg, congrArg Hom.natTrans hgf⟩⟩,
    fun _ ↦ ⟨(isoMk (asIso f.natTrans) f.compat).inv,
      (isoMk (asIso f.natTrans) f.compat).hom_inv_id,
      (isoMk (asIso f.natTrans) f.compat).inv_hom_id⟩⟩

end ProductCategory

end ProductCategoryDef

/-! ### Distributivity of $\Pi$ over $\Sigma$: $\Pi(\mathcal{C}, \Sigma^{\mathcal{D}, R}) \cong
\Sigma(\mathrm{Fun}(\mathcal{C}, \mathcal{D}), \Pi R)$ -/

section DistributivityIso

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Forward distributivity functor $\mathrm{AC} : \Pi(\mathcal{C}, \Sigma^{\mathcal{D}, R}) \to
\Sigma(\mathrm{Fun}(\mathcal{C}, \mathcal{D}), \Pi R)$ sending `(Φ, F)` to `(F, Φ*)` where
`Φ*_a` transports `(Φ_a).val` along `eqToHom (obj_eq a)`, and acting as the identity on underlying
natural transformations. -/
@[implicit_reducible, simps!]
def acFunctor (R : (C × D)ᵒᵖ ⥤ Type w) :
    ProductCategory R ⥤ PresheafElements (piPresheaf R) where
  obj X :=
    { base := X.functor
      val := ⟨fun a ↦ R.map (𝟙 a ×ₘ eqToHom (X.isAssociate.obj_eq a)).op (X.family.1 a).val,
        fun {_ _} f ↦ X.isAssociate.graphPresheaf_map_val f⟩ }
  map {X Y} f :=
    { hom := f.natTrans
      map_val := by
        refine presheafProductSet_ext fun a ↦ ?_
        rw [piPresheaf_map_op_val]
        dsimp only
        rw [← f.compat a, ← types_comp_apply (R.map _) (R.map _),
          ← types_comp_apply (R.map _) (R.map _), ← R.map_comp, ← R.map_comp, ← op_comp, ← op_comp]
        congr 2
        ext; simp }
  map_id _ := PresheafElements.hom_ext (by simp)
  map_comp _ _ := PresheafElements.hom_ext (by simp)

/-- Definitional expansion of `acFunctor`. -/
lemma acFunctor_def (R : (C × D)ᵒᵖ ⥤ Type w) :
    acFunctor R =
      { obj := fun X ↦
          { base := X.functor
            val := ⟨fun a ↦ R.map (𝟙 a ×ₘ eqToHom (X.isAssociate.obj_eq a)).op (X.family.1 a).val,
              fun {_ _} f ↦ X.isAssociate.graphPresheaf_map_val f⟩ }
        map := fun f ↦ { hom := f.natTrans, map_val := ((acFunctor R).map f).map_val }
        map_id := (acFunctor R).map_id
        map_comp := (acFunctor R).map_comp } := rfl

/-- Inverse distributivity functor $\mathrm{CA} : \Sigma(\mathrm{Fun}(\mathcal{C}, \mathcal{D}),
\Pi R) \to \Pi(\mathcal{C}, \Sigma^{\mathcal{D}, R})$ sending `(F, Φ*)` to `((a ↦ (F(a), Φ*_a)),
F)` and acting as the identity on underlying natural transformations. -/
@[implicit_reducible, simps!]
def caFunctor (R : (C × D)ᵒᵖ ⥤ Type w) :
    PresheafElements (piPresheaf R) ⥤ ProductCategory R where
  obj Y :=
    { family :=
        ⟨fun a ↦ ⟨Y.base.obj a, Y.val.1 a⟩,
          (mem_catPresheafProductSet_sigmaRight_iff R).mpr fun {_ _} f ↦
            ⟨Y.base.map f, presheafProductSet_map_val Y.val f⟩⟩
      functor := Y.base
      isAssociate :=
        { obj_eq := fun _ ↦ rfl
          map_compat := fun {a b} f ↦ by
            rw [fiberRightPresheaf_map_op]
            change R.map (𝟙 a ×ₘ (eqToHom rfl ≫ Y.base.map f ≫ eqToHom rfl)).op
              (R.map (f ×ₘ 𝟙 (Y.base.obj b)).op (Y.val.1 b)) = Y.val.1 a
            rw [← types_comp_apply (R.map (f ×ₘ 𝟙 (Y.base.obj b)).op), ← R.map_comp, ← op_comp]
            have h : (𝟙 a ×ₘ (eqToHom rfl ≫ Y.base.map f ≫ eqToHom rfl)) ≫
                (f ×ₘ 𝟙 (Y.base.obj b)) = f ×ₘ Y.base.map f := by
              ext <;> simp
            rw [h]
            exact presheafProductSet_map_val Y.val f } }
  map {Y Z} g :=
    { natTrans := g.hom
      compat := fun a ↦ by
        have h : 𝟙 a ×ₘ (eqToHom rfl ≫ g.hom.app a ≫ eqToHom rfl) = 𝟙 a ×ₘ g.hom.app a := by
          ext <;> simp
        dsimp only
        rw [h, ← piPresheaf_map_op_val R g.hom Z.val a, g.map_val] }
  map_id _ := ProductCategory.hom_ext (by simp)
  map_comp _ _ := ProductCategory.hom_ext (by simp)

/-- Definitional expansion of `caFunctor`. -/
lemma caFunctor_def (R : (C × D)ᵒᵖ ⥤ Type w) :
    caFunctor R =
      { obj := fun Y ↦ ((caFunctor R).obj Y)
        map := fun g ↦ { natTrans := g.hom, compat := ((caFunctor R).map g).compat }
        map_id := (caFunctor R).map_id
        map_comp := (caFunctor R).map_comp } := rfl

/-- `acFunctor R` followed by `caFunctor R` is strictly the identity functor on
`ProductCategory R`. -/
@[simp, grind =]
theorem acFunctor_comp_caFunctor (R : (C × D)ᵒᵖ ⥤ Type w) :
    acFunctor R ⋙ caFunctor R = 𝟭 (ProductCategory R) := by
  have hobj : ∀ X : ProductCategory R, (acFunctor R ⋙ caFunctor R).obj X = X := fun X ↦ by
    refine ProductCategory.ext (catPresheafProductSet_ext fun a ↦ ?_) rfl
    refine PresheafElements.ext (X.isAssociate.obj_eq a) ?_
    have hop : eqToHom (congrArg op (X.isAssociate.obj_eq a)) =
        (eqToHom (X.isAssociate.obj_eq a).symm).op := by
      simp
    rw [hop, fiberRightPresheaf_map_op]
    change R.map (𝟙 a ×ₘ eqToHom (X.isAssociate.obj_eq a).symm).op
      (R.map (𝟙 a ×ₘ eqToHom (X.isAssociate.obj_eq a)).op (X.family.1 a).val) =
      (X.family.1 a).val
    rw [← types_comp_apply (R.map _) (R.map _), ← R.map_comp, ← op_comp]
    have hid : (𝟙 a ×ₘ eqToHom (X.isAssociate.obj_eq a).symm) ≫
        (𝟙 a ×ₘ eqToHom (X.isAssociate.obj_eq a)) = 𝟙 (a, (X.family.1 a).base) := by
      ext <;> simp
    rw [hid, op_id, R.map_id, types_id_apply]
  refine CategoryTheory.Functor.ext hobj (fun _ _ _ ↦ ProductCategory.hom_ext (by simp))

/-- `caFunctor R` followed by `acFunctor R` is strictly the identity functor on
`PresheafElements (piPresheaf R)`. -/
@[simp, grind =]
theorem caFunctor_comp_acFunctor (R : (C × D)ᵒᵖ ⥤ Type w) :
    caFunctor R ⋙ acFunctor R = 𝟭 (PresheafElements (piPresheaf R)) := by
  have hobj : ∀ Y : PresheafElements (piPresheaf R),
      (caFunctor R ⋙ acFunctor R).obj Y = Y := fun Y ↦ by
    refine PresheafElements.ext rfl ?_
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, types_id_apply]
    refine presheafProductSet_ext fun a ↦ ?_
    change R.map (𝟙 a ×ₘ eqToHom rfl).op (Y.val.1 a) = Y.val.1 a
    rw [eqToHom_refl]
    exact map_id_prod_apply R a (Y.base.obj a) (Y.val.1 a)
  refine CategoryTheory.Functor.ext hobj (fun _ _ _ ↦ PresheafElements.hom_ext (by simp))

/-- Strict isomorphism in `Cat` establishing the categorical distributivity of $\Pi$ over $\Sigma$:
$\Pi(\mathcal{C}, \Sigma^{\mathcal{D}, R}) \cong
\Sigma(\mathrm{Fun}(\mathcal{C}, \mathcal{D}), \Pi R)$. -/
@[simps]
def productCategoryIso (R : (C × D)ᵒᵖ ⥤ Type w) :
    Cat.of (ProductCategory R) ≅ Cat.of (PresheafElements (piPresheaf R)) where
  hom := (acFunctor R).toCatHom
  inv := (caFunctor R).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (acFunctor_comp_caFunctor R)
  inv_hom_id := congrArg Functor.toCatHom (caFunctor_comp_acFunctor R)

/-- Definitional expansion of `productCategoryIso`. -/
lemma productCategoryIso_def (R : (C × D)ᵒᵖ ⥤ Type w) :
    productCategoryIso R =
      { hom := (acFunctor R).toCatHom
        inv := (caFunctor R).toCatHom
        hom_inv_id := (productCategoryIso R).hom_inv_id
        inv_hom_id := (productCategoryIso R).inv_hom_id } := rfl

/-- Categorical equivalence between `ProductCategory R` and `PresheafElements (piPresheaf R)`
induced by `productCategoryIso`. -/
@[simps!]
noncomputable def productCategoryEquiv (R : (C × D)ᵒᵖ ⥤ Type w) :
    ProductCategory R ≌ PresheafElements (piPresheaf R) :=
  Cat.equivOfIso (productCategoryIso R)

/-- Definitional expansion of `productCategoryEquiv`. -/
lemma productCategoryEquiv_def (R : (C × D)ᵒᵖ ⥤ Type w) :
    productCategoryEquiv R = Cat.equivOfIso (productCategoryIso R) := rfl

/-- `acFunctor R` commutes strictly with the base projections onto the functor category `C ⥤ D`. -/
@[simp, grind =]
theorem acFunctor_comp_fst (R : (C × D)ᵒᵖ ⥤ Type w) :
    acFunctor R ⋙ PresheafElements.fst (piPresheaf R) = ProductCategory.functorProj R := rfl

/-- `caFunctor R` commutes strictly with the base projections onto the functor category `C ⥤ D`. -/
@[simp, grind =]
theorem caFunctor_comp_functorProj (R : (C × D)ᵒᵖ ⥤ Type w) :
    caFunctor R ⋙ ProductCategory.functorProj R = PresheafElements.fst (piPresheaf R) := rfl

end DistributivityIso

/-! ### Concrete non-degenerate intended-domain inhabitation witnesses -/

section NonVacuity

open Limits WalkingParallelPair WalkingParallelPairHom

/-- Single-variable factor presheaf on `WalkingParallelPair` sending `op one` to `Bool × Bool`,
`op zero` to `Bool`, `left.op` to `Prod.fst`, and `right.op` to `Prod.snd`. -/
@[implicit_reducible]
def parallelPairFactor : WalkingParallelPairᵒᵖ ⥤ Type where
  obj X :=
    match unop X with
    | zero => Bool
    | one => Bool × Bool
  map {X Y} f :=
    match X, Y, f.unop with
    | op one, op zero, left => TypeCat.ofHom _root_.Prod.fst
    | op one, op zero, right => TypeCat.ofHom _root_.Prod.snd
    | op zero, op zero, WalkingParallelPairHom.id zero => 𝟙 Bool
    | op one, op one, WalkingParallelPairHom.id one => 𝟙 (Bool × Bool)
  map_id X := by rcases X with ⟨_ | _⟩ <;> rfl
  map_comp {X Y Z} f g := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> rcases Z with ⟨_ | _⟩ <;>
      rcases f with ⟨_ | _ | _⟩ <;> rcases g with ⟨_ | _ | _⟩ <;> rfl

/-- Concrete non-degenerate two-variable presheaf on
`WalkingParallelPair × WalkingParallelPair` whose left and right slices both distinguish the
parallel morphisms `left` and `right`. -/
@[implicit_reducible]
def parallelPairBipresheaf : (WalkingParallelPair × WalkingParallelPair)ᵒᵖ ⥤ Type where
  obj X :=
    parallelPairFactor.obj (op (unop X).1) × parallelPairFactor.obj (op (unop X).2)
  map f :=
    TypeCat.ofHom fun p ↦
      (parallelPairFactor.map f.unop.1.op p.1, parallelPairFactor.map f.unop.2.op p.2)
  map_id X := by
    rcases X with ⟨⟨_ | _, _ | _⟩⟩ <;> rfl
  map_comp {X Y Z} f g := by
    rcases X with ⟨⟨_ | _, _ | _⟩⟩ <;> rcases Y with ⟨⟨_ | _, _ | _⟩⟩ <;>
      rcases Z with ⟨⟨_ | _, _ | _⟩⟩ <;> rcases f with ⟨⟨_ | _ | _, _ | _ | _⟩⟩ <;>
      rcases g with ⟨⟨_ | _ | _, _ | _ | _⟩⟩ <;> rfl

private def constZeroObj (b : Bool) : ProductCategory parallelPairBipresheaf :=
  (caFunctor parallelPairBipresheaf).obj
    { base := (Functor.const WalkingParallelPair).obj zero
      val :=
        ⟨fun a ↦
          match a with
          | zero => (false, b)
          | one => ((false, false), b),
          fun {a₁ a₂} f ↦ by
            rcases a₁ with _ | _ <;> rcases a₂ with _ | _ <;> rcases f with _ | _ | _ <;> rfl⟩ }

private def constOneObj (b₁ b₂ : Bool) : ProductCategory parallelPairBipresheaf :=
  (caFunctor parallelPairBipresheaf).obj
    { base := (Functor.const WalkingParallelPair).obj one
      val :=
        ⟨fun a ↦
          match a with
          | zero => (false, (b₁, b₂))
          | one => ((false, false), (b₁, b₂)),
          fun {a₁ a₂} f ↦ by
            rcases a₁ with _ | _ <;> rcases a₂ with _ | _ <;> rcases f with _ | _ | _ <;> rfl⟩ }

private def idFunctorObj : ProductCategory parallelPairBipresheaf :=
  (caFunctor parallelPairBipresheaf).obj
    { base := 𝟭 WalkingParallelPair
      val :=
        ⟨fun a ↦
          match a with
          | zero => (true, true)
          | one => ((true, true), (true, true)),
          fun {a₁ a₂} f ↦ by
            rcases a₁ with _ | _ <;> rcases a₂ with _ | _ <;> rcases f with _ | _ | _ <;> rfl⟩ }

private def natTransConstLeft :
    ((Functor.const WalkingParallelPair).obj zero : WalkingParallelPair ⥤ WalkingParallelPair) ⟶
      (Functor.const WalkingParallelPair).obj one where
  app _ := left
  naturality {_ _} f := by rcases f with _ | _ | _ <;> simp

private def natTransConstRight :
    ((Functor.const WalkingParallelPair).obj zero : WalkingParallelPair ⥤ WalkingParallelPair) ⟶
      (Functor.const WalkingParallelPair).obj one where
  app _ := right
  naturality {_ _} f := by rcases f with _ | _ | _ <;> simp

/-- `ProductCategory parallelPairBipresheaf` is nontrivial and contains objects with distinct
underlying functors (including the non-constant identity functor) as well as distinct objects
sharing the same underlying associate functor. -/
theorem nontrivial_and_distinct_functors_productCategory :
    Nontrivial (ProductCategory parallelPairBipresheaf) ∧
      (∃ X Y : ProductCategory parallelPairBipresheaf, X.functor ≠ Y.functor) ∧
      (∃ X₁ X₂ : ProductCategory parallelPairBipresheaf, X₁ ≠ X₂ ∧ X₁.functor = X₂.functor) := by
  refine ⟨⟨constZeroObj true, idFunctorObj, ?_⟩,
    ⟨constZeroObj true, idFunctorObj, ?_⟩,
    ⟨constZeroObj true, constZeroObj false, ?_, rfl⟩⟩
  · intro h
    have hf : (constZeroObj true).functor.obj one = idFunctorObj.functor.obj one :=
      congrArg (fun Z ↦ Z.functor.obj one) h
    change zero = one at hf
    nomatch hf
  · intro h
    have hf : (constZeroObj true).functor.obj one = idFunctorObj.functor.obj one :=
      congrArg (fun F ↦ F.obj one) h
    change zero = one at hf
    nomatch hf
  · intro h
    have hfam : (constZeroObj true).family.1 zero = (constZeroObj false).family.1 zero :=
      congrArg (fun Z : ProductCategory parallelPairBipresheaf ↦ Z.family.1 zero) h
    have hval : HEq ((false, true) : Bool × Bool) (false, false) :=
      (PresheafElements.mk.inj hfam).2
    rw [heq_eq_eq] at hval
    nomatch hval

/-- `ProductCategory parallelPairBipresheaf` admits distinct non-isomorphism morphisms between
distinct objects that are mapped faithfully to distinct morphisms by `productCategoryIso`. -/
theorem exists_nonIso_and_faithful_productCategoryIso :
    ∃ (X Y : ProductCategory parallelPairBipresheaf) (f₁ f₂ : X ⟶ Y),
      X ≠ Y ∧ f₁ ≠ f₂ ∧ ¬ IsIso f₁ ∧
        (productCategoryIso parallelPairBipresheaf).hom.toFunctor.map f₁ ≠
          (productCategoryIso parallelPairBipresheaf).hom.toFunctor.map f₂ := by
  let X := constZeroObj true
  let Y := constOneObj true true
  let f₁ : X ⟶ Y :=
    { natTrans := natTransConstLeft
      compat := fun a ↦ by rcases a with _ | _ <;> rfl }
  let f₂ : X ⟶ Y :=
    { natTrans := natTransConstRight
      compat := fun a ↦ by rcases a with _ | _ <;> rfl }
  refine ⟨X, Y, f₁, f₂, ?_, ?_, ?_, ?_⟩
  · intro hXY
    have hobj : X.functor.obj zero = Y.functor.obj zero :=
      congrArg (fun Z ↦ Z.functor.obj zero) hXY
    change zero = one at hobj
    nomatch hobj
  · intro hf
    have happ : f₁.natTrans.app zero = f₂.natTrans.app zero :=
      congrArg (fun m : X ⟶ Y ↦ m.natTrans.app zero) hf
    change (left : zero ⟶ one) = right at happ
    nomatch happ
  · intro hIso
    rw [ProductCategory.isIso_iff_isIso_natTrans] at hIso
    have hinv : one ⟶ zero := (inv f₁.natTrans).app zero
    nomatch hinv
  · intro hmap
    have happ : f₁.natTrans.app zero = f₂.natTrans.app zero :=
      congrArg (fun m ↦ m.hom.app zero) hmap
    change (left : zero ⟶ one) = right at happ
    nomatch happ

end NonVacuity

end Papers.arxiv_2109_04239

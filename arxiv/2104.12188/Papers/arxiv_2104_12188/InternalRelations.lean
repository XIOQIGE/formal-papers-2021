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

public import Papers.arxiv_2104_12188.Defs
public import Papers.arxiv_2104_12188.CoextensiveCategory
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Categorical Internal Relations, Reflexive Relations, and Subproduct Reflexive Relations

Formalization of Definition 3.4 (``), Proposition 3.6
(``), Corollary 3.7 (``), and Corollary 3.8
(``) from Section 3 (`coextensive.tex:644–704`) of D. N. Broodryk,
*Characterization of coextensive varieties of universal algebras II* (`arXiv:2104.12188`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_12188.jointlyMono₂_iff_mono_lift`,
  `Papers.arxiv_2104_12188.mono_iff_jointlyMono₂_fst_snd`: equivalence between jointly monic
  spans `(d₀ : R ⟶ A, d₁ : R ⟶ B)` and monomorphisms `R ⟶ A ⨯ B`.
* `Papers.arxiv_2104_12188.defRelation_literal_erratum_counterexample`: refutation in `Type` of
  the literal gloss in Definition 3.4 (`coextensive.tex:644`).
* `Papers.arxiv_2104_12188.rrelProp`, `Papers.arxiv_2104_12188.RRel`,
  `Papers.arxiv_2104_12188.RRelObj`, `Papers.arxiv_2104_12188.RelObj`,
  `Papers.arxiv_2104_12188.RelObjInitial`, `Papers.arxiv_2104_12188.SPRRelObj`,
  `Papers.arxiv_2104_12188.SPRRelObjInitial`: full subcategories `\textbf{RRel}_{A,X}`,
  `\textbf{RRel}_A`, `\textbf{Rel}_A`, and `\textbf{SPRRel}_{X,Y}` of coslice categories.
* `Papers.arxiv_2104_12188.rrelProdRestrictFunctor`,
  `Papers.arxiv_2104_12188.rrelProdRestrictFunctor_isEquivalence_of_isCoextensive`:
  generalized form of Proposition 3.6 (omitting the unused monomorphism hypotheses on
  `i_X, i_Y`).
* `Papers.arxiv_2104_12188.rrelObjProdRestrictFunctor`,
  `Papers.arxiv_2104_12188.rrelObjProdRestrictFunctor_isEquivalence_of_isCoextensive`,
  `Papers.arxiv_2104_12188.sprRelRestrictFunctor`,
  `Papers.arxiv_2104_12188.sprRelRestrictFunctor_isEquivalence_of_isCoextensive`:
  Corollaries 3.7 and 3.8.

## Source correspondence

* `coextensive.tex` (`arXiv:2104.12188`, `v1`):
  - Definition 3.4 (`coextensive.tex:644–651, 699–701`): `jointlyMono₂_iff_mono_lift`,
    `mono_iff_jointlyMono₂_fst_snd`, `rrelProp`, `RRel`, `RRelObj`, `RelObj`, `SPRRelObj`.
  - Proposition 3.6 (`coextensive.tex:689–692`): `rrelProdRestrictFunctor`,
    `rrelProdRestrictFunctor_isEquivalence_of_isCoextensive` (generalized by dropping the unused
    `Mono i_X` and `Mono i_Y` assumptions).
  - Corollary 3.7 (`coextensive.tex:696–697`): `rrelObjProdRestrictFunctor`,
    `rrelObjProdRestrictFunctor_isEquivalence_of_isCoextensive`.
  - Corollary 3.8 (`coextensive.tex:702–703`): `sprRelRestrictFunctor`,
    `sprRelRestrictFunctor_isEquivalence_of_isCoextensive`.

## Formalization Notes

* Definition 3.4 (`coextensive.tex:644`): literally glosses jointly monic `(d₀, d₁)` as
  `e₀ ∘ d₀ = e₁ ∘ d₁ → e₀ = e₁`; refuted in both directions by
  `defRelation_literal_erratum_counterexample`. Also `coextensive.tex:700` writes
  `\textbf{RRel}_{X, 0}` as a minor notation slip for `\textbf{RRel}_{A, 0}`.
-/

public section

namespace Papers.arxiv_2104_12188

open CategoryTheory CategoryTheory.Limits

universe v u

/-! ### Definition 3.4: Internal Relations and Subcategories of Reflexive Relations -/

section InternalRelationDefs

/-- In a category with binary products, a span `(d₀ : R ⟶ A, d₁ : R ⟶ B)` is jointly monic
if and only if the induced pairing `Limits.prod.lift d₀ d₁ : R ⟶ A ⨯ B` is a monomorphism
(`coextensive.tex:647`). -/
theorem jointlyMono₂_iff_mono_lift {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {R A B : C} (d₀ : R ⟶ A) (d₁ : R ⟶ B) :
    JointlyMono₂ d₀ d₁ ↔ Mono (Limits.prod.lift d₀ d₁) := by
  refine ⟨fun h ↦ ⟨fun {Z} f g hfg ↦ ?_⟩, fun h ↦ ⟨fun {Z} f g h₀ h₁ ↦ ?_⟩⟩
  · refine h.right_cancellation f g ?_ ?_
    · have hf := congrArg (· ≫ Limits.prod.fst) hfg
      simpa only [Category.assoc, Limits.prod.lift_fst] using hf
    · have hs := congrArg (· ≫ Limits.prod.snd) hfg
      simpa only [Category.assoc, Limits.prod.lift_snd] using hs
  · refine (cancel_mono (Limits.prod.lift d₀ d₁)).mp ?_
    apply Limits.prod.hom_ext
    · simpa only [Category.assoc, Limits.prod.lift_fst] using h₀
    · simpa only [Category.assoc, Limits.prod.lift_snd] using h₁

/-- In a category with binary products, a morphism `d : R ⟶ A ⨯ B` is a monomorphism if and
only if its coordinate projections `(d ≫ Limits.prod.fst, d ≫ Limits.prod.snd)` are jointly
monic (`coextensive.tex:647`). -/
theorem mono_iff_jointlyMono₂_fst_snd {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {R A B : C} (d : R ⟶ A ⨯ B) :
    Mono d ↔ JointlyMono₂ (d ≫ Limits.prod.fst) (d ≫ Limits.prod.snd) := by
  rw [jointlyMono₂_iff_mono_lift]
  have heq : Limits.prod.lift (d ≫ Limits.prod.fst) (d ≫ Limits.prod.snd) = d := by
    apply Limits.prod.hom_ext <;> simp
  rw [heq]

/-- Compiled-source erratum disproof for Definition 3.4 (`coextensive.tex:644`): the literal
second sentence glosses joint monicity of `(d₀ : R ⟶ A, d₁ : R ⟶ B)` as
`∀ C (e₀ : A ⟶ C) (e₁ : B ⟶ C), e₀ ∘ d₀ = e₁ ∘ d₁ → e₀ = e₁` (which is neither well-typed in
general unless `A = B` nor equivalent to joint monicity). Both implications fail in `Type`:
`(PUnit, Bool, Bool, const true, const true)` is jointly monic yet violates the literal
condition, while `(Bool, PUnit, PUnit, const (), const ())` satisfies the literal condition yet
is not jointly monic. -/
theorem defRelation_literal_erratum_counterexample :
    (let d₀ : PUnit → Bool := fun _ ↦ true
     let d₁ : PUnit → Bool := fun _ ↦ true
     JointlyMono₂ (TypeCat.ofHom d₀) (TypeCat.ofHom d₁) ∧
       ∃ (C : Type) (e₀ e₁ : Bool → C), e₀ ∘ d₀ = e₁ ∘ d₁ ∧ e₀ ≠ e₁) ∧
    (let d₀' : Bool → PUnit := fun _ ↦ ()
     let d₁' : Bool → PUnit := fun _ ↦ ()
     (∀ (C : Type) (e₀ e₁ : PUnit → C), e₀ ∘ d₀' = e₁ ∘ d₁' → e₀ = e₁) ∧
       ¬ JointlyMono₂ (TypeCat.ofHom d₀') (TypeCat.ofHom d₁')) := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨fun {Y} f g _ _ ↦ ?_⟩, Bool, id, (fun _ ↦ true), rfl, fun h ↦ ?_⟩
    · ext y
    · exact Bool.noConfusion (congrFun h false)
  · refine ⟨fun C e₀ e₁ h ↦ funext fun () ↦ congrFun h true, fun hjm ↦ ?_⟩
    have heq : TypeCat.ofHom (fun _ : PUnit ↦ true) = TypeCat.ofHom (fun _ : PUnit ↦ false) :=
      hjm.right_cancellation _ _ rfl rfl
    have htrue : (true : Bool) = false :=
      congrFun (congrArg TypeCat.homEquiv heq) ()
    exact Bool.noConfusion htrue

/-- Predicate on `Under X` characterizing internal relations `d : r.right ⟶ A ⨯ A` on `A` that
are reflexive along `i : X ⟶ A`, i.e. `r.hom ≫ d = i ≫ Δ_A` (`coextensive.tex:651`). -/
def rrelProp {C : Type u} [Category.{v} C] [HasBinaryProducts C] {A X : C} (i : X ⟶ A) :
    ObjectProperty (Under X) :=
  fun r ↦ ∃ d : r.right ⟶ A ⨯ A, Mono d ∧ r.hom ≫ d = i ≫ Limits.prod.lift (𝟙 A) (𝟙 A)

/-- Definitional equality for `rrelProp`. -/
theorem rrelProp_def {C : Type u} [Category.{v} C] [HasBinaryProducts C] {A X : C} (i : X ⟶ A) :
    rrelProp i =
      fun r : Under X ↦
        ∃ d : r.right ⟶ A ⨯ A, Mono d ∧ r.hom ≫ d = i ≫ Limits.prod.lift (𝟙 A) (𝟙 A) := by
  rfl

/-- Characterization of membership in `rrelProp i`. -/
@[simp, grind =]
theorem rrelProp_iff {C : Type u} [Category.{v} C] [HasBinaryProducts C] {A X : C}
    (i : X ⟶ A) (r : Under X) :
    rrelProp i r ↔
      ∃ d : r.right ⟶ A ⨯ A, Mono d ∧ r.hom ≫ d = i ≫ Limits.prod.lift (𝟙 A) (𝟙 A) := by
  rfl

/-- Full subcategory `\textbf{RRel}_{A, X}` of `Under X` consisting of internal relations on `A`
that are reflexive along `i : X ⟶ A` (`coextensive.tex:651`). -/
abbrev RRel {C : Type u} [Category.{v} C] [HasBinaryProducts C] {A X : C} (i : X ⟶ A) :
    Type (max u v) :=
  (rrelProp i).FullSubcategory

/-- Full subcategory `\textbf{RRel}_A` of `Under A` of reflexive internal relations on `A`
(`coextensive.tex:651`). -/
abbrev RRelObj (C : Type u) [Category.{v} C] [HasBinaryProducts C] (A : C) : Type (max u v) :=
  RRel (𝟙 A)

/-- Full subcategory `\textbf{Rel}_A = \textbf{RRel}_{A, 0}` of `Under I` of internal relations on
`A` (`coextensive.tex:700`, where the source prints `\textbf{RRel}_{X, 0}` for
`\textbf{RRel}_{A, 0}`). -/
abbrev RelObj {C : Type u} [Category.{v} C] [HasBinaryProducts C] {I : C} (hI : IsInitial I)
    (A : C) : Type (max u v) :=
  RRel (hI.to A)

/-- Chosen-initial alias `\textbf{Rel}_A` of `RelObj` under `[HasInitial C]`. -/
abbrev RelObjInitial (C : Type u) [Category.{v} C] [HasBinaryProducts C] [HasInitial C]
    (A : C) : Type (max u v) :=
  RelObj initialIsInitial A

/-- Full subcategory `\textbf{SPRRel}_{X, Y} = \textbf{RRel}_{X ⨯ Y, I ⨯ I}` of `Under (I ⨯ I)`
of subproduct-reflexive internal relations on `X ⨯ Y` (`coextensive.tex:700–701`). -/
abbrev SPRRelObj {C : Type u} [Category.{v} C] [HasBinaryProducts C] {I : C} (hI : IsInitial I)
    (X Y : C) : Type (max u v) :=
  RRel (Limits.prod.map (hI.to X) (hI.to Y))

/-- Chosen-initial alias `\textbf{SPRRel}_{X, Y}` of `SPRRelObj` under `[HasInitial C]`. -/
abbrev SPRRelObjInitial (C : Type u) [Category.{v} C] [HasBinaryProducts C] [HasInitial C]
    (X Y : C) : Type (max u v) :=
  SPRRelObj initialIsInitial X Y

end InternalRelationDefs

/-! ### Middle-Four Product Swap Isomorphism -/

section ProdSwapIso

/-- Canonical middle-four interchange isomorphism `(A ⨯ A) ⨯ (B ⨯ B) ≅ (A ⨯ B) ⨯ (A ⨯ B)`. -/
noncomputable def prodSwapIso {C : Type u} [Category.{v} C] [HasBinaryProducts C] (A B : C) :
    (A ⨯ A) ⨯ (B ⨯ B) ≅ (A ⨯ B) ⨯ (A ⨯ B) where
  hom := Limits.prod.lift
    (Limits.prod.map (Limits.prod.fst : A ⨯ A ⟶ A) (Limits.prod.fst : B ⨯ B ⟶ B))
    (Limits.prod.map (Limits.prod.snd : A ⨯ A ⟶ A) (Limits.prod.snd : B ⨯ B ⟶ B))
  inv := Limits.prod.lift
    (Limits.prod.map (Limits.prod.fst : A ⨯ B ⟶ A) (Limits.prod.fst : A ⨯ B ⟶ A))
    (Limits.prod.map (Limits.prod.snd : A ⨯ B ⟶ B) (Limits.prod.snd : A ⨯ B ⟶ B))
  hom_inv_id := by
    apply Limits.prod.hom_ext <;> apply Limits.prod.hom_ext <;> simp
  inv_hom_id := by
    apply Limits.prod.hom_ext <;> apply Limits.prod.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem prodSwapIso_hom_fst {C : Type u} [Category.{v} C] [HasBinaryProducts C] (A B : C) :
    (prodSwapIso A B).hom ≫ Limits.prod.fst =
      Limits.prod.map (Limits.prod.fst : A ⨯ A ⟶ A) (Limits.prod.fst : B ⨯ B ⟶ B) :=
  Limits.prod.lift_fst _ _

@[reassoc (attr := simp)]
theorem prodSwapIso_hom_snd {C : Type u} [Category.{v} C] [HasBinaryProducts C] (A B : C) :
    (prodSwapIso A B).hom ≫ Limits.prod.snd =
      Limits.prod.map (Limits.prod.snd : A ⨯ A ⟶ A) (Limits.prod.snd : B ⨯ B ⟶ B) :=
  Limits.prod.lift_snd _ _

@[reassoc (attr := simp)]
theorem prodSwapIso_inv_fst {C : Type u} [Category.{v} C] [HasBinaryProducts C] (A B : C) :
    (prodSwapIso A B).inv ≫ Limits.prod.fst =
      Limits.prod.map (Limits.prod.fst : A ⨯ B ⟶ A) (Limits.prod.fst : A ⨯ B ⟶ A) :=
  Limits.prod.lift_fst _ _

@[reassoc (attr := simp)]
theorem prodSwapIso_inv_snd {C : Type u} [Category.{v} C] [HasBinaryProducts C] (A B : C) :
    (prodSwapIso A B).inv ≫ Limits.prod.snd =
      Limits.prod.map (Limits.prod.snd : A ⨯ B ⟶ B) (Limits.prod.snd : A ⨯ B ⟶ B) :=
  Limits.prod.lift_snd _ _

@[reassoc]
theorem prodSwapIso_hom_fst_fst {C : Type u} [Category.{v} C] [HasBinaryProducts C] (A B : C) :
    (prodSwapIso A B).hom ≫ Limits.prod.fst ≫ Limits.prod.fst =
      Limits.prod.fst ≫ Limits.prod.fst := by
  simp

@[reassoc]
theorem prodSwapIso_hom_fst_snd {C : Type u} [Category.{v} C] [HasBinaryProducts C] (A B : C) :
    (prodSwapIso A B).hom ≫ Limits.prod.fst ≫ Limits.prod.snd =
      Limits.prod.snd ≫ Limits.prod.fst := by
  simp

@[reassoc]
theorem prodSwapIso_hom_snd_fst {C : Type u} [Category.{v} C] [HasBinaryProducts C] (A B : C) :
    (prodSwapIso A B).hom ≫ Limits.prod.snd ≫ Limits.prod.fst =
      Limits.prod.fst ≫ Limits.prod.snd := by
  simp

@[reassoc]
theorem prodSwapIso_hom_snd_snd {C : Type u} [Category.{v} C] [HasBinaryProducts C] (A B : C) :
    (prodSwapIso A B).hom ≫ Limits.prod.snd ≫ Limits.prod.snd =
      Limits.prod.snd ≫ Limits.prod.snd := by
  simp

@[reassoc]
theorem prodSwapIso_inv_fst_fst {C : Type u} [Category.{v} C] [HasBinaryProducts C] (A B : C) :
    (prodSwapIso A B).inv ≫ Limits.prod.fst ≫ Limits.prod.fst =
      Limits.prod.fst ≫ Limits.prod.fst := by
  simp

@[reassoc]
theorem prodSwapIso_inv_fst_snd {C : Type u} [Category.{v} C] [HasBinaryProducts C] (A B : C) :
    (prodSwapIso A B).inv ≫ Limits.prod.fst ≫ Limits.prod.snd =
      Limits.prod.snd ≫ Limits.prod.fst := by
  simp

@[reassoc]
theorem prodSwapIso_inv_snd_fst {C : Type u} [Category.{v} C] [HasBinaryProducts C] (A B : C) :
    (prodSwapIso A B).inv ≫ Limits.prod.snd ≫ Limits.prod.fst =
      Limits.prod.fst ≫ Limits.prod.snd := by
  simp

@[reassoc]
theorem prodSwapIso_inv_snd_snd {C : Type u} [Category.{v} C] [HasBinaryProducts C] (A B : C) :
    (prodSwapIso A B).inv ≫ Limits.prod.snd ≫ Limits.prod.snd =
      Limits.prod.snd ≫ Limits.prod.snd := by
  simp

/-- Diagonal-compatibility identity for `prodSwapIso`: transporting the product of diagonalized
maps `i_X ≫ Δ_A` and `i_Y ≫ Δ_B` across `(prodSwapIso A B).hom` yields `(i_X ⨯ i_Y) ≫ Δ_{A ⨯ B}`
(`coextensive.tex:691`). -/
@[reassoc]
theorem prod_map_diag_comp_prodSwapIso_hom {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {X A Y B : C} (i_X : X ⟶ A) (i_Y : Y ⟶ B) :
    Limits.prod.map (i_X ≫ Limits.prod.lift (𝟙 A) (𝟙 A))
        (i_Y ≫ Limits.prod.lift (𝟙 B) (𝟙 B)) ≫ (prodSwapIso A B).hom =
      Limits.prod.map i_X i_Y ≫ Limits.prod.lift (𝟙 (A ⨯ B)) (𝟙 (A ⨯ B)) := by
  apply Limits.prod.hom_ext <;> apply Limits.prod.hom_ext <;> simp

/-- Inverse diagonal-compatibility identity for `prodSwapIso`. -/
@[reassoc]
theorem prod_map_diag_comp_prodSwapIso_inv {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {X A Y B : C} (i_X : X ⟶ A) (i_Y : Y ⟶ B) :
    Limits.prod.map i_X i_Y ≫ Limits.prod.lift (𝟙 (A ⨯ B)) (𝟙 (A ⨯ B)) ≫
        (prodSwapIso A B).inv =
      Limits.prod.map (i_X ≫ Limits.prod.lift (𝟙 A) (𝟙 A))
        (i_Y ≫ Limits.prod.lift (𝟙 B) (𝟙 B)) := by
  rw [← Category.assoc, Iso.comp_inv_eq]
  exact (prod_map_diag_comp_prodSwapIso_hom i_X i_Y).symm

end ProdSwapIso

/-! ### Proposition 3.6 and Corollaries 3.7–3.8: Product Functors on Relation Categories -/

section RelationProductFunctors

/-- Restriction of the coslice product functor `underProdFunctor C X Y` to
`RRel i_X × RRel i_Y ⥤ RRel (Limits.prod.map i_X i_Y)` (`coextensive.tex:689`). No monomorphism
assumption on `i_X` or `i_Y` is required for this construction. -/
@[expose] noncomputable def rrelProdRestrictFunctor {C : Type u} [Category.{v} C]
    [HasBinaryProducts C] {X A Y B : C} (i_X : X ⟶ A) (i_Y : Y ⟶ B) :
    RRel i_X × RRel i_Y ⥤ RRel (Limits.prod.map i_X i_Y) where
  obj p :=
    { obj := (underProdFunctor C X Y).obj (p.1.obj, p.2.obj)
      property := by
        obtain ⟨d_X, hd_X, hcomm_X⟩ := (rrelProp_iff i_X p.1.obj).mp p.1.property
        obtain ⟨d_Y, hd_Y, hcomm_Y⟩ := (rrelProp_iff i_Y p.2.obj).mp p.2.property
        refine (rrelProp_iff (Limits.prod.map i_X i_Y) _).mpr
          ⟨Limits.prod.map d_X d_Y ≫ (prodSwapIso A B).hom,
            mono_comp (Limits.prod.map d_X d_Y) (prodSwapIso A B).hom, ?_⟩
        calc
          ((underProdFunctor C X Y).obj (p.1.obj, p.2.obj)).hom ≫
              (Limits.prod.map d_X d_Y ≫ (prodSwapIso A B).hom)
            = Limits.prod.map p.1.obj.hom p.2.obj.hom ≫
                (Limits.prod.map d_X d_Y ≫ (prodSwapIso A B).hom) := rfl
          _ = (Limits.prod.map p.1.obj.hom p.2.obj.hom ≫ Limits.prod.map d_X d_Y) ≫
                (prodSwapIso A B).hom := by
              rw [← Category.assoc]
          _ = Limits.prod.map (p.1.obj.hom ≫ d_X) (p.2.obj.hom ≫ d_Y) ≫
                (prodSwapIso A B).hom := by
              rw [Limits.prod.map_map]
          _ = Limits.prod.map (i_X ≫ Limits.prod.lift (𝟙 A) (𝟙 A))
                (i_Y ≫ Limits.prod.lift (𝟙 B) (𝟙 B)) ≫ (prodSwapIso A B).hom := by
              rw [hcomm_X, hcomm_Y]
          _ = Limits.prod.map i_X i_Y ≫ Limits.prod.lift (𝟙 (A ⨯ B)) (𝟙 (A ⨯ B)) :=
              prod_map_diag_comp_prodSwapIso_hom i_X i_Y }
  map φ := ObjectProperty.homMk ((underProdFunctor C X Y).map (φ.1.hom, φ.2.hom))
  map_id p := by
    apply ObjectProperty.hom_ext
    exact (underProdFunctor C X Y).map_id (p.1.obj, p.2.obj)
  map_comp {p q s} f g := by
    apply ObjectProperty.hom_ext
    let f' : (p.1.obj, p.2.obj) ⟶ (q.1.obj, q.2.obj) := (f.1.hom, f.2.hom)
    let g' : (q.1.obj, q.2.obj) ⟶ (s.1.obj, s.2.obj) := (g.1.hom, g.2.hom)
    exact (underProdFunctor C X Y).map_comp f' g'

/-- Underlying coslice object of `(rrelProdRestrictFunctor i_X i_Y).obj p`. -/
@[simp, grind =]
theorem rrelProdRestrictFunctor_obj_obj {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {X A Y B : C} (i_X : X ⟶ A) (i_Y : Y ⟶ B) (p : RRel i_X × RRel i_Y) :
    ((rrelProdRestrictFunctor i_X i_Y).obj p).obj =
      (underProdFunctor C X Y).obj (p.1.obj, p.2.obj) := by
  rfl

/-- Underlying coslice morphism of `(rrelProdRestrictFunctor i_X i_Y).map φ`. -/
@[simp, grind =]
theorem rrelProdRestrictFunctor_map_hom {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {X A Y B : C} (i_X : X ⟶ A) (i_Y : Y ⟶ B) {p q : RRel i_X × RRel i_Y} (φ : p ⟶ q) :
    ((rrelProdRestrictFunctor i_X i_Y).map φ).hom =
      (underProdFunctor C X Y).map (φ.1.hom, φ.2.hom) := by
  rfl

/-- Whenever `underProdFunctor C X Y` is fully faithful, its restriction
`rrelProdRestrictFunctor i_X i_Y` is also fully faithful (`coextensive.tex:691`). -/
noncomputable def rrelProdRestrictFunctor_fullyFaithful_of_underProdFunctor {C : Type u}
    [Category.{v} C] [HasBinaryProducts C] {X A Y B : C} (i_X : X ⟶ A) (i_Y : Y ⟶ B)
    (ff : (underProdFunctor C X Y).FullyFaithful) :
    (rrelProdRestrictFunctor i_X i_Y).FullyFaithful where
  preimage {p q} ψ :=
    let ψ' : (underProdFunctor C X Y).obj (p.1.obj, p.2.obj) ⟶
        (underProdFunctor C X Y).obj (q.1.obj, q.2.obj) := ψ.hom
    (ObjectProperty.homMk (ff.preimage ψ').1, ObjectProperty.homMk (ff.preimage ψ').2)
  map_preimage {p q} ψ := by
    apply ObjectProperty.hom_ext
    let ψ' : (underProdFunctor C X Y).obj (p.1.obj, p.2.obj) ⟶
        (underProdFunctor C X Y).obj (q.1.obj, q.2.obj) := ψ.hom
    exact ff.map_preimage ψ'
  preimage_map {p q} φ := by
    let φ' : (p.1.obj, p.2.obj) ⟶ (q.1.obj, q.2.obj) := (φ.1.hom, φ.2.hom)
    apply Prod.ext <;> apply ObjectProperty.hom_ext
    · exact congrArg Prod.fst (ff.preimage_map φ')
    · exact congrArg Prod.snd (ff.preimage_map φ')

/-- Generalized Proposition 3.6 (``, `coextensive.tex:689–692`), proved
without `[Mono i_X]` or `[Mono i_Y]`: in any coextensive category `C`,
`rrelProdRestrictFunctor i_X i_Y` is an equivalence of categories. -/
theorem rrelProdRestrictFunctor_isEquivalence_of_isCoextensive {C : Type u} [Category.{v} C]
    [HasFiniteProducts C] (hC : IsCoextensive C) {X A Y B : C} (i_X : X ⟶ A) (i_Y : Y ⟶ B) :
    (rrelProdRestrictFunctor i_X i_Y).IsEquivalence := by
  have _ : (underProdFunctor C X Y).IsEquivalence := (isCoextensive_iff C).mp hC X Y
  let ffU : (underProdFunctor C X Y).FullyFaithful := .ofFullyFaithful (underProdFunctor C X Y)
  let ffR := rrelProdRestrictFunctor_fullyFaithful_of_underProdFunctor i_X i_Y ffU
  have _ : (rrelProdRestrictFunctor i_X i_Y).Full := ffR.full
  have _ : (rrelProdRestrictFunctor i_X i_Y).Faithful := ffR.faithful
  have _ : (rrelProdRestrictFunctor i_X i_Y).EssSurj := by
    refine ⟨fun r ↦ ?_⟩
    let p₀ : Under X × Under Y := (underProdFunctor C X Y).objPreimage r.obj
    let e : (underProdFunctor C X Y).obj p₀ ≅ r.obj :=
      (underProdFunctor C X Y).objObjPreimageIso r.obj
    obtain ⟨d, hd, hr_comm⟩ := (rrelProp_iff (Limits.prod.map i_X i_Y) r.obj).mp r.property
    let targetX : Under X := Under.mk (i_X ≫ Limits.prod.lift (𝟙 A) (𝟙 A))
    let targetY : Under Y := Under.mk (i_Y ≫ Limits.prod.lift (𝟙 B) (𝟙 B))
    let ψ : (underProdFunctor C X Y).obj p₀ ⟶ (underProdFunctor C X Y).obj (targetX, targetY) :=
      Under.homMk (e.hom.right ≫ d ≫ (prodSwapIso A B).inv) <| by
        change ((underProdFunctor C X Y).obj p₀).hom ≫ e.hom.right ≫ d ≫ (prodSwapIso A B).inv =
          Limits.prod.map (i_X ≫ Limits.prod.lift (𝟙 A) (𝟙 A))
            (i_Y ≫ Limits.prod.lift (𝟙 B) (𝟙 B))
        rw [← Category.assoc _ e.hom.right, Under.w e.hom, ← Category.assoc r.obj.hom d,
          hr_comm, Category.assoc]
        exact prod_map_diag_comp_prodSwapIso_inv i_X i_Y
    let pre : p₀ ⟶ (targetX, targetY) := ffU.preimage ψ
    let d_X : p₀.1.right ⟶ A ⨯ A := pre.1.right
    let d_Y : p₀.2.right ⟶ B ⨯ B := pre.2.right
    have hmap : Limits.prod.map d_X d_Y = e.hom.right ≫ d ≫ (prodSwapIso A B).inv :=
      congrArg Under.Hom.right (ffU.map_preimage ψ)
    have _ : IsIso e.hom.right :=
      ⟨⟨e.inv.right, congrArg Under.Hom.right e.hom_inv_id,
        congrArg Under.Hom.right e.inv_hom_id⟩⟩
    have hmono_prod : Mono (Limits.prod.map d_X d_Y) := by
      rw [hmap]
      have _ : Mono (d ≫ (prodSwapIso A B).inv) := mono_comp d (prodSwapIso A B).inv
      exact mono_comp e.hom.right (d ≫ (prodSwapIso A B).inv)
    obtain ⟨hd_X, hd_Y⟩ := (hC.mono_prod_map_iff d_X d_Y).mp hmono_prod
    let r_X : RRel i_X := ⟨p₀.1, (rrelProp_iff i_X p₀.1).mpr ⟨d_X, hd_X, Under.w pre.1⟩⟩
    let r_Y : RRel i_Y := ⟨p₀.2, (rrelProp_iff i_Y p₀.2).mpr ⟨d_Y, hd_Y, Under.w pre.2⟩⟩
    exact ⟨(r_X, r_Y), ⟨(rrelProp (Limits.prod.map i_X i_Y)).isoMk e⟩⟩
  exact { faithful := inferInstance, full := inferInstance, essSurj := inferInstance }

/-- Restriction of `underProdFunctor C X Y` to reflexive relations
`\textbf{RRel}_X × \textbf{RRel}_Y ⥤ \textbf{RRel}_{X ⨯ Y}` (`coextensive.tex:696`). -/
@[expose] noncomputable def rrelObjProdRestrictFunctor (C : Type u) [Category.{v} C]
    [HasBinaryProducts C] (X Y : C) :
    RRelObj C X × RRelObj C Y ⥤ RRelObj C (X ⨯ Y) :=
  rrelProdRestrictFunctor (𝟙 X) (𝟙 Y) ⋙
    (ObjectProperty.fullSubcategoryCongr
      (congrArg (rrelProp (C := C) (A := X ⨯ Y) (X := X ⨯ Y)) Limits.prod.map_id_id)).functor

/-- Underlying coslice object of `(rrelObjProdRestrictFunctor C X Y).obj p`. -/
@[simp, grind =]
theorem rrelObjProdRestrictFunctor_obj_obj {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : C) (p : RRelObj C X × RRelObj C Y) :
    ((rrelObjProdRestrictFunctor C X Y).obj p).obj =
      (underProdFunctor C X Y).obj (p.1.obj, p.2.obj) := by
  rfl

/-- Underlying coslice morphism of `(rrelObjProdRestrictFunctor C X Y).map φ`. -/
@[simp, grind =]
theorem rrelObjProdRestrictFunctor_map_hom {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : C) {p q : RRelObj C X × RRelObj C Y} (φ : p ⟶ q) :
    ((rrelObjProdRestrictFunctor C X Y).map φ).hom =
      (underProdFunctor C X Y).map (φ.1.hom, φ.2.hom) := by
  rfl

/-- Corollary 3.7 (``, `coextensive.tex:696–697`): in any coextensive
category `C`, the canonical functor `\textbf{RRel}_X × \textbf{RRel}_Y ⥤ \textbf{RRel}_{X ⨯ Y}`
is an equivalence of categories. -/
theorem rrelObjProdRestrictFunctor_isEquivalence_of_isCoextensive {C : Type u} [Category.{v} C]
    [HasFiniteProducts C] (hC : IsCoextensive C) (X Y : C) :
    (rrelObjProdRestrictFunctor C X Y).IsEquivalence := by
  have _ : (rrelProdRestrictFunctor (𝟙 X) (𝟙 Y)).IsEquivalence :=
    rrelProdRestrictFunctor_isEquivalence_of_isCoextensive hC (𝟙 X) (𝟙 Y)
  exact Functor.isEquivalence_trans _ _

/-- Restriction of `underProdFunctor C I I` to internal relations
`\textbf{Rel}_X × \textbf{Rel}_Y ⥤ \textbf{SPRRel}_{X, Y}` (`coextensive.tex:702`). -/
@[expose] noncomputable def sprRelRestrictFunctor {C : Type u} [Category.{v} C]
    [HasBinaryProducts C] {I : C} (hI : IsInitial I) (X Y : C) :
    RelObj hI X × RelObj hI Y ⥤ SPRRelObj hI X Y :=
  rrelProdRestrictFunctor (hI.to X) (hI.to Y)

/-- Definitional unfolding of `sprRelRestrictFunctor`. -/
theorem sprRelRestrictFunctor_def {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {I : C} (hI : IsInitial I) (X Y : C) :
    sprRelRestrictFunctor hI X Y = rrelProdRestrictFunctor (hI.to X) (hI.to Y) := by
  rfl

/-- Chosen-initial alias of `sprRelRestrictFunctor` under `[HasInitial C]`. -/
@[expose] noncomputable def sprRelRestrictFunctorInitial (C : Type u) [Category.{v} C]
    [HasBinaryProducts C] [HasInitial C] (X Y : C) :
    RelObjInitial C X × RelObjInitial C Y ⥤ SPRRelObjInitial C X Y :=
  sprRelRestrictFunctor initialIsInitial X Y

/-- Definitional unfolding of `sprRelRestrictFunctorInitial`. -/
theorem sprRelRestrictFunctorInitial_def (C : Type u) [Category.{v} C] [HasBinaryProducts C]
    [HasInitial C] (X Y : C) :
    sprRelRestrictFunctorInitial C X Y = sprRelRestrictFunctor initialIsInitial X Y := by
  rfl

/-- Corollary 3.8 (``, `coextensive.tex:702–703`): in any
coextensive category `C` with an initial object `I`,
`\textbf{Rel}_X × \textbf{Rel}_Y ⥤ \textbf{SPRRel}_{X, Y}` is an equivalence of categories. -/
theorem sprRelRestrictFunctor_isEquivalence_of_isCoextensive {C : Type u} [Category.{v} C]
    [HasFiniteProducts C] (hC : IsCoextensive C) {I : C} (hI : IsInitial I) (X Y : C) :
    (sprRelRestrictFunctor hI X Y).IsEquivalence :=
  rrelProdRestrictFunctor_isEquivalence_of_isCoextensive hC (hI.to X) (hI.to Y)

/-- Chosen-initial version of Corollary 3.8 (``). -/
theorem sprRelRestrictFunctorInitial_isEquivalence_of_isCoextensive {C : Type u} [Category.{v} C]
    [HasFiniteProducts C] [HasInitial C] (hC : IsCoextensive C) (X Y : C) :
    (sprRelRestrictFunctorInitial C X Y).IsEquivalence :=
  sprRelRestrictFunctor_isEquivalence_of_isCoextensive hC initialIsInitial X Y

end RelationProductFunctors

end Papers.arxiv_2104_12188

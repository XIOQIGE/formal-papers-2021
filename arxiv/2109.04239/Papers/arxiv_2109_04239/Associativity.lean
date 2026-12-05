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

/-!
# Associativity of the Contravariant Grothendieck Construction

For a category $\mathcal{C}$, a contravariant $\mathbf{Cat}$-valued presheaf
$\mathcal{P} : \mathcal{C}^{\mathrm{op}} \to \mathbf{Cat}$, and a second-stage contravariant
$\mathbf{Cat}$-valued presheaf $\mathcal{Q} : \Sigma(\mathcal{C}, \mathcal{P})^{\mathrm{op}} \to
\mathbf{Cat}$ on the contravariant Grothendieck construction `CategoryTheory.IndexedBundle P`,
this module formalizes the category-theoretic counterpart of the dependent-sum associativity
equivalence
$$\sum_{a : A} \sum_{x : B(a)} C(a, x) \simeq \sum_{p : \sum_{a : A} B(a)} C(p)$$
under standard Lean axioms:

1. **Fiber restriction** (`fiberCatPresheaf`): for each $a \in \mathrm{Ob}_{\mathcal{C}}$,
   restricting $\mathcal{Q}$ along vertical morphisms $(1_a, j) : (a, x) \to (a, x')$ in
   $\Sigma(\mathcal{C}, \mathcal{P})$ yields a contravariant functor
   $\mathcal{Q}^a : \mathcal{P}_0(a)^{\mathrm{op}} \to \mathbf{Cat}$.
2. **Iterated fibered presheaf** (`sigmaIteratedReindex`, `sigmaIteratedCatPresheaf`):
   assembling the fiberwise Grothendieck categories $\Sigma(\mathcal{P}_0(a), \mathcal{Q}^a)$
   together with contravariant reindexing functors along cartesian lifts $(f, 1_x)$ defines a
   strict contravariant presheaf $\Sigma^{\mathcal{P}, \mathcal{Q}} : \mathcal{C}^{\mathrm{op}}
   \to \mathbf{Cat}$.
3. **Strict isomorphism of categories** (`sigmaAssocFunctor`, `sigmaAssocInv`,
   `sigmaIteratedIso`, `sigmaIteratedEquiv`): the total categories
   $\Sigma(\mathcal{C}, \Sigma^{\mathcal{P}, \mathcal{Q}})$ and
   $\Sigma(\Sigma(\mathcal{C}, \mathcal{P}), \mathcal{Q})$ are strictly isomorphic in
   $\mathbf{Cat}$ (hence categorically equivalent), compatibly with base projections, vertical
   morphisms, and cartesian lifts.

## Main declarations

- `Papers.arxiv_2109_04239.fiberCatPresheaf`: fiber restriction
  $\mathcal{Q}^a : \mathcal{P}_0(a)^{\mathrm{op}} \to \mathbf{Cat}$.
- `Papers.arxiv_2109_04239.sigmaIteratedReindex`: contravariant reindexing functor
  $\Sigma^{\mathcal{P}, \mathcal{Q}}_1(f) : \Sigma(\mathcal{P}_0(b), \mathcal{Q}^b) \to
  \Sigma(\mathcal{P}_0(a), \mathcal{Q}^a)$ along $f : a \to b$.
- `Papers.arxiv_2109_04239.sigmaIteratedCatPresheaf`: iterated $\mathbf{Cat}$-valued presheaf
  $\Sigma^{\mathcal{P}, \mathcal{Q}} : \mathcal{C}^{\mathrm{op}} \to \mathbf{Cat}$.
- `Papers.arxiv_2109_04239.sigmaAssocFunctor`, `Papers.arxiv_2109_04239.sigmaAssocInv`:
  mutually inverse functors between $\Sigma(\mathcal{C}, \Sigma^{\mathcal{P}, \mathcal{Q}})$ and
  $\Sigma(\Sigma(\mathcal{C}, \mathcal{P}), \mathcal{Q})$.
- `Papers.arxiv_2109_04239.sigmaIteratedIso`, `Papers.arxiv_2109_04239.sigmaIteratedEquiv`:
  strict isomorphism in $\mathbf{Cat}$ and induced categorical equivalence, together with
  projection and fibration compatibility lemmas (`sigmaAssocFunctor_comp_forget`,
  `sigmaAssocInv_comp_forget`, `sigmaAssocFunctor_map_verticalHom`,
  `sigmaAssocFunctor_map_cartesianLift`) and concrete non-degenerate three-stage witnesses.

## Source correspondence

All references below refer to `main.tex` (`arXiv:2109.04239v1`, Section 4):
- Definition 3.1: modeled canonically via `CategoryTheory.IndexedBundle` and
  `CategoryTheory.IndexedBundle.forget` from
  `PaperLib.CategoryTheory.FiberedCategory.IndexedBundle`.
- Theorem 4.1(i): `Papers.arxiv_2109_04239.fiberCatPresheaf`,
  `Papers.arxiv_2109_04239.fiberCatPresheaf_def`.
- Theorem 4.1(ii): `Papers.arxiv_2109_04239.sigmaIteratedReindex`,
  `Papers.arxiv_2109_04239.sigmaIteratedReindex_id`,
  `Papers.arxiv_2109_04239.sigmaIteratedReindex_comp`,
  `Papers.arxiv_2109_04239.sigmaIteratedCatPresheaf`.
- Theorem 4.1(iii): `Papers.arxiv_2109_04239.sigmaAssocFunctor`,
  `Papers.arxiv_2109_04239.sigmaAssocInv`,
  `Papers.arxiv_2109_04239.sigmaAssocFunctor_comp_inv`,
  `Papers.arxiv_2109_04239.sigmaAssocInv_comp_functor`,
  `Papers.arxiv_2109_04239.sigmaIteratedIso`,
  `Papers.arxiv_2109_04239.sigmaIteratedEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2109_04239

open CategoryTheory Opposite Limits

universe v₁ u₁ v₂ u₂ v₃ u₃

/-! ### Internal coherence and transport helpers -/

private lemma heq_comp {E : Type*} [Category E] {a b c a' b' c' : E}
    (ha : a = a') (hb : b = b') (hc : c = c')
    {f : a ⟶ b} {f' : a' ⟶ b'} {g : b ⟶ c} {g' : b' ⟶ c'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst ha hb hc; cases hf; cases hg; rfl

private lemma eqToHom_heq_id {E : Type*} [Category E] {a b : E} (h : a = b) :
    HEq (eqToHom h) (𝟙 a) := by
  subst h; rfl

private lemma comp_eqToHom_heq {E : Type*} [Category E] {a b c : E}
    (u : a ⟶ b) (h : b = c) : HEq (u ≫ eqToHom h) u := by
  subst h; simp

private lemma comp_comp_eqToHom_heq {E : Type*} [Category E] {a b c d : E}
    (u : a ⟶ b) (v : b ⟶ c) (h : c = d) : HEq (u ≫ v ≫ eqToHom h) (u ≫ v) := by
  subst h; simp

private lemma heq_functor_map {D : Type*} [Category D] {E : Type*} [Category E]
    {F₁ F₂ : D ⥤ E} (hF : F₁ = F₂) {x₁ y₁ x₂ y₂ : D} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {m₁ : x₁ ⟶ y₁} {m₂ : x₂ ⟶ y₂} (hm : HEq m₁ m₂) :
    HEq (F₁.map m₁) (F₂.map m₂) := by
  subst hF hx hy; cases hm; rfl

private lemma indexedBundle_obj_eq {C : Type*} [Category C] {Bun : Cᵒᵖ ⥤ Cat}
    {U V : IndexedBundle Bun} (hb : U.base = V.base) (hf : HEq U.fiber V.fiber) : U = V := by
  cases U; cases V; dsimp at hb hf; subst hb; cases hf; rfl

private lemma indexedBundle_hom_eq_of_heq_same {C : Type*} [Category C] {Bun : Cᵒᵖ ⥤ Cat}
    {X Y : IndexedBundle Bun} {α β : X ⟶ Y}
    (hb : α.base = β.base) (hf : HEq α.fiber β.fiber) : α = β := by
  rcases α with ⟨αb, αf⟩; rcases β with ⟨βb, βf⟩
  dsimp at hb hf; subst hb; cases hf; rfl

private lemma indexedBundle_hom_eq_of_heq {C : Type*} [Category C] {Bun : Cᵒᵖ ⥤ Cat}
    {U₁ U₂ V₁ V₂ : IndexedBundle Bun}
    (hU : U₁ = U₂) (hV : V₁ = V₂) {α : U₁ ⟶ V₁} {β : U₂ ⟶ V₂}
    (hb : α.base = eqToHom (congrArg IndexedBundle.base hU) ≫ β.base ≫
      eqToHom (congrArg IndexedBundle.base hV.symm))
    (hf : HEq α.fiber β.fiber) :
    α = eqToHom hU ≫ β ≫ eqToHom hV.symm := by
  subst hU hV
  have hb' : α.base = β.base := by simpa using hb
  have hEq : α = β := indexedBundle_hom_eq_of_heq_same hb' hf
  simp [hEq]

private lemma indexedBundle_hom_base_heq_of_heq {C : Type*} [Category C] {Bun : Cᵒᵖ ⥤ Cat}
    {X₁ X₂ Y₁ Y₂ : IndexedBundle Bun}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) {α : X₁ ⟶ Y₁} {β : X₂ ⟶ Y₂}
    (h : HEq α β) : HEq α.base β.base := by
  subst hX hY; cases h; rfl

private lemma indexedBundle_hom_fiber_heq_of_heq {C : Type*} [Category C] {Bun : Cᵒᵖ ⥤ Cat}
    {X₁ X₂ Y₁ Y₂ : IndexedBundle Bun}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) {α : X₁ ⟶ Y₁} {β : X₂ ⟶ Y₂}
    (h : HEq α β) : HEq α.fiber β.fiber := by
  subst hX hY; cases h; rfl

private lemma indexedBundle_obj_fiber_heq {C : Type*} [Category C] {Bun : Cᵒᵖ ⥤ Cat}
    {U V : IndexedBundle Bun} (h : U = V) : HEq U.fiber V.fiber := by
  subst h; rfl

private lemma fiber_cod_eq_of_heq {B : Type*} [Category B] (Bun : Bᵒᵖ ⥤ Cat)
    {b₀ b₁ b₂ : B} (hb : b₁ = b₂) {y₁ : Bun.obj (op b₁)} {y₂ : Bun.obj (op b₂)}
    (hy : HEq y₁ y₂) {f₁ : b₀ ⟶ b₁} {f₂ : b₀ ⟶ b₂} (hf : HEq f₁ f₂) :
    (Bun.map f₁.op).toFunctor.obj y₁ = (Bun.map f₂.op).toFunctor.obj y₂ := by
  subst hb; cases hy; cases hf; rfl

private lemma hom_fiber_heq_of_eq {C : Type*} [Category C] {Bun : Cᵒᵖ ⥤ Cat}
    {X Y : IndexedBundle Bun} {α β : X ⟶ Y} (h : α = β) : HEq α.fiber β.fiber := by
  subst h; rfl

private lemma mk_mk_hom_ne {C : Type*} [Category C] {Bun : Cᵒᵖ ⥤ Cat}
    {a b : C} {f : a ⟶ b} {x : Bun.obj (op a)} {y : Bun.obj (op b)}
    {u₁ u₂ : x ⟶ (Bun.map f.op).toFunctor.obj y} (hne : u₁ ≠ u₂) :
    ({ base := f, fiber := u₁ } : (⟨a, x⟩ : IndexedBundle Bun) ⟶ ⟨b, y⟩) ≠
      { base := f, fiber := u₂ } := fun h ↦
  hne (eq_of_heq (hom_fiber_heq_of_eq h))

private lemma indexedBundle_eqToHom_fiber_heq {C : Type*} [Category C] {Bun : Cᵒᵖ ⥤ Cat}
    {U V : IndexedBundle Bun} (h : U = V) :
    HEq (eqToHom h).fiber (𝟙 U.fiber) := by
  subst h
  rw [eqToHom_refl, IndexedBundle.id_fiber]
  exact eqToHom_heq_id _

private lemma map_comp_eqToHom_comp_heq {D E : Type*} [Category D] [Category E]
    (F : D ⥤ E) {x y z : D} {w : E} (u : x ⟶ y) (h₁ : y = z) (h₂ : F.obj z = w) :
    HEq (F.map (u ≫ eqToHom h₁) ≫ eqToHom h₂) (F.map u) := by
  subst h₁ h₂; simp

private lemma cat_eqToHom_obj_heq {A B : Cat.{v₃, u₃}} (h : A = B) (s : A) :
    HEq ((Cat.Hom.toFunctor (eqToHom h)).obj s) s := by
  subst h; rfl

private lemma cat_eqToHom_map_heq {A B : Cat.{v₃, u₃}} (h : A = B) {s t : A} (u : s ⟶ t) :
    HEq ((Cat.Hom.toFunctor (eqToHom h)).map u) u := by
  subst h; rfl

private lemma functor_map_heq_of_eq {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F₁ F₂ : D ⥤ E} (hF : F₁ = F₂) {s t : D} (u : s ⟶ t) :
    HEq (F₁.map u) (F₂.map u) := by
  subst hF; rfl

private lemma cat_map_of_functor_eq {A B : Cat.{v₂, u₂}} {F G : A ⥤ B} (h : F = G) {x y : A}
    (f : x ⟶ y) : F.map f = eqToHom (by rw [h]) ≫ G.map f ≫ eqToHom (by rw [h]) := by
  subst h; simp

private lemma id_eq_eqToHom_comp_eqToHom {D : Type u₂} [Category.{v₂} D] {x y : D}
    (h₁ : x = y) (h₂ : y = x) : 𝟙 x = eqToHom h₁ ≫ eqToHom h₂ := by
  subst h₁; simp

private lemma cart_comp_fiber_aux {D E : Type u₂} [Category.{v₂} D] [Category.{v₂} E]
    (F : E ⥤ D) (v : E) {x w : D} (hx : x = F.obj v) (h₁ : F.obj v = w) (h₂ : w = x) :
    𝟙 x = (eqToHom hx ≫ 𝟙 (F.obj v) ≫ F.map (𝟙 v) ≫ eqToHom h₁) ≫ eqToHom h₂ := by
  subst hx h₁; simp

private lemma map_eqToHom_comp_eq {D E : Type u₃} [Category.{v₃} D] [Category.{v₃} E]
    (F : D ⥤ E) {x x' : D} {z w : E}
    (h₀ : x = x') (h₁ : F.obj x' = z) (h₂ : F.obj x = w) (h₃ : w = z) :
    F.map (eqToHom h₀) ≫ eqToHom h₁ = eqToHom h₂ ≫ eqToHom h₃ := by
  subst h₀ h₁ h₂; simp

private lemma map_comp_eqToHom_comp_eq {D E : Type u₃} [Category.{v₃} D] [Category.{v₃} E]
    (F : D ⥤ E) {x y y' : D} {z w : E} (u : x ⟶ y)
    (h₀ : y = y') (h₁ : F.obj y' = z) (h₂ : F.obj y = w) (h₃ : w = z) :
    F.map (u ≫ eqToHom h₀) ≫ eqToHom h₁ = (F.map u ≫ eqToHom h₂) ≫ eqToHom h₃ := by
  subst h₀ h₁ h₂; simp

private lemma isIso_map_comp_eqToHom {D E : Type u₃} [Category.{v₃} D] [Category.{v₃} E]
    (F : D ⥤ E) {a b : D} {c : E} (u : a ⟶ b) (hu : IsIso u) (h : F.obj b = c) :
    IsIso (F.map u ≫ eqToHom h) := by
  have : IsIso u := hu
  subst h
  rw [eqToHom_refl, Category.comp_id]
  infer_instance

private lemma eq_eqToHom_refl_comp_eqToHom_refl {D : Type*} [Category D] {x y : D}
    (f g : x ⟶ y) (h : f = g) : f = eqToHom rfl ≫ g ≫ eqToHom rfl := by
  rw [h]; simp

private lemma functor_eq_of_heq {D E : Type*} [Category D] [Category E]
    {F G : D ⥤ E} (hobj : ∀ X, F.obj X = G.obj X)
    (hmap : ∀ {X Y : D} (f : X ⟶ Y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with | mk fObj fMap _ _ =>
  cases G with | mk gObj gMap _ _ =>
  have hObjEq : fObj = gObj := funext hobj
  subst hObjEq
  congr
  funext X Y f
  exact eq_of_heq (hmap f)

/-- Commutation of a canonical cartesian lift with a vertical morphism in `IndexedBundle P`:
`(f, 1_x) ≫ (1_b, j) = (1_a, P(f)(j)) ≫ (f, 1_{x'})`. -/
private lemma cartesianLift_comp_verticalHom {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) {a b : C} (f : a ⟶ b) {y y' : P.obj (op b)} (j : y ⟶ y') :
    IndexedBundle.cartesianLift (Bun := P) f y ≫ IndexedBundle.verticalHom j =
      IndexedBundle.verticalHom ((P.map f.op).toFunctor.map j) ≫
        IndexedBundle.cartesianLift f y' :=
  (IndexedBundle.isPullback_vertical_cartesian f j).w.symm

/-- Factorization of an explicit morphism `{ base := f, fiber := i }` in `IndexedBundle P` into its
vertical and cartesian components `(1_a, i) ≫ (f, 1_y)`. -/
private lemma bundle_hom_mk_eq {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) {a b : C} (f : a ⟶ b) {x : P.obj (op a)} {y : P.obj (op b)}
    (i : x ⟶ (P.map f.op).toFunctor.obj y) :
    ({ base := f, fiber := i } : (⟨a, x⟩ : IndexedBundle P) ⟶ ⟨b, y⟩) =
      IndexedBundle.verticalHom i ≫ IndexedBundle.cartesianLift f y :=
  IndexedBundle.factorize_vertical_cartesian (X := ⟨a, x⟩) (Y := ⟨b, y⟩) { base := f, fiber := i }

private lemma eqToHom_mk_comp {C : Type u₁} [Category.{v₁} C] {Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}}
    {a : C} {x₁ x₂ : Bun.obj (op a)} (hx : x₁ = x₂) {Z : IndexedBundle Bun}
    (v : (⟨a, x₂⟩ : IndexedBundle Bun) ⟶ Z) :
    eqToHom (congrArg (IndexedBundle.mk a) hx) ≫ v = ⟨v.base, eqToHom hx ≫ v.fiber⟩ := by
  rcases v with ⟨vb, vf⟩; subst hx; simp

private lemma cartesianLift_id_eq_eqToHom {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (a : C) (x : P.obj (op a))
    (hx : (P.map (𝟙 a).op).toFunctor.obj x = x) :
    IndexedBundle.cartesianLift (Bun := P) (𝟙 a) x =
      eqToHom (congrArg (IndexedBundle.mk a) hx) :=
  IndexedBundle.hom_ext (by simp) (by
    simp only [IndexedBundle.cartesianLift_fiber, IndexedBundle.eqToHom_fiber]
    exact id_eq_eqToHom_comp_eqToHom _ _)

private lemma cartesianLift_comp_eq {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (z : P.obj (op c))
    (hx : (P.map (f ≫ g).op).toFunctor.obj z =
      (P.map f.op).toFunctor.obj ((P.map g.op).toFunctor.obj z)) :
    IndexedBundle.cartesianLift (Bun := P) (f ≫ g) z =
      eqToHom (congrArg (IndexedBundle.mk a) hx) ≫
        IndexedBundle.cartesianLift f ((P.map g.op).toFunctor.obj z) ≫
          IndexedBundle.cartesianLift g z := by
  rw [eqToHom_mk_comp hx]
  exact IndexedBundle.hom_ext (by simp)
    (cart_comp_fiber_aux
      (P.map (IndexedBundle.cartesianLift f ((P.map g.op).toFunctor.obj z)).base.op).toFunctor
      ((P.map g.op).toFunctor.obj z) hx _ _)

/-! ### Fiber restriction of a second-stage presheaf -/

/-- For a contravariant $\mathbf{Cat}$-valued presheaf `P : Cᵒᵖ ⥤ Cat`, a second-stage presheaf
`Q : (IndexedBundle P)ᵒᵖ ⥤ Cat`, and a base object `a : C`, the fiber restriction
$\mathcal{Q}^a : \mathcal{P}_0(a)^{\mathrm{op}} \to \mathbf{Cat}$ sends each fiber object `x` over
`a` to `Q.obj (op ⟨a, x⟩)` and each fiber morphism `j : x ⟶ x'` to the reindexing functor of `Q`
along the canonical vertical morphism `IndexedBundle.verticalHom j : ⟨a, x⟩ ⟶ ⟨a, x'⟩`. -/
@[simps]
def fiberCatPresheaf {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) (a : C) :
    (P.obj (op a))ᵒᵖ ⥤ Cat.{v₃, u₃} where
  obj x := Q.obj (op ⟨a, unop x⟩)
  map j := Q.map (IndexedBundle.verticalHom j.unop).op
  map_id x := by simp [IndexedBundle.verticalHom_id]
  map_comp j k := by
    change Q.map (IndexedBundle.verticalHom (k.unop ≫ j.unop)).op = _
    rw [IndexedBundle.verticalHom_comp, op_comp, Q.map_comp]

attribute [local grind =] fiberCatPresheaf_obj fiberCatPresheaf_map

/-- Definitional expansion of `fiberCatPresheaf`. -/
lemma fiberCatPresheaf_def {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) (a : C) :
    fiberCatPresheaf P Q a =
      { obj := fun x ↦ Q.obj (op ⟨a, unop x⟩)
        map := fun j ↦ Q.map (IndexedBundle.verticalHom j.unop).op
        map_id := (fiberCatPresheaf P Q a).map_id
        map_comp := (fiberCatPresheaf P Q a).map_comp } := rfl

/-- Restricting a constant $\mathbf{Cat}$-valued presheaf on `IndexedBundle P` to any fiber
`P.obj (op a)` yields the constant presheaf on `P.obj (op a)`. -/
@[simp, grind =]
lemma fiberCatPresheaf_const {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (D : Cat.{v₃, u₃}) (a : C) :
    fiberCatPresheaf P ((CategoryTheory.Functor.const (IndexedBundle P)ᵒᵖ).obj D) a =
      (CategoryTheory.Functor.const (P.obj (op a))ᵒᵖ).obj D :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ eq_eqToHom_refl_comp_eqToHom_refl _ _ rfl)

/-! ### Iterated fibered presheaf of Grothendieck categories -/

private lemma cartesianLift_verticalHom_functor_comm {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃})
    {a b : C} (f : a ⟶ b) {y y' : P.obj (op b)} (j : y ⟶ y') :
    (Q.map (IndexedBundle.verticalHom j).op).toFunctor ⋙
        (Q.map (IndexedBundle.cartesianLift f y).op).toFunctor =
      (Q.map (IndexedBundle.cartesianLift f y').op).toFunctor ⋙
        (Q.map (IndexedBundle.verticalHom ((P.map f.op).toFunctor.map j)).op).toFunctor := by
  rw [← Cat.Hom.comp_toFunctor, ← Q.map_comp, ← op_comp, cartesianLift_comp_verticalHom,
    op_comp, Q.map_comp, Cat.Hom.comp_toFunctor]

private lemma reindex_comp_fiber_eq
    {D₀ D₁ E₀ E₁ : Type u₃} [Category.{v₃} D₀] [Category.{v₃} D₁]
    [Category.{v₃} E₀] [Category.{v₃} E₁]
    (F₀ : D₀ ⥤ E₀) (F₁ : D₁ ⥤ E₁) (G_b : D₁ ⥤ D₀) (G_a : E₁ ⥤ E₀)
    (hComm : G_b ⋙ F₀ = F₁ ⋙ G_a)
    {t₀ w_b : D₀} {t₁ v_cod : D₁} {w_k : E₁} {z_lhs z_mid : E₀}
    (u : t₀ ⟶ G_b.obj t₁) (v : t₁ ⟶ v_cod)
    (h_comp_b : G_b.obj v_cod = w_b) (h_map_jk : F₀.obj w_b = z_lhs)
    (h_map_j : F₀.obj (G_b.obj t₁) = G_a.obj (F₁.obj t₁))
    (h_map_k : F₁.obj v_cod = w_k) (h_comp_a : G_a.obj w_k = z_mid)
    (h_hb : z_mid = z_lhs) :
    F₀.map (u ≫ G_b.map v ≫ eqToHom h_comp_b) ≫ eqToHom h_map_jk =
      ((F₀.map u ≫ eqToHom h_map_j) ≫ G_a.map (F₁.map v ≫ eqToHom h_map_k) ≫
        eqToHom h_comp_a) ≫ eqToHom h_hb := by
  subst h_comp_b h_map_jk h_map_k h_comp_a
  simp only [Category.comp_id, eqToHom_refl, CategoryTheory.Functor.map_comp, Category.assoc]
  have hMap := cat_map_of_functor_eq (A := Cat.of D₁) (B := Cat.of E₀) hComm v
  dsimp only [Functor.comp_obj, Functor.comp_map] at hMap
  rw [hMap]

/-- Contravariant reindexing functor $\Sigma^{\mathcal{P}, \mathcal{Q}}_1(f) :
\Sigma(\mathcal{P}_0(b), \mathcal{Q}^b) \to \Sigma(\mathcal{P}_0(a), \mathcal{Q}^a)$ induced by a
base morphism `f : a ⟶ b` in `C`, acting on base fiber objects via `(P.map f.op).toFunctor` and on
second-stage fiber objects and morphisms via `Q.map (IndexedBundle.cartesianLift f _).op`. -/
@[simps]
def sigmaIteratedReindex {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) {a b : C} (f : a ⟶ b) :
    IndexedBundle (fiberCatPresheaf P Q b) ⥤ IndexedBundle (fiberCatPresheaf P Q a) where
  obj yt :=
    { base := (P.map f.op).toFunctor.obj yt.base
      fiber := (Q.map (IndexedBundle.cartesianLift f yt.base).op).toFunctor.obj yt.fiber }
  map {yt yt'} jμ :=
    { base := (P.map f.op).toFunctor.map jμ.base
      fiber := (Q.map (IndexedBundle.cartesianLift f yt.base).op).toFunctor.map jμ.fiber ≫
        eqToHom (by
          exact congrArg (fun G ↦ G.obj yt'.fiber)
            (cartesianLift_verticalHom_functor_comm P Q f jμ.base)) }
  map_id yt := by
    refine IndexedBundle.hom_ext (by simp) ?_
    rw [IndexedBundle.id_fiber, IndexedBundle.id_fiber]
    exact map_eqToHom_comp_eq (Q.map (IndexedBundle.cartesianLift f yt.base).op).toFunctor _ _ _ _
  map_comp {yt yt' yt''} jμ kl := by
    exact IndexedBundle.hom_ext (by simp)
      (reindex_comp_fiber_eq
        (Q.map (IndexedBundle.cartesianLift f yt.base).op).toFunctor
        (Q.map (IndexedBundle.cartesianLift f yt'.base).op).toFunctor
        ((fiberCatPresheaf P Q b).map jμ.base.op).toFunctor
        ((fiberCatPresheaf P Q a).map ((P.map f.op).toFunctor.map jμ.base).op).toFunctor
        (cartesianLift_verticalHom_functor_comm P Q f jμ.base)
        jμ.fiber kl.fiber _ _ _ _ _ _)

attribute [local grind =] sigmaIteratedReindex_obj_base sigmaIteratedReindex_obj_fiber
  sigmaIteratedReindex_map_base sigmaIteratedReindex_map_fiber

/-- Definitional expansion of `sigmaIteratedReindex`. -/
lemma sigmaIteratedReindex_def {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) {a b : C} (f : a ⟶ b) :
    sigmaIteratedReindex P Q f =
      { obj := fun yt ↦
          { base := (P.map f.op).toFunctor.obj yt.base
            fiber := (Q.map (IndexedBundle.cartesianLift f yt.base).op).toFunctor.obj yt.fiber }
        map := fun {yt yt'} jμ ↦
          { base := (P.map f.op).toFunctor.map jμ.base
            fiber := (Q.map (IndexedBundle.cartesianLift f yt.base).op).toFunctor.map jμ.fiber ≫
              eqToHom (by
                exact congrArg (fun G ↦ G.obj yt'.fiber)
                  (cartesianLift_verticalHom_functor_comm P Q f jμ.base)) }
        map_id := (sigmaIteratedReindex P Q f).map_id
        map_comp := (sigmaIteratedReindex P Q f).map_comp } := rfl

/-- The iterated reindexing functor `sigmaIteratedReindex P Q f` intertwines the fiber forgetful
projections strictly with `(P.map f.op).toFunctor`. -/
@[simp, grind =]
theorem sigmaIteratedReindex_comp_forget {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) {a b : C} (f : a ⟶ b) :
    sigmaIteratedReindex P Q f ⋙ IndexedBundle.forget (fiberCatPresheaf P Q a) =
      IndexedBundle.forget (fiberCatPresheaf P Q b) ⋙ (P.map f.op).toFunctor := rfl

/-- On vertical morphisms in `IndexedBundle (fiberCatPresheaf P Q b)`, `sigmaIteratedReindex P Q f`
acts as `IndexedBundle.verticalHom` applied to cartesian-lift reindexing in `Q`. -/
@[simp]
theorem sigmaIteratedReindex_map_verticalHom {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) {a b : C} (f : a ⟶ b)
    {y : P.obj (op b)} {t t' : (fiberCatPresheaf P Q b).obj (op y)} (u : t ⟶ t') :
    (sigmaIteratedReindex P Q f).map
        (IndexedBundle.verticalHom (Bun := fiberCatPresheaf P Q b) u) =
      IndexedBundle.verticalHom (Bun := fiberCatPresheaf P Q a)
        ((Q.map (IndexedBundle.cartesianLift f y).op).toFunctor.map u) :=
  IndexedBundle.hom_ext
    (CategoryTheory.Functor.map_id (P.map f.op).toFunctor y)
    (map_comp_eqToHom_comp_eq
      (Q.map (IndexedBundle.cartesianLift f y).op).toFunctor u _ _ _ _)

/-- `sigmaIteratedReindex P Q f` preserves cartesian morphisms between fiberwise Grothendieck
bundles. -/
theorem isCartesianHom_sigmaIteratedReindex_map {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) {a b : C} (f : a ⟶ b)
    {yt yt' : IndexedBundle (fiberCatPresheaf P Q b)} (jμ : yt ⟶ yt')
    (hjμ : IndexedBundle.IsCartesianHom jμ) :
    IndexedBundle.IsCartesianHom ((sigmaIteratedReindex P Q f).map jμ) := by
  rw [IndexedBundle.isCartesianHom_iff, sigmaIteratedReindex_map_fiber]
  exact isIso_map_comp_eqToHom (Q.map (IndexedBundle.cartesianLift f yt.base).op).toFunctor
    jμ.fiber hjμ _

/-- Reindexing along the identity morphism `𝟙 a` in `C` is the identity functor on
`IndexedBundle (fiberCatPresheaf P Q a)`. -/
theorem sigmaIteratedReindex_id {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) (a : C) :
    sigmaIteratedReindex P Q (𝟙 a) = 𝟭 (IndexedBundle (fiberCatPresheaf P Q a)) := by
  have hFunBase : (P.map (𝟙 a).op).toFunctor = 𝟭 (P.obj (op a)) := by
    rw [op_id, P.map_id, Cat.Hom.id_toFunctor]
  have hIdBase : ∀ x : P.obj (op a), (P.map (𝟙 a).op).toFunctor.obj x = x :=
    fun x ↦ congrArg (fun G ↦ G.obj x) hFunBase
  have hLiftId : ∀ x : P.obj (op a),
      (Q.map (IndexedBundle.cartesianLift (𝟙 a) x).op).toFunctor =
        Cat.Hom.toFunctor (eqToHom
          (congrArg (fun z ↦ Q.obj (op ⟨a, z⟩)) (hIdBase x).symm)) := fun x ↦ by
    have hEq := congrArg (fun m ↦ (Q.map m.op).toFunctor)
      (cartesianLift_id_eq_eqToHom P a x (hIdBase x))
    simpa only [eqToHom_op, eqToHom_map] using hEq
  have hObj : ∀ xt : IndexedBundle (fiberCatPresheaf P Q a),
      (sigmaIteratedReindex P Q (𝟙 a)).obj xt = xt := fun xt ↦ by
    refine indexedBundle_obj_eq (hIdBase xt.base) ?_
    change HEq ((Q.map (IndexedBundle.cartesianLift (𝟙 a) xt.base).op).toFunctor.obj xt.fiber)
      xt.fiber
    rw [hLiftId xt.base]
    exact cat_eqToHom_obj_heq _ xt.fiber
  refine CategoryTheory.Functor.ext hObj (fun xt xt' jμ ↦ ?_)
  refine indexedBundle_hom_eq_of_heq (hObj xt) (hObj xt') ?_ ?_
  · exact cat_map_of_functor_eq hFunBase jμ.base
  · refine (comp_eqToHom_heq
      ((Q.map (IndexedBundle.cartesianLift (𝟙 a) xt.base).op).toFunctor.map jμ.fiber) _).trans ?_
    exact (functor_map_heq_of_eq (hLiftId xt.base) jμ.fiber).trans (cat_eqToHom_map_heq _ jμ.fiber)

/-- Reindexing along a composite morphism `f ≫ g` in `C` factors contravariantly as
`sigmaIteratedReindex P Q g ⋙ sigmaIteratedReindex P Q f`. -/
theorem sigmaIteratedReindex_comp {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃})
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    sigmaIteratedReindex P Q (f ≫ g) =
      sigmaIteratedReindex P Q g ⋙ sigmaIteratedReindex P Q f := by
  have hFunComp : (P.map (f ≫ g).op).toFunctor =
      (P.map g.op).toFunctor ⋙ (P.map f.op).toFunctor := by
    rw [op_comp, P.map_comp, Cat.Hom.comp_toFunctor]
  have hCompBase : ∀ z : P.obj (op c),
      (P.map (f ≫ g).op).toFunctor.obj z =
        (P.map f.op).toFunctor.obj ((P.map g.op).toFunctor.obj z) :=
    fun z ↦ congrArg (fun G ↦ G.obj z) hFunComp
  have hLiftFun : ∀ z : P.obj (op c),
      (Q.map (IndexedBundle.cartesianLift (f ≫ g) z).op).toFunctor =
        (Q.map (IndexedBundle.cartesianLift g z).op).toFunctor ⋙
          (Q.map (IndexedBundle.cartesianLift f ((P.map g.op).toFunctor.obj z)).op).toFunctor ⋙
            Cat.Hom.toFunctor (eqToHom
              (congrArg (fun x ↦ Q.obj (op ⟨a, x⟩)) (hCompBase z).symm)) :=
    fun z ↦ by
      have hEq := congrArg (fun m ↦ (Q.map m.op).toFunctor)
        (cartesianLift_comp_eq P f g z (hCompBase z))
      simpa only [op_comp, Q.map_comp, eqToHom_op, eqToHom_map,
        Cat.Hom.comp_toFunctor, Functor.assoc] using hEq
  have hObj : ∀ zt : IndexedBundle (fiberCatPresheaf P Q c),
      (sigmaIteratedReindex P Q (f ≫ g)).obj zt =
        (sigmaIteratedReindex P Q g ⋙ sigmaIteratedReindex P Q f).obj zt := fun zt ↦ by
    refine indexedBundle_obj_eq (hCompBase zt.base) ?_
    have hEval :
        (Q.map (IndexedBundle.cartesianLift (f ≫ g) zt.base).op).toFunctor.obj zt.fiber =
          (Cat.Hom.toFunctor (eqToHom
            (congrArg (fun x ↦ Q.obj (op ⟨a, x⟩)) (hCompBase zt.base).symm))).obj
              ((Q.map (IndexedBundle.cartesianLift f
                ((P.map g.op).toFunctor.obj zt.base)).op).toFunctor.obj
                  ((Q.map (IndexedBundle.cartesianLift g zt.base).op).toFunctor.obj zt.fiber)) :=
      congrArg (fun G ↦ G.obj zt.fiber) (hLiftFun zt.base)
    exact (heq_of_eq hEval).trans (cat_eqToHom_obj_heq _ _)
  refine CategoryTheory.Functor.ext hObj (fun zt zt' jμ ↦ ?_)
  refine indexedBundle_hom_eq_of_heq (hObj zt) (hObj zt') ?_ ?_
  · exact cat_map_of_functor_eq hFunComp jμ.base
  · refine (comp_eqToHom_heq
      ((Q.map (IndexedBundle.cartesianLift (f ≫ g) zt.base).op).toFunctor.map jμ.fiber) _).trans ?_
    refine ((functor_map_heq_of_eq (hLiftFun zt.base) jμ.fiber).trans
      (cat_eqToHom_map_heq _ _)).trans ?_
    exact (map_comp_eqToHom_comp_heq
      (Q.map (IndexedBundle.cartesianLift f ((P.map g.op).toFunctor.obj zt.base)).op).toFunctor
      ((Q.map (IndexedBundle.cartesianLift g zt.base).op).toFunctor.map jμ.fiber) _ _).symm

/-- Iterated contravariant $\mathbf{Cat}$-valued presheaf
$\Sigma^{\mathcal{P}, \mathcal{Q}} : \mathcal{C}^{\mathrm{op}} \to \mathbf{Cat}$ sending each
object `a : C` to the fiberwise Grothendieck construction
`Cat.of (IndexedBundle (fiberCatPresheaf P Q a))` and each morphism `f : a ⟶ b` to
`(sigmaIteratedReindex P Q f).toCatHom`. -/
@[simps]
def sigmaIteratedCatPresheaf {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) :
    Cᵒᵖ ⥤ Cat.{max v₂ v₃, max u₂ u₃} where
  obj a := Cat.of (IndexedBundle (fiberCatPresheaf P Q (unop a)))
  map f := (sigmaIteratedReindex P Q f.unop).toCatHom
  map_id a := by
    ext : 1
    exact sigmaIteratedReindex_id P Q (unop a)
  map_comp f g := by
    ext : 1
    exact sigmaIteratedReindex_comp P Q g.unop f.unop

attribute [local grind =] sigmaIteratedCatPresheaf_obj sigmaIteratedCatPresheaf_map

/-- Definitional expansion of `sigmaIteratedCatPresheaf`. -/
lemma sigmaIteratedCatPresheaf_def {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) :
    sigmaIteratedCatPresheaf P Q =
      { obj := fun a ↦ Cat.of (IndexedBundle (fiberCatPresheaf P Q (unop a)))
        map := fun f ↦ (sigmaIteratedReindex P Q f.unop).toCatHom
        map_id := (sigmaIteratedCatPresheaf P Q).map_id
        map_comp := (sigmaIteratedCatPresheaf P Q).map_comp } := rfl

/-! ### Strict associativity isomorphism of Grothendieck constructions -/

private lemma hom_mk_functor_eq {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃})
    {a b : C} (f : a ⟶ b) {x : P.obj (op a)} {y : P.obj (op b)}
    (i : x ⟶ (P.map f.op).toFunctor.obj y) :
    (Q.map (Quiver.Hom.op (X := (⟨a, x⟩ : IndexedBundle P)) (Y := ⟨b, y⟩)
        { base := f, fiber := i })).toFunctor =
      (Q.map (IndexedBundle.cartesianLift f y).op).toFunctor ⋙
        (Q.map (IndexedBundle.verticalHom i).op).toFunctor := by
  rw [bundle_hom_mk_eq P f i, op_comp, Q.map_comp, Cat.Hom.comp_toFunctor]

/-- Forward associativity functor
$F : \Sigma(\mathcal{C}, \Sigma^{\mathcal{P}, \mathcal{Q}}) \to
\Sigma(\Sigma(\mathcal{C}, \mathcal{P}), \mathcal{Q})$ reassociating nested triples
`(a, (x, u)) ↦ ((a, x), u)` on objects and `(f, (i, λ)) ↦ ((f, i), λ)` on morphisms. -/
@[simps]
def sigmaAssocFunctor {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) :
    IndexedBundle (sigmaIteratedCatPresheaf P Q) ⥤ IndexedBundle Q where
  obj X :=
    { base := ⟨X.base, X.fiber.base⟩
      fiber := X.fiber.fiber }
  map {X Y} φ :=
    { base := ⟨φ.base, φ.fiber.base⟩
      fiber := φ.fiber.fiber ≫
        eqToHom (by
          exact congrArg (fun G ↦ G.obj Y.fiber.fiber)
            (hom_mk_functor_eq P Q φ.base φ.fiber.base).symm) }
  map_id X := by
    have hIdObj :
        X.fiber = ((sigmaIteratedCatPresheaf P Q).map (𝟙 X.base).op).toFunctor.obj X.fiber := by
      rw [op_id, CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor]; rfl
    have hIdFib : IndexedBundle.Hom.fiber (𝟙 X) = eqToHom hIdObj := by
      rw [IndexedBundle.id_fiber (X := X)]
    have hEqId : HEq (IndexedBundle.Hom.fiber (𝟙 X))
        (𝟙 (X.fiber : IndexedBundle (fiberCatPresheaf P Q X.base))) := by
      rw [hIdFib]
      exact eqToHom_heq_id hIdObj
    let baseObj : IndexedBundle P := ⟨X.base, X.fiber.base⟩
    let fullObj : IndexedBundle Q := ⟨baseObj, X.fiber.fiber⟩
    refine indexedBundle_hom_eq_of_heq_same ?_ ?_
    · refine indexedBundle_hom_eq_of_heq_same rfl ?_
      have hBase : HEq (IndexedBundle.Hom.fiber (𝟙 X)).base (𝟙 X.fiber.base) :=
        indexedBundle_hom_base_heq_of_heq rfl hIdObj.symm hEqId
      have hRhs : HEq (IndexedBundle.Hom.fiber (𝟙 baseObj)) (𝟙 X.fiber.base) := by
        rw [IndexedBundle.id_fiber (X := baseObj)]
        exact eqToHom_heq_id _
      exact hBase.trans hRhs.symm
    · refine (comp_eqToHom_heq _ _).trans ?_
      have hFib : HEq (IndexedBundle.Hom.fiber (𝟙 X)).fiber (𝟙 X.fiber.fiber) := by
        rw [hIdFib]
        exact indexedBundle_eqToHom_fiber_heq hIdObj
      have hRhs : HEq (IndexedBundle.Hom.fiber (𝟙 fullObj)) (𝟙 X.fiber.fiber) := by
        rw [IndexedBundle.id_fiber (X := fullObj)]
        exact eqToHom_heq_id _
      exact hFib.trans hRhs.symm
  map_comp {X Y Z} φ ψ := by
    have hTailObj :
        ((sigmaIteratedCatPresheaf P Q).map φ.base.op).toFunctor.obj
            (((sigmaIteratedCatPresheaf P Q).map ψ.base.op).toFunctor.obj Z.fiber) =
          ((sigmaIteratedCatPresheaf P Q).map (φ.base ≫ ψ.base).op).toFunctor.obj Z.fiber := by
      rw [op_comp, CategoryTheory.Functor.map_comp, Cat.Hom.comp_toFunctor]; rfl
    let tail := ((sigmaIteratedCatPresheaf P Q).map φ.base.op).toFunctor.map ψ.fiber ≫
      eqToHom hTailObj
    have hCompFib : IndexedBundle.Hom.fiber (φ ≫ ψ) = φ.fiber ≫ tail := by
      rw [IndexedBundle.comp_fiber (f := φ) (g := ψ)]
    have hTail : HEq tail ((sigmaIteratedReindex P Q φ.base).map ψ.fiber) :=
      comp_eqToHom_heq _ _
    have hTailCodBase :
        (((sigmaIteratedCatPresheaf P Q).map (φ.base ≫ ψ.base).op).toFunctor.obj Z.fiber).base =
          ((P.map φ.base.op).toFunctor.obj
            ((sigmaIteratedReindex P Q ψ.base).obj Z.fiber).base) :=
      congrArg IndexedBundle.base hTailObj.symm
    have hTailCodFib : HEq
        (((sigmaIteratedCatPresheaf P Q).map (φ.base ≫ ψ.base).op).toFunctor.obj Z.fiber).fiber
        ((sigmaIteratedReindex P Q φ.base).obj
          ((sigmaIteratedReindex P Q ψ.base).obj Z.fiber)).fiber :=
      indexedBundle_obj_fiber_heq hTailObj.symm
    let baseX : IndexedBundle P := ⟨X.base, X.fiber.base⟩
    let baseY : IndexedBundle P := ⟨Y.base, Y.fiber.base⟩
    let baseZ : IndexedBundle P := ⟨Z.base, Z.fiber.base⟩
    let pφ : baseX ⟶ baseY := { base := φ.base, fiber := φ.fiber.base }
    let pψ : baseY ⟶ baseZ := { base := ψ.base, fiber := ψ.fiber.base }
    have hPComp : (P.map (pφ.base ≫ pψ.base).op).toFunctor.obj baseZ.fiber =
        (P.map φ.base.op).toFunctor.obj ((P.map ψ.base.op).toFunctor.obj Z.fiber.base) := by
      rw [op_comp, CategoryTheory.Functor.map_comp, Cat.Hom.comp_toFunctor]
      rfl
    refine indexedBundle_hom_eq_of_heq_same ?_ ?_
    · refine indexedBundle_hom_eq_of_heq_same rfl ?_
      have hTailBase : HEq tail.base ((P.map φ.base.op).toFunctor.map ψ.fiber.base) :=
        indexedBundle_hom_base_heq_of_heq rfl hTailObj.symm hTail
      have hBaseL : HEq (IndexedBundle.Hom.fiber (φ ≫ ψ)).base
          (φ.fiber.base ≫ (P.map φ.base.op).toFunctor.map ψ.fiber.base) := by
        rw [hCompFib]
        change HEq (φ.fiber.base ≫ tail.base)
          (φ.fiber.base ≫ (P.map φ.base.op).toFunctor.map ψ.fiber.base)
        exact heq_comp rfl rfl hTailCodBase HEq.rfl hTailBase
      have hBaseR : HEq (IndexedBundle.Hom.fiber (pφ ≫ pψ))
          (φ.fiber.base ≫ (P.map φ.base.op).toFunctor.map ψ.fiber.base) := by
        rw [IndexedBundle.comp_fiber]
        exact heq_comp rfl rfl hPComp HEq.rfl (comp_eqToHom_heq _ _)
      exact hBaseL.trans hBaseR.symm
    · refine (comp_eqToHom_heq _ _).trans ?_
      let F := (Q.map (IndexedBundle.cartesianLift φ.base Y.fiber.base).op).toFunctor
      let G := (Q.map (IndexedBundle.verticalHom φ.fiber.base).op).toFunctor
      let H := (Q.map pφ.op).toFunctor
      have hFG : F ⋙ G = H := (hom_mk_functor_eq P Q φ.base φ.fiber.base).symm
      have hTailBase : HEq tail.base ((P.map φ.base.op).toFunctor.map ψ.fiber.base) :=
        indexedBundle_hom_base_heq_of_heq rfl hTailObj.symm hTail
      have hTailFib : HEq tail.fiber (F.map ψ.fiber.fiber) :=
        (indexedBundle_hom_fiber_heq_of_heq rfl hTailObj.symm hTail).trans
          (comp_eqToHom_heq _ _)
      have hBCod := (fiber_cod_eq_of_heq (fiberCatPresheaf P Q X.base)
          hTailCodBase hTailCodFib hTailBase).trans
        (congrArg (fun K ↦ K.obj ((sigmaIteratedReindex P Q ψ.base).obj Z.fiber).fiber)
          (cartesianLift_verticalHom_functor_comm P Q φ.base ψ.fiber.base).symm)
      let aCod₁ := ((fiberCatPresheaf P Q Y.base).map ψ.fiber.base.op).toFunctor.obj
        ((sigmaIteratedReindex P Q ψ.base).obj Z.fiber).fiber
      have hACod : aCod₁ = (Q.map pψ.op).toFunctor.obj Z.fiber.fiber :=
        congrArg (fun K ↦ K.obj Z.fiber.fiber)
          (hom_mk_functor_eq P Q ψ.base ψ.fiber.base).symm
      have hMapLR : HEq (G.map tail.fiber) (H.map (ψ.fiber.fiber ≫ eqToHom hACod)) :=
        (heq_functor_map (rfl : G = G) rfl hBCod hTailFib).trans
          (heq_functor_map hFG rfl hACod (comp_eqToHom_heq ψ.fiber.fiber hACod).symm)
      have hMid : (F ⋙ G).obj Y.fiber.fiber = H.obj Y.fiber.fiber :=
        congrArg (fun K ↦ K.obj Y.fiber.fiber) hFG
      have hEnd := (congrArg G.obj hBCod).trans
        ((congrArg (fun K ↦ K.obj aCod₁) hFG).trans (congrArg H.obj hACod))
      have hCore : HEq (φ.fiber.fiber ≫ G.map tail.fiber)
          ((φ.fiber.fiber ≫ eqToHom hMid) ≫ H.map (ψ.fiber.fiber ≫ eqToHom hACod)) :=
        heq_comp rfl hMid hEnd (comp_eqToHom_heq φ.fiber.fiber hMid).symm hMapLR
      have hFibL : HEq (IndexedBundle.Hom.fiber (φ ≫ ψ)).fiber
          (φ.fiber.fiber ≫ G.map tail.fiber) := by
        rw [hCompFib]
        exact comp_comp_eqToHom_heq φ.fiber.fiber (G.map tail.fiber) _
      exact hFibL.trans (hCore.trans (comp_comp_eqToHom_heq _ _ _).symm)

attribute [local grind =] sigmaAssocFunctor_obj_base_base sigmaAssocFunctor_obj_base_fiber
  sigmaAssocFunctor_obj_fiber sigmaAssocFunctor_map_base_base sigmaAssocFunctor_map_base_fiber
  sigmaAssocFunctor_map_fiber

/-- Definitional expansion of `sigmaAssocFunctor`. -/
lemma sigmaAssocFunctor_def {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) :
    sigmaAssocFunctor P Q =
      { obj := fun X ↦ { base := ⟨X.base, X.fiber.base⟩, fiber := X.fiber.fiber }
        map := fun {X Y} φ ↦
          { base := ⟨φ.base, φ.fiber.base⟩
            fiber := φ.fiber.fiber ≫
              eqToHom (by
                exact congrArg (fun G ↦ G.obj Y.fiber.fiber)
                  (hom_mk_functor_eq P Q φ.base φ.fiber.base).symm) }
        map_id := (sigmaAssocFunctor P Q).map_id
        map_comp := (sigmaAssocFunctor P Q).map_comp } := rfl

private abbrev sigmaAssocInvObj {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃})
    (X : IndexedBundle Q) : IndexedBundle (sigmaIteratedCatPresheaf P Q) :=
  { base := X.base.base
    fiber := ⟨X.base.fiber, X.fiber⟩ }

private abbrev sigmaAssocInvMap {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃})
    {X Y : IndexedBundle Q} (ψ : X ⟶ Y) :
    sigmaAssocInvObj P Q X ⟶ sigmaAssocInvObj P Q Y :=
  { base := ψ.base.base
    fiber :=
      { base := ψ.base.fiber
        fiber := ψ.fiber ≫
          eqToHom (by
            exact congrArg (fun G ↦ G.obj Y.fiber)
              (hom_mk_functor_eq P Q ψ.base.base ψ.base.fiber)) } }

private lemma sigmaAssocInv_map_functor_map {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃})
    {X Y : IndexedBundle (sigmaIteratedCatPresheaf P Q)} (φ : X ⟶ Y) :
    sigmaAssocInvMap P Q ((sigmaAssocFunctor P Q).map φ) = φ := by
  refine indexedBundle_hom_eq_of_heq_same rfl (heq_of_eq <| indexedBundle_hom_eq_of_heq_same rfl ?_)
  exact (comp_eqToHom_heq _ _).trans (comp_eqToHom_heq φ.fiber.fiber _)

private lemma sigmaAssocFunctor_map_inv_map {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃})
    {X Y : IndexedBundle Q} (ψ : X ⟶ Y) :
    (sigmaAssocFunctor P Q).map (sigmaAssocInvMap P Q ψ) = ψ := by
  refine indexedBundle_hom_eq_of_heq_same rfl ?_
  exact (comp_eqToHom_heq _ _).trans (comp_eqToHom_heq ψ.fiber _)

private lemma sigmaAssocFunctor_map_injective {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃})
    {X Y : IndexedBundle (sigmaIteratedCatPresheaf P Q)} {φ₁ φ₂ : X ⟶ Y}
    (h : (sigmaAssocFunctor P Q).map φ₁ = (sigmaAssocFunctor P Q).map φ₂) : φ₁ = φ₂ :=
  (sigmaAssocInv_map_functor_map P Q φ₁).symm.trans
    ((congrArg (sigmaAssocInvMap P Q) h).trans (sigmaAssocInv_map_functor_map P Q φ₂))

/-- Inverse associativity functor
$G : \Sigma(\Sigma(\mathcal{C}, \mathcal{P}), \mathcal{Q}) \to
\Sigma(\mathcal{C}, \Sigma^{\mathcal{P}, \mathcal{Q}})$ reassociating nested triples
`((a, x), u) ↦ (a, (x, u))` on objects and `((f, i), λ) ↦ (f, (i, λ))` on morphisms. -/
@[simps]
def sigmaAssocInv {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) :
    IndexedBundle Q ⥤ IndexedBundle (sigmaIteratedCatPresheaf P Q) where
  obj X :=
    { base := X.base.base
      fiber := ⟨X.base.fiber, X.fiber⟩ }
  map {X Y} ψ :=
    { base := ψ.base.base
      fiber :=
        { base := ψ.base.fiber
          fiber := ψ.fiber ≫
            eqToHom (by
              exact congrArg (fun G ↦ G.obj Y.fiber)
                (hom_mk_functor_eq P Q ψ.base.base ψ.base.fiber)) } }
  map_id X := by
    exact sigmaAssocFunctor_map_injective P Q
      ((sigmaAssocFunctor_map_inv_map P Q (𝟙 X)).trans
        ((sigmaAssocFunctor P Q).map_id (sigmaAssocInvObj P Q X)).symm)
  map_comp φ ψ := by
    refine sigmaAssocFunctor_map_injective P Q
      ((sigmaAssocFunctor_map_inv_map P Q (φ ≫ ψ)).trans ?_)
    rw [Functor.map_comp, sigmaAssocFunctor_map_inv_map, sigmaAssocFunctor_map_inv_map]; rfl

attribute [local grind =] sigmaAssocInv_obj_base sigmaAssocInv_obj_fiber_base
  sigmaAssocInv_obj_fiber_fiber sigmaAssocInv_map_base sigmaAssocInv_map_fiber_base
  sigmaAssocInv_map_fiber_fiber

/-- Definitional expansion of `sigmaAssocInv`. -/
lemma sigmaAssocInv_def {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) :
    sigmaAssocInv P Q =
      { obj := fun X ↦ { base := X.base.base, fiber := ⟨X.base.fiber, X.fiber⟩ }
        map := fun {X Y} ψ ↦
          { base := ψ.base.base
            fiber :=
              { base := ψ.base.fiber
                fiber := ψ.fiber ≫
                  eqToHom (by
                    exact congrArg (fun G ↦ G.obj Y.fiber)
                      (hom_mk_functor_eq P Q ψ.base.base ψ.base.fiber)) } }
        map_id := (sigmaAssocInv P Q).map_id
        map_comp := (sigmaAssocInv P Q).map_comp } := rfl

private lemma sigmaAssocInv_map_functor_map_eq {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃})
    {X Y : IndexedBundle (sigmaIteratedCatPresheaf P Q)} (φ : X ⟶ Y) :
    (sigmaAssocInv P Q).map ((sigmaAssocFunctor P Q).map φ) = φ := by
  refine indexedBundle_hom_eq_of_heq_same rfl (heq_of_eq <| indexedBundle_hom_eq_of_heq_same rfl ?_)
  exact (comp_eqToHom_heq _ _).trans (comp_eqToHom_heq φ.fiber.fiber _)

/-- Composing `sigmaAssocFunctor P Q` followed by `sigmaAssocInv P Q` yields the strict identity
functor on `IndexedBundle (sigmaIteratedCatPresheaf P Q)`. -/
@[simp, grind =]
theorem sigmaAssocFunctor_comp_inv {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) :
    sigmaAssocFunctor P Q ⋙ sigmaAssocInv P Q =
      𝟭 (IndexedBundle (sigmaIteratedCatPresheaf P Q)) :=
  functor_eq_of_heq (fun _ ↦ rfl) (fun φ ↦ heq_of_eq (sigmaAssocInv_map_functor_map_eq P Q φ))

/-- Composing `sigmaAssocInv P Q` followed by `sigmaAssocFunctor P Q` yields the strict identity
functor on `IndexedBundle Q`. -/
@[simp, grind =]
theorem sigmaAssocInv_comp_functor {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) :
    sigmaAssocInv P Q ⋙ sigmaAssocFunctor P Q = 𝟭 (IndexedBundle Q) :=
  functor_eq_of_heq (fun _ ↦ rfl) (fun ψ ↦ heq_of_eq (sigmaAssocFunctor_map_inv_map P Q ψ))

/-- Strict isomorphism in $\mathbf{Cat}$ between the iterated Grothendieck constructions
$\Sigma(\mathcal{C}, \Sigma^{\mathcal{P}, \mathcal{Q}})$ and
$\Sigma(\Sigma(\mathcal{C}, \mathcal{P}), \mathcal{Q})$. -/
@[simps]
def sigmaIteratedIso {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) :
    Cat.of (IndexedBundle (sigmaIteratedCatPresheaf P Q)) ≅ Cat.of (IndexedBundle Q) where
  hom := (sigmaAssocFunctor P Q).toCatHom
  inv := (sigmaAssocInv P Q).toCatHom
  hom_inv_id := by
    ext : 1
    exact sigmaAssocFunctor_comp_inv P Q
  inv_hom_id := by
    ext : 1
    exact sigmaAssocInv_comp_functor P Q

/-- Definitional expansion of `sigmaIteratedIso`. -/
lemma sigmaIteratedIso_def {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) :
    sigmaIteratedIso P Q =
      { hom := (sigmaAssocFunctor P Q).toCatHom
        inv := (sigmaAssocInv P Q).toCatHom
        hom_inv_id := (sigmaIteratedIso P Q).hom_inv_id
        inv_hom_id := (sigmaIteratedIso P Q).inv_hom_id } := rfl

/-- Categorical equivalence between $\Sigma(\mathcal{C}, \Sigma^{\mathcal{P}, \mathcal{Q}})$ and
$\Sigma(\Sigma(\mathcal{C}, \mathcal{P}), \mathcal{Q})$ induced by `sigmaIteratedIso`. -/
@[simps!]
noncomputable def sigmaIteratedEquiv {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) :
    IndexedBundle (sigmaIteratedCatPresheaf P Q) ≌ IndexedBundle Q :=
  Cat.equivOfIso (sigmaIteratedIso P Q)

/-- Definitional expansion of `sigmaIteratedEquiv`. -/
lemma sigmaIteratedEquiv_def {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) :
    sigmaIteratedEquiv P Q = Cat.equivOfIso (sigmaIteratedIso P Q) := rfl

/-! ### Compatibility with base projections, vertical morphisms, and cartesian lifts -/

/-- `sigmaAssocFunctor P Q` commutes strictly with the composite base projection to `C`. -/
@[simp, grind =]
theorem sigmaAssocFunctor_comp_forget {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) :
    sigmaAssocFunctor P Q ⋙ IndexedBundle.forget Q ⋙ IndexedBundle.forget P =
      IndexedBundle.forget (sigmaIteratedCatPresheaf P Q) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ eq_eqToHom_refl_comp_eqToHom_refl _ _ rfl)

/-- `sigmaAssocInv P Q` commutes strictly with the composite base projection to `C`. -/
@[simp, grind =]
theorem sigmaAssocInv_comp_forget {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃}) :
    sigmaAssocInv P Q ⋙ IndexedBundle.forget (sigmaIteratedCatPresheaf P Q) =
      IndexedBundle.forget Q ⋙ IndexedBundle.forget P :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ eq_eqToHom_refl_comp_eqToHom_refl _ _ rfl)

/-- `sigmaAssocFunctor P Q` maps a doubly vertical morphism over `(a, x)` strictly to the vertical
morphism over `⟨a, x⟩` in `IndexedBundle Q`. -/
@[simp]
theorem sigmaAssocFunctor_map_verticalHom {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃})
    {a : C} {x : P.obj (op a)} {u u' : (fiberCatPresheaf P Q a).obj (op x)} (μ : u ⟶ u') :
    (sigmaAssocFunctor P Q).map
        (IndexedBundle.verticalHom (Bun := sigmaIteratedCatPresheaf P Q)
          (IndexedBundle.verticalHom (Bun := fiberCatPresheaf P Q a) μ)) =
      IndexedBundle.verticalHom (Bun := Q) (c := ⟨a, x⟩) μ := by
  let vInner := IndexedBundle.verticalHom (Bun := fiberCatPresheaf P Q a) μ
  have hCod : (⟨x, u'⟩ : IndexedBundle (fiberCatPresheaf P Q a)) =
      ((sigmaIteratedCatPresheaf P Q).map (𝟙 a).op).toFunctor.obj ⟨x, u'⟩ := by
    rw [op_id, CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor]; rfl
  have hL : HEq (IndexedBundle.Hom.fiber
      (IndexedBundle.verticalHom (Bun := sigmaIteratedCatPresheaf P Q) vInner)) vInner := by
    rw [IndexedBundle.verticalHom_fiber (Bun := sigmaIteratedCatPresheaf P Q) (u := vInner)]
    exact comp_eqToHom_heq vInner _
  refine indexedBundle_hom_eq_of_heq_same ?_ ?_
  · refine indexedBundle_hom_eq_of_heq_same rfl ?_
    have hBaseL : HEq (IndexedBundle.Hom.fiber
        (IndexedBundle.verticalHom (Bun := sigmaIteratedCatPresheaf P Q) vInner)).base
        (𝟙 x) := by
      exact (indexedBundle_hom_base_heq_of_heq rfl hCod.symm hL).trans HEq.rfl
    have hBaseR : HEq (IndexedBundle.Hom.fiber (IndexedBundle.verticalHom (Bun := Q)
        (c := ⟨a, x⟩) μ).base) (𝟙 x) := by
      change HEq (IndexedBundle.Hom.fiber (𝟙 (⟨a, x⟩ : IndexedBundle P))) (𝟙 x)
      rw [IndexedBundle.id_fiber]
      exact eqToHom_heq_id _
    exact hBaseL.trans hBaseR.symm
  · refine (comp_eqToHom_heq _ _).trans ?_
    have hFibL : HEq (IndexedBundle.Hom.fiber
        (IndexedBundle.verticalHom (Bun := sigmaIteratedCatPresheaf P Q) vInner)).fiber μ := by
      refine (indexedBundle_hom_fiber_heq_of_heq rfl hCod.symm hL).trans ?_
      rw [IndexedBundle.verticalHom_fiber (Bun := fiberCatPresheaf P Q a) (u := μ)]
      exact comp_eqToHom_heq μ _
    have hFibR : HEq (IndexedBundle.Hom.fiber (IndexedBundle.verticalHom (Bun := Q)
        (c := ⟨a, x⟩) μ)) μ := by
      rw [IndexedBundle.verticalHom_fiber (Bun := Q) (c := ⟨a, x⟩) (u := μ)]
      exact comp_eqToHom_heq μ _
    exact hFibL.trans hFibR.symm

/-- `sigmaAssocInv P Q` maps a vertical morphism over `⟨a, x⟩` in `IndexedBundle Q` strictly to the
doubly vertical morphism over `a` and `x` in `IndexedBundle (sigmaIteratedCatPresheaf P Q)`. -/
@[simp]
theorem sigmaAssocInv_map_verticalHom {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃})
    {a : C} {x : P.obj (op a)} {u u' : (fiberCatPresheaf P Q a).obj (op x)} (μ : u ⟶ u') :
    (sigmaAssocInv P Q).map (IndexedBundle.verticalHom (Bun := Q) (c := ⟨a, x⟩) μ) =
      IndexedBundle.verticalHom (Bun := sigmaIteratedCatPresheaf P Q)
        (IndexedBundle.verticalHom (Bun := fiberCatPresheaf P Q a) μ) :=
  sigmaAssocFunctor_map_injective P Q
    ((sigmaAssocFunctor_map_inv_map P Q _).trans (sigmaAssocFunctor_map_verticalHom P Q μ).symm)

/-- `sigmaAssocFunctor P Q` maps a cartesian lift over `f : a ⟶ b` in
`IndexedBundle (sigmaIteratedCatPresheaf P Q)` strictly to the iterated cartesian lift over
`IndexedBundle.cartesianLift f y` in `IndexedBundle Q`. -/
@[simp]
theorem sigmaAssocFunctor_map_cartesianLift {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃})
    {a b : C} (f : a ⟶ b) (y : P.obj (op b)) (v : (fiberCatPresheaf P Q b).obj (op y)) :
    (sigmaAssocFunctor P Q).map
        (IndexedBundle.cartesianLift (Bun := sigmaIteratedCatPresheaf P Q) f
          (⟨y, v⟩ : IndexedBundle (fiberCatPresheaf P Q b))) =
      IndexedBundle.cartesianLift (Bun := Q) (IndexedBundle.cartesianLift (Bun := P) f y) v := by
  let yt : (sigmaIteratedCatPresheaf P Q).obj (op b) :=
    (⟨y, v⟩ : IndexedBundle (fiberCatPresheaf P Q b))
  let yt' : IndexedBundle (fiberCatPresheaf P Q a) := (sigmaIteratedReindex P Q f).obj yt
  have hCartFib : HEq
      (IndexedBundle.Hom.fiber
        (IndexedBundle.cartesianLift (Bun := sigmaIteratedCatPresheaf P Q) f yt))
      (𝟙 yt') := by
    rw [IndexedBundle.cartesianLift_fiber (Bun := sigmaIteratedCatPresheaf P Q) f yt]; rfl
  refine indexedBundle_hom_eq_of_heq_same ?_ ?_
  · refine indexedBundle_hom_eq_of_heq_same rfl ?_
    have hL : HEq (IndexedBundle.Hom.fiber
        (IndexedBundle.cartesianLift (Bun := sigmaIteratedCatPresheaf P Q) f yt)).base
        (𝟙 ((P.map f.op).toFunctor.obj y)) :=
      indexedBundle_hom_base_heq_of_heq rfl rfl hCartFib
    have hR : HEq (IndexedBundle.Hom.fiber (IndexedBundle.cartesianLift (Bun := P) f y))
        (𝟙 ((P.map f.op).toFunctor.obj y)) := by
      rw [IndexedBundle.cartesianLift_fiber (Bun := P) f y]; rfl
    exact hL.trans hR.symm
  · refine (comp_eqToHom_heq _ _).trans ?_
    have hL : HEq (IndexedBundle.Hom.fiber
        (IndexedBundle.cartesianLift (Bun := sigmaIteratedCatPresheaf P Q) f yt)).fiber
        (𝟙 yt'.fiber) :=
      (indexedBundle_hom_fiber_heq_of_heq rfl rfl hCartFib).trans (by
        rw [IndexedBundle.id_fiber]
        exact eqToHom_heq_id _)
    have hR : HEq (IndexedBundle.Hom.fiber (IndexedBundle.cartesianLift (Bun := Q)
        (IndexedBundle.cartesianLift (Bun := P) f y) v))
        (𝟙 ((Q.map (IndexedBundle.cartesianLift (Bun := P) f y).op).toFunctor.obj v)) := by
      rw [IndexedBundle.cartesianLift_fiber (Bun := Q)
        (IndexedBundle.cartesianLift (Bun := P) f y) v]; rfl
    exact hL.trans hR.symm

/-- `sigmaAssocInv P Q` maps the iterated cartesian lift over `IndexedBundle.cartesianLift f y` in
`IndexedBundle Q` strictly to `IndexedBundle.cartesianLift f ⟨y, v⟩` in
`IndexedBundle (sigmaIteratedCatPresheaf P Q)`. -/
@[simp]
theorem sigmaAssocInv_map_cartesianLift {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃})
    {a b : C} (f : a ⟶ b) (y : P.obj (op b)) (v : (fiberCatPresheaf P Q b).obj (op y)) :
    (sigmaAssocInv P Q).map
        (IndexedBundle.cartesianLift (Bun := Q) (IndexedBundle.cartesianLift (Bun := P) f y) v) =
      IndexedBundle.cartesianLift (Bun := sigmaIteratedCatPresheaf P Q) f
        (⟨y, v⟩ : IndexedBundle (fiberCatPresheaf P Q b)) :=
  sigmaAssocFunctor_map_injective P Q
    ((sigmaAssocFunctor_map_inv_map P Q _).trans
      (sigmaAssocFunctor_map_cartesianLift P Q f y v).symm)

/-- Any strict section of `IndexedBundle (sigmaIteratedCatPresheaf P Q)` induces a strict section
of the first-stage Grothendieck bundle `IndexedBundle P` via `sigmaAssocFunctor P Q`. -/
instance instIsSectionSigmaAssocForget {C : Type u₁} [Category.{v₁} C]
    (P : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{v₃, u₃})
    (S : C ⥤ IndexedBundle (sigmaIteratedCatPresheaf P Q)) [hS : IndexedBundle.IsSection S] :
    IndexedBundle.IsSection (S ⋙ sigmaAssocFunctor P Q ⋙ IndexedBundle.forget Q) where
  comp_forget := by
    rw [Functor.assoc, Functor.assoc, sigmaAssocFunctor_comp_forget]
    exact hS.comp_forget

/-! ### Non-degenerate three-stage intended-domain witness -/

private lemma bool_ne_punit (h : Bool = PUnit) : False := by
  have h1 : cast h true = cast h false := Subsingleton.elim _ _
  have h2 : true = false := by simpa using congrArg (cast h.symm) h1
  exact Bool.noConfusion h2

private lemma eq_id_of_vert_eq_id {E : Type u₃} [Category.{v₃} E] {a b c : E}
    (u : a ⟶ a) (h₁ : a = b) (h₂ : a = c) (h₃ : c = b)
    (hf : u ≫ eqToHom h₁ = eqToHom h₂ ≫ eqToHom h₃) : u = 𝟙 a := by
  subst h₁ h₂; simpa using hf

private def witnessFirstLeft : WalkingParallelPair ⥤ WalkingParallelPair × Discrete Bool where
  obj w := (w, Discrete.mk true)
  map u := (u, 𝟙 (Discrete.mk true))

private def witnessFirstRight : WalkingParallelPair ⥤ WalkingParallelPair × Discrete Bool where
  obj _ := (WalkingParallelPair.one, Discrete.mk true)
  map _ := (𝟙 WalkingParallelPair.one, 𝟙 (Discrete.mk true))

private def witnessFirstObj : WalkingParallelPair → Cat.{0, 0}
  | .zero => Cat.of.{0, 0} (WalkingParallelPair × Discrete Bool)
  | .one => Cat.of.{0, 0} WalkingParallelPair

private def witnessFirstMap :
    ∀ {a b : WalkingParallelPair}, (a ⟶ b) → (witnessFirstObj b ⟶ witnessFirstObj a)
  | .zero, .zero, .id .zero => 𝟙 (witnessFirstObj .zero)
  | .one, .one, .id .one => 𝟙 (witnessFirstObj .one)
  | .zero, .one, .left => witnessFirstLeft.toCatHom
  | .zero, .one, .right => witnessFirstRight.toCatHom

private lemma witnessFirstMap_id (a : WalkingParallelPair) :
    witnessFirstMap (𝟙 a) = 𝟙 (witnessFirstObj a) := by
  cases a <;> rfl

private lemma witnessFirstMap_comp {a b c : WalkingParallelPair} (f : a ⟶ b) (g : b ⟶ c) :
    witnessFirstMap (f ≫ g) = witnessFirstMap g ≫ witnessFirstMap f := by
  cases f with
  | left =>
    cases g
    exact (Category.id_comp _).symm
  | right =>
    cases g
    exact (Category.id_comp _).symm
  | id =>
    cases a <;> cases g
    · exact (Category.comp_id _).symm
    · exact (Category.comp_id _).symm
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm

/-- Explicit non-constant first-stage presheaf `WalkingParallelPairᵒᵖ ⥤ Cat.{0, 0}` whose fiber
over `.zero` is `WalkingParallelPair × Discrete Bool` and whose fiber over `.one` is
`WalkingParallelPair`, with distinct reindexing functors along `.left` and `.right`. -/
private def witnessFirstPresheaf : WalkingParallelPairᵒᵖ ⥤ Cat.{0, 0} where
  obj c := witnessFirstObj (unop c)
  map f := witnessFirstMap f.unop
  map_id c := witnessFirstMap_id (unop c)
  map_comp f g := witnessFirstMap_comp g.unop f.unop

private abbrev witnessTargetObj : IndexedBundle witnessFirstPresheaf :=
  { base := .one, fiber := WalkingParallelPair.one }

/-- Explicit non-constant second-stage presheaf
`(IndexedBundle witnessFirstPresheaf)ᵒᵖ ⥤ Cat.{0, 1}` whose fiber over `X` is
`Discrete (X ⟶ ⟨.one, .one⟩) × Type 0`, combining representable discrete fibers (empty over
`⟨.zero, (.zero, ⟨false⟩)⟩` and multi-element over `⟨.zero, (.zero, ⟨true⟩)⟩`) with non-identity
fiber morphisms in `Type 0`. -/
private def witnessSecondPresheaf : (IndexedBundle witnessFirstPresheaf)ᵒᵖ ⥤ Cat.{0, 1} where
  obj X := Cat.of (Discrete (unop X ⟶ witnessTargetObj) × Type 0)
  map {X Y} u :=
    { toFunctor :=
        { obj := fun s ↦ (Discrete.mk (u.unop ≫ s.1.as), s.2)
          map := fun {s₁ s₂} m ↦
            (Discrete.eqToHom (congrArg (fun h ↦ u.unop ≫ h) (Discrete.eq_of_hom m.1)), m.2)
          map_id := fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
          map_comp := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) rfl } }
  map_id X := by
    ext : 1
    refine CategoryTheory.Functor.ext
      (fun s ↦ Prod.ext (Discrete.ext (Category.id_comp s.1.as)) rfl) ?_
    intro s₁ s₂ m
    exact Prod.ext (Subsingleton.elim _ _) (by simp)
  map_comp f g := by
    ext : 1
    refine CategoryTheory.Functor.ext
      (fun s ↦ Prod.ext (Discrete.ext (Category.assoc g.unop f.unop s.1.as)) rfl) ?_
    intro s₁ s₂ m
    exact Prod.ext (Subsingleton.elim _ _) (by simp)

/-- Existence of an explicit non-degenerate three-stage system `(C, P, Q)` where `P` and `Q` both
have non-equivalent fibers across their bases, both total categories
`IndexedBundle (sigmaIteratedCatPresheaf P Q)` and `IndexedBundle Q` are nontrivial, and
`sigmaIteratedIso P Q` maps both a non-identity endomorphism and a pair of distinct morphisms over
a non-identity base arrow faithfully. -/
theorem exists_nontrivial_three_stage_sigmaIteratedIso :
    ∃ (C : Type 0) (_ : SmallCategory C)
      (P : Cᵒᵖ ⥤ Cat.{0, 0}) (Q : (IndexedBundle P)ᵒᵖ ⥤ Cat.{0, 1}),
      (∃ c₁ c₂ : C, ¬ Nonempty (P.obj (op c₁) ≌ P.obj (op c₂))) ∧
      (∃ X₁ X₂ : IndexedBundle P, ¬ Nonempty (Q.obj (op X₁) ≌ Q.obj (op X₂))) ∧
      Nontrivial (IndexedBundle (sigmaIteratedCatPresheaf P Q)) ∧
      Nontrivial (IndexedBundle Q) ∧
      (∃ (Z : IndexedBundle (sigmaIteratedCatPresheaf P Q)) (e : Z ⟶ Z),
        e ≠ 𝟙 Z ∧
          (sigmaIteratedIso P Q).hom.toFunctor.map e ≠
            𝟙 ((sigmaIteratedIso P Q).hom.toFunctor.obj Z)) ∧
      (∃ (A B : IndexedBundle (sigmaIteratedCatPresheaf P Q)) (φ₁ φ₂ : A ⟶ B),
        A.base ≠ B.base ∧ φ₁ ≠ φ₂ ∧
          (sigmaIteratedIso P Q).hom.toFunctor.map φ₁ ≠
            (sigmaIteratedIso P Q).hom.toFunctor.map φ₂) := by
  refine ⟨WalkingParallelPair, inferInstance, witnessFirstPresheaf, witnessSecondPresheaf,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨.zero, .one, fun ⟨E⟩ ↦ ?_⟩
    let p₁ : WalkingParallelPair × Discrete Bool := (.zero, ⟨true⟩)
    let p₂ : WalkingParallelPair × Discrete Bool := (.zero, ⟨false⟩)
    let p₃ : WalkingParallelPair × Discrete Bool := (.one, ⟨true⟩)
    have h12 : IsEmpty (p₁ ⟶ p₂) := ⟨fun m ↦ Bool.noConfusion (Discrete.eq_of_hom m.2)⟩
    have h23 : IsEmpty (p₂ ⟶ p₃) := ⟨fun m ↦ Bool.noConfusion (Discrete.eq_of_hom m.2)⟩
    have h31 : IsEmpty (p₃ ⟶ p₁) := ⟨fun m ↦ by cases m.1⟩
    have notEq12 : E.functor.obj p₁ ≠ E.functor.obj p₂ := fun h ↦
      h12.false (E.functor.preimage (eqToHom h))
    have notEq23 : E.functor.obj p₂ ≠ E.functor.obj p₃ := fun h ↦
      h23.false (E.functor.preimage (eqToHom h))
    have notEq31 : E.functor.obj p₃ ≠ E.functor.obj p₁ := fun h ↦
      h31.false (E.functor.preimage (eqToHom h))
    rcases hp₁ : E.functor.obj p₁ with _ | _ <;>
      rcases hp₂ : E.functor.obj p₂ with _ | _ <;>
      rcases hp₃ : E.functor.obj p₃ with _ | _
    · exact notEq12 (hp₁.trans hp₂.symm)
    · exact notEq12 (hp₁.trans hp₂.symm)
    · exact notEq31 (hp₃.trans hp₁.symm)
    · exact notEq23 (hp₂.trans hp₃.symm)
    · exact notEq23 (hp₂.trans hp₃.symm)
    · exact notEq31 (hp₃.trans hp₁.symm)
    · exact notEq12 (hp₁.trans hp₂.symm)
    · exact notEq12 (hp₁.trans hp₂.symm)
  · let X₀ : IndexedBundle witnessFirstPresheaf :=
      { base := .zero
        fiber := (WalkingParallelPair.zero, Discrete.mk false) }
    refine ⟨X₀, witnessTargetObj, fun ⟨E⟩ ↦ ?_⟩
    have hEmpty : IsEmpty (X₀ ⟶ witnessTargetObj) := ⟨fun m ↦ by
      rcases m with ⟨mb, mf⟩
      dsimp [X₀, witnessTargetObj] at mb
      cases mb
      · have hhom : Discrete.mk false ⟶ Discrete.mk true := mf.2
        exact Bool.noConfusion (Discrete.eq_of_hom hhom)
      · have hhom : Discrete.mk false ⟶ Discrete.mk true := mf.2
        exact Bool.noConfusion (Discrete.eq_of_hom hhom)⟩
    exact hEmpty.false (E.inverse.obj (Discrete.mk (𝟙 witnessTargetObj), PUnit)).1.as
  · let Y₁ : IndexedBundle (sigmaIteratedCatPresheaf witnessFirstPresheaf witnessSecondPresheaf) :=
      { base := .one
        fiber :=
          { base := WalkingParallelPair.one
            fiber := (Discrete.mk (𝟙 witnessTargetObj), Bool) } }
    let Y₂ : IndexedBundle (sigmaIteratedCatPresheaf witnessFirstPresheaf witnessSecondPresheaf) :=
      { base := .one
        fiber :=
          { base := WalkingParallelPair.one
            fiber := (Discrete.mk (𝟙 witnessTargetObj), PUnit) } }
    refine ⟨Y₁, Y₂, fun h ↦ ?_⟩
    have hType : Bool = PUnit := by injection h with _ h1; injection h1 with _ h2; injection h2
    exact bool_ne_punit hType
  · let W₁ : IndexedBundle witnessSecondPresheaf :=
      { base := witnessTargetObj, fiber := (Discrete.mk (𝟙 witnessTargetObj), Bool) }
    let W₂ : IndexedBundle witnessSecondPresheaf :=
      { base := witnessTargetObj, fiber := (Discrete.mk (𝟙 witnessTargetObj), PUnit) }
    refine ⟨W₁, W₂, fun h ↦ ?_⟩
    have hType : Bool = PUnit := by injection h with _ h1; injection h1
    exact bool_ne_punit hType
  · let xOne : witnessFirstPresheaf.obj (op WalkingParallelPair.one) := WalkingParallelPair.one
    let uBool : witnessSecondPresheaf.obj (op ⟨WalkingParallelPair.one, xOne⟩) :=
      (Discrete.mk (𝟙 witnessTargetObj), Bool)
    let Z : IndexedBundle (sigmaIteratedCatPresheaf witnessFirstPresheaf witnessSecondPresheaf) :=
      ⟨WalkingParallelPair.one, ⟨xOne, uBool⟩⟩
    let μ : uBool ⟶ uBool := (𝟙 (Discrete.mk (𝟙 witnessTargetObj)),
      TypeCat.ofHom (fun _ : Bool ↦ true))
    let e : Z ⟶ Z :=
      IndexedBundle.verticalHom (Bun := sigmaIteratedCatPresheaf witnessFirstPresheaf
        witnessSecondPresheaf)
        (IndexedBundle.verticalHom
          (Bun := fiberCatPresheaf witnessFirstPresheaf witnessSecondPresheaf
            WalkingParallelPair.one) μ)
    have hμ : μ ≠ 𝟙 uBool := fun h ↦ by
      have h2 : TypeCat.ofHom (fun _ : Bool ↦ true) = 𝟙 (Bool : Type 0) :=
        congrArg Prod.snd h
      have hEval := ConcreteCategory.congr_hom h2 false
      exact Bool.noConfusion hEval
    have heMap : (sigmaIteratedIso witnessFirstPresheaf witnessSecondPresheaf).hom.toFunctor.map e ≠
        𝟙 ((sigmaIteratedIso witnessFirstPresheaf witnessSecondPresheaf).hom.toFunctor.obj Z) := by
      intro h
      let ZQ : IndexedBundle witnessSecondPresheaf := ⟨⟨WalkingParallelPair.one, xOne⟩, uBool⟩
      have hVert : IndexedBundle.verticalHom (Bun := witnessSecondPresheaf)
          (c := ⟨WalkingParallelPair.one, xOne⟩) μ = 𝟙 ZQ :=
        (sigmaAssocFunctor_map_verticalHom witnessFirstPresheaf witnessSecondPresheaf μ).symm.trans
          h
      have hf := IndexedBundle.hom_fiber_eq_of_eq hVert
      rw [IndexedBundle.verticalHom_fiber (Bun := witnessSecondPresheaf)
        (c := ⟨WalkingParallelPair.one, xOne⟩) (u := μ),
        IndexedBundle.id_fiber (X := ZQ)] at hf
      exact hμ (eq_id_of_vert_eq_id μ _ _ _ hf)
    refine ⟨Z, e, fun h ↦ heMap (by rw [h, CategoryTheory.Functor.map_id]), heMap⟩
  · let xOne : witnessFirstPresheaf.obj (op WalkingParallelPair.one) := WalkingParallelPair.one
    let xZero : witnessFirstPresheaf.obj (op WalkingParallelPair.zero) :=
      (WalkingParallelPair.one, Discrete.mk true)
    let liftHom : (⟨WalkingParallelPair.zero, xZero⟩ : IndexedBundle witnessFirstPresheaf) ⟶
        witnessTargetObj :=
      IndexedBundle.cartesianLift (Bun := witnessFirstPresheaf) WalkingParallelPairHom.left xOne
    let uZero : witnessSecondPresheaf.obj (op ⟨WalkingParallelPair.zero, xZero⟩) :=
      (Discrete.mk liftHom, Bool)
    let uOne : witnessSecondPresheaf.obj (op ⟨WalkingParallelPair.one, xOne⟩) :=
      (Discrete.mk (𝟙 witnessTargetObj), Bool)
    let A : IndexedBundle (sigmaIteratedCatPresheaf witnessFirstPresheaf witnessSecondPresheaf) :=
      ⟨WalkingParallelPair.zero, ⟨xZero, uZero⟩⟩
    let B : IndexedBundle (sigmaIteratedCatPresheaf witnessFirstPresheaf witnessSecondPresheaf) :=
      ⟨WalkingParallelPair.one, ⟨xOne, uOne⟩⟩
    let targetFib : witnessSecondPresheaf.obj (op ⟨WalkingParallelPair.zero, xZero⟩) :=
      ((fiberCatPresheaf witnessFirstPresheaf witnessSecondPresheaf .zero).map
        (op (𝟙 xZero))).toFunctor.obj
        ((witnessSecondPresheaf.map
          (IndexedBundle.cartesianLift (Bun := witnessFirstPresheaf)
            WalkingParallelPairHom.left xOne).op).toFunctor.obj uOne)
    have hTargetFib : uZero = targetFib := by
      refine Prod.ext (Discrete.ext ?_) rfl
      change liftHom = IndexedBundle.verticalHom (𝟙 xZero) ≫ liftHom
      rw [IndexedBundle.verticalHom_id, Category.id_comp]
    let endTrue : uZero ⟶ uZero :=
      (𝟙 (Discrete.mk liftHom), TypeCat.ofHom (fun _ : Bool ↦ true))
    let endFalse : uZero ⟶ uZero :=
      (𝟙 (Discrete.mk liftHom), TypeCat.ofHom (fun _ : Bool ↦ false))
    let φ₁ : A ⟶ B :=
      { base := WalkingParallelPairHom.left
        fiber := { base := 𝟙 xZero, fiber := endTrue ≫ eqToHom hTargetFib } }
    let φ₂ : A ⟶ B :=
      { base := WalkingParallelPairHom.left
        fiber := { base := 𝟙 xZero, fiber := endFalse ≫ eqToHom hTargetFib } }
    have hNe : φ₁ ≠ φ₂ := mk_mk_hom_ne (mk_mk_hom_ne fun h ↦ by
      have hEndEq : endTrue = endFalse :=
        eq_of_heq ((comp_eqToHom_heq endTrue hTargetFib).symm.trans
          ((heq_of_eq h).trans (comp_eqToHom_heq endFalse hTargetFib)))
      have hEval := ConcreteCategory.congr_hom (congrArg Prod.snd hEndEq) true
      exact Bool.noConfusion hEval)
    have hMapNe :
        (sigmaIteratedIso witnessFirstPresheaf witnessSecondPresheaf).hom.toFunctor.map φ₁ ≠
          (sigmaIteratedIso witnessFirstPresheaf witnessSecondPresheaf).hom.toFunctor.map φ₂ :=
      fun hEq ↦ hNe
        ((sigmaIteratedEquiv witnessFirstPresheaf witnessSecondPresheaf).functor.map_injective hEq)
    have hBaseNe : A.base ≠ B.base := fun h ↦ WalkingParallelPair.noConfusion h
    exact ⟨A, B, φ₁, φ₂, hBaseNe, hNe, hMapNe⟩

end Papers.arxiv_2109_04239

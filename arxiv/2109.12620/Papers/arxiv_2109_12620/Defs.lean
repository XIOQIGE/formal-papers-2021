module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Tounkara, "Simplicial Burnside
   ring", arXiv:2109.12620, https://arxiv.org/abs/2109.12620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Order.Interval.Finset.Defs

/-!
# Simplicial $G$-Sets, $n$-Slices, and Simplicial Marks

This module formalizes Section 2 (lines 277–443) of Ibrahima Tounkara, *Simplicial Burnside ring*
(`arXiv:2109.12620`):

- The category $\mathcal{C}_n^G$ (`SimplicialGSet n G`) of $(n, G)$-simplices, modeled as functors
  `Fin (n + 1) ⥤ Action FintypeCat.{u} G`, together with elementary step maps, chain and morphism
  constructors, face and degeneracy functors, and the simplicial identities (1)–(3).
- Explicit initial, terminal, binary product, and binary coproduct $(n, G)$-simplices, together
  with existence of finite products, finite coproducts, and initial objects.
- The poset $\Pi_n(G)$ (`Slice n G`) of $n$-slices $S_0 \le S_1 \le \dots \le S_n$ of subgroups of
  $G$, conjugation actions, normalizers, Weyl groups, subconjugacy, and the orbit poset
  $[\Pi_n(G)]$ (`SliceOrbit n G`).
- Indecomposable quotient simplices $(G/\bar{\mathcal{S}})_n$ (`quotientSimplex S`), simplicial
  marks $\phi_{\bar{\mathcal{S}}}$ (`simplexMark S X`), nested invariant sets (`invSet S X`), their
  canonical bijection, and all five mark properties (isomorphism invariance, $p$-group congruence,
  conjugacy characterization of isomorphism, subconjugacy characterization of mark dominance, and
  Weyl-group divisibility).

## Main declarations

- `Papers.arxiv_2109_12620.SimplicialGSet`, `Papers.arxiv_2109_12620.stepMap`,
  `Papers.arxiv_2109_12620.SimplicialGSet.ofChain`,
  `Papers.arxiv_2109_12620.SimplicialGSet.homMk`: $(n, G)$-simplices and chain constructors.
- `Papers.arxiv_2109_12620.faceFunctor`, `Papers.arxiv_2109_12620.degeneracyFunctor`: face and
  degeneracy functors satisfying simplicial identities (1)–(3).
- `Papers.arxiv_2109_12620.emptySimplex`, `Papers.arxiv_2109_12620.unitSimplex`,
  `Papers.arxiv_2109_12620.prodSimplex`, `Papers.arxiv_2109_12620.coprodSimplex`: explicit
  pointwise initial, terminal, product, and coproduct $(n, G)$-simplices.
- `Papers.arxiv_2109_12620.Slice`, `Papers.arxiv_2109_12620.sliceNormalizer`,
  `Papers.arxiv_2109_12620.SliceWeylGroup`, `Papers.arxiv_2109_12620.SliceOrbit`: $n$-slices,
  their normalizers and Weyl groups, and conjugacy classes of $n$-slices.
- `Papers.arxiv_2109_12620.quotientSimplex`, `Papers.arxiv_2109_12620.simplexMark`,
  `Papers.arxiv_2109_12620.invSet`, `Papers.arxiv_2109_12620.homQuotientSimplexEquivInvSet`:
  indecomposable quotient simplices, marks, nested invariant sets, and their bijection.

## Source correspondence

- `Simplicial_Burnside.tex` (`arXiv:2109.12620`, Section 2,
  L277–443):
  - Equations ``, ``, `` (L283–295) and Notation ``
    (L297–304): `SimplicialGSet`, `stepMap`, `SimplicialGSet.ofChain`, `SimplicialGSet.homMk`,
    `faceFunctor`, `degeneracyFunctor`, `faceFunctor_comp_faceFunctor`,
    `degeneracyFunctor_comp_degeneracyFunctor`, `faceFunctor_comp_degeneracyFunctor_of_lt`,
    `faceFunctor_comp_degeneracyFunctor_self`, `faceFunctor_comp_degeneracyFunctor_succ`,
    `faceFunctor_comp_degeneracyFunctor_of_gt`.
  - Proposition 2.2 (L342–347): `emptySimplex`, `isInitialEmptySimplex`, `unitSimplex`,
    `isTerminalUnitSimplex`, `prodSimplex`, `isLimitProdSimplex`, `coprodSimplex`,
    `isColimitCoprodSimplex`, `hasFiniteProducts_simplicialGSet`,
    `hasFiniteCoproducts_simplicialGSet`, `hasInitial_simplicialGSet`.
  - Definitions 2.3 & 2.4 (L349–357): `Slice`, `conjRight`, `sliceNormalizer`, `SliceWeylGroup`,
    `IsConjSlice`, `IsSubconjSlice`, `SliceOrbit`, `infSlice`, `mulSubgroupSlice`, `sliceFace`,
    `sliceDegeneracy`, `simplexPreorder`, `simplexHomEquiv`.
  - Notation 2.5 (L365–374) and Proposition 2.6 (L378–400): `quotientSimplex`,
    `indecomposable_quotientSimplex`, `simplexMark`, `invSet`, `homQuotientSimplexEquivInvSet`,
    `simplexMark_eq_card_invSet`, `simplexMark_quotientSimplex`.
  - Corollary 2.7 `` and `` (L404–442): `simplexMark_of_iso`,
    `simplexMark_modEq_mulSubgroupSlice`, `nonempty_iso_quotientSimplex_iff`,
    `forall_simplexMark_le_iff`, `forall_simplexMark_eq_iff`, `simplexMark_self_eq_card_weylGroup`,
    `simplexMark_self_dvd_simplexMark`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_12620

open CategoryTheory Limits
open scoped Pointwise

universe u

/-! ### Category of $(n, G)$-simplices and simplicial operators -/

/-- The category $\mathcal{C}_n^G$ of $(n, G)$-simplices, modeled as functors from `Fin (n + 1)`
to the category `Action FintypeCat.{u} G` of finite $G$-sets. -/
abbrev SimplicialGSet (n : ℕ) (G : Type u) [Group G] :=
  Fin (n + 1) ⥤ Action FintypeCat.{u} G

section SimplicialOperators

variable {n : ℕ} {G : Type u} [Group G]

private lemma action_hom_ext {A B : Action FintypeCat.{u} G} {f g : A ⟶ B}
    (h : ∀ x : A.V, f.hom x = g.hom x) : f = g :=
  Action.hom_ext _ _ (FintypeCat.hom_ext _ _ h)

private lemma natTrans_ext_val {X Y : SimplicialGSet n G} {α β : X ⟶ Y}
    (h : ∀ (i : Fin (n + 1)) (x : (X.obj i).V), (α.app i).hom x = (β.app i).hom x) : α = β :=
  NatTrans.ext (funext fun i ↦ action_hom_ext (h i))

private lemma action_hom_smul {A B : Action FintypeCat.{u} G} (φ : A ⟶ B) (g : G) (a : A.V) :
    φ.hom (g • a) = g • φ.hom a :=
  ConcreteCategory.congr_hom (φ.comm g) a

/-- The $i$-th elementary transition morphism $X_i \to X_{i+1}$ of an $(n, G)$-simplex $X$. -/
def stepMap (X : SimplicialGSet n G) (i : Fin n) : X.obj i.castSucc ⟶ X.obj i.succ :=
  X.map (homOfLE i.castSucc_le_succ)

lemma stepMap_def (X : SimplicialGSet n G) (i : Fin n) :
    stepMap X i = X.map (homOfLE i.castSucc_le_succ) := by rfl

@[reassoc]
lemma stepMap_naturality {X Y : SimplicialGSet n G} (α : X ⟶ Y) (i : Fin n) :
    stepMap X i ≫ α.app i.succ = α.app i.castSucc ≫ stepMap Y i :=
  α.naturality (homOfLE i.castSucc_le_succ)

namespace SimplicialGSet

/-- Iterated composition of `k` elementary step morphisms starting at vertex `i`. -/
@[expose]
def chainHomAux {C : Type*} [Category* C] {m : ℕ} (objs : Fin (m + 1) → C)
    (maps : ∀ i : Fin m, objs i.castSucc ⟶ objs i.succ) :
    ∀ (k : ℕ) (i : Fin (m + 1)) (hik : i.1 + k < m + 1), objs i ⟶ objs ⟨i.1 + k, hik⟩
  | 0, i, _ => 𝟙 (objs i)
  | k + 1, i, hik =>
    chainHomAux objs maps k i (Nat.lt_of_succ_lt hik) ≫
      maps ⟨i.1 + k, Nat.lt_of_succ_lt_succ hik⟩

private lemma chainHomAux_eq_of_eq {C : Type*} [Category* C] {m : ℕ} (objs : Fin (m + 1) → C)
    (maps : ∀ i : Fin m, objs i.castSucc ⟶ objs i.succ) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (i : Fin (m + 1)) (h₁ : i.1 + k₁ < m + 1) (h₂ : i.1 + k₂ < m + 1) :
    chainHomAux objs maps k₁ i h₁ =
      chainHomAux objs maps k₂ i h₂ ≫ eqToHom (by subst hk; rfl) := by subst hk; simp

private lemma maps_congr {C : Type*} [Category* C] {m : ℕ} (objs : Fin (m + 1) → C)
    (maps : ∀ i : Fin m, objs i.castSucc ⟶ objs i.succ) {i₁ i₂ : Fin m} (hi : i₁ = i₂) :
    maps i₁ = eqToHom (by rw [hi]) ≫ maps i₂ ≫ eqToHom (by rw [hi]) := by subst hi; simp

private lemma chainHomAux_congr_start {C : Type*} [Category* C] {m : ℕ} (objs : Fin (m + 1) → C)
    (maps : ∀ i : Fin m, objs i.castSucc ⟶ objs i.succ) (k : ℕ) {i₁ i₂ : Fin (m + 1)}
    (hi : i₁ = i₂) (h₁ : i₁.1 + k < m + 1) (h₂ : i₂.1 + k < m + 1) :
    chainHomAux objs maps k i₁ h₁ =
      eqToHom (by rw [hi]) ≫ chainHomAux objs maps k i₂ h₂ ≫ eqToHom (by subst hi; rfl) := by
  subst hi; simp

private lemma chainHomAux_add {C : Type*} [Category* C] {m : ℕ} (objs : Fin (m + 1) → C)
    (maps : ∀ i : Fin m, objs i.castSucc ⟶ objs i.succ) (k₁ k₂ : ℕ) (i : Fin (m + 1))
    (h12 : i.1 + (k₁ + k₂) < m + 1) :
    chainHomAux objs maps (k₁ + k₂) i h12 =
      chainHomAux objs maps k₁ i (by omega) ≫
        chainHomAux objs maps k₂ ⟨i.1 + k₁, by omega⟩ (by dsimp; omega) ≫
        eqToHom (Y := objs ⟨i.1 + (k₁ + k₂), h12⟩)
          (congrArg objs (Fin.ext (Nat.add_assoc i.1 k₁ k₂))) := by
  induction k₂ with
  | zero => simp [chainHomAux]
  | succ k₂ ih =>
    dsimp only [chainHomAux, Nat.add_eq]
    rw [ih (by omega), maps_congr objs maps (i₂ := ⟨(i.1 + k₁) + k₂, by omega⟩)
      (Fin.ext (Nat.add_assoc i.1 k₁ k₂).symm)]
    simp [Category.assoc]

/-- Composite morphism `objs i ⟶ objs j` along a chain of elementary step maps for `i ≤ j`. -/
@[expose]
def chainHom {C : Type*} [Category* C] {m : ℕ} (objs : Fin (m + 1) → C)
    (maps : ∀ i : Fin m, objs i.castSucc ⟶ objs i.succ) {i j : Fin (m + 1)} (h : i ≤ j) :
    objs i ⟶ objs j :=
  chainHomAux objs maps (j.1 - i.1) i (by omega) ≫
    eqToHom (congrArg objs (Fin.ext (Nat.add_sub_of_le h)))

lemma chainHom_refl {C : Type*} [Category* C] {m : ℕ} (objs : Fin (m + 1) → C)
    (maps : ∀ i : Fin m, objs i.castSucc ⟶ objs i.succ) (i : Fin (m + 1)) :
    chainHom objs maps (le_refl i) = 𝟙 (objs i) := by
  dsimp [chainHom]
  rw [chainHomAux_eq_of_eq objs maps (Nat.sub_self i.1) i _ i.2]
  simp [chainHomAux]

lemma chainHom_comp {C : Type*} [Category* C] {m : ℕ} (objs : Fin (m + 1) → C)
    (maps : ∀ i : Fin m, objs i.castSucc ⟶ objs i.succ) {i j l : Fin (m + 1)}
    (hij : i ≤ j) (hjl : j ≤ l) :
    chainHom objs maps (hij.trans hjl) = chainHom objs maps hij ≫ chainHom objs maps hjl := by
  dsimp [chainHom]
  have hsub : l.1 - i.1 = (j.1 - i.1) + (l.1 - j.1) := by omega
  rw [chainHomAux_eq_of_eq objs maps hsub i _ (by omega), chainHomAux_add,
    chainHomAux_congr_start objs maps (l.1 - j.1) (i₂ := j)
      (Fin.ext (Nat.add_sub_of_le hij)) _ (by omega)]
  simp [Category.assoc]

/-- Constructs an $(n, G)$-simplex from vertex objects and elementary step morphisms. -/
@[expose]
def ofChain (objs : Fin (n + 1) → Action FintypeCat.{u} G)
    (maps : ∀ i : Fin n, objs i.castSucc ⟶ objs i.succ) : SimplicialGSet n G where
  obj := objs
  map f := chainHom objs maps (leOfHom f)
  map_id i := chainHom_refl objs maps i
  map_comp f g := chainHom_comp objs maps (leOfHom f) (leOfHom g)

@[simp]
lemma ofChain_obj (objs : Fin (n + 1) → Action FintypeCat.{u} G)
    (maps : ∀ i : Fin n, objs i.castSucc ⟶ objs i.succ) (i : Fin (n + 1)) :
    (ofChain objs maps).obj i = objs i := rfl

@[simp]
lemma stepMap_ofChain (objs : Fin (n + 1) → Action FintypeCat.{u} G)
    (maps : ∀ i : Fin n, objs i.castSucc ⟶ objs i.succ) (i : Fin n) :
    stepMap (ofChain objs maps) i = maps i := by
  dsimp [stepMap, ofChain, chainHom]
  rw [chainHomAux_eq_of_eq objs maps (Nat.add_sub_cancel_left i.1 1) i.castSucc _ (by simp)]
  dsimp [chainHomAux]
  rw [Category.id_comp, maps_congr objs maps (i₂ := i) (Fin.ext (by simp))]
  simp

/-- Constructs a morphism $X \to Y$ of $(n, G)$-simplices from levelwise morphisms commuting with
each elementary step map. -/
def homMk {X Y : SimplicialGSet n G} (app : ∀ i : Fin (n + 1), X.obj i ⟶ Y.obj i)
    (comm : ∀ i : Fin n, stepMap X i ≫ app i.succ = app i.castSucc ≫ stepMap Y i) : X ⟶ Y where
  app := app
  naturality := by
    suffices ∀ (k : ℕ) (i j : Fin (n + 1)), i.1 + k = j.1 →
        ∀ (hij : i ≤ j), X.map (homOfLE hij) ≫ app j = app i ≫ Y.map (homOfLE hij) from
      fun i j f ↦ this (j.1 - i.1) i j (Nat.add_sub_of_le (leOfHom f)) (leOfHom f)
    intro k; induction k with
    | zero => intro i j hj hij; obtain rfl : i = j := Fin.ext (by omega); simp
    | succ k ih =>
      intro i j hj
      let m : Fin n := ⟨i.1 + k, by omega⟩
      have hmj : m.succ = j := Fin.ext (by simp [m, ← hj, Nat.add_assoc])
      rw [← hmj]; intro hij
      have him : i ≤ m.castSucc := Fin.mk_le_mk.mpr (Nat.le_add_right i.1 k)
      have hsplit : homOfLE hij = homOfLE him ≫ homOfLE m.castSucc_le_succ := rfl
      rw [hsplit, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        Category.assoc, ← stepMap_def, comm m, ← Category.assoc, ih i m.castSucc rfl him,
        Category.assoc, stepMap_def]

@[simp]
lemma homMk_app {X Y : SimplicialGSet n G} (app : ∀ i : Fin (n + 1), X.obj i ⟶ Y.obj i)
    (comm : ∀ i : Fin n, stepMap X i ≫ app i.succ = app i.castSucc ≫ stepMap Y i)
    (i : Fin (n + 1)) : (homMk app comm).app i = app i := by rfl

/-- Two morphisms of $(n, G)$-simplices are equal when their components agree at every level. -/
lemma hom_ext_step {X Y : SimplicialGSet n G} {f g : X ⟶ Y}
    (h : ∀ i : Fin (n + 1), f.app i = g.app i) : f = g := NatTrans.ext (funext h)

/-- Constructs an isomorphism $X \cong Y$ of $(n, G)$-simplices from levelwise isomorphisms
commuting with each elementary step map. -/
def isoMk {X Y : SimplicialGSet n G} (app : ∀ i : Fin (n + 1), X.obj i ≅ Y.obj i)
    (comm : ∀ i : Fin n, stepMap X i ≫ (app i.succ).hom = (app i.castSucc).hom ≫ stepMap Y i) :
    X ≅ Y where
  hom := homMk (fun i ↦ (app i).hom) comm
  inv := homMk (fun i ↦ (app i).inv) fun i ↦ by
    rw [← cancel_epi (app i.castSucc).hom, ← Category.assoc, ← comm i, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

@[simp] lemma isoMk_hom_app {X Y : SimplicialGSet n G} (app : ∀ i : Fin (n + 1), X.obj i ≅ Y.obj i)
    (comm : ∀ i : Fin n, stepMap X i ≫ (app i.succ).hom = (app i.castSucc).hom ≫ stepMap Y i)
    (i : Fin (n + 1)) : (isoMk app comm).hom.app i = (app i).hom := by rfl

@[simp] lemma isoMk_inv_app {X Y : SimplicialGSet n G} (app : ∀ i : Fin (n + 1), X.obj i ≅ Y.obj i)
    (comm : ∀ i : Fin n, stepMap X i ≫ (app i.succ).hom = (app i.castSucc).hom ≫ stepMap Y i)
    (i : Fin (n + 1)) : (isoMk app comm).inv.app i = (app i).inv := by rfl

end SimplicialGSet

private def precompSimplex {m k : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk k) :
    SimplicialGSet k G ⥤ SimplicialGSet m G where
  obj X := θ.toOrderHom.monotone.functor ⋙ X
  map α := CategoryTheory.Functor.whiskerLeft θ.toOrderHom.monotone.functor α

private lemma precompSimplex_id (m : ℕ) :
    precompSimplex (G := G) (𝟙 (SimplexCategory.mk m)) = 𝟭 (SimplicialGSet m G) := by
  let idHom : SimplexCategory.mk m ⟶ SimplexCategory.mk m := 𝟙 (SimplexCategory.mk m)
  have hid : idHom.toOrderHom.monotone.functor = 𝟭 (Fin (m + 1)) :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change ({ obj := fun X ↦ idHom.toOrderHom.monotone.functor ⋙ X
            map := fun α ↦ CategoryTheory.Functor.whiskerLeft
              idHom.toOrderHom.monotone.functor α } :
      SimplicialGSet m G ⥤ SimplicialGSet m G) = 𝟭 _
  rw [hid]
  rfl

private lemma precompSimplex_comp {m k l : ℕ} (θ₁ : SimplexCategory.mk m ⟶ SimplexCategory.mk k)
    (θ₂ : SimplexCategory.mk k ⟶ SimplexCategory.mk l) :
    precompSimplex (G := G) θ₂ ⋙ precompSimplex θ₁ = precompSimplex (θ₁ ≫ θ₂) :=
  rfl

/-- The $j$-th face functor $d_j : \mathcal{C}_{n+1}^G \to \mathcal{C}_n^G$ induced by
precomposition with the coface map $\delta_j : [n] \to [n+1]$. -/
@[expose]
def faceFunctor (j : Fin (n + 2)) : SimplicialGSet (n + 1) G ⥤ SimplicialGSet n G where
  obj X := (SimplexCategory.δ j).toOrderHom.monotone.functor ⋙ X
  map α := CategoryTheory.Functor.whiskerLeft (SimplexCategory.δ j).toOrderHom.monotone.functor α

@[simp]
lemma faceFunctor_obj_obj (j : Fin (n + 2)) (X : SimplicialGSet (n + 1) G) (k : Fin (n + 1)) :
    ((faceFunctor j).obj X).obj k = X.obj (j.succAbove k) := rfl

@[simp]
lemma faceFunctor_obj_map (j : Fin (n + 2)) (X : SimplicialGSet (n + 1) G) {k₁ k₂ : Fin (n + 1)}
    (f : k₁ ⟶ k₂) :
    ((faceFunctor j).obj X).map f =
      X.map (homOfLE ((Fin.succAboveOrderEmb j).monotone (leOfHom f))) := rfl

@[simp]
lemma faceFunctor_map_app (j : Fin (n + 2)) {X Y : SimplicialGSet (n + 1) G} (α : X ⟶ Y)
    (k : Fin (n + 1)) : ((faceFunctor j).map α).app k = α.app (j.succAbove k) := rfl

/-- The $i$-th degeneracy functor $s_i : \mathcal{C}_n^G \to \mathcal{C}_{n+1}^G$ induced by
precomposition with the codegeneracy map $\sigma_i : [n+1] \to [n]$. -/
@[expose]
def degeneracyFunctor (i : Fin (n + 1)) : SimplicialGSet n G ⥤ SimplicialGSet (n + 1) G where
  obj X := (SimplexCategory.σ i).toOrderHom.monotone.functor ⋙ X
  map α := CategoryTheory.Functor.whiskerLeft (SimplexCategory.σ i).toOrderHom.monotone.functor α

@[simp]
lemma degeneracyFunctor_obj_obj (i : Fin (n + 1)) (X : SimplicialGSet n G) (k : Fin (n + 2)) :
    ((degeneracyFunctor i).obj X).obj k = X.obj (i.predAbove k) := rfl

@[simp]
lemma degeneracyFunctor_obj_map (i : Fin (n + 1)) (X : SimplicialGSet n G) {k₁ k₂ : Fin (n + 2)}
    (f : k₁ ⟶ k₂) :
    ((degeneracyFunctor i).obj X).map f =
      X.map (homOfLE (i.predAboveOrderHom.monotone (leOfHom f))) := rfl

@[simp]
lemma degeneracyFunctor_map_app (i : Fin (n + 1)) {X Y : SimplicialGSet n G} (α : X ⟶ Y)
    (k : Fin (n + 2)) : ((degeneracyFunctor i).map α).app k = α.app (i.predAbove k) := rfl

private lemma faceFunctor_eq_precompSimplex {m : ℕ} (j : Fin (m + 2)) :
    faceFunctor (G := G) j = precompSimplex (SimplexCategory.δ j) := rfl

private lemma degeneracyFunctor_eq_precompSimplex {m : ℕ} (i : Fin (m + 1)) :
    degeneracyFunctor (G := G) i = precompSimplex (SimplexCategory.σ i) := rfl

/-- First simplicial identity $d_j \circ d_i = d_i \circ d_{j+1}$ for $i \le j$. -/
theorem faceFunctor_comp_faceFunctor {i j : Fin (n + 2)} (h : i ≤ j) :
    faceFunctor (G := G) i.castSucc ⋙ faceFunctor j =
      faceFunctor j.succ ⋙ faceFunctor i := by
  simp only [faceFunctor_eq_precompSimplex, precompSimplex_comp, SimplexCategory.δ_comp_δ h]

/-- Second simplicial identity $s_i \circ s_j = s_{j+1} \circ s_i$ for $i \le j$. -/
theorem degeneracyFunctor_comp_degeneracyFunctor {i j : Fin (n + 1)} (h : i ≤ j) :
    degeneracyFunctor (G := G) j ⋙ degeneracyFunctor i.castSucc =
      degeneracyFunctor i ⋙ degeneracyFunctor j.succ := by
  simp only [degeneracyFunctor_eq_precompSimplex, precompSimplex_comp, SimplexCategory.σ_comp_σ h]

/-- Third simplicial identity in the regime $i < j$: $d_i \circ s_j = s_{j-1} \circ d_i$. -/
theorem faceFunctor_comp_degeneracyFunctor_of_lt {i : Fin (n + 2)} {j : Fin (n + 1)}
    (h : i ≤ j.castSucc) :
    degeneracyFunctor (G := G) j.succ ⋙ faceFunctor i.castSucc =
      faceFunctor i ⋙ degeneracyFunctor j := by
  simp only [faceFunctor_eq_precompSimplex, degeneracyFunctor_eq_precompSimplex,
    precompSimplex_comp, SimplexCategory.δ_comp_σ_of_le h]

/-- Third simplicial identity in the regime $i = j$: $d_j \circ s_j = \mathrm{id}$. -/
@[simp]
theorem faceFunctor_comp_degeneracyFunctor_self (j : Fin (n + 1)) :
    degeneracyFunctor (G := G) j ⋙ faceFunctor j.castSucc = 𝟭 (SimplicialGSet n G) := by
  simp only [faceFunctor_eq_precompSimplex, degeneracyFunctor_eq_precompSimplex,
    precompSimplex_comp, SimplexCategory.δ_comp_σ_self, precompSimplex_id]

/-- Third simplicial identity in the regime $i = j + 1$: $d_{j+1} \circ s_j = \mathrm{id}$. -/
@[simp]
theorem faceFunctor_comp_degeneracyFunctor_succ (j : Fin (n + 1)) :
    degeneracyFunctor (G := G) j ⋙ faceFunctor j.succ = 𝟭 (SimplicialGSet n G) := by
  simp only [faceFunctor_eq_precompSimplex, degeneracyFunctor_eq_precompSimplex,
    precompSimplex_comp, SimplexCategory.δ_comp_σ_succ, precompSimplex_id]

/-- Third simplicial identity in the regime $i > j + 1$: $d_{i+1} \circ s_j = s_j \circ d_i$. -/
theorem faceFunctor_comp_degeneracyFunctor_of_gt {i : Fin (n + 2)} {j : Fin (n + 1)}
    (h : j.castSucc < i) :
    degeneracyFunctor (G := G) j.castSucc ⋙ faceFunctor i.succ =
      faceFunctor i ⋙ degeneracyFunctor j := by
  simp only [faceFunctor_eq_precompSimplex, degeneracyFunctor_eq_precompSimplex,
    precompSimplex_comp, SimplexCategory.δ_comp_σ_of_gt h]

end SimplicialOperators

/-! ### Finite products, finite coproducts, initial and terminal objects -/

/-- The initial $(n, G)$-simplex $\emptyset_n$ having the empty $G$-set at every level. -/
@[expose]
def emptySimplex (n : ℕ) (G : Type u) [Group G] : SimplicialGSet n G :=
  (CategoryTheory.Functor.const (Fin (n + 1))).obj
    { V := FintypeCat.of PEmpty.{u + 1}, ρ := 1 }

lemma emptySimplex_obj_V (n : ℕ) (G : Type u) [Group G] (i : Fin (n + 1)) :
    ((emptySimplex n G).obj i).V = FintypeCat.of PEmpty.{u + 1} := rfl

/-- The empty $(n, G)$-simplex $\emptyset_n$ is an initial object in $\mathcal{C}_n^G$. -/
def isInitialEmptySimplex (n : ℕ) (G : Type u) [Group G] : IsInitial (emptySimplex n G) :=
  IsInitial.ofUniqueHom
    (fun _ ↦
      { app := fun _ ↦
          { hom := FintypeCat.homMk PEmpty.elim
            comm := fun _ ↦ FintypeCat.hom_ext _ _ fun x ↦ PEmpty.elim x }
        naturality := fun _ _ _ ↦ action_hom_ext fun x ↦ PEmpty.elim x })
    (fun _ _ ↦ natTrans_ext_val fun _ x ↦ PEmpty.elim x)

/-- The terminal $(n, G)$-simplex $\mathbf{e}_n$ having the singleton $G$-set at every level. -/
@[expose]
def unitSimplex (n : ℕ) (G : Type u) [Group G] : SimplicialGSet n G :=
  (CategoryTheory.Functor.const (Fin (n + 1))).obj
    { V := FintypeCat.of PUnit.{u + 1}, ρ := 1 }

lemma unitSimplex_obj_V (n : ℕ) (G : Type u) [Group G] (i : Fin (n + 1)) :
    ((unitSimplex n G).obj i).V = FintypeCat.of PUnit.{u + 1} := rfl

/-- The singleton $(n, G)$-simplex $\mathbf{e}_n$ is a terminal object in $\mathcal{C}_n^G$. -/
def isTerminalUnitSimplex (n : ℕ) (G : Type u) [Group G] : IsTerminal (unitSimplex n G) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦
      { app := fun _ ↦
          { hom := FintypeCat.homMk (fun _ ↦ PUnit.unit)
            comm := fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl }
        naturality := fun _ _ _ ↦ action_hom_ext fun _ ↦ rfl })
    (fun _ _ ↦ natTrans_ext_val fun _ _ ↦ rfl)

section LimitsAndColimits

variable {n : ℕ} {G : Type u} [Group G]

/-- Pointwise binary product $X \times Y$ of two $(n, G)$-simplices. -/
@[expose]
def prodSimplex (X Y : SimplicialGSet n G) : SimplicialGSet n G where
  obj i :=
    { V := FintypeCat.of ((X.obj i).V × (Y.obj i).V)
      ρ := (Action.FintypeCat.ofMulAction G (FintypeCat.of ((X.obj i).V × (Y.obj i).V))).ρ }
  map f :=
    { hom := FintypeCat.homMk (Prod.map (X.map f).hom (Y.map f).hom)
      comm := fun g ↦ FintypeCat.hom_ext _ _ fun ⟨x, y⟩ ↦
        Prod.ext (ConcreteCategory.congr_hom ((X.map f).comm g) x)
          (ConcreteCategory.congr_hom ((Y.map f).comm g) y) }
  map_id i := Action.hom_ext _ _ (FintypeCat.hom_ext _ _ fun ⟨x, y⟩ ↦
    Prod.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (X.map_id i)) x)
      (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (Y.map_id i)) y))
  map_comp f g := Action.hom_ext _ _ (FintypeCat.hom_ext _ _ fun ⟨x, y⟩ ↦
    Prod.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (X.map_comp f g)) x)
      (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (Y.map_comp f g)) y))

lemma prodSimplex_obj_V (X Y : SimplicialGSet n G) (i : Fin (n + 1)) :
    ((prodSimplex X Y).obj i).V = FintypeCat.of ((X.obj i).V × (Y.obj i).V) := rfl

@[simp] lemma prodSimplex_map_hom_apply (X Y : SimplicialGSet n G) {i j : Fin (n + 1)} (f : i ⟶ j)
    (p : (X.obj i).V × (Y.obj i).V) :
    ((prodSimplex X Y).map f).hom p = ((X.map f).hom p.1, (Y.map f).hom p.2) := rfl

/-- First projection $X \times Y \to X$ for `prodSimplex`. -/
def prodSimplexFst (X Y : SimplicialGSet n G) : prodSimplex X Y ⟶ X where
  app _ := { hom := FintypeCat.homMk Prod.fst, comm := fun _ ↦ rfl }

/-- Second projection $X \times Y \to Y$ for `prodSimplex`. -/
def prodSimplexSnd (X Y : SimplicialGSet n G) : prodSimplex X Y ⟶ Y where
  app _ := { hom := FintypeCat.homMk Prod.snd, comm := fun _ ↦ rfl }

/-- `prodSimplex X Y` is a categorical binary product of $X$ and $Y$ in $\mathcal{C}_n^G$. -/
def isLimitProdSimplex (X Y : SimplicialGSet n G) :
    IsLimit (BinaryFan.mk (prodSimplexFst X Y) (prodSimplexSnd X Y)) :=
  BinaryFan.IsLimit.mk _
    (fun f g ↦
      { app := fun i ↦
          { hom := FintypeCat.homMk fun t ↦ ((f.app i).hom t, (g.app i).hom t)
            comm := fun γ ↦ FintypeCat.hom_ext _ _ fun t ↦
              Prod.ext (action_hom_smul (f.app i) γ t) (action_hom_smul (g.app i) γ t) }
        naturality := fun _ _ φ ↦ action_hom_ext fun t ↦
          Prod.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (f.naturality φ)) t)
            (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (g.naturality φ)) t) })
    (fun _ _ ↦ natTrans_ext_val fun _ _ ↦ rfl)
    (fun _ _ ↦ natTrans_ext_val fun _ _ ↦ rfl)
    (fun _ _ _ h₁ h₂ ↦ natTrans_ext_val fun i t ↦ Prod.ext
      (ConcreteCategory.congr_hom (congrArg (fun α ↦ (α.app i).hom) h₁) t)
      (ConcreteCategory.congr_hom (congrArg (fun α ↦ (α.app i).hom) h₂) t))

/-- Pointwise binary coproduct $X \sqcup Y$ of two $(n, G)$-simplices. -/
@[expose]
def coprodSimplex (X Y : SimplicialGSet n G) : SimplicialGSet n G where
  obj i :=
    { V := FintypeCat.of ((X.obj i).V ⊕ (Y.obj i).V)
      ρ := (Action.FintypeCat.ofMulAction G (FintypeCat.of ((X.obj i).V ⊕ (Y.obj i).V))).ρ }
  map f :=
    { hom := FintypeCat.homMk (Sum.map (X.map f).hom (Y.map f).hom)
      comm := fun g ↦ FintypeCat.hom_ext _ _ <| by
        rintro (x | y)
        · exact congrArg Sum.inl (ConcreteCategory.congr_hom ((X.map f).comm g) x)
        · exact congrArg Sum.inr (ConcreteCategory.congr_hom ((Y.map f).comm g) y) }
  map_id i := Action.hom_ext _ _ (FintypeCat.hom_ext _ _ <| by
    rintro (x | y)
    · exact congrArg Sum.inl (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (X.map_id i)) x)
    · exact congrArg Sum.inr (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (Y.map_id i)) y))
  map_comp f g := Action.hom_ext _ _ (FintypeCat.hom_ext _ _ <| by
    rintro (x | y)
    · exact congrArg Sum.inl
        (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (X.map_comp f g)) x)
    · exact congrArg Sum.inr
        (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (Y.map_comp f g)) y))

lemma coprodSimplex_obj_V (X Y : SimplicialGSet n G) (i : Fin (n + 1)) :
    ((coprodSimplex X Y).obj i).V = FintypeCat.of ((X.obj i).V ⊕ (Y.obj i).V) := rfl

@[simp] lemma coprodSimplex_map_hom_inl (X Y : SimplicialGSet n G) {i j : Fin (n + 1)} (f : i ⟶ j)
    (x : (X.obj i).V) :
    ((coprodSimplex X Y).map f).hom (Sum.inl x) = Sum.inl ((X.map f).hom x) := rfl

@[simp] lemma coprodSimplex_map_hom_inr (X Y : SimplicialGSet n G) {i j : Fin (n + 1)} (f : i ⟶ j)
    (y : (Y.obj i).V) :
    ((coprodSimplex X Y).map f).hom (Sum.inr y) = Sum.inr ((Y.map f).hom y) := rfl

/-- Left coproduct injection $X \to X \sqcup Y$ for `coprodSimplex`. -/
def coprodSimplexInl (X Y : SimplicialGSet n G) : X ⟶ coprodSimplex X Y where
  app _ := { hom := FintypeCat.homMk Sum.inl, comm := fun _ ↦ rfl }
  naturality _ _ _ := action_hom_ext fun _ ↦ rfl

/-- Right coproduct injection $Y \to X \sqcup Y$ for `coprodSimplex`. -/
def coprodSimplexInr (X Y : SimplicialGSet n G) : Y ⟶ coprodSimplex X Y where
  app _ := { hom := FintypeCat.homMk Sum.inr, comm := fun _ ↦ rfl }
  naturality _ _ _ := action_hom_ext fun _ ↦ rfl

/-- `coprodSimplex X Y` is a categorical binary coproduct of $X$ and $Y$ in $\mathcal{C}_n^G$. -/
def isColimitCoprodSimplex (X Y : SimplicialGSet n G) :
    IsColimit (BinaryCofan.mk (coprodSimplexInl X Y) (coprodSimplexInr X Y)) :=
  BinaryCofan.IsColimit.mk _
    (fun f g ↦
      { app := fun i ↦
          { hom := FintypeCat.homMk (Sum.elim (f.app i).hom (g.app i).hom)
            comm := fun γ ↦ FintypeCat.hom_ext _ _ <| by
              rintro (x | y)
              · exact action_hom_smul (f.app i) γ x
              · exact action_hom_smul (g.app i) γ y }
        naturality := fun _ _ φ ↦ action_hom_ext <| by
          rintro (x | y)
          · exact ConcreteCategory.congr_hom (congrArg Action.Hom.hom (f.naturality φ)) x
          · exact ConcreteCategory.congr_hom (congrArg Action.Hom.hom (g.naturality φ)) y })
    (fun _ _ ↦ natTrans_ext_val fun _ _ ↦ rfl)
    (fun _ _ ↦ natTrans_ext_val fun _ _ ↦ rfl)
    (fun _ _ _ h₁ h₂ ↦ natTrans_ext_val fun i ↦ by
      rintro (x | y)
      · exact ConcreteCategory.congr_hom (congrArg (fun α ↦ (α.app i).hom) h₁) x
      · exact ConcreteCategory.congr_hom (congrArg (fun α ↦ (α.app i).hom) h₂) y)

end LimitsAndColimits

/-- The category $\mathcal{C}_n^G$ of $(n, G)$-simplices has all finite products. -/
theorem hasFiniteProducts_simplicialGSet (n : ℕ) (G : Type u) [Group G] :
    HasFiniteProducts (SimplicialGSet n G) := ⟨fun _ ↦ inferInstance⟩

/-- The category $\mathcal{C}_n^G$ of $(n, G)$-simplices has all finite coproducts. -/
theorem hasFiniteCoproducts_simplicialGSet (n : ℕ) (G : Type u) [Group G] :
    HasFiniteCoproducts (SimplicialGSet n G) := ⟨fun _ ↦ inferInstance⟩

/-- The category $\mathcal{C}_n^G$ of $(n, G)$-simplices has an initial object. -/
theorem hasInitial_simplicialGSet (n : ℕ) (G : Type u) [Group G] :
    HasInitial (SimplicialGSet n G) := (isInitialEmptySimplex n G).hasInitial

/-- The category $\mathcal{C}_n^G$ of $(n, G)$-simplices has a terminal object. -/
theorem hasTerminal_simplicialGSet (n : ℕ) (G : Type u) [Group G] :
    HasTerminal (SimplicialGSet n G) := (isTerminalUnitSimplex n G).hasTerminal

/-! ### $n$-slices $\Pi_n(G)$, conjugation, normalizers, Weyl groups, and slice orbits -/

/-- An $n$-slice of $G$, i.e. a monotone chain $S_0 \le S_1 \le \dots \le S_n$ of subgroups of
$G$. The set of all $n$-slices is $\Pi_n(G)$. -/
abbrev Slice (n : ℕ) (G : Type u) [Group G] := Fin (n + 1) →o Subgroup G

/-- Scoped finiteness of $\Pi_n(G)$ when $G$ is finite. -/
scoped instance instFiniteSlice {n : ℕ} {G : Type u} [Group G] [Finite G] : Finite (Slice n G) :=
  Finite.of_injective (fun (S : Slice n G) (i : Fin (n + 1)) ↦ (S i : Set G)) fun _ _ h ↦
    DFunLike.ext _ _ fun i ↦ SetLike.coe_injective (congrFun h i)

/-- When $G$ is finite, the poset $\Pi_n(G)$ of $n$-slices is finite. -/
theorem finite_slice (n : ℕ) (G : Type u) [Group G] [Finite G] : Finite (Slice n G) :=
  inferInstance

section Slices

variable {n : ℕ} {G : Type u} [Group G]

lemma slice_le_iff {T S : Slice n G} : T ≤ S ↔ ∀ i : Fin (n + 1), T i ≤ S i := Iff.rfl

/-- Scoped locally finite order structure on $\Pi_n(G)$ for a finite group $G$. -/
noncomputable scoped instance instLocallyFiniteOrderSlice [Finite G] :
    LocallyFiniteOrder (Slice n G) :=
  LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _

/-- Left conjugation action ${}^g \bar{\mathcal{S}}$ of $G$ on $\Pi_n(G)$, given coordinatewise by
$(g \cdot \bar{\mathcal{S}})_i = g S_i g^{-1}$. -/
scoped instance instMulActionSlice : MulAction G (Slice n G) where
  smul g S :=
    { toFun := fun i ↦ MulAut.conj g • S i
      monotone' := fun _ _ h ↦ Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr (S.monotone h) }
  one_smul S := DFunLike.ext _ _ fun i ↦ by
    change MulAut.conj (1 : G) • S i = S i
    rw [map_one, one_smul]
  mul_smul g₁ g₂ S := DFunLike.ext _ _ fun i ↦ by
    change MulAut.conj (g₁ * g₂) • S i = MulAut.conj g₁ • (MulAut.conj g₂ • S i)
    rw [map_mul, mul_smul]

@[scoped simp]
lemma smul_slice_apply (g : G) (S : Slice n G) (i : Fin (n + 1)) :
    (g • S) i = MulAut.conj g • S i := rfl

@[scoped simp]
lemma smul_slice_le_smul_slice_iff (g : G) (T S : Slice n G) : g • T ≤ g • S ↔ T ≤ S :=
  forall_congr' fun _ ↦ Subgroup.pointwise_smul_le_pointwise_smul_iff

/-- Right conjugation $\bar{\mathcal{S}}^g := g^{-1} \cdot \bar{\mathcal{S}}$ of an $n$-slice by
$g \in G$, sending $i \mapsto g^{-1} S_i g$. -/
def conjRight (S : Slice n G) (g : G) : Slice n G := g⁻¹ • S

lemma conjRight_def (S : Slice n G) (g : G) : conjRight S g = g⁻¹ • S := by rfl

@[simp]
lemma conjRight_apply (S : Slice n G) (g : G) (i : Fin (n + 1)) :
    conjRight S g i = MulAut.conj g⁻¹ • S i := by rfl

@[simp]
lemma conjRight_one (S : Slice n G) : conjRight S 1 = S := by simp [conjRight]

lemma conjRight_mul (S : Slice n G) (g₁ g₂ : G) :
    conjRight S (g₁ * g₂) = conjRight (conjRight S g₁) g₂ := by simp [conjRight, mul_smul]

lemma conjRight_le_iff {S T : Slice n G} {g : G} : conjRight S g ≤ T ↔ S ≤ g • T := by
  rw [conjRight_def, ← smul_slice_le_smul_slice_iff g, smul_inv_smul]

private lemma conj_smul_subgroup_eq_self_iff {H : Subgroup G} {g : G} :
    MulAut.conj g • H = H ↔ g ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  refine ⟨fun h x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, fun hg ↦ ?_⟩
  · have hmem : MulAut.conj g x ∈ MulAut.conj g • H := Subgroup.smul_mem_pointwise_smul x _ H hx
    simpa [MulAut.conj_apply, h] using hmem
  · rw [← h, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      MulAut.conj_inv_apply] at hx
    simpa [mul_assoc] using hx
  · ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
    have hginv : g⁻¹ ∈ Subgroup.normalizer (H : Set G) :=
      (Subgroup.normalizer (H : Set G)).inv_mem (Subgroup.mem_normalizer_iff.mpr hg)
    simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp hginv x).symm

/-- Normalizer $N_G(\bar{\mathcal{S}}) = \bigcap_{i=0}^n N_G(S_i)$ of an $n$-slice
$\bar{\mathcal{S}}$, defined as its stabilizer under left conjugation by $G$. -/
def sliceNormalizer (S : Slice n G) : Subgroup G := MulAction.stabilizer G S

lemma sliceNormalizer_def (S : Slice n G) : sliceNormalizer S = MulAction.stabilizer G S := by rfl

@[simp]
lemma mem_sliceNormalizer_iff {S : Slice n G} {g : G} :
    g ∈ sliceNormalizer S ↔ ∀ i : Fin (n + 1), g ∈ Subgroup.normalizer (S i : Set G) := by
  rw [sliceNormalizer_def, MulAction.mem_stabilizer_iff, DFunLike.ext_iff]
  exact forall_congr' fun _ ↦ conj_smul_subgroup_eq_self_iff

lemma sliceNormalizer_eq_iInf (S : Slice n G) :
    sliceNormalizer S = ⨅ i : Fin (n + 1), Subgroup.normalizer (S i : Set G) := by
  ext g; simp [Subgroup.mem_iInf]

/-- The bottom subgroup $S_0$ of an $n$-slice $\bar{\mathcal{S}}$ is contained in
$N_G(\bar{\mathcal{S}})$. -/
lemma bot_le_sliceNormalizer (S : Slice n G) : S 0 ≤ sliceNormalizer S := fun _ hg ↦
  mem_sliceNormalizer_iff.mpr fun i ↦ Subgroup.le_normalizer (S.monotone (Fin.zero_le i) hg)

lemma smul_slice_eq_self_of_mem_bot {S : Slice n G} {g : G} (hg : g ∈ S 0) : g • S = S :=
  MulAction.mem_stabilizer_iff.mp (bot_le_sliceNormalizer S hg)

/-- The pullback of $S_0$ to $N_G(\bar{\mathcal{S}})$ is normal in $N_G(\bar{\mathcal{S}})$. -/
instance instNormalBotSubgroupOfSliceNormalizer (S : Slice n G) :
    ((S 0).subgroupOf (sliceNormalizer S)).Normal :=
  ⟨fun x hx y ↦ Subgroup.mem_subgroupOf.mpr <|
    (Subgroup.mem_normalizer_iff.mp ((mem_sliceNormalizer_iff.mp y.2) 0) x.1).mp
      (Subgroup.mem_subgroupOf.mp hx)⟩

/-- The Weyl group $W_G(\bar{\mathcal{S}}) = N_G(\bar{\mathcal{S}}) / S_0$ of an $n$-slice. -/
abbrev SliceWeylGroup (S : Slice n G) := sliceNormalizer S ⧸ (S 0).subgroupOf (sliceNormalizer S)

/-- Two $n$-slices $\bar{\mathcal{S}}$ and $\bar{\mathcal{T}}$ are $G$-conjugate
($\bar{\mathcal{S}} =_G \bar{\mathcal{T}}$) if $g \cdot \bar{\mathcal{S}} = \bar{\mathcal{T}}$ for
some $g \in G$. -/
def IsConjSlice (S T : Slice n G) : Prop := ∃ g : G, g • S = T

@[simp] lemma isConjSlice_iff {S T : Slice n G} : IsConjSlice S T ↔ ∃ g : G, g • S = T := by rfl

lemma isConjSlice_refl (S : Slice n G) : IsConjSlice S S := ⟨1, one_smul G S⟩

lemma isConjSlice_symm {S T : Slice n G} (h : IsConjSlice S T) : IsConjSlice T S := by
  rcases h with ⟨g, rfl⟩; exact ⟨g⁻¹, inv_smul_smul g S⟩

lemma isConjSlice_trans {R S T : Slice n G} (h₁ : IsConjSlice R S) (h₂ : IsConjSlice S T) :
    IsConjSlice R T := by
  rcases h₁ with ⟨g₁, rfl⟩; rcases h₂ with ⟨g₂, rfl⟩; exact ⟨g₂ * g₁, mul_smul g₂ g₁ R⟩

/-- Subconjugacy $\bar{\mathcal{T}} \preceq_G \bar{\mathcal{S}}$ of $n$-slices:
$g \cdot \bar{\mathcal{T}} \le \bar{\mathcal{S}}$ for some $g \in G$. -/
def IsSubconjSlice (T S : Slice n G) : Prop := ∃ g : G, g • T ≤ S

@[simp] lemma isSubconjSlice_iff {T S : Slice n G} : IsSubconjSlice T S ↔ ∃ g : G, g • T ≤ S := by
  rfl

lemma isSubconjSlice_refl (S : Slice n G) : IsSubconjSlice S S := ⟨1, by simp⟩

lemma isSubconjSlice_trans {R T S : Slice n G} (h₁ : IsSubconjSlice R T)
    (h₂ : IsSubconjSlice T S) : IsSubconjSlice R S := by
  rcases h₁ with ⟨g₁, hg₁⟩; rcases h₂ with ⟨g₂, hg₂⟩
  exact ⟨g₂ * g₁, by rw [mul_smul]; exact ((smul_slice_le_smul_slice_iff g₂ _ _).mpr hg₁).trans hg₂⟩

lemma IsConjSlice.isSubconjSlice {T S : Slice n G} (h : IsConjSlice T S) : IsSubconjSlice T S := by
  rcases h with ⟨g, rfl⟩; exact ⟨g, le_rfl⟩

/-- In a finite group $G$, mutual subconjugacy of $n$-slices is equivalent to conjugacy. -/
theorem isSubconjSlice_and_symm_iff_isConjSlice [Finite G] {T S : Slice n G} :
    (IsSubconjSlice T S ∧ IsSubconjSlice S T) ↔ IsConjSlice T S := by
  refine ⟨fun ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ ↦ ⟨g₁, DFunLike.ext _ _ fun i ↦ ?_⟩,
    fun h ↦ ⟨h.isSubconjSlice, (isConjSlice_symm h).isSubconjSlice⟩⟩
  have hcard₁ : Nat.card ((g₁ • T) i) = Nat.card (T i) :=
    Nat.card_congr (Subgroup.equivSMul (MulAut.conj g₁) (T i)).symm.toEquiv
  have hcard₂ : Nat.card ((g₂ • S) i) = Nat.card (S i) :=
    Nat.card_congr (Subgroup.equivSMul (MulAut.conj g₂) (S i)).symm.toEquiv
  exact Subgroup.eq_of_le_of_card_ge (hg₁ i)
    (by rw [hcard₁, ← hcard₂]; exact Subgroup.card_le_of_le (hg₂ i))

end Slices

/-- The set $[\Pi_n(G)]$ of $G$-conjugacy classes (orbits) of $n$-slices of $G$. -/
@[expose] def SliceOrbit (n : ℕ) (G : Type u) [Group G] : Type u :=
  MulAction.orbitRel.Quotient G (Slice n G)

section SliceOrbits

variable {n : ℕ} {G : Type u} [Group G]

/-- Canonical projection $\Pi_n(G) \to [\Pi_n(G)]$ sending an $n$-slice to its $G$-orbit. -/
@[expose] def SliceOrbit.mk (S : Slice n G) : SliceOrbit n G :=
  Quotient.mk (MulAction.orbitRel G (Slice n G)) S

lemma SliceOrbit.ind {motive : SliceOrbit n G → Prop}
    (h : ∀ S : Slice n G, motive (SliceOrbit.mk S)) (o : SliceOrbit n G) : motive o :=
  Quotient.ind h o

@[simp] lemma SliceOrbit.mk_eq_mk_iff {S T : Slice n G} :
    SliceOrbit.mk S = SliceOrbit.mk T ↔ IsConjSlice S T := by
  change Quotient.mk (MulAction.orbitRel G (Slice n G)) S =
    Quotient.mk (MulAction.orbitRel G (Slice n G)) T ↔ IsConjSlice S T
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff, isConjSlice_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩

@[simp]
lemma SliceOrbit.mk_smul (g : G) (S : Slice n G) : SliceOrbit.mk (g • S) = SliceOrbit.mk S :=
  SliceOrbit.mk_eq_mk_iff.mpr ⟨g⁻¹, inv_smul_smul g S⟩

/-- Subconjugacy preorder on $[\Pi_n(G)]$. -/
instance instPreorderSliceOrbit : Preorder (SliceOrbit n G) where
  le := Quotient.lift₂ IsSubconjSlice fun S₁ T₁ S₂ T₂ h₁ h₂ ↦ propext <| by
    have hc₁ : IsConjSlice S₁ S₂ := SliceOrbit.mk_eq_mk_iff.mp (Quotient.sound h₁)
    have hc₂ : IsConjSlice T₁ T₂ := SliceOrbit.mk_eq_mk_iff.mp (Quotient.sound h₂)
    exact ⟨fun h ↦ isSubconjSlice_trans (isConjSlice_symm hc₁).isSubconjSlice
        (isSubconjSlice_trans h hc₂.isSubconjSlice),
      fun h ↦ isSubconjSlice_trans hc₁.isSubconjSlice
        (isSubconjSlice_trans h (isConjSlice_symm hc₂).isSubconjSlice)⟩
  le_refl a := by induction a using SliceOrbit.ind with | _ S => exact isSubconjSlice_refl S
  le_trans a b c := by
    induction a using SliceOrbit.ind with | _ _ =>
    induction b using SliceOrbit.ind with | _ _ =>
    induction c using SliceOrbit.ind with | _ _ => exact isSubconjSlice_trans

@[simp] lemma SliceOrbit.mk_le_mk_iff {T S : Slice n G} :
    SliceOrbit.mk T ≤ SliceOrbit.mk S ↔ IsSubconjSlice T S := Iff.rfl

/-- For a finite group $G$, subconjugacy endows $[\Pi_n(G)]$ with a `PartialOrder`. -/
instance instPartialOrderSliceOrbit [Finite G] : PartialOrder (SliceOrbit n G) where
  le_antisymm a b := by
    induction a using SliceOrbit.ind with | _ _ =>
    induction b using SliceOrbit.ind with | _ _ =>
    intro h₁ h₂
    exact SliceOrbit.mk_eq_mk_iff.mpr (isSubconjSlice_and_symm_iff_isConjSlice.mp
      ⟨SliceOrbit.mk_le_mk_iff.mp h₁, SliceOrbit.mk_le_mk_iff.mp h₂⟩)

/-- When $G$ is finite, $[\Pi_n(G)]$ is finite. -/
instance instFiniteSliceOrbit [Finite G] : Finite (SliceOrbit n G) :=
  Finite.of_surjective SliceOrbit.mk fun o ↦ by
    induction o using SliceOrbit.ind with | _ S => exact ⟨S, rfl⟩

/-- Locally finite order structure on $[\Pi_n(G)]$ when $G$ is finite. -/
noncomputable instance instLocallyFiniteOrderSliceOrbit [Finite G] :
    LocallyFiniteOrder (SliceOrbit n G) :=
  LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _

/-- Coordinatewise intersection $\bar{\mathcal{S}} \cap \bar{\mathcal{T}}$ of two $n$-slices. -/
def infSlice (S T : Slice n G) : Slice n G where
  toFun i := S i ⊓ T i
  monotone' _ _ h := inf_le_inf (S.monotone h) (T.monotone h)

@[simp] lemma infSlice_apply (S T : Slice n G) (i : Fin (n + 1)) : infSlice S T i = S i ⊓ T i := by
  rfl

/-- Product $P \bar{\mathcal{S}} = (P S_0, \dots, P S_n)$ of a subgroup
$P \le N_G(\bar{\mathcal{S}})$ with an $n$-slice $\bar{\mathcal{S}}$. -/
def mulSubgroupSlice {P : Subgroup G} {S : Slice n G} (_hP : P ≤ sliceNormalizer S) :
    Slice n G where
  toFun i := P ⊔ S i
  monotone' _ _ h := sup_le_sup_left (S.monotone h) P

@[simp] lemma mulSubgroupSlice_apply {P : Subgroup G} {S : Slice n G} (hP : P ≤ sliceNormalizer S)
    (i : Fin (n + 1)) : mulSubgroupSlice hP i = P ⊔ S i := by rfl

/-- Because $P \le N_G(\bar{\mathcal{S}})$ normalizes each $S_i$, the underlying set of
`(mulSubgroupSlice hP) i` is the pointwise product $P \cdot S_i$. -/
theorem coe_mulSubgroupSlice_apply {P : Subgroup G} {S : Slice n G} (hP : P ≤ sliceNormalizer S)
    (i : Fin (n + 1)) :
    ((mulSubgroupSlice hP i : Subgroup G) : Set G) = (P : Set G) * (S i : Set G) := by
  have hPi : P ≤ Subgroup.normalizer (S i : Set G) := fun p hp ↦
    (mem_sliceNormalizer_iff.mp (hP hp)) i
  let PS : Subgroup G :=
    { carrier := (P : Set G) * (S i : Set G)
      one_mem' := ⟨1, P.one_mem, 1, (S i).one_mem, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨p₁, hp₁, s₁, hs₁, rfl⟩ ⟨p₂, hp₂, s₂, hs₂, rfl⟩
        refine ⟨p₁ * p₂, P.mul_mem hp₁ hp₂, (p₂⁻¹ * s₁ * p₂) * s₂, (S i).mul_mem ?_ hs₂, by group⟩
        have hp₂' : p₂⁻¹ ∈ Subgroup.normalizer (S i : Set G) :=
          (Subgroup.normalizer (S i : Set G)).inv_mem (hPi hp₂)
        simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp hp₂' s₁).mp hs₁
      inv_mem' := by
        rintro _ ⟨p, hp, s, hs, rfl⟩
        refine ⟨p⁻¹, P.inv_mem hp, p * s⁻¹ * p⁻¹, ?_, by group⟩
        exact (Subgroup.mem_normalizer_iff.mp (hPi hp) s⁻¹).mp ((S i).inv_mem hs) }
  rw [mulSubgroupSlice_apply]
  change ((P ⊔ S i : Subgroup G) : Set G) = (PS : Set G)
  congr 1
  refine le_antisymm (sup_le (fun p hp ↦ ⟨p, hp, 1, (S i).one_mem, mul_one p⟩)
    (fun s hs ↦ ⟨1, P.one_mem, s, hs, one_mul s⟩)) fun _ ⟨p, hp, s, hs, hps⟩ ↦
      hps ▸ (P ⊔ S i).mul_mem (Subgroup.mem_sup_left hp) (Subgroup.mem_sup_right hs)

/-- The $j$-th face map $d_j : \Pi_{n+1}(G) \to \Pi_n(G)$ on slices, omitting $S_j$. -/
def sliceFace (j : Fin (n + 2)) (S : Slice (n + 1) G) : Slice n G :=
  S.comp (Fin.succAboveOrderEmb j).toOrderHom

@[simp] lemma sliceFace_apply (j : Fin (n + 2)) (S : Slice (n + 1) G) (k : Fin (n + 1)) :
    sliceFace j S k = S (j.succAbove k) := by rfl

/-- The $i$-th degeneracy map $s_i : \Pi_n(G) \to \Pi_{n+1}(G)$ on slices, repeating $S_i$. -/
def sliceDegeneracy (i : Fin (n + 1)) (S : Slice n G) : Slice (n + 1) G :=
  S.comp i.predAboveOrderHom

@[simp] lemma sliceDegeneracy_apply (i : Fin (n + 1)) (S : Slice n G) (k : Fin (n + 2)) :
    sliceDegeneracy i S k = S (i.predAbove k) := by rfl

/-- Morphism-existence preorder $X \preceq Y \iff \mathrm{Hom}_{\mathcal{C}_n^G}(X, Y) \neq
\emptyset$ on objects of $\mathcal{C}_n^G$. -/
def simplexPreorder (X Y : SimplicialGSet n G) : Prop := Nonempty (X ⟶ Y)

@[simp] lemma simplexPreorder_iff {X Y : SimplicialGSet n G} :
    simplexPreorder X Y ↔ Nonempty (X ⟶ Y) := by rfl

lemma simplexPreorder_refl (X : SimplicialGSet n G) : simplexPreorder X X := ⟨𝟙 X⟩

lemma simplexPreorder_trans {X Y Z : SimplicialGSet n G} (h₁ : simplexPreorder X Y)
    (h₂ : simplexPreorder Y Z) : simplexPreorder X Z := ⟨h₁.some ≫ h₂.some⟩

/-- Mutual morphism-existence equivalence $X \preceq Y \land Y \preceq X$ on objects of
$\mathcal{C}_n^G$. -/
def simplexHomEquiv (X Y : SimplicialGSet n G) : Prop := simplexPreorder X Y ∧ simplexPreorder Y X

@[simp] lemma simplexHomEquiv_iff {X Y : SimplicialGSet n G} :
    simplexHomEquiv X Y ↔ simplexPreorder X Y ∧ simplexPreorder Y X := by rfl

lemma simplexHomEquiv_refl (X : SimplicialGSet n G) : simplexHomEquiv X X :=
  ⟨simplexPreorder_refl X, simplexPreorder_refl X⟩

lemma simplexHomEquiv_symm {X Y : SimplicialGSet n G} (h : simplexHomEquiv X Y) :
    simplexHomEquiv Y X := ⟨h.2, h.1⟩

lemma simplexHomEquiv_trans {X Y Z : SimplicialGSet n G} (h₁ : simplexHomEquiv X Y)
    (h₂ : simplexHomEquiv Y Z) : simplexHomEquiv X Z :=
  ⟨simplexPreorder_trans h₁.1 h₂.1, simplexPreorder_trans h₂.2 h₁.2⟩

end SliceOrbits

/-! ### Indecomposable quotient simplices, marks, nested invariant sets, and mark properties -/

section InvariantSets

variable {n : ℕ} {G : Type u} [Group G]

/-- Auxiliary downward-recursive invariant subsets
$\mathrm{invSetAux}_{\bar{\mathcal{S}}}(X, j) \subseteq X_j$ from level $n$ down to $0$. -/
def invSetAux (S : Slice n G) (X : SimplicialGSet n G) : ∀ j : Fin (n + 1), Set (X.obj j).V :=
  Fin.reverseInduction
    (MulAction.fixedPoints (S (Fin.last n)) (X.obj (Fin.last n)).V)
    (fun i A ↦ ((stepMap X i).hom ⁻¹' A) ∩
      MulAction.fixedPoints (S i.castSucc) (X.obj i.castSucc).V)

@[simp] lemma invSetAux_last (S : Slice n G) (X : SimplicialGSet n G) :
    invSetAux S X (Fin.last n) =
      MulAction.fixedPoints (S (Fin.last n)) (X.obj (Fin.last n)).V := by
  exact Fin.reverseInduction_last

@[simp] lemma invSetAux_castSucc (S : Slice n G) (X : SimplicialGSet n G) (i : Fin n) :
    invSetAux S X i.castSucc =
      ((stepMap X i).hom ⁻¹' invSetAux S X i.succ) ∩
        MulAction.fixedPoints (S i.castSucc) (X.obj i.castSucc).V := by
  exact Fin.reverseInduction_castSucc i

private lemma mem_invSetAux_iff (S : Slice n G) (X : SimplicialGSet n G) (j : Fin (n + 1))
    (x : (X.obj j).V) :
    x ∈ invSetAux S X j ↔
      ∀ (k : Fin (n + 1)) (hjk : j ≤ k),
        (X.map (homOfLE hjk)).hom x ∈ MulAction.fixedPoints (S k) (X.obj k).V := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [invSetAux_last]
    refine ⟨fun hx k hjk ↦ ?_, fun h ↦ ?_⟩
    · obtain rfl : k = Fin.last n := le_antisymm (Fin.le_last k) hjk
      have hid : homOfLE hjk = 𝟙 (Fin.last n) := rfl
      rw [hid, CategoryTheory.Functor.map_id]; exact hx
    · have hid : homOfLE (le_rfl : Fin.last n ≤ Fin.last n) = 𝟙 (Fin.last n) := rfl
      have hlast := h (Fin.last n) le_rfl
      rw [hid, CategoryTheory.Functor.map_id] at hlast; exact hlast
  | cast i ih =>
    rw [invSetAux_castSucc, Set.mem_inter_iff, Set.mem_preimage, ih]
    refine ⟨fun ⟨hsucc, h0⟩ k hik ↦ ?_, fun h ↦ ⟨fun k hsk ↦ ?_, ?_⟩⟩
    · rcases eq_or_lt_of_le hik with rfl | hlt
      · have hid : homOfLE hik = 𝟙 i.castSucc := rfl
        rw [hid, CategoryTheory.Functor.map_id]; exact h0
      · have hsk : i.succ ≤ k := hlt
        have hcomp : homOfLE hik = homOfLE i.castSucc_le_succ ≫ homOfLE hsk := rfl
        rw [hcomp, CategoryTheory.Functor.map_comp, ← stepMap_def]; exact hsucc k hsk
    · have hcomp : homOfLE (i.castSucc_le_succ.trans hsk) =
          homOfLE i.castSucc_le_succ ≫ homOfLE hsk := rfl
      have hk := h k (i.castSucc_le_succ.trans hsk)
      rw [hcomp, CategoryTheory.Functor.map_comp, ← stepMap_def] at hk; exact hk
    · have hid : homOfLE (le_rfl : i.castSucc ≤ i.castSucc) = 𝟙 i.castSucc := rfl
      have h0 := h i.castSucc le_rfl
      rw [hid, CategoryTheory.Functor.map_id] at h0; exact h0

/-- Nested invariant subset $\mathrm{Inv}_{\bar{\mathcal{S}}}(X) = f_1^{-1}(\dots f_n^{-1}
(X_n^{S_n})^{S_{n-1}}\dots)^{S_0} \subseteq X_0$ of an $(n, G)$-simplex $X$. -/
def invSet (S : Slice n G) (X : SimplicialGSet n G) : Set (X.obj 0).V := invSetAux S X 0

lemma invSet_def (S : Slice n G) (X : SimplicialGSet n G) : invSet S X = invSetAux S X 0 := by rfl

/-- An element $x_0 \in X_0$ belongs to $\mathrm{Inv}_{\bar{\mathcal{S}}}(X)$ if and only if its
image in $X_i$ is fixed by $S_i$ for every $0 \le i \le n$. -/
@[simp] theorem mem_invSet_iff {S : Slice n G} {X : SimplicialGSet n G} {x₀ : (X.obj 0).V} :
    x₀ ∈ invSet S X ↔ ∀ i : Fin (n + 1),
      (X.map (homOfLE (Fin.zero_le i))).hom x₀ ∈ MulAction.fixedPoints (S i) (X.obj i).V := by
  rw [invSet_def, mem_invSetAux_iff]; exact ⟨fun h i ↦ h i (Fin.zero_le i), fun h i _ ↦ h i⟩

private lemma smul_mem_invSet_iff (g : G) (S : Slice n G) (X : SimplicialGSet n G)
    (x₀ : (X.obj 0).V) : g • x₀ ∈ invSet (g • S) X ↔ x₀ ∈ invSet S X := by
  rw [mem_invSet_iff, mem_invSet_iff]
  refine forall_congr' fun i ↦ ⟨fun h ⟨s, hs⟩ ↦ ?_, fun h ⟨s, hs⟩ ↦ ?_⟩
  · have hmem : MulAut.conj g s ∈ (g • S) i := by
      simpa [MulAut.smul_def] using Subgroup.smul_mem_pointwise_smul s (MulAut.conj g) (S i) hs
    have hfix := h ⟨MulAut.conj g s, hmem⟩
    change (g * s * g⁻¹) • (X.map (homOfLE (Fin.zero_le i))).hom (g • x₀) =
      (X.map (homOfLE (Fin.zero_le i))).hom (g • x₀) at hfix
    rw [action_hom_smul] at hfix
    exact MulAction.injective g (by simpa [mul_smul] using hfix)
  · rw [smul_slice_apply, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      MulAut.conj_inv_apply] at hs
    have hfix := h ⟨g⁻¹ * s * g, hs⟩
    change (g⁻¹ * s * g) • (X.map (homOfLE (Fin.zero_le i))).hom x₀ =
      (X.map (homOfLE (Fin.zero_le i))).hom x₀ at hfix
    change s • (X.map (homOfLE (Fin.zero_le i))).hom (g • x₀) =
      (X.map (homOfLE (Fin.zero_le i))).hom (g • x₀)
    rw [action_hom_smul]
    calc
      s • (g • (X.map (homOfLE (Fin.zero_le i))).hom x₀)
          = g • ((g⁻¹ * s * g) • (X.map (homOfLE (Fin.zero_le i))).hom x₀) := by simp [mul_smul]
      _ = g • (X.map (homOfLE (Fin.zero_le i))).hom x₀ := by rw [hfix]

private lemma mk_mem_fixedPoints_quotient_iff {H K : Subgroup G} {g : G} :
    (g : G ⧸ K) ∈ MulAction.fixedPoints H (G ⧸ K) ↔ MulAut.conj g⁻¹ • H ≤ K := by
  refine ⟨fun h x hx ↦ ?_, fun h ⟨y, hy⟩ ↦ ?_⟩
  · rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, MulAut.smul_def,
      MulAut.conj_apply] at hx
    have hyfix := h ⟨(g * x * g⁻¹)⁻¹, H.inv_mem hx⟩
    change (((g * x * g⁻¹)⁻¹ * g : G) : G ⧸ K) = (g : G ⧸ K) at hyfix
    rw [QuotientGroup.eq] at hyfix
    have hsimp : ((g * x * g⁻¹)⁻¹ * g)⁻¹ * g = x := by group
    rwa [hsimp] at hyfix
  · change ((y * g : G) : G ⧸ K) = (g : G ⧸ K)
    rw [QuotientGroup.eq]
    simpa [MulAut.conj_inv_apply, mul_assoc] using
      h (Subgroup.smul_mem_pointwise_smul y⁻¹ (MulAut.conj g⁻¹) H (H.inv_mem hy))

end InvariantSets

section Marks

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

/-- The indecomposable $(n, G)$-simplex $(G/\bar{\mathcal{S}})_n = (G/S_0 \to G/S_1 \to \dots \to
G/S_n)$ associated to an $n$-slice $\bar{\mathcal{S}}$ of a finite group $G$. -/
@[expose] def quotientSimplex (S : Slice n G) : SimplicialGSet n G where
  obj i :=
    { V := FintypeCat.of (G ⧸ S i)
      ρ := (Action.FintypeCat.ofMulAction G (FintypeCat.of (G ⧸ S i))).ρ }
  map f :=
    { hom := FintypeCat.homMk <| Quotient.lift (fun g : G ↦ (g : G ⧸ S _)) fun _ _ hab ↦
        Quotient.sound <| (QuotientGroup.leftRel_apply).mpr <|
          S.monotone (leOfHom f) ((QuotientGroup.leftRel_apply).mp hab)
      comm := fun _ ↦ FintypeCat.hom_ext _ _ fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  map_id _ := Action.hom_ext _ _ (FintypeCat.hom_ext _ _ fun q ↦ Quotient.inductionOn q fun _ ↦ rfl)
  map_comp _ _ :=
    Action.hom_ext _ _ (FintypeCat.hom_ext _ _ fun q ↦ Quotient.inductionOn q fun _ ↦ rfl)

lemma quotientSimplex_obj_V (S : Slice n G) (i : Fin (n + 1)) :
    ((quotientSimplex S).obj i).V = FintypeCat.of (G ⧸ S i) := rfl

@[simp] lemma quotientSimplex_map_hom_mk (S : Slice n G) {i j : Fin (n + 1)} (f : i ⟶ j) (g : G) :
    ((quotientSimplex S).map f).hom (g : G ⧸ S i) = (g : G ⧸ S j) := rfl

private def isoEmptySimplexOfLevelwiseEmpty (X : SimplicialGSet n G)
    (hX : ∀ i : Fin (n + 1), IsEmpty ((X.obj i).V)) : X ≅ emptySimplex n G where
  hom :=
    { app := fun i ↦
        { hom := FintypeCat.homMk (hX i).elim
          comm := fun _ ↦ FintypeCat.hom_ext _ _ fun x ↦ (hX i).elim x }
      naturality := fun i _ _ ↦ action_hom_ext fun x ↦ (hX i).elim x }
  inv := (isInitialEmptySimplex n G).to X
  hom_inv_id := natTrans_ext_val fun i x ↦ (hX i).elim x
  inv_hom_id := (isInitialEmptySimplex n G).hom_ext _ _

/-- Every quotient simplex $(G/\bar{\mathcal{S}})_n$ is indecomposable under binary coproducts:
if $(G/\bar{\mathcal{S}})_n \cong Y \sqcup Z$, then $Y \cong \emptyset_n$ or
$Z \cong \emptyset_n$. -/
theorem indecomposable_quotientSimplex (S : Slice n G) {Y Z : SimplicialGSet n G}
    (h : Nonempty (quotientSimplex S ≅ coprodSimplex Y Z)) :
    Nonempty (Y ≅ emptySimplex n G) ∨ Nonempty (Z ≅ emptySimplex n G) := by
  rcases h with ⟨e⟩
  let topIdx : Fin (n + 1) := Fin.last n
  let q₀ : ((quotientSimplex S).obj topIdx).V := ((1 : G) : G ⧸ S topIdx)
  rcases hq₀ : (e.hom.app topIdx).hom q₀ with y₀ | z₀
  · right
    have hZtop : IsEmpty ((Z.obj topIdx).V) := ⟨fun z ↦ by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective ((e.inv.app topIdx).hom (Sum.inr z))
      have hlhs : (e.hom.app topIdx).hom (g • q₀) = Sum.inl (g • y₀) := by
        rw [action_hom_smul (e.hom.app topIdx) g q₀, hq₀]; rfl
      have hsmul : g • q₀ = ((g : G ⧸ S topIdx) : ((quotientSimplex S).obj topIdx).V) := by
        change ((g * 1 : G) : G ⧸ S topIdx) = (g : G ⧸ S topIdx); rw [mul_one]
      rw [hsmul, hg] at hlhs
      have hrhs : (e.hom.app topIdx).hom ((e.inv.app topIdx).hom (Sum.inr z)) = Sum.inr z :=
        ConcreteCategory.congr_hom (congrArg Action.Hom.hom (e.inv_hom_id_app topIdx)) (Sum.inr z)
      rw [hrhs] at hlhs; nomatch hlhs⟩
    exact ⟨isoEmptySimplexOfLevelwiseEmpty Z fun i ↦
      ⟨fun z ↦ hZtop.false ((Z.map (homOfLE (Fin.le_last i))).hom z)⟩⟩
  · left
    have hYtop : IsEmpty ((Y.obj topIdx).V) := ⟨fun y ↦ by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective ((e.inv.app topIdx).hom (Sum.inl y))
      have hlhs : (e.hom.app topIdx).hom (g • q₀) = Sum.inr (g • z₀) := by
        rw [action_hom_smul (e.hom.app topIdx) g q₀, hq₀]; rfl
      have hsmul : g • q₀ = ((g : G ⧸ S topIdx) : ((quotientSimplex S).obj topIdx).V) := by
        change ((g * 1 : G) : G ⧸ S topIdx) = (g : G ⧸ S topIdx); rw [mul_one]
      rw [hsmul, hg] at hlhs
      have hrhs : (e.hom.app topIdx).hom ((e.inv.app topIdx).hom (Sum.inl y)) = Sum.inl y :=
        ConcreteCategory.congr_hom (congrArg Action.Hom.hom (e.inv_hom_id_app topIdx)) (Sum.inl y)
      rw [hrhs] at hlhs; nomatch hlhs⟩
    exact ⟨isoEmptySimplexOfLevelwiseEmpty Y fun i ↦
      ⟨fun y ↦ hYtop.false ((Y.map (homOfLE (Fin.le_last i))).hom y)⟩⟩

/-- The simplicial mark $\phi_{\bar{\mathcal{S}}}(X) = |\mathrm{Hom}_{\mathcal{C}_n^G}
((G/\bar{\mathcal{S}})_n, X)|$ of an $(n, G)$-simplex $X$ at an $n$-slice $\bar{\mathcal{S}}$. -/
noncomputable def simplexMark (S : Slice n G) (X : SimplicialGSet n G) : ℕ :=
  Nat.card (quotientSimplex S ⟶ X)

lemma simplexMark_def (S : Slice n G) (X : SimplicialGSet n G) :
    simplexMark S X = Nat.card (quotientSimplex S ⟶ X) := by rfl

/-- Canonical bijection $\mathrm{Hom}_{\mathcal{C}_n^G}((G/\bar{\mathcal{S}})_n, X) \simeq
\mathrm{Inv}_{\bar{\mathcal{S}}}(X)$ given by evaluating at $1 \cdot S_0 \in G/S_0$. -/
def homQuotientSimplexEquivInvSet (S : Slice n G) (X : SimplicialGSet n G) :
    (quotientSimplex S ⟶ X) ≃ invSet S X where
  toFun φ :=
    ⟨(φ.app 0).hom ((1 : G) : G ⧸ S 0), by
      rw [mem_invSet_iff]; intro i s
      let q₁ : ((quotientSimplex S).obj i).V := ((1 : G) : G ⧸ S i)
      have hnat := ConcreteCategory.congr_hom
        (congrArg Action.Hom.hom (φ.naturality (homOfLE (Fin.zero_le i)))) ((1 : G) : G ⧸ S 0)
      change (φ.app i).hom q₁ =
        (X.map (homOfLE (Fin.zero_le i))).hom ((φ.app 0).hom ((1 : G) : G ⧸ S 0)) at hnat
      have hcoset : (s : G) • q₁ = q₁ := by
        change ((s.1 * 1 : G) : G ⧸ S i) = ((1 : G) : G ⧸ S i); rw [QuotientGroup.eq]; simp
      change (s : G) • (X.map (homOfLE (Fin.zero_le i))).hom ((φ.app 0).hom ((1 : G) : G ⧸ S 0)) = _
      rw [← hnat, ← action_hom_smul (φ.app i) (s : G) q₁, hcoset]⟩
  invFun x :=
    { app := fun i ↦
        { hom := FintypeCat.homMk <| Quotient.lift
            (fun g : G ↦ g • (X.map (homOfLE (Fin.zero_le i))).hom x.1)
            (fun a b hab ↦ by
              have hfix := (mem_invSet_iff.mp x.2) i ⟨a⁻¹ * b, (QuotientGroup.leftRel_apply).mp hab⟩
              change (a⁻¹ * b) • (X.map (homOfLE (Fin.zero_le i))).hom x.1 = _ at hfix
              calc
                a • (X.map (homOfLE (Fin.zero_le i))).hom x.1
                    = a • ((a⁻¹ * b) • (X.map (homOfLE (Fin.zero_le i))).hom x.1) := by rw [hfix]
                _ = b • (X.map (homOfLE (Fin.zero_le i))).hom x.1 := by simp [← mul_smul])
          comm := fun g ↦ FintypeCat.hom_ext _ _ fun q ↦ Quotient.inductionOn q fun a ↦
            mul_smul g a ((X.map (homOfLE (Fin.zero_le i))).hom x.1) }
      naturality := fun i j f ↦ action_hom_ext fun q ↦ Quotient.inductionOn q fun g ↦ by
        change g • (X.map (homOfLE (Fin.zero_le j))).hom x.1 =
          (X.map f).hom (g • (X.map (homOfLE (Fin.zero_le i))).hom x.1)
        rw [action_hom_smul]
        have hcomp : homOfLE (Fin.zero_le i) ≫ f = homOfLE (Fin.zero_le j) := Subsingleton.elim _ _
        rw [← hcomp, CategoryTheory.Functor.map_comp]; rfl }
  left_inv φ := natTrans_ext_val fun i q ↦ Quotient.inductionOn q fun g ↦ by
    let q₁ : ((quotientSimplex S).obj i).V := ((1 : G) : G ⧸ S i)
    change g • (X.map (homOfLE (Fin.zero_le i))).hom ((φ.app 0).hom ((1 : G) : G ⧸ S 0)) =
      (φ.app i).hom (g : G ⧸ S i)
    have hnat := ConcreteCategory.congr_hom
      (congrArg Action.Hom.hom (φ.naturality (homOfLE (Fin.zero_le i)))) ((1 : G) : G ⧸ S 0)
    change (φ.app i).hom q₁ =
      (X.map (homOfLE (Fin.zero_le i))).hom ((φ.app 0).hom ((1 : G) : G ⧸ S 0)) at hnat
    rw [← hnat, ← action_hom_smul (φ.app i) g q₁]
    change (φ.app i).hom ((g * 1 : G) : G ⧸ S i) = _; rw [mul_one]
  right_inv x := Subtype.ext <| by
    change (1 : G) • (X.map (homOfLE (Fin.zero_le 0))).hom x.1 = x.1
    have hid : homOfLE (Fin.zero_le (0 : Fin (n + 1))) = 𝟙 0 := rfl
    rw [one_smul, hid, CategoryTheory.Functor.map_id]; rfl

@[simp] lemma coe_homQuotientSimplexEquivInvSet_apply (S : Slice n G) (X : SimplicialGSet n G)
    (φ : quotientSimplex S ⟶ X) :
    ((homQuotientSimplexEquivInvSet S X φ : invSet S X) : (X.obj 0).V) =
      (φ.app 0).hom ((1 : G) : G ⧸ S 0) := by rfl

@[simp] lemma homQuotientSimplexEquivInvSet_symm_app_mk (S : Slice n G) (X : SimplicialGSet n G)
    (x : invSet S X) (i : Fin (n + 1)) (g : G) :
    (((homQuotientSimplexEquivInvSet S X).symm x).app i).hom (g : G ⧸ S i) =
      g • (X.map (homOfLE (Fin.zero_le i))).hom x.1 := by rfl

/-- The simplicial mark $\phi_{\bar{\mathcal{S}}}(X)$ equals the cardinality of
$\mathrm{Inv}_{\bar{\mathcal{S}}}(X)$. -/
theorem simplexMark_eq_card_invSet (S : Slice n G) (X : SimplicialGSet n G) :
    simplexMark S X = Nat.card (invSet S X) := Nat.card_congr (homQuotientSimplexEquivInvSet S X)

@[simp]
theorem simplexMark_emptySimplex (S : Slice n G) : simplexMark S (emptySimplex n G) = 0 := by
  rw [simplexMark_eq_card_invSet]
  have : IsEmpty (invSet S (emptySimplex n G)) := ⟨fun x ↦ PEmpty.elim x.1⟩
  exact Nat.card_of_isEmpty

@[simp]
theorem simplexMark_unitSimplex (S : Slice n G) : simplexMark S (unitSimplex n G) = 1 := by
  rw [simplexMark_def]
  have : Nonempty (quotientSimplex S ⟶ unitSimplex n G) := ⟨(isTerminalUnitSimplex n G).from _⟩
  have : Subsingleton (quotientSimplex S ⟶ unitSimplex n G) :=
    ⟨fun f g ↦ (isTerminalUnitSimplex n G).hom_ext f g⟩
  exact Nat.card_unique

lemma mk_mem_invSet_quotientSimplex_iff {S T : Slice n G} {g : G} :
    ((g : G ⧸ T 0) : ((quotientSimplex T).obj 0).V) ∈ invSet S (quotientSimplex T) ↔
      conjRight S g ≤ T :=
  (mem_invSet_iff (S := S) (X := quotientSimplex T)
    (x₀ := ((g : G ⧸ T 0) : ((quotientSimplex T).obj 0).V))).trans <|
      forall_congr' fun _ ↦ mk_mem_fixedPoints_quotient_iff

/-- Characterization of $\mathrm{Inv}_{\bar{\mathcal{S}}}((G/\bar{\mathcal{T}})_n)$ via universal
quantification over all representatives of the coset. -/
theorem mem_invSet_quotientSimplex_iff_forall {S T : Slice n G} {q : G ⧸ T 0} :
    (q : ((quotientSimplex T).obj 0).V) ∈ invSet S (quotientSimplex T) ↔
      ∀ g : G, (g : G ⧸ T 0) = q → S ≤ g • T := by
  induction q using Quotient.inductionOn with | h g₀ =>
  refine (mk_mem_invSet_quotientSimplex_iff (S := S) (T := T) (g := g₀)).trans ?_
  rw [conjRight_le_iff]
  refine ⟨fun h g hg ↦ ?_, fun h ↦ h g₀ rfl⟩
  have hrel : g₀⁻¹ * g ∈ T 0 := QuotientGroup.eq.mp hg.symm
  have heq : g • T = g₀ • T := by
    calc
      g • T = (g₀ * (g₀⁻¹ * g)) • T := by simp
      _ = g₀ • ((g₀⁻¹ * g) • T) := mul_smul _ _ _
      _ = g₀ • T := by rw [smul_slice_eq_self_of_mem_bot hrel]
  rwa [heq]

/-- Formula $\phi_{\bar{\mathcal{S}}}((G/\bar{\mathcal{T}})_n) = |\{q \in G/T_0 \mid \exists g,
g T_0 = q \land \bar{\mathcal{S}}^g \le \bar{\mathcal{T}}\}|$ for marks on quotient simplices. -/
theorem simplexMark_quotientSimplex (S T : Slice n G) :
    simplexMark S (quotientSimplex T) =
      Nat.card { q : G ⧸ T 0 // ∃ g : G, (g : G ⧸ T 0) = q ∧ conjRight S g ≤ T } := by
  rw [simplexMark_eq_card_invSet]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ ?_)
  induction q using Quotient.inductionOn with | h g₀ =>
  refine (mk_mem_invSet_quotientSimplex_iff (S := S) (T := T) (g := g₀)).trans ?_
  refine ⟨fun h ↦ ⟨g₀, rfl, h⟩, fun ⟨g, hg, h⟩ ↦ ?_⟩
  rw [conjRight_le_iff] at h ⊢
  have hrel : g⁻¹ * g₀ ∈ T 0 := QuotientGroup.eq.mp hg
  calc
    S ≤ g • T := h
    _ = g • ((g⁻¹ * g₀) • T) := by rw [smul_slice_eq_self_of_mem_bot hrel]
    _ = g₀ • T := by simp [← mul_smul]

/-- Equivalent universal-representative form of `simplexMark_quotientSimplex`. -/
theorem simplexMark_quotientSimplex_eq_card_forall (S T : Slice n G) :
    simplexMark S (quotientSimplex T) =
      Nat.card { q : G ⧸ T 0 // ∀ g : G, (g : G ⧸ T 0) = q → S ≤ g • T } := by
  rw [simplexMark_eq_card_invSet]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_invSet_quotientSimplex_iff_forall)

/-- Existence of a morphism $(G/\bar{\mathcal{S}})_n \to (G/\bar{\mathcal{T}})_n$ is equivalent to
subconjugacy $\bar{\mathcal{S}} \preceq_G \bar{\mathcal{T}}$. -/
theorem nonempty_hom_quotientSimplex_iff {S T : Slice n G} :
    Nonempty (quotientSimplex S ⟶ quotientSimplex T) ↔ IsSubconjSlice S T := by
  rw [(homQuotientSimplexEquivInvSet S (quotientSimplex T)).nonempty_congr, Set.nonempty_coe_sort]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g⁻¹, by simpa [conjRight] using mk_mem_invSet_quotientSimplex_iff.mp hq⟩
  · refine ⟨((g⁻¹ : G) : G ⧸ T 0), mk_mem_invSet_quotientSimplex_iff.mpr ?_⟩
    simpa [conjRight] using hg

/-- Isomorphic $(n, G)$-simplices have equal marks at every $n$-slice $\bar{\mathcal{S}}$. -/
theorem simplexMark_of_iso (S : Slice n G) {X Y : SimplicialGSet n G} (e : X ≅ Y) :
    simplexMark S X = simplexMark S Y :=
  Nat.card_congr (Iso.homCongr (Iso.refl (quotientSimplex S)) e)

/-- If $p$ is a prime and $P \le N_G(\bar{\mathcal{S}})$ is a $p$-subgroup, then
$\phi_{\bar{\mathcal{S}}}(X) \equiv \phi_{P \bar{\mathcal{S}}}(X) \pmod{p}$ for every
$(n, G)$-simplex $X$. -/
theorem simplexMark_modEq_mulSubgroupSlice {p : ℕ} (hp : p.Prime) {P : Subgroup G}
    (hP : IsPGroup p P) {S : Slice n G} (hPN : P ≤ sliceNormalizer S) (X : SimplicialGSet n G) :
    simplexMark S X ≡ simplexMark (mulSubgroupSlice hPN) X [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  let actP : MulAction P (invSet S X) :=
    { smul := fun y x ↦ ⟨(y : G) • x.1, by
        have hstab : (y : G) • S = S :=
          MulAction.mem_stabilizer_iff.mp (by rw [← sliceNormalizer_def]; exact hPN y.2)
        have hm := (smul_mem_invSet_iff (y : G) S X x.1).mpr x.2
        rwa [hstab] at hm⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
      mul_smul := fun y₁ y₂ x ↦ Subtype.ext (mul_smul (y₁ : G) (y₂ : G) x.1) }
  let e : @MulAction.fixedPoints P (invSet S X) _ actP ≃ invSet (mulSubgroupSlice hPN) X :=
    { toFun := fun z ↦ ⟨z.1.1, by
        rw [mem_invSet_iff]
        intro i ⟨g, hg⟩
        have hstab :
            P ⊔ S i ≤ MulAction.stabilizer G ((X.map (homOfLE (Fin.zero_le i))).hom z.1.1) :=
          sup_le
            (fun u hu ↦ by
              rw [MulAction.mem_stabilizer_iff, ← action_hom_smul]
              have hu0 : @SMul.smul P _ actP.toSMul ⟨u, hu⟩ z.1 = z.1 := z.2 ⟨u, hu⟩
              exact congrArg ((X.map (homOfLE (Fin.zero_le i))).hom ∘ Subtype.val) hu0)
            (fun s hs ↦ (mem_invSet_iff.mp z.1.2) i ⟨s, hs⟩)
        exact hstab hg⟩
      invFun := fun x ↦
        ⟨⟨x.1, mem_invSet_iff.mpr fun i ⟨s, hs⟩ ↦
            (mem_invSet_iff.mp x.2) i ⟨s, Subgroup.mem_sup_right hs⟩⟩,
          fun ⟨u, hu⟩ ↦ Subtype.ext <| by
            have h0 := (mem_invSet_iff.mp x.2) 0 ⟨u, Subgroup.mem_sup_left hu⟩
            change u • (X.map (homOfLE (Fin.zero_le 0))).hom x.1 =
              (X.map (homOfLE (Fin.zero_le 0))).hom x.1 at h0
            have hid : homOfLE (Fin.zero_le (0 : Fin (n + 1))) = 𝟙 0 := rfl
            rw [hid, CategoryTheory.Functor.map_id] at h0
            exact h0⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [simplexMark_eq_card_invSet, simplexMark_eq_card_invSet, ← Nat.card_congr e]
  exact @IsPGroup.card_modEq_card_fixedPoints p P _ hP _ (invSet S X) actP inferInstance

/-- Explicit isomorphism $(G/\bar{\mathcal{S}})_n \cong (G/(g \cdot \bar{\mathcal{S}}))_n$ given
levelwise by right multiplication $x S_i \mapsto x g^{-1} (g S_i g^{-1})$. -/
def quotientSimplexIsoOfSmul (g : G) (S : Slice n G) :
    quotientSimplex S ≅ quotientSimplex (g • S) where
  hom :=
    { app := fun i ↦
        { hom := FintypeCat.homMk <| Quotient.lift (fun x : G ↦ ((x * g⁻¹ : G) : G ⧸ (g • S) i))
            fun a b hab ↦ Quotient.sound <| (QuotientGroup.leftRel_apply).mpr <| by
              have hmem : a⁻¹ * b ∈ S i := (QuotientGroup.leftRel_apply).mp hab
              have hconj : MulAut.conj g • (a⁻¹ * b) ∈ (g • S) i :=
                Subgroup.smul_mem_pointwise_smul _ (MulAut.conj g) (S i) hmem
              simpa [MulAut.smul_def, MulAut.conj_apply, mul_assoc] using hconj
          comm := fun γ ↦ FintypeCat.hom_ext _ _ fun q ↦ Quotient.inductionOn q fun x ↦ by
            change ((γ * x * g⁻¹ : G) : G ⧸ (g • S) i) = ((γ * (x * g⁻¹) : G) : G ⧸ (g • S) i)
            rw [mul_assoc] }
      naturality := fun _ _ _ ↦ action_hom_ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  inv :=
    { app := fun i ↦
        { hom := FintypeCat.homMk <| Quotient.lift (fun y : G ↦ ((y * g : G) : G ⧸ S i))
            fun a b hab ↦ Quotient.sound <| (QuotientGroup.leftRel_apply).mpr <| by
              have hmem : a⁻¹ * b ∈ (g • S) i := (QuotientGroup.leftRel_apply).mp hab
              rw [smul_slice_apply, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
                MulAut.conj_inv_apply] at hmem
              simpa [mul_assoc] using hmem
          comm := fun γ ↦ FintypeCat.hom_ext _ _ fun q ↦ Quotient.inductionOn q fun y ↦ by
            change ((γ * y * g : G) : G ⧸ S i) = ((γ * (y * g) : G) : G ⧸ S i)
            rw [mul_assoc] }
      naturality := fun _ _ _ ↦ action_hom_ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  hom_inv_id := natTrans_ext_val fun i q ↦ Quotient.inductionOn q fun x ↦ by
    change ((x * g⁻¹ * g : G) : G ⧸ S i) = (x : G ⧸ S i); simp
  inv_hom_id := natTrans_ext_val fun i q ↦ Quotient.inductionOn q fun y ↦ by
    change ((y * g * g⁻¹ : G) : G ⧸ (g • S) i) = (y : G ⧸ (g • S) i); simp

/-- Two indecomposable quotient simplices $(G/\bar{\mathcal{S}})_n$ and $(G/\bar{\mathcal{T}})_n$
are isomorphic in $\mathcal{C}_n^G$ if and only if $\bar{\mathcal{S}}$ and $\bar{\mathcal{T}}$ are
$G$-conjugate. -/
theorem nonempty_iso_quotientSimplex_iff {S T : Slice n G} :
    Nonempty (quotientSimplex S ≅ quotientSimplex T) ↔ IsConjSlice S T := by
  refine ⟨fun ⟨e⟩ ↦ isSubconjSlice_and_symm_iff_isConjSlice.mp
    ⟨nonempty_hom_quotientSimplex_iff.mp ⟨e.hom⟩, nonempty_hom_quotientSimplex_iff.mp ⟨e.inv⟩⟩, ?_⟩
  rintro ⟨g, rfl⟩
  exact ⟨quotientSimplexIsoOfSmul g S⟩

@[simp]
lemma simplexMark_smul (g : G) (S : Slice n G) (X : SimplicialGSet n G) :
    simplexMark (g • S) X = simplexMark S X :=
  Nat.card_congr (Iso.homCongr (quotientSimplexIsoOfSmul g S).symm (Iso.refl X))

/-- Mark dominance $\forall X, \phi_{\bar{\mathcal{S}}}(X) \le \phi_{\bar{\mathcal{T}}}(X)$ holds
if and only if $\bar{\mathcal{T}} \preceq_G \bar{\mathcal{S}}$. -/
theorem forall_simplexMark_le_iff {S T : Slice n G} :
    (∀ X : SimplicialGSet n G, simplexMark S X ≤ simplexMark T X) ↔ IsSubconjSlice T S := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ X ↦ ?_⟩
  · have hfin : Finite (quotientSimplex S ⟶ quotientSimplex S) :=
      Finite.of_equiv _ (homQuotientSimplexEquivInvSet S (quotientSimplex S)).symm
    have hne : Nonempty (quotientSimplex S ⟶ quotientSimplex S) := ⟨𝟙 _⟩
    have hpos : 0 < simplexMark S (quotientSimplex S) := by
      rw [simplexMark_def]; exact @Nat.card_pos _ hne hfin
    have hTpos : 0 < simplexMark T (quotientSimplex S) :=
      lt_of_lt_of_le hpos (h (quotientSimplex S))
    have hfinT : Finite (quotientSimplex T ⟶ quotientSimplex S) :=
      Finite.of_equiv _ (homQuotientSimplexEquivInvSet T (quotientSimplex S)).symm
    rw [simplexMark_def] at hTpos
    exact nonempty_hom_quotientSimplex_iff.mp (Nat.card_pos_iff.mp hTpos).1
  · rw [← simplexMark_smul g T X, simplexMark_eq_card_invSet, simplexMark_eq_card_invSet]
    exact Nat.card_mono (Set.toFinite _) fun _ hx₀ ↦
      mem_invSet_iff.mpr fun i ⟨t, ht⟩ ↦ (mem_invSet_iff.mp hx₀) i ⟨t, hg i ht⟩

/-- Equality of marks $\forall X, \phi_{\bar{\mathcal{S}}}(X) = \phi_{\bar{\mathcal{T}}}(X)$ holds
if and only if $\bar{\mathcal{T}}$ and $\bar{\mathcal{S}}$ are $G$-conjugate. -/
theorem forall_simplexMark_eq_iff {S T : Slice n G} :
    (∀ X : SimplicialGSet n G, simplexMark S X = simplexMark T X) ↔ IsConjSlice T S := by
  rw [← isSubconjSlice_and_symm_iff_isConjSlice, ← forall_simplexMark_le_iff,
    ← forall_simplexMark_le_iff]
  exact ⟨fun h ↦ ⟨fun X ↦ (h X).le, fun X ↦ (h X).ge⟩,
    fun ⟨h₁, h₂⟩ X ↦ le_antisymm (h₁ X) (h₂ X)⟩

/-- Canonical bijection between the Weyl group $W_G(\bar{\mathcal{S}}) =
N_G(\bar{\mathcal{S}}) / S_0$ and $\mathrm{Inv}_{\bar{\mathcal{S}}}((G/\bar{\mathcal{S}})_n)$. -/
noncomputable def sliceWeylGroupEquivInvSetSelf (S : Slice n G) :
    SliceWeylGroup S ≃ invSet S (quotientSimplex S) :=
  Equiv.ofBijective
    (Quotient.lift
      (fun x : sliceNormalizer S ↦
        ⟨((x.1 : G) : G ⧸ S 0), mk_mem_invSet_quotientSimplex_iff.mpr <| by
          rw [conjRight_le_iff, MulAction.mem_stabilizer_iff.mp
            (by rw [← sliceNormalizer_def]; exact x.2)]⟩)
      (fun a b hab ↦ Subtype.ext <| Quotient.sound <| (QuotientGroup.leftRel_apply).mpr <|
        Subgroup.mem_subgroupOf.mp ((QuotientGroup.leftRel_apply).mp hab)))
    ⟨fun w₁ w₂ h ↦ Quotient.inductionOn₂ w₁ w₂ (fun a b h ↦ Quotient.sound <|
        (QuotientGroup.leftRel_apply).mpr <| Subgroup.mem_subgroupOf.mpr <|
          QuotientGroup.eq.mp (congrArg Subtype.val h)) h,
     fun ⟨q, hq⟩ ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hle : S ≤ g • S :=
        conjRight_le_iff.mp (mk_mem_invSet_quotientSimplex_iff.mp hq)
      have hgN : g ∈ sliceNormalizer S := by
        rw [sliceNormalizer_def, MulAction.mem_stabilizer_iff]
        refine DFunLike.ext _ _ fun i ↦ ?_
        have hcard : Nat.card ((g • S) i) = Nat.card (S i) :=
          Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) (S i)).symm.toEquiv
        exact (Subgroup.eq_of_le_of_card_ge (hle i) hcard.le).symm
      exact ⟨QuotientGroup.mk ⟨g, hgN⟩, rfl⟩⟩

/-- The diagonal mark $\phi_{\bar{\mathcal{S}}}((G/\bar{\mathcal{S}})_n)$ equals the order of the
Weyl group $W_G(\bar{\mathcal{S}}) = N_G(\bar{\mathcal{S}}) / S_0$. -/
theorem simplexMark_self_eq_card_weylGroup (S : Slice n G) :
    simplexMark S (quotientSimplex S) = Nat.card (SliceWeylGroup S) := by
  rw [simplexMark_eq_card_invSet]
  exact Nat.card_congr (sliceWeylGroupEquivInvSetSelf S).symm

private lemma card_dvd_of_free_action {W α : Type*} [Group W] [Finite α]
    [MulAction W α] (hfree : ∀ (w : W) (a : α), w • a = a → w = 1) :
    Nat.card W ∣ Nat.card α := by
  let Q := MulAction.orbitRel.Quotient W α
  have : Finite Q := Finite.of_surjective (Quotient.mk (MulAction.orbitRel W α))
    fun q ↦ Quotient.inductionOn q fun a ↦ ⟨a, rfl⟩
  let e : W × Q ≃ α :=
    Equiv.ofBijective (fun p : W × Q ↦ p.1 • Quotient.out p.2)
      ⟨by
        rintro ⟨w₁, q₁⟩ ⟨w₂, q₂⟩ heq
        dsimp at heq
        have hq : q₁ = q₂ := by
          have hmk := congrArg (Quotient.mk (MulAction.orbitRel W α)) heq
          have hm₁ : Quotient.mk (MulAction.orbitRel W α) (w₁ • Quotient.out q₁) = q₁ :=
            (Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨w₁, rfl⟩)).trans (Quotient.out_eq q₁)
          have hm₂ : Quotient.mk (MulAction.orbitRel W α) (w₂ • Quotient.out q₂) = q₂ :=
            (Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨w₂, rfl⟩)).trans (Quotient.out_eq q₂)
          exact hm₁.symm.trans (hmk.trans hm₂)
        subst hq
        have h1 : (w₂⁻¹ * w₁) • Quotient.out q₁ = Quotient.out q₁ := by
          rw [mul_smul, heq, inv_smul_smul]
        exact Prod.ext (inv_mul_eq_one.mp (hfree (w₂⁻¹ * w₁) (Quotient.out q₁) h1)).symm rfl,
       fun a ↦ by
        let q : Q := Quotient.mk (MulAction.orbitRel W α) a
        obtain ⟨w, hw⟩ : ∃ w : W, w • Quotient.out q = a :=
          Quotient.exact (Quotient.out_eq q).symm
        exact ⟨⟨w, q⟩, hw⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod]
  exact dvd_mul_right _ _

/-- For any two $n$-slices $\bar{\mathcal{S}}$ and $\bar{\mathcal{T}}$ of a finite group $G$,
$\phi_{\bar{\mathcal{S}}}((G/\bar{\mathcal{S}})_n)$ divides
$\phi_{\bar{\mathcal{T}}}((G/\bar{\mathcal{S}})_n)$. -/
theorem simplexMark_self_dvd_simplexMark (S T : Slice n G) :
    simplexMark S (quotientSimplex S) ∣ simplexMark T (quotientSimplex S) := by
  let α := invSet T (quotientSimplex S)
  let actW : MulAction (SliceWeylGroup S) α :=
    { smul := Quotient.lift
        (fun (x : sliceNormalizer S) (a : α) ↦
          ⟨Quotient.lift (fun g : G ↦ ((g * x.1⁻¹ : G) : G ⧸ S 0))
              (fun g₁ g₂ hg ↦ Quotient.sound <| (QuotientGroup.leftRel_apply).mpr <| by
                have hmem : g₁⁻¹ * g₂ ∈ S 0 := (QuotientGroup.leftRel_apply).mp hg
                have hx0 : x.1 ∈ Subgroup.normalizer (S 0 : Set G) :=
                  (mem_sliceNormalizer_iff.mp x.2) 0
                simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp hx0 _).mp hmem) a.1,
            by
              rcases a with ⟨q, hq⟩
              induction q using Quotient.inductionOn with | h g =>
              refine mk_mem_invSet_quotientSimplex_iff.mpr ?_
              rw [conjRight_le_iff]
              have ha : T ≤ g • S := mem_invSet_quotientSimplex_iff_forall.mp hq g rfl
              have hxinv : x.1⁻¹ • S = S :=
                MulAction.mem_stabilizer_iff.mp
                  (by rw [← sliceNormalizer_def]; exact (sliceNormalizer S).inv_mem x.2)
              rwa [mul_smul, hxinv]⟩)
        (fun x y hxy ↦ funext fun ⟨q, hq⟩ ↦ Subtype.ext <| by
          induction q using Quotient.inductionOn with | h g =>
          change ((g * x.1⁻¹ : G) : G ⧸ S 0) = ((g * y.1⁻¹ : G) : G ⧸ S 0)
          rw [QuotientGroup.eq]
          have hmem : x.1⁻¹ * y.1 ∈ S 0 :=
            Subgroup.mem_subgroupOf.mp ((QuotientGroup.leftRel_apply).mp hxy)
          have hinv : y.1⁻¹ * x.1 ∈ S 0 := by simpa using (S 0).inv_mem hmem
          have hx0 : x.1 ∈ Subgroup.normalizer (S 0 : Set G) :=
            (mem_sliceNormalizer_iff.mp x.2) 0
          have hconj : x.1 * (y.1⁻¹ * x.1) * x.1⁻¹ ∈ S 0 :=
            (Subgroup.mem_normalizer_iff.mp hx0 _).mp hinv
          have heq : (g * x.1⁻¹)⁻¹ * (g * y.1⁻¹) = x.1 * (y.1⁻¹ * x.1) * x.1⁻¹ := by group
          rwa [heq])
      one_smul := fun ⟨q, _⟩ ↦ Subtype.ext <| by
        induction q using Quotient.inductionOn with | h g =>
        change ((g * (1 : G)⁻¹ : G) : G ⧸ S 0) = (g : G ⧸ S 0); simp
      mul_smul := fun w₁ w₂ ⟨q, _⟩ ↦ Quotient.inductionOn₂ w₁ w₂ fun x₁ x₂ ↦ Subtype.ext <| by
        induction q using Quotient.inductionOn with | h g =>
        change ((g * (x₁.1 * x₂.1)⁻¹ : G) : G ⧸ S 0) = ((g * x₂.1⁻¹ * x₁.1⁻¹ : G) : G ⧸ S 0)
        rw [mul_inv_rev, mul_assoc] }
  rw [simplexMark_self_eq_card_weylGroup, simplexMark_eq_card_invSet]
  refine @card_dvd_of_free_action (SliceWeylGroup S) α _ _ actW fun w ⟨q, hq⟩ hwa ↦ ?_
  induction w using Quotient.inductionOn with | h x =>
  induction q using Quotient.inductionOn with | h g =>
  have hval := congrArg Subtype.val hwa
  change ((g * x.1⁻¹ : G) : G ⧸ S 0) = (g : G ⧸ S 0) at hval
  have hmem : x.1 ∈ S 0 := by
    have hinv : x.1⁻¹ ∈ S 0 := by simpa [mul_assoc] using QuotientGroup.eq.mp hval
    simpa using (S 0).inv_mem hinv
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hmem)

end Marks

end Papers.arxiv_2109_12620

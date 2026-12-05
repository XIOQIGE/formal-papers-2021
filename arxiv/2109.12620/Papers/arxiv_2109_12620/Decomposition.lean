module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Tounkara, "Simplicial Burnside
   ring", arXiv:2109.12620, https://arxiv.org/abs/2109.12620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12620.Defs

/-!
# Pullback Simplices and Decomposition Triples

This module formalizes the slicing and decomposition machinery of Section 2 (lines 448–473) of
Ibrahima Tounkara, *Simplicial Burnside ring* (`arXiv:2109.12620`), under standard Lean axioms:

- Pullback simplices (`pullbackPred`, `pullbackSimplex`), inclusion and universal factorization
  morphisms (`pullbackSimplexIncl`, `pullbackSimplexLift`).
- The decomposition relation $\Gamma$ (`IsDecompAt`, `IsDecompTriple`) allowing arbitrary (possibly
  empty) disjoint $G$-set summands $X_i = S \sqcup T$, isomorphism closure
  (`IsDecompTriple.congr`), coproduct decomposition (`isDecompTriple_coprodSimplex`), and the
  unamended non-empty slicing predicates (`IsSliceableAt`, `IsProperDecompTriple`).
- Additivity of simplicial marks $\phi_{\bar{\mathcal{S}}}$ on decomposition triples
  (Proposition 2.10, `simplexMark_eq_add_of_isDecompTriple`).

## Main declarations

- `Papers.arxiv_2109_12620.pullbackPred`, `Papers.arxiv_2109_12620.pullbackSimplex`,
  `Papers.arxiv_2109_12620.pullbackSimplexIncl`,
  `Papers.arxiv_2109_12620.pullbackSimplexLift`: pullback simplices and their universal property.
- `Papers.arxiv_2109_12620.IsDecompAt`, `Papers.arxiv_2109_12620.IsDecompTriple`,
  `Papers.arxiv_2109_12620.IsDecompTriple.congr`,
  `Papers.arxiv_2109_12620.isDecompTriple_coprodSimplex`: decomposition relation $\Gamma$.
- `Papers.arxiv_2109_12620.IsSliceableAt`,
  `Papers.arxiv_2109_12620.IsProperDecompTriple`: unamended non-empty decomposition predicates.
- `Papers.arxiv_2109_12620.simplexMark_eq_add_of_isDecompAt`,
  `Papers.arxiv_2109_12620.simplexMark_eq_add_of_isDecompTriple`: mark additivity on $\Gamma$.

## Source correspondence

- `Simplicial_Burnside.tex` (`arXiv:2109.12620`, Section 2,
  L448–473):
  - Definition & Remark (L448–461): `pullbackPred`, `pullbackSimplex`, `IsDecompAt`,
    `IsDecompTriple`, `IsDecompTriple.congr`, `IsSliceableAt`, `IsProperDecompTriple`.
  - Proposition 2.10 `` (L463–473): `simplexMark_eq_add_of_isDecompAt`,
    `simplexMark_eq_add_of_isDecompTriple`.

## Formalization Notes

- Definition 2.8 (L448–450): requiring both summands in $X_i = A_i \sqcup B_i$ to be non-empty
  prevents $\emptyset_n$ from occurring in $\Gamma$; we define `IsDecompTriple` allowing empty
  summands and keep `IsSliceableAt` / `IsProperDecompTriple` for comparison.
-/

public section

namespace Papers.arxiv_2109_12620

open CategoryTheory

universe u

section Helpers

private lemma action_hom_ext {G : Type u} [Group G] {A B : Action FintypeCat.{u} G}
    {f g : A ⟶ B} (h : ∀ x : A.V, f.hom x = g.hom x) : f = g :=
  Action.hom_ext _ _ (FintypeCat.hom_ext _ _ h)

private lemma action_hom_smul {G : Type u} [Group G] {A B : Action FintypeCat.{u} G}
    (φ : A ⟶ B) (g : G) (a : A.V) : φ.hom (g • a) = g • φ.hom a :=
  ConcreteCategory.congr_hom (φ.comm g) a

private lemma natTrans_ext_val {n : ℕ} {G : Type u} [Group G] {X Y : SimplicialGSet n G}
    {α β : X ⟶ Y}
    (h : ∀ (i : Fin (n + 1)) (x : (X.obj i).V), (α.app i).hom x = (β.app i).hom x) : α = β :=
  NatTrans.ext (funext fun i ↦ action_hom_ext (h i))

private lemma map_comp_hom_apply {n : ℕ} {G : Type u} [Group G] (X : SimplicialGSet n G)
    {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) (x : (X.obj i).V) :
    (X.map (homOfLE hjk)).hom ((X.map (homOfLE hij)).hom x) =
      (X.map (homOfLE (hij.trans hjk))).hom x := by
  have hc : homOfLE hij ≫ homOfLE hjk = homOfLE (hij.trans hjk) := Subsingleton.elim _ _
  have h := congrArg (fun φ : X.obj i ⟶ X.obj k ↦ φ.hom x)
    (X.map_comp (homOfLE hij) (homOfLE hjk))
  rw [← hc]; exact h.symm

private lemma map_refl_hom_apply {n : ℕ} {G : Type u} [Group G] (X : SimplicialGSet n G)
    {i : Fin (n + 1)} (h : i ≤ i) (x : (X.obj i).V) : (X.map (homOfLE h)).hom x = x := by
  have hid : homOfLE h = 𝟙 i := Subsingleton.elim _ _
  rw [hid, CategoryTheory.Functor.map_id]; rfl

private lemma naturality_hom_apply {n : ℕ} {G : Type u} [Group G] {X Y : SimplicialGSet n G}
    (α : X ⟶ Y) {i j : Fin (n + 1)} (f : i ⟶ j) (x : (X.obj i).V) :
    (Y.map f).hom ((α.app i).hom x) = (α.app j).hom ((X.map f).hom x) :=
  (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (α.naturality f)) x).symm

private lemma isCompl_preimage {α β : Type*} (f : α → β) {S T : Set β} (hc : IsCompl S T) :
    IsCompl (f ⁻¹' S) (f ⁻¹' T) := by
  refine ⟨Set.disjoint_iff.mpr fun a ⟨hS, hT⟩ ↦ Set.disjoint_iff.mp hc.disjoint ⟨hS, hT⟩, ?_⟩
  rw [codisjoint_iff, Set.top_eq_univ, Set.eq_univ_iff_forall]
  intro a
  have hu : S ∪ T = Set.univ := by rw [hc.codisjoint.eq_top, Set.top_eq_univ]
  have hmem : f a ∈ S ∪ T := by rw [hu]; exact Set.mem_univ _
  exact hmem

private noncomputable def subSimplex {n : ℕ} {G : Type u} [Group G] (X : SimplicialGSet n G)
    (P : ∀ i : Fin (n + 1), Set (X.obj i).V)
    (hsmul : ∀ (i : Fin (n + 1)) (g : G), ∀ x ∈ P i, g • x ∈ P i)
    (hmap : ∀ {i j : Fin (n + 1)} (f : i ⟶ j) {x : (X.obj i).V},
      x ∈ P i → (X.map f).hom x ∈ P j) : SimplicialGSet n G where
  obj i :=
    let _ : Fintype (P i) := by classical exact Fintype.ofFinite _
    let _ : MulAction G (FintypeCat.of (P i)) :=
      { smul := fun g x ↦ ⟨g • x.1, hsmul i g x.1 x.2⟩
        one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
        mul_smul := fun g₁ g₂ x ↦ Subtype.ext (mul_smul g₁ g₂ x.1) }
    Action.FintypeCat.ofMulAction G (FintypeCat.of (P i))
  map f :=
    { hom := FintypeCat.homMk fun x ↦ ⟨(X.map f).hom x.1, hmap f x.2⟩
      comm := fun g ↦ FintypeCat.hom_ext _ _ fun x ↦
        Subtype.ext (action_hom_smul (X.map f) g x.1) }
  map_id i := action_hom_ext fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (X.map_id i)) x.1)
  map_comp f g := action_hom_ext fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (X.map_comp f g)) x.1)

end Helpers

/-! ### Pullback simplices and decomposition triples -/

section PullbackAndDecomp

variable {n : ℕ} {G : Type u} [Group G]

/-- Pullback subset predicate at level `j` induced by a subset `S` at level `i`. -/
def pullbackPred (X : SimplicialGSet n G) (i : Fin (n + 1)) (S : Set (X.obj i).V)
    (j : Fin (n + 1)) : Set (X.obj j).V :=
  { x | ∀ hji : j ≤ i, (X.map (homOfLE hji)).hom x ∈ S }

lemma pullbackPred_def (X : SimplicialGSet n G) (i : Fin (n + 1)) (S : Set (X.obj i).V)
    (j : Fin (n + 1)) :
    pullbackPred X i S j = { x | ∀ hji : j ≤ i, (X.map (homOfLE hji)).hom x ∈ S } := by rfl

@[simp] lemma mem_pullbackPred_iff {X : SimplicialGSet n G} {i : Fin (n + 1)}
    {S : Set (X.obj i).V} {j : Fin (n + 1)} {x : (X.obj j).V} :
    x ∈ pullbackPred X i S j ↔ ∀ hji : j ≤ i, (X.map (homOfLE hji)).hom x ∈ S := by rfl

@[simp] lemma pullbackPred_self (X : SimplicialGSet n G) (i : Fin (n + 1))
    (S : Set (X.obj i).V) : pullbackPred X i S i = S := by
  ext x; simp only [mem_pullbackPred_iff]
  exact ⟨fun h ↦ by simpa [map_refl_hom_apply] using h le_rfl,
    fun hx _ ↦ by simpa [map_refl_hom_apply] using hx⟩

@[simp] lemma pullbackPred_of_gt (X : SimplicialGSet n G) {i j : Fin (n + 1)} (h : i < j)
    (S : Set (X.obj i).V) : pullbackPred X i S j = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial, fun _ hji ↦ (not_le_of_gt h hji).elim⟩

lemma pullbackPred_of_le (X : SimplicialGSet n G) {i j : Fin (n + 1)} (hji : j ≤ i)
    (S : Set (X.obj i).V) : pullbackPred X i S j = (X.map (homOfLE hji)).hom ⁻¹' S := by
  ext x; exact ⟨fun h ↦ h hji, fun hx _ ↦ hx⟩

lemma map_mem_pullbackPred {X : SimplicialGSet n G} {i j₁ j₂ : Fin (n + 1)}
    {S : Set (X.obj i).V} {x : (X.obj j₁).V} (hx : x ∈ pullbackPred X i S j₁)
    (h : j₁ ≤ j₂) : (X.map (homOfLE h)).hom x ∈ pullbackPred X i S j₂ := fun h₂i ↦ by
  rw [map_comp_hom_apply]; exact mem_pullbackPred_iff.mp hx (h.trans h₂i)

/-- The pullback $(n, G)$-simplex obtained from `X` by restricting level `i` to `S`. -/
noncomputable def pullbackSimplex (X : SimplicialGSet n G) (i : Fin (n + 1))
    (S : Set (X.obj i).V) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) : SimplicialGSet n G :=
  subSimplex X (pullbackPred X i S)
    (fun _ g _ hx hji ↦ by rw [action_hom_smul]; exact hS g _ (hx hji))
    (fun f _ hx ↦ map_mem_pullbackPred hx (leOfHom f))

lemma pullbackSimplex_obj_V (X : SimplicialGSet n G) (i : Fin (n + 1)) (S : Set (X.obj i).V)
    (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (j : Fin (n + 1)) :
    ↥((pullbackSimplex X i S hS).obj j).V = ↥(pullbackPred X i S j) := by rfl

/-- Canonical equivalence between `((pullbackSimplex X i S hS).obj j).V` and
`pullbackPred X i S j`. -/
noncomputable def pullbackSimplexObjEquiv (X : SimplicialGSet n G) (i : Fin (n + 1))
    (S : Set (X.obj i).V) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (j : Fin (n + 1)) :
    ((pullbackSimplex X i S hS).obj j).V ≃ pullbackPred X i S j := Equiv.refl _

@[simp] lemma pullbackSimplexObjEquiv_smul (X : SimplicialGSet n G) (i : Fin (n + 1))
    (S : Set (X.obj i).V) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (j : Fin (n + 1)) (g : G)
    (x : ((pullbackSimplex X i S hS).obj j).V) :
    ((pullbackSimplexObjEquiv X i S hS j (g • x) : pullbackPred X i S j) : (X.obj j).V) =
      g • ((pullbackSimplexObjEquiv X i S hS j x : pullbackPred X i S j) : (X.obj j).V) := by
  rfl

@[simp] lemma pullbackSimplexObjEquiv_map (X : SimplicialGSet n G) (i : Fin (n + 1))
    (S : Set (X.obj i).V) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) {j₁ j₂ : Fin (n + 1)}
    (f : j₁ ⟶ j₂) (x : ((pullbackSimplex X i S hS).obj j₁).V) :
    ((pullbackSimplexObjEquiv X i S hS j₂
      (((pullbackSimplex X i S hS).map f).hom x) : pullbackPred X i S j₂) : (X.obj j₂).V) =
      (X.map f).hom ((pullbackSimplexObjEquiv X i S hS j₁ x : pullbackPred X i S j₁) :
        (X.obj j₁).V) := by rfl

/-- Canonical inclusion morphism from `pullbackSimplex X i S hS` into `X`. -/
noncomputable def pullbackSimplexIncl (X : SimplicialGSet n G) (i : Fin (n + 1))
    (S : Set (X.obj i).V) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) :
    pullbackSimplex X i S hS ⟶ X where
  app _ := { hom := FintypeCat.homMk (·.1), comm := fun _ ↦ rfl }
  naturality _ _ _ := action_hom_ext fun _ ↦ rfl

@[simp] lemma pullbackSimplexIncl_app_hom (X : SimplicialGSet n G) (i : Fin (n + 1))
    (S : Set (X.obj i).V) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (j : Fin (n + 1))
    (x : ((pullbackSimplex X i S hS).obj j).V) :
    ((pullbackSimplexIncl X i S hS).app j).hom x =
      (pullbackSimplexObjEquiv X i S hS j x).1 := by rfl

/-- Universal factorization of `φ : Z ⟶ X` landing in `S` at level `i`. -/
noncomputable def pullbackSimplexLift {Z X : SimplicialGSet n G} (i : Fin (n + 1))
    (S : Set (X.obj i).V) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (φ : Z ⟶ X)
    (hφ : ∀ z : (Z.obj i).V, (φ.app i).hom z ∈ S) : Z ⟶ pullbackSimplex X i S hS where
  app j :=
    { hom := FintypeCat.homMk fun z ↦ ⟨(φ.app j).hom z, mem_pullbackPred_iff.mpr fun hji ↦ by
        rw [naturality_hom_apply]; exact hφ ((Z.map (homOfLE hji)).hom z)⟩
      comm := fun g ↦ FintypeCat.hom_ext _ _ fun z ↦ Subtype.ext (action_hom_smul (φ.app j) g z) }
  naturality _ _ f := action_hom_ext fun z ↦ Subtype.ext (naturality_hom_apply φ f z).symm

@[simp] lemma pullbackSimplexLift_comp_incl {Z X : SimplicialGSet n G} (i : Fin (n + 1))
    (S : Set (X.obj i).V) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (φ : Z ⟶ X)
    (hφ : ∀ z : (Z.obj i).V, (φ.app i).hom z ∈ S) :
    pullbackSimplexLift i S hS φ hφ ≫ pullbackSimplexIncl X i S hS = φ :=
  natTrans_ext_val fun _ _ ↦ rfl

@[simp] lemma pullbackSimplexLift_app_hom_val {Z X : SimplicialGSet n G} (i : Fin (n + 1))
    (S : Set (X.obj i).V) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (φ : Z ⟶ X)
    (hφ : ∀ z : (Z.obj i).V, (φ.app i).hom z ∈ S) (j : Fin (n + 1)) (z : (Z.obj j).V) :
    ((pullbackSimplexObjEquiv X i S hS j
      (((pullbackSimplexLift i S hS φ hφ).app j).hom z) : pullbackPred X i S j) : (X.obj j).V) =
      (φ.app j).hom z := by rfl

/-- Pulling back along `Set.univ` yields a simplex isomorphic to `X`. -/
noncomputable def pullbackSimplex_univ_iso (X : SimplicialGSet n G) (i : Fin (n + 1))
    (hS : ∀ g : G, ∀ x ∈ (Set.univ : Set (X.obj i).V),
      g • x ∈ (Set.univ : Set (X.obj i).V)) : pullbackSimplex X i Set.univ hS ≅ X where
  hom := pullbackSimplexIncl X i Set.univ hS
  inv := pullbackSimplexLift i Set.univ hS (𝟙 X) (fun _ ↦ Set.mem_univ _)
  hom_inv_id := natTrans_ext_val fun _ _ ↦ rfl
  inv_hom_id := natTrans_ext_val fun _ _ ↦ rfl

/-- Pulling back along the empty set leaves level `0` empty. -/
lemma pullbackSimplex_empty_isEmpty (X : SimplicialGSet n G) (i : Fin (n + 1))
    (hS : ∀ g : G, ∀ x ∈ (∅ : Set (X.obj i).V), g • x ∈ (∅ : Set (X.obj i).V)) :
    IsEmpty (((pullbackSimplex X i ∅ hS).obj 0).V) :=
  ⟨fun x ↦ mem_pullbackPred_iff.mp x.2 (Fin.zero_le i)⟩

/-- Decomposition predicate at level `i` with respect to complementary $G$-sets `S, T ⊆ X_i`. -/
def IsDecompAt (X A B : SimplicialGSet n G) (i : Fin (n + 1))
    (S T : Set (X.obj i).V) : Prop :=
  ∃ (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (hT : ∀ g : G, ∀ x ∈ T, g • x ∈ T),
    IsCompl S T ∧ Nonempty (A ≅ pullbackSimplex X i S hS) ∧
      Nonempty (B ≅ pullbackSimplex X i T hT)

lemma isDecompAt_def (X A B : SimplicialGSet n G) (i : Fin (n + 1)) (S T : Set (X.obj i).V) :
    IsDecompAt X A B i S T =
      ∃ (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (hT : ∀ g : G, ∀ x ∈ T, g • x ∈ T),
        IsCompl S T ∧ Nonempty (A ≅ pullbackSimplex X i S hS) ∧
          Nonempty (B ≅ pullbackSimplex X i T hT) := by rfl

@[simp] lemma isDecompAt_iff {X A B : SimplicialGSet n G} {i : Fin (n + 1)}
    {S T : Set (X.obj i).V} :
    IsDecompAt X A B i S T ↔
      ∃ (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (hT : ∀ g : G, ∀ x ∈ T, g • x ∈ T),
        IsCompl S T ∧ Nonempty (A ≅ pullbackSimplex X i S hS) ∧
          Nonempty (B ≅ pullbackSimplex X i T hT) := by rfl

lemma IsDecompAt.mk {X A B : SimplicialGSet n G} {i : Fin (n + 1)} {S T : Set (X.obj i).V}
    (hc : IsCompl S T) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S)
    (hT : ∀ g : G, ∀ x ∈ T, g • x ∈ T) (eA : Nonempty (A ≅ pullbackSimplex X i S hS))
    (eB : Nonempty (B ≅ pullbackSimplex X i T hT)) : IsDecompAt X A B i S T :=
  ⟨hS, hT, hc, eA, eB⟩

/-- Relation $\Gamma$ of decomposition triples `(X, A, B)` in $\mathcal{C}_n^G$ (allowing
arbitrary, possibly empty, disjoint $G$-set summands at some level `i`). -/
def IsDecompTriple (X A B : SimplicialGSet n G) : Prop :=
  ∃ (i : Fin (n + 1)) (S T : Set (X.obj i).V), IsDecompAt X A B i S T

lemma isDecompTriple_def (X A B : SimplicialGSet n G) :
    IsDecompTriple X A B =
      ∃ (i : Fin (n + 1)) (S T : Set (X.obj i).V), IsDecompAt X A B i S T := by rfl

@[simp] lemma isDecompTriple_iff {X A B : SimplicialGSet n G} :
    IsDecompTriple X A B ↔
      ∃ (i : Fin (n + 1)) (S T : Set (X.obj i).V), IsDecompAt X A B i S T := by rfl

private noncomputable def pullbackSimplexCongr {X X' : SimplicialGSet n G} (e : X ≅ X')
    (i : Fin (n + 1)) (S : Set (X.obj i).V) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S)
    (hS' : ∀ g : G, ∀ x ∈ ((e.inv.app i).hom ⁻¹' S), g • x ∈ ((e.inv.app i).hom ⁻¹' S)) :
    pullbackSimplex X i S hS ≅ pullbackSimplex X' i ((e.inv.app i).hom ⁻¹' S) hS' where
  hom := pullbackSimplexLift i _ hS' (pullbackSimplexIncl X i S hS ≫ e.hom) fun x ↦ by
    change (e.inv.app i).hom ((e.hom.app i).hom x.1) ∈ S
    have hc := ConcreteCategory.congr_hom (congrArg Action.Hom.hom (e.hom_inv_id_app i)) x.1
    dsimp at hc; rw [hc]
    have hx := x.2 le_rfl; rwa [map_refl_hom_apply] at hx
  inv := pullbackSimplexLift i S hS (pullbackSimplexIncl X' i _ hS' ≫ e.inv) fun x ↦ by
    change (e.inv.app i).hom x.1 ∈ S
    have hx := x.2 le_rfl; rwa [map_refl_hom_apply] at hx
  hom_inv_id := natTrans_ext_val fun j x ↦ Subtype.ext <|
    ConcreteCategory.congr_hom (congrArg Action.Hom.hom (e.hom_inv_id_app j)) x.1
  inv_hom_id := natTrans_ext_val fun j x ↦ Subtype.ext <|
    ConcreteCategory.congr_hom (congrArg Action.Hom.hom (e.inv_hom_id_app j)) x.1

/-- The decomposition relation $\Gamma$ is closed under isomorphisms in all three arguments. -/
theorem IsDecompTriple.congr {X X' A A' B B' : SimplicialGSet n G}
    (h : IsDecompTriple X A B) (hX : Nonempty (X ≅ X'))
    (hA : Nonempty (A ≅ A')) (hB : Nonempty (B ≅ B')) : IsDecompTriple X' A' B' := by
  rcases h with ⟨i, S, T, hS, hT, hc, ⟨eA⟩, ⟨eB⟩⟩
  rcases hX with ⟨eX⟩; rcases hA with ⟨eA'⟩; rcases hB with ⟨eB'⟩
  have hS' : ∀ g : G, ∀ x ∈ (eX.inv.app i).hom ⁻¹' S, g • x ∈ (eX.inv.app i).hom ⁻¹' S :=
    fun g x hx ↦ by change (eX.inv.app i).hom (g • x) ∈ S; rw [action_hom_smul]; exact hS g _ hx
  have hT' : ∀ g : G, ∀ x ∈ (eX.inv.app i).hom ⁻¹' T, g • x ∈ (eX.inv.app i).hom ⁻¹' T :=
    fun g x hx ↦ by change (eX.inv.app i).hom (g • x) ∈ T; rw [action_hom_smul]; exact hT g _ hx
  exact ⟨i, _, _, hS', hT', isCompl_preimage (eX.inv.app i).hom hc,
    ⟨eA'.symm.trans (eA.trans (pullbackSimplexCongr eX i S hS hS'))⟩,
    ⟨eB'.symm.trans (eB.trans (pullbackSimplexCongr eX i T hT hT'))⟩⟩

private lemma not_inr_mem_pullbackPred_inl {A B : SimplicialGSet n G} {j : Fin (n + 1)}
    {b : (B.obj j).V}
    (hx : Sum.inr b ∈ pullbackPred (coprodSimplex A B) (Fin.last n) (Set.range Sum.inl) j) :
    False := by
  rcases (mem_pullbackPred_iff.mp hx) (Fin.le_last j) with ⟨_, ha'⟩
  rw [coprodSimplex_map_hom_inr] at ha'; cases ha'

private lemma not_inl_mem_pullbackPred_inr {A B : SimplicialGSet n G} {j : Fin (n + 1)}
    {a : (A.obj j).V}
    (hx : Sum.inl a ∈ pullbackPred (coprodSimplex A B) (Fin.last n) (Set.range Sum.inr) j) :
    False := by
  rcases (mem_pullbackPred_iff.mp hx) (Fin.le_last j) with ⟨_, hb'⟩
  rw [coprodSimplex_map_hom_inl] at hb'; cases hb'

/-- Every binary coproduct `(coprodSimplex A B, A, B)` forms a decomposition triple at level `n`. -/
theorem isDecompTriple_coprodSimplex (A B : SimplicialGSet n G) :
    IsDecompTriple (coprodSimplex A B) A B := by
  let i : Fin (n + 1) := Fin.last n
  let S : Set ((coprodSimplex A B).obj i).V := Set.range Sum.inl
  let T : Set ((coprodSimplex A B).obj i).V := Set.range Sum.inr
  have hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S := by rintro g _ ⟨a, rfl⟩; exact ⟨g • a, rfl⟩
  have hT : ∀ g : G, ∀ x ∈ T, g • x ∈ T := by rintro g _ ⟨b, rfl⟩; exact ⟨g • b, rfl⟩
  have hc : IsCompl S T := by
    refine ⟨Set.disjoint_iff.mpr ?_, ?_⟩
    · rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩; cases h
    · rw [codisjoint_iff, Set.top_eq_univ, Set.eq_univ_iff_forall]
      rintro (a | b) <;> [exact Or.inl ⟨a, rfl⟩; exact Or.inr ⟨b, rfl⟩]
  let inlHom : A ⟶ coprodSimplex A B :=
    { app := fun _ ↦ { hom := FintypeCat.homMk Sum.inl, comm := fun _ ↦ rfl }
      naturality := fun _ _ _ ↦ action_hom_ext fun _ ↦ rfl }
  let inrHom : B ⟶ coprodSimplex A B :=
    { app := fun _ ↦ { hom := FintypeCat.homMk Sum.inr, comm := fun _ ↦ rfl }
      naturality := fun _ _ _ ↦ action_hom_ext fun _ ↦ rfl }
  refine ⟨i, S, T, hS, hT, hc, ⟨?_⟩, ⟨?_⟩⟩
  · refine
      { hom := pullbackSimplexLift i S hS inlHom fun a ↦ ⟨a, rfl⟩
        inv :=
          { app := fun _ ↦
              { hom := FintypeCat.homMk fun x ↦ match x with
                  | ⟨Sum.inl a, _⟩ => a
                  | ⟨Sum.inr _, hx⟩ => (not_inr_mem_pullbackPred_inl hx).elim
                comm := fun _ ↦ FintypeCat.hom_ext _ _ <| by
                  rintro ⟨a | _, hx⟩
                  · rfl
                  · exact (not_inr_mem_pullbackPred_inl hx).elim }
            naturality := fun _ _ _ ↦ action_hom_ext <| by
              rintro ⟨a | _, hx⟩
              · rfl
              · exact (not_inr_mem_pullbackPred_inl hx).elim }
        hom_inv_id := natTrans_ext_val fun _ _ ↦ rfl
        inv_hom_id := natTrans_ext_val fun _ x ↦ Subtype.ext <| by
          rcases x with ⟨a | _, hx⟩
          · rfl
          · exact (not_inr_mem_pullbackPred_inl hx).elim }
  · refine
      { hom := pullbackSimplexLift i T hT inrHom fun b ↦ ⟨b, rfl⟩
        inv :=
          { app := fun _ ↦
              { hom := FintypeCat.homMk fun x ↦ match x with
                  | ⟨Sum.inl _, hx⟩ => (not_inl_mem_pullbackPred_inr hx).elim
                  | ⟨Sum.inr b, _⟩ => b
                comm := fun _ ↦ FintypeCat.hom_ext _ _ <| by
                  rintro ⟨_ | b, hx⟩
                  · exact (not_inl_mem_pullbackPred_inr hx).elim
                  · rfl }
            naturality := fun _ _ _ ↦ action_hom_ext <| by
              rintro ⟨_ | b, hx⟩
              · exact (not_inl_mem_pullbackPred_inr hx).elim
              · rfl }
        hom_inv_id := natTrans_ext_val fun _ _ ↦ rfl
        inv_hom_id := natTrans_ext_val fun _ x ↦ Subtype.ext <| by
          rcases x with ⟨_ | b, hx⟩
          · exact (not_inl_mem_pullbackPred_inr hx).elim
          · rfl }

/-- Unamended $i$-sliceability predicate requiring both summands `S, T ⊆ X_i` to be non-empty. -/
def IsSliceableAt (X : SimplicialGSet n G) (i : Fin (n + 1)) (S T : Set (X.obj i).V) : Prop :=
  S.Nonempty ∧ T.Nonempty ∧ IsCompl S T ∧
    (∀ g : G, ∀ x ∈ S, g • x ∈ S) ∧ (∀ g : G, ∀ x ∈ T, g • x ∈ T)

lemma isSliceableAt_def (X : SimplicialGSet n G) (i : Fin (n + 1)) (S T : Set (X.obj i).V) :
    IsSliceableAt X i S T = (S.Nonempty ∧ T.Nonempty ∧ IsCompl S T ∧
      (∀ g : G, ∀ x ∈ S, g • x ∈ S) ∧ (∀ g : G, ∀ x ∈ T, g • x ∈ T)) := by rfl

@[simp] lemma isSliceableAt_iff {X : SimplicialGSet n G} {i : Fin (n + 1)}
    {S T : Set (X.obj i).V} : IsSliceableAt X i S T ↔ (S.Nonempty ∧ T.Nonempty ∧ IsCompl S T ∧
      (∀ g : G, ∀ x ∈ S, g • x ∈ S) ∧ (∀ g : G, ∀ x ∈ T, g • x ∈ T)) := by rfl

/-- Unamended proper decomposition triple requiring non-empty summands `S.Nonempty ∧ T.Nonempty`. -/
def IsProperDecompTriple (X A B : SimplicialGSet n G) : Prop :=
  ∃ (i : Fin (n + 1)) (S T : Set (X.obj i).V), S.Nonempty ∧ T.Nonempty ∧ IsDecompAt X A B i S T

lemma isProperDecompTriple_def (X A B : SimplicialGSet n G) :
    IsProperDecompTriple X A B =
      ∃ (i : Fin (n + 1)) (S T : Set (X.obj i).V),
        S.Nonempty ∧ T.Nonempty ∧ IsDecompAt X A B i S T := by rfl

@[simp] lemma isProperDecompTriple_iff {X A B : SimplicialGSet n G} :
    IsProperDecompTriple X A B ↔ ∃ (i : Fin (n + 1)) (S T : Set (X.obj i).V),
      S.Nonempty ∧ T.Nonempty ∧ IsDecompAt X A B i S T := by rfl

lemma IsProperDecompTriple.toDecompTriple {X A B : SimplicialGSet n G}
    (h : IsProperDecompTriple X A B) : IsDecompTriple X A B :=
  let ⟨i, S, T, _, _, hAt⟩ := h; ⟨i, S, T, hAt⟩

lemma IsProperDecompTriple.nonempty_at {X A B : SimplicialGSet n G}
    (h : IsProperDecompTriple X A B) :
    ∃ i : Fin (n + 1), Nonempty (X.obj i).V ∧ Nonempty (A.obj i).V ∧ Nonempty (B.obj i).V := by
  rcases h with ⟨i, S, T, ⟨xS, hxS⟩, ⟨xT, hxT⟩, _, _, _, ⟨eA⟩, ⟨eB⟩⟩
  exact ⟨i, ⟨xS⟩, ⟨(eA.inv.app i).hom ⟨xS, (pullbackPred_self X i S).symm ▸ hxS⟩⟩,
    ⟨(eB.inv.app i).hom ⟨xT, (pullbackPred_self X i T).symm ▸ hxT⟩⟩⟩

end PullbackAndDecomp

/-! ### Proposition 2.10: Mark additivity on decomposition triples -/

section MarkAdditivity

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

/-- Simplicial marks are additive on any decomposition at level `i`. -/
theorem simplexMark_eq_add_of_isDecompAt (K : Slice n G) {X A B : SimplicialGSet n G}
    {i : Fin (n + 1)} {S T : Set (X.obj i).V} (h : IsDecompAt X A B i S T) :
    simplexMark K X = simplexMark K A + simplexMark K B := by
  classical
  rcases h with ⟨hS, hT, hc, ⟨eA⟩, ⟨eB⟩⟩
  rw [simplexMark_of_iso K eA, simplexMark_of_iso K eB, simplexMark_eq_card_invSet,
    simplexMark_eq_card_invSet, simplexMark_eq_card_invSet]
  have hle : ∀ {h0i : 0 ≤ i}, homOfLE h0i = homOfLE (Fin.zero_le i) :=
    fun {_} ↦ Subsingleton.elim _ _
  have hu : S ∪ T = Set.univ := by rw [hc.codisjoint.eq_top, Set.top_eq_univ]
  let PA := pullbackSimplex X i S hS; let PB := pullbackSimplex X i T hT
  let e : invSet K X ≃ invSet K PA ⊕ invSet K PB :=
    { toFun := fun x₀ ↦
        if hxS : (X.map (homOfLE (Fin.zero_le i))).hom x₀.1 ∈ S then
          Sum.inl ⟨⟨x₀.1, fun _ ↦ by rwa [hle]⟩,
            mem_invSet_iff.mpr fun k s ↦ Subtype.ext ((mem_invSet_iff.mp x₀.2) k s)⟩
        else
          Sum.inr ⟨⟨x₀.1, fun _ ↦ by
              have hmem : (X.map (homOfLE (Fin.zero_le i))).hom x₀.1 ∈ S ∪ T := by
                rw [hu]; exact Set.mem_univ _
              rw [hle]; exact hmem.resolve_left hxS⟩,
            mem_invSet_iff.mpr fun k s ↦ Subtype.ext ((mem_invSet_iff.mp x₀.2) k s)⟩
      invFun := Sum.elim
        (fun a : invSet K PA ↦ ⟨a.1.1, mem_invSet_iff.mpr fun k s ↦
          congrArg Subtype.val ((mem_invSet_iff.mp a.2) k s)⟩)
        (fun b : invSet K PB ↦ ⟨b.1.1, mem_invSet_iff.mpr fun k s ↦
          congrArg Subtype.val ((mem_invSet_iff.mp b.2) k s)⟩)
      left_inv := fun _ ↦ by dsimp; split_ifs <;> exact Subtype.ext rfl
      right_inv := by
        rintro (a | b) <;> dsimp
        · have haS : (X.map (homOfLE (Fin.zero_le i))).hom a.1.1 ∈ S := a.1.2 (Fin.zero_le i)
          split_ifs with h'
          · exact congrArg Sum.inl (Subtype.ext (Subtype.ext rfl))
          · exact (h' haS).elim
        · have hbT : (X.map (homOfLE (Fin.zero_le i))).hom b.1.1 ∈ T := b.1.2 (Fin.zero_le i)
          have hbS : (X.map (homOfLE (Fin.zero_le i))).hom b.1.1 ∉ S := fun hSmem ↦
            Set.disjoint_iff.mp hc.disjoint ⟨hSmem, hbT⟩
          split_ifs with h'
          · exact (hbS h').elim
          · exact congrArg Sum.inr (Subtype.ext (Subtype.ext rfl)) }
  rw [Nat.card_congr e, Nat.card_sum]

/-- Proposition 2.10: Simplicial marks are additive on all decomposition triples in $\Gamma$. -/
theorem simplexMark_eq_add_of_isDecompTriple (K : Slice n G) {X A B : SimplicialGSet n G}
    (h : IsDecompTriple X A B) : simplexMark K X = simplexMark K A + simplexMark K B :=
  let ⟨_, _, _, hAt⟩ := h; simplexMark_eq_add_of_isDecompAt K hAt

end MarkAdditivity

end Papers.arxiv_2109_12620

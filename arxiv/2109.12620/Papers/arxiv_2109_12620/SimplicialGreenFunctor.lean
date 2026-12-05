module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Tounkara, "Simplicial Burnside
   ring", arXiv:2109.12620, https://arxiv.org/abs/2109.12620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.BurnsideRing.RomeroGreenFunctor
public import Papers.arxiv_2109_12620.RingStructure
public import Papers.arxiv_2109_12620.SimplicialBisetAction

/-!
# Green Biset Functor Structure on $B_n$ and Simplicial Green Morphisms

Formalizes the remainder of Section 6 (Propositions 6.4 and 6.5, lines 1043–1073) and equations
(1)–(3) (lines 283–295) of Ibrahima Tounkara, *Simplicial Burnside ring* (`arXiv:2109.12620`),
under standard Lean axioms:

- The external Cartesian product `extProdSimplex` on $(n, G)$- and $(n, H)$-simplices, its
  preservation of decomposition triples $\Gamma$, and the induced bilinear external product
  `simplicialExternalMul : B_n(G) →ₗ[ℤ] B_n(H) →ₗ[ℤ] B_n(G × H)` satisfying associativity,
  left/right unit laws, and cross-biset functoriality (L1062–1063).
- The Bouc Green biset functor `simplicialGreenBisetFunctor n` extending `simplicialBisetFunctor n`
  (Proposition 6.4, L1043–1066), together with coherence of its induced Romero internal ring
  structure (`toRomero.ring G`) with `instCommRingSimplicialBurnside` and the corresponding
  Romero multiplicativity and Frobenius reciprocity identities (L1020–1030).
- The face and degeneracy morphisms of Green biset functors `faceGreenHom` and
  `degeneracyGreenHom`, agreement of their induced algebra homomorphisms with `faceRingHom` and
  `degeneracyRingHom`, and all simplicial identities (1)–(3) (Proposition 6.5, L1067–1073).

## Main declarations

- `Papers.arxiv_2109_12620.extProdSimplex`,
  `Papers.arxiv_2109_12620.extProdSimplexObjEquiv`,
  `Papers.arxiv_2109_12620.extProdSimplexCongr`,
  `Papers.arxiv_2109_12620.IsDecompTriple.extProd_left`,
  `Papers.arxiv_2109_12620.IsDecompTriple.extProd_right`: external Cartesian product of simplices.
- `Papers.arxiv_2109_12620.simplicialExternalMul`,
  `Papers.arxiv_2109_12620.simplicialExternalMul_assoc`,
  `Papers.arxiv_2109_12620.simplicialExternalMul_one_mul`,
  `Papers.arxiv_2109_12620.simplicialExternalMul_mul_one`,
  `Papers.arxiv_2109_12620.simplicialExternalMul_map_cross_mul`: external product on $B_n$.
- `Papers.arxiv_2109_12620.simplicialGreenBisetFunctor`,
  `Papers.arxiv_2109_12620.simplicialDGreenBisetFunctor`,
  `Papers.arxiv_2109_12620.simplicialGreenBisetFunctor_toRomero_mul`,
  `Papers.arxiv_2109_12620.simplicialGreenBisetFunctor_toRomero_one`: Green biset functor
  structure on $G \mapsto B_n(G)$ (for all finite groups and any replete class $\mathcal{D}$)
  and Romero ring coherence.
- `Papers.arxiv_2109_12620.faceGreenHom`, `Papers.arxiv_2109_12620.degeneracyGreenHom`,
  `Papers.arxiv_2109_12620.faceDGreenHom`, `Papers.arxiv_2109_12620.degeneracyDGreenHom`,
  `Papers.arxiv_2109_12620.faceGreenHom_toAlgHom_eq`,
  `Papers.arxiv_2109_12620.degeneracyGreenHom_toAlgHom_eq`: Green biset functor morphisms
  and simplicial identities.

## Source correspondence

- `Simplicial_Burnside.tex` (`arXiv:2109.12620`, Section 6):
  - Proposition 6.4 (L1043–1066) and Definition 6.1–6.2 (L1003–1031): `extProdSimplex`,
    `extProdSimplexCongr`, `IsDecompTriple.extProd_left`, `IsDecompTriple.extProd_right`,
    `simplicialExternalMul`, `simplicialExternalMul_assoc`, `simplicialExternalMul_one_mul`,
    `simplicialExternalMul_mul_one`, `simplicialExternalMul_map_cross_mul`,
    `simplicialGreenBisetFunctor`, `simplicialDGreenBisetFunctor`,
    `simplicialGreenBisetFunctor_toRomero_mul`, `simplicialGreenBisetFunctor_toRomero_one`,
    `simplicialDGreenBisetFunctor_toRomero_mul`, `simplicialDGreenBisetFunctor_toRomero_one`,
    `simplicialBurnside_map_rightHomBiset_mul`, `simplicialBurnside_map_rightHomBiset_one`,
    `simplicialBurnside_left_frobenius`, `simplicialBurnside_right_frobenius`,
    `simplicialBurnside_res_mul`, `simplicialBurnside_res_one`,
    `simplicialBurnside_frobenius_left`, `simplicialBurnside_frobenius_right`.
  - Proposition 6.5 (L1067–1073) and equations ``–`` (L283–295):
    `faceGreenHom`, `degeneracyGreenHom`, `faceDGreenHom`, `degeneracyDGreenHom`,
    `faceGreenHom_toAlgHom_eq`, `degeneracyGreenHom_toAlgHom_eq`, `faceDGreenHom_toAlgHom_eq`,
    `degeneracyDGreenHom_toAlgHom_eq`, `faceGreenHom_comp_faceGreenHom`,
    `degeneracyGreenHom_comp_degeneracyGreenHom`, `degeneracyGreenHom_comp_faceGreenHom_of_lt`,
    `degeneracyGreenHom_comp_faceGreenHom_self`, `degeneracyGreenHom_comp_faceGreenHom_succ`,
    `degeneracyGreenHom_comp_faceGreenHom_of_gt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_12620

open CategoryTheory
open BurnsideRing (BisetGroup BisetFunctor GreenBisetFunctor RomeroGreenBisetFunctor
  RepleteGroupClass DGreenBisetFunctor diagHom isoBiset leftHomBiset rightHomBiset)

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

private lemma isCompl_preimage {α β : Type*} (f : α → β) {S T : Set β} (hc : IsCompl S T) :
    IsCompl (f ⁻¹' S) (f ⁻¹' T) :=
  ⟨Set.disjoint_iff.mpr fun _ h ↦ Set.disjoint_iff.mp hc.disjoint h,
    codisjoint_iff.mpr <| Set.top_eq_univ ▸ Set.eq_univ_iff_forall.mpr fun a ↦
      (hc.codisjoint.eq_top ▸ Set.top_eq_univ ▸ Set.mem_univ (f a) : f a ∈ S ∪ T)⟩

private def amalgamatedLift {G U V α : Type*} [Group G] [MulAction Gᵐᵒᵖ U] [MulAction G V]
    (f : U × V → α) (hf : ∀ a b, MulAction.AmalgamatedBisetRel G U V a b → f a = f b)
    (q : MulAction.AmalgamatedBiset G U V) : α := Quotient.lift f (fun _ _ h ↦ hf _ _ h) q

private lemma amalgamatedLift_mk {G U V α : Type*} [Group G] [MulAction Gᵐᵒᵖ U] [MulAction G V]
    (f : U × V → α) (hf : ∀ a b, MulAction.AmalgamatedBisetRel G U V a b → f a = f b)
    (u : U) (v : V) : amalgamatedLift f hf (MulAction.AmalgamatedBiset.mk G u v) = f (u, v) := rfl

private def amalgamatedLift₂ {G H U₁ V₁ U₂ V₂ α : Type*} [Group G] [Group H]
    [MulAction Gᵐᵒᵖ U₁] [MulAction G V₁] [MulAction Hᵐᵒᵖ U₂] [MulAction H V₂]
    (f : U₁ × V₁ → U₂ × V₂ → α)
    (hf : ∀ a₁ a₂ b₁ b₂, MulAction.AmalgamatedBisetRel G U₁ V₁ a₁ a₂ →
      MulAction.AmalgamatedBisetRel H U₂ V₂ b₁ b₂ → f a₁ b₁ = f a₂ b₂)
    (q₁ : MulAction.AmalgamatedBiset G U₁ V₁) (q₂ : MulAction.AmalgamatedBiset H U₂ V₂) : α :=
  Quotient.liftOn₂ q₁ q₂ f (fun _ _ _ _ h₁ h₂ ↦ hf _ _ _ _ h₁ h₂)

private lemma amalgamatedLift₂_mk {G H U₁ V₁ U₂ V₂ α : Type*} [Group G] [Group H]
    [MulAction Gᵐᵒᵖ U₁] [MulAction G V₁] [MulAction Hᵐᵒᵖ U₂] [MulAction H V₂]
    (f : U₁ × V₁ → U₂ × V₂ → α)
    (hf : ∀ a₁ a₂ b₁ b₂, MulAction.AmalgamatedBisetRel G U₁ V₁ a₁ a₂ →
      MulAction.AmalgamatedBisetRel H U₂ V₂ b₁ b₂ → f a₁ b₁ = f a₂ b₂)
    (u₁ : U₁) (v₁ : V₁) (u₂ : U₂) (v₂ : V₂) :
    amalgamatedLift₂ f hf (MulAction.AmalgamatedBiset.mk G u₁ v₁)
      (MulAction.AmalgamatedBiset.mk H u₂ v₂) = f (u₁, v₁) (u₂, v₂) := rfl

private noncomputable def isoOfEquiv {n : ℕ} {H : Type u} [Group H]
    {X Y : SimplicialGSet n H} (e : ∀ i : Fin (n + 1), (X.obj i).V ≃ (Y.obj i).V)
    (hcomm : ∀ i (h : H) (x : (X.obj i).V), e i (h • x) = h • e i x)
    (hnat : ∀ {i j : Fin (n + 1)} (f : i ⟶ j) (x : (X.obj i).V),
      e j ((X.map f).hom x) = (Y.map f).hom (e i x)) : X ≅ Y where
  hom := { app := fun i ↦ ⟨FintypeCat.homMk (e i), fun h ↦ FintypeCat.hom_ext _ _ (hcomm i h)⟩
           naturality := fun _ _ f ↦ action_hom_ext fun x ↦ hnat f x }
  inv := { app := fun i ↦
             { hom := FintypeCat.homMk (e i).symm
               comm := fun h ↦ FintypeCat.hom_ext _ _ fun y ↦ (e i).injective <| by
                 change e i ((e i).symm (h • y)) = e i (h • (e i).symm y)
                 rw [(e i).apply_symm_apply, hcomm, (e i).apply_symm_apply] }
           naturality := fun _ _ f ↦ action_hom_ext fun y ↦ (e _).injective <| by
             change e _ ((e _).symm ((Y.map f).hom y)) = e _ ((X.map f).hom ((e _).symm y))
             rw [(e _).apply_symm_apply, hnat, (e _).apply_symm_apply] }
  hom_inv_id := natTrans_ext_val fun i ↦ (e i).symm_apply_apply
  inv_hom_id := natTrans_ext_val fun i ↦ (e i).apply_symm_apply

private lemma bisetSimplexObj_ind {n : ℕ} {H G : Type u} [Group H] [Group G] {U : Type u}
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    {X : SimplicialGSet n G} {i : Fin (n + 1)}
    {motive : (((bisetSimplexFunctor n H G U).obj X).obj i).V → Prop}
    (mk : ∀ u x, motive ((bisetSimplexObjEquiv n H G U X i).symm
      (MulAction.AmalgamatedBiset.mk G u x)))
    (z : (((bisetSimplexFunctor n H G U).obj X).obj i).V) : motive z := by
  obtain ⟨q, rfl⟩ := (bisetSimplexObjEquiv n H G U X i).symm.surjective z
  exact MulAction.AmalgamatedBiset.ind mk q

private noncomputable def bisetSimplexIso {n : ℕ} {H G : Type u} [Group H] [Group G]
    {U : Type u} [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H)
    (e : ∀ i, MulAction.AmalgamatedBiset G U (X.obj i).V ≃ (Y.obj i).V)
    (hcomm : ∀ i (h : H) u x, e i (h • MulAction.AmalgamatedBiset.mk G u x) =
      h • e i (MulAction.AmalgamatedBiset.mk G u x))
    (hnat : ∀ {i j : Fin (n + 1)} (f : i ⟶ j) u x,
      e j (MulAction.AmalgamatedBiset.mk G u ((X.map f).hom x)) =
        (Y.map f).hom (e i (MulAction.AmalgamatedBiset.mk G u x))) :
    (bisetSimplexFunctor n H G U).obj X ≅ Y :=
  isoOfEquiv (fun i ↦ (bisetSimplexObjEquiv n H G U X i).trans (e i))
    (fun i h z ↦ by induction z using bisetSimplexObj_ind with
      | mk u x => simpa [bisetSimplexObjEquiv_smul] using hcomm i h u x)
    (fun {_ _} f z ↦ by induction z using bisetSimplexObj_ind with
      | mk u x => simpa [bisetSimplexObjEquiv_map_symm_mk] using hnat f u x)

private lemma ext_biset_ofBiset {A : Type*} [AddCommGroup A] {K G : Type u}
    [Group K] [Finite K] [Group G] [Finite G] {f g : BisetGroup K G →+ A}
    (h : ∀ (U : Type u) [MulAction K U] [MulAction Gᵐᵒᵖ U] [SMulCommClass K Gᵐᵒᵖ U]
      [Finite U], f (BisetGroup.ofBiset (H := K) (G := G) U) =
        g (BisetGroup.ofBiset (H := K) (G := G) U)) : f = g := by
  ext a; rw [← BisetGroup.sum_coeff_smul_basis a, map_sum, map_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  induction o using OrbitType.ind with | h L =>
  rw [map_zsmul, map_zsmul, ← BisetGroup.ofBiset_ofProdSet_quotient L, h]

end Helpers

/-! ### External Cartesian product on simplices and $B_n$ -/

section ExternalProduct

/-- External Cartesian product $X \times Y$ of an $(n, G)$-simplex $X$ and an $(n, H)$-simplex $Y$
as an $(n, G \times H)$-simplex with coordinatewise action $(g, h) \cdot (x, y) =
(g \cdot x, h \cdot y)$. -/
def extProdSimplex {n : ℕ} {G H : Type u} [Group G] [Group H]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) : SimplicialGSet n (G × H) where
  obj i :=
    let _ : MulAction (G × H) (FintypeCat.of ((X.obj i).V × (Y.obj i).V)) :=
      { smul := fun p q ↦ (p.1 • q.1, p.2 • q.2)
        one_smul := fun ⟨x, y⟩ ↦ Prod.ext (one_smul G x) (one_smul H y)
        mul_smul := fun p₁ p₂ ⟨x, y⟩ ↦ Prod.ext (mul_smul p₁.1 p₂.1 x) (mul_smul p₁.2 p₂.2 y) }
    Action.FintypeCat.ofMulAction (G × H) (FintypeCat.of ((X.obj i).V × (Y.obj i).V))
  map f :=
    { hom := FintypeCat.homMk (Prod.map (X.map f).hom (Y.map f).hom)
      comm := fun p ↦ FintypeCat.hom_ext _ _ fun ⟨x, y⟩ ↦
        Prod.ext (action_hom_smul (X.map f) p.1 x) (action_hom_smul (Y.map f) p.2 y) }
  map_id i := action_hom_ext fun ⟨x, y⟩ ↦
    Prod.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (X.map_id i)) x)
      (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (Y.map_id i)) y)
  map_comp f g := action_hom_ext fun ⟨x, y⟩ ↦
    Prod.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (X.map_comp f g)) x)
      (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (Y.map_comp f g)) y)

lemma extProdSimplex_obj_V {n : ℕ} {G H : Type u} [Group G] [Group H]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) (i : Fin (n + 1)) :
    ((extProdSimplex X Y).obj i).V = FintypeCat.of ((X.obj i).V × (Y.obj i).V) := by rfl

/-- Canonical levelwise equivalence `((extProdSimplex X Y).obj i).V ≃ (X.obj i).V × (Y.obj i).V`.
-/
noncomputable def extProdSimplexObjEquiv {n : ℕ} {G H : Type u} [Group G] [Group H]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) (i : Fin (n + 1)) :
    ((extProdSimplex X Y).obj i).V ≃ (X.obj i).V × (Y.obj i).V :=
  ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] lemma extProdSimplexObjEquiv_smul {n : ℕ} {G H : Type u} [Group G] [Group H]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) (i : Fin (n + 1)) (p : G × H)
    (z : ((extProdSimplex X Y).obj i).V) :
    extProdSimplexObjEquiv X Y i (p • z) =
      (p.1 • (extProdSimplexObjEquiv X Y i z).1, p.2 • (extProdSimplexObjEquiv X Y i z).2) := by
  rfl

@[simp] lemma extProdSimplexObjEquiv_symm_smul {n : ℕ} {G H : Type u} [Group G] [Group H]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) (i : Fin (n + 1)) (p : G × H)
    (xy : (X.obj i).V × (Y.obj i).V) :
    p • (extProdSimplexObjEquiv X Y i).symm xy =
      (extProdSimplexObjEquiv X Y i).symm (p.1 • xy.1, p.2 • xy.2) := by
  rfl

@[simp] lemma extProdSimplexObjEquiv_map {n : ℕ} {G H : Type u} [Group G] [Group H]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) {i j : Fin (n + 1)} (f : i ⟶ j)
    (z : ((extProdSimplex X Y).obj i).V) :
    extProdSimplexObjEquiv X Y j (((extProdSimplex X Y).map f).hom z) =
      ((X.map f).hom (extProdSimplexObjEquiv X Y i z).1,
        (Y.map f).hom (extProdSimplexObjEquiv X Y i z).2) := by
  rfl

@[simp] lemma extProdSimplexObjEquiv_map_symm {n : ℕ} {G H : Type u} [Group G] [Group H]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) {i j : Fin (n + 1)} (f : i ⟶ j)
    (xy : (X.obj i).V × (Y.obj i).V) :
    ((extProdSimplex X Y).map f).hom ((extProdSimplexObjEquiv X Y i).symm xy) =
      (extProdSimplexObjEquiv X Y j).symm ((X.map f).hom xy.1, (Y.map f).hom xy.2) := by
  rfl

/-- Isomorphism invariance of `extProdSimplex` in both arguments. -/
def extProdSimplexCongr {n : ℕ} {G H : Type u} [Group G] [Group H]
    {X X' : SimplicialGSet n G} {Y Y' : SimplicialGSet n H} (eX : X ≅ X') (eY : Y ≅ Y') :
    extProdSimplex X Y ≅ extProdSimplex X' Y' where
  hom :=
    { app := fun i ↦
        { hom := FintypeCat.homMk (Prod.map (eX.hom.app i).hom (eY.hom.app i).hom)
          comm := fun p ↦ FintypeCat.hom_ext _ _ fun ⟨x, y⟩ ↦
            Prod.ext (action_hom_smul (eX.hom.app i) p.1 x)
              (action_hom_smul (eY.hom.app i) p.2 y) }
      naturality := fun _ _ f ↦ action_hom_ext fun ⟨x, y⟩ ↦
        Prod.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eX.hom.naturality f)) x)
          (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eY.hom.naturality f)) y) }
  inv :=
    { app := fun i ↦
        { hom := FintypeCat.homMk (Prod.map (eX.inv.app i).hom (eY.inv.app i).hom)
          comm := fun p ↦ FintypeCat.hom_ext _ _ fun ⟨x, y⟩ ↦
            Prod.ext (action_hom_smul (eX.inv.app i) p.1 x)
              (action_hom_smul (eY.inv.app i) p.2 y) }
      naturality := fun _ _ f ↦ action_hom_ext fun ⟨x, y⟩ ↦
        Prod.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eX.inv.naturality f)) x)
          (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eY.inv.naturality f)) y) }
  hom_inv_id := natTrans_ext_val fun i ⟨x, y⟩ ↦
    Prod.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eX.hom_inv_id_app i)) x)
      (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eY.hom_inv_id_app i)) y)
  inv_hom_id := natTrans_ext_val fun i ⟨x, y⟩ ↦
    Prod.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eX.inv_hom_id_app i)) x)
      (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eY.inv_hom_id_app i)) y)

private noncomputable def extProdPullbackFstIso {n : ℕ} {G H : Type u} [Group G] [Group H]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) (i : Fin (n + 1)) (S : Set (X.obj i).V)
    (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S)
    (hS' : ∀ p : G × H, ∀ q ∈ (Prod.fst ∘ extProdSimplexObjEquiv X Y i) ⁻¹' S,
      p • q ∈ (Prod.fst ∘ extProdSimplexObjEquiv X Y i) ⁻¹' S) :
    extProdSimplex (pullbackSimplex X i S hS) Y ≅
      pullbackSimplex (extProdSimplex X Y) i
        ((Prod.fst ∘ extProdSimplexObjEquiv X Y i) ⁻¹' S) hS' :=
  let S' := (Prod.fst ∘ extProdSimplexObjEquiv X Y i) ⁻¹' S
  let eS := pullbackSimplexObjEquiv X i S hS
  let eXY := extProdSimplexObjEquiv (pullbackSimplex X i S hS) Y
  let eE := extProdSimplexObjEquiv X Y
  let eP := pullbackSimplexObjEquiv (extProdSimplex X Y) i S' hS'
  let homApp (j : Fin (n + 1)) (p : ((extProdSimplex (pullbackSimplex X i S hS) Y).obj j).V) :
      ((pullbackSimplex (extProdSimplex X Y) i S' hS').obj j).V :=
    (eP j).symm ⟨(eE j).symm ((eS j (eXY j p).1).1, (eXY j p).2),
      mem_pullbackPred_iff.mpr fun hji ↦ by
        change (eE i (((extProdSimplex X Y).map (homOfLE hji)).hom
          ((eE j).symm ((eS j (eXY j p).1).1, (eXY j p).2)))).1 ∈ S
        rw [extProdSimplexObjEquiv_map_symm, Equiv.apply_symm_apply]
        exact mem_pullbackPred_iff.mp (eS j (eXY j p).1).2 hji⟩
  let invApp (j : Fin (n + 1))
      (q : ((pullbackSimplex (extProdSimplex X Y) i S' hS').obj j).V) :
      ((extProdSimplex (pullbackSimplex X i S hS) Y).obj j).V :=
    (eXY j).symm ((eS j).symm ⟨(eE j (eP j q).1).1, mem_pullbackPred_iff.mpr fun hji ↦ by
      have hq := mem_pullbackPred_iff.mp (eP j q).2 hji
      change (eE i (((extProdSimplex X Y).map (homOfLE hji)).hom (eP j q).1)).1 ∈ S at hq
      rwa [extProdSimplexObjEquiv_map] at hq⟩, (eE j (eP j q).1).2)
  have homApp_val : ∀ j p,
      extProdSimplexObjEquiv X Y j
        (pullbackSimplexObjEquiv (extProdSimplex X Y) i S' hS' j (homApp j p)).1 =
      ((pullbackSimplexObjEquiv X i S hS j
          (extProdSimplexObjEquiv (pullbackSimplex X i S hS) Y j p).1).1,
        (extProdSimplexObjEquiv (pullbackSimplex X i S hS) Y j p).2) := fun j p ↦ by
    dsimp only [homApp]; rw [(eP j).apply_symm_apply, (eE j).apply_symm_apply]
  have invApp_val : ∀ j q,
      ((pullbackSimplexObjEquiv X i S hS j
          (extProdSimplexObjEquiv (pullbackSimplex X i S hS) Y j (invApp j q)).1).1,
        (extProdSimplexObjEquiv (pullbackSimplex X i S hS) Y j (invApp j q)).2) =
      extProdSimplexObjEquiv X Y j
        (pullbackSimplexObjEquiv (extProdSimplex X Y) i S' hS' j q).1 := fun j q ↦ by
    dsimp only [invApp]; rw [(eXY j).apply_symm_apply]
    exact Prod.ext (congrArg Subtype.val ((eS j).apply_symm_apply _)) rfl
  isoOfEquiv
    (fun j ↦
      { toFun := homApp j
        invFun := invApp j
        left_inv := fun p ↦ (eXY j).injective <| by
          have h := (invApp_val j (homApp j p)).trans (homApp_val j p)
          exact Prod.ext
            ((eS j).injective <| Subtype.ext
              (congrArg (Prod.fst : (X.obj j).V × (Y.obj j).V → (X.obj j).V) h))
            (congrArg (Prod.snd : (X.obj j).V × (Y.obj j).V → (Y.obj j).V) h)
        right_inv := fun q ↦ (eP j).injective <| Subtype.ext <| (eE j).injective <|
          (homApp_val j (invApp j q)).trans (invApp_val j q) })
    (fun j p x ↦ (eP j).injective <| Subtype.ext <| (eE j).injective <| by
      change extProdSimplexObjEquiv X Y j
          (pullbackSimplexObjEquiv (extProdSimplex X Y) i S' hS' j (homApp j (p • x))).1 =
        extProdSimplexObjEquiv X Y j
          (pullbackSimplexObjEquiv (extProdSimplex X Y) i S' hS' j (p • homApp j x)).1
      rw [homApp_val, pullbackSimplexObjEquiv_smul, extProdSimplexObjEquiv_smul,
        extProdSimplexObjEquiv_smul, homApp_val]
      exact Prod.ext (pullbackSimplexObjEquiv_smul X i S hS j p.1 (eXY j x).1) rfl)
    (fun {j₁ j₂} f x ↦ (eP j₂).injective <| Subtype.ext <| (eE j₂).injective <| by
      change extProdSimplexObjEquiv X Y j₂
          (pullbackSimplexObjEquiv (extProdSimplex X Y) i S' hS' j₂ (homApp j₂
            (((extProdSimplex (pullbackSimplex X i S hS) Y).map f).hom x))).1 =
        extProdSimplexObjEquiv X Y j₂
          (pullbackSimplexObjEquiv (extProdSimplex X Y) i S' hS' j₂
            (((pullbackSimplex (extProdSimplex X Y) i S' hS').map f).hom (homApp j₁ x))).1
      rw [homApp_val, pullbackSimplexObjEquiv_map, extProdSimplexObjEquiv_map,
        extProdSimplexObjEquiv_map, homApp_val]
      exact Prod.ext (pullbackSimplexObjEquiv_map X i S hS f (eXY j₁ x).1) rfl)

private noncomputable def extProdPullbackSndIso {n : ℕ} {G H : Type u} [Group G] [Group H]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) (i : Fin (n + 1)) (S : Set (Y.obj i).V)
    (hS : ∀ h : H, ∀ y ∈ S, h • y ∈ S)
    (hS' : ∀ p : G × H, ∀ q ∈ (Prod.snd ∘ extProdSimplexObjEquiv X Y i) ⁻¹' S,
      p • q ∈ (Prod.snd ∘ extProdSimplexObjEquiv X Y i) ⁻¹' S) :
    extProdSimplex X (pullbackSimplex Y i S hS) ≅
      pullbackSimplex (extProdSimplex X Y) i
        ((Prod.snd ∘ extProdSimplexObjEquiv X Y i) ⁻¹' S) hS' :=
  let S' := (Prod.snd ∘ extProdSimplexObjEquiv X Y i) ⁻¹' S
  let eS := pullbackSimplexObjEquiv Y i S hS
  let eXY := extProdSimplexObjEquiv X (pullbackSimplex Y i S hS)
  let eE := extProdSimplexObjEquiv X Y
  let eP := pullbackSimplexObjEquiv (extProdSimplex X Y) i S' hS'
  let homApp (j : Fin (n + 1)) (p : ((extProdSimplex X (pullbackSimplex Y i S hS)).obj j).V) :
      ((pullbackSimplex (extProdSimplex X Y) i S' hS').obj j).V :=
    (eP j).symm ⟨(eE j).symm ((eXY j p).1, (eS j (eXY j p).2).1),
      mem_pullbackPred_iff.mpr fun hji ↦ by
        change (eE i (((extProdSimplex X Y).map (homOfLE hji)).hom
          ((eE j).symm ((eXY j p).1, (eS j (eXY j p).2).1)))).2 ∈ S
        rw [extProdSimplexObjEquiv_map_symm, Equiv.apply_symm_apply]
        exact mem_pullbackPred_iff.mp (eS j (eXY j p).2).2 hji⟩
  let invApp (j : Fin (n + 1))
      (q : ((pullbackSimplex (extProdSimplex X Y) i S' hS').obj j).V) :
      ((extProdSimplex X (pullbackSimplex Y i S hS)).obj j).V :=
    (eXY j).symm ((eE j (eP j q).1).1, (eS j).symm ⟨(eE j (eP j q).1).2,
      mem_pullbackPred_iff.mpr fun hji ↦ by
        have hq := mem_pullbackPred_iff.mp (eP j q).2 hji
        change (eE i (((extProdSimplex X Y).map (homOfLE hji)).hom (eP j q).1)).2 ∈ S at hq
        rwa [extProdSimplexObjEquiv_map] at hq⟩)
  have homApp_val : ∀ j p,
      extProdSimplexObjEquiv X Y j
        (pullbackSimplexObjEquiv (extProdSimplex X Y) i S' hS' j (homApp j p)).1 =
      ((extProdSimplexObjEquiv X (pullbackSimplex Y i S hS) j p).1,
        (pullbackSimplexObjEquiv Y i S hS j
          (extProdSimplexObjEquiv X (pullbackSimplex Y i S hS) j p).2).1) := fun j p ↦ by
    dsimp only [homApp]; rw [(eP j).apply_symm_apply, (eE j).apply_symm_apply]
  have invApp_val : ∀ j q,
      ((extProdSimplexObjEquiv X (pullbackSimplex Y i S hS) j (invApp j q)).1,
        (pullbackSimplexObjEquiv Y i S hS j
          (extProdSimplexObjEquiv X (pullbackSimplex Y i S hS) j (invApp j q)).2).1) =
      extProdSimplexObjEquiv X Y j
        (pullbackSimplexObjEquiv (extProdSimplex X Y) i S' hS' j q).1 := fun j q ↦ by
    dsimp only [invApp]; rw [(eXY j).apply_symm_apply]
    exact Prod.ext rfl (congrArg Subtype.val ((eS j).apply_symm_apply _))
  isoOfEquiv
    (fun j ↦
      { toFun := homApp j
        invFun := invApp j
        left_inv := fun p ↦ (eXY j).injective <| by
          have h := (invApp_val j (homApp j p)).trans (homApp_val j p)
          exact Prod.ext
            (congrArg (Prod.fst : (X.obj j).V × (Y.obj j).V → (X.obj j).V) h)
            ((eS j).injective <| Subtype.ext
              (congrArg (Prod.snd : (X.obj j).V × (Y.obj j).V → (Y.obj j).V) h))
        right_inv := fun q ↦ (eP j).injective <| Subtype.ext <| (eE j).injective <|
          (homApp_val j (invApp j q)).trans (invApp_val j q) })
    (fun j p x ↦ (eP j).injective <| Subtype.ext <| (eE j).injective <| by
      change extProdSimplexObjEquiv X Y j
          (pullbackSimplexObjEquiv (extProdSimplex X Y) i S' hS' j (homApp j (p • x))).1 =
        extProdSimplexObjEquiv X Y j
          (pullbackSimplexObjEquiv (extProdSimplex X Y) i S' hS' j (p • homApp j x)).1
      rw [homApp_val, pullbackSimplexObjEquiv_smul, extProdSimplexObjEquiv_smul,
        extProdSimplexObjEquiv_smul, homApp_val]
      exact Prod.ext rfl (pullbackSimplexObjEquiv_smul Y i S hS j p.2 (eXY j x).2))
    (fun {j₁ j₂} f x ↦ (eP j₂).injective <| Subtype.ext <| (eE j₂).injective <| by
      change extProdSimplexObjEquiv X Y j₂
          (pullbackSimplexObjEquiv (extProdSimplex X Y) i S' hS' j₂ (homApp j₂
            (((extProdSimplex X (pullbackSimplex Y i S hS)).map f).hom x))).1 =
        extProdSimplexObjEquiv X Y j₂
          (pullbackSimplexObjEquiv (extProdSimplex X Y) i S' hS' j₂
            (((pullbackSimplex (extProdSimplex X Y) i S' hS').map f).hom (homApp j₁ x))).1
      rw [homApp_val, pullbackSimplexObjEquiv_map, extProdSimplexObjEquiv_map,
        extProdSimplexObjEquiv_map, homApp_val]
      exact Prod.ext rfl (pullbackSimplexObjEquiv_map Y i S hS f (eXY j₁ x).2))

/-- External Cartesian product on the right preserves decomposition triples $\Gamma$. -/
theorem IsDecompTriple.extProd_left {n : ℕ} {G H : Type u} [Group G] [Group H]
    {X A B : SimplicialGSet n G} (h : IsDecompTriple X A B) (Y : SimplicialGSet n H) :
    IsDecompTriple (extProdSimplex X Y) (extProdSimplex A Y) (extProdSimplex B Y) := by
  rcases isDecompTriple_iff.mp h with ⟨i, S, T, hAt⟩
  rcases isDecompAt_iff.mp hAt with ⟨hS, hT, hc, ⟨eA⟩, ⟨eB⟩⟩
  have hS' : ∀ p : G × H, ∀ q ∈ (Prod.fst ∘ extProdSimplexObjEquiv X Y i) ⁻¹' S,
      p • q ∈ (Prod.fst ∘ extProdSimplexObjEquiv X Y i) ⁻¹' S := fun p q hq ↦ by
    simpa [Function.comp_apply, extProdSimplexObjEquiv_smul] using
      hS p.1 (extProdSimplexObjEquiv X Y i q).1 hq
  have hT' : ∀ p : G × H, ∀ q ∈ (Prod.fst ∘ extProdSimplexObjEquiv X Y i) ⁻¹' T,
      p • q ∈ (Prod.fst ∘ extProdSimplexObjEquiv X Y i) ⁻¹' T := fun p q hq ↦ by
    simpa [Function.comp_apply, extProdSimplexObjEquiv_smul] using
      hT p.1 (extProdSimplexObjEquiv X Y i q).1 hq
  exact isDecompTriple_iff.mpr
    ⟨i, (Prod.fst ∘ extProdSimplexObjEquiv X Y i) ⁻¹' S,
      (Prod.fst ∘ extProdSimplexObjEquiv X Y i) ⁻¹' T,
      isDecompAt_iff.mpr
        ⟨hS', hT', isCompl_preimage (Prod.fst ∘ extProdSimplexObjEquiv X Y i) hc,
          ⟨(extProdSimplexCongr eA (Iso.refl Y)).trans (extProdPullbackFstIso X Y i S hS hS')⟩,
          ⟨(extProdSimplexCongr eB (Iso.refl Y)).trans (extProdPullbackFstIso X Y i T hT hT')⟩⟩⟩

/-- External Cartesian product on the left preserves decomposition triples $\Gamma$. -/
theorem IsDecompTriple.extProd_right {n : ℕ} {G H : Type u} [Group G] [Group H]
    (X : SimplicialGSet n G) {Y A B : SimplicialGSet n H} (h : IsDecompTriple Y A B) :
    IsDecompTriple (extProdSimplex X Y) (extProdSimplex X A) (extProdSimplex X B) := by
  rcases isDecompTriple_iff.mp h with ⟨i, S, T, hAt⟩
  rcases isDecompAt_iff.mp hAt with ⟨hS, hT, hc, ⟨eA⟩, ⟨eB⟩⟩
  have hS' : ∀ p : G × H, ∀ q ∈ (Prod.snd ∘ extProdSimplexObjEquiv X Y i) ⁻¹' S,
      p • q ∈ (Prod.snd ∘ extProdSimplexObjEquiv X Y i) ⁻¹' S := fun p q hq ↦ by
    simpa [Function.comp_apply, extProdSimplexObjEquiv_smul] using
      hS p.2 (extProdSimplexObjEquiv X Y i q).2 hq
  have hT' : ∀ p : G × H, ∀ q ∈ (Prod.snd ∘ extProdSimplexObjEquiv X Y i) ⁻¹' T,
      p • q ∈ (Prod.snd ∘ extProdSimplexObjEquiv X Y i) ⁻¹' T := fun p q hq ↦ by
    simpa [Function.comp_apply, extProdSimplexObjEquiv_smul] using
      hT p.2 (extProdSimplexObjEquiv X Y i q).2 hq
  exact isDecompTriple_iff.mpr
    ⟨i, (Prod.snd ∘ extProdSimplexObjEquiv X Y i) ⁻¹' S,
      (Prod.snd ∘ extProdSimplexObjEquiv X Y i) ⁻¹' T,
      isDecompAt_iff.mpr
        ⟨hS', hT', isCompl_preimage (Prod.snd ∘ extProdSimplexObjEquiv X Y i) hc,
          ⟨(extProdSimplexCongr (Iso.refl X) eA).trans (extProdPullbackSndIso X Y i S hS hS')⟩,
          ⟨(extProdSimplexCongr (Iso.refl X) eB).trans (extProdPullbackSndIso X Y i T hT hT')⟩⟩⟩

private noncomputable def extMulAddRight {n : ℕ} {G H : Type u} [Group G] [Group H]
    (X : SimplicialGSet n G) : SimplicialBurnside n H →+ SimplicialBurnside n (G × H) :=
  liftAddMonoidHom (fun Y ↦ pi (extProdSimplex X Y))
    (fun ⟨eY⟩ ↦ pi_of_iso ⟨extProdSimplexCongr (Iso.refl X) eY⟩)
    (fun h ↦ pi_eq_add_of_isDecompTriple (h.extProd_right X))

private lemma extMulAddRight_pi {n : ℕ} {G H : Type u} [Group G] [Group H]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) :
    extMulAddRight X (pi Y) = pi (extProdSimplex X Y) := by
  dsimp only [extMulAddRight]
  exact liftAddMonoidHom_pi _
    (fun ⟨eY⟩ ↦ pi_of_iso ⟨extProdSimplexCongr (Iso.refl X) eY⟩)
    (fun h ↦ pi_eq_add_of_isDecompTriple (h.extProd_right X)) Y

private noncomputable def extMulAdd {n : ℕ} {G H : Type u} [Group G] [Group H] :
    SimplicialBurnside n G →+ (SimplicialBurnside n H →+ SimplicialBurnside n (G × H)) :=
  liftAddMonoidHom extMulAddRight
    (fun ⟨eX⟩ ↦ ext_pi fun Y ↦ by
      rw [extMulAddRight_pi, extMulAddRight_pi]
      exact pi_of_iso ⟨extProdSimplexCongr eX (Iso.refl Y)⟩)
    (fun h ↦ ext_pi fun Y ↦ by
      simp only [AddMonoidHom.add_apply, extMulAddRight_pi]
      exact pi_eq_add_of_isDecompTriple (h.extProd_left Y))

private lemma extMulAdd_pi_pi {n : ℕ} {G H : Type u} [Group G] [Group H]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) :
    extMulAdd (pi X) (pi Y) = pi (extProdSimplex X Y) := by
  have h1 : extMulAdd (pi X) = extMulAddRight (H := H) X := by
    dsimp only [extMulAdd]
    exact liftAddMonoidHom_pi
      (M := SimplicialBurnside n H →+ SimplicialBurnside n (G × H)) (extMulAddRight (H := H))
      (fun ⟨eX⟩ ↦ ext_pi fun Y ↦ by
        rw [extMulAddRight_pi, extMulAddRight_pi]
        exact pi_of_iso ⟨extProdSimplexCongr eX (Iso.refl Y)⟩)
      (fun h ↦ ext_pi fun Y ↦ by
        simp only [AddMonoidHom.add_apply, extMulAddRight_pi]
        exact pi_eq_add_of_isDecompTriple (h.extProd_left Y)) X
  rw [h1, extMulAddRight_pi]

/-- $\mathbb{Z}$-bilinear external Cartesian product
$B_n(G) \to_{\mathbb{Z}} B_n(H) \to_{\mathbb{Z}} B_n(G \times H)$. -/
noncomputable def simplicialExternalMul (n : ℕ) (G H : Type u) [Group G] [Group H] :
    SimplicialBurnside n G →ₗ[ℤ] SimplicialBurnside n H →ₗ[ℤ] SimplicialBurnside n (G × H) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun a ↦ (extMulAdd a).toIntLinearMap
      map_zero' := by ext y; simp
      map_add' := fun a₁ a₂ ↦ by ext y; simp }

@[simp] lemma simplicialExternalMul_pi_pi (n : ℕ) {G H : Type u} [Group G] [Group H]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) :
    simplicialExternalMul n G H (pi X) (pi Y) = pi (extProdSimplex X Y) :=
  extMulAdd_pi_pi X Y

private lemma simplicialExternalMul_ind_pi {n : ℕ} {G H : Type u} [Group G] [Group H]
    {P : SimplicialBurnside n G → SimplicialBurnside n H → Prop}
    (haddL : ∀ a₁ a₂ b, P a₁ b → P a₂ b → P (a₁ + a₂) b)
    (hnegL : ∀ a b, P a b → P (-a) b) (hzeroL : ∀ b, P 0 b)
    (haddR : ∀ a b₁ b₂, P a b₁ → P a b₂ → P a (b₁ + b₂))
    (hnegR : ∀ a b, P a b → P a (-b)) (hzeroR : ∀ a, P a 0)
    (hpi : ∀ (X : SimplicialGSet n G) (Y : SimplicialGSet n H), P (pi X) (pi Y))
    (a : SimplicialBurnside n G) (b : SimplicialBurnside n H) : P a b := by
  induction a using SimplicialBurnside.induction_on with
  | zero => exact hzeroL b
  | neg _ ha => exact hnegL _ b ha
  | add _ _ ha hb => exact haddL _ _ b ha hb
  | pi_mem X =>
    induction b using SimplicialBurnside.induction_on with
    | zero => exact hzeroR _
    | neg _ hb => exact hnegR _ _ hb
    | add _ _ hb₁ hb₂ => exact haddR _ _ _ hb₁ hb₂
    | pi_mem Y => exact hpi X Y

private noncomputable def assocBisetEquiv {n : ℕ} {G H K : Type u} [Group G] [Group H] [Group K]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) (Z : SimplicialGSet n K)
    (i : Fin (n + 1)) :
    MulAction.AmalgamatedBiset (G × H × K)
        (MulAction.LeftHomBiset (MulEquiv.prodAssoc (M := G) (N := H) (P := K)).symm.toMonoidHom)
        ((extProdSimplex X (extProdSimplex Y Z)).obj i).V ≃
      ((extProdSimplex (extProdSimplex X Y) Z).obj i).V where
  toFun := amalgamatedLift
    (fun q ↦
      let p := extProdSimplexObjEquiv X (extProdSimplex Y Z) i q.2
      let yz := extProdSimplexObjEquiv Y Z i p.2
      (extProdSimplexObjEquiv (extProdSimplex X Y) Z i).symm
        ((extProdSimplexObjEquiv X Y i).symm (q.1.val.1.1 • p.1, q.1.val.1.2 • yz.1),
          q.1.val.2 • yz.2))
    fun a b ⟨p, hp1, hp2⟩ ↦ by
      dsimp only
      rw [hp1, hp2, extProdSimplexObjEquiv_smul, extProdSimplexObjEquiv_smul]
      have h1 : (MulOpposite.op p • a.1).val = a.1.val * ((p.1, p.2.1), p.2.2) := rfl
      simp only [h1, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
        mul_smul, smul_inv_smul]
  invFun w :=
    let w1 := extProdSimplexObjEquiv (extProdSimplex X Y) Z i w
    let xy := extProdSimplexObjEquiv X Y i w1.1
    MulAction.AmalgamatedBiset.mk (G × H × K) ⟨((1, 1), 1)⟩
      ((extProdSimplexObjEquiv X (extProdSimplex Y Z) i).symm
        (xy.1, (extProdSimplexObjEquiv Y Z i).symm (xy.2, w1.2)))
  left_inv := MulAction.AmalgamatedBiset.ind fun ⟨((g, h), k)⟩ z ↦ by
    dsimp only
    rw [amalgamatedLift_mk]
    simp only [Equiv.apply_symm_apply]
    refine (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨(g, h, k), ?_, ?_⟩
    · ext <;> exact (one_mul _).symm
    · apply (extProdSimplexObjEquiv X (extProdSimplex Y Z) i).injective
      rw [extProdSimplexObjEquiv_smul, Equiv.apply_symm_apply]
      refine Prod.ext (by dsimp only; simp only [Prod.fst_inv, inv_smul_smul]) ?_
      apply (extProdSimplexObjEquiv Y Z i).injective
      rw [extProdSimplexObjEquiv_smul, Equiv.apply_symm_apply]
      dsimp only
      simp only [Prod.snd_inv, Prod.fst_inv, inv_smul_smul]
  right_inv w := by
    dsimp only
    rw [amalgamatedLift_mk]
    apply (extProdSimplexObjEquiv (extProdSimplex X Y) Z i).injective
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ (one_smul K _)
    apply (extProdSimplexObjEquiv X Y i).injective
    simp only [Equiv.apply_symm_apply, one_smul]

private lemma assocBisetEquiv_mk {n : ℕ} {G H K : Type u} [Group G] [Group H] [Group K]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) (Z : SimplicialGSet n K)
    (i : Fin (n + 1)) (u) (z) :
    assocBisetEquiv X Y Z i (MulAction.AmalgamatedBiset.mk (G × H × K) u z) =
      let p := extProdSimplexObjEquiv X (extProdSimplex Y Z) i z
      let yz := extProdSimplexObjEquiv Y Z i p.2
      (extProdSimplexObjEquiv (extProdSimplex X Y) Z i).symm
        ((extProdSimplexObjEquiv X Y i).symm (u.val.1.1 • p.1, u.val.1.2 • yz.1),
          u.val.2 • yz.2) :=
  rfl

/-- Associativity of `simplicialExternalMul` up to `MulEquiv.prodAssoc`. -/
theorem simplicialExternalMul_assoc (n : ℕ) {G H K : Type u} [Group G] [Finite G]
    [Group H] [Finite H] [Group K] [Finite K]
    (a : SimplicialBurnside n G) (b : SimplicialBurnside n H) (c : SimplicialBurnside n K) :
    simplicialExternalMul n (G × H) K (simplicialExternalMul n G H a b) c =
      (simplicialBisetFunctor n).map
        (isoBiset (MulEquiv.prodAssoc (M := G) (N := H) (P := K)).symm)
        (simplicialExternalMul n G (H × K) a (simplicialExternalMul n H K b c)) := by
  rw [simplicialBisetFunctor_map_apply]
  induction c using SimplicialBurnside.induction_on with
  | zero => simp
  | neg _ hc => simp [hc]
  | add _ _ hc₁ hc₂ => simp [hc₁, hc₂]
  | pi_mem Z =>
    induction a, b using simplicialExternalMul_ind_pi with
    | haddL _ _ _ ha hb => simp [ha, hb]
    | hnegL _ _ ha => simp [ha]
    | hzeroL _ => simp
    | haddR _ _ _ hb₁ hb₂ => simp [hb₁, hb₂]
    | hnegR _ _ hb => simp [hb]
    | hzeroR _ => simp
    | hpi X Y =>
      simp only [simplicialExternalMul_pi_pi]
      rw [BurnsideRing.isoBiset_def, BurnsideRing.leftHomBiset_def, simplicialBisetMap_ofBiset,
        AddMonoidHom.coe_toIntLinearMap, bisetSimplexHom_pi]
      refine pi_congr (bisetSimplexIso (extProdSimplex X (extProdSimplex Y Z))
        (extProdSimplex (extProdSimplex X Y) Z)
        (assocBisetEquiv X Y Z)
        (fun i ⟨⟨g, h⟩, k⟩ ⟨⟨g₀, h₀⟩, k₀⟩ z ↦ by
          rw [MulAction.AmalgamatedBiset.left_smul_mk, assocBisetEquiv_mk, assocBisetEquiv_mk]
          simp only [MulAction.LeftHomBiset.val_left_smul, Prod.fst_mul, Prod.snd_mul,
            extProdSimplexObjEquiv_symm_smul, mul_smul])
        (fun {_ _} f ⟨⟨g₀, h₀⟩, k₀⟩ z ↦ by
          rw [assocBisetEquiv_mk, assocBisetEquiv_mk, extProdSimplexObjEquiv_map]
          dsimp only
          rw [extProdSimplexObjEquiv_map, extProdSimplexObjEquiv_map_symm,
            extProdSimplexObjEquiv_map_symm]
          simp only [action_hom_smul])).symm

private noncomputable def oneMulBisetEquiv {n : ℕ} {G : Type u} [Group G]
    (X : SimplicialGSet n G) (i : Fin (n + 1)) :
    MulAction.AmalgamatedBiset (PUnit.{u + 1} × G)
        (MulAction.LeftHomBiset (MulEquiv.uniqueProd (M := G) (N := PUnit.{u + 1})).toMonoidHom)
        ((extProdSimplex (unitSimplex n PUnit.{u + 1}) X).obj i).V ≃
      (X.obj i).V where
  toFun :=
    let eUX := extProdSimplexObjEquiv (unitSimplex n PUnit.{u + 1}) X i
    amalgamatedLift (fun q ↦ q.1.val • (eUX q.2).2) fun a b ⟨p, hp1, hp2⟩ ↦ by
      dsimp only [eUX]
      rw [hp1, hp2, extProdSimplexObjEquiv_smul]
      have h1 : (MulOpposite.op p • a.1).val = a.1.val * p.2 := by
        rw [MulAction.LeftHomBiset.val_right_smul, MulOpposite.unop_op,
          MulEquiv.coe_toMonoidHom, MulEquiv.uniqueProd_apply]
      simp only [h1, Prod.snd_inv, mul_smul, smul_inv_smul]
  invFun x :=
    let u₀ : ((unitSimplex n PUnit.{u + 1}).obj i).V := PUnit.unit
    MulAction.AmalgamatedBiset.mk (PUnit.{u + 1} × G) ⟨1⟩
      ((extProdSimplexObjEquiv (unitSimplex n PUnit.{u + 1}) X i).symm (u₀, x))
  left_inv := MulAction.AmalgamatedBiset.ind fun ⟨g₀⟩ z ↦ by
    dsimp only
    rw [amalgamatedLift_mk]
    refine (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨(⟨⟩, g₀), ?_, ?_⟩
    · ext
      rw [MulAction.LeftHomBiset.val_right_smul, MulOpposite.unop_op,
        MulEquiv.coe_toMonoidHom, MulEquiv.uniqueProd_apply, one_mul]
    · apply (extProdSimplexObjEquiv (unitSimplex n PUnit.{u + 1}) X i).injective
      rw [extProdSimplexObjEquiv_smul, Equiv.apply_symm_apply]
      dsimp only
      simp only [Prod.fst_inv, Prod.snd_inv, inv_smul_smul]
      have hsub : Subsingleton ((unitSimplex n PUnit.{u + 1}).obj i).V :=
        inferInstanceAs (Subsingleton PUnit)
      exact Prod.ext (@Subsingleton.elim _ hsub _ _) rfl
  right_inv x := by rw [amalgamatedLift_mk, Equiv.apply_symm_apply, one_smul]

private lemma oneMulBisetEquiv_mk {n : ℕ} {G : Type u} [Group G] (X : SimplicialGSet n G)
    (i : Fin (n + 1)) (u) (z) :
    oneMulBisetEquiv X i (MulAction.AmalgamatedBiset.mk (PUnit.{u + 1} × G) u z) =
      u.val • (extProdSimplexObjEquiv (unitSimplex n PUnit.{u + 1}) X i z).2 :=
  rfl

/-- Left unit law for `simplicialExternalMul` via `MulEquiv.uniqueProd`. -/
theorem simplicialExternalMul_one_mul (n : ℕ) {G : Type u} [Group G] [Finite G]
    (a : SimplicialBurnside n G) :
    (simplicialBisetFunctor.{u} n).map
        (isoBiset (MulEquiv.uniqueProd (M := G) (N := PUnit.{u + 1})))
        (simplicialExternalMul n PUnit.{u + 1} G (1 : SimplicialBurnside n PUnit.{u + 1}) a) =
      a := by
  rw [simplicialBisetFunctor_map_apply]
  induction a using SimplicialBurnside.induction_on with
  | zero => simp only [map_zero]; rfl
  | neg _ ha =>
    simp only [map_neg] at ha ⊢
    exact congrArg Neg.neg ha
  | add _ _ ha hb =>
    simp only [map_add] at ha hb ⊢
    exact congrArg₂ HAdd.hAdd ha hb
  | pi_mem X =>
    rw [one_eq_pi_unitSimplex, simplicialExternalMul_pi_pi, BurnsideRing.isoBiset_def,
      BurnsideRing.leftHomBiset_def, simplicialBisetMap_ofBiset, AddMonoidHom.coe_toIntLinearMap,
      bisetSimplexHom_pi]
    exact pi_congr (bisetSimplexIso (extProdSimplex (unitSimplex n PUnit.{u + 1}) X) X
      (oneMulBisetEquiv X)
      (fun i g ⟨g₀⟩ z ↦ by
        rw [MulAction.AmalgamatedBiset.left_smul_mk, oneMulBisetEquiv_mk, oneMulBisetEquiv_mk]
        exact mul_smul g g₀ _)
      (fun {_ _} f ⟨g₀⟩ z ↦ by
        rw [oneMulBisetEquiv_mk, oneMulBisetEquiv_mk, extProdSimplexObjEquiv_map]
        exact (action_hom_smul (X.map f) g₀ _).symm))

private noncomputable def mulOneBisetEquiv {n : ℕ} {G : Type u} [Group G]
    (X : SimplicialGSet n G) (i : Fin (n + 1)) :
    MulAction.AmalgamatedBiset (G × PUnit.{u + 1})
        (MulAction.LeftHomBiset (MulEquiv.prodUnique (M := G) (N := PUnit.{u + 1})).toMonoidHom)
        ((extProdSimplex X (unitSimplex n PUnit.{u + 1})).obj i).V ≃
      (X.obj i).V where
  toFun :=
    let eXU := extProdSimplexObjEquiv X (unitSimplex n PUnit.{u + 1}) i
    amalgamatedLift (fun q ↦ q.1.val • (eXU q.2).1) fun a b ⟨p, hp1, hp2⟩ ↦ by
      dsimp only [eXU]
      rw [hp1, hp2, extProdSimplexObjEquiv_smul]
      have h1 : (MulOpposite.op p • a.1).val = a.1.val * p.1 := by
        rw [MulAction.LeftHomBiset.val_right_smul, MulOpposite.unop_op,
          MulEquiv.coe_toMonoidHom, MulEquiv.prodUnique_apply]
      simp only [h1, Prod.fst_inv, mul_smul, smul_inv_smul]
  invFun x :=
    let u₀ : ((unitSimplex n PUnit.{u + 1}).obj i).V := PUnit.unit
    MulAction.AmalgamatedBiset.mk (G × PUnit.{u + 1}) ⟨1⟩
      ((extProdSimplexObjEquiv X (unitSimplex n PUnit.{u + 1}) i).symm (x, u₀))
  left_inv := MulAction.AmalgamatedBiset.ind fun ⟨g₀⟩ z ↦ by
    dsimp only
    rw [amalgamatedLift_mk]
    refine (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨(g₀, ⟨⟩), ?_, ?_⟩
    · ext
      rw [MulAction.LeftHomBiset.val_right_smul, MulOpposite.unop_op,
        MulEquiv.coe_toMonoidHom, MulEquiv.prodUnique_apply, one_mul]
    · apply (extProdSimplexObjEquiv X (unitSimplex n PUnit.{u + 1}) i).injective
      rw [extProdSimplexObjEquiv_smul, Equiv.apply_symm_apply]
      dsimp only
      simp only [Prod.fst_inv, Prod.snd_inv, inv_smul_smul]
      have hsub : Subsingleton ((unitSimplex n PUnit.{u + 1}).obj i).V :=
        inferInstanceAs (Subsingleton PUnit)
      exact Prod.ext rfl (@Subsingleton.elim _ hsub _ _)
  right_inv x := by rw [amalgamatedLift_mk, Equiv.apply_symm_apply, one_smul]

private lemma mulOneBisetEquiv_mk {n : ℕ} {G : Type u} [Group G] (X : SimplicialGSet n G)
    (i : Fin (n + 1)) (u) (z) :
    mulOneBisetEquiv X i (MulAction.AmalgamatedBiset.mk (G × PUnit.{u + 1}) u z) =
      u.val • (extProdSimplexObjEquiv X (unitSimplex n PUnit.{u + 1}) i z).1 :=
  rfl

/-- Right unit law for `simplicialExternalMul` via `MulEquiv.prodUnique`. -/
theorem simplicialExternalMul_mul_one (n : ℕ) {G : Type u} [Group G] [Finite G]
    (a : SimplicialBurnside n G) :
    (simplicialBisetFunctor.{u} n).map
        (isoBiset (MulEquiv.prodUnique (M := G) (N := PUnit.{u + 1})))
        (simplicialExternalMul n G PUnit.{u + 1} a (1 : SimplicialBurnside n PUnit.{u + 1})) =
      a := by
  rw [simplicialBisetFunctor_map_apply]
  induction a using SimplicialBurnside.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]; rfl
  | neg _ ha =>
    simp only [map_neg, LinearMap.neg_apply] at ha ⊢
    exact congrArg Neg.neg ha
  | add _ _ ha hb =>
    simp only [map_add, LinearMap.add_apply] at ha hb ⊢
    exact congrArg₂ HAdd.hAdd ha hb
  | pi_mem X =>
    rw [one_eq_pi_unitSimplex, simplicialExternalMul_pi_pi, BurnsideRing.isoBiset_def,
      BurnsideRing.leftHomBiset_def, simplicialBisetMap_ofBiset, AddMonoidHom.coe_toIntLinearMap,
      bisetSimplexHom_pi]
    exact pi_congr (bisetSimplexIso (extProdSimplex X (unitSimplex n PUnit.{u + 1})) X
      (mulOneBisetEquiv X)
      (fun i g ⟨g₀⟩ z ↦ by
        rw [MulAction.AmalgamatedBiset.left_smul_mk, mulOneBisetEquiv_mk, mulOneBisetEquiv_mk]
        exact mul_smul g g₀ _)
      (fun {_ _} f ⟨g₀⟩ z ↦ by
        rw [mulOneBisetEquiv_mk, mulOneBisetEquiv_mk, extProdSimplexObjEquiv_map]
        exact (action_hom_smul (X.map f) g₀ _).symm))

private noncomputable def crossBisetEquiv {n : ℕ} {G' G H' H : Type u}
    [Group G'] [Group G] [Group H'] [Group H]
    (U V : Type u) [MulAction G' U] [MulAction Gᵐᵒᵖ U] [SMulCommClass G' Gᵐᵒᵖ U] [Finite U]
    [MulAction H' V] [MulAction Hᵐᵒᵖ V] [SMulCommClass H' Hᵐᵒᵖ V] [Finite V]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) (i : Fin (n + 1)) :
    MulAction.AmalgamatedBiset (G × H) (MulAction.CrossBiset U V)
        ((extProdSimplex X Y).obj i).V ≃
      ((extProdSimplex ((bisetSimplexFunctor n G' G U).obj X)
        ((bisetSimplexFunctor n H' H V).obj Y)).obj i).V where
  toFun := amalgamatedLift
    (fun p ↦ (extProdSimplexObjEquiv ((bisetSimplexFunctor n G' G U).obj X)
        ((bisetSimplexFunctor n H' H V).obj Y) i).symm
      ((bisetSimplexObjEquiv n G' G U X i).symm
          (MulAction.AmalgamatedBiset.mk G p.1.fst (extProdSimplexObjEquiv X Y i p.2).1),
        (bisetSimplexObjEquiv n H' H V Y i).symm
          (MulAction.AmalgamatedBiset.mk H p.1.snd (extProdSimplexObjEquiv X Y i p.2).2)))
    fun a b ⟨⟨g, h⟩, hp1, hp2⟩ ↦ by
      have hu : b.1.fst = MulOpposite.op g • a.1.fst := congrArg MulAction.CrossBiset.fst hp1
      have hv : b.1.snd = MulOpposite.op h • a.1.snd := congrArg MulAction.CrossBiset.snd hp1
      have hxy := congrArg (extProdSimplexObjEquiv X Y i ·) hp2
      rw [extProdSimplexObjEquiv_smul] at hxy
      have hx : (extProdSimplexObjEquiv X Y i b.2).1 =
          g⁻¹ • (extProdSimplexObjEquiv X Y i a.2).1 := congrArg Prod.fst hxy
      have hy : (extProdSimplexObjEquiv X Y i b.2).2 =
          h⁻¹ • (extProdSimplexObjEquiv X Y i a.2).2 := congrArg Prod.snd hxy
      rw [hu, hv, hx, hy]
      exact congrArg (extProdSimplexObjEquiv ((bisetSimplexFunctor n G' G U).obj X)
        ((bisetSimplexFunctor n H' H V).obj Y) i).symm (Prod.ext
        (congrArg (bisetSimplexObjEquiv n G' G U X i).symm
          ((MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨g, rfl, rfl⟩))
        (congrArg (bisetSimplexObjEquiv n H' H V Y i).symm
          ((MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨h, rfl, rfl⟩)))
  invFun z := amalgamatedLift₂
    (fun a b ↦ MulAction.AmalgamatedBiset.mk (G × H) ⟨a.1, b.1⟩
      ((extProdSimplexObjEquiv X Y i).symm (a.2, b.2)))
    (fun _ _ _ _ ⟨g, hg1, hg2⟩ ⟨h, hh1, hh2⟩ ↦
      (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨(g, h),
        MulAction.CrossBiset.ext hg1 hh1, by
          rw [extProdSimplexObjEquiv_symm_smul]
          exact congrArg (extProdSimplexObjEquiv X Y i).symm (Prod.ext hg2 hh2)⟩)
    (bisetSimplexObjEquiv n G' G U X i
      (extProdSimplexObjEquiv ((bisetSimplexFunctor n G' G U).obj X)
        ((bisetSimplexFunctor n H' H V).obj Y) i z).1)
    (bisetSimplexObjEquiv n H' H V Y i
      (extProdSimplexObjEquiv ((bisetSimplexFunctor n G' G U).obj X)
        ((bisetSimplexFunctor n H' H V).obj Y) i z).2)
  left_inv := MulAction.AmalgamatedBiset.ind fun ⟨u, v⟩ z ↦ by
    dsimp only
    rw [amalgamatedLift_mk, Equiv.apply_symm_apply]
    dsimp only
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, amalgamatedLift₂_mk]
    exact congrArg (MulAction.AmalgamatedBiset.mk (G × H) (⟨u, v⟩ : MulAction.CrossBiset U V))
      ((extProdSimplexObjEquiv X Y i).symm_apply_apply z)
  right_inv z := by
    let q₁ := bisetSimplexObjEquiv n G' G U X i
      (extProdSimplexObjEquiv ((bisetSimplexFunctor n G' G U).obj X)
        ((bisetSimplexFunctor n H' H V).obj Y) i z).1
    let q₂ := bisetSimplexObjEquiv n H' H V Y i
      (extProdSimplexObjEquiv ((bisetSimplexFunctor n G' G U).obj X)
        ((bisetSimplexFunctor n H' H V).obj Y) i z).2
    have hq1 : ∃ u x, q₁ = MulAction.AmalgamatedBiset.mk G u x :=
      MulAction.AmalgamatedBiset.ind (fun u x ↦ ⟨u, x, rfl⟩) q₁
    have hq2 : ∃ v y, q₂ = MulAction.AmalgamatedBiset.mk H v y :=
      MulAction.AmalgamatedBiset.ind (fun v y ↦ ⟨v, y, rfl⟩) q₂
    rcases hq1 with ⟨u, x, hq1⟩
    rcases hq2 with ⟨v, y, hq2⟩
    dsimp only [q₁, q₂] at hq1 hq2
    dsimp only
    rw [hq1, hq2, amalgamatedLift₂_mk, amalgamatedLift_mk, Equiv.apply_symm_apply]
    apply (extProdSimplexObjEquiv ((bisetSimplexFunctor n G' G U).obj X)
      ((bisetSimplexFunctor n H' H V).obj Y) i).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext
      ((bisetSimplexObjEquiv n G' G U X i).injective (by rw [Equiv.apply_symm_apply, ← hq1]))
      ((bisetSimplexObjEquiv n H' H V Y i).injective (by rw [Equiv.apply_symm_apply, ← hq2]))

private lemma crossBisetEquiv_mk {n : ℕ} {G' G H' H : Type u}
    [Group G'] [Group G] [Group H'] [Group H]
    (U V : Type u) [MulAction G' U] [MulAction Gᵐᵒᵖ U] [SMulCommClass G' Gᵐᵒᵖ U] [Finite U]
    [MulAction H' V] [MulAction Hᵐᵒᵖ V] [SMulCommClass H' Hᵐᵒᵖ V] [Finite V]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) (i : Fin (n + 1)) (uv) (z) :
    crossBisetEquiv U V X Y i (MulAction.AmalgamatedBiset.mk (G × H) uv z) =
      (extProdSimplexObjEquiv ((bisetSimplexFunctor n G' G U).obj X)
          ((bisetSimplexFunctor n H' H V).obj Y) i).symm
        ((bisetSimplexObjEquiv n G' G U X i).symm
            (MulAction.AmalgamatedBiset.mk G uv.fst (extProdSimplexObjEquiv X Y i z).1),
          (bisetSimplexObjEquiv n H' H V Y i).symm
            (MulAction.AmalgamatedBiset.mk H uv.snd (extProdSimplexObjEquiv X Y i z).2)) :=
  rfl

private lemma simplicialExternalMul_map_cross_ofBiset (n : ℕ) {G' G H' H : Type u}
    [Group G'] [Finite G'] [Group G] [Finite G] [Group H'] [Finite H'] [Group H] [Finite H]
    (U V : Type u) [MulAction G' U] [MulAction Gᵐᵒᵖ U] [SMulCommClass G' Gᵐᵒᵖ U] [Finite U]
    [MulAction H' V] [MulAction Hᵐᵒᵖ V] [SMulCommClass H' Hᵐᵒᵖ V] [Finite V]
    (X : SimplicialGSet n G) (Y : SimplicialGSet n H) :
    simplicialBisetMap n
        (BisetGroup.cross (BisetGroup.ofBiset (H := G') (G := G) U)
          (BisetGroup.ofBiset (H := H') (G := H) V))
        (simplicialExternalMul n G H (pi X) (pi Y)) =
      simplicialExternalMul n G' H'
        (simplicialBisetMap n (BisetGroup.ofBiset (H := G') (G := G) U) (pi X))
        (simplicialBisetMap n (BisetGroup.ofBiset (H := H') (G := H) V) (pi Y)) := by
  let _ : Finite (MulAction.CrossBiset U V) := MulAction.instFiniteCrossBiset
  rw [simplicialExternalMul_pi_pi, BisetGroup.cross_ofBiset, simplicialBisetMap_ofBiset,
    simplicialBisetMap_ofBiset, simplicialBisetMap_ofBiset, AddMonoidHom.coe_toIntLinearMap,
    AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_toIntLinearMap, bisetSimplexHom_pi,
    bisetSimplexHom_pi, bisetSimplexHom_pi, simplicialExternalMul_pi_pi]
  refine pi_congr (bisetSimplexIso (extProdSimplex X Y)
    (extProdSimplex ((bisetSimplexFunctor n G' G U).obj X) ((bisetSimplexFunctor n H' H V).obj Y))
    (crossBisetEquiv U V X Y)
    (fun i ⟨g', h'⟩ ⟨u, v⟩ z ↦ by
      rw [MulAction.AmalgamatedBiset.left_smul_mk, crossBisetEquiv_mk, crossBisetEquiv_mk,
        extProdSimplexObjEquiv_symm_smul]
      exact congrArg (extProdSimplexObjEquiv ((bisetSimplexFunctor n G' G U).obj X)
        ((bisetSimplexFunctor n H' H V).obj Y) i).symm (Prod.ext
        (by
          dsimp only
          rw [MulAction.CrossBiset.fst_left_smul, ← MulAction.AmalgamatedBiset.left_smul_mk,
            ← bisetSimplexObjEquiv_symm_smul])
        (by
          dsimp only
          rw [MulAction.CrossBiset.snd_left_smul, ← MulAction.AmalgamatedBiset.left_smul_mk,
            ← bisetSimplexObjEquiv_symm_smul])))
    (fun {_ _} f ⟨u, v⟩ z ↦ by
      rw [crossBisetEquiv_mk, crossBisetEquiv_mk, extProdSimplexObjEquiv_map,
        extProdSimplexObjEquiv_map_symm, bisetSimplexObjEquiv_map_symm_mk,
        bisetSimplexObjEquiv_map_symm_mk]))

/-- Functoriality of `simplicialExternalMul` with respect to `BisetGroup.cross`. -/
theorem simplicialExternalMul_map_cross_mul (n : ℕ) {G' G H' H : Type u}
    [Group G'] [Finite G'] [Group G] [Finite G] [Group H'] [Finite H'] [Group H] [Finite H]
    (φ : BisetGroup G' G) (ψ : BisetGroup H' H)
    (a : SimplicialBurnside n G) (b : SimplicialBurnside n H) :
    (simplicialBisetFunctor n).map (BisetGroup.cross φ ψ) (simplicialExternalMul n G H a b) =
      simplicialExternalMul n G' H'
        ((simplicialBisetFunctor n).map φ a) ((simplicialBisetFunctor n).map ψ b) := by
  simp only [simplicialBisetFunctor_map_apply]
  change simplicialBisetMap n (BisetGroup.cross φ ψ) (simplicialExternalMul n G H a b) =
    simplicialExternalMul n G' H' (simplicialBisetMap n φ a) (simplicialBisetMap n ψ b)
  induction a, b using simplicialExternalMul_ind_pi with
  | haddL _ _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hnegL _ _ ha => simp only [map_neg, LinearMap.neg_apply, ha]
  | hzeroL _ => simp only [map_zero, LinearMap.zero_apply]
  | haddR _ _ _ hb₁ hb₂ => simp only [map_add, hb₁, hb₂]
  | hnegR _ _ hb => simp only [map_neg, hb]
  | hzeroR _ => simp only [map_zero]
  | hpi X Y =>
    have hψ : ∀ (U : Type u) [MulAction G' U] [MulAction Gᵐᵒᵖ U] [SMulCommClass G' Gᵐᵒᵖ U]
        [Finite U],
        simplicialBisetMap n (BisetGroup.cross (BisetGroup.ofBiset (H := G') (G := G) U) ψ)
            (simplicialExternalMul n G H (pi X) (pi Y)) =
          simplicialExternalMul n G' H'
            (simplicialBisetMap n (BisetGroup.ofBiset (H := G') (G := G) U) (pi X))
            (simplicialBisetMap n ψ (pi Y)) := fun U _ _ _ _ ↦ by
      refine DFunLike.congr_fun (ext_biset_ofBiset
        (f := AddMonoidHom.mk' (fun v ↦ simplicialBisetMap n
            (BisetGroup.cross (BisetGroup.ofBiset (H := G') (G := G) U) v)
            (simplicialExternalMul n G H (pi X) (pi Y)))
          fun v₁ v₂ ↦ by rw [map_add, map_add, LinearMap.add_apply])
        (g := AddMonoidHom.mk' (fun v ↦ simplicialExternalMul n G' H'
            (simplicialBisetMap n (BisetGroup.ofBiset (H := G') (G := G) U) (pi X))
            (simplicialBisetMap n v (pi Y)))
          fun v₁ v₂ ↦ by rw [map_add, LinearMap.add_apply, map_add])
        fun V _ _ _ _ ↦ simplicialExternalMul_map_cross_ofBiset n U V X Y) ψ
    exact DFunLike.congr_fun (ext_biset_ofBiset
      (f := AddMonoidHom.mk' (fun u ↦ simplicialBisetMap n
          (BisetGroup.cross u ψ) (simplicialExternalMul n G H (pi X) (pi Y)))
        fun u₁ u₂ ↦ by rw [map_add, AddMonoidHom.add_apply, map_add, LinearMap.add_apply])
      (g := AddMonoidHom.mk' (fun u ↦ simplicialExternalMul n G' H'
          (simplicialBisetMap n u (pi X)) (simplicialBisetMap n ψ (pi Y)))
        fun u₁ u₂ ↦ by rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply])
      hψ) φ

end ExternalProduct

/-! ### Green biset functor structure on $B_n$ and Romero coherence -/

section GreenBisetStructure

/-- The simplicial Burnside Green biset functor $G \mapsto B_n(G)$ over $\mathbb{Z}$. -/
@[expose] noncomputable def simplicialGreenBisetFunctor (n : ℕ) :
    GreenBisetFunctor.{0, u, u + 1} ℤ where
  toBisetFunctor := simplicialBisetFunctor.{u} n
  mul {G H} := simplicialExternalMul n G H
  one := (1 : SimplicialBurnside n PUnit.{u + 1})
  mul_assoc a b c := simplicialExternalMul_assoc n a b c
  one_mul a := simplicialExternalMul_one_mul n a
  mul_one a := simplicialExternalMul_mul_one n a
  map_cross_mul φ ψ a b := simplicialExternalMul_map_cross_mul n φ ψ a b

private noncomputable def prodSimplexObjEquiv {n : ℕ} {G : Type u} [Group G]
    (X Y : SimplicialGSet n G) (i : Fin (n + 1)) :
    ((prodSimplex X Y).obj i).V ≃ (X.obj i).V × (Y.obj i).V :=
  ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma prodSimplexObjEquiv_smul {n : ℕ} {G : Type u} [Group G]
    (X Y : SimplicialGSet n G) (i : Fin (n + 1)) (g : G) (z : ((prodSimplex X Y).obj i).V) :
    prodSimplexObjEquiv X Y i (g • z) =
      (g • (prodSimplexObjEquiv X Y i z).1, g • (prodSimplexObjEquiv X Y i z).2) :=
  rfl

private lemma prodSimplexObjEquiv_map {n : ℕ} {G : Type u} [Group G]
    (X Y : SimplicialGSet n G) {i j : Fin (n + 1)} (f : i ⟶ j)
    (z : ((prodSimplex X Y).obj i).V) :
    prodSimplexObjEquiv X Y j (((prodSimplex X Y).map f).hom z) =
      ((X.map f).hom (prodSimplexObjEquiv X Y i z).1,
        (Y.map f).hom (prodSimplexObjEquiv X Y i z).2) :=
  rfl

private noncomputable def toRomeroMulBisetEquiv {n : ℕ} {G : Type u} [Group G]
    (X Y : SimplicialGSet n G) (i : Fin (n + 1)) :
    MulAction.AmalgamatedBiset (G × G) (MulAction.RightHomBiset (diagHom G))
        ((extProdSimplex X Y).obj i).V ≃
      ((prodSimplex X Y).obj i).V where
  toFun :=
    let eXY := extProdSimplexObjEquiv X Y i
    let eP := prodSimplexObjEquiv X Y i
    amalgamatedLift (fun p ↦ eP.symm (p.1.val.1 • (eXY p.2).1, p.1.val.2 • (eXY p.2).2))
      fun a b ⟨⟨g₁, g₂⟩, hp1, hp2⟩ ↦ by
        dsimp only [eXY, eP]
        rw [hp1, hp2, extProdSimplexObjEquiv_smul]
        have h1 : (MulOpposite.op (g₁, g₂) • a.1).val = (a.1.val.1 * g₁, a.1.val.2 * g₂) := rfl
        simp only [h1, Prod.fst_inv, Prod.snd_inv, mul_smul, smul_inv_smul]
  invFun xy :=
    MulAction.AmalgamatedBiset.mk (G × G) ⟨(1, 1)⟩
      ((extProdSimplexObjEquiv X Y i).symm (prodSimplexObjEquiv X Y i xy))
  left_inv := MulAction.AmalgamatedBiset.ind fun ⟨⟨g₁, g₂⟩⟩ z ↦ by
    dsimp only
    rw [amalgamatedLift_mk, Equiv.apply_symm_apply]
    refine (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨(g₁, g₂), ?_, ?_⟩
    · ext <;> exact (one_mul _).symm
    · apply (extProdSimplexObjEquiv X Y i).injective
      rw [extProdSimplexObjEquiv_smul, Equiv.apply_symm_apply]
      dsimp only
      simp only [Prod.fst_inv, Prod.snd_inv, inv_smul_smul]
  right_inv xy := by
    dsimp only
    rw [amalgamatedLift_mk, Equiv.apply_symm_apply]
    apply (prodSimplexObjEquiv X Y i).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (one_smul G _) (one_smul G _)

private lemma toRomeroMulBisetEquiv_mk {n : ℕ} {G : Type u} [Group G]
    (X Y : SimplicialGSet n G) (i : Fin (n + 1)) (u) (z) :
    toRomeroMulBisetEquiv X Y i (MulAction.AmalgamatedBiset.mk (G × G) u z) =
      (prodSimplexObjEquiv X Y i).symm
        (u.val.1 • (extProdSimplexObjEquiv X Y i z).1,
          u.val.2 • (extProdSimplexObjEquiv X Y i z).2) :=
  rfl

/-- The Romero internal ring multiplication on `simplicialGreenBisetFunctor n |>.toRomero.obj G`
agrees with the simplicial Burnside ring product on `SimplicialBurnside n G`. -/
theorem simplicialGreenBisetFunctor_toRomero_mul (n : ℕ) {G : Type u} [Group G] [Finite G]
    (a b : SimplicialBurnside n G) :
    @HMul.hMul (SimplicialBurnside n G) (SimplicialBurnside n G) (SimplicialBurnside n G)
        (@instHMul _ ((simplicialGreenBisetFunctor.{u} n).toRomero.ring G).toMul) a b =
      (a * b : SimplicialBurnside n G) := by
  have hmul :
      @HMul.hMul (SimplicialBurnside n G) (SimplicialBurnside n G) (SimplicialBurnside n G)
          (@instHMul _ ((simplicialGreenBisetFunctor.{u} n).toRomero.ring G).toMul) a b =
        (simplicialBisetFunctor.{u} n).map (rightHomBiset (diagHom G))
          (simplicialExternalMul n G G a b) :=
    BurnsideRing.toRomero_mul_eq (simplicialGreenBisetFunctor.{u} n) a b
  rw [hmul, simplicialBisetFunctor_map_apply]
  clear hmul
  induction a, b using simplicialExternalMul_ind_pi with
  | haddL _ _ _ ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]
  | hnegL _ _ ha => simp only [map_neg, LinearMap.neg_apply, neg_mul, ha]
  | hzeroL _ => simp only [map_zero, LinearMap.zero_apply, zero_mul]
  | haddR _ _ _ hb₁ hb₂ => simp only [map_add, mul_add, hb₁, hb₂]
  | hnegR _ _ hb => simp only [map_neg, mul_neg, hb]
  | hzeroR _ => simp only [map_zero, mul_zero]
  | hpi X Y =>
    rw [simplicialExternalMul_pi_pi, BurnsideRing.rightHomBiset_def, simplicialBisetMap_ofBiset,
      AddMonoidHom.coe_toIntLinearMap, bisetSimplexHom_pi, ← pi_prodSimplex]
    refine pi_congr (bisetSimplexIso (extProdSimplex X Y) (prodSimplex X Y)
      (toRomeroMulBisetEquiv X Y)
      (fun i g ⟨⟨g₁, g₂⟩⟩ z ↦ by
        rw [MulAction.AmalgamatedBiset.left_smul_mk, toRomeroMulBisetEquiv_mk,
          toRomeroMulBisetEquiv_mk]
        apply (prodSimplexObjEquiv X Y i).injective
        rw [prodSimplexObjEquiv_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        simp only [MulAction.RightHomBiset.val_left_smul, BurnsideRing.diagHom_apply, Prod.fst_mul,
          Prod.snd_mul, mul_smul])
      (fun {_ _} f ⟨⟨g₁, g₂⟩⟩ z ↦ by
        rw [toRomeroMulBisetEquiv_mk, toRomeroMulBisetEquiv_mk, extProdSimplexObjEquiv_map]
        apply (prodSimplexObjEquiv X Y _).injective
        rw [prodSimplexObjEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact Prod.ext (action_hom_smul (X.map f) g₁ _).symm
          (action_hom_smul (Y.map f) g₂ _).symm))

/-- The Romero internal ring identity on `simplicialGreenBisetFunctor n |>.toRomero.obj G` agrees
with `(1 : SimplicialBurnside n G)`. -/
theorem simplicialGreenBisetFunctor_toRomero_one (n : ℕ) (G : Type u) [Group G] [Finite G] :
    @OfNat.ofNat (SimplicialBurnside n G) 1
        (@One.toOfNat1 _ ((simplicialGreenBisetFunctor.{u} n).toRomero.ring G).toOne) =
      (1 : SimplicialBurnside n G) := by
  have hone := BurnsideRing.toRomero_one_eq (simplicialGreenBisetFunctor.{u} n) G
  change @OfNat.ofNat (SimplicialBurnside n G) 1
      (@One.toOfNat1 _ ((simplicialGreenBisetFunctor.{u} n).toRomero.ring G).toOne) =
    (simplicialBisetFunctor.{u} n).map (rightHomBiset (1 : G →* PUnit.{u + 1}))
      (1 : SimplicialBurnside n PUnit.{u + 1}) at hone
  rw [hone, one_eq_pi_unitSimplex, one_eq_pi_unitSimplex, BurnsideRing.rightHomBiset_def,
    simplicialBisetFunctor_map_ofBiset_pi]
  let U := MulAction.RightHomBiset (1 : G →* PUnit.{u + 1})
  let _ : Subsingleton (MulAction.AmalgamatedBiset PUnit.{u + 1} U
      ((unitSimplex n PUnit.{u + 1}).obj 0).V) :=
    ⟨MulAction.AmalgamatedBiset.ind fun ⟨⟨⟩⟩ ⟨⟩ ↦ MulAction.AmalgamatedBiset.ind fun ⟨⟨⟩⟩ ⟨⟩ ↦ rfl⟩
  refine pi_congr (bisetSimplexIso (unitSimplex n PUnit.{u + 1}) (unitSimplex n G)
    (fun _ ↦ { toFun := fun _ ↦ PUnit.unit
               invFun := fun _ ↦ MulAction.AmalgamatedBiset.mk PUnit.{u + 1} ⟨PUnit.unit⟩ PUnit.unit
               left_inv := MulAction.AmalgamatedBiset.ind fun ⟨⟨⟩⟩ ⟨⟩ ↦ rfl
               right_inv := fun ⟨⟩ ↦ rfl })
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl))

/-- Restriction along `rightHomBiset α` preserves the ring product on `SimplicialBurnside n`. -/
theorem simplicialBurnside_map_rightHomBiset_mul (n : ℕ) {K G : Type u} [Group K] [Finite K]
    [Group G] [Finite G] (α : K →* G) (x y : SimplicialBurnside n G) :
    (simplicialGreenBisetFunctor.{u} n).map (rightHomBiset α) (x * y : SimplicialBurnside n G) =
      HMul.hMul (α := SimplicialBurnside n K) (β := SimplicialBurnside n K)
        (γ := SimplicialBurnside n K)
        ((simplicialGreenBisetFunctor.{u} n).map (rightHomBiset α) x)
        ((simplicialGreenBisetFunctor.{u} n).map (rightHomBiset α) y) :=
  (congrArg ((simplicialGreenBisetFunctor.{u} n).map (rightHomBiset α))
      (simplicialGreenBisetFunctor_toRomero_mul n x y).symm).trans
    (((simplicialGreenBisetFunctor.{u} n).toRomero_map_rightHomBiset_mul α x y).trans
      (simplicialGreenBisetFunctor_toRomero_mul n _ _))

/-- Restriction along `rightHomBiset α` preserves the multiplicative identity `1` on
`SimplicialBurnside n`. -/
theorem simplicialBurnside_map_rightHomBiset_one (n : ℕ) {K G : Type u} [Group K] [Finite K]
    [Group G] [Finite G] (α : K →* G) :
    ((simplicialGreenBisetFunctor.{u} n).map (rightHomBiset α) (1 : SimplicialBurnside n G) :
        SimplicialBurnside n K) =
      (1 : SimplicialBurnside n K) :=
  (congrArg _ (simplicialGreenBisetFunctor_toRomero_one n G).symm).trans
    (((simplicialGreenBisetFunctor.{u} n).toRomero_map_rightHomBiset_one α).trans
      (simplicialGreenBisetFunctor_toRomero_one n K))

/-- Left Frobenius reciprocity for `leftHomBiset α` and `rightHomBiset α` on
`SimplicialBurnside n`. -/
theorem simplicialBurnside_left_frobenius (n : ℕ) {K G : Type u} [Group K] [Finite K]
    [Group G] [Finite G] (α : K →* G) (a : SimplicialBurnside n K) (b : SimplicialBurnside n G) :
    HMul.hMul (α := SimplicialBurnside n G) (β := SimplicialBurnside n G)
        (γ := SimplicialBurnside n G)
        ((simplicialGreenBisetFunctor.{u} n).map (leftHomBiset α) a) b =
      (simplicialGreenBisetFunctor.{u} n).map (leftHomBiset α)
        (HMul.hMul (α := SimplicialBurnside n K) (β := SimplicialBurnside n K)
          (γ := SimplicialBurnside n K)
          a ((simplicialGreenBisetFunctor.{u} n).map (rightHomBiset α) b)) :=
  (simplicialGreenBisetFunctor_toRomero_mul n _ b).symm.trans
    (((simplicialGreenBisetFunctor.{u} n).toRomero_left_frobenius α a b).trans
      (congrArg ((simplicialGreenBisetFunctor.{u} n).map (leftHomBiset α))
        (simplicialGreenBisetFunctor_toRomero_mul n a _)))

/-- Right Frobenius reciprocity for `leftHomBiset α` and `rightHomBiset α` on
`SimplicialBurnside n`. -/
theorem simplicialBurnside_right_frobenius (n : ℕ) {K G : Type u} [Group K] [Finite K]
    [Group G] [Finite G] (α : K →* G) (a : SimplicialBurnside n K) (b : SimplicialBurnside n G) :
    HMul.hMul (α := SimplicialBurnside n G) (β := SimplicialBurnside n G)
        (γ := SimplicialBurnside n G)
        b ((simplicialGreenBisetFunctor.{u} n).map (leftHomBiset α) a) =
      (simplicialGreenBisetFunctor.{u} n).map (leftHomBiset α)
        (HMul.hMul (α := SimplicialBurnside n K) (β := SimplicialBurnside n K)
          (γ := SimplicialBurnside n K)
          ((simplicialGreenBisetFunctor.{u} n).map (rightHomBiset α) b) a) :=
  (simplicialGreenBisetFunctor_toRomero_mul n b _).symm.trans
    (((simplicialGreenBisetFunctor.{u} n).toRomero_right_frobenius α a b).trans
      (congrArg ((simplicialGreenBisetFunctor.{u} n).map (leftHomBiset α))
        (simplicialGreenBisetFunctor_toRomero_mul n _ a)))

/-- Subgroup restriction `resMap H` preserves the ring product on `SimplicialBurnside n`. -/
theorem simplicialBurnside_res_mul (n : ℕ) {G : Type u} [Group G] [Finite G] (H : Subgroup G)
    (x y : SimplicialBurnside n G) :
    (simplicialGreenBisetFunctor.{u} n).resMap H (x * y : SimplicialBurnside n G) =
      HMul.hMul (α := SimplicialBurnside n H) (β := SimplicialBurnside n H)
        (γ := SimplicialBurnside n H)
        ((simplicialGreenBisetFunctor.{u} n).resMap H x)
        ((simplicialGreenBisetFunctor.{u} n).resMap H y) := by
  simp only [BurnsideRing.BisetFunctor.resMap_def, BurnsideRing.resBiset_def]
  exact simplicialBurnside_map_rightHomBiset_mul n H.subtype x y

/-- Subgroup restriction `resMap H` preserves `1` on `SimplicialBurnside n`. -/
theorem simplicialBurnside_res_one (n : ℕ) {G : Type u} [Group G] [Finite G] (H : Subgroup G) :
    ((simplicialGreenBisetFunctor.{u} n).resMap H (1 : SimplicialBurnside n G) :
        SimplicialBurnside n H) =
      (1 : SimplicialBurnside n H) := by
  simp only [BurnsideRing.BisetFunctor.resMap_def, BurnsideRing.resBiset_def]
  exact simplicialBurnside_map_rightHomBiset_one n H.subtype

/-- Left Frobenius reciprocity for `indMap H` and `resMap H` on `SimplicialBurnside n`. -/
theorem simplicialBurnside_frobenius_left (n : ℕ) {G : Type u} [Group G] [Finite G] (H : Subgroup G)
    (a : SimplicialBurnside n H) (b : SimplicialBurnside n G) :
    HMul.hMul (α := SimplicialBurnside n G) (β := SimplicialBurnside n G)
        (γ := SimplicialBurnside n G)
        ((simplicialGreenBisetFunctor.{u} n).indMap H a) b =
      (simplicialGreenBisetFunctor.{u} n).indMap H
        (HMul.hMul (α := SimplicialBurnside n H) (β := SimplicialBurnside n H)
          (γ := SimplicialBurnside n H)
          a ((simplicialGreenBisetFunctor.{u} n).resMap H b)) := by
  simp only [BurnsideRing.BisetFunctor.indMap_def, BurnsideRing.indBiset_def,
    BurnsideRing.BisetFunctor.resMap_def, BurnsideRing.resBiset_def]
  exact simplicialBurnside_left_frobenius n H.subtype a b

/-- Right Frobenius reciprocity for `indMap H` and `resMap H` on `SimplicialBurnside n`. -/
theorem simplicialBurnside_frobenius_right (n : ℕ) {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (a : SimplicialBurnside n H) (b : SimplicialBurnside n G) :
    HMul.hMul (α := SimplicialBurnside n G) (β := SimplicialBurnside n G)
        (γ := SimplicialBurnside n G)
        b ((simplicialGreenBisetFunctor.{u} n).indMap H a) =
      (simplicialGreenBisetFunctor.{u} n).indMap H
        (HMul.hMul (α := SimplicialBurnside n H) (β := SimplicialBurnside n H)
          (γ := SimplicialBurnside n H)
          ((simplicialGreenBisetFunctor.{u} n).resMap H b) a) := by
  simp only [BurnsideRing.BisetFunctor.indMap_def, BurnsideRing.indBiset_def,
    BurnsideRing.BisetFunctor.resMap_def, BurnsideRing.resBiset_def]
  exact simplicialBurnside_right_frobenius n H.subtype a b

end GreenBisetStructure

/-! ### Green biset functor morphisms $d_{j+1}$ and $s_i$ and simplicial identities -/

section SimplicialGreenMorphisms

private lemma externalMul_nat_pi {m r : ℕ}
    (f : ∀ {K : Type u} [Group K] [Finite K],
      SimplicialBurnside m K →+ SimplicialBurnside r K)
    (hpi : ∀ {G H : Type u} [Group G] [Finite G] [Group H] [Finite H]
      (X : SimplicialGSet m G) (Y : SimplicialGSet m H),
      f (pi (extProdSimplex X Y)) = simplicialExternalMul r G H (f (pi X)) (f (pi Y)))
    {G H : Type u} [Group G] [Finite G] [Group H] [Finite H]
    (a : SimplicialBurnside m G) (b : SimplicialBurnside m H) :
    f (simplicialExternalMul m G H a b) = simplicialExternalMul r G H (f a) (f b) := by
  induction a, b using simplicialExternalMul_ind_pi with
  | haddL _ _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hnegL _ _ ha => simp only [map_neg, LinearMap.neg_apply, ha]
  | hzeroL _ => simp only [map_zero, LinearMap.zero_apply]
  | haddR _ _ _ hb₁ hb₂ => simp only [map_add, hb₁, hb₂]
  | hnegR _ _ hb => simp only [map_neg, hb]
  | hzeroR _ => simp only [map_zero]
  | hpi X Y => simpa only [simplicialExternalMul_pi_pi] using hpi X Y

/-- Face morphism $d_{j+1} : B_{n+1} \to B_n$ of Green biset functors over $\mathbb{Z}$. -/
noncomputable def faceGreenHom (n : ℕ) (j : Fin (n + 1)) :
    simplicialGreenBisetFunctor.{u} (n + 1) ⟶ simplicialGreenBisetFunctor.{u} n where
  toHom := faceBisetHom.{u} n j
  map_mul := @fun G H _ _ _ _ a b ↦ by
    change (faceBisetHom.{u} n j).app (G × H) (simplicialExternalMul (n + 1) G H a b) =
      simplicialExternalMul n G H ((faceBisetHom.{u} n j).app G a) ((faceBisetHom.{u} n j).app H b)
    rw [faceBisetHom_app, faceBisetHom_app, faceBisetHom_app]
    exact externalMul_nat_pi (fun {K} _ _ ↦ faceHom (n := n) (G := K) j)
      (fun X Y ↦ by simp only [faceHom_pi, simplicialExternalMul_pi_pi]; rfl) a b
  map_one := by
    change (faceBisetHom.{u} n j).app PUnit.{u + 1} (1 : SimplicialBurnside (n + 1) PUnit.{u + 1}) =
      (1 : SimplicialBurnside n PUnit.{u + 1})
    rw [one_eq_pi_unitSimplex, faceBisetHom_app_pi, one_eq_pi_unitSimplex]; rfl

/-- Component of `faceGreenHom n j` at $G$ agrees with `(faceHom j).toIntLinearMap`. -/
@[simp] lemma faceGreenHom_app (n : ℕ) (j : Fin (n + 1)) (G : Type u) [Group G] [Finite G] :
    (faceGreenHom.{u} n j).app G = (faceHom (n := n) (G := G) j).toIntLinearMap :=
  faceBisetHom_app n j G

/-- The $\mathbb{Z}$-algebra homomorphism induced by `faceGreenHom n j` via `toAlgHom` agrees
pointwise with `faceRingHom j`. -/
theorem faceGreenHom_toAlgHom_eq (n : ℕ) (j : Fin (n + 1)) (G : Type u) [Group G] [Finite G]
    (x : SimplicialBurnside (n + 1) G) :
    (faceGreenHom.{u} n j).toAlgHom G x = faceRingHom (G := G) j x :=
  (GreenBisetFunctor.Hom.toAlgHom_apply (faceGreenHom.{u} n j) G x).trans <| by
    rw [faceGreenHom_app]
    change faceHom (n := n) (G := G) j x = faceRingHom (G := G) j x
    exact (faceRingHom_apply j x).symm

/-- Degeneracy morphism $s_i : B_n \to B_{n+1}$ of Green biset functors over $\mathbb{Z}$. -/
noncomputable def degeneracyGreenHom (n : ℕ) (i : Fin (n + 1)) :
    simplicialGreenBisetFunctor.{u} n ⟶ simplicialGreenBisetFunctor.{u} (n + 1) where
  toHom := degeneracyBisetHom.{u} n i
  map_mul := @fun G H _ _ _ _ a b ↦ by
    change (degeneracyBisetHom.{u} n i).app (G × H) (simplicialExternalMul n G H a b) =
      simplicialExternalMul (n + 1) G H
        ((degeneracyBisetHom.{u} n i).app G a) ((degeneracyBisetHom.{u} n i).app H b)
    rw [degeneracyBisetHom_app, degeneracyBisetHom_app, degeneracyBisetHom_app]
    exact externalMul_nat_pi (fun {K} _ _ ↦ degeneracyHom (n := n) (G := K) i)
      (fun X Y ↦ by simp only [degeneracyHom_pi, simplicialExternalMul_pi_pi]; rfl) a b
  map_one := by
    change (degeneracyBisetHom.{u} n i).app PUnit.{u + 1} (1 : SimplicialBurnside n PUnit.{u + 1}) =
      (1 : SimplicialBurnside (n + 1) PUnit.{u + 1})
    rw [one_eq_pi_unitSimplex, degeneracyBisetHom_app_pi, one_eq_pi_unitSimplex]; rfl

/-- Component of `degeneracyGreenHom n i` at $G$ agrees with `(degeneracyHom i).toIntLinearMap`.
-/
@[simp] lemma degeneracyGreenHom_app (n : ℕ) (i : Fin (n + 1)) (G : Type u) [Group G] [Finite G] :
    (degeneracyGreenHom.{u} n i).app G = (degeneracyHom (n := n) (G := G) i).toIntLinearMap :=
  degeneracyBisetHom_app n i G

/-- The $\mathbb{Z}$-algebra homomorphism induced by `degeneracyGreenHom n i` via `toAlgHom`
agrees pointwise with `degeneracyRingHom i`. -/
theorem degeneracyGreenHom_toAlgHom_eq (n : ℕ) (i : Fin (n + 1)) (G : Type u) [Group G] [Finite G]
    (x : SimplicialBurnside n G) :
    (degeneracyGreenHom.{u} n i).toAlgHom G x = degeneracyRingHom (G := G) i x :=
  (GreenBisetFunctor.Hom.toAlgHom_apply (degeneracyGreenHom.{u} n i) G x).trans <| by
    rw [degeneracyGreenHom_app]
    change degeneracyHom (n := n) (G := G) i x = degeneracyRingHom (G := G) i x
    exact (degeneracyRingHom_apply i x).symm

/-- First simplicial identity on Green biset functor morphisms:
$d_{j+1} \circ d_{i+1} = d_{i+1} \circ d_{j+2}$ for $i \le j$. -/
theorem faceGreenHom_comp_faceGreenHom (n : ℕ) {i j : Fin (n + 1)} (h : i ≤ j) :
    faceGreenHom.{u} (n + 1) i.castSucc ≫ faceGreenHom.{u} n j =
      faceGreenHom.{u} (n + 1) j.succ ≫ faceGreenHom.{u} n i :=
  GreenBisetFunctor.Hom.ext (congrArg BisetFunctor.Hom.app (faceBisetHom_comp_faceBisetHom n h))

/-- Second simplicial identity on Green biset functor morphisms:
$s_i \circ s_j = s_{j+1} \circ s_i$ for $i \le j$. -/
theorem degeneracyGreenHom_comp_degeneracyGreenHom (n : ℕ) {i j : Fin (n + 1)} (h : i ≤ j) :
    degeneracyGreenHom.{u} n j ≫ degeneracyGreenHom.{u} (n + 1) i.castSucc =
      degeneracyGreenHom.{u} n i ≫ degeneracyGreenHom.{u} (n + 1) j.succ :=
  GreenBisetFunctor.Hom.ext
    (congrArg BisetFunctor.Hom.app (degeneracyBisetHom_comp_degeneracyBisetHom n h))

/-- Third simplicial identity on Green biset functor morphisms ($i < j$):
$d_{i+1} \circ s_{j+1} = s_j \circ d_{i+1}$. -/
theorem degeneracyGreenHom_comp_faceGreenHom_of_lt (n : ℕ) {i j : Fin (n + 1)} (h : i < j) :
    degeneracyGreenHom.{u} (n + 1) j.succ ≫ faceGreenHom.{u} (n + 1) i.castSucc =
      faceGreenHom.{u} n i ≫ degeneracyGreenHom.{u} n j :=
  GreenBisetFunctor.Hom.ext
    (congrArg BisetFunctor.Hom.app (degeneracyBisetHom_comp_faceBisetHom_of_lt n h))

/-- Third simplicial identity on Green biset functor morphisms ($i = j$):
$d_{j+1} \circ s_{j+1} = \mathrm{id}$. -/
@[simp] theorem degeneracyGreenHom_comp_faceGreenHom_self (n : ℕ) (j : Fin (n + 1)) :
    degeneracyGreenHom.{u} (n + 1) j.succ ≫ faceGreenHom.{u} (n + 1) j.castSucc =
      𝟙 (simplicialGreenBisetFunctor.{u} (n + 1)) :=
  GreenBisetFunctor.Hom.ext
    (congrArg BisetFunctor.Hom.app (degeneracyBisetHom_comp_faceBisetHom_self n j))

/-- Third simplicial identity on Green biset functor morphisms ($i = j + 1$):
$d_{j+1} \circ s_j = \mathrm{id}$. -/
@[simp] theorem degeneracyGreenHom_comp_faceGreenHom_succ (n : ℕ) (j : Fin (n + 1)) :
    degeneracyGreenHom.{u} n j ≫ faceGreenHom.{u} n j =
      𝟙 (simplicialGreenBisetFunctor.{u} n) :=
  GreenBisetFunctor.Hom.ext
    (congrArg BisetFunctor.Hom.app (degeneracyBisetHom_comp_faceBisetHom_succ n j))

/-- Third simplicial identity on Green biset functor morphisms ($j \le i$):
$d_{i+2} \circ s_j = s_j \circ d_{i+1}$. -/
theorem degeneracyGreenHom_comp_faceGreenHom_of_gt (n : ℕ) {i j : Fin (n + 1)} (h : j ≤ i) :
    degeneracyGreenHom.{u} (n + 1) j.castSucc ≫ faceGreenHom.{u} (n + 1) i.succ =
      faceGreenHom.{u} n i ≫ degeneracyGreenHom.{u} n j :=
  GreenBisetFunctor.Hom.ext
    (congrArg BisetFunctor.Hom.app (degeneracyBisetHom_comp_faceBisetHom_of_gt n h))

end SimplicialGreenMorphisms

/-! ### Green $\mathcal{D}$-biset functor structure for a replete class $\mathcal{D}$ -/

section RepleteGreenMorphisms

/-- The simplicial Burnside Green $\mathcal{D}$-biset functor $G \mapsto B_n(G)$ over
$\mathbb{Z}$ for any replete group class $\mathcal{D}$. -/
@[expose] noncomputable def simplicialDGreenBisetFunctor (D : RepleteGroupClass.{u}) (n : ℕ) :
    DGreenBisetFunctor.{0, u, u + 1} D ℤ :=
  (simplicialGreenBisetFunctor.{u} n).restrict D

/-- Romero internal ring multiplication on `simplicialDGreenBisetFunctor D n |>.toRomero` agrees
with `SimplicialBurnside n G`. -/
theorem simplicialDGreenBisetFunctor_toRomero_mul (D : RepleteGroupClass.{u}) (n : ℕ)
    {G : Type u} [Group G] [Finite G] (hG : D.mem G) (a b : SimplicialBurnside n G) :
    @HMul.hMul (SimplicialBurnside n G) (SimplicialBurnside n G) (SimplicialBurnside n G)
        (@instHMul _ ((simplicialDGreenBisetFunctor.{u} D n).toRomero.ring G hG).toMul) a b =
      (a * b : SimplicialBurnside n G) :=
  (BurnsideRing.dToRomero_mul_eq (simplicialDGreenBisetFunctor.{u} D n) a b).trans <|
    (BurnsideRing.toRomero_mul_eq (simplicialGreenBisetFunctor.{u} n) a b).symm.trans
      (simplicialGreenBisetFunctor_toRomero_mul n a b)

/-- Romero internal ring identity on `simplicialDGreenBisetFunctor D n |>.toRomero` agrees with
`(1 : SimplicialBurnside n G)`. -/
theorem simplicialDGreenBisetFunctor_toRomero_one (D : RepleteGroupClass.{u}) (n : ℕ)
    (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    @OfNat.ofNat (SimplicialBurnside n G) 1
        (@One.toOfNat1 _ ((simplicialDGreenBisetFunctor.{u} D n).toRomero.ring G hG).toOne) =
      (1 : SimplicialBurnside n G) :=
  (BurnsideRing.dToRomero_one_eq (simplicialDGreenBisetFunctor.{u} D n) G hG).trans <|
    (BurnsideRing.toRomero_one_eq (simplicialGreenBisetFunctor.{u} n) G).symm.trans
      (simplicialGreenBisetFunctor_toRomero_one n G)

/-- Face morphism $d_{j+1} : B_{n+1} \to B_n$ of Green $\mathcal{D}$-biset functors. -/
noncomputable def faceDGreenHom (D : RepleteGroupClass.{u}) (n : ℕ) (j : Fin (n + 1)) :
    simplicialDGreenBisetFunctor.{u} D (n + 1) ⟶ simplicialDGreenBisetFunctor.{u} D n :=
  GreenBisetFunctor.Hom.restrict (faceGreenHom.{u} n j) D

@[simp] lemma faceDGreenHom_app (D : RepleteGroupClass.{u}) (n : ℕ) (j : Fin (n + 1))
    (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    (faceDGreenHom.{u} D n j).app G hG = (faceHom (n := n) (G := G) j).toIntLinearMap :=
  faceGreenHom_app n j G

theorem faceDGreenHom_toAlgHom_eq (D : RepleteGroupClass.{u}) (n : ℕ) (j : Fin (n + 1))
    (G : Type u) [Group G] [Finite G] (hG : D.mem G) (x : SimplicialBurnside (n + 1) G) :
    (faceDGreenHom.{u} D n j).toAlgHom G hG x = faceRingHom (G := G) j x :=
  (DGreenBisetFunctor.Hom.toAlgHom_apply (faceDGreenHom.{u} D n j) G hG x).trans <|
    (GreenBisetFunctor.Hom.toAlgHom_apply (faceGreenHom.{u} n j) G x).symm.trans
      (faceGreenHom_toAlgHom_eq n j G x)

/-- Degeneracy morphism $s_i : B_n \to B_{n+1}$ of Green $\mathcal{D}$-biset functors. -/
noncomputable def degeneracyDGreenHom (D : RepleteGroupClass.{u}) (n : ℕ) (i : Fin (n + 1)) :
    simplicialDGreenBisetFunctor.{u} D n ⟶ simplicialDGreenBisetFunctor.{u} D (n + 1) :=
  GreenBisetFunctor.Hom.restrict (degeneracyGreenHom.{u} n i) D

@[simp] lemma degeneracyDGreenHom_app (D : RepleteGroupClass.{u}) (n : ℕ) (i : Fin (n + 1))
    (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    (degeneracyDGreenHom.{u} D n i).app G hG =
      (degeneracyHom (n := n) (G := G) i).toIntLinearMap :=
  degeneracyGreenHom_app n i G

theorem degeneracyDGreenHom_toAlgHom_eq (D : RepleteGroupClass.{u}) (n : ℕ) (i : Fin (n + 1))
    (G : Type u) [Group G] [Finite G] (hG : D.mem G) (x : SimplicialBurnside n G) :
    (degeneracyDGreenHom.{u} D n i).toAlgHom G hG x = degeneracyRingHom (G := G) i x :=
  (DGreenBisetFunctor.Hom.toAlgHom_apply (degeneracyDGreenHom.{u} D n i) G hG x).trans <|
    (GreenBisetFunctor.Hom.toAlgHom_apply (degeneracyGreenHom.{u} n i) G x).symm.trans
      (degeneracyGreenHom_toAlgHom_eq n i G x)

theorem faceDGreenHom_comp_faceDGreenHom (D : RepleteGroupClass.{u}) (n : ℕ)
    {i j : Fin (n + 1)} (h : i ≤ j) :
    faceDGreenHom.{u} D (n + 1) i.castSucc ≫ faceDGreenHom.{u} D n j =
      faceDGreenHom.{u} D (n + 1) j.succ ≫ faceDGreenHom.{u} D n i :=
  congrArg (GreenBisetFunctor.Hom.restrict · D) (faceGreenHom_comp_faceGreenHom n h)

theorem degeneracyDGreenHom_comp_degeneracyDGreenHom (D : RepleteGroupClass.{u}) (n : ℕ)
    {i j : Fin (n + 1)} (h : i ≤ j) :
    degeneracyDGreenHom.{u} D n j ≫ degeneracyDGreenHom.{u} D (n + 1) i.castSucc =
      degeneracyDGreenHom.{u} D n i ≫ degeneracyDGreenHom.{u} D (n + 1) j.succ :=
  congrArg (GreenBisetFunctor.Hom.restrict · D) (degeneracyGreenHom_comp_degeneracyGreenHom n h)

theorem degeneracyDGreenHom_comp_faceDGreenHom_of_lt (D : RepleteGroupClass.{u}) (n : ℕ)
    {i j : Fin (n + 1)} (h : i < j) :
    degeneracyDGreenHom.{u} D (n + 1) j.succ ≫ faceDGreenHom.{u} D (n + 1) i.castSucc =
      faceDGreenHom.{u} D n i ≫ degeneracyDGreenHom.{u} D n j :=
  congrArg (GreenBisetFunctor.Hom.restrict · D) (degeneracyGreenHom_comp_faceGreenHom_of_lt n h)

@[simp] theorem degeneracyDGreenHom_comp_faceDGreenHom_self (D : RepleteGroupClass.{u}) (n : ℕ)
    (j : Fin (n + 1)) :
    degeneracyDGreenHom.{u} D (n + 1) j.succ ≫ faceDGreenHom.{u} D (n + 1) j.castSucc =
      𝟙 (simplicialDGreenBisetFunctor.{u} D (n + 1)) :=
  congrArg (GreenBisetFunctor.Hom.restrict · D) (degeneracyGreenHom_comp_faceGreenHom_self n j)

@[simp] theorem degeneracyDGreenHom_comp_faceDGreenHom_succ (D : RepleteGroupClass.{u}) (n : ℕ)
    (j : Fin (n + 1)) :
    degeneracyDGreenHom.{u} D n j ≫ faceDGreenHom.{u} D n j =
      𝟙 (simplicialDGreenBisetFunctor.{u} D n) :=
  congrArg (GreenBisetFunctor.Hom.restrict · D) (degeneracyGreenHom_comp_faceGreenHom_succ n j)

theorem degeneracyDGreenHom_comp_faceDGreenHom_of_gt (D : RepleteGroupClass.{u}) (n : ℕ)
    {i j : Fin (n + 1)} (h : j ≤ i) :
    degeneracyDGreenHom.{u} D (n + 1) j.castSucc ≫ faceDGreenHom.{u} D (n + 1) i.succ =
      faceDGreenHom.{u} D n i ≫ degeneracyDGreenHom.{u} D n j :=
  congrArg (GreenBisetFunctor.Hom.restrict · D) (degeneracyGreenHom_comp_faceGreenHom_of_gt n h)

end RepleteGreenMorphisms

end Papers.arxiv_2109_12620

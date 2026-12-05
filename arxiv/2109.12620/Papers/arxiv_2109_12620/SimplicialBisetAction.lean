module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Tounkara, "Simplicial Burnside
   ring", arXiv:2109.12620, https://arxiv.org/abs/2109.12620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.BurnsideRing.GreenBisetFunctor
public import Papers.arxiv_2109_12620.GrothendieckGroup

import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Biset Functor Structure on the Simplicial Burnside Group $B_n(G)$

Formalizes biset-functoriality of $G \mapsto B_n(G)$ (`simplicialBisetFunctor`, Proposition 6.4)
and naturality of face and degeneracy morphisms (`faceBisetHom`, `degeneracyBisetHom`,
Proposition 6.5) from Section 6 (L1043–1061, L1067–1073) of Ibrahima Tounkara,
*Simplicial Burnside ring* (`arXiv:2109.12620`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_12620.bisetSimplexFunctor`,
  `Papers.arxiv_2109_12620.bisetSimplexObjEquiv`
- `Papers.arxiv_2109_12620.IsDecompTriple.bisetSimplex`,
  `Papers.arxiv_2109_12620.bisetSimplexHom`
- `Papers.arxiv_2109_12620.simplicialBisetMap`,
  `Papers.arxiv_2109_12620.simplicialBisetFunctor`,
  `Papers.arxiv_2109_12620.simplicialDBisetFunctor`
- `Papers.arxiv_2109_12620.faceBisetHom`, `Papers.arxiv_2109_12620.degeneracyBisetHom`,
  `Papers.arxiv_2109_12620.faceDBisetHom`, `Papers.arxiv_2109_12620.degeneracyDBisetHom`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_12620

open CategoryTheory
open BurnsideRing (BisetGroup BisetFunctor)
open scoped Pointwise

universe u

private lemma action_hom_ext {G : Type u} [Group G] {A B : Action FintypeCat.{u} G}
    {f g : A ⟶ B} (h : ∀ x : A.V, f.hom x = g.hom x) : f = g :=
  Action.hom_ext _ _ (FintypeCat.hom_ext _ _ h)

private lemma action_hom_smul {G : Type u} [Group G] {A B : Action FintypeCat.{u} G}
    (φ : A ⟶ B) (g : G) (a : A.V) : φ.hom (g • a) = g • φ.hom a :=
  ConcreteCategory.congr_hom (φ.comm g) a

private lemma natTrans_ext_val {n : ℕ} {G : Type u} [Group G] {X Y : SimplicialGSet n G}
    {α β : X ⟶ Y} (h : ∀ i (x : (X.obj i).V), (α.app i).hom x = (β.app i).hom x) : α = β :=
  NatTrans.ext (funext fun i ↦ action_hom_ext (h i))

private lemma linearMap_sum_apply {ι M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module ℤ M] [Module ℤ N] (s : Finset ι) (f : ι → M →ₗ[ℤ] N) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction_on <;> simp_all

private def amalgamatedLift {G U V α : Type*} [Group G] [MulAction Gᵐᵒᵖ U] [MulAction G V]
    (f : U × V → α) (hf : ∀ a b, MulAction.AmalgamatedBisetRel G U V a b → f a = f b)
    (q : MulAction.AmalgamatedBiset G U V) : α := Quotient.lift f (fun _ _ h ↦ hf _ _ h) q

private lemma amalgamatedLift_mk {G U V α : Type*} [Group G] [MulAction Gᵐᵒᵖ U] [MulAction G V]
    (f : U × V → α) (hf : ∀ a b, MulAction.AmalgamatedBisetRel G U V a b → f a = f b)
    (u : U) (v : V) : amalgamatedLift f hf (MulAction.AmalgamatedBiset.mk G u v) = f (u, v) := rfl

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

/-! ### Amalgamated biset action $I_U : \mathcal{C}_n^G \to \mathcal{C}_n^H$ -/

private noncomputable def bisetSimplexObj (H G : Type u) [Group H] [Group G] (U : Type u)
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    (A : Action FintypeCat.{u} G) : Action FintypeCat.{u} H :=
  let _ : Finite (MulAction.AmalgamatedBiset G U A.V) := Quotient.finite _
  let _ : Fintype (MulAction.AmalgamatedBiset G U A.V) := by classical exact Fintype.ofFinite _
  Action.FintypeCat.ofMulAction H (FintypeCat.of (MulAction.AmalgamatedBiset G U A.V))

private noncomputable def bisetSimplexObjMap (H G : Type u) [Group H] [Group G] (U : Type u)
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    {A B : Action FintypeCat.{u} G} (φ : A ⟶ B) :
    bisetSimplexObj H G U A ⟶ bisetSimplexObj H G U B :=
  { hom := FintypeCat.homMk <| amalgamatedLift
      (fun p : U × A.V ↦ MulAction.AmalgamatedBiset.mk G p.1 (φ.hom p.2))
      fun _ _ ⟨g, hg1, hg2⟩ ↦ (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr
        ⟨g, hg1, by dsimp; rw [hg2, action_hom_smul]⟩
    comm := fun _ ↦ FintypeCat.hom_ext _ _ <| MulAction.AmalgamatedBiset.ind fun _ _ ↦ rfl }

/-- The amalgamated biset functor $I_U : \mathcal{C}_n^G \to \mathcal{C}_n^H$ sending an
$(n, G)$-simplex $X$ to $U \times_G X$. -/
noncomputable def bisetSimplexFunctor (n : ℕ) (H G : Type u) [Group H] [Group G] (U : Type u)
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U] :
    SimplicialGSet n G ⥤ SimplicialGSet n H where
  obj X := { obj := fun i ↦ bisetSimplexObj H G U (X.obj i)
             map := fun f ↦ bisetSimplexObjMap H G U (X.map f)
             map_id := fun i ↦ by rw [X.map_id]; exact action_hom_ext <|
               MulAction.AmalgamatedBiset.ind fun _ _ ↦ rfl
             map_comp := fun f g ↦ by rw [X.map_comp]; exact action_hom_ext <|
               MulAction.AmalgamatedBiset.ind fun _ _ ↦ rfl }
  map φ := { app := fun i ↦ bisetSimplexObjMap H G U (φ.app i)
             naturality := fun _ _ f ↦ action_hom_ext <| MulAction.AmalgamatedBiset.ind fun u x ↦
               congrArg (MulAction.AmalgamatedBiset.mk G u)
                 (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (φ.naturality f)) x) }
  map_id _ := natTrans_ext_val fun _ ↦ MulAction.AmalgamatedBiset.ind fun _ _ ↦ rfl
  map_comp _ _ := natTrans_ext_val fun _ ↦ MulAction.AmalgamatedBiset.ind fun _ _ ↦ rfl

/-- Canonical levelwise equivalence `(((bisetSimplexFunctor n H G U).obj X).obj i).V ≃
MulAction.AmalgamatedBiset G U (X.obj i).V`. -/
noncomputable def bisetSimplexObjEquiv (n : ℕ) (H G : Type u) [Group H] [Group G] (U : Type u)
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    (X : SimplicialGSet n G) (i : Fin (n + 1)) :
    (((bisetSimplexFunctor n H G U).obj X).obj i).V ≃ MulAction.AmalgamatedBiset G U (X.obj i).V :=
  ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma bisetSimplexObj_ind {n : ℕ} {H G : Type u} [Group H] [Group G] {U : Type u}
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    {X : SimplicialGSet n G} {i : Fin (n + 1)}
    {motive : (((bisetSimplexFunctor n H G U).obj X).obj i).V → Prop}
    (mk : ∀ u x, motive ((bisetSimplexObjEquiv n H G U X i).symm
      (MulAction.AmalgamatedBiset.mk G u x)))
    (z : (((bisetSimplexFunctor n H G U).obj X).obj i).V) : motive z := by
  obtain ⟨q, rfl⟩ := (bisetSimplexObjEquiv n H G U X i).symm.surjective z
  exact MulAction.AmalgamatedBiset.ind mk q

@[simp] lemma bisetSimplexObjEquiv_smul (n : ℕ) (H G : Type u) [Group H] [Group G] (U : Type u)
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    (X : SimplicialGSet n G) (i : Fin (n + 1)) (h : H) (z) :
    bisetSimplexObjEquiv n H G U X i (h • z) = h • bisetSimplexObjEquiv n H G U X i z :=
  MulAction.AmalgamatedBiset.ind (fun _ _ ↦ rfl) z

@[simp] lemma bisetSimplexObjEquiv_symm_smul (n : ℕ) (H G : Type u) [Group H] [Group G]
    (U : Type u) [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    (X : SimplicialGSet n G) (i : Fin (n + 1)) (h : H) (q) :
    (bisetSimplexObjEquiv n H G U X i).symm (h • q) =
      h • (bisetSimplexObjEquiv n H G U X i).symm q :=
  MulAction.AmalgamatedBiset.ind (fun _ _ ↦ rfl) q

@[simp] lemma bisetSimplexObjEquiv_map_symm_mk (n : ℕ) (H G : Type u) [Group H] [Group G]
    (U : Type u) [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    (X : SimplicialGSet n G) {i j : Fin (n + 1)} (f : i ⟶ j) (u : U) (x : (X.obj i).V) :
    (((bisetSimplexFunctor n H G U).obj X).map f).hom ((bisetSimplexObjEquiv n H G U X i).symm
        (MulAction.AmalgamatedBiset.mk G u x)) =
      (bisetSimplexObjEquiv n H G U X j).symm
        (MulAction.AmalgamatedBiset.mk G u ((X.map f).hom x)) := by rfl

@[simp] lemma bisetSimplexObjEquiv_hom_symm_mk (n : ℕ) (H G : Type u) [Group H] [Group G]
    (U : Type u) [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    {X Y : SimplicialGSet n G} (φ : X ⟶ Y) (i : Fin (n + 1)) (u : U) (x : (X.obj i).V) :
    (((bisetSimplexFunctor n H G U).map φ).app i).hom ((bisetSimplexObjEquiv n H G U X i).symm
        (MulAction.AmalgamatedBiset.mk G u x)) =
      (bisetSimplexObjEquiv n H G U Y i).symm
        (MulAction.AmalgamatedBiset.mk G u ((φ.app i).hom x)) := by rfl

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

/-! ### Preservation of $\Gamma$ and descent to $B_n(G) \to_+ B_n(H)$ -/

section AmalgamatedSubset

variable {n : ℕ} (H G : Type u) [Group H] [Group G] (U : Type u)
  [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]

private noncomputable def amalgamatedSubset (X : SimplicialGSet n G) (i : Fin (n + 1))
    (S : Set (X.obj i).V) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) :
    Set (((bisetSimplexFunctor n H G U).obj X).obj i).V :=
  { z | amalgamatedLift (fun ux : U × (X.obj i).V ↦ ux.2 ∈ S) (fun ⟨_, x₁⟩ ⟨_, _⟩ ⟨g, _, hx⟩ ↦
      propext (by rw [hx]; exact ⟨fun h ↦ hS g⁻¹ x₁ h, fun hg ↦ by simpa using hS g (g⁻¹ • x₁) hg⟩))
      (bisetSimplexObjEquiv n H G U X i z) }

private lemma mem_amalgamatedSubset_symm_mk (X : SimplicialGSet n G) (i : Fin (n + 1))
    (S : Set (X.obj i).V) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (u : U) (x : (X.obj i).V) :
    (bisetSimplexObjEquiv n H G U X i).symm (MulAction.AmalgamatedBiset.mk G u x) ∈
      amalgamatedSubset H G U X i S hS ↔ x ∈ S := by
  dsimp only [amalgamatedSubset, Set.mem_ofPred_eq]; rw [Equiv.apply_symm_apply, amalgamatedLift_mk]

private lemma amalgamatedSubset_smul (X : SimplicialGSet n G) (i : Fin (n + 1))
    (S : Set (X.obj i).V) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (h : H)
    (z : (((bisetSimplexFunctor n H G U).obj X).obj i).V)
    (hz : z ∈ amalgamatedSubset H G U X i S hS) : h • z ∈ amalgamatedSubset H G U X i S hS := by
  induction z using bisetSimplexObj_ind with | mk u x =>
  rw [← bisetSimplexObjEquiv_symm_smul, MulAction.AmalgamatedBiset.left_smul_mk,
    mem_amalgamatedSubset_symm_mk]
  exact (mem_amalgamatedSubset_symm_mk H G U X i S hS u x).mp hz

private lemma isCompl_amalgamatedSubset (X : SimplicialGSet n G) (i : Fin (n + 1))
    {S T : Set (X.obj i).V} (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (hT : ∀ g : G, ∀ x ∈ T, g • x ∈ T)
    (hc : IsCompl S T) :
    IsCompl (amalgamatedSubset H G U X i S hS) (amalgamatedSubset H G U X i T hT) := by
  refine ⟨Set.disjoint_iff.mpr fun z ⟨hzS, hzT⟩ ↦ ?_,
    codisjoint_iff.mpr (Set.top_eq_univ ▸ Set.eq_univ_iff_forall.mpr fun z ↦ ?_)⟩
  · induction z using bisetSimplexObj_ind with | mk u x =>
    rw [mem_amalgamatedSubset_symm_mk] at hzS hzT; exact Set.disjoint_iff.mp hc.disjoint ⟨hzS, hzT⟩
  · induction z using bisetSimplexObj_ind with | mk u x =>
    rcases (show x ∈ S ∪ T from (Set.top_eq_univ ▸ hc.codisjoint.eq_top) ▸ Set.mem_univ _)
      with hx | hx
    · exact Or.inl ((mem_amalgamatedSubset_symm_mk H G U X i S hS u x).mpr hx)
    · exact Or.inr ((mem_amalgamatedSubset_symm_mk H G U X i T hT u x).mpr hx)

private noncomputable def bisetPullbackIso (X : SimplicialGSet n G) (i : Fin (n + 1))
    (S : Set (X.obj i).V) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) :
    (bisetSimplexFunctor n H G U).obj (pullbackSimplex X i S hS) ≅
      pullbackSimplex ((bisetSimplexFunctor n H G U).obj X) i
        (amalgamatedSubset H G U X i S hS) (amalgamatedSubset_smul H G U X i S hS) := by
  let IX := (bisetSimplexFunctor n H G U).obj X
  let S' := amalgamatedSubset H G U X i S hS; let hS' := amalgamatedSubset_smul H G U X i S hS
  let φ := (bisetSimplexFunctor n H G U).map (pullbackSimplexIncl X i S hS)
  have hφ : ∀ w, (φ.app i).hom w ∈ S' := fun w ↦ by
    induction w using bisetSimplexObj_ind with | mk u y =>
    dsimp only [φ]; rw [bisetSimplexObjEquiv_hom_symm_mk, pullbackSimplexIncl_app_hom,
      mem_amalgamatedSubset_symm_mk]
    have hy := mem_pullbackPred_iff.mp (pullbackSimplexObjEquiv X i S hS i y).2 le_rfl
    rwa [show homOfLE (le_refl i) = 𝟙 i from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id] at hy
  let lift := pullbackSimplexLift i S' hS' φ hφ
  refine isoOfEquiv (fun j ↦ Equiv.ofBijective (lift.app j).hom ⟨fun w₁ w₂ hw ↦ ?_, fun z ↦ ?_⟩)
    (fun j h ↦ action_hom_smul (lift.app j) h) fun {_ _} ψ x ↦ by
      change ((((bisetSimplexFunctor n H G U).obj (pullbackSimplex X i S hS)).map ψ) ≫
        lift.app _).hom x = (lift.app _ ≫ (pullbackSimplex IX i S' hS').map ψ).hom x
      exact ConcreteCategory.congr_hom (congrArg Action.Hom.hom (lift.naturality ψ)) x
  · have hval := pullbackSimplexLift_app_hom_val i S' hS' φ hφ j
    have hφeq : (φ.app j).hom w₁ = (φ.app j).hom w₂ := by
      change (lift.app j).hom w₁ = (lift.app j).hom w₂ at hw; rw [← hval w₁, hw, hval w₂]
    induction w₁ using bisetSimplexObj_ind with | mk u₁ y₁ =>
    induction w₂ using bisetSimplexObj_ind with | mk u₂ y₂ =>
    dsimp only [φ] at hφeq; simp only [bisetSimplexObjEquiv_hom_symm_mk,
      pullbackSimplexIncl_app_hom] at hφeq
    rcases (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mp
      ((bisetSimplexObjEquiv n H G U X j).symm.injective hφeq) with ⟨g, hu, hx⟩
    exact congrArg (bisetSimplexObjEquiv n H G U (pullbackSimplex X i S hS) j).symm
      ((MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨g, hu,
        (pullbackSimplexObjEquiv X i S hS j).injective <| Subtype.ext <| by
          rw [pullbackSimplexObjEquiv_smul]; exact hx⟩)
  · obtain ⟨q, hq⟩ := (bisetSimplexObjEquiv n H G U X j).symm.surjective
      (pullbackSimplexObjEquiv IX i S' hS' j z).1
    induction q using MulAction.AmalgamatedBiset.ind with | mk u x =>
    have hx : x ∈ pullbackPred X i S j := mem_pullbackPred_iff.mpr fun hji ↦ by
      have hz := mem_pullbackPred_iff.mp (pullbackSimplexObjEquiv IX i S' hS' j z).2 hji
      change (IX.map (homOfLE hji)).hom (pullbackSimplexObjEquiv IX i S' hS' j z).1 ∈ S' at hz
      rwa [← hq, bisetSimplexObjEquiv_map_symm_mk, mem_amalgamatedSubset_symm_mk] at hz
    refine ⟨(bisetSimplexObjEquiv n H G U (pullbackSimplex X i S hS) j).symm
      (MulAction.AmalgamatedBiset.mk G u ((pullbackSimplexObjEquiv X i S hS j).symm ⟨x, hx⟩)), ?_⟩
    apply (pullbackSimplexObjEquiv IX i S' hS' j).injective; apply Subtype.ext
    rw [show (lift.app j).hom _ = _ from rfl, pullbackSimplexLift_app_hom_val]
    dsimp only [φ]; rw [bisetSimplexObjEquiv_hom_symm_mk, pullbackSimplexIncl_app_hom,
      Equiv.apply_symm_apply, hq]

end AmalgamatedSubset

/-- The amalgamated functor $I_U$ preserves decomposition triples in $\Gamma$. -/
theorem IsDecompTriple.bisetSimplex {n : ℕ} (H : Type u) {G : Type u} [Group H] [Group G]
    (U : Type u) [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    {X A B : SimplicialGSet n G} (h : IsDecompTriple X A B) :
    IsDecompTriple ((bisetSimplexFunctor n H G U).obj X) ((bisetSimplexFunctor n H G U).obj A)
      ((bisetSimplexFunctor n H G U).obj B) := by
  rcases isDecompTriple_iff.mp h with ⟨i, S, T, hAt⟩
  rcases isDecompAt_iff.mp hAt with ⟨hS, hT, hc, ⟨eA⟩, ⟨eB⟩⟩
  exact isDecompTriple_iff.mpr ⟨i, amalgamatedSubset H G U X i S hS,
    amalgamatedSubset H G U X i T hT, isDecompAt_iff.mpr
      ⟨amalgamatedSubset_smul H G U X i S hS, amalgamatedSubset_smul H G U X i T hT,
        isCompl_amalgamatedSubset H G U X i hS hT hc,
        ⟨((bisetSimplexFunctor n H G U).mapIso eA).trans (bisetPullbackIso H G U X i S hS)⟩,
        ⟨((bisetSimplexFunctor n H G U).mapIso eB).trans (bisetPullbackIso H G U X i T hT)⟩⟩⟩

/-- Additive homomorphism $B_n(U) : B_n(G) \to_+ B_n(H)$ induced by the biset $U$. -/
noncomputable def bisetSimplexHom (n : ℕ) (H G : Type u) [Group H] [Group G] (U : Type u)
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U] :
    SimplicialBurnside n G →+ SimplicialBurnside n H :=
  liftAddMonoidHom (fun X ↦ pi ((bisetSimplexFunctor n H G U).obj X))
    (fun ⟨e⟩ ↦ pi_of_iso ⟨(bisetSimplexFunctor n H G U).mapIso e⟩)
    (fun h ↦ pi_eq_add_of_isDecompTriple (h.bisetSimplex H U))

lemma bisetSimplexHom_def (n : ℕ) (H G : Type u) [Group H] [Group G] (U : Type u)
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U] :
    bisetSimplexHom n H G U = liftAddMonoidHom (fun X ↦ pi ((bisetSimplexFunctor n H G U).obj X))
      (fun ⟨e⟩ ↦ pi_of_iso ⟨(bisetSimplexFunctor n H G U).mapIso e⟩)
      (fun h ↦ pi_eq_add_of_isDecompTriple (h.bisetSimplex H U)) := by rfl

@[simp] lemma bisetSimplexHom_pi (n : ℕ) (H G : Type u) [Group H] [Group G] (U : Type u)
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    (X : SimplicialGSet n G) :
    bisetSimplexHom n H G U (pi X) = pi ((bisetSimplexFunctor n H G U).obj X) := by
  rw [bisetSimplexHom_def, liftAddMonoidHom_pi]

/-! ### Biset functor axioms and `simplicialBisetFunctor` (Proposition 6.4) -/

private noncomputable def amalgamatedCongr {G U₁ U₂ V₁ V₂ : Type*} [Group G] [MulAction Gᵐᵒᵖ U₁]
    [MulAction Gᵐᵒᵖ U₂] [MulAction G V₁] [MulAction G V₂] (eU : U₁ ≃ U₂)
    (heU : ∀ (g : G) (u : U₁), eU (MulOpposite.op g • u) = MulOpposite.op g • eU u)
    (eV : V₁ ≃ V₂) (heV : ∀ (g : G) (v : V₁), eV (g • v) = g • eV v) :
    MulAction.AmalgamatedBiset G U₁ V₁ ≃ MulAction.AmalgamatedBiset G U₂ V₂ where
  toFun := amalgamatedLift (fun p ↦ MulAction.AmalgamatedBiset.mk G (eU p.1) (eV p.2))
    fun ⟨_, _⟩ ⟨_, _⟩ ⟨g, hg1, hg2⟩ ↦ (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr
      ⟨g, by rw [hg1, heU], by rw [hg2, heV]⟩
  invFun := amalgamatedLift (fun p ↦ MulAction.AmalgamatedBiset.mk G (eU.symm p.1) (eV.symm p.2))
    fun ⟨_, _⟩ ⟨_, _⟩ ⟨g, hg1, hg2⟩ ↦ (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr
      ⟨g, by rw [hg1]; exact eU.injective (by simp [heU]),
        by rw [hg2]; exact eV.injective (by simp [heV])⟩
  left_inv := MulAction.AmalgamatedBiset.ind fun _ _ ↦ by simp [amalgamatedLift_mk]
  right_inv := MulAction.AmalgamatedBiset.ind fun _ _ ↦ by simp [amalgamatedLift_mk]

private lemma amalgamatedCongr_mk {G U₁ U₂ V₁ V₂ : Type*} [Group G] [MulAction Gᵐᵒᵖ U₁]
    [MulAction Gᵐᵒᵖ U₂] [MulAction G V₁] [MulAction G V₂] (eU : U₁ ≃ U₂)
    {heU : ∀ (g : G) (u : U₁), eU (MulOpposite.op g • u) = MulOpposite.op g • eU u}
    (eV : V₁ ≃ V₂) {heV : ∀ (g : G) (v : V₁), eV (g • v) = g • eV v} (u : U₁) (v : V₁) :
    amalgamatedCongr eU heU eV heV (MulAction.AmalgamatedBiset.mk G u v) =
      MulAction.AmalgamatedBiset.mk G (eU u) (eV v) := rfl

private lemma refl_smul {G V : Type*} [SMul G V] (g : G) (v : V) :
    (Equiv.refl V) (g • v) = g • (Equiv.refl V) v := by rfl

private noncomputable def amalgamatedSumEquiv {G U₁ U₂ V : Type*} [Group G] [MulAction Gᵐᵒᵖ U₁]
    [MulAction Gᵐᵒᵖ U₂] [MulAction G V] :
    MulAction.AmalgamatedBiset G U₁ V ⊕ MulAction.AmalgamatedBiset G U₂ V ≃
      MulAction.AmalgamatedBiset G (U₁ ⊕ U₂) V where
  toFun := Sum.elim
    (amalgamatedLift (fun p : U₁ × V ↦ MulAction.AmalgamatedBiset.mk G (Sum.inl p.1) p.2)
      fun _ _ ⟨g, hg1, hg2⟩ ↦ (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr
        ⟨g, by rw [hg1]; rfl, hg2⟩)
    (amalgamatedLift (fun p : U₂ × V ↦ MulAction.AmalgamatedBiset.mk G (Sum.inr p.1) p.2)
      fun _ _ ⟨g, hg1, hg2⟩ ↦ (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr
        ⟨g, by rw [hg1]; rfl, hg2⟩)
  invFun := amalgamatedLift (fun p : (U₁ ⊕ U₂) × V ↦ p.1.elim
      (fun u₁ ↦ Sum.inl (MulAction.AmalgamatedBiset.mk G u₁ p.2))
      (fun u₂ ↦ Sum.inr (MulAction.AmalgamatedBiset.mk G u₂ p.2)))
    fun ⟨u₁, _⟩ ⟨u₂, _⟩ ⟨g, hg1, hg2⟩ ↦ by
      rcases u₁ with u₁ | u₁ <;> rcases u₂ with u₂ | u₂
      · exact congrArg _ ((MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr
          ⟨g, Sum.inl.inj hg1, hg2⟩)
      · simp at hg1
      · simp at hg1
      · exact congrArg _ ((MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr
          ⟨g, Sum.inr.inj hg1, hg2⟩)
  left_inv := by rintro (q | q) <;> induction q using MulAction.AmalgamatedBiset.ind <;> rfl
  right_inv := MulAction.AmalgamatedBiset.ind fun u _ ↦ by rcases u with _ | _ <;> rfl

/-- Isomorphic finite $(H, G)$-bisets induce equal homomorphisms $B_n(G) \to_+ B_n(H)$. -/
theorem bisetSimplexHom_congr (n : ℕ) (H G : Type u) [Group H] [Group G] {U₁ U₂ : Type u}
    [MulAction H U₁] [MulAction Gᵐᵒᵖ U₁] [SMulCommClass H Gᵐᵒᵖ U₁] [Finite U₁]
    [MulAction H U₂] [MulAction Gᵐᵒᵖ U₂] [SMulCommClass H Gᵐᵒᵖ U₂] [Finite U₂]
    (e : U₁ ≃ U₂) (he : MulAction.IsBisetEquiv H G e) :
    bisetSimplexHom n H G U₁ = bisetSimplexHom n H G U₂ := by
  refine ext_pi fun X ↦ ?_; simp only [bisetSimplexHom_pi]
  have he' := (MulAction.isBisetEquiv_iff H G e).mp he
  refine pi_congr (bisetSimplexIso X ((bisetSimplexFunctor n H G U₂).obj X)
    (fun i ↦ (amalgamatedCongr e he'.2 (Equiv.refl _) refl_smul).trans
      (bisetSimplexObjEquiv n H G U₂ X i).symm)
    (fun i h u x ↦ by simp only [Equiv.trans_apply, ← bisetSimplexObjEquiv_symm_smul,
      MulAction.AmalgamatedBiset.left_smul_mk, amalgamatedCongr_mk, Equiv.refl_apply, he'.1 h u])
    (fun {i j} f u x ↦ by simp [amalgamatedCongr_mk]))

/-- Empty $(H, G)$-bisets induce the zero homomorphism $B_n(G) \to_+ B_n(H)$. -/
theorem bisetSimplexHom_empty (n : ℕ) (H G : Type u) [Group H] [Group G] (U : Type u)
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U] [IsEmpty U] :
    bisetSimplexHom n H G U = 0 := by
  refine ext_pi fun X ↦ ?_; rw [bisetSimplexHom_pi, AddMonoidHom.zero_apply]
  have h0 : pi (emptySimplex n H) = 0 :=
    left_eq_add.mp ((pi_coprodSimplex (emptySimplex n H) (emptySimplex n H)).symm.trans
      (pi_congr (isoOfEquiv (fun _ ↦ ⟨Sum.elim PEmpty.elim PEmpty.elim, PEmpty.elim,
          by rintro (x | x) <;> exact PEmpty.elim x, fun y ↦ PEmpty.elim y⟩)
        (fun _ _ ↦ by rintro (x | x) <;> exact PEmpty.elim x)
        (fun _ ↦ by rintro (x | x) <;> exact PEmpty.elim x)))).symm
  have hempty : ∀ i : Fin (n + 1), IsEmpty (((bisetSimplexFunctor n H G U).obj X).obj i).V :=
    fun _ ↦ ⟨fun z ↦ by
      induction z using bisetSimplexObj_ind with | mk u _ => exact IsEmpty.elim ‹IsEmpty U› u⟩
  rw [← h0]; exact pi_congr (isoOfEquiv (fun i ↦ ⟨fun z ↦ (hempty i).elim z, PEmpty.elim,
    fun z ↦ (hempty i).elim z, fun y ↦ PEmpty.elim y⟩)
    (fun i _ z ↦ (hempty i).elim z) (fun {i _} _ z ↦ (hempty i).elim z))

/-- Disjoint union of finite $(H, G)$-bisets maps to addition of homomorphisms $B_n(G) \to_+
B_n(H)$. -/
theorem bisetSimplexHom_sum (n : ℕ) (H G : Type u) [Group H] [Group G] (U₁ U₂ : Type u)
    [MulAction H U₁] [MulAction Gᵐᵒᵖ U₁] [SMulCommClass H Gᵐᵒᵖ U₁] [Finite U₁]
    [MulAction H U₂] [MulAction Gᵐᵒᵖ U₂] [SMulCommClass H Gᵐᵒᵖ U₂] [Finite U₂] :
    bisetSimplexHom n H G (U₁ ⊕ U₂) = bisetSimplexHom n H G U₁ + bisetSimplexHom n H G U₂ := by
  refine ext_pi fun X ↦ ?_; rw [bisetSimplexHom_pi, AddMonoidHom.add_apply, bisetSimplexHom_pi,
    bisetSimplexHom_pi, ← pi_coprodSimplex]
  let A := (bisetSimplexFunctor n H G U₁).obj X; let B := (bisetSimplexFunctor n H G U₂).obj X
  let e : ∀ i, MulAction.AmalgamatedBiset G (U₁ ⊕ U₂) (X.obj i).V ≃ ((coprodSimplex A B).obj i).V :=
    fun i ↦ amalgamatedSumEquiv.symm.trans (Equiv.sumCongr (bisetSimplexObjEquiv n H G U₁ X i).symm
      (bisetSimplexObjEquiv n H G U₂ X i).symm)
  refine pi_congr (bisetSimplexIso X (coprodSimplex A B) e (fun i h u x ↦ ?_)
    (fun {_ _} f u x ↦ ?_))
  · rw [MulAction.AmalgamatedBiset.left_smul_mk]; rcases u with u₁ | u₂
    · change Sum.inl ((bisetSimplexObjEquiv n H G U₁ X i).symm _) = Sum.inl (h • _)
      rw [← MulAction.AmalgamatedBiset.left_smul_mk, bisetSimplexObjEquiv_symm_smul]
    · change Sum.inr ((bisetSimplexObjEquiv n H G U₂ X i).symm _) = Sum.inr (h • _)
      rw [← MulAction.AmalgamatedBiset.left_smul_mk, bisetSimplexObjEquiv_symm_smul]
  · rcases u with u₁ | u₂
    · change Sum.inl ((bisetSimplexObjEquiv n H G U₁ X _).symm _) = Sum.inl ((A.map f).hom _)
      dsimp only [A]; rw [bisetSimplexObjEquiv_map_symm_mk]
    · change Sum.inr ((bisetSimplexObjEquiv n H G U₂ X _).symm _) = Sum.inr ((B.map f).hom _)
      dsimp only [B]; rw [bisetSimplexObjEquiv_map_symm_mk]

/-- Amalgamated composition of bisets maps to composition of induced homomorphisms
$B_n(V \times_H U) = B_n(V) \circ B_n(U)$. -/
theorem bisetSimplexHom_comp (n : ℕ) (K H G : Type u) [Group K] [Group H] [Group G]
    (V U : Type u) [MulAction K V] [MulAction Hᵐᵒᵖ V] [SMulCommClass K Hᵐᵒᵖ V] [Finite V]
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    [Finite (MulAction.AmalgamatedBiset H V U)] :
    bisetSimplexHom n K G (MulAction.AmalgamatedBiset H V U) =
      (bisetSimplexHom n K H V).comp (bisetSimplexHom n H G U) := by
  refine ext_pi fun X ↦ ?_
  rw [bisetSimplexHom_pi, AddMonoidHom.comp_apply, bisetSimplexHom_pi, bisetSimplexHom_pi]
  let IU := (bisetSimplexFunctor n H G U).obj X
  refine pi_congr (bisetSimplexIso X ((bisetSimplexFunctor n K H V).obj IU) (fun i ↦
    (MulAction.amalgamatedBisetAssocEquiv V U (X.obj i).V).trans ((amalgamatedCongr (Equiv.refl _)
      (fun g u ↦ refl_smul (MulOpposite.op g) u) (bisetSimplexObjEquiv n H G U X i).symm
      (bisetSimplexObjEquiv_symm_smul n H G U X i)).trans
      (bisetSimplexObjEquiv n K H V IU i).symm)) ?_ ?_)
  · intro i k vu x; induction vu using MulAction.AmalgamatedBiset.ind with | mk v u =>
    simp only [Equiv.trans_apply, ← bisetSimplexObjEquiv_symm_smul,
      MulAction.AmalgamatedBiset.left_smul_mk, MulAction.amalgamatedBisetAssocEquiv_apply_mk,
      amalgamatedCongr_mk, Equiv.refl_apply]
  · intro i j f vu x; induction vu using MulAction.AmalgamatedBiset.ind with | mk v u =>
    simp only [Equiv.trans_apply, MulAction.amalgamatedBisetAssocEquiv_apply_mk,
      amalgamatedCongr_mk, Equiv.refl_apply]
    change _ = (((bisetSimplexFunctor n K H V).obj IU).map f).hom
      ((bisetSimplexObjEquiv n K H V IU i).symm (MulAction.AmalgamatedBiset.mk H v _))
    rw [bisetSimplexObjEquiv_map_symm_mk]
    dsimp only [IU]; rw [bisetSimplexObjEquiv_map_symm_mk]

/-- The identity $(G, G)$-biset $G$ induces the identity homomorphism on $B_n(G)$. -/
theorem bisetSimplexHom_id (n : ℕ) (G : Type u) [Group G] [Finite G] :
    bisetSimplexHom n G G G = AddMonoidHom.id (SimplicialBurnside n G) := by
  refine ext_pi fun X ↦ ?_; rw [bisetSimplexHom_pi, AddMonoidHom.id_apply]
  refine pi_congr (bisetSimplexIso X X (fun i ↦
    { toFun := amalgamatedLift (fun p : G × (X.obj i).V ↦ p.1 • p.2) fun x y ⟨g, hg1, hg2⟩ ↦ by
        rw [hg1, hg2]; change x.1 • x.2 = (x.1 * g) • (g⁻¹ • x.2); rw [mul_smul, smul_inv_smul]
      invFun := MulAction.AmalgamatedBiset.mk G 1
      left_inv := MulAction.AmalgamatedBiset.ind fun g v ↦ by
        rw [amalgamatedLift_mk]
        exact (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨g, by simp, by simp⟩
      right_inv := fun v ↦ by rw [amalgamatedLift_mk, one_smul] })
    (fun i g₀ g x ↦ by
      rw [MulAction.AmalgamatedBiset.left_smul_mk]; simp [amalgamatedLift_mk, mul_smul])
    (fun {i j} f g x ↦ by simp [amalgamatedLift_mk, action_hom_smul]))

/-- $\mathbb{Z}$-linear extension of biset actions $B(H, G) \to^+ (B_n(G) \to_{\mathbb{Z}} B_n(H))$
via orbit-type decomposition. -/
noncomputable def simplicialBisetMap (n : ℕ) {G H : Type u} [Group G] [Finite G] [Group H]
    [Finite H] : BisetGroup H G →+ (SimplicialBurnside n G →ₗ[ℤ] SimplicialBurnside n H) where
  toFun a := ∑ o : OrbitType (H × G),
    a.coeff o • (bisetSimplexHom n H G (MulAction.OfProdSet H G ((H × G) ⧸ o.out))).toIntLinearMap
  map_zero' := by simp
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]

lemma simplicialBisetMap_def (n : ℕ) {G H : Type u} [Group G] [Finite G] [Group H] [Finite H]
    (a : BisetGroup H G) : simplicialBisetMap n a = ∑ o : OrbitType (H × G), a.coeff o •
      (bisetSimplexHom n H G (MulAction.OfProdSet H G ((H × G) ⧸ o.out))).toIntLinearMap := by rfl

private def quotientConjEquiv {P : Type*} [Group P] {L₁ L₂ : Subgroup P} (p₀ : P)
    (hp : MulAut.conj p₀ • L₁ = L₂) : (P ⧸ L₁) ≃ (P ⧸ L₂) where
  toFun := Quotient.lift (fun g : P ↦ (QuotientGroup.mk (g * p₀⁻¹) : P ⧸ L₂)) fun a b hab ↦
    QuotientGroup.eq.mpr <| by simpa [← hp, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      MulAut.conj_symm_apply, mul_assoc] using QuotientGroup.leftRel_apply.mp hab
  invFun := Quotient.lift (fun g : P ↦ (QuotientGroup.mk (g * p₀) : P ⧸ L₁)) fun a b hab ↦
    QuotientGroup.eq.mpr <| by
      have hm := QuotientGroup.leftRel_apply.mp hab
      rw [← hp, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hm
      simpa [MulAut.conj_symm_apply, mul_assoc] using hm
  left_inv q := Quotient.inductionOn' q fun _ ↦ by simp [Quotient.lift_mk]
  right_inv q := Quotient.inductionOn' q fun _ ↦ by simp [Quotient.lift_mk]

private lemma simplicialBisetMap_basis (n : ℕ) {G H : Type u} [Group G] [Finite G] [Group H]
    [Finite H] (L : Subgroup (H × G)) :
    simplicialBisetMap n (BisetGroup.basis (OrbitType.mk L)) =
      (bisetSimplexHom n H G (MulAction.OfProdSet H G ((H × G) ⧸ L))).toIntLinearMap := by
  classical
  rw [simplicialBisetMap_def, Finset.sum_eq_single (OrbitType.mk L)]
  · rw [BisetGroup.coeff_basis_self, one_smul]
    obtain ⟨p, hp⟩ := OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk L))
    refine congrArg AddMonoidHom.toIntLinearMap (bisetSimplexHom_congr n H G
      ((MulAction.OfProdSet.equiv H G _).trans
        ((quotientConjEquiv p hp).trans (MulAction.OfProdSet.equiv H G ((H × G) ⧸ L)).symm))
      ⟨fun h ⟨q⟩ ↦ Quotient.inductionOn' q fun g ↦ MulAction.OfProdSet.ext <| by
          simp only [Equiv.trans_apply, MulAction.OfProdSet.equiv_apply,
            MulAction.OfProdSet.equiv_symm_apply, MulAction.OfProdSet.val_left_smul]
          exact congrArg QuotientGroup.mk (mul_assoc (h, (1 : G)) g p⁻¹),
       fun g ⟨q⟩ ↦ Quotient.inductionOn' q fun x ↦ MulAction.OfProdSet.ext <| by
          simp only [Equiv.trans_apply, MulAction.OfProdSet.equiv_apply,
            MulAction.OfProdSet.equiv_symm_apply, MulAction.OfProdSet.val_right_smul,
            MulOpposite.unop_op]
          exact congrArg QuotientGroup.mk (mul_assoc ((1 : H), g⁻¹) x p⁻¹)⟩)
  · intro o _ ho; rw [BisetGroup.coeff_basis_of_ne (Ne.symm ho), zero_smul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma biset_fin_sigma_sum (n : ℕ) {H G : Type u} [Group H] [Finite H] [Group G]
    [Finite G] (m : ℕ) : ∀ (F : Fin m → Type u) [∀ k, MulAction H (F k)]
    [∀ k, MulAction Gᵐᵒᵖ (F k)] [∀ k, SMulCommClass H Gᵐᵒᵖ (F k)] [∀ k, Finite (F k)],
    BisetGroup.ofBiset (H := H) (G := G) ((k : Fin m) × F k) =
      ∑ k : Fin m, BisetGroup.ofBiset (H := H) (G := G) (F k) ∧
    bisetSimplexHom n H G ((k : Fin m) × F k) = ∑ k : Fin m, bisetSimplexHom n H G (F k) := by
  induction m with
  | zero => intro F _ _ _ _; have : IsEmpty ((k : Fin 0) × F k) := ⟨fun ⟨k, _⟩ ↦ k.elim0⟩
            simp [bisetSimplexHom_empty]
  | succ m ih =>
    intro F _ _ _ _
    let e : (k : Fin (m + 1)) × F k ≃ F 0 ⊕ (k : Fin m) × F k.succ :=
      { toFun := fun ⟨k, v⟩ ↦ match k with
          | ⟨0, _⟩ => Sum.inl v
          | ⟨j + 1, hj⟩ => Sum.inr ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, v⟩
        invFun := Sum.elim (fun v ↦ ⟨0, v⟩) fun ⟨j, v⟩ ↦ ⟨j.succ, v⟩
        left_inv := by rintro ⟨⟨_ | j, _⟩, _⟩ <;> rfl
        right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl }
    have he : MulAction.IsBisetEquiv H G e :=
      ⟨fun _ ↦ by rintro ⟨⟨_ | j, _⟩, _⟩ <;> rfl, fun _ ↦ by rintro ⟨⟨_ | j, _⟩, _⟩ <;> rfl⟩
    have hih := ih (fun k ↦ F k.succ)
    rw [BisetGroup.ofBiset_congr e he, BisetGroup.ofBiset_sum, hih.1, bisetSimplexHom_congr n H G
      e he, bisetSimplexHom_sum, hih.2, Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact ⟨rfl, rfl⟩

/-- On any finite $(H, G)$-biset $U$, `simplicialBisetMap n (BisetGroup.ofBiset U)` agrees with
`(bisetSimplexHom n H G U).toIntLinearMap`. -/
theorem simplicialBisetMap_ofBiset (n : ℕ) {G H : Type u} [Group G] [Finite G] [Group H]
    [Finite H] (U : Type u) [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U]
    [Finite U] :
    simplicialBisetMap n (BisetGroup.ofBiset (H := H) (G := G) U) =
      (bisetSimplexHom n H G U).toIntLinearMap := by
  classical
  let XU := MulAction.BisetProd H G U
  let Ω := MulAction.orbitRel.Quotient (H × G) XU; let _ : Fintype Ω := Fintype.ofFinite Ω
  let FU : Ω → Type u := fun ω ↦
    MulAction.OfProdSet H G ((H × G) ⧸ MulAction.stabilizer (H × G) ω.out)
  let _ : ∀ ω : Ω, SMulCommClass H Gᵐᵒᵖ (FU ω) := fun _ ↦ inferInstance
  let eΩ : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
  let e₀ := MulAction.selfEquivSigmaOrbitsQuotientStabilizer (H × G) XU
  let e : ((k : Fin (Fintype.card Ω)) × FU (eΩ k)) ≃ U := (Equiv.sigmaCongrLeft eΩ).trans
    ((Equiv.mk (fun ⟨ω, ⟨q⟩⟩ ↦ ⟨ω, q⟩) (fun ⟨ω, q⟩ ↦ ⟨ω, ⟨q⟩⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
      (e₀.symm.trans (MulAction.BisetProd.equiv H G U)))
  have he₀ : ∀ (p : H × G) ω q, e₀.symm ⟨ω, p • q⟩ = p • e₀.symm ⟨ω, q⟩ :=
    fun p ω q ↦ Quotient.inductionOn' q fun g ↦ mul_smul p g ω.out
  have he : MulAction.IsBisetEquiv H G e :=
    ⟨fun h ⟨k, ⟨q⟩⟩ ↦ by
      change (MulAction.BisetProd.equiv H G U) (e₀.symm ⟨eΩ k, (h, (1 : G)) • q⟩) =
        h • (MulAction.BisetProd.equiv H G U) (e₀.symm ⟨eΩ k, q⟩)
      rw [he₀, MulAction.BisetProd.equiv_apply, MulAction.BisetProd.equiv_apply,
        MulAction.BisetProd.val_smul]; simp [MulAction.bisetProdSMul_apply],
     fun g ⟨k, ⟨q⟩⟩ ↦ by
      change (MulAction.BisetProd.equiv H G U) (e₀.symm ⟨eΩ k, ((1 : H), g⁻¹) • q⟩) =
        MulOpposite.op g • (MulAction.BisetProd.equiv H G U) (e₀.symm ⟨eΩ k, q⟩)
      rw [he₀, MulAction.BisetProd.equiv_apply, MulAction.BisetProd.equiv_apply,
        MulAction.BisetProd.val_smul]; simp [MulAction.bisetProdSMul_apply]⟩
  have hsum := biset_fin_sigma_sum n (H := H) (G := G) (Fintype.card Ω) (fun k ↦ FU (eΩ k))
  have hU_biset : BisetGroup.ofBiset (H := H) (G := G) U = ∑ k : Fin (Fintype.card Ω),
      BisetGroup.basis (OrbitType.mk (MulAction.stabilizer (H × G) (eΩ k).out)) := by
    rw [BisetGroup.ofBiset_congr e.symm he.symm, hsum.1]
    exact Finset.sum_congr rfl fun k _ ↦ BisetGroup.ofBiset_ofProdSet_quotient _
  rw [hU_biset, map_sum, bisetSimplexHom_congr n H G e.symm he.symm, hsum.2]
  ext x; rw [linearMap_sum_apply, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.finsetSum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [simplicialBisetMap_basis n (MulAction.stabilizer (H × G) (eΩ k).out)]; rfl

/-- Identity biset acts as the identity linear map on $B_n(G)$. -/
theorem simplicialBisetMap_id (n : ℕ) (G : Type u) [Group G] [Finite G] :
    simplicialBisetMap n (BisetGroup.id : BisetGroup G G) = LinearMap.id := by
  rw [BisetGroup.id_def, simplicialBisetMap_ofBiset n G, bisetSimplexHom_id]; rfl

private lemma ext_biset_basis {A : Type*} [AddCommGroup A] {K G : Type u} [Group K] [Finite K]
    [Group G] [Finite G] {f g : BisetGroup K G →+ A}
    (h : ∀ L : Subgroup (K × G),
      f (BisetGroup.basis (OrbitType.mk L)) = g (BisetGroup.basis (OrbitType.mk L))) : f = g := by
  ext a; rw [← BisetGroup.sum_coeff_smul_basis a, map_sum, map_sum]
  exact Finset.sum_congr rfl fun o _ ↦ OrbitType.ind (fun L ↦ by rw [map_zsmul, map_zsmul, h L]) o

/-- Composition of bisets acts via composition of `simplicialBisetMap`. -/
theorem simplicialBisetMap_comp (n : ℕ) {K H G : Type u} [Group K] [Finite K] [Group H]
    [Finite H] [Group G] [Finite G] (v : BisetGroup K H) (u : BisetGroup H G) :
    simplicialBisetMap n (BisetGroup.comp v u) =
      (simplicialBisetMap n v).comp (simplicialBisetMap n u) := by
  have h1 : ∀ (L₁ : Subgroup (K × H)) (L₂ : Subgroup (H × G)),
      simplicialBisetMap n (BisetGroup.comp (BisetGroup.basis (OrbitType.mk L₁))
        (BisetGroup.basis (OrbitType.mk L₂))) =
        (simplicialBisetMap n (BisetGroup.basis (OrbitType.mk L₁))).comp
          (simplicialBisetMap n (BisetGroup.basis (OrbitType.mk L₂))) := fun L₁ L₂ ↦ by
    let V := MulAction.OfProdSet K H ((K × H) ⧸ L₁); let U := MulAction.OfProdSet H G ((H × G) ⧸ L₂)
    let _ : Finite (MulAction.AmalgamatedBiset H V U) := Quotient.finite _
    rw [← BisetGroup.ofBiset_ofProdSet_quotient L₁, ← BisetGroup.ofBiset_ofProdSet_quotient L₂,
      BisetGroup.comp_ofBiset, simplicialBisetMap_ofBiset, simplicialBisetMap_ofBiset,
      simplicialBisetMap_ofBiset, bisetSimplexHom_comp]; rfl
  refine DFunLike.congr_fun (ext_biset_basis
    (f := AddMonoidHom.mk' (fun y ↦ simplicialBisetMap n (BisetGroup.comp y u)) fun _ _ ↦ by simp)
    (g := AddMonoidHom.mk' (fun y ↦ (simplicialBisetMap n y).comp (simplicialBisetMap n u))
      fun _ _ ↦ by ext; simp) fun L₁ ↦ DFunLike.congr_fun (ext_biset_basis
        (f := (simplicialBisetMap n).comp (BisetGroup.comp (G := G)
          (BisetGroup.basis (OrbitType.mk L₁))))
        (g := AddMonoidHom.mk' (fun x ↦ (simplicialBisetMap n
          (BisetGroup.basis (OrbitType.mk L₁))).comp (simplicialBisetMap n x))
          fun _ _ ↦ by ext; simp) (h1 L₁)) u) v

/-- The simplicial Burnside biset functor $G \mapsto B_n(G)$ over $\mathbb{Z}$ (Proposition 6.4). -/
@[expose] noncomputable def simplicialBisetFunctor (n : ℕ) : BisetFunctor.{0, u, u + 1} ℤ where
  obj G := SimplicialBurnside n G
  map := simplicialBisetMap n
  map_id G := simplicialBisetMap_id n G
  map_comp v u := simplicialBisetMap_comp n v u

lemma simplicialBisetFunctor_map_apply (n : ℕ) {G H : Type u} [Group G] [Finite G] [Group H]
    [Finite H] (u : BisetGroup H G) (x : SimplicialBurnside n G) :
    (simplicialBisetFunctor n).map u x = simplicialBisetMap n u x := by rfl

@[simp] theorem simplicialBisetFunctor_map_ofBiset_pi (n : ℕ) {G H : Type u} [Group G] [Finite G]
    [Group H] [Finite H] (U : Type u) [MulAction H U] [MulAction Gᵐᵒᵖ U]
    [SMulCommClass H Gᵐᵒᵖ U] [Finite U] (X : SimplicialGSet n G) :
    (simplicialBisetFunctor n).map (BisetGroup.ofBiset (H := H) (G := G) U) (pi X) =
      pi ((bisetSimplexFunctor n H G U).obj X) := by
  rw [simplicialBisetFunctor_map_apply, simplicialBisetMap_ofBiset]
  exact bisetSimplexHom_pi n H G U X

/-! ### Naturality of face and degeneracy morphisms (Proposition 6.5) -/

private noncomputable def bisetSimplexPrecompIso {m r : ℕ} (H G : Type u) [Group H] [Group G]
    (U : Type u) [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    (φ : Fin (m + 1) →o Fin (r + 1)) (X : SimplicialGSet r G) :
    (bisetSimplexFunctor m H G U).obj (φ.monotone.functor ⋙ X) ≅
      φ.monotone.functor ⋙ ((bisetSimplexFunctor r H G U).obj X) :=
  bisetSimplexIso (φ.monotone.functor ⋙ X) _ (fun k ↦ (bisetSimplexObjEquiv r H G U X (φ k)).symm)
    (fun k h _ _ ↦ bisetSimplexObjEquiv_symm_smul r H G U X (φ k) h _)
    (fun {_ _} f u x ↦ (bisetSimplexObjEquiv_map_symm_mk r H G U X
      (homOfLE (φ.monotone (leOfHom f))) u x).symm)

/-- Naturality isomorphism commuting `bisetSimplexFunctor` with `faceFunctor j`. -/
noncomputable def bisetSimplexFunctorFaceIso (n : ℕ) (H G : Type u) [Group H] [Group G]
    (U : Type u) [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    (j : Fin (n + 2)) (X : SimplicialGSet (n + 1) G) :
    (bisetSimplexFunctor n H G U).obj ((faceFunctor j).obj X) ≅
      (faceFunctor j).obj ((bisetSimplexFunctor (n + 1) H G U).obj X) :=
  bisetSimplexPrecompIso H G U (SimplexCategory.δ j).toOrderHom X

/-- Naturality isomorphism commuting `bisetSimplexFunctor` with `degeneracyFunctor i`. -/
noncomputable def bisetSimplexFunctorDegeneracyIso (n : ℕ) (H G : Type u) [Group H] [Group G]
    (U : Type u) [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    (i : Fin (n + 1)) (X : SimplicialGSet n G) :
    (bisetSimplexFunctor (n + 1) H G U).obj ((degeneracyFunctor i).obj X) ≅
      (degeneracyFunctor i).obj ((bisetSimplexFunctor n H G U).obj X) :=
  bisetSimplexPrecompIso H G U (SimplexCategory.σ i).toOrderHom X

/-- Face operators `faceHom j` commute with `bisetSimplexHom` for every `j : Fin (n + 1)`. -/
theorem faceHom_comp_bisetSimplexHom (n : ℕ) (H G : Type u) [Group H] [Group G] (U : Type u)
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U] (j : Fin (n + 1)) :
    (faceHom (G := H) j).comp (bisetSimplexHom (n + 1) H G U) =
      (bisetSimplexHom n H G U).comp (faceHom (G := G) j) :=
  ext_pi fun X ↦ by
    simp only [AddMonoidHom.comp_apply, bisetSimplexHom_pi, faceHom_pi]
    exact pi_congr (bisetSimplexFunctorFaceIso n H G U j.succ X).symm

/-- Degeneracy operators `degeneracyHom i` commute with `bisetSimplexHom` for every
`i : Fin (n + 1)`. -/
theorem degeneracyHom_comp_bisetSimplexHom (n : ℕ) (H G : Type u) [Group H] [Group G] (U : Type u)
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U] (i : Fin (n + 1)) :
    (degeneracyHom (G := H) i).comp (bisetSimplexHom n H G U) =
      (bisetSimplexHom (n + 1) H G U).comp (degeneracyHom (G := G) i) :=
  ext_pi fun X ↦ by
    simp only [AddMonoidHom.comp_apply, bisetSimplexHom_pi, degeneracyHom_pi]
    exact pi_congr (bisetSimplexFunctorDegeneracyIso n H G U i X).symm

private lemma naturality_of_comm_bisetHom {m r : ℕ} {G H : Type u} [Group G] [Finite G]
    [Group H] [Finite H] (fG : SimplicialBurnside m G →+ SimplicialBurnside r G)
    (fH : SimplicialBurnside m H →+ SimplicialBurnside r H)
    (hcomm : ∀ (U : Type u) [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U]
      [Finite U], fH.comp (bisetSimplexHom m H G U) = (bisetSimplexHom r H G U).comp fG)
    (u : BisetGroup H G) :
    fH.toIntLinearMap.comp (simplicialBisetMap m u) =
      (simplicialBisetMap r u).comp fG.toIntLinearMap := by
  rw [simplicialBisetMap_def, simplicialBisetMap_def]; ext x
  rw [LinearMap.comp_apply, linearMap_sum_apply, LinearMap.comp_apply, linearMap_sum_apply,
    AddMonoidHom.coe_toIntLinearMap, map_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul]
  exact congrArg (u.coeff o • ·)
    (DFunLike.congr_fun (hcomm (MulAction.OfProdSet H G ((H × G) ⧸ o.out))) x)

/-- Face morphism $d_{j+1} : B_{n+1} \to B_n$ of biset functors over $\mathbb{Z}$
(Proposition 6.5). -/
noncomputable def faceBisetHom (n : ℕ) (j : Fin (n + 1)) :
    simplicialBisetFunctor.{u} (n + 1) ⟶ simplicialBisetFunctor.{u} n where
  app G := (faceHom (n := n) (G := G) j).toIntLinearMap
  naturality u := naturality_of_comm_bisetHom _ _ (fun U ↦ faceHom_comp_bisetSimplexHom n _ _ U j) u

lemma faceBisetHom_app (n : ℕ) (j : Fin (n + 1)) (G : Type u) [Group G] [Finite G] :
    (faceBisetHom.{u} n j).app G = (faceHom (n := n) (G := G) j).toIntLinearMap := by rfl

@[simp] lemma faceBisetHom_app_pi (n : ℕ) (j : Fin (n + 1)) (G : Type u) [Group G] [Finite G]
    (X : SimplicialGSet (n + 1) G) :
    (faceBisetHom.{u} n j).app G (pi X) = pi ((faceFunctor j.succ).obj X) := by
  rw [faceBisetHom_app]; exact faceHom_pi j X

/-- Degeneracy morphism $s_i : B_n \to B_{n+1}$ of biset functors over $\mathbb{Z}$
(Proposition 6.5). -/
noncomputable def degeneracyBisetHom (n : ℕ) (i : Fin (n + 1)) :
    simplicialBisetFunctor.{u} n ⟶ simplicialBisetFunctor.{u} (n + 1) where
  app G := (degeneracyHom (n := n) (G := G) i).toIntLinearMap
  naturality u :=
    naturality_of_comm_bisetHom _ _ (fun U ↦ degeneracyHom_comp_bisetSimplexHom n _ _ U i) u

lemma degeneracyBisetHom_app (n : ℕ) (i : Fin (n + 1)) (G : Type u) [Group G] [Finite G] :
    (degeneracyBisetHom.{u} n i).app G = (degeneracyHom (n := n) (G := G) i).toIntLinearMap := by
  rfl

@[simp] lemma degeneracyBisetHom_app_pi (n : ℕ) (i : Fin (n + 1)) (G : Type u) [Group G] [Finite G]
    (X : SimplicialGSet n G) :
    (degeneracyBisetHom.{u} n i).app G (pi X) = pi ((degeneracyFunctor i).obj X) := by
  rw [degeneracyBisetHom_app]; exact degeneracyHom_pi i X

private lemma bisetHom_ext {m r : ℕ}
    {η θ : simplicialBisetFunctor.{u} m ⟶ simplicialBisetFunctor.{u} r}
    (h : ∀ (G : Type u) [Group G] [Finite G] (x : SimplicialBurnside m G),
      η.app G x = θ.app G x) : η = θ :=
  BisetFunctor.Hom.ext (funext fun G ↦ funext fun _ ↦ funext fun _ ↦ LinearMap.ext (h G))

theorem faceBisetHom_comp_faceBisetHom (n : ℕ) {i j : Fin (n + 1)} (h : i ≤ j) :
    faceBisetHom.{u} (n + 1) i.castSucc ≫ faceBisetHom.{u} n j =
      faceBisetHom.{u} (n + 1) j.succ ≫ faceBisetHom.{u} n i :=
  bisetHom_ext fun G _ _ x ↦ by
    simp only [BisetFunctor.category_comp_app, faceBisetHom_app]
    exact DFunLike.congr_fun (faceHom_comp_faceHom (G := G) h) x

theorem degeneracyBisetHom_comp_degeneracyBisetHom (n : ℕ) {i j : Fin (n + 1)} (h : i ≤ j) :
    degeneracyBisetHom.{u} n j ≫ degeneracyBisetHom.{u} (n + 1) i.castSucc =
      degeneracyBisetHom.{u} n i ≫ degeneracyBisetHom.{u} (n + 1) j.succ :=
  bisetHom_ext fun G _ _ x ↦ by
    simp only [BisetFunctor.category_comp_app, degeneracyBisetHom_app]
    exact DFunLike.congr_fun (degeneracyHom_comp_degeneracyHom (G := G) h) x

theorem degeneracyBisetHom_comp_faceBisetHom_of_lt (n : ℕ) {i j : Fin (n + 1)} (h : i < j) :
    degeneracyBisetHom.{u} (n + 1) j.succ ≫ faceBisetHom.{u} (n + 1) i.castSucc =
      faceBisetHom.{u} n i ≫ degeneracyBisetHom.{u} n j :=
  bisetHom_ext fun G _ _ x ↦ by
    simp only [BisetFunctor.category_comp_app, faceBisetHom_app, degeneracyBisetHom_app]
    exact DFunLike.congr_fun (faceHom_comp_degeneracyHom_of_lt (G := G) h) x

@[simp] theorem degeneracyBisetHom_comp_faceBisetHom_self (n : ℕ) (j : Fin (n + 1)) :
    degeneracyBisetHom.{u} (n + 1) j.succ ≫ faceBisetHom.{u} (n + 1) j.castSucc =
      𝟙 (simplicialBisetFunctor.{u} (n + 1)) :=
  bisetHom_ext fun G _ _ x ↦ by
    simp only [BisetFunctor.category_comp_app, BisetFunctor.category_id_app, faceBisetHom_app,
      degeneracyBisetHom_app]
    exact DFunLike.congr_fun (faceHom_comp_degeneracyHom_self (G := G) j) x

@[simp] theorem degeneracyBisetHom_comp_faceBisetHom_succ (n : ℕ) (j : Fin (n + 1)) :
    degeneracyBisetHom.{u} n j ≫ faceBisetHom.{u} n j = 𝟙 (simplicialBisetFunctor.{u} n) :=
  bisetHom_ext fun G _ _ x ↦ by
    simp only [BisetFunctor.category_comp_app, BisetFunctor.category_id_app, faceBisetHom_app,
      degeneracyBisetHom_app]
    exact DFunLike.congr_fun (faceHom_comp_degeneracyHom_succ (G := G) j) x

theorem degeneracyBisetHom_comp_faceBisetHom_of_gt (n : ℕ) {i j : Fin (n + 1)} (h : j ≤ i) :
    degeneracyBisetHom.{u} (n + 1) j.castSucc ≫ faceBisetHom.{u} (n + 1) i.succ =
      faceBisetHom.{u} n i ≫ degeneracyBisetHom.{u} n j :=
  bisetHom_ext fun G _ _ x ↦ by
    simp only [BisetFunctor.category_comp_app, faceBisetHom_app, degeneracyBisetHom_app]
    exact DFunLike.congr_fun (faceHom_comp_degeneracyHom_of_gt (G := G) h) x

/-! ### Restriction to any replete group class $\mathcal{D}$ -/

/-- The simplicial Burnside $\mathcal{D}$-biset functor $G \mapsto B_n(G)$ over $\mathbb{Z}$
for any replete class $\mathcal{D}$ of finite groups (Section 6). -/
@[expose] noncomputable def simplicialDBisetFunctor
    (D : BurnsideRing.RepleteGroupClass.{u}) (n : ℕ) :
    BurnsideRing.DBisetFunctor.{0, u, u + 1} D ℤ :=
  (simplicialBisetFunctor.{u} n).restrict D

lemma simplicialDBisetFunctor_map_apply (D : BurnsideRing.RepleteGroupClass.{u}) (n : ℕ)
    {G H : Type u} [Group G] [Finite G] [Group H] [Finite H] (hG : D.mem G) (hH : D.mem H)
    (u : BisetGroup H G) (x : SimplicialBurnside n G) :
    (simplicialDBisetFunctor.{u} D n).map hG hH u x = simplicialBisetMap n u x := by rfl

/-- Face morphism $d_{j+1} : B_{n+1} \to B_n$ of $\mathcal{D}$-biset functors over $\mathbb{Z}$.
-/
noncomputable def faceDBisetHom (D : BurnsideRing.RepleteGroupClass.{u}) (n : ℕ)
    (j : Fin (n + 1)) :
    simplicialDBisetFunctor.{u} D (n + 1) ⟶ simplicialDBisetFunctor.{u} D n :=
  (faceBisetHom.{u} n j).restrict D

@[simp] lemma faceDBisetHom_app (D : BurnsideRing.RepleteGroupClass.{u}) (n : ℕ)
    (j : Fin (n + 1)) (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    (faceDBisetHom.{u} D n j).app G hG = (faceHom (n := n) (G := G) j).toIntLinearMap := by rfl

/-- Degeneracy morphism $s_i : B_n \to B_{n+1}$ of $\mathcal{D}$-biset functors over
$\mathbb{Z}$. -/
noncomputable def degeneracyDBisetHom (D : BurnsideRing.RepleteGroupClass.{u}) (n : ℕ)
    (i : Fin (n + 1)) :
    simplicialDBisetFunctor.{u} D n ⟶ simplicialDBisetFunctor.{u} D (n + 1) :=
  (degeneracyBisetHom.{u} n i).restrict D

@[simp] lemma degeneracyDBisetHom_app (D : BurnsideRing.RepleteGroupClass.{u}) (n : ℕ)
    (i : Fin (n + 1)) (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    (degeneracyDBisetHom.{u} D n i).app G hG =
      (degeneracyHom (n := n) (G := G) i).toIntLinearMap := by rfl

theorem faceDBisetHom_comp_faceDBisetHom (D : BurnsideRing.RepleteGroupClass.{u}) (n : ℕ)
    {i j : Fin (n + 1)} (h : i ≤ j) :
    faceDBisetHom.{u} D (n + 1) i.castSucc ≫ faceDBisetHom.{u} D n j =
      faceDBisetHom.{u} D (n + 1) j.succ ≫ faceDBisetHom.{u} D n i :=
  congrArg (BurnsideRing.BisetFunctor.Hom.restrict · D) (faceBisetHom_comp_faceBisetHom n h)

theorem degeneracyDBisetHom_comp_degeneracyDBisetHom (D : BurnsideRing.RepleteGroupClass.{u})
    (n : ℕ) {i j : Fin (n + 1)} (h : i ≤ j) :
    degeneracyDBisetHom.{u} D n j ≫ degeneracyDBisetHom.{u} D (n + 1) i.castSucc =
      degeneracyDBisetHom.{u} D n i ≫ degeneracyDBisetHom.{u} D (n + 1) j.succ :=
  congrArg (BurnsideRing.BisetFunctor.Hom.restrict · D)
    (degeneracyBisetHom_comp_degeneracyBisetHom n h)

theorem degeneracyDBisetHom_comp_faceDBisetHom_of_lt (D : BurnsideRing.RepleteGroupClass.{u})
    (n : ℕ) {i j : Fin (n + 1)} (h : i < j) :
    degeneracyDBisetHom.{u} D (n + 1) j.succ ≫ faceDBisetHom.{u} D (n + 1) i.castSucc =
      faceDBisetHom.{u} D n i ≫ degeneracyDBisetHom.{u} D n j :=
  congrArg (BurnsideRing.BisetFunctor.Hom.restrict · D)
    (degeneracyBisetHom_comp_faceBisetHom_of_lt n h)

@[simp] theorem degeneracyDBisetHom_comp_faceDBisetHom_self
    (D : BurnsideRing.RepleteGroupClass.{u}) (n : ℕ) (j : Fin (n + 1)) :
    degeneracyDBisetHom.{u} D (n + 1) j.succ ≫ faceDBisetHom.{u} D (n + 1) j.castSucc =
      𝟙 (simplicialDBisetFunctor.{u} D (n + 1)) :=
  congrArg (BurnsideRing.BisetFunctor.Hom.restrict · D)
    (degeneracyBisetHom_comp_faceBisetHom_self n j)

@[simp] theorem degeneracyDBisetHom_comp_faceDBisetHom_succ
    (D : BurnsideRing.RepleteGroupClass.{u}) (n : ℕ) (j : Fin (n + 1)) :
    degeneracyDBisetHom.{u} D n j ≫ faceDBisetHom.{u} D n j =
      𝟙 (simplicialDBisetFunctor.{u} D n) :=
  congrArg (BurnsideRing.BisetFunctor.Hom.restrict · D)
    (degeneracyBisetHom_comp_faceBisetHom_succ n j)

theorem degeneracyDBisetHom_comp_faceDBisetHom_of_gt (D : BurnsideRing.RepleteGroupClass.{u})
    (n : ℕ) {i j : Fin (n + 1)} (h : j ≤ i) :
    degeneracyDBisetHom.{u} D (n + 1) j.castSucc ≫ faceDBisetHom.{u} D (n + 1) i.succ =
      faceDBisetHom.{u} D n i ≫ degeneracyDBisetHom.{u} D n j :=
  congrArg (BurnsideRing.BisetFunctor.Hom.restrict · D)
    (degeneracyBisetHom_comp_faceBisetHom_of_gt n h)

end Papers.arxiv_2109_12620

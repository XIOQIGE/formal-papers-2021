module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia dal Verme, Thomas Weigel,
   "Bass-Serre theory for groupoids", arXiv:2107.09576, https://arxiv.org/abs/2107.09576, DOI:
   https://doi.org/10.1016/j.jpaa.2025.108074. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09576.TreeOfRepresentatives

/-!
# Desingularization Structure and Component-Coherent Sections

This module formalizes the `Desingularization` structure (`\label{def:desing}`, Section 5.2) of
dal Verme and Weigel, *Bass-Serre theory for groupoids*, its derived API used by the structure
theorem, and the component-coherent partial-section, active-subtree, invariant-orientation, and
edge-partition machinery used to construct desingularizations in `Desingularization.lean`.

## Main declarations

* **Desingularization (`namespace Papers.arxiv_2107_09576`)**: `Desingularization`,
  `Desingularization.vtxToG`, `Desingularization.edgeToG`, `Desingularization.isRootedAt`,
  `Desingularization.vtxToG_obj_mem_dom`, `Desingularization.edgeToG_obj_mem_dom`,
  `Desingularization.vSec_root_dom`, `Desingularization.vtxToG_totalMap_injective`,
  `Desingularization.vtxToG_obj_injective`, `Desingularization.vtxToG_root_obj_bijective`,
  `Desingularization.α_inclusion_of_not_mem_orient`,
  `Desingularization.αSrc_inclusion_of_mem_tree`,
  `Desingularization.vtxToG_αSrc_obj_eq_α_obj_of_mem_tree`,
  `Desingularization.vtxToG_obj_rootObj`,
  `Desingularization.eSec_dom_sub_tgt_of_not_mem_orient`,
  `Desingularization.eSec_tgt_of_not_mem_orient`,
  `Desingularization.eSec_src_of_not_mem_orient`,
  `Desingularization.eSec_src_of_mem_tree`, `Desingularization.eSec_tgt_of_mem_tree`.
* **Component-coherent sections & edge partitions**: `basePt`, `connHom`, `propagateV`,
  `propagateE`, `exists_compCoherent_parented_partition`, `activeTreeGraph`,
  `activeTreeGraph_path_to_zero`, `activeTreeGraph_isTree`, `exists_invariant_orientation`,
  `exists_edge_fiber_injection`, `exists_compCoherent_edge_partition`.

## Source correspondence

* `bsgroupoids.tex`:
  - Section 5.2 (`\label{def:desing}`): `Desingularization`.
  - Section 5.2 (`\label{thm:desingular}`): component-coherent partial-section and
    edge-partition scaffolding.

## Formalization notes

None.
-/

public section

universe u v w x u' v'

namespace Papers.arxiv_2107_09576

open scoped Papers.arxiv_2107_09576

open CategoryTheory TauCeti

/-! ## 0. Small Category-Theoretic and Partial-Section Helpers -/

/-- Partial-section evaluation congruence across equal partial sections and equal points. -/
theorem ps_toFun_eq {X Y : Type*} {π : Y → X} {σ₁ σ₂ : PartialSection π} (hσ : σ₁ = σ₂)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ σ₁.dom) (hx₂ : x₂ ∈ σ₂.dom) (hx : x₁ = x₂) :
    σ₁.toFun ⟨x₁, hx₁⟩ = σ₂.toFun ⟨x₂, hx₂⟩ := by
  subst hσ hx; rfl

private lemma groupoidInv_inv {G : Type u} [Groupoid.{v} G] {a b : G} (f : a ⟶ b) :
    Groupoid.inv (Groupoid.inv f) = f := by
  rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.inv_inv]

private lemma groupoidInv_comp {G : Type u} [Groupoid.{v} G] {a b c : G} (f : a ⟶ b) (g : b ⟶ c) :
    Groupoid.inv (f ≫ g) = Groupoid.inv g ≫ Groupoid.inv f := by
  rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.inv_comp]

private lemma groupoidInv_eqToHom {G : Type u} [Groupoid.{v} G] {a b : G} (h : a = b) :
    Groupoid.inv (eqToHom h) = eqToHom h.symm := by
  subst h; rw [eqToHom_refl, Groupoid.inv_eq_inv, IsIso.inv_id]

/-! ## 1. Desingularization Structure and Derived API -/

/-- A desingularization `\mathfrak{D}(\caG, F)` (`\label{def:desing}`, Definition 5.9) of a
groupoid action `M : GroupoidGraphAction G F` on a forest `F`: a connected graph `Γ` with
orientation `orient` (D1), a graph of groupoids `𝒢` over `Γ` (D2), a spanning tree `T` (D3), a
tree of representatives `treeRep` over `T` whose root covers `G^(0)` (D4, (i)), vertex/edge
partial sections `vSec` / `eSec` and conjugating arrows `edgeHom` realizing the boundary
embeddings as inclusions and conjugations (D5, (ii)–(iii)), such that the `G`-saturations of the
edge partial sections partition `F.E` ((iv)). -/
structure Desingularization {G : Type u} [Groupoid.{v} G] {F : TauCeti.SerreGraph.{w, x}}
    (M : GroupoidGraphAction G F) where
  /-- (D1) Underlying Serre graph `Γ`. -/
  Γ : TauCeti.SerreGraph.{u', v'}
  /-- (D1) `Γ` is connected. -/
  hΓ_conn : Γ.Connected
  /-- (D1) Orientation `Γ_+^1 ⊆ Γ^1`. -/
  orient : Set Γ.E
  /-- (D1) Proof that `orient` is an orientation of `Γ`. -/
  hO : Γ.IsOrientation orient
  /-- (D2) Graph of groupoids `𝒢(Γ)` over `Γ`. -/
  𝒢 : GraphOfGroupoids.{u', v', u, v, u, v} Γ
  /-- (D3) Spanning tree (maximal subtree) `T ⊆ Γ`. -/
  T : Γ.SpanningTree
  /-- (D4) Tree of representatives `(𝒢(T), χ)` on the spanning tree `T`. -/
  treeRep : TreeOfRepresentatives (𝒢.restrictSpanningTree T) T.isTree M
  /-- (i) The root vertex representation projects surjectively onto `G^(0)`. -/
  root_surj : M.vertexAction.momentum '' (treeRep.rep.vertexRep treeRep.root) = Set.univ
  /-- Vertex partial sections `σ_v` (`v : Γ.V`). -/
  vSec : Γ.V → PartialSection M.vertexAction.momentum
  /-- Each vertex partial section has range equal to `treeRep.rep.vertexRep v`. -/
  vSec_range : ∀ v : Γ.V, (vSec v).range = treeRep.rep.vertexRep v
  /-- Identification `𝒢_v ≃ Stab_G(σ_v)` for each vertex `v : Γ.V`. -/
  vtxIso : ∀ v : Γ.V,
    GroupoidIso (𝒢.vertexGroupoid v) (M.vertexAction.sectionStabilizer (vSec v)).objs
  /-- (D5) Edge partial sections `σ_e` (`e : Γ.E`), extending the tree sections to all of `Γ.E`. -/
  eSec : Γ.E → PartialSection M.momentumE
  /-- On tree darts `e ∈ T.darts`, `(eSec e).range` equals `treeRep.rep.edgeRep ⟨e, he⟩`. -/
  eSec_range_of_mem_tree : ∀ {e : Γ.E} (he : e ∈ T.darts),
    (eSec e).range = treeRep.rep.edgeRep ⟨e, he⟩
  /-- Reversed darts have the same partial-section domain. -/
  eSec_dom_rev : ∀ e : Γ.E, (eSec (Γ.rev e)).dom = (eSec e).dom
  /-- Reversal compatibility `F.rev (σ_e(x)) = σ_{rev e}(x)`. -/
  eSec_rev : ∀ (e : Γ.E) (x : (eSec e).dom) (hx : x.1 ∈ (eSec (Γ.rev e)).dom),
    F.rev ((eSec e).toFun x) = (eSec (Γ.rev e)).toFun ⟨x.1, hx⟩
  /-- Identification `𝒢_e ≃ Stab_G(σ_e)` for each dart `e : Γ.E`. -/
  edgeIso : ∀ e : Γ.E,
    GroupoidIso (𝒢.edgeGroupoid (Γ.toGeomEdge e)) (M.edgeSectionStabilizer (eSec e)).objs
  /-- Reversal compatibility of `edgeIso` with the ambient inclusion into `G`. -/
  edgeIso_rev : ∀ e : Γ.E,
    groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm ⋙
        (edgeIso (Γ.rev e)).toFunctor ⋙ Subgroupoid.hom _ =
      (edgeIso e).toFunctor ⋙ Subgroupoid.hom _
  /-- (D5) Conjugating family `g_{e, z}` in `G` from `αSrc e` to `α e`, trivial on `T.darts`. -/
  edgeHom : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)),
    ((vtxIso (Γ.src e)).toFunctor.obj ((𝒢.αSrc e).obj z)).1 ⟶
      ((vtxIso (Γ.tgt e)).toFunctor.obj ((𝒢.α e).obj z)).1
  /-- On tree darts `e ∈ T.darts`, `edgeHom e z` is the identity (up to `eqToHom`). -/
  edgeHom_tree : ∀ {e : Γ.E} (_he : e ∈ T.darts) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
    (hobj : ((vtxIso (Γ.src e)).toFunctor.obj ((𝒢.αSrc e).obj z)).1 =
      ((vtxIso (Γ.tgt e)).toFunctor.obj ((𝒢.α e).obj z)).1),
    edgeHom e z = eqToHom hobj
  /-- Reversal of `edgeHom`: `g_{rev e, z'} = g_{e, z}⁻¹` (up to `eqToHom`). -/
  edgeHom_rev : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
    (hs : ((vtxIso (Γ.src (Γ.rev e))).toFunctor.obj
        ((𝒢.αSrc (Γ.rev e)).obj
          (Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm) z))).1 =
      ((vtxIso (Γ.tgt e)).toFunctor.obj ((𝒢.α e).obj z)).1)
    (ht : ((vtxIso (Γ.src e)).toFunctor.obj ((𝒢.αSrc e).obj z)).1 =
      ((vtxIso (Γ.tgt (Γ.rev e))).toFunctor.obj
        ((𝒢.α (Γ.rev e)).obj
          (Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm) z))).1),
    edgeHom (Γ.rev e) (Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm) z) =
      eqToHom hs ≫ Groupoid.inv (edgeHom e z) ≫ eqToHom ht
  /-- (iii) Conjugation relation `(R2)`: `αSrc e` and `α e` are intertwined by `edgeHom e`. -/
  edgeHom_conj : ∀ (e : Γ.E) {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂),
    ((vtxIso (Γ.src e)).toFunctor.map ((𝒢.αSrc e).map h)).1 ≫ edgeHom e z₂ =
      edgeHom e z₁ ≫ ((vtxIso (Γ.tgt e)).toFunctor.map ((𝒢.α e).map h)).1
  /-- (iii) For `e ∈ orient`, `αSrc e` (`α_{rev e}`) is inclusion
  `Stab_G(σ_e) ↪ Stab_G(σ_{src e})`. -/
  αSrc_inclusion_of_mem_orient : ∀ {e : Γ.E}, e ∈ orient →
    𝒢.αSrc e ⋙ (vtxIso (Γ.src e)).toFunctor ⋙ Subgroupoid.hom _ =
      (edgeIso e).toFunctor ⋙ Subgroupoid.hom _
  /-- (iii) On tree darts `e ∈ T.darts`, `α e` is inclusion `Stab_G(σ_e) ↪ Stab_G(σ_{tgt e})`. -/
  α_inclusion_of_mem_tree : ∀ {e : Γ.E}, e ∈ T.darts →
    𝒢.α e ⋙ (vtxIso (Γ.tgt e)).toFunctor ⋙ Subgroupoid.hom _ =
      (edgeIso e).toFunctor ⋙ Subgroupoid.hom _
  /-- (ii) For `e ∈ orient`, `dom(σ_e) ⊆ dom(σ_{src e})`. -/
  eSec_dom_sub_src_of_mem_orient : ∀ {e : Γ.E}, e ∈ orient → (eSec e).dom ⊆ (vSec (Γ.src e)).dom
  /-- (ii) For `e ∈ orient`, `o(σ_e(x)) = σ_{src e}(x)`. -/
  eSec_src_of_mem_orient : ∀ {e : Γ.E}, e ∈ orient → ∀ (x : (eSec e).dom)
    (hs : x.1 ∈ (vSec (Γ.src e)).dom), F.src ((eSec e).toFun x) = (vSec (Γ.src e)).toFun ⟨x.1, hs⟩
  /-- (ii) For `e ∈ orient`, `g_{e, z} • t(σ_e(x)) = σ_{tgt e}(y)`. -/
  eSec_tgt_of_mem_orient : ∀ {e : Γ.E}, e ∈ orient →
    ∀ (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
      (he : ((edgeIso e).toFunctor.obj z).1 ∈ (eSec e).dom)
      (ht : ((vtxIso (Γ.tgt e)).toFunctor.obj ((𝒢.α e).obj z)).1 ∈ (vSec (Γ.tgt e)).dom)
      (hm : M.vertexAction.momentum (F.tgt ((eSec e).toFun ⟨_, he⟩)) =
        ((vtxIso (Γ.src e)).toFunctor.obj ((𝒢.αSrc e).obj z)).1),
      M.vertexAction.smul (edgeHom e z) (F.tgt ((eSec e).toFun ⟨_, he⟩)) hm =
        (vSec (Γ.tgt e)).toFun ⟨_, ht⟩
  /-- (iv) Distinct darts of `Γ` have disjoint `G`-saturations of `(eSec e).range`. -/
  pairwise_disjoint_edgeSaturation :
    Pairwise fun e₁ e₂ : Γ.E ↦
      Disjoint (M.edgeSaturation (eSec e₁).range) (M.edgeSaturation (eSec e₂).range)
  /-- (iv) The `G`-saturations of `(eSec e).range` (`e : Γ.E`) cover all of `F.E`. -/
  iUnion_edgeSaturation_eq_univ :
    (⋃ e : Γ.E, M.edgeSaturation (eSec e).range) = Set.univ

namespace Desingularization
variable {G : Type u} [Groupoid.{v} G] {F : TauCeti.SerreGraph.{w, x}}
  {M : GroupoidGraphAction G F} (D : Desingularization.{u, v, w, x, u', v'} M)

/-- Embedding functor `𝒢_v ⥤ G` realizing `𝒢.vertexGroupoid v` as `Stab_G(σ_v) ≤ G`. -/
@[expose] def vtxToG (v : D.Γ.V) : D.𝒢.vertexGroupoid v ⥤ G :=
  (D.vtxIso v).toFunctor ⋙ Subgroupoid.hom _

theorem vtxToG_def (v : D.Γ.V) :
    D.vtxToG v = (D.vtxIso v).toFunctor ⋙ Subgroupoid.hom _ := rfl

@[simp, grind =] theorem vtxToG_obj (v : D.Γ.V) (x : D.𝒢.vertexGroupoid v) :
    (D.vtxToG v).obj x = ((D.vtxIso v).toFunctor.obj x).1 := rfl

@[simp, grind =] theorem vtxToG_map (v : D.Γ.V) {x y : D.𝒢.vertexGroupoid v} (h : x ⟶ y) :
    (D.vtxToG v).map h = ((D.vtxIso v).toFunctor.map h).1 := rfl

/-- Embedding functor `𝒢_e ⥤ G` realizing `𝒢.edgeGroupoid [e]` as `Stab_G(σ_e) ≤ G`. -/
@[expose] def edgeToG (e : D.Γ.E) : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e) ⥤ G :=
  (D.edgeIso e).toFunctor ⋙ Subgroupoid.hom _

theorem edgeToG_def (e : D.Γ.E) :
    D.edgeToG e = (D.edgeIso e).toFunctor ⋙ Subgroupoid.hom _ := rfl

@[simp, grind =] theorem edgeToG_obj (e : D.Γ.E) (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)) :
    (D.edgeToG e).obj z = ((D.edgeIso e).toFunctor.obj z).1 := rfl

@[simp, grind =] theorem edgeToG_map (e : D.Γ.E)
    {z₁ z₂ : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    (D.edgeToG e).map h = ((D.edgeIso e).toFunctor.map h).1 := rfl

/-- `D.𝒢` is rooted at `(D.T, D.treeRep.root)`. -/
theorem isRootedAt : D.𝒢.IsRootedAt D.T D.treeRep.root := D.treeRep.isRooted

/-- Every object of `D.𝒢.vertexGroupoid v` maps into `(D.vSec v).dom`. -/
theorem vtxToG_obj_mem_dom (v : D.Γ.V) (x : D.𝒢.vertexGroupoid v) :
    (D.vtxToG v).obj x ∈ (D.vSec v).dom :=
  M.vertexAction.sectionStabilizer_objs (D.vSec v) ▸ ((D.vtxIso v).toFunctor.obj x).2

/-- Every object of `D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)` maps into `(D.eSec e).dom`. -/
theorem edgeToG_obj_mem_dom (e : D.Γ.E) (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)) :
    (D.edgeToG e).obj z ∈ (D.eSec e).dom :=
  M.edgeSectionStabilizer_objs (D.eSec e) ▸ ((D.edgeIso e).toFunctor.obj z).2

/-- The root vertex partial section has full domain `Set.univ`. -/
@[simp] theorem vSec_root_dom : (D.vSec D.treeRep.root).dom = Set.univ := by
  rw [← PartialSection.image_proj_range, D.vSec_range D.treeRep.root, D.root_surj]

/-- Each vertex embedding `D.vtxToG v` is injective on total arrows. -/
theorem vtxToG_totalMap_injective (v : D.Γ.V) : Function.Injective (totalMap (D.vtxToG v)) := by
  refine (totalMap_injective_iff_obj_injective_and_faithful (D.vtxToG v)).mpr
    ⟨fun _ _ h ↦ (D.vtxIso v).toObjEquiv.injective (Subtype.ext h), ⟨fun {x y f g} hfg ↦ ?_⟩⟩
  have h1 : (D.vtxIso v).toFunctor.map f = (D.vtxIso v).toFunctor.map g := Subtype.ext hfg
  have h2 := congrArg (D.vtxIso v).invFunctor.map h1
  have hlf := Functor.congr_hom (D.vtxIso v).left_inv f
  have hlg := Functor.congr_hom (D.vtxIso v).left_inv g
  simp only [Functor.comp_map, Functor.id_map] at hlf hlg
  have h3 := hlf.symm.trans (h2.trans hlg)
  exact (cancel_mono _).mp ((cancel_epi _).mp (by simpa only [Category.assoc] using h3))

/-- Each vertex embedding `D.vtxToG v` is injective on objects. -/
theorem vtxToG_obj_injective (v : D.Γ.V) : Function.Injective (D.vtxToG v).obj :=
  ((totalMap_injective_iff_obj_injective_and_faithful _).mp (D.vtxToG_totalMap_injective v)).1

/-- At the root `r = D.treeRep.root`, `(D.vtxToG r).obj : 𝒢_r^(0) → G` is bijective. -/
theorem vtxToG_root_obj_bijective : Function.Bijective (D.vtxToG D.treeRep.root).obj := by
  refine ⟨D.vtxToG_obj_injective D.treeRep.root, fun x ↦ ?_⟩
  have hx : x ∈ (M.vertexAction.sectionStabilizer (D.vSec D.treeRep.root)).objs := by
    rw [M.vertexAction.sectionStabilizer_objs, D.vSec_root_dom]; trivial
  refine ⟨(D.vtxIso D.treeRep.root).invFunctor.obj ⟨x, hx⟩, ?_⟩
  exact congrArg Subtype.val (Functor.congr_obj (D.vtxIso D.treeRep.root).right_inv ⟨x, hx⟩)

private lemma cast_vtxToG {v₁ v₂ : D.Γ.V} (hv : v₁ = v₂) :
    groupoidCastFunctor D.𝒢.vertexGroupoid hv ⋙ D.vtxToG v₂ = D.vtxToG v₁ := by
  subst hv; rfl

private lemma mem_rev_orient_iff (e : D.Γ.E) : D.Γ.rev e ∈ D.orient ↔ e ∉ D.orient :=
  SerreGraph.IsOrientation.mem_rev_iff D.Γ D.hO e

/-- For `e ∉ D.orient`, `D.𝒢.α e` is inclusion `Stab_G(σ_e) ↪ Stab_G(σ_{tgt e})`. -/
theorem α_inclusion_of_not_mem_orient {e : D.Γ.E} (he : e ∉ D.orient) :
    D.𝒢.α e ⋙ D.vtxToG (D.Γ.tgt e) = D.edgeToG e := by
  have h1 : D.𝒢.αSrc (D.Γ.rev e) ⋙ D.vtxToG (D.Γ.src (D.Γ.rev e)) = D.edgeToG (D.Γ.rev e) :=
    D.αSrc_inclusion_of_mem_orient ((D.mem_rev_orient_iff e).mpr he)
  have h1' : (groupoidCastFunctor D.𝒢.edgeGroupoid (D.Γ.toGeomEdge_rev e) ⋙ D.𝒢.α e) ⋙
      D.vtxToG (D.Γ.tgt e) = D.edgeToG (D.Γ.rev e) := by
    have h2 : D.𝒢.αSrc (D.Γ.rev e) ⋙ D.vtxToG (D.Γ.tgt e) = D.edgeToG (D.Γ.rev e) := h1
    rwa [D.𝒢.αSrc_rev e] at h2
  calc D.𝒢.α e ⋙ D.vtxToG (D.Γ.tgt e)
      = 𝟭 _ ⋙ (D.𝒢.α e ⋙ D.vtxToG (D.Γ.tgt e)) := (Functor.id_comp _).symm
    _ = (groupoidCastFunctor D.𝒢.edgeGroupoid (D.Γ.toGeomEdge_rev e).symm ⋙
          groupoidCastFunctor D.𝒢.edgeGroupoid (D.Γ.toGeomEdge_rev e)) ⋙
          (D.𝒢.α e ⋙ D.vtxToG (D.Γ.tgt e)) := by
        rw [groupoidCastFunctor_comp, groupoidCastFunctor_refl]
    _ = groupoidCastFunctor D.𝒢.edgeGroupoid (D.Γ.toGeomEdge_rev e).symm ⋙
          ((groupoidCastFunctor D.𝒢.edgeGroupoid (D.Γ.toGeomEdge_rev e) ⋙ D.𝒢.α e) ⋙
            D.vtxToG (D.Γ.tgt e)) := by simp only [Functor.assoc]
    _ = groupoidCastFunctor D.𝒢.edgeGroupoid (D.Γ.toGeomEdge_rev e).symm ⋙
          D.edgeToG (D.Γ.rev e) := by rw [h1']
    _ = D.edgeToG e := D.edgeIso_rev e

/-- On tree darts `e ∈ D.T.darts`, `D.𝒢.αSrc e` is inclusion
`Stab_G(σ_e) ↪ Stab_G(σ_{src e})`. -/
theorem αSrc_inclusion_of_mem_tree {e : D.Γ.E} (he : e ∈ D.T.darts) :
    D.𝒢.αSrc e ⋙ D.vtxToG (D.Γ.src e) = D.edgeToG e := by
  have h1 : D.𝒢.α (D.Γ.rev e) ⋙ D.vtxToG (D.Γ.tgt (D.Γ.rev e)) = D.edgeToG (D.Γ.rev e) :=
    D.α_inclusion_of_mem_tree (D.T.rev_mem e he)
  calc D.𝒢.αSrc e ⋙ D.vtxToG (D.Γ.src e)
      = groupoidCastFunctor D.𝒢.edgeGroupoid (D.Γ.toGeomEdge_rev e).symm ⋙
          D.𝒢.α (D.Γ.rev e) ⋙
            (groupoidCastFunctor D.𝒢.vertexGroupoid (D.Γ.tgt_rev e) ⋙ D.vtxToG (D.Γ.src e)) := rfl
    _ = groupoidCastFunctor D.𝒢.edgeGroupoid (D.Γ.toGeomEdge_rev e).symm ⋙
          (D.𝒢.α (D.Γ.rev e) ⋙ D.vtxToG (D.Γ.tgt (D.Γ.rev e))) := by
        rw [D.cast_vtxToG (D.Γ.tgt_rev e)]
    _ = groupoidCastFunctor D.𝒢.edgeGroupoid (D.Γ.toGeomEdge_rev e).symm ⋙
          D.edgeToG (D.Γ.rev e) := by rw [h1]
    _ = D.edgeToG e := D.edgeIso_rev e

/-- On tree darts `e ∈ D.T.darts`, `D.vtxToG` takes the same object value on `(αSrc e).obj z` and
`(α e).obj z`. -/
theorem vtxToG_αSrc_obj_eq_α_obj_of_mem_tree {e : D.Γ.E} (he : e ∈ D.T.darts)
    (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)) :
    (D.vtxToG (D.Γ.src e)).obj ((D.𝒢.αSrc e).obj z) =
      (D.vtxToG (D.Γ.tgt e)).obj ((D.𝒢.α e).obj z) :=
  (Functor.congr_obj (D.αSrc_inclusion_of_mem_tree he) z).trans
    (Functor.congr_obj (D.α_inclusion_of_mem_tree he) z).symm

/-- `D.vtxToG` is invariant under the spanning-tree root identification `D.𝒢.rootObj`: for every
vertex `v : D.Γ.V` and object `x : D.𝒢.vertexGroupoid v`,
`(D.vtxToG v).obj x = (D.vtxToG D.treeRep.root).obj (D.𝒢.rootObj D.isRootedAt v x)`. -/
theorem vtxToG_obj_rootObj (v : D.Γ.V) (x : D.𝒢.vertexGroupoid v) :
    (D.vtxToG v).obj x = (D.vtxToG D.treeRep.root).obj (D.𝒢.rootObj D.isRootedAt v x) := by
  let ΓT := D.Γ.restrict D.T.darts D.T.rev_mem
  let 𝒢T := D.𝒢.restrictSpanningTree D.T
  let P := 𝒢T.toGraphOfPartialIsos
  have hstep : ∀ (d : ΓT.E) (y : (P.edgeIso d).dom),
      (D.vtxToG (ΓT.tgt d)).obj ((P.edgeIso d).toEquiv y).1 = (D.vtxToG (ΓT.src d)).obj y.1 := by
    intro d y; obtain ⟨zT, hzT⟩ := y.2
    let eSrc := Equiv.ofInjective (𝒢T.αSrc d).obj (𝒢T.αSrc_obj_injective d)
    let eTgt := Equiv.ofInjective (𝒢T.α d).obj (𝒢T.α_obj_injective d)
    have hval : ((P.edgeIso d).toEquiv y).1 = (𝒢T.α d).obj zT := by
      change (eTgt (eSrc.symm y)).1 = _; rw [eSrc.symm_apply_eq.mpr (Subtype.ext hzT.symm)]; rfl
    have hlift := SerreGraph.GeomEdge.lift_toGeomEdge ΓT
      (fun f ↦ D.Γ.toGeomEdge f.1) (fun f ↦ D.Γ.toGeomEdge_rev f.1) d
    let z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge d.1) := Equiv.cast (congrArg D.𝒢.edgeGroupoid hlift) zT
    have hαSrc : (𝒢T.αSrc d).obj zT = (D.𝒢.αSrc d.1).obj z := by
      have hlift_rev := SerreGraph.GeomEdge.lift_toGeomEdge ΓT
        (fun f ↦ D.Γ.toGeomEdge f.1) (fun f ↦ D.Γ.toGeomEdge_rev f.1) (ΓT.rev d)
      have hcast_eq : Equiv.cast (congrArg D.𝒢.edgeGroupoid hlift_rev)
          (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev d).symm) zT) =
          Equiv.cast (congrArg D.𝒢.edgeGroupoid (D.Γ.toGeomEdge_rev d.1).symm) z := by
        exact eq_of_heq (((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)).trans
          (cast_heq _ _).symm)
      change Equiv.cast (congrArg D.𝒢.vertexGroupoid (D.Γ.tgt_rev d.1))
        ((D.𝒢.α (D.Γ.rev d.1)).obj (Equiv.cast (congrArg D.𝒢.edgeGroupoid hlift_rev)
          (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev d).symm) zT))) =
        Equiv.cast (congrArg D.𝒢.vertexGroupoid (D.Γ.tgt_rev d.1))
          ((D.𝒢.α (D.Γ.rev d.1)).obj
            (Equiv.cast (congrArg D.𝒢.edgeGroupoid (D.Γ.toGeomEdge_rev d.1).symm) z))
      rw [hcast_eq]
    rw [hval, ← hzT, hαSrc]
    exact (D.vtxToG_αSrc_obj_eq_α_obj_of_mem_tree d.2 z).symm
  have hpath : ∀ {a b : ΓT.V} (p : ΓT.Path a b) (y : (P.pathIso p).dom),
      (D.vtxToG b).obj ((P.pathIso p).toEquiv y).1 = (D.vtxToG a).obj y.1 := by
    intro a b p; induction p with
    | nil => intro y; rfl
    | @cons b c q f ih =>
      intro y; obtain ⟨f0, rfl, rfl⟩ := f
      have hcomp := P.pathIso_cons q ⟨f0, rfl, rfl⟩
      have hy' : y.1 ∈ ((P.pathIso q).trans (P.dartIso ⟨f0, rfl, rfl⟩)).dom := hcomp ▸ y.2
      have h3 : (D.vtxToG (ΓT.tgt f0)).obj ((P.pathIso (q.cons ⟨f0, rfl, rfl⟩)).toEquiv y).1 =
          (D.vtxToG (ΓT.tgt f0)).obj ((P.edgeIso f0).toEquiv
            ⟨((P.pathIso q).toEquiv ⟨y.1, hy'.1⟩).1, (P.dartIso_mk_rfl f0) ▸ hy'.2⟩).1 := by
        rw [PartialIso.toEquiv_congr hcomp y.2]
        exact congrArg (D.vtxToG (ΓT.tgt f0)).obj
          (PartialIso.toEquiv_congr (P.dartIso_mk_rfl f0) hy'.2)
      rw [h3, hstep f0, ih ⟨y.1, hy'.1⟩]
  obtain ⟨p, -, hx, hroot⟩ := D.𝒢.exists_treePath_to_rootObj D.isRootedAt v x
  rw [← hroot]; exact (hpath p ⟨x, hx⟩).symm

/-- For `e ∉ D.orient`, `(D.eSec e).dom ⊆ (D.vSec (D.Γ.tgt e)).dom`. -/
theorem eSec_dom_sub_tgt_of_not_mem_orient {e : D.Γ.E} (he : e ∉ D.orient) :
    (D.eSec e).dom ⊆ (D.vSec (D.Γ.tgt e)).dom := by
  rw [← D.eSec_dom_rev e, ← D.Γ.src_rev e]
  exact D.eSec_dom_sub_src_of_mem_orient ((D.mem_rev_orient_iff e).mpr he)

/-- For `e ∉ D.orient`, `t(σ_e(x)) = σ_{tgt e}(x)`. -/
theorem eSec_tgt_of_not_mem_orient {e : D.Γ.E} (he : e ∉ D.orient) (x : (D.eSec e).dom)
    (ht : x.1 ∈ (D.vSec (D.Γ.tgt e)).dom) :
    F.tgt ((D.eSec e).toFun x) = (D.vSec (D.Γ.tgt e)).toFun ⟨x.1, ht⟩ := by
  have hx' : x.1 ∈ (D.eSec (D.Γ.rev e)).dom := (D.eSec_dom_rev e).symm ▸ x.2
  rw [F.tgt_def, D.eSec_rev e x hx']
  have h1 := D.eSec_src_of_mem_orient ((D.mem_rev_orient_iff e).mpr he) ⟨x.1, hx'⟩
    (D.Γ.src_rev e ▸ ht)
  exact h1.trans (ps_toFun_eq (congrArg D.vSec (D.Γ.src_rev e)) _ ht rfl)

/-- For `e ∉ D.orient`, `o(σ_e(x)) = g_{e, z} • σ_{src e}(y)`. -/
theorem eSec_src_of_not_mem_orient {e : D.Γ.E} (he : e ∉ D.orient)
    (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e))
    (hdom : (D.edgeToG e).obj z ∈ (D.eSec e).dom)
    (hs : (D.vtxToG (D.Γ.src e)).obj ((D.𝒢.αSrc e).obj z) ∈ (D.vSec (D.Γ.src e)).dom)
    (hm : M.vertexAction.momentum ((D.vSec (D.Γ.src e)).toFun ⟨_, hs⟩) =
      (D.vtxToG (D.Γ.src e)).obj ((D.𝒢.αSrc e).obj z)) :
    F.src ((D.eSec e).toFun ⟨_, hdom⟩) =
      M.vertexAction.smul (D.edgeHom e z) ((D.vSec (D.Γ.src e)).toFun ⟨_, hs⟩) hm := by
  have hrev : D.Γ.rev e ∈ D.orient := (D.mem_rev_orient_iff e).mpr he
  let z' : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge (D.Γ.rev e)) :=
    Equiv.cast (congrArg D.𝒢.edgeGroupoid (D.Γ.toGeomEdge_rev e).symm) z
  have hz'_eq : (D.edgeToG (D.Γ.rev e)).obj z' = (D.edgeToG e).obj z :=
    Functor.congr_obj (D.edgeIso_rev e) z
  have hdom' : (D.edgeToG (D.Γ.rev e)).obj z' ∈ (D.eSec (D.Γ.rev e)).dom := by
    rw [hz'_eq, D.eSec_dom_rev]; exact hdom
  have hdom_rev : (D.edgeToG e).obj z ∈ (D.eSec (D.Γ.rev e)).dom := (D.eSec_dom_rev e).symm ▸ hdom
  have hsrc_rev : F.src ((D.eSec e).toFun ⟨_, hdom⟩) =
      F.tgt ((D.eSec (D.Γ.rev e)).toFun ⟨_, hdom'⟩) := by
    rw [← F.tgt_rev ((D.eSec e).toFun ⟨_, hdom⟩), D.eSec_rev e ⟨_, hdom⟩ hdom_rev]
    exact congrArg F.tgt (congrArg (D.eSec (D.Γ.rev e)).toFun (Subtype.ext hz'_eq.symm))
  have hc : Equiv.cast (congrArg D.𝒢.edgeGroupoid (D.Γ.toGeomEdge_rev e)) z' = z :=
    eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
  have ht_obj : (D.vtxToG (D.Γ.tgt (D.Γ.rev e))).obj ((D.𝒢.α (D.Γ.rev e)).obj z') =
      (D.vtxToG (D.Γ.src e)).obj ((D.𝒢.αSrc e).obj z) := by
    rw [D.𝒢.α_rev_obj e z', hc]
    exact Functor.congr_obj (D.cast_vtxToG (D.Γ.tgt_rev e).symm) ((D.𝒢.αSrc e).obj z)
  have hs_obj : (D.vtxToG (D.Γ.src (D.Γ.rev e))).obj ((D.𝒢.αSrc (D.Γ.rev e)).obj z') =
      (D.vtxToG (D.Γ.tgt e)).obj ((D.𝒢.α e).obj z) := by
    have h2 : (D.vtxToG (D.Γ.src (D.Γ.rev e))).obj ((D.𝒢.αSrc (D.Γ.rev e)).obj z') =
        (D.vtxToG (D.Γ.tgt e)).obj
          (Equiv.cast (congrArg D.𝒢.vertexGroupoid (D.Γ.src_rev e))
            ((D.𝒢.αSrc (D.Γ.rev e)).obj z')) :=
      (Functor.congr_obj (D.cast_vtxToG (D.Γ.src_rev e)) _).symm
    have hsr : D.Γ.src_rev e = rfl := Subsingleton.elim _ _
    rw [h2, hsr]
    change (D.vtxToG (D.Γ.tgt e)).obj ((D.𝒢.αSrc (D.Γ.rev e)).obj z') = _
    rw [D.𝒢.αSrc_rev_obj e z', hc]
  have ht' := D.vtxToG_obj_mem_dom (D.Γ.tgt (D.Γ.rev e)) ((D.𝒢.α (D.Γ.rev e)).obj z')
  have hm' : M.vertexAction.momentum (F.tgt ((D.eSec (D.Γ.rev e)).toFun ⟨_, hdom'⟩)) =
      (D.vtxToG (D.Γ.src (D.Γ.rev e))).obj ((D.𝒢.αSrc (D.Γ.rev e)).obj z') := by
    rw [← M.momentumE_eq_momentum_tgt, (D.eSec (D.Γ.rev e)).proj_apply]
    exact (Functor.congr_obj (D.αSrc_inclusion_of_mem_orient hrev) z').symm
  have htgt_eq := D.eSec_tgt_of_mem_orient hrev z' hdom' ht' hm'
  have hv_eq : (D.vSec (D.Γ.tgt (D.Γ.rev e))).toFun ⟨_, ht'⟩ =
      (D.vSec (D.Γ.src e)).toFun ⟨_, hs⟩ :=
    ps_toFun_eq (congrArg D.vSec (D.Γ.tgt_rev e)) ht' hs ht_obj
  have hs_obj' : ((D.vtxIso (D.Γ.src (D.Γ.rev e))).toFunctor.obj
      ((D.𝒢.αSrc (D.Γ.rev e)).obj z')).1 =
      ((D.vtxIso (D.Γ.tgt e)).toFunctor.obj ((D.𝒢.α e).obj z)).1 := hs_obj
  have ht_obj' : ((D.vtxIso (D.Γ.tgt (D.Γ.rev e))).toFunctor.obj
      ((D.𝒢.α (D.Γ.rev e)).obj z')).1 =
      ((D.vtxIso (D.Γ.src e)).toFunctor.obj ((D.𝒢.αSrc e).obj z)).1 := ht_obj
  have hrev_hom := D.edgeHom_rev e z hs_obj' ht_obj'.symm
  have hinv_hom : eqToHom ht_obj'.symm ≫ Groupoid.inv (D.edgeHom (D.Γ.rev e) z') ≫
      eqToHom hs_obj' = D.edgeHom e z := by
    rw [hrev_hom]
    simp only [groupoidInv_comp, groupoidInv_eqToHom, groupoidInv_inv, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hsrc_rev]
  calc F.tgt ((D.eSec (D.Γ.rev e)).toFun ⟨_, hdom'⟩)
      = M.vertexAction.smul (Groupoid.inv (D.edgeHom (D.Γ.rev e) z'))
          (M.vertexAction.smul (D.edgeHom (D.Γ.rev e) z')
            (F.tgt ((D.eSec (D.Γ.rev e)).toFun ⟨_, hdom'⟩)) hm')
          (M.vertexAction.momentum_smul _ _ _) :=
        (M.vertexAction.groupoidInv_smul_smul _ _ _).symm
    _ = M.vertexAction.smul (D.edgeHom e z) ((D.vSec (D.Γ.src e)).toFun ⟨_, hs⟩) hm :=
        M.vertexAction.smul_congr ht_obj' hs_obj' hinv_hom (htgt_eq.trans hv_eq) _ _

/-- On tree darts `e ∈ D.T.darts`, `o(σ_e(x)) = σ_{src e}(x)` regardless of orientation. -/
theorem eSec_src_of_mem_tree {e : D.Γ.E} (he : e ∈ D.T.darts) (x : (D.eSec e).dom)
    (hs : x.1 ∈ (D.vSec (D.Γ.src e)).dom) :
    F.src ((D.eSec e).toFun x) = (D.vSec (D.Γ.src e)).toFun ⟨x.1, hs⟩ := by
  by_cases ho : e ∈ D.orient
  · exact D.eSec_src_of_mem_orient ho x hs
  · have hx_obj : x.1 ∈ (M.edgeSectionStabilizer (D.eSec e)).objs :=
      (M.edgeSectionStabilizer_objs _).symm ▸ x.2
    let z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e) := (D.edgeIso e).invFunctor.obj ⟨x.1, hx_obj⟩
    have hz_val : (D.edgeToG e).obj z = x.1 :=
      congrArg Subtype.val (Functor.congr_obj (D.edgeIso e).right_inv ⟨x.1, hx_obj⟩)
    have hsrc_val : ((D.vtxIso (D.Γ.src e)).toFunctor.obj ((D.𝒢.αSrc e).obj z)).1 = x.1 :=
      (Functor.congr_obj (D.αSrc_inclusion_of_mem_tree he) z).trans hz_val
    have htgt_val : ((D.vtxIso (D.Γ.tgt e)).toFunctor.obj ((D.𝒢.α e).obj z)).1 = x.1 :=
      (Functor.congr_obj (D.α_inclusion_of_mem_tree he) z).trans hz_val
    have hs' : ((D.vtxIso (D.Γ.src e)).toFunctor.obj ((D.𝒢.αSrc e).obj z)).1 ∈
        (D.vSec (D.Γ.src e)).dom := hsrc_val.symm ▸ hs
    have h1 := D.eSec_src_of_not_mem_orient ho z (hz_val ▸ x.2) hs' ((D.vSec _).proj_apply _)
    have htree := D.edgeHom_tree he z (hsrc_val.trans htgt_val.symm)
    have hsm : M.vertexAction.smul (D.edgeHom e z)
        ((D.vSec (D.Γ.src e)).toFun ⟨_, hs'⟩) ((D.vSec _).proj_apply _) =
        (D.vSec (D.Γ.src e)).toFun ⟨_, hs'⟩ := by
      calc M.vertexAction.smul (D.edgeHom e z)
            ((D.vSec (D.Γ.src e)).toFun ⟨_, hs'⟩) ((D.vSec _).proj_apply _)
          = M.vertexAction.smul (eqToHom (hsrc_val.trans htgt_val.symm))
              ((D.vSec (D.Γ.src e)).toFun ⟨_, hs'⟩) ((D.vSec _).proj_apply _) :=
            M.vertexAction.smul_congr rfl rfl (by simp [htree]) rfl _ _
        _ = (D.vSec (D.Γ.src e)).toFun ⟨_, hs'⟩ :=
            M.vertexAction.eqToHom_smul (hsrc_val.trans htgt_val.symm) _ _
    exact (congrArg F.src (congrArg (D.eSec e).toFun (Subtype.ext hz_val.symm))).trans
      ((h1.trans hsm).trans (congrArg (D.vSec (D.Γ.src e)).toFun (Subtype.ext hsrc_val)))

/-- On tree darts `e ∈ D.T.darts`, `t(σ_e(x)) = σ_{tgt e}(x)` regardless of orientation. -/
theorem eSec_tgt_of_mem_tree {e : D.Γ.E} (he : e ∈ D.T.darts) (x : (D.eSec e).dom)
    (ht : x.1 ∈ (D.vSec (D.Γ.tgt e)).dom) :
    F.tgt ((D.eSec e).toFun x) = (D.vSec (D.Γ.tgt e)).toFun ⟨x.1, ht⟩ := by
  have hx' : x.1 ∈ (D.eSec (D.Γ.rev e)).dom := (D.eSec_dom_rev e).symm ▸ x.2
  rw [F.tgt_def, D.eSec_rev e x hx']
  exact (D.eSec_src_of_mem_tree (D.T.rev_mem e he) ⟨x.1, hx'⟩ (D.Γ.src_rev e ▸ ht)).trans
    (ps_toFun_eq (congrArg D.vSec (D.Γ.src_rev e)) _ ht rfl)

end Desingularization

/-! ## 2. Component-Coherent Basepoints and Partial Sections -/

section MinSection

private noncomputable def pMinSec {X : Type u} {Y : Type w} (π : Y → X) (N : Y → ℕ)
    (P : Set Y) : PartialSection π where
  dom := {x : X | ∃ m : ℕ, ∃ y ∈ P, π y = x ∧ N y = m}
  toFun x := by classical exact Classical.choose (Nat.find_spec x.2)
  proj_apply x := by classical exact (Classical.choose_spec (Nat.find_spec x.2)).2.1

private lemma pMinSec_mem {X : Type u} {Y : Type w} (π : Y → X) (N : Y → ℕ) (P : Set Y)
    (x : (pMinSec π N P).dom) : (pMinSec π N P).toFun x ∈ P := by
  classical exact (Classical.choose_spec (Nat.find_spec x.2)).1

private lemma pMinSec_N_le {X : Type u} {Y : Type w} (π : Y → X) (N : Y → ℕ) (P : Set Y)
    {y : Y} (hy : y ∈ P) :
    ∃ hx : π y ∈ (pMinSec π N P).dom, N ((pMinSec π N P).toFun ⟨π y, hx⟩) ≤ N y := by
  classical
  have hx : ∃ m : ℕ, ∃ y' ∈ P, π y' = π y ∧ N y' = m := ⟨N y, y, hy, rfl, rfl⟩
  refine ⟨hx, ?_⟩
  have hspec := Classical.choose_spec (Nat.find_spec hx)
  have heq : N ((pMinSec π N P).toFun ⟨π y, hx⟩) = Nat.find hx := by
    change N (@Classical.choose _ _ (@Nat.find_spec _ (Classical.decPred _) hx)) = _
    exact hspec.2.2
  rw [heq]; exact Nat.find_min' hx ⟨y, hy, rfl, rfl⟩

end MinSection

section ComponentCoherent
variable {G : Type u} [Groupoid.{v} G]

private def connRel (G : Type u) [Groupoid.{v} G] : Setoid G where
  r x y := Nonempty (x ⟶ y)
  iseqv :=
    { refl := fun x ↦ ⟨𝟙 x⟩
      symm := fun ⟨f⟩ ↦ ⟨Groupoid.inv f⟩
      trans := fun ⟨f⟩ ⟨g⟩ ↦ ⟨f ≫ g⟩ }

/-- Canonical representative object in the connected component of `x : G`. -/
noncomputable def basePt (x : G) : G := (_root_.Quotient.mk (connRel G) x).out

/-- Objects connected by a morphism share the same canonical component basepoint. -/
theorem basePt_eq_of_hom {x y : G} (f : x ⟶ y) : basePt x = basePt y :=
  congrArg _root_.Quotient.out (_root_.Quotient.sound (s := connRel G) ⟨f⟩)

/-- `basePt` is idempotent. -/
@[simp] theorem basePt_idem (x : G) : basePt (basePt x) = basePt x :=
  congrArg _root_.Quotient.out (_root_.Quotient.out_eq (_root_.Quotient.mk (connRel G) x))

/-- Chosen connecting morphism `basePt x ⟶ x` in `G` (equal to `eqToHom` at basepoints). -/
noncomputable def connHom (x : G) : basePt x ⟶ x := by
  classical
  exact if h : basePt x = x then eqToHom h
    else Classical.choice (_root_.Quotient.exact
      (_root_.Quotient.out_eq (_root_.Quotient.mk (connRel G) x)))

/-- At a fixed point `basePt x = x`, `connHom x` is `eqToHom`. -/
theorem connHom_of_eq {x : G} (h : basePt x = x) : connHom x = eqToHom h := by
  classical simp [connHom, h]

/-- Propagate a vertex partial section `τ` from basepoints across connected components via
`connHom`. -/
noncomputable def propagateV {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F)
    (τ : PartialSection M.vertexAction.momentum) : PartialSection M.vertexAction.momentum where
  dom := {x : G | basePt x ∈ τ.dom}
  toFun x := M.vertexAction.smul (connHom x.1) (τ.toFun ⟨basePt x.1, x.2⟩) (τ.proj_apply _)
  proj_apply _ := M.vertexAction.momentum_smul _ _ _

/-- Membership in `(propagateV M τ).dom` reduces to membership of `basePt x` in `τ.dom`. -/
@[simp] theorem mem_propagateV_dom {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F)
    (τ : PartialSection M.vertexAction.momentum) {x : G} :
    x ∈ (propagateV M τ).dom ↔ basePt x ∈ τ.dom := Iff.rfl

/-- `(propagateV M τ).dom` is saturated under connected components of `G`. -/
theorem propagateV_dom_conn {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F)
    (τ : PartialSection M.vertexAction.momentum) {x y : G} (f : x ⟶ y)
    (hx : x ∈ (propagateV M τ).dom) : y ∈ (propagateV M τ).dom := by
  rw [mem_propagateV_dom] at hx ⊢; rw [← basePt_eq_of_hom f]; exact hx

/-- If `x ∈ (propagateV M τ).dom`, then `basePt x ∈ (propagateV M τ).dom`. -/
theorem propagateV_dom_basePt {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F)
    (τ : PartialSection M.vertexAction.momentum) {x : G} (hx : x ∈ (propagateV M τ).dom) :
    basePt x ∈ (propagateV M τ).dom := by
  rw [mem_propagateV_dom] at hx ⊢; rw [basePt_idem]; exact hx

/-- At a basepoint `basePt b = b`, `propagateV M τ` agrees with `τ`. -/
theorem propagateV_apply_basePt {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F)
    (τ : PartialSection M.vertexAction.momentum) {b : G} (hb_eq : basePt b = b)
    (hb : b ∈ (propagateV M τ).dom) (hb' : b ∈ τ.dom) :
    (propagateV M τ).toFun ⟨b, hb⟩ = τ.toFun ⟨b, hb'⟩ := by
  change M.vertexAction.smul (connHom b) (τ.toFun ⟨basePt b, hb⟩) _ = _
  rw [connHom_of_eq hb_eq, M.vertexAction.eqToHom_smul]
  exact congrArg τ.toFun (Subtype.ext hb_eq)

/-- Component coherence: `connHom x` transports `(propagateV M τ) (basePt x)` to
`(propagateV M τ) x`. -/
theorem propagateV_smul_connHom {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F)
    (τ : PartialSection M.vertexAction.momentum) {x : G} (hx : x ∈ (propagateV M τ).dom)
    (hb : basePt x ∈ (propagateV M τ).dom) :
    M.vertexAction.smul (connHom x) ((propagateV M τ).toFun ⟨basePt x, hb⟩)
      ((propagateV M τ).proj_apply _) = (propagateV M τ).toFun ⟨x, hx⟩ :=
  M.vertexAction.smul_congr rfl rfl (by simp)
    (propagateV_apply_basePt M τ (basePt_idem x) hb hx) _ _

/-- Any vertex `v` in the `G`-saturation of `(propagateV M τ).range` is transported onto
`(propagateV M τ)` at its own fiber by an isotropy arrow `g : μ(v) ⟶ μ(v)`. -/
theorem propagateV_isotropy {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F)
    (τ : PartialSection M.vertexAction.momentum) {v : F.V}
    (hv : v ∈ M.vertexAction.saturation (propagateV M τ).range) :
    ∃ (hx : M.vertexAction.momentum v ∈ (propagateV M τ).dom)
      (g : M.vertexAction.momentum v ⟶ M.vertexAction.momentum v),
      M.vertexAction.smul g v rfl = (propagateV M τ).toFun ⟨M.vertexAction.momentum v, hx⟩ := by
  obtain ⟨_, ⟨z, rfl⟩, h, hh⟩ := hv
  have hmom_z := (propagateV M τ).proj_apply z
  let h' : z.1 ⟶ M.vertexAction.momentum v := eqToHom hmom_z.symm ≫ h
  have hh' : M.vertexAction.smul h' ((propagateV M τ).toFun z) hmom_z = v :=
    (M.vertexAction.smul_congr hmom_z.symm rfl (by simp [h']) rfl _ _).trans hh
  have hx := propagateV_dom_conn M τ h' z.2
  have hb_eq : basePt z.1 = basePt (M.vertexAction.momentum v) := basePt_eq_of_hom h'
  let g : M.vertexAction.momentum v ⟶ M.vertexAction.momentum v :=
    Groupoid.inv h' ≫ Groupoid.inv (connHom z.1) ≫ eqToHom hb_eq ≫ connHom _
  refine ⟨hx, g, ?_⟩
  have h1 : M.vertexAction.smul (Groupoid.inv h') v rfl = (propagateV M τ).toFun z :=
    (M.vertexAction.smul_congr rfl rfl (by simp) hh'.symm _ _).trans
      (M.vertexAction.groupoidInv_smul_smul h' _ _)
  have h2 : M.vertexAction.smul (Groupoid.inv (connHom z.1)) ((propagateV M τ).toFun z) hmom_z =
      τ.toFun ⟨basePt z.1, z.2⟩ := M.vertexAction.groupoidInv_smul_smul (connHom z.1) _ _
  have h3 : M.vertexAction.smul (eqToHom hb_eq) (τ.toFun ⟨basePt z.1, z.2⟩) (τ.proj_apply _) =
      τ.toFun ⟨basePt (M.vertexAction.momentum v), hx⟩ :=
    (M.vertexAction.eqToHom_smul hb_eq _ _).trans (congrArg τ.toFun (Subtype.ext hb_eq))
  calc M.vertexAction.smul g v rfl
      = M.vertexAction.smul (Groupoid.inv (connHom z.1) ≫ eqToHom hb_eq ≫ connHom _)
          (M.vertexAction.smul (Groupoid.inv h') v rfl) (M.vertexAction.momentum_smul _ _ _) :=
        M.vertexAction.comp_smul _ _ _ _
    _ = M.vertexAction.smul (Groupoid.inv (connHom z.1) ≫ eqToHom hb_eq ≫ connHom _)
          ((propagateV M τ).toFun z) hmom_z :=
        M.vertexAction.smul_congr rfl rfl (by simp) h1 _ _
    _ = M.vertexAction.smul (eqToHom hb_eq ≫ connHom _)
          (M.vertexAction.smul (Groupoid.inv (connHom z.1)) ((propagateV M τ).toFun z) hmom_z)
          (M.vertexAction.momentum_smul _ _ _) :=
        M.vertexAction.comp_smul _ _ _ _
    _ = M.vertexAction.smul (eqToHom hb_eq ≫ connHom _)
          (τ.toFun ⟨basePt z.1, z.2⟩) (τ.proj_apply _) :=
        M.vertexAction.smul_congr rfl rfl (by simp) h2 _ _
    _ = M.vertexAction.smul (connHom _)
          (M.vertexAction.smul (eqToHom hb_eq) (τ.toFun ⟨basePt z.1, z.2⟩) (τ.proj_apply _))
          (M.vertexAction.momentum_smul _ _ _) :=
        M.vertexAction.comp_smul _ _ _ _
    _ = M.vertexAction.smul (connHom _)
          (τ.toFun ⟨basePt (M.vertexAction.momentum v), hx⟩) (τ.proj_apply _) :=
        M.vertexAction.smul_congr rfl rfl (by simp) h3 _ _
    _ = (propagateV M τ).toFun ⟨M.vertexAction.momentum v, hx⟩ := rfl

/-- Propagate an edge partial section `τ` from basepoints across connected components via
`connHom`. -/
noncomputable def propagateE {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F)
    (τ : PartialSection M.momentumE) : PartialSection M.momentumE where
  dom := {x : G | basePt x ∈ τ.dom}
  toFun x := M.smulE (connHom x.1) (τ.toFun ⟨basePt x.1, x.2⟩)
    ((M.momentumE_def _).symm.trans (τ.proj_apply _))
  proj_apply _ := M.momentumE_smulE _ _ _

/-- Membership in `(propagateE M τ).dom` reduces to membership of `basePt x` in `τ.dom`. -/
@[simp] theorem mem_propagateE_dom {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F)
    (τ : PartialSection M.momentumE) {x : G} :
    x ∈ (propagateE M τ).dom ↔ basePt x ∈ τ.dom := Iff.rfl

/-- `(propagateE M τ).dom` is saturated under connected components of `G`. -/
theorem propagateE_dom_conn {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F)
    (τ : PartialSection M.momentumE) {x y : G} (f : x ⟶ y)
    (hx : x ∈ (propagateE M τ).dom) : y ∈ (propagateE M τ).dom := by
  rw [mem_propagateE_dom] at hx ⊢; rw [← basePt_eq_of_hom f]; exact hx

/-- At a basepoint `basePt b = b`, `propagateE M τ` agrees with `τ`. -/
theorem propagateE_apply_basePt {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F)
    (τ : PartialSection M.momentumE) {b : G} (hb_eq : basePt b = b)
    (hb : b ∈ (propagateE M τ).dom) (hb' : b ∈ τ.dom) :
    (propagateE M τ).toFun ⟨b, hb⟩ = τ.toFun ⟨b, hb'⟩ := by
  have h1 : (propagateE M τ).toFun ⟨b, hb⟩ =
      M.smulE (eqToHom hb_eq) (τ.toFun ⟨basePt b, hb⟩)
        ((M.momentumE_def _).symm.trans (τ.proj_apply _)) :=
    M.smulE_congr rfl rfl (by simp [connHom_of_eq hb_eq]) rfl _ _
  rw [h1, M.eqToHom_smulE]
  exact congrArg τ.toFun (Subtype.ext hb_eq)

private noncomputable def compParentedRaw {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F)
    (N : F.V → ℕ) : ℕ → PartialSection M.vertexAction.momentum
  | 0 => pMinSec M.vertexAction.momentum N
      {a : F.V | basePt (M.vertexAction.momentum a) = M.vertexAction.momentum a}
  | m + 1 =>
    let σk := propagateV M (compParentedRaw M N (parentIdx m))
    let W := ⋃ k ≤ m, M.vertexAction.saturation (propagateV M (compParentedRaw M N k)).range
    pMinSec M.vertexAction.momentum N
      {a : F.V | basePt (M.vertexAction.momentum a) = M.vertexAction.momentum a ∧ a ∉ W ∧
        ∃ h : M.vertexAction.momentum a ∈ σk.dom,
          F.dist (σk.toFun ⟨M.vertexAction.momentum a, h⟩) a = 1}
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le (parentIdx_le m)
  · omega

/-- Component-coherent parented greedy vertex partition of `F.V` by propagated partial sections
`σ n = propagateV M (τ n)`. -/
theorem exists_compCoherent_parented_partition {F : SerreGraph.{w, x}}
    (M : GroupoidGraphAction G F) (hconn : ∀ x : G, (M.fiberGraph x).Connected)
    [hcnt : ∀ x : G, Countable {v : F.V // M.vertexAction.momentum v = x}] :
    ∃ τ : ℕ → PartialSection M.vertexAction.momentum,
      let σ := fun n ↦ propagateV M (τ n)
      (σ 0).dom = Set.univ ∧
      (∀ m : ℕ, (σ (m + 1)).dom ⊆ (σ (parentIdx m)).dom) ∧
      (∀ (m : ℕ) (x : (σ (m + 1)).dom) (hx : x.1 ∈ (σ (parentIdx m)).dom),
        F.dist ((σ (parentIdx m)).toFun ⟨x.1, hx⟩) ((σ (m + 1)).toFun x) = 1) ∧
      Pairwise (fun i k ↦
        Disjoint (M.vertexAction.saturation (σ i).range)
          (M.vertexAction.saturation (σ k).range)) ∧
      (⋃ n, M.vertexAction.saturation (σ n).range) = Set.univ := by
  obtain ⟨N, hN_inj⟩ := IsFibered.exists_fiber_injection ⟨M.vertexAction.momentum_surjective, hcnt⟩
  let τ := compParentedRaw M N
  let σ : ℕ → PartialSection M.vertexAction.momentum := fun n ↦ propagateV M (τ n)
  let W : ℕ → Set F.V := fun m ↦ ⋃ k ≤ m, M.vertexAction.saturation (σ k).range
  let cand0 : Set F.V :=
    {a : F.V | basePt (M.vertexAction.momentum a) = M.vertexAction.momentum a}
  let cand : ℕ → Set F.V := fun m ↦
    {a : F.V | basePt (M.vertexAction.momentum a) = M.vertexAction.momentum a ∧ a ∉ W m ∧
      ∃ h : M.vertexAction.momentum a ∈ (σ (parentIdx m)).dom,
        F.dist ((σ (parentIdx m)).toFun ⟨M.vertexAction.momentum a, h⟩) a = 1}
  have hτ0 : τ 0 = pMinSec M.vertexAction.momentum N cand0 := by
    dsimp only [τ, cand0]; rw [compParentedRaw]
  have hτ_succ : ∀ m, τ (m + 1) = pMinSec M.vertexAction.momentum N (cand m) := fun m ↦ by
    dsimp only [τ, σ, W, cand]; rw [compParentedRaw]
  have hσ0_dom : (σ 0).dom = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨v, hv⟩ := M.vertexAction.momentum_surjective (basePt x)
    have hv_mem : v ∈ cand0 := by change basePt _ = _; rw [hv, basePt_idem]
    have hdom := (pMinSec_N_le M.vertexAction.momentum N cand0 hv_mem).1
    rw [hv] at hdom; rw [mem_propagateV_dom, hτ0]; exact hdom
  have hstep : ∀ (m : ℕ) (b : (τ (m + 1)).dom), (τ (m + 1)).toFun b ∈ cand m := fun m b ↦ by
    have hb' : b.1 ∈ (pMinSec M.vertexAction.momentum N (cand m)).dom := hτ_succ m ▸ b.2
    simpa [ps_toFun_eq (hτ_succ m) b.2 hb' rfl] using
      pMinSec_mem M.vertexAction.momentum N (cand m) ⟨b.1, hb'⟩
  have hW_sat : ∀ m, M.vertexAction.saturation (W m) = W m := fun m ↦
    (M.vertexAction.isSaturated_iff_orbitRel_isSaturated _).mpr <|
      isSaturated_iUnion M.vertexAction.orbitRel fun _ ↦
        isSaturated_iUnion M.vertexAction.orbitRel fun _ ↦ isSaturated_setoidSaturation _ _
  have hdom_sub : ∀ m, (σ (m + 1)).dom ⊆ (σ (parentIdx m)).dom := fun m x hx ↦ by
    have hmem := (hstep m ⟨basePt x, hx⟩).2.2.1
    rw [(τ (m + 1)).proj_apply ⟨basePt x, hx⟩] at hmem
    rw [mem_propagateV_dom] at hmem ⊢
    rwa [basePt_idem] at hmem
  have hdist : ∀ (m : ℕ) (x : (σ (m + 1)).dom) (hx : x.1 ∈ (σ (parentIdx m)).dom),
      F.dist ((σ (parentIdx m)).toFun ⟨x.1, hx⟩) ((σ (m + 1)).toFun x) = 1 := fun m x hx ↦ by
    obtain ⟨hp, hd⟩ := (hstep m ⟨basePt x.1, x.2⟩).2.2
    have hmom := (τ (m + 1)).proj_apply ⟨basePt x.1, x.2⟩
    have hb_dom : basePt x.1 ∈ (σ (parentIdx m)).dom := by rwa [hmom] at hp
    have hd' : F.dist ((σ (parentIdx m)).toFun ⟨basePt x.1, hb_dom⟩)
        ((τ (m + 1)).toFun ⟨basePt x.1, x.2⟩) = 1 := by
      rwa [ps_toFun_eq rfl hp hb_dom hmom] at hd
    rw [← propagateV_smul_connHom M (τ (parentIdx m)) hx hb_dom]
    exact (M.dist_smul_eq (connHom x.1) ((σ (parentIdx m)).proj_apply _)
      ((τ (m + 1)).proj_apply _)).trans hd'
  have hdisj : Pairwise fun i k ↦
      Disjoint (M.vertexAction.saturation (σ i).range)
        (M.vertexAction.saturation (σ k).range) := Pairwise.of_lt fun i k hik ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le i |>.trans_lt hik))
    have hdisj_W : Disjoint (M.vertexAction.saturation (σ (m + 1)).range) (W m) := by
      rw [← hW_sat m]; refine M.vertexAction.disjoint_saturation_of_subset_compl ?_
      rintro _ ⟨x, rfl⟩; rw [hW_sat m]; intro hmem
      have horb : M.vertexAction.orbitRel.r ((τ (m + 1)).toFun ⟨basePt x.1, x.2⟩)
          ((σ (m + 1)).toFun x) :=
        ⟨eqToHom ((τ (m + 1)).proj_apply _) ≫ connHom x.1 ≫
            eqToHom ((σ (m + 1)).proj_apply _).symm,
          M.vertexAction.smul_congr ((τ (m + 1)).proj_apply _)
            ((σ (m + 1)).proj_apply _)
            (by simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
              Category.id_comp, Category.comp_id]) rfl _ _⟩
      have hW_rel := (M.vertexAction.isSaturated_iff_orbitRel_isSaturated _).mp (hW_sat m)
      exact (hstep m ⟨basePt x.1, x.2⟩).2.1 (hW_rel (M.vertexAction.orbitRel.symm horb) hmem)
    exact (hdisj_W.mono_right (Set.subset_iUnion₂_of_subset i
      (Nat.lt_succ_iff.mp hik) Set.Subset.rfl :
        M.vertexAction.saturation (σ i).range ⊆ W m)).symm
  refine ⟨τ, hσ0_dom, hdom_sub, hdist, hdisj, ?_⟩
  let W_inf : Set F.V := ⋃ n, M.vertexAction.saturation (σ n).range
  change W_inf = Set.univ; by_contra hne_univ
  obtain ⟨z, hz_not⟩ := Set.nonempty_compl.mpr hne_univ
  let x := M.vertexAction.momentum z; have hx0 : x ∈ (σ 0).dom := hσ0_dom ▸ Set.mem_univ x
  have hv₀_W : (σ 0).toFun ⟨x, hx0⟩ ∈ W_inf :=
    Set.mem_iUnion.mpr ⟨0, M.vertexAction.subset_saturation _ ⟨⟨x, hx0⟩, rfl⟩⟩
  obtain ⟨p⟩ := (SerreGraph.preconnected_iff _).mp
    ((SerreGraph.connected_iff _).mp (hconn x)).2 ⟨_, (σ 0).proj_apply ⟨x, hx0⟩⟩ ⟨z, rfl⟩
  obtain ⟨e, _, hb_W, ha_not_W⟩ := SerreGraph.Path.exists_boundary_dart F
    ((M.fiberGraphIncl x).toPrefunctor.mapPath p) W_inf hv₀_W hz_not
  obtain ⟨k, _, ⟨y_k, rfl⟩, g, hg_eq⟩ := Set.mem_iUnion.mp hb_W
  let b : G := basePt y_k.1
  have hb_dom : b ∈ (σ k).dom := propagateV_dom_basePt M (τ k) y_k.2
  have hmom_b := (σ k).proj_apply ⟨b, hb_dom⟩
  have hmom_yk := (σ k).proj_apply y_k
  let gFull : b ⟶ M.vertexAction.momentum (F.src e) := connHom y_k.1 ≫ eqToHom hmom_yk.symm ≫ g
  have hgFull : M.vertexAction.smul gFull ((σ k).toFun ⟨b, hb_dom⟩) hmom_b = F.src e := by
    have h1 := propagateV_smul_connHom M (τ k) y_k.2 hb_dom
    have h2 : M.vertexAction.smul (eqToHom hmom_yk.symm ≫ g) ((σ k).toFun y_k) hmom_yk = F.src e :=
      (M.vertexAction.smul_congr hmom_yk.symm rfl (by simp) rfl _ _).trans hg_eq
    exact (M.vertexAction.comp_smul (connHom y_k.1) (eqToHom hmom_yk.symm ≫ g) _ hmom_b).trans
      ((M.vertexAction.smul_congr rfl rfl (by simp) h1 _ _).trans h2)
  have hsrc_mom := M.momentum_src_eq_tgt e
  let gInv : M.vertexAction.momentum (F.tgt e) ⟶ b := eqToHom hsrc_mom.symm ≫ Groupoid.inv gFull
  let a' : F.V := M.vertexAction.smul gInv (F.tgt e) rfl
  have ha'_mom : M.vertexAction.momentum a' = b := M.vertexAction.momentum_smul _ _ _
  have ha'_orb : M.vertexAction.orbitRel.r (F.tgt e) a' := ⟨gInv ≫ eqToHom ha'_mom.symm, by
    rw [M.vertexAction.comp_smul, M.vertexAction.eqToHom_smul]⟩
  have hW_inf_sat : IsSaturated M.vertexAction.orbitRel W_inf :=
    isSaturated_iUnion M.vertexAction.orbitRel fun _ ↦ isSaturated_setoidSaturation _ _
  have ha'_not_W : a' ∉ W_inf := fun ha'_W ↦
    ha_not_W (hW_inf_sat (M.vertexAction.orbitRel.symm ha'_orb) ha'_W)
  have hdist_ba : F.dist (F.src e) (F.tgt e) = 1 := by
    have hle := SerreGraph.dist_src_tgt_le_one e
    have hne0 : F.dist (F.src e) (F.tgt e) ≠ 0 := fun h0 ↦
      ha_not_W ((SerreGraph.dist_eq_zero_iff ⟨(F.dart e).toPath⟩).mp h0 ▸ hb_W)
    omega
  have hdist_k_a' : F.dist ((σ k).toFun ⟨b, hb_dom⟩) a' = 1 := by
    have hsmul_eq : M.vertexAction.smul gInv (F.src e) hsrc_mom = (σ k).toFun ⟨b, hb_dom⟩ := by
      calc M.vertexAction.smul gInv (F.src e) hsrc_mom
          = M.vertexAction.smul (Groupoid.inv gFull) (F.src e) rfl :=
            M.vertexAction.smul_congr hsrc_mom.symm rfl (by simp [gInv]) rfl _ _
        _ = M.vertexAction.smul (Groupoid.inv gFull)
              (M.vertexAction.smul gFull ((σ k).toFun ⟨b, hb_dom⟩) hmom_b)
              (M.vertexAction.momentum_smul _ _ _) :=
            M.vertexAction.smul_congr rfl rfl (by simp) hgFull.symm _ _
        _ = (σ k).toFun ⟨b, hb_dom⟩ := M.vertexAction.groupoidInv_smul_smul gFull _ _
    exact hsmul_eq ▸ (M.dist_smul_eq gInv hsrc_mom rfl).trans hdist_ba
  have hex : ∀ j : ℕ,
      ∃ w ∈ (σ (Nat.pair k j + 1)).range, M.vertexAction.momentum w = b ∧ N w ≤ N a' := fun j ↦ by
    let m := Nat.pair k j
    have ha'_cand : a' ∈ cand m := by
      refine ⟨by rw [ha'_mom]; exact basePt_idem y_k.1, fun haW ↦ ha'_not_W (by
        obtain ⟨r, _, hr⟩ := Set.mem_iUnion₂.mp haW; exact Set.mem_iUnion.mpr ⟨r, hr⟩), ?_⟩
      have hdom : M.vertexAction.momentum a' ∈ (σ (parentIdx m)).dom := by
        rw [parentIdx_pair, ha'_mom]; exact hb_dom
      exact ⟨hdom, by rwa [ps_toFun_eq (congrArg σ (parentIdx_pair k j)) hdom hb_dom ha'_mom]⟩
    obtain ⟨hy_P, hle⟩ := pMinSec_N_le M.vertexAction.momentum N (cand m) ha'_cand
    have hb_τ : b ∈ (τ (m + 1)).dom := ha'_mom ▸ hτ_succ m ▸ hy_P
    have hb_σ : b ∈ (σ (m + 1)).dom := by rw [mem_propagateV_dom, basePt_idem]; exact hb_τ
    have hval : (σ (m + 1)).toFun ⟨b, hb_σ⟩ =
        (pMinSec M.vertexAction.momentum N (cand m)).toFun ⟨M.vertexAction.momentum a', hy_P⟩ :=
      (propagateV_apply_basePt M (τ (m + 1)) (basePt_idem y_k.1) hb_σ hb_τ).trans
        (ps_toFun_eq (hτ_succ m) hb_τ hy_P ha'_mom.symm)
    exact ⟨(σ (m + 1)).toFun ⟨b, hb_σ⟩, ⟨_, rfl⟩, (σ (m + 1)).proj_apply _, hval ▸ hle⟩
  choose w hw_range hw_mom hw_le using hex
  let f : Fin (N a' + 2) → Fin (N a' + 1) := fun i ↦ ⟨N (w i.1), Nat.lt_succ_of_le (hw_le i.1)⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hwij := hN_inj ((hw_mom i.1).trans (hw_mom j.1).symm) (congrArg Fin.val hij)
    by_contra hne
    have hpair_ne : Nat.pair k i.1 + 1 ≠ Nat.pair k j.1 + 1 := fun h ↦ hne <| Fin.ext <| by
      simpa [Nat.unpair_pair] using congrArg (fun p ↦ (Nat.unpair p).2) (Nat.succ.inj h)
    exact Set.disjoint_left.mp (hdisj hpair_ne)
      (M.vertexAction.subset_saturation _ (hw_range i.1))
      (hwij ▸ M.vertexAction.subset_saturation _ (hw_range j.1))
  have hcard := Fintype.card_le_of_injective f hf_inj; simp only [Fintype.card_fin] at hcard; omega

end ComponentCoherent

/-! ## 3. Active Parent Subtree, Invariant Orientation, and Edge Partition -/

section TreeAndOrientation

/-- The ambient parent tree on `ℕ` connecting `parentIdx m` to `m + 1`. -/
abbrev parentTreeGraph : SerreGraph.{0, 0} where
  V := ℕ
  E := {e : ℕ × Bool // 1 ≤ e.1}
  src e := if e.1.2 then e.1.1 else parentIdx (e.1.1 - 1)
  rev e := ⟨(e.1.1, !e.1.2), e.2⟩
  rev_rev e := Subtype.ext (by rcases e with ⟨⟨_, b⟩, _⟩; cases b <;> rfl)
  rev_ne e h := by
    have h2 := congrArg (fun d : {e : ℕ × Bool // 1 ≤ e.1} ↦ d.1.2) h
    cases e.1.2 <;> simp at h2

private def parentCanonPath : ∀ n : ℕ, parentTreeGraph.Path 0 n
  | 0 => @Quiver.Path.nil _ parentTreeGraph.toQuiver 0
  | m + 1 =>
    @Quiver.Path.cons _ parentTreeGraph.toQuiver 0 (parentIdx m) (m + 1)
      (parentCanonPath (parentIdx m)) ⟨⟨(m + 1, false), Nat.succ_pos m⟩, rfl, rfl⟩
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (parentIdx_le m)

private lemma parentCanonPath_darts_false (n : ℕ) :
    ∀ d ∈ SerreGraph.Path.darts parentTreeGraph (parentCanonPath n), d.1.2 = false := by
  induction n using Nat.strong_induction_on with
  | ind n ih => cases n with
    | zero => intro d hd; rw [parentCanonPath, SerreGraph.Path.darts_nil] at hd; cases hd
    | succ m =>
      intro d hd; rw [parentCanonPath, SerreGraph.Path.darts_cons, List.mem_append,
        List.mem_singleton] at hd
      exact hd.elim (ih (parentIdx m) (Nat.lt_succ_of_le (parentIdx_le m)) d) (fun h ↦ h ▸ rfl)

private lemma parentCanonPath_isReduced (n : ℕ) :
    SerreGraph.Path.IsReduced parentTreeGraph (parentCanonPath n) := by
  rw [SerreGraph.Path.isReduced_iff_isChain, List.isChain_iff_getElem]
  intro i hi h1
  have hbad : (SerreGraph.Path.darts parentTreeGraph (parentCanonPath n))[i + 1].1.2 = true := by
    rw [h1]; change !(SerreGraph.Path.darts parentTreeGraph (parentCanonPath n))[i].1.2 = true
    rw [parentCanonPath_darts_false n _ (List.getElem_mem (Nat.lt_of_succ_lt hi))]; rfl
  rw [parentCanonPath_darts_false n _ (List.getElem_mem hi)] at hbad; cases hbad

private lemma parentTreeGraph_isAcyclic : parentTreeGraph.IsAcyclic := by
  let _ := parentTreeGraph.toQuiver; let _ := parentTreeGraph.toQuiverHasInvolutiveReverse
  have hred : ∀ {a b : ℕ} (p : parentTreeGraph.Path a b),
      SerreGraph.Path.reduce parentTreeGraph ((parentCanonPath a).comp p) = parentCanonPath b := by
    intro a b p; induction p with
    | nil =>
      exact SerreGraph.Path.reduce_eq_self_of_isReduced parentTreeGraph _
        (parentCanonPath_isReduced a)
    | @cons b c q f ih =>
      rcases f with ⟨⟨⟨n, dir⟩, hn⟩, hsrc, htgt⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      change SerreGraph.Path.reduce parentTreeGraph (((parentCanonPath a).comp q).cons _) = _
      have hcomp_eq : ((parentCanonPath a).comp q).cons ⟨⟨(m + 1, dir), hn⟩, hsrc, htgt⟩ =
          ((parentCanonPath a).comp q).comp
            (Quiver.Hom.toPath (⟨⟨(m + 1, dir), hn⟩, hsrc, htgt⟩ :
              @Quiver.Hom parentTreeGraph.V parentTreeGraph.toQuiver b c)) := rfl
      rw [hcomp_eq, ← SerreGraph.Path.reduce_comp_reduce_left, ih]
      cases dir with
      | false =>
        have hsrc' : parentIdx m = b := hsrc; have htgt' : m + 1 = c := htgt
        subst hsrc' htgt'
        have hstep : (parentCanonPath (parentIdx m)).comp
            (Quiver.Hom.toPath (⟨⟨(m + 1, false), hn⟩, hsrc, htgt⟩ :
              @Quiver.Hom parentTreeGraph.V parentTreeGraph.toQuiver (parentIdx m) (m + 1))) =
            parentCanonPath (m + 1) := by
          rw [parentCanonPath]; rfl
        rw [hstep]
        exact SerreGraph.Path.reduce_eq_self_of_isReduced parentTreeGraph
          (parentCanonPath (m + 1)) (parentCanonPath_isReduced (m + 1))
      | true =>
        have hsrc' : m + 1 = b := hsrc; have htgt' : parentIdx m = c := htgt
        subst hsrc' htgt'
        let eDown : @Quiver.Hom parentTreeGraph.V parentTreeGraph.toQuiver
            (parentIdx m) (m + 1) :=
          ⟨⟨(m + 1, false), Nat.succ_pos m⟩, rfl, (by rfl : parentTreeGraph.tgt _ = m + 1)⟩
        have hrev_eq : (⟨⟨(m + 1, true), hn⟩, hsrc, htgt⟩ :
            @Quiver.Hom parentTreeGraph.V parentTreeGraph.toQuiver (m + 1) (parentIdx m)) =
            Quiver.reverse eDown := by
          apply Subtype.ext
          change (⟨(m + 1, true), hn⟩ : parentTreeGraph.E) = (Quiver.reverse eDown).1
          rw [parentTreeGraph.reverse_val]; rfl
        have heq : (parentCanonPath (m + 1)).comp
            (Quiver.Hom.toPath (⟨⟨(m + 1, true), hn⟩, hsrc, htgt⟩ :
              @Quiver.Hom parentTreeGraph.V parentTreeGraph.toQuiver (m + 1) (parentIdx m))) =
            ((parentCanonPath (parentIdx m)).cons eDown).cons (Quiver.reverse eDown) := by
          rw [parentCanonPath, ← hrev_eq]; rfl
        rw [heq, SerreGraph.Path.reduce_backtrack]
        exact SerreGraph.Path.reduce_eq_self_of_isReduced parentTreeGraph _
          (parentCanonPath_isReduced (parentIdx m))
  rw [SerreGraph.isAcyclic_iff]; intro u p hp
  calc p = SerreGraph.Path.reduce parentTreeGraph p :=
        (SerreGraph.Path.reduce_eq_self_of_isReduced parentTreeGraph p hp).symm
    _ = SerreGraph.Path.reduce parentTreeGraph
          ((parentCanonPath u).reverse.comp ((parentCanonPath u).comp p)) := by
        rw [← Quiver.Path.comp_assoc, ← SerreGraph.Path.reduce_comp_reduce_left,
          SerreGraph.Path.reduce_reverse_comp, Quiver.Path.nil_comp]
    _ = SerreGraph.Path.reduce parentTreeGraph
          ((parentCanonPath u).reverse.comp
            (SerreGraph.Path.reduce parentTreeGraph ((parentCanonPath u).comp p))) :=
        (SerreGraph.Path.reduce_comp_reduce_right parentTreeGraph _ _).symm
    _ = SerreGraph.Path.reduce parentTreeGraph
          ((parentCanonPath u).reverse.comp (parentCanonPath u)) := by
        rw [hred p]
    _ = Quiver.Path.nil := SerreGraph.Path.reduce_reverse_comp parentTreeGraph _

/-- Induced subtree of `parentTreeGraph` on a parent-closed subset `P ⊆ ℕ` containing `0`. -/
abbrev activeTreeGraph (P : Set ℕ) : SerreGraph.{0, 0} where
  V := {n : ℕ // n ∈ P}
  E := {e : parentTreeGraph.E // parentTreeGraph.src e ∈ P ∧ parentTreeGraph.tgt e ∈ P}
  src e := ⟨parentTreeGraph.src e.1, e.2.1⟩
  rev e := ⟨parentTreeGraph.rev e.1,
    ⟨by rw [SerreGraph.src_rev]; exact e.2.2,
     by rw [SerreGraph.tgt_rev]; exact e.2.1⟩⟩
  rev_rev e := Subtype.ext (parentTreeGraph.rev_rev e.1)
  rev_ne e h := parentTreeGraph.rev_ne e.1 (congrArg Subtype.val h)

/-- Every vertex `n` of `activeTreeGraph P` is reached from `0` by a downward (`false`-dart)
path. -/
theorem activeTreeGraph_path_to_zero (P : Set ℕ) (h0 : 0 ∈ P)
    (hpar : ∀ m : ℕ, m + 1 ∈ P → parentIdx m ∈ P) (n : (activeTreeGraph P).V) :
    ∃ p : (activeTreeGraph P).Path ⟨0, h0⟩ n,
      ∀ d ∈ SerreGraph.Path.darts (activeTreeGraph P) p, d.1.1.2 = false := by
  let Γ := activeTreeGraph P; let _ := Γ.toQuiver
  rcases n with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | ind n ih => cases n with
    | zero =>
      refine ⟨Quiver.Path.nil, fun d hd ↦ by rw [SerreGraph.Path.darts_nil] at hd; cases hd⟩
    | succ m =>
      have hpP : parentIdx m ∈ P := hpar m hn
      obtain ⟨p, hp⟩ := ih (parentIdx m) (Nat.lt_succ_of_le (parentIdx_le m)) hpP
      let d : Γ.E := ⟨⟨(m + 1, false), Nat.succ_pos m⟩, hpP, hn⟩
      refine ⟨p.cons ⟨d, rfl, rfl⟩, fun f hf ↦ ?_⟩
      change f ∈ SerreGraph.Path.darts Γ (p.cons (⟨d, rfl, rfl⟩ :
        Quiver.Hom (⟨parentIdx m, hpP⟩ : Γ.V) ⟨m + 1, hn⟩)) at hf
      rw [SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton] at hf
      exact hf.elim (hp f) (fun h ↦ h ▸ rfl)

/-- For any parent-closed subset `P ⊆ ℕ` containing `0`, `activeTreeGraph P` is a tree. -/
theorem activeTreeGraph_isTree (P : Set ℕ) (h0 : 0 ∈ P)
    (hpar : ∀ m : ℕ, m + 1 ∈ P → parentIdx m ∈ P) : (activeTreeGraph P).IsTree := by
  let S : Subgraph parentTreeGraph :=
    { V := P
      E := {e : parentTreeGraph.E | parentTreeGraph.src e ∈ P ∧ parentTreeGraph.tgt e ∈ P}
      nonempty_V := ⟨0, h0⟩
      rev_mem := fun ⟨hs, ht⟩ ↦
        ⟨by rw [SerreGraph.src_rev]; exact ht, by rw [SerreGraph.tgt_rev]; exact hs⟩
      src_mem := fun ⟨hs, _⟩ ↦ hs
      tgt_mem := fun ⟨_, ht⟩ ↦ ht }
  exact (SerreGraph.isTree_iff _).mpr ⟨(SerreGraph.connected_iff _).mpr ⟨⟨⟨0, h0⟩⟩,
    SerreGraph.preconnected_of_forall_nonempty_path _ ⟨0, h0⟩
      fun n ↦ ⟨(activeTreeGraph_path_to_zero P h0 hpar n).choose⟩⟩,
    S.isAcyclic_of_ambient parentTreeGraph_isAcyclic⟩

private lemma exists_orientation (Γ : SerreGraph.{w, x}) : ∃ O : Set Γ.E, Γ.IsOrientation O := by
  let ch : Γ.GeomEdge → Γ.E := fun y ↦ (Γ.toGeomEdge_surjective y).choose
  have hch : ∀ y : Γ.GeomEdge, Γ.toGeomEdge (ch y) = y :=
    fun y ↦ (Γ.toGeomEdge_surjective y).choose_spec
  refine ⟨Set.range ch, (SerreGraph.isOrientation_iff Γ _).mpr fun e ↦
    ⟨fun ⟨y, hy⟩ ⟨z, hz⟩ ↦ ?_, fun hnot ↦ ?_⟩⟩
  · have hyz : y = z := by rw [← hch y, ← hch z, hy, hz, Γ.toGeomEdge_rev]
    exact Γ.rev_ne e (hz.symm.trans ((congrArg ch hyz.symm).trans hy))
  · rcases Γ.toGeomEdge_eq_toGeomEdge_iff.mp (hch (Γ.toGeomEdge e)).symm with h | h
    · exact ⟨Γ.toGeomEdge e, h⟩
    · exact absurd ⟨Γ.toGeomEdge e, h⟩ hnot

/-- Every groupoid action on a graph without edge inversions admits a `G`-invariant orientation. -/
theorem exists_invariant_orientation {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}}
    (M : GroupoidGraphAction G F) (hno : M.HasNoInversions) :
    ∃ O : Set F.E, F.IsOrientation O ∧
      ∀ {e₁ e₂ : F.E}, M.edgeOrbitRel.r e₁ e₂ → (e₁ ∈ O ↔ e₂ ∈ O) := by
  obtain ⟨Oq, hOq⟩ := exists_orientation (M.quotientGraph hno)
  refine ⟨{e : F.E | M.mkQuotientE e ∈ Oq},
    (SerreGraph.isOrientation_iff F _).mpr fun e ↦
      (SerreGraph.isOrientation_iff (M.quotientGraph hno) Oq).mp hOq (M.mkQuotientE e),
    fun h ↦ ?_⟩
  change M.mkQuotientE _ ∈ Oq ↔ M.mkQuotientE _ ∈ Oq
  rw [M.mkQuotientE_eq_iff.mpr h]

/-- Countable vertex fibers of a `G`-forest yield a fiberwise injection `F.E → ℕ`. -/
theorem exists_edge_fiber_injection {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}}
    (M : GroupoidGraphAction G F) (hF : M.IsGForest)
    [∀ x : G, Countable {v : F.V // M.vertexAction.momentum v = x}] :
    ∃ N : F.E → ℕ, ∀ {e₁ e₂ : F.E}, M.momentumE e₁ = M.momentumE e₂ → N e₁ = N e₂ → e₁ = e₂ := by
  have hinj : ∀ x : G, ∃ f : {e : F.E // M.momentumE e = x} → ℕ, Function.Injective f := fun x ↦
    let _ := instCountableEdgeFiber_of_isGForest M hF x
    Countable.exists_injective_nat _
  choose f hf using hinj
  have hcast : ∀ {x y : G} (hxy : x = y) (e : F.E) (hx : M.momentumE e = x)
      (hy : M.momentumE e = y), f x ⟨e, hx⟩ = f y ⟨e, hy⟩ := by
    rintro _ _ rfl _ _ _; rfl
  refine ⟨fun e ↦ f (M.momentumE e) ⟨e, rfl⟩, fun {e₁ e₂} hm hN ↦ ?_⟩
  have h1 : f (M.momentumE e₂) ⟨e₁, hm⟩ = f (M.momentumE e₂) ⟨e₂, rfl⟩ :=
    (hcast hm e₁ rfl hm).symm.trans hN
  exact congrArg Subtype.val (hf (M.momentumE e₂) h1)

/-- Monotonicity of `M.edgeSaturation`. -/
theorem edgeSat_mono {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}}
    (M : GroupoidGraphAction G F) {A B : Set F.E} (h : A ⊆ B) :
    M.edgeSaturation A ⊆ M.edgeSaturation B := fun _ ⟨e, he, horb⟩ ↦ ⟨e, h he, horb⟩

/-- Every set of darts is contained in its `G`-saturation. -/
theorem subset_edgeSat {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}}
    (M : GroupoidGraphAction G F) (A : Set F.E) : A ⊆ M.edgeSaturation A :=
  fun e he ↦ ⟨e, he, M.edgeOrbitRel.refl e⟩

/-- `M.edgeSaturation A` is closed under `M.edgeOrbitRel`. -/
theorem edgeSat_closed {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}}
    (M : GroupoidGraphAction G F) (A : Set F.E) {e₁ e₂ : F.E}
    (h : M.edgeOrbitRel.r e₁ e₂) (he₁ : e₁ ∈ M.edgeSaturation A) :
    e₂ ∈ M.edgeSaturation A := by
  obtain ⟨e, he, h1⟩ := he₁; exact ⟨e, he, M.edgeOrbitRel.trans h1 h⟩

/-- Any dart `e` and its translate `M.smulE g e he` lie in the same `G`-orbit. -/
theorem edgeOrbit_smulE {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}}
    (M : GroupoidGraphAction G F) {x y : G} (g : x ⟶ y) (e : F.E)
    (he : M.vertexAction.momentum (F.src e) = x) : M.edgeOrbitRel.r e (M.smulE g e he) :=
  ⟨eqToHom he ≫ g ≫ eqToHom (M.momentum_smulE g e he).symm,
    M.smulE_congr he (M.momentum_smulE g e he)
      (by simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]) rfl _ _⟩

/-- Dart reversal preserves `M.edgeOrbitRel`. -/
theorem edgeOrbit_rev {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}}
    (M : GroupoidGraphAction G F) {e₁ e₂ : F.E} (h : M.edgeOrbitRel.r e₁ e₂) :
    M.edgeOrbitRel.r (F.rev e₁) (F.rev e₂) := by
  obtain ⟨g, hg⟩ := h
  have h1 : M.vertexAction.momentum (F.src (F.rev e₁)) = M.vertexAction.momentum (F.src e₁) := by
    rw [← M.momentumE_def, ← M.momentumE_def, M.momentumE_rev]
  have h2 : M.vertexAction.momentum (F.src (F.rev e₂)) = M.vertexAction.momentum (F.src e₂) := by
    rw [← M.momentumE_def, ← M.momentumE_def, M.momentumE_rev]
  refine ⟨eqToHom h1 ≫ g ≫ eqToHom h2.symm, ?_⟩
  exact (M.rev_smulE _ e₁ h1.symm).symm.trans
    (congrArg F.rev ((M.smulE_congr h1 h2
      (by simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]) rfl h1.symm rfl).trans hg))

/-- `M.edgeOrbitRel` projects to `M.vertexAction.orbitRel` on dart origins. -/
theorem edgeOrbit_src {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}}
    (M : GroupoidGraphAction G F) {e₁ e₂ : F.E} (h : M.edgeOrbitRel.r e₁ e₂) :
    M.vertexAction.orbitRel.r (F.src e₁) (F.src e₂) :=
  M.mkQuotientV_eq_iff.mp (congrArg M.quotientSrc (M.mkQuotientE_eq_iff.mpr h))

/-- `M.edgeOrbitRel` projects to `M.vertexAction.orbitRel` on dart termini. -/
theorem edgeOrbit_tgt {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}}
    (M : GroupoidGraphAction G F) {e₁ e₂ : F.E} (h : M.edgeOrbitRel.r e₁ e₂) :
    M.vertexAction.orbitRel.r (F.tgt e₁) (F.tgt e₂) :=
  M.mkQuotientV_eq_iff.mp (congrArg M.quotientTgt (M.mkQuotientE_eq_iff.mpr h))

private noncomputable def edgeGreedyRaw {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}}
    (M : GroupoidGraphAction G F) (N : F.E → ℕ) (P : Set F.E) :
    ℕ → PartialSection M.momentumE
  | 0 => pMinSec M.momentumE N {e ∈ P | basePt (M.momentumE e) = M.momentumE e}
  | m + 1 =>
    let W := ⋃ k ≤ m, M.edgeSaturation (propagateE M (edgeGreedyRaw M N P k)).range
    pMinSec M.momentumE N {e ∈ P | basePt (M.momentumE e) = M.momentumE e ∧ e ∉ W}
termination_by n => n
decreasing_by omega

/-- Component-coherent greedy countable partition of a `connHom`-invariant dart set `P` into
propagated partial sections `σ i = propagateE M (τ i)`. -/
theorem exists_compCoherent_edge_partition {G : Type u} [Groupoid.{v} G]
    {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F) (N : F.E → ℕ)
    (hN : ∀ {e₁ e₂ : F.E}, M.momentumE e₁ = M.momentumE e₂ → N e₁ = N e₂ → e₁ = e₂)
    (P : Set F.E)
    (hP_up : ∀ (e : F.E), e ∈ P → basePt (M.momentumE e) = M.momentumE e →
      ∀ (x : G) (hx : basePt x = M.momentumE e),
        M.smulE (eqToHom hx.symm ≫ connHom x) e (M.momentumE_def e).symm ∈ P)
    (hP_down : ∀ (e : F.E), e ∈ P →
      M.smulE (Groupoid.inv (connHom (M.momentumE e))) e (M.momentumE_def e).symm ∈ P) :
    ∃ τ : ℕ → PartialSection M.momentumE,
      let σ := fun i ↦ propagateE M (τ i)
      (∀ i, (σ i).range ⊆ P) ∧
      Pairwise (fun i j ↦
        Disjoint (M.edgeSaturation (σ i).range) (M.edgeSaturation (σ j).range)) ∧
      (⋃ i, M.edgeSaturation (σ i).range) = M.edgeSaturation P := by
  let τ := edgeGreedyRaw M N P
  let σ : ℕ → PartialSection M.momentumE := fun i ↦ propagateE M (τ i)
  let W : ℕ → Set F.E := fun m ↦ ⋃ k ≤ m, M.edgeSaturation (σ k).range
  let P0 : Set F.E := {e ∈ P | basePt (M.momentumE e) = M.momentumE e}
  let Ps : ℕ → Set F.E := fun m ↦
    {e ∈ P | basePt (M.momentumE e) = M.momentumE e ∧ e ∉ W m}
  have hτ0 : τ 0 = pMinSec M.momentumE N P0 := by
    dsimp only [τ, P0]; rw [edgeGreedyRaw]
  have hτ_succ : ∀ m, τ (m + 1) = pMinSec M.momentumE N (Ps m) := fun m ↦ by
    dsimp only [τ, σ, W, Ps]; rw [edgeGreedyRaw]
  have hτ_mem : ∀ i (b : (τ i).dom),
      (τ i).toFun b ∈ P ∧ basePt (M.momentumE ((τ i).toFun b)) = M.momentumE ((τ i).toFun b) := by
    intro i b; cases i with
    | zero =>
      have hb' : b.1 ∈ (pMinSec M.momentumE N P0).dom := by rw [← hτ0]; exact b.2
      have hm := pMinSec_mem M.momentumE N P0 ⟨b.1, hb'⟩
      rw [← ps_toFun_eq hτ0 b.2 hb' rfl] at hm; exact hm
    | succ m =>
      have hb' : b.1 ∈ (pMinSec M.momentumE N (Ps m)).dom := by rw [← hτ_succ m]; exact b.2
      have hm := pMinSec_mem M.momentumE N (Ps m) ⟨b.1, hb'⟩
      rw [← ps_toFun_eq (hτ_succ m) b.2 hb' rfl] at hm; exact ⟨hm.1, hm.2.1⟩
  have hrange : ∀ i, (σ i).range ⊆ P := by
    rintro i _ ⟨x, rfl⟩
    obtain ⟨hP, hb⟩ := hτ_mem i ⟨basePt x.1, x.2⟩
    have hmom : basePt x.1 = M.momentumE ((τ i).toFun ⟨basePt x.1, x.2⟩) :=
      ((τ i).proj_apply ⟨basePt x.1, x.2⟩).symm
    have hsm := hP_up _ hP hb x.1 hmom
    have hsm_eq : (σ i).toFun x =
        M.smulE (eqToHom hmom.symm ≫ connHom x.1) ((τ i).toFun ⟨basePt x.1, x.2⟩)
          (M.momentumE_def _).symm :=
      M.smulE_congr hmom rfl (by simp) rfl _ _
    rw [hsm_eq]; exact hsm
  have hdisj : Pairwise fun i j ↦
      Disjoint (M.edgeSaturation (σ i).range) (M.edgeSaturation (σ j).range) :=
    Pairwise.of_lt fun i j hij ↦ by
      obtain ⟨m, rfl⟩ :=
        Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ((Nat.zero_le i).trans_lt hij))
      have hdisj_W : Disjoint (M.edgeSaturation (σ (m + 1)).range) (W m) := by
        rw [Set.disjoint_left]; rintro _ ⟨_, ⟨x, rfl⟩, horb1⟩ hW
        obtain ⟨r, hr, hWr⟩ := Set.mem_iUnion₂.mp hW
        have horb_b := edgeOrbit_smulE M (connHom x.1)
          ((τ (m + 1)).toFun ⟨basePt x.1, x.2⟩)
          ((M.momentumE_def _).symm.trans ((τ (m + 1)).proj_apply _))
        have hbW : (τ (m + 1)).toFun ⟨basePt x.1, x.2⟩ ∈ W m :=
          Set.mem_iUnion₂.mpr ⟨r, hr, edgeSat_closed M _
            (M.edgeOrbitRel.symm (M.edgeOrbitRel.trans horb_b horb1)) hWr⟩
        have hb' : basePt x.1 ∈ (pMinSec M.momentumE N (Ps m)).dom := by rw [← hτ_succ m]; exact x.2
        have hnot := (pMinSec_mem M.momentumE N (Ps m) ⟨basePt x.1, hb'⟩).2.2
        rw [← ps_toFun_eq (hτ_succ m) x.2 hb' rfl] at hnot; exact hnot hbW
      exact (hdisj_W.mono_right (Set.subset_iUnion₂_of_subset i
        (Nat.lt_succ_iff.mp hij) Set.Subset.rfl : M.edgeSaturation (σ i).range ⊆ W m)).symm
  refine ⟨τ, hrange, hdisj,
    Set.Subset.antisymm (Set.iUnion_subset fun i ↦ edgeSat_mono M (hrange i)) ?_⟩
  rintro ε ⟨e, heP, horb⟩
  have hcov : e ∈ ⋃ i, M.edgeSaturation (σ i).range := by
    by_contra hnot
    let x := M.momentumE e; let b := basePt x
    let eb := M.smulE (Groupoid.inv (connHom x)) e (M.momentumE_def e).symm
    have hebP : eb ∈ P := hP_down e heP
    have heb_mom : M.momentumE eb = b := M.momentumE_smulE _ _ _
    have heb_orb : M.edgeOrbitRel.r eb e :=
      M.edgeOrbitRel.symm (edgeOrbit_smulE M _ e (M.momentumE_def e).symm)
    have heb_not : eb ∉ ⋃ i, M.edgeSaturation (σ i).range := fun hmem ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
      exact hnot (Set.mem_iUnion.mpr ⟨i, edgeSat_closed M _ heb_orb hi⟩)
    have hex : ∀ i : ℕ, ∃ w ∈ (σ i).range, M.momentumE w = b ∧ N w ≤ N eb := fun i ↦ by
      cases i with
      | zero =>
        have heb0 : eb ∈ P0 := ⟨hebP, by rw [heb_mom]; exact basePt_idem x⟩
        obtain ⟨hb_p, hle⟩ := pMinSec_N_le M.momentumE N P0 heb0
        have hb_τ : b ∈ (τ 0).dom := by rw [hτ0, ← heb_mom]; exact hb_p
        have hb_σ : b ∈ (σ 0).dom := by rw [mem_propagateE_dom, basePt_idem]; exact hb_τ
        have hval := (propagateE_apply_basePt M (τ 0) (basePt_idem x) hb_σ hb_τ).trans
          (ps_toFun_eq hτ0 hb_τ hb_p heb_mom.symm)
        exact ⟨(σ 0).toFun ⟨b, hb_σ⟩, ⟨_, rfl⟩, (σ 0).proj_apply _, hval ▸ hle⟩
      | succ m =>
        have hebS : eb ∈ Ps m :=
          ⟨hebP, by rw [heb_mom]; exact basePt_idem x, fun hW ↦ by
            obtain ⟨r, _, hr⟩ := Set.mem_iUnion₂.mp hW
            exact heb_not (Set.mem_iUnion.mpr ⟨r, hr⟩)⟩
        obtain ⟨hb_p, hle⟩ := pMinSec_N_le M.momentumE N (Ps m) hebS
        have hb_τ : b ∈ (τ (m + 1)).dom := by rw [hτ_succ m, ← heb_mom]; exact hb_p
        have hb_σ : b ∈ (σ (m + 1)).dom := by rw [mem_propagateE_dom, basePt_idem]; exact hb_τ
        have hval := (propagateE_apply_basePt M (τ (m + 1)) (basePt_idem x) hb_σ hb_τ).trans
          (ps_toFun_eq (hτ_succ m) hb_τ hb_p heb_mom.symm)
        exact ⟨(σ (m + 1)).toFun ⟨b, hb_σ⟩, ⟨_, rfl⟩, (σ (m + 1)).proj_apply _, hval ▸ hle⟩
    choose w hw_range hw_mom hw_le using hex
    let f : Fin (N eb + 2) → Fin (N eb + 1) :=
      fun i ↦ ⟨N (w i.1), Nat.lt_succ_of_le (hw_le i.1)⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      have hwij := hN ((hw_mom i.1).trans (hw_mom j.1).symm) (congrArg Fin.val hij)
      by_contra hne
      exact Set.disjoint_left.mp (hdisj (Fin.val_ne_of_ne hne))
        (subset_edgeSat M _ (hw_range i.1)) (hwij ▸ subset_edgeSat M _ (hw_range j.1))
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin] at hcard; omega
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hcov
  exact Set.mem_iUnion.mpr ⟨i, edgeSat_closed M _ horb hi⟩

end TreeAndOrientation

end Papers.arxiv_2107_09576

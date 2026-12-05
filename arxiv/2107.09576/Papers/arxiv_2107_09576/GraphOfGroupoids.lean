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

public import Papers.arxiv_2107_09576.PartialIsos

/-!
# Graphs of Groupoids, Trees of Groupoids, and Trees of Representatives

This module formalizes Section 5 (graphs of groupoids and trees of representatives) of dal Verme
and Weigel, *Bass-Serre theory for groupoids*: graphs and trees of groupoids with boundary
embeddings, wide graphs of groupoids, canonical transition bijections, spanning-tree root
identifications (both wide and general rooted), representations of trees of groupoids, and trees of
representatives.

## Main declarations

* **Graphs of groupoids (`namespace Papers.«arxiv-2107.09576»`)**: `groupoidCastFunctor`,
  `imGroupoidIso`, `GraphOfGroupoids`, `GraphOfGroupoids.IsTreeOfGroupoids`,
  `GraphOfGroupoids.IsWide`, `GraphOfGroupoids.αSrc`, `GraphOfGroupoids.edgeSubgroupoid`,
  `GraphOfGroupoids.edgeSrcSubgroupoid`, `GraphOfGroupoids.edgeTransitionIso`,
  `GraphOfGroupoids.toGraphOfPartialIsos`, `GraphOfGroupoids.objEquiv`,
  `GraphOfGroupoids.pathObjEquiv`, `GraphOfGroupoids.treeObjEquiv`,
  `GraphOfGroupoids.restrictSpanningTree`, `TreeOfGroupoidsRep`, `TreeOfRepresentatives`.

## Source correspondence

* `bsgroupoids.tex`:
  - Section 5 (`\label{s:graphgpd}`, `\label{rem:treepigraphgpd}`, `\label{def:treeofrepr}`):
    all declarations in this module.
  - Section 7.1 (`\label{ss:fundgpd}`, `\label{eq:X}`): `GraphOfGroupoids.treeObjEquiv`.

## Formalization notes

None.
-/

@[expose] public section

universe u v w w' x x' y y' z z'

namespace Papers.arxiv_2107_09576

open CategoryTheory TauCeti

/-! ## 4. Graphs of Groupoids, Trees of Groupoids, and Trees of Representatives -/

/-- Transport functor `G i₁ ⥤ G i₂` along an index equality `h : i₁ = i₂`. -/
def groupoidCastFunctor {ι : Type u} (G : ι → Type w) [∀ i, Groupoid.{w'} (G i)]
    {i₁ i₂ : ι} (h : i₁ = i₂) : G i₁ ⥤ G i₂ where
  obj x := Equiv.cast (congrArg G h) x
  map f := by subst h; exact f
  map_id _ := by subst h; rfl
  map_comp _ _ := by subst h; rfl

@[simp, grind =] theorem groupoidCastFunctor_obj {ι : Type u} (G : ι → Type w)
    [∀ i, Groupoid.{w'} (G i)] {i₁ i₂ : ι} (h : i₁ = i₂) (x : G i₁) :
    (groupoidCastFunctor G h).obj x = Equiv.cast (congrArg G h) x := rfl
@[simp] theorem groupoidCastFunctor_refl {ι : Type u} (G : ι → Type w) [∀ i, Groupoid.{w'} (G i)]
    (i : ι) : groupoidCastFunctor G (rfl : i = i) = 𝟭 (G i) := rfl
@[simp] theorem groupoidCastFunctor_comp {ι : Type u} (G : ι → Type w) [∀ i, Groupoid.{w'} (G i)]
    {i₁ i₂ i₃ : ι} (h₁ : i₁ = i₂) (h₂ : i₂ = i₃) :
    groupoidCastFunctor G h₁ ⋙ groupoidCastFunctor G h₂ = groupoidCastFunctor G (h₁.trans h₂) := by
  subst h₁ h₂; rfl
theorem groupoidCastFunctor_totalMap_injective {ι : Type u} (G : ι → Type w)
    [∀ i, Groupoid.{w'} (G i)] {i₁ i₂ : ι} (h : i₁ = i₂) :
    Function.Injective (totalMap (groupoidCastFunctor G h)) := by subst h; exact
    Function.injective_id

private lemma cast_cancel_symm {ι : Type*} (G : ι → Type*) {i₁ i₂ : ι} (h : i₁ = i₂)
    (x : G i₁) : Equiv.cast (congrArg G h.symm) (Equiv.cast (congrArg G h) x) = x := by
  subst h; rfl

/-- Corestrict a functor injective on total arrows to a strict `GroupoidIso` onto its
subgroupoid image `Subgroupoid.im F _`. -/
noncomputable def imGroupoidIso {A : Type u} [Groupoid.{v} A] {B : Type w}
    [Groupoid.{x} B] (F : A ⥤ B) (hinj : Function.Injective (totalMap F)) :
    GroupoidIso A (Subgroupoid.im F
      ((totalMap_injective_iff_obj_injective_and_faithful F).mp hinj).1).objs := by
  have hpair := (totalMap_injective_iff_obj_injective_and_faithful F).mp hinj
  have hobj_inj := hpair.1; let hfaith := hpair.2; let K := Subgroupoid.im F hobj_inj
  let Gfun : A ⥤ K.objs :=
    { obj := fun a ↦ ⟨F.obj a, (Subgroupoid.mem_im_objs_iff F hobj_inj _).mpr ⟨a, rfl⟩⟩
      map := fun f ↦ ⟨F.map f, Subgroupoid.Map.Arrows.im f trivial⟩
      map_id := fun a ↦ Subtype.ext (F.map_id a)
      map_comp := fun f g ↦ Subtype.ext (F.map_comp f g) }
  have hG_obj : Function.Bijective Gfun.obj :=
    ⟨fun _ _ h ↦ hobj_inj (congrArg Subtype.val h), fun ⟨b, hb⟩ ↦ by
      obtain ⟨a, rfl⟩ := (Subgroupoid.mem_im_objs_iff F hobj_inj b).mp hb; exact ⟨a, rfl⟩⟩
  have hG_tot : Function.Bijective (totalMap Gfun) := by
    refine ⟨(totalMap_injective_iff_obj_injective_and_faithful Gfun).mpr
      ⟨hG_obj.1, ⟨fun h ↦ hfaith.map_injective (congrArg Subtype.val h)⟩⟩, ?_⟩
    rintro ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, ⟨f, hf⟩⟩
    obtain ⟨a₁, a₂, g, ha₁, ha₂, rfl⟩ := (Subgroupoid.mem_im_iff F hobj_inj f).mp hf
    exact ⟨⟨a₁, a₂, g⟩, Quiver.Total.ext (Subtype.ext ha₁) (Subtype.ext ha₂) (by
      cases ha₁; cases ha₂; simp [Gfun])⟩
  exact GroupoidIso.ofBijective Gfun hG_obj hG_tot

/-- A graph of groupoids `\caG(\Gamma)` over a Serre graph `Γ` (Section 5, Definition 5.1(i)–(ii)),
indexing edge groupoids by `Γ.GeomEdge` so `\caG_{\mathrm{rev}\,e} = \caG_e` holds by construction,
and equipping each dart `e : Γ.E` with an embedding
`α e : edgeGroupoid [e] ⥤ vertexGroupoid (tgt e)` injective on total arrows (`Quiver.Total`). -/
structure GraphOfGroupoids (Γ : TauCeti.SerreGraph.{u, v}) where
  /-- Vertex groupoid `\caG_v` at `v : Γ.V`. -/
  vertexGroupoid : Γ.V → Type w
  /-- Groupoid instance on each vertex groupoid. -/
  [instGroupoidVertexGroupoid : ∀ v : Γ.V, Groupoid.{w'} (vertexGroupoid v)]
  /-- Edge groupoid `\caG_e = \caG_{\mathrm{rev}\,e}` indexed by geometric edges `Γ.GeomEdge`. -/
  edgeGroupoid : Γ.GeomEdge → Type x
  /-- Groupoid instance on each edge groupoid. -/
  [instGroupoidEdgeGroupoid : ∀ y : Γ.GeomEdge, Groupoid.{x'} (edgeGroupoid y)]
  /-- Terminus boundary embedding `\alpha_e : \caG_e ⥤ \caG_{t(e)}`. -/
  α : ∀ e : Γ.E, edgeGroupoid (Γ.toGeomEdge e) ⥤ vertexGroupoid (Γ.tgt e)
  /-- Each boundary functor `\alpha_e` is injective on total arrows. -/
  α_totalMap_injective : ∀ e : Γ.E, Function.Injective (totalMap (α e))

instance GraphOfGroupoids.instVertexGroupoid {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (v : Γ.V) :
    Groupoid.{w'} (𝒢.vertexGroupoid v) :=
  𝒢.instGroupoidVertexGroupoid v
instance GraphOfGroupoids.instEdgeGroupoid {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (y : Γ.GeomEdge) :
    Groupoid.{x'} (𝒢.edgeGroupoid y) :=
  𝒢.instGroupoidEdgeGroupoid y

namespace GraphOfGroupoids
section Basic
variable {Γ : TauCeti.SerreGraph.{u, v}} (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)

/-- A graph of groupoids over `Γ` is a tree of groupoids when `Γ` is a tree. -/
abbrev IsTreeOfGroupoids (_ : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) : Prop := Γ.IsTree
theorem isTreeOfGroupoids_def : 𝒢.IsTreeOfGroupoids ↔ Γ.IsTree := Iff.rfl

/-- Wide condition (Definition 5.1(iii)): every `\alpha_e` is surjective on objects. -/
def IsWide : Prop := ∀ e : Γ.E, Function.Surjective (𝒢.α e).obj
theorem isWide_def : 𝒢.IsWide ↔ ∀ e : Γ.E, Function.Surjective (𝒢.α e).obj := Iff.rfl

theorem α_obj_injective (e : Γ.E) : Function.Injective (𝒢.α e).obj :=
  ((totalMap_injective_iff_obj_injective_and_faithful (𝒢.α e)).mp
    (𝒢.α_totalMap_injective e)).1
instance instFaithfulAlpha (e : Γ.E) : (𝒢.α e).Faithful :=
  ((totalMap_injective_iff_obj_injective_and_faithful (𝒢.α e)).mp
    (𝒢.α_totalMap_injective e)).2

/-- Origin boundary embedding `\alpha_{\bar{e}} : \caG_e ⥤ \caG_{o(e)}`. -/
def αSrc (e : Γ.E) : 𝒢.edgeGroupoid (Γ.toGeomEdge e) ⥤ 𝒢.vertexGroupoid (Γ.src e) :=
  groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm ⋙
    𝒢.α (Γ.rev e) ⋙ groupoidCastFunctor 𝒢.vertexGroupoid (Γ.tgt_rev e)

theorem αSrc_obj (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (𝒢.αSrc e).obj z =
      Equiv.cast (congrArg 𝒢.vertexGroupoid (Γ.tgt_rev e))
        ((𝒢.α (Γ.rev e)).obj
          (Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm) z)) := rfl

theorem αSrc_totalMap_injective (e : Γ.E) : Function.Injective (totalMap (𝒢.αSrc e)) := fun _ _ h ↦
  groupoidCastFunctor_totalMap_injective 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm <|
    𝒢.α_totalMap_injective (Γ.rev e) <|
      groupoidCastFunctor_totalMap_injective 𝒢.vertexGroupoid (Γ.tgt_rev e) h

theorem αSrc_obj_injective (e : Γ.E) : Function.Injective (𝒢.αSrc e).obj :=
  ((totalMap_injective_iff_obj_injective_and_faithful (𝒢.αSrc e)).mp
    (𝒢.αSrc_totalMap_injective e)).1
instance instFaithfulAlphaSrc (e : Γ.E) : (𝒢.αSrc e).Faithful :=
  ((totalMap_injective_iff_obj_injective_and_faithful (𝒢.αSrc e)).mp
    (𝒢.αSrc_totalMap_injective e)).2

@[simp] theorem αSrc_rev (e : Γ.E) :
    𝒢.αSrc (Γ.rev e) = groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e) ⋙ 𝒢.α e := by
  have haux : ∀ (f : Γ.E) (hf : f = e),
      groupoidCastFunctor 𝒢.edgeGroupoid (congrArg Γ.toGeomEdge hf).symm ⋙ 𝒢.α f ⋙
        groupoidCastFunctor 𝒢.vertexGroupoid (congrArg Γ.tgt hf) = 𝒢.α e := by
    rintro f rfl; simp [Functor.id_comp, Functor.comp_id]
  have hcast : groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev (Γ.rev e)).symm =
      groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e) ⋙
        groupoidCastFunctor 𝒢.edgeGroupoid (congrArg Γ.toGeomEdge (Γ.rev_rev e)).symm := by
    rw [groupoidCastFunctor_comp]
  change groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev (Γ.rev e)).symm ⋙
    𝒢.α (Γ.rev (Γ.rev e)) ⋙ groupoidCastFunctor 𝒢.vertexGroupoid (Γ.tgt_rev (Γ.rev e)) = _
  have htgt : Γ.tgt_rev (Γ.rev e) = congrArg Γ.tgt (Γ.rev_rev e) := Subsingleton.elim _ _
  rw [hcast, htgt, Functor.assoc]
  exact congrArg (groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e) ⋙ ·)
    (haux (Γ.rev (Γ.rev e)) (Γ.rev_rev e))

/-- Object action of `𝒢.αSrc` on a reversed dart. -/
@[grind =] theorem αSrc_rev_obj (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge (Γ.rev e))) :
    (𝒢.αSrc (Γ.rev e)).obj z =
      (𝒢.α e).obj (Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e)) z) := by
  rw [𝒢.αSrc_rev e]; rfl

theorem α_rev (e : Γ.E) :
    𝒢.α (Γ.rev e) =
      groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e) ⋙
        𝒢.αSrc e ⋙ groupoidCastFunctor 𝒢.vertexGroupoid (Γ.tgt_rev e).symm := by
  have h1 : groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e) ⋙ 𝒢.αSrc e =
      𝒢.α (Γ.rev e) ⋙ groupoidCastFunctor 𝒢.vertexGroupoid (Γ.tgt_rev e) := by
    rw [αSrc, ← Functor.assoc (groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e)),
      groupoidCastFunctor_comp, groupoidCastFunctor_refl, Functor.id_comp]
  rw [← Functor.assoc, h1, Functor.assoc, groupoidCastFunctor_comp, groupoidCastFunctor_refl,
    Functor.comp_id]

theorem α_rev_obj (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge (Γ.rev e))) :
    (𝒢.α (Γ.rev e)).obj z =
      Equiv.cast (congrArg 𝒢.vertexGroupoid (Γ.tgt_rev e).symm)
        ((𝒢.αSrc e).obj (Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e)) z)) := by
  rw [𝒢.α_rev e]; rfl

/-- Image subgroupoid `\caH_e = \alpha_e(\caG_e) \le \caG_{t(e)}`. -/
def edgeSubgroupoid (e : Γ.E) : Subgroupoid (𝒢.vertexGroupoid (Γ.tgt e)) :=
  Subgroupoid.im (𝒢.α e) (𝒢.α_obj_injective e)
/-- Image subgroupoid `\caH_{\bar{e}} = \alpha_{\bar{e}}(\caG_e) \le \caG_{o(e)}`. -/
def edgeSrcSubgroupoid (e : Γ.E) : Subgroupoid (𝒢.vertexGroupoid (Γ.src e)) :=
  Subgroupoid.im (𝒢.αSrc e) (𝒢.αSrc_obj_injective e)

theorem isWide_iff_forall_edgeSubgroupoid_isWide :
    𝒢.IsWide ↔ ∀ e : Γ.E, (𝒢.edgeSubgroupoid e).IsWide :=
  forall_congr' fun e ↦ by
    rw [Subgroupoid.isWide_iff_objs_eq_univ, Set.eq_univ_iff_forall]
    exact forall_congr' fun y ↦ (Subgroupoid.mem_im_objs_iff (𝒢.α e) (𝒢.α_obj_injective e) y).symm

/-- Canonical strict groupoid isomorphism `\phi_e = \alpha_e \circ \alpha_{\bar{e}}^{-1}` from
`(𝒢.edgeSrcSubgroupoid e).objs` to `(𝒢.edgeSubgroupoid e).objs`. -/
noncomputable def edgeTransitionIso (e : Γ.E) :
    GroupoidIso (𝒢.edgeSrcSubgroupoid e).objs (𝒢.edgeSubgroupoid e).objs :=
  (imGroupoidIso (𝒢.αSrc e) (𝒢.αSrc_totalMap_injective e)).symm.trans
    (imGroupoidIso (𝒢.α e) (𝒢.α_totalMap_injective e))

theorem range_αSrc_rev_obj (e : Γ.E) :
    Set.range (𝒢.αSrc (Γ.rev e)).obj = Set.range (𝒢.α e).obj := by
  ext y; simp only [Set.mem_range, αSrc_rev_obj]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨_, hz⟩, fun ⟨z, hz⟩ ↦
    ⟨Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm) z, ?_⟩⟩
  rwa [cast_cancel_symm 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm z]

/-- Associated graph of partial isomorphisms `\Gamma^{\mathrm{pi}}` (`\label{rem:treepigraphgpd}`)
on unit spaces `v ↦ 𝒢.vertexGroupoid v`, defined for any `𝒢 : GraphOfGroupoids Γ`. -/
noncomputable abbrev toGraphOfPartialIsos : GraphOfPartialIsos.{u, v, w} Γ where
  vertexSet := 𝒢.vertexGroupoid
  edgeIso e :=
    { dom := Set.range (𝒢.αSrc e).obj, cod := Set.range (𝒢.α e).obj
      toEquiv := (Equiv.ofInjective (𝒢.αSrc e).obj (𝒢.αSrc_obj_injective e)).symm.trans
        (Equiv.ofInjective (𝒢.α e).obj (𝒢.α_obj_injective e)) }
  dom_rev := 𝒢.range_αSrc_rev_obj
  apply_rev e x := by
    obtain ⟨z, hzx⟩ := x.2
    let eSrc := Equiv.ofInjective (𝒢.αSrc e).obj (𝒢.αSrc_obj_injective e)
    let eTgt := Equiv.ofInjective (𝒢.α e).obj (𝒢.α_obj_injective e)
    let eRevSrc := Equiv.ofInjective (𝒢.αSrc (Γ.rev e)).obj (𝒢.αSrc_obj_injective (Γ.rev e))
    let eRevTgt := Equiv.ofInjective (𝒢.α (Γ.rev e)).obj (𝒢.α_obj_injective (Γ.rev e))
    have hsymm : eSrc.symm x = z := eSrc.symm_apply_eq.mpr (Subtype.ext hzx.symm)
    let z' := Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm) z
    have hz'_src : (𝒢.αSrc (Γ.rev e)).obj z' = (𝒢.α e).obj z := by
      rw [𝒢.αSrc_rev_obj e z', cast_cancel_symm 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm z]
    have hy_val : ((eSrc.symm.trans eTgt) x).1 = (𝒢.α e).obj z := by
      change (eTgt (eSrc.symm x)).1 = (𝒢.α e).obj z; rw [hsymm]; rfl
    let ySub : Set.range (𝒢.αSrc (Γ.rev e)).obj :=
      ⟨((eSrc.symm.trans eTgt) x).1,
        (𝒢.range_αSrc_rev_obj e).symm ▸ ((eSrc.symm.trans eTgt) x).2⟩
    have hsub : ySub = eRevSrc z' := Subtype.ext (hy_val.trans hz'_src.symm)
    change (eRevTgt (eRevSrc.symm ySub)).1 = _; rw [hsub, Equiv.symm_apply_apply]
    change (𝒢.α (Γ.rev e)).obj z' = _
    rw [𝒢.α_rev_obj e z', cast_cancel_symm 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm z, hzx]

theorem IsWide.αSrc_obj_surjective {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}
    (hW : 𝒢.IsWide) (e : Γ.E) : Function.Surjective (𝒢.αSrc e).obj := fun x ↦ by
  obtain ⟨z, hz⟩ := hW (Γ.rev e) (Equiv.cast (congrArg 𝒢.vertexGroupoid (Γ.tgt_rev e).symm) x)
  refine ⟨Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e)) z, ?_⟩
  rw [𝒢.αSrc_obj, cast_cancel_symm 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e) z, hz,
    cast_cancel_symm 𝒢.vertexGroupoid (Γ.tgt_rev e).symm x]

/-- Canonical transition bijection `\phi_e^0 : \caG_{o(e)}^{(0)} \simeq \caG_{t(e)}^{(0)}` induced
by a wide graph of groupoids (Section 7.1, eq. (7.1)). -/
noncomputable def objEquiv (hW : 𝒢.IsWide) (e : Γ.E) :
    𝒢.vertexGroupoid (Γ.src e) ≃ 𝒢.vertexGroupoid (Γ.tgt e) :=
  (Equiv.ofBijective (𝒢.αSrc e).obj ⟨𝒢.αSrc_obj_injective e, hW.αSrc_obj_surjective e⟩).symm.trans
    (Equiv.ofBijective (𝒢.α e).obj ⟨𝒢.α_obj_injective e, hW e⟩)

@[simp, grind =] theorem objEquiv_αSrc_obj (hW : 𝒢.IsWide) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    𝒢.objEquiv hW e ((𝒢.αSrc e).obj z) = (𝒢.α e).obj z := by
  let bSrc := Equiv.ofBijective (𝒢.αSrc e).obj ⟨𝒢.αSrc_obj_injective e, hW.αSrc_obj_surjective e⟩
  let bTgt := Equiv.ofBijective (𝒢.α e).obj ⟨𝒢.α_obj_injective e, hW e⟩
  change bTgt (bSrc.symm (bSrc z)) = (𝒢.α e).obj z; rw [bSrc.symm_apply_apply]; rfl

@[simp, grind =] theorem objEquiv_symm_α_obj (hW : 𝒢.IsWide) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (𝒢.objEquiv hW e).symm ((𝒢.α e).obj z) = (𝒢.αSrc e).obj z :=
  (𝒢.objEquiv hW e).symm_apply_eq.mpr (𝒢.objEquiv_αSrc_obj hW e z).symm

@[simp] theorem objEquiv_rev_apply (hW : 𝒢.IsWide) (e : Γ.E)
    (y : 𝒢.vertexGroupoid (Γ.tgt e)) :
    𝒢.objEquiv hW (Γ.rev e) y =
      Equiv.cast (congrArg 𝒢.vertexGroupoid (Γ.tgt_rev e).symm) ((𝒢.objEquiv hW e).symm y) := by
  obtain ⟨z, rfl⟩ := hW e y
  let z' := Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm) z
  have hz' : (𝒢.αSrc (Γ.rev e)).obj z' = (𝒢.α e).obj z := by
    rw [𝒢.αSrc_rev_obj e z', cast_cancel_symm 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm z]
  rw [← hz', 𝒢.objEquiv_αSrc_obj hW (Γ.rev e) z', hz', 𝒢.objEquiv_symm_α_obj hW e z,
    𝒢.α_rev_obj e z', cast_cancel_symm 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm z]

theorem IsWide.isFull_toGraphOfPartialIsos {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}
    (hW : 𝒢.IsWide) : 𝒢.toGraphOfPartialIsos.IsFull := fun e ↦
  ⟨Set.range_eq_univ.mpr (hW.αSrc_obj_surjective e), Set.range_eq_univ.mpr (hW e)⟩

theorem IsWide.toGraphOfPartialIsos_edgeIso {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}
    (hW : 𝒢.IsWide) (e : Γ.E) :
    𝒢.toGraphOfPartialIsos.edgeIso e = PartialIso.ofEquiv (𝒢.objEquiv hW e) := by
  refine PartialIso.ext (hW.isFull_toGraphOfPartialIsos e).1
    (hW.isFull_toGraphOfPartialIsos e).2 fun x _ ↦ ?_
  obtain ⟨z, rfl⟩ := hW.αSrc_obj_surjective e x
  rw [PartialIso.ofEquiv_toEquiv_apply_val, 𝒢.objEquiv_αSrc_obj]
  let eSrc := Equiv.ofInjective (𝒢.αSrc e).obj (𝒢.αSrc_obj_injective e)
  let eTgt := Equiv.ofInjective (𝒢.α e).obj (𝒢.α_obj_injective e)
  change (eTgt (eSrc.symm (eSrc z))).1 = (𝒢.α e).obj z; rw [eSrc.symm_apply_apply]; rfl

/-- Transition bijection along a quiver path `p : Γ.Path a b` for a wide graph of groupoids. -/
noncomputable def pathObjEquiv (hW : 𝒢.IsWide) {a : Γ.V} :
    ∀ {b : Γ.V}, Γ.Path a b → (𝒢.vertexGroupoid a ≃ 𝒢.vertexGroupoid b)
  | _, .nil => Equiv.refl _
  | _, .cons p e => (pathObjEquiv hW p).trans
      ((Equiv.cast (congrArg 𝒢.vertexGroupoid e.2.1.symm)).trans
        ((𝒢.objEquiv hW e.1).trans (Equiv.cast (congrArg 𝒢.vertexGroupoid e.2.2))))

theorem toGraphOfPartialIsos_pathIso_eq_ofEquiv (hW : 𝒢.IsWide) {a b : Γ.V} (p : Γ.Path a b) :
    𝒢.toGraphOfPartialIsos.pathIso p = PartialIso.ofEquiv (𝒢.pathObjEquiv hW p) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [GraphOfPartialIsos.pathIso_cons, GraphOfPartialIsos.dartIso_def, ih,
      hW.toGraphOfPartialIsos_edgeIso e.1, pathObjEquiv]
    simp only [PartialIso.ofEquiv_trans]

/-- Canonical identification `\tau|_{G_v^{(0)}} : \caG_v^{(0)} \simeq \caG_r^{(0)}` along the unique
tree path in a spanning tree `T : Γ.SpanningTree` to a chosen root `r : Γ.V` (`\label{eq:X}`). -/
noncomputable def treeObjEquiv (hW : 𝒢.IsWide) (T : Γ.SpanningTree) (r v : Γ.V) :
    𝒢.vertexGroupoid v ≃ 𝒢.vertexGroupoid r := 𝒢.pathObjEquiv hW (T.path v r)

@[simp] theorem treeObjEquiv_self (hW : 𝒢.IsWide) (T : Γ.SpanningTree) (r : Γ.V) :
    𝒢.treeObjEquiv hW T r r = Equiv.refl (𝒢.vertexGroupoid r) := by
  rw [treeObjEquiv, T.path_self]; rfl

@[simp] theorem treeObjEquiv_objEquiv_of_mem (hW : 𝒢.IsWide) (T : Γ.SpanningTree) (r : Γ.V)
    {e : Γ.E} (he : e ∈ T.darts) (x : 𝒢.vertexGroupoid (Γ.src e)) :
    𝒢.treeObjEquiv hW T r (Γ.tgt e) (𝒢.objEquiv hW e x) = 𝒢.treeObjEquiv hW T r (Γ.src e) x := by
  let P := 𝒢.toGraphOfPartialIsos; let q := (Γ.dart e).toPath.comp (T.path (Γ.tgt e) r)
  have hpath_eq : TauCeti.SerreGraph.Path.reduce Γ q = T.path (Γ.src e) r := by
    refine T.eq_path (TauCeti.SerreGraph.Path.isReduced_reduce Γ _) fun d hd ↦ ?_
    have hsub := (TauCeti.SerreGraph.Path.darts_reduce_sublist Γ q).subset hd
    simp only [q, TauCeti.SerreGraph.Path.darts_comp, TauCeti.SerreGraph.Path.darts_toPath,
      TauCeti.SerreGraph.dart_val, List.singleton_append, List.mem_cons] at hsub
    exact hsub.elim (fun h ↦ h ▸ he) T.mem_of_mem_darts_path
  obtain ⟨hdom, hred⟩ := P.pathIso_restrLe_reduce q
  have hcomp_iso : P.pathIso q =
      PartialIso.ofEquiv ((𝒢.objEquiv hW e).trans (𝒢.treeObjEquiv hW T r (Γ.tgt e))) := by
    dsimp only [P, q]
    rw [GraphOfPartialIsos.pathIso_comp, GraphOfPartialIsos.pathIso_dart_toPath,
      hW.toGraphOfPartialIsos_edgeIso e,
      𝒢.toGraphOfPartialIsos_pathIso_eq_ofEquiv hW (T.path (Γ.tgt e) r), PartialIso.ofEquiv_trans]
    rfl
  have hred_iso : P.pathIso (TauCeti.SerreGraph.Path.reduce Γ q) =
      PartialIso.ofEquiv (𝒢.treeObjEquiv hW T r (Γ.src e)) := by
    rw [hpath_eq, 𝒢.toGraphOfPartialIsos_pathIso_eq_ofEquiv hW (T.path (Γ.src e) r)]; rfl
  have hx_dom : x ∈ (P.pathIso q).dom := by rw [hcomp_iso]; trivial
  have hval := hred x hx_dom
  rw [PartialIso.toEquiv_congr hred_iso (hdom hx_dom),
    PartialIso.toEquiv_congr hcomp_iso hx_dom] at hval
  exact hval.symm

/-- Restrict a graph of groupoids `𝒢` over `Γ` to a spanning tree `T : Γ.SpanningTree`. -/
def restrictSpanningTree (T : Γ.SpanningTree) :
    GraphOfGroupoids.{u, v, w, w', x, x'} (Γ.restrict T.darts T.rev_mem) where
  vertexGroupoid := 𝒢.vertexGroupoid
  edgeGroupoid := fun y ↦ 𝒢.edgeGroupoid (TauCeti.SerreGraph.GeomEdge.lift
    (Γ.restrict T.darts T.rev_mem) (fun d ↦ Γ.toGeomEdge d.1) (fun d ↦ Γ.toGeomEdge_rev d.1) y)
  α d := groupoidCastFunctor 𝒢.edgeGroupoid
    (TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge (Γ.restrict T.darts T.rev_mem)
      (fun d ↦ Γ.toGeomEdge d.1) (fun d ↦ Γ.toGeomEdge_rev d.1) d) ⋙ 𝒢.α d.1
  α_totalMap_injective d := fun _ _ h ↦
    groupoidCastFunctor_totalMap_injective 𝒢.edgeGroupoid _ (𝒢.α_totalMap_injective d.1 h)

theorem IsWide.restrictSpanningTree {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}
    (hW : 𝒢.IsWide) (T : Γ.SpanningTree) : (𝒢.restrictSpanningTree T).IsWide := fun d y ↦ by
  obtain ⟨z, hz⟩ := hW d.1 y
  have hlift := TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge (Γ.restrict T.darts T.rev_mem)
    (fun d ↦ Γ.toGeomEdge d.1) (fun d ↦ Γ.toGeomEdge_rev d.1) d
  refine ⟨Equiv.cast (congrArg 𝒢.edgeGroupoid hlift.symm) z, ?_⟩
  change (𝒢.α d.1).obj (Equiv.cast (congrArg 𝒢.edgeGroupoid hlift) _) = y
  rwa [cast_cancel_symm 𝒢.edgeGroupoid hlift.symm z]

/-- A graph of groupoids `𝒢` is rooted at `(T, r)` if the restricted tree of partial isomorphisms
along the spanning tree `T` is rooted at `r : Γ.V` (`\label{eq:X}`). -/
def IsRootedAt (T : Γ.SpanningTree) (r : Γ.V) : Prop :=
  (𝒢.restrictSpanningTree T).toGraphOfPartialIsos.IsRooted r

theorem isRootedAt_def (T : Γ.SpanningTree) (r : Γ.V) :
    𝒢.IsRootedAt T r ↔ (𝒢.restrictSpanningTree T).toGraphOfPartialIsos.IsRooted r := Iff.rfl

/-- Every wide graph of groupoids is rooted at every spanning tree `T` and every vertex `r`. -/
theorem IsWide.isRootedAt {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}
    (hW : 𝒢.IsWide) (T : Γ.SpanningTree) (r : Γ.V) : 𝒢.IsRootedAt T r :=
  (hW.restrictSpanningTree T).isFull_toGraphOfPartialIsos.isRooted T.isTree r

/-- Canonical root-identification map `\tau_v : \caG_v^{(0)} \to \caG_r^{(0)}` (`\label{eq:X}`)
associated to a rooted spanning tree `(T, r)`. -/
noncomputable def rootObj {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r) (v : Γ.V)
    (x : 𝒢.vertexGroupoid v) : 𝒢.vertexGroupoid r :=
  (𝒢.restrictSpanningTree T).toGraphOfPartialIsos.rootRep hR ⟨v, x⟩

theorem rootObj_def {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r) (v : Γ.V)
    (x : 𝒢.vertexGroupoid v) :
    𝒢.rootObj hR v x = (𝒢.restrictSpanningTree T).toGraphOfPartialIsos.rootRep hR ⟨v, x⟩ := rfl

@[simp] theorem rootObj_root {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r)
    (x : 𝒢.vertexGroupoid r) : 𝒢.rootObj hR r x = x :=
  (𝒢.restrictSpanningTree T).toGraphOfPartialIsos.rootRep_root hR x

/-- For each vertex `v : Γ.V`, `𝒢.rootObj hR v : 𝒢.vertexGroupoid v → 𝒢.vertexGroupoid r` is
injective. -/
theorem rootObj_injective {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r) (v : Γ.V) :
    Function.Injective (𝒢.rootObj hR v) := fun x y hxy ↦ by
  have hrel := ((𝒢.restrictSpanningTree T).toGraphOfPartialIsos.rootRep_eq_iff hR).mp hxy
  exact ((𝒢.restrictSpanningTree T).toGraphOfPartialIsos.equivSetoid_same_vertex_iff
    T.isTree.isAcyclic x y).mp hrel

/-- For every tree dart `e ∈ T.darts` and edge object `z`, `rootObj` identifies `(𝒢.α e).obj z`
and `(𝒢.αSrc e).obj z`. -/
theorem rootObj_α_eq_αSrc {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r)
    {e : Γ.E} (he : e ∈ T.darts) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    𝒢.rootObj hR (Γ.tgt e) ((𝒢.α e).obj z) = 𝒢.rootObj hR (Γ.src e) ((𝒢.αSrc e).obj z) := by
  let ΓT := Γ.restrict T.darts T.rev_mem
  let 𝒢T := 𝒢.restrictSpanningTree T
  let d : ΓT.E := ⟨e, he⟩
  have hlift := TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge ΓT
    (fun d ↦ Γ.toGeomEdge d.1) (fun d ↦ Γ.toGeomEdge_rev d.1) d
  let zT : 𝒢T.edgeGroupoid (ΓT.toGeomEdge d) := Equiv.cast (congrArg 𝒢.edgeGroupoid hlift.symm) z
  have hα : (𝒢T.α d).obj zT = (𝒢.α e).obj z := by
    change (𝒢.α e).obj (Equiv.cast (congrArg 𝒢.edgeGroupoid hlift) zT) = (𝒢.α e).obj z
    rw [cast_cancel_symm 𝒢.edgeGroupoid hlift.symm z]
  have hαSrc : (𝒢T.αSrc d).obj zT = (𝒢.αSrc e).obj z := by
    have hlift_rev := TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge ΓT
      (fun d ↦ Γ.toGeomEdge d.1) (fun d ↦ Γ.toGeomEdge_rev d.1) (ΓT.rev d)
    have hcast_eq : Equiv.cast (congrArg 𝒢.edgeGroupoid hlift_rev)
        (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev d).symm) zT) =
        Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm) z := by
      have h1 : HEq (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev d).symm) zT) zT :=
        cast_heq _ _
      have h2 : HEq zT z := cast_heq _ _
      have h3 : HEq (Equiv.cast (congrArg 𝒢.edgeGroupoid hlift_rev)
          (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev d).symm) zT))
          (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev d).symm) zT) :=
        cast_heq _ _
      have h4 : HEq (Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm) z) z :=
        cast_heq _ _
      exact eq_of_heq ((h3.trans (h1.trans h2)).trans h4.symm)
    change Equiv.cast (congrArg 𝒢.vertexGroupoid (Γ.tgt_rev e))
      ((𝒢.α (Γ.rev e)).obj (Equiv.cast (congrArg 𝒢.edgeGroupoid hlift_rev)
        (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev d).symm) zT))) =
      Equiv.cast (congrArg 𝒢.vertexGroupoid (Γ.tgt_rev e))
        ((𝒢.α (Γ.rev e)).obj (Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm) z))
    rw [hcast_eq]
  change 𝒢T.toGraphOfPartialIsos.rootRep hR ⟨Γ.tgt e, (𝒢.α e).obj z⟩ =
    𝒢T.toGraphOfPartialIsos.rootRep hR ⟨Γ.src e, (𝒢.αSrc e).obj z⟩
  rw [𝒢T.toGraphOfPartialIsos.rootRep_eq_iff hR]
  have hz_dom : (𝒢.αSrc e).obj z ∈ (𝒢T.toGraphOfPartialIsos.edgeIso d).dom := ⟨zT, hαSrc⟩
  refine 𝒢T.toGraphOfPartialIsos.equivSetoid_of_path (ΓT.dart d).toPath
    (by rw [GraphOfPartialIsos.pathIso_dart_toPath]; exact hz_dom) ?_
  refine (PartialIso.toEquiv_congr (𝒢T.toGraphOfPartialIsos.pathIso_dart_toPath d) _).trans ?_
  let eSrc := Equiv.ofInjective (𝒢T.αSrc d).obj (𝒢T.αSrc_obj_injective d)
  let eTgt := Equiv.ofInjective (𝒢T.α d).obj (𝒢T.α_obj_injective d)
  have hsymm : eSrc.symm ⟨(𝒢.αSrc e).obj z, hz_dom⟩ = zT :=
    eSrc.symm_apply_eq.mpr (Subtype.ext hαSrc.symm)
  change (eTgt (eSrc.symm ⟨(𝒢.αSrc e).obj z, hz_dom⟩)).1 = (𝒢.α e).obj z
  rw [hsymm]; exact hα

/-- For a rooted graph of groupoids `(T, r)`, every vertex object `x : 𝒢.vertexGroupoid v` lies in
the domain of the unique reduced spanning-tree path partial isomorphism from `v` to `r`, which maps
`x` to `𝒢.rootObj hR v x`. -/
theorem exists_treePath_to_rootObj {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r)
    (v : Γ.V) (x : 𝒢.vertexGroupoid v) :
    ∃ p : (Γ.restrict T.darts T.rev_mem).Path v r,
      TauCeti.SerreGraph.Path.IsReduced (Γ.restrict T.darts T.rev_mem) p ∧
      ∃ hx : x ∈ ((𝒢.restrictSpanningTree T).toGraphOfPartialIsos.pathIso p).dom,
        (((𝒢.restrictSpanningTree T).toGraphOfPartialIsos.pathIso p).toEquiv ⟨x, hx⟩).1 =
          𝒢.rootObj hR v x := by
  have hrel := ((𝒢.restrictSpanningTree T).toGraphOfPartialIsos.equivSetoid.symm
    ((𝒢.restrictSpanningTree T).toGraphOfPartialIsos.equivSetoid_rootRep hR ⟨v, x⟩))
  exact hrel

end Basic
end GraphOfGroupoids

/-- Representation of a tree of groupoids `(𝒢, hT)` on a forest `F` equipped with a groupoid
action `M : GroupoidGraphAction G F` (Section 5, Definition 5.11). -/
structure TreeOfGroupoidsRep {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (hT : Γ.IsTree)
    {G : Type z} [Groupoid.{z'} G] {F : TauCeti.SerreGraph.{y, y'}}
    (M : GroupoidGraphAction G F) where
  /-- Underlying representation `\chi : \caF^{\mathrm{pi}}(T) \to F`. -/
  rep : 𝒢.toGraphOfPartialIsos.Representation hT F
  /-- Fiberwise injectivity ensuring `\caG_{\chi, v}` and `\caG_{\chi, e}` are subgroupoids of `G`.
  -/
  isSectionRep : rep.IsSectionRep M
  /-- Isomorphisms `\iota_v : \caG_v \xrightarrow{\sim} \caG_{\chi, v}` (`v : Γ.V`). -/
  vertexIso : ∀ v : Γ.V,
    GroupoidIso (𝒢.vertexGroupoid v) (rep.inducedVertexSubgroupoid M isSectionRep v).objs
  /-- Isomorphisms `\iota_e : \caG_e \xrightarrow{\sim} \caG_{\chi, e}` (`e : Γ.E`). -/
  edgeIso : ∀ e : Γ.E,
    GroupoidIso (𝒢.edgeGroupoid (Γ.toGeomEdge e))
      (rep.inducedEdgeSubgroupoid M isSectionRep e).objs
  /-- Commutativity of `\iota_{t(e)} \circ \alpha_e` with inclusion `\caG_{\chi, e} \hookrightarrow
  \caG_{\chi, t(e)}` (Definition 5.11). -/
  comm : ∀ e : Γ.E,
    𝒢.α e ⋙ (vertexIso (Γ.tgt e)).toFunctor =
      (edgeIso e).toFunctor ⋙
        Subgroupoid.inclusion (rep.inducedEdgeSubgroupoid_le_tgt M isSectionRep e)

/-- A tree of representatives `(\caG(T), \chi)` (`\label{def:treeofrepr}`, Definition 5.13) for a
groupoid action `M : GroupoidGraphAction G F` on a forest `F`, based on a rooted tree `(Γ, root)`.
-/
structure TreeOfRepresentatives {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (hT : Γ.IsTree)
    {G : Type z} [Groupoid.{z'} G] {F : TauCeti.SerreGraph.{y, y'}}
    (M : GroupoidGraphAction G F) extends TreeOfGroupoidsRep 𝒢 hT M where
  /-- Chosen root `r ∈ T⁰` of the underlying tree `Γ`. -/
  root : Γ.V
  /-- The underlying tree of partial isomorphisms `T^{pi}` is rooted at `root`. -/
  isRooted : 𝒢.toGraphOfPartialIsos.IsRooted root
  /-- Pairwise disjointness of the `G`-saturations of `rep.vertexRep v` (`v : Γ.V`). -/
  pairwise_disjoint_vertexSaturation :
    Pairwise fun v w : Γ.V ↦
      Disjoint (M.vertexAction.saturation (rep.vertexRep v))
        (M.vertexAction.saturation (rep.vertexRep w))
  /-- The `G`-saturations of `rep.vertexRep v` (`v : Γ.V`) cover `F.V`. -/
  iUnion_vertexSaturation_eq_univ :
    (⋃ v : Γ.V, M.vertexAction.saturation (rep.vertexRep v)) = Set.univ

namespace TreeOfRepresentatives

/-- Fullness of the underlying tree of partial isomorphisms, automatic whenever `𝒢.IsWide` holds. -/
def IsFull {Γ : TauCeti.SerreGraph.{u, v}}
    {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ} {hT : Γ.IsTree}
    {G : Type z} [Groupoid.{z'} G] {F : TauCeti.SerreGraph.{y, y'}}
    {M : GroupoidGraphAction G F} (_ : TreeOfRepresentatives 𝒢 hT M) : Prop :=
  𝒢.toGraphOfPartialIsos.IsFull

/-- Every tree of representatives over a wide tree of groupoids has a full underlying tree of
partial isomorphisms. -/
theorem isFull_of_isWide {Γ : TauCeti.SerreGraph.{u, v}}
    {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ} {hT : Γ.IsTree}
    {G : Type z} [Groupoid.{z'} G] {F : TauCeti.SerreGraph.{y, y'}}
    {M : GroupoidGraphAction G F} (R : TreeOfRepresentatives 𝒢 hT M) (hW : 𝒢.IsWide) :
    R.IsFull := hW.isFull_toGraphOfPartialIsos

end TreeOfRepresentatives

end Papers.arxiv_2107_09576

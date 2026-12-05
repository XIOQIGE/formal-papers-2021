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

public import Papers.arxiv_2107_09576.Desingularization
public import Papers.arxiv_2107_09576.BassSerreTree

/-!
# The Structure Theorem for Groupoid Actions on Forests

Formalization of Section 8 and Theorem A of dal Verme and Weigel,
*Bass-Serre theory for groupoids* (`arXiv:2107.09576v2`):

* **Injectivity of locally star-injective graph morphisms into trees**:
  `graphHom_injective_of_local_star_injective`.
* **Canonical groupoid homomorphism `\psi : \pi_1(\mathcal{G}(\Gamma)) \to G`**: `bsOrient`,
  `bsOrient_isOrientation`, `desingPsi`, `desingPsi_obj_bijective`, `desingPsi_isStrong`,
  `desingPsi_obj_absEdgeObj`, `desingPsi_map_absEdgeMap`.
* **Equivariant graph homomorphism `\Psi : X_{\mathcal{G}(\Gamma)} \to F`**: `desingGraphHom`,
  `desingGraphHom_momentumV`, `desingGraphHom_equivariantV`, `desingGraphHom_equivariantE`.
* **Fundamental-domain remark, local star bijection, Structure Theorem, and Theorem A**:
  `desingularization_vertex_fundamental_domain`, `desingularization_edge_fundamental_domain`,
  `desingGraphHom_bijOn_star`, `desingPsiIso`, `desingGraphIso`, `structure_theorem`, `theorem_A`,
  `theorem_A_wide`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

universe u v w x u' v'

namespace Papers.arxiv_2107_09576

open scoped Papers.arxiv_2107_09576

open CategoryTheory TauCeti

/-! ## 1. Injectivity of Locally Star-Injective Graph Homomorphisms -/

section LocalStarMaps

private lemma isReduced_mapPath_of_local_star_injective {Λ : TauCeti.SerreGraph.{u, v}}
    {Δ : TauCeti.SerreGraph.{w, x}} (f : Λ.Hom Δ)
    (hstar : ∀ u : Λ.V, Set.InjOn f.mapE (star Λ u)) {a b : Λ.V} (p : Λ.Path a b)
    (hp : TauCeti.SerreGraph.Path.IsReduced Λ p) :
    TauCeti.SerreGraph.Path.IsReduced Δ (f.toPrefunctor.mapPath p) := by
  induction p with
  | nil => simp
  | cons p e ih =>
    cases p with
    | nil => exact TauCeti.SerreGraph.Path.isReduced_toPath Δ _
    | cons p k =>
      have hp' := (TauCeti.SerreGraph.Path.isReduced_cons_cons Λ p k e).mp hp
      rw [Prefunctor.mapPath_cons, Prefunctor.mapPath_cons]
      refine (TauCeti.SerreGraph.Path.isReduced_cons_cons Δ _ _ _).mpr ⟨ih hp'.1, fun hrev ↦ ?_⟩
      apply hp'.2
      have he_mem : Λ.rev e.1 ∈ star Λ (Λ.tgt k.1) := by
        rw [mem_star_iff, Λ.tgt_rev, k.2.2]; exact e.2.1
      have hmap_eq : f.mapE (Λ.rev e.1) = f.mapE k.1 := by
        rw [f.map_rev]; change Δ.rev (f.toPrefunctor.map e).1 = (f.toPrefunctor.map k).1
        rw [hrev, Δ.rev_rev]
      exact (Λ.rev_rev e.1).symm.trans (congrArg Λ.rev (hstar (Λ.tgt k.1) he_mem rfl hmap_eq))

/-- A homomorphism from a connected Serre graph into a tree that is injective on the star of every
vertex is injective on both vertices and darts. -/
theorem graphHom_injective_of_local_star_injective {Λ : TauCeti.SerreGraph.{u, v}}
    {Δ : TauCeti.SerreGraph.{w, x}} (f : Λ.Hom Δ) (hΛ : Λ.Connected) (hΔ : Δ.IsTree)
    (hstar : ∀ u : Λ.V, Set.InjOn f.mapE (star Λ u)) :
    Function.Injective f.mapV ∧ Function.Injective f.mapE := by
  have hV : Function.Injective f.mapV := fun v w hvw ↦ by
    obtain ⟨p⟩ :=
      (TauCeti.SerreGraph.preconnected_iff Λ).mp ((TauCeti.SerreGraph.connected_iff Λ).mp hΛ).2 v w
    have hvw' : f.toPrefunctor.obj v = f.toPrefunctor.obj w := hvw
    let q := TauCeti.SerreGraph.Path.reduce Λ p
    let r : Δ.Path (f.toPrefunctor.obj v) (f.toPrefunctor.obj v) :=
      (f.toPrefunctor.mapPath q).cast rfl hvw'.symm
    have hr_nil : r = Quiver.Path.nil := hΔ.isAcyclic.eq_of_isReduced
      ((TauCeti.SerreGraph.Path.isReduced_cast Δ rfl hvw'.symm _).mpr
        (isReduced_mapPath_of_local_star_injective f hstar q
          (TauCeti.SerreGraph.Path.isReduced_reduce Λ p)))
      (TauCeti.SerreGraph.Path.isReduced_nil Δ _)
    have hlen : (TauCeti.SerreGraph.Path.darts Λ q).length = 0 := by
      have h1 := congrArg (fun s ↦ (TauCeti.SerreGraph.Path.darts Δ s).length) hr_nil
      dsimp only [r] at h1
      rw [TauCeti.SerreGraph.Path.darts_cast Δ rfl hvw'.symm (f.toPrefunctor.mapPath q),
        TauCeti.SerreGraph.Hom.darts_mapPath Λ f q, TauCeti.SerreGraph.Path.darts_nil,
        List.length_map, List.length_nil] at h1
      exact h1
    exact match q, hlen with | .nil, _ => rfl | .cons _ _, h => by simp at h
  refine ⟨hV, fun e₁ e₂ he ↦ hstar (Λ.tgt e₁) rfl ?_ he⟩
  exact (hV ((TauCeti.SerreGraph.Hom.map_tgt Λ f e₁).symm.trans
    ((congrArg Δ.tgt he).trans (TauCeti.SerreGraph.Hom.map_tgt Λ f e₂)))).symm

private lemma graphHom_surjective_of_local_star_surjective {Λ : TauCeti.SerreGraph.{u, v}}
    {Δ : TauCeti.SerreGraph.{w, x}} (f : Λ.Hom Δ) (hΔ : Δ.Connected) (v₀ : Λ.V)
    (hstar : ∀ u : Λ.V, Set.SurjOn f.mapE (star Λ u) (star Δ (f.mapV u))) :
    Function.Surjective f.mapV ∧ Function.Surjective f.mapE := by
  have hV : Function.Surjective f.mapV := fun w ↦ by
    obtain ⟨p⟩ := (TauCeti.SerreGraph.preconnected_iff Δ).mp
      ((TauCeti.SerreGraph.connected_iff Δ).mp hΔ).2 (f.mapV v₀) w
    induction p with
    | nil => exact ⟨v₀, rfl⟩
    | @cons b c p d ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨e', _, he'_map⟩ := hstar u (by rw [mem_star_iff, Δ.tgt_rev, hu]; exact d.2.1)
      refine ⟨Λ.tgt (Λ.rev e'), ?_⟩
      rw [← TauCeti.SerreGraph.Hom.map_tgt Λ f (Λ.rev e'), f.map_rev, he'_map, Δ.rev_rev, d.2.2]
  refine ⟨hV, fun d ↦ ?_⟩
  obtain ⟨u, hu⟩ := hV (Δ.tgt d)
  obtain ⟨e, _, he⟩ := hstar u (by rw [mem_star_iff, hu]); exact ⟨e, he⟩

private lemma groupoidInv_comp_aux {C : Type*} [Groupoid C] {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    Groupoid.inv (f ≫ g) = Groupoid.inv g ≫ Groupoid.inv f := by
  rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.inv_comp]
private lemma groupoidInv_eqToHom_aux {C : Type*} [Groupoid C] {a b : C} (h : a = b) :
    Groupoid.inv (eqToHom h) = eqToHom h.symm := by
  subst h; rw [eqToHom_refl, Groupoid.inv_eq_inv, IsIso.inv_id]
private lemma groupoidInv_inv_aux {C : Type*} [Groupoid C] {a b : C} (f : a ⟶ b) :
    Groupoid.inv (Groupoid.inv f) = f := by
  rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.inv_inv]
private lemma smul_congr_elem {C : Type*} [Groupoid C] {X : Type*} (A : GroupoidAction C X)
    {a b : C} (g : a ⟶ b) {x₁ x₂ : X} (hx : x₁ = x₂)
    (h₁ : A.momentum x₁ = a) (h₂ : A.momentum x₂ = a) :
    A.smul g x₁ h₁ = A.smul g x₂ h₂ := by subst hx; rfl
private lemma smulE_congr_elem {C : Type*} [Groupoid C] {Λ : TauCeti.SerreGraph}
    (A : GroupoidGraphAction C Λ) {a b : C} (g : a ⟶ b) {e₁ e₂ : Λ.E} (he : e₁ = e₂)
    (h₁ : A.vertexAction.momentum (Λ.src e₁) = a) (h₂ : A.vertexAction.momentum (Λ.src e₂) = a) :
    A.smulE g e₁ h₁ = A.smulE g e₂ h₂ := by subst he; rfl

private lemma groupoidIso_exists_map_eq {C₁ : Type*} {C₂ : Type*} [Groupoid C₁] [Groupoid C₂]
    (iso : GroupoidIso C₁ C₂) {a b : C₁} (f : iso.toFunctor.obj a ⟶ iso.toFunctor.obj b) :
    ∃ g : a ⟶ b, iso.toFunctor.map g = f := by
  refine ⟨eqToHom (Functor.congr_obj iso.left_inv a).symm ≫
      iso.invFunctor.map f ≫ eqToHom (Functor.congr_obj iso.left_inv b), ?_⟩
  have hr := Functor.congr_hom iso.right_inv f
  simp only [Functor.comp_map, Functor.id_map] at hr
  rw [iso.toFunctor.map_comp, iso.toFunctor.map_comp, eqToHom_map, eqToHom_map, hr]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]

end LocalStarMaps

/-! ## 2. Orientation Alignment and Canonical Homomorphism `\psi` -/

section WithDesing

variable {G : Type u} [Groupoid.{v} G] {F : TauCeti.SerreGraph.{w, x}}
variable {M : GroupoidGraphAction G F} (D : Desingularization.{u, v, w, x, u', v'} M)

/-- The Bass-Serre orientation `D.orientᶜ` aligned with the desingularization orientation `D.orient`
so that `srcToAbsEdge`/`tgtToAbsEdge` match `eSec_src`/`eSec_tgt` identically on every dart. -/
abbrev bsOrient : Set D.Γ.E := D.orientᶜ

/-- `bsOrient D` (`D.orientᶜ`) is an orientation of `D.Γ`. -/
theorem bsOrient_isOrientation : D.Γ.IsOrientation D.orientᶜ := isOrientation_compl D.hO

private noncomputable abbrev vPt (v : D.Γ.V) (u : D.𝒢.vertexGroupoid v) : F.V :=
  (D.vSec v).toFun ⟨(D.vtxToG v).obj u, D.vtxToG_obj_mem_dom v u⟩
private noncomputable abbrev ePt (e : D.Γ.E) (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)) : F.E :=
  (D.eSec e).toFun ⟨(D.edgeToG e).obj z, D.edgeToG_obj_mem_dom e z⟩
private noncomputable abbrev bsF : TauCeti.SerreGraph :=
  bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)
private noncomputable abbrev bsA : GroupoidGraphAction (Pi1Obj D.𝒢 D.isRootedAt) (bsF D) :=
  bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)
private noncomputable def edgeHomVtx (e : D.Γ.E) (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)) :
    (D.vtxToG (D.Γ.src e)).obj ((D.𝒢.αSrc e).obj z) ⟶
      (D.vtxToG (D.Γ.tgt e)).obj ((D.𝒢.α e).obj z) := D.edgeHom e z
private lemma edgeHomVtx_conj (e : D.Γ.E) {z₁ z₂ : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)}
    (h : z₁ ⟶ z₂) : (D.vtxToG (D.Γ.src e)).map ((D.𝒢.αSrc e).map h) ≫ edgeHomVtx D e z₂ =
      edgeHomVtx D e z₁ ≫ (D.vtxToG (D.Γ.tgt e)).map ((D.𝒢.α e).map h) := D.edgeHom_conj e h
private lemma αSrc_vtxToG_obj {e : D.Γ.E} (ho : e ∈ D.orient)
    (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)) :
    (D.vtxToG (D.Γ.src e)).obj ((D.𝒢.αSrc e).obj z) = (D.edgeToG e).obj z :=
  Functor.congr_obj (D.αSrc_inclusion_of_mem_orient ho) z
private lemma αSrc_vtxToG_map {e : D.Γ.E} (ho : e ∈ D.orient)
    {z₁ z₂ : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    (D.vtxToG (D.Γ.src e)).map ((D.𝒢.αSrc e).map h) =
      eqToHom (αSrc_vtxToG_obj D ho z₁) ≫ (D.edgeToG e).map h ≫
        eqToHom (αSrc_vtxToG_obj D ho z₂).symm :=
  Functor.congr_hom (D.αSrc_inclusion_of_mem_orient ho) h
private lemma α_vtxToG_obj {e : D.Γ.E} (ho : e ∉ D.orient)
    (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)) :
    (D.vtxToG (D.Γ.tgt e)).obj ((D.𝒢.α e).obj z) = (D.edgeToG e).obj z :=
  Functor.congr_obj (D.α_inclusion_of_not_mem_orient ho) z
private lemma α_vtxToG_map {e : D.Γ.E} (ho : e ∉ D.orient)
    {z₁ z₂ : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    (D.vtxToG (D.Γ.tgt e)).map ((D.𝒢.α e).map h) =
      eqToHom (α_vtxToG_obj D ho z₁) ≫ (D.edgeToG e).map h ≫
        eqToHom (α_vtxToG_obj D ho z₂).symm :=
  Functor.congr_hom (D.α_inclusion_of_not_mem_orient ho) h

private lemma desingPsi_edgeMap_r1 {e : D.Γ.E} (he : e ∈ D.T.darts)
    (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)) :
    eqToHom (D.vtxToG_obj_rootObj (D.Γ.src e) ((D.𝒢.αSrc e).obj z)).symm ≫ D.edgeHom e z ≫
      eqToHom (D.vtxToG_obj_rootObj (D.Γ.tgt e) ((D.𝒢.α e).obj z)) =
    eqToHom (congrArg (fun a : Pi1Obj D.𝒢 D.isRootedAt ↦ (D.vtxToG D.treeRep.root).obj a.obj)
      (congrArg Pi1Obj.mk (D.𝒢.rootObj_α_eq_αSrc D.isRootedAt he z).symm)) := by
  change eqToHom _ ≫ edgeHomVtx D e z ≫ eqToHom _ = eqToHom _
  have htr : edgeHomVtx D e z = eqToHom (D.vtxToG_αSrc_obj_eq_α_obj_of_mem_tree he z) :=
    D.edgeHom_tree he z _
  rw [htr, eqToHom_trans, eqToHom_trans]

/-- Canonical groupoid homomorphism `\psi : \pi_1(\mathcal{G}(\Gamma), T, r) \to G` induced by a
desingularization `D`, sending vertex subgroupoids via `D.vtxToG` and edge generators to
`D.edgeHom`. -/
noncomputable def desingPsi : Pi1Obj D.𝒢 D.isRootedAt ⥤ G :=
  Pi1.lift (fun a ↦ (D.vtxToG D.treeRep.root).obj a.obj) D.vtxToG
    (fun v x ↦ D.vtxToG_obj_rootObj v x)
    (fun e z ↦ eqToHom (D.vtxToG_obj_rootObj (D.Γ.src e) ((D.𝒢.αSrc e).obj z)).symm ≫
      D.edgeHom e z ≫ eqToHom (D.vtxToG_obj_rootObj (D.Γ.tgt e) ((D.𝒢.α e).obj z)))
    (fun e z ↦ by
      have hs := (D.vtxToG_obj_rootObj (D.Γ.src (D.Γ.rev e)) _).trans <|
        (congrArg (fun a : Pi1Obj D.𝒢 D.isRootedAt ↦ (D.vtxToG D.treeRep.root).obj a.obj)
          (D.𝒢.pi1Obj_edgeRev_src D.isRootedAt e z)).trans (D.vtxToG_obj_rootObj (D.Γ.tgt e) _).symm
      have ht := (D.vtxToG_obj_rootObj (D.Γ.src e) _).trans <|
        (congrArg (fun a : Pi1Obj D.𝒢 D.isRootedAt ↦ (D.vtxToG D.treeRep.root).obj a.obj)
          (D.𝒢.pi1Obj_edgeRev_tgt D.isRootedAt e z)).symm.trans
          (D.vtxToG_obj_rootObj (D.Γ.tgt (D.Γ.rev e)) _).symm
      change Groupoid.inv (eqToHom _ ≫ edgeHomVtx D e z ≫ eqToHom _) =
        eqToHom _ ≫ (eqToHom _ ≫ edgeHomVtx D (D.Γ.rev e) (D.𝒢.edgeRevObj e z) ≫ eqToHom _) ≫
          eqToHom _
      have hrev : edgeHomVtx D (D.Γ.rev e) (D.𝒢.edgeRevObj e z) =
          eqToHom hs ≫ Groupoid.inv (edgeHomVtx D e z) ≫ eqToHom ht := D.edgeHom_rev e z hs ht
      rw [hrev]
      simp only [groupoidInv_comp_aux, groupoidInv_eqToHom_aux, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans])
    (fun {_} he z ↦ desingPsi_edgeMap_r1 D he z)
    (fun e {z₁ z₂} h ↦ by
      change eqToHom _ ≫ (D.vtxToG (D.Γ.src e)).map ((D.𝒢.αSrc e).map h) ≫ eqToHom _ ≫
          eqToHom _ ≫ edgeHomVtx D e z₂ ≫ eqToHom _ =
        (eqToHom _ ≫ edgeHomVtx D e z₁ ≫ eqToHom _) ≫ eqToHom _ ≫
          (D.vtxToG (D.Γ.tgt e)).map ((D.𝒢.α e).map h) ≫ eqToHom _
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc ((D.vtxToG (D.Γ.src e)).map ((D.𝒢.αSrc e).map h)),
        edgeHomVtx_conj D e h, Category.assoc])

@[simp] theorem desingPsi_obj (a : Pi1Obj D.𝒢 D.isRootedAt) :
    (desingPsi D).obj a = (D.vtxToG D.treeRep.root).obj a.obj := by unfold desingPsi; rfl

/-- On vertex objects `(D.𝒢.pi1Vtx D.isRootedAt v).obj u`, `desingPsi D` agrees with
`D.vtxToG v`. -/
theorem desingPsi_obj_pi1Vtx (v : D.Γ.V) (u : D.𝒢.vertexGroupoid v) :
    (desingPsi D).obj ((D.𝒢.pi1Vtx D.isRootedAt v).obj u) = (D.vtxToG v).obj u :=
  (desingPsi_obj D _).trans (D.vtxToG_obj_rootObj v u).symm

@[simp] theorem desingPsi_map_pi1Vtx (v : D.Γ.V) {x y : D.𝒢.vertexGroupoid v} (g : x ⟶ y) :
    (desingPsi D).map ((D.𝒢.pi1Vtx D.isRootedAt v).map g) =
      eqToHom (desingPsi_obj_pi1Vtx D v x) ≫ (D.vtxToG v).map g ≫
        eqToHom (desingPsi_obj_pi1Vtx D v y).symm := by
  unfold desingPsi
  rw [Pi1.lift_map_pi1Vtx (edgeMap_r1 := fun {_} he z ↦ desingPsi_edgeMap_r1 D he z)]; rfl

@[simp] theorem desingPsi_map_pi1Edge (e : D.Γ.E) (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)) :
    (desingPsi D).map (D.𝒢.pi1Edge D.isRootedAt e z) =
      eqToHom (desingPsi_obj_pi1Vtx D (D.Γ.src e) ((D.𝒢.αSrc e).obj z)) ≫ D.edgeHom e z ≫
        eqToHom (desingPsi_obj_pi1Vtx D (D.Γ.tgt e) ((D.𝒢.α e).obj z)).symm := by
  unfold desingPsi
  rw [Pi1.lift_map_pi1Edge (edgeMap_r1 := fun {_} he z ↦ desingPsi_edgeMap_r1 D he z)]; rfl

private lemma desingPsi_map_pi1Edge_vtx (e : D.Γ.E) (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)) :
    (desingPsi D).map (D.𝒢.pi1Edge D.isRootedAt e z) =
      eqToHom (desingPsi_obj_pi1Vtx D (D.Γ.src e) ((D.𝒢.αSrc e).obj z)) ≫ edgeHomVtx D e z ≫
        eqToHom (desingPsi_obj_pi1Vtx D (D.Γ.tgt e) ((D.𝒢.α e).obj z)).symm :=
  desingPsi_map_pi1Edge D e z

/-- The canonical homomorphism `desingPsi D` is bijective on objects. -/
theorem desingPsi_obj_bijective : Function.Bijective (desingPsi D).obj :=
  ⟨fun _ _ h ↦ Pi1Obj.ext (D.vtxToG_root_obj_bijective.1 h), fun x ↦
    let ⟨u, hu⟩ := D.vtxToG_root_obj_bijective.2 x; ⟨⟨u⟩, hu⟩⟩

/-- The canonical homomorphism `desingPsi D` is a strong groupoid homomorphism. -/
theorem desingPsi_isStrong : IsStrong (desingPsi D) :=
  (isStrong_iff_obj_injective (desingPsi D)).mpr (desingPsi_obj_bijective D).1

/-- On oriented edge base objects `absEdgeObj D.𝒢 D.isRootedAt D.orientᶜ e z`, `desingPsi D`
agrees with `D.edgeToG e`. -/
theorem desingPsi_obj_absEdgeObj (e : D.Γ.E) (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)) :
    (desingPsi D).obj (absEdgeObj D.𝒢 D.isRootedAt D.orientᶜ e z) = (D.edgeToG e).obj z := by
  by_cases ho : e ∈ D.orient
  · rw [absEdgeObj_of_not_mem D.𝒢 D.isRootedAt (Set.notMem_compl_iff.mpr ho), desingPsi_obj]
    exact (D.vtxToG_obj_rootObj (D.Γ.src e) _).symm.trans (αSrc_vtxToG_obj D ho z)
  · rw [absEdgeObj_of_mem D.𝒢 D.isRootedAt (ho : e ∈ D.orientᶜ), desingPsi_obj]
    exact (D.vtxToG_obj_rootObj (D.Γ.tgt e) _).symm.trans (α_vtxToG_obj D ho z)

/-- On oriented edge morphisms `absEdgeMap D.𝒢 D.isRootedAt D.orientᶜ e h`, `desingPsi D` agrees
with `D.edgeToG e` up to `eqToHom`. -/
theorem desingPsi_map_absEdgeMap (e : D.Γ.E) {z₁ z₂ : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)}
    (h : z₁ ⟶ z₂) : (desingPsi D).map (absEdgeMap D.𝒢 D.isRootedAt D.orientᶜ e h) =
      eqToHom (desingPsi_obj_absEdgeObj D e z₁) ≫ (D.edgeToG e).map h ≫
        eqToHom (desingPsi_obj_absEdgeObj D e z₂).symm := by
  by_cases ho : e ∈ D.orient
  · rw [absEdgeMap_of_not_mem D.𝒢 D.isRootedAt (Set.notMem_compl_iff.mpr ho),
      (desingPsi D).map_comp, (desingPsi D).map_comp, desingPsi_map_pi1Vtx, eqToHom_map,
      eqToHom_map, αSrc_vtxToG_map D ho h]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  · rw [absEdgeMap_of_mem D.𝒢 D.isRootedAt (ho : e ∈ D.orientᶜ), (desingPsi D).map_comp,
      (desingPsi D).map_comp, desingPsi_map_pi1Vtx, eqToHom_map, eqToHom_map, α_vtxToG_map D ho h]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-! ## 3. Equivariant Graph Homomorphism `\Psi : X_{\mathcal{G}(\Gamma)} \to F` -/

private lemma eSec_src_momentum (e : D.Γ.E) (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)) :
    M.vertexAction.momentum (F.src (ePt D e z)) = (D.edgeToG e).obj z :=
  (M.momentumE_def _).symm.trans ((D.eSec e).proj_apply _)

private lemma desingGraphHomV_wellDef (v : D.Γ.V) {u₁ u₂ : D.𝒢.vertexGroupoid v}
    {y₁ y₂ : Pi1Obj D.𝒢 D.isRootedAt} {p₁ : (D.𝒢.pi1Vtx D.isRootedAt v).obj u₁ ⟶ y₁}
    {p₂ : (D.𝒢.pi1Vtx D.isRootedAt v).obj u₂ ⟶ y₂}
    (heq : (BSVertexCoset.mk u₁ p₁ : BSVertexCoset D.𝒢 D.isRootedAt v) = BSVertexCoset.mk u₂ p₂) :
    M.vertexAction.smul ((desingPsi D).map p₁) (vPt D v u₁)
        (((D.vSec v).proj_apply _).trans (desingPsi_obj_pi1Vtx D v u₁).symm) =
      M.vertexAction.smul ((desingPsi D).map p₂) (vPt D v u₂)
        (((D.vSec v).proj_apply _).trans (desingPsi_obj_pi1Vtx D v u₂).symm) := by
  obtain ⟨ht, g, hg⟩ := BSVertexCoset.mk_eq_iff.mp heq
  have hmap : (desingPsi D).map p₁ ≫ eqToHom (congrArg (desingPsi D).obj ht) =
      (eqToHom (desingPsi_obj_pi1Vtx D v u₁) ≫ (D.vtxToG v).map g ≫
        eqToHom (desingPsi_obj_pi1Vtx D v u₂).symm) ≫ (desingPsi D).map p₂ := by
    rw [← desingPsi_map_pi1Vtx, ← (desingPsi D).map_comp, hg, (desingPsi D).map_comp, eqToHom_map]
  have hm₁ : M.vertexAction.momentum (vPt D v u₁) =
      (desingPsi D).obj ((D.𝒢.pi1Vtx D.isRootedAt v).obj u₁) :=
    ((D.vSec v).proj_apply _).trans (desingPsi_obj_pi1Vtx D v u₁).symm
  refine (M.vertexAction.smul_congr rfl (congrArg (desingPsi D).obj ht)
    (by simp only [eqToHom_refl, Category.id_comp]; exact hmap) rfl hm₁ hm₁).trans ?_
  rw [M.vertexAction.comp_smul]
  refine smul_congr_elem M.vertexAction ((desingPsi D).map p₂) ?_ _ _
  rw [M.vertexAction.comp_smul, M.vertexAction.comp_smul, M.vertexAction.eqToHom_smul]
  exact (smul_congr_elem M.vertexAction ((D.vtxToG v).map g)
    (M.vertexAction.eqToHom_smul _ _ _) _ _).trans
    ((M.vertexAction.mem_sectionStabilizer_arrows_iff _).mp ((D.vtxIso v).toFunctor.map g).2).2.2

private noncomputable def desingGraphHomV (v : D.Γ.V) (c : BSVertexCoset D.𝒢 D.isRootedAt v) :
    F.V :=
  let hu := BSVertexCoset.exists_rep c
  M.vertexAction.smul ((desingPsi D).map (Classical.choose (Classical.choose_spec
    (Classical.choose_spec hu)))) (vPt D v (Classical.choose hu))
    (((D.vSec v).proj_apply _).trans (desingPsi_obj_pi1Vtx D v _).symm)
private lemma desingGraphHomV_mk (v : D.Γ.V) (u : D.𝒢.vertexGroupoid v)
    {y : Pi1Obj D.𝒢 D.isRootedAt} (p : (D.𝒢.pi1Vtx D.isRootedAt v).obj u ⟶ y) :
    desingGraphHomV D v (BSVertexCoset.mk u p) = M.vertexAction.smul ((desingPsi D).map p)
      (vPt D v u) (((D.vSec v).proj_apply _).trans (desingPsi_obj_pi1Vtx D v u).symm) :=
  desingGraphHomV_wellDef D v (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (BSVertexCoset.exists_rep (BSVertexCoset.mk u p))))).symm

private lemma desingGraphHomE_wellDef (e : D.Γ.E) {z₁ z₂ : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)}
    {y₁ y₂ : Pi1Obj D.𝒢 D.isRootedAt} {p₁ : absEdgeObj D.𝒢 D.isRootedAt D.orientᶜ e z₁ ⟶ y₁}
    {p₂ : absEdgeObj D.𝒢 D.isRootedAt D.orientᶜ e z₂ ⟶ y₂}
    (heq : (BSEdgeCoset.mk z₁ p₁ : BSEdgeCoset D.𝒢 D.isRootedAt D.orientᶜ e) =
      BSEdgeCoset.mk z₂ p₂) :
    M.smulE ((desingPsi D).map p₁) (ePt D e z₁)
        ((eSec_src_momentum D e z₁).trans (desingPsi_obj_absEdgeObj D e z₁).symm) =
      M.smulE ((desingPsi D).map p₂) (ePt D e z₂)
        ((eSec_src_momentum D e z₂).trans (desingPsi_obj_absEdgeObj D e z₂).symm) := by
  obtain ⟨ht, h, hh⟩ := BSEdgeCoset.mk_eq_iff.mp heq
  have hmap : (desingPsi D).map p₁ ≫ eqToHom (congrArg (desingPsi D).obj ht) =
      (eqToHom (desingPsi_obj_absEdgeObj D e z₁) ≫ (D.edgeToG e).map h ≫
        eqToHom (desingPsi_obj_absEdgeObj D e z₂).symm) ≫ (desingPsi D).map p₂ := by
    rw [← desingPsi_map_absEdgeMap, ← (desingPsi D).map_comp, hh, (desingPsi D).map_comp,
      eqToHom_map]
  have hm₁ : M.vertexAction.momentum (F.src (ePt D e z₁)) =
      (desingPsi D).obj (absEdgeObj D.𝒢 D.isRootedAt D.orientᶜ e z₁) :=
    (eSec_src_momentum D e z₁).trans (desingPsi_obj_absEdgeObj D e z₁).symm
  refine (M.smulE_congr rfl (congrArg (desingPsi D).obj ht)
    (by simp only [eqToHom_refl, Category.id_comp]; exact hmap) rfl hm₁ hm₁).trans ?_
  rw [M.comp_smulE]
  refine smulE_congr_elem M ((desingPsi D).map p₂) ?_ _ _
  rw [M.comp_smulE, M.comp_smulE, M.eqToHom_smulE]
  exact (smulE_congr_elem M ((D.edgeToG e).map h) (M.eqToHom_smulE _ _ _) _ _).trans
    ((M.mem_edgeSectionStabilizer_arrows_iff _).mp ((D.edgeIso e).toFunctor.map h).2).2.2

private noncomputable def desingGraphHomE (e : D.Γ.E)
    (c : BSEdgeCoset D.𝒢 D.isRootedAt D.orientᶜ e) : F.E :=
  let hz := BSEdgeCoset.exists_rep c
  M.smulE ((desingPsi D).map (Classical.choose (Classical.choose_spec
    (Classical.choose_spec hz)))) (ePt D e (Classical.choose hz))
    ((eSec_src_momentum D e _).trans (desingPsi_obj_absEdgeObj D e _).symm)

private lemma desingGraphHomE_mk (e : D.Γ.E) (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e))
    {y : Pi1Obj D.𝒢 D.isRootedAt} (p : absEdgeObj D.𝒢 D.isRootedAt D.orientᶜ e z ⟶ y) :
    desingGraphHomE D e (BSEdgeCoset.mk z p) = M.smulE ((desingPsi D).map p) (ePt D e z)
      ((eSec_src_momentum D e z).trans (desingPsi_obj_absEdgeObj D e z).symm) :=
  desingGraphHomE_wellDef D e (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (BSEdgeCoset.exists_rep (BSEdgeCoset.mk z p))))).symm

/-- The canonical `\psi`-equivariant graph homomorphism
`\Psi : X_{\mathcal{G}(\Gamma)} \to F` induced by a desingularization `D`. -/
noncomputable def desingGraphHom :
    (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).Hom F where
  mapV w := desingGraphHomV D w.1 w.2
  mapE f := desingGraphHomE D f.1 f.2
  map_src f := by
    obtain ⟨e, c⟩ := f; obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
    rw [bsSrc_mk]
    change F.src (desingGraphHomE D e (BSEdgeCoset.mk z p)) = desingGraphHomV D (D.Γ.src e)
      (BSVertexCoset.mk ((D.𝒢.αSrc e).obj z) (srcToAbsEdge D.𝒢 D.isRootedAt D.orientᶜ e z ≫ p))
    rw [desingGraphHomE_mk, desingGraphHomV_mk, M.src_smulE, (desingPsi D).map_comp,
      M.vertexAction.comp_smul]
    refine smul_congr_elem M.vertexAction ((desingPsi D).map p) ?_ _ _; symm
    by_cases ho : e ∈ D.orient
    · rw [srcToAbsEdge_of_not_mem D.𝒢 D.isRootedAt (Set.notMem_compl_iff.mpr ho), eqToHom_map,
        M.vertexAction.eqToHom_smul]
      have hs := D.eSec_dom_sub_src_of_mem_orient ho (D.edgeToG_obj_mem_dom e z)
      exact (ps_toFun_eq rfl _ hs (αSrc_vtxToG_obj D ho z)).trans
        (D.eSec_src_of_mem_orient ho ⟨_, D.edgeToG_obj_mem_dom e z⟩ hs).symm
    · rw [srcToAbsEdge_of_mem D.𝒢 D.isRootedAt (ho : e ∈ D.orientᶜ), (desingPsi D).map_comp,
        desingPsi_map_pi1Edge_vtx, eqToHom_map, D.eSec_src_of_not_mem_orient ho z
          (D.edgeToG_obj_mem_dom e z) (D.vtxToG_obj_mem_dom (D.Γ.src e) ((D.𝒢.αSrc e).obj z))
          ((D.vSec _).proj_apply _)]
      refine M.vertexAction.smul_congr (desingPsi_obj_pi1Vtx D (D.Γ.src e) ((D.𝒢.αSrc e).obj z))
        ((desingPsi_obj_absEdgeObj D e z).trans (α_vtxToG_obj D ho z).symm) ?_ rfl _ _
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]; rfl
  map_rev f := by
    obtain ⟨e, c⟩ := f; obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
    rw [bsRev_mk]
    change desingGraphHomE D (D.Γ.rev e) (BSEdgeCoset.mk (D.𝒢.edgeRevObj e z)
        (eqToHom (absEdgeObj_rev D.𝒢 D.isRootedAt (isOrientation_compl D.hO) e z) ≫ p)) =
      F.rev (desingGraphHomE D e (BSEdgeCoset.mk z p))
    rw [desingGraphHomE_mk, desingGraphHomE_mk, M.rev_smulE, (desingPsi D).map_comp, eqToHom_map,
      M.comp_smulE]
    have hdom_rev : (D.edgeToG e).obj z ∈ (D.eSec (D.Γ.rev e)).dom :=
      (D.eSec_dom_rev e).symm ▸ D.edgeToG_obj_mem_dom e z
    have heq_e : ePt D (D.Γ.rev e) (D.𝒢.edgeRevObj e z) = F.rev (ePt D e z) :=
      (ps_toFun_eq rfl _ hdom_rev (Functor.congr_obj (D.edgeIso_rev e) z)).trans
        (D.eSec_rev e ⟨_, D.edgeToG_obj_mem_dom e z⟩ hdom_rev).symm
    exact smulE_congr_elem M ((desingPsi D).map p) ((M.eqToHom_smulE _ _ _).trans heq_e) _ _

@[simp] theorem desingGraphHom_mapV_mk (v : D.Γ.V) (u : D.𝒢.vertexGroupoid v)
    {y : Pi1Obj D.𝒢 D.isRootedAt} (p : (D.𝒢.pi1Vtx D.isRootedAt v).obj u ⟶ y) :
    (desingGraphHom D).mapV ⟨v, BSVertexCoset.mk u p⟩ = M.vertexAction.smul ((desingPsi D).map p)
      ((D.vSec v).toFun ⟨(D.vtxToG v).obj u, D.vtxToG_obj_mem_dom v u⟩)
      (((D.vSec v).proj_apply _).trans (desingPsi_obj_pi1Vtx D v u).symm) :=
  desingGraphHomV_mk D v u p

@[simp] theorem desingGraphHom_mapE_mk (e : D.Γ.E) (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e))
    {y : Pi1Obj D.𝒢 D.isRootedAt} (p : absEdgeObj D.𝒢 D.isRootedAt D.orientᶜ e z ⟶ y) :
    (desingGraphHom D).mapE ⟨e, BSEdgeCoset.mk z p⟩ = M.smulE ((desingPsi D).map p)
      ((D.eSec e).toFun ⟨(D.edgeToG e).obj z, D.edgeToG_obj_mem_dom e z⟩)
      (((M.momentumE_def _).symm.trans ((D.eSec e).proj_apply _)).trans
        (desingPsi_obj_absEdgeObj D e z).symm) := desingGraphHomE_mk D e z p

/-- `desingGraphHom D` intertwines vertex momentum maps along `(desingPsi D).obj`. -/
theorem desingGraphHom_momentumV
    (w : (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).V) :
    M.vertexAction.momentum ((desingGraphHom D).mapV w) = (desingPsi D).obj
      ((bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.momentum w) := by
  obtain ⟨v, c⟩ := w; obtain ⟨u, y, p, rfl⟩ := BSVertexCoset.exists_rep c
  have hm := bsAction_momentum D.𝒢 D.isRootedAt (isOrientation_compl D.hO)
    ⟨v, BSVertexCoset.mk u p⟩
  rw [desingGraphHom_mapV_mk, M.vertexAction.momentum_smul, hm, BSVertexCoset.range_mk]

/-- Vertex equivariance of `desingGraphHom D` with respect to `desingPsi D`. -/
theorem desingGraphHom_equivariantV {a b : Pi1Obj D.𝒢 D.isRootedAt} (p : a ⟶ b)
    (w : (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).V)
    (hw : (bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.momentum w = a) :
    (desingGraphHom D).mapV
        ((bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.smul p w hw) =
      M.vertexAction.smul ((desingPsi D).map p) ((desingGraphHom D).mapV w)
        ((desingGraphHom_momentumV D w).trans (congrArg (desingPsi D).obj hw)) := by
  obtain ⟨v, c⟩ := w; obtain ⟨u, y, q, rfl⟩ := BSVertexCoset.exists_rep c
  have hy : y = a :=
    (BSVertexCoset.range_mk u q).symm.trans ((bsAction_momentum _ _ _ _).symm.trans hw)
  subst hy
  rw [bsAction_smul_mk, desingGraphHom_mapV_mk, (desingPsi D).map_comp, M.vertexAction.comp_smul]
  exact smul_congr_elem M.vertexAction ((desingPsi D).map p)
    (desingGraphHom_mapV_mk D v u q).symm _ _

/-- Dart equivariance of `desingGraphHom D` with respect to `desingPsi D`. -/
theorem desingGraphHom_equivariantE {a b : Pi1Obj D.𝒢 D.isRootedAt} (p : a ⟶ b)
    (f : (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).E)
    (hf : (bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.momentum
      ((bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).src f) = a) :
    (desingGraphHom D).mapE ((bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).smulE p f hf) =
      M.smulE ((desingPsi D).map p) ((desingGraphHom D).mapE f) (by
        rw [(desingGraphHom D).map_src]
        exact (desingGraphHom_momentumV D _).trans (congrArg (desingPsi D).obj hf)) := by
  obtain ⟨e, c⟩ := f; obtain ⟨z, y, q, rfl⟩ := BSEdgeCoset.exists_rep c
  have hy : y = a := (BSEdgeCoset.range_mk z q).symm.trans
    ((bsSrc_range _ _ _ _).symm.trans ((bsAction_momentum _ _ _ _).symm.trans hf))
  subst hy
  rw [bsAction_smulE_mk, desingGraphHom_mapE_mk, (desingPsi D).map_comp, M.comp_smulE]
  exact smulE_congr_elem M ((desingPsi D).map p) (desingGraphHom_mapE_mk D e z q).symm _ _

/-! ## 4. Fundamental Domain, Local Star Bijection, Structure Theorem, and Theorem A -/

/-- Fundamental-domain covering on vertices: the `G`-saturations of the vertex partial sections
`D.vSec v` (`v : D.Γ.V`) cover all vertices of `F`. -/
theorem desingularization_vertex_fundamental_domain (w : F.V) :
    ∃ v : D.Γ.V, w ∈ M.vertexAction.saturation (D.vSec v).range := by
  have hw : w ∈ (⋃ v : D.Γ.V, M.vertexAction.saturation (D.treeRep.rep.vertexRep v)) := by
    rw [D.treeRep.iUnion_vertexSaturation_eq_univ]; trivial
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hw; exact ⟨v, by rwa [D.vSec_range v]⟩

/-- Fundamental-domain covering on darts: the `G`-saturations of the edge partial sections
`D.eSec e` (`e : D.Γ.E`) cover all darts of `F`. -/
theorem desingularization_edge_fundamental_domain (f : F.E) :
    ∃ e : D.Γ.E, f ∈ M.edgeSaturation (D.eSec e).range := by
  have hf : f ∈ (⋃ e : D.Γ.E, M.edgeSaturation (D.eSec e).range) := by
    rw [D.iUnion_edgeSaturation_eq_univ]; trivial
  exact Set.mem_iUnion.mp hf

private lemma vtxIso_exists_map_eq (v : D.Γ.V) {u₁ u₂ : D.𝒢.vertexGroupoid v}
    (k : (D.vtxToG v).obj u₁ ⟶ (D.vtxToG v).obj u₂)
    (hk : M.vertexAction.smul k (vPt D v u₁) ((D.vSec v).proj_apply _) = vPt D v u₂) :
    ∃ g : u₁ ⟶ u₂, (D.vtxToG v).map g = k :=
  let ⟨g, hg⟩ := groupoidIso_exists_map_eq (D.vtxIso v) (⟨k,
    ⟨D.vtxToG_obj_mem_dom v u₁, D.vtxToG_obj_mem_dom v u₂, hk⟩⟩ :
      (D.vtxIso v).toFunctor.obj u₁ ⟶ (D.vtxIso v).toFunctor.obj u₂)
  ⟨g, congrArg Subtype.val hg⟩

private lemma edgeIso_of_smulE_eq (e : D.Γ.E) {z₁ z₂ : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)}
    {a₁ a₂ c : G} (h1 : a₁ = (D.edgeToG e).obj z₁) (h2 : a₂ = (D.edgeToG e).obj z₂)
    (m₁ : a₁ ⟶ c) (m₂ : a₂ ⟶ c)
    (hmap : M.smulE m₁ (ePt D e z₁) ((eSec_src_momentum D e z₁).trans h1.symm) =
      M.smulE m₂ (ePt D e z₂) ((eSec_src_momentum D e z₂).trans h2.symm)) :
    ∃ h : z₁ ⟶ z₂, (D.edgeToG e).map h = eqToHom h1.symm ≫ m₁ ≫ Groupoid.inv m₂ ≫ eqToHom h2 := by
  let k : (D.edgeToG e).obj z₁ ⟶ (D.edgeToG e).obj z₂ :=
    eqToHom h1.symm ≫ m₁ ≫ Groupoid.inv m₂ ≫ eqToHom h2
  have hact : M.smulE k (ePt D e z₁) (eSec_src_momentum D e z₁) = ePt D e z₂ := by
    have ha : M.smulE k (ePt D e z₁) (eSec_src_momentum D e z₁) = M.smulE (Groupoid.inv m₂)
        (M.smulE m₁ (ePt D e z₁) ((eSec_src_momentum D e z₁).trans h1.symm))
        (M.momentum_smulE _ _ _) := by
      rw [← M.comp_smulE]; refine M.smulE_congr h1.symm h2.symm ?_ rfl _ _
      simp only [k, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    exact ha.trans ((smulE_congr_elem M _ hmap _ _).trans (M.groupoidInv_smulE_smulE _ _ _))
  obtain ⟨h, hh⟩ := groupoidIso_exists_map_eq (D.edgeIso e) (⟨k,
    (M.mem_edgeSectionStabilizer_arrows_iff (D.eSec e)).mpr
      ⟨D.edgeToG_obj_mem_dom e z₁, D.edgeToG_obj_mem_dom e z₂, hact⟩⟩ :
      (D.edgeIso e).toFunctor.obj z₁ ⟶ (D.edgeIso e).toFunctor.obj z₂)
  exact ⟨h, congrArg Subtype.val hh⟩

private lemma vertex_eq_of_smul_vSec_eq {v₁ v₂ : D.Γ.V} {u₁ : D.𝒢.vertexGroupoid v₁}
    {u₂ : D.𝒢.vertexGroupoid v₂} {k : (D.vtxToG v₁).obj u₁ ⟶ (D.vtxToG v₂).obj u₂}
    (hk : M.vertexAction.smul k (vPt D v₁ u₁) ((D.vSec v₁).proj_apply _) = vPt D v₂ u₂) :
    v₁ = v₂ := by
  by_contra hne
  have h1 : M.vertexAction.momentum (vPt D v₁ u₁) = (D.vtxToG v₁).obj u₁ := (D.vSec v₁).proj_apply _
  have h2 : M.vertexAction.momentum (vPt D v₂ u₂) = (D.vtxToG v₂).obj u₂ := (D.vSec v₂).proj_apply _
  have hm₁ : vPt D v₂ u₂ ∈ M.vertexAction.saturation (D.treeRep.rep.vertexRep v₁) := by
    rw [← D.vSec_range v₁]; refine ⟨vPt D v₁ u₁, ⟨_, rfl⟩, ⟨eqToHom h1 ≫ k ≫ eqToHom h2.symm, ?_⟩⟩
    exact (M.vertexAction.smul_congr h1 h2 (by simp only [Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]) rfl _ _).trans hk
  exact Set.disjoint_left.mp (D.treeRep.pairwise_disjoint_vertexSaturation hne) hm₁
    (by rw [← D.vSec_range v₂]; exact M.vertexAction.subset_saturation _ ⟨_, rfl⟩)

private noncomputable def starDart (e : D.Γ.E) (u : D.𝒢.vertexGroupoid (D.Γ.tgt e))
    (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)) (g : (D.𝒢.α e).obj z ⟶ u) : (bsF D).E :=
  ⟨e, BSEdgeCoset.mk z (Groupoid.inv (tgtToAbsEdge D.𝒢 D.isRootedAt D.orientᶜ e z) ≫
    (D.𝒢.pi1Vtx D.isRootedAt (D.Γ.tgt e)).map g)⟩
private lemma starDart_mem_star (e : D.Γ.E) (u : D.𝒢.vertexGroupoid (D.Γ.tgt e))
    (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)) (g : (D.𝒢.α e).obj z ⟶ u) :
    starDart D e u z g ∈ star (bsF D) ⟨D.Γ.tgt e, BSVertexCoset.mk u (𝟙 _)⟩ := by
  change (bsF D).tgt (starDart D e u z g) = _
  dsimp only [starDart]; rw [bsTgt_mk, ← Category.assoc, Groupoid.comp_inv, Category.id_comp]
  exact Sigma.ext rfl (heq_of_eq (BSVertexCoset.mk_eq_iff.mpr ⟨rfl, g, by simp⟩))

private lemma exists_starDart_of_mem_star (v : D.Γ.V) (u : D.𝒢.vertexGroupoid v) {f : (bsF D).E}
    (hf : f ∈ star (bsF D) ⟨v, BSVertexCoset.mk u (𝟙 _)⟩) :
    ∃ (e : D.Γ.E), D.Γ.tgt e = v ∧ ∃ (u' : D.𝒢.vertexGroupoid (D.Γ.tgt e)), HEq u' u ∧
      ∃ (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)) (g : (D.𝒢.α e).obj z ⟶ u'),
        f = starDart D e u' z g := by
  obtain ⟨e, c⟩ := f; obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
  have htgt : (bsF D).tgt ⟨e, BSEdgeCoset.mk z p⟩ = ⟨v, BSVertexCoset.mk u (𝟙 _)⟩ := hf
  rw [bsTgt_mk] at htgt; have he : D.Γ.tgt e = v := congrArg Sigma.fst htgt; subst he
  obtain ⟨ht, g, hg⟩ := BSVertexCoset.mk_eq_iff.mp (eq_of_heq (Sigma.mk.inj htgt).2)
  refine ⟨e, rfl, u, HEq.rfl, z, g,
    Sigma.ext rfl (heq_of_eq (BSEdgeCoset.mk_eq_iff.mpr ⟨ht, 𝟙 z, ?_⟩))⟩
  have hg' : (D.𝒢.pi1Vtx D.isRootedAt (D.Γ.tgt e)).map g =
      tgtToAbsEdge D.𝒢 D.isRootedAt D.orientᶜ e z ≫ p ≫ eqToHom ht := by
    simpa [Category.assoc] using hg
  rw [absEdgeMap_id, Category.id_comp, hg', ← Category.assoc, Groupoid.inv_comp, Category.id_comp]

private lemma starDart_eq_of_alpha_comp (e : D.Γ.E) (u : D.𝒢.vertexGroupoid (D.Γ.tgt e))
    {z₁ z₂ : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e)} {g₁ : (D.𝒢.α e).obj z₁ ⟶ u}
    {g₂ : (D.𝒢.α e).obj z₂ ⟶ u} (h : z₁ ⟶ z₂) (hh : (D.𝒢.α e).map h ≫ g₂ = g₁) :
    starDart D e u z₁ g₁ = starDart D e u z₂ g₂ := by
  refine Sigma.ext rfl (heq_of_eq (BSEdgeCoset.mk_eq_iff.mpr ⟨rfl, h, ?_⟩))
  have hstep : absEdgeMap D.𝒢 D.isRootedAt D.orientᶜ e h ≫
        Groupoid.inv (tgtToAbsEdge D.𝒢 D.isRootedAt D.orientᶜ e z₂) =
      Groupoid.inv (tgtToAbsEdge D.𝒢 D.isRootedAt D.orientᶜ e z₁) ≫
        (D.𝒢.pi1Vtx D.isRootedAt (D.Γ.tgt e)).map ((D.𝒢.α e).map h) := by
    have h0 := (Groupoid.inv (tgtToAbsEdge D.𝒢 D.isRootedAt D.orientᶜ e z₁) ≫=
      tgtToAbsEdge_natural D.𝒢 D.isRootedAt D.orientᶜ e h =≫
      Groupoid.inv (tgtToAbsEdge D.𝒢 D.isRootedAt D.orientᶜ e z₂)).symm
    rw [Category.assoc, Category.assoc, Groupoid.comp_inv, Category.comp_id, ← Category.assoc,
      ← Category.assoc, Groupoid.inv_comp, Category.id_comp] at h0; exact h0
  rw [← Category.assoc, hstep, Category.assoc, ← (D.𝒢.pi1Vtx D.isRootedAt (D.Γ.tgt e)).map_comp,
    hh, eqToHom_refl, Category.comp_id]

private lemma desingGraphHom_mapE_mem_edgeSaturation (f : (bsF D).E) :
    (desingGraphHom D).mapE f ∈ M.edgeSaturation (D.eSec f.1).range := by
  obtain ⟨e, c⟩ := f; obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
  rw [desingGraphHom_mapE_mk]
  refine ⟨ePt D e z, ⟨⟨_, D.edgeToG_obj_mem_dom e z⟩, rfl⟩, ?_⟩
  rw [M.mem_edgeOrbit_iff]
  have h1 : M.vertexAction.momentum (F.src (ePt D e z)) =
      (desingPsi D).obj (absEdgeObj D.𝒢 D.isRootedAt D.orientᶜ e z) :=
    (eSec_src_momentum D e z).trans (desingPsi_obj_absEdgeObj D e z).symm
  have h2 := M.momentum_smulE ((desingPsi D).map p) (ePt D e z) h1
  refine ⟨eqToHom h1 ≫ (desingPsi D).map p ≫ eqToHom h2.symm, M.smulE_congr h1 h2 ?_ rfl rfl h1⟩
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]

private lemma desingGraphHom_starDart_of_not_mem_orient {e : D.Γ.E} (ho : e ∉ D.orient)
    (u : D.𝒢.vertexGroupoid (D.Γ.tgt e)) (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e))
    (g : (D.𝒢.α e).obj z ⟶ u) :
    (desingGraphHom D).mapE (starDart D e u z g) = M.smulE ((D.vtxToG (D.Γ.tgt e)).map g)
      (ePt D e z) ((eSec_src_momentum D e z).trans (α_vtxToG_obj D ho z).symm) := by
  dsimp only [starDart]
  rw [desingGraphHom_mapE_mk, tgtToAbsEdge_of_mem D.𝒢 D.isRootedAt (ho : e ∈ D.orientᶜ),
    groupoidInv_eqToHom_aux, (desingPsi D).map_comp, desingPsi_map_pi1Vtx, eqToHom_map]
  refine M.smulE_congr ((desingPsi_obj_absEdgeObj D e z).trans (α_vtxToG_obj D ho z).symm)
    (desingPsi_obj_pi1Vtx D (D.Γ.tgt e) u) ?_ rfl _ _
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]

private lemma desingGraphHom_starDart_of_mem_orient {e : D.Γ.E} (ho : e ∈ D.orient)
    (u : D.𝒢.vertexGroupoid (D.Γ.tgt e)) (z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e))
    (g : (D.𝒢.α e).obj z ⟶ u) :
    (desingGraphHom D).mapE (starDart D e u z g) =
      M.smulE (edgeHomVtx D e z ≫ (D.vtxToG (D.Γ.tgt e)).map g) (ePt D e z)
        ((eSec_src_momentum D e z).trans (αSrc_vtxToG_obj D ho z).symm) := by
  dsimp only [starDart]
  rw [desingGraphHom_mapE_mk, tgtToAbsEdge_of_not_mem D.𝒢 D.isRootedAt
      (Set.notMem_compl_iff.mpr ho), groupoidInv_comp_aux, groupoidInv_eqToHom_aux,
    groupoidInv_inv_aux, (desingPsi D).map_comp, (desingPsi D).map_comp, desingPsi_map_pi1Edge_vtx,
    desingPsi_map_pi1Vtx, eqToHom_map]
  refine M.smulE_congr ((desingPsi_obj_absEdgeObj D e z).trans (αSrc_vtxToG_obj D ho z).symm)
    (desingPsi_obj_pi1Vtx D (D.Γ.tgt e) u) ?_ rfl _ _
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]

private lemma desingGraphHom_injOn_star_id (v : D.Γ.V) (u : D.𝒢.vertexGroupoid v) :
    Set.InjOn (desingGraphHom D).mapE (star (bsF D) ⟨v, BSVertexCoset.mk u (𝟙 _)⟩) := by
  intro f₁ hf₁ f₂ hf₂ hmap
  have he_eq : f₁.1 = f₂.1 := by
    by_contra hne
    have h1 := desingGraphHom_mapE_mem_edgeSaturation D f₁; rw [hmap] at h1
    exact Set.disjoint_left.mp (D.pairwise_disjoint_edgeSaturation hne) h1
      (desingGraphHom_mapE_mem_edgeSaturation D f₂)
  obtain ⟨e₁, he₁, u₁, hu₁, z₁, g₁, rfl⟩ := exists_starDart_of_mem_star D v u hf₁
  obtain ⟨e₂, he₂, u₂, hu₂, z₂, g₂, rfl⟩ := exists_starDart_of_mem_star D v u hf₂
  dsimp only [starDart] at he_eq; subst he_eq he₁
  obtain rfl := (eq_of_heq hu₁).symm; obtain rfl := (eq_of_heq hu₂).symm
  have hvtx_faith : (D.vtxToG (D.Γ.tgt e₁)).Faithful :=
    ((totalMap_injective_iff_obj_injective_and_faithful _).mp
      (D.vtxToG_totalMap_injective (D.Γ.tgt e₁))).2
  by_cases ho : e₁ ∉ D.orient
  · rw [desingGraphHom_starDart_of_not_mem_orient D ho u z₁ g₁,
      desingGraphHom_starDart_of_not_mem_orient D ho u z₂ g₂] at hmap
    obtain ⟨h, hh⟩ := edgeIso_of_smulE_eq D e₁ (α_vtxToG_obj D ho z₁) (α_vtxToG_obj D ho z₂)
      ((D.vtxToG (D.Γ.tgt e₁)).map g₁) ((D.vtxToG (D.Γ.tgt e₁)).map g₂) hmap
    have hmap_eq : (D.vtxToG (D.Γ.tgt e₁)).map ((D.𝒢.α e₁).map h) =
        (D.vtxToG (D.Γ.tgt e₁)).map (g₁ ≫ Groupoid.inv g₂) := by
      rw [α_vtxToG_map D ho h, hh]
      simp only [Functor.map_comp, Groupoid.inv_eq_inv, Functor.map_inv, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact starDart_eq_of_alpha_comp D e₁ u h (by
      rw [hvtx_faith.map_injective hmap_eq, Category.assoc, Groupoid.inv_comp, Category.comp_id])
  · push Not at ho
    rw [desingGraphHom_starDart_of_mem_orient D ho u z₁ g₁,
      desingGraphHom_starDart_of_mem_orient D ho u z₂ g₂] at hmap
    obtain ⟨h, hh⟩ := edgeIso_of_smulE_eq D e₁ (αSrc_vtxToG_obj D ho z₁) (αSrc_vtxToG_obj D ho z₂)
      (edgeHomVtx D e₁ z₁ ≫ (D.vtxToG (D.Γ.tgt e₁)).map g₁)
      (edgeHomVtx D e₁ z₂ ≫ (D.vtxToG (D.Γ.tgt e₁)).map g₂) hmap
    have hsrc_eq : (D.vtxToG (D.Γ.src e₁)).map ((D.𝒢.αSrc e₁).map h) =
        edgeHomVtx D e₁ z₁ ≫ (D.vtxToG (D.Γ.tgt e₁)).map (g₁ ≫ Groupoid.inv g₂) ≫
          Groupoid.inv (edgeHomVtx D e₁ z₂) := by
      rw [αSrc_vtxToG_map D ho h, hh]
      simp only [Functor.map_comp, Groupoid.inv_eq_inv, IsIso.inv_comp, Functor.map_inv,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
        Category.comp_id]
    have hcancel : edgeHomVtx D e₁ z₁ ≫ (D.vtxToG (D.Γ.tgt e₁)).map ((D.𝒢.α e₁).map h) =
        edgeHomVtx D e₁ z₁ ≫ (D.vtxToG (D.Γ.tgt e₁)).map (g₁ ≫ Groupoid.inv g₂) := by
      rw [← edgeHomVtx_conj D e₁ h, hsrc_eq, Category.assoc, Category.assoc, Groupoid.inv_comp,
        Category.comp_id]
    have hmap_eq : (D.vtxToG (D.Γ.tgt e₁)).map ((D.𝒢.α e₁).map h) =
        (D.vtxToG (D.Γ.tgt e₁)).map (g₁ ≫ Groupoid.inv g₂) := by
      simpa only [← Category.assoc, Groupoid.inv_comp, Category.id_comp] using
        (Groupoid.inv (edgeHomVtx D e₁ z₁) ≫= hcancel)
    exact starDart_eq_of_alpha_comp D e₁ u h (by
      rw [hvtx_faith.map_injective hmap_eq, Category.assoc, Groupoid.inv_comp, Category.comp_id])

private lemma desingGraphHom_surjOn_star_id (v : D.Γ.V) (u : D.𝒢.vertexGroupoid v) :
    Set.SurjOn (desingGraphHom D).mapE (star (bsF D) ⟨v, BSVertexCoset.mk u (𝟙 _)⟩)
      (star F ((desingGraphHom D).mapV ⟨v, BSVertexCoset.mk u (𝟙 _)⟩)) := by
  intro d hd
  have hv_val : (desingGraphHom D).mapV ⟨v, BSVertexCoset.mk u (𝟙 _)⟩ = vPt D v u := by
    rw [desingGraphHom_mapV_mk, (desingPsi D).map_id, M.vertexAction.id_smul_of_eq]
  have hd_tgt : F.tgt d = vPt D v u := hd.trans hv_val
  obtain ⟨e, d₀, ⟨x, rfl⟩, k, hk⟩ := desingularization_edge_fundamental_domain D d
  have hx_mem : x.1 ∈ (M.edgeSectionStabilizer (D.eSec e)).objs := by
    rw [M.edgeSectionStabilizer_objs]; exact x.2
  let z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e) := (D.edgeIso e).invFunctor.obj ⟨x.1, hx_mem⟩
  have hz_obj : (D.edgeToG e).obj z = x.1 :=
    congrArg Subtype.val (Functor.congr_obj (D.edgeIso e).right_inv ⟨x.1, hx_mem⟩)
  have hd₀_eq : ePt D e z = (D.eSec e).toFun x := ps_toFun_eq rfl _ x.2 hz_obj
  have hm_src : M.vertexAction.momentum (F.src ((D.eSec e).toFun x)) = (D.edgeToG e).obj z :=
    ((D.eSec e).proj_apply x).trans hz_obj.symm
  have hm_tgt : M.vertexAction.momentum (F.src d) = (D.vtxToG v).obj u :=
    (M.momentum_src_eq_tgt d).trans ((congrArg M.vertexAction.momentum hd_tgt).trans
      ((D.vSec v).proj_apply _))
  let k₀ : (D.edgeToG e).obj z ⟶ (D.vtxToG v).obj u := eqToHom hm_src.symm ≫ k ≫ eqToHom hm_tgt
  have hk₀ : M.smulE k₀ (ePt D e z) (eSec_src_momentum D e z) = d := by
    refine (M.smulE_congr hm_src.symm hm_tgt.symm ?_ hd₀_eq _ rfl).trans hk
    simp only [k₀, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  by_cases ho : e ∉ D.orient
  · have hobj := α_vtxToG_obj D ho z
    have ht_dom := D.eSec_dom_sub_tgt_of_not_mem_orient ho (D.edgeToG_obj_mem_dom e z)
    have ht_eq : F.tgt (ePt D e z) = vPt D (D.Γ.tgt e) ((D.𝒢.α e).obj z) :=
      (D.eSec_tgt_of_not_mem_orient ho ⟨_, D.edgeToG_obj_mem_dom e z⟩ ht_dom).trans
        (ps_toFun_eq rfl ht_dom _ hobj.symm)
    have hsmul_v : M.vertexAction.smul (eqToHom hobj ≫ k₀)
        (vPt D (D.Γ.tgt e) ((D.𝒢.α e).obj z)) ((D.vSec (D.Γ.tgt e)).proj_apply _) = vPt D v u := by
      rw [M.vertexAction.comp_smul]
      refine (smul_congr_elem M.vertexAction k₀
        ((M.vertexAction.eqToHom_smul hobj _ _).trans ht_eq.symm) _
        ((M.momentum_src_eq_tgt _).symm.trans (eSec_src_momentum D e z))).trans ?_
      rw [← M.tgt_smulE k₀ (ePt D e z) (eSec_src_momentum D e z), hk₀, hd_tgt]
    have he_tgt : D.Γ.tgt e = v := vertex_eq_of_smul_vSec_eq D hsmul_v; subst he_tgt
    obtain ⟨g, hg⟩ := vtxIso_exists_map_eq D (D.Γ.tgt e) (eqToHom hobj ≫ k₀) hsmul_v
    refine ⟨starDart D e u z g, starDart_mem_star D e u z g, ?_⟩
    rw [desingGraphHom_starDart_of_not_mem_orient D ho u z g]
    refine (M.smulE_congr hobj rfl ?_ rfl _ _).trans hk₀
    rw [hg]; simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  · push Not at ho
    have hobj := αSrc_vtxToG_obj D ho z
    have ht_eq : M.vertexAction.smul (edgeHomVtx D e z) (F.tgt (ePt D e z))
          ((M.momentum_src_eq_tgt _).symm.trans ((eSec_src_momentum D e z).trans hobj.symm)) =
        vPt D (D.Γ.tgt e) ((D.𝒢.α e).obj z) :=
      D.eSec_tgt_of_mem_orient ho z (D.edgeToG_obj_mem_dom e z)
        (D.vtxToG_obj_mem_dom (D.Γ.tgt e) ((D.𝒢.α e).obj z)) _
    have ht_inv : F.tgt (ePt D e z) = M.vertexAction.smul (Groupoid.inv (edgeHomVtx D e z))
        (vPt D (D.Γ.tgt e) ((D.𝒢.α e).obj z)) ((D.vSec (D.Γ.tgt e)).proj_apply _) :=
      (M.vertexAction.groupoidInv_smul_smul (edgeHomVtx D e z) _ _).symm.trans
        (smul_congr_elem M.vertexAction (Groupoid.inv (edgeHomVtx D e z)) ht_eq _ _)
    let k₁ : (D.vtxToG (D.Γ.tgt e)).obj ((D.𝒢.α e).obj z) ⟶ (D.vtxToG v).obj u :=
      Groupoid.inv (edgeHomVtx D e z) ≫ eqToHom hobj ≫ k₀
    have hsmul_v : M.vertexAction.smul k₁ (vPt D (D.Γ.tgt e) ((D.𝒢.α e).obj z))
        ((D.vSec (D.Γ.tgt e)).proj_apply _) = vPt D v u := by
      dsimp only [k₁]; rw [M.vertexAction.comp_smul, M.vertexAction.comp_smul]
      refine (smul_congr_elem M.vertexAction k₀
        ((M.vertexAction.eqToHom_smul hobj _ _).trans ht_inv.symm) _
        ((M.momentum_src_eq_tgt _).symm.trans (eSec_src_momentum D e z))).trans ?_
      rw [← M.tgt_smulE k₀ (ePt D e z) (eSec_src_momentum D e z), hk₀, hd_tgt]
    have he_tgt : D.Γ.tgt e = v := vertex_eq_of_smul_vSec_eq D hsmul_v; subst he_tgt
    obtain ⟨g, hg⟩ := vtxIso_exists_map_eq D (D.Γ.tgt e) k₁ hsmul_v
    refine ⟨starDart D e u z g, starDart_mem_star D e u z g, ?_⟩
    rw [desingGraphHom_starDart_of_mem_orient D ho u z g]
    refine (M.smulE_congr hobj rfl ?_ rfl _ _).trans hk₀
    rw [hg]; dsimp only [k₁]
    rw [← Category.assoc (edgeHomVtx D e z), Groupoid.comp_inv, Category.id_comp]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Local star bijection: for every vertex `w` of the Bass-Serre forest, `(desingGraphHom D).mapE`
maps `star X w` bijectively onto `star F ((desingGraphHom D).mapV w)`. -/
theorem desingGraphHom_bijOn_star
    (w : (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).V) :
    Set.BijOn (desingGraphHom D).mapE
      (star (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)) w)
      (star F ((desingGraphHom D).mapV w)) := by
  obtain ⟨v, c⟩ := w; obtain ⟨u, y, p, rfl⟩ := BSVertexCoset.exists_rep c
  let w₁ : (bsF D).V := ⟨v, BSVertexCoset.mk u p⟩
  let w₀ : (bsF D).V := ⟨v, BSVertexCoset.mk u (𝟙 _)⟩
  have hw₀ : (bsA D).vertexAction.momentum w₀ = (D.𝒢.pi1Vtx D.isRootedAt v).obj u :=
    (bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk _ _)
  have hw_eq : w₁ = (bsA D).vertexAction.smul p w₀ hw₀ :=
    bsVertex_eq_smul_id D.𝒢 D.isRootedAt (isOrientation_compl D.hO) v u p
  change Set.BijOn (desingGraphHom D).mapE (star (bsF D) w₁) (star F ((desingGraphHom D).mapV w₁))
  refine ⟨fun f hf ↦ by
      rw [mem_star_iff] at hf ⊢
      exact (TauCeti.SerreGraph.Hom.map_tgt (bsF D) (desingGraphHom D) f).trans
        (congrArg (desingGraphHom D).mapV hf),
    ?_, ?_⟩
  · intro f₁ hf₁ f₂ hf₂ hmap
    have hm : ∀ {f}, f ∈ star (bsF D) w₁ → (bsA D).vertexAction.momentum ((bsF D).src f) = y :=
      fun hf ↦ ((bsA D).momentum_src_eq_tgt _).trans ((congrArg (bsA D).vertexAction.momentum
        hf).trans ((bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk u p)))
    have hstar : ∀ {f} (hf : f ∈ star (bsF D) w₁),
        (bsA D).smulE (Groupoid.inv p) f (hm hf) ∈ star (bsF D) w₀ := fun hf ↦ by
      rw [mem_star_iff, (bsA D).tgt_smulE]
      exact (smul_congr_elem (bsA D).vertexAction (Groupoid.inv p) (hf.trans hw_eq) _ _).trans
        ((bsA D).vertexAction.groupoidInv_smul_smul p w₀ hw₀)
    have hmap' : (desingGraphHom D).mapE ((bsA D).smulE (Groupoid.inv p) f₁ (hm hf₁)) =
        (desingGraphHom D).mapE ((bsA D).smulE (Groupoid.inv p) f₂ (hm hf₂)) := by
      rw [desingGraphHom_equivariantE D _ f₁ _, desingGraphHom_equivariantE D _ f₂ _]
      exact smulE_congr_elem M _ hmap _ _
    exact (bsA D).smulE_injective (Groupoid.inv p) (hm hf₁) (hm hf₂)
      (desingGraphHom_injOn_star_id D v u (hstar hf₁) (hstar hf₂) hmap')
  · intro d hd
    have hΨw : (desingGraphHom D).mapV w₁ = M.vertexAction.smul ((desingPsi D).map p)
        ((desingGraphHom D).mapV w₀) ((desingGraphHom_momentumV D w₀).trans
          (congrArg (desingPsi D).obj hw₀)) :=
      (congrArg (desingGraphHom D).mapV hw_eq).trans (desingGraphHom_equivariantV D p w₀ hw₀)
    have hmd : M.vertexAction.momentum (F.src d) = (desingPsi D).obj y :=
      (M.momentum_src_eq_tgt d).trans ((congrArg M.vertexAction.momentum hd).trans
        ((desingGraphHom_momentumV D w₁).trans (congrArg (desingPsi D).obj
          ((bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk u p)))))
    have hd' : M.smulE (Groupoid.inv ((desingPsi D).map p)) d hmd ∈
        star F ((desingGraphHom D).mapV w₀) := by
      rw [mem_star_iff, M.tgt_smulE]
      exact (smul_congr_elem M.vertexAction _ (hd.trans hΨw) _ _).trans
        (M.vertexAction.groupoidInv_smul_smul ((desingPsi D).map p) _ _)
    obtain ⟨f', hf', hf'_map⟩ := desingGraphHom_surjOn_star_id D v u hd'
    have hmf' : (bsA D).vertexAction.momentum ((bsF D).src f') =
        (D.𝒢.pi1Vtx D.isRootedAt v).obj u :=
      ((bsA D).momentum_src_eq_tgt f').trans
        ((congrArg (bsA D).vertexAction.momentum hf').trans hw₀)
    refine ⟨(bsA D).smulE p f' hmf', ?_, ?_⟩
    · rw [mem_star_iff, (bsA D).tgt_smulE]
      exact (smul_congr_elem (bsA D).vertexAction p hf' _ _).trans hw_eq.symm
    · rw [desingGraphHom_equivariantE D p f' hmf']
      exact (smulE_congr_elem M _ hf'_map _ _).trans
        (M.smulE_groupoidInv_smulE ((desingPsi D).map p) d hmd)

private noncomputable def desingFiberHom (y : Pi1Obj D.𝒢 D.isRootedAt) :
    ((bsA D).fiberGraph y).Hom (M.fiberGraph ((desingPsi D).obj y)) where
  mapV w := ⟨(desingGraphHom D).mapV w.1,
    (desingGraphHom_momentumV D w.1).trans (congrArg (desingPsi D).obj w.2)⟩
  mapE f := ⟨(desingGraphHom D).mapE f.1, by
    rw [(desingGraphHom D).map_src]
    exact (desingGraphHom_momentumV D _).trans (congrArg (desingPsi D).obj f.2)⟩
  map_src _ := Subtype.ext ((desingGraphHom D).map_src _)
  map_rev _ := Subtype.ext ((desingGraphHom D).map_rev _)

private lemma desingFiberHom_bijective (hF : M.IsGForest) (y : Pi1Obj D.𝒢 D.isRootedAt) :
    Function.Bijective (desingFiberHom D y).mapV ∧
      Function.Bijective (desingFiberHom D y).mapE := by
  have hstar_inj : ∀ w : ((bsA D).fiberGraph y).V,
      Set.InjOn (desingFiberHom D y).mapE (star ((bsA D).fiberGraph y) w) :=
    fun w _ hf₁ _ hf₂ hmap ↦ Subtype.ext ((desingGraphHom_bijOn_star D w.1).injOn
      (congrArg Subtype.val hf₁) (congrArg Subtype.val hf₂) (congrArg Subtype.val hmap))
  have hstar_surj : ∀ w : ((bsA D).fiberGraph y).V,
      Set.SurjOn (desingFiberHom D y).mapE (star ((bsA D).fiberGraph y) w)
        (star (M.fiberGraph ((desingPsi D).obj y)) ((desingFiberHom D y).mapV w)) := by
    intro w d hd
    obtain ⟨f, hf, hf_map⟩ := (desingGraphHom_bijOn_star D w.1).surjOn (congrArg Subtype.val hd)
    exact ⟨⟨f, ((bsA D).momentum_src_eq_tgt f).trans
      ((congrArg (bsA D).vertexAction.momentum hf).trans w.2)⟩, Subtype.ext hf, Subtype.ext hf_map⟩
  have hinj := graphHom_injective_of_local_star_injective (desingFiberHom D y)
    (bsFiber_isConnected D.𝒢 D.isRootedAt (isOrientation_compl D.hO) y)
    (hF.2 ((desingPsi D).obj y)) hstar_inj
  have hsurj := graphHom_surjective_of_local_star_surjective (desingFiberHom D y)
    (hF.2 ((desingPsi D).obj y)).connected
    (baseVtx D.𝒢 D.isRootedAt (isOrientation_compl D.hO) y) hstar_surj
  exact ⟨⟨hinj.1, hsurj.1⟩, ⟨hinj.2, hsurj.2⟩⟩

/-- When `M` is a `G`-forest, `(desingGraphHom D).mapV` is bijective. -/
theorem desingGraphHom_mapV_bijective (hF : M.IsGForest) :
    Function.Bijective (desingGraphHom D).mapV := by
  refine ⟨fun w₁ w₂ h ↦ ?_, fun v ↦ ?_⟩
  · have hy : (bsA D).vertexAction.momentum w₁ = (bsA D).vertexAction.momentum w₂ :=
      (desingPsi_obj_bijective D).1 <| (desingGraphHom_momentumV D w₁).symm.trans <|
        (congrArg M.vertexAction.momentum h).trans (desingGraphHom_momentumV D w₂)
    exact congrArg Subtype.val ((desingFiberHom_bijective D hF _).1.1 (Subtype.ext h :
      (desingFiberHom D ((bsA D).vertexAction.momentum w₁)).mapV ⟨w₁, rfl⟩ =
        (desingFiberHom D _).mapV ⟨w₂, hy.symm⟩))
  · obtain ⟨y, hy⟩ := (desingPsi_obj_bijective D).2 (M.vertexAction.momentum v)
    obtain ⟨w, hw⟩ := (desingFiberHom_bijective D hF y).1.2 ⟨v, hy.symm⟩
    exact ⟨w.1, congrArg Subtype.val hw⟩

/-- When `M` is a `G`-forest, `(desingGraphHom D).mapE` is bijective. -/
theorem desingGraphHom_mapE_bijective (hF : M.IsGForest) :
    Function.Bijective (desingGraphHom D).mapE := by
  refine ⟨fun f₁ f₂ h ↦ ?_, fun d ↦ ?_⟩
  · have hy : (bsA D).vertexAction.momentum ((bsF D).src f₁) =
        (bsA D).vertexAction.momentum ((bsF D).src f₂) :=
      (desingPsi_obj_bijective D).1 <| (desingGraphHom_momentumV D ((bsF D).src f₁)).symm.trans <|
        by rw [← (desingGraphHom D).map_src f₁, h, (desingGraphHom D).map_src f₂]
           exact desingGraphHom_momentumV D ((bsF D).src f₂)
    exact congrArg Subtype.val ((desingFiberHom_bijective D hF _).2.1 (Subtype.ext h :
      (desingFiberHom D ((bsA D).vertexAction.momentum ((bsF D).src f₁))).mapE ⟨f₁, rfl⟩ =
        (desingFiberHom D _).mapE ⟨f₂, hy.symm⟩))
  · obtain ⟨y, hy⟩ := (desingPsi_obj_bijective D).2 (M.vertexAction.momentum (F.src d))
    obtain ⟨f, hf⟩ := (desingFiberHom_bijective D hF y).2.2 ⟨d, hy.symm⟩
    exact ⟨f.1, congrArg Subtype.val hf⟩

/-- The canonical graph isomorphism `X_{\mathcal{G}(\Gamma)} \simeq F` associated to a
desingularization `D` of a `G`-forest `M`. -/
noncomputable def desingGraphIso (hF : M.IsGForest) :
    GraphIso (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)) F :=
  GraphIso.ofBijective (desingGraphHom D)
    (desingGraphHom_mapV_bijective D hF) (desingGraphHom_mapE_bijective D hF)

@[simp] theorem desingGraphIso_toHom (hF : M.IsGForest) :
    (desingGraphIso D hF).toHom = desingGraphHom D := GraphIso.ofBijective_toHom _ _ _

/-- When `M` is a `G`-forest, `desingPsi D` is surjective on each Hom set (full). -/
theorem desingPsi_map_surjective (hF : M.IsGForest) {a b : Pi1Obj D.𝒢 D.isRootedAt}
    (g : (desingPsi D).obj a ⟶ (desingPsi D).obj b) : ∃ q : a ⟶ b, (desingPsi D).map q = g := by
  let r := D.treeRep.root
  have ha : (D.𝒢.pi1Vtx D.isRootedAt r).obj a.obj = a :=
    Pi1Obj.ext (D.𝒢.rootObj_root D.isRootedAt a.obj)
  let w₀ : (bsF D).V := ⟨r, BSVertexCoset.mk a.obj (eqToHom ha)⟩
  have hw₀ : (desingGraphHom D).mapV w₀ = vPt D r a.obj := by
    rw [desingGraphHom_mapV_mk, eqToHom_map, M.vertexAction.eqToHom_smul]
  have hm₀ : M.vertexAction.momentum ((desingGraphHom D).mapV w₀) = (desingPsi D).obj a := by
    rw [hw₀, (D.vSec r).proj_apply, desingPsi_obj]
  obtain ⟨⟨v, c⟩, hw₁⟩ :=
    (desingGraphHom_mapV_bijective D hF).2 (M.vertexAction.smul g ((desingGraphHom D).mapV w₀) hm₀)
  obtain ⟨u, b', p, rfl⟩ := BSVertexCoset.exists_rep c
  have hb' : b' = b := (desingPsi_obj_bijective D).1 <| by
    have h1 := desingGraphHom_momentumV D ⟨v, BSVertexCoset.mk u p⟩
    have h2 := bsAction_momentum D.𝒢 D.isRootedAt (isOrientation_compl D.hO)
      ⟨v, BSVertexCoset.mk u p⟩
    rw [h2, BSVertexCoset.range_mk, hw₁, M.vertexAction.momentum_smul] at h1; exact h1.symm
  subst hb'; rw [desingGraphHom_mapV_mk] at hw₁
  let k : (D.vtxToG r).obj a.obj ⟶ (D.vtxToG v).obj u :=
    eqToHom (desingPsi_obj D a).symm ≫ g ≫ Groupoid.inv ((desingPsi D).map p) ≫
      eqToHom (desingPsi_obj_pi1Vtx D v u)
  have hk_smul : M.vertexAction.smul k (vPt D r a.obj) ((D.vSec r).proj_apply _) = vPt D v u := by
    dsimp only [k]
    rw [M.vertexAction.comp_smul, M.vertexAction.comp_smul, M.vertexAction.comp_smul]
    refine (M.vertexAction.eqToHom_smul _ _ _).trans ?_
    have h1 : M.vertexAction.smul g (M.vertexAction.smul (eqToHom (desingPsi_obj D a).symm)
          (vPt D r a.obj) ((D.vSec r).proj_apply _)) (M.vertexAction.momentum_smul _ _ _) =
        M.vertexAction.smul ((desingPsi D).map p) (vPt D v u)
          (((D.vSec v).proj_apply _).trans (desingPsi_obj_pi1Vtx D v u).symm) :=
      (smul_congr_elem M.vertexAction g
        ((M.vertexAction.eqToHom_smul _ _ _).trans hw₀.symm) _ hm₀).trans hw₁.symm
    exact (smul_congr_elem M.vertexAction _ h1 _ _).trans
      (M.vertexAction.groupoidInv_smul_smul ((desingPsi D).map p) _ _)
  have hv_eq : r = v := vertex_eq_of_smul_vSec_eq D hk_smul; subst hv_eq
  obtain ⟨k₀, hk₀⟩ := vtxIso_exists_map_eq D r k hk_smul
  refine ⟨eqToHom ha.symm ≫ (D.𝒢.pi1Vtx D.isRootedAt r).map k₀ ≫ p, ?_⟩
  rw [(desingPsi D).map_comp, (desingPsi D).map_comp, desingPsi_map_pi1Vtx, eqToHom_map, hk₀]
  simp only [k, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Groupoid.inv_comp, Category.comp_id]

/-- When `M` is a `G`-forest, `totalMap (desingPsi D)` is surjective. -/
theorem desingPsi_totalMap_surjective (hF : M.IsGForest) :
    Function.Surjective (totalMap (desingPsi D)) := by
  rintro ⟨x, y, g⟩
  obtain ⟨a, rfl⟩ := (desingPsi_obj_bijective D).2 x
  obtain ⟨b, rfl⟩ := (desingPsi_obj_bijective D).2 y
  obtain ⟨q, hq⟩ := desingPsi_map_surjective D hF g
  exact ⟨⟨a, b, q⟩, by simp only [totalMap_mk, hq]⟩

/-- When `M` is a `G`-forest, the kernel of `desingPsi D` is the discrete subgroupoid. -/
theorem desingPsi_ker_eq_discrete (hF : M.IsGForest) :
    Subgroupoid.ker (desingPsi D) = Subgroupoid.discrete := by
  let r := D.treeRep.root
  have hker_end : ∀ (a : Pi1Obj D.𝒢 D.isRootedAt) (p : a ⟶ a),
      (desingPsi D).map p = 𝟙 ((desingPsi D).obj a) → p = 𝟙 a := fun a p hp ↦ by
    have ha : (D.𝒢.pi1Vtx D.isRootedAt r).obj a.obj = a :=
      Pi1Obj.ext (D.𝒢.rootObj_root D.isRootedAt a.obj)
    let p' : (D.𝒢.pi1Vtx D.isRootedAt r).obj a.obj ⟶ (D.𝒢.pi1Vtx D.isRootedAt r).obj a.obj :=
      eqToHom ha ≫ p ≫ eqToHom ha.symm
    have hp' : (desingPsi D).map p' = 𝟙 _ := by
      rw [(desingPsi D).map_comp, (desingPsi D).map_comp, eqToHom_map, eqToHom_map, hp,
        Category.id_comp, eqToHom_trans, eqToHom_refl]
    let w₀ : (bsF D).V := ⟨r, BSVertexCoset.mk a.obj (𝟙 _)⟩
    have hw₀ : (bsA D).vertexAction.momentum w₀ = (D.𝒢.pi1Vtx D.isRootedAt r).obj a.obj :=
      (bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk _ _)
    have hfix : (bsA D).vertexAction.smul p' w₀ hw₀ = w₀ :=
      (desingGraphHom_mapV_bijective D hF).1 <| by
        rw [desingGraphHom_equivariantV D p' w₀ hw₀, hp', M.vertexAction.id_smul_of_eq]
    obtain ⟨k, hk⟩ :=
      (bsAction_vertex_stab_iff D.𝒢 D.isRootedAt (isOrientation_compl D.hO) r a.obj p').mp hfix
    have hk_id : (D.vtxToG r).map k = (D.vtxToG r).map (𝟙 a.obj) := by
      have h1 := congrArg (desingPsi D).map hk; rw [desingPsi_map_pi1Vtx, hp'] at h1
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id, (D.vtxToG r).map_id] using
        (eqToHom (desingPsi_obj_pi1Vtx D r a.obj).symm ≫= h1 =≫
          eqToHom (desingPsi_obj_pi1Vtx D r a.obj))
    have hk_eq : k = 𝟙 a.obj := ((totalMap_injective_iff_obj_injective_and_faithful _).mp
      (D.vtxToG_totalMap_injective r)).2.map_injective hk_id
    have hp'_id : p' = 𝟙 _ := hk.symm.trans (by rw [hk_eq, (D.𝒢.pi1Vtx D.isRootedAt r).map_id])
    simpa only [p', Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using (eqToHom ha.symm ≫= hp'_id =≫ eqToHom ha)
  refine (Subgroupoid.ker_eq_discrete_iff (desingPsi D)).mpr
    ⟨⟨fun {a b f g} hfg ↦ ?_⟩,
      Subgroupoid.ker_isTotallyDisconnected_of_obj_injective (desingPsi_obj_bijective D).1⟩
  have h1 : (desingPsi D).map (f ≫ Groupoid.inv g) = 𝟙 ((desingPsi D).obj a) := by
    rw [(desingPsi D).map_comp, Groupoid.inv_eq_inv, Functor.map_inv, hfg, IsIso.hom_inv_id]
  simpa only [Category.assoc, Groupoid.inv_comp, Category.comp_id, Category.id_comp] using
    ((hker_end a (f ≫ Groupoid.inv g) h1) =≫ g)

/-- When `M` is a `G`-forest, `totalMap (desingPsi D)` is injective. -/
theorem desingPsi_totalMap_injective (hF : M.IsGForest) :
    Function.Injective (totalMap (desingPsi D)) :=
  (desingPsi_isStrong D).totalMap_injective_iff_ker_eq_discrete.mpr
    (desingPsi_ker_eq_discrete D hF)

/-- The canonical groupoid isomorphism `\pi_1(\mathcal{G}(\Gamma), T, r) \simeq G` associated to a
desingularization `D` of a `G`-forest `M`. -/
noncomputable def desingPsiIso (hF : M.IsGForest) : GroupoidIso (Pi1Obj D.𝒢 D.isRootedAt) G :=
  GroupoidIso.ofBijective (desingPsi D) (desingPsi_obj_bijective D)
    ⟨desingPsi_totalMap_injective D hF, desingPsi_totalMap_surjective D hF⟩

@[simp] theorem desingPsiIso_toFunctor (hF : M.IsGForest) :
    (desingPsiIso D hF).toFunctor = desingPsi D := GroupoidIso.ofBijective_toFunctor _ _ _

/-- **Structure Theorem**: for any desingularization `D` of a `G`-forest `M`, the canonical
homomorphism `\psi : \pi_1(\mathcal{G}(\Gamma), T, r) \to G` is a strict groupoid isomorphism and
the canonical map `\Psi : X_{\mathcal{G}(\Gamma)} \to F` is a `\psi`-equivariant isomorphism of
Serre graphs. -/
theorem structure_theorem (hF : M.IsGForest) :
    ∃ (ψ : GroupoidIso (Pi1Obj D.𝒢 D.isRootedAt) G)
      (Ψ : GraphIso (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)) F),
      ψ.toFunctor = desingPsi D ∧ Ψ.toHom = desingGraphHom D ∧
      (∀ w : (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).V,
        M.vertexAction.momentum (Ψ.toHom.mapV w) = ψ.toFunctor.obj
          ((bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.momentum w)) ∧
      (∀ {a b : Pi1Obj D.𝒢 D.isRootedAt} (p : a ⟶ b)
          (w : (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).V)
          (hw : (bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.momentum w = a)
          (hw' : M.vertexAction.momentum (Ψ.toHom.mapV w) = ψ.toFunctor.obj a),
        Ψ.toHom.mapV
            ((bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.smul p w hw) =
          M.vertexAction.smul (ψ.toFunctor.map p) (Ψ.toHom.mapV w) hw') ∧
      (∀ {a b : Pi1Obj D.𝒢 D.isRootedAt} (p : a ⟶ b)
          (f : (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).E)
          (hf : (bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.momentum
            ((bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).src f) = a)
          (hf' : M.vertexAction.momentum (F.src (Ψ.toHom.mapE f)) = ψ.toFunctor.obj a),
        Ψ.toHom.mapE ((bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).smulE p f hf) =
          M.smulE (ψ.toFunctor.map p) (Ψ.toHom.mapE f) hf') :=
  ⟨desingPsiIso D hF, desingGraphIso D hF, desingPsiIso_toFunctor D hF, desingGraphIso_toHom D hF,
    desingGraphHom_momentumV D, fun p w hw _ ↦ desingGraphHom_equivariantV D p w hw,
    fun p f hf _ ↦ desingGraphHom_equivariantE D p f hf⟩

end WithDesing

section TheoremA

variable {G : Type u} [Groupoid.{v} G] {F : TauCeti.SerreGraph.{w, x}}

/-- **Theorem A**: every groupoid `G` acting without inversion of edges on a forest `F` with
countable vertex fibers is isomorphic to the fundamental groupoid of the graph of groupoids of a
desingularization `D`, compatibly with an equivariant graph isomorphism between the Bass-Serre
forest of `D` and `F`. -/
theorem theorem_A (M : GroupoidGraphAction G F) (hF : M.IsGForest)
    [∀ x : G, Countable {v : F.V // M.vertexAction.momentum v = x}] :
    ∃ (D : Desingularization.{u, v, w, x, 0, 0} M) (ψ : GroupoidIso (Pi1Obj D.𝒢 D.isRootedAt) G)
      (Ψ : GraphIso (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)) F),
      (∀ w : (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).V,
        M.vertexAction.momentum (Ψ.toHom.mapV w) = ψ.toFunctor.obj
          ((bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.momentum w)) ∧
      (∀ {a b : Pi1Obj D.𝒢 D.isRootedAt} (p : a ⟶ b)
          (w : (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).V)
          (hw : (bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.momentum w = a)
          (hw' : M.vertexAction.momentum (Ψ.toHom.mapV w) = ψ.toFunctor.obj a),
        Ψ.toHom.mapV
            ((bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.smul p w hw) =
          M.vertexAction.smul (ψ.toFunctor.map p) (Ψ.toHom.mapV w) hw') ∧
      (∀ {a b : Pi1Obj D.𝒢 D.isRootedAt} (p : a ⟶ b)
          (f : (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).E)
          (hf : (bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.momentum
            ((bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).src f) = a)
          (hf' : M.vertexAction.momentum (F.src (Ψ.toHom.mapE f)) = ψ.toFunctor.obj a),
        Ψ.toHom.mapE ((bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).smulE p f hf) =
          M.smulE (ψ.toFunctor.map p) (Ψ.toHom.mapE f) hf') := by
  obtain ⟨D⟩ := exists_desingularization M hF
  obtain ⟨ψ, Ψ, -, -, hmom, hV, hE⟩ := structure_theorem D hF; exact ⟨D, ψ, Ψ, hmom, hV, hE⟩

/-- **Wide specialization of Theorem A**: when `G` is connected, the desingularization `D` in
Theorem A can additionally be chosen wide (`D.𝒢.IsWide`). -/
theorem theorem_A_wide (M : GroupoidGraphAction G F) (hF : M.IsGForest)
    [∀ x : G, Countable {v : F.V // M.vertexAction.momentum v = x}]
    (hconn : ∀ x y : G, Nonempty (x ⟶ y)) :
    ∃ D : Desingularization.{u, v, w, x, 0, 0} M, D.𝒢.IsWide ∧
      ∃ (ψ : GroupoidIso (Pi1Obj D.𝒢 D.isRootedAt) G)
        (Ψ : GraphIso (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)) F),
        (∀ w : (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).V,
          M.vertexAction.momentum (Ψ.toHom.mapV w) = ψ.toFunctor.obj
            ((bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.momentum w)) ∧
        (∀ {a b : Pi1Obj D.𝒢 D.isRootedAt} (p : a ⟶ b)
            (w : (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).V)
            (hw : (bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.momentum w =
              a)
            (hw' : M.vertexAction.momentum (Ψ.toHom.mapV w) = ψ.toFunctor.obj a),
          Ψ.toHom.mapV
              ((bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.smul p w hw) =
            M.vertexAction.smul (ψ.toFunctor.map p) (Ψ.toHom.mapV w) hw') ∧
        (∀ {a b : Pi1Obj D.𝒢 D.isRootedAt} (p : a ⟶ b)
            (f : (bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).E)
            (hf : (bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).vertexAction.momentum
              ((bassSerreForest D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).src f) = a)
            (hf' : M.vertexAction.momentum (F.src (Ψ.toHom.mapE f)) = ψ.toFunctor.obj a),
          Ψ.toHom.mapE ((bsAction D.𝒢 D.isRootedAt (isOrientation_compl D.hO)).smulE p f hf) =
            M.smulE (ψ.toFunctor.map p) (Ψ.toHom.mapE f) hf') := by
  obtain ⟨D, hW⟩ := exists_wide_desingularization M hF hconn
  obtain ⟨ψ, Ψ, -, -, hmom, hV, hE⟩ := structure_theorem D hF; exact ⟨D, hW, ψ, Ψ, hmom, hV, hE⟩

end TheoremA

end Papers.arxiv_2107_09576

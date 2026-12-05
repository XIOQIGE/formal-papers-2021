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

public import Papers.arxiv_2107_09576.BassSerreForest

/-!
# Connectedness, Acyclicity, and Tree Structure of Bass-Serre Fibers

Formalization of Remark `\label{rem:bsforest}` and Proposition `\label{prop:tree}` in Section 6.2
of dal Verme and Weigel, *Bass-Serre theory for groupoids* (`arXiv:2107.09576v2`), for an
arbitrary rooted graph of groupoids `(\mathcal{G}(\Gamma), T, r)` and orientation `\Gamma_+^1`:

* **Disjointness of fibers (`\label{rem:bsforest}`)**: `bsFiber_disjoint_no_edge`.
* **Connectedness of fibers**: `baseVtx`, `bsFiber_isConnected` (proved directly via spanning-tree
  connectivity and `Pi1.hom_ind`, avoiding the faulty isotropy-group reduction in the source proof).
* **Acyclicity and tree structure (`\label{prop:tree}`)**: `bassSerreForest_isAcyclic`,
  `bsFiber_isAcyclic`, `bsFiber_isTree`, `bsAction_isGForest`, and `bassSerreForest_isForest`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

universe u v w w' x x'

namespace Papers.arxiv_2107_09576

open scoped Papers.arxiv_2107_09576

open CategoryTheory TauCeti

section BassSerreTree

variable {Γ : TauCeti.SerreGraph.{u, v}} (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)
variable {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r)
variable {orient : Set Γ.E} (hO : Γ.IsOrientation orient)

/-! ## 1. Remark `\label{rem:bsforest}`: Disjointness of Fibers -/

/-- No dart of `bassSerreForest 𝒢 hR hO` connects two vertices lying in distinct momentum fibers of
`Pi1Obj 𝒢 hR`. -/
theorem bsFiber_disjoint_no_edge {w₁ w₂ : (bassSerreForest 𝒢 hR hO).V}
    (hne : (bsAction 𝒢 hR hO).vertexAction.momentum w₁ ≠
      (bsAction 𝒢 hR hO).vertexAction.momentum w₂) :
    ¬ ∃ f : (bassSerreForest 𝒢 hR hO).E,
      (bassSerreForest 𝒢 hR hO).src f = w₁ ∧ (bassSerreForest 𝒢 hR hO).tgt f = w₂ := by
  rintro ⟨f, rfl, rfl⟩
  exact hne ((bsAction 𝒢 hR hO).momentum_src_eq_tgt f)

/-! ## 2. Connectedness of Bass-Serre Fibers -/

/-- Canonical base vertex `⟨r, BSVertexCoset.mk y.obj (eqToHom _)⟩` in the fiber graph over
`y : Pi1Obj 𝒢 hR`. -/
noncomputable def baseVtx (y : Pi1Obj 𝒢 hR) : ((bsAction 𝒢 hR hO).fiberGraph y).V :=
  ⟨⟨r, BSVertexCoset.mk y.obj (eqToHom (Pi1Obj.ext (𝒢.rootObj_root hR y.obj)))⟩,
    (bsAction_momentum 𝒢 hR hO _).trans (BSVertexCoset.range_mk _ _)⟩

/-- Underlying vertex of `baseVtx 𝒢 hR hO y` in the ambient Bass-Serre forest. -/
@[simp] theorem baseVtx_val (y : Pi1Obj 𝒢 hR) :
    (baseVtx 𝒢 hR hO y).1 =
      ⟨r, BSVertexCoset.mk y.obj (eqToHom (Pi1Obj.ext (𝒢.rootObj_root hR y.obj)))⟩ := by
  unfold baseVtx; rfl

private lemma bsVertexCoset_mk_eqToHom (v : Γ.V) (u : 𝒢.vertexGroupoid v) {y : Pi1Obj 𝒢 hR}
    (h : (𝒢.pi1Vtx hR v).obj u = y) :
    (BSVertexCoset.mk u (eqToHom h) : BSVertexCoset 𝒢 hR v) = BSVertexCoset.mk u (𝟙 _) :=
  BSVertexCoset.mk_eq_iff.mpr ⟨h.symm, 𝟙 u, by simp⟩

private lemma baseVtx_val_eq_id (y : Pi1Obj 𝒢 hR) :
    (baseVtx 𝒢 hR hO y).1 =
      (⟨r, BSVertexCoset.mk y.obj (𝟙 _)⟩ : (bassSerreForest 𝒢 hR hO).V) := by
  rw [baseVtx_val]
  exact Sigma.ext rfl (heq_of_eq (bsVertexCoset_mk_eqToHom 𝒢 hR r y.obj _))

private lemma exists_path_tree_dart {e : Γ.E} (he : e ∈ T.darts)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    Nonempty ((bassSerreForest 𝒢 hR hO).Path
      ⟨Γ.src e, BSVertexCoset.mk ((𝒢.αSrc e).obj z) (𝟙 _)⟩
      ⟨Γ.tgt e, BSVertexCoset.mk ((𝒢.α e).obj z) (𝟙 _)⟩) := by
  let f : (bassSerreForest 𝒢 hR hO).E := ⟨e, BSEdgeCoset.mk z (𝟙 _)⟩
  have hsrc : (bassSerreForest 𝒢 hR hO).src f =
      ⟨Γ.src e, BSVertexCoset.mk ((𝒢.αSrc e).obj z) (𝟙 _)⟩ := by
    rw [bsSrc_id_of_mem_tree 𝒢 hR hO he z]
    exact Sigma.ext rfl (heq_of_eq (bsVertexCoset_mk_eqToHom 𝒢 hR (Γ.src e) ((𝒢.αSrc e).obj z) _))
  have htgt : (bassSerreForest 𝒢 hR hO).tgt f =
      ⟨Γ.tgt e, BSVertexCoset.mk ((𝒢.α e).obj z) (𝟙 _)⟩ := by
    rw [bsTgt_id_of_mem_tree 𝒢 hR hO he z]
    exact Sigma.ext rfl (heq_of_eq (bsVertexCoset_mk_eqToHom 𝒢 hR (Γ.tgt e) ((𝒢.α e).obj z) _))
  exact ⟨Quiver.Hom.toPath ⟨f, hsrc, htgt⟩⟩

private lemma exists_path_tree_step {a b : Γ.V}
    (d : @Quiver.Hom (Γ.restrict T.darts T.rev_mem).V
      (Γ.restrict T.darts T.rev_mem).toQuiver a b)
    (u : 𝒢.vertexGroupoid a)
    (hu : u ∈ ((𝒢.restrictSpanningTree T).toGraphOfPartialIsos.dartIso d).dom) :
    Nonempty ((bassSerreForest 𝒢 hR hO).Path
      ⟨a, BSVertexCoset.mk u (𝟙 _)⟩
      ⟨b, BSVertexCoset.mk
        (((𝒢.restrictSpanningTree T).toGraphOfPartialIsos.dartIso d).toEquiv ⟨u, hu⟩).1 (𝟙 _)⟩) :=
  by
  let ΓT := Γ.restrict T.darts T.rev_mem
  let 𝒢T := 𝒢.restrictSpanningTree T
  rcases d with ⟨⟨e, he⟩, hs, ht⟩
  have hs' : Γ.src e = a := hs
  have ht' : Γ.tgt e = b := ht
  subst hs' ht'
  have hdart : 𝒢T.toGraphOfPartialIsos.dartIso
        (⟨⟨e, he⟩, rfl, rfl⟩ : @Quiver.Hom ΓT.V ΓT.toQuiver (Γ.src e) (Γ.tgt e)) =
      𝒢T.toGraphOfPartialIsos.edgeIso ⟨e, he⟩ :=
    𝒢T.toGraphOfPartialIsos.dartIso_mk_rfl ⟨e, he⟩
  have hu' : u ∈ (𝒢T.toGraphOfPartialIsos.edgeIso ⟨e, he⟩).dom := hdart ▸ hu
  have hu'' : u ∈ (𝒢T.toGraphOfPartialIsos.edgeIso ⟨e, he⟩).dom := hu'
  obtain ⟨zT, hzT⟩ := hu''
  have hlift := TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge ΓT
    (fun d ↦ Γ.toGeomEdge d.1) (fun d ↦ Γ.toGeomEdge_rev d.1) ⟨e, he⟩
  let z : 𝒢.edgeGroupoid (Γ.toGeomEdge e) := Equiv.cast (congrArg 𝒢.edgeGroupoid hlift) zT
  have hα : (𝒢T.α ⟨e, he⟩).obj zT = (𝒢.α e).obj z := rfl
  have hαSrc : (𝒢T.αSrc ⟨e, he⟩).obj zT = (𝒢.αSrc e).obj z := by
    have hlift_rev := TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge ΓT
      (fun d ↦ Γ.toGeomEdge d.1) (fun d ↦ Γ.toGeomEdge_rev d.1) (ΓT.rev ⟨e, he⟩)
    have hcast : Equiv.cast (congrArg 𝒢.edgeGroupoid hlift_rev)
          (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev ⟨e, he⟩).symm) zT) =
        Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm) z := by
      have h1 : HEq (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev ⟨e, he⟩).symm) zT)
          zT := cast_heq _ _
      have h2 : HEq (Equiv.cast (congrArg 𝒢.edgeGroupoid hlift_rev)
          (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev ⟨e, he⟩).symm) zT))
          (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev ⟨e, he⟩).symm) zT) :=
        cast_heq _ _
      have h3 : HEq z zT := cast_heq _ _
      have h4 : HEq (Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm) z) z :=
        cast_heq _ _
      exact eq_of_heq ((h2.trans h1).trans (h4.trans h3).symm)
    change Equiv.cast (congrArg 𝒢.vertexGroupoid (Γ.tgt_rev e))
        ((𝒢.α (Γ.rev e)).obj (Equiv.cast (congrArg 𝒢.edgeGroupoid hlift_rev)
          (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev ⟨e, he⟩).symm) zT))) =
      Equiv.cast (congrArg 𝒢.vertexGroupoid (Γ.tgt_rev e))
        ((𝒢.α (Γ.rev e)).obj (Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm) z))
    rw [hcast]
  have hu_eq : (𝒢.αSrc e).obj z = u := hαSrc.symm.trans hzT
  have himg : ((𝒢T.toGraphOfPartialIsos.dartIso
        (⟨⟨e, he⟩, rfl, rfl⟩ : @Quiver.Hom ΓT.V ΓT.toQuiver (Γ.src e) (Γ.tgt e))).toEquiv
          ⟨u, hu⟩).1 =
      (𝒢.α e).obj z := by
    refine (PartialIso.toEquiv_congr hdart hu).trans ?_
    let eSrc := Equiv.ofInjective (𝒢T.αSrc ⟨e, he⟩).obj (𝒢T.αSrc_obj_injective ⟨e, he⟩)
    let eTgt := Equiv.ofInjective (𝒢T.α ⟨e, he⟩).obj (𝒢T.α_obj_injective ⟨e, he⟩)
    have hsymm : eSrc.symm ⟨u, hu'⟩ = zT := eSrc.symm_apply_eq.mpr (Subtype.ext hzT.symm)
    change (eTgt (eSrc.symm ⟨u, hu'⟩)).1 = (𝒢.α e).obj z
    rw [hsymm]
    exact hα
  rw [himg, ← hu_eq]
  exact exists_path_tree_dart 𝒢 hR hO he z

private lemma exists_path_treePath {a : Γ.V} :
    ∀ {b : Γ.V} (p : (Γ.restrict T.darts T.rev_mem).Path a b) (u : 𝒢.vertexGroupoid a)
      (hu : u ∈ ((𝒢.restrictSpanningTree T).toGraphOfPartialIsos.pathIso p).dom),
      Nonempty ((bassSerreForest 𝒢 hR hO).Path
        ⟨a, BSVertexCoset.mk u (𝟙 _)⟩
        ⟨b, BSVertexCoset.mk
          (((𝒢.restrictSpanningTree T).toGraphOfPartialIsos.pathIso p).toEquiv ⟨u, hu⟩).1 (𝟙 _)⟩)
  | _, .nil, u, _ => ⟨Quiver.Path.nil⟩
  | _, .cons p d, u, hu => by
      let P := (𝒢.restrictSpanningTree T).toGraphOfPartialIsos
      have hcons : P.pathIso (p.cons d) = (P.pathIso p).trans (P.dartIso d) :=
        GraphOfPartialIsos.pathIso_cons P p d
      have hu_trans : u ∈ ((P.pathIso p).trans (P.dartIso d)).dom := hcons ▸ hu
      obtain ⟨hu₁, hu₂⟩ := hu_trans
      let u_mid := ((P.pathIso p).toEquiv ⟨u, hu₁⟩).1
      obtain ⟨q₁⟩ := exists_path_treePath p u hu₁
      obtain ⟨q₂⟩ := exists_path_tree_step 𝒢 hR hO d u_mid hu₂
      have hend : ((P.pathIso (p.cons d)).toEquiv ⟨u, hu⟩).1 =
          ((P.dartIso d).toEquiv ⟨u_mid, hu₂⟩).1 :=
        (PartialIso.toEquiv_congr hcons hu).trans (PartialIso.trans_toEquiv_apply_val _ _ _)
      rw [hend]
      exact ⟨q₁.comp q₂⟩

/-- Step A (spanning-tree connectivity): every identity vertex coset `⟨v, BSVertexCoset.mk u (𝟙 _)⟩`
is connected in `bassSerreForest 𝒢 hR hO` to the base vertex of `(𝒢.pi1Vtx hR v).obj u`. -/
private lemma exists_path_id_to_baseVtx (v : Γ.V) (u : 𝒢.vertexGroupoid v) :
    Nonempty ((bassSerreForest 𝒢 hR hO).Path
      ⟨v, BSVertexCoset.mk u (𝟙 _)⟩
      (baseVtx 𝒢 hR hO ((𝒢.pi1Vtx hR v).obj u)).1) := by
  obtain ⟨p, _, hu, hroot⟩ := 𝒢.exists_treePath_to_rootObj hR v u
  obtain ⟨q⟩ := exists_path_treePath 𝒢 hR hO p u hu
  rw [hroot] at q
  rw [baseVtx_val_eq_id]
  exact ⟨q⟩

/-- Step B (action by generators preserves reachability from `baseVtx`): for every morphism
`p : y₁ ⟶ y₂` in `Pi1Obj 𝒢 hR`, the `p`-translate of `baseVtx y₁` is connected in
`bassSerreForest 𝒢 hR hO` to `baseVtx y₂`. -/
private lemma exists_path_smul_baseVtx {y₁ y₂ : Pi1Obj 𝒢 hR} (p : y₁ ⟶ y₂) :
    Nonempty ((bassSerreForest 𝒢 hR hO).Path
      ((bsAction 𝒢 hR hO).vertexAction.smul p (baseVtx 𝒢 hR hO y₁).1 (baseVtx 𝒢 hR hO y₁).2)
      (baseVtx 𝒢 hR hO y₂).1) := by
  let M := bsAction 𝒢 hR hO
  let X := bassSerreForest 𝒢 hR hO
  refine Pi1.hom_ind
    (motive := fun {a b} q ↦
      Nonempty (X.Path
        (M.vertexAction.smul q (baseVtx 𝒢 hR hO a).1 (baseVtx 𝒢 hR hO a).2)
        (baseVtx 𝒢 hR hO b).1))
    ?_ ?_ ?_ ?_ ?_ p
  · intro a
    rw [M.vertexAction.id_smul_of_eq]
    exact ⟨Quiver.Path.nil⟩
  · intro v x₁ x₂ g
    obtain ⟨q₁⟩ := exists_path_id_to_baseVtx 𝒢 hR hO v x₁
    obtain ⟨q₂⟩ := exists_path_id_to_baseVtx 𝒢 hR hO v x₂
    have hsmul : M.vertexAction.smul ((𝒢.pi1Vtx hR v).map g)
          (⟨v, BSVertexCoset.mk x₁ (𝟙 _)⟩ : X.V)
          ((bsAction_momentum 𝒢 hR hO _).trans (BSVertexCoset.range_mk _ _)) =
        ⟨v, BSVertexCoset.mk x₂ (𝟙 _)⟩ :=
      (bsAction_smul_id_eq_id_iff 𝒢 hR hO v x₁ x₂ ((𝒢.pi1Vtx hR v).map g)).mpr ⟨g, rfl⟩
    let q₁' := M.smulPath ((𝒢.pi1Vtx hR v).map g) (baseVtx 𝒢 hR hO _).2 q₁.reverse
    have hend : M.vertexAction.smul ((𝒢.pi1Vtx hR v).map g)
          (⟨v, BSVertexCoset.mk x₁ (𝟙 _)⟩ : X.V)
          ((M.momentum_eq_of_path q₁.reverse).symm.trans (baseVtx 𝒢 hR hO _).2) =
        ⟨v, BSVertexCoset.mk x₂ (𝟙 _)⟩ := hsmul
    exact ⟨(q₁'.cast rfl hend).comp q₂⟩
  · intro e z
    let u₁ := (𝒢.αSrc e).obj z
    let u₂ := (𝒢.α e).obj z
    let pe := 𝒢.pi1Edge hR e z
    obtain ⟨q₁⟩ := exists_path_id_to_baseVtx 𝒢 hR hO (Γ.src e) u₁
    obtain ⟨q₂⟩ := exists_path_id_to_baseVtx 𝒢 hR hO (Γ.tgt e) u₂
    let q₁' := M.smulPath pe (baseVtx 𝒢 hR hO _).2 q₁.reverse
    have hmid : M.vertexAction.smul pe (⟨Γ.src e, BSVertexCoset.mk u₁ (𝟙 _)⟩ : X.V)
          ((M.momentum_eq_of_path q₁.reverse).symm.trans (baseVtx 𝒢 hR hO _).2) =
        ⟨Γ.src e, BSVertexCoset.mk u₁ pe⟩ := by
      rw [bsAction_smul_mk, Category.id_comp]
    let f : X.E := ⟨e, BSEdgeCoset.mk z (Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e z))⟩
    have hf_src : X.src f = ⟨Γ.src e, BSVertexCoset.mk u₁ pe⟩ := by
      dsimp only [f]
      rw [bsSrc_mk, srcToAbsEdge_comp_inv_tgtToAbsEdge]
    have hf_tgt : X.tgt f = ⟨Γ.tgt e, BSVertexCoset.mk u₂ (𝟙 _)⟩ := by
      dsimp only [f]
      rw [bsTgt_mk, Groupoid.comp_inv]
    let d : @Quiver.Hom X.V X.toQuiver (⟨Γ.src e, BSVertexCoset.mk u₁ pe⟩ : X.V)
        ⟨Γ.tgt e, BSVertexCoset.mk u₂ (𝟙 _)⟩ := ⟨f, hf_src, hf_tgt⟩
    exact ⟨((q₁'.cast rfl hmid).cons d).comp q₂⟩
  · intro a b c f g ⟨qf⟩ ⟨qg⟩
    let qf' := M.smulPath g (M.vertexAction.momentum_smul f (baseVtx 𝒢 hR hO a).1
      (baseVtx 𝒢 hR hO a).2) qf
    have hstart : M.vertexAction.smul g
          (M.vertexAction.smul f (baseVtx 𝒢 hR hO a).1 (baseVtx 𝒢 hR hO a).2)
          (M.vertexAction.momentum_smul f (baseVtx 𝒢 hR hO a).1 (baseVtx 𝒢 hR hO a).2) =
        M.vertexAction.smul (f ≫ g) (baseVtx 𝒢 hR hO a).1 (baseVtx 𝒢 hR hO a).2 :=
      (M.vertexAction.comp_smul f g (baseVtx 𝒢 hR hO a).1 (baseVtx 𝒢 hR hO a).2).symm
    exact ⟨(qf'.cast hstart rfl).comp qg⟩
  · intro a b f ⟨qf⟩
    let qf' := M.smulPath (Groupoid.inv f) (baseVtx 𝒢 hR hO b).2 qf.reverse
    have hend : M.vertexAction.smul (Groupoid.inv f)
          (M.vertexAction.smul f (baseVtx 𝒢 hR hO a).1 (baseVtx 𝒢 hR hO a).2)
          ((M.momentum_eq_of_path qf.reverse).symm.trans (baseVtx 𝒢 hR hO b).2) =
        (baseVtx 𝒢 hR hO a).1 :=
      M.vertexAction.groupoidInv_smul_smul f (baseVtx 𝒢 hR hO a).1 (baseVtx 𝒢 hR hO a).2
    exact ⟨qf'.cast rfl hend⟩

/-- Connectedness of every fiber `(bsAction 𝒢 hR hO).fiberGraph y` of the Bass-Serre forest. -/
theorem bsFiber_isConnected (y : Pi1Obj 𝒢 hR) :
    ((bsAction 𝒢 hR hO).fiberGraph y).Connected := by
  let M := bsAction 𝒢 hR hO
  let X := bassSerreForest 𝒢 hR hO
  refine (TauCeti.SerreGraph.connected_iff _).mpr
    ⟨⟨baseVtx 𝒢 hR hO y⟩,
      TauCeti.SerreGraph.preconnected_of_forall_nonempty_path _ (baseVtx 𝒢 hR hO y) fun w ↦ ?_⟩
  rcases w with ⟨⟨v, c⟩, hw⟩
  obtain ⟨u, y', p, rfl⟩ := BSVertexCoset.exists_rep c
  have hy' : y' = y := (BSVertexCoset.range_mk u p).symm.trans
    ((bsAction_momentum 𝒢 hR hO _).symm.trans hw)
  subst hy'
  obtain ⟨q₁⟩ := exists_path_id_to_baseVtx 𝒢 hR hO v u
  let q₁' := M.smulPath p
    ((bsAction_momentum 𝒢 hR hO _).trans (BSVertexCoset.range_mk _ _)) q₁
  have hstart : M.vertexAction.smul p (⟨v, BSVertexCoset.mk u (𝟙 _)⟩ : X.V)
        ((bsAction_momentum 𝒢 hR hO _).trans (BSVertexCoset.range_mk _ _)) =
      ⟨v, BSVertexCoset.mk u p⟩ := by
    rw [bsAction_smul_mk, Category.id_comp]
  obtain ⟨q₂⟩ := exists_path_smul_baseVtx 𝒢 hR hO p
  let q_amb : X.Path (baseVtx 𝒢 hR hO y').1 (⟨v, BSVertexCoset.mk u p⟩ : X.V) :=
    ((q₁'.cast hstart rfl).comp q₂).reverse
  obtain ⟨q_fib, _⟩ := M.exists_fiberGraph_path
    (a := baseVtx 𝒢 hR hO y') (b := ⟨⟨v, BSVertexCoset.mk u p⟩, hw⟩) q_amb
  exact ⟨q_fib⟩

/-! ## 3. Acyclicity of `bassSerreForest` and Its Fibers -/

/-- Cons-inductive paths in a Serre graph, used to align Serre-graph paths with cons-inductive
`GogWord`s. -/
private inductive LeftPath (G : TauCeti.SerreGraph.{u, v}) : G.V → G.V → Type (max u v)
  | nil (a : G.V) : LeftPath G a a
  | cons {a b c : G.V} (d : Quiver.Hom a b) (rest : LeftPath G b c) : LeftPath G a c

private def LeftPath.IsReduced {G : TauCeti.SerreGraph.{u, v}} :
    ∀ {a b : G.V}, LeftPath G a b → Prop
  | _, _, .nil _ => True
  | _, _, .cons _ (.nil _) => True
  | _, _, .cons d₁ (.cons d₂ rest) => d₂.1 ≠ G.rev d₁.1 ∧ LeftPath.IsReduced (.cons d₂ rest)

private def LeftPath.firstDart? {G : TauCeti.SerreGraph.{u, v}} :
    ∀ {a b : G.V}, LeftPath G a b → Option G.E
  | _, _, .nil _ => none
  | _, _, .cons d _ => some d.1

private def Path.lastDart? {G : TauCeti.SerreGraph.{u, v}} {a : G.V} :
    ∀ {b : G.V}, G.Path a b → Option G.E
  | _, .nil => none
  | _, .cons _ d => some d.1

private def toLeftPathAux {G : TauCeti.SerreGraph.{u, v}} {a : G.V} :
    ∀ {b c : G.V}, G.Path a b → LeftPath G b c → LeftPath G a c
  | _, _, .nil, acc => acc
  | _, _, .cons p e, acc => toLeftPathAux p (.cons e acc)

private lemma isReduced_toLeftPathAux {G : TauCeti.SerreGraph.{u, v}} {a : G.V} :
    ∀ {b c : G.V} (p : G.Path a b) (acc : LeftPath G b c),
      TauCeti.SerreGraph.Path.IsReduced G p →
      acc.IsReduced →
      (∀ e₁ e₂, Path.lastDart? p = some e₁ → acc.firstDart? = some e₂ → e₂ ≠ G.rev e₁) →
      (toLeftPathAux p acc).IsReduced
  | _, _, .nil, acc, _, hacc, _ => hacc
  | _, _, .cons p e, acc, hp, hacc, hbd => by
      refine isReduced_toLeftPathAux p (.cons e acc) (hp.of_cons G) ?_ ?_
      · cases acc with
        | nil _ => trivial
        | cons d rest => exact ⟨hbd e.1 d.1 rfl rfl, hacc⟩
      · intro e₁ e₂ h₁ h₂
        cases h₂
        cases p with
        | nil => cases h₁
        | cons p' f =>
            cases h₁
            exact ((TauCeti.SerreGraph.Path.isReduced_cons_cons G p' f e).mp hp).2

private lemma isCons_toLeftPathAux_cons {G : TauCeti.SerreGraph.{u, v}} {a : G.V} :
    ∀ {b c d : G.V} (p : G.Path a b) (e : Quiver.Hom b c) (acc : LeftPath G c d),
      ∃ (b' : G.V) (e' : Quiver.Hom a b') (rest : LeftPath G b' d),
        toLeftPathAux p (.cons e acc) = .cons e' rest
  | _, _, _, .nil, e, acc => ⟨_, e, acc, rfl⟩
  | _, _, _, .cons p f, e, acc => isCons_toLeftPathAux_cons p f (.cons e acc)

private lemma exists_bsEdgeCoset_rep_at {e : Γ.E} (c : BSEdgeCoset 𝒢 hR orient e)
    {y : Pi1Obj 𝒢 hR} (hy : c.range = y) :
    ∃ (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (r : absEdgeObj 𝒢 hR orient e z ⟶ y),
      c = BSEdgeCoset.mk z r := by
  obtain ⟨z, y', r, rfl⟩ := BSEdgeCoset.exists_rep c
  rw [BSEdgeCoset.range_mk] at hy
  subst hy
  exact ⟨z, r, rfl⟩

/-- Key cancellation step (L2423–2453 of `bsgroupoids.tex`): if a dart at `Γ.rev e₀` follows a dart
at `e₀` with intermediate vertex arrow `g` lying in `\mathcal{H}_{e_0} = \mathrm{im}(\alpha_{e_0})`,
then the second dart equals the reverse of the first dart in `bassSerreForest 𝒢 hR hO`. -/
private lemma edge_eq_rev_of_mem_edgeSubgroupoid {y : Pi1Obj 𝒢 hR}
    (e₀ : Γ.E) (z₀ : 𝒢.edgeGroupoid (Γ.toGeomEdge e₀))
    (r₀ : absEdgeObj 𝒢 hR orient e₀ z₀ ⟶ y)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge (Γ.rev e₀)))
    (r : absEdgeObj 𝒢 hR orient (Γ.rev e₀) z ⟶ y)
    (g : (𝒢.α e₀).obj z₀ ⟶ (𝒢.αSrc (Γ.rev e₀)).obj z)
    (hg_eq : (𝒢.pi1Vtx hR (Γ.tgt e₀)).map g ≫
        srcToAbsEdge 𝒢 hR orient (Γ.rev e₀) z ≫ r =
      tgtToAbsEdge 𝒢 hR orient e₀ z₀ ≫ r₀)
    (hmem : g ∈ (𝒢.edgeSubgroupoid e₀).arrows ((𝒢.α e₀).obj z₀) ((𝒢.αSrc (Γ.rev e₀)).obj z)) :
    (⟨Γ.rev e₀, BSEdgeCoset.mk z r⟩ : (bassSerreForest 𝒢 hR hO).E) =
      (bassSerreForest 𝒢 hR hO).rev ⟨e₀, BSEdgeCoset.mk z₀ r₀⟩ := by
  have hz : ∃ z' : 𝒢.edgeGroupoid (Γ.toGeomEdge e₀), 𝒢.edgeRevObj e₀ z' = z :=
    ⟨Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e₀)) z,
      eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))⟩
  obtain ⟨z', rfl⟩ := hz
  obtain ⟨w₁, w₂, h, hw₁, hw₂, hg⟩ :=
    (Subgroupoid.mem_im_iff (𝒢.α e₀) (𝒢.α_obj_injective e₀) g).mp hmem
  have hw₁' : w₁ = z₀ := 𝒢.α_obj_injective e₀ hw₁
  subst w₁
  have hw₂' : w₂ = z' := 𝒢.α_obj_injective e₀ (hw₂.trans (𝒢.αSrc_rev_obj_edgeRevObj e₀ z'))
  subst w₂
  have hg_clean : g = (𝒢.α e₀).map h ≫ eqToHom hw₂ :=
    hg.trans ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _))
  have hg_map : (𝒢.pi1Vtx hR (Γ.tgt e₀)).map g =
      (𝒢.pi1Vtx hR (Γ.tgt e₀)).map ((𝒢.α e₀).map h) ≫
        eqToHom (𝒢.pi1Obj_edgeRev_src hR e₀ z').symm :=
    (congrArg (𝒢.pi1Vtx hR (Γ.tgt e₀)).map hg_clean).trans <|
      ((𝒢.pi1Vtx hR (Γ.tgt e₀)).map_comp _ _).trans <|
        congrArg ((𝒢.pi1Vtx hR (Γ.tgt e₀)).map ((𝒢.α e₀).map h) ≫ ·)
          (eqToHom_map (𝒢.pi1Vtx hR (Γ.tgt e₀)) hw₂)
  have hchain : tgtToAbsEdge 𝒢 hR orient e₀ z₀ ≫ absEdgeMap 𝒢 hR orient e₀ h ≫
        eqToHom (absEdgeObj_rev 𝒢 hR hO e₀ z').symm ≫ r =
      tgtToAbsEdge 𝒢 hR orient e₀ z₀ ≫ r₀ := by
    rw [← Category.assoc (tgtToAbsEdge 𝒢 hR orient e₀ z₀),
      ← tgtToAbsEdge_natural 𝒢 hR orient e₀ h, Category.assoc]
    have hsrc_rev : tgtToAbsEdge 𝒢 hR orient e₀ z' ≫
          eqToHom (absEdgeObj_rev 𝒢 hR hO e₀ z').symm =
        eqToHom (𝒢.pi1Obj_edgeRev_src hR e₀ z').symm ≫
          srcToAbsEdge 𝒢 hR orient (Γ.rev e₀) (𝒢.edgeRevObj e₀ z') := by
      rw [srcToAbsEdge_rev 𝒢 hR hO e₀ z']
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (tgtToAbsEdge 𝒢 hR orient e₀ z'), hsrc_rev, Category.assoc,
      ← Category.assoc ((𝒢.pi1Vtx hR (Γ.tgt e₀)).map ((𝒢.α e₀).map h)), ← hg_map]
    exact hg_eq
  have hcancel : absEdgeMap 𝒢 hR orient e₀ h ≫
        eqToHom (absEdgeObj_rev 𝒢 hR hO e₀ z').symm ≫ r = r₀ := by
    have h1 := Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e₀ z₀) ≫= hchain
    simpa only [← Category.assoc, Groupoid.inv_comp, Category.id_comp] using h1
  have hrev_eq : absEdgeMap 𝒢 hR orient (Γ.rev e₀) (edgeRevMap 𝒢 e₀ h) ≫ r =
      eqToHom (absEdgeObj_rev 𝒢 hR hO e₀ z₀) ≫ r₀ := by
    rw [absEdgeMap_rev 𝒢 hR hO e₀ h]
    simp only [Category.assoc, hcancel]
  rw [bsRev_mk]
  refine Sigma.ext rfl (heq_of_eq (BSEdgeCoset.mk_eq_iff.mpr ⟨rfl, edgeRevMap 𝒢 e₀ h, ?_⟩).symm)
  simpa only [eqToHom_refl, Category.comp_id] using hrev_eq

private lemma pi1Vtx_obj_eq_of_cast {v₁ v₂ : Γ.V} (hv : v₁ = v₂)
    {u₁ : 𝒢.vertexGroupoid v₁} {u₂ : 𝒢.vertexGroupoid v₂}
    (hu : Equiv.cast (congrArg 𝒢.vertexGroupoid hv) u₁ = u₂) :
    (𝒢.pi1Vtx hR v₁).obj u₁ = (𝒢.pi1Vtx hR v₂).obj u₂ := by
  subst hv
  simpa using congrArg (𝒢.pi1Vtx hR v₁).obj hu

private lemma edge_eq_rev_of_cast_mem {y : Pi1Obj 𝒢 hR}
    {e₀ e : Γ.E} (he : e = Γ.rev e₀)
    (z₀ : 𝒢.edgeGroupoid (Γ.toGeomEdge e₀))
    (r₀ : absEdgeObj 𝒢 hR orient e₀ z₀ ⟶ y)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
    (r : absEdgeObj 𝒢 hR orient e z ⟶ y)
    (u₀ : 𝒢.vertexGroupoid (Γ.src e))
    (hv₀ : Γ.src e = Γ.tgt e₀)
    (hu₀ : Equiv.cast (congrArg 𝒢.vertexGroupoid hv₀) u₀ = (𝒢.α e₀).obj z₀)
    (q₀ : (𝒢.pi1Vtx hR (Γ.src e)).obj u₀ ⟶ y)
    (hq₀ : eqToHom (pi1Vtx_obj_eq_of_cast 𝒢 hR hv₀ hu₀) ≫
        tgtToAbsEdge 𝒢 hR orient e₀ z₀ ≫ r₀ = q₀)
    (g : u₀ ⟶ (𝒢.αSrc e).obj z)
    (hg : (𝒢.pi1Vtx hR (Γ.src e)).map g ≫ srcToAbsEdge 𝒢 hR orient e z ≫ r = q₀)
    (hv : Γ.src e = Γ.tgt e₀)
    (hmem : (totalMap (groupoidCastFunctor 𝒢.vertexGroupoid hv)
        ⟨u₀, (𝒢.αSrc e).obj z, g⟩).hom ∈ (𝒢.edgeSubgroupoid e₀).arrows _ _) :
    (⟨e, BSEdgeCoset.mk z r⟩ : (bassSerreForest 𝒢 hR hO).E) =
      (bassSerreForest 𝒢 hR hO).rev ⟨e₀, BSEdgeCoset.mk z₀ r₀⟩ := by
  subst he
  have hu₀' : u₀ = (𝒢.α e₀).obj z₀ := hu₀
  subst hu₀'
  have hq₀' : tgtToAbsEdge 𝒢 hR orient e₀ z₀ ≫ r₀ = q₀ :=
    (Category.id_comp _).symm.trans <|
      (congrArg (· ≫ _)
        (eqToHom_refl ((𝒢.pi1Vtx hR (Γ.tgt e₀)).obj ((𝒢.α e₀).obj z₀)) _).symm).trans hq₀
  have hg_eq : (𝒢.pi1Vtx hR (Γ.tgt e₀)).map g ≫
      srcToAbsEdge 𝒢 hR orient (Γ.rev e₀) z ≫ r =
      tgtToAbsEdge 𝒢 hR orient e₀ z₀ ≫ r₀ := hg.trans hq₀'.symm
  have hmem' : g ∈ (𝒢.edgeSubgroupoid e₀).arrows ((𝒢.α e₀).obj z₀) ((𝒢.αSrc (Γ.rev e₀)).obj z) :=
    hmem
  exact edge_eq_rev_of_mem_edgeSubgroupoid 𝒢 hR hO e₀ z₀ r₀ z r g hg_eq hmem'

/-- Lift any reduced cons-path in `bassSerreForest 𝒢 hR hO` to a graph-of-groupoids word whose
evaluation in `Pi1Obj 𝒢 hR` connects the endpoint coset representatives and which is Serre-reduced
whenever the path is nonempty. -/
private lemma leftPath_to_word {y : Pi1Obj 𝒢 hR} :
    ∀ {w₀ wₙ : (bassSerreForest 𝒢 hR hO).V} (lp : LeftPath (bassSerreForest 𝒢 hR hO) w₀ wₙ),
      lp.IsReduced →
      ∀ {v₀ : Γ.V} (u₀ : 𝒢.vertexGroupoid v₀) (q₀ : (𝒢.pi1Vtx hR v₀).obj u₀ ⟶ y),
        w₀ = ⟨v₀, BSVertexCoset.mk u₀ q₀⟩ →
        ∀ {vₙ : Γ.V} (uₙ : 𝒢.vertexGroupoid vₙ) (qₙ : (𝒢.pi1Vtx hR vₙ).obj uₙ ⟶ y),
          wₙ = ⟨vₙ, BSVertexCoset.mk uₙ qₙ⟩ →
      ∃ W : GogWord 𝒢 ⟨v₀, u₀⟩ ⟨vₙ, uₙ⟩,
        (freeToPi1 hR).map W.eval ≫ qₙ = q₀ ∧
        (lp.firstDart?.isSome → W.IsSerreReduced) ∧
        (∀ (e₀ : Γ.E) (z₀ : 𝒢.edgeGroupoid (Γ.toGeomEdge e₀))
           (r₀ : absEdgeObj 𝒢 hR orient e₀ z₀ ⟶ y)
           (hv₀ : v₀ = Γ.tgt e₀)
           (hu₀ : Equiv.cast (congrArg 𝒢.vertexGroupoid hv₀) u₀ = (𝒢.α e₀).obj z₀),
           eqToHom (pi1Vtx_obj_eq_of_cast 𝒢 hR hv₀ hu₀) ≫
             tgtToAbsEdge 𝒢 hR orient e₀ z₀ ≫ r₀ = q₀ →
           (∀ e_next, lp.firstDart? = some e_next →
             e_next ≠ (bassSerreForest 𝒢 hR hO).rev ⟨e₀, BSEdgeCoset.mk z₀ r₀⟩) →
           W.IsSerreReducedTail e₀)
  | _, _, .nil w₀, _, v₀, u₀, q₀, hw₀, vₙ, uₙ, qₙ, hwₙ => by
      have heq : (⟨v₀, BSVertexCoset.mk u₀ q₀⟩ : (bassSerreForest 𝒢 hR hO).V) =
          ⟨vₙ, BSVertexCoset.mk uₙ qₙ⟩ := hw₀.symm.trans hwₙ
      have hv : v₀ = vₙ := congrArg Sigma.fst heq
      subst hv
      have hc : (BSVertexCoset.mk u₀ q₀ : BSVertexCoset 𝒢 hR v₀) = BSVertexCoset.mk uₙ qₙ :=
        eq_of_heq (Sigma.mk.inj heq).2
      obtain ⟨_, g, hg⟩ := BSVertexCoset.mk_eq_iff.mp hc
      refine ⟨GogWord.nil g, ?_, (fun h ↦ by cases h),
        fun e₀ _ _ _ _ _ _ ↦ (GogWord.isSerreReducedTail_nil e₀ g).mpr trivial⟩
      have hmap : (freeToPi1 hR).map (GogWord.nil g).eval = (𝒢.pi1Vtx hR v₀).map g :=
        (congrArg (freeToPi1 hR).map (GogWord.eval_nil g)).trans (freeToPi1_map_freeVtx hR v₀ g)
      have hg' : (𝒢.pi1Vtx hR v₀).map g ≫ qₙ = q₀ := by
        simpa only [eqToHom_refl, Category.comp_id] using hg
      exact (congrArg (· ≫ qₙ) hmap).trans hg'
  | _, _, .cons d rest, hred, v₀, u₀, q₀, hw₀, vₙ, uₙ, qₙ, hwₙ => by
      rcases d with ⟨⟨e, c⟩, hd_src, hd_tgt⟩
      have hc_range : c.range = y := by
        have h1 := congrArg (fun w : (bassSerreForest 𝒢 hR hO).V ↦ w.2.range)
          (hd_src.trans hw₀)
        exact (bsSrc_range 𝒢 hR hO ⟨e, c⟩).symm.trans (h1.trans (BSVertexCoset.range_mk u₀ q₀))
      obtain ⟨z, r, rfl⟩ := exists_bsEdgeCoset_rep_at 𝒢 hR c hc_range
      have hd_src' : (⟨Γ.src e, BSVertexCoset.mk ((𝒢.αSrc e).obj z)
            (srcToAbsEdge 𝒢 hR orient e z ≫ r)⟩ : (bassSerreForest 𝒢 hR hO).V) =
          ⟨v₀, BSVertexCoset.mk u₀ q₀⟩ := (bsSrc_mk 𝒢 hR hO e z r).symm.trans (hd_src.trans hw₀)
      have hv_src : Γ.src e = v₀ := congrArg Sigma.fst hd_src'
      subst hv_src
      have hc_src : (BSVertexCoset.mk u₀ q₀ : BSVertexCoset 𝒢 hR (Γ.src e)) =
          BSVertexCoset.mk ((𝒢.αSrc e).obj z) (srcToAbsEdge 𝒢 hR orient e z ≫ r) :=
        (eq_of_heq (Sigma.mk.inj hd_src').2).symm
      obtain ⟨_, g, hg⟩ := BSVertexCoset.mk_eq_iff.mp hc_src
      have hg' : (𝒢.pi1Vtx hR (Γ.src e)).map g ≫ srcToAbsEdge 𝒢 hR orient e z ≫ r = q₀ := by
        simpa only [eqToHom_refl, Category.comp_id] using hg
      have hrest_red : rest.IsReduced := by
        cases rest with
        | nil _ => trivial
        | cons _ _ => exact hred.2
      have hw₁ : _ = (⟨Γ.tgt e, BSVertexCoset.mk ((𝒢.α e).obj z)
            (tgtToAbsEdge 𝒢 hR orient e z ≫ r)⟩ : (bassSerreForest 𝒢 hR hO).V) :=
        hd_tgt.symm.trans (bsTgt_mk 𝒢 hR hO e z r)
      obtain ⟨W_rest, hW_eval, _, hW_tail⟩ :=
        leftPath_to_word rest hrest_red ((𝒢.α e).obj z) (tgtToAbsEdge 𝒢 hR orient e z ≫ r) hw₁
          uₙ qₙ hwₙ
      have htail_e : W_rest.IsSerreReducedTail e := by
        refine hW_tail e z r rfl rfl (by simp) fun e_next he_next ↦ ?_
        cases rest with
        | nil _ => cases he_next
        | cons d₂ rest₂ =>
            cases he_next
            exact hred.1
      refine ⟨GogWord.cons z g W_rest, ?_,
        fun _ ↦ (GogWord.isSerreReduced_cons z g W_rest).mpr htail_e, ?_⟩
      · have heval : (freeToPi1 hR).map (GogWord.cons z g W_rest).eval =
            (𝒢.pi1Vtx hR (Γ.src e)).map g ≫ 𝒢.pi1Edge hR e z ≫ (freeToPi1 hR).map W_rest.eval :=
          (congrArg (freeToPi1 hR).map (GogWord.eval_cons z g W_rest)).trans <|
            ((freeToPi1 hR).map_comp _ _).trans <|
              (congrArg (· ≫ _) (freeToPi1_map_freeVtx hR (Γ.src e) g)).trans <|
                congrArg ((𝒢.pi1Vtx hR (Γ.src e)).map g ≫ ·) <|
                  ((freeToPi1 hR).map_comp _ _).trans <|
                    congrArg (· ≫ _) (freeToPi1_map_freeEdge hR e z)
        have hstep1 : (freeToPi1 hR).map (GogWord.cons z g W_rest).eval ≫ qₙ =
            (𝒢.pi1Vtx hR (Γ.src e)).map g ≫ 𝒢.pi1Edge hR e z ≫
              ((freeToPi1 hR).map W_rest.eval ≫ qₙ) :=
          (congrArg (· ≫ qₙ) heval).trans <|
            (Category.assoc _ _ _).trans <|
              congrArg ((𝒢.pi1Vtx hR (Γ.src e)).map g ≫ ·) (Category.assoc _ _ _)
        have hstep2 : (𝒢.pi1Vtx hR (Γ.src e)).map g ≫ 𝒢.pi1Edge hR e z ≫
              ((freeToPi1 hR).map W_rest.eval ≫ qₙ) =
            (𝒢.pi1Vtx hR (Γ.src e)).map g ≫ srcToAbsEdge 𝒢 hR orient e z ≫ r :=
          (congrArg ((𝒢.pi1Vtx hR (Γ.src e)).map g ≫ 𝒢.pi1Edge hR e z ≫ ·) hW_eval).trans <|
            congrArg ((𝒢.pi1Vtx hR (Γ.src e)).map g ≫ ·) <|
              (Category.assoc _ _ _).symm.trans <|
                congrArg (· ≫ r) (pi1Edge_comp_tgtToAbsEdge 𝒢 hR orient e z)
        exact hstep1.trans (hstep2.trans hg')
      · intro e₀ z₀ r₀ hv₀ hu₀ hq₀ hprev
        refine (GogWord.isSerreReducedTail_cons e₀ z g W_rest).mpr ⟨fun he hv hmem ↦ ?_, htail_e⟩
        exact hprev ⟨e, BSEdgeCoset.mk z r⟩ rfl
          (edge_eq_rev_of_cast_mem 𝒢 hR hO he z₀ r₀ z r u₀ hv₀ hu₀ q₀ hq₀ g hg' hv hmem)

/-- The Bass-Serre forest `bassSerreForest 𝒢 hR hO` is acyclic. -/
theorem bassSerreForest_isAcyclic : (bassSerreForest 𝒢 hR hO).IsAcyclic := by
  rw [TauCeti.SerreGraph.isAcyclic_iff]
  intro w₀ p hp
  cases p with
  | nil => rfl
  | cons p' d =>
      exfalso
      let lp := toLeftPathAux p' (.cons d (.nil w₀))
      have hlp_red : lp.IsReduced :=
        isReduced_toLeftPathAux (p'.cons d) (.nil w₀) hp trivial fun _ _ _ h ↦ by cases h
      obtain ⟨_, e', rest', hlp_cons⟩ := isCons_toLeftPathAux_cons p' d (.nil w₀)
      rcases w₀ with ⟨v₀, c₀⟩
      obtain ⟨u₀, y, q₀, rfl⟩ := BSVertexCoset.exists_rep c₀
      obtain ⟨W, hW_eval, hW_red_imp, _⟩ :=
        leftPath_to_word 𝒢 hR hO lp hlp_red u₀ q₀ rfl u₀ q₀ rfl
      have hlp_some : lp.firstDart?.isSome := by
        change (toLeftPathAux p' (.cons d (.nil _))).firstDart?.isSome
        rw [hlp_cons]
        rfl
      have hW_red : W.IsSerreReduced := hW_red_imp hlp_some
      have hW_id : (freeToPi1 hR).map W.eval = 𝟙 ((freeToPi1 hR).obj ⟨v₀, u₀⟩) :=
        (Category.comp_id _).symm.trans <|
          (congrArg ((freeToPi1 hR).map W.eval ≫ ·) (Groupoid.comp_inv q₀).symm).trans <|
            (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ Groupoid.inv q₀) hW_eval).trans (Groupoid.comp_inv q₀)
      exact pi1_britton_lemma hR W hW_red hW_id

/-- Every fiber `(bsAction 𝒢 hR hO).fiberGraph y` of the Bass-Serre forest is acyclic. -/
theorem bsFiber_isAcyclic (y : Pi1Obj 𝒢 hR) :
    ((bsAction 𝒢 hR hO).fiberGraph y).IsAcyclic :=
  ((bsAction 𝒢 hR hO).isForest_iff_forall_fiberGraph_isForest.mp
    (bassSerreForest_isAcyclic 𝒢 hR hO)) y

/-! ## 4. Main Theorems (`\label{prop:tree}` and `\label{rem:bsforest}`) -/

/-- For every unit `y : Pi1Obj 𝒢 hR`, the fiber `(bsAction 𝒢 hR hO).fiberGraph y` is a tree. -/
theorem bsFiber_isTree (y : Pi1Obj 𝒢 hR) :
    ((bsAction 𝒢 hR hO).fiberGraph y).IsTree :=
  (TauCeti.SerreGraph.isTree_iff _).mpr
    ⟨bsFiber_isConnected 𝒢 hR hO y, bsFiber_isAcyclic 𝒢 hR hO y⟩

/-- The Bass-Serre forest `bassSerreForest 𝒢 hR hO` equipped with `bsAction 𝒢 hR hO` is a
`π₁(𝒢(Γ))`-forest. -/
theorem bsAction_isGForest : (bsAction 𝒢 hR hO).IsGForest :=
  (GroupoidGraphAction.isGForest_def _).mpr
    ⟨bsAction_hasNoInversions 𝒢 hR hO, bsFiber_isTree 𝒢 hR hO⟩

/-- The ambient Bass-Serre graph `bassSerreForest 𝒢 hR hO` is a forest. -/
theorem bassSerreForest_isForest : IsForest (bassSerreForest 𝒢 hR hO) :=
  (bsAction_isGForest 𝒢 hR hO).isForest

end BassSerreTree

end Papers.arxiv_2107_09576

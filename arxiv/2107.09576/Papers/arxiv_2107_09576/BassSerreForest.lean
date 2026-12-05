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

public import Papers.arxiv_2107_09576.EdgeSubgroupoids

/-!
# Bass-Serre Forest and Left Action of the Fundamental Groupoid

Formalization of the Bass-Serre forest construction and left action in Section 6.2 of
dal Verme and Weigel, *Bass-Serre theory for groupoids* (`arXiv:2107.09576v2`), for an arbitrary
rooted graph of groupoids `(\mathcal{G}(\Gamma), T, r)` and orientation `\Gamma_+^1`:

* **Bass-Serre forest (`\label{def:BSforest}`)**: `BSVertexRep`, `BSVertexSetoid`,
  `BSVertexCoset`, `BSEdgeRep`, `BSEdgeSetoid`, `BSEdgeCoset`, and `bassSerreForest`.
* **Left action, stabilizers, and star bijection (`\label{eq:varphibs}`, `\label{eq:xedge1}`,
  `\label{eq:xedge2}`)**: `bsAction`, `bsAction_hasNoInversions`, spanning-tree and oriented
  identity-coset endpoint formulas, vertex and edge stabilizers, and the canonical star
  bijection `bsStarEquiv` at identity vertex cosets.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

universe u v w w' x x'

namespace Papers.arxiv_2107_09576

open scoped Papers.arxiv_2107_09576

open CategoryTheory TauCeti

/-! ## 2. Bass-Serre Forest `X_{\mathcal{G}(\Gamma)}` (`\label{def:BSforest}`) -/

section BSForestDef

variable {Γ : TauCeti.SerreGraph.{u, v}} (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)
variable {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r)

/-- Representative of a vertex coset `p \mathcal{G}_v` in `X_{\mathcal{G}(\Gamma)}^0`
(in diagrammatic order: `hom : (𝒢.pi1Vtx hR v).obj base ⟶ target`). -/
structure BSVertexRep (v : Γ.V) where
  /-- Base object in the vertex groupoid `\mathcal{G}_v`. -/
  base : 𝒢.vertexGroupoid v
  /-- Target (range) object in `Pi1Obj 𝒢 hR`. -/
  target : Pi1Obj 𝒢 hR
  /-- Morphism representing the coset. -/
  hom : (𝒢.pi1Vtx hR v).obj base ⟶ target

/-- Coset equivalence relation on `BSVertexRep 𝒢 hR v`. -/
def BSVertexSetoid (v : Γ.V) : Setoid (BSVertexRep 𝒢 hR v) where
  r a b :=
    ∃ (ht : a.target = b.target) (g : a.base ⟶ b.base),
      (𝒢.pi1Vtx hR v).map g ≫ b.hom = a.hom ≫ eqToHom ht
  iseqv :=
    { refl := fun a ↦ ⟨rfl, 𝟙 a.base, by simp⟩
      symm := by
        rintro a b ⟨ht, g, hg⟩
        refine ⟨ht.symm, Groupoid.inv g, ?_⟩
        have h1 : (𝒢.pi1Vtx hR v).map (Groupoid.inv g) ≫ (𝒢.pi1Vtx hR v).map g ≫ b.hom =
            (𝒢.pi1Vtx hR v).map (Groupoid.inv g) ≫ a.hom ≫ eqToHom ht := congrArg _ hg
        rw [← Category.assoc, ← (𝒢.pi1Vtx hR v).map_comp, Groupoid.inv_comp,
          (𝒢.pi1Vtx hR v).map_id, Category.id_comp] at h1
        have h2 := h1 =≫ eqToHom ht.symm
        simpa [Category.assoc] using h2.symm
      trans := by
        rintro a b c ⟨ht₁, g₁, hg₁⟩ ⟨ht₂, g₂, hg₂⟩
        refine ⟨ht₁.trans ht₂, g₁ ≫ g₂, ?_⟩
        rw [(𝒢.pi1Vtx hR v).map_comp, Category.assoc, hg₂, ← Category.assoc, hg₁]
        simp [Category.assoc] }

/-- Vertex coset space `\pi_1(\mathcal{G}(\Gamma)) / \mathcal{G}_v`. -/
def BSVertexCoset (v : Γ.V) : Type (max u v w w' x) :=
  _root_.Quotient (BSVertexSetoid 𝒢 hR v)

namespace BSVertexCoset
variable {𝒢 hR}

/-- Construct a vertex coset from a base object `u : 𝒢.vertexGroupoid v` and morphism `p`. -/
def mk {v : Γ.V} (u : 𝒢.vertexGroupoid v) {y : Pi1Obj 𝒢 hR}
    (p : (𝒢.pi1Vtx hR v).obj u ⟶ y) : BSVertexCoset 𝒢 hR v :=
  _root_.Quotient.mk (BSVertexSetoid 𝒢 hR v) ⟨u, y, p⟩

theorem mk_eq_iff {v : Γ.V} {u₁ u₂ : 𝒢.vertexGroupoid v} {y₁ y₂ : Pi1Obj 𝒢 hR}
    {p₁ : (𝒢.pi1Vtx hR v).obj u₁ ⟶ y₁} {p₂ : (𝒢.pi1Vtx hR v).obj u₂ ⟶ y₂} :
    (mk u₁ p₁ : BSVertexCoset 𝒢 hR v) = mk u₂ p₂ ↔
      ∃ (ht : y₁ = y₂) (g : u₁ ⟶ u₂), (𝒢.pi1Vtx hR v).map g ≫ p₂ = p₁ ≫ eqToHom ht :=
  _root_.Quotient.eq

theorem exists_rep {v : Γ.V} (c : BSVertexCoset 𝒢 hR v) :
    ∃ (u : 𝒢.vertexGroupoid v) (y : Pi1Obj 𝒢 hR) (p : (𝒢.pi1Vtx hR v).obj u ⟶ y),
      c = mk u p := by
  obtain ⟨⟨u, y, p⟩, rfl⟩ := _root_.Quotient.exists_rep c
  exact ⟨u, y, p, rfl⟩

/-- Range (momentum) of a vertex coset in `Pi1Obj 𝒢 hR`. -/
def range {v : Γ.V} : BSVertexCoset 𝒢 hR v → Pi1Obj 𝒢 hR :=
  _root_.Quotient.lift BSVertexRep.target fun _ _ ⟨ht, _, _⟩ ↦ ht

@[simp] theorem range_mk {v : Γ.V} (u : 𝒢.vertexGroupoid v) {y : Pi1Obj 𝒢 hR}
    (p : (𝒢.pi1Vtx hR v).obj u ⟶ y) : (mk u p : BSVertexCoset 𝒢 hR v).range = y := by
  unfold range mk; rfl

end BSVertexCoset

/-- Representative of an edge coset `p \mathcal{H}_{|e|}` in `X_{\mathcal{G}(\Gamma)}^1`. -/
structure BSEdgeRep (orient : Set Γ.E) (e : Γ.E) where
  /-- Base object in the edge groupoid `\mathcal{G}_{[e]}`. -/
  base : 𝒢.edgeGroupoid (Γ.toGeomEdge e)
  /-- Target (range) object in `Pi1Obj 𝒢 hR`. -/
  target : Pi1Obj 𝒢 hR
  /-- Morphism representing the coset. -/
  hom : absEdgeObj 𝒢 hR orient e base ⟶ target

/-- Coset equivalence relation on `BSEdgeRep 𝒢 hR orient e`. -/
noncomputable def BSEdgeSetoid (orient : Set Γ.E) (e : Γ.E) : Setoid (BSEdgeRep 𝒢 hR orient e) where
  r a b :=
    ∃ (ht : a.target = b.target) (h : a.base ⟶ b.base),
      absEdgeMap 𝒢 hR orient e h ≫ b.hom = a.hom ≫ eqToHom ht
  iseqv :=
    { refl := fun a ↦ ⟨rfl, 𝟙 a.base, by simp⟩
      symm := by
        rintro a b ⟨ht, h, hh⟩
        refine ⟨ht.symm, Groupoid.inv h, ?_⟩
        have h1 : absEdgeMap 𝒢 hR orient e (Groupoid.inv h) ≫ absEdgeMap 𝒢 hR orient e h ≫ b.hom =
            absEdgeMap 𝒢 hR orient e (Groupoid.inv h) ≫ a.hom ≫ eqToHom ht := congrArg _ hh
        rw [← Category.assoc, ← absEdgeMap_comp 𝒢 hR orient e, Groupoid.inv_comp,
          absEdgeMap_id 𝒢 hR orient e, Category.id_comp] at h1
        have h2 := h1 =≫ eqToHom ht.symm
        simpa [Category.assoc] using h2.symm
      trans := by
        rintro a b c ⟨ht₁, h₁, hh₁⟩ ⟨ht₂, h₂, hh₂⟩
        refine ⟨ht₁.trans ht₂, h₁ ≫ h₂, ?_⟩
        rw [absEdgeMap_comp 𝒢 hR orient e, Category.assoc, hh₂, ← Category.assoc, hh₁]
        simp [Category.assoc] }

/-- Edge coset space `\pi_1(\mathcal{G}(\Gamma)) / \mathcal{H}_{|e|}`. -/
def BSEdgeCoset (orient : Set Γ.E) (e : Γ.E) : Type (max u v w w' x) :=
  _root_.Quotient (BSEdgeSetoid 𝒢 hR orient e)

namespace BSEdgeCoset
variable {𝒢 hR}

/-- Construct an edge coset from an edge object `z` and morphism `p`. -/
noncomputable def mk {orient : Set Γ.E} {e : Γ.E} (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
    {y : Pi1Obj 𝒢 hR} (p : absEdgeObj 𝒢 hR orient e z ⟶ y) : BSEdgeCoset 𝒢 hR orient e :=
  _root_.Quotient.mk (BSEdgeSetoid 𝒢 hR orient e) ⟨z, y, p⟩

theorem mk_eq_iff {orient : Set Γ.E} {e : Γ.E} {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)}
    {y₁ y₂ : Pi1Obj 𝒢 hR} {p₁ : absEdgeObj 𝒢 hR orient e z₁ ⟶ y₁}
    {p₂ : absEdgeObj 𝒢 hR orient e z₂ ⟶ y₂} :
    (mk z₁ p₁ : BSEdgeCoset 𝒢 hR orient e) = mk z₂ p₂ ↔
      ∃ (ht : y₁ = y₂) (h : z₁ ⟶ z₂), absEdgeMap 𝒢 hR orient e h ≫ p₂ = p₁ ≫ eqToHom ht :=
  _root_.Quotient.eq

theorem exists_rep {orient : Set Γ.E} {e : Γ.E} (c : BSEdgeCoset 𝒢 hR orient e) :
    ∃ (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (y : Pi1Obj 𝒢 hR)
      (p : absEdgeObj 𝒢 hR orient e z ⟶ y), c = mk z p := by
  obtain ⟨⟨z, y, p⟩, rfl⟩ := _root_.Quotient.exists_rep c
  exact ⟨z, y, p, rfl⟩

/-- Range (momentum) of an edge coset in `Pi1Obj 𝒢 hR`. -/
noncomputable def range {orient : Set Γ.E} {e : Γ.E} : BSEdgeCoset 𝒢 hR orient e → Pi1Obj 𝒢 hR :=
  _root_.Quotient.lift BSEdgeRep.target fun _ _ ⟨ht, _, _⟩ ↦ ht

@[simp] theorem range_mk {orient : Set Γ.E} {e : Γ.E} (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
    {y : Pi1Obj 𝒢 hR} (p : absEdgeObj 𝒢 hR orient e z ⟶ y) :
    (mk z p : BSEdgeCoset 𝒢 hR orient e).range = y := by
  unfold range mk; rfl

end BSEdgeCoset

/-- Origin map on edge cosets `BSEdgeCoset 𝒢 hR orient e → BSVertexCoset 𝒢 hR (Γ.src e)`. -/
noncomputable def bsSrcCoset (orient : Set Γ.E) (e : Γ.E) :
    BSEdgeCoset 𝒢 hR orient e → BSVertexCoset 𝒢 hR (Γ.src e) :=
  _root_.Quotient.lift
    (fun a ↦ BSVertexCoset.mk ((𝒢.αSrc e).obj a.base) (srcToAbsEdge 𝒢 hR orient e a.base ≫ a.hom))
    fun a b ⟨ht, h, hh⟩ ↦ BSVertexCoset.mk_eq_iff.mpr ⟨ht, (𝒢.αSrc e).map h, by
      rw [← Category.assoc, srcToAbsEdge_natural 𝒢 hR orient e h, Category.assoc, hh,
        Category.assoc]⟩

/-- Origin map on darts of the Bass-Serre forest. -/
noncomputable def bsSrc (orient : Set Γ.E) :
    (Σ e : Γ.E, BSEdgeCoset 𝒢 hR orient e) → (Σ v : Γ.V, BSVertexCoset 𝒢 hR v)
  | ⟨e, c⟩ => ⟨Γ.src e, bsSrcCoset 𝒢 hR orient e c⟩

/-- Reversal map on edge cosets `BSEdgeCoset 𝒢 hR orient e → BSEdgeCoset 𝒢 hR orient (Γ.rev e)`. -/
noncomputable def bsRevCoset {orient : Set Γ.E} (hO : Γ.IsOrientation orient) (e : Γ.E) :
    BSEdgeCoset 𝒢 hR orient e → BSEdgeCoset 𝒢 hR orient (Γ.rev e) :=
  _root_.Quotient.lift
    (fun a ↦ BSEdgeCoset.mk (𝒢.edgeRevObj e a.base)
      (eqToHom (absEdgeObj_rev 𝒢 hR hO e a.base) ≫ a.hom))
    fun a b ⟨ht, h, hh⟩ ↦ BSEdgeCoset.mk_eq_iff.mpr ⟨ht, edgeRevMap 𝒢 e h, by
      rw [absEdgeMap_rev 𝒢 hR hO e h]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hh]⟩

/-- Reversal map on darts of the Bass-Serre forest. -/
noncomputable def bsRev {orient : Set Γ.E} (hO : Γ.IsOrientation orient) :
    (Σ e : Γ.E, BSEdgeCoset 𝒢 hR orient e) → (Σ e : Γ.E, BSEdgeCoset 𝒢 hR orient e)
  | ⟨e, c⟩ => ⟨Γ.rev e, bsRevCoset 𝒢 hR hO e c⟩

theorem bsRev_bsRev {orient : Set Γ.E} (hO : Γ.IsOrientation orient)
    (f : Σ e : Γ.E, BSEdgeCoset 𝒢 hR orient e) : bsRev 𝒢 hR hO (bsRev 𝒢 hR hO f) = f := by
  obtain ⟨e, c⟩ := f
  obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
  have haux : ∀ (e' : Γ.E) (he : e' = e)
      (z' : 𝒢.edgeGroupoid (Γ.toGeomEdge e')) (hz : HEq z' z)
      (p' : absEdgeObj 𝒢 hR orient e' z' ⟶ y) (hp : HEq p' p),
      (⟨e', BSEdgeCoset.mk z' p'⟩ : Σ e : Γ.E, BSEdgeCoset 𝒢 hR orient e) =
        ⟨e, BSEdgeCoset.mk z p⟩ := by
    rintro _ rfl _ h1 _ h2
    obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; rfl
  refine haux (Γ.rev (Γ.rev e)) (Γ.rev_rev e)
    (𝒢.edgeRevObj (Γ.rev e) (𝒢.edgeRevObj e z)) ?_
    (eqToHom (absEdgeObj_rev 𝒢 hR hO (Γ.rev e) (𝒢.edgeRevObj e z)) ≫
      eqToHom (absEdgeObj_rev 𝒢 hR hO e z) ≫ p) ?_
  · rw [GraphOfGroupoids.edgeRevObj_def, GraphOfGroupoids.edgeRevObj_def]
    exact (cast_heq _ _).trans (cast_heq _ _)
  · have hz_heq : HEq (𝒢.edgeRevObj (Γ.rev e) (𝒢.edgeRevObj e z)) z := by
      rw [GraphOfGroupoids.edgeRevObj_def, GraphOfGroupoids.edgeRevObj_def]
      exact (cast_heq _ _).trans (cast_heq _ _)
    have hstep : ∀ (e' : Γ.E) (he : e' = e) (z' : 𝒢.edgeGroupoid (Γ.toGeomEdge e'))
        (hz : HEq z' z) (heq : absEdgeObj 𝒢 hR orient e' z' = absEdgeObj 𝒢 hR orient e z),
        HEq (eqToHom heq ≫ p) p := by
      rintro _ rfl _ hz heq
      obtain rfl := eq_of_heq hz
      simp
    rw [eqToHom_trans_assoc]
    exact hstep (Γ.rev (Γ.rev e)) (Γ.rev_rev e) _ hz_heq _

theorem bsRev_ne {orient : Set Γ.E} (hO : Γ.IsOrientation orient)
    (f : Σ e : Γ.E, BSEdgeCoset 𝒢 hR orient e) : bsRev 𝒢 hR hO f ≠ f := fun h ↦
  Γ.rev_ne f.1 (congrArg Sigma.fst h)

/-- The Bass-Serre forest `X_{\mathcal{G}(\Gamma)}` (`\label{def:BSforest}`) associated to a
rooted graph of groupoids `(\mathcal{G}(\Gamma), T, r)` and an orientation `orient` of `\Gamma`.
-/
@[expose] noncomputable def bassSerreForest {orient : Set Γ.E} (hO : Γ.IsOrientation orient) :
    TauCeti.SerreGraph.{max u v w w' x, max u v w w' x} where
  V := Σ v : Γ.V, BSVertexCoset 𝒢 hR v
  E := Σ e : Γ.E, BSEdgeCoset 𝒢 hR orient e
  src := bsSrc 𝒢 hR orient
  rev := bsRev 𝒢 hR hO
  rev_rev := bsRev_bsRev 𝒢 hR hO
  rev_ne := bsRev_ne 𝒢 hR hO

/-- Origin formula for a dart `⟨e, BSEdgeCoset.mk z p⟩` in `bassSerreForest`. -/
@[simp] theorem bsSrc_mk {orient : Set Γ.E} (hO : Γ.IsOrientation orient) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) {y : Pi1Obj 𝒢 hR}
    (p : absEdgeObj 𝒢 hR orient e z ⟶ y) :
    (bassSerreForest 𝒢 hR hO).src ⟨e, BSEdgeCoset.mk z p⟩ =
      ⟨Γ.src e, BSVertexCoset.mk ((𝒢.αSrc e).obj z) (srcToAbsEdge 𝒢 hR orient e z ≫ p)⟩ := by
  unfold bassSerreForest bsSrc bsSrcCoset BSEdgeCoset.mk
  rfl

/-- Reversal formula for a dart `⟨e, BSEdgeCoset.mk z p⟩` in `bassSerreForest`. -/
@[simp] theorem bsRev_mk {orient : Set Γ.E} (hO : Γ.IsOrientation orient) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) {y : Pi1Obj 𝒢 hR}
    (p : absEdgeObj 𝒢 hR orient e z ⟶ y) :
    (bassSerreForest 𝒢 hR hO).rev ⟨e, BSEdgeCoset.mk z p⟩ =
      ⟨Γ.rev e, BSEdgeCoset.mk (𝒢.edgeRevObj e z)
        (eqToHom (absEdgeObj_rev 𝒢 hR hO e z) ≫ p)⟩ := by
  unfold bassSerreForest bsRev bsRevCoset BSEdgeCoset.mk
  rfl

/-- Terminus formula for a dart `⟨e, BSEdgeCoset.mk z p⟩` in `bassSerreForest`. -/
@[simp] theorem bsTgt_mk {orient : Set Γ.E} (hO : Γ.IsOrientation orient) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) {y : Pi1Obj 𝒢 hR}
    (p : absEdgeObj 𝒢 hR orient e z ⟶ y) :
    (bassSerreForest 𝒢 hR hO).tgt ⟨e, BSEdgeCoset.mk z p⟩ =
      ⟨Γ.tgt e, BSVertexCoset.mk ((𝒢.α e).obj z) (tgtToAbsEdge 𝒢 hR orient e z ≫ p)⟩ := by
  change (bassSerreForest 𝒢 hR hO).src ((bassSerreForest 𝒢 hR hO).rev ⟨e, BSEdgeCoset.mk z p⟩) = _
  rw [bsRev_mk, bsSrc_mk]
  refine Sigma.ext rfl (heq_of_eq (BSVertexCoset.mk_eq_iff.mpr
    ⟨rfl, eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z), ?_⟩))
  rw [srcToAbsEdge_rev 𝒢 hR hO e z]
  have h1 : (𝒢.pi1Vtx hR (Γ.src (Γ.rev e))).map (eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z)) =
      eqToHom (𝒢.pi1Obj_edgeRev_src hR e z) :=
    eqToHom_map (𝒢.pi1Vtx hR (Γ.src (Γ.rev e))) (𝒢.αSrc_rev_obj_edgeRevObj e z)
  rw [h1]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

theorem bsSrc_mk_of_mem {orient : Set Γ.E} (hO : Γ.IsOrientation orient) {e : Γ.E}
    (he : e ∈ orient) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) {y : Pi1Obj 𝒢 hR}
    (p : absEdgeObj 𝒢 hR orient e z ⟶ y) :
    (bassSerreForest 𝒢 hR hO).src ⟨e, BSEdgeCoset.mk z p⟩ =
      ⟨Γ.src e, BSVertexCoset.mk ((𝒢.αSrc e).obj z)
        (𝒢.pi1Edge hR e z ≫ eqToHom (absEdgeObj_of_mem 𝒢 hR he z).symm ≫ p)⟩ := by
  rw [bsSrc_mk, srcToAbsEdge_of_mem 𝒢 hR he, Category.assoc]

theorem bsSrc_mk_of_not_mem {orient : Set Γ.E} (hO : Γ.IsOrientation orient) {e : Γ.E}
    (he : e ∉ orient) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) {y : Pi1Obj 𝒢 hR}
    (p : absEdgeObj 𝒢 hR orient e z ⟶ y) :
    (bassSerreForest 𝒢 hR hO).src ⟨e, BSEdgeCoset.mk z p⟩ =
      ⟨Γ.src e, BSVertexCoset.mk ((𝒢.αSrc e).obj z)
        (eqToHom (absEdgeObj_of_not_mem 𝒢 hR he z).symm ≫ p)⟩ := by
  rw [bsSrc_mk, srcToAbsEdge_of_not_mem 𝒢 hR he]

theorem bsTgt_mk_of_mem {orient : Set Γ.E} (hO : Γ.IsOrientation orient) {e : Γ.E}
    (he : e ∈ orient) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) {y : Pi1Obj 𝒢 hR}
    (p : absEdgeObj 𝒢 hR orient e z ⟶ y) :
    (bassSerreForest 𝒢 hR hO).tgt ⟨e, BSEdgeCoset.mk z p⟩ =
      ⟨Γ.tgt e, BSVertexCoset.mk ((𝒢.α e).obj z)
        (eqToHom (absEdgeObj_of_mem 𝒢 hR he z).symm ≫ p)⟩ := by
  rw [bsTgt_mk, tgtToAbsEdge_of_mem 𝒢 hR he]

theorem bsTgt_mk_of_not_mem {orient : Set Γ.E} (hO : Γ.IsOrientation orient) {e : Γ.E}
    (he : e ∉ orient) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) {y : Pi1Obj 𝒢 hR}
    (p : absEdgeObj 𝒢 hR orient e z ⟶ y) :
    (bassSerreForest 𝒢 hR hO).tgt ⟨e, BSEdgeCoset.mk z p⟩ =
      ⟨Γ.tgt e, BSVertexCoset.mk ((𝒢.α e).obj z)
        (Groupoid.inv (𝒢.pi1Edge hR e z) ≫
          eqToHom (absEdgeObj_of_not_mem 𝒢 hR he z).symm ≫ p)⟩ := by
  rw [bsTgt_mk, tgtToAbsEdge_of_not_mem 𝒢 hR he, Category.assoc]

@[simp] theorem bsSrc_fst {orient : Set Γ.E} (hO : Γ.IsOrientation orient)
    (f : (bassSerreForest 𝒢 hR hO).E) :
    ((bassSerreForest 𝒢 hR hO).src f).1 = Γ.src f.1 := by
  obtain ⟨e, c⟩ := f
  obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
  rw [bsSrc_mk]

@[simp] theorem bsRev_fst {orient : Set Γ.E} (hO : Γ.IsOrientation orient)
    (f : (bassSerreForest 𝒢 hR hO).E) :
    ((bassSerreForest 𝒢 hR hO).rev f).1 = Γ.rev f.1 := by
  obtain ⟨e, c⟩ := f
  obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
  rw [bsRev_mk]

@[simp] theorem bsTgt_fst {orient : Set Γ.E} (hO : Γ.IsOrientation orient)
    (f : (bassSerreForest 𝒢 hR hO).E) :
    ((bassSerreForest 𝒢 hR hO).tgt f).1 = Γ.tgt f.1 := by
  obtain ⟨e, c⟩ := f
  obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
  rw [bsTgt_mk]

@[simp] theorem bsSrc_range {orient : Set Γ.E} (hO : Γ.IsOrientation orient)
    (f : (bassSerreForest 𝒢 hR hO).E) :
    ((bassSerreForest 𝒢 hR hO).src f).2.range = f.2.range := by
  obtain ⟨e, c⟩ := f
  obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
  rw [bsSrc_mk]
  simp

@[simp] theorem bsTgt_range {orient : Set Γ.E} (hO : Γ.IsOrientation orient)
    (f : (bassSerreForest 𝒢 hR hO).E) :
    ((bassSerreForest 𝒢 hR hO).tgt f).2.range = f.2.range := by
  obtain ⟨e, c⟩ := f
  obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
  rw [bsTgt_mk]
  simp

@[simp] theorem bsRev_range {orient : Set Γ.E} (hO : Γ.IsOrientation orient)
    (f : (bassSerreForest 𝒢 hR hO).E) :
    ((bassSerreForest 𝒢 hR hO).rev f).2.range = f.2.range := by
  obtain ⟨e, c⟩ := f
  obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
  rw [bsRev_mk]
  simp

end BSForestDef

/-! ## 3. Left Action of `\pi_1(\mathcal{G}(\Gamma))`, Stabilizers, and Star Bijection -/

section BSAction

variable {Γ : TauCeti.SerreGraph.{u, v}} (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)
variable {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r)
variable {orient : Set Γ.E} (hO : Γ.IsOrientation orient)

/-- Left multiplication by `q : a ⟶ b` on a vertex coset (acts as identity if range `≠ a`). -/
private noncomputable def bsVertexSmul {a b : Pi1Obj 𝒢 hR} (q : a ⟶ b) (v : Γ.V)
    (c : BSVertexCoset 𝒢 hR v) : BSVertexCoset 𝒢 hR v :=
  _root_.Quotient.liftOn c
    (fun rep ↦
      @dite _ (rep.target = a) (Classical.propDecidable _)
        (fun hrep ↦ BSVertexCoset.mk rep.base (rep.hom ≫ eqToHom hrep ≫ q))
        (fun _ ↦ BSVertexCoset.mk rep.base rep.hom))
    (fun rep₁ rep₂ ⟨ht, g, hg⟩ ↦ by
      by_cases h₁ : rep₁.target = a
      · have h₂ : rep₂.target = a := ht.symm.trans h₁
        simp only [dite_eq_left, h₁, h₂]
        exact BSVertexCoset.mk_eq_iff.mpr ⟨rfl, g, by
          simp only [eqToHom_refl, Category.comp_id]
          rw [← Category.assoc, hg, Category.assoc, eqToHom_trans_assoc]⟩
      · have h₂ : rep₂.target ≠ a := fun h ↦ h₁ (ht.trans h)
        simp only [h₁, h₂, ↓reduceDIte]
        exact BSVertexCoset.mk_eq_iff.mpr ⟨ht, g, hg⟩)

private lemma bsVertexSmul_mk {a b : Pi1Obj 𝒢 hR} (q : a ⟶ b) (v : Γ.V)
    (u : 𝒢.vertexGroupoid v) {y : Pi1Obj 𝒢 hR} (p : (𝒢.pi1Vtx hR v).obj u ⟶ y) (hy : y = a) :
    bsVertexSmul 𝒢 hR q v (BSVertexCoset.mk u p) =
      BSVertexCoset.mk u (p ≫ eqToHom hy ≫ q) := by
  unfold bsVertexSmul BSVertexCoset.mk
  exact dite_eq_left hy

/-- Left multiplication by `q : a ⟶ b` on an edge coset (acts as identity if range `≠ a`). -/
private noncomputable def bsEdgeSmul {a b : Pi1Obj 𝒢 hR} (q : a ⟶ b) (e : Γ.E)
    (c : BSEdgeCoset 𝒢 hR orient e) : BSEdgeCoset 𝒢 hR orient e :=
  _root_.Quotient.liftOn c
    (fun rep ↦
      @dite _ (rep.target = a) (Classical.propDecidable _)
        (fun hrep ↦ BSEdgeCoset.mk rep.base (rep.hom ≫ eqToHom hrep ≫ q))
        (fun _ ↦ BSEdgeCoset.mk rep.base rep.hom))
    (fun rep₁ rep₂ ⟨ht, h, hh⟩ ↦ by
      by_cases h₁ : rep₁.target = a
      · have h₂ : rep₂.target = a := ht.symm.trans h₁
        simp only [dite_eq_left, h₁, h₂]
        exact BSEdgeCoset.mk_eq_iff.mpr ⟨rfl, h, by
          simp only [eqToHom_refl, Category.comp_id]
          rw [← Category.assoc, hh, Category.assoc, eqToHom_trans_assoc]⟩
      · have h₂ : rep₂.target ≠ a := fun h ↦ h₁ (ht.trans h)
        simp only [h₁, h₂, ↓reduceDIte]
        exact BSEdgeCoset.mk_eq_iff.mpr ⟨ht, h, hh⟩)

private lemma bsEdgeSmul_mk {a b : Pi1Obj 𝒢 hR} (q : a ⟶ b) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) {y : Pi1Obj 𝒢 hR}
    (p : absEdgeObj 𝒢 hR orient e z ⟶ y) (hy : y = a) :
    bsEdgeSmul 𝒢 hR q e (BSEdgeCoset.mk z p) =
      BSEdgeCoset.mk z (p ≫ eqToHom hy ≫ q) := by
  unfold bsEdgeSmul BSEdgeCoset.mk
  exact dite_eq_left hy

/-- Left groupoid action of `Pi1Obj 𝒢 hR` on the vertex set of `bassSerreForest`
(`\label{eq:varphibs}`). -/
noncomputable def bsVertexAction :
    GroupoidAction (Pi1Obj 𝒢 hR) (bassSerreForest 𝒢 hR hO).V where
  momentum w := w.2.range
  momentum_surjective y :=
    ⟨⟨r, BSVertexCoset.mk y.obj (eqToHom (Pi1Obj.ext (𝒢.rootObj_root hR y.obj)))⟩,
      BSVertexCoset.range_mk _ _⟩
  smul q w _ := ⟨w.1, bsVertexSmul 𝒢 hR q w.1 w.2⟩
  momentum_smul q w hw := by
    obtain ⟨v, c⟩ := w; obtain ⟨u, y, p, rfl⟩ := BSVertexCoset.exists_rep c
    have hy : y = _ := (BSVertexCoset.range_mk u p).symm.trans hw
    change (bsVertexSmul 𝒢 hR q v (BSVertexCoset.mk u p)).range = _
    rw [bsVertexSmul_mk 𝒢 hR q v u p hy, BSVertexCoset.range_mk]
  comp_smul q₁ q₂ w hw := by
    obtain ⟨v, c⟩ := w; obtain ⟨u, y, p, rfl⟩ := BSVertexCoset.exists_rep c
    have hy : y = _ := (BSVertexCoset.range_mk u p).symm.trans hw
    refine Sigma.ext rfl (heq_of_eq ?_)
    change bsVertexSmul 𝒢 hR (q₁ ≫ q₂) v (BSVertexCoset.mk u p) =
      bsVertexSmul 𝒢 hR q₂ v (bsVertexSmul 𝒢 hR q₁ v (BSVertexCoset.mk u p))
    rw [bsVertexSmul_mk 𝒢 hR (q₁ ≫ q₂) v u p hy, bsVertexSmul_mk 𝒢 hR q₁ v u p hy,
      bsVertexSmul_mk 𝒢 hR q₂ v u _ rfl]
    exact BSVertexCoset.mk_eq_iff.mpr ⟨rfl, 𝟙 u, by simp [Category.assoc]⟩
  id_smul w := by
    obtain ⟨v, c⟩ := w; obtain ⟨u, y, p, rfl⟩ := BSVertexCoset.exists_rep c
    refine Sigma.ext rfl (heq_of_eq ?_)
    change bsVertexSmul 𝒢 hR (𝟙 (BSVertexCoset.mk u p).range) v (BSVertexCoset.mk u p) =
      BSVertexCoset.mk u p
    rw [bsVertexSmul_mk 𝒢 hR _ v u p (BSVertexCoset.range_mk u p).symm]
    refine BSVertexCoset.mk_eq_iff.mpr ⟨BSVertexCoset.range_mk u p, 𝟙 u, ?_⟩
    simp [Category.assoc]

/-- Left groupoid graph action of `Pi1Obj 𝒢 hR` on `bassSerreForest 𝒢 hR hO`
(`\label{eq:varphibs}`). -/
noncomputable def bsAction :
    GroupoidGraphAction (Pi1Obj 𝒢 hR) (bassSerreForest 𝒢 hR hO) where
  vertexAction := bsVertexAction 𝒢 hR hO
  momentum_src_eq_tgt f := by
    change ((bassSerreForest 𝒢 hR hO).src f).2.range = ((bassSerreForest 𝒢 hR hO).tgt f).2.range
    rw [bsSrc_range, bsTgt_range]
  smulE q f _ := ⟨f.1, bsEdgeSmul 𝒢 hR q f.1 f.2⟩
  src_smulE q f hf := by
    obtain ⟨e, c⟩ := f; obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
    have hy : y = _ :=
      ((bsSrc_range 𝒢 hR hO ⟨e, BSEdgeCoset.mk z p⟩).trans (BSEdgeCoset.range_mk z p)).symm.trans hf
    change (bassSerreForest 𝒢 hR hO).src ⟨e, bsEdgeSmul 𝒢 hR q e (BSEdgeCoset.mk z p)⟩ =
      ⟨((bassSerreForest 𝒢 hR hO).src ⟨e, BSEdgeCoset.mk z p⟩).1,
        bsVertexSmul 𝒢 hR q ((bassSerreForest 𝒢 hR hO).src ⟨e, BSEdgeCoset.mk z p⟩).1
          ((bassSerreForest 𝒢 hR hO).src ⟨e, BSEdgeCoset.mk z p⟩).2⟩
    rw [bsEdgeSmul_mk 𝒢 hR q e z p hy, bsSrc_mk, bsSrc_mk]
    refine Sigma.ext rfl (heq_of_eq ?_)
    rw [bsVertexSmul_mk 𝒢 hR q (Γ.src e) ((𝒢.αSrc e).obj z) _ hy]
    exact BSVertexCoset.mk_eq_iff.mpr ⟨rfl, 𝟙 _, by simp [Category.assoc]⟩
  comp_smulE q₁ q₂ f hf := by
    obtain ⟨e, c⟩ := f; obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
    have hy : y = _ :=
      ((bsSrc_range 𝒢 hR hO ⟨e, BSEdgeCoset.mk z p⟩).trans (BSEdgeCoset.range_mk z p)).symm.trans hf
    refine Sigma.ext rfl (heq_of_eq ?_)
    change bsEdgeSmul 𝒢 hR (q₁ ≫ q₂) e (BSEdgeCoset.mk z p) =
      bsEdgeSmul 𝒢 hR q₂ e (bsEdgeSmul 𝒢 hR q₁ e (BSEdgeCoset.mk z p))
    rw [bsEdgeSmul_mk 𝒢 hR (q₁ ≫ q₂) e z p hy, bsEdgeSmul_mk 𝒢 hR q₁ e z p hy,
      bsEdgeSmul_mk 𝒢 hR q₂ e z _ rfl]
    exact BSEdgeCoset.mk_eq_iff.mpr ⟨rfl, 𝟙 z, by simp [Category.assoc]⟩
  id_smulE f := by
    obtain ⟨e, c⟩ := f; obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
    have hy : y = (bsVertexAction 𝒢 hR hO).momentum
        ((bassSerreForest 𝒢 hR hO).src ⟨e, BSEdgeCoset.mk z p⟩) :=
      ((bsSrc_range 𝒢 hR hO ⟨e, BSEdgeCoset.mk z p⟩).trans (BSEdgeCoset.range_mk z p)).symm
    refine Sigma.ext rfl (heq_of_eq ?_)
    change bsEdgeSmul 𝒢 hR (𝟙 _) e (BSEdgeCoset.mk z p) = BSEdgeCoset.mk z p
    rw [bsEdgeSmul_mk 𝒢 hR _ e z p hy]
    refine BSEdgeCoset.mk_eq_iff.mpr ⟨hy.symm, 𝟙 z, ?_⟩
    simp [Category.assoc]
  rev_smulE q f hf := by
    obtain ⟨e, c⟩ := f; obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
    have hy : y = _ :=
      ((bsSrc_range 𝒢 hR hO ⟨e, BSEdgeCoset.mk z p⟩).trans (BSEdgeCoset.range_mk z p)).symm.trans hf
    change (bassSerreForest 𝒢 hR hO).rev ⟨e, bsEdgeSmul 𝒢 hR q e (BSEdgeCoset.mk z p)⟩ =
      ⟨((bassSerreForest 𝒢 hR hO).rev ⟨e, BSEdgeCoset.mk z p⟩).1,
        bsEdgeSmul 𝒢 hR q ((bassSerreForest 𝒢 hR hO).rev ⟨e, BSEdgeCoset.mk z p⟩).1
          ((bassSerreForest 𝒢 hR hO).rev ⟨e, BSEdgeCoset.mk z p⟩).2⟩
    rw [bsEdgeSmul_mk 𝒢 hR q e z p hy, bsRev_mk, bsRev_mk]
    refine Sigma.ext rfl (heq_of_eq ?_)
    rw [bsEdgeSmul_mk 𝒢 hR q (Γ.rev e) (𝒢.edgeRevObj e z) _ hy]
    exact BSEdgeCoset.mk_eq_iff.mpr ⟨rfl, 𝟙 _, by simp [Category.assoc]⟩

@[simp] theorem bsAction_momentum (w : (bassSerreForest 𝒢 hR hO).V) :
    (bsAction 𝒢 hR hO).vertexAction.momentum w = w.2.range := by
  unfold bsAction bsVertexAction; rfl

@[simp] theorem bsAction_smul_mk {a b : Pi1Obj 𝒢 hR} (q : a ⟶ b) (v : Γ.V)
    (u : 𝒢.vertexGroupoid v) (p : (𝒢.pi1Vtx hR v).obj u ⟶ a)
    (hw : (bsAction 𝒢 hR hO).vertexAction.momentum
      (⟨v, BSVertexCoset.mk u p⟩ : (bassSerreForest 𝒢 hR hO).V) = a) :
    (bsAction 𝒢 hR hO).vertexAction.smul q
        (⟨v, BSVertexCoset.mk u p⟩ : (bassSerreForest 𝒢 hR hO).V) hw =
      (⟨v, BSVertexCoset.mk u (p ≫ q)⟩ : (bassSerreForest 𝒢 hR hO).V) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change bsVertexSmul 𝒢 hR q v (BSVertexCoset.mk u p) = BSVertexCoset.mk u (p ≫ q)
  rw [bsVertexSmul_mk 𝒢 hR q v u p rfl]
  exact BSVertexCoset.mk_eq_iff.mpr ⟨rfl, 𝟙 u, by simp⟩

@[simp] theorem bsAction_smulE_mk {a b : Pi1Obj 𝒢 hR} (q : a ⟶ b) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (p : absEdgeObj 𝒢 hR orient e z ⟶ a)
    (hf : (bsAction 𝒢 hR hO).vertexAction.momentum
      ((bassSerreForest 𝒢 hR hO).src
        (⟨e, BSEdgeCoset.mk z p⟩ : (bassSerreForest 𝒢 hR hO).E)) = a) :
    (bsAction 𝒢 hR hO).smulE q
        (⟨e, BSEdgeCoset.mk z p⟩ : (bassSerreForest 𝒢 hR hO).E) hf =
      (⟨e, BSEdgeCoset.mk z (p ≫ q)⟩ : (bassSerreForest 𝒢 hR hO).E) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change bsEdgeSmul 𝒢 hR q e (BSEdgeCoset.mk z p) = BSEdgeCoset.mk z (p ≫ q)
  rw [bsEdgeSmul_mk 𝒢 hR q e z p rfl]
  exact BSEdgeCoset.mk_eq_iff.mpr ⟨rfl, 𝟙 z, by simp⟩

@[simp] theorem bsAction_smul_fst {a b : Pi1Obj 𝒢 hR} (q : a ⟶ b)
    (w : (bassSerreForest 𝒢 hR hO).V) (hw : (bsAction 𝒢 hR hO).vertexAction.momentum w = a) :
    ((bsAction 𝒢 hR hO).vertexAction.smul q w hw).1 = w.1 := by
  unfold bsAction bsVertexAction; rfl

@[simp] theorem bsAction_smulE_fst {a b : Pi1Obj 𝒢 hR} (q : a ⟶ b)
    (f : (bassSerreForest 𝒢 hR hO).E)
    (hf : (bsAction 𝒢 hR hO).vertexAction.momentum ((bassSerreForest 𝒢 hR hO).src f) = a) :
    ((bsAction 𝒢 hR hO).smulE q f hf).1 = f.1 := by
  unfold bsAction; rfl

/-- The action of `\pi_1(\mathcal{G}(\Gamma))` on `bassSerreForest` has no edge inversions. -/
theorem bsAction_hasNoInversions : (bsAction 𝒢 hR hO).HasNoInversions := by
  intro a b q f hf heq
  exact Γ.rev_ne f.1 (congrArg Sigma.fst heq.symm)

/-! ### Equations `eq:xedge1` and `eq:xedge2` (L2294–2305) -/

/-- Equation `\label{eq:xedge1}` (origin): along any spanning-tree dart `e ∈ T.darts`, the origin
of the identity edge coset `x \mathcal{H}_{|e|}[e]` is the identity vertex coset
`x \mathcal{G}_{o(e)}[o(e)]`. -/
theorem bsSrc_id_of_mem_tree {e : Γ.E} (he : e ∈ T.darts)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (bassSerreForest 𝒢 hR hO).src ⟨e, BSEdgeCoset.mk z (𝟙 _)⟩ =
      ⟨Γ.src e, BSVertexCoset.mk ((𝒢.αSrc e).obj z)
        (eqToHom (show (𝒢.pi1Vtx hR (Γ.src e)).obj ((𝒢.αSrc e).obj z) =
            absEdgeObj 𝒢 hR orient e z by
          by_cases ho : e ∈ orient
          · rw [absEdgeObj_of_mem 𝒢 hR ho]
            exact congrArg Pi1Obj.mk (𝒢.rootObj_α_eq_αSrc hR he z).symm
          · rw [absEdgeObj_of_not_mem 𝒢 hR ho]))⟩ := by
  rw [bsSrc_mk, Category.comp_id]
  by_cases ho : e ∈ orient
  · rw [srcToAbsEdge_of_mem 𝒢 hR ho, 𝒢.pi1Edge_r1 hR he z, eqToHom_trans]
  · rw [srcToAbsEdge_of_not_mem 𝒢 hR ho]

/-- Equation `\label{eq:xedge1}` (terminus): along any spanning-tree dart `e ∈ T.darts`, the
terminus of the identity edge coset `x \mathcal{H}_{|e|}[e]` is the identity vertex coset
`x \mathcal{G}_{t(e)}[t(e)]`. -/
theorem bsTgt_id_of_mem_tree {e : Γ.E} (he : e ∈ T.darts)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (bassSerreForest 𝒢 hR hO).tgt ⟨e, BSEdgeCoset.mk z (𝟙 _)⟩ =
      ⟨Γ.tgt e, BSVertexCoset.mk ((𝒢.α e).obj z)
        (eqToHom (show (𝒢.pi1Vtx hR (Γ.tgt e)).obj ((𝒢.α e).obj z) =
            absEdgeObj 𝒢 hR orient e z by
          by_cases ho : e ∈ orient
          · rw [absEdgeObj_of_mem 𝒢 hR ho]
          · rw [absEdgeObj_of_not_mem 𝒢 hR ho]
            exact congrArg Pi1Obj.mk (𝒢.rootObj_α_eq_αSrc hR he z)))⟩ := by
  rw [bsTgt_mk, Category.comp_id]
  by_cases ho : e ∈ orient
  · rw [tgtToAbsEdge_of_mem 𝒢 hR ho]
  · rw [tgtToAbsEdge_of_not_mem 𝒢 hR ho, 𝒢.pi1Edge_r1 hR he z, Groupoid.inv_eq_inv, inv_eqToHom,
      eqToHom_trans]

/-- Equation `\label{eq:xedge2}` (origin): for any positively oriented dart `e ∈ orient` (in
particular `e ∈ orient \ T.darts`), the origin of `x \mathcal{H}_{|e|}[e]` is
`x e \mathcal{G}_{o(e)}[o(e)]`. -/
theorem bsSrc_id_of_mem_orient {e : Γ.E} (he : e ∈ orient)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (bassSerreForest 𝒢 hR hO).src ⟨e, BSEdgeCoset.mk z (𝟙 _)⟩ =
      ⟨Γ.src e, BSVertexCoset.mk ((𝒢.αSrc e).obj z)
        (𝒢.pi1Edge hR e z ≫ eqToHom (absEdgeObj_of_mem 𝒢 hR he z).symm)⟩ := by
  rw [bsSrc_mk_of_mem 𝒢 hR hO he, Category.comp_id]

/-- Equation `\label{eq:xedge2}` (terminus): for any positively oriented dart `e ∈ orient`, the
terminus of `x \mathcal{H}_{|e|}[e]` is `x \mathcal{G}_{t(e)}[t(e)]`. -/
theorem bsTgt_id_of_mem_orient {e : Γ.E} (he : e ∈ orient)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (bassSerreForest 𝒢 hR hO).tgt ⟨e, BSEdgeCoset.mk z (𝟙 _)⟩ =
      ⟨Γ.tgt e, BSVertexCoset.mk ((𝒢.α e).obj z)
        (eqToHom (absEdgeObj_of_mem 𝒢 hR he z).symm)⟩ := by
  rw [bsTgt_mk_of_mem 𝒢 hR hO he, Category.comp_id]

/-! ### Orbit Representatives, Stabilizers, and Star Bijection at Identity Cosets -/

/-- Every vertex coset `⟨v, BSVertexCoset.mk u p⟩` is the `p`-translate of the identity vertex
coset `⟨v, BSVertexCoset.mk u (𝟙 _)⟩`. -/
theorem bsVertex_eq_smul_id (v : Γ.V) (u : 𝒢.vertexGroupoid v) {y : Pi1Obj 𝒢 hR}
    (p : (𝒢.pi1Vtx hR v).obj u ⟶ y) :
    (⟨v, BSVertexCoset.mk u p⟩ : (bassSerreForest 𝒢 hR hO).V) =
      (bsAction 𝒢 hR hO).vertexAction.smul p
        (⟨v, BSVertexCoset.mk u (𝟙 _)⟩ : (bassSerreForest 𝒢 hR hO).V)
        ((bsAction_momentum 𝒢 hR hO _).trans (BSVertexCoset.range_mk _ _)) := by
  rw [bsAction_smul_mk, Category.id_comp]

/-- Every vertex `w` of `bassSerreForest` is a translate of an identity vertex coset at `w.1`. -/
theorem exists_bsVertex_eq_smul_id (w : (bassSerreForest 𝒢 hR hO).V) :
    ∃ (u : 𝒢.vertexGroupoid w.1) (p : (𝒢.pi1Vtx hR w.1).obj u ⟶ w.2.range),
      w = (bsAction 𝒢 hR hO).vertexAction.smul p
        (⟨w.1, BSVertexCoset.mk u (𝟙 _)⟩ : (bassSerreForest 𝒢 hR hO).V)
        ((bsAction_momentum 𝒢 hR hO _).trans (BSVertexCoset.range_mk _ _)) := by
  obtain ⟨v, c⟩ := w
  obtain ⟨u, y, p, rfl⟩ := BSVertexCoset.exists_rep c
  exact ⟨u, p, bsVertex_eq_smul_id 𝒢 hR hO v u p⟩

/-- Characterization of morphisms sending one identity vertex coset at `v` to another:
`q • ⟨v, u 𝒢_v⟩ = ⟨v, u' 𝒢_v⟩` iff `q` is the image of an arrow `g : u ⟶ u'` in `𝒢_v`. -/
theorem bsAction_smul_id_eq_id_iff (v : Γ.V) (u₁ u₂ : 𝒢.vertexGroupoid v)
    (q : (𝒢.pi1Vtx hR v).obj u₁ ⟶ (𝒢.pi1Vtx hR v).obj u₂) :
    (bsAction 𝒢 hR hO).vertexAction.smul q
          (⟨v, BSVertexCoset.mk u₁ (𝟙 _)⟩ : (bassSerreForest 𝒢 hR hO).V)
          ((bsAction_momentum 𝒢 hR hO _).trans (BSVertexCoset.range_mk _ _)) =
        (⟨v, BSVertexCoset.mk u₂ (𝟙 _)⟩ : (bassSerreForest 𝒢 hR hO).V) ↔
      ∃ g : u₁ ⟶ u₂, (𝒢.pi1Vtx hR v).map g = q := by
  rw [bsAction_smul_mk, Category.id_comp]
  constructor
  · intro h
    have hc : (BSVertexCoset.mk u₁ q : BSVertexCoset 𝒢 hR v) = BSVertexCoset.mk u₂ (𝟙 _) :=
      eq_of_heq (Sigma.mk.inj h).2
    obtain ⟨_, g, hg⟩ := BSVertexCoset.mk_eq_iff.mp hc
    exact ⟨g, by simpa using hg⟩
  · rintro ⟨g, rfl⟩
    exact Sigma.ext rfl (heq_of_eq (BSVertexCoset.mk_eq_iff.mpr ⟨rfl, g, by simp⟩))

/-- Stabilizer of an identity vertex coset `⟨v, BSVertexCoset.mk u (𝟙 _)⟩` in `Pi1Obj 𝒢 hR`:
`q • ⟨v, u 𝒢_v⟩ = ⟨v, u 𝒢_v⟩` iff `q = (𝒢.pi1Vtx hR v).map g` for some `g : u ⟶ u`. -/
theorem bsAction_vertex_stab_iff (v : Γ.V) (u : 𝒢.vertexGroupoid v)
    (q : (𝒢.pi1Vtx hR v).obj u ⟶ (𝒢.pi1Vtx hR v).obj u) :
    (bsAction 𝒢 hR hO).vertexAction.smul q
          (⟨v, BSVertexCoset.mk u (𝟙 _)⟩ : (bassSerreForest 𝒢 hR hO).V)
          ((bsAction_momentum 𝒢 hR hO _).trans (BSVertexCoset.range_mk _ _)) =
        (⟨v, BSVertexCoset.mk u (𝟙 _)⟩ : (bassSerreForest 𝒢 hR hO).V) ↔
      ∃ g : u ⟶ u, (𝒢.pi1Vtx hR v).map g = q :=
  bsAction_smul_id_eq_id_iff 𝒢 hR hO v u u q

/-- Characterization of morphisms sending one identity edge coset at `e` to another:
`q • ⟨e, z ℋ_{|e|}⟩ = ⟨e, z' ℋ_{|e|}⟩` iff `q = absEdgeMap 𝒢 hR orient e h` for some
`h : z ⟶ z'`. -/
theorem bsAction_smulE_id_eq_id_iff (e : Γ.E)
    (z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
    (q : absEdgeObj 𝒢 hR orient e z₁ ⟶ absEdgeObj 𝒢 hR orient e z₂) :
    (bsAction 𝒢 hR hO).smulE q
          (⟨e, BSEdgeCoset.mk z₁ (𝟙 _)⟩ : (bassSerreForest 𝒢 hR hO).E)
          ((bsAction_momentum 𝒢 hR hO _).trans
            ((bsSrc_range 𝒢 hR hO _).trans (BSEdgeCoset.range_mk _ _))) =
        (⟨e, BSEdgeCoset.mk z₂ (𝟙 _)⟩ : (bassSerreForest 𝒢 hR hO).E) ↔
      ∃ h : z₁ ⟶ z₂, absEdgeMap 𝒢 hR orient e h = q := by
  rw [bsAction_smulE_mk, Category.id_comp]
  constructor
  · intro h
    have hc : (BSEdgeCoset.mk z₁ q : BSEdgeCoset 𝒢 hR orient e) = BSEdgeCoset.mk z₂ (𝟙 _) :=
      eq_of_heq (Sigma.mk.inj h).2
    obtain ⟨_, k, hk⟩ := BSEdgeCoset.mk_eq_iff.mp hc
    exact ⟨k, by simpa using hk⟩
  · rintro ⟨k, rfl⟩
    exact Sigma.ext rfl (heq_of_eq (BSEdgeCoset.mk_eq_iff.mpr ⟨rfl, k, by simp⟩))

/-- Canonical dart in `star (bassSerreForest 𝒢 hR hO) ⟨v, BSVertexCoset.mk u (𝟙 _)⟩` associated
to a dart `e ∈ star Γ v` (`he : Γ.tgt e = v`), an edge object `z`, and a vertex morphism
`g : (𝒢.α e).obj z ⟶ Equiv.cast (congrArg 𝒢.vertexGroupoid he.symm) u`. -/
noncomputable def bsStarDart (v : Γ.V) (u : 𝒢.vertexGroupoid v) (e : Γ.E) (he : Γ.tgt e = v)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
    (g : (𝒢.α e).obj z ⟶ Equiv.cast (congrArg 𝒢.vertexGroupoid he.symm) u) :
    (bassSerreForest 𝒢 hR hO).E :=
  ⟨e, BSEdgeCoset.mk z (Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e z) ≫
    (𝒢.pi1Vtx hR (Γ.tgt e)).map g ≫
      eqToHom (show (𝒢.pi1Vtx hR (Γ.tgt e)).obj (Equiv.cast (congrArg 𝒢.vertexGroupoid he.symm) u) =
        (𝒢.pi1Vtx hR v).obj u by subst he; rfl))⟩

/-- `bsStarDart` always lands in `star (bassSerreForest 𝒢 hR hO) ⟨v, BSVertexCoset.mk u (𝟙 _)⟩`.
-/
theorem bsStarDart_mem_star (v : Γ.V) (u : 𝒢.vertexGroupoid v) (e : Γ.E) (he : Γ.tgt e = v)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
    (g : (𝒢.α e).obj z ⟶ Equiv.cast (congrArg 𝒢.vertexGroupoid he.symm) u) :
    bsStarDart 𝒢 hR hO v u e he z g ∈
      star (bassSerreForest 𝒢 hR hO) ⟨v, BSVertexCoset.mk u (𝟙 _)⟩ := by
  subst he
  change (bassSerreForest 𝒢 hR hO).tgt (bsStarDart 𝒢 hR hO (Γ.tgt e) u e rfl z g) = _
  dsimp only [bsStarDart]
  rw [bsTgt_mk, ← Category.assoc, Groupoid.comp_inv, Category.id_comp]
  refine Sigma.ext rfl (heq_of_eq (BSVertexCoset.mk_eq_iff.mpr ⟨rfl, g, ?_⟩))
  have haux : ∀ (h1 h2 : (𝒢.pi1Vtx hR (Γ.tgt e)).obj u = (𝒢.pi1Vtx hR (Γ.tgt e)).obj u),
      (𝒢.pi1Vtx hR (Γ.tgt e)).map g ≫ 𝟙 _ =
        ((𝒢.pi1Vtx hR (Γ.tgt e)).map g ≫ eqToHom h1) ≫ eqToHom h2 := by
    intro h1 h2; simp
  exact haux _ _

/-- Every dart in `star (bassSerreForest 𝒢 hR hO) ⟨v, BSVertexCoset.mk u (𝟙 _)⟩` has underlying
dart `f.1 ∈ star Γ v` and equals `bsStarDart` for some `(z, g)`. -/
theorem exists_bsStarDart_of_mem_star (v : Γ.V) (u : 𝒢.vertexGroupoid v)
    {f : (bassSerreForest 𝒢 hR hO).E}
    (hf : f ∈ star (bassSerreForest 𝒢 hR hO) ⟨v, BSVertexCoset.mk u (𝟙 _)⟩) :
    ∃ (he : Γ.tgt f.1 = v) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge f.1))
      (g : (𝒢.α f.1).obj z ⟶ Equiv.cast (congrArg 𝒢.vertexGroupoid he.symm) u),
      f = bsStarDart 𝒢 hR hO v u f.1 he z g := by
  obtain ⟨e, c⟩ := f
  obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
  have htgt : (bassSerreForest 𝒢 hR hO).tgt ⟨e, BSEdgeCoset.mk z p⟩ =
      ⟨v, BSVertexCoset.mk u (𝟙 _)⟩ := hf
  rw [bsTgt_mk] at htgt
  have he : Γ.tgt e = v := congrArg Sigma.fst htgt
  subst he
  have hc : (BSVertexCoset.mk ((𝒢.α e).obj z) (tgtToAbsEdge 𝒢 hR orient e z ≫ p) :
      BSVertexCoset 𝒢 hR (Γ.tgt e)) = BSVertexCoset.mk u (𝟙 _) :=
    eq_of_heq (Sigma.mk.inj htgt).2
  obtain ⟨ht, g, hg⟩ := BSVertexCoset.mk_eq_iff.mp hc
  refine ⟨rfl, z, g, ?_⟩
  dsimp only [bsStarDart]
  refine Sigma.ext rfl (heq_of_eq (BSEdgeCoset.mk_eq_iff.mpr ⟨ht, 𝟙 z, ?_⟩))
  have hg' : (𝒢.pi1Vtx hR (Γ.tgt e)).map g =
      tgtToAbsEdge 𝒢 hR orient e z ≫ p ≫ eqToHom ht := by
    simpa [Category.assoc] using hg
  have hrhs : Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e z) ≫
      (𝒢.pi1Vtx hR (Γ.tgt e)).map g ≫ eqToHom rfl = p ≫ eqToHom ht := by
    rw [eqToHom_refl, Category.comp_id, hg', ← Category.assoc, Groupoid.inv_comp,
      Category.id_comp]
  exact (congrArg (· ≫ _) (absEdgeMap_id 𝒢 hR orient e z)).trans
    ((Category.id_comp _).trans hrhs)

/-- Exact equality criterion for `bsStarDart` on a fixed dart `e ∈ star Γ v`: two darts coincide
iff their representatives differ by an arrow of `\mathrm{im}(\alpha_e)`. -/
theorem bsStarDart_eq_iff (v : Γ.V) (u : 𝒢.vertexGroupoid v) (e : Γ.E) (he : Γ.tgt e = v)
    (z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
    (g₁ : (𝒢.α e).obj z₁ ⟶ Equiv.cast (congrArg 𝒢.vertexGroupoid he.symm) u)
    (g₂ : (𝒢.α e).obj z₂ ⟶ Equiv.cast (congrArg 𝒢.vertexGroupoid he.symm) u) :
    bsStarDart 𝒢 hR hO v u e he z₁ g₁ = bsStarDart 𝒢 hR hO v u e he z₂ g₂ ↔
      ∃ h : z₁ ⟶ z₂, (𝒢.α e).map h ≫ g₂ = g₁ := by
  subst he
  dsimp only [bsStarDart]
  constructor
  · intro heq
    have hc : (BSEdgeCoset.mk z₁ (Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e z₁) ≫
        (𝒢.pi1Vtx hR (Γ.tgt e)).map g₁ ≫ eqToHom rfl) : BSEdgeCoset 𝒢 hR orient e) =
        BSEdgeCoset.mk z₂ (Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e z₂) ≫
          (𝒢.pi1Vtx hR (Γ.tgt e)).map g₂ ≫ eqToHom rfl) :=
      eq_of_heq (Sigma.mk.inj heq).2
    obtain ⟨_, h, hh⟩ := BSEdgeCoset.mk_eq_iff.mp hc
    refine ⟨h, (𝒢.pi1Vtx hR (Γ.tgt e)).map_injective ?_⟩
    simp only [eqToHom_refl, Category.comp_id] at hh
    have hmul := tgtToAbsEdge 𝒢 hR orient e z₁ ≫= hh
    rw [← Category.assoc (tgtToAbsEdge 𝒢 hR orient e z₁),
      ← tgtToAbsEdge_natural 𝒢 hR orient e h, Category.assoc,
      ← Category.assoc (tgtToAbsEdge _ _ _ _ z₂), Groupoid.comp_inv, Category.id_comp,
      ← Category.assoc, Groupoid.comp_inv, Category.id_comp] at hmul
    rw [(𝒢.pi1Vtx hR (Γ.tgt e)).map_comp]
    exact hmul
  · rintro ⟨h, hh⟩
    refine Sigma.ext rfl (heq_of_eq (BSEdgeCoset.mk_eq_iff.mpr ⟨rfl, h, ?_⟩))
    have hnat : absEdgeMap 𝒢 hR orient e h ≫ Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e z₂) =
        Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e z₁) ≫
          (𝒢.pi1Vtx hR (Γ.tgt e)).map ((𝒢.α e).map h) := by
      have h1 := Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e z₁) ≫=
        (tgtToAbsEdge_natural 𝒢 hR orient e h).symm =≫
        Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e z₂)
      simpa [Category.assoc] using h1
    have hcomp : (𝒢.pi1Vtx hR (Γ.tgt e)).map ((𝒢.α e).map h) ≫
        (𝒢.pi1Vtx hR (Γ.tgt e)).map g₂ = (𝒢.pi1Vtx hR (Γ.tgt e)).map g₁ :=
      ((𝒢.pi1Vtx hR (Γ.tgt e)).map_comp ((𝒢.α e).map h) g₂).symm.trans
        (congrArg (𝒢.pi1Vtx hR (Γ.tgt e)).map hh)
    have hstep : absEdgeMap 𝒢 hR orient e h ≫
        Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e z₂) ≫
        (𝒢.pi1Vtx hR (Γ.tgt e)).map g₂ =
        Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e z₁) ≫ (𝒢.pi1Vtx hR (Γ.tgt e)).map g₁ := by
      rw [← Category.assoc, hnat, Category.assoc, hcomp]
    have hclean : ∀ {a b : Pi1Obj 𝒢 hR} (k : a ⟶ b), k ≫ eqToHom rfl = k :=
      fun k ↦ (congrArg (k ≫ ·) (eqToHom_refl _ rfl)).trans (Category.comp_id k)
    exact (congrArg (absEdgeMap 𝒢 hR orient e h ≫ Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e z₂) ≫ ·)
      (hclean _)).trans <|
      hstep.trans <|
        (congrArg (Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e z₁) ≫ ·) (hclean _).symm).trans
          (hclean _).symm

/-- Representative of a coset in `u \mathcal{G}_v / \mathrm{im}(\alpha_e)` for `e ∈ star Γ v`. -/
structure BSStarRep (v : Γ.V) (u : 𝒢.vertexGroupoid v) (e : Γ.E) (he : Γ.tgt e = v) where
  /-- Base object in the edge groupoid `\mathcal{G}_{[e]}`. -/
  base : 𝒢.edgeGroupoid (Γ.toGeomEdge e)
  /-- Morphism in `\mathcal{G}_{t(e)}` from `\alpha_e(base)` to `u`. -/
  hom : (𝒢.α e).obj base ⟶ Equiv.cast (congrArg 𝒢.vertexGroupoid he.symm) u

/-- Coset equivalence relation on `BSStarRep 𝒢 v u e he` modulo `\mathrm{im}(\alpha_e)`. -/
def BSStarSetoid (v : Γ.V) (u : 𝒢.vertexGroupoid v) (e : Γ.E) (he : Γ.tgt e = v) :
    Setoid (BSStarRep 𝒢 v u e he) where
  r a b := ∃ h : a.base ⟶ b.base, (𝒢.α e).map h ≫ b.hom = a.hom
  iseqv :=
    { refl := fun a ↦ ⟨𝟙 a.base, by rw [(𝒢.α e).map_id, Category.id_comp]⟩
      symm := by
        rintro a b ⟨h, hh⟩
        refine ⟨Groupoid.inv h, ?_⟩
        rw [← hh, ← Category.assoc, ← (𝒢.α e).map_comp, Groupoid.inv_comp, (𝒢.α e).map_id,
          Category.id_comp]
      trans := by
        rintro a b c ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
        refine ⟨h₁ ≫ h₂, ?_⟩
        rw [(𝒢.α e).map_comp, Category.assoc, hh₂, hh₁] }

/-- Canonical star bijection
`\bigsqcup_{e \in \mathrm{st}_\Gamma(v)} u \mathcal{G}_v / \mathrm{im}(\alpha_e) \simeq
\mathrm{st}_{X_{\mathcal{G}(\Gamma)}}(u \mathcal{G}_v[v])` used in Theorem `\label{thm:structure}`.
-/
noncomputable def bsStarEquiv (v : Γ.V) (u : 𝒢.vertexGroupoid v) :
    (Σ e : star Γ v, _root_.Quotient (BSStarSetoid 𝒢 v u e.1 e.2)) ≃
      star (bassSerreForest 𝒢 hR hO) ⟨v, BSVertexCoset.mk u (𝟙 _)⟩ :=
  Equiv.ofBijective
    (fun ⟨⟨e, he⟩, q⟩ ↦ _root_.Quotient.liftOn q
      (fun a ↦ ⟨bsStarDart 𝒢 hR hO v u e he a.base a.hom,
        bsStarDart_mem_star 𝒢 hR hO v u e he a.base a.hom⟩)
      (fun a b h ↦ Subtype.ext ((bsStarDart_eq_iff 𝒢 hR hO v u e he a.base b.base a.hom b.hom).mpr
        h)))
    ⟨by
      rintro ⟨⟨e₁, he₁⟩, q₁⟩ ⟨⟨e₂, he₂⟩, q₂⟩ hval
      obtain ⟨a₁, rfl⟩ := _root_.Quotient.exists_rep q₁
      obtain ⟨a₂, rfl⟩ := _root_.Quotient.exists_rep q₂
      have hd : bsStarDart 𝒢 hR hO v u e₁ he₁ a₁.base a₁.hom =
          bsStarDart 𝒢 hR hO v u e₂ he₂ a₂.base a₂.hom := congrArg Subtype.val hval
      have heq : e₁ = e₂ := congrArg Sigma.fst hd
      subst heq
      refine Sigma.ext rfl (heq_of_eq (_root_.Quotient.sound ?_))
      exact (bsStarDart_eq_iff 𝒢 hR hO v u e₁ he₁ a₁.base a₂.base a₁.hom a₂.hom).mp hd,
    by
      rintro ⟨f, hf⟩
      obtain ⟨he, z, g, hfeq⟩ := exists_bsStarDart_of_mem_star 𝒢 hR hO v u hf
      exact ⟨⟨⟨f.1, he⟩, _root_.Quotient.mk (BSStarSetoid 𝒢 v u f.1 he) ⟨z, g⟩⟩,
        Subtype.ext hfeq.symm⟩⟩

@[simp] theorem bsStarEquiv_apply_mk (v : Γ.V) (u : 𝒢.vertexGroupoid v)
    (e : Γ.E) (he : e ∈ star Γ v) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
    (g : (𝒢.α e).obj z ⟶ Equiv.cast (congrArg 𝒢.vertexGroupoid he.symm) u) :
    (bsStarEquiv 𝒢 hR hO v u ⟨⟨e, he⟩, _root_.Quotient.mk (BSStarSetoid 𝒢 v u e he) ⟨z, g⟩⟩).1 =
      bsStarDart 𝒢 hR hO v u e he z g := by
  unfold bsStarEquiv; rfl

end BSAction

end Papers.arxiv_2107_09576

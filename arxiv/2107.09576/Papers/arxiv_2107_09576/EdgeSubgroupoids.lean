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

public import Papers.arxiv_2107_09576.FundamentalGroupoid

/-!
# Oriented Edge Subgroupoids and Conjugation Identities

Formalization of the orientation and edge-subgroupoid preliminaries of Section 6.2 of
dal Verme and Weigel, *Bass-Serre theory for groupoids* (`arXiv:2107.09576v2`), for an arbitrary
rooted graph of groupoids `(\mathcal{G}(\Gamma), T, r)` and orientation `\Gamma_+^1`:

* `absEdge`, `epsNat`, `isOrientation_compl` (`\label{eq:eps}`)
* `pi1VtxSubgroupoid`, `pi1EdgeSubgroupoid`, `pi1AbsEdgeSubgroupoid`, `absEdgeObj`, `absEdgeMap`,
  `srcToAbsEdge`, `tgtToAbsEdge`, and `pi1Edge_comp_tgtToAbsEdge`
* Remark `\label{rem:welldef}` parts (a)–(c)

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

universe u v w w' x x'

namespace Papers.arxiv_2107_09576

open scoped Papers.arxiv_2107_09576

open CategoryTheory TauCeti

/-! ## 1. Orientation, `|e|`, `\varepsilon(e)`, and Edge Subgroupoids -/

section Orientation

variable {Γ : TauCeti.SerreGraph.{u, v}}

/-- The oriented representative `|e|` of the geometric edge `{e, \bar{e}}` in an orientation
`orient`, defined by `|e| = e` if `e ∈ orient` and `|e| = Γ.rev e` otherwise. -/
noncomputable def absEdge (Γ : TauCeti.SerreGraph.{u, v}) (orient : Set Γ.E) (e : Γ.E) : Γ.E :=
  @ite _ (e ∈ orient) (Classical.propDecidable _) e (Γ.rev e)

@[simp] theorem absEdge_of_mem {orient : Set Γ.E} {e : Γ.E} (he : e ∈ orient) :
    absEdge Γ orient e = e := by
  classical unfold absEdge; exact ite_eq_left_iff.mpr fun h ↦ absurd he h

@[simp] theorem absEdge_of_not_mem {orient : Set Γ.E} {e : Γ.E} (he : e ∉ orient) :
    absEdge Γ orient e = Γ.rev e := by
  classical unfold absEdge; exact ite_eq_right_iff.mpr fun h ↦ absurd h he

/-- `|e|` always belongs to the chosen orientation `orient`. -/
theorem absEdge_mem_orient {orient : Set Γ.E} (hO : Γ.IsOrientation orient) (e : Γ.E) :
    absEdge Γ orient e ∈ orient := by
  by_cases he : e ∈ orient
  · rwa [absEdge_of_mem he]
  · rw [absEdge_of_not_mem he]; exact (SerreGraph.IsOrientation.mem_rev_iff Γ hO e).mpr he

/-- `|\bar{e}| = |e|` for any orientation `orient`. -/
@[simp] theorem absEdge_rev {orient : Set Γ.E} (hO : Γ.IsOrientation orient) (e : Γ.E) :
    absEdge Γ orient (Γ.rev e) = absEdge Γ orient e := by
  by_cases he : e ∈ orient
  · have hrev : Γ.rev e ∉ orient := SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO e he
    rw [absEdge_of_mem he, absEdge_of_not_mem hrev, Γ.rev_rev]
  · have hrev : Γ.rev e ∈ orient := (SerreGraph.IsOrientation.mem_rev_iff Γ hO e).mpr he
    rw [absEdge_of_not_mem he, absEdge_of_mem hrev]

@[simp] theorem absEdge_toGeomEdge (orient : Set Γ.E) (e : Γ.E) :
    Γ.toGeomEdge (absEdge Γ orient e) = Γ.toGeomEdge e := by
  by_cases he : e ∈ orient
  · rw [absEdge_of_mem he]
  · rw [absEdge_of_not_mem he, Γ.toGeomEdge_rev]

/-- The complement of an orientation of `Γ` is again an orientation of `Γ`. -/
theorem isOrientation_compl {orient : Set Γ.E} (hO : Γ.IsOrientation orient) :
    Γ.IsOrientation orientᶜ := by
  rw [SerreGraph.isOrientation_iff]
  intro e
  simp only [Set.mem_compl_iff, not_not]
  exact (SerreGraph.IsOrientation.mem_rev_iff Γ hO e).symm

/-- Orientation sign `\varepsilon(e) ∈ {0, 1}` (`\label{eq:eps}`): `0` if `e ∈ orient` and `1`
otherwise. -/
noncomputable def epsNat {Γ : TauCeti.SerreGraph.{u, v}} (orient : Set Γ.E) (e : Γ.E) : ℕ :=
  @ite _ (e ∈ orient) (Classical.propDecidable _) 0 1

@[simp] theorem epsNat_of_mem {orient : Set Γ.E} {e : Γ.E} (he : e ∈ orient) :
    epsNat orient e = 0 := by
  classical unfold epsNat; exact ite_eq_left_iff.mpr fun h ↦ absurd he h

@[simp] theorem epsNat_of_not_mem {orient : Set Γ.E} {e : Γ.E} (he : e ∉ orient) :
    epsNat orient e = 1 := by
  classical unfold epsNat; exact ite_eq_right_iff.mpr fun h ↦ absurd h he

/-- `\varepsilon(\bar{e}) = 1 - \varepsilon(e)` for any orientation `orient`. -/
theorem epsNat_rev {orient : Set Γ.E} (hO : Γ.IsOrientation orient) (e : Γ.E) :
    epsNat orient (Γ.rev e) = 1 - epsNat orient e := by
  by_cases he : e ∈ orient
  · rw [epsNat_of_mem he, epsNat_of_not_mem (SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO e he)]
  · rw [epsNat_of_not_mem he, epsNat_of_mem ((SerreGraph.IsOrientation.mem_rev_iff Γ hO e).mpr he)]

end Orientation

section Subgroupoids

variable {Γ : TauCeti.SerreGraph.{u, v}} (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)
variable {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r)

/-- Object injectivity of the canonical vertex inclusion `𝒢.pi1Vtx hR v`. -/
theorem pi1Vtx_obj_injective (v : Γ.V) : Function.Injective (𝒢.pi1Vtx hR v).obj :=
  ((totalMap_injective_iff_obj_injective_and_faithful (𝒢.pi1Vtx hR v)).mp
    (𝒢.pi1Vtx_totalMap_injective hR v)).1

/-- Faithfulness of the canonical vertex inclusion `𝒢.pi1Vtx hR v`. -/
instance instFaithfulPi1Vtx (v : Γ.V) : (𝒢.pi1Vtx hR v).Faithful :=
  ((totalMap_injective_iff_obj_injective_and_faithful (𝒢.pi1Vtx hR v)).mp
    (𝒢.pi1Vtx_totalMap_injective hR v)).2

/-- The vertex subgroupoid `\mathcal{G}_v \le \pi_1(\mathcal{G}(\Gamma), T, r)`. -/
noncomputable def pi1VtxSubgroupoid (v : Γ.V) : Subgroupoid (Pi1Obj 𝒢 hR) :=
  Subgroupoid.im (𝒢.pi1Vtx hR v) (pi1Vtx_obj_injective 𝒢 hR v)

theorem pi1VtxSubgroupoid_def (v : Γ.V) :
    pi1VtxSubgroupoid 𝒢 hR v = Subgroupoid.im (𝒢.pi1Vtx hR v) (pi1Vtx_obj_injective 𝒢 hR v) := by
  unfold pi1VtxSubgroupoid; rfl

/-- Object injectivity of `𝒢.α e ⋙ 𝒢.pi1Vtx hR (Γ.tgt e)`. -/
theorem pi1Edge_obj_injective (e : Γ.E) :
    Function.Injective (𝒢.α e ⋙ 𝒢.pi1Vtx hR (Γ.tgt e)).obj :=
  (pi1Vtx_obj_injective 𝒢 hR (Γ.tgt e)).comp (𝒢.α_obj_injective e)

/-- The edge subgroupoid `\mathcal{H}_e = \alpha_e(\mathcal{G}_e) \le \pi_1(\mathcal{G}(\Gamma))`.
-/
noncomputable def pi1EdgeSubgroupoid (e : Γ.E) : Subgroupoid (Pi1Obj 𝒢 hR) :=
  Subgroupoid.im (𝒢.α e ⋙ 𝒢.pi1Vtx hR (Γ.tgt e)) (pi1Edge_obj_injective 𝒢 hR e)

theorem pi1EdgeSubgroupoid_def (e : Γ.E) :
    pi1EdgeSubgroupoid 𝒢 hR e =
      Subgroupoid.im (𝒢.α e ⋙ 𝒢.pi1Vtx hR (Γ.tgt e)) (pi1Edge_obj_injective 𝒢 hR e) := by
  unfold pi1EdgeSubgroupoid; rfl

/-- The oriented edge subgroupoid `\mathcal{H}_{|e|} \le \pi_1(\mathcal{G}(\Gamma))`. -/
noncomputable def pi1AbsEdgeSubgroupoid (orient : Set Γ.E) (e : Γ.E) :
    Subgroupoid (Pi1Obj 𝒢 hR) :=
  pi1EdgeSubgroupoid 𝒢 hR (absEdge Γ orient e)

theorem pi1AbsEdgeSubgroupoid_def (orient : Set Γ.E) (e : Γ.E) :
    pi1AbsEdgeSubgroupoid 𝒢 hR orient e = pi1EdgeSubgroupoid 𝒢 hR (absEdge Γ orient e) := by
  unfold pi1AbsEdgeSubgroupoid; rfl

@[simp] theorem pi1AbsEdgeSubgroupoid_rev {orient : Set Γ.E} (hO : Γ.IsOrientation orient)
    (e : Γ.E) :
    pi1AbsEdgeSubgroupoid 𝒢 hR orient (Γ.rev e) = pi1AbsEdgeSubgroupoid 𝒢 hR orient e := by
  rw [pi1AbsEdgeSubgroupoid_def, pi1AbsEdgeSubgroupoid_def, absEdge_rev hO]

/-- Every edge subgroupoid `\mathcal{H}_e` is contained in the terminus vertex subgroupoid
`\mathcal{G}_{t(e)}`. -/
theorem pi1EdgeSubgroupoid_le_vtx (e : Γ.E) :
    pi1EdgeSubgroupoid 𝒢 hR e ≤ pi1VtxSubgroupoid 𝒢 hR (Γ.tgt e) := by
  rintro ⟨a, b, f⟩ hf
  obtain ⟨z₁, z₂, h, ha, hb, rfl⟩ :=
    (Subgroupoid.mem_im_iff (𝒢.α e ⋙ 𝒢.pi1Vtx hR (Γ.tgt e)) (pi1Edge_obj_injective 𝒢 hR e) f).mp hf
  exact (Subgroupoid.mem_im_iff (𝒢.pi1Vtx hR (Γ.tgt e)) (pi1Vtx_obj_injective 𝒢 hR (Γ.tgt e))
    _).mpr ⟨(𝒢.α e).obj z₁, (𝒢.α e).obj z₂, (𝒢.α e).map h, ha, hb, rfl⟩

/-- Canonical base object in `Pi1Obj 𝒢 hR` of `z : 𝒢.edgeGroupoid [e]` inside `\mathcal{H}_{|e|}`:
`(𝒢.pi1Vtx hR (Γ.tgt e)).obj ((𝒢.α e).obj z)` if `e ∈ orient`, and
`(𝒢.pi1Vtx hR (Γ.src e)).obj ((𝒢.αSrc e).obj z)` otherwise. -/
noncomputable def absEdgeObj (orient : Set Γ.E) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) : Pi1Obj 𝒢 hR :=
  @ite _ (e ∈ orient) (Classical.propDecidable _)
    ((𝒢.pi1Vtx hR (Γ.tgt e)).obj ((𝒢.α e).obj z))
    ((𝒢.pi1Vtx hR (Γ.src e)).obj ((𝒢.αSrc e).obj z))

@[simp] theorem absEdgeObj_of_mem {orient : Set Γ.E} {e : Γ.E} (he : e ∈ orient)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    absEdgeObj 𝒢 hR orient e z = (𝒢.pi1Vtx hR (Γ.tgt e)).obj ((𝒢.α e).obj z) := by
  classical unfold absEdgeObj; exact ite_eq_left_iff.mpr fun h ↦ absurd he h

@[simp] theorem absEdgeObj_of_not_mem {orient : Set Γ.E} {e : Γ.E} (he : e ∉ orient)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    absEdgeObj 𝒢 hR orient e z = (𝒢.pi1Vtx hR (Γ.src e)).obj ((𝒢.αSrc e).obj z) := by
  classical unfold absEdgeObj; exact ite_eq_right_iff.mpr fun h ↦ absurd h he

/-- Under dart reversal, `absEdgeObj` is preserved by `𝒢.edgeRevObj e`. -/
theorem absEdgeObj_rev {orient : Set Γ.E} (hO : Γ.IsOrientation orient) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    absEdgeObj 𝒢 hR orient (Γ.rev e) (𝒢.edgeRevObj e z) = absEdgeObj 𝒢 hR orient e z := by
  by_cases he : e ∈ orient
  · have hrev : Γ.rev e ∉ orient := SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO e he
    rw [absEdgeObj_of_not_mem 𝒢 hR hrev, absEdgeObj_of_mem 𝒢 hR he]
    exact 𝒢.pi1Obj_edgeRev_src hR e z
  · have hrev : Γ.rev e ∈ orient := (SerreGraph.IsOrientation.mem_rev_iff Γ hO e).mpr he
    rw [absEdgeObj_of_mem 𝒢 hR hrev, absEdgeObj_of_not_mem 𝒢 hR he]
    exact 𝒢.pi1Obj_edgeRev_tgt hR e z

/-- Object injectivity of `absEdgeObj 𝒢 hR orient e`. -/
theorem absEdgeObj_injective (orient : Set Γ.E) (e : Γ.E) :
    Function.Injective (absEdgeObj 𝒢 hR orient e) := by
  intro z₁ z₂ hz
  by_cases he : e ∈ orient
  · rw [absEdgeObj_of_mem 𝒢 hR he, absEdgeObj_of_mem 𝒢 hR he] at hz
    exact 𝒢.α_obj_injective e (pi1Vtx_obj_injective 𝒢 hR (Γ.tgt e) hz)
  · rw [absEdgeObj_of_not_mem 𝒢 hR he, absEdgeObj_of_not_mem 𝒢 hR he] at hz
    exact 𝒢.αSrc_obj_injective e (pi1Vtx_obj_injective 𝒢 hR (Γ.src e) hz)

/-- Morphism embedding of `𝒢.edgeGroupoid [e]` into `Pi1Obj 𝒢 hR` along `|e|`. -/
noncomputable def absEdgeMap (orient : Set Γ.E) (e : Γ.E)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    absEdgeObj 𝒢 hR orient e z₁ ⟶ absEdgeObj 𝒢 hR orient e z₂ :=
  @dite _ (e ∈ orient) (Classical.propDecidable _)
    (fun he ↦ eqToHom (absEdgeObj_of_mem 𝒢 hR he z₁) ≫
      (𝒢.pi1Vtx hR (Γ.tgt e)).map ((𝒢.α e).map h) ≫
      eqToHom (absEdgeObj_of_mem 𝒢 hR he z₂).symm)
    (fun he ↦ eqToHom (absEdgeObj_of_not_mem 𝒢 hR he z₁) ≫
      (𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h) ≫
      eqToHom (absEdgeObj_of_not_mem 𝒢 hR he z₂).symm)

theorem absEdgeMap_of_mem {orient : Set Γ.E} {e : Γ.E} (he : e ∈ orient)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    absEdgeMap 𝒢 hR orient e h =
      eqToHom (absEdgeObj_of_mem 𝒢 hR he z₁) ≫
        (𝒢.pi1Vtx hR (Γ.tgt e)).map ((𝒢.α e).map h) ≫
        eqToHom (absEdgeObj_of_mem 𝒢 hR he z₂).symm := by
  unfold absEdgeMap; exact dite_eq_left he

theorem absEdgeMap_of_not_mem {orient : Set Γ.E} {e : Γ.E} (he : e ∉ orient)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    absEdgeMap 𝒢 hR orient e h =
      eqToHom (absEdgeObj_of_not_mem 𝒢 hR he z₁) ≫
        (𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h) ≫
        eqToHom (absEdgeObj_of_not_mem 𝒢 hR he z₂).symm := by
  classical unfold absEdgeMap; exact dite_eq_right he

@[simp] theorem absEdgeMap_id (orient : Set Γ.E) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    absEdgeMap 𝒢 hR orient e (𝟙 z) = 𝟙 (absEdgeObj 𝒢 hR orient e z) := by
  by_cases he : e ∈ orient
  · rw [absEdgeMap_of_mem 𝒢 hR he]; simp
  · rw [absEdgeMap_of_not_mem 𝒢 hR he]; simp

@[simp] theorem absEdgeMap_comp (orient : Set Γ.E) (e : Γ.E)
    {z₁ z₂ z₃ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h₁ : z₁ ⟶ z₂) (h₂ : z₂ ⟶ z₃) :
    absEdgeMap 𝒢 hR orient e (h₁ ≫ h₂) =
      absEdgeMap 𝒢 hR orient e h₁ ≫ absEdgeMap 𝒢 hR orient e h₂ := by
  by_cases he : e ∈ orient
  · rw [absEdgeMap_of_mem 𝒢 hR he, absEdgeMap_of_mem 𝒢 hR he, absEdgeMap_of_mem 𝒢 hR he]
    simp [Category.assoc]
  · rw [absEdgeMap_of_not_mem 𝒢 hR he, absEdgeMap_of_not_mem 𝒢 hR he,
      absEdgeMap_of_not_mem 𝒢 hR he]
    simp [Category.assoc]

/-- Transport of morphisms in `𝒢.edgeGroupoid` along `Γ.toGeomEdge_rev`. -/
@[expose] def edgeRevMap (e : Γ.E) {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    𝒢.edgeRevObj e z₁ ⟶ 𝒢.edgeRevObj e z₂ :=
  (groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm).map h

@[simp] theorem edgeRevMap_id (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    edgeRevMap 𝒢 e (𝟙 z) = 𝟙 (𝒢.edgeRevObj e z) :=
  (groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm).map_id z

@[simp] theorem edgeRevMap_comp (e : Γ.E) {z₁ z₂ z₃ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)}
    (h₁ : z₁ ⟶ z₂) (h₂ : z₂ ⟶ z₃) :
    edgeRevMap 𝒢 e (h₁ ≫ h₂) = edgeRevMap 𝒢 e h₁ ≫ edgeRevMap 𝒢 e h₂ :=
  (groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm).map_comp h₁ h₂

private lemma pi1Vtx_comp_cast {v₁ v₂ : Γ.V} (hv : v₁ = v₂) :
    groupoidCastFunctor 𝒢.vertexGroupoid hv ⋙ 𝒢.pi1Vtx hR v₂ = 𝒢.pi1Vtx hR v₁ := by
  subst hv; rw [groupoidCastFunctor_refl, Functor.id_comp]

private lemma pi1Vtx_obj_cast {v₁ v₂ : Γ.V} (hv : v₁ = v₂) (x : 𝒢.vertexGroupoid v₁) :
    (𝒢.pi1Vtx hR v₂).obj ((groupoidCastFunctor 𝒢.vertexGroupoid hv).obj x) =
      (𝒢.pi1Vtx hR v₁).obj x := by
  subst hv; rfl

private lemma pi1Vtx_map_cast {v₁ v₂ : Γ.V} (hv : v₁ = v₂)
    {x₁ x₂ : 𝒢.vertexGroupoid v₁} (g : x₁ ⟶ x₂) :
    (𝒢.pi1Vtx hR v₂).map ((groupoidCastFunctor 𝒢.vertexGroupoid hv).map g) =
      eqToHom (pi1Vtx_obj_cast 𝒢 hR hv x₁) ≫ (𝒢.pi1Vtx hR v₁).map g ≫
        eqToHom (pi1Vtx_obj_cast 𝒢 hR hv x₂).symm := by
  simpa [Category.assoc] using Functor.congr_hom (pi1Vtx_comp_cast 𝒢 hR hv) g

private lemma groupoidCastFunctor_cancel {α : Type*} (G : α → Type*)
    [∀ a, Groupoid (G a)] {a b : α} (hab : a = b)
    {z₁ z₂ : G b} (h : (groupoidCastFunctor G hab.symm).obj z₁ ⟶
      (groupoidCastFunctor G hab.symm).obj z₂)
    (hc₁ : (groupoidCastFunctor G hab).obj ((groupoidCastFunctor G hab.symm).obj z₁) = z₁)
    (hc₂ : (groupoidCastFunctor G hab).obj ((groupoidCastFunctor G hab.symm).obj z₂) = z₂) :
    (groupoidCastFunctor G hab.symm).map
      (eqToHom hc₁.symm ≫ (groupoidCastFunctor G hab).map h ≫ eqToHom hc₂) = h := by
  subst hab
  have aux : ∀ (F : G a ⥤ G a), F = 𝟭 (G a) →
      ∀ {w₁ w₂ : G a} (k : F.obj w₁ ⟶ F.obj w₂)
        (h₁ : F.obj (F.obj w₁) = w₁) (h₂ : F.obj (F.obj w₂) = w₂),
      F.map (eqToHom h₁.symm ≫ F.map k ≫ eqToHom h₂) = k := by
    rintro _ rfl _ _ k _ _; simp
  exact aux _ (groupoidCastFunctor_refl G a) h hc₁ hc₂

private lemma pi1Vtx_αSrc_rev_edgeRevMap (e : Γ.E)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    (𝒢.pi1Vtx hR (Γ.src (Γ.rev e))).map ((𝒢.αSrc (Γ.rev e)).map (edgeRevMap 𝒢 e h)) =
      eqToHom (𝒢.pi1Obj_edgeRev_src hR e z₁) ≫
        (𝒢.pi1Vtx hR (Γ.tgt e)).map ((𝒢.α e).map h) ≫
        eqToHom (𝒢.pi1Obj_edgeRev_src hR e z₂).symm := by
  have hcancel : groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm ⋙
      (groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e) ⋙ 𝒢.α e) = 𝒢.α e := by
    rw [← Functor.assoc, groupoidCastFunctor_comp, groupoidCastFunctor_refl, Functor.id_comp]
  have hfunc : groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm ⋙
      𝒢.αSrc (Γ.rev e) = 𝒢.α e :=
    (congrArg (groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm ⋙ ·)
      (𝒢.αSrc_rev e)).trans hcancel
  have hF : (groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm ⋙
      𝒢.αSrc (Γ.rev e)) ⋙ 𝒢.pi1Vtx hR (Γ.src (Γ.rev e)) =
      𝒢.α e ⋙ 𝒢.pi1Vtx hR (Γ.tgt e) :=
    congrArg (· ⋙ 𝒢.pi1Vtx hR (Γ.tgt e)) hfunc
  simpa [edgeRevMap, GraphOfGroupoids.edgeRevObj_def, Category.assoc] using Functor.congr_hom hF h

private lemma pi1Vtx_α_rev_edgeRevMap (e : Γ.E)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    (𝒢.pi1Vtx hR (Γ.tgt (Γ.rev e))).map ((𝒢.α (Γ.rev e)).map (edgeRevMap 𝒢 e h)) =
      eqToHom (𝒢.pi1Obj_edgeRev_tgt hR e z₁) ≫
        (𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h) ≫
        eqToHom (𝒢.pi1Obj_edgeRev_tgt hR e z₂).symm := by
  have hcast := pi1Vtx_comp_cast 𝒢 hR (Γ.tgt_rev e).symm
  have hF : (groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm ⋙
      𝒢.α (Γ.rev e)) ⋙ 𝒢.pi1Vtx hR (Γ.tgt (Γ.rev e)) =
      𝒢.αSrc e ⋙ 𝒢.pi1Vtx hR (Γ.src e) := by
    rw [𝒢.α_rev e, ← Functor.assoc, groupoidCastFunctor_comp, groupoidCastFunctor_refl,
      Functor.id_comp, Functor.assoc, hcast]
  simpa [edgeRevMap, GraphOfGroupoids.edgeRevObj_def, Category.assoc] using Functor.congr_hom hF h

/-- Under dart reversal, `absEdgeMap` commutes with `edgeRevMap` via `absEdgeObj_rev`. -/
theorem absEdgeMap_rev {orient : Set Γ.E} (hO : Γ.IsOrientation orient) (e : Γ.E)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    absEdgeMap 𝒢 hR orient (Γ.rev e) (edgeRevMap 𝒢 e h) =
      eqToHom (absEdgeObj_rev 𝒢 hR hO e z₁) ≫ absEdgeMap 𝒢 hR orient e h ≫
        eqToHom (absEdgeObj_rev 𝒢 hR hO e z₂).symm := by
  by_cases he : e ∈ orient
  · have hrev : Γ.rev e ∉ orient := SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO e he
    rw [absEdgeMap_of_not_mem 𝒢 hR hrev, absEdgeMap_of_mem 𝒢 hR he,
      pi1Vtx_αSrc_rev_edgeRevMap 𝒢 hR e h]
    simp [Category.assoc]
  · have hrev : Γ.rev e ∈ orient := (SerreGraph.IsOrientation.mem_rev_iff Γ hO e).mpr he
    rw [absEdgeMap_of_mem 𝒢 hR hrev, absEdgeMap_of_not_mem 𝒢 hR he,
      pi1Vtx_α_rev_edgeRevMap 𝒢 hR e h]
    simp [Category.assoc]

/-- `absEdgeMap 𝒢 hR orient e` is injective on morphisms. -/
theorem absEdgeMap_injective (orient : Set Γ.E) (e : Γ.E)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} {h₁ h₂ : z₁ ⟶ z₂}
    (hh : absEdgeMap 𝒢 hR orient e h₁ = absEdgeMap 𝒢 hR orient e h₂) : h₁ = h₂ := by
  by_cases he : e ∈ orient
  · rw [absEdgeMap_of_mem 𝒢 hR he, absEdgeMap_of_mem 𝒢 hR he] at hh
    have h' : (𝒢.pi1Vtx hR (Γ.tgt e)).map ((𝒢.α e).map h₁) =
        (𝒢.pi1Vtx hR (Γ.tgt e)).map ((𝒢.α e).map h₂) := by
      have h0 := eqToHom (absEdgeObj_of_mem 𝒢 hR he z₁).symm ≫= hh =≫
        eqToHom (absEdgeObj_of_mem 𝒢 hR he z₂)
      simpa [Category.assoc] using h0
    exact (𝒢.α e).map_injective ((𝒢.pi1Vtx hR (Γ.tgt e)).map_injective h')
  · rw [absEdgeMap_of_not_mem 𝒢 hR he, absEdgeMap_of_not_mem 𝒢 hR he] at hh
    have h' : (𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h₁) =
        (𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h₂) := by
      have h0 := eqToHom (absEdgeObj_of_not_mem 𝒢 hR he z₁).symm ≫= hh =≫
        eqToHom (absEdgeObj_of_not_mem 𝒢 hR he z₂)
      simpa [Category.assoc] using h0
    exact (𝒢.αSrc e).map_injective ((𝒢.pi1Vtx hR (Γ.src e)).map_injective h')

/-- Connecting arrow `e^{1 - \varepsilon(e)}` in `Pi1Obj 𝒢 hR` from
`(𝒢.pi1Vtx hR (Γ.src e)).obj ((𝒢.αSrc e).obj z)` to `absEdgeObj 𝒢 hR orient e z`:
equals `𝒢.pi1Edge hR e z` if `e ∈ orient`, and `eqToHom` if `e ∉ orient`. -/
noncomputable def srcToAbsEdge (orient : Set Γ.E) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (𝒢.pi1Vtx hR (Γ.src e)).obj ((𝒢.αSrc e).obj z) ⟶ absEdgeObj 𝒢 hR orient e z :=
  @dite _ (e ∈ orient) (Classical.propDecidable _)
    (fun he ↦ 𝒢.pi1Edge hR e z ≫ eqToHom (absEdgeObj_of_mem 𝒢 hR he z).symm)
    (fun he ↦ eqToHom (absEdgeObj_of_not_mem 𝒢 hR he z).symm)

/-- Connecting arrow `e^{-\varepsilon(e)}` in `Pi1Obj 𝒢 hR` from
`(𝒢.pi1Vtx hR (Γ.tgt e)).obj ((𝒢.α e).obj z)` to `absEdgeObj 𝒢 hR orient e z`:
equals `eqToHom` if `e ∈ orient`, and `Groupoid.inv (𝒢.pi1Edge hR e z)` if `e ∉ orient`. -/
noncomputable def tgtToAbsEdge (orient : Set Γ.E) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (𝒢.pi1Vtx hR (Γ.tgt e)).obj ((𝒢.α e).obj z) ⟶ absEdgeObj 𝒢 hR orient e z :=
  @dite _ (e ∈ orient) (Classical.propDecidable _)
    (fun he ↦ eqToHom (absEdgeObj_of_mem 𝒢 hR he z).symm)
    (fun he ↦ Groupoid.inv (𝒢.pi1Edge hR e z) ≫ eqToHom (absEdgeObj_of_not_mem 𝒢 hR he z).symm)

theorem srcToAbsEdge_of_mem {orient : Set Γ.E} {e : Γ.E} (he : e ∈ orient)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    srcToAbsEdge 𝒢 hR orient e z =
      𝒢.pi1Edge hR e z ≫ eqToHom (absEdgeObj_of_mem 𝒢 hR he z).symm := by
  unfold srcToAbsEdge; exact dite_eq_left he

theorem srcToAbsEdge_of_not_mem {orient : Set Γ.E} {e : Γ.E} (he : e ∉ orient)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    srcToAbsEdge 𝒢 hR orient e z = eqToHom (absEdgeObj_of_not_mem 𝒢 hR he z).symm := by
  unfold srcToAbsEdge; exact dite_eq_right he

theorem tgtToAbsEdge_of_mem {orient : Set Γ.E} {e : Γ.E} (he : e ∈ orient)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    tgtToAbsEdge 𝒢 hR orient e z = eqToHom (absEdgeObj_of_mem 𝒢 hR he z).symm := by
  unfold tgtToAbsEdge; exact dite_eq_left he

theorem tgtToAbsEdge_of_not_mem {orient : Set Γ.E} {e : Γ.E} (he : e ∉ orient)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    tgtToAbsEdge 𝒢 hR orient e z =
      Groupoid.inv (𝒢.pi1Edge hR e z) ≫ eqToHom (absEdgeObj_of_not_mem 𝒢 hR he z).symm := by
  unfold tgtToAbsEdge; exact dite_eq_right he

/-- Fundamental connecting identity: `e_z ≫ e^{-\varepsilon(e)} = e^{1 - \varepsilon(e)}` in
`Pi1Obj 𝒢 hR`, uniformly in the orientation sign. -/
theorem pi1Edge_comp_tgtToAbsEdge (orient : Set Γ.E) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    𝒢.pi1Edge hR e z ≫ tgtToAbsEdge 𝒢 hR orient e z = srcToAbsEdge 𝒢 hR orient e z := by
  by_cases he : e ∈ orient
  · rw [tgtToAbsEdge_of_mem 𝒢 hR he, srcToAbsEdge_of_mem 𝒢 hR he]
  · rw [tgtToAbsEdge_of_not_mem 𝒢 hR he, srcToAbsEdge_of_not_mem 𝒢 hR he,
      ← Category.assoc, Groupoid.comp_inv, Category.id_comp]

/-- Inverse form of `pi1Edge_comp_tgtToAbsEdge`. -/
theorem srcToAbsEdge_comp_inv_tgtToAbsEdge (orient : Set Γ.E) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    srcToAbsEdge 𝒢 hR orient e z ≫ Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e z) =
      𝒢.pi1Edge hR e z := by
  rw [← pi1Edge_comp_tgtToAbsEdge 𝒢 hR orient e z, Category.assoc, Groupoid.comp_inv,
    Category.comp_id]

/-- Reversal symmetry connecting `srcToAbsEdge (Γ.rev e)` with `tgtToAbsEdge e`. -/
theorem srcToAbsEdge_rev {orient : Set Γ.E} (hO : Γ.IsOrientation orient) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    srcToAbsEdge 𝒢 hR orient (Γ.rev e) (𝒢.edgeRevObj e z) =
      eqToHom (𝒢.pi1Obj_edgeRev_src hR e z) ≫ tgtToAbsEdge 𝒢 hR orient e z ≫
        eqToHom (absEdgeObj_rev 𝒢 hR hO e z).symm := by
  by_cases he : e ∈ orient
  · have hrev : Γ.rev e ∉ orient := SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO e he
    rw [srcToAbsEdge_of_not_mem 𝒢 hR hrev, tgtToAbsEdge_of_mem 𝒢 hR he]
    simp [eqToHom_trans]
  · have hrev : Γ.rev e ∈ orient := (SerreGraph.IsOrientation.mem_rev_iff Γ hO e).mpr he
    rw [srcToAbsEdge_of_mem 𝒢 hR hrev, tgtToAbsEdge_of_not_mem 𝒢 hR he,
      𝒢.pi1Edge_inv_eq_rev hR e z]
    simp [Category.assoc]

/-- Naturality `(R2)` of `srcToAbsEdge` with respect to edge morphisms `h : z₁ ⟶ z₂`. -/
theorem srcToAbsEdge_natural (orient : Set Γ.E) (e : Γ.E)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    (𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h) ≫ srcToAbsEdge 𝒢 hR orient e z₂ =
      srcToAbsEdge 𝒢 hR orient e z₁ ≫ absEdgeMap 𝒢 hR orient e h := by
  by_cases he : e ∈ orient
  · rw [srcToAbsEdge_of_mem 𝒢 hR he, srcToAbsEdge_of_mem 𝒢 hR he, absEdgeMap_of_mem 𝒢 hR he,
      ← Category.assoc, 𝒢.pi1Edge_r2 hR e h]
    simp [Category.assoc]
  · rw [srcToAbsEdge_of_not_mem 𝒢 hR he, srcToAbsEdge_of_not_mem 𝒢 hR he,
      absEdgeMap_of_not_mem 𝒢 hR he]
    simp

/-- Naturality `(R2)` of `tgtToAbsEdge` with respect to edge morphisms `h : z₁ ⟶ z₂`. -/
theorem tgtToAbsEdge_natural (orient : Set Γ.E) (e : Γ.E)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    (𝒢.pi1Vtx hR (Γ.tgt e)).map ((𝒢.α e).map h) ≫ tgtToAbsEdge 𝒢 hR orient e z₂ =
      tgtToAbsEdge 𝒢 hR orient e z₁ ≫ absEdgeMap 𝒢 hR orient e h := by
  by_cases he : e ∈ orient
  · rw [tgtToAbsEdge_of_mem 𝒢 hR he, tgtToAbsEdge_of_mem 𝒢 hR he, absEdgeMap_of_mem 𝒢 hR he]
    simp
  · rw [tgtToAbsEdge_of_not_mem 𝒢 hR he, tgtToAbsEdge_of_not_mem 𝒢 hR he,
      absEdgeMap_of_not_mem 𝒢 hR he]
    have hinv : (𝒢.pi1Vtx hR (Γ.tgt e)).map ((𝒢.α e).map h) ≫ Groupoid.inv (𝒢.pi1Edge hR e z₂) =
        Groupoid.inv (𝒢.pi1Edge hR e z₁) ≫ (𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h) := by
      rw [← 𝒢.pi1Edge_r2_conj hR e h, Category.assoc, Category.assoc, Groupoid.comp_inv,
        Category.comp_id]
    rw [← Category.assoc, hinv]
    simp [Category.assoc]

/-! ### Remark `rem:welldef` (a)–(c) -/

/-- Remark `\label{rem:welldef}` (a): an arrow `f : a ⟶ b` in `Pi1Obj 𝒢 hR` lies in the edge
subgroupoid `\mathcal{H}_e` if and only if it lies in `\mathcal{G}_{t(e)}` and is conjugate by
`e` to an arrow of `\mathcal{G}_{o(e)}`. -/
theorem mem_pi1EdgeSubgroupoid_arrows_iff (e : Γ.E) {a b : Pi1Obj 𝒢 hR} (f : a ⟶ b) :
    f ∈ (pi1EdgeSubgroupoid 𝒢 hR e).arrows a b ↔
      f ∈ (pi1VtxSubgroupoid 𝒢 hR (Γ.tgt e)).arrows a b ∧
        ∃ (z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
          (ha : (𝒢.pi1Vtx hR (Γ.tgt e)).obj ((𝒢.α e).obj z₁) = a)
          (hb : (𝒢.pi1Vtx hR (Γ.tgt e)).obj ((𝒢.α e).obj z₂) = b)
          (k : (𝒢.pi1Vtx hR (Γ.src e)).obj ((𝒢.αSrc e).obj z₁) ⟶
            (𝒢.pi1Vtx hR (Γ.src e)).obj ((𝒢.αSrc e).obj z₂)),
          k ∈ (pi1VtxSubgroupoid 𝒢 hR (Γ.src e)).arrows _ _ ∧
            f = eqToHom ha.symm ≫ Groupoid.inv (𝒢.pi1Edge hR e z₁) ≫ k ≫
              𝒢.pi1Edge hR e z₂ ≫ eqToHom hb := by
  constructor
  · intro hf
    refine ⟨pi1EdgeSubgroupoid_le_vtx 𝒢 hR e (x := ⟨a, b, f⟩) hf, ?_⟩
    obtain ⟨z₁, z₂, h, ha, hb, rfl⟩ :=
      (Subgroupoid.mem_im_iff (𝒢.α e ⋙ 𝒢.pi1Vtx hR (Γ.tgt e)) (pi1Edge_obj_injective 𝒢 hR e) f).mp
        hf
    refine ⟨z₁, z₂, ha, hb, (𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h),
      (Subgroupoid.mem_im_iff (𝒢.pi1Vtx hR (Γ.src e)) (pi1Vtx_obj_injective 𝒢 hR (Γ.src e)) _).mpr
        ⟨(𝒢.αSrc e).obj z₁, (𝒢.αSrc e).obj z₂, (𝒢.αSrc e).map h, rfl, rfl, by simp⟩, ?_⟩
    change eqToHom ha.symm ≫ (𝒢.pi1Vtx hR (Γ.tgt e)).map ((𝒢.α e).map h) ≫ eqToHom hb = _
    rw [← 𝒢.pi1Edge_r2_conj hR e h]
    simp [Category.assoc]
  · rintro ⟨hv, z₁, z₂, ha, hb, k, hk, hfeq⟩
    obtain ⟨u₁, u₂, g, hu₁, hu₂, hgv⟩ :=
      (Subgroupoid.mem_im_iff (𝒢.pi1Vtx hR (Γ.tgt e)) (pi1Vtx_obj_injective 𝒢 hR (Γ.tgt e)) f).mp
        hv
    obtain ⟨w₁, w₂, m, hw₁, hw₂, hmk⟩ :=
      (Subgroupoid.mem_im_iff (𝒢.pi1Vtx hR (Γ.src e)) (pi1Vtx_obj_injective 𝒢 hR (Γ.src e)) k).mp
        hk
    subst ha hb
    obtain rfl : u₁ = (𝒢.α e).obj z₁ := pi1Vtx_obj_injective 𝒢 hR (Γ.tgt e) hu₁
    obtain rfl : u₂ = (𝒢.α e).obj z₂ := pi1Vtx_obj_injective 𝒢 hR (Γ.tgt e) hu₂
    obtain rfl : w₁ = (𝒢.αSrc e).obj z₁ := pi1Vtx_obj_injective 𝒢 hR (Γ.src e) hw₁
    obtain rfl : w₂ = (𝒢.αSrc e).obj z₂ := pi1Vtx_obj_injective 𝒢 hR (Γ.src e) hw₂
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hfeq hgv hmk
    have hgv' : f = (𝒢.pi1Vtx hR (Γ.tgt e)).map g := hgv
    have hmk' : k = (𝒢.pi1Vtx hR (Γ.src e)).map m := hmk
    have hrel : (𝒢.pi1Vtx hR (Γ.src e)).map m ≫ 𝒢.pi1Edge hR e z₂ ≫
        (𝒢.pi1Vtx hR (Γ.tgt e)).map (Groupoid.inv g) ≫ Groupoid.inv (𝒢.pi1Edge hR e z₁) =
        𝟙 ((𝒢.pi1Vtx hR (Γ.src e)).obj ((𝒢.αSrc e).obj z₁)) := by
      have hg_eq : (𝒢.pi1Vtx hR (Γ.tgt e)).map g =
          Groupoid.inv (𝒢.pi1Edge hR e z₁) ≫ (𝒢.pi1Vtx hR (Γ.src e)).map m ≫
            𝒢.pi1Edge hR e z₂ := by
        rw [← hgv', hfeq, hmk']
      have hinv_g : (𝒢.pi1Vtx hR (Γ.tgt e)).map (Groupoid.inv g) =
          Groupoid.inv ((𝒢.pi1Vtx hR (Γ.tgt e)).map g) := by
        rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Functor.map_inv]
      rw [hinv_g, hg_eq]
      simp [Groupoid.inv_eq_inv, Category.assoc]
    let g₁ : (𝒢.α e).obj z₂ ⟶ (𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z₁) :=
      Groupoid.inv g ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z₁).symm
    let word : GogWord 𝒢 ⟨Γ.src e, (𝒢.αSrc e).obj z₁⟩
        ⟨Γ.tgt (Γ.rev e), (𝒢.α (Γ.rev e)).obj (𝒢.edgeRevObj e z₁)⟩ :=
      .cons z₂ m (.cons (𝒢.edgeRevObj e z₁) g₁ (.nil (𝟙 _)))
    have hnot_red : ¬ word.IsSerreReduced := by
      intro hred
      have hroot : (freeToPi1 hR).obj ⟨Γ.src e, (𝒢.αSrc e).obj z₁⟩ =
          (freeToPi1 hR).obj ⟨Γ.tgt (Γ.rev e), (𝒢.α (Γ.rev e)).obj (𝒢.edgeRevObj e z₁)⟩ :=
        (𝒢.pi1Obj_edgeRev_tgt hR e z₁).symm
      apply pi1_britton_lemma_eqToHom hR word hred (Γ.tgt_rev e).symm hroot
      have heval : (freeToPi1 hR).map word.eval =
          (𝒢.pi1Vtx hR (Γ.src e)).map m ≫ 𝒢.pi1Edge hR e z₂ ≫
            (𝒢.pi1Vtx hR (Γ.src (Γ.rev e))).map g₁ ≫
              𝒢.pi1Edge hR (Γ.rev e) (𝒢.edgeRevObj e z₁) := by
        have hw1 : word.eval = (𝒢.freeVtx (Γ.src e)).map m ≫ 𝒢.freeEdge e z₂ ≫
            ((𝒢.freeVtx (Γ.src (Γ.rev e))).map g₁ ≫
              𝒢.freeEdge (Γ.rev e) (𝒢.edgeRevObj e z₁) ≫
                (𝒢.freeVtx (Γ.tgt (Γ.rev e))).map (𝟙 _)) :=
          (GogWord.eval_cons z₂ m _).trans <|
            congrArg ((𝒢.freeVtx (Γ.src e)).map m ≫ 𝒢.freeEdge e z₂ ≫ ·) <|
              (GogWord.eval_cons (𝒢.edgeRevObj e z₁) g₁ _).trans <|
                congrArg ((𝒢.freeVtx (Γ.src (Γ.rev e))).map g₁ ≫
                  𝒢.freeEdge (Γ.rev e) (𝒢.edgeRevObj e z₁) ≫ ·)
                  (GogWord.eval_nil (𝟙 _))
        have htail : (freeToPi1 hR).map
            ((𝒢.freeVtx (Γ.src (Γ.rev e))).map g₁ ≫
              𝒢.freeEdge (Γ.rev e) (𝒢.edgeRevObj e z₁) ≫
                (𝒢.freeVtx (Γ.tgt (Γ.rev e))).map (𝟙 _)) =
            (𝒢.pi1Vtx hR (Γ.src (Γ.rev e))).map g₁ ≫
              𝒢.pi1Edge hR (Γ.rev e) (𝒢.edgeRevObj e z₁) :=
          ((freeToPi1 hR).map_comp _ _).trans <|
            (congrArg (· ≫ _) (freeToPi1_map_freeVtx hR (Γ.src (Γ.rev e)) g₁)).trans <|
              congrArg ((𝒢.pi1Vtx hR (Γ.src (Γ.rev e))).map g₁ ≫ ·) <|
                ((freeToPi1 hR).map_comp _ _).trans <|
                  (congrArg (· ≫ _) (freeToPi1_map_freeEdge hR (Γ.rev e) (𝒢.edgeRevObj e z₁))).trans
                    <| (congrArg (𝒢.pi1Edge hR (Γ.rev e) (𝒢.edgeRevObj e z₁) ≫ ·)
                      ((freeToPi1_map_freeVtx hR (Γ.tgt (Γ.rev e)) (𝟙 _)).trans
                        ((𝒢.pi1Vtx hR (Γ.tgt (Γ.rev e))).map_id _))).trans (Category.comp_id _)
        exact (congrArg (freeToPi1 hR).map hw1).trans <|
          ((freeToPi1 hR).map_comp _ _).trans <|
            (congrArg (· ≫ _) (freeToPi1_map_freeVtx hR (Γ.src e) m)).trans <|
              congrArg ((𝒢.pi1Vtx hR (Γ.src e)).map m ≫ ·) <|
                ((freeToPi1 hR).map_comp _ _).trans <|
                  (congrArg (· ≫ _) (freeToPi1_map_freeEdge hR e z₂)).trans <|
                    congrArg (𝒢.pi1Edge hR e z₂ ≫ ·) htail
      have hg₁ : (𝒢.pi1Vtx hR (Γ.src (Γ.rev e))).map g₁ =
          (𝒢.pi1Vtx hR (Γ.tgt e)).map (Groupoid.inv g) ≫
            eqToHom (𝒢.pi1Obj_edgeRev_src hR e z₁).symm :=
        ((𝒢.pi1Vtx hR (Γ.tgt e)).map_comp (Groupoid.inv g)
          (eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z₁).symm)).trans
          (congrArg ((𝒢.pi1Vtx hR (Γ.tgt e)).map (Groupoid.inv g) ≫ ·)
            (eqToHom_map (𝒢.pi1Vtx hR (Γ.tgt e)) _))
      have hmain : (𝒢.pi1Vtx hR (Γ.src e)).map m ≫ 𝒢.pi1Edge hR e z₂ ≫
          (𝒢.pi1Vtx hR (Γ.src (Γ.rev e))).map g₁ ≫
            𝒢.pi1Edge hR (Γ.rev e) (𝒢.edgeRevObj e z₁) =
          eqToHom (𝒢.pi1Obj_edgeRev_tgt hR e z₁).symm := by
        rw [hg₁]
        have hrev' : eqToHom (𝒢.pi1Obj_edgeRev_src hR e z₁).symm ≫
            𝒢.pi1Edge hR (Γ.rev e) (𝒢.edgeRevObj e z₁) =
            Groupoid.inv (𝒢.pi1Edge hR e z₁) ≫ eqToHom (𝒢.pi1Obj_edgeRev_tgt hR e z₁).symm := by
          rw [𝒢.pi1Edge_inv_eq_rev hR e z₁]; simp [Category.assoc]
        simp only [Category.assoc]
        rw [hrev']
        simpa [Category.assoc] using hrel =≫ eqToHom (𝒢.pi1Obj_edgeRev_tgt hR e z₁).symm
      exact heval.trans hmain
    have hg₁_mem : g₁ ∈ (𝒢.edgeSubgroupoid e).arrows ((𝒢.α e).obj z₂)
        ((𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z₁)) := by
      by_contra hnot
      apply hnot_red
      exact (GogWord.isSerreReduced_cons z₂ m _).mpr <|
        (GogWord.isSerreReducedTail_cons e (𝒢.edgeRevObj e z₁) g₁ _).mpr
          ⟨fun _ hv ↦ by
            have aux : ∀ (F : 𝒢.vertexGroupoid (Γ.tgt e) ⥤ 𝒢.vertexGroupoid (Γ.tgt e)),
                F = 𝟭 _ → (totalMap F ⟨_, _, g₁⟩).hom ∉ (𝒢.edgeSubgroupoid e).arrows _ _ := by
              rintro _ rfl; exact hnot
            exact aux _ (groupoidCastFunctor_refl 𝒢.vertexGroupoid (Γ.tgt e)),
          (GogWord.isSerreReducedTail_nil (Γ.rev e) (𝟙 _)).mpr trivial⟩
    have hg_inv_mem : Groupoid.inv g ∈ (𝒢.edgeSubgroupoid e).arrows ((𝒢.α e).obj z₂)
        ((𝒢.α e).obj z₁) := by
      have hmem := (Subgroupoid.mem_im_iff (𝒢.α e) (𝒢.α_obj_injective e) g₁).mp hg₁_mem
      obtain ⟨c₁, c₂, hc, hc₁, hc₂, hg₁eq⟩ := hmem
      have hc₁' : c₁ = z₂ := 𝒢.α_obj_injective e hc₁
      have hc₂' : c₂ = z₁ := 𝒢.α_obj_injective e (hc₂.trans (𝒢.αSrc_rev_obj_edgeRevObj e z₁))
      subst c₁ c₂
      have hginv : Groupoid.inv g = (𝒢.α e).map hc := by
        have h0 : Groupoid.inv g ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z₁).symm =
            (𝒢.α e).map hc ≫ eqToHom hc₂ :=
          hg₁eq.trans (Category.id_comp _)
        have h1 := congrArg (· ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z₁)) h0
        have hL : (Groupoid.inv g ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z₁).symm) ≫
            eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z₁) = Groupoid.inv g :=
          (Category.assoc _ _ _).trans <|
            (congrArg (Groupoid.inv g ≫ ·)
              ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _)
        have hR' : ((𝒢.α e).map hc ≫ eqToHom hc₂) ≫
            eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z₁) = (𝒢.α e).map hc :=
          (Category.assoc _ _ _).trans <|
            (congrArg ((𝒢.α e).map hc ≫ ·)
              ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _)
        exact hL.symm.trans (h1.trans hR')
      exact (Subgroupoid.mem_im_iff (𝒢.α e) (𝒢.α_obj_injective e) (Groupoid.inv g)).mpr
        ⟨z₂, z₁, hc, rfl, rfl, by simpa using hginv⟩
    have hg_mem : g ∈ (𝒢.edgeSubgroupoid e).arrows ((𝒢.α e).obj z₁) ((𝒢.α e).obj z₂) := by
      simpa using (𝒢.edgeSubgroupoid e).inv hg_inv_mem
    obtain ⟨c₁, c₂, hc, hc₁, hc₂, hgeq⟩ :=
      (Subgroupoid.mem_im_iff (𝒢.α e) (𝒢.α_obj_injective e) g).mp hg_mem
    have hc₁' : c₁ = z₁ := 𝒢.α_obj_injective e hc₁
    have hc₂' : c₂ = z₂ := 𝒢.α_obj_injective e hc₂
    subst c₁ c₂
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hgeq
    refine (Subgroupoid.mem_im_iff (𝒢.α e ⋙ 𝒢.pi1Vtx hR (Γ.tgt e))
      (pi1Edge_obj_injective 𝒢 hR e) f).mpr ⟨z₁, z₂, hc, rfl, rfl, ?_⟩
    simp [hgv', hgeq]

/-- Auxiliary equivalence between membership in `pi1AbsEdgeSubgroupoid` and `absEdgeMap`. -/
theorem mem_pi1AbsEdgeSubgroupoid_arrows_iff_absEdgeMap {orient : Set Γ.E}
    (e : Γ.E) {a b : Pi1Obj 𝒢 hR} (f : a ⟶ b) :
    f ∈ (pi1AbsEdgeSubgroupoid 𝒢 hR orient e).arrows a b ↔
      ∃ (z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (h : z₁ ⟶ z₂)
        (ha : absEdgeObj 𝒢 hR orient e z₁ = a) (hb : absEdgeObj 𝒢 hR orient e z₂ = b),
        f = eqToHom ha.symm ≫ absEdgeMap 𝒢 hR orient e h ≫ eqToHom hb := by
  by_cases he : e ∈ orient
  · rw [pi1AbsEdgeSubgroupoid_def, absEdge_of_mem he, pi1EdgeSubgroupoid_def,
      Subgroupoid.mem_im_iff (𝒢.α e ⋙ 𝒢.pi1Vtx hR (Γ.tgt e)) (pi1Edge_obj_injective 𝒢 hR e) f]
    constructor
    · rintro ⟨z₁, z₂, h, ha, hb, rfl⟩
      refine ⟨z₁, z₂, h, (absEdgeObj_of_mem 𝒢 hR he z₁).trans ha,
        (absEdgeObj_of_mem 𝒢 hR he z₂).trans hb, ?_⟩
      rw [absEdgeMap_of_mem 𝒢 hR he]; simp [Category.assoc]
    · rintro ⟨z₁, z₂, h, ha, hb, rfl⟩
      refine ⟨z₁, z₂, h, (absEdgeObj_of_mem 𝒢 hR he z₁).symm.trans ha,
        (absEdgeObj_of_mem 𝒢 hR he z₂).symm.trans hb, ?_⟩
      rw [absEdgeMap_of_mem 𝒢 hR he]; simp [Category.assoc]
  · rw [pi1AbsEdgeSubgroupoid_def, absEdge_of_not_mem he, pi1EdgeSubgroupoid_def,
      Subgroupoid.mem_im_iff (𝒢.α (Γ.rev e) ⋙ 𝒢.pi1Vtx hR (Γ.tgt (Γ.rev e)))
        (pi1Edge_obj_injective 𝒢 hR (Γ.rev e)) f]
    let eCast := Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e))
    constructor
    · rintro ⟨w₁, w₂, h, ha, hb, rfl⟩
      let z₁ := eCast w₁; let z₂ := eCast w₂
      have hw₁ : 𝒢.edgeRevObj e z₁ = w₁ :=
        eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
      have hw₂ : 𝒢.edgeRevObj e z₂ = w₂ :=
        eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
      let h' : z₁ ⟶ z₂ := (groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e)).map h
      have hrev_eq : edgeRevMap 𝒢 e h' = eqToHom hw₁ ≫ h ≫ eqToHom hw₂.symm := by
        dsimp only [edgeRevMap, h']
        have hcomp := Functor.congr_hom
          (groupoidCastFunctor_comp 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e) (Γ.toGeomEdge_rev e).symm)
          h
        simpa [GraphOfGroupoids.edgeRevObj_def, z₁, z₂, eCast, Category.assoc] using hcomp
      have hobj₁ : absEdgeObj 𝒢 hR orient e z₁ = a :=
        (absEdgeObj_of_not_mem 𝒢 hR he z₁).trans <|
          (𝒢.pi1Obj_edgeRev_tgt hR e z₁).symm.trans (by rw [hw₁]; exact ha)
      have hobj₂ : absEdgeObj 𝒢 hR orient e z₂ = b :=
        (absEdgeObj_of_not_mem 𝒢 hR he z₂).trans <|
          (𝒢.pi1Obj_edgeRev_tgt hR e z₂).symm.trans (by rw [hw₂]; exact hb)
      refine ⟨z₁, z₂, h', hobj₁, hobj₂, ?_⟩
      rw [absEdgeMap_of_not_mem 𝒢 hR he]
      have hmap := pi1Vtx_α_rev_edgeRevMap 𝒢 hR e h'
      have hmap' : (𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h') =
          eqToHom (𝒢.pi1Obj_edgeRev_tgt hR e z₁).symm ≫
            (𝒢.pi1Vtx hR (Γ.tgt (Γ.rev e))).map ((𝒢.α (Γ.rev e)).map (edgeRevMap 𝒢 e h')) ≫
            eqToHom (𝒢.pi1Obj_edgeRev_tgt hR e z₂) := by
        rw [hmap]; simp [Category.assoc]
      rw [hmap', hrev_eq, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
        eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map]
      simp [Category.assoc]
    · rintro ⟨z₁, z₂, h, ha, hb, rfl⟩
      refine ⟨𝒢.edgeRevObj e z₁, 𝒢.edgeRevObj e z₂, edgeRevMap 𝒢 e h,
        (𝒢.pi1Obj_edgeRev_tgt hR e z₁).trans ((absEdgeObj_of_not_mem 𝒢 hR he z₁).symm.trans ha),
        (𝒢.pi1Obj_edgeRev_tgt hR e z₂).trans ((absEdgeObj_of_not_mem 𝒢 hR he z₂).symm.trans hb),
        ?_⟩
      rw [absEdgeMap_of_not_mem 𝒢 hR he]
      change _ = eqToHom _ ≫
        (𝒢.pi1Vtx hR (Γ.tgt (Γ.rev e))).map ((𝒢.α (Γ.rev e)).map (edgeRevMap 𝒢 e h)) ≫ eqToHom _
      rw [pi1Vtx_α_rev_edgeRevMap 𝒢 hR e h]
      simp [Category.assoc]

/-- Remark `\label{rem:welldef}` (b): `\mathcal{H}_{|e|} = e^{1-\varepsilon(e)}
\mathcal{H}_{\bar{e}} e^{\varepsilon(e)-1}`. -/
theorem mem_pi1AbsEdgeSubgroupoid_arrows_iff_rev {orient : Set Γ.E} (e : Γ.E)
    {a b : Pi1Obj 𝒢 hR} (f : a ⟶ b) :
    f ∈ (pi1AbsEdgeSubgroupoid 𝒢 hR orient e).arrows a b ↔
      ∃ (z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
        (ha : absEdgeObj 𝒢 hR orient e z₁ = a) (hb : absEdgeObj 𝒢 hR orient e z₂ = b)
        (k : (𝒢.pi1Vtx hR (Γ.tgt (Γ.rev e))).obj ((𝒢.α (Γ.rev e)).obj (𝒢.edgeRevObj e z₁)) ⟶
          (𝒢.pi1Vtx hR (Γ.tgt (Γ.rev e))).obj ((𝒢.α (Γ.rev e)).obj (𝒢.edgeRevObj e z₂))),
        k ∈ (pi1EdgeSubgroupoid 𝒢 hR (Γ.rev e)).arrows _ _ ∧
          f = eqToHom ha.symm ≫ Groupoid.inv (srcToAbsEdge 𝒢 hR orient e z₁) ≫
            eqToHom (𝒢.pi1Obj_edgeRev_tgt hR e z₁).symm ≫ k ≫
            eqToHom (𝒢.pi1Obj_edgeRev_tgt hR e z₂) ≫ srcToAbsEdge 𝒢 hR orient e z₂ ≫
            eqToHom hb := by
  rw [mem_pi1AbsEdgeSubgroupoid_arrows_iff_absEdgeMap 𝒢 hR e f]
  constructor
  · rintro ⟨z₁, z₂, h, ha, hb, rfl⟩
    refine ⟨z₁, z₂, ha, hb,
      (𝒢.pi1Vtx hR (Γ.tgt (Γ.rev e))).map ((𝒢.α (Γ.rev e)).map (edgeRevMap 𝒢 e h)),
      (Subgroupoid.mem_im_iff (𝒢.α (Γ.rev e) ⋙ 𝒢.pi1Vtx hR (Γ.tgt (Γ.rev e)))
        (pi1Edge_obj_injective 𝒢 hR (Γ.rev e)) _).mpr
        ⟨𝒢.edgeRevObj e z₁, 𝒢.edgeRevObj e z₂, edgeRevMap 𝒢 e h, rfl, rfl, by simp⟩, ?_⟩
    rw [pi1Vtx_α_rev_edgeRevMap 𝒢 hR e h]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hnat := srcToAbsEdge_natural 𝒢 hR orient e h
    rw [← Category.assoc ((𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h)), hnat]
    simp [Category.assoc]
  · rintro ⟨z₁, z₂, ha, hb, k, hk, rfl⟩
    obtain ⟨w₁, w₂, h, hw₁, hw₂, hk_eq⟩ :=
      (Subgroupoid.mem_im_iff (𝒢.α (Γ.rev e) ⋙ 𝒢.pi1Vtx hR (Γ.tgt (Γ.rev e)))
        (pi1Edge_obj_injective 𝒢 hR (Γ.rev e)) k).mp hk
    obtain rfl : w₁ = 𝒢.edgeRevObj e z₁ := pi1Edge_obj_injective 𝒢 hR (Γ.rev e) hw₁
    obtain rfl : w₂ = 𝒢.edgeRevObj e z₂ := pi1Edge_obj_injective 𝒢 hR (Γ.rev e) hw₂
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hk_eq
    have hc₁ : (groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e)).obj
        (𝒢.edgeRevObj e z₁) = z₁ := eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
    have hc₂ : (groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e)).obj
        (𝒢.edgeRevObj e z₂) = z₂ := eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
    let h' : z₁ ⟶ z₂ :=
      eqToHom hc₁.symm ≫
        (groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e)).map h ≫
        eqToHom hc₂
    have hrev_eq : edgeRevMap 𝒢 e h' = h :=
      groupoidCastFunctor_cancel 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e) h hc₁ hc₂
    refine ⟨z₁, z₂, h', ha, hb, ?_⟩
    have hmap : k = eqToHom (𝒢.pi1Obj_edgeRev_tgt hR e z₁) ≫
        (𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h') ≫
        eqToHom (𝒢.pi1Obj_edgeRev_tgt hR e z₂).symm := by
      rw [hk_eq, ← hrev_eq]; exact pi1Vtx_α_rev_edgeRevMap 𝒢 hR e h'
    rw [hmap]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hnat := srcToAbsEdge_natural 𝒢 hR orient e h'
    rw [← Category.assoc ((𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h')), hnat]
    simp [Category.assoc]

/-- Remark `\label{rem:welldef}` (c): `\mathcal{H}_{|e|}` equals the intersection of the
`e^{1-\varepsilon(e)}`-conjugate of `\mathcal{G}_{o(e)}` and the `e^{-\varepsilon(e)}`-conjugate
of `\mathcal{G}_{t(e)}`. -/
theorem mem_pi1AbsEdgeSubgroupoid_arrows_iff_inter {orient : Set Γ.E} (e : Γ.E)
    {a b : Pi1Obj 𝒢 hR} (f : a ⟶ b) :
    f ∈ (pi1AbsEdgeSubgroupoid 𝒢 hR orient e).arrows a b ↔
      (∃ (z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
        (ha : absEdgeObj 𝒢 hR orient e z₁ = a) (hb : absEdgeObj 𝒢 hR orient e z₂ = b)
        (k₁ : (𝒢.pi1Vtx hR (Γ.src e)).obj ((𝒢.αSrc e).obj z₁) ⟶
          (𝒢.pi1Vtx hR (Γ.src e)).obj ((𝒢.αSrc e).obj z₂)),
        k₁ ∈ (pi1VtxSubgroupoid 𝒢 hR (Γ.src e)).arrows _ _ ∧
          f = eqToHom ha.symm ≫ Groupoid.inv (srcToAbsEdge 𝒢 hR orient e z₁) ≫ k₁ ≫
            srcToAbsEdge 𝒢 hR orient e z₂ ≫ eqToHom hb) ∧
      (∃ (z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
        (ha : absEdgeObj 𝒢 hR orient e z₁ = a) (hb : absEdgeObj 𝒢 hR orient e z₂ = b)
        (k₂ : (𝒢.pi1Vtx hR (Γ.tgt e)).obj ((𝒢.α e).obj z₁) ⟶
          (𝒢.pi1Vtx hR (Γ.tgt e)).obj ((𝒢.α e).obj z₂)),
        k₂ ∈ (pi1VtxSubgroupoid 𝒢 hR (Γ.tgt e)).arrows _ _ ∧
          f = eqToHom ha.symm ≫ Groupoid.inv (tgtToAbsEdge 𝒢 hR orient e z₁) ≫ k₂ ≫
            tgtToAbsEdge 𝒢 hR orient e z₂ ≫ eqToHom hb) := by
  constructor
  · intro hf
    obtain ⟨z₁, z₂, h, ha, hb, rfl⟩ :=
      (mem_pi1AbsEdgeSubgroupoid_arrows_iff_absEdgeMap 𝒢 hR e f).mp hf
    refine ⟨⟨z₁, z₂, ha, hb, (𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h),
      (Subgroupoid.mem_im_iff (𝒢.pi1Vtx hR (Γ.src e)) (pi1Vtx_obj_injective 𝒢 hR (Γ.src e)) _).mpr
        ⟨_, _, (𝒢.αSrc e).map h, rfl, rfl, by simp⟩, ?_⟩,
      ⟨z₁, z₂, ha, hb, (𝒢.pi1Vtx hR (Γ.tgt e)).map ((𝒢.α e).map h),
      (Subgroupoid.mem_im_iff (𝒢.pi1Vtx hR (Γ.tgt e)) (pi1Vtx_obj_injective 𝒢 hR (Γ.tgt e)) _).mpr
        ⟨_, _, (𝒢.α e).map h, rfl, rfl, by simp⟩, ?_⟩⟩
    · rw [← Category.assoc ((𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h)),
        srcToAbsEdge_natural 𝒢 hR orient e h]; simp [Category.assoc]
    · rw [← Category.assoc ((𝒢.pi1Vtx hR (Γ.tgt e)).map ((𝒢.α e).map h)),
        tgtToAbsEdge_natural 𝒢 hR orient e h]; simp [Category.assoc]
  · rintro ⟨⟨z₁, z₂, ha₁, hb₁, k₁, hk₁, hf₁⟩, ⟨w₁, w₂, ha₂, hb₂, k₂, hk₂, hf₂⟩⟩
    obtain rfl : w₁ = z₁ := absEdgeObj_injective 𝒢 hR orient e (ha₂.trans ha₁.symm)
    obtain rfl : w₂ = z₂ := absEdgeObj_injective 𝒢 hR orient e (hb₂.trans hb₁.symm)
    by_cases he : e ∈ orient
    · rw [pi1AbsEdgeSubgroupoid_def, absEdge_of_mem he, mem_pi1EdgeSubgroupoid_arrows_iff 𝒢 hR e f]
      subst ha₁ hb₁
      have hmem_tgt : f ∈ (pi1VtxSubgroupoid 𝒢 hR (Γ.tgt e)).arrows _ _ := by
        rw [hf₂, tgtToAbsEdge_of_mem 𝒢 hR he, tgtToAbsEdge_of_mem 𝒢 hR he]
        obtain ⟨u₁, u₂, g, hu₁, hu₂, hkg⟩ :=
          (Subgroupoid.mem_im_iff (𝒢.pi1Vtx hR (Γ.tgt e))
            (pi1Vtx_obj_injective 𝒢 hR (Γ.tgt e)) k₂).mp hk₂
        refine (Subgroupoid.mem_im_iff (𝒢.pi1Vtx hR (Γ.tgt e))
          (pi1Vtx_obj_injective 𝒢 hR (Γ.tgt e)) _).mpr
          ⟨u₁, u₂, g, hu₁.trans (absEdgeObj_of_mem 𝒢 hR he w₁).symm,
            hu₂.trans (absEdgeObj_of_mem 𝒢 hR he w₂).symm, ?_⟩
        rw [hkg]; simp [Groupoid.inv_eq_inv, Category.assoc]
      refine ⟨hmem_tgt, w₁, w₂, (absEdgeObj_of_mem 𝒢 hR he w₁).symm,
        (absEdgeObj_of_mem 𝒢 hR he w₂).symm, k₁, hk₁, ?_⟩
      rw [hf₁, srcToAbsEdge_of_mem 𝒢 hR he, srcToAbsEdge_of_mem 𝒢 hR he]
      simp [Groupoid.inv_eq_inv, Category.assoc]
    · rw [pi1AbsEdgeSubgroupoid_def, absEdge_of_not_mem he,
        mem_pi1EdgeSubgroupoid_arrows_iff 𝒢 hR (Γ.rev e) f]
      subst ha₁ hb₁
      have hmem_src : f ∈ (pi1VtxSubgroupoid 𝒢 hR (Γ.tgt (Γ.rev e))).arrows _ _ := by
        rw [hf₁, srcToAbsEdge_of_not_mem 𝒢 hR he, srcToAbsEdge_of_not_mem 𝒢 hR he]
        obtain ⟨u₁, u₂, g, hu₁, hu₂, hkg⟩ :=
          (Subgroupoid.mem_im_iff (𝒢.pi1Vtx hR (Γ.src e))
            (pi1Vtx_obj_injective 𝒢 hR (Γ.src e)) k₁).mp hk₁
        have hu₁' : (𝒢.pi1Vtx hR (Γ.tgt (Γ.rev e))).obj
              ((groupoidCastFunctor 𝒢.vertexGroupoid (Γ.tgt_rev e).symm).obj u₁) =
            (𝒢.pi1Vtx hR (Γ.src e)).obj ((𝒢.αSrc e).obj w₁) :=
          (pi1Vtx_obj_cast 𝒢 hR (Γ.tgt_rev e).symm u₁).trans hu₁
        have hu₂' : (𝒢.pi1Vtx hR (Γ.tgt (Γ.rev e))).obj
              ((groupoidCastFunctor 𝒢.vertexGroupoid (Γ.tgt_rev e).symm).obj u₂) =
            (𝒢.pi1Vtx hR (Γ.src e)).obj ((𝒢.αSrc e).obj w₂) :=
          (pi1Vtx_obj_cast 𝒢 hR (Γ.tgt_rev e).symm u₂).trans hu₂
        refine (Subgroupoid.mem_im_iff (𝒢.pi1Vtx hR (Γ.tgt (Γ.rev e)))
          (pi1Vtx_obj_injective 𝒢 hR (Γ.tgt (Γ.rev e))) _).mpr
          ⟨(groupoidCastFunctor 𝒢.vertexGroupoid (Γ.tgt_rev e).symm).obj u₁,
            (groupoidCastFunctor 𝒢.vertexGroupoid (Γ.tgt_rev e).symm).obj u₂,
            (groupoidCastFunctor 𝒢.vertexGroupoid (Γ.tgt_rev e).symm).map g,
            hu₁'.trans (absEdgeObj_of_not_mem 𝒢 hR he w₁).symm,
            hu₂'.trans (absEdgeObj_of_not_mem 𝒢 hR he w₂).symm, ?_⟩
        rw [pi1Vtx_map_cast 𝒢 hR (Γ.tgt_rev e).symm g, hkg]
        simp only [Groupoid.inv_eq_inv, inv_eqToHom, Category.assoc, eqToHom_trans_assoc,
          eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
      refine ⟨hmem_src, 𝒢.edgeRevObj e w₁, 𝒢.edgeRevObj e w₂,
        (𝒢.pi1Obj_edgeRev_tgt hR e w₁).trans (absEdgeObj_of_not_mem 𝒢 hR he w₁).symm,
        (𝒢.pi1Obj_edgeRev_tgt hR e w₂).trans (absEdgeObj_of_not_mem 𝒢 hR he w₂).symm,
        eqToHom (𝒢.pi1Obj_edgeRev_src hR e w₁) ≫ k₂ ≫
          eqToHom (𝒢.pi1Obj_edgeRev_src hR e w₂).symm, ?_, ?_⟩
      · obtain ⟨u₁, u₂, g, hu₁, hu₂, hkg⟩ :=
          (Subgroupoid.mem_im_iff (𝒢.pi1Vtx hR (Γ.tgt e))
            (pi1Vtx_obj_injective 𝒢 hR (Γ.tgt e)) k₂).mp hk₂
        refine (Subgroupoid.mem_im_iff (𝒢.pi1Vtx hR (Γ.src (Γ.rev e)))
          (pi1Vtx_obj_injective 𝒢 hR (Γ.src (Γ.rev e))) _).mpr
          ⟨(groupoidCastFunctor 𝒢.vertexGroupoid (Γ.src_rev e).symm).obj u₁,
            (groupoidCastFunctor 𝒢.vertexGroupoid (Γ.src_rev e).symm).obj u₂,
            (groupoidCastFunctor 𝒢.vertexGroupoid (Γ.src_rev e).symm).map g,
            (pi1Vtx_obj_cast 𝒢 hR (Γ.src_rev e).symm u₁).trans
              (hu₁.trans (𝒢.pi1Obj_edgeRev_src hR e w₁).symm),
            (pi1Vtx_obj_cast 𝒢 hR (Γ.src_rev e).symm u₂).trans
              (hu₂.trans (𝒢.pi1Obj_edgeRev_src hR e w₂).symm), ?_⟩
        rw [pi1Vtx_map_cast 𝒢 hR (Γ.src_rev e).symm g, hkg]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      · rw [hf₂, tgtToAbsEdge_of_not_mem 𝒢 hR he, tgtToAbsEdge_of_not_mem 𝒢 hR he]
        have hinv_rev : ∀ z, Groupoid.inv (𝒢.pi1Edge hR (Γ.rev e) (𝒢.edgeRevObj e z)) =
            eqToHom (𝒢.pi1Obj_edgeRev_tgt hR e z) ≫ 𝒢.pi1Edge hR e z ≫
              eqToHom (𝒢.pi1Obj_edgeRev_src hR e z).symm := fun z ↦ by
          have h1 := 𝒢.pi1Edge_inv_eq_rev hR e z
          have h2 : 𝒢.pi1Edge hR (Γ.rev e) (𝒢.edgeRevObj e z) =
              eqToHom (𝒢.pi1Obj_edgeRev_src hR e z) ≫ Groupoid.inv (𝒢.pi1Edge hR e z) ≫
                eqToHom (𝒢.pi1Obj_edgeRev_tgt hR e z).symm := by
            rw [h1]; simp [Category.assoc]
          rw [h2]; simp [Groupoid.inv_eq_inv, Category.assoc]
        rw [hinv_rev w₁,
          show 𝒢.pi1Edge hR (Γ.rev e) (𝒢.edgeRevObj e w₂) =
            eqToHom (𝒢.pi1Obj_edgeRev_src hR e w₂) ≫ Groupoid.inv (𝒢.pi1Edge hR e w₂) ≫
              eqToHom (𝒢.pi1Obj_edgeRev_tgt hR e w₂).symm by
            rw [𝒢.pi1Edge_inv_eq_rev hR e w₂]; simp [Category.assoc]]
        simp [Groupoid.inv_eq_inv, Category.assoc]

end Subgroupoids

end Papers.arxiv_2107_09576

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

public import Papers.arxiv_2107_09576.GraphOfGroupoids

/-!
# Free Groupoid of a Graph of Groupoids and Partial Left Transversals

Formalization of the presentation, universal property, and transversal systems in Section 7.1 of
dal Verme and Weigel, *Bass-Serre theory for groupoids* (`arXiv:2107.09576v2`), for an arbitrary
graph of groupoids `\mathcal{G}(\Gamma)` (without any wideness or spanning-tree assumption):

* **Free groupoid (`\label{ss:fundgpd}`, `\label{eq:reledges}`)**: Higgins's disjoint-union object
  space `FreeObj 𝒢`, generators `freeVtx` and `freeEdge`, relation `(R2)` (`freeEdge_r2`,
  `freeEdge_r2_conj`), edge reversal (`freeEdge_inv_eq_rev`), universal property
  (`FreeGroupoid.lift`, `FreeGroupoid.lift_unique`), and morphism induction
  (`FreeGroupoid.hom_ind`).
* **Partial left transversals (`\label{rem:leftransv}`)**: `IsPartialLeftTransversal`,
  `isPartialLeftTransversal_iff_isLeftTransversal`, `exists_isPartialLeftTransversal`,
  `TransversalSystem`, and canonical coset decomposition `TransversalSystem.decomp`.

Words, coset and length reductions, uniqueness of reduced words, and Britton's lemma are formalized
in `Papers.«arxiv-2107.09576».FreeGroupoidWords`.

## Formalization notes

* Section 7.1 (`arXiv:2107.09576v2`, Definition of `\mathcal{F}(\mathcal{G}(\Gamma))` and
  `\label{thm:uniqreducedword}`): using the collapsed root unit space `X` without `(R1)` merges
  distinct vertex units and breaks uniqueness of reduced words. Taking the disjoint union
  `FreeObj 𝒢` restores `unique_reduced_word` for every graph of groupoids.
-/

public section

universe u v w w' x x' y y'

namespace Papers.arxiv_2107_09576

open scoped Papers.arxiv_2107_09576

open CategoryTheory TauCeti

/-! ## 1. Presentation and Universal Property of the Free Groupoid `ℱ(𝒢(Γ))` -/

/-- Object space `\bigsqcup_{v \in \Gamma^0} \mathcal{G}_v^{(0)}` of the free groupoid
`\mathcal{F}(\mathcal{G}(\Gamma))`. -/
@[ext] structure FreeObj {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) : Type (max u w) where
  /-- Underlying vertex of `Γ`. -/
  vertex : Γ.V
  /-- Object in the vertex groupoid at `vertex`. -/
  obj : 𝒢.vertexGroupoid vertex

namespace GraphOfGroupoids
section EdgeRev
variable {Γ : TauCeti.SerreGraph.{u, v}} (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)

/-- Transport an object of `𝒢.edgeGroupoid [e]` to `𝒢.edgeGroupoid [Γ.rev e]`. -/
@[expose] def edgeRevObj (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    𝒢.edgeGroupoid (Γ.toGeomEdge (Γ.rev e)) :=
  Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm) z

theorem edgeRevObj_def (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    𝒢.edgeRevObj e z = Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm) z := rfl

private lemma cast_cancel_symm' {ι : Type*} (G : ι → Type*) {i₁ i₂ : ι} (h : i₁ = i₂)
    (a : G i₁) : Equiv.cast (congrArg G h.symm) (Equiv.cast (congrArg G h) a) = a := by
  subst h; rfl

theorem αSrc_rev_obj_edgeRevObj (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z) = (𝒢.α e).obj z := by
  rw [𝒢.αSrc_rev_obj, edgeRevObj, cast_cancel_symm' 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm z]

theorem α_rev_obj_edgeRevObj (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (𝒢.α (Γ.rev e)).obj (𝒢.edgeRevObj e z) =
      Equiv.cast (congrArg 𝒢.vertexGroupoid (Γ.tgt_rev e).symm) ((𝒢.αSrc e).obj z) := by
  rw [𝒢.α_rev_obj, edgeRevObj, cast_cancel_symm' 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm z]

/-- Source of the reversed edge generator equals the target of the forward edge generator. -/
theorem freeObj_edgeRev_src (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (⟨Γ.src (Γ.rev e), (𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z)⟩ : FreeObj 𝒢) =
      ⟨Γ.tgt e, (𝒢.α e).obj z⟩ :=
  FreeObj.ext rfl (heq_of_eq (𝒢.αSrc_rev_obj_edgeRevObj e z))

/-- Target of the reversed edge generator equals the source of the forward edge generator. -/
theorem freeObj_edgeRev_tgt (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (⟨Γ.tgt (Γ.rev e), (𝒢.α (Γ.rev e)).obj (𝒢.edgeRevObj e z)⟩ : FreeObj 𝒢) =
      ⟨Γ.src e, (𝒢.αSrc e).obj z⟩ := by
  refine FreeObj.ext (Γ.tgt_rev e) ?_; rw [𝒢.α_rev_obj_edgeRevObj]; exact cast_heq _ _

end EdgeRev
end GraphOfGroupoids

/-- Formal groupoid expressions generating `\mathcal{F}(\mathcal{G}(\Gamma))`. -/
inductive FreeExpr {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) :
    FreeObj 𝒢 → FreeObj 𝒢 → Type (max u v w w' x)
  | id (a : FreeObj 𝒢) : FreeExpr 𝒢 a a
  | vtx (v : Γ.V) {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y) : FreeExpr 𝒢 ⟨v, x⟩ ⟨v, y⟩
  | edge (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
      FreeExpr 𝒢 ⟨Γ.src e, (𝒢.αSrc e).obj z⟩ ⟨Γ.tgt e, (𝒢.α e).obj z⟩
  | comp {a b c : FreeObj 𝒢} : FreeExpr 𝒢 a b → FreeExpr 𝒢 b c → FreeExpr 𝒢 a c
  | inv {a b : FreeObj 𝒢} : FreeExpr 𝒢 a b → FreeExpr 𝒢 b a

namespace FreeExpr
variable {Γ : TauCeti.SerreGraph.{u, v}} {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}

/-- Cast endpoints of a `FreeExpr` along object equalities. -/
@[expose] def cast {a a' b b' : FreeObj 𝒢} (ha : a = a') (hb : b = b') (p : FreeExpr 𝒢 a b) :
    FreeExpr 𝒢 a' b' := by subst ha hb; exact p

@[simp] theorem cast_rfl {a b : FreeObj 𝒢} (p : FreeExpr 𝒢 a b) : p.cast rfl rfl = p := rfl

end FreeExpr

/-- Congruence on `FreeExpr 𝒢` imposing groupoid laws, vertex relations, edge reversal, and `(R2)`
(`\label{eq:reledges}`). -/
inductive FreeRel {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) :
    ∀ {a b : FreeObj 𝒢}, FreeExpr 𝒢 a b → FreeExpr 𝒢 a b → Prop
  | refl {a b : FreeObj 𝒢} (p : FreeExpr 𝒢 a b) : FreeRel 𝒢 p p
  | symm {a b : FreeObj 𝒢} {p q : FreeExpr 𝒢 a b} : FreeRel 𝒢 p q → FreeRel 𝒢 q p
  | trans {a b : FreeObj 𝒢} {p q r : FreeExpr 𝒢 a b} :
      FreeRel 𝒢 p q → FreeRel 𝒢 q r → FreeRel 𝒢 p r
  | comp_congr {a b c : FreeObj 𝒢} {p₁ p₂ : FreeExpr 𝒢 a b} {q₁ q₂ : FreeExpr 𝒢 b c} :
      FreeRel 𝒢 p₁ p₂ → FreeRel 𝒢 q₁ q₂ → FreeRel 𝒢 (.comp p₁ q₁) (.comp p₂ q₂)
  | inv_congr {a b : FreeObj 𝒢} {p₁ p₂ : FreeExpr 𝒢 a b} :
      FreeRel 𝒢 p₁ p₂ → FreeRel 𝒢 (.inv p₁) (.inv p₂)
  | id_comp {a b : FreeObj 𝒢} (p : FreeExpr 𝒢 a b) : FreeRel 𝒢 (.comp (.id a) p) p
  | comp_id {a b : FreeObj 𝒢} (p : FreeExpr 𝒢 a b) : FreeRel 𝒢 (.comp p (.id b)) p
  | assoc {a b c d : FreeObj 𝒢} (p : FreeExpr 𝒢 a b) (q : FreeExpr 𝒢 b c) (r : FreeExpr 𝒢 c d) :
      FreeRel 𝒢 (.comp (.comp p q) r) (.comp p (.comp q r))
  | inv_comp {a b : FreeObj 𝒢} (p : FreeExpr 𝒢 a b) : FreeRel 𝒢 (.comp (.inv p) p) (.id b)
  | comp_inv {a b : FreeObj 𝒢} (p : FreeExpr 𝒢 a b) : FreeRel 𝒢 (.comp p (.inv p)) (.id a)
  | vtx_id (v : Γ.V) (x : 𝒢.vertexGroupoid v) : FreeRel 𝒢 (.vtx v (𝟙 x)) (.id ⟨v, x⟩)
  | vtx_comp (v : Γ.V) {x y z : 𝒢.vertexGroupoid v} (g₁ : x ⟶ y) (g₂ : y ⟶ z) :
      FreeRel 𝒢 (.comp (.vtx v g₁) (.vtx v g₂)) (.vtx v (g₁ ≫ g₂))
  | edge_rev (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
      FreeRel 𝒢 (.inv (.edge e z))
        (FreeExpr.cast (𝒢.freeObj_edgeRev_src e z) (𝒢.freeObj_edgeRev_tgt e z)
          (.edge (Γ.rev e) (𝒢.edgeRevObj e z)))
  | r2 (e : Γ.E) {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
      FreeRel 𝒢 (.comp (.vtx (Γ.src e) ((𝒢.αSrc e).map h)) (.edge e z₂))
        (.comp (.edge e z₁) (.vtx (Γ.tgt e) ((𝒢.α e).map h)))

/-- Morphism sets of the free groupoid `\mathcal{F}(\mathcal{G}(\Gamma))`. -/
abbrev FreeHom {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (a b : FreeObj 𝒢) :
    Type (max u v w w' x) :=
  Quot (FreeRel 𝒢 (a := a) (b := b))

/-- The free groupoid structure on `FreeObj 𝒢`. -/
instance instGroupoidFreeObj {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) :
    Groupoid.{max u v w w' x} (FreeObj 𝒢) where
  Hom := FreeHom 𝒢
  id a := Quot.mk _ (.id a)
  comp := Quot.lift₂ (fun p q ↦ Quot.mk _ (.comp p q))
    (fun p _ _ hq ↦ Quot.sound (.comp_congr (.refl p) hq))
    (fun _ _ q hp ↦ Quot.sound (.comp_congr hp (.refl q)))
  id_comp f := Quot.inductionOn f fun p ↦ Quot.sound (.id_comp p)
  comp_id f := Quot.inductionOn f fun p ↦ Quot.sound (.comp_id p)
  assoc f g h := Quot.inductionOn f fun p ↦ Quot.inductionOn g fun q ↦
    Quot.inductionOn h fun r ↦ Quot.sound (.assoc p q r)
  inv := Quot.lift (fun p ↦ Quot.mk _ (.inv p)) (fun _ _ hp ↦ Quot.sound (.inv_congr hp))
  inv_comp f := Quot.inductionOn f fun p ↦ Quot.sound (.inv_comp p)
  comp_inv f := Quot.inductionOn f fun p ↦ Quot.sound (.comp_inv p)

namespace GraphOfGroupoids
section FreeGen
variable {Γ : TauCeti.SerreGraph.{u, v}} (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)

/-- Morphism action of the canonical vertex inclusion `𝒢.vertexGroupoid v ⥤ FreeObj 𝒢`. -/
def freeVtxMap (v : Γ.V) {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y) :
    (⟨v, x⟩ : FreeObj 𝒢) ⟶ ⟨v, y⟩ :=
  Quot.mk _ (.vtx v g)

@[simp] theorem freeVtxMap_id (v : Γ.V) (x : 𝒢.vertexGroupoid v) :
    𝒢.freeVtxMap v (𝟙 x) = 𝟙 (⟨v, x⟩ : FreeObj 𝒢) := Quot.sound (.vtx_id v x)

@[simp] theorem freeVtxMap_comp (v : Γ.V) {x y z : 𝒢.vertexGroupoid v} (g₁ : x ⟶ y) (g₂ : y ⟶ z) :
    𝒢.freeVtxMap v (g₁ ≫ g₂) = 𝒢.freeVtxMap v g₁ ≫ 𝒢.freeVtxMap v g₂ :=
  (Quot.sound (.vtx_comp v g₁ g₂)).symm

/-- Canonical inclusion functor `𝒢.vertexGroupoid v ⥤ FreeObj 𝒢`. -/
abbrev freeVtx (v : Γ.V) : 𝒢.vertexGroupoid v ⥤ FreeObj 𝒢 where
  obj x := ⟨v, x⟩
  map g := 𝒢.freeVtxMap v g
  map_id x := 𝒢.freeVtxMap_id v x
  map_comp g₁ g₂ := 𝒢.freeVtxMap_comp v g₁ g₂

/-- Canonical edge generator `e_z : ⟨src e, αSrc e z⟩ ⟶ ⟨tgt e, α e z⟩` in `FreeObj 𝒢`. -/
def freeEdge (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (⟨Γ.src e, (𝒢.αSrc e).obj z⟩ : FreeObj 𝒢) ⟶ ⟨Γ.tgt e, (𝒢.α e).obj z⟩ :=
  Quot.mk _ (.edge e z)

/-- Relation `(R2)` in multiplicative form:
`\alpha_{\bar{e}}(h) \gg e_{z_2} = e_{z_1} \gg \alpha_e(h)`. -/
theorem freeEdge_r2 (e : Γ.E) {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    (𝒢.freeVtx (Γ.src e)).map ((𝒢.αSrc e).map h) ≫ 𝒢.freeEdge e z₂ =
      𝒢.freeEdge e z₁ ≫ (𝒢.freeVtx (Γ.tgt e)).map ((𝒢.α e).map h) :=
  Quot.sound (.r2 e h)

/-- Relation `(R2)` in conjugation form (`\label{eq:reledges}`). -/
theorem freeEdge_r2_conj (e : Γ.E) {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    Groupoid.inv (𝒢.freeEdge e z₁) ≫ (𝒢.freeVtx (Γ.src e)).map ((𝒢.αSrc e).map h) ≫
        𝒢.freeEdge e z₂ =
      (𝒢.freeVtx (Γ.tgt e)).map ((𝒢.α e).map h) := by
  rw [𝒢.freeEdge_r2 e h, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]

private lemma quot_mk_cast {a a' b b' : FreeObj 𝒢} (ha : a = a') (hb : b = b')
    (p : FreeExpr 𝒢 a b) :
    (Quot.mk (FreeRel 𝒢) (p.cast ha hb) : a' ⟶ b') =
      eqToHom ha.symm ≫ (Quot.mk (FreeRel 𝒢) p : a ⟶ b) ≫ eqToHom hb := by
  subst ha hb; simp

/-- Inversion of an edge generator equals the reversed edge generator up to object equalities. -/
theorem freeEdge_inv_eq_rev (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    Groupoid.inv (𝒢.freeEdge e z) =
      eqToHom (𝒢.freeObj_edgeRev_src e z).symm ≫
        𝒢.freeEdge (Γ.rev e) (𝒢.edgeRevObj e z) ≫
        eqToHom (𝒢.freeObj_edgeRev_tgt e z) := by
  have h1 : Groupoid.inv (𝒢.freeEdge e z) =
      Quot.mk (FreeRel 𝒢) (FreeExpr.cast (𝒢.freeObj_edgeRev_src e z)
        (𝒢.freeObj_edgeRev_tgt e z) (.edge (Γ.rev e) (𝒢.edgeRevObj e z))) :=
    Quot.sound (.edge_rev e z)
  rw [h1, quot_mk_cast]; rfl

end FreeGen
end GraphOfGroupoids

namespace FreeExpr
variable {Γ : TauCeti.SerreGraph.{u, v}} {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}
variable {H : Type y} [Groupoid.{y'} H]

/-- Evaluate a formal expression `FreeExpr 𝒢 a b` in a target groupoid `H`. -/
@[expose] def lift (objMap : FreeObj 𝒢 → H) (vtxMap : ∀ v : Γ.V, 𝒢.vertexGroupoid v ⥤ H)
    (vtxMap_obj : ∀ (v : Γ.V) (x : 𝒢.vertexGroupoid v), (vtxMap v).obj x = objMap ⟨v, x⟩)
    (edgeMap : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)),
      objMap ⟨Γ.src e, (𝒢.αSrc e).obj z⟩ ⟶ objMap ⟨Γ.tgt e, (𝒢.α e).obj z⟩) :
    ∀ {a b : FreeObj 𝒢}, FreeExpr 𝒢 a b → (objMap a ⟶ objMap b)
  | _, _, .id a => 𝟙 (objMap a)
  | _, _, @FreeExpr.vtx _ _ v x y g =>
      eqToHom (vtxMap_obj v x).symm ≫ (vtxMap v).map g ≫ eqToHom (vtxMap_obj v y)
  | _, _, .edge e z => edgeMap e z
  | _, _, .comp p q =>
      lift objMap vtxMap vtxMap_obj edgeMap p ≫ lift objMap vtxMap vtxMap_obj edgeMap q
  | _, _, .inv p => Groupoid.inv (lift objMap vtxMap vtxMap_obj edgeMap p)

theorem lift_cast (objMap : FreeObj 𝒢 → H) (vtxMap : ∀ v : Γ.V, 𝒢.vertexGroupoid v ⥤ H)
    (vtxMap_obj : ∀ (v : Γ.V) (x : 𝒢.vertexGroupoid v), (vtxMap v).obj x = objMap ⟨v, x⟩)
    (edgeMap : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)),
      objMap ⟨Γ.src e, (𝒢.αSrc e).obj z⟩ ⟶ objMap ⟨Γ.tgt e, (𝒢.α e).obj z⟩)
    {a a' b b' : FreeObj 𝒢} (ha : a = a') (hb : b = b') (p : FreeExpr 𝒢 a b) :
    lift objMap vtxMap vtxMap_obj edgeMap (p.cast ha hb) =
      eqToHom (congrArg objMap ha).symm ≫
        lift objMap vtxMap vtxMap_obj edgeMap p ≫ eqToHom (congrArg objMap hb) := by
  subst ha hb; simp

end FreeExpr

namespace FreeGroupoid
section Lift
variable {Γ : TauCeti.SerreGraph.{u, v}} {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}
variable {H : Type y} [Groupoid.{y'} H]
variable (objMap : FreeObj 𝒢 → H) (vtxMap : ∀ v : Γ.V, 𝒢.vertexGroupoid v ⥤ H)
variable (vtxMap_obj : ∀ (v : Γ.V) (x : 𝒢.vertexGroupoid v), (vtxMap v).obj x = objMap ⟨v, x⟩)
variable (edgeMap : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)),
  objMap ⟨Γ.src e, (𝒢.αSrc e).obj z⟩ ⟶ objMap ⟨Γ.tgt e, (𝒢.α e).obj z⟩)
variable (edgeMap_rev : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)),
  Groupoid.inv (edgeMap e z) =
    eqToHom (congrArg objMap (𝒢.freeObj_edgeRev_src e z)).symm ≫
      edgeMap (Γ.rev e) (𝒢.edgeRevObj e z) ≫
      eqToHom (congrArg objMap (𝒢.freeObj_edgeRev_tgt e z)))
variable (edgeMap_r2 : ∀ (e : Γ.E) {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂),
  eqToHom (vtxMap_obj (Γ.src e) ((𝒢.αSrc e).obj z₁)).symm ≫
      (vtxMap (Γ.src e)).map ((𝒢.αSrc e).map h) ≫
      eqToHom (vtxMap_obj (Γ.src e) ((𝒢.αSrc e).obj z₂)) ≫ edgeMap e z₂ =
    edgeMap e z₁ ≫
      eqToHom (vtxMap_obj (Γ.tgt e) ((𝒢.α e).obj z₁)).symm ≫
      (vtxMap (Γ.tgt e)).map ((𝒢.α e).map h) ≫
      eqToHom (vtxMap_obj (Γ.tgt e) ((𝒢.α e).obj z₂)))

include edgeMap_rev edgeMap_r2 in
/-- Soundness of `FreeExpr.lift` with respect to `FreeRel 𝒢`. -/
theorem lift_sound {a b : FreeObj 𝒢} {p q : FreeExpr 𝒢 a b} (hr : FreeRel 𝒢 p q) :
    FreeExpr.lift objMap vtxMap vtxMap_obj edgeMap p =
      FreeExpr.lift objMap vtxMap vtxMap_obj edgeMap q := by
  induction hr with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_congr _ _ ih₁ ih₂ => dsimp [FreeExpr.lift]; rw [ih₁, ih₂]
  | inv_congr _ ih => dsimp [FreeExpr.lift]; rw [ih]
  | id_comp _ | comp_id _ | inv_comp _ | comp_inv _ | vtx_id _ _ => simp [FreeExpr.lift]
  | assoc _ _ _ | vtx_comp _ _ _ => simp [FreeExpr.lift, Category.assoc]
  | edge_rev e z => dsimp [FreeExpr.lift]; rw [FreeExpr.lift_cast]; exact edgeMap_rev e z
  | r2 e h => dsimp [FreeExpr.lift]; simpa only [Category.assoc] using edgeMap_r2 e h

include edgeMap_rev edgeMap_r2 in
/-- Universal property of `\mathcal{F}(\mathcal{G}(\Gamma))`: vertex functors and edge morphisms
respecting edge reversal and `(R2)` induce a functor `FreeObj 𝒢 ⥤ H`. -/
@[expose] def lift : FreeObj 𝒢 ⥤ H where
  obj := objMap
  map := Quot.lift (FreeExpr.lift objMap vtxMap vtxMap_obj edgeMap)
    (fun _ _ hr ↦ lift_sound objMap vtxMap vtxMap_obj edgeMap edgeMap_rev edgeMap_r2 hr)
  map_id _ := rfl
  map_comp f g := Quot.inductionOn f fun _ ↦ Quot.inductionOn g fun _ ↦ rfl

@[simp] theorem lift_obj (a : FreeObj 𝒢) :
    (lift objMap vtxMap vtxMap_obj edgeMap edgeMap_rev edgeMap_r2).obj a = objMap a := rfl

@[simp] theorem lift_map_freeVtx (v : Γ.V) {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y) :
    (lift objMap vtxMap vtxMap_obj edgeMap edgeMap_rev edgeMap_r2).map ((𝒢.freeVtx v).map g) =
      eqToHom (vtxMap_obj v x).symm ≫ (vtxMap v).map g ≫ eqToHom (vtxMap_obj v y) := by
  dsimp only [lift, GraphOfGroupoids.freeVtx, GraphOfGroupoids.freeVtxMap, FreeExpr.lift]

@[simp] theorem lift_map_freeEdge (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (lift objMap vtxMap vtxMap_obj edgeMap edgeMap_rev edgeMap_r2).map (𝒢.freeEdge e z) =
      edgeMap e z := by
  dsimp only [lift, GraphOfGroupoids.freeEdge, FreeExpr.lift]

end Lift

private lemma heq_of_eqToHom_conj {C : Type*} [Category C] {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {f : a₁ ⟶ b₁} {g : a₂ ⟶ b₂}
    (h : eqToHom ha.symm ≫ f ≫ eqToHom hb = g) : HEq f g := by
  subst ha hb; simpa using h

/-- Uniqueness part of the universal property of `FreeObj 𝒢`. -/
theorem lift_unique {Γ : TauCeti.SerreGraph.{u, v}} {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}
    {H : Type y} [Groupoid.{y'} H] {F₁ F₂ : FreeObj 𝒢 ⥤ H}
    (hobj : ∀ a : FreeObj 𝒢, F₁.obj a = F₂.obj a)
    (hvtx : ∀ (v : Γ.V) {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y),
      eqToHom (hobj ⟨v, x⟩).symm ≫ F₁.map ((𝒢.freeVtx v).map g) ≫ eqToHom (hobj ⟨v, y⟩) =
        F₂.map ((𝒢.freeVtx v).map g))
    (hedge : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)),
      eqToHom (hobj ⟨Γ.src e, (𝒢.αSrc e).obj z⟩).symm ≫ F₁.map (𝒢.freeEdge e z) ≫
          eqToHom (hobj ⟨Γ.tgt e, (𝒢.α e).obj z⟩) =
        F₂.map (𝒢.freeEdge e z)) :
    F₁ = F₂ := by
  refine Functor.hext hobj fun a b f ↦ heq_of_eqToHom_conj (hobj a) (hobj b) ?_
  induction f using Quot.ind with
  | _ p =>
    induction p with
    | id a => change eqToHom (hobj a).symm ≫ F₁.map (𝟙 a) ≫ eqToHom (hobj a) = F₂.map (𝟙 a); simp
    | vtx v g => exact hvtx v g
    | edge e z => exact hedge e z
    | comp p q ihp ihq =>
        let fp : FreeHom 𝒢 _ _ := Quot.mk _ p; let fq : FreeHom 𝒢 _ _ := Quot.mk _ q
        change eqToHom (hobj _).symm ≫ F₁.map (fp ≫ fq) ≫ eqToHom (hobj _) = F₂.map (fp ≫ fq)
        rw [F₁.map_comp, F₂.map_comp, ← ihp, ← ihq]; simp [fp, fq, Category.assoc]
    | inv p ih =>
        let q : FreeHom 𝒢 _ _ := Quot.mk _ p
        change eqToHom (hobj _).symm ≫ F₁.map (Groupoid.inv q) ≫ eqToHom (hobj _) =
          F₂.map (Groupoid.inv q)
        simp only [Groupoid.inv_eq_inv, Functor.map_inv]
        refine IsIso.eq_inv_of_hom_inv_id ?_
        have h1 : eqToHom (hobj _).symm ≫ F₁.map q ≫ eqToHom (hobj _) = F₂.map q := ih
        rw [← h1]; simp [Category.assoc]

/-- Induction principle on morphisms of the free groupoid `FreeObj 𝒢`. -/
theorem hom_ind {Γ : TauCeti.SerreGraph.{u, v}} {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}
    {motive : ∀ {a b : FreeObj 𝒢}, (a ⟶ b) → Prop}
    (id : ∀ a, motive (𝟙 a))
    (vtx : ∀ (v : Γ.V) {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y), motive ((𝒢.freeVtx v).map g))
    (edge : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)), motive (𝒢.freeEdge e z))
    (comp : ∀ {a b c : FreeObj 𝒢} {f : a ⟶ b} {g : b ⟶ c}, motive f → motive g → motive (f ≫ g))
    (inv : ∀ {a b : FreeObj 𝒢} {f : a ⟶ b}, motive f → motive (Groupoid.inv f))
    {a b : FreeObj 𝒢} (f : a ⟶ b) : motive f := by
  induction f using Quot.ind with
  | _ p =>
    induction p with
    | id a => exact id a
    | vtx v g => exact vtx v g
    | edge e z => exact edge e z
    | comp _ _ ihp ihq => exact comp ihp ihq
    | inv _ ih => exact inv ih

end FreeGroupoid

/-! ## 2. Partial Left Transversals and Canonical Coset Decomposition -/

section PartialTransversal
variable {G : Type u} [Groupoid.{v} G]

private lemma id_mem_of_mem_objs {H : Subgroupoid G} {x : G} (hx : x ∈ H.objs) :
    𝟙 x ∈ H.arrows x x := by
  obtain ⟨f, hf⟩ := hx; simpa only [Groupoid.comp_inv] using H.mul hf (H.inv hf)

private lemma mem_cosetSet_symm {H : Subgroupoid G} {a b : Quiver.Total G}
    (hab : a ∈ cosetSet H b) : b ∈ cosetSet H a := by
  obtain ⟨h, hh, hr, heq⟩ := hab
  refine ⟨Groupoid.inv h, H.inv hh, hr.symm, ?_⟩
  rw [← Category.id_comp b.hom, ← Groupoid.inv_comp h, Category.assoc (Groupoid.inv h) h b.hom,
    ← heq]
  simp [Category.assoc]

private lemma mem_cosetSet_trans {H : Subgroupoid G} {a b c : Quiver.Total G}
    (hab : a ∈ cosetSet H b) (hbc : b ∈ cosetSet H c) : a ∈ cosetSet H c := by
  obtain ⟨h₁, hh₁, hr₁, heq₁⟩ := hab; obtain ⟨h₂, hh₂, hr₂, heq₂⟩ := hbc
  refine ⟨h₁ ≫ h₂, H.mul hh₁ hh₂, hr₁.trans hr₂, ?_⟩
  rw [← eqToHom_trans hr₁ hr₂, ← Category.assoc, heq₁, Category.assoc, heq₂, ← Category.assoc]

/-- A subset `T ⊆ Quiver.Total G` is a partial left transversal for an arbitrary subgroupoid
`H : Subgroupoid G` if every arrow in `T` starts in `H.objs`, `T` contains all identities on
`H.objs`, and every arrow starting in `H.objs` belongs to a unique coset represented in `T`
(`\label{rem:leftransv}`). -/
def IsPartialLeftTransversal (H : Subgroupoid G) (T : Set (Quiver.Total G)) : Prop :=
  (∀ t ∈ T, t.left ∈ H.objs) ∧
    (∀ x ∈ H.objs, (⟨x, x, 𝟙 x⟩ : Quiver.Total G) ∈ T) ∧
      ∀ a : Quiver.Total G, a.left ∈ H.objs →
        ∃! t : Quiver.Total G, t ∈ T ∧ a ∈ cosetSet H t

theorem isPartialLeftTransversal_def (H : Subgroupoid G) (T : Set (Quiver.Total G)) :
    IsPartialLeftTransversal H T ↔
      (∀ t ∈ T, t.left ∈ H.objs) ∧
        (∀ x ∈ H.objs, (⟨x, x, 𝟙 x⟩ : Quiver.Total G) ∈ T) ∧
          ∀ a : Quiver.Total G, a.left ∈ H.objs →
            ∃! t : Quiver.Total G, t ∈ T ∧ a ∈ cosetSet H t := by
  unfold IsPartialLeftTransversal; rfl

theorem IsPartialLeftTransversal.left_mem_objs {H : Subgroupoid G} {T : Set (Quiver.Total G)}
    (hT : IsPartialLeftTransversal H T) {t : Quiver.Total G} (ht : t ∈ T) : t.left ∈ H.objs :=
  ((isPartialLeftTransversal_def H T).mp hT).1 t ht

theorem IsPartialLeftTransversal.id_mem {H : Subgroupoid G} {T : Set (Quiver.Total G)}
    (hT : IsPartialLeftTransversal H T) {x : G} (hx : x ∈ H.objs) :
    (⟨x, x, 𝟙 x⟩ : Quiver.Total G) ∈ T :=
  ((isPartialLeftTransversal_def H T).mp hT).2.1 x hx

theorem IsPartialLeftTransversal.existsUnique {H : Subgroupoid G} {T : Set (Quiver.Total G)}
    (hT : IsPartialLeftTransversal H T) {a : Quiver.Total G} (ha : a.left ∈ H.objs) :
    ∃! t : Quiver.Total G, t ∈ T ∧ a ∈ cosetSet H t :=
  ((isPartialLeftTransversal_def H T).mp hT).2.2 a ha

/-- For a wide subgroupoid `H`, `IsPartialLeftTransversal H T` coincides with `IsLeftTransversal`.
-/
theorem isPartialLeftTransversal_iff_isLeftTransversal {H : Subgroupoid G} (hH : H.IsWide)
    {T : Set (Quiver.Total G)} :
    IsPartialLeftTransversal H T ↔ IsLeftTransversal H T := by
  have hall : ∀ x : G, x ∈ H.objs := fun x ↦ ⟨𝟙 x, hH.wide x⟩
  rw [isPartialLeftTransversal_def, isLeftTransversal_def]
  refine ⟨fun ⟨_, hid, hu⟩ ↦ ⟨fun x ↦ hid x (hall x), fun a ↦ ?_⟩,
    fun ⟨hid, hu⟩ ↦ ⟨fun t _ ↦ hall t.left, fun x _ ↦ hid x, fun a _ ↦ ?_⟩⟩
  · obtain ⟨t, ⟨ht, ha⟩, hU⟩ := hu a (hall a.left)
    exact ⟨t, ⟨ht, mem_cosetSet_symm ha⟩, fun t' ⟨ht', h'⟩ ↦ hU t' ⟨ht', mem_cosetSet_symm h'⟩⟩
  · obtain ⟨t, ⟨ht, ha⟩, hU⟩ := hu a
    exact ⟨t, ⟨ht, mem_cosetSet_symm ha⟩, fun t' ⟨ht', h'⟩ ↦ hU t' ⟨ht', mem_cosetSet_symm h'⟩⟩

/-- Every subgroupoid `H : Subgroupoid G` admits a partial left transversal. -/
theorem exists_isPartialLeftTransversal (H : Subgroupoid G) :
    ∃ T : Set (Quiver.Total G), IsPartialLeftTransversal H T := by
  classical
  let S := {a : Quiver.Total G // a.left ∈ H.objs}
  let s : Setoid S :=
    { r := fun a b ↦ a.1 ∈ cosetSet H b.1
      iseqv := ⟨fun a ↦ ⟨𝟙 a.1.left, id_mem_of_mem_objs a.2, rfl, by simp⟩,
        fun h ↦ mem_cosetSet_symm h, fun h₁ h₂ ↦ mem_cosetSet_trans h₁ h₂⟩ }
  let qR : _root_.Quotient s → G :=
    _root_.Quotient.lift (fun a : S ↦ a.1.right) fun _ _ ⟨_, _, hr, _⟩ ↦ hr
  let rep : _root_.Quotient s → S := fun c ↦
    if hr : qR c ∈ H.objs then
      if _root_.Quotient.mk s ⟨⟨qR c, qR c, 𝟙 (qR c)⟩, hr⟩ = c then
        ⟨⟨qR c, qR c, 𝟙 (qR c)⟩, hr⟩
      else _root_.Quotient.out c
    else _root_.Quotient.out c
  have hmk : ∀ c, _root_.Quotient.mk s (rep c) = c := fun c ↦ by
    dsimp only [rep]; split_ifs with _ h
    exacts [h, _root_.Quotient.out_eq c, _root_.Quotient.out_eq c]
  have hid : ∀ x (hx : x ∈ H.objs),
      (rep (_root_.Quotient.mk s ⟨⟨x, x, 𝟙 x⟩, hx⟩)).1 = ⟨x, x, 𝟙 x⟩ := fun x hx ↦ by
    dsimp only [rep]; split_ifs with hr h; exacts [rfl, absurd rfl h, absurd hx hr]
  refine ⟨Set.range (fun c ↦ (rep c).1), (isPartialLeftTransversal_def H _).mpr ⟨?_, ?_, ?_⟩⟩
  · rintro _ ⟨c, rfl⟩; exact (rep c).2
  · exact fun x hx ↦ ⟨_root_.Quotient.mk s ⟨⟨x, x, 𝟙 x⟩, hx⟩, hid x hx⟩
  · intro a ha
    let c := _root_.Quotient.mk s ⟨a, ha⟩
    refine ⟨(rep c).1, ⟨⟨c, rfl⟩, _root_.Quotient.exact (hmk c).symm⟩, ?_⟩
    rintro _ ⟨⟨c', rfl⟩, hat⟩
    have hc : c' = c := by rw [← hmk c']; exact _root_.Quotient.sound (mem_cosetSet_symm hat)
    rw [hc]

end PartialTransversal

/-- A system of partial left transversals `T e` for the edge subgroupoids `𝒢.edgeSubgroupoid e`
across all darts `e : Γ.E` (`\label{rem:leftransv}`). -/
structure TransversalSystem {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) where
  /-- Chosen partial left transversal for `𝒢.edgeSubgroupoid e` inside `𝒢.vertexGroupoid (Γ.tgt e)`.
  -/
  T : ∀ e : Γ.E, Set (Quiver.Total (𝒢.vertexGroupoid (Γ.tgt e)))
  /-- Each `T e` is a partial left transversal for `𝒢.edgeSubgroupoid e`. -/
  isPartialLeftTransversal : ∀ e : Γ.E, IsPartialLeftTransversal (𝒢.edgeSubgroupoid e) (T e)

namespace TransversalSystem
variable {Γ : TauCeti.SerreGraph.{u, v}} {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}

/-- Every object in the image of `𝒢.α e` belongs to the object set of `𝒢.edgeSubgroupoid e`. -/
theorem mem_edgeSubgroupoid_objs (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (𝒢.α e).obj z ∈ (𝒢.edgeSubgroupoid e).objs :=
  (Subgroupoid.mem_im_objs_iff (𝒢.α e) (𝒢.α_obj_injective e) _).mpr ⟨z, rfl⟩

/-- Every graph of groupoids admits a transversal system. -/
theorem nonempty (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) :
    Nonempty (TransversalSystem 𝒢) := by
  choose T hT using fun e : Γ.E ↦ exists_isPartialLeftTransversal (𝒢.edgeSubgroupoid e)
  exact ⟨⟨T, hT⟩⟩

/-- Canonical factorization `g = (𝒢.α e).map edgeHom ≫ transHom` of `g : (𝒢.α e).obj z ⟶ y`
relative to `TS` (`\label{eq:transg}`). -/
structure Decomp (TS : TransversalSystem 𝒢) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (y : 𝒢.vertexGroupoid (Γ.tgt e))
    (g : (𝒢.α e).obj z ⟶ y) where
  /-- Intermediate object in `𝒢.edgeGroupoid [e]`. -/
  mid : 𝒢.edgeGroupoid (Γ.toGeomEdge e)
  /-- Edge-groupoid factor `h : z ⟶ mid`. -/
  edgeHom : z ⟶ mid
  /-- Transversal representative `τ : (𝒢.α e).obj mid ⟶ y`. -/
  transHom : (𝒢.α e).obj mid ⟶ y
  /-- Membership of `transHom` in `TS.T e`. -/
  mem_T : (⟨(𝒢.α e).obj mid, y, transHom⟩ : Quiver.Total (𝒢.vertexGroupoid (Γ.tgt e))) ∈ TS.T e
  /-- Factorization identity `(𝒢.α e).map edgeHom ≫ transHom = g`. -/
  fac : (𝒢.α e).map edgeHom ≫ transHom = g

/-- Uniqueness of canonical coset decompositions relative to `TS`. -/
theorem Decomp.eq {TS : TransversalSystem 𝒢} {e : Γ.E}
    {z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} {y : 𝒢.vertexGroupoid (Γ.tgt e)}
    {g : (𝒢.α e).obj z ⟶ y} (d₁ d₂ : TS.Decomp e z y g) : d₁ = d₂ := by
  have hmem : ∀ d : TS.Decomp e z y g,
      (⟨(𝒢.α e).obj z, y, g⟩ : Quiver.Total (𝒢.vertexGroupoid (Γ.tgt e))) ∈
        cosetSet (𝒢.edgeSubgroupoid e) ⟨(𝒢.α e).obj d.mid, y, d.transHom⟩ := fun d ↦
    ⟨(𝒢.α e).map d.edgeHom, Subgroupoid.Map.Arrows.im d.edgeHom trivial, rfl, by simp [d.fac]⟩
  have ht := ((TS.isPartialLeftTransversal e).existsUnique (mem_edgeSubgroupoid_objs e z)).unique
    ⟨d₁.mem_T, hmem d₁⟩ ⟨d₂.mem_T, hmem d₂⟩
  obtain ⟨m₁, h₁, τ₁, _, hf₁⟩ := d₁; obtain ⟨m₂, h₂, τ₂, _, hf₂⟩ := d₂
  have hm : m₁ = m₂ := 𝒢.α_obj_injective e (congrArg Quiver.Total.left ht); subst hm
  have hτ : τ₁ = τ₂ := eq_of_heq (Quiver.Total.mk.inj ht).2.2; subst hτ
  have hh : h₁ = h₂ :=
    (𝒢.instFaithfulAlpha e).map_injective ((cancel_mono τ₁).mp (hf₁.trans hf₂.symm))
  subst hh; rfl

/-- Unpacked uniqueness of `(z', h, τ)` in `g = (𝒢.α e).map h ≫ τ` with `τ ∈ TS.T e`. -/
theorem decomp_unique (TS : TransversalSystem 𝒢) (e : Γ.E)
    {z z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} {y : 𝒢.vertexGroupoid (Γ.tgt e)}
    {g : (𝒢.α e).obj z ⟶ y} {h₁ : z ⟶ z₁} {h₂ : z ⟶ z₂}
    {τ₁ : (𝒢.α e).obj z₁ ⟶ y} {τ₂ : (𝒢.α e).obj z₂ ⟶ y}
    (hτ₁ : (⟨(𝒢.α e).obj z₁, y, τ₁⟩ : Quiver.Total (𝒢.vertexGroupoid (Γ.tgt e))) ∈ TS.T e)
    (hτ₂ : (⟨(𝒢.α e).obj z₂, y, τ₂⟩ : Quiver.Total (𝒢.vertexGroupoid (Γ.tgt e))) ∈ TS.T e)
    (hf₁ : (𝒢.α e).map h₁ ≫ τ₁ = g) (hf₂ : (𝒢.α e).map h₂ ≫ τ₂ = g) :
    ∃ hz : z₁ = z₂, h₁ ≫ eqToHom hz = h₂ ∧ eqToHom (congrArg (𝒢.α e).obj hz.symm) ≫ τ₁ = τ₂ := by
  have hEq : (⟨z₁, h₁, τ₁, hτ₁, hf₁⟩ : TS.Decomp e z y g) = ⟨z₂, h₂, τ₂, hτ₂, hf₂⟩ :=
    Decomp.eq _ _
  cases hEq; exact ⟨rfl, by simp, by simp⟩

private lemma exists_decomp (TS : TransversalSystem 𝒢) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) {y : 𝒢.vertexGroupoid (Γ.tgt e)}
    (g : (𝒢.α e).obj z ⟶ y) : Nonempty (TS.Decomp e z y g) := by
  obtain ⟨t, ⟨htT, ⟨k, hk, hr, hfac⟩⟩, _⟩ :=
    (TS.isPartialLeftTransversal e).existsUnique (a := ⟨(𝒢.α e).obj z, y, g⟩)
      (mem_edgeSubgroupoid_objs e z)
  obtain ⟨z', hz'⟩ := (Subgroupoid.mem_im_objs_iff (𝒢.α e) (𝒢.α_obj_injective e) t.left).mp
    ((TS.isPartialLeftTransversal e).left_mem_objs htT)
  obtain ⟨a₁, a₂, h, ha₁, ha₂, hk_eq⟩ :=
    (Subgroupoid.mem_im_iff (𝒢.α e) (𝒢.α_obj_injective e) k).mp hk
  have hz₁ : a₁ = z := 𝒢.α_obj_injective e ha₁
  have hz₂ : a₂ = z' := 𝒢.α_obj_injective e (ha₂.trans hz'.symm)
  subst hz₁ hz₂
  let τ : (𝒢.α e).obj a₂ ⟶ y := eqToHom ha₂ ≫ t.hom ≫ eqToHom hr.symm
  have ht_eq : (⟨(𝒢.α e).obj a₂, y, τ⟩ : Quiver.Total (𝒢.vertexGroupoid (Γ.tgt e))) = t := by
    obtain ⟨tl, tr, th⟩ := t; dsimp only at ha₂ hr τ; subst ha₂ hr; simp [τ]
  refine ⟨⟨a₂, h, τ, ht_eq.symm ▸ htT, ?_⟩⟩
  have hk' : k = (𝒢.α e).map h ≫ eqToHom ha₂ := by
    simpa only [eqToHom_refl, Category.id_comp] using hk_eq
  rw [show (𝒢.α e).map h ≫ τ = (k ≫ t.hom) ≫ eqToHom hr.symm by simp [τ, hk', Category.assoc],
    ← hfac]; simp [Category.assoc]

/-- The unique canonical coset decomposition of `g : (𝒢.α e).obj z ⟶ y` relative to `TS`. -/
noncomputable def decomp (TS : TransversalSystem 𝒢) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) {y : 𝒢.vertexGroupoid (Γ.tgt e)}
    (g : (𝒢.α e).obj z ⟶ y) : TS.Decomp e z y g :=
  Classical.choice (TS.exists_decomp e z g)

theorem decomp_eq_mk (TS : TransversalSystem 𝒢) (e : Γ.E)
    {z z' : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} {y : 𝒢.vertexGroupoid (Γ.tgt e)}
    {g : (𝒢.α e).obj z ⟶ y} (h : z ⟶ z') (τ : (𝒢.α e).obj z' ⟶ y)
    (hτ : (⟨(𝒢.α e).obj z', y, τ⟩ : Quiver.Total (𝒢.vertexGroupoid (Γ.tgt e))) ∈ TS.T e)
    (hf : (𝒢.α e).map h ≫ τ = g) : TS.decomp e z g = ⟨z', h, τ, hτ, hf⟩ := Decomp.eq _ _

theorem decomp_of_mem_T (TS : TransversalSystem 𝒢) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) {y : 𝒢.vertexGroupoid (Γ.tgt e)}
    (τ : (𝒢.α e).obj z ⟶ y)
    (hτ : (⟨(𝒢.α e).obj z, y, τ⟩ : Quiver.Total (𝒢.vertexGroupoid (Γ.tgt e))) ∈ TS.T e) :
    TS.decomp e z τ = ⟨z, 𝟙 z, τ, hτ, by simp⟩ := TS.decomp_eq_mk e (𝟙 z) τ hτ (by simp)

theorem decomp_map_comp (TS : TransversalSystem 𝒢) (e : Γ.E)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (k : z₁ ⟶ z₂)
    {y : 𝒢.vertexGroupoid (Γ.tgt e)} (g : (𝒢.α e).obj z₂ ⟶ y) :
    TS.decomp e z₁ ((𝒢.α e).map k ≫ g) =
      ⟨(TS.decomp e z₂ g).mid, k ≫ (TS.decomp e z₂ g).edgeHom,
        (TS.decomp e z₂ g).transHom, (TS.decomp e z₂ g).mem_T, by
          rw [Functor.map_comp, Category.assoc, (TS.decomp e z₂ g).fac]⟩ := Decomp.eq _ _

theorem decomp_map (TS : TransversalSystem 𝒢) (e : Γ.E)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (k : z₁ ⟶ z₂) :
    TS.decomp e z₁ ((𝒢.α e).map k) =
      ⟨z₂, k, 𝟙 ((𝒢.α e).obj z₂),
        (TS.isPartialLeftTransversal e).id_mem (mem_edgeSubgroupoid_objs e z₂), by simp⟩ :=
  Decomp.eq _ _

/-- The transversal factor of `TS.decomp e z g` is an identity arrow iff `g ∈ 𝒢.edgeSubgroupoid e`.
-/
theorem decomp_transHom_isId_iff (TS : TransversalSystem 𝒢) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) {y : 𝒢.vertexGroupoid (Γ.tgt e)}
    (g : (𝒢.α e).obj z ⟶ y) :
    (∃ hy : (𝒢.α e).obj (TS.decomp e z g).mid = y,
        (TS.decomp e z g).transHom = eqToHom hy) ↔
      g ∈ (𝒢.edgeSubgroupoid e).arrows ((𝒢.α e).obj z) y := by
  constructor
  · rintro ⟨hy, hτ⟩
    generalize TS.decomp e z g = d at hy hτ
    obtain ⟨m, h, τ, _, hfac⟩ := d; dsimp only at hy hτ; subst hy
    rw [hτ, eqToHom_refl, Category.comp_id] at hfac
    rw [← hfac]; exact Subgroupoid.Map.Arrows.im h trivial
  · intro hg
    obtain ⟨a₁, a₂, k, ha₁, ha₂, hkeq⟩ :=
      (Subgroupoid.mem_im_iff (𝒢.α e) (𝒢.α_obj_injective e) g).mp hg
    have hz₁ : a₁ = z := 𝒢.α_obj_injective e ha₁; subst hz₁
    have hmem : (⟨(𝒢.α e).obj a₂, y, eqToHom ha₂⟩ :
        Quiver.Total (𝒢.vertexGroupoid (Γ.tgt e))) ∈ TS.T e := by
      subst ha₂; exact (TS.isPartialLeftTransversal e).id_mem (mem_edgeSubgroupoid_objs e a₂)
    have hfac : (𝒢.α e).map k ≫ eqToHom ha₂ = g := by
      simpa only [eqToHom_refl, Category.id_comp] using hkeq.symm
    rw [TS.decomp_eq_mk e k (eqToHom ha₂) hmem hfac]; exact ⟨ha₂, rfl⟩

end TransversalSystem

end Papers.arxiv_2107_09576

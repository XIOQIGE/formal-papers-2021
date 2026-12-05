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

public import Papers.arxiv_2107_09576.FreeGroupoidWords

/-!
# Fundamental Groupoid of a Graph of Groupoids and Edge Subgroupoid Identities

Formalization of the fundamental groupoid `\pi_1(\mathcal{G}(\Gamma))`, its isomorphism with the
root full subgroupoid of the free groupoid `\mathcal{F}(\mathcal{G}(\Gamma))`, closed-word
Britton's lemma, and the edge-subgroupoid conjugation identities of Section 6.1–6.2 of dal Verme
and Weigel, *Bass-Serre theory for groupoids* (`arXiv:2107.09576v2`), for an arbitrary rooted graph
of groupoids `(\mathcal{G}(\Gamma), T, r)`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* **Fundamental groupoid (`\label{ss:fundgpd}`, `\label{eq:R1}`, `\label{eq:reledges}`)**:
  `Pi1Obj`, `Pi1Expr`, `Pi1Rel`, `Pi1Hom`, `instGroupoidPi1Obj`, `GraphOfGroupoids.pi1Vtx`,
  `GraphOfGroupoids.pi1Edge`, `GraphOfGroupoids.pi1Edge_r1`, `GraphOfGroupoids.pi1Edge_r2`,
  `GraphOfGroupoids.pi1Edge_r2_conj`, `GraphOfGroupoids.pi1Edge_inv_eq_rev`, `Pi1.lift`,
  `Pi1.lift_unique`, `Pi1.hom_ind`.
* **Root isomorphism and Britton's lemma**: `FreeRoot`, `treePathFreeHom`, `pi1ToFree`,
  `freeToPi1`, `pi1IsoFreeRoot`, `pi1ToFree_totalMap_injective`,
  `GraphOfGroupoids.pi1Vtx_totalMap_injective`, `pi1_britton_lemma_eqToHom`, `pi1_britton_lemma`.
-/

public section

universe u v w w' x x' y y'

namespace Papers.arxiv_2107_09576

open scoped Papers.arxiv_2107_09576

open CategoryTheory TauCeti

/-! ## 1. Presentation and Universal Property of `\pi_1(\mathcal{G}(\Gamma), T, r)` -/

/-- Object space `X = \mathcal{G}_r^{(0)}` (`\label{eq:X}`) of the fundamental groupoid
`\pi_1(\mathcal{G}(\Gamma), T, r)` of a rooted graph of groupoids. -/
@[ext] structure Pi1Obj {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)
    {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r) : Type w where
  /-- Underlying object in the root vertex groupoid `\mathcal{G}_r`. -/
  obj : 𝒢.vertexGroupoid r

namespace GraphOfGroupoids
section Pi1ObjEq
variable {Γ : TauCeti.SerreGraph.{u, v}} (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)
variable {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r)

private lemma rootObj_cast {v₁ v₂ : Γ.V} (hv : v₁ = v₂) (x : 𝒢.vertexGroupoid v₁) :
    𝒢.rootObj hR v₂ (Equiv.cast (congrArg 𝒢.vertexGroupoid hv) x) = 𝒢.rootObj hR v₁ x := by
  subst hv; rfl

/-- Source of the reversed edge generator in `Pi1Obj` equals the target of the forward edge
generator. -/
theorem pi1Obj_edgeRev_src (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (⟨𝒢.rootObj hR (Γ.src (Γ.rev e)) ((𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z))⟩ :
        Pi1Obj 𝒢 hR) =
      ⟨𝒢.rootObj hR (Γ.tgt e) ((𝒢.α e).obj z)⟩ :=
  Pi1Obj.ext (congrArg (𝒢.rootObj hR (Γ.tgt e)) (𝒢.αSrc_rev_obj_edgeRevObj e z))

/-- Target of the reversed edge generator in `Pi1Obj` equals the source of the forward edge
generator. -/
theorem pi1Obj_edgeRev_tgt (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (⟨𝒢.rootObj hR (Γ.tgt (Γ.rev e)) ((𝒢.α (Γ.rev e)).obj (𝒢.edgeRevObj e z))⟩ :
        Pi1Obj 𝒢 hR) =
      ⟨𝒢.rootObj hR (Γ.src e) ((𝒢.αSrc e).obj z)⟩ := by
  apply Pi1Obj.ext
  rw [𝒢.α_rev_obj_edgeRevObj, rootObj_cast 𝒢 hR (Γ.tgt_rev e).symm]

end Pi1ObjEq
end GraphOfGroupoids

/-- Formal groupoid expressions generating `\pi_1(\mathcal{G}(\Gamma), T, r)`. -/
inductive Pi1Expr {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)
    {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r) :
    Pi1Obj 𝒢 hR → Pi1Obj 𝒢 hR → Type (max u v w w' x)
  | id (a : Pi1Obj 𝒢 hR) : Pi1Expr 𝒢 hR a a
  | vtx (v : Γ.V) {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y) :
      Pi1Expr 𝒢 hR ⟨𝒢.rootObj hR v x⟩ ⟨𝒢.rootObj hR v y⟩
  | edge (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
      Pi1Expr 𝒢 hR ⟨𝒢.rootObj hR (Γ.src e) ((𝒢.αSrc e).obj z)⟩
        ⟨𝒢.rootObj hR (Γ.tgt e) ((𝒢.α e).obj z)⟩
  | comp {a b c : Pi1Obj 𝒢 hR} : Pi1Expr 𝒢 hR a b → Pi1Expr 𝒢 hR b c → Pi1Expr 𝒢 hR a c
  | inv {a b : Pi1Obj 𝒢 hR} : Pi1Expr 𝒢 hR a b → Pi1Expr 𝒢 hR b a

namespace Pi1Expr
variable {Γ : TauCeti.SerreGraph.{u, v}} {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}
variable {T : Γ.SpanningTree} {r : Γ.V} {hR : 𝒢.IsRootedAt T r}

/-- Cast endpoints of a `Pi1Expr` along object equalities. -/
@[expose] def cast {a a' b b' : Pi1Obj 𝒢 hR} (ha : a = a') (hb : b = b')
    (p : Pi1Expr 𝒢 hR a b) : Pi1Expr 𝒢 hR a' b' := by subst ha hb; exact p

@[simp] theorem cast_rfl {a b : Pi1Obj 𝒢 hR} (p : Pi1Expr 𝒢 hR a b) : p.cast rfl rfl = p := rfl

end Pi1Expr

/-- Congruence on `Pi1Expr 𝒢 hR` imposing groupoid laws, vertex relations, edge reversal, `(R1)`
(`\label{eq:R1}`), and `(R2)` (`\label{eq:reledges}`). -/
inductive Pi1Rel {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)
    {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r) :
    ∀ {a b : Pi1Obj 𝒢 hR}, Pi1Expr 𝒢 hR a b → Pi1Expr 𝒢 hR a b → Prop
  | refl {a b : Pi1Obj 𝒢 hR} (p : Pi1Expr 𝒢 hR a b) : Pi1Rel 𝒢 hR p p
  | symm {a b : Pi1Obj 𝒢 hR} {p q : Pi1Expr 𝒢 hR a b} : Pi1Rel 𝒢 hR p q → Pi1Rel 𝒢 hR q p
  | trans {a b : Pi1Obj 𝒢 hR} {p q s : Pi1Expr 𝒢 hR a b} :
      Pi1Rel 𝒢 hR p q → Pi1Rel 𝒢 hR q s → Pi1Rel 𝒢 hR p s
  | comp_congr {a b c : Pi1Obj 𝒢 hR} {p₁ p₂ : Pi1Expr 𝒢 hR a b} {q₁ q₂ : Pi1Expr 𝒢 hR b c} :
      Pi1Rel 𝒢 hR p₁ p₂ → Pi1Rel 𝒢 hR q₁ q₂ → Pi1Rel 𝒢 hR (.comp p₁ q₁) (.comp p₂ q₂)
  | inv_congr {a b : Pi1Obj 𝒢 hR} {p₁ p₂ : Pi1Expr 𝒢 hR a b} :
      Pi1Rel 𝒢 hR p₁ p₂ → Pi1Rel 𝒢 hR (.inv p₁) (.inv p₂)
  | id_comp {a b : Pi1Obj 𝒢 hR} (p : Pi1Expr 𝒢 hR a b) : Pi1Rel 𝒢 hR (.comp (.id a) p) p
  | comp_id {a b : Pi1Obj 𝒢 hR} (p : Pi1Expr 𝒢 hR a b) : Pi1Rel 𝒢 hR (.comp p (.id b)) p
  | assoc {a b c d : Pi1Obj 𝒢 hR} (p : Pi1Expr 𝒢 hR a b) (q : Pi1Expr 𝒢 hR b c)
      (s : Pi1Expr 𝒢 hR c d) :
      Pi1Rel 𝒢 hR (.comp (.comp p q) s) (.comp p (.comp q s))
  | inv_comp {a b : Pi1Obj 𝒢 hR} (p : Pi1Expr 𝒢 hR a b) : Pi1Rel 𝒢 hR (.comp (.inv p) p) (.id b)
  | comp_inv {a b : Pi1Obj 𝒢 hR} (p : Pi1Expr 𝒢 hR a b) : Pi1Rel 𝒢 hR (.comp p (.inv p)) (.id a)
  | vtx_id (v : Γ.V) (x : 𝒢.vertexGroupoid v) :
      Pi1Rel 𝒢 hR (.vtx v (𝟙 x)) (.id ⟨𝒢.rootObj hR v x⟩)
  | vtx_comp (v : Γ.V) {x y z : 𝒢.vertexGroupoid v} (g₁ : x ⟶ y) (g₂ : y ⟶ z) :
      Pi1Rel 𝒢 hR (.comp (.vtx v g₁) (.vtx v g₂)) (.vtx v (g₁ ≫ g₂))
  | edge_rev (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
      Pi1Rel 𝒢 hR (.inv (.edge e z))
        (Pi1Expr.cast (𝒢.pi1Obj_edgeRev_src hR e z) (𝒢.pi1Obj_edgeRev_tgt hR e z)
          (.edge (Γ.rev e) (𝒢.edgeRevObj e z)))
  | r1 {e : Γ.E} (he : e ∈ T.darts) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
      Pi1Rel 𝒢 hR (.edge e z)
        (Pi1Expr.cast rfl (congrArg Pi1Obj.mk (𝒢.rootObj_α_eq_αSrc hR he z).symm) (.id _))
  | r2 (e : Γ.E) {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
      Pi1Rel 𝒢 hR (.comp (.vtx (Γ.src e) ((𝒢.αSrc e).map h)) (.edge e z₂))
        (.comp (.edge e z₁) (.vtx (Γ.tgt e) ((𝒢.α e).map h)))

/-- Morphism sets of the fundamental groupoid `\pi_1(\mathcal{G}(\Gamma), T, r)`. -/
abbrev Pi1Hom {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)
    {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r)
    (a b : Pi1Obj 𝒢 hR) : Type (max u v w w' x) :=
  Quot (Pi1Rel 𝒢 hR (a := a) (b := b))

/-- The fundamental groupoid structure on `Pi1Obj 𝒢 hR`. -/
instance instGroupoidPi1Obj {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)
    {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r) :
    Groupoid.{max u v w w' x} (Pi1Obj 𝒢 hR) where
  Hom := Pi1Hom 𝒢 hR
  id a := Quot.mk _ (.id a)
  comp := Quot.lift₂ (fun p q ↦ Quot.mk _ (.comp p q))
    (fun p _ _ hq ↦ Quot.sound (.comp_congr (.refl p) hq))
    (fun _ _ q hp ↦ Quot.sound (.comp_congr hp (.refl q)))
  id_comp f := Quot.inductionOn f fun p ↦ Quot.sound (.id_comp p)
  comp_id f := Quot.inductionOn f fun p ↦ Quot.sound (.comp_id p)
  assoc f g h := Quot.inductionOn f fun p ↦ Quot.inductionOn g fun q ↦
    Quot.inductionOn h fun s ↦ Quot.sound (.assoc p q s)
  inv := Quot.lift (fun p ↦ Quot.mk _ (.inv p)) (fun _ _ hp ↦ Quot.sound (.inv_congr hp))
  inv_comp f := Quot.inductionOn f fun p ↦ Quot.sound (.inv_comp p)
  comp_inv f := Quot.inductionOn f fun p ↦ Quot.sound (.comp_inv p)

namespace GraphOfGroupoids
section Pi1Gen
variable {Γ : TauCeti.SerreGraph.{u, v}} (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)
variable {T : Γ.SpanningTree} {r : Γ.V} (hR : 𝒢.IsRootedAt T r)

/-- Morphism action of the canonical vertex inclusion `𝒢.vertexGroupoid v ⥤ Pi1Obj 𝒢 hR`. -/
def pi1VtxMap (v : Γ.V) {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y) :
    (⟨𝒢.rootObj hR v x⟩ : Pi1Obj 𝒢 hR) ⟶ ⟨𝒢.rootObj hR v y⟩ :=
  Quot.mk _ (.vtx v g)

@[simp] theorem pi1VtxMap_id (v : Γ.V) (x : 𝒢.vertexGroupoid v) :
    𝒢.pi1VtxMap hR v (𝟙 x) = 𝟙 (⟨𝒢.rootObj hR v x⟩ : Pi1Obj 𝒢 hR) :=
  Quot.sound (.vtx_id v x)

@[simp] theorem pi1VtxMap_comp (v : Γ.V) {x y z : 𝒢.vertexGroupoid v} (g₁ : x ⟶ y) (g₂ : y ⟶ z) :
    𝒢.pi1VtxMap hR v (g₁ ≫ g₂) = 𝒢.pi1VtxMap hR v g₁ ≫ 𝒢.pi1VtxMap hR v g₂ :=
  (Quot.sound (.vtx_comp v g₁ g₂)).symm

/-- Canonical vertex functor `𝒢.vertexGroupoid v ⥤ Pi1Obj 𝒢 hR`. -/
noncomputable abbrev pi1Vtx (v : Γ.V) : 𝒢.vertexGroupoid v ⥤ Pi1Obj 𝒢 hR where
  obj x := ⟨𝒢.rootObj hR v x⟩
  map g := 𝒢.pi1VtxMap hR v g
  map_id x := 𝒢.pi1VtxMap_id hR v x
  map_comp g₁ g₂ := 𝒢.pi1VtxMap_comp hR v g₁ g₂

/-- Canonical edge generator `e_z` in `Pi1Obj 𝒢 hR`. -/
def pi1Edge (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (⟨𝒢.rootObj hR (Γ.src e) ((𝒢.αSrc e).obj z)⟩ : Pi1Obj 𝒢 hR) ⟶
      ⟨𝒢.rootObj hR (Γ.tgt e) ((𝒢.α e).obj z)⟩ :=
  Quot.mk _ (.edge e z)

private lemma pi1_quot_mk_cast {a a' b b' : Pi1Obj 𝒢 hR} (ha : a = a') (hb : b = b')
    (p : Pi1Expr 𝒢 hR a b) :
    (Quot.mk (Pi1Rel 𝒢 hR) (p.cast ha hb) : a' ⟶ b') =
      eqToHom ha.symm ≫ (Quot.mk (Pi1Rel 𝒢 hR) p : a ⟶ b) ≫ eqToHom hb := by
  subst ha hb; simp

/-- Relation `(R1)` (`\label{eq:R1}`): every spanning-tree edge generator is an identity arrow
(up to the canonical root equality `rootObj_α_eq_αSrc`). -/
theorem pi1Edge_r1 {e : Γ.E} (he : e ∈ T.darts) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    𝒢.pi1Edge hR e z =
      eqToHom (congrArg Pi1Obj.mk (𝒢.rootObj_α_eq_αSrc hR he z).symm) := by
  have h1 : 𝒢.pi1Edge hR e z =
      Quot.mk (Pi1Rel 𝒢 hR) (Pi1Expr.cast rfl
        (congrArg Pi1Obj.mk (𝒢.rootObj_α_eq_αSrc hR he z).symm) (.id _)) :=
    Quot.sound (.r1 he z)
  rw [h1, pi1_quot_mk_cast]
  change eqToHom rfl ≫ 𝟙 _ ≫ eqToHom _ = _
  simp

/-- Relation `(R2)` in multiplicative form in `Pi1Obj 𝒢 hR`. -/
theorem pi1Edge_r2 (e : Γ.E) {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    (𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h) ≫ 𝒢.pi1Edge hR e z₂ =
      𝒢.pi1Edge hR e z₁ ≫ (𝒢.pi1Vtx hR (Γ.tgt e)).map ((𝒢.α e).map h) :=
  Quot.sound (.r2 e h)

/-- Relation `(R2)` in conjugation form (`\label{eq:reledges}`) in `Pi1Obj 𝒢 hR`. -/
theorem pi1Edge_r2_conj (e : Γ.E) {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    Groupoid.inv (𝒢.pi1Edge hR e z₁) ≫ (𝒢.pi1Vtx hR (Γ.src e)).map ((𝒢.αSrc e).map h) ≫
        𝒢.pi1Edge hR e z₂ =
      (𝒢.pi1Vtx hR (Γ.tgt e)).map ((𝒢.α e).map h) := by
  rw [𝒢.pi1Edge_r2 hR e h, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]

/-- Inversion of an edge generator in `Pi1Obj 𝒢 hR` equals the reversed edge generator up to object
equalities. -/
theorem pi1Edge_inv_eq_rev (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    Groupoid.inv (𝒢.pi1Edge hR e z) =
      eqToHom (𝒢.pi1Obj_edgeRev_src hR e z).symm ≫
        𝒢.pi1Edge hR (Γ.rev e) (𝒢.edgeRevObj e z) ≫
        eqToHom (𝒢.pi1Obj_edgeRev_tgt hR e z) := by
  have h1 : Groupoid.inv (𝒢.pi1Edge hR e z) =
      Quot.mk (Pi1Rel 𝒢 hR) (Pi1Expr.cast (𝒢.pi1Obj_edgeRev_src hR e z)
        (𝒢.pi1Obj_edgeRev_tgt hR e z) (.edge (Γ.rev e) (𝒢.edgeRevObj e z))) :=
    Quot.sound (.edge_rev e z)
  rw [h1, pi1_quot_mk_cast]; rfl

end Pi1Gen
end GraphOfGroupoids

namespace Pi1Expr
variable {Γ : TauCeti.SerreGraph.{u, v}} {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}
variable {T : Γ.SpanningTree} {r : Γ.V} {hR : 𝒢.IsRootedAt T r}
variable {H : Type y} [Groupoid.{y'} H]

/-- Evaluate a formal expression `Pi1Expr 𝒢 hR a b` in a target groupoid `H`. -/
@[expose] noncomputable def lift (objMap : Pi1Obj 𝒢 hR → H)
    (vtxMap : ∀ v : Γ.V, 𝒢.vertexGroupoid v ⥤ H)
    (vtxMap_obj : ∀ (v : Γ.V) (x : 𝒢.vertexGroupoid v),
      (vtxMap v).obj x = objMap ⟨𝒢.rootObj hR v x⟩)
    (edgeMap : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)),
      objMap ⟨𝒢.rootObj hR (Γ.src e) ((𝒢.αSrc e).obj z)⟩ ⟶
        objMap ⟨𝒢.rootObj hR (Γ.tgt e) ((𝒢.α e).obj z)⟩) :
    ∀ {a b : Pi1Obj 𝒢 hR}, Pi1Expr 𝒢 hR a b → (objMap a ⟶ objMap b)
  | _, _, .id a => 𝟙 (objMap a)
  | _, _, @Pi1Expr.vtx _ _ _ _ _ v x y g =>
      eqToHom (vtxMap_obj v x).symm ≫ (vtxMap v).map g ≫ eqToHom (vtxMap_obj v y)
  | _, _, .edge e z => edgeMap e z
  | _, _, .comp p q =>
      lift objMap vtxMap vtxMap_obj edgeMap p ≫ lift objMap vtxMap vtxMap_obj edgeMap q
  | _, _, .inv p => Groupoid.inv (lift objMap vtxMap vtxMap_obj edgeMap p)

theorem lift_cast (objMap : Pi1Obj 𝒢 hR → H) (vtxMap : ∀ v : Γ.V, 𝒢.vertexGroupoid v ⥤ H)
    (vtxMap_obj : ∀ (v : Γ.V) (x : 𝒢.vertexGroupoid v),
      (vtxMap v).obj x = objMap ⟨𝒢.rootObj hR v x⟩)
    (edgeMap : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)),
      objMap ⟨𝒢.rootObj hR (Γ.src e) ((𝒢.αSrc e).obj z)⟩ ⟶
        objMap ⟨𝒢.rootObj hR (Γ.tgt e) ((𝒢.α e).obj z)⟩)
    {a a' b b' : Pi1Obj 𝒢 hR} (ha : a = a') (hb : b = b') (p : Pi1Expr 𝒢 hR a b) :
    lift objMap vtxMap vtxMap_obj edgeMap (p.cast ha hb) =
      eqToHom (congrArg objMap ha).symm ≫
        lift objMap vtxMap vtxMap_obj edgeMap p ≫ eqToHom (congrArg objMap hb) := by
  subst ha hb; simp

end Pi1Expr

namespace Pi1
section Lift
variable {Γ : TauCeti.SerreGraph.{u, v}} {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}
variable {T : Γ.SpanningTree} {r : Γ.V} {hR : 𝒢.IsRootedAt T r}
variable {H : Type y} [Groupoid.{y'} H]
variable (objMap : Pi1Obj 𝒢 hR → H) (vtxMap : ∀ v : Γ.V, 𝒢.vertexGroupoid v ⥤ H)
variable (vtxMap_obj : ∀ (v : Γ.V) (x : 𝒢.vertexGroupoid v),
  (vtxMap v).obj x = objMap ⟨𝒢.rootObj hR v x⟩)
variable (edgeMap : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)),
  objMap ⟨𝒢.rootObj hR (Γ.src e) ((𝒢.αSrc e).obj z)⟩ ⟶
    objMap ⟨𝒢.rootObj hR (Γ.tgt e) ((𝒢.α e).obj z)⟩)
variable (edgeMap_rev : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)),
  Groupoid.inv (edgeMap e z) =
    eqToHom (congrArg objMap (𝒢.pi1Obj_edgeRev_src hR e z)).symm ≫
      edgeMap (Γ.rev e) (𝒢.edgeRevObj e z) ≫
      eqToHom (congrArg objMap (𝒢.pi1Obj_edgeRev_tgt hR e z)))
variable (edgeMap_r1 : ∀ {e : Γ.E} (he : e ∈ T.darts) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)),
  edgeMap e z = eqToHom (congrArg objMap (congrArg Pi1Obj.mk (𝒢.rootObj_α_eq_αSrc hR he z).symm)))
variable (edgeMap_r2 : ∀ (e : Γ.E) {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂),
  eqToHom (vtxMap_obj (Γ.src e) ((𝒢.αSrc e).obj z₁)).symm ≫
      (vtxMap (Γ.src e)).map ((𝒢.αSrc e).map h) ≫
      eqToHom (vtxMap_obj (Γ.src e) ((𝒢.αSrc e).obj z₂)) ≫ edgeMap e z₂ =
    edgeMap e z₁ ≫
      eqToHom (vtxMap_obj (Γ.tgt e) ((𝒢.α e).obj z₁)).symm ≫
      (vtxMap (Γ.tgt e)).map ((𝒢.α e).map h) ≫
      eqToHom (vtxMap_obj (Γ.tgt e) ((𝒢.α e).obj z₂)))

include edgeMap_rev edgeMap_r1 edgeMap_r2 in
/-- Soundness of `Pi1Expr.lift` with respect to `Pi1Rel 𝒢 hR`. -/
theorem lift_sound {a b : Pi1Obj 𝒢 hR} {p q : Pi1Expr 𝒢 hR a b} (hr : Pi1Rel 𝒢 hR p q) :
    Pi1Expr.lift objMap vtxMap vtxMap_obj edgeMap p =
      Pi1Expr.lift objMap vtxMap vtxMap_obj edgeMap q := by
  induction hr with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_congr _ _ ih₁ ih₂ => dsimp [Pi1Expr.lift]; rw [ih₁, ih₂]
  | inv_congr _ ih => dsimp [Pi1Expr.lift]; rw [ih]
  | id_comp _ | comp_id _ | inv_comp _ | comp_inv _ | vtx_id _ _ => simp [Pi1Expr.lift]
  | assoc _ _ _ | vtx_comp _ _ _ => simp [Pi1Expr.lift, Category.assoc]
  | edge_rev e z => dsimp [Pi1Expr.lift]; rw [Pi1Expr.lift_cast]; exact edgeMap_rev e z
  | r1 he z =>
      dsimp [Pi1Expr.lift]; rw [Pi1Expr.lift_cast]; simp [Pi1Expr.lift, edgeMap_r1 he z]
  | r2 e h => dsimp [Pi1Expr.lift]; simpa only [Category.assoc] using edgeMap_r2 e h

include edgeMap_rev edgeMap_r1 edgeMap_r2 in
/-- Universal property of `\pi_1(\mathcal{G}(\Gamma), T, r)`: vertex functors and edge morphisms
respecting edge reversal, `(R1)`, and `(R2)` induce a functor `Pi1Obj 𝒢 hR ⥤ H`. -/
@[expose] noncomputable def lift : Pi1Obj 𝒢 hR ⥤ H where
  obj := objMap
  map := Quot.lift (Pi1Expr.lift objMap vtxMap vtxMap_obj edgeMap)
    (fun _ _ hr ↦ lift_sound objMap vtxMap vtxMap_obj edgeMap edgeMap_rev edgeMap_r1 edgeMap_r2 hr)
  map_id _ := rfl
  map_comp f g := Quot.inductionOn f fun _ ↦ Quot.inductionOn g fun _ ↦ rfl

@[simp] theorem lift_obj (a : Pi1Obj 𝒢 hR) :
    (lift objMap vtxMap vtxMap_obj edgeMap edgeMap_rev edgeMap_r1 edgeMap_r2).obj a = objMap a :=
  rfl

@[simp] theorem lift_map_pi1Vtx (v : Γ.V) {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y) :
    (lift objMap vtxMap vtxMap_obj edgeMap edgeMap_rev edgeMap_r1 edgeMap_r2).map
        ((𝒢.pi1Vtx hR v).map g) =
      eqToHom (vtxMap_obj v x).symm ≫ (vtxMap v).map g ≫ eqToHom (vtxMap_obj v y) := by
  dsimp only [lift, GraphOfGroupoids.pi1Vtx, GraphOfGroupoids.pi1VtxMap, Pi1Expr.lift]

@[simp] theorem lift_map_pi1Edge (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (lift objMap vtxMap vtxMap_obj edgeMap edgeMap_rev edgeMap_r1 edgeMap_r2).map
        (𝒢.pi1Edge hR e z) =
      edgeMap e z := by
  dsimp only [lift, GraphOfGroupoids.pi1Edge, Pi1Expr.lift]

end Lift

private lemma heq_of_eqToHom_conj' {C : Type*} [Category C] {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {f : a₁ ⟶ b₁} {g : a₂ ⟶ b₂}
    (h : eqToHom ha.symm ≫ f ≫ eqToHom hb = g) : HEq f g := by
  subst ha hb; simpa using h

/-- Uniqueness part of the universal property of `Pi1Obj 𝒢 hR`. -/
theorem lift_unique {Γ : TauCeti.SerreGraph.{u, v}} {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}
    {T : Γ.SpanningTree} {r : Γ.V} {hR : 𝒢.IsRootedAt T r}
    {H : Type y} [Groupoid.{y'} H] {F₁ F₂ : Pi1Obj 𝒢 hR ⥤ H}
    (hobj : ∀ a : Pi1Obj 𝒢 hR, F₁.obj a = F₂.obj a)
    (hvtx : ∀ (v : Γ.V) {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y),
      eqToHom (hobj ⟨𝒢.rootObj hR v x⟩).symm ≫ F₁.map ((𝒢.pi1Vtx hR v).map g) ≫
          eqToHom (hobj ⟨𝒢.rootObj hR v y⟩) =
        F₂.map ((𝒢.pi1Vtx hR v).map g))
    (hedge : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)),
      eqToHom (hobj ⟨𝒢.rootObj hR (Γ.src e) ((𝒢.αSrc e).obj z)⟩).symm ≫
          F₁.map (𝒢.pi1Edge hR e z) ≫
          eqToHom (hobj ⟨𝒢.rootObj hR (Γ.tgt e) ((𝒢.α e).obj z)⟩) =
        F₂.map (𝒢.pi1Edge hR e z)) :
    F₁ = F₂ := by
  refine Functor.hext hobj fun a b f ↦ heq_of_eqToHom_conj' (hobj a) (hobj b) ?_
  induction f using Quot.ind with
  | _ p =>
    induction p with
    | id a =>
        change eqToHom (hobj a).symm ≫ F₁.map (𝟙 a) ≫ eqToHom (hobj a) = F₂.map (𝟙 a); simp
    | vtx v g => exact hvtx v g
    | edge e z => exact hedge e z
    | comp p q ihp ihq =>
        let fp : Pi1Hom 𝒢 hR _ _ := Quot.mk _ p; let fq : Pi1Hom 𝒢 hR _ _ := Quot.mk _ q
        change eqToHom (hobj _).symm ≫ F₁.map (fp ≫ fq) ≫ eqToHom (hobj _) = F₂.map (fp ≫ fq)
        rw [F₁.map_comp, F₂.map_comp, ← ihp, ← ihq]; simp [fp, fq, Category.assoc]
    | inv p ih =>
        let q : Pi1Hom 𝒢 hR _ _ := Quot.mk _ p
        change eqToHom (hobj _).symm ≫ F₁.map (Groupoid.inv q) ≫ eqToHom (hobj _) =
          F₂.map (Groupoid.inv q)
        simp only [Groupoid.inv_eq_inv, Functor.map_inv]
        refine IsIso.eq_inv_of_hom_inv_id ?_
        have h1 : eqToHom (hobj _).symm ≫ F₁.map q ≫ eqToHom (hobj _) = F₂.map q := ih
        rw [← h1]; simp [Category.assoc]

/-- Induction principle on morphisms of `Pi1Obj 𝒢 hR`. -/
theorem hom_ind {Γ : TauCeti.SerreGraph.{u, v}} {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}
    {T : Γ.SpanningTree} {r : Γ.V} {hR : 𝒢.IsRootedAt T r}
    {motive : ∀ {a b : Pi1Obj 𝒢 hR}, (a ⟶ b) → Prop}
    (id : ∀ a, motive (𝟙 a))
    (vtx : ∀ (v : Γ.V) {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y), motive ((𝒢.pi1Vtx hR v).map g))
    (edge : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)), motive (𝒢.pi1Edge hR e z))
    (comp : ∀ {a b c : Pi1Obj 𝒢 hR} {f : a ⟶ b} {g : b ⟶ c},
      motive f → motive g → motive (f ≫ g))
    (inv : ∀ {a b : Pi1Obj 𝒢 hR} {f : a ⟶ b}, motive f → motive (Groupoid.inv f))
    {a b : Pi1Obj 𝒢 hR} (f : a ⟶ b) : motive f := by
  induction f using Quot.ind with
  | _ p =>
    induction p with
    | id a => exact id a
    | vtx v g => exact vtx v g
    | edge e z => exact edge e z
    | comp _ _ ihp ihq => exact comp ihp ihq
    | inv _ ih => exact inv ih

end Pi1

/-! ## 2. Root Isomorphism and Closed-Word Britton's Lemma -/

/-- Object space of the full subgroupoid `\mathcal{F}_r(\mathcal{G}(\Gamma))` of the free
groupoid `\mathcal{F}(\mathcal{G}(\Gamma))` spanned by the root vertex objects `⟨r, x⟩`. -/
@[ext] structure FreeRoot {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (r : Γ.V) : Type w where
  /-- Underlying object in the root vertex groupoid `\mathcal{G}_r`. -/
  obj : 𝒢.vertexGroupoid r

/-- Full subgroupoid groupoid structure on `FreeRoot 𝒢 r`, with morphisms inherited from
`FreeObj 𝒢`. -/
instance instGroupoidFreeRoot {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (r : Γ.V) :
    Groupoid.{max u v w w' x} (FreeRoot 𝒢 r) where
  Hom a b := (⟨r, a.obj⟩ : FreeObj 𝒢) ⟶ ⟨r, b.obj⟩
  id a := 𝟙 (⟨r, a.obj⟩ : FreeObj 𝒢)
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h
  inv f := Groupoid.inv f
  inv_comp f := Groupoid.inv_comp f
  comp_inv f := Groupoid.comp_inv f

/-- Canonical fully faithful inclusion functor `FreeRoot 𝒢 r ⥤ FreeObj 𝒢`. -/
@[expose] def freeRootIncl {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (r : Γ.V) : FreeRoot 𝒢 r ⥤ FreeObj 𝒢 where
  obj a := ⟨r, a.obj⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem freeRootIncl_obj {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (r : Γ.V) (a : FreeRoot 𝒢 r) :
    (freeRootIncl 𝒢 r).obj a = ⟨r, a.obj⟩ := rfl

@[simp] theorem freeRootIncl_map {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (r : Γ.V) {a b : FreeRoot 𝒢 r} (f : a ⟶ b) :
    (freeRootIncl 𝒢 r).map f = f := rfl

theorem freeRootIncl_totalMap_injective {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (r : Γ.V) :
    Function.Injective (totalMap (freeRootIncl 𝒢 r)) :=
  (totalMap_injective_iff_obj_injective_and_faithful _).mpr
    ⟨fun _ _ h ↦ FreeRoot.ext (eq_of_heq (FreeObj.mk.inj h).2), ⟨fun h ↦ h⟩⟩

section RootIso
variable {Γ : TauCeti.SerreGraph.{u, v}} {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}
variable {T : Γ.SpanningTree} {r : Γ.V}

private lemma freeRoot_eqToHom {a b : FreeRoot 𝒢 r} (h : a = b) :
    (eqToHom h : a ⟶ b) =
      eqToHom (congrArg (FreeObj.mk r) (congrArg FreeRoot.obj h)) := by
  subst h; rfl

private lemma freeRootIncl_map_eqToHom {a b : FreeRoot 𝒢 r} (h : a = b) :
    (freeRootIncl 𝒢 r).map (eqToHom h) =
      eqToHom (congrArg (FreeObj.mk r) (congrArg FreeRoot.obj h)) := by
  subst h; rfl

private lemma freeRoot_hom_ext {a b : FreeRoot 𝒢 r} {f g : a ⟶ b}
    (h : (freeRootIncl 𝒢 r).map f = (freeRootIncl 𝒢 r).map g) : f = g := h

private lemma cast_cancel_symm'' {ι : Type*} (G : ι → Type*) {i₁ i₂ : ι} (h : i₁ = i₂)
    (a : G i₁) : Equiv.cast (congrArg G h.symm) (Equiv.cast (congrArg G h) a) = a := by
  subst h; rfl

private lemma edgeIso_restrictSpanningTree (d : (Γ.restrict T.darts T.rev_mem).E) :
    (𝒢.restrictSpanningTree T).toGraphOfPartialIsos.edgeIso d =
      𝒢.toGraphOfPartialIsos.edgeIso d.1 := by
  let ΓT := Γ.restrict T.darts T.rev_mem
  let 𝒢T := 𝒢.restrictSpanningTree T
  have hlift := TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge ΓT
    (fun e ↦ Γ.toGeomEdge e.1) (fun e ↦ Γ.toGeomEdge_rev e.1) d
  have hα : ∀ zT : 𝒢T.edgeGroupoid (ΓT.toGeomEdge d),
      (𝒢T.α d).obj zT = (𝒢.α d.1).obj (Equiv.cast (congrArg 𝒢.edgeGroupoid hlift) zT) :=
    fun _ ↦ rfl
  have hαSrc : ∀ zT : 𝒢T.edgeGroupoid (ΓT.toGeomEdge d),
      (𝒢T.αSrc d).obj zT = (𝒢.αSrc d.1).obj (Equiv.cast (congrArg 𝒢.edgeGroupoid hlift) zT) := by
    intro zT
    have hlift_rev := TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge ΓT
      (fun e ↦ Γ.toGeomEdge e.1) (fun e ↦ Γ.toGeomEdge_rev e.1) (ΓT.rev d)
    have hcast : Equiv.cast (congrArg 𝒢.edgeGroupoid hlift_rev)
          (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev d).symm) zT) =
        Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev d.1).symm)
          (Equiv.cast (congrArg 𝒢.edgeGroupoid hlift) zT) := by
      have h1 : HEq (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev d).symm) zT) zT :=
        cast_heq _ _
      have h2 : HEq (Equiv.cast (congrArg 𝒢.edgeGroupoid hlift_rev)
          (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev d).symm) zT))
          (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev d).symm) zT) := cast_heq _ _
      have h3 : HEq (Equiv.cast (congrArg 𝒢.edgeGroupoid hlift) zT) zT := cast_heq _ _
      have h4 : HEq (Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev d.1).symm)
          (Equiv.cast (congrArg 𝒢.edgeGroupoid hlift) zT))
          (Equiv.cast (congrArg 𝒢.edgeGroupoid hlift) zT) := cast_heq _ _
      exact eq_of_heq ((h2.trans h1).trans (h4.trans h3).symm)
    change Equiv.cast (congrArg 𝒢.vertexGroupoid (Γ.tgt_rev d.1))
        ((𝒢.α (Γ.rev d.1)).obj (Equiv.cast (congrArg 𝒢.edgeGroupoid hlift_rev)
          (Equiv.cast (congrArg 𝒢T.edgeGroupoid (ΓT.toGeomEdge_rev d).symm) zT))) =
      Equiv.cast (congrArg 𝒢.vertexGroupoid (Γ.tgt_rev d.1))
        ((𝒢.α (Γ.rev d.1)).obj (Equiv.cast (congrArg 𝒢.edgeGroupoid (Γ.toGeomEdge_rev d.1).symm)
          (Equiv.cast (congrArg 𝒢.edgeGroupoid hlift) zT)))
    rw [hcast]
  have hdom : (𝒢T.toGraphOfPartialIsos.edgeIso d).dom =
      (𝒢.toGraphOfPartialIsos.edgeIso d.1).dom := by
    ext x
    refine ⟨fun ⟨zT, hzT⟩ ↦ ⟨_, (hαSrc zT).symm.trans hzT⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    let zT : 𝒢T.edgeGroupoid (ΓT.toGeomEdge d) := Equiv.cast (congrArg 𝒢.edgeGroupoid hlift.symm) z
    refine ⟨zT, (hαSrc zT).trans ?_⟩
    rw [show Equiv.cast (congrArg 𝒢.edgeGroupoid hlift) zT = z from
      cast_cancel_symm'' 𝒢.edgeGroupoid hlift.symm z, hz]
  have hcod : (𝒢T.toGraphOfPartialIsos.edgeIso d).cod =
      (𝒢.toGraphOfPartialIsos.edgeIso d.1).cod := by
    ext y
    refine ⟨fun ⟨zT, hzT⟩ ↦ ⟨_, (hα zT).symm.trans hzT⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    let zT : 𝒢T.edgeGroupoid (ΓT.toGeomEdge d) := Equiv.cast (congrArg 𝒢.edgeGroupoid hlift.symm) z
    refine ⟨zT, (hα zT).trans ?_⟩
    rw [show Equiv.cast (congrArg 𝒢.edgeGroupoid hlift) zT = z from
      cast_cancel_symm'' 𝒢.edgeGroupoid hlift.symm z, hz]
  refine PartialIso.ext hdom hcod fun x hx ↦ ?_
  have hx' : x ∈ (𝒢.toGraphOfPartialIsos.edgeIso d.1).dom := hdom ▸ hx
  obtain ⟨zT, hzT⟩ := hx
  let z := Equiv.cast (congrArg 𝒢.edgeGroupoid hlift) zT
  have hxz : (𝒢.αSrc d.1).obj z = x := (hαSrc zT).symm.trans hzT
  let eSrcT := Equiv.ofInjective (𝒢T.αSrc d).obj (𝒢T.αSrc_obj_injective d)
  let eTgtT := Equiv.ofInjective (𝒢T.α d).obj (𝒢T.α_obj_injective d)
  let eSrc := Equiv.ofInjective (𝒢.αSrc d.1).obj (𝒢.αSrc_obj_injective d.1)
  let eTgt := Equiv.ofInjective (𝒢.α d.1).obj (𝒢.α_obj_injective d.1)
  have hs1 : eSrcT.symm ⟨x, ⟨zT, hzT⟩⟩ = zT := eSrcT.symm_apply_eq.mpr (Subtype.ext hzT.symm)
  have hs2 : eSrc.symm ⟨x, hx'⟩ = z := eSrc.symm_apply_eq.mpr (Subtype.ext hxz.symm)
  change (eTgtT (eSrcT.symm ⟨x, ⟨zT, hzT⟩⟩)).1 = (eTgt (eSrc.symm ⟨x, hx'⟩)).1
  rw [hs1, hs2]; exact hα zT

private def mapTreePath {a : Γ.V} :
    ∀ {b : Γ.V}, (Γ.restrict T.darts T.rev_mem).Path a b → Γ.Path a b
  | _, .nil => .nil
  | _, .cons p d => (mapTreePath p).cons ⟨d.1.1, d.2.1, d.2.2⟩

private lemma darts_mapTreePath_subset {a b : Γ.V}
    (p : (Γ.restrict T.darts T.rev_mem).Path a b) :
    ∀ e ∈ TauCeti.SerreGraph.Path.darts Γ (mapTreePath p), e ∈ T.darts := by
  induction p with
  | nil => intro _ h; simp [mapTreePath] at h
  | cons p d ih =>
      intro e he
      simp only [mapTreePath, TauCeti.SerreGraph.Path.darts_cons, List.mem_append,
        List.mem_singleton] at he
      exact he.elim (ih e) (fun h ↦ h ▸ d.1.2)

private lemma isReduced_mapTreePath {a b : Γ.V} (p : (Γ.restrict T.darts T.rev_mem).Path a b)
    (hp : TauCeti.SerreGraph.Path.IsReduced (Γ.restrict T.darts T.rev_mem) p) :
    TauCeti.SerreGraph.Path.IsReduced Γ (mapTreePath p) := by
  let incl : (Γ.restrict T.darts T.rev_mem).Hom Γ :=
    { mapV := id, mapE := Subtype.val, map_src := fun _ ↦ rfl, map_rev := fun _ ↦ rfl }
  have hmap : ∀ {c : Γ.V} (q : (Γ.restrict T.darts T.rev_mem).Path a c),
      incl.toPrefunctor.mapPath q = mapTreePath q := by
    intro c q
    induction q with
    | nil => rfl
    | cons q d ih => change (incl.toPrefunctor.mapPath q).cons _ = _; rw [ih]; rfl
  rw [← hmap p]
  exact (TauCeti.SerreGraph.Hom.isReduced_mapPath_iff _ incl
    (fun _ _ _ h ↦ Subtype.val_injective h) p).mpr hp

private lemma pathIso_restrictSpanningTree {a b : Γ.V}
    (p : (Γ.restrict T.darts T.rev_mem).Path a b) :
    (𝒢.restrictSpanningTree T).toGraphOfPartialIsos.pathIso p =
      𝒢.toGraphOfPartialIsos.pathIso (mapTreePath p) := by
  induction p with
  | nil => rfl
  | cons p d ih =>
      rw [GraphOfPartialIsos.pathIso_cons, mapTreePath, GraphOfPartialIsos.pathIso_cons, ih]
      congr 1
      rw [GraphOfPartialIsos.dartIso_def, GraphOfPartialIsos.dartIso_def,
        edgeIso_restrictSpanningTree (𝒢 := 𝒢) (T := T) d.1]
      rfl

private lemma mem_pathIso_treePath_dom (hR : 𝒢.IsRootedAt T r) (v : Γ.V)
    (x : 𝒢.vertexGroupoid v) :
    x ∈ (𝒢.toGraphOfPartialIsos.pathIso (T.path v r)).dom := by
  obtain ⟨p, hp, hx, _⟩ := 𝒢.exists_treePath_to_rootObj hR v x
  have hpeq : mapTreePath p = T.path v r :=
    T.eq_path (isReduced_mapTreePath p hp) (darts_mapTreePath_subset p)
  rwa [← hpeq, ← pathIso_restrictSpanningTree (𝒢 := 𝒢) p]

private lemma pathIso_treePath_apply (hR : 𝒢.IsRootedAt T r) (v : Γ.V)
    (x : 𝒢.vertexGroupoid v) :
    ((𝒢.toGraphOfPartialIsos.pathIso (T.path v r)).toEquiv
      ⟨x, mem_pathIso_treePath_dom hR v x⟩).1 = 𝒢.rootObj hR v x := by
  obtain ⟨p, hp, hx, hroot⟩ := 𝒢.exists_treePath_to_rootObj hR v x
  have hpeq : mapTreePath p = T.path v r :=
    T.eq_path (isReduced_mapTreePath p hp) (darts_mapTreePath_subset p)
  have hiso : (𝒢.restrictSpanningTree T).toGraphOfPartialIsos.pathIso p =
      𝒢.toGraphOfPartialIsos.pathIso (T.path v r) := by
    rw [pathIso_restrictSpanningTree (𝒢 := 𝒢) p, hpeq]
  exact (PartialIso.toEquiv_congr hiso.symm (mem_pathIso_treePath_dom hR v x)).trans hroot

private lemma edgeIso_apply_αSrc (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
    (hx : (𝒢.αSrc e).obj z ∈ (𝒢.toGraphOfPartialIsos.edgeIso e).dom) :
    ((𝒢.toGraphOfPartialIsos.edgeIso e).toEquiv ⟨(𝒢.αSrc e).obj z, hx⟩).1 = (𝒢.α e).obj z := by
  let eSrc := Equiv.ofInjective (𝒢.αSrc e).obj (𝒢.αSrc_obj_injective e)
  let eTgt := Equiv.ofInjective (𝒢.α e).obj (𝒢.α_obj_injective e)
  have hs : eSrc.symm ⟨(𝒢.αSrc e).obj z, hx⟩ = z := eSrc.symm_apply_eq.mpr rfl
  change (eTgt (eSrc.symm ⟨(𝒢.αSrc e).obj z, hx⟩)).1 = (𝒢.α e).obj z
  rw [hs]; rfl

private noncomputable def edgeFreeHom (e : Γ.E) (x : 𝒢.vertexGroupoid (Γ.src e))
    (hx : x ∈ (𝒢.toGraphOfPartialIsos.edgeIso e).dom) :
    (⟨Γ.src e, x⟩ : FreeObj 𝒢) ⟶
      ⟨Γ.tgt e, ((𝒢.toGraphOfPartialIsos.edgeIso e).toEquiv ⟨x, hx⟩).1⟩ :=
  let z := hx.choose
  have hz : (𝒢.αSrc e).obj z = x := hx.choose_spec
  have hmem : (𝒢.αSrc e).obj z ∈ (𝒢.toGraphOfPartialIsos.edgeIso e).dom := ⟨z, rfl⟩
  have hcod : (𝒢.α e).obj z = ((𝒢.toGraphOfPartialIsos.edgeIso e).toEquiv ⟨x, hx⟩).1 := by
    have hsub : (⟨(𝒢.αSrc e).obj z, hmem⟩ : (𝒢.toGraphOfPartialIsos.edgeIso e).dom) =
        ⟨x, hx⟩ := Subtype.ext hz
    exact (edgeIso_apply_αSrc e z hmem).symm.trans (congrArg (fun u ↦
      ((𝒢.toGraphOfPartialIsos.edgeIso e).toEquiv u).1) hsub)
  eqToHom (congrArg (FreeObj.mk (Γ.src e)) hz.symm) ≫ 𝒢.freeEdge e z ≫
    eqToHom (congrArg (FreeObj.mk (Γ.tgt e)) hcod)

private lemma edgeFreeHom_αSrc (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
    (hx : (𝒢.αSrc e).obj z ∈ (𝒢.toGraphOfPartialIsos.edgeIso e).dom) :
    edgeFreeHom (𝒢 := 𝒢) e ((𝒢.αSrc e).obj z) hx =
      𝒢.freeEdge e z ≫ eqToHom (congrArg (FreeObj.mk (Γ.tgt e)) (edgeIso_apply_αSrc e z hx).symm) :=
  by
  have aux : ∀ (z' : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (hz' : (𝒢.αSrc e).obj z' = (𝒢.αSrc e).obj z)
      (hc : (𝒢.α e).obj z' = ((𝒢.toGraphOfPartialIsos.edgeIso e).toEquiv ⟨_, hx⟩).1),
      eqToHom (congrArg (FreeObj.mk (Γ.src e)) hz'.symm) ≫ 𝒢.freeEdge e z' ≫
        eqToHom (congrArg (FreeObj.mk (Γ.tgt e)) hc) =
      𝒢.freeEdge e z ≫ eqToHom (congrArg (FreeObj.mk (Γ.tgt e))
        (edgeIso_apply_αSrc e z hx).symm) := by
    intro z' hz' _
    obtain rfl : z' = z := 𝒢.αSrc_obj_injective e hz'
    simp
  dsimp only [edgeFreeHom]
  exact aux hx.choose hx.choose_spec (by
    rw [𝒢.αSrc_obj_injective e hx.choose_spec]
    exact (edgeIso_apply_αSrc e z hx).symm)

private lemma edgeFreeHom_comp_rev (e : Γ.E) (x : 𝒢.vertexGroupoid (Γ.src e))
    (hx : x ∈ (𝒢.toGraphOfPartialIsos.edgeIso e).dom)
    (hy : ((𝒢.toGraphOfPartialIsos.edgeIso e).toEquiv ⟨x, hx⟩).1 ∈
      (𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e)).dom) :
    edgeFreeHom (𝒢 := 𝒢) e x hx ≫
        edgeFreeHom (𝒢 := 𝒢) (Γ.rev e)
          ((𝒢.toGraphOfPartialIsos.edgeIso e).toEquiv ⟨x, hx⟩).1 hy =
      eqToHom (by
        obtain ⟨z, rfl⟩ := hx
        have h1 := edgeIso_apply_αSrc (𝒢 := 𝒢) e z ⟨z, rfl⟩
        have hmem : (𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z) ∈
            (𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e)).dom := ⟨𝒢.edgeRevObj e z, rfl⟩
        have h2 : ((𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e)).toEquiv
            ⟨((𝒢.toGraphOfPartialIsos.edgeIso e).toEquiv ⟨(𝒢.αSrc e).obj z, ⟨z, rfl⟩⟩).1, hy⟩).1 =
            (𝒢.α (Γ.rev e)).obj (𝒢.edgeRevObj e z) := by
          have hsub : (⟨((𝒢.toGraphOfPartialIsos.edgeIso e).toEquiv
              ⟨(𝒢.αSrc e).obj z, ⟨z, rfl⟩⟩).1, hy⟩ :
              (𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e)).dom) =
              ⟨(𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z), hmem⟩ :=
            Subtype.ext (h1.trans (𝒢.αSrc_rev_obj_edgeRevObj e z).symm)
          exact (congrArg (fun u ↦
            ((𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e)).toEquiv u).1) hsub).trans
            (edgeIso_apply_αSrc (𝒢 := 𝒢) (Γ.rev e) (𝒢.edgeRevObj e z) hmem)
        exact (𝒢.freeObj_edgeRev_tgt e z).symm.trans (congrArg (FreeObj.mk _) h2.symm)) := by
  obtain ⟨z, rfl⟩ := hx
  have hmem0 : (𝒢.αSrc e).obj z ∈ (𝒢.toGraphOfPartialIsos.edgeIso e).dom := ⟨z, rfl⟩
  have h1 := edgeIso_apply_αSrc (𝒢 := 𝒢) e z hmem0
  have hhy : ((𝒢.toGraphOfPartialIsos.edgeIso e).toEquiv ⟨(𝒢.αSrc e).obj z, hmem0⟩).1 =
      (𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z) :=
    h1.trans (𝒢.αSrc_rev_obj_edgeRevObj e z).symm
  have hstep : ∀ (y : 𝒢.vertexGroupoid (Γ.tgt e))
      (hyy : y = (𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z))
      (hdom : y ∈ (𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e)).dom),
      eqToHom (congrArg (FreeObj.mk (Γ.tgt e)) (hyy.trans (𝒢.αSrc_rev_obj_edgeRevObj e z)).symm) ≫
        edgeFreeHom (𝒢 := 𝒢) (Γ.rev e) y hdom =
        eqToHom (𝒢.freeObj_edgeRev_src e z).symm ≫
          𝒢.freeEdge (Γ.rev e) (𝒢.edgeRevObj e z) ≫
          eqToHom (by
            have hmem : (𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z) ∈
                (𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e)).dom := ⟨𝒢.edgeRevObj e z, rfl⟩
            have hsub : (⟨y, hdom⟩ : (𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e)).dom) =
                ⟨(𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z), hmem⟩ := Subtype.ext hyy
            have heq : (𝒢.α (Γ.rev e)).obj (𝒢.edgeRevObj e z) =
                ((𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e)).toEquiv ⟨y, hdom⟩).1 :=
              (edgeIso_apply_αSrc (𝒢 := 𝒢) (Γ.rev e) (𝒢.edgeRevObj e z) hmem).symm.trans
                (congrArg (fun u ↦
                  ((𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e)).toEquiv u).1) hsub.symm)
            exact congrArg (FreeObj.mk (Γ.tgt (Γ.rev e))) heq) := by
    rintro y rfl hdom
    rw [edgeFreeHom_αSrc (𝒢 := 𝒢) (Γ.rev e) (𝒢.edgeRevObj e z) hdom]
    rfl
  have h2 := hstep _ hhy hy
  have hgoal : (⟨Γ.src e, (𝒢.αSrc e).obj z⟩ : FreeObj 𝒢) =
      ⟨Γ.tgt (Γ.rev e), ((𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e)).toEquiv ⟨_, hy⟩).1⟩ := by
    have hmem : (𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z) ∈
        (𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e)).dom := ⟨𝒢.edgeRevObj e z, rfl⟩
    have hsub : (⟨((𝒢.toGraphOfPartialIsos.edgeIso e).toEquiv ⟨(𝒢.αSrc e).obj z, hmem0⟩).1,
        hy⟩ : (𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e)).dom) =
        ⟨(𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z), hmem⟩ := Subtype.ext hhy
    have heq : ((𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e)).toEquiv ⟨_, hy⟩).1 =
        (𝒢.α (Γ.rev e)).obj (𝒢.edgeRevObj e z) :=
      (congrArg (fun u ↦ ((𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e)).toEquiv u).1) hsub).trans
        (edgeIso_apply_αSrc (𝒢 := 𝒢) (Γ.rev e) (𝒢.edgeRevObj e z) hmem)
    exact (𝒢.freeObj_edgeRev_tgt e z).symm.trans (congrArg (FreeObj.mk _) heq.symm)
  calc edgeFreeHom (𝒢 := 𝒢) e ((𝒢.αSrc e).obj z) hmem0 ≫
        edgeFreeHom (𝒢 := 𝒢) (Γ.rev e) _ hy
      = (𝒢.freeEdge e z ≫ eqToHom (congrArg (FreeObj.mk (Γ.tgt e)) h1.symm)) ≫
          edgeFreeHom (𝒢 := 𝒢) (Γ.rev e) _ hy :=
        congrArg (· ≫ _) (edgeFreeHom_αSrc (𝒢 := 𝒢) e z hmem0)
    _ = 𝒢.freeEdge e z ≫
          eqToHom (congrArg (FreeObj.mk (Γ.tgt e)) h1.symm) ≫
          edgeFreeHom (𝒢 := 𝒢) (Γ.rev e) _ hy := Category.assoc _ _ _
    _ = 𝒢.freeEdge e z ≫
          (eqToHom (𝒢.freeObj_edgeRev_src e z).symm ≫
            𝒢.freeEdge (Γ.rev e) (𝒢.edgeRevObj e z) ≫ eqToHom _) :=
        congrArg _ h2
    _ = (𝒢.freeEdge e z ≫ Groupoid.inv (𝒢.freeEdge e z)) ≫ eqToHom hgoal := by
        rw [𝒢.freeEdge_inv_eq_rev e z]; simp only [Category.assoc, eqToHom_trans]
    _ = eqToHom hgoal := by rw [Groupoid.comp_inv, Category.id_comp]

private noncomputable def dartFreeHom : ∀ {a b : Γ.V} (d : Quiver.Hom a b)
    (x : 𝒢.vertexGroupoid a) (hx : x ∈ (𝒢.toGraphOfPartialIsos.dartIso d).dom),
    (⟨a, x⟩ : FreeObj 𝒢) ⟶ ⟨b, ((𝒢.toGraphOfPartialIsos.dartIso d).toEquiv ⟨x, hx⟩).1⟩
  | _, _, ⟨e, rfl, rfl⟩, x, hx =>
      edgeFreeHom (𝒢 := 𝒢) e x ((𝒢.toGraphOfPartialIsos.dartIso_mk_rfl e) ▸ hx) ≫
        eqToHom (congrArg (FreeObj.mk (Γ.tgt e))
          (PartialIso.toEquiv_congr (𝒢.toGraphOfPartialIsos.dartIso_mk_rfl e) hx).symm)

private lemma dartFreeHom_congr_obj {a b : Γ.V} (d : Quiver.Hom a b)
    {x₁ x₂ : 𝒢.vertexGroupoid a} (h : x₁ = x₂)
    (hx₁ : x₁ ∈ (𝒢.toGraphOfPartialIsos.dartIso d).dom)
    (hx₂ : x₂ ∈ (𝒢.toGraphOfPartialIsos.dartIso d).dom) :
    eqToHom (congrArg (FreeObj.mk a) h.symm) ≫ dartFreeHom (𝒢 := 𝒢) d x₁ hx₁ =
      dartFreeHom (𝒢 := 𝒢) d x₂ hx₂ ≫ eqToHom (by subst h; rfl) := by
  subst h; simp

private lemma dartFreeHom_dart_αSrc (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
    (hx : (𝒢.αSrc e).obj z ∈ (𝒢.toGraphOfPartialIsos.dartIso (Γ.dart e)).dom) :
    dartFreeHom (𝒢 := 𝒢) (Γ.dart e) ((𝒢.αSrc e).obj z) hx =
      𝒢.freeEdge e z ≫ eqToHom (congrArg (FreeObj.mk (Γ.tgt e))
        ((PartialIso.toEquiv_congr (𝒢.toGraphOfPartialIsos.dartIso_dart e) hx).trans
          (edgeIso_apply_αSrc e z ⟨z, rfl⟩)).symm) := by
  have hd : Γ.dart e = ⟨e, rfl, rfl⟩ := Subtype.ext (Γ.dart_val e)
  have aux : ∀ (d : Quiver.Hom (Γ.src e) (Γ.tgt e)) (hde : d = ⟨e, rfl, rfl⟩)
      (hxd : (𝒢.αSrc e).obj z ∈ (𝒢.toGraphOfPartialIsos.dartIso d).dom),
      dartFreeHom (𝒢 := 𝒢) d ((𝒢.αSrc e).obj z) hxd =
        𝒢.freeEdge e z ≫ eqToHom (congrArg (FreeObj.mk (Γ.tgt e))
          ((PartialIso.toEquiv_congr (hde ▸ 𝒢.toGraphOfPartialIsos.dartIso_mk_rfl e) hxd).trans
            (edgeIso_apply_αSrc e z ⟨z, rfl⟩)).symm) := by
    rintro d rfl hxd
    dsimp only [dartFreeHom]
    rw [edgeFreeHom_αSrc (𝒢 := 𝒢) e z _, Category.assoc, eqToHom_trans]
  exact aux (Γ.dart e) hd hx

private lemma dartFreeHom_comp_of_rev {a b c : Γ.V} (d₁ : Quiver.Hom a b) (d₂ : Quiver.Hom b c)
    (hrev : d₂.1 = Γ.rev d₁.1) (x : 𝒢.vertexGroupoid a)
    (hx : x ∈ (𝒢.toGraphOfPartialIsos.dartIso d₁).dom)
    (hy : ((𝒢.toGraphOfPartialIsos.dartIso d₁).toEquiv ⟨x, hx⟩).1 ∈
      (𝒢.toGraphOfPartialIsos.dartIso d₂).dom) :
    dartFreeHom (𝒢 := 𝒢) d₁ x hx ≫
        dartFreeHom (𝒢 := 𝒢) d₂ ((𝒢.toGraphOfPartialIsos.dartIso d₁).toEquiv ⟨x, hx⟩).1 hy =
      eqToHom (by
        obtain ⟨e₁, rfl, rfl⟩ := d₁; obtain ⟨e₂, hs₂, rfl⟩ := d₂
        dsimp only at hrev; subst hrev
        have hdom₁ : x ∈ (𝒢.toGraphOfPartialIsos.edgeIso e₁).dom :=
          (𝒢.toGraphOfPartialIsos.dartIso_mk_rfl e₁) ▸ hx
        have h1 : ((𝒢.toGraphOfPartialIsos.dartIso ⟨e₁, rfl, rfl⟩).toEquiv ⟨x, hx⟩).1 =
            ((𝒢.toGraphOfPartialIsos.edgeIso e₁).toEquiv ⟨x, hdom₁⟩).1 :=
          PartialIso.toEquiv_congr (𝒢.toGraphOfPartialIsos.dartIso_mk_rfl e₁) hx
        have hdom₂ : ((𝒢.toGraphOfPartialIsos.edgeIso e₁).toEquiv ⟨x, hdom₁⟩).1 ∈
            (𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e₁)).dom := by
          rw [← h1]; exact (𝒢.toGraphOfPartialIsos.dartIso_mk_rfl (Γ.rev e₁)) ▸ hy
        have h2 : ((𝒢.toGraphOfPartialIsos.dartIso ⟨Γ.rev e₁, hs₂, rfl⟩).toEquiv ⟨_, hy⟩).1 =
            ((𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e₁)).toEquiv ⟨_, hdom₂⟩).1 := by
          refine (PartialIso.toEquiv_congr
            (𝒢.toGraphOfPartialIsos.dartIso_mk_rfl (Γ.rev e₁)) hy).trans ?_
          exact congrArg (fun u ↦ ((𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e₁)).toEquiv u).1)
            (Subtype.ext h1)
        have h3 := 𝒢.toGraphOfPartialIsos.apply_rev e₁ ⟨x, hdom₁⟩
        refine FreeObj.ext (Γ.tgt_rev e₁).symm ?_
        rw [h2]
        have hsub : (⟨((𝒢.toGraphOfPartialIsos.edgeIso e₁).toEquiv ⟨x, hdom₁⟩).1, hdom₂⟩ :
            (𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e₁)).dom) =
            ⟨((𝒢.toGraphOfPartialIsos.edgeIso e₁).toEquiv ⟨x, hdom₁⟩).1,
              (𝒢.toGraphOfPartialIsos.dom_rev e₁).symm ▸
                ((𝒢.toGraphOfPartialIsos.edgeIso e₁).toEquiv ⟨x, hdom₁⟩).2⟩ := rfl
        rw [hsub, h3]; exact (cast_heq _ _).symm) := by
  obtain ⟨e₁, rfl, rfl⟩ := d₁; obtain ⟨e₂, hs₂, rfl⟩ := d₂
  dsimp only at hrev; subst hrev
  dsimp only [dartFreeHom]
  have h1 := PartialIso.toEquiv_congr (𝒢.toGraphOfPartialIsos.dartIso_mk_rfl e₁) hx
  have hdom₁ : x ∈ (𝒢.toGraphOfPartialIsos.edgeIso e₁).dom :=
    (𝒢.toGraphOfPartialIsos.dartIso_mk_rfl e₁) ▸ hx
  have hdom₂ : ((𝒢.toGraphOfPartialIsos.edgeIso e₁).toEquiv ⟨x, hdom₁⟩).1 ∈
      (𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e₁)).dom := by
    rw [← h1]; exact (𝒢.toGraphOfPartialIsos.dartIso_mk_rfl (Γ.rev e₁)) ▸ hy
  have hcongr : ∀ {y₁ y₂ : 𝒢.vertexGroupoid (Γ.tgt e₁)} (h : y₁ = y₂)
      (h1 : y₁ ∈ (𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e₁)).dom)
      (h2 : y₂ ∈ (𝒢.toGraphOfPartialIsos.edgeIso (Γ.rev e₁)).dom),
      eqToHom (congrArg (FreeObj.mk (Γ.tgt e₁)) h) ≫
        edgeFreeHom (𝒢 := 𝒢) (Γ.rev e₁) y₂ h2 =
        edgeFreeHom (𝒢 := 𝒢) (Γ.rev e₁) y₁ h1 ≫ eqToHom (by subst h; rfl) := by
    rintro _ _ rfl _ _; exact (Category.id_comp _).trans (Category.comp_id _).symm
  have h2 := hcongr h1.symm hdom₂ ((𝒢.toGraphOfPartialIsos.dartIso_mk_rfl (Γ.rev e₁)) ▸ hy)
  calc (edgeFreeHom (𝒢 := 𝒢) e₁ x hdom₁ ≫
          eqToHom (congrArg (FreeObj.mk (Γ.tgt e₁)) h1.symm)) ≫
        (edgeFreeHom (𝒢 := 𝒢) (Γ.rev e₁) _
          ((𝒢.toGraphOfPartialIsos.dartIso_mk_rfl (Γ.rev e₁)) ▸ hy) ≫ eqToHom _)
      = edgeFreeHom (𝒢 := 𝒢) e₁ x hdom₁ ≫
          ((eqToHom (congrArg (FreeObj.mk (Γ.tgt e₁)) h1.symm) ≫
            edgeFreeHom (𝒢 := 𝒢) (Γ.rev e₁) _ _) ≫ eqToHom _) :=
        (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
    _ = (edgeFreeHom (𝒢 := 𝒢) e₁ x hdom₁ ≫ edgeFreeHom (𝒢 := 𝒢) (Γ.rev e₁) _ hdom₂) ≫
          (eqToHom _ ≫ eqToHom _) :=
        (congrArg _ (congrArg (· ≫ _) h2)).trans
          ((congrArg _ (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm)
    _ = eqToHom _ ≫ (eqToHom _ ≫ eqToHom _) :=
        congrArg (· ≫ _) (edgeFreeHom_comp_rev (𝒢 := 𝒢) e₁ x hdom₁ hdom₂)
    _ = eqToHom _ :=
        (congrArg _ (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

private noncomputable def pathFreeHom {a : Γ.V} :
    ∀ {b : Γ.V} (p : Γ.Path a b) (x : 𝒢.vertexGroupoid a)
      (hx : x ∈ (𝒢.toGraphOfPartialIsos.pathIso p).dom),
      ((⟨a, x⟩ : FreeObj 𝒢) ⟶ ⟨b, ((𝒢.toGraphOfPartialIsos.pathIso p).toEquiv ⟨x, hx⟩).1⟩)
  | _, .nil, x, _ => 𝟙 (⟨a, x⟩ : FreeObj 𝒢)
  | _, .cons p d, x, hx =>
      pathFreeHom p x hx.1 ≫ dartFreeHom (𝒢 := 𝒢) d _ hx.2

private lemma pathFreeHom_congr_obj {a b : Γ.V} (p : Γ.Path a b)
    {x₁ x₂ : 𝒢.vertexGroupoid a} (h : x₁ = x₂)
    (hx₁ : x₁ ∈ (𝒢.toGraphOfPartialIsos.pathIso p).dom)
    (hx₂ : x₂ ∈ (𝒢.toGraphOfPartialIsos.pathIso p).dom) :
    eqToHom (congrArg (FreeObj.mk a) h.symm) ≫ pathFreeHom (𝒢 := 𝒢) p x₁ hx₁ =
      pathFreeHom (𝒢 := 𝒢) p x₂ hx₂ ≫ eqToHom (by subst h; rfl) := by
  subst h; simp

private lemma pathFreeHom_comp {a b c : Γ.V} (p : Γ.Path a b) (q : Γ.Path b c)
    (x : 𝒢.vertexGroupoid a) (hx : x ∈ (𝒢.toGraphOfPartialIsos.pathIso (p.comp q)).dom)
    (hxp : x ∈ (𝒢.toGraphOfPartialIsos.pathIso p).dom)
    (hxq : ((𝒢.toGraphOfPartialIsos.pathIso p).toEquiv ⟨x, hxp⟩).1 ∈
      (𝒢.toGraphOfPartialIsos.pathIso q).dom) :
    pathFreeHom (𝒢 := 𝒢) (p.comp q) x hx =
      pathFreeHom (𝒢 := 𝒢) p x hxp ≫ pathFreeHom (𝒢 := 𝒢) q _ hxq ≫
        eqToHom (congrArg (FreeObj.mk c)
          (PartialIso.toEquiv_congr (𝒢.toGraphOfPartialIsos.pathIso_comp p q) hx).symm) := by
  induction q with
  | nil =>
      change pathFreeHom (𝒢 := 𝒢) p x hx = pathFreeHom (𝒢 := 𝒢) p x hxp ≫ 𝟙 _ ≫ eqToHom _
      simp
  | @cons d e q f ih =>
      have hxpq : x ∈ (𝒢.toGraphOfPartialIsos.pathIso (p.comp q)).dom := hx.1
      have hxq1 : ((𝒢.toGraphOfPartialIsos.pathIso p).toEquiv ⟨x, hxp⟩).1 ∈
          (𝒢.toGraphOfPartialIsos.pathIso q).dom := hxq.1
      have hih := ih hxpq hxq1
      have hy_eq : ((𝒢.toGraphOfPartialIsos.pathIso (p.comp q)).toEquiv ⟨x, hxpq⟩).1 =
          ((𝒢.toGraphOfPartialIsos.pathIso q).toEquiv ⟨_, hxq1⟩).1 :=
        PartialIso.toEquiv_congr (𝒢.toGraphOfPartialIsos.pathIso_comp p q) hxpq
      have hsub : ∀ {y₁ y₂ : 𝒢.vertexGroupoid d} (hy : y₁ = y₂)
          (h1 : y₁ ∈ (𝒢.toGraphOfPartialIsos.dartIso f).dom)
          (h2 : y₂ ∈ (𝒢.toGraphOfPartialIsos.dartIso f).dom),
          eqToHom (congrArg (FreeObj.mk d) hy) ≫ dartFreeHom (𝒢 := 𝒢) f y₂ h2 =
            dartFreeHom (𝒢 := 𝒢) f y₁ h1 ≫ eqToHom (by subst hy; rfl) := by
        rintro _ _ rfl _ _; simp
      change pathFreeHom (𝒢 := 𝒢) (p.comp q) x hxpq ≫ dartFreeHom (𝒢 := 𝒢) f _ hx.2 =
        pathFreeHom (𝒢 := 𝒢) p x hxp ≫
          (pathFreeHom (𝒢 := 𝒢) q _ hxq1 ≫ dartFreeHom (𝒢 := 𝒢) f _ hxq.2) ≫ eqToHom _
      rw [hih, Category.assoc, Category.assoc, Category.assoc, hsub hy_eq.symm hxq.2 hx.2]

private lemma pathFreeHom_reduce {a b : Γ.V} (p : Γ.Path a b) (x : 𝒢.vertexGroupoid a)
    (hx : x ∈ (𝒢.toGraphOfPartialIsos.pathIso p).dom) :
    pathFreeHom (𝒢 := 𝒢) p x hx =
      pathFreeHom (𝒢 := 𝒢) (TauCeti.SerreGraph.Path.reduce Γ p) x
        ((𝒢.toGraphOfPartialIsos.pathIso_restrLe_reduce p).1 hx) ≫
        eqToHom (congrArg (FreeObj.mk b)
          ((𝒢.toGraphOfPartialIsos.pathIso_restrLe_reduce p).2 x hx)) := by
  induction p with
  | nil =>
      have aux : ∀ (r : Γ.Path a a) (hr : r = .nil)
          (hxr : x ∈ (𝒢.toGraphOfPartialIsos.pathIso r).dom)
          (hv : ((𝒢.toGraphOfPartialIsos.pathIso r).toEquiv ⟨x, hxr⟩).1 =
            ((𝒢.toGraphOfPartialIsos.pathIso (.nil : Γ.Path a a)).toEquiv ⟨x, hx⟩).1),
          pathFreeHom (𝒢 := 𝒢) .nil x hx =
            pathFreeHom (𝒢 := 𝒢) r x hxr ≫ eqToHom (congrArg (FreeObj.mk a) hv) := by
        rintro _ rfl _ _; exact (Category.comp_id _).symm
      exact aux _ (TauCeti.SerreGraph.Path.reduce_nil Γ a) _
        ((𝒢.toGraphOfPartialIsos.pathIso_restrLe_reduce .nil).2 x hx)
  | @cons c d p e ih =>
      by_cases hred : TauCeti.SerreGraph.Path.IsReduced Γ
          ((TauCeti.SerreGraph.Path.reduce Γ p).cons e)
      · have hreq := TauCeti.SerreGraph.Path.reduce_cons_of_isReduced Γ p e hred
        have hsub : ∀ {y₁ y₂ : 𝒢.vertexGroupoid c} (hy : y₁ = y₂)
            (h1 : y₁ ∈ (𝒢.toGraphOfPartialIsos.dartIso e).dom)
            (h2 : y₂ ∈ (𝒢.toGraphOfPartialIsos.dartIso e).dom),
            eqToHom (congrArg (FreeObj.mk c) hy) ≫ dartFreeHom (𝒢 := 𝒢) e y₂ h2 =
              dartFreeHom (𝒢 := 𝒢) e y₁ h1 ≫ eqToHom (by subst hy; rfl) := by
          rintro _ _ rfl _ _; simp
        have hcons_eq : ∀ (r : Γ.Path a d) (hr : r = (TauCeti.SerreGraph.Path.reduce Γ p).cons e)
            (hxr : x ∈ (𝒢.toGraphOfPartialIsos.pathIso r).dom)
            (hval : ((𝒢.toGraphOfPartialIsos.pathIso r).toEquiv ⟨x, hxr⟩).1 =
              ((𝒢.toGraphOfPartialIsos.pathIso (p.cons e)).toEquiv ⟨x, hx⟩).1),
            pathFreeHom (𝒢 := 𝒢) p x hx.1 ≫ dartFreeHom (𝒢 := 𝒢) e _ hx.2 =
              pathFreeHom (𝒢 := 𝒢) r x hxr ≫ eqToHom (congrArg (FreeObj.mk d) hval) := by
          rintro _ rfl hxr hval
          dsimp only [pathFreeHom]
          rw [ih hx.1, Category.assoc,
            hsub ((𝒢.toGraphOfPartialIsos.pathIso_restrLe_reduce p).2 x hx.1) hxr.2 hx.2]
          exact (Category.assoc _ _ _).symm
        exact hcons_eq _ hreq ((𝒢.toGraphOfPartialIsos.pathIso_restrLe_reduce (p.cons e)).1 hx)
          ((𝒢.toGraphOfPartialIsos.pathIso_restrLe_reduce (p.cons e)).2 x hx)
      · generalize hq : TauCeti.SerreGraph.Path.reduce Γ p = q at hred
        cases q with
        | nil => exact absurd (TauCeti.SerreGraph.Path.isReduced_toPath Γ e) hred
        | @cons b' _ q f =>
            have hfe : e.1 = Γ.rev f.1 := by_contra fun hne ↦
              hred ((TauCeti.SerreGraph.Path.isReduced_cons_cons Γ q f e).mpr
                ⟨hq ▸ TauCeti.SerreGraph.Path.isReduced_reduce Γ p, hne⟩)
            have hd : d = b' := e.2.2.symm.trans ((congrArg Γ.tgt hfe).trans
              (by simpa only [Γ.tgt_rev] using f.2.1))
            subst hd
            have hef : e = Quiver.reverse f :=
              Subtype.ext (by simpa only [Γ.reverse_val] using hfe)
            subst hef
            have hred_eq : TauCeti.SerreGraph.Path.reduce Γ (p.cons (Quiver.reverse f)) = q :=
              TauCeti.SerreGraph.Path.reduce_cons_of_reduce_eq_cons_reverse Γ p q
                (Quiver.reverse f) (by rw [hq, Quiver.reverse_reverse])
            have haux : ∀ (r : Γ.Path a d) (hr : r = q)
                (p' : Γ.Path a c) (hp' : p' = q.cons f)
                (hxp' : x ∈ (𝒢.toGraphOfPartialIsos.pathIso p').dom)
                (hval' : ((𝒢.toGraphOfPartialIsos.pathIso p').toEquiv ⟨x, hxp'⟩).1 =
                  ((𝒢.toGraphOfPartialIsos.pathIso p).toEquiv ⟨x, hx.1⟩).1)
                (hxr : x ∈ (𝒢.toGraphOfPartialIsos.pathIso r).dom)
                (hvalr : ((𝒢.toGraphOfPartialIsos.pathIso r).toEquiv ⟨x, hxr⟩).1 =
                  ((𝒢.toGraphOfPartialIsos.pathIso (p.cons (Quiver.reverse f))).toEquiv
                    ⟨x, hx⟩).1),
                (pathFreeHom (𝒢 := 𝒢) p' x hxp' ≫ eqToHom (congrArg (FreeObj.mk c) hval')) ≫
                  dartFreeHom (𝒢 := 𝒢) (Quiver.reverse f) _ hx.2 =
                pathFreeHom (𝒢 := 𝒢) r x hxr ≫ eqToHom (congrArg (FreeObj.mk d) hvalr) := by
              rintro r rfl _ rfl hxp' hval' hxr hvalr
              have hval'' : ((𝒢.toGraphOfPartialIsos.dartIso f).toEquiv
                  ⟨((𝒢.toGraphOfPartialIsos.pathIso r).toEquiv ⟨x, hxp'.1⟩).1, hxp'.2⟩).1 =
                  ((𝒢.toGraphOfPartialIsos.pathIso p).toEquiv ⟨x, hx.1⟩).1 := hval'
              have hvalr' : ((𝒢.toGraphOfPartialIsos.pathIso r).toEquiv ⟨x, hxr⟩).1 =
                  ((𝒢.toGraphOfPartialIsos.dartIso (Quiver.reverse f)).toEquiv
                    ⟨((𝒢.toGraphOfPartialIsos.pathIso p).toEquiv ⟨x, hx.1⟩).1, hx.2⟩).1 := hvalr
              change ((pathFreeHom (𝒢 := 𝒢) r x hxp'.1 ≫ dartFreeHom (𝒢 := 𝒢) f _ hxp'.2) ≫
                  eqToHom (congrArg (FreeObj.mk c) hval'')) ≫
                  dartFreeHom (𝒢 := 𝒢) (Quiver.reverse f) _ hx.2 =
                pathFreeHom (𝒢 := 𝒢) r x hxr ≫ eqToHom (congrArg (FreeObj.mk d) hvalr')
              have hsub : ∀ {y₁ y₂ : 𝒢.vertexGroupoid c} (hy : y₁ = y₂)
                  (h1 : y₁ ∈ (𝒢.toGraphOfPartialIsos.dartIso (Quiver.reverse f)).dom)
                  (h2 : y₂ ∈ (𝒢.toGraphOfPartialIsos.dartIso (Quiver.reverse f)).dom),
                  eqToHom (congrArg (FreeObj.mk c) hy) ≫
                    dartFreeHom (𝒢 := 𝒢) (Quiver.reverse f) y₂ h2 =
                    dartFreeHom (𝒢 := 𝒢) (Quiver.reverse f) y₁ h1 ≫
                      eqToHom (by subst hy; rfl) := by
                rintro _ _ rfl _ _; simp
              rw [Category.assoc, Category.assoc, hsub hval'' (hval''.symm ▸ hx.2) hx.2,
                ← Category.assoc (dartFreeHom (𝒢 := 𝒢) f _ _),
                dartFreeHom_comp_of_rev (𝒢 := 𝒢) f (Quiver.reverse f) (Γ.reverse_val f) _
                  hxp'.2 (hval''.symm ▸ hx.2),
                eqToHom_trans]
            dsimp only [pathFreeHom]
            rw [ih hx.1]
            exact haux (TauCeti.SerreGraph.Path.reduce Γ (p.cons (Quiver.reverse f))) hred_eq
              (TauCeti.SerreGraph.Path.reduce Γ p) hq
              ((𝒢.toGraphOfPartialIsos.pathIso_restrLe_reduce p).1 hx.1)
              ((𝒢.toGraphOfPartialIsos.pathIso_restrLe_reduce p).2 x hx.1)
              ((𝒢.toGraphOfPartialIsos.pathIso_restrLe_reduce (p.cons (Quiver.reverse f))).1 hx)
              ((𝒢.toGraphOfPartialIsos.pathIso_restrLe_reduce (p.cons (Quiver.reverse f))).2 x hx)

/-- Canonical spanning-tree path morphism in `FreeObj 𝒢` from `⟨v, x⟩` to `⟨r, 𝒢.rootObj hR v x⟩`.
-/
noncomputable def treePathFreeHom (hR : 𝒢.IsRootedAt T r) (v : Γ.V)
    (x : 𝒢.vertexGroupoid v) :
    (⟨v, x⟩ : FreeObj 𝒢) ⟶ ⟨r, 𝒢.rootObj hR v x⟩ :=
  pathFreeHom (𝒢 := 𝒢) (T.path v r) x (mem_pathIso_treePath_dom hR v x) ≫
    eqToHom (congrArg (FreeObj.mk r) (pathIso_treePath_apply hR v x))

/-- At the root vertex `r`, `treePathFreeHom` is an identity arrow up to `rootObj_root`. -/
theorem treePathFreeHom_root (hR : 𝒢.IsRootedAt T r) (x : 𝒢.vertexGroupoid r) :
    treePathFreeHom hR r x = eqToHom (congrArg (FreeObj.mk r) (𝒢.rootObj_root hR x).symm) := by
  dsimp only [treePathFreeHom]
  have aux : ∀ (p : Γ.Path r r) (hp : p = .nil) (hx : x ∈ (𝒢.toGraphOfPartialIsos.pathIso p).dom)
      (hval : ((𝒢.toGraphOfPartialIsos.pathIso p).toEquiv ⟨x, hx⟩).1 = 𝒢.rootObj hR r x),
      pathFreeHom (𝒢 := 𝒢) p x hx ≫ eqToHom (congrArg (FreeObj.mk r) hval) =
        eqToHom (congrArg (FreeObj.mk r) (𝒢.rootObj_root hR x).symm) := by
    rintro _ rfl _ _; exact Category.id_comp _
  exact aux (T.path r r) (T.path_self r) (mem_pathIso_treePath_dom hR r x)
    (pathIso_treePath_apply hR r x)

/-- Along any spanning-tree dart `e ∈ T.darts`, composing `𝒢.freeEdge e z` with `treePathFreeHom`
at the terminus equals `treePathFreeHom` at the origin (up to `rootObj_α_eq_αSrc`). -/
theorem treePathFreeHom_tree_edge (hR : 𝒢.IsRootedAt T r) {e : Γ.E} (he : e ∈ T.darts)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    𝒢.freeEdge e z ≫ treePathFreeHom hR (Γ.tgt e) ((𝒢.α e).obj z) =
      treePathFreeHom hR (Γ.src e) ((𝒢.αSrc e).obj z) ≫
        eqToHom (congrArg (FreeObj.mk r) (𝒢.rootObj_α_eq_αSrc hR he z).symm) := by
  let q : Γ.Path (Γ.src e) r := (Γ.dart e).toPath.comp (T.path (Γ.tgt e) r)
  have hred_eq : TauCeti.SerreGraph.Path.reduce Γ q = T.path (Γ.src e) r := by
    refine T.eq_path (TauCeti.SerreGraph.Path.isReduced_reduce Γ q) fun d hd ↦ ?_
    have hsub := (TauCeti.SerreGraph.Path.darts_reduce_sublist Γ q).subset hd
    simp only [q, TauCeti.SerreGraph.Path.darts_comp, TauCeti.SerreGraph.Path.darts_toPath,
      TauCeti.SerreGraph.dart_val, List.singleton_append, List.mem_cons] at hsub
    exact hsub.elim (fun h ↦ h ▸ he) T.mem_of_mem_darts_path
  have hx₁ : (𝒢.αSrc e).obj z ∈ (𝒢.toGraphOfPartialIsos.pathIso (Γ.dart e).toPath).dom := by
    rw [GraphOfPartialIsos.pathIso_dart_toPath]; exact ⟨z, rfl⟩
  have hval₁ : ((𝒢.toGraphOfPartialIsos.pathIso (Γ.dart e).toPath).toEquiv
      ⟨(𝒢.αSrc e).obj z, hx₁⟩).1 = (𝒢.α e).obj z :=
    (PartialIso.toEquiv_congr (𝒢.toGraphOfPartialIsos.pathIso_dart_toPath e) hx₁).trans
      (edgeIso_apply_αSrc e z ⟨z, rfl⟩)
  have hx₂ : ((𝒢.toGraphOfPartialIsos.pathIso (Γ.dart e).toPath).toEquiv
      ⟨(𝒢.αSrc e).obj z, hx₁⟩).1 ∈ (𝒢.toGraphOfPartialIsos.pathIso (T.path (Γ.tgt e) r)).dom :=
    hval₁.symm ▸ mem_pathIso_treePath_dom hR (Γ.tgt e) ((𝒢.α e).obj z)
  have hxq : (𝒢.αSrc e).obj z ∈ (𝒢.toGraphOfPartialIsos.pathIso q).dom := by
    rw [𝒢.toGraphOfPartialIsos.pathIso_comp]; exact ⟨hx₁, hx₂⟩
  have hcomp := pathFreeHom_comp (𝒢 := 𝒢) (Γ.dart e).toPath (T.path (Γ.tgt e) r)
    ((𝒢.αSrc e).obj z) hxq hx₁ hx₂
  have hred := pathFreeHom_reduce (𝒢 := 𝒢) q ((𝒢.αSrc e).obj z) hxq
  have hdart : pathFreeHom (𝒢 := 𝒢) (Γ.dart e).toPath ((𝒢.αSrc e).obj z) hx₁ =
      𝒢.freeEdge e z ≫ eqToHom (congrArg (FreeObj.mk (Γ.tgt e)) hval₁.symm) := by
    have hx₁_dart : (𝒢.αSrc e).obj z ∈ (𝒢.toGraphOfPartialIsos.dartIso (Γ.dart e)).dom := hx₁.2
    change 𝟙 _ ≫ dartFreeHom (𝒢 := 𝒢) (Γ.dart e) ((𝒢.αSrc e).obj z) hx₁_dart = _
    rw [Category.id_comp, dartFreeHom_dart_αSrc (𝒢 := 𝒢) e z hx₁_dart]
    rfl
  have hred_cast : ∀ (p : Γ.Path (Γ.src e) r) (hp : p = T.path (Γ.src e) r)
      (hxp : (𝒢.αSrc e).obj z ∈ (𝒢.toGraphOfPartialIsos.pathIso p).dom),
      pathFreeHom (𝒢 := 𝒢) p ((𝒢.αSrc e).obj z) hxp =
        pathFreeHom (𝒢 := 𝒢) (T.path (Γ.src e) r) ((𝒢.αSrc e).obj z)
          (mem_pathIso_treePath_dom hR (Γ.src e) ((𝒢.αSrc e).obj z)) ≫
          eqToHom (by subst hp; rfl) := by
    rintro _ rfl _; simp
  have hsub_path : ∀ {y₁ y₂ : 𝒢.vertexGroupoid (Γ.tgt e)} (hy : y₁ = y₂)
      (h1 : y₁ ∈ (𝒢.toGraphOfPartialIsos.pathIso (T.path (Γ.tgt e) r)).dom)
      (h2 : y₂ ∈ (𝒢.toGraphOfPartialIsos.pathIso (T.path (Γ.tgt e) r)).dom),
      eqToHom (congrArg (FreeObj.mk (Γ.tgt e)) hy) ≫
        pathFreeHom (𝒢 := 𝒢) (T.path (Γ.tgt e) r) y₂ h2 =
        pathFreeHom (𝒢 := 𝒢) (T.path (Γ.tgt e) r) y₁ h1 ≫ eqToHom (by subst hy; rfl) := by
    rintro _ _ rfl _ _; simp
  have hq_lhs : pathFreeHom (𝒢 := 𝒢) q ((𝒢.αSrc e).obj z) hxq ≫ eqToHom (by
      have hv : ((𝒢.toGraphOfPartialIsos.pathIso q).toEquiv ⟨(𝒢.αSrc e).obj z, hxq⟩).1 =
          𝒢.rootObj hR (Γ.tgt e) ((𝒢.α e).obj z) := by
        refine (PartialIso.toEquiv_congr (𝒢.toGraphOfPartialIsos.pathIso_comp _ _) hxq).trans ?_
        have hsub : (⟨((𝒢.toGraphOfPartialIsos.pathIso (Γ.dart e).toPath).toEquiv
            ⟨(𝒢.αSrc e).obj z, hx₁⟩).1, hx₂⟩ :
            (𝒢.toGraphOfPartialIsos.pathIso (T.path (Γ.tgt e) r)).dom) =
            ⟨(𝒢.α e).obj z, mem_pathIso_treePath_dom hR (Γ.tgt e) ((𝒢.α e).obj z)⟩ :=
          Subtype.ext hval₁
        exact (congrArg (fun u ↦
          ((𝒢.toGraphOfPartialIsos.pathIso (T.path (Γ.tgt e) r)).toEquiv u).1) hsub).trans
          (pathIso_treePath_apply hR (Γ.tgt e) ((𝒢.α e).obj z))
      exact congrArg (FreeObj.mk r) hv) =
      𝒢.freeEdge e z ≫ treePathFreeHom hR (Γ.tgt e) ((𝒢.α e).obj z) := by
    rw [hcomp, hdart, Category.assoc, Category.assoc, Category.assoc]
    congr 1
    dsimp only [treePathFreeHom]
    rw [← Category.assoc (eqToHom _),
      hsub_path hval₁.symm (mem_pathIso_treePath_dom hR (Γ.tgt e) ((𝒢.α e).obj z)) hx₂,
      Category.assoc, eqToHom_trans, eqToHom_trans]
  rw [← hq_lhs, hred, hred_cast _ hred_eq _, Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_trans]
  dsimp only [treePathFreeHom]
  rw [Category.assoc, eqToHom_trans]

/-- Canonical quotient functor `\mathcal{F}(\mathcal{G}(\Gamma)) \to \pi_1(\mathcal{G}(\Gamma),
T, r)` imposing `(R1)` on spanning-tree edges. -/
@[expose] noncomputable def freeToPi1 (hR : 𝒢.IsRootedAt T r) : FreeObj 𝒢 ⥤ Pi1Obj 𝒢 hR :=
  FreeGroupoid.lift
    (fun a ↦ ⟨𝒢.rootObj hR a.vertex a.obj⟩)
    (fun v ↦ 𝒢.pi1Vtx hR v)
    (fun _ _ ↦ rfl)
    (fun e z ↦ 𝒢.pi1Edge hR e z)
    (fun e z ↦ 𝒢.pi1Edge_inv_eq_rev hR e z)
    (fun e _ _ h ↦ by simpa using 𝒢.pi1Edge_r2 hR e h)

@[simp] theorem freeToPi1_obj (hR : 𝒢.IsRootedAt T r) (a : FreeObj 𝒢) :
    (freeToPi1 hR).obj a = ⟨𝒢.rootObj hR a.vertex a.obj⟩ := rfl

@[simp] theorem freeToPi1_map_freeVtx (hR : 𝒢.IsRootedAt T r) (v : Γ.V)
    {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y) :
    (freeToPi1 hR).map ((𝒢.freeVtx v).map g) = (𝒢.pi1Vtx hR v).map g := by
  dsimp only [freeToPi1]; rw [FreeGroupoid.lift_map_freeVtx]; simp

@[simp] theorem freeToPi1_map_freeEdge (hR : 𝒢.IsRootedAt T r) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (freeToPi1 hR).map (𝒢.freeEdge e z) = 𝒢.pi1Edge hR e z := by
  dsimp only [freeToPi1]; rw [FreeGroupoid.lift_map_freeEdge]

private lemma freeToPi1_map_pathFreeHom_of_tree (hR : 𝒢.IsRootedAt T r) {a b : Γ.V}
    (p : Γ.Path a b) (hp : ∀ e ∈ TauCeti.SerreGraph.Path.darts Γ p, e ∈ T.darts)
    (x : 𝒢.vertexGroupoid a) (hx : x ∈ (𝒢.toGraphOfPartialIsos.pathIso p).dom) :
    (freeToPi1 hR).map (pathFreeHom (𝒢 := 𝒢) p x hx) =
      eqToHom (by
        induction p with
        | nil => rfl
        | @cons c d p e ih =>
            have he : e.1 ∈ T.darts := hp e.1 (by simp)
            have hih := ih (fun d' hd' ↦ hp d' (by simp [hd'])) hx.1
            refine hih.trans ?_
            obtain ⟨e₀, rfl, rfl⟩ := e
            have hdom : ((𝒢.toGraphOfPartialIsos.pathIso p).toEquiv ⟨x, hx.1⟩).1 ∈
                (𝒢.toGraphOfPartialIsos.edgeIso e₀).dom :=
              (𝒢.toGraphOfPartialIsos.dartIso_mk_rfl e₀) ▸ hx.2
            obtain ⟨z, hz⟩ := hdom
            have hmem : (𝒢.αSrc e₀).obj z ∈ (𝒢.toGraphOfPartialIsos.edgeIso e₀).dom := ⟨z, rfl⟩
            have h1 : ((𝒢.toGraphOfPartialIsos.dartIso ⟨e₀, rfl, rfl⟩).toEquiv ⟨_, hx.2⟩).1 =
                (𝒢.α e₀).obj z := by
              refine (PartialIso.toEquiv_congr
                (𝒢.toGraphOfPartialIsos.dartIso_mk_rfl e₀) hx.2).trans ?_
              have hsub : (⟨_, (𝒢.toGraphOfPartialIsos.dartIso_mk_rfl e₀) ▸ hx.2⟩ :
                  (𝒢.toGraphOfPartialIsos.edgeIso e₀).dom) = ⟨(𝒢.αSrc e₀).obj z, hmem⟩ :=
                Subtype.ext hz.symm
              exact (congrArg (fun u ↦
                ((𝒢.toGraphOfPartialIsos.edgeIso e₀).toEquiv u).1) hsub).trans
                (edgeIso_apply_αSrc (𝒢 := 𝒢) e₀ z hmem)
            have hcons : ((𝒢.toGraphOfPartialIsos.pathIso
                (p.cons ⟨e₀, rfl, rfl⟩)).toEquiv ⟨x, hx⟩).1 =
                ((𝒢.toGraphOfPartialIsos.dartIso ⟨e₀, rfl, rfl⟩).toEquiv ⟨_, hx.2⟩).1 := rfl
            exact Pi1Obj.ext (by
              change 𝒢.rootObj hR (Γ.src e₀) _ = 𝒢.rootObj hR (Γ.tgt e₀) _
              rw [← hz, hcons, h1]; exact (𝒢.rootObj_α_eq_αSrc hR he z).symm)) := by
  induction p with
  | nil => exact (freeToPi1 hR).map_id ⟨a, x⟩
  | @cons c d p e ih =>
      have he : e.1 ∈ T.darts := hp e.1 (by simp)
      have hih := ih (fun d' hd' ↦ hp d' (by simp [hd'])) hx.1
      have hdart : ∃ h, (freeToPi1 hR).map (dartFreeHom (𝒢 := 𝒢) e _ hx.2) = eqToHom h := by
        obtain ⟨e₀, rfl, rfl⟩ := e
        dsimp only [dartFreeHom, edgeFreeHom]
        simp only [Functor.map_comp, eqToHom_map, freeToPi1_map_freeEdge, 𝒢.pi1Edge_r1 hR he,
          Category.assoc, eqToHom_trans]
        have h₃ : ∀ {a₁ a₂ a₃ a₄ : Pi1Obj 𝒢 hR} (h₁ : a₁ = a₂) (h₂ : a₂ = a₃) (h₃ : a₃ = a₄),
            ∃ h, eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ = eqToHom h := by
          rintro _ _ _ _ rfl rfl rfl; exact ⟨rfl, by simp⟩
        exact h₃ _ _ _
      obtain ⟨_, hdart⟩ := hdart
      exact ((freeToPi1 hR).map_comp (pathFreeHom (𝒢 := 𝒢) p x hx.1)
          (dartFreeHom (𝒢 := 𝒢) e _ hx.2)).trans
        ((congrArg₂ (· ≫ ·) hih hdart).trans (eqToHom_trans _ _))

/-- Under `freeToPi1 hR`, every spanning-tree path morphism `treePathFreeHom hR v x` collapses to
an `eqToHom` identity arrow. -/
theorem freeToPi1_map_treePathFreeHom (hR : 𝒢.IsRootedAt T r) (v : Γ.V)
    (x : 𝒢.vertexGroupoid v) :
    (freeToPi1 hR).map (treePathFreeHom hR v x) =
      eqToHom (congrArg Pi1Obj.mk (𝒢.rootObj_root hR (𝒢.rootObj hR v x)).symm) := by
  dsimp only [treePathFreeHom]
  rw [(freeToPi1 hR).map_comp,
    freeToPi1_map_pathFreeHom_of_tree hR (T.path v r) (fun _ ↦ T.mem_of_mem_darts_path),
    eqToHom_map, eqToHom_trans]
  rfl

/-- Restriction of `freeToPi1 hR` to the root full subgroupoid `FreeRoot 𝒢 r`. -/
@[expose] noncomputable def freeRootToPi1 (hR : 𝒢.IsRootedAt T r) :
    FreeRoot 𝒢 r ⥤ Pi1Obj 𝒢 hR :=
  freeRootIncl 𝒢 r ⋙ freeToPi1 hR

theorem freeRootToPi1_def (hR : 𝒢.IsRootedAt T r) :
    freeRootToPi1 hR = freeRootIncl 𝒢 r ⋙ freeToPi1 hR := rfl

@[simp] theorem freeRootToPi1_obj (hR : 𝒢.IsRootedAt T r) (a : FreeRoot 𝒢 r) :
    (freeRootToPi1 hR).obj a = ⟨𝒢.rootObj hR r a.obj⟩ := rfl

theorem freeRootToPi1_obj_eq (hR : 𝒢.IsRootedAt T r) (a : FreeRoot 𝒢 r) :
    (freeRootToPi1 hR).obj a = ⟨a.obj⟩ := Pi1Obj.ext (𝒢.rootObj_root hR a.obj)

@[simp] theorem freeRootToPi1_map (hR : 𝒢.IsRootedAt T r) {a b : FreeRoot 𝒢 r} (f : a ⟶ b) :
    (freeRootToPi1 hR).map f = (freeToPi1 hR).map f := rfl

private lemma treePathFreeHom_congr {hR : 𝒢.IsRootedAt T r} {a b : FreeObj 𝒢} (h : a = b) :
    eqToHom h.symm ≫ treePathFreeHom hR a.vertex a.obj =
      treePathFreeHom hR b.vertex b.obj ≫
        eqToHom (congrArg (fun u : FreeObj 𝒢 ↦ (⟨r, 𝒢.rootObj hR u.vertex u.obj⟩ : FreeObj 𝒢))
          h.symm) := by
  subst h; simp

/-- Canonical functor `\pi_1(\mathcal{G}(\Gamma), T, r) \to \mathcal{F}_r(\mathcal{G}(\Gamma))`
sending each generator to its conjugate along the spanning-tree paths `treePathFreeHom`. -/
@[expose] noncomputable def pi1ToFree (hR : 𝒢.IsRootedAt T r) : Pi1Obj 𝒢 hR ⥤ FreeRoot 𝒢 r :=
  Pi1.lift
    (fun a ↦ ⟨a.obj⟩)
    (fun v ↦
      { obj := fun x ↦ ⟨𝒢.rootObj hR v x⟩
        map := fun {x y} g ↦
          ((Groupoid.inv (treePathFreeHom hR v x) ≫ (𝒢.freeVtx v).map g ≫
            treePathFreeHom hR v y) : (⟨r, _⟩ : FreeObj 𝒢) ⟶ ⟨r, _⟩)
        map_id := fun x ↦ by
          change (Groupoid.inv (treePathFreeHom hR v x) ≫ (𝒢.freeVtx v).map (𝟙 x) ≫
            treePathFreeHom hR v x : (⟨r, _⟩ : FreeObj 𝒢) ⟶ ⟨r, _⟩) = 𝟙 _
          simp
        map_comp := fun {x y z} g₁ g₂ ↦ by
          change (Groupoid.inv (treePathFreeHom hR v x) ≫ (𝒢.freeVtx v).map (g₁ ≫ g₂) ≫
            treePathFreeHom hR v z : (⟨r, _⟩ : FreeObj 𝒢) ⟶ ⟨r, _⟩) =
            (Groupoid.inv (treePathFreeHom hR v x) ≫ (𝒢.freeVtx v).map g₁ ≫
              treePathFreeHom hR v y) ≫
            (Groupoid.inv (treePathFreeHom hR v y) ≫ (𝒢.freeVtx v).map g₂ ≫
              treePathFreeHom hR v z)
          simp [Category.assoc] })
    (fun _ _ ↦ rfl)
    (fun e z ↦
      ((Groupoid.inv (treePathFreeHom hR (Γ.src e) ((𝒢.αSrc e).obj z)) ≫
        𝒢.freeEdge e z ≫ treePathFreeHom hR (Γ.tgt e) ((𝒢.α e).obj z)) :
        (⟨r, _⟩ : FreeObj 𝒢) ⟶ ⟨r, _⟩))
    (fun e z ↦ by
      have hsrc := treePathFreeHom_congr (hR := hR) (𝒢.freeObj_edgeRev_src e z)
      have hsrc_inv : Groupoid.inv (treePathFreeHom hR (Γ.tgt e) ((𝒢.α e).obj z)) ≫
            eqToHom (𝒢.freeObj_edgeRev_src e z).symm =
          eqToHom (congrArg (fun u : Pi1Obj 𝒢 hR ↦
              (⟨r, u.obj⟩ : FreeObj 𝒢)) (𝒢.pi1Obj_edgeRev_src hR e z)).symm ≫
            Groupoid.inv (treePathFreeHom hR (Γ.src (Γ.rev e))
              ((𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z))) := by
        have h3 : Groupoid.inv (treePathFreeHom hR (Γ.tgt e) ((𝒢.α e).obj z)) ≫
            eqToHom (𝒢.freeObj_edgeRev_src e z).symm ≫
            treePathFreeHom hR (Γ.src (Γ.rev e)) ((𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z)) =
            eqToHom (congrArg (fun u : Pi1Obj 𝒢 hR ↦ (⟨r, u.obj⟩ : FreeObj 𝒢))
              (𝒢.pi1Obj_edgeRev_src hR e z)).symm := by
          rw [hsrc, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]
        calc Groupoid.inv (treePathFreeHom hR (Γ.tgt e) ((𝒢.α e).obj z)) ≫
              eqToHom (𝒢.freeObj_edgeRev_src e z).symm
            = (Groupoid.inv (treePathFreeHom hR (Γ.tgt e) ((𝒢.α e).obj z)) ≫
                eqToHom (𝒢.freeObj_edgeRev_src e z).symm ≫
                treePathFreeHom hR (Γ.src (Γ.rev e)) ((𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z))) ≫
                Groupoid.inv (treePathFreeHom hR (Γ.src (Γ.rev e))
                  ((𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z))) := by
              simp [Category.assoc]
          _ = eqToHom (congrArg (fun u : Pi1Obj 𝒢 hR ↦ (⟨r, u.obj⟩ : FreeObj 𝒢))
                (𝒢.pi1Obj_edgeRev_src hR e z)).symm ≫
                Groupoid.inv (treePathFreeHom hR (Γ.src (Γ.rev e))
                  ((𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z))) := by
              rw [h3]
      have htgt' : eqToHom (𝒢.freeObj_edgeRev_tgt e z) ≫
            treePathFreeHom hR (Γ.src e) ((𝒢.αSrc e).obj z) =
          treePathFreeHom hR (Γ.tgt (Γ.rev e)) ((𝒢.α (Γ.rev e)).obj (𝒢.edgeRevObj e z)) ≫
            eqToHom (congrArg (fun u : Pi1Obj 𝒢 hR ↦ (⟨r, u.obj⟩ : FreeObj 𝒢))
              (𝒢.pi1Obj_edgeRev_tgt hR e z)) := by
        have h1 := treePathFreeHom_congr (hR := hR) (𝒢.freeObj_edgeRev_tgt e z).symm
        simpa using h1
      refine freeRoot_hom_ext ?_
      simp only [Functor.map_comp, Groupoid.inv_eq_inv, Functor.map_inv, freeRootIncl_map_eqToHom]
      simp only [freeRootIncl_map, freeRootIncl_obj, IsIso.inv_comp, IsIso.inv_inv, Category.assoc]
      rw [← Groupoid.inv_eq_inv (𝒢.freeEdge e z), 𝒢.freeEdge_inv_eq_rev e z]
      simp only [Category.assoc]
      rw [← Groupoid.inv_eq_inv,
        ← Category.assoc (Groupoid.inv (treePathFreeHom hR (Γ.tgt e) ((𝒢.α e).obj z))),
        hsrc_inv, Category.assoc, htgt']
      simp only [Groupoid.inv_eq_inv])
    (fun {e} he z ↦ by
      rw [freeRoot_eqToHom, treePathFreeHom_tree_edge hR he z, ← Category.assoc,
        Groupoid.inv_comp, Category.id_comp])
    (fun e {z₁ z₂} h ↦ by
      refine freeRoot_hom_ext ?_
      simp only [Functor.map_comp, freeRootIncl_map_eqToHom]
      simp only [freeRootIncl_map, freeRootIncl_obj, eqToHom_refl, Category.id_comp,
        Category.comp_id, Category.assoc, Groupoid.inv_eq_inv, IsIso.hom_inv_id_assoc]
      have hr2 : 𝒢.freeVtxMap (Γ.src e) ((𝒢.αSrc e).map h) ≫ 𝒢.freeEdge e z₂ =
          𝒢.freeEdge e z₁ ≫ 𝒢.freeVtxMap (Γ.tgt e) ((𝒢.α e).map h) := 𝒢.freeEdge_r2 e h
      rw [← Category.assoc (𝒢.freeVtxMap (Γ.src e) ((𝒢.αSrc e).map h)), hr2, Category.assoc])

@[simp] theorem pi1ToFree_obj (hR : 𝒢.IsRootedAt T r) (a : Pi1Obj 𝒢 hR) :
    (pi1ToFree hR).obj a = ⟨a.obj⟩ := rfl

@[simp] theorem pi1ToFree_map_pi1Vtx (hR : 𝒢.IsRootedAt T r) (v : Γ.V)
    {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y) :
    (pi1ToFree hR).map ((𝒢.pi1Vtx hR v).map g) =
      ((Groupoid.inv (treePathFreeHom hR v x) ≫ (𝒢.freeVtx v).map g ≫
        treePathFreeHom hR v y) : (⟨r, _⟩ : FreeObj 𝒢) ⟶ ⟨r, _⟩) := by
  dsimp only [pi1ToFree]; rw [Pi1.lift_map_pi1Vtx]; simp

@[simp] theorem pi1ToFree_map_pi1Edge (hR : 𝒢.IsRootedAt T r) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (pi1ToFree hR).map (𝒢.pi1Edge hR e z) =
      ((Groupoid.inv (treePathFreeHom hR (Γ.src e) ((𝒢.αSrc e).obj z)) ≫
        𝒢.freeEdge e z ≫ treePathFreeHom hR (Γ.tgt e) ((𝒢.α e).obj z)) :
        (⟨r, _⟩ : FreeObj 𝒢) ⟶ ⟨r, _⟩) := by
  dsimp only [pi1ToFree]; rw [Pi1.lift_map_pi1Edge]

/-- Composite embedding
`\pi_1(\mathcal{G}(\Gamma), T, r) \hookrightarrow \mathcal{F}(\mathcal{G}(\Gamma))`. -/
@[expose] noncomputable def pi1ToFreeObj (hR : 𝒢.IsRootedAt T r) : Pi1Obj 𝒢 hR ⥤ FreeObj 𝒢 :=
  pi1ToFree hR ⋙ freeRootIncl 𝒢 r

@[simp] theorem pi1ToFreeObj_obj (hR : 𝒢.IsRootedAt T r) (a : Pi1Obj 𝒢 hR) :
    (pi1ToFreeObj hR).obj a = ⟨r, a.obj⟩ := rfl

@[simp] theorem pi1ToFreeObj_map (hR : 𝒢.IsRootedAt T r) {a b : Pi1Obj 𝒢 hR} (f : a ⟶ b) :
    (pi1ToFreeObj hR).map f = (pi1ToFree hR).map f := rfl

/-- Fundamental conjugation identity: projecting a morphism `f : a ⟶ b` of `FreeObj 𝒢` to
`Pi1Obj 𝒢 hR` and mapping back via `pi1ToFreeObj hR` conjugates `f` by the spanning-tree paths. -/
theorem pi1ToFreeObj_map_freeToPi1 (hR : 𝒢.IsRootedAt T r) {a b : FreeObj 𝒢} (f : a ⟶ b) :
    (pi1ToFreeObj hR).map ((freeToPi1 hR).map f) =
      Groupoid.inv (treePathFreeHom hR a.vertex a.obj) ≫ f ≫
        treePathFreeHom hR b.vertex b.obj := by
  induction f using FreeGroupoid.hom_ind with
  | id a => rw [(freeToPi1 hR).map_id, (pi1ToFreeObj hR).map_id]; simp
  | vtx v g =>
      exact (congrArg (pi1ToFreeObj hR).map (freeToPi1_map_freeVtx hR v g)).trans
        (pi1ToFree_map_pi1Vtx hR v g)
  | edge e z =>
      exact (congrArg (pi1ToFreeObj hR).map (freeToPi1_map_freeEdge hR e z)).trans
        (pi1ToFree_map_pi1Edge hR e z)
  | comp ihf ihg =>
      rw [(freeToPi1 hR).map_comp, (pi1ToFreeObj hR).map_comp, ihf, ihg]
      simp [Category.assoc]
  | inv ih =>
      rw [Groupoid.inv_eq_inv, Functor.map_inv, Functor.map_inv, ← Groupoid.inv_eq_inv,
        ← Groupoid.inv_eq_inv, ih]
      simp [Groupoid.inv_eq_inv, Category.assoc]

private lemma eqToHom_cancel_both {C : Type*} [Category C] {a a' b b' : C}
    (ha₁ : a = a') (ha₂ : a' = a) (hb₁ : b = b') (hb₂ : b' = b) (f : a ⟶ b) :
    eqToHom ha₁ ≫ (eqToHom ha₂ ≫ f ≫ eqToHom hb₁) ≫ eqToHom hb₂ = f := by
  subst ha₁ hb₁; simp

theorem pi1ToFree_comp_freeRootToPi1 (hR : 𝒢.IsRootedAt T r) :
    pi1ToFree hR ⋙ freeRootToPi1 hR = 𝟭 (Pi1Obj 𝒢 hR) := by
  have hobj : ∀ a : Pi1Obj 𝒢 hR,
      (pi1ToFree hR ⋙ freeRootToPi1 hR).obj a = (𝟭 (Pi1Obj 𝒢 hR)).obj a :=
    fun a ↦ Pi1Obj.ext (𝒢.rootObj_root hR a.obj)
  refine Pi1.lift_unique hobj ?_ ?_
  · intro v x y g
    have hm : (freeToPi1 hR).map (Groupoid.inv (treePathFreeHom hR v x) ≫
          (𝒢.freeVtx v).map g ≫ treePathFreeHom hR v y) =
        eqToHom (congrArg Pi1Obj.mk (𝒢.rootObj_root hR (𝒢.rootObj hR v x))) ≫
          (𝒢.pi1Vtx hR v).map g ≫
          eqToHom (congrArg Pi1Obj.mk (𝒢.rootObj_root hR (𝒢.rootObj hR v y)).symm) := by
      rw [(freeToPi1 hR).map_comp, (freeToPi1 hR).map_comp,
        Groupoid.inv_eq_inv, (freeToPi1 hR).map_inv, ← Groupoid.inv_eq_inv,
        freeToPi1_map_treePathFreeHom, freeToPi1_map_treePathFreeHom, freeToPi1_map_freeVtx]
      simp [Groupoid.inv_eq_inv]
    have hmap : (pi1ToFree hR ⋙ freeRootToPi1 hR).map ((𝒢.pi1Vtx hR v).map g) =
        eqToHom (hobj ⟨𝒢.rootObj hR v x⟩) ≫ (𝒢.pi1Vtx hR v).map g ≫
          eqToHom (hobj ⟨𝒢.rootObj hR v y⟩).symm :=
      (congrArg (freeToPi1 hR).map (pi1ToFree_map_pi1Vtx hR v g)).trans hm
    rw [hmap]; exact eqToHom_cancel_both _ _ _ _ _
  · intro e z
    have hm : (freeToPi1 hR).map
          (Groupoid.inv (treePathFreeHom hR (Γ.src e) ((𝒢.αSrc e).obj z)) ≫
            𝒢.freeEdge e z ≫ treePathFreeHom hR (Γ.tgt e) ((𝒢.α e).obj z)) =
        eqToHom (congrArg Pi1Obj.mk
            (𝒢.rootObj_root hR (𝒢.rootObj hR (Γ.src e) ((𝒢.αSrc e).obj z)))) ≫
          𝒢.pi1Edge hR e z ≫
          eqToHom (congrArg Pi1Obj.mk
            (𝒢.rootObj_root hR (𝒢.rootObj hR (Γ.tgt e) ((𝒢.α e).obj z))).symm) := by
      rw [(freeToPi1 hR).map_comp, (freeToPi1 hR).map_comp,
        Groupoid.inv_eq_inv, (freeToPi1 hR).map_inv, ← Groupoid.inv_eq_inv,
        freeToPi1_map_treePathFreeHom, freeToPi1_map_treePathFreeHom, freeToPi1_map_freeEdge]
      simp [Groupoid.inv_eq_inv]
    have hmap : (pi1ToFree hR ⋙ freeRootToPi1 hR).map (𝒢.pi1Edge hR e z) =
        eqToHom (hobj ⟨𝒢.rootObj hR (Γ.src e) ((𝒢.αSrc e).obj z)⟩) ≫
          𝒢.pi1Edge hR e z ≫
          eqToHom (hobj ⟨𝒢.rootObj hR (Γ.tgt e) ((𝒢.α e).obj z)⟩).symm :=
      (congrArg (freeToPi1 hR).map (pi1ToFree_map_pi1Edge hR e z)).trans hm
    rw [hmap]; exact eqToHom_cancel_both _ _ _ _ _

private lemma heq_of_eqToHom_conj'' {C : Type*} [Category C] {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {f : a₁ ⟶ b₁} {g : a₂ ⟶ b₂}
    (h : eqToHom ha.symm ≫ f ≫ eqToHom hb = g) : HEq f g := by
  subst ha hb; simpa using h

theorem freeRootToPi1_comp_pi1ToFree (hR : 𝒢.IsRootedAt T r) :
    freeRootToPi1 hR ⋙ pi1ToFree hR = 𝟭 (FreeRoot 𝒢 r) := by
  have hobj : ∀ a : FreeRoot 𝒢 r,
      (freeRootToPi1 hR ⋙ pi1ToFree hR).obj a = (𝟭 (FreeRoot 𝒢 r)).obj a :=
    fun a ↦ FreeRoot.ext (𝒢.rootObj_root hR a.obj)
  refine Functor.hext hobj fun a b f ↦ heq_of_eqToHom_conj'' (hobj a) (hobj b) ?_
  refine freeRoot_hom_ext ?_
  simp only [Functor.map_comp, freeRootIncl_map_eqToHom]
  change eqToHom _ ≫ (pi1ToFreeObj hR).map ((freeToPi1 hR).map f) ≫ eqToHom _ = f
  rw [pi1ToFreeObj_map_freeToPi1, treePathFreeHom_root, treePathFreeHom_root,
    Groupoid.inv_eq_inv, inv_eqToHom]
  exact eqToHom_cancel_both _ _ _ _ _

/-- Strict groupoid isomorphism
`\pi_1(\mathcal{G}(\Gamma), T, r) \cong \mathcal{F}_r(\mathcal{G}(\Gamma))`. -/
@[expose] noncomputable def pi1IsoFreeRoot (hR : 𝒢.IsRootedAt T r) :
    GroupoidIso (Pi1Obj 𝒢 hR) (FreeRoot 𝒢 r) where
  toFunctor := pi1ToFree hR
  invFunctor := freeRootToPi1 hR
  left_inv := pi1ToFree_comp_freeRootToPi1 hR
  right_inv := freeRootToPi1_comp_pi1ToFree hR

@[simp] theorem pi1IsoFreeRoot_toFunctor (hR : 𝒢.IsRootedAt T r) :
    (pi1IsoFreeRoot hR).toFunctor = pi1ToFree hR := rfl

@[simp] theorem pi1IsoFreeRoot_invFunctor (hR : 𝒢.IsRootedAt T r) :
    (pi1IsoFreeRoot hR).invFunctor = freeRootToPi1 hR := rfl

/-- `pi1ToFree hR` is injective on total arrows. -/
theorem pi1ToFree_totalMap_injective (hR : 𝒢.IsRootedAt T r) :
    Function.Injective (totalMap (pi1ToFree hR)) := by
  refine (totalMap_injective_iff_obj_injective_and_faithful (pi1ToFree hR)).mpr
    ⟨fun _ _ h ↦ Pi1Obj.ext (congrArg FreeRoot.obj h), ⟨fun {a b} f g hfg ↦ ?_⟩⟩
  have h1 := Functor.congr_hom (pi1ToFree_comp_freeRootToPi1 hR) f
  have h2 := Functor.congr_hom (pi1ToFree_comp_freeRootToPi1 hR) g
  have hmap : (pi1ToFree hR ⋙ freeRootToPi1 hR).map f =
      (pi1ToFree hR ⋙ freeRootToPi1 hR).map g := by
    simp only [Functor.comp_map, hfg]
  rw [hmap] at h1
  have h3 := eqToHom (congrFun (congrArg Functor.obj (pi1ToFree_comp_freeRootToPi1 hR)) a).symm ≫=
    (h1.symm.trans h2) =≫
    eqToHom (congrFun (congrArg Functor.obj (pi1ToFree_comp_freeRootToPi1 hR)) b)
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id, Functor.id_map] using h3

/-- `pi1ToFreeObj hR` is injective on total arrows. -/
theorem pi1ToFreeObj_totalMap_injective (hR : 𝒢.IsRootedAt T r) :
    Function.Injective (totalMap (pi1ToFreeObj hR)) :=
  (freeRootIncl_totalMap_injective 𝒢 r).comp (pi1ToFree_totalMap_injective hR)

/-- Every vertex groupoid `\mathcal{G}_v` embeds injectively on total arrows into
`\pi_1(\mathcal{G}(\Gamma), T, r)`. -/
theorem GraphOfGroupoids.pi1Vtx_totalMap_injective (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)
    (hR : 𝒢.IsRootedAt T r) (v : Γ.V) : Function.Injective (totalMap (𝒢.pi1Vtx hR v)) := by
  refine (totalMap_injective_iff_obj_injective_and_faithful (𝒢.pi1Vtx hR v)).mpr
    ⟨fun _ _ h ↦ 𝒢.rootObj_injective hR v (congrArg Pi1Obj.obj h), ⟨fun {x y} g₁ g₂ hg ↦ ?_⟩⟩
  have hfree : (pi1ToFree hR).map ((𝒢.pi1Vtx hR v).map g₁) =
      (pi1ToFree hR).map ((𝒢.pi1Vtx hR v).map g₂) := congrArg (pi1ToFree hR).map hg
  rw [pi1ToFree_map_pi1Vtx, pi1ToFree_map_pi1Vtx] at hfree
  have hcancel : (𝒢.freeVtx v).map g₁ = (𝒢.freeVtx v).map g₂ := by
    have h1 := treePathFreeHom hR v x ≫= hfree =≫ Groupoid.inv (treePathFreeHom hR v y)
    simpa only [Groupoid.inv_eq_inv, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      IsIso.hom_inv_id_assoc] using h1
  exact ((totalMap_injective_iff_obj_injective_and_faithful (𝒢.freeVtx v)).mp
    (𝒢.freeVtx_totalMap_injective v)).2.map_injective hcancel

/-- Closed-word Britton's lemma in `\pi_1(\mathcal{G}(\Gamma), T, r)` (`\label{lem:brit}`),
general endpoint form: if a Serre-reduced graph-of-groupoids word `w : GogWord 𝒢 a b` starts and
ends at the same vertex (`a.vertex = b.vertex`) with the same root image, then its image in
`Pi1Obj 𝒢 hR` is not an identity arrow `eqToHom hroot`. -/
theorem pi1_britton_lemma_eqToHom (hR : 𝒢.IsRootedAt T r) {a b : FreeObj 𝒢}
    (w : GogWord 𝒢 a b) (hw : w.IsSerreReduced) (hv : a.vertex = b.vertex)
    (hroot : (freeToPi1 hR).obj a = (freeToPi1 hR).obj b) :
    (freeToPi1 hR).map w.eval ≠ eqToHom hroot := by
  intro heq
  have hab : a = b := by
    cases a; cases b; dsimp only at hv hroot; subst hv
    exact FreeObj.ext rfl (heq_of_eq (𝒢.rootObj_injective hR _ (congrArg Pi1Obj.obj hroot)))
  subst hab
  have h1 : (pi1ToFreeObj hR).map ((freeToPi1 hR).map w.eval) =
      𝟙 (⟨r, 𝒢.rootObj hR a.vertex a.obj⟩ : FreeObj 𝒢) := by
    rw [heq, eqToHom_refl, (pi1ToFreeObj hR).map_id]; rfl
  rw [pi1ToFreeObj_map_freeToPi1] at h1
  have h2 : w.eval = 𝟙 a := by
    have h3 := treePathFreeHom hR a.vertex a.obj ≫= h1 =≫
      Groupoid.inv (treePathFreeHom hR a.vertex a.obj)
    simpa only [Groupoid.inv_eq_inv, Category.assoc, IsIso.hom_inv_id, Category.id_comp,
      Category.comp_id, IsIso.hom_inv_id_assoc] using h3
  exact britton_lemma w hw h2

/-- Closed-word Britton's lemma in `\pi_1(\mathcal{G}(\Gamma), T, r)` (`\label{lem:brit}`): a
Serre-reduced closed word at `a : FreeObj 𝒢` never maps to `𝟙 ((freeToPi1 hR).obj a)`. -/
theorem pi1_britton_lemma (hR : 𝒢.IsRootedAt T r) {a : FreeObj 𝒢}
    (w : GogWord 𝒢 a a) (hw : w.IsSerreReduced) :
    (freeToPi1 hR).map w.eval ≠ 𝟙 ((freeToPi1 hR).obj a) := by
  simpa only [eqToHom_refl] using pi1_britton_lemma_eqToHom hR w hw rfl rfl

end RootIso

end Papers.arxiv_2107_09576

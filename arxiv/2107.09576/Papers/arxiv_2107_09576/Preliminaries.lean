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

public import PaperLib.CategoryTheory.Groupoid.NormalSubgroupoid
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
public import TauCeti.Topology.CategoryTheory.Groupoid.Basic

/-!
# Preliminaries on Serre Graphs, Groupoid Homomorphisms, Actions, Cosets, and Conjugation

This module formalizes the foundational definitions and basic results for Bass-Serre theory of
groupoids: Serre graph stars, valences, subgraphs, isomorphisms, forests, connected components, and
singular-vertex removal; strong groupoid homomorphisms, their kernel injectivity criterion, and
strict groupoid isomorphisms; left groupoid actions, action groupoids, morphisms of groupoid
actions, and topological groupoid actions; wide subgroupoid cosets, left coset actions, and left
transversals; and subgroupoid conjugation with injectivity of conjugation functors.

## Main declarations

* **Serre graphs (`namespace Papers.arxiv_2107_09576`)**: `star`, `valence`, `IsLocallyFinite`,
  `IsRegular`, `IsSingularVertex`, `IsNonsingular`, `Subgraph`, `Subgraph.toSerreGraph`,
  `Subgraph.incl`, `GraphIso`, `GraphIso.ofBijective`, `IsForest`, `component`,
  `isForest_iff_connectedComponent_isTree`, `removeVertex`,
  `isTree_iff_removeVertex_isTree_of_isSingular`.
* **Strong groupoid homomorphisms**: `totalMap`, `IsStrong`,
  `isStrong_iff_obj_injective`, `totalMap_injective_iff_obj_injective_and_faithful`,
  `IsStrong.totalMap_injective_iff_ker_eq_discrete`, `GroupoidIso`, `GroupoidIso.ofBijective`.
* **Left groupoid actions**: `GroupoidAction`, `ActionObj`,
  `GroupoidAction.Hom`, `GroupoidAction.Iso`, `IsTopologicalGroupoidAction`.
* **Cosets and conjugation**: `cosetSetoid`, `Coset`,
  `cosetSet`, `mem_cosetSet_iff_mem_cosetSet`, `cosetSet_eq_of_mem`, `cosetAction`,
  `IsLeftTransversal`, `exists_isLeftTransversal`, `Conjugation`,
  `Conjugation.totalMap_injective_of_obj_injective`, `conjFunctor`,
  `conjFunctor_totalMap_injective`.

## Source correspondence

* `bsgroupoids.tex`:
  - Section 2.1 (`\label{ss:graphs}`): `star`, `valence`, `IsLocallyFinite`,
    `IsRegular`, `IsSingularVertex`, `IsNonsingular`, `Subgraph`, `GraphIso`, `IsForest`,
  `component`,
    `isForest_iff_connectedComponent_isTree`.
  - Section 5.2 (`removeVertex`, terminal vertex criterion): `removeVertex`,
    `isTree_iff_removeVertex_isTree_of_isSingular`.
  - Section 2.3 (`\label{prop:homoinjker}`): `totalMap`, `IsStrong`,
    `isStrong_iff_obj_injective`, `IsStrong.totalMap_injective_iff_ker_eq_discrete`,
    `GroupoidIso`.
  - Section 3 (`\label{def:gpdactionset}`, `\label{rem:actiongpd}`, `\label{def:gpdcosets}`,
    `\label{def:conj}`, `\label{lem:injconj}`): `GroupoidAction`,
    `ActionObj`, `GroupoidAction.Hom`, `GroupoidAction.Iso`, `IsTopologicalGroupoidAction`,
    `cosetSetoid`, `Coset`, `cosetSet`,
    `mem_cosetSet_iff_mem_cosetSet`, `cosetSet_eq_of_mem`, `cosetAction`, `IsLeftTransversal`,
    `exists_isLeftTransversal`, `Conjugation`, `Conjugation.totalMap_injective_of_obj_injective`,
    `conjFunctor`, `conjFunctor_totalMap_injective`.

## Formalization notes

None.
-/

@[expose] public section

universe u v w x y z

namespace Papers.arxiv_2107_09576

open scoped Papers.arxiv_2107_09576

open CategoryTheory TauCeti

/-! ## 1. Serre Graph Preliminaries -/

open TauCeti.SerreGraph

section StarValence
variable (Γ : SerreGraph.{u, v})

/-- The star of a vertex `v` in a Serre graph `Γ`: all darts with terminus `v`. -/
def star (v : Γ.V) : Set Γ.E := {e : Γ.E | Γ.tgt e = v}
theorem star_def (v : Γ.V) : star Γ v = {e : Γ.E | Γ.tgt e = v} := rfl
@[simp, grind =] theorem mem_star_iff {v : Γ.V} {e : Γ.E} : e ∈ star Γ v ↔ Γ.tgt e = v := Iff.rfl

/-- The valence (degree) of a vertex `v` in `Γ`, defined as the cardinality of its star. -/
def valence (v : Γ.V) : Cardinal.{v} := Cardinal.mk (star Γ v)
theorem valence_def (v : Γ.V) : valence Γ v = Cardinal.mk (star Γ v) := rfl

/-- A Serre graph is locally finite if every vertex has finite star. -/
def IsLocallyFinite : Prop := ∀ v : Γ.V, (star Γ v).Finite
theorem isLocallyFinite_iff : IsLocallyFinite Γ ↔ ∀ v : Γ.V, (star Γ v).Finite := Iff.rfl

/-- A Serre graph is `k`-regular if every vertex has valence `k`. -/
def IsRegular (k : ℕ) : Prop := ∀ v : Γ.V, valence Γ v = k
theorem isRegular_iff (k : ℕ) : IsRegular Γ k ↔ ∀ v : Γ.V, valence Γ v = k := Iff.rfl

/-- A regular graph is locally finite. -/
theorem IsRegular.isLocallyFinite {Γ : SerreGraph.{u, v}} {k : ℕ} (h : IsRegular Γ k) :
    IsLocallyFinite Γ := fun v ↦
  Set.finite_coe_iff.mp <| Cardinal.lt_aleph0_iff_finite.mp <|
    (valence_def Γ v ▸ h v).symm ▸ Cardinal.natCast_lt_aleph0

/-- A vertex is singular (or terminal) if its valence equals `1`. -/
def IsSingularVertex (v : Γ.V) : Prop := valence Γ v = 1
theorem isSingularVertex_def (v : Γ.V) : IsSingularVertex Γ v ↔ valence Γ v = 1 := Iff.rfl

/-- A vertex is singular iff it is the terminus of a unique dart. -/
theorem isSingularVertex_iff_existsUnique_tgt {Γ : SerreGraph.{u, v}} {v : Γ.V} :
    IsSingularVertex Γ v ↔ ∃! e : Γ.E, Γ.tgt e = v := by
  rw [isSingularVertex_def, valence_def]
  constructor
  · intro h; obtain ⟨φ⟩ := Cardinal.eq.mp h; let e₀ := φ.symm ⟨0⟩
    refine ⟨e₀.1, e₀.2, fun e he ↦ ?_⟩
    exact congrArg Subtype.val ((φ.eq_symm_apply).mpr (Subsingleton.elim (φ ⟨e, he⟩) ⟨0⟩))
  · rintro ⟨e, he, huniq⟩
    have : Subsingleton (star Γ v) :=
      ⟨fun a b ↦ Subtype.ext ((huniq a.1 a.2).trans (huniq b.1 b.2).symm)⟩
    have : Nonempty (star Γ v) := ⟨⟨e, he⟩⟩; exact Cardinal.mk_eq_one _

/-- A vertex is singular iff it is the origin of a unique dart. -/
theorem isSingularVertex_iff_existsUnique_src {Γ : SerreGraph.{u, v}} {v : Γ.V} :
    IsSingularVertex Γ v ↔ ∃! e : Γ.E, Γ.src e = v := by
  rw [isSingularVertex_iff_existsUnique_tgt]
  constructor <;>
  · rintro ⟨e, he, huniq⟩; refine ⟨Γ.rev e, by simp [he], fun e' he' ↦ ?_⟩
    simpa only [rev_rev] using congrArg Γ.rev (huniq (Γ.rev e') (by simp [he']))

/-- A Serre graph is nonsingular if it has no singular vertices. -/
def IsNonsingular : Prop := ∀ v : Γ.V, ¬ IsSingularVertex Γ v
theorem isNonsingular_iff : IsNonsingular Γ ↔ ∀ v : Γ.V, ¬ IsSingularVertex Γ v := Iff.rfl
end StarValence

section Subgraph
/-- A subgraph of a Serre graph `Γ`: a nonempty set of vertices and a set of darts closed under
reversal, origin, and terminus. -/
@[ext] structure Subgraph (Γ : SerreGraph.{u, v}) where
  /-- The vertex set of the subgraph. -/
  V : Set Γ.V
  /-- The dart set of the subgraph. -/
  E : Set Γ.E
  /-- The vertex set is nonempty. -/
  nonempty_V : V.Nonempty
  /-- Reversal preserves darts of the subgraph. -/
  rev_mem : ∀ {e : Γ.E}, e ∈ E → Γ.rev e ∈ E
  /-- Origins of subgraph darts lie in the subgraph vertices. -/
  src_mem : ∀ {e : Γ.E}, e ∈ E → Γ.src e ∈ V
  /-- Termini of subgraph darts lie in the subgraph vertices. -/
  tgt_mem : ∀ {e : Γ.E}, e ∈ E → Γ.tgt e ∈ V

namespace Subgraph
variable {Γ : SerreGraph.{u, v}} (S : Subgraph Γ)

/-- View a subgraph as a `SerreGraph` in its own right. -/
def toSerreGraph : SerreGraph.{u, v} where
  V := S.V; E := S.E
  src e := ⟨Γ.src e.1, S.src_mem e.2⟩
  rev e := ⟨Γ.rev e.1, S.rev_mem e.2⟩
  rev_rev e := Subtype.ext (Γ.rev_rev e.1)
  rev_ne e he := Γ.rev_ne e.1 (congrArg Subtype.val he)

theorem toSerreGraph_def : S.toSerreGraph =
    { V := S.V, E := S.E, src := fun e ↦ ⟨Γ.src e.1, S.src_mem e.2⟩,
      rev := fun e ↦ ⟨Γ.rev e.1, S.rev_mem e.2⟩,
      rev_rev := fun e ↦ Subtype.ext (Γ.rev_rev e.1),
      rev_ne := fun e he ↦ Γ.rev_ne e.1 (congrArg Subtype.val he) } := rfl
@[simp, grind =] theorem toSerreGraph_src_val (e : S.toSerreGraph.E) :
    (S.toSerreGraph.src e).1 = Γ.src e.1 := rfl
@[simp, grind =] theorem toSerreGraph_rev_val (e : S.toSerreGraph.E) :
    (S.toSerreGraph.rev e).1 = Γ.rev e.1 := rfl
@[simp, grind =] theorem toSerreGraph_tgt_val (e : S.toSerreGraph.E) :
    (S.toSerreGraph.tgt e).1 = Γ.tgt e.1 := rfl
instance nonempty_toSerreGraph_V : Nonempty S.toSerreGraph.V := S.nonempty_V.to_subtype

/-- The canonical inclusion morphism from a subgraph into the ambient graph. -/
def incl : S.toSerreGraph.Hom Γ where
  mapV := Subtype.val; mapE := Subtype.val; map_src _ := rfl; map_rev _ := rfl

theorem incl_def : S.incl =
    { mapV := Subtype.val, mapE := Subtype.val, map_src := fun _ ↦ rfl, map_rev := fun _ ↦ rfl } :=
  rfl
@[simp, grind =] theorem incl_mapV (v : S.toSerreGraph.V) : S.incl.mapV v = v.1 := rfl
@[simp, grind =] theorem incl_mapE (e : S.toSerreGraph.E) : S.incl.mapE e = e.1 := rfl
theorem incl_mapV_injective : Function.Injective S.incl.mapV := Subtype.val_injective
theorem incl_mapE_injective : Function.Injective S.incl.mapE := Subtype.val_injective

/-- Every path in `S.toSerreGraph` maps to a path in `Γ` with the same reducedness. -/
@[simp] theorem isReduced_incl_mapPath_iff {a b : S.toSerreGraph.V} (p : S.toSerreGraph.Path a b) :
    Path.IsReduced Γ (S.incl.toPrefunctor.mapPath p) ↔ Path.IsReduced S.toSerreGraph p :=
  Hom.isReduced_mapPath_iff _ S.incl (fun _ _ _ h ↦ S.incl_mapE_injective h) p

/-- Any subgraph of an acyclic Serre graph is acyclic. -/
theorem isAcyclic_of_ambient (hΓ : Γ.IsAcyclic) : S.toSerreGraph.IsAcyclic := by
  rw [isAcyclic_iff]; intro u p hp
  have hnil := (isAcyclic_iff Γ).mp hΓ u.1 (S.incl.toPrefunctor.mapPath p)
    ((S.isReduced_incl_mapPath_iff p).mpr hp)
  cases p with | nil => rfl | cons _ _ => cases hnil

/-- A path in `Γ` between vertices of `S` whose darts all lie in `S.E` lifts to `S.toSerreGraph`. -/
theorem exists_path_lift {a b : S.toSerreGraph.V} (p : Γ.Path a.1 b.1)
    (hp : ∀ e ∈ Path.darts Γ p, e ∈ S.E) :
    ∃ q : S.toSerreGraph.Path a b, S.incl.toPrefunctor.mapPath q = p := by
  have aux : ∀ {x y : Γ.V} (r : Γ.Path x y), (hx : x ∈ S.V) → (hy : y ∈ S.V) →
      (∀ e ∈ Path.darts Γ r, e ∈ S.E) →
      ∃ q : S.toSerreGraph.Path (⟨x, hx⟩ : S.toSerreGraph.V) (⟨y, hy⟩ : S.toSerreGraph.V),
        S.incl.toPrefunctor.mapPath q = r := by
    intro x y r hx hy hr
    induction r with
    | nil => exact ⟨.nil, rfl⟩
    | @cons w z r e ih =>
      have he : e.1 ∈ S.E := hr e.1 (by simp)
      have hw : w ∈ S.V := e.2.1 ▸ S.src_mem he
      obtain ⟨q, hq⟩ := ih hw (fun d hd ↦ hr d (by simp [hd]))
      let e' : @Quiver.Hom S.toSerreGraph.V S.toSerreGraph.toQuiver ⟨w, hw⟩ ⟨z, hy⟩ :=
        ⟨⟨e.1, he⟩, Subtype.ext e.2.1, Subtype.ext e.2.2⟩
      refine ⟨q.cons e', ?_⟩
      change (S.incl.toPrefunctor.mapPath q).cons (S.incl.toPrefunctor.map e') = r.cons e
      rw [hq]; rfl
  exact aux p a.2 b.2 hp
end Subgraph
end Subgraph

section GraphIso
/-- An isomorphism of Serre graphs: mutually inverse graph homomorphisms. -/
@[ext] structure GraphIso (Γ : SerreGraph.{u, v}) (Δ : SerreGraph.{w, x}) where
  /-- Forward morphism. -/
  toHom : Γ.Hom Δ
  /-- Inverse morphism. -/
  invHom : Δ.Hom Γ
  /-- Left inverse identity. -/
  left_inv : Hom.comp invHom toHom = Hom.id Γ
  /-- Right inverse identity. -/
  right_inv : Hom.comp toHom invHom = Hom.id Δ

namespace GraphIso
/-- Identity isomorphism of a Serre graph. -/
def refl (Γ : SerreGraph.{u, v}) : GraphIso Γ Γ where
  toHom := Hom.id Γ; invHom := Hom.id Γ
  left_inv := Hom.id_comp _ _; right_inv := Hom.id_comp _ _

theorem refl_def (Γ : SerreGraph.{u, v}) :
    refl Γ = ⟨Hom.id Γ, Hom.id Γ, Hom.id_comp _ _, Hom.id_comp _ _⟩ := rfl
@[simp, grind =] theorem refl_toHom (Γ : SerreGraph.{u, v}) : (refl Γ).toHom = Hom.id Γ := rfl
@[simp, grind =] theorem refl_invHom (Γ : SerreGraph.{u, v}) : (refl Γ).invHom = Hom.id Γ := rfl

/-- Symmetry of Serre-graph isomorphisms. -/
def symm {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}} (e : GraphIso Γ Δ) : GraphIso Δ Γ where
  toHom := e.invHom; invHom := e.toHom; left_inv := e.right_inv; right_inv := e.left_inv

theorem symm_def {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}} (e : GraphIso Γ Δ) :
    e.symm = ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩ := rfl
@[simp, grind =] theorem symm_toHom {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    (e : GraphIso Γ Δ) : e.symm.toHom = e.invHom := rfl
@[simp, grind =] theorem symm_invHom {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    (e : GraphIso Γ Δ) : e.symm.invHom = e.toHom := rfl
@[simp] theorem symm_symm {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}} (e : GraphIso Γ Δ) :
    e.symm.symm = e := rfl

/-- Transitivity (composition) of Serre-graph isomorphisms. -/
def trans {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}} {Θ : SerreGraph.{y, z}}
    (e₁ : GraphIso Γ Δ) (e₂ : GraphIso Δ Θ) : GraphIso Γ Θ where
  toHom := Hom.comp e₂.toHom e₁.toHom
  invHom := Hom.comp e₁.invHom e₂.invHom
  left_inv := by
    rw [Hom.comp_assoc (Γ := Γ) e₁.toHom e₂.toHom (Hom.comp e₁.invHom e₂.invHom),
      ← Hom.comp_assoc (Γ := Δ) e₂.toHom e₂.invHom e₁.invHom, e₂.left_inv, Hom.comp_id, e₁.left_inv]
  right_inv := by
    rw [Hom.comp_assoc (Γ := Θ) e₂.invHom e₁.invHom (Hom.comp e₂.toHom e₁.toHom),
      ← Hom.comp_assoc (Γ := Δ) e₁.invHom e₁.toHom e₂.toHom, e₁.right_inv, Hom.comp_id,
      e₂.right_inv]

@[simp, grind =] theorem trans_toHom {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    {Θ : SerreGraph.{y, z}} (e₁ : GraphIso Γ Δ) (e₂ : GraphIso Δ Θ) :
    (e₁.trans e₂).toHom = Hom.comp e₂.toHom e₁.toHom := rfl
@[simp, grind =] theorem trans_invHom {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    {Θ : SerreGraph.{y, z}} (e₁ : GraphIso Γ Δ) (e₂ : GraphIso Δ Θ) :
    (e₁.trans e₂).invHom = Hom.comp e₁.invHom e₂.invHom := rfl

/-- The bijection on vertices induced by a graph isomorphism. -/
def toEquivV {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}} (e : GraphIso Γ Δ) : Γ.V ≃ Δ.V where
  toFun := e.toHom.mapV; invFun := e.invHom.mapV
  left_inv v := by
    simpa only [Hom.comp_mapV, Hom.id_mapV, Function.comp_apply, id_eq] using
      congrFun (congrArg Hom.mapV e.left_inv) v
  right_inv v := by
    simpa only [Hom.comp_mapV, Hom.id_mapV, Function.comp_apply, id_eq] using
      congrFun (congrArg Hom.mapV e.right_inv) v

@[simp, grind =] theorem toEquivV_apply {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    (e : GraphIso Γ Δ) (v : Γ.V) : e.toEquivV v = e.toHom.mapV v := rfl
@[simp, grind =] theorem toEquivV_symm_apply {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    (e : GraphIso Γ Δ) (v : Δ.V) : e.toEquivV.symm v = e.invHom.mapV v := rfl

/-- The bijection on darts induced by a graph isomorphism. -/
def toEquivE {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}} (e : GraphIso Γ Δ) : Γ.E ≃ Δ.E where
  toFun := e.toHom.mapE; invFun := e.invHom.mapE
  left_inv d := by
    simpa only [Hom.comp_mapE, Hom.id_mapE, Function.comp_apply, id_eq] using
      congrFun (congrArg Hom.mapE e.left_inv) d
  right_inv d := by
    simpa only [Hom.comp_mapE, Hom.id_mapE, Function.comp_apply, id_eq] using
      congrFun (congrArg Hom.mapE e.right_inv) d

@[simp, grind =] theorem toEquivE_apply {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    (e : GraphIso Γ Δ) (d : Γ.E) : e.toEquivE d = e.toHom.mapE d := rfl
@[simp, grind =] theorem toEquivE_symm_apply {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    (e : GraphIso Γ Δ) (d : Δ.E) : e.toEquivE.symm d = e.invHom.mapE d := rfl

/-- A graph homomorphism that is bijective on vertices and darts is an isomorphism. -/
noncomputable def ofBijective {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}} (f : Γ.Hom Δ)
    (hV : Function.Bijective f.mapV) (hE : Function.Bijective f.mapE) : GraphIso Γ Δ := by
  let eV := Equiv.ofBijective f.mapV hV
  let eE := Equiv.ofBijective f.mapE hE
  refine
    { toHom := f
      invHom :=
        { mapV := eV.symm, mapE := eE.symm
          map_src := fun d ↦ eV.injective (by
            have h1 : eV (Γ.src (eE.symm d)) = Δ.src (eE (eE.symm d)) := (f.map_src _).symm
            rw [h1, eE.apply_symm_apply, eV.apply_symm_apply])
          map_rev := fun d ↦ eE.injective (by
            have h1 : eE (Γ.rev (eE.symm d)) = Δ.rev (eE (eE.symm d)) := f.map_rev _
            rw [h1, eE.apply_symm_apply, eE.apply_symm_apply]) }
      left_inv := Hom.ext Γ
        (by rw [Hom.comp_mapV, Hom.id_mapV]; exact funext eV.symm_apply_apply)
        (by rw [Hom.comp_mapE, Hom.id_mapE]; exact funext eE.symm_apply_apply)
      right_inv := Hom.ext Δ
        (by rw [Hom.comp_mapV, Hom.id_mapV]; exact funext eV.apply_symm_apply)
        (by rw [Hom.comp_mapE, Hom.id_mapE]; exact funext eE.apply_symm_apply) }

@[simp, grind =] theorem ofBijective_toHom {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    (f : Γ.Hom Δ) (hV : Function.Bijective f.mapV) (hE : Function.Bijective f.mapE) :
    (ofBijective f hV hE).toHom = f := rfl
end GraphIso
end GraphIso

section ForestAndComponents
variable (Γ : SerreGraph.{u, v})

/-- A Serre graph is a forest if it is acyclic (equivalently, every connected component is a
tree). -/
def IsForest : Prop := Γ.IsAcyclic
theorem isForest_def : IsForest Γ ↔ Γ.IsAcyclic := Iff.rfl

/-- The connected component of a vertex `v` in `Γ`, as a subgraph of `Γ`. -/
def componentSubgraph (v : Γ.V) : Subgraph Γ where
  V := {w : Γ.V | Nonempty (Γ.Path v w)}
  E := {e : Γ.E | Nonempty (Γ.Path v (Γ.src e))}
  nonempty_V := ⟨v, ⟨.nil⟩⟩
  rev_mem := fun {e} ⟨p⟩ ↦ ⟨by simpa only [src_rev] using p.cons (Γ.dart e)⟩
  src_mem := fun h ↦ h
  tgt_mem := fun {e} ⟨p⟩ ↦ ⟨p.cons (Γ.dart e)⟩

@[simp, grind =] theorem mem_componentSubgraph_V_iff (v w : Γ.V) :
    w ∈ (componentSubgraph Γ v).V ↔ Nonempty (Γ.Path v w) := Iff.rfl
@[simp, grind =] theorem mem_componentSubgraph_E_iff (v : Γ.V) (e : Γ.E) :
    e ∈ (componentSubgraph Γ v).E ↔ Nonempty (Γ.Path v (Γ.src e)) := Iff.rfl

/-- The connected component of a vertex `v` as a `SerreGraph`. -/
def component (v : Γ.V) : SerreGraph.{u, v} := (componentSubgraph Γ v).toSerreGraph
theorem component_def (v : Γ.V) : component Γ v = (componentSubgraph Γ v).toSerreGraph := rfl

/-- Every connected component of a Serre graph is connected. -/
theorem component_connected (v : Γ.V) : (component Γ v).Connected := by
  let v₀ : (component Γ v).V := ⟨v, ⟨.nil⟩⟩
  refine (connected_iff _).mpr ⟨⟨v₀⟩, ?_⟩
  apply preconnected_of_forall_nonempty_path _ v₀
  rintro ⟨w, ⟨p⟩⟩
  have hdarts : ∀ d ∈ Path.darts Γ p, d ∈ (componentSubgraph Γ v).E := fun d hd ↦ by
    obtain ⟨q, _, _⟩ := Path.exists_eq_cons_comp_of_mem_darts Γ p hd; exact ⟨q⟩
  obtain ⟨q, -⟩ := (componentSubgraph Γ v).exists_path_lift (a := v₀) (b := ⟨w, ⟨p⟩⟩) p hdarts
  exact ⟨q⟩

/-- A Serre graph is a forest (acyclic) if and only if every connected component is a tree. -/
theorem isForest_iff_connectedComponent_isTree :
    IsForest Γ ↔ ∀ v : Γ.V, (component Γ v).IsTree := by
  rw [isForest_def]
  constructor
  · intro hA v
    exact (isTree_iff _).mpr
      ⟨component_connected Γ v, (componentSubgraph Γ v).isAcyclic_of_ambient hA⟩
  · intro hT; rw [isAcyclic_iff]; intro u p hp
    let S := componentSubgraph Γ u
    let u₀ : S.toSerreGraph.V := ⟨u, ⟨.nil⟩⟩
    have hdarts : ∀ d ∈ Path.darts Γ p, d ∈ S.E := fun d hd ↦ by
      obtain ⟨q, _, _⟩ := Path.exists_eq_cons_comp_of_mem_darts Γ p hd; exact ⟨q⟩
    obtain ⟨q, hq⟩ := S.exists_path_lift (a := u₀) (b := u₀) p hdarts
    have hred : Path.IsReduced S.toSerreGraph q :=
      (S.isReduced_incl_mapPath_iff q).mp (hq.symm ▸ hp)
    have hqnil : q = Quiver.Path.nil := (isAcyclic_iff _).mp (hT u).isAcyclic u₀ q hred
    rw [← hq, hqnil]; rfl
end ForestAndComponents

section RemoveVertex
/-- The subgraph `Γ - v` obtained by deleting a vertex `v` and all incident darts, assuming another
vertex exists. -/
def removeVertexSubgraph (Γ : SerreGraph.{u, v}) (v : Γ.V) (hne : ∃ w : Γ.V, w ≠ v) :
    Subgraph Γ where
  V := {w : Γ.V | w ≠ v}
  E := {e : Γ.E | Γ.src e ≠ v ∧ Γ.tgt e ≠ v}
  nonempty_V := hne
  rev_mem := fun {e} ⟨hs, ht⟩ ↦ ⟨by simpa using ht, by simpa using hs⟩
  src_mem := fun ⟨hs, _⟩ ↦ hs
  tgt_mem := fun ⟨_, ht⟩ ↦ ht

@[simp, grind =] theorem mem_removeVertexSubgraph_V_iff (Γ : SerreGraph.{u, v}) (v : Γ.V)
    (hne : ∃ w : Γ.V, w ≠ v) (w : Γ.V) : w ∈ (removeVertexSubgraph Γ v hne).V ↔ w ≠ v := Iff.rfl
@[simp, grind =] theorem mem_removeVertexSubgraph_E_iff (Γ : SerreGraph.{u, v}) (v : Γ.V)
    (hne : ∃ w : Γ.V, w ≠ v) (e : Γ.E) :
    e ∈ (removeVertexSubgraph Γ v hne).E ↔ Γ.src e ≠ v ∧ Γ.tgt e ≠ v := Iff.rfl

/-- The Serre graph `Γ - v` obtained by removing a vertex `v` and its incident darts. -/
def removeVertex (Γ : SerreGraph.{u, v}) (v : Γ.V) : SerreGraph.{u, v} where
  V := {w : Γ.V // w ≠ v}
  E := {e : Γ.E // Γ.src e ≠ v ∧ Γ.tgt e ≠ v}
  src e := ⟨Γ.src e.1, e.2.1⟩
  rev e := ⟨Γ.rev e.1, by simpa using e.2.2, by simpa using e.2.1⟩
  rev_rev e := Subtype.ext (Γ.rev_rev e.1)
  rev_ne e he := Γ.rev_ne e.1 (congrArg Subtype.val he)

theorem removeVertex_def (Γ : SerreGraph.{u, v}) (v : Γ.V) :
    removeVertex Γ v =
      { V := {w : Γ.V // w ≠ v}, E := {e : Γ.E // Γ.src e ≠ v ∧ Γ.tgt e ≠ v},
        src := fun e ↦ ⟨Γ.src e.1, e.2.1⟩,
        rev := fun e ↦ ⟨Γ.rev e.1, by simpa using e.2.2, by simpa using e.2.1⟩,
        rev_rev := fun e ↦ Subtype.ext (Γ.rev_rev e.1),
        rev_ne := fun e he ↦ Γ.rev_ne e.1 (congrArg Subtype.val he) } := rfl
@[simp, grind =] theorem removeVertex_src_val (Γ : SerreGraph.{u, v}) (v : Γ.V)
    (e : (removeVertex Γ v).E) : ((removeVertex Γ v).src e).1 = Γ.src e.1 := rfl
@[simp, grind =] theorem removeVertex_rev_val (Γ : SerreGraph.{u, v}) (v : Γ.V)
    (e : (removeVertex Γ v).E) : ((removeVertex Γ v).rev e).1 = Γ.rev e.1 := rfl
@[simp, grind =] theorem removeVertex_tgt_val (Γ : SerreGraph.{u, v}) (v : Γ.V)
    (e : (removeVertex Γ v).E) : ((removeVertex Γ v).tgt e).1 = Γ.tgt e.1 := rfl

/-- When another vertex exists, `removeVertex Γ v` coincides definitionally with the underlying
graph of `removeVertexSubgraph Γ v hne`. -/
theorem removeVertex_eq_removeVertexSubgraph_toSerreGraph (Γ : SerreGraph.{u, v}) (v : Γ.V)
    (hne : ∃ w : Γ.V, w ≠ v) :
    removeVertex Γ v = (removeVertexSubgraph Γ v hne).toSerreGraph := rfl

/-- A reduced path between vertices distinct from a singular vertex `v` cannot pass through `v`
at any interior vertex, hence uses no dart incident to `v`. -/
private lemma darts_not_incident_of_isReduced_of_isSingular {Γ : SerreGraph.{u, v}} {v : Γ.V}
    (hv : IsSingularVertex Γ v) {a b : Γ.V} (ha : a ≠ v) (hb : b ≠ v) {p : Γ.Path a b}
    (hp : Path.IsReduced Γ p) {e : Γ.E} (he : e ∈ Path.darts Γ p) :
    Γ.src e ≠ v ∧ Γ.tgt e ≠ v := by
  obtain ⟨e₀, he₀_tgt, huniq_tgt⟩ := isSingularVertex_iff_existsUnique_tgt.mp hv
  obtain ⟨e₁, _, huniq_src⟩ := isSingularVertex_iff_existsUnique_src.mp hv
  have hrev_eq : e₁ = Γ.rev e₀ := (huniq_src (Γ.rev e₀) (by simp [he₀_tgt])).symm
  obtain ⟨q, r, hqr⟩ := Path.exists_eq_cons_comp_of_mem_darts Γ p he
  subst hqr
  constructor
  · intro hs
    cases q with
    | nil => exact ha hs
    | @cons c _ q f =>
      have hne := ((Path.isReduced_cons_cons Γ q f (Γ.dart e)).mp (hp.of_comp_left Γ)).2
      exact hne (by
        rw [dart_val, huniq_tgt f.1 (f.2.2.trans hs)]; exact (huniq_src e hs).trans hrev_eq)
  · intro ht
    cases r with
    | nil => exact hb ht
    | cons r' g =>
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp
        (by simp : (Path.darts Γ (r'.cons g)).head?.isSome)
      have hf_src : Γ.src f = v :=
        (Path.src_eq_of_mem_head?_darts Γ (r'.cons g) (Option.mem_def.mpr hf)).trans ht
      have hchain := (Path.isReduced_comp_iff Γ (q.cons (Γ.dart e)) (r'.cons g)).mp hp
      exact hchain.2.2 e (by simp) f (Option.mem_def.mpr hf)
        (by rw [huniq_src f hf_src, hrev_eq, huniq_tgt e ht])

/-- Removing a singular (terminal) vertex from a connected Serre graph with at least two vertices
preserves and reflects being a tree. -/
theorem isTree_iff_removeVertex_isTree_of_isSingular {Γ : SerreGraph.{u, v}}
    (hconn : Γ.Connected) {v : Γ.V} (hne : ∃ w : Γ.V, w ≠ v) (hv : IsSingularVertex Γ v) :
    Γ.IsTree ↔ (removeVertex Γ v).IsTree := by
  rw [removeVertex_eq_removeVertexSubgraph_toSerreGraph Γ v hne]
  let S := removeVertexSubgraph Γ v hne
  have hS_conn : S.toSerreGraph.Connected := by
    refine (connected_iff _).mpr ⟨S.nonempty_toSerreGraph_V, (preconnected_iff _).mpr fun a b ↦ ?_⟩
    obtain ⟨p⟩ := (preconnected_iff Γ).mp ((connected_iff Γ).mp hconn).2 a.1 b.1
    obtain ⟨q, -⟩ := S.exists_path_lift (Path.reduce Γ p) (fun d hd ↦
      darts_not_incident_of_isReduced_of_isSingular hv a.2 b.2 (Path.isReduced_reduce Γ p) hd)
    exact ⟨q⟩
  constructor
  · intro hT; exact (isTree_iff _).mpr ⟨hS_conn, S.isAcyclic_of_ambient hT.isAcyclic⟩
  · intro hST
    refine (isTree_iff _).mpr ⟨hconn, (isAcyclic_iff Γ).mpr fun u p hp ↦ ?_⟩
    by_cases hu : u = v
    · subst u
      cases p with
      | nil => rfl
      | @cons c _ p f =>
        obtain ⟨e₀, he₀_tgt, huniq_tgt⟩ := isSingularVertex_iff_existsUnique_tgt.mp hv
        obtain ⟨e₁, _, huniq_src⟩ := isSingularVertex_iff_existsUnique_src.mp hv
        have hrev_eq : e₁ = Γ.rev e₀ := (huniq_src (Γ.rev e₀) (by simp [he₀_tgt])).symm
        have hf_eq : f.1 = e₀ := huniq_tgt f.1 f.2.2
        have hsrc_ne : Γ.src e₀ ≠ v := fun hloop ↦
          Γ.rev_ne e₀ (hrev_eq.symm.trans (huniq_src e₀ hloop).symm)
        cases p with
        | nil => exact absurd (f.2.1.trans f.2.2.symm) (by rw [hf_eq, he₀_tgt]; exact hsrc_ne)
        | cons p' g =>
          obtain ⟨d₀, hd₀⟩ := Option.isSome_iff_exists.mp
            (by simp : (Path.darts Γ (p'.cons g)).head?.isSome)
          have hd₀_src : Γ.src d₀ = v :=
            Path.src_eq_of_mem_head?_darts Γ (p'.cons g) (Option.mem_def.mpr hd₀)
          have hd₀_eq : d₀ = e₁ := huniq_src d₀ hd₀_src
          obtain ⟨q₁, q₂, hq⟩ := Path.exists_eq_cons_comp_of_mem_darts Γ (p'.cons g)
            (List.mem_of_head? hd₀)
          have hq₁_len : q₁.length = 0 := by
            cases q₁ with
            | nil => rfl
            | @cons x _ q₁' k =>
              exfalso
              have hred_left : Path.IsReduced Γ ((q₁'.cons k).cons (Γ.dart d₀)) := by
                have := hp.of_cons Γ; rw [hq] at this; exact this.of_comp_left Γ
              have hne' := ((Path.isReduced_cons_cons Γ q₁' k (Γ.dart d₀)).mp hred_left).2
              exact hne' (by
                rw [dart_val, huniq_tgt k.1 (k.2.2.trans hd₀_src)]
                exact hd₀_eq.trans hrev_eq)
          cases q₁ with
          | cons _ _ => simp at hq₁_len
          | nil =>
            have hq₂_red : Path.IsReduced Γ q₂ := by
              have := hp.of_cons Γ; rw [hq] at this; exact this.of_comp_right Γ
            have htgt_d₀ : Γ.tgt d₀ = c := by rw [hd₀_eq, hrev_eq, tgt_rev, ← hf_eq, f.2.1]
            have hc_ne : c ≠ Γ.src d₀ := by
              rw [hd₀_src, ← f.2.1, hf_eq]; exact hsrc_ne
            let c₀ : S.toSerreGraph.V := ⟨c, hc_ne⟩
            obtain ⟨q_lift, hq_lift⟩ := S.exists_path_lift (a := c₀) (b := c₀)
              (q₂.cast htgt_d₀ rfl) (fun d hd ↦ by
                rw [Path.darts_cast] at hd
                exact darts_not_incident_of_isReduced_of_isSingular hv
                  (by rw [htgt_d₀]; exact hc_ne) hc_ne hq₂_red hd)
            have hq_lift_red : Path.IsReduced S.toSerreGraph q_lift :=
              (S.isReduced_incl_mapPath_iff q_lift).mp (hq_lift.symm ▸ (by simpa using hq₂_red))
            have hq_lift_nil : q_lift = Quiver.Path.nil :=
              (isAcyclic_iff _).mp hST.isAcyclic c₀ q_lift hq_lift_red
            have hq₂_len : q₂.length = 0 := by
              have h0 : (Path.darts Γ (q₂.cast htgt_d₀ rfl)).length = 0 := by
                rw [← hq_lift, hq_lift_nil]; simp
              rwa [Path.darts_cast, Path.length_darts] at h0
            cases q₂ with
            | cons _ _ => simp at hq₂_len
            | nil =>
              have hback : Path.IsReduced Γ ((Quiver.Path.nil.cons (Γ.dart d₀)).cons f) := by
                simpa [hq] using hp
              exact absurd (by rw [hf_eq, dart_val, hd₀_eq, hrev_eq, rev_rev])
                ((Path.isReduced_cons_cons Γ .nil (Γ.dart d₀) f).mp hback).2
    · let u₀ : S.toSerreGraph.V := ⟨u, hu⟩
      obtain ⟨q, hq⟩ := S.exists_path_lift (a := u₀) (b := u₀) p (fun d hd ↦
        darts_not_incident_of_isReduced_of_isSingular hv hu hu hp hd)
      have hq_red : Path.IsReduced S.toSerreGraph q :=
        (S.isReduced_incl_mapPath_iff q).mp (hq.symm ▸ hp)
      have hq_nil : q = Quiver.Path.nil := (isAcyclic_iff _).mp hST.isAcyclic u₀ q hq_red
      rw [← hq, hq_nil]; rfl
end RemoveVertex



/-! ## 2. Strong Groupoid Homomorphisms and Kernel Criterion -/



section StrongHom
variable {G : Type u} {H : Type w} [Groupoid.{v} G] [Groupoid.{x} H]

/-- The map on total arrow spaces `Quiver.Total G → Quiver.Total H` induced by a functor `F`. -/
def totalMap (F : G ⥤ H) (a : Quiver.Total G) : Quiver.Total H :=
  ⟨F.obj a.left, F.obj a.right, F.map a.hom⟩
theorem totalMap_def (F : G ⥤ H) (a : Quiver.Total G) :
    totalMap F a = ⟨F.obj a.left, F.obj a.right, F.map a.hom⟩ := rfl
@[simp, grind =] theorem totalMap_left (F : G ⥤ H) (a : Quiver.Total G) :
    (totalMap F a).left = F.obj a.left := rfl
@[simp, grind =] theorem totalMap_right (F : G ⥤ H) (a : Quiver.Total G) :
    (totalMap F a).right = F.obj a.right := rfl
@[simp, grind =] theorem totalMap_hom (F : G ⥤ H) (a : Quiver.Total G) :
    (totalMap F a).hom = F.map a.hom := rfl
@[simp, grind =] theorem totalMap_mk (F : G ⥤ H) {a b : G} (f : a ⟶ b) :
    totalMap F ⟨a, b, f⟩ = ⟨F.obj a, F.obj b, F.map f⟩ := rfl

/-- `totalMap` preserves composition of composable total arrows. -/
theorem totalMap_comp (F : G ⥤ H) (a b : Quiver.Total G) (h : a.right = b.left) :
    totalMap F (a.comp b h) = (totalMap F a).comp (totalMap F b) (congrArg F.obj h) := by
  obtain ⟨x, y, f⟩ := a; obtain ⟨y', z, g⟩ := b; dsimp only at h; subst h; simp [totalMap_def]

/-- `totalMap` preserves inversion of total arrows. -/
theorem totalMap_inv (F : G ⥤ H) (a : Quiver.Total G) :
    totalMap F ⟨a.right, a.left, Groupoid.inv a.hom⟩ =
      ⟨(totalMap F a).right, (totalMap F a).left, Groupoid.inv (totalMap F a).hom⟩ := by
  simp [totalMap_def, Groupoid.inv_eq_inv]

/-- A functor between groupoids is strong if whenever two image arrows are composable in `H`,
the original arrows are already composable in `G`. -/
def IsStrong (F : G ⥤ H) : Prop :=
  ∀ a b : Quiver.Total G, (totalMap F a).right = (totalMap F b).left → a.right = b.left
theorem isStrong_def (F : G ⥤ H) :
    IsStrong F ↔
      ∀ a b : Quiver.Total G, (totalMap F a).right = (totalMap F b).left → a.right = b.left :=
  Iff.rfl

/-- A functor between groupoids is strong if and only if it is injective on objects. -/
theorem isStrong_iff_obj_injective (F : G ⥤ H) : IsStrong F ↔ Function.Injective F.obj :=
  ⟨fun hS x y hxy ↦ hS ⟨x, x, 𝟙 x⟩ ⟨y, y, 𝟙 y⟩ hxy, fun hinj _ _ h ↦ hinj h⟩

/-- A functor between groupoids is injective on total arrows iff it is injective on objects and
faithful. -/
theorem totalMap_injective_iff_obj_injective_and_faithful (F : G ⥤ H) :
    Function.Injective (totalMap F) ↔ Function.Injective F.obj ∧ F.Faithful := by
  constructor
  · intro hinj
    have hobj : Function.Injective F.obj := fun x y hxy ↦ by
      have htot : totalMap F ⟨x, x, 𝟙 x⟩ = totalMap F ⟨y, y, 𝟙 y⟩ := by
        simp only [totalMap_mk, F.map_id]; exact Quiver.Total.ext hxy hxy (by rw [hxy])
      exact congrArg Quiver.Total.left (hinj htot)
    refine ⟨hobj, ⟨fun {x y} f g hfg ↦ ?_⟩⟩
    exact eq_of_heq (Quiver.Total.mk.inj (hinj (by simp only [totalMap_mk, hfg]))).2.2
  · rintro ⟨hobj, hF⟩ ⟨x₁, y₁, f₁⟩ ⟨x₂, y₂, f₂⟩ h
    obtain ⟨hx, hy, hmap⟩ := Quiver.Total.mk.inj h
    obtain rfl : x₁ = x₂ := hobj hx; obtain rfl : y₁ = y₂ := hobj hy
    obtain rfl : f₁ = f₂ := hF.map_injective (eq_of_heq hmap); rfl

/-- A strong groupoid homomorphism is injective on arrows if and only if its kernel is the
discrete subgroupoid. -/
theorem IsStrong.totalMap_injective_iff_ker_eq_discrete {F : G ⥤ H} (hS : IsStrong F) :
    Function.Injective (totalMap F) ↔ Subgroupoid.ker F = Subgroupoid.discrete := by
  have hobj : Function.Injective F.obj := (isStrong_iff_obj_injective F).mp hS
  rw [totalMap_injective_iff_obj_injective_and_faithful, Subgroupoid.ker_eq_discrete_iff]
  exact ⟨fun ⟨_, hF⟩ ↦ ⟨hF, Subgroupoid.ker_isTotallyDisconnected_of_obj_injective hobj⟩,
    fun ⟨hF, _⟩ ↦ ⟨hobj, hF⟩⟩
end StrongHom

section GroupoidIso
/-- A strict isomorphism of groupoids: mutually inverse functors `G ⥤ H` and `H ⥤ G`. -/
@[ext] structure GroupoidIso (G : Type u) (H : Type w) [Groupoid.{v} G] [Groupoid.{x} H] where
  /-- Forward functor. -/
  toFunctor : G ⥤ H
  /-- Inverse functor. -/
  invFunctor : H ⥤ G
  /-- Left inverse identity. -/
  left_inv : toFunctor ⋙ invFunctor = 𝟭 G
  /-- Right inverse identity. -/
  right_inv : invFunctor ⋙ toFunctor = 𝟭 H

namespace GroupoidIso
variable {G : Type u} {H : Type w} {K : Type y}
  [Groupoid.{v} G] [Groupoid.{x} H] [Groupoid.{z} K]

/-- Identity isomorphism of a groupoid. -/
def refl (G : Type u) [Groupoid.{v} G] : GroupoidIso G G where
  toFunctor := 𝟭 G; invFunctor := 𝟭 G
  left_inv := Functor.id_comp (𝟭 G); right_inv := Functor.id_comp (𝟭 G)

theorem refl_def (G : Type u) [Groupoid.{v} G] :
    refl G = ⟨𝟭 G, 𝟭 G, Functor.id_comp (𝟭 G), Functor.id_comp (𝟭 G)⟩ := rfl
@[simp, grind =] theorem refl_toFunctor (G : Type u) [Groupoid.{v} G] :
    (refl G).toFunctor = 𝟭 G := rfl
@[simp, grind =] theorem refl_invFunctor (G : Type u) [Groupoid.{v} G] :
    (refl G).invFunctor = 𝟭 G := rfl

/-- Symmetry of strict groupoid isomorphisms. -/
def symm (e : GroupoidIso G H) : GroupoidIso H G where
  toFunctor := e.invFunctor; invFunctor := e.toFunctor
  left_inv := e.right_inv; right_inv := e.left_inv

theorem symm_def (e : GroupoidIso G H) :
    e.symm = ⟨e.invFunctor, e.toFunctor, e.right_inv, e.left_inv⟩ := rfl
@[simp, grind =] theorem symm_toFunctor (e : GroupoidIso G H) :
    e.symm.toFunctor = e.invFunctor := rfl
@[simp, grind =] theorem symm_invFunctor (e : GroupoidIso G H) :
    e.symm.invFunctor = e.toFunctor := rfl
@[simp] theorem symm_symm (e : GroupoidIso G H) : e.symm.symm = e := rfl

/-- Transitivity (composition) of strict groupoid isomorphisms. -/
def trans (e₁ : GroupoidIso G H) (e₂ : GroupoidIso H K) : GroupoidIso G K where
  toFunctor := e₁.toFunctor ⋙ e₂.toFunctor
  invFunctor := e₂.invFunctor ⋙ e₁.invFunctor
  left_inv := by
    rw [Functor.assoc, ← Functor.assoc e₂.toFunctor e₂.invFunctor e₁.invFunctor, e₂.left_inv,
      Functor.id_comp, e₁.left_inv]
  right_inv := by
    rw [Functor.assoc, ← Functor.assoc e₁.invFunctor e₁.toFunctor e₂.toFunctor, e₁.right_inv,
      Functor.id_comp, e₂.right_inv]

@[simp, grind =] theorem trans_toFunctor (e₁ : GroupoidIso G H) (e₂ : GroupoidIso H K) :
    (e₁.trans e₂).toFunctor = e₁.toFunctor ⋙ e₂.toFunctor := rfl
@[simp, grind =] theorem trans_invFunctor (e₁ : GroupoidIso G H) (e₂ : GroupoidIso H K) :
    (e₁.trans e₂).invFunctor = e₂.invFunctor ⋙ e₁.invFunctor := rfl

/-- The bijection on objects induced by a strict groupoid isomorphism. -/
def toObjEquiv (e : GroupoidIso G H) : G ≃ H where
  toFun := e.toFunctor.obj; invFun := e.invFunctor.obj
  left_inv x := congrFun (congrArg Functor.obj e.left_inv) x
  right_inv y := congrFun (congrArg Functor.obj e.right_inv) y

@[simp, grind =] theorem toObjEquiv_apply (e : GroupoidIso G H) (x : G) :
    e.toObjEquiv x = e.toFunctor.obj x := rfl
@[simp, grind =] theorem toObjEquiv_symm_apply (e : GroupoidIso G H) (y : H) :
    e.toObjEquiv.symm y = e.invFunctor.obj y := rfl

/-- A functor between groupoids that is bijective on objects and total arrows is a strict
groupoid isomorphism. -/
noncomputable def ofBijective (F : G ⥤ H) (hobj : Function.Bijective F.obj)
    (htot : Function.Bijective (totalMap F)) : GroupoidIso G H := by
  let eObj : G ≃ H := Equiv.ofBijective F.obj hobj
  let eTot : Quiver.Total G ≃ Quiver.Total H := Equiv.ofBijective (totalMap F) htot
  have hleft : ∀ a : Quiver.Total H, (eTot.symm a).left = eObj.symm a.left := fun a ↦
    eObj.injective (by
      have h1 : eObj (eTot.symm a).left = (eTot (eTot.symm a)).left := rfl
      rw [h1, eTot.apply_symm_apply, eObj.apply_symm_apply])
  have hright : ∀ a : Quiver.Total H, (eTot.symm a).right = eObj.symm a.right := fun a ↦
    eObj.injective (by
      have h1 : eObj (eTot.symm a).right = (eTot (eTot.symm a)).right := rfl
      rw [h1, eTot.apply_symm_apply, eObj.apply_symm_apply])
  have hF_inj_hom : ∀ {x y : G} {f g : x ⟶ y}, F.map f = F.map g → f = g := fun hfg ↦
    ((totalMap_injective_iff_obj_injective_and_faithful F).mp htot.1).2.map_injective hfg
  let invMap : ∀ {a b : H}, (a ⟶ b) → (eObj.symm a ⟶ eObj.symm b) := fun {a b} f ↦
    Quiver.homOfEq (eTot.symm ⟨a, b, f⟩).hom (hleft ⟨a, b, f⟩) (hright ⟨a, b, f⟩)
  have hF_invMap : ∀ {a b : H} (f : a ⟶ b),
      totalMap F ⟨eObj.symm a, eObj.symm b, invMap f⟩ = ⟨a, b, f⟩ := fun {a b} f ↦ by
    change totalMap F ⟨eObj.symm a, eObj.symm b, Quiver.homOfEq _ _ _⟩ = ⟨a, b, f⟩
    rw [Quiver.Total.mk_homOfEq]; exact eTot.apply_symm_apply ⟨a, b, f⟩
  let invF : H ⥤ G :=
    { obj := eObj.symm, map := @invMap
      map_id := fun a ↦ hF_inj_hom <| by
        have ha : F.obj (eObj.symm a) = a := eObj.apply_symm_apply a
        have h2 : totalMap F ⟨eObj.symm a, eObj.symm a, 𝟙 (eObj.symm a)⟩ = ⟨a, a, 𝟙 a⟩ := by
          simp only [totalMap_mk, F.map_id]; exact Quiver.Total.ext ha ha (by rw [ha])
        exact eq_of_heq (Quiver.Total.mk.inj ((hF_invMap (𝟙 a)).trans h2.symm)).2.2
      map_comp := fun {a b c} f g ↦ hF_inj_hom <| by
        have hcomp :
            totalMap F ⟨eObj.symm a, eObj.symm c, invMap f ≫ invMap g⟩ = ⟨a, c, f ≫ g⟩ := by
          calc totalMap F ⟨eObj.symm a, eObj.symm c, invMap f ≫ invMap g⟩
              = totalMap F ((⟨eObj.symm a, eObj.symm b, invMap f⟩ : Quiver.Total G).comp
                  ⟨eObj.symm b, eObj.symm c, invMap g⟩ rfl) := by simp
            _ = (totalMap F ⟨eObj.symm a, eObj.symm b, invMap f⟩).comp
                  (totalMap F ⟨eObj.symm b, eObj.symm c, invMap g⟩) rfl := totalMap_comp F _ _ rfl
            _ = (⟨a, b, f⟩ : Quiver.Total H).comp ⟨b, c, g⟩ rfl :=
                Quiver.Total.comp_congr (hF_invMap f) (hF_invMap g) rfl rfl
            _ = ⟨a, c, f ≫ g⟩ := by simp
        exact eq_of_heq (Quiver.Total.mk.inj ((hF_invMap (f ≫ g)).trans hcomp.symm)).2.2 }
  refine
    { toFunctor := F, invFunctor := invF
      left_inv := Functor.hext eObj.symm_apply_apply (fun x y f ↦
        (Quiver.Total.mk.inj (htot.1 (hF_invMap (F.map f)))).2.2)
      right_inv := Functor.hext eObj.apply_symm_apply (fun _ _ f ↦
        (Quiver.Total.mk.inj (hF_invMap f)).2.2) }

@[simp, grind =] theorem ofBijective_toFunctor (F : G ⥤ H) (hobj : Function.Bijective F.obj)
    (htot : Function.Bijective (totalMap F)) : (ofBijective F hobj htot).toFunctor = F := rfl
end GroupoidIso
end GroupoidIso



/-! ## 3. Left Groupoid Actions, Action Groupoids, Morphisms, and Topological Actions -/



/-- A left action of a groupoid `G` on a type `X`, with surjective momentum map `momentum : X → G`
and compatible left action `smul` satisfying (A1)–(A3). -/
structure GroupoidAction (G : Type u) [Groupoid.{v} G] (X : Type w) where
  /-- The momentum (anchor) map `X → G`. -/
  momentum : X → G
  /-- The momentum map is surjective. -/
  momentum_surjective : Function.Surjective momentum
  /-- Left action of a morphism `g : x ⟶ y` on an element `a : X` with `momentum a = x`. -/
  smul : ∀ {x y : G}, (x ⟶ y) → (a : X) → momentum a = x → X
  /-- (A1) Momentum of `g • a` is the range `y` of `g`. -/
  momentum_smul : ∀ {x y : G} (g : x ⟶ y) (a : X) (ha : momentum a = x),
    momentum (smul g a ha) = y
  /-- (A2) Associativity (in diagrammatic order: `(g₁ ≫ g₂) • a = g₂ • (g₁ • a)`). -/
  comp_smul : ∀ {x y z : G} (g₁ : x ⟶ y) (g₂ : y ⟶ z) (a : X) (ha : momentum a = x),
    smul (g₁ ≫ g₂) a ha = smul g₂ (smul g₁ a ha) (momentum_smul g₁ a ha)
  /-- (A3) Identity morphisms act trivially. -/
  id_smul : ∀ (a : X), smul (𝟙 (momentum a)) a rfl = a

scoped[Papers.arxiv_2107_09576] attribute [simp] GroupoidAction.momentum_smul

namespace GroupoidAction
variable {G : Type u} [Groupoid.{v} G] {X : Type w} {Y : Type x} {Z : Type y}

/-- Action of an identity morphism with an explicit equality proof `ha : A.momentum a = x`. -/
@[simp] theorem id_smul_of_eq (A : GroupoidAction G X) {x : G} (a : X) (ha : A.momentum a = x) :
    A.smul (𝟙 x) a ha = a := by subst ha; exact A.id_smul a

/-- Action of an `eqToHom` morphism is trivial. -/
@[simp] theorem eqToHom_smul (A : GroupoidAction G X) {x y : G} (h : x = y) (a : X)
    (ha : A.momentum a = x) : A.smul (eqToHom h) a ha = a := by subst h; simp

/-- Proof irrelevance and congruence for `GroupoidAction.smul`. -/
theorem smul_congr (A : GroupoidAction G X) {x y x' y' : G} (hx : x = x') (hy : y = y')
    {g : x ⟶ y} {g' : x' ⟶ y'} (hg : eqToHom hx.symm ≫ g ≫ eqToHom hy = g')
    {a a' : X} (ha : a = a') (hax : A.momentum a = x) (hax' : A.momentum a' = x') :
    A.smul g a hax = A.smul g' a' hax' := by
  subst hx hy ha; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg; subst hg; rfl

/-- Applying `g` and then `CategoryTheory.inv g` recovers the original element. -/
@[simp] theorem inv_smul_smul (A : GroupoidAction G X) {x y : G} (g : x ⟶ y) (a : X)
    (ha : A.momentum a = x) :
    A.smul (CategoryTheory.inv g) (A.smul g a ha) (A.momentum_smul g a ha) = a := by
  rw [← A.comp_smul, IsIso.hom_inv_id, A.id_smul_of_eq]

/-- Applying `CategoryTheory.inv g` and then `g` recovers the original element. -/
@[simp] theorem smul_inv_smul (A : GroupoidAction G X) {x y : G} (g : x ⟶ y) (b : X)
    (hb : A.momentum b = y) :
    A.smul g (A.smul (CategoryTheory.inv g) b hb)
      (A.momentum_smul (CategoryTheory.inv g) b hb) = b := by
  rw [← A.comp_smul, IsIso.inv_hom_id, A.id_smul_of_eq]

/-- The action of a fixed morphism `g : x ⟶ y` is injective on the fiber over `x`. -/
theorem smul_injective (A : GroupoidAction G X) {x y : G} (g : x ⟶ y) {a₁ a₂ : X}
    (ha₁ : A.momentum a₁ = x) (ha₂ : A.momentum a₂ = x)
    (h : A.smul g a₁ ha₁ = A.smul g a₂ ha₂) : a₁ = a₂ := by
  calc a₁ = A.smul (CategoryTheory.inv g) (A.smul g a₁ ha₁) (A.momentum_smul g a₁ ha₁) :=
        (A.inv_smul_smul g a₁ ha₁).symm
    _ = A.smul (CategoryTheory.inv g) (A.smul g a₂ ha₂) (A.momentum_smul g a₂ ha₂) :=
        A.smul_congr rfl rfl (by simp) h _ _
    _ = a₂ := A.inv_smul_smul g a₂ ha₂

/-- Applying `g` and then `Groupoid.inv g` recovers the original element. -/
theorem groupoidInv_smul_smul (A : GroupoidAction G X) {x y : G} (g : x ⟶ y) (a : X)
    (ha : A.momentum a = x) :
    A.smul (Groupoid.inv g) (A.smul g a ha) (A.momentum_smul g a ha) = a := by
  rw [← A.comp_smul, Groupoid.comp_inv, A.id_smul_of_eq]

/-- Applying `Groupoid.inv g` and then `g` recovers the original element. -/
theorem smul_groupoidInv_smul (A : GroupoidAction G X) {x y : G} (g : x ⟶ y) (b : X)
    (hb : A.momentum b = y) :
    A.smul g (A.smul (Groupoid.inv g) b hb) (A.momentum_smul (Groupoid.inv g) b hb) = b := by
  rw [← A.comp_smul, Groupoid.inv_comp, A.id_smul_of_eq]

/-- The bijection between fibers `{a // A.momentum a = x}` and `{b // A.momentum b = y}`
induced by a morphism `g : x ⟶ y`. -/
def smulEquivFiber (A : GroupoidAction G X) {x y : G} (g : x ⟶ y) :
    {a : X // A.momentum a = x} ≃ {b : X // A.momentum b = y} where
  toFun a := ⟨A.smul g a.1 a.2, A.momentum_smul g a.1 a.2⟩
  invFun b := ⟨A.smul (Groupoid.inv g) b.1 b.2, A.momentum_smul (Groupoid.inv g) b.1 b.2⟩
  left_inv a := Subtype.ext (A.groupoidInv_smul_smul g a.1 a.2)
  right_inv b := Subtype.ext (A.smul_groupoidInv_smul g b.1 b.2)

@[simp, grind =] theorem smulEquivFiber_apply_val (A : GroupoidAction G X) {x y : G} (g : x ⟶ y)
    (a : {a : X // A.momentum a = x}) : (A.smulEquivFiber g a).1 = A.smul g a.1 a.2 := rfl
@[simp, grind =] theorem smulEquivFiber_symm_apply_val (A : GroupoidAction G X) {x y : G}
    (g : x ⟶ y) (b : {b : X // A.momentum b = y}) :
    ((A.smulEquivFiber g).symm b).1 = A.smul (Groupoid.inv g) b.1 b.2 := rfl

/-- A left groupoid action is transitive if any two elements lie in the same orbit. -/
def IsTransitive (A : GroupoidAction G X) : Prop :=
  ∀ a b : X, ∃ g : A.momentum a ⟶ A.momentum b, A.smul g a rfl = b
theorem isTransitive_iff (A : GroupoidAction G X) :
    A.IsTransitive ↔ ∀ a b : X, ∃ g : A.momentum a ⟶ A.momentum b, A.smul g a rfl = b := Iff.rfl

/-- A left groupoid action is free if every element fixing some `a` is an identity morphism. -/
def IsFree (A : GroupoidAction G X) : Prop :=
  ∀ (a : X) (g : A.momentum a ⟶ A.momentum a), A.smul g a rfl = a → g = 𝟙 (A.momentum a)
theorem isFree_iff (A : GroupoidAction G X) :
    A.IsFree ↔ ∀ (a : X) (g : A.momentum a ⟶ A.momentum a),
      A.smul g a rfl = a → g = 𝟙 (A.momentum a) := Iff.rfl

/-- The orbit equivalence relation on `X` induced by a left groupoid action. -/
def orbitRel (A : GroupoidAction G X) : Setoid X where
  r a b := ∃ g : A.momentum a ⟶ A.momentum b, A.smul g a rfl = b
  iseqv :=
    { refl := fun a ↦ ⟨𝟙 (A.momentum a), A.id_smul a⟩
      symm := by
        rintro a b ⟨g, hg⟩
        refine ⟨Groupoid.inv g, ?_⟩
        calc A.smul (Groupoid.inv g) b rfl
            = A.smul (Groupoid.inv g) (A.smul g a rfl) (A.momentum_smul g a rfl) :=
              A.smul_congr rfl rfl (by simp) hg.symm _ _
          _ = a := A.groupoidInv_smul_smul g a rfl
      trans := by
        rintro a b c ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
        refine ⟨g₁ ≫ g₂, ?_⟩; rw [A.comp_smul]
        exact (A.smul_congr rfl rfl (by simp) hg₁ _ _).trans hg₂ }

theorem orbitRel_iff (A : GroupoidAction G X) (a b : X) :
    A.orbitRel.r a b ↔ ∃ g : A.momentum a ⟶ A.momentum b, A.smul g a rfl = b := Iff.rfl

/-- The orbit of an element `a : X` under a left groupoid action. -/
def orbit (A : GroupoidAction G X) (a : X) : Set X :=
  {b : X | ∃ g : A.momentum a ⟶ A.momentum b, A.smul g a rfl = b}
theorem orbit_def (A : GroupoidAction G X) (a : X) :
    A.orbit a = {b : X | ∃ g : A.momentum a ⟶ A.momentum b, A.smul g a rfl = b} := rfl
@[simp, grind =] theorem mem_orbit_iff (A : GroupoidAction G X) (a b : X) :
    b ∈ A.orbit a ↔ ∃ g : A.momentum a ⟶ A.momentum b, A.smul g a rfl = b := Iff.rfl
theorem mem_orbit_self (A : GroupoidAction G X) (a : X) : a ∈ A.orbit a :=
  ⟨𝟙 (A.momentum a), A.id_smul a⟩

/-- The saturation `G • S` of a subset `S ⊆ X` under the groupoid action. -/
def saturation (A : GroupoidAction G X) (S : Set X) : Set X :=
  {b : X | ∃ a ∈ S, ∃ g : A.momentum a ⟶ A.momentum b, A.smul g a rfl = b}
theorem saturation_def (A : GroupoidAction G X) (S : Set X) :
    A.saturation S =
      {b : X | ∃ a ∈ S, ∃ g : A.momentum a ⟶ A.momentum b, A.smul g a rfl = b} := rfl
@[simp, grind =] theorem mem_saturation_iff (A : GroupoidAction G X) (S : Set X) (b : X) :
    b ∈ A.saturation S ↔ ∃ a ∈ S, b ∈ A.orbit a := Iff.rfl

/-- A subset `S ⊆ X` is saturated if it equals its own saturation. -/
def isSaturated (A : GroupoidAction G X) (S : Set X) : Prop := A.saturation S = S
theorem isSaturated_def (A : GroupoidAction G X) (S : Set X) :
    A.isSaturated S ↔ A.saturation S = S := Iff.rfl

/-- The saturation of `S` is the union of the orbits of elements of `S`. -/
theorem saturation_eq_biUnion_orbit (A : GroupoidAction G X) (S : Set X) :
    A.saturation S = ⋃ a ∈ S, A.orbit a := by ext b; simp

/-- A morphism of left `G`-sets commutes with momentum maps and the groupoid action. -/
@[ext] structure Hom (A : GroupoidAction G X) (B : GroupoidAction G Y) where
  /-- Underlying function `X → Y`. -/
  toFun : X → Y
  /-- Momentum compatibility. -/
  momentum_map : ∀ a : X, B.momentum (toFun a) = A.momentum a
  /-- Equivariance with respect to the groupoid action. -/
  map_smul : ∀ {x y : G} (g : x ⟶ y) (a : X) (ha : A.momentum a = x),
    toFun (A.smul g a ha) = B.smul g (toFun a) ((momentum_map a).trans ha)

scoped[Papers.arxiv_2107_09576] attribute [simp]
  GroupoidAction.Hom.momentum_map GroupoidAction.Hom.map_smul

namespace Hom
/-- Identity morphism of a left `G`-set. -/
def id (A : GroupoidAction G X) : Hom A A where
  toFun := _root_.id; momentum_map _ := rfl; map_smul _ _ _ := rfl
@[simp, grind =] theorem id_toFun (A : GroupoidAction G X) (a : X) : (id A).toFun a = a := rfl

/-- Composition of morphisms of left `G`-sets. -/
def comp {A : GroupoidAction G X} {B : GroupoidAction G Y} {C : GroupoidAction G Z}
    (g : Hom B C) (f : Hom A B) : Hom A C where
  toFun := g.toFun ∘ f.toFun
  momentum_map a := (g.momentum_map (f.toFun a)).trans (f.momentum_map a)
  map_smul {x y} γ a ha := by
    change g.toFun (f.toFun (A.smul γ a ha)) = C.smul γ (g.toFun (f.toFun a)) _
    rw [f.map_smul, g.map_smul]

@[simp, grind =] theorem comp_toFun {A : GroupoidAction G X} {B : GroupoidAction G Y}
    {C : GroupoidAction G Z} (g : Hom B C) (f : Hom A B) (a : X) :
    (comp g f).toFun a = g.toFun (f.toFun a) := rfl
@[simp] theorem id_comp {A : GroupoidAction G X} {B : GroupoidAction G Y} (f : Hom A B) :
    comp (id B) f = f := rfl
@[simp] theorem comp_id {A : GroupoidAction G X} {B : GroupoidAction G Y} (f : Hom A B) :
    comp f (id A) = f := rfl
end Hom

/-- An isomorphism of left `G`-sets: mutually inverse morphisms of groupoid actions. -/
@[ext] structure Iso (A : GroupoidAction G X) (B : GroupoidAction G Y) where
  /-- Forward morphism. -/
  toHom : Hom A B
  /-- Inverse morphism. -/
  invHom : Hom B A
  /-- Left inverse identity. -/
  left_inv : Hom.comp invHom toHom = Hom.id A
  /-- Right inverse identity. -/
  right_inv : Hom.comp toHom invHom = Hom.id B

namespace Iso
/-- Identity isomorphism of a left `G`-set. -/
def refl (A : GroupoidAction G X) : Iso A A where
  toHom := Hom.id A; invHom := Hom.id A; left_inv := rfl; right_inv := rfl
/-- Symmetry of left `G`-set isomorphisms. -/
def symm {A : GroupoidAction G X} {B : GroupoidAction G Y} (e : Iso A B) : Iso B A where
  toHom := e.invHom; invHom := e.toHom; left_inv := e.right_inv; right_inv := e.left_inv
/-- Transitivity of left `G`-set isomorphisms. -/
def trans {A : GroupoidAction G X} {B : GroupoidAction G Y} {C : GroupoidAction G Z}
    (e₁ : Iso A B) (e₂ : Iso B C) : Iso A C where
  toHom := Hom.comp e₂.toHom e₁.toHom
  invHom := Hom.comp e₁.invHom e₂.invHom
  left_inv := by
    ext a
    have h2 := congrFun (congrArg Hom.toFun e₂.left_inv) (e₁.toHom.toFun a)
    exact (congrArg e₁.invHom.toFun h2).trans (congrFun (congrArg Hom.toFun e₁.left_inv) a)
  right_inv := by
    ext c
    have h1 := congrFun (congrArg Hom.toFun e₁.right_inv) (e₂.invHom.toFun c)
    exact (congrArg e₂.toHom.toFun h1).trans (congrFun (congrArg Hom.toFun e₂.right_inv) c)

/-- The underlying bijection `X ≃ Y` of an isomorphism of left `G`-sets. -/
def toEquiv {A : GroupoidAction G X} {B : GroupoidAction G Y} (e : Iso A B) : X ≃ Y where
  toFun := e.toHom.toFun; invFun := e.invHom.toFun
  left_inv a := congrFun (congrArg Hom.toFun e.left_inv) a
  right_inv b := congrFun (congrArg Hom.toFun e.right_inv) b

@[simp, grind =] theorem toEquiv_apply {A : GroupoidAction G X} {B : GroupoidAction G Y}
    (e : Iso A B) (a : X) : e.toEquiv a = e.toHom.toFun a := rfl
@[simp, grind =] theorem toEquiv_symm_apply {A : GroupoidAction G X} {B : GroupoidAction G Y}
    (e : Iso A B) (b : Y) : e.toEquiv.symm b = e.invHom.toFun b := rfl
end Iso
end GroupoidAction

/-- Wrapper type carrying the action groupoid (semidirect product `G ⋉ X`) structure associated to
a left groupoid action `A : GroupoidAction G X`. -/
@[ext] structure ActionObj {G : Type u} [Groupoid.{v} G] {X : Type w}
    (A : GroupoidAction G X) where
  /-- The underlying element of `X`. -/
  as : X

namespace ActionObj
variable {G : Type u} [Groupoid.{v} G] {X : Type w} {A : GroupoidAction G X}

/-- The action groupoid structure on `ActionObj A`, with morphisms `a ⟶ b` given by arrows
`g : A.momentum a.as ⟶ A.momentum b.as` satisfying `g • a.as = b.as`. -/
instance instGroupoid : Groupoid.{v} (ActionObj A) where
  Hom a b := {g : A.momentum a.as ⟶ A.momentum b.as // A.smul g a.as rfl = b.as}
  id a := ⟨𝟙 (A.momentum a.as), A.id_smul a.as⟩
  comp {a b c} f g :=
    ⟨f.1 ≫ g.1, by rw [A.comp_smul]; exact (A.smul_congr rfl rfl (by simp) f.2 _ _).trans g.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)
  inv {a b} f :=
    ⟨Groupoid.inv f.1, by
      calc A.smul (Groupoid.inv f.1) b.as rfl
          = A.smul (Groupoid.inv f.1) (A.smul f.1 a.as rfl) (A.momentum_smul f.1 a.as rfl) :=
            A.smul_congr rfl rfl (by simp) f.2.symm _ _
        _ = a.as := A.groupoidInv_smul_smul f.1 a.as rfl⟩
  inv_comp f := Subtype.ext (Groupoid.inv_comp f.1)
  comp_inv f := Subtype.ext (Groupoid.comp_inv f.1)

@[simp, grind =] theorem id_val (a : ActionObj A) : (𝟙 a : a ⟶ a).1 = 𝟙 (A.momentum a.as) := rfl
@[simp, grind =] theorem comp_val {a b c : ActionObj A} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl
@[simp, grind =] theorem inv_val {a b : ActionObj A} (f : a ⟶ b) :
    (CategoryTheory.inv f).1 = CategoryTheory.inv f.1 := by
  simp only [← Groupoid.inv_eq_inv]; rfl

/-- Bijection identifying the total arrow space `Quiver.Total (ActionObj A)` with the fibered
product `G * X = {(g, a) ∈ Quiver.Total G × X | g.left = A.momentum a}`. -/
def totalEquivFiberedProd (A : GroupoidAction G X) :
    Quiver.Total (ActionObj A) ≃ {p : Quiver.Total G × X // p.1.left = A.momentum p.2} where
  toFun t := ⟨(⟨A.momentum t.left.as, A.momentum t.right.as, t.hom.1⟩, t.left.as), rfl⟩
  invFun p :=
    ⟨⟨p.1.2⟩, ⟨A.smul p.1.1.hom p.1.2 p.2.symm⟩,
      ⟨eqToHom p.2.symm ≫ p.1.1.hom ≫ eqToHom (A.momentum_smul p.1.1.hom p.1.2 p.2.symm).symm, by
        rw [A.comp_smul, A.comp_smul]
        have h1 : A.smul (eqToHom p.2.symm) p.1.2 rfl = p.1.2 := A.eqToHom_smul p.2.symm p.1.2 rfl
        have h2 : A.smul p.1.1.hom (A.smul (eqToHom p.2.symm) p.1.2 rfl)
            (A.momentum_smul _ _ _) = A.smul p.1.1.hom p.1.2 p.2.symm :=
          A.smul_congr rfl rfl (by simp) h1 _ _
        have h3 := A.eqToHom_smul (A.momentum_smul p.1.1.hom p.1.2 p.2.symm).symm
          (A.smul p.1.1.hom p.1.2 p.2.symm) (A.momentum_smul p.1.1.hom p.1.2 p.2.symm)
        exact (A.smul_congr rfl rfl (by simp) h2 _ _).trans h3⟩⟩
  left_inv t := by
    obtain ⟨⟨a⟩, ⟨b⟩, ⟨g, hg⟩⟩ := t
    have hsm : (⟨A.smul g a rfl⟩ : ActionObj A) = ⟨b⟩ := congrArg ActionObj.mk hg
    refine Quiver.Total.ext rfl hsm ?_
    have hval : ∀ {x y : ActionObj A} (hy : x = y) (f₁ : ActionObj.mk a ⟶ x)
        (f₂ : ActionObj.mk a ⟶ y), HEq f₁.1 f₂.1 → HEq f₁ f₂ := by
      rintro x _ rfl ⟨f₁, _⟩ ⟨f₂, _⟩ hf; exact heq_of_eq (Subtype.ext (eq_of_heq hf))
    refine hval hsm _ _ ?_
    change HEq (eqToHom rfl ≫ g ≫ eqToHom (A.momentum_smul g a rfl).symm) g
    have aux : ∀ {z₁ z₂ : G} (h : z₁ = z₂) (u : A.momentum a ⟶ z₁), HEq (u ≫ eqToHom h) u := by
      rintro z _ rfl u; simp
    simpa only [eqToHom_refl, Category.id_comp] using aux (A.momentum_smul g a rfl).symm g
  right_inv p := by
    obtain ⟨⟨⟨x, y, g⟩, a⟩, h⟩ := p; dsimp only at h ⊢; subst h
    apply Subtype.ext; apply Prod.ext
    · dsimp only
      have hm := A.momentum_smul g a rfl
      refine Quiver.Total.ext rfl hm ?_
      have aux : ∀ {z₁ z₂ : G} (hz : z₁ = z₂) (u : A.momentum a ⟶ z₁), HEq (u ≫ eqToHom hz) u := by
        rintro z _ rfl u; simp
      simpa only [eqToHom_refl, Category.id_comp] using aux hm.symm g
    · rfl

@[simp, grind =] theorem totalEquivFiberedProd_apply_val (A : GroupoidAction G X)
    (t : Quiver.Total (ActionObj A)) : (totalEquivFiberedProd A t).1 =
      (⟨A.momentum t.left.as, A.momentum t.right.as, t.hom.1⟩, t.left.as) := rfl
end ActionObj

/-- A left groupoid action `A : GroupoidAction G X` is a topological groupoid action when the
momentum map is continuous and open, and the action map on the fibered product
`{(g, a) ∈ Quiver.Total G × X | g.left = A.momentum a}` is continuous. -/
class IsTopologicalGroupoidAction {G : Type u} [Groupoid.{v} G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [TauCeti.IsTopologicalGroupoid G]
    {X : Type w} [TopologicalSpace X] (A : GroupoidAction G X) : Prop where
  /-- The momentum map is continuous. -/
  continuous_momentum : Continuous A.momentum
  /-- The momentum map is open. -/
  isOpenMap_momentum : IsOpenMap A.momentum
  /-- The action map on composable pairs `(g, a)` with `g.left = A.momentum a` is continuous. -/
  continuous_action :
    Continuous fun p : {p : Quiver.Total G × X // p.1.left = A.momentum p.2} ↦
      A.smul p.1.1.hom p.1.2 p.2.symm



/-! ## 4. Wide Subgroupoid Cosets, Left Coset Action, and Transversals -/



section Cosets
variable {G : Type u} [Groupoid.{v} G]

/-- The coset equivalence relation on `Quiver.Total G` induced by a wide subgroupoid `H`:
`a ~ b` iff `a` and `b` have the same range and `a = h ≫ b` for some arrow `h ∈ H`
(corresponding to paper `g₁ = g₂ h` under functional-vs-diagrammatic order). -/
def cosetSetoid (H : Subgroupoid G) (hH : H.IsWide) : Setoid (Quiver.Total G) where
  r a b :=
    ∃ (h : a.left ⟶ b.left), h ∈ H.arrows a.left b.left ∧
      ∃ hr : a.right = b.right, a.hom ≫ eqToHom hr = h ≫ b.hom
  iseqv :=
    { refl := fun a ↦ ⟨𝟙 a.left, hH.wide a.left, rfl, by simp⟩
      symm := by
        rintro a b ⟨h, hh, hr, heq⟩
        refine ⟨Groupoid.inv h, H.inv hh, hr.symm, ?_⟩
        calc b.hom ≫ eqToHom hr.symm
            = (Groupoid.inv h ≫ (h ≫ b.hom)) ≫ eqToHom hr.symm := by simp
          _ = (Groupoid.inv h ≫ (a.hom ≫ eqToHom hr)) ≫ eqToHom hr.symm := by rw [heq]
          _ = Groupoid.inv h ≫ a.hom := by simp [Category.assoc]
      trans := by
        rintro a b c ⟨h₁, hh₁, hr₁, heq₁⟩ ⟨h₂, hh₂, hr₂, heq₂⟩
        refine ⟨h₁ ≫ h₂, H.mul hh₁ hh₂, hr₁.trans hr₂, ?_⟩
        calc a.hom ≫ eqToHom (hr₁.trans hr₂)
            = (a.hom ≫ eqToHom hr₁) ≫ eqToHom hr₂ := by simp [Category.assoc]
          _ = (h₁ ≫ b.hom) ≫ eqToHom hr₂ := by rw [heq₁]
          _ = h₁ ≫ (b.hom ≫ eqToHom hr₂) := Category.assoc _ _ _
          _ = h₁ ≫ (h₂ ≫ c.hom) := by rw [heq₂]
          _ = (h₁ ≫ h₂) ≫ c.hom := (Category.assoc _ _ _).symm }

theorem cosetSetoid_rel_iff (H : Subgroupoid G) (hH : H.IsWide) (a b : Quiver.Total G) :
    (cosetSetoid H hH).r a b ↔
      ∃ (h : a.left ⟶ b.left), h ∈ H.arrows a.left b.left ∧
        ∃ hr : a.right = b.right, a.hom ≫ eqToHom hr = h ≫ b.hom := Iff.rfl

/-- The type of cosets of a wide subgroupoid `H` in `G`. -/
def Coset (H : Subgroupoid G) (hH : H.IsWide) : Type (max u v) :=
  _root_.Quotient (cosetSetoid H hH)

namespace Coset
/-- The coset represented by a total arrow `a : Quiver.Total G`. -/
def mk {H : Subgroupoid G} {hH : H.IsWide} (a : Quiver.Total G) : Coset H hH :=
  _root_.Quotient.mk (cosetSetoid H hH) a
theorem mk_def {H : Subgroupoid G} {hH : H.IsWide} (a : Quiver.Total G) :
    (Coset.mk a : Coset H hH) = _root_.Quotient.mk (cosetSetoid H hH) a := rfl
theorem mk_surjective {H : Subgroupoid G} {hH : H.IsWide} :
    Function.Surjective (Coset.mk (H := H) (hH := hH)) := _root_.Quotient.mk_surjective
theorem mk_eq_iff {H : Subgroupoid G} {hH : H.IsWide} {a b : Quiver.Total G} :
    (Coset.mk a : Coset H hH) = Coset.mk b ↔
      ∃ (h : a.left ⟶ b.left), h ∈ H.arrows a.left b.left ∧
        ∃ hr : a.right = b.right, a.hom ≫ eqToHom hr = h ≫ b.hom := _root_.Quotient.eq

/-- The range (momentum) map on cosets, sending `⟦a⟧ ↦ a.right`. -/
def range {H : Subgroupoid G} {hH : H.IsWide} : Coset H hH → G :=
  _root_.Quotient.lift Quiver.Total.right fun _ _ ⟨_, _, hr, _⟩ ↦ hr
@[simp, grind =] theorem range_mk {H : Subgroupoid G} {hH : H.IsWide} (a : Quiver.Total G) :
    Coset.range (Coset.mk a : Coset H hH) = a.right := rfl
theorem range_surjective {H : Subgroupoid G} {hH : H.IsWide} :
    Function.Surjective (Coset.range (H := H) (hH := hH)) :=
  fun x ↦ ⟨Coset.mk ⟨x, x, 𝟙 x⟩, rfl⟩
end Coset

/-- The coset of a total arrow `b` as a subset of `Quiver.Total G`: all arrows `h ≫ b` with
`h ∈ H` (paper: `b H`). -/
def cosetSet (H : Subgroupoid G) (b : Quiver.Total G) : Set (Quiver.Total G) :=
  {a : Quiver.Total G |
    ∃ (h : a.left ⟶ b.left), h ∈ H.arrows a.left b.left ∧
      ∃ hr : a.right = b.right, a.hom ≫ eqToHom hr = h ≫ b.hom}
theorem cosetSet_def (H : Subgroupoid G) (b : Quiver.Total G) :
    cosetSet H b =
      {a : Quiver.Total G |
        ∃ (h : a.left ⟶ b.left), h ∈ H.arrows a.left b.left ∧
          ∃ hr : a.right = b.right, a.hom ≫ eqToHom hr = h ≫ b.hom} := rfl
@[simp, grind =] theorem mem_cosetSet_iff (H : Subgroupoid G) (a b : Quiver.Total G) :
    a ∈ cosetSet H b ↔
      ∃ (h : a.left ⟶ b.left), h ∈ H.arrows a.left b.left ∧
        ∃ hr : a.right = b.right, a.hom ≫ eqToHom hr = h ≫ b.hom := Iff.rfl
theorem mem_cosetSet_self {H : Subgroupoid G} (hH : H.IsWide) (a : Quiver.Total G) :
    a ∈ cosetSet H a := ⟨𝟙 a.left, hH.wide a.left, rfl, by simp⟩

/-- For a wide subgroupoid `H`, `a ∈ b H` if and only if `b ∈ a H`. -/
theorem mem_cosetSet_iff_mem_cosetSet {H : Subgroupoid G} (hH : H.IsWide) (a b : Quiver.Total G) :
    a ∈ cosetSet H b ↔ b ∈ cosetSet H a :=
  ⟨fun h ↦ (cosetSetoid H hH).symm h, fun h ↦ (cosetSetoid H hH).symm h⟩

/-- If `a ∈ b H`, then the cosets `a H` and `b H` coincide as sets. -/
theorem cosetSet_eq_of_mem {H : Subgroupoid G} (hH : H.IsWide) {a b : Quiver.Total G}
    (hab : a ∈ cosetSet H b) : cosetSet H a = cosetSet H b := by
  ext c
  exact ⟨fun hca ↦ (cosetSetoid H hH).trans hca hab,
    fun hcb ↦ (cosetSetoid H hH).trans hcb ((cosetSetoid H hH).symm hab)⟩

/-- Left multiplication of `G` on the cosets `Coset H hH` of a wide subgroupoid `H`, with momentum
`Coset.range` sending `⟦a⟧ ↦ a.right` and action `(g : x ⟶ y) • ⟦⟨z, x, f⟩⟧ = ⟦⟨z, y, f ≫ g⟩⟧`. -/
def cosetAction (H : Subgroupoid G) (hH : H.IsWide) :
    GroupoidAction G (Coset H hH) where
  momentum := Coset.range
  momentum_surjective := Coset.range_surjective
  smul {x y} g c hc :=
    _root_.Quotient.hrecOn
      (motive := fun c : _root_.Quotient (cosetSetoid H hH) ↦ Coset.range c = x → Coset H hH) c
      (fun a ha ↦ Coset.mk (⟨a.left, y, a.hom ≫ eqToHom ha ≫ g⟩ : Quiver.Total G))
      (fun a b hab ↦ Function.hfunext
        (by obtain ⟨_, _, hr, _⟩ := hab; exact congrArg (· = x) hr)
        (fun ha hb _ ↦ heq_of_eq <| by
          obtain ⟨h, hh, hr, heq⟩ := hab
          apply Coset.mk_eq_iff.mpr
          refine ⟨h, hh, rfl, ?_⟩
          simp only [eqToHom_refl, Category.comp_id]
          have ha' : a.right = x := ha
          have hb' : b.right = x := hb
          have hha : eqToHom ha' = eqToHom hr ≫ eqToHom hb' := by simp
          calc a.hom ≫ eqToHom ha' ≫ g
              = (a.hom ≫ eqToHom hr) ≫ eqToHom hb' ≫ g := by
                rw [hha, Category.assoc, Category.assoc]
            _ = (h ≫ b.hom) ≫ eqToHom hb' ≫ g := by rw [heq]
            _ = h ≫ b.hom ≫ eqToHom hb' ≫ g := Category.assoc _ _ _))
      hc
  momentum_smul {x y} g c hc := by
    refine _root_.Quotient.inductionOn c (fun a ha ↦ rfl) hc
  comp_smul {x y z} g₁ g₂ c hc := by
    refine _root_.Quotient.inductionOn c (fun a ha ↦ ?_) hc
    change Coset.mk ⟨a.left, z, a.hom ≫ eqToHom ha ≫ (g₁ ≫ g₂)⟩ =
      Coset.mk ⟨a.left, z, (a.hom ≫ eqToHom ha ≫ g₁) ≫ eqToHom rfl ≫ g₂⟩
    simp [Category.assoc]
  id_smul c := by
    refine _root_.Quotient.inductionOn c (fun a ↦ ?_)
    change Coset.mk ⟨a.left, a.right, a.hom ≫ eqToHom rfl ≫ 𝟙 a.right⟩ = Coset.mk a
    obtain ⟨u, v, f⟩ := a
    simp

@[simp, grind =] theorem cosetAction_momentum (H : Subgroupoid G) (hH : H.IsWide)
    (c : Coset H hH) : (cosetAction H hH).momentum c = Coset.range c := rfl

@[simp, grind =] theorem cosetAction_smul_mk (H : Subgroupoid G) (hH : H.IsWide) {z x y : G}
    (f : z ⟶ x) (g : x ⟶ y) :
    (cosetAction H hH).smul g (Coset.mk ⟨z, x, f⟩) rfl = Coset.mk ⟨z, y, f ≫ g⟩ := by
  change Coset.mk ⟨z, y, f ≫ eqToHom rfl ≫ g⟩ = Coset.mk ⟨z, y, f ≫ g⟩
  simp

/-- A subset `T ⊆ Quiver.Total G` is a left transversal for a subgroupoid `H` if it contains all
identity arrows and meets every `H`-coset in a unique element. -/
def IsLeftTransversal (H : Subgroupoid G) (T : Set (Quiver.Total G)) : Prop :=
  (∀ x : G, (⟨x, x, 𝟙 x⟩ : Quiver.Total G) ∈ T) ∧
    ∀ a : Quiver.Total G, ∃! t : Quiver.Total G, t ∈ T ∧ t ∈ cosetSet H a
theorem isLeftTransversal_def (H : Subgroupoid G) (T : Set (Quiver.Total G)) :
    IsLeftTransversal H T ↔
      (∀ x : G, (⟨x, x, 𝟙 x⟩ : Quiver.Total G) ∈ T) ∧
        ∀ a : Quiver.Total G, ∃! t : Quiver.Total G, t ∈ T ∧ t ∈ cosetSet H a := Iff.rfl

/-- Every wide subgroupoid `H` admits a left transversal containing all identity arrows. -/
theorem exists_isLeftTransversal (H : Subgroupoid G) (hH : H.IsWide) :
    ∃ T : Set (Quiver.Total G), IsLeftTransversal H T := by
  classical
  let rep : Coset H hH → Quiver.Total G := fun c ↦
    if Coset.mk ⟨Coset.range c, Coset.range c, 𝟙 (Coset.range c)⟩ = c then
      ⟨Coset.range c, Coset.range c, 𝟙 (Coset.range c)⟩
    else
      _root_.Quotient.out c
  have hrep_mk : ∀ c : Coset H hH, Coset.mk (rep c) = c := fun c ↦ by
    dsimp only [rep]; split_ifs with h
    · exact h
    · exact _root_.Quotient.out_eq c
  have hrep_id : ∀ x : G, rep (Coset.mk ⟨x, x, 𝟙 x⟩) = ⟨x, x, 𝟙 x⟩ := fun x ↦ by
    dsimp only [rep]; rw [Coset.range_mk]; simp
  refine ⟨Set.range rep, fun x ↦ ⟨Coset.mk ⟨x, x, 𝟙 x⟩, hrep_id x⟩, fun a ↦ ?_⟩
  refine ⟨rep (Coset.mk a), ⟨⟨Coset.mk a, rfl⟩, Coset.mk_eq_iff.mp (hrep_mk (Coset.mk a))⟩, ?_⟩
  rintro t ⟨⟨c, rfl⟩, ht⟩
  have hc : c = Coset.mk a := by rw [← hrep_mk c]; exact Coset.mk_eq_iff.mpr ht
  rw [hc]
end Cosets

/-! ## 5. Conjugation of Subgroupoids -/

section Conjugation
variable {G : Type u} [Groupoid.{v} G]

/-- A conjugation witnessing that subgroupoids `K` and `H` of `G` are conjugated: an equivalence
`functor : K.objs ⥤ H.objs` together with conjugating arrows `conjHom x : x.1 ⟶ (functor.obj x).1`
such that `(functor.map k).1 = Groupoid.inv (conjHom x) ≫ k.1 ≫ conjHom y`
(matching paper `g_{x₂} k g_{x₁}⁻¹` under functional-vs-diagrammatic order). -/
structure Conjugation (K H : Subgroupoid G) where
  /-- Underlying equivalence functor `K.objs ⥤ H.objs`. -/
  functor : K.objs ⥤ H.objs
  /-- `functor` is an equivalence of categories. -/
  isEquivalence : functor.IsEquivalence
  /-- Conjugating family of arrows in `G`. -/
  conjHom : ∀ x : K.objs, x.1 ⟶ (functor.obj x).1
  /-- Action of `functor` on arrows is given by conjugation via `conjHom`. -/
  map_eq : ∀ {x y : K.objs} (k : x ⟶ y),
    (functor.map k).1 = Groupoid.inv (conjHom x) ≫ k.1 ≫ conjHom y

namespace Conjugation
/-- The conjugation functor `K.objs ⥤ H.objs` associated to a `Conjugation K H`. -/
def conjMap {K H : Subgroupoid G} (c : Conjugation K H) : K.objs ⥤ H.objs := c.functor
theorem conjMap_def {K H : Subgroupoid G} (c : Conjugation K H) : c.conjMap = c.functor := rfl
@[simp, grind =] theorem conjMap_obj {K H : Subgroupoid G} (c : Conjugation K H) (x : K.objs) :
    c.conjMap.obj x = c.functor.obj x := rfl
@[simp, grind =] theorem conjMap_map {K H : Subgroupoid G} (c : Conjugation K H)
    {x y : K.objs} (k : x ⟶ y) :
    (c.conjMap.map k).1 = Groupoid.inv (c.conjHom x) ≫ k.1 ≫ c.conjHom y := c.map_eq k

/-- If the equivalence functor of a conjugation `K ⥤ H` is injective on objects, then the
conjugation map is injective on total arrows. -/
theorem totalMap_injective_of_obj_injective {K H : Subgroupoid G} (c : Conjugation K H)
    (hinj : Function.Injective c.functor.obj) : Function.Injective (totalMap c.conjMap) := by
  refine (totalMap_injective_iff_obj_injective_and_faithful c.conjMap).mpr ⟨hinj, ⟨?_⟩⟩
  intro x y k₁ k₂ h
  apply Subtype.ext
  have h1 : Groupoid.inv (c.conjHom x) ≫ k₁.1 ≫ c.conjHom y =
      Groupoid.inv (c.conjHom x) ≫ k₂.1 ≫ c.conjHom y := by
    rw [← c.conjMap_map k₁, ← c.conjMap_map k₂, h]
  have h2 := c.conjHom x ≫= h1 =≫ Groupoid.inv (c.conjHom y)
  simpa only [Groupoid.inv_eq_inv, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
    IsIso.hom_inv_id_assoc] using h2
end Conjugation

/-- General conjugation functor `K.objs ⥤ H.objs` built from an object map `F₀ : K.objs → H.objs`
and a family `g : ∀ x : K.objs, x.1 ⟶ (F₀ x).1` sending arrows of `K` into `H` by conjugation. -/
def conjFunctor {K H : Subgroupoid G} (F₀ : K.objs → H.objs)
    (g : ∀ x : K.objs, x.1 ⟶ (F₀ x).1)
    (hmem : ∀ {x y : K.objs} (k : x ⟶ y),
      Groupoid.inv (g x) ≫ k.1 ≫ g y ∈ H.arrows (F₀ x).1 (F₀ y).1) : K.objs ⥤ H.objs where
  obj := F₀
  map {x y} k := ⟨Groupoid.inv (g x) ≫ k.1 ≫ g y, hmem k⟩
  map_id x := Subtype.ext (by change Groupoid.inv (g x) ≫ 𝟙 x.1 ≫ g x = 𝟙 (F₀ x).1; simp)
  map_comp {x y z} k₁ k₂ := Subtype.ext (by
    change Groupoid.inv (g x) ≫ (k₁.1 ≫ k₂.1) ≫ g z =
      (Groupoid.inv (g x) ≫ k₁.1 ≫ g y) ≫ (Groupoid.inv (g y) ≫ k₂.1 ≫ g z)
    simp [Category.assoc])

@[simp, grind =] theorem conjFunctor_obj {K H : Subgroupoid G} (F₀ : K.objs → H.objs)
    (g : ∀ x : K.objs, x.1 ⟶ (F₀ x).1)
    (hmem : ∀ {x y : K.objs} (k : x ⟶ y),
      Groupoid.inv (g x) ≫ k.1 ≫ g y ∈ H.arrows (F₀ x).1 (F₀ y).1) (x : K.objs) :
    (conjFunctor F₀ g hmem).obj x = F₀ x := rfl

@[simp, grind =] theorem conjFunctor_map_val {K H : Subgroupoid G} (F₀ : K.objs → H.objs)
    (g : ∀ x : K.objs, x.1 ⟶ (F₀ x).1)
    (hmem : ∀ {x y : K.objs} (k : x ⟶ y),
      Groupoid.inv (g x) ≫ k.1 ≫ g y ∈ H.arrows (F₀ x).1 (F₀ y).1) {x y : K.objs} (k : x ⟶ y) :
    ((conjFunctor F₀ g hmem).map k).1 = Groupoid.inv (g x) ≫ k.1 ≫ g y := rfl

/-- Whenever the object map `F₀` is injective, `conjFunctor F₀ g hmem` is injective on total
arrows. -/
theorem conjFunctor_totalMap_injective {K H : Subgroupoid G} {F₀ : K.objs → H.objs}
    (hF₀ : Function.Injective F₀) (g : ∀ x : K.objs, x.1 ⟶ (F₀ x).1)
    (hmem : ∀ {x y : K.objs} (k : x ⟶ y),
      Groupoid.inv (g x) ≫ k.1 ≫ g y ∈ H.arrows (F₀ x).1 (F₀ y).1) :
    Function.Injective (totalMap (conjFunctor F₀ g hmem)) := by
  refine (totalMap_injective_iff_obj_injective_and_faithful _).mpr ⟨hF₀, ⟨?_⟩⟩
  intro x y k₁ k₂ h
  apply Subtype.ext
  have h1 : Groupoid.inv (g x) ≫ k₁.1 ≫ g y = Groupoid.inv (g x) ≫ k₂.1 ≫ g y :=
    congrArg Subtype.val h
  have h2 := g x ≫= h1 =≫ Groupoid.inv (g y)
  simpa only [Groupoid.inv_eq_inv, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
    IsIso.hom_inv_id_assoc] using h2
end Conjugation

end Papers.arxiv_2107_09576

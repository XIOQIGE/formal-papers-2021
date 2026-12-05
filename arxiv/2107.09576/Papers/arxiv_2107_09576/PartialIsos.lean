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

public import Papers.arxiv_2107_09576.GraphAction

/-!
# Saturation, Partial Isomorphisms, Graphs of Partial Isomorphisms, and Representations

This module formalizes Section 4 (partial-isomorphism foundations) of dal Verme and Weigel,
*Bass-Serre theory for groupoids*: equivalence-relation saturation, partial isomorphisms, graphs
and trees of partial isomorphisms, path partial isomorphisms and their induced equivalence relation
on the disjoint union of vertex sets, rooted and full trees of partial isomorphisms, the associated
Serre forest `$\mathcal{F}^{\mathrm{pi}}(\Gamma)$`, and representations on forests with
action-induced subgroupoids.

## Main declarations

* **Equivalence-relation saturation (`namespace Papers.arxiv_2107_09576`)**: `setoidEquivClass`,
  `isSaturated_iff_eq_biUnion_setoidEquivClass`, `setoidSaturation`, `subset_setoidSaturation`,
  `isSaturated_setoidSaturation`, `setoidSaturation_le_iff`, `isLeast_setoidSaturation`,
  `setoidSaturation_eq_self_iff`.
* **Partial isomorphisms**: `PartialIso`, `PartialIso.refl`, `PartialIso.symm`, `PartialIso.trans`,
  `PartialIso.ofEquiv`, `PartialIso.RestrLe`, `GraphOfPartialIsos`,
  `GraphOfPartialIsos.IsTreeOfPartialIsos`, `GraphOfPartialIsos.pathIso`,
  `GraphOfPartialIsos.TotalV`, `GraphOfPartialIsos.equivSetoid`, `GraphOfPartialIsos.IsRooted`,
  `GraphOfPartialIsos.rootRep`, `GraphOfPartialIsos.IsFull`, `GraphOfPartialIsos.forest`,
  `GraphOfPartialIsos.Representation`, `GraphOfPartialIsos.Representation.inducedVertexSubgroupoid`,
  `GraphOfPartialIsos.Representation.inducedEdgeSubgroupoid`.

## Source correspondence

* `bsgroupoids.tex`:
  - Section 4 (`\label{s:graphgpd}`, `\label{rem:pipaths}`, `\label{eq:relpi}`,
    `\label{rem:fpi}`, `\label{defi:reprpi}`, `\label{defi:chi}`, `\label{eq:chiv}`,
    `\label{eq:chie}`): all declarations in this module.

## Implementation notes

* In Remark `\label{rem:pipaths}`(a), `PartialIso.trans` and `GraphOfPartialIsos.pathIso` omit
  the nonemptiness assumption on intermediate intersections `$A_i = D_i \cap C_{i+1}$` so path
  composition is total on all paths.

## Formalization notes

None.
-/

@[expose] public section

universe u v w w' x x' y y' z z'

namespace Papers.arxiv_2107_09576

open scoped Papers.arxiv_2107_09576

open CategoryTheory TauCeti

/-- A subset `B ⊆ α` is saturated with respect to a setoid `r` if `r x y` and `x ∈ B` imply
`y ∈ B`. -/
def IsSaturated {α : Type*} (r : Setoid α) (B : Set α) : Prop :=
  ∀ ⦃x y : α⦄, r x y → x ∈ B → y ∈ B

/-- The union of a family of `r`-saturated subsets is `r`-saturated. -/
theorem isSaturated_iUnion {α : Type*} (r : Setoid α) {ι : Sort*} {f : ι → Set α}
    (hf : ∀ i, IsSaturated r (f i)) : IsSaturated r (⋃ i, f i) :=
  fun _ _ hxy hx ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp hx; Set.mem_iUnion.mpr ⟨i, hf i hxy hi⟩

/-- `Set.univ` is `r`-saturated for any setoid `r`. -/
private theorem isSaturated_univ {α : Type*} (r : Setoid α) : IsSaturated r Set.univ :=
  fun _ _ _ _ ↦ trivial

section Saturation
variable {α : Type u} (r : Setoid α)

/-- Symmetric argument-order form of `IsSaturated`: `x ∈ B` and `r x y` imply `y ∈ B`. -/
theorem isSaturated_iff_mem_imp {B : Set α} :
    IsSaturated r B ↔ ∀ ⦃x y : α⦄, x ∈ B → r x y → y ∈ B :=
  ⟨fun h _ _ hx hxy ↦ h hxy hx, fun h _ _ hxy hx ↦ h hx hxy⟩

/-- The `r`-equivalence class `{y : α | r x y}` of `x : α`. -/
def setoidEquivClass (x : α) : Set α := {y : α | r x y}
theorem setoidEquivClass_def (x : α) : setoidEquivClass r x = {y : α | r x y} := rfl
@[simp, grind =] theorem mem_setoidEquivClass_iff {x y : α} : y ∈ setoidEquivClass r x ↔ r x y :=
    Iff.rfl
/-- Every element belongs to its own equivalence class. -/
theorem mem_setoidEquivClass_self (x : α) : x ∈ setoidEquivClass r x := r.refl' x

/-- Every equivalence class is `r`-saturated. -/
theorem isSaturated_setoidEquivClass (x : α) : IsSaturated r (setoidEquivClass r x) :=
  fun _ _ hyz hxy ↦ r.trans' hxy hyz

/-- A subset `B ⊆ α` is `r`-saturated iff it equals the union of classes of its elements. -/
theorem isSaturated_iff_eq_biUnion_setoidEquivClass (B : Set α) :
    IsSaturated r B ↔ B = ⋃ x ∈ B, setoidEquivClass r x := by
  refine ⟨fun hB ↦ Set.ext fun y ↦ ?_, fun hEq _ _ hxy hx ↦ hEq ▸ Set.mem_iUnion₂.mpr ⟨_, hx, hxy⟩⟩
  simp only [Set.mem_iUnion, mem_setoidEquivClass_iff, exists_prop]
  exact ⟨fun hy ↦ ⟨y, hy, r.refl' y⟩, fun ⟨_, hx, hxy⟩ ↦ hB hxy hx⟩

/-- A subset `B ⊆ α` is `r`-saturated iff it is a union of a family of `r`-equivalence classes. -/
theorem isSaturated_iff_exists_biUnion_setoidEquivClass (B : Set α) :
    IsSaturated r B ↔ ∃ S : Set α, B = ⋃ x ∈ S, setoidEquivClass r x := by
  refine ⟨fun hB ↦ ⟨B, (isSaturated_iff_eq_biUnion_setoidEquivClass r B).mp hB⟩, ?_⟩
  rintro ⟨_, rfl⟩
  exact isSaturated_iUnion r fun x ↦ isSaturated_iUnion r fun _ ↦ isSaturated_setoidEquivClass r x

/-- The saturation `S(C)` of a subset `C ⊆ α` with respect to an equivalence relation `r`. -/
def setoidSaturation (C : Set α) : Set α := {y : α | ∃ x ∈ C, r x y}
theorem setoidSaturation_def (C : Set α) : setoidSaturation r C = {y : α | ∃ x ∈ C, r x y} := rfl
@[simp, grind =] theorem mem_setoidSaturation_iff {C : Set α} {y : α} :
    y ∈ setoidSaturation r C ↔ ∃ x ∈ C, r x y := Iff.rfl

/-- `setoidSaturation r C` is the union of the `r`-equivalence classes of elements of `C`. -/
theorem setoidSaturation_eq_biUnion_setoidEquivClass (C : Set α) :
    setoidSaturation r C = ⋃ x ∈ C, setoidEquivClass r x := by ext; simp

/-- Every subset is contained in its saturation. -/
theorem subset_setoidSaturation (C : Set α) : C ⊆ setoidSaturation r C := fun x hx ↦ ⟨x, hx,
    r.refl' x⟩

/-- The saturation of any subset is `r`-saturated. -/
theorem isSaturated_setoidSaturation (C : Set α) : IsSaturated r (setoidSaturation r C) :=
  fun _ _ hyz ⟨w, hw, hwy⟩ ↦ ⟨w, hw, r.trans' hwy hyz⟩

/-- Monotonicity of `Setoid.saturation`. -/
theorem setoidSaturation_mono {C D : Set α} (h : C ⊆ D) : setoidSaturation r C ⊆ setoidSaturation r
    D :=
  fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, h hx, hxy⟩

variable {r} in
/-- For an `r`-saturated subset `B`, `setoidSaturation r C ⊆ B` holds if and only if `C ⊆ B`. -/
theorem setoidSaturation_le_iff {C B : Set α} (hB : IsSaturated r B) : setoidSaturation r C ⊆ B ↔ C
    ⊆ B :=
  ⟨fun h ↦ (subset_setoidSaturation r C).trans h, fun h _ ⟨_, hx, hxy⟩ ↦ hB hxy (h hx)⟩

/-- `setoidSaturation r C` is the least `r`-saturated subset of `α` containing `C`. -/
theorem isLeast_setoidSaturation (C : Set α) :
    IsLeast {B : Set α | C ⊆ B ∧ IsSaturated r B} (setoidSaturation r C) :=
  ⟨⟨subset_setoidSaturation r C, isSaturated_setoidSaturation r C⟩,
    fun _ ⟨hCB, hB⟩ ↦ (setoidSaturation_le_iff hB).mpr hCB⟩

/-- A subset equals its `r`-saturation if and only if it is `r`-saturated. -/
@[simp] theorem setoidSaturation_eq_self_iff {B : Set α} : setoidSaturation r B = B ↔ IsSaturated r
    B :=
  ⟨fun h ↦ h ▸ isSaturated_setoidSaturation r B,
    fun hB ↦ Set.Subset.antisymm ((setoidSaturation_le_iff hB).mpr Set.Subset.rfl)
      (subset_setoidSaturation r B)⟩

@[simp] theorem setoidSaturation_setoidSaturation (C : Set α) :
    setoidSaturation r (setoidSaturation r C) = setoidSaturation r C :=
  (setoidSaturation_eq_self_iff r).mpr (isSaturated_setoidSaturation r C)
@[simp] theorem setoidSaturation_empty : setoidSaturation r ∅ = ∅ := by ext; simp
@[simp] theorem setoidSaturation_univ : setoidSaturation r Set.univ = Set.univ :=
  (setoidSaturation_eq_self_iff r).mpr (isSaturated_univ r)

theorem setoidSaturation_iUnion {ι : Sort*} (C : ι → Set α) :
    setoidSaturation r (⋃ i, C i) = ⋃ i, setoidSaturation r (C i) := by
  ext y; simp only [mem_setoidSaturation_iff, Set.mem_iUnion]
  exact ⟨fun ⟨x, ⟨i, hx⟩, hxy⟩ ↦ ⟨i, x, hx, hxy⟩, fun ⟨i, x, hx, hxy⟩ ↦ ⟨x, ⟨i, hx⟩, hxy⟩⟩

end Saturation
section SaturationBridges
variable {G : Type u} [Groupoid.{v} G] {X : Type w}

/-- The saturation of `C ⊆ X` under `A` coincides with `setoidSaturation A.orbitRel C`. -/
theorem GroupoidAction.saturation_eq_setoid_saturation (A : GroupoidAction G X) (C : Set X) :
    A.saturation C = setoidSaturation A.orbitRel C := rfl

/-- `A.isSaturated S` holds if and only if `S` is saturated with respect to `A.orbitRel`. -/
theorem GroupoidAction.isSaturated_iff_orbitRel_isSaturated (A : GroupoidAction G X)
    (S : Set X) : A.isSaturated S ↔ IsSaturated A.orbitRel S := by
  rw [A.isSaturated_def, A.saturation_eq_setoid_saturation, setoidSaturation_eq_self_iff]

/-- The dart saturation of `S ⊆ Γ.E` under `M` coincides with `setoidSaturation M.edgeOrbitRel S`.
-/
theorem GroupoidGraphAction.edgeSaturation_eq_setoid_saturation
    {Γ : TauCeti.SerreGraph.{w, x}} (M : GroupoidGraphAction G Γ) (S : Set Γ.E) :
    M.edgeSaturation S = setoidSaturation M.edgeOrbitRel S := rfl

end SaturationBridges

/-! ## 2. Partial Isomorphisms -/

/-- A partial isomorphism between types `X` and `Y`: subsets `dom : Set X` and `cod : Set Y`
equipped with an equivalence `toEquiv : dom ≃ cod`. -/
structure PartialIso (X : Type u) (Y : Type v) where
  /-- Domain subset of `X`. -/
  dom : Set X
  /-- Codomain (image) subset of `Y`. -/
  cod : Set Y
  /-- Underlying bijection between `dom` and `cod`. -/
  toEquiv : dom ≃ cod

namespace PartialIso

@[ext (iff := false)] theorem ext {X : Type u} {Y : Type v} {f g : PartialIso X Y}
    (hdom : f.dom = g.dom) (hcod : f.cod = g.cod)
    (heq : ∀ (x : X) (hx : x ∈ f.dom),
      (f.toEquiv ⟨x, hx⟩).1 = (g.toEquiv ⟨x, hdom ▸ hx⟩).1) : f = g := by
  obtain ⟨df, cf, ef⟩ := f; obtain ⟨dg, cg, eg⟩ := g
  dsimp only at hdom hcod heq; subst hdom hcod; congr; ext ⟨x, hx⟩; exact heq x hx

/-- View a global bijection `X ≃ Y` as a full partial isomorphism with domain and codomain `univ`.
-/
def ofEquiv {X : Type u} {Y : Type v} (e : X ≃ Y) : PartialIso X Y where
  dom := Set.univ; cod := Set.univ
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.1, trivial⟩, invFun := fun y ↦ ⟨e.symm y.1, trivial⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }

theorem ofEquiv_def {X : Type u} {Y : Type v} (e : X ≃ Y) :
    ofEquiv e =
      { dom := Set.univ, cod := Set.univ
        toEquiv :=
          { toFun := fun x ↦ ⟨e x.1, trivial⟩, invFun := fun y ↦ ⟨e.symm y.1, trivial⟩
            left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) } } := rfl
@[simp, grind =] theorem ofEquiv_dom {X : Type u} {Y : Type v} (e : X ≃ Y) :
    (ofEquiv e).dom = Set.univ := rfl
@[simp, grind =] theorem ofEquiv_cod {X : Type u} {Y : Type v} (e : X ≃ Y) :
    (ofEquiv e).cod = Set.univ := rfl
/-- Forward evaluation of `PartialIso.ofEquiv`. -/
@[grind =] theorem ofEquiv_toEquiv_apply_val {X : Type u} {Y : Type v} (e : X ≃ Y)
    (x : (ofEquiv e).dom) : ((ofEquiv e).toEquiv x).1 = e x.1 := rfl
/-- Inverse evaluation of `PartialIso.ofEquiv`. -/
@[grind =] theorem ofEquiv_toEquiv_symm_apply_val {X : Type u} {Y : Type v} (e : X ≃ Y)
    (y : (ofEquiv e).cod) : ((ofEquiv e).toEquiv.symm y).1 = e.symm y.1 := rfl

/-- Identity partial isomorphism on `X`, with domain and codomain `Set.univ`. -/
def refl (X : Type u) : PartialIso X X := ofEquiv (Equiv.refl X)
theorem refl_def (X : Type u) : refl X = ofEquiv (Equiv.refl X) := rfl
@[simp, grind =] theorem refl_dom (X : Type u) : (refl X).dom = Set.univ := rfl
@[simp, grind =] theorem refl_cod (X : Type u) : (refl X).cod = Set.univ := rfl
/-- Forward evaluation of `PartialIso.refl`. -/
@[grind =] theorem refl_toEquiv_apply_val {X : Type u} (x : (refl X).dom) :
    ((refl X).toEquiv x).1 = x.1 := rfl
/-- Inverse evaluation of `PartialIso.refl`. -/
@[grind =] theorem refl_toEquiv_symm_apply_val {X : Type u} (y : (refl X).cod) :
    ((refl X).toEquiv.symm y).1 = y.1 := rfl
@[simp] theorem ofEquiv_refl (X : Type u) : ofEquiv (Equiv.refl X) = refl X := rfl

/-- Inverse of a partial isomorphism, swapping `dom` and `cod`. -/
def symm {X : Type u} {Y : Type v} (f : PartialIso X Y) : PartialIso Y X :=
  ⟨f.cod, f.dom, f.toEquiv.symm⟩
theorem symm_def {X : Type u} {Y : Type v} (f : PartialIso X Y) :
    f.symm = ⟨f.cod, f.dom, f.toEquiv.symm⟩ := rfl
@[simp, grind =] theorem symm_dom {X : Type u} {Y : Type v} (f : PartialIso X Y) :
    f.symm.dom = f.cod := rfl
@[simp, grind =] theorem symm_cod {X : Type u} {Y : Type v} (f : PartialIso X Y) :
    f.symm.cod = f.dom := rfl
@[simp, grind =] theorem symm_toEquiv {X : Type u} {Y : Type v} (f : PartialIso X Y) :
    f.symm.toEquiv = f.toEquiv.symm := rfl
@[simp] theorem symm_symm {X : Type u} {Y : Type v} (f : PartialIso X Y) : f.symm.symm = f := rfl
@[simp] theorem refl_symm (X : Type u) : (refl X).symm = refl X := rfl
@[simp] theorem ofEquiv_symm {X : Type u} {Y : Type v} (e : X ≃ Y) :
    (ofEquiv e).symm = ofEquiv e.symm := rfl

/-- Composition of partial isomorphisms `f : PartialIso X Y` and `g : PartialIso Y Z` in
diagrammatic order (`f` followed by `g`), defined on `{x ∈ f.dom | f(x) ∈ g.dom}`. -/
def trans {X : Type u} {Y : Type v} {Z : Type w}
    (f : PartialIso X Y) (g : PartialIso Y Z) : PartialIso X Z where
  dom := {x : X | ∃ hx : x ∈ f.dom, (f.toEquiv ⟨x, hx⟩).1 ∈ g.dom}
  cod := {z : Z | ∃ hz : z ∈ g.cod, (g.toEquiv.symm ⟨z, hz⟩).1 ∈ f.cod}
  toEquiv :=
    { toFun := fun u ↦
        have hx : u.1 ∈ f.dom := u.2.elim fun hx _ ↦ hx
        have hxg : (f.toEquiv ⟨u.1, hx⟩).1 ∈ g.dom := u.2.elim fun _ hxg ↦ hxg
        let y := f.toEquiv ⟨u.1, hx⟩; let z := g.toEquiv ⟨y.1, hxg⟩
        ⟨z.1, z.2, by
          have hz : (⟨z.1, z.2⟩ : g.cod) = z := rfl
          rw [hz, g.toEquiv.symm_apply_apply]; exact y.2⟩
      invFun := fun v ↦
        have hz : v.1 ∈ g.cod := v.2.elim fun hz _ ↦ hz
        have hzf : (g.toEquiv.symm ⟨v.1, hz⟩).1 ∈ f.cod := v.2.elim fun _ hzf ↦ hzf
        let y := g.toEquiv.symm ⟨v.1, hz⟩; let x := f.toEquiv.symm ⟨y.1, hzf⟩
        ⟨x.1, x.2, by
          have hx : (⟨x.1, x.2⟩ : f.dom) = x := rfl
          rw [hx, f.toEquiv.apply_symm_apply]; exact y.2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext <| by simp only [Equiv.symm_apply_apply, Subtype.eta]
      right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext <| by
        simp only [Equiv.apply_symm_apply, Subtype.eta] }

theorem trans_dom {X : Type u} {Y : Type v} {Z : Type w}
    (f : PartialIso X Y) (g : PartialIso Y Z) :
    (f.trans g).dom = {x : X | ∃ hx : x ∈ f.dom, (f.toEquiv ⟨x, hx⟩).1 ∈ g.dom} := rfl
theorem trans_cod {X : Type u} {Y : Type v} {Z : Type w}
    (f : PartialIso X Y) (g : PartialIso Y Z) :
    (f.trans g).cod = {z : Z | ∃ hz : z ∈ g.cod, (g.toEquiv.symm ⟨z, hz⟩).1 ∈ f.cod} := rfl
@[simp, grind =] theorem mem_trans_dom_iff {X : Type u} {Y : Type v} {Z : Type w}
    {f : PartialIso X Y} {g : PartialIso Y Z} {x : X} :
    x ∈ (f.trans g).dom ↔ ∃ hx : x ∈ f.dom, (f.toEquiv ⟨x, hx⟩).1 ∈ g.dom := Iff.rfl
@[simp, grind =] theorem mem_trans_cod_iff {X : Type u} {Y : Type v} {Z : Type w}
    {f : PartialIso X Y} {g : PartialIso Y Z} {z : Z} :
    z ∈ (f.trans g).cod ↔ ∃ hz : z ∈ g.cod, (g.toEquiv.symm ⟨z, hz⟩).1 ∈ f.cod := Iff.rfl
@[simp, grind =] theorem trans_toEquiv_apply_val {X : Type u} {Y : Type v} {Z : Type w}
    (f : PartialIso X Y) (g : PartialIso Y Z) (u : (f.trans g).dom) :
    ((f.trans g).toEquiv u).1 =
      (g.toEquiv ⟨(f.toEquiv ⟨u.1, u.2.elim fun hx _ ↦ hx⟩).1,
        u.2.elim fun _ hxg ↦ hxg⟩).1 := rfl
@[simp, grind =] theorem trans_toEquiv_symm_apply_val {X : Type u} {Y : Type v} {Z : Type w}
    (f : PartialIso X Y) (g : PartialIso Y Z) (v : (f.trans g).cod) :
    ((f.trans g).toEquiv.symm v).1 =
      (f.toEquiv.symm ⟨(g.toEquiv.symm ⟨v.1, v.2.elim fun hz _ ↦ hz⟩).1,
        v.2.elim fun _ hzf ↦ hzf⟩).1 := rfl
@[simp] theorem trans_symm {X : Type u} {Y : Type v} {Z : Type w}
    (f : PartialIso X Y) (g : PartialIso Y Z) : (f.trans g).symm = g.symm.trans f.symm := rfl

@[simp] theorem refl_trans {X : Type u} {Y : Type v} (f : PartialIso X Y) :
    (refl X).trans f = f := by
  refine ext ?_ ?_ fun _ _ ↦ rfl
  · ext x; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨trivial, h⟩⟩
  · ext y; exact ⟨fun ⟨hy, _⟩ ↦ hy, fun hy ↦ ⟨hy, trivial⟩⟩

@[simp] theorem trans_refl {X : Type u} {Y : Type v} (f : PartialIso X Y) :
    f.trans (refl Y) = f := by
  refine ext ?_ ?_ fun _ _ ↦ rfl
  · ext x; exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, trivial⟩⟩
  · ext y; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨trivial, h⟩⟩

theorem trans_assoc {W : Type u} {X : Type v} {Y : Type w} {Z : Type x}
    (f : PartialIso W X) (g : PartialIso X Y) (h : PartialIso Y Z) :
    (f.trans g).trans h = f.trans (g.trans h) := by
  refine ext ?_ ?_ fun _ _ ↦ rfl
  · ext; exact ⟨fun ⟨⟨hw, hwg⟩, hwh⟩ ↦ ⟨hw, hwg, hwh⟩, fun ⟨hw, hwg, hwh⟩ ↦ ⟨⟨hw, hwg⟩, hwh⟩⟩
  · ext; exact ⟨fun ⟨hz, hzg, hzf⟩ ↦ ⟨⟨hz, hzg⟩, hzf⟩, fun ⟨⟨hz, hzg⟩, hzf⟩ ↦ ⟨hz, hzg, hzf⟩⟩

@[simp] theorem ofEquiv_trans {X : Type u} {Y : Type v} {Z : Type w}
    (e₁ : X ≃ Y) (e₂ : Y ≃ Z) : (ofEquiv e₁).trans (ofEquiv e₂) = ofEquiv (e₁.trans e₂) := by
  refine ext ?_ ?_ fun _ _ ↦ rfl <;> ext <;> simp

@[simp] theorem trans_symm_self_dom {X : Type u} {Y : Type v} (f : PartialIso X Y) :
    (f.trans f.symm).dom = f.dom :=
  Set.ext fun x ↦ ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, (f.toEquiv ⟨x, hx⟩).2⟩⟩

@[simp] theorem trans_symm_self_cod {X : Type u} {Y : Type v} (f : PartialIso X Y) :
    (f.trans f.symm).cod = f.dom :=
  Set.ext fun x ↦ ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, (f.toEquiv ⟨x, hx⟩).2⟩⟩

theorem mem_trans_symm_dom_of_mem_dom {X : Type u} {Y : Type v} {f : PartialIso X Y} {x : X}
    (hx : x ∈ f.dom) : x ∈ (f.trans f.symm).dom := ⟨hx, (f.toEquiv ⟨x, hx⟩).2⟩

/-- Composing `f` with `f.symm` fixes every element of `f.dom`. -/
@[grind =] theorem trans_symm_apply_of_mem_dom {X : Type u} {Y : Type v}
    (f : PartialIso X Y) {x : X} (hx : x ∈ f.dom) :
    ((f.trans f.symm).toEquiv ⟨x, f.mem_trans_symm_dom_of_mem_dom hx⟩).1 = x :=
  congrArg Subtype.val (f.toEquiv.symm_apply_apply ⟨x, hx⟩)

/-- Restriction order on `PartialIso X Y`: `f.RestrLe g` means `f.dom ⊆ g.dom` and `g` agrees with
`f` on `f.dom`. -/
def RestrLe {X : Type u} {Y : Type v} (f g : PartialIso X Y) : Prop :=
  ∃ h : f.dom ⊆ g.dom, ∀ (x : X) (hx : x ∈ f.dom),
    (g.toEquiv ⟨x, h hx⟩).1 = (f.toEquiv ⟨x, hx⟩).1

theorem RestrLe.refl {X : Type u} {Y : Type v} (f : PartialIso X Y) : f.RestrLe f :=
  ⟨Set.Subset.rfl, fun _ _ ↦ rfl⟩

theorem RestrLe.trans {X : Type u} {Y : Type v} {f g h : PartialIso X Y}
    (hfg : f.RestrLe g) (hgh : g.RestrLe h) : f.RestrLe h :=
  ⟨hfg.1.trans hgh.1, fun x hx ↦ (hgh.2 x (hfg.1 hx)).trans (hfg.2 x hx)⟩

theorem RestrLe.cod_subset {X : Type u} {Y : Type v} {f g : PartialIso X Y}
    (hfg : f.RestrLe g) : f.cod ⊆ g.cod := fun y hy ↦ by
  let x := f.toEquiv.symm ⟨y, hy⟩
  have heq : (g.toEquiv ⟨x.1, hfg.1 x.2⟩).1 = y :=
    (hfg.2 x.1 x.2).trans (congrArg Subtype.val (f.toEquiv.apply_symm_apply ⟨y, hy⟩))
  exact heq ▸ (g.toEquiv ⟨x.1, hfg.1 x.2⟩).2

theorem RestrLe.symm {X : Type u} {Y : Type v} {f g : PartialIso X Y}
    (hfg : f.RestrLe g) : f.symm.RestrLe g.symm :=
  ⟨hfg.cod_subset, fun y hy ↦ by
    let x := f.toEquiv.symm ⟨y, hy⟩
    have hg_apply : g.toEquiv ⟨x.1, hfg.1 x.2⟩ = ⟨y, hfg.cod_subset hy⟩ :=
      Subtype.ext <| (hfg.2 x.1 x.2).trans <|
        congrArg Subtype.val (f.toEquiv.apply_symm_apply ⟨y, hy⟩)
    exact congrArg Subtype.val (g.toEquiv.symm_apply_eq.mpr hg_apply.symm)⟩

theorem RestrLe.comp {X : Type u} {Y : Type v} {Z : Type w}
    {f₁ f₂ : PartialIso X Y} {g₁ g₂ : PartialIso Y Z}
    (hf : f₁.RestrLe f₂) (hg : g₁.RestrLe g₂) : (f₁.trans g₁).RestrLe (f₂.trans g₂) := by
  have hdom : (f₁.trans g₁).dom ⊆ (f₂.trans g₂).dom := fun x ⟨hx, hxg⟩ ↦
    ⟨hf.1 hx, (hf.2 x hx).symm ▸ hg.1 hxg⟩
  refine ⟨hdom, fun x ⟨hx, hxg⟩ ↦ ?_⟩
  simp only [trans_toEquiv_apply_val]
  have h1 : (⟨(f₂.toEquiv ⟨x, hf.1 hx⟩).1, (hdom ⟨hx, hxg⟩).elim fun _ h ↦ h⟩ : g₂.dom) =
      ⟨(f₁.toEquiv ⟨x, hx⟩).1, hg.1 hxg⟩ := Subtype.ext (hf.2 x hx)
  rw [h1]; exact hg.2 _ hxg

theorem restrLe_trans_symm_refl {X : Type u} {Y : Type v} (f : PartialIso X Y) :
    (f.trans f.symm).RestrLe (PartialIso.refl X) :=
  ⟨Set.subset_univ _, fun _ ⟨hx, _⟩ ↦ (f.trans_symm_apply_of_mem_dom hx).symm⟩

theorem toEquiv_congr {X : Type u} {Y : Type v} {f g : PartialIso X Y} (h : f = g)
    {x : X} (hx : x ∈ f.dom) : (f.toEquiv ⟨x, hx⟩).1 = (g.toEquiv ⟨x, h ▸ hx⟩).1 := by
  subst h; rfl

theorem trans_apply_of_eq {X : Type u} {Y : Type v} {Z : Type w}
    (f : PartialIso X Y) (g : PartialIso Y Z) {x : X} {y : Y}
    (hx : x ∈ f.dom) (hfx : (f.toEquiv ⟨x, hx⟩).1 = y) (hy : y ∈ g.dom) :
    ∃ h : x ∈ (f.trans g).dom, ((f.trans g).toEquiv ⟨x, h⟩).1 = (g.toEquiv ⟨y, hy⟩).1 := by
  have hdom : x ∈ (f.trans g).dom := ⟨hx, hfx.symm ▸ hy⟩
  refine ⟨hdom, ?_⟩; simp only [trans_toEquiv_apply_val]
  have hsub : (⟨(f.toEquiv ⟨x, hx⟩).1, hdom.elim fun _ h ↦ h⟩ : g.dom) = ⟨y, hy⟩ := Subtype.ext hfx
  rw [hsub]

end PartialIso

/-! ## 3. Graphs and Trees of Partial Isomorphisms -/

/-- A graph of partial isomorphisms `Γ^{pi}` over a Serre graph `Γ`: a family of vertex sets
`vertexSet v` (`v : Γ.V`) and partial isomorphisms `edgeIso e` (`e : Γ.E`) from
`vertexSet (Γ.src e)` to `vertexSet (Γ.tgt e)` satisfying `edgeIso (Γ.rev e) = (edgeIso e)⁻¹`. -/
structure GraphOfPartialIsos (Γ : TauCeti.SerreGraph.{u, v}) where
  /-- The set (type) `Γ_v` attached to each vertex `v : Γ.V`. -/
  vertexSet : Γ.V → Type w
  /-- The partial isomorphism `φ_e^0` attached to each dart `e : Γ.E`. -/
  edgeIso : ∀ e : Γ.E, PartialIso (vertexSet (Γ.src e)) (vertexSet (Γ.tgt e))
  /-- Domain of the reversed dart equals the codomain of the dart (`src (rev e) = tgt e` by def). -/
  dom_rev : ∀ e : Γ.E, (edgeIso (Γ.rev e)).dom = (edgeIso e).cod
  /-- Reversal compatibility `φ_{rev e}^0 (φ_e^0 x) = x` along `Γ.tgt_rev e`. -/
  apply_rev : ∀ (e : Γ.E) (x : (edgeIso e).dom),
    ((edgeIso (Γ.rev e)).toEquiv
      ⟨((edgeIso e).toEquiv x).1, (dom_rev e).symm ▸ ((edgeIso e).toEquiv x).2⟩).1 =
      Equiv.cast (congrArg vertexSet (Γ.tgt_rev e).symm) x.1

namespace GraphOfPartialIsos
section Basic
variable {Γ : TauCeti.SerreGraph.{u, v}} (P : GraphOfPartialIsos.{u, v, w} Γ)

/-- A graph of partial isomorphisms over `Γ` is a tree of partial isomorphisms when `Γ` is a tree.
-/
abbrev IsTreeOfPartialIsos (_ : GraphOfPartialIsos.{u, v, w} Γ) : Prop := Γ.IsTree
theorem isTreeOfPartialIsos_def : P.IsTreeOfPartialIsos ↔ Γ.IsTree := Iff.rfl

/-- Associated edge set `Γ_e` for a dart `e : Γ.E`, modeled as `(P.edgeIso e).dom`. -/
def edgeSet (e : Γ.E) : Type w := (P.edgeIso e).dom

/-- Associated origin injection `α_{rev e} : Γ_e → Γ_{src e}` with image `(P.edgeIso e).dom`. -/
def edgeSrcInj (e : Γ.E) (z : P.edgeSet e) : P.vertexSet (Γ.src e) := z.1

/-- Associated terminus injection `α_e : Γ_e → Γ_{tgt e}` with image `(P.edgeIso e).cod`. -/
def edgeTgtInj (e : Γ.E) (z : P.edgeSet e) : P.vertexSet (Γ.tgt e) := ((P.edgeIso e).toEquiv z).1

@[simp, grind =] theorem edgeSrcInj_apply (e : Γ.E) (z : P.edgeSet e) :
    P.edgeSrcInj e z = z.1 := rfl
@[simp, grind =] theorem edgeTgtInj_apply (e : Γ.E) (z : P.edgeSet e) :
    P.edgeTgtInj e z = ((P.edgeIso e).toEquiv z).1 := rfl
theorem edgeSrcInj_injective (e : Γ.E) : Function.Injective (P.edgeSrcInj e) :=
  Subtype.val_injective
theorem edgeTgtInj_injective (e : Γ.E) : Function.Injective (P.edgeTgtInj e) := fun _ _ h ↦
  (P.edgeIso e).toEquiv.injective (Subtype.ext h)
@[simp] theorem range_edgeSrcInj (e : Γ.E) : Set.range (P.edgeSrcInj e) = (P.edgeIso e).dom :=
  Subtype.range_coe

@[simp] theorem range_edgeTgtInj (e : Γ.E) : Set.range (P.edgeTgtInj e) = (P.edgeIso e).cod := by
  ext y; refine ⟨?_, fun hy ↦ ⟨(P.edgeIso e).toEquiv.symm ⟨y, hy⟩,
    congrArg Subtype.val ((P.edgeIso e).toEquiv.apply_symm_apply ⟨y, hy⟩)⟩⟩
  rintro ⟨z, rfl⟩; exact ((P.edgeIso e).toEquiv z).2

/-- Canonical bijection `Γ_e ≃ Γ_{rev e}` between the edge sets of mutually reverse darts. -/
def edgeSetRevEquiv (e : Γ.E) : P.edgeSet e ≃ P.edgeSet (Γ.rev e) :=
  (P.edgeIso e).toEquiv.trans
    { toFun := fun y ↦ ⟨y.1, (P.dom_rev e).symm ▸ y.2⟩, invFun := fun y ↦ ⟨y.1, P.dom_rev e ▸ y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Partial isomorphism `P.vertexSet a → P.vertexSet b` carried by `e : Quiver.Hom a b` in `Γ`. -/
def dartIso {a b : Γ.V} (e : Quiver.Hom a b) : PartialIso (P.vertexSet a) (P.vertexSet b) :=
  (PartialIso.ofEquiv (Equiv.cast (congrArg P.vertexSet e.2.1.symm))).trans
    ((P.edgeIso e.1).trans (PartialIso.ofEquiv (Equiv.cast (congrArg P.vertexSet e.2.2))))

theorem dartIso_def {a b : Γ.V} (e : Quiver.Hom a b) :
    P.dartIso e =
      (PartialIso.ofEquiv (Equiv.cast (congrArg P.vertexSet e.2.1.symm))).trans
        ((P.edgeIso e.1).trans (PartialIso.ofEquiv (Equiv.cast (congrArg P.vertexSet e.2.2)))) :=
  rfl

@[simp] theorem dartIso_mk_rfl (d : Γ.E) :
    P.dartIso (⟨d, rfl, rfl⟩ : Quiver.Hom (Γ.src d) (Γ.tgt d)) = P.edgeIso d := by simp [dartIso]

@[simp] theorem dartIso_dart (d : Γ.E) : P.dartIso (Γ.dart d) = P.edgeIso d := by
  have hd : Γ.dart d = ⟨d, rfl, rfl⟩ := Subtype.ext (Γ.dart_val d)
  rw [hd, dartIso_mk_rfl]

private lemma cast_vertexSet_cancel {u v : Γ.V} (h : u = v) (x : P.vertexSet u) :
    Equiv.cast (congrArg P.vertexSet h.symm) (Equiv.cast (congrArg P.vertexSet h) x) = x := by
  subst h; rfl

/-- Reversing a quiver arrow inverts its partial isomorphism (`φ_{rev e}^0 = (φ_e^0)⁻¹`). -/
@[simp] theorem dartIso_reverse {a b : Γ.V} (e : Quiver.Hom a b) :
    P.dartIso (Quiver.reverse e) = (P.dartIso e).symm := by
  obtain ⟨d, rfl, rfl⟩ := e; rw [dartIso_mk_rfl]
  let revD : Quiver.Hom (Γ.tgt d) (Γ.src d) := ⟨Γ.rev d, rfl, Γ.tgt_rev d⟩
  have hrev_eq : Quiver.reverse (⟨d, rfl, rfl⟩ : Quiver.Hom (Γ.src d) (Γ.tgt d)) = revD :=
    Subtype.ext (Γ.reverse_val _)
  have hdart_rev : P.dartIso revD = (P.edgeIso (Γ.rev d)).trans
      (PartialIso.ofEquiv (Equiv.cast (congrArg P.vertexSet (Γ.tgt_rev d)))) :=
    PartialIso.refl_trans _
  rw [hrev_eq, hdart_rev]
  let cEq := Equiv.cast (congrArg P.vertexSet (Γ.tgt_rev d))
  have hrev_dom :
      ((P.edgeIso (Γ.rev d)).trans (PartialIso.ofEquiv cEq)).dom = (P.edgeIso d).cod := by
    ext y; simp [P.dom_rev d]
  have hcod_aux : ∀ (y : P.vertexSet (Γ.tgt d)) (hy : y ∈ (P.edgeIso (Γ.rev d)).dom),
      cEq (((P.edgeIso (Γ.rev d)).toEquiv ⟨y, hy⟩).1) ∈ (P.edgeIso d).dom := fun y hy ↦ by
    have hy_cod : y ∈ (P.edgeIso d).cod := P.dom_rev d ▸ hy
    let x := (P.edgeIso d).toEquiv.symm ⟨y, hy_cod⟩
    have hx_app : ((P.edgeIso d).toEquiv x).1 = y :=
      congrArg Subtype.val ((P.edgeIso d).toEquiv.apply_symm_apply ⟨y, hy_cod⟩)
    have h1 := P.apply_rev d x
    have hsub : (⟨((P.edgeIso d).toEquiv x).1, (P.dom_rev d).symm ▸ ((P.edgeIso d).toEquiv x).2⟩ :
        (P.edgeIso (Γ.rev d)).dom) = ⟨y, hy⟩ := Subtype.ext hx_app
    rw [hsub] at h1; dsimp only [cEq]
    rw [h1, P.cast_vertexSet_cancel (Γ.tgt_rev d).symm]; exact x.2
  refine PartialIso.ext hrev_dom ?_ fun y hy ↦ ?_
  · ext x; simp only [PartialIso.mem_trans_cod_iff, PartialIso.ofEquiv_cod, Set.mem_univ,
      PartialIso.symm_cod, exists_true_left]
    refine ⟨fun hxc ↦ ?_, fun hx ↦ ?_⟩
    · let w := (P.edgeIso (Γ.rev d)).toEquiv.symm ⟨cEq.symm x, hxc⟩
      have hw : ((P.edgeIso (Γ.rev d)).toEquiv w).1 = cEq.symm x :=
        congrArg Subtype.val ((P.edgeIso (Γ.rev d)).toEquiv.apply_symm_apply _)
      have hmem := hcod_aux w.1 w.2; rwa [hw, cEq.apply_symm_apply] at hmem
    · have h1 := P.apply_rev d ⟨x, hx⟩
      change cEq.symm x ∈ (P.edgeIso (Γ.rev d)).cod
      have hc : cEq.symm x = Equiv.cast (congrArg P.vertexSet (Γ.tgt_rev d).symm) x := rfl
      rw [hc, ← h1]; exact ((P.edgeIso (Γ.rev d)).toEquiv _).2
  · have hy_cod : y ∈ (P.edgeIso d).cod := hrev_dom ▸ hy
    let x := (P.edgeIso d).toEquiv.symm ⟨y, hy_cod⟩
    have hx_app : ((P.edgeIso d).toEquiv x).1 = y :=
      congrArg Subtype.val ((P.edgeIso d).toEquiv.apply_symm_apply ⟨y, hy_cod⟩)
    have h1 := P.apply_rev d x
    have hsub : (⟨((P.edgeIso d).toEquiv x).1, (P.dom_rev d).symm ▸ ((P.edgeIso d).toEquiv x).2⟩ :
        (P.edgeIso (Γ.rev d)).dom) = ⟨y, P.dom_rev d ▸ hy_cod⟩ := Subtype.ext hx_app
    rw [hsub] at h1
    simp only [PartialIso.trans_toEquiv_apply_val, PartialIso.ofEquiv_toEquiv_apply_val,
      PartialIso.symm_toEquiv]
    have hsub2 : (⟨y, hy.elim fun h _ ↦ h⟩ : (P.edgeIso (Γ.rev d)).dom) =
        ⟨y, P.dom_rev d ▸ hy_cod⟩ := rfl
    rw [hsub2]; exact (congrArg cEq h1).trans (P.cast_vertexSet_cancel (Γ.tgt_rev d).symm x.1)

/-- The partial isomorphism `Φ_p` between `P.vertexSet a` and `P.vertexSet b` induced by a quiver
path `p : Γ.Path a b` (in diagrammatic order, matching `p ∈ P_{b, a}` from `a` to `b`). -/
def pathIso {a : Γ.V} : ∀ {b : Γ.V}, Γ.Path a b → PartialIso (P.vertexSet a) (P.vertexSet b)
  | _, .nil => PartialIso.refl (P.vertexSet a)
  | _, .cons p e => (pathIso p).trans (P.dartIso e)

@[simp, grind =] theorem pathIso_nil (a : Γ.V) :
    P.pathIso (Quiver.Path.nil : Γ.Path a a) = PartialIso.refl (P.vertexSet a) := rfl
@[simp, grind =] theorem pathIso_cons {a b c : Γ.V} (p : Γ.Path a b) (e : Quiver.Hom b c) :
    P.pathIso (p.cons e) = (P.pathIso p).trans (P.dartIso e) := rfl
@[simp] theorem pathIso_toPath {a b : Γ.V} (e : Quiver.Hom a b) :
    P.pathIso e.toPath = P.dartIso e := by simp [Quiver.Hom.toPath]
/-- Evaluating `pathIso` on `(Γ.dart d).toPath` recovers `P.edgeIso d`. -/
theorem pathIso_dart_toPath (d : Γ.E) : P.pathIso (Γ.dart d).toPath = P.edgeIso d := by simp

@[simp] theorem pathIso_comp {a b c : Γ.V} (p : Γ.Path a b) (q : Γ.Path b c) :
    P.pathIso (p.comp q) = (P.pathIso p).trans (P.pathIso q) := by
  induction q with
  | nil => simp
  | cons q e ih =>
    rw [Quiver.Path.comp_cons, pathIso_cons, pathIso_cons, ih, PartialIso.trans_assoc]

@[simp] theorem pathIso_reverse {a b : Γ.V} (p : Γ.Path a b) :
    P.pathIso p.reverse = (P.pathIso p).symm := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Quiver.Path.reverse, pathIso_comp, pathIso_toPath, dartIso_reverse, ih,
      pathIso_cons, PartialIso.trans_symm]

@[simp] theorem pathIso_cast {a b a' b' : Γ.V} (ha : a = a') (hb : b = b') (p : Γ.Path a b) :
    P.pathIso (p.cast ha hb) =
      (PartialIso.ofEquiv (Equiv.cast (congrArg P.vertexSet ha.symm))).trans
        ((P.pathIso p).trans (PartialIso.ofEquiv (Equiv.cast (congrArg P.vertexSet hb)))) := by
  subst ha hb; simp

/-- Backtrack reduction `TauCeti.SerreGraph.Path.reduce Γ p` only enlarges `(P.pathIso p).dom` and
agrees with `P.pathIso p` on `(P.pathIso p).dom`. -/
theorem pathIso_restrLe_reduce {a b : Γ.V} (p : Γ.Path a b) :
    (P.pathIso p).RestrLe (P.pathIso (TauCeti.SerreGraph.Path.reduce Γ p)) := by
  induction p with
  | nil => rw [TauCeti.SerreGraph.Path.reduce_nil]; exact PartialIso.RestrLe.refl _
  | @cons c d p e ih =>
    by_cases hred : TauCeti.SerreGraph.Path.IsReduced Γ
        ((TauCeti.SerreGraph.Path.reduce Γ p).cons e)
    · rw [TauCeti.SerreGraph.Path.reduce_cons_of_isReduced Γ p e hred, pathIso_cons, pathIso_cons]
      exact ih.comp (PartialIso.RestrLe.refl _)
    · generalize hq : TauCeti.SerreGraph.Path.reduce Γ p = q at hred ih
      cases q with
      | nil => exact absurd (TauCeti.SerreGraph.Path.isReduced_toPath Γ e) hred
      | @cons b' _ q f =>
        have hfe : e.1 = Γ.rev f.1 := by_contra fun hne ↦
          hred ((TauCeti.SerreGraph.Path.isReduced_cons_cons Γ q f e).mpr
            ⟨hq ▸ TauCeti.SerreGraph.Path.isReduced_reduce Γ p, hne⟩)
        have hd : d = b' := e.2.2.symm.trans ((congrArg Γ.tgt hfe).trans
          (by simpa only [Γ.tgt_rev] using f.2.1))
        subst hd
        have hef : e = Quiver.reverse f := Subtype.ext (by simpa only [Γ.reverse_val] using hfe)
        subst hef
        have hred_eq : TauCeti.SerreGraph.Path.reduce Γ (p.cons (Quiver.reverse f)) = q :=
          TauCeti.SerreGraph.Path.reduce_cons_of_reduce_eq_cons_reverse Γ p q (Quiver.reverse f)
            (by rw [hq, Quiver.reverse_reverse])
        rw [hred_eq, pathIso_cons, dartIso_reverse]
        have hstep1 : ((P.pathIso p).trans (P.dartIso f).symm).RestrLe
            ((P.pathIso (q.cons f)).trans (P.dartIso f).symm) :=
          ih.comp (PartialIso.RestrLe.refl _)
        rw [pathIso_cons, PartialIso.trans_assoc] at hstep1
        have hstep2 : ((P.pathIso q).trans ((P.dartIso f).trans (P.dartIso f).symm)).RestrLe
            ((P.pathIso q).trans (PartialIso.refl _)) :=
          (PartialIso.RestrLe.refl _).comp (PartialIso.restrLe_trans_symm_refl _)
        rw [PartialIso.trans_refl] at hstep2; exact hstep1.trans hstep2

/-- Disjoint union `U = ⊔_{v ∈ Γ^0} Γ_v` of the vertex sets of `P`. -/
abbrev TotalV : Type (max u w) := Σ v : Γ.V, P.vertexSet v

/-- The equivalence relation `~` on `P.TotalV` (`\label{eq:relpi}`): `⟨v, x⟩ ~ ⟨w, y⟩` iff there
exists a reduced path `p : Γ.Path w v` (`p ∈ P_{v, w}`) with `y ∈ (P.pathIso p).dom` sending `y` to
`x`. -/
def equivSetoid : Setoid P.TotalV where
  r u₁ u₂ :=
    ∃ p : Γ.Path u₂.1 u₁.1, TauCeti.SerreGraph.Path.IsReduced Γ p ∧
      ∃ hy : u₂.2 ∈ (P.pathIso p).dom, ((P.pathIso p).toEquiv ⟨u₂.2, hy⟩).1 = u₁.2
  iseqv :=
    { refl := fun ⟨v, _⟩ ↦ ⟨.nil, TauCeti.SerreGraph.Path.isReduced_nil Γ v, trivial, rfl⟩
      symm := by
        rintro ⟨v, x⟩ ⟨w, y⟩ ⟨p, hp, hy, hxy⟩; dsimp only at p hy hxy ⊢
        refine ⟨p.reverse, (TauCeti.SerreGraph.Path.isReduced_reverse Γ p).mpr hp, ?_⟩
        rw [pathIso_reverse]; refine ⟨hxy ▸ ((P.pathIso p).toEquiv ⟨y, hy⟩).2, ?_⟩
        have hsub : (⟨x, hxy ▸ ((P.pathIso p).toEquiv ⟨y, hy⟩).2⟩ : (P.pathIso p).cod) =
            (P.pathIso p).toEquiv ⟨y, hy⟩ := Subtype.ext hxy.symm
        change ((P.pathIso p).toEquiv.symm ⟨x, _⟩).1 = y; rw [hsub, Equiv.symm_apply_apply]
      trans := by
        rintro ⟨u, x⟩ ⟨v, y⟩ ⟨w, z⟩ ⟨p, _, hy, hpy⟩ ⟨q, _, hz, hqz⟩
        dsimp only at p q hy hpy hz hqz ⊢
        obtain ⟨hz_tr, htr_val⟩ :=
          PartialIso.trans_apply_of_eq (P.pathIso q) (P.pathIso p) hz hqz hy
        have hz_comp : z ∈ (P.pathIso (q.comp p)).dom := (P.pathIso_comp q p).symm ▸ hz_tr
        have hcomp_val : ((P.pathIso (q.comp p)).toEquiv ⟨z, hz_comp⟩).1 = x := by
          rw [PartialIso.toEquiv_congr (P.pathIso_comp q p) hz_comp, htr_val, hpy]
        obtain ⟨hsub_dom, heq_red⟩ := P.pathIso_restrLe_reduce (q.comp p)
        exact ⟨TauCeti.SerreGraph.Path.reduce Γ (q.comp p),
          TauCeti.SerreGraph.Path.isReduced_reduce Γ (q.comp p),
          hsub_dom hz_comp, (heq_red z hz_comp).trans hcomp_val⟩ }

theorem equivSetoid_rel_iff {u₁ u₂ : P.TotalV} :
    P.equivSetoid.r u₁ u₂ ↔
      ∃ p : Γ.Path u₂.1 u₁.1, TauCeti.SerreGraph.Path.IsReduced Γ p ∧
        ∃ hy : u₂.2 ∈ (P.pathIso p).dom, ((P.pathIso p).toEquiv ⟨u₂.2, hy⟩).1 = u₁.2 := Iff.rfl

theorem equivSetoid_of_path {v w : Γ.V} (p : Γ.Path w v) {x : P.vertexSet v} {y : P.vertexSet w}
    (hy : y ∈ (P.pathIso p).dom) (hxy : ((P.pathIso p).toEquiv ⟨y, hy⟩).1 = x) :
    P.equivSetoid.r ⟨v, x⟩ ⟨w, y⟩ := by
  obtain ⟨hsub, heq⟩ := P.pathIso_restrLe_reduce p
  exact ⟨TauCeti.SerreGraph.Path.reduce Γ p, TauCeti.SerreGraph.Path.isReduced_reduce Γ p,
    hsub hy, (heq y hy).trans hxy⟩

/-- Uniqueness property in a tree of partial isomorphisms (`bsgroupoids.tex` lines 1015–1017):
for a reduced path `p : Γ.Path w v` and `x ∈ (P.pathIso p).cod`, there exists a unique
`y : P.vertexSet w` with `y ∈ (P.pathIso p).dom` and `⟨v, x⟩ ~ ⟨w, y⟩`. -/
theorem existsUnique_equivSetoid_of_mem_cod (hT : Γ.IsTree) {v w : Γ.V} {p : Γ.Path w v}
    (hp : TauCeti.SerreGraph.Path.IsReduced Γ p) {x : P.vertexSet v} (hx : x ∈ (P.pathIso p).cod) :
    ∃! y : P.vertexSet w, y ∈ (P.pathIso p).dom ∧ P.equivSetoid.r ⟨v, x⟩ ⟨w, y⟩ := by
  let y₀ := (P.pathIso p).toEquiv.symm ⟨x, hx⟩
  have hy₀_app : ((P.pathIso p).toEquiv y₀).1 = x :=
    congrArg Subtype.val ((P.pathIso p).toEquiv.apply_symm_apply ⟨x, hx⟩)
  refine ⟨y₀.1, ⟨y₀.2, p, hp, y₀.2, hy₀_app⟩, fun y ⟨_, q, hq, hyq, hyq_eq⟩ ↦ ?_⟩
  obtain rfl : q = p := hT.isAcyclic.eq_of_isReduced hq hp
  exact congrArg Subtype.val ((P.pathIso q).toEquiv.injective
    (Subtype.ext (hyq_eq.trans hy₀_app.symm)))

/-- In an acyclic graph, two elements in `P.vertexSet v` are `equivSetoid`-related iff equal. -/
theorem equivSetoid_same_vertex_iff (hA : Γ.IsAcyclic) {v : Γ.V} (x y : P.vertexSet v) :
    P.equivSetoid.r ⟨v, x⟩ ⟨v, y⟩ ↔ x = y := by
  refine ⟨?_, fun h ↦ h ▸ P.equivSetoid.refl _⟩
  rintro ⟨p, hp, _, hxy⟩
  obtain rfl : p = Quiver.Path.nil := (TauCeti.SerreGraph.isAcyclic_iff Γ).mp hA v p hp
  exact hxy.symm

/-- `P` is rooted at `r : Γ.V` if `P.vertexSet r` is a system of representatives for `equivSetoid`.
-/
def IsRooted (r : Γ.V) : Prop := ∀ u : P.TotalV, ∃! x : P.vertexSet r, P.equivSetoid.r u ⟨r, x⟩
theorem isRooted_def (r : Γ.V) :
    P.IsRooted r ↔ ∀ u : P.TotalV, ∃! x : P.vertexSet r, P.equivSetoid.r u ⟨r, x⟩ := Iff.rfl

/-- Canonical representative in `P.vertexSet r` of `u : P.TotalV` when `P.IsRooted r`. -/
noncomputable def rootRep {r : Γ.V} (hR : P.IsRooted r) (u : P.TotalV) : P.vertexSet r :=
  (hR u).choose
theorem equivSetoid_rootRep {r : Γ.V} (hR : P.IsRooted r) (u : P.TotalV) :
    P.equivSetoid.r u ⟨r, P.rootRep hR u⟩ := (hR u).choose_spec.1
theorem eq_rootRep_of_equivSetoid {r : Γ.V} (hR : P.IsRooted r) {u : P.TotalV}
    {x : P.vertexSet r} (hx : P.equivSetoid.r u ⟨r, x⟩) : x = P.rootRep hR u :=
  (hR u).choose_spec.2 x hx
@[simp] theorem rootRep_root {r : Γ.V} (hR : P.IsRooted r) (x : P.vertexSet r) :
    P.rootRep hR ⟨r, x⟩ = x :=
  (P.eq_rootRep_of_equivSetoid hR (P.equivSetoid.refl ⟨r, x⟩)).symm

theorem rootRep_eq_iff {r : Γ.V} (hR : P.IsRooted r) {u₁ u₂ : P.TotalV} :
    P.rootRep hR u₁ = P.rootRep hR u₂ ↔ P.equivSetoid.r u₁ u₂ :=
  ⟨fun h ↦ P.equivSetoid.trans (P.equivSetoid_rootRep hR u₁)
    (h ▸ P.equivSetoid.symm (P.equivSetoid_rootRep hR u₂)),
    fun h ↦ P.eq_rootRep_of_equivSetoid hR
      (P.equivSetoid.trans (P.equivSetoid.symm h) (P.equivSetoid_rootRep hR u₁))⟩

/-- `P` is a graph of full isomorphisms if every `P.edgeIso e` has domain and codomain `univ`. -/
def IsFull : Prop := ∀ e : Γ.E, (P.edgeIso e).dom = Set.univ ∧ (P.edgeIso e).cod = Set.univ
theorem isFull_def :
    P.IsFull ↔ ∀ e : Γ.E, (P.edgeIso e).dom = Set.univ ∧ (P.edgeIso e).cod = Set.univ := Iff.rfl

theorem IsFull.dartIso_dom {P : GraphOfPartialIsos.{u, v, w} Γ} (hF : P.IsFull)
    {a b : Γ.V} (e : Quiver.Hom a b) : (P.dartIso e).dom = Set.univ := by
  obtain ⟨d, rfl, rfl⟩ := e; rw [dartIso_mk_rfl]; exact (hF d).1

theorem IsFull.dartIso_cod {P : GraphOfPartialIsos.{u, v, w} Γ} (hF : P.IsFull)
    {a b : Γ.V} (e : Quiver.Hom a b) : (P.dartIso e).cod = Set.univ := by
  obtain ⟨d, rfl, rfl⟩ := e; rw [dartIso_mk_rfl]; exact (hF d).2

theorem IsFull.pathIso_dom {P : GraphOfPartialIsos.{u, v, w} Γ} (hF : P.IsFull)
    {a b : Γ.V} (p : Γ.Path a b) : (P.pathIso p).dom = Set.univ := by
  induction p with | nil => rfl | cons p e ih => ext; simp [ih, hF.dartIso_dom e]

theorem IsFull.pathIso_cod {P : GraphOfPartialIsos.{u, v, w} Γ} (hF : P.IsFull)
    {a b : Γ.V} (p : Γ.Path a b) : (P.pathIso p).cod = Set.univ := by
  induction p with | nil => rfl | cons p e ih => ext; simp [ih, hF.dartIso_cod e]

/-- Remark `\label{rem:treepigraphgpd}` (`bsgroupoids.tex` line 1053): if `P` is a tree of full
isomorphisms (`P.IsFull` and `hT : Γ.IsTree`), then every vertex `v : Γ.V` is a root for `P`. -/
theorem IsFull.isRooted {P : GraphOfPartialIsos.{u, v, w} Γ} (hF : P.IsFull) (hT : Γ.IsTree)
    (v : Γ.V) : P.IsRooted v := by
  rintro ⟨w, x⟩
  obtain ⟨p, hp, _⟩ := hT.existsUnique_isReduced v w
  have hx : x ∈ (P.pathIso p).cod := by rw [hF.pathIso_cod p]; trivial
  obtain ⟨y, ⟨_, hy_rel⟩, hy_uniq⟩ := P.existsUnique_equivSetoid_of_mem_cod hT hp hx
  exact ⟨y, hy_rel, fun y' hy' ↦ hy_uniq y' ⟨by rw [hF.pathIso_dom p]; trivial, hy'⟩⟩

end Basic

/-! ### Forest Associated to a Tree of Partial Isomorphisms -/

section Forest
variable {Γ : TauCeti.SerreGraph.{u, v}} (P : GraphOfPartialIsos.{u, v, w} Γ)

/-- Dart relation of `\caF^{\mathrm{pi}}(\Gamma)` (`\label{rem:fpi}`): pairs `(u, w)` in
`P.TotalV × P.TotalV` where `w = ⟨Γ.src e, x⟩` and `u = ⟨Γ.tgt e, φ_e^0(x)⟩`. -/
def IsForestDart (d : P.TotalV × P.TotalV) : Prop :=
  ∃ (e : Γ.E) (x : P.vertexSet (Γ.src e)) (hx : x ∈ (P.edgeIso e).dom),
    d.2 = ⟨Γ.src e, x⟩ ∧ d.1 = ⟨Γ.tgt e, ((P.edgeIso e).toEquiv ⟨x, hx⟩).1⟩

private lemma sigma_cast_vertexSet_eq {a b : Γ.V} (h : a = b) (x : P.vertexSet a) :
    (⟨b, Equiv.cast (congrArg P.vertexSet h) x⟩ : P.TotalV) = ⟨a, x⟩ := by subst h; rfl

theorem IsForestDart.swap {d : P.TotalV × P.TotalV} (hd : P.IsForestDart d) :
    P.IsForestDart (d.2, d.1) := by
  obtain ⟨e, x, hx, hd2, hd1⟩ := hd
  let y := (P.edgeIso e).toEquiv ⟨x, hx⟩
  refine ⟨Γ.rev e, y.1, (P.dom_rev e).symm ▸ y.2, hd1, ?_⟩
  rw [hd2, P.apply_rev e ⟨x, hx⟩]
  exact (P.sigma_cast_vertexSet_eq (Γ.tgt_rev e).symm x).symm

theorem IsForestDart.fst_ne_snd (hA : Γ.IsAcyclic) {d : P.TotalV × P.TotalV}
    (hd : P.IsForestDart d) : d.1 ≠ d.2 := fun heq ↦ by
  obtain ⟨e, _, _, hd2, hd1⟩ := hd
  have hv : d.1.1 = d.2.1 := congrArg Sigma.fst heq
  rw [hd1, hd2] at hv; exact hA.src_ne_tgt e hv.symm

/-- The Serre graph `\caF^{\mathrm{pi}}(\Gamma)` (`\label{rem:fpi}`) associated to `(P, hT)`. -/
def forest (hT : Γ.IsTree) : TauCeti.SerreGraph.{max u w, max u w} where
  V := P.TotalV
  E := {d : P.TotalV × P.TotalV // P.IsForestDart d}
  src d := d.1.2
  rev d := ⟨(d.1.2, d.1.1), d.2.swap P⟩
  rev_rev _ := rfl
  rev_ne d hd := d.2.fst_ne_snd P hT.isAcyclic (congrArg (fun k ↦ k.1.1) hd).symm

@[simp, grind =] theorem forest_src (hT : Γ.IsTree) (d : (P.forest hT).E) :
    (P.forest hT).src d = d.1.2 := rfl
@[simp, grind =] theorem forest_tgt (hT : Γ.IsTree) (d : (P.forest hT).E) :
    (P.forest hT).tgt d = d.1.1 := rfl
@[simp, grind =] theorem forest_rev_val (hT : Γ.IsTree) (d : (P.forest hT).E) :
    ((P.forest hT).rev d).1 = (d.1.2, d.1.1) := rfl

/-- Construct a dart of `P.forest hT` from `e : Γ.E` and `z : P.edgeSet e`. -/
def forestDart (hT : Γ.IsTree) (e : Γ.E) (z : P.edgeSet e) : (P.forest hT).E :=
  ⟨(⟨Γ.tgt e, ((P.edgeIso e).toEquiv z).1⟩, ⟨Γ.src e, z.1⟩), e, z.1, z.2, rfl, rfl⟩
/-- Origin of `P.forestDart hT e z` in `P.forest hT`. -/
@[grind =] theorem forestDart_src (hT : Γ.IsTree) (e : Γ.E) (z : P.edgeSet e) :
    (P.forest hT).src (P.forestDart hT e z) = ⟨Γ.src e, z.1⟩ := rfl
/-- Terminus of `P.forestDart hT e z` in `P.forest hT`. -/
@[grind =] theorem forestDart_tgt (hT : Γ.IsTree) (e : Γ.E) (z : P.edgeSet e) :
    (P.forest hT).tgt (P.forestDart hT e z) = ⟨Γ.tgt e, ((P.edgeIso e).toEquiv z).1⟩ := rfl

private lemma eq_of_tree_src_tgt_eq {Γ : TauCeti.SerreGraph.{u, v}} (hT : Γ.IsTree) {e₁ e₂ : Γ.E}
    (hs : Γ.src e₁ = Γ.src e₂) (ht : Γ.tgt e₁ = Γ.tgt e₂) : e₁ = e₂ := by
  let f₁ : Quiver.Hom (Γ.src e₁) (Γ.tgt e₁) := ⟨e₁, rfl, rfl⟩
  let f₂ : Quiver.Hom (Γ.src e₁) (Γ.tgt e₁) := ⟨e₂, hs.symm, ht.symm⟩
  have hp : f₁.toPath = f₂.toPath := hT.isAcyclic.eq_of_isReduced
    (TauCeti.SerreGraph.Path.isReduced_toPath Γ f₁) (TauCeti.SerreGraph.Path.isReduced_toPath Γ f₂)
  have hf : f₁ = f₂ := by injection hp
  exact congrArg Subtype.val hf

/-- Canonical graph homomorphism `P.forest hT → Γ` projecting `⟨v, x⟩ ↦ v` on vertices. -/
noncomputable def forestProj (hT : Γ.IsTree) : (P.forest hT).Hom Γ where
  mapV u := u.1
  mapE d := d.2.choose
  map_src d := let ⟨_, _, hd2, _⟩ := d.2.choose_spec; (congrArg Sigma.fst hd2).symm
  map_rev d := by
    obtain ⟨_, _, hd1_2, hd1_1⟩ := d.2.choose_spec
    obtain ⟨_, _, hd2_2, hd2_1⟩ := (((P.forest hT).rev d).2).choose_spec
    refine eq_of_tree_src_tgt_eq hT ?_ ?_
    · rw [Γ.src_rev]; exact (congrArg Sigma.fst hd2_2).symm.trans (congrArg Sigma.fst hd1_1)
    · rw [Γ.tgt_rev]; exact (congrArg Sigma.fst hd2_1).symm.trans (congrArg Sigma.fst hd1_2)

@[simp, grind =] theorem forestProj_mapV (hT : Γ.IsTree) (u : (P.forest hT).V) :
    (P.forestProj hT).mapV u = u.1 := rfl
@[simp] theorem forestProj_mapE_forestDart (hT : Γ.IsTree) (e : Γ.E) (z : P.edgeSet e) :
    (P.forestProj hT).mapE (P.forestDart hT e z) = e := by
  obtain ⟨_, _, hd2, hd1⟩ := (P.forestDart hT e z).2.choose_spec
  exact eq_of_tree_src_tgt_eq hT (congrArg Sigma.fst hd2).symm (congrArg Sigma.fst hd1).symm

private lemma forestProj_inj_of_src_eq (hT : Γ.IsTree) {d₁ d₂ : (P.forest hT).E}
    (hsrc : (P.forest hT).src d₁ = (P.forest hT).src d₂)
    (hmap : (P.forestProj hT).mapE d₁ = (P.forestProj hT).mapE d₂) : d₁ = d₂ := by
  obtain ⟨e₁, x₁, hx₁, hd1_2, hd1_1⟩ := d₁.2; obtain ⟨e₂, x₂, hx₂, hd2_2, hd2_1⟩ := d₂.2
  have he1_proj : (P.forestProj hT).mapE d₁ = e₁ := by
    obtain ⟨_, _, hp2, hp1⟩ := d₁.2.choose_spec
    exact eq_of_tree_src_tgt_eq hT ((congrArg Sigma.fst hp2).symm.trans (congrArg Sigma.fst hd1_2))
      ((congrArg Sigma.fst hp1).symm.trans (congrArg Sigma.fst hd1_1))
  have he2_proj : (P.forestProj hT).mapE d₂ = e₂ := by
    obtain ⟨_, _, hp2, hp1⟩ := d₂.2.choose_spec
    exact eq_of_tree_src_tgt_eq hT ((congrArg Sigma.fst hp2).symm.trans (congrArg Sigma.fst hd2_2))
      ((congrArg Sigma.fst hp1).symm.trans (congrArg Sigma.fst hd2_1))
  obtain rfl : e₁ = e₂ := he1_proj.symm.trans (hmap.trans he2_proj)
  apply Subtype.ext; apply Prod.ext
  · have hx_sigma : (⟨Γ.src e₁, x₁⟩ : P.TotalV) = ⟨Γ.src e₁, x₂⟩ :=
      hd1_2.symm.trans (hsrc.trans hd2_2)
    obtain rfl : x₁ = x₂ := eq_of_heq (Sigma.mk.inj hx_sigma).2; exact hd1_1.trans hd2_1.symm
  · exact hsrc

/-- `P.forestProj hT` preserves reducedness of paths. -/
theorem isReduced_forestProj_mapPath (hT : Γ.IsTree) {u₁ u₂ : (P.forest hT).V}
    {q : (P.forest hT).Path u₁ u₂} (hq : TauCeti.SerreGraph.Path.IsReduced (P.forest hT) q) :
    TauCeti.SerreGraph.Path.IsReduced Γ ((P.forestProj hT).toPrefunctor.mapPath q) := by
  induction q with
  | nil => exact TauCeti.SerreGraph.Path.isReduced_nil Γ _
  | @cons b c q f ih =>
    cases q with
    | nil => exact TauCeti.SerreGraph.Path.isReduced_toPath Γ ((P.forestProj hT).toPrefunctor.map f)
    | @cons a b q k =>
      have hq' := (TauCeti.SerreGraph.Path.isReduced_cons_cons (P.forest hT) q k f).mp hq
      simp only [Prefunctor.mapPath_cons, TauCeti.SerreGraph.Path.isReduced_cons_cons,
        TauCeti.SerreGraph.Hom.toPrefunctor_map_val]
      refine ⟨ih hq'.1, fun hrev ↦ hq'.2 <| P.forestProj_inj_of_src_eq hT ?_ ?_⟩
      · rw [(P.forest hT).src_rev]; exact f.2.1.trans k.2.2.symm
      · rw [(P.forestProj hT).map_rev]; exact hrev

/-- Remark `\label{rem:fpi}` (`bsgroupoids.tex` line 1076): `\caF^{\mathrm{pi}}(\Gamma)` is a
forest. -/
theorem isForest_forest (hT : Γ.IsTree) : IsForest (P.forest hT) := by
  rw [isForest_def, TauCeti.SerreGraph.isAcyclic_iff]
  intro u q hq
  have hmap_nil : (P.forestProj hT).toPrefunctor.mapPath q = Quiver.Path.nil :=
    (TauCeti.SerreGraph.isAcyclic_iff Γ).mp hT.isAcyclic ((P.forestProj hT).toPrefunctor.obj u) _
      (P.isReduced_forestProj_mapPath hT hq)
  have hlen : q.length = 0 := by
    rw [← Prefunctor.length_mapPath (P.forestProj hT).toPrefunctor q, hmap_nil]; rfl
  cases q with | nil => rfl | cons _ _ => simp at hlen

/-- Remark `\label{rem:fpi}` (`bsgroupoids.tex` line 1071): two vertices in `P.forest hT` lie in
the same connected component if and only if they are related by `P.equivSetoid`. -/
theorem nonempty_forest_path_iff_equivSetoid (hT : Γ.IsTree) {u₁ u₂ : (P.forest hT).V} :
    Nonempty ((P.forest hT).Path u₁ u₂) ↔ P.equivSetoid.r u₁ u₂ := by
  constructor
  · rintro ⟨q⟩
    induction q with
    | nil => exact P.equivSetoid.refl _
    | @cons b c q f ih =>
      obtain ⟨e, x, hx, hd2, hd1⟩ := f.1.2
      have hb : b = ⟨Γ.src e, x⟩ := f.2.1.symm.trans hd2
      have hc : c = ⟨Γ.tgt e, ((P.edgeIso e).toEquiv ⟨x, hx⟩).1⟩ := f.2.2.symm.trans hd1
      have hbc : P.equivSetoid.r c b := by
        rw [hb, hc]
        refine P.equivSetoid_of_path (Γ.dart e).toPath (x := ((P.edgeIso e).toEquiv ⟨x, hx⟩).1)
          (y := x) ((P.pathIso_dart_toPath e).symm ▸ hx) ?_
        rw [PartialIso.toEquiv_congr (P.pathIso_dart_toPath e)]
      exact P.equivSetoid.trans ih (P.equivSetoid.symm hbc)
  · rintro ⟨p, _, hy, hxy⟩
    let mkV : ∀ v : Γ.V, P.vertexSet v → (P.forest hT).V := fun v z ↦ ⟨v, z⟩
    suffices haux : ∀ {w v : Γ.V} (r : Γ.Path w v) (y : P.vertexSet w)
        (hy : y ∈ (P.pathIso r).dom),
        Nonempty ((P.forest hT).Path (mkV w y) (mkV v ((P.pathIso r).toEquiv ⟨y, hy⟩).1)) by
      obtain ⟨q⟩ := haux p u₂.2 hy
      have heq : mkV u₁.1 ((P.pathIso p).toEquiv ⟨u₂.2, hy⟩).1 = u₁ :=
        Sigma.ext rfl (heq_of_eq hxy)
      exact ⟨(@Quiver.Path.cast (P.forest hT).V (P.forest hT).toQuiver _ _ _ _ rfl heq q).reverse⟩
    intro w v r; induction r with
    | nil => intro y _; exact ⟨.nil⟩
    | @cons a b r f ih =>
      intro y hy; obtain ⟨d, rfl, rfl⟩ := f
      have hy_r : y ∈ (P.pathIso r).dom := hy.elim fun h _ ↦ h
      obtain ⟨q⟩ := ih y hy_r
      let z_val := ((P.pathIso r).toEquiv ⟨y, hy_r⟩).1
      have hz_dom : z_val ∈ (P.edgeIso d).dom := by
        have h1 : z_val ∈ (P.dartIso (⟨d, rfl, rfl⟩ : Quiver.Hom (Γ.src d) (Γ.tgt d))).dom :=
          hy.elim fun _ h ↦ h
        rwa [P.dartIso_mk_rfl d] at h1
      let fd := P.forestDart hT d ⟨z_val, hz_dom⟩
      let q_step : (P.forest hT).Path (mkV (Γ.src d) z_val)
          (mkV (Γ.tgt d) ((P.edgeIso d).toEquiv ⟨z_val, hz_dom⟩).1) :=
        ((P.forest hT).dart fd).toPath
      have hval_eq : ((P.pathIso (r.cons ⟨d, rfl, rfl⟩)).toEquiv ⟨y, hy⟩).1 =
          ((P.edgeIso d).toEquiv ⟨z_val, hz_dom⟩).1 :=
        PartialIso.toEquiv_congr (P.dartIso_mk_rfl d) _
      have htarget : mkV (Γ.tgt d) ((P.edgeIso d).toEquiv ⟨z_val, hz_dom⟩).1 =
          mkV (Γ.tgt d) ((P.pathIso (r.cons ⟨d, rfl, rfl⟩)).toEquiv ⟨y, hy⟩).1 :=
        Sigma.ext rfl (heq_of_eq hval_eq.symm)
      exact ⟨q.comp
        (@Quiver.Path.cast (P.forest hT).V (P.forest hT).toQuiver _ _ _ _ rfl htarget q_step)⟩

end Forest

/-! ### Representations of Trees of Partial Isomorphisms on Forests -/

section Representation
variable {Γ : TauCeti.SerreGraph.{u, v}}

/-- A representation of a tree of partial isomorphisms `(P, hT)` on a Serre graph (forest) `F`
(`\label{defi:reprpi}`): a Serre-graph homomorphism `χ : P.forest hT → F`. -/
@[ext] structure Representation (P : GraphOfPartialIsos.{u, v, w} Γ) (hT : Γ.IsTree)
    (F : TauCeti.SerreGraph.{x, y}) where
  /-- Underlying Serre-graph homomorphism `(P.forest hT).Hom F`. -/
  toHom : (P.forest hT).Hom F

namespace Representation
variable {P : GraphOfPartialIsos.{u, v, w} Γ} {hT : Γ.IsTree}
  {F : TauCeti.SerreGraph.{x, y}} (χ : P.Representation hT F)

/-- Vertex image `{F'}^0 = χ(\caF^{\mathrm{pi}}(\Gamma)^0) ⊆ F.V`. -/
def imageV : Set F.V := Set.range χ.toHom.mapV
/-- Dart image `{F'}^1 = χ(\caF^{\mathrm{pi}}(\Gamma)^1) ⊆ F.E`. -/
def imageE : Set F.E := Set.range χ.toHom.mapE

/-- Image subgraph `F' = χ(\caF^{\mathrm{pi}}(\Gamma)) ⊆ F` when `P.TotalV` is nonempty. -/
def imageSubgraph (hne : Nonempty P.TotalV) : Subgraph F where
  V := χ.imageV; E := χ.imageE
  nonempty_V := let ⟨u⟩ := hne; ⟨χ.toHom.mapV u, u, rfl⟩
  rev_mem := by rintro _ ⟨d, rfl⟩; exact ⟨(P.forest hT).rev d, χ.toHom.map_rev d⟩
  src_mem := by rintro _ ⟨d, rfl⟩; exact ⟨(P.forest hT).src d, (χ.toHom.map_src d).symm⟩
  tgt_mem := by rintro _ ⟨d, rfl⟩; exact ⟨(P.forest hT).tgt d, by simp⟩

/-- Representation `χ(Γ_v) ⊆ F.V` of a vertex set `Γ_v` (`\label{defi:chi}`). -/
def vertexRep (v : Γ.V) : Set F.V := Set.range fun x : P.vertexSet v ↦ χ.toHom.mapV ⟨v, x⟩
theorem vertexRep_def (v : Γ.V) :
    χ.vertexRep v = Set.range fun x : P.vertexSet v ↦ χ.toHom.mapV ⟨v, x⟩ := rfl
@[simp, grind =] theorem mem_vertexRep_iff {v : Γ.V} {ν : F.V} :
    ν ∈ χ.vertexRep v ↔ ∃ x : P.vertexSet v, χ.toHom.mapV ⟨v, x⟩ = ν := Iff.rfl
theorem vertexRep_subset_imageV (v : Γ.V) : χ.vertexRep v ⊆ χ.imageV := by
  rintro _ ⟨x, rfl⟩; exact ⟨⟨v, x⟩, rfl⟩

theorem iUnion_vertexRep_eq_imageV : (⋃ v : Γ.V, χ.vertexRep v) = χ.imageV := by
  ext ν; simp only [Set.mem_iUnion, mem_vertexRep_iff, imageV, Set.mem_range]
  exact ⟨fun ⟨v, x, h⟩ ↦ ⟨⟨v, x⟩, h⟩, fun ⟨⟨v, x⟩, h⟩ ↦ ⟨v, x, h⟩⟩

/-- Representation `χ(Γ_e) ⊆ F.E` of an edge `e : Γ.E` (`\label{defi:chi}`). -/
def edgeRep (e : Γ.E) : Set F.E :=
  {ε : F.E | ε ∈ χ.imageE ∧ F.src ε ∈ χ.vertexRep (Γ.src e) ∧ F.tgt ε ∈ χ.vertexRep (Γ.tgt e)}
theorem edgeRep_def (e : Γ.E) :
    χ.edgeRep e =
      {ε : F.E |
        ε ∈ χ.imageE ∧ F.src ε ∈ χ.vertexRep (Γ.src e) ∧ F.tgt ε ∈ χ.vertexRep (Γ.tgt e)} := rfl
@[simp, grind =] theorem mem_edgeRep_iff {e : Γ.E} {ε : F.E} :
    ε ∈ χ.edgeRep e ↔
      ε ∈ χ.imageE ∧ F.src ε ∈ χ.vertexRep (Γ.src e) ∧ F.tgt ε ∈ χ.vertexRep (Γ.tgt e) := Iff.rfl

theorem mapE_forestDart_mem_edgeRep (e : Γ.E) (z : P.edgeSet e) :
    χ.toHom.mapE (P.forestDart hT e z) ∈ χ.edgeRep e :=
  ⟨⟨P.forestDart hT e z, rfl⟩, ⟨z.1, by rw [χ.toHom.map_src, P.forestDart_src]⟩,
    ⟨((P.edgeIso e).toEquiv z).1, by rw [TauCeti.SerreGraph.Hom.map_tgt, P.forestDart_tgt]⟩⟩

/-- Fiberwise-injectivity condition on `χ` with respect to `M : GroupoidGraphAction G F`, asserting
that `χ.vertexRep v` and `χ.edgeRep e` meet each momentum fiber in at most one element. -/
structure IsSectionRep {G : Type z} [Groupoid.{z'} G] (M : GroupoidGraphAction G F) : Prop where
  /-- Momentum is injective on each `χ.vertexRep v`. -/
  injOn_vertex : ∀ v : Γ.V, Set.InjOn M.vertexAction.momentum (χ.vertexRep v)
  /-- Dart momentum is injective on each `χ.edgeRep e`. -/
  injOn_edge : ∀ e : Γ.E, Set.InjOn M.momentumE (χ.edgeRep e)

section InducedSubgroupoids
variable {G : Type z} [Groupoid.{z'} G] (M : GroupoidGraphAction G F)

/-- Canonical partial section of `M.vertexAction.momentum` supported on `χ.vertexRep v`. -/
noncomputable def vertexPartialSection (v : Γ.V) : PartialSection M.vertexAction.momentum where
  dom := M.vertexAction.momentum '' χ.vertexRep v
  toFun a := a.2.choose; proj_apply a := a.2.choose_spec.2

@[simp] theorem vertexPartialSection_dom (v : Γ.V) :
    (χ.vertexPartialSection M v).dom = M.vertexAction.momentum '' χ.vertexRep v := rfl
@[simp] theorem vertexPartialSection_range (hSec : χ.IsSectionRep M) (v : Γ.V) :
    (χ.vertexPartialSection M v).range = χ.vertexRep v :=
  Set.ext fun ν ↦ ⟨fun ⟨a, h⟩ ↦ h ▸ a.2.choose_spec.1, fun hν ↦
    let a : (χ.vertexPartialSection M v).dom := ⟨M.vertexAction.momentum ν, ν, hν, rfl⟩
    ⟨a, hSec.injOn_vertex v a.2.choose_spec.1 hν a.2.choose_spec.2⟩⟩

/-- Induced vertex subgroupoid `G_{χ, v} ≤ G` (`\label{eq:chiv}`, eq. (5.3)). -/
def inducedVertexSubgroupoid (hSec : χ.IsSectionRep M) (v : Γ.V) : Subgroupoid G where
  arrows a b :=
    {g : a ⟶ b | ∃ ν ∈ χ.vertexRep v, ∃ hν : M.vertexAction.momentum ν = a,
      M.vertexAction.smul g ν hν ∈ χ.vertexRep v}
  inv := fun {_ _ g} ⟨ν, hν_mem, hν_mom, hsmul⟩ ↦
    ⟨M.vertexAction.smul g ν hν_mom, hsmul, M.vertexAction.momentum_smul g ν hν_mom,
      (M.vertexAction.groupoidInv_smul_smul g ν hν_mom).symm ▸ hν_mem⟩
  mul := fun {_ _ _ g₁} ⟨ν₁, hν₁_mem, hν₁_mom, hsmul₁⟩ {g₂} ⟨ν₂, hν₂_mem, hν₂_mom, hsmul₂⟩ ↦ by
    have hμ_eq := hSec.injOn_vertex v hsmul₁ hν₂_mem
      ((M.vertexAction.momentum_smul g₁ ν₁ hν₁_mom).trans hν₂_mom.symm)
    refine ⟨ν₁, hν₁_mem, hν₁_mom, ?_⟩; rw [M.vertexAction.comp_smul]
    rwa [M.vertexAction.smul_congr (g' := g₂) rfl rfl (by simp) hμ_eq _ hν₂_mom]

@[simp, grind =] theorem mem_inducedVertexSubgroupoid_arrows_iff
    (hSec : χ.IsSectionRep M) (v : Γ.V) {a b : G} {g : a ⟶ b} :
    g ∈ (χ.inducedVertexSubgroupoid M hSec v).arrows a b ↔
      ∃ ν ∈ χ.vertexRep v, ∃ hν : M.vertexAction.momentum ν = a,
        M.vertexAction.smul g ν hν ∈ χ.vertexRep v := Iff.rfl

/-- `χ.inducedVertexSubgroupoid M hSec v` coincides with `sectionStabilizer (vertexPartialSection)`.
-/
theorem inducedVertexSubgroupoid_eq_sectionStabilizer (hSec : χ.IsSectionRep M) (v : Γ.V) :
    χ.inducedVertexSubgroupoid M hSec v =
      M.vertexAction.sectionStabilizer (χ.vertexPartialSection M v) := by
  let σ := χ.vertexPartialSection M v
  have hrange : σ.range = χ.vertexRep v := χ.vertexPartialSection_range M hSec v
  ext a b g
  simp only [mem_inducedVertexSubgroupoid_arrows_iff,
    GroupoidAction.mem_sectionStabilizer_arrows_iff]
  constructor
  · rintro ⟨ν, hν, rfl, hsmul⟩
    have ha : M.vertexAction.momentum ν ∈ σ.dom := ⟨ν, hν, rfl⟩
    have hb : b ∈ σ.dom :=
      ⟨M.vertexAction.smul g ν rfl, hsmul, M.vertexAction.momentum_smul g ν rfl⟩
    have hν_eq : σ.toFun ⟨M.vertexAction.momentum ν, ha⟩ = ν :=
      hSec.injOn_vertex v (hrange ▸ ⟨⟨M.vertexAction.momentum ν, ha⟩, rfl⟩) hν
        (σ.proj_apply ⟨M.vertexAction.momentum ν, ha⟩)
    have hsm_eq : σ.toFun ⟨b, hb⟩ = M.vertexAction.smul g ν rfl :=
      hSec.injOn_vertex v (hrange ▸ ⟨⟨b, hb⟩, rfl⟩) hsmul
        ((σ.proj_apply ⟨b, hb⟩).trans (M.vertexAction.momentum_smul g ν rfl).symm)
    refine ⟨ha, hb, ?_⟩
    rw [M.vertexAction.smul_congr (g' := g) rfl rfl (by simp) hν_eq _ rfl, hsm_eq]
  · rintro ⟨ha, hb, hstab⟩
    refine ⟨σ.toFun ⟨a, ha⟩, hrange ▸ ⟨⟨a, ha⟩, rfl⟩, σ.proj_apply ⟨a, ha⟩, ?_⟩
    rw [hstab]; exact hrange ▸ ⟨⟨b, hb⟩, rfl⟩

/-- Canonical partial section of `M.momentumE` supported on `χ.edgeRep e`. -/
noncomputable def edgePartialSection (e : Γ.E) : PartialSection M.momentumE where
  dom := M.momentumE '' χ.edgeRep e
  toFun a := a.2.choose; proj_apply a := a.2.choose_spec.2

@[simp] theorem edgePartialSection_dom (e : Γ.E) :
    (χ.edgePartialSection M e).dom = M.momentumE '' χ.edgeRep e := rfl
@[simp] theorem edgePartialSection_range (hSec : χ.IsSectionRep M) (e : Γ.E) :
    (χ.edgePartialSection M e).range = χ.edgeRep e :=
  Set.ext fun ε ↦ ⟨fun ⟨a, h⟩ ↦ h ▸ a.2.choose_spec.1, fun hε ↦
    let a : (χ.edgePartialSection M e).dom := ⟨M.momentumE ε, ε, hε, rfl⟩
    ⟨a, hSec.injOn_edge e a.2.choose_spec.1 hε a.2.choose_spec.2⟩⟩

/-- Induced edge subgroupoid `G_{χ, e} ≤ G` (`\label{eq:chie}`, eq. (5.4)). -/
def inducedEdgeSubgroupoid (hSec : χ.IsSectionRep M) (e : Γ.E) : Subgroupoid G where
  arrows a b :=
    {g : a ⟶ b | ∃ ε ∈ χ.edgeRep e, ∃ hε : M.vertexAction.momentum (F.src ε) = a,
      M.smulE g ε hε ∈ χ.edgeRep e}
  inv := fun {_ _ g} ⟨ε, hε_mem, hε_mom, hsmul⟩ ↦
    ⟨M.smulE g ε hε_mom, hsmul, M.momentum_smulE g ε hε_mom,
      (M.groupoidInv_smulE_smulE g ε hε_mom).symm ▸ hε_mem⟩
  mul := fun {_ _ _ g₁} ⟨ε₁, hε₁_mem, hε₁_mom, hsmul₁⟩ {g₂} ⟨ε₂, hε₂_mem, hε₂_mom, hsmul₂⟩ ↦ by
    have hμ_eq := hSec.injOn_edge e hsmul₁ hε₂_mem
      ((M.momentumE_smulE g₁ ε₁ hε₁_mom).trans hε₂_mom.symm)
    refine ⟨ε₁, hε₁_mem, hε₁_mom, ?_⟩; rw [M.comp_smulE]
    rwa [M.smulE_congr (g' := g₂) rfl rfl (by simp) hμ_eq _ hε₂_mom]

@[simp, grind =] theorem mem_inducedEdgeSubgroupoid_arrows_iff
    (hSec : χ.IsSectionRep M) (e : Γ.E) {a b : G} {g : a ⟶ b} :
    g ∈ (χ.inducedEdgeSubgroupoid M hSec e).arrows a b ↔
      ∃ ε ∈ χ.edgeRep e, ∃ hε : M.vertexAction.momentum (F.src ε) = a,
        M.smulE g ε hε ∈ χ.edgeRep e := Iff.rfl

theorem inducedEdgeSubgroupoid_le_src (hSec : χ.IsSectionRep M) (e : Γ.E) :
    χ.inducedEdgeSubgroupoid M hSec e ≤ χ.inducedVertexSubgroupoid M hSec (Γ.src e) := by
  rw [Subgroupoid.le_iff]
  rintro a b g ⟨ε, ⟨_, hsrc, _⟩, hε_mom, _, hsmul_src, _⟩
  exact ⟨F.src ε, hsrc, hε_mom, (M.src_smulE g ε hε_mom) ▸ hsmul_src⟩

theorem inducedEdgeSubgroupoid_le_tgt (hSec : χ.IsSectionRep M) (e : Γ.E) :
    χ.inducedEdgeSubgroupoid M hSec e ≤ χ.inducedVertexSubgroupoid M hSec (Γ.tgt e) := by
  rw [Subgroupoid.le_iff]
  rintro a b g ⟨ε, ⟨_, _, htgt⟩, hε_mom, _, _, hsmul_tgt⟩
  exact ⟨F.tgt ε, htgt, (M.momentum_src_eq_tgt ε).symm.trans hε_mom,
    (M.tgt_smulE g ε hε_mom) ▸ hsmul_tgt⟩

end InducedSubgroupoids
end Representation
end Representation
end GraphOfPartialIsos

end Papers.arxiv_2107_09576

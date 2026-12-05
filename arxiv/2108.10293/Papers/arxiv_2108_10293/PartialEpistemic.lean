module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Goubault, Jérémy Ledent, Sergio
   Rajsbaum, "A Simplicial Model for $KB4_n$: Epistemic Logic with Agents that May Die",
   arXiv:2108.10293 (v3), https://arxiv.org/abs/2108.10293. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.NeighborhoodModal.Semantics
public import Mathlib.Basic.Rel
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence

import Mathlib.Data.Set.Basic

/-!
# Kripke Frames, Partial Epistemic Frames, and Saturated Morphisms

Partial equivalence relations (PERs), Kripke frames, epistemic frames, proper epistemic frames
($\mathsf{EFrame}^{\mathrm{proper}}_A$), partial epistemic frames ($\mathsf{KPER}_A$), proper
partial epistemic frames ($\mathsf{KPER}^{\mathrm{proper}}_A$), saturation $\mathsf{sat}_U(w)$,
multi-valued saturated morphisms, Proposition 14 (`prop:singleton`), and the full faithful
embedding of $\mathsf{EFrame}^{\mathrm{proper}}_A$ into $\mathsf{KPER}^{\mathrm{proper}}_A$.

## Main declarations

- `Papers.arxiv_2108_10293.IsPER`, `Papers.arxiv_2108_10293.perDom`: partial equivalence
  relations and their domain of reflexivity.
- `Papers.arxiv_2108_10293.KripkeFrame`, `Papers.arxiv_2108_10293.EpistemicFrame`,
  `Papers.arxiv_2108_10293.ProperEFrame`: standard relational Kripke frames and proper
  epistemic frames over `A`.
- `Papers.arxiv_2108_10293.PartialEpistemicFrame`,
  `Papers.arxiv_2108_10293.ProperPEFrame`: partial epistemic frames ($\mathsf{KPER}_A$) and
  proper partial epistemic frames ($\mathsf{KPER}^{\mathrm{proper}}_A$).
- `Papers.arxiv_2108_10293.PartialEpistemicFrame.sat`,
  `Papers.arxiv_2108_10293.PartialEpistemicFrame.Hom`: saturation operator and morphisms of
  partial epistemic frames.
- `Papers.arxiv_2108_10293.PartialEpistemicFrame.Hom.alive_subset`,
  `Papers.arxiv_2108_10293.PartialEpistemicFrame.Hom.eq_singleton_of_isProper_of_alive_eq`:
  Proposition 14 (`\label{prop:singleton}`).
- `Papers.arxiv_2108_10293.properEFrameToProperPEFrame`: full faithful embedding of
  $\mathsf{EFrame}^{\mathrm{proper}}_A$ into $\mathsf{KPER}^{\mathrm{proper}}_A$.

## Source correspondence

- `stacs22-arxiv.tex` (`\label{def:kripkeframe}`,
  `\label{def:kripkeframemor}`, `\label{sec:KPER}`, `\label{def:KPERmor}`,
  `\label{prop:singleton}`, `arXiv:2108.10293v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_10293

open CategoryTheory

universe u v

/-! ### Partial Equivalence Relations -/

section PER

variable {X : Type*}

/-- A *Partial Equivalence Relation (PER)* on `X` is a symmetric and transitive binary relation. -/
def IsPER (R : SetRel X X) : Prop :=
  R.IsSymm ∧ R.IsTrans

lemma isPER_def (R : SetRel X X) : IsPER R = (R.IsSymm ∧ R.IsTrans) := (rfl)

@[simp]
theorem isPER_iff {R : SetRel X X} : IsPER R ↔ R.IsSymm ∧ R.IsTrans := Iff.rfl

/-- The domain of a PER `R`: elements related to themselves. -/
def perDom (R : SetRel X X) : Set X := { x : X | (x, x) ∈ R }

lemma perDom_def (R : SetRel X X) : perDom R = { x : X | (x, x) ∈ R } := (rfl)

@[simp]
theorem mem_perDom_iff {R : SetRel X X} {x : X} : x ∈ perDom R ↔ (x, x) ∈ R := Iff.rfl

/-- Any element related on the left or right in a PER belongs to `perDom R`. -/
theorem mem_perDom_left_of_rel {R : SetRel X X} (hR : IsPER R) {x y : X}
    (hxy : (x, y) ∈ R) : x ∈ perDom R := by
  have : R.IsSymm := hR.1
  have : R.IsTrans := hR.2
  exact R.trans hxy (R.symm hxy)

/-- Any element related on the right in a PER belongs to `perDom R`. -/
theorem mem_perDom_right_of_rel {R : SetRel X X} (hR : IsPER R) {x y : X}
    (hxy : (x, y) ∈ R) : y ∈ perDom R := by
  have : R.IsSymm := hR.1
  exact mem_perDom_left_of_rel hR (R.symm hxy)

/-- A PER restricts to an `Equivalence` on its domain `perDom R`. -/
theorem equivalence_on_perDom {R : SetRel X X} (hR : IsPER R) :
    Equivalence (fun x y : perDom R ↦ (x.1, y.1) ∈ R) where
  refl x := x.2
  symm := by
    have : R.IsSymm := hR.1
    intro _ _ h; exact R.symm h
  trans := by
    have : R.IsTrans := hR.2
    intro _ _ _ h₁ h₂; exact R.trans h₁ h₂

/-- A PER is empty outside its domain. -/
theorem not_rel_of_notMem_perDom {R : SetRel X X} (hR : IsPER R) {x : X}
    (hx : x ∉ perDom R) (y : X) : (x, y) ∉ R ∧ (y, x) ∉ R :=
  ⟨fun h ↦ hx (mem_perDom_left_of_rel hR h), fun h ↦ hx (mem_perDom_right_of_rel hR h)⟩

end PER

/-! ### Kripke Frames and Epistemic Frames -/

/-- A Kripke frame over an agent type `A` consists of a type of worlds `World` together with an
`A`-indexed family of accessibility relations. Unlike `MultiModal.KripkeFrame`, `World` may be
empty so the empty simplicial complex has a counterpart. -/
structure KripkeFrame (A : Type u) : Type (max u (v + 1)) where
  /-- Type of possible worlds. -/
  World : Type v
  /-- Family of `a`-accessibility relations for `a : A`. -/
  rel : A → SetRel World World

namespace KripkeFrame

variable {A : Type u}

/-- Embed a nonempty `KripkeFrame` into `MultiModal.KripkeFrame A`. -/
@[expose] def toMultiModal (M : KripkeFrame.{u, v} A) [hne : Nonempty M.World] :
    MultiModal.KripkeFrame.{u, v} A where
  World := M.World
  nonempty := hne
  rel := M.rel

@[simp]
theorem toMultiModal_world (M : KripkeFrame.{u, v} A) [Nonempty M.World] :
    M.toMultiModal.World = M.World := (rfl)

@[simp]
theorem toMultiModal_rel (M : KripkeFrame.{u, v} A) [Nonempty M.World] :
    M.toMultiModal.rel = M.rel := (rfl)

/-- Construct a `KripkeFrame` from a `MultiModal.KripkeFrame`. -/
@[expose] def ofMultiModal (M : MultiModal.KripkeFrame.{u, v} A) : KripkeFrame.{u, v} A where
  World := M.World
  rel := M.rel

/-- A morphism of Kripke frames is a world map preserving every accessibility relation. -/
@[ext]
structure Hom (M N : KripkeFrame.{u, v} A) : Type v where
  /-- Underlying map on worlds. -/
  toFun : M.World → N.World
  /-- Preservation of `a`-accessibility for every `a : A`. -/
  map_rel' : ∀ (a : A) {u v : M.World}, (u, v) ∈ M.rel a → (toFun u, toFun v) ∈ N.rel a

instance (M N : KripkeFrame.{u, v} A) : CoeFun (Hom M N) (fun _ ↦ M.World → N.World) where
  coe := Hom.toFun

@[simp]
theorem Hom.coe_mk {M N : KripkeFrame.{u, v} A} (f : M.World → N.World) (hf) :
    ⇑(Hom.mk f hf : Hom M N) = f := (rfl)

@[simp]
theorem Hom.map_rel {M N : KripkeFrame.{u, v} A} (f : Hom M N) (a : A) {u v : M.World}
    (h : (u, v) ∈ M.rel a) : (f u, f v) ∈ N.rel a :=
  f.map_rel' a h

/-- Category structure on Kripke frames over `A`. -/
instance instCategoryKripkeFrame :
    Category.{v, max u (v + 1)} (KripkeFrame.{u, v} A) where
  Hom M N := Hom M N
  id M := ⟨_root_.id, fun _ _ _ h ↦ h⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun a _ _ h ↦ g.map_rel' a (f.map_rel' a h)⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Extensionality for morphisms of Kripke frames. -/
theorem hom_ext {M N : KripkeFrame.{u, v} A} {f g : M ⟶ N} (h : f.toFun = g.toFun) : f = g :=
  Hom.ext h

@[simp]
theorem hom_id_toFun (M : KripkeFrame.{u, v} A) (w : M.World) :
    (𝟙 M : M ⟶ M).toFun w = w := (rfl)

@[simp]
theorem hom_comp_toFun {M N P : KripkeFrame.{u, v} A} (f : M ⟶ N) (g : N ⟶ P) (w : M.World) :
    (f ≫ g).toFun w = g.toFun (f.toFun w) := (rfl)

/-- Preservation of `rel a` along a categorical morphism `f : M ⟶ N`. -/
theorem hom_map_rel {M N : KripkeFrame.{u, v} A} (f : M ⟶ N) (a : A) {u v : M.World}
    (h : (u, v) ∈ M.rel a) : (f.toFun u, f.toFun v) ∈ N.rel a :=
  f.map_rel' a h

/-- An epistemic frame is a Kripke frame where every `rel a` is an equivalence relation. -/
def IsEpistemic (M : KripkeFrame.{u, v} A) : Prop :=
  ∀ a : A, Equivalence (fun u v : M.World ↦ (u, v) ∈ M.rel a)

lemma isEpistemic_def (M : KripkeFrame.{u, v} A) :
    IsEpistemic M = ∀ a : A, Equivalence (fun u v : M.World ↦ (u, v) ∈ M.rel a) := (rfl)

theorem IsEpistemic.refl {M : KripkeFrame.{u, v} A} (hM : M.IsEpistemic) (a : A) (w : M.World) :
    (w, w) ∈ M.rel a :=
  (hM a).refl w

theorem IsEpistemic.symm {M : KripkeFrame.{u, v} A} (hM : M.IsEpistemic) {a : A}
    {u v : M.World} (h : (u, v) ∈ M.rel a) : (v, u) ∈ M.rel a :=
  (hM a).symm h

theorem IsEpistemic.trans {M : KripkeFrame.{u, v} A} (hM : M.IsEpistemic) {a : A}
    {u v w : M.World} (h₁ : (u, v) ∈ M.rel a) (h₂ : (v, w) ∈ M.rel a) :
    (u, w) ∈ M.rel a :=
  (hM a).trans h₁ h₂

/-- An epistemic frame is proper when distinct worlds are distinguished by at least one agent. -/
def IsProperEpistemic (M : KripkeFrame.{u, v} A) : Prop :=
  IsEpistemic M ∧ ∀ w w' : M.World, w ≠ w' → ∃ a : A, (w, w') ∉ M.rel a

lemma isProperEpistemic_def (M : KripkeFrame.{u, v} A) :
    IsProperEpistemic M =
      (IsEpistemic M ∧ ∀ w w' : M.World, w ≠ w' → ∃ a : A, (w, w') ∉ M.rel a) := (rfl)

theorem IsProperEpistemic.isEpistemic {M : KripkeFrame.{u, v} A} (hM : M.IsProperEpistemic) :
    M.IsEpistemic :=
  hM.1

theorem IsProperEpistemic.distinguish {M : KripkeFrame.{u, v} A} (hM : M.IsProperEpistemic)
    {w w' : M.World} (hne : w ≠ w') : ∃ a : A, (w, w') ∉ M.rel a :=
  hM.2 w w' hne

end KripkeFrame

/-- Object property of proper epistemic frames inside `KripkeFrame A`. -/
@[expose] def properEFrameProperty (A : Type u) : ObjectProperty (KripkeFrame.{u, v} A) :=
  fun M ↦ M.IsProperEpistemic

/-- The category $\mathsf{EFrame}^{\mathrm{proper}}_A$ of proper epistemic frames over `A`. -/
abbrev ProperEFrame (A : Type u) : Type (max u (v + 1)) :=
  (properEFrameProperty.{u, v} A).FullSubcategory

/-! ### Partial Epistemic Frames ($\mathsf{KPER}_A$) -/

/-- A *partial epistemic frame* over `A` is a Kripke frame whose accessibility relations are all
partial equivalence relations (symmetric and transitive). -/
structure PartialEpistemicFrame (A : Type u) : Type (max u (v + 1)) where
  /-- Type of possible worlds. -/
  World : Type v
  /-- Family of partial equivalence relations indexed by `A`. -/
  rel : A → SetRel World World
  /-- Each accessibility relation is symmetric. -/
  isSymm_rel : ∀ a : A, (rel a).IsSymm
  /-- Each accessibility relation is transitive. -/
  isTrans_rel : ∀ a : A, (rel a).IsTrans

namespace PartialEpistemicFrame

variable {A : Type u}

/-- Underlying `KripkeFrame` of a `PartialEpistemicFrame`. -/
def toKripkeFrame (M : PartialEpistemicFrame.{u, v} A) : KripkeFrame.{u, v} A where
  World := M.World
  rel := M.rel

/-- Each `M.rel a` is a partial equivalence relation. -/
theorem isPER_rel (M : PartialEpistemicFrame.{u, v} A) (a : A) : IsPER (M.rel a) :=
  ⟨M.isSymm_rel a, M.isTrans_rel a⟩

/-- Symmetry of `M.rel a`. -/
theorem rel_symm (M : PartialEpistemicFrame.{u, v} A) {a : A} {u v : M.World}
    (h : (u, v) ∈ M.rel a) : (v, u) ∈ M.rel a :=
  (M.isSymm_rel a).symm u v h

/-- Transitivity of `M.rel a`. -/
theorem rel_trans (M : PartialEpistemicFrame.{u, v} A) {a : A} {u v w : M.World}
    (h₁ : (u, v) ∈ M.rel a) (h₂ : (v, w) ∈ M.rel a) : (u, w) ∈ M.rel a :=
  (M.isTrans_rel a).trans u v w h₁ h₂

/-- Reflexivity at endpoints: if `(u, v) ∈ M.rel a`, then `(u, u) ∈ M.rel a`. -/
theorem rel_refl_left (M : PartialEpistemicFrame.{u, v} A) {a : A} {u v : M.World}
    (h : (u, v) ∈ M.rel a) : (u, u) ∈ M.rel a :=
  mem_perDom_left_of_rel (M.isPER_rel a) h

/-- Reflexivity at endpoints: if `(u, v) ∈ M.rel a`, then `(v, v) ∈ M.rel a`. -/
theorem rel_refl_right (M : PartialEpistemicFrame.{u, v} A) {a : A} {u v : M.World}
    (h : (u, v) ∈ M.rel a) : (v, v) ∈ M.rel a :=
  mem_perDom_right_of_rel (M.isPER_rel a) h

/-- The set $\overline{w}$ of agents alive in world `w`. -/
def alive (M : PartialEpistemicFrame.{u, v} A) (w : M.World) : Set A :=
  { a : A | (w, w) ∈ M.rel a }

lemma alive_def (M : PartialEpistemicFrame.{u, v} A) (w : M.World) :
    M.alive w = { a : A | (w, w) ∈ M.rel a } := (rfl)

@[simp]
theorem mem_alive_iff (M : PartialEpistemicFrame.{u, v} A) {w : M.World} {a : A} :
    a ∈ M.alive w ↔ (w, w) ∈ M.rel a := Iff.rfl

/-- The set $\underline{w}$ of agents dead in world `w` (the complement of `alive`). -/
def dead (M : PartialEpistemicFrame.{u, v} A) (w : M.World) : Set A :=
  (M.alive w)ᶜ

lemma dead_def (M : PartialEpistemicFrame.{u, v} A) (w : M.World) :
    M.dead w = (M.alive w)ᶜ := (rfl)

@[simp]
theorem mem_dead_iff (M : PartialEpistemicFrame.{u, v} A) {w : M.World} {a : A} :
    a ∈ M.dead w ↔ (w, w) ∉ M.rel a := Iff.rfl

/-- The equivalence class `[w]_a` of a world `w` with respect to `M.rel a`. -/
def equivClass (M : PartialEpistemicFrame.{u, v} A) (a : A) (w : M.World) : Set M.World :=
  { w' : M.World | (w, w') ∈ M.rel a }

lemma equivClass_def (M : PartialEpistemicFrame.{u, v} A) (a : A) (w : M.World) :
    M.equivClass a w = { w' : M.World | (w, w') ∈ M.rel a } := (rfl)

@[simp]
theorem mem_equivClass_iff (M : PartialEpistemicFrame.{u, v} A) {a : A} {w w' : M.World} :
    w' ∈ M.equivClass a w ↔ (w, w') ∈ M.rel a := Iff.rfl

/-- Two worlds related by `M.rel a` have identical `a`-equivalence classes. -/
theorem equivClass_eq_of_rel (M : PartialEpistemicFrame.{u, v} A) {a : A} {u v : M.World}
    (h : (u, v) ∈ M.rel a) : M.equivClass a u = M.equivClass a v := by
  ext w
  exact ⟨fun huw ↦ M.rel_trans (M.rel_symm h) huw, fun hvw ↦ M.rel_trans h hvw⟩

/-- Conversely, if `a` is alive in `u` and `[u]_a = [v]_a`, then `(u, v) ∈ M.rel a`. -/
theorem rel_of_mem_alive_of_equivClass_eq (M : PartialEpistemicFrame.{u, v} A) {a : A}
    {u v : M.World} (hu : a ∈ M.alive u) (heq : M.equivClass a u = M.equivClass a v) :
    (u, v) ∈ M.rel a := by
  have hmem : u ∈ M.equivClass a v := by
    rw [← heq]
    exact hu
  exact M.rel_symm hmem

/-- A partial epistemic frame is *proper* if for all worlds `w, w'`, there exists an agent `a` alive
in `w` that distinguishes `w` and `w'` whenever `w ≠ w'`. -/
def IsProper (M : PartialEpistemicFrame.{u, v} A) : Prop :=
  ∀ w w' : M.World, ∃ a : A, a ∈ M.alive w ∧ (w ≠ w' → (w, w') ∉ M.rel a)

lemma isProper_def (M : PartialEpistemicFrame.{u, v} A) :
    M.IsProper = ∀ w w' : M.World, ∃ a : A, a ∈ M.alive w ∧ (w ≠ w' → (w, w') ∉ M.rel a) := (rfl)

/-- Every world in a proper partial epistemic frame has at least one alive agent. -/
theorem exists_alive_of_isProper {M : PartialEpistemicFrame.{u, v} A} (hM : M.IsProper)
    (w : M.World) : ∃ a : A, a ∈ M.alive w := by
  obtain ⟨a, ha, -⟩ := hM w w
  exact ⟨a, ha⟩

/-- Symmetric properness: in a proper frame, for distinct worlds `w ≠ w'`, there is also an agent
alive in `w'` distinguishing `w` and `w'`. -/
theorem isProper_symm {M : PartialEpistemicFrame.{u, v} A} (hM : M.IsProper) {w w' : M.World}
    (hne : w ≠ w') : ∃ a : A, a ∈ M.alive w' ∧ (w, w') ∉ M.rel a := by
  obtain ⟨a, ha, hdist⟩ := hM w' w
  exact ⟨a, ha, fun h ↦ hdist hne.symm (M.rel_symm h)⟩

/-- The `U`-saturation $\mathsf{sat}_U(w) = \{w' \mid \forall a \in U,\, w \sim_a w'\}$ in `M`. -/
def sat (M : PartialEpistemicFrame.{u, v} A) (U : Set A) (w : M.World) : Set M.World :=
  { w' : M.World | ∀ a ∈ U, (w, w') ∈ M.rel a }

lemma sat_def (M : PartialEpistemicFrame.{u, v} A) (U : Set A) (w : M.World) :
    M.sat U w = { w' : M.World | ∀ a ∈ U, (w, w') ∈ M.rel a } := (rfl)

@[simp]
theorem mem_sat_iff (M : PartialEpistemicFrame.{u, v} A) {U : Set A} {w w' : M.World} :
    w' ∈ M.sat U w ↔ ∀ a ∈ U, (w, w') ∈ M.rel a := Iff.rfl

/-- Saturation is invariant under replacing `u'` by any world `v'` in `M.sat U u'`. -/
theorem sat_eq_of_mem_sat (M : PartialEpistemicFrame.{u, v} A) {U : Set A} {u' v' : M.World}
    (hv' : v' ∈ M.sat U u') : M.sat U u' = M.sat U v' := by
  ext w'
  exact ⟨fun hw' a ha ↦ M.rel_trans (M.rel_symm (hv' a ha)) (hw' a ha),
    fun hw' a ha ↦ M.rel_trans (hv' a ha) (hw' a ha)⟩

/-- In a proper frame, the saturation of a world `w` with respect to `M.alive w` is `{w}`. -/
theorem sat_alive_eq_singleton {M : PartialEpistemicFrame.{u, v} A} (hM : M.IsProper)
    (w : M.World) : M.sat (M.alive w) w = {w} := by
  ext w'
  refine ⟨fun h ↦ ?_, fun h a ha ↦ ?_⟩
  · by_contra hne
    obtain ⟨a, ha, hdist⟩ := hM w w'
    exact hdist (fun heq ↦ hne heq.symm) (h a ha)
  · rw [Set.mem_singleton_iff] at h
    subst h
    exact ha

/-! ### Morphisms of Partial Epistemic Frames -/

/-- A morphism of partial epistemic frames `f : M → N` is a set-valued map `M.World → Set N.World`
preserving every accessibility relation and satisfying the saturation condition. -/
@[ext]
structure Hom (M N : PartialEpistemicFrame.{u, v} A) : Type v where
  /-- Underlying set-valued map sending each world of `M` to a set of worlds of `N`. -/
  toFun : M.World → Set N.World
  /-- Preservation of `rel a`: related worlds map to completely related sets of worlds. -/
  map_rel' : ∀ (a : A) {u v : M.World}, (u, v) ∈ M.rel a →
    ∀ {u' v' : N.World}, u' ∈ toFun u → v' ∈ toFun v → (u', v') ∈ N.rel a
  /-- Saturation: `toFun u` equals `N.sat (M.alive u) u'` for some `u' ∈ toFun u`. -/
  saturated' : ∀ u : M.World, ∃ u' ∈ toFun u, toFun u = N.sat (M.alive u) u'

namespace Hom

variable {M N P Q : PartialEpistemicFrame.{u, v} A}

instance : CoeFun (Hom M N) (fun _ ↦ M.World → Set N.World) where
  coe := Hom.toFun

@[simp]
theorem coe_mk (f : M.World → Set N.World) (hr hs) :
    ⇑(Hom.mk f hr hs : Hom M N) = f := (rfl)

/-- Preservation of `rel a` along a morphism of partial epistemic frames. -/
theorem map_rel (f : Hom M N) (a : A) {u v : M.World} (h : (u, v) ∈ M.rel a)
    {u' v' : N.World} (hu' : u' ∈ f u) (hv' : v' ∈ f v) : (u', v') ∈ N.rel a :=
  f.map_rel' a h hu' hv'

/-- Every image `f u` of a world is nonempty. -/
theorem nonempty (f : Hom M N) (u : M.World) : (f u).Nonempty := by
  obtain ⟨u', hu', -⟩ := f.saturated' u
  exact ⟨u', hu'⟩

/-- Saturation holds with respect to *any* world `u' ∈ f u`. -/
theorem eq_sat_of_mem (f : Hom M N) {u : M.World} {u' : N.World} (hu' : u' ∈ f u) :
    f u = N.sat (M.alive u) u' := by
  obtain ⟨u₀, -, hsat⟩ := f.saturated' u
  rw [hsat] at hu' ⊢
  exact N.sat_eq_of_mem_sat hu'

/-- Any two elements in `f u` are `N.rel a`-related for every `a ∈ M.alive u`. -/
theorem rel_of_mem (f : Hom M N) {u : M.World} {a : A} (ha : a ∈ M.alive u)
    {u' v' : N.World} (hu' : u' ∈ f u) (hv' : v' ∈ f u) : (u', v') ∈ N.rel a :=
  f.map_rel a ha hu' hv'

/-- Proposition 14 (`\label{prop:singleton}`), part 1: for all `u` and `u' ∈ f u`,
`M.alive u ⊆ N.alive u'`. -/
theorem alive_subset (f : Hom M N) {u : M.World} {u' : N.World} (hu' : u' ∈ f u) :
    M.alive u ⊆ N.alive u' := by
  intro a ha
  exact f.map_rel a ha hu' hu'

/-- Proposition 14 (`\label{prop:singleton}`), part 2: if `N` is proper and
`M.alive u = N.alive u'` for `u' ∈ f u`, then `f u = {u'}`. -/
theorem eq_singleton_of_isProper_of_alive_eq (f : Hom M N) (hN : N.IsProper)
    {u : M.World} {u' : N.World} (hu' : u' ∈ f u) (heq : M.alive u = N.alive u') :
    f u = {u'} := by
  rw [f.eq_sat_of_mem hu', heq]
  exact N.sat_alive_eq_singleton hN u'

/-- Identity morphism of partial epistemic frames: `u ↦ M.sat (M.alive u) u`. -/
def id (M : PartialEpistemicFrame.{u, v} A) : Hom M M where
  toFun u := M.sat (M.alive u) u
  map_rel' a _ _ huv u' v' hu' hv' := by
    have hau : a ∈ M.alive _ := M.rel_refl_left huv
    have hav : a ∈ M.alive _ := M.rel_refl_right huv
    exact M.rel_trans (M.rel_symm (hu' a hau)) (M.rel_trans huv (hv' a hav))
  saturated' u := ⟨u, fun _ ha ↦ ha, rfl⟩

@[simp]
theorem id_apply (M : PartialEpistemicFrame.{u, v} A) (u : M.World) :
    id M u = M.sat (M.alive u) u := (rfl)

/-- On a proper frame, the identity morphism is the singleton map `u ↦ {u}`. -/
theorem id_apply_of_isProper {M : PartialEpistemicFrame.{u, v} A} (hM : M.IsProper)
    (u : M.World) : id M u = {u} :=
  M.sat_alive_eq_singleton hM u

/-- Composition of morphisms of partial epistemic frames, independent of the choice of intermediate
worlds `v ∈ f u` and `w ∈ g v`. -/
def comp (g : Hom N P) (f : Hom M N) : Hom M P where
  toFun u := { w' : P.World | ∃ v ∈ f u, ∃ w ∈ g v, w' ∈ P.sat (M.alive u) w }
  map_rel' a u₁ u₂ hu₁₂ u' v' hu' hv' := by
    rcases hu' with ⟨v₁, hv₁, w₁, hw₁, hw₁'⟩
    rcases hv' with ⟨v₂, hv₂, w₂, hw₂, hw₂'⟩
    have hau₁ : a ∈ M.alive u₁ := M.rel_refl_left hu₁₂
    have hau₂ : a ∈ M.alive u₂ := M.rel_refl_right hu₁₂
    have h₁ := hw₁' a hau₁
    have h₂ := hw₂' a hau₂
    have hvw := g.map_rel a (f.map_rel a hu₁₂ hv₁ hv₂) hw₁ hw₂
    exact P.rel_trans (P.rel_symm h₁) (P.rel_trans hvw h₂)
  saturated' u := by
    obtain ⟨v, hv⟩ := f.nonempty u
    obtain ⟨w, hw⟩ := g.nonempty v
    have hwa : w ∈ P.sat (M.alive u) w := by
      intro a ha
      exact g.alive_subset hw (f.alive_subset hv ha)
    refine ⟨w, ⟨v, hv, w, hw, hwa⟩, ?_⟩
    ext w'
    refine ⟨?_, fun hw' ↦ ⟨v, hv, w, hw, hw'⟩⟩
    rintro ⟨v', hv', w₀, hw₀, hw₀'⟩
    have hvv' : ∀ a ∈ M.alive u, (v, v') ∈ N.rel a := fun a ha ↦ f.rel_of_mem ha hv hv'
    have hww₀ : ∀ a ∈ M.alive u, (w, w₀) ∈ P.rel a :=
      fun a ha ↦ g.map_rel a (hvv' a ha) hw hw₀
    intro a ha
    exact P.rel_trans (hww₀ a ha) (hw₀' a ha)

/-- Well-defined characterization of `(comp g f) u` for *any* `v ∈ f u` and `w ∈ g v`. -/
theorem comp_eq_sat (g : Hom N P) (f : Hom M N) {u : M.World} {v : N.World} {w : P.World}
    (hv : v ∈ f u) (hw : w ∈ g v) :
    comp g f u = P.sat (M.alive u) w := by
  ext w'
  refine ⟨?_, fun hw' ↦ ⟨v, hv, w, hw, hw'⟩⟩
  rintro ⟨v', hv', w₀, hw₀, hw₀'⟩ a ha
  have hvv' : (v, v') ∈ N.rel a := f.rel_of_mem ha hv hv'
  have hww₀ : (w, w₀) ∈ P.rel a := g.map_rel a hvv' hw hw₀
  exact P.rel_trans hww₀ (hw₀' a ha)

end Hom

/-- Category structure $\mathsf{KPER}_A$ on partial epistemic frames over `A`. -/
instance instCategoryPartialEpistemicFrame :
    Category.{v, max u (v + 1)} (PartialEpistemicFrame.{u, v} A) where
  Hom M N := Hom M N
  id M := Hom.id M
  comp f g := Hom.comp g f
  id_comp {M N} f := by
    ext u w'
    obtain ⟨v, hv⟩ := f.nonempty u
    have hu : u ∈ (Hom.id M) u := fun _ ha ↦ ha
    change w' ∈ (Hom.comp f (Hom.id M)) u ↔ w' ∈ f u
    rw [Hom.comp_eq_sat f (Hom.id M) hu hv, ← f.eq_sat_of_mem hv]
  comp_id {M N} f := by
    ext u w'
    obtain ⟨v, hv⟩ := f.nonempty u
    have hv' : v ∈ (Hom.id N) v := fun _ ha ↦ ha
    change w' ∈ (Hom.comp (Hom.id N) f) u ↔ w' ∈ f u
    rw [Hom.comp_eq_sat (Hom.id N) f hv hv', ← f.eq_sat_of_mem hv]
  assoc {M N P Q} f g h := by
    ext u w'
    obtain ⟨v, hv⟩ := f.nonempty u
    obtain ⟨w, hw⟩ := g.nonempty v
    obtain ⟨z, hz⟩ := h.nonempty w
    have hgf : w ∈ (Hom.comp g f) u := by
      rw [Hom.comp_eq_sat g f hv hw]
      exact fun a ha ↦ g.alive_subset hw (f.alive_subset hv ha)
    have hhg : z ∈ (Hom.comp h g) v := by
      rw [Hom.comp_eq_sat h g hw hz]
      exact fun a ha ↦ h.alive_subset hz (g.alive_subset hw ha)
    change w' ∈ (Hom.comp h (Hom.comp g f)) u ↔ w' ∈ (Hom.comp (Hom.comp h g) f) u
    rw [Hom.comp_eq_sat h (Hom.comp g f) hgf hz, Hom.comp_eq_sat (Hom.comp h g) f hv hhg]

/-- Extensionality for morphisms in `PartialEpistemicFrame A`. -/
theorem hom_ext {M N : PartialEpistemicFrame.{u, v} A} {f g : M ⟶ N}
    (h : f.toFun = g.toFun) : f = g :=
  Hom.ext h

@[simp]
theorem hom_id_toFun (M : PartialEpistemicFrame.{u, v} A) (u : M.World) :
    (𝟙 M : M ⟶ M).toFun u = M.sat (M.alive u) u := (rfl)

/-- Well-defined characterization of `(f ≫ g).toFun u` for any `v ∈ f.toFun u` and
`w ∈ g.toFun v`. -/
theorem hom_comp_toFun_eq_sat {M N P : PartialEpistemicFrame.{u, v} A}
    (f : M ⟶ N) (g : N ⟶ P) {u : M.World} {v : N.World} {w : P.World}
    (hv : v ∈ f.toFun u) (hw : w ∈ g.toFun v) :
    (f ≫ g).toFun u = P.sat (M.alive u) w :=
  Hom.comp_eq_sat g f hv hw

/-- Object property picking out proper partial epistemic frames. -/
@[expose] def properPEFrameProperty (A : Type u) :
    ObjectProperty (PartialEpistemicFrame.{u, v} A) :=
  fun M ↦ M.IsProper

/-- The full subcategory $\mathsf{KPER}^{\mathrm{proper}}_A$ of proper partial epistemic frames. -/
abbrev ProperPEFrame (A : Type u) : Type (max u (v + 1)) :=
  (properPEFrameProperty.{u, v} A).FullSubcategory

/-- In `ProperPEFrame A`, the identity morphism sends each world `u` to `{u}`. -/
theorem properPEFrame_id_toFun (M : ProperPEFrame.{u, v} A) (u : M.obj.World) :
    (𝟙 M : M ⟶ M).hom.toFun u = {u} :=
  Hom.id_apply_of_isProper M.property u

/-- On `ProperPEFrame A`, composition `(f ≫ g).hom.toFun u` equals `P.sat (M.alive u) w` for
any `v ∈ f.hom.toFun u` and `w ∈ g.hom.toFun v`. -/
theorem properPEFrame_comp_toFun_eq_sat {M N P : ProperPEFrame.{u, v} A}
    (f : M ⟶ N) (g : N ⟶ P) {u : M.obj.World} {v : N.obj.World} {w : P.obj.World}
    (hv : v ∈ f.hom.toFun u) (hw : w ∈ g.hom.toFun v) :
    (f ≫ g).hom.toFun u = P.obj.sat (M.obj.alive u) w :=
  Hom.comp_eq_sat g.hom f.hom hv hw

/-- A proper partial epistemic frame has all agents alive in every world iff every `rel a` is
reflexive (when `A` is nonempty). -/
def IsAllAlive (M : PartialEpistemicFrame.{u, v} A) : Prop :=
  ∀ (w : M.World) (a : A), a ∈ M.alive w

lemma isAllAlive_def (M : PartialEpistemicFrame.{u, v} A) :
    M.IsAllAlive = ∀ (w : M.World) (a : A), a ∈ M.alive w := (rfl)

/-- If `M` is proper and all agents are alive in every world, its underlying `KripkeFrame` is a
proper epistemic frame. -/
theorem isProperEpistemic_toKripkeFrame {M : PartialEpistemicFrame.{u, v} A}
    (hprop : M.IsProper) (hall : M.IsAllAlive) : M.toKripkeFrame.IsProperEpistemic := by
  refine ⟨fun a ↦ ⟨fun w ↦ hall w a, fun h ↦ M.rel_symm h, fun h₁ h₂ ↦ M.rel_trans h₁ h₂⟩,
    fun w w' hne ↦ ?_⟩
  obtain ⟨a, -, hdist⟩ := hprop w w'
  exact ⟨a, hdist hne⟩

/-- Underlying partial epistemic frame of a proper epistemic frame. -/
@[expose] def ofProperEFrameObj (M : ProperEFrame.{u, v} A) :
    PartialEpistemicFrame.{u, v} A where
  World := M.obj.World
  rel := M.obj.rel
  isSymm_rel := fun _ ↦ ⟨fun _ _ h ↦ M.property.isEpistemic.symm h⟩
  isTrans_rel := fun _ ↦ ⟨fun _ _ _ h₁ h₂ ↦ M.property.isEpistemic.trans h₁ h₂⟩

/-- Properness of `ofProperEFrameObj M`. -/
theorem ofProperEFrame_isProper [Nonempty A] (M : ProperEFrame.{u, v} A) :
    (ofProperEFrameObj M).IsProper := fun w w' ↦ by
  by_cases heq : w = w'
  · obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨a, M.property.isEpistemic.refl a w, fun h ↦ absurd heq h⟩
  · obtain ⟨a, ha⟩ := M.property.distinguish heq
    exact ⟨a, M.property.isEpistemic.refl a w, fun _ ↦ ha⟩

/-- View a proper epistemic frame (over `[Nonempty A]`) as a proper partial epistemic frame. -/
@[expose] def ofProperEFrame [Nonempty A] (M : ProperEFrame.{u, v} A) :
    ProperPEFrame.{u, v} A where
  obj := ofProperEFrameObj M
  property := ofProperEFrame_isProper M

@[simp]
theorem ofProperEFrame_world [Nonempty A] (M : ProperEFrame.{u, v} A) :
    (ofProperEFrame M).obj.World = M.obj.World := (rfl)

@[simp]
theorem ofProperEFrame_isAllAlive [Nonempty A] (M : ProperEFrame.{u, v} A) :
    (ofProperEFrame M).obj.IsAllAlive := fun w a ↦ M.property.isEpistemic.refl a w

/-- Lift a `KripkeFrame.Hom` between proper epistemic frames to a morphism in
`ProperPEFrame A`. -/
def homOfProperEFrameHom [Nonempty A] {M N : ProperEFrame.{u, v} A} (f : M ⟶ N) :
    ofProperEFrame M ⟶ ofProperEFrame N :=
  ObjectProperty.homMk
    { toFun := fun u ↦ {(f.hom.toFun u : (ofProperEFrame N).obj.World)}
      map_rel' := fun a x y huv u' v' hu' hv' ↦ by
        change u' = f.hom.toFun x at hu'
        change v' = f.hom.toFun y at hv'
        subst hu' hv'
        exact KripkeFrame.hom_map_rel f.hom a huv
      saturated' := fun u ↦ by
        refine ⟨(f.hom.toFun u : (ofProperEFrame N).obj.World), Set.mem_singleton _, ?_⟩
        ext w'
        change w' = f.hom.toFun u ↔
          ∀ a ∈ (ofProperEFrame M).obj.alive u, (f.hom.toFun u, w') ∈ (ofProperEFrame N).obj.rel a
        refine ⟨fun hw' a _ ↦ hw' ▸ N.property.isEpistemic.refl a (f.hom.toFun u), fun hall ↦ ?_⟩
        by_contra hne
        obtain ⟨a, ha⟩ := N.property.distinguish (w := f.hom.toFun u) (w' := w')
          (fun heq ↦ hne heq.symm)
        exact ha (hall a (M.property.isEpistemic.refl a u)) }

@[simp]
theorem homOfProperEFrameHom_toFun [Nonempty A] {M N : ProperEFrame.{u, v} A}
    (f : M ⟶ N) (u : M.obj.World) :
    (homOfProperEFrameHom f).hom.toFun u = {(f.hom.toFun u : (ofProperEFrame N).obj.World)} :=
  (rfl)

/-- Full faithful embedding $\mathsf{EFrame}^{\mathrm{proper}}_A \hookrightarrow
\mathsf{KPER}^{\mathrm{proper}}_A$ (Section 3.1). -/
def properEFrameToProperPEFrame [Nonempty A] :
    ProperEFrame.{u, v} A ⥤ ProperPEFrame.{u, v} A where
  obj := ofProperEFrame
  map := homOfProperEFrameHom
  map_id M := by
    apply ObjectProperty.hom_ext
    apply hom_ext
    funext u
    ext w'
    rw [properPEFrame_id_toFun]
    change w' ∈ ({(𝟙 M : M ⟶ M).hom.toFun u} : Set M.obj.World) ↔ w' ∈ ({u} : Set M.obj.World)
    rfl
  map_comp {M N P} f g := by
    apply ObjectProperty.hom_ext
    apply hom_ext
    funext u
    ext w'
    have hf : (f.hom.toFun u : (ofProperEFrame N).obj.World) ∈
        (homOfProperEFrameHom f).hom.toFun u := Set.mem_singleton _
    have hg : (g.hom.toFun (f.hom.toFun u) : (ofProperEFrame P).obj.World) ∈
        (homOfProperEFrameHom g).hom.toFun (f.hom.toFun u) := Set.mem_singleton _
    have hcomp := properPEFrame_comp_toFun_eq_sat (homOfProperEFrameHom f)
      (homOfProperEFrameHom g) hf hg
    change w' = g.hom.toFun (f.hom.toFun u) ↔
      w' ∈ (homOfProperEFrameHom f ≫ homOfProperEFrameHom g).hom.toFun u
    rw [hcomp]
    change w' = g.hom.toFun (f.hom.toFun u) ↔
      ∀ a ∈ (ofProperEFrame M).obj.alive u,
        (g.hom.toFun (f.hom.toFun u), w') ∈ (ofProperEFrame P).obj.rel a
    constructor
    · rintro rfl a _
      exact P.property.isEpistemic.refl a _
    · intro hall
      by_contra hne
      obtain ⟨a, ha⟩ := P.property.distinguish (w := g.hom.toFun (f.hom.toFun u)) (w' := w')
        (fun heq ↦ hne heq.symm)
      exact ha (hall a (M.property.isEpistemic.refl a u))

/-- A morphism in `ProperPEFrame A` between two frames where all agents are alive is
single-valued at every world. -/
theorem exists_unique_of_isAllAlive {M N : ProperPEFrame.{u, v} A}
    (hM : M.obj.IsAllAlive) (hN : N.obj.IsAllAlive) (f : M ⟶ N) (u : M.obj.World) :
    ∃! u' : N.obj.World, u' ∈ f.hom.toFun u := by
  obtain ⟨u', hu'⟩ := f.hom.nonempty u
  have heq : M.obj.alive u = N.obj.alive u' := by
    ext a
    exact ⟨fun _ ↦ hN u' a, fun _ ↦ hM u a⟩
  have hsing := f.hom.eq_singleton_of_isProper_of_alive_eq N.property hu' heq
  refine ⟨u', hu', fun y hy ↦ ?_⟩
  rw [hsing, Set.mem_singleton_iff] at hy
  exact hy

/-- `properEFrameToProperPEFrame` is fully faithful: morphisms in `ProperPEFrame A` between
proper epistemic frames are just standard Kripke frame morphisms. -/
noncomputable def fullyFaithfulProperEFrameToProperPEFrame [Nonempty A] :
    (properEFrameToProperPEFrame.{u, v} (A := A)).FullyFaithful where
  preimage {M N} f := ObjectProperty.homMk
    { toFun := fun u ↦ Classical.choose (f.hom.nonempty u)
      map_rel' := fun a u v huv ↦
        f.hom.map_rel a huv
          (Classical.choose_spec (f.hom.nonempty u))
          (Classical.choose_spec (f.hom.nonempty v)) }
  map_preimage {M N} f := by
    apply ObjectProperty.hom_ext
    apply hom_ext
    funext u
    ext w'
    let u' : (properEFrameToProperPEFrame.obj N).obj.World := Classical.choose (f.hom.nonempty u)
    have hu' : u' ∈ f.hom.toFun u := Classical.choose_spec (f.hom.nonempty u)
    have heq : (ofProperEFrame M).obj.alive u = (ofProperEFrame N).obj.alive u' := by
      ext a
      exact ⟨fun _ ↦ N.property.isEpistemic.refl a _, fun _ ↦ M.property.isEpistemic.refl a u⟩
    have hsing : f.hom.toFun u = {u'} :=
      f.hom.eq_singleton_of_isProper_of_alive_eq (ofProperEFrame N).property hu' heq
    change w' ∈ ({u'} : Set (properEFrameToProperPEFrame.obj N).obj.World) ↔ w' ∈ f.hom.toFun u
    rw [hsing]
  preimage_map {M N} f := by
    apply ObjectProperty.hom_ext
    apply KripkeFrame.hom_ext
    funext u
    have hspec := Classical.choose_spec ((homOfProperEFrameHom f).hom.nonempty u)
    change Classical.choose ((homOfProperEFrameHom f).hom.nonempty u) = f.hom.toFun u at hspec
    exact hspec

instance instFullProperEFrameToProperPEFrame [Nonempty A] :
    (properEFrameToProperPEFrame.{u, v} (A := A)).Full :=
  fullyFaithfulProperEFrameToProperPEFrame.full

instance instFaithfulProperEFrameToProperPEFrame [Nonempty A] :
    (properEFrameToProperPEFrame.{u, v} (A := A)).Faithful :=
  fullyFaithfulProperEFrameToProperPEFrame.faithful

/-- Object property picking out `ProperPEFrame A` objects where all agents are alive in every
world. -/
@[expose] def allAliveProperty (A : Type u) : ObjectProperty (ProperPEFrame.{u, v} A) :=
  fun M ↦ M.obj.IsAllAlive

/-- `allAliveProperty A` is closed under isomorphisms in `ProperPEFrame A`. -/
instance instIsClosedUnderIsomorphismsAllAliveProperty (A : Type u) :
    (allAliveProperty.{u, v} A).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM w a := by
    obtain ⟨u, hu⟩ := e.inv.hom.nonempty w
    obtain ⟨w', hw'⟩ := e.hom.hom.nonempty u
    have hcmp := properPEFrame_comp_toFun_eq_sat e.inv e.hom hu hw'
    have hid : (e.inv ≫ e.hom).hom.toFun w = {w} := by
      rw [e.inv_hom_id, properPEFrame_id_toFun]
    have hw_mem : w ∈ N.obj.sat (N.obj.alive w) w' := by
      rw [← hcmp, hid]
      exact Set.mem_singleton w
    have hww' : w' ∈ N.obj.sat (N.obj.alive w) w := fun b hb ↦ N.obj.rel_symm (hw_mem b hb)
    rw [N.obj.sat_alive_eq_singleton N.property w, Set.mem_singleton_iff] at hww'
    subst hww'
    exact e.hom.hom.alive_subset hw' (hM u a)

/-- The lifted functor from `ProperEFrame A` into `(allAliveProperty A).FullSubcategory`. -/
def properEFrameToAllAlive [Nonempty A] :
    ProperEFrame.{u, v} A ⥤ (allAliveProperty.{u, v} A).FullSubcategory :=
  (allAliveProperty.{u, v} A).lift properEFrameToProperPEFrame
    (fun M ↦ ofProperEFrame_isAllAlive M)

instance instEssSurjProperEFrameToAllAlive [Nonempty A] :
    (properEFrameToAllAlive.{u, v} (A := A)).EssSurj where
  mem_essImage M := by
    let M₀ : ProperEFrame.{u, v} A :=
      ⟨M.obj.obj.toKripkeFrame, isProperEpistemic_toKripkeFrame M.obj.property M.property⟩
    refine ⟨M₀, ⟨ObjectProperty.isoMk (allAliveProperty.{u, v} A)
      (ObjectProperty.isoMk (properPEFrameProperty.{u, v} A) ?_)⟩⟩
    exact
      { hom :=
          { toFun := fun u ↦ {(u : M.obj.obj.World)}
            map_rel' := fun a x y huv u' v' hu' hv' ↦ by
              change u' = x at hu'
              change v' = y at hv'
              subst hu' hv'
              exact huv
            saturated' := fun u ↦ ⟨u, Set.mem_singleton _,
              (M.obj.obj.sat_alive_eq_singleton M.obj.property u).symm⟩ }
        inv :=
          { toFun := fun u ↦ {(u : (properEFrameToAllAlive.obj M₀).obj.obj.World)}
            map_rel' := fun a x y huv u' v' hu' hv' ↦ by
              change u' = x at hu'
              change v' = y at hv'
              subst hu' hv'
              exact huv
            saturated' := fun u ↦ ⟨u, Set.mem_singleton _,
              (M.obj.obj.sat_alive_eq_singleton M.obj.property u).symm⟩ }
        hom_inv_id := by
          apply hom_ext
          funext u
          ext w'
          have hu : (u : M.obj.obj.World) ∈ ({(u : M.obj.obj.World)} : Set M.obj.obj.World) :=
            Set.mem_singleton _
          let X := (properEFrameToAllAlive.obj M₀).obj.obj
          change w' ∈ (Hom.comp _ _) u ↔ w' ∈ (𝟙 X : X ⟶ X).toFun u
          rw [Hom.comp_eq_sat _ _ hu hu, hom_id_toFun]
        inv_hom_id := by
          apply hom_ext
          funext u
          ext w'
          have hu : (u : (properEFrameToAllAlive.obj M₀).obj.obj.World) ∈
              ({(u : (properEFrameToAllAlive.obj M₀).obj.obj.World)} : Set _) :=
            Set.mem_singleton _
          change w' ∈ (Hom.comp _ _) u ↔ w' ∈ (𝟙 M.obj.obj : M.obj.obj ⟶ M.obj.obj).toFun u
          rw [Hom.comp_eq_sat _ _ hu hu, hom_id_toFun] }

/-- `properEFrameToAllAlive` is fully faithful. -/
noncomputable def fullyFaithfulProperEFrameToAllAlive [Nonempty A] :
    (properEFrameToAllAlive.{u, v} (A := A)).FullyFaithful where
  preimage f := fullyFaithfulProperEFrameToProperPEFrame.preimage f.hom
  map_preimage f :=
    ObjectProperty.hom_ext _ (fullyFaithfulProperEFrameToProperPEFrame.map_preimage f.hom)
  preimage_map f := fullyFaithfulProperEFrameToProperPEFrame.preimage_map f

instance instFaithfulProperEFrameToAllAlive [Nonempty A] :
    (properEFrameToAllAlive.{u, v} (A := A)).Faithful :=
  fullyFaithfulProperEFrameToAllAlive.faithful

instance instFullProperEFrameToAllAlive [Nonempty A] :
    (properEFrameToAllAlive.{u, v} (A := A)).Full :=
  fullyFaithfulProperEFrameToAllAlive.full

instance instIsEquivalenceProperEFrameToAllAlive [Nonempty A] :
    (properEFrameToAllAlive.{u, v} (A := A)).IsEquivalence where

/-- `ProperEFrame A` is equivalent to the full subcategory `allAliveProperty A` of
`ProperPEFrame A`. -/
noncomputable def properEFrameEquivAllAlive [Nonempty A] :
    ProperEFrame.{u, v} A ≌ (allAliveProperty.{u, v} A).FullSubcategory :=
  (properEFrameToAllAlive.{u, v} (A := A)).asEquivalence

end PartialEpistemicFrame

/-! ### Derived Modal Operators for Alive and Dead Agents -/

section AliveDeadFormulas

variable {A : Type u} {P : Type*}

/-- Derived formula $\mathsf{dead}(a) := K_a \bot$ expressing that agent `a` is dead. -/
def deadFormula (a : A) : MultiModal.Formula A P :=
  .box a .bot

lemma deadFormula_def (a : A) :
    (deadFormula a : MultiModal.Formula A P) = .box a .bot := (rfl)

/-- Derived formula $\mathsf{alive}(a) := \neg \mathsf{dead}(a)$ expressing that agent `a` is
alive. -/
def aliveFormula (a : A) : MultiModal.Formula A P :=
  .neg (deadFormula a)

lemma aliveFormula_def (a : A) :
    (aliveFormula a : MultiModal.Formula A P) = .neg (deadFormula a) := (rfl)

/-- In any partial epistemic frame `M`, `deadFormula a` holds at world `w` iff `a ∈ M.dead w`
(equivalently `(w, w) ∉ M.rel a`). -/
@[simp]
theorem PartialEpistemicFrame.kripkeSatisfies_deadFormula_iff
    (M : PartialEpistemicFrame.{u, v} A) (V : P → Set M.World) (w : M.World) (a : A) :
    (deadFormula a : MultiModal.Formula A P).KripkeSatisfies M.rel V w ↔ a ∈ M.dead w := by
  rw [deadFormula_def, MultiModal.Formula.kripkeSatisfies_box, M.mem_dead_iff]
  simp only [MultiModal.Formula.kripkeSatisfies_bot, imp_false]
  exact ⟨fun h hww ↦ h w hww, fun hw u hwu ↦ hw (M.rel_refl_left hwu)⟩

/-- In any partial epistemic frame `M`, `aliveFormula a` holds at world `w` iff `a ∈ M.alive w`
(equivalently `(w, w) ∈ M.rel a`). -/
@[simp]
theorem PartialEpistemicFrame.kripkeSatisfies_aliveFormula_iff
    (M : PartialEpistemicFrame.{u, v} A) (V : P → Set M.World) (w : M.World) (a : A) :
    (aliveFormula a : MultiModal.Formula A P).KripkeSatisfies M.rel V w ↔ a ∈ M.alive w := by
  rw [aliveFormula_def, MultiModal.Formula.kripkeSatisfies_neg,
    M.kripkeSatisfies_deadFormula_iff, M.mem_dead_iff, M.mem_alive_iff, not_not]

end AliveDeadFormulas

end Papers.arxiv_2108_10293

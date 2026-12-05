module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2105_00188.Carriers
public import Papers.arxiv_2105_00188.LRMultisemigroup
public import Papers.arxiv_2105_00188.PowersetQuantale
public import Papers.arxiv_2105_00188.Convolution
public import Papers.arxiv_2105_00188.ModalAlgebra

/-!
# Finite Posets, Pomsets, and Pomsets with Interfaces

Formalizes Section 9 Example 9.3 (`ex:pomset`, parts (1)–(3)) of Uli Fahrenberg, Christian Johnsen,
Georg Struth, and Krzysztof Ziemiański, *$\ell r$-Multisemigroups and Modal Convolution Algebras*
(`arXiv:2105.00188v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s:

1. `DisjointFinsetPoset`: finite posets on `Finset α` with disjoint serial composition, yielding a
   partial $\ell r$-multisemigroup failing $\ell r$-locality, weakly local modal
   powerset/convolution quantales, and trivial domain algebras `{⊥, 1}`.
2. `LabelledPoset` and `Pomset`: isomorphism classes of finite `α`-labelled posets, forming a total
   local $\ell r$-monoid with trivial unit set `{empty}`.
3. `InterfacePoset` and `InterfacePomset`: finite labelled posets equipped with ordered minimal and
   maximal interfaces, forming a local partial $\ell r$-multisemigroup under interface gluing.
-/

public section

namespace Papers.arxiv_2105_00188

open Multimagma (mcomp)
open LRMultimagma (leftMap rightMap)

universe u v w

/-! ### 0. Sum Partial Order -/

/-- Serial sum partial order on `A ⊕ B`, placing all elements of `A` strictly below `B`. -/
@[instance_reducible]
def sumOrder {A B : Type*} (oA : PartialOrder A) (oB : PartialOrder B) :
    PartialOrder (A ⊕ B) where
  le a b := match a, b with
    | .inl a₁, .inl a₂ => oA.le a₁ a₂ | .inl _, .inr _ => True
    | .inr _, .inl _ => False | .inr b₁, .inr b₂ => oB.le b₁ b₂
  lt a b := (match a, b with
    | .inl a₁, .inl a₂ => oA.le a₁ a₂ | .inl _, .inr _ => True
    | .inr _, .inl _ => False | .inr b₁, .inr b₂ => oB.le b₁ b₂) ∧ ¬(match b, a with
    | .inl a₁, .inl a₂ => oA.le a₁ a₂ | .inl _, .inr _ => True
    | .inr _, .inl _ => False | .inr b₁, .inr b₂ => oB.le b₁ b₂)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl a := by cases a with | inl a => exact oA.le_refl a | inr b => exact oB.le_refl b
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> first
      | exact absurd hab False.elim | exact absurd hbc False.elim | trivial
      | exact oA.le_trans _ _ _ hab hbc | exact oB.le_trans _ _ _ hab hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> first
      | exact absurd hab False.elim | exact absurd hba False.elim
      | exact congrArg Sum.inl (oA.le_antisymm _ _ hab hba)
      | exact congrArg Sum.inr (oB.le_antisymm _ _ hab hba)

@[simp] lemma sumOrder_le_inl_inl {A B : Type*} (oA : PartialOrder A) (oB : PartialOrder B)
    (a₁ a₂ : A) : (sumOrder oA oB).le (.inl a₁) (.inl a₂) ↔ oA.le a₁ a₂ := Iff.rfl
@[simp] lemma sumOrder_le_inl_inr {A B : Type*} (oA : PartialOrder A) (oB : PartialOrder B)
    (a : A) (b : B) : (sumOrder oA oB).le (.inl a) (.inr b) ↔ True := Iff.rfl
@[simp] lemma sumOrder_le_inr_inl {A B : Type*} (oA : PartialOrder A) (oB : PartialOrder B)
    (b : B) (a : A) : (sumOrder oA oB).le (.inr b) (.inl a) ↔ False := Iff.rfl
@[simp] lemma sumOrder_le_inr_inr {A B : Type*} (oA : PartialOrder A) (oB : PartialOrder B)
    (b₁ b₂ : B) : (sumOrder oA oB).le (.inr b₁) (.inr b₂) ↔ oB.le b₁ b₂ := Iff.rfl

/-! ### 1. Disjoint Finite Posets (`ex:pomset`(1)) -/

/-- Finite poset on a `Finset α` subset, with serial composition defined iff disjoint. -/
structure DisjointFinsetPoset (α : Type u) : Type u where
  /-- Underlying finite set of vertices. -/ elems : Finset α
  /-- Partial order on vertices in `elems`. -/ order : PartialOrder {x // x ∈ elems}

namespace DisjointFinsetPoset
variable {α : Type u}

/-- Extensionality for `DisjointFinsetPoset α`. -/
@[ext (iff := false)] theorem ext {P₁ P₂ : DisjointFinsetPoset α} (he : P₁.elems = P₂.elems)
    (ho : ∀ x y (hx : x ∈ P₁.elems) (hy : y ∈ P₁.elems),
      P₁.order.le ⟨x, hx⟩ ⟨y, hy⟩ ↔ P₂.order.le ⟨x, he ▸ hx⟩ ⟨y, he ▸ hy⟩) : P₁ = P₂ := by
  rcases P₁ with ⟨e₁, o₁⟩; rcases P₂ with ⟨e₂, o₂⟩; dsimp at he; subst he
  congr 1; exact PartialOrder.ext fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ho x y hx hy

/-- Empty finite poset. -/
def empty : DisjointFinsetPoset α :=
  ⟨∅, { le := fun _ _ ↦ True
        lt := fun _ _ ↦ False
        lt_iff_le_not_ge := fun _ _ ↦ ⟨False.elim, fun h ↦ h.2 trivial⟩
        le_refl := fun _ ↦ trivial
        le_trans := fun _ _ _ _ _ ↦ trivial
        le_antisymm := fun x _ _ _ ↦ False.elim (Finset.notMem_empty _ x.2) }⟩

private def serialLe (P₁ P₂ : DisjointFinsetPoset α) (x y : α) : Prop :=
  (∃ (hx : x ∈ P₁.elems) (hy : y ∈ P₁.elems), P₁.order.le ⟨x, hx⟩ ⟨y, hy⟩) ∨
  (x ∈ P₁.elems ∧ y ∈ P₂.elems) ∨
  (∃ (hx : x ∈ P₂.elems) (hy : y ∈ P₂.elems), P₂.order.le ⟨x, hx⟩ ⟨y, hy⟩)

/-- Serial composition of two disjoint finite posets (`P₁` before `P₂`). -/
def serial (P₁ P₂ : DisjointFinsetPoset α) (h : Disjoint P₁.elems P₂.elems) :
    DisjointFinsetPoset α where
  elems := P₁.elems.disjUnion P₂.elems h
  order :=
    { le := fun x y ↦ serialLe P₁ P₂ x.1 y.1
      lt := fun x y ↦ serialLe P₁ P₂ x.1 y.1 ∧ ¬serialLe P₁ P₂ y.1 x.1
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      le_refl := fun x ↦ (Finset.mem_disjUnion.mp x.2).elim
        (fun hx ↦ Or.inl ⟨hx, hx, P₁.order.le_refl _⟩)
        (fun hx ↦ Or.inr (Or.inr ⟨hx, hx, P₂.order.le_refl _⟩))
      le_trans := fun x y z hxy hyz ↦ by
        have hd : ∀ a ∈ P₁.elems, a ∉ P₂.elems := fun _ ha₁ ha₂ ↦
          Finset.disjoint_left.mp h ha₁ ha₂
        rcases hxy with ⟨hx₁, hy₁, hxy⟩ | ⟨hx₁, hy₂⟩ | ⟨hx₂, hy₂, hxy⟩ <;>
          rcases hyz with ⟨hy₁', hz₁, hyz⟩ | ⟨hy₁', hz₂⟩ | ⟨hy₂', hz₂, hyz⟩
        · exact Or.inl ⟨hx₁, hz₁, P₁.order.le_trans _ _ _ hxy hyz⟩
        · exact Or.inr (Or.inl ⟨hx₁, hz₂⟩)
        · exact absurd hy₂' (hd _ hy₁)
        · exact absurd hy₂ (hd _ hy₁')
        · exact absurd hy₂ (hd _ hy₁')
        · exact Or.inr (Or.inl ⟨hx₁, hz₂⟩)
        · exact absurd hy₂ (hd _ hy₁')
        · exact absurd hy₂ (hd _ hy₁')
        · exact Or.inr (Or.inr ⟨hx₂, hz₂, P₂.order.le_trans _ _ _ hxy hyz⟩)
      le_antisymm := fun x y hxy hyx ↦ by
        have hd : ∀ a ∈ P₁.elems, a ∉ P₂.elems := fun _ ha₁ ha₂ ↦
          Finset.disjoint_left.mp h ha₁ ha₂
        rcases hxy with ⟨hx₁, hy₁, hxy⟩ | ⟨hx₁, hy₂⟩ | ⟨hx₂, hy₂, hxy⟩ <;>
          rcases hyx with ⟨hy₁', hx₁', hyx⟩ | ⟨hy₁', hx₂⟩ | ⟨hy₂', hx₂, hyx⟩
        · exact Subtype.ext (congrArg (Subtype.val : {a // a ∈ P₁.elems} → α)
            (P₁.order.le_antisymm _ _ hxy hyx))
        · exact absurd hx₂ (hd _ hx₁)
        · exact absurd hy₂' (hd _ hy₁)
        · exact absurd hy₂ (hd _ hy₁')
        · exact absurd hy₂ (hd _ hy₁')
        · exact absurd hx₂ (hd _ hx₁)
        · exact absurd hy₂ (hd _ hy₁')
        · exact absurd hy₂ (hd _ hy₁')
        · exact Subtype.ext (congrArg (Subtype.val : {a // a ∈ P₂.elems} → α)
            (P₂.order.le_antisymm _ _ hxy hyx)) }

private lemma mem_serial_elems {P₁ P₂ : DisjointFinsetPoset α}
    {h : Disjoint P₁.elems P₂.elems} {x : α} :
    x ∈ (serial P₁ P₂ h).elems ↔ x ∈ P₁.elems ∨ x ∈ P₂.elems := by
  dsimp [serial]; exact Finset.mem_disjUnion

private lemma serial_empty_left (P : DisjointFinsetPoset α) :
    serial empty P (Finset.disjoint_empty_left P.elems) = P := by
  refine ext (Finset.empty_disjUnion _) fun x y hx hy ↦ ?_
  have hx' : x ∈ P.elems := (mem_serial_elems.mp hx).elim (by simp [empty]) id
  have hy' : y ∈ P.elems := (mem_serial_elems.mp hy).elim (by simp [empty]) id
  change serialLe empty P x y ↔ P.order.le ⟨x, hx'⟩ ⟨y, hy'⟩
  simp [serialLe, empty, hx', hy']

private lemma serial_empty_right (P : DisjointFinsetPoset α) :
    serial P empty (Finset.disjoint_empty_right P.elems) = P := by
  refine ext (Finset.disjUnion_empty _) fun x y hx hy ↦ ?_
  have hx' : x ∈ P.elems := (mem_serial_elems.mp hx).elim id (by simp [empty])
  have hy' : y ∈ P.elems := (mem_serial_elems.mp hy).elim id (by simp [empty])
  change serialLe P empty x y ↔ P.order.le ⟨x, hx'⟩ ⟨y, hy'⟩
  simp [serialLe, empty, hx', hy']

private lemma serial_assoc (P₁ P₂ P₃ : DisjointFinsetPoset α)
    (h₁₂ : Disjoint P₁.elems P₂.elems) (h₂₃ : Disjoint P₂.elems P₃.elems)
    (h₁₃ : Disjoint P₁.elems P₃.elems) :
    serial (serial P₁ P₂ h₁₂) P₃
      (Finset.disjoint_left.mpr fun _ hx ↦ (mem_serial_elems.mp hx).elim
        (fun hx₁ ↦ Finset.disjoint_left.mp h₁₃ hx₁)
        (fun hx₂ ↦ Finset.disjoint_left.mp h₂₃ hx₂)) =
      serial P₁ (serial P₂ P₃ h₂₃)
        (Finset.disjoint_right.mpr fun _ hx ↦ (mem_serial_elems.mp hx).elim
          (fun hx₂ ↦ Finset.disjoint_right.mp h₁₂ hx₂)
          (fun hx₃ ↦ Finset.disjoint_right.mp h₁₃ hx₃)) := by
  refine ext (Finset.ext fun x ↦ by
      rw [mem_serial_elems, mem_serial_elems, mem_serial_elems, mem_serial_elems, or_assoc])
    fun x y _ _ ↦ ?_
  change serialLe (serial P₁ P₂ h₁₂) P₃ x y ↔ serialLe P₁ (serial P₂ P₃ h₂₃) x y
  simp only [serialLe]; refine ⟨?_, ?_⟩
  · rintro (⟨hx12, hy12, hxy⟩ | ⟨hx12, hy3⟩ | ⟨hx3, hy3, hxy⟩)
    · rcases hxy with ⟨hx1, hy1, h1⟩ | ⟨hx1, hy2⟩ | ⟨hx2, hy2, h2⟩
      · exact Or.inl ⟨hx1, hy1, h1⟩
      · exact Or.inr (Or.inl ⟨hx1, mem_serial_elems.mpr (Or.inl hy2)⟩)
      · exact Or.inr (Or.inr ⟨mem_serial_elems.mpr (Or.inl hx2),
          mem_serial_elems.mpr (Or.inl hy2), Or.inl ⟨hx2, hy2, h2⟩⟩)
    · rcases mem_serial_elems.mp hx12 with hx1 | hx2
      · exact Or.inr (Or.inl ⟨hx1, mem_serial_elems.mpr (Or.inr hy3)⟩)
      · exact Or.inr (Or.inr ⟨mem_serial_elems.mpr (Or.inl hx2),
          mem_serial_elems.mpr (Or.inr hy3), Or.inr (Or.inl ⟨hx2, hy3⟩)⟩)
    · exact Or.inr (Or.inr ⟨mem_serial_elems.mpr (Or.inr hx3),
        mem_serial_elems.mpr (Or.inr hy3), Or.inr (Or.inr ⟨hx3, hy3, hxy⟩)⟩)
  · rintro (⟨hx1, hy1, hxy⟩ | ⟨hx1, hy23⟩ | ⟨hx23, hy23, hxy⟩)
    · exact Or.inl ⟨mem_serial_elems.mpr (Or.inl hx1),
        mem_serial_elems.mpr (Or.inl hy1), Or.inl ⟨hx1, hy1, hxy⟩⟩
    · rcases mem_serial_elems.mp hy23 with hy2 | hy3
      · exact Or.inl ⟨mem_serial_elems.mpr (Or.inl hx1),
          mem_serial_elems.mpr (Or.inr hy2), Or.inr (Or.inl ⟨hx1, hy2⟩)⟩
      · exact Or.inr (Or.inl ⟨mem_serial_elems.mpr (Or.inl hx1), hy3⟩)
    · rcases hxy with ⟨hx2, hy2, h2⟩ | ⟨hx2, hy3⟩ | ⟨hx3, hy3, h3⟩
      · exact Or.inl ⟨mem_serial_elems.mpr (Or.inr hx2),
          mem_serial_elems.mpr (Or.inr hy2), Or.inr (Or.inr ⟨hx2, hy2, h2⟩)⟩
      · exact Or.inr (Or.inl ⟨mem_serial_elems.mpr (Or.inr hx2), hy3⟩)
      · exact Or.inr (Or.inr ⟨hx3, hy3, h3⟩)

/-- Multimagma structure on `DisjointFinsetPoset α`. -/
instance instMultimagma : Multimagma (DisjointFinsetPoset α) where
  mcomp P₁ P₂ := {P | ∃ h : Disjoint P₁.elems P₂.elems, P = serial P₁ P₂ h}

@[simp] lemma mem_mcomp_iff {P₁ P₂ P : DisjointFinsetPoset α} :
    P ∈ mcomp P₁ P₂ ↔ ∃ h : Disjoint P₁.elems P₂.elems, P = serial P₁ P₂ h := by rfl

/-- Partiality of disjoint finite poset composition. -/
theorem isPartialOp : IsPartialOp (DisjointFinsetPoset α) := by
  rw [isPartialOp_iff]; rintro _ _ _ h₁ _ h₂
  rcases mem_mcomp_iff.mp h₁ with ⟨_, rfl⟩
  rcases mem_mcomp_iff.mp h₂ with ⟨_, rfl⟩
  rfl

/-- $\ell r$-multimagma structure on `DisjointFinsetPoset α` with unique unit `empty`. -/
instance instLRMultimagma : LRMultimagma (DisjointFinsetPoset α) where
  leftMap _ := empty; rightMap _ := empty; defined_imp_right_eq_left _ _ _ := rfl
  leftMap_mcomp_self P := Set.ext fun Q ↦ by
    simp only [mem_mcomp_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.trans (serial_empty_left P),
      fun h ↦ ⟨Finset.disjoint_empty_left _, h.trans (serial_empty_left P).symm⟩⟩
  self_mcomp_rightMap P := Set.ext fun Q ↦ by
    simp only [mem_mcomp_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.trans (serial_empty_right P),
      fun h ↦ ⟨Finset.disjoint_empty_right _, h.trans (serial_empty_right P).symm⟩⟩

@[simp] lemma leftMap_eq (P : DisjointFinsetPoset α) : leftMap P = empty := by rfl
@[simp] lemma rightMap_eq (P : DisjointFinsetPoset α) : rightMap P = empty := by rfl

/-- Multisemigroup structure on `DisjointFinsetPoset α`. -/
instance instMultisemigroup : Multisemigroup (DisjointFinsetPoset α) where
  mcomp_assoc a b c := Set.ext fun z ↦ by
    simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mem_mcomp_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨hab, rfl⟩, hbc', rfl⟩
      have hbc : Disjoint b.elems c.elems := Finset.disjoint_left.mpr fun x hx ↦
        Finset.disjoint_left.mp hbc' (mem_serial_elems.mpr (Or.inr hx))
      have hac : Disjoint a.elems c.elems := Finset.disjoint_left.mpr fun x hx ↦
        Finset.disjoint_left.mp hbc' (mem_serial_elems.mpr (Or.inl hx))
      exact ⟨serial b c hbc, ⟨hbc, rfl⟩, Finset.disjoint_right.mpr fun x hx ↦
        (mem_serial_elems.mp hx).elim (fun h ↦ Finset.disjoint_right.mp hab h)
          (fun h ↦ Finset.disjoint_right.mp hac h), serial_assoc a b c hab hbc hac⟩
    · rintro ⟨_, ⟨hbc, rfl⟩, hab', rfl⟩
      have hab : Disjoint a.elems b.elems := Finset.disjoint_right.mpr fun x hx ↦
        Finset.disjoint_right.mp hab' (mem_serial_elems.mpr (Or.inl hx))
      have hac : Disjoint a.elems c.elems := Finset.disjoint_right.mpr fun x hx ↦
        Finset.disjoint_right.mp hab' (mem_serial_elems.mpr (Or.inr hx))
      exact ⟨serial a b hab, ⟨hab, rfl⟩, Finset.disjoint_left.mpr fun x hx ↦
        (mem_serial_elems.mp hx).elim (fun h ↦ Finset.disjoint_left.mp hac h)
          (fun h ↦ Finset.disjoint_left.mp hbc h), (serial_assoc a b c hab hbc hac).symm⟩

/-- $\ell r$-multisemigroup structure on `DisjointFinsetPoset α`. -/
instance instLRMultisemigroup : LRMultisemigroup (DisjointFinsetPoset α) := {}

/-- When `α` is nonempty, `DisjointFinsetPoset α` fails $\ell r$-locality. -/
theorem not_isLRLocal [Nonempty α] : ¬IsLRLocal (DisjointFinsetPoset α) := by
  intro hloc; obtain ⟨a⟩ := ‹Nonempty α›
  let P : DisjointFinsetPoset α := ⟨{a}, PartialOrder.lift (fun _ ↦ ()) (fun x y _ ↦
    Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm))⟩
  rcases defined_iff.mp ((isLRLocal_iff.mp hloc) (x := P) (y := P) rfl) with ⟨_, hd, _⟩
  exact Finset.disjoint_singleton_left.mp hd (Finset.mem_singleton_self a)

lemma leftUnits_eq : leftUnits (DisjointFinsetPoset α) = {empty} := by
  ext P; rw [mem_leftUnits_iff, leftMap_eq, Set.mem_singleton_iff, eq_comm]

/-- Powerset lifting over `DisjointFinsetPoset α` is a weakly local modal quantale. -/
@[instance_reducible] def powQuantale_weaklyLocal :
    WeaklyLocalModalQuantale (PowQuantale (DisjointFinsetPoset α)) := inferInstance

/-- On `PowQuantale (DisjointFinsetPoset α)`, `dom` collapses to `{⊥, 1}`. -/
theorem powQuantale_dom_eq (A : PowQuantale (DisjointFinsetPoset α)) :
    ModalPrequantale.dom A =
      (have := Classical.propDecidable (A = ⊥); if A = ⊥ then ⊥ else 1) := by
  by_cases hA : A = ⊥
  · subst hA; simp [ModalPrequantale.dom_bot]
  · simp only [hA, ↓reduceIte]
    rcases (Set.nonempty_iff_ne_empty.mpr fun h ↦ hA (PowQuantale.ext h)) with ⟨P, hP⟩
    apply PowQuantale.ext; ext Q
    simp only [PowQuantale.dom_apply, PowQuantale.toSet_powDom, mem_leftImage_iff,
      leftMap_eq, PowQuantale.toSet_one, leftUnits_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨P, hP, h.symm⟩⟩

/-- On `PowQuantale (DisjointFinsetPoset α)`, `cod` collapses to `{⊥, 1}`. -/
theorem powQuantale_cod_eq (A : PowQuantale (DisjointFinsetPoset α)) :
    ModalPrequantale.cod A =
      (have := Classical.propDecidable (A = ⊥); if A = ⊥ then ⊥ else 1) := by
  by_cases hA : A = ⊥
  · subst hA; simp [ModalPrequantale.cod_bot]
  · simp only [hA, ↓reduceIte]
    rcases (Set.nonempty_iff_ne_empty.mpr fun h ↦ hA (PowQuantale.ext h)) with ⟨P, hP⟩
    apply PowQuantale.ext; ext Q
    simp only [PowQuantale.cod_apply, PowQuantale.toSet_powCod, mem_rightImage_iff,
      rightMap_eq, PowQuantale.toSet_one, leftUnits_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨P, hP, h.symm⟩⟩

/-- The domain algebra of `PowQuantale (DisjointFinsetPoset α)` is `{⊥, 1}`. -/
theorem domElements_powQuantale (α : Type u) :
    domElements (PowQuantale (DisjointFinsetPoset α)) = {⊥, 1} := by
  ext A; simp only [PowQuantale.domElements_eq_subidentities, Set.mem_ofPred_eq, leftUnits_eq,
    Set.subset_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff, PowQuantale.ext_iff,
    PowQuantale.toSet_bot, PowQuantale.toSet_one]; exact Set.subset_singleton_iff_eq

/-- Domain elements of `Conv (DisjointFinsetPoset α) Q` are supported on `empty` with value in
`domElements Q`. -/
theorem domElements_conv_iff {Q : Type v} [CompleteLattice Q] [ModalPrequantale Q]
    (f : Conv (DisjointFinsetPoset α) Q) :
    f ∈ domElements (Conv (DisjointFinsetPoset α) Q) ↔
      (∀ P ≠ empty, f P = ⊥) ∧ f empty ∈ domElements Q := by
  rw [Conv.mem_domElements_iff, leftUnits_eq]; simp only [Set.mem_singleton_iff, forall_eq]

/-- On `Conv (DisjointFinsetPoset α) Q`, `dom` vanishes off `empty`. -/
theorem conv_dom_apply {Q : Type v} [CompleteLattice Q] [ModalPrequantale Q]
    (f : Conv (DisjointFinsetPoset α) Q) (P : DisjointFinsetPoset α) :
    ModalPrequantale.dom f P =
      (have := Classical.propDecidable (P = empty)
       if P = empty then ⨆ R : DisjointFinsetPoset α, ModalPrequantale.dom (f R) else ⊥) := by
  rw [Conv.dom_apply]; by_cases hP : P = empty
  · subst hP; simp [leftMap_eq]
  · simp [hP, leftMap_eq, Ne.symm hP]

end DisjointFinsetPoset

/-! ### 2. Labelled Posets and Pomsets (`ex:pomset`(2)) -/

/-- Finite labelled poset on vertex type `V` with labels in `α`. -/
structure LabelledPoset (α : Type u) (V : Type) : Type u where
  /-- Vertex labelling map. -/ label : V → α
  /-- Partial order on vertices. -/ order : PartialOrder V

namespace LabelledPoset

/-- Order-and-label isomorphism between two `LabelledPoset`s on `Fin n₁` and `Fin n₂`. -/
def RawIso {α : Type u} (P₁ P₂ : (n : ℕ) × LabelledPoset α (Fin n)) : Prop :=
  ∃ e : Fin P₁.1 ≃ Fin P₂.1,
    (∀ i, P₂.2.label (e i) = P₁.2.label i) ∧
    ∀ i j, P₂.2.order.le (e i) (e j) ↔ P₁.2.order.le i j

/-- Equivalence relation `Setoid` of finite labelled posets up to isomorphism. -/
def rawSetoid (α : Type u) : Setoid ((n : ℕ) × LabelledPoset α (Fin n)) where
  r := RawIso
  iseqv := ⟨fun _ ↦ ⟨Equiv.refl _, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩,
    fun ⟨e, hl, ho⟩ ↦ ⟨e.symm, fun i ↦ (hl (e.symm i)).symm.trans (by simp),
      fun i j ↦ (ho (e.symm i) (e.symm j)).symm.trans (by simp)⟩,
    fun ⟨e₁, hl₁, ho₁⟩ ⟨e₂, hl₂, ho₂⟩ ↦ ⟨e₁.trans e₂,
      fun i ↦ (hl₂ (e₁ i)).trans (hl₁ i), fun i j ↦ (ho₂ (e₁ i) (e₁ j)).trans (ho₁ i j)⟩⟩

end LabelledPoset

/-- Pomset carrier: isomorphism classes of finite `α`-labelled posets (`ex:pomset`(2)). -/
abbrev Pomset (α : Type u) : Type u := Quotient (LabelledPoset.rawSetoid α)

namespace Pomset
variable {α : Type u}

private def emptyRaw : (n : ℕ) × LabelledPoset α (Fin n) := ⟨0, ⟨finZeroElim, inferInstance⟩⟩

private def serialRaw (P₁ P₂ : (n : ℕ) × LabelledPoset α (Fin n)) :
    (n : ℕ) × LabelledPoset α (Fin n) :=
  ⟨P₁.1 + P₂.1, {
    label := Sum.elim P₁.2.label P₂.2.label ∘ finSumFinEquiv.symm
    order := @PartialOrder.lift _ _ (sumOrder P₁.2.order P₂.2.order)
      (Equiv.symm finSumFinEquiv) (Equiv.injective _) }⟩

private lemma serialRaw_label (P₁ P₂ : (n : ℕ) × LabelledPoset α (Fin n))
    (i : Fin (serialRaw P₁ P₂).1) :
    (serialRaw P₁ P₂).2.label i = Sum.elim P₁.2.label P₂.2.label (finSumFinEquiv.symm i) := rfl

private lemma serialRaw_le (P₁ P₂ : (n : ℕ) × LabelledPoset α (Fin n))
    (i j : Fin (serialRaw P₁ P₂).1) :
    (serialRaw P₁ P₂).2.order.le i j ↔
      (sumOrder P₁.2.order P₂.2.order).le (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := Iff.rfl

private lemma serialRaw_congr {P₁ P₁' P₂ P₂' : (n : ℕ) × LabelledPoset α (Fin n)}
    (h₁ : (LabelledPoset.rawSetoid α).r P₁ P₁') (h₂ : (LabelledPoset.rawSetoid α).r P₂ P₂') :
    (LabelledPoset.rawSetoid α).r (serialRaw P₁ P₂) (serialRaw P₁' P₂') := by
  dsimp only [LabelledPoset.rawSetoid, LabelledPoset.RawIso, serialRaw]
  rcases h₁ with ⟨e₁, hl₁, ho₁⟩; rcases h₂ with ⟨e₂, hl₂, ho₂⟩
  let e : Fin (P₁.1 + P₂.1) ≃ Fin (P₁'.1 + P₂'.1) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv)
  have he (k : Fin (P₁.1 + P₂.1)) :
      finSumFinEquiv.symm (e k) = Equiv.sumCongr e₁ e₂ (finSumFinEquiv.symm k) :=
    finSumFinEquiv.symm_apply_apply _
  refine ⟨e, fun i ↦ ?_, fun i j ↦ ?_⟩
  · dsimp only [Function.comp_apply]; rw [he]
    rcases finSumFinEquiv.symm i with a | b
    · exact hl₁ a
    · exact hl₂ b
  · change (sumOrder _ _).le (finSumFinEquiv.symm (e i)) (finSumFinEquiv.symm (e j)) ↔
      (sumOrder _ _).le (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    rw [he, he]
    rcases finSumFinEquiv.symm i with a | b <;> rcases finSumFinEquiv.symm j with c | d <;>
      simp [ho₁, ho₂]

/-- Serial composition of pomsets. -/
def serial (p q : Pomset α) : Pomset α :=
  Quotient.lift₂ (fun P₁ P₂ ↦ Quotient.mk _ (serialRaw P₁ P₂))
    (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (serialRaw_congr h₁ h₂)) p q

/-- Empty pomset. -/
def empty : Pomset α := Quotient.mk _ emptyRaw

private lemma serial_empty_left (p : Pomset α) : serial empty p = p :=
  Quotient.inductionOn p fun P ↦ Quotient.sound <| by
    dsimp only [LabelledPoset.rawSetoid, LabelledPoset.RawIso, serialRaw, emptyRaw]
    have hE : IsEmpty (Fin 0) := ⟨fun a ↦ (Nat.not_lt_zero _ a.isLt).elim⟩
    let e : Fin (0 + P.1) ≃ Fin P.1 := finSumFinEquiv.symm.trans (@Equiv.emptySum _ _ hE)
    refine ⟨e, fun i ↦ ?_, fun i j ↦ ?_⟩
    · dsimp only [Function.comp_apply]
      change P.2.label (@Equiv.emptySum _ _ hE (finSumFinEquiv.symm i)) =
        Sum.elim finZeroElim P.2.label (finSumFinEquiv.symm i)
      rcases hi : finSumFinEquiv.symm i with a | b
      · exact (Nat.not_lt_zero _ a.isLt).elim
      · simp
    · change P.2.order.le (@Equiv.emptySum _ _ hE (finSumFinEquiv.symm i))
          (@Equiv.emptySum _ _ hE (finSumFinEquiv.symm j)) ↔
        (sumOrder _ _).le (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
      rcases hi : finSumFinEquiv.symm i with a | b
      · exact (Nat.not_lt_zero _ a.isLt).elim
      · rcases hj : finSumFinEquiv.symm j with c | d
        · exact (Nat.not_lt_zero _ c.isLt).elim
        · simp

private lemma serial_empty_right (p : Pomset α) : serial p empty = p :=
  Quotient.inductionOn p fun P ↦ Quotient.sound <| by
    dsimp only [LabelledPoset.rawSetoid, LabelledPoset.RawIso, serialRaw, emptyRaw]
    have hE : IsEmpty (Fin 0) := ⟨fun a ↦ (Nat.not_lt_zero _ a.isLt).elim⟩
    let e : Fin (P.1 + 0) ≃ Fin P.1 := finSumFinEquiv.symm.trans (@Equiv.sumEmpty _ _ hE)
    refine ⟨e, fun i ↦ ?_, fun i j ↦ ?_⟩
    · dsimp only [Function.comp_apply]
      change P.2.label (@Equiv.sumEmpty _ _ hE (finSumFinEquiv.symm i)) =
        Sum.elim P.2.label finZeroElim (finSumFinEquiv.symm i)
      rcases hi : finSumFinEquiv.symm i with a | b
      · simp
      · exact (Nat.not_lt_zero _ b.isLt).elim
    · change P.2.order.le (@Equiv.sumEmpty _ _ hE (finSumFinEquiv.symm i))
          (@Equiv.sumEmpty _ _ hE (finSumFinEquiv.symm j)) ↔
        (sumOrder _ _).le (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
      rcases hi : finSumFinEquiv.symm i with a | b
      · rcases hj : finSumFinEquiv.symm j with c | d
        · simp
        · exact (Nat.not_lt_zero _ d.isLt).elim
      · exact (Nat.not_lt_zero _ b.isLt).elim

private lemma serial_assoc (p q r : Pomset α) : serial (serial p q) r = serial p (serial q r) :=
  Quotient.inductionOn₃ p q r fun P₁ P₂ P₃ ↦ Quotient.sound <| by
    dsimp only [LabelledPoset.rawSetoid, LabelledPoset.RawIso, serialRaw]
    let e : Fin ((P₁.1 + P₂.1) + P₃.1) ≃ Fin (P₁.1 + (P₂.1 + P₃.1)) :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
          finSumFinEquiv)))
    have he (k : Fin ((P₁.1 + P₂.1) + P₃.1)) :
        finSumFinEquiv.symm (e k) = Equiv.sumCongr (Equiv.refl _) finSumFinEquiv
          (Equiv.sumAssoc _ _ _ (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)
            (finSumFinEquiv.symm k))) :=
      finSumFinEquiv.symm_apply_apply _
    refine ⟨e, fun i ↦ ?_, fun i j ↦ ?_⟩
    · dsimp only [Function.comp_apply]; rw [he]
      rcases hi : finSumFinEquiv.symm i with x | z
      · rcases hx : finSumFinEquiv.symm x with a | b
        · simp [hx]
        · simp [hx]
      · simp
    · let s₂₃ : LabelledPoset α (Fin (P₂.1 + P₃.1)) := (serialRaw P₂ P₃).2
      let s₁₂ : LabelledPoset α (Fin (P₁.1 + P₂.1)) := (serialRaw P₁ P₂).2
      have hs₂₃ (u v : Fin (P₂.1 + P₃.1)) : s₂₃.order.le u v ↔
          (sumOrder P₂.2.order P₃.2.order).le
            (finSumFinEquiv.symm u) (finSumFinEquiv.symm v) := Iff.rfl
      have hs₁₂ (u v : Fin (P₁.1 + P₂.1)) : s₁₂.order.le u v ↔
          (sumOrder P₁.2.order P₂.2.order).le
            (finSumFinEquiv.symm u) (finSumFinEquiv.symm v) := Iff.rfl
      change (sumOrder P₁.2.order s₂₃.order).le
          (finSumFinEquiv.symm (e i)) (finSumFinEquiv.symm (e j)) ↔
        (sumOrder s₁₂.order P₃.2.order).le
          (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
      rw [he i, he j]
      rcases hi : finSumFinEquiv.symm i with x₁ | z₁ <;>
        rcases hj : finSumFinEquiv.symm j with x₂ | z₂
      · rcases hx₁ : finSumFinEquiv.symm x₁ with a₁ | b₁ <;>
          rcases hx₂ : finSumFinEquiv.symm x₂ with a₂ | b₂ <;>
          simp only [hx₁, hx₂, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
            Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr, Equiv.symm_apply_apply,
            hs₁₂, hs₂₃, sumOrder_le_inl_inl, sumOrder_le_inl_inr, sumOrder_le_inr_inl,
            sumOrder_le_inr_inr]
      · rcases hx₁ : finSumFinEquiv.symm x₁ with a₁ | b₁ <;>
          simp only [hx₁, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
            Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr,
            Equiv.symm_apply_apply, hs₂₃, sumOrder_le_inl_inr, sumOrder_le_inr_inr]
      · rcases hx₂ : finSumFinEquiv.symm x₂ with a₂ | b₂ <;>
          simp only [hx₂, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
            Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr,
            Equiv.symm_apply_apply, hs₂₃, sumOrder_le_inr_inl, sumOrder_le_inr_inr]
      · simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inr, Equiv.sumAssoc_apply_inr,
          Equiv.symm_apply_apply, hs₂₃, sumOrder_le_inr_inr]

/-- Multimagma structure on `Pomset α`. -/
instance instMultimagma : Multimagma (Pomset α) where mcomp p q := {serial p q}
@[simp] lemma mem_mcomp_iff {p q r : Pomset α} : r ∈ mcomp p q ↔ r = serial p q := by rfl
/-- Totality and single-valuedness of `Pomset` serial composition. -/
theorem isTotalSingleOp : IsTotalSingleOp (Pomset α) :=
  isTotalSingleOp_iff.mpr fun p q ↦ ⟨serial p q, rfl⟩
/-- $\ell r$-multimagma structure on `Pomset α` with unique unit `empty`. -/
instance instLRMultimagma : LRMultimagma (Pomset α) where
  leftMap _ := empty; rightMap _ := empty; defined_imp_right_eq_left _ _ _ := rfl
  leftMap_mcomp_self p := by ext r; simp [serial_empty_left]
  self_mcomp_rightMap p := by ext r; simp [serial_empty_right]
@[simp] lemma leftMap_eq (p : Pomset α) : leftMap p = empty := by rfl
@[simp] lemma rightMap_eq (p : Pomset α) : rightMap p = empty := by rfl
/-- Multisemigroup structure on `Pomset α`. -/
instance instMultisemigroup : Multisemigroup (Pomset α) where
  mcomp_assoc a b c := by
    ext r; simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mem_mcomp_iff]
    exact ⟨fun ⟨_, rfl, hr⟩ ↦ ⟨_, rfl, hr.trans (serial_assoc a b c)⟩,
      fun ⟨_, rfl, hr⟩ ↦ ⟨_, rfl, hr.trans (serial_assoc a b c).symm⟩⟩
/-- $\ell r$-multisemigroup structure on `Pomset α`. -/
instance instLRMultisemigroup : LRMultisemigroup (Pomset α) := {}
/-- Local $\ell r$-multisemigroup structure on `Pomset α` (a total monoid, hence a category). -/
instance instLocalLRMultisemigroup : LocalLRMultisemigroup (Pomset α) where
  lr_local := isLRLocal_iff.mpr fun p q _ ↦ defined_iff.mpr ⟨serial p q, rfl⟩
lemma leftUnits_eq : leftUnits (Pomset α) = {empty} := by
  ext p; rw [mem_leftUnits_iff, leftMap_eq, Set.mem_singleton_iff, eq_comm]
/-- The powerset lifting over `Pomset α` is a modal quantale. -/
@[instance_reducible] def powQuantale_modalQuantale : ModalQuantale (PowQuantale (Pomset α)) :=
  inferInstance
/-- The domain algebra of `PowQuantale (Pomset α)` is `{⊥, 1}`. -/
theorem domElements_powQuantale (α : Type u) : domElements (PowQuantale (Pomset α)) = {⊥, 1} := by
  ext A; simp only [PowQuantale.domElements_eq_subidentities, Set.mem_ofPred_eq, leftUnits_eq,
    Set.subset_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff, PowQuantale.ext_iff,
    PowQuantale.toSet_bot, PowQuantale.toSet_one]; exact Set.subset_singleton_iff_eq

end Pomset

/-! ### 3. Pomsets with Interfaces (`ex:pomset`(3)) -/

/-- Labelled poset on `V` equipped with ordered minimal (`src`) and maximal (`tgt`) interfaces. -/
structure InterfacePoset (α : Type u) (V : Type) : Type u where
  /-- Underlying labelled poset. -/ poset : LabelledPoset α V
  /-- Number of minimal (input) vertices. -/ srcN : ℕ
  /-- Number of maximal (output) vertices. -/ tgtN : ℕ
  /-- Ordered bijection onto minimal elements. -/
  src : Fin srcN ≃ {x : V // ∀ y : V, poset.order.le y x → y = x}
  /-- Ordered bijection onto maximal elements. -/
  tgt : Fin tgtN ≃ {x : V // ∀ y : V, poset.order.le x y → y = x}

namespace InterfacePoset
variable {α : Type u}

/-- Interface-preserving isomorphism of `InterfacePoset`s over arbitrary finite vertex types. -/
def Iso {V₁ V₂ : Type} (P₁ : InterfacePoset α V₁) (P₂ : InterfacePoset α V₂) : Prop :=
  ∃ (hs : P₁.srcN = P₂.srcN) (ht : P₁.tgtN = P₂.tgtN) (e : V₁ ≃ V₂),
    (∀ x, P₂.poset.label (e x) = P₁.poset.label x) ∧
    (∀ x y, P₂.poset.order.le (e x) (e y) ↔ P₁.poset.order.le x y) ∧
    (∀ i, e (P₁.src i).1 = (P₂.src (Fin.cast hs i)).1) ∧
    (∀ j, e (P₁.tgt j).1 = (P₂.tgt (Fin.cast ht j)).1)

private lemma iso_refl {V : Type} (P : InterfacePoset α V) : Iso P P :=
  ⟨rfl, rfl, Equiv.refl _, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma iso_symm {V₁ V₂ : Type} {P₁ : InterfacePoset α V₁} {P₂ : InterfacePoset α V₂}
    (h : Iso P₁ P₂) : Iso P₂ P₁ := by
  rcases h with ⟨hs, ht, e, hl, ho, hsrc, htgt⟩
  refine ⟨hs.symm, ht.symm, e.symm, fun x ↦ (hl (e.symm x)).symm.trans (by simp),
    fun x y ↦ (ho (e.symm x) (e.symm y)).symm.trans (by simp),
    fun i ↦ e.injective (by simp [hsrc (Fin.cast hs.symm i)]),
    fun j ↦ e.injective (by simp [htgt (Fin.cast ht.symm j)])⟩

private lemma iso_trans {V₁ V₂ V₃ : Type} {P₁ : InterfacePoset α V₁} {P₂ : InterfacePoset α V₂}
    {P₃ : InterfacePoset α V₃} (h₁ : Iso P₁ P₂) (h₂ : Iso P₂ P₃) : Iso P₁ P₃ := by
  rcases h₁ with ⟨hs₁, ht₁, e₁, hl₁, ho₁, hs₁', ht₁'⟩
  rcases h₂ with ⟨hs₂, ht₂, e₂, hl₂, ho₂, hs₂', ht₂'⟩
  exact ⟨hs₁.trans hs₂, ht₁.trans ht₂, e₁.trans e₂,
    fun x ↦ (hl₂ (e₁ x)).trans (hl₁ x), fun x y ↦ (ho₂ (e₁ x) (e₁ y)).trans (ho₁ x y),
    fun i ↦ (congrArg e₂ (hs₁' i)).trans (hs₂' _),
    fun j ↦ (congrArg e₂ (ht₁' j)).trans (ht₂' _)⟩

/-- Raw finite representative `(n : ℕ) × InterfacePoset α (Fin n)`. -/
abbrev Raw (α : Type u) : Type u := (n : ℕ) × InterfacePoset α (Fin n)

/-- Equivalence relation on raw finite interface posets. -/
def rawSetoid (α : Type u) : Setoid (Raw α) where
  r P₁ P₂ := Iso P₁.2 P₂.2
  iseqv := ⟨fun P ↦ iso_refl P.2, fun h ↦ iso_symm h, fun h₁ h₂ ↦ iso_trans h₁ h₂⟩

/-- Pack any finite `InterfacePoset α V` onto `Fin (Fintype.card V)`. -/
noncomputable def pack {V : Type} [Finite V] (P : InterfacePoset α V) : Raw α :=
  let _ := Fintype.ofFinite V
  let e := Fintype.equivFin V
  ⟨Fintype.card V, {
    poset := ⟨P.poset.label ∘ e.symm,
      @PartialOrder.lift _ _ P.poset.order e.symm (Equiv.injective _)⟩
    srcN := P.srcN
    tgtN := P.tgtN
    src := P.src.trans
      ⟨fun x ↦ ⟨e x.1, fun y hy ↦ e.symm_apply_eq.mp (x.2 (e.symm y) (by
          change P.poset.order.le (e.symm y) (e.symm (e x.1)) at hy
          rwa [e.symm_apply_apply] at hy))⟩,
       fun y ↦ ⟨e.symm y.1, fun x hx ↦ e.eq_symm_apply.mpr (y.2 (e x) (by
          change P.poset.order.le (e.symm (e x)) (e.symm y.1)
          rwa [e.symm_apply_apply]))⟩,
       fun x ↦ by ext; simp, fun y ↦ by ext; simp⟩
    tgt := P.tgt.trans
      ⟨fun x ↦ ⟨e x.1, fun y hy ↦ e.symm_apply_eq.mp (x.2 (e.symm y) (by
          change P.poset.order.le (e.symm (e x.1)) (e.symm y) at hy
          rwa [e.symm_apply_apply] at hy))⟩,
       fun y ↦ ⟨e.symm y.1, fun x hx ↦ e.eq_symm_apply.mpr (y.2 (e x) (by
          change P.poset.order.le (e.symm y.1) (e.symm (e x))
          rwa [e.symm_apply_apply]))⟩,
       fun x ↦ by ext; simp, fun y ↦ by ext; simp⟩ }⟩

@[simp] private lemma pack_srcN {V : Type} [Finite V] (P : InterfacePoset α V) :
    (pack P).2.srcN = P.srcN := rfl

@[simp] private lemma pack_tgtN {V : Type} [Finite V] (P : InterfacePoset α V) :
    (pack P).2.tgtN = P.tgtN := rfl

private lemma iso_pack {V : Type} [Finite V] (P : InterfacePoset α V) : Iso P (pack P).2 :=
  let _ := Fintype.ofFinite V
  let e := Fintype.equivFin V
  ⟨rfl, rfl, e,
    fun x ↦ by
      change P.poset.label (e.symm (e x)) = P.poset.label x
      rw [e.symm_apply_apply],
    fun x y ↦ by
      change P.poset.order.le (e.symm (e x)) (e.symm (e y)) ↔ P.poset.order.le x y
      rw [e.symm_apply_apply, e.symm_apply_apply],
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma exists_min_le {V : Type} [Finite V] (o : PartialOrder V) (x : V) :
    ∃ m : V, o.le m x ∧ ∀ y : V, o.le y m → y = m := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter (o.le · x)
  obtain ⟨m, hmS, hmin⟩ := Finset.exists_min_image S (fun y ↦ (Finset.univ.filter (o.le · y)).card)
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, o.le_refl _⟩⟩
  refine ⟨m, (Finset.mem_filter.mp hmS).2, fun y hym ↦ ?_⟩
  have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    o.le_trans _ _ _ hym (Finset.mem_filter.mp hmS).2⟩
  by_contra hne
  have hsub : Finset.univ.filter (o.le · y) ⊂ Finset.univ.filter (o.le · m) :=
    (Finset.ssubset_iff_of_subset fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      o.le_trans _ _ _ (Finset.mem_filter.mp hz).2 hym⟩).mpr ⟨m,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, o.le_refl _⟩, fun hm ↦ hne (o.le_antisymm _ _ hym
        (Finset.mem_filter.mp hm).2)⟩
  exact (Finset.card_lt_card hsub).not_ge (hmin y hyS)

private lemma exists_le_max {V : Type} [Finite V] (o : PartialOrder V) (x : V) :
    ∃ m : V, o.le x m ∧ ∀ y : V, o.le m y → y = m :=
  exists_min_le {
    le := fun a b ↦ o.le b a
    lt := fun a b ↦ o.le b a ∧ ¬o.le a b
    lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
    le_refl := o.le_refl
    le_trans := fun _ _ _ h₁ h₂ ↦ o.le_trans _ _ _ h₂ h₁
    le_antisymm := fun _ _ h₁ h₂ ↦ o.le_antisymm _ _ h₂ h₁ } x

/-- Discrete partial order on `V` (`a ≤ b ↔ a = b`). -/
@[instance_reducible] def discreteOrder (V : Type*) : PartialOrder V where
  le a b := a = b
  lt _ _ := False
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h₁, h₂⟩ ↦ h₂ h₁.symm⟩
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ _ := h₁

/-- Discrete raw interface poset of `n` incomparable vertices labelled by `lab`. -/
def discreteRaw (n : ℕ) (lab : Fin n → α) : Raw α :=
  ⟨n, {
    poset := ⟨lab, discreteOrder (Fin n)⟩
    srcN := n
    tgtN := n
    src := ⟨fun i ↦ ⟨i, fun _ h ↦ h⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
    tgt := ⟨fun i ↦ ⟨i, fun _ h ↦ h.symm⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩ }⟩

@[simp] private lemma discreteRaw_fst (n : ℕ) (lab : Fin n → α) : (discreteRaw n lab).1 = n := rfl
@[simp] private lemma discreteRaw_srcN (n : ℕ) (lab : Fin n → α) :
    (discreteRaw n lab).2.srcN = n := rfl
@[simp] private lemma discreteRaw_tgtN (n : ℕ) (lab : Fin n → α) :
    (discreteRaw n lab).2.tgtN = n := rfl
@[simp] private lemma discreteRaw_label (n : ℕ) (lab : Fin n → α) (i : Fin n) :
    (discreteRaw n lab).2.poset.label i = lab i := rfl
private lemma discreteRaw_src_val (n : ℕ) (lab : Fin n → α) (i : Fin n) :
    ((discreteRaw n lab).2.src i).1 = i := rfl
private lemma discreteRaw_tgt_val (n : ℕ) (lab : Fin n → α) (i : Fin n) :
    ((discreteRaw n lab).2.tgt i).1 = i := rfl

@[instance_reducible] private def glueOrd {V₁ V₂ : Type} (P : InterfacePoset α V₁)
    (Q : InterfacePoset α V₂) (h : P.tgtN = Q.srcN) :
    PartialOrder (V₁ ⊕ {y : V₂ // y ∉ Set.range (fun k ↦ (Q.src k).1)}) where
  le a b := match a, b with
    | .inl x₁, .inl x₂ => P.poset.order.le x₁ x₂
    | .inl x₁, .inr y₂ => ∃ j, P.poset.order.le x₁ (P.tgt j).1 ∧
        Q.poset.order.le (Q.src (Fin.cast h j)).1 y₂.1
    | .inr y₁, .inr y₂ => Q.poset.order.le y₁.1 y₂.1
    | .inr _, .inl _ => False
  lt a b := (match a, b with
    | .inl x₁, .inl x₂ => P.poset.order.le x₁ x₂
    | .inl x₁, .inr y₂ => ∃ j, P.poset.order.le x₁ (P.tgt j).1 ∧
        Q.poset.order.le (Q.src (Fin.cast h j)).1 y₂.1
    | .inr y₁, .inr y₂ => Q.poset.order.le y₁.1 y₂.1
    | .inr _, .inl _ => False) ∧ ¬(match b, a with
    | .inl x₁, .inl x₂ => P.poset.order.le x₁ x₂
    | .inl x₁, .inr y₂ => ∃ j, P.poset.order.le x₁ (P.tgt j).1 ∧
        Q.poset.order.le (Q.src (Fin.cast h j)).1 y₂.1
    | .inr y₁, .inr y₂ => Q.poset.order.le y₁.1 y₂.1
    | .inr _, .inl _ => False)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl a := by
    cases a with | inl _ => exact P.poset.order.le_refl _ | inr _ => exact Q.poset.order.le_refl _
  le_trans a b c hab hbc := by
    cases a with
    | inr _ =>
      cases b with
      | inl _ => exact absurd hab False.elim
      | inr _ =>
        cases c with
        | inl _ => exact absurd hbc False.elim
        | inr _ => exact Q.poset.order.le_trans _ _ _ hab hbc
    | inl x₁ => cases b with
      | inl x₂ => cases c with
        | inl x₃ => exact P.poset.order.le_trans _ _ _ hab hbc
        | inr y₃ => exact let ⟨j, h2j, hj3⟩ := hbc; ⟨j, P.poset.order.le_trans _ _ _ hab h2j, hj3⟩
      | inr y₂ => cases c with
        | inl _ => exact absurd hbc False.elim
        | inr y₃ => exact let ⟨j, h1j, hj2⟩ := hab; ⟨j, h1j, Q.poset.order.le_trans _ _ _ hj2 hbc⟩
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> try contradiction
    · exact congrArg Sum.inl (P.poset.order.le_antisymm _ _ hab hba)
    · exact congrArg Sum.inr (Subtype.ext (Q.poset.order.le_antisymm _ _ hab hba))

private noncomputable def glueInrMap {V₁ V₂ : Type} (P : InterfacePoset α V₁)
    (Q : InterfacePoset α V₂) (h : P.tgtN = Q.srcN) (y : V₂) :
    V₁ ⊕ {z : V₂ // z ∉ Set.range (fun k ↦ (Q.src k).1)} :=
  have := Classical.propDecidable (∃ j : Fin P.tgtN, (Q.src (Fin.cast h j)).1 = y)
  if hy : ∃ j : Fin P.tgtN, (Q.src (Fin.cast h j)).1 = y then Sum.inl (P.tgt hy.choose).1
  else Sum.inr ⟨y, fun ⟨k, hk⟩ ↦ hy ⟨Fin.cast h.symm k, by simpa using hk⟩⟩

private lemma glueInrMap_eq_inl {V₁ V₂ : Type} (P : InterfacePoset α V₁)
    (Q : InterfacePoset α V₂) (h : P.tgtN = Q.srcN) (y : V₂)
    (j : Fin P.tgtN) (hj : (Q.src (Fin.cast h j)).1 = y) :
    glueInrMap P Q h y = Sum.inl (P.tgt j).1 := by
  have hy : ∃ j' : Fin P.tgtN, (Q.src (Fin.cast h j')).1 = y := ⟨j, hj⟩
  unfold glueInrMap; simp only [hy, ↓reduceDIte]; congr 1
  exact congrArg (fun k ↦ (P.tgt k).1)
    (Fin.cast_injective h (Q.src.injective (Subtype.ext (hy.choose_spec.trans hj.symm))))

private lemma glueInrMap_eq_inr {V₁ V₂ : Type} (P : InterfacePoset α V₁)
    (Q : InterfacePoset α V₂) (h : P.tgtN = Q.srcN) (y : V₂)
    (hnot : ¬∃ j : Fin P.tgtN, (Q.src (Fin.cast h j)).1 = y) :
    ∃ hy, glueInrMap P Q h y = Sum.inr ⟨y, hy⟩ := by
  refine ⟨fun ⟨k, hk⟩ ↦ hnot ⟨Fin.cast h.symm k, by simpa using hk⟩, ?_⟩
  unfold glueInrMap; simp only [hnot, ↓reduceDIte]

private lemma glueInrMap_inj {V₁ V₂ : Type} (P : InterfacePoset α V₁)
    (Q : InterfacePoset α V₂) (h : P.tgtN = Q.srcN) :
    Function.Injective (glueInrMap P Q h) := by
  intro y₁ y₂ heq
  by_cases h1 : ∃ j : Fin P.tgtN, (Q.src (Fin.cast h j)).1 = y₁ <;>
    by_cases h2 : ∃ j : Fin P.tgtN, (Q.src (Fin.cast h j)).1 = y₂
  · rcases h1 with ⟨j₁, hj₁⟩; rcases h2 with ⟨j₂, hj₂⟩
    rw [glueInrMap_eq_inl P Q h y₁ j₁ hj₁, glueInrMap_eq_inl P Q h y₂ j₂ hj₂] at heq
    have heq' : j₁ = j₂ := P.tgt.injective (Subtype.ext (Sum.inl.inj heq))
    exact hj₁.symm.trans ((congrArg (fun j ↦ (Q.src (Fin.cast h j)).1) heq').trans hj₂)
  · rcases h1 with ⟨j₁, hj₁⟩; rcases glueInrMap_eq_inr P Q h y₂ h2 with ⟨_, hEq₂⟩
    rw [glueInrMap_eq_inl P Q h y₁ j₁ hj₁, hEq₂] at heq; nomatch heq
  · rcases h2 with ⟨j₂, hj₂⟩; rcases glueInrMap_eq_inr P Q h y₁ h1 with ⟨_, hEq₁⟩
    rw [hEq₁, glueInrMap_eq_inl P Q h y₂ j₂ hj₂] at heq; nomatch heq
  · rcases glueInrMap_eq_inr P Q h y₁ h1 with ⟨_, hEq₁⟩
    rcases glueInrMap_eq_inr P Q h y₂ h2 with ⟨_, hEq₂⟩
    rw [hEq₁, hEq₂] at heq; exact congrArg Subtype.val (Sum.inr.inj heq)

private def glueSrcFun {V₁ V₂ : Type} (P : InterfacePoset α V₁) (Q : InterfacePoset α V₂)
    (h : P.tgtN = Q.srcN) (i : Fin P.srcN) :
    {z : V₁ ⊕ {y : V₂ // y ∉ Set.range (fun k ↦ (Q.src k).1)} //
      ∀ w, (glueOrd P Q h).le w z → w = z} :=
  ⟨.inl (P.src i).1, fun w hw ↦ by
    cases w with
    | inr _ => exact absurd hw False.elim
    | inl x => exact congrArg Sum.inl ((P.src i).2 x hw)⟩

private lemma glueSrc_bij {V₁ V₂ : Type} [Finite V₁] [Finite V₂]
    (P : InterfacePoset α V₁) (Q : InterfacePoset α V₂) (h : P.tgtN = Q.srcN) :
    Function.Bijective (glueSrcFun P Q h) := by
  refine ⟨fun _ _ heq ↦ P.src.injective (Subtype.ext (Sum.inl.inj (congrArg Subtype.val heq))), ?_⟩
  rintro ⟨z, hz⟩; cases z with
  | inl x =>
    obtain ⟨m, hmx, hmmin⟩ := exists_min_le P.poset.order x
    let i := P.src.symm ⟨m, hmmin⟩
    have hmi : (P.src i).1 = m := congrArg Subtype.val (P.src.apply_symm_apply ⟨m, hmmin⟩)
    exact ⟨i, Subtype.ext (hz (.inl (P.src i).1) (hmi ▸ hmx))⟩
  | inr y =>
    obtain ⟨m, hmy, hmmin⟩ := exists_min_le Q.poset.order y.1
    let k := Q.src.symm ⟨m, hmmin⟩
    have hmk : (Q.src k).1 = m := congrArg Subtype.val (Q.src.apply_symm_apply ⟨m, hmmin⟩)
    let j := Fin.cast h.symm k
    have hle : (glueOrd P Q h).le (.inl (P.tgt j).1) (.inr y) :=
      ⟨j, P.poset.order.le_refl _, by simpa [j, hmk] using hmy⟩
    exact absurd (hz _ hle) (by intro hEq; nomatch hEq)

private noncomputable def glueTgtFun {V₁ V₂ : Type} (P : InterfacePoset α V₁)
    (Q : InterfacePoset α V₂) (h : P.tgtN = Q.srcN) (m : Fin Q.tgtN) :
    {z : V₁ ⊕ {y : V₂ // y ∉ Set.range (fun k ↦ (Q.src k).1)} //
      ∀ w, (glueOrd P Q h).le z w → w = z} :=
  ⟨glueInrMap P Q h (Q.tgt m).1, fun w hw ↦ by
    classical
    by_cases hm : ∃ j : Fin P.tgtN, (Q.src (Fin.cast h j)).1 = (Q.tgt m).1
    · rcases hm with ⟨j, hj⟩
      rw [glueInrMap_eq_inl P Q h (Q.tgt m).1 j hj] at hw ⊢
      cases w with
      | inl x => exact congrArg Sum.inl ((P.tgt j).2 x hw)
      | inr y =>
        rcases hw with ⟨j', hjj', hj'y⟩
        have heq : j = j' := P.tgt.injective (Subtype.ext ((P.tgt j).2 (P.tgt j').1 hjj').symm)
        rw [← heq, hj] at hj'y
        have hyq : y.1 = (Q.tgt m).1 := (Q.tgt m).2 y.1 hj'y
        exact absurd ⟨Fin.cast h j, hj.trans hyq.symm⟩ y.2
    · rcases glueInrMap_eq_inr P Q h (Q.tgt m).1 hm with ⟨_, hEq⟩
      rw [hEq] at hw ⊢
      cases w with
      | inl _ => exact absurd hw False.elim
      | inr y => exact congrArg Sum.inr (Subtype.ext ((Q.tgt m).2 y.1 hw))⟩

private lemma glueTgt_bij {V₁ V₂ : Type} [Finite V₁] [Finite V₂]
    (P : InterfacePoset α V₁) (Q : InterfacePoset α V₂) (h : P.tgtN = Q.srcN) :
    Function.Bijective (glueTgtFun P Q h) := by
  classical
  refine ⟨fun _ _ heq ↦
    Q.tgt.injective (Subtype.ext (glueInrMap_inj P Q h (congrArg Subtype.val heq))), ?_⟩
  rintro ⟨z, hz⟩; cases z with
  | inr y =>
    obtain ⟨m, hym, hmmax⟩ := exists_le_max Q.poset.order y.1
    let q := Q.tgt.symm ⟨m, hmmax⟩
    have hmq : (Q.tgt q).1 = m := congrArg Subtype.val (Q.tgt.apply_symm_apply ⟨m, hmmax⟩)
    have hnot : ¬∃ j : Fin P.tgtN, (Q.src (Fin.cast h j)).1 = (Q.tgt q).1 := by
      rintro ⟨j, hj⟩
      exact y.2 ⟨Fin.cast h j, ((Q.src (Fin.cast h j)).2 y.1 (hj ▸ hmq ▸ hym)).symm⟩
    rcases glueInrMap_eq_inr P Q h (Q.tgt q).1 hnot with ⟨hyq, hEq⟩
    have hle : (glueOrd P Q h).le (.inr y) (glueTgtFun P Q h q).1 := by
      change (glueOrd P Q h).le (.inr y) (glueInrMap P Q h (Q.tgt q).1)
      rw [hEq]; change Q.poset.order.le y.1 (Q.tgt q).1; rw [hmq]; exact hym
    exact ⟨q, Subtype.ext (hz _ hle)⟩
  | inl x =>
    obtain ⟨mx, hxj, hjmax⟩ := exists_le_max P.poset.order x
    let j := P.tgt.symm ⟨mx, hjmax⟩
    have hmj : (P.tgt j).1 = mx := congrArg Subtype.val (P.tgt.apply_symm_apply ⟨mx, hjmax⟩)
    have hxz : x = (P.tgt j).1 := Sum.inl.inj (hz (.inl (P.tgt j).1) (hmj ▸ hxj)).symm
    obtain ⟨m, hqm, hmmax⟩ := exists_le_max Q.poset.order (Q.src (Fin.cast h j)).1
    let q := Q.tgt.symm ⟨m, hmmax⟩
    have hmq : (Q.tgt q).1 = m := congrArg Subtype.val (Q.tgt.apply_symm_apply ⟨m, hmmax⟩)
    by_cases hex : ∃ j' : Fin P.tgtN, (Q.src (Fin.cast h j')).1 = (Q.tgt q).1
    · rcases hex with ⟨j', hj'⟩
      have hjj' : (Q.src (Fin.cast h j)).1 = (Q.src (Fin.cast h j')).1 :=
        (Q.src (Fin.cast h j')).2 (Q.src (Fin.cast h j)).1 (hj' ▸ hmq ▸ hqm)
      have heqj : j = j' := Fin.cast_injective h (Q.src.injective (Subtype.ext hjj'))
      refine ⟨q, Subtype.ext ?_⟩
      change glueInrMap P Q h (Q.tgt q).1 = Sum.inl x
      rw [glueInrMap_eq_inl P Q h (Q.tgt q).1 j' hj', ← heqj, ← hxz]
    · rcases glueInrMap_eq_inr P Q h (Q.tgt q).1 hex with ⟨_, hEq⟩
      have hcontra := hz (glueInrMap P Q h (Q.tgt q).1) (by
        rw [hEq]; exact ⟨j, hxz ▸ P.poset.order.le_refl _, hmq ▸ hqm⟩)
      rw [hEq] at hcontra; nomatch hcontra

private noncomputable def glueData {V₁ V₂ : Type} [Finite V₁] [Finite V₂]
    (P : InterfacePoset α V₁) (Q : InterfacePoset α V₂) (h : P.tgtN = Q.srcN) :
    InterfacePoset α (V₁ ⊕ {y : V₂ // y ∉ Set.range (fun k ↦ (Q.src k).1)}) where
  poset := ⟨Sum.elim P.poset.label (fun y ↦ Q.poset.label y.1), glueOrd P Q h⟩
  srcN := P.srcN
  tgtN := Q.tgtN
  src := Equiv.ofBijective (glueSrcFun P Q h) (glueSrc_bij P Q h)
  tgt := Equiv.ofBijective (glueTgtFun P Q h) (glueTgt_bij P Q h)

private lemma glueData_tgt_eq_inl {V₁ V₂ : Type} [Finite V₁] [Finite V₂]
    (P : InterfacePoset α V₁) (Q : InterfacePoset α V₂) (h : P.tgtN = Q.srcN)
    (m : Fin Q.tgtN) (j : Fin P.tgtN) (hj : (Q.src (Fin.cast h j)).1 = (Q.tgt m).1) :
    ((glueData P Q h).tgt m).1 = Sum.inl (P.tgt j).1 :=
  glueInrMap_eq_inl P Q h (Q.tgt m).1 j hj

private lemma glueData_tgt_eq_inr {V₁ V₂ : Type} [Finite V₁] [Finite V₂]
    (P : InterfacePoset α V₁) (Q : InterfacePoset α V₂) (h : P.tgtN = Q.srcN)
    (m : Fin Q.tgtN) (hnot : ¬∃ j : Fin P.tgtN, (Q.src (Fin.cast h j)).1 = (Q.tgt m).1) :
    ∃ hy, ((glueData P Q h).tgt m).1 = Sum.inr ⟨(Q.tgt m).1, hy⟩ :=
  glueInrMap_eq_inr P Q h (Q.tgt m).1 hnot

private lemma glueData_label_tgt {V₁ V₂ : Type} [Finite V₁] [Finite V₂]
    (P : InterfacePoset α V₁) (Q : InterfacePoset α V₂) (h : P.tgtN = Q.srcN)
    (hl : ∀ j, Q.poset.label (Q.src (Fin.cast h j)).1 = P.poset.label (P.tgt j).1)
    (m : Fin Q.tgtN) :
    (glueData P Q h).poset.label ((glueData P Q h).tgt m).1 = Q.poset.label (Q.tgt m).1 := by
  by_cases hex : ∃ j : Fin P.tgtN, (Q.src (Fin.cast h j)).1 = (Q.tgt m).1
  · rcases hex with ⟨j, hj⟩; rw [glueData_tgt_eq_inl P Q h m j hj]
    exact (hl j).symm.trans (congrArg Q.poset.label hj)
  · rcases glueData_tgt_eq_inr P Q h m hex with ⟨_, hEq⟩; rw [hEq]; rfl

private lemma glueData_le_inl_tgt {V₁ V₂ : Type} [Finite V₁] [Finite V₂]
    (P : InterfacePoset α V₁) (Q : InterfacePoset α V₂) (h : P.tgtN = Q.srcN)
    (x₁ : V₁) (m : Fin Q.tgtN) :
    (glueData P Q h).poset.order.le (.inl x₁) ((glueData P Q h).tgt m).1 ↔
      ∃ j, P.poset.order.le x₁ (P.tgt j).1 ∧
        Q.poset.order.le (Q.src (Fin.cast h j)).1 (Q.tgt m).1 := by
  by_cases hex : ∃ j : Fin P.tgtN, (Q.src (Fin.cast h j)).1 = (Q.tgt m).1
  · rcases hex with ⟨j, hj⟩; rw [glueData_tgt_eq_inl P Q h m j hj]
    change P.poset.order.le x₁ (P.tgt j).1 ↔ _
    refine ⟨fun hx ↦ ⟨j, hx, hj ▸ Q.poset.order.le_refl _⟩, fun ⟨j', hx', hj'⟩ ↦ ?_⟩
    have hjj' : (Q.src (Fin.cast h j')).1 = (Q.src (Fin.cast h j)).1 :=
      (Q.src (Fin.cast h j)).2 (Q.src (Fin.cast h j')).1 (hj.symm ▸ hj')
    obtain rfl : j' = j := Fin.cast_injective h (Q.src.injective (Subtype.ext hjj'))
    exact hx'
  · rcases glueData_tgt_eq_inr P Q h m hex with ⟨_, hEq⟩; rw [hEq]; rfl

private lemma glueData_le_inr_tgt {V₁ V₂ : Type} [Finite V₁] [Finite V₂]
    (P : InterfacePoset α V₁) (Q : InterfacePoset α V₂) (h : P.tgtN = Q.srcN)
    (y₁ : {y : V₂ // y ∉ Set.range (fun k ↦ (Q.src k).1)}) (m : Fin Q.tgtN) :
    (glueData P Q h).poset.order.le (.inr y₁) ((glueData P Q h).tgt m).1 ↔
      Q.poset.order.le y₁.1 (Q.tgt m).1 := by
  by_cases hex : ∃ j : Fin P.tgtN, (Q.src (Fin.cast h j)).1 = (Q.tgt m).1
  · rcases hex with ⟨j, hj⟩; rw [glueData_tgt_eq_inl P Q h m j hj]
    change False ↔ Q.poset.order.le y₁.1 (Q.tgt m).1
    refine ⟨False.elim, fun hle ↦ ?_⟩
    have hy : y₁.1 = (Q.src (Fin.cast h j)).1 :=
      (Q.src (Fin.cast h j)).2 y₁.1 (hj.symm ▸ hle)
    exact y₁.2 ⟨Fin.cast h j, hy.symm⟩
  · rcases glueData_tgt_eq_inr P Q h m hex with ⟨_, hEq⟩; rw [hEq]; rfl

/-- Packed finite interface-glued representative of `P` and `Q`. -/
noncomputable def glueRaw (P Q : Raw α) (h : P.2.tgtN = Q.2.srcN) : Raw α :=
  pack (glueData P.2 Q.2 h)

@[simp] private lemma glueRaw_srcN (P Q : Raw α) (h : P.2.tgtN = Q.2.srcN) :
    (glueRaw P Q h).2.srcN = P.2.srcN := rfl

@[simp] private lemma glueRaw_tgtN (P Q : Raw α) (h : P.2.tgtN = Q.2.srcN) :
    (glueRaw P Q h).2.tgtN = Q.2.tgtN := rfl

private lemma glueData_congr {V₁ V₂ V₁' V₂' : Type} [Finite V₁] [Finite V₂]
    [Finite V₁'] [Finite V₂'] {P₁ : InterfacePoset α V₁} {P₂ : InterfacePoset α V₁'}
    {Q₁ : InterfacePoset α V₂} {Q₂ : InterfacePoset α V₂'}
    (hP : Iso P₁ P₂) (hQ : Iso Q₁ Q₂) (h₁ : P₁.tgtN = Q₁.srcN) (h₂ : P₂.tgtN = Q₂.srcN) :
    Iso (glueData P₁ Q₁ h₁) (glueData P₂ Q₂ h₂) := by
  rcases hP with ⟨hsP, htP, eP, hlP, hoP, hsrcP, htgtP⟩
  rcases hQ with ⟨hsQ, htQ, eQ, hlQ, hoQ, hsrcQ, htgtQ⟩
  let eSub : {y : V₂ // y ∉ Set.range (fun k ↦ (Q₁.src k).1)} ≃
      {y : V₂' // y ∉ Set.range (fun k ↦ (Q₂.src k).1)} :=
    { toFun := fun y ↦ ⟨eQ y.1, fun ⟨k, hk⟩ ↦ y.2 ⟨Fin.cast hsQ.symm k,
        eQ.injective (by rw [hsrcQ]; simpa using hk)⟩⟩
      invFun := fun y ↦ ⟨eQ.symm y.1, fun ⟨k, hk⟩ ↦ y.2 ⟨Fin.cast hsQ k, by
        change (Q₂.src (Fin.cast hsQ k)).1 = y.1
        have hk' : (Q₁.src k).1 = eQ.symm y.1 := hk
        rw [← hsrcQ, hk', eQ.apply_symm_apply]⟩⟩
      left_inv := fun y ↦ Subtype.ext (eQ.symm_apply_apply _)
      right_inv := fun y ↦ Subtype.ext (eQ.apply_symm_apply _) }
  let e := Equiv.sumCongr eP eSub
  refine ⟨hsP, htQ, e, ?_, ?_, fun i ↦ congrArg Sum.inl (hsrcP i), fun m ↦ ?_⟩
  · rintro (x | y)
    · exact hlP x
    · exact hlQ y.1
  · rintro (x₁ | y₁) (x₂ | y₂)
    · exact hoP x₁ x₂
    · change (∃ j₂, P₂.poset.order.le (eP x₁) (P₂.tgt j₂).1 ∧
          Q₂.poset.order.le (Q₂.src (Fin.cast h₂ j₂)).1 (eQ y₂.1)) ↔
        ∃ j₁, P₁.poset.order.le x₁ (P₁.tgt j₁).1 ∧
          Q₁.poset.order.le (Q₁.src (Fin.cast h₁ j₁)).1 y₂.1
      refine ⟨fun ⟨j₂, h1, h2⟩ ↦ ⟨Fin.cast htP.symm j₂, ?_, ?_⟩,
        fun ⟨j₁, h1, h2⟩ ↦ ⟨Fin.cast htP j₁, ?_, ?_⟩⟩
      · rw [← hoP, htgtP]; simpa using h1
      · rw [← hoQ, hsrcQ]; simpa using h2
      · rw [← htgtP, hoP]; exact h1
      · have hcast : Fin.cast h₂ (Fin.cast htP j₁) = Fin.cast hsQ (Fin.cast h₁ j₁) := rfl
        rw [hcast, ← hsrcQ, hoQ]; exact h2
    · exact Iff.rfl
    · exact hoQ y₁.1 y₂.1
  · let m₁ : Fin Q₁.tgtN := m
    let m₂ : Fin Q₂.tgtN := Fin.cast htQ m₁
    have hm₂ : (Fin.cast htQ m : Fin (glueData P₂ Q₂ h₂).tgtN) = m₂ := Fin.ext rfl
    change e ((glueData P₁ Q₁ h₁).tgt m₁).1 = ((glueData P₂ Q₂ h₂).tgt (Fin.cast htQ m)).1
    rw [hm₂]
    by_cases hex₁ : ∃ j₁ : Fin P₁.tgtN, (Q₁.src (Fin.cast h₁ j₁)).1 = (Q₁.tgt m₁).1
    · rcases hex₁ with ⟨j₁, hj₁⟩
      have hj₂ : (Q₂.src (Fin.cast h₂ (Fin.cast htP j₁))).1 = (Q₂.tgt m₂).1 := by
        have hcast : Fin.cast h₂ (Fin.cast htP j₁) = Fin.cast hsQ (Fin.cast h₁ j₁) := rfl
        rw [hcast, ← hsrcQ, hj₁]; exact htgtQ m₁
      rw [glueData_tgt_eq_inl P₁ Q₁ h₁ m₁ j₁ hj₁,
        glueData_tgt_eq_inl P₂ Q₂ h₂ m₂ (Fin.cast htP j₁) hj₂]
      exact congrArg Sum.inl (htgtP j₁)
    · have hex₂ : ¬∃ j₂ : Fin P₂.tgtN, (Q₂.src (Fin.cast h₂ j₂)).1 = (Q₂.tgt m₂).1 := by
        rintro ⟨j₂, hj₂⟩; refine hex₁ ⟨Fin.cast htP.symm j₂, eQ.injective ?_⟩
        have hcast : Fin.cast hsQ (Fin.cast h₁ (Fin.cast htP.symm j₂)) = Fin.cast h₂ j₂ := rfl
        rw [hsrcQ, hcast, hj₂]; exact (htgtQ m₁).symm
      rcases glueData_tgt_eq_inr P₁ Q₁ h₁ m₁ hex₁ with ⟨_, hEq₁⟩
      rcases glueData_tgt_eq_inr P₂ Q₂ h₂ m₂ hex₂ with ⟨_, hEq₂⟩
      rw [hEq₁, hEq₂]; exact congrArg Sum.inr (Subtype.ext (htgtQ m₁))

private lemma glueRaw_congr {P₁ P₂ Q₁ Q₂ : Raw α} (hP : Iso P₁.2 P₂.2) (hQ : Iso Q₁.2 Q₂.2)
    (h₁ : P₁.2.tgtN = Q₁.2.srcN) (h₂ : P₂.2.tgtN = Q₂.2.srcN) :
    Iso (glueRaw P₁ Q₁ h₁).2 (glueRaw P₂ Q₂ h₂).2 :=
  iso_trans (iso_symm (iso_pack _)) (iso_trans (glueData_congr hP hQ h₁ h₂) (iso_pack _))

private lemma glueData_left_id (P : Raw α) :
    Iso (glueData (discreteRaw P.2.srcN (fun i ↦ P.2.poset.label (P.2.src i).1)).2 P.2 rfl)
      P.2 := by
  classical
  let D := discreteRaw P.2.srcN (fun i ↦ P.2.poset.label (P.2.src i).1)
  let e : (Fin P.2.srcN ⊕ {y : Fin P.1 // y ∉ Set.range (fun k ↦ (P.2.src k).1)}) ≃ Fin P.1 :=
    { toFun := Sum.elim (fun i ↦ (P.2.src i).1) Subtype.val
      invFun := fun x ↦ if hx : ∀ y, P.2.poset.order.le y x → y = x then .inl (P.2.src.symm ⟨x, hx⟩)
        else .inr ⟨x, fun ⟨k, hk⟩ ↦ hx (fun y hy ↦ by
          have hk' : (P.2.src k).1 = x := hk
          exact hk'.symm ▸ (P.2.src k).2 y (hk' ▸ hy))⟩
      left_inv := by
        rintro (i | y)
        · have hi := (P.2.src i).2; dsimp only; split_ifs with hx
          · exact congrArg Sum.inl (P.2.src.symm_apply_apply i)
          · exact absurd hi hx
        · have hnot : ¬∀ z, P.2.poset.order.le z y.1 → z = y.1 := fun hz ↦
            y.2 ⟨P.2.src.symm ⟨y.1, hz⟩, congrArg Subtype.val (P.2.src.apply_symm_apply ⟨y.1, hz⟩)⟩
          simp [hnot]
      right_inv := fun x ↦ by
        dsimp; split_ifs with hx
        · exact congrArg Subtype.val (P.2.src.apply_symm_apply ⟨x, hx⟩)
        · rfl }
  refine ⟨rfl, rfl, e, ?_, ?_, fun i ↦ ?_, fun m ↦ ?_⟩
  · rintro (i | y) <;> rfl
  · rintro (i₁ | y₁) (i₂ | y₂)
    · change P.2.poset.order.le (P.2.src i₁).1 (P.2.src i₂).1 ↔ i₁ = i₂
      exact ⟨fun h ↦ P.2.src.injective (Subtype.ext ((P.2.src i₂).2 _ h)),
        fun h ↦ h ▸ P.2.poset.order.le_refl _⟩
    · dsimp only [e, Sum.elim_inl]
      change P.2.poset.order.le (P.2.src i₁).1 y₂.1 ↔
          ∃ j, (discreteOrder (Fin P.2.srcN)).le i₁ j ∧ P.2.poset.order.le (P.2.src j).1 y₂.1
      exact ⟨fun h ↦ ⟨i₁, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
    · change P.2.poset.order.le y₁.1 (P.2.src i₂).1 ↔ False
      exact ⟨fun h ↦ y₁.2 ⟨i₂, ((P.2.src i₂).2 _ h).symm⟩, False.elim⟩
    · exact Iff.rfl
  · rfl
  · by_cases hex : ∃ j : Fin P.2.srcN, (P.2.src j).1 = (P.2.tgt m).1
    · rcases hex with ⟨j, hj⟩
      rw [glueData_tgt_eq_inl D.2 P.2 rfl m j hj]; exact hj
    · rcases glueData_tgt_eq_inr D.2 P.2 rfl m hex with ⟨_, hEq⟩; rw [hEq]; rfl

private lemma glueData_right_id (P : Raw α) :
    Iso (glueData P.2 (discreteRaw P.2.tgtN (fun j ↦ P.2.poset.label (P.2.tgt j).1)).2 rfl)
      P.2 := by
  let D := discreteRaw P.2.tgtN (fun j ↦ P.2.poset.label (P.2.tgt j).1)
  have hE : IsEmpty {y : Fin P.2.tgtN // y ∉ Set.range (fun k ↦ (D.2.src k).1)} :=
    ⟨fun y ↦ y.2 ⟨y.1, rfl⟩⟩
  refine ⟨rfl, rfl, @Equiv.sumEmpty _ _ hE, ?_, ?_, fun _ ↦ rfl, fun m ↦ ?_⟩
  · rintro (x | y)
    · rfl
    · exact hE.elim y
  · rintro (x₁ | y₁) (x₂ | y₂)
    · exact Iff.rfl
    · exact hE.elim y₂
    · exact hE.elim y₁
    · exact hE.elim y₁
  · rw [glueData_tgt_eq_inl P.2 D.2 rfl m m rfl]; rfl

private lemma glueData_assoc (P Q R : Raw α) (hpq : P.2.tgtN = Q.2.srcN)
    (hqr : Q.2.tgtN = R.2.srcN) :
    Iso (glueData (glueData P.2 Q.2 hpq) R.2 hqr) (glueData P.2 (glueData Q.2 R.2 hqr) hpq) := by
  let PQ := glueData P.2 Q.2 hpq; let QR := glueData Q.2 R.2 hqr
  let Q' := {y : Fin Q.1 // y ∉ Set.range (fun k ↦ (Q.2.src k).1)}
  let R' := {z : Fin R.1 // z ∉ Set.range (fun k ↦ (R.2.src k).1)}
  let QR' := {w : Fin Q.1 ⊕ R' // w ∉ Set.range (fun k ↦ (QR.src k).1)}
  let eQR' : Q' ⊕ R' ≃ QR' :=
    { toFun := Sum.elim (fun y ↦ ⟨.inl y.1, fun ⟨k, hk⟩ ↦ by
        have hk' : Sum.inl (Q.2.src k).1 = (Sum.inl y.1 : Fin Q.1 ⊕ R') := hk
        exact y.2 ⟨k, Sum.inl.inj hk'⟩⟩)
        (fun z ↦ ⟨.inr z, fun ⟨k, hk⟩ ↦ by
          have hk' : Sum.inl (Q.2.src k).1 = (Sum.inr z : Fin Q.1 ⊕ R') := hk
          nomatch hk'⟩)
      invFun := fun w ↦ match w with
        | ⟨.inl y, hy⟩ => .inl ⟨y, fun ⟨k, hk⟩ ↦ hy ⟨k, congrArg Sum.inl hk⟩⟩
        | ⟨.inr z, _⟩ => .inr z
      left_inv := by rintro (y | z) <;> rfl
      right_inv := by rintro ⟨(y | z), hz⟩ <;> rfl }
  let e : ((Fin P.1 ⊕ Q') ⊕ R') ≃ (Fin P.1 ⊕ QR') :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) eQR')
  refine ⟨rfl, rfl, e, ?_, ?_, fun i ↦ rfl, fun m ↦ ?_⟩
  · rintro ((x | y) | z) <;> rfl
  · rintro ((x₁ | y₁) | z₁) ((x₂ | y₂) | z₂) <;> try exact Iff.rfl
    · change (∃ j, P.2.poset.order.le x₁ (P.2.tgt j).1 ∧
            ∃ k, Q.2.poset.order.le (Q.2.src (Fin.cast hpq j)).1 (Q.2.tgt k).1 ∧
              R.2.poset.order.le (R.2.src (Fin.cast hqr k)).1 z₂.1) ↔
          ∃ k, PQ.poset.order.le (.inl x₁) (PQ.tgt k).1 ∧
            R.2.poset.order.le (R.2.src (Fin.cast hqr k)).1 z₂.1
      refine ⟨fun ⟨j, hx, k, hq, hr⟩ ↦
          ⟨k, (glueData_le_inl_tgt P.2 Q.2 hpq x₁ k).mpr ⟨j, hx, hq⟩, hr⟩,
        fun ⟨k, hpq', hr⟩ ↦ ?_⟩
      rcases (glueData_le_inl_tgt P.2 Q.2 hpq x₁ k).mp hpq' with ⟨j, hx, hq⟩
      exact ⟨j, hx, k, hq, hr⟩
    · change (∃ k, Q.2.poset.order.le y₁.1 (Q.2.tgt k).1 ∧
            R.2.poset.order.le (R.2.src (Fin.cast hqr k)).1 z₂.1) ↔
          ∃ k, PQ.poset.order.le (.inr y₁) (PQ.tgt k).1 ∧
            R.2.poset.order.le (R.2.src (Fin.cast hqr k)).1 z₂.1
      exact ⟨fun ⟨k, hq, hr⟩ ↦ ⟨k, (glueData_le_inr_tgt P.2 Q.2 hpq y₁ k).mpr hq, hr⟩,
        fun ⟨k, hpq', hr⟩ ↦ ⟨k, (glueData_le_inr_tgt P.2 Q.2 hpq y₁ k).mp hpq', hr⟩⟩
  · let mR : Fin R.2.tgtN := m
    let mQR : Fin QR.tgtN := mR
    let hPQR : P.2.tgtN = QR.srcN := hpq
    change e ((glueData PQ R.2 hqr).tgt mR).1 = ((glueData P.2 QR hPQR).tgt mQR).1
    by_cases hexR : ∃ k : Fin Q.2.tgtN, (R.2.src (Fin.cast hqr k)).1 = (R.2.tgt mR).1
    · rcases hexR with ⟨k, hk⟩
      rw [glueData_tgt_eq_inl PQ R.2 hqr mR k hk]
      have hQR_m : (QR.tgt mR).1 = Sum.inl (Q.2.tgt k).1 :=
        glueData_tgt_eq_inl Q.2 R.2 hqr mR k hk
      by_cases hexQ : ∃ j : Fin P.2.tgtN, (Q.2.src (Fin.cast hpq j)).1 = (Q.2.tgt k).1
      · rcases hexQ with ⟨j, hj⟩
        have hP_QR : (QR.src (Fin.cast hPQR j)).1 = (QR.tgt mQR).1 := by
          change Sum.inl (Q.2.src (Fin.cast hpq j)).1 = (QR.tgt mR).1
          rw [hQR_m]; exact congrArg Sum.inl hj
        rw [glueData_tgt_eq_inl P.2 QR hPQR mQR j hP_QR,
          glueData_tgt_eq_inl P.2 Q.2 hpq k j hj]; rfl
      · have hnotQR : ¬∃ j : Fin P.2.tgtN, (QR.src (Fin.cast hPQR j)).1 = (QR.tgt mQR).1 := by
          rintro ⟨j, hj⟩
          have hj' : Sum.inl (Q.2.src (Fin.cast hpq j)).1 = (QR.tgt mR).1 := hj
          rw [hQR_m] at hj'; exact hexQ ⟨j, Sum.inl.inj hj'⟩
        rcases glueData_tgt_eq_inr P.2 Q.2 hpq k hexQ with ⟨_, hPQ⟩
        rcases glueData_tgt_eq_inr P.2 QR hPQR mQR hnotQR with ⟨_, hP_QR⟩
        rw [hPQ, hP_QR]; exact congrArg Sum.inr (Subtype.ext hQR_m.symm)
    · have hnotQR : ¬∃ j : Fin P.2.tgtN, (QR.src (Fin.cast hPQR j)).1 = (QR.tgt mQR).1 := by
        rintro ⟨j, hj⟩
        rcases glueData_tgt_eq_inr Q.2 R.2 hqr mR hexR with ⟨_, hQR⟩
        have hj' : Sum.inl (Q.2.src (Fin.cast hpq j)).1 = (QR.tgt mR).1 := hj
        rw [hQR] at hj'; nomatch hj'
      rcases glueData_tgt_eq_inr PQ R.2 hqr mR hexR with ⟨_, hEq₁⟩
      rcases glueData_tgt_eq_inr P.2 QR hPQR mQR hnotQR with ⟨_, hEq₂⟩
      rcases glueData_tgt_eq_inr Q.2 R.2 hqr mR hexR with ⟨_, hQR⟩
      rw [hEq₁, hEq₂]; exact congrArg Sum.inr (Subtype.ext hQR.symm)

end InterfacePoset

/-- Pomsets with interfaces (`ex:pomset`(3)): finite labelled posets with ordered minimal and
maximal interfaces. -/
abbrev InterfacePomset (α : Type u) : Type u := Quotient (InterfacePoset.rawSetoid α)

namespace InterfacePomset
open InterfacePoset
variable {α : Type u}

/-- Raw interface-gluing multioperation on representatives in `Raw α`. -/
noncomputable def rawMcomp (P Q : Raw α) : Set (InterfacePomset α) :=
  {r | ∃ (h : P.2.tgtN = Q.2.srcN),
    (∀ j, Q.2.poset.label (Q.2.src (Fin.cast h j)).1 = P.2.poset.label (P.2.tgt j).1) ∧
    r = Quotient.mk (rawSetoid α) (glueRaw P Q h)}

lemma rawMcomp_congr {P₁ P₂ Q₁ Q₂ : Raw α}
    (hP : (rawSetoid α).r P₁ P₂) (hQ : (rawSetoid α).r Q₁ Q₂) :
    rawMcomp P₁ Q₁ = rawMcomp P₂ Q₂ := by
  ext r; simp only [rawMcomp, Set.mem_ofPred_eq]
  rcases hP with ⟨hsP, htP, eP, hlP, hoP, hsrcP, htgtP⟩
  rcases hQ with ⟨hsQ, htQ, eQ, hlQ, hoQ, hsrcQ, htgtQ⟩
  refine ⟨fun ⟨h₁, hl₁, hr⟩ ↦ ?_, fun ⟨h₂, hl₂, hr⟩ ↦ ?_⟩
  · have h₂ : P₂.2.tgtN = Q₂.2.srcN := htP.symm.trans (h₁.trans hsQ)
    refine ⟨h₂, fun j ↦ ?_, hr.trans (Quotient.sound (glueRaw_congr
      ⟨hsP, htP, eP, hlP, hoP, hsrcP, htgtP⟩ ⟨hsQ, htQ, eQ, hlQ, hoQ, hsrcQ, htgtQ⟩ h₁ h₂))⟩
    have hEq := hl₁ (Fin.cast htP.symm j)
    have hsrc : (Q₂.2.src (Fin.cast h₂ j)).1 =
        eQ (Q₁.2.src (Fin.cast h₁ (Fin.cast htP.symm j))).1 := by
      have hcast : Fin.cast h₂ j = Fin.cast hsQ (Fin.cast h₁ (Fin.cast htP.symm j)) := rfl
      rw [hcast, hsrcQ]
    have htgt : (P₂.2.tgt j).1 = eP (P₁.2.tgt (Fin.cast htP.symm j)).1 := by
      simpa using (htgtP (Fin.cast htP.symm j)).symm
    rw [hsrc, htgt, hlQ, hlP]; exact hEq
  · have h₁ : P₁.2.tgtN = Q₁.2.srcN := htP.trans (h₂.trans hsQ.symm)
    refine ⟨h₁, fun j ↦ ?_, hr.trans (Quotient.sound (glueRaw_congr
      ⟨hsP, htP, eP, hlP, hoP, hsrcP, htgtP⟩ ⟨hsQ, htQ, eQ, hlQ, hoQ, hsrcQ, htgtQ⟩ h₁ h₂)).symm⟩
    have hEq := hl₂ (Fin.cast htP j)
    have hsrc : (Q₂.2.src (Fin.cast h₂ (Fin.cast htP j))).1 =
        eQ (Q₁.2.src (Fin.cast h₁ j)).1 := by
      have hcast : Fin.cast h₂ (Fin.cast htP j) = Fin.cast hsQ (Fin.cast h₁ j) := rfl
      rw [hcast, hsrcQ]
    rw [← hlQ (Q₁.2.src (Fin.cast h₁ j)).1, ← hsrc, ← hlP (P₁.2.tgt j).1, htgtP]; exact hEq

lemma leftMapRaw_congr {P₁ P₂ : Raw α} (hP : (rawSetoid α).r P₁ P₂) :
    (rawSetoid α).r
      (discreteRaw P₁.2.srcN (fun i ↦ P₁.2.poset.label (P₁.2.src i).1))
      (discreteRaw P₂.2.srcN (fun i ↦ P₂.2.poset.label (P₂.2.src i).1)) := by
  dsimp only [rawSetoid, Iso, discreteRaw]
  rcases hP with ⟨hs, _, e, hl, _, hsrc, _⟩
  let ef : Fin P₁.2.srcN ≃ Fin P₂.2.srcN :=
    ⟨Fin.cast hs, Fin.cast hs.symm, fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
  refine ⟨hs, hs, ef, fun i ↦ ?_, fun i j ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · dsimp only [ef]; rw [← hl (P₁.2.src i).1, hsrc]; rfl
  · change Fin.cast hs i = Fin.cast hs j ↔ i = j
    exact ⟨fun h ↦ Fin.cast_injective hs h, congrArg _⟩

lemma rightMapRaw_congr {P₁ P₂ : Raw α} (hP : (rawSetoid α).r P₁ P₂) :
    (rawSetoid α).r
      (discreteRaw P₁.2.tgtN (fun j ↦ P₁.2.poset.label (P₁.2.tgt j).1))
      (discreteRaw P₂.2.tgtN (fun j ↦ P₂.2.poset.label (P₂.2.tgt j).1)) := by
  dsimp only [rawSetoid, Iso, discreteRaw]
  rcases hP with ⟨_, ht, e, hl, _, _, htgt⟩
  let ef : Fin P₁.2.tgtN ≃ Fin P₂.2.tgtN :=
    ⟨Fin.cast ht, Fin.cast ht.symm, fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
  refine ⟨ht, ht, ef, fun j ↦ ?_, fun i j ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · dsimp only [ef]; rw [← hl (P₁.2.tgt j).1, htgt]; rfl
  · change Fin.cast ht i = Fin.cast ht j ↔ i = j
    exact ⟨fun h ↦ Fin.cast_injective ht h, congrArg _⟩

/-- Multimagma structure on `InterfacePomset α` via interface gluing. -/
noncomputable instance instMultimagma : Multimagma (InterfacePomset α) where
  mcomp := Quotient.lift₂ rawMcomp fun _ _ _ _ h₁ h₂ ↦ rawMcomp_congr h₁ h₂

@[simp] lemma mem_mcomp_mk_iff {P Q : Raw α} {r : InterfacePomset α} :
    r ∈ mcomp (Quotient.mk (rawSetoid α) P) (Quotient.mk (rawSetoid α) Q) ↔
      ∃ (h : P.2.tgtN = Q.2.srcN),
        (∀ j, Q.2.poset.label (Q.2.src (Fin.cast h j)).1 = P.2.poset.label (P.2.tgt j).1) ∧
        r = Quotient.mk (rawSetoid α) (glueRaw P Q h) := by rfl

/-- Partiality (`|p ⊙ q| ≤ 1`) of interface pomset gluing. -/
theorem isPartialOp : IsPartialOp (InterfacePomset α) := by
  rw [isPartialOp_iff]; intro p q r₁ hr₁ r₂ hr₂
  induction p using Quotient.inductionOn with | h P =>
  induction q using Quotient.inductionOn with | h Q =>
  rcases mem_mcomp_mk_iff.mp hr₁ with ⟨h₁, _, rfl⟩
  rcases mem_mcomp_mk_iff.mp hr₂ with ⟨h₂, _, rfl⟩
  cases Subsingleton.elim h₁ h₂; rfl

/-- $\ell r$-multimagma structure on `InterfacePomset α` with source and target interfaces. -/
noncomputable instance instLRMultimagma : LRMultimagma (InterfacePomset α) where
  leftMap := Quotient.lift
    (fun P ↦ Quotient.mk (rawSetoid α)
      (discreteRaw P.2.srcN (fun i ↦ P.2.poset.label (P.2.src i).1)))
    fun _ _ h ↦ Quotient.sound (leftMapRaw_congr h)
  rightMap := Quotient.lift
    (fun P ↦ Quotient.mk (rawSetoid α)
      (discreteRaw P.2.tgtN (fun j ↦ P.2.poset.label (P.2.tgt j).1)))
    fun _ _ h ↦ Quotient.sound (rightMapRaw_congr h)
  defined_imp_right_eq_left p q hpq := by
    induction p using Quotient.inductionOn with | h P =>
    induction q using Quotient.inductionOn with | h Q =>
    rcases defined_iff.mp hpq with ⟨r, hr⟩
    rcases mem_mcomp_mk_iff.mp hr with ⟨h, hl, _⟩
    apply Quotient.sound
    let ef : Fin P.2.tgtN ≃ Fin Q.2.srcN :=
      ⟨Fin.cast h, Fin.cast h.symm, fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
    refine ⟨h, h, ef, fun j ↦ hl j, fun i j ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    change Fin.cast h i = Fin.cast h j ↔ i = j
    exact ⟨fun hij ↦ Fin.cast_injective h hij, congrArg _⟩
  leftMap_mcomp_self p := by
    induction p using Quotient.inductionOn with | h P =>
    ext r; simp only [Set.mem_singleton_iff]
    change r ∈ mcomp (Quotient.mk (rawSetoid α)
        (discreteRaw P.2.srcN (fun i ↦ P.2.poset.label (P.2.src i).1)))
        (Quotient.mk (rawSetoid α) P) ↔ r = Quotient.mk (rawSetoid α) P
    rw [mem_mcomp_mk_iff]
    refine ⟨fun ⟨h, _, hr⟩ ↦ ?_, fun hr ↦ ⟨rfl, fun _ ↦ rfl, hr.trans ?_⟩⟩
    · cases h
      exact hr.trans (Quotient.sound (iso_trans (iso_symm (iso_pack _)) (glueData_left_id P)))
    · exact (Quotient.sound (iso_trans (iso_symm (iso_pack _)) (glueData_left_id P))).symm
  self_mcomp_rightMap p := by
    induction p using Quotient.inductionOn with | h P =>
    ext r; simp only [Set.mem_singleton_iff]
    change r ∈ mcomp (Quotient.mk (rawSetoid α) P) (Quotient.mk (rawSetoid α)
        (discreteRaw P.2.tgtN (fun j ↦ P.2.poset.label (P.2.tgt j).1))) ↔
      r = Quotient.mk (rawSetoid α) P
    rw [mem_mcomp_mk_iff]
    refine ⟨fun ⟨h, _, hr⟩ ↦ ?_, fun hr ↦ ⟨rfl, fun _ ↦ rfl, hr.trans ?_⟩⟩
    · cases h
      exact hr.trans (Quotient.sound (iso_trans (iso_symm (iso_pack _)) (glueData_right_id P)))
    · exact (Quotient.sound (iso_trans (iso_symm (iso_pack _)) (glueData_right_id P))).symm

@[simp] lemma leftMap_mk (P : Raw α) :
    leftMap (Quotient.mk (rawSetoid α) P) =
      Quotient.mk (rawSetoid α) (discreteRaw P.2.srcN (fun i ↦ P.2.poset.label (P.2.src i).1)) :=
  rfl

@[simp] lemma rightMap_mk (P : Raw α) :
    rightMap (Quotient.mk (rawSetoid α) P) =
      Quotient.mk (rawSetoid α) (discreteRaw P.2.tgtN (fun j ↦ P.2.poset.label (P.2.tgt j).1)) :=
  rfl

private lemma glueRaw_label_tgt (P Q : Raw α) (h : P.2.tgtN = Q.2.srcN)
    (hl : ∀ j, Q.2.poset.label (Q.2.src (Fin.cast h j)).1 = P.2.poset.label (P.2.tgt j).1)
    (k : Fin Q.2.tgtN) :
    (glueRaw P Q h).2.poset.label ((glueRaw P Q h).2.tgt k).1 = Q.2.poset.label (Q.2.tgt k).1 := by
  obtain ⟨_, ht, e, hlab, _, _, htgt⟩ := iso_pack (glueData P.2 Q.2 h)
  let k' : Fin (glueData P.2 Q.2 h).tgtN := k
  have hk : Fin.cast ht k' = k := Fin.ext rfl
  have heq := (hlab ((glueData P.2 Q.2 h).tgt k').1).trans (glueData_label_tgt P.2 Q.2 h hl k')
  rw [htgt k', hk] at heq; exact heq

private lemma glueRaw_label_src (P Q : Raw α) (h : P.2.tgtN = Q.2.srcN) (j : Fin P.2.srcN) :
    (glueRaw P Q h).2.poset.label ((glueRaw P Q h).2.src j).1 = P.2.poset.label (P.2.src j).1 := by
  obtain ⟨hs, _, e, hlab, _, hsrc, _⟩ := iso_pack (glueData P.2 Q.2 h)
  let j' : Fin (glueData P.2 Q.2 h).srcN := j
  have hj : Fin.cast hs j' = j := Fin.ext rfl
  have heq := hlab ((glueData P.2 Q.2 h).src j').1
  rw [hsrc j', hj] at heq; exact heq

/-- Multisemigroup structure on `InterfacePomset α`. -/
noncomputable instance instMultisemigroup : Multisemigroup (InterfacePomset α) where
  mcomp_assoc a b c := by
    induction a using Quotient.inductionOn with | h P =>
    induction b using Quotient.inductionOn with | h Q =>
    induction c using Quotient.inductionOn with | h R =>
    ext z; simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mem_mcomp_mk_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨hpq, hlpq, rfl⟩, hqr, hlqr, rfl⟩
      have hqr' : Q.2.tgtN = R.2.srcN := (glueRaw_tgtN P Q hpq).symm.trans hqr
      refine ⟨_, ⟨hqr', fun k ↦ (hlqr k).trans (glueRaw_label_tgt P Q hpq hlpq k), rfl⟩, hpq,
        fun j ↦ (glueRaw_label_src Q R hqr' (Fin.cast hpq j)).trans (hlpq j), ?_⟩
      exact Quotient.sound (iso_trans (iso_symm (iso_pack (glueData (glueRaw P Q hpq).2 R.2 hqr)))
        (iso_trans
          (glueData_congr (iso_symm (iso_pack (glueData P.2 Q.2 hpq))) (iso_refl R.2) hqr' hqr')
          (iso_trans (glueData_assoc P Q R hpq hqr') (iso_trans
            (glueData_congr (iso_refl P.2) (iso_pack (glueData Q.2 R.2 hqr')) hpq hpq)
            (iso_pack (glueData P.2 (glueRaw Q R hqr').2 hpq))))))
    · rintro ⟨_, ⟨hqr, hlqr, rfl⟩, hpq, hlpq, rfl⟩
      have hpq' : P.2.tgtN = Q.2.srcN := hpq.trans (glueRaw_srcN Q R hqr)
      have hl' : ∀ j, Q.2.poset.label (Q.2.src (Fin.cast hpq' j)).1 =
          P.2.poset.label (P.2.tgt j).1 := fun j ↦
        (glueRaw_label_src Q R hqr (Fin.cast hpq' j)).symm.trans (hlpq j)
      refine ⟨_, ⟨hpq', hl', rfl⟩, hqr,
        fun k ↦ (hlqr k).trans (glueRaw_label_tgt P Q hpq' hl' k).symm, ?_⟩
      exact Quotient.sound (iso_trans (iso_symm (iso_pack (glueData P.2 (glueRaw Q R hqr).2 hpq)))
        (iso_trans
          (glueData_congr (iso_refl P.2) (iso_symm (iso_pack (glueData Q.2 R.2 hqr))) hpq' hpq')
          (iso_trans (iso_symm (glueData_assoc P Q R hpq' hqr)) (iso_trans
            (glueData_congr (iso_pack (glueData P.2 Q.2 hpq')) (iso_refl R.2) hqr hqr)
            (iso_pack (glueData (glueRaw P Q hpq').2 R.2 hqr))))))

/-- $\ell r$-multisemigroup structure on `InterfacePomset α`. -/
noncomputable instance instLRMultisemigroup : LRMultisemigroup (InterfacePomset α) := {}

/-- Local $\ell r$-multisemigroup structure on `InterfacePomset α` (a small category). -/
noncomputable instance instLocalLRMultisemigroup : LocalLRMultisemigroup (InterfacePomset α) where
  lr_local := isLRLocal_iff.mpr fun p q hpq ↦ by
    induction p using Quotient.inductionOn with | h P =>
    induction q using Quotient.inductionOn with | h Q =>
    rw [rightMap_mk, leftMap_mk] at hpq
    rcases Quotient.exact hpq with ⟨hs, _, e, hl, _, hsrc, _⟩
    let hs' : P.2.tgtN = Q.2.srcN := hs
    have hl' : ∀ j, Q.2.poset.label (Q.2.src (Fin.cast hs' j)).1 =
        P.2.poset.label (P.2.tgt j).1 := fun j ↦ by
      have hj : (e j : Fin Q.2.srcN) = Fin.cast hs' j := Fin.ext (congrArg Fin.val (hsrc j))
      have hlt := hl j
      change Q.2.poset.label (Q.2.src (e j)).1 = P.2.poset.label (P.2.tgt j).1 at hlt
      rw [← hj]; exact hlt
    exact defined_iff.mpr ⟨_, hs', hl', rfl⟩

/-- The powerset lifting over `InterfacePomset α` is a modal quantale. -/
@[instance_reducible] noncomputable def powQuantale_modalQuantale :
    ModalQuantale (PowQuantale (InterfacePomset α)) := inferInstance

/-- The convolution lifting over `InterfacePomset α` is a modal quantale. -/
@[instance_reducible] noncomputable def conv_modalQuantale (Q : Type v) [CompleteLattice Q]
    [ModalQuantale Q] : ModalQuantale (Conv (InterfacePomset α) Q) := inferInstance

end InterfacePomset

end Papers.arxiv_2105_00188

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaš Šemrl, "Domain Range Semigroups and
   Finite Representations", arXiv:2106.02709, https://arxiv.org/abs/2106.02709. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.ModelTheory.Basic

/-!
# Relational Operations and `{D, R, *}`-Structures

Core definitions for the formalization of Jaš Šemrl, *Domain Range Semigroups and Finite
Representations* (`arXiv:2106.02709`, Section 1 and Section 4).

## Main definitions

* `Papers.arxiv_2106_02709.relDom`, `relRan`, `relDComp`: domain, range, and demonic
  composition on binary relations `SetRel X X` (`main.tex:77-86`).
* `Papers.arxiv_2106_02709.relDRefines`: demonic refinement `⊑` on `SetRel X X`
  (`main.tex:270-272`).
* `Papers.arxiv_2106_02709.drLang`: first-order language `{D, R, *}` with two unary function
  symbols and one binary function symbol.
* `Papers.arxiv_2106_02709.DRRepresentation`, `DRRepresentable`: representations and the
  representation class `R(D, R, *)` (`main.tex:89-91`).

## Main results

* Associativity of `relDComp` and basic domain/range algebraic laws on `SetRel X X`.
* `relDRefines` is reflexive, antisymmetric, and transitive, and `relDComp` is left and right
  monotone with respect to `relDRefines`.
-/

public section

namespace Papers.arxiv_2106_02709

open FirstOrder SetRel

universe u v

/-! ### Operations on Binary Relations -/

/-- Relational domain `D(R) = {(x, x) | ∃ y, (x, y) ∈ R}` on binary relations (`main.tex:79`). -/
def relDom {X : Type*} (R : SetRel X X) : SetRel X X :=
  {(x, y) | x = y ∧ ∃ z, (x, z) ∈ R}

/-- Relational range `R(R) = {(y, y) | ∃ x, (x, y) ∈ R}` on binary relations (`main.tex:79`). -/
def relRan {X : Type*} (R : SetRel X X) : SetRel X X :=
  {(x, y) | x = y ∧ ∃ z, (z, y) ∈ R}

/-- Demonic composition `R * S` on binary relations (`main.tex:84`):
`(x, y) ∈ R * S` iff `(x, y) ∈ R ; S` and every `z` with `(x, z) ∈ R` lies in the domain of `S`. -/
def relDComp {X : Type*} (R S : SetRel X X) : SetRel X X :=
  {(x, y) | (x, y) ∈ R ○ S ∧ ∀ z, (x, z) ∈ R → (z, z) ∈ relDom S}

/-- Demonic refinement `R ⊑ S` on binary relations (`main.tex:271`):
`D(S) ⊆ D(R)` and `D(S) ; R ⊆ S`. -/
def relDRefines {X : Type*} (R S : SetRel X X) : Prop :=
  relDom S ⊆ relDom R ∧ relDom S ○ R ⊆ S

section RelOps

variable {X : Type*} {R S T : SetRel X X} {x y : X}

/-- Membership characterization for `relDom`. -/
theorem mem_relDom_iff : (x, y) ∈ relDom R ↔ x = y ∧ ∃ z, (x, z) ∈ R := .rfl

/-- Diagonal membership characterization for `relDom`. -/
@[simp]
theorem mem_relDom_diag_iff : (x, x) ∈ relDom R ↔ ∃ z, (x, z) ∈ R := by
  simp [relDom]

/-- Membership characterization for `relRan`. -/
theorem mem_relRan_iff : (x, y) ∈ relRan R ↔ x = y ∧ ∃ z, (z, y) ∈ R := .rfl

/-- Diagonal membership characterization for `relRan`. -/
@[simp]
theorem mem_relRan_diag_iff : (x, x) ∈ relRan R ↔ ∃ z, (z, x) ∈ R := by
  simp [relRan]

/-- Membership characterization for `relDComp`. -/
theorem mem_relDComp_iff :
    (x, y) ∈ relDComp R S ↔
      (∃ z, (x, z) ∈ R ∧ (z, y) ∈ S) ∧ ∀ z, (x, z) ∈ R → ∃ w, (z, w) ∈ S := by
  simp [relDComp, SetRel.mem_comp]

/-- Membership characterization for `relDRefines`. -/
theorem relDRefines_iff :
    relDRefines R S ↔ relDom S ⊆ relDom R ∧ relDom S ○ R ⊆ S := .rfl

/-- Pairs in `relDom R` lie on the diagonal. -/
theorem eq_of_mem_relDom (h : (x, y) ∈ relDom R) : x = y := h.1

/-- Pairs in `relRan R` lie on the diagonal. -/
theorem eq_of_mem_relRan (h : (x, y) ∈ relRan R) : x = y := h.1

/-- `relDom` is contained in the identity relation. -/
theorem relDom_subset_id (R : SetRel X X) : relDom R ⊆ SetRel.id := by
  rintro ⟨x, y⟩ ⟨rfl, _⟩
  rfl

/-- `relRan` is contained in the identity relation. -/
theorem relRan_subset_id (R : SetRel X X) : relRan R ⊆ SetRel.id := by
  rintro ⟨x, y⟩ ⟨rfl, _⟩
  rfl

/-- `relDom` is monotone with respect to inclusion. -/
@[gcongr]
theorem relDom_mono {R₁ R₂ : SetRel X X} (h : R₁ ⊆ R₂) : relDom R₁ ⊆ relDom R₂ := by
  rintro ⟨x, y⟩ ⟨rfl, z, hxz⟩
  exact ⟨rfl, z, h hxz⟩

/-- `relRan` is monotone with respect to inclusion. -/
@[gcongr]
theorem relRan_mono {R₁ R₂ : SetRel X X} (h : R₁ ⊆ R₂) : relRan R₁ ⊆ relRan R₂ := by
  rintro ⟨x, y⟩ ⟨rfl, z, hzx⟩
  exact ⟨rfl, z, h hzx⟩

/-- Domain of the empty relation is empty. -/
@[simp]
theorem relDom_empty : relDom (∅ : SetRel X X) = ∅ := by
  ext ⟨x, y⟩
  simp [relDom]

/-- Range of the empty relation is empty. -/
@[simp]
theorem relRan_empty : relRan (∅ : SetRel X X) = ∅ := by
  ext ⟨x, y⟩
  simp [relRan]

/-- Domain of the identity relation is the identity relation. -/
@[simp]
theorem relDom_id : relDom (SetRel.id : SetRel X X) = SetRel.id := by
  ext ⟨x, y⟩
  simp [relDom]

/-- Range of the identity relation is the identity relation. -/
@[simp]
theorem relRan_id : relRan (SetRel.id : SetRel X X) = SetRel.id := by
  ext ⟨x, y⟩
  simp [relRan]

/-- Domain of the converse is the range. -/
@[simp]
theorem relDom_inv (R : SetRel X X) : relDom R.inv = relRan R := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨rfl, z, hz⟩
    exact ⟨rfl, z, hz⟩
  · rintro ⟨rfl, z, hz⟩
    exact ⟨rfl, z, hz⟩

/-- Range of the converse is the domain. -/
@[simp]
theorem relRan_inv (R : SetRel X X) : relRan R.inv = relDom R := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨rfl, z, hz⟩
    exact ⟨rfl, z, hz⟩
  · rintro ⟨rfl, z, hz⟩
    exact ⟨rfl, z, hz⟩

/-- Domain elements are symmetric (equal to their converse). -/
@[simp]
theorem relDom_inv_self (R : SetRel X X) : (relDom R).inv = relDom R := by
  ext ⟨x, y⟩
  simp only [SetRel.mem_inv, mem_relDom_iff]
  constructor
  · rintro ⟨rfl, z, hz⟩
    exact ⟨rfl, z, hz⟩
  · rintro ⟨rfl, z, hz⟩
    exact ⟨rfl, z, hz⟩

/-- Range elements are symmetric (equal to their converse). -/
@[simp]
theorem relRan_inv_self (R : SetRel X X) : (relRan R).inv = relRan R := by
  ext ⟨x, y⟩
  simp only [SetRel.mem_inv, mem_relRan_iff]
  constructor
  · rintro ⟨rfl, z, hz⟩
    exact ⟨rfl, z, hz⟩
  · rintro ⟨rfl, z, hz⟩
    exact ⟨rfl, z, hz⟩

/-- `relDom` is idempotent. -/
@[simp]
theorem relDom_relDom (R : SetRel X X) : relDom (relDom R) = relDom R := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨rfl, z, ⟨rfl, w, hxw⟩⟩
    exact ⟨rfl, w, hxw⟩
  · rintro ⟨rfl, z, hxz⟩
    exact ⟨rfl, x, rfl, z, hxz⟩

/-- `relRan` of a domain element equals the domain element. -/
@[simp]
theorem relRan_relDom (R : SetRel X X) : relRan (relDom R) = relDom R := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨rfl, z, ⟨rfl, w, hxw⟩⟩
    exact ⟨rfl, w, hxw⟩
  · rintro ⟨rfl, z, hxz⟩
    exact ⟨rfl, x, rfl, z, hxz⟩

/-- `relDom` of a range element equals the range element. -/
@[simp]
theorem relDom_relRan (R : SetRel X X) : relDom (relRan R) = relRan R := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨rfl, z, ⟨rfl, w, hwx⟩⟩
    exact ⟨rfl, w, hwx⟩
  · rintro ⟨rfl, z, hzx⟩
    exact ⟨rfl, x, rfl, z, hzx⟩

/-- `relRan` is idempotent. -/
@[simp]
theorem relRan_relRan (R : SetRel X X) : relRan (relRan R) = relRan R := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨rfl, z, ⟨rfl, w, hwx⟩⟩
    exact ⟨rfl, w, hwx⟩
  · rintro ⟨rfl, z, hzx⟩
    exact ⟨rfl, x, rfl, z, hzx⟩

/-- Left composition with a relation's own domain leaves the relation unchanged. -/
@[simp]
theorem relDom_comp_self (R : SetRel X X) : relDom R ○ R = R := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨z, ⟨rfl, _⟩, hzy⟩
    exact hzy
  · intro hxy
    exact ⟨x, ⟨rfl, y, hxy⟩, hxy⟩

/-- Right composition with a relation's own range leaves the relation unchanged. -/
@[simp]
theorem comp_relRan_self (R : SetRel X X) : R ○ relRan R = R := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨z, hxz, ⟨rfl, _⟩⟩
    exact hxz
  · intro hxy
    exact ⟨y, hxy, ⟨rfl, x, hxy⟩⟩

/-- Composition of two subidentities equals their intersection. -/
theorem comp_eq_inter_of_subset_id {P Q : SetRel X X}
    (hP : P ⊆ SetRel.id) (hQ : Q ⊆ SetRel.id) : P ○ Q = P ∩ Q := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨z, hxz, hzy⟩
    have hx : x = z := hP hxz
    have hz : z = y := hQ hzy
    subst hx; subst hz
    exact ⟨hxz, hzy⟩
  · rintro ⟨hPxy, hQxy⟩
    have hx : x = y := hP hPxy
    subst hx
    exact ⟨x, hPxy, hQxy⟩

/-- Demonic composition is associative on binary relations. -/
theorem relDComp_assoc (R S T : SetRel X X) :
    relDComp (relDComp R S) T = relDComp R (relDComp S T) := by
  ext ⟨x, y⟩
  simp only [mem_relDComp_iff]
  constructor
  · rintro ⟨⟨z, ⟨⟨w, hxw, hwz⟩, hdomS⟩, hzy⟩, hdomT⟩
    refine ⟨⟨w, hxw, ⟨z, hwz, hzy⟩, fun u hwu ↦ hdomT u ⟨⟨w, hxw, hwu⟩, hdomS⟩⟩, ?_⟩
    intro v hxv
    obtain ⟨u, hvu⟩ := hdomS v hxv
    obtain ⟨t, hut⟩ := hdomT u ⟨⟨v, hxv, hvu⟩, hdomS⟩
    exact ⟨t, ⟨u, hvu, hut⟩, fun u' hvu' ↦ hdomT u' ⟨⟨v, hxv, hvu'⟩, hdomS⟩⟩
  · rintro ⟨⟨w, hxw, ⟨z, hwz, hzy⟩, hdomT_w⟩, hdomST⟩
    have hdomS : ∀ v, (x, v) ∈ R → ∃ u, (v, u) ∈ S := by
      intro v hxv
      obtain ⟨_, ⟨u, hvu, _⟩, _⟩ := hdomST v hxv
      exact ⟨u, hvu⟩
    refine ⟨⟨z, ⟨⟨w, hxw, hwz⟩, hdomS⟩, hzy⟩, ?_⟩
    intro u ⟨⟨v, hxv, hvu⟩, _⟩
    obtain ⟨_, _, hvT⟩ := hdomST v hxv
    exact hvT u hvu

/-- Demonic composition with the empty relation on the left is empty. -/
@[simp]
theorem relDComp_empty_left (R : SetRel X X) : relDComp ∅ R = ∅ := by
  ext ⟨x, y⟩
  simp [mem_relDComp_iff]

/-- Demonic composition with the empty relation on the right is empty. -/
@[simp]
theorem relDComp_empty_right (R : SetRel X X) : relDComp R ∅ = ∅ := by
  ext ⟨x, y⟩
  simp [mem_relDComp_iff]

/-- Demonic refinement is reflexive. -/
theorem relDRefines_refl (R : SetRel X X) : relDRefines R R :=
  ⟨Set.Subset.rfl, by rw [relDom_comp_self]⟩

/-- Demonic refinement is antisymmetric. -/
theorem relDRefines_antisymm (hRS : relDRefines R S) (hSR : relDRefines S R) : R = S := by
  have hdom : relDom R = relDom S := Set.Subset.antisymm hSR.1 hRS.1
  apply Set.Subset.antisymm
  · rw [← relDom_comp_self R, hdom]
    exact hRS.2
  · rw [← relDom_comp_self S, ← hdom]
    exact hSR.2

/-- Demonic refinement is transitive. -/
theorem relDRefines_trans (hRS : relDRefines R S) (hST : relDRefines S T) :
    relDRefines R T := by
  refine ⟨hST.1.trans hRS.1, ?_⟩
  have hcomp : relDom T ○ relDom S = relDom T := by
    rw [comp_eq_inter_of_subset_id (relDom_subset_id T) (relDom_subset_id S),
      Set.inter_eq_left.mpr hST.1]
  calc
    relDom T ○ R = (relDom T ○ relDom S) ○ R := by rw [hcomp]
    _ = relDom T ○ (relDom S ○ R) := SetRel.comp_assoc _ _ _
    _ ⊆ relDom T ○ S := by
      rintro ⟨x, y⟩ ⟨z, hxz, hzy⟩
      exact ⟨z, hxz, hRS.2 hzy⟩
    _ ⊆ T := hST.2

/-- Demonic composition is left monotone with respect to demonic refinement (`main.tex:294`). -/
theorem relDComp_mono_left {R₁ R₂ S : SetRel X X} (h : relDRefines R₁ R₂) :
    relDRefines (relDComp R₁ S) (relDComp R₂ S) := by
  constructor
  · rintro ⟨x, y⟩ ⟨rfl, z, ⟨⟨w, hxw, hwz⟩, hdomS⟩⟩
    have hxR₂ : (x, x) ∈ relDom R₂ := ⟨rfl, w, hxw⟩
    obtain ⟨_, v₀, hxv₀⟩ := h.1 hxR₂
    have hdomS₁ : ∀ v, (x, v) ∈ R₁ → (v, v) ∈ relDom S := fun v hxv ↦
      hdomS v (h.2 ⟨x, hxR₂, hxv⟩)
    obtain ⟨_, u₀, hv₀u₀⟩ := hdomS₁ v₀ hxv₀
    exact ⟨rfl, u₀, ⟨v₀, hxv₀, hv₀u₀⟩, hdomS₁⟩
  · rintro ⟨x, y⟩ ⟨z, ⟨rfl, y', ⟨⟨w', hxw', _⟩, hdomS₂⟩⟩, ⟨⟨w, hxw, hwy⟩, _⟩⟩
    have hxR₂ : (x, x) ∈ relDom R₂ := ⟨rfl, w', hxw'⟩
    exact ⟨⟨w, h.2 ⟨x, hxR₂, hxw⟩, hwy⟩, hdomS₂⟩

/-- Demonic composition is right monotone with respect to demonic refinement (`main.tex:294`). -/
theorem relDComp_mono_right {R S₁ S₂ : SetRel X X} (h : relDRefines S₁ S₂) :
    relDRefines (relDComp R S₁) (relDComp R S₂) := by
  constructor
  · rintro ⟨x, y⟩ ⟨rfl, z, ⟨⟨w, hxw, hwz⟩, hdomS₂⟩⟩
    have hdomS₁ : ∀ v, (x, v) ∈ R → (v, v) ∈ relDom S₁ := fun v hxv ↦
      h.1 (hdomS₂ v hxv)
    obtain ⟨_, u, hwu⟩ := hdomS₁ w hxw
    exact ⟨rfl, u, ⟨w, hxw, hwu⟩, hdomS₁⟩
  · rintro ⟨x, y⟩ ⟨z, ⟨rfl, y', ⟨_, hdomS₂⟩⟩, ⟨⟨w, hxw, hwy⟩, _⟩⟩
    exact ⟨⟨w, hxw, h.2 ⟨w, hdomS₂ w hxw, hwy⟩⟩, hdomS₂⟩

/-- The demonic-domain axiom `D(R * D(S)) * R = R * D(S)` (`main.tex:300`). -/
theorem relDom_dcomp_self_eq (R S : SetRel X X) :
    relDComp (relDom (relDComp R (relDom S))) R = relDComp R (relDom S) := by
  ext ⟨x, y⟩
  simp only [mem_relDComp_iff, mem_relDom_iff]
  constructor
  · rintro ⟨⟨z, ⟨rfl, w, ⟨⟨u, hxu, rfl, _⟩, hdom⟩⟩, hxy⟩, _⟩
    refine ⟨⟨y, hxy, rfl, ?_⟩, ?_⟩
    · obtain ⟨v, rfl, t, hyt⟩ := hdom y hxy
      exact ⟨t, hyt⟩
    · intro z hxz
      obtain ⟨v, rfl, t, hzt⟩ := hdom z hxz
      exact ⟨z, rfl, t, hzt⟩
  · rintro ⟨⟨z, hxz, rfl, w, hzw⟩, hdom⟩
    refine ⟨⟨x, ⟨rfl, z, ⟨⟨z, hxz, rfl, w, hzw⟩, hdom⟩⟩, hxz⟩, ?_⟩
    rintro u ⟨rfl, _⟩
    exact ⟨z, hxz⟩

end RelOps

/-! ### First-Order Language and `{D, R, *}`-Representations -/

/-- Function symbols for the first-order signature `{D, R, *}` of domain-range semigroups
with demonic composition. -/
inductive DRFunc : ℕ → Type
  /-- Unary domain operation `D`. -/
  | dom : DRFunc 1
  /-- Unary range operation `R`. -/
  | ran : DRFunc 1
  /-- Binary demonic composition operation `*`. -/
  | comp : DRFunc 2
  deriving DecidableEq

/-- The first-order language `{D, R, *}` with two unary function symbols (`D`, `R`), one binary
function symbol (`*`), and no relation symbols. -/
@[expose]
def drLang : Language.{0, 0} where
  Functions := DRFunc
  Relations := fun _ ↦ Empty

/-- Apply the domain operation `D` of a `drLang`-structure. -/
@[expose]
def drDom {S : Type u} [drLang.Structure S] (a : S) : S :=
  Language.Structure.funMap (L := drLang) DRFunc.dom (fun _ ↦ a)

/-- Apply the range operation `R` of a `drLang`-structure. -/
@[expose]
def drRan {S : Type u} [drLang.Structure S] (a : S) : S :=
  Language.Structure.funMap (L := drLang) DRFunc.ran (fun _ ↦ a)

/-- Apply the binary composition operation `*` of a `drLang`-structure. -/
@[expose]
def drComp {S : Type u} [drLang.Structure S] (a b : S) : S :=
  Language.Structure.funMap (L := drLang) DRFunc.comp (fun i ↦ if i.1 = 0 then a else b)

/-- Semantic equation expressing `drDom` via `Language.Structure.funMap`. -/
theorem drDom_eq_funMap {S : Type u} [drLang.Structure S] (a : S) :
    drDom a = Language.Structure.funMap (L := drLang) DRFunc.dom (fun _ ↦ a) := rfl

/-- Semantic equation expressing `drRan` via `Language.Structure.funMap`. -/
theorem drRan_eq_funMap {S : Type u} [drLang.Structure S] (a : S) :
    drRan a = Language.Structure.funMap (L := drLang) DRFunc.ran (fun _ ↦ a) := rfl

/-- Semantic equation expressing `drComp` via `Language.Structure.funMap`. -/
theorem drComp_eq_funMap {S : Type u} [drLang.Structure S] (a b : S) :
    drComp a b =
      Language.Structure.funMap (L := drLang) DRFunc.comp (fun i ↦ if i.1 = 0 then a else b) :=
  rfl

/-- Construct a `drLang.Structure S` from explicit `dom`, `ran`, and `comp` operations. -/
@[expose, instance_reducible]
def drStructureOf {S : Type u} (dom : S → S) (ran : S → S) (comp : S → S → S) :
    drLang.Structure S where
  funMap
    | DRFunc.dom, v => dom (v 0)
    | DRFunc.ran, v => ran (v 0)
    | DRFunc.comp, v => comp (v 0) (v 1)
  RelMap r _ := Empty.elim r

/-- Evaluation of `drDom` on `drStructureOf`. -/
@[simp]
theorem drDom_drStructureOf {S : Type u} (dom ran : S → S) (comp : S → S → S) (a : S) :
    @drDom S (drStructureOf dom ran comp) a = dom a := by rfl

/-- Evaluation of `drRan` on `drStructureOf`. -/
@[simp]
theorem drRan_drStructureOf {S : Type u} (dom ran : S → S) (comp : S → S → S) (a : S) :
    @drRan S (drStructureOf dom ran comp) a = ran a := by rfl

/-- Evaluation of `drComp` on `drStructureOf`. -/
@[simp]
theorem drComp_drStructureOf {S : Type u} (dom ran : S → S) (comp : S → S → S) (a b : S) :
    @drComp S (drStructureOf dom ran comp) a b = comp a b := by rfl

/-- A `{D, R, *}`-representation of a `drLang`-structure `S` over a base set `X` (`main.tex:89-90`):
an injective map `θ : S → SetRel X X` interpreting `D`, `R`, and `*` relationally. -/
@[ext]
structure DRRepresentation (S : Type u) [drLang.Structure S] (X : Type v) where
  /-- Underlying assignment of binary relations on `X`. -/
  toFun : S → SetRel X X
  /-- Faithfulness (injectivity) of the representation. -/
  injective : Function.Injective toFun
  /-- Preservation of domain `D`. -/
  map_dom (a : S) : toFun (drDom a) = relDom (toFun a)
  /-- Preservation of range `R`. -/
  map_ran (a : S) : toFun (drRan a) = relRan (toFun a)
  /-- Preservation of demonic composition `*`. -/
  map_comp (a b : S) : toFun (drComp a b) = relDComp (toFun a) (toFun b)

instance {S : Type u} [drLang.Structure S] {X : Type v} :
    FunLike (DRRepresentation S X) S (SetRel X X) where
  coe := DRRepresentation.toFun
  coe_injective _ _ h := DRRepresentation.ext h

/-- `DRRepresentation` preserves domain `D` via function coercion. -/
@[simp]
theorem DRRepresentation.coe_dom {S : Type u} [drLang.Structure S] {X : Type v}
    (θ : DRRepresentation S X) (a : S) : θ (drDom a) = relDom (θ a) :=
  θ.map_dom a

/-- `DRRepresentation` preserves range `R` via function coercion. -/
@[simp]
theorem DRRepresentation.coe_ran {S : Type u} [drLang.Structure S] {X : Type v}
    (θ : DRRepresentation S X) (a : S) : θ (drRan a) = relRan (θ a) :=
  θ.map_ran a

/-- `DRRepresentation` preserves demonic composition `*` via function coercion. -/
@[simp]
theorem DRRepresentation.coe_comp {S : Type u} [drLang.Structure S] {X : Type v}
    (θ : DRRepresentation S X) (a b : S) : θ (drComp a b) = relDComp (θ a) (θ b) :=
  θ.map_comp a b

/-- `DRRepresentation` is injective via function coercion. -/
theorem DRRepresentation.coe_injective {S : Type u} [drLang.Structure S] {X : Type v}
    (θ : DRRepresentation S X) : Function.Injective θ :=
  θ.injective

/-- The representation class `R(D, R, *)` (`main.tex:89`): a `{D, R, *}`-structure `S` is
representable if it admits a representation over some base set `X`. -/
def DRRepresentable (S : Type u) [drLang.Structure S] : Prop :=
  ∃ X : Type u, Nonempty (DRRepresentation S X)

/-- Characterization of `DRRepresentable`. -/
theorem drRepresentable_iff {S : Type u} [drLang.Structure S] :
    DRRepresentable S ↔ ∃ X : Type u, Nonempty (DRRepresentation S X) := .rfl

/-- Any `{D, R, *}`-representation induces associativity of `drComp`. -/
theorem DRRepresentation.drComp_assoc {S : Type u} [drLang.Structure S] {X : Type v}
    (θ : DRRepresentation S X) (a b c : S) :
    drComp (drComp a b) c = drComp a (drComp b c) := by
  apply θ.injective
  rw [θ.map_comp, θ.map_comp, θ.map_comp, θ.map_comp, relDComp_assoc]

/-- Transfer a `{D, R, *}`-representation along a `drLang`-isomorphism. -/
def DRRepresentation.comapEquiv {S₁ : Type u} {S₂ : Type v}
    [drLang.Structure S₁] [drLang.Structure S₂] {X : Type*}
    (e : S₁ ≃[drLang] S₂) (θ : DRRepresentation S₂ X) : DRRepresentation S₁ X where
  toFun a := θ (e a)
  injective := θ.injective.comp e.injective
  map_dom a := by
    have h := e.map_fun DRFunc.dom (fun _ ↦ a)
    change θ (e (Language.Structure.funMap (L := drLang) DRFunc.dom (fun _ ↦ a))) =
      relDom (θ (e a))
    rw [h]
    exact θ.map_dom (e a)
  map_ran a := by
    have h := e.map_fun DRFunc.ran (fun _ ↦ a)
    change θ (e (Language.Structure.funMap (L := drLang) DRFunc.ran (fun _ ↦ a))) =
      relRan (θ (e a))
    rw [h]
    exact θ.map_ran (e a)
  map_comp a b := by
    have h := e.map_fun DRFunc.comp (fun i : Fin 2 ↦ if i.1 = 0 then a else b)
    have hfun : (fun i : Fin 2 ↦ e (if i.1 = 0 then a else b)) =
        (fun i : Fin 2 ↦ if i.1 = 0 then e a else e b) := by
      funext i
      by_cases hi : i.1 = 0 <;> simp [hi]
    change θ (e (Language.Structure.funMap (L := drLang) DRFunc.comp
      (fun i : Fin 2 ↦ if i.1 = 0 then a else b))) = relDComp (θ (e a)) (θ (e b))
    rw [h]
    change θ (Language.Structure.funMap (L := drLang) DRFunc.comp
      (fun i : Fin 2 ↦ e (if i.1 = 0 then a else b))) = relDComp (θ (e a)) (θ (e b))
    rw [hfun]
    exact θ.map_comp (e a) (e b)

/-- A `{D, R, *}`-representation transfers along a base bijection. -/
def DRRepresentation.mapBase {S : Type u} [drLang.Structure S] {X Y : Type*}
    (θ : DRRepresentation S X) (e : X ≃ Y) : DRRepresentation S Y where
  toFun a := Prod.map e.symm e.symm ⁻¹' (θ.toFun a)
  injective a b hab := by
    apply θ.injective
    ext ⟨x, y⟩
    have h := Set.ext_iff.mp hab (e x, e y)
    simpa using h
  map_dom a := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Prod.map_apply, θ.map_dom, mem_relDom_iff]
    constructor
    · rintro ⟨hxy, z, hz⟩
      exact ⟨e.symm.injective hxy, e z, by simpa using hz⟩
    · rintro ⟨rfl, z, hz⟩
      exact ⟨rfl, e.symm z, hz⟩
  map_ran a := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Prod.map_apply, θ.map_ran, mem_relRan_iff]
    constructor
    · rintro ⟨hxy, z, hz⟩
      exact ⟨e.symm.injective hxy, e z, by simpa using hz⟩
    · rintro ⟨rfl, z, hz⟩
      exact ⟨rfl, e.symm z, hz⟩
  map_comp a b := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Prod.map_apply, θ.map_comp, mem_relDComp_iff]
    constructor
    · rintro ⟨⟨z, hxz, hzy⟩, hdom⟩
      refine ⟨⟨e z, by simpa using hxz, by simpa using hzy⟩, ?_⟩
      intro z' hz'
      obtain ⟨w, hw⟩ := hdom (e.symm z') hz'
      exact ⟨e w, by simpa using hw⟩
    · rintro ⟨⟨z, hxz, hzy⟩, hdom⟩
      refine ⟨⟨e.symm z, hxz, hzy⟩, ?_⟩
      intro z' hz'
      obtain ⟨w, hw⟩ := hdom (e z') (by simpa using hz')
      exact ⟨e.symm w, by simpa using hw⟩

end Papers.arxiv_2106_02709

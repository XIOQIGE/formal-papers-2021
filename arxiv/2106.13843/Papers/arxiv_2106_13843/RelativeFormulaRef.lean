module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Cuconato, Jefferson de Barros Santos,
   Edward Hermann Haeusler, "A logical framework with a graph meta-language", arXiv:2106.13843,
   https://arxiv.org/abs/2106.13843. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Relative Formula References and Sub-Formula Rule Specification Language

Formalizes Definition 2.3.1 (Relative formula reference, `main.tex:251-277`), the concrete DSL
additions (`main.tex:279-288`), and Figure 2's backward-directed Natural Deduction implication
introduction rule (`main.tex:289-312`) of `arXiv:2106.13843`, over canonical propositional
formulas `Cslib.Logic.PL.Proposition` and natural deduction derivations
`Cslib.Logic.PL.NaturalDeduction.Derivation`.

## Main definitions

* `Papers.arxiv_2106_13843.IsSubformula`, `subformulas`, `propSize`: subformula order,
  finite subformula set, and parse-tree size on `Cslib.Logic.PL.Proposition`.
* `Papers.arxiv_2106_13843.RelativeFormulaRef`: `F → Set F` (Definition 2.3.1).
* `identityRef`, `subOf`, `superOf`, `bothRef`, `andRef`, `thatRef`: the six atomic and
  compound combinators of Definition 2.3.1.
* `Connective`, `principalConnective`, `OperandIdx`, `operandAt`, `identityOp`,
  `subOfOperand`, `superOfOperand`, `argRef`: concrete DSL additions (`main.tex:279-288`).
* `BranchSpec`, `RuleSpec`, `RuleSpec.AppliesTo`, `impIntroRuleSpec`: backward-ND rule
  specification language and Figure 2's implication introduction rule (`main.tex:289-312`).

## Main results

* Kleisli monoid, meet-semilattice, domain-test, and monotonicity laws for `identityRef`,
  `andRef`, `bothRef`, and `thatRef`.
* Partial-order duality and idempotence laws `mem_superOf_iff_mem_subOf`,
  `andRef_subOf_subOf`, `andRef_superOf_superOf`, and `bothRef_subOf_superOf`.
* `impIntroRuleSpec_applies_iff`: exact characterization of Figure 2's implication introduction
  rule.
* `impIntroRuleSpec_subformulas`: subformula preservation of Figure 2's rule.
* `impIntroRuleSpec_sound`: soundness of Figure 2's rule with respect to
  `Cslib.Logic.PL.NaturalDeduction.ND`.
-/

public section

namespace Papers.arxiv_2106_13843

open Cslib.Logic.PL
open Cslib.Logic.PL.NaturalDeduction
open Cslib.Logic.InferenceSystem

section Subformulas

universe u

variable {Atom : Type u}

/-- Structural parse-tree node count of a propositional formula `Cslib.Logic.PL.Proposition`. -/
@[expose]
def propSize : Proposition Atom → ℕ
  | .atom _ => 1
  | .falsum => 1
  | .and a b => 1 + propSize a + propSize b
  | .or a b => 1 + propSize a + propSize b
  | .imp a b => 1 + propSize a + propSize b

/-- Parse-tree size of an atomic formula is `1`. -/
@[simp]
theorem propSize_atom (x : Atom) : propSize (.atom x) = 1 := rfl

/-- Parse-tree size of `falsum` is `1`. -/
@[simp]
theorem propSize_falsum : propSize (.falsum : Proposition Atom) = 1 := rfl

/-- Parse-tree size of a conjunction. -/
@[simp]
theorem propSize_and (a b : Proposition Atom) :
    propSize (.and a b) = 1 + propSize a + propSize b := rfl

/-- Parse-tree size of a disjunction. -/
@[simp]
theorem propSize_or (a b : Proposition Atom) :
    propSize (.or a b) = 1 + propSize a + propSize b := rfl

/-- Parse-tree size of an implication. -/
@[simp]
theorem propSize_imp (a b : Proposition Atom) :
    propSize (.imp a b) = 1 + propSize a + propSize b := rfl

/-- Every propositional formula has positive parse-tree size. -/
theorem propSize_pos (f : Proposition Atom) : 0 < propSize f := by
  cases f <;> simp only [propSize_atom, propSize_falsum, propSize_and, propSize_or,
    propSize_imp] <;> omega

/-- Standard reflexive-transitive subformula relation on `Cslib.Logic.PL.Proposition`. -/
inductive IsSubformula : Proposition Atom → Proposition Atom → Prop where
  /-- Every formula is a subformula of itself. -/
  | refl (f : Proposition Atom) : IsSubformula f f
  /-- A subformula of the left conjunct is a subformula of the conjunction. -/
  | andLeft {f a b : Proposition Atom} : IsSubformula f a → IsSubformula f (.and a b)
  /-- A subformula of the right conjunct is a subformula of the conjunction. -/
  | andRight {f a b : Proposition Atom} : IsSubformula f b → IsSubformula f (.and a b)
  /-- A subformula of the left disjunct is a subformula of the disjunction. -/
  | orLeft {f a b : Proposition Atom} : IsSubformula f a → IsSubformula f (.or a b)
  /-- A subformula of the right disjunct is a subformula of the disjunction. -/
  | orRight {f a b : Proposition Atom} : IsSubformula f b → IsSubformula f (.or a b)
  /-- A subformula of the antecedent is a subformula of the implication. -/
  | impLeft {f a b : Proposition Atom} : IsSubformula f a → IsSubformula f (.imp a b)
  /-- A subformula of the consequent is a subformula of the implication. -/
  | impRight {f a b : Proposition Atom} : IsSubformula f b → IsSubformula f (.imp a b)

/-- Subformulas have parse-tree size bounded by their superformulas. -/
theorem IsSubformula.size_le {f g : Proposition Atom} (h : IsSubformula f g) :
    propSize f ≤ propSize g := by
  induction h with
  | refl => exact le_rfl
  | andLeft _ ih => simp only [propSize_and]; omega
  | andRight _ ih => simp only [propSize_and]; omega
  | orLeft _ ih => simp only [propSize_or]; omega
  | orRight _ ih => simp only [propSize_or]; omega
  | impLeft _ ih => simp only [propSize_imp]; omega
  | impRight _ ih => simp only [propSize_imp]; omega

/-- Antisymmetry of the subformula relation. -/
theorem IsSubformula.antisymm {f g : Proposition Atom}
    (hfg : IsSubformula f g) (hgf : IsSubformula g f) : f = g := by
  cases hfg with
  | refl => rfl
  | andLeft h =>
    have h1 := h.size_le
    have h2 := hgf.size_le
    simp only [propSize_and] at h2
    omega
  | andRight h =>
    have h1 := h.size_le
    have h2 := hgf.size_le
    simp only [propSize_and] at h2
    omega
  | orLeft h =>
    have h1 := h.size_le
    have h2 := hgf.size_le
    simp only [propSize_or] at h2
    omega
  | orRight h =>
    have h1 := h.size_le
    have h2 := hgf.size_le
    simp only [propSize_or] at h2
    omega
  | impLeft h =>
    have h1 := h.size_le
    have h2 := hgf.size_le
    simp only [propSize_imp] at h2
    omega
  | impRight h =>
    have h1 := h.size_le
    have h2 := hgf.size_le
    simp only [propSize_imp] at h2
    omega

/-- Transitivity of the subformula relation. -/
theorem IsSubformula.trans {f g h : Proposition Atom}
    (hfg : IsSubformula f g) (hgh : IsSubformula g h) : IsSubformula f h := by
  induction hgh with
  | refl => exact hfg
  | andLeft _ ih => exact .andLeft ih
  | andRight _ ih => exact .andRight ih
  | orLeft _ ih => exact .orLeft ih
  | orRight _ ih => exact .orRight ih
  | impLeft _ ih => exact .impLeft ih
  | impRight _ ih => exact .impRight ih

/-- The finite set of all subformulas of a propositional formula. -/
@[expose]
def subformulas [DecidableEq Atom] : Proposition Atom → Finset (Proposition Atom)
  | .atom x => {.atom x}
  | .falsum => {.falsum}
  | .and a b => insert (.and a b) (subformulas a ∪ subformulas b)
  | .or a b => insert (.or a b) (subformulas a ∪ subformulas b)
  | .imp a b => insert (.imp a b) (subformulas a ∪ subformulas b)

/-- Subformulas of an atomic formula. -/
@[simp]
theorem subformulas_atom [DecidableEq Atom] (x : Atom) :
    subformulas (.atom x) = {.atom x} := rfl

/-- Subformulas of `falsum`. -/
@[simp]
theorem subformulas_falsum [DecidableEq Atom] :
    subformulas (.falsum : Proposition Atom) = {.falsum} := rfl

/-- Subformulas of a conjunction. -/
@[simp]
theorem subformulas_and [DecidableEq Atom] (a b : Proposition Atom) :
    subformulas (.and a b) = insert (.and a b) (subformulas a ∪ subformulas b) := rfl

/-- Subformulas of a disjunction. -/
@[simp]
theorem subformulas_or [DecidableEq Atom] (a b : Proposition Atom) :
    subformulas (.or a b) = insert (.or a b) (subformulas a ∪ subformulas b) := rfl

/-- Subformulas of an implication. -/
@[simp]
theorem subformulas_imp [DecidableEq Atom] (a b : Proposition Atom) :
    subformulas (.imp a b) = insert (.imp a b) (subformulas a ∪ subformulas b) := rfl

/-- Exact membership characterization of `subformulas`. -/
@[simp]
theorem mem_subformulas_iff [DecidableEq Atom] {f g : Proposition Atom} :
    f ∈ subformulas g ↔ IsSubformula f g := by
  induction g with
  | atom x =>
    simp only [subformulas_atom, Finset.mem_singleton]
    constructor
    · rintro rfl; exact .refl _
    · intro h; cases h; rfl
  | falsum =>
    simp only [subformulas_falsum, Finset.mem_singleton]
    constructor
    · rintro rfl; exact .refl _
    · intro h; cases h; rfl
  | and a b iha ihb =>
    simp only [subformulas_and, Finset.mem_insert, Finset.mem_union, iha, ihb]
    constructor
    · rintro (rfl | h | h)
      · exact .refl _
      · exact .andLeft h
      · exact .andRight h
    · intro h
      cases h with
      | refl => exact Or.inl rfl
      | andLeft h' => exact Or.inr (Or.inl h')
      | andRight h' => exact Or.inr (Or.inr h')
  | or a b iha ihb =>
    simp only [subformulas_or, Finset.mem_insert, Finset.mem_union, iha, ihb]
    constructor
    · rintro (rfl | h | h)
      · exact .refl _
      · exact .orLeft h
      · exact .orRight h
    · intro h
      cases h with
      | refl => exact Or.inl rfl
      | orLeft h' => exact Or.inr (Or.inl h')
      | orRight h' => exact Or.inr (Or.inr h')
  | imp a b iha ihb =>
    simp only [subformulas_imp, Finset.mem_insert, Finset.mem_union, iha, ihb]
    constructor
    · rintro (rfl | h | h)
      · exact .refl _
      · exact .impLeft h
      · exact .impRight h
    · intro h
      cases h with
      | refl => exact Or.inl rfl
      | impLeft h' => exact Or.inr (Or.inl h')
      | impRight h' => exact Or.inr (Or.inr h')

/-- Every formula belongs to its own subformula set. -/
theorem self_mem_subformulas [DecidableEq Atom] (f : Proposition Atom) :
    f ∈ subformulas f :=
  mem_subformulas_iff.mpr (.refl f)

/-- If `f` is a subformula of `g`, then `subformulas f ⊆ subformulas g`. -/
theorem subformulas_subset_of_isSubformula [DecidableEq Atom] {f g : Proposition Atom}
    (h : IsSubformula f g) : subformulas f ⊆ subformulas g := by
  intro x hx
  exact mem_subformulas_iff.mpr ((mem_subformulas_iff.mp hx).trans h)

/-- The number of distinct subformulas of `f` is bounded above by its parse-tree node count
`propSize f` (formalizing subformula sharing in Section 2.4, `main.tex:331`). -/
theorem card_subformulas_le_propSize [DecidableEq Atom] (f : Proposition Atom) :
    (subformulas f).card ≤ propSize f := by
  induction f with
  | atom x => simp only [subformulas_atom, Finset.card_singleton, propSize_atom, le_rfl]
  | falsum => simp only [subformulas_falsum, Finset.card_singleton, propSize_falsum, le_rfl]
  | and a b iha ihb =>
    calc (subformulas (.and a b)).card
        ≤ (subformulas a ∪ subformulas b).card + 1 := Finset.card_insert_le _ _
      _ ≤ (subformulas a).card + (subformulas b).card + 1 := by
        have := Finset.card_union_le (subformulas a) (subformulas b)
        omega
      _ ≤ propSize (.and a b) := by simp only [propSize_and]; omega
  | or a b iha ihb =>
    calc (subformulas (.or a b)).card
        ≤ (subformulas a ∪ subformulas b).card + 1 := Finset.card_insert_le _ _
      _ ≤ (subformulas a).card + (subformulas b).card + 1 := by
        have := Finset.card_union_le (subformulas a) (subformulas b)
        omega
      _ ≤ propSize (.or a b) := by simp only [propSize_or]; omega
  | imp a b iha ihb =>
    calc (subformulas (.imp a b)).card
        ≤ (subformulas a ∪ subformulas b).card + 1 := Finset.card_insert_le _ _
      _ ≤ (subformulas a).card + (subformulas b).card + 1 := by
        have := Finset.card_union_le (subformulas a) (subformulas b)
        omega
      _ ≤ propSize (.imp a b) := by simp only [propSize_imp]; omega

end Subformulas

section RelativeFormulaReferences

/-- A relative formula reference on a formula set `F` is a function `r : F → Set F`
(Definition 2.3.1, `main.tex:251-254`). -/
abbrev RelativeFormulaRef (F : Type*) := F → Set F

variable {F : Type*}

/-- Atomic combinator `Identity(f) = {f}` (Definition 2.3.1, `main.tex:256`). -/
def identityRef : RelativeFormulaRef F := fun f ↦ {f}

/-- Membership in `identityRef`. -/
@[simp]
theorem mem_identityRef_iff (f g : F) : g ∈ identityRef f ↔ g = f :=
  Set.mem_singleton_iff

/-- Atomic combinator `SubOf(f) = {g | g is a subformula of f}`
(Definition 2.3.1, `main.tex:262`). -/
def subOf {Atom : Type*} : RelativeFormulaRef (Proposition Atom) :=
  fun f ↦ {g | IsSubformula g f}

/-- Membership in `subOf`. -/
@[simp]
theorem mem_subOf_iff {Atom : Type*} (f g : Proposition Atom) :
    g ∈ subOf f ↔ IsSubformula g f :=
  Iff.rfl

/-- Atomic combinator `SuperOf(f) = {g | g is a superformula of f}`
(Definition 2.3.1, `main.tex:259`). -/
def superOf {Atom : Type*} : RelativeFormulaRef (Proposition Atom) :=
  fun f ↦ {g | IsSubformula f g}

/-- Membership in `superOf`. -/
@[simp]
theorem mem_superOf_iff {Atom : Type*} (f g : Proposition Atom) :
    g ∈ superOf f ↔ IsSubformula f g :=
  Iff.rfl

/-- Compound combinator `Both(r₁, r₂, f) = r₁(f) ∩ r₂(f)`
(Definition 2.3.1, `main.tex:268`). -/
def bothRef (r₁ r₂ : RelativeFormulaRef F) : RelativeFormulaRef F :=
  fun f ↦ r₁ f ∩ r₂ f

/-- Membership characterization for `bothRef`. -/
theorem mem_bothRef_iff (r₁ r₂ : RelativeFormulaRef F) (f g : F) :
    g ∈ bothRef r₁ r₂ f ↔ g ∈ r₁ f ∧ g ∈ r₂ f :=
  Iff.rfl

/-- Compound combinator `And(r₁, r₂, f) = ⋃_{g ∈ r₁(f)} r₂(g)`
(Definition 2.3.1, `main.tex:271`). -/
def andRef (r₁ r₂ : RelativeFormulaRef F) : RelativeFormulaRef F :=
  fun f ↦ ⋃ g ∈ r₁ f, r₂ g

/-- Membership characterization for `andRef`. -/
theorem mem_andRef_iff (r₁ r₂ : RelativeFormulaRef F) (f h : F) :
    h ∈ andRef r₁ r₂ f ↔ ∃ g ∈ r₁ f, h ∈ r₂ g := by
  simp only [andRef, Set.mem_iUnion, exists_prop]

/-- Compound combinator `That(r, f) = {f | r(f) is nonempty}`
(Definition 2.3.1, `main.tex:274-275`). -/
def thatRef (r : RelativeFormulaRef F) : RelativeFormulaRef F :=
  fun f ↦ {g | g = f ∧ (r f).Nonempty}

/-- Membership characterization for `thatRef`. -/
theorem mem_thatRef_iff (r : RelativeFormulaRef F) (f g : F) :
    g ∈ thatRef r f ↔ g = f ∧ (r f).Nonempty :=
  Iff.rfl

/-- Left unit law: `And(Identity, r) = r`. -/
@[simp]
theorem andRef_identityRef_left (r : RelativeFormulaRef F) :
    andRef identityRef r = r := by
  funext f
  ext h
  simp only [mem_andRef_iff, mem_identityRef_iff, exists_eq_left]

/-- Right unit law: `And(r, Identity) = r`. -/
@[simp]
theorem andRef_identityRef_right (r : RelativeFormulaRef F) :
    andRef r identityRef = r := by
  funext f
  ext h
  simp only [mem_andRef_iff, mem_identityRef_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩; exact hg
  · intro hh; exact ⟨h, hh, rfl⟩

/-- Associativity of sequential composition `And`. -/
theorem andRef_assoc (r₁ r₂ r₃ : RelativeFormulaRef F) :
    andRef (andRef r₁ r₂) r₃ = andRef r₁ (andRef r₂ r₃) := by
  funext f
  ext k
  simp only [mem_andRef_iff]
  constructor
  · rintro ⟨h, ⟨g, hg, hh⟩, hk⟩; exact ⟨g, hg, h, hh, hk⟩
  · rintro ⟨g, hg, h, hh, hk⟩; exact ⟨h, ⟨g, hg, hh⟩, hk⟩

/-- Commutativity of intersection `Both`. -/
theorem bothRef_comm (r₁ r₂ : RelativeFormulaRef F) :
    bothRef r₁ r₂ = bothRef r₂ r₁ := by
  funext f
  exact Set.inter_comm (r₁ f) (r₂ f)

/-- Associativity of intersection `Both`. -/
theorem bothRef_assoc (r₁ r₂ r₃ : RelativeFormulaRef F) :
    bothRef (bothRef r₁ r₂) r₃ = bothRef r₁ (bothRef r₂ r₃) := by
  funext f
  exact Set.inter_assoc (r₁ f) (r₂ f) (r₃ f)

/-- Idempotence of intersection `Both`. -/
@[simp]
theorem bothRef_self (r : RelativeFormulaRef F) :
    bothRef r r = r := by
  funext f
  exact Set.inter_self (r f)

/-- `That(r)` always selects a subset of `Identity`. -/
theorem thatRef_subset_identityRef (r : RelativeFormulaRef F) (f : F) :
    thatRef r f ⊆ identityRef f :=
  fun _ hg ↦ hg.1

/-- `That(Identity) = Identity`. -/
@[simp]
theorem thatRef_identityRef :
    thatRef (identityRef (F := F)) = identityRef := by
  funext f
  ext g
  simp only [mem_thatRef_iff, mem_identityRef_iff, and_iff_left_iff_imp]
  intro _
  exact ⟨f, rfl⟩

/-- Idempotence of the domain guard `That`. -/
@[simp]
theorem thatRef_idem (r : RelativeFormulaRef F) :
    thatRef (thatRef r) = thatRef r := by
  funext f
  ext g
  simp only [mem_thatRef_iff]
  constructor
  · rintro ⟨rfl, ⟨x, _, hr⟩⟩; exact ⟨rfl, hr⟩
  · rintro ⟨rfl, hr⟩; exact ⟨rfl, ⟨g, rfl, hr⟩⟩

/-- Sequential composition of two domain guards equals their intersection. -/
theorem andRef_thatRef_thatRef (r₁ r₂ : RelativeFormulaRef F) :
    andRef (thatRef r₁) (thatRef r₂) = bothRef (thatRef r₁) (thatRef r₂) := by
  funext f
  ext g
  simp only [mem_andRef_iff, mem_bothRef_iff, mem_thatRef_iff]
  constructor
  · rintro ⟨x, ⟨rfl, h1⟩, rfl, h2⟩; exact ⟨⟨rfl, h1⟩, ⟨rfl, h2⟩⟩
  · rintro ⟨⟨rfl, h1⟩, ⟨_, h2⟩⟩; exact ⟨g, ⟨rfl, h1⟩, rfl, h2⟩

/-- Pointwise monotonicity of `bothRef`. -/
theorem bothRef_mono {r₁ r₁' r₂ r₂' : RelativeFormulaRef F}
    (h₁ : ∀ f, r₁ f ⊆ r₁' f) (h₂ : ∀ f, r₂ f ⊆ r₂' f) (f : F) :
    bothRef r₁ r₂ f ⊆ bothRef r₁' r₂' f :=
  Set.inter_subset_inter (h₁ f) (h₂ f)

/-- Pointwise monotonicity of `andRef`. -/
theorem andRef_mono {r₁ r₁' r₂ r₂' : RelativeFormulaRef F}
    (h₁ : ∀ f, r₁ f ⊆ r₁' f) (h₂ : ∀ f, r₂ f ⊆ r₂' f) (f : F) :
    andRef r₁ r₂ f ⊆ andRef r₁' r₂' f := by
  intro h hh
  rcases (mem_andRef_iff r₁ r₂ f h).mp hh with ⟨g, hg, hgh⟩
  exact (mem_andRef_iff r₁' r₂' f h).mpr ⟨g, h₁ f hg, h₂ g hgh⟩

/-- Pointwise monotonicity of `thatRef`. -/
theorem thatRef_mono {r r' : RelativeFormulaRef F}
    (h : ∀ f, r f ⊆ r' f) (f : F) :
    thatRef r f ⊆ thatRef r' f := by
  intro g hg
  exact ⟨hg.1, hg.2.mono (h f)⟩

/-- Converse duality between `SuperOf` and `SubOf`. -/
theorem mem_superOf_iff_mem_subOf {Atom : Type*} (f g : Proposition Atom) :
    g ∈ superOf f ↔ f ∈ subOf g :=
  Iff.rfl

/-- Transitive closure idempotence: `And(SubOf, SubOf) = SubOf`. -/
@[simp]
theorem andRef_subOf_subOf {Atom : Type*} :
    andRef (subOf (Atom := Atom)) subOf = subOf := by
  funext f
  ext h
  simp only [mem_andRef_iff, mem_subOf_iff]
  constructor
  · rintro ⟨g, hgf, hhg⟩; exact hhg.trans hgf
  · intro hhf; exact ⟨h, hhf, .refl h⟩

/-- Transitive closure idempotence: `And(SuperOf, SuperOf) = SuperOf`. -/
@[simp]
theorem andRef_superOf_superOf {Atom : Type*} :
    andRef (superOf (Atom := Atom)) superOf = superOf := by
  funext f
  ext h
  simp only [mem_andRef_iff, mem_superOf_iff]
  constructor
  · rintro ⟨g, hfg, hgh⟩; exact hfg.trans hgh
  · intro hfh; exact ⟨h, hfh, .refl h⟩

/-- Antisymmetry of the subformula order yields `Both(SubOf, SuperOf) = Identity`. -/
@[simp]
theorem bothRef_subOf_superOf {Atom : Type*} :
    bothRef (subOf (Atom := Atom)) superOf = identityRef := by
  funext f
  ext g
  simp only [mem_bothRef_iff, mem_subOf_iff, mem_superOf_iff, mem_identityRef_iff]
  constructor
  · rintro ⟨hgf, hfg⟩; exact hgf.antisymm hfg
  · rintro rfl; exact ⟨.refl g, .refl g⟩

end RelativeFormulaReferences

section ConcreteDSL

universe u

/-- Principal connective operators of propositional formulas (`main.tex:280`). -/
inductive Connective : Type where
  /-- Falsum (`⊥`). -/
  | falsum
  /-- Conjunction (`∧`). -/
  | and
  /-- Disjunction (`∨`). -/
  | or
  /-- Implication (`→`). -/
  | imp
  deriving DecidableEq

/-- Principal connective of a `Cslib.Logic.PL.Proposition`, returning `none` for atoms. -/
@[expose]
def principalConnective {Atom : Type u} : Proposition Atom → Option Connective
  | .atom _ => none
  | .falsum => some .falsum
  | .and _ _ => some .and
  | .or _ _ => some .or
  | .imp _ _ => some .imp

/-- Principal connective of an atom is `none`. -/
@[simp]
theorem principalConnective_atom {Atom : Type u} (x : Atom) :
    principalConnective (.atom x) = none := rfl

/-- Principal connective of `falsum`. -/
@[simp]
theorem principalConnective_falsum {Atom : Type u} :
    principalConnective (.falsum : Proposition Atom) = some .falsum := rfl

/-- Principal connective of a conjunction. -/
@[simp]
theorem principalConnective_and {Atom : Type u} (a b : Proposition Atom) :
    principalConnective (.and a b) = some .and := rfl

/-- Principal connective of a disjunction. -/
@[simp]
theorem principalConnective_or {Atom : Type u} (a b : Proposition Atom) :
    principalConnective (.or a b) = some .or := rfl

/-- Principal connective of an implication. -/
@[simp]
theorem principalConnective_imp {Atom : Type u} (a b : Proposition Atom) :
    principalConnective (.imp a b) = some .imp := rfl

/-- Operand index (`operand=1` or `operand=2`) for binary connectives
(`main.tex:280, 299-300`). -/
inductive OperandIdx : Type where
  /-- First operand (`operand=1`: left conjunct/disjunct or implication antecedent). -/
  | first
  /-- Second operand (`operand=2`: right conjunct/disjunct or implication consequent). -/
  | second
  deriving DecidableEq

/-- Immediate operand of a propositional formula at position `idx` (`none` for nullary
formulas). -/
@[expose]
def operandAt {Atom : Type u} (idx : OperandIdx) : Proposition Atom → Option (Proposition Atom)
  | .atom _ => none
  | .falsum => none
  | .and a b => match idx with | .first => some a | .second => some b
  | .or a b => match idx with | .first => some a | .second => some b
  | .imp a b => match idx with | .first => some a | .second => some b

/-- Immediate operand of an atom is `none`. -/
@[simp]
theorem operandAt_atom {Atom : Type u} (idx : OperandIdx) (x : Atom) :
    operandAt idx (.atom x) = none := rfl

/-- Immediate operand of `falsum` is `none`. -/
@[simp]
theorem operandAt_falsum {Atom : Type u} (idx : OperandIdx) :
    operandAt idx (.falsum : Proposition Atom) = none := rfl

/-- First operand of a conjunction. -/
@[simp]
theorem operandAt_first_and {Atom : Type u} (a b : Proposition Atom) :
    operandAt .first (.and a b) = some a := rfl

/-- Second operand of a conjunction. -/
@[simp]
theorem operandAt_second_and {Atom : Type u} (a b : Proposition Atom) :
    operandAt .second (.and a b) = some b := rfl

/-- First operand of a disjunction. -/
@[simp]
theorem operandAt_first_or {Atom : Type u} (a b : Proposition Atom) :
    operandAt .first (.or a b) = some a := rfl

/-- Second operand of a disjunction. -/
@[simp]
theorem operandAt_second_or {Atom : Type u} (a b : Proposition Atom) :
    operandAt .second (.or a b) = some b := rfl

/-- First operand of an implication. -/
@[simp]
theorem operandAt_first_imp {Atom : Type u} (a b : Proposition Atom) :
    operandAt .first (.imp a b) = some a := rfl

/-- Second operand of an implication. -/
@[simp]
theorem operandAt_second_imp {Atom : Type u} (a b : Proposition Atom) :
    operandAt .second (.imp a b) = some b := rfl

/-- Every immediate operand is a subformula. -/
theorem isSubformula_of_operandAt {Atom : Type u} {idx : OperandIdx} {f g : Proposition Atom}
    (h : operandAt idx f = some g) : IsSubformula g f := by
  cases f <;> cases idx <;> simp only [operandAt, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact .andLeft (.refl _)
  · exact .andRight (.refl _)
  · exact .orLeft (.refl _)
  · exact .orRight (.refl _)
  · exact .impLeft (.refl _)
  · exact .impRight (.refl _)

/-- Every immediate operand has strictly smaller parse-tree size. -/
theorem propSize_lt_of_operandAt {Atom : Type u} {idx : OperandIdx} {f g : Proposition Atom}
    (h : operandAt idx f = some g) : propSize g < propSize f := by
  cases f <;> cases idx <;> simp only [operandAt, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> simp only [propSize_and, propSize_or, propSize_imp] <;> omega

/-- Filter a relative formula reference by an optional principal connective constraint
(`main.tex:280`). -/
def filterOp {Atom : Type u} (op : Option Connective)
    (r : RelativeFormulaRef (Proposition Atom)) : RelativeFormulaRef (Proposition Atom) :=
  fun f ↦ {g ∈ r f | ∀ c, op = some c → principalConnective g = some c}

/-- Concrete `Identity(operator=c)` combinator (`main.tex:280, 297`). -/
def identityOp {Atom : Type u} (op : Connective) : RelativeFormulaRef (Proposition Atom) :=
  filterOp (some op) identityRef

/-- Concrete `SubOf(operand=idx, operator=op)` combinator (`main.tex:280, 299-300`). -/
def subOfOperand {Atom : Type u} (idx : OperandIdx) (op : Option Connective := none) :
    RelativeFormulaRef (Proposition Atom) :=
  filterOp op (fun f ↦ {g | operandAt idx f = some g})

/-- Concrete `SuperOf(operand=idx, operator=op)` combinator (`main.tex:280`). -/
def superOfOperand {Atom : Type u} (idx : OperandIdx) (op : Option Connective := none) :
    RelativeFormulaRef (Proposition Atom) :=
  filterOp op (fun f ↦ {g | operandAt idx g = some f})

/-- Concrete `Arg(name)` combinator ignoring the frame formula and referring to a named rule
argument in the argument environment (`main.tex:281`). -/
def argRef {F ArgName : Type*} (env : ArgName → Set F) (name : ArgName) :
    RelativeFormulaRef F :=
  fun _ ↦ env name

/-- `SubOf(operand=idx)` always selects subformulas in `SubOf`. -/
theorem subOfOperand_subset_subOf {Atom : Type u} (idx : OperandIdx) (op : Option Connective)
    (f : Proposition Atom) : subOfOperand idx op f ⊆ subOf f := by
  intro g hg
  exact isSubformula_of_operandAt hg.1

/-- Converse duality between unfiltered `SuperOf(operand=idx)` and `SubOf(operand=idx)`. -/
theorem mem_superOfOperand_none_iff {Atom : Type u} (idx : OperandIdx)
    (f g : Proposition Atom) :
    g ∈ superOfOperand idx none f ↔ f ∈ subOfOperand idx none g := by
  simp only [superOfOperand, subOfOperand, filterOp, Set.mem_ofPred_eq, reduceCtorEq,
    IsEmpty.forall_iff]

/-- `Identity(operator=→)` matches a formula `f` iff `f` is an implication. -/
theorem mem_identityOp_imp_iff {Atom : Type u} (f g : Proposition Atom) :
    g ∈ identityOp .imp f ↔ g = f ∧ ∃ a b, f = .imp a b := by
  simp only [identityOp, filterOp, mem_identityRef_iff, Set.mem_ofPred_eq, Option.some.injEq]
  constructor
  · rintro ⟨rfl, hp⟩
    have hpi : principalConnective g = some .imp := hp .imp rfl
    cases g with
    | imp a b => exact ⟨rfl, a, b, rfl⟩
    | atom _ | falsum | and _ _ | or _ _ =>
      simp only [principalConnective_atom, principalConnective_falsum, principalConnective_and,
        principalConnective_or, reduceCtorEq, Option.some.injEq] at hpi
  · rintro ⟨rfl, a, b, rfl⟩
    refine ⟨rfl, ?_⟩
    rintro c rfl
    rfl

/-- `SubOf(operand=1)` of an implication `a → b` is `{a}`. -/
@[simp]
theorem subOfOperand_first_imp {Atom : Type u} (a b : Proposition Atom) :
    subOfOperand .first none (.imp a b) = {a} := by
  ext g
  simp [subOfOperand, filterOp, operandAt, eq_comm]

/-- `SubOf(operand=2)` of an implication `a → b` is `{b}`. -/
@[simp]
theorem subOfOperand_second_imp {Atom : Type u} (a b : Proposition Atom) :
    subOfOperand .second none (.imp a b) = {b} := by
  ext g
  simp [subOfOperand, filterOp, operandAt, eq_comm]

end ConcreteDSL

section BackwardRuleSpec

universe u

/-- Environment mapping named rule arguments to sets of formulas (`main.tex:281, 297`). -/
abbrev ArgEnv (Atom : Type u) := String → Set (Proposition Atom)

/-- A relative formula reference parameterized by the bound rule-argument environment. -/
abbrev ContextualRef (Atom : Type u) := ArgEnv Atom → RelativeFormulaRef (Proposition Atom)

/-- Specification of one branch created by a backward-directed Natural Deduction rule
(`NewBranch(goal, newHypotheses)` in Figure 2, `main.tex:298-300`). -/
@[ext]
structure BranchSpec (Atom : Type u) where
  /-- Relative formula reference specifying the subgoal formula of the branch. -/
  goal : ContextualRef Atom
  /-- List of relative formula references specifying newly introduced hypotheses. -/
  newHypotheses : List (ContextualRef Atom)

/-- Specification of a backward-directed Natural Deduction rule (`Rule(args, branches)` in
Figure 2, `main.tex:295-300`). -/
@[ext]
structure RuleSpec (Atom : Type u) where
  /-- Named rule-argument specifications evaluated relative to the frame (goal) formula. -/
  args : List (String × ContextualRef Atom)
  /-- Branches (subgoals and introduced hypotheses) produced upon rule application. -/
  branches : List (BranchSpec Atom)

/-- Sequential satisfaction of named rule arguments against an argument environment `env` and
frame formula `g`. -/
def MatchesArgs {Atom : Type u} (env : ArgEnv Atom) (g : Proposition Atom) :
    List (String × ContextualRef Atom) → Prop
  | [] => True
  | (name, ref) :: rest =>
    (∃ v ∈ ref env g, env name = {v}) ∧ MatchesArgs env g rest

/-- Realization of a single `BranchSpec` relative to environment `env`, context `Γ`, and frame
formula `g`, producing a subgoal sequent `(Δ, g')`. -/
def BranchSpec.Realizes {Atom : Type u} [DecidableEq Atom]
    (b : BranchSpec Atom) (env : ArgEnv Atom) (Γ : Ctx Atom) (g : Proposition Atom)
    (sub : Sequent (Atom := Atom)) : Prop :=
  sub.2 ∈ b.goal env g ∧
  ∃ hs : List (Proposition Atom),
    List.Forall₂ (fun r h ↦ h ∈ r env g) b.newHypotheses hs ∧
    sub.1 = hs.foldr insert Γ

/-- Operational semantics of a backward-ND `RuleSpec`: `rule.AppliesTo Γ g subgoals` holds when
some argument assignment satisfies `rule.args` on frame `g` and `subgoals` realizes
`rule.branches`. -/
def RuleSpec.AppliesTo {Atom : Type u} [DecidableEq Atom]
    (rule : RuleSpec Atom) (Γ : Ctx Atom) (g : Proposition Atom)
    (subgoals : List (Sequent (Atom := Atom))) : Prop :=
  ∃ env : ArgEnv Atom,
    MatchesArgs env g rule.args ∧
    List.Forall₂ (fun b s ↦ b.Realizes env Γ g s) rule.branches subgoals

/-- Figure 2 (`main.tex:295-300`): backward-directed implication introduction rule expressed in
GLF's sub-formula specification language. -/
def impIntroRuleSpec (Atom : Type u) : RuleSpec Atom where
  args := [("implication", fun _ ↦ identityOp .imp)]
  branches :=
    [{ goal := fun _ ↦ subOfOperand .second none
       newHypotheses := [fun _ ↦ subOfOperand .first none] }]

/-- Exact characterization of Figure 2's `impIntroRuleSpec`: it applies to `(Γ, g)` iff `g` is
an implication `a → b`, uniquely yielding the single subgoal `(insert a Γ, b)`. -/
theorem impIntroRuleSpec_applies_iff {Atom : Type u} [DecidableEq Atom]
    (Γ : Ctx Atom) (g : Proposition Atom) (subgoals : List (Sequent (Atom := Atom))) :
    (impIntroRuleSpec Atom).AppliesTo Γ g subgoals ↔
      ∃ a b : Proposition Atom, g = .imp a b ∧ subgoals = [(insert a Γ, b)] := by
  constructor
  · rintro ⟨env, ⟨⟨v, hv, _⟩, _⟩, hbr⟩
    rcases (mem_identityOp_imp_iff g v).mp hv with ⟨_, a, b, rfl⟩
    cases hbr with
    | cons h1 hrest =>
      cases hrest with
      | nil =>
        rcases h1 with ⟨hgoal, hs, hhs, hctx⟩
        dsimp only at hgoal hhs
        rw [subOfOperand_second_imp, Set.mem_singleton_iff] at hgoal
        cases hhs with
        | cons hh1 hhrest =>
          cases hhrest with
          | nil =>
            dsimp only at hh1
            rw [subOfOperand_first_imp, Set.mem_singleton_iff] at hh1
            rw [hh1] at hctx
            simp only [List.foldr_cons, List.foldr_nil] at hctx
            refine ⟨a, b, rfl, ?_⟩
            cases ‹Sequent (Atom := Atom)› with
            | mk Δ h' =>
              dsimp only at hgoal hctx
              subst hgoal; subst hctx
              rfl
  · rintro ⟨a, b, rfl, rfl⟩
    refine ⟨fun name ↦ if name = "implication" then {.imp a b} else ∅, ?_, ?_⟩
    · refine ⟨⟨.imp a b, ?_, by simp⟩, trivial⟩
      exact (mem_identityOp_imp_iff (.imp a b) (.imp a b)).mpr ⟨rfl, a, b, rfl⟩
    · refine List.Forall₂.cons ?_ List.Forall₂.nil
      refine ⟨?_, [a], ?_, rfl⟩
      · dsimp only
        rw [subOfOperand_second_imp]; exact Set.mem_singleton b
      · refine List.Forall₂.cons ?_ List.Forall₂.nil
        dsimp only
        rw [subOfOperand_first_imp]; exact Set.mem_singleton a

/-- Subformula preservation for Figure 2's implication introduction rule: every subgoal formula
and newly introduced hypothesis is a subformula of the original goal `g`. -/
theorem impIntroRuleSpec_subformulas {Atom : Type u} [DecidableEq Atom]
    {Γ : Ctx Atom} {g : Proposition Atom} {subgoals : List (Sequent (Atom := Atom))}
    (h : (impIntroRuleSpec Atom).AppliesTo Γ g subgoals) :
    ∀ s ∈ subgoals, IsSubformula s.2 g ∧ ∀ x ∈ s.1, x ∈ Γ ∨ IsSubformula x g := by
  rcases (impIntroRuleSpec_applies_iff Γ g subgoals).mp h with ⟨a, b, rfl, rfl⟩
  intro s hs
  simp only [List.mem_singleton] at hs
  subst hs
  refine ⟨.impRight (.refl b), ?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxΓ
  · exact Or.inr (.impLeft (.refl x))
  · exact Or.inl hxΓ

/-- Soundness of Figure 2's `impIntroRuleSpec` with respect to
`Cslib.Logic.PL.NaturalDeduction`: if every subgoal produced by applying `impIntroRuleSpec` is
derivable in `ND T`, then the original goal sequent is derivable in `ND T`. -/
theorem impIntroRuleSpec_sound {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {g : Proposition Atom}
    {subgoals : List (Sequent (Atom := Atom))}
    (happly : (impIntroRuleSpec Atom).AppliesTo Γ g subgoals)
    (hsub : ∀ s ∈ subgoals, DerivableIn (ND T) s) :
    DerivableIn (ND T) (Γ ⊢ g) := by
  rcases (impIntroRuleSpec_applies_iff Γ g subgoals).mp happly with ⟨a, b, rfl, rfl⟩
  have h1 : DerivableIn (ND T) (insert a Γ ⊢ b) :=
    hsub (insert a Γ, b) (List.mem_singleton.mpr rfl)
  exact ⟨Derivation.impI Γ h1.toDerivation⟩

/-- Concrete non-degenerate witness exercising `impIntroRuleSpec`, `subOf`, `superOf`,
`bothRef`, `andRef`, and `thatRef` on propositional formulas over `ℕ`. -/
theorem impIntroRuleSpec_nondegenerate_witness :
    let a : Proposition ℕ := .atom 0
    let b : Proposition ℕ := .atom 1
    let c : Proposition ℕ := .atom 2
    (impIntroRuleSpec ℕ).AppliesTo {c} (.imp a b) [(insert a {c}, b)] ∧
    a ∈ subOf (.imp a b) ∧
    (.imp a b) ∈ superOf a ∧
    (.imp a b) ∈ thatRef (identityOp .imp) (.imp a b) := by
  refine ⟨?_, .impLeft (.refl _), .impLeft (.refl _), ?_⟩
  · exact (impIntroRuleSpec_applies_iff _ _ _).mpr ⟨.atom 0, .atom 1, rfl, rfl⟩
  · exact ⟨rfl, ⟨.imp (.atom 0) (.atom 1),
      (mem_identityOp_imp_iff _ _).mpr ⟨rfl, .atom 0, .atom 1, rfl⟩⟩⟩

end BackwardRuleSpec

end Papers.arxiv_2106_13843

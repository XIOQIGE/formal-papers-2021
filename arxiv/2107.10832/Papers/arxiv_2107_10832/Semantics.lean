module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Singleton, "A Logic of Expertise",
   arXiv:2107.10832, https://arxiv.org/abs/2107.10832. Original paper copyright (c) 2021 Joseph
   Singleton, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Set.Lattice.Indexed

import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic.Tauto

/-!
# Syntax and Semantics of the Logic of Expertise

Formalizes Section 2 (`sec:expertise_and_soundness`) of Joseph Singleton, *"A Logic of Expertise"*
(`arXiv:2107.10832`), including the modal language `ℒ`, expertise frames and models (Definition 1),
truth conditions (Definition 2, `def:truth_conditions`), the economist example (Example 2,
`ex:economist_formalised`), and the basic validities and counterexample (Proposition 1,
`prop:basic_validities`).

## Main definitions

- `Formula`: formulas of the expertise-soundness language `ℒ` over propositional variables `Atom`.
- `ExpertiseSet`: an expertise set `P ⊆ Set X` closed under `Set.univ` (P1), complements (P2),
  and arbitrary intersections (P3), with `SetLike` instance.
- `ExpertiseFrame` and `ExpertiseModel`: expertise frames `(X, P)` and models `(X, P, v)`.
- `ExpertiseModel.Satisfies`, `ExpertiseModel.truthSet`, `ExpertiseModel.Valid`, `Valid`,
  and `SemEquiv`: satisfaction, truth sets, validity, and semantic equivalence.
- `economistModel`: the 4-state model of Example 2 (`ex:economist_formalised`).

## Main results

- `economistModel_satisfies_sound`: Example 2 (`ex:economist_formalised`).
- `prop_basic_1_neg`, `prop_basic_1_univ`, `prop_basic_2`, `prop_basic_3`, `prop_basic_4`,
  `prop_basic_5`, `prop_basic_6`, `prop_basic_7`: all seven parts of Proposition 1
  (`prop:basic_validities`), including the 3-state countermodel for the distribution axiom for `E`.
-/

public section

namespace Papers.arxiv_2107_10832

universe u v w

/-! ### Section 2.1: Syntax of `ℒ` -/

/-- Formulas of the modal language `ℒ` of expertise (`E`), soundness (`S`), and the universal
modality (`A`), built over propositional variables in `Atom`. -/
inductive Formula (Atom : Type u) : Type u
  /-- Propositional variable `p`. -/
  | atom (p : Atom)
  /-- Negation `¬φ`. -/
  | neg (φ : Formula Atom)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : Formula Atom)
  /-- Expertise modality `E φ`. -/
  | expert (φ : Formula Atom)
  /-- Soundness modality `S φ`. -/
  | sound (φ : Formula Atom)
  /-- Universal modality `A φ`. -/
  | univ (φ : Formula Atom)
  deriving DecidableEq

namespace Formula

variable {Atom : Type u}

/-- Disjunction `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)`. -/
@[expose] def or (φ ψ : Formula Atom) : Formula Atom :=
  neg (and (neg φ) (neg ψ))

/-- Material implication `φ → ψ := ¬(φ ∧ ¬ψ)`. -/
@[expose] def imp (φ ψ : Formula Atom) : Formula Atom :=
  neg (and φ (neg ψ))

/-- Biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def iff (φ ψ : Formula Atom) : Formula Atom :=
  and (imp φ ψ) (imp ψ φ)

/-- Falsum `⊥ := p₀ ∧ ¬p₀` for a default propositional variable `p₀`. -/
@[expose] def bot [Inhabited Atom] : Formula Atom :=
  and (atom default) (neg (atom default))

/-- Verum `⊤ := ¬⊥`. -/
@[expose] def top [Inhabited Atom] : Formula Atom :=
  neg bot

/-- Dual expertise operator `Ê φ := ¬E¬φ`. -/
@[expose] def dualExpert (φ : Formula Atom) : Formula Atom :=
  neg (expert (neg φ))

/-- Dual soundness operator `Ŝ φ := ¬S¬φ`. -/
@[expose] def dualSound (φ : Formula Atom) : Formula Atom :=
  neg (sound (neg φ))

/-- Dual universal operator `Â φ := ¬A¬φ` ("holds in some state"). -/
@[expose] def dualUniv (φ : Formula Atom) : Formula Atom :=
  neg (univ (neg φ))

end Formula

/-! ### Section 2.2: Expertise Frames and Models (Definition 1) -/

/-- An *expertise set* over a state space `X` is a collection `P ⊆ Set X` satisfying:
- **(P1)** `Set.univ ∈ P`,
- **(P2)** closure under complements (`A ∈ P → Aᶜ ∈ P`),
- **(P3)** closure under arbitrary intersections (`S ⊆ P → ⋂₀ S ∈ P`). -/
structure ExpertiseSet (X : Type u) : Type u where
  /-- The underlying family of subsets of `X`. -/
  carrier : Set (Set X)
  /-- **(P1)**: `X ∈ P`. -/
  univ_mem' : Set.univ ∈ carrier
  /-- **(P2)**: `P` is closed under complements. -/
  compl_mem' : ∀ {A : Set X}, A ∈ carrier → Aᶜ ∈ carrier
  /-- **(P3)**: `P` is closed under arbitrary intersections. -/
  sInter_mem' : ∀ {S : Set (Set X)}, S ⊆ carrier → ⋂₀ S ∈ carrier

namespace ExpertiseSet

variable {X : Type u}

instance instSetLike : SetLike (ExpertiseSet X) (Set X) where
  coe P := P.carrier
  coe_injective P Q h := by
    cases P
    cases Q
    simpa using h

/-- Extensionality for expertise sets: two expertise sets are equal iff they contain the same
subsets of `X`. -/
@[ext]
theorem ext {P Q : ExpertiseSet X} (h : ∀ A : Set X, A ∈ P ↔ A ∈ Q) : P = Q :=
  SetLike.ext h

/-- **(P1)**: `Set.univ` belongs to every expertise set. -/
@[simp]
theorem univ_mem (P : ExpertiseSet X) : Set.univ ∈ P :=
  P.univ_mem'

/-- **(P2)**: Expertise sets are closed under complements. -/
theorem compl_mem (P : ExpertiseSet X) {A : Set X} (hA : A ∈ P) : Aᶜ ∈ P :=
  P.compl_mem' hA

/-- Membership in an expertise set is invariant under taking complements. -/
@[simp]
theorem compl_mem_iff (P : ExpertiseSet X) {A : Set X} : Aᶜ ∈ P ↔ A ∈ P :=
  ⟨fun h ↦ by simpa using P.compl_mem h, P.compl_mem⟩

/-- **(P3)**: Expertise sets are closed under arbitrary set-indexed intersections. -/
theorem sInter_mem (P : ExpertiseSet X) {S : Set (Set X)} (hS : ∀ A ∈ S, A ∈ P) :
    ⋂₀ S ∈ P :=
  P.sInter_mem' hS

/-- By **(P1)** and **(P2)**, `∅` belongs to every expertise set. -/
@[simp]
theorem empty_mem (P : ExpertiseSet X) : (∅ : Set X) ∈ P := by
  simpa using P.compl_mem P.univ_mem

/-- Expertise sets are closed under arbitrary indexed intersections. -/
theorem iInter_mem (P : ExpertiseSet X) {ι : Sort*} {f : ι → Set X} (hf : ∀ i, f i ∈ P) :
    (⋂ i, f i) ∈ P := by
  rw [← Set.sInter_range]
  apply P.sInter_mem
  rintro _ ⟨i, rfl⟩
  exact hf i

/-- Expertise sets are closed under binary intersections. -/
theorem inter_mem (P : ExpertiseSet X) {A B : Set X} (hA : A ∈ P) (hB : B ∈ P) :
    A ∩ B ∈ P := by
  have h : A ∩ B = ⋂₀ ({A, B} : Set (Set X)) := by
    ext x
    simp
  rw [h]
  apply P.sInter_mem
  rintro C (rfl | rfl)
  · exact hA
  · exact hB

/-- Expertise sets are closed under arbitrary unions (from **(P2)** and **(P3)**). -/
theorem sUnion_mem (P : ExpertiseSet X) {S : Set (Set X)} (hS : ∀ A ∈ S, A ∈ P) :
    ⋃₀ S ∈ P := by
  have h : (⋃₀ S)ᶜ = ⋂₀ (compl '' S) := by
    ext x
    simp
  rw [← P.compl_mem_iff, h]
  apply P.sInter_mem
  rintro _ ⟨A, hA, rfl⟩
  exact P.compl_mem (hS A hA)

/-- Expertise sets are closed under arbitrary indexed unions. -/
theorem iUnion_mem (P : ExpertiseSet X) {ι : Sort*} {f : ι → Set X} (hf : ∀ i, f i ∈ P) :
    (⋃ i, f i) ∈ P := by
  rw [← Set.sUnion_range]
  apply P.sUnion_mem
  rintro _ ⟨i, rfl⟩
  exact hf i

/-- Expertise sets are closed under binary unions. -/
theorem union_mem (P : ExpertiseSet X) {A B : Set X} (hA : A ∈ P) (hB : B ∈ P) :
    A ∪ B ∈ P := by
  rw [← P.compl_mem_iff, Set.compl_union]
  exact P.inter_mem (P.compl_mem hA) (P.compl_mem hB)

/-- Expertise sets are closed under set difference. -/
theorem diff_mem (P : ExpertiseSet X) {A B : Set X} (hA : A ∈ P) (hB : B ∈ P) :
    A \ B ∈ P :=
  P.inter_mem hA (P.compl_mem hB)

/-- The discrete expertise set `Set.univ` containing all subsets of `X`. -/
def discrete (X : Type u) : ExpertiseSet X where
  carrier := Set.univ
  univ_mem' := trivial
  compl_mem' _ := trivial
  sInter_mem' _ := trivial

/-- The indiscrete expertise set `{∅, Set.univ}` on `X`. -/
def indiscrete (X : Type u) : ExpertiseSet X where
  carrier := {∅, Set.univ}
  univ_mem' := Or.inr rfl
  compl_mem' := by
    rintro A (rfl | rfl)
    · exact Or.inr Set.compl_empty
    · exact Or.inl Set.compl_univ
  sInter_mem' := by
    intro S hS
    classical
    by_cases h : (∅ : Set X) ∈ S
    · left
      exact Set.sInter_eq_empty_iff.mpr (fun _ ↦ ⟨∅, h, id⟩)
    · right
      ext x
      simp only [Set.mem_sInter, Set.mem_univ, iff_true]
      intro A hA
      rcases hS hA with rfl | rfl
      · exact False.elim (h hA)
      · trivial

instance instInhabited : Inhabited (ExpertiseSet X) :=
  ⟨indiscrete X⟩

end ExpertiseSet

/-- An *expertise frame* `F = (X, P)` over a state space `X` (Definition 1). -/
abbrev ExpertiseFrame (X : Type u) : Type u :=
  ExpertiseSet X

/-- An *expertise model* `M = (X, P, v)` consists of an expertise frame `(X, P)` and a valuation
`v : Atom → Set X` (Definition 1). -/
@[ext]
structure ExpertiseModel (X : Type u) (Atom : Type v) : Type (max u v) where
  /-- The underlying expertise frame `(X, P)`. -/
  frame : ExpertiseFrame X
  /-- Valuation assigning to each propositional variable the set of states where it holds. -/
  val : Atom → Set X

/-! ### Section 2.2: Truth Conditions (Definition 2) -/

namespace ExpertiseModel

variable {X : Type u} {Atom : Type v}

/-- Satisfaction relation `M, x ⊨ φ` for expertise models (Definition 2, `def:truth_conditions`). -/
def Satisfies (M : ExpertiseModel X Atom) : X → Formula Atom → Prop
  | x, .atom p => x ∈ M.val p
  | x, .neg φ => ¬ M.Satisfies x φ
  | x, .and φ ψ => M.Satisfies x φ ∧ M.Satisfies x ψ
  | _, .expert φ => {y | M.Satisfies y φ} ∈ M.frame
  | x, .sound φ => ∀ A ∈ M.frame, {y | M.Satisfies y φ} ⊆ A → x ∈ A
  | _, .univ φ => ∀ y : X, M.Satisfies y φ

/-- Truth set `‖φ‖_M = {x ∈ X | M, x ⊨ φ}` of a formula in an expertise model. -/
def truthSet (M : ExpertiseModel X Atom) (φ : Formula Atom) : Set X :=
  {x | M.Satisfies x φ}

/-- Semantic characterization of membership in the truth set `‖φ‖_M`. -/
@[simp]
theorem mem_truthSet (M : ExpertiseModel X Atom) (x : X) (φ : Formula Atom) :
    x ∈ M.truthSet φ ↔ M.Satisfies x φ :=
  Iff.rfl

/-- Satisfaction of an atomic proposition. -/
@[simp]
theorem satisfies_atom (M : ExpertiseModel X Atom) (x : X) (p : Atom) :
    M.Satisfies x (.atom p) ↔ x ∈ M.val p :=
  Iff.rfl

/-- Satisfaction of negation. -/
@[simp]
theorem satisfies_neg (M : ExpertiseModel X Atom) (x : X) (φ : Formula Atom) :
    M.Satisfies x (.neg φ) ↔ ¬ M.Satisfies x φ :=
  Iff.rfl

/-- Satisfaction of conjunction. -/
@[simp]
theorem satisfies_and (M : ExpertiseModel X Atom) (x : X) (φ ψ : Formula Atom) :
    M.Satisfies x (.and φ ψ) ↔ M.Satisfies x φ ∧ M.Satisfies x ψ :=
  Iff.rfl

/-- Satisfaction of the expertise modality `E φ`. -/
@[simp]
theorem satisfies_expert (M : ExpertiseModel X Atom) (x : X) (φ : Formula Atom) :
    M.Satisfies x (.expert φ) ↔ M.truthSet φ ∈ M.frame :=
  Iff.rfl

/-- Satisfaction of the soundness modality `S φ`. -/
@[simp]
theorem satisfies_sound (M : ExpertiseModel X Atom) (x : X) (φ : Formula Atom) :
    M.Satisfies x (.sound φ) ↔ ∀ A ∈ M.frame, M.truthSet φ ⊆ A → x ∈ A :=
  Iff.rfl

/-- Satisfaction of the universal modality `A φ`. -/
@[simp]
theorem satisfies_univ (M : ExpertiseModel X Atom) (x : X) (φ : Formula Atom) :
    M.Satisfies x (.univ φ) ↔ ∀ y : X, M.Satisfies y φ :=
  Iff.rfl

/-- Satisfaction of disjunction `φ ∨ ψ`. -/
@[simp]
theorem satisfies_or (M : ExpertiseModel X Atom) (x : X) (φ ψ : Formula Atom) :
    M.Satisfies x (φ.or ψ) ↔ M.Satisfies x φ ∨ M.Satisfies x ψ := by
  change ¬ (¬ M.Satisfies x φ ∧ ¬ M.Satisfies x ψ) ↔ _
  tauto

/-- Satisfaction of material implication `φ → ψ`. -/
@[simp]
theorem satisfies_imp (M : ExpertiseModel X Atom) (x : X) (φ ψ : Formula Atom) :
    M.Satisfies x (φ.imp ψ) ↔ (M.Satisfies x φ → M.Satisfies x ψ) := by
  change ¬ (M.Satisfies x φ ∧ ¬ M.Satisfies x ψ) ↔ _
  tauto

/-- Satisfaction of biconditional `φ ↔ ψ`. -/
@[simp]
theorem satisfies_iff (M : ExpertiseModel X Atom) (x : X) (φ ψ : Formula Atom) :
    M.Satisfies x (φ.iff ψ) ↔ (M.Satisfies x φ ↔ M.Satisfies x ψ) := by
  simp only [Formula.iff, satisfies_and, satisfies_imp]
  tauto

/-- Satisfaction of falsum `⊥`. -/
@[simp]
theorem satisfies_bot [Inhabited Atom] (M : ExpertiseModel X Atom) (x : X) :
    M.Satisfies x Formula.bot ↔ False := by
  change (x ∈ M.val default ∧ ¬ x ∈ M.val default) ↔ False
  tauto

/-- Satisfaction of verum `⊤`. -/
@[simp]
theorem satisfies_top [Inhabited Atom] (M : ExpertiseModel X Atom) (x : X) :
    M.Satisfies x Formula.top ↔ True := by
  simp [Formula.top]

/-- Satisfaction of the dual universal modality `Â φ`. -/
@[simp]
theorem satisfies_dualUniv (M : ExpertiseModel X Atom) (x : X) (φ : Formula Atom) :
    M.Satisfies x (.dualUniv φ) ↔ ∃ y : X, M.Satisfies y φ := by
  simp [Formula.dualUniv]

/-- Truth set of an atom. -/
@[simp]
theorem truthSet_atom (M : ExpertiseModel X Atom) (p : Atom) :
    M.truthSet (.atom p) = M.val p := by
  ext x
  simp

/-- Truth set of negation. -/
@[simp]
theorem truthSet_neg (M : ExpertiseModel X Atom) (φ : Formula Atom) :
    M.truthSet (.neg φ) = (M.truthSet φ)ᶜ := by
  ext x
  simp

/-- Truth set of conjunction. -/
@[simp]
theorem truthSet_and (M : ExpertiseModel X Atom) (φ ψ : Formula Atom) :
    M.truthSet (.and φ ψ) = M.truthSet φ ∩ M.truthSet ψ := by
  ext x
  simp

/-- Truth set of disjunction. -/
@[simp]
theorem truthSet_or (M : ExpertiseModel X Atom) (φ ψ : Formula Atom) :
    M.truthSet (φ.or ψ) = M.truthSet φ ∪ M.truthSet ψ := by
  ext x
  simp

/-- Truth set of implication. -/
@[simp]
theorem truthSet_imp (M : ExpertiseModel X Atom) (φ ψ : Formula Atom) :
    M.truthSet (φ.imp ψ) = (M.truthSet φ)ᶜ ∪ M.truthSet ψ := by
  ext x
  simp [imp_iff_not_or]

/-- Truth set of falsum. -/
@[simp]
theorem truthSet_bot [Inhabited Atom] (M : ExpertiseModel X Atom) :
    M.truthSet Formula.bot = ∅ := by
  ext x
  simp

/-- Truth set of verum. -/
@[simp]
theorem truthSet_top [Inhabited Atom] (M : ExpertiseModel X Atom) :
    M.truthSet Formula.top = Set.univ := by
  ext x
  simp

/-- Model validity `M ⊨ φ`: `M, x ⊨ φ` for all `x ∈ X`. -/
def Valid (M : ExpertiseModel X Atom) (φ : Formula Atom) : Prop :=
  ∀ x : X, M.Satisfies x φ

/-- Characterization of model validity. -/
theorem valid_iff (M : ExpertiseModel X Atom) (φ : Formula Atom) :
    M.Valid φ ↔ ∀ x : X, M.Satisfies x φ :=
  Iff.rfl

/-- Model validity of an implication is inclusion of truth sets. -/
theorem valid_imp_iff_subset (M : ExpertiseModel X Atom) (φ ψ : Formula Atom) :
    M.Valid (φ.imp ψ) ↔ M.truthSet φ ⊆ M.truthSet ψ := by
  simp [Valid, Set.subset_def]

/-- Model validity of a biconditional is equality of truth sets. -/
theorem valid_iff_iff_truthSet_eq (M : ExpertiseModel X Atom) (φ ψ : Formula Atom) :
    M.Valid (φ.iff ψ) ↔ M.truthSet φ = M.truthSet ψ := by
  simp [Valid, Set.ext_iff]

end ExpertiseModel

/-- Frame validity `F ⊨ φ`: `φ` holds in every model `(X, P, v)` built on `F`. -/
def ExpertiseFrame.Valid {X : Type u} (F : ExpertiseFrame X) {Atom : Type v}
    (φ : Formula Atom) : Prop :=
  ∀ v : Atom → Set X, ExpertiseModel.Valid ⟨F, v⟩ φ

/-- Characterization of frame validity. -/
theorem ExpertiseFrame.valid_iff {X : Type u} (F : ExpertiseFrame X) {Atom : Type v}
    (φ : Formula Atom) :
    F.Valid φ ↔ ∀ (v : Atom → Set X) (x : X), ExpertiseModel.Satisfies ⟨F, v⟩ x φ :=
  Iff.rfl

/-- Global validity `⊨ φ` across all expertise models (Definition 2). -/
def Valid {Atom : Type u} (φ : Formula Atom) : Prop :=
  ∀ (X : Type u) (M : ExpertiseModel X Atom), M.Valid φ

/-- Characterization of global validity. -/
theorem valid_iff {Atom : Type u} (φ : Formula Atom) :
    Valid φ ↔ ∀ (X : Type u) (M : ExpertiseModel X Atom) (x : X), M.Satisfies x φ :=
  Iff.rfl

/-- Validity across all expertise models coincides with validity across all expertise frames. -/
theorem valid_iff_forall_frame {Atom : Type u} (φ : Formula Atom) :
    Valid φ ↔ ∀ (X : Type u) (F : ExpertiseFrame X), F.Valid φ := by
  constructor
  · intro h X F v
    exact h X ⟨F, v⟩
  · intro h X M
    exact h X M.frame M.val

/-- Semantic equivalence `φ ≡ ψ` (`⊨ φ ↔ ψ`, Definition 2). -/
def SemEquiv {Atom : Type u} (φ ψ : Formula Atom) : Prop :=
  Valid (φ.iff ψ)

/-- Characterization of semantic equivalence. -/
theorem semEquiv_iff {Atom : Type u} (φ ψ : Formula Atom) :
    SemEquiv φ ψ ↔ ∀ (X : Type u) (M : ExpertiseModel X Atom) (x : X),
      M.Satisfies x φ ↔ M.Satisfies x ψ := by
  simp only [SemEquiv, valid_iff, ExpertiseModel.satisfies_iff]

/-- Semantic equivalence is reflexive. -/
theorem SemEquiv.refl {Atom : Type u} (φ : Formula Atom) : SemEquiv φ φ :=
  fun _ _ _ ↦ by simp

/-- Semantic equivalence is symmetric. -/
theorem SemEquiv.symm {Atom : Type u} {φ ψ : Formula Atom} (h : SemEquiv φ ψ) :
    SemEquiv ψ φ := by
  intro X M x
  have hx := h X M x
  simp only [ExpertiseModel.satisfies_iff] at hx ⊢
  exact hx.symm

/-- Semantic equivalence is transitive. -/
theorem SemEquiv.trans {Atom : Type u} {φ ψ χ : Formula Atom}
    (h₁ : SemEquiv φ ψ) (h₂ : SemEquiv ψ χ) : SemEquiv φ χ := by
  intro X M x
  have h1 := h₁ X M x
  have h2 := h₂ X M x
  simp only [ExpertiseModel.satisfies_iff] at h1 h2 ⊢
  exact h1.trans h2

/-! ### Example 2 (`ex:economist_formalised`): The Economist Model -/

/-- The four states `a, b, c, d` of the economist model in Example 2 (`ex:economist_formalised`). -/
inductive EconomistState : Type
  /-- State `a`: `r ∧ p`. -/
  | a
  /-- State `b`: `¬r ∧ p`. -/
  | b
  /-- State `c`: `r ∧ ¬p`. -/
  | c
  /-- State `d`: `¬r ∧ ¬p`. -/
  | d
  deriving DecidableEq

/-- The expertise set `P = {∅, {a, c}, {b, d}, X}` of Example 2 (`ex:economist_formalised`). -/
def economistExpertiseSet : ExpertiseSet EconomistState where
  carrier := {∅, {EconomistState.a, EconomistState.c},
    {EconomistState.b, EconomistState.d}, Set.univ}
  univ_mem' := Or.inr (Or.inr (Or.inr rfl))
  compl_mem' := by
    rintro A (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inr (Or.inr Set.compl_empty))
    · refine Or.inr (Or.inr (Or.inl ?_))
      ext x
      cases x <;> simp
    · refine Or.inr (Or.inl ?_)
      ext x
      cases x <;> simp
    · exact Or.inl Set.compl_univ
  sInter_mem' := by
    intro S hS
    classical
    by_cases hEmpty : (∅ : Set EconomistState) ∈ S
    · left
      exact Set.sInter_eq_empty_iff.mpr (fun _ ↦ ⟨∅, hEmpty, id⟩)
    · by_cases hAC : ({EconomistState.a, EconomistState.c} : Set EconomistState) ∈ S
      · by_cases hBD : ({EconomistState.b, EconomistState.d} : Set EconomistState) ∈ S
        · left
          ext x
          simp only [Set.mem_sInter, Set.mem_empty_iff_false, iff_false, not_forall]
          cases x
          · exact ⟨{EconomistState.b, EconomistState.d}, hBD, by simp⟩
          · exact ⟨{EconomistState.a, EconomistState.c}, hAC, by simp⟩
          · exact ⟨{EconomistState.b, EconomistState.d}, hBD, by simp⟩
          · exact ⟨{EconomistState.a, EconomistState.c}, hAC, by simp⟩
        · right; left
          ext x
          simp only [Set.mem_sInter]
          constructor
          · intro hx
            exact hx _ hAC
          · intro hx A hA
            rcases hS hA with rfl | rfl | rfl | rfl
            · exact False.elim (hEmpty hA)
            · exact hx
            · exact False.elim (hBD hA)
            · trivial
      · by_cases hBD : ({EconomistState.b, EconomistState.d} : Set EconomistState) ∈ S
        · right; right; left
          ext x
          simp only [Set.mem_sInter]
          constructor
          · intro hx
            exact hx _ hBD
          · intro hx A hA
            rcases hS hA with rfl | rfl | rfl | rfl
            · exact False.elim (hEmpty hA)
            · exact False.elim (hAC hA)
            · exact hx
            · trivial
        · right; right; right
          ext x
          simp only [Set.mem_sInter, Set.mem_univ, iff_true]
          intro A hA
          rcases hS hA with rfl | rfl | rfl | rfl
          · exact False.elim (hEmpty hA)
          · exact False.elim (hAC hA)
          · exact False.elim (hBD hA)
          · trivial

/-- The 4-state expertise model `M = (X, P, v)` of Example 2 (`ex:economist_formalised`) with
`v(r) = {a, c}` and `v(p) = {a, b}`. -/
def economistModel {Atom : Type v} (r p : Atom) : ExpertiseModel EconomistState Atom where
  frame := economistExpertiseSet
  val q := {x | (q = r ∧ (x = .a ∨ x = .c)) ∨ (q = p ∧ (x = .a ∨ x = .b))}

/-- Membership characterization for `economistExpertiseSet`. -/
theorem mem_economistExpertiseSet_iff (A : Set EconomistState) :
    A ∈ economistExpertiseSet ↔
      A = ∅ ∨ A = {EconomistState.a, EconomistState.c} ∨
      A = {EconomistState.b, EconomistState.d} ∨ A = Set.univ :=
  Iff.rfl

/-- Truth table at all four states in Example 2 (`ex:economist_formalised`). -/
theorem economistModel_states {Atom : Type v} {r p : Atom} (hrp : r ≠ p) :
    (economistModel r p).Satisfies .a (.and (.atom r) (.atom p)) ∧
    (economistModel r p).Satisfies .b (.and (.neg (.atom r)) (.atom p)) ∧
    (economistModel r p).Satisfies .c (.and (.atom r) (.neg (.atom p))) ∧
    (economistModel r p).Satisfies .d (.and (.neg (.atom r)) (.neg (.atom p))) := by
  simp [economistModel, hrp, hrp.symm]

/-- In Example 2 (`ex:economist_formalised`), `‖r‖_M = {a, c} ∈ P`, so `M ⊨ E r`. -/
theorem economistModel_valid_expert_r {Atom : Type v} {r p : Atom} (hrp : r ≠ p) :
    (economistModel r p).Valid (.expert (.atom r)) := by
  intro _
  rw [ExpertiseModel.satisfies_expert]
  have htr : (economistModel r p).truthSet (.atom r) = {EconomistState.a, EconomistState.c} := by
    ext x
    cases x <;> simp [economistModel, hrp]
  rw [htr]
  exact Or.inr (Or.inl rfl)

/-- In Example 2 (`ex:economist_formalised`), `‖p‖_M = {a, b} ∉ P`, so `M ⊨ ¬E p`. -/
theorem economistModel_valid_not_expert_p {Atom : Type v} {r p : Atom} (hrp : r ≠ p) :
    (economistModel r p).Valid (.neg (.expert (.atom p))) := by
  intro _
  rw [ExpertiseModel.satisfies_neg, ExpertiseModel.satisfies_expert]
  have htp : (economistModel r p).truthSet (.atom p) = {EconomistState.a, EconomistState.b} := by
    ext x
    cases x <;> simp [economistModel, hrp.symm]
  rw [htp]
  rintro (h | h | h | h)
  · have := Set.ext_iff.mp h .a; simp at this
  · have := Set.ext_iff.mp h .b; simp at this
  · have := Set.ext_iff.mp h .a; simp at this
  · have := Set.ext_iff.mp h .c; simp at this

/-- In Example 2 (`ex:economist_formalised`), `‖r ∧ p‖_M = {a}`, `M, c ⊭ r ∧ p`, yet
`M, c ⊨ S(r ∧ p)`. -/
theorem economistModel_satisfies_sound {Atom : Type v} {r p : Atom} (hrp : r ≠ p) :
    (economistModel r p).truthSet (.and (.atom r) (.atom p)) = {EconomistState.a} ∧
    ¬ (economistModel r p).Satisfies .c (.and (.atom r) (.atom p)) ∧
    (economistModel r p).Satisfies .c (.sound (.and (.atom r) (.atom p))) := by
  have htrp : (economistModel r p).truthSet (.and (.atom r) (.atom p)) = {EconomistState.a} := by
    ext x
    cases x <;> simp [economistModel, hrp, hrp.symm]
  refine ⟨htrp, ?_, ?_⟩
  · simp [economistModel, hrp.symm]
  · rw [ExpertiseModel.satisfies_sound, htrp]
    rintro A (rfl | rfl | rfl | rfl) hsub
    · exact False.elim (hsub rfl)
    · exact Or.inr rfl
    · have ha : EconomistState.a ∈ ({EconomistState.b, EconomistState.d} : Set EconomistState) :=
        hsub rfl
      simp at ha
    · trivial

/-! ### Proposition 1 (`prop:basic_validities`): Basic Validities and Counterexample -/

/-- Proposition 1(1a) (`prop:basic_validities`): `E φ ≡ E ¬φ`. -/
theorem prop_basic_1_neg {Atom : Type u} (φ : Formula Atom) :
    SemEquiv (.expert φ) (.expert (.neg φ)) := by
  intro X M x
  simp [ExpertiseModel.truthSet_neg]

/-- Proposition 1(1b) (`prop:basic_validities`): `E φ ≡ A E φ`. -/
theorem prop_basic_1_univ {Atom : Type u} (φ : Formula Atom) :
    SemEquiv (.expert φ) (.univ (.expert φ)) := by
  intro X M x
  simp only [ExpertiseModel.satisfies_iff, ExpertiseModel.satisfies_expert,
    ExpertiseModel.satisfies_univ]
  exact ⟨fun h _ ↦ h, fun h ↦ h x⟩

/-- Proposition 1(2) (`prop:basic_validities`): for every expertise model `M` and formula `φ`,
either `M ⊨ E φ` or `M ⊨ ¬E φ`. -/
theorem prop_basic_2 {X : Type u} {Atom : Type v} (M : ExpertiseModel X Atom)
    (φ : Formula Atom) :
    M.Valid (.expert φ) ∨ M.Valid (.neg (.expert φ)) := by
  classical
  by_cases h : M.truthSet φ ∈ M.frame
  · exact Or.inl (fun _ ↦ h)
  · exact Or.inr (fun _ ↦ h)

/-- Proposition 1(3) (individual components): `⊨ E ⊤`. -/
theorem valid_expert_top {Atom : Type u} [Inhabited Atom] :
    Valid (Formula.expert (Formula.top : Formula Atom)) := by
  intro X M x
  simp

/-- Proposition 1(3) (individual components): `⊨ E ⊥`. -/
theorem valid_expert_bot {Atom : Type u} [Inhabited Atom] :
    Valid (Formula.expert (Formula.bot : Formula Atom)) := by
  intro X M x
  simp

/-- Proposition 1(3) (individual components): `⊨ E E φ`. -/
theorem valid_expert_expert {Atom : Type u} (φ : Formula Atom) :
    Valid (Formula.expert (.expert φ)) := by
  intro X M x
  classical
  rw [ExpertiseModel.satisfies_expert]
  by_cases h : M.truthSet φ ∈ M.frame
  · have hEq : M.truthSet (.expert φ) = Set.univ := by
      ext y
      simp [h]
    rw [hEq]
    exact M.frame.univ_mem
  · have hEq : M.truthSet (.expert φ) = ∅ := by
      ext y
      simp [h]
    rw [hEq]
    exact M.frame.empty_mem

/-- Proposition 1(3) (`prop:basic_validities`): `⊨ E ⊤ ∧ E ⊥ ∧ E E φ`. -/
theorem prop_basic_3 {Atom : Type u} [Inhabited Atom] (φ : Formula Atom) :
    Valid ((Formula.expert .top).and ((Formula.expert .bot).and (.expert (.expert φ)))) := by
  intro X M x
  exact ⟨valid_expert_top X M x, valid_expert_bot X M x, valid_expert_expert φ X M x⟩

/-- Proposition 1(4) (`prop:basic_validities`): `⊨ (E φ ∧ E ψ) → E(φ ∧ ψ)`. -/
theorem prop_basic_4 {Atom : Type u} (φ ψ : Formula Atom) :
    Valid (((Formula.expert φ).and (.expert ψ)).imp (.expert (φ.and ψ))) := by
  intro X M x
  simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_and,
    ExpertiseModel.satisfies_expert, ExpertiseModel.truthSet_and]
  rintro ⟨hφ, hψ⟩
  exact M.frame.inter_mem hφ hψ

/-- The three states `a, b, c` of the countermodel in Footnote 2 of Proposition 1(5). -/
inductive DistribCounterState : Type
  /-- State `a`. -/
  | a
  /-- State `b`. -/
  | b
  /-- State `c`. -/
  | c
  deriving DecidableEq

/-- The 3-state expertise set `P = {∅, {a}, {b, c}, X}` from Footnote 2 of Proposition 1(5). -/
def distribCounterExpertiseSet : ExpertiseSet (ULift.{u} DistribCounterState) where
  carrier := {∅, {ULift.up .a}, {ULift.up .b, ULift.up .c}, Set.univ}
  univ_mem' := Or.inr (Or.inr (Or.inr rfl))
  compl_mem' := by
    rintro A (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inr (Or.inr Set.compl_empty))
    · refine Or.inr (Or.inr (Or.inl ?_))
      ext ⟨x⟩
      cases x <;> simp
    · refine Or.inr (Or.inl ?_)
      ext ⟨x⟩
      cases x <;> simp
    · exact Or.inl Set.compl_univ
  sInter_mem' := by
    intro S hS
    classical
    by_cases hEmpty : (∅ : Set (ULift.{u} DistribCounterState)) ∈ S
    · left
      exact Set.sInter_eq_empty_iff.mpr (fun _ ↦ ⟨∅, hEmpty, id⟩)
    · by_cases hA : ({ULift.up DistribCounterState.a} : Set (ULift.{u} DistribCounterState)) ∈ S
      · by_cases hBC :
            ({ULift.up DistribCounterState.b, ULift.up .c} :
              Set (ULift.{u} DistribCounterState)) ∈ S
        · left
          ext ⟨x⟩
          simp only [Set.mem_sInter, Set.mem_empty_iff_false, iff_false, not_forall]
          cases x
          · exact ⟨{ULift.up .b, ULift.up .c}, hBC, by simp⟩
          · exact ⟨{ULift.up .a}, hA, by simp⟩
          · exact ⟨{ULift.up .a}, hA, by simp⟩
        · right; left
          ext ⟨x⟩
          simp only [Set.mem_sInter]
          constructor
          · intro hx
            exact hx _ hA
          · intro hx A hAmem
            rcases hS hAmem with rfl | rfl | rfl | rfl
            · exact False.elim (hEmpty hAmem)
            · exact hx
            · exact False.elim (hBC hAmem)
            · trivial
      · by_cases hBC :
            ({ULift.up DistribCounterState.b, ULift.up .c} :
              Set (ULift.{u} DistribCounterState)) ∈ S
        · right; right; left
          ext ⟨x⟩
          simp only [Set.mem_sInter]
          constructor
          · intro hx
            exact hx _ hBC
          · intro hx A hAmem
            rcases hS hAmem with rfl | rfl | rfl | rfl
            · exact False.elim (hEmpty hAmem)
            · exact False.elim (hA hAmem)
            · exact hx
            · trivial
        · right; right; right
          ext ⟨x⟩
          simp only [Set.mem_sInter, Set.mem_univ, iff_true]
          intro A hAmem
          rcases hS hAmem with rfl | rfl | rfl | rfl
          · exact False.elim (hEmpty hAmem)
          · exact False.elim (hA hAmem)
          · exact False.elim (hBC hAmem)
          · trivial

/-- The 3-state countermodel of Footnote 2 in Proposition 1(5) (`prop:basic_validities`), with
`v(p) = {a}` and `v(q) = {b}`. -/
def distribCounterModel {Atom : Type u} (p q : Atom) :
    ExpertiseModel (ULift.{u} DistribCounterState) Atom where
  frame := distribCounterExpertiseSet
  val s := {x | (s = p ∧ x = ULift.up .a) ∨ (s = q ∧ x = ULift.up .b)}

/-- Footnote 2 of Proposition 1(5): the 3-state countermodel satisfies
`E(p → q) ∧ E p ∧ ¬E q`. -/
theorem distribCounterModel_refutes {Atom : Type u} {p q : Atom} (hpq : p ≠ q) :
    (distribCounterModel p q).Valid
      (.and (.expert (Formula.imp (.atom p) (.atom q)))
        (.and (.expert (.atom p)) (.neg (.expert (.atom q))))) := by
  intro _
  have htp : (distribCounterModel p q).truthSet (.atom p) = {ULift.up .a} := by
    ext ⟨x⟩
    cases x <;> simp [distribCounterModel, hpq]
  have htq : (distribCounterModel p q).truthSet (.atom q) = {ULift.up .b} := by
    ext ⟨x⟩
    cases x <;> simp [distribCounterModel, hpq.symm]
  have htimp : (distribCounterModel p q).truthSet (Formula.imp (.atom p) (.atom q)) =
      {ULift.up .b, ULift.up .c} := by
    ext ⟨x⟩
    cases x <;> simp [distribCounterModel, hpq, hpq.symm]
  refine ⟨?_, ?_, ?_⟩
  · rw [ExpertiseModel.satisfies_expert, htimp]
    exact Or.inr (Or.inr (Or.inl rfl))
  · rw [ExpertiseModel.satisfies_expert, htp]
    exact Or.inr (Or.inl rfl)
  · rw [ExpertiseModel.satisfies_neg, ExpertiseModel.satisfies_expert, htq]
    rintro (h | h | h | h)
    · have := Set.ext_iff.mp h (ULift.up .b); simp at this
    · have := Set.ext_iff.mp h (ULift.up .b); simp at this
    · have := Set.ext_iff.mp h (ULift.up .c); simp at this
    · have := Set.ext_iff.mp h (ULift.up .a); simp at this

/-- Proposition 1(5) (`prop:basic_validities`): the distribution axiom
`E(φ → ψ) → (E φ → E ψ)` is not in general valid. -/
theorem prop_basic_5 {Atom : Type u} {p q : Atom} (hpq : p ≠ q) :
    ¬ Valid (Formula.imp (.expert (Formula.imp (.atom p) (.atom q)))
      (Formula.imp (.expert (.atom p)) (.expert (.atom q)))) := by
  intro hValid
  have hAt := hValid (ULift.{u} DistribCounterState) (distribCounterModel p q) (ULift.up .a)
  have hRef := distribCounterModel_refutes hpq (ULift.up .a)
  simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_and,
    ExpertiseModel.satisfies_neg] at hAt hRef
  exact hRef.2.2 (hAt hRef.1 hRef.2.1)

/-- Proposition 1(6) (`prop:basic_validities`): `⊨ φ → S φ`. -/
theorem prop_basic_6 {Atom : Type u} (φ : Formula Atom) :
    Valid (φ.imp (.sound φ)) := by
  intro X M x
  simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_sound]
  intro hx A _ hsub
  exact hsub hx

/-- Model-local form of Proposition 1(7): if `M ⊨ φ → ψ`, then `M ⊨ (S φ ∧ E ψ) → ψ`. -/
theorem model_valid_sound_expert_imp {X : Type u} {Atom : Type v}
    (M : ExpertiseModel X Atom) {φ ψ : Formula Atom} (h : M.Valid (φ.imp ψ)) :
    M.Valid (((Formula.sound φ).and (.expert ψ)).imp ψ) := by
  intro x
  simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_and,
    ExpertiseModel.satisfies_sound, ExpertiseModel.satisfies_expert]
  rintro ⟨hS, hE⟩
  exact hS (M.truthSet ψ) hE ((M.valid_imp_iff_subset φ ψ).mp h)

/-- Proposition 1(7) (`prop:basic_validities`): if `⊨ φ → ψ`, then `⊨ (S φ ∧ E ψ) → ψ`. -/
theorem prop_basic_7 {Atom : Type u} {φ ψ : Formula Atom} (h : Valid (φ.imp ψ)) :
    Valid (((Formula.sound φ).and (.expert ψ)).imp ψ) :=
  fun X M ↦ model_valid_sound_expert_imp M (h X M)

end Papers.arxiv_2107_10832

end

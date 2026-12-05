module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adam Bjorndahl and Joseph Y. Halpern, "Language-based Decisions", arXiv:2106.11494 (v1),
https://arxiv.org/abs/2106.11494 (EPTCS 335, 2021, pp. 55-67, DOI: 10.4204/EPTCS.335.5).
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Logic.Propositional.Basic
public import PaperLib.Order.Extension.AdditiveUtility
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Core Definitions for Language-Based Decisions (`arXiv:2106.11494v1`)

Core data structures, syntax, semantics, and decision-theoretic axioms from Adam Bjorndahl and
Joseph Y. Halpern, *Language-based Decisions*
(`language-based_decisions.tex`, `arXiv:2106.11494v1`), placed
strictly inside `namespace Papers.arxiv_2106_11494` and built on canonical carriers from
`PaperLib.Logic.Propositional.Basic`, `PaperLib.Order.Extension.AdditiveUtility`, and
`PaperLib.Probability.ProbabilityMassFunction.Basic`.
-/

public section

universe u v

namespace Papers.arxiv_2106_11494

open PropositionalLogic Order ProbabilityTheory

section BasicModelsAndActions

variable {Φ Ω : Type*}

/-- A basic model `M = (Ω, ⟦·⟧_M)` over the propositional language over `Φ`, consisting of a
nonempty state space `Ω` and a valuation `val : Φ → Set Ω`. -/
@[ext]
structure BasicModel (Φ Ω : Type*) where
  /-- Nonemptiness of the state space `Ω`. -/
  nonempty : Nonempty Ω
  /-- Atomic valuation mapping each primitive proposition `p : Φ` to a set of states. -/
  val : Φ → Set Ω

namespace BasicModel

/-- Truth set `⟦φ⟧_M ⊆ Ω` of a propositional formula `φ` in a basic model `M`. -/
def truthSet (M : BasicModel Φ Ω) (φ : PropFormula Φ) : Set Ω :=
  PropositionalLogic.truthSet M.val φ

/-- Definitional equality unfolding `BasicModel.truthSet`. -/
lemma truthSet_def (M : BasicModel Φ Ω) (φ : PropFormula Φ) :
    M.truthSet φ = PropositionalLogic.truthSet M.val φ := by
  delta BasicModel.truthSet; rfl

@[simp, grind =] lemma truthSet_var (M : BasicModel Φ Ω) (p : Φ) :
    M.truthSet (.var p) = M.val p := by
  rw [truthSet_def]; exact PropositionalLogic.truthSet_var M.val p
@[simp, grind =] lemma truthSet_top (M : BasicModel Φ Ω) : M.truthSet .top = Set.univ := by
  rw [truthSet_def]; exact PropositionalLogic.truthSet_top M.val
@[simp, grind =] lemma truthSet_bot (M : BasicModel Φ Ω) : M.truthSet .bot = ∅ := by
  rw [truthSet_def]; exact PropositionalLogic.truthSet_bot M.val
@[simp, grind =] lemma truthSet_neg (M : BasicModel Φ Ω) (φ : PropFormula Φ) :
    M.truthSet (.neg φ) = (M.truthSet φ)ᶜ := by
  simp only [truthSet_def]; exact PropositionalLogic.truthSet_neg M.val φ
@[simp, grind =] lemma truthSet_and (M : BasicModel Φ Ω) (φ ψ : PropFormula Φ) :
    M.truthSet (.and φ ψ) = M.truthSet φ ∩ M.truthSet ψ := by
  simp only [truthSet_def]; exact PropositionalLogic.truthSet_and M.val φ ψ
@[simp, grind =] lemma truthSet_or (M : BasicModel Φ Ω) (φ ψ : PropFormula Φ) :
    M.truthSet (.or φ ψ) = M.truthSet φ ∪ M.truthSet ψ := by
  simp only [truthSet_def]; exact PropositionalLogic.truthSet_or M.val φ ψ

/-- Satisfaction `M, ω ⊨ φ`, meaning `ω ∈ M.truthSet φ`. -/
def Satisfies (M : BasicModel Φ Ω) (ω : Ω) (φ : PropFormula Φ) : Prop :=
  PropositionalLogic.Satisfies M.val ω φ

/-- Definitional equality unfolding `BasicModel.Satisfies`. -/
lemma satisfies_def (M : BasicModel Φ Ω) (ω : Ω) (φ : PropFormula Φ) :
    M.Satisfies ω φ = PropositionalLogic.Satisfies M.val ω φ := by
  delta BasicModel.Satisfies; rfl

@[simp, grind =] lemma satisfies_iff {M : BasicModel Φ Ω} {ω : Ω} {φ : PropFormula Φ} :
    M.Satisfies ω φ ↔ ω ∈ M.truthSet φ := by
  rw [satisfies_def, truthSet_def]; exact PropositionalLogic.satisfies_iff

/-- Satisfiability of a formula `φ` in a basic model `M`: `⟦φ⟧_M ≠ ∅`. -/
def IsSatisfiableIn (M : BasicModel Φ Ω) (φ : PropFormula Φ) : Prop :=
  (M.truthSet φ).Nonempty

/-- Definitional equality unfolding `BasicModel.IsSatisfiableIn`. -/
lemma isSatisfiableIn_def (M : BasicModel Φ Ω) (φ : PropFormula Φ) :
    M.IsSatisfiableIn φ = (M.truthSet φ).Nonempty := by
  delta BasicModel.IsSatisfiableIn; rfl

@[simp, grind =] lemma isSatisfiableIn_iff {M : BasicModel Φ Ω} {φ : PropFormula Φ} :
    M.IsSatisfiableIn φ ↔ (M.truthSet φ).Nonempty := by
  rw [isSatisfiableIn_def]

/-- Validity of a formula `φ` in a basic model `M`: `⟦φ⟧_M = Ω`. -/
def IsValidIn (M : BasicModel Φ Ω) (φ : PropFormula Φ) : Prop :=
  M.truthSet φ = Set.univ

/-- Definitional equality unfolding `BasicModel.IsValidIn`. -/
lemma isValidIn_def (M : BasicModel Φ Ω) (φ : PropFormula Φ) :
    M.IsValidIn φ = (M.truthSet φ = Set.univ) := by
  delta BasicModel.IsValidIn; rfl

@[simp, grind =] lemma isValidIn_iff {M : BasicModel Φ Ω} {φ : PropFormula Φ} :
    M.IsValidIn φ ↔ M.truthSet φ = Set.univ := by
  rw [isValidIn_def]

/-- Theory `Th(ω) = {φ | ω ∈ ⟦φ⟧_M}` of a state `ω` in a basic model `M`. -/
def theory (M : BasicModel Φ Ω) (ω : Ω) : Set (PropFormula Φ) :=
  PropositionalLogic.theory M.val ω

/-- Definitional equality unfolding `BasicModel.theory`. -/
lemma theory_def (M : BasicModel Φ Ω) (ω : Ω) :
    M.theory ω = PropositionalLogic.theory M.val ω := by
  delta BasicModel.theory; rfl

@[simp, grind =] lemma mem_theory_iff {M : BasicModel Φ Ω} {ω : Ω} {φ : PropFormula Φ} :
    φ ∈ M.theory ω ↔ ω ∈ M.truthSet φ := by
  rw [theory_def, truthSet_def]; exact PropositionalLogic.mem_theory_iff

/-- Theory equivalence `ω₁ ≡ ω₂` in a basic model `M`, meaning `Th(ω₁) = Th(ω₂)`. -/
def TheoryEquiv (M : BasicModel Φ Ω) (ω₁ ω₂ : Ω) : Prop :=
  PropositionalLogic.TheoryEquiv M.val ω₁ ω₂

/-- Definitional equality unfolding `BasicModel.TheoryEquiv`. -/
lemma theoryEquiv_def (M : BasicModel Φ Ω) (ω₁ ω₂ : Ω) :
    M.TheoryEquiv ω₁ ω₂ = PropositionalLogic.TheoryEquiv M.val ω₁ ω₂ := by
  delta BasicModel.TheoryEquiv; rfl

/-- The `Setoid` on `Ω` induced by `M.TheoryEquiv`. -/
@[expose] def theoryEquivSetoid (M : BasicModel Φ Ω) : Setoid Ω :=
  PropositionalLogic.theoryEquivSetoid M.val

@[simp] lemma theoryEquivSetoid_r (M : BasicModel Φ Ω) (ω₁ ω₂ : Ω) :
    M.theoryEquivSetoid.r ω₁ ω₂ ↔ M.TheoryEquiv ω₁ ω₂ := by
  rw [theoryEquiv_def]; exact PropositionalLogic.theoryEquivSetoid_r M.val ω₁ ω₂

/-- A basic model `M` is `F`-rich if every formula `φ ∈ F` is satisfiable in `M`. -/
def IsRich (M : BasicModel Φ Ω) (F : Finset (PropFormula Φ)) : Prop :=
  ∀ φ ∈ F, M.IsSatisfiableIn φ

/-- Definitional equality unfolding `BasicModel.IsRich`. -/
lemma isRich_def (M : BasicModel Φ Ω) (F : Finset (PropFormula Φ)) :
    M.IsRich F = ∀ φ ∈ F, M.IsSatisfiableIn φ := by
  delta BasicModel.IsRich; rfl

@[simp, grind =] lemma isRich_iff {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)} :
    M.IsRich F ↔ ∀ φ ∈ F, (M.truthSet φ).Nonempty := by
  simp only [isRich_def, isSatisfiableIn_iff]

end BasicModel

/-- The set `A_F` of actions over a finite set `F ⊆ L(Φ)` of formulas, built from primitive
actions `doAct φ` (`do(φ)`) for `φ ∈ F` and conditional branches `ifThenElse ψ α β`
(`if ψ then α else β`). -/
inductive Action {Φ : Type*} (F : Finset (PropFormula Φ)) : Type _ where
  /-- Primitive action `do(φ)` for `φ ∈ F`. -/
  | doAct : F → Action F
  /-- Conditional action `if ψ then α else β` for `ψ : PropFormula Φ` and `α, β : Action F`. -/
  | ifThenElse : PropFormula Φ → Action F → Action F → Action F
  deriving DecidableEq

/-- The conditional shorthand `if ψ then α`, defined as `if ψ then α else do(⊤)` whenever
`⊤ ∈ F`. -/
def Action.ifThen {F : Finset (PropFormula Φ)} (hTop : (.top : PropFormula Φ) ∈ F)
    (ψ : PropFormula Φ) (α : Action F) : Action F :=
  .ifThenElse ψ α (.doAct ⟨.top, hTop⟩)

/-- Definitional equality unfolding `Action.ifThen`. -/
lemma Action.ifThen_def {F : Finset (PropFormula Φ)} (hTop : (.top : PropFormula Φ) ∈ F)
    (ψ : PropFormula Φ) (α : Action F) :
    Action.ifThen hTop ψ α = .ifThenElse ψ α (.doAct ⟨.top, hTop⟩) := by
  delta Action.ifThen; rfl

end BasicModelsAndActions

section SelectionOrdersAndSEU

variable {Φ Ω : Type*}

/-- A selection function `c : Ω × F → Ω` for a basic model `M` over `F`, satisfying the success
condition `c(ω, φ) ∈ ⟦φ⟧_M` for all `ω ∈ Ω` and `φ ∈ F`. -/
@[ext]
structure SelectionFunction {Φ Ω : Type*} (M : BasicModel Φ Ω)
    (F : Finset (PropFormula Φ)) where
  /-- Selected `φ`-state `c(ω, φ)` from state `ω` and formula `φ ∈ F`. -/
  select : Ω → F → Ω
  /-- Success: `c(ω, φ) ∈ ⟦φ⟧_M` for all `ω : Ω` and `φ ∈ F`. -/
  success : ∀ (ω : Ω) (φ : F), select ω φ ∈ M.truthSet φ.1

/-- Centering property for a selection function: if `ω ∈ ⟦φ⟧_M`, then `c(ω, φ) = ω`. -/
def SelectionFunction.IsCentered {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
    (c : SelectionFunction M F) : Prop :=
  ∀ (ω : Ω) (φ : F), ω ∈ M.truthSet φ.1 → c.select ω φ = ω

/-- Definitional equality unfolding `SelectionFunction.IsCentered`. -/
lemma SelectionFunction.isCentered_def {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
    (c : SelectionFunction M F) :
    c.IsCentered = ∀ (ω : Ω) (φ : F), ω ∈ M.truthSet φ.1 → c.select ω φ = ω := by
  delta SelectionFunction.IsCentered; rfl

lemma SelectionFunction.isCentered_iff {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
    {c : SelectionFunction M F} :
    c.IsCentered ↔ ∀ (ω : Ω) (φ : F), ω ∈ M.truthSet φ.1 → c.select ω φ = ω := by
  rw [isCentered_def]

/-- A binary relation `r` on `α` is a (non-strict) well-order if it is a linear order in which
every nonempty subset of `α` has an `r`-least element. -/
def IsWellOrderRel {α : Type*} (r : α → α → Prop) : Prop :=
  IsLinearOrder α r ∧ ∀ T : Set α, T.Nonempty → ∃ m ∈ T, ∀ y ∈ T, r m y

/-- Definitional equality unfolding `IsWellOrderRel`. -/
lemma isWellOrderRel_def {α : Type*} (r : α → α → Prop) :
    IsWellOrderRel r =
      (IsLinearOrder α r ∧ ∀ T : Set α, T.Nonempty → ∃ m ∈ T, ∀ y ∈ T, r m y) := by
  delta IsWellOrderRel; rfl

/-- Every linear order on a finite type is a well-order (`IsWellOrderRel`). -/
theorem isWellOrderRel_of_finite {α : Type*} [Finite α] {r : α → α → Prop}
    (hr : IsLinearOrder α r) : IsWellOrderRel r := by
  rw [isWellOrderRel_def]
  refine ⟨hr, fun T hT ↦ ?_⟩
  obtain ⟨m, hm, _⟩ := existsUnique_least_of_isLinearOrder_finite hr hT
  exact ⟨m, hm.1, hm.2⟩

/-- A selection function `c` is induced by a family of well-orders `le : Ω → Ω → Ω → Prop` if
each `le ω` is a well-order and `c(ω, φ)` is the `le ω`-least element of `⟦φ⟧_M`. -/
def SelectionFunction.InducedBy {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
    (c : SelectionFunction M F) (le : Ω → Ω → Ω → Prop) : Prop :=
  (∀ ω, IsWellOrderRel (le ω)) ∧
    ∀ (ω : Ω) (φ : F) (ω' : Ω), ω' ∈ M.truthSet φ.1 → le ω (c.select ω φ) ω'

/-- Definitional equality unfolding `SelectionFunction.InducedBy`. -/
lemma SelectionFunction.inducedBy_def {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
    (c : SelectionFunction M F) (le : Ω → Ω → Ω → Prop) :
    c.InducedBy le =
      ((∀ ω, IsWellOrderRel (le ω)) ∧
        ∀ (ω : Ω) (φ : F) (ω' : Ω), ω' ∈ M.truthSet φ.1 → le ω (c.select ω φ) ω') := by
  delta SelectionFunction.InducedBy; rfl

/-- A family of orders `le : Ω → Ω → Ω → Prop` is centered if `ω` is `le ω`-minimal in `Ω` for
every `ω : Ω`. -/
def IsCenteredOrder (le : Ω → Ω → Ω → Prop) : Prop :=
  ∀ ω ω' : Ω, le ω ω ω'

/-- Definitional equality unfolding `IsCenteredOrder`. -/
lemma isCenteredOrder_def (le : Ω → Ω → Ω → Prop) :
    IsCenteredOrder le = ∀ ω ω' : Ω, le ω ω ω' := by
  delta IsCenteredOrder; rfl

/-- A family of well-orders `le : Ω → Ω → Ω → Prop` is language-based relative to `M` if each
`le ω` descends to a well-defined well-order `qle ω` on `Ω / ≡` matching `le ω` between distinct
equivalence classes, and `qle ω = qle ω'` whenever `ω ≡ ω'`. -/
def IsLanguageBased (M : BasicModel Φ Ω) (le : Ω → Ω → Ω → Prop) : Prop :=
  (∀ ω, IsWellOrderRel (le ω)) ∧
    ∃ qle : Ω → Quotient M.theoryEquivSetoid → Quotient M.theoryEquivSetoid → Prop,
      (∀ ω, IsWellOrderRel (qle ω)) ∧
      (∀ ω ω₁ ω₂, ¬ M.TheoryEquiv ω₁ ω₂ →
        (qle ω (Quotient.mk M.theoryEquivSetoid ω₁) (Quotient.mk M.theoryEquivSetoid ω₂) ↔
          le ω ω₁ ω₂)) ∧
      (∀ ω ω', M.TheoryEquiv ω ω' → qle ω = qle ω')

/-- Definitional equality unfolding `IsLanguageBased`. -/
lemma isLanguageBased_def (M : BasicModel Φ Ω) (le : Ω → Ω → Ω → Prop) :
    IsLanguageBased M le =
      ((∀ ω, IsWellOrderRel (le ω)) ∧
        ∃ qle : Ω → Quotient M.theoryEquivSetoid → Quotient M.theoryEquivSetoid → Prop,
          (∀ ω, IsWellOrderRel (qle ω)) ∧
          (∀ ω ω₁ ω₂, ¬ M.TheoryEquiv ω₁ ω₂ →
            (qle ω (Quotient.mk M.theoryEquivSetoid ω₁) (Quotient.mk M.theoryEquivSetoid ω₂) ↔
              le ω ω₁ ω₂)) ∧
          (∀ ω ω', M.TheoryEquiv ω ω' → qle ω = qle ω')) := by
  delta IsLanguageBased; rfl

/-- Action interpretation `⟦α⟧_{M, c} : Ω → Ω` in a selection model `(M, c)`. -/
noncomputable def evalAction {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
    (c : SelectionFunction M F) : Action F → Ω → Ω
  | .doAct φ, ω => c.select ω φ
  | .ifThenElse ψ α β, ω => by
    classical exact if ω ∈ M.truthSet ψ then evalAction c α ω else evalAction c β ω

/-- Definitional equality unfolding `evalAction`. -/
lemma evalAction_def {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
    (c : SelectionFunction M F) (α : Action F) (ω : Ω) :
    evalAction c α ω = match α with
      | .doAct φ => c.select ω φ
      | .ifThenElse ψ α' β' => by
        classical exact if ω ∈ M.truthSet ψ then evalAction c α' ω else evalAction c β' ω := by
  cases α <;> rfl

@[simp, grind =] lemma evalAction_doAct {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
    (c : SelectionFunction M F) (φ : F) (ω : Ω) :
    evalAction c (.doAct φ) ω = c.select ω φ := by
  rw [evalAction_def]

@[simp, grind =] lemma evalAction_ifThenElse_of_mem {M : BasicModel Φ Ω}
    {F : Finset (PropFormula Φ)} (c : SelectionFunction M F) {ψ : PropFormula Φ}
    (α β : Action F) {ω : Ω} (hω : ω ∈ M.truthSet ψ) :
    evalAction c (.ifThenElse ψ α β) ω = evalAction c α ω := by
  classical
  rw [evalAction_def]
  simp [hω]

@[simp, grind =] lemma evalAction_ifThenElse_of_not_mem {M : BasicModel Φ Ω}
    {F : Finset (PropFormula Φ)} (c : SelectionFunction M F) {ψ : PropFormula Φ}
    (α β : Action F) {ω : Ω} (hω : ω ∉ M.truthSet ψ) :
    evalAction c (.ifThenElse ψ α β) ω = evalAction c β ω := by
  classical
  rw [evalAction_def]
  simp [hω]

@[simp, grind =] lemma evalAction_ifThen_of_mem {M : BasicModel Φ Ω}
    {F : Finset (PropFormula Φ)} (c : SelectionFunction M F)
    (hTop : (.top : PropFormula Φ) ∈ F) {ψ : PropFormula Φ} (α : Action F) {ω : Ω}
    (hω : ω ∈ M.truthSet ψ) :
    evalAction c (Action.ifThen hTop ψ α) ω = evalAction c α ω := by
  rw [Action.ifThen_def, evalAction_ifThenElse_of_mem c α _ hω]

@[simp, grind =] lemma evalAction_ifThen_of_not_mem {M : BasicModel Φ Ω}
    {F : Finset (PropFormula Φ)} (c : SelectionFunction M F)
    (hTop : (.top : PropFormula Φ) ∈ F) {ψ : PropFormula Φ} (α : Action F) {ω : Ω}
    (hω : ω ∉ M.truthSet ψ) :
    evalAction c (Action.ifThen hTop ψ α) ω = c.select ω ⟨.top, hTop⟩ := by
  rw [Action.ifThen_def, evalAction_ifThenElse_of_not_mem c α _ hω, evalAction_doAct]

/-- Strict preference `α ≻ β` induced by a preference relation `R` on actions. -/
def StrictPref {F : Finset (PropFormula Φ)} (R : Action F → Action F → Prop)
    (α β : Action F) : Prop :=
  StrictPart R α β

/-- Definitional equality unfolding `StrictPref`. -/
lemma strictPref_def {F : Finset (PropFormula Φ)} (R : Action F → Action F → Prop)
    (α β : Action F) : StrictPref R α β = StrictPart R α β := by
  delta StrictPref; rfl

@[simp, grind =] lemma strictPref_iff {F : Finset (PropFormula Φ)}
    {R : Action F → Action F → Prop} {α β : Action F} :
    StrictPref R α β ↔ R α β ∧ ¬ R β α := by
  rw [strictPref_def]; rfl

/-- Indifference `α ~ β` induced by a preference relation `R` on actions. -/
def Indiff {F : Finset (PropFormula Φ)} (R : Action F → Action F → Prop)
    (α β : Action F) : Prop :=
  AntisymmRel R α β

/-- Definitional equality unfolding `Indiff`. -/
lemma indiff_def {F : Finset (PropFormula Φ)} (R : Action F → Action F → Prop)
    (α β : Action F) : Indiff R α β = AntisymmRel R α β := by
  delta Indiff; rfl

@[simp, grind =] lemma indiff_iff {F : Finset (PropFormula Φ)}
    {R : Action F → Action F → Prop} {α β : Action F} :
    Indiff R α β ↔ R α β ∧ R β α := by
  rw [indiff_def]; rfl

/-- Indifference is reflexive whenever `R` is reflexive. -/
theorem Indiff.refl {F : Finset (PropFormula Φ)} {R : Action F → Action F → Prop}
    (hrefl : ∀ α, R α α) (α : Action F) : Indiff R α α :=
  indiff_iff.mpr ⟨hrefl α, hrefl α⟩

/-- Indifference is symmetric for any binary relation `R`. -/
theorem Indiff.symm {F : Finset (PropFormula Φ)} {R : Action F → Action F → Prop}
    {α β : Action F} (h : Indiff R α β) : Indiff R β α :=
  indiff_iff.mpr ⟨(indiff_iff.mp h).2, (indiff_iff.mp h).1⟩

/-- Indifference is transitive whenever `R` is transitive. -/
theorem Indiff.trans {F : Finset (PropFormula Φ)} {R : Action F → Action F → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) {α β γ : Action F}
    (h₁ : Indiff R α β) (h₂ : Indiff R β γ) : Indiff R α γ :=
  indiff_iff.mpr ⟨htrans α β γ (indiff_iff.mp h₁).1 (indiff_iff.mp h₂).1,
    htrans γ β α (indiff_iff.mp h₂).2 (indiff_iff.mp h₁).2⟩

/-- Expected utility `∑ ω, π(ω) * u(⟦α⟧_{M,c}(ω))` of an action `α` in a finite selection
model `(M, c)` with probability distribution `π` and utility function `u`. -/
noncomputable def expectedUtility {Ω : Type*} [Fintype Ω] {M : BasicModel Φ Ω}
    {F : Finset (PropFormula Φ)} (c : SelectionFunction M F)
    (π : Ω → ℝ) (u : Ω → ℝ) (α : Action F) : ℝ :=
  ∑ ω : Ω, π ω * u (evalAction c α ω)

/-- Definitional equality unfolding `expectedUtility`. -/
lemma expectedUtility_def {Ω : Type*} [Fintype Ω] {M : BasicModel Φ Ω}
    {F : Finset (PropFormula Φ)} (c : SelectionFunction M F)
    (π : Ω → ℝ) (u : Ω → ℝ) (α : Action F) :
    expectedUtility c π u α = ∑ ω : Ω, π ω * u (evalAction c α ω) := by
  delta expectedUtility; rfl

/-- A finite selection model `(M, c)` with probability distribution `π` (`IsProbDist π`) and utility
function `u : Ω → ℝ` forms a language-based SEU representation of `R` on `A_F`. -/
def IsLanguageBasedSEURep {Ω : Type*} [Fintype Ω] {F : Finset (PropFormula Φ)}
    (R : Action F → Action F → Prop) (M : BasicModel Φ Ω) (c : SelectionFunction M F)
    (π : Ω → ℝ) (u : Ω → ℝ) : Prop :=
  IsProbDist π ∧
    ∀ α β : Action F, R α β ↔ expectedUtility c π u α ≥ expectedUtility c π u β

/-- Definitional equality unfolding `IsLanguageBasedSEURep`. -/
lemma isLanguageBasedSEURep_def {Ω : Type*} [Fintype Ω] {F : Finset (PropFormula Φ)}
    (R : Action F → Action F → Prop) (M : BasicModel Φ Ω) (c : SelectionFunction M F)
    (π : Ω → ℝ) (u : Ω → ℝ) :
    IsLanguageBasedSEURep R M c π u =
      (IsProbDist π ∧
        ∀ α β : Action F, R α β ↔ expectedUtility c π u α ≥ expectedUtility c π u β) := by
  delta IsLanguageBasedSEURep; rfl

/-- Existence of a language-based SEU representation for a binary relation `R` on `A_F`. -/
def HasLanguageBasedSEURep {Φ : Type u} {F : Finset (PropFormula Φ)}
    (R : Action F → Action F → Prop) : Prop :=
  ∃ (Ω : Type u) (_ : Fintype Ω) (M : BasicModel Φ Ω) (c : SelectionFunction M F)
    (π : Ω → ℝ) (u : Ω → ℝ), IsLanguageBasedSEURep R M c π u

/-- Definitional equality unfolding `HasLanguageBasedSEURep`. -/
lemma hasLanguageBasedSEURep_def {Φ : Type u} {F : Finset (PropFormula Φ)}
    (R : Action F → Action F → Prop) :
    HasLanguageBasedSEURep R =
      ∃ (Ω : Type u) (_ : Fintype Ω) (M : BasicModel Φ Ω) (c : SelectionFunction M F)
        (π : Ω → ℝ) (u : Ω → ℝ), IsLanguageBasedSEURep R M c π u := by
  delta HasLanguageBasedSEURep; rfl

end SelectionOrdersAndSEU

section DecisionAxioms

variable {Φ : Type*}

/-- Canonical function `f_α : 2^Φ → F` associated to an action `α ∈ A_F`, mapping each atom
`atomFormula X` to the primitive formula selected along `X`. -/
noncomputable def actionProfile [Fintype Φ] {F : Finset (PropFormula Φ)} :
    Action F → Finset Φ → F
  | .doAct φ, _ => φ
  | .ifThenElse ψ α β, X => by
    classical
    exact if Entails (atomFormula X) ψ then actionProfile α X else actionProfile β X

/-- Definitional equality unfolding `actionProfile`. -/
lemma actionProfile_def [Fintype Φ] {F : Finset (PropFormula Φ)} (α : Action F)
    (X : Finset Φ) :
    actionProfile α X = match α with
      | .doAct φ => φ
      | .ifThenElse ψ α' β' => by
        classical
        exact if Entails (atomFormula X) ψ then actionProfile α' X else actionProfile β' X := by
  cases α <;> rfl

/-- The finite cancellation axiom `(Canc)` for a binary relation `R` on `Action F`. -/
def SatisfiesCanc [Fintype Φ] {F : Finset (PropFormula Φ)}
    (R : Action F → Action F → Prop) : Prop :=
  SatisfiesCancellationAlong (actionProfile (F := F)) R

/-- Definitional equality unfolding `SatisfiesCanc`. -/
lemma satisfiesCanc_def [Fintype Φ] {F : Finset (PropFormula Φ)}
    (R : Action F → Action F → Prop) :
    SatisfiesCanc R = SatisfiesCancellationAlong (actionProfile (F := F)) R := by
  delta SatisfiesCanc; rfl

/-- Conditional preference `α ⪰_φ β`, defined as `(if φ then α) ⪰ (if φ then β)`. -/
def CondPref {F : Finset (PropFormula Φ)} (hTop : (.top : PropFormula Φ) ∈ F)
    (R : Action F → Action F → Prop) (φ : PropFormula Φ) (α β : Action F) : Prop :=
  R (Action.ifThen hTop φ α) (Action.ifThen hTop φ β)

/-- Definitional equality unfolding `CondPref`. -/
lemma condPref_def {F : Finset (PropFormula Φ)} (hTop : (.top : PropFormula Φ) ∈ F)
    (R : Action F → Action F → Prop) (φ : PropFormula Φ) (α β : Action F) :
    CondPref hTop R φ α β = R (Action.ifThen hTop φ α) (Action.ifThen hTop φ β) := by
  delta CondPref; rfl

@[simp, grind =] lemma condPref_iff {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {R : Action F → Action F → Prop}
    {φ : PropFormula Φ} {α β : Action F} :
    CondPref hTop R φ α β ↔ R (Action.ifThen hTop φ α) (Action.ifThen hTop φ β) := by
  rw [condPref_def]

/-- Strict conditional preference `α ≻_φ β`. -/
def CondStrictPref {F : Finset (PropFormula Φ)} (hTop : (.top : PropFormula Φ) ∈ F)
    (R : Action F → Action F → Prop) (φ : PropFormula Φ) (α β : Action F) : Prop :=
  StrictPref R (Action.ifThen hTop φ α) (Action.ifThen hTop φ β)

/-- Definitional equality unfolding `CondStrictPref`. -/
lemma condStrictPref_def {F : Finset (PropFormula Φ)} (hTop : (.top : PropFormula Φ) ∈ F)
    (R : Action F → Action F → Prop) (φ : PropFormula Φ) (α β : Action F) :
    CondStrictPref hTop R φ α β =
      StrictPref R (Action.ifThen hTop φ α) (Action.ifThen hTop φ β) := by
  delta CondStrictPref; rfl

@[simp, grind =] lemma condStrictPref_iff {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {R : Action F → Action F → Prop}
    {φ : PropFormula Φ} {α β : Action F} :
    CondStrictPref hTop R φ α β ↔
      StrictPref R (Action.ifThen hTop φ α) (Action.ifThen hTop φ β) := by
  rw [condStrictPref_def]

/-- Conditional indifference `α ~_φ β`. -/
def CondIndiff {F : Finset (PropFormula Φ)} (hTop : (.top : PropFormula Φ) ∈ F)
    (R : Action F → Action F → Prop) (φ : PropFormula Φ) (α β : Action F) : Prop :=
  Indiff R (Action.ifThen hTop φ α) (Action.ifThen hTop φ β)

/-- Definitional equality unfolding `CondIndiff`. -/
lemma condIndiff_def {F : Finset (PropFormula Φ)} (hTop : (.top : PropFormula Φ) ∈ F)
    (R : Action F → Action F → Prop) (φ : PropFormula Φ) (α β : Action F) :
    CondIndiff hTop R φ α β = Indiff R (Action.ifThen hTop φ α) (Action.ifThen hTop φ β) := by
  delta CondIndiff; rfl

@[simp, grind =] lemma condIndiff_iff {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {R : Action F → Action F → Prop}
    {φ : PropFormula Φ} {α β : Action F} :
    CondIndiff hTop R φ α β ↔ Indiff R (Action.ifThen hTop φ α) (Action.ifThen hTop φ β) := by
  rw [condIndiff_def]

/-- The centering axiom `(Cent)`: whenever `ψ` entails `φ ∈ F`,
`(if ψ then do(φ)) ~ do(⊤)`. -/
def SatisfiesCent {F : Finset (PropFormula Φ)} (hTop : (.top : PropFormula Φ) ∈ F)
    (R : Action F → Action F → Prop) : Prop :=
  ∀ (ψ : PropFormula Φ) (φ : F), Entails ψ φ.1 →
    Indiff R (Action.ifThen hTop ψ (.doAct φ)) (.doAct ⟨.top, hTop⟩)

/-- Definitional equality unfolding `SatisfiesCent`. -/
lemma satisfiesCent_def {F : Finset (PropFormula Φ)} (hTop : (.top : PropFormula Φ) ∈ F)
    (R : Action F → Action F → Prop) :
    SatisfiesCent hTop R =
      ∀ (ψ : PropFormula Φ) (φ : F), Entails ψ φ.1 →
        Indiff R (Action.ifThen hTop ψ (.doAct φ)) (.doAct ⟨.top, hTop⟩) := by
  delta SatisfiesCent; rfl

@[simp, grind =] lemma satisfiesCent_iff {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {R : Action F → Action F → Prop} :
    SatisfiesCent hTop R ↔
      ∀ (ψ : PropFormula Φ) (φ : F), Entails ψ φ.1 →
        Indiff R (Action.ifThen hTop ψ (.doAct φ)) (.doAct ⟨.top, hTop⟩) := by
  rw [satisfiesCent_def]

/-- The sufficiently specific conditions axiom `(SSC)`: if `φ ∈ F` is semantically equivalent to
a nonempty disjunction `φ₀ ∨ ... ∨ φ_n` (`n + 1` disjuncts) in `F`, then for every atom `X` there
exists `i : Fin (n + 1)` such that for all `ψ ∈ F` with `φ_i ⊨ ψ` and `ψ ⊨ φ`,
`do(ψ) ~_X do(φ_i)`. -/
def SatisfiesSSC [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hTop : (.top : PropFormula Φ) ∈ F) (R : Action F → Action F → Prop) : Prop :=
  ∀ (φ : F) (n : ℕ) (φs : Fin (n + 1) → F),
    SemEquiv φ.1 (disjList (List.ofFn fun i ↦ (φs i).1)) →
    ∀ X : Finset Φ, ∃ i : Fin (n + 1), ∀ ψ : F, Entails (φs i).1 ψ.1 → Entails ψ.1 φ.1 →
      CondIndiff hTop R (atomFormula X) (.doAct ψ) (.doAct (φs i))

/-- Definitional equality unfolding `SatisfiesSSC`. -/
lemma satisfiesSSC_def [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hTop : (.top : PropFormula Φ) ∈ F) (R : Action F → Action F → Prop) :
    SatisfiesSSC hTop R =
      ∀ (φ : F) (n : ℕ) (φs : Fin (n + 1) → F),
        SemEquiv φ.1 (disjList (List.ofFn fun i ↦ (φs i).1)) →
        ∀ X : Finset Φ, ∃ i : Fin (n + 1), ∀ ψ : F, Entails (φs i).1 ψ.1 → Entails ψ.1 φ.1 →
          CondIndiff hTop R (atomFormula X) (.doAct ψ) (.doAct (φs i)) := by
  delta SatisfiesSSC; rfl

@[simp, grind =] lemma satisfiesSSC_iff [Fintype Φ] {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {R : Action F → Action F → Prop} :
    SatisfiesSSC hTop R ↔
      ∀ (φ : F) (n : ℕ) (φs : Fin (n + 1) → F),
        SemEquiv φ.1 (disjList (List.ofFn fun i ↦ (φs i).1)) →
        ∀ X : Finset Φ, ∃ i : Fin (n + 1), ∀ ψ : F, Entails (φs i).1 ψ.1 → Entails ψ.1 φ.1 →
          CondIndiff hTop R (atomFormula X) (.doAct ψ) (.doAct (φs i)) := by
  rw [satisfiesSSC_def]

/-- The closeness preorder `φ_X ⊑_W φ_Y` on atoms, defined by `do(φ_X ∨ φ_Y) ~_W do(φ_X)`. -/
def atomPreorder [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hTop : (.top : PropFormula Φ) ∈ F) (hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F)
    (hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F)
    (R : Action F → Action F → Prop) (W X Y : Finset Φ) : Prop :=
  CondIndiff hTop R (atomFormula W) (.doAct ⟨.or (atomFormula X) (atomFormula Y), hDisj X Y⟩)
    (.doAct ⟨atomFormula X, hAtoms X⟩)

/-- Definitional equality unfolding `atomPreorder`. -/
lemma atomPreorder_def [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hTop : (.top : PropFormula Φ) ∈ F) (hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F)
    (hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F)
    (R : Action F → Action F → Prop) (W X Y : Finset Φ) :
    atomPreorder hTop hAtoms hDisj R W X Y =
      CondIndiff hTop R (atomFormula W) (.doAct ⟨.or (atomFormula X) (atomFormula Y), hDisj X Y⟩)
        (.doAct ⟨atomFormula X, hAtoms X⟩) := by
  delta atomPreorder; rfl

@[simp, grind =] lemma atomPreorder_iff [Fintype Φ] {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F}
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} {W X Y : Finset Φ} :
    atomPreorder hTop hAtoms hDisj R W X Y ↔
      CondIndiff hTop R (atomFormula W) (.doAct ⟨.or (atomFormula X) (atomFormula Y), hDisj X Y⟩)
        (.doAct ⟨atomFormula X, hAtoms X⟩) := by
  rw [atomPreorder_def]

/-- The transitivity axiom `(Trans)`: for every `W : Finset Φ`, `atomPreorder ... R W` is
transitive on atoms. -/
def SatisfiesTrans [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hTop : (.top : PropFormula Φ) ∈ F) (hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F)
    (hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F)
    (R : Action F → Action F → Prop) : Prop :=
  ∀ W X Y Z : Finset Φ,
    atomPreorder hTop hAtoms hDisj R W X Y →
    atomPreorder hTop hAtoms hDisj R W Y Z →
    atomPreorder hTop hAtoms hDisj R W X Z

/-- Definitional equality unfolding `SatisfiesTrans`. -/
lemma satisfiesTrans_def [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hTop : (.top : PropFormula Φ) ∈ F) (hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F)
    (hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F)
    (R : Action F → Action F → Prop) :
    SatisfiesTrans hTop hAtoms hDisj R =
      ∀ W X Y Z : Finset Φ,
        atomPreorder hTop hAtoms hDisj R W X Y →
        atomPreorder hTop hAtoms hDisj R W Y Z →
        atomPreorder hTop hAtoms hDisj R W X Z := by
  delta SatisfiesTrans; rfl

@[simp, grind =] lemma satisfiesTrans_iff [Fintype Φ] {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F}
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} :
    SatisfiesTrans hTop hAtoms hDisj R ↔
      ∀ W X Y Z : Finset Φ,
        atomPreorder hTop hAtoms hDisj R W X Y →
        atomPreorder hTop hAtoms hDisj R W Y Z →
        atomPreorder hTop hAtoms hDisj R W X Z := by
  rw [satisfiesTrans_def]

end DecisionAxioms

end Papers.arxiv_2106_11494

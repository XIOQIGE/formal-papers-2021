module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Maggesi, Cosimo Perini Brogi, "A formal proof of modal completeness for provability logic",
arXiv:2102.05945, https://arxiv.org/abs/2102.05945. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Logic.Modal.Defs
public import PaperLib.Logic.Modal.Correspondence
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFoundedSet

/-!
# Syntax, Relational Semantics, and Provability Frames for Gödel–Löb Logic

This module formalizes Section 1 (`synsem`: *Basics of Modal Logic*) of Marco Maggesi and
Cosimo Perini Brogi, *A formal proof of modal completeness for provability logic*
(`arXiv:2102.05945`, `glpaper.tex`).

## Main declarations

- `Papers.arxiv_2102_05945.Form`: deep-embedded syntax of propositional modal formulas with
  falsity (`bot`), truth (`top`), string-indexed propositional atoms (`atom`), negation (`not`),
  conjunction (`and`), disjunction (`or`), implication (`imp`), biconditional (`iff`), and
  necessity (`box`).
- `Papers.arxiv_2102_05945.Form.toModalFormula`: canonical translation into `PaperLib`'s
  `ModalFormula String`, with semantic adequacy
  (`Papers.arxiv_2102_05945.holds_iff_satisfies_toModalFormula`).
- `Papers.arxiv_2102_05945.holds`, `Papers.arxiv_2102_05945.holdsIn`,
  `Papers.arxiv_2102_05945.Valid`: Kripke forcing on a frame `(W, R)`, frame validity, and
  validity over a class of frames.
- `Papers.arxiv_2102_05945.IsTransNT`: transitive Noetherian (conversely well-founded) frames on
  a nonempty domain `W`.
- `Papers.arxiv_2102_05945.IsITF`: finite, irreflexive, transitive frames on a nonempty
  domain `W`.
- `Papers.arxiv_2102_05945.lob_imp_transNT`, `Papers.arxiv_2102_05945.transNT_imp_lob`,
  `Papers.arxiv_2102_05945.transNT_eq_lob`: correspondence between transitive conversely
  well-founded frames and the Gödel–Löb axiom schema $\Box(\Box p \to p) \to \Box p$.
- `Papers.arxiv_2102_05945.itf_nt`: every finite irreflexive transitive frame is transitive and
  conversely well-founded.

## Source correspondence

From `glpaper.tex` (Section 1, ``):
- ``: `Papers.arxiv_2102_05945.Form` (`form`),
  `Papers.arxiv_2102_05945.holds` (`holds`), `Papers.arxiv_2102_05945.holdsIn` (`holds_in`),
  `Papers.arxiv_2102_05945.Valid` (`valid`, `L |= p`).
- ``: `Papers.arxiv_2102_05945.IsTransNT` (`TRANSNT`),
  `Papers.arxiv_2102_05945.lob_imp_transNT` (`LOB_IMP_TRANSNT`),
  `Papers.arxiv_2102_05945.transNT_imp_lob` (`TRANSNT_IMP_LOB`),
  `Papers.arxiv_2102_05945.transNT_eq_lob` (`TRANSNT_EQ_LOB`),
  `Papers.arxiv_2102_05945.IsITF` (`ITF`), `Papers.arxiv_2102_05945.itf_nt` (`ITF_NT`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05945

/-! ### Propositional modal syntax -/

/-- Propositional modal formulas with full classical connectives ($\bot, \top, \neg, \land, \lor,
\to, \leftrightarrow$), unary necessity ($\Box$), and string-indexed propositional atoms. -/
inductive Form : Type
  /-- Falsity $\bot$. -/
  | bot : Form
  /-- Truth $\top$. -/
  | top : Form
  /-- Propositional atom indexed by a string. -/
  | atom (s : String) : Form
  /-- Negation $\neg p$. -/
  | not (p : Form) : Form
  /-- Conjunction $p \land q$. -/
  | and (p q : Form) : Form
  /-- Disjunction $p \lor q$. -/
  | or (p q : Form) : Form
  /-- Implication $p \to q$. -/
  | imp (p q : Form) : Form
  /-- Biconditional $p \leftrightarrow q$. -/
  | iff (p q : Form) : Form
  /-- Modal necessity $\Box p$. -/
  | box (p : Form) : Form
  deriving DecidableEq, Repr

namespace Form

/-- Default formula $\bot$. -/
instance instInhabited : Inhabited Form := ⟨.bot⟩

/-- The type of modal formulas is nontrivial ($\top \ne \bot$). -/
instance instNontrivial : Nontrivial Form := ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

/-- Structural size of a formula, used as a termination measure in inductions. -/
@[simp, grind =]
def size : Form → ℕ
  | .bot => 1
  | .top => 1
  | .atom _ => 1
  | .not p => p.size + 1
  | .and p q => p.size + q.size + 1
  | .or p q => p.size + q.size + 1
  | .imp p q => p.size + q.size + 1
  | .iff p q => p.size + q.size + 1
  | .box p => p.size + 1

/-- Definitional expansion of `Papers.arxiv_2102_05945.Form.size`. -/
lemma size_def (p : Form) :
    p.size = match p with
      | .bot => 1 | .top => 1 | .atom _ => 1
      | .not q => q.size + 1
      | .and q r => q.size + r.size + 1
      | .or q r => q.size + r.size + 1
      | .imp q r => q.size + r.size + 1
      | .iff q r => q.size + r.size + 1
      | .box q => q.size + 1 := by
  cases p <;> rfl

/-- Canonical translation from `Papers.arxiv_2102_05945.Form` into `ModalFormula String`. -/
@[simp, grind =]
def toModalFormula : Form → ModalFormula String
  | .bot => .bot
  | .top => .top
  | .atom s => .var s
  | .not p => p.toModalFormula.neg
  | .and p q => p.toModalFormula.and q.toModalFormula
  | .or p q => p.toModalFormula.or q.toModalFormula
  | .imp p q => p.toModalFormula.imp q.toModalFormula
  | .iff p q => (p.toModalFormula.imp q.toModalFormula).and (q.toModalFormula.imp p.toModalFormula)
  | .box p => p.toModalFormula.box

/-- Definitional expansion of `Papers.arxiv_2102_05945.Form.toModalFormula`. -/
lemma toModalFormula_def (p : Form) :
    p.toModalFormula = match p with
      | .bot => .bot | .top => .top | .atom s => .var s
      | .not q => q.toModalFormula.neg
      | .and q r => q.toModalFormula.and r.toModalFormula
      | .or q r => q.toModalFormula.or r.toModalFormula
      | .imp q r => q.toModalFormula.imp r.toModalFormula
      | .iff q r =>
          (q.toModalFormula.imp r.toModalFormula).and (r.toModalFormula.imp q.toModalFormula)
      | .box q => q.toModalFormula.box := by
  cases p <;> rfl

end Form

/-! ### Relational Kripke semantics and validity -/

section Semantics

universe w

/-- Kripke forcing relation `holds (W, R) V p w` on a frame `(W, R)` with world domain
`W : Set α`, accessibility relation `R : α → α → Prop`, and valuation `V : String → α → Prop`. -/
def holds {α : Type w} (WR : Set α × (α → α → Prop)) (V : String → α → Prop) :
    Form → α → Prop
  | .bot, _ => False
  | .top, _ => True
  | .atom s, x => V s x
  | .not p, x => ¬ holds WR V p x
  | .and p q, x => holds WR V p x ∧ holds WR V q x
  | .or p q, x => holds WR V p x ∨ holds WR V q x
  | .imp p q, x => holds WR V p x → holds WR V q x
  | .iff p q, x => holds WR V p x ↔ holds WR V q x
  | .box p, x => ∀ u : α, u ∈ WR.1 ∧ WR.2 x u → holds WR V p u

/-- Definitional expansion of `Papers.arxiv_2102_05945.holds`. -/
lemma holds_def {α : Type w} (WR : Set α × (α → α → Prop)) (V : String → α → Prop)
    (p : Form) (x : α) :
    holds WR V p x = match p with
      | .bot => False
      | .top => True
      | .atom s => V s x
      | .not q => ¬ holds WR V q x
      | .and q r => holds WR V q x ∧ holds WR V r x
      | .or q r => holds WR V q x ∨ holds WR V r x
      | .imp q r => holds WR V q x → holds WR V r x
      | .iff q r => holds WR V q x ↔ holds WR V r x
      | .box q => ∀ u : α, u ∈ WR.1 ∧ WR.2 x u → holds WR V q u := by
  cases p <;> rfl

/-- Forcing clause for falsum $\bot$. -/
@[simp, grind =]
theorem holds_bot {α : Type w} (WR : Set α × (α → α → Prop)) (V : String → α → Prop) (x : α) :
    holds WR V .bot x ↔ False := Iff.rfl

/-- Forcing clause for truth $\top$. -/
@[simp, grind =]
theorem holds_top {α : Type w} (WR : Set α × (α → α → Prop)) (V : String → α → Prop) (x : α) :
    holds WR V .top x ↔ True := Iff.rfl

/-- Forcing clause for propositional atoms. -/
@[simp, grind =]
theorem holds_atom {α : Type w} (WR : Set α × (α → α → Prop)) (V : String → α → Prop)
    (s : String) (x : α) :
    holds WR V (.atom s) x ↔ V s x := Iff.rfl

/-- Forcing clause for negation $\neg p$. -/
@[simp, grind =]
theorem holds_not {α : Type w} (WR : Set α × (α → α → Prop)) (V : String → α → Prop)
    (p : Form) (x : α) :
    holds WR V (.not p) x ↔ ¬ holds WR V p x := Iff.rfl

/-- Forcing clause for conjunction $p \land q$. -/
@[simp, grind =]
theorem holds_and {α : Type w} (WR : Set α × (α → α → Prop)) (V : String → α → Prop)
    (p q : Form) (x : α) :
    holds WR V (.and p q) x ↔ holds WR V p x ∧ holds WR V q x := Iff.rfl

/-- Forcing clause for disjunction $p \lor q$. -/
@[simp, grind =]
theorem holds_or {α : Type w} (WR : Set α × (α → α → Prop)) (V : String → α → Prop)
    (p q : Form) (x : α) :
    holds WR V (.or p q) x ↔ holds WR V p x ∨ holds WR V q x := Iff.rfl

/-- Forcing clause for implication $p \to q$. -/
@[simp, grind =]
theorem holds_imp {α : Type w} (WR : Set α × (α → α → Prop)) (V : String → α → Prop)
    (p q : Form) (x : α) :
    holds WR V (.imp p q) x ↔ (holds WR V p x → holds WR V q x) := Iff.rfl

/-- Forcing clause for biconditional $p \leftrightarrow q$. -/
@[simp, grind =]
theorem holds_iff {α : Type w} (WR : Set α × (α → α → Prop)) (V : String → α → Prop)
    (p q : Form) (x : α) :
    holds WR V (.iff p q) x ↔ (holds WR V p x ↔ holds WR V q x) := Iff.rfl

/-- Forcing clause for necessity $\Box p$. -/
@[simp, grind =]
theorem holds_box {α : Type w} (WR : Set α × (α → α → Prop)) (V : String → α → Prop)
    (p : Form) (x : α) :
    holds WR V (.box p) x ↔ ∀ u : α, u ∈ WR.1 → WR.2 x u → holds WR V p u := by
  exact ⟨fun h u hu1 hu2 ↦ h u ⟨hu1, hu2⟩, fun h u ⟨hu1, hu2⟩ ↦ h u hu1 hu2⟩

/-- The `SetRel` accessibility relation on the subtype `W` induced by `(W, R)`. -/
def frameRel {α : Type w} (W : Set α) (R : α → α → Prop) : SetRel W W :=
  {p : W × W | R p.1.1 p.2.1}

/-- Definitional expansion of `Papers.arxiv_2102_05945.frameRel`. -/
lemma frameRel_def {α : Type w} (W : Set α) (R : α → α → Prop) :
    frameRel W R = {p : W × W | R p.1.1 p.2.1} := rfl

/-- Membership in `Papers.arxiv_2102_05945.frameRel`. -/
@[simp, grind =]
theorem mem_frameRel_iff {α : Type w} {W : Set α} {R : α → α → Prop} {x y : W} :
    (x, y) ∈ frameRel W R ↔ R x.1 y.1 := Iff.rfl

/-- Semantic adequacy linking `Papers.arxiv_2102_05945.holds` on `(W, R)` to
`ModalFormula.Satisfies` on the induced `SetRel` over the subtype `W`. -/
theorem holds_iff_satisfies_toModalFormula {α : Type w} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p : Form) (x : W) :
    holds (W, R) V p x.1 ↔
      p.toModalFormula.Satisfies (frameRel W R) (fun s ↦ {u : W | V s u.1}) x := by
  induction p generalizing x with
  | bot => simp
  | top => simp
  | atom s => simp
  | not q ih => simp [ih]
  | and q r ihq ihr => simp [ihq, ihr]
  | or q r ihq ihr => simp [ihq, ihr]
  | imp q r ihq ihr => simp [ihq, ihr]
  | iff q r ihq ihr => simp [ihq, ihr, iff_iff_implies_and_implies]
  | box q ih =>
    simp only [holds_box, Form.toModalFormula, ModalFormula.satisfies_box, mem_frameRel_iff]
    constructor
    · intro h u hxu
      exact (ih u).mp (h u.1 u.2 hxu)
    · intro h u huW hxu
      exact (ih ⟨u, huW⟩).mpr (h ⟨u, huW⟩ hxu)

/-- Frame validity `holdsIn (W, R) p`: `p` holds at every world `x ∈ W` under every valuation `V`.
-/
def holdsIn {α : Type w} (WR : Set α × (α → α → Prop)) (p : Form) : Prop :=
  ∀ (V : String → α → Prop) (x : α), x ∈ WR.1 → holds WR V p x

/-- Definitional expansion of `Papers.arxiv_2102_05945.holdsIn`. -/
lemma holdsIn_def {α : Type w} (WR : Set α × (α → α → Prop)) (p : Form) :
    holdsIn WR p = ∀ (V : String → α → Prop) (x : α), x ∈ WR.1 → holds WR V p x := rfl

/-- Unfolding characterization of `Papers.arxiv_2102_05945.holdsIn`. -/
@[simp, grind =]
theorem holdsIn_iff {α : Type w} {W : Set α} {R : α → α → Prop} {p : Form} :
    holdsIn (W, R) p ↔ ∀ (V : String → α → Prop) (x : α), x ∈ W → holds (W, R) V p x := Iff.rfl

/-- Frame validity on `(W, R)` agrees with `ModalFormula.ValidOnFrame` on the subtype `W`. -/
theorem holdsIn_iff_validOnFrame_toModalFormula {α : Type w} (W : Set α) (R : α → α → Prop)
    (p : Form) :
    holdsIn (W, R) p ↔ p.toModalFormula.ValidOnFrame (frameRel W R) := by
  classical
  constructor
  · intro h V x
    let V' : String → α → Prop := fun s a ↦ ∃ ha : a ∈ W, (⟨a, ha⟩ : W) ∈ V s
    have hV' : ∀ s (u : W), V' s u.1 ↔ u ∈ V s := fun s u ↦ by
      simp [V', u.2]
    have hEq : (fun s ↦ {u : W | V' s u.1}) = V := by
      funext s; ext u; exact hV' s u
    rw [← hEq, ← holds_iff_satisfies_toModalFormula]
    exact h V' x.1 x.2
  · intro h V x hx
    exact (holds_iff_satisfies_toModalFormula W R V p ⟨x, hx⟩).mpr
      (h (fun s ↦ {u : W | V s u.1}) ⟨x, hx⟩)

/-- Validity of `p` with respect to a class of frames `L`: `p` is valid in every frame in `L`. -/
def Valid {α : Type w} (L : Set α × (α → α → Prop) → Prop) (p : Form) : Prop :=
  ∀ f : Set α × (α → α → Prop), L f → holdsIn f p

/-- Definitional expansion of `Papers.arxiv_2102_05945.Valid`. -/
lemma valid_def {α : Type w} (L : Set α × (α → α → Prop) → Prop) (p : Form) :
    Valid L p = ∀ f : Set α × (α → α → Prop), L f → holdsIn f p := rfl

/-- Unfolding characterization of `Papers.arxiv_2102_05945.Valid`. -/
@[simp, grind =]
theorem valid_iff {α : Type w} {L : Set α × (α → α → Prop) → Prop} {p : Form} :
    Valid L p ↔ ∀ f : Set α × (α → α → Prop), L f → holdsIn f p := Iff.rfl

/-! ### Transitive Noetherian frames and finite irreflexive transitive frames -/

/-- A frame `(W, R)` is transitive and Noetherian (`TRANSNT`) if `W` is nonempty, `R` is supported
on `W`, `R` is transitive on `W`, and the converse relation `fun x y ↦ R y x` is well-founded. -/
def IsTransNT {α : Type w} (WR : Set α × (α → α → Prop)) : Prop :=
  WR.1 ≠ ∅ ∧
    (∀ x y : α, WR.2 x y → x ∈ WR.1 ∧ y ∈ WR.1) ∧
    (∀ x y z : α, x ∈ WR.1 ∧ y ∈ WR.1 ∧ z ∈ WR.1 ∧ WR.2 x y ∧ WR.2 y z → WR.2 x z) ∧
    WellFounded (fun x y : α ↦ WR.2 y x)

/-- Definitional expansion of `Papers.arxiv_2102_05945.IsTransNT`. -/
lemma isTransNT_def {α : Type w} (WR : Set α × (α → α → Prop)) :
    IsTransNT WR =
      (WR.1 ≠ ∅ ∧
        (∀ x y : α, WR.2 x y → x ∈ WR.1 ∧ y ∈ WR.1) ∧
        (∀ x y z : α, x ∈ WR.1 ∧ y ∈ WR.1 ∧ z ∈ WR.1 ∧ WR.2 x y ∧ WR.2 y z → WR.2 x z) ∧
        WellFounded (fun x y : α ↦ WR.2 y x)) := rfl

/-- Unfolding characterization of `Papers.arxiv_2102_05945.IsTransNT`. -/
@[simp, grind =]
theorem isTransNT_iff {α : Type w} {W : Set α} {R : α → α → Prop} :
    IsTransNT (W, R) ↔
      W ≠ ∅ ∧
        (∀ x y : α, R x y → x ∈ W ∧ y ∈ W) ∧
        (∀ x y z : α, x ∈ W ∧ y ∈ W ∧ z ∈ W ∧ R x y ∧ R y z → R x z) ∧
        WellFounded (fun x y : α ↦ R y x) := Iff.rfl

/-- Characterization of converse well-foundedness via maximal elements in nonempty subsets. -/
private lemma wellFounded_converse_iff {α : Type w} (R : α → α → Prop) :
    WellFounded (fun x y : α ↦ R y x) ↔
      ∀ S : Set α, S.Nonempty → ∃ m ∈ S, ∀ z ∈ S, ¬ R m z := by
  constructor
  · intro hwf S hS
    exact hwf.has_min S hS
  · intro hmax
    refine ⟨fun x ↦ ?_⟩
    by_contra hx
    obtain ⟨m, hm, hmmax⟩ := hmax {a : α | ¬ Acc (fun u v ↦ R v u) a} ⟨x, hx⟩
    exact hm (Acc.intro m fun y hmy ↦ by_contra fun hy ↦ hmmax y hy hmy)

/-- If `R` is supported on `W` and `(W, R)` validates every instance of the Gödel–Löb axiom
schema $\Box(\Box p \to p) \to \Box p$, then `R` is transitive on `W` and conversely
well-founded (`LOB_IMP_TRANSNT`). -/
theorem lob_imp_transNT {α : Type w} (W : Set α) (R : α → α → Prop)
    (hSupp : ∀ x y : α, R x y → x ∈ W ∧ y ∈ W)
    (hLob : ∀ p : Form, holdsIn (W, R) (.imp (.box (.imp (.box p) p)) (.box p))) :
    (∀ x y z : α, x ∈ W ∧ y ∈ W ∧ z ∈ W ∧ R x y ∧ R y z → R x z) ∧
      WellFounded (fun x y : α ↦ R y x) := by
  refine ⟨fun x y z ⟨hxW, hyW, hzW, hxy, hyz⟩ ↦ ?_, ?_⟩
  · let V : String → α → Prop := fun _ u ↦ R x u ∧ ∀ v : α, v ∈ W → R u v → R x v
    have hxPrem : holds (W, R) V (.box (.imp (.box (.atom "")) (.atom ""))) x := by
      intro u ⟨_, hxu⟩ huBox
      refine ⟨hxu, fun v hvW huv ↦ ?_⟩
      exact (huBox v ⟨hvW, huv⟩).1
    have hxBox : holds (W, R) V (.box (.atom "")) x :=
      hLob (.atom "") V x hxW hxPrem
    exact (hxBox y ⟨hyW, hxy⟩).2 z hzW hyz
  · rw [wellFounded_converse_iff]
    intro S hS
    by_contra hNoMax
    push Not at hNoMax
    obtain ⟨w₀, hw₀S⟩ := hS
    obtain ⟨z₀, hz₀S, hw₀z₀⟩ := hNoMax w₀ hw₀S
    have hw₀W : w₀ ∈ W := (hSupp w₀ z₀ hw₀z₀).1
    have hz₀W : z₀ ∈ W := (hSupp w₀ z₀ hw₀z₀).2
    let V : String → α → Prop := fun _ u ↦ u ∉ S
    have hw₀Prem : holds (W, R) V (.box (.imp (.box (.atom "")) (.atom ""))) w₀ := by
      intro u ⟨_, _⟩ huBox huS
      obtain ⟨v, hvS, huv⟩ := hNoMax u huS
      have hvW : v ∈ W := (hSupp u v huv).2
      exact huBox v ⟨hvW, huv⟩ hvS
    have hw₀Box : holds (W, R) V (.box (.atom "")) w₀ :=
      hLob (.atom "") V w₀ hw₀W hw₀Prem
    exact hw₀Box z₀ ⟨hz₀W, hw₀z₀⟩ hz₀S

/-- If `R` is transitive on `W` and conversely well-founded, then `(W, R)` validates every
instance of the Gödel–Löb axiom schema (`TRANSNT_IMP_LOB`, generalized without requiring the
redundant support hypothesis on `R`). -/
theorem transNT_imp_lob {α : Type w} (W : Set α) (R : α → α → Prop)
    (hTrans : ∀ x y z : α, x ∈ W ∧ y ∈ W ∧ z ∈ W ∧ R x y ∧ R y z → R x z)
    (hWf : WellFounded (fun x y : α ↦ R y x)) :
    ∀ p : Form, holdsIn (W, R) (.imp (.box (.imp (.box p) p)) (.box p)) := by
  intro p V x hxW hxPrem
  rw [wellFounded_converse_iff] at hWf
  by_contra hNotBox
  simp only [holds_box] at hNotBox
  push Not at hNotBox
  obtain ⟨u₀, hu₀W, hxu₀, hu₀NotP⟩ := hNotBox
  let S : Set α := {u : α | u ∈ W ∧ R x u ∧ ¬ holds (W, R) V p u}
  obtain ⟨m, ⟨hmW, hxm, hmNotP⟩, hmMax⟩ := hWf S ⟨u₀, hu₀W, hxu₀, hu₀NotP⟩
  have hmBox : holds (W, R) V (.box p) m := by
    intro v ⟨hvW, hmv⟩
    by_contra hvNotP
    have hxv : R x v := hTrans x m v ⟨hxW, hmW, hvW, hxm, hmv⟩
    exact hmMax v ⟨hvW, hxv, hvNotP⟩ hmv
  exact hmNotP (hxPrem m ⟨hmW, hxm⟩ hmBox)

/-- Frame correspondence for Gödel–Löb logic: for any relation `R` supported on `W`, `R` is
transitive on `W` and conversely well-founded if and only if `(W, R)` validates the Gödel–Löb
axiom schema (`TRANSNT_EQ_LOB`). -/
theorem transNT_eq_lob {α : Type w} (W : Set α) (R : α → α → Prop)
    (hSupp : ∀ x y : α, R x y → x ∈ W ∧ y ∈ W) :
    ((∀ x y z : α, x ∈ W ∧ y ∈ W ∧ z ∈ W ∧ R x y ∧ R y z → R x z) ∧
        WellFounded (fun x y : α ↦ R y x)) ↔
      (∀ p : Form, holdsIn (W, R) (.imp (.box (.imp (.box p) p)) (.box p))) :=
  ⟨fun ⟨hTrans, hWf⟩ ↦ transNT_imp_lob W R hTrans hWf,
    fun hLob ↦ lob_imp_transNT W R hSupp hLob⟩

/-- A frame `(W, R)` is finite, irreflexive, and transitive (`ITF`) if `W` is nonempty and finite,
`R` is supported on `W`, `R` is irreflexive on `W`, and `R` is transitive on `W`. -/
def IsITF {α : Type w} (WR : Set α × (α → α → Prop)) : Prop :=
  WR.1 ≠ ∅ ∧
    (∀ x y : α, WR.2 x y → x ∈ WR.1 ∧ y ∈ WR.1) ∧
    WR.1.Finite ∧
    (∀ x : α, x ∈ WR.1 → ¬ WR.2 x x) ∧
    (∀ x y z : α, x ∈ WR.1 ∧ y ∈ WR.1 ∧ z ∈ WR.1 ∧ WR.2 x y ∧ WR.2 y z → WR.2 x z)

/-- Definitional expansion of `Papers.arxiv_2102_05945.IsITF`. -/
lemma isITF_def {α : Type w} (WR : Set α × (α → α → Prop)) :
    IsITF WR =
      (WR.1 ≠ ∅ ∧
        (∀ x y : α, WR.2 x y → x ∈ WR.1 ∧ y ∈ WR.1) ∧
        WR.1.Finite ∧
        (∀ x : α, x ∈ WR.1 → ¬ WR.2 x x) ∧
        (∀ x y z : α, x ∈ WR.1 ∧ y ∈ WR.1 ∧ z ∈ WR.1 ∧ WR.2 x y ∧ WR.2 y z → WR.2 x z)) := rfl

/-- Unfolding characterization of `Papers.arxiv_2102_05945.IsITF`. -/
@[simp, grind =]
theorem isITF_iff {α : Type w} {W : Set α} {R : α → α → Prop} :
    IsITF (W, R) ↔
      W ≠ ∅ ∧
        (∀ x y : α, R x y → x ∈ W ∧ y ∈ W) ∧
        W.Finite ∧
        (∀ x : α, x ∈ W → ¬ R x x) ∧
        (∀ x y z : α, x ∈ W ∧ y ∈ W ∧ z ∈ W ∧ R x y ∧ R y z → R x z) := Iff.rfl

/-- Every finite irreflexive transitive frame is transitive and conversely well-founded (`ITF_NT`).
-/
theorem itf_nt {α : Type w} (W : Set α) (R : α → α → Prop) (h : IsITF (W, R)) :
    IsTransNT (W, R) := by
  obtain ⟨hNe, hSupp, hFin, hIrrefl, hTrans⟩ := h
  refine ⟨hNe, hSupp, hTrans, ?_⟩
  have hSubWf : WellFounded (fun x y : W ↦ R y.1 x.1) := by
    let _ : Finite W := hFin.to_subtype
    let _ : IsTrans W (fun x y : W ↦ R y.1 x.1) :=
      ⟨fun a b c hab hbc ↦ hTrans c.1 b.1 a.1 ⟨c.2, b.2, a.2, hbc, hab⟩⟩
    let _ : Std.Irrefl (fun x y : W ↦ R y.1 x.1) := ⟨fun a ↦ hIrrefl a.1 a.2⟩
    exact Finite.wellFounded_of_trans_of_irrefl (fun x y : W ↦ R y.1 x.1)
  refine ⟨fun x ↦ ?_⟩
  by_cases hxW : x ∈ W
  · have hAccSub : ∀ u : W, Acc (fun a b : α ↦ R b a) u.1 := fun u ↦ by
      induction u using hSubWf.induction with
      | h u ih =>
        refine Acc.intro u.1 fun y huy ↦ ?_
        exact ih ⟨y, (hSupp u.1 y huy).2⟩ huy
    exact hAccSub ⟨x, hxW⟩
  · exact Acc.intro x fun y hxy ↦ False.elim (hxW (hSupp x y hxy).1)

/-- Concrete intended-domain witness: a nontrivial 2-world finite irreflexive transitive frame on
`Fin 2` with `0 < 1` satisfies both `IsITF` and `IsTransNT`. -/
theorem exists_nontrivial_isITF :
    ∃ (W : Set (Fin 2)) (R : Fin 2 → Fin 2 → Prop),
      IsITF (W, R) ∧ IsTransNT (W, R) ∧ ∃ x y, R x y := by
  refine ⟨Set.univ, (· < ·), ?_, ?_, 0, 1, by decide⟩
  · refine ⟨Set.univ_nonempty.ne_empty, fun _ _ _ ↦ ⟨trivial, trivial⟩, Set.finite_univ,
      fun x _ ↦ lt_irrefl x, fun _ _ _ ⟨_, _, _, h1, h2⟩ ↦ lt_trans h1 h2⟩
  · exact itf_nt Set.univ (· < ·) ⟨Set.univ_nonempty.ne_empty, fun _ _ _ ↦ ⟨trivial, trivial⟩,
      Set.finite_univ, fun x _ ↦ lt_irrefl x, fun _ _ _ ⟨_, _, _, h1, h2⟩ ↦ lt_trans h1 h2⟩

end Semantics

end Papers.arxiv_2102_05945

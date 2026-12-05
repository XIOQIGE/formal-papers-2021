module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Long, "MatchKAT: An Algebraic
   Foundation For Match-Action", arXiv:2102.07374, https://arxiv.org/abs/2102.07374. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Match Expressions on Binary Strings: Syntax, Axioms, and Semantics

This module formalizes Section 2.2 ("Match Expressions", Figures 1 and 2) of
Xiang Long, *MatchKAT: An Algebraic Foundation For Match-Action* (`arXiv:2102.07374`).

## Main definitions

* `Papers.«arxiv-2102.07374».MatchExpr`: syntax of ternary match expressions over binary strings
  (`•`, `0`, `1`, `x`, `⊥`, `@`, `+`, `⊓`, complementation).
* `Papers.«arxiv-2102.07374».MatchExpr.width`, `Papers.«arxiv-2102.07374».MatchExpr.WellFormed`:
  width stratification `𝔼 = ⋃ n, E_n`.
* `Papers.«arxiv-2102.07374».MatchExpr.eval`, `Papers.«arxiv-2102.07374».MatchExpr.evalFin`:
  binary-string set semantics `⟪e⟫ ⊆ 2^n`.
* `Papers.«arxiv-2102.07374».MatchExprEquiv`: equational theory of match expressions (Boolean
  algebra axioms at each width together with all Figure 2 concatenation and atom axioms).

## Main results

* `Papers.«arxiv-2102.07374».MatchExpr.matchesWord_eq_true_iff`: computable matching decides
  `MatchExpr.eval` on well-formed expressions.
* `Papers.«arxiv-2102.07374».MatchExprEquiv.sound`: soundness of `MatchExprEquiv` with respect
  to `MatchExpr.eval` (`main.tex:327-329`).
* `Papers.«arxiv-2102.07374».example_top_eval`: Example 1 (`main.tex:281-285`).
-/

public section

namespace Papers.arxiv_2102_07374

/-- Syntax of ternary match expressions over binary strings (Section 2.2, Figure 1).
Expressions are stratified by `MatchExpr.width`. -/
inductive MatchExpr where
  /-- Empty match expression `•` of width `0`, matching only the empty binary string `ε`. -/
  | empty
  /-- Single-bit literal match (`false` for `0`, `true` for `1`), of width `1`. -/
  | bit (b : Bool)
  /-- Single-bit wildcard match `x`, of width `1`. -/
  | any
  /-- Empty-language match `⊥` at width `n`. -/
  | bot (n : ℕ)
  /-- Concatenation `e₁ @ e₂` of match expressions. -/
  | concat (e₁ e₂ : MatchExpr)
  /-- Union `e₁ + e₂` of equal-width match expressions. -/
  | add (e₁ e₂ : MatchExpr)
  /-- Intersection `e₁ ⊓ e₂` of equal-width match expressions. -/
  | inter (e₁ e₂ : MatchExpr)
  /-- Complementation `ē` of a match expression. -/
  | compl (e : MatchExpr)
  deriving @[expose] DecidableEq

namespace MatchExpr

/-- Width `n` of a match expression (`e ∈ E_n`). -/
@[expose] def width : MatchExpr → ℕ
  | .empty => 0
  | .bit _ => 1
  | .any => 1
  | .bot n => n
  | .concat e₁ e₂ => e₁.width + e₂.width
  | .add e₁ _ => e₁.width
  | .inter e₁ _ => e₁.width
  | .compl e => e.width

@[simp] theorem width_empty : MatchExpr.empty.width = 0 := rfl
@[simp] theorem width_bit (b : Bool) : (MatchExpr.bit b).width = 1 := rfl
@[simp] theorem width_any : MatchExpr.any.width = 1 := rfl
@[simp] theorem width_bot (n : ℕ) : (MatchExpr.bot n).width = n := rfl
@[simp] theorem width_concat (e₁ e₂ : MatchExpr) : (e₁.concat e₂).width = e₁.width + e₂.width := rfl
@[simp] theorem width_add (e₁ e₂ : MatchExpr) : (e₁.add e₂).width = e₁.width := rfl
@[simp] theorem width_inter (e₁ e₂ : MatchExpr) : (e₁.inter e₂).width = e₁.width := rfl
@[simp] theorem width_compl (e : MatchExpr) : e.compl.width = e.width := rfl

/-- Well-formedness predicate ensuring binary Boolean operations (`+`, `⊓`) combine
equal-width expressions. -/
@[expose] def WellFormed : MatchExpr → Prop
  | .empty => True
  | .bit _ => True
  | .any => True
  | .bot _ => True
  | .concat e₁ e₂ => e₁.WellFormed ∧ e₂.WellFormed
  | .add e₁ e₂ => e₁.WellFormed ∧ e₂.WellFormed ∧ e₁.width = e₂.width
  | .inter e₁ e₂ => e₁.WellFormed ∧ e₂.WellFormed ∧ e₁.width = e₂.width
  | .compl e => e.WellFormed

theorem wellFormed_concat_iff (e₁ e₂ : MatchExpr) :
    (e₁.concat e₂).WellFormed ↔ e₁.WellFormed ∧ e₂.WellFormed := Iff.rfl

theorem wellFormed_add_iff (e₁ e₂ : MatchExpr) :
    (e₁.add e₂).WellFormed ↔ e₁.WellFormed ∧ e₂.WellFormed ∧ e₁.width = e₂.width := Iff.rfl

theorem wellFormed_inter_iff (e₁ e₂ : MatchExpr) :
    (e₁.inter e₂).WellFormed ↔ e₁.WellFormed ∧ e₂.WellFormed ∧ e₁.width = e₂.width := Iff.rfl

theorem wellFormed_compl_iff (e : MatchExpr) : e.compl.WellFormed ↔ e.WellFormed := Iff.rfl

/-- Computable Boolean checker for `MatchExpr.WellFormed`. -/
@[expose] def checkWellFormed : MatchExpr → Bool
  | .empty => true
  | .bit _ => true
  | .any => true
  | .bot _ => true
  | .concat e₁ e₂ => e₁.checkWellFormed && e₂.checkWellFormed
  | .add e₁ e₂ => e₁.checkWellFormed && e₂.checkWellFormed && decide (e₁.width = e₂.width)
  | .inter e₁ e₂ => e₁.checkWellFormed && e₂.checkWellFormed && decide (e₁.width = e₂.width)
  | .compl e => e.checkWellFormed

@[simp] theorem checkWellFormed_empty : MatchExpr.empty.checkWellFormed = true := rfl
@[simp] theorem checkWellFormed_bit (b : Bool) : (MatchExpr.bit b).checkWellFormed = true := rfl
@[simp] theorem checkWellFormed_any : MatchExpr.any.checkWellFormed = true := rfl
@[simp] theorem checkWellFormed_bot (n : ℕ) : (MatchExpr.bot n).checkWellFormed = true := rfl
@[simp] theorem checkWellFormed_concat (e₁ e₂ : MatchExpr) :
    (e₁.concat e₂).checkWellFormed = (e₁.checkWellFormed && e₂.checkWellFormed) := rfl
@[simp] theorem checkWellFormed_add (e₁ e₂ : MatchExpr) :
    (e₁.add e₂).checkWellFormed =
      (e₁.checkWellFormed && e₂.checkWellFormed && decide (e₁.width = e₂.width)) := rfl
@[simp] theorem checkWellFormed_inter (e₁ e₂ : MatchExpr) :
    (e₁.inter e₂).checkWellFormed =
      (e₁.checkWellFormed && e₂.checkWellFormed && decide (e₁.width = e₂.width)) := rfl
@[simp] theorem checkWellFormed_compl (e : MatchExpr) :
    e.compl.checkWellFormed = e.checkWellFormed := rfl

/-- `checkWellFormed` decides `WellFormed`. -/
theorem checkWellFormed_eq_true_iff (e : MatchExpr) :
    e.checkWellFormed = true ↔ e.WellFormed := by
  induction e with
  | empty | bit _ | any | bot _ => simp [checkWellFormed, WellFormed]
  | concat _ _ ih₁ ih₂ => simp [checkWellFormed, WellFormed, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp [checkWellFormed, WellFormed, ih₁, ih₂, and_assoc]
  | inter _ _ ih₁ ih₂ => simp [checkWellFormed, WellFormed, ih₁, ih₂, and_assoc]
  | compl _ ih => exact ih

instance instDecidableWellFormed (e : MatchExpr) : Decidable e.WellFormed :=
  decidable_of_iff (e.checkWellFormed = true) (checkWellFormed_eq_true_iff e)

/-- `•` is well-formed. -/
theorem wellFormed_empty : MatchExpr.empty.WellFormed := trivial

/-- Single-bit literal `0`/`1` is well-formed. -/
theorem wellFormed_bit (b : Bool) : (MatchExpr.bit b).WellFormed := trivial

/-- Single-bit wildcard `x` is well-formed. -/
theorem wellFormed_any : MatchExpr.any.WellFormed := trivial

/-- `⊥_n` is well-formed. -/
theorem wellFormed_bot (n : ℕ) : (MatchExpr.bot n).WellFormed := trivial

/-- Single-bit `0` match expression. -/
@[expose] def zero : MatchExpr := .bit false

/-- Single-bit `1` match expression. -/
@[expose] def one : MatchExpr := .bit true

/-- Wildcard top match expression `⊤_n` of width `n`: `⊤_0 = •` and `⊤_{n+1} = ⊤_n @ x`. -/
@[expose] def top : ℕ → MatchExpr
  | 0 => .empty
  | n + 1 => .concat (top n) .any

@[simp] theorem top_zero : top 0 = .empty := rfl
@[simp] theorem top_succ (n : ℕ) : top (n + 1) = .concat (top n) .any := rfl

@[simp] theorem width_top (n : ℕ) : (top n).width = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [top, width, ih]

@[simp] theorem wellFormed_top (n : ℕ) : (top n).WellFormed := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, trivial⟩

/-- Exact literal match expression matching a single binary string `w`. -/
@[expose] def literal : List Bool → MatchExpr
  | [] => .empty
  | b :: bs => .concat (.bit b) (literal bs)

@[simp] theorem literal_nil : literal [] = .empty := rfl
@[simp] theorem literal_cons (b : Bool) (bs : List Bool) :
    literal (b :: bs) = .concat (.bit b) (literal bs) := rfl

@[simp] theorem width_literal (w : List Bool) : (literal w).width = w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [literal, width, ih, Nat.add_comm]

@[simp] theorem wellFormed_literal (w : List Bool) : (literal w).WellFormed := by
  induction w with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, ih⟩

/-- Single-bit test `i ≃ b` (`⊤_i @ b @ ⊤_{n - 1 - i}`, 0-indexed for `i < n`). -/
@[expose] def bitTest (n i : ℕ) (b : Bool) : MatchExpr :=
  .concat (.concat (top i) (.bit b)) (top (n - 1 - i))

theorem bitTest_eq_concat (n i : ℕ) (b : Bool) :
    bitTest n i b = .concat (.concat (top i) (.bit b)) (top (n - 1 - i)) := rfl

theorem width_bitTest {n i : ℕ} (hi : i < n) (b : Bool) : (bitTest n i b).width = n := by
  simp only [bitTest, width, width_top]
  omega

theorem wellFormed_bitTest (n i : ℕ) (b : Bool) : (bitTest n i b).WellFormed :=
  ⟨⟨wellFormed_top i, trivial⟩, wellFormed_top (n - 1 - i)⟩

/-- Finite disjunction of a list of width-`n` match expressions, defaulting to `⊥_n`. -/
@[expose] def sumList (n : ℕ) : List MatchExpr → MatchExpr
  | [] => .bot n
  | e :: es => .add e (sumList n es)

@[simp] theorem sumList_nil (n : ℕ) : sumList n [] = .bot n := rfl
@[simp] theorem sumList_cons (n : ℕ) (e : MatchExpr) (es : List MatchExpr) :
    sumList n (e :: es) = .add e (sumList n es) := rfl

/-- Finite conjunction of a list of width-`n` match expressions, defaulting to `⊤_n`. -/
@[expose] def interList (n : ℕ) : List MatchExpr → MatchExpr
  | [] => top n
  | e :: es => .inter e (interList n es)

@[simp] theorem interList_nil (n : ℕ) : interList n [] = top n := rfl
@[simp] theorem interList_cons (n : ℕ) (e : MatchExpr) (es : List MatchExpr) :
    interList n (e :: es) = .inter e (interList n es) := rfl

theorem width_sumList (n : ℕ) (es : List MatchExpr) (h : ∀ e ∈ es, e.width = n) :
    (sumList n es).width = n := by
  cases es with
  | nil => rfl
  | cons e _ => exact h e (by simp)

theorem wellFormed_sumList (n : ℕ) (es : List MatchExpr)
    (hwf : ∀ e ∈ es, e.WellFormed) (hw : ∀ e ∈ es, e.width = n) :
    (sumList n es).WellFormed := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    refine ⟨hwf e (by simp), ih (fun x hx => hwf x (by simp [hx]))
      (fun x hx => hw x (by simp [hx])), ?_⟩
    rw [hw e (by simp), width_sumList n es (fun x hx => hw x (by simp [hx]))]

theorem width_interList (n : ℕ) (es : List MatchExpr) (h : ∀ e ∈ es, e.width = n) :
    (interList n es).width = n := by
  cases es with
  | nil => exact width_top n
  | cons e _ => exact h e (by simp)

theorem wellFormed_interList (n : ℕ) (es : List MatchExpr)
    (hwf : ∀ e ∈ es, e.WellFormed) (hw : ∀ e ∈ es, e.width = n) :
    (interList n es).WellFormed := by
  induction es with
  | nil => exact wellFormed_top n
  | cons e es ih =>
    refine ⟨hwf e (by simp), ih (fun x hx => hwf x (by simp [hx]))
      (fun x hx => hw x (by simp [hx])), ?_⟩
    rw [hw e (by simp), width_interList n es (fun x hx => hw x (by simp [hx]))]

/-- Computable Boolean matching predicate: does binary string `w` match expression `e`? -/
@[expose] def matchesWord : MatchExpr → List Bool → Bool
  | .empty, w => w.isEmpty
  | .bit b, w => decide (w = [b])
  | .any, w => decide (w.length = 1)
  | .bot _, _ => false
  | .concat e₁ e₂, w =>
    decide (w.length = e₁.width + e₂.width) &&
      e₁.matchesWord (w.take e₁.width) &&
      e₂.matchesWord (w.drop e₁.width)
  | .add e₁ e₂, w => e₁.matchesWord w || e₂.matchesWord w
  | .inter e₁ e₂, w => e₁.matchesWord w && e₂.matchesWord w
  | .compl e, w => decide (w.length = e.width) && !(e.matchesWord w)

@[simp] theorem matchesWord_empty (w : List Bool) : MatchExpr.empty.matchesWord w = w.isEmpty := rfl
@[simp] theorem matchesWord_bit (b : Bool) (w : List Bool) :
    (MatchExpr.bit b).matchesWord w = decide (w = [b]) := rfl
@[simp] theorem matchesWord_any (w : List Bool) :
    MatchExpr.any.matchesWord w = decide (w.length = 1) := rfl
@[simp] theorem matchesWord_bot (n : ℕ) (w : List Bool) :
    (MatchExpr.bot n).matchesWord w = false := rfl
@[simp] theorem matchesWord_concat (e₁ e₂ : MatchExpr) (w : List Bool) :
    (e₁.concat e₂).matchesWord w =
      (decide (w.length = e₁.width + e₂.width) &&
        e₁.matchesWord (w.take e₁.width) && e₂.matchesWord (w.drop e₁.width)) := rfl
@[simp] theorem matchesWord_add (e₁ e₂ : MatchExpr) (w : List Bool) :
    (e₁.add e₂).matchesWord w = (e₁.matchesWord w || e₂.matchesWord w) := rfl
@[simp] theorem matchesWord_inter (e₁ e₂ : MatchExpr) (w : List Bool) :
    (e₁.inter e₂).matchesWord w = (e₁.matchesWord w && e₂.matchesWord w) := rfl
@[simp] theorem matchesWord_compl (e : MatchExpr) (w : List Bool) :
    e.compl.matchesWord w = (decide (w.length = e.width) && !(e.matchesWord w)) := rfl

/-- Binary-string set semantics `⟪e⟫ ⊆ 2^n` of a match expression (Section 2.2,
`main.tex:273-279`). -/
@[expose] def eval : MatchExpr → Set (List Bool)
  | .empty => {[]}
  | .bit b => {[b]}
  | .any => {[false], [true]}
  | .bot _ => ∅
  | .concat e₁ e₂ => { w | ∃ w₁ w₂, w₁ ∈ e₁.eval ∧ w₂ ∈ e₂.eval ∧ w = w₁ ++ w₂ }
  | .add e₁ e₂ => e₁.eval ∪ e₂.eval
  | .inter e₁ e₂ => e₁.eval ∩ e₂.eval
  | .compl e => { w : List Bool | w.length = e.width } \ e.eval

@[simp] theorem eval_empty : MatchExpr.empty.eval = {[]} := rfl
@[simp] theorem eval_bit (b : Bool) : (MatchExpr.bit b).eval = {[b]} := rfl
@[simp] theorem eval_any : MatchExpr.any.eval = {[false], [true]} := rfl
@[simp] theorem eval_bot (n : ℕ) : (MatchExpr.bot n).eval = ∅ := rfl
@[simp] theorem eval_concat (e₁ e₂ : MatchExpr) :
    (e₁.concat e₂).eval = { w | ∃ w₁ w₂, w₁ ∈ e₁.eval ∧ w₂ ∈ e₂.eval ∧ w = w₁ ++ w₂ } := rfl
@[simp] theorem eval_add (e₁ e₂ : MatchExpr) : (e₁.add e₂).eval = e₁.eval ∪ e₂.eval := rfl
@[simp] theorem eval_inter (e₁ e₂ : MatchExpr) : (e₁.inter e₂).eval = e₁.eval ∩ e₂.eval := rfl
@[simp] theorem eval_compl (e : MatchExpr) :
    e.compl.eval = { w : List Bool | w.length = e.width } \ e.eval := rfl

/-- Every binary string matched by a well-formed expression has length equal to its width. -/
theorem length_eq_of_mem_eval {e : MatchExpr} (hwf : e.WellFormed) {w : List Bool}
    (hw : w ∈ e.eval) : w.length = e.width := by
  induction e generalizing w with
  | empty =>
    simp only [eval, Set.mem_singleton_iff] at hw
    simp [hw, width]
  | bit b =>
    simp only [eval, Set.mem_singleton_iff] at hw
    simp [hw, width]
  | any =>
    simp only [eval, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> rfl
  | bot _ => exact hw.elim
  | concat e₁ e₂ ih₁ ih₂ =>
    rcases hw with ⟨w₁, w₂, h₁, h₂, rfl⟩
    simp [width, ih₁ hwf.1 h₁, ih₂ hwf.2 h₂]
  | add e₁ e₂ ih₁ ih₂ =>
    rcases hw with h₁ | h₂
    · exact ih₁ hwf.1 h₁
    · rw [width, hwf.2.2]
      exact ih₂ hwf.2.1 h₂
  | inter e₁ e₂ ih₁ _ =>
    exact ih₁ hwf.1 hw.1
  | compl e _ =>
    exact hw.1

/-- `matchesWord` decides membership in `eval` for all well-formed match expressions. -/
theorem matchesWord_eq_true_iff {e : MatchExpr} (hwf : e.WellFormed) (w : List Bool) :
    e.matchesWord w = true ↔ w ∈ e.eval := by
  induction e generalizing w with
  | empty =>
    cases w <;> simp [matchesWord, eval]
  | bit b =>
    simp [matchesWord, eval]
  | any =>
    cases w with
    | nil => simp [matchesWord, eval]
    | cons a l =>
      cases l with
      | nil => cases a <;> simp [matchesWord, eval]
      | cons _ _ => simp [matchesWord, eval]
  | bot _ => simp [matchesWord, eval]
  | concat e₁ e₂ ih₁ ih₂ =>
    simp only [matchesWord, Bool.and_eq_true, decide_eq_true_eq, ih₁ hwf.1, ih₂ hwf.2, eval,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, h₁⟩, h₂⟩
      exact ⟨w.take e₁.width, w.drop e₁.width, h₁, h₂, (List.take_append_drop _ _).symm⟩
    · rintro ⟨w₁, w₂, h₁, h₂, rfl⟩
      have hl₁ := length_eq_of_mem_eval hwf.1 h₁
      have hl₂ := length_eq_of_mem_eval hwf.2 h₂
      refine ⟨⟨by simp [hl₁, hl₂], ?_⟩, ?_⟩
      · simpa [hl₁] using h₁
      · simpa [hl₁] using h₂
  | add e₁ e₂ ih₁ ih₂ =>
    simp [matchesWord, eval, ih₁ hwf.1, ih₂ hwf.2.1]
  | inter e₁ e₂ ih₁ ih₂ =>
    simp [matchesWord, eval, ih₁ hwf.1, ih₂ hwf.2.1]
  | compl e ih =>
    simp only [matchesWord, eval, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Set.mem_sdiff, Set.mem_ofPred_eq, ← ih hwf]
    cases e.matchesWord w <;> simp

/-- Packet-level semantics `⟪e⟫ ⊆ (Fin n → Bool)` for fixed packet width `n`. -/
@[expose] def evalFin (n : ℕ) (e : MatchExpr) : Set (Fin n → Bool) :=
  { π | List.ofFn π ∈ e.eval }

theorem mem_evalFin {n : ℕ} {e : MatchExpr} {π : Fin n → Bool} :
    π ∈ e.evalFin n ↔ List.ofFn π ∈ e.eval := Iff.rfl

@[simp] theorem evalFin_bot (n m : ℕ) : (bot m).evalFin n = ∅ := by
  ext π; simp [evalFin]

theorem mem_evalFin_iff {n : ℕ} {e : MatchExpr} (hwf : e.WellFormed) (π : Fin n → Bool) :
    π ∈ e.evalFin n ↔ e.matchesWord (List.ofFn π) = true :=
  (matchesWord_eq_true_iff hwf _).symm

/-- Example 1 (`main.tex:281-285`): `⟪⊤_n⟫ = 2^n`, the set of all binary strings of width `n`. -/
theorem eval_top (n : ℕ) : (top n).eval = { w : List Bool | w.length = n } := by
  induction n with
  | zero =>
    ext w
    cases w <;> simp
  | succ n ih =>
    ext w
    simp only [top, eval, ih, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w₁, w₂, h₁, rfl | rfl, rfl⟩ <;> simp [h₁]
    · intro hlen
      have hne : w ≠ [] := by intro h; simp [h] at hlen
      refine ⟨w.dropLast, [w.getLast hne], ?_, ?_, ?_⟩
      · simp [hlen]
      · cases w.getLast hne <;> simp
      · exact (List.dropLast_append_getLast hne).symm

@[simp] theorem evalFin_top (n : ℕ) : (top n).evalFin n = Set.univ := by
  ext π
  simp [evalFin, eval_top]

@[simp] theorem eval_literal (w : List Bool) : (literal w).eval = {w} := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    ext u
    simp only [literal, eval, ih, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨[b], bs, rfl, rfl, rfl⟩

/-- Semantics of a single-bit test `i ≃ b` on length-`n` binary strings. -/
theorem mem_eval_bitTest {n i : ℕ} (hi : i < n) (b : Bool) (w : List Bool) :
    w ∈ (bitTest n i b).eval ↔ ∃ hlen : w.length = n, w[i]'(by omega) = b := by
  simp only [bitTest, eval, eval_top, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w₁₂, w₃, ⟨w₁, w₂, h₁, rfl, rfl⟩, h₃, rfl⟩
    have hlen : (w₁ ++ [b] ++ w₃).length = n := by
      simp only [List.length_append, List.length_singleton, h₁, h₃]
      omega
    refine ⟨hlen, ?_⟩
    rw [List.getElem_append_left (by simp [h₁])]
    rw [List.getElem_append_right (by omega)]
    simp [h₁]
  · rintro ⟨hlen, hget⟩
    refine ⟨w.take i ++ [b], w.drop (i + 1),
      ⟨w.take i, [b], by simp [hlen]; omega, rfl, rfl⟩, by simp [hlen]; omega, ?_⟩
    rw [List.append_assoc]
    have h1 : [b] ++ w.drop (i + 1) = w.drop i := by
      have hdrop : w.drop i = w[i]'(by omega) :: w.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      simpa [hget] using hdrop.symm
    rw [h1, List.take_append_drop]

/-- Packet-level semantics of `i ≃ b`: tests whether bit `i` of `π` equals `b`. -/
theorem mem_evalFin_bitTest {n i : ℕ} (hi : i < n) (b : Bool) (π : Fin n → Bool) :
    π ∈ (bitTest n i b).evalFin n ↔ π ⟨i, hi⟩ = b := by
  simp only [evalFin, Set.mem_ofPred_eq, mem_eval_bitTest hi b, List.length_ofFn, exists_true_left,
    List.getElem_ofFn]

theorem mem_eval_sumList (n : ℕ) (es : List MatchExpr) (w : List Bool) :
    w ∈ (sumList n es).eval ↔ ∃ e ∈ es, w ∈ e.eval := by
  induction es with
  | nil => simp
  | cons e es ih => simp [ih]

theorem mem_eval_interList (n : ℕ) (es : List MatchExpr) (w : List Bool) :
    w ∈ (interList n es).eval ↔ w.length = n ∧ ∀ e ∈ es, w ∈ e.eval := by
  induction es with
  | nil => simp [interList, eval_top]
  | cons e es ih =>
    simp only [interList, eval, Set.mem_inter_iff, ih, List.mem_cons, forall_eq_or_imp]
    tauto

/-- Enumeration of all `2^n` binary strings of width `n`. -/
@[expose] def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

@[simp] theorem allWords_zero : allWords 0 = [[]] := rfl
@[simp] theorem allWords_succ (n : ℕ) :
    allWords (n + 1) = (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·) := rfl

theorem mem_allWords_iff {n : ℕ} {w : List Bool} : w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [allWords]
  | succ n ih =>
    cases w with
    | nil => simp [allWords]
    | cons b bs =>
      cases b <;> simp [allWords, ih]

/-- Canonical disjunctive normal form of a match expression `e`: sum of literals for all
words in `allWords e.width` matched by `e`. -/
@[expose] def dnf (e : MatchExpr) : MatchExpr :=
  sumList e.width (((allWords e.width).filter (e.matchesWord ·)).map literal)

theorem dnf_eq_sumList (e : MatchExpr) :
    e.dnf = sumList e.width (((allWords e.width).filter (e.matchesWord ·)).map literal) := rfl

end MatchExpr

/-- Equational theory of match expressions (Section 2.2, Figure 2, `main.tex:228-257`):
Boolean algebra axioms at each width `n` together with all Figure 2 concatenation and atom
axioms. Every provable equation relates well-formed expressions of equal width. -/
inductive MatchExprEquiv : MatchExpr → MatchExpr → Prop where
  | refl {e : MatchExpr} (he : e.WellFormed) : MatchExprEquiv e e
  | symm {e₁ e₂ : MatchExpr} : MatchExprEquiv e₁ e₂ → MatchExprEquiv e₂ e₁
  | trans {e₁ e₂ e₃ : MatchExpr} :
      MatchExprEquiv e₁ e₂ → MatchExprEquiv e₂ e₃ → MatchExprEquiv e₁ e₃
  | concat_congr {e₁ e₁' e₂ e₂' : MatchExpr} :
      MatchExprEquiv e₁ e₁' → MatchExprEquiv e₂ e₂' →
      MatchExprEquiv (.concat e₁ e₂) (.concat e₁' e₂')
  | add_congr {e₁ e₁' e₂ e₂' : MatchExpr} (hw : e₁.width = e₂.width) :
      MatchExprEquiv e₁ e₁' → MatchExprEquiv e₂ e₂' →
      MatchExprEquiv (.add e₁ e₂) (.add e₁' e₂')
  | inter_congr {e₁ e₁' e₂ e₂' : MatchExpr} (hw : e₁.width = e₂.width) :
      MatchExprEquiv e₁ e₁' → MatchExprEquiv e₂ e₂' →
      MatchExprEquiv (.inter e₁ e₂) (.inter e₁' e₂')
  | compl_congr {e e' : MatchExpr} :
      MatchExprEquiv e e' → MatchExprEquiv (.compl e) (.compl e')
  | add_comm {e₁ e₂ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
      (hw : e₁.width = e₂.width) :
      MatchExprEquiv (.add e₁ e₂) (.add e₂ e₁)
  | add_assoc {e₁ e₂ e₃ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
      (h₃ : e₃.WellFormed) (hw₁₂ : e₁.width = e₂.width) (hw₂₃ : e₂.width = e₃.width) :
      MatchExprEquiv (.add (.add e₁ e₂) e₃) (.add e₁ (.add e₂ e₃))
  | add_bot {e : MatchExpr} (he : e.WellFormed) :
      MatchExprEquiv (.add e (.bot e.width)) e
  | add_idem {e : MatchExpr} (he : e.WellFormed) :
      MatchExprEquiv (.add e e) e
  | inter_comm {e₁ e₂ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
      (hw : e₁.width = e₂.width) :
      MatchExprEquiv (.inter e₁ e₂) (.inter e₂ e₁)
  | inter_assoc {e₁ e₂ e₃ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
      (h₃ : e₃.WellFormed) (hw₁₂ : e₁.width = e₂.width) (hw₂₃ : e₂.width = e₃.width) :
      MatchExprEquiv (.inter (.inter e₁ e₂) e₃) (.inter e₁ (.inter e₂ e₃))
  | inter_top {e : MatchExpr} (he : e.WellFormed) :
      MatchExprEquiv (.inter e (.top e.width)) e
  | inter_idem {e : MatchExpr} (he : e.WellFormed) :
      MatchExprEquiv (.inter e e) e
  | inter_add_distrib {e₁ e₂ e₃ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
      (h₃ : e₃.WellFormed) (hw₁₂ : e₁.width = e₂.width) (hw₂₃ : e₂.width = e₃.width) :
      MatchExprEquiv (.inter e₁ (.add e₂ e₃)) (.add (.inter e₁ e₂) (.inter e₁ e₃))
  | add_inter_distrib {e₁ e₂ e₃ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
      (h₃ : e₃.WellFormed) (hw₁₂ : e₁.width = e₂.width) (hw₂₃ : e₂.width = e₃.width) :
      MatchExprEquiv (.add e₁ (.inter e₂ e₃)) (.inter (.add e₁ e₂) (.add e₁ e₃))
  | add_absorb {e₁ e₂ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
      (hw : e₁.width = e₂.width) :
      MatchExprEquiv (.add e₁ (.inter e₁ e₂)) e₁
  | inter_absorb {e₁ e₂ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
      (hw : e₁.width = e₂.width) :
      MatchExprEquiv (.inter e₁ (.add e₁ e₂)) e₁
  | add_compl {e : MatchExpr} (he : e.WellFormed) :
      MatchExprEquiv (.add e (.compl e)) (.top e.width)
  | inter_compl {e : MatchExpr} (he : e.WellFormed) :
      MatchExprEquiv (.inter e (.compl e)) (.bot e.width)
  | compl_zero : MatchExprEquiv (.compl (.bit false)) (.bit true)
  | one_add_zero : MatchExprEquiv (.add (.bit true) (.bit false)) .any
  | one_inter_zero : MatchExprEquiv (.inter (.bit true) (.bit false)) (.bot 1)
  | empty_concat {e : MatchExpr} (he : e.WellFormed) :
      MatchExprEquiv (.concat .empty e) e
  | concat_empty {e : MatchExpr} (he : e.WellFormed) :
      MatchExprEquiv (.concat e .empty) e
  | bot_concat {n : ℕ} {e : MatchExpr} (he : e.WellFormed) :
      MatchExprEquiv (.concat (.bot n) e) (.bot (n + e.width))
  | concat_bot {e : MatchExpr} {n : ℕ} (he : e.WellFormed) :
      MatchExprEquiv (.concat e (.bot n)) (.bot (e.width + n))
  | compl_concat {e₁ e₂ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed) :
      MatchExprEquiv (.compl (.concat e₁ e₂))
        (.add (.concat (.compl e₁) (.top e₂.width)) (.concat (.top e₁.width) (.compl e₂)))
  | concat_assoc {e₁ e₂ e₃ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
      (h₃ : e₃.WellFormed) :
      MatchExprEquiv (.concat (.concat e₁ e₂) e₃) (.concat e₁ (.concat e₂ e₃))
  | concat_add_left {e₁ e₂ e₃ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
      (h₃ : e₃.WellFormed) (hw : e₂.width = e₃.width) :
      MatchExprEquiv (.concat e₁ (.add e₂ e₃)) (.add (.concat e₁ e₂) (.concat e₁ e₃))
  | concat_add_right {e₁ e₂ e₃ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
      (h₃ : e₃.WellFormed) (hw : e₁.width = e₂.width) :
      MatchExprEquiv (.concat (.add e₁ e₂) e₃) (.add (.concat e₁ e₃) (.concat e₂ e₃))
  | concat_inter_left {e₁ e₂ e₃ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
      (h₃ : e₃.WellFormed) (hw : e₂.width = e₃.width) :
      MatchExprEquiv (.concat e₁ (.inter e₂ e₃)) (.inter (.concat e₁ e₂) (.concat e₁ e₃))
  | concat_inter_right {e₁ e₂ e₃ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
      (h₃ : e₃.WellFormed) (hw : e₁.width = e₂.width) :
      MatchExprEquiv (.concat (.inter e₁ e₂) e₃) (.inter (.concat e₁ e₃) (.concat e₂ e₃))

namespace MatchExprEquiv

/-- Every derivable equivalence relates well-formed expressions of equal width. -/
theorem wellFormed_and_width {e₁ e₂ : MatchExpr} (h : MatchExprEquiv e₁ e₂) :
    e₁.WellFormed ∧ e₂.WellFormed ∧ e₁.width = e₂.width := by
  induction h with
  | refl he => exact ⟨he, he, rfl⟩
  | symm _ ih => exact ⟨ih.2.1, ih.1, ih.2.2.symm⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2.1, ih₁.2.2.trans ih₂.2.2⟩
  | concat_congr _ _ ih₁ ih₂ =>
    exact ⟨⟨ih₁.1, ih₂.1⟩, ⟨ih₁.2.1, ih₂.2.1⟩, by simp [MatchExpr.width, ih₁.2.2, ih₂.2.2]⟩
  | add_congr hw _ _ ih₁ ih₂ =>
    exact ⟨⟨ih₁.1, ih₂.1, hw⟩, ⟨ih₁.2.1, ih₂.2.1, by omega⟩, ih₁.2.2⟩
  | inter_congr hw _ _ ih₁ ih₂ =>
    exact ⟨⟨ih₁.1, ih₂.1, hw⟩, ⟨ih₁.2.1, ih₂.2.1, by omega⟩, ih₁.2.2⟩
  | compl_congr _ ih => exact ⟨ih.1, ih.2.1, ih.2.2⟩
  | add_comm h₁ h₂ hw => exact ⟨⟨h₁, h₂, hw⟩, ⟨h₂, h₁, hw.symm⟩, hw⟩
  | add_assoc h₁ h₂ h₃ hw₁₂ hw₂₃ =>
    exact ⟨⟨⟨h₁, h₂, hw₁₂⟩, h₃, hw₁₂.trans hw₂₃⟩, ⟨h₁, ⟨h₂, h₃, hw₂₃⟩, hw₁₂⟩, rfl⟩
  | add_bot he => exact ⟨⟨he, trivial, rfl⟩, he, rfl⟩
  | add_idem he => exact ⟨⟨he, he, rfl⟩, he, rfl⟩
  | inter_comm h₁ h₂ hw => exact ⟨⟨h₁, h₂, hw⟩, ⟨h₂, h₁, hw.symm⟩, hw⟩
  | inter_assoc h₁ h₂ h₃ hw₁₂ hw₂₃ =>
    exact ⟨⟨⟨h₁, h₂, hw₁₂⟩, h₃, hw₁₂.trans hw₂₃⟩, ⟨h₁, ⟨h₂, h₃, hw₂₃⟩, hw₁₂⟩, rfl⟩
  | inter_top he => exact ⟨⟨he, MatchExpr.wellFormed_top _, by simp⟩, he, rfl⟩
  | inter_idem he => exact ⟨⟨he, he, rfl⟩, he, rfl⟩
  | inter_add_distrib h₁ h₂ h₃ hw₁₂ hw₂₃ =>
    exact ⟨⟨h₁, ⟨h₂, h₃, hw₂₃⟩, hw₁₂⟩,
      ⟨⟨h₁, h₂, hw₁₂⟩, ⟨h₁, h₃, hw₁₂.trans hw₂₃⟩, rfl⟩, rfl⟩
  | add_inter_distrib h₁ h₂ h₃ hw₁₂ hw₂₃ =>
    exact ⟨⟨h₁, ⟨h₂, h₃, hw₂₃⟩, hw₁₂⟩,
      ⟨⟨h₁, h₂, hw₁₂⟩, ⟨h₁, h₃, hw₁₂.trans hw₂₃⟩, rfl⟩, rfl⟩
  | add_absorb h₁ h₂ hw => exact ⟨⟨h₁, ⟨h₁, h₂, hw⟩, rfl⟩, h₁, rfl⟩
  | inter_absorb h₁ h₂ hw => exact ⟨⟨h₁, ⟨h₁, h₂, hw⟩, rfl⟩, h₁, rfl⟩
  | add_compl he => exact ⟨⟨he, he, rfl⟩, MatchExpr.wellFormed_top _, by simp [MatchExpr.width]⟩
  | inter_compl he => exact ⟨⟨he, he, rfl⟩, trivial, rfl⟩
  | compl_zero => exact ⟨trivial, trivial, rfl⟩
  | one_add_zero => exact ⟨⟨trivial, trivial, rfl⟩, trivial, rfl⟩
  | one_inter_zero => exact ⟨⟨trivial, trivial, rfl⟩, trivial, rfl⟩
  | empty_concat he => exact ⟨⟨trivial, he⟩, he, by simp [MatchExpr.width]⟩
  | concat_empty he => exact ⟨⟨he, trivial⟩, he, by simp [MatchExpr.width]⟩
  | bot_concat he => exact ⟨⟨trivial, he⟩, trivial, rfl⟩
  | concat_bot he => exact ⟨⟨he, trivial⟩, trivial, rfl⟩
  | compl_concat h₁ h₂ =>
    refine ⟨⟨h₁, h₂⟩, ⟨⟨h₁, MatchExpr.wellFormed_top _⟩, ⟨MatchExpr.wellFormed_top _, h₂⟩, ?_⟩, ?_⟩
    · simp [MatchExpr.width]
    · simp [MatchExpr.width]
  | concat_assoc h₁ h₂ h₃ =>
    exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨h₁, ⟨h₂, h₃⟩⟩, by simp [MatchExpr.width, Nat.add_assoc]⟩
  | concat_add_left h₁ h₂ h₃ hw =>
    exact ⟨⟨h₁, ⟨h₂, h₃, hw⟩⟩, ⟨⟨h₁, h₂⟩, ⟨h₁, h₃⟩, by simp [MatchExpr.width, hw]⟩, rfl⟩
  | concat_add_right h₁ h₂ h₃ hw =>
    exact ⟨⟨⟨h₁, h₂, hw⟩, h₃⟩, ⟨⟨h₁, h₃⟩, ⟨h₂, h₃⟩, by simp [MatchExpr.width, hw]⟩, rfl⟩
  | concat_inter_left h₁ h₂ h₃ hw =>
    exact ⟨⟨h₁, ⟨h₂, h₃, hw⟩⟩, ⟨⟨h₁, h₂⟩, ⟨h₁, h₃⟩, by simp [MatchExpr.width, hw]⟩, rfl⟩
  | concat_inter_right h₁ h₂ h₃ hw =>
    exact ⟨⟨⟨h₁, h₂, hw⟩, h₃⟩, ⟨⟨h₁, h₃⟩, ⟨h₂, h₃⟩, by simp [MatchExpr.width, hw]⟩, rfl⟩

/-- Soundness of match expression axioms with respect to `MatchExpr.eval`
(Section 2.2, `main.tex:327-329`). -/
theorem sound {e₁ e₂ : MatchExpr} (h : MatchExprEquiv e₁ e₂) : e₁.eval = e₂.eval := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | concat_congr _ _ ih₁ ih₂ =>
    ext w
    simp [MatchExpr.eval, ih₁, ih₂]
  | add_congr _ _ _ ih₁ ih₂ =>
    simp [MatchExpr.eval, ih₁, ih₂]
  | inter_congr _ _ _ ih₁ ih₂ =>
    simp [MatchExpr.eval, ih₁, ih₂]
  | @compl_congr e e' h ih =>
    have hw := (wellFormed_and_width h).2.2
    simp [MatchExpr.eval, ih, hw]
  | add_comm _ _ _ => exact Set.union_comm _ _
  | add_assoc _ _ _ _ _ => exact Set.union_assoc _ _ _
  | add_bot _ => exact Set.union_empty _
  | add_idem _ => exact Set.union_self _
  | inter_comm _ _ _ => exact Set.inter_comm _ _
  | inter_assoc _ _ _ _ _ => exact Set.inter_assoc _ _ _
  | @inter_top e he =>
    ext w
    simp only [MatchExpr.eval, Set.mem_inter_iff, MatchExpr.eval_top, Set.mem_ofPred_eq,
      and_iff_left_iff_imp]
    exact MatchExpr.length_eq_of_mem_eval he
  | inter_idem _ => exact Set.inter_self _
  | inter_add_distrib _ _ _ _ _ => exact Set.inter_union_distrib_left _ _ _
  | add_inter_distrib _ _ _ _ _ => exact Set.union_inter_distrib_left _ _ _
  | add_absorb _ _ _ =>
    ext w
    simp only [MatchExpr.eval, Set.mem_union, Set.mem_inter_iff]
    tauto
  | inter_absorb _ _ _ =>
    ext w
    simp only [MatchExpr.eval, Set.mem_inter_iff, Set.mem_union]
    tauto
  | @add_compl e he =>
    ext w
    simp only [MatchExpr.eval, MatchExpr.eval_top, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨hlen, _⟩)
      · exact MatchExpr.length_eq_of_mem_eval he h
      · exact hlen
    · intro hlen
      by_cases hw : w ∈ e.eval
      · exact Or.inl hw
      · exact Or.inr ⟨hlen, hw⟩
  | inter_compl _ =>
    ext w
    simp [MatchExpr.eval]
  | compl_zero =>
    ext w
    cases w with
    | nil => simp [MatchExpr.eval, MatchExpr.width]
    | cons b l =>
      cases l with
      | nil => cases b <;> simp [MatchExpr.eval, MatchExpr.width]
      | cons _ _ => simp [MatchExpr.eval, MatchExpr.width]
  | one_add_zero =>
    ext w
    simp [MatchExpr.eval]
  | one_inter_zero =>
    ext w
    simp [MatchExpr.eval]
  | empty_concat _ =>
    ext w
    simp [MatchExpr.eval]
  | concat_empty _ =>
    ext w
    simp [MatchExpr.eval]
  | bot_concat _ =>
    ext w
    simp [MatchExpr.eval]
  | concat_bot _ =>
    ext w
    simp [MatchExpr.eval]
  | @compl_concat e₁ e₂ h₁ h₂ =>
    ext w
    simp only [MatchExpr.eval, MatchExpr.eval_top, MatchExpr.width, Set.mem_sdiff,
      Set.mem_ofPred_eq, Set.mem_union, not_exists, not_and]
    constructor
    · rintro ⟨hlen, hnot⟩
      by_cases htake : w.take e₁.width ∈ e₁.eval
      · right
        refine ⟨w.take e₁.width, w.drop e₁.width, by simp [hlen],
          ⟨by simp [hlen], fun hdrop =>
            hnot (w.take e₁.width) (w.drop e₁.width) htake hdrop
              (List.take_append_drop _ _).symm⟩,
          (List.take_append_drop _ _).symm⟩
      · left
        refine ⟨w.take e₁.width, w.drop e₁.width, ⟨by simp [hlen], htake⟩,
          by simp [hlen], (List.take_append_drop _ _).symm⟩
    · rintro (⟨w₁, w₂, ⟨hl₁, hnot₁⟩, hl₂, rfl⟩ | ⟨w₁, w₂, hl₁, ⟨hl₂, hnot₂⟩, rfl⟩)
      · refine ⟨by simp [hl₁, hl₂], fun u₁ u₂ hu₁ hu₂ heq => ?_⟩
        have hlen₁ := MatchExpr.length_eq_of_mem_eval h₁ hu₁
        have hEq := List.append_inj heq (hl₁.trans hlen₁.symm)
        exact hnot₁ (hEq.1 ▸ hu₁)
      · refine ⟨by simp [hl₁, hl₂], fun u₁ u₂ hu₁ hu₂ heq => ?_⟩
        have hlen₁ := MatchExpr.length_eq_of_mem_eval h₁ hu₁
        have hEq := List.append_inj heq (hl₁.trans hlen₁.symm)
        exact hnot₂ (hEq.2 ▸ hu₂)
  | concat_assoc _ _ _ =>
    ext w
    simp only [MatchExpr.eval, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, w₃, ⟨w₁, w₂, h₁, h₂, rfl⟩, h₃, rfl⟩
      exact ⟨w₁, w₂ ++ w₃, h₁, ⟨w₂, w₃, h₂, h₃, rfl⟩, List.append_assoc _ _ _⟩
    · rintro ⟨w₁, _, h₁, ⟨w₂, w₃, h₂, h₃, rfl⟩, rfl⟩
      exact ⟨w₁ ++ w₂, w₃, ⟨w₁, w₂, h₁, h₂, rfl⟩, h₃, (List.append_assoc _ _ _).symm⟩
  | concat_add_left _ _ _ _ =>
    ext w
    simp only [MatchExpr.eval, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨w₁, w₂, h₁, h₂ | h₃, rfl⟩
      · exact Or.inl ⟨w₁, w₂, h₁, h₂, rfl⟩
      · exact Or.inr ⟨w₁, w₂, h₁, h₃, rfl⟩
    · rintro (⟨w₁, w₂, h₁, h₂, rfl⟩ | ⟨w₁, w₂, h₁, h₃, rfl⟩)
      · exact ⟨w₁, w₂, h₁, Or.inl h₂, rfl⟩
      · exact ⟨w₁, w₂, h₁, Or.inr h₃, rfl⟩
  | concat_add_right _ _ _ _ =>
    ext w
    simp only [MatchExpr.eval, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨w₁, w₂, h₁ | h₂, h₃, rfl⟩
      · exact Or.inl ⟨w₁, w₂, h₁, h₃, rfl⟩
      · exact Or.inr ⟨w₁, w₂, h₂, h₃, rfl⟩
    · rintro (⟨w₁, w₂, h₁, h₃, rfl⟩ | ⟨w₁, w₂, h₂, h₃, rfl⟩)
      · exact ⟨w₁, w₂, Or.inl h₁, h₃, rfl⟩
      · exact ⟨w₁, w₂, Or.inr h₂, h₃, rfl⟩
  | @concat_inter_left e₁ e₂ e₃ h₁ _ _ _ =>
    ext w
    simp only [MatchExpr.eval, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨w₁, w₂, h₁', ⟨h₂', h₃'⟩, rfl⟩
      exact ⟨⟨w₁, w₂, h₁', h₂', rfl⟩, ⟨w₁, w₂, h₁', h₃', rfl⟩⟩
    · rintro ⟨⟨w₁, w₂, hu₁, hu₂, rfl⟩, ⟨v₁, v₂, hv₁, hv₂, heq⟩⟩
      have hl₁ := MatchExpr.length_eq_of_mem_eval h₁ hu₁
      have hl₂ := MatchExpr.length_eq_of_mem_eval h₁ hv₁
      have hEq := List.append_inj heq (hl₁.trans hl₂.symm)
      exact ⟨w₁, w₂, hu₁, ⟨hu₂, hEq.2 ▸ hv₂⟩, rfl⟩
  | @concat_inter_right e₁ e₂ e₃ h₁ h₂ _ hw =>
    ext w
    simp only [MatchExpr.eval, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨w₁, w₂, ⟨h₁', h₂'⟩, h₃', rfl⟩
      exact ⟨⟨w₁, w₂, h₁', h₃', rfl⟩, ⟨w₁, w₂, h₂', h₃', rfl⟩⟩
    · rintro ⟨⟨w₁, w₂, hu₁, hu₃, rfl⟩, ⟨v₁, v₂, hv₂, hv₃, heq⟩⟩
      have hl₁ := MatchExpr.length_eq_of_mem_eval h₁ hu₁
      have hl₂ := MatchExpr.length_eq_of_mem_eval h₂ hv₂
      have hEq := List.append_inj heq (by omega)
      exact ⟨w₁, w₂, ⟨hu₁, hEq.1 ▸ hv₂⟩, hu₃, rfl⟩

end MatchExprEquiv

/-- Example 1 (`main.tex:281-285`): `⟪⊤_n⟫ = 2^n`. -/
theorem example_top_eval (n : ℕ) : (MatchExpr.top n).eval = { w : List Bool | w.length = n } :=
  MatchExpr.eval_top n

end Papers.arxiv_2102_07374

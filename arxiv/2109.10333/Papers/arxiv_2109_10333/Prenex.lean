module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, Valia Mitsou, "Fine-grained
   Meta-Theorems for Vertex Integrity", arXiv:2109.10333, https://arxiv.org/abs/2109.10333, DOI:
   https://doi.org/10.46298/lmcs-20(4:18)2024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10333.Defs
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.FineGrained
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Prenex FO/MSO Encoding, Polynomial-Time Matrix Evaluation, and Brute-Force Model Checking

This module defines the concrete binary encoding of prenex FO/MSO sentences (`PrenexMSO`,
`encPrenexMSO`) used for the algorithmic upper bounds (Section 3) and fine-grained lower bounds
(Section 4) of Lampis and Mitsou, *Fine-grained Meta-Theorems for Vertex Integrity*
(`arXiv:2109.10333`, LMCS 2024).

## Main definitions

* `PrenexQuant`, `QFreeToken`, `PrenexMSO`: concrete prenex FO/MSO syntax with a reverse-Polish
  quantifier-free matrix and explicit binary encodings `encPrenexQuant`, `encQFreeToken`,
  `encPrenexMSO`.
* `PrenexMSO.toMSO`: semantic translation to `MSOFormula`, always satisfying `IsPrenex`.
* `PrenexMSO.evalTokens`, `PrenexMSO.evalPrenex`: executable polynomial-time matrix evaluator
  and flat base-radix carry-accumulator brute-force model checker.
* `MSOFormula.toPrenex`: general prenex-normal-form conversion preserving semantics and
  quantifier counts.

## Main results

* `PrenexMSO.evalPrenex_eq_true_iff`: `evalPrenex G φ = true ↔ ModelsGraph G.induced φ.toMSO`.
* `PrenexMSO.computableInO_evalPrenex`: `evalPrenex` runs in time
  `O((N + 1)^{q₁} · 2^{N · q₂} · poly(|G|, |φ|))` on multi-tape Turing machines.
-/

public section

namespace Papers.arxiv_2109_10333

open Cslib.Complexity Turing.MultiTapeTM MSOFormula Triplet

/-! ### Concrete Prenex FO/MSO Syntax and Binary Encoding -/

/-- A single quantifier in a prenex FO/MSO prefix: vertex (`isSet = false`) or set
(`isSet = true`), existential (`isUniversal = false`) or universal (`isUniversal = true`),
binding variable index `idx`. -/
@[ext]
structure PrenexQuant where
  /-- `true` for a second-order vertex-set quantifier (`∃/∀ X_i`), `false` for first-order. -/
  isSet : Bool
  /-- `true` for universal (`∀`), `false` for existential (`∃`). -/
  isUniversal : Bool
  /-- Variable / constant index bound by this quantifier. -/
  idx : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `PrenexQuant` and nested pairs for binary encoding. -/
@[expose] def prenexQuantEquiv : PrenexQuant ≃ (Bool × Bool) × ℕ where
  toFun q := ((q.isSet, q.isUniversal), q.idx)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary encoding of `PrenexQuant`. -/
@[expose] def encPrenexQuant : PrenexQuant ↪ List Bool :=
  prenexQuantEquiv.toEmbedding.trans (encPair (encPair encBool encBool) encNat)

/-- A token in a reverse-Polish (postfix) quantifier-free MSO matrix:
* `tag = 0`: `mem (.const arg1) (.const arg2)` (`u_{arg1} ∈ D_{arg2}`)
* `tag = 1`: `eq (.const arg1) (.const arg2)` (`u_{arg1} = u_{arg2}`)
* `tag = 2`: `adj (.const arg1) (.const arg2)` (`u_{arg1} ~ u_{arg2}`)
* `tag = 3`: `or` (pops two formulas `ψ, φ`, pushes `or φ ψ`)
* `tag = 4`: `neg` (pops one formula `φ`, pushes `neg φ`)
* `tag ≥ 5`: `bot` (pushes falsity constant) -/
@[ext]
structure QFreeToken where
  /-- Operation tag (`0`–`5`). -/
  tag : ℕ
  /-- First constant index (used when `tag ≤ 2`). -/
  arg1 : ℕ
  /-- Second constant index (used when `tag ≤ 2`). -/
  arg2 : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `QFreeToken` and nested pairs for binary encoding. -/
@[expose] def qfreeTokenEquiv : QFreeToken ≃ ℕ × (ℕ × ℕ) where
  toFun t := (t.tag, (t.arg1, t.arg2))
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary encoding of `QFreeToken`. -/
@[expose] def encQFreeToken : QFreeToken ↪ List Bool :=
  qfreeTokenEquiv.toEmbedding.trans (encPair encNat (encPair encNat encNat))

/-- A concrete prenex FO/MSO sentence: a quantifier prefix followed by a postfix quantifier-free
matrix. -/
@[ext]
structure PrenexMSO where
  /-- Quantifier prefix from outermost to innermost. -/
  quantifiers : List PrenexQuant
  /-- Quantifier-free matrix in reverse-Polish (postfix) token form. -/
  matrix : List QFreeToken
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `PrenexMSO` and pairs of lists for binary encoding. -/
@[expose] def prenexMSOEquiv : PrenexMSO ≃ List PrenexQuant × List QFreeToken where
  toFun φ := (φ.quantifiers, φ.matrix)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary encoding of `PrenexMSO`. -/
@[expose] def encPrenexMSO : PrenexMSO ↪ List Bool :=
  prenexMSOEquiv.toEmbedding.trans (encPair (encList encPrenexQuant) (encList encQFreeToken))

namespace PrenexMSO

/-! ### Semantic Translation to `MSOFormula` -/

/-- Number of first-order (vertex) quantifiers in a prenex sentence. -/
@[expose] def foCount (φ : PrenexMSO) : ℕ :=
  φ.quantifiers.countP fun q => !q.isSet

/-- Number of second-order (vertex-set) quantifiers in a prenex sentence. -/
@[expose] def msoCount (φ : PrenexMSO) : ℕ :=
  φ.quantifiers.countP fun q => q.isSet

/-- A prenex sentence is first-order if it has no set quantifiers. -/
@[expose] def isFO (φ : PrenexMSO) : Bool :=
  φ.quantifiers.all fun q => !q.isSet

/-- Fold postfix tokens into a stack of quantifier-free `MSOFormula`s. -/
@[expose] def tokensToMSOAux (toks : List QFreeToken) (stk : List MSOFormula) : List MSOFormula :=
  toks.foldl
    (fun s t =>
      match t.tag with
      | 0 => MSOFormula.mem (.const t.arg1) (.const t.arg2) :: s
      | 1 => MSOFormula.eq (.const t.arg1) (.const t.arg2) :: s
      | 2 => MSOFormula.adj (.const t.arg1) (.const t.arg2) :: s
      | 3 =>
        match s with
        | b₂ :: b₁ :: rest => MSOFormula.or b₁ b₂ :: rest
        | _ => s
      | 4 =>
        match s with
        | b :: rest => MSOFormula.neg b :: rest
        | _ => s
      | _ => MSOFormula.bot :: s)
    stk

/-- Quantifier-free `MSOFormula` denoted by a postfix token list. -/
@[expose] def tokensToMSO (toks : List QFreeToken) : MSOFormula :=
  (tokensToMSOAux toks []).headD MSOFormula.bot

/-- Apply a single prenex quantifier to an `MSOFormula`. -/
@[expose] def applyQuant (q : PrenexQuant) (ψ : MSOFormula) : MSOFormula :=
  match q.isSet, q.isUniversal with
  | false, false => MSOFormula.existsV q.idx ψ
  | false, true => MSOFormula.forallV q.idx ψ
  | true, false => MSOFormula.existsS q.idx ψ
  | true, true => MSOFormula.forallS q.idx ψ

/-- Semantic translation of a `PrenexMSO` sentence to `MSOFormula`. -/
@[expose] def toMSO (φ : PrenexMSO) : MSOFormula :=
  φ.quantifiers.foldr applyQuant (tokensToMSO φ.matrix)

@[simp] theorem foCount_mk (qs : List PrenexQuant) (m : List QFreeToken) :
    (PrenexMSO.mk qs m).foCount = qs.countP (fun q => !q.isSet) := rfl
@[simp] theorem msoCount_mk (qs : List PrenexQuant) (m : List QFreeToken) :
    (PrenexMSO.mk qs m).msoCount = qs.countP (fun q => q.isSet) := rfl
@[simp] theorem isFO_mk (qs : List PrenexQuant) (m : List QFreeToken) :
    (PrenexMSO.mk qs m).isFO = qs.all (fun q => !q.isSet) := rfl
theorem foCount_eq_countP (φ : PrenexMSO) :
    φ.foCount = φ.quantifiers.countP (fun q => !q.isSet) := rfl
theorem msoCount_eq_countP (φ : PrenexMSO) :
    φ.msoCount = φ.quantifiers.countP (fun q => q.isSet) := rfl
theorem isFO_eq_all (φ : PrenexMSO) :
    φ.isFO = φ.quantifiers.all (fun q => !q.isSet) := rfl
theorem toMSO_eq_foldr (φ : PrenexMSO) :
    φ.toMSO = φ.quantifiers.foldr applyQuant (tokensToMSO φ.matrix) := rfl
@[simp] theorem tokensToMSOAux_nil (stk : List MSOFormula) : tokensToMSOAux [] stk = stk := rfl
@[simp] theorem tokensToMSOAux_cons (t : QFreeToken) (ts : List QFreeToken) (stk : List MSOFormula)
  :
    tokensToMSOAux (t :: ts) stk =
      tokensToMSOAux ts (match t.tag with
        | 0 => MSOFormula.mem (.const t.arg1) (.const t.arg2) :: stk
        | 1 => MSOFormula.eq (.const t.arg1) (.const t.arg2) :: stk
        | 2 => MSOFormula.adj (.const t.arg1) (.const t.arg2) :: stk
        | 3 => match stk with | b₂ :: b₁ :: rest => MSOFormula.or b₁ b₂ :: rest | _ => stk
        | 4 => match stk with | b :: rest => MSOFormula.neg b :: rest | _ => stk
        | _ => MSOFormula.bot :: stk) := rfl
theorem tokensToMSO_eq_headD (toks : List QFreeToken) :
    tokensToMSO toks = (tokensToMSOAux toks []).headD MSOFormula.bot := rfl
@[simp] theorem applyQuant_fo_ex (i : ℕ) (ψ : MSOFormula) :
    applyQuant ⟨false, false, i⟩ ψ = MSOFormula.existsV i ψ := rfl
@[simp] theorem applyQuant_fo_fa (i : ℕ) (ψ : MSOFormula) :
    applyQuant ⟨false, true, i⟩ ψ = MSOFormula.forallV i ψ := rfl
@[simp] theorem applyQuant_mso_ex (i : ℕ) (ψ : MSOFormula) :
    applyQuant ⟨true, false, i⟩ ψ = MSOFormula.existsS i ψ := rfl
@[simp] theorem applyQuant_mso_fa (i : ℕ) (ψ : MSOFormula) :
    applyQuant ⟨true, true, i⟩ ψ = MSOFormula.forallS i ψ := rfl
theorem applyQuant_eq_match (q : PrenexQuant) (ψ : MSOFormula) :
    applyQuant q ψ =
      match q.isSet, q.isUniversal with
      | false, false => MSOFormula.existsV q.idx ψ
      | false, true => MSOFormula.forallV q.idx ψ
      | true, false => MSOFormula.existsS q.idx ψ
      | true, true => MSOFormula.forallS q.idx ψ := rfl

/-- Every formula produced by `tokensToMSOAux` from a quantifier-free stack is quantifier-free. -/
private theorem isQuantifierFree_tokensToMSOAux (toks : List QFreeToken) (stk : List MSOFormula)
    (hstk : ∀ ψ ∈ stk, ψ.IsQuantifierFree) :
    ∀ ψ ∈ tokensToMSOAux toks stk, ψ.IsQuantifierFree := by
  induction toks generalizing stk with
  | nil => exact hstk
  | cons t ts ih =>
    apply ih
    intro ψ hψ
    cases htag : t.tag with
    | zero =>
      simp only [htag, List.mem_cons] at hψ
      rcases hψ with rfl | hmem
      · trivial
      · exact hstk ψ hmem
    | succ n =>
      cases n with
      | zero =>
        simp only [htag, List.mem_cons] at hψ
        rcases hψ with rfl | hmem
        · trivial
        · exact hstk ψ hmem
      | succ n =>
        cases n with
        | zero =>
          simp only [htag, List.mem_cons] at hψ
          rcases hψ with rfl | hmem
          · trivial
          · exact hstk ψ hmem
        | succ n =>
          cases n with
          | zero =>
            cases stk with
            | nil => simp [htag] at hψ
            | cons b₂ rest =>
              cases rest with
              | nil => exact hstk ψ (by simpa [htag] using hψ)
              | cons b₁ rest' =>
                simp only [htag, List.mem_cons] at hψ
                rcases hψ with rfl | hmem
                · exact ⟨hstk b₁ (by simp), hstk b₂ (by simp)⟩
                · exact hstk ψ (by simp [hmem])
          | succ n =>
            cases n with
            | zero =>
              cases stk with
              | nil => simp [htag] at hψ
              | cons b rest =>
                simp only [htag, List.mem_cons] at hψ
                rcases hψ with rfl | hmem
                · exact hstk b (by simp)
                · exact hstk ψ (by simp [hmem])
            | succ _ =>
              simp only [htag, List.mem_cons] at hψ
              rcases hψ with rfl | hmem
              · simp [bot_eq, top_eq, isQuantifierFree_or]
              · exact hstk ψ hmem

/-- `tokensToMSO` is always quantifier-free. -/
theorem isQuantifierFree_tokensToMSO (toks : List QFreeToken) :
    (tokensToMSO toks).IsQuantifierFree := by
  unfold tokensToMSO
  cases h : tokensToMSOAux toks [] with
  | nil => simp [bot_eq, top_eq, isQuantifierFree_or]
  | cons ψ rest =>
    exact isQuantifierFree_tokensToMSOAux toks [] (by simp) ψ (by simp [h])

/-- Every quantifier-free formula is prenex. -/
private theorem isPrenex_of_isQuantifierFree {ψ : MSOFormula} (h : ψ.IsQuantifierFree) :
    ψ.IsPrenex := by
  induction ψ with
  | mem _ _ | eq _ _ | adj _ _ => trivial
  | or a b => exact h
  | neg a iha => exact iha h
  | existsV _ _ | existsS _ _ => exact h.elim

/-- `φ.toMSO` is always in prenex form (`IsPrenex`). -/
theorem isPrenex_toMSO (φ : PrenexMSO) : φ.toMSO.IsPrenex := by
  unfold toMSO
  induction φ.quantifiers with
  | nil => exact isPrenex_of_isQuantifierFree (isQuantifierFree_tokensToMSO φ.matrix)
  | cons q qs ih =>
    simp only [List.foldr_cons, applyQuant]
    cases q.isSet <;> cases q.isUniversal <;> simpa [forallV_eq, forallS_eq,
      isPrenex_or] using ih

/-- `tokensToMSOAux` has zero quantifiers and no free variables, so `substV`/`substS` fix it. -/
private theorem subst_tokensToMSOAux (toks : List QFreeToken) (stk : List MSOFormula)
    (hstk : ∀ ψ ∈ stk, ψ.foQuantifiers = 0 ∧ ψ.msoQuantifiers = 0 ∧
      (∀ i k, ψ.substV i k = ψ) ∧ (∀ i k, ψ.substS i k = ψ)) :
    ∀ ψ ∈ tokensToMSOAux toks stk, ψ.foQuantifiers = 0 ∧ ψ.msoQuantifiers = 0 ∧
      (∀ i k, ψ.substV i k = ψ) ∧ (∀ i k, ψ.substS i k = ψ) := by
  induction toks generalizing stk with
  | nil => exact hstk
  | cons t ts ih =>
    apply ih
    intro ψ hψ
    cases htag : t.tag with
    | zero =>
      simp only [htag, List.mem_cons] at hψ
      rcases hψ with rfl | hm
      · exact ⟨rfl, rfl, fun _ _ => by simp,
          fun _ _ => by simp⟩
      · exact hstk ψ hm
    | succ n =>
      cases n with
      | zero =>
        simp only [htag, List.mem_cons] at hψ
        rcases hψ with rfl | hm
        · exact ⟨rfl, rfl, fun _ _ => by simp, fun _ _ => rfl⟩
        · exact hstk ψ hm
      | succ n =>
        cases n with
        | zero =>
          simp only [htag, List.mem_cons] at hψ
          rcases hψ with rfl | hm
          · exact ⟨rfl, rfl, fun _ _ => by simp, fun _ _ => rfl⟩
          · exact hstk ψ hm
        | succ n =>
          cases n with
          | zero =>
            cases stk with
            | nil => simp [htag] at hψ
            | cons b₂ rest =>
              cases rest with
              | nil => exact hstk ψ (by simpa [htag] using hψ)
              | cons b₁ rest' =>
                simp only [htag, List.mem_cons] at hψ
                rcases hψ with rfl | hm
                · obtain ⟨h1, h2, h3, h4⟩ := hstk b₁ (by simp)
                  obtain ⟨g1, g2, g3, g4⟩ := hstk b₂ (by simp)
                  exact ⟨by simp [foQuantifiers, h1, g1], by simp [msoQuantifiers, h2, g2],
                    fun i k => by simp [ h3, g3],
                    fun i k => by simp [ h4, g4]⟩
                · exact hstk ψ (by simp [hm])
          | succ n =>
            cases n with
            | zero =>
              cases stk with
              | nil => simp [htag] at hψ
              | cons b rest =>
                simp only [htag, List.mem_cons] at hψ
                rcases hψ with rfl | hm
                · obtain ⟨h1, h2, h3, h4⟩ := hstk b (by simp)
                  exact ⟨h1, h2, fun i k => by simp [ h3],
                    fun i k => by simp [ h4]⟩
                · exact hstk ψ (by simp [hm])
            | succ _ =>
              simp only [htag, List.mem_cons] at hψ
              rcases hψ with rfl | hm
              · exact ⟨rfl, rfl,
                  fun _ _ => by simp [bot_eq, top_eq],
                  fun _ _ => rfl⟩
              · exact hstk ψ hm

/-- `tokensToMSO` has zero FO and MSO quantifiers. -/
theorem foQuantifiers_tokensToMSO (toks : List QFreeToken) :
    (tokensToMSO toks).foQuantifiers = 0 := by
  unfold tokensToMSO
  cases h : tokensToMSOAux toks [] with
  | nil => rfl
  | cons ψ _ => exact (subst_tokensToMSOAux toks [] (by simp) ψ (by simp [h])).1

/-- `tokensToMSO` has zero MSO quantifiers. -/
theorem msoQuantifiers_tokensToMSO (toks : List QFreeToken) :
    (tokensToMSO toks).msoQuantifiers = 0 := by
  unfold tokensToMSO
  cases h : tokensToMSOAux toks [] with
  | nil => rfl
  | cons ψ _ => exact (subst_tokensToMSOAux toks [] (by simp) ψ (by simp [h])).2.1

/-- `substV` fixes `tokensToMSO`. -/
theorem substV_tokensToMSO (toks : List QFreeToken) (i k : ℕ) :
    (tokensToMSO toks).substV i k = tokensToMSO toks := by
  unfold tokensToMSO
  cases h : tokensToMSOAux toks [] with
  | nil => simp [bot_eq, top_eq]
  | cons ψ _ => exact (subst_tokensToMSOAux toks [] (by simp) ψ (by simp [h])).2.2.1 i k

/-- `substS` fixes `tokensToMSO`. -/
theorem substS_tokensToMSO (toks : List QFreeToken) (i k : ℕ) :
    (tokensToMSO toks).substS i k = tokensToMSO toks := by
  unfold tokensToMSO
  cases h : tokensToMSOAux toks [] with
  | nil => rfl
  | cons ψ _ => exact (subst_tokensToMSOAux toks [] (by simp) ψ (by simp [h])).2.2.2 i k

/-- `substV` fixes `qs.foldr applyQuant (tokensToMSO toks)` for any prefix `qs`? Wait:
`substV i i` fixes any formula built only from `.const` atoms! We prove this directly. -/
private theorem substV_applyQuant_self (q : PrenexQuant) {ψ : MSOFormula}
    (hψ : ∀ i k, ψ.substV i k = ψ) :
    ∀ i k, (applyQuant q ψ).substV i k = applyQuant q ψ := by
  intro i k
  cases h1 : q.isSet <;> cases h2 : q.isUniversal
  · simp only [applyQuant, h1, h2,     substV_existsV]
    split_ifs <;> simp [hψ]
  · simp only [applyQuant, h1, h2, forallV_eq,     substV_neg, substV_existsV]
    split_ifs <;> simp [hψ]
  · simp only [applyQuant, h1, h2,     substV_existsS, hψ]
  · simp only [applyQuant, h1, h2, forallS_eq,     substV_neg, substV_existsS, hψ]

private theorem substS_applyQuant_self (q : PrenexQuant) {ψ : MSOFormula}
    (hψ : ∀ i k, ψ.substS i k = ψ) :
    ∀ i k, (applyQuant q ψ).substS i k = applyQuant q ψ := by
  intro i k
  cases h1 : q.isSet <;> cases h2 : q.isUniversal
  · simp only [applyQuant, h1, h2,     substS_existsV, hψ]
  · simp only [applyQuant, h1, h2, forallV_eq,     substS_neg, substS_existsV, hψ]
  · simp only [applyQuant, h1, h2,     substS_existsS]
    split_ifs <;> simp [hψ]
  · simp only [applyQuant, h1, h2, forallS_eq,     substS_neg, substS_existsS]
    split_ifs <;> simp [hψ]

private theorem substV_foldr_applyQuant (qs : List PrenexQuant) (toks : List QFreeToken) :
    ∀ i k, (qs.foldr applyQuant (tokensToMSO toks)).substV i k =
      qs.foldr applyQuant (tokensToMSO toks) := by
  induction qs with
  | nil => exact substV_tokensToMSO toks
  | cons q qs ih => exact substV_applyQuant_self q ih

private theorem substS_foldr_applyQuant (qs : List PrenexQuant) (toks : List QFreeToken) :
    ∀ i k, (qs.foldr applyQuant (tokensToMSO toks)).substS i k =
      qs.foldr applyQuant (tokensToMSO toks) := by
  induction qs with
  | nil => exact substS_tokensToMSO toks
  | cons q qs ih => exact substS_applyQuant_self q ih

/-- Exact FO quantifier count of `φ.toMSO`. -/
theorem foQuantifiers_toMSO (φ : PrenexMSO) : φ.toMSO.foQuantifiers = φ.foCount := by
  unfold toMSO foCount
  induction φ.quantifiers with
  | nil => exact foQuantifiers_tokensToMSO φ.matrix
  | cons q qs ih =>
    simp only [List.foldr_cons, List.countP_cons, applyQuant]
    cases h1 : q.isSet <;> cases h2 : q.isUniversal <;>
      simp [forallV_eq, forallS_eq, foQuantifiers, ih, Nat.add_comm]

/-- Exact MSO quantifier count of `φ.toMSO`. -/
theorem msoQuantifiers_toMSO (φ : PrenexMSO) : φ.toMSO.msoQuantifiers = φ.msoCount := by
  unfold toMSO msoCount
  induction φ.quantifiers with
  | nil => exact msoQuantifiers_tokensToMSO φ.matrix
  | cons q qs ih =>
    simp only [List.foldr_cons, List.countP_cons, applyQuant]
    cases h1 : q.isSet <;> cases h2 : q.isUniversal <;>
      simp [forallV_eq, forallS_eq, msoQuantifiers, ih, Nat.add_comm]

/-- Every formula produced by `tokensToMSOAux` from an FO stack is FO. -/
private theorem isFO_tokensToMSOAux (toks : List QFreeToken) (stk : List MSOFormula)
    (hstk : ∀ ψ ∈ stk, ψ.IsFO) :
    ∀ ψ ∈ tokensToMSOAux toks stk, ψ.IsFO := by
  induction toks generalizing stk with
  | nil => exact hstk
  | cons t ts ih =>
    apply ih
    intro ψ hψ
    cases htag : t.tag with
    | zero =>
      simp only [htag, List.mem_cons] at hψ
      rcases hψ with rfl | hm
      · trivial
      · exact hstk ψ hm
    | succ n =>
      cases n with
      | zero =>
        simp only [htag, List.mem_cons] at hψ
        rcases hψ with rfl | hm
        · trivial
        · exact hstk ψ hm
      | succ n =>
        cases n with
        | zero =>
          simp only [htag, List.mem_cons] at hψ
          rcases hψ with rfl | hm
          · trivial
          · exact hstk ψ hm
        | succ n =>
          cases n with
          | zero =>
            cases stk with
            | nil => simp [htag] at hψ
            | cons b₂ rest =>
              cases rest with
              | nil => exact hstk ψ (by simpa [htag] using hψ)
              | cons b₁ rest' =>
                simp only [htag, List.mem_cons] at hψ
                rcases hψ with rfl | hm
                · exact ⟨hstk b₁ (by simp), hstk b₂ (by simp)⟩
                · exact hstk ψ (by simp [hm])
          | succ n =>
            cases n with
            | zero =>
              cases stk with
              | nil => simp [htag] at hψ
              | cons b rest =>
                simp only [htag, List.mem_cons] at hψ
                rcases hψ with rfl | hm
                · exact hstk b (by simp)
                · exact hstk ψ (by simp [hm])
            | succ _ =>
              simp only [htag, List.mem_cons] at hψ
              rcases hψ with rfl | hm
              · simp [bot_eq, top_eq, isFO_or]
              · exact hstk ψ hm

/-- `tokensToMSO` is always FO. -/
theorem isFO_tokensToMSO (toks : List QFreeToken) : (tokensToMSO toks).IsFO := by
  unfold tokensToMSO
  cases h : tokensToMSOAux toks [] with
  | nil => simp [bot_eq, top_eq, isFO_or]
  | cons ψ _ => exact isFO_tokensToMSOAux toks [] (by simp) ψ (by simp [h])

/-- `φ.toMSO` is FO whenever `φ.isFO = true`. -/
theorem isFO_toMSO (φ : PrenexMSO) (h : φ.isFO = true) : φ.toMSO.IsFO := by
  unfold toMSO
  unfold isFO at h
  generalize φ.quantifiers = qs at h ⊢
  induction qs with
  | nil => exact isFO_tokensToMSO φ.matrix
  | cons q qs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have hq : q.isSet = false := by simpa using h.1
    simp only [List.foldr_cons, applyQuant, hq]
    cases q.isUniversal <;> simpa [forallV_eq, isFO_or] using ih h.2

/-! ### Executable Matrix Evaluation and Flat Carry-Accumulator Model Checking -/

/-- Domain size of a quantifier over a graph of `N` distinct vertices (`N` for FO,
`2^N` for MSO). -/
@[expose] def domSize (N : ℕ) (q : PrenexQuant) : ℕ :=
  if q.isSet then 2 ^ N else N

/-- Total number of brute-force assignments for a quantifier list over `N` vertices. -/
@[expose] def totalRounds (N : ℕ) (qs : List PrenexQuant) : ℕ :=
  qs.foldl (fun acc q => acc * domSize N q) 1

theorem totalRounds_nil (N : ℕ) : totalRounds N [] = 1 := rfl

theorem totalRounds_cons (N : ℕ) (q : PrenexQuant) (qs : List PrenexQuant) :
    totalRounds N (q :: qs) = domSize N q * totalRounds N qs := by
  unfold totalRounds
  suffices ∀ (a : ℕ) (l : List PrenexQuant),
      l.foldl (fun acc x => acc * domSize N x) a =
        a * l.foldl (fun acc x => acc * domSize N x) 1 by
    simpa [List.foldl_cons, one_mul] using this (domSize N q) qs
  intro a l
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (a * domSize N x), ih (domSize N x), Nat.mul_assoc]

theorem totalRounds_pos {N : ℕ} (hN : 1 ≤ N) (qs : List PrenexQuant) :
    1 ≤ totalRounds N qs := by
  induction qs with
  | nil => simp [totalRounds_nil]
  | cons q qs ih =>
    rw [totalRounds_cons]
    have hd : 1 ≤ domSize N q := by
      unfold domSize; split_ifs
      · exact Nat.one_le_two_pow
      · exact hN
    exact Nat.mul_pos hd ih

/-- Exact product formula for `totalRounds`: `N ^ foCount * 2 ^ (N * msoCount)`. -/
theorem totalRounds_eq (N : ℕ) (qs : List PrenexQuant) :
    totalRounds N qs = N ^ (qs.countP fun q => !q.isSet) *
      2 ^ (N * qs.countP fun q => q.isSet) := by
  induction qs with
  | nil => simp [totalRounds_nil]
  | cons q qs ih =>
    rw [totalRounds_cons, ih]
    simp only [List.countP_cons, domSize]
    cases q.isSet <;> simp [pow_succ, Nat.mul_add, pow_add] <;> ring

/-- Association-list lookup returning the first matching entry. -/
@[expose] def assocLookup (env : List (ℕ × ℕ)) (i : ℕ) : Option ℕ :=
  (env.find? fun p => p.1 == i).map Prod.snd

/-- Build vertex and set environments `(vEnv, sEnv)` from innermost-first `(qs, ds)`,
pushing outer quantifiers first so inner quantifiers shadow outer ones on repeated indices. -/
@[expose] def buildEnvs (qs : List PrenexQuant) (ds : List ℕ) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
  (qs.zip ds).reverse.foldl
    (fun envs p =>
      if p.1.isSet then (envs.1, (p.1.idx, p.2) :: envs.2)
      else ((p.1.idx, p.2) :: envs.1, envs.2))
    ([], [])

/-- Single-token step of the RPN matrix evaluator.
`vEnv` maps vertex-variable indices to positions `< V.length`; `sEnv` maps set-variable indices
to bitmasks over `V`. -/
@[expose] def evalTokenStep (G : Graph) (V : List ℕ) (vEnv sEnv : List (ℕ × ℕ))
    (stk : List Bool) (t : QFreeToken) : List Bool :=
  match t.tag with
  | 0 =>
    (match assocLookup vEnv t.arg1, assocLookup sEnv t.arg2 with
      | some vIdx, some mask => mask.testBit (min vIdx V.length)
      | _, _ => false) :: stk
  | 1 =>
    (match assocLookup vEnv t.arg1, assocLookup vEnv t.arg2 with
      | some v₁, some v₂ => v₁ == v₂
      | _, _ => false) :: stk
  | 2 =>
    (match assocLookup vEnv t.arg1, assocLookup vEnv t.arg2 with
      | some v₁, some v₂ => G.adjBool (V.getD v₁ 0) (V.getD v₂ 0)
      | _, _ => false) :: stk
  | 3 =>
    match stk with
    | b₂ :: b₁ :: rest => (b₁ || b₂) :: rest
    | _ => stk
  | 4 =>
    match stk with
    | b :: rest => (!b) :: rest
    | _ => stk
  | _ => false :: stk

/-- Executable RPN evaluation of a quantifier-free token list. -/
@[expose] def evalTokens (G : Graph) (V : List ℕ) (vEnv sEnv : List (ℕ × ℕ))
    (toks : List QFreeToken) : Bool :=
  (toks.foldl (evalTokenStep G V vEnv sEnv) []).headD false

/-- Recursive specification of the flat carry-accumulator step on innermost-first `qs`. -/
@[expose] def carryStep (N : ℕ) : List PrenexQuant → Bool → List ℕ → List Bool →
    List ℕ × List Bool × Bool
  | [], val, _, _ => ([], [], val)
  | q :: qs', val, d :: ds', a :: accs' =>
    let newAcc := if d == 0 then val else if q.isUniversal then a && val else a || val
    if d + 1 < domSize N q then
      ((d + 1) :: ds', newAcc :: accs', false)
    else
      let r := carryStep N qs' newAcc ds' accs'
      (0 :: r.1, false :: r.2.1, r.2.2)
  | _ :: _, _, _, _ => ([], [], false)

/-- Single flat step of the carry-accumulator loop for `qs` (innermost first) and matrix `toks`. -/
@[expose] def flatEvalStep (G : Graph) (V : List ℕ) (qs : List PrenexQuant) (toks : List QFreeToken)
    (st : List ℕ × List Bool × Bool) : List ℕ × List Bool × Bool :=
  let envs := buildEnvs qs st.1
  let val := evalTokens G V envs.1 envs.2 toks
  carryStep V.length qs val st.1 st.2.1

/-- Empty-graph evaluation (`V = []`) of a prenex sentence: `∃ x` is `false`, `∀ x` is `true`,
and set quantifiers bind `∅` (`mask = 0`). -/
@[expose] def evalEmpty (G : Graph) (φ : PrenexMSO) : Bool :=
  match φ.quantifiers.find? fun q => !q.isSet with
  | some q => q.isUniversal
  | none => evalTokens G [] [] (φ.quantifiers.reverse.map fun q => (q.idx, 0)) φ.matrix

/-- Executable brute-force FO/MSO model checker for a `PrenexMSO` sentence on a `Graph`. -/
@[expose] def evalPrenex (G : Graph) (φ : PrenexMSO) : Bool :=
  let V := G.distinctVertices
  if V.isEmpty then
    evalEmpty G φ
  else
    let qs := φ.quantifiers.reverse
    let init : List ℕ × List Bool × Bool :=
      (List.replicate qs.length 0, List.replicate qs.length false, false)
    ((flatEvalStep G V qs φ.matrix)^[totalRounds V.length qs] init).2.2

@[simp] theorem domSize_mk (N : ℕ) (isSet isU : Bool) (idx : ℕ) :
    domSize N ⟨isSet, isU, idx⟩ = if isSet then 2 ^ N else N := rfl
theorem domSize_eq_ite (N : ℕ) (q : PrenexQuant) :
    domSize N q = if q.isSet then 2 ^ N else N := rfl
theorem assocLookup_eq (env : List (ℕ × ℕ)) (i : ℕ) :
    assocLookup env i = (env.find? fun p => p.1 == i).map Prod.snd := rfl
theorem buildEnvs_eq (qs : List PrenexQuant) (ds : List ℕ) :
    buildEnvs qs ds = (qs.zip ds).reverse.foldl
      (fun envs p => if p.1.isSet then (envs.1, (p.1.idx, p.2) :: envs.2)
        else ((p.1.idx, p.2) :: envs.1, envs.2)) ([], []) := rfl
theorem evalTokenStep_eq (G : Graph) (V : List ℕ) (vEnv sEnv : List (ℕ × ℕ))
    (stk : List Bool) (t : QFreeToken) :
    evalTokenStep G V vEnv sEnv stk t =
      match t.tag with
      | 0 => (match assocLookup vEnv t.arg1, assocLookup sEnv t.arg2 with
          | some vIdx, some mask => mask.testBit (min vIdx V.length) | _, _ => false) :: stk
      | 1 => (match assocLookup vEnv t.arg1, assocLookup vEnv t.arg2 with
          | some v₁, some v₂ => v₁ == v₂ | _, _ => false) :: stk
      | 2 => (match assocLookup vEnv t.arg1, assocLookup vEnv t.arg2 with
          | some v₁, some v₂ => G.adjBool (V.getD v₁ 0) (V.getD v₂ 0) | _, _ => false) :: stk
      | 3 => match stk with | b₂ :: b₁ :: rest => (b₁ || b₂) :: rest | _ => stk
      | 4 => match stk with | b :: rest => (!b) :: rest | _ => stk
      | _ => false :: stk := rfl
@[simp] theorem carryStep_nil (N : ℕ) (val : Bool) (ds : List ℕ) (accs : List Bool) :
    carryStep N [] val ds accs = ([], [], val) := rfl
@[simp] theorem carryStep_cons (N : ℕ) (q : PrenexQuant) (qs' : List PrenexQuant)
    (val : Bool) (d : ℕ) (ds' : List ℕ) (a : Bool) (accs' : List Bool) :
    carryStep N (q :: qs') val (d :: ds') (a :: accs') =
      let newAcc := if d == 0 then val else if q.isUniversal then a && val else a || val
      if d + 1 < domSize N q then ((d + 1) :: ds', newAcc :: accs', false)
      else let r := carryStep N qs' newAcc ds' accs'; (0 :: r.1, false :: r.2.1, r.2.2) := rfl
theorem flatEvalStep_eq (G : Graph) (V : List ℕ) (qs : List PrenexQuant) (toks : List QFreeToken)
    (st : List ℕ × List Bool × Bool) :
    flatEvalStep G V qs toks st =
      let envs := buildEnvs qs st.1
      carryStep V.length qs (evalTokens G V envs.1 envs.2 toks) st.1 st.2.1 := rfl
theorem evalEmpty_eq (G : Graph) (φ : PrenexMSO) :
    evalEmpty G φ = match φ.quantifiers.find? fun q => !q.isSet with
      | some q => q.isUniversal
      | none => evalTokens G [] [] (φ.quantifiers.reverse.map fun q => (q.idx, 0)) φ.matrix := rfl
theorem evalPrenex_eq (G : Graph) (φ : PrenexMSO) :
    evalPrenex G φ = let V := G.distinctVertices; if V.isEmpty then evalEmpty G φ else
      let qs := φ.quantifiers.reverse
      let init := (List.replicate qs.length 0, List.replicate qs.length false, false)
      ((flatEvalStep G V qs φ.matrix)^[totalRounds V.length qs] init).2.2 := rfl

/-! ### Semantic Correctness of `evalPrenex` -/

/-- Triplet induced by `G` with vertex labeling from `vEnv` (storing positions in
`G.distinctVertices`) and set coloring from `sEnv` (storing bitmasks over `G.distinctVertices`). -/
private noncomputable def envTriplet (G : Graph) (vEnv sEnv : List (ℕ × ℕ)) :
    Triplet {v // v ∈ G.vertices} where
  graph := G.induced
  label i :=
    match assocLookup vEnv i with
    | some idx =>
      if h : idx < G.distinctVertices.length then
        some ⟨G.distinctVertices[idx]'h, G.mem_distinctVertices.mp (List.getElem_mem h)⟩
      else none
    | none => none
  color j :=
    match assocLookup sEnv j with
    | some mask =>
      some {x | ∃ idx : ℕ, ∃ h : idx < G.distinctVertices.length,
        G.distinctVertices[idx]'h = x.1 ∧ mask.testBit idx}
    | none => none

private theorem envTriplet_updateLabel (G : Graph) (vEnv sEnv : List (ℕ × ℕ))
    {idx : ℕ} (hidx : idx < G.distinctVertices.length) (i : ℕ) :
    envTriplet G ((i, idx) :: vEnv) sEnv =
      (envTriplet G vEnv sEnv).updateLabel i
        ⟨G.distinctVertices[idx]'hidx, G.mem_distinctVertices.mp (List.getElem_mem hidx)⟩ := by
  apply Triplet.ext
  · rfl
  · funext k
    simp only [envTriplet, Triplet.updateLabel_label,
      assocLookup]
    by_cases hki : k = i
    · subst hki; simp [hidx]
    · have hne : (i == k) = false := by simp [beq_eq_false_iff_ne, Ne.symm hki]
      simp [hne, Function.update_of_ne hki]
  · rfl

private theorem envTriplet_updateColor (G : Graph) (vEnv sEnv : List (ℕ × ℕ))
    (mask : ℕ) (j : ℕ) :
    envTriplet G vEnv ((j, mask) :: sEnv) =
      (envTriplet G vEnv sEnv).updateColor j
        {x | ∃ idx : ℕ, ∃ h : idx < G.distinctVertices.length,
          G.distinctVertices[idx]'h = x.1 ∧ mask.testBit idx} := by
  apply Triplet.ext
  · rfl
  · rfl
  · funext k
    simp only [envTriplet,       Triplet.updateColor_color, assocLookup]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : (j == k) = false := by simp [beq_eq_false_iff_ne, Ne.symm hkj]
      simp [hne, Function.update_of_ne hkj]

private theorem evalTokenStep_models (G : Graph) (vEnv sEnv : List (ℕ × ℕ))
    (hV : ∀ i idx, assocLookup vEnv i = some idx → idx < G.distinctVertices.length)
    (toks : List QFreeToken) (bstk : List Bool) (fstk : List MSOFormula)
    (hlen : bstk.length = fstk.length)
    (hinv : ∀ r (hr : r < bstk.length),
      bstk[r]'hr = true ↔ Models (envTriplet G vEnv sEnv) (fstk[r]'(hlen ▸ hr))) :
    let b' := toks.foldl (evalTokenStep G G.distinctVertices vEnv sEnv) bstk
    let f' := tokensToMSOAux toks fstk
    ∃ hlen' : b'.length = f'.length,
      ∀ r (hr : r < b'.length),
        b'[r]'hr = true ↔
          Models (envTriplet G vEnv sEnv) (f'[r]'(hlen' ▸ hr)) := by
  induction toks generalizing bstk fstk with
  | nil => exact ⟨hlen, hinv⟩
  | cons t ts ih =>
    let f1 : List MSOFormula := tokensToMSOAux [t] fstk
    have hstep :
        ∃ hlen1 : (evalTokenStep G G.distinctVertices vEnv sEnv bstk t).length = f1.length,
          ∀ r (hr : r < (evalTokenStep G G.distinctVertices vEnv sEnv bstk t).length),
            (evalTokenStep G G.distinctVertices vEnv sEnv bstk t)[r]'hr = true ↔
              Models (envTriplet G vEnv sEnv) (f1[r]'(hlen1 ▸ hr)) := by
      have hcons : ∀ (b : Bool) (φ : MSOFormula),
          (b = true ↔ Models (envTriplet G vEnv sEnv) φ) →
          ∃ hlen1 : (b :: bstk).length = (φ :: fstk).length,
            ∀ r (hr : r < (b :: bstk).length),
              (b :: bstk)[r]'hr = true ↔
                Models (envTriplet G vEnv sEnv) ((φ :: fstk)[r]'(hlen1 ▸ hr)) := by
        intro b φ hb
        refine ⟨by simp [hlen], fun r hr => ?_⟩
        cases r with
        | zero => simpa using hb
        | succ r => exact hinv r (by simpa using hr)
      cases htag : t.tag with
      | zero =>
        simp only [evalTokenStep, f1, tokensToMSOAux, List.foldl_cons, List.foldl_nil, htag]
        apply hcons
        simp only [Models, envTriplet]
        cases h1 : assocLookup vEnv t.arg1 with
        | none => simp
        | some vIdx =>
          have hvlt := hV t.arg1 vIdx h1
          cases h2 : assocLookup sEnv t.arg2 with
          | none => simp [hvlt]
          | some mask =>
            simp only [hvlt, dite_true, Option.some.injEq, Nat.min_eq_left hvlt.le]
            constructor
            · intro hbit
              exact ⟨_, _, rfl, rfl, vIdx, hvlt, rfl, hbit⟩
            · rintro ⟨_, _, rfl, rfl, idx, hlt, heq, hbit⟩
              have hidx : idx = vIdx :=
                (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp heq
              rwa [← hidx]
      | succ n =>
        cases n with
        | zero =>
          simp only [evalTokenStep, f1, tokensToMSOAux, List.foldl_cons, List.foldl_nil, htag]
          apply hcons
          simp only [Models, envTriplet]
          cases h1 : assocLookup vEnv t.arg1 with
          | none => simp
          | some v₁ =>
            have hv1 := hV t.arg1 v₁ h1
            cases h2 : assocLookup vEnv t.arg2 with
            | none => simp [hv1]
            | some v₂ =>
              have hv2 := hV t.arg2 v₂ h2
              simp only [hv1, hv2, dite_true, Option.some.injEq, beq_iff_eq]
              constructor
              · rintro rfl; exact ⟨_, _, rfl, rfl, rfl⟩
              · rintro ⟨_, _, rfl, rfl, h⟩
                exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp
                  (congrArg Subtype.val h)
        | succ n =>
          cases n with
          | zero =>
            simp only [evalTokenStep, f1, tokensToMSOAux, List.foldl_cons, List.foldl_nil, htag]
            apply hcons
            simp only [Models, envTriplet]
            cases h1 : assocLookup vEnv t.arg1 with
            | none => simp
            | some v₁ =>
              have hv1 := hV t.arg1 v₁ h1
              cases h2 : assocLookup vEnv t.arg2 with
              | none => simp [hv1]
              | some v₂ =>
                have hv2 := hV t.arg2 v₂ h2
                simp only [hv1, hv2, dite_true, Option.some.injEq,
                  Graph.induced_adj, List.getD, List.getElem?_eq_getElem hv1,
                  List.getElem?_eq_getElem hv2, Option.getD_some]
                constructor
                · intro h; exact ⟨_, _, rfl, rfl, (Graph.adjBool_eq_true_iff _ _ _).mp h⟩
                · rintro ⟨_, _, rfl, rfl, h⟩; exact (Graph.adjBool_eq_true_iff _ _ _).mpr h
          | succ n =>
            cases n with
            | zero =>
              simp only [evalTokenStep, f1, tokensToMSOAux, List.foldl_cons, List.foldl_nil, htag]
              cases bstk with
              | nil =>
                cases fstk with
                | nil => exact ⟨rfl, fun r hr => (Nat.not_lt_zero r hr).elim⟩
                | cons _ _ => simp at hlen
              | cons b₂ bs =>
                cases fstk with
                | nil => simp at hlen
                | cons f₂ fs =>
                  cases bs with
                  | nil =>
                    cases fs with
                    | nil => exact ⟨hlen, hinv⟩
                    | cons _ _ => simp at hlen
                  | cons b₁ bs' =>
                    cases fs with
                    | nil => simp at hlen
                    | cons f₁ fs' =>
                      refine ⟨by simpa using hlen, fun r hr => ?_⟩
                      cases r with
                      | zero =>
                        have h1 := hinv 1 (by simp)
                        have h2 := hinv 0 (by simp)
                        simp only [List.getElem_cons_zero, List.getElem_cons_succ,
                          Bool.or_eq_true, models_or] at h1 h2 ⊢
                        exact or_congr h1 h2
                      | succ r =>
                        exact hinv (r + 2) (by simpa using hr)
            | succ n =>
              cases n with
              | zero =>
                simp only [evalTokenStep, f1, tokensToMSOAux, List.foldl_cons, List.foldl_nil, htag]
                cases bstk with
                | nil =>
                  cases fstk with
                  | nil => exact ⟨rfl, fun r hr => (Nat.not_lt_zero r hr).elim⟩
                  | cons _ _ => simp at hlen
                | cons b bs =>
                  cases fstk with
                  | nil => simp at hlen
                  | cons f fs =>
                    refine ⟨by simpa using hlen, fun r hr => ?_⟩
                    cases r with
                    | zero =>
                      have h0 := hinv 0 (by simp)
                      simp only [List.getElem_cons_zero, Bool.not_eq_true',
                        models_neg] at h0 ⊢
                      cases b <;> simpa using h0
                    | succ r => exact hinv (r + 1) (by simpa using hr)
              | succ _ =>
                simp only [evalTokenStep, f1, tokensToMSOAux, List.foldl_cons, List.foldl_nil, htag]
                apply hcons
                simp
    obtain ⟨hlen1, hinv1⟩ := hstep
    exact ih _ f1 hlen1 hinv1

/-- Semantic equivalence of `evalTokens` on valid vertex-index environments. -/
private theorem evalTokens_eq_true_iff (G : Graph) (vEnv sEnv : List (ℕ × ℕ))
    (hV : ∀ i idx, assocLookup vEnv i = some idx → idx < G.distinctVertices.length)
    (toks : List QFreeToken) :
    evalTokens G G.distinctVertices vEnv sEnv toks = true ↔
      Models (envTriplet G vEnv sEnv) (tokensToMSO toks) := by
  have ⟨hlen', hinv'⟩ := evalTokenStep_models G vEnv sEnv hV toks [] [] rfl (by simp)
  unfold evalTokens tokensToMSO
  cases hb : toks.foldl (evalTokenStep G G.distinctVertices vEnv sEnv) [] with
  | nil =>
    have hf : tokensToMSOAux toks [] = [] :=
      List.eq_nil_of_length_eq_zero (by rw [← hlen', hb]; rfl)
    simp [hf]
  | cons b bs =>
    cases hf : tokensToMSOAux toks [] with
    | nil => rw [hb, hf] at hlen'; simp at hlen'
    | cons φ φs =>
      have h0 := hinv' 0 (by simp [hb])
      simpa [hb, hf] using h0

/-- Pure specification of `evalPrenex` over innermost-first quantifier list `qs`. -/
private def evalSpec (N : ℕ) : List PrenexQuant → (List ℕ → Bool) → Bool
  | [], f => f []
  | q :: qs', f =>
    evalSpec N qs' fun ds' =>
      if q.isUniversal then (List.range (domSize N q)).all fun d => f (d :: ds')
      else (List.range (domSize N q)).any fun d => f (d :: ds')

/-- Key accumulator lemma: running `domSize N q` steps of a carry-step on
`(0 :: ds', false :: accs')` completes level `q` and executes one carry into `(qs', ds', accs')`. -/
private theorem carryStep_iterate_dom {N : ℕ} (_hN : 1 ≤ N) (q : PrenexQuant)
    (qs' : List PrenexQuant) (f : List ℕ → Bool) (ds' : List ℕ) (accs' : List Bool)
    (step : List ℕ × List Bool × Bool → List ℕ × List Bool × Bool)
    (hstep : ∀ st, step st = carryStep N (q :: qs') (f st.1) st.1 st.2.1) :
    ∀ (k : ℕ), k < domSize N q →
      step^[k] (0 :: ds', false :: accs', false) =
        (k :: ds',
          ((List.range k).foldl
            (fun acc d =>
              if d == 0 then f (d :: ds')
              else if q.isUniversal then acc && f (d :: ds') else acc || f (d :: ds'))
            false) :: accs',
          false) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), hstep]
    simp only [carryStep, hk, ite_true, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]

private theorem carryStep_foldl_eq (isU : Bool) (g : ℕ → Bool) :
    ∀ (m : ℕ), 1 ≤ m →
      (List.range m).foldl
        (fun acc d => if d == 0 then g d else if isU then acc && g d else acc || g d) false =
      if isU then (List.range m).all g else (List.range m).any g := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
        List.foldl_nil, beq_self_eq_true, ite_true, List.all_cons, List.all_nil, Bool.and_true,
        List.any_cons, List.any_nil, Bool.or_false]
      cases isU <;> rfl
    | succ m' =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega)]
      simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      cases isU <;> simp

private theorem flatEvalStep_iterate_totalRounds {N : ℕ} (hN : 1 ≤ N)
    (qs : List PrenexQuant) (f : List ℕ → Bool)
    (step : List ℕ × List Bool × Bool → List ℕ × List Bool × Bool)
    (hstep : ∀ st, step st = carryStep N qs (f st.1) st.1 st.2.1) :
    ∀ (r0 : Bool),
      step^[totalRounds N qs] (List.replicate qs.length 0, List.replicate qs.length false, r0) =
        (List.replicate qs.length 0, List.replicate qs.length false, evalSpec N qs f) := by
  induction qs generalizing f step with
  | nil =>
    intro r0
    simp [totalRounds_nil, hstep, carryStep, evalSpec]
  | cons q qs' ih =>
    intro r0
    have hdom : 1 ≤ domSize N q := by
      unfold domSize; split_ifs
      · exact Nat.one_le_two_pow
      · exact hN
    let g : List ℕ → Bool := fun ds' =>
      if q.isUniversal then (List.range (domSize N q)).all fun d => f (d :: ds')
      else (List.range (domSize N q)).any fun d => f (d :: ds')
    let step' : List ℕ × List Bool × Bool → List ℕ × List Bool × Bool :=
      fun st => carryStep N qs' (g st.1) st.1 st.2.1
    have hblock : ∀ (ds' : List ℕ) (accs' : List Bool) (r : Bool),
        step^[domSize N q] (0 :: ds', false :: accs', r) =
          let nxt := step' (ds', accs', r)
          (0 :: nxt.1, false :: nxt.2.1, nxt.2.2) := by
      intro ds' accs' r
      have hdm : domSize N q = (domSize N q - 1) + 1 := by omega
      -- Wait: `r` on the first iteration is ignored because `carryStep` ignores `st.2.2`!
      have h1 : ∀ (k : ℕ), k < domSize N q →
          step^[k] (0 :: ds', false :: accs', r) =
            (k :: ds',
              ((List.range k).foldl
                (fun acc d =>
                  if d == 0 then f (d :: ds')
                  else if q.isUniversal then acc && f (d :: ds') else acc || f (d :: ds'))
                false) :: accs',
              if k = 0 then r else false) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Function.iterate_succ_apply', ihk (by omega), hstep]
          simp only [carryStep, hk, ite_true, List.range_succ, List.foldl_append, List.foldl_cons,
            List.foldl_nil, Nat.succ_ne_zero, ite_false]
      rw [hdm, Function.iterate_succ_apply', h1 (domSize N q - 1) (by omega), hstep]
      have hnotlt : ¬ ((domSize N q - 1) + 1 < domSize N q) := by omega
      have heq_fold :
          (if (domSize N q - 1) == 0 then f ((domSize N q - 1) :: ds')
            else if q.isUniversal then
              ((List.range (domSize N q - 1)).foldl
                (fun acc d =>
                  if d == 0 then f (d :: ds')
                  else if q.isUniversal then acc && f (d :: ds') else acc || f (d :: ds'))
                false) && f ((domSize N q - 1) :: ds')
            else
              ((List.range (domSize N q - 1)).foldl
                (fun acc d =>
                  if d == 0 then f (d :: ds')
                  else if q.isUniversal then acc && f (d :: ds') else acc || f (d :: ds'))
                false) || f ((domSize N q - 1) :: ds')) = g ds' := by
        have hcf := carryStep_foldl_eq q.isUniversal (fun d => f (d :: ds')) (domSize N q) hdom
        dsimp only [g]; rw [← hcf]
        conv_rhs => rw [hdm, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [carryStep, hnotlt, ite_false, heq_fold, step']
    rw [totalRounds_cons, Function.iterate_mul]
    have hlift : ∀ (t : ℕ) (ds' : List ℕ) (accs' : List Bool) (r : Bool),
        (step^[domSize N q])^[t] (0 :: ds', false :: accs', r) =
          let nxt := step'^[t] (ds', accs', r)
          (0 :: nxt.1, false :: nxt.2.1, nxt.2.2) := by
      intro t
      induction t with
      | zero => intro ds' accs' r; rfl
      | succ t iht =>
        intro ds' accs' r
        rw [Function.iterate_succ_apply', iht, hblock]
        simp [Function.iterate_succ_apply']
    simp only [List.length_cons, List.replicate_succ]
    rw [hlift (totalRounds N qs'), ih g step' (fun _ => rfl) r0]
    rfl

theorem flatEvalStep_bounds {N : ℕ} (hN : 1 ≤ N)
    (qs : List PrenexQuant) (f : List ℕ → Bool)
    (step : List ℕ × List Bool × Bool → List ℕ × List Bool × Bool)
    (hstep : ∀ st, step st = carryStep N qs (f st.1) st.1 st.2.1) :
    ∀ (k : ℕ) (ds : List ℕ) (accs : List Bool) (r : Bool)
      (hd : ds.length = qs.length) (_ha : accs.length = qs.length),
      (∀ i (hi : i < qs.length), ds[i]'(hd.symm ▸ hi) < domSize N (qs[i]'hi)) →
      let st' := step^[k] (ds, accs, r)
      ∃ h1 : st'.1.length = qs.length, st'.2.1.length = qs.length ∧
        ∀ i (hi : i < qs.length), st'.1[i]'(h1.symm ▸ hi) < domSize N (qs[i]'hi) := by
  have hone : ∀ (ds : List ℕ) (accs : List Bool) (r : Bool)
      (hd : ds.length = qs.length) (_ha : accs.length = qs.length),
      (∀ i (hi : i < qs.length), ds[i]'(hd.symm ▸ hi) < domSize N (qs[i]'hi)) →
      let st' := carryStep N qs (f ds) ds accs
      ∃ h1 : st'.1.length = qs.length, st'.2.1.length = qs.length ∧
        ∀ i (hi : i < qs.length), st'.1[i]'(h1.symm ▸ hi) < domSize N (qs[i]'hi) := by
    clear step hstep
    induction qs generalizing f with
    | nil =>
      intro ds accs r hd ha _
      exact ⟨by simp [carryStep], by simp [carryStep], fun i hi => by simp at hi⟩
    | cons q qs' ih =>
      intro ds accs r hd ha hbd
      cases ds with
      | nil => simp at hd
      | cons d ds' =>
        cases accs with
        | nil => simp at ha
        | cons a accs' =>
          simp only [carryStep]
          by_cases hlt : d + 1 < domSize N q
          · simp only [hlt, ite_true]
            refine ⟨by simpa using hd, by simpa using ha, fun i hi => ?_⟩
            cases i with
            | zero => simpa using hlt
            | succ i => exact hbd (i + 1) hi
          · simp only [hlt, ite_false]
            obtain ⟨h1, h2, h3⟩ := ih
                (fun _ => if d == 0 then f (d :: ds')
                  else if q.isUniversal then a && f (d :: ds') else a || f (d :: ds'))
                ds' accs' false
              (by simpa using hd) (by simpa using ha)
              (fun i hi => hbd (i + 1) (Nat.succ_lt_succ hi))
            have hdom0 : 0 < domSize N q := by
              unfold domSize; split_ifs
              · exact Nat.two_pow_pos N
              · omega
            refine ⟨by simpa using h1, by simpa using h2, fun i hi => ?_⟩
            cases i with
            | zero => simpa using hdom0
            | succ i => exact h3 i (Nat.lt_of_succ_lt_succ hi)
  intro k
  induction k with
  | zero => intro ds accs r hd ha hbd; exact ⟨hd, ha, hbd⟩
  | succ k ihk =>
    intro ds accs r hd ha hbd
    obtain ⟨h1, h2, h3⟩ := ihk ds accs r hd ha hbd
    have hres := hone _ _ false h1 h2 h3
    simpa only [Function.iterate_succ_apply', hstep] using hres

/-- Every subset `S` of `{v // v ∈ G.vertices}` is represented by a bitmask `< 2 ^ V.length`. -/
private theorem exists_bitmask_of_set (G : Graph) (S : Set {v // v ∈ G.vertices}) :
    ∃ mask < 2 ^ G.distinctVertices.length,
      {x : {v // v ∈ G.vertices} |
        ∃ idx : ℕ, ∃ h : idx < G.distinctVertices.length,
          G.distinctVertices[idx]'h = x.1 ∧ mask.testBit idx} = S := by
  classical
  let V := G.distinctVertices
  let mask : ℕ := (List.range V.length).foldl
    (fun m i =>
      if h : i < V.length then
        if (⟨V[i]'h, G.mem_distinctVertices.mp (List.getElem_mem _)⟩ : {v // v ∈ G.vertices}) ∈ S
        then m ||| (1 <<< i) else m
      else m) 0
  have hfold : ∀ (k : ℕ) (hk : k ≤ V.length),
      let mk := (List.range k).foldl
        (fun m i =>
          if h : i < V.length then
            if (⟨V[i]'h, G.mem_distinctVertices.mp (List.getElem_mem _)⟩ :
                {v // v ∈ G.vertices}) ∈ S
            then m ||| (1 <<< i) else m
          else m) 0
      mk < 2 ^ k ∧ ∀ i (hi : i < k),
        mk.testBit i = true ↔
          (⟨V[i]'(hi.trans_le hk), G.mem_distinctVertices.mp (List.getElem_mem _)⟩ :
            {v // v ∈ G.vertices}) ∈ S := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, pow_zero, zero_lt_one, true_and]
      intro i hi; exact (Nat.not_lt_zero i hi).elim
    | succ k ih =>
      obtain ⟨hmk_lt, hmk_bit⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set mk := (List.range k).foldl _ 0
      have hklt : k < V.length := by omega
      simp only [hklt, dite_true]
      split_ifs with hmem
      · refine ⟨?_, fun i hi => ?_⟩
        · have h1 : (1 <<< k) < 2 ^ (k + 1) := by
            rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
          have h2 : mk < 2 ^ (k + 1) := hmk_lt.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
          exact Nat.or_lt_two_pow h2 h1
        · by_cases hik : i = k
          · subst hik
            simp [Nat.testBit_or, Nat.testBit_shiftLeft, hmem]
          · have hilt : i < k := by omega
            have hsh : (1 <<< k).testBit i = false := by
              simp [Nat.testBit_shiftLeft, show ¬ (k ≤ i) by omega]
            simp only [Nat.testBit_or, hsh, Bool.or_false]
            exact hmk_bit i hilt
      · refine ⟨hmk_lt.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)), fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik
          rw [Nat.testBit_lt_two_pow hmk_lt]
          simp [hmem]
        · exact hmk_bit i (by omega)
  obtain ⟨hmlt, hmbit⟩ := hfold V.length le_rfl
  refine ⟨mask, hmlt, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨idx, hidx, heq, hbit⟩
    have hmem := (hmbit idx hidx).mp hbit
    have hx : x = ⟨V[idx]'hidx, G.mem_distinctVertices.mp (List.getElem_mem _)⟩ :=
      Subtype.ext heq.symm
    rwa [hx]
  · intro hx
    have hxV : x.1 ∈ V := G.mem_distinctVertices.mpr x.2
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hxV
    refine ⟨idx, hidx, heq, (hmbit idx hidx).mpr ?_⟩
    have : (⟨V[idx]'hidx, G.mem_distinctVertices.mp (List.getElem_mem _)⟩ :
        {v // v ∈ G.vertices}) = x := Subtype.ext heq
    rwa [this]

private theorem buildEnvs_cons (vEnv sEnv : List (ℕ × ℕ)) (q : PrenexQuant)
    (qs' : List PrenexQuant) (d : ℕ) (ds' : List ℕ) :
    let step := fun (e : List (ℕ × ℕ) × List (ℕ × ℕ)) (p : PrenexQuant × ℕ) =>
      if p.1.isSet then (e.1, (p.1.idx, p.2) :: e.2) else ((p.1.idx, p.2) :: e.1, e.2)
    ((q :: qs').zip (d :: ds')).reverse.foldl step (vEnv, sEnv) =
      step ((qs'.zip ds').reverse.foldl step (vEnv, sEnv)) (q, d) := by
  simp [List.zip_cons_cons, List.reverse_cons, List.foldl_append]

private theorem evalSpec_models_gen (G : Graph) (_hVpos : 1 ≤ G.distinctVertices.length) :
    ∀ (qsRev : List PrenexQuant) (ψ : MSOFormula)
      (g : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool),
      (∀ i k, ψ.substV i k = ψ) →
      (∀ i k, ψ.substS i k = ψ) →
      (∀ vE sE, (∀ i idx, assocLookup vE i = some idx → idx < G.distinctVertices.length) →
        (g vE sE = true ↔ Models (envTriplet G vE sE) ψ)) →
      ∀ (vEnv sEnv : List (ℕ × ℕ)),
        (∀ i idx, assocLookup vEnv i = some idx → idx < G.distinctVertices.length) →
        (evalSpec G.distinctVertices.length qsRev
          (fun ds =>
            let envs := (qsRev.zip ds).reverse.foldl
              (fun (e : List (ℕ × ℕ) × List (ℕ × ℕ)) p =>
                if p.1.isSet then (e.1, (p.1.idx, p.2) :: e.2)
                else ((p.1.idx, p.2) :: e.1, e.2))
              (vEnv, sEnv)
            g envs.1 envs.2) = true ↔
          Models (envTriplet G vEnv sEnv)
            (qsRev.reverse.foldr applyQuant ψ)) := by
  intro qsRev
  induction qsRev with
  | nil =>
    intro ψ g _ _ hg vEnv sEnv hV
    simpa [evalSpec] using hg vEnv sEnv hV
  | cons q qs' ih =>
    intro ψ g hsubV hsubS hg vEnv sEnv hV
    have hfold_rev :
        (q :: qs').reverse.foldr applyQuant ψ = qs'.reverse.foldr applyQuant (applyQuant q ψ) := by
      simp [List.reverse_cons, List.foldr_append]
    rw [hfold_rev]
    let gNext : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool := fun vE sE =>
      if q.isUniversal then
        (List.range (domSize G.distinctVertices.length q)).all fun d =>
          if q.isSet then g vE ((q.idx, d) :: sE) else g ((q.idx, d) :: vE) sE
      else
        (List.range (domSize G.distinctVertices.length q)).any fun d =>
          if q.isSet then g vE ((q.idx, d) :: sE) else g ((q.idx, d) :: vE) sE
    have hEqFun : ∀ ds',
        (if q.isUniversal then
          (List.range (domSize G.distinctVertices.length q)).all fun d =>
            let envs := ((q :: qs').zip (d :: ds')).reverse.foldl
              (fun (e : List (ℕ × ℕ) × List (ℕ × ℕ)) p =>
                if p.1.isSet then (e.1, (p.1.idx, p.2) :: e.2)
                else ((p.1.idx, p.2) :: e.1, e.2))
              (vEnv, sEnv)
            g envs.1 envs.2
        else
          (List.range (domSize G.distinctVertices.length q)).any fun d =>
            let envs := ((q :: qs').zip (d :: ds')).reverse.foldl
              (fun (e : List (ℕ × ℕ) × List (ℕ × ℕ)) p =>
                if p.1.isSet then (e.1, (p.1.idx, p.2) :: e.2)
                else ((p.1.idx, p.2) :: e.1, e.2))
              (vEnv, sEnv)
            g envs.1 envs.2) =
        (let envs := (qs'.zip ds').reverse.foldl
            (fun (e : List (ℕ × ℕ) × List (ℕ × ℕ)) p =>
              if p.1.isSet then (e.1, (p.1.idx, p.2) :: e.2)
              else ((p.1.idx, p.2) :: e.1, e.2))
            (vEnv, sEnv);
          gNext envs.1 envs.2) := by
      intro ds'
      cases hu : q.isUniversal <;> cases hs : q.isSet <;>
        simp [gNext, hu, hs, List.zip_cons_cons, List.reverse_cons, List.foldl_append]
    simp only [evalSpec, hEqFun]
    refine ih (applyQuant q ψ) gNext
      (substV_applyQuant_self q hsubV) (substS_applyQuant_self q hsubS) ?_ vEnv sEnv hV
    intro vE sE hvE
    have hvalid_cons : ∀ (d : ℕ), d < G.distinctVertices.length →
        ∀ i idx, assocLookup ((q.idx, d) :: vE) i = some idx → idx < G.distinctVertices.length := by
      intro d hd i idx hlu
      by_cases hi : i = q.idx
      · subst hi; simp [assocLookup] at hlu; omega
      · have hne : (q.idx == i) = false := by simp [beq_eq_false_iff_ne, Ne.symm hi]
        simp only [assocLookup, List.find?_cons, hne] at hlu
        exact hvE i idx hlu
    simp only [gNext, applyQuant, domSize]
    cases hset : q.isSet <;> cases huniv : q.isUniversal
    · simp only [Bool.false_eq_true, ite_false, List.any_eq_true, List.mem_range, models_existsV,
        hsubV]
      constructor
      · rintro ⟨d, hd, hgd⟩
        refine ⟨⟨G.distinctVertices[d]'hd, G.mem_distinctVertices.mp (List.getElem_mem _)⟩, ?_⟩
        rw [← envTriplet_updateLabel G vE sE hd q.idx]
        exact (hg _ _ (hvalid_cons d hd)).mp hgd
      · rintro ⟨⟨v, hv⟩, hmv⟩
        obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem (G.mem_distinctVertices.mpr hv)
        refine ⟨d, hd, (hg _ _ (hvalid_cons d hd)).mpr ?_⟩
        rwa [envTriplet_updateLabel G vE sE hd q.idx]
    · simp only [Bool.false_eq_true, ite_false, ite_true, List.all_eq_true, List.mem_range,
        models_forallV, hsubV]
      constructor
      · intro hall ⟨v, hv⟩
        obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem (G.mem_distinctVertices.mpr hv)
        rw [← envTriplet_updateLabel G vE sE hd q.idx]
        exact (hg _ _ (hvalid_cons d hd)).mp (hall d hd)
      · intro hall d hd
        refine (hg _ _ (hvalid_cons d hd)).mpr ?_
        rw [envTriplet_updateLabel G vE sE hd q.idx]
        exact hall _
    · simp only [ite_true, Bool.false_eq_true, ite_false, List.any_eq_true, List.mem_range,
        models_existsS, hsubS]
      constructor
      · rintro ⟨mask, -, hgmask⟩
        refine ⟨{x | ∃ idx : ℕ, ∃ h : idx < G.distinctVertices.length,
          G.distinctVertices[idx]'h = x.1 ∧ mask.testBit idx}, ?_⟩
        rw [← envTriplet_updateColor G vE sE mask q.idx]
        exact (hg _ _ hvE).mp hgmask
      · rintro ⟨S, hS⟩
        obtain ⟨mask, hmlt, rfl⟩ := exists_bitmask_of_set G S
        refine ⟨mask, hmlt, (hg _ _ hvE).mpr ?_⟩
        rwa [envTriplet_updateColor G vE sE mask q.idx]
    · simp only [ite_true, List.all_eq_true, List.mem_range, models_forallS, hsubS]
      constructor
      · intro hall S
        obtain ⟨mask, hmlt, rfl⟩ := exists_bitmask_of_set G S
        rw [← envTriplet_updateColor G vE sE mask q.idx]
        exact (hg _ _ hvE).mp (hall mask hmlt)
      · intro hall mask _
        refine (hg _ _ hvE).mpr ?_
        rw [envTriplet_updateColor G vE sE mask q.idx]
        exact hall _

/-- Empty-graph evaluation correctness: when `G.distinctVertices = []`, `evalEmpty G φ = true`
iff `ModelsGraph G.induced φ.toMSO`. -/
private theorem evalEmpty_eq_true_iff (G : Graph) (hV : G.distinctVertices = [])
    (φ : PrenexMSO) :
    evalEmpty G φ = true ↔ ModelsGraph G.induced φ.toMSO := by
  have hEmpty : IsEmpty {v // v ∈ G.vertices} :=
    ⟨fun ⟨v, hv⟩ => by
      have : v ∈ G.distinctVertices := G.mem_distinctVertices.mpr hv
      simp [hV] at this⟩
  have hgo : ∀ (qs : List PrenexQuant) (sEnv : List (ℕ × ℕ)),
      (match qs.find? fun q => !q.isSet with
        | some q => q.isUniversal
        | none => evalTokens G [] [] (qs.reverse.map (fun q => (q.idx, 0)) ++ sEnv) φ.matrix) =
        true ↔
        Models (envTriplet G [] sEnv)
          (qs.foldr applyQuant (tokensToMSO φ.matrix)) := by
    intro qs
    induction qs with
    | nil =>
      intro sEnv
      simpa [hV] using evalTokens_eq_true_iff G [] sEnv (by simp [assocLookup]) φ.matrix
    | cons q rest ih =>
      intro sEnv
      simp only [List.find?_cons, List.foldr_cons, applyQuant]
      cases hset : q.isSet
      · simp only [Bool.not_false]
        cases huniv : q.isUniversal
        · simp only [models_existsV, Bool.false_eq_true, false_iff, not_exists]
          intro v; exact hEmpty.elim v
        · simp only [models_forallV, true_iff]
          intro v; exact hEmpty.elim v
      · simp only [Bool.not_true, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.append_assoc, List.singleton_append]
        cases huniv : q.isUniversal
        · simp only [models_existsS, substS_foldr_applyQuant]
          rw [ih ((q.idx, 0) :: sEnv)]
          have hset0 : {x : {v // v ∈ G.vertices} |
              ∃ idx : ℕ, ∃ h : idx < G.distinctVertices.length,
                G.distinctVertices[idx]'h = x.1 ∧ Nat.testBit 0 idx} = ∅ := by
            ext x; exact hEmpty.elim x
          constructor
          · intro h
            refine ⟨∅, ?_⟩
            rwa [← hset0, ← envTriplet_updateColor G [] sEnv 0 q.idx]
          · rintro ⟨S, hS⟩
            have hS0 : S = ∅ := by ext x; exact hEmpty.elim x
            subst hS0
            rwa [envTriplet_updateColor G [] sEnv 0 q.idx, hset0]
        · simp only [models_forallS, substS_foldr_applyQuant]
          rw [ih ((q.idx, 0) :: sEnv)]
          have hset0 : {x : {v // v ∈ G.vertices} |
              ∃ idx : ℕ, ∃ h : idx < G.distinctVertices.length,
                G.distinctVertices[idx]'h = x.1 ∧ Nat.testBit 0 idx} = ∅ := by
            ext x; exact hEmpty.elim x
          constructor
          · intro h S
            have hS0 : S = ∅ := by ext x; exact hEmpty.elim x
            subst hS0
            rwa [← hset0, ← envTriplet_updateColor G [] sEnv 0 q.idx]
          · intro h
            have := h ∅
            rwa [envTriplet_updateColor G [] sEnv 0 q.idx, hset0]
  have hbase : envTriplet G [] [] = Triplet.ofGraph G.induced := by
    apply Triplet.ext rfl <;> funext k <;> rfl
  unfold evalEmpty ModelsGraph toMSO
  simpa using (hgo φ.quantifiers []).trans (by rw [hbase])

/-- **Exact semantic correctness of `evalPrenex`**: for every graph `G` and prenex sentence `φ`,
`evalPrenex G φ = true ↔ ModelsGraph G.induced φ.toMSO`. -/
theorem evalPrenex_eq_true_iff (G : Graph) (φ : PrenexMSO) :
    evalPrenex G φ = true ↔ ModelsGraph G.induced φ.toMSO := by
  unfold evalPrenex
  by_cases hE : G.distinctVertices.isEmpty
  · simp only [hE, ite_true]
    exact evalEmpty_eq_true_iff G (List.isEmpty_iff.mp hE) φ
  · simp only [hE, Bool.false_eq_true, ite_false]
    have hVpos : 1 ≤ G.distinctVertices.length := by
      cases h : G.distinctVertices with
      | nil => simp [h] at hE
      | cons _ _ => simp
    rw [flatEvalStep_iterate_totalRounds hVpos φ.quantifiers.reverse
      (fun ds =>
        let envs := buildEnvs φ.quantifiers.reverse ds
        evalTokens G G.distinctVertices envs.1 envs.2 φ.matrix)
      (flatEvalStep G G.distinctVertices φ.quantifiers.reverse φ.matrix)
      (fun _ => rfl) false]
    have hspec := evalSpec_models_gen G hVpos φ.quantifiers.reverse (tokensToMSO φ.matrix)
      (fun vE sE => evalTokens G G.distinctVertices vE sE φ.matrix)
      (substV_tokensToMSO φ.matrix) (substS_tokensToMSO φ.matrix)
      (fun vE sE hvE => evalTokens_eq_true_iff G vE sE hvE φ.matrix)
      [] [] (by simp [assocLookup])
    have hbase : envTriplet G [] [] = Triplet.ofGraph G.induced := by
      ext <;> simp [envTriplet, assocLookup]
    simpa [buildEnvs, ModelsGraph, toMSO, hbase] using hspec

end PrenexMSO

end Papers.arxiv_2109_10333



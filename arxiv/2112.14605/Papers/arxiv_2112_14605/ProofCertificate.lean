/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Zhang, "On the Relational Translation
   Method for Propositional Modal Logics", arXiv:2112.14605, https://arxiv.org/abs/2112.14605.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14605.SequentCalculus
public import CslibFrontier.Logics.FirstOrder.Raw.Basic
public import CslibFrontier.Logics.FirstOrder.Raw.Primrec
public import Mathlib.Computability.RE
import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Computability.Primrec.List

/-!
# Flattened Linear Proof Certificates and Recursive Enumerability of `LKDeriv`

This module defines flat linear proof certificates `List ProofLine` certifying capture-avoiding
substitutions (`rule < 7`) and cut-free Gentzen sequent derivations (`7 ≤ rule ≤ 12`), proves
soundness and completeness on the equality-free fragment via flattening `LKDeriv`, and proves
`rePred_validProofOf` using Mathlib's `Primrec` and `ComputablePred.rePred_exists`.

## Main definitions

* `Papers.arxiv_2112_14605.ProofLine`: flat step record for substitutions and sequent rules.
* `Papers.arxiv_2112_14605.checkStep`, `ValidProof`, `ValidProofOf`: computable linear proof
  checker.

## Main results

* `Papers.arxiv_2112_14605.validProofOf_sound`: soundness of `ValidProofOf`.
* `Papers.arxiv_2112_14605.validProofOf_of_lkDeriv`: flattening of `LKDeriv` to `ValidProofOf`.
* `Papers.arxiv_2112_14605.rePred_validProofOf`: existence of a `ValidProofOf` is r.e.
-/

public section

namespace Papers.arxiv_2112_14605

open Cslib.Logic.FO

/-! ### Linear Proof Certificate Structure and Coding -/

/-- A single line in a flattened linear proof certificate for substitutions (`rule < 7`) and
cut-free sequents (`7 ≤ rule ≤ 12`). -/
@[ext]
structure ProofLine where
  /-- Rule identifier in `{0..12}`. -/
  rule : ℕ
  /-- Primary natural-number parameter (variable or left premise index). -/
  n1 : ℕ := 0
  /-- Secondary natural-number parameter (target variable or right premise index). -/
  n2 : ℕ := 0
  /-- Tertiary natural-number parameter (binder, variable, or first premise index). -/
  n3 : ℕ := 0
  /-- Quaternary natural-number parameter (second variable, fresh binder, or premise index). -/
  n4 : ℕ := 0
  /-- Quinary natural-number parameter (renaming premise index). -/
  n5 : ℕ := 0
  /-- Senary natural-number parameter (post-rename substitution premise index). -/
  n6 : ℕ := 0
  /-- Argument variable list for `sRel`. -/
  args : List ℕ := []
  /-- Antecedent formulas for sequent rules. -/
  lhs : List RawFormula := []
  /-- Succedent formulas for sequent rules. -/
  rhs : List RawFormula := []
  /-- Primary formula (input of substitution or principal formula). -/
  f1 : RawFormula := .falsum
  /-- Secondary formula (output of substitution or right subformula). -/
  f2 : RawFormula := .falsum
  /-- Auxiliary body formula for `sAllEq`. -/
  g1 : RawFormula := .falsum
  deriving DecidableEq

/-- Shallow balanced representation of the integer/list parameters of `ProofLine`. -/
abbrev ProofLineNats := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × List ℕ))

/-- Shallow balanced representation of the formula fields of `ProofLine`. -/
abbrev ProofLineForms :=
  (List RawFormula × List RawFormula) × (RawFormula × (RawFormula × RawFormula))

/-- Balanced depth-4 product representation of `ProofLine` for fast `Primcodable` coding. -/
abbrev ProofLineRepr := ProofLineNats × ProofLineForms

/-- Projection from `ProofLine` to its balanced representation `ProofLineRepr`. -/
def proofLineToRepr (l : ProofLine) : ProofLineRepr :=
  ((((l.rule, l.n1), (l.n2, l.n3)), ((l.n4, l.n5), (l.n6, l.args))),
    ((l.lhs, l.rhs), (l.f1, (l.f2, l.g1))))

/-- Inverse map from `ProofLineRepr` to `ProofLine`. -/
def proofLineOfRepr (p : ProofLineRepr) : ProofLine :=
  { rule := p.1.1.1.1
    n1 := p.1.1.1.2
    n2 := p.1.1.2.1
    n3 := p.1.1.2.2
    n4 := p.1.2.1.1
    n5 := p.1.2.1.2
    n6 := p.1.2.2.1
    args := p.1.2.2.2
    lhs := p.2.1.1
    rhs := p.2.1.2
    f1 := p.2.2.1
    f2 := p.2.2.2.1
    g1 := p.2.2.2.2 }

/-- Equivalence between `ProofLine` and `ProofLineRepr`. -/
def proofLineEquiv : ProofLine ≃ ProofLineRepr where
  toFun := proofLineToRepr
  invFun := proofLineOfRepr
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable ProofLine := Primcodable.ofEquiv ProofLineRepr proofLineEquiv

/-! ### Step Checker -/

private def prevLine? (pf : List ProofLine) (idx i : ℕ) : Option ProofLine :=
  if i < idx then pf[i]? else none

private def checkRule0 (l : ProofLine) : Bool :=
  (l.f1 == .falsum) && (l.f2 == .falsum)

private def checkRule1 (l : ProofLine) : Bool :=
  (l.f1 == .equal l.n3 l.n4) &&
    (l.f2 == .equal (if l.n3 == l.n1 then l.n2 else l.n3)
      (if l.n4 == l.n1 then l.n2 else l.n4))

private def checkRule2 (l : ProofLine) : Bool :=
  (l.f1 == .rel l.n3 l.args) &&
    (l.f2 == .rel l.n3 (l.args.map fun a => if a = l.n1 then l.n2 else a))

private def checkRule3 (pf : List ProofLine) (idx : ℕ) (l : ProofLine) : Bool :=
  ((prevLine? pf idx l.n3).map fun li =>
    ((prevLine? pf idx l.n4).map fun lj =>
      decide (li.rule < 7) && decide (lj.rule < 7) &&
        (li.n1 == l.n1) && (li.n2 == l.n2) && (lj.n1 == l.n1) && (lj.n2 == l.n2) &&
        (l.f1 == .imp li.f1 lj.f1) && (l.f2 == .imp li.f2 lj.f2)).getD false).getD false

private def checkRule4 (l : ProofLine) : Bool :=
  (l.n3 == l.n1) && (l.f1 == .all l.n3 l.g1) && (l.f2 == .all l.n3 l.g1)

private def checkRule5 (pf : List ProofLine) (idx : ℕ) (l : ProofLine) : Bool :=
  ((prevLine? pf idx l.n4).map fun li =>
    decide (li.rule < 7) && !(l.n3 == l.n1) && !(l.n3 == l.n2) &&
      (li.n1 == l.n1) && (li.n2 == l.n2) &&
      (l.f1 == .all l.n3 li.f1) && (l.f2 == .all l.n3 li.f2)).getD false

private def checkRule6 (pf : List ProofLine) (idx : ℕ) (l : ProofLine) : Bool :=
  ((prevLine? pf idx l.n5).map fun li =>
    ((prevLine? pf idx l.n6).map fun lj =>
      decide (li.rule < 7) && decide (lj.rule < 7) &&
        !(l.n3 == l.n1) && (l.n3 == l.n2) &&
        decide (li.f1.varBound ≤ l.n4) && !(l.n4 == l.n1) && !(l.n4 == l.n2) &&
        (li.n1 == l.n3) && (li.n2 == l.n4) && (lj.n1 == l.n1) && (lj.n2 == l.n2) &&
        (lj.f1 == li.f2) &&
        (l.f1 == .all l.n3 li.f1) && (l.f2 == .all l.n4 lj.f2)).getD false).getD false

private def checkRule7 (l : ProofLine) : Bool :=
  decide (l.f1 ∈ l.lhs) && decide (l.f1 ∈ l.rhs)

private def checkRule8 (l : ProofLine) : Bool :=
  decide (RawFormula.falsum ∈ l.lhs)

private def checkRule9 (pf : List ProofLine) (idx : ℕ) (l : ProofLine) : Bool :=
  ((prevLine? pf idx l.n1).map fun li =>
    ((prevLine? pf idx l.n2).map fun lj =>
      decide (7 ≤ li.rule) && decide (li.rule ≤ 12) &&
        decide (7 ≤ lj.rule) && decide (lj.rule ≤ 12) &&
        decide (.imp l.f1 l.f2 ∈ l.lhs) &&
        (li.lhs == l.lhs) && (li.rhs == l.rhs ++ [l.f1]) &&
        (lj.lhs == l.lhs ++ [l.f2]) && (lj.rhs == l.rhs)).getD false).getD false

private def checkRule10 (pf : List ProofLine) (idx : ℕ) (l : ProofLine) : Bool :=
  ((prevLine? pf idx l.n1).map fun li =>
    decide (7 ≤ li.rule) && decide (li.rule ≤ 12) &&
      decide (.imp l.f1 l.f2 ∈ l.rhs) &&
      (li.lhs == l.lhs ++ [l.f1]) && (li.rhs == l.rhs ++ [l.f2])).getD false

private def checkRule11 (pf : List ProofLine) (idx : ℕ) (l : ProofLine) : Bool :=
  ((prevLine? pf idx l.n3).map fun li =>
    ((prevLine? pf idx l.n4).map fun lj =>
      decide (li.rule < 7) && decide (7 ≤ lj.rule) && decide (lj.rule ≤ 12) &&
        decide (.all l.n1 l.f1 ∈ l.lhs) &&
        (li.n1 == l.n1) && (li.n2 == l.n2) && (li.f1 == l.f1) &&
        (lj.lhs == l.lhs ++ [li.f2]) && (lj.rhs == l.rhs)).getD false).getD false

private def checkRule12 (pf : List ProofLine) (idx : ℕ) (l : ProofLine) : Bool :=
  ((prevLine? pf idx l.n3).map fun li =>
    ((prevLine? pf idx l.n4).map fun lj =>
      decide (li.rule < 7) && decide (7 ≤ lj.rule) && decide (lj.rule ≤ 12) &&
        decide (.all l.n1 l.f1 ∈ l.rhs) &&
        decide (maxVarBound (l.lhs ++ l.rhs) ≤ l.n2) &&
        (li.n1 == l.n1) && (li.n2 == l.n2) && (li.f1 == l.f1) &&
        (lj.lhs == l.lhs) && (lj.rhs == l.rhs ++ [li.f2])).getD false).getD false

private def checkLine (pf : List ProofLine) (idx : ℕ) (l : ProofLine) : Bool :=
  match l.rule with
  | 0 => checkRule0 l
  | 1 => checkRule1 l
  | 2 => checkRule2 l
  | 3 => checkRule3 pf idx l
  | 4 => checkRule4 l
  | 5 => checkRule5 pf idx l
  | 6 => checkRule6 pf idx l
  | 7 => checkRule7 l
  | 8 => checkRule8 l
  | 9 => checkRule9 pf idx l
  | 10 => checkRule10 pf idx l
  | 11 => checkRule11 pf idx l
  | 12 => checkRule12 pf idx l
  | _ => false

private theorem checkLine_gt12 {pf : List ProofLine} {idx : ℕ} {l : ProofLine}
    (h : 12 < l.rule) : checkLine pf idx l = false := by
  dsimp only [checkLine]
  split <;> first | omega | rfl

/-- Boolean verification of step `idx` in linear proof certificate `pf`. -/
def checkStep (pf : List ProofLine) (idx : ℕ) : Bool :=
  match pf[idx]? with
  | none => false
  | some l => checkLine pf idx l

/-- A linear proof certificate `pf` is valid when every line passes `checkStep pf i`. -/
def ValidProof (pf : List ProofLine) : Prop :=
  ∀ i < pf.length, checkStep pf i = true

/-- Predicate asserting that `pf` is a non-empty valid proof whose final line derives `[] ⊢ [φ]`. -/
def ValidProofOf (φ : RawFormula) (pf : List ProofLine) : Prop :=
  ValidProof pf ∧
    match pf.getLast? with
    | none => False
    | some l => 7 ≤ l.rule ∧ l.rule ≤ 12 ∧ l.lhs = [] ∧ l.rhs = [φ]

/-- Unfolding characterization of `ValidProofOf`. -/
theorem validProofOf_iff (φ : RawFormula) (pf : List ProofLine) :
    ValidProofOf φ pf ↔
      (∀ i < pf.length, checkStep pf i = true) ∧
        match pf.getLast? with
        | none => False
        | some l => 7 ≤ l.rule ∧ l.rule ≤ 12 ∧ l.lhs = [] ∧ l.rhs = [φ] :=
  Iff.rfl

/-! ### Soundness of Linear Proof Certificates -/

private def lineMeaning (l : ProofLine) : Prop :=
  if l.rule < 7 then
    ∀ (M : Type) (I : ℕ → List M → Prop) (v : ℕ → M),
      l.f2.Realize I v ↔ l.f1.Realize I (Function.update v l.n1 (v l.n2))
  else
    ∀ (M : Type) (I : ℕ → List M → Prop) (v : ℕ → M),
      (∀ α ∈ l.lhs, α.Realize I v) → ∃ β ∈ l.rhs, β.Realize I v

private theorem validProof_lineMeaning {pf : List ProofLine} (hpf : ValidProof pf) :
    ∀ (i : ℕ) (hi : i < pf.length), lineMeaning pf[i] := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hstep := hpf i hi
    set l := pf[i]
    have hget : pf[i]? = some l := List.getElem?_eq_getElem hi
    dsimp only [checkStep] at hstep
    rw [hget] at hstep
    dsimp only at hstep
    have prev_spec : ∀ {k : ℕ} {lk : ProofLine},
        prevLine? pf i k = some lk → k < i ∧ lineMeaning lk := by
      intro k lk hpk
      dsimp only [prevLine?] at hpk
      split_ifs at hpk with hki
      · have hkl : k < pf.length := lt_trans hki hi
        rw [List.getElem?_eq_getElem hkl, Option.some.injEq] at hpk
        exact ⟨hki, hpk ▸ ih k hki hkl⟩
    by_cases hgt : 12 < l.rule
    · rw [checkLine_gt12 hgt] at hstep; cases hstep
    have hcases : l.rule = 0 ∨ l.rule = 1 ∨ l.rule = 2 ∨ l.rule = 3 ∨ l.rule = 4 ∨
        l.rule = 5 ∨ l.rule = 6 ∨ l.rule = 7 ∨ l.rule = 8 ∨ l.rule = 9 ∨ l.rule = 10 ∨
        l.rule = 11 ∨ l.rule = 12 := by omega
    rcases hcases with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
      dsimp only [checkLine] at hstep <;> rw [hr] at hstep
    · simp only [checkRule0, Bool.and_eq_true, beq_iff_eq] at hstep
      dsimp only [lineMeaning]
      simp only [show l.rule < 7 by omega, ↓reduceIte]
      intro M I v
      rw [hstep.1, hstep.2]
      exact Iff.rfl
    · simp only [checkRule1, Bool.and_eq_true, beq_iff_eq] at hstep
      dsimp only [lineMeaning]
      simp only [show l.rule < 7 by omega, ↓reduceIte]
      intro M I v
      rw [hstep.1, hstep.2]
      simp only [RawFormula.realize_equal, Function.update]
      by_cases h3 : l.n3 = l.n1 <;> by_cases h4 : l.n4 = l.n1 <;> simp [h3, h4]
    · simp only [checkRule2, Bool.and_eq_true, beq_iff_eq] at hstep
      dsimp only [lineMeaning]
      simp only [show l.rule < 7 by omega, ↓reduceIte]
      intro M I v
      rw [hstep.1, hstep.2]
      simp only [RawFormula.realize_rel, List.map_map]
      have hmap : l.args.map (v ∘ fun a => if a = l.n1 then l.n2 else a) =
          l.args.map (Function.update v l.n1 (v l.n2)) := by
        refine List.map_congr_left fun a _ => ?_
        by_cases ha : a = l.n1 <;> simp [Function.update, ha]
      rw [hmap]
    · dsimp only [checkRule3] at hstep
      rcases hpi : prevLine? pf i l.n3 with _ | li
      · simp [hpi] at hstep
      rcases hpj : prevLine? pf i l.n4 with _ | lj
      · simp [hpi, hpj] at hstep
      simp only [hpi, hpj, Option.map_some, Option.getD_some, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq] at hstep
      rcases hstep with ⟨⟨⟨⟨⟨⟨⟨hli7, hlj7⟩, hn1i⟩, hn2i⟩, hn1j⟩, hn2j⟩, hf1⟩, hf2⟩
      have hi_m := (prev_spec hpi).2
      have hj_m := (prev_spec hpj).2
      dsimp only [lineMeaning] at hi_m hj_m ⊢
      simp only [hli7, ↓reduceIte] at hi_m
      simp only [hlj7, ↓reduceIte] at hj_m
      simp only [show l.rule < 7 by omega, ↓reduceIte]
      intro M I v
      rw [hf1, hf2]
      simp only [RawFormula.realize_imp, hi_m M I v, hj_m M I v, hn1i, hn2i, hn1j, hn2j]
    · simp only [checkRule4, Bool.and_eq_true, beq_iff_eq] at hstep
      dsimp only [lineMeaning]
      simp only [show l.rule < 7 by omega, ↓reduceIte]
      intro M I v
      rw [hstep.1.2, hstep.2, hstep.1.1]
      simp only [RawFormula.realize_all]
      exact forall_congr' fun m => by rw [Function.update_idem]
    · dsimp only [checkRule5] at hstep
      rcases hpi : prevLine? pf i l.n4 with _ | li
      · simp [hpi] at hstep
      simp only [hpi, Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, beq_iff_eq, and_assoc] at hstep
      rcases hstep with ⟨hli7, hne1, hne2, hn1i, hn2i, hf1, hf2⟩
      have hne1' : l.n3 ≠ l.n1 := fun h => by simp [h] at hne1
      have hne2' : l.n3 ≠ l.n2 := fun h => by simp [h] at hne2
      have hi_m := (prev_spec hpi).2
      dsimp only [lineMeaning] at hi_m ⊢
      simp only [hli7, ↓reduceIte] at hi_m
      simp only [show l.rule < 7 by omega, ↓reduceIte]
      intro M I v
      rw [hf1, hf2]
      simp only [RawFormula.realize_all]
      refine forall_congr' fun m => ?_
      rw [hi_m M I (Function.update v l.n3 m), hn1i, hn2i]
      rw [Function.update_of_ne (Ne.symm hne2'), Function.update_comm (Ne.symm hne1')]
    · dsimp only [checkRule6] at hstep
      rcases hpi : prevLine? pf i l.n5 with _ | li
      · simp [hpi] at hstep
      rcases hpj : prevLine? pf i l.n6 with _ | lj
      · simp [hpi, hpj] at hstep
      simp only [hpi, hpj, Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, beq_iff_eq, and_assoc] at hstep
      rcases hstep with
        ⟨hli7, hlj7, _, heq32, hbd, hne41, hne42, hn1i, hn2i, hn1j, hn2j, hlink, hf1, hf2⟩
      have hne41' : l.n4 ≠ l.n1 := fun h => by simp [h] at hne41
      have hne42' : l.n4 ≠ l.n2 := fun h => by simp [h] at hne42
      have hi_m := (prev_spec hpi).2
      have hj_m := (prev_spec hpj).2
      dsimp only [lineMeaning] at hi_m hj_m ⊢
      simp only [hli7, ↓reduceIte] at hi_m
      simp only [hlj7, ↓reduceIte] at hj_m
      simp only [show l.rule < 7 by omega, ↓reduceIte]
      intro M I v
      rw [hf1, hf2]
      simp only [RawFormula.realize_all]
      refine forall_congr' fun m => ?_
      rw [hj_m M I (Function.update v l.n4 m), hn1j, hn2j, hlink]
      rw [hi_m M I (Function.update (Function.update v l.n4 m) l.n1 _), hn1i, hn2i]
      rw [Function.update_of_ne hne42'.symm, Function.update_of_ne hne41', Function.update_self]
      refine RawFormula.realize_congr_var li.f1 fun u hu => ?_
      have hu4 : u ≠ l.n4 := by omega
      by_cases hu3 : u = l.n3
      · subst hu3; simp [Function.update, heq32]
      · by_cases hu1 : u = l.n1
        · subst hu1; simp [Function.update, hu3]
        · simp [Function.update, hu3, hu1, hu4]
    · simp only [checkRule7, Bool.and_eq_true, decide_eq_true_eq] at hstep
      dsimp only [lineMeaning]
      simp only [show ¬(l.rule < 7) by omega, ↓reduceIte]
      intro M I v hΓ
      exact ⟨l.f1, hstep.2, hΓ l.f1 hstep.1⟩
    · simp only [checkRule8, decide_eq_true_eq] at hstep
      dsimp only [lineMeaning]
      simp only [show ¬(l.rule < 7) by omega, ↓reduceIte]
      intro M I v hΓ
      exact False.elim (hΓ .falsum hstep)
    · dsimp only [checkRule9] at hstep
      rcases hpi : prevLine? pf i l.n1 with _ | li
      · simp [hpi] at hstep
      rcases hpj : prevLine? pf i l.n2 with _ | lj
      · simp [hpi, hpj] at hstep
      simp only [hpi, hpj, Option.map_some, Option.getD_some, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq, and_assoc] at hstep
      rcases hstep with ⟨hli7, _, hlj7, _, hmem, hil, hir, hjl, hjr⟩
      have hi_m := (prev_spec hpi).2
      have hj_m := (prev_spec hpj).2
      dsimp only [lineMeaning] at hi_m hj_m ⊢
      simp only [show ¬(li.rule < 7) by omega, ↓reduceIte] at hi_m
      simp only [show ¬(lj.rule < 7) by omega, ↓reduceIte] at hj_m
      simp only [show ¬(l.rule < 7) by omega, ↓reduceIte]
      intro M I v hΓ
      have hΓi : ∀ α ∈ li.lhs, α.Realize I v := fun α hα => hΓ α (hil ▸ hα)
      obtain ⟨β, hβ, hβr⟩ := hi_m M I v hΓi
      rw [hir, List.mem_append, List.mem_singleton] at hβ
      rcases hβ with hβ | rfl
      · exact ⟨β, hβ, hβr⟩
      · have hf2r : l.f2.Realize I v := (hΓ (.imp l.f1 l.f2) hmem) hβr
        have hΓj : ∀ α ∈ lj.lhs, α.Realize I v := fun α hα => by
          rw [hjl, List.mem_append, List.mem_singleton] at hα
          rcases hα with hα | rfl
          · exact hΓ α hα
          · exact hf2r
        obtain ⟨γ, hγ, hγr⟩ := hj_m M I v hΓj
        exact ⟨γ, hjr ▸ hγ, hγr⟩
    · dsimp only [checkRule10] at hstep
      rcases hpi : prevLine? pf i l.n1 with _ | li
      · simp [hpi] at hstep
      simp only [hpi, Option.map_some, Option.getD_some, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq] at hstep
      rcases hstep with ⟨⟨⟨⟨hli7, _⟩, hmem⟩, hil⟩, hir⟩
      have hi_m := (prev_spec hpi).2
      dsimp only [lineMeaning] at hi_m ⊢
      simp only [show ¬(li.rule < 7) by omega, ↓reduceIte] at hi_m
      simp only [show ¬(l.rule < 7) by omega, ↓reduceIte]
      intro M I v hΓ
      by_cases h1 : l.f1.Realize I v
      · have hΓi : ∀ α ∈ li.lhs, α.Realize I v := fun α hα => by
          rw [hil, List.mem_append, List.mem_singleton] at hα
          rcases hα with hα | rfl
          · exact hΓ α hα
          · exact h1
        obtain ⟨β, hβ, hβr⟩ := hi_m M I v hΓi
        rw [hir, List.mem_append, List.mem_singleton] at hβ
        rcases hβ with hβ | rfl
        · exact ⟨β, hβ, hβr⟩
        · exact ⟨.imp l.f1 l.f2, hmem, fun _ => hβr⟩
      · exact ⟨.imp l.f1 l.f2, hmem, fun h => False.elim (h1 h)⟩
    · dsimp only [checkRule11] at hstep
      rcases hpi : prevLine? pf i l.n3 with _ | li
      · simp [hpi] at hstep
      rcases hpj : prevLine? pf i l.n4 with _ | lj
      · simp [hpi, hpj] at hstep
      simp only [hpi, hpj, Option.map_some, Option.getD_some, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq, and_assoc] at hstep
      rcases hstep with ⟨hli7, hlj7, _, hmem, hn1i, hn2i, hf1i, hjl, hjr⟩
      have hi_m := (prev_spec hpi).2
      have hj_m := (prev_spec hpj).2
      dsimp only [lineMeaning] at hi_m hj_m ⊢
      simp only [hli7, ↓reduceIte] at hi_m
      simp only [show ¬(lj.rule < 7) by omega, ↓reduceIte] at hj_m
      simp only [show ¬(l.rule < 7) by omega, ↓reduceIte]
      intro M I v hΓ
      have hall : ∀ m : M, l.f1.Realize I (Function.update v l.n1 m) :=
        hΓ (.all l.n1 l.f1) hmem
      have hf2r : li.f2.Realize I v := by
        rw [hi_m M I v, hn1i, hn2i, hf1i]
        exact hall (v l.n2)
      have hΓj : ∀ α ∈ lj.lhs, α.Realize I v := fun α hα => by
        rw [hjl, List.mem_append, List.mem_singleton] at hα
        rcases hα with hα | rfl
        · exact hΓ α hα
        · exact hf2r
      obtain ⟨β, hβ, hβr⟩ := hj_m M I v hΓj
      exact ⟨β, hjr ▸ hβ, hβr⟩
    · dsimp only [checkRule12] at hstep
      rcases hpi : prevLine? pf i l.n3 with _ | li
      · simp [hpi] at hstep
      rcases hpj : prevLine? pf i l.n4 with _ | lj
      · simp [hpi, hpj] at hstep
      simp only [hpi, hpj, Option.map_some, Option.getD_some, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq, and_assoc] at hstep
      rcases hstep with ⟨hli7, hlj7, _, hmem, hz, hn1i, hn2i, hf1i, hjl, hjr⟩
      have hi_m := (prev_spec hpi).2
      have hj_m := (prev_spec hpj).2
      dsimp only [lineMeaning] at hi_m hj_m ⊢
      simp only [hli7, ↓reduceIte] at hi_m
      simp only [show ¬(lj.rule < 7) by omega, ↓reduceIte] at hj_m
      simp only [show ¬(l.rule < 7) by omega, ↓reduceIte]
      intro M I v hΓ
      by_contra hnone
      push Not at hnone
      have hnot_all : ¬ (RawFormula.all l.n1 l.f1).Realize I v := hnone (.all l.n1 l.f1) hmem
      simp only [RawFormula.realize_all] at hnot_all
      push Not at hnot_all
      obtain ⟨m, hm⟩ := hnot_all
      let v' := Function.update v l.n2 m
      have hΓj : ∀ α ∈ lj.lhs, α.Realize I v' := fun α hα => by
        rw [hjl] at hα
        have hbd : α.varBound ≤ l.n2 :=
          le_trans (varBound_le_maxVarBound (List.mem_append_left l.rhs hα)) hz
        exact (RawFormula.realize_congr_var α fun u hu =>
          Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hu hbd)) m v).mpr (hΓ α hα)
      obtain ⟨β, hβ, hβr⟩ := hj_m M I v' hΓj
      rw [hjr, List.mem_append, List.mem_singleton] at hβ
      rcases hβ with hβ | rfl
      · have hbd : β.varBound ≤ l.n2 :=
          le_trans (varBound_le_maxVarBound (List.mem_append_right l.lhs hβ)) hz
        have hβv : β.Realize I v := (RawFormula.realize_congr_var β fun u hu =>
          Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hu hbd)) m v).mp hβr
        exact hnone β hβ hβv
      · rw [hi_m M I v', hn1i, hn2i, hf1i] at hβr
        have hv'2 : v' l.n2 = m := Function.update_self l.n2 m v
        rw [hv'2] at hβr
        have hallbd : (RawFormula.all l.n1 l.f1).varBound ≤ l.n2 :=
          le_trans (varBound_le_maxVarBound (List.mem_append_right l.lhs hmem)) hz
        have hf1bd : l.f1.varBound ≤ l.n2 := le_trans (le_max_right _ _) hallbd
        have hreal' : l.f1.Realize I (Function.update v l.n1 m) :=
          (RawFormula.realize_congr_var l.f1 fun u hu => by
            by_cases hu1 : u = l.n1
            · subst hu1; simp [Function.update]
            · simp [v', Function.update, hu1,
                ne_of_lt (lt_of_lt_of_le hu hf1bd)]).mp hβr
        exact hm hreal'

/-- Soundness of linear proof certificates `ValidProofOf φ pf`. -/
theorem validProofOf_sound {φ : RawFormula} {pf : List ProofLine} (hpf : ValidProofOf φ pf)
    {M : Type} (I : ℕ → List M → Prop) (v : ℕ → M) : φ.Realize I v := by
  obtain ⟨hval, hlast⟩ := hpf
  rcases hlast_eq : pf.getLast? with _ | l
  · rw [hlast_eq] at hlast; exact False.elim hlast
  · rw [hlast_eq] at hlast
    have hne : pf ≠ [] := by intro h; simp [h] at hlast_eq
    have hidx : pf.length - 1 < pf.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) one_pos
    have hlast_elem : pf[pf.length - 1] = l := by
      have h := @List.getLast?_eq_getElem? ProofLine pf
      rw [hlast_eq, List.getElem?_eq_getElem hidx, Option.some.injEq] at h
      exact h.symm
    have hm := validProof_lineMeaning hval (pf.length - 1) hidx
    rw [hlast_elem] at hm
    dsimp only [lineMeaning] at hm
    simp only [show ¬(l.rule < 7) by omega, ↓reduceIte, hlast.2.2.1, hlast.2.2.2] at hm
    obtain ⟨β, hβ, hβr⟩ := hm M I v (fun _ h => by simp at h)
    simp only [List.mem_singleton] at hβ
    exact hβ ▸ hβr

/-! ### Flattening `substVar` and `LKDeriv` into `ProofLine` Lists -/

private def shiftLine (off : ℕ) (l : ProofLine) : ProofLine :=
  match l.rule with
  | 3 => { l with n3 := l.n3 + off, n4 := l.n4 + off }
  | 5 => { l with n4 := l.n4 + off }
  | 6 => { l with n5 := l.n5 + off, n6 := l.n6 + off }
  | 9 => { l with n1 := l.n1 + off, n2 := l.n2 + off }
  | 10 => { l with n1 := l.n1 + off }
  | 11 => { l with n3 := l.n3 + off, n4 := l.n4 + off }
  | 12 => { l with n3 := l.n3 + off, n4 := l.n4 + off }
  | _ => l

private theorem shiftLine_rule (off : ℕ) (l : ProofLine) : (shiftLine off l).rule = l.rule := by
  dsimp only [shiftLine]; split <;> rfl

private theorem shiftLine_lhs (off : ℕ) (l : ProofLine) : (shiftLine off l).lhs = l.lhs := by
  dsimp only [shiftLine]; split <;> rfl

private theorem shiftLine_rhs (off : ℕ) (l : ProofLine) : (shiftLine off l).rhs = l.rhs := by
  dsimp only [shiftLine]; split <;> rfl

private theorem shiftLine_f1 (off : ℕ) (l : ProofLine) : (shiftLine off l).f1 = l.f1 := by
  dsimp only [shiftLine]; split <;> rfl

private theorem shiftLine_f2 (off : ℕ) (l : ProofLine) : (shiftLine off l).f2 = l.f2 := by
  dsimp only [shiftLine]; split <;> rfl

private theorem shiftLine_n1_of_lt7 {off : ℕ} {l : ProofLine} (hl : l.rule < 7) :
    (shiftLine off l).n1 = l.n1 := by
  dsimp only [shiftLine]; split <;> first | omega | rfl

private theorem shiftLine_n2_of_lt7 {off : ℕ} {l : ProofLine} (hl : l.rule < 7) :
    (shiftLine off l).n2 = l.n2 := by
  dsimp only [shiftLine]; split <;> first | omega | rfl

private theorem checkStep_append_left {pf₁ pf₂ : List ProofLine} (h₁ : ValidProof pf₁) :
    ∀ i < pf₁.length, checkStep (pf₁ ++ pf₂) i = true := by
  intro i hi
  have hstep := h₁ i hi
  have hget : (pf₁ ++ pf₂)[i]? = pf₁[i]? := List.getElem?_append_left hi
  have hprev : ∀ k, prevLine? (pf₁ ++ pf₂) i k = prevLine? pf₁ i k := fun k => by
    dsimp only [prevLine?]
    split_ifs with hk
    · exact List.getElem?_append_left (lt_trans hk hi)
    · rfl
  dsimp only [checkStep] at hstep ⊢
  rw [hget]
  cases h : pf₁[i]? with
  | none =>
    rw [h] at hstep
    simp at hstep
  | some l =>
    rw [h] at hstep
    simpa only [checkLine, checkRule3, checkRule5, checkRule6, checkRule9, checkRule10,
      checkRule11, checkRule12, hprev] using hstep

private theorem checkStep_append_shift {pf₁ pf₂ : List ProofLine} (h₂ : ValidProof pf₂) :
    ∀ j < pf₂.length,
      checkStep (pf₁ ++ pf₂.map (shiftLine pf₁.length)) (pf₁.length + j) = true := by
  intro j hj
  have hstep := h₂ j hj
  let off := pf₁.length
  have hget : (pf₁ ++ pf₂.map (shiftLine off))[off + j]? =
      (pf₂[j]?).map (shiftLine off) := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map]
  have hprev : ∀ k, prevLine? (pf₁ ++ pf₂.map (shiftLine off)) (off + j) (k + off) =
      (prevLine? pf₂ j k).map (shiftLine off) := fun k => by
    dsimp only [prevLine?]
    split_ifs with hk1 hk2 hk2
    · rw [List.getElem?_append_right (Nat.le_add_left off k), Nat.add_sub_cancel,
        List.getElem?_map]
    · omega
    · omega
    · rfl
  rcases hj_eq : pf₂[j]? with _ | l
  · rw [List.getElem?_eq_getElem hj] at hj_eq
    cases hj_eq
  · dsimp only [checkStep] at hstep ⊢
    rw [hj_eq] at hstep
    dsimp only at hstep
    rw [hget, hj_eq]
    dsimp only [Option.map_some]
    rcases l with ⟨r, n1, n2, n3, n4, n5, n6, args, lhs, rhs, f1, f2, g1⟩
    by_cases hgt : 12 < r
    · have hcl := checkLine_gt12
        (pf := pf₂) (idx := j)
        (l := ⟨r, n1, n2, n3, n4, n5, n6, args, lhs, rhs, f1, f2, g1⟩) hgt
      rw [hcl] at hstep
      cases hstep
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
        r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
    · exact hstep
    · exact hstep
    · exact hstep
    · have h3 := hprev n3
      have h4 := hprev n4
      simp only [checkLine, shiftLine, checkRule3] at hstep ⊢
      rw [h3, h4]
      rcases hpn3 : prevLine? pf₂ j n3 with _ | li <;>
        rcases hpn4 : prevLine? pf₂ j n4 with _ | lj <;>
        simp only [hpn3, hpn4, Option.map_none, Option.map_some, Option.getD_none,
          Option.getD_some, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq, and_assoc] at hstep ⊢
      rcases hstep with ⟨hl3, hl4, h1, h2, h3', h4', hf1, hf2⟩
      simp [shiftLine_rule, shiftLine_n1_of_lt7 hl3, shiftLine_n2_of_lt7 hl3,
        shiftLine_n1_of_lt7 hl4, shiftLine_n2_of_lt7 hl4,
        shiftLine_f1, shiftLine_f2, hl3, hl4, h1, h2, h3', h4', hf1, hf2]
    · exact hstep
    · have h4 := hprev n4
      simp only [checkLine, shiftLine, checkRule5] at hstep ⊢
      rw [h4]
      rcases hpn4 : prevLine? pf₂ j n4 with _ | li <;>
        simp only [hpn4, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
          Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
          Bool.not_true, beq_eq_false_iff_ne, ne_eq, beq_iff_eq, and_assoc] at hstep ⊢
      rcases hstep with ⟨hl4, ha, hb, h1, h2, hf1, hf2⟩
      simp [shiftLine_rule, shiftLine_n1_of_lt7 hl4, shiftLine_n2_of_lt7 hl4,
        shiftLine_f1, shiftLine_f2, hl4, ha, hb, h1, h2, hf1, hf2]
    · have h5 := hprev n5
      have h6 := hprev n6
      simp only [checkLine, shiftLine, checkRule6] at hstep ⊢
      rw [h5, h6]
      rcases hpn5 : prevLine? pf₂ j n5 with _ | li <;>
        rcases hpn6 : prevLine? pf₂ j n6 with _ | lj <;>
        simp only [hpn5, hpn6, Option.map_none, Option.map_some, Option.getD_none,
          Option.getD_some, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq, beq_iff_eq,
          and_assoc] at hstep ⊢
      rcases hstep with ⟨hl5, hl6, ha, hb, hc, hd, he, h1, h2, h3', h4', hk, hf1, hf2⟩
      have ha' : n2 ≠ n1 := fun h => ha (hb.trans h)
      simp [shiftLine_rule, shiftLine_n1_of_lt7 hl5, shiftLine_n2_of_lt7 hl5,
        shiftLine_n1_of_lt7 hl6, shiftLine_n2_of_lt7 hl6,
        shiftLine_f1, shiftLine_f2, hl5, hl6, ha', hb, hc, hd, he, h1, h2, h3', h4', hk, hf1, hf2]
    · exact hstep
    · exact hstep
    · have h1 := hprev n1
      have h2 := hprev n2
      simp only [checkLine, shiftLine, checkRule9] at hstep ⊢
      rw [h1, h2]
      rcases hpn1 : prevLine? pf₂ j n1 with _ | li <;>
        rcases hpn2 : prevLine? pf₂ j n2 with _ | lj <;>
        simp only [hpn1, hpn2, Option.map_none, Option.map_some, Option.getD_none,
          Option.getD_some, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq, and_assoc] at hstep ⊢
      rcases hstep with ⟨hl1a, hl1b, hl2a, hl2b, hm, h1a, h1b, h2a, h2b⟩
      simp [shiftLine_rule, shiftLine_lhs, shiftLine_rhs, hl1a, hl1b, hl2a, hl2b, hm,
        h1a, h1b, h2a, h2b]
    · have h1 := hprev n1
      simp only [checkLine, shiftLine, checkRule10] at hstep ⊢
      rw [h1]
      rcases hpn1 : prevLine? pf₂ j n1 with _ | li <;>
        simp only [hpn1, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
          Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hstep ⊢
      rcases hstep with ⟨hl1a, hl1b, hm, h1a, h1b⟩
      simp [shiftLine_rule, shiftLine_lhs, shiftLine_rhs, hl1a, hl1b, hm, h1a, h1b]
    · have h3 := hprev n3
      have h4 := hprev n4
      simp only [checkLine, shiftLine, checkRule11] at hstep ⊢
      rw [h3, h4]
      rcases hpn3 : prevLine? pf₂ j n3 with _ | li <;>
        rcases hpn4 : prevLine? pf₂ j n4 with _ | lj <;>
        simp only [hpn3, hpn4, Option.map_none, Option.map_some, Option.getD_none,
          Option.getD_some, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq, and_assoc] at hstep ⊢
      rcases hstep with ⟨hl3, hl4a, hl4b, hm, h1a, h1b, hf, h2a, h2b⟩
      simp [shiftLine_rule, shiftLine_n1_of_lt7 hl3, shiftLine_n2_of_lt7 hl3,
        shiftLine_f1, shiftLine_f2, shiftLine_lhs, shiftLine_rhs,
        hl3, hl4a, hl4b, hm, h1a, h1b, hf, h2a, h2b]
    · have h3 := hprev n3
      have h4 := hprev n4
      simp only [checkLine, shiftLine, checkRule12] at hstep ⊢
      rw [h3, h4]
      rcases hpn3 : prevLine? pf₂ j n3 with _ | li <;>
        rcases hpn4 : prevLine? pf₂ j n4 with _ | lj <;>
        simp only [hpn3, hpn4, Option.map_none, Option.map_some, Option.getD_none,
          Option.getD_some, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq, and_assoc] at hstep ⊢
      rcases hstep with ⟨hl3, hl4a, hl4b, hm, hbd, h1a, h1b, hf, h2a, h2b⟩
      simp [shiftLine_rule, shiftLine_n1_of_lt7 hl3, shiftLine_n2_of_lt7 hl3,
        shiftLine_f1, shiftLine_f2, shiftLine_lhs, shiftLine_rhs,
        hl3, hl4a, hl4b, hm, hbd, h1a, h1b, hf, h2a, h2b]

private theorem validProof_append_shift {pf₁ pf₂ : List ProofLine}
    (h₁ : ValidProof pf₁) (h₂ : ValidProof pf₂) :
    ValidProof (pf₁ ++ pf₂.map (shiftLine pf₁.length)) := by
  intro i hi
  simp only [List.length_append, List.length_map] at hi
  by_cases hlt : i < pf₁.length
  · exact checkStep_append_left h₁ i hlt
  · have hsub : i - pf₁.length < pf₂.length := by omega
    have heq : pf₁.length + (i - pf₁.length) = i := by omega
    rw [← heq]
    exact checkStep_append_shift h₂ (i - pf₁.length) hsub

private structure LinearCert where
  lines : List ProofLine
  valid : ValidProof lines
  nonempty : lines ≠ []

private def appendSingleCert (c : LinearCert) (l : ProofLine)
    (hl : checkStep (c.lines ++ [l]) c.lines.length = true) : LinearCert where
  lines := c.lines ++ [l]
  valid := fun i hi => by
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < c.lines.length
    · exact checkStep_append_left c.valid i hlt
    · obtain rfl : i = c.lines.length := by omega
      exact hl
  nonempty := by simp

private theorem prevLine_last_left (c1 c2 : LinearCert) (l : ProofLine) :
    let pf12 := c1.lines ++ c2.lines.map (shiftLine c1.lines.length)
    prevLine? (pf12 ++ [l]) pf12.length (c1.lines.length - 1) =
      some (c1.lines.getLast c1.nonempty) := by
  have h1pos := List.length_pos_of_ne_nil c1.nonempty
  have hlt1 : c1.lines.length - 1 < c1.lines.length := Nat.sub_lt h1pos one_pos
  have hlt12 : c1.lines.length - 1 <
      (c1.lines ++ c2.lines.map (shiftLine c1.lines.length)).length := by
    simp only [List.length_append]; omega
  dsimp only [prevLine?]
  simp only [hlt12, ↓reduceIte]
  rw [List.getElem?_append_left hlt12, List.getElem?_append_left hlt1,
    List.getElem?_eq_getElem hlt1, List.getLast_eq_getElem c1.nonempty]

private theorem prevLine_last_right (c1 c2 : LinearCert) (l : ProofLine) :
    let pf12 := c1.lines ++ c2.lines.map (shiftLine c1.lines.length)
    prevLine? (pf12 ++ [l]) pf12.length (c1.lines.length + (c2.lines.length - 1)) =
      some (shiftLine c1.lines.length (c2.lines.getLast c2.nonempty)) := by
  have h2pos := List.length_pos_of_ne_nil c2.nonempty
  have hlt2 : c2.lines.length - 1 < c2.lines.length := Nat.sub_lt h2pos one_pos
  have hlt12 : c1.lines.length + (c2.lines.length - 1) <
      (c1.lines ++ c2.lines.map (shiftLine c1.lines.length)).length := by
    simp only [List.length_append, List.length_map]; omega
  dsimp only [prevLine?]
  simp only [hlt12, ↓reduceIte]
  rw [List.getElem?_append_left hlt12, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hlt2,
    List.getLast_eq_getElem c2.nonempty, Option.map_some]

private def flattenSubstCert (x y : ℕ) (φ : RawFormula) :
    { c : LinearCert //
      let last := c.lines.getLast c.nonempty
      last.rule < 7 ∧ last.n1 = x ∧ last.n2 = y ∧
        last.f1 = φ ∧ last.f2 = substVar x y φ } :=
  match φ with
  | .falsum =>
    ⟨{ lines := [{ rule := 0, n1 := x, n2 := y, f1 := .falsum, f2 := .falsum }]
       valid := fun i hi => by
         obtain rfl : i = 0 := by
           simp only [List.length_singleton, Nat.lt_one_iff] at hi; exact hi
         simp [checkStep, checkLine, checkRule0]
       nonempty := by simp }, by simp [substVar_falsum]⟩
  | .equal a b =>
    ⟨{ lines := [{
         rule := 1, n1 := x, n2 := y, n3 := a, n4 := b
         f1 := .equal a b
         f2 := .equal (if a = x then y else a) (if b = x then y else b) }]
       valid := fun i hi => by
         obtain rfl : i = 0 := by
           simp only [List.length_singleton, Nat.lt_one_iff] at hi; exact hi
         simp [checkStep, checkLine, checkRule1]
       nonempty := by simp }, by simp [substVar_equal]⟩
  | .rel r args =>
    ⟨{ lines := [{
         rule := 2, n1 := x, n2 := y, n3 := r, args := args
         f1 := .rel r args
         f2 := .rel r (args.map fun a => if a = x then y else a) }]
       valid := fun i hi => by
         obtain rfl : i = 0 := by
           simp only [List.length_singleton, Nat.lt_one_iff] at hi; exact hi
         simp [checkStep, checkLine, checkRule2]
       nonempty := by simp }, by simp [substVar_rel]⟩
  | .imp φ₁ φ₂ =>
    let ⟨c1, hc1⟩ := flattenSubstCert x y φ₁
    let ⟨c2, hc2⟩ := flattenSubstCert x y φ₂
    let off := c1.lines.length
    let pf12 := c1.lines ++ c2.lines.map (shiftLine off)
    let l : ProofLine :=
      { rule := 3, n1 := x, n2 := y, n3 := off - 1, n4 := off + (c2.lines.length - 1)
        f1 := .imp φ₁ φ₂, f2 := .imp (substVar x y φ₁) (substVar x y φ₂) }
    have hstep : checkStep (pf12 ++ [l]) pf12.length = true := by
      dsimp only [checkStep, checkLine]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      simp only [List.getElem?_cons_zero, checkRule3, l]
      rw [prevLine_last_left c1 c2 l, prevLine_last_right c1 c2 l]
      rcases hc1 with ⟨h1r, h1n1, h1n2, h1f1, h1f2⟩
      rcases hc2 with ⟨h2r, h2n1, h2n2, h2f1, h2f2⟩
      simp [shiftLine_rule, shiftLine_n1_of_lt7 h2r, shiftLine_n2_of_lt7 h2r,
        shiftLine_f1, shiftLine_f2, h1r, h1n1, h1n2, h1f1, h1f2, h2r, h2n1, h2n2, h2f1, h2f2]
    ⟨appendSingleCert ⟨pf12, validProof_append_shift c1.valid c2.valid,
      by simp [pf12, c1.nonempty]⟩ l hstep,
      by simp [appendSingleCert, l, substVar_imp]⟩
  | .all z ψ =>
    if hzx : z = x then
      ⟨{ lines := [{
           rule := 4, n1 := x, n2 := y, n3 := z
           f1 := .all z ψ, f2 := .all z ψ, g1 := ψ }]
         valid := fun i hi => by
           obtain rfl : i = 0 := by
             simp only [List.length_singleton, Nat.lt_one_iff] at hi; exact hi
           simp [checkStep, checkLine, checkRule4, hzx]
         nonempty := by simp }, by simp [hzx, substVar_all_eq]⟩
    else if hzy : z = y then
      let w := max (max x y + 1) ψ.varBound
      have hwψ : ψ.varBound ≤ w := le_max_right _ _
      have hwx : w ≠ x := by omega
      have hwy : w ≠ y := by omega
      have hyx : y ≠ x := fun h => hzx (hzy.trans h)
      have hsub_eq : substVar z w ψ = substRaw z w ψ :=
        substVar_eq_substRaw_of_varBound_le z w ψ hwψ
      let ⟨c1, hc1⟩ := flattenSubstCert z w ψ
      let ψ₂ := substRaw z w ψ
      let ⟨c2, hc2⟩ := flattenSubstCert x y ψ₂
      let off := c1.lines.length
      let pf12 := c1.lines ++ c2.lines.map (shiftLine off)
      let l : ProofLine :=
        { rule := 6, n1 := x, n2 := y, n3 := z, n4 := w
          n5 := off - 1, n6 := off + (c2.lines.length - 1)
          f1 := .all z ψ, f2 := .all w (substVar x y (substRaw y w ψ)) }
      have hstep : checkStep (pf12 ++ [l]) pf12.length = true := by
        dsimp only [checkStep, checkLine]
        rw [List.getElem?_append_right le_rfl, Nat.sub_self]
        simp only [List.getElem?_cons_zero, checkRule6, l]
        rw [prevLine_last_left c1 c2 l, prevLine_last_right c1 c2 l]
        rcases hc1 with ⟨h1r, h1n1, h1n2, h1f1, h1f2⟩
        rcases hc2 with ⟨h2r, h2n1, h2n2, h2f1, h2f2⟩
        have hsub_eq' : substVar y w ψ = substRaw y w ψ := hzy ▸ hsub_eq
        simp [shiftLine_rule, shiftLine_n1_of_lt7 h2r, shiftLine_n2_of_lt7 h2r,
          shiftLine_f1, shiftLine_f2, h1r, h1n1, h1n2, h1f1, h1f2, h2r, h2n1, h2n2,
          h2f1, h2f2, hzy, hyx, hwx, hwy, hwψ, ψ₂, hsub_eq']
      ⟨appendSingleCert ⟨pf12, validProof_append_shift c1.valid c2.valid,
        by simp [pf12, c1.nonempty]⟩ l hstep, by
          simp only [appendSingleCert, List.getLast_append_singleton, l, true_and]
          refine ⟨by decide, ?_⟩
          rw [hzy, substVar_all_rename hyx ψ]⟩
    else
      let ⟨c1, hc1⟩ := flattenSubstCert x y ψ
      have h1pos := List.length_pos_of_ne_nil c1.nonempty
      have hlt1 : c1.lines.length - 1 < c1.lines.length := Nat.sub_lt h1pos one_pos
      let l : ProofLine :=
        { rule := 5, n1 := x, n2 := y, n3 := z, n4 := c1.lines.length - 1
          f1 := .all z ψ, f2 := .all z (substVar x y ψ) }
      have hstep : checkStep (c1.lines ++ [l]) c1.lines.length = true := by
        dsimp only [checkStep, checkLine]
        rw [List.getElem?_append_right le_rfl, Nat.sub_self]
        simp only [List.getElem?_cons_zero, checkRule5, l, prevLine?, hlt1, ↓reduceIte]
        rw [List.getElem?_append_left hlt1, List.getElem?_eq_getElem hlt1,
          ← List.getLast_eq_getElem c1.nonempty]
        rcases hc1 with ⟨h1r, h1n1, h1n2, h1f1, h1f2⟩
        simp [h1r, h1n1, h1n2, h1f1, h1f2, hzx, hzy]
      ⟨appendSingleCert c1 l hstep,
        by simp [appendSingleCert, l, substVar_all_ne hzx hzy ψ]⟩
termination_by formulaSize φ
decreasing_by
  all_goals simp only [formulaSize_imp, formulaSize_all]
  · omega
  · omega
  · omega
  · simp [substRaw_size]
  · omega

private def flattenLKCert :
    ∀ {Γ Δ : List RawFormula}, LKDeriv Γ Δ →
      { c : LinearCert //
        let last := c.lines.getLast c.nonempty
        7 ≤ last.rule ∧ last.rule ≤ 12 ∧ last.lhs = Γ ∧ last.rhs = Δ }
  | Γ, Δ, .ax φ hL hR =>
    ⟨{ lines := [{ rule := 7, lhs := Γ, rhs := Δ, f1 := φ }]
       valid := fun i hi => by
         obtain rfl : i = 0 := by
           simp only [List.length_singleton, Nat.lt_one_iff] at hi; exact hi
         simp [checkStep, checkLine, checkRule7, hL, hR]
       nonempty := by simp }, by simp⟩
  | Γ, Δ, .falsumL hL =>
    ⟨{ lines := [{ rule := 8, lhs := Γ, rhs := Δ }]
       valid := fun i hi => by
         obtain rfl : i = 0 := by
           simp only [List.length_singleton, Nat.lt_one_iff] at hi; exact hi
         simp [checkStep, checkLine, checkRule8, hL]
       nonempty := by simp }, by simp⟩
  | Γ, Δ, .impL φ ψ hmem d1 d2 =>
    let ⟨c1, hc1⟩ := flattenLKCert d1
    let ⟨c2, hc2⟩ := flattenLKCert d2
    let off := c1.lines.length
    let pf12 := c1.lines ++ c2.lines.map (shiftLine off)
    let l : ProofLine :=
      { rule := 9, n1 := off - 1, n2 := off + (c2.lines.length - 1),
        lhs := Γ, rhs := Δ, f1 := φ, f2 := ψ }
    have hstep : checkStep (pf12 ++ [l]) pf12.length = true := by
      dsimp only [checkStep, checkLine]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      simp only [List.getElem?_cons_zero, checkRule9, l]
      rw [prevLine_last_left c1 c2 l, prevLine_last_right c1 c2 l]
      rcases hc1 with ⟨h1a, h1b, h1l, h1r⟩
      rcases hc2 with ⟨h2a, h2b, h2l, h2r⟩
      simp [shiftLine_rule, shiftLine_lhs, shiftLine_rhs, h1a, h1b, h1l, h1r,
        h2a, h2b, h2l, h2r, hmem]
    ⟨appendSingleCert ⟨pf12, validProof_append_shift c1.valid c2.valid,
      by simp [pf12, c1.nonempty]⟩ l hstep,
      by simp [appendSingleCert, l]⟩
  | Γ, Δ, .impR φ ψ hmem d1 =>
    let ⟨c1, hc1⟩ := flattenLKCert d1
    have h1pos := List.length_pos_of_ne_nil c1.nonempty
    have hlt1 : c1.lines.length - 1 < c1.lines.length := Nat.sub_lt h1pos one_pos
    let l : ProofLine :=
      { rule := 10, n1 := c1.lines.length - 1, lhs := Γ, rhs := Δ, f1 := φ, f2 := ψ }
    have hstep : checkStep (c1.lines ++ [l]) c1.lines.length = true := by
      dsimp only [checkStep, checkLine]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      simp only [List.getElem?_cons_zero, checkRule10, l, prevLine?, hlt1, ↓reduceIte]
      rw [List.getElem?_append_left hlt1, List.getElem?_eq_getElem hlt1,
        ← List.getLast_eq_getElem c1.nonempty]
      rcases hc1 with ⟨h1a, h1b, h1l, h1r⟩
      simp [h1a, h1b, h1l, h1r, hmem]
    ⟨appendSingleCert c1 l hstep, by simp [appendSingleCert, l]⟩
  | Γ, Δ, .allL x t φ hmem d2 =>
    let ⟨c1, hc1⟩ := flattenSubstCert x t φ
    let ⟨c2, hc2⟩ := flattenLKCert d2
    let off := c1.lines.length
    let pf12 := c1.lines ++ c2.lines.map (shiftLine off)
    let l : ProofLine :=
      { rule := 11, n1 := x, n2 := t, n3 := off - 1, n4 := off + (c2.lines.length - 1),
        lhs := Γ, rhs := Δ, f1 := φ }
    have hstep : checkStep (pf12 ++ [l]) pf12.length = true := by
      dsimp only [checkStep, checkLine]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      simp only [List.getElem?_cons_zero, checkRule11, l]
      rw [prevLine_last_left c1 c2 l, prevLine_last_right c1 c2 l]
      rcases hc1 with ⟨h1r, h1n1, h1n2, h1f1, h1f2⟩
      rcases hc2 with ⟨h2a, h2b, h2l, h2r⟩
      simp [shiftLine_rule, shiftLine_lhs, shiftLine_rhs, h1r, h1n1, h1n2, h1f1, h1f2,
        h2a, h2b, h2l, h2r, hmem]
    ⟨appendSingleCert ⟨pf12, validProof_append_shift c1.valid c2.valid,
      by simp [pf12, c1.nonempty]⟩ l hstep,
      by simp [appendSingleCert, l]⟩
  | Γ, Δ, .allR x z φ hmem hz d2 =>
    let ⟨c1, hc1⟩ := flattenSubstCert x z φ
    let ⟨c2, hc2⟩ := flattenLKCert d2
    let off := c1.lines.length
    let pf12 := c1.lines ++ c2.lines.map (shiftLine off)
    let l : ProofLine :=
      { rule := 12, n1 := x, n2 := z, n3 := off - 1, n4 := off + (c2.lines.length - 1),
        lhs := Γ, rhs := Δ, f1 := φ }
    have hstep : checkStep (pf12 ++ [l]) pf12.length = true := by
      dsimp only [checkStep, checkLine]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      simp only [List.getElem?_cons_zero, checkRule12, l]
      rw [prevLine_last_left c1 c2 l, prevLine_last_right c1 c2 l]
      rcases hc1 with ⟨h1r, h1n1, h1n2, h1f1, h1f2⟩
      rcases hc2 with ⟨h2a, h2b, h2l, h2r⟩
      simp [shiftLine_rule, shiftLine_lhs, shiftLine_rhs, h1r, h1n1, h1n2, h1f1, h1f2,
        h2a, h2b, h2l, h2r, hmem, hz]
    ⟨appendSingleCert ⟨pf12, validProof_append_shift c1.valid c2.valid,
      by simp [pf12, c1.nonempty]⟩ l hstep,
      by simp [appendSingleCert, l]⟩

/-- Flattens a cut-free derivation of `⊢ φ` into a valid linear proof certificate. -/
theorem validProofOf_of_lkDeriv {φ : RawFormula} (d : LKDeriv [] [φ]) :
    ∃ pf : List ProofLine, ValidProofOf φ pf := by
  obtain ⟨c, hc⟩ := flattenLKCert d
  refine ⟨c.lines, c.valid, ?_⟩
  rw [List.getLast?_eq_some_getLast c.nonempty]
  exact hc

/-- For equality-free formulas `φ`, existence of a valid linear proof certificate characterizes
first-order validity. -/
theorem validProofOf_iff_foValid_of_eqFree {φ : RawFormula} (hEq : EqFree φ) :
    (∃ pf : List ProofLine, ValidProofOf φ pf) ↔
      ∀ (M : Type) (I : ℕ → List M → Prop) (v : ℕ → M), φ.Realize I v := by
  constructor
  · rintro ⟨pf, hpf⟩ M I v
    exact validProofOf_sound hpf I v
  · intro hval
    obtain ⟨d⟩ := lkDeriv_complete_of_eqFree (fun _ h => False.elim (List.not_mem_nil h))
      (fun ψ hψ => by rw [List.mem_singleton] at hψ; exact hψ ▸ hEq)
      fun I v _ => ⟨φ, List.mem_singleton_self _, hval ℕ I v⟩
    exact validProofOf_of_lkDeriv d

/-! ### Primitive Recursiveness of Verification and Recursive Enumerability -/

section Primrec

open Primrec

private theorem primrec_proofLineToRepr : Primrec proofLineToRepr :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun _ => rfl)

private theorem primrec_plRule : Primrec ProofLine.rule :=
  (fst.comp (fst.comp (fst.comp (fst.comp primrec_proofLineToRepr)))).of_eq fun _ => rfl

private theorem primrec_plN1 : Primrec ProofLine.n1 :=
  (snd.comp (fst.comp (fst.comp (fst.comp primrec_proofLineToRepr)))).of_eq fun _ => rfl

private theorem primrec_plN2 : Primrec ProofLine.n2 :=
  (fst.comp (snd.comp (fst.comp (fst.comp primrec_proofLineToRepr)))).of_eq fun _ => rfl

private theorem primrec_plN3 : Primrec ProofLine.n3 :=
  (snd.comp (snd.comp (fst.comp (fst.comp primrec_proofLineToRepr)))).of_eq fun _ => rfl

private theorem primrec_plN4 : Primrec ProofLine.n4 :=
  (fst.comp (fst.comp (snd.comp (fst.comp primrec_proofLineToRepr)))).of_eq fun _ => rfl

private theorem primrec_plN5 : Primrec ProofLine.n5 :=
  (snd.comp (fst.comp (snd.comp (fst.comp primrec_proofLineToRepr)))).of_eq fun _ => rfl

private theorem primrec_plN6 : Primrec ProofLine.n6 :=
  (fst.comp (snd.comp (snd.comp (fst.comp primrec_proofLineToRepr)))).of_eq fun _ => rfl

private theorem primrec_plArgs : Primrec ProofLine.args :=
  (snd.comp (snd.comp (snd.comp (fst.comp primrec_proofLineToRepr)))).of_eq fun _ => rfl

private theorem primrec_plLhs : Primrec ProofLine.lhs :=
  (fst.comp (fst.comp (snd.comp primrec_proofLineToRepr))).of_eq fun _ => rfl

private theorem primrec_plRhs : Primrec ProofLine.rhs :=
  (snd.comp (fst.comp (snd.comp primrec_proofLineToRepr))).of_eq fun _ => rfl

private theorem primrec_plF1 : Primrec ProofLine.f1 :=
  (fst.comp (snd.comp (snd.comp primrec_proofLineToRepr))).of_eq fun _ => rfl

private theorem primrec_plF2 : Primrec ProofLine.f2 :=
  (fst.comp (snd.comp (snd.comp (snd.comp primrec_proofLineToRepr)))).of_eq fun _ => rfl

private theorem primrec_plG1 : Primrec ProofLine.g1 :=
  (snd.comp (snd.comp (snd.comp (snd.comp primrec_proofLineToRepr)))).of_eq fun _ => rfl

private theorem primrec_mem_raw :
    PrimrecRel fun (b : RawFormula) (l : List RawFormula) => b ∈ l := by
  classical
  exact ((PrimrecRel.exists_mem_list (Primrec.eq (α := RawFormula))).swap).of_eq
    fun b l => by simp

private theorem primrec_list_raw_beq {α : Type*} [Primcodable α]
    {f g : α → List RawFormula} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a == g a :=
  (Primrec.eq.decide.comp hf hg).of_eq fun _ => Bool.eq_iff_iff.2 (by simp)

private theorem primrec_maxVarBound : Primrec maxVarBound :=
  (list_foldr Primrec.id (const 0)
    (nat_max.comp (RawFormula.primrec_varBound.comp (fst.comp snd)) (snd.comp snd)).to₂).of_eq
    fun l => (maxVarBound_eq_foldr l).symm

private theorem primrec_prevLine? :
    Primrec fun p : (List ProofLine × ℕ) × ℕ => prevLine? p.1.1 p.1.2 p.2 :=
  (ite (nat_lt.comp snd (snd.comp fst))
    (list_getElem?.comp (fst.comp fst) snd) (const none)).of_eq fun _ => rfl

private theorem primrec_optCheck {α : Type*} [Primcodable α]
    {o : α → Option ProofLine} (ho : Primrec o)
    {p : α → ProofLine → Bool} (hp : Primrec₂ p) :
    Primrec fun a => ((o a).map (p a)).getD false :=
  option_getD.comp (option_map ho hp) (const false)

private theorem primrec_prev1 (sel : ProofLine → ℕ) (hsel : Primrec sel) :
    Primrec fun p : (List ProofLine × ℕ) × ProofLine => prevLine? p.1.1 p.1.2 (sel p.2) :=
  primrec_prevLine?.comp (Primrec.pair fst (hsel.comp snd))

private theorem primrec_checkRule0 : Primrec checkRule0 :=
  (Primrec.and.comp (Primrec.beq.comp primrec_plF1 (const .falsum))
    (Primrec.beq.comp primrec_plF2 (const .falsum))).of_eq fun _ => rfl

private theorem primrec_checkRule1 : Primrec checkRule1 := by
  have hsub1 : Primrec fun l : ProofLine => if (l.n3 == l.n1) = true then l.n2 else l.n3 :=
    ite (Primrec.eq.comp (Primrec.beq.comp primrec_plN3 primrec_plN1) (const true))
      primrec_plN2 primrec_plN3
  have hsub2 : Primrec fun l : ProofLine => if (l.n4 == l.n1) = true then l.n2 else l.n4 :=
    ite (Primrec.eq.comp (Primrec.beq.comp primrec_plN4 primrec_plN1) (const true))
      primrec_plN2 primrec_plN4
  exact (Primrec.and.comp
    (Primrec.beq.comp primrec_plF1 (RawFormula.primrec_equal primrec_plN3 primrec_plN4))
    (Primrec.beq.comp primrec_plF2 (RawFormula.primrec_equal hsub1 hsub2))).of_eq fun _ => rfl

private theorem primrec_checkRule2 : Primrec checkRule2 := by
  have hmap : Primrec fun l : ProofLine => l.args.map fun a => if a = l.n1 then l.n2 else a :=
    list_map primrec_plArgs
      (ite (Primrec.eq.comp snd (primrec_plN1.comp fst))
        (primrec_plN2.comp fst) snd).to₂
  exact (Primrec.and.comp
    (Primrec.beq.comp primrec_plF1 (RawFormula.primrec_rel primrec_plN3 primrec_plArgs))
    (Primrec.beq.comp primrec_plF2 (RawFormula.primrec_rel primrec_plN3 hmap))).of_eq fun _ => rfl

private theorem primrec_checkRule4 : Primrec checkRule4 :=
  (Primrec.and.comp
    (Primrec.and.comp (Primrec.beq.comp primrec_plN3 primrec_plN1)
      (Primrec.beq.comp primrec_plF1 (RawFormula.primrec_all primrec_plN3 primrec_plG1)))
    (Primrec.beq.comp primrec_plF2 (RawFormula.primrec_all primrec_plN3 primrec_plG1))).of_eq
    fun _ => rfl

private theorem primrec_checkRule7 : Primrec checkRule7 :=
  (Primrec.and.comp
    (primrec_mem_raw.decide.comp primrec_plF1 primrec_plLhs)
    (primrec_mem_raw.decide.comp primrec_plF1 primrec_plRhs)).of_eq fun _ => rfl

private theorem primrec_checkRule8 : Primrec checkRule8 :=
  (primrec_mem_raw.decide.comp (const RawFormula.falsum) primrec_plLhs).of_eq fun _ => rfl

private abbrev Q1 := ((List ProofLine × ℕ) × ProofLine) × ProofLine
private abbrev Q2 := (((List ProofLine × ℕ) × ProofLine) × ProofLine) × ProofLine

private theorem primrec_band {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x && g x :=
  Primrec.and.comp hf hg

private theorem primrec_q2L : Primrec (fun q : Q2 => q.1.1.2) := snd.comp (fst.comp fst)
private theorem primrec_q2Li : Primrec (fun q : Q2 => q.1.2) := snd.comp fst
private theorem primrec_q2Lj : Primrec (fun q : Q2 => q.2) := snd

private theorem primrec_optCheck34 {g : Q2 → Bool} (hg : Primrec g) :
    Primrec fun p : (List ProofLine × ℕ) × ProofLine =>
      ((prevLine? p.1.1 p.1.2 p.2.n3).map fun li =>
        ((prevLine? p.1.1 p.1.2 p.2.n4).map fun lj => g ((p, li), lj)).getD false).getD false :=
  primrec_optCheck (primrec_prev1 ProofLine.n3 primrec_plN3)
    (primrec_optCheck ((primrec_prev1 ProofLine.n4 primrec_plN4).comp fst) hg.to₂).to₂

private theorem primrec_band_li_n12 {f : Q2 → Bool} (hf : Primrec f) :
    Primrec fun q : Q2 => f q && (q.1.2.n1 == q.1.1.2.n1) && (q.1.2.n2 == q.1.1.2.n2) :=
  primrec_band (primrec_band hf
    (Primrec.beq.comp (primrec_plN1.comp primrec_q2Li) (primrec_plN1.comp primrec_q2L)))
    (Primrec.beq.comp (primrec_plN2.comp primrec_q2Li) (primrec_plN2.comp primrec_q2L))

private theorem primrec_checkRule3 :
    Primrec fun p : (List ProofLine × ℕ) × ProofLine => checkRule3 p.1.1 p.1.2 p.2 := by
  have h := primrec_band_li_n12
    (primrec_band (nat_lt.decide.comp (primrec_plRule.comp primrec_q2Li) (const 7))
      (nat_lt.decide.comp (primrec_plRule.comp primrec_q2Lj) (const 7)))
  have h := primrec_band h
    (Primrec.beq.comp (primrec_plN1.comp primrec_q2Lj) (primrec_plN1.comp primrec_q2L))
  have h := primrec_band h
    (Primrec.beq.comp (primrec_plN2.comp primrec_q2Lj) (primrec_plN2.comp primrec_q2L))
  have h := primrec_band h (Primrec.beq.comp (primrec_plF1.comp primrec_q2L)
    (RawFormula.primrec_imp (primrec_plF1.comp primrec_q2Li) (primrec_plF1.comp primrec_q2Lj)))
  have h := primrec_band h (Primrec.beq.comp (primrec_plF2.comp primrec_q2L)
    (RawFormula.primrec_imp (primrec_plF2.comp primrec_q2Li) (primrec_plF2.comp primrec_q2Lj)))
  exact (primrec_optCheck34 h).of_eq fun _ => rfl

private theorem primrec_checkRule5 :
    Primrec fun p : (List ProofLine × ℕ) × ProofLine => checkRule5 p.1.1 p.1.2 p.2 := by
  have hp4 := primrec_prev1 ProofLine.n4 primrec_plN4
  have hpl : Primrec (fun q : Q1 => q.1.2) := snd.comp fst
  have hpli : Primrec (fun q : Q1 => q.2) := snd
  have h := primrec_band (nat_lt.decide.comp (primrec_plRule.comp hpli) (const 7))
    (Primrec.not.comp (Primrec.beq.comp (primrec_plN3.comp hpl) (primrec_plN1.comp hpl)))
  have h := primrec_band h
    (Primrec.not.comp (Primrec.beq.comp (primrec_plN3.comp hpl) (primrec_plN2.comp hpl)))
  have h := primrec_band h (Primrec.beq.comp (primrec_plN1.comp hpli) (primrec_plN1.comp hpl))
  have h := primrec_band h (Primrec.beq.comp (primrec_plN2.comp hpli) (primrec_plN2.comp hpl))
  have h := primrec_band h (Primrec.beq.comp (primrec_plF1.comp hpl)
    (RawFormula.primrec_all (primrec_plN3.comp hpl) (primrec_plF1.comp hpli)))
  have h := primrec_band h (Primrec.beq.comp (primrec_plF2.comp hpl)
    (RawFormula.primrec_all (primrec_plN3.comp hpl) (primrec_plF2.comp hpli)))
  exact (primrec_optCheck hp4 h.to₂).of_eq fun _ => rfl

private theorem primrec_checkRule6 :
    Primrec fun p : (List ProofLine × ℕ) × ProofLine => checkRule6 p.1.1 p.1.2 p.2 := by
  have hp5 := primrec_prev1 ProofLine.n5 primrec_plN5
  have hp6 := primrec_prev1 ProofLine.n6 primrec_plN6
  have hpl : Primrec (fun q : Q2 => q.1.1.2) := snd.comp (fst.comp fst)
  have hpli : Primrec (fun q : Q2 => q.1.2) := snd.comp fst
  have hplj : Primrec (fun q : Q2 => q.2) := snd
  have h := primrec_band (nat_lt.decide.comp (primrec_plRule.comp hpli) (const 7))
    (nat_lt.decide.comp (primrec_plRule.comp hplj) (const 7))
  have h := primrec_band h
    (Primrec.not.comp (Primrec.beq.comp (primrec_plN3.comp hpl) (primrec_plN1.comp hpl)))
  have h := primrec_band h (Primrec.beq.comp (primrec_plN3.comp hpl) (primrec_plN2.comp hpl))
  have h := primrec_band h (nat_le.decide.comp
    (RawFormula.primrec_varBound.comp (primrec_plF1.comp hpli)) (primrec_plN4.comp hpl))
  have h := primrec_band h
    (Primrec.not.comp (Primrec.beq.comp (primrec_plN4.comp hpl) (primrec_plN1.comp hpl)))
  have h := primrec_band h
    (Primrec.not.comp (Primrec.beq.comp (primrec_plN4.comp hpl) (primrec_plN2.comp hpl)))
  have h := primrec_band h (Primrec.beq.comp (primrec_plN1.comp hpli) (primrec_plN3.comp hpl))
  have h := primrec_band h (Primrec.beq.comp (primrec_plN2.comp hpli) (primrec_plN4.comp hpl))
  have h := primrec_band h (Primrec.beq.comp (primrec_plN1.comp hplj) (primrec_plN1.comp hpl))
  have h := primrec_band h (Primrec.beq.comp (primrec_plN2.comp hplj) (primrec_plN2.comp hpl))
  have h := primrec_band h (Primrec.beq.comp (primrec_plF1.comp hplj) (primrec_plF2.comp hpli))
  have h := primrec_band h (Primrec.beq.comp (primrec_plF1.comp hpl)
    (RawFormula.primrec_all (primrec_plN3.comp hpl) (primrec_plF1.comp hpli)))
  have h := primrec_band h (Primrec.beq.comp (primrec_plF2.comp hpl)
    (RawFormula.primrec_all (primrec_plN4.comp hpl) (primrec_plF2.comp hplj)))
  exact (primrec_optCheck hp5 (primrec_optCheck (hp6.comp fst) h.to₂).to₂).of_eq fun _ => rfl

private theorem primrec_checkRule9 :
    Primrec fun p : (List ProofLine × ℕ) × ProofLine => checkRule9 p.1.1 p.1.2 p.2 := by
  have hp1 := primrec_prev1 ProofLine.n1 primrec_plN1
  have hp2 := primrec_prev1 ProofLine.n2 primrec_plN2
  have hpl : Primrec (fun q : Q2 => q.1.1.2) := snd.comp (fst.comp fst)
  have hpli : Primrec (fun q : Q2 => q.1.2) := snd.comp fst
  have hplj : Primrec (fun q : Q2 => q.2) := snd
  have h := primrec_band (nat_le.decide.comp (const 7) (primrec_plRule.comp hpli))
    (nat_le.decide.comp (primrec_plRule.comp hpli) (const 12))
  have h := primrec_band h (nat_le.decide.comp (const 7) (primrec_plRule.comp hplj))
  have h := primrec_band h (nat_le.decide.comp (primrec_plRule.comp hplj) (const 12))
  have h := primrec_band h (primrec_mem_raw.decide.comp
    (RawFormula.primrec_imp (primrec_plF1.comp hpl) (primrec_plF2.comp hpl))
    (primrec_plLhs.comp hpl))
  have h := primrec_band h (primrec_list_raw_beq (primrec_plLhs.comp hpli) (primrec_plLhs.comp hpl))
  have h := primrec_band h (primrec_list_raw_beq (primrec_plRhs.comp hpli)
    (list_append.comp (primrec_plRhs.comp hpl) (list_cons.comp (primrec_plF1.comp hpl) (const []))))
  have h := primrec_band h (primrec_list_raw_beq (primrec_plLhs.comp hplj)
    (list_append.comp (primrec_plLhs.comp hpl) (list_cons.comp (primrec_plF2.comp hpl) (const []))))
  have h := primrec_band h (primrec_list_raw_beq (primrec_plRhs.comp hplj) (primrec_plRhs.comp hpl))
  exact (primrec_optCheck hp1 (primrec_optCheck (hp2.comp fst) h.to₂).to₂).of_eq fun _ => rfl

private theorem primrec_checkRule10 :
    Primrec fun p : (List ProofLine × ℕ) × ProofLine => checkRule10 p.1.1 p.1.2 p.2 := by
  have hp1 := primrec_prev1 ProofLine.n1 primrec_plN1
  have hpl : Primrec (fun q : Q1 => q.1.2) := snd.comp fst
  have hpli : Primrec (fun q : Q1 => q.2) := snd
  have h := primrec_band (nat_le.decide.comp (const 7) (primrec_plRule.comp hpli))
    (nat_le.decide.comp (primrec_plRule.comp hpli) (const 12))
  have h := primrec_band h (primrec_mem_raw.decide.comp
    (RawFormula.primrec_imp (primrec_plF1.comp hpl) (primrec_plF2.comp hpl))
    (primrec_plRhs.comp hpl))
  have h := primrec_band h (primrec_list_raw_beq (primrec_plLhs.comp hpli)
    (list_append.comp (primrec_plLhs.comp hpl) (list_cons.comp (primrec_plF1.comp hpl) (const []))))
  have h := primrec_band h (primrec_list_raw_beq (primrec_plRhs.comp hpli)
    (list_append.comp (primrec_plRhs.comp hpl) (list_cons.comp (primrec_plF2.comp hpl) (const []))))
  exact (primrec_optCheck hp1 h.to₂).of_eq fun _ => rfl

private theorem primrec_checkRule11 :
    Primrec fun p : (List ProofLine × ℕ) × ProofLine => checkRule11 p.1.1 p.1.2 p.2 := by
  have h := primrec_band (nat_lt.decide.comp (primrec_plRule.comp primrec_q2Li) (const 7))
    (nat_le.decide.comp (const 7) (primrec_plRule.comp primrec_q2Lj))
  have h := primrec_band h (nat_le.decide.comp (primrec_plRule.comp primrec_q2Lj) (const 12))
  have h := primrec_band h (primrec_mem_raw.decide.comp
    (RawFormula.primrec_all (primrec_plN1.comp primrec_q2L) (primrec_plF1.comp primrec_q2L))
    (primrec_plLhs.comp primrec_q2L))
  have h := primrec_band_li_n12 h
  have h := primrec_band h
    (Primrec.beq.comp (primrec_plF1.comp primrec_q2Li) (primrec_plF1.comp primrec_q2L))
  have h := primrec_band h (primrec_list_raw_beq (primrec_plLhs.comp primrec_q2Lj)
    (list_append.comp (primrec_plLhs.comp primrec_q2L)
      (list_cons.comp (primrec_plF2.comp primrec_q2Li) (const []))))
  have h := primrec_band h
    (primrec_list_raw_beq (primrec_plRhs.comp primrec_q2Lj) (primrec_plRhs.comp primrec_q2L))
  exact (primrec_optCheck34 h).of_eq fun _ => rfl

private theorem primrec_checkRule12 :
    Primrec fun p : (List ProofLine × ℕ) × ProofLine => checkRule12 p.1.1 p.1.2 p.2 := by
  have h := primrec_band (nat_lt.decide.comp (primrec_plRule.comp primrec_q2Li) (const 7))
    (nat_le.decide.comp (const 7) (primrec_plRule.comp primrec_q2Lj))
  have h := primrec_band h (nat_le.decide.comp (primrec_plRule.comp primrec_q2Lj) (const 12))
  have h := primrec_band h (primrec_mem_raw.decide.comp
    (RawFormula.primrec_all (primrec_plN1.comp primrec_q2L) (primrec_plF1.comp primrec_q2L))
    (primrec_plRhs.comp primrec_q2L))
  have h := primrec_band h (nat_le.decide.comp
    (primrec_maxVarBound.comp
      (list_append.comp (primrec_plLhs.comp primrec_q2L) (primrec_plRhs.comp primrec_q2L)))
    (primrec_plN2.comp primrec_q2L))
  have h := primrec_band_li_n12 h
  have h := primrec_band h
    (Primrec.beq.comp (primrec_plF1.comp primrec_q2Li) (primrec_plF1.comp primrec_q2L))
  have h := primrec_band h
    (primrec_list_raw_beq (primrec_plLhs.comp primrec_q2Lj) (primrec_plLhs.comp primrec_q2L))
  have h := primrec_band h (primrec_list_raw_beq (primrec_plRhs.comp primrec_q2Lj)
    (list_append.comp (primrec_plRhs.comp primrec_q2L)
      (list_cons.comp (primrec_plF2.comp primrec_q2Li) (const []))))
  exact (primrec_optCheck34 h).of_eq fun _ => rfl

private theorem primrec_checkLine :
    Primrec fun p : (List ProofLine × ℕ) × ProofLine => checkLine p.1.1 p.1.2 p.2 := by
  let P := (List ProofLine × ℕ) × ProofLine
  have hr : ∀ k : ℕ, Primrec fun p : P => decide (p.2.rule = k) :=
    fun k => (Primrec.eq.comp (primrec_plRule.comp snd) (const k)).decide
  have hcond : Primrec fun p : P =>
      bif decide (p.2.rule = 0) then checkRule0 p.2
      else bif decide (p.2.rule = 1) then checkRule1 p.2
      else bif decide (p.2.rule = 2) then checkRule2 p.2
      else bif decide (p.2.rule = 3) then checkRule3 p.1.1 p.1.2 p.2
      else bif decide (p.2.rule = 4) then checkRule4 p.2
      else bif decide (p.2.rule = 5) then checkRule5 p.1.1 p.1.2 p.2
      else bif decide (p.2.rule = 6) then checkRule6 p.1.1 p.1.2 p.2
      else bif decide (p.2.rule = 7) then checkRule7 p.2
      else bif decide (p.2.rule = 8) then checkRule8 p.2
      else bif decide (p.2.rule = 9) then checkRule9 p.1.1 p.1.2 p.2
      else bif decide (p.2.rule = 10) then checkRule10 p.1.1 p.1.2 p.2
      else bif decide (p.2.rule = 11) then checkRule11 p.1.1 p.1.2 p.2
      else bif decide (p.2.rule = 12) then checkRule12 p.1.1 p.1.2 p.2
      else false :=
    cond (hr 0) (primrec_checkRule0.comp snd) <|
    cond (hr 1) (primrec_checkRule1.comp snd) <|
    cond (hr 2) (primrec_checkRule2.comp snd) <|
    cond (hr 3) primrec_checkRule3 <|
    cond (hr 4) (primrec_checkRule4.comp snd) <|
    cond (hr 5) primrec_checkRule5 <|
    cond (hr 6) primrec_checkRule6 <|
    cond (hr 7) (primrec_checkRule7.comp snd) <|
    cond (hr 8) (primrec_checkRule8.comp snd) <|
    cond (hr 9) primrec_checkRule9 <|
    cond (hr 10) primrec_checkRule10 <|
    cond (hr 11) primrec_checkRule11 <|
    cond (hr 12) primrec_checkRule12 (const false)
  refine hcond.of_eq fun ⟨⟨pf, idx⟩, l⟩ => ?_
  by_cases hgt : 12 < l.rule
  · rw [checkLine_gt12 hgt]
    simp [show l.rule ≠ 0 by omega, show l.rule ≠ 1 by omega, show l.rule ≠ 2 by omega,
      show l.rule ≠ 3 by omega, show l.rule ≠ 4 by omega, show l.rule ≠ 5 by omega,
      show l.rule ≠ 6 by omega, show l.rule ≠ 7 by omega, show l.rule ≠ 8 by omega,
      show l.rule ≠ 9 by omega, show l.rule ≠ 10 by omega, show l.rule ≠ 11 by omega,
      show l.rule ≠ 12 by omega]
  have hcases : l.rule = 0 ∨ l.rule = 1 ∨ l.rule = 2 ∨ l.rule = 3 ∨ l.rule = 4 ∨
      l.rule = 5 ∨ l.rule = 6 ∨ l.rule = 7 ∨ l.rule = 8 ∨ l.rule = 9 ∨ l.rule = 10 ∨
      l.rule = 11 ∨ l.rule = 12 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [checkLine, h]

/-- `checkStep` is primitive recursive. -/
theorem primrec₂_checkStep : Primrec₂ checkStep :=
  (option_casesOn (list_getElem?.comp fst snd) (const false) primrec_checkLine.to₂).of_eq
    fun ⟨pf, idx⟩ => by
      dsimp only [checkStep]
      cases pf[idx]? <;> rfl

private theorem computablePred_validProofOf :
    ComputablePred (Function.uncurry ValidProofOf) := by
  have hval_step : ComputablePred (Function.uncurry fun (x : RawFormula × List ProofLine) i =>
      checkStep x.2 i = true) :=
    (Primrec.eq.comp (primrec₂_checkStep.comp (snd.comp fst) snd) (const true)).computablePred
  have hval : ComputablePred fun x : RawFormula × List ProofLine => ValidProof x.2 :=
    ComputablePred.forall_lt hval_step (Computable.list_length.comp Computable.snd)
  let checkLast : RawFormula × List ProofLine → Bool := fun x =>
    x.2.reverse.head?.casesOn false fun l =>
      decide (7 ≤ l.rule) && decide (l.rule ≤ 12) &&
        (l.lhs == []) && (l.rhs == [x.1])
  let innerLast : (RawFormula × List ProofLine) × ProofLine → Bool := fun p =>
    decide (7 ≤ p.2.rule) && decide (p.2.rule ≤ 12) &&
      (p.2.lhs == []) && (p.2.rhs == [p.1.1])
  have hinnerLast : Primrec innerLast :=
    Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (nat_le.decide.comp (const 7) (primrec_plRule.comp snd))
          (nat_le.decide.comp (primrec_plRule.comp snd) (const 12)))
        (primrec_list_raw_beq (primrec_plLhs.comp snd) (const [])))
      (primrec_list_raw_beq (primrec_plRhs.comp snd)
        (list_cons.comp (fst.comp fst) (const [])))
  have hlast_prim : Primrec checkLast :=
    (option_casesOn (list_head?.comp (list_reverse.comp snd)) (const false)
      hinnerLast.to₂).of_eq fun _ => rfl
  have hlast : ComputablePred fun x : RawFormula × List ProofLine =>
      match x.2.getLast? with
      | none => False
      | some l => 7 ≤ l.rule ∧ l.rule ≤ 12 ∧ l.lhs = [] ∧ l.rhs = [x.1] :=
    (Primrec.eq.comp hlast_prim (const true)).computablePred.of_eq fun ⟨φ, pf⟩ => by
      dsimp only [checkLast]
      rw [← List.head?_reverse]
      cases pf.reverse.head? <;> simp [and_assoc]
  exact (hval.and hlast).of_eq fun _ => Iff.rfl

/-- **First-order validity of equality-free formulas via `ValidProofOf` is recursively
enumerable**: existential search over linear proof certificates `pf : List ProofLine`. -/
theorem rePred_validProofOf :
    REPred fun φ : RawFormula => ∃ pf : List ProofLine, ValidProofOf φ pf :=
  ComputablePred.rePred_exists computablePred_validProofOf

end Primrec

end Papers.arxiv_2112_14605

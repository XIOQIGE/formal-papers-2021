module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravanthi Chede, Anil Shukla, "Extending
   Merge Resolution to a Family of Proof Systems", arXiv:2112.11044,
   https://arxiv.org/abs/2112.11044. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.QBF
public import CslibFrontier.Logics.Propositional.Resolution
public import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Core Definitions for Generalized Merge Resolution (`MRes-R`)

This module formalizes the foundational objects of `arXiv:2112.11044` (Sections 2 and 3,
`samplepaper.tex:227-467`):

- Closed prenex CNF QBFs (`PCNF`) bridged to `Cslib.Logic.PL.QBF` and `Cslib.Logic.PL.CNF`.
- Partial assignments, partial universal strategies, consistency (`≃`, Definition 1),
  union (`∘`, Definition 2), and if-else (`⋈`, Definition 3, ).
- Universal countermodels (winning strategies) and their game equivalence with QBF falsity.
- Complete strategy representations (`StrategyRepr`), `MRes-R` derivations and refutations
  (Section 3.2), derivation graphs, and `S`-regularity.

## Main definitions

- `Papers.arxiv_2112_11044.PCNF`: prenex CNF quantified Boolean formula.
- `Papers.arxiv_2112_11044.OptConsistent`, `Papers.arxiv_2112_11044.PartialAssign.Consistent`:
  consistency of partial assignments and strategy values.
- `Papers.arxiv_2112_11044.Strategy.Consistent`, `Papers.arxiv_2112_11044.Strategy.union`,
  `Papers.arxiv_2112_11044.Strategy.ite`: operations on partial universal strategies.
- `Papers.arxiv_2112_11044.StrategyRepr`: complete representation of finite strategy functions.
- `Papers.arxiv_2112_11044.MResRProof`, `Papers.arxiv_2112_11044.MResRRefutation`:
  generalized Merge Resolution derivations and refutations.
- `Papers.arxiv_2112_11044.IsRegularOn`, `Papers.arxiv_2112_11044.IsRegular`:
  regularity of derivations with respect to a subset of existential variables.

## Main results

- `Papers.arxiv_2112_11044.PCNF.WellFormed.isFalse_iff_exists_countermodel`: game
  characterization of false closed prenex CNF QBFs.
- `Papers.arxiv_2112_11044.MResRProof.dependsOnlyOn`: strategies in any `MRes-R` derivation
  depend only on existential variables strictly left of the universal variable in the prefix.
-/

public section

namespace Papers.arxiv_2112_11044

open Cslib.Logic.PL

universe u v

/-! ### Clauses and non-tautologicality -/

section Clauses

variable {V : Type v}

/-- A clause is non-tautological if it contains no complementary pair of literals. -/
@[expose] def ClauseNonTautological (c : Clause V) : Prop :=
  ∀ x : V, ¬((x, true) ∈ c ∧ (x, false) ∈ c)

/-- Characterization of `ClauseNonTautological`. -/
theorem clauseNonTautological_iff {c : Clause V} :
    ClauseNonTautological c ↔ ∀ x : V, ¬((x, true) ∈ c ∧ (x, false) ∈ c) :=
  Iff.rfl

/-- The empty clause is non-tautological. -/
@[simp] theorem clauseNonTautological_nil : ClauseNonTautological ([] : Clause V) := by
  intro x ⟨h, _⟩
  exact List.not_mem_nil h

/-- A subclause of a non-tautological clause is non-tautological. -/
theorem ClauseNonTautological.subset {c d : Clause V} (hd : ClauseNonTautological d)
    (hcd : ∀ l ∈ c, l ∈ d) : ClauseNonTautological c :=
  fun x ⟨ht, hf⟩ ↦ hd x ⟨hcd _ ht, hcd _ hf⟩

/-- Every non-tautological clause admits a complete assignment falsifying it. -/
theorem ClauseNonTautological.exists_eval_false {c : Clause V} (h : ClauseNonTautological c) :
    ∃ α : V → Bool, c.eval α = false := by
  classical
  refine ⟨fun x ↦ decide ((x, false) ∈ c), ?_⟩
  rw [Bool.eq_false_iff]
  intro hev
  obtain ⟨⟨x, b⟩, hmem, hval⟩ := (Clause.eval_eq_true_iff _ _).1 hev
  cases b
  · simp [hmem] at hval
  · simp only [decide_eq_true_eq] at hval
    exact h x ⟨hmem, hval⟩

/-- The finite set of distinct variables appearing in a clause. -/
@[expose] def clauseVarsFinset [DecidableEq V] (c : Clause V) : Finset V :=
  (c.map Prod.fst).toFinset

/-- The variable width of a clause (`width(C) = |vars(C)|`). -/
@[expose] def clauseVarWidth [DecidableEq V] (c : Clause V) : ℕ :=
  (clauseVarsFinset c).card

/-- `clauseVarWidth` equals the cardinality of `clauseVarsFinset`. -/
theorem clauseVarWidth_eq_card [DecidableEq V] (c : Clause V) :
    clauseVarWidth c = (clauseVarsFinset c).card := rfl

/-- Membership in `clauseVarsFinset`. -/
theorem mem_clauseVarsFinset_iff [DecidableEq V] {c : Clause V} {x : V} :
    x ∈ clauseVarsFinset c ↔ ∃ b : Bool, (x, b) ∈ c := by
  simp only [clauseVarsFinset, List.mem_toFinset, List.mem_map, Prod.exists]
  exact ⟨fun ⟨y, b, h, hy⟩ ↦ ⟨b, hy ▸ h⟩, fun ⟨b, h⟩ ↦ ⟨x, b, h, rfl⟩⟩

/-- The empty clause has empty variable set. -/
@[simp] theorem clauseVarsFinset_nil [DecidableEq V] :
    clauseVarsFinset ([] : Clause V) = ∅ := by
  simp [clauseVarsFinset]

/-- The empty clause has variable width `0`. -/
@[simp] theorem clauseVarWidth_nil [DecidableEq V] :
    clauseVarWidth ([] : Clause V) = 0 := by
  simp [clauseVarWidth]

/-- Every literal of a clause contributes its variable to `clauseVarsFinset`. -/
theorem fst_mem_clauseVarsFinset [DecidableEq V] {c : Clause V} {l : Literal V} (hl : l ∈ c) :
    l.1 ∈ clauseVarsFinset c :=
  mem_clauseVarsFinset_iff.2 ⟨l.2, hl⟩

end Clauses

/-! ### Closed prenex CNF QBFs -/

/-- A prenex CNF quantified Boolean formula `Q.φ`: `prefixList` lists `(var, isExistential)` from
outermost to innermost (`true` for `∃`, `false` for `∀`), and `matrix` is the CNF matrix. -/
@[ext]
structure PCNF (V : Type v) where
  /-- Quantifier prefix from outermost to innermost (`true` = `∃`, `false` = `∀`). -/
  prefixList : List (V × Bool)
  /-- Conjunctive normal form matrix. -/
  matrix : CNF V

namespace PCNF

section NoDec

variable {V : Type v}

/-- Prefix a `QBF` by a list of `(var, isExistential)` quantifiers from outermost to innermost. -/
@[expose] def quantify : List (V × Bool) → QBF V → QBF V
  | [], φ => φ
  | (x, true) :: qs, φ => QBF.ex x (quantify qs φ)
  | (x, false) :: qs, φ => QBF.all x (quantify qs φ)

/-- `quantify` on an empty prefix is the identity. -/
@[simp] theorem quantify_nil (φ : QBF V) : quantify [] φ = φ := rfl

/-- `quantify` prepends an existential quantifier for `(x, true)`. -/
@[simp] theorem quantify_cons_true (x : V) (qs : List (V × Bool)) (φ : QBF V) :
    quantify ((x, true) :: qs) φ = QBF.ex x (quantify qs φ) := rfl

/-- `quantify` prepends a universal quantifier for `(x, false)`. -/
@[simp] theorem quantify_cons_false (x : V) (qs : List (V × Bool)) (φ : QBF V) :
    quantify ((x, false) :: qs) φ = QBF.all x (quantify qs φ) := rfl

/-- Convert a prenex CNF QBF to a `Cslib.Logic.PL.QBF`. -/
@[expose] def toQBF (Φ : PCNF V) : QBF V :=
  quantify Φ.prefixList (QBF.ofCNF Φ.matrix)

/-- Expansion of `PCNF.toQBF` in terms of `quantify`. -/
theorem toQBF_eq_quantify (Φ : PCNF V) :
    Φ.toQBF = quantify Φ.prefixList (QBF.ofCNF Φ.matrix) := rfl

/-- Variables declared in the quantifier prefix. -/
@[expose] def prefixVars (Φ : PCNF V) : List V :=
  Φ.prefixList.map Prod.fst

/-- `prefixVars` equals the first-projection list of `prefixList`. -/
theorem prefixVars_eq_map (Φ : PCNF V) : Φ.prefixVars = Φ.prefixList.map Prod.fst := rfl

/-- Length of `prefixVars` equals length of `prefixList`. -/
@[simp] theorem prefixVars_length (Φ : PCNF V) :
    Φ.prefixVars.length = Φ.prefixList.length := List.length_map ..

/-- `x` is an existential variable of `Φ`. -/
@[expose] def isExistential (Φ : PCNF V) (x : V) : Prop :=
  (x, true) ∈ Φ.prefixList

/-- Characterization of `PCNF.isExistential`. -/
theorem isExistential_iff_mem (Φ : PCNF V) (x : V) :
    Φ.isExistential x ↔ (x, true) ∈ Φ.prefixList := Iff.rfl

/-- `u` is a universal variable of `Φ`. -/
@[expose] def isUniversal (Φ : PCNF V) (u : V) : Prop :=
  (u, false) ∈ Φ.prefixList

/-- Characterization of `PCNF.isUniversal`. -/
theorem isUniversal_iff_mem (Φ : PCNF V) (u : V) :
    Φ.isUniversal u ↔ (u, false) ∈ Φ.prefixList := Iff.rfl

/-- A prenex CNF QBF is well-formed when prefix variables are distinct, every matrix literal uses a
quantified variable, and every matrix clause is non-tautological. -/
structure WellFormed (Φ : PCNF V) : Prop where
  /-- All variables in the quantifier prefix are distinct. -/
  nodup_prefix : Φ.prefixVars.Nodup
  /-- Every variable occurring in the matrix is bound by the prefix. -/
  closed_matrix : ∀ c ∈ Φ.matrix, ∀ l ∈ c, l.1 ∈ Φ.prefixVars
  /-- No clause in the matrix is tautological. -/
  nonTaut_matrix : ∀ c ∈ Φ.matrix, ClauseNonTautological c

/-- Every variable in a prefix is either existential or universal. -/
theorem mem_prefixVars_iff {Φ : PCNF V} {x : V} :
    x ∈ Φ.prefixVars ↔ Φ.isExistential x ∨ Φ.isUniversal x := by
  simp only [prefixVars, List.mem_map, Prod.exists, Bool.exists_bool, isExistential, isUniversal]
  constructor
  · rintro ⟨a, (⟨h, rfl⟩ | ⟨h, rfl⟩)⟩
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact ⟨x, Or.inr ⟨h, rfl⟩⟩
    · exact ⟨x, Or.inl ⟨h, rfl⟩⟩

/-- A variable in a well-formed prefix cannot be both existential and universal. -/
theorem WellFormed.not_existential_and_universal {Φ : PCNF V} (h : Φ.WellFormed) {x : V}
    (he : Φ.isExistential x) (hu : Φ.isUniversal x) : False := by
  have h1 : ∀ l : List (V × Bool), (l.map Prod.fst).Nodup → (x, true) ∈ l → (x, false) ∈ l →
      False := by
    intro l hnd ht hf
    induction l with
    | nil => cases ht
    | cons p l ih =>
      rcases p with ⟨y, b⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.1 ht with hteq | ht' <;> rcases List.mem_cons.1 hf with hfeq | hf'
      · cases hteq; cases hfeq
      · cases hteq
        exact hnd.1 (List.mem_map.2 ⟨(x, false), hf', rfl⟩)
      · cases hfeq
        exact hnd.1 (List.mem_map.2 ⟨(x, true), ht', rfl⟩)
      · exact ih hnd.2 ht' hf'
  exact h1 Φ.prefixList h.nodup_prefix he hu

end NoDec

section WithDec

variable {V : Type v} [DecidableEq V]

/-- Truth of a closed prenex CNF QBF. -/
@[expose] def IsTrue (Φ : PCNF V) : Prop :=
  Φ.toQBF.eval (fun _ ↦ false) = true

/-- Falsity of a closed prenex CNF QBF. -/
@[expose] def IsFalse (Φ : PCNF V) : Prop :=
  Φ.toQBF.eval (fun _ ↦ false) = false

/-- Characterization of `PCNF.IsFalse` via `toQBF.eval`. -/
theorem isFalse_iff_eval (Φ : PCNF V) :
    Φ.IsFalse ↔ Φ.toQBF.eval (fun _ ↦ false) = false := Iff.rfl

/-- Characterization of `PCNF.IsFalse` via `quantify`. -/
theorem isFalse_iff_quantify (Φ : PCNF V) :
    Φ.IsFalse ↔ (quantify Φ.prefixList (QBF.ofCNF Φ.matrix)).eval (fun _ ↦ false) = false :=
  Iff.rfl

instance (Φ : PCNF V) : DecidablePred Φ.isExistential :=
  fun x ↦ inferInstanceAs (Decidable ((x, true) ∈ Φ.prefixList))

instance (Φ : PCNF V) : DecidablePred Φ.isUniversal :=
  fun u ↦ inferInstanceAs (Decidable ((u, false) ∈ Φ.prefixList))

/-- Position of a variable in the quantifier prefix. -/
@[expose] def varIndex (Φ : PCNF V) (x : V) : ℕ :=
  Φ.prefixVars.idxOf x

/-- `varIndex` equals the list index in `prefixVars`. -/
theorem varIndex_eq_idxOf (Φ : PCNF V) (x : V) :
    Φ.varIndex x = Φ.prefixVars.idxOf x := rfl

/-- `x` occurs strictly to the left of `y` in the quantifier prefix (`x <_Q y`). -/
@[expose] def ltQ (Φ : PCNF V) (x y : V) : Prop :=
  Φ.varIndex x < Φ.varIndex y

/-- Characterization of `PCNF.ltQ` via `varIndex`. -/
theorem ltQ_iff_varIndex (Φ : PCNF V) (x y : V) :
    Φ.ltQ x y ↔ Φ.varIndex x < Φ.varIndex y := Iff.rfl

instance (Φ : PCNF V) (x y : V) : Decidable (Φ.ltQ x y) :=
  inferInstanceAs (Decidable (Φ.varIndex x < Φ.varIndex y))

/-- The finite set `L_Q(u)` of existential variables to the left of `u` in the prefix. -/
@[expose] def leftExistentials (Φ : PCNF V) (u : V) : Finset V :=
  ((Φ.prefixList.take (Φ.varIndex u)).filterMap fun p ↦ if p.2 then some p.1 else none).toFinset

/-- The finite set of all universal variables in the prefix. -/
@[expose] def universalVars (Φ : PCNF V) : Finset V :=
  (Φ.prefixList.filterMap fun p ↦ if !p.2 then some p.1 else none).toFinset

/-- The finite set of all existential variables in the prefix. -/
@[expose] def existentialVars (Φ : PCNF V) : Finset V :=
  (Φ.prefixList.filterMap fun p ↦ if p.2 then some p.1 else none).toFinset

/-- Existential subclause of `c`: retains only existential literals of `Φ`. -/
@[expose] def existentialSubclause (Φ : PCNF V) (c : Clause V) : Clause V :=
  c.filter fun l ↦ decide (Φ.isExistential l.1)

/-- `existentialSubclause` equals filtering by existential variables. -/
theorem existentialSubclause_eq_filter (Φ : PCNF V) (c : Clause V) :
    Φ.existentialSubclause c = c.filter (fun l ↦ decide (Φ.isExistential l.1)) := rfl

/-- `existentialSubclause` of the empty clause is empty. -/
@[simp] theorem existentialSubclause_nil (Φ : PCNF V) :
    Φ.existentialSubclause [] = [] := rfl

/-- `existentialSubclause` on a cons clause. -/
theorem existentialSubclause_cons (Φ : PCNF V) (l : Literal V) (c : Clause V) :
    Φ.existentialSubclause (l :: c) =
      if Φ.isExistential l.1 then l :: Φ.existentialSubclause c
      else Φ.existentialSubclause c := by
  by_cases h : Φ.isExistential l.1 <;> simp [existentialSubclause, h]

/-- Falsifying `u`-literal for a clause `c`: `some false` (`0`) if `u ∈ c`, `some true` (`1`) if
`¬u ∈ c`, and `none` (`*`) if `u ∉ vars(c)`. -/
@[expose] def falsifyingLit (c : Clause V) (u : V) : Option Bool :=
  if (u, true) ∈ c then some false
  else if (u, false) ∈ c then some true
  else none

/-- `falsifyingLit` returns `some false` when `(u, true) ∈ c`. -/
theorem falsifyingLit_eq_some_false {c : Clause V} {u : V} (h : (u, true) ∈ c) :
    falsifyingLit c u = some false := by
  simp [falsifyingLit, h]

/-- `falsifyingLit` returns `some true` when `(u, true) ∉ c` and `(u, false) ∈ c`. -/
theorem falsifyingLit_eq_some_true {c : Clause V} {u : V} (ht : (u, true) ∉ c)
    (hf : (u, false) ∈ c) : falsifyingLit c u = some true := by
  simp [falsifyingLit, ht, hf]

/-- `falsifyingLit` returns `none` when neither polarity of `u` occurs in `c`. -/
theorem falsifyingLit_eq_none {c : Clause V} {u : V} (ht : (u, true) ∉ c)
    (hf : (u, false) ∉ c) : falsifyingLit c u = none := by
  simp [falsifyingLit, ht, hf]

/-- Conditional expansion of `falsifyingLit`. -/
theorem falsifyingLit_eq_ite (c : Clause V) (u : V) :
    falsifyingLit c u =
      if (u, true) ∈ c then some false
      else if (u, false) ∈ c then some true
      else none := rfl

/-- Free variables of `quantify qs φ`. -/
theorem freeVars_quantify (qs : List (V × Bool)) (φ : QBF V) :
    (quantify qs φ).freeVars = φ.freeVars \ (qs.map Prod.fst).toFinset := by
  induction qs with
  | nil => simp [quantify]
  | cons q qs ih =>
    rcases q with ⟨x, b⟩
    cases b <;> simp only [quantify, QBF.freeVars_ex, QBF.freeVars_all, ih, List.map_cons,
      List.toFinset_cons] <;> ext y <;> simp <;> tauto

/-- Every well-formed `PCNF` translates to a closed `QBF`. -/
theorem WellFormed.closed_toQBF {Φ : PCNF V} (h : Φ.WellFormed) : Φ.toQBF.Closed := by
  rw [QBF.Closed, toQBF, freeVars_quantify, Finset.sdiff_eq_empty_iff_subset]
  intro x hx
  rw [QBF.mem_freeVars_ofCNF, CNF.mem_vars] at hx
  obtain ⟨c, hc, b, hmem⟩ := hx
  exact List.mem_toFinset.2 (h.closed_matrix c hc (x, b) hmem)

/-- `varIndex x < Φ.prefixList.length` when `x ∈ Φ.prefixVars`. -/
theorem varIndex_lt_length {Φ : PCNF V} {x : V} (hx : x ∈ Φ.prefixVars) :
    Φ.varIndex x < Φ.prefixList.length := by
  have h1 : Φ.prefixVars.idxOf x < Φ.prefixVars.length := List.idxOf_lt_length_iff.2 hx
  simpa [varIndex, prefixVars] using h1

/-- Looking up `varIndex x` in `prefixList` yields a pair with first component `x`. -/
theorem getElem_varIndex_fst {Φ : PCNF V} {x : V} (hx : x ∈ Φ.prefixVars) :
    (Φ.prefixList[Φ.varIndex x]'(varIndex_lt_length hx)).1 = x := by
  have hlt : Φ.prefixVars.idxOf x < Φ.prefixVars.length := List.idxOf_lt_length_iff.2 hx
  have hget : Φ.prefixVars[Φ.prefixVars.idxOf x]'hlt = x := List.getElem_idxOf hlt
  have hmap : Φ.prefixVars[Φ.prefixVars.idxOf x]'hlt =
      (Φ.prefixList[Φ.varIndex x]'(varIndex_lt_length hx)).1 := by
    simp only [varIndex, prefixVars, List.getElem_map]
  exact hmap.symm.trans hget

/-- For distinct variables in the prefix, one occurs strictly to the left of the other. -/
theorem ltQ_or_gtQ {Φ : PCNF V} {x y : V} (hx : x ∈ Φ.prefixVars)
    (hy : y ∈ Φ.prefixVars) (hne : x ≠ y) : Φ.ltQ x y ∨ Φ.ltQ y x := by
  have hneIdx : Φ.varIndex x ≠ Φ.varIndex y := by
    intro heq
    have hxget := getElem_varIndex_fst hx
    have hyget := getElem_varIndex_fst hy
    exact hne (by rw [← hxget, ← hyget]; simp only [heq])
  exact lt_or_gt_of_ne hneIdx

/-- An existential variable and a universal variable in a well-formed prefix are ordered by
`ltQ`. -/
theorem WellFormed.ltQ_or_gtQ_of_ex_univ {Φ : PCNF V} (h : Φ.WellFormed) {x u : V}
    (hx : Φ.isExistential x) (hu : Φ.isUniversal u) : Φ.ltQ x u ∨ Φ.ltQ u x := by
  refine ltQ_or_gtQ (mem_prefixVars_iff.2 (Or.inl hx)) (mem_prefixVars_iff.2 (Or.inr hu)) ?_
  rintro rfl
  exact h.not_existential_and_universal hx hu

/-- In a well-formed prefix, the `k`-th variable has `varIndex = k`. -/
theorem WellFormed.varIndex_getElem {Φ : PCNF V} (h : Φ.WellFormed) {k : ℕ}
    (hk : k < Φ.prefixList.length) : Φ.varIndex (Φ.prefixList[k]'hk).1 = k := by
  have hx : (Φ.prefixList[k]'hk).1 ∈ Φ.prefixVars := by
    simpa [prefixVars] using List.mem_map_of_mem (f := Prod.fst) (List.getElem_mem hk)
  have hlt1 : Φ.varIndex (Φ.prefixList[k]'hk).1 < Φ.prefixVars.length := by
    simpa [prefixVars] using varIndex_lt_length hx
  have hlt2 : k < Φ.prefixVars.length := by simpa [prefixVars] using hk
  have heq : Φ.prefixVars[Φ.varIndex (Φ.prefixList[k]'hk).1]'hlt1 = Φ.prefixVars[k]'hlt2 := by
    have h1 := getElem_varIndex_fst hx
    simp only [prefixVars, List.getElem_map]
    exact h1
  exact (List.Nodup.getElem_inj_iff h.nodup_prefix).1 heq

/-- Membership in `leftExistentials` characterizes `isExistential x ∧ ltQ x u`. -/
theorem WellFormed.mem_leftExistentials_iff {Φ : PCNF V} (h : Φ.WellFormed) {u x : V}
    (hu : Φ.isUniversal u) : x ∈ Φ.leftExistentials u ↔ Φ.isExistential x ∧ Φ.ltQ x u := by
  have huMem : u ∈ Φ.prefixVars := mem_prefixVars_iff.2 (Or.inr hu)
  have hult : Φ.varIndex u < Φ.prefixList.length := varIndex_lt_length huMem
  constructor
  · intro hx
    simp only [leftExistentials, List.mem_toFinset, List.mem_filterMap] at hx
    obtain ⟨⟨y, b⟩, hmem, hsome⟩ := hx
    cases b
    · simp at hsome
    · simp only [↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      have hmemFull : (y, true) ∈ Φ.prefixList := List.mem_of_mem_take hmem
      refine ⟨hmemFull, ?_⟩
      obtain ⟨k, hk, hkget⟩ := List.getElem_of_mem hmem
      have hklt : k < Φ.varIndex u := by
        have := List.length_take_le (Φ.varIndex u) Φ.prefixList
        omega
      have hklen : k < Φ.prefixList.length := Nat.lt_trans hklt hult
      have hgety : (Φ.prefixList[k]'hklen).1 = y := by
        rw [List.getElem_take] at hkget
        simp [hkget]
      have hidx : Φ.varIndex y = k := by
        simpa [hgety] using h.varIndex_getElem hklen
      simpa [ltQ, hidx] using hklt
  · rintro ⟨hx, hlt⟩
    simp only [leftExistentials, List.mem_toFinset, List.mem_filterMap]
    refine ⟨(x, true), ?_, rfl⟩
    have hxMem : x ∈ Φ.prefixVars := mem_prefixVars_iff.2 (Or.inl hx)
    have hxlt : Φ.varIndex x < Φ.prefixList.length := varIndex_lt_length hxMem
    have hidxget : Φ.prefixList[Φ.varIndex x]'hxlt = (x, true) := by
      have hfst := getElem_varIndex_fst hxMem
      rcases hpair : Φ.prefixList[Φ.varIndex x]'hxlt with ⟨y, b⟩
      rw [hpair] at hfst
      subst hfst
      cases b
      · exfalso
        have hmem : Φ.isUniversal y := by
          change (y, false) ∈ Φ.prefixList
          exact hpair ▸ List.getElem_mem hxlt
        exact h.not_existential_and_universal hx hmem
      · rfl
    refine List.mem_iff_getElem.2 ⟨Φ.varIndex x, ?_, ?_⟩
    · rw [List.length_take]
      exact lt_min hlt hxlt
    · rw [List.getElem_take]
      exact hidxget

/-- `isUniversal u` iff `u ∈ universalVars`. -/
theorem mem_universalVars_iff {Φ : PCNF V} {u : V} :
    u ∈ Φ.universalVars ↔ Φ.isUniversal u := by
  simp only [universalVars, List.mem_toFinset, List.mem_filterMap, isUniversal]
  constructor
  · rintro ⟨⟨y, b⟩, hm, hs⟩
    cases b <;> simp_all
  · intro hu
    exact ⟨(u, false), hu, rfl⟩

/-- `isExistential x` iff `x ∈ existentialVars`. -/
theorem mem_existentialVars_iff {Φ : PCNF V} {x : V} :
    x ∈ Φ.existentialVars ↔ Φ.isExistential x := by
  simp only [existentialVars, List.mem_toFinset, List.mem_filterMap, isExistential]
  constructor
  · rintro ⟨⟨y, b⟩, hm, hs⟩
    cases b <;> simp_all
  · intro hx
    exact ⟨(x, true), hx, rfl⟩

/-- Membership in `existentialSubclause`. -/
theorem mem_existentialSubclause_iff {Φ : PCNF V} {c : Clause V} {l : Literal V} :
    l ∈ Φ.existentialSubclause c ↔ l ∈ c ∧ Φ.isExistential l.1 := by
  simp [existentialSubclause]

/-- The existential subclause of a non-tautological clause is non-tautological. -/
theorem nonTautological_existentialSubclause {Φ : PCNF V} {c : Clause V}
    (hc : ClauseNonTautological c) : ClauseNonTautological (Φ.existentialSubclause c) :=
  hc.subset fun _ hl ↦ (mem_existentialSubclause_iff.1 hl).1

/-- Under any assignment falsifying `c`'s existential subclause and agreeing with
`falsifyingLit c u` for every universal `u`, the clause `c` is falsified. -/
theorem eval_clause_false_of_falsifyingLit {Φ : PCNF V} (hΦ : Φ.WellFormed) {c : Clause V}
    (hc : c ∈ Φ.matrix) {β : V → Bool}
    (hex : (Φ.existentialSubclause c).eval β = false)
    (huniv : ∀ u, Φ.isUniversal u → ∀ b, falsifyingLit c u = some b → β u = b) :
    c.eval β = false := by
  rw [Bool.eq_false_iff]
  intro hev
  obtain ⟨⟨w, b⟩, hl, hβ⟩ := (Clause.eval_eq_true_iff _ _).1 hev
  rcases mem_prefixVars_iff.1 (hΦ.closed_matrix c hc (w, b) hl) with hwEx | hwUn
  · have hmem : (w, b) ∈ Φ.existentialSubclause c := mem_existentialSubclause_iff.2 ⟨hl, hwEx⟩
    have : (Φ.existentialSubclause c).eval β = true :=
      (Clause.eval_eq_true_iff _ _).2 ⟨(w, b), hmem, hβ⟩
    rw [hex] at this
    cases this
  · cases b
    · have hnot : (w, true) ∉ c := fun ht ↦ hΦ.nonTaut_matrix c hc w ⟨ht, hl⟩
      have hf : falsifyingLit c w = some true := by simp [falsifyingLit, hnot, hl]
      have hbw := huniv w hwUn true hf
      rw [hbw] at hβ
      cases hβ
    · have hf : falsifyingLit c w = some false := by simp [falsifyingLit, hl]
      have hbw := huniv w hwUn false hf
      rw [hbw] at hβ
      cases hβ

end WithDec

end PCNF

/-! ### Partial assignments, strategy consistency, union, and if-else (Section 3.1) -/

/-- Two partial Boolean values (`Option Bool`, where `none` represents `*`) are consistent if they
never assign opposite Boolean values. -/
@[expose] def OptConsistent (a b : Option Bool) : Prop :=
  ∀ v₁ v₂ : Bool, a = some v₁ → b = some v₂ → v₁ = v₂

instance (a b : Option Bool) : Decidable (OptConsistent a b) := by
  cases a with
  | none => exact isTrue (fun _ _ h _ ↦ by cases h)
  | some v₁ =>
    cases b with
    | none => exact isTrue (fun _ _ _ h ↦ by cases h)
    | some v₂ =>
      exact decidable_of_iff (v₁ = v₂) ⟨fun h _ _ h1 h2 ↦ by cases h1; cases h2; exact h,
        fun h ↦ h v₁ v₂ rfl rfl⟩

/-- Characterization of `OptConsistent` in terms of `none` or equality. -/
theorem optConsistent_iff {a b : Option Bool} :
    OptConsistent a b ↔ a = none ∨ b = none ∨ a = b := by
  cases a <;> cases b <;> simp [OptConsistent]

/-- `OptConsistent` is reflexive. -/
@[simp] theorem optConsistent_refl (a : Option Bool) : OptConsistent a a :=
  optConsistent_iff.2 (Or.inr (Or.inr rfl))

/-- `OptConsistent` is symmetric. -/
theorem OptConsistent.symm {a b : Option Bool} (h : OptConsistent a b) : OptConsistent b a :=
  fun v₁ v₂ h1 h2 ↦ (h v₂ v₁ h2 h1).symm

/-- `none` (`*`) is consistent with every value on the left. -/
@[simp] theorem optConsistent_none_left (b : Option Bool) : OptConsistent none b :=
  optConsistent_iff.2 (Or.inl rfl)

/-- `none` (`*`) is consistent with every value on the right. -/
@[simp] theorem optConsistent_none_right (a : Option Bool) : OptConsistent a none :=
  optConsistent_iff.2 (Or.inr (Or.inl rfl))

/-- Two defined Boolean values are consistent iff they are equal. -/
@[simp] theorem optConsistent_some_some (v₁ v₂ : Bool) :
    OptConsistent (some v₁) (some v₂) ↔ v₁ = v₂ := by
  simp [optConsistent_iff]

/-- Union (`#` / `∪`) on partial Boolean values: returns the defined value if either is defined. -/
@[expose] def optUnion (a b : Option Bool) : Option Bool :=
  a.or b

/-- A defined value on the left is preserved by `optUnion`. -/
@[simp] theorem optUnion_some_left (v : Bool) (b : Option Bool) :
    optUnion (some v) b = some v := rfl

/-- `optUnion` is commutative on consistent values. -/
theorem optUnion_comm_of_consistent {a b : Option Bool} (h : OptConsistent a b) :
    optUnion a b = optUnion b a := by
  cases a with
  | none => cases b <;> rfl
  | some v₁ =>
    cases b with
    | none => rfl
    | some v₂ =>
      have hv : v₁ = v₂ := h v₁ v₂ rfl rfl
      subst hv; rfl

/-- `none` is a left identity for `optUnion`. -/
@[simp] theorem optUnion_none_left (b : Option Bool) : optUnion none b = b := rfl

/-- `none` is a right identity for `optUnion`. -/
@[simp] theorem optUnion_none_right (a : Option Bool) : optUnion a none = a := by
  cases a <;> rfl

/-- `optUnion` preserves definedness from the left operand. -/
theorem optUnion_eq_some_of_left {a b : Option Bool} {v : Bool} (ha : a = some v) :
    optUnion a b = some v := by
  simp [optUnion, ha]

/-- `optUnion` preserves definedness from the right operand when consistent. -/
theorem optUnion_eq_some_of_right {a b : Option Bool} {v : Bool} (h : OptConsistent a b)
    (hb : b = some v) : optUnion a b = some v := by
  rw [optUnion_comm_of_consistent h]
  exact optUnion_eq_some_of_left hb

/-- Definition 1 (`samplepaper.tex:361-363`): consistency of two partial assignments
`ε, δ : V → Option Bool` on a set of variables. -/
def PartialAssign.Consistent {V : Type v} (ε δ : V → Option Bool) : Prop :=
  ∀ x : V, OptConsistent (ε x) (δ x)

/-- Union of two partial assignments. -/
def PartialAssign.union {V : Type v} (ε δ : V → Option Bool) : V → Option Bool :=
  fun x ↦ optUnion (ε x) (δ x)

namespace Strategy

variable {V : Type v}

/-- Consistency of two partial universal strategies `H₁ ≃ H₂` (`samplepaper.tex:366`). -/
@[expose] def Consistent (H₁ H₂ : (V → Bool) → Option Bool) : Prop :=
  ∀ α : V → Bool, OptConsistent (H₁ α) (H₂ α)

/-- `Strategy.Consistent` is reflexive. -/
@[simp] theorem consistent_refl (H : (V → Bool) → Option Bool) : Consistent H H :=
  fun α ↦ optConsistent_refl (H α)

/-- `Strategy.Consistent` is symmetric. -/
theorem Consistent.symm {H₁ H₂ : (V → Bool) → Option Bool} (h : Consistent H₁ H₂) :
    Consistent H₂ H₁ :=
  fun α ↦ (h α).symm

/-- Constant `*` strategy is consistent with any strategy. -/
@[simp] theorem consistent_const_none_left (H : (V → Bool) → Option Bool) :
    Consistent (fun _ ↦ none) H :=
  fun _ ↦ optConsistent_none_left _

/-- Constant `*` strategy is consistent with any strategy on the right. -/
@[simp] theorem consistent_const_none_right (H : (V → Bool) → Option Bool) :
    Consistent H (fun _ ↦ none) :=
  fun _ ↦ optConsistent_none_right _

/-- Definition 2 (`samplepaper.tex:374-378`): union strategy `H₁ ∘ H₂`. -/
@[expose] def union (H₁ H₂ : (V → Bool) → Option Bool) : (V → Bool) → Option Bool :=
  fun α ↦ optUnion (H₁ α) (H₂ α)

/-- Definition 3 (`samplepaper.tex:403-412`, ): if-else strategy
`H₁ ⋈_x H₂`, returning `H₁ α` if `α x = true` and `H₂ α` if `α x = false`. -/
@[expose] def ite (x : V) (H₁ H₂ : (V → Bool) → Option Bool) : (V → Bool) → Option Bool :=
  fun α ↦ if α x then H₁ α else H₂ α

/-- Evaluation of `Strategy.union`. -/
theorem union_apply (H₁ H₂ : (V → Bool) → Option Bool) (α : V → Bool) :
    Strategy.union H₁ H₂ α = optUnion (H₁ α) (H₂ α) := rfl

/-- Evaluation of `Strategy.ite`. -/
theorem ite_apply (x : V) (H₁ H₂ : (V → Bool) → Option Bool) (α : V → Bool) :
    Strategy.ite x H₁ H₂ α = if α x then H₁ α else H₂ α := rfl

/-- `H` depends only on variables in `S`. -/
@[expose] def DependsOnlyOn (H : (V → Bool) → Option Bool) (S : Finset V) : Prop :=
  ∀ α β : V → Bool, (∀ x ∈ S, α x = β x) → H α = H β

/-- Dilution / refinement order `H₁ ⊑ H₂`: wherever `H₁` is defined, it equals `H₂`. -/
@[expose] def Refines (H₁ H₂ : (V → Bool) → Option Bool) : Prop :=
  ∀ α : V → Bool, H₁ α = none ∨ H₁ α = H₂ α

/-- Constant strategies depend only on any set of variables. -/
theorem dependsOnlyOn_const (c : Option Bool) (S : Finset V) :
    DependsOnlyOn (fun _ : V → Bool ↦ c) S :=
  fun _ _ _ ↦ rfl

/-- Union preserves `DependsOnlyOn`. -/
theorem DependsOnlyOn.union {H₁ H₂ : (V → Bool) → Option Bool} {S : Finset V}
    (h₁ : DependsOnlyOn H₁ S) (h₂ : DependsOnlyOn H₂ S) :
    DependsOnlyOn (Strategy.union H₁ H₂) S :=
  fun α β hαβ ↦ by simp only [union_apply, h₁ α β hαβ, h₂ α β hαβ]

/-- If-else on `x ∈ S` preserves `DependsOnlyOn · S`. -/
theorem DependsOnlyOn.ite {H₁ H₂ : (V → Bool) → Option Bool} {S : Finset V} {x : V}
    (hx : x ∈ S) (h₁ : DependsOnlyOn H₁ S) (h₂ : DependsOnlyOn H₂ S) :
    DependsOnlyOn (Strategy.ite x H₁ H₂) S :=
  fun α β hαβ ↦ by simp only [ite_apply, hαβ x hx, h₁ α β hαβ, h₂ α β hαβ]

/-- Monotonicity of `DependsOnlyOn` in the variable set. -/
theorem DependsOnlyOn.mono {H : (V → Bool) → Option Bool} {S T : Finset V}
    (h : DependsOnlyOn H S) (hST : S ⊆ T) : DependsOnlyOn H T :=
  fun α β hαβ ↦ h α β fun x hx ↦ hαβ x (hST hx)

/-- `Refines` is reflexive. -/
@[simp] theorem refines_refl (H : (V → Bool) → Option Bool) : Refines H H :=
  fun _ ↦ Or.inr rfl

/-- `Refines` is transitive. -/
theorem Refines.trans {H₁ H₂ H₃ : (V → Bool) → Option Bool}
    (h12 : Refines H₁ H₂) (h23 : Refines H₂ H₃) : Refines H₁ H₃ := fun α ↦ by
  rcases h12 α with h1 | h1
  · exact Or.inl h1
  · rw [h1]; exact h23 α

/-- Constant `none` refines every strategy. -/
@[simp] theorem refines_none (H : (V → Bool) → Option Bool) : Refines (fun _ ↦ none) H :=
  fun _ ↦ Or.inl rfl

/-- Two strategies refining a common upper bound are consistent. -/
theorem consistent_of_refines {H₁ H₂ M : (V → Bool) → Option Bool}
    (h₁ : Refines H₁ M) (h₂ : Refines H₂ M) : Consistent H₁ H₂ := fun α ↦ by
  rw [optConsistent_iff]
  rcases h₁ α with h1 | h1
  · exact Or.inl h1
  · rcases h₂ α with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (h1.trans h2.symm))

/-- Union of two refinements of `M` refines `M`. -/
theorem Refines.union {H₁ H₂ M : (V → Bool) → Option Bool}
    (h₁ : Refines H₁ M) (h₂ : Refines H₂ M) : Refines (Strategy.union H₁ H₂) M := fun α ↦ by
  rcases h₁ α with h1 | h1
  · simpa [union_apply, h1] using h₂ α
  · cases hM : M α with
    | none =>
      rw [hM] at h1
      simpa [union_apply, h1, hM] using h₂ α
    | some v =>
      rw [hM] at h1
      exact Or.inr (by simp [union_apply, optUnion, h1])

/-- If-else of two refinements of `M₁` and `M₂` refines `ite x M₁ M₂`. -/
theorem Refines.ite {H₁ H₂ M₁ M₂ : (V → Bool) → Option Bool} (x : V)
    (h₁ : Refines H₁ M₁) (h₂ : Refines H₂ M₂) :
    Refines (Strategy.ite x H₁ H₂) (Strategy.ite x M₁ M₂) := fun α ↦ by
  simp only [ite_apply]
  split_ifs
  · exact h₁ α
  · exact h₂ α

/-- If-else of two refinements of a single `M` refines `M`. -/
theorem Refines.ite_same {H₁ H₂ M : (V → Bool) → Option Bool} (x : V)
    (h₁ : Refines H₁ M) (h₂ : Refines H₂ M) :
    Refines (Strategy.ite x H₁ H₂) M := fun α ↦ by
  simp only [ite_apply]
  split_ifs
  · exact h₁ α
  · exact h₂ α

/-- Two consistent total strategies (never returning `none`) are equal. -/
theorem eq_of_consistent_of_total {H₁ H₂ : (V → Bool) → Option Bool}
    (hc : Consistent H₁ H₂) (ht₁ : ∀ α, H₁ α ≠ none) (ht₂ : ∀ α, H₂ α ≠ none) :
    H₁ = H₂ := by
  funext α
  cases h1 : H₁ α with
  | none => exact absurd h1 (ht₁ α)
  | some v₁ =>
    cases h2 : H₂ α with
    | none => exact absurd h2 (ht₂ α)
    | some v₂ => exact congrArg some (hc α v₁ v₂ h1 h2)

end Strategy

/-! ### Universal countermodels and game semantics -/

namespace PCNF

variable {V : Type v} [DecidableEq V]

/-- A universal strategy family `H` is a **countermodel** (winning strategy for the universal
player) for `Φ` if each `H u` depends only on `L_Q(u)` and every existential assignment combined
with any total completion of `H` falsifies `Φ.matrix`. -/
structure IsCountermodel (Φ : PCNF V) (H : V → (V → Bool) → Option Bool) : Prop where
  /-- Each universal strategy depends only on existential variables to its left. -/
  depends : ∀ u, Φ.isUniversal u → Strategy.DependsOnlyOn (H u) (Φ.leftExistentials u)
  /-- Every complete assignment consistent with `H` on universals falsifies the matrix. -/
  falsifies : ∀ α β : V → Bool,
    (∀ x, Φ.isExistential x → β x = α x) →
    (∀ u, Φ.isUniversal u → ∀ b, H u α = some b → β u = b) →
    Φ.matrix.eval β = false

/-- Helper: inductive soundness of a universal strategy family along any prefix `qs`. -/
private theorem eval_quantify_false_of_strategy {qs : List (V × Bool)}
    (hnd : (qs.map Prod.fst).Nodup) {φ : CNF V}
    (H : V → (V → Bool) → Option Bool)
    (hdep : ∀ (k : ℕ) (hk : k < qs.length), (qs[k]'hk).2 = false →
      Strategy.DependsOnlyOn (H (qs[k]'hk).1)
        ((qs.take k).filterMap (fun p ↦ if p.2 then some p.1 else none)).toFinset)
    (σ : V → Bool)
    (hfals : ∀ β : V → Bool,
      (∀ x, x ∉ qs.map Prod.fst → β x = σ x) →
      (∀ u, (u, false) ∈ qs → ∀ b, H u β = some b → β u = b) →
      φ.eval β = false) :
    (quantify qs (QBF.ofCNF φ)).eval σ = false := by
  induction qs generalizing H σ with
  | nil =>
    simp only [quantify, QBF.eval_ofCNF]
    exact hfals σ (fun _ _ ↦ rfl) (fun _ h ↦ by cases h)
  | cons q qs ih =>
    rcases q with ⟨v, isEx⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases isEx
    · -- Universal quantifier `∀ v`: choose `b` from `H v σ` (default `false` if `*`)
      simp only [quantify, QBF.eval_all, Bool.and_eq_false_iff]
      have hv_dep : Strategy.DependsOnlyOn (H v) ∅ := by
        simpa using hdep 0 (Nat.zero_lt_succ _) rfl
      set b := (H v σ).getD false
      have hsub : (quantify qs (QBF.ofCNF φ)).eval (Function.update σ v b) = false := by
        refine ih hnd.2 (fun u α ↦ H u (Function.update α v b)) ?_ (Function.update σ v b) ?_
        · intro k hk hfalse α β hαβ
          apply hdep (k + 1) (Nat.succ_lt_succ hk) hfalse
          intro x hx
          simp only [List.take_succ_cons, List.filterMap_cons, Bool.false_eq_true,
            ↓reduceIte] at hx
          by_cases hxv : x = v
          · subst hxv; simp
          · rw [Function.update_of_ne hxv, Function.update_of_ne hxv]
            exact hαβ x hx
        · intro β hβout hβu
          have hβv : β v = b := by
            have := hβout v hnd.1
            simpa using this
          refine hfals β ?_ ?_
          · intro x hx
            have hxv : x ≠ v := fun h ↦ hx (by simp [h])
            have hxqs : x ∉ qs.map Prod.fst := fun h ↦ hx (by simp [h])
            rw [hβout x hxqs, Function.update_of_ne hxv]
          · intro u hu c hc
            rcases List.mem_cons.1 hu with hEq | hu'
            · cases hEq
              have hEqσ : H v β = H v σ := hv_dep β σ (fun _ h ↦ by cases h)
              rw [hEqσ] at hc
              rw [hβv]
              simp [b, hc]
            · apply hβu u hu' c
              have hupd : Function.update β v b = β := by
                funext x
                by_cases hxv : x = v
                · subst hxv; simp [hβv]
                · simp [hxv]
              simpa [hupd] using hc
      cases hb : b
      · exact Or.inl (hb ▸ hsub)
      · exact Or.inr (hb ▸ hsub)
    · -- Existential quantifier `∃ v`: must be false for both `false` and `true`
      simp only [quantify, QBF.eval_ex, Bool.or_eq_false_iff]
      have hbranch : ∀ b : Bool,
          (quantify qs (QBF.ofCNF φ)).eval (Function.update σ v b) = false := by
        intro b
        refine ih hnd.2 (fun u α ↦ H u (Function.update α v b)) ?_ (Function.update σ v b) ?_
        · intro k hk hfalse α β hαβ
          apply hdep (k + 1) (Nat.succ_lt_succ hk) hfalse
          intro x hx
          simp only [List.take_succ_cons, List.filterMap_cons, ↓reduceIte,
            List.toFinset_cons, Finset.mem_insert] at hx
          rcases hx with rfl | hx'
          · simp
          · by_cases hxv : x = v
            · subst hxv; simp
            · rw [Function.update_of_ne hxv, Function.update_of_ne hxv]
              exact hαβ x hx'
        · intro β hβout hβu
          have hβv : β v = b := by simpa using hβout v hnd.1
          refine hfals β ?_ ?_
          · intro x hx
            have hxv : x ≠ v := fun h ↦ hx (by simp [h])
            have hxqs : x ∉ qs.map Prod.fst := fun h ↦ hx (by simp [h])
            rw [hβout x hxqs, Function.update_of_ne hxv]
          · intro u hu c hc
            rcases List.mem_cons.1 hu with hEq | hu'
            · cases hEq
            · apply hβu u hu' c
              have hupd : Function.update β v b = β := by
                funext x
                by_cases hxv : x = v
                · subst hxv; simp [hβv]
                · simp [hxv]
              simpa [hupd] using hc
      exact ⟨hbranch false, hbranch true⟩

/-- Existence of a universal countermodel implies that the QBF is false. -/
theorem IsCountermodel.isFalse {Φ : PCNF V} (hΦ : Φ.WellFormed)
    {H : V → (V → Bool) → Option Bool} (hH : Φ.IsCountermodel H) : Φ.IsFalse := by
  refine eval_quantify_false_of_strategy hΦ.nodup_prefix H ?_ (fun _ ↦ false) ?_
  · intro k hk hfalse
    have hu : Φ.isUniversal (Φ.prefixList[k]'hk).1 := by
      have hmem : Φ.prefixList[k]'hk ∈ Φ.prefixList := List.getElem_mem hk
      rcases hpair : Φ.prefixList[k]'hk with ⟨u, b⟩
      rw [hpair] at hfalse hmem
      simp only at hfalse
      subst hfalse
      exact hmem
    have hidx : Φ.varIndex (Φ.prefixList[k]'hk).1 = k := hΦ.varIndex_getElem hk
    have hd := hH.depends _ hu
    simpa [leftExistentials, hidx] using hd
  · intro β _ hβu
    exact hH.falsifies β β (fun _ _ ↦ rfl) hβu

/-- Helper: constructing a total winning strategy for the universal player from QBF falsity. -/
private theorem exists_strategy_of_eval_quantify_false {qs : List (V × Bool)}
    (hnd : (qs.map Prod.fst).Nodup) {φ : CNF V} {σ : V → Bool}
    (hfalse : (quantify qs (QBF.ofCNF φ)).eval σ = false) :
    ∃ H : V → (V → Bool) → Option Bool,
      (∀ (k : ℕ) (hk : k < qs.length), (qs[k]'hk).2 = false →
        Strategy.DependsOnlyOn (H (qs[k]'hk).1)
          ((qs.take k).filterMap (fun p ↦ if p.2 then some p.1 else none)).toFinset) ∧
      (∀ α β : V → Bool,
        (∀ x, x ∉ qs.map Prod.fst → β x = σ x) →
        (∀ x, (x, true) ∈ qs → β x = α x) →
        (∀ u, (u, false) ∈ qs → ∀ b, H u α = some b → β u = b) →
        φ.eval β = false) := by
  induction qs generalizing σ with
  | nil =>
    refine ⟨fun _ _ ↦ none, (fun k hk ↦ by cases hk), fun α β hout _ _ ↦ ?_⟩
    have hβ : β = σ := funext fun x ↦ hout x (by simp)
    simpa [quantify, QBF.eval_ofCNF, hβ] using hfalse
  | cons q qs ih =>
    rcases q with ⟨v, isEx⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases isEx
    · -- Universal quantifier `∀ v`: pick `b` falsifying the subformula
      simp only [quantify, QBF.eval_all, Bool.and_eq_false_iff] at hfalse
      have ⟨b, hb⟩ :
          ∃ b : Bool, (quantify qs (QBF.ofCNF φ)).eval (Function.update σ v b) = false :=
        hfalse.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
      obtain ⟨H, hdep, hfals⟩ := ih hnd.2 hb
      refine ⟨fun u α ↦ if u = v then some b else H u α, ?_, ?_⟩
      · intro k hk hfl
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero, ↓reduceIte]
          exact Strategy.dependsOnlyOn_const _ _
        | succ k =>
          have hne : (qs[k]'(Nat.lt_of_succ_lt_succ hk)).1 ≠ v := by
            intro heq
            exact hnd.1 (heq ▸ List.mem_map_of_mem (f := Prod.fst) (List.getElem_mem _))
          simp only [List.getElem_cons_succ, hne, ↓reduceIte, List.take_succ_cons,
            List.filterMap_cons, Bool.false_eq_true]
          exact hdep k (Nat.lt_of_succ_lt_succ hk) hfl
      · intro α β hout hex huniv
        have hβv : β v = b := huniv v List.mem_cons_self b (by simp)
        refine hfals α β ?_ ?_ ?_
        · intro x hx
          by_cases hxv : x = v
          · subst hxv; simpa using hβv
          · rw [Function.update_of_ne hxv]
            exact hout x (by simp [hxv, hx])
        · intro x hx
          exact hex x (List.mem_cons_of_mem _ hx)
        · intro u hu c hc
          have huv : u ≠ v := fun h ↦ hnd.1 (h ▸ List.mem_map_of_mem (f := Prod.fst) hu)
          exact huniv u (List.mem_cons_of_mem _ hu) c (by simp [huv, hc])
    · -- Existential quantifier `∃ v`: combine strategies for `v = false` and `v = true`
      simp only [quantify, QBF.eval_ex, Bool.or_eq_false_iff] at hfalse
      obtain ⟨H₀, hdep₀, hfals₀⟩ := ih hnd.2 hfalse.1
      obtain ⟨H₁, hdep₁, hfals₁⟩ := ih hnd.2 hfalse.2
      refine ⟨fun u α ↦ if α v then H₁ u α else H₀ u α, ?_, ?_⟩
      · intro k hk hfl
        cases k with
        | zero => simp at hfl
        | succ k =>
          intro α β hαβ
          have hvmem : v ∈ (((v, true) :: qs).take (k + 1) |>.filterMap
              (fun p ↦ if p.2 then some p.1 else none)).toFinset := by
            simp
          have hαv : α v = β v := hαβ v hvmem
          have hsub : ∀ x ∈ ((qs.take k).filterMap
              (fun p ↦ if p.2 then some p.1 else none)).toFinset, α x = β x := by
            intro x hx
            apply hαβ
            simp only [List.take_succ_cons, List.filterMap_cons, ↓reduceIte,
              List.toFinset_cons, Finset.mem_insert]
            exact Or.inr hx
          simp only [List.getElem_cons_succ, hαv]
          split_ifs
          · exact hdep₁ k (Nat.lt_of_succ_lt_succ hk) hfl α β hsub
          · exact hdep₀ k (Nat.lt_of_succ_lt_succ hk) hfl α β hsub
      · intro α β hout hex huniv
        have hβv : β v = α v := hex v List.mem_cons_self
        cases hαv : α v
        · refine hfals₀ α β ?_ (fun x hx ↦ hex x (List.mem_cons_of_mem _ hx)) ?_
          · intro x hx
            by_cases hxv : x = v
            · subst hxv; simpa [hαv] using hβv
            · rw [Function.update_of_ne hxv]
              exact hout x (by simp [hxv, hx])
          · intro u hu c hc
            exact huniv u (List.mem_cons_of_mem _ hu) c (by simp [hαv, hc])
        · refine hfals₁ α β ?_ (fun x hx ↦ hex x (List.mem_cons_of_mem _ hx)) ?_
          · intro x hx
            by_cases hxv : x = v
            · subst hxv; simpa [hαv] using hβv
            · rw [Function.update_of_ne hxv]
              exact hout x (by simp [hxv, hx])
          · intro u hu c hc
            exact huniv u (List.mem_cons_of_mem _ hu) c (by simp [hαv, hc])

/-- Game characterization (`samplepaper.tex:254`): a closed prenex CNF QBF is false iff the
universal player has a winning strategy (countermodel). -/
theorem WellFormed.isFalse_iff_exists_countermodel {Φ : PCNF V} (hΦ : Φ.WellFormed) :
    Φ.IsFalse ↔ ∃ H, Φ.IsCountermodel H := by
  refine ⟨fun hfalse ↦ ?_, fun ⟨_, hH⟩ ↦ hH.isFalse hΦ⟩
  obtain ⟨H, hdep, hfals⟩ := exists_strategy_of_eval_quantify_false hΦ.nodup_prefix hfalse
  refine ⟨H, ?_, ?_⟩
  · intro u hu
    have huMem : u ∈ Φ.prefixVars := mem_prefixVars_iff.2 (Or.inr hu)
    have hk : Φ.varIndex u < Φ.prefixList.length := varIndex_lt_length huMem
    have hget : Φ.prefixList[Φ.varIndex u]'hk = (u, false) := by
      have hfst := getElem_varIndex_fst huMem
      rcases hpair : Φ.prefixList[Φ.varIndex u]'hk with ⟨w, b⟩
      rw [hpair] at hfst
      subst hfst
      cases b
      · rfl
      · exfalso
        have hmem : Φ.isExistential w := by
          change (w, true) ∈ Φ.prefixList
          exact hpair ▸ List.getElem_mem hk
        exact hΦ.not_existential_and_universal hmem hu
    have hd := hdep (Φ.varIndex u) hk (by simp [hget])
    simpa [leftExistentials, hget] using hd
  · intro α β hex huniv
    set β' : V → Bool := fun x ↦ if x ∈ Φ.prefixVars then β x else false
    have hcongr : Φ.matrix.eval β = Φ.matrix.eval β' := by
      apply CNF.eval_congr
      intro x hx
      rw [CNF.mem_vars] at hx
      obtain ⟨c, hc, b, hl⟩ := hx
      have hxmem := hΦ.closed_matrix c hc (x, b) hl
      simp [β', hxmem]
    rw [hcongr]
    refine hfals α β' (fun x hx ↦ ?_) ?_ ?_
    · have hnot : x ∉ Φ.prefixVars := hx
      simp [β', hnot]
    · intro x hx
      have hxmem : x ∈ Φ.prefixVars := mem_prefixVars_iff.2 (Or.inl hx)
      simp [β', hxmem, hex x hx]
    · intro u hu b hb
      have humem : u ∈ Φ.prefixVars := mem_prefixVars_iff.2 (Or.inr hu)
      simp [β', humem, huniv u hu b hb]

end PCNF

/-! ### Complete strategy representations and `MRes-R` (Section 3.2) -/

/-- A **complete strategy representation** `R` (`samplepaper.tex:176,258,353`): a carrier type
`Code` with an evaluation semantics `eval` into partial Boolean strategies such that every
finitely-supported strategy function has a representation in `Code`. -/
@[ext]
structure StrategyRepr (V : Type v) where
  /-- Representation carrier type. -/
  Code : Type u
  /-- Semantic evaluation of a strategy representation. -/
  eval : Code → (V → Bool) → Option Bool
  /-- Completeness: every strategy depending on finitely many variables is representable. -/
  complete : ∀ (S : Finset V) (f : (V → Bool) → Option Bool),
    Strategy.DependsOnlyOn f S → ∃ r : Code, eval r = f

/-- Derivation rule tag recording how a line of a merge-resolution derivation is obtained. -/
inductive MResStep (V : Type v) where
  /-- Axiom download of a matrix clause `c ∈ Φ.matrix`. -/
  | axiomStep (c : Clause V)
  /-- Resolution of earlier lines `left` and `right` on existential pivot `pivot`. -/
  | resStep (left right : ℕ) (pivot : V)
  deriving DecidableEq

/-- A single line `(C_i, {H^u_i})` of an `MRes-R` derivation, together with its derivation step. -/
@[ext]
structure MResRLine (V : Type v) (R : StrategyRepr.{u, v} V) where
  /-- The existential clause `C_i`. -/
  clause : Clause V
  /-- The represented universal strategy `H^u_i` for each variable `u`. -/
  strategy : V → R.Code
  /-- The rule (axiom or resolution) that derived this line. -/
  step : MResStep V

section MResR

variable {V : Type v} {R : StrategyRepr.{u, v} V}

/-- Validity of line `i` in an `MRes-R` derivation `lines` of `Φ` (`samplepaper.tex:454-462`). -/
@[expose] def MResRLineValid [DecidableEq V] (Φ : PCNF V) (R : StrategyRepr.{u, v} V)
    (lines : List (MResRLine V R)) (i : ℕ) (hi : i < lines.length) : Prop :=
  let L := lines[i]'hi
  ClauseNonTautological L.clause ∧
  (∀ l ∈ L.clause, Φ.isExistential l.1) ∧
  match L.step with
  | .axiomStep c =>
      c ∈ Φ.matrix ∧
      L.clause = Φ.existentialSubclause c ∧
      ∀ u, Φ.isUniversal u → R.eval (L.strategy u) = fun _ ↦ PCNF.falsifyingLit c u
  | .resStep a b x =>
      ∃ (ha : a < i) (hb : b < i),
        let La := lines[a]'(Nat.lt_trans ha hi)
        let Lb := lines[b]'(Nat.lt_trans hb hi)
        Φ.isExistential x ∧
        (x, true) ∈ La.clause ∧
        (x, false) ∈ Lb.clause ∧
        L.clause = La.clause.resolvent Lb.clause x ∧
        ∀ u, Φ.isUniversal u →
          (Φ.ltQ x u → R.eval (L.strategy u) =
            Strategy.ite x (R.eval (Lb.strategy u)) (R.eval (La.strategy u))) ∧
          (Φ.ltQ u x → Strategy.Consistent (R.eval (La.strategy u)) (R.eval (Lb.strategy u)) ∧
            R.eval (L.strategy u) =
              Strategy.union (R.eval (La.strategy u)) (R.eval (Lb.strategy u)))

/-- Characterization of `MResRLineValid` at an axiom step. -/
theorem mresRLineValid_axiomStep_iff [DecidableEq V] {Φ : PCNF V} {R : StrategyRepr.{u, v} V}
    {lines : List (MResRLine V R)} {i : ℕ} {hi : i < lines.length} {c : Clause V}
    (hstep : (lines[i]'hi).step = .axiomStep c) :
    MResRLineValid Φ R lines i hi ↔
      ClauseNonTautological (lines[i]'hi).clause ∧
      (∀ l ∈ (lines[i]'hi).clause, Φ.isExistential l.1) ∧
      c ∈ Φ.matrix ∧
      (lines[i]'hi).clause = Φ.existentialSubclause c ∧
      ∀ u, Φ.isUniversal u → R.eval ((lines[i]'hi).strategy u) = fun _ ↦ PCNF.falsifyingLit c u :=
  by simp [MResRLineValid, hstep]

/-- Characterization of `MResRLineValid` at a resolution step. -/
theorem mresRLineValid_resStep_iff [DecidableEq V] {Φ : PCNF V} {R : StrategyRepr.{u, v} V}
    {lines : List (MResRLine V R)} {i : ℕ} {hi : i < lines.length} {a b : ℕ} {x : V}
    (hstep : (lines[i]'hi).step = .resStep a b x) :
    MResRLineValid Φ R lines i hi ↔
      ClauseNonTautological (lines[i]'hi).clause ∧
      (∀ l ∈ (lines[i]'hi).clause, Φ.isExistential l.1) ∧
      ∃ (ha : a < i) (hb : b < i),
        let La := lines[a]'(Nat.lt_trans ha hi)
        let Lb := lines[b]'(Nat.lt_trans hb hi)
        Φ.isExistential x ∧
        (x, true) ∈ La.clause ∧
        (x, false) ∈ Lb.clause ∧
        (lines[i]'hi).clause = La.clause.resolvent Lb.clause x ∧
        ∀ u, Φ.isUniversal u →
          (Φ.ltQ x u → R.eval ((lines[i]'hi).strategy u) =
            Strategy.ite x (R.eval (Lb.strategy u)) (R.eval (La.strategy u))) ∧
          (Φ.ltQ u x → Strategy.Consistent (R.eval (La.strategy u)) (R.eval (Lb.strategy u)) ∧
            R.eval ((lines[i]'hi).strategy u) =
              Strategy.union (R.eval (La.strategy u)) (R.eval (Lb.strategy u))) :=
  by simp [MResRLineValid, hstep]

/-- An `MRes-R` derivation from `Φ` is a sequence of lines each valid by axiom or resolution. -/
@[expose] def MResRProof [DecidableEq V] (Φ : PCNF V) (R : StrategyRepr.{u, v} V)
    (lines : List (MResRLine V R)) : Prop :=
  ∀ i (hi : i < lines.length), MResRLineValid Φ R lines i hi

/-- An `MRes-R` refutation of `Φ` is a nonempty derivation whose final line has empty clause. -/
@[expose] def MResRRefutation [DecidableEq V] (Φ : PCNF V) (R : StrategyRepr.{u, v} V)
    (lines : List (MResRLine V R)) : Prop :=
  MResRProof Φ R lines ∧ ∃ h : lines ≠ [], (lines.getLast h).clause = []

/-- Every universal strategy at every line of an `MRes-R` proof depends only on `L_Q(u)`. -/
theorem MResRProof.dependsOnlyOn [DecidableEq V] {Φ : PCNF V} (hΦ : Φ.WellFormed)
    {lines : List (MResRLine V R)} (hπ : MResRProof Φ R lines) :
    ∀ i (hi : i < lines.length) u, Φ.isUniversal u →
      Strategy.DependsOnlyOn (R.eval ((lines[i]'hi).strategy u)) (Φ.leftExistentials u) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi u hu
    have hval := hπ i hi
    rcases hstep : (lines[i]'hi).step with c | ⟨a, b, x⟩
    · simp only [MResRLineValid, hstep] at hval
      rw [hval.2.2.2.2 u hu]
      exact Strategy.dependsOnlyOn_const _ _
    · simp only [MResRLineValid, hstep] at hval
      obtain ⟨ha, hb, hxEx, -, -, -, hstrat⟩ := hval.2.2
      have hda := ih a ha (Nat.lt_trans ha hi) u hu
      have hdb := ih b hb (Nat.lt_trans hb hi) u hu
      rcases hΦ.ltQ_or_gtQ_of_ex_univ hxEx hu with hlt | hgt
      · rw [(hstrat u hu).1 hlt]
        exact hdb.ite ((hΦ.mem_leftExistentials_iff hu).2 ⟨hxEx, hlt⟩) hda
      · rw [((hstrat u hu).2 hgt).2]
        exact hda.union hdb

/-! ### Derivation graph `G_π` and `S`-regularity -/

/-- Directed edge `p → i` in the derivation graph `G_π` (from hypothesis `p` to resolvent `i`). -/
@[expose] def ParentOf (lines : List (MResRLine V R)) (p i : ℕ) : Prop :=
  ∃ (hi : i < lines.length) (a b : ℕ) (x : V),
    (lines[i]'hi).step = .resStep a b x ∧ (p = a ∨ p = b)

/-- Reachability `j ⇝ k` in the derivation graph `G_π` (reflexive transitive closure). -/
inductive Reaches (lines : List (MResRLine V R)) : ℕ → ℕ → Prop where
  /-- Reflexive zero-step path. -/
  | refl {i : ℕ} (hi : i < lines.length) : Reaches lines i i
  /-- Step from an ancestor `j` through parent `p` to child `i`. -/
  | step {j p i : ℕ} (hr : Reaches lines j p) (hp : ParentOf lines p i) : Reaches lines j i

/-- Transitivity of reachability in `G_π`. -/
theorem Reaches.trans {lines : List (MResRLine V R)} {i j k : ℕ}
    (h1 : Reaches lines i j) (h2 : Reaches lines j k) : Reaches lines i k := by
  induction h2 with
  | refl _ => exact h1
  | step _ hp ih => exact ih.step hp

/-- Reachability preserves `< lines.length` at the endpoint. -/
theorem Reaches.right_lt {lines : List (MResRLine V R)} {i j : ℕ}
    (h : Reaches lines i j) : j < lines.length := by
  induction h with
  | refl hi => exact hi
  | step _ hp _ => exact hp.1

/-- Reachability preserves `≤` on line indices in any valid `MRes-R` derivation. -/
theorem Reaches.le_of_proof [DecidableEq V] {Φ : PCNF V} {lines : List (MResRLine V R)}
    (hπ : MResRProof Φ R lines) {i j : ℕ} (h : Reaches lines i j) : i ≤ j := by
  induction h with
  | refl _ => exact le_rfl
  | step _ hp ih =>
    obtain ⟨hi, a, b, x, hstep, rfl | rfl⟩ := hp
    · have hv := hπ _ hi
      simp only [MResRLineValid, hstep] at hv
      obtain ⟨ha, -⟩ := hv.2.2
      exact le_trans ih (le_of_lt ha)
    · have hv := hπ _ hi
      simp only [MResRLineValid, hstep] at hv
      obtain ⟨-, hb, -⟩ := hv.2.2
      exact le_trans ih (le_of_lt hb)

/-- Strict ancestor relation `j ⇝⁺ i`: there is a nonempty directed path from `j` to `i`. -/
@[expose] def StrictAncestor (lines : List (MResRLine V R)) (j i : ℕ) : Prop :=
  ∃ p, Reaches lines j p ∧ ParentOf lines p i

/-- `S`-regularity (`samplepaper.tex:466`): no directed path in `G_π` resolves on any variable
`x ∈ S` more than once. Equivalently, if line `i` resolves on `x ∈ S`, then no strict ancestor
of `i` resolves on `x`. -/
@[expose] def IsRegularOn (S : Set V) (lines : List (MResRLine V R)) : Prop :=
  ∀ i (hi : i < lines.length) a b x,
    (lines[i]'hi).step = .resStep a b x → x ∈ S →
    ∀ j (hj : j < lines.length) a' b',
      StrictAncestor lines j i → (lines[j]'hj).step ≠ .resStep a' b' x

/-- A regular `MRes-R` derivation is `X`-regular (regular on all existential variables of `Φ`). -/
@[expose] def IsRegular (Φ : PCNF V) (lines : List (MResRLine V R)) : Prop :=
  IsRegularOn {x | Φ.isExistential x} lines

/-- Regularity on a larger set implies regularity on any subset. -/
theorem IsRegularOn.mono {S T : Set V} {lines : List (MResRLine V R)}
    (h : IsRegularOn T lines) (hST : S ⊆ T) : IsRegularOn S lines :=
  fun i hi a b x hstep hx j hj a' b' hanc ↦ h i hi a b x hstep (hST hx) j hj a' b' hanc

end MResR

end Papers.arxiv_2112_11044

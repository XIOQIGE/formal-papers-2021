module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Schweitzer and Constantin Seebach,
   "Resolution with Symmetry Rule Applied to Linear Equations", lipics-stacs-2021-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2021.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Sublists

import Mathlib.Tactic.Linarith

/-!
# Propositional Resolution with Symmetry Rules (SRC-I and SRC-II)

This module formalizes Section 2.1 of Pascal Schweitzer and Constantin Seebach,
*Resolution with Symmetry Rule Applied to Linear Equations* (STACS 2021,
`doi:10.4230/LIPIcs.STACS.2021.58`), on top of `Cslib.Logic.PL.Literal` and
`Cslib.Logic.PL.ClauseSet`.

## Main definitions

* `Papers.lipics_stacs_2021_58.SetClause`: clauses as finite sets of literals.
* `Papers.lipics_stacs_2021_58.IsSubsumedBy`: clause-set subsumption `C₁ ⊑ C₂`.
* `Papers.lipics_stacs_2021_58.resolvent`: set-based resolution rule (Definition 2).
* `Papers.lipics_stacs_2021_58.IsResDerivation`, `ResDerivesIn`, `ResDerives`,
  `ResDerivesWeakIn`: resolution derivations and weak derivations (Definition 2).
* `Papers.lipics_stacs_2021_58.LiteralRenaming`: bijections on literals commuting with
  negation (Definition 3), with actions on clauses and clause sets.
* `Papers.lipics_stacs_2021_58.IsSRCI`, `SRCIDerivesIn`: global symmetry rule (Definition 4).
* `Papers.lipics_stacs_2021_58.IsSRCII`, `SRCIIDerivesIn`, `SRCIIDerivesWeakIn`: local
  symmetry rule (Definition 4).

## Main results

* Soundness of resolution, SRC-I, and SRC-II, plus a bridge to
  `Cslib.Logic.PL.CNF.Satisfiable`.
* `Papers.lipics_stacs_2021_58.lemma_5a`, `lemma_5b`, `lemma_5c`: combination rules for
  SRC-II derivations (Lemma 5).
* `Papers.lipics_stacs_2021_58.resDerivesWeakIn_of_isSubsumedBy` and `lemma_6a`:
  subsumption lifting for resolution derivations (Lemma 6).
-/

public section

namespace Papers.lipics_stacs_2021_58

open Cslib.Logic.PL

/-- A clause represented as a finite set of literals over variable type `V`. -/
abbrev SetClause (V : Type*) := Finset (Literal V)

/-- A set-clause `c` is satisfied by assignment `α` iff some literal in `c` evaluates to `true`. -/
def ClauseSat {V : Type*} (c : SetClause V) (α : V → Bool) : Prop :=
  ∃ l ∈ c, α l.1 = l.2

/-- Characterization of `ClauseSat`. -/
theorem clauseSat_iff {V : Type*} (c : SetClause V) (α : V → Bool) :
    ClauseSat c α ↔ ∃ l ∈ c, α l.1 = l.2 :=
  Iff.rfl

/-- A clause set `F` is satisfied by `α` iff every clause in `F` is satisfied. -/
theorem clauseSet_sat_iff {V : Type*} (F : ClauseSet V) (α : V → Bool) :
    F.Sat α ↔ ∀ c ∈ F, ClauseSat c α :=
  Iff.rfl

/-- Satisfiability of a clause set. -/
def ClauseSetSat {V : Type*} (F : ClauseSet V) : Prop :=
  ∃ α : V → Bool, F.Sat α

/-- Characterization of `ClauseSetSat`. -/
theorem clauseSetSat_iff {V : Type*} (F : ClauseSet V) :
    ClauseSetSat F ↔ ∃ α : V → Bool, F.Sat α :=
  Iff.rfl

/-- Bridge between `ClauseSetSat` and `Cslib.Logic.PL.CNF.Satisfiable` on `toCNF`. -/
theorem clauseSetSat_iff_toCNF_satisfiable {V : Type*} (F : ClauseSet V) :
    ClauseSetSat F ↔ F.toCNF.Satisfiable := by
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨α, (ClauseSet.eval_toCNF_eq_true_iff F α).2 hα⟩
  · rintro ⟨α, hα⟩
    exact ⟨α, (ClauseSet.eval_toCNF_eq_true_iff F α).1 hα⟩

/-- The empty clause is never satisfied. -/
@[simp]
theorem not_clauseSat_empty {V : Type*} (α : V → Bool) : ¬ ClauseSat (∅ : SetClause V) α := by
  rintro ⟨l, hl, -⟩
  exact Finset.notMem_empty l hl

/-- Monotonicity of clause satisfaction under subset inclusion. -/
theorem ClauseSat.mono {V : Type*} {c₁ c₂ : SetClause V} {α : V → Bool}
    (h : ClauseSat c₁ α) (hsub : c₁ ⊆ c₂) : ClauseSat c₂ α := by
  obtain ⟨l, hl, hα⟩ := h
  exact ⟨l, hsub hl, hα⟩

/-- Monotonicity of clause-set satisfaction under subset inclusion. -/
theorem clauseSet_sat_mono {V : Type*} {F₁ F₂ : ClauseSet V} {α : V → Bool}
    (h : F₂.Sat α) (hsub : F₁ ⊆ F₂) : F₁.Sat α :=
  fun c hc => h c (hsub hc)

/-- Clause-set subsumption `C₁ ⊑ C₂`: every clause in `C₁` is a superset of some clause in `C₂`. -/
def IsSubsumedBy {V : Type*} (C₁ C₂ : ClauseSet V) : Prop :=
  ∀ c₁ ∈ C₁, ∃ c₂ ∈ C₂, c₂ ⊆ c₁

/-- Characterization of `IsSubsumedBy`. -/
theorem isSubsumedBy_iff {V : Type*} (C₁ C₂ : ClauseSet V) :
    IsSubsumedBy C₁ C₂ ↔ ∀ c₁ ∈ C₁, ∃ c₂ ∈ C₂, c₂ ⊆ c₁ :=
  Iff.rfl

/-- Reflexivity of `IsSubsumedBy`. -/
theorem isSubsumedBy_refl {V : Type*} (C : ClauseSet V) : IsSubsumedBy C C :=
  fun c hc => ⟨c, hc, Finset.Subset.refl c⟩

/-- Transitivity of `IsSubsumedBy`. -/
theorem IsSubsumedBy.trans {V : Type*} {C₁ C₂ C₃ : ClauseSet V}
    (h₁ : IsSubsumedBy C₁ C₂) (h₂ : IsSubsumedBy C₂ C₃) : IsSubsumedBy C₁ C₃ := by
  intro c₁ hc₁
  obtain ⟨c₂, hc₂, hsub₁⟩ := h₁ c₁ hc₁
  obtain ⟨c₃, hc₃, hsub₂⟩ := h₂ c₂ hc₂
  exact ⟨c₃, hc₃, hsub₂.trans hsub₁⟩

/-- Subset inclusion implies subsumption. -/
theorem isSubsumedBy_of_subset {V : Type*} {C₁ C₂ : ClauseSet V} (h : C₁ ⊆ C₂) :
    IsSubsumedBy C₁ C₂ :=
  fun c hc => ⟨c, h hc, Finset.Subset.refl c⟩

/-- Union characterization of `IsSubsumedBy` on the left. -/
theorem isSubsumedBy_union_left {V : Type*} [DecidableEq V] {C₁ C₂ D : ClauseSet V} :
    IsSubsumedBy (C₁ ∪ C₂) D ↔ IsSubsumedBy C₁ D ∧ IsSubsumedBy C₂ D := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (Finset.mem_union_left C₂ hc),
      fun c hc => h c (Finset.mem_union_right C₁ hc)⟩
  · rintro ⟨h₁, h₂⟩ c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · exact h₁ c hc
    · exact h₂ c hc

/-- Monotonicity of `IsSubsumedBy` under union on both sides. -/
theorem IsSubsumedBy.union {V : Type*} [DecidableEq V] {C₁ C₂ D₁ D₂ : ClauseSet V}
    (h₁ : IsSubsumedBy C₁ D₁) (h₂ : IsSubsumedBy C₂ D₂) :
    IsSubsumedBy (C₁ ∪ C₂) (D₁ ∪ D₂) := by
  rw [isSubsumedBy_union_left]
  exact ⟨h₁.trans (isSubsumedBy_of_subset Finset.subset_union_left),
    h₂.trans (isSubsumedBy_of_subset Finset.subset_union_right)⟩

/-- `{∅}` is subsumed by `C` iff `∅ ∈ C`. -/
@[simp]
theorem isSubsumedBy_singleton_empty {V : Type*} (C : ClauseSet V) :
    IsSubsumedBy ({∅} : ClauseSet V) C ↔ (∅ : SetClause V) ∈ C := by
  constructor
  · intro h
    obtain ⟨c, hc, hsub⟩ := h ∅ (Finset.mem_singleton_self ∅)
    rwa [Finset.subset_empty.1 hsub] at hc
  · intro h c hc
    rw [Finset.mem_singleton.1 hc]
    exact ⟨∅, h, Finset.Subset.refl ∅⟩

/-! ### Resolution rule and derivations (Definition 2) -/

/-- Set-based resolvent of `c₁` and `c₂` on literal `l` (Definition 2):
`(c₁ \ {l}) ∪ (c₂ \ {l̄})`. -/
def resolvent {V : Type*} [DecidableEq V] (c₁ c₂ : SetClause V) (l : Literal V) : SetClause V :=
  c₁.erase l ∪ c₂.erase l.negate

/-- Membership in `resolvent c₁ c₂ l`. -/
theorem mem_resolvent {V : Type*} [DecidableEq V] {c₁ c₂ : SetClause V} {l x : Literal V} :
    x ∈ resolvent c₁ c₂ l ↔ (x ≠ l ∧ x ∈ c₁) ∨ (x ≠ l.negate ∧ x ∈ c₂) := by
  simp only [resolvent, Finset.mem_union, Finset.mem_erase]

/-- Symmetry of `resolvent` under swapping parents and negating the pivot literal. -/
theorem resolvent_comm {V : Type*} [DecidableEq V] (c₁ c₂ : SetClause V) (l : Literal V) :
    resolvent c₁ c₂ l = resolvent c₂ c₁ l.negate := by
  simp only [resolvent, negate_negate, Finset.union_comm]

/-- Soundness of a single set-based resolution step. -/
theorem clauseSat_resolvent {V : Type*} [DecidableEq V] {c₁ c₂ : SetClause V}
    {l : Literal V} {α : V → Bool} (h₁ : ClauseSat c₁ α) (h₂ : ClauseSat c₂ α) :
    ClauseSat (resolvent c₁ c₂ l) α := by
  obtain ⟨x₁, hx₁, hα₁⟩ := h₁
  obtain ⟨x₂, hx₂, hα₂⟩ := h₂
  by_cases hl : α l.1 = l.2
  · refine ⟨x₂, mem_resolvent.2 (Or.inr ⟨?_, hx₂⟩), hα₂⟩
    rintro rfl
    rcases l with ⟨v, b⟩
    cases b <;> simp [Std.Sat.Literal.negate] at hl hα₂ <;> simp_all
  · refine ⟨x₁, mem_resolvent.2 (Or.inl ⟨?_, hx₁⟩), hα₁⟩
    rintro rfl
    exact hl hα₁

/-- Subclause monotonicity for `resolvent`. -/
theorem resolvent_subset_resolvent {V : Type*} [DecidableEq V]
    {c₁ c₂ d₁ d₂ : SetClause V} {l : Literal V} (h₁ : d₁ ⊆ c₁) (h₂ : d₂ ⊆ c₂) :
    resolvent d₁ d₂ l ⊆ resolvent c₁ c₂ l :=
  Finset.union_subset_union (Finset.erase_subset_erase l h₁)
    (Finset.erase_subset_erase l.negate h₂)

/-- A resolution derivation from clause set `A` (Definition 2), stored in reverse chronological
order: `ls.length` is the number of derived resolution steps. -/
inductive IsResDerivation {V : Type*} [DecidableEq V] (A : ClauseSet V) :
    List (SetClause V) → Prop
  /-- Empty derivation (0 steps). -/
  | nil : IsResDerivation A []
  /-- Append one resolvent of two earlier clauses (each in `A` or in `ls`). -/
  | resolvent {ls : List (SetClause V)} {c₁ c₂ : SetClause V} (l : Literal V)
      (h : IsResDerivation A ls)
      (h₁ : c₁ ∈ A ∨ c₁ ∈ ls) (h₂ : c₂ ∈ A ∨ c₂ ∈ ls)
      (hl₁ : l ∈ c₁) (hl₂ : l.negate ∈ c₂) :
      IsResDerivation A (resolvent c₁ c₂ l :: ls)

/-- `A ⊢_n B`: `B` is derivable from `A` by resolution in at most `n` steps (Definition 2). -/
def ResDerivesIn {V : Type*} [DecidableEq V] (A : ClauseSet V) (n : ℕ) (B : ClauseSet V) :
    Prop :=
  ∃ ls, IsResDerivation A ls ∧ ls.length ≤ n ∧ ∀ c ∈ B, c ∈ A ∨ c ∈ ls

/-- Characterization of `ResDerivesIn`. -/
theorem resDerivesIn_iff {V : Type*} [DecidableEq V] (A : ClauseSet V) (n : ℕ) (B : ClauseSet V) :
    ResDerivesIn A n B ↔ ∃ ls, IsResDerivation A ls ∧ ls.length ≤ n ∧ ∀ c ∈ B, c ∈ A ∨ c ∈ ls :=
  Iff.rfl

/-- `A ⊢ B`: `B` is derivable from `A` by resolution in some finite number of steps. -/
def ResDerives {V : Type*} [DecidableEq V] (A B : ClauseSet V) : Prop :=
  ∃ n, ResDerivesIn A n B

/-- Characterization of `ResDerives`. -/
theorem resDerives_iff {V : Type*} [DecidableEq V] (A B : ClauseSet V) :
    ResDerives A B ↔ ∃ n, ResDerivesIn A n B :=
  Iff.rfl

/-- `A ⊢_n^w B`: weak resolution derivation of `B` from `A` in at most `n` steps
(Definition 2). -/
def ResDerivesWeakIn {V : Type*} [DecidableEq V] (A : ClauseSet V) (n : ℕ) (B : ClauseSet V) :
    Prop :=
  ∃ B', IsSubsumedBy B B' ∧ ResDerivesIn A n B'

/-- Characterization of `ResDerivesWeakIn`. -/
theorem resDerivesWeakIn_iff {V : Type*} [DecidableEq V] (A : ClauseSet V) (n : ℕ)
    (B : ClauseSet V) :
    ResDerivesWeakIn A n B ↔ ∃ B', IsSubsumedBy B B' ∧ ResDerivesIn A n B' :=
  Iff.rfl

/-- `A ⊢^w B`: weak resolution derivation of `B` from `A` in some finite number of steps. -/
def ResDerivesWeak {V : Type*} [DecidableEq V] (A B : ClauseSet V) : Prop :=
  ∃ n, ResDerivesWeakIn A n B

/-- Characterization of `ResDerivesWeak`. -/
theorem resDerivesWeak_iff {V : Type*} [DecidableEq V] (A B : ClauseSet V) :
    ResDerivesWeak A B ↔ ∃ n, ResDerivesWeakIn A n B :=
  Iff.rfl

namespace IsResDerivation

variable {V : Type*} [DecidableEq V]

/-- Monotonicity of resolution derivations in the premise set. -/
theorem mono {A C : ClauseSet V} {ls : List (SetClause V)} (h : IsResDerivation A ls)
    (hAC : A ⊆ C) : IsResDerivation C ls := by
  induction h with
  | nil => exact .nil
  | resolvent l _ h₁ h₂ hl₁ hl₂ ih =>
    exact ih.resolvent l (h₁.imp (fun hx => hAC hx) id) (h₂.imp (fun hx => hAC hx) id) hl₁ hl₂

/-- Composing a resolution derivation from `B` on top of a derivation from `A` covering `B`. -/
theorem comp {A B : ClauseSet V} {ls₁ ls₂ : List (SetClause V)}
    (h₁ : IsResDerivation A ls₁) (h₂ : IsResDerivation B ls₂)
    (hB : ∀ c ∈ B, c ∈ A ∨ c ∈ ls₁) : IsResDerivation A (ls₂ ++ ls₁) := by
  induction h₂ with
  | nil => exact h₁
  | @resolvent ls' c₁ c₂ l _ hc₁ hc₂ hl₁ hl₂ ih =>
    have lift : ∀ c, (c ∈ B ∨ c ∈ ls') → (c ∈ A ∨ c ∈ ls' ++ ls₁) := by
      intro c hc
      rcases hc with hc | hc
      · rcases hB c hc with hA | hls
        · exact Or.inl hA
        · exact Or.inr (List.mem_append_right _ hls)
      · exact Or.inr (List.mem_append_left ls₁ hc)
    exact ih.resolvent l (lift c₁ hc₁) (lift c₂ hc₂) hl₁ hl₂

/-- Appending two resolution derivations from the same premise set. -/
theorem append {A : ClauseSet V} {ls₁ ls₂ : List (SetClause V)}
    (h₁ : IsResDerivation A ls₁) (h₂ : IsResDerivation A ls₂) :
    IsResDerivation A (ls₂ ++ ls₁) :=
  h₁.comp h₂ (fun _ hc => Or.inl hc)

/-- Soundness of resolution derivations. -/
theorem sat_of_mem {A : ClauseSet V} {ls : List (SetClause V)} (h : IsResDerivation A ls)
    {α : V → Bool} (hα : A.Sat α) : ∀ {c : SetClause V}, c ∈ ls → ClauseSat c α := by
  induction h with
  | nil =>
    intro c hc
    cases hc
  | resolvent l _ h₁ h₂ _ _ ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | htail
    · have hs₁ : ClauseSat _ α := h₁.elim (fun hm => hα _ hm) (fun hm => ih hm)
      have hs₂ : ClauseSat _ α := h₂.elim (fun hm => hα _ hm) (fun hm => ih hm)
      exact clauseSat_resolvent hs₁ hs₂
    · exact ih htail

end IsResDerivation

/-- Monotonicity of `ResDerivesIn` in the step bound. -/
theorem ResDerivesIn.mono_steps {V : Type*} [DecidableEq V] {A B : ClauseSet V} {n m : ℕ}
    (h : ResDerivesIn A n B) (hnm : n ≤ m) : ResDerivesIn A m B := by
  obtain ⟨ls, hls, hlen, hcov⟩ := h
  exact ⟨ls, hls, hlen.trans hnm, hcov⟩

/-- Monotonicity of `ResDerivesIn` in the premise set. -/
theorem ResDerivesIn.mono_left {V : Type*} [DecidableEq V] {A C B : ClauseSet V} {n : ℕ}
    (h : ResDerivesIn A n B) (hAC : A ⊆ C) : ResDerivesIn C n B := by
  obtain ⟨ls, hls, hlen, hcov⟩ := h
  exact ⟨ls, hls.mono hAC, hlen, fun c hc => (hcov c hc).imp (fun hm => hAC hm) id⟩

/-- Subset derivation in 0 steps. -/
theorem resDerivesIn_of_subset {V : Type*} [DecidableEq V] {A B : ClauseSet V} (h : B ⊆ A) :
    ResDerivesIn A 0 B :=
  ⟨[], .nil, le_rfl, fun _ hc => Or.inl (h hc)⟩

/-- Transitivity of `ResDerivesIn`. -/
theorem ResDerivesIn.trans {V : Type*} [DecidableEq V] {A B C : ClauseSet V} {n m : ℕ}
    (h₁ : ResDerivesIn A n B) (h₂ : ResDerivesIn B m C) : ResDerivesIn A (n + m) C := by
  obtain ⟨ls₁, hls₁, hlen₁, hcov₁⟩ := h₁
  obtain ⟨ls₂, hls₂, hlen₂, hcov₂⟩ := h₂
  refine ⟨ls₂ ++ ls₁, hls₁.comp hls₂ hcov₁, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · intro c hc
    rcases hcov₂ c hc with hB | hls
    · rcases hcov₁ c hB with hA | hls'
      · exact Or.inl hA
      · exact Or.inr (List.mem_append_right _ hls')
    · exact Or.inr (List.mem_append_left ls₁ hls)

/-- Union of two `ResDerivesIn` derivations. -/
theorem ResDerivesIn.union {V : Type*} [DecidableEq V] {A B C D : ClauseSet V} {n m : ℕ}
    (h₁ : ResDerivesIn A n B) (h₂ : ResDerivesIn C m D) :
    ResDerivesIn (A ∪ C) (n + m) (B ∪ D) := by
  obtain ⟨ls₁, hls₁, hlen₁, hcov₁⟩ := h₁.mono_left Finset.subset_union_left
  obtain ⟨ls₂, hls₂, hlen₂, hcov₂⟩ := h₂.mono_left Finset.subset_union_right
  refine ⟨ls₂ ++ ls₁, hls₁.append hls₂, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · intro c hc
    rcases Finset.mem_union.1 hc with hB | hD
    · exact (hcov₁ c hB).imp id (List.mem_append_right ls₂)
    · exact (hcov₂ c hD).imp id (List.mem_append_left ls₁)

/-- Strong resolution derivation implies weak resolution derivation. -/
theorem ResDerivesIn.toWeak {V : Type*} [DecidableEq V] {A B : ClauseSet V} {n : ℕ}
    (h : ResDerivesIn A n B) : ResDerivesWeakIn A n B :=
  ⟨B, isSubsumedBy_refl B, h⟩

/-- Weak derivation of `{∅}` is equivalent to strong derivation of `{∅}`. -/
@[simp]
theorem resDerivesWeakIn_singleton_empty_iff {V : Type*} [DecidableEq V]
    (A : ClauseSet V) (n : ℕ) :
    ResDerivesWeakIn A n {∅} ↔ ResDerivesIn A n {∅} := by
  constructor
  · rintro ⟨B', hsub, ls, hls, hlen, hcov⟩
    have hempty : (∅ : SetClause V) ∈ B' := (isSubsumedBy_singleton_empty B').1 hsub
    refine ⟨ls, hls, hlen, ?_⟩
    intro c hc
    rw [Finset.mem_singleton.1 hc]
    exact hcov ∅ hempty
  · exact ResDerivesIn.toWeak

/-- Soundness of resolution refutations. -/
theorem not_clauseSetSat_of_resDerivesIn_empty {V : Type*} [DecidableEq V]
    {A : ClauseSet V} {n : ℕ} (h : ResDerivesIn A n {∅}) : ¬ ClauseSetSat A := by
  rintro ⟨α, hα⟩
  obtain ⟨ls, hls, -, hcov⟩ := h
  rcases hcov ∅ (Finset.mem_singleton_self ∅) with hA | hmem
  · exact not_clauseSat_empty α (hα ∅ hA)
  · exact not_clauseSat_empty α (hls.sat_of_mem hα hmem)

/-- Bridge to `Cslib.Logic.PL.CNF.Derives` / `Satisfiable`: a set-resolution refutation certifies
unsatisfiability of `A.toCNF`. -/
theorem not_toCNF_satisfiable_of_resDerivesIn_empty {V : Type*} [DecidableEq V]
    {A : ClauseSet V} {n : ℕ} (h : ResDerivesIn A n {∅}) : ¬ A.toCNF.Satisfiable :=
  fun hsat =>
    not_clauseSetSat_of_resDerivesIn_empty h ((clauseSetSat_iff_toCNF_satisfiable A).2 hsat)

/-- Lifting a resolution derivation along clause-set subsumption `A ⊑ B` preserves the step bound
(generalized Lemma 6). -/
theorem isResDerivation_lift_subsumed {V : Type*} [DecidableEq V]
    {A B : ClauseSet V} {ls : List (SetClause V)}
    (h : IsResDerivation A ls) (hsub : IsSubsumedBy A B) :
    ∃ ls', IsResDerivation B ls' ∧ ls'.length ≤ ls.length ∧
      ∀ c, (c ∈ A ∨ c ∈ ls) → ∃ c', (c' ∈ B ∨ c' ∈ ls') ∧ c' ⊆ c := by
  induction h with
  | nil =>
    refine ⟨[], .nil, le_rfl, ?_⟩
    intro c hc
    rcases hc with hA | hnil
    · obtain ⟨c', hc', hcsub⟩ := hsub c hA
      exact ⟨c', Or.inl hc', hcsub⟩
    · cases hnil
  | @resolvent ls c₁ c₂ l hprev h₁ h₂ hl₁ hl₂ ih =>
    obtain ⟨ls', hls', hlen', hcov⟩ := ih
    obtain ⟨c₁', hc₁', hsub₁⟩ := hcov c₁ h₁
    obtain ⟨c₂', hc₂', hsub₂⟩ := hcov c₂ h₂
    by_cases hl₁' : l ∈ c₁'
    · by_cases hl₂' : l.negate ∈ c₂'
      · refine ⟨resolvent c₁' c₂' l :: ls',
          hls'.resolvent l hc₁' hc₂' hl₁' hl₂', ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro c hc
          rcases hc with hA | hmem
          · obtain ⟨c', hc', hcsub⟩ := hcov c (Or.inl hA)
            exact ⟨c', hc'.imp id (fun hm => List.mem_cons_of_mem _ hm), hcsub⟩
          · rcases List.mem_cons.1 hmem with rfl | htail
            · exact ⟨resolvent c₁' c₂' l, Or.inr (List.mem_cons_self ..),
                resolvent_subset_resolvent hsub₁ hsub₂⟩
            · obtain ⟨c', hc', hcsub⟩ := hcov c (Or.inr htail)
              exact ⟨c', hc'.imp id (fun hm => List.mem_cons_of_mem _ hm), hcsub⟩
      · refine ⟨ls', hls', ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro c hc
          rcases hc with hA | hmem
          · exact hcov c (Or.inl hA)
          · rcases List.mem_cons.1 hmem with rfl | htail
            · refine ⟨c₂', hc₂', ?_⟩
              intro x hx
              refine mem_resolvent.2 (Or.inr ⟨?_, hsub₂ hx⟩)
              rintro rfl
              exact hl₂' hx
            · exact hcov c (Or.inr htail)
    · refine ⟨ls', hls', ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro c hc
        rcases hc with hA | hmem
        · exact hcov c (Or.inl hA)
        · rcases List.mem_cons.1 hmem with rfl | htail
          · refine ⟨c₁', hc₁', ?_⟩
            intro x hx
            refine mem_resolvent.2 (Or.inl ⟨?_, hsub₁ hx⟩)
            rintro rfl
            exact hl₁' hx
          · exact hcov c (Or.inr htail)

/-- Lifting `ResDerivesIn A n C` along `A ⊑ B` yields `ResDerivesWeakIn B n C`. -/
theorem resDerivesWeakIn_of_isSubsumedBy {V : Type*} [DecidableEq V]
    {A B C : ClauseSet V} {n : ℕ}
    (h : ResDerivesIn A n C) (hsub : IsSubsumedBy A B) : ResDerivesWeakIn B n C := by
  classical
  obtain ⟨ls, hls, hlen, hcov⟩ := h
  obtain ⟨ls', hls', hlen', hlift⟩ := isResDerivation_lift_subsumed hls hsub
  have hex : ∀ c ∈ C, ∃ c', (c' ∈ B ∨ c' ∈ ls') ∧ c' ⊆ c :=
    fun c hc => hlift c (hcov c hc)
  let B' : ClauseSet V := B ∪ ls'.toFinset
  refine ⟨B', ?_, ls', hls', hlen'.trans hlen, ?_⟩
  · intro c hc
    obtain ⟨c', hc', hcsub⟩ := hex c hc
    refine ⟨c', ?_, hcsub⟩
    rcases hc' with hB | hls''
    · exact Finset.mem_union_left _ hB
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 hls'')
  · intro c hc
    rcases Finset.mem_union.1 hc with hB | hls''
    · exact Or.inl hB
    · exact Or.inr (List.mem_toFinset.1 hls'')

/-- Lifting a resolution derivation `A ⊢_n ⊥` by adjoining a fixed clause `d` to every clause of `A`
(quantitative form of Lemma 6(a)). -/
theorem resDerivesWeakIn_of_append_clause {V : Type*} [DecidableEq V]
    {A B : ClauseSet V} {d : SetClause V} {n : ℕ}
    (h : ResDerivesIn A n {∅})
    (hsub : IsSubsumedBy (A.image (· ∪ d)) B) :
    ResDerivesWeakIn B n {d} := by
  obtain ⟨ls, hls, hlen, hcov⟩ := h
  have hlift : ∀ {ls : List (SetClause V)}, IsResDerivation A ls →
      ∃ ls', IsResDerivation B ls' ∧ ls'.length ≤ ls.length ∧
        ∀ c, (c ∈ A ∨ c ∈ ls) → ∃ c', (c' ∈ B ∨ c' ∈ ls') ∧ c' ⊆ c ∪ d := by
    intro ls₀ hls₀
    induction hls₀ with
    | nil =>
      refine ⟨[], .nil, le_rfl, ?_⟩
      intro c hc
      rcases hc with hA | hnil
      · obtain ⟨c', hc', hcsub⟩ := hsub (c ∪ d) (Finset.mem_image_of_mem _ hA)
        exact ⟨c', Or.inl hc', hcsub⟩
      · cases hnil
    | @resolvent ls c₁ c₂ l _ h₁ h₂ hl₁ hl₂ ih =>
      obtain ⟨ls', hls', hlen', hcov'⟩ := ih
      obtain ⟨c₁', hc₁', hsub₁⟩ := hcov' c₁ h₁
      obtain ⟨c₂', hc₂', hsub₂⟩ := hcov' c₂ h₂
      by_cases hl₁' : l ∈ c₁'
      · by_cases hl₂' : l.negate ∈ c₂'
        · refine ⟨resolvent c₁' c₂' l :: ls',
            hls'.resolvent l hc₁' hc₂' hl₁' hl₂', ?_, ?_⟩
          · simp only [List.length_cons]
            omega
          · intro c hc
            rcases hc with hA | hmem
            · obtain ⟨c', hc', hcsub⟩ := hcov' c (Or.inl hA)
              exact ⟨c', hc'.imp id (fun hm => List.mem_cons_of_mem _ hm), hcsub⟩
            · rcases List.mem_cons.1 hmem with rfl | htail
              · refine ⟨resolvent c₁' c₂' l, Or.inr (List.mem_cons_self ..), ?_⟩
                intro x hx
                rcases mem_resolvent.1 hx with ⟨hne, hx₁⟩ | ⟨hne, hx₂⟩
                · rcases Finset.mem_union.1 (hsub₁ hx₁) with hx1 | hxd
                  · exact Finset.mem_union_left d (mem_resolvent.2 (Or.inl ⟨hne, hx1⟩))
                  · exact Finset.mem_union_right _ hxd
                · rcases Finset.mem_union.1 (hsub₂ hx₂) with hx2 | hxd
                  · exact Finset.mem_union_left d (mem_resolvent.2 (Or.inr ⟨hne, hx2⟩))
                  · exact Finset.mem_union_right _ hxd
              · obtain ⟨c', hc', hcsub⟩ := hcov' c (Or.inr htail)
                exact ⟨c', hc'.imp id (fun hm => List.mem_cons_of_mem _ hm), hcsub⟩
        · refine ⟨ls', hls', ?_, ?_⟩
          · simp only [List.length_cons]
            omega
          · intro c hc
            rcases hc with hA | hmem
            · exact hcov' c (Or.inl hA)
            · rcases List.mem_cons.1 hmem with rfl | htail
              · refine ⟨c₂', hc₂', ?_⟩
                intro x hx
                rcases Finset.mem_union.1 (hsub₂ hx) with hx2 | hxd
                · refine Finset.mem_union_left d (mem_resolvent.2 (Or.inr ⟨?_, hx2⟩))
                  rintro rfl
                  exact hl₂' hx
                · exact Finset.mem_union_right _ hxd
              · exact hcov' c (Or.inr htail)
      · refine ⟨ls', hls', ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro c hc
          rcases hc with hA | hmem
          · exact hcov' c (Or.inl hA)
          · rcases List.mem_cons.1 hmem with rfl | htail
            · refine ⟨c₁', hc₁', ?_⟩
              intro x hx
              rcases Finset.mem_union.1 (hsub₁ hx) with hx1 | hxd
              · refine Finset.mem_union_left d (mem_resolvent.2 (Or.inl ⟨?_, hx1⟩))
                rintro rfl
                exact hl₁' hx
              · exact Finset.mem_union_right _ hxd
            · exact hcov' c (Or.inr htail)
  obtain ⟨ls', hls', hlen', hcov'⟩ := hlift hls
  obtain ⟨c', hc', hcsub⟩ := hcov' ∅ (hcov ∅ (Finset.mem_singleton_self ∅))
  rw [Finset.empty_union] at hcsub
  refine ⟨{c'}, ?_, ls', hls', hlen'.trans hlen, ?_⟩
  · intro c hc
    rw [Finset.mem_singleton.1 hc]
    exact ⟨c', Finset.mem_singleton_self c', hcsub⟩
  · intro c hc
    rw [Finset.mem_singleton.1 hc]
    exact hc'

/-- **Lemma 6(a)**: if `A ⊢ ⊥` and `{c ∨ d | c ∈ A} ⊑ B`, then `B ⊢^w d`. -/
theorem lemma_6a {V : Type*} [DecidableEq V] {A B : ClauseSet V} {d : SetClause V}
    (h : ResDerives A {∅}) (hsub : IsSubsumedBy (A.image (· ∪ d)) B) :
    ResDerivesWeak B {d} := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, resDerivesWeakIn_of_append_clause hn hsub⟩

/-! ### Literal renamings and symmetries (Definition 3) -/

/-- A renaming of literals over `V` (Definition 3): a bijection `Literal V ≃ Literal V`
commuting with literal negation. -/
@[ext]
structure LiteralRenaming (V : Type*) where
  /-- The underlying bijection on literals. -/
  toEquiv : Literal V ≃ Literal V
  /-- Commutation with negation: `σ(l̄) = σ(l)̄`. -/
  map_negate : ∀ l : Literal V, toEquiv l.negate = (toEquiv l).negate

namespace LiteralRenaming

/-- Identity literal renaming. -/
def refl (V : Type*) : LiteralRenaming V where
  toEquiv := Equiv.refl _
  map_negate _ := rfl

/-- Inverse of a literal renaming. -/
def symm {V : Type*} (σ : LiteralRenaming V) : LiteralRenaming V where
  toEquiv := σ.toEquiv.symm
  map_negate l := by
    apply σ.toEquiv.injective
    rw [Equiv.apply_symm_apply, σ.map_negate, Equiv.apply_symm_apply]

/-- Composition of literal renamings (`σ₂ ∘ σ₁`). -/
def comp {V : Type*} (σ₂ σ₁ : LiteralRenaming V) : LiteralRenaming V where
  toEquiv := σ₁.toEquiv.trans σ₂.toEquiv
  map_negate l := by
    simp only [Equiv.trans_apply, σ₁.map_negate, σ₂.map_negate]

/-- A pure variable permutation induces a literal renaming preserving polarity. -/
def ofVarEquiv {V : Type*} (e : V ≃ V) : LiteralRenaming V where
  toEquiv := Equiv.prodCongr e (Equiv.refl Bool)
  map_negate l := by
    rcases l with ⟨v, b⟩
    rfl

/-- Evaluation of `ofVarEquiv e` on a literal. -/
@[simp]
theorem ofVarEquiv_apply {V : Type*} (e : V ≃ V) (v : V) (b : Bool) :
    (ofVarEquiv e).toEquiv (v, b) = (e v, b) := by
  rfl

/-- Applying a literal renaming to a clause `c`. -/
def mapClause {V : Type*} (σ : LiteralRenaming V) (c : SetClause V) : SetClause V :=
  c.map σ.toEquiv.toEmbedding

/-- Membership in `σ.mapClause c`. -/
@[simp]
theorem mem_mapClause {V : Type*} (σ : LiteralRenaming V) (c : SetClause V) (l : Literal V) :
    l ∈ σ.mapClause c ↔ ∃ l' ∈ c, σ.toEquiv l' = l := by
  simp only [mapClause, Finset.mem_map, Equiv.coe_toEmbedding]

/-- `σ.toEquiv l ∈ σ.mapClause c ↔ l ∈ c`. -/
theorem apply_mem_mapClause {V : Type*} (σ : LiteralRenaming V) (c : SetClause V)
    (l : Literal V) : σ.toEquiv l ∈ σ.mapClause c ↔ l ∈ c := by
  simp only [mapClause, Finset.mem_map_equiv, Equiv.symm_apply_apply]

/-- `mapClause` preserves clause cardinality. -/
@[simp]
theorem card_mapClause {V : Type*} (σ : LiteralRenaming V) (c : SetClause V) :
    (σ.mapClause c).card = c.card :=
  Finset.card_map _

/-- `mapClause` maps the empty clause to the empty clause. -/
@[simp]
theorem mapClause_empty {V : Type*} (σ : LiteralRenaming V) :
    σ.mapClause (∅ : SetClause V) = ∅ :=
  Finset.map_empty _

/-- `mapClause` is monotone under subset inclusion. -/
theorem mapClause_mono {V : Type*} (σ : LiteralRenaming V) {c₁ c₂ : SetClause V}
    (h : c₁ ⊆ c₂) : σ.mapClause c₁ ⊆ σ.mapClause c₂ :=
  Finset.map_subset_map.2 h

/-- `mapClause` is injective. -/
theorem mapClause_injective {V : Type*} (σ : LiteralRenaming V) :
    Function.Injective σ.mapClause := by
  intro c₁ c₂ h
  ext l
  rw [← σ.apply_mem_mapClause c₁ l, ← σ.apply_mem_mapClause c₂ l, h]

/-- `mapClause` commutes with `resolvent`. -/
theorem mapClause_resolvent {V : Type*} [DecidableEq V] (σ : LiteralRenaming V)
    (c₁ c₂ : SetClause V) (l : Literal V) :
    σ.mapClause (resolvent c₁ c₂ l) =
      resolvent (σ.mapClause c₁) (σ.mapClause c₂) (σ.toEquiv l) := by
  ext x
  rw [mem_mapClause, mem_resolvent]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases mem_resolvent.1 hy with ⟨hne, hy₁⟩ | ⟨hne, hy₂⟩
    · exact Or.inl ⟨fun heq => hne (σ.toEquiv.injective heq),
        (σ.apply_mem_mapClause c₁ y).2 hy₁⟩
    · refine Or.inr ⟨fun heq => hne (σ.toEquiv.injective ?_),
        (σ.apply_mem_mapClause c₂ y).2 hy₂⟩
      rw [σ.map_negate, heq]
  · rintro (⟨hne, hx₁⟩ | ⟨hne, hx₂⟩)
    · obtain ⟨y, hy₁, rfl⟩ := (σ.mem_mapClause c₁ x).1 hx₁
      refine ⟨y, mem_resolvent.2 (Or.inl ⟨?_, hy₁⟩), rfl⟩
      rintro rfl
      exact hne rfl
    · obtain ⟨y, hy₂, rfl⟩ := (σ.mem_mapClause c₂ x).1 hx₂
      refine ⟨y, mem_resolvent.2 (Or.inr ⟨?_, hy₂⟩), rfl⟩
      rintro rfl
      exact hne (σ.map_negate l)

/-- Applying a literal renaming to a clause set `F`. -/
def mapClauseSet {V : Type*} (σ : LiteralRenaming V) (F : ClauseSet V) : ClauseSet V :=
  F.map ⟨σ.mapClause, σ.mapClause_injective⟩

/-- Membership in `σ.mapClauseSet F`. -/
@[simp]
theorem mem_mapClauseSet {V : Type*} (σ : LiteralRenaming V) (F : ClauseSet V)
    (c : SetClause V) : c ∈ σ.mapClauseSet F ↔ ∃ c' ∈ F, σ.mapClause c' = c := by
  simp only [mapClauseSet, Finset.mem_map, Function.Embedding.coeFn_mk]

/-- `σ.mapClause c ∈ σ.mapClauseSet F ↔ c ∈ F`. -/
theorem apply_mem_mapClauseSet {V : Type*} (σ : LiteralRenaming V) (F : ClauseSet V)
    (c : SetClause V) : σ.mapClause c ∈ σ.mapClauseSet F ↔ c ∈ F := by
  simp only [mem_mapClauseSet]
  constructor
  · rintro ⟨c', hc', heq⟩
    rwa [σ.mapClause_injective heq] at hc'
  · intro hc
    exact ⟨c, hc, rfl⟩

/-- `mapClauseSet` distributes over union. -/
theorem mapClauseSet_union {V : Type*} [DecidableEq V] (σ : LiteralRenaming V)
    (F₁ F₂ : ClauseSet V) :
    σ.mapClauseSet (F₁ ∪ F₂) = σ.mapClauseSet F₁ ∪ σ.mapClauseSet F₂ := by
  ext c
  simp only [mem_mapClauseSet, Finset.mem_union]
  constructor
  · rintro ⟨c', hc' | hc', rfl⟩
    · exact Or.inl ⟨c', hc', rfl⟩
    · exact Or.inr ⟨c', hc', rfl⟩
  · rintro (⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩)
    · exact ⟨c', Or.inl hc', rfl⟩
    · exact ⟨c', Or.inr hc', rfl⟩

/-- `mapClauseSet` preserves subset inclusion. -/
theorem mapClauseSet_mono {V : Type*} (σ : LiteralRenaming V) {F₁ F₂ : ClauseSet V}
    (h : F₁ ⊆ F₂) : σ.mapClauseSet F₁ ⊆ σ.mapClauseSet F₂ :=
  Finset.map_subset_map.2 h

/-- `σ` is a symmetry of clause set `F` (`σ ∈ Sym(F)`) iff `σ(F) ⊆ F`. -/
def IsSymmetry {V : Type*} (σ : LiteralRenaming V) (F : ClauseSet V) : Prop :=
  σ.mapClauseSet F ⊆ F

/-- Characterization of `IsSymmetry`. -/
theorem isSymmetry_iff {V : Type*} (σ : LiteralRenaming V) (F : ClauseSet V) :
    σ.IsSymmetry F ↔ σ.mapClauseSet F ⊆ F :=
  Iff.rfl

/-- On finite clause sets, `σ(F) ⊆ F` is equivalent to `σ(F) = F`. -/
theorem isSymmetry_iff_eq {V : Type*} (σ : LiteralRenaming V) (F : ClauseSet V) :
    σ.IsSymmetry F ↔ σ.mapClauseSet F = F := by
  constructor
  · intro h
    exact Finset.eq_of_subset_of_card_le h (by simp [mapClauseSet])
  · intro h
    rw [IsSymmetry, h]

/-- Pullback of a Boolean assignment along a literal renaming `σ`. -/
def pullbackAssign {V : Type*} (σ : LiteralRenaming V) (α : V → Bool) : V → Bool :=
  fun v => Literal.eval α (σ.toEquiv (v, true))

/-- Literal evaluation commutes with `pullbackAssign`. -/
theorem eval_pullbackAssign {V : Type*} (σ : LiteralRenaming V) (α : V → Bool)
    (l : Literal V) : Literal.eval (σ.pullbackAssign α) l = Literal.eval α (σ.toEquiv l) := by
  rcases l with ⟨v, b⟩
  cases b
  · have hneg : ((v, false) : Literal V) = Std.Sat.Literal.negate (v, true) := rfl
    rw [hneg, Literal.eval_negate, σ.map_negate, Literal.eval_negate]
    simp [pullbackAssign]
  · simp [pullbackAssign]

/-- Clause satisfaction under `σ.mapClause` equals satisfaction under `pullbackAssign`. -/
theorem clauseSat_mapClause_iff {V : Type*} (σ : LiteralRenaming V) (c : SetClause V)
    (α : V → Bool) : ClauseSat (σ.mapClause c) α ↔ ClauseSat c (σ.pullbackAssign α) := by
  constructor
  · rintro ⟨l, hl, hα⟩
    obtain ⟨l', hl', rfl⟩ := (σ.mem_mapClause c l).1 hl
    refine ⟨l', hl', ?_⟩
    have hev : Literal.eval α (σ.toEquiv l') = true := (Literal.eval_eq_true_iff α _).2 hα
    rw [← σ.eval_pullbackAssign α l'] at hev
    exact (Literal.eval_eq_true_iff _ _).1 hev
  · rintro ⟨l', hl', hα⟩
    refine ⟨σ.toEquiv l', (σ.apply_mem_mapClause c l').2 hl', ?_⟩
    have hev : Literal.eval (σ.pullbackAssign α) l' = true :=
      (Literal.eval_eq_true_iff _ _).2 hα
    rw [σ.eval_pullbackAssign α l'] at hev
    exact (Literal.eval_eq_true_iff _ _).1 hev

/-- Clause-set satisfaction under `σ.mapClauseSet` equals satisfaction under `pullbackAssign`. -/
theorem clauseSet_sat_mapClauseSet_iff {V : Type*} (σ : LiteralRenaming V) (F : ClauseSet V)
    (α : V → Bool) : (σ.mapClauseSet F).Sat α ↔ F.Sat (σ.pullbackAssign α) := by
  constructor
  · intro h c hc
    have hmem : σ.mapClause c ∈ σ.mapClauseSet F := (σ.apply_mem_mapClauseSet F c).2 hc
    exact (σ.clauseSat_mapClause_iff c α).1 (h (σ.mapClause c) hmem)
  · intro h c hc
    obtain ⟨c', hc', rfl⟩ := (σ.mem_mapClauseSet F c).1 hc
    exact (σ.clauseSat_mapClause_iff c' α).2 (h c' hc')

end LiteralRenaming

/-! ### Global and local symmetry rules: SRC-I and SRC-II (Definition 4) -/

/-- A resolution derivation with the **global symmetry rule** (SRC-I, Definition 4), stored in
reverse chronological order. -/
inductive IsSRCI {V : Type*} [DecidableEq V] (A : ClauseSet V) :
    List (SetClause V) → Prop
  /-- Empty derivation (0 steps). -/
  | nil : IsSRCI A []
  /-- Standard resolution step. -/
  | resolvent {ls : List (SetClause V)} {c₁ c₂ : SetClause V} (l : Literal V)
      (h : IsSRCI A ls)
      (h₁ : c₁ ∈ A ∨ c₁ ∈ ls) (h₂ : c₂ ∈ A ∨ c₂ ∈ ls)
      (hl₁ : l ∈ c₁) (hl₂ : l.negate ∈ c₂) :
      IsSRCI A (resolvent c₁ c₂ l :: ls)
  /-- Global symmetry step: `σ(A) ⊆ A` allows deriving `σ(c)` from an earlier clause `c`. -/
  | symm {ls : List (SetClause V)} {c : SetClause V} (σ : LiteralRenaming V)
      (h : IsSRCI A ls)
      (hc : c ∈ A ∨ c ∈ ls)
      (hσ : σ.IsSymmetry A) :
      IsSRCI A (σ.mapClause c :: ls)

/-- `A ⊢_n^{SRC-I} B`: derivability in SRC-I in at most `n` steps (Definition 4). -/
def SRCIDerivesIn {V : Type*} [DecidableEq V] (A : ClauseSet V) (n : ℕ) (B : ClauseSet V) :
    Prop :=
  ∃ ls, IsSRCI A ls ∧ ls.length ≤ n ∧ ∀ c ∈ B, c ∈ A ∨ c ∈ ls

/-- Characterization of `SRCIDerivesIn`. -/
theorem srciDerivesIn_iff {V : Type*} [DecidableEq V] (A : ClauseSet V) (n : ℕ)
    (B : ClauseSet V) :
    SRCIDerivesIn A n B ↔ ∃ ls, IsSRCI A ls ∧ ls.length ≤ n ∧ ∀ c ∈ B, c ∈ A ∨ c ∈ ls :=
  Iff.rfl

/-- A resolution derivation with the **local symmetry rule** (SRC-II, Definition 4), stored in
reverse chronological order. In a `localSymm` step, `ls'` is a subsequence (`Sublist`) of `ls`
deriving `c` from `F' ⊆ A`, and `σ(F') ⊆ A` permits deriving `σ(c)` in one step. -/
inductive IsSRCII {V : Type*} [DecidableEq V] :
    ClauseSet V → List (SetClause V) → Prop
  /-- Empty derivation (0 steps). -/
  | nil {A : ClauseSet V} : IsSRCII A []
  /-- Standard resolution step. -/
  | resolvent {A : ClauseSet V} {ls : List (SetClause V)}
      {c₁ c₂ : SetClause V} (l : Literal V)
      (h : IsSRCII A ls)
      (h₁ : c₁ ∈ A ∨ c₁ ∈ ls) (h₂ : c₂ ∈ A ∨ c₂ ∈ ls)
      (hl₁ : l ∈ c₁) (hl₂ : l.negate ∈ c₂) :
      IsSRCII A (resolvent c₁ c₂ l :: ls)
  /-- Local symmetry step (Definition 4). -/
  | localSymm {A F' : ClauseSet V} {ls ls' : List (SetClause V)}
      {c : SetClause V} (σ : LiteralRenaming V)
      (h : IsSRCII A ls)
      (hsub : F' ⊆ A)
      (hsubseq : ls'.Sublist ls)
      (h' : IsSRCII F' ls')
      (hc : c ∈ F' ∨ c ∈ ls')
      (hσ : σ.mapClauseSet F' ⊆ A) :
      IsSRCII A (σ.mapClause c :: ls)

/-- `A ⊢_n^{SRC-II} B`: derivability in SRC-II in at most `n` steps (Definition 4). -/
def SRCIIDerivesIn {V : Type*} [DecidableEq V] (A : ClauseSet V) (n : ℕ) (B : ClauseSet V) :
    Prop :=
  ∃ ls, IsSRCII A ls ∧ ls.length ≤ n ∧ ∀ c ∈ B, c ∈ A ∨ c ∈ ls

/-- Characterization of `SRCIIDerivesIn`. -/
theorem srciiDerivesIn_iff {V : Type*} [DecidableEq V] (A : ClauseSet V) (n : ℕ)
    (B : ClauseSet V) :
    SRCIIDerivesIn A n B ↔ ∃ ls, IsSRCII A ls ∧ ls.length ≤ n ∧ ∀ c ∈ B, c ∈ A ∨ c ∈ ls :=
  Iff.rfl

/-- `A ⊢_n^{SRC-II, w} B`: weak derivability in SRC-II in at most `n` steps. -/
def SRCIIDerivesWeakIn {V : Type*} [DecidableEq V] (A : ClauseSet V) (n : ℕ) (B : ClauseSet V) :
    Prop :=
  ∃ B', IsSubsumedBy B B' ∧ SRCIIDerivesIn A n B'

/-- Characterization of `SRCIIDerivesWeakIn`. -/
theorem srciiDerivesWeakIn_iff {V : Type*} [DecidableEq V] (A : ClauseSet V) (n : ℕ)
    (B : ClauseSet V) :
    SRCIIDerivesWeakIn A n B ↔ ∃ B', IsSubsumedBy B B' ∧ SRCIIDerivesIn A n B' :=
  Iff.rfl

/-- `resolvent` cardinality bound: `|resolvent c₁ c₂ l| ≤ |c₁.erase l| + |c₂.erase l.negate|`. -/
theorem card_resolvent_le {V : Type*} [DecidableEq V] (c₁ c₂ : SetClause V) (l : Literal V) :
    (resolvent c₁ c₂ l).card ≤ (c₁.erase l).card + (c₂.erase l.negate).card :=
  Finset.card_union_le _ _

/-- Every plain resolution derivation is an SRC-I derivation. -/
theorem IsResDerivation.toSRCI {V : Type*} [DecidableEq V] {A : ClauseSet V}
    {ls : List (SetClause V)} (h : IsResDerivation A ls) : IsSRCI A ls := by
  induction h with
  | nil => exact .nil
  | resolvent l _ h₁ h₂ hl₁ hl₂ ih => exact ih.resolvent l h₁ h₂ hl₁ hl₂

/-- Every SRC-I derivation is an SRC-II derivation. -/
theorem IsSRCI.toSRCII {V : Type*} [DecidableEq V] {A : ClauseSet V}
    {ls : List (SetClause V)} (h : IsSRCI A ls) : IsSRCII A ls := by
  induction h with
  | nil => exact .nil
  | resolvent l _ h₁ h₂ hl₁ hl₂ ih => exact ih.resolvent l h₁ h₂ hl₁ hl₂
  | symm σ _ hc hσ ih =>
    exact ih.localSymm σ (Finset.Subset.refl A) (List.Sublist.refl _) ih hc hσ

/-- Every plain resolution derivation is an SRC-II derivation. -/
theorem IsResDerivation.toSRCII {V : Type*} [DecidableEq V] {A : ClauseSet V}
    {ls : List (SetClause V)} (h : IsResDerivation A ls) : IsSRCII A ls :=
  h.toSRCI.toSRCII

/-- Soundness of SRC-II: every clause derived in SRC-II is satisfied by every satisfying assignment
of `A`. -/
theorem IsSRCII.sat_of_mem {V : Type*} [DecidableEq V] {A : ClauseSet V}
    {ls : List (SetClause V)} (h : IsSRCII A ls) :
    ∀ {α : V → Bool}, A.Sat α → ∀ {c : SetClause V}, c ∈ ls → ClauseSat c α := by
  induction h with
  | nil =>
    intro α _ c hc
    cases hc
  | resolvent l _ h₁ h₂ _ _ ih =>
    intro α hα c hc
    rcases List.mem_cons.1 hc with rfl | htail
    · have hs₁ : ClauseSat _ α := h₁.elim (fun hm => hα _ hm) (fun hm => ih hα hm)
      have hs₂ : ClauseSat _ α := h₂.elim (fun hm => hα _ hm) (fun hm => ih hα hm)
      exact clauseSat_resolvent hs₁ hs₂
    · exact ih hα htail
  | localSymm σ _ _ _ _ hc hσ ih ih' =>
    intro α hα d hd
    rcases List.mem_cons.1 hd with rfl | htail
    · have hF' : _ := (σ.clauseSet_sat_mapClauseSet_iff _ α).1 (clauseSet_sat_mono hα hσ)
      have hcs : ClauseSat _ (σ.pullbackAssign α) :=
        hc.elim (fun hm => hF' _ hm) (fun hm => ih' hF' hm)
      exact (σ.clauseSat_mapClause_iff _ α).2 hcs
    · exact ih hα htail

/-- Refutation soundness of SRC-II. -/
theorem not_clauseSetSat_of_srciiDerivesIn_empty {V : Type*} [DecidableEq V]
    {A : ClauseSet V} {n : ℕ} (h : SRCIIDerivesIn A n {∅}) : ¬ ClauseSetSat A := by
  rintro ⟨α, hα⟩
  obtain ⟨ls, hls, -, hcov⟩ := h
  rcases hcov ∅ (Finset.mem_singleton_self ∅) with hA | hmem
  · exact not_clauseSat_empty α (hα ∅ hA)
  · exact not_clauseSat_empty α (hls.sat_of_mem hα hmem)

/-- Refutation soundness of SRC-I. -/
theorem not_clauseSetSat_of_srciDerivesIn_empty {V : Type*} [DecidableEq V]
    {A : ClauseSet V} {n : ℕ} (h : SRCIDerivesIn A n {∅}) : ¬ ClauseSetSat A := by
  obtain ⟨ls, hls, hlen, hcov⟩ := h
  exact not_clauseSetSat_of_srciiDerivesIn_empty ⟨ls, hls.toSRCII, hlen, hcov⟩

/-! ### Combination lemmas for SRC-II (Lemma 5) -/

namespace IsSRCII

variable {V : Type*} [DecidableEq V]

/-- Premise monotonicity for `IsSRCII`. -/
theorem mono {A C : ClauseSet V} {ls : List (SetClause V)} (h : IsSRCII A ls)
    (hAC : A ⊆ C) : IsSRCII C ls := by
  induction h generalizing C with
  | nil => exact .nil
  | resolvent l _ h₁ h₂ hl₁ hl₂ ih =>
    exact (ih hAC).resolvent l (h₁.imp (fun hm => hAC hm) id) (h₂.imp (fun hm => hAC hm) id) hl₁ hl₂
  | localSymm σ _ hsub hsubseq h' hc hσ ih _ =>
    exact (ih hAC).localSymm σ (hsub.trans hAC) hsubseq h' hc (hσ.trans hAC)

/-- Composing a plain resolution derivation on top of an SRC-II derivation. -/
theorem comp_res {A B : ClauseSet V} {ls₁ ls₂ : List (SetClause V)}
    (h₁ : IsSRCII A ls₁) (h₂ : IsResDerivation B ls₂)
    (hB : ∀ c ∈ B, c ∈ A ∨ c ∈ ls₁) : IsSRCII A (ls₂ ++ ls₁) := by
  induction h₂ with
  | nil => exact h₁
  | @resolvent ls' c₁ c₂ l _ hc₁ hc₂ hl₁ hl₂ ih =>
    have lift : ∀ c, (c ∈ B ∨ c ∈ ls') → (c ∈ A ∨ c ∈ ls' ++ ls₁) := by
      intro c hc
      rcases hc with hc | hc
      · rcases hB c hc with hA | hls
        · exact Or.inl hA
        · exact Or.inr (List.mem_append_right _ hls)
      · exact Or.inr (List.mem_append_left ls₁ hc)
    exact ih.resolvent l (lift c₁ hc₁) (lift c₂ hc₂) hl₁ hl₂

/-- Concatenating two SRC-II derivations from the same premise set. -/
theorem append {A : ClauseSet V} {ls₁ ls₂ : List (SetClause V)}
    (h₁ : IsSRCII A ls₁) (h₂ : IsSRCII A ls₂) : IsSRCII A (ls₂ ++ ls₁) := by
  induction h₂ with
  | nil => exact h₁
  | resolvent l _ hc₁ hc₂ hl₁ hl₂ ih =>
    exact (ih h₁).resolvent l (hc₁.imp id (List.mem_append_left ls₁))
      (hc₂.imp id (List.mem_append_left ls₁)) hl₁ hl₂
  | localSymm σ _ hsub hsubseq h' hc hσ ih _ =>
    have hsubseq' : _ := hsubseq.append (List.nil_sublist ls₁)
    rw [List.append_nil] at hsubseq'
    exact (ih h₁).localSymm σ hsub hsubseq' h' hc hσ

end IsSRCII

/-- Monotonicity of `SRCIIDerivesIn` in the step bound. -/
theorem SRCIIDerivesIn.mono_steps {V : Type*} [DecidableEq V] {A B : ClauseSet V} {n m : ℕ}
    (h : SRCIIDerivesIn A n B) (hnm : n ≤ m) : SRCIIDerivesIn A m B := by
  obtain ⟨ls, hls, hlen, hcov⟩ := h
  exact ⟨ls, hls, hlen.trans hnm, hcov⟩

/-- Monotonicity of `SRCIIDerivesWeakIn` in the step bound. -/
theorem SRCIIDerivesWeakIn.mono_steps {V : Type*} [DecidableEq V] {A B : ClauseSet V} {n m : ℕ}
    (h : SRCIIDerivesWeakIn A n B) (hnm : n ≤ m) : SRCIIDerivesWeakIn A m B := by
  obtain ⟨B', hsub, hder⟩ := h
  exact ⟨B', hsub, hder.mono_steps hnm⟩

/-- Weak SRC-II derivation of `{∅}` is equivalent to strong SRC-II derivation of `{∅}`. -/
@[simp]
theorem srciiDerivesWeakIn_singleton_empty_iff {V : Type*} [DecidableEq V]
    (A : ClauseSet V) (n : ℕ) :
    SRCIIDerivesWeakIn A n {∅} ↔ SRCIIDerivesIn A n {∅} := by
  constructor
  · rintro ⟨B', hsub, ls, hls, hlen, hcov⟩
    have hempty : (∅ : SetClause V) ∈ B' := (isSubsumedBy_singleton_empty B').1 hsub
    refine ⟨ls, hls, hlen, ?_⟩
    intro c hc
    rw [Finset.mem_singleton.1 hc]
    exact hcov ∅ hempty
  · intro h
    exact ⟨{∅}, isSubsumedBy_refl _, h⟩

/-- **Lemma 5(a)**: `A ⊢_n^{SRC-II} B` and `A ⊆ C` implies `C ⊢_n^{SRC-II} B`. -/
theorem lemma_5a {V : Type*} [DecidableEq V] {A B C : ClauseSet V} {n : ℕ}
    (h : SRCIIDerivesIn A n B) (hAC : A ⊆ C) : SRCIIDerivesIn C n B := by
  obtain ⟨ls, hls, hlen, hcov⟩ := h
  exact ⟨ls, hls.mono hAC, hlen, fun c hc => (hcov c hc).imp (fun hm => hAC hm) id⟩

/-- **Lemma 5(b)**: `A ⊢_n^{SRC-II} B` and `B ⊢_m C` implies `A ⊢_{n+m}^{SRC-II} C`. -/
theorem lemma_5b {V : Type*} [DecidableEq V] {A B C : ClauseSet V} {n m : ℕ}
    (h₁ : SRCIIDerivesIn A n B) (h₂ : ResDerivesIn B m C) :
    SRCIIDerivesIn A (n + m) C := by
  obtain ⟨ls₁, hls₁, hlen₁, hcov₁⟩ := h₁
  obtain ⟨ls₂, hls₂, hlen₂, hcov₂⟩ := h₂
  refine ⟨ls₂ ++ ls₁, hls₁.comp_res hls₂ hcov₁, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · intro c hc
    rcases hcov₂ c hc with hB | hls
    · rcases hcov₁ c hB with hA | hls'
      · exact Or.inl hA
      · exact Or.inr (List.mem_append_right _ hls')
    · exact Or.inr (List.mem_append_left ls₁ hls)

/-- **Lemma 5(c)**: `A ⊢_n^{SRC-II} B` and `C ⊢_m^{SRC-II} D` implies
`A ∪ C ⊢_{n+m}^{SRC-II} B ∪ D`. -/
theorem lemma_5c {V : Type*} [DecidableEq V] {A B C D : ClauseSet V} {n m : ℕ}
    (h₁ : SRCIIDerivesIn A n B) (h₂ : SRCIIDerivesIn C m D) :
    SRCIIDerivesIn (A ∪ C) (n + m) (B ∪ D) := by
  obtain ⟨ls₁, hls₁, hlen₁, hcov₁⟩ := lemma_5a h₁ Finset.subset_union_left
  obtain ⟨ls₂, hls₂, hlen₂, hcov₂⟩ := lemma_5a h₂ Finset.subset_union_right
  refine ⟨ls₂ ++ ls₁, hls₁.append hls₂, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · intro c hc
    rcases Finset.mem_union.1 hc with hB | hD
    · exact (hcov₁ c hB).imp id (List.mem_append_right ls₂)
    · exact (hcov₂ c hD).imp id (List.mem_append_left ls₁)

/-! ### Sequential elimination and embedding helpers -/

/-- Resolving a disjunction of positive literals `S.image (fun s ↦ (v s, true))` sequentially
against clauses `insert (v s, false) (R s)` derives `S.biUnion R` in `S.card` steps, provided
`v` is injective on `S` and no variable `v t` (`t ∈ S`) appears in any `R s`. -/
theorem resDerivesIn_biUnion_elim {V ι : Type*} [DecidableEq V]
    {A : ClauseSet V} (S : Finset ι) (v : ι → V) (R : ι → SetClause V)
    (hinj : Set.InjOn v (S : Set ι))
    (hdisj : ∀ s ∈ S, ∀ t ∈ S, ∀ b : Bool, ((v t, b) : Literal V) ∉ R s)
    (hpos : S.image (fun s => ((v s, true) : Literal V)) ∈ A)
    (hneg : ∀ s ∈ S, insert ((v s, false) : Literal V) (R s) ∈ A) :
    ResDerivesIn A S.card {S.biUnion R} := by
  classical
  suffices ∀ (T : Finset ι), T ⊆ S →
      ResDerivesIn A T.card
        {((S \ T).image (fun s => ((v s, true) : Literal V))) ∪ T.biUnion R} by
    have hS := this S (Finset.Subset.refl S)
    simpa only [Finset.sdiff_self, Finset.image_empty, Finset.empty_union] using hS
  intro T hTS
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Finset.sdiff_empty, Finset.biUnion_empty, Finset.union_empty]
    exact resDerivesIn_of_subset (Finset.singleton_subset_iff.2 hpos)
  | @insert a T ha ih =>
    have haS : a ∈ S := hTS (Finset.mem_insert_self a T)
    have hTsub : T ⊆ S := (Finset.subset_insert a T).trans hTS
    obtain ⟨ls, hls, hlen, hcov⟩ := ih hTsub
    let c₁ := (S \ T).image (fun s => ((v s, true) : Literal V)) ∪ T.biUnion R
    let c₂ := insert ((v a, false) : Literal V) (R a)
    have hc₁ : c₁ ∈ A ∨ c₁ ∈ ls := hcov c₁ (Finset.mem_singleton_self c₁)
    have hc₂ : c₂ ∈ A ∨ c₂ ∈ ls := Or.inl (hneg a haS)
    have hl₁ : ((v a, true) : Literal V) ∈ c₁ :=
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, Finset.mem_sdiff.2 ⟨haS, ha⟩, rfl⟩)
    have hl₂ : Std.Sat.Literal.negate (v a, true) ∈ c₂ := Finset.mem_insert_self _ _
    have hres_eq : resolvent c₁ c₂ (v a, true) =
        (S \ insert a T).image (fun s => ((v s, true) : Literal V)) ∪
          (insert a T).biUnion R := by
      ext x
      rw [mem_resolvent]
      simp only [c₁, c₂, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_biUnion, Std.Sat.Literal.negate, Bool.not_true]
      constructor
      · rintro (⟨hne, ⟨s, ⟨hsS, hsT⟩, rfl⟩ | ⟨t, htT, hxt⟩⟩ | ⟨hne, rfl | hxR⟩)
        · left
          refine ⟨s, ⟨hsS, ?_⟩, rfl⟩
          rintro (rfl | hsT')
          · exact hne rfl
          · exact hsT hsT'
        · exact Or.inr ⟨t, Or.inr htT, hxt⟩
        · exact (hne rfl).elim
        · exact Or.inr ⟨a, Or.inl rfl, hxR⟩
      · rintro (⟨s, ⟨hsS, hns⟩, rfl⟩ | ⟨t, rfl | htT, hxt⟩)
        · left
          refine ⟨?_, Or.inl ⟨s, ⟨hsS, fun h => hns (Or.inr h)⟩, rfl⟩⟩
          intro heq
          have hvs : v s = v a := congrArg Prod.fst heq
          exact hns (Or.inl (hinj hsS haS hvs))
        · right
          refine ⟨?_, Or.inr hxt⟩
          rintro rfl
          exact hdisj t haS t haS false hxt
        · left
          refine ⟨?_, Or.inr ⟨t, htT, hxt⟩⟩
          rintro rfl
          exact hdisj t (hTsub htT) a haS true hxt
    refine ⟨resolvent c₁ c₂ (v a, true) :: ls, hls.resolvent (v a, true) hc₁ hc₂ hl₁ hl₂, ?_, ?_⟩
    · rw [List.length_cons, Finset.card_insert_of_notMem ha]
      omega
    · intro c hc
      rw [Finset.mem_singleton.1 hc, ← hres_eq]
      exact Or.inr (List.mem_cons_self ..)

/-- Embedding a clause along an injective variable map `f : V₁ ↪ V₂`. -/
def embedClause {V₁ V₂ : Type*} (f : V₁ ↪ V₂) (c : SetClause V₁) : SetClause V₂ :=
  c.map ⟨fun l => (f l.1, l.2), fun l₁ l₂ h => by
    rcases l₁ with ⟨v₁, b₁⟩
    rcases l₂ with ⟨v₂, b₂⟩
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (f.injective h.1) h.2⟩

/-- Membership in `embedClause f c`. -/
@[simp]
theorem mem_embedClause {V₁ V₂ : Type*} (f : V₁ ↪ V₂) (c : SetClause V₁) (l : Literal V₂) :
    l ∈ embedClause f c ↔ ∃ l' ∈ c, (f l'.1, l'.2) = l := by
  simp only [embedClause, Finset.mem_map]
  rfl

/-- `embedClause` commutes with `resolvent`. -/
theorem embedClause_resolvent {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (f : V₁ ↪ V₂) (c₁ c₂ : SetClause V₁) (l : Literal V₁) :
    embedClause f (resolvent c₁ c₂ l) =
      resolvent (embedClause f c₁) (embedClause f c₂) (f l.1, l.2) := by
  ext x
  rw [mem_embedClause, mem_resolvent]
  constructor
  · rintro ⟨⟨v, b⟩, hy, rfl⟩
    rcases mem_resolvent.1 hy with ⟨hne, hy₁⟩ | ⟨hne, hy₂⟩
    · refine Or.inl ⟨?_, (mem_embedClause f c₁ _).2 ⟨(v, b), hy₁, rfl⟩⟩
      intro heq
      rcases l with ⟨vl, bl⟩
      simp only [Prod.mk.injEq] at heq
      exact hne (Prod.ext (f.injective heq.1) heq.2)
    · refine Or.inr ⟨?_, (mem_embedClause f c₂ _).2 ⟨(v, b), hy₂, rfl⟩⟩
      intro heq
      rcases l with ⟨vl, bl⟩
      simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at heq
      exact hne (Prod.ext (f.injective heq.1) heq.2)
  · rintro (⟨hne, hx₁⟩ | ⟨hne, hx₂⟩)
    · obtain ⟨⟨v, b⟩, hv₁, rfl⟩ := (mem_embedClause f c₁ x).1 hx₁
      refine ⟨(v, b), mem_resolvent.2 (Or.inl ⟨?_, hv₁⟩), rfl⟩
      intro heq
      rcases l with ⟨vl, bl⟩
      simp only [Prod.mk.injEq] at heq
      exact hne (by simp [heq.1, heq.2])
    · obtain ⟨⟨v, b⟩, hv₂, rfl⟩ := (mem_embedClause f c₂ x).1 hx₂
      refine ⟨(v, b), mem_resolvent.2 (Or.inr ⟨?_, hv₂⟩), rfl⟩
      intro heq
      rcases l with ⟨vl, bl⟩
      simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at heq
      exact hne (by simp [Std.Sat.Literal.negate, heq.1, heq.2])

/-- `embedClause` is injective. -/
theorem embedClause_injective {V₁ V₂ : Type*} (f : V₁ ↪ V₂) :
    Function.Injective (embedClause f) := by
  intro c₁ c₂ h
  ext ⟨v, b⟩
  have hmem : (f v, b) ∈ embedClause f c₁ ↔ (f v, b) ∈ embedClause f c₂ := by rw [h]
  simp only [mem_embedClause, Prod.mk.injEq, f.injective.eq_iff] at hmem
  simpa using hmem

/-- `embedClause` maps `∅` to `∅`. -/
@[simp]
theorem embedClause_empty {V₁ V₂ : Type*} (f : V₁ ↪ V₂) :
    embedClause f (∅ : SetClause V₁) = ∅ :=
  Finset.map_empty _

/-- Embedding a clause set along an injective variable map `f : V₁ ↪ V₂`. -/
def embedClauseSet {V₁ V₂ : Type*} (f : V₁ ↪ V₂) (F : ClauseSet V₁) : ClauseSet V₂ :=
  F.map ⟨embedClause f, embedClause_injective f⟩

/-- Membership in `embedClauseSet f F`. -/
@[simp]
theorem mem_embedClauseSet {V₁ V₂ : Type*} (f : V₁ ↪ V₂) (F : ClauseSet V₁)
    (c : SetClause V₂) : c ∈ embedClauseSet f F ↔ ∃ c' ∈ F, embedClause f c' = c := by
  simp only [embedClauseSet, Finset.mem_map, Function.Embedding.coeFn_mk]

/-- `embedClause f c ∈ embedClauseSet f F ↔ c ∈ F`. -/
theorem apply_mem_embedClauseSet {V₁ V₂ : Type*} (f : V₁ ↪ V₂) (F : ClauseSet V₁)
    (c : SetClause V₁) : embedClause f c ∈ embedClauseSet f F ↔ c ∈ F := by
  simp only [mem_embedClauseSet]
  constructor
  · rintro ⟨c', hc', heq⟩
    rwa [embedClause_injective f heq] at hc'
  · intro hc
    exact ⟨c, hc, rfl⟩

/-- `embedClauseSet` distributes over union. -/
theorem embedClauseSet_union {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (f : V₁ ↪ V₂) (F₁ F₂ : ClauseSet V₁) :
    embedClauseSet f (F₁ ∪ F₂) = embedClauseSet f F₁ ∪ embedClauseSet f F₂ := by
  ext c
  simp only [mem_embedClauseSet, Finset.mem_union]
  constructor
  · rintro ⟨c', hc' | hc', rfl⟩
    · exact Or.inl ⟨c', hc', rfl⟩
    · exact Or.inr ⟨c', hc', rfl⟩
  · rintro (⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩)
    · exact ⟨c', Or.inl hc', rfl⟩
    · exact ⟨c', Or.inr hc', rfl⟩

/-- Monotonicity of `SRCIDerivesIn` in the step bound. -/
theorem SRCIDerivesIn.mono_steps {V : Type*} [DecidableEq V] {A B : ClauseSet V} {n m : ℕ}
    (h : SRCIDerivesIn A n B) (hnm : n ≤ m) : SRCIDerivesIn A m B := by
  obtain ⟨ls, hls, hlen, hcov⟩ := h
  exact ⟨ls, hls, hlen.trans hnm, hcov⟩

end Papers.lipics_stacs_2021_58

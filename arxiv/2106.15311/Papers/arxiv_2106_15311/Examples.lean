module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rick Erkens, Jan Friso Groote, "A Set
   Automaton to Locate All Pattern Matches in a Term", arXiv:2106.15311v1,
   https://arxiv.org/abs/2106.15311v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15311.Correctness

/-!
# Concrete Running Examples, Non-Vacuity Witnesses, and Formalization-Note Counterexamples

This module provides concrete intended-domain instantiations of the set automaton framework from
Rick Erkens and Jan Friso Groote, *"A Set Automaton to Locate All Pattern Matches in a Term"*
(`arXiv:2106.15311v1`), together with compiling counterexamples establishing the sharpness of the
repaired statements noted in `README.md` (`## Formalization Notes`).

## Main definitions

- `Papers.arxiv_2106_15311.ExampleLang`: concrete signature with constants `a, b, c, d`,
  unary symbol `g`, and binary symbol `f`.
- `Papers.arxiv_2106_15311.ConstOnlyLang`: constants-only signature (`maxArity = 0`) with a
  single constant `a`.
- `Papers.arxiv_2106_15311.LiteralHistoryRespects`,
  `Papers.arxiv_2106_15311.LiteralHistoryRespectsForall`: literal transcriptions of the
  history definition in Section 6.2 (`main.tex` lines 938–944) for sharpness verification.

## Main results

- `Papers.arxiv_2106_15311.assocExample_matches`: verifies the Section 3 running example
  `ℓ₁ = f(f(ω, ω), ω)`, `ℓ₂ = f(ω, f(ω, ω))` on `t = f(f(a, f(a, a)), a)`.
- `Papers.arxiv_2106_15311.bigboyExample_matches`: verifies Example `ex:bigboy` /
  `ex:evaltree` (`ℓ = f(f(ω, g(ω)), g(ω))` on `t = f(g(a), f(f(a, g(a)), g(a)))`).
- `Papers.arxiv_2106_15311.constructedAutomaton_nonvacuity`: joint non-vacuity witness on a
  non-degenerate multi-symbol signature and multi-pattern set.
- `Papers.arxiv_2106_15311.literal_historyRespects_counterexample_quantifier`: refutes the
  existential quantifier `∃ r' ∈ pos(mo), ¬ r ≤ r'` in the literal Section 6.2 history
  definition even on a root goal (`q = ε`).
- `Papers.arxiv_2106_15311.literal_historyRespects_counterexample_prefix`: refutes omitting
  the `q.` announcement-position offset in the Section 6.2 history definition even after changing
  `∃ r'` to `∀ r'`.
- `Papers.arxiv_2106_15311.literal_positionBound_counterexample_constantsOnly`: refutes the
  unguarded Lemma `lem:positionbound` on a constants-only signature (`maxArity = 0`).
-/

public section

namespace Papers.arxiv_2106_15311

universe u v

section ExampleSignature

/-- Four constant symbols `a, b, c, d` used across the paper's examples and counterexamples. -/
inductive ConstSym : Type
  | a
  | b
  | c
  | d
  deriving DecidableEq

/-- Concrete finite signature with constants `{a, b, c, d}`, unary symbol `g`, and binary symbol
`f`. -/
@[expose]
def ExampleLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => ConstSym
    | 1 => PUnit
    | 2 => PUnit
    | _ + 3 => PEmpty
  Relations _ := PEmpty

instance ExampleLang.instDecidableEqFunctions :
    ∀ n : ℕ, DecidableEq (ExampleLang.Functions n)
  | 0 => inferInstanceAs (DecidableEq ConstSym)
  | 1 => inferInstanceAs (DecidableEq PUnit)
  | 2 => inferInstanceAs (DecidableEq PUnit)
  | _ + 3 => inferInstanceAs (DecidableEq PEmpty)

/-- Explicit finite enumeration of all function symbols in `ExampleLang`. -/
def exampleFunSymList : List (FunSym ExampleLang) :=
  [⟨0, ConstSym.a⟩, ⟨0, ConstSym.b⟩, ⟨0, ConstSym.c⟩, ⟨0, ConstSym.d⟩,
    ⟨1, PUnit.unit⟩, ⟨2, PUnit.unit⟩]

instance ExampleLang.instFintypeFunSym : Fintype (FunSym ExampleLang) where
  elems := exampleFunSymList.toFinset
  complete := by
    rintro ⟨n, sym⟩
    match n, sym with
    | 0, ConstSym.a => decide
    | 0, ConstSym.b => decide
    | 0, ConstSym.c => decide
    | 0, ConstSym.d => decide
    | 1, PUnit.unit => decide
    | 2, PUnit.unit => decide
    | _ + 3, e => exact e.elim

theorem maxArity_exampleLang : maxArity ExampleLang = 2 := by
  apply le_antisymm
  · rw [maxArity_le_iff]
    rintro ⟨n, sym⟩
    match n, sym with
    | 0, _ => exact Nat.zero_le 2
    | 1, _ => exact Nat.le_succ 1
    | 2, _ => exact le_rfl
    | _ + 3, e => exact e.elim
  · exact arity_le_maxArity (L := ExampleLang) ⟨2, PUnit.unit⟩

/-- Open constant term over `ExampleLang`. -/
@[expose]
def exOpenConst (sym : ConstSym) : OpenTerm ExampleLang :=
  FirstOrder.Language.Term.func (l := 0) sym Fin.elim0

/-- Open unary application `g(t)` over `ExampleLang`. -/
@[expose]
def exOpenG (t : OpenTerm ExampleLang) : OpenTerm ExampleLang :=
  FirstOrder.Language.Term.func (l := 1) PUnit.unit (fun _ ↦ t)

/-- Open binary application `f(t₁, t₂)` over `ExampleLang`. -/
@[expose]
def exOpenF (t₁ t₂ : OpenTerm ExampleLang) : OpenTerm ExampleLang :=
  FirstOrder.Language.Term.func (l := 2) PUnit.unit (fun i ↦ if i.val = 0 then t₁ else t₂)

/-- Closed constant term over `ExampleLang`. -/
@[expose]
def exClosedConst (sym : ConstSym) : ClosedTerm ExampleLang :=
  FirstOrder.Language.Term.func (l := 0) sym Fin.elim0

/-- Closed unary application `g(t)` over `ExampleLang`. -/
@[expose]
def exClosedG (t : ClosedTerm ExampleLang) : ClosedTerm ExampleLang :=
  FirstOrder.Language.Term.func (l := 1) PUnit.unit (fun _ ↦ t)

/-- Closed binary application `f(t₁, t₂)` over `ExampleLang`. -/
@[expose]
def exClosedF (t₁ t₂ : ClosedTerm ExampleLang) : ClosedTerm ExampleLang :=
  FirstOrder.Language.Term.func (l := 2) PUnit.unit (fun i ↦ if i.val = 0 then t₁ else t₂)

/-- Constant pattern over `ExampleLang`. -/
@[expose]
def exPatConst (sym : ConstSym) : Pattern ExampleLang :=
  ⟨exOpenConst sym, by intro h; cases h⟩

/-- Pattern `f(t₁, t₂)` over `ExampleLang`. -/
@[expose]
def exPatF (t₁ t₂ : OpenTerm ExampleLang) : Pattern ExampleLang :=
  ⟨exOpenF t₁ t₂, by intro h; cases h⟩

/-- Position `1` (`[1]`). -/
@[expose]
def pos1 : Position := Position.singleton 1

/-- Position `2` (`[2]`). -/
@[expose]
def pos2 : Position := Position.singleton 2

private theorem termDomain_exConst {α : Type*} (sym : ConstSym) :
    termDomain (L := ExampleLang) (α := α)
      (.func (l := 0) (sym : ExampleLang.Functions 0) Fin.elim0) = {Position.root} := by
  change insert Position.root _ = {Position.root}
  simp

private theorem termDomain_exG {α : Type*} (t : ExampleLang.Term α) :
    termDomain (L := ExampleLang)
      (.func (l := 1) (PUnit.unit : ExampleLang.Functions 1) fun _ ↦ t) =
      insert Position.root ((termDomain t).image (pos1.append ·)) := by
  change insert Position.root _ = _
  ext p
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  constructor
  · rintro (rfl | ⟨i, q, hq, rfl⟩)
    · exact Or.inl rfl
    · right
      have hi : i.val = 0 := by omega
      exact ⟨q, hq, Position.ext (by
        change (1 : ℕ+) :: q.toList = (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+) :: q.toList
        congr 1
        exact PNat.eq (by change 1 = i.val + 1; omega))⟩
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨0, Nat.zero_lt_one⟩, q, hq, rfl⟩

private theorem termDomain_exF {α : Type*} (t₁ t₂ : ExampleLang.Term α) :
    termDomain (L := ExampleLang)
        (.func (l := 2) (PUnit.unit : ExampleLang.Functions 2)
          fun i ↦ if i.val = 0 then t₁ else t₂) =
      insert Position.root
        (((termDomain t₁).image (pos1.append ·)) ∪ ((termDomain t₂).image (pos2.append ·))) := by
  change insert Position.root _ = _
  ext p
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_union,
    Finset.mem_image, true_and]
  constructor
  · rintro (rfl | ⟨i, q, hq, rfl⟩)
    · exact Or.inl rfl
    · right
      have hi : i.val = 0 ∨ i.val = 1 := by omega
      rcases hi with hi | hi
      · left
        simp only [hi, ↓reduceIte] at hq
        exact ⟨q, hq, Position.ext (by
          change (1 : ℕ+) :: q.toList = (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+) :: q.toList
          congr 1
          exact PNat.eq (by change 1 = i.val + 1; omega))⟩
      · right
        simp only [hi, Nat.one_ne_zero, ↓reduceIte] at hq
        exact ⟨q, hq, Position.ext (by
          change (2 : ℕ+) :: q.toList = (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+) :: q.toList
          congr 1
          exact PNat.eq (by change 2 = i.val + 1; omega))⟩
  · rintro (rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨0, by decide⟩, q, by simpa using hq, rfl⟩
    · exact Or.inr ⟨⟨1, by decide⟩, q, by simpa using hq, rfl⟩

/-- Associativity pattern `ℓ₁ = f(f(ω, ω), ω)` from Section 3. -/
@[expose]
def assocPat1 : Pattern ExampleLang :=
  exPatF (exOpenF omega omega) omega

/-- Associativity pattern `ℓ₂ = f(ω, f(ω, ω))` from Section 3. -/
@[expose]
def assocPat2 : Pattern ExampleLang :=
  exPatF omega (exOpenF omega omega)

/-- Running example pattern set `{ℓ₁, ℓ₂}` from Section 3. -/
@[expose]
def assocPatSet : Finset (Pattern ExampleLang) := {assocPat1, assocPat2}

theorem mem_assocPatSet_iff {ℓ : Pattern ExampleLang} :
    ℓ ∈ assocPatSet ↔ ℓ = assocPat1 ∨ ℓ = assocPat2 := by
  simp [assocPatSet]

theorem assocPatSet_nonempty : assocPatSet.Nonempty :=
  ⟨assocPat1, by simp [assocPatSet]⟩

/-- Subject term `t = f(f(a, f(a, a)), a)` from Section 3. -/
@[expose]
def assocTerm : ClosedTerm ExampleLang :=
  exClosedF (exClosedF (exClosedConst .a) (exClosedF (exClosedConst .a) (exClosedConst .a)))
    (exClosedConst .a)

private theorem assocPat1_domain :
    assocPat1.domain =
      {Position.root, pos1, pos1.append pos1, pos1.append pos2, pos2} := by
  change termDomain (exOpenF (exOpenF omega omega) omega) = _
  simp only [exOpenF, termDomain_exF, termDomain_omega, Finset.image_singleton,
    Finset.image_insert, Finset.image_union, Position.append_root]
  ext p
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  tauto

private theorem assocPat2_domain :
    assocPat2.domain =
      {Position.root, pos1, pos2, pos2.append pos1, pos2.append pos2} := by
  change termDomain (exOpenF omega (exOpenF omega omega)) = _
  simp only [exOpenF, termDomain_exF, termDomain_omega, Finset.image_singleton,
    Finset.image_insert, Finset.image_union, Position.append_root]
  ext p
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]

private theorem assocTerm_domain :
    termDomain assocTerm =
      {Position.root, pos1, pos1.append pos1, pos1.append pos2,
        (pos1.append pos2).append pos1, (pos1.append pos2).append pos2, pos2} := by
  change termDomain
      (exClosedF (exClosedF (exClosedConst .a) (exClosedF (exClosedConst .a) (exClosedConst .a)))
        (exClosedConst .a)) = _
  simp only [exClosedF, exClosedConst, termDomain_exF, termDomain_exConst,
    Finset.image_singleton, Finset.image_insert, Finset.image_union,
    Position.append_root, Position.append_assoc]
  ext p
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  tauto

/-- Verification of Section 3: for any valid labeling, evaluating the set automaton for
`{ℓ₁, ℓ₂}` on `t = f(f(a, f(a, a)), a)` finds matches `ℓ₁@ε` and `ℓ₂@1` and inspects all 7
positions of `t`. -/
theorem assocExample_matches {label : GoalSet ExampleLang → Position}
    (hvalid : IsValidLabeling label) :
    ⟨assocPat1, Position.root⟩ ∈
      evalM assocPatSet assocPatSet_nonempty label hvalid assocTerm
        ⟨(initState assocPatSet, Position.root), .root⟩ ∧
    ⟨assocPat2, pos1⟩ ∈
      evalM assocPatSet assocPatSet_nonempty label hvalid assocTerm
        ⟨(initState assocPatSet, Position.root), .root⟩ ∧
    (evalTreeNodesFinset assocPatSet assocPatSet_nonempty label hvalid assocTerm).card = 7 := by
  have h1_match : assocPat1.MatchesAt assocTerm Position.root := by
    rw [Pattern.matchesAt_iff]
    intro p' hp' u hsub hu
    rw [assocPat1_domain] at hp'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · cases Option.some.inj hsub; rfl
    · cases Option.some.inj hsub; rfl
    · exact absurd (Option.some.inj hsub).symm hu
    · exact absurd (Option.some.inj hsub).symm hu
    · exact absurd (Option.some.inj hsub).symm hu
  have h2_match : assocPat2.MatchesAt assocTerm pos1 := by
    rw [Pattern.matchesAt_iff]
    intro p' hp' u hsub hu
    rw [assocPat2_domain] at hp'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · cases Option.some.inj hsub; rfl
    · exact absurd (Option.some.inj hsub).symm hu
    · cases Option.some.inj hsub; rfl
    · exact absurd (Option.some.inj hsub).symm hu
    · exact absurd (Option.some.inj hsub).symm hu
  refine ⟨?_, ?_, ?_⟩
  · exact evalM_complete assocPatSet_nonempty hvalid assocTerm
      (by simp [assocPatSet]) h1_match
  · exact evalM_complete assocPatSet_nonempty hvalid assocTerm
      (by simp [assocPatSet]) h2_match
  · rw [evalTreeNodesFinset_card_eq_termDomain_card assocPatSet_nonempty hvalid assocTerm,
      assocTerm_domain]
    have h12 : (1 : ℕ+) ≠ 2 := by decide
    simp [pos1, pos2, Position.ext_iff, h12]

/-- Running example pattern `ℓ = f(f(ω, g(ω)), g(ω))` from Example `ex:bigboy`. -/
@[expose]
def bigboyPat : Pattern ExampleLang :=
  exPatF (exOpenF omega (exOpenG omega)) (exOpenG omega)

/-- Singleton pattern set `{ℓ}` from Example `ex:bigboy`. -/
@[expose]
def bigboyPatSet : Finset (Pattern ExampleLang) := {bigboyPat}

theorem mem_bigboyPatSet_iff {ℓ : Pattern ExampleLang} :
    ℓ ∈ bigboyPatSet ↔ ℓ = bigboyPat := by
  simp [bigboyPatSet]

theorem bigboyPatSet_nonempty : bigboyPatSet.Nonempty :=
  Finset.singleton_nonempty bigboyPat

/-- Subject term `t = f(g(a), f(f(a, g(a)), g(a)))` from Example `ex:evaltree`. -/
@[expose]
def bigboyTerm : ClosedTerm ExampleLang :=
  exClosedF (exClosedG (exClosedConst .a))
    (exClosedF (exClosedF (exClosedConst .a) (exClosedG (exClosedConst .a)))
      (exClosedG (exClosedConst .a)))

private theorem bigboyPat_domain :
    bigboyPat.domain =
      {Position.root, pos1, pos1.append pos1, pos1.append pos2,
        (pos1.append pos2).append pos1, pos2, pos2.append pos1} := by
  change termDomain (exOpenF (exOpenF omega (exOpenG omega)) (exOpenG omega)) = _
  simp only [exOpenF, exOpenG, termDomain_exF, termDomain_exG, termDomain_omega,
    Finset.image_singleton, Finset.image_insert, Finset.image_union,
    Position.append_root, Position.append_assoc]
  ext p
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  tauto

private theorem bigboyTerm_domain :
    termDomain bigboyTerm =
      {Position.root, pos1, pos1.append pos1, pos2, pos2.append pos1,
        (pos2.append pos1).append pos1, (pos2.append pos1).append pos2,
        ((pos2.append pos1).append pos2).append pos1, pos2.append pos2,
        (pos2.append pos2).append pos1} := by
  -- Note: `f(g(a), f(f(a, g(a)), g(a)))` has 10 subterm positions.
  change termDomain
      (exClosedF (exClosedG (exClosedConst .a))
        (exClosedF (exClosedF (exClosedConst .a) (exClosedG (exClosedConst .a)))
          (exClosedG (exClosedConst .a)))) = _
  simp only [exClosedF, exClosedG, exClosedConst, termDomain_exF, termDomain_exG,
    termDomain_exConst, Finset.image_singleton, Finset.image_insert, Finset.image_union,
    Position.append_root, Position.append_assoc]
  ext p
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  tauto

/-- Verification of Example `ex:bigboy` / `ex:evaltree`: `ℓ = f(f(ω, g(ω)), g(ω))` matches
`t = f(g(a), f(f(a, g(a)), g(a)))` at position `2` and `ET_M(t)` has 10 nodes (matching the 10
positions of `t`). -/
theorem bigboyExample_matches {label : GoalSet ExampleLang → Position}
    (hvalid : IsValidLabeling label) :
    ⟨bigboyPat, pos2⟩ ∈
      evalM bigboyPatSet bigboyPatSet_nonempty label hvalid bigboyTerm
        ⟨(initState bigboyPatSet, Position.root), .root⟩ ∧
    (evalTreeNodesFinset bigboyPatSet bigboyPatSet_nonempty label hvalid bigboyTerm).card = 10 := by
  have hmatch : bigboyPat.MatchesAt bigboyTerm pos2 := by
    rw [Pattern.matchesAt_iff]
    intro p' hp' u hsub hu
    rw [bigboyPat_domain] at hp'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases Option.some.inj hsub; rfl
    · cases Option.some.inj hsub; rfl
    · exact absurd (Option.some.inj hsub).symm hu
    · cases Option.some.inj hsub; rfl
    · exact absurd (Option.some.inj hsub).symm hu
    · cases Option.some.inj hsub; rfl
    · exact absurd (Option.some.inj hsub).symm hu
  refine ⟨evalM_complete bigboyPatSet_nonempty hvalid bigboyTerm
      (Finset.mem_singleton_self _) hmatch, ?_⟩
  rw [evalTreeNodesFinset_card_eq_termDomain_card bigboyPatSet_nonempty hvalid bigboyTerm,
    bigboyTerm_domain]
  have h12 : (1 : ℕ+) ≠ 2 := by decide
  simp [pos1, pos2, Position.ext_iff, h12, h12.symm]

/-- Joint non-vacuity witness on a non-degenerate finite signature (`maxArity = 2`), multi-pattern
set (`|𝓛| = 2`), valid labeling, finite constructed set automaton, and concrete closed term. -/
theorem constructedAutomaton_nonvacuity :
    ∃ (label : GoalSet ExampleLang → Position) (hvalid : IsValidLabeling label),
      let M := constructedAutomaton assocPatSet assocPatSet_nonempty label hvalid
      M.init ∈ M.states ∧
      0 < maxArity ExampleLang ∧
      ⟨assocPat1, Position.root⟩ ∈
        evalM assocPatSet assocPatSet_nonempty label hvalid assocTerm
          ⟨(initState assocPatSet, Position.root), .root⟩ ∧
      ⟨assocPat2, pos1⟩ ∈
        evalM assocPatSet assocPatSet_nonempty label hvalid assocTerm
          ⟨(initState assocPatSet, Position.root), .root⟩ := by
  rcases exists_validLabeling (L := ExampleLang) with ⟨label, hvalid⟩
  refine ⟨label, hvalid, ?_, ?_, (assocExample_matches hvalid).1,
    (assocExample_matches hvalid).2.1⟩
  · exact (constructedAutomaton assocPatSet assocPatSet_nonempty label hvalid).init_mem
  · rw [maxArity_exampleLang]
    exact Nat.zero_lt_two

end ExampleSignature

section SourceNoteCounterexamples

/-- Literal transcription of the history definition in `main.tex` (Section 6.2, lines 938–944),
with existential quantifier `∃ r' ∈ pos(mo), ¬ r ≤ r'` and unshifted position `p.r`. -/
@[expose]
def LiteralHistoryRespects {L : FirstOrder.Language.{u, v}}
    (t : ClosedTerm L) (n : GoalSet L × Position) : Prop :=
  ∀ g ∈ n.1, ∀ r ∈ g.announcement.pattern.domain, ∀ u : OpenTerm L,
    g.announcement.pattern.subterm? r = some u → u ≠ omega →
    (∃ r' ∈ g.obligation.pos, ¬ r ≤ r') →
    ClosedTerm.headAt? t (n.2.append r) = termHead? u

theorem literalHistoryRespects_iff {L : FirstOrder.Language.{u, v}}
    {t : ClosedTerm L} {n : GoalSet L × Position} :
    LiteralHistoryRespects t n ↔
      ∀ g ∈ n.1, ∀ r ∈ g.announcement.pattern.domain, ∀ u : OpenTerm L,
        g.announcement.pattern.subterm? r = some u → u ≠ omega →
        (∃ r' ∈ g.obligation.pos, ¬ r ≤ r') →
        ClosedTerm.headAt? t (n.2.append r) = termHead? u :=
  Iff.rfl

/-- Partially repaired history definition using `∀ r' ∈ pos(mo), ¬ r ≤ r'` but still omitting
the announcement-position prefix `q.` (`p.r` instead of `p.q.r` and `r ≤ r'` instead of
`q.r ≤ r'`). -/
@[expose]
def LiteralHistoryRespectsForall {L : FirstOrder.Language.{u, v}}
    (t : ClosedTerm L) (n : GoalSet L × Position) : Prop :=
  ∀ g ∈ n.1, ∀ r ∈ g.announcement.pattern.domain, ∀ u : OpenTerm L,
    g.announcement.pattern.subterm? r = some u → u ≠ omega →
    (∀ r' ∈ g.obligation.pos, ¬ r ≤ r') →
    ClosedTerm.headAt? t (n.2.append r) = termHead? u

theorem literalHistoryRespectsForall_iff {L : FirstOrder.Language.{u, v}}
    {t : ClosedTerm L} {n : GoalSet L × Position} :
    LiteralHistoryRespectsForall t n ↔
      ∀ g ∈ n.1, ∀ r ∈ g.announcement.pattern.domain, ∀ u : OpenTerm L,
        g.announcement.pattern.subterm? r = some u → u ≠ omega →
        (∀ r' ∈ g.obligation.pos, ¬ r ≤ r') →
        ClosedTerm.headAt? t (n.2.append r) = termHead? u :=
  Iff.rfl

/-- Counterexample 1 for `README.md` (`## Formalization Notes`): on `𝓛 = {f(a, b)}` and
`t = f(c, d)`, the literal history definition (Section 6.2, lines 938–944) fails at the depth-1
evaluation tree node even on a root goal (`q = ε`), showing that the quantifier `∃ r' ∈ pos(mo)`
must be `∀ r' ∈ pos(mo)`. -/
theorem literal_historyRespects_counterexample_quantifier
    {label : GoalSet ExampleLang → Position} (hvalid : IsValidLabeling label) :
    let pat : Pattern ExampleLang := exPatF (exOpenConst .a) (exOpenConst .b)
    let patSet : Finset (Pattern ExampleLang) := {pat}
    let t : ClosedTerm ExampleLang := exClosedF (exClosedConst .c) (exClosedConst .d)
    ∃ n : GoalSet ExampleLang × Position,
      EvalTreeNode patSet label t n ∧ ¬ LiteralHistoryRespects t n := by
  intro pat patSet t
  have hL : patSet.Nonempty := Finset.singleton_nonempty pat
  have hlbl0 : label (initState patSet) = Position.root := hvalid.label_initState hL
  let fSym : FunSym ExampleLang := ⟨2, PUnit.unit⟩
  have hhead0 : ClosedTerm.headAt? t (Position.root.append (label (initState patSet))) =
      some fSym := by
    rw [hlbl0, Position.root_append]
    rfl
  let g0 : MatchGoal ExampleLang := MatchGoal.fresh pat Position.root
  have hg0 : g0 ∈ initState patSet := mem_initState_iff.mpr ⟨pat, Finset.mem_singleton_self _, rfl⟩
  have hmem_a : (exPatConst .a, pos1) ∈ reduceEntries g0.obligation fSym Position.root := by
    refine mem_reduceEntries_iff.mpr (Or.inr ⟨pat, by simp [g0], 1, by decide, rfl, by simp [pos1]⟩)
  have hmem_b : (exPatConst .b, pos2) ∈ reduceEntries g0.obligation fSym Position.root := by
    refine mem_reduceEntries_iff.mpr (Or.inr ⟨pat, by simp [g0], 2, by decide, rfl, by simp [pos2]⟩)
  have hne : (reduceEntries g0.obligation fSym (label (initState patSet))).Nonempty := by
    rw [hlbl0]
    exact ⟨(exPatConst .a, pos1), hmem_a⟩
  let gRed : MatchGoal ExampleLang :=
    ⟨⟨reduceEntries g0.obligation fSym (label (initState patSet)), hne⟩, g0.announcement⟩
  have hgRed_deriv : gRed ∈ deriv patSet label (initState patSet) fSym := by
    refine mem_deriv_iff.mpr (Or.inr (Or.inl (mem_reducedGoals_iff.mpr ?_)))
    refine ⟨g0, hg0, ⟨pat, ?_, rfl⟩, hne, rfl⟩
    rw [hlbl0]
    simp [g0]
  let K := depClass (deriv patSet label (initState patSet) fSym) gRed
  have hK : K ∈ depClasses (deriv patSet label (initState patSet) fSym) :=
    mem_depClasses_iff.mpr ⟨gRed, hgRed_deriv, rfl⟩
  have hKne : K.Nonempty := depClasses_nonempty_of_mem hK
  have hgRed_K : gRed ∈ K := mem_depClass_self hgRed_deriv
  have hgcp : gcpGoals K hKne = Position.root := by
    apply Position.eq_root_of_root_le
    have hle := announcement_le_gcpGoals hKne hgRed_K
    simpa [gRed, g0] using hle
  let n1 : GoalSet ExampleLang × Position :=
    (liftState K hKne, Position.root.append (gcpGoals K hKne))
  have hn1 : EvalTreeNode patSet label t n1 :=
    EvalTreeNode.step EvalTreeNode.root
      (evalStep_iff.mpr ⟨fSym, hhead0, gcpGoals K hKne,
        mem_stepDelta_iff.mpr ⟨K, hK, rfl, rfl⟩, rfl⟩)
  refine ⟨n1, hn1, fun hlit ↦ ?_⟩
  have hg1 : liftGoal (gcpGoals K hKne) gRed ∈ n1.1 :=
    mem_liftState_iff.mpr ⟨gRed, hgRed_K, rfl⟩
  have hpos2_mem : pos2 ∈ (liftGoal (gcpGoals K hKne) gRed).obligation.pos := by
    rw [liftGoal_obligation, hgcp, mem_liftObligation_pos_iff_of_le (fun r _ ↦ Position.le_root r),
      Position.root_append]
    exact MatchObligation.mem_pos_iff.mpr ⟨exPatConst .b, by
      dsimp only [gRed]
      rw [hlbl0]
      exact hmem_b⟩
  have hnot_le : ¬ pos1 ≤ pos2 := by
    intro hle
    exact Position.append_singleton_not_comparable (p := Position.root) (i := 1) (j := 2)
      (by decide) (Position.comparable_iff.mpr (Or.inl (by simpa [pos1, pos2] using hle)))
  have hpat_eq : (liftGoal (gcpGoals K hKne) gRed).announcement.pattern = pat := by
    simp [gRed, g0]
  have hpos1_dom : pos1 ∈ (liftGoal (gcpGoals K hKne) gRed).announcement.pattern.domain := by
    rw [hpat_eq]
    exact mem_termDomain_of_subterm?_eq_some (u := exOpenConst .a) rfl
  have hpos1_sub :
      (liftGoal (gcpGoals K hKne) gRed).announcement.pattern.subterm? pos1 =
        some (exOpenConst .a) := by
    rw [hpat_eq]
    rfl
  have hcontra := hlit (liftGoal (gcpGoals K hKne) gRed) hg1 pos1 hpos1_dom (exOpenConst .a)
    hpos1_sub (by intro h; cases h) ⟨pos2, hpos2_mem, hnot_le⟩
  have hn1p : n1.2 = Position.root := by
    dsimp only [n1]
    rw [hgcp, Position.root_append]
  rw [hn1p, Position.root_append] at hcontra
  have hval : (⟨0, ConstSym.c⟩ : FunSym ExampleLang) = ⟨0, ConstSym.a⟩ :=
    Option.some.inj hcontra
  cases hval

/-- Counterexample 2 for `README.md` (`## Formalization Notes`): on `𝓛 = {f(a, g(ω)), a}` and
`t = f(a, g(a))`, even after replacing `∃ r'` with `∀ r'`, omitting the announcement-position
prefix `q.` fails on the fresh non-root goal `a@1 → a@1` in the depth-1 node `(s₁, ε)`. -/
theorem literal_historyRespects_counterexample_prefix
    {label : GoalSet ExampleLang → Position} (hvalid : IsValidLabeling label) :
    let pat1 : Pattern ExampleLang := exPatF (exOpenConst .a) (exOpenG omega)
    let pat2 : Pattern ExampleLang := exPatConst .a
    let patSet : Finset (Pattern ExampleLang) := {pat1, pat2}
    let t : ClosedTerm ExampleLang := exClosedF (exClosedConst .a) (exClosedG (exClosedConst .a))
    ∃ n : GoalSet ExampleLang × Position,
      EvalTreeNode patSet label t n ∧ ¬ LiteralHistoryRespectsForall t n := by
  intro pat1 pat2 patSet t
  have hL : patSet.Nonempty := ⟨pat1, by simp [patSet]⟩
  have hlbl0 : label (initState patSet) = Position.root := hvalid.label_initState hL
  let fSym : FunSym ExampleLang := ⟨2, PUnit.unit⟩
  have hhead0 : ClosedTerm.headAt? t (Position.root.append (label (initState patSet))) =
      some fSym := by
    rw [hlbl0, Position.root_append]
    rfl
  let g0 : MatchGoal ExampleLang := MatchGoal.fresh pat1 Position.root
  have hg0 : g0 ∈ initState patSet :=
    mem_initState_iff.mpr ⟨pat1, by simp [patSet], rfl⟩
  have hmem_a : (exPatConst .a, pos1) ∈ reduceEntries g0.obligation fSym Position.root := by
    refine mem_reduceEntries_iff.mpr
      (Or.inr ⟨pat1, by simp [g0], 1, by decide, rfl, by simp [pos1]⟩)
  have hne : (reduceEntries g0.obligation fSym (label (initState patSet))).Nonempty := by
    rw [hlbl0]
    exact ⟨(exPatConst .a, pos1), hmem_a⟩
  let gRed : MatchGoal ExampleLang :=
    ⟨⟨reduceEntries g0.obligation fSym (label (initState patSet)), hne⟩, g0.announcement⟩
  have hgRed_deriv : gRed ∈ deriv patSet label (initState patSet) fSym := by
    refine mem_deriv_iff.mpr (Or.inr (Or.inl (mem_reducedGoals_iff.mpr ?_)))
    refine ⟨g0, hg0, ⟨pat1, ?_, rfl⟩, hne, rfl⟩
    rw [hlbl0]
    simp [g0]
  let gFresh : MatchGoal ExampleLang := MatchGoal.fresh pat2 pos1
  have hgFresh_deriv : gFresh ∈ deriv patSet label (initState patSet) fSym := by
    refine mem_deriv_iff.mpr (Or.inr (Or.inr (mem_freshGoals_iff.mpr ?_)))
    refine ⟨pat2, by simp [patSet], 1, by decide, ?_⟩
    rw [hlbl0, Position.root_append]
    rfl
  let K := depClass (deriv patSet label (initState patSet) fSym) gRed
  have hK : K ∈ depClasses (deriv patSet label (initState patSet) fSym) :=
    mem_depClasses_iff.mpr ⟨gRed, hgRed_deriv, rfl⟩
  have hKne : K.Nonempty := depClasses_nonempty_of_mem hK
  have hgRed_K : gRed ∈ K := mem_depClass_self hgRed_deriv
  have hdep : DepRel (deriv patSet label (initState patSet) fSym) gRed gFresh := by
    refine depRel_of_directDep (directDep_iff.mpr ⟨hgRed_deriv, hgFresh_deriv, ?_⟩)
    refine ⟨pos1, Finset.mem_inter.mpr ⟨?_, by simp [gFresh]⟩⟩
    exact MatchObligation.mem_pos_iff.mpr ⟨exPatConst .a, by
      dsimp only [gRed]
      rw [hlbl0]
      exact hmem_a⟩
  have hgFresh_K : gFresh ∈ K := mem_depClass_iff.mpr ⟨hgFresh_deriv, hdep⟩
  have hgcp : gcpGoals K hKne = Position.root := by
    apply Position.eq_root_of_root_le
    have hle := announcement_le_gcpGoals hKne hgRed_K
    simpa [gRed, g0] using hle
  let n1 : GoalSet ExampleLang × Position :=
    (liftState K hKne, Position.root.append (gcpGoals K hKne))
  have hn1 : EvalTreeNode patSet label t n1 :=
    EvalTreeNode.step EvalTreeNode.root
      (evalStep_iff.mpr ⟨fSym, hhead0, gcpGoals K hKne,
        mem_stepDelta_iff.mpr ⟨K, hK, rfl, rfl⟩, rfl⟩)
  refine ⟨n1, hn1, fun hlit ↦ ?_⟩
  have hg1 : liftGoal (gcpGoals K hKne) gFresh ∈ n1.1 :=
    mem_liftState_iff.mpr ⟨gFresh, hgFresh_K, rfl⟩
  have hnot_all : ∀ r' ∈ (liftGoal (gcpGoals K hKne) gFresh).obligation.pos,
      ¬ Position.root ≤ r' := by
    intro r' hr' hle
    rw [liftGoal_obligation, hgcp, mem_liftObligation_pos_iff_of_le (fun r _ ↦ Position.le_root r),
      Position.root_append] at hr'
    simp only [gFresh, MatchGoal.obligation_fresh, MatchObligation.pos_singleton,
      Finset.mem_singleton] at hr'
    subst hr'
    exact Position.not_le_append_singleton Position.root 1 (by simpa [pos1] using hle)
  have hpat2_eq : (liftGoal (gcpGoals K hKne) gFresh).announcement.pattern = pat2 := by
    simp [gFresh]
  have hcontra := hlit (liftGoal (gcpGoals K hKne) gFresh) hg1 Position.root
    (by rw [hpat2_eq]; exact Pattern.root_mem_domain pat2) pat2.term
    (by rw [hpat2_eq]; exact Pattern.subterm?_root pat2) pat2.ne_omega hnot_all
  have hn1p : n1.2 = Position.root := by
    dsimp only [n1]
    rw [hgcp, Position.root_append]
  rw [hn1p, Position.root_append] at hcontra
  have hval : (⟨2, PUnit.unit⟩ : FunSym ExampleLang) = ⟨0, ConstSym.a⟩ :=
    Option.some.inj hcontra
  cases hval

/-- A finite constants-only signature (`𝔽₀ = {a}`, `𝔽_{>0} = ∅`, so `maxArity = 0`). -/
@[expose]
def ConstOnlyLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => PUnit
    | _ + 1 => PEmpty
  Relations _ := PEmpty

instance ConstOnlyLang.instDecidableEqFunctions :
    ∀ n : ℕ, DecidableEq (ConstOnlyLang.Functions n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | _ + 1 => inferInstanceAs (DecidableEq PEmpty)

instance ConstOnlyLang.instFintypeFunSym : Fintype (FunSym ConstOnlyLang) where
  elems := {⟨0, PUnit.unit⟩}
  complete := by
    rintro ⟨n, sym⟩
    match n, sym with
    | 0, PUnit.unit => exact Finset.mem_singleton_self _
    | _ + 1, e => exact e.elim

theorem maxArity_constOnlyLang : maxArity ConstOnlyLang = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [maxArity_le_iff]
  rintro ⟨n, sym⟩
  match n, sym with
  | 0, PUnit.unit => exact le_rfl
  | _ + 1, e => exact e.elim

/-- Counterexample 3 for `README.md` (`## Formalization Notes`): on a finite constants-only
signature (`maxArity = 0`), the set `ℛ` of Lemma `lem:positionbound` is empty, whereas the
initial state `s₀` has `ε ∈ pos_MO(s₀)`, showing that Lemma `lem:positionbound` requires either
`0 < maxArity L` or `pos_MO(s) ⊆ {ε} ∪ ℛ`. -/
theorem literal_positionBound_counterexample_constantsOnly
    {label : GoalSet ConstOnlyLang → Position} :
    let aPat : Pattern ConstOnlyLang :=
      ⟨FirstOrder.Language.Term.func (l := 0) PUnit.unit Fin.elim0, by intro h; cases h⟩
    let patSet : Finset (Pattern ConstOnlyLang) := {aPat}
    patSet.Nonempty ∧
    maxArity ConstOnlyLang = 0 ∧
    ReachableState patSet label (initState patSet) ∧
    Position.root ∈ posMO (initState patSet) ∧
    Position.root ∉ reachablePositions patSet (maxArity ConstOnlyLang) := by
  intro aPat patSet
  have hL : patSet.Nonempty := Finset.singleton_nonempty aPat
  refine ⟨hL, maxArity_constOnlyLang, ReachableState.init, ?_, ?_⟩
  · rw [posMO_initState hL]
    exact Finset.mem_singleton_self Position.root
  · intro hmem
    rcases mem_reachablePositions_iff.mp hmem with ⟨_, _, _, i, hi, _⟩
    rw [maxArity_constOnlyLang] at hi
    have hpos : 0 < i.val := i.pos
    omega

end SourceNoteCounterexamples

end Papers.arxiv_2106_15311

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Peñaloza, "An Upper Bound for
   Provenance in ELHr", arXiv:2108.12774, https://arxiv.org/abs/2108.12774. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12774.WTA
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases

/-!
# Acyclic Recursive Automata and the Equation (1) Ordering Automaton

This module formalizes Section 3.2 (Definitions 1–3, lines 823–902), the layered ARA
representation of iterative WTA behaviours (Section 4, lines 1071–1083), and the $(k + 1)$-state
ordering automaton of Equation (1) (`main.tex:1148-1154`) from `arXiv:2108.12774`.

## Main definitions

* `ARA` (Definition 1): acyclic recursive automaton over an alphabet `α` and a finite poset
  `(I, ≤)` of NFA components (`Mathlib.Computability.NFA`), with `ARA.size`.
* `ARAStepSym`, `ARARun`, `ARA.ValidRun` (Definition 2): runs and inductively defined valid runs
  on a component `A_i`.
* `ARA.SuccessfulRun`, `ARA.componentLanguage`, `ARA.language` (Definition 3): successful runs
  and accepted languages of components and of the ARA (via maximal indices).
* `ARA.StepPath`: compositional path characterization of `ARA.componentLanguage`.
* `LayerIdx`, `WTA.toARA`: polynomial-size layered ARA representing `A.wtIter N q₀`.
* `orderNFA`: $(k + 1)$-state NFA recognizing the regular language of Equation (1)
  (`main.tex:1148-1151`).

## Main results

* `ARA.mem_componentLanguage_iff`: exact equivalence between successful ARA runs and
  compositional `StepPath` derivations.
* `WTA.toARA_language`: `(A.toARA N q₀).language = A.wtIter N q₀`.
* `WTA.toARA_size_le`: explicit polynomial state-count upper bound on the layered ARA.
* `mem_orderNFA_accepts_iff`: for duplicate-free `σ`, `w ∈ (orderNFA σ).accepts ↔ firstOcc w = σ`.
-/

public section

namespace Papers.arxiv_2108_12774

/-! ### Definition 1: Acyclic Recursive Automata -/

/-- The input alphabet `Σ_i = Σ ∪ {m_j | j < i}` of component `i` in an ARA
(`main.tex:834-835`), automatically disjoint from `α`. -/
abbrev ARASym (α : Type*) {I : Type*} [PartialOrder I] (i : I) :=
  Sum α { j : I // j < i }

/-- An **acyclic recursive automaton** (ARA, Definition 1, `main.tex:829-837`) over an alphabet
`α` indexed by a finite poset `(I, ≤)`. State sets `Q i` are canonically disjoint inside
`Sigma Q`, and each component `i` is an `NFA (ARASym α i) (Q i)`. -/
structure ARA (α : Type*) (I : Type*) [PartialOrder I] [Fintype I] where
  /-- State space `Q_i` of the `i`-th component NFA. -/
  Q : I → Type*
  /-- Each component has finitely many states. -/
  fintypeQ : ∀ i : I, Fintype (Q i)
  /-- Component NFA `A_i = (Q_i, Σ_i, Δ_i, I_i, F_i)`. -/
  aut : ∀ i : I, NFA (ARASym α i) (Q i)

/-- The **size** of an ARA is the total number of states across all component NFAs
(`main.tex:895`). -/
@[expose] def ARA.size {α I : Type*} [PartialOrder I] [Fintype I] (A : ARA α I) : ℕ :=
  ∑ i : I, @Fintype.card (A.Q i) (A.fintypeQ i)

/-! ### Definitions 2 & 3: Runs, Valid Runs, Successful Runs, and Languages -/

/-- Symbols appearing in a run of an ARA (`main.tex:854`): alphabet letters `a ∈ Σ`, call
triggers `m_j`, and return signals `\overline{m}_j`. -/
inductive ARAStepSym (α I : Type*) where
  | char (a : α) : ARAStepSym α I
  | call (j : I) : ARAStepSym α I
  | ret (j : I) : ARAStepSym α I
  deriving DecidableEq

/-- A finite run `ρ = q_0, s_1, q_1, ..., s_k, q_k` of an ARA `A` (`main.tex:853-855`). -/
structure ARARun {α I : Type*} [PartialOrder I] [Fintype I] (A : ARA α I) where
  /-- Initial state `q_0 ∈ ⋃_{j ∈ I} Q_j`. -/
  start : Sigma A.Q
  /-- Sequence of transition steps `(s_1, q_1), ..., (s_k, q_k)`. -/
  steps : List (ARAStepSym α I × Sigma A.Q)

/-- The final state `q_k` of a run `ρ`. -/
@[expose] def ARARun.last {α I : Type*} [PartialOrder I] [Fintype I] {A : ARA α I}
    (ρ : ARARun A) : Sigma A.Q :=
  (ρ.steps.getLast?).elim ρ.start Prod.snd

/-- The word over `α` accepted/read by a run `ρ`: the concatenation of all symbols of `α`
appearing in `ρ` (`main.tex:885-886`). -/
@[expose] def ARARun.word {α I : Type*} [PartialOrder I] [Fintype I] {A : ARA α I}
    (ρ : ARARun A) : List α :=
  ρ.steps.filterMap fun p =>
    match p.1 with
    | .char a => some a
    | .call _ => none
    | .ret _ => none

/-- Pure `α`-step validity on component `i`: all steps read symbols in `α` and follow `Δ_i`
(`main.tex:860`). -/
inductive ARA.PureValid {α I : Type*} [PartialOrder I] [Fintype I] (A : ARA α I) (i : I) :
    A.Q i → A.Q i → List (ARAStepSym α I × Sigma A.Q) → Prop where
  | nil (q : A.Q i) : ARA.PureValid A i q q []
  | cons {q q' q₂ : A.Q i} {a : α} {rest : List (ARAStepSym α I × Sigma A.Q)}
      (hstep : q' ∈ (A.aut i).step q (Sum.inl a))
      (hrest : ARA.PureValid A i q' q₂ rest) :
      ARA.PureValid A i q q₂ ((.char a, ⟨i, q'⟩) :: rest)

/-- Inductive definition of a **valid run** on component `A_i` (Definition 2,
`main.tex:857-868`). -/
inductive ARA.ValidRun {α I : Type*} [PartialOrder I] [Fintype I] (A : ARA α I) :
    I → ARARun A → Prop where
  | pure {i : I} {q₀ q_end : A.Q i} {steps : List (ARAStepSym α I × Sigma A.Q)}
      (hp : A.PureValid i q₀ q_end steps) :
      ARA.ValidRun A i ⟨⟨i, q₀⟩, steps⟩
  | call {i ℓ : I} (hlt : ℓ < i) {q₀ q_pre q_post : A.Q i}
      {steps_pre steps_suf : List (ARAStepSym α I × Sigma A.Q)}
      {ρ_sub : ARARun A}
      (hpre : A.PureValid i q₀ q_pre steps_pre)
      (hsub : ARA.ValidRun A ℓ ρ_sub)
      (htrans : q_post ∈ (A.aut i).step q_pre (Sum.inr ⟨ℓ, hlt⟩))
      (hsuf : ARA.ValidRun A i ⟨⟨i, q_post⟩, steps_suf⟩) :
      ARA.ValidRun A i
        ⟨⟨i, q₀⟩,
          steps_pre ++ ((.call ℓ, ρ_sub.start) :: ρ_sub.steps) ++
            ((.ret ℓ, ⟨i, q_post⟩) :: steps_suf)⟩

/-- Helper encoding a valid run fragment on `A_i` from `q₀` to `q_end` in which every top-level
nested call to `A_ℓ` is a successful run in `A_ℓ` (Definition 3, `main.tex:880-882`). -/
inductive ARA.SuccRunBody {α I : Type*} [PartialOrder I] [Fintype I] (A : ARA α I) :
    (i : I) → A.Q i → A.Q i → List (ARAStepSym α I × Sigma A.Q) → Prop where
  | pure {i : I} {q₀ q_end : A.Q i} {steps : List (ARAStepSym α I × Sigma A.Q)}
      (hp : A.PureValid i q₀ q_end steps) :
      ARA.SuccRunBody A i q₀ q_end steps
  | call {i ℓ : I} (hlt : ℓ < i) {q₀ q_pre q_post q_end : A.Q i}
      {q_sub₀ q_sub_end : A.Q ℓ}
      {steps_pre steps_sub steps_suf : List (ARAStepSym α I × Sigma A.Q)}
      (hpre : A.PureValid i q₀ q_pre steps_pre)
      (hsub_start : q_sub₀ ∈ (A.aut ℓ).start)
      (hsub_acc : q_sub_end ∈ (A.aut ℓ).accept)
      (hsub : ARA.SuccRunBody A ℓ q_sub₀ q_sub_end steps_sub)
      (htrans : q_post ∈ (A.aut i).step q_pre (Sum.inr ⟨ℓ, hlt⟩))
      (hsuf : ARA.SuccRunBody A i q_post q_end steps_suf) :
      ARA.SuccRunBody A i q₀ q_end
        (steps_pre ++ ((.call ℓ, ⟨ℓ, q_sub₀⟩) :: steps_sub) ++
          ((.ret ℓ, ⟨i, q_post⟩) :: steps_suf))

/-- A run `ρ` is **successful** in component `A_i` (Definition 3, `main.tex:880-882`) iff it starts
in `I_i`, ends in `F_i`, and every top-level call to `A_ℓ` executes a successful run in `A_ℓ`. -/
def ARA.SuccessfulRun {α I : Type*} [PartialOrder I] [Fintype I] (A : ARA α I) (i : I)
    (ρ : ARARun A) : Prop :=
  ∃ (q₀ q_end : A.Q i), ρ.start = ⟨i, q₀⟩ ∧ q₀ ∈ (A.aut i).start ∧ q_end ∈ (A.aut i).accept ∧
    A.SuccRunBody i q₀ q_end ρ.steps

/-- Every successful run in `A_i` is a valid run in `A_i`. -/
theorem ARA.SuccRunBody.valid {α I : Type*} [PartialOrder I] [Fintype I] {A : ARA α I}
    {i : I} {q₀ q_end : A.Q i} {steps : List (ARAStepSym α I × Sigma A.Q)}
    (h : A.SuccRunBody i q₀ q_end steps) :
    A.ValidRun i ⟨⟨i, q₀⟩, steps⟩ := by
  induction h with
  | pure hp => exact .pure hp
  | call hlt hpre _ _ _ htrans _ ih_sub ih_suf =>
    exact .call hlt hpre ih_sub htrans ih_suf

theorem ARA.SuccessfulRun.valid {α I : Type*} [PartialOrder I] [Fintype I] {A : ARA α I}
    {i : I} {ρ : ARARun A} (h : A.SuccessfulRun i ρ) : A.ValidRun i ρ := by
  rcases h with ⟨q₀, q_end, hst, _, _, hbody⟩
  rcases ρ with ⟨start, steps⟩
  simp only at hst
  subst hst
  exact hbody.valid

/-- The language `L(A_i)` accepted by component `A_i` (`main.tex:887-888`). -/
def ARA.componentLanguage {α I : Type*} [PartialOrder I] [Fintype I] (A : ARA α I) (i : I) :
    Language α :=
  { w | ∃ ρ : ARARun A, A.SuccessfulRun i ρ ∧ ρ.word = w }

/-- The language `L(A)` accepted by an ARA `A`: all words accepted by a successful run in some
maximal component `A_j` (`main.tex:884-887`). -/
def ARA.language {α I : Type*} [PartialOrder I] [Fintype I] (A : ARA α I) : Language α :=
  { w | ∃ i : I, IsMax i ∧ w ∈ A.componentLanguage i }

theorem ARA.mem_language_iff {α I : Type*} [PartialOrder I] [Fintype I] (A : ARA α I)
    {w : List α} : w ∈ A.language ↔ ∃ i : I, IsMax i ∧ w ∈ A.componentLanguage i := Iff.rfl

/-! ### Compositional Characterization of ARA Component Languages -/

/-- Compositional path relation inside component `A_i` expanding each call transition `m_ℓ` into
a word accepted by `A_ℓ`. -/
inductive ARA.StepPath {α I : Type*} [PartialOrder I] [Fintype I] (A : ARA α I) (i : I) :
    A.Q i → A.Q i → List α → Prop where
  | nil (q : A.Q i) : ARA.StepPath A i q q []
  | char {q q' q₂ : A.Q i} {a : α} {w : List α}
      (hstep : q' ∈ (A.aut i).step q (Sum.inl a))
      (hrest : ARA.StepPath A i q' q₂ w) :
      ARA.StepPath A i q q₂ (a :: w)
  | call {ℓ : I} (hlt : ℓ < i) {q q' q₂ : A.Q i} {u w : List α}
      (hstep : q' ∈ (A.aut i).step q (Sum.inr ⟨ℓ, hlt⟩))
      (hu : u ∈ A.componentLanguage ℓ)
      (hrest : ARA.StepPath A i q' q₂ w) :
      ARA.StepPath A i q q₂ (u ++ w)

private theorem ARA.StepPath.trans {α I : Type*} [PartialOrder I] [Fintype I] {A : ARA α I}
    {i : I} {q₁ q₂ q₃ : A.Q i} {w₁ w₂ : List α}
    (h₁ : A.StepPath i q₁ q₂ w₁) (h₂ : A.StepPath i q₂ q₃ w₂) :
    A.StepPath i q₁ q₃ (w₁ ++ w₂) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | char hs _ ih => exact .char hs (ih h₂)
  | call hlt hs hu _ ih =>
    rw [List.append_assoc]
    exact .call hlt hs hu (ih h₂)

private theorem ARA.PureValid.toStepPath {α I : Type*} [PartialOrder I] [Fintype I] {A : ARA α I}
    {i : I} {q₀ q_end : A.Q i} {steps : List (ARAStepSym α I × Sigma A.Q)}
    (hp : A.PureValid i q₀ q_end steps) :
    A.StepPath i q₀ q_end (ARARun.word ⟨⟨i, q₀⟩, steps⟩) := by
  induction hp with
  | nil q => exact .nil q
  | cons hs _ ih => exact .char hs ih

private theorem ARA.SuccRunBody.toStepPath {α I : Type*} [PartialOrder I] [Fintype I]
    {A : ARA α I} {i : I} {q₀ q_end : A.Q i} {steps : List (ARAStepSym α I × Sigma A.Q)}
    (hb : A.SuccRunBody i q₀ q_end steps) :
    A.StepPath i q₀ q_end (ARARun.word ⟨⟨i, q₀⟩, steps⟩) := by
  induction hb with
  | pure hp => exact hp.toStepPath
  | call hlt hpre hsub_st hsub_ac hsub htrans _ _ ih_suf =>
    have hpre_p := hpre.toStepPath
    have hsub_mem : ARARun.word ⟨⟨_, _⟩, _⟩ ∈ A.componentLanguage _ :=
      ⟨⟨⟨_, _⟩, _⟩, ⟨_, _, rfl, hsub_st, hsub_ac, hsub⟩, rfl⟩
    have hcomb := hpre_p.trans (.call hlt htrans hsub_mem ih_suf)
    simpa [ARARun.word, List.filterMap_append] using hcomb

private theorem ARA.StepPath.toSuccRunBody {α I : Type*} [PartialOrder I] [Fintype I]
    {A : ARA α I} {i : I} {q₀ q_end : A.Q i} {w : List α}
    (hp : A.StepPath i q₀ q_end w) :
    ∃ steps : List (ARAStepSym α I × Sigma A.Q),
      A.SuccRunBody i q₀ q_end steps ∧ ARARun.word ⟨⟨i, q₀⟩, steps⟩ = w := by
  induction hp with
  | nil q => exact ⟨[], .pure (.nil q), rfl⟩
  | char hs _ ih =>
    rcases ih with ⟨steps, hbody, hword⟩
    cases hbody with
    | pure hp' =>
      refine ⟨(.char _, ⟨i, _⟩) :: _, .pure (.cons hs hp'), ?_⟩
      simpa [ARARun.word] using hword
    | call hlt hpre hst hac hsub htr hsuf =>
      refine ⟨((.char _, ⟨i, _⟩) :: _) ++ ((.call _, ⟨_, _⟩) :: _) ++ ((.ret _, ⟨i, _⟩) :: _),
        .call hlt (.cons hs hpre) hst hac hsub htr hsuf, ?_⟩
      simpa [ARARun.word, List.filterMap_append] using hword
  | call hlt hs hu _ ih =>
    rcases hu with ⟨ρ_sub, ⟨qs₀, qs_end, hst_eq, hqs₀, hqs_end, hbody_sub⟩, hword_sub⟩
    rcases ih with ⟨steps_suf, hbody_suf, hword_suf⟩
    refine ⟨[] ++ ((.call _, ⟨_, qs₀⟩) :: ρ_sub.steps) ++ ((.ret _, ⟨i, _⟩) :: steps_suf),
      .call hlt (.nil _) hqs₀ hqs_end hbody_sub hs hbody_suf, ?_⟩
    simp only [ARARun.word, List.nil_append, List.filterMap_append, List.filterMap_cons]
    rw [← hword_sub, ← hword_suf]
    rfl

/-- Compositional characterization of component languages in an ARA: a word `w` lies in `L(A_i)`
iff there is a `StepPath` in `A_i` from an initial state to an accepting state reading `w`. -/
theorem ARA.mem_componentLanguage_iff {α I : Type*} [PartialOrder I] [Fintype I] (A : ARA α I)
    (i : I) {w : List α} :
    w ∈ A.componentLanguage i ↔
      ∃ q₀ ∈ (A.aut i).start, ∃ q_end ∈ (A.aut i).accept, A.StepPath i q₀ q_end w := by
  constructor
  · rintro ⟨ρ, ⟨q₀, q_end, hst, hq₀, hq_end, hbody⟩, rfl⟩
    refine ⟨q₀, hq₀, q_end, hq_end, ?_⟩
    simpa [ARARun.word] using hbody.toStepPath
  · rintro ⟨q₀, hq₀, q_end, hq_end, hpath⟩
    obtain ⟨steps, hbody, hword⟩ := hpath.toSuccRunBody
    exact ⟨⟨⟨i, q₀⟩, steps⟩, ⟨q₀, q_end, rfl, hq₀, hq_end, hbody⟩, hword⟩

/-! ### Layered ARA Representation of Iterative WTA Behaviours (`main.tex:1073-1082`) -/

/-- Index poset for the layered ARA `A_N^{q₀}` (`main.tex:1079`): layers `0 ≤ j < N` have one
component per state `q ∈ Q`, and a single unique maximal component `top` represents layer `N`
for the target state `q₀`. -/
inductive LayerIdx (Q : Type*) : ℕ → Type _ where
  | zero : LayerIdx Q 0
  | base (N : ℕ) (q : Q) : LayerIdx Q (N + 1)
  | mid (N : ℕ) (j : Fin N) (q : Q) : LayerIdx Q (N + 1)
  | top (N : ℕ) : LayerIdx Q (N + 1)
  deriving DecidableEq

/-- The numeric layer of a `LayerIdx Q N`. -/
@[expose] def LayerIdx.level {Q : Type*} : {N : ℕ} → LayerIdx Q N → ℕ
  | _, .zero => 0
  | _, .base _ _ => 0
  | _, .mid _ j _ => j.val + 1
  | _, .top N => N + 1

/-- The target WTA state associated with a `LayerIdx Q N`. -/
@[expose] def LayerIdx.query {Q : Type*} (q₀ : Q) : {N : ℕ} → LayerIdx Q N → Q
  | _, .zero => q₀
  | _, .base _ q => q
  | _, .mid _ _ q => q
  | _, .top _ => q₀

instance {Q : Type*} {N : ℕ} : PartialOrder (LayerIdx Q N) where
  le x y := x = y ∨ x.level < y.level
  lt x y := x.level < y.level
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    · rcases hbc with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (lt_trans h1 h2)
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · exact (lt_asymm h1 h2).elim
  lt_iff_le_not_ge a b := by
    constructor
    · intro h; refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h2)
      · exact lt_irrefl _ h
      · exact lt_asymm h h2
    · rintro ⟨rfl | h1, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact h1

/-- Canonical maximal element of `LayerIdx Q N`. -/
@[expose] def LayerIdx.maxElem {Q : Type*} : (N : ℕ) → LayerIdx Q N
  | 0 => .zero
  | N + 1 => .top N

/-- Equivalence `LayerIdx Q N ≃ Option (Fin N × Q)` establishing finiteness and cardinality
`N * |Q| + 1`. -/
def layerIdxEquiv {Q : Type*} :
    (N : ℕ) → LayerIdx Q N ≃ Option (Fin N × Q)
  | 0 =>
    { toFun := fun _ => none
      invFun := fun _ => .zero
      left_inv := fun x => by cases x; rfl
      right_inv := fun o => by
        cases o with
        | none => rfl
        | some p => exact p.1.elim0 }
  | N + 1 =>
    { toFun := fun x => match x with
        | .top _ => none
        | .base _ q => some (⟨0, Nat.zero_lt_succ N⟩, q)
        | .mid _ j q => some (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, q)
      invFun := fun o => match o with
        | none => .top N
        | some (⟨0, _⟩, q) => .base N q
        | some (⟨j + 1, hj⟩, q) => .mid N ⟨j, Nat.lt_of_succ_lt_succ hj⟩ q
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun o => by
        rcases o with _ | ⟨⟨j, hj⟩, q⟩
        · rfl
        · cases j <;> rfl }

instance {Q : Type*} [Fintype Q] {N : ℕ} : Fintype (LayerIdx Q N) :=
  Fintype.ofEquiv (Option (Fin N × Q)) (layerIdxEquiv N).symm

/-- `LayerIdx.maxElem N` is the unique maximal element of `LayerIdx Q N`. -/
theorem LayerIdx.isMax_iff {Q : Type*} {N : ℕ} (x : LayerIdx Q N) :
    IsMax x ↔ x = LayerIdx.maxElem N := by
  cases N with
  | zero =>
    cases x
    simp only [LayerIdx.maxElem, iff_true]
    intro b _
    cases b
    exact le_rfl
  | succ N' =>
    constructor
    · intro hmax
      cases x with
      | top _ => rfl
      | base _ q =>
        have hle : LayerIdx.base N' q ≤ LayerIdx.top N' := Or.inr (Nat.zero_lt_succ N')
        rcases hmax hle with h | h
        · cases h
        · exact absurd h (not_lt_of_ge (Nat.zero_le _))
      | mid _ j q =>
        have hlt : j.val + 1 < N' + 1 := Nat.succ_lt_succ j.isLt
        have hle : LayerIdx.mid N' j q ≤ LayerIdx.top N' := Or.inr hlt
        rcases hmax hle with h | h
        · cases h
        · exact absurd h (not_lt_of_ge (le_of_lt hlt))
    · rintro rfl y hy
      rcases hy with rfl | hlt
      · exact Or.inl rfl
      · cases y with
        | top _ => exact (lt_irrefl _ hlt).elim
        | base _ _ => exact absurd hlt (not_lt_of_ge (Nat.zero_le _))
        | mid _ j _ => exact absurd hlt (not_lt_of_ge (le_of_lt (Nat.succ_lt_succ j.isLt)))

/-- Helper picking the previous-layer index in `LayerIdx Q (N + 1)` at numeric layer `m` (`m ≤ N`)
for state `q'`. -/
@[expose] def prevLayer {Q : Type*} {N : ℕ} (m : ℕ) (hm : m ≤ N) (q' : Q) :
    LayerIdx Q (N + 1) :=
  match m with
  | 0 => .base N q'
  | r + 1 => .mid N ⟨r, Nat.lt_of_succ_le hm⟩ q'

@[simp] theorem prevLayer_level {Q : Type*} {N : ℕ} (m : ℕ) (hm : m ≤ N) (q' : Q) :
    (prevLayer m hm q').level = m := by
  cases m <;> rfl

@[simp] theorem prevLayer_query {Q : Type*} {N : ℕ} (q₀ : Q) (m : ℕ) (hm : m ≤ N) (q' : Q) :
    (prevLayer m hm q').query q₀ = q' := by
  cases m <;> rfl

/-- Transition-chain state type for a step layer `(m + 1, q)` (`main.tex:1077-1079`). -/
abbrev StepState {Q α : Type*} {k : ℕ} (A : WTA Q (Language α) k) (q : Q) :=
  Sum (Fin 2) ({ cs : Fin k → Q // [] ∈ A.trans q cs } × Fin (k + 1))

/-- State space of component `x : LayerIdx Q N` in `WTA.toARA` (uniform universe `u`, zero
dependent casts). -/
@[expose] def LayerState.{u, v} {Q : Type u} {α : Type v} {k : ℕ} (A : WTA Q (Language α) k)
    (q₀ : Q) : {N : ℕ} → LayerIdx Q N → Type u
  | _, .zero => ULift.{u} (Fin 2)
  | _, .base _ _ => ULift.{u} (Fin 2)
  | _, .mid _ _ q => StepState A q
  | _, .top _ => StepState A q₀

/-- Base-layer 2-state NFA accepting all words of length `≤ 1` in `A.exit q`
(`main.tex:1073-1074`). -/
@[expose] def baseLayerNFA.{u, v, w} {Q : Type u} {α : Type v} {k : ℕ} {I : Type w}
    [PartialOrder I] (A : WTA Q (Language α) k) (q : Q) (x : I) :
    NFA (ARASym α x) (ULift.{u} (Fin 2)) where
  start := {ULift.up 0}
  accept := { s | s.down = 1 ∨ (s.down = 0 ∧ [] ∈ A.exit q) }
  step s sym :=
    match s.down, sym with
    | 0, Sum.inl a => { t | t.down = 1 ∧ [a] ∈ A.exit q }
    | _, _ => ∅

/-- Step-layer NFA calling `prev : Q → { y // y < x }` to compute
`wt_m(q) ∪ ⋃_{(q, cs) ∈ T} wt_m(cs 0) · ... · wt_m(cs (k-1))` (`main.tex:1074-1079`). -/
@[expose] def stepLayerNFA {Q α : Type*} {k : ℕ} {I : Type*} [PartialOrder I]
    (A : WTA Q (Language α) k) (q : Q) (x : I) (prev : Q → { y : I // y < x }) :
    NFA (ARASym α x) (StepState A q) where
  start := { s | s = Sum.inl 0 ∨ ∃ cs, s = Sum.inr (cs, ⟨0, Nat.zero_lt_succ k⟩) }
  accept := { s | s = Sum.inl 1 ∨ ∃ cs, s = Sum.inr (cs, ⟨k, Nat.lt_succ_self k⟩) }
  step s sym :=
    match s, sym with
    | Sum.inl 0, Sum.inr y => { t | t = Sum.inl 1 ∧ y = prev q }
    | Sum.inr (cs, idx), Sum.inr y =>
        { t | ∃ hlt : idx.val < k,
            y = prev (cs.val ⟨idx.val, hlt⟩) ∧
            t = Sum.inr (cs, ⟨idx.val + 1, Nat.succ_lt_succ hlt⟩) }
    | _, _ => ∅

/-- Component NFA for `x : LayerIdx Q N` in `WTA.toARA`. -/
@[expose] def layerNFA {Q α : Type*} {k : ℕ} (A : WTA Q (Language α) k) (q₀ : Q) :
    {N : ℕ} → (x : LayerIdx Q N) → NFA (ARASym α x) (LayerState A q₀ x)
  | _, .zero => baseLayerNFA A q₀ (LayerIdx.zero : LayerIdx Q 0)
  | _, .base N q => baseLayerNFA A q (LayerIdx.base N q)
  | _, .mid N j q =>
      stepLayerNFA A q (LayerIdx.mid N j q) fun q' =>
        ⟨prevLayer j.val (le_of_lt j.isLt) q', by
          change (prevLayer j.val (le_of_lt j.isLt) q').level < j.val + 1
          rw [prevLayer_level]; exact Nat.lt_succ_self _⟩
  | _, .top N =>
      stepLayerNFA A q₀ (LayerIdx.top N) fun q' =>
        ⟨prevLayer N le_rfl q', by
          change (prevLayer N le_rfl q').level < N + 1
          rw [prevLayer_level]; exact Nat.lt_succ_self _⟩

/-- Build the layered ARA `A_N^{q₀}` (`main.tex:1073-1082`) for a finite-state $k$-ary WTA `A`. -/
@[expose] noncomputable def WTA.toARA {Q α : Type*} [Fintype Q] {k : ℕ}
    (A : WTA Q (Language α) k) (N : ℕ) (q₀ : Q) :
    ARA α (LayerIdx Q N) where
  Q := LayerState A q₀
  fintypeQ := fun x => by
    classical
    cases x <;> dsimp only [LayerState, StepState] <;> infer_instance
  aut := layerNFA A q₀

/-- Generic characterization of a `baseLayerNFA` component inside an ARA whose `x`-th component
has state type equivalent to `Fin 2` and automaton `baseLayerNFA A q x`. -/
private theorem stepPath_baseLayer {Q α I : Type*} [PartialOrder I] [Fintype I] {k : ℕ}
    {A : WTA Q (Language α) k} {B : ARA α I} {x : I} {q : Q}
    (hexit : ∀ w, w ∈ A.exit q → w.length ≤ 1)
    (eQ : B.Q x ≃ Fin 2)
    (hstart : ∀ s, s ∈ (B.aut x).start ↔ eQ s = 0)
    (hacc : ∀ s, s ∈ (B.aut x).accept ↔ eQ s = 1 ∨ (eQ s = 0 ∧ [] ∈ A.exit q))
    (hchar : ∀ s a t, t ∈ (B.aut x).step s (Sum.inl a) ↔
      eQ s = 0 ∧ eQ t = 1 ∧ [a] ∈ A.exit q)
    (hcall : ∀ s y t, t ∉ (B.aut x).step s (Sum.inr y))
    (w : List α) :
    w ∈ B.componentLanguage x ↔ w ∈ A.exit q := by
  rw [ARA.mem_componentLanguage_iff]
  constructor
  · rintro ⟨s, hs, t, ht, hpath⟩
    rw [hstart] at hs
    cases hpath with
    | nil _ =>
      rw [hacc, hs] at ht
      rcases ht with h01 | ⟨_, hnil⟩
      · exact absurd h01 (by decide)
      · exact hnil
    | char hstep hrest =>
      obtain ⟨_, ht1, ha⟩ := (hchar _ _ _).mp hstep
      cases hrest with
      | nil _ => exact ha
      | char hstep2 _ =>
        obtain ⟨h10, _, _⟩ := (hchar _ _ _).mp hstep2
        exact absurd (ht1.symm.trans h10) (by decide)
      | call _ hstep2 _ _ => exact (hcall _ _ _ hstep2).elim
    | call _ hstep _ _ => exact (hcall _ _ _ hstep).elim
  · intro hw
    have hlen := hexit w hw
    cases w with
    | nil =>
      refine ⟨eQ.symm 0, (hstart _).mpr (eQ.apply_symm_apply 0),
        eQ.symm 0, (hacc _).mpr (Or.inr ⟨eQ.apply_symm_apply 0, hw⟩), .nil _⟩
    | cons a rest =>
      cases rest with
      | nil =>
        refine ⟨eQ.symm 0, (hstart _).mpr (eQ.apply_symm_apply 0),
          eQ.symm 1, (hacc _).mpr (Or.inl (eQ.apply_symm_apply 1)),
          .char ((hchar _ _ _).mpr ⟨eQ.apply_symm_apply 0, eQ.apply_symm_apply 1, hw⟩) (.nil _)⟩
      | cons b rest' =>
        simp at hlen

/-- Generic characterization of a `stepLayerNFA` component inside an ARA whose `x`-th component
calls `prev : Q → { y // y < x }`. -/
private theorem stepPath_stepLayer {Q α I : Type*} [PartialOrder I] [Fintype I] {k : ℕ}
    {A : WTA Q (Language α) k} {B : ARA α I} {x : I} {q : Q} {m : ℕ}
    (htr_eps : ∀ q' cs w, w ∈ A.trans q' cs → w = [])
    (prev : Q → { y : I // y < x })
    (ih_prev : ∀ q' : Q, B.componentLanguage (prev q').val = A.wtIter m q')
    (eQ : B.Q x ≃ StepState A q)
    (hstart : ∀ s, s ∈ (B.aut x).start ↔
      eQ s = Sum.inl 0 ∨ ∃ cs, eQ s = Sum.inr (cs, ⟨0, Nat.zero_lt_succ k⟩))
    (hacc : ∀ s, s ∈ (B.aut x).accept ↔
      eQ s = Sum.inl 1 ∨ ∃ cs, eQ s = Sum.inr (cs, ⟨k, Nat.lt_succ_self k⟩))
    (hchar : ∀ s a t, t ∉ (B.aut x).step s (Sum.inl a))
    (hcall : ∀ s y t, t ∈ (B.aut x).step s (Sum.inr y) ↔
      (eQ s = Sum.inl 0 ∧ eQ t = Sum.inl 1 ∧ y = prev q) ∨
      ∃ (cs : { cs : Fin k → Q // [] ∈ A.trans q cs }) (idx : Fin (k + 1)) (hlt : idx.val < k),
        eQ s = Sum.inr (cs, idx) ∧
        y = prev (cs.val ⟨idx.val, hlt⟩) ∧
        eQ t = Sum.inr (cs, ⟨idx.val + 1, Nat.succ_lt_succ hlt⟩))
    (w : List α) :
    w ∈ B.componentLanguage x ↔ w ∈ A.wtIter (m + 1) q := by
  rw [ARA.mem_componentLanguage_iff, WTA.wtIter_succ, Language.mem_add, Language.mem_iSup]
  have hchain_to : ∀ (cs : { cs : Fin k → Q // [] ∈ A.trans q cs }) (j : ℕ) (hj : j ≤ k)
      (s t : B.Q x) (u : List α),
      eQ s = Sum.inr (cs, ⟨j, Nat.lt_succ_of_le hj⟩) →
      t ∈ (B.aut x).accept →
      B.StepPath x s t u →
      ∃ ws : Fin k → List α,
        (∀ i : Fin k, j ≤ i.val → ws i ∈ A.wtIter m (cs.val i)) ∧
        u = (((List.finRange k).drop j).map ws).flatten := by
    intro cs j hj
    induction hrem : k - j generalizing j with
    | zero =>
      have hjk : j = k := by omega
      subst hjk
      intro s t u hs ht hpath
      cases hpath with
      | nil _ => exact ⟨fun _ => [], fun i hi => by omega, by simp⟩
      | char hst _ => exact (hchar _ _ _ hst).elim
      | call _ hst _ _ =>
        rcases (hcall _ _ _).mp hst with ⟨h0, _, _⟩ | ⟨cs', idx, hlt, hs', _, _⟩
        · rw [hs] at h0; cases h0
        · rw [hs] at hs'
          injection hs' with hp
          have hval : j = idx.val := congrArg (fun p => p.2.val) hp
          omega
    | succ d ihd =>
      have hjlt : j < k := by omega
      intro s t u hs ht hpath
      cases hpath with
      | nil _ =>
        rw [hacc, hs] at ht
        rcases ht with h1 | ⟨cs', h2⟩
        · cases h1
        · injection h2 with hp
          have hval : j = k := congrArg (fun p => p.2.val) hp
          omega
      | char hst _ => exact (hchar _ _ _ hst).elim
      | @call ℓ hlt _ s' _ u₁ u₂ hst hu₁ hrest =>
        rcases (hcall _ _ _).mp hst with ⟨h0, _, _⟩ | ⟨cs', idx, hidx_lt, hs', hy, hs'eq⟩
        · rw [hs] at h0; cases h0
        · rw [hs] at hs'
          injection hs' with hp
          have hcs_eq : cs = cs' := congrArg Prod.fst hp
          have hidx_eq : (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (k + 1)) = idx := congrArg Prod.snd hp
          subst hcs_eq
          subst hidx_eq
          have hℓval : ℓ = (prev (cs.val ⟨j, hjlt⟩)).val := congrArg Subtype.val hy
          rw [hℓval, ih_prev] at hu₁
          obtain ⟨ws, hws, hu₂⟩ := ihd (j + 1) (Nat.succ_le_of_lt hjlt) (by omega) s' t u₂ hs'eq ht
            hrest
          refine ⟨fun i => if i.val = j then u₁ else ws i, fun i hi => ?_, ?_⟩
          · dsimp only
            split_ifs with hij
            · have hi_eq : i = ⟨j, hjlt⟩ := Fin.ext hij
              rw [hi_eq]; exact hu₁
            · exact hws i (by omega)
          · have hdrop : (List.finRange k).drop j =
                ⟨j, hjlt⟩ :: (List.finRange k).drop (j + 1) := by
              rw [List.drop_eq_getElem_cons (by simp [hjlt])]
              simp [List.getElem_finRange]
            rw [hdrop, List.map_cons, List.flatten_cons, hu₂]
            simp only [↓reduceIte]
            congr 1
            congr 1
            apply List.map_congr_left
            intro i hi
            have hlt_i : j < i.val := by
              rw [List.mem_iff_getElem] at hi
              rcases hi with ⟨idx', hidx', rfl⟩
              have hval : (((List.finRange k).drop (j + 1))[idx']'hidx').val = j + 1 + idx' := by
                simp [List.getElem_drop, List.getElem_finRange]
              omega
            simp [Nat.ne_of_gt hlt_i]
  have hchain_from : ∀ (cs : { cs : Fin k → Q // [] ∈ A.trans q cs })
      (ws : Fin k → List α) (hws : ∀ i : Fin k, ws i ∈ A.wtIter m (cs.val i))
      (j : ℕ) (hj : j ≤ k),
      B.StepPath x (eQ.symm (Sum.inr (cs, ⟨j, Nat.lt_succ_of_le hj⟩)))
        (eQ.symm (Sum.inr (cs, ⟨k, Nat.lt_succ_self k⟩)))
        (((List.finRange k).drop j).map ws).flatten := by
    intro cs ws hws j hj
    induction hrem : k - j generalizing j with
    | zero =>
      have hjk : j = k := by omega
      subst hjk
      have hnil : (((List.finRange j).drop j).map ws).flatten = [] := by
        rw [List.drop_eq_nil_of_le (by simp)]; rfl
      rw [hnil]
      exact ARA.StepPath.nil _
    | succ d ihd =>
      have hjlt : j < k := by omega
      have hdrop : (List.finRange k).drop j = ⟨j, hjlt⟩ :: (List.finRange k).drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hjlt])]
        simp [List.getElem_finRange]
      rw [hdrop, List.map_cons, List.flatten_cons]
      have hrest := ihd (j + 1) (Nat.succ_le_of_lt hjlt) (by omega)
      have hmem : ws ⟨j, hjlt⟩ ∈ B.componentLanguage (prev (cs.val ⟨j, hjlt⟩)).val := by
        rw [ih_prev]; exact hws ⟨j, hjlt⟩
      refine ARA.StepPath.call (prev (cs.val ⟨j, hjlt⟩)).property ?_ hmem hrest
      rw [hcall]
      right
      exact ⟨cs, ⟨j, Nat.lt_succ_of_le hj⟩, hjlt, eQ.apply_symm_apply _, rfl,
        eQ.apply_symm_apply _⟩
  constructor
  · rintro ⟨s, hs, t, ht, hpath⟩
    rcases (hstart s).mp hs with hs0 | ⟨cs, hscs⟩
    · left
      cases hpath with
      | nil _ =>
        rw [hacc, hs0] at ht
        rcases ht with h1 | ⟨_, h2⟩
        · exact absurd (Sum.inl.inj h1) (by decide)
        · cases h2
      | char hst _ => exact (hchar _ _ _ hst).elim
      | @call ℓ hlt _ s' _ u₁ u₂ hst hu₁ hrest =>
        rcases (hcall _ _ _).mp hst with ⟨_, hs'1, hy⟩ | ⟨_, _, _, hbad, _, _⟩
        · cases hrest with
          | nil _ =>
            have hℓval : ℓ = (prev q).val := congrArg Subtype.val hy
            rw [List.append_nil]
            rwa [hℓval, ih_prev] at hu₁
          | char hst2 _ => exact (hchar _ _ _ hst2).elim
          | call _ hst2 _ _ =>
            rcases (hcall _ _ _).mp hst2 with ⟨h10, _, _⟩ | ⟨_, _, _, hbad, _, _⟩
            · exact absurd (Sum.inl.inj (hs'1.symm.trans h10)) (by decide)
            · rw [hs'1] at hbad; cases hbad
        · rw [hs0] at hbad; cases hbad
    · right
      obtain ⟨ws, hws, hw⟩ := hchain_to cs 0 (Nat.zero_le k) s t w hscs ht hpath
      refine ⟨cs.val, ?_⟩
      rw [hw, List.drop_zero]
      have hmul := Language.append_mem_mul cs.property
        (mem_finProd_language.mpr ⟨ws, fun i => hws i (Nat.zero_le _), rfl⟩)
      simpa using hmul
  · rintro (hw | ⟨cs, hw⟩)
    · refine ⟨eQ.symm (Sum.inl 0), (hstart _).mpr (Or.inl (eQ.apply_symm_apply _)),
        eQ.symm (Sum.inl 1), (hacc _).mpr (Or.inl (eQ.apply_symm_apply _)), ?_⟩
      have hmem : w ∈ B.componentLanguage (prev q).val := by rw [ih_prev]; exact hw
      have hstep : eQ.symm (Sum.inl 1) ∈ (B.aut x).step (eQ.symm (Sum.inl 0)) (Sum.inr (prev q)) :=
        (hcall _ _ _).mpr (Or.inl ⟨eQ.apply_symm_apply _, eQ.apply_symm_apply _, rfl⟩)
      simpa using ARA.StepPath.call (prev q).property hstep hmem (.nil _)
    · rw [Language.mem_mul] at hw
      rcases hw with ⟨u, hu, v, hv, rfl⟩
      have hu0 : u = [] := htr_eps q cs u hu
      subst hu0
      rw [List.nil_append]
      rw [mem_finProd_language] at hv
      rcases hv with ⟨ws, hws, rfl⟩
      let cs' : { cs : Fin k → Q // [] ∈ A.trans q cs } := ⟨cs, hu⟩
      refine ⟨eQ.symm (Sum.inr (cs', ⟨0, Nat.zero_lt_succ k⟩)),
        (hstart _).mpr (Or.inr ⟨cs', eQ.apply_symm_apply _⟩),
        eQ.symm (Sum.inr (cs', ⟨k, Nat.lt_succ_self k⟩)),
        (hacc _).mpr (Or.inr ⟨cs', eQ.apply_symm_apply _⟩), ?_⟩
      simpa using hchain_from cs' ws hws 0 (Nat.zero_le k)

/-- Exact language correspondence for the layered ARA: every component `x` at layer `j` for state
`q` accepts `A.wtIter j q`. -/
theorem WTA.toARA_componentLanguage {Q α : Type*} [Fintype Q] {k : ℕ}
    (A : WTA Q (Language α) k)
    (htr_eps : ∀ q cs w, w ∈ A.trans q cs → w = [])
    (hexit_len : ∀ q w, w ∈ A.exit q → w.length ≤ 1)
    (N : ℕ) (q₀ : Q) (x : LayerIdx Q N) :
    (A.toARA N q₀).componentLanguage x = A.wtIter x.level (x.query q₀) := by
  suffices ∀ (lvl : ℕ) (x : LayerIdx Q N), x.level = lvl →
      (A.toARA N q₀).componentLanguage x = A.wtIter lvl (x.query q₀) by
    exact this x.level x rfl
  intro lvl
  induction lvl with
  | zero =>
    intro x hlev
    apply Language.ext
    intro w
    rw [WTA.wtIter_zero]
    cases x with
    | zero =>
      exact stepPath_baseLayer (B := A.toARA 0 q₀) (x := .zero) (hexit_len q₀) Equiv.ulift
        (fun s => by
          rcases s with ⟨s⟩
          exact ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩)
        (fun _ => Iff.rfl)
        (fun s a t => by
          rcases s with ⟨s⟩
          fin_cases s
          · exact ⟨fun ⟨ht, ha⟩ => ⟨rfl, ht, ha⟩, fun ⟨_, ht, ha⟩ => ⟨ht, ha⟩⟩
          · exact ⟨False.elim, fun ⟨h, _⟩ => Nat.one_ne_zero (congrArg Fin.val h)⟩)
        (fun s _ _ => by rcases s with ⟨s⟩; fin_cases s <;> exact id)
        w
    | base N' q =>
      exact stepPath_baseLayer (B := A.toARA (N' + 1) q₀) (x := .base N' q) (hexit_len q)
        Equiv.ulift
        (fun s => by
          rcases s with ⟨s⟩
          exact ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩)
        (fun _ => Iff.rfl)
        (fun s a t => by
          rcases s with ⟨s⟩
          fin_cases s
          · exact ⟨fun ⟨ht, ha⟩ => ⟨rfl, ht, ha⟩, fun ⟨_, ht, ha⟩ => ⟨ht, ha⟩⟩
          · exact ⟨False.elim, fun ⟨h, _⟩ => Nat.one_ne_zero (congrArg Fin.val h)⟩)
        (fun s _ _ => by rcases s with ⟨s⟩; fin_cases s <;> exact id)
        w
    | mid _ _ _ => simp [LayerIdx.level] at hlev
    | top _ => simp [LayerIdx.level] at hlev
  | succ m ih =>
    intro x hlev
    apply Language.ext
    intro w
    cases x with
    | zero => simp [LayerIdx.level] at hlev
    | base _ _ => simp [LayerIdx.level] at hlev
    | mid N' j q =>
      have hmj : j.val = m := by simp only [LayerIdx.level] at hlev; omega
      subst hmj
      let prev : Q → { y : LayerIdx Q (N' + 1) // y < .mid N' j q } := fun q' =>
        ⟨prevLayer j.val (le_of_lt j.isLt) q', by
          change (prevLayer j.val (le_of_lt j.isLt) q').level < j.val + 1
          rw [prevLayer_level]; exact Nat.lt_succ_self _⟩
      exact stepPath_stepLayer (B := A.toARA (N' + 1) q₀) (x := .mid N' j q) htr_eps prev
        (fun q' => by
          have := ih (prev q').val (prevLayer_level j.val (le_of_lt j.isLt) q')
          simpa [prev, prevLayer_query] using this)
        (Equiv.refl _) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
        (fun s a t => by
          cases s with
          | inl s' => fin_cases s' <;> exact id
          | inr _ => exact id)
        (fun s y t => by
          cases s with
          | inl s' =>
            fin_cases s'
            · constructor
              · rintro ⟨ht, hy⟩; exact Or.inl ⟨rfl, ht, hy⟩
              · rintro (⟨_, ht, hy⟩ | ⟨_, _, _, hbad, _⟩)
                · exact ⟨ht, hy⟩
                · cases hbad
            · constructor
              · exact False.elim
              · rintro (⟨hbad, _⟩ | ⟨_, _, _, hbad, _⟩)
                · exact absurd (Sum.inl.inj hbad) (by simp)
                · cases hbad
          | inr p =>
            rcases p with ⟨cs, idx⟩
            constructor
            · rintro ⟨hlt, hy, ht⟩; exact Or.inr ⟨cs, idx, hlt, rfl, hy, ht⟩
            · rintro (⟨hbad, _⟩ | ⟨cs', idx', hlt, hEq, hy, ht⟩)
              · cases hbad
              · injection hEq with hp
                have hcs : cs = cs' := congrArg Prod.fst hp
                have hidx : idx = idx' := congrArg Prod.snd hp
                subst hcs; subst hidx
                exact ⟨hlt, hy, ht⟩)
        w
    | top N' =>
      have hmN : N' = m := by simp only [LayerIdx.level] at hlev; omega
      subst hmN
      let prev : Q → { y : LayerIdx Q (N' + 1) // y < .top N' } := fun q' =>
        ⟨prevLayer N' le_rfl q', by
          change (prevLayer N' le_rfl q').level < N' + 1
          rw [prevLayer_level]; exact Nat.lt_succ_self _⟩
      exact stepPath_stepLayer (B := A.toARA (N' + 1) q₀) (x := .top N') htr_eps prev
        (fun q' => by
          have := ih (prev q').val (prevLayer_level N' le_rfl q')
          simpa [prev, prevLayer_query] using this)
        (Equiv.refl _) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
        (fun s a t => by
          cases s with
          | inl s' => fin_cases s' <;> exact id
          | inr _ => exact id)
        (fun s y t => by
          cases s with
          | inl s' =>
            fin_cases s'
            · constructor
              · rintro ⟨ht, hy⟩; exact Or.inl ⟨rfl, ht, hy⟩
              · rintro (⟨_, ht, hy⟩ | ⟨_, _, _, hbad, _⟩)
                · exact ⟨ht, hy⟩
                · cases hbad
            · constructor
              · exact False.elim
              · rintro (⟨hbad, _⟩ | ⟨_, _, _, hbad, _⟩)
                · exact absurd (Sum.inl.inj hbad) (by simp)
                · cases hbad
          | inr p =>
            rcases p with ⟨cs, idx⟩
            constructor
            · rintro ⟨hlt, hy, ht⟩; exact Or.inr ⟨cs, idx, hlt, rfl, hy, ht⟩
            · rintro (⟨hbad, _⟩ | ⟨cs', idx', hlt, hEq, hy, ht⟩)
              · cases hbad
              · injection hEq with hp
                have hcs : cs = cs' := congrArg Prod.fst hp
                have hidx : idx = idx' := congrArg Prod.snd hp
                subst hcs; subst hidx
                exact ⟨hlt, hy, ht⟩)
        w

/-- The language accepted by the layered ARA `A.toARA N q₀` equals `A.wtIter N q₀`
(`main.tex:1079-1082`). -/
theorem WTA.toARA_language {Q α : Type*} [Fintype Q] {k : ℕ}
    (A : WTA Q (Language α) k)
    (htr_eps : ∀ q cs w, w ∈ A.trans q cs → w = [])
    (hexit_len : ∀ q w, w ∈ A.exit q → w.length ≤ 1)
    (N : ℕ) (q₀ : Q) :
    (A.toARA N q₀).language = A.wtIter N q₀ := by
  apply Language.ext
  intro w
  rw [ARA.mem_language_iff]
  have hmax_lev : (LayerIdx.maxElem (Q := Q) N).level = N := by cases N <;> rfl
  have hmax_q : (LayerIdx.maxElem (Q := Q) N).query q₀ = q₀ := by cases N <;> rfl
  constructor
  · rintro ⟨x, hx, hw⟩
    rw [LayerIdx.isMax_iff] at hx
    subst hx
    rw [A.toARA_componentLanguage htr_eps hexit_len N q₀, hmax_lev, hmax_q] at hw
    exact hw
  · intro hw
    refine ⟨LayerIdx.maxElem N, (LayerIdx.isMax_iff _).mpr rfl, ?_⟩
    rw [A.toARA_componentLanguage htr_eps hexit_len N q₀, hmax_lev, hmax_q]
    exact hw

/-- Explicit polynomial size bound on `A.toARA N q₀` (`main.tex:1079-1081`):
`(A.toARA N q₀).size ≤ (N * |Q| + 1) * (2 + |Q|^k * (k + 1))`. -/
theorem WTA.toARA_size_le {Q α : Type*} [Fintype Q] {k : ℕ}
    (A : WTA Q (Language α) k) (N : ℕ) (q₀ : Q) :
    (A.toARA N q₀).size ≤ (N * Fintype.card Q + 1) * (2 + Fintype.card Q ^ k * (k + 1)) := by
  classical
  have hstep_card : ∀ (q : Q) (inst : Fintype (StepState A q)),
      @Fintype.card (StepState A q) inst ≤ 2 + Fintype.card Q ^ k * (k + 1) := by
    intro q inst
    have hsub : Fintype.card { cs : Fin k → Q // [] ∈ A.trans q cs } ≤ Fintype.card (Fin k → Q) :=
      Fintype.card_subtype_le _
    have hfun : Fintype.card (Fin k → Q) = Fintype.card Q ^ k := by
      simp [Fintype.card_fin]
    have hcard_eq : @Fintype.card (StepState A q) inst =
        2 + Fintype.card { cs : Fin k → Q // [] ∈ A.trans q cs } * (k + 1) := by
      let T := { cs : Fin k → Q // [] ∈ A.trans q cs }
      have h1 : @Fintype.card (StepState A q) inst =
          @Fintype.card (Fin 2 ⊕ (T × Fin (k + 1)))
            (@instFintypeSum _ _ inferInstance inferInstance) :=
        @Fintype.card_congr _ _ inst (@instFintypeSum _ _ inferInstance inferInstance)
          (Equiv.refl _)
      rw [h1, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hcard_eq]
    have := Nat.mul_le_mul_right (k + 1) (hsub.trans_eq hfun)
    omega
  have hcomp : ∀ x : LayerIdx Q N,
      @Fintype.card ((A.toARA N q₀).Q x) ((A.toARA N q₀).fintypeQ x) ≤
        2 + Fintype.card Q ^ k * (k + 1) := by
    intro x
    cases x with
    | zero =>
      have h0 : @Fintype.card ((A.toARA 0 q₀).Q .zero) ((A.toARA 0 q₀).fintypeQ .zero) = 2 := by
        rw [@Fintype.card_congr _ _ ((A.toARA 0 q₀).fintypeQ .zero) inferInstance
          (Equiv.ulift : (A.toARA 0 q₀).Q .zero ≃ Fin 2)]
        exact Fintype.card_fin 2
      omega
    | base N' q =>
      have h0 : @Fintype.card ((A.toARA (N' + 1) q₀).Q (.base N' q))
          ((A.toARA (N' + 1) q₀).fintypeQ (.base N' q)) = 2 := by
        rw [@Fintype.card_congr _ _ ((A.toARA (N' + 1) q₀).fintypeQ (.base N' q)) inferInstance
          (Equiv.ulift : (A.toARA (N' + 1) q₀).Q (.base N' q) ≃ Fin 2)]
        exact Fintype.card_fin 2
      omega
    | mid N' j q => exact hstep_card q _
    | top N' => exact hstep_card q₀ _
  have hcard_idx : Fintype.card (LayerIdx Q N) = N * Fintype.card Q + 1 := by
    rw [Fintype.card_congr (layerIdxEquiv N), Fintype.card_option, Fintype.card_prod,
      Fintype.card_fin]
  calc
    (A.toARA N q₀).size
        = ∑ x : LayerIdx Q N,
            @Fintype.card ((A.toARA N q₀).Q x) ((A.toARA N q₀).fintypeQ x) := rfl
    _ ≤ ∑ _x : LayerIdx Q N, (2 + Fintype.card Q ^ k * (k + 1)) :=
        Finset.sum_le_sum fun x _ => hcomp x
    _ = Fintype.card (LayerIdx Q N) * (2 + Fintype.card Q ^ k * (k + 1)) := by
        simp [Finset.sum_const]
    _ = (N * Fintype.card Q + 1) * (2 + Fintype.card Q ^ k * (k + 1)) := by
        rw [hcard_idx]

/-! ### Equation (1): The $(k + 1)$-State Ordering Automaton (`main.tex:1148-1154`) -/

/-- The $(k + 1)$-state NFA recognizing the regular language of Equation (1) (`main.tex:1148-1151`)
for an ordering `σ = [σ_1, ..., σ_k]`: all words whose symbols first appear in the exact order
`σ` (and contain no other symbols). -/
@[expose] def orderNFA (σ : List ℕ) : NFA ℕ (Fin (σ.length + 1)) where
  start := {⟨0, Nat.zero_lt_succ _⟩}
  accept := {⟨σ.length, Nat.lt_succ_self _⟩}
  step i v :=
    { j | (∃ h : i.val < σ.length, v = σ[i.val]'h ∧ j.val = i.val + 1) ∨
          (v ∈ σ.take i.val ∧ j = i) }

theorem mem_orderNFA_step_iff (σ : List ℕ) (i j : Fin (σ.length + 1)) (v : ℕ) :
    j ∈ (orderNFA σ).step i v ↔
      (∃ h : i.val < σ.length, v = σ[i.val]'h ∧ j.val = i.val + 1) ∨
      (v ∈ σ.take i.val ∧ j = i) := Iff.rfl

private theorem take_succ_eq_append {α : Type*} {l : List α} {i : ℕ} (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]'h] := by
  induction l generalizing i with
  | nil => cases h
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      congr 1
      exact ih (Nat.lt_of_succ_lt_succ h)

private theorem firstOccAux_congr_mem {α : Type*} [DecidableEq α] {s₁ s₂ : List α}
    (hs : ∀ x, x ∈ s₁ ↔ x ∈ s₂) (u : List α) :
    firstOccAux s₁ u = firstOccAux s₂ u := by
  induction u generalizing s₁ s₂ with
  | nil => rfl
  | cons c cs ih =>
    simp only [firstOccAux_cons, hs c]
    split_ifs
    · exact ih hs
    · congr 1
      exact ih fun x => by simp [hs x]

/-- Exact state-transition characterization of `orderNFA σ`: starting from state `i`, reading
word `w` reaches state `j` iff `i ≤ j` and `firstOccAux (σ.take i) w = (σ.take j).drop i`. -/
theorem orderNFA_mem_evalFrom_iff {σ : List ℕ} (hnd : σ.Nodup)
    (i j : Fin (σ.length + 1)) (w : List ℕ) :
    j ∈ (orderNFA σ).evalFrom {i} w ↔
      i.val ≤ j.val ∧ firstOccAux (σ.take i.val) w = (σ.take j.val).drop i.val := by
  induction w generalizing i with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, firstOccAux_nil]
    constructor
    · rintro rfl
      refine ⟨le_rfl, ?_⟩
      simp
    · rintro ⟨hle, hdrop⟩
      have hlen := congrArg List.length hdrop
      simp only [List.length_nil, List.length_drop, List.length_take] at hlen
      have hi : i.val ≤ σ.length := Nat.le_of_lt_succ i.isLt
      have hj : j.val ≤ σ.length := Nat.le_of_lt_succ j.isLt
      exact Fin.ext (by omega)
  | cons a t ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨i', hi', hrest⟩
      obtain ⟨hle', hfo'⟩ := (ih i').mp hrest
      simp only [orderNFA, Set.mem_ofPred_eq] at hi'
      rcases hi' with ⟨hlt, rfl, hi'val⟩ | ⟨ha_mem, rfl⟩
      · have hnotmem : σ[i.val]'hlt ∉ σ.take i.val := by
          intro hmem
          rw [List.mem_iff_getElem] at hmem
          rcases hmem with ⟨idx, hidx, heq⟩
          have hidx_lt : idx < i.val := by
            simp only [List.length_take] at hidx; omega
          have hidx_σ : idx < σ.length := lt_trans hidx_lt hlt
          rw [List.getElem_take] at heq
          have hinj := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨idx, hidx_σ⟩)
            (a₂ := ⟨i.val, hlt⟩) heq
          have : idx = i.val := congrArg Fin.val hinj
          omega
        refine ⟨by omega, ?_⟩
        simp only [firstOccAux_cons, hnotmem, ↓reduceIte]
        have htake_succ := take_succ_eq_append hlt
        have hseen_eq : ∀ x, x ∈ σ[i.val]'hlt :: σ.take i.val ↔ x ∈ σ.take i'.val := by
          intro x
          rw [hi'val, htake_succ, List.mem_append, List.mem_singleton, List.mem_cons, or_comm]
        rw [firstOccAux_congr_mem hseen_eq t, hfo', hi'val]
        have hjl : j.val ≤ σ.length := Nat.le_of_lt_succ j.isLt
        have hlt_take : i.val < (σ.take j.val).length := by
          simp only [List.length_take]; omega
        symm
        rw [List.drop_eq_getElem_cons hlt_take]
        simp [List.getElem_take]
      · refine ⟨hle', ?_⟩
        simp only [firstOccAux_cons, ha_mem, ↓reduceIte]
        exact hfo'
    · rintro ⟨hle, hfo⟩
      simp only [firstOccAux_cons] at hfo
      split_ifs at hfo with ha_mem
      · refine ⟨i, Or.inr ⟨ha_mem, rfl⟩, (ih i).mpr ⟨hle, hfo⟩⟩
      · have hij : i.val < j.val := by
          by_contra hnot
          have heq : i.val = j.val := by omega
          rw [heq, List.drop_eq_nil_of_le (by simp)] at hfo
          cases hfo
        have hjl : j.val ≤ σ.length := Nat.le_of_lt_succ j.isLt
        have hlt : i.val < σ.length := lt_of_lt_of_le hij hjl
        have hlt_take : i.val < (σ.take j.val).length := by
          simp only [List.length_take]; omega
        rw [List.drop_eq_getElem_cons hlt_take] at hfo
        simp only [List.getElem_take, List.cons.injEq] at hfo
        rcases hfo with ⟨rfl, htail⟩
        let i' : Fin (σ.length + 1) := ⟨i.val + 1, Nat.succ_lt_succ hlt⟩
        have hi'le : i'.val ≤ j.val := Nat.succ_le_of_lt hij
        refine ⟨i', Or.inl ⟨hlt, rfl, rfl⟩, (ih i').mpr ⟨hi'le, ?_⟩⟩
        have htake_succ := take_succ_eq_append hlt
        have hseen_eq : ∀ x, x ∈ σ.take i'.val ↔ x ∈ σ[i.val]'hlt :: σ.take i.val := by
          intro x
          change x ∈ σ.take (i.val + 1) ↔ _
          rw [htake_succ, List.mem_append, List.mem_singleton, List.mem_cons, or_comm]
        rw [firstOccAux_congr_mem hseen_eq t, htail]

/-- **Equation (1) correctness (`main.tex:1148-1154`)**: for any duplicate-free ordering `σ`,
the $(|\sigma| + 1)$-state NFA `orderNFA σ` accepts a word `w` iff `firstOcc w = σ`. -/
theorem mem_orderNFA_accepts_iff {σ : List ℕ} (hnd : σ.Nodup) (w : List ℕ) :
    w ∈ (orderNFA σ).accepts ↔ firstOcc w = σ := by
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨j, hj, heval⟩
    simp only [orderNFA, Set.mem_singleton_iff] at hj
    subst hj
    have h := (orderNFA_mem_evalFrom_iff hnd ⟨0, Nat.zero_lt_succ _⟩
      ⟨σ.length, Nat.lt_succ_self _⟩ w).mp heval
    simpa [firstOccAux_nil_left] using h.2
  · intro hfo
    refine ⟨⟨σ.length, Nat.lt_succ_self _⟩, rfl, ?_⟩
    change ⟨σ.length, Nat.lt_succ_self _⟩ ∈ (orderNFA σ).evalFrom {⟨0, Nat.zero_lt_succ _⟩} w
    rw [orderNFA_mem_evalFrom_iff hnd ⟨0, Nat.zero_lt_succ _⟩ ⟨σ.length, Nat.lt_succ_self _⟩ w]
    refine ⟨Nat.zero_le _, ?_⟩
    simpa [firstOccAux_nil_left] using hfo

end Papers.arxiv_2108_12774

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Eßmann, Tobias Nipkow, Simon
   Robillard, Ujkan Sulejmani, "Verified Approximation Algorithms", arXiv:2104.13851,
   https://arxiv.org/abs/2104.13851. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic

import Mathlib.Tactic.Linarith

/-!
# Imperative WHILE-Language Semantics and Hoare Logic

This module formalizes the shallow-embedded imperative `WHILE`-language and partial-correctness
Hoare logic described in Section 2 of *Verified Approximation Algorithms* (`arXiv:2104.13851`),
together with a termination predicate and well-founded loop termination rule ensuring non-vacuity
of the verified Hoare triples.

## Main definitions

* `Papers.arxiv_2104_13851.Hoare.Com` : shallow-embedded imperative commands over a state type.
* `Papers.arxiv_2104_13851.Hoare.BigStep` : big-step operational semantics of `Com`.
* `Papers.arxiv_2104_13851.Hoare.HoareTriple` : partial correctness `{P} c {Q}`.
* `Papers.arxiv_2104_13851.Hoare.Terminates` : termination from all states satisfying `P`.
* `Papers.arxiv_2104_13851.Hoare.TotalTriple` : total correctness combining partial correctness
  and termination.
* `Papers.arxiv_2104_13851.Hoare.pickOr` : arbitrary set-element selector (matching Isabelle's
  `some`), returning an element of any nonempty set and a fallback otherwise.

## Main results

* `Papers.arxiv_2104_13851.Hoare.hoare_basic`, `hoare_seq`, `hoare_cond`, `hoare_while`,
  `hoare_conseq` : soundness of the standard Hoare logic rules against `BigStep`.
* `Papers.arxiv_2104_13851.Hoare.terminates_while_nat` : termination of `WHILE` loops via an
  invariant and strictly decreasing `ℕ`-valued variant.
* `Papers.arxiv_2104_13851.Hoare.mul_hoare`, `mul_terminates`, `mul_total` : verification of
  the introductory multiplication program from Section 2 (`main.tex:178-182`).
-/

public section

namespace Papers.arxiv_2104_13851.Hoare

universe u

/-- Shallow-embedded commands of an imperative `WHILE`-language over a state space `σ`. -/
inductive Com (σ : Type u) : Type u
  /-- Atomic state transformation (covering assignments and `skip`). -/
  | basic : (σ → σ) → Com σ
  /-- Sequential composition `c₁; c₂`. -/
  | seq : Com σ → Com σ → Com σ
  /-- Conditional branch `IF b THEN c₁ ELSE c₂ FI`. -/
  | cond : (σ → Prop) → Com σ → Com σ → Com σ
  /-- Loop `WHILE b DO c OD`. -/
  | while : (σ → Prop) → Com σ → Com σ

/-- Big-step operational semantics: `BigStep c s t` holds when executing `c` from state `s`
terminates in state `t`. -/
inductive BigStep {σ : Type u} : Com σ → σ → σ → Prop
  /-- A basic state update steps directly from `s` to `f s`. -/
  | basic (f : σ → σ) (s : σ) : BigStep (.basic f) s (f s)
  /-- Sequential composition executes `c₁` then `c₂`. -/
  | seq {c₁ c₂ : Com σ} {s s' t : σ} :
      BigStep c₁ s s' → BigStep c₂ s' t → BigStep (.seq c₁ c₂) s t
  /-- Conditional branch when the guard `b` holds. -/
  | condTrue {b : σ → Prop} {c₁ c₂ : Com σ} {s t : σ} :
      b s → BigStep c₁ s t → BigStep (.cond b c₁ c₂) s t
  /-- Conditional branch when the guard `b` fails. -/
  | condFalse {b : σ → Prop} {c₁ c₂ : Com σ} {s t : σ} :
      ¬ b s → BigStep c₂ s t → BigStep (.cond b c₁ c₂) s t
  /-- Loop exit when the guard `b` fails. -/
  | whileFalse {b : σ → Prop} {c : Com σ} {s : σ} :
      ¬ b s → BigStep (.while b c) s s
  /-- Loop iteration when the guard `b` holds. -/
  | whileTrue {b : σ → Prop} {c : Com σ} {s s' t : σ} :
      b s → BigStep c s s' → BigStep (.while b c) s' t → BigStep (.while b c) s t

/-- Partial-correctness Hoare triple `{P} c {Q}`: if execution of `c` starting from a state
satisfying `P` terminates in state `t`, then `t` satisfies `Q`. -/
def HoareTriple {σ : Type u} (P : σ → Prop) (c : Com σ) (Q : σ → Prop) : Prop :=
  ∀ s t, P s → BigStep c s t → Q t

/-- Termination predicate: every execution of `c` starting from a state satisfying `P` reaches
some terminal state `t`. -/
def Terminates {σ : Type u} (P : σ → Prop) (c : Com σ) : Prop :=
  ∀ s, P s → ∃ t, BigStep c s t

/-- Total-correctness triple: from every state satisfying `P`, execution of `c` terminates in
some state satisfying `Q`. -/
def TotalTriple {σ : Type u} (P : σ → Prop) (c : Com σ) (Q : σ → Prop) : Prop :=
  ∀ s, P s → ∃ t, BigStep c s t ∧ Q t

/-- Combining partial correctness and termination yields total correctness. -/
theorem totalTriple_of_hoare_terminates {σ : Type u} {P Q : σ → Prop} {c : Com σ}
    (hH : HoareTriple P c Q) (hT : Terminates P c) : TotalTriple P c Q := by
  intro s hs
  obtain ⟨t, hstep⟩ := hT s hs
  exact ⟨t, hstep, hH s t hs hstep⟩

/-- Apply a partial-correctness triple to a terminating execution. -/
theorem HoareTriple.run {σ : Type u} {P Q : σ → Prop} {c : Com σ}
    (h : HoareTriple P c Q) {s t : σ} (hs : P s) (hstep : BigStep c s t) : Q t :=
  h s t hs hstep

/-- Extract a terminating execution from `Terminates`. -/
theorem Terminates.run {σ : Type u} {P : σ → Prop} {c : Com σ}
    (h : Terminates P c) {s : σ} (hs : P s) : ∃ t, BigStep c s t :=
  h s hs

/-- Extract a terminating execution satisfying `Q` from `TotalTriple`. -/
theorem TotalTriple.run {σ : Type u} {P Q : σ → Prop} {c : Com σ}
    (h : TotalTriple P c Q) {s : σ} (hs : P s) : ∃ t, BigStep c s t ∧ Q t :=
  h s hs

/-- Hoare assignment / basic-update rule. -/
theorem hoare_basic {σ : Type u} (f : σ → σ) (Q : σ → Prop) :
    HoareTriple (fun s ↦ Q (f s)) (.basic f) Q := by
  intro s t hQ hstep
  cases hstep
  exact hQ

/-- Hoare basic-update rule with explicit precondition implication. -/
theorem hoare_basic_of {σ : Type u} {P Q : σ → Prop} {f : σ → σ} (h : ∀ s, P s → Q (f s)) :
    HoareTriple P (.basic f) Q :=
  fun s _ hs hstep ↦ by cases hstep; exact h s hs

/-- Hoare rule for sequential composition. -/
theorem hoare_seq {σ : Type u} {P M Q : σ → Prop} {c₁ c₂ : Com σ}
    (h₁ : HoareTriple P c₁ M) (h₂ : HoareTriple M c₂ Q) :
    HoareTriple P (.seq c₁ c₂) Q := by
  intro s t hP hstep
  cases hstep with
  | seq h1 h2 => exact h₂ _ _ (h₁ _ _ hP h1) h2

/-- Hoare rule for conditionals. -/
theorem hoare_cond {σ : Type u} {P Q b : σ → Prop} {c₁ c₂ : Com σ}
    (h₁ : HoareTriple (fun s ↦ P s ∧ b s) c₁ Q)
    (h₂ : HoareTriple (fun s ↦ P s ∧ ¬ b s) c₂ Q) :
    HoareTriple P (.cond b c₁ c₂) Q := by
  intro s t hP hstep
  cases hstep with
  | condTrue hb h1 => exact h₁ _ _ ⟨hP, hb⟩ h1
  | condFalse hb h2 => exact h₂ _ _ ⟨hP, hb⟩ h2

private theorem hoare_while_aux {σ : Type u} {I b : σ → Prop} {c : Com σ}
    (hbody : HoareTriple (fun s ↦ I s ∧ b s) c I) :
    ∀ {c' : Com σ} {s t : σ}, BigStep c' s t → c' = .while b c → I s → I t ∧ ¬ b t := by
  intro c' s t hstep
  induction hstep with
  | basic _ _ => intro h; cases h
  | seq _ _ _ _ => intro h; cases h
  | condTrue _ _ _ => intro h; cases h
  | condFalse _ _ _ => intro h; cases h
  | whileFalse hb =>
    intro h hI
    cases h
    exact ⟨hI, hb⟩
  | whileTrue hb h1 _ _ ih2 =>
    intro h hI
    cases h
    exact ih2 rfl (hbody _ _ ⟨hI, hb⟩ h1)

/-- Hoare invariant rule for `WHILE` loops. -/
theorem hoare_while {σ : Type u} {I b : σ → Prop} {c : Com σ}
    (hbody : HoareTriple (fun s ↦ I s ∧ b s) c I) :
    HoareTriple I (.while b c) (fun s ↦ I s ∧ ¬ b s) := by
  intro s t hI hstep
  exact hoare_while_aux hbody hstep rfl hI

/-- Hoare rule of consequence. -/
theorem hoare_conseq {σ : Type u} {P P' Q Q' : σ → Prop} {c : Com σ}
    (hP : ∀ s, P' s → P s) (h : HoareTriple P c Q) (hQ : ∀ s, Q s → Q' s) :
    HoareTriple P' c Q' :=
  fun s t hs hstep ↦ hQ t (h s t (hP s hs) hstep)

/-- Strengthening the precondition of a Hoare triple. -/
theorem hoare_conseq_left {σ : Type u} {P P' Q : σ → Prop} {c : Com σ}
    (hP : ∀ s, P' s → P s) (h : HoareTriple P c Q) : HoareTriple P' c Q :=
  hoare_conseq hP h (fun _ ↦ id)

/-- Every command trivially satisfies the `True` postcondition. -/
theorem hoare_true {σ : Type u} (P : σ → Prop) (c : Com σ) :
    HoareTriple P c (fun _ ↦ True) :=
  fun _ _ _ _ ↦ trivial

/-- Weakening the postcondition of a Hoare triple. -/
theorem hoare_conseq_right {σ : Type u} {P Q Q' : σ → Prop} {c : Com σ}
    (h : HoareTriple P c Q) (hQ : ∀ s, Q s → Q' s) : HoareTriple P c Q' :=
  hoare_conseq (fun _ ↦ id) h hQ

/-- Basic updates always terminate. -/
theorem terminates_basic {σ : Type u} (P : σ → Prop) (f : σ → σ) :
    Terminates P (.basic f) :=
  fun s _ ↦ ⟨f s, .basic f s⟩

/-- Sequential composition terminates when `c₁` establishes `M` and both components terminate. -/
theorem terminates_seq {σ : Type u} {P M : σ → Prop} {c₁ c₂ : Com σ}
    (hH₁ : HoareTriple P c₁ M) (hT₁ : Terminates P c₁) (hT₂ : Terminates M c₂) :
    Terminates P (.seq c₁ c₂) := by
  intro s hP
  obtain ⟨s', h1⟩ := hT₁ s hP
  obtain ⟨t, h2⟩ := hT₂ s' (hH₁ s s' hP h1)
  exact ⟨t, .seq h1 h2⟩

/-- Conditional commands terminate when both branches terminate under their respective guards. -/
theorem terminates_cond {σ : Type u} {P b : σ → Prop} {c₁ c₂ : Com σ}
    (h₁ : Terminates (fun s ↦ P s ∧ b s) c₁)
    (h₂ : Terminates (fun s ↦ P s ∧ ¬ b s) c₂) :
    Terminates P (.cond b c₁ c₂) := by
  intro s hP
  by_cases hb : b s
  · obtain ⟨t, hstep⟩ := h₁ s ⟨hP, hb⟩
    exact ⟨t, .condTrue hb hstep⟩
  · obtain ⟨t, hstep⟩ := h₂ s ⟨hP, hb⟩
    exact ⟨t, .condFalse hb hstep⟩

/-- A `WHILE` loop terminates from any state satisfying invariant `I` if each iteration preserves
`I`, terminates, and strictly decreases a `ℕ`-valued measure `μ`. -/
theorem terminates_while_nat {σ : Type u} {I b : σ → Prop} {c : Com σ} (μ : σ → ℕ)
    (hbody : ∀ s, I s → b s → ∃ s', BigStep c s s' ∧ I s' ∧ μ s' < μ s) :
    Terminates I (.while b c) := by
  intro s hI
  suffices ∀ n s, μ s = n → I s → ∃ t, BigStep (.while b c) s t from this (μ s) s rfl hI
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hμ hIs
    by_cases hb : b s
    · obtain ⟨s', hstep, hIs', hlt⟩ := hbody s hIs hb
      obtain ⟨t, htail⟩ := ih (μ s') (hμ ▸ hlt) s' rfl hIs'
      exact ⟨t, .whileTrue hb hstep htail⟩
    · exact ⟨s, .whileFalse hb⟩

/-- Select an arbitrary element from a nonempty set `s`, falling back to `default` when `s` is
empty. Mirrors Isabelle/HOL's `some` without requiring a global `[Nonempty α]` instance. -/
noncomputable def pickOr {α : Type u} (default : α) (s : Set α) : α :=
  @dite _ s.Nonempty (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ default)

/-- When `s` is nonempty, `pickOr default s` belongs to `s`. -/
theorem pickOr_mem {α : Type u} {default : α} {s : Set α} (hs : s.Nonempty) :
    pickOr default s ∈ s := by
  unfold pickOr
  split
  · exact hs.choose_spec
  · contradiction

/-! ### Section 2 Multiplication Example (`main.tex:178-182`) -/

/-- Program state for the Section 2 multiplication loop (`m` and `p` of type `ℕ`). -/
@[ext]
structure MulState where
  /-- Loop counter `m`. -/
  m : ℕ
  /-- Accumulator `p`. -/
  p : ℕ

/-- The introductory `WHILE` program multiplying `a` and `b` by repeated addition
(`main.tex:178-182`). -/
def mulProg (a b : ℕ) : Com MulState :=
  .while (fun st ↦ st.m ≠ a)
    (.seq (.basic fun st ↦ { st with p := st.p + b })
          (.basic fun st ↦ { st with m := st.m + 1 }))

/-- Partial correctness of the Section 2 multiplication program (`main.tex:178-182`). -/
theorem mul_hoare (a b : ℕ) :
    HoareTriple (fun st ↦ st.m = 0 ∧ st.p = 0) (mulProg a b) (fun st ↦ st.p = a * b) := by
  refine hoare_conseq (P := fun st ↦ st.p = st.m * b) ?_ (hoare_while ?_) ?_
  · intro st ⟨hm, hp⟩
    simp [hm, hp]
  · refine hoare_seq (M := fun st ↦ st.p = (st.m + 1) * b) ?_ ?_
    · exact hoare_basic_of fun st ⟨hinv, _⟩ ↦ by dsimp only; linarith
    · exact hoare_basic_of fun st h ↦ h
  · intro st ⟨hinv, hne⟩
    have hma : st.m = a := Classical.not_not.mp hne
    simpa [hma] using hinv

/-- Termination of the Section 2 multiplication program. -/
theorem mul_terminates (a b : ℕ) :
    Terminates (fun st ↦ st.m = 0 ∧ st.p = 0) (mulProg a b) := by
  intro st ⟨hm, _⟩
  have hI : st.m ≤ a := by omega
  refine terminates_while_nat (I := fun s ↦ s.m ≤ a) (fun s ↦ a - s.m) ?_ st hI
  intro s hs hne
  refine ⟨{ m := s.m + 1, p := s.p + b }, ?_, by dsimp only; omega, by dsimp only; omega⟩
  exact .seq (.basic _ s) (.basic _ { s with p := s.p + b })

/-- Total correctness of the Section 2 multiplication program. -/
theorem mul_total (a b : ℕ) :
    TotalTriple (fun st ↦ st.m = 0 ∧ st.p = 0) (mulProg a b) (fun st ↦ st.p = a * b) :=
  totalTriple_of_hoare_terminates (mul_hoare a b) (mul_terminates a b)

end Papers.arxiv_2104_13851.Hoare

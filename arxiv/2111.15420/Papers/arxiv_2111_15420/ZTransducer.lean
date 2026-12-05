module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesa Halava, "Undecidability in Finite
   Transducers, Defense Systems and Finite Substitutions", arXiv:2111.15420,
   https://arxiv.org/abs/2111.15420. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Transducers.Transducer
public import Mathlib.Computability.Language
public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2111_15420.FiniteTransducer

/-!
# Z-transducers, determinism, and completion

This module formalizes the definition and structural properties of `Z`-transducers from
Section 2 of Vesa Halava, *Undecidability in Finite Transducers, Defense Systems and Finite
Substitutions* (`arXiv:2111.15420`, `main.tex:414-456`):

- `ZOutput`: single-step unary outputs `c` (`one`) and `cc` (`two`).
- `ZTransducer`: finite transducers `(Q, {0, 1}, {c, cc}, E, q₀, q_f)` with single final state
  `q_f` having no outgoing transitions, input alphabet `Bool`, and outputs in `{c, cc}`.
- `IsDeterministic` and `IsComplete`, with bundled `Primcodable` types `DetZTransducer` and
  `CompleteZTransducer`.
- Structural properties (`main.tex:434-456`): determinism implies completeness, garbage-state
  completion preserves `O(T)`, and deterministic `Z`-transducers have unique runs and
  prefix-free accepted languages.

## Main definitions

- `Papers.arxiv_2111_15420.ZOutput`: outputs `c` or `cc`.
- `Papers.arxiv_2111_15420.ZTransducer`: raw `Z`-transducer quadruple `(Q, E, q₀, q_f)`.
- `Papers.arxiv_2111_15420.DetZTransducer`: deterministic `Z`-transducer.
- `Papers.arxiv_2111_15420.CompleteZTransducer`: complete `Z`-transducer.

## Main results

- `Papers.arxiv_2111_15420.ZTransducer.relation_toFiniteTransducer`: equivalence with general
  `FiniteTransducer` semantics.
- `Papers.arxiv_2111_15420.ZTransducer.complete_relation`: garbage-state completion preserves
  `O(T)` (`main.tex:435-440`).
- `Papers.arxiv_2111_15420.ZTransducer.exists_run_or_prefix_final` and
  `Papers.arxiv_2111_15420.ZTransducer.not_mem_acceptedLanguage_append`: unique-path and
  prefix-free properties of deterministic `Z`-transducers (`main.tex:451-456`).
-/

public section

namespace Papers.arxiv_2111_15420

/-! ### Output symbols `{c, cc}` -/

/-- Output emitted on one transition of a `Z`-transducer: either `c` (`one`) or `cc` (`two`)
(`main.tex:418-426`). -/
inductive ZOutput where
  /-- Single `c`. -/
  | one
  /-- Double `cc`. -/
  | two
  deriving DecidableEq

namespace ZOutput

/-- Length of a `Z`-transducer step output (`1` for `c`, `2` for `cc`). -/
def len : ZOutput → ℕ
  | one => 1
  | two => 2

/-- `ZOutput.one` has length `1`. -/
@[simp]
theorem len_one : one.len = 1 := by rfl

/-- `ZOutput.two` has length `2`. -/
@[simp]
theorem len_two : two.len = 2 := by rfl

/-- Word over `Unit` represented by a `Z`-transducer step output. -/
def toWord : ZOutput → List Unit
  | one => [()]
  | two => [(), ()]

/-- Length of `toWord` equals `len`. -/
@[simp]
theorem length_toWord (b : ZOutput) : b.toWord.length = b.len := by
  cases b <;> rfl

/-- `len` is strictly positive. -/
theorem len_pos (b : ZOutput) : 0 < b.len := by
  cases b <;> decide

/-- `len` is either `1` or `2`. -/
theorem len_le_two (b : ZOutput) : b.len ≤ 2 := by
  cases b <;> decide

/-- Equivalence between `ZOutput` and `Bool` for primitive-recursive coding. -/
def equivBool : ZOutput ≃ Bool where
  toFun
    | one => false
    | two => true
  invFun
    | false => one
    | true => two
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

instance : Primcodable ZOutput :=
  Primcodable.ofEquiv _ equivBool

end ZOutput

/-! ### Z-transducers -/

/-- A `Z`-transducer `(Q, E, q₀, q_f)` with state set `{0, ..., numStates - 1}`, initial state
`init`, unique final state `final`, and transitions in `(Q \ {q_f}) × {0,1} × {c,cc} × Q`
(`main.tex:415-427`). -/
@[ext]
structure ZTransducer where
  /-- Number of states `|Q|`. -/
  numStates : ℕ
  /-- Initial state `q₀`. -/
  init : ℕ
  /-- Unique final state `q_f`. -/
  final : ℕ
  /-- Transition list `E`. -/
  transitions : List (ℕ × Bool × ZOutput × ℕ)
  deriving DecidableEq

namespace ZTransducer

/-- Tuple equivalence for primitive-recursive encoding of `Z`-transducers. -/
def equivProd : ZTransducer ≃ ℕ × ℕ × ℕ × List (ℕ × Bool × ZOutput × ℕ) where
  toFun T := (T.numStates, T.init, T.final, T.transitions)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable ZTransducer :=
  Primcodable.ofEquiv _ equivProd

/-- Well-formedness of a `Z`-transducer: states lie in `{0, ..., numStates - 1}` and there are
no outgoing transitions from `final` (`main.tex:422-427`). -/
def IsWellFormed (T : ZTransducer) : Prop :=
  T.init < T.numStates ∧ T.final < T.numStates ∧
    ∀ t ∈ T.transitions, t.1 < T.numStates ∧ t.1 ≠ T.final ∧ t.2.2.2 < T.numStates

/-- Completeness of a `Z`-transducer: well-formed, and every non-final state `q` and input bit
`a` has at least one outgoing transition (`main.tex:432-434`). -/
def IsComplete (T : ZTransducer) : Prop :=
  T.IsWellFormed ∧
    ∀ q < T.numStates, q ≠ T.final → ∀ a : Bool,
      ∃ t ∈ T.transitions, t.1 = q ∧ t.2.1 = a

/-- Determinism of a `Z`-transducer: well-formed, and every non-final state `q` and input bit
`a` has a unique outgoing transition `(q, a, b, p)` (`main.tex:429-432`). -/
def IsDeterministic (T : ZTransducer) : Prop :=
  T.IsWellFormed ∧
    ∀ q < T.numStates, q ≠ T.final → ∀ a : Bool,
      ∃ t ∈ T.transitions, t.1 = q ∧ t.2.1 = a ∧
        ∀ t' ∈ T.transitions, t'.1 = q → t'.2.1 = a → t'.2.2 = t.2.2

/-- Determinism characterization in terms of `∃!`. -/
theorem isDeterministic_iff_existsUnique (T : ZTransducer) :
    T.IsDeterministic ↔
      T.IsWellFormed ∧
        ∀ q < T.numStates, q ≠ T.final → ∀ a : Bool,
          ∃! bp : ZOutput × ℕ, (q, a, bp.1, bp.2) ∈ T.transitions := by
  constructor
  · rintro ⟨hwf, hdet⟩
    refine ⟨hwf, fun q hq hne a => ?_⟩
    rcases hdet q hq hne a with ⟨⟨q', a', b, p⟩, hmem, rfl, rfl, huniq⟩
    refine ⟨(b, p), hmem, fun ⟨b', p'⟩ hmem' => ?_⟩
    exact huniq (q', a', b', p') hmem' rfl rfl
  · rintro ⟨hwf, hdet⟩
    refine ⟨hwf, fun q hq hne a => ?_⟩
    rcases hdet q hq hne a with ⟨⟨b, p⟩, hmem, huniq⟩
    refine ⟨(q, a, b, p), hmem, rfl, rfl, fun ⟨q', a', b', p'⟩ hmem' hq' ha' => ?_⟩
    subst hq'; subst ha'
    exact huniq (b', p') hmem'

/-- Determinism implies completeness (`main.tex:434-435`). -/
theorem IsDeterministic.isComplete {T : ZTransducer} (h : T.IsDeterministic) :
    T.IsComplete := by
  refine ⟨h.1, fun q hq hne a => ?_⟩
  rcases h.2 q hq hne a with ⟨t, hmem, h1, h2, -⟩
  exact ⟨t, hmem, h1, h2⟩

/-- Characterization of `ZTransducer.IsWellFormed`. -/
theorem isWellFormed_iff (T : ZTransducer) :
    T.IsWellFormed ↔ T.init < T.numStates ∧ T.final < T.numStates ∧
      ∀ t ∈ T.transitions, t.1 < T.numStates ∧ t.1 ≠ T.final ∧ t.2.2.2 < T.numStates :=
  Iff.rfl

/-- Characterization of `ZTransducer.IsComplete`. -/
theorem isComplete_iff (T : ZTransducer) :
    T.IsComplete ↔ T.IsWellFormed ∧
      ∀ q < T.numStates, q ≠ T.final → ∀ a : Bool,
        ∃ t ∈ T.transitions, t.1 = q ∧ t.2.1 = a :=
  Iff.rfl

/-- Characterization of `ZTransducer.IsDeterministic`. -/
theorem isDeterministic_iff (T : ZTransducer) :
    T.IsDeterministic ↔ T.IsWellFormed ∧
      ∀ q < T.numStates, q ≠ T.final → ∀ a : Bool,
        ∃ t ∈ T.transitions, t.1 = q ∧ t.2.1 = a ∧
          ∀ t' ∈ T.transitions, t'.1 = q → t'.2.1 = a → t'.2.2 = t.2.2 :=
  Iff.rfl

instance : DecidablePred IsWellFormed := fun T =>
  decidable_of_iff _ (isWellFormed_iff T).symm

instance : DecidablePred IsComplete := fun T =>
  decidable_of_iff _ (isComplete_iff T).symm

instance : DecidablePred IsDeterministic := fun T =>
  decidable_of_iff _ (isDeterministic_iff T).symm

/-! ### Runs, recognized relations, and correspondence with `FiniteTransducer` -/

/-- A run of `Z`-transducer `T` from state `q` to state `q'` reading `w` and emitting `m` copies
of `c`. -/
inductive Run (T : ZTransducer) : ℕ → List Bool → ℕ → ℕ → Prop where
  | nil (q : ℕ) : Run T q [] 0 q
  | cons {q q₁ q₂ : ℕ} {a : Bool} {b : ZOutput} {w : List Bool} {m : ℕ} :
      (q, a, b, q₁) ∈ T.transitions →
      Run T q₁ w m q₂ →
      Run T q (a :: w) (b.len + m) q₂

/-- Concatenation of two `Z`-transducer runs. -/
theorem Run.append {T : ZTransducer} {q₁ q₂ q₃ : ℕ} {w₁ w₂ : List Bool} {m₁ m₂ : ℕ}
    (h₁ : T.Run q₁ w₁ m₁ q₂) (h₂ : T.Run q₂ w₂ m₂ q₃) :
    T.Run q₁ (w₁ ++ w₂) (m₁ + m₂) q₃ := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons htr _ ih =>
    simpa [Nat.add_assoc] using Run.cons htr (ih h₂)

/-- Splitting a `Z`-transducer run along an appended input word `w₁ ++ w₂`. -/
theorem Run.split {T : ZTransducer} {q₁ q₃ : ℕ} {w₁ w₂ : List Bool} {m : ℕ}
    (h : T.Run q₁ (w₁ ++ w₂) m q₃) :
    ∃ q₂ m₁ m₂, T.Run q₁ w₁ m₁ q₂ ∧ T.Run q₂ w₂ m₂ q₃ ∧ m = m₁ + m₂ := by
  induction w₁ generalizing q₁ m with
  | nil =>
    exact ⟨q₁, 0, m, Run.nil q₁, h, (Nat.zero_add m).symm⟩
  | cons a w₁ ih =>
    cases h with
    | cons htr hrest =>
      rcases ih hrest with ⟨q₂, m₁, m₂, hr1, hr2, rfl⟩
      exact ⟨q₂, _ + m₁, m₂, Run.cons htr hr1, hr2, (Nat.add_assoc _ _ _).symm⟩

/-- In a well-formed `Z`-transducer, any run starting at `T.final` must be empty. -/
theorem Run.of_final {T : ZTransducer} (hwf : T.IsWellFormed)
    {w : List Bool} {m q : ℕ} (h : T.Run T.final w m q) :
    w = [] ∧ m = 0 ∧ q = T.final := by
  cases h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons htr _ => exact absurd rfl (hwf.2.2 _ htr).2.1

/-- The relation `O(T) ⊆ {0, 1}* × c*` recognized by `Z`-transducer `T` (`main.tex:442-449`). -/
def relation (T : ZTransducer) : Set (List Bool × List Unit) :=
  { p | T.Run T.init p.1 p.2.length T.final }

/-- Membership characterization of `ZTransducer.relation`. -/
theorem mem_relation_iff {T : ZTransducer} {w : List Bool} {y : List Unit} :
    (w, y) ∈ T.relation ↔ T.Run T.init w y.length T.final :=
  Iff.rfl

/-- `ZTransducer` instantiates Cslib's `Cslib.Automata.Transducer` interface. -/
instance : Cslib.Automata.Transducer ZTransducer Bool Unit where
  Translates T w y := (w, y) ∈ T.relation

/-- The accepted language `L(T) = { w | ∃ y, (w, y) ∈ O(T) }`. -/
def acceptedLanguage (T : ZTransducer) : Language Bool :=
  { w | ∃ m : ℕ, T.Run T.init w m T.final }

/-- Membership characterization of `ZTransducer.acceptedLanguage`. -/
theorem mem_acceptedLanguage_iff {T : ZTransducer} {w : List Bool} :
    w ∈ T.acceptedLanguage ↔ ∃ y : List Unit, (w, y) ∈ T.relation := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨List.replicate m (), by simpa [relation] using hm⟩
  · rintro ⟨y, hy⟩
    exact ⟨y.length, hy⟩

/-- Embed a `Z`-transducer as a general `FiniteTransducer Bool Unit`. -/
def toFiniteTransducer (T : ZTransducer) : FiniteTransducer Bool Unit where
  init := T.init
  final := [T.final]
  transitions := T.transitions.map fun t => (t.1, [t.2.1], t.2.2.1.toWord, t.2.2.2)

private theorem run_toFiniteTransducer_iff {T : ZTransducer}
    {q₁ q₂ : ℕ} {w : List Bool} {y : List Unit} :
    T.toFiniteTransducer.Run q₁ w y q₂ ↔ T.Run q₁ w y.length q₂ := by
  constructor
  · intro h
    induction h with
    | nil q => exact Run.nil q
    | cons htr _ ih =>
      rcases List.mem_map.mp htr with ⟨⟨s, a, b, t⟩, hmem, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      simpa [List.length_append, ZOutput.length_toWord] using Run.cons hmem ih
  · intro h
    have hy : y = List.replicate y.length () := by
      clear h
      induction y with
      | nil => rfl
      | cons u us ih =>
        cases u
        simp only [List.length_cons, List.replicate_succ]
        exact congrArg (List.cons ()) ih
    rw [hy]
    generalize y.length = m at h
    induction h with
    | nil q => exact FiniteTransducer.Run.nil q
    | @cons q q₁ q₂ a b w m' htr _ ih =>
      have htr' : (q, [a], b.toWord, q₁) ∈ T.toFiniteTransducer.transitions :=
        List.mem_map.mpr ⟨(q, a, b, q₁), htr, rfl⟩
      have hrep : b.toWord ++ List.replicate m' () = List.replicate (b.len + m') () := by
        cases b <;> simp [ZOutput.toWord, ZOutput.len, List.replicate_succ, Nat.add_comm]
      rw [← hrep]
      simpa using FiniteTransducer.Run.cons htr' ih

/-- `ZTransducer.toFiniteTransducer` preserves the recognized relation `O(T)`. -/
theorem relation_toFiniteTransducer (T : ZTransducer) :
    T.toFiniteTransducer.relation = T.relation := by
  ext ⟨w, y⟩
  rw [FiniteTransducer.mem_relation_iff, mem_relation_iff]
  simp only [toFiniteTransducer, List.mem_singleton, exists_eq_left]
  exact run_toFiniteTransducer_iff

/-! ### Garbage-state completion (`main.tex:435-440`) -/

/-- Check whether `T` has at least one transition from `(q, a)`. -/
def hasTransition (T : ZTransducer) (q : ℕ) (a : Bool) : Bool :=
  T.transitions.any fun t => decide (t.1 = q ∧ t.2.1 = a)

/-- Complete a `Z`-transducer by adding a garbage state `T.numStates` and routing missing
transitions to it (`main.tex:435-440`). -/
def complete (T : ZTransducer) : ZTransducer where
  numStates := T.numStates + 1
  init := T.init
  final := T.final
  transitions :=
    T.transitions ++
    ((List.range T.numStates).filter (· != T.final)).flatMap (fun q =>
      ([false, true] : List Bool).filterMap fun a =>
        if T.hasTransition q a then none else some (q, a, ZOutput.one, T.numStates)) ++
    [(T.numStates, false, ZOutput.one, T.numStates),
     (T.numStates, true, ZOutput.one, T.numStates)]

/-- Number of states of `T.complete`. -/
@[simp]
theorem complete_numStates (T : ZTransducer) : T.complete.numStates = T.numStates + 1 := by rfl

/-- Initial state of `T.complete`. -/
@[simp]
theorem complete_init (T : ZTransducer) : T.complete.init = T.init := by rfl

/-- Final state of `T.complete`. -/
@[simp]
theorem complete_final (T : ZTransducer) : T.complete.final = T.final := by rfl

/-- Completion of a well-formed `Z`-transducer is complete. -/
theorem complete_isComplete {T : ZTransducer} (hwf : T.IsWellFormed) :
    T.complete.IsComplete := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only [complete]; exact Nat.lt_succ_of_lt hwf.1
  · dsimp only [complete]; exact Nat.lt_succ_of_lt hwf.2.1
  · intro t ht
    dsimp only [complete] at ht ⊢
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
      bne_iff_ne, ne_eq, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (ht | ⟨q, ⟨hq, hqne⟩, a, -, ha⟩) | (rfl | rfl)
    · have h := hwf.2.2 t ht
      exact ⟨by omega, h.2.1, by omega⟩
    · by_cases hhas : T.hasTransition q a = true
      · simp [hhas] at ha
      · simp only [hhas, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ha
        subst ha
        exact ⟨by dsimp only; omega, hqne, by dsimp only; omega⟩
    · have hfin := hwf.2.1
      exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · have hfin := hwf.2.1
      exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  · intro q hq hne a
    dsimp only [complete] at hq hne ⊢
    by_cases hq' : q < T.numStates
    · by_cases hhas : T.hasTransition q a = true
      · simp only [hasTransition, List.any_eq_true, decide_eq_true_eq] at hhas
        rcases hhas with ⟨t, ht, h1, h2⟩
        exact ⟨t, by simp [ht], h1, h2⟩
      · refine ⟨(q, a, ZOutput.one, T.numStates), ?_, rfl, rfl⟩
        simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
          bne_iff_ne, ne_eq, List.mem_filterMap]
        left; right
        refine ⟨q, ⟨hq', hne⟩, a, by cases a <;> simp, ?_⟩
        simp [hhas]
    · have hqeq : q = T.numStates := by omega
      subst hqeq
      refine ⟨(T.numStates, a, ZOutput.one, T.numStates), ?_, rfl, rfl⟩
      cases a <;> simp

private theorem complete_run_from_garbage {T : ZTransducer} (hwf : T.IsWellFormed)
    {q₁ q₂ : ℕ} {w : List Bool} {m : ℕ} (h : T.complete.Run q₁ w m q₂) :
    q₁ = T.numStates → q₂ = T.numStates := by
  induction h with
  | nil _ => exact id
  | cons htr _ ih =>
    intro hq1
    subst hq1
    simp only [complete, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
      bne_iff_ne, ne_eq, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at htr
    rcases htr with (ht | ⟨q, ⟨hq, -⟩, a, -, ha⟩) | (heq | heq)
    · have := (hwf.2.2 _ ht).1; omega
    · by_cases hhas : T.hasTransition q a = true
      · simp [hhas] at ha
      · simp only [hhas, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
        omega
    · simp only [Prod.mk.injEq] at heq
      exact ih heq.2.2.2
    · simp only [Prod.mk.injEq] at heq
      exact ih heq.2.2.2

private theorem complete_run_to_orig {T : ZTransducer} (hwf : T.IsWellFormed)
    {q₁ q₂ : ℕ} {w : List Bool} {m : ℕ} (h : T.complete.Run q₁ w m q₂) :
    q₂ < T.numStates → T.Run q₁ w m q₂ := by
  induction h with
  | nil q => intro _; exact Run.nil q
  | cons htr hrest ih =>
    intro hq2
    simp only [complete, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
      bne_iff_ne, ne_eq, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at htr
    rcases htr with (ht | ⟨q, -, a, -, ha⟩) | (heq | heq)
    · exact Run.cons ht (ih hq2)
    · by_cases hhas : T.hasTransition q a = true
      · simp [hhas] at ha
      · simp only [hhas, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
        have hgarb := complete_run_from_garbage hwf hrest ha.2.2.2.symm
        omega
    · simp only [Prod.mk.injEq] at heq
      have hgarb := complete_run_from_garbage hwf hrest heq.2.2.2
      omega
    · simp only [Prod.mk.injEq] at heq
      have hgarb := complete_run_from_garbage hwf hrest heq.2.2.2
      omega

private theorem run_complete_of_run {T : ZTransducer}
    {q₁ q₂ : ℕ} {w : List Bool} {m : ℕ} (h : T.Run q₁ w m q₂) :
    T.complete.Run q₁ w m q₂ := by
  induction h with
  | nil q => exact Run.nil q
  | cons htr _ ih => exact Run.cons (by simp [complete, htr]) ih

/-- Garbage-state completion preserves the recognized relation `O(T)` (`main.tex:435-440`). -/
theorem complete_relation {T : ZTransducer} (hwf : T.IsWellFormed) :
    T.complete.relation = T.relation := by
  ext ⟨w, y⟩
  simp only [relation, complete, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact complete_run_to_orig hwf h hwf.2.1
  · exact run_complete_of_run

/-! ### Determinism: unique runs and prefix-free language (`main.tex:451-456`) -/

/-- In a deterministic `Z`-transducer, two runs from the same state on the same word produce
the same output length and end state. -/
theorem Run.unique_of_deterministic {T : ZTransducer} (hdet : T.IsDeterministic)
    {q q₁ q₂ : ℕ} {w : List Bool} {m₁ m₂ : ℕ}
    (h₁ : T.Run q w m₁ q₁) (h₂ : T.Run q w m₂ q₂) :
    m₁ = m₂ ∧ q₁ = q₂ := by
  induction h₁ generalizing m₂ q₂ with
  | nil _ =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | cons htr₁ hrest₁ ih =>
    cases h₂ with
    | cons htr₂ hrest₂ =>
      have hq := hdet.1.2.2 _ htr₁
      rcases hdet.2 _ hq.1 hq.2.1 _ with ⟨t, -, -, -, huniq⟩
      have heq1 := huniq _ htr₁ rfl rfl
      have heq2 := huniq _ htr₂ rfl rfl
      have hbp := heq1.trans heq2.symm
      simp only [Prod.mk.injEq] at hbp
      rcases hbp with ⟨rfl, rfl⟩
      rcases ih hrest₂ with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

/-- In a deterministic `Z`-transducer, every word `w` either admits a run from `q` (never hitting
`final` prematurely) or has a strict prefix `u` accepted from `q` (`main.tex:451-454`). -/
theorem exists_run_or_prefix_final {T : ZTransducer} (hdet : T.IsDeterministic) :
    ∀ (q : ℕ), q < T.numStates → ∀ (w : List Bool),
      (∃ m q', q' < T.numStates ∧ T.Run q w m q') ∨
      (∃ u v m, u ++ v = w ∧ v ≠ [] ∧ T.Run q u m T.final) := by
  intro q hq w
  induction w generalizing q with
  | nil =>
    exact Or.inl ⟨0, q, hq, Run.nil q⟩
  | cons a w ih =>
    by_cases hqf : q = T.final
    · subst hqf
      exact Or.inr ⟨[], a :: w, 0, rfl, List.cons_ne_nil _ _, Run.nil T.final⟩
    · rcases hdet.2 q hq hqf a with ⟨⟨q', a', b, p⟩, hmem, hq', ha', -⟩
      dsimp only at hq' ha'
      subst hq'; subst ha'
      have hp : p < T.numStates := (hdet.1.2.2 _ hmem).2.2
      rcases ih p hp with ⟨m, q₂, hq₂, hrun⟩ | ⟨u, v, m, huv, hv, hrun⟩
      · exact Or.inl ⟨b.len + m, q₂, hq₂, Run.cons hmem hrun⟩
      · exact Or.inr ⟨a' :: u, v, b.len + m, by simp [huv], hv, Run.cons hmem hrun⟩

/-- No proper extension of an accepted word is accepted by a deterministic `Z`-transducer
(`main.tex:454-456`). -/
theorem not_mem_acceptedLanguage_append {T : ZTransducer} (hdet : T.IsDeterministic)
    {u v : List Bool} (hv : v ≠ []) (hu : u ∈ T.acceptedLanguage) :
    u ++ v ∉ T.acceptedLanguage := by
  rcases hu with ⟨m₁, hrun₁⟩
  rintro ⟨m₂, hrun₂⟩
  rcases hrun₂.split with ⟨qmid, m₁', m₂', hpre, hsuf, -⟩
  obtain ⟨-, hq⟩ := hrun₁.unique_of_deterministic hdet hpre
  subst hq
  exact hv (hsuf.of_final hdet.1).1

/-! ### Helper for function-defined deterministic `Z`-transducers -/

/-- Build a deterministic `Z`-transducer from a total transition function on
`{0, ..., numStates - 1} \ {final}`. -/
def ofStepFun (numStates init final : ℕ) (step : ℕ → Bool → ZOutput × ℕ) : ZTransducer where
  numStates := numStates
  init := init
  final := final
  transitions :=
    ((List.range numStates).filter (· != final)).flatMap fun q =>
      let r0 := step q false
      let r1 := step q true
      [(q, false, r0.1, r0.2), (q, true, r1.1, r1.2)]

/-- Number of states of `ofStepFun`. -/
@[simp]
theorem ofStepFun_numStates (n i f : ℕ) (step : ℕ → Bool → ZOutput × ℕ) :
    (ofStepFun n i f step).numStates = n := by rfl

/-- Initial state of `ofStepFun`. -/
@[simp]
theorem ofStepFun_init (n i f : ℕ) (step : ℕ → Bool → ZOutput × ℕ) :
    (ofStepFun n i f step).init = i := by rfl

/-- Final state of `ofStepFun`. -/
@[simp]
theorem ofStepFun_final (n i f : ℕ) (step : ℕ → Bool → ZOutput × ℕ) :
    (ofStepFun n i f step).final = f := by rfl

/-- Transition list of `ofStepFun`. -/
theorem ofStepFun_transitions_eq (n i f : ℕ) (step : ℕ → Bool → ZOutput × ℕ) :
    (ofStepFun n i f step).transitions =
      ((List.range n).filter (· != f)).flatMap fun q =>
        let r0 := step q false
        let r1 := step q true
        [(q, false, r0.1, r0.2), (q, true, r1.1, r1.2)] := by rfl

/-- Membership characterization of transitions in `ofStepFun`. -/
theorem mem_transitions_ofStepFun_iff (numStates init final : ℕ)
    (step : ℕ → Bool → ZOutput × ℕ) (q p : ℕ) (a : Bool) (b : ZOutput) :
    (q, a, b, p) ∈ (ofStepFun numStates init final step).transitions ↔
      q < numStates ∧ q ≠ final ∧ (b, p) = step q a := by
  simp only [ofStepFun, List.mem_flatMap, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨q', ⟨hq', hne⟩, (⟨rfl, rfl, hb, hp⟩ | ⟨rfl, rfl, hb, hp⟩)⟩
    · exact ⟨hq', hne, Prod.ext hb hp⟩
    · exact ⟨hq', hne, Prod.ext hb hp⟩
  · rintro ⟨hq, hne, hbp⟩
    refine ⟨q, ⟨hq, hne⟩, ?_⟩
    cases a
    · exact Or.inl ⟨rfl, rfl, congrArg Prod.fst hbp, congrArg Prod.snd hbp⟩
    · exact Or.inr ⟨rfl, rfl, congrArg Prod.fst hbp, congrArg Prod.snd hbp⟩

/-- `ofStepFun` produces a deterministic `Z`-transducer whenever `init, final < numStates` and
`step` maps states into `{0, ..., numStates - 1}`. -/
theorem ofStepFun_isDeterministic {numStates init final : ℕ}
    {step : ℕ → Bool → ZOutput × ℕ}
    (hinit : init < numStates) (hfinal : final < numStates)
    (hstep : ∀ q < numStates, q ≠ final → ∀ a : Bool, (step q a).2 < numStates) :
    (ofStepFun numStates init final step).IsDeterministic := by
  refine ⟨⟨hinit, hfinal, ?_⟩, ?_⟩
  · rintro ⟨q, a, b, p⟩ hmem
    rcases (mem_transitions_ofStepFun_iff numStates init final step q p a b).mp hmem with
      ⟨hq, hne, hbp⟩
    have hp : p = (step q a).2 := congrArg Prod.snd hbp
    exact ⟨hq, hne, hp ▸ hstep q hq hne a⟩
  · intro q hq hne a
    refine ⟨(q, a, (step q a).1, (step q a).2),
      (mem_transitions_ofStepFun_iff numStates init final step _ _ _ _).mpr ⟨hq, hne, rfl⟩,
      rfl, rfl, ?_⟩
    rintro ⟨q', a', b', p'⟩ hmem rfl rfl
    exact ((mem_transitions_ofStepFun_iff numStates init final step _ _ _ _).mp hmem).2.2

/-! ### Primitive recursiveness of `ZTransducer` predicates and `complete` -/

/-- `ZTransducer.numStates` is primitive recursive. -/
theorem primrec_numStates : Primrec ZTransducer.numStates :=
  Primrec.fst.comp Primrec.of_equiv

/-- `ZTransducer.init` is primitive recursive. -/
theorem primrec_init : Primrec ZTransducer.init :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.of_equiv)

/-- `ZTransducer.final` is primitive recursive. -/
theorem primrec_final : Primrec ZTransducer.final :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))

/-- `ZTransducer.transitions` is primitive recursive. -/
theorem primrec_transitions : Primrec ZTransducer.transitions :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))

/-- Constructing a `ZTransducer` from primitive-recursive components is primitive recursive. -/
theorem primrec_mk {ι : Type*} [Primcodable ι]
    {fn fi ff : ι → ℕ} {ft : ι → List (ℕ × Bool × ZOutput × ℕ)}
    (hn : Primrec fn) (hi : Primrec fi) (hf : Primrec ff) (ht : Primrec ft) :
    Primrec fun x => (⟨fn x, fi x, ff x, ft x⟩ : ZTransducer) :=
  (Primrec.of_equiv_symm.comp (hn.pair (hi.pair (hf.pair ht)))).of_eq fun _ => rfl

/-- `ZTransducer.IsWellFormed` is a primitive-recursive predicate. -/
theorem primrecPred_isWellFormed : PrimrecPred IsWellFormed := by
  have h1 : PrimrecPred fun T : ZTransducer => T.init < T.numStates :=
    Primrec.nat_lt.comp primrec_init primrec_numStates
  have h2 : PrimrecPred fun T : ZTransducer => T.final < T.numStates :=
    Primrec.nat_lt.comp primrec_final primrec_numStates
  have ht : PrimrecRel fun (t : ℕ × Bool × ZOutput × ℕ) (T : ZTransducer) =>
      t.1 < T.numStates ∧ t.1 ≠ T.final ∧ t.2.2.2 < T.numStates := by
    have hlt1 : PrimrecPred fun x : (ℕ × Bool × ZOutput × ℕ) × ZTransducer =>
        x.1.1 < x.2.numStates :=
      Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst) (primrec_numStates.comp Primrec.snd)
    have hne : PrimrecPred fun x : (ℕ × Bool × ZOutput × ℕ) × ZTransducer =>
        x.1.1 ≠ x.2.final :=
      PrimrecPred.not (Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
        (primrec_final.comp Primrec.snd))
    have hlt2 : PrimrecPred fun x : (ℕ × Bool × ZOutput × ℕ) × ZTransducer =>
        x.1.2.2.2 < x.2.numStates :=
      Primrec.nat_lt.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (primrec_numStates.comp Primrec.snd)
    exact hlt1.and (hne.and hlt2)
  have h3 : PrimrecPred fun T : ZTransducer =>
      ∀ t ∈ T.transitions, t.1 < T.numStates ∧ t.1 ≠ T.final ∧ t.2.2.2 < T.numStates :=
    (PrimrecRel.forall_mem_list ht).comp primrec_transitions Primrec.id
  exact h1.and (h2.and h3)

/-- `ZTransducer.IsComplete` is a primitive-recursive predicate. -/
theorem primrecPred_isComplete : PrimrecPred IsComplete := by
  have hex : PrimrecRel fun (t : ℕ × Bool × ZOutput × ℕ) (p : ZTransducer × ℕ × Bool) =>
      t.1 = p.2.1 ∧ t.2.1 = p.2.2 :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).and
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hhas : PrimrecPred fun p : ZTransducer × ℕ × Bool =>
      ∃ t ∈ p.1.transitions, t.1 = p.2.1 ∧ t.2.1 = p.2.2 :=
    (PrimrecRel.exists_mem_list hex).comp (primrec_transitions.comp Primrec.fst) Primrec.id
  have hq : PrimrecRel fun (q : ℕ) (T : ZTransducer) =>
      q ≠ T.final → (∃ t ∈ T.transitions, t.1 = q ∧ t.2.1 = false) ∧
        (∃ t ∈ T.transitions, t.1 = q ∧ t.2.1 = true) := by
    have hne : PrimrecRel fun (q : ℕ) (T : ZTransducer) => q ≠ T.final :=
      PrimrecRel.not (Primrec.eq.comp Primrec.fst (primrec_final.comp Primrec.snd))
    have hf : PrimrecPred fun p : ℕ × ZTransducer =>
        ∃ t ∈ p.2.transitions, t.1 = p.1 ∧ t.2.1 = false :=
      hhas.comp (Primrec.snd.pair (Primrec.fst.pair (Primrec.const false)))
    have ht : PrimrecPred fun p : ℕ × ZTransducer =>
        ∃ t ∈ p.2.transitions, t.1 = p.1 ∧ t.2.1 = true :=
      hhas.comp (Primrec.snd.pair (Primrec.fst.pair (Primrec.const true)))
    exact (PrimrecPred.not hne).or (hf.and ht) |>.of_eq fun ⟨q, T⟩ => by
      simp [imp_iff_not_or]
  have hall : PrimrecPred fun T : ZTransducer =>
      ∀ q ∈ List.range T.numStates, q ≠ T.final →
        (∃ t ∈ T.transitions, t.1 = q ∧ t.2.1 = false) ∧
        (∃ t ∈ T.transitions, t.1 = q ∧ t.2.1 = true) :=
    (PrimrecRel.forall_mem_list hq).comp (Primrec.list_range.comp primrec_numStates) Primrec.id
  exact (primrecPred_isWellFormed.and hall).of_eq fun T => by
    simp only [IsComplete, List.mem_range, Bool.forall_bool]

/-- `ZTransducer.IsDeterministic` is a primitive-recursive predicate. -/
theorem primrecPred_isDeterministic : PrimrecPred IsDeterministic := by
  have huniq : PrimrecRel
      fun (t' : ℕ × Bool × ZOutput × ℕ) (p : (ZTransducer × ℕ × Bool) × (ℕ × Bool × ZOutput × ℕ)) =>
      t'.1 = p.1.2.1 → t'.2.1 = p.1.2.2 → t'.2.2 = p.2.2.2 := by
    have h1 : PrimrecPred fun x : (ℕ × Bool × ZOutput × ℕ) ×
        ((ZTransducer × ℕ × Bool) × (ℕ × Bool × ZOutput × ℕ)) => x.1.1 = x.2.1.2.1 :=
      Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
    have h2 : PrimrecPred fun x : (ℕ × Bool × ZOutput × ℕ) ×
        ((ZTransducer × ℕ × Bool) × (ℕ × Bool × ZOutput × ℕ)) => x.1.2.1 = x.2.1.2.2 :=
      Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
    have h3 : PrimrecPred fun x : (ℕ × Bool × ZOutput × ℕ) ×
        ((ZTransducer × ℕ × Bool) × (ℕ × Bool × ZOutput × ℕ)) => x.1.2.2 = x.2.2.2.2 :=
      Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    exact ((h1.and h2).not.or h3).of_eq fun x => by
      simp only [imp_iff_not_or, not_and_or, or_assoc]
  have hgood : PrimrecRel fun (t : ℕ × Bool × ZOutput × ℕ) (p : ZTransducer × ℕ × Bool) =>
      t.1 = p.2.1 ∧ t.2.1 = p.2.2 ∧
        ∀ t' ∈ p.1.transitions, t'.1 = p.2.1 → t'.2.1 = p.2.2 → t'.2.2 = t.2.2 := by
    have h1 : PrimrecPred fun x : (ℕ × Bool × ZOutput × ℕ) × (ZTransducer × ℕ × Bool) =>
        x.1.1 = x.2.2.1 :=
      Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    have h2 : PrimrecPred fun x : (ℕ × Bool × ZOutput × ℕ) × (ZTransducer × ℕ × Bool) =>
        x.1.2.1 = x.2.2.2 :=
      Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have h3 : PrimrecPred fun x : (ℕ × Bool × ZOutput × ℕ) × (ZTransducer × ℕ × Bool) =>
        ∀ t' ∈ x.2.1.transitions, t'.1 = x.2.2.1 → t'.2.1 = x.2.2.2 → t'.2.2 = x.1.2.2 :=
      (PrimrecRel.forall_mem_list huniq).comp
        (primrec_transitions.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.pair Primrec.fst)
    exact h1.and (h2.and h3)
  have hex : PrimrecPred fun p : ZTransducer × ℕ × Bool =>
      ∃ t ∈ p.1.transitions, t.1 = p.2.1 ∧ t.2.1 = p.2.2 ∧
        ∀ t' ∈ p.1.transitions, t'.1 = p.2.1 → t'.2.1 = p.2.2 → t'.2.2 = t.2.2 :=
    (PrimrecRel.exists_mem_list hgood).comp (primrec_transitions.comp Primrec.fst) Primrec.id
  have hq : PrimrecRel fun (q : ℕ) (T : ZTransducer) =>
      q ≠ T.final →
        (∃ t ∈ T.transitions, t.1 = q ∧ t.2.1 = false ∧
          ∀ t' ∈ T.transitions, t'.1 = q → t'.2.1 = false → t'.2.2 = t.2.2) ∧
        (∃ t ∈ T.transitions, t.1 = q ∧ t.2.1 = true ∧
          ∀ t' ∈ T.transitions, t'.1 = q → t'.2.1 = true → t'.2.2 = t.2.2) := by
    have hne : PrimrecRel fun (q : ℕ) (T : ZTransducer) => q ≠ T.final :=
      PrimrecRel.not (Primrec.eq.comp Primrec.fst (primrec_final.comp Primrec.snd))
    have hf := hex.comp (Primrec.snd.pair (Primrec.fst.pair (Primrec.const false)))
    have ht := hex.comp (Primrec.snd.pair (Primrec.fst.pair (Primrec.const true)))
    exact (hne.not.or (hf.and ht)).of_eq fun ⟨q, T⟩ => by
      simp [imp_iff_not_or]
  have hall := (PrimrecRel.forall_mem_list hq).comp (Primrec.list_range.comp primrec_numStates)
    Primrec.id
  exact (primrecPred_isWellFormed.and hall).of_eq fun T => by
    simp only [IsDeterministic, List.mem_range, Bool.forall_bool, id_eq]

/-- `ZTransducer.complete` is primitive recursive. -/
theorem primrec_complete : Primrec complete := by
  have hhas : Primrec fun p : (ZTransducer × ℕ) × Bool => p.1.1.hasTransition p.1.2 p.2 := by
    have hpred : PrimrecPred fun x : ((ZTransducer × ℕ) × Bool) × (ℕ × Bool × ZOutput × ℕ) =>
        x.2.1 = x.1.1.2 ∧ x.2.2.1 = x.1.2 :=
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).and
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst))
    exact Primrec.list_any (primrec_transitions.comp (Primrec.fst.comp Primrec.fst))
      hpred.decide.to₂
  have hnonfin : Primrec fun T : ZTransducer => (List.range T.numStates).filter (· != T.final) := by
    have hf := (PrimrecRel.listFilter (R := fun (q : ℕ) (T : ZTransducer) => q ≠ T.final)
      (PrimrecRel.not (Primrec.eq.comp Primrec.fst (primrec_final.comp Primrec.snd)))).comp
      (Primrec.list_range.comp primrec_numStates) Primrec.id
    exact hf.of_eq fun T => by
      apply List.filter_congr
      intro q _
      cases h : (q == T.final) <;> simp_all [bne]
  have hmissInner : Primrec fun p : ZTransducer × ℕ =>
      ([false, true] : List Bool).filterMap fun a =>
        if p.1.hasTransition p.2 a then none else some (p.2, a, ZOutput.one, p.1.numStates) := by
    refine Primrec.listFilterMap (Primrec.const ([false, true] : List Bool)) ?_
    refine Primrec.ite (Primrec.eq.comp hhas (Primrec.const true)) (Primrec.const none) ?_
    exact Primrec.option_some.comp
      ((Primrec.snd.comp Primrec.fst).pair
        (Primrec.snd.pair ((Primrec.const ZOutput.one).pair
          (primrec_numStates.comp (Primrec.fst.comp Primrec.fst)))))
  have hmiss : Primrec fun T : ZTransducer =>
      ((List.range T.numStates).filter (· != T.final)).flatMap (fun q =>
        ([false, true] : List Bool).filterMap fun a =>
          if T.hasTransition q a then none else some (q, a, ZOutput.one, T.numStates)) :=
    Primrec.list_flatMap hnonfin hmissInner.to₂
  have hgarb : Primrec fun T : ZTransducer =>
      [(T.numStates, false, ZOutput.one, T.numStates),
       (T.numStates, true, ZOutput.one, T.numStates)] :=
    Primrec.list_cons.comp
      (primrec_numStates.pair ((Primrec.const false).pair
        ((Primrec.const ZOutput.one).pair primrec_numStates)))
      (Primrec.list_cons.comp
        (primrec_numStates.pair ((Primrec.const true).pair
          ((Primrec.const ZOutput.one).pair primrec_numStates)))
        (Primrec.const []))
  refine primrec_mk (Primrec.succ.comp primrec_numStates) primrec_init primrec_final ?_
  exact Primrec.list_append.comp (Primrec.list_append.comp primrec_transitions hmiss) hgarb

end ZTransducer

/-! ### Bundled deterministic and complete `Z`-transducers -/

/-- A deterministic `Z`-transducer (`main.tex:429-432`). -/
@[ext]
structure DetZTransducer where
  /-- Underlying `Z`-transducer. -/
  toZTransducer : ZTransducer
  /-- Determinism witness. -/
  deterministic : toZTransducer.IsDeterministic

/-- Equivalence between `DetZTransducer` and the subtype of deterministic `Z`-transducers. -/
def DetZTransducer.equivSubtype :
    DetZTransducer ≃ { T : ZTransducer // T.IsDeterministic } where
  toFun C := ⟨C.toZTransducer, C.deterministic⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable DetZTransducer :=
  let _ : Primcodable { T : ZTransducer // T.IsDeterministic } :=
    Primcodable.subtype ZTransducer.primrecPred_isDeterministic
  Primcodable.ofEquiv _ DetZTransducer.equivSubtype

/-- A complete nondeterministic `Z`-transducer (`main.tex:432-434`). -/
@[ext]
structure CompleteZTransducer where
  /-- Underlying `Z`-transducer. -/
  toZTransducer : ZTransducer
  /-- Completeness witness. -/
  complete : toZTransducer.IsComplete

/-- Equivalence between `CompleteZTransducer` and the subtype of complete `Z`-transducers. -/
def CompleteZTransducer.equivSubtype :
    CompleteZTransducer ≃ { T : ZTransducer // T.IsComplete } where
  toFun D := ⟨D.toZTransducer, D.complete⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable CompleteZTransducer :=
  let _ : Primcodable { T : ZTransducer // T.IsComplete } :=
    Primcodable.subtype ZTransducer.primrecPred_isComplete
  Primcodable.ofEquiv _ CompleteZTransducer.equivSubtype

/-- Any deterministic `Z`-transducer is complete (`main.tex:434-435`). -/
def DetZTransducer.toComplete (C : DetZTransducer) : CompleteZTransducer :=
  ⟨C.toZTransducer, C.deterministic.isComplete⟩

/-- `DetZTransducer.toZTransducer` is primitive recursive. -/
theorem DetZTransducer.primrec_toZTransducer : Primrec DetZTransducer.toZTransducer := by
  let _ : Primcodable { T : ZTransducer // T.IsDeterministic } :=
    Primcodable.subtype ZTransducer.primrecPred_isDeterministic
  exact Primrec.subtype_val.comp (Primrec.of_equiv (e := DetZTransducer.equivSubtype))

/-- `CompleteZTransducer.toZTransducer` is primitive recursive. -/
theorem CompleteZTransducer.primrec_toZTransducer : Primrec CompleteZTransducer.toZTransducer := by
  let _ : Primcodable { T : ZTransducer // T.IsComplete } :=
    Primcodable.subtype ZTransducer.primrecPred_isComplete
  exact Primrec.subtype_val.comp (Primrec.of_equiv (e := CompleteZTransducer.equivSubtype))

/-- Primitive recursiveness of constructing a `DetZTransducer` from a primitive-recursive
underlying map. -/
theorem DetZTransducer.primrec_mk {ι : Type*} [Primcodable ι]
    {f : ι → ZTransducer} (hf : Primrec f) (hdet : ∀ x, (f x).IsDeterministic) :
    Primrec fun x => (⟨f x, hdet x⟩ : DetZTransducer) := by
  let _ : Primcodable { T : ZTransducer // T.IsDeterministic } :=
    Primcodable.subtype ZTransducer.primrecPred_isDeterministic
  exact (Primrec.of_equiv_symm (e := DetZTransducer.equivSubtype)).comp
    (Primrec.subtype_mk (h := hdet) hf)

/-- Primitive recursiveness of constructing a `CompleteZTransducer` from a primitive-recursive
underlying map. -/
theorem CompleteZTransducer.primrec_mk {ι : Type*} [Primcodable ι]
    {f : ι → ZTransducer} (hf : Primrec f) (hcomp : ∀ x, (f x).IsComplete) :
    Primrec fun x => (⟨f x, hcomp x⟩ : CompleteZTransducer) := by
  let _ : Primcodable { T : ZTransducer // T.IsComplete } :=
    Primcodable.subtype ZTransducer.primrecPred_isComplete
  exact (Primrec.of_equiv_symm (e := CompleteZTransducer.equivSubtype)).comp
    (Primrec.subtype_mk (h := hcomp) hf)

end Papers.arxiv_2111_15420

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tzalik Maimon, "Sleeping Model: Local and
   Dynamic Algorithms", arXiv:2112.05344, https://arxiv.org/abs/2112.05344. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import CslibFrontier.Computability.Distributed.LocalGraph.Coloring
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for the Distributed Sleeping Model and O-LOCAL Problems

Formalizes the foundational definitions of Tzalik Maimon,
*Sleeping Model: Local and Dynamic Algorithms* (`arXiv:2112.05344`, Section 2):

## Main definitions

* `Papers.arxiv_2112_05344.SleepingProtocol`: deterministic synchronous sleeping-model message
  passing protocol on locally finite simple graphs, generalizing
  `Cslib.Distributed.LocalGraph.BroadcastProtocol`.
* `SleepingProtocol.state`, `SleepingProtocol.run`, `SleepingProtocol.awakeRounds`,
  `SleepingProtocol.awakeComplexity`: round-by-round execution, per-vertex awake rounds, and
  worst-case awake complexity.
* `SleepingProtocol.ofBroadcast`, `SleepingProtocol.mapOutput`, `SleepingProtocol.comapInput`,
  `SleepingProtocol.keepInput`, `SleepingProtocol.seq`, `SleepingProtocol.onOptionPartition`:
  protocol combinators preserving exact awake and clock-round accounting.
* `Papers.arxiv_2112_05344.AcyclicOrientation`, `Papers.arxiv_2112_05344.evalOLocal`,
  `Papers.arxiv_2112_05344.OLocalProblem`, `Papers.arxiv_2112_05344.HereditaryOLocalProblem`:
  acyclic orientations of `SimpleGraph` and the **O-LOCAL** problem class, with canonical
  instances for Maximal Independent Set (`misOLocalProblem`) and `(Δ + 1)`-vertex coloring
  (`deltaPlusOneColoringOLocalProblem`).
* `Papers.arxiv_2112_05344.vertexNeighborhoodIndependence`,
  `Papers.arxiv_2112_05344.neighborhoodIndependence`: 1-hop neighborhood independence via
  `SimpleGraph.indepNum`.

## Main results

* `SleepingProtocol.seq_run`, `SleepingProtocol.seq_awakeRounds`,
  `SleepingProtocol.seq_awakeComplexity_le`: exact sequential composition semantics and
  subadditivity of worst-case awake complexity.
* `SleepingProtocol.onOptionPartition_run_some`,
  `SleepingProtocol.onOptionPartition_awakeRounds_some`,
  `SleepingProtocol.onOptionPartition_awakeRounds_none`: exact parallel execution on
  vertex-disjoint induced subgraphs with zero awake rounds on inactive vertices.
* `evalOLocal_eq`: recursive characterization of O-LOCAL evaluation along any acyclic orientation.
* `card_le_neighborhoodIndependence`: every independent subset of a vertex's 1-hop neighborhood
  has cardinality at most `neighborhoodIndependence G`.
-/

public section

namespace Papers.arxiv_2112_05344

open Cslib.Distributed.LocalGraph

/-! ### Deterministic Sleeping Model -/

/-- A deterministic synchronous broadcast protocol in the distributed sleeping model
(`arXiv:2112.05344`, Sections 1–2).

At round `r`, a vertex in state `s` is awake iff `isAwake r s = true`. While asleep, a vertex
neither sends nor receives messages and performs no internal computation (its state remains
unchanged). When awake, it broadcasts `send r s` to its neighbors, receives the multiset of
messages broadcast by its awake neighbors in round `r`, and updates its state via `recv`. -/
structure SleepingProtocol (I S M O : Type*) where
  /-- Initial local state from a node's local input. -/
  init : I → S
  /-- Awake schedule indicator at round `r` given current local state `s`. -/
  isAwake : ℕ → S → Bool
  /-- Message broadcast in round `r` when awake. -/
  send : ℕ → S → M
  /-- State transition in round `r` when awake, given own state and awake neighbor messages. -/
  recv : ℕ → S → Multiset M → S
  /-- Output extracted from a local state. -/
  output : S → O

namespace SleepingProtocol

section Exec

variable {V I S M O : Type*} (P : SleepingProtocol I S M O)
  (G : SimpleGraph V) [G.LocallyFinite]

/-- Local state of vertex `u` after `r` clock rounds of `P` on `G` with local inputs `x`. -/
@[expose] def state (x : V → I) : ℕ → V → S
  | 0, u => P.init (x u)
  | r + 1, u =>
    let s := state x r u
    if P.isAwake r s then
      P.recv r s
        (((G.neighborFinset u).filter fun w ↦ P.isAwake r (state x r w)).val.map
          fun w ↦ P.send r (state x r w))
    else
      s

/-- Output of vertex `u` after `r` clock rounds of `P` on `G` with local inputs `x`. -/
@[expose] def run (x : V → I) (r : ℕ) (u : V) : O :=
  P.output (P.state G x r u)

/-- Evaluating `P.run` at round `r` applies `P.output` to `P.state` at round `r`. -/
theorem run_eq_output_state (x : V → I) (r : ℕ) (u : V) :
    P.run G x r u = P.output (P.state G x r u) := by
  rfl

@[simp] theorem state_zero (x : V → I) (u : V) :
    P.state G x 0 u = P.init (x u) := rfl

/-- Step equation for `SleepingProtocol.state`. -/
theorem state_succ (x : V → I) (r : ℕ) (u : V) :
    P.state G x (r + 1) u =
      if P.isAwake r (P.state G x r u) then
        P.recv r (P.state G x r u)
          (((G.neighborFinset u).filter fun w ↦ P.isAwake r (P.state G x r w)).val.map
            fun w ↦ P.send r (P.state G x r w))
      else
        P.state G x r u := rfl

/-- When vertex `u` is asleep in round `r`, its local state is unchanged. -/
theorem state_succ_of_asleep (x : V → I) {r : ℕ} {u : V}
    (h : P.isAwake r (P.state G x r u) = false) :
    P.state G x (r + 1) u = P.state G x r u := by
  rw [state_succ, h]
  rfl

/-- Number of rounds in `{0, …, R - 1}` during which vertex `u` is awake. -/
def awakeRounds (x : V → I) (R : ℕ) (u : V) : ℕ :=
  ((Finset.range R).filter fun r ↦ P.isAwake r (P.state G x r u)).card

/-- Awake rounds in `0` clock rounds is `0`. -/
@[simp] theorem awakeRounds_zero (x : V → I) (u : V) :
    P.awakeRounds G x 0 u = 0 := by
  simp [awakeRounds]

/-- Step recurrence for `awakeRounds`. -/
theorem awakeRounds_succ (x : V → I) (R : ℕ) (u : V) :
    P.awakeRounds G x (R + 1) u =
      P.awakeRounds G x R u + if P.isAwake R (P.state G x R u) then 1 else 0 := by
  unfold awakeRounds
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [Finset.mem_filter, Finset.mem_range]
  · simp

/-- Per-vertex awake rounds never exceed the total number of clock rounds. -/
theorem awakeRounds_le_clock (x : V → I) (R : ℕ) (u : V) :
    P.awakeRounds G x R u ≤ R := by
  unfold awakeRounds
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Monotonicity of `awakeRounds` in the clock-round horizon `R`. -/
theorem awakeRounds_mono (x : V → I) {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) (u : V) :
    P.awakeRounds G x R₁ u ≤ P.awakeRounds G x R₂ u := by
  unfold awakeRounds
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- Bound `awakeRounds` by the cardinality of any finite superset of the rounds in which `u` is
awake. -/
theorem awakeRounds_le_card_of_subset (x : V → I) (R : ℕ) (u : V) {S : Finset ℕ}
    (hS : ∀ r < R, P.isAwake r (P.state G x r u) = true → r ∈ S) :
    P.awakeRounds G x R u ≤ S.card := by
  unfold awakeRounds
  refine Finset.card_le_card fun r hr ↦ ?_
  obtain ⟨hrR, haw⟩ := Finset.mem_filter.1 hr
  exact hS r (Finset.mem_range.1 hrR) haw

/-- Worst-case awake complexity over all vertices of a finite graph (`arXiv:2112.05344`, §2):
`max_{v ∈ V} w(v)`. -/
def awakeComplexity [Fintype V] (x : V → I) (R : ℕ) : ℕ :=
  Finset.univ.sup (P.awakeRounds G x R)

/-- Every vertex's awake rounds are bounded by the worst-case awake complexity. -/
theorem awakeRounds_le_awakeComplexity [Fintype V] (x : V → I) (R : ℕ) (u : V) :
    P.awakeRounds G x R u ≤ P.awakeComplexity G x R :=
  Finset.le_sup (Finset.mem_univ u)

/-- Characterization of upper bounds on `awakeComplexity`. -/
theorem awakeComplexity_le_iff [Fintype V] (x : V → I) (R B : ℕ) :
    P.awakeComplexity G x R ≤ B ↔ ∀ u : V, P.awakeRounds G x R u ≤ B := by
  simp [awakeComplexity]

/-- Worst-case awake complexity never exceeds the clock-round horizon. -/
theorem awakeComplexity_le_clock [Fintype V] (x : V → I) (R : ℕ) :
    P.awakeComplexity G x R ≤ R :=
  (P.awakeComplexity_le_iff G x R R).2 (P.awakeRounds_le_clock G x R)

/-- Awake complexity in `0` clock rounds is `0`. -/
@[simp] theorem awakeComplexity_zero [Fintype V] (x : V → I) :
    P.awakeComplexity G x 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact P.awakeComplexity_le_clock G x 0

end Exec

/-! ### Embedding of Standard `LOCAL` Broadcast Protocols -/

/-- Embed any always-awake `Cslib.Distributed.LocalGraph.BroadcastProtocol` into the sleeping
model by keeping every vertex awake in every round. -/
def ofBroadcast {I S M O : Type*} (P : BroadcastProtocol I S M O) :
    SleepingProtocol I S M O where
  init := P.init
  isAwake _ _ := true
  send := P.send
  recv := P.recv
  output := P.output

/-- `ofBroadcast P` has identical round-by-round states to `P`. -/
theorem ofBroadcast_state {V I S M O : Type*} (P : BroadcastProtocol I S M O)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (r : ℕ) (u : V) :
    (ofBroadcast P).state G x r u = P.state G x r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [state_succ, BroadcastProtocol.state_succ]
    change P.recv r ((ofBroadcast P).state G x r u)
        (((G.neighborFinset u).filter fun _ ↦ true).val.map fun w ↦
          P.send r ((ofBroadcast P).state G x r w)) = _
    have hfilt : (G.neighborFinset u).filter (fun _ ↦ true) = G.neighborFinset u := by
      ext w
      simp
    rw [hfilt, ih u]
    congr 1
    exact Multiset.map_congr rfl fun w _ ↦ by rw [ih w]

/-- `ofBroadcast P` produces identical outputs to `P`. -/
theorem ofBroadcast_run {V I S M O : Type*} (P : BroadcastProtocol I S M O)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (r : ℕ) (u : V) :
    (ofBroadcast P).run G x r u = P.run G x r u := by
  rw [run, ofBroadcast_state]
  rfl

/-- Every vertex is awake in all `R` rounds under `ofBroadcast P`. -/
theorem ofBroadcast_awakeRounds {V I S M O : Type*} (P : BroadcastProtocol I S M O)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (R : ℕ) (u : V) :
    (ofBroadcast P).awakeRounds G x R u = R := by
  simp [awakeRounds, ofBroadcast]

/-- An idle sleeping protocol that never wakes any vertex and outputs its input unchanged. -/
def idle (I : Type*) : SleepingProtocol I I PUnit I where
  init x := x
  isAwake _ _ := false
  send _ _ := PUnit.unit
  recv _ s _ := s
  output s := s

/-- `idle` leaves every vertex's state at its input in every round. -/
@[simp] theorem idle_state {V I : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (x : V → I) (r : ℕ) (u : V) :
    (idle I).state G x r u = x u := by
  induction r with
  | zero => rfl
  | succ r ih => rw [state_succ_of_asleep _ _ _ rfl, ih]

/-- `idle` outputs each vertex's input unchanged. -/
@[simp] theorem idle_run {V I : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (x : V → I) (r : ℕ) (u : V) :
    (idle I).run G x r u = x u :=
  idle_state G x r u

/-- `idle` incurs zero awake rounds. -/
@[simp] theorem idle_awakeRounds {V I : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (x : V → I) (R : ℕ) (u : V) :
    (idle I).awakeRounds G x R u = 0 := by
  simp [awakeRounds, idle]

/-! ### Output Mapping, Input Comapping, Input Preservation, and Sequential Composition -/

/-- Post-process the output of a `SleepingProtocol` by `g`. -/
def mapOutput {I S M O O' : Type*} (P : SleepingProtocol I S M O) (g : O → O') :
    SleepingProtocol I S M O' where
  init := P.init
  isAwake := P.isAwake
  send := P.send
  recv := P.recv
  output := g ∘ P.output

/-- `mapOutput` does not alter round-by-round states. -/
@[simp] theorem mapOutput_state {V I S M O O' : Type*} (P : SleepingProtocol I S M O)
    (g : O → O') (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (r : ℕ) (u : V) :
    (P.mapOutput g).state G x r u = P.state G x r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [state_succ, state_succ]
    change (if P.isAwake r ((P.mapOutput g).state G x r u) then
        P.recv r ((P.mapOutput g).state G x r u)
          (((G.neighborFinset u).filter fun w ↦
              P.isAwake r ((P.mapOutput g).state G x r w)).val.map
            fun w ↦ P.send r ((P.mapOutput g).state G x r w))
      else (P.mapOutput g).state G x r u) = _
    simp_rw [ih]

/-- `mapOutput` applies `g` to the protocol output. -/
@[simp] theorem mapOutput_run {V I S M O O' : Type*} (P : SleepingProtocol I S M O)
    (g : O → O') (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (r : ℕ) (u : V) :
    (P.mapOutput g).run G x r u = g (P.run G x r u) := by
  rw [run, mapOutput_state]
  rfl

/-- `mapOutput` preserves per-vertex awake rounds. -/
@[simp] theorem mapOutput_awakeRounds {V I S M O O' : Type*} (P : SleepingProtocol I S M O)
    (g : O → O') (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (R : ℕ) (u : V) :
    (P.mapOutput g).awakeRounds G x R u = P.awakeRounds G x R u := by
  unfold awakeRounds
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro _
  rw [mapOutput_state]
  rfl

/-- `mapOutput` preserves worst-case awake complexity. -/
@[simp] theorem mapOutput_awakeComplexity {V I S M O O' : Type*} [Fintype V]
    (P : SleepingProtocol I S M O) (g : O → O') (G : SimpleGraph V) [G.LocallyFinite]
    (x : V → I) (R : ℕ) :
    (P.mapOutput g).awakeComplexity G x R = P.awakeComplexity G x R := by
  unfold awakeComplexity
  congr 1
  funext u
  exact mapOutput_awakeRounds P g G x R u

/-- Pre-process the input of a `SleepingProtocol` by `f`. -/
def comapInput {I I' S M O : Type*} (P : SleepingProtocol I S M O) (f : I' → I) :
    SleepingProtocol I' S M O where
  init := P.init ∘ f
  isAwake := P.isAwake
  send := P.send
  recv := P.recv
  output := P.output

/-- `comapInput` executes identically to `P` on `f ∘ x`. -/
@[simp] theorem comapInput_state {V I I' S M O : Type*} (P : SleepingProtocol I S M O)
    (f : I' → I) (G : SimpleGraph V) [G.LocallyFinite] (x : V → I') (r : ℕ) (u : V) :
    (P.comapInput f).state G x r u = P.state G (f ∘ x) r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [state_succ, state_succ]
    change (if P.isAwake r ((P.comapInput f).state G x r u) then
        P.recv r ((P.comapInput f).state G x r u)
          (((G.neighborFinset u).filter fun w ↦
              P.isAwake r ((P.comapInput f).state G x r w)).val.map
            fun w ↦ P.send r ((P.comapInput f).state G x r w))
      else (P.comapInput f).state G x r u) = _
    simp_rw [ih]

/-- `comapInput` yields `P.run G (f ∘ x)`. -/
@[simp] theorem comapInput_run {V I I' S M O : Type*} (P : SleepingProtocol I S M O)
    (f : I' → I) (G : SimpleGraph V) [G.LocallyFinite] (x : V → I') (r : ℕ) (u : V) :
    (P.comapInput f).run G x r u = P.run G (f ∘ x) r u := by
  rw [run, comapInput_state]
  rfl

/-- `comapInput` preserves per-vertex awake rounds. -/
@[simp] theorem comapInput_awakeRounds {V I I' S M O : Type*} (P : SleepingProtocol I S M O)
    (f : I' → I) (G : SimpleGraph V) [G.LocallyFinite] (x : V → I') (R : ℕ) (u : V) :
    (P.comapInput f).awakeRounds G x R u = P.awakeRounds G (f ∘ x) R u := by
  unfold awakeRounds
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro _
  rw [comapInput_state]
  rfl

/-- `comapInput` preserves worst-case awake complexity. -/
@[simp] theorem comapInput_awakeComplexity {V I I' S M O : Type*} [Fintype V]
    (P : SleepingProtocol I S M O) (f : I' → I) (G : SimpleGraph V) [G.LocallyFinite]
    (x : V → I') (R : ℕ) :
    (P.comapInput f).awakeComplexity G x R = P.awakeComplexity G (f ∘ x) R := by
  unfold awakeComplexity
  congr 1
  funext u
  exact comapInput_awakeRounds P f G x R u

/-- Carry the initial vertex input alongside a protocol's execution and output. -/
def keepInput {I S M O : Type*} (P : SleepingProtocol I S M O) :
    SleepingProtocol I (I × S) M (I × O) where
  init x := (x, P.init x)
  isAwake r p := P.isAwake r p.2
  send r p := P.send r p.2
  recv r p ms := (p.1, P.recv r p.2 ms)
  output p := (p.1, P.output p.2)

/-- Round-by-round state of `keepInput P`. -/
@[simp] theorem keepInput_state {V I S M O : Type*} (P : SleepingProtocol I S M O)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (r : ℕ) (u : V) :
    (P.keepInput).state G x r u = (x u, P.state G x r u) := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [state_succ, state_succ, ih u]
    change (if P.isAwake r (P.state G x r u) then
        (x u, P.recv r (P.state G x r u)
          (((G.neighborFinset u).filter fun w ↦
              P.isAwake r ((P.keepInput).state G x r w).2).val.map
            fun w ↦ P.send r ((P.keepInput).state G x r w).2))
      else (x u, P.state G x r u)) = _
    simp_rw [ih]
    split_ifs <;> rfl

/-- Output of `keepInput P` pairs the input with `P`'s output. -/
@[simp] theorem keepInput_run {V I S M O : Type*} (P : SleepingProtocol I S M O)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (r : ℕ) (u : V) :
    (P.keepInput).run G x r u = (x u, P.run G x r u) := by
  rw [run, keepInput_state]
  rfl

/-- `keepInput` preserves per-vertex awake rounds. -/
@[simp] theorem keepInput_awakeRounds {V I S M O : Type*} (P : SleepingProtocol I S M O)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (R : ℕ) (u : V) :
    (P.keepInput).awakeRounds G x R u = P.awakeRounds G x R u := by
  unfold awakeRounds
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro _
  rw [keepInput_state]
  rfl

/-- `keepInput` preserves worst-case awake complexity. -/
@[simp] theorem keepInput_awakeComplexity {V I S M O : Type*} [Fintype V]
    (P : SleepingProtocol I S M O) (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (R : ℕ) :
    (P.keepInput).awakeComplexity G x R = P.awakeComplexity G x R := by
  unfold awakeComplexity
  congr 1
  funext u
  exact keepInput_awakeRounds P G x R u

section Seq

variable {V I S₁ M₁ O₁ S₂ M₂ O₂ : Type*}

/-- Sequential composition of sleeping protocols: execute `A` for `t` clock rounds, then execute
`B` starting from `A`'s round-`t` outputs without introducing spurious wakeups. -/
def seq (A : SleepingProtocol I S₁ M₁ O₁) (t : ℕ)
    (B : SleepingProtocol O₁ S₂ M₂ O₂) :
    SleepingProtocol I (S₁ × S₂) (M₁ ⊕ M₂) O₂ where
  init x :=
    let s₁ := A.init x
    (s₁, B.init (A.output s₁))
  isAwake k p := if k < t then A.isAwake k p.1 else B.isAwake (k - t) p.2
  send k p := if k < t then Sum.inl (A.send k p.1) else Sum.inr (B.send (k - t) p.2)
  recv k p ms :=
    if k < t then
      let s₁' := A.recv k p.1 (ms.filterMap Sum.getLeft?)
      (s₁', B.init (A.output s₁'))
    else
      (p.1, B.recv (k - t) p.2 (ms.filterMap Sum.getRight?))
  output p := B.output p.2

private theorem filterMap_getLeft_map_inl {α β γ : Type*} (s : Multiset α) (f : α → β) :
    (s.map fun a ↦ (Sum.inl (f a) : β ⊕ γ)).filterMap Sum.getLeft? = s.map f :=
  (Multiset.filterMap_map _ _ s).trans (congrFun (Multiset.filterMap_eq_map f) s)

private theorem filterMap_getRight_map_inr {α β γ : Type*} (s : Multiset α) (f : α → γ) :
    (s.map fun a ↦ (Sum.inr (f a) : β ⊕ γ)).filterMap Sum.getRight? = s.map f :=
  (Multiset.filterMap_map _ _ s).trans (congrFun (Multiset.filterMap_eq_map f) s)

private theorem seq_state_le (A : SleepingProtocol I S₁ M₁ O₁) {t : ℕ}
    (B : SleepingProtocol O₁ S₂ M₂ O₂) (G : SimpleGraph V) [G.LocallyFinite] (x : V → I)
    {s : ℕ} (hs : s ≤ t) (u : V) :
    (A.seq t B).state G x s u =
      (A.state G x s u, B.init (A.output (A.state G x s u))) := by
  induction s generalizing u with
  | zero => rfl
  | succ s ih =>
    have hlt : s < t := by omega
    have h_ih : ∀ w, (A.seq t B).state G x s w =
        (A.state G x s w, B.init (A.output (A.state G x s w))) := fun w ↦ ih (by omega) w
    rw [state_succ, state_succ, h_ih u]
    have h_awake : ∀ w, (A.seq t B).isAwake s ((A.seq t B).state G x s w) =
        A.isAwake s (A.state G x s w) := fun w ↦ by
      rw [h_ih w]
      simp [seq, hlt]
    change (if (if s < t then A.isAwake s (A.state G x s u) else _) then
        if s < t then
          let s₁' := A.recv s (A.state G x s u)
            ((((G.neighborFinset u).filter fun w ↦
                (A.seq t B).isAwake s ((A.seq t B).state G x s w)).val.map
              fun w ↦ (A.seq t B).send s ((A.seq t B).state G x s w)).filterMap Sum.getLeft?)
          (s₁', B.init (A.output s₁'))
        else _
      else (A.state G x s u, B.init (A.output (A.state G x s u)))) = _
    simp only [hlt, ↓reduceIte]
    have hfilt : (G.neighborFinset u).filter (fun w ↦
        (A.seq t B).isAwake s ((A.seq t B).state G x s w)) =
        (G.neighborFinset u).filter (fun w ↦ A.isAwake s (A.state G x s w)) := by
      ext w
      simp [h_awake w]
    have hsend : (fun w ↦ (A.seq t B).send s ((A.seq t B).state G x s w)) =
        fun w ↦ (Sum.inl (A.send s (A.state G x s w)) : M₁ ⊕ M₂) := by
      funext w
      rw [h_ih w]
      simp [seq, hlt]
    rw [hfilt, hsend, filterMap_getLeft_map_inl]
    split_ifs <;> rfl

private theorem seq_state_add (A : SleepingProtocol I S₁ M₁ O₁) (t : ℕ)
    (B : SleepingProtocol O₁ S₂ M₂ O₂) (G : SimpleGraph V) [G.LocallyFinite] (x : V → I)
    (r : ℕ) (u : V) :
    (A.seq t B).state G x (t + r) u =
      (A.state G x t u, B.state G (A.run G x t) r u) := by
  induction r generalizing u with
  | zero =>
    rw [Nat.add_zero, seq_state_le A B G x le_rfl u]
    rfl
  | succ r ih =>
    have hlt : ¬ t + r < t := by omega
    rw [← Nat.add_assoc, state_succ, state_succ, ih u]
    have h_awake : ∀ w, (A.seq t B).isAwake (t + r) ((A.seq t B).state G x (t + r) w) =
        B.isAwake r (B.state G (A.run G x t) r w) := fun w ↦ by
      rw [ih w]
      simp [seq, hlt]
    change (if (if t + r < t then _ else B.isAwake (t + r - t) (B.state G (A.run G x t) r u)) then
        if t + r < t then _
        else
          (A.state G x t u, B.recv (t + r - t) (B.state G (A.run G x t) r u)
            ((((G.neighborFinset u).filter fun w ↦
                (A.seq t B).isAwake (t + r) ((A.seq t B).state G x (t + r) w)).val.map
              fun w ↦ (A.seq t B).send (t + r) ((A.seq t B).state G x (t + r) w)).filterMap
              Sum.getRight?))
      else (A.state G x t u, B.state G (A.run G x t) r u)) = _
    simp only [hlt, ↓reduceIte, Nat.add_sub_cancel_left]
    have hfilt : (G.neighborFinset u).filter (fun w ↦
        (A.seq t B).isAwake (t + r) ((A.seq t B).state G x (t + r) w)) =
        (G.neighborFinset u).filter (fun w ↦ B.isAwake r (B.state G (A.run G x t) r w)) := by
      ext w
      simp [h_awake w]
    have hsend : (fun w ↦ (A.seq t B).send (t + r) ((A.seq t B).state G x (t + r) w)) =
        fun w ↦ (Sum.inr (B.send r (B.state G (A.run G x t) r w)) : M₁ ⊕ M₂) := by
      funext w
      rw [ih w]
      simp [seq, hlt]
    rw [hfilt, hsend, filterMap_getRight_map_inr]
    split_ifs <;> rfl

/-- Running `A.seq t B` for `t + r` clock rounds yields `B.run G (A.run G x t) r`. -/
theorem seq_run (A : SleepingProtocol I S₁ M₁ O₁) (t : ℕ)
    (B : SleepingProtocol O₁ S₂ M₂ O₂) (G : SimpleGraph V) [G.LocallyFinite] (x : V → I)
    (r : ℕ) (u : V) :
    (A.seq t B).run G x (t + r) u = B.run G (A.run G x t) r u := by
  rw [run, seq_state_add]
  rfl

/-- Per-vertex awake rounds are strictly additive across sequential composition `A.seq t B`. -/
theorem seq_awakeRounds (A : SleepingProtocol I S₁ M₁ O₁) (t : ℕ)
    (B : SleepingProtocol O₁ S₂ M₂ O₂) (G : SimpleGraph V) [G.LocallyFinite] (x : V → I)
    (r : ℕ) (u : V) :
    (A.seq t B).awakeRounds G x (t + r) u =
      A.awakeRounds G x t u + B.awakeRounds G (A.run G x t) r u := by
  induction r with
  | zero =>
    rw [Nat.add_zero, awakeRounds_zero, Nat.add_zero]
    unfold awakeRounds
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro hk
    rw [seq_state_le A B G x (Nat.le_of_lt hk) u]
    simp [seq, hk]
  | succ r ih =>
    rw [← Nat.add_assoc, awakeRounds_succ, awakeRounds_succ, ih, Nat.add_assoc]
    congr 1
    rw [seq_state_add]
    have hlt : ¬ t + r < t := by omega
    simp [seq, hlt]

/-- Worst-case awake complexity is subadditive across sequential composition. -/
theorem seq_awakeComplexity_le [Fintype V] (A : SleepingProtocol I S₁ M₁ O₁) (t : ℕ)
    (B : SleepingProtocol O₁ S₂ M₂ O₂) (G : SimpleGraph V) [G.LocallyFinite] (x : V → I)
    (r : ℕ) :
    (A.seq t B).awakeComplexity G x (t + r) ≤
      A.awakeComplexity G x t + B.awakeComplexity G (A.run G x t) r := by
  rw [awakeComplexity_le_iff]
  intro u
  rw [seq_awakeRounds]
  exact Nat.add_le_add (A.awakeRounds_le_awakeComplexity G x t u)
    (B.awakeRounds_le_awakeComplexity G (A.run G x t) r u)

end Seq

/-! ### Parallel Execution on Vertex-Disjoint Induced Subgraphs -/

section Partition

variable {V C I S M O : Type*} [DecidableEq C]

/-- Run protocol `P` independently in parallel on each vertex class `{v | tag v = some c}`, while
vertices with `tag v = none` remain permanently asleep (zero awake rounds). -/
def onOptionPartition (P : SleepingProtocol I S M O) :
    SleepingProtocol (Option C × I) (Option C × S) (Option C × M) (Option C × O) where
  init p := (p.1, P.init p.2)
  isAwake r p :=
    match p.1 with
    | none => false
    | some _ => P.isAwake r p.2
  send r p := (p.1, P.send r p.2)
  recv r p ms :=
    match p.1 with
    | none => p
    | some c =>
      (some c, P.recv r p.2 (ms.filterMap fun m ↦ if m.1 = some c then some m.2 else none))
  output p := (p.1, P.output p.2)

/-- Under `onOptionPartition`, inactive vertices (`tag u = none`) never wake up and never change
state. -/
theorem onOptionPartition_state_none (P : SleepingProtocol I S M O)
    (G : SimpleGraph V) [G.LocallyFinite] (tag : V → Option C) (x : V → I)
    (r : ℕ) {u : V} (hu : tag u = none) :
    (P.onOptionPartition (C := C)).state G (fun w ↦ (tag w, x w)) r u = (none, P.init (x u)) := by
  induction r with
  | zero => simp [state_zero, onOptionPartition, hu]
  | succ r ih =>
    rw [state_succ_of_asleep]
    · exact ih
    · rw [ih]
      rfl

/-- Inactive vertices (`tag u = none`) incur zero awake rounds under `onOptionPartition`. -/
theorem onOptionPartition_awakeRounds_none (P : SleepingProtocol I S M O)
    (G : SimpleGraph V) [G.LocallyFinite] (tag : V → Option C) (x : V → I)
    (R : ℕ) {u : V} (hu : tag u = none) :
    (P.onOptionPartition (C := C)).awakeRounds G (fun w ↦ (tag w, x w)) R u = 0 := by
  unfold awakeRounds
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _
  rw [onOptionPartition_state_none P G tag x r hu]
  simp [onOptionPartition]

private theorem multiset_filterMap_ite_eq_map_filter {α β : Type*} (s : Multiset α)
    (p : α → Prop) [DecidablePred p] (f : α → β) :
    s.filterMap (fun a ↦ if p a then some (f a) else none) = (s.filter p).map f := by
  induction s using Quotient.inductionOn with
  | _ l =>
    change Multiset.ofList (l.filterMap (fun a ↦ if p a then some (f a) else none)) =
      Multiset.ofList ((l.filter (fun a ↦ decide (p a))).map f)
    congr 1
    induction l with
    | nil => rfl
    | cons a t ih =>
      by_cases hp : p a
      · simp [hp, ih]
      · simp [hp, ih]

/-- Under `onOptionPartition`, the first state component is always `tag u`. -/
theorem onOptionPartition_state_fst (P : SleepingProtocol I S M O)
    (G : SimpleGraph V) [G.LocallyFinite] (tag : V → Option C) (x : V → I)
    (r : ℕ) (u : V) :
    ((P.onOptionPartition (C := C)).state G (fun w ↦ (tag w, x w)) r u).1 = tag u := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [state_succ]
    set st := (P.onOptionPartition (C := C)).state G (fun w ↦ (tag w, x w)) r u
    split_ifs with haw
    · cases htag : st.1 with
      | none =>
        have : (P.onOptionPartition (C := C)).isAwake r st = false := by
          change (match st.1 with | none => false | some _ => P.isAwake r st.2) = false
          rw [htag]
        rw [this] at haw
        exact Bool.noConfusion haw
      | some c =>
        have hrec : ∀ ms : Multiset (Option C × M),
            ((P.onOptionPartition (C := C)).recv r st ms).1 = some c := fun ms ↦ by
          change (match st.1 with
            | none => st
            | some c' => (some c', P.recv r st.2
                (ms.filterMap fun (m : Option C × M) ↦
                  if m.1 = some c' then some m.2 else none))).1 = some c
          rw [htag]
        rw [hrec, ← htag, ih]
    · exact ih

/-- On each active part `{w | tag w = some c}`, `onOptionPartition P` executes identically to `P`
on the induced subgraph `G.induce {w | tag w = some c}`. -/
theorem onOptionPartition_state_some (P : SleepingProtocol I S M O)
    (G : SimpleGraph V) [G.LocallyFinite] (tag : V → Option C) (x : V → I)
    (c : C) [(G.induce {w : V | tag w = some c}).LocallyFinite]
    (r : ℕ) (u : {w : V | tag w = some c}) :
    (P.onOptionPartition (C := C)).state G (fun w ↦ (tag w, x w)) r u.1 =
      (some c, P.state (G.induce {w : V | tag w = some c}) (fun w ↦ x w.1) r u) := by
  classical
  let H := G.induce {w : V | tag w = some c}
  induction r generalizing u with
  | zero =>
    change (tag u.1, P.init (x u.1)) = (some c, P.init (x u.1))
    rw [u.2]
  | succ r ih =>
    rw [state_succ, state_succ, ih u]
    change (if P.isAwake r (P.state H (fun w ↦ x w.1) r u) then
        (some c, P.recv r (P.state H (fun w ↦ x w.1) r u)
          ((((G.neighborFinset u.1).filter fun w ↦
              (P.onOptionPartition (C := C)).isAwake r
                ((P.onOptionPartition (C := C)).state G (fun w ↦ (tag w, x w)) r w)).val.map
            fun w ↦ (P.onOptionPartition (C := C)).send r
              ((P.onOptionPartition (C := C)).state G (fun w ↦ (tag w, x w)) r w)).filterMap
            fun m ↦ if m.1 = some c then some m.2 else none))
      else (some c, P.state H (fun w ↦ x w.1) r u)) = _
    split_ifs with haw
    · congr 2
      rw [Multiset.filterMap_map]
      let A := (G.neighborFinset u.1).filter fun w ↦
        (P.onOptionPartition (C := C)).isAwake r
          ((P.onOptionPartition (C := C)).state G (fun w ↦ (tag w, x w)) r w)
      let B := (H.neighborFinset u).filter fun w ↦
        P.isAwake r (P.state H (fun w ↦ x w.1) r w)
      have hfn : ((fun m : Option C × M ↦ if m.1 = some c then some m.2 else none) ∘
          fun w ↦ (P.onOptionPartition (C := C)).send r
            ((P.onOptionPartition (C := C)).state G (fun w ↦ (tag w, x w)) r w)) =
          fun w ↦ if tag w = some c then
            some (P.send r ((P.onOptionPartition (C := C)).state G (fun w ↦ (tag w, x w)) r w).2)
          else none := by
        funext w
        simp only [Function.comp_apply]
        have hfst : ((P.onOptionPartition (C := C)).send r
            ((P.onOptionPartition (C := C)).state G (fun w ↦ (tag w, x w)) r w)).1 = tag w :=
          onOptionPartition_state_fst P G tag x r w
        rw [hfst]
        by_cases h : tag w = some c
        · simp [h, onOptionPartition]
        · simp [h]
      change Multiset.filterMap _ A.val = _
      rw [hfn, multiset_filterMap_ite_eq_map_filter, ← Finset.filter_val]
      have hSub : (A.filter fun w ↦ tag w = some c) = B.map (Function.Embedding.subtype _) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.subtype_apply,
          SimpleGraph.mem_neighborFinset, A, B, H]
        constructor
        · rintro ⟨⟨hadj, hw_aw⟩, hw_tag⟩
          refine ⟨⟨w, hw_tag⟩, ⟨hadj, ?_⟩, rfl⟩
          rw [ih ⟨w, hw_tag⟩] at hw_aw
          exact hw_aw
        · rintro ⟨⟨w', hw'_tag⟩, ⟨hadj, hw'_aw⟩, rfl⟩
          refine ⟨⟨hadj, ?_⟩, hw'_tag⟩
          rw [ih ⟨w', hw'_tag⟩]
          exact hw'_aw
      rw [hSub, Finset.map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun w _ ↦ by
        change P.send r ((P.onOptionPartition (C := C)).state G (fun w ↦ (tag w, x w)) r w.1).2 = _
        rw [ih w]
    · rfl

/-- Output of `onOptionPartition P` on an active vertex matches `P.run` on its induced component. -/
theorem onOptionPartition_run_some (P : SleepingProtocol I S M O)
    (G : SimpleGraph V) [G.LocallyFinite] (tag : V → Option C) (x : V → I)
    (c : C) [(G.induce {w : V | tag w = some c}).LocallyFinite]
    (r : ℕ) (u : {w : V | tag w = some c}) :
    (P.onOptionPartition (C := C)).run G (fun w ↦ (tag w, x w)) r u.1 =
      (some c, P.run (G.induce {w : V | tag w = some c}) (fun w ↦ x w.1) r u) := by
  rw [run, onOptionPartition_state_some]
  rfl

/-- Awake rounds of an active vertex under `onOptionPartition P` equal its awake rounds in its
induced component. -/
theorem onOptionPartition_awakeRounds_some (P : SleepingProtocol I S M O)
    (G : SimpleGraph V) [G.LocallyFinite] (tag : V → Option C) (x : V → I)
    (c : C) [(G.induce {w : V | tag w = some c}).LocallyFinite]
    (R : ℕ) (u : {w : V | tag w = some c}) :
    (P.onOptionPartition (C := C)).awakeRounds G (fun w ↦ (tag w, x w)) R u.1 =
      P.awakeRounds (G.induce {w : V | tag w = some c}) (fun w ↦ x w.1) R u := by
  unfold awakeRounds
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro _
  rw [onOptionPartition_state_some]
  rfl

end Partition

end SleepingProtocol

/-! ### Acyclic Orientations and the O-LOCAL Problem Class -/

section OLocal

/-- An acyclic orientation of a simple graph `G`: a directed graph `toDigraph` orienting each edge
of `G` in exactly one direction with no directed cycles. If `toDigraph.Adj u v`, then `u` is a
parent of `v`. -/
@[ext] structure AcyclicOrientation {V : Type*} (G : SimpleGraph V) where
  /-- Underlying directed graph (edges directed from parent to child). -/
  toDigraph : Digraph V
  /-- Every undirected edge of `G` is oriented in at least one direction, and every arc is an edge
  of `G`. -/
  adj_iff_or_rev : ∀ {u v : V}, G.Adj u v ↔ toDigraph.Adj u v ∨ toDigraph.Adj v u
  /-- No edge is oriented in both directions. -/
  not_adj_symm : ∀ {u v : V}, toDigraph.Adj u v → ¬ toDigraph.Adj v u
  /-- Acyclicity: no vertex can reach itself by a nonempty directed walk. -/
  acyclic : ∀ v : V, ¬ Relation.TransGen toDigraph.Adj v v

/-- Every arc of an acyclic orientation is an undirected edge of `G`. -/
theorem AcyclicOrientation.adj_of_toDigraph_adj {V : Type*} {G : SimpleGraph V}
    (ρ : AcyclicOrientation G) {u v : V} (h : ρ.toDigraph.Adj u v) : G.Adj u v :=
  ρ.adj_iff_or_rev.2 (Or.inl h)

/-- Well-foundedness of the parent relation of an acyclic orientation on a finite graph. -/
theorem acyclicOrientation_wf {V : Type*} [Finite V] {G : SimpleGraph V}
    (ρ : AcyclicOrientation G) : WellFounded ρ.toDigraph.Adj := by
  refine Subrelation.wf (r := Relation.TransGen ρ.toDigraph.Adj)
    (fun h ↦ Relation.TransGen.single h) ?_
  have : Std.Irrefl (Relation.TransGen ρ.toDigraph.Adj) := ⟨ρ.acyclic⟩
  have : IsTrans V (Relation.TransGen ρ.toDigraph.Adj) := ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
  exact Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen ρ.toDigraph.Adj)

/-- Evaluate an O-LOCAL decision rule `decide : I → Multiset O → O` along an acyclic orientation
`ρ` of a finite simple graph `G`: each vertex awaits the decisions of all its `ρ`-parents
(`ρ.toDigraph.Adj u v`) and then computes its own decision internally. -/
noncomputable def evalOLocal {V I O : Type*} [Fintype V] {G : SimpleGraph V}
    (decide : I → Multiset O → O) (ρ : AcyclicOrientation G) (x : V → I) : V → O := by
  classical
  exact (acyclicOrientation_wf ρ).fix fun v ih ↦
    let parents : Finset V := Finset.univ.filter fun u ↦ ρ.toDigraph.Adj u v
    decide (x v) (parents.attach.val.map fun u ↦
      ih u.1 ((Finset.mem_filter (s := Finset.univ) (p := fun w ↦ ρ.toDigraph.Adj w v)).1 u.2).2)

private theorem multiset_map_attach_val {α β : Type*} (s : Finset α) (f : α → β) :
    s.attach.val.map (fun u ↦ f u.1) = s.val.map f := by
  change (s.attach.val.map (f ∘ Subtype.val)) = s.val.map f
  rw [← Multiset.map_map, Finset.attach_val, Multiset.attach_map_val]

/-- Fixed-point characterization of `evalOLocal`: each vertex applies `decide` to its own input
and the multiset of its `ρ`-parents' outputs. -/
theorem evalOLocal_eq {V I O : Type*} [Fintype V] {G : SimpleGraph V}
    (decide : I → Multiset O → O) (ρ : AcyclicOrientation G) (x : V → I)
    [DecidableRel ρ.toDigraph.Adj] (v : V) :
    evalOLocal decide ρ x v =
      decide (x v) ((Finset.univ.filter fun u ↦ ρ.toDigraph.Adj u v).val.map
        (evalOLocal decide ρ x)) := by
  classical
  have hfix : evalOLocal decide ρ x v =
      decide (x v) (((@Finset.filter V (fun u ↦ ρ.toDigraph.Adj u v)
        (Classical.decPred _) Finset.univ).attach.val).map
          fun u ↦ evalOLocal decide ρ x u.1) := by
    conv_lhs => unfold evalOLocal
    rw [WellFounded.fix_eq]
    rfl
  rw [hfix, multiset_map_attach_val]
  have hfin : @Finset.filter V (fun u ↦ ρ.toDigraph.Adj u v) (Classical.decPred _) Finset.univ =
      Finset.univ.filter fun u ↦ ρ.toDigraph.Adj u v := by
    ext u
    simp
  rw [hfin]

/-- Uniqueness of solutions satisfying the O-LOCAL fixed-point equation along `ρ`. -/
theorem eq_evalOLocal_of_eq {V I O : Type*} [Fintype V] {G : SimpleGraph V}
    (decide : I → Multiset O → O) (ρ : AcyclicOrientation G) (x : V → I)
    [DecidableRel ρ.toDigraph.Adj] {f : V → O}
    (hf : ∀ v, f v = decide (x v)
      ((Finset.univ.filter fun u ↦ ρ.toDigraph.Adj u v).val.map f)) :
    f = evalOLocal decide ρ x := by
  funext v
  refine (acyclicOrientation_wf ρ).induction (C := fun w ↦ f w = evalOLocal decide ρ x w) v
    fun w ih ↦ ?_
  rw [hf w, evalOLocal_eq]
  congr 1
  exact Multiset.map_congr rfl fun u hu ↦ ih u (Finset.mem_filter.1 hu).2

/-- The acyclic orientation induced by a proper vertex coloring `c : V → ℕ`, directing edges from
smaller color (parent) to larger color (child). -/
def orientationOfProperColoring {V : Type*} (G : SimpleGraph V) (c : V → ℕ)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) : AcyclicOrientation G where
  toDigraph := ⟨fun u v ↦ G.Adj u v ∧ c u < c v⟩
  adj_iff_or_rev := by
    intro u v
    constructor
    · intro huv
      rcases lt_or_gt_of_ne (hc u v huv) with h | h
      · exact Or.inl ⟨huv, h⟩
      · exact Or.inr ⟨huv.symm, h⟩
    · rintro (⟨huv, _⟩ | ⟨hvu, _⟩)
      · exact huv
      · exact hvu.symm
  not_adj_symm := fun h₁ h₂ ↦ lt_asymm h₁.2 h₂.2
  acyclic := by
    intro v h
    have hlt : ∀ {a b}, Relation.TransGen (fun u w ↦ G.Adj u w ∧ c u < c w) a b → c a < c b := by
      intro a b hab
      induction hab with
      | single h => exact h.2
      | tail _ hbc ih => exact lt_trans ih hbc.2
    exact lt_irrefl (c v) (hlt h)

/-- Characterization of edges in `orientationOfProperColoring`. -/
theorem orientationOfProperColoring_adj_iff {V : Type*} (G : SimpleGraph V) (c : V → ℕ)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (u v : V) :
    (orientationOfProperColoring G c hc).toDigraph.Adj u v ↔ G.Adj u v ∧ c u < c v :=
  Iff.rfl

/-- Evaluation equation of `evalOLocal` on `orientationOfProperColoring`. -/
theorem evalOLocal_orientationOfProperColoring {V I O : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (decide : I → Multiset O → O)
    (c : V → ℕ) (hc : ∀ u v, G.Adj u v → c u ≠ c v) (x : V → I) (v : V) :
    evalOLocal decide (orientationOfProperColoring G c hc) x v =
      decide (x v) (((G.neighborFinset v).filter fun u ↦ c u < c v).val.map
        (evalOLocal decide (orientationOfProperColoring G c hc) x)) := by
  classical
  rw [evalOLocal_eq]
  congr 1
  have hfin : (Finset.univ.filter fun u ↦
      (orientationOfProperColoring G c hc).toDigraph.Adj u v) =
      ((G.neighborFinset v).filter fun u ↦ c u < c v) := by
    ext u
    simp [orientationOfProperColoring_adj_iff, G.adj_comm]
  rw [hfin]

/-- An **O-LOCAL** distributed graph problem (`arXiv:2112.05344`, Abstract fn. 1, §§1–2): a graph
problem with validity predicate `Valid` and local parent-decision rule `decide` such that
evaluating `decide` along any acyclic orientation yields a valid solution. -/
structure OLocalProblem.{u} (I O : Type*) where
  /-- Validity predicate for a solution `f : V → O` on graph `G` with local inputs `x : V → I`. -/
  Valid : ∀ {V : Type u} [Fintype V], SimpleGraph V → (V → I) → (V → O) → Prop
  /-- Local decision rule mapping a vertex's input and its parents' decisions to its own. -/
  decide : I → Multiset O → O
  /-- For every finite simple graph and acyclic orientation, `evalOLocal` produces a valid
  solution. -/
  valid_eval : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
    (ρ : AcyclicOrientation G) (x : V → I),
    Valid G x (evalOLocal decide ρ x)

/-- A **hereditary** O-LOCAL problem: any solution `f` that is already valid on `G` restricted to
`V \ S` extends to a valid solution on `G` by keeping `f` fixed on `V \ S` and evaluating `decide`
inside `S` along any acyclic orientation of `G[S]` (with `V \ S` treated as parents of `S`).
Proper `(Δ + 1)`-coloring is hereditary; Maximal Independent Set is not (Section 5). -/
structure HereditaryOLocalProblem.{u} (I O : Type*) extends OLocalProblem.{u} I O where
  /-- Extending a valid pre-update solution on `V \ S` by evaluating `decide` inside `S` yields
  a valid solution on the updated graph `G`. -/
  valid_extend :
    ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G_old G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V) (x : V → I) (f_old f : V → O),
      (∀ u ∉ S, ∀ v, G.Adj u v ↔ G_old.Adj u v) →
      Valid G_old x f_old →
      (∀ u ∉ S, f u = f_old u) →
      ∀ (ρS : AcyclicOrientation (G.induce {v : V | v ∈ S}))
        [DecidableRel ρS.toDigraph.Adj],
      (∀ (v : V) (hv : v ∈ S),
        f v = decide (x v)
          (((G.neighborFinset v).filter fun u ↦
              u ∉ S ∨ ∃ hu : u ∈ S, ρS.toDigraph.Adj ⟨u, hu⟩ ⟨v, hv⟩).val.map f)) →
      Valid G x f

/-- **Maximal Independent Set (MIS)** as a canonical O-LOCAL problem (`arXiv:2112.05344`, §2):
a vertex joins the independent set iff none of its parents joined. -/
def misOLocalProblem.{u} : OLocalProblem.{u} PUnit Bool where
  Valid G _ f := Maximal G.IsIndepSet {v | f v = true}
  decide _ ms := !decide (true ∈ ms)
  valid_eval G ρ x := by
    classical
    refine ⟨?_, ?_⟩
    · intro u hu v hv hne hadj
      simp only [Set.mem_ofPred_eq] at hu hv
      have hor := (ρ.adj_iff_or_rev).1 hadj
      rcases hor with huv | hvu
      · have hv_eq := evalOLocal_eq (fun (_ : PUnit) (ms : Multiset Bool) ↦ !decide (true ∈ ms))
          ρ x v
        have hmem : true ∈ (Finset.univ.filter fun w ↦ ρ.toDigraph.Adj w v).val.map
            (evalOLocal (fun (_ : PUnit) (ms : Multiset Bool) ↦ !decide (true ∈ ms)) ρ x) :=
          Multiset.mem_map.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, huv⟩, hu⟩
        rw [hv_eq, decide_eq_true hmem] at hv
        exact Bool.noConfusion hv
      · have hu_eq := evalOLocal_eq (fun (_ : PUnit) (ms : Multiset Bool) ↦ !decide (true ∈ ms))
          ρ x u
        have hmem : true ∈ (Finset.univ.filter fun w ↦ ρ.toDigraph.Adj w u).val.map
            (evalOLocal (fun (_ : PUnit) (ms : Multiset Bool) ↦ !decide (true ∈ ms)) ρ x) :=
          Multiset.mem_map.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hvu⟩, hv⟩
        rw [hu_eq, decide_eq_true hmem] at hu
        exact Bool.noConfusion hu
    · intro T hT hsub v hvT
      by_contra hv_not
      have hfv : evalOLocal (fun (_ : PUnit) (ms : Multiset Bool) ↦ !decide (true ∈ ms)) ρ x v =
          false := by
        cases h : evalOLocal (fun (_ : PUnit) (ms : Multiset Bool) ↦ !decide (true ∈ ms)) ρ x v
        · rfl
        · exact absurd h hv_not
      have hv_eq := evalOLocal_eq (fun (_ : PUnit) (ms : Multiset Bool) ↦ !decide (true ∈ ms))
        ρ x v
      rw [hfv] at hv_eq
      have htrue : true ∈ (Finset.univ.filter fun w ↦ ρ.toDigraph.Adj w v).val.map
          (evalOLocal (fun (_ : PUnit) (ms : Multiset Bool) ↦ !decide (true ∈ ms)) ρ x) := by
        by_contra hnt
        rw [decide_eq_false hnt] at hv_eq
        exact Bool.noConfusion hv_eq
      obtain ⟨u, hu_filt, hfu⟩ := Multiset.mem_map.1 htrue
      have huv : ρ.toDigraph.Adj u v := (Finset.mem_filter.1 hu_filt).2
      have hadj : G.Adj u v := ρ.adj_of_toDigraph_adj huv
      have huT : u ∈ T := hsub hfu
      exact hT huT hvT hadj.ne hadj

/-- **`(Δ + 1)`-Vertex Coloring** as a canonical hereditary O-LOCAL problem (`arXiv:2112.05344`,
§§1–2, 5): a vertex selects `firstFreeColor Δ` not used by its parents. -/
def deltaPlusOneColoringOLocalProblem.{u} (Δ : ℕ) : HereditaryOLocalProblem.{u} PUnit ℕ where
  Valid G _ f :=
    (∀ [DecidableRel G.Adj], ∀ u v, G.Adj u v → G.degree u ≤ Δ → G.degree v ≤ Δ → f u ≠ f v) ∧
      ∀ v, f v < Δ + 1
  decide _ ms := firstFreeColor Δ ms.toFinset
  valid_eval G ρ x := by
    classical
    refine ⟨fun u v hadj hdu hdv ↦ ?_, fun v ↦ ?_⟩
    · have hor := (ρ.adj_iff_or_rev).1 hadj
      rcases hor with huv | hvu
      · rw [evalOLocal_eq (fun (_ : PUnit) (ms : Multiset ℕ) ↦ firstFreeColor Δ ms.toFinset) ρ x v]
        have hsub : (Finset.univ.filter fun w ↦ ρ.toDigraph.Adj w v) ⊆ G.neighborFinset v := by
          intro w hw
          exact (G.mem_neighborFinset v w).2
            (ρ.adj_of_toDigraph_adj (Finset.mem_filter.1 hw).2).symm
        have hcard : ((Finset.univ.filter fun w ↦ ρ.toDigraph.Adj w v).val.map
            (evalOLocal (fun (_ : PUnit) (ms : Multiset ℕ) ↦
              firstFreeColor Δ ms.toFinset) ρ x)).toFinset.card ≤ Δ := by
          refine (Multiset.toFinset_card_le _).trans ?_
          rw [Multiset.card_map, Finset.card_val]
          exact (Finset.card_le_card hsub).trans ((G.card_neighborFinset_eq_degree v).trans_le hdv)
        have hmem : evalOLocal (fun (_ : PUnit) (ms : Multiset ℕ) ↦ firstFreeColor Δ ms.toFinset)
            ρ x u ∈ ((Finset.univ.filter fun w ↦ ρ.toDigraph.Adj w v).val.map
              (evalOLocal (fun (_ : PUnit) (ms : Multiset ℕ) ↦
                firstFreeColor Δ ms.toFinset) ρ x)).toFinset :=
          Multiset.mem_toFinset.2 (Multiset.mem_map.2
            ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, huv⟩, rfl⟩)
        exact fun heq ↦ firstFreeColor_notMem hcard (heq ▸ hmem)
      · rw [evalOLocal_eq (fun (_ : PUnit) (ms : Multiset ℕ) ↦ firstFreeColor Δ ms.toFinset) ρ x u]
        have hsub : (Finset.univ.filter fun w ↦ ρ.toDigraph.Adj w u) ⊆ G.neighborFinset u := by
          intro w hw
          exact (G.mem_neighborFinset u w).2
            (ρ.adj_of_toDigraph_adj (Finset.mem_filter.1 hw).2).symm
        have hcard : ((Finset.univ.filter fun w ↦ ρ.toDigraph.Adj w u).val.map
            (evalOLocal (fun (_ : PUnit) (ms : Multiset ℕ) ↦
              firstFreeColor Δ ms.toFinset) ρ x)).toFinset.card ≤ Δ := by
          refine (Multiset.toFinset_card_le _).trans ?_
          rw [Multiset.card_map, Finset.card_val]
          exact (Finset.card_le_card hsub).trans ((G.card_neighborFinset_eq_degree u).trans_le hdu)
        have hmem : evalOLocal (fun (_ : PUnit) (ms : Multiset ℕ) ↦ firstFreeColor Δ ms.toFinset)
            ρ x v ∈ ((Finset.univ.filter fun w ↦ ρ.toDigraph.Adj w u).val.map
              (evalOLocal (fun (_ : PUnit) (ms : Multiset ℕ) ↦
                firstFreeColor Δ ms.toFinset) ρ x)).toFinset :=
          Multiset.mem_toFinset.2 (Multiset.mem_map.2
            ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hvu⟩, rfl⟩)
        exact fun heq ↦ firstFreeColor_notMem hcard (heq.symm ▸ hmem)
    · rw [evalOLocal_eq (fun (_ : PUnit) (ms : Multiset ℕ) ↦ firstFreeColor Δ ms.toFinset) ρ x v]
      exact firstFreeColor_lt Δ _
  valid_extend {V} _ _ G_old G instG S _x f_old f h_unchanged h_old_valid h_keep ρS _ h_evalS := by
    classical
    have hcard_filt : ∀ (w : V) (p : V → Prop) [DecidablePred p], G.degree w ≤ Δ →
        (((G.neighborFinset w).filter p).val.map f).toFinset.card ≤ Δ := fun w p _ hdw ↦ by
      refine (Multiset.toFinset_card_le _).trans ?_
      rw [Multiset.card_map, Finset.card_val]
      exact (Finset.card_filter_le _ _).trans ((G.card_neighborFinset_eq_degree w).trans_le hdw)
    refine ⟨?_, fun v ↦ ?_⟩
    · intro instG' u v hadj hdu hdv
      have hinst : instG' = instG := Subsingleton.elim _ _
      subst hinst
      have hdu' : G.degree u ≤ Δ := hdu
      have hdv' : G.degree v ≤ Δ := hdv
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · have hor := (ρS.adj_iff_or_rev (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)).1 hadj
        rcases hor with huv | hvu
        · rw [h_evalS v hv]
          have hmem : f u ∈ (((G.neighborFinset v).filter fun w ↦
              w ∉ S ∨ ∃ hw : w ∈ S, ρS.toDigraph.Adj ⟨w, hw⟩ ⟨v, hv⟩).val.map f).toFinset :=
            Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨u, Finset.mem_filter.2
              ⟨(G.mem_neighborFinset v u).2 hadj.symm, Or.inr ⟨hu, huv⟩⟩, rfl⟩)
          exact fun heq ↦ firstFreeColor_notMem (hcard_filt v _ hdv') (heq ▸ hmem)
        · rw [h_evalS u hu]
          have hmem : f v ∈ (((G.neighborFinset u).filter fun w ↦
              w ∉ S ∨ ∃ hw : w ∈ S, ρS.toDigraph.Adj ⟨w, hw⟩ ⟨u, hu⟩).val.map f).toFinset :=
            Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨v, Finset.mem_filter.2
              ⟨(G.mem_neighborFinset u v).2 hadj, Or.inr ⟨hv, hvu⟩⟩, rfl⟩)
          exact fun heq ↦ firstFreeColor_notMem (hcard_filt u _ hdu') (heq.symm ▸ hmem)
      · rw [h_evalS u hu]
        have hmem : f v ∈ (((G.neighborFinset u).filter fun w ↦
            w ∉ S ∨ ∃ hw : w ∈ S, ρS.toDigraph.Adj ⟨w, hw⟩ ⟨u, hu⟩).val.map f).toFinset :=
          Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨v, Finset.mem_filter.2
            ⟨(G.mem_neighborFinset u v).2 hadj, Or.inl hv⟩, rfl⟩)
        exact fun heq ↦ firstFreeColor_notMem (hcard_filt u _ hdu') (heq.symm ▸ hmem)
      · rw [h_evalS v hv]
        have hmem : f u ∈ (((G.neighborFinset v).filter fun w ↦
            w ∉ S ∨ ∃ hw : w ∈ S, ρS.toDigraph.Adj ⟨w, hw⟩ ⟨v, hv⟩).val.map f).toFinset :=
          Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨u, Finset.mem_filter.2
            ⟨(G.mem_neighborFinset v u).2 hadj.symm, Or.inl hu⟩, rfl⟩)
        exact fun heq ↦ firstFreeColor_notMem (hcard_filt v _ hdv') (heq ▸ hmem)
      · rw [h_keep u hu, h_keep v hv]
        have hadj_old : G_old.Adj u v := (h_unchanged u hu v).1 hadj
        have hdu_old : G_old.degree u ≤ Δ := by
          have hnf : G_old.neighborFinset u = G.neighborFinset u := by
            ext w
            simp [SimpleGraph.mem_neighborFinset, h_unchanged u hu w]
          rw [← G_old.card_neighborFinset_eq_degree, hnf, G.card_neighborFinset_eq_degree]
          exact hdu'
        have hdv_old : G_old.degree v ≤ Δ := by
          have hnf : G_old.neighborFinset v = G.neighborFinset v := by
            ext w
            simp [SimpleGraph.mem_neighborFinset, h_unchanged v hv w]
          rw [← G_old.card_neighborFinset_eq_degree, hnf, G.card_neighborFinset_eq_degree]
          exact hdv'
        exact h_old_valid.1 u v hadj_old hdu_old hdv_old
    · by_cases hv : v ∈ S
      · rw [h_evalS v hv]
        exact firstFreeColor_lt Δ _
      · rw [h_keep v hv]
        exact h_old_valid.2 v

/-- Semantic characterization of validity for `misOLocalProblem`. -/
theorem misOLocalProblem_valid_iff.{u} {V : Type u} [Fintype V] (G : SimpleGraph V)
    (x : V → PUnit) (f : V → Bool) :
    misOLocalProblem.Valid G x f ↔ Maximal G.IsIndepSet {v | f v = true} := by
  rfl

/-- Local decision rule of `misOLocalProblem`. -/
theorem misOLocalProblem_decide.{u} (x : PUnit) (ms : Multiset Bool) :
    misOLocalProblem.{u}.decide x ms = !decide (true ∈ ms) := by
  rfl

/-- Semantic characterization of validity for `deltaPlusOneColoringOLocalProblem`. -/
theorem deltaPlusOneColoringOLocalProblem_valid_iff.{u} (Δ : ℕ) {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → PUnit) (f : V → ℕ) :
    (deltaPlusOneColoringOLocalProblem Δ).Valid G x f ↔
      (∀ u v, G.Adj u v → G.degree u ≤ Δ → G.degree v ≤ Δ → f u ≠ f v) ∧ ∀ v, f v < Δ + 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun u v huv hdu hdv ↦ h1 u v huv hdu hdv, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun u v huv hdu hdv ↦ h1 u v huv (by convert hdu) (by convert hdv), h2⟩

/-- The local decision rule of `deltaPlusOneColoringOLocalProblem` is independent of the vertex
universe level. -/
theorem deltaPlusOneColoringOLocalProblem_decide_eq.{u, v} (Δ : ℕ) :
    (deltaPlusOneColoringOLocalProblem.{u} Δ).decide =
      (deltaPlusOneColoringOLocalProblem.{v} Δ).decide := by
  rfl

end OLocal

/-! ### Neighborhood Independence -/

section NeighborhoodIndependence

/-- The neighborhood independence of vertex `v` in `G` (`arXiv:2112.05344`, §2): the maximum size
of an independent set in the 1-hop neighborhood `G[N(v)]`. -/
noncomputable def vertexNeighborhoodIndependence {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- The neighborhood independence of a finite graph `G` (`arXiv:2112.05344`, §2): the maximum
neighborhood independence over all vertices of `G`. -/
noncomputable def neighborhoodIndependence {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (vertexNeighborhoodIndependence G)

/-- Every vertex's neighborhood independence is bounded by `neighborhoodIndependence G`. -/
theorem vertexNeighborhoodIndependence_le {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    vertexNeighborhoodIndependence G v ≤ neighborhoodIndependence G :=
  Finset.le_sup (Finset.mem_univ v)

/-- Every independent subset of a vertex's 1-hop neighborhood has cardinality at most the vertex's
neighborhood independence. -/
theorem card_le_vertexNeighborhoodIndependence {V : Type*} [Finite V]
    (G : SimpleGraph V) {v : V} {S : Finset V}
    (hS_sub : ∀ u ∈ S, G.Adj v u) (hS_ind : G.IsIndepSet (S : Set V)) :
    S.card ≤ vertexNeighborhoodIndependence G v := by
  classical
  let emb : {x : V // x ∈ S} ↪ G.neighborSet v :=
    ⟨fun x ↦ ⟨x.1, hS_sub x.1 x.2⟩, fun a b hab ↦
      Subtype.ext (congrArg (Subtype.val : G.neighborSet v → V) hab)⟩
  let T : Finset (G.neighborSet v) := S.attach.map emb
  have hT_card : T.card = S.card := by
    simp [T]
  have hT_ind : (G.induce (G.neighborSet v)).IsIndepSet (T : Set (G.neighborSet v)) := by
    intro a ha b hb hne hadj
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and, T, emb] at ha hb
    obtain ⟨⟨a', ha'⟩, rfl⟩ := ha
    obtain ⟨⟨b', hb'⟩, rfl⟩ := hb
    have hne' : a' ≠ b' := fun h ↦ hne (Subtype.ext h)
    exact hS_ind ha' hb' hne' hadj
  rw [← hT_card]
  exact hT_ind.card_le_indepNum

/-- Every independent subset of any vertex's 1-hop neighborhood has cardinality at most
`neighborhoodIndependence G`. -/
theorem card_le_neighborhoodIndependence {V : Type*} [Fintype V]
    (G : SimpleGraph V) {v : V} {S : Finset V}
    (hS_sub : ∀ u ∈ S, G.Adj v u) (hS_ind : G.IsIndepSet (S : Set V)) :
    S.card ≤ neighborhoodIndependence G :=
  (card_le_vertexNeighborhoodIndependence G hS_sub hS_ind).trans
    (vertexNeighborhoodIndependence_le G v)

/-- A complete graph `K_n` on `n ≥ 2` vertices has neighborhood independence `1`. -/
theorem neighborhoodIndependence_top {n : ℕ} (hn : 2 ≤ n) :
    neighborhoodIndependence (⊤ : SimpleGraph (Fin n)) = 1 := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun v _ ↦ ?_
    unfold vertexNeighborhoodIndependence
    rw [SimpleGraph.indepNum]
    apply csSup_le
    · exact ⟨0, ∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
    · rintro k ⟨S, hS_ind, rfl⟩
      by_contra hk
      have h2 : 2 ≤ S.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
      have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      exact hS_ind ha hb hab hne
  · let v₀ : Fin n := ⟨0, by omega⟩
    let v₁ : Fin n := ⟨1, by omega⟩
    have hadj : (⊤ : SimpleGraph (Fin n)).Adj v₀ v₁ := by
      simp [v₀, v₁, Fin.ext_iff]
    have h1 := card_le_neighborhoodIndependence (⊤ : SimpleGraph (Fin n))
      (v := v₀) (S := {v₁}) (fun u hu ↦ by simp only [Finset.mem_singleton] at hu; rwa [hu])
      (by simp)
    simpa using h1

end NeighborhoodIndependence

end Papers.arxiv_2112_05344

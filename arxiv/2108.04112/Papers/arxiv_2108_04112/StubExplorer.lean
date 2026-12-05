module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112v2,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.Exploration

/-!
# Computable Stub-Queue Explorer and Core Structural Invariants

This module provides the computable half-edge stub-queue exploration machinery supporting
Section 4 (``) of Ivan Kryven and Rik Versendaal, *Giant component in the
configuration model under geometric constraints* (`arXiv:2108.04112v2`), under standard Lean
axioms:

1. **Half-edge enumeration helpers**: `vertexHalfEdges` and `vertexHalfEdgesOther`.
2. **Stub explorer state and transitions**: `StubState`, `StubState.init`, `StubState.nextAttempt`,
   `StubState.rolloverGen`, `StubState.promoteNext`, `popQCurStep`, `stubStep`, `runSteps`,
   and `runGenSteps`.
3. **Core matching invariants**: `StubInv` preservation under `init`, `nextAttempt`, `rolloverGen`,
   `promoteNext`, `popQCurStep`, and `stubStep`, together with `AgreesOn` preservation.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal

/-! ### 1. Vertex Half-Edge Enumeration Helpers -/

section HalfEdgeLists

/-- List of all half-edges incident to vertex `v`. -/
def vertexHalfEdges {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (v : CompartmentVertex d k m) : List (SimpleGraph.HalfEdge deg) :=
  (List.finRange (deg v)).map (⟨v, ·⟩)

theorem vertexHalfEdges_def {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (v : CompartmentVertex d k m) :
    vertexHalfEdges deg v = (List.finRange (deg v)).map (⟨v, ·⟩) := by rfl

@[simp, grind =]
theorem length_vertexHalfEdges {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (v : CompartmentVertex d k m) : (vertexHalfEdges deg v).length = deg v := by
  simp [vertexHalfEdges_def]

theorem nodup_vertexHalfEdges {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (v : CompartmentVertex d k m) : (vertexHalfEdges deg v).Nodup := by
  rw [vertexHalfEdges_def]
  exact (List.nodup_finRange _).map fun _ _ h ↦ by cases h; rfl

@[simp, grind =]
theorem mem_vertexHalfEdges {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {v : CompartmentVertex d k m} {h : SimpleGraph.HalfEdge deg} :
    h ∈ vertexHalfEdges deg v ↔ h.1 = v := by
  rcases h with ⟨x, r⟩; rw [vertexHalfEdges_def, List.mem_map]; refine ⟨?_, ?_⟩
  · rintro ⟨s, -, h⟩; cases h; rfl
  · rintro rfl; exact ⟨r, List.mem_finRange r, rfl⟩

/-- List of all half-edges at `u.1` other than `u`. -/
def vertexHalfEdgesOther {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (u : SimpleGraph.HalfEdge deg) : List (SimpleGraph.HalfEdge deg) :=
  ((List.finRange (deg u.1)).erase u.2).map (⟨u.1, ·⟩)

theorem vertexHalfEdgesOther_def {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (u : SimpleGraph.HalfEdge deg) :
    vertexHalfEdgesOther deg u = ((List.finRange (deg u.1)).erase u.2).map (⟨u.1, ·⟩) := by rfl

@[simp, grind =]
theorem length_vertexHalfEdgesOther {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (u : SimpleGraph.HalfEdge deg) : (vertexHalfEdgesOther deg u).length = deg u.1 - 1 := by
  rw [vertexHalfEdgesOther_def, List.length_map,
    List.length_erase_of_mem (List.mem_finRange u.2), List.length_finRange]

theorem nodup_vertexHalfEdgesOther {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (u : SimpleGraph.HalfEdge deg) : (vertexHalfEdgesOther deg u).Nodup := by
  rw [vertexHalfEdgesOther_def]
  exact ((List.nodup_finRange _).erase _).map fun _ _ h ↦ by cases h; rfl

@[simp, grind =]
theorem mem_vertexHalfEdgesOther {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {u h : SimpleGraph.HalfEdge deg} :
    h ∈ vertexHalfEdgesOther deg u ↔ h.1 = u.1 ∧ h ≠ u := by
  rcases u with ⟨v, r₀⟩; rcases h with ⟨x, r⟩
  rw [vertexHalfEdgesOther_def, List.mem_map]; refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, h⟩; cases h
    exact ⟨rfl, fun e ↦ (List.nodup_finRange _).not_mem_erase (by cases e; exact hs)⟩
  · rintro ⟨rfl, hne⟩
    refine ⟨r, (List.mem_erase_of_ne ?_).mpr (List.mem_finRange r), rfl⟩
    exact fun e ↦ hne (by subst e; rfl)

end HalfEdgeLists

/-! ### 2. Stub Explorer State, Step Functions, and Invariants -/

/-- State of the computable stub-queue exploration process. -/
@[ext]
structure StubState {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ) where
  /-- Revealed matched (or self-fixed) half-edges forming the partial matching fiber. -/
  A : Finset (SimpleGraph.HalfEdge deg)
  /-- Partial matching map recorded on `A`. -/
  f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg
  /-- All vertices encountered across all attempts so far. -/
  V_seen : Finset (CompartmentVertex d k m)
  /-- Vertices reached in the current active component exploration. -/
  V_cur : Finset (CompartmentVertex d k m)
  /-- Active unexposed half-edges at current BFS frontier generation. -/
  Q_cur : List (SimpleGraph.HalfEdge deg)
  /-- Active unexposed half-edges queued for the next BFS generation. -/
  Q_next : List (SimpleGraph.HalfEdge deg)
  /-- Unexposed half-edges abandoned from previous failed attempts or promoted frontiers. -/
  Q_abandoned : List (SimpleGraph.HalfEdge deg)
  /-- Current BFS generation index. -/
  gen : ℕ

namespace StubState

/-- Total active stub count `Q_cur.length + Q_next.length`. -/
def totalQueue {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (st : StubState deg) : ℕ :=
  st.Q_cur.length + st.Q_next.length

theorem totalQueue_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (st : StubState deg) :
    st.totalQueue = st.Q_cur.length + st.Q_next.length := by rfl

/-- Initial state starting at vertex `v`. -/
def init {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (v : CompartmentVertex d k m) : StubState deg where
  A := ∅
  f := id
  V_seen := {v}
  V_cur := {v}
  Q_cur := vertexHalfEdges deg v
  Q_next := []
  Q_abandoned := []
  gen := 0

theorem init_def {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (v : CompartmentVertex d k m) :
    init deg v = ⟨∅, id, {v}, {v}, vertexHalfEdges deg v, [], [], 0⟩ := by rfl

@[simp]
theorem init_totalQueue {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (v : CompartmentVertex d k m) : (init deg v).totalQueue = deg v := by
  simp [totalQueue_def, init_def]

/-- Start a fresh attempt at `v` while keeping previously exposed `(A, f, V_seen)` and moving
any unpopped `Q_cur`, `Q_next` stubs into `Q_abandoned`. -/
def nextAttempt {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) (v : CompartmentVertex d k m) : StubState deg where
  A := st.A
  f := st.f
  V_seen := insert v st.V_seen
  V_cur := {v}
  Q_cur := vertexHalfEdges deg v
  Q_next := []
  Q_abandoned := st.Q_abandoned ++ st.Q_cur ++ st.Q_next
  gen := 0

theorem nextAttempt_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) (v : CompartmentVertex d k m) :
    st.nextAttempt v = ⟨st.A, st.f, insert v st.V_seen, {v}, vertexHalfEdges deg v, [],
      st.Q_abandoned ++ st.Q_cur ++ st.Q_next, 0⟩ := by rfl

@[simp]
theorem nextAttempt_totalQueue {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) (v : CompartmentVertex d k m) :
    (st.nextAttempt v).totalQueue = deg v := by
  simp [totalQueue_def, nextAttempt_def]

/-- Advance BFS generation when `Q_cur` is empty and `Q_next` is nonempty. -/
def rolloverGen {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) : StubState deg :=
  if st.Q_cur = [] ∧ st.Q_next ≠ [] then
    ⟨st.A, st.f, st.V_seen, st.V_cur, st.Q_next, [], st.Q_abandoned, st.gen + 1⟩
  else st

theorem rolloverGen_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (st : StubState deg) :
    st.rolloverGen = if st.Q_cur = [] ∧ st.Q_next ≠ [] then
      ⟨st.A, st.f, st.V_seen, st.V_cur, st.Q_next, [], st.Q_abandoned, st.gen + 1⟩ else st := by
  rfl

@[simp]
theorem rolloverGen_totalQueue {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) : st.rolloverGen.totalQueue = st.totalQueue := by
  rw [rolloverGen_def]; split_ifs <;> simp [totalQueue_def, *]

@[simp]
theorem rolloverGen_A {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) : st.rolloverGen.A = st.A := by
  rw [rolloverGen_def]; split_ifs <;> rfl

@[simp]
theorem rolloverGen_f {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) : st.rolloverGen.f = st.f := by
  rw [rolloverGen_def]; split_ifs <;> rfl

/-- Promote `Q_next` into `Q_cur`, abandoning any remaining elements of `Q_cur` and incrementing
the generation counter `gen`. -/
def promoteNext {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) : StubState deg :=
  ⟨st.A, st.f, st.V_seen, st.V_cur, st.Q_next, [], st.Q_abandoned ++ st.Q_cur, st.gen + 1⟩

theorem promoteNext_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (st : StubState deg) :
    st.promoteNext = ⟨st.A, st.f, st.V_seen, st.V_cur, st.Q_next, [],
      st.Q_abandoned ++ st.Q_cur, st.gen + 1⟩ := by rfl

end StubState

/-- Pop one half-edge `h'` from `st.Q_cur` (without rolling over `Q_next`). -/
def popQCurStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) : StubState deg :=
  match st.Q_cur with
  | [] => st
  | h' :: rest =>
    let u := σ h'
    let A' := insert h' (insert u st.A)
    let f' := fun x ↦ if x = h' then u else if x = u then h' else st.f x
    if u ≠ h' ∧ u.1 ∉ st.V_seen then
      ⟨A', f', insert u.1 st.V_seen, insert u.1 st.V_cur, rest,
        st.Q_next ++ vertexHalfEdgesOther deg u, st.Q_abandoned, st.gen⟩
    else
      ⟨A', f', st.V_seen, st.V_cur, rest.erase u, st.Q_next.erase u,
        st.Q_abandoned.erase u, st.gen⟩

theorem popQCurStep_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    popQCurStep σ st =
      match st.Q_cur with
      | [] => st
      | h' :: rest =>
        let u := σ h'
        let A' := insert h' (insert u st.A)
        let f' := fun x ↦ if x = h' then u else if x = u then h' else st.f x
        if u ≠ h' ∧ u.1 ∉ st.V_seen then
          ⟨A', f', insert u.1 st.V_seen, insert u.1 st.V_cur, rest,
            st.Q_next ++ vertexHalfEdgesOther deg u, st.Q_abandoned, st.gen⟩
        else
          ⟨A', f', st.V_seen, st.V_cur, rest.erase u, st.Q_next.erase u,
            st.Q_abandoned.erase u, st.gen⟩ := by rfl

/-- Single stub-exploration step: roll over `Q_next` to `Q_cur` if empty, then pop one stub. -/
def stubStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) : StubState deg :=
  popQCurStep σ st.rolloverGen

theorem stubStep_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    stubStep σ st = popQCurStep σ st.rolloverGen := by rfl

/-- Run up to `n` steps of `stubStep` while `¬ stop st`. -/
def runSteps {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (n : ℕ) (stop : StubState deg → Bool) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) : StubState deg :=
  (fun s ↦ if stop s then s else stubStep σ s)^[n] st

theorem runSteps_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (n : ℕ) (stop : StubState deg → Bool) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) :
    runSteps n stop σ st = (fun s ↦ if stop s then s else stubStep σ s)^[n] st := by rfl

@[simp]
theorem runSteps_zero {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (stop : StubState deg → Bool) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) : runSteps 0 stop σ st = st := by rfl

theorem runSteps_succ {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (n : ℕ) (stop : StubState deg → Bool) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) :
    runSteps (n + 1) stop σ st =
      runSteps n stop σ (if stop st then st else stubStep σ st) := by
  simp [runSteps_def, Function.iterate_succ_apply]

theorem runSteps_succ' {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (n : ℕ) (stop : StubState deg → Bool) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) :
    runSteps (n + 1) stop σ st =
      if stop (runSteps n stop σ st) then runSteps n stop σ st
      else stubStep σ (runSteps n stop σ st) := by
  simp [runSteps_def, Function.iterate_succ_apply']

/-- Run up to `n` steps of `popQCurStep` (staying within current `Q_cur`) while `¬ stop st`. -/
def runGenSteps {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (n : ℕ) (stop : StubState deg → Bool) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) : StubState deg :=
  (fun s ↦ if stop s then s else popQCurStep σ s)^[n] st

theorem runGenSteps_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (n : ℕ) (stop : StubState deg → Bool) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) :
    runGenSteps n stop σ st = (fun s ↦ if stop s then s else popQCurStep σ s)^[n] st := by rfl

@[simp]
theorem runGenSteps_zero {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (stop : StubState deg → Bool) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) : runGenSteps 0 stop σ st = st := by rfl

theorem runGenSteps_succ {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (n : ℕ) (stop : StubState deg → Bool) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) :
    runGenSteps (n + 1) stop σ st =
      runGenSteps n stop σ (if stop st then st else popQCurStep σ st) := by
  simp [runGenSteps_def, Function.iterate_succ_apply]

theorem runGenSteps_succ' {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (n : ℕ) (stop : StubState deg → Bool) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st : StubState deg) :
    runGenSteps (n + 1) stop σ st =
      if stop (runGenSteps n stop σ st) then runGenSteps n stop σ st
      else popQCurStep σ (runGenSteps n stop σ st) := by
  simp [runGenSteps_def, Function.iterate_succ_apply']

/-! ### 3. Structural and Graph-Component Invariants -/

/-- Structural invariants of a `StubState` independent of the outer matching `σ`. -/
structure StubInv {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (st : StubState deg) : Prop where
  f_closed : ∀ h ∈ st.A, st.f h ∈ st.A
  V_cur_sub : st.V_cur ⊆ st.V_seen
  Q_cur_nodup : st.Q_cur.Nodup
  Q_next_nodup : st.Q_next.Nodup
  Q_ab_nodup : st.Q_abandoned.Nodup
  A_disj_Q_cur : ∀ h ∈ st.Q_cur, h ∉ st.A
  A_disj_Q_next : ∀ h ∈ st.Q_next, h ∉ st.A
  A_disj_Q_ab : ∀ h ∈ st.Q_abandoned, h ∉ st.A
  Q_cur_disj_next : ∀ h ∈ st.Q_cur, h ∉ st.Q_next
  Q_cur_disj_ab : ∀ h ∈ st.Q_cur, h ∉ st.Q_abandoned
  Q_next_disj_ab : ∀ h ∈ st.Q_next, h ∉ st.Q_abandoned
  halfEdges_eq : ∀ h : SimpleGraph.HalfEdge deg,
    h.1 ∈ st.V_seen ↔ (h ∈ st.A ∨ h ∈ st.Q_cur ∨ h ∈ st.Q_next ∨ h ∈ st.Q_abandoned)
  Q_cur_in_V_cur : ∀ h ∈ st.Q_cur, h.1 ∈ st.V_cur
  Q_next_in_V_cur : ∀ h ∈ st.Q_next, h.1 ∈ st.V_cur

theorem StubInv.init {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (v : CompartmentVertex d k m) : StubInv (StubState.init deg v) where
  f_closed _ h := absurd h (Finset.notMem_empty _)
  V_cur_sub := Finset.Subset.rfl
  Q_cur_nodup := nodup_vertexHalfEdges deg v
  Q_next_nodup := List.nodup_nil
  Q_ab_nodup := List.nodup_nil
  A_disj_Q_cur _ _ := Finset.notMem_empty _
  A_disj_Q_next _ h := by simp [StubState.init_def] at h
  A_disj_Q_ab _ h := by simp [StubState.init_def] at h
  Q_cur_disj_next _ _ h := by simp [StubState.init_def] at h
  Q_cur_disj_ab _ _ h := by simp [StubState.init_def] at h
  Q_next_disj_ab _ h := by simp [StubState.init_def] at h
  halfEdges_eq h := by simp [StubState.init_def]
  Q_cur_in_V_cur h hh := by simpa [StubState.init_def] using hh
  Q_next_in_V_cur _ h := by simp [StubState.init_def] at h

theorem StubInv.nextAttempt {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {st : StubState deg} (hinv : StubInv st) {v : CompartmentVertex d k m} (hv : v ∉ st.V_seen) :
    StubInv (st.nextAttempt v) := by
  have hv_no (h : SimpleGraph.HalfEdge deg) (hh : h.1 = v) :
      h ∉ st.A ∧ h ∉ st.Q_cur ∧ h ∉ st.Q_next ∧ h ∉ st.Q_abandoned := by
    have hns := (hinv.halfEdges_eq h).not.mp (hh ▸ hv); tauto
  rw [StubState.nextAttempt_def]
  refine
    { f_closed := hinv.f_closed
      V_cur_sub := fun x hx ↦ Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp hx))
      Q_cur_nodup := nodup_vertexHalfEdges deg v
      Q_next_nodup := List.nodup_nil
      Q_ab_nodup := ?_
      A_disj_Q_cur := fun h hh ↦ (hv_no h (mem_vertexHalfEdges.mp hh)).1
      A_disj_Q_next := fun _ h ↦ by simp at h
      A_disj_Q_ab := fun h hh ↦ ?_
      Q_cur_disj_next := fun _ _ h ↦ by simp at h
      Q_cur_disj_ab := fun h hh h2 ↦ ?_
      Q_next_disj_ab := fun _ h ↦ by simp at h
      halfEdges_eq := fun h ↦ ?_
      Q_cur_in_V_cur := fun h hh ↦ by simpa using mem_vertexHalfEdges.mp hh
      Q_next_in_V_cur := fun _ h ↦ by simp at h }
  · refine (hinv.Q_ab_nodup.append hinv.Q_cur_nodup ?_).append hinv.Q_next_nodup ?_
    · exact fun x hx1 hx2 ↦ hinv.Q_cur_disj_ab x hx2 hx1
    · intro x hx h3
      rcases List.mem_append.mp hx with h1 | h2
      · exact hinv.Q_next_disj_ab x h3 h1
      · exact hinv.Q_cur_disj_next x h2 h3
  · simp only [List.mem_append] at hh
    rcases hh with (h1 | h2) | h3
    · exact hinv.A_disj_Q_ab h h1
    · exact hinv.A_disj_Q_cur h h2
    · exact hinv.A_disj_Q_next h h3
  · have hq := mem_vertexHalfEdges.mp hh
    simp only [List.mem_append] at h2
    have hno := hv_no h hq; tauto
  · simp only [Finset.mem_insert, mem_vertexHalfEdges, List.mem_append, List.not_mem_nil, false_or]
    rw [hinv.halfEdges_eq h]; tauto

theorem StubInv.rolloverGen {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {st : StubState deg} (hinv : StubInv st) : StubInv st.rolloverGen := by
  rw [StubState.rolloverGen_def]; split_ifs with h
  · refine
      { f_closed := hinv.f_closed
        V_cur_sub := hinv.V_cur_sub
        Q_cur_nodup := hinv.Q_next_nodup
        Q_next_nodup := List.nodup_nil
        Q_ab_nodup := hinv.Q_ab_nodup
        A_disj_Q_cur := hinv.A_disj_Q_next
        A_disj_Q_next := fun _ hn ↦ by simp at hn
        A_disj_Q_ab := hinv.A_disj_Q_ab
        Q_cur_disj_next := fun _ _ hn ↦ by simp at hn
        Q_cur_disj_ab := hinv.Q_next_disj_ab
        Q_next_disj_ab := fun _ hn ↦ by simp at hn
        halfEdges_eq := fun x ↦ by
          rw [hinv.halfEdges_eq x, h.1]; simp only [List.not_mem_nil, false_or]
        Q_cur_in_V_cur := hinv.Q_next_in_V_cur
        Q_next_in_V_cur := fun _ hn ↦ by simp at hn }
  · exact hinv

theorem StubInv.promoteNext {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {st : StubState deg} (hinv : StubInv st) : StubInv st.promoteNext := by
  rw [StubState.promoteNext_def]
  exact
    { f_closed := hinv.f_closed
      V_cur_sub := hinv.V_cur_sub
      Q_cur_nodup := hinv.Q_next_nodup
      Q_next_nodup := List.nodup_nil
      Q_ab_nodup := hinv.Q_ab_nodup.append hinv.Q_cur_nodup fun x h1 h2 ↦
        hinv.Q_cur_disj_ab x h2 h1
      A_disj_Q_cur := hinv.A_disj_Q_next
      A_disj_Q_next := fun _ hn ↦ by simp at hn
      A_disj_Q_ab := fun x hx ↦ (List.mem_append.mp hx).elim
        (hinv.A_disj_Q_ab x) (hinv.A_disj_Q_cur x)
      Q_cur_disj_next := fun _ _ hn ↦ by simp at hn
      Q_cur_disj_ab := fun x hx1 hx2 ↦ (List.mem_append.mp hx2).elim
        (hinv.Q_next_disj_ab x hx1) (fun h2 ↦ hinv.Q_cur_disj_next x h2 hx1)
      Q_next_disj_ab := fun _ hn ↦ by simp at hn
      halfEdges_eq := fun x ↦ by
        rw [hinv.halfEdges_eq x]; simp only [List.mem_append, List.not_mem_nil, false_or]; tauto
      Q_cur_in_V_cur := hinv.Q_next_in_V_cur
      Q_next_in_V_cur := fun _ hn ↦ by simp at hn }

private lemma notMem_A_of_invol {α : Type*} {A : Finset α} {f σ : α → α}
    (hinv : Function.Involutive σ) (hagr : AgreesOn A f σ) (hf : ∀ x ∈ A, f x ∈ A)
    {h' : α} (hh' : h' ∉ A) : σ h' ∉ A := fun hm ↦
  hh' (((hinv h').symm.trans (agreesOn_iff.mp hagr (σ h') hm)) ▸ hf (σ h') hm)

theorem StubInv.popQCurStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {st : StubState deg} (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ) :
    StubInv (popQCurStep σ st) := by
  cases hQ : st.Q_cur with
  | nil => simpa [popQCurStep_def, hQ] using hinv
  | cons h' rest =>
    have hh'_mem : h' ∈ st.Q_cur := hQ ▸ List.mem_cons_self
    have hh'_not_A : h' ∉ st.A := hinv.A_disj_Q_cur h' hh'_mem
    have hu_not_A : σ h' ∉ st.A := notMem_A_of_invol hσ hagr hinv.f_closed hh'_not_A
    have hrest_nd := (List.nodup_cons.mp (hQ ▸ hinv.Q_cur_nodup)).2
    have hh'_not_rest : h' ∉ rest := (List.nodup_cons.mp (hQ ▸ hinv.Q_cur_nodup)).1
    have hf_cl : ∀ x ∈ insert h' (insert (σ h') st.A),
        (if x = h' then σ h' else if x = σ h' then h' else st.f x) ∈
          insert h' (insert (σ h') st.A) := fun x hx ↦ by
      split_ifs with h1 h2
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_self _ _
      · have hxA : x ∈ st.A := by simpa [h1, h2] using hx
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hinv.f_closed x hxA))
    have hmem_rest {x} (hx : x ∈ rest) : x ∈ st.Q_cur := hQ ▸ List.mem_cons_of_mem _ hx
    have hh'_V : h'.1 ∈ st.V_seen :=
      (hinv.halfEdges_eq h').mpr (.inr (.inl hh'_mem))
    rw [popQCurStep_def, hQ]; dsimp only
    split_ifs with hfresh
    · have hu_no (x : SimpleGraph.HalfEdge deg) (hx : x.1 = (σ h').1) :
          x ∉ st.A ∧ x ∉ st.Q_cur ∧ x ∉ st.Q_next ∧ x ∉ st.Q_abandoned := by
        have := (hinv.halfEdges_eq x).not.mp (hx ▸ hfresh.2); tauto
      refine
        { f_closed := hf_cl
          V_cur_sub := Finset.insert_subset_insert _ hinv.V_cur_sub
          Q_cur_nodup := hrest_nd
          Q_next_nodup := hinv.Q_next_nodup.append (nodup_vertexHalfEdgesOther deg (σ h'))
            fun x hx1 hx2 ↦ (hu_no x (mem_vertexHalfEdgesOther.mp hx2).1).2.2.1 hx1
          Q_ab_nodup := hinv.Q_ab_nodup
          A_disj_Q_cur := fun x hx1 hx2 ↦ by
            simp only [Finset.mem_insert] at hx2; rcases hx2 with hxh | hxu | hA
            · exact hh'_not_rest (hxh ▸ hx1)
            · exact (hu_no (σ h') rfl).2.1 (hmem_rest (hxu ▸ hx1))
            · exact hinv.A_disj_Q_cur x (hmem_rest hx1) hA
          A_disj_Q_next := fun x hx1 hx2 ↦ by
            simp only [List.mem_append, mem_vertexHalfEdgesOther] at hx1
            simp only [Finset.mem_insert] at hx2
            rcases hx1 with h1 | ⟨h1, hne⟩
            · rcases hx2 with hxh | hxu | hA
              · exact hinv.Q_cur_disj_next h' hh'_mem (hxh ▸ h1)
              · exact (hu_no (σ h') rfl).2.2.1 (hxu ▸ h1)
              · exact hinv.A_disj_Q_next x h1 hA
            · rcases hx2 with hxh | hxu | hA
              · exact (hu_no h' (hxh ▸ h1)).2.1 hh'_mem
              · exact hne hxu
              · exact (hu_no x h1).1 hA
          A_disj_Q_ab := fun x hx1 hx2 ↦ by
            simp only [Finset.mem_insert] at hx2; rcases hx2 with hxh | hxu | hA
            · exact hinv.Q_cur_disj_ab h' hh'_mem (hxh ▸ hx1)
            · exact (hu_no (σ h') rfl).2.2.2 (hxu ▸ hx1)
            · exact hinv.A_disj_Q_ab x hx1 hA
          Q_cur_disj_next := fun x hx1 hx2 ↦ by
            simp only [List.mem_append, mem_vertexHalfEdgesOther] at hx2
            rcases hx2 with h1 | ⟨h1, -⟩
            · exact hinv.Q_cur_disj_next x (hmem_rest hx1) h1
            · exact (hu_no x h1).2.1 (hmem_rest hx1)
          Q_cur_disj_ab := fun x hx ↦ hinv.Q_cur_disj_ab x (hmem_rest hx)
          Q_next_disj_ab := fun x hx1 hx2 ↦ by
            simp only [List.mem_append, mem_vertexHalfEdgesOther] at hx1
            rcases hx1 with h1 | ⟨h1, -⟩
            · exact hinv.Q_next_disj_ab x h1 hx2
            · exact (hu_no x h1).2.2.2 hx2
          halfEdges_eq := fun x ↦ by
            simp only [Finset.mem_insert, List.mem_append, mem_vertexHalfEdgesOther]
            by_cases hxu : x.1 = (σ h').1
            · have hno := hu_no x hxu
              have hx_ne_h' : x ≠ h' := fun e ↦ hno.2.1 (e ▸ hh'_mem)
              constructor
              · rintro (hxu' | hV)
                · by_cases h1 : x = σ h'
                  · exact .inl (.inr (.inl h1))
                  · exact .inr (.inr (.inl (.inr ⟨hxu', h1⟩)))
                · exact (hfresh.2 (hxu ▸ hV)).elim
              · rintro ((rfl | rfl | hA) | hr | (hn | ⟨h1, -⟩) | ha)
                · exact (hx_ne_h' rfl).elim
                · exact .inl rfl
                · exact (hno.1 hA).elim
                · exact (hno.2.1 (hmem_rest hr)).elim
                · exact (hno.2.2.1 hn).elim
                · exact .inl h1
                · exact (hno.2.2.2 ha).elim
            · rw [hinv.halfEdges_eq x, hQ, List.mem_cons]
              refine ⟨fun h ↦ ?_, fun h ↦ .inr ?_⟩
              · rcases h with e | hV
                · exact (hxu e).elim
                · tauto
              rcases h with (rfl | rfl | hA) | hr | (hn | ⟨h1, -⟩) | ha
              · exact .inr (.inl (.inl rfl))
              · exact (hxu rfl).elim
              · exact .inl hA
              · exact .inr (.inl (.inr hr))
              · exact .inr (.inr (.inl hn))
              · exact (hxu h1).elim
              · exact .inr (.inr (.inr ha))
          Q_cur_in_V_cur := fun x hx ↦
            Finset.mem_insert_of_mem (hinv.Q_cur_in_V_cur x (hmem_rest hx))
          Q_next_in_V_cur := fun x hx ↦ by
            simp only [List.mem_append, mem_vertexHalfEdgesOther, Finset.mem_insert] at hx ⊢
            rcases hx with h1 | ⟨h1, -⟩
            · exact .inr (hinv.Q_next_in_V_cur x h1)
            · exact .inl h1 }
    · refine
        { f_closed := hf_cl
          V_cur_sub := hinv.V_cur_sub
          Q_cur_nodup := hrest_nd.erase _
          Q_next_nodup := hinv.Q_next_nodup.erase _
          Q_ab_nodup := hinv.Q_ab_nodup.erase _
          A_disj_Q_cur := fun x hx1 hx2 ↦ by
            simp only [Finset.mem_insert] at hx2
            rcases hx2 with hxh | hxu | hA
            · exact hh'_not_rest (List.mem_of_mem_erase (hxh ▸ hx1))
            · exact hrest_nd.not_mem_erase (hxu ▸ hx1)
            · exact hinv.A_disj_Q_cur x (hmem_rest (List.mem_of_mem_erase hx1)) hA
          A_disj_Q_next := fun x hx1 hx2 ↦ by
            simp only [Finset.mem_insert] at hx2
            rcases hx2 with hxh | hxu | hA
            · exact hinv.Q_cur_disj_next h' hh'_mem (List.mem_of_mem_erase (hxh ▸ hx1))
            · exact hinv.Q_next_nodup.not_mem_erase (hxu ▸ hx1)
            · exact hinv.A_disj_Q_next x (List.mem_of_mem_erase hx1) hA
          A_disj_Q_ab := fun x hx1 hx2 ↦ by
            simp only [Finset.mem_insert] at hx2
            rcases hx2 with hxh | hxu | hA
            · exact hinv.Q_cur_disj_ab h' hh'_mem (List.mem_of_mem_erase (hxh ▸ hx1))
            · exact hinv.Q_ab_nodup.not_mem_erase (hxu ▸ hx1)
            · exact hinv.A_disj_Q_ab x (List.mem_of_mem_erase hx1) hA
          Q_cur_disj_next := fun x hx1 hx2 ↦ hinv.Q_cur_disj_next x
            (hmem_rest (List.mem_of_mem_erase hx1)) (List.mem_of_mem_erase hx2)
          Q_cur_disj_ab := fun x hx1 hx2 ↦ hinv.Q_cur_disj_ab x
            (hmem_rest (List.mem_of_mem_erase hx1)) (List.mem_of_mem_erase hx2)
          Q_next_disj_ab := fun x hx1 hx2 ↦ hinv.Q_next_disj_ab x
            (List.mem_of_mem_erase hx1) (List.mem_of_mem_erase hx2)
          halfEdges_eq := fun x ↦ by
            rw [hinv.halfEdges_eq x, hQ, List.mem_cons]
            simp only [Finset.mem_insert]
            by_cases hxu : x = σ h'
            · subst hxu
              have huV : (σ h').1 ∈ st.V_seen := by
                rcases not_and_or.mp hfresh with h1 | h2
                · rw [not_not.mp h1]; exact hh'_V
                · exact not_not.mp h2
              rw [hinv.halfEdges_eq (σ h'), hQ, List.mem_cons] at huV
              simp [huV]
            · simp [List.mem_erase_of_ne hxu]; tauto
          Q_cur_in_V_cur := fun x hx ↦
            hinv.Q_cur_in_V_cur x (hmem_rest (List.mem_of_mem_erase hx))
          Q_next_in_V_cur := fun x hx ↦
            hinv.Q_next_in_V_cur x (List.mem_of_mem_erase hx) }

theorem StubInv.stubStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {st : StubState deg} (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ) :
    StubInv (stubStep σ st) := by
  rw [stubStep_def]
  refine StubInv.popQCurStep hσ hinv.rolloverGen ?_
  rw [StubState.rolloverGen_def]; split_ifs <;> exact hagr

theorem agreesOn_popQCurStep_of_agreesOn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {st : StubState deg} (hagr : AgreesOn st.A st.f σ) :
    AgreesOn (popQCurStep σ st).A (popQCurStep σ st).f σ := by
  cases hQ : st.Q_cur with
  | nil => simpa [popQCurStep_def, hQ] using hagr
  | cons h' rest =>
    rw [popQCurStep_def, hQ]; dsimp only
    have ha' : AgreesOn (insert h' (insert (σ h') st.A))
        (fun x ↦ if x = h' then σ h' else if x = σ h' then h' else st.f x) σ := by
      rw [agreesOn_iff]; intro x hx; simp only [Finset.mem_insert] at hx
      split_ifs with h1 h2
      · rw [h1]
      · rw [h2, hσ h']
      · exact agreesOn_iff.mp hagr x (by simpa [h1, h2] using hx)
    split_ifs <;> exact ha'

theorem agreesOn_stubStep_of_agreesOn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {st : StubState deg} (hagr : AgreesOn st.A st.f σ) :
    AgreesOn (stubStep σ st).A (stubStep σ st).f σ := by
  rw [stubStep_def]
  refine agreesOn_popQCurStep_of_agreesOn hσ ?_
  rw [StubState.rolloverGen_def]; split_ifs <;> exact hagr

end Papers.arxiv_2108_04112

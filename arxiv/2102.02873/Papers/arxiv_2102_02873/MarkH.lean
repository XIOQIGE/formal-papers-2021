module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Khan, "Optimal Construction of
   Hierarchical Overlap Graphs", arXiv:2102.02873, https://arxiv.org/abs/2102.02873. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02873.TrieModel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-!
# Marking `ℋ(P)`: Algorithms 2 and 3 and Full Pure HOG Construction

This module formalizes Stages 2 and 3 of Section 4.2 (`\label{alg:HOG}`, `\label{alg:optHOG}`,
`main.tex:229-362`) and end-to-end pure HOG construction (`\label{alg:mainHOG}`,
`main.tex:162-197`).

## Main definitions

* `Papers.«arxiv-2102.02873».QuadState`, `quadStep`, `markHQuad`: Stage 2 stack-based DFS
  (`\label{alg:HOG}`, `main.tex:229-276`).
* `Papers.«arxiv-2102.02873».OptState`, `optDrainStep`, `optDrainCalS`, `optPushStep`,
  `optPushList`, `optPopStep`, `optPopList`, `optStep`, `markHOpt`: Stage 3 optimal
  stack-and-list DFS (repaired `\label{alg:optHOG}`, `main.tex:287-345`).
* `Papers.«arxiv-2102.02873».buildHOGFromTrie`: complete `OverlapGraph` built from `ACTrieRep`.

## Main results

* `Papers.«arxiv-2102.02873».markHQuad_correct_and_quad`: exactness and `O(‖P‖ + n²)` operation
  bound for Algorithm 2 (`main.tex:279-283`).
* `Papers.«arxiv-2102.02873».markHOpt_correct_and_linear`: exactness and `O(‖P‖)` operation
  bound (`≤ 6‖P‖ + 2` steps, `≤ 2‖P‖` `𝒮` insertions/removals) for repaired Algorithm 3
  (`main.tex:350-359`).
* `Papers.«arxiv-2102.02873».buildHOGFromTrie_eq_HOG`: end-to-end equality
  `buildHOGFromTrie T = HOG P` for any finite list of nonempty strings over any decidable
  alphabet.
* `Papers.«arxiv-2102.02873».fig1_valid_and_hog_witness`: concrete non-vacuity witness.
-/

public section

namespace Papers.arxiv_2102_02873

open Cslib.Algorithms.Lean.AhoCorasick

variable {α : Type*}

/-! ## Stage 2: Algorithm 2 (`\label{alg:HOG}`, `main.tex:229-283`) -/

/-- State of Algorithm 2 (`\label{alg:HOG}`): membership flags `inH`, per-pattern stacks
`sufStacks`, and cumulative elementary step count `steps`. -/
structure QuadState (N : ℕ) where
  /-- Membership flags `inℋ[v]`. -/
  inH : Fin N → Bool
  /-- Per-pattern stack `S_x` of active strict ancestor nodes containing `x ∈ ℒ_y`. -/
  sufStacks : Fin N → List (Fin N)
  /-- Cumulative elementary operations performed. -/
  steps : ℕ

/-- Initial state of Algorithm 2 (`main.tex:235-248`): root and pattern nodes marked, all stacks
empty. -/
def QuadState.init (T : ACTrieRep α) : QuadState T.numStates where
  inH u := u == T.root || T.isPat u
  sufStacks _ := []
  steps := 0

/-- Push `v` onto `S_x` for each `x ∈ xs`. -/
def pushOnStacks {N : ℕ} (v : Fin N) (xs : List (Fin N))
    (stk : Fin N → List (Fin N)) : Fin N → List (Fin N) :=
  xs.foldl (fun st x => Function.update st x (v :: st x)) stk

/-- Pop the top element from `S_x` for each `x ∈ xs`. -/
def popFromStacks {N : ℕ} (xs : List (Fin N))
    (stk : Fin N → List (Fin N)) : Fin N → List (Fin N) :=
  xs.foldl (fun st x => Function.update st x (st x).tail) stk

/-- Pointwise behavior of `pushOnStacks` on a duplicate-free list. -/
theorem pushOnStacks_apply {N : ℕ} (v : Fin N) (xs : List (Fin N)) (hnd : xs.Nodup)
    (stk : Fin N → List (Fin N)) (x : Fin N) :
    pushOnStacks v xs stk x = if x ∈ xs then v :: stk x else stk x := by
  unfold pushOnStacks
  induction xs generalizing stk with
  | nil => simp
  | cons z zs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2]
    by_cases hxz : x = z
    · subst hxz
      simp [hnd.1, Function.update]
    · simp [hxz, Function.update]

/-- Pointwise behavior of `popFromStacks` on a duplicate-free list. -/
theorem popFromStacks_apply {N : ℕ} (xs : List (Fin N)) (hnd : xs.Nodup)
    (stk : Fin N → List (Fin N)) (x : Fin N) :
    popFromStacks xs stk x = if x ∈ xs then (stk x).tail else stk x := by
  unfold popFromStacks
  induction xs generalizing stk with
  | nil => simp
  | cons z zs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2]
    by_cases hxz : x = z
    · subst hxz
      simp [hnd.1, Function.update]
    · simp [hxz, Function.update]

/-- One DFS event step of Algorithm 2 (`main.tex:252-272`). Marking at pattern nodes runs before
pushing `v` so `sufStacks x` holds strict ancestors of `v` even for non-prefix-free `P`. -/
def quadStep (T : ACTrieRep α) (L : Fin T.numStates → List (Fin T.numStates))
    (st : QuadState T.numStates) : DFSEvent T.numStates → QuadState T.numStates
  | .enter v =>
    let patNodes := (List.finRange T.numStates).filter T.isPat
    let inH₁ :=
      if T.isPat v then
        patNodes.foldl
          (fun m x =>
            match st.sufStacks x with
            | [] => m
            | top :: _ => Function.update m top true) st.inH
      else st.inH
    let markSteps := if T.isPat v then patNodes.length else 0
    let stk₁ := if v = T.root then st.sufStacks else pushOnStacks v (L v) st.sufStacks
    let pushSteps := if v = T.root then 0 else (L v).length
    { inH := inH₁, sufStacks := stk₁, steps := st.steps + markSteps + pushSteps + 1 }
  | .exit v =>
    let stk₁ := if v = T.root then st.sufStacks else popFromStacks (L v) st.sufStacks
    let popSteps := if v = T.root then 0 else (L v).length
    { inH := st.inH, sufStacks := stk₁, steps := st.steps + popSteps + 1 }

/-- Run Algorithm 2 (`\label{alg:HOG}`) over the full DFS Euler tour of `T`. -/
def markHQuad (T : ACTrieRep α) (L : Fin T.numStates → List (Fin T.numStates)) :
    QuadState T.numStates :=
  (dfsTour T).foldl (quadStep T L) (QuadState.init T)

/-! ## Stage 3: Repaired Algorithm 3 (`\label{alg:optHOG}`, `main.tex:287-362`) -/

/-- State of repaired Algorithm 3 (`\label{alg:optHOG}`): membership flags `inH`, per-pattern
stacks `sufStacks`, list `calS` of candidate stacks with membership flags `inS`, plus exact
accounting of `calS` insertions, `calS` removals, and elementary steps. -/
structure OptState (N : ℕ) where
  /-- Membership flags `inℋ[v]`. -/
  inH : Fin N → Bool
  /-- Per-pattern stacks `S_x`. -/
  sufStacks : Fin N → List (Fin N)
  /-- List `𝒮` of stacks whose tops may be unmarked. -/
  calS : List (Fin N)
  /-- Membership flags `in𝒮[x]`. -/
  inS : Fin N → Bool
  /-- Total insertions into `𝒮` so far. -/
  calSPushes : ℕ
  /-- Total removals from `𝒮` so far. -/
  calSPops : ℕ
  /-- Total elementary operations performed so far. -/
  steps : ℕ

/-- Initial state of Algorithm 3 (`main.tex:293-313`). -/
@[expose] def OptState.init (T : ACTrieRep α) : OptState T.numStates where
  inH u := u == T.root || T.isPat u
  sufStacks _ := []
  calS := []
  inS _ := false
  calSPushes := 0
  calSPops := 0
  steps := 0

/-- Single drain step for one entry `x ∈ 𝒮` (`main.tex:333-340`), with the repair guard checking
`sufStacks x ≠ []` before marking the top of `S_x`. -/
@[expose] def optDrainStep {N : ℕ} (s : OptState N) (x : Fin N) : OptState N :=
  { s with
    inH := match s.sufStacks x with
      | [] => s.inH
      | top :: _ => Function.update s.inH top true
    inS := Function.update s.inS x false
    calSPops := s.calSPops + 1
    steps := s.steps + 1 }

/-- Drain `calS` on visiting a pattern node `v` (`main.tex:332-340`), with the repair guard
checking `sufStacks x ≠ []` before marking the top of `S_x`. -/
@[expose] def optDrainCalS {N : ℕ} (st : OptState N) : OptState N :=
  st.calS.foldl optDrainStep { st with calS := [] }

/-- Single push step on entering non-root node `v` for `x ∈ L v` (`main.tex:319-323`). -/
@[expose] def optPushStep {N : ℕ} (v : Fin N) (s : OptState N) (x : Fin N) : OptState N :=
  if s.inS x then
    { s with sufStacks := Function.update s.sufStacks x (v :: s.sufStacks x), steps := s.steps + 1 }
  else
    { s with
      sufStacks := Function.update s.sufStacks x (v :: s.sufStacks x)
      inS := Function.update s.inS x true
      calS := x :: s.calS
      calSPushes := s.calSPushes + 1
      steps := s.steps + 1 }

/-- Enter non-root node `v`: push `v` onto `S_x` for `x ∈ L v`, adding `x` to `calS`
if `inS x = false` (`main.tex:318-323`). -/
@[expose] def optPushList {N : ℕ} (v : Fin N) (xs : List (Fin N)) (st : OptState N) : OptState N :=
  xs.foldl (optPushStep v) st

/-- Single pop step on exiting non-root node `v` for `x ∈ L v` (`main.tex:325-331`). -/
@[expose] def optPopStep {N : ℕ} (s : OptState N) (x : Fin N) : OptState N :=
  match (s.sufStacks x).tail with
  | [] =>
    { s with
      sufStacks := Function.update s.sufStacks x []
      steps := s.steps + 1 }
  | top :: rest =>
    if !s.inH top && !s.inS x then
      { s with
        sufStacks := Function.update s.sufStacks x (top :: rest)
        inS := Function.update s.inS x true
        calS := x :: s.calS
        calSPushes := s.calSPushes + 1
        steps := s.steps + 1 }
    else
      { s with
        sufStacks := Function.update s.sufStacks x (top :: rest)
        steps := s.steps + 1 }

/-- Exit non-root node `v`: pop `v` from `S_x` for `x ∈ L v`, and if the newly exposed top is
unmarked and `inS x = false`, add `x` to `calS` (`main.tex:324-331`). -/
@[expose] def optPopList {N : ℕ} (xs : List (Fin N)) (st : OptState N) : OptState N :=
  xs.foldl optPopStep st

/-- One DFS Euler-tour event step of repaired Algorithm 3 (`main.tex:316-341`). -/
@[expose] def optStep (T : ACTrieRep α) (L : Fin T.numStates → List (Fin T.numStates))
    (st : OptState T.numStates) : DFSEvent T.numStates → OptState T.numStates
  | .enter v =>
    let st₁ := if T.isPat v then optDrainCalS st else st
    let st₂ := if v = T.root then st₁ else optPushList v (L v) st₁
    { st₂ with steps := st₂.steps + 1 }
  | .exit v =>
    let st₁ := if v = T.root then st else optPopList (L v) st
    { st₁ with steps := st₁.steps + 1 }

/-- Run repaired Algorithm 3 (`\label{alg:optHOG}`) over the full DFS Euler tour of `T`. -/
@[expose] def markHOpt (T : ACTrieRep α) (L : Fin T.numStates → List (Fin T.numStates)) :
    OptState T.numStates :=
  (dfsTour T).foldl (optStep T L) (OptState.init T)

/-! ## Semantic projection and recurrence API for `OptState` and Algorithm 3 steps -/

/-- Initial `inH` flag of `OptState.init`. -/
theorem OptState.init_inH (T : ACTrieRep α) (u : Fin T.numStates) :
    (OptState.init T).inH u = (u == T.root || T.isPat u) := rfl

/-- Initial per-pattern stacks of `OptState.init` are empty. -/
theorem OptState.init_sufStacks (T : ACTrieRep α) (x : Fin T.numStates) :
    (OptState.init T).sufStacks x = [] := rfl

/-- Initial candidate list `calS` of `OptState.init` is empty. -/
theorem OptState.init_calS (T : ACTrieRep α) : (OptState.init T).calS = [] := rfl

/-- Initial `inS` flag of `OptState.init` is `false`. -/
theorem OptState.init_inS (T : ACTrieRep α) (x : Fin T.numStates) :
    (OptState.init T).inS x = false := rfl

/-- Initial `calSPops` counter of `OptState.init` is `0`. -/
theorem OptState.init_calSPops (T : ACTrieRep α) : (OptState.init T).calSPops = 0 := rfl

/-- `optDrainStep` preserves `sufStacks`. -/
theorem optDrainStep_sufStacks {N : ℕ} (s : OptState N) (x : Fin N) :
    (optDrainStep s x).sufStacks = s.sufStacks := rfl

/-- `optDrainStep` preserves `calS`. -/
theorem optDrainStep_calS {N : ℕ} (s : OptState N) (x : Fin N) :
    (optDrainStep s x).calS = s.calS := rfl

/-- `optDrainStep` clears `inS x`. -/
theorem optDrainStep_inS {N : ℕ} (s : OptState N) (x : Fin N) :
    (optDrainStep s x).inS = Function.update s.inS x false := rfl

/-- `optDrainStep` leaves `inH` unchanged when `s.sufStacks x = []`. -/
theorem optDrainStep_inH_of_nil {N : ℕ} {s : OptState N} {x : Fin N} (h : s.sufStacks x = []) :
    (optDrainStep s x).inH = s.inH := by
  simp [optDrainStep, h]

/-- `optDrainStep` marks `top` in `inH` when `s.sufStacks x = top :: rest`. -/
theorem optDrainStep_inH_of_cons {N : ℕ} {s : OptState N} {x top : Fin N} {rest : List (Fin N)}
    (h : s.sufStacks x = top :: rest) :
    (optDrainStep s x).inH = Function.update s.inH top true := by
  simp [optDrainStep, h]

/-- `optDrainCalS` empties `calS`. -/
theorem optDrainCalS_calS {N : ℕ} (st : OptState N) : (optDrainCalS st).calS = [] := by
  have hfold : ∀ (xs : List (Fin N)) (s : OptState N),
      s.calS = [] → (xs.foldl optDrainStep s).calS = [] := by
    intro xs; induction xs with
    | nil => intro s h; exact h
    | cons _ _ ih => intro s h; exact ih _ h
  exact hfold st.calS { st with calS := [] } rfl

/-- `optDrainCalS` increments `calSPops` by `st.calS.length`. -/
theorem optDrainCalS_calSPops {N : ℕ} (st : OptState N) :
    (optDrainCalS st).calSPops = st.calSPops + st.calS.length := by
  have hfold : ∀ (xs : List (Fin N)) (s : OptState N),
      (xs.foldl optDrainStep s).calSPops = s.calSPops + xs.length := by
    intro xs
    induction xs with
    | nil => intro s; simp
    | cons x rest ih =>
      intro s
      rw [List.foldl_cons, ih]
      change (s.calSPops + 1) + rest.length = s.calSPops + (rest.length + 1)
      omega
  exact hfold st.calS { st with calS := [] }

/-- `optPushStep` preserves `inH`. -/
theorem optPushStep_inH {N : ℕ} (v : Fin N) (s : OptState N) (x : Fin N) :
    (optPushStep v s x).inH = s.inH := by
  dsimp only [optPushStep]; split_ifs <;> rfl

/-- `optPushStep` pushes `v` onto `s.sufStacks x`. -/
theorem optPushStep_sufStacks {N : ℕ} (v : Fin N) (s : OptState N) (x : Fin N) :
    (optPushStep v s x).sufStacks = Function.update s.sufStacks x (v :: s.sufStacks x) := by
  dsimp only [optPushStep]; split_ifs <;> rfl

/-- `optPushStep` leaves `calS` and `inS` unchanged when `s.inS x = true`. -/
theorem optPushStep_of_inS {N : ℕ} {v : Fin N} {s : OptState N} {x : Fin N}
    (h : s.inS x = true) :
    (optPushStep v s x).calS = s.calS ∧ (optPushStep v s x).inS = s.inS := by
  simp [optPushStep, h]

/-- `optPushStep` prepends `x` to `calS` and sets `inS x = true` when `s.inS x = false`. -/
theorem optPushStep_of_not_inS {N : ℕ} {v : Fin N} {s : OptState N} {x : Fin N}
    (h : s.inS x = false) :
    (optPushStep v s x).calS = x :: s.calS ∧
      (optPushStep v s x).inS = Function.update s.inS x true := by
  simp [optPushStep, h]

/-- `optPushList` preserves `calSPops`. -/
theorem optPushList_calSPops {N : ℕ} (v : Fin N) (xs : List (Fin N)) (st : OptState N) :
    (optPushList v xs st).calSPops = st.calSPops := by
  unfold optPushList
  induction xs generalizing st with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons, ih]
    dsimp only [optPushStep]
    split_ifs <;> rfl

/-- `optPopStep` preserves `inH`. -/
theorem optPopStep_inH {N : ℕ} (s : OptState N) (x : Fin N) :
    (optPopStep s x).inH = s.inH := by
  dsimp only [optPopStep]; cases (s.sufStacks x).tail with
  | nil => rfl
  | cons _ _ => dsimp only; split_ifs <;> rfl

/-- `optPopStep` pops the head of `s.sufStacks x`. -/
theorem optPopStep_sufStacks {N : ℕ} (s : OptState N) (x : Fin N) :
    (optPopStep s x).sufStacks = Function.update s.sufStacks x (s.sufStacks x).tail := by
  dsimp only [optPopStep]; cases (s.sufStacks x).tail with
  | nil => rfl
  | cons _ _ => dsimp only; split_ifs <;> rfl

/-- `optPopStep` leaves `calS` and `inS` unchanged when `(s.sufStacks x).tail = []`. -/
theorem optPopStep_of_tail_nil {N : ℕ} {s : OptState N} {x : Fin N}
    (h : (s.sufStacks x).tail = []) :
    (optPopStep s x).calS = s.calS ∧ (optPopStep s x).inS = s.inS := by
  simp [optPopStep, h]

/-- `optPopStep` pushes `x` into `calS` when the exposed top is unmarked and `x ∉ calS`. -/
theorem optPopStep_of_tail_cons_push {N : ℕ} {s : OptState N} {x top : Fin N}
    {rest : List (Fin N)} (h : (s.sufStacks x).tail = top :: rest)
    (hH : s.inH top = false) (hS : s.inS x = false) :
    (optPopStep s x).calS = x :: s.calS ∧
      (optPopStep s x).inS = Function.update s.inS x true := by
  simp [optPopStep, h, hH, hS]

/-- `optPopStep` leaves `calS` and `inS` unchanged when the exposed top is already marked or
`x ∈ calS`. -/
theorem optPopStep_of_tail_cons_keep {N : ℕ} {s : OptState N} {x top : Fin N}
    {rest : List (Fin N)} (h : (s.sufStacks x).tail = top :: rest)
    (hkeep : (!s.inH top && !s.inS x) = false) :
    (optPopStep s x).calS = s.calS ∧ (optPopStep s x).inS = s.inS := by
  simp [optPopStep, h, hkeep]

/-- `optPopList` preserves `calSPops`. -/
theorem optPopList_calSPops {N : ℕ} (xs : List (Fin N)) (st : OptState N) :
    (optPopList xs st).calSPops = st.calSPops := by
  unfold optPopList
  induction xs generalizing st with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons, ih]
    dsimp only [optPopStep]
    cases (st.sufStacks x).tail with
    | nil => rfl
    | cons _ _ => dsimp only; split_ifs <;> rfl

/-- `optStep` on entering a non-root node `v`. -/
theorem optStep_enter_ne_root (T : ACTrieRep α) (L : Fin T.numStates → List (Fin T.numStates))
    (st : OptState T.numStates) {v : Fin T.numStates} (hv : v ≠ T.root) :
    optStep T L st (.enter v) =
      let st₁ := optPushList v (L v) (if T.isPat v then optDrainCalS st else st)
      { st₁ with steps := st₁.steps + 1 } := by
  simp [optStep, hv]

/-- `optStep` on entering `T.root` from `OptState.init T`. -/
theorem optStep_enter_root_init (T : ACTrieRep α) (L : Fin T.numStates → List (Fin T.numStates)) :
    optStep T L (OptState.init T) (.enter T.root) = { OptState.init T with steps := 1 } := by
  dsimp only [optStep]
  rw [ite_eq_left rfl]
  split_ifs <;> rfl

/-- `optStep` on exiting `T.root`. -/
theorem optStep_exit_root (T : ACTrieRep α) (L : Fin T.numStates → List (Fin T.numStates))
    (st : OptState T.numStates) :
    optStep T L st (.exit T.root) = { st with steps := st.steps + 1 } := by
  simp [optStep]

/-- `optStep` on exiting a non-root node `v`. -/
theorem optStep_exit_ne_root (T : ACTrieRep α) (L : Fin T.numStates → List (Fin T.numStates))
    (st : OptState T.numStates) {v : Fin T.numStates} (hv : v ≠ T.root) :
    optStep T L st (.exit v) =
      { optPopList (L v) st with steps := (optPopList (L v) st).steps + 1 } := by
  simp [optStep, hv]

/-- `optStep` never decreases `calSPops`. -/
theorem optStep_calSPops_le (T : ACTrieRep α)
    (L : Fin T.numStates → List (Fin T.numStates)) (st : OptState T.numStates)
    (ev : DFSEvent T.numStates) :
    st.calSPops ≤ (optStep T L st ev).calSPops := by
  cases ev with
  | enter v =>
    dsimp only [optStep]
    split_ifs <;> simp [optDrainCalS_calSPops, optPushList_calSPops]
  | exit v =>
    dsimp only [optStep]
    split_ifs <;> simp [optPopList_calSPops]

/-- Folding `optStep` over any event list never decreases `calSPops`. -/
theorem foldl_optStep_calSPops_le (T : ACTrieRep α)
    (L : Fin T.numStates → List (Fin T.numStates)) (evs : List (DFSEvent T.numStates))
    (st : OptState T.numStates) :
    st.calSPops ≤ (evs.foldl (optStep T L) st).calSPops := by
  induction evs generalizing st with
  | nil => exact le_rfl
  | cons ev rest ih =>
    rw [List.foldl_cons]
    exact (optStep_calSPops_le T L st ev).trans (ih _)

/-- Express `markHOpt T L` as a fold over `dfsTourFrom T T.numStates T.root`. -/
theorem markHOpt_eq_foldl (T : ACTrieRep α) (L : Fin T.numStates → List (Fin T.numStates)) :
    markHOpt T L = (dfsTourFrom T T.numStates T.root).foldl (optStep T L) (OptState.init T) := by
  unfold markHOpt
  rw [dfsTour_eq]

section Correctness

variable [DecidableEq α]

/-- Exact stack invariant at a trie node `u`: for every `x`, `stk x` holds the strict nonempty
ancestors `a` of `u` with `x ∈ L a`, in strictly decreasing depth order (deepest at head). -/
private def StackInvAt (T : ACTrieRep α)
    (L : Fin T.numStates → List (Fin T.numStates))
    (u : Fin T.numStates) (stk : Fin T.numStates → List (Fin T.numStates)) : Prop :=
  ∀ x, stk x =
    ((strictNonemptyAncestors T T.numStates u).filter (fun a => decide (x ∈ L a))).reverse

/-- Invariant of `OptState` maintained throughout the DFS traversal. -/
private structure OptInv (P : List (List α)) (T : ACTrieRep α)
    (L : Fin T.numStates → List (Fin T.numStates)) (st : OptState T.numStates) : Prop where
  /-- Every marked node lies in `V(ℋ)`. -/
  sound : ∀ u, st.inH u = true → T.str u ∈ hogVertices P
  /-- Root and every pattern node stay marked. -/
  base_marked : ∀ u, (u = T.root ∨ T.isPat u = true) → st.inH u = true
  /-- `calS` has no duplicate entries. -/
  calS_nodup : st.calS.Nodup
  /-- `inS x = true ↔ x ∈ calS`. -/
  inS_iff : ∀ x, st.inS x = true ↔ x ∈ st.calS
  /-- Every stack with a nonempty unmarked top is registered in `calS`. -/
  cover : ∀ x top rest, st.sufStacks x = top :: rest → st.inH top = false → x ∈ st.calS
  /-- Exact push/pop balance of `calS`. -/
  balance : st.calS.length + st.calSPops = st.calSPushes
  /-- `calSPops` never exceeds `steps`. -/
  pops_le_steps : st.calSPops ≤ st.steps

private theorem stackTop_eq_longestOverlap {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {L : Fin T.numStates → List (Fin T.numStates)} (hL : SuffixListValid T L)
    (hne : ∀ p ∈ P, p ≠ []) {v x : Fin T.numStates}
    (hv : T.isPat v = true) {stk : Fin T.numStates → List (Fin T.numStates)}
    (hst : StackInvAt T L v stk) :
    match stk x with
    | [] => T.isPat x = true → longestOverlap (T.str x) (T.str v) = []
    | top :: _ =>
        T.isPat x = true ∧ top ≠ T.root ∧ T.str top = longestOverlap (T.str x) (T.str v) := by
  have hvP : T.str v ∈ P := (hT.isPat_iff v).mp hv
  have hvne : T.str v ≠ [] := hne _ hvP
  obtain ⟨hanc_mem, hanc_pw⟩ :=
    strictNonemptyAncestors_spec hT T.numStates v (hT.depth_lt_numStates v).le
  have hstx := hst x
  cases h : stk x with
  | nil =>
    intro hx
    have hxP : T.str x ∈ P := (hT.isPat_iff x).mp hx
    have hxne : T.str x ≠ [] := hne _ hxP
    have hfilt :
        (strictNonemptyAncestors T T.numStates v).filter (fun a => decide (x ∈ L a)) = [] := by
      rw [h] at hstx
      exact List.reverse_eq_nil_iff.mp hstx.symm
    by_contra hne_ov
    have hov := isOverlap_longestOverlap hxne hvne
    obtain ⟨u, hu⟩ := hT.str_surj _ (Or.inr ⟨T.str v, hvP, hov.properPrefix.prefix⟩)
    have hune : u ≠ T.root := hT.str_ne_nil_iff.mp (hu.symm ▸ hne_ov)
    have hu_anc : u ∈ strictNonemptyAncestors T T.numStates v :=
      (hanc_mem u).mpr ⟨hune, hu.symm ▸ hov.properPrefix⟩
    have hxu : x ∈ L u := (hL.mem_iff u x).mpr ⟨hx, hune, hu.symm ▸ hov.properSuffix⟩
    have hmem :
        u ∈ (strictNonemptyAncestors T T.numStates v).filter (fun a => decide (x ∈ L a)) :=
      List.mem_filter.mpr ⟨hu_anc, decide_eq_true hxu⟩
    rw [hfilt] at hmem
    exact List.not_mem_nil hmem
  | cons top rest =>
    rw [h] at hstx
    have hrev : (strictNonemptyAncestors T T.numStates v).filter (fun a => decide (x ∈ L a)) =
        rest.reverse ++ [top] := by
      have := congrArg List.reverse hstx
      simpa using this.symm
    have htop_mem : top ∈ (strictNonemptyAncestors T T.numStates v).filter
        (fun a => decide (x ∈ L a)) := by
      rw [hrev]; simp
    obtain ⟨htop_anc, htop_L⟩ := List.mem_filter.mp htop_mem
    have hxt : x ∈ L top := of_decide_eq_true htop_L
    obtain ⟨hx, htop_ne, htop_suf⟩ := (hL.mem_iff top x).mp hxt
    have hxP : T.str x ∈ P := (hT.isPat_iff x).mp hx
    have hxne : T.str x ≠ [] := hne _ hxP
    obtain ⟨_, htop_pref⟩ := (hanc_mem top).mp htop_anc
    have hpw_filt : ((strictNonemptyAncestors T T.numStates v).filter
        (fun a => decide (x ∈ L a))).Pairwise (fun a b => T.depth a < T.depth b) :=
      hanc_pw.filter _
    rw [hrev, List.pairwise_append] at hpw_filt
    refine ⟨hx, htop_ne,
      (eq_longestOverlap_iff_ac hvP hxne hvne).mpr
        ⟨isOverlap_iff.mpr ⟨htop_suf, htop_pref⟩, ?_⟩⟩
    intro w hwnode htw hwov
    obtain ⟨w', hw'⟩ := hT.str_surj w hwnode
    have hw'ne : w' ≠ T.root := by
      intro h0
      have := htw.length_lt
      rw [← hw', h0, hT.str_root, List.length_nil] at this
      omega
    have hw'anc : w' ∈ strictNonemptyAncestors T T.numStates v :=
      (hanc_mem w').mpr ⟨hw'ne, hw' ▸ hwov.properPrefix⟩
    have hxw' : x ∈ L w' := (hL.mem_iff w' x).mpr ⟨hx, hw'ne, hw' ▸ hwov.properSuffix⟩
    have hw'mem : w' ∈ rest.reverse ++ [top] := by
      rw [← hrev]
      exact List.mem_filter.mpr ⟨hw'anc, decide_eq_true hxw'⟩
    rw [List.mem_append, List.mem_singleton] at hw'mem
    rcases hw'mem with hw'r | rfl
    · have hlt1 := hpw_filt.2.2 w' hw'r top List.mem_cons_self
      have hlt2 := htw.length_lt
      rw [hT.depth_eq, hT.depth_eq, hw'] at hlt1
      omega
    · exact htw.ne hw'

private theorem stackInvAt_child {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {L : Fin T.numStates → List (Fin T.numStates)} {u c : Fin T.numStates}
    {stk stk' : Fin T.numStates → List (Fin T.numStates)}
    (hc : c ∈ T.children u) (hst : StackInvAt T L u stk)
    (hupd : ∀ x, stk' x = if u = T.root then stk x
      else if x ∈ L u then u :: stk x else stk x) :
    StackInvAt T L c stk' := by
  intro x
  rw [hupd x, strictNonemptyAncestors_child hT hc]
  by_cases hroot : u = T.root
  · subst hroot
    have hstx := hst x
    rw [strictNonemptyAncestors_root] at hstx
    simpa using hstx
  · rw [ite_eq_right hroot, ite_eq_right hroot, List.filter_append, List.reverse_append, ← hst x]
    by_cases hxu : x ∈ L u <;> simp [hxu]

/-! ## Correctness and `O(‖P‖ + n²)` bound for Stage 2 (`markHQuad`, Algorithm 2) -/

private theorem quadStep_dfsTourFrom_spec {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {L : Fin T.numStates → List (Fin T.numStates)} (hL : SuffixListValid T L)
    (hne : ∀ p ∈ P, p ≠ []) :
    let nPat := ((List.finRange T.numStates).filter T.isPat).length
    ∀ k u (st : QuadState T.numStates),
      T.numStates - T.depth u ≤ k →
      (∀ w, st.inH w = true → T.str w ∈ hogVertices P) →
      (∀ w, (w = T.root ∨ T.isPat w = true) → st.inH w = true) →
      StackInvAt T L u st.sufStacks →
      let st' := (dfsTourFrom T k u).foldl (quadStep T L) st
      (∀ w, st'.inH w = true → T.str w ∈ hogVertices P) ∧
      (∀ w, st.inH w = true → st'.inH w = true) ∧
      st'.sufStacks = st.sufStacks ∧
      (∀ v, T.str u <+: T.str v → T.isPat v = true →
        ∀ x, T.isPat x = true → longestOverlap (T.str x) (T.str v) ≠ [] →
          ∃ w, T.str w = longestOverlap (T.str x) (T.str v) ∧ st'.inH w = true) ∧
      st'.steps = st.steps +
        2 * (Finset.univ.filter (fun v => T.str u <+: T.str v)).card +
        2 * (∑ v ∈ Finset.univ.filter (fun v => T.str u <+: T.str v), (L v).length) +
        nPat * (Finset.univ.filter (fun v => T.str u <+: T.str v ∧ T.isPat v = true)).card := by
  intro nPat k
  induction k with
  | zero =>
    intro u _ hk
    have := hT.depth_lt_numStates u
    omega
  | succ k ih =>
    intro u st hk hsound hbase hst
    dsimp only
    rw [dfsTourFrom_succ, List.foldl_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set patNodes := (List.finRange T.numStates).filter T.isPat
    have hmark_fold : ∀ (xs : List (Fin T.numStates)) (m : Fin T.numStates → Bool),
        (∀ x ∈ xs, T.isPat x = true) →
        (∀ w, m w = true → T.str w ∈ hogVertices P) →
        T.isPat u = true →
        let m' := xs.foldl (fun acc x =>
          match st.sufStacks x with
          | [] => acc
          | top :: _ => Function.update acc top true) m
        (∀ w, m w = true → m' w = true) ∧
        (∀ w, m' w = true → T.str w ∈ hogVertices P) ∧
        (∀ x ∈ xs, ∀ top rest, st.sufStacks x = top :: rest → m' top = true) := by
      intro xs
      induction xs with
      | nil => intro m _ hm _; exact ⟨fun _ h => h, hm, fun _ h => nomatch h⟩
      | cons x₀ xs ihx =>
        intro m hxs hm hu
        dsimp only [List.foldl_cons]
        set m₁ := match st.sufStacks x₀ with
          | [] => m
          | top :: _ => Function.update m top true
        have hm₁_mono : ∀ w, m w = true → m₁ w = true := by
          intro w hw
          dsimp only [m₁]
          cases st.sufStacks x₀ with
          | nil => exact hw
          | cons top _ => by_cases hwt : w = top <;> simp [hwt, hw]
        have hm₁_sound : ∀ w, m₁ w = true → T.str w ∈ hogVertices P := by
          intro w hw
          dsimp only [m₁] at hw
          cases hsx : st.sufStacks x₀ with
          | nil => rw [hsx] at hw; exact hm w hw
          | cons top rest =>
            rw [hsx] at hw
            by_cases hwt : w = top
            · subst hwt
              have hspec := stackTop_eq_longestOverlap hT hL hne hu hst (x := x₀)
              rw [hsx] at hspec
              exact mem_hogVertices_iff.mpr (Or.inr (Or.inl (mem_longestOverlaps_iff.mpr
                ⟨T.str x₀, (hT.isPat_iff x₀).mp hspec.1,
                  T.str u, (hT.isPat_iff u).mp hu, hspec.2.2⟩)))
            · simp only [Function.update, hwt] at hw
              exact hm w hw
        obtain ⟨h1, h2, h3⟩ := ihx m₁ (fun x hx => hxs x (List.mem_cons_of_mem x₀ hx)) hm₁_sound hu
        refine ⟨fun w hw => h1 w (hm₁_mono w hw), h2, fun x hx top rest hstx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxs'
        · apply h1
          dsimp only [m₁]
          rw [hstx]
          simp
        · exact h3 x hxs' top rest hstx
    set st_enter := quadStep T L st (.enter u)
    have henter_props :
        (∀ w, st_enter.inH w = true → T.str w ∈ hogVertices P) ∧
        (∀ w, st.inH w = true → st_enter.inH w = true) ∧
        (T.isPat u = true → ∀ x, T.isPat x = true → longestOverlap (T.str x) (T.str u) ≠ [] →
          ∃ w, T.str w = longestOverlap (T.str x) (T.str u) ∧ st_enter.inH w = true) ∧
        (∀ x, st_enter.sufStacks x = if u = T.root then st.sufStacks x
          else if x ∈ L u then u :: st.sufStacks x else st.sufStacks x) ∧
        st_enter.steps = st.steps + (if T.isPat u then nPat else 0) + (L u).length + 1 := by
      dsimp only [st_enter, quadStep]
      have hLu_root : u = T.root → (L u).length = 0 := by
        rintro rfl; rw [hL.root_empty, List.length_nil]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        split_ifs at hw with hu
        · exact (hmark_fold patNodes st.inH
            (fun x hx => (List.mem_filter.mp hx).2) hsound hu).2.1 w hw
        · exact hsound w hw
      · intro w hw
        split_ifs with hu
        · exact (hmark_fold patNodes st.inH
            (fun x hx => (List.mem_filter.mp hx).2) hsound hu).1 w hw
        · exact hw
      · intro hu x hx hne_ov
        simp only [hu, ↓reduceIte]
        have hxmem : x ∈ patNodes := List.mem_filter.mpr ⟨List.mem_finRange x, hx⟩
        have hspec := stackTop_eq_longestOverlap hT hL hne hu hst (x := x)
        cases hstk : st.sufStacks x with
        | nil =>
          rw [hstk] at hspec
          exact absurd (hspec hx) hne_ov
        | cons top rest =>
          rw [hstk] at hspec
          exact ⟨top, hspec.2.2, (hmark_fold patNodes st.inH
            (fun z hz => (List.mem_filter.mp hz).2) hsound hu).2.2 x hxmem top rest hstk⟩
      · intro x
        by_cases hroot : u = T.root
        · simp [hroot]
        · rw [ite_eq_right hroot, ite_eq_right hroot]
          exact pushOnStacks_apply u (L u) (hL.nodup u) st.sufStacks x
      · by_cases hroot : u = T.root
        · simp [hroot, hL.root_empty, nPat]
        · simp [hroot, nPat]
    obtain ⟨hsound_e, hmono_e, hmark_u, hstk_e, hsteps_e⟩ := henter_props
    have hchildren_fold : ∀ (cs : List (Fin T.numStates)) (s : QuadState T.numStates),
        cs.Nodup → (∀ c ∈ cs, c ∈ T.children u) →
        (∀ w, s.inH w = true → T.str w ∈ hogVertices P) →
        (∀ w, (w = T.root ∨ T.isPat w = true) → s.inH w = true) →
        s.sufStacks = st_enter.sufStacks →
        let s' := (cs.flatMap (dfsTourFrom T k)).foldl (quadStep T L) s
        (∀ w, s'.inH w = true → T.str w ∈ hogVertices P) ∧
        (∀ w, s.inH w = true → s'.inH w = true) ∧
        s'.sufStacks = st_enter.sufStacks ∧
        (∀ c ∈ cs, ∀ v, T.str c <+: T.str v → T.isPat v = true →
          ∀ x, T.isPat x = true → longestOverlap (T.str x) (T.str v) ≠ [] →
            ∃ w, T.str w = longestOverlap (T.str x) (T.str v) ∧ s'.inH w = true) ∧
        s'.steps = s.steps +
          2 * (∑ c ∈ cs.toFinset, (Finset.univ.filter (fun v => T.str c <+: T.str v)).card) +
          2 * (∑ c ∈ cs.toFinset,
            ∑ v ∈ Finset.univ.filter (fun v => T.str c <+: T.str v), (L v).length) +
          nPat * (∑ c ∈ cs.toFinset,
            (Finset.univ.filter (fun v => T.str c <+: T.str v ∧ T.isPat v = true)).card) := by
      intro cs
      induction cs with
      | nil =>
        intro s _ _ hs _ hstk
        refine ⟨hs, fun _ h => h, hstk, (fun _ h => nomatch h), ?_⟩
        simp only [List.flatMap_nil, List.foldl_nil, List.toFinset_nil, Finset.sum_empty,
          Nat.mul_zero, Nat.add_zero]
      | cons c cs ihc =>
        intro s hnd hmem hs hba hstk
        rw [List.nodup_cons] at hnd
        have hc : c ∈ T.children u := hmem c List.mem_cons_self
        have hdc := hT.depth_child hc
        rw [List.flatMap_cons, List.foldl_append]
        obtain ⟨hs1, hm1, hst1, hmk1, hstep1⟩ :=
          ih c s (by omega) hs hba (hstk ▸ stackInvAt_child hT hc hst hstk_e)
        obtain ⟨hs2, hm2, hst2, hmk2, hstep2⟩ :=
          ihc _ hnd.2 (fun c' hc' => hmem c' (List.mem_cons_of_mem c hc'))
            hs1 (fun w hw => hm1 w (hba w hw)) (hst1.trans hstk)
        have hcnot : c ∉ cs.toFinset := by simpa using hnd.1
        refine ⟨hs2, fun w hw => hm2 w (hm1 w hw), hst2, ?_, ?_⟩
        · intro c' hc' v hcv hv x hx hne_ov
          rcases List.mem_cons.mp hc' with rfl | hcs'
          · obtain ⟨w, hw, hmark⟩ := hmk1 v hcv hv x hx hne_ov
            exact ⟨w, hw, hm2 w hmark⟩
          · exact hmk2 c' hcs' v hcv hv x hx hne_ov
        · rw [List.toFinset_cons, Finset.sum_insert hcnot, Finset.sum_insert hcnot,
            Finset.sum_insert hcnot, hstep2, hstep1]
          ring
    obtain ⟨hsound_c, hmono_c, hstk_c, hmark_c, hsteps_c⟩ :=
      hchildren_fold (T.children u) st_enter (hT.children_nodup u) (fun _ h => h)
        hsound_e (fun w hw => hmono_e w (hbase w hw)) rfl
    obtain ⟨hsub_part, hdisj_c, hunotmem⟩ := subtree_partition hT u
    have hcard_eq :
        (Finset.univ.filter (fun v => T.str u <+: T.str v)).card =
          1 + ∑ c ∈ (T.children u).toFinset,
            (Finset.univ.filter (fun v => T.str c <+: T.str v)).card := by
      rw [hsub_part, Finset.card_insert_of_notMem hunotmem, Finset.card_biUnion hdisj_c]
      omega
    have hsumL_eq :
        (∑ v ∈ Finset.univ.filter (fun v => T.str u <+: T.str v), (L v).length) =
          (L u).length + ∑ c ∈ (T.children u).toFinset,
            ∑ v ∈ Finset.univ.filter (fun v => T.str c <+: T.str v), (L v).length := by
      rw [hsub_part, Finset.sum_insert hunotmem, Finset.sum_biUnion hdisj_c]
    have hpat_part :
        Finset.univ.filter (fun v => T.str u <+: T.str v ∧ T.isPat v = true) =
          (Finset.univ.filter (fun v => T.str u <+: T.str v)).filter
            (fun v => T.isPat v = true) := by
      ext v; simp
    have hpat_card :
        (Finset.univ.filter (fun v => T.str u <+: T.str v ∧ T.isPat v = true)).card =
          (if T.isPat u = true then 1 else 0) + ∑ c ∈ (T.children u).toFinset,
            (Finset.univ.filter (fun v => T.str c <+: T.str v ∧ T.isPat v = true)).card := by
      rw [hpat_part, hsub_part, Finset.filter_insert]
      have hbi : ((T.children u).toFinset.biUnion
          (fun c => Finset.univ.filter (fun v => T.str c <+: T.str v))).filter
            (fun v => T.isPat v = true) =
          (T.children u).toFinset.biUnion
            (fun c => Finset.univ.filter (fun v => T.str c <+: T.str v ∧ T.isPat v = true)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨c, hc, hcv⟩, hp⟩ => ⟨c, hc, hcv, hp⟩,
          fun ⟨c, hc, hcv, hp⟩ => ⟨⟨c, hc, hcv⟩, hp⟩⟩
      have hdisj_p : Set.PairwiseDisjoint (T.children u).toFinset
          (fun c => Finset.univ.filter (fun v => T.str c <+: T.str v ∧ T.isPat v = true)) :=
        fun c₁ hc₁ c₂ hc₂ hne =>
          (hdisj_c hc₁ hc₂ hne).mono
            (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.1⟩)
            (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.1⟩)
      have hunot_p : u ∉ (T.children u).toFinset.biUnion
          (fun c => Finset.univ.filter (fun v => T.str c <+: T.str v ∧ T.isPat v = true)) :=
        fun h => hunotmem (by
          rw [Finset.mem_biUnion] at h ⊢
          obtain ⟨c, hc, hv⟩ := h
          exact ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hv).2.1⟩⟩)
      rw [hbi]
      split_ifs with hpu
      · rw [Finset.card_insert_of_notMem hunot_p, Finset.card_biUnion hdisj_p]; omega
      · rw [Finset.card_biUnion hdisj_p]; omega
    have hLu_root : u = T.root → (L u).length = 0 := by
      rintro rfl; rw [hL.root_empty, List.length_nil]
    refine ⟨hsound_c, fun w hw => hmono_c w (hmono_e w hw), ?_, ?_, ?_⟩
    · dsimp only [quadStep]
      funext x
      split_ifs with hroot
      · rw [congrFun hstk_c x, hstk_e x, ite_eq_left hroot]
      · rw [popFromStacks_apply (L u) (hL.nodup u), congrFun hstk_c x, hstk_e x,
          ite_eq_right hroot]
        by_cases hxu : x ∈ L u <;> simp [hxu]
    · intro v huv hv x hx hne_ov
      have hv_mem : v ∈ Finset.univ.filter (fun v => T.str u <+: T.str v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩
      rw [hsub_part, Finset.mem_insert, Finset.mem_biUnion] at hv_mem
      rcases hv_mem with rfl | ⟨c, hc, hvc⟩
      · obtain ⟨w, hw, hmark⟩ := hmark_u hv x hx hne_ov
        exact ⟨w, hw, hmono_c w hmark⟩
      · exact hmark_c c (List.mem_toFinset.mp hc) v (Finset.mem_filter.mp hvc).2 hv x hx hne_ov
    · dsimp only [quadStep]
      rw [hsteps_c, hsteps_e, hcard_eq, hsumL_eq, hpat_card]
      by_cases hroot : u = T.root <;> by_cases hpat : T.isPat u = true
      · subst hroot; simp [hpat, hLu_root rfl]; ring
      · subst hroot; simp [hpat, hLu_root rfl]; ring
      · simp [hroot, hpat]; ring
      · simp [hroot, hpat]; ring

/-- **Correctness and `O(‖P‖ + n²)` operation bound for Stage 2 (`markHQuad`, Algorithm 2
`\label{alg:HOG}`, `main.tex:229-283`):**
`markHQuad T L` marks `inH u = true ↔ T.str u ∈ hogVertices P` in at most
`4 * ‖P‖ + n² + 2` elementary operations (where `n = |{u | isPat u}| ≤ |P|`). -/
theorem markHQuad_correct_and_quad {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {L : Fin T.numStates → List (Fin T.numStates)} (hL : SuffixListValid T L)
    (hne : ∀ p ∈ P, p ≠ []) :
    let res := markHQuad T L
    let nPat := ((List.finRange T.numStates).filter T.isPat).length
    (∀ u, res.inH u = true ↔ T.str u ∈ hogVertices P) ∧
    res.steps ≤ 4 * totalLen P + nPat * nPat + 2 := by
  have hsound0 : ∀ w, (QuadState.init T).inH w = true → T.str w ∈ hogVertices P := by
    intro u hu
    simp only [QuadState.init, Bool.or_eq_true, beq_iff_eq] at hu
    rcases hu with rfl | hpat
    · rw [hT.str_root]; exact nil_mem_hogVertices P
    · exact mem_hogVertices_of_mem ((hT.isPat_iff u).mp hpat)
  have hbase0 : ∀ w, (w = T.root ∨ T.isPat w = true) → (QuadState.init T).inH w = true := by
    intro u hu
    simp only [QuadState.init, Bool.or_eq_true, beq_iff_eq]
    exact hu
  have hst0 : StackInvAt T L T.root (QuadState.init T).sufStacks := by
    intro x
    simp [QuadState.init, strictNonemptyAncestors_root]
  obtain ⟨hsound, hmono, _, hmark, hsteps⟩ :=
    quadStep_dfsTourFrom_spec hT hL hne T.numStates T.root (QuadState.init T)
      (by rw [hT.depth_root]; omega) hsound0 hbase0 hst0
  have hfilt_root : Finset.univ.filter (fun v : Fin T.numStates => T.str T.root <+: T.str v) =
      Finset.univ := by
    ext v; simp [hT.str_root]
  have hfilt_pat :
      (Finset.univ.filter
        (fun v : Fin T.numStates => T.str T.root <+: T.str v ∧ T.isPat v = true)).card =
        ((List.finRange T.numStates).filter T.isPat).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1
    ext v
    simp [hT.str_root]
  rw [hfilt_root, hfilt_pat, Finset.card_univ, Fintype.card_fin] at hsteps
  have hsumL := sum_length_suffixLists_le hT hL
  have hN := hT.numStates_le
  refine ⟨fun u => ⟨hsound u, fun hu => ?_⟩, ?_⟩
  · rcases mem_hogVertices_iff.mp hu with huP | huOv | hu0
    · exact hmono u (hbase0 u (Or.inr ((hT.isPat_iff u).mpr huP)))
    · obtain ⟨p₁, hp₁, p₂, hp₂, hov⟩ := mem_longestOverlaps_iff.mp huOv
      by_cases hne_u : T.str u = []
      · exact hmono u (hbase0 u (Or.inl (hT.str_eq_nil_iff.mp hne_u)))
      · obtain ⟨x, hxstr⟩ := hT.str_surj p₁ (isNode_of_mem hp₁)
        obtain ⟨v, hvstr⟩ := hT.str_surj p₂ (isNode_of_mem hp₂)
        have hxpat : T.isPat x = true := (hT.isPat_iff x).mpr (hxstr.symm ▸ hp₁)
        have hvpat : T.isPat v = true := (hT.isPat_iff v).mpr (hvstr.symm ▸ hp₂)
        have hpref : T.str T.root <+: T.str v := by rw [hT.str_root]; exact List.nil_prefix
        have hov' : T.str u = longestOverlap (T.str x) (T.str v) := by
          rw [hxstr, hvstr]; exact hov
        obtain ⟨w, hw, hwinH⟩ := hmark v hpref hvpat x hxpat (hov' ▸ hne_u)
        exact (hT.str_inj (hw.trans hov'.symm)) ▸ hwinH
    · exact hmono u (hbase0 u (Or.inl (hT.str_eq_nil_iff.mp hu0)))
  · dsimp only [markHQuad]
    rw [dfsTour_eq, hsteps]
    dsimp only [QuadState.init]
    omega

/-! ## Correctness and `O(‖P‖)` bound for Stage 3 (`markHOpt`, repaired Algorithm 3) -/

private theorem optDrainCalS_spec {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {L : Fin T.numStates → List (Fin T.numStates)} (hL : SuffixListValid T L)
    (hne : ∀ p ∈ P, p ≠ []) {v : Fin T.numStates} (hv : T.isPat v = true)
    {st : OptState T.numStates} (hinv : OptInv P T L st) (hst : StackInvAt T L v st.sufStacks) :
    let st' := optDrainCalS st
    OptInv P T L st' ∧
    st'.sufStacks = st.sufStacks ∧
    st'.calS = [] ∧
    (∀ u, st.inH u = true → st'.inH u = true) ∧
    (∀ x top rest, st.sufStacks x = top :: rest → st'.inH top = true) ∧
    st'.calSPushes = st.calSPushes ∧
    st'.calSPops = st.calSPops + st.calS.length ∧
    st'.steps = st.steps + st.calS.length := by
  have hfold : ∀ (xs : List (Fin T.numStates)) (s : OptState T.numStates),
      xs.Nodup → s.calS = [] → s.sufStacks = st.sufStacks →
      (∀ u, s.inH u = true → T.str u ∈ hogVertices P) →
      (∀ x, s.inS x = true → x ∈ xs) →
      let s' := xs.foldl optDrainStep s
      s'.sufStacks = s.sufStacks ∧ s'.calS = [] ∧
      (∀ u, s.inH u = true → s'.inH u = true) ∧
      (∀ u, s'.inH u = true → T.str u ∈ hogVertices P) ∧
      (∀ x, s'.inS x = false) ∧
      (∀ x ∈ xs, ∀ top rest, s.sufStacks x = top :: rest → s'.inH top = true) ∧
      s'.calSPushes = s.calSPushes ∧
      s'.calSPops = s.calSPops + xs.length ∧
      s'.steps = s.steps + xs.length := by
    intro xs
    induction xs with
    | nil =>
      intro s _ hcal _ hsound hinS
      refine ⟨rfl, hcal, fun _ h => h, hsound, fun x => ?_, (fun _ h => nomatch h), rfl, rfl, rfl⟩
      dsimp only [List.foldl_nil]
      cases h : s.inS x
      · rfl
      · exact absurd (hinS x h) List.not_mem_nil
    | cons x₀ xs ih =>
      intro s hnd hcal hst_eq hsound hinS
      rw [List.nodup_cons] at hnd
      dsimp only [List.foldl_cons]
      set s₁ : OptState T.numStates := optDrainStep s x₀
      have hmono₁ : ∀ u, s.inH u = true → s₁.inH u = true := by
        intro u hu
        dsimp only [s₁, optDrainStep]
        cases s.sufStacks x₀ with
        | nil => exact hu
        | cons top _ =>
          by_cases hut : u = top <;> simp [hut, hu]
      have hsound₁ : ∀ u, s₁.inH u = true → T.str u ∈ hogVertices P := by
        intro u hu
        dsimp only [s₁, optDrainStep] at hu
        cases hsx : s.sufStacks x₀ with
        | nil =>
          rw [hsx] at hu
          exact hsound u hu
        | cons top rest =>
          rw [hsx] at hu
          by_cases hut : u = top
          · subst hut
            have hspec := stackTop_eq_longestOverlap hT hL hne hv hst (x := x₀)
            rw [← hst_eq, hsx] at hspec
            obtain ⟨hx₀, _, hov⟩ := hspec
            exact mem_hogVertices_iff.mpr (Or.inr (Or.inl (mem_longestOverlaps_iff.mpr
              ⟨T.str x₀, (hT.isPat_iff x₀).mp hx₀, T.str v, (hT.isPat_iff v).mp hv, hov⟩)))
          · simp only [Function.update, hut] at hu
            exact hsound u hu
      have hinS₁ : ∀ x, s₁.inS x = true → x ∈ xs := by
        intro x hx
        dsimp only [s₁, optDrainStep] at hx
        by_cases hxx : x = x₀
        · subst hxx; simp at hx
        · simp only [Function.update, hxx] at hx
          exact (List.mem_cons.mp (hinS x hx)).resolve_left hxx
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        ih s₁ hnd.2 hcal hst_eq hsound₁ hinS₁
      refine ⟨h1, h2, fun u hu => h3 u (hmono₁ u hu), h4, h5, ?_, h7, ?_, ?_⟩
      · intro x hx top rest hstx
        rcases List.mem_cons.mp hx with rfl | hxs'
        · apply h3
          dsimp only [s₁, optDrainStep]
          rw [hstx]
          simp
        · exact h6 x hxs' top rest hstx
      · simp only [List.length_cons, s₁, optDrainStep] at h8 ⊢; omega
      · simp only [List.length_cons, s₁, optDrainStep] at h9 ⊢; omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    hfold st.calS { st with calS := [] } hinv.calS_nodup rfl rfl hinv.sound
      (fun x hx => (hinv.inS_iff x).mp hx)
  dsimp only [optDrainCalS]
  refine ⟨?_, h1, h2, h3, ?_, h7, h8, h9⟩
  · refine ⟨h4, fun u hu => h3 u (hinv.base_marked u hu), by rw [h2]; exact List.nodup_nil,
      fun x => by rw [h2, h5]; simp, ?_, ?_, ?_⟩
    · intro x top rest hstx hfalse
      rw [h1] at hstx
      by_cases hprev : st.inH top = true
      · exact absurd (h3 top hprev) (by rw [hfalse]; decide)
      · have hprev_f : st.inH top = false := Bool.eq_false_iff.mpr hprev
        have hmem : x ∈ st.calS := hinv.cover x top rest hstx hprev_f
        have htrue := h6 x hmem top rest hstx
        exact absurd htrue (by rw [hfalse]; decide)
    · rw [h2, List.length_nil, h7, h8]
      dsimp only
      have := hinv.balance
      omega
    · rw [h8, h9]
      dsimp only
      have := hinv.pops_le_steps
      omega
  · intro x top rest hstx
    by_cases hprev : st.inH top = true
    · exact h3 top hprev
    · exact h6 x (hinv.cover x top rest hstx (Bool.eq_false_iff.mpr hprev)) top rest hstx

private theorem optPushList_spec {P : List (List α)} {T : ACTrieRep α}
    {L : Fin T.numStates → List (Fin T.numStates)}
    (v : Fin T.numStates) (xs : List (Fin T.numStates)) (hnd : xs.Nodup)
    {st : OptState T.numStates} (hinv : OptInv P T L st) :
    let st' := optPushList v xs st
    OptInv P T L st' ∧
    st'.inH = st.inH ∧
    (∀ x, st'.sufStacks x = if x ∈ xs then v :: st.sufStacks x else st.sufStacks x) ∧
    st'.calSPushes ≤ st.calSPushes + xs.length ∧
    st'.calSPops = st.calSPops ∧
    st'.steps = st.steps + xs.length := by
  unfold optPushList
  induction xs generalizing st with
  | nil =>
    refine ⟨hinv, rfl, fun _ => by simp, Nat.le_refl _, rfl, rfl⟩
  | cons x₀ xs ih =>
    rw [List.nodup_cons] at hnd
    dsimp only [List.foldl_cons]
    set st₁ : OptState T.numStates := optPushStep v st x₀
    have hstep_inv : OptInv P T L st₁ := by
      dsimp only [st₁, optPushStep]
      split_ifs with hinS
      · refine ⟨hinv.sound, hinv.base_marked, hinv.calS_nodup, hinv.inS_iff, ?_, hinv.balance,
          by dsimp only; have := hinv.pops_le_steps; omega⟩
        intro x top rest hstx hfalse
        by_cases hxx : x = x₀
        · subst hxx
          exact (hinv.inS_iff x).mp hinS
        · simp only [Function.update, hxx] at hstx
          exact hinv.cover x top rest hstx hfalse
      · have hnotmem : x₀ ∉ st.calS := fun hm => hinS ((hinv.inS_iff x₀).mpr hm)
        refine ⟨hinv.sound, hinv.base_marked, List.nodup_cons.mpr ⟨hnotmem, hinv.calS_nodup⟩,
          ?_, ?_, ?_, by dsimp only; have := hinv.pops_le_steps; omega⟩
        · intro x
          by_cases hxx : x = x₀
          · subst hxx; simp
          · simp [Function.update, hxx, hinv.inS_iff]
        · intro x top rest hstx hfalse
          by_cases hxx : x = x₀
          · subst hxx; exact List.mem_cons_self
          · simp only [Function.update, hxx] at hstx
            exact List.mem_cons_of_mem x₀ (hinv.cover x top rest hstx hfalse)
        · simp only [List.length_cons]
          have := hinv.balance
          omega
    have hst₁_inH : st₁.inH = st.inH := by dsimp only [st₁, optPushStep]; split_ifs <;> rfl
    have hst₁_stk : st₁.sufStacks = Function.update st.sufStacks x₀ (v :: st.sufStacks x₀) := by
      dsimp only [st₁, optPushStep]; split_ifs <;> rfl
    have hst₁_pushes : st₁.calSPushes ≤ st.calSPushes + 1 := by
      dsimp only [st₁, optPushStep]; split_ifs <;> dsimp only <;> omega
    have hst₁_pops : st₁.calSPops = st.calSPops := by
      dsimp only [st₁, optPushStep]; split_ifs <;> rfl
    have hst₁_steps : st₁.steps = st.steps + 1 := by
      dsimp only [st₁, optPushStep]; split_ifs <;> rfl
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hnd.2 hstep_inv
    refine ⟨h1, h2.trans hst₁_inH, ?_, ?_, h5.trans hst₁_pops, ?_⟩
    · intro x
      rw [h3 x, hst₁_stk]
      by_cases hxx : x = x₀
      · subst hxx
        simp [hnd.1]
      · simp [hxx]
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

private theorem optPopList_spec {P : List (List α)} {T : ACTrieRep α}
    {L : Fin T.numStates → List (Fin T.numStates)}
    (xs : List (Fin T.numStates)) (hnd : xs.Nodup)
    {st : OptState T.numStates} (hinv : OptInv P T L st) :
    let st' := optPopList xs st
    OptInv P T L st' ∧
    st'.inH = st.inH ∧
    (∀ x, st'.sufStacks x = if x ∈ xs then (st.sufStacks x).tail else st.sufStacks x) ∧
    st'.calSPushes ≤ st.calSPushes + xs.length ∧
    st'.calSPops = st.calSPops ∧
    st'.steps = st.steps + xs.length := by
  unfold optPopList
  induction xs generalizing st with
  | nil =>
    refine ⟨hinv, rfl, fun _ => by simp, Nat.le_refl _, rfl, rfl⟩
  | cons x₀ xs ih =>
    rw [List.nodup_cons] at hnd
    dsimp only [List.foldl_cons]
    set st₁ : OptState T.numStates := optPopStep st x₀
    have hstep_inv : OptInv P T L st₁ := by
      dsimp only [st₁, optPopStep]
      cases htail : (st.sufStacks x₀).tail with
      | nil =>
        refine ⟨hinv.sound, hinv.base_marked, hinv.calS_nodup, hinv.inS_iff, ?_, hinv.balance,
          by dsimp only; have := hinv.pops_le_steps; omega⟩
        intro x top rest hstx hfalse
        by_cases hxx : x = x₀
        · subst hxx
          simp only [Function.update] at hstx
          cases hstx
        · simp only [Function.update, hxx] at hstx
          exact hinv.cover x top rest hstx hfalse
      | cons top₀ rest₀ =>
        dsimp only
        split_ifs with hcond
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          have hnotmem : x₀ ∉ st.calS := fun hm => by
            have := (hinv.inS_iff x₀).mpr hm
            rw [hcond.2] at this
            cases this
          refine ⟨hinv.sound, hinv.base_marked, List.nodup_cons.mpr ⟨hnotmem, hinv.calS_nodup⟩,
            ?_, ?_, ?_, by dsimp only; have := hinv.pops_le_steps; omega⟩
          · intro x
            by_cases hxx : x = x₀
            · subst hxx; simp
            · simp [Function.update, hxx, hinv.inS_iff]
          · intro x top rest hstx hfalse
            by_cases hxx : x = x₀
            · subst hxx; exact List.mem_cons_self
            · simp only [Function.update, hxx] at hstx
              exact List.mem_cons_of_mem x₀ (hinv.cover x top rest hstx hfalse)
          · simp only [List.length_cons]
            have := hinv.balance
            omega
        · refine ⟨hinv.sound, hinv.base_marked, hinv.calS_nodup, hinv.inS_iff, ?_, hinv.balance,
            by dsimp only; have := hinv.pops_le_steps; omega⟩
          intro x top rest hstx hfalse
          dsimp only at hfalse
          by_cases hxx : x = x₀
          · subst hxx
            simp only [Function.update] at hstx
            obtain ⟨rfl, _⟩ := List.cons.inj hstx
            have hinS : st.inS x = true := by
              by_contra hnf
              have hff : st.inS x = false := Bool.eq_false_iff.mpr hnf
              apply hcond
              simp [hfalse, hff]
            exact (hinv.inS_iff x).mp hinS
          · simp only [Function.update, hxx] at hstx
            exact hinv.cover x top rest hstx hfalse
    have hst₁_inH : st₁.inH = st.inH := by
      dsimp only [st₁, optPopStep]; cases (st.sufStacks x₀).tail with
      | nil => rfl
      | cons _ _ => dsimp only; split_ifs <;> rfl
    have hst₁_stk : st₁.sufStacks = Function.update st.sufStacks x₀ (st.sufStacks x₀).tail := by
      dsimp only [st₁, optPopStep]; cases htail : (st.sufStacks x₀).tail with
      | nil => rfl
      | cons _ _ => dsimp only; split_ifs <;> rfl
    have hst₁_pushes : st₁.calSPushes ≤ st.calSPushes + 1 := by
      dsimp only [st₁, optPopStep]; cases (st.sufStacks x₀).tail with
      | nil => exact Nat.le_succ _
      | cons _ _ => dsimp only; split_ifs <;> dsimp only <;> omega
    have hst₁_pops : st₁.calSPops = st.calSPops := by
      dsimp only [st₁, optPopStep]; cases (st.sufStacks x₀).tail with
      | nil => rfl
      | cons _ _ => dsimp only; split_ifs <;> rfl
    have hst₁_steps : st₁.steps = st.steps + 1 := by
      dsimp only [st₁, optPopStep]; cases (st.sufStacks x₀).tail with
      | nil => rfl
      | cons _ _ => dsimp only; split_ifs <;> rfl
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hnd.2 hstep_inv
    refine ⟨h1, h2.trans hst₁_inH, ?_, ?_, h5.trans hst₁_pops, ?_⟩
    · intro x
      rw [h3 x, hst₁_stk]
      by_cases hxx : x = x₀
      · subst hxx
        simp [hnd.1]
      · simp [hxx]
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

private theorem optStep_dfsTourFrom_spec {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {L : Fin T.numStates → List (Fin T.numStates)} (hL : SuffixListValid T L)
    (hne : ∀ p ∈ P, p ≠ []) :
    ∀ k u (st : OptState T.numStates),
      T.numStates - T.depth u ≤ k →
      OptInv P T L st →
      StackInvAt T L u st.sufStacks →
      let st' := (dfsTourFrom T k u).foldl (optStep T L) st
      OptInv P T L st' ∧
      st'.sufStacks = st.sufStacks ∧
      (∀ w, st.inH w = true → st'.inH w = true) ∧
      (∀ v, (T.str u <+: T.str v) → T.isPat v = true →
        ∀ x, T.isPat x = true → longestOverlap (T.str x) (T.str v) ≠ [] →
          ∃ w, T.str w = longestOverlap (T.str x) (T.str v) ∧ st'.inH w = true) ∧
      st'.calSPushes ≤ st.calSPushes +
        2 * (∑ v ∈ Finset.univ.filter (fun v => T.str u <+: T.str v), (L v).length) ∧
      st'.steps - st'.calSPops ≤ (st.steps - st.calSPops) +
        2 * (Finset.univ.filter (fun v => T.str u <+: T.str v)).card +
        2 * (∑ v ∈ Finset.univ.filter (fun v => T.str u <+: T.str v), (L v).length) := by
  intro k
  induction k with
  | zero =>
    intro u _ hk
    have hlt := hT.depth_lt_numStates u
    omega
  | succ k ih =>
    intro u st hk hinv hst
    dsimp only
    rw [dfsTourFrom_succ, List.foldl_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st₁ := if T.isPat u then optDrainCalS st else st
    have hst₁_props :
        OptInv P T L st₁ ∧ st₁.sufStacks = st.sufStacks ∧
        (∀ w, st.inH w = true → st₁.inH w = true) ∧
        (T.isPat u = true → ∀ x, T.isPat x = true → longestOverlap (T.str x) (T.str u) ≠ [] →
          ∃ w, T.str w = longestOverlap (T.str x) (T.str u) ∧ st₁.inH w = true) ∧
        st₁.calSPushes = st.calSPushes ∧
        st₁.steps - st₁.calSPops = st.steps - st.calSPops := by
      dsimp only [st₁]
      split_ifs with hpat
      · obtain ⟨hi1, hs1, _, hm1, htop1, hp1, hpo1, hst1⟩ :=
          optDrainCalS_spec hT hL hne hpat hinv hst
        refine ⟨hi1, hs1, hm1, fun _ x hx hne_ov => ?_, hp1, ?_⟩
        · have hspec := stackTop_eq_longestOverlap hT hL hne hpat hst (x := x)
          cases hstk : st.sufStacks x with
          | nil =>
            rw [hstk] at hspec
            exact absurd (hspec hx) hne_ov
          | cons top rest =>
            rw [hstk] at hspec
            exact ⟨top, hspec.2.2, htop1 x top rest hstk⟩
        · have := hinv.pops_le_steps
          omega
      · exact ⟨hinv, rfl, fun _ h => h, fun h => absurd h hpat, rfl, rfl⟩
    obtain ⟨hinv₁, hstk₁, hmono₁, hmark_u, hpush₁, hdiff₁⟩ := hst₁_props
    set st₂ := if u = T.root then st₁ else optPushList u (L u) st₁
    have hst₂_props :
        OptInv P T L st₂ ∧ st₂.inH = st₁.inH ∧
        (∀ x, st₂.sufStacks x = if u = T.root then st.sufStacks x
          else if x ∈ L u then u :: st.sufStacks x else st.sufStacks x) ∧
        st₂.calSPushes ≤ st.calSPushes + (L u).length ∧
        st₂.calSPops = st₁.calSPops ∧
        st₂.steps = st₁.steps + if u = T.root then 0 else (L u).length := by
      dsimp only [st₂]
      split_ifs with hroot
      · exact ⟨hinv₁, rfl, fun x => by rw [hstk₁], by omega, rfl, by omega⟩
      · obtain ⟨hi2, hinH2, hst2, hp2, hpo2, hstep2⟩ :=
          optPushList_spec u (L u) (hL.nodup u) hinv₁
        refine ⟨hi2, hinH2, fun x => by rw [hst2, hstk₁], by omega, hpo2, hstep2⟩
    obtain ⟨hinv₂, hinH₂, hstk₂, hpush₂, hpops₂, hsteps₂⟩ := hst₂_props
    set st_enter : OptState T.numStates := { st₂ with steps := st₂.steps + 1 }
    have hinv_enter : OptInv P T L st_enter :=
      ⟨hinv₂.sound, hinv₂.base_marked, hinv₂.calS_nodup, hinv₂.inS_iff, hinv₂.cover,
        hinv₂.balance, by dsimp only [st_enter]; have := hinv₂.pops_le_steps; omega⟩
    have hchildren_fold : ∀ (cs : List (Fin T.numStates)) (s : OptState T.numStates),
        cs.Nodup → (∀ c ∈ cs, c ∈ T.children u) →
        OptInv P T L s → s.sufStacks = st_enter.sufStacks →
        let s' := (cs.flatMap (dfsTourFrom T k)).foldl (optStep T L) s
        OptInv P T L s' ∧
        s'.sufStacks = st_enter.sufStacks ∧
        (∀ w, s.inH w = true → s'.inH w = true) ∧
        (∀ c ∈ cs, ∀ v, T.str c <+: T.str v → T.isPat v = true →
          ∀ x, T.isPat x = true → longestOverlap (T.str x) (T.str v) ≠ [] →
            ∃ w, T.str w = longestOverlap (T.str x) (T.str v) ∧ s'.inH w = true) ∧
        s'.calSPushes ≤ s.calSPushes +
          2 * (∑ c ∈ cs.toFinset,
            ∑ v ∈ Finset.univ.filter (fun v => T.str c <+: T.str v), (L v).length) ∧
        s'.steps - s'.calSPops ≤ (s.steps - s.calSPops) +
          2 * (∑ c ∈ cs.toFinset, (Finset.univ.filter (fun v => T.str c <+: T.str v)).card) +
          2 * (∑ c ∈ cs.toFinset,
            ∑ v ∈ Finset.univ.filter (fun v => T.str c <+: T.str v), (L v).length) := by
      intro cs
      induction cs with
      | nil =>
        intro s _ _ hi hs
        refine ⟨hi, hs, fun _ h => h, (fun _ h => nomatch h), ?_, ?_⟩
        · simp only [List.flatMap_nil, List.foldl_nil, List.toFinset_nil, Finset.sum_empty,
            Nat.mul_zero, Nat.add_zero, le_refl]
        · simp only [List.flatMap_nil, List.foldl_nil, List.toFinset_nil, Finset.sum_empty,
            Nat.mul_zero, Nat.add_zero, le_refl]
      | cons c cs ihc =>
        intro s hnd hmem hi hs
        rw [List.nodup_cons] at hnd
        have hc : c ∈ T.children u := hmem c List.mem_cons_self
        have hdc := hT.depth_child hc
        have hkc : T.numStates - T.depth c ≤ k := by omega
        rw [List.flatMap_cons, List.foldl_append]
        obtain ⟨hi1, hs1, hm1, hmk1, hp1, hd1⟩ :=
          ih c s hkc hi (hs ▸ stackInvAt_child hT hc hst hstk₂)
        obtain ⟨hi2, hs2, hm2, hmk2, hp2, hd2⟩ :=
          ihc _ hnd.2 (fun c' hc' => hmem c' (List.mem_cons_of_mem c hc')) hi1 (hs1.trans hs)
        have hcnot : c ∉ cs.toFinset := by simpa using hnd.1
        refine ⟨hi2, hs2, fun w hw => hm2 w (hm1 w hw), ?_, ?_, ?_⟩
        · intro c' hc' v hcv hv x hx hne_ov
          rcases List.mem_cons.mp hc' with rfl | hcs'
          · obtain ⟨w, hw, hmark⟩ := hmk1 v hcv hv x hx hne_ov
            exact ⟨w, hw, hm2 w hmark⟩
          · exact hmk2 c' hcs' v hcv hv x hx hne_ov
        · rw [List.toFinset_cons, Finset.sum_insert hcnot]
          omega
        · rw [List.toFinset_cons, Finset.sum_insert hcnot, Finset.sum_insert hcnot]
          omega
    obtain ⟨hinv_c, hst_c, hmono_c, hmark_c, hpush_c, hdiff_c⟩ :=
      hchildren_fold (T.children u) st_enter (hT.children_nodup u) (fun _ h => h) hinv_enter rfl
    set st_after_c := ((T.children u).flatMap (dfsTourFrom T k)).foldl (optStep T L) st_enter
    set st_pop := if u = T.root then st_after_c else optPopList (L u) st_after_c
    have hst_pop_props :
        OptInv P T L st_pop ∧ st_pop.inH = st_after_c.inH ∧
        st_pop.sufStacks = st.sufStacks ∧
        st_pop.calSPushes ≤ st_after_c.calSPushes + (L u).length ∧
        st_pop.calSPops = st_after_c.calSPops ∧
        st_pop.steps = st_after_c.steps + if u = T.root then 0 else (L u).length := by
      dsimp only [st_pop]
      split_ifs with hroot
      · refine ⟨hinv_c, rfl, ?_, by omega, rfl, by omega⟩
        funext x
        have h1 := congrFun hst_c x
        change st_after_c.sufStacks x = st₂.sufStacks x at h1
        rw [h1, hstk₂ x, ite_eq_left hroot]
      · obtain ⟨hi3, hinH3, hst3, hp3, hpo3, hstep3⟩ :=
          optPopList_spec (L u) (hL.nodup u) hinv_c
        refine ⟨hi3, hinH3, ?_, hp3, hpo3, hstep3⟩
        funext x
        rw [hst3 x]
        have h1 := congrFun hst_c x
        change st_after_c.sufStacks x = st₂.sufStacks x at h1
        rw [h1, hstk₂ x, ite_eq_right hroot]
        by_cases hxu : x ∈ L u <;> simp [hxu]
    obtain ⟨hinv_p, hinH_p, hstk_p, hpush_p, hpops_p, hsteps_p⟩ := hst_pop_props
    set st_fin : OptState T.numStates := { st_pop with steps := st_pop.steps + 1 }
    have hinv_fin : OptInv P T L st_fin :=
      ⟨hinv_p.sound, hinv_p.base_marked, hinv_p.calS_nodup, hinv_p.inS_iff, hinv_p.cover,
        hinv_p.balance, by dsimp only [st_fin]; have := hinv_p.pops_le_steps; omega⟩
    obtain ⟨hsub_part, hdisj_children, hunotmem⟩ := subtree_partition hT u
    have hcard_eq :
        (Finset.univ.filter (fun v => T.str u <+: T.str v)).card =
          1 + ∑ c ∈ (T.children u).toFinset,
            (Finset.univ.filter (fun v => T.str c <+: T.str v)).card := by
      rw [hsub_part, Finset.card_insert_of_notMem hunotmem,
        Finset.card_biUnion hdisj_children]
      omega
    have hsumL_eq :
        (∑ v ∈ Finset.univ.filter (fun v => T.str u <+: T.str v), (L v).length) =
          (L u).length + ∑ c ∈ (T.children u).toFinset,
            ∑ v ∈ Finset.univ.filter (fun v => T.str c <+: T.str v), (L v).length := by
      rw [hsub_part, Finset.sum_insert hunotmem, Finset.sum_biUnion hdisj_children]
    refine ⟨hinv_fin, hstk_p, ?_, ?_, ?_, ?_⟩
    · intro w hw
      change st_pop.inH w = true
      rw [hinH_p]
      exact hmono_c w (hinH₂.symm ▸ hmono₁ w hw)
    · intro v huv hv x hx hne_ov
      have hv_mem : v ∈ Finset.univ.filter (fun v => T.str u <+: T.str v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩
      rw [hsub_part, Finset.mem_insert, Finset.mem_biUnion] at hv_mem
      rcases hv_mem with rfl | ⟨c, hc, hvc⟩
      · obtain ⟨w, hw, hmark⟩ := hmark_u hv x hx hne_ov
        exact ⟨w, hw,
          by change st_pop.inH w = true; rw [hinH_p]; exact hmono_c w (hinH₂.symm ▸ hmark)⟩
      · obtain ⟨w, hw, hmark⟩ := hmark_c c (List.mem_toFinset.mp hc) v
          (Finset.mem_filter.mp hvc).2 hv x hx hne_ov
        exact ⟨w, hw, by change st_pop.inH w = true; rw [hinH_p]; exact hmark⟩
    · change st_pop.calSPushes ≤ _
      rw [hsumL_eq]
      have : st_enter.calSPushes = st₂.calSPushes := rfl
      omega
    · change st_pop.steps + 1 - st_pop.calSPops ≤ _
      rw [hcard_eq, hsumL_eq, hpops_p, hsteps_p]
      have hle_c := hinv_c.pops_le_steps
      have hle_1 := hinv₁.pops_le_steps
      have hle_e : st_enter.steps = st₂.steps + 1 := rfl
      have hle_ep : st_enter.calSPops = st₂.calSPops := rfl
      split_ifs at hsteps₂ ⊢ <;> omega

/-- **Exact correctness and linear `O(‖P‖)` operation bound for repaired Algorithm 3
(`markHOpt`, `\label{alg:optHOG}`, `main.tex:287-362`):**
For any finite list `P` of nonempty strings (not necessarily prefix-free) and any valid
Aho–Corasick trie `T` with suffix lists `L`:
1. `inH u = true ↔ T.str u ∈ hogVertices P` for every node `u` of `T`.
2. Total insertions into `𝒮` and removals from `𝒮` are each at most `2 * ‖P‖`.
3. Total elementary DFS + stack + `𝒮` operations are at most `6 * ‖P‖ + 2`. -/
theorem markHOpt_correct_and_linear {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {L : Fin T.numStates → List (Fin T.numStates)} (hL : SuffixListValid T L)
    (hne : ∀ p ∈ P, p ≠ []) :
    let res := markHOpt T L
    (∀ u, res.inH u = true ↔ T.str u ∈ hogVertices P) ∧
    res.calSPushes ≤ 2 * totalLen P ∧
    res.calSPops ≤ 2 * totalLen P ∧
    res.steps ≤ 6 * totalLen P + 2 := by
  have hinit_inv : OptInv P T L (OptState.init T) := by
    refine ⟨?_, ?_, List.nodup_nil, fun x => by simp [OptState.init],
      fun x top rest h => by simp [OptState.init] at h, rfl, Nat.le_refl 0⟩
    · intro u hu
      simp only [OptState.init, Bool.or_eq_true, beq_iff_eq] at hu
      rcases hu with rfl | hpat
      · rw [hT.str_root]; exact nil_mem_hogVertices P
      · exact mem_hogVertices_of_mem ((hT.isPat_iff u).mp hpat)
    · intro u hu
      simp only [OptState.init, Bool.or_eq_true, beq_iff_eq]
      exact hu
  have hinit_st : StackInvAt T L T.root (OptState.init T).sufStacks := by
    intro x
    simp [OptState.init, strictNonemptyAncestors_root]
  have hfilt_root : Finset.univ.filter (fun v : Fin T.numStates => T.str T.root <+: T.str v) =
      Finset.univ := by
    ext v
    simp [hT.str_root]
  have hspec := optStep_dfsTourFrom_spec hT hL hne T.numStates T.root (OptState.init T)
    (by rw [hT.depth_root]; omega) hinit_inv hinit_st
  obtain ⟨hinv, _, _, hmark, hpushes, hdiff⟩ := hspec
  have hres : markHOpt T L =
      (dfsTourFrom T T.numStates T.root).foldl (optStep T L) (OptState.init T) := rfl
  rw [← hres] at hinv hmark hpushes hdiff
  rw [hfilt_root] at hpushes hdiff
  rw [Finset.card_univ, Fintype.card_fin] at hdiff
  have hsumL : (∑ v : Fin T.numStates, (L v).length) ≤ totalLen P :=
    sum_length_suffixLists_le hT hL
  have hN : T.numStates ≤ totalLen P + 1 := hT.numStates_le
  have hinit_pushes : (OptState.init T).calSPushes = 0 := rfl
  have hinit_pops : (OptState.init T).calSPops = 0 := rfl
  have hinit_steps : (OptState.init T).steps = 0 := rfl
  have hpops_le : (markHOpt T L).calSPops ≤ (markHOpt T L).calSPushes := by
    have := hinv.balance
    omega
  have hpops_steps := hinv.pops_le_steps
  refine ⟨fun u => ⟨hinv.sound u, fun hu => ?_⟩, ?_, ?_, ?_⟩
  · rcases mem_hogVertices_iff.mp hu with huP | huOv | hu0
    · exact hinv.base_marked u (Or.inr ((hT.isPat_iff u).mpr huP))
    · obtain ⟨p₁, hp₁, p₂, hp₂, hov⟩ := mem_longestOverlaps_iff.mp huOv
      by_cases hne_u : T.str u = []
      · exact hinv.base_marked u (Or.inl (hT.str_eq_nil_iff.mp hne_u))
      · obtain ⟨x, hxstr⟩ := hT.str_surj p₁ (isNode_of_mem hp₁)
        obtain ⟨v, hvstr⟩ := hT.str_surj p₂ (isNode_of_mem hp₂)
        have hxpat : T.isPat x = true := (hT.isPat_iff x).mpr (hxstr.symm ▸ hp₁)
        have hvpat : T.isPat v = true := (hT.isPat_iff v).mpr (hvstr.symm ▸ hp₂)
        have hpref : T.str T.root <+: T.str v := by rw [hT.str_root]; exact List.nil_prefix
        have hov' : T.str u = longestOverlap (T.str x) (T.str v) := by
          rw [hxstr, hvstr]; exact hov
        obtain ⟨w, hw, hwinH⟩ := hmark v hpref hvpat x hxpat (hov' ▸ hne_u)
        have hwu : w = u := hT.str_inj (hw.trans hov'.symm)
        exact hwu ▸ hwinH
    · exact hinv.base_marked u (Or.inl (hT.str_eq_nil_iff.mp hu0))
  · omega
  · omega
  · omega

/-! ## Complete pure HOG construction from `ACTrieRep` (`\label{alg:mainHOG}`) -/

/-- Complete `OverlapGraph` constructed from `T` by Algorithm 1 + repaired Algorithm 3. -/
def buildHOGFromTrie (T : ACTrieRep α) : OverlapGraph α :=
  let L := computeSuffixLists T
  let inH := (markHOpt T L).inH
  { vertices := { w | ∃ u, inH u = true ∧ T.str u = w }
    treeEdge := fun x y =>
      ∃ v, v ≠ T.root ∧ inH v = true ∧ T.str v = y ∧ T.str (contractParent T inH v) = x
    suffixLink := fun x y =>
      ∃ u, u ≠ T.root ∧ inH u = true ∧ T.str u = x ∧ T.str (contractFail T inH u) = y }

/-- **End-to-end pure correctness of Algorithm 1 + repaired Algorithm 3
(`main.tex:162-197, 287-362`):**
For any finite list `P` of nonempty strings over any alphabet `α` with `[DecidableEq α]` and any
valid Aho–Corasick trie `T`, `buildHOGFromTrie T` equals `HOG P` identically (vertices `V`,
tree edges `E₁`, and suffix links `E₂`). -/
theorem buildHOGFromTrie_eq_HOG {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    (hne : ∀ p ∈ P, p ≠ []) :
    buildHOGFromTrie T = HOG P := by
  have hL := suffixListValid_computeSuffixLists hT
  obtain ⟨hinH, _, _, _⟩ := markHOpt_correct_and_linear hT hL hne
  have hroot : (markHOpt T (computeSuffixLists T)).inH T.root = true :=
    (hinH T.root).mpr (hT.str_root.symm ▸ nil_mem_hogVertices P)
  have hsub := hogVertices_subset_acVertices hne
  rw [hog_eq_ofVertices]
  unfold buildHOGFromTrie
  ext w
  · constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hinH u).mp hu
    · intro hw
      obtain ⟨u, hu⟩ := hT.str_surj w ((mem_acVertices_iff.mp) (hsub hw))
      exact ⟨u, (hinH u).mpr (hu.symm ▸ hw), hu⟩
  · exact (isTreeEdge_iff_contractParent hT hsub hroot hinH _ _).symm
  · exact (isSuffixLink_iff_contractFail hT hsub hroot hinH _ _).symm

/-- Non-vacuity witness showing `ACTrieRep.Valid` and `buildHOGFromTrie_eq_HOG` are jointly
inhabited on the concrete non-degenerate Figure 1 instance `{aabaa, aadbd, dbdaa}`. -/
theorem fig1_valid_and_hog_witness :
    let T := ACTrieRep.ofPatterns fig1Patterns
    T.Valid fig1Patterns ∧ (∀ p ∈ fig1Patterns, p ≠ []) ∧
      buildHOGFromTrie T = HOG fig1Patterns := by
  have hV := ACTrieRep.valid_ofPatterns fig1Patterns
  have hne : ∀ p ∈ fig1Patterns, p ≠ [] := by decide
  exact ⟨hV, hne, buildHOGFromTrie_eq_HOG hV hne⟩

end Correctness

end Papers.arxiv_2102_02873

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.SolverBranchDrop
public import Papers.arxiv_2104_06547.SolverMask

import Mathlib.Tactic.Linarith

/-!
# Depth-First Branch-and-Bound State Machine and Exact Runtime Bound

This module defines the deterministic DFS branch-and-bound solver `(solverInit, solverStep)`
for `Fin 3` list-coloring over `Fin n`, proves its stack-depth bound `stack.length ≤ 3 * n + 6`
via `StackBounds`, establishes total correctness relative to `HasSubgraphListColoring`, and proves
strict unit drop of the real-valued potential `solverPotential` at every active step, yielding the
step bound `⌊250 * branchingRoot ^ subScaledMeasure S₀ L₀⌋ + 2`.

## Main declarations

- **State machine and stack bound**: `SolverState`, `StackBounds`, `StackBounds.bound_le`,
  `StackBounds.length_le`, `solverInit`, `solverStep`, `solverStep_of_done`.
- **Potential, correctness, and step bound**: `solverPotential`, `SolverInvariant`,
  `solverInit_invariant`, `solverStep_invariant_and_drop`, `solverPotential_ge_one_of_done_none`,
  `solverRun_done_of_ge`.

## Source correspondence

Corresponds to the iterative DFS execution and time-bound analysis of the algorithm in
`main.tex` (`arXiv:2104.06547v1`), Section 2 (`main.tex:200--534`).
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

section StateMachine

/-- DFS solver state containing the remaining branching stack, an optional active Case 4 leaf
enumeration cursor, and an optional final boolean answer. -/
structure SolverState (n : ℕ) where
  /-- Remaining branch-and-bound subproblem stack `(S, L)`. -/
  stack : List (Finset (Fin n) × (Fin n → Finset (Fin 3)))
  /-- Optional active Case 4 binary-mask enumeration cursor. -/
  case4 : Option (Case4Cursor n)
  /-- Optional halted boolean answer (`some b` once solved). -/
  done : Option Bool

/-- Inductive tail-block partition invariant proving `stack.length ≤ 3 * n + 6`. -/
inductive StackBounds {n : ℕ} :
    ℕ → List (Finset (Fin n) × (Fin n → Finset (Fin 3))) → Prop where
  | nil (k : ℕ) (hk : k ≤ n + 2) : StackBounds k []
  | cons {k : ℕ} {grp tail : List (Finset (Fin n) × (Fin n → Finset (Fin 3)))}
      (hk : 1 ≤ k) (hne : grp ≠ []) (hlen : grp.length ≤ 3)
      (hcard : ∀ f ∈ grp, f.1.card < k) (htail : StackBounds (k + 1) tail) :
      StackBounds k (grp ++ tail)

theorem StackBounds.bound_le {n k : ℕ} {s : List (Finset (Fin n) × (Fin n → Finset (Fin 3)))}
    (hs : StackBounds k s) : k ≤ n + 2 ∧ s.length ≤ 3 * (n + 2 - k) := by
  induction hs with
  | nil k hk => exact ⟨hk, by simp⟩
  | @cons k grp tail hk _ hlen _ _ ih =>
    rcases ih with ⟨hk1, htail_len⟩
    have hkn : k ≤ n + 2 := by omega
    rw [List.length_append]
    refine ⟨hkn, ?_⟩
    have hdiff : n + 2 - k = 1 + (n + 2 - (k + 1)) := by omega
    rw [hdiff, Nat.mul_add]
    omega

theorem StackBounds.length_le {n k : ℕ} {s : List (Finset (Fin n) × (Fin n → Finset (Fin 3)))}
    (hs : StackBounds k s) : s.length ≤ 3 * n + 6 := by
  have h := hs.bound_le.2
  omega

private lemma stackBounds_singleton {n : ℕ} (S : Finset (Fin n)) (L : Fin n → Finset (Fin 3)) :
    StackBounds (n + 1) [(S, L)] := by
  have hle : S.card < n + 1 := lt_of_le_of_lt (by simpa using S.card_le_univ) (Nat.lt_succ_self n)
  exact StackBounds.cons (k := n + 1) (grp := [(S, L)]) (tail := [])
    (by omega) (by simp) (by simp)
    (fun f hf ↦ by rcases List.mem_singleton.mp hf with rfl; exact hle)
    (StackBounds.nil (n + 2) le_rfl)

private lemma stackBounds_pop_and_push {n k : ℕ}
    {hd : Finset (Fin n) × (Fin n → Finset (Fin 3))}
    {rest children : List (Finset (Fin n) × (Fin n → Finset (Fin 3)))}
    (hs : StackBounds k (hd :: rest)) (hlen : children.length ≤ 3)
    (hdrop : ∀ ch ∈ children, ch.1.card < hd.1.card) :
    ∃ k', StackBounds k' (children ++ rest) := by
  generalize hs_eq : hd :: rest = s at hs
  cases hs with
  | nil _ _ => cases hs_eq
  | @cons _ grp tail hk hne hgrp_len hcard htail =>
    cases grp with
    | nil => exact absurd rfl hne
    | cons hd' restGrp =>
      simp only [List.cons_append, List.cons.injEq] at hs_eq
      rcases hs_eq with ⟨rfl, rfl⟩
      have hhd_card : hd.1.card < k := hcard hd List.mem_cons_self
      by_cases hch_empty : children = []
      · rw [hch_empty, List.nil_append]
        by_cases hrg : restGrp = []
        · rw [hrg, List.nil_append]; exact ⟨k + 1, htail⟩
        · exact ⟨k, StackBounds.cons hk hrg (by simp at hgrp_len; omega)
            (fun f hf ↦ hcard f (List.mem_cons_of_mem _ hf)) htail⟩
      · obtain ⟨ch₀, hch₀⟩ := List.exists_mem_of_ne_nil children hch_empty
        have hhd_pos : 0 < hd.1.card := lt_of_le_of_lt (Nat.zero_le _) (hdrop ch₀ hch₀)
        by_cases hrg : restGrp = []
        · rw [hrg, List.nil_append]
          exact ⟨k, StackBounds.cons hk hch_empty hlen
            (fun ch hc ↦ lt_trans (hdrop ch hc) hhd_card) htail⟩
        · have hk2 : 2 ≤ k := by omega
          have htail' : StackBounds k (restGrp ++ tail) :=
            StackBounds.cons hk hrg (by simp at hgrp_len; omega)
              (fun f hf ↦ hcard f (List.mem_cons_of_mem _ hf)) htail
          have htail'' : StackBounds ((k - 1) + 1) (restGrp ++ tail) := by
            rwa [Nat.sub_add_cancel (by omega)]
          exact ⟨k - 1, StackBounds.cons (by omega) hch_empty hlen
            (fun ch hc ↦ by have := hdrop ch hc; omega) htail''⟩

private lemma stackBounds_pop {n k : ℕ}
    {hd : Finset (Fin n) × (Fin n → Finset (Fin 3))}
    {rest : List (Finset (Fin n) × (Fin n → Finset (Fin 3)))}
    (hs : StackBounds k (hd :: rest)) : ∃ k', StackBounds k' rest := by
  simpa using stackBounds_pop_and_push (children := []) hs (by simp) (by simp)

/-- Initial DFS solver state obtained by running `postSimplifyFin` on `(S₀, L₀)`. -/
noncomputable def solverInit {n : ℕ} (G : SimpleGraph (Fin n)) (S₀ : Finset (Fin n))
    (L₀ : Fin n → Finset (Fin 3)) : SolverState n :=
  match postSimplifyFin G S₀ L₀ with
  | none => ⟨[], none, some false⟩
  | some (S', L') =>
    if S' = ∅ then ⟨[], none, some true⟩
    else ⟨[(S', L')], none, none⟩

/-- Single deterministic transition step of the DFS solver. -/
noncomputable def solverStep {n : ℕ} (G : SimpleGraph (Fin n)) (st : SolverState n) :
    SolverState n :=
  match st.done with
  | some b => ⟨st.stack, st.case4, some b⟩
  | none =>
    match st.case4 with
    | some c =>
      if c.mask < 2 ^ (c.X₁.card + c.Y₂.card) then
        if decideAtMostTwoListBits 3
            (encodeFinGraph ⟨n, maskGraph G c.S⟩,
              encodeFinListBits (padTwoList c.S (assignOfMask G c))) then
          ⟨st.stack, none, some true⟩
        else
          ⟨st.stack, some { c with mask := c.mask + 1 }, none⟩
      else
        ⟨st.stack, none, none⟩
    | none =>
      match st.stack with
      | [] => ⟨[], none, some false⟩
      | (S, L) :: rest =>
        if S = ∅ then
          ⟨[], none, some true⟩
        else
          match pickBranchVertex G S L with
          | some v => ⟨postBranchChildren G S L v ++ rest, none, none⟩
          | none =>
            let p := case4PartitionFin G S L
            ⟨rest, some ⟨S, L, p.1, p.2.2.1, p.2.2.2, 0⟩, none⟩

theorem solverStep_of_done {n : ℕ} (G : SimpleGraph (Fin n)) {st : SolverState n} {b : Bool}
    (hb : st.done = some b) : solverStep G st = st := by
  rcases st with ⟨stk, c4, dn⟩
  dsimp only at hb
  subst hb
  rfl

lemma solverInit_def {n : ℕ} (G : SimpleGraph (Fin n)) (S₀ : Finset (Fin n))
    (L₀ : Fin n → Finset (Fin 3)) :
    solverInit G S₀ L₀ =
      match postSimplifyFin G S₀ L₀ with
      | none => ⟨[], none, some false⟩
      | some (S', L') =>
        if S' = ∅ then ⟨[], none, some true⟩
        else ⟨[(S', L')], none, none⟩ := by
  rfl

lemma solverStep_def {n : ℕ} (G : SimpleGraph (Fin n)) (st : SolverState n) :
    solverStep G st =
      match st.done with
      | some b => ⟨st.stack, st.case4, some b⟩
      | none =>
        match st.case4 with
        | some c =>
          if c.mask < 2 ^ (c.X₁.card + c.Y₂.card) then
            if decideAtMostTwoListBits 3
                (encodeFinGraph ⟨n, maskGraph G c.S⟩,
                  encodeFinListBits (padTwoList c.S (assignOfMask G c))) then
              ⟨st.stack, none, some true⟩
            else
              ⟨st.stack, some { c with mask := c.mask + 1 }, none⟩
          else
            ⟨st.stack, none, none⟩
        | none =>
          match st.stack with
          | [] => ⟨[], none, some false⟩
          | (S, L) :: rest =>
            if S = ∅ then
              ⟨[], none, some true⟩
            else
              match pickBranchVertex G S L with
              | some v => ⟨postBranchChildren G S L v ++ rest, none, none⟩
              | none =>
                let p := case4PartitionFin G S L
                ⟨rest, some ⟨S, L, p.1, p.2.2.1, p.2.2.2, 0⟩, none⟩ := by
  rfl

/-- Real-valued potential `Ψ(st)` decreasing by at least `1` at every active step. -/
noncomputable def solverPotential {n : ℕ} (st : SolverState n) : ℝ :=
  (if st.done.isSome then 0 else 1) +
    (st.stack.map fun f ↦ 250 * branchingRoot ^ subScaledMeasure f.1 f.2).sum +
    match st.case4 with
    | none => 0
    | some c => ((2 ^ (c.X₁.card + c.Y₂.card) : ℕ) - (c.mask : ℝ)) + 1

private lemma sum_stack_nonneg {n : ℕ}
    (stk : List (Finset (Fin n) × (Fin n → Finset (Fin 3)))) :
    (0 : ℝ) ≤ (stk.map fun f ↦ 250 * branchingRoot ^ subScaledMeasure f.1 f.2).sum := by
  induction stk with
  | nil => simp
  | cons f tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : (0 : ℝ) ≤ 250 * branchingRoot ^ subScaledMeasure f.1 f.2 :=
      mul_nonneg (by norm_num) (pow_nonneg branchingRoot_nonneg _)
    linarith

private lemma sum_stack_append {n : ℕ}
    (xs ys : List (Finset (Fin n) × (Fin n → Finset (Fin 3)))) :
    ((xs ++ ys).map fun f ↦ 250 * branchingRoot ^ subScaledMeasure f.1 f.2).sum =
      (xs.map fun f ↦ 250 * branchingRoot ^ subScaledMeasure f.1 f.2).sum +
        (ys.map fun f ↦ 250 * branchingRoot ^ subScaledMeasure f.1 f.2).sum := by
  simp only [List.map_append, List.sum_append]

/-- Global structural, stack-bound, and colorability-preservation invariant for `SolverState`. -/
def SolverInvariant {n : ℕ} (G : SimpleGraph (Fin n)) (S₀ : Finset (Fin n))
    (L₀ : Fin n → Finset (Fin 3)) (st : SolverState n) : Prop :=
  (∃ k, StackBounds k st.stack) ∧
  (∀ f ∈ st.stack,
    (∀ x ∈ f.1, 2 ≤ (f.2 x).card) ∧ (∀ x ∈ f.1, ¬ SafePostRule G f.1 f.2 x) ∧
      HasSubgraphRelaxedCondition G f.1 f.2) ∧
  (match st.case4 with
  | none => True
  | some c =>
    HasCase4Condition G c.S c.L ∧
      c.X₁ = (case4PartitionFin G c.S c.L).1 ∧
      c.Y₁ = (case4PartitionFin G c.S c.L).2.2.1 ∧
      c.Y₂ = (case4PartitionFin G c.S c.L).2.2.2 ∧
      c.mask ≤ 2 ^ (c.X₁.card + c.Y₂.card)) ∧
  (match st.done with
  | some b => b = true ↔ HasSubgraphListColoring G S₀ L₀
  | none =>
    HasSubgraphListColoring G S₀ L₀ ↔
      (∃ f ∈ st.stack, HasSubgraphListColoring G f.1 f.2) ∨
        (match st.case4 with
        | none => False
        | some c => ∃ m, c.mask ≤ m ∧ m < 2 ^ (c.X₁.card + c.Y₂.card) ∧
          HasSubgraphListColoring G c.S (assignOfMask G { c with mask := m })))

lemma solverInvariant_def {n : ℕ} (G : SimpleGraph (Fin n)) (S₀ : Finset (Fin n))
    (L₀ : Fin n → Finset (Fin 3)) (st : SolverState n) :
    SolverInvariant G S₀ L₀ st ↔
      (∃ k, StackBounds k st.stack) ∧
      (∀ f ∈ st.stack,
        (∀ x ∈ f.1, 2 ≤ (f.2 x).card) ∧ (∀ x ∈ f.1, ¬ SafePostRule G f.1 f.2 x) ∧
          HasSubgraphRelaxedCondition G f.1 f.2) ∧
      (match st.case4 with
      | none => True
      | some c =>
        HasCase4Condition G c.S c.L ∧
          c.X₁ = (case4PartitionFin G c.S c.L).1 ∧
          c.Y₁ = (case4PartitionFin G c.S c.L).2.2.1 ∧
          c.Y₂ = (case4PartitionFin G c.S c.L).2.2.2 ∧
          c.mask ≤ 2 ^ (c.X₁.card + c.Y₂.card)) ∧
      (match st.done with
      | some b => b = true ↔ HasSubgraphListColoring G S₀ L₀
      | none =>
        HasSubgraphListColoring G S₀ L₀ ↔
          (∃ f ∈ st.stack, HasSubgraphListColoring G f.1 f.2) ∨
            (match st.case4 with
            | none => False
            | some c => ∃ m, c.mask ≤ m ∧ m < 2 ^ (c.X₁.card + c.Y₂.card) ∧
              HasSubgraphListColoring G c.S (assignOfMask G { c with mask := m }))) := by
  rfl

theorem solverInit_invariant {n : ℕ} {G : SimpleGraph (Fin n)} {S₀ : Finset (Fin n)}
    {L₀ : Fin n → Finset (Fin 3)} (hInv : HasSubgraphRelaxedCondition G S₀ L₀) :
    SolverInvariant G S₀ L₀ (solverInit G S₀ L₀) ∧
      solverPotential (solverInit G S₀ L₀) ≤
        250 * branchingRoot ^ subScaledMeasure S₀ L₀ + 1 := by
  have hsp := postSimplifyFin_spec G S₀ L₀
  dsimp only [solverInit]
  cases hp : postSimplifyFin G S₀ L₀ with
  | none =>
    rw [hp] at hsp
    refine ⟨⟨⟨n + 2, StackBounds.nil (n + 2) le_rfl⟩, by simp, trivial, ?_⟩, ?_⟩
    · simp only [Bool.false_eq_true, false_iff]; exact hsp
    · dsimp only [solverPotential]
      simp only [Option.isSome_some, ↓reduceIte, List.map_nil, List.sum_nil, add_zero]
      have h1 : (1 : ℝ) ≤ branchingRoot ^ subScaledMeasure S₀ L₀ := one_le_branchingRoot_pow _
      linarith
  | some q =>
    rcases q with ⟨S', L'⟩
    rw [hp] at hsp
    rcases hsp with ⟨_, _, hmeas, hnorm, hnopost, hcol, hrel, _⟩
    by_cases hEmpty : S' = ∅
    · simp only [hEmpty, ↓reduceIte]
      have hcol' : HasSubgraphListColoring G S₀ L₀ :=
        hcol.mpr (hEmpty ▸ hasSubgraphListColoring_empty G L')
      refine ⟨⟨⟨n + 2, StackBounds.nil (n + 2) le_rfl⟩, by simp, trivial, ?_⟩, ?_⟩
      · exact ⟨fun _ ↦ hcol', fun _ ↦ rfl⟩
      · dsimp only [solverPotential]
        simp only [Option.isSome_some, ↓reduceIte, List.map_nil, List.sum_nil, add_zero]
        have h1 : (1 : ℝ) ≤ branchingRoot ^ subScaledMeasure S₀ L₀ := one_le_branchingRoot_pow _
        linarith
    · simp only [hEmpty, ↓reduceIte]
      refine ⟨⟨⟨n + 1, stackBounds_singleton S' L'⟩, ?_, trivial, ?_⟩, ?_⟩
      · intro f hf
        rw [List.mem_singleton.mp hf]
        exact ⟨hnorm, hnopost, hrel hInv⟩
      · simp only [List.mem_singleton, exists_eq_left, or_false]
        exact hcol
      · dsimp only [solverPotential]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hpow : branchingRoot ^ subScaledMeasure S' L' ≤
            branchingRoot ^ subScaledMeasure S₀ L₀ :=
          pow_le_pow_right₀ one_le_branchingRoot hmeas
        linarith

theorem solverStep_invariant_and_drop {n : ℕ} {G : SimpleGraph (Fin n)} {S₀ : Finset (Fin n)}
    {L₀ : Fin n → Finset (Fin 3)} {st : SolverState n}
    (hInv : SolverInvariant G S₀ L₀ st) :
    SolverInvariant G S₀ L₀ (solverStep G st) ∧
      (st.done = none → solverPotential (solverStep G st) + 1 ≤ solverPotential st) := by
  rcases hInv with ⟨⟨k, hstk⟩, hframes, hc4, hcol⟩
  cases hdone : st.done with
  | some b =>
    rw [solverStep_of_done G hdone]
    refine ⟨⟨⟨k, hstk⟩, hframes, hc4, hdone ▸ hcol⟩, fun h ↦ by cases h⟩
  | none =>
    rw [hdone] at hcol
    dsimp only [solverStep]
    rw [hdone]
    dsimp only
    cases hc4eq : st.case4 with
    | some c =>
      rw [hc4eq] at hc4 hcol
      rcases hc4 with ⟨h4, hX₁eq, hY₁eq, hY₂eq, hmask_le⟩
      have hpart := case4PartitionFin_spec h4
      have hY₁' : c.Y₁ = (by
          classical
          exact (subListSizeFinset c.S c.L 3).filter fun v ↦ ∃ a ∈ c.X₁, G.Adj a v) := by
        rw [hY₁eq, hpart.2.2.1, ← hX₁eq]
      have hY₂' : c.Y₂ = (by classical exact subListSizeFinset c.S c.L 3 \ c.Y₁) := by
        rw [hY₂eq, hY₁eq, hpart.2.2.2.1]
      have hcard2 := assignOfMask_card_le_two hY₁' hY₂'
      have hdec := decideAtMostTwoListBits_maskGraph_iff G c.S (assignOfMask G c) hcard2
      by_cases hlt : c.mask < 2 ^ (c.X₁.card + c.Y₂.card)
      · simp only [hlt, ↓reduceIte]
        by_cases hok : decideAtMostTwoListBits 3
            (encodeFinGraph ⟨n, maskGraph G c.S⟩,
              encodeFinListBits (padTwoList c.S (assignOfMask G c))) = true
        · simp only [hok, ↓reduceIte]
          have hcol_leaf : HasSubgraphListColoring G c.S (assignOfMask G c) := hdec.mp hok
          have hcol_orig : HasSubgraphListColoring G S₀ L₀ :=
            hcol.mpr (Or.inr ⟨c.mask, le_rfl, hlt, by convert hcol_leaf⟩)
          refine ⟨⟨⟨k, hstk⟩, hframes, trivial, ⟨fun _ ↦ hcol_orig, fun _ ↦ rfl⟩⟩, fun _ ↦ ?_⟩
          dsimp only [solverPotential]
          rw [hdone, hc4eq]
          simp only [Option.isSome_some, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
            add_zero, zero_add]
          have hrem : (0 : ℝ) ≤ (2 ^ (c.X₁.card + c.Y₂.card) : ℕ) - (c.mask : ℝ) := by
            have hle : (c.mask : ℝ) ≤ ((2 ^ (c.X₁.card + c.Y₂.card) : ℕ) : ℝ) := by
              exact_mod_cast hlt.le
            linarith
          linarith
        · have hok_f : decideAtMostTwoListBits 3
              (encodeFinGraph ⟨n, maskGraph G c.S⟩,
                encodeFinListBits (padTwoList c.S (assignOfMask G c))) = false :=
            Bool.eq_false_iff.mpr hok
          simp only [hok_f, Bool.false_eq_true, ↓reduceIte]
          have hnot_leaf : ¬ HasSubgraphListColoring G c.S (assignOfMask G c) := fun h ↦
            hok (hdec.mpr h)
          have hcol' : HasSubgraphListColoring G S₀ L₀ ↔
              (∃ f ∈ st.stack, HasSubgraphListColoring G f.1 f.2) ∨
                ∃ m, c.mask + 1 ≤ m ∧ m < 2 ^ (c.X₁.card + c.Y₂.card) ∧
                  HasSubgraphListColoring G c.S (assignOfMask G { c with mask := m }) := by
            refine hcol.trans (or_congr_right ⟨fun ⟨m, hcm, hmK, hmcol⟩ ↦ ?_,
              fun ⟨m, hcm, hmK, hmcol⟩ ↦ ⟨m, Nat.le_of_succ_le hcm, hmK, hmcol⟩⟩)
            rcases Nat.eq_or_lt_of_le hcm with rfl | hgt
            · exact absurd (by convert hmcol) hnot_leaf
            · exact ⟨m, hgt, hmK, hmcol⟩
          refine ⟨⟨⟨k, hstk⟩, hframes, ⟨h4, hX₁eq, hY₁eq, hY₂eq, hlt⟩, hcol'⟩, fun _ ↦ ?_⟩
          dsimp only [solverPotential]
          rw [hdone, hc4eq]
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          linarith
      · simp only [hlt, ↓reduceIte]
        have hno : ¬ ∃ m, c.mask ≤ m ∧ m < 2 ^ (c.X₁.card + c.Y₂.card) ∧
            HasSubgraphListColoring G c.S (assignOfMask G { c with mask := m }) := by
          rintro ⟨m, hcm, hmK, _⟩; omega
        have hcol' : HasSubgraphListColoring G S₀ L₀ ↔
            (∃ f ∈ st.stack, HasSubgraphListColoring G f.1 f.2) ∨ False := by
          refine hcol.trans (or_congr_right ⟨fun h ↦ hno h, False.elim⟩)
        refine ⟨⟨⟨k, hstk⟩, hframes, trivial, hcol'⟩, fun _ ↦ ?_⟩
        dsimp only [solverPotential]
        rw [hdone, hc4eq]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
        have hrem : (0 : ℝ) ≤ (2 ^ (c.X₁.card + c.Y₂.card) : ℕ) - (c.mask : ℝ) := by
          have hle : (c.mask : ℝ) ≤ ((2 ^ (c.X₁.card + c.Y₂.card) : ℕ) : ℝ) := by
            exact_mod_cast hmask_le
          linarith
        linarith
    | none =>
      rw [hc4eq] at hcol
      cases hstk_eq : st.stack with
      | nil =>
        have hfalse : ¬ HasSubgraphListColoring G S₀ L₀ := by
          intro h
          rcases hcol.mp h with ⟨_, hf, _⟩ | hf
          · rw [hstk_eq] at hf; cases hf
          · exact hf
        refine ⟨⟨⟨n + 2, StackBounds.nil (n + 2) le_rfl⟩, by simp, trivial, ?_⟩, fun _ ↦ ?_⟩
        · simp only [Bool.false_eq_true, false_iff]; exact hfalse
        · dsimp only [solverPotential]
          rw [hdone, hc4eq, hstk_eq]
          simp only [Option.isSome_some, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
            List.map_nil, List.sum_nil, add_zero, zero_add, le_refl]
      | cons hd rest =>
        rcases hd with ⟨S, L⟩
        have hhd_mem : (S, L) ∈ st.stack := by rw [hstk_eq]; exact List.mem_cons_self
        rcases hframes (S, L) hhd_mem with ⟨hL2, _, hRel⟩
        have hrest_inv : ∀ f ∈ rest,
            (∀ x ∈ f.1, 2 ≤ (f.2 x).card) ∧ (∀ x ∈ f.1, ¬ SafePostRule G f.1 f.2 x) ∧
              HasSubgraphRelaxedCondition G f.1 f.2 := fun f hf ↦
          hframes f (by rw [hstk_eq]; exact List.mem_cons_of_mem _ hf)
        by_cases hEmpty : S = ∅
        · simp only [hEmpty, ↓reduceIte]
          have hcol_orig : HasSubgraphListColoring G S₀ L₀ :=
            hcol.mpr (Or.inl ⟨(S, L), hhd_mem, hEmpty ▸ hasSubgraphListColoring_empty G L⟩)
          refine ⟨⟨⟨n + 2, StackBounds.nil (n + 2) le_rfl⟩, by simp, trivial, ?_⟩, fun _ ↦ ?_⟩
          · exact ⟨fun _ ↦ hcol_orig, fun _ ↦ rfl⟩
          · dsimp only [solverPotential]
            rw [hdone, hc4eq, hstk_eq]
            simp only [Option.isSome_some, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
              List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero, zero_add]
            have h1 : (1 : ℝ) ≤ 250 * branchingRoot ^ subScaledMeasure S L := by
              have := one_le_branchingRoot_pow (subScaledMeasure S L); linarith
            have hrest_nn := sum_stack_nonneg rest
            linarith
        · simp only [hEmpty, ↓reduceIte]
          cases hpick : pickBranchVertex G S L with
          | some v =>
            have hpb := postBranchChildren_spec hL2 hRel hpick
            rcases hpb with ⟨hlen, hch_inv, hch_col, hdrop⟩
            have hstk_new := stackBounds_pop_and_push (hstk_eq ▸ hstk) hlen
              (fun ch hc ↦ (hch_inv ch hc).2.1)
            have hcol' : HasSubgraphListColoring G S₀ L₀ ↔
                (∃ f ∈ postBranchChildren G S L v ++ rest, HasSubgraphListColoring G f.1 f.2) ∨
                  False := by
              refine hcol.trans (or_congr_left ?_)
              rw [hstk_eq]
              constructor
              · rintro ⟨f, hf, hfcol⟩
                rcases List.mem_cons.mp hf with rfl | hrest
                · rcases hch_col.mp hfcol with ⟨ch, hch, hcol_ch⟩
                  exact ⟨ch, List.mem_append_left rest hch, hcol_ch⟩
                · exact ⟨f, List.mem_append_right _ hrest, hfcol⟩
              · rintro ⟨f, hf, hfcol⟩
                rcases List.mem_append.mp hf with hch | hrest
                · exact ⟨(S, L), List.mem_cons_self, hch_col.mpr ⟨f, hch, hfcol⟩⟩
                · exact ⟨f, List.mem_cons_of_mem _ hrest, hfcol⟩
            refine ⟨⟨hstk_new, fun f hf ↦ ?_, trivial, hcol'⟩, fun _ ↦ ?_⟩
            · rcases List.mem_append.mp hf with hch | hrest
              · rcases hch_inv f hch with ⟨_, _, hfL2, hfnopost, hfRel⟩
                exact ⟨hfL2, hfnopost, hfRel⟩
              · exact hrest_inv f hrest
            · dsimp only [solverPotential]
              rw [hdone, hc4eq, hstk_eq]
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, sum_stack_append,
                List.map_cons, List.sum_cons, add_zero]
              linarith
          | none =>
            have h4 : HasCase4Condition G S L :=
              hasCase4Condition_of_pickBranchVertex_none hL2 hRel hpick
            have hpart := case4PartitionFin_spec h4
            obtain ⟨k', hstk_new⟩ := stackBounds_pop (hstk_eq ▸ hstk)
            let p := case4PartitionFin G S L
            let c0 : Case4Cursor n := ⟨S, L, p.1, p.2.2.1, p.2.2.2, 0⟩
            have hc0_col : HasSubgraphListColoring G S L ↔
                ∃ m, 0 ≤ m ∧ m < 2 ^ (c0.X₁.card + c0.Y₂.card) ∧
                  HasSubgraphListColoring G c0.S (assignOfMask G { c0 with mask := m }) := by
              rw [case4Cursor_hasSubgraphListColoring_iff c0 hpart.1]
              exact ⟨fun ⟨m, hmK, hc⟩ ↦ ⟨m, Nat.zero_le m, hmK, hc⟩,
                fun ⟨m, _, hmK, hc⟩ ↦ ⟨m, hmK, hc⟩⟩
            have hcol' : HasSubgraphListColoring G S₀ L₀ ↔
                (∃ f ∈ rest, HasSubgraphListColoring G f.1 f.2) ∨
                  ∃ m, 0 ≤ m ∧ m < 2 ^ (c0.X₁.card + c0.Y₂.card) ∧
                    HasSubgraphListColoring G c0.S (assignOfMask G { c0 with mask := m }) := by
              refine hcol.trans ?_
              rw [hstk_eq]
              constructor
              · rintro (⟨f, hf, hfcol⟩ | hf)
                · rcases List.mem_cons.mp hf with rfl | hrest
                  · exact Or.inr (hc0_col.mp hfcol)
                  · exact Or.inl ⟨f, hrest, hfcol⟩
                · exact False.elim hf
              · rintro (⟨f, hrest, hfcol⟩ | hc)
                · exact Or.inl ⟨f, List.mem_cons_of_mem _ hrest, hfcol⟩
                · exact Or.inl ⟨(S, L), List.mem_cons_self, hc0_col.mpr hc⟩
            refine ⟨⟨⟨k', hstk_new⟩, hrest_inv, ⟨h4, rfl, rfl, rfl, by positivity⟩, hcol'⟩,
              fun _ ↦ ?_⟩
            dsimp only [solverPotential]
            rw [hdone, hc4eq, hstk_eq]
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.map_cons,
              List.sum_cons, add_zero, Nat.cast_zero, sub_zero]
            have h2pow : (2 : ℝ) ^ (p.1.card + p.2.2.2.card) ≤
                branchingRoot ^ subScaledMeasure S L := hpart.2.2.2.2.2.2.2
            have hpow1 : (1 : ℝ) ≤ branchingRoot ^ subScaledMeasure S L :=
              one_le_branchingRoot_pow _
            have hpow_cast : ((2 ^ ((case4PartitionFin G S L).1.card +
                (case4PartitionFin G S L).2.2.2.card) : ℕ) : ℝ) =
                (2 : ℝ) ^ (p.1.card + p.2.2.2.card) := by
              dsimp only [p]; norm_cast
            rw [hpow_cast]
            linarith

theorem solverPotential_ge_one_of_done_none {n : ℕ} {G : SimpleGraph (Fin n)}
    {S₀ : Finset (Fin n)} {L₀ : Fin n → Finset (Fin 3)} {st : SolverState n}
    (hInv : SolverInvariant G S₀ L₀ st) (hnone : st.done = none) :
    (1 : ℝ) ≤ solverPotential st := by
  rcases hInv with ⟨_, _, hc4, _⟩
  dsimp only [solverPotential]
  rw [hnone]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  have hstk := sum_stack_nonneg st.stack
  have hc4nn : (0 : ℝ) ≤ match st.case4 with
      | none => 0
      | some c => ((2 ^ (c.X₁.card + c.Y₂.card) : ℕ) - (c.mask : ℝ)) + 1 := by
    cases h : st.case4 with
    | none => simp
    | some c =>
      rw [h] at hc4
      have hle : (c.mask : ℝ) ≤ ((2 ^ (c.X₁.card + c.Y₂.card) : ℕ) : ℝ) := by
        exact_mod_cast hc4.2.2.2.2
      linarith
  linarith

/-- Iterated execution theorem: after `T` steps for any `T ≥ ⌊250 * br^m₀⌋ + 2`, the DFS solver
reaches `done = some ans` with `ans = true ↔ HasSubgraphListColoring G S₀ L₀` and preserves
`SolverInvariant` at every step `t`. -/
theorem solverRun_done_of_ge {n : ℕ} {G : SimpleGraph (Fin n)} {S₀ : Finset (Fin n)}
    {L₀ : Fin n → Finset (Fin 3)} (hInv : HasSubgraphRelaxedCondition G S₀ L₀)
    {T : ℕ} (hT : Nat.floor (250 * branchingRoot ^ subScaledMeasure S₀ L₀) + 2 ≤ T) :
    let stT := (solverStep G)^[T] (solverInit G S₀ L₀)
    SolverInvariant G S₀ L₀ stT ∧
      ∃ ans : Bool, stT.done = some ans ∧ (ans = true ↔ HasSubgraphListColoring G S₀ L₀) := by
  obtain ⟨hinv0, hpot0⟩ := solverInit_invariant (G := G) hInv
  have hiter : ∀ t : ℕ, SolverInvariant G S₀ L₀ ((solverStep G)^[t] (solverInit G S₀ L₀)) ∧
      (((solverStep G)^[t] (solverInit G S₀ L₀)).done = none →
        solverPotential ((solverStep G)^[t] (solverInit G S₀ L₀)) + t ≤
          solverPotential (solverInit G S₀ L₀)) := by
    intro t
    induction t with
    | zero => exact ⟨hinv0, fun _ ↦ by simp⟩
    | succ t ih =>
      rcases ih with ⟨hinv_t, hdrop_t⟩
      rw [Function.iterate_succ_apply']
      obtain ⟨hinv_succ, hdrop_step⟩ := solverStep_invariant_and_drop hinv_t
      refine ⟨hinv_succ, fun hnone_succ ↦ ?_⟩
      cases hdone_t : ((solverStep G)^[t] (solverInit G S₀ L₀)).done with
      | some b =>
        rw [solverStep_of_done G hdone_t, hdone_t] at hnone_succ
        cases hnone_succ
      | none =>
        have hd1 := hdrop_step hdone_t
        have hd2 := hdrop_t hdone_t
        rw [Nat.cast_add, Nat.cast_one]
        linarith
  obtain ⟨hinvT, hpotT⟩ := hiter T
  cases hdoneT : ((solverStep G)^[T] (solverInit G S₀ L₀)).done with
  | some ans =>
    have hcol := hinvT.2.2.2
    rw [hdoneT] at hcol
    exact ⟨hinvT, ans, hdoneT, hcol⟩
  | none =>
    exfalso
    have hge1 := solverPotential_ge_one_of_done_none hinvT hdoneT
    have hle := (hpotT hdoneT).trans hpot0
    have hT_le : (T : ℝ) ≤ 250 * branchingRoot ^ subScaledMeasure S₀ L₀ := by linarith
    have hfloor : (Nat.floor (250 * branchingRoot ^ subScaledMeasure S₀ L₀) + 2 : ℕ) ≤ T := hT
    have hfloor_lt : 250 * branchingRoot ^ subScaledMeasure S₀ L₀ <
        (Nat.floor (250 * branchingRoot ^ subScaledMeasure S₀ L₀) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hcast : ((Nat.floor (250 * branchingRoot ^ subScaledMeasure S₀ L₀) + 2 : ℕ) : ℝ) ≤
        (T : ℝ) := by exact_mod_cast hfloor
    push_cast at hcast
    linarith

end StateMachine

end Papers.arxiv_2104_06547

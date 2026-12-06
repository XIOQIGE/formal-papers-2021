module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán M. Gilligan-Lee, "Computation in a
   general physical setting", arXiv:2108.11454, https://arxiv.org/abs/2108.11454, DOI:
   https://doi.org/10.1088/1751-8121/ac2007. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Machines.Turing.MultiTape.Configuration
public import CslibFrontier.Computability.Complexity.Classes.AWPP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Execution
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2108_11454.BGP
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.Products
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Checker
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Turing Machines and the Inclusion `AffTM ⊆ AWPP`

This module formalizes Affine Turing Machines (`main.tex:244-267`) of Ciarán M. Gilligan-Lee,
*"Computation in a general physical setting"* (`arXiv:2108.11454`), establishing affine-vector
normalization, the Euclidean `2`-norm bound for non-negative configuration vectors
(`main.tex:261-266`), and the forward inclusion `AffTMClass ⊆ AWPP` of **Theorem 7**
(`main.tex:255-257`). The reverse inclusion and equality `AffTM = AWPP` are completed in
`Papers.arxiv_2108_11454.AffineTMChar`.

## Main definitions

* `Papers.arxiv_2108_11454.AffTM`: a multi-tape Turing machine with real-valued transition
  weights summing to `+1` from every running local view (`main.tex:249`).
* `Papers.arxiv_2108_11454.AffTM.runWeighted`: clocked weighted branch semantics multiplying
  transition weights along every computational path (`main.tex:249`).
* `Papers.arxiv_2108_11454.AffTM.acceptWeightAt`, `Papers.arxiv_2108_11454.AffTM.acceptWeight`:
  the total weight `α_M(x)` of accepting paths (`main.tex:253`).
* `Papers.arxiv_2108_11454.AffTM.affineWeightAt`: the quasi-probability weight assigned to
  each configuration at step `t` (`main.tex:261`).
* `Papers.arxiv_2108_11454.AffTM.IsEfficient`, `Papers.arxiv_2108_11454.AffTM.IsProper`,
  `Papers.arxiv_2108_11454.AffTM.DecidesWithBoundedError`: polynomial all-branch halting,
  `0 ≤ α_M(x) ≤ 1`, and `2/3` vs `1/3` acceptance separation (`main.tex:254`).
* `Papers.arxiv_2108_11454.AffTMClass`, `Papers.arxiv_2108_11454.AffTMClassRational`: the
  classes of languages decided with bounded error by efficient proper AffTMs with
  polynomial-time computable (resp. rational) transition weights.

## Main results

* `Papers.arxiv_2108_11454.AffTM.sum_weights_runWeighted`: the sum of weights over all
  computational branches is identically `+1` at every time step.
* `Papers.arxiv_2108_11454.AffTM.euclideanNorm_sq_le_one_of_nonneg`: Euclidean `2`-norm
  bound `≤ 1` for non-negative normalized configuration vectors (`main.tex:264`).
* `Papers.arxiv_2108_11454.afftm_subset_awpp`: every language decided by an efficient proper
  AffTM with polynomial-time computable weights lies in `AWPP`.
-/

public section

namespace Papers.arxiv_2108_11454

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM
open scoped BigOperators

/-! ### Part 1: Affine Turing Machines, weighted semantics, and affine-vector properties -/

/-- Helper: sum of a `List.flatMap` over a real-valued list equals the sum of inner sums. -/
private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- An **Affine Turing Machine** (`main.tex:249`): a multi-tape nondeterministic Turing machine
with `k` work tapes, binary alphabet `Bool`, and control states `State`, where each transition
carries a real-valued (not necessarily positive) weight and the weights of all transitions from
every non-halting local view sum to `+1`. -/
structure AffTM (k : ℕ) (State : Type) where
  /-- Initial control state. -/
  initial : State
  /-- Weighted transition list from each running state and head-symbol view. -/
  tr : State → Option Bool → (Fin k → Option Bool) → List (Turing.Action k Bool State × ℝ)
  /-- Affine normalization: transition weights from every running local view sum to `+1`. -/
  tr_sum_one : ∀ q a w, ((tr q a w).map Prod.snd).sum = 1

namespace AffTM

variable {k : ℕ} {State : Type}

/-- Underlying counting Turing machine obtained by forgetting the real weights. -/
@[expose] def toCTM (M : AffTM k State) : MultiTapeCTM k Bool State where
  initial := M.initial
  tr q a w _ := (M.tr q a w).map fun p => MultiTapeMachine.Action.emptyOracleEquiv.symm p.1

/-- Since transition weights sum to `1 ≠ 0`, every running local view has at least one
transition, so `M.toCTM` is automatically nonblocking. -/
theorem toCTM_nonblocking (M : AffTM k State) : M.toCTM.Nonblocking := by
  intro q a w hnil
  have h0 : M.tr q a w = [] := by
    simpa [toCTM] using hnil
  have hsum := M.tr_sum_one q a w
  rw [h0] at hsum
  norm_num at hsum

/-- The underlying action list of `M.toCTM` at a running configuration is `(M.tr ...).map .1`. -/
theorem toCTM_actions_some (M : AffTM k State) {x : List Bool} (cfg : Cfg k Bool State x)
    {q : State} (hq : cfg.state = some q) :
    M.toCTM.actions cfg = (M.tr q cfg.inputSymbol cfg.workTapeSymbols).map Prod.fst := by
  simp [MultiTapeCTM.actions, toCTM, hq, List.map_map, Function.comp_def]

/-- Clocked weighted execution (`main.tex:249`): enumerates all computational branches of length
at most `t`, associating to each branch the product of its transition weights. Halted
configurations remain halted with factor `1`. -/
def runWeighted (M : AffTM k State) :
    ℕ → {x : List Bool} → Cfg k Bool State x → List (Cfg k Bool State x × ℝ)
  | 0, _, cfg => [(cfg, 1)]
  | t + 1, _, cfg =>
    match cfg.state with
    | none => [(cfg, 1)]
    | some q =>
      (M.tr q cfg.inputSymbol cfg.workTapeSymbols).flatMap fun p =>
        (M.runWeighted t (p.1.apply cfg)).map fun r => (r.1, p.2 * r.2)

@[simp]
theorem runWeighted_zero (M : AffTM k State) {x : List Bool} (cfg : Cfg k Bool State x) :
    M.runWeighted 0 cfg = [(cfg, 1)] := by
  simp [runWeighted]

theorem runWeighted_halted (M : AffTM k State) {x : List Bool} {cfg : Cfg k Bool State x}
    (h : cfg.Halted) : ∀ t, M.runWeighted t cfg = [(cfg, 1)]
  | 0 => by simp [runWeighted]
  | _ + 1 => by simp [runWeighted, h]

theorem runWeighted_succ_some (M : AffTM k State) {x : List Bool} (t : ℕ)
    (cfg : Cfg k Bool State x) {q : State} (hq : cfg.state = some q) :
    M.runWeighted (t + 1) cfg =
      (M.tr q cfg.inputSymbol cfg.workTapeSymbols).flatMap fun p =>
        (M.runWeighted t (p.1.apply cfg)).map fun r => (r.1, p.2 * r.2) := by
  simp [runWeighted, hq]

/-- Sequential composition of clocked weighted runs. -/
theorem runWeighted_add (M : AffTM k State) {x : List Bool} (t₁ t₂ : ℕ)
    (cfg : Cfg k Bool State x) :
    M.runWeighted (t₁ + t₂) cfg =
      (M.runWeighted t₁ cfg).flatMap fun p =>
        (M.runWeighted t₂ p.1).map fun r => (r.1, p.2 * r.2) := by
  induction t₁ generalizing cfg with
  | zero =>
    simp [runWeighted]
  | succ t₁ ih =>
    cases hs : cfg.state with
    | none =>
      rw [M.runWeighted_halted hs (t₁ + 1 + t₂), M.runWeighted_halted hs (t₁ + 1)]
      simp [M.runWeighted_halted hs t₂]
    | some q =>
      rw [Nat.succ_add, M.runWeighted_succ_some (t₁ + t₂) cfg hs,
        M.runWeighted_succ_some t₁ cfg hs, List.flatMap_assoc]
      refine List.flatMap_congr fun p _ => ?_
      rw [ih (p.1.apply cfg), List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun r _ => ?_
      simp [List.map_map, Function.comp_def, mul_assoc]

/-- Forgetting weights from `M.runWeighted` reproduces `MultiTapeCTM.runList M.toCTM` exactly. -/
theorem map_fst_runWeighted_eq_runList (M : AffTM k State) {x : List Bool} (t : ℕ)
    (cfg : Cfg k Bool State x) :
    (M.runWeighted t cfg).map Prod.fst = MultiTapeCTM.runList M.toCTM t cfg := by
  induction t generalizing cfg with
  | zero => simp [runWeighted]
  | succ t ih =>
    cases hs : cfg.state with
    | none =>
      rw [M.runWeighted_halted hs (t + 1), MultiTapeCTM.runList_halted M.toCTM hs (t + 1)]
      rfl
    | some q =>
      rw [M.runWeighted_succ_some t cfg hs, MultiTapeCTM.runList_succ M.toCTM cfg t q hs,
        M.toCTM_actions_some cfg hs, List.map_flatMap, List.flatMap_map]
      refine List.flatMap_congr fun p _ => ?_
      simpa [List.map_map, Function.comp_def] using ih (p.1.apply cfg)

/-- **Affine-vector weight conservation**: at every time step `t`, the quasi-probability weights
of all branches of an AffTM sum to `+1`. -/
theorem sum_weights_runWeighted (M : AffTM k State) {x : List Bool} (t : ℕ)
    (cfg : Cfg k Bool State x) :
    ((M.runWeighted t cfg).map Prod.snd).sum = 1 := by
  induction t generalizing cfg with
  | zero => simp [runWeighted]
  | succ t ih =>
    cases hs : cfg.state with
    | none => simp [M.runWeighted_halted hs (t + 1)]
    | some q =>
      rw [M.runWeighted_succ_some t cfg hs, List.map_flatMap, list_sum_flatMap]
      have hterm : ∀ p ∈ M.tr q cfg.inputSymbol cfg.workTapeSymbols,
          (((M.runWeighted t (p.1.apply cfg)).map fun r => (r.1, p.2 * r.2)).map Prod.snd).sum =
            p.2 := by
        intro p _
        have hmul : (((M.runWeighted t (p.1.apply cfg)).map fun r => (r.1, p.2 * r.2)).map
            Prod.snd) = ((M.runWeighted t (p.1.apply cfg)).map Prod.snd).map (p.2 * ·) := by
          simp [List.map_map, Function.comp_def]
        rw [hmul, List.sum_map_mul_left, List.map_id', ih (p.1.apply cfg), mul_one]
      have hcongr : ((M.tr q cfg.inputSymbol cfg.workTapeSymbols).map fun p =>
          (((M.runWeighted t (p.1.apply cfg)).map fun r => (r.1, p.2 * r.2)).map Prod.snd).sum) =
          (M.tr q cfg.inputSymbol cfg.workTapeSymbols).map Prod.snd :=
        List.map_congr_left hterm
      rw [hcongr]
      exact M.tr_sum_one q cfg.inputSymbol cfg.workTapeSymbols

/-- Once all branches have halted by step `t₁`, additional clock steps leave `runWeighted`
unchanged. -/
theorem runWeighted_add_of_halted (M : AffTM k State) {x : List Bool} (t₁ t₂ : ℕ)
    (cfg : Cfg k Bool State x) (h : M.toCTM.HaltsWithin t₁ cfg) :
    M.runWeighted (t₁ + t₂) cfg = M.runWeighted t₁ cfg := by
  rw [M.runWeighted_add t₁ t₂ cfg]
  have hmem : ∀ p ∈ M.runWeighted t₁ cfg, p.1.Halted := by
    intro p hp
    have hin : p.1 ∈ MultiTapeCTM.runList M.toCTM t₁ cfg := by
      rw [← M.map_fst_runWeighted_eq_runList t₁ cfg]
      exact List.mem_map_of_mem hp
    exact h.halted_of_mem_runList hin
  calc
    (M.runWeighted t₁ cfg).flatMap (fun p =>
        (M.runWeighted t₂ p.1).map fun r => (r.1, p.2 * r.2))
      = (M.runWeighted t₁ cfg).flatMap fun p => [p] := by
        refine List.flatMap_congr fun p hp => ?_
        rw [M.runWeighted_halted (hmem p hp) t₂]
        simp
    _ = M.runWeighted t₁ cfg := by simp

/-- The **affine vector** entry (`main.tex:261`): total quasi-probability weight of configuration
`target` at step `t` starting from `cfg`. -/
noncomputable def affineWeightAt (M : AffTM k State) {x : List Bool} (t : ℕ)
    (cfg target : Cfg k Bool State x) : ℝ :=
  by
    classical
    exact ((M.runWeighted t cfg).map fun p => if p.1 = target then p.2 else 0).sum

/-- The affine vector at step `t` is supported on the finite set of reachable configurations and
its entries sum to `+1`. -/
theorem sum_affineWeightAt_eq_one (M : AffTM k State) {x : List Bool} (t : ℕ)
    (cfg : Cfg k Bool State x) [DecidableEq (Cfg k Bool State x)] :
    ∑ target ∈ ((M.runWeighted t cfg).map Prod.fst).toFinset, M.affineWeightAt t cfg target =
      1 := by
  classical
  let S : Finset (Cfg k Bool State x) := ((M.runWeighted t cfg).map Prod.fst).toFinset
  have hsum_swap :
      ∑ target ∈ S, ((M.runWeighted t cfg).map fun p => if p.1 = target then p.2 else 0).sum =
        ((M.runWeighted t cfg).map fun p =>
          ∑ target ∈ S, if p.1 = target then p.2 else 0).sum := by
    induction (M.runWeighted t cfg) with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  have hunfold : ∑ target ∈ S, M.affineWeightAt t cfg target =
      ∑ target ∈ S, ((M.runWeighted t cfg).map fun p => if p.1 = target then p.2 else 0).sum := by
    refine Finset.sum_congr rfl fun target _ => ?_
    simp only [affineWeightAt]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    by_cases h : p.1 = target <;> simp [h]
  rw [show ((M.runWeighted t cfg).map Prod.fst).toFinset = S from rfl, hunfold, hsum_swap]
  have hcongr : ((M.runWeighted t cfg).map fun p =>
      ∑ target ∈ S, if p.1 = target then p.2 else 0) = (M.runWeighted t cfg).map Prod.snd := by
    refine List.map_congr_left fun p hp => ?_
    have hpS : p.1 ∈ S := List.mem_toFinset.mpr (List.mem_map_of_mem hp)
    rw [Finset.sum_ite_eq S p.1 (fun _ => p.2)]
    simp [hpS]
  rw [hcongr]
  exact M.sum_weights_runWeighted t cfg

/-- **Euclidean `2`-norm bound for non-negative affine vectors (`main.tex:264`)**: whenever the
configuration vector at step `t` is non-negative (e.g., when representing outcome probabilities
of an informationally complete measurement), its squared Euclidean norm is at most `1`. -/
theorem euclideanNorm_sq_le_one_of_nonneg (M : AffTM k State) {x : List Bool} (t : ℕ)
    (cfg : Cfg k Bool State x) [DecidableEq (Cfg k Bool State x)]
    (hnn : ∀ target, 0 ≤ M.affineWeightAt t cfg target) :
    ∑ target ∈ ((M.runWeighted t cfg).map Prod.fst).toFinset,
        (M.affineWeightAt t cfg target) ^ 2 ≤ 1 := by
  let S := ((M.runWeighted t cfg).map Prod.fst).toFinset
  have hsum : ∑ target ∈ S, M.affineWeightAt t cfg target = 1 :=
    M.sum_affineWeightAt_eq_one t cfg
  have hle1 : ∀ target ∈ S, M.affineWeightAt t cfg target ≤ 1 := fun target ht => by
    have hsingle := Finset.single_le_sum (fun y _ => hnn y) ht
    linarith
  calc ∑ target ∈ S, (M.affineWeightAt t cfg target) ^ 2
      ≤ ∑ target ∈ S, M.affineWeightAt t cfg target := by
        refine Finset.sum_le_sum fun target ht => ?_
        have h0 := hnn target
        have h1 := hle1 target ht
        nlinarith
    _ = 1 := hsum

/-- Total weight of halted accepting (`output == [true]`) branches after `t` steps from `cfg`
(`main.tex:253`). -/
def acceptWeightAt (M : AffTM k State) {x : List Bool} (t : ℕ) (cfg : Cfg k Bool State x) : ℝ :=
  (((M.runWeighted t cfg).filter fun p => p.1.state.isNone && (p.1.output == [true])).map
    Prod.snd).sum

private theorem acceptWeightAt_eq_map_sum (M : AffTM k State) {x : List Bool} (t : ℕ)
    (cfg : Cfg k Bool State x) :
    M.acceptWeightAt t cfg =
      ((M.runWeighted t cfg).map fun p =>
        if p.1.state.isNone && (p.1.output == [true]) then p.2 else 0).sum := by
  unfold acceptWeightAt
  induction (M.runWeighted t cfg) with
  | nil => simp
  | cons a l ih =>
    cases h : (a.1.state.isNone && (a.1.output == [true]))
    · simp only [List.filter_cons, List.map_cons, List.sum_cons, h, Bool.false_eq_true,
        ↓reduceIte, zero_add, ih]
    · simp only [List.filter_cons, List.map_cons, List.sum_cons, h, ↓reduceIte, ih]

theorem acceptWeightAt_zero (M : AffTM k State) {x : List Bool} (cfg : Cfg k Bool State x) :
    M.acceptWeightAt 0 cfg =
      if cfg.state.isNone && (cfg.output == [true]) then 1 else 0 := by
  rw [acceptWeightAt_eq_map_sum, runWeighted_zero]
  simp

theorem acceptWeightAt_halted (M : AffTM k State) {x : List Bool} {cfg : Cfg k Bool State x}
    (h : cfg.Halted) (t : ℕ) :
    M.acceptWeightAt t cfg = if cfg.output == [true] then 1 else 0 := by
  rw [acceptWeightAt_eq_map_sum, M.runWeighted_halted h t]
  have hs : cfg.state = none := h
  simp [hs]

theorem acceptWeightAt_halted_of_output_ne (M : AffTM k State) {x : List Bool}
    {cfg : Cfg k Bool State x} (h : cfg.Halted) (hne : cfg.output ≠ [true]) (t : ℕ) :
    M.acceptWeightAt t cfg = 0 := by
  rw [M.acceptWeightAt_halted h t]
  have hbeq : (cfg.output == [true]) = false := beq_false_of_ne hne
  simp [hbeq]

theorem acceptWeightAt_succ_some (M : AffTM k State) {x : List Bool} (t : ℕ)
    (cfg : Cfg k Bool State x) {q : State} (hq : cfg.state = some q) :
    M.acceptWeightAt (t + 1) cfg =
      ((M.tr q cfg.inputSymbol cfg.workTapeSymbols).map fun p =>
        p.2 * M.acceptWeightAt t (p.1.apply cfg)).sum := by
  rw [acceptWeightAt_eq_map_sum, M.runWeighted_succ_some t cfg hq, List.map_flatMap,
    list_sum_flatMap]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [acceptWeightAt_eq_map_sum]
  have hmap : (((M.runWeighted t (p.1.apply cfg)).map fun r => (r.1, p.2 * r.2)).map fun r =>
      if r.1.state.isNone && (r.1.output == [true]) then r.2 else 0) =
      ((M.runWeighted t (p.1.apply cfg)).map fun r =>
        if r.1.state.isNone && (r.1.output == [true]) then r.2 else 0).map (p.2 * ·) := by
    simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left fun r _ => ?_
    split_ifs <;> ring
  rw [hmap, List.sum_map_mul_left, List.map_id']

/-- All computational branches of `M` on input `x` halt within `t` steps (`main.tex:253-254`). -/
@[expose] def HaltsWithin (M : AffTM k State) (t : ℕ) (x : List Bool) : Prop :=
  M.toCTM.HaltsWithin t (Cfg.init M.initial x)

/-- Once all branches halt within `t₁` and `t₂`, the acceptance weight `acceptWeightAt` is
independent of the chosen sufficient clock. -/
theorem acceptWeightAt_eq_of_haltsWithin (M : AffTM k State) {x : List Bool} {t₁ t₂ : ℕ}
    (h₁ : M.HaltsWithin t₁ x) (h₂ : M.HaltsWithin t₂ x) :
    M.acceptWeightAt t₁ (Cfg.init M.initial x) = M.acceptWeightAt t₂ (Cfg.init M.initial x) := by
  rcases le_total t₁ t₂ with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    simp only [acceptWeightAt, M.runWeighted_add_of_halted t₁ d _ h₁]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    simp only [acceptWeightAt, M.runWeighted_add_of_halted t₂ d _ h₂]

/-- If `runWeighted t₁ cfg` deterministically reaches a single configuration `cfg'` with weight `1`,
then `acceptWeightAt (t₁ + t₂) cfg = acceptWeightAt t₂ cfg'`. -/
theorem acceptWeightAt_add_of_singleton (M : AffTM k State) {x : List Bool} (t₁ t₂ : ℕ)
    (cfg cfg' : Cfg k Bool State x) (h : M.runWeighted t₁ cfg = [(cfg', 1)]) :
    M.acceptWeightAt (t₁ + t₂) cfg = M.acceptWeightAt t₂ cfg' := by
  simp only [acceptWeightAt, M.runWeighted_add t₁ t₂ cfg, h, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, one_mul, Prod.mk.eta, List.map_id']

/-- An AffTM is **efficient** (`main.tex:254`) if all branches on every input `x` halt within
`clock.eval x.length` steps for a fixed polynomial `clock`. -/
@[expose] def IsEfficient (M : AffTM k State) (clock : Polynomial ℕ) : Prop :=
  ∀ x : List Bool, M.HaltsWithin (clock.eval x.length) x

/-- Acceptance weight `α_M(x)` (`main.tex:253`) of an AffTM `M` with polynomial clock `clock`. -/
@[expose] def acceptWeight (M : AffTM k State) (clock : Polynomial ℕ) (x : List Bool) : ℝ :=
  M.acceptWeightAt (clock.eval x.length) (Cfg.init M.initial x)

/-- Once all branches halt within `t` and within `clock.eval x.length`, `M.acceptWeight clock x`
equals `M.acceptWeightAt t (Cfg.init M.initial x)`. -/
theorem acceptWeight_eq_of_haltsWithin (M : AffTM k State) (clock : Polynomial ℕ)
    {x : List Bool} {t : ℕ} (ht : M.HaltsWithin t x)
    (hc : M.HaltsWithin (clock.eval x.length) x) :
    M.acceptWeight clock x = M.acceptWeightAt t (Cfg.init M.initial x) :=
  M.acceptWeightAt_eq_of_haltsWithin hc ht

/-- With constant clock `1`, `M.acceptWeight 1 x` evaluates `acceptWeightAt 1`. -/
theorem acceptWeight_one (M : AffTM k State) (x : List Bool) :
    M.acceptWeight 1 x = M.acceptWeightAt 1 (Cfg.init M.initial x) := by
  simp [acceptWeight]

/-- With constant clock `1`, `M.HaltsWithin (1.eval x.length) x` means halting in `1` step. -/
theorem haltsWithin_one_iff (M : AffTM k State) (x : List Bool) :
    M.HaltsWithin ((1 : Polynomial ℕ).eval x.length) x ↔
      M.toCTM.HaltsWithin 1 (Cfg.init M.initial x) := by
  simp [HaltsWithin]

/-- An AffTM is **proper** (`main.tex:254`) if `0 ≤ α_M(x) ≤ 1` for every input `x`. -/
@[expose] def IsProper (M : AffTM k State) (clock : Polynomial ℕ) : Prop :=
  ∀ x : List Bool, 0 ≤ M.acceptWeight clock x ∧ M.acceptWeight clock x ≤ 1

/-- An AffTM **decides `L` with bounded error** (`main.tex:254`) if `2/3 ≤ α_M(x) ≤ 1` for
`x ∈ L` and `0 ≤ α_M(x) ≤ 1/3` for `x ∉ L`. -/
@[expose] def DecidesWithBoundedError (M : AffTM k State) (clock : Polynomial ℕ)
    (L : Set (List Bool)) : Prop :=
  (∀ x ∈ L, (2 : ℝ) / 3 ≤ M.acceptWeight clock x ∧ M.acceptWeight clock x ≤ 1) ∧
  (∀ x ∉ L, 0 ≤ M.acceptWeight clock x ∧ M.acceptWeight clock x ≤ (1 : ℝ) / 3)

/-- Transition weights are polynomial-time computable real numbers (the standard computability
condition on real-weighted Turing machines). -/
@[expose] def HasPolyTimeApproxWeights (M : AffTM k State) : Prop :=
  ∀ q a w (i : Fin (M.tr q a w).length), PolyTimeComputableReal ((M.tr q a w)[i].2)

/-- Transition weights are rational numbers (Lee & Selby 2016). -/
@[expose] def HasRationalWeights (M : AffTM k State) : Prop :=
  ∀ q a w (i : Fin (M.tr q a w).length), ∃ r : ℚ, ((M.tr q a w)[i].2) = (r : ℝ)

/-- Every rational-weighted AffTM has polynomial-time computable transition weights. -/
theorem HasRationalWeights.toPolyTimeApprox {M : AffTM k State}
    (h : M.HasRationalWeights) : M.HasPolyTimeApproxWeights := by
  intro q a w i
  rcases h q a w i with ⟨r, hr⟩
  rw [hr]
  exact PolyTimeComputableReal.of_rat r

end AffTM

/-- The class of languages decided with bounded error by some efficient proper AffTM with
polynomial-time computable transition weights (`main.tex:255-257`). -/
@[expose] def AffTMClass : Set (Set (List Bool)) :=
  { L | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : AffTM k State) (clock : Polynomial ℕ),
      M.HasPolyTimeApproxWeights ∧ M.IsEfficient clock ∧ M.IsProper clock ∧
      M.DecidesWithBoundedError clock L }

/-- The class of languages decided with bounded error by some efficient proper AffTM with
rational transition weights (`main.tex:255-257`). -/
@[expose] def AffTMClassRational : Set (Set (List Bool)) :=
  { L | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : AffTM k State) (clock : Polynomial ℕ),
      M.HasRationalWeights ∧ M.IsEfficient clock ∧ M.IsProper clock ∧
      M.DecidesWithBoundedError clock L }

theorem afftmClassRational_subset_afftmClass : AffTMClassRational ⊆ AffTMClass := by
  rintro L ⟨k, State, hfin, M, clock, hrat, heff, hprop, hdec⟩
  exact ⟨k, State, hfin, M, clock, hrat.toPolyTimeApprox, heff, hprop, hdec⟩

/-! ### Part 2: Forward inclusion `AffTMClass ⊆ AWPP` -/

private def padRun {k : ℕ} {State : Type} {x : List Bool} (M : MultiTapeCTM k Bool State) :
    Cfg k Bool State x → List ℕ → Option (Cfg k Bool State x)
  | cfg, [] => some cfg
  | cfg, idx :: rest =>
    match cfg.state with
    | none => if idx = 0 then padRun M cfg rest else none
    | some _ => (M.step? cfg idx).bind fun next => padRun M next rest

private theorem padRun_append {k : ℕ} {State : Type} {x : List Bool}
    (M : MultiTapeCTM k Bool State) (cfg : Cfg k Bool State x) (l₁ l₂ : List ℕ) :
    padRun M cfg (l₁ ++ l₂) = (padRun M cfg l₁).bind fun mid => padRun M mid l₂ := by
  induction l₁ generalizing cfg with
  | nil => simp [padRun]
  | cons idx rest ih =>
    cases hs : cfg.state with
    | none =>
      by_cases h0 : idx = 0
      · subst h0; simp [padRun, hs, ih]
      · simp [padRun, hs, h0]
    | some q =>
      simp only [List.cons_append, padRun, hs, Option.bind_assoc]
      cases M.step? cfg idx with
      | none => rfl
      | some next => exact ih next

private theorem decodeCertificate_eq_some_iff_padRun {k : ℕ} {State : Type} {x : List Bool}
    (M : MultiTapeCTM k Bool State) (cfg : Cfg k Bool State x) (word : List ℕ)
    (final : Cfg k Bool State x) :
    (∃ choices, M.decodeCertificate cfg word = some (choices, final)) ↔
      padRun M cfg word = some final ∧ final.Halted := by
  induction word generalizing cfg with
  | nil =>
    cases hs : cfg.state with
    | none =>
      simp only [MultiTapeCTM.decodeCertificate, hs, List.length_nil, List.replicate_zero,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq, exists_eq_left', padRun]
      constructor
      · rintro rfl; exact ⟨rfl, hs⟩
      · rintro ⟨rfl, _⟩; rfl
    | some q =>
      simp only [MultiTapeCTM.decodeCertificate, hs, reduceCtorEq, exists_false, padRun,
        Option.some.injEq, false_iff, not_and]
      rintro rfl hh
      have hnone : cfg.state = none := hh
      rw [hs] at hnone
      cases hnone
  | cons idx rest ih =>
    cases hs : cfg.state with
    | none =>
      rw [M.decodeCertificate_of_halted hs]
      by_cases h0 : idx = 0
      · subst h0
        simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and, padRun, hs,
          ↓reduceIte]
        have hih := ih cfg
        rw [M.decodeCertificate_of_halted hs] at hih
        exact hih
      · have hne : idx :: rest ≠ List.replicate (rest.length + 1) 0 := by
          simp [List.replicate_succ, h0]
        simp [hne, padRun, hs, h0]
    | some q =>
      simp only [MultiTapeCTM.decodeCertificate, hs, bind, Option.bind_eq_some_iff,
        Option.map_eq_some_iff, padRun]
      constructor
      · rintro ⟨choices, next, hstep, ⟨c', f'⟩, hdec, heq⟩
        cases heq
        have hfin := (ih next).mp ⟨c', hdec⟩
        exact ⟨⟨next, hstep, hfin.1⟩, hfin.2⟩
      · rintro ⟨⟨next, hstep, hpad⟩, hhalt⟩
        obtain ⟨c', hdec⟩ := (ih next).mpr ⟨hpad, hhalt⟩
        exact ⟨idx :: c', next, hstep, (c', final), hdec, rfl⟩

private theorem runBinary_represents_padRun {k : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) {width : ℕ} (hwidth : 0 < width) {x word : List Bool}
    (t : ℕ) (hlen : word.length = t * width) :
    (∀ cfg, padRun M (Cfg.init M.initial x) (MultiTapeCTM.binaryIndices t width word) = some cfg →
      ∃ fin, (MultiTapeCTM.Checker.runBinary M width (x, word)).2 = some fin ∧
        ∃ h_in : fin.tapes.input = x, fin.tapes.Represents (h_in ▸ cfg)) ∧
    (padRun M (Cfg.init M.initial x) (MultiTapeCTM.binaryIndices t width word) = none →
      (MultiTapeCTM.Checker.runBinary M width (x, word)).2 = none) := by
  have haux : ∀ (n : ℕ) (w : List Bool) (_hw : w.length = n * width)
      (fin0 : MultiTapeCTM.Checker.Storage k State)
      (cfg0 : Cfg k Bool State fin0.tapes.input),
      fin0.tapes.Represents cfg0 →
      (∀ cfg, padRun M cfg0 (MultiTapeCTM.binaryIndices n width w) = some cfg →
        ∃ fin, ((MultiTapeCTM.Checker.binaryStep M width)^[n] (w, some fin0)).2 = some fin ∧
          ∃ h_in : fin.tapes.input = fin0.tapes.input, fin.tapes.Represents (h_in ▸ cfg)) ∧
      (padRun M cfg0 (MultiTapeCTM.binaryIndices n width w) = none →
        ((MultiTapeCTM.Checker.binaryStep M width)^[n] (w, some fin0)).2 = none) := by
    intro n
    induction n with
    | zero =>
      intro w hw fin0 cfg0 hrep
      have hw0 : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
      subst hw0
      have hbi : MultiTapeCTM.binaryIndices 0 width [] = [] := by
        simp [MultiTapeCTM.binaryIndices, BitString.listRows]
      rw [hbi]
      simp only [Function.iterate_zero_apply, padRun, Option.some.injEq, reduceCtorEq,
        IsEmpty.forall_iff, and_true]
      rintro cfg rfl
      exact ⟨fin0, rfl, rfl, hrep⟩
    | succ n ih =>
      intro w hw fin0 cfg0 hrep
      have htake : (w.take width).length = width := by
        rw [List.length_take, hw, Nat.succ_mul]
        exact Nat.min_eq_left (Nat.le_add_left width (n * width))
      have hdrop : (w.drop width).length = n * width := by
        rw [List.length_drop, hw, Nat.succ_mul, Nat.add_sub_cancel]
      have hrows := BitString.listRows_succ_append n width htake (w.drop width)
      rw [List.take_append_drop] at hrows
      have hval : BitString.boundedBinaryValue (2 ^ width) (w.take width) =
          BitString.binaryValue (w.take width) := by
        rw [BitString.boundedBinaryValue_eq, Nat.min_eq_right]
        exact (by simpa only [htake] using (BitString.binaryValue_lt_two_pow (w.take width)).le)
      have hbindices : MultiTapeCTM.binaryIndices (n + 1) width w =
          BitString.binaryValue (w.take width) ::
            MultiTapeCTM.binaryIndices n width (w.drop width) := by
        simp [MultiTapeCTM.binaryIndices, hrows]
      have hnone_iter : ∀ (m : ℕ) (u : List Bool),
          ((MultiTapeCTM.Checker.binaryStep M width)^[m] (u, none)).2 = none := by
        intro m
        induction m with
        | zero => intro u; rfl
        | succ m ihm =>
          intro u
          rw [Function.iterate_succ_apply]
          exact ihm (u.drop width)
      rw [Function.iterate_succ_apply, hbindices]
      change (∀ cfg, padRun M cfg0 (BitString.binaryValue (w.take width) ::
          MultiTapeCTM.binaryIndices n width (w.drop width)) = some cfg →
          ∃ fin, ((MultiTapeCTM.Checker.binaryStep M width)^[n]
            (w.drop width, MultiTapeCTM.Checker.indexStep M fin0
              (BitString.boundedBinaryValue (2 ^ width) (w.take width)))).2 = some fin ∧
            ∃ h_in : fin.tapes.input = fin0.tapes.input, fin.tapes.Represents (h_in ▸ cfg)) ∧
        (padRun M cfg0 (BitString.binaryValue (w.take width) ::
          MultiTapeCTM.binaryIndices n width (w.drop width)) = none →
          ((MultiTapeCTM.Checker.binaryStep M width)^[n]
            (w.drop width, MultiTapeCTM.Checker.indexStep M fin0
              (BitString.boundedBinaryValue (2 ^ width) (w.take width)))).2 = none)
      rw [hval]
      set idx := BitString.binaryValue (w.take width)
      cases hs : fin0.tapes.state with
      | none =>
        have hhalt : cfg0.Halted := hrep.state.symm.trans hs
        simp only [MultiTapeCTM.Checker.indexStep, hs, padRun, hhalt]
        by_cases h0 : idx = 0
        · simp only [h0, ↓reduceIte]
          exact ih (w.drop width) hdrop fin0 cfg0 hrep
        · simp only [h0, ↓reduceIte]
          exact ⟨fun _ h => by simp at h, fun _ => hnone_iter n (w.drop width)⟩
      | some q =>
        have hcfgq : cfg0.state = some q := hrep.state.symm.trans hs
        have hacts := MultiTapeCTM.Checker.localActions_eq_actions M hrep hs
        simp only [MultiTapeCTM.Checker.indexStep, hs, hacts, padRun, hcfgq, MultiTapeCTM.step?]
        cases hget : (M.actions cfg0)[idx]? with
        | none =>
          simp only [Option.map_none, Option.bind_none]
          exact ⟨fun _ h => by simp at h, fun _ => hnone_iter n (w.drop width)⟩
        | some act =>
          simp only [Option.map_some, Option.bind_some]
          exact ih (w.drop width) hdrop (fin0.step act Empty.elim Empty.elim) (act.apply cfg0)
            (hrep.step act)
  have hdiv : word.length / width = t := by rw [hlen, Nat.mul_div_cancel _ hwidth]
  unfold MultiTapeCTM.Checker.runBinary MultiTapeCTM.Checker.initial
  rw [hdiv]
  exact haux t word hlen (MultiTapeMachine.FiniteConfig.init M.initial x) (Cfg.init M.initial x)
    (FiniteCfg.represents_init M.initial x)

/-- Exact branch weight along a padded index sequence, yielding `0` on invalid indices, nonzero
post-halt padding, non-halting endpoints, or non-accepting outputs. -/
private def certWeight {k : ℕ} {State : Type} {x : List Bool} (M : AffTM k State) :
    Cfg k Bool State x → List ℕ → ℝ
  | cfg, [] => if cfg.state.isNone && (cfg.output == [true]) then 1 else 0
  | cfg, idx :: rest =>
    match cfg.state with
    | none => if idx = 0 then certWeight M cfg rest else 0
    | some q =>
      match (M.tr q cfg.inputSymbol cfg.workTapeSymbols)[idx]? with
      | none => 0
      | some p => p.2 * certWeight M (p.1.apply cfg) rest

private theorem sum_certWeight_eq_acceptWeightAt {k : ℕ} {State : Type} {x : List Bool}
    (M : AffTM k State) {width : ℕ}
    (hbound : ∀ q a w, (M.tr q a w).length ≤ 2 ^ width) (count : ℕ)
    (cfg : Cfg k Bool State x) :
    (∑ word : BitString (count * width),
      certWeight M cfg (MultiTapeCTM.binaryIndices count width (List.ofFn word))) =
      M.acceptWeightAt count cfg := by
  induction count generalizing cfg with
  | zero =>
    let emptyW : BitString (0 * width) := fun i =>
      (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim
    have huniq : (Finset.univ : Finset (BitString (0 * width))) = {emptyW} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim
    rw [huniq, Finset.sum_singleton]
    simp [MultiTapeCTM.binaryIndices, BitString.listRows, certWeight, M.acceptWeightAt_zero]
  | succ count ih =>
    let splitEquiv : BitString ((count + 1) * width) ≃
        BitString width × BitString (count * width) :=
      { toFun := fun w =>
          (fun i => w ⟨i.val, by nlinarith [i.isLt]⟩,
           fun j => w ⟨width + j.val, by nlinarith [j.isLt]⟩)
        invFun := fun p i =>
          if hi : i.val < width then p.1 ⟨i.val, hi⟩
          else p.2 ⟨i.val - width, by
            have hi_lt : i.val < count * width + width := by simpa [Nat.succ_mul] using i.isLt
            omega⟩
        left_inv := fun w => by
          funext i
          by_cases hi : i.val < width
          · simp [hi]
          · simp only [hi, ↓reduceDIte]
            congr 1; apply Fin.ext; simp; omega
        right_inv := fun ⟨b₀, bR⟩ => by
          ext i
          · simp [i.isLt]
          · have hnot : ¬ (width + i.val < width) := by omega
            simp [hnot] }
    rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
    have hindices : ∀ (b₀ : BitString width) (bR : BitString (count * width)),
        MultiTapeCTM.binaryIndices (count + 1) width (List.ofFn (splitEquiv.symm (b₀, bR))) =
          BitString.binaryValue (List.ofFn b₀) ::
            MultiTapeCTM.binaryIndices count width (List.ofFn bR) := by
      intro b₀ bR
      have hcat : List.ofFn (splitEquiv.symm (b₀, bR)) = List.ofFn b₀ ++ List.ofFn bR := by
        apply List.ext_getElem
        · simp [Nat.succ_mul, add_comm]
        · intro i hi1 hi2
          rw [List.getElem_ofFn, List.getElem_append]
          by_cases hlt : i < width
          · simp [splitEquiv, hlt]
          · simp [splitEquiv, hlt]
      have hrows := BitString.listRows_succ_append count width
        (by simp : (List.ofFn b₀).length = width) (List.ofFn bR)
      rw [hcat, MultiTapeCTM.binaryIndices, hrows, List.map_cons]
      rfl
    simp_rw [hindices]
    let bvEquiv : BitString width ≃ Fin (2 ^ width) :=
      { toFun := fun b =>
          ⟨BitString.binaryValue (List.ofFn b), by
            simpa using BitString.binaryValue_lt_two_pow (List.ofFn b)⟩
        invFun := fun n i => (BitString.binaryWord width n.val).get
          ⟨i.val, by rw [BitString.length_binaryWord n.isLt]; exact i.isLt⟩
        left_inv := fun b => by
          have hbw : BitString.binaryWord width (BitString.binaryValue (List.ofFn b)) =
              List.ofFn b :=
            BitString.binaryValue_injective_of_length_eq
              (by rw [BitString.length_binaryWord
                (by simpa using BitString.binaryValue_lt_two_pow (List.ofFn b)), List.length_ofFn])
              (by simp)
          funext i
          have hget : (BitString.binaryWord width (BitString.binaryValue (List.ofFn b)))[i.val]? =
              (List.ofFn b)[i.val]? := congrArg (·[i.val]?) hbw
          have hlen1 : i.val < (BitString.binaryWord width
              (BitString.binaryValue (List.ofFn b))).length := by
            rw [BitString.length_binaryWord
              (by simpa using BitString.binaryValue_lt_two_pow (List.ofFn b))]
            exact i.isLt
          have hlen2 : i.val < (List.ofFn b).length := by simp
          rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2] at hget
          simpa using Option.some.inj hget
        right_inv := fun n => by
          apply Fin.ext
          have hofFn : List.ofFn (fun i : Fin width => (BitString.binaryWord width n.val).get
              ⟨i.val, by rw [BitString.length_binaryWord n.isLt]; exact i.isLt⟩) =
              BitString.binaryWord width n.val := by
            apply List.ext_getElem
            · simp [BitString.length_binaryWord n.isLt]
            · intro i hi1 hi2
              simp
          change BitString.binaryValue (List.ofFn fun i : Fin width =>
            (BitString.binaryWord width n.val).get
              ⟨i.val, by rw [BitString.length_binaryWord n.isLt]; exact i.isLt⟩) = n.val
          rw [hofFn]
          exact BitString.binaryValue_binaryWord width n.val }
    rw [← Equiv.sum_comp bvEquiv.symm]
    have hbv : ∀ n : Fin (2 ^ width), BitString.binaryValue (List.ofFn (bvEquiv.symm n)) = n.val :=
      fun n => congrArg Fin.val (bvEquiv.apply_symm_apply n)
    simp_rw [hbv]
    cases hs : cfg.state with
    | none =>
      simp only [certWeight, hs]
      have h0lt : 0 < 2 ^ width := Nat.two_pow_pos width
      rw [Finset.sum_eq_single (⟨0, h0lt⟩ : Fin (2 ^ width))]
      · simp only [↓reduceIte, ih cfg, M.acceptWeightAt_halted hs (count + 1),
          M.acceptWeightAt_halted hs count]
      · intro b _ hb
        have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
        simp [hb0]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | some q =>
      simp only [certWeight, hs]
      rw [M.acceptWeightAt_succ_some count cfg hs]
      set L := M.tr q cfg.inputSymbol cfg.workTapeSymbols
      have hLle : L.length ≤ 2 ^ width := hbound q cfg.inputSymbol cfg.workTapeSymbols
      have hsum_L : (L.map fun p => p.2 * M.acceptWeightAt count (p.1.apply cfg)).sum =
          ∑ i : Fin L.length, (L[i]).2 * M.acceptWeightAt count ((L[i]).1.apply cfg) := by
        have hgen : ∀ (l : List (Turing.Action k Bool State × ℝ))
            (f : Turing.Action k Bool State × ℝ → ℝ),
            (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
          intro l f
          induction l with
          | nil => simp
          | cons a l ihl =>
            rw [List.map_cons, List.sum_cons, ihl]
            exact (Fin.sum_univ_succ (fun i : Fin (l.length + 1) => f (a :: l)[i])).symm
        exact hgen L fun p => p.2 * M.acceptWeightAt count (p.1.apply cfg)
      rw [hsum_L]
      have hsplit_fin :
          (∑ idx : Fin (2 ^ width),
            ∑ bR : BitString (count * width),
              match L[idx.val]? with
              | none => 0
              | some p => p.2 * certWeight M (p.1.apply cfg)
                  (MultiTapeCTM.binaryIndices count width (List.ofFn bR))) =
          ∑ idx : Fin (2 ^ width),
            if h : idx.val < L.length then
              (L[idx.val]).2 * M.acceptWeightAt count ((L[idx.val]).1.apply cfg)
            else 0 := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        by_cases hlt : idx.val < L.length
        · rw [List.getElem?_eq_getElem hlt]
          simp only [hlt, ↓reduceDIte, ← Finset.mul_sum, ih]
        · rw [List.getElem?_eq_none (not_lt.mp hlt)]
          simp [hlt]
      rw [hsplit_fin, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun idx : Fin (2 ^ width) => idx.val < L.length)]
      have hzero_not : (∑ idx ∈ Finset.univ.filter
          (fun idx : Fin (2 ^ width) => ¬ idx.val < L.length),
          if h : idx.val < L.length then
            (L[idx.val]).2 * M.acceptWeightAt count ((L[idx.val]).1.apply cfg)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun idx hidx => ?_
        have hnot := (Finset.mem_filter.mp hidx).2
        simp [hnot]
      rw [hzero_not, add_zero]
      refine Finset.sum_bij (fun idx hidx => ⟨idx.val, (Finset.mem_filter.mp hidx).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val (n := L.length)) h)
      · intro i _
        exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hLle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro idx hidx
        simp [(Finset.mem_filter.mp hidx).2]

private theorem computableInPolyTime_nat_cases_lt {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (B : ℕ) (idx : α → ℕ) (hidx : ComputableInPolyTime idx encA encUnary)
    (branch : ℕ → α → β) (fallback : α → β)
    (hbranch : ∀ j < B, ComputableInPolyTime (branch j) encA encB)
    (hfallback : ComputableInPolyTime fallback encA encB) :
    ComputableInPolyTime (fun a => if idx a < B then branch (idx a) a else fallback a)
      encA encB := by
  induction B with
  | zero =>
    simpa using hfallback
  | succ B ih =>
    have htail := ih (fun j hj => hbranch j (Nat.lt_succ_of_lt hj))
    have hcond : ComputableInPolyTime (fun a => idx a == B) encA encBool :=
      ComputableInPolyTime.unary_beq hidx (ComputableInPolyTime.const B)
    refine (ComputableInPolyTime.ite' hcond (hbranch B (Nat.lt_succ_self B)) htail).of_enc_eq
      fun a => ?_
    congr 1
    by_cases hEq : idx a = B
    · simp [hEq]
    · have hbeq : (idx a == B) = false := beq_false_of_ne hEq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : idx a < B
      · have hlt' : idx a < B + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt']
      · have hlt' : ¬ (idx a < B + 1) := by omega
        simp [hlt, hlt']

/-- Step weight along a valid padded replay. -/
private def exactStepWeight {k : ℕ} {State : Type} {x : List Bool} (M : AffTM k State)
    (cfgOpt : Option (Cfg k Bool State x)) (idx : ℕ) : ℝ :=
  match cfgOpt with
  | none => 0
  | some cfg =>
    match cfg.state with
    | none => if idx = 0 then 1 else 0
    | some q =>
      match (M.tr q cfg.inputSymbol cfg.workTapeSymbols)[idx]? with
      | none => 0
      | some p => p.2

private theorem certWeight_eq_prod_of_padRun_accept {k : ℕ} {State : Type} {x : List Bool}
    (M : AffTM k State) (cfg : Cfg k Bool State x) (indices : List ℕ)
    {final : Cfg k Bool State x}
    (hpad : padRun M.toCTM cfg indices = some final) (hhalt : final.Halted)
    (hacc : final.output = [true]) :
    certWeight M cfg indices =
      ∏ t ∈ Finset.range indices.length,
        exactStepWeight M (padRun M.toCTM cfg (indices.take t)) (indices.getD t 0) := by
  induction indices generalizing cfg with
  | nil =>
    simp only [padRun, Option.some.injEq] at hpad
    subst hpad
    have hnone : cfg.state = none := hhalt
    simp [certWeight, hnone, hacc]
  | cons idx rest ih =>
    rw [List.length_cons, Finset.prod_range_succ']
    cases hs : cfg.state with
    | none =>
      simp only [padRun, hs] at hpad
      by_cases hidx0 : idx = 0
      · subst hidx0
        simp only [↓reduceIte] at hpad
        have hhead : exactStepWeight M (padRun M.toCTM cfg ((0 :: rest).take 0))
            ((0 :: rest).getD 0 0) = 1 := by
          simp [padRun, exactStepWeight, hs]
        rw [hhead, mul_one]
        simp only [certWeight, hs, ↓reduceIte]
        rw [ih cfg hpad]
        refine Finset.prod_congr rfl fun t _ => ?_
        simp [padRun, hs]
      · simp [hidx0] at hpad
    | some q =>
      simp only [padRun, hs, MultiTapeCTM.step?, M.toCTM_actions_some cfg hs,
        List.getElem?_map] at hpad
      cases hget : (M.tr q cfg.inputSymbol cfg.workTapeSymbols)[idx]? with
      | none =>
        simp [hget] at hpad
      | some p =>
        simp only [hget, Option.map_some, Option.bind_some] at hpad
        have hhead : exactStepWeight M (padRun M.toCTM cfg ((idx :: rest).take 0))
            ((idx :: rest).getD 0 0) = p.2 := by
          simp [padRun, exactStepWeight, hs, hget]
        rw [hhead, mul_comm]
        simp only [certWeight, hs, hget]
        rw [ih (p.1.apply cfg) hpad]
        congr 1
        refine Finset.prod_congr rfl fun t _ => ?_
        have hstep : padRun M.toCTM cfg ((idx :: rest).take (t + 1)) =
            padRun M.toCTM (p.1.apply cfg) (rest.take t) := by
          simp [padRun, hs, MultiTapeCTM.step?, M.toCTM_actions_some cfg hs, hget]
        rw [hstep]
        rfl

private theorem certWeight_eq_zero_of_not_accept {k : ℕ} {State : Type} {x : List Bool}
    (M : AffTM k State) (cfg : Cfg k Bool State x) (indices : List ℕ)
    (h : ∀ final, padRun M.toCTM cfg indices = some final →
      final.Halted → final.output ≠ [true]) :
    certWeight M cfg indices = 0 := by
  induction indices generalizing cfg with
  | nil =>
    cases hs : cfg.state with
    | none =>
      have hne := h cfg rfl hs
      have hbeq : (cfg.output == [true]) = false := beq_false_of_ne hne
      simp [certWeight, hs, hbeq]
    | some q =>
      simp [certWeight, hs]
  | cons idx rest ih =>
    cases hs : cfg.state with
    | none =>
      by_cases hidx0 : idx = 0
      · subst hidx0
        simp only [certWeight, hs, ↓reduceIte]
        exact ih cfg fun final hpad hhalt => h final (by simpa [padRun, hs] using hpad) hhalt
      · simp [certWeight, hs, hidx0]
    | some q =>
      simp only [certWeight, hs]
      cases hget : (M.tr q cfg.inputSymbol cfg.workTapeSymbols)[idx]? with
      | none => rfl
      | some p =>
        simp only
        rw [ih (p.1.apply cfg)]
        · ring
        · intro final hpad hhalt
          apply h final _ hhalt
          simp [padRun, hs, MultiTapeCTM.step?, M.toCTM_actions_some cfg hs, hget, hpad]

/-- **Forward direction of Theorem 7 (`main.tex:255-257`)**: every language decided with bounded
error by an efficient proper AffTM with polynomial-time computable weights belongs to `AWPP`. -/
theorem afftm_subset_awpp : AffTMClass ⊆ AWPP encBits := by
  classical
  rintro L ⟨k, State, hfin, M, clock, hweights, heff, hprop, hdec⟩
  let _ : Fintype State := Fintype.ofFinite State
  let _ : Fintype (State × Option Bool × (Fin k → Option Bool)) := inferInstance
  let maxBranch : ℕ :=
    (Finset.univ : Finset (State × Option Bool × (Fin k → Option Bool))).sup
      (fun v => (M.tr v.1 v.2.1 v.2.2).length) + 1
  let width : ℕ := Nat.size maxBranch + 1
  have hwidth_pos : 0 < width := Nat.succ_pos _
  have hbound : ∀ q a w, (M.tr q a w).length ≤ 2 ^ width := by
    intro q a w
    have hsup : (M.tr q a w).length ≤ maxBranch := by
      have hle := Finset.le_sup (f := fun v : State × Option Bool × (Fin k → Option Bool) =>
        (M.tr v.1 v.2.1 v.2.2).length) (Finset.mem_univ (q, a, w))
      dsimp only at hle
      omega
    have hsz : maxBranch < 2 ^ Nat.size maxBranch := Nat.lt_size_self maxBranch
    have hpow : 2 ^ Nat.size maxBranch ≤ 2 ^ width :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    omega
  -- Choose a dyadic approximation for every transition weight of `M`.
  have hex_dyad : ∀ (q : State) (a : Option Bool) (w : Fin k → Option Bool) (j : ℕ)
      (_hj : j < (M.tr q a w).length),
      ∃ num : ℕ → ℤ, ComputableInPolyTime num encUnary encIntBin ∧
        ∀ m : ℕ, |(M.tr q a w)[j].2 - (num m : ℝ) / (2 : ℝ) ^ m| ≤ (1 / 2 : ℝ) ^ m := by
    intro q a w j hj
    rcases polyTimeDyadic_of_fin_table (fun _ : Fin 1 => (M.tr q a w)[j].2)
      (fun _ => (hweights q a w ⟨j, hj⟩).toDyadic) with ⟨tNum, htPoly, htErr, -⟩
    exact ⟨fun m => tNum (0, m),
      htPoly.comp ((ComputableInPolyTime.const 0).prod ComputableInPolyTime.id'),
      fun m => htErr 0 m⟩
  let wNum : (q : State) → (a : Option Bool) → (w : Fin k → Option Bool) →
      (j : ℕ) → ℕ → ℤ := fun q a w j m =>
    if hj : j < (M.tr q a w).length then
      (hex_dyad q a w j hj).choose m
    else 0
  have hwNum_poly : ∀ q a w j, ComputableInPolyTime (wNum q a w j) encUnary encIntBin := by
    intro q a w j
    by_cases hj : j < (M.tr q a w).length
    · refine (hex_dyad q a w j hj).choose_spec.1.of_enc_eq fun m => ?_
      simp [wNum, hj]
    · refine (ComputableInPolyTime.const (0 : ℤ) (encIn := encUnary)
        (encOut := encIntBin)).of_enc_eq fun m => ?_
      simp [wNum, hj]
  have hwNum_err : ∀ q a w (j : ℕ) (hj : j < (M.tr q a w).length) (m : ℕ),
      |(M.tr q a w)[j].2 - (wNum q a w j m : ℝ) / (2 : ℝ) ^ m| ≤ (1 / 2 : ℝ) ^ m := by
    intro q a w j hj m
    simpa [wNum, hj] using (hex_dyad q a w j hj).choose_spec.2 m
  -- Uniform upper bound `2 ^ boundScale` on all transition weights of `M`.
  let boundScale : ℕ :=
    (Finset.univ : Finset (State × Option Bool × (Fin k → Option Bool))).sup (fun v =>
      ((M.tr v.1 v.2.1 v.2.2).map fun p => Nat.ceil |p.2|).foldr max 0) + 1
  have hweight_le : ∀ q a w (j : ℕ) (hj : j < (M.tr q a w).length),
      |(M.tr q a w)[j].2| ≤ (2 : ℝ) ^ boundScale := by
    intro q a w j hj
    have hfold : ∀ (l : List ℕ) (n : ℕ), n ∈ l → n ≤ l.foldr max 0 := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons a l ih =>
        intro n hn
        rcases List.mem_cons.mp hn with rfl | hmem
        · exact le_max_left _ _
        · exact (ih n hmem).trans (le_max_right _ _)
    have hmem : Nat.ceil |(M.tr q a w)[j].2| ∈
        ((M.tr q a w).map fun p => Nat.ceil |p.2|) :=
      List.mem_map.mpr ⟨(M.tr q a w)[j], List.getElem_mem hj, rfl⟩
    have h1 : |(M.tr q a w)[j].2| ≤ (Nat.ceil |(M.tr q a w)[j].2| : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil |(M.tr q a w)[j].2| ≤ boundScale := by
      have hs1 := hfold _ _ hmem
      have hs2 := Finset.le_sup (f := fun v : State × Option Bool × (Fin k → Option Bool) =>
        ((M.tr v.1 v.2.1 v.2.2).map fun p => Nat.ceil |p.2|).foldr max 0)
        (Finset.mem_univ (q, a, w))
      dsimp only at hs2
      omega
    have h3 : (boundScale : ℝ) ≤ (2 : ℝ) ^ boundScale := by
      exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := boundScale))
    exact h1.trans ((Nat.cast_le.mpr h2).trans h3)
  let clockFun : List Bool → ℕ := fun x => clock.eval x.length
  have hclock_poly : ComputableInPolyTime clockFun encBits encUnary :=
    (ComputableInPolyTime.unary_eval clock).comp ComputableInPolyTime.length_bits
  let totalBits : List Bool → ℕ := fun x => clockFun x * width
  have htotalBits_poly : ComputableInPolyTime totalBits encBits encUnary :=
    ComputableInPolyTime.unary_mul' hclock_poly (ComputableInPolyTime.const width)
  let prec : List Bool → ℕ := fun x => (width + boundScale + 2) * clockFun x + 6
  have hprec_poly : ComputableInPolyTime prec encBits encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.const (width + boundScale + 2)) hclock_poly)
      (ComputableInPolyTime.const 6)
  let encXW := encPair encBits encBits
  let encXWT := encPair encXW encUnary
  let stepFactor : (List Bool × List Bool) × ℕ → ℤ := fun q =>
    let x := q.1.1
    let w := q.1.2
    let t := q.2
    let cfgOpt := (MultiTapeCTM.Checker.runBinary M.toCTM width (x, w.take (t * width))).2
    let idx := BitString.boundedBinaryValue (2 ^ width) ((w.drop (t * width)).take width)
    let m := prec x
    cfgOpt.elim 0 fun finite =>
      match finite.tapes.state with
      | none => if idx = 0 then (2 : ℤ) ^ m else 0
      | some st => wNum st finite.tapes.inputSymbol finite.tapes.workTapeSymbols idx m
  have hstepFactor_poly : ComputableInPolyTime stepFactor encXWT encIntBin := by
    have hq1 : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1)
        encXWT encXW := .fst _ _
    have ht : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.2)
        encXWT encUnary := .snd _ _
    have hx : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.1)
        encXWT encBits := (ComputableInPolyTime.fst encBits encBits).comp hq1
    have hw : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.2)
        encXWT encBits := (ComputableInPolyTime.snd encBits encBits).comp hq1
    have htw : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.2 * width)
        encXWT encUnary :=
      ComputableInPolyTime.unary_mul' ht (ComputableInPolyTime.const width)
    have htake : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ => q.1.2.take (q.2 * width)) encXWT encBits :=
      ComputableInPolyTime.bitsTakeWithInput hw htw
    have hrun : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ =>
          MultiTapeCTM.Checker.runBinary M.toCTM width (q.1.1, q.1.2.take (q.2 * width)))
        encXWT MultiTapeCTM.Checker.encRuntime :=
      (MultiTapeCTM.Checker.computableInPolyTime_runBinary M.toCTM width).comp (hx.prod htake)
    have hcfgOpt : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ =>
          (MultiTapeCTM.Checker.runBinary M.toCTM width (q.1.1, q.1.2.take (q.2 * width))).2)
        encXWT (encOption encFiniteConfig) :=
      (ComputableInPolyTime.snd encBits (encOption encFiniteConfig)).comp hrun
    have hblock : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ => (q.1.2.drop (q.2 * width)).take width)
        encXWT encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hw htw)
        (ComputableInPolyTime.const width)
    have hidx : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ =>
          BitString.boundedBinaryValue (2 ^ width) ((q.1.2.drop (q.2 * width)).take width))
        encXWT encUnary :=
      ComputableInPolyTime.bitsBoundedBinaryValueWithInput
        (ComputableInPolyTime.const (2 ^ width)) hblock
    have hm : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => prec q.1.1)
        encXWT encUnary := hprec_poly.comp hx
    refine ComputableInPolyTime.optionElimWithInput hcfgOpt (ComputableInPolyTime.const (0 : ℤ)) ?_
    let encP := encPair encXWT (encFiniteConfig (k := k) (State := State) (Oracle := Empty))
    have hfst : ComputableInPolyTime
        (fun p : ((List Bool × List Bool) × ℕ) × MultiTapeCTM.Checker.Storage k State => p.1)
        encP encXWT := .fst _ _
    have hsnd : ComputableInPolyTime
        (fun p : ((List Bool × List Bool) × ℕ) × MultiTapeCTM.Checker.Storage k State => p.2)
        encP encFiniteConfig := .snd _ _
    have htapes := ComputableInPolyTime.finiteConfig_tapes.comp hsnd
    have hstate := ComputableInPolyTime.finiteCfg_state.comp htapes
    have hidxP := hidx.comp hfst
    have hmP := hm.comp hfst
    refine ComputableInPolyTime.finite_cases
      (branch := fun stOpt
          (p : ((List Bool × List Bool) × ℕ) × MultiTapeCTM.Checker.Storage k State) =>
        match stOpt with
        | none =>
          if BitString.boundedBinaryValue (2 ^ width)
              ((p.1.1.2.drop (p.1.2 * width)).take width) = 0 then (2 : ℤ) ^ prec p.1.1.1 else 0
        | some st => wNum st p.2.tapes.inputSymbol p.2.tapes.workTapeSymbols
            (BitString.boundedBinaryValue (2 ^ width)
              ((p.1.1.2.drop (p.1.2 * width)).take width)) (prec p.1.1.1))
      hstate (fun stOpt => ?_)
    cases stOpt with
    | none =>
      have hcond : ComputableInPolyTime
          (fun p : ((List Bool × List Bool) × ℕ) × MultiTapeCTM.Checker.Storage k State =>
            BitString.boundedBinaryValue (2 ^ width)
              ((p.1.1.2.drop (p.1.2 * width)).take width) == 0)
          encP encBool :=
        ComputableInPolyTime.unary_beq hidxP (ComputableInPolyTime.const 0)
      have hpow2 : ComputableInPolyTime
          (fun p : ((List Bool × List Bool) × ℕ) × MultiTapeCTM.Checker.Storage k State =>
            (2 : ℤ) ^ prec p.1.1.1) encP encIntBin :=
        ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.const (2 : ℤ)) hmP
      refine (ComputableInPolyTime.ite' hcond hpow2
        (ComputableInPolyTime.const (0 : ℤ))).of_enc_eq fun p => ?_
      congr 1
      by_cases h0 : BitString.boundedBinaryValue (2 ^ width)
          ((p.1.1.2.drop (p.1.2 * width)).take width) = 0
      · simp [h0]
      · have hb : (BitString.boundedBinaryValue (2 ^ width)
            ((p.1.1.2.drop (p.1.2 * width)).take width) == 0) = false := beq_false_of_ne h0
        simp [h0, hb]
    | some st =>
      have hview : ComputableInPolyTime
          (fun p : ((List Bool × List Bool) × ℕ) × MultiTapeCTM.Checker.Storage k State =>
            (p.2.tapes.inputSymbol, p.2.tapes.workTapeSymbols)) encP
          (encPair (encFinEnum (Option Bool)) (encFinEnum (Fin k → Option Bool))) :=
        (ComputableInPolyTime.finiteCfg_inputSymbol.comp htapes).prod
          (ComputableInPolyTime.finiteCfg_workTapeSymbols.comp htapes)
      refine ComputableInPolyTime.finite_cases
        (branch := fun vw
            (p : ((List Bool × List Bool) × ℕ) × MultiTapeCTM.Checker.Storage k State) =>
          wNum st vw.1 vw.2 (BitString.boundedBinaryValue (2 ^ width)
            ((p.1.1.2.drop (p.1.2 * width)).take width)) (prec p.1.1.1))
        hview (fun vw => ?_)
      have hnat := computableInPolyTime_nat_cases_lt (M.tr st vw.1 vw.2).length _ hidxP
        (fun j p => wNum st vw.1 vw.2 j (prec p.1.1.1))
        (fun _ => (0 : ℤ))
        (fun j _ => (hwNum_poly st vw.1 vw.2 j).comp hmP)
        (ComputableInPolyTime.const (0 : ℤ))
      refine hnat.of_enc_eq fun p => ?_
      congr 1
      by_cases hlt : BitString.boundedBinaryValue (2 ^ width)
          ((p.1.1.2.drop (p.1.2 * width)).take width) < (M.tr st vw.1 vw.2).length
      · simp [hlt]
      · simp [hlt, wNum]
  let pathProd : List Bool × List Bool → ℤ := fun p =>
    ∏ t ∈ Finset.range (clockFun p.1), stepFactor (p, t)
  have hpathProd_GapP : pathProd ∈ GapP encXW :=
    GapP.prod_range_mem (mem_GapP_of_polyTime hstepFactor_poly)
      (hclock_poly.comp (ComputableInPolyTime.fst encBits encBits))
  have hcheck_poly :
      ComputableInPolyTime (MultiTapeCTM.Checker.checkBinary M.toCTM width true) encXW encBool :=
    MultiTapeCTM.Checker.computableInPolyTime_checkBinary M.toCTM width true
  let pathTerm : List Bool × List Bool → ℤ := fun p =>
    if MultiTapeCTM.Checker.checkBinary M.toCTM width true p then pathProd p else 0
  have hpathTerm_GapP : pathTerm ∈ GapP encXW :=
    GapP.ite_mem hcheck_poly hpathProd_GapP (GapP.natCast_mem 0)
  let gRaw : List Bool → ℤ := fun x =>
    ∑ w : BitString (totalBits x), pathTerm (x, List.ofFn w)
  have hgRaw_GapP : gRaw ∈ GapP encBits :=
    GapP.sum_bits_mem hpathTerm_GapP htotalBits_poly
  let R : List Bool → ℕ := fun x => clockFun x * prec x
  have hR_poly : ComputableInPolyTime R encBits encUnary :=
    ComputableInPolyTime.unary_mul' hclock_poly hprec_poly
  refine mem_awpp_of_gapP_approx hgRaw_GapP hR_poly fun x => ?_
  refine ⟨M.acceptWeight clock x, (hprop x).1, (hprop x).2, ?_,
    fun hx => (hdec.1 x hx).1, fun hx => (hdec.2 x hx).2⟩
  rw [AffTM.acceptWeight, ← sum_certWeight_eq_acceptWeightAt M hbound (clockFun x)]
  have hgRaw_div : ((gRaw x : ℝ) / (2 : ℝ) ^ (R x)) =
      ∑ w : BitString (totalBits x), (pathTerm (x, List.ofFn w) : ℝ) / (2 : ℝ) ^ (R x) := by
    simp only [gRaw, Int.cast_sum, Finset.sum_div]
  rw [hgRaw_div, ← Finset.sum_sub_distrib]
  have hper_w : ∀ w : BitString (totalBits x),
      |certWeight M (Cfg.init M.initial x)
          (MultiTapeCTM.binaryIndices (clockFun x) width (List.ofFn w)) -
        (pathTerm (x, List.ofFn w) : ℝ) / (2 : ℝ) ^ (R x)| ≤
        (1 / 64 : ℝ) / (2 : ℝ) ^ (totalBits x) := by
    intro w
    set indices := MultiTapeCTM.binaryIndices (clockFun x) width (List.ofFn w)
    have hwlen : (List.ofFn w).length = clockFun x * width := by simp [totalBits]
    have hchk := MultiTapeCTM.Checker.checkBinary_eq_certificateAccepts M.toCTM hwidth_pos true x
      hwlen
    by_cases hacc : MultiTapeCTM.Checker.checkBinary M.toCTM width true (x, List.ofFn w) = true
    · have hcertAcc : M.toCTM.certificateAccepts (fun out => (out == [true]) == true)
          (Cfg.init M.initial x) indices = true := hchk.symm.trans hacc
      unfold MultiTapeCTM.certificateAccepts at hcertAcc
      cases hdec_cert : M.toCTM.decodeCertificate (Cfg.init M.initial x) indices with
      | none =>
        rw [hdec_cert] at hcertAcc
        simp at hcertAcc
      | some res =>
        rcases res with ⟨choices, final⟩
        rw [hdec_cert] at hcertAcc
        simp only [Option.any_some, beq_true, beq_iff_eq] at hcertAcc
        obtain ⟨hpad, hhalt⟩ := (decodeCertificate_eq_some_iff_padRun M.toCTM
          (Cfg.init M.initial x) indices final).mp ⟨choices, hdec_cert⟩
        have hcert_prod := certWeight_eq_prod_of_padRun_accept M (Cfg.init M.initial x) indices
          hpad hhalt hcertAcc
        have hlen_ind : indices.length = clockFun x := MultiTapeCTM.length_binaryIndices _ _ _
        rw [hlen_ind] at hcert_prod
        simp only [pathTerm, hacc, ↓reduceIte, pathProd]
        have hpowR : (2 : ℝ) ^ (R x) =
            ∏ _t ∈ Finset.range (clockFun x), (2 : ℝ) ^ (prec x) := by
          rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
        rw [hpowR, Int.cast_prod, ← Finset.prod_div_distrib, hcert_prod]
        let a : ℕ → ℝ := fun t =>
          exactStepWeight M (padRun M.toCTM (Cfg.init M.initial x) (indices.take t))
            (indices.getD t 0)
        let b : ℕ → ℝ := fun t =>
          (stepFactor ((x, List.ofFn w), t) : ℝ) / (2 : ℝ) ^ (prec x)
        have hlistRows_add : ∀ (a₁ b₁ : ℕ) (u v : List Bool),
            u.length = a₁ * width →
            BitString.listRows (a₁ + b₁) width (u ++ v) =
              BitString.listRows a₁ width u ++ BitString.listRows b₁ width v := by
          intro a₁
          induction a₁ with
          | zero =>
            intro b₁ u v hu
            have hu0 : u = [] := List.length_eq_zero_iff.mp (by simpa using hu)
            subst hu0
            simp [BitString.listRows]
          | succ a₁ ih =>
            intro b₁ u v hu
            have ht_u : (u.take width).length = width := by
              rw [List.length_take, hu, Nat.succ_mul]
              exact Nat.min_eq_left (Nat.le_add_left width (a₁ * width))
            have hd_u : (u.drop width).length = a₁ * width := by
              rw [List.length_drop, hu, Nat.succ_mul, Nat.add_sub_cancel]
            have h1 := BitString.listRows_succ_append (a₁ + b₁) width ht_u (u.drop width ++ v)
            have h2 := BitString.listRows_succ_append a₁ width ht_u (u.drop width)
            rw [List.take_append_drop] at h2
            rw [← List.append_assoc, List.take_append_drop] at h1
            rw [Nat.succ_add, h1, h2, ih b₁ (u.drop width) v hd_u, List.cons_append]
        have hstep_facts : ∀ t < clockFun x,
            |a t| ≤ (2 : ℝ) ^ (boundScale + 1) ∧
            |b t| ≤ (2 : ℝ) ^ (boundScale + 1) ∧
            |a t - b t| ≤ (1 / 2 : ℝ) ^ (prec x) := by
          intro t ht
          have htake_drop : indices.take t ++ indices.drop t = indices := List.take_append_drop t _
          have hpad_split := padRun_append M.toCTM (Cfg.init M.initial x)
            (indices.take t) (indices.drop t)
          rw [htake_drop, hpad] at hpad_split
          obtain ⟨cfg_t, hpad_t, hpad_rem⟩ := Option.bind_eq_some_iff.mp hpad_split.symm
          have htake_w_len : ((List.ofFn w).take (t * width)).length = t * width := by
            rw [List.length_take, hwlen]
            exact Nat.min_eq_left (Nat.mul_le_mul_right width (le_of_lt ht))
          have hrows_app : BitString.listRows (clockFun x) width (List.ofFn w) =
              BitString.listRows t width ((List.ofFn w).take (t * width)) ++
              BitString.listRows (clockFun x - t) width ((List.ofFn w).drop (t * width)) := by
            have hsum_t : clockFun x = t + (clockFun x - t) :=
              (Nat.add_sub_cancel' (le_of_lt ht)).symm
            conv_lhs => rw [hsum_t]
            have happ := hlistRows_add t (clockFun x - t)
              ((List.ofFn w).take (t * width)) ((List.ofFn w).drop (t * width)) htake_w_len
            rwa [List.take_append_drop] at happ
          have htake_ind : MultiTapeCTM.binaryIndices t width ((List.ofFn w).take (t * width)) =
              indices.take t := by
            simp only [indices, MultiTapeCTM.binaryIndices, hrows_app, List.map_append,
              List.take_append_of_le_length (by simp : (List.map _ _).length ≤ t)]
            simp
          have hblock_len : (((List.ofFn w).drop (t * width)).take width).length = width := by
            rw [List.length_take, List.length_drop, hwlen]
            have : width ≤ clockFun x * width - t * width := by
              rw [← Nat.sub_mul]
              exact Nat.le_mul_of_pos_left width (Nat.sub_pos_of_lt ht)
            exact Nat.min_eq_left this
          have hidx_eq : BitString.boundedBinaryValue (2 ^ width)
              (((List.ofFn w).drop (t * width)).take width) = indices.getD t 0 := by
            have hbv_eq : BitString.boundedBinaryValue (2 ^ width)
                (((List.ofFn w).drop (t * width)).take width) =
                BitString.binaryValue (((List.ofFn w).drop (t * width)).take width) := by
              rw [BitString.boundedBinaryValue_eq, Nat.min_eq_right]
              exact (BitString.binaryValue_lt_two_pow _).le.trans_eq (by rw [hblock_len])
            rw [hbv_eq]
            have hgetD : indices.getD t 0 = indices[t]'(by rw [hlen_ind]; exact ht) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen_ind]; exact ht)]
              rfl
            rw [hgetD]
            have hsub_pos : ∃ d, clockFun x - t = d + 1 := ⟨clockFun x - t - 1, by omega⟩
            rcases hsub_pos with ⟨d, hd⟩
            have hrows_head := BitString.listRows_succ_append d width hblock_len
              (((List.ofFn w).drop (t * width)).drop width)
            rw [List.take_append_drop] at hrows_head
            simp only [indices, MultiTapeCTM.binaryIndices, hrows_app, hd, hrows_head,
              List.map_append, List.map_cons]
            rw [List.getElem_append_right (by simp)]
            simp
          obtain ⟨fin_t, hrun_t, h_in, hrep_t⟩ :=
            (runBinary_represents_padRun M.toCTM hwidth_pos t htake_w_len).1 cfg_t
              (by rwa [htake_ind])
          have hrep_st : fin_t.tapes.state = cfg_t.state := by
            have := hrep_t.state
            cases h_in; exact this
          have hrep_in : fin_t.tapes.inputSymbol = cfg_t.inputSymbol := by
            have := hrep_t.inputSymbol
            cases h_in; exact this
          have hrep_wk : fin_t.tapes.workTapeSymbols = cfg_t.workTapeSymbols := by
            have := hrep_t.workTapeSymbols
            cases h_in; exact this
          have hstep_b : b t =
              (match fin_t.tapes.state with
               | none => if indices.getD t 0 = 0 then (2 : ℤ) ^ prec x else 0
               | some st => wNum st fin_t.tapes.inputSymbol fin_t.tapes.workTapeSymbols
                   (indices.getD t 0) (prec x) : ℤ) / (2 : ℝ) ^ (prec x) := by
            simp only [b, stepFactor, hrun_t, hidx_eq, Option.elim_some]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (prec x) := by positivity
          have h1le_C : (1 : ℝ) ≤ (2 : ℝ) ^ (boundScale + 1) :=
            one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          cases hs : cfg_t.state with
          | none =>
            have hfs : fin_t.tapes.state = none := hrep_st.trans hs
            have hdrop_cons : ∃ rest, indices.drop t = indices.getD t 0 :: rest := by
              have hlt' : t < indices.length := by rw [hlen_ind]; exact ht
              refine ⟨indices.drop (t + 1), ?_⟩
              rw [List.drop_eq_getElem_cons hlt', List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hlt']
              rfl
            rcases hdrop_cons with ⟨rest, hdrop_eq⟩
            rw [hdrop_eq] at hpad_rem
            simp only [padRun, hs] at hpad_rem
            have hidx0 : indices.getD t 0 = 0 := by
              by_contra hne
              simp only [hne, ↓reduceIte] at hpad_rem
              cases hpad_rem
            have ha1 : a t = 1 := by
              simp only [a, hpad_t, exactStepWeight, hs, hidx0, ↓reduceIte]
            have hb1 : b t = 1 := by
              rw [hstep_b, hfs]
              simp only [hidx0, ↓reduceIte, Int.cast_pow, Int.cast_ofNat]
              exact div_self (ne_of_gt h2pos)
            rw [ha1, hb1]
            refine ⟨by simpa using h1le_C, by simpa using h1le_C, ?_⟩
            simp only [sub_self, abs_zero]
            positivity
          | some q =>
            have hfs : fin_t.tapes.state = some q := hrep_st.trans hs
            have hdrop_cons : ∃ rest, indices.drop t = indices.getD t 0 :: rest := by
              have hlt' : t < indices.length := by rw [hlen_ind]; exact ht
              refine ⟨indices.drop (t + 1), ?_⟩
              rw [List.drop_eq_getElem_cons hlt', List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hlt']
              rfl
            rcases hdrop_cons with ⟨rest, hdrop_eq⟩
            rw [hdrop_eq] at hpad_rem
            simp only [padRun, hs, MultiTapeCTM.step?, M.toCTM_actions_some cfg_t hs,
              List.getElem?_map] at hpad_rem
            have hlt_tr :
                indices.getD t 0 < (M.tr q cfg_t.inputSymbol cfg_t.workTapeSymbols).length := by
              by_contra hge
              rw [List.getElem?_eq_none (not_lt.mp hge)] at hpad_rem
              simp at hpad_rem
            have ha_eq : a t =
                (M.tr q cfg_t.inputSymbol cfg_t.workTapeSymbols)[indices.getD t 0].2 := by
              simp only [a, hpad_t, exactStepWeight, hs, List.getElem?_eq_getElem hlt_tr]
            have hb_eq : b t =
                (wNum q cfg_t.inputSymbol cfg_t.workTapeSymbols (indices.getD t 0) (prec x) : ℝ) /
                  (2 : ℝ) ^ (prec x) := by
              rw [hstep_b, hfs, hrep_in, hrep_wk]
            rw [ha_eq, hb_eq]
            have ha_le := hweight_le q cfg_t.inputSymbol cfg_t.workTapeSymbols (indices.getD t 0)
              hlt_tr
            have herr := hwNum_err q cfg_t.inputSymbol cfg_t.workTapeSymbols (indices.getD t 0)
              hlt_tr (prec x)
            have h2bs : (2 : ℝ) ^ (boundScale + 1) = (2 : ℝ) ^ boundScale * 2 :=
              pow_succ (2 : ℝ) boundScale
            have hpow_le : (2 : ℝ) ^ boundScale ≤ (2 : ℝ) ^ (boundScale + 1) := by
              linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) boundScale]
            have hhalf_le : (1 / 2 : ℝ) ^ (prec x) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            have h1leB : (1 : ℝ) ≤ (2 : ℝ) ^ boundScale :=
              one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
            have hb_le : |(wNum q cfg_t.inputSymbol cfg_t.workTapeSymbols (indices.getD t 0)
                (prec x) : ℝ) / (2 : ℝ) ^ (prec x)| ≤ (2 : ℝ) ^ (boundScale + 1) := by
              have htri := abs_sub_le
                ((wNum q cfg_t.inputSymbol cfg_t.workTapeSymbols (indices.getD t 0)
                  (prec x) : ℝ) / (2 : ℝ) ^ (prec x))
                ((M.tr q cfg_t.inputSymbol cfg_t.workTapeSymbols)[indices.getD t 0].2) 0
              rw [sub_zero, sub_zero, abs_sub_comm] at htri
              linarith
            exact ⟨ha_le.trans hpow_le, hb_le, herr⟩
        have htele := abs_prod_sub_prod_le (L := clockFun x) (a := a) (b := b)
          (C := (2 : ℝ) ^ (boundScale + 1)) (δ := (1 / 2 : ℝ) ^ (prec x))
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          (fun t ht => (hstep_facts t ht).1)
          (fun t ht => (hstep_facts t ht).2.1)
          (fun t ht => (hstep_facts t ht).2.2)
        refine htele.trans ?_
        have hlen_le : (clockFun x : ℝ) ≤ (2 : ℝ) ^ (clockFun x) := by
          exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := clockFun x))
        have hpow_comb : (2 : ℝ) ^ (clockFun x) * ((2 : ℝ) ^ (boundScale + 1)) ^ (clockFun x) *
            (2 : ℝ) ^ (totalBits x) =
            (2 : ℝ) ^ ((width + boundScale + 2) * clockFun x) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          congr 1
          dsimp only [totalBits]
          ring
        have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (prec x) := by positivity
        have h2tb_pos : (0 : ℝ) < (2 : ℝ) ^ (totalBits x) := by positivity
        rw [one_div_pow, mul_one_div, div_le_div_iff₀ h2p_pos h2tb_pos]
        have hprec_pow : (2 : ℝ) ^ (prec x) =
            (2 : ℝ) ^ ((width + boundScale + 2) * clockFun x) * 64 := by
          dsimp only [prec]
          rw [pow_add]
          norm_num
        rw [hprec_pow]
        have hmul_le : (clockFun x : ℝ) * ((2 : ℝ) ^ (boundScale + 1)) ^ (clockFun x) *
            (2 : ℝ) ^ (totalBits x) ≤
            (2 : ℝ) ^ ((width + boundScale + 2) * clockFun x) := by
          rw [← hpow_comb]
          gcongr
        linarith
    · have hacc_false : MultiTapeCTM.Checker.checkBinary M.toCTM width true (x, List.ofFn w) =
          false := Bool.eq_false_iff.mpr hacc
      have hzero_cert : certWeight M (Cfg.init M.initial x) indices = 0 := by
        apply certWeight_eq_zero_of_not_accept
        intro final hpad hhalt heq
        obtain ⟨choices, hdec_cert⟩ := (decodeCertificate_eq_some_iff_padRun M.toCTM
          (Cfg.init M.initial x) indices final).mpr ⟨hpad, hhalt⟩
        have hcertTrue : M.toCTM.certificateAccepts (fun out => (out == [true]) == true)
            (Cfg.init M.initial x) indices = true := by
          unfold MultiTapeCTM.certificateAccepts
          rw [hdec_cert]
          simp [heq]
        have hchk' : MultiTapeCTM.Checker.checkBinary M.toCTM width true (x, List.ofFn w) =
            M.toCTM.certificateAccepts (fun out => (out == [true]) == true)
              (Cfg.init M.initial x) indices := by
          simpa only [indices, AffTM.toCTM] using hchk
        rw [← hchk'] at hcertTrue
        simp [hacc_false] at hcertTrue
      simp only [hzero_cert, pathTerm, hacc_false, Bool.false_eq_true, ↓reduceIte, Int.cast_zero,
        zero_div, sub_zero, abs_zero]
      positivity
  calc |∑ w : BitString (totalBits x),
          (certWeight M (Cfg.init M.initial x)
              (MultiTapeCTM.binaryIndices (clockFun x) width (List.ofFn w)) -
            (pathTerm (x, List.ofFn w) : ℝ) / (2 : ℝ) ^ (R x))|
      ≤ ∑ w : BitString (totalBits x),
          |certWeight M (Cfg.init M.initial x)
              (MultiTapeCTM.binaryIndices (clockFun x) width (List.ofFn w)) -
            (pathTerm (x, List.ofFn w) : ℝ) / (2 : ℝ) ^ (R x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : BitString (totalBits x), (1 / 64 : ℝ) / (2 : ℝ) ^ (totalBits x) :=
        Finset.sum_le_sum fun w _ => hper_w w
    _ = 1 / 64 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Finset.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hpos : (2 : ℝ) ^ (totalBits x) ≠ 0 := by positivity
        field_simp [hpos]

end Papers.arxiv_2108_11454

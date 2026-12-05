module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Vujanic, Andrew Hill,
   "Computationally Efficient Dynamic Traffic Optimization Of Railway Systems",
   arXiv:2105.03924, https://arxiv.org/abs/2105.03924. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03924.SafeHorizonExtension
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Safe Horizon Computation Algorithm

Formalization of the safe horizon computation algorithm (Algorithm 2) from Vujanic–Hill,
*Computationally Efficient Dynamic Traffic Optimization Of Railway Systems* (`arXiv:2105.03924`),
covering cold-start initialization, greedy endpoint adjustment, and the exact deadlock-freedom
characterization of the computed safe horizon.

## Main declarations

- `Papers.arxiv_2105_03924.coldStartHorizon`: initial per-train horizon
  `min 1 (remLen paths x i)`.
- `Papers.arxiv_2105_03924.adjustToSafeHorizon`: greedy adjustment pass producing a safe horizon
  above a valid lower bound `f₀`.
- `Papers.arxiv_2105_03924.computeSafeHorizon`: iterative safe-horizon computation algorithm from
  any valid lower bound `f₀`.
- `Papers.arxiv_2105_03924.alg2Horizon`: safe horizon computed from `coldStartHorizon`.
- `Papers.arxiv_2105_03924.computeSafeHorizon_feasible_iff`,
  `Papers.arxiv_2105_03924.alg2Horizon_feasible_iff`: deadlock-freedom characterization via
  feasibility under the computed safe horizon.

## Source correspondence

- `main.tex`, Section 4.1 (``):
  Algorithm 2 (``).
-/

@[expose] public section

namespace Papers.arxiv_2105_03924

/-- Cold-start horizon initialization `min 1 (remLen paths x i)`. -/
def coldStartHorizon {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) : I → ℕ :=
  fun i ↦ min 1 (remLen paths x i)

/-- `coldStartHorizon` is a valid horizon whenever `x` is a valid state. -/
lemma isHorizonFor_coldStart {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x) :
    IsHorizonFor paths x (coldStartHorizon paths x) := fun i ↦
  ⟨min_le_right _ _, fun hi ↦ by
    have hlt := (hx.onEdge_spec i hi).1
    rw [coldStartHorizon, remLen_def]
    omega⟩

/-- Inner loop for one train `i`: advances `k` until `k ≥ remLen paths x i` or the endpoint
node `paths.nodeAt i (x.posIdx i + k)` is terminal or has `1 < η n`. -/
def advanceTrainHorizon {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (η : N → ℕ) (i : I) (k : ℕ) : ℕ :=
  if k < remLen paths x i then
    if net.isTerminal (paths.nodeAt i (x.posIdx i + k)) = true ∨
        1 < η (paths.nodeAt i (x.posIdx i + k)) then k
    else advanceTrainHorizon paths x η i (k + 1)
  else k
termination_by remLen paths x i - k
decreasing_by
  simp only [remLen_def] at *
  omega

lemma advanceTrainHorizon_ge {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (η : N → ℕ) (i : I) (k : ℕ) :
    k ≤ advanceTrainHorizon paths x η i k := by
  rw [advanceTrainHorizon]
  split_ifs
  · exact le_rfl
  · exact Nat.le_trans (Nat.le_succ k) (advanceTrainHorizon_ge paths x η i (k + 1))
  · exact le_rfl
termination_by remLen paths x i - k
decreasing_by
  simp only [remLen_def] at *
  omega

lemma advanceTrainHorizon_le_remLen {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (η : N → ℕ) (i : I) (k : ℕ)
    (hk : k ≤ remLen paths x i) :
    advanceTrainHorizon paths x η i k ≤ remLen paths x i := by
  rw [advanceTrainHorizon]
  split_ifs with hrem
  · exact hk
  · exact advanceTrainHorizon_le_remLen paths x η i (k + 1)
      (by rw [remLen_def] at hrem ⊢; exact hrem)
  · exact hk
termination_by remLen paths x i - k
decreasing_by
  simp only [remLen_def] at *
  omega

lemma advanceTrainHorizon_spec {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x)
    (η : N → ℕ) (i : I) (k : ℕ) (hk : k ≤ remLen paths x i) :
    let k' := advanceTrainHorizon paths x η i k
    let n := paths.nodeAt i (x.posIdx i + k')
    net.isTerminal n = true ∨ 1 < η n := by
  rw [advanceTrainHorizon]
  split_ifs with hrem hok
  · exact hok
  · exact advanceTrainHorizon_spec paths hx η i (k + 1)
      (by rw [remLen_def] at hrem ⊢; exact hrem)
  · have hpos : x.posIdx i + k = paths.len i := by
      have := hx.posIdx_le i; rw [remLen_def] at hk hrem; omega
    left
    have hterm := paths.isTerminal_destNode i
    rw [TrainPaths.destNode_def] at hterm
    simpa [hpos] using hterm
termination_by remLen paths x i - k
decreasing_by
  simp only [remLen_def] at *
  omega

/-- Fold over a list of trains maintaining the horizon map `f` and remaining slot counts `η`. -/
def adjustHorizonList {I N E : Type*} [DecidableEq I] [DecidableEq N]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) (x : SystemState I) :
    List I → (I → ℕ) × (N → ℕ) → (I → ℕ) × (N → ℕ)
  | [], st => st
  | i :: rest, (f, η) =>
    let k' := advanceTrainHorizon paths x η i (f i)
    let n' := paths.nodeAt i (x.posIdx i + k')
    let f' := Function.update f i k'
    let η' := fun n ↦ if n = n' then η n - 1 else η n
    adjustHorizonList paths x rest (f', η')

private lemma adjustHorizonList_ge {I N E : Type*} [DecidableEq I] [DecidableEq N]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) (x : SystemState I)
    (l : List I) (f : I → ℕ) (η : N → ℕ) (j : I) :
    f j ≤ (adjustHorizonList paths x l (f, η)).1 j := by
  induction l generalizing f η with
  | nil => exact le_rfl
  | cons i rest ih =>
    dsimp only [adjustHorizonList]
    set k' := advanceTrainHorizon paths x η i (f i)
    set f' := Function.update f i k'
    have hle : f j ≤ f' j := by
      by_cases hj : j = i
      · subst hj; simpa [f'] using advanceTrainHorizon_ge paths x η j (f j)
      · simp [f', hj]
    exact hle.trans (ih f' _)

private lemma adjustHorizonList_le_remLen {I N E : Type*} [DecidableEq I] [DecidableEq N]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) (x : SystemState I)
    (l : List I) (f : I → ℕ) (η : N → ℕ) (hf : ∀ j, f j ≤ remLen paths x j) (j : I) :
    (adjustHorizonList paths x l (f, η)).1 j ≤ remLen paths x j := by
  induction l generalizing f η with
  | nil => exact hf j
  | cons i rest ih =>
    dsimp only [adjustHorizonList]
    set k' := advanceTrainHorizon paths x η i (f i)
    set f' := Function.update f i k'
    refine ih f' _ (fun m ↦ ?_)
    by_cases hm : m = i
    · subst hm; simpa [f'] using advanceTrainHorizon_le_remLen paths x η m (f m) (hf m)
    · simp only [f', Function.update_of_ne hm]
      exact hf m

private lemma adjustHorizonList_invariant {I N E : Type*} [DecidableEq I] [DecidableEq N]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) {x : SystemState I}
    (hx : IsValidState paths x) (l : List I) (hl : l.Nodup) (done : Finset I)
    (hdisj : ∀ i ∈ l, i ∉ done) (f : I → ℕ) (η : N → ℕ) (hf : ∀ j, f j ≤ remLen paths x j)
    (hη : ∀ n, net.isTerminal n = false →
      1 ≤ η n ∧ η n + (done.filter (fun j ↦ paths.nodeAt j (x.posIdx j + f j) = n)).card =
        net.slotCount n) :
    ∀ n, net.isTerminal n = false →
      1 ≤ (adjustHorizonList paths x l (f, η)).2 n ∧
        (adjustHorizonList paths x l (f, η)).2 n +
          ((done ∪ l.toFinset).filter
            (fun j ↦ paths.nodeAt j (x.posIdx j + (adjustHorizonList paths x l (f, η)).1 j) =
              n)).card = net.slotCount n := by
  induction l generalizing done f η with
  | nil =>
    intro n hn
    simp only [adjustHorizonList, List.toFinset_nil, Finset.union_empty]
    exact hη n hn
  | cons i rest ih =>
    rcases List.nodup_cons.mp hl with ⟨hi_rest, hl_rest⟩
    have hi_done : i ∉ done := hdisj i List.mem_cons_self
    dsimp only [adjustHorizonList]
    set k' := advanceTrainHorizon paths x η i (f i)
    set n' := paths.nodeAt i (x.posIdx i + k')
    set f' := Function.update f i k'
    set η' := fun n ↦ if n = n' then η n - 1 else η n
    have hdone_eq : done ∪ (i :: rest).toFinset = insert i done ∪ rest.toFinset := by
      ext m; simp [Finset.mem_union, Finset.mem_insert]
    rw [hdone_eq]
    refine ih hl_rest (insert i done) (fun m hm hmem ↦ ?_) f' η' (fun m ↦ ?_) (fun n hn ↦ ?_)
    · rcases Finset.mem_insert.mp hmem with rfl | hmd
      · exact hi_rest hm
      · exact hdisj m (List.mem_cons_of_mem i hm) hmd
    · by_cases hm : m = i
      · subst hm; simpa [f'] using advanceTrainHorizon_le_remLen paths x η m (f m) (hf m)
      · simp only [f', Function.update_of_ne hm]
        exact hf m
    · obtain ⟨hη1, hηsum⟩ := hη n hn
      have hfilt_done : (done.filter (fun j ↦ paths.nodeAt j (x.posIdx j + f' j) = n)) =
          done.filter (fun j ↦ paths.nodeAt j (x.posIdx j + f j) = n) := by
        refine Finset.filter_congr fun j hj ↦ ?_
        have hji : j ≠ i := fun heq ↦ hi_done (heq ▸ hj)
        simp [f', hji]
      by_cases hnn' : n = n'
      · have hspec := advanceTrainHorizon_spec paths hx η i (f i) (hf i)
        have h1lt : 1 < η n := by
          rcases hspec with ht | hlt
          · exfalso
            have hn' : net.isTerminal n' = false := by rw [← hnn']; exact hn
            rw [ht] at hn'
            cases hn'
          · exact hnn' ▸ hlt
        have hi_filt : (insert i done).filter (fun j ↦ paths.nodeAt j (x.posIdx j + f' j) = n) =
            insert i (done.filter (fun j ↦ paths.nodeAt j (x.posIdx j + f j) = n)) := by
          rw [Finset.filter_insert, hfilt_done]
          have hfi' : paths.nodeAt i (x.posIdx i + f' i) = n := by simp [f', n', hnn']
          simp [hfi']
        have hi_nmem : i ∉ done.filter (fun j ↦ paths.nodeAt j (x.posIdx j + f j) = n) :=
          fun h ↦ hi_done (Finset.mem_filter.mp h).1
        have hη'n : η' n = η n - 1 := by simp [η', hnn']
        rw [hi_filt, Finset.card_insert_of_notMem hi_nmem, hη'n]
        omega
      · have hi_filt : (insert i done).filter (fun j ↦ paths.nodeAt j (x.posIdx j + f' j) = n) =
            done.filter (fun j ↦ paths.nodeAt j (x.posIdx j + f j) = n) := by
          rw [Finset.filter_insert, hfilt_done]
          have hfi' : paths.nodeAt i (x.posIdx i + f' i) ≠ n := by
            simpa [f', n'] using Ne.symm hnn'
          simp [hfi']
        have hη'n : η' n = η n := by simp [η', hnn']
        rw [hi_filt, hη'n]
        exact ⟨hη1, hηsum⟩

/-- Adjustment pass advancing `f₀` until every train's endpoint is terminal or retains
an unoccupied slot at every non-terminal node. -/
def adjustToSafeHorizon {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) (x : SystemState I)
    (f₀ : I → ℕ) : I → ℕ :=
  (adjustHorizonList paths x ((Finset.univ : Finset I).sort (· ≤ ·)) (f₀, net.slotCount)).1

lemma adjustToSafeHorizon_ge {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) (x : SystemState I)
    (f₀ : I → ℕ) (i : I) :
    f₀ i ≤ adjustToSafeHorizon paths x f₀ i :=
  adjustHorizonList_ge paths x ((Finset.univ : Finset I).sort (· ≤ ·)) f₀ net.slotCount i

lemma adjustToSafeHorizon_le_remLen {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) (x : SystemState I)
    (f₀ : I → ℕ) (hf₀ : ∀ i, f₀ i ≤ remLen paths x i) (i : I) :
    adjustToSafeHorizon paths x f₀ i ≤ remLen paths x i :=
  adjustHorizonList_le_remLen paths x ((Finset.univ : Finset I).sort (· ≤ ·)) f₀
    net.slotCount hf₀ i

/-- `adjustToSafeHorizon paths x f₀` produces a safe horizon whenever `f₀` is valid for `x`. -/
lemma isSafeHorizon_adjustToSafeHorizon {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x : SystemState I} (hx : IsValidState paths x)
    {f₀ : I → ℕ} (hf₀ : IsHorizonFor paths x f₀) :
    IsSafeHorizon paths x (adjustToSafeHorizon paths x f₀) where
  horizon_valid i :=
    ⟨adjustToSafeHorizon_le_remLen paths x f₀ (fun j ↦ (hf₀ j).1) i,
      fun hi ↦ Nat.le_trans ((hf₀ i).2 hi) (adjustToSafeHorizon_ge paths x f₀ i)⟩
  terminal_cap n hn := by
    have hinv := adjustHorizonList_invariant paths hx
      ((Finset.univ : Finset I).sort (· ≤ ·)) (Finset.sort_nodup _ _) ∅
      (fun _ _ ↦ Finset.notMem_empty _) f₀ net.slotCount (fun j ↦ (hf₀ j).1)
      (fun m hm ↦ ⟨net.slotCount_pos m hm, by simp⟩) n hn
    have huniv : (∅ : Finset I) ∪ ((Finset.univ : Finset I).sort (· ≤ ·)).toFinset =
        Finset.univ := by
      ext i; simp
    rw [huniv] at hinv
    change (Finset.univ.filter
        (fun i ↦ paths.nodeAt i (x.posIdx i + (adjustHorizonList paths x
          ((Finset.univ : Finset I).sort (· ≤ ·)) (f₀, net.slotCount)).1 i) = n)).card <
        net.slotCount n
    omega

private lemma computeSafeHorizon_measure_lt {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    (x : SystemState I) (f₀ : I → ℕ)
    (hex : ∃ i, adjustToSafeHorizon paths x f₀ i < remLen paths x i) :
    ∑ i : I, (remLen paths x i - Function.update (adjustToSafeHorizon paths x f₀)
      (Classical.choose hex)
      (adjustToSafeHorizon paths x f₀ (Classical.choose hex) + 1) i) <
      ∑ i : I, (remLen paths x i - f₀ i) := by
  have hge := adjustToSafeHorizon_ge paths x f₀
  have hi₀ := Classical.choose_spec hex
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨Classical.choose hex, Finset.mem_univ _, ?_⟩
  · by_cases hj : j = Classical.choose hex
    · subst hj; simp only [Function.update_self]; have := hge (Classical.choose hex); omega
    · simp only [Function.update_of_ne hj]; have := hge j; omega
  · simp only [Function.update_self]; have := hge (Classical.choose hex); omega

/-- Safe-horizon computation algorithm: repeatedly adjusts the lower bound `f₀` to a safe horizon
`f` and tests feasibility of `\mathcal{P}(x, f)`; if infeasible and some train has `f i < remLen`,
increments one such train's horizon by `1` and repeats. -/
noncomputable def computeSafeHorizon {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) (x : SystemState I)
    (f₀ : I → ℕ) : I → ℕ := by
  classical
  exact if hle : ∀ i, f₀ i ≤ remLen paths x i then
    if IsFeasible paths x (adjustToSafeHorizon paths x f₀) then adjustToSafeHorizon paths x f₀
    else if hex : ∃ i, adjustToSafeHorizon paths x f₀ i < remLen paths x i then
      computeSafeHorizon paths x
        (Function.update (adjustToSafeHorizon paths x f₀) (Classical.choose hex)
          (adjustToSafeHorizon paths x f₀ (Classical.choose hex) + 1))
    else adjustToSafeHorizon paths x f₀
  else f₀
termination_by ∑ i : I, (remLen paths x i - f₀ i)
decreasing_by
  exact computeSafeHorizon_measure_lt paths x f₀ hex

/-- If `adjustToSafeHorizon paths x f₀` already admits a feasible schedule, `computeSafeHorizon`
returns `adjustToSafeHorizon paths x f₀` after a single adjustment pass. -/
lemma computeSafeHorizon_eq_of_feasible {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    (x : SystemState I) (f₀ : I → ℕ) (hle : ∀ i, f₀ i ≤ remLen paths x i)
    (hfeas : IsFeasible paths x (adjustToSafeHorizon paths x f₀)) :
    computeSafeHorizon paths x f₀ = adjustToSafeHorizon paths x f₀ := by
  classical
  rw [computeSafeHorizon, dite_eq_left_of_eq_true (eq_true hle),
    ite_eq_left_iff.mpr (fun h ↦ absurd hfeas h)]

private lemma computeSafeHorizon_eq_step {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    (x : SystemState I) (f₀ : I → ℕ) (hle : ∀ i, f₀ i ≤ remLen paths x i)
    (hnfeas : ¬ IsFeasible paths x (adjustToSafeHorizon paths x f₀))
    (hex : ∃ i, adjustToSafeHorizon paths x f₀ i < remLen paths x i) :
    computeSafeHorizon paths x f₀ =
      computeSafeHorizon paths x
        (Function.update (adjustToSafeHorizon paths x f₀) (Classical.choose hex)
          (adjustToSafeHorizon paths x f₀ (Classical.choose hex) + 1)) := by
  classical
  rw [computeSafeHorizon, dite_eq_left_of_eq_true (eq_true hle),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnfeas), dite_eq_left_of_eq_true (eq_true hex)]

private lemma computeSafeHorizon_eq_of_max {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    (x : SystemState I) (f₀ : I → ℕ) (hle : ∀ i, f₀ i ≤ remLen paths x i)
    (hnfeas : ¬ IsFeasible paths x (adjustToSafeHorizon paths x f₀))
    (hnex : ¬ ∃ i, adjustToSafeHorizon paths x f₀ i < remLen paths x i) :
    computeSafeHorizon paths x f₀ = adjustToSafeHorizon paths x f₀ := by
  classical
  rw [computeSafeHorizon, dite_eq_left_of_eq_true (eq_true hle),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnfeas), dite_eq_right_of_eq_false (eq_false hnex)]

lemma computeSafeHorizon_ge {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) (x : SystemState I)
    (f₀ : I → ℕ) (i : I) :
    f₀ i ≤ computeSafeHorizon paths x f₀ i := by
  classical
  by_cases hle : ∀ j, f₀ j ≤ remLen paths x j
  · by_cases hfeas : IsFeasible paths x (adjustToSafeHorizon paths x f₀)
    · rw [computeSafeHorizon_eq_of_feasible paths x f₀ hle hfeas]
      exact adjustToSafeHorizon_ge paths x f₀ i
    · by_cases hex : ∃ j, adjustToSafeHorizon paths x f₀ j < remLen paths x j
      · rw [computeSafeHorizon_eq_step paths x f₀ hle hfeas hex]
        have hstep : f₀ i ≤ Function.update (adjustToSafeHorizon paths x f₀)
            (Classical.choose hex)
            (adjustToSafeHorizon paths x f₀ (Classical.choose hex) + 1) i := by
          have hge := adjustToSafeHorizon_ge paths x f₀ i
          by_cases hi : i = Classical.choose hex
          · subst hi; simp only [Function.update_self]; omega
          · simp only [Function.update_of_ne hi]; exact hge
        exact hstep.trans (computeSafeHorizon_ge paths x
          (Function.update (adjustToSafeHorizon paths x f₀) (Classical.choose hex)
            (adjustToSafeHorizon paths x f₀ (Classical.choose hex) + 1)) i)
      · rw [computeSafeHorizon_eq_of_max paths x f₀ hle hfeas hex]
        exact adjustToSafeHorizon_ge paths x f₀ i
  · rw [computeSafeHorizon, dite_eq_right_of_eq_false (eq_false hle)]
termination_by ∑ i : I, (remLen paths x i - f₀ i)
decreasing_by
  exact computeSafeHorizon_measure_lt paths x f₀ hex

/-- `computeSafeHorizon paths x f₀` is a safe horizon whenever `f₀` is valid for `x`. -/
lemma isSafeHorizon_computeSafeHorizon {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x : SystemState I} (hx : IsValidState paths x)
    {f₀ : I → ℕ} (hf₀ : IsHorizonFor paths x f₀) :
    IsSafeHorizon paths x (computeSafeHorizon paths x f₀) := by
  classical
  have hle : ∀ i, f₀ i ≤ remLen paths x i := fun i ↦ (hf₀ i).1
  by_cases hfeas : IsFeasible paths x (adjustToSafeHorizon paths x f₀)
  · rw [computeSafeHorizon_eq_of_feasible paths x f₀ hle hfeas]
    exact isSafeHorizon_adjustToSafeHorizon paths hx hf₀
  · by_cases hex : ∃ i, adjustToSafeHorizon paths x f₀ i < remLen paths x i
    · rw [computeSafeHorizon_eq_step paths x f₀ hle hfeas hex]
      have hf_safe := isSafeHorizon_adjustToSafeHorizon paths hx hf₀
      have hf₁_valid : IsHorizonFor paths x
          (Function.update (adjustToSafeHorizon paths x f₀) (Classical.choose hex)
            (adjustToSafeHorizon paths x f₀ (Classical.choose hex) + 1)) := fun j ↦ by
        by_cases hj : j = Classical.choose hex
        · subst hj
          have hlt := Classical.choose_spec hex
          have h2 := (hf_safe.horizon_valid (Classical.choose hex)).2
          simp only [Function.update_self]
          exact ⟨by omega, fun h ↦ by have := h2 h; omega⟩
        · simp only [Function.update_of_ne hj]
          exact hf_safe.horizon_valid j
      exact isSafeHorizon_computeSafeHorizon paths hx hf₁_valid
    · rw [computeSafeHorizon_eq_of_max paths x f₀ hle hfeas hex]
      exact isSafeHorizon_adjustToSafeHorizon paths hx hf₀
termination_by ∑ i : I, (remLen paths x i - f₀ i)
decreasing_by
  exact computeSafeHorizon_measure_lt paths x f₀ hex

private lemma computeSafeHorizon_spec {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    (x : SystemState I) (f₀ : I → ℕ) (hle : ∀ i, f₀ i ≤ remLen paths x i) :
    IsFeasible paths x (computeSafeHorizon paths x f₀) ∨
      computeSafeHorizon paths x f₀ = remLen paths x := by
  classical
  by_cases hfeas : IsFeasible paths x (adjustToSafeHorizon paths x f₀)
  · rw [computeSafeHorizon_eq_of_feasible paths x f₀ hle hfeas]
    exact Or.inl hfeas
  · by_cases hex : ∃ i, adjustToSafeHorizon paths x f₀ i < remLen paths x i
    · rw [computeSafeHorizon_eq_step paths x f₀ hle hfeas hex]
      have hf_le := adjustToSafeHorizon_le_remLen paths x f₀ hle
      have hi₀ := Classical.choose_spec hex
      refine computeSafeHorizon_spec paths x
        (Function.update (adjustToSafeHorizon paths x f₀) (Classical.choose hex)
          (adjustToSafeHorizon paths x f₀ (Classical.choose hex) + 1)) (fun j ↦ ?_)
      by_cases hj : j = Classical.choose hex
      · subst hj; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hj]; exact hf_le j
    · rw [computeSafeHorizon_eq_of_max paths x f₀ hle hfeas hex]
      right
      have hf_le := adjustToSafeHorizon_le_remLen paths x f₀ hle
      funext i
      have hnot : ¬ adjustToSafeHorizon paths x f₀ i < remLen paths x i := fun h ↦ hex ⟨i, h⟩
      have := hf_le i
      omega
termination_by ∑ i : I, (remLen paths x i - f₀ i)
decreasing_by
  exact computeSafeHorizon_measure_lt paths x f₀ hex

/-- Deadlock characterization for the computed safe horizon from any valid lower bound `f₀`:
state `x` is not deadlocked if and only if `\mathcal{P}(x, computeSafeHorizon paths x f₀)` is
feasible. -/
theorem computeSafeHorizon_feasible_iff {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x : SystemState I} (hx : IsValidState paths x)
    {f₀ : I → ℕ} (hf₀ : IsHorizonFor paths x f₀) :
    IsNotDeadlocked paths x ↔ IsFeasible paths x (computeSafeHorizon paths x f₀) := by
  constructor
  · intro hnd
    rcases computeSafeHorizon_spec paths x f₀ (fun i ↦ (hf₀ i).1) with hfeas | heq
    · exact hfeas
    · rw [heq]; exact hnd
  · intro hfeas
    exact isNotDeadlocked_of_safeHorizon_feasible paths hx
      (isSafeHorizon_computeSafeHorizon paths hx hf₀) hfeas

/-- Safe horizon produced by the cold-start safe-horizon algorithm from `coldStartHorizon`. -/
noncomputable def alg2Horizon {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) (x : SystemState I) : I → ℕ :=
  computeSafeHorizon paths x (coldStartHorizon paths x)

/-- `alg2Horizon paths x` is a safe horizon for every valid state `x`. -/
lemma isSafeHorizon_alg2Horizon {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x : SystemState I} (hx : IsValidState paths x) :
    IsSafeHorizon paths x (alg2Horizon paths x) :=
  isSafeHorizon_computeSafeHorizon paths hx (isHorizonFor_coldStart paths hx)

/-- Deadlock characterization for the cold-start safe-horizon algorithm: `x` is not deadlocked
if and only if `\mathcal{P}(x, alg2Horizon paths x)` is feasible. -/
theorem alg2Horizon_feasible_iff {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x : SystemState I} (hx : IsValidState paths x) :
    IsNotDeadlocked paths x ↔ IsFeasible paths x (alg2Horizon paths x) :=
  computeSafeHorizon_feasible_iff paths hx (isHorizonFor_coldStart paths hx)

end Papers.arxiv_2105_03924

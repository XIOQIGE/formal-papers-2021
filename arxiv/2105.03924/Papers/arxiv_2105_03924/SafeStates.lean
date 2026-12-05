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

public import Papers.arxiv_2105_03924.Model
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Safe States and Algorithm 1

Formalization of Definition 1 (``), Proposition 1, and Algorithm 1
(``) of Vujanic–Hill,
*Computationally Efficient Dynamic Traffic Optimization Of Railway Systems* (`arXiv:2105.03924`).

## Main declarations

- `Papers.arxiv_2105_03924.IsSafeState`: safe state (``), where all
  trains dwell at nodes and every non-terminal node has at least one unoccupied slot.
- `Papers.arxiv_2105_03924.IsSafeHorizon`: valid horizon whose terminal node configuration
  leaves at least one unoccupied slot at every non-terminal node.
- `Papers.arxiv_2105_03924.terminalStateOfSchedule`,
  `Papers.arxiv_2105_03924.isSafeState_terminalStateOfSchedule`: extraction of the safe
  state reached at the end of a feasible schedule on a safe horizon.
- `Papers.arxiv_2105_03924.exists_valid_sequence_safe_to_safe`: Proposition 1, constructing a
  sequence of valid states from any safe state to a safe state realizing any non-regressive safe
  target configuration via Algorithm 1.
- `Papers.arxiv_2105_03924.exists_schedule_safe_to_safe`: constructive MILP feasibility between
  a safe state and any safe horizon.

## Source correspondence

- `main.tex`, Section 4.1 (``):
  Definition 1, Proposition 1, and Algorithm 1.
-/

@[expose] public section

namespace Papers.arxiv_2105_03924

/-! ### Safe States and Safe Horizons -/

/-- A safe state (``): a valid state in which every train is dwelling at a
node and every non-terminal node has at least one unoccupied slot. -/
structure IsSafeState {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) : Prop where
  /-- Physical state validity. -/
  valid : IsValidState paths x
  /-- All trains are dwelling at nodes (`w_i = 0`). -/
  all_atNode : ∀ i, x.atNode i = true
  /-- Every non-terminal node has at least one unoccupied slot. -/
  free_slot : ∀ n, net.isTerminal n = false →
    ∃ l, l < net.slotCount n ∧ ∀ i, x.currentNode paths i = n → x.slot i ≠ l

/-- A horizon `f` at state `x` is safe if it is valid for `x` and strictly fewer than
`net.slotCount n` trains terminate their horizon at each non-terminal node `n`. -/
structure IsSafeHorizon {I N E : Type*} [Fintype I] [DecidableEq N]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    (x : SystemState I) (f : I → ℕ) : Prop where
  /-- `f` is a valid horizon for `x`. -/
  horizon_valid : IsHorizonFor paths x f
  /-- Every non-terminal node has strictly fewer horizon-terminating trains than slots. -/
  terminal_cap : ∀ n, net.isTerminal n = false →
    (Finset.univ.filter (fun i ↦ paths.nodeAt i (x.posIdx i + f i) = n)).card <
      net.slotCount n

/-- The full remaining horizon `remLen paths x` is always safe when `x` is valid, because
every train's final node is a terminal node. -/
lemma isSafeHorizon_remLen {I N E : Type*} [Fintype I] [DecidableEq N]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x : SystemState I} (hx : IsValidState paths x) :
    IsSafeHorizon paths x (remLen paths x) where
  horizon_valid := isHorizonFor_remLen paths hx
  terminal_cap n hn := by
    have hempty : Finset.univ.filter
        (fun i ↦ paths.nodeAt i (x.posIdx i + remLen paths x i) = n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hEq
      have hpos : x.posIdx i + remLen paths x i = paths.len i := by
        have := hx.posIdx_le i; rw [remLen_def]; omega
      rw [hpos] at hEq
      have hterm := paths.isTerminal_destNode i
      rw [TrainPaths.destNode_def] at hterm
      rw [hEq, hn] at hterm
      exact Bool.false_ne_true hterm
    rw [hempty, Finset.card_empty]
    exact net.slotCount_pos n hn

/-- In a safe state, strictly fewer than `net.slotCount n` trains occupy each non-terminal
node `n`. -/
lemma IsSafeState.card_lt_slotCount {I N E : Type*} [Fintype I] [DecidableEq N]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net} {x : SystemState I}
    (hx : IsSafeState paths x) {n : N} (hn : net.isTerminal n = false) :
    (Finset.univ.filter (fun i ↦ x.currentNode paths i = n)).card < net.slotCount n := by
  classical
  obtain ⟨l₀, hl₀, hfree⟩ := hx.free_slot n hn
  set S := Finset.univ.filter (fun i ↦ x.currentNode paths i = n)
  have himg_sub : S.image x.slot ⊆ (Finset.range (net.slotCount n)).erase l₀ := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨i, hi, rfl⟩
    have hi_eq : x.currentNode paths i = n := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_erase, Finset.mem_range]
    refine ⟨hfree i hi_eq, ?_⟩
    rw [← hi_eq]
    exact (hx.valid.atNode_spec i (hx.all_atNode i)).2 (by rw [hi_eq]; exact hn)
  have hinj : Set.InjOn x.slot S := by
    intro i hi j hj hslot
    by_contra hij
    have hi_eq : x.currentNode paths i = n := (Finset.mem_filter.mp hi).2
    have hj_eq : x.currentNode paths j = n := (Finset.mem_filter.mp hj).2
    exact hx.valid.slots_disjoint i j hij (hx.all_atNode i) (hx.all_atNode j)
      (hi_eq.trans hj_eq.symm) (by rw [hi_eq]; exact hn) hslot
  have hcard1 : S.card = (S.image x.slot).card := (Finset.card_image_of_injOn hinj).symm
  have hcard2 : (S.image x.slot).card ≤ ((Finset.range (net.slotCount n)).erase l₀).card :=
    Finset.card_le_card himg_sub
  have hcard3 : ((Finset.range (net.slotCount n)).erase l₀).card = net.slotCount n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hl₀), Finset.card_range]
  have hpos : 0 < net.slotCount n := net.slotCount_pos n hn
  omega

/-- Extract the terminal safe state realized by a feasible schedule `sol` on a safe horizon `f`. -/
noncomputable def terminalStateOfSchedule {I N E : Type*}
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    (x : SystemState I) (f : I → ℕ) (sol : Schedule I N E) : SystemState I where
  posIdx i := x.posIdx i + f i
  atNode _ := true
  edgeFrac _ := 0
  slot i := by
    classical
    let n := paths.nodeAt i (x.posIdx i + f i)
    exact if hex : ∃ l, l < net.slotCount n ∧ sol.zSlot i n l = true then
      Classical.choose hex
    else 0

@[simp]
lemma terminalStateOfSchedule_posIdx {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f : I → ℕ)
    (sol : Schedule I N E) (i : I) :
    (terminalStateOfSchedule paths x f sol).posIdx i = x.posIdx i + f i := rfl

@[simp]
lemma terminalStateOfSchedule_atNode {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f : I → ℕ)
    (sol : Schedule I N E) (i : I) :
    (terminalStateOfSchedule paths x f sol).atNode i = true := rfl

@[simp]
lemma terminalStateOfSchedule_edgeFrac {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f : I → ℕ)
    (sol : Schedule I N E) (i : I) :
    (terminalStateOfSchedule paths x f sol).edgeFrac i = 0 := rfl

@[simp]
lemma terminalStateOfSchedule_currentNode {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f : I → ℕ)
    (sol : Schedule I N E) (i : I) :
    (terminalStateOfSchedule paths x f sol).currentNode paths i =
      paths.nodeAt i (x.posIdx i + f i) := rfl

lemma terminalStateOfSchedule_slot_spec {I N E : Type*} [LT I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} {f : I → ℕ} {M : ℝ} {sol : Schedule I N E}
    (hsol : IsFeasibleSchedule paths x f M sol) (i : I)
    (hn : net.isTerminal (paths.nodeAt i (x.posIdx i + f i)) = false) :
    (terminalStateOfSchedule paths x f sol).slot i <
        net.slotCount (paths.nodeAt i (x.posIdx i + f i)) ∧
      sol.zSlot i (paths.nodeAt i (x.posIdx i + f i))
        ((terminalStateOfSchedule paths x f sol).slot i) = true := by
  classical
  have hex : ∃ l, l < net.slotCount (paths.nodeAt i (x.posIdx i + f i)) ∧
      sol.zSlot i (paths.nodeAt i (x.posIdx i + f i)) l = true :=
    ExistsUnique.exists (hsol.slot_unique i (f i) le_rfl hn)
  have hdef : (terminalStateOfSchedule paths x f sol).slot i = Classical.choose hex := by
    simp [terminalStateOfSchedule, hex]
  rw [hdef]
  exact Classical.choose_spec hex

lemma terminalStateOfSchedule_zSlot_iff {I N E : Type*} [LT I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} {f : I → ℕ} {M : ℝ} {sol : Schedule I N E}
    (hsol : IsFeasibleSchedule paths x f M sol) (i : I)
    (hn : net.isTerminal (paths.nodeAt i (x.posIdx i + f i)) = false) {l : ℕ}
    (hl_lt : l < net.slotCount (paths.nodeAt i (x.posIdx i + f i))) :
    sol.zSlot i (paths.nodeAt i (x.posIdx i + f i)) l = true ↔
      l = (terminalStateOfSchedule paths x f sol).slot i := by
  have hspec := terminalStateOfSchedule_slot_spec hsol i hn
  have huniq := hsol.slot_unique i (f i) le_rfl hn
  constructor
  · intro hl
    exact huniq.unique ⟨hl_lt, hl⟩ hspec
  · rintro rfl; exact hspec.2

/-- If `f` is a safe horizon for valid state `x` and `sol` is feasible for `\mathcal{P}(x, f)`,
then `terminalStateOfSchedule paths x f sol` is a safe state. -/
lemma isSafeState_terminalStateOfSchedule {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} (hx : IsValidState paths x) {f : I → ℕ} {M : ℝ} {sol : Schedule I N E}
    (hf : IsSafeHorizon paths x f) (hsol : IsFeasibleSchedule paths x f M sol) :
    IsSafeState paths (terminalStateOfSchedule paths x f sol) := by
  classical
  set x' := terminalStateOfSchedule paths x f sol
  have hvalid : IsValidState paths x' := {
    posIdx_le := fun i ↦ by
      have h1 := (hf.horizon_valid i).1
      have h2 := hx.posIdx_le i
      rw [remLen_def] at h1
      change x.posIdx i + f i ≤ paths.len i
      omega
    atNode_spec := fun i _ ↦ by
      refine ⟨rfl, fun hn ↦ (terminalStateOfSchedule_slot_spec hsol i hn).1⟩
    onEdge_spec := fun _ h ↦ by simp [x', terminalStateOfSchedule] at h
    slots_disjoint := fun i j hij _ _ hnode hterm hslot ↦ by
      change paths.nodeAt i (x.posIdx i + f i) = paths.nodeAt j (x.posIdx j + f j) at hnode
      change net.isTerminal (paths.nodeAt i (x.posIdx i + f i)) = false at hterm
      have hsi := terminalStateOfSchedule_slot_spec hsol i hterm
      have hsj := terminalStateOfSchedule_slot_spec hsol j (by rw [← hnode]; exact hterm)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hsol.node_term_both i j hlt hnode.symm hterm (x'.slot i) hsi.1
          ⟨hsi.2, by rw [hnode, hslot]; exact hsj.2⟩
      · exact hsol.node_term_both j i hgt hnode (by rw [← hnode]; exact hterm) (x'.slot i)
          (by rw [← hnode]; exact hsi.1) ⟨by rw [hslot]; exact hsj.2, by rw [← hnode]; exact hsi.2⟩
    edges_disjoint := fun _ _ h ↦ by simp [x', terminalStateOfSchedule] at h
  }
  refine ⟨hvalid, fun _ ↦ rfl, fun n hn ↦ ?_⟩
  set S := Finset.univ.filter (fun i ↦ x'.currentNode paths i = n)
  have hS_lt : S.card < net.slotCount n := hf.terminal_cap n hn
  have hcard_lt : (S.image x'.slot).card < (Finset.range (net.slotCount n)).card := by
    rw [Finset.card_range]
    exact (Finset.card_image_le).trans_lt hS_lt
  obtain ⟨l, hl_range, hl_nmem⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨l, Finset.mem_range.mp hl_range, fun i hi hEq ↦ hl_nmem ?_⟩
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, hEq⟩

/-! ### Algorithm 1: Trivial Policy from Safe State to Safe State -/

section Algorithm1

private def currPosFn {I : Type*} [DecidableEq I] (x_a : SystemState I) (target : I → ℕ)
    (done : Finset I) (i : I) : ℕ :=
  if i ∈ done then target i else x_a.posIdx i

private def currNodeFn {I N E : Type*} [DecidableEq I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x_a : SystemState I) (target : I → ℕ)
    (done : Finset I) (i : I) : N :=
  paths.nodeAt i (currPosFn x_a target done i)

private structure Alg1Inv {I N E : Type*} [DecidableEq I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x_a : SystemState I) (target : I → ℕ)
    (done : Finset I) (currSlot : I → ℕ) (fullNode : Option N) (rank : I → ℕ)
    (midSlot : I → ℕ → ℕ) (endSlot : I → ℕ) (states : List (SystemState I)) : Prop where
  stat_done : ∀ i, x_a.posIdx i = target i → i ∈ done
  undone_lt : ∀ i, i ∉ done → x_a.posIdx i < target i
  slot_lt : ∀ i, net.isTerminal (currNodeFn paths x_a target done i) = false →
    currSlot i < net.slotCount (currNodeFn paths x_a target done i)
  slot_disj : ∀ i j, i ≠ j →
    currNodeFn paths x_a target done i = currNodeFn paths x_a target done j →
    net.isTerminal (currNodeFn paths x_a target done i) = false →
    currSlot i ≠ currSlot j
  not_full : ∀ n, net.isTerminal n = false → fullNode ≠ some n →
    ∃ l, l < net.slotCount n ∧
      ∀ j, currNodeFn paths x_a target done j = n → currSlot j ≠ l
  full_witness : ∀ n, fullNode = some n →
    net.isTerminal n = false ∧ ∃ i, i ∉ done ∧ currNodeFn paths x_a target done i = n
  rank_lt : ∀ i, i ∈ done → x_a.posIdx i < target i → rank i < done.card
  rank_inj : ∀ i j, i ∈ done → j ∈ done →
    x_a.posIdx i < target i → x_a.posIdx j < target j → i ≠ j → rank i ≠ rank j
  mid_lt : ∀ i, i ∈ done → x_a.posIdx i < target i →
    ∀ k, x_a.posIdx i < k → k < target i →
      net.isTerminal (paths.nodeAt i k) = false →
      midSlot i k < net.slotCount (paths.nodeAt i k)
  mid_vs_init : ∀ i, i ∈ done → x_a.posIdx i < target i →
    ∀ k, x_a.posIdx i < k → k < target i →
      net.isTerminal (paths.nodeAt i k) = false →
      ∀ j, (j ∉ done ∨ x_a.posIdx j = target j ∨ rank i < rank j) →
        x_a.currentNode paths j = paths.nodeAt i k →
        midSlot i k ≠ x_a.slot j
  mid_vs_end : ∀ i, i ∈ done → x_a.posIdx i < target i →
    ∀ k, x_a.posIdx i < k → k < target i →
      net.isTerminal (paths.nodeAt i k) = false →
      ∀ j, j ∈ done → x_a.posIdx j < target j → rank j < rank i →
        paths.nodeAt j (target j) = paths.nodeAt i k →
        midSlot i k ≠ endSlot j
  end_lt : ∀ i, i ∈ done → x_a.posIdx i < target i →
    net.isTerminal (paths.nodeAt i (target i)) = false →
    endSlot i < net.slotCount (paths.nodeAt i (target i))
  end_eq_curr : ∀ i, i ∈ done → x_a.posIdx i < target i → currSlot i = endSlot i
  end_vs_init : ∀ i, i ∈ done → x_a.posIdx i < target i →
    net.isTerminal (paths.nodeAt i (target i)) = false →
    ∀ j, (j ∉ done ∨ x_a.posIdx j = target j ∨ rank i < rank j) →
      x_a.currentNode paths j = paths.nodeAt i (target i) →
      endSlot i ≠ x_a.slot j
  end_vs_end : ∀ i, i ∈ done → x_a.posIdx i < target i →
    net.isTerminal (paths.nodeAt i (target i)) = false →
    ∀ j, j ∈ done → x_a.posIdx j < target j → rank j < rank i →
      paths.nodeAt j (target j) = paths.nodeAt i (target i) →
      endSlot i ≠ endSlot j
  undone_slot : ∀ i, i ∉ done → currSlot i = x_a.slot i
  stat_slot : ∀ i, x_a.posIdx i = target i → currSlot i = x_a.slot i
  states_nonempty : states ≠ []
  states_head : states.head? = some x_a
  states_valid : ∀ s ∈ states, IsValidState paths s ∧ ∀ t, s.atNode t = true
  states_last : ∀ s, states.getLast? = some s →
    (∀ t, s.posIdx t = currPosFn x_a target done t) ∧
    (∀ t, s.slot t = currSlot t)
  states_step : ∀ k (hk : k + 1 < states.length),
    let s₁ := states[k]'(Nat.lt_of_succ_lt hk)
    let s₂ := states[k + 1]'hk
    ∃ i, s₁.posIdx i < s₂.posIdx i ∧ s₂.posIdx i = target i ∧
      ∀ j ≠ i, s₂.posIdx j = s₁.posIdx j ∧ s₂.slot j = s₁.slot j

private structure Alg1Result {I N E : Type*} [Fintype I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x_a : SystemState I) (target : I → ℕ) where
  rank : I → ℕ
  midSlot : I → ℕ → ℕ
  endSlot : I → ℕ
  states : List (SystemState I)
  rank_lt_card : ∀ i, x_a.posIdx i < target i → rank i < Fintype.card I
  rank_inj : ∀ i j, x_a.posIdx i < target i → x_a.posIdx j < target j →
    i ≠ j → rank i ≠ rank j
  mid_lt : ∀ i, x_a.posIdx i < target i → ∀ k, x_a.posIdx i < k → k < target i →
    net.isTerminal (paths.nodeAt i k) = false →
    midSlot i k < net.slotCount (paths.nodeAt i k)
  mid_vs_init : ∀ i, x_a.posIdx i < target i → ∀ k, x_a.posIdx i < k → k < target i →
    net.isTerminal (paths.nodeAt i k) = false →
    ∀ j, (x_a.posIdx j = target j ∨ rank i < rank j) →
      x_a.currentNode paths j = paths.nodeAt i k →
      midSlot i k ≠ x_a.slot j
  mid_vs_end : ∀ i, x_a.posIdx i < target i → ∀ k, x_a.posIdx i < k → k < target i →
    net.isTerminal (paths.nodeAt i k) = false →
    ∀ j, x_a.posIdx j < target j → rank j < rank i →
      paths.nodeAt j (target j) = paths.nodeAt i k →
      midSlot i k ≠ endSlot j
  end_lt : ∀ i, x_a.posIdx i < target i →
    net.isTerminal (paths.nodeAt i (target i)) = false →
    endSlot i < net.slotCount (paths.nodeAt i (target i))
  end_vs_init : ∀ i, x_a.posIdx i < target i →
    net.isTerminal (paths.nodeAt i (target i)) = false →
    ∀ j, (x_a.posIdx j = target j ∨ rank i < rank j) →
      x_a.currentNode paths j = paths.nodeAt i (target i) →
      endSlot i ≠ x_a.slot j
  end_vs_end : ∀ i, x_a.posIdx i < target i →
    net.isTerminal (paths.nodeAt i (target i)) = false →
    ∀ j, x_a.posIdx j < target j → rank j < rank i →
      paths.nodeAt j (target j) = paths.nodeAt i (target i) →
      endSlot i ≠ endSlot j
  states_nonempty : states ≠ []
  states_head : states.head? = some x_a
  states_valid : ∀ s ∈ states, IsValidState paths s ∧ ∀ t, s.atNode t = true
  states_step : ∀ k (hk : k + 1 < states.length),
    let s₁ := states[k]'(Nat.lt_of_succ_lt hk)
    let s₂ := states[k + 1]'hk
    ∃ i, s₁.posIdx i < s₂.posIdx i ∧ s₂.posIdx i = target i ∧
      ∀ j ≠ i, s₂.posIdx j = s₁.posIdx j ∧ s₂.slot j = s₁.slot j
  states_last_safe : ∀ s, states.getLast? = some s →
    IsSafeState paths s ∧ ∀ t, s.posIdx t = target t

private lemma runAlg1 {I N E : Type*} [Fintype I] [DecidableEq N]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x_a : SystemState I} (hx_a : IsSafeState paths x_a)
    {target : I → ℕ} (htarg : ∀ i, x_a.posIdx i ≤ target i ∧ target i ≤ paths.len i)
    (htarg_cap : ∀ n, net.isTerminal n = false →
      (Finset.univ.filter (fun i ↦ paths.nodeAt i (target i) = n)).card < net.slotCount n) :
    Nonempty (@Alg1Result I N E _ net paths x_a target) := by
  classical
  let rec go [DecidableEq I] (done : Finset I) (currSlot : I → ℕ) (fullNode : Option N)
      (rank : I → ℕ) (midSlot : I → ℕ → ℕ) (endSlot : I → ℕ)
      (states : List (SystemState I))
      (hinv : Alg1Inv paths x_a target done currSlot fullNode rank midSlot endSlot states) :
      Nonempty (Alg1Result paths x_a target) := by
    by_cases hdone : done = Finset.univ
    · subst hdone
      refine ⟨⟨rank, midSlot, endSlot, states, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        hinv.states_nonempty, hinv.states_head, hinv.states_valid, hinv.states_step, ?_⟩⟩
      · intro i hi
        exact hinv.rank_lt i (Finset.mem_univ i) hi
      · intro i j hi hj hij
        exact hinv.rank_inj i j (Finset.mem_univ i) (Finset.mem_univ j) hi hj hij
      · intro i hi k hk1 hk2 hn
        exact hinv.mid_lt i (Finset.mem_univ i) hi k hk1 hk2 hn
      · intro i hi k hk1 hk2 hn j hj hnode
        rcases hj with hj_eq | hlt
        · exact hinv.mid_vs_init i (Finset.mem_univ i) hi k hk1 hk2 hn j
            (Or.inr (Or.inl hj_eq)) hnode
        · exact hinv.mid_vs_init i (Finset.mem_univ i) hi k hk1 hk2 hn j
            (Or.inr (Or.inr hlt)) hnode
      · intro i hi k hk1 hk2 hn j hj hlt hnode
        exact hinv.mid_vs_end i (Finset.mem_univ i) hi k hk1 hk2 hn j
          (Finset.mem_univ j) hj hlt hnode
      · intro i hi hn
        exact hinv.end_lt i (Finset.mem_univ i) hi hn
      · intro i hi hn j hj hnode
        rcases hj with hj_eq | hlt
        · exact hinv.end_vs_init i (Finset.mem_univ i) hi hn j (Or.inr (Or.inl hj_eq)) hnode
        · exact hinv.end_vs_init i (Finset.mem_univ i) hi hn j (Or.inr (Or.inr hlt)) hnode
      · intro i hi hn j hj hlt hnode
        exact hinv.end_vs_end i (Finset.mem_univ i) hi hn j (Finset.mem_univ j) hj hlt hnode
      · intro s hs
        obtain ⟨hpos, hslot⟩ := hinv.states_last s hs
        have hs_mem : s ∈ states := by
          obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp hs
          simp [hl']
        obtain ⟨hs_val, hs_at⟩ := hinv.states_valid s hs_mem
        have hpos_eq : ∀ t, s.posIdx t = target t := fun t ↦ by
          simpa [currPosFn] using hpos t
        refine ⟨⟨hs_val, hs_at, fun n hn ↦ ?_⟩, hpos_eq⟩
        set S := Finset.univ.filter (fun t ↦ s.currentNode paths t = n)
        have hS_lt : S.card < net.slotCount n := by
          have hS_eq : S = Finset.univ.filter (fun t ↦ paths.nodeAt t (target t) = n) := by
            ext t
            change t ∈ Finset.univ.filter (fun t ↦ s.currentNode paths t = n) ↔
              t ∈ Finset.univ.filter (fun t ↦ paths.nodeAt t (target t) = n)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [SystemState.currentNode_def, hpos_eq t]
          rw [hS_eq]
          exact htarg_cap n hn
        have hcard_lt : (S.image s.slot).card < (Finset.range (net.slotCount n)).card := by
          rw [Finset.card_range]
          exact Finset.card_image_le.trans_lt hS_lt
        obtain ⟨l, hl_range, hl_nmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
        refine ⟨l, Finset.mem_range.mp hl_range, fun t ht hEq ↦ hl_nmem ?_⟩
        exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩, hEq⟩
    · have hex_undone : ∃ i, i ∉ done := by
        by_contra hnone
        apply hdone
        ext i; simp only [Finset.mem_univ, iff_true]
        by_contra hni; exact hnone ⟨i, hni⟩
      have hi_pick : ∃ i, i ∉ done ∧ ∀ n, fullNode = some n →
          currNodeFn paths x_a target done i = n := by
        cases hfn : fullNode with
        | none =>
          obtain ⟨i, hi⟩ := hex_undone
          exact ⟨i, hi, fun _ h ↦ by cases h⟩
        | some n =>
          obtain ⟨_, i, hi, hin⟩ := hinv.full_witness n hfn
          exact ⟨i, hi, fun m hm ↦ by cases hm; exact hin⟩
      obtain ⟨i, hi_undone, hi_full⟩ := hi_pick
      have hi_lt : x_a.posIdx i < target i := hinv.undone_lt i hi_undone
      have hi_le : target i ≤ paths.len i := (htarg i).2
      let nSrc := currNodeFn paths x_a target done i
      let nDest := paths.nodeAt i (target i)
      have hnSrc_eq : nSrc = paths.nodeAt i (x_a.posIdx i) := by
        simp [nSrc, currNodeFn, currPosFn, hi_undone]
      have hsrc_ne_dest : nSrc ≠ nDest := by
        intro heq
        rw [hnSrc_eq] at heq
        have := paths.nodeAt_inj (by omega) hi_le heq
        omega
      have hall_other_free : ∀ k, x_a.posIdx i < k → k ≤ target i →
          net.isTerminal (paths.nodeAt i k) = false →
          ∃ l, l < net.slotCount (paths.nodeAt i k) ∧
            ∀ j, currNodeFn paths x_a target done j = paths.nodeAt i k → currSlot j ≠ l := by
        intro k hk1 hk2 hterm
        apply hinv.not_full (paths.nodeAt i k) hterm
        intro hfn
        have hnode_eq : nSrc = paths.nodeAt i k := hi_full (paths.nodeAt i k) hfn
        rw [hnSrc_eq] at hnode_eq
        have := paths.nodeAt_inj (by omega) (by omega) hnode_eq
        omega
      let newMid : ℕ → ℕ := fun k ↦
        if hk : x_a.posIdx i < k ∧ k < target i ∧ net.isTerminal (paths.nodeAt i k) = false then
          Classical.choose (hall_other_free k hk.1 hk.2.1.le hk.2.2)
        else 0
      let newEnd : ℕ :=
        if hnt : net.isTerminal nDest = false then
          Classical.choose (hall_other_free (target i) hi_lt le_rfl hnt)
        else 0
      have hnewMid_spec : ∀ k, x_a.posIdx i < k → k < target i →
          (hnt : net.isTerminal (paths.nodeAt i k) = false) →
          newMid k < net.slotCount (paths.nodeAt i k) ∧
            ∀ j, currNodeFn paths x_a target done j = paths.nodeAt i k →
              currSlot j ≠ newMid k := by
        intro k hk1 hk2 hnt
        have hk : x_a.posIdx i < k ∧ k < target i ∧
            net.isTerminal (paths.nodeAt i k) = false := ⟨hk1, hk2, hnt⟩
        simpa [newMid, hk] using
          Classical.choose_spec (hall_other_free k hk1 hk2.le hnt)
      have hnewEnd_spec : (hnt : net.isTerminal nDest = false) →
          newEnd < net.slotCount nDest ∧
            ∀ j, currNodeFn paths x_a target done j = nDest → currSlot j ≠ newEnd := by
        intro hnt
        simpa [newEnd, hnt] using
          Classical.choose_spec (hall_other_free (target i) hi_lt le_rfl hnt)
      let done' := insert i done
      let currSlot' := Function.update currSlot i newEnd
      let rank' := Function.update rank i done.card
      let midSlot' := Function.update midSlot i newMid
      let endSlot' := Function.update endSlot i newEnd
      have hcurrNode_i' : currNodeFn paths x_a target done' i = nDest := by
        simp [currNodeFn, currPosFn, done', nDest]
      have hcurrNode_ne : ∀ j, j ≠ i →
          currNodeFn paths x_a target done' j = currNodeFn paths x_a target done j := by
        intro j hj
        simp [currNodeFn, currPosFn, done', hj]
      have hslot_lt' : ∀ j, net.isTerminal (currNodeFn paths x_a target done' j) = false →
          currSlot' j < net.slotCount (currNodeFn paths x_a target done' j) := by
        intro j hjnt
        by_cases hj : j = i
        · subst hj
          rw [hcurrNode_i'] at hjnt ⊢
          simp [currSlot', (hnewEnd_spec hjnt).1]
        · rw [hcurrNode_ne j hj] at hjnt ⊢
          simp [currSlot', hj, hinv.slot_lt j hjnt]
      have hslot_disj' : ∀ a b, a ≠ b →
          currNodeFn paths x_a target done' a = currNodeFn paths x_a target done' b →
          net.isTerminal (currNodeFn paths x_a target done' a) = false →
          currSlot' a ≠ currSlot' b := by
        intro a b hab hnode hnt
        by_cases ha : a = i
        · subst ha
          have hb : b ≠ a := hab.symm
          rw [hcurrNode_i', hcurrNode_ne b hb] at hnode
          rw [hcurrNode_i'] at hnt
          simp only [currSlot', Function.update_self, Function.update_of_ne hb]
          exact ((hnewEnd_spec hnt).2 b hnode.symm).symm
        · by_cases hb : b = i
          · subst hb
            rw [hcurrNode_ne a ha, hcurrNode_i'] at hnode
            rw [hcurrNode_ne a ha] at hnt
            simp only [currSlot', Function.update_of_ne ha, Function.update_self]
            exact (hnewEnd_spec (by rw [← hnode]; exact hnt)).2 a hnode
          · rw [hcurrNode_ne a ha, hcurrNode_ne b hb] at hnode
            rw [hcurrNode_ne a ha] at hnt
            simp only [currSlot', Function.update_of_ne ha, Function.update_of_ne hb]
            exact hinv.slot_disj a b hab hnode hnt
      have hnot_full_other : ∀ n, net.isTerminal n = false → n ≠ nDest →
          ∃ l, l < net.slotCount n ∧
            ∀ j, currNodeFn paths x_a target done' j = n → currSlot' j ≠ l := by
        intro n hnt hne
        by_cases hsrc : n = nSrc
        · subst hsrc
          refine ⟨currSlot i, hinv.slot_lt i (by simpa [nSrc] using hnt), fun j hj ↦ ?_⟩
          have hji : j ≠ i := by
            rintro rfl
            rw [hcurrNode_i'] at hj
            exact hne hj.symm
          rw [hcurrNode_ne j hji] at hj
          simp only [currSlot', Function.update_of_ne hji]
          exact hinv.slot_disj j i hji hj (by rw [hj]; simpa [nSrc] using hnt)
        · have hfn_ne : fullNode ≠ some n := by
            intro hfn
            have hni := hi_full n hfn
            exact hsrc hni.symm
          obtain ⟨l, hl, hfree⟩ := hinv.not_full n hnt hfn_ne
          refine ⟨l, hl, fun j hj ↦ ?_⟩
          have hji : j ≠ i := by
            rintro rfl
            rw [hcurrNode_i'] at hj
            exact hne hj.symm
          rw [hcurrNode_ne j hji] at hj
          simp only [currSlot', Function.update_of_ne hji]
          exact hfree j hj
      have hdest_case : net.isTerminal nDest = false →
          (∃ l, l < net.slotCount nDest ∧
            ∀ j, currNodeFn paths x_a target done' j = nDest → currSlot' j ≠ l) ∨
          (∃ j, j ∉ done' ∧ currNodeFn paths x_a target done' j = nDest) := by
        intro hnt
        by_cases hfree : ∃ l, l < net.slotCount nDest ∧
            ∀ j, currNodeFn paths x_a target done' j = nDest → currSlot' j ≠ l
        · exact Or.inl hfree
        · right
          set S := Finset.univ.filter (fun j ↦ currNodeFn paths x_a target done' j = nDest)
          set T := Finset.univ.filter (fun j ↦ paths.nodeAt j (target j) = nDest)
          have hsurj : Finset.range (net.slotCount nDest) ⊆ S.image currSlot' := by
            intro l hl
            rw [Finset.mem_range] at hl
            by_contra hnmem
            apply hfree
            refine ⟨l, hl, fun j hj heq ↦ hnmem ?_⟩
            exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, heq⟩
          have hS_ge : net.slotCount nDest ≤ S.card := by
            calc net.slotCount nDest
                = (Finset.range (net.slotCount nDest)).card := (Finset.card_range _).symm
              _ ≤ (S.image currSlot').card := Finset.card_le_card hsurj
              _ ≤ S.card := Finset.card_image_le
          have hT_lt : T.card < net.slotCount nDest := htarg_cap nDest hnt
          have hnot_sub : ¬ S ⊆ T := fun hsub ↦ by
            have := Finset.card_le_card hsub
            omega
          obtain ⟨j, hjS, hjT⟩ := Finset.not_subset.mp hnot_sub
          have hj_node : currNodeFn paths x_a target done' j = nDest :=
            (Finset.mem_filter.mp hjS).2
          have hj_targ : paths.nodeAt j (target j) ≠ nDest := by
            intro heq; exact hjT (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
          have hj_undone : j ∉ done' := by
            intro hjd
            apply hj_targ
            simpa [currNodeFn, currPosFn, hjd] using hj_node
          exact ⟨j, hj_undone, hj_node⟩
      let fullNode' : Option N :=
        if hfree : ∃ l, l < net.slotCount nDest ∧
            ∀ j, currNodeFn paths x_a target done' j = nDest → currSlot' j ≠ l then
          none
        else if net.isTerminal nDest = false then some nDest else none
      let s_next : SystemState I := {
        posIdx := currPosFn x_a target done'
        atNode := fun _ ↦ true
        edgeFrac := fun _ ↦ 0
        slot := currSlot'
      }
      have hs_next_valid : IsValidState paths s_next := {
        posIdx_le := fun j ↦ by
          change currPosFn x_a target done' j ≤ paths.len j
          unfold currPosFn
          split_ifs
          · exact (htarg j).2
          · exact hx_a.valid.posIdx_le j
        atNode_spec := fun j _ ↦ ⟨rfl, fun hj ↦ hslot_lt' j hj⟩
        onEdge_spec := fun _ h ↦ by simp [s_next] at h
        slots_disjoint := fun a b hab _ _ hnode hnt ↦ hslot_disj' a b hab hnode hnt
        edges_disjoint := fun _ _ h ↦ by simp [s_next] at h
      }
      have hinv' : Alg1Inv paths x_a target done' currSlot' fullNode' rank' midSlot' endSlot'
          (states ++ [s_next]) := {
        stat_done := fun j hj ↦ Finset.mem_insert_of_mem (hinv.stat_done j hj)
        undone_lt := fun j hj ↦ hinv.undone_lt j (fun h ↦ hj (Finset.mem_insert_of_mem h))
        slot_lt := hslot_lt'
        slot_disj := hslot_disj'
        not_full := fun n hnt hfn ↦ by
          by_cases hnd : n = nDest
          · subst hnd
            by_cases hfree : ∃ l, l < net.slotCount nDest ∧
                ∀ j, currNodeFn paths x_a target done' j = nDest → currSlot' j ≠ l
            · exact hfree
            · exfalso; apply hfn; simp [fullNode', hfree, hnt]
          · exact hnot_full_other n hnt hnd
        full_witness := fun n hfn ↦ by
          by_cases hfree : ∃ l, l < net.slotCount nDest ∧
              ∀ j, currNodeFn paths x_a target done' j = nDest → currSlot' j ≠ l
          · simp [fullNode', hfree] at hfn
          · by_cases hnt : net.isTerminal nDest = false
            · simp only [fullNode', hfree, hnt, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hfn
              subst hfn
              rcases hdest_case hnt with hfree2 | hwit
              · exact absurd hfree2 hfree
              · exact ⟨hnt, hwit⟩
            · simp [fullNode', hfree, hnt] at hfn
        rank_lt := fun j hjdone hjlt ↦ by
          rcases Finset.mem_insert.mp hjdone with rfl | hjold
          · simp only [rank', Function.update_self, done']
            rw [Finset.card_insert_of_notMem hi_undone]
            omega
          · have hji : j ≠ i := fun heq ↦ hi_undone (heq ▸ hjold)
            simp only [rank', Function.update_of_ne hji, done']
            rw [Finset.card_insert_of_notMem hi_undone]
            have := hinv.rank_lt j hjold hjlt
            omega
        rank_inj := fun a b ha hb halt hblt hab ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha_old
          · rcases Finset.mem_insert.mp hb with rfl | hb_old
            · exact absurd rfl hab
            · simp only [rank', Function.update_self, Function.update_of_ne hab.symm]
              have := hinv.rank_lt b hb_old hblt
              omega
          · rcases Finset.mem_insert.mp hb with rfl | hb_old
            · simp only [rank', Function.update_of_ne hab, Function.update_self]
              have := hinv.rank_lt a ha_old halt
              omega
            · have hai : a ≠ i := fun heq ↦ hi_undone (heq ▸ ha_old)
              have hbi : b ≠ i := fun heq ↦ hi_undone (heq ▸ hb_old)
              simp only [rank', Function.update_of_ne hai, Function.update_of_ne hbi]
              exact hinv.rank_inj a b ha_old hb_old halt hblt hab
        mid_lt := fun a ha halt k hk1 hk2 hnt ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha_old
          · simp only [midSlot', Function.update_self]
            exact (hnewMid_spec k hk1 hk2 hnt).1
          · have hai : a ≠ i := fun heq ↦ hi_undone (heq ▸ ha_old)
            simp only [midSlot', Function.update_of_ne hai]
            exact hinv.mid_lt a ha_old halt k hk1 hk2 hnt
        mid_vs_init := fun a ha halt k hk1 hk2 hnt j hj hnode ↦ by
          rcases Finset.mem_insert.mp ha with hai | ha_old
          · subst hai
            simp only [midSlot', Function.update_self]
            by_cases hjd : j ∈ done
            · have hj_eq : x_a.posIdx j = target j := by
                rcases hj with hj1 | hj2 | hj3
                · exact absurd (Finset.mem_insert_of_mem hjd) hj1
                · exact hj2
                · by_contra hne_eq
                  have hj_lt : x_a.posIdx j < target j := by have := (htarg j).1; omega
                  have hji : j ≠ a := fun heq ↦ hi_undone (heq ▸ hjd)
                  simp only [rank', Function.update_self, Function.update_of_ne hji] at hj3
                  have := hinv.rank_lt j hjd hj_lt
                  omega
              have hj_node : currNodeFn paths x_a target done j = x_a.currentNode paths j := by
                simp only [currNodeFn, currPosFn, hj_eq, ite_self, SystemState.currentNode_def]
              have hne := (hnewMid_spec k hk1 hk2 hnt).2 j (hj_node.trans hnode)
              rw [hinv.stat_slot j hj_eq] at hne
              exact hne.symm
            · have hj_node : currNodeFn paths x_a target done j = x_a.currentNode paths j := by
                simp only [currNodeFn, currPosFn, hjd, ↓reduceIte, SystemState.currentNode_def]
              have hne := (hnewMid_spec k hk1 hk2 hnt).2 j (hj_node.trans hnode)
              rw [hinv.undone_slot j hjd] at hne
              exact hne.symm
          · have hai : a ≠ i := fun heq ↦ hi_undone (heq ▸ ha_old)
            simp only [midSlot', Function.update_of_ne hai]
            apply hinv.mid_vs_init a ha_old halt k hk1 hk2 hnt j _ hnode
            rcases hj with hj1 | hj2 | hj3
            · left; exact fun h ↦ hj1 (Finset.mem_insert_of_mem h)
            · right; left; exact hj2
            · by_cases hjd : j ∈ done
              · have hji : j ≠ i := fun heq ↦ hi_undone (heq ▸ hjd)
                simp only [rank', Function.update_of_ne hai, Function.update_of_ne hji] at hj3
                right; right; exact hj3
              · left; exact hjd
        mid_vs_end := fun a ha halt k hk1 hk2 hnt j hj hjlt hrank hnode ↦ by
          rcases Finset.mem_insert.mp ha with hai | ha_old
          · subst hai
            have hji : j ≠ a := by rintro rfl; omega
            have hj_old : j ∈ done := Finset.mem_of_mem_insert_of_ne hj hji
            dsimp only [midSlot', endSlot']
            rw [Function.update_self, Function.update_of_ne hji]
            have hj_node : currNodeFn paths x_a target done j = paths.nodeAt j (target j) := by
              simp [currNodeFn, currPosFn, hj_old]
            have hne := (hnewMid_spec k hk1 hk2 hnt).2 j (hj_node.trans hnode)
            rw [hinv.end_eq_curr j hj_old hjlt] at hne
            exact hne.symm
          · have hai : a ≠ i := fun heq ↦ hi_undone (heq ▸ ha_old)
            rcases Finset.mem_insert.mp hj with hji | hj_old
            · subst hji
              exfalso
              simp only [rank', Function.update_self, Function.update_of_ne hai] at hrank
              have := hinv.rank_lt a ha_old halt
              omega
            · have hji : j ≠ i := fun heq ↦ hi_undone (heq ▸ hj_old)
              dsimp only [midSlot', endSlot', rank'] at hrank ⊢
              rw [Function.update_of_ne hai, Function.update_of_ne hji] at hrank ⊢
              exact hinv.mid_vs_end a ha_old halt k hk1 hk2 hnt j hj_old hjlt hrank hnode
        end_lt := fun a ha halt hnt ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha_old
          · simp only [endSlot', Function.update_self]
            exact (hnewEnd_spec hnt).1
          · have hai : a ≠ i := fun heq ↦ hi_undone (heq ▸ ha_old)
            simp only [endSlot', Function.update_of_ne hai]
            exact hinv.end_lt a ha_old halt hnt
        end_eq_curr := fun a ha halt ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha_old
          · simp [currSlot', endSlot']
          · have hai : a ≠ i := fun heq ↦ hi_undone (heq ▸ ha_old)
            simp only [currSlot', endSlot', Function.update_of_ne hai]
            exact hinv.end_eq_curr a ha_old halt
        end_vs_init := fun a ha halt hnt j hj hnode ↦ by
          rcases Finset.mem_insert.mp ha with hai | ha_old
          · subst hai
            simp only [endSlot', Function.update_self]
            by_cases hjd : j ∈ done
            · have hj_eq : x_a.posIdx j = target j := by
                rcases hj with hj1 | hj2 | hj3
                · exact absurd (Finset.mem_insert_of_mem hjd) hj1
                · exact hj2
                · by_contra hne_eq
                  have hj_lt : x_a.posIdx j < target j := by have := (htarg j).1; omega
                  have hji : j ≠ a := fun heq ↦ hi_undone (heq ▸ hjd)
                  simp only [rank', Function.update_self, Function.update_of_ne hji] at hj3
                  have := hinv.rank_lt j hjd hj_lt
                  omega
              have hj_node : currNodeFn paths x_a target done j = x_a.currentNode paths j := by
                simp only [currNodeFn, currPosFn, hj_eq, ite_self, SystemState.currentNode_def]
              have hne := (hnewEnd_spec hnt).2 j (hj_node.trans hnode)
              rw [hinv.stat_slot j hj_eq] at hne
              exact hne.symm
            · have hj_node : currNodeFn paths x_a target done j = x_a.currentNode paths j := by
                simp only [currNodeFn, currPosFn, hjd, ↓reduceIte, SystemState.currentNode_def]
              have hne := (hnewEnd_spec hnt).2 j (hj_node.trans hnode)
              rw [hinv.undone_slot j hjd] at hne
              exact hne.symm
          · have hai : a ≠ i := fun heq ↦ hi_undone (heq ▸ ha_old)
            simp only [endSlot', Function.update_of_ne hai]
            apply hinv.end_vs_init a ha_old halt hnt j _ hnode
            rcases hj with hj1 | hj2 | hj3
            · left; exact fun h ↦ hj1 (Finset.mem_insert_of_mem h)
            · right; left; exact hj2
            · by_cases hjd : j ∈ done
              · have hji : j ≠ i := fun heq ↦ hi_undone (heq ▸ hjd)
                simp only [rank', Function.update_of_ne hai, Function.update_of_ne hji] at hj3
                right; right; exact hj3
              · left; exact hjd
        end_vs_end := fun a ha halt hnt j hj hjlt hrank hnode ↦ by
          rcases Finset.mem_insert.mp ha with hai | ha_old
          · subst hai
            have hji : j ≠ a := by rintro rfl; omega
            have hj_old : j ∈ done := Finset.mem_of_mem_insert_of_ne hj hji
            dsimp only [endSlot']
            rw [Function.update_self, Function.update_of_ne hji]
            have hj_node : currNodeFn paths x_a target done j = paths.nodeAt j (target j) := by
              simp [currNodeFn, currPosFn, hj_old]
            have hne := (hnewEnd_spec hnt).2 j (hj_node.trans hnode)
            rw [hinv.end_eq_curr j hj_old hjlt] at hne
            exact hne.symm
          · have hai : a ≠ i := fun heq ↦ hi_undone (heq ▸ ha_old)
            rcases Finset.mem_insert.mp hj with hji | hj_old
            · subst hji
              exfalso
              simp only [rank', Function.update_self, Function.update_of_ne hai] at hrank
              have := hinv.rank_lt a ha_old halt
              omega
            · have hji : j ≠ i := fun heq ↦ hi_undone (heq ▸ hj_old)
              dsimp only [endSlot', rank'] at hrank ⊢
              rw [Function.update_of_ne hai, Function.update_of_ne hji] at hrank ⊢
              exact hinv.end_vs_end a ha_old halt hnt j hj_old hjlt hrank hnode
        undone_slot := fun j hj ↦ by
          have hji : j ≠ i := fun heq ↦ hj (heq ▸ Finset.mem_insert_self i done)
          simp only [currSlot', Function.update_of_ne hji]
          exact hinv.undone_slot j (fun h ↦ hj (Finset.mem_insert_of_mem h))
        stat_slot := fun j hj ↦ by
          have hji : j ≠ i := by rintro rfl; omega
          simp only [currSlot', Function.update_of_ne hji]
          exact hinv.stat_slot j hj
        states_nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        states_head := by
          rw [List.head?_append_of_ne_nil _ hinv.states_nonempty]
          exact hinv.states_head
        states_valid := fun s hs ↦ by
          rw [List.mem_append] at hs
          rcases hs with hs1 | hs2
          · exact hinv.states_valid s hs1
          · simp only [List.mem_singleton] at hs2
            subst hs2
            exact ⟨hs_next_valid, fun _ ↦ rfl⟩
        states_last := fun s hs ↦ by
          rw [List.getLast?_concat] at hs
          cases hs
          exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
        states_step := fun k hk ↦ by
          have hk' : k + 1 < states.length + 1 := by
            simpa [List.length_append, List.length_singleton] using hk
          by_cases hk1 : k + 1 < states.length
          · simp only [List.getElem_append_left (Nat.lt_of_succ_lt hk1),
              List.getElem_append_left hk1]
            exact hinv.states_step k hk1
          · have hk_eq : k + 1 = states.length := by omega
            have hk_lt : k < states.length := by omega
            have hlast : states.getLast? = some (states[k]'hk_lt) := by
              rw [List.getLast?_eq_some_getLast hinv.states_nonempty, List.getLast_eq_getElem]
              congr 2; omega
            obtain ⟨hpos_last, hslot_last⟩ := hinv.states_last _ hlast
            have hs1 : (states ++ [s_next])[k]'(Nat.lt_of_succ_lt hk) = states[k]'hk_lt :=
              List.getElem_append_left hk_lt
            have hs2 : (states ++ [s_next])[k + 1]'hk = s_next := by
              rw [List.getElem_append_right (by omega)]
              simp [hk_eq]
            dsimp only
            rw [hs1, hs2]
            refine ⟨i, ?_, ?_, fun j hj ↦ ?_⟩
            · rw [hpos_last i]
              simp [s_next, currPosFn, done', hi_undone, hi_lt]
            · simp [s_next, currPosFn, done']
            · rw [hpos_last j, hslot_last j]
              exact ⟨by simp [s_next, currPosFn, done', hj], by simp [s_next, currSlot', hj]⟩
      }
      have hcard_lt : (Finset.univ \ done').card < (Finset.univ \ done).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_undone⟩,
            fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self i done)⟩
        · intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          exact ⟨hx.1, fun h ↦ hx.2 (Finset.mem_insert_of_mem h)⟩
      exact go done' currSlot' fullNode' rank' midSlot' endSlot' (states ++ [s_next]) hinv'
  termination_by (Finset.univ \ done).card
  let done₀ := Finset.univ.filter (fun i ↦ x_a.posIdx i = target i)
  have hinv₀ : Alg1Inv paths x_a target done₀ x_a.slot none (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
      [x_a] := {
    stat_done := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    undone_lt := fun i hi ↦ by
      have hne : x_a.posIdx i ≠ target i := fun heq ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
      have := (htarg i).1; omega
    slot_lt := fun i hi ↦ by
      have hpos : currPosFn x_a target done₀ i = x_a.posIdx i := by
        unfold currPosFn; split_ifs with h
        · exact ((Finset.mem_filter.mp h).2).symm
        · rfl
      have hnode : currNodeFn paths x_a target done₀ i = x_a.currentNode paths i := by
        simp only [currNodeFn, hpos, SystemState.currentNode_def]
      rw [hnode] at hi ⊢
      exact (hx_a.valid.atNode_spec i (hx_a.all_atNode i)).2 hi
    slot_disj := fun i j hij hnode hnt ↦ by
      have hpos : ∀ t, currPosFn x_a target done₀ t = x_a.posIdx t := fun t ↦ by
        unfold currPosFn; split_ifs with h
        · exact ((Finset.mem_filter.mp h).2).symm
        · rfl
      have hn : ∀ t, currNodeFn paths x_a target done₀ t = x_a.currentNode paths t := fun t ↦ by
        simp only [currNodeFn, hpos t, SystemState.currentNode_def]
      rw [hn i, hn j] at hnode
      rw [hn i] at hnt
      exact hx_a.valid.slots_disjoint i j hij (hx_a.all_atNode i) (hx_a.all_atNode j) hnode hnt
    not_full := fun n hnt _ ↦ by
      obtain ⟨l, hl, hfree⟩ := hx_a.free_slot n hnt
      refine ⟨l, hl, fun j hj ↦ hfree j ?_⟩
      have hpos : currPosFn x_a target done₀ j = x_a.posIdx j := by
        unfold currPosFn; split_ifs with h
        · exact ((Finset.mem_filter.mp h).2).symm
        · rfl
      simpa only [currNodeFn, hpos, SystemState.currentNode_def] using hj
    full_witness := fun _ h ↦ by cases h
    rank_lt := fun i hi hlt ↦ by
      have := (Finset.mem_filter.mp hi).2; omega
    rank_inj := fun i _ hi _ hlt ↦ by
      have := (Finset.mem_filter.mp hi).2; omega
    mid_lt := fun i hi hlt ↦ by
      have := (Finset.mem_filter.mp hi).2; omega
    mid_vs_init := fun i hi hlt ↦ by
      have := (Finset.mem_filter.mp hi).2; omega
    mid_vs_end := fun i hi hlt ↦ by
      have := (Finset.mem_filter.mp hi).2; omega
    end_lt := fun i hi hlt ↦ by
      have := (Finset.mem_filter.mp hi).2; omega
    end_eq_curr := fun i hi hlt ↦ by
      have := (Finset.mem_filter.mp hi).2; omega
    end_vs_init := fun i hi hlt ↦ by
      have := (Finset.mem_filter.mp hi).2; omega
    end_vs_end := fun i hi hlt ↦ by
      have := (Finset.mem_filter.mp hi).2; omega
    undone_slot := fun _ _ ↦ rfl
    stat_slot := fun _ _ ↦ rfl
    states_nonempty := List.cons_ne_nil _ _
    states_head := rfl
    states_valid := fun s hs ↦ by
      simp only [List.mem_singleton] at hs; subst hs
      exact ⟨hx_a.valid, hx_a.all_atNode⟩
    states_last := fun s hs ↦ by
      simp only [List.getLast?_singleton, Option.some.injEq] at hs; subst hs
      refine ⟨fun j ↦ ?_, fun _ ↦ rfl⟩
      unfold currPosFn; split_ifs with h
      · exact (Finset.mem_filter.mp h).2
      · rfl
    states_step := fun k hk ↦ by simp at hk
  }
  exact go done₀ x_a.slot none (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) [x_a] hinv₀

/-- **Proposition 1** (``): from any safe state `x_a` and any
non-regressive safe target state `x_b`, Algorithm 1 produces a nonempty sequence of valid states
starting at `x_a`, advancing one train per step to its target position, and ending in a safe
state with the same node positions as `x_b`. -/
theorem exists_valid_sequence_safe_to_safe {I N E : Type*} [Finite I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x_a x_b : SystemState I}
    (hx_a : IsSafeState paths x_a) (hx_b : IsSafeState paths x_b)
    (hnonreg : NonRegressiveState x_a x_b) :
    ∃ states : List (SystemState I),
      states ≠ [] ∧ states.head? = some x_a ∧
      (∀ s ∈ states, IsValidState paths s ∧ ∀ i, s.atNode i = true) ∧
      (∀ k (hk : k + 1 < states.length),
        let s₁ := states[k]'(Nat.lt_of_succ_lt hk)
        let s₂ := states[k + 1]'hk
        ∃ i, s₁.posIdx i < s₂.posIdx i ∧ s₂.posIdx i = x_b.posIdx i ∧
          ∀ j ≠ i, s₂.posIdx j = s₁.posIdx j ∧ s₂.slot j = s₁.slot j) ∧
      ∃ x_end, states.getLast? = some x_end ∧ IsSafeState paths x_end ∧
        ∀ i, x_end.posIdx i = x_b.posIdx i := by
  classical
  let _instF : Fintype I := Fintype.ofFinite I
  have htarg : ∀ i, x_a.posIdx i ≤ x_b.posIdx i ∧ x_b.posIdx i ≤ paths.len i := fun i ↦
    ⟨(hnonreg i).1, hx_b.valid.posIdx_le i⟩
  have hcap : ∀ n, net.isTerminal n = false →
      (Finset.univ.filter (fun i ↦ paths.nodeAt i (x_b.posIdx i) = n)).card <
        net.slotCount n := fun n hn ↦ by
    have hlt := hx_b.card_lt_slotCount hn
    refine lt_of_eq_of_lt (congrArg Finset.card ?_) hlt
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  obtain ⟨res⟩ := runAlg1 paths hx_a htarg hcap
  have hlast := List.getLast?_eq_some_getLast res.states_nonempty
  obtain ⟨hlast_safe, hlast_pos⟩ := res.states_last_safe _ hlast
  exact ⟨res.states, res.states_nonempty, res.states_head, res.states_valid, res.states_step,
    res.states.getLast res.states_nonempty, hlast, hlast_safe, hlast_pos⟩

/-- **Constructive Safe-to-Safe MILP Feasibility**: given a safe state `x_a` and any safe horizon
`f` for `x_a`, there exists a feasible schedule for `\mathcal{P}(x_a, f)`. -/
theorem exists_schedule_safe_to_safe {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x_a : SystemState I} (hx_a : IsSafeState paths x_a)
    {f : I → ℕ} (hf : IsSafeHorizon paths x_a f) :
    IsFeasible paths x_a f := by
  classical
  let target : I → ℕ := fun i ↦ x_a.posIdx i + f i
  have htarg : ∀ i, x_a.posIdx i ≤ target i ∧ target i ≤ paths.len i := fun i ↦ by
    have h1 := (hf.horizon_valid i).1
    have h2 := hx_a.valid.posIdx_le i
    rw [remLen_def] at h1
    dsimp [target]
    omega
  have hcap : ∀ n, net.isTerminal n = false →
      (Finset.univ.filter (fun i ↦ paths.nodeAt i (target i) = n)).card < net.slotCount n :=
    fun n hn ↦ hf.terminal_cap n hn
  obtain ⟨res⟩ := runAlg1 paths hx_a htarg hcap
  let tripDur : I → ℝ := fun i ↦
    ∑ k ∈ Finset.range (f i),
      if hk : x_a.posIdx i + k < paths.len i then stageTravelTime paths x_a i k hk else 0
  have htripDur_nonneg : ∀ i, 0 ≤ tripDur i := fun i ↦
    Finset.sum_nonneg fun k _ ↦ by
      split_ifs with hk
      · exact (stageTravelTime_pos hx_a.valid hk).le
      · exact le_rfl
  let B : ℝ := 1 + ∑ i : I, tripDur i
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ i : I, tripDur i := Finset.sum_nonneg fun i _ ↦ htripDur_nonneg i
    linarith
  have htrip_lt_B : ∀ i, tripDur i < B := fun i ↦ by
    have hle : tripDur i ≤ ∑ j : I, tripDur j :=
      Finset.single_le_sum (fun j _ ↦ htripDur_nonneg j) (Finset.mem_univ i)
    linarith
  let prefixDur : I → ℕ → ℝ := fun i k ↦
    ∑ r ∈ Finset.range k,
      if hr : x_a.posIdx i + r < paths.len i then stageTravelTime paths x_a i r hr else 0
  have hprefix_nonneg : ∀ i k, 0 ≤ prefixDur i k := fun i k ↦
    Finset.sum_nonneg fun r _ ↦ by
      split_ifs with hr
      · exact (stageTravelTime_pos hx_a.valid hr).le
      · exact le_rfl
  have hprefix_succ : ∀ i k (hk : x_a.posIdx i + k < paths.len i),
      prefixDur i (k + 1) = prefixDur i k + stageTravelTime paths x_a i k hk := fun i k hk ↦ by
    simp [prefixDur, Finset.sum_range_succ, hk]
  have hprefix_le_trip : ∀ i k, k ≤ f i → prefixDur i k ≤ tripDur i := fun i k hk ↦ by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    intro r _ _
    split_ifs with hr
    · exact (stageTravelTime_pos hx_a.valid hr).le
    · exact le_rfl
  let slotOfTrainNode : I → N → ℕ := fun i n ↦
    if x_a.currentNode paths i = n then x_a.slot i
    else if paths.nodeAt i (target i) = n then res.endSlot i
    else
      if hex : ∃ k, 0 < k ∧ k < f i ∧ paths.nodeAt i (x_a.posIdx i + k) = n then
        res.midSlot i (x_a.posIdx i + Classical.choose hex)
      else 0
  let sol : Schedule I N E := {
    y := fun i k ↦ (res.rank i : ℝ) * B + prefixDur i k
    zEdge := fun i j _ ↦ decide (res.rank i < res.rank j)
    zNode := fun i j n ↦
      if x_a.currentNode paths i = n then true
      else if x_a.currentNode paths j = n then false
      else decide (res.rank i < res.rank j)
    zSlot := fun i n l ↦ decide (l = slotOfTrainNode i n)
  }
  let M : ℝ := ((Fintype.card I : ℝ) + 1) * B + B
  have hM_nonneg : 0 ≤ M := by positivity
  have hy_nonneg : ∀ i k, 0 ≤ sol.y i k := fun i k ↦ by
    dsimp [sol]
    have h1 : 0 ≤ (res.rank i : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB_pos.le
    linarith [hprefix_nonneg i k]
  have hy_bound : ∀ i k (hk : x_a.posIdx i + k < paths.len i),
      k < f i → sol.y i k + stageTravelTime paths x_a i k hk ≤ M := fun i k hk hkf ↦ by
    have hrank_lt : (res.rank i : ℝ) < (Fintype.card I : ℝ) := by
      have : x_a.posIdx i < target i := by dsimp [target]; omega
      exact_mod_cast res.rank_lt_card i this
    have hnext : prefixDur i k + stageTravelTime paths x_a i k hk = prefixDur i (k + 1) :=
      (hprefix_succ i k hk).symm
    have hle_trip : prefixDur i (k + 1) ≤ tripDur i := hprefix_le_trip i (k + 1) hkf
    dsimp [sol, M]
    nlinarith [htrip_lt_B i]
  have hslot_val_0 : ∀ i, slotOfTrainNode i (x_a.currentNode paths i) = x_a.slot i := fun i ↦ by
    simp [slotOfTrainNode]
  have hslot_val_mid : ∀ i k, 0 < k → k < f i →
      slotOfTrainNode i (paths.nodeAt i (x_a.posIdx i + k)) =
        res.midSlot i (x_a.posIdx i + k) := fun i k hk0 hkf ↦ by
    set n := paths.nodeAt i (x_a.posIdx i + k)
    have hle : target i ≤ paths.len i := (htarg i).2
    have hle' : x_a.posIdx i + f i ≤ paths.len i := hle
    have hk_le : x_a.posIdx i + k ≤ paths.len i := by omega
    have hne0 : x_a.currentNode paths i ≠ n := by
      intro heq
      have := paths.nodeAt_inj (hx_a.valid.posIdx_le i) hk_le heq
      omega
    have hnef : paths.nodeAt i (target i) ≠ n := by
      intro heq
      have := paths.nodeAt_inj hle hk_le heq
      dsimp [target] at this
      omega
    have hex : ∃ k', 0 < k' ∧ k' < f i ∧ paths.nodeAt i (x_a.posIdx i + k') = n :=
      ⟨k, hk0, hkf, rfl⟩
    have hchoose : Classical.choose hex = k := by
      have hc := Classical.choose_spec hex
      have hc_le : x_a.posIdx i + Classical.choose hex ≤ paths.len i := by
        have := hc.2.1; omega
      have := paths.nodeAt_inj hc_le hk_le hc.2.2
      omega
    simp only [slotOfTrainNode, hne0, ↓reduceIte, hnef, hex, ↓reduceDIte, hchoose]
  have hslot_val_end : ∀ i, 0 < f i →
      slotOfTrainNode i (paths.nodeAt i (target i)) = res.endSlot i := fun i hf0 ↦ by
    set n := paths.nodeAt i (target i)
    have hle : target i ≤ paths.len i := (htarg i).2
    have hle' : x_a.posIdx i + f i ≤ paths.len i := hle
    have hne0 : x_a.currentNode paths i ≠ n := by
      intro heq
      have := paths.nodeAt_inj (hx_a.valid.posIdx_le i) hle heq
      dsimp [target] at this
      omega
    have hnn : paths.nodeAt i (target i) = n := rfl
    simp only [slotOfTrainNode, hne0, ↓reduceIte, hnn]
  have hslot_lt_horizon : ∀ i k, k ≤ f i →
      net.isTerminal (paths.nodeAt i (x_a.posIdx i + k)) = false →
      slotOfTrainNode i (paths.nodeAt i (x_a.posIdx i + k)) <
        net.slotCount (paths.nodeAt i (x_a.posIdx i + k)) := fun i k hk hnt ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h0 : paths.nodeAt i (x_a.posIdx i + 0) = x_a.currentNode paths i := by
        simp only [Nat.add_zero, SystemState.currentNode_def]
      rw [h0] at hnt ⊢
      rw [hslot_val_0]
      exact (hx_a.valid.atNode_spec i (hx_a.all_atNode i)).2 hnt
    · rcases lt_or_eq_of_le hk with hk_lt | rfl
      · rw [hslot_val_mid i k hk_pos hk_lt]
        exact res.mid_lt i (by dsimp [target]; omega) (x_a.posIdx i + k)
          (by omega) (by dsimp [target]; omega) hnt
      · change slotOfTrainNode i (paths.nodeAt i (target i)) <
          net.slotCount (paths.nodeAt i (target i))
        rw [hslot_val_end i hk_pos]
        exact res.end_lt i (by dsimp [target]; omega) hnt
  have horder_lt : ∀ i j, res.rank i < res.rank j →
      ∀ ki (hki : ki < f i) kj (hkj : kj < f j)
        (hki' : x_a.posIdx i + ki < paths.len i),
      sol.y i ki + stageTravelTime paths x_a i ki hki' ≤ sol.y j kj := by
    intro i j hrank ki hki kj hkj hki'
    have h1 : prefixDur i ki + stageTravelTime paths x_a i ki hki' = prefixDur i (ki + 1) :=
      (hprefix_succ i ki hki').symm
    have h2 : prefixDur i (ki + 1) ≤ tripDur i := hprefix_le_trip i (ki + 1) hki
    have h3 : (res.rank i + 1 : ℝ) ≤ (res.rank j : ℝ) := by exact_mod_cast hrank
    have h4 : (res.rank i : ℝ) * B + B ≤ (res.rank j : ℝ) * B := by nlinarith
    have h5 : 0 ≤ prefixDur j kj := hprefix_nonneg j kj
    dsimp [sol]
    linarith [htrip_lt_B i]
  have hnode_lt : ∀ i j, res.rank i < res.rank j →
      ∀ ki (hki : ki < f i) kj (hkj : 0 < kj),
      sol.y i ki ≤ sol.y j (kj - 1) := by
    intro i j hrank ki hki kj _
    have h2 : prefixDur i ki ≤ tripDur i := hprefix_le_trip i ki hki.le
    have h3 : (res.rank i + 1 : ℝ) ≤ (res.rank j : ℝ) := by exact_mod_cast hrank
    have h4 : (res.rank i : ℝ) * B + B ≤ (res.rank j : ℝ) * B := by nlinarith
    have h5 : 0 ≤ prefixDur j (kj - 1) := hprefix_nonneg j (kj - 1)
    dsimp [sol]
    linarith [htrip_lt_B i]
  refine ⟨M, sol, isFeasibleSchedule_of_bigM_bound hf.horizon_valid
    (fun i k _ ↦ hy_nonneg i k)
    (fun i hi ↦ by exfalso; rw [hx_a.all_atNode i] at hi; cases hi)
    (fun i k hk ↦ by
      have hlt : x_a.posIdx i + k < paths.len i := by
        have := (hf.horizon_valid i).1; rw [remLen_def] at this; omega
      dsimp [sol]
      rw [hprefix_succ i k hlt]
      linarith)
    (fun i j hij ki hki kj hkj e _ ↦ by
      have hki' : x_a.posIdx i + ki < paths.len i := by
        have := (hf.horizon_valid i).1; rw [remLen_def] at this; omega
      have hkj' : x_a.posIdx j + kj < paths.len j := by
        have := (hf.horizon_valid j).1; rw [remLen_def] at this; omega
      have hrank_ne : res.rank i ≠ res.rank j :=
        res.rank_inj i j (by dsimp [target]; omega) (by dsimp [target]; omega) hij.ne
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_, hy_bound j kj hkj' hkj, hy_bound i ki hki' hki⟩
      · have hlt : res.rank i < res.rank j := by simpa [sol] using hz
        exact horder_lt i j hlt ki hki kj hkj hki'
      · have hge : ¬ res.rank i < res.rank j := by simpa [sol] using hz
        have hlt : res.rank j < res.rank i := by omega
        exact horder_lt j i hlt kj hkj ki hki hkj')
    (fun i j _ hi ↦ by exfalso; rw [hx_a.all_atNode i] at hi; cases hi)
    (fun i j _ hj ↦ by exfalso; rw [hx_a.all_atNode j] at hj; cases hj)
    (fun i k hk hnt ↦ by
      refine ⟨slotOfTrainNode i (paths.nodeAt i (x_a.posIdx i + k)),
        ⟨hslot_lt_horizon i k hk hnt, by simp [sol]⟩,
        fun l hl ↦ by simpa [sol] using hl.2⟩)
    (fun i _ hnt ↦ by
      simp only [sol, decide_eq_true_eq]
      exact (hslot_val_0 i).symm)
    (fun i j _ _ _ kj _ _ hnode ↦ by
      simp [sol])
    (fun i j _ _ _ ki hki_pos hki_le hnode ↦ by
      have hne : x_a.currentNode paths i ≠ x_a.currentNode paths j := by
        intro heq
        have h1 : paths.nodeAt i (x_a.posIdx i) = paths.nodeAt i (x_a.posIdx i + ki) :=
          heq.trans hnode.symm
        have hle : x_a.posIdx i + ki ≤ paths.len i := by
          have hrem := (hf.horizon_valid i).1
          have := hx_a.valid.posIdx_le i
          rw [remLen_def] at hrem; omega
        have := paths.nodeAt_inj (hx_a.valid.posIdx_le i) hle h1
        omega
      simp only [sol, hne, ↓reduceIte])
    (fun i j hij ki hki_pos hki kj hkj_pos hkj hnode hnt l hl ↦ by
      set n := paths.nodeAt i (x_a.posIdx i + ki)
      have hni0 : x_a.currentNode paths i ≠ n := by
        intro heq
        have hle : x_a.posIdx i + ki ≤ paths.len i := by
          have hrem := (hf.horizon_valid i).1
          have := hx_a.valid.posIdx_le i
          rw [remLen_def] at hrem; omega
        have := paths.nodeAt_inj (hx_a.valid.posIdx_le i) hle heq
        omega
      have hnj0 : x_a.currentNode paths j ≠ n := by
        intro heq
        have hle : x_a.posIdx j + kj ≤ paths.len j := by
          have hrem := (hf.horizon_valid j).1
          have := hx_a.valid.posIdx_le j
          rw [remLen_def] at hrem; omega
        have := paths.nodeAt_inj (hx_a.valid.posIdx_le j) hle (heq.trans hnode.symm)
        omega
      have hni0' : paths.nodeAt i (x_a.posIdx i) ≠ n := hni0
      have hnj0' : paths.nodeAt j (x_a.posIdx j) ≠ n := hnj0
      have hki' : x_a.posIdx i + ki < paths.len i := by
        have hrem := (hf.horizon_valid i).1
        have := hx_a.valid.posIdx_le i
        rw [remLen_def] at hrem; omega
      have hkj' : x_a.posIdx j + kj < paths.len j := by
        have hrem := (hf.horizon_valid j).1
        have := hx_a.valid.posIdx_le j
        rw [remLen_def] at hrem; omega
      refine ⟨fun _ _ ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩, ?_, ?_⟩
      · have hlt : res.rank i < res.rank j := by
          simpa [sol, SystemState.currentNode_def, hni0', hnj0'] using hz
        exact hnode_lt i j hlt ki hki kj hkj_pos
      · have hge : ¬ res.rank i < res.rank j := by
          simpa [sol, SystemState.currentNode_def, hni0', hnj0'] using hz
        have hrank_ne : res.rank i ≠ res.rank j :=
          res.rank_inj i j (by dsimp [target]; omega) (by dsimp [target]; omega) hij.ne
        have hlt : res.rank j < res.rank i := by omega
        exact hnode_lt j i hlt kj hkj ki hki_pos
      · linarith [hy_bound i ki hki' hki, stageTravelTime_pos hx_a.valid hki']
      · linarith [hy_bound j kj hkj' hkj, stageTravelTime_pos hx_a.valid hkj'])
    hM_nonneg
    (fun i j hij _ hnt kj hkj_pos hkj hnode l hl hzi hzj ↦ by
      set n := x_a.currentNode paths i
      have hslot_i : l = x_a.slot i := by
        have this := hzi
        simp only [sol, decide_eq_true_eq] at this
        rwa [hslot_val_0 i] at this
      have hslot_j : l = res.midSlot j (x_a.posIdx j + kj) := by
        have := hzj; simp only [sol, decide_eq_true_eq] at this
        rwa [← hnode, hslot_val_mid j kj hkj_pos hkj] at this
      have hne_end : x_a.posIdx i = target i ∨ res.rank j < res.rank i → False := fun hbad ↦ by
        rcases hbad with heq | hlt
        · exact res.mid_vs_init j (by dsimp [target]; omega) (x_a.posIdx j + kj)
            (by omega) (by dsimp [target]; omega) (by rwa [hnode]) i
            (Or.inl heq) hnode.symm (hslot_j.symm.trans hslot_i)
        · exact res.mid_vs_init j (by dsimp [target]; omega) (x_a.posIdx j + kj)
            (by omega) (by dsimp [target]; omega) (by rwa [hnode]) i
            (Or.inr hlt) hnode.symm (hslot_j.symm.trans hslot_i)
      have hfi_pos : 0 < f i := by
        by_contra h0
        have heq : x_a.posIdx i = target i := by dsimp [target]; omega
        exact hne_end (Or.inl heq)
      have hrank_ne : res.rank i ≠ res.rank j :=
        res.rank_inj i j (by dsimp [target]; omega) (by dsimp [target]; omega) hij.ne
      have hlt : res.rank i < res.rank j := by
        by_contra hge
        have : res.rank j < res.rank i := by omega
        exact hne_end (Or.inr this)
      exact ⟨hfi_pos, hnode_lt i j hlt 0 hfi_pos kj hkj_pos⟩)
    (fun i j hij _ hnt ki hki_pos hki hnode l hl hzi hzj ↦ by
      set n := x_a.currentNode paths j
      have hslot_j : l = x_a.slot j := by
        have this := hzj
        simp only [sol, decide_eq_true_eq] at this
        rwa [hslot_val_0 j] at this
      have hslot_i : l = res.midSlot i (x_a.posIdx i + ki) := by
        have := hzi; simp only [sol, decide_eq_true_eq] at this
        rwa [← hnode, hslot_val_mid i ki hki_pos hki] at this
      have hne_end : x_a.posIdx j = target j ∨ res.rank i < res.rank j → False := fun hbad ↦ by
        rcases hbad with heq | hlt
        · exact res.mid_vs_init i (by dsimp [target]; omega) (x_a.posIdx i + ki)
            (by omega) (by dsimp [target]; omega) (by rwa [hnode]) j
            (Or.inl heq) hnode.symm (hslot_i.symm.trans hslot_j)
        · exact res.mid_vs_init i (by dsimp [target]; omega) (x_a.posIdx i + ki)
            (by omega) (by dsimp [target]; omega) (by rwa [hnode]) j
            (Or.inr hlt) hnode.symm (hslot_i.symm.trans hslot_j)
      have hfj_pos : 0 < f j := by
        by_contra h0
        have heq : x_a.posIdx j = target j := by dsimp [target]; omega
        exact hne_end (Or.inl heq)
      have hrank_ne : res.rank i ≠ res.rank j :=
        res.rank_inj i j (by dsimp [target]; omega) (by dsimp [target]; omega) hij.ne
      have hlt : res.rank j < res.rank i := by
        by_contra hge
        have : res.rank i < res.rank j := by omega
        exact hne_end (Or.inr this)
      exact ⟨hfj_pos, hnode_lt j i hlt 0 hfj_pos ki hki_pos⟩)
    (fun i j hij hfi hnt kj hkj hnode l hl hzi hzj ↦ by
      set n := paths.nodeAt i (x_a.posIdx i + f i)
      have hni0 : x_a.currentNode paths i ≠ n := by
        intro heq
        have hle : target i ≤ paths.len i := (htarg i).2
        have := paths.nodeAt_inj (hx_a.valid.posIdx_le i) hle heq
        dsimp [target] at this; omega
      have hslot_i : l = res.endSlot i := by
        have := hzi; simp only [sol, decide_eq_true_eq] at this
        change l = slotOfTrainNode i (paths.nodeAt i (target i)) at this
        rwa [hslot_val_end i hfi] at this
      rcases Nat.eq_zero_or_pos kj with rfl | hkj_pos
      · have hj0 : x_a.currentNode paths j = n := by
          simpa [SystemState.currentNode_def] using hnode
        have hslot_j : l = x_a.slot j := by
          have := hzj; simp only [sol, decide_eq_true_eq] at this
          rwa [← hj0, hslot_val_0 j] at this
        have hne_end : x_a.posIdx j = target j ∨ res.rank i < res.rank j → False := fun hbad ↦
          res.end_vs_init i (by dsimp [target]; omega) hnt j hbad hj0 (hslot_i.symm.trans hslot_j)
        have hfj_pos : 0 < f j := by
          by_contra h0; exact hne_end (Or.inl (by dsimp [target]; omega))
        have hrank_ne : res.rank i ≠ res.rank j :=
          res.rank_inj i j (by dsimp [target]; omega) (by dsimp [target]; omega) hij.ne
        have hlt : res.rank j < res.rank i := by
          by_contra hge; exact hne_end (Or.inr (by omega))
        refine ⟨?_, ?_⟩
        · simp only [sol, hni0, hj0, ↓reduceIte]
        · exact hnode_lt j i hlt 0 hkj (f i) hfi
      · have hnj0 : x_a.currentNode paths j ≠ n := by
          intro heq
          have hle : x_a.posIdx j + kj ≤ paths.len j := by
            have hrem := (hf.horizon_valid j).1
            have := hx_a.valid.posIdx_le j
            rw [remLen_def] at hrem; omega
          have := paths.nodeAt_inj (hx_a.valid.posIdx_le j) hle (heq.trans hnode.symm)
          omega
        have hslot_j : l = res.midSlot j (x_a.posIdx j + kj) := by
          have := hzj; simp only [sol, decide_eq_true_eq] at this
          rwa [← hnode, hslot_val_mid j kj hkj_pos hkj] at this
        have hrank_ne : res.rank i ≠ res.rank j :=
          res.rank_inj i j (by dsimp [target]; omega) (by dsimp [target]; omega) hij.ne
        have hlt : res.rank j < res.rank i := by
          by_contra hge
          have hlt' : res.rank i < res.rank j := by omega
          exact res.mid_vs_end j (by dsimp [target]; omega) (x_a.posIdx j + kj)
            (by omega) (by dsimp [target]; omega) (by rwa [hnode]) i
            (by dsimp [target]; omega) hlt' hnode.symm (hslot_j.symm.trans hslot_i)
        refine ⟨?_, ?_⟩
        · simp only [sol, hni0, hnj0, ↓reduceIte, decide_eq_false_iff_not]
          omega
        · exact hnode_lt j i hlt kj hkj (f i) hfi)
    (fun i j hij hfj hnt ki hki hnode l hl hzi hzj ↦ by
      set n := paths.nodeAt j (x_a.posIdx j + f j)
      have hnj0 : x_a.currentNode paths j ≠ n := by
        intro heq
        have hle : target j ≤ paths.len j := (htarg j).2
        have := paths.nodeAt_inj (hx_a.valid.posIdx_le j) hle heq
        dsimp [target] at this; omega
      have hslot_j : l = res.endSlot j := by
        have := hzj; simp only [sol, decide_eq_true_eq] at this
        change l = slotOfTrainNode j (paths.nodeAt j (target j)) at this
        rwa [hslot_val_end j hfj] at this
      rcases Nat.eq_zero_or_pos ki with rfl | hki_pos
      · have hi0 : x_a.currentNode paths i = n := by
          simpa [SystemState.currentNode_def] using hnode
        have hslot_i : l = x_a.slot i := by
          have := hzi; simp only [sol, decide_eq_true_eq] at this
          rwa [← hi0, hslot_val_0 i] at this
        have hne_end : x_a.posIdx i = target i ∨ res.rank j < res.rank i → False := fun hbad ↦
          res.end_vs_init j (by dsimp [target]; omega) hnt i hbad hi0 (hslot_j.symm.trans hslot_i)
        have hfi_pos : 0 < f i := by
          by_contra h0; exact hne_end (Or.inl (by dsimp [target]; omega))
        have hrank_ne : res.rank i ≠ res.rank j :=
          res.rank_inj i j (by dsimp [target]; omega) (by dsimp [target]; omega) hij.ne
        have hlt : res.rank i < res.rank j := by
          by_contra hge; exact hne_end (Or.inr (by omega))
        refine ⟨?_, ?_⟩
        · simp only [sol, hi0, ↓reduceIte]
        · exact hnode_lt i j hlt 0 hki (f j) hfj
      · have hni0 : x_a.currentNode paths i ≠ n := by
          intro heq
          have hle : x_a.posIdx i + ki ≤ paths.len i := by
            have hrem := (hf.horizon_valid i).1
            have := hx_a.valid.posIdx_le i
            rw [remLen_def] at hrem; omega
          have := paths.nodeAt_inj (hx_a.valid.posIdx_le i) hle (heq.trans hnode.symm)
          omega
        have hslot_i : l = res.midSlot i (x_a.posIdx i + ki) := by
          have := hzi; simp only [sol, decide_eq_true_eq] at this
          rwa [← hnode, hslot_val_mid i ki hki_pos hki] at this
        have hrank_ne : res.rank i ≠ res.rank j :=
          res.rank_inj i j (by dsimp [target]; omega) (by dsimp [target]; omega) hij.ne
        have hlt : res.rank i < res.rank j := by
          by_contra hge
          have hlt' : res.rank j < res.rank i := by omega
          exact res.mid_vs_end i (by dsimp [target]; omega) (x_a.posIdx i + ki)
            (by omega) (by dsimp [target]; omega) (by rwa [hnode]) j
            (by dsimp [target]; omega) hlt' hnode.symm (hslot_i.symm.trans hslot_j)
        refine ⟨?_, ?_⟩
        · simp only [sol, hni0, hnj0, ↓reduceIte, decide_eq_true_eq]
          exact hlt
        · exact hnode_lt i j hlt ki hki (f j) hfj)
    (fun i j hij hnode hnt l hl ⟨hzi, hzj⟩ ↦ by
      set n := paths.nodeAt i (x_a.posIdx i + f i)
      rcases Nat.eq_zero_or_pos (f i) with hfi0 | hfi_pos
      · have hi0 : x_a.currentNode paths i = n := by
          simp [SystemState.currentNode_def, n, hfi0]
        have hslot_i : l = x_a.slot i := by
          have := hzi; simp only [sol, decide_eq_true_eq] at this
          rwa [← hi0, hslot_val_0 i] at this
        rcases Nat.eq_zero_or_pos (f j) with hfj0 | hfj_pos
        · have hj0 : x_a.currentNode paths j = n := by
            simpa [SystemState.currentNode_def, hfj0] using hnode
          have hslot_j : l = x_a.slot j := by
            have := hzj; simp only [sol, decide_eq_true_eq] at this
            rwa [← hj0, hslot_val_0 j] at this
          exact hx_a.valid.slots_disjoint i j hij.ne (hx_a.all_atNode i) (hx_a.all_atNode j)
            (hi0.trans hj0.symm) (by rw [hi0]; exact hnt) (hslot_i.symm.trans hslot_j)
        · have hslot_j : l = res.endSlot j := by
            have := hzj; simp only [sol, decide_eq_true_eq] at this
            rw [← hnode] at this
            change l = slotOfTrainNode j (paths.nodeAt j (target j)) at this
            rwa [hslot_val_end j hfj_pos] at this
          exact res.end_vs_init j (by dsimp [target]; omega) (by rwa [← hnode] at hnt) i
            (Or.inl (by dsimp [target]; omega)) (hi0.trans hnode.symm) (hslot_j.symm.trans hslot_i)
      · have hslot_i : l = res.endSlot i := by
          have := hzi; simp only [sol, decide_eq_true_eq] at this
          change l = slotOfTrainNode i (paths.nodeAt i (target i)) at this
          rwa [hslot_val_end i hfi_pos] at this
        rcases Nat.eq_zero_or_pos (f j) with hfj0 | hfj_pos
        · have hj0 : x_a.currentNode paths j = n := by
            simpa only [SystemState.currentNode_def, hfj0, Nat.add_zero] using hnode
          have hslot_j : l = x_a.slot j := by
            have := hzj; simp only [sol, decide_eq_true_eq] at this
            rwa [← hj0, hslot_val_0 j] at this
          exact res.end_vs_init i (by dsimp [target]; omega) hnt j
            (Or.inl (by dsimp [target]; omega)) hj0 (hslot_i.symm.trans hslot_j)
        · have hslot_j : l = res.endSlot j := by
            have := hzj; simp only [sol, decide_eq_true_eq] at this
            rw [← hnode] at this
            change l = slotOfTrainNode j (paths.nodeAt j (target j)) at this
            rwa [hslot_val_end j hfj_pos] at this
          have hrank_ne : res.rank i ≠ res.rank j :=
            res.rank_inj i j (by dsimp [target]; omega) (by dsimp [target]; omega) hij.ne
          rcases lt_or_gt_of_ne hrank_ne with hlt | hlt
          · exact res.end_vs_end j (by dsimp [target]; omega) (by rwa [← hnode] at hnt) i
              (by dsimp [target]; omega) hlt hnode.symm (hslot_j.symm.trans hslot_i)
          · exact res.end_vs_end i (by dsimp [target]; omega) hnt j
              (by dsimp [target]; omega) hlt hnode (hslot_i.symm.trans hslot_j))⟩

end Algorithm1

end Papers.arxiv_2105_03924

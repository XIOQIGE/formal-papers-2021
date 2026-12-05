module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Konda, David Grimsman, Jason Marden,
   "Execution Order Matters in Greedy Algorithms with Limited Information", arXiv:2111.09154,
   https://arxiv.org/abs/2111.09154. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2111_09154.BestOrdering

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain

/-!
# Distributed Near-Optimal Ordering Algorithm (`arXiv:2111.09154`, Algorithm 1 & Proposition 1)

Faithful formalization of Algorithm 1 (`alg:distopt`, `main.tex:237-265`) and proof of
Proposition 1 (`eq:algtime`, `main.tex:224-235`), establishing:

## Main definitions

- `Papers.arxiv_2111_09154.NeighborPicker`: deterministic unvisited-neighbor selection rule for
  Algorithm 1 (`main.tex:256`).
- `Papers.arxiv_2111_09154.DistAlgState`: per-agent state (`done`, `order`, `parent`, `actions`)
  and communication time `time` of Algorithm 1 (`main.tex:215-220,237-265`).
- `Papers.arxiv_2111_09154.algStart`, `Papers.arxiv_2111_09154.algStep`,
  `Papers.arxiv_2111_09154.algRun`, `Papers.arxiv_2111_09154.algTime`: executable model of the
  `init` and `message` procedures of Algorithm 1.
- `Papers.arxiv_2111_09154.algOrdering`: the bijection `V ≃ Fin (Fintype.card V)` assigned by
  Algorithm 1 on any connected graph.

## Main results

- `Papers.arxiv_2111_09154.algRun_halted`: Algorithm 1 terminates within `2n - 2` steps.
- `Papers.arxiv_2111_09154.algTime_eq_two_mul_sub_two`: for every connected graph `G`, seed
  `v_seed`, and neighbor picker, `T_alg(G, v_seed) = 2n - 2` (`main.tex:228,232`).
- `Papers.arxiv_2111_09154.prop_alg_time`: **Proposition 1** (`eq:algtime`, `main.tex:224-230`),
  `max_{G, v_seed} T_alg(G, v_seed) = 2n - 2`.
- `Papers.arxiv_2111_09154.algRun_isGreedyProfile`: the final action profile produced by
  Algorithm 1 satisfies the sequential greedy rule `IsGreedyProfile` (Eq. `eq:choice_gre`,
  `main.tex:249-250`).
- `Papers.arxiv_2111_09154.commTime_algOrdering_le`: the ordering produced by Algorithm 1 has
  greedy communication time `T(G, π_alg) ≤ 2n - 2` (`main.tex:235`).
-/

public section

namespace Papers.arxiv_2111_09154

open SimpleGraph

/-! ### Algorithm 1 State Machine (`alg:distopt`, `main.tex:237-265`) -/

section AlgorithmDef

variable {V : Type*} {A : V → Type*}

/-- A deterministic rule selecting an unvisited neighbor `w` of `v` in `G` whenever one exists
(Algorithm 1, `main.tex:256`). -/
abbrev NeighborPicker (G : SimpleGraph V) :=
  ∀ (v : V) (done : Finset V), (∃ w : V, G.Adj v w ∧ w ∉ done) → {w : V // G.Adj v w ∧ w ∉ done}

/-- Canonical classical neighbor picker for any graph `G`. -/
noncomputable def defaultNeighborPicker (G : SimpleGraph V) : NeighborPicker G :=
  fun _ _ h ↦ ⟨Classical.choose h, Classical.choose_spec h⟩

/-- Global network state during execution of Algorithm 1 (`main.tex:215-220,237-265`). -/
structure DistAlgState (V : Type*) (A : V → Type*) where
  /-- Current active vertex executing `message`. -/
  cur : V
  /-- Vertices labeled `done`. -/
  done : Finset V
  /-- `v.order`: 1-indexed order assigned to each visited vertex (`1 .. n`). -/
  order : V → Option ℕ
  /-- `v.parent`: DFS parent vertex (`none` for `v_seed` and unvisited vertices). -/
  parent : V → Option V
  /-- `v.actions`: action profile known to each vertex. -/
  actions : V → (∀ u : V, A u)
  /-- Action profile `α` carried by the current `message` call. -/
  curActions : ∀ u : V, A u
  /-- Total communication time `t` (number of `message` hops taken so far). -/
  time : ℕ

/-- Procedure `init(v, v_par, α, i)` of Algorithm 1 (`main.tex:246-252`). -/
noncomputable def algInit [DecidableEq V]
    (greedyChoice : ∀ (v : V), (∀ u : V, A u) → A v)
    (s : DistAlgState V A) (v : V) (vPar : Option V) (α : ∀ u : V, A u) (i : ℕ) :
    DistAlgState V A :=
  let α' : ∀ u : V, A u := Function.update α v (greedyChoice v α)
  { cur := v
    done := insert v s.done
    order := Function.update s.order v (some i)
    parent := Function.update s.parent v vPar
    actions := Function.update s.actions v α'
    curActions := α'
    time := s.time }

/-- Initial state after `t ← 0` and `init(v_seed, ∅, ∅, 1)` (`main.tex:243-244`). -/
noncomputable def algStart [DecidableEq V]
    (vSeed : V) (nullAction : ∀ u : V, A u)
    (greedyChoice : ∀ (v : V), (∀ u : V, A u) → A v) : DistAlgState V A :=
  algInit greedyChoice
    { cur := vSeed
      done := ∅
      order := fun _ ↦ none
      parent := fun _ ↦ none
      actions := fun _ ↦ nullAction
      curActions := nullAction
      time := 0 }
    vSeed none nullAction 1

/-- Whether Algorithm 1 has reached a terminal state (no unvisited neighbor of `cur` and
`cur.parent` is empty, `main.tex:256-262`). -/
def AlgHalted (G : SimpleGraph V) (s : DistAlgState V A) : Prop :=
  (¬ ∃ w : V, G.Adj s.cur w ∧ w ∉ s.done) ∧ s.parent s.cur = none

theorem algHalted_iff (G : SimpleGraph V) (s : DistAlgState V A) :
    AlgHalted G s ↔ (¬ ∃ w : V, G.Adj s.cur w ∧ w ∉ s.done) ∧ s.parent s.cur = none :=
  Iff.rfl

/-- One step of `message(v, α)` in Algorithm 1 (`main.tex:254-263`). At a halted state this leaves
control and `time` unchanged. -/
noncomputable def algStep [DecidableEq V] (G : SimpleGraph V) (pick : NeighborPicker G)
    (greedyChoice : ∀ (v : V), (∀ u : V, A u) → A v)
    (s : DistAlgState V A) : DistAlgState V A := by
  classical
  let s1 : DistAlgState V A :=
    { s with actions := Function.update s.actions s.cur s.curActions }
  exact if h : ∃ w : V, G.Adj s1.cur w ∧ w ∉ s1.done then
    let w := (pick s1.cur s1.done h).1
    algInit greedyChoice { s1 with time := s1.time + 1 } w (some s1.cur) s1.curActions
      (s1.done.card + 1)
  else
    match s1.parent s1.cur with
    | some p =>
      { s1 with
        cur := p
        actions := Function.update s1.actions p s1.curActions
        time := s1.time + 1 }
    | none => s1

/-- Full execution of Algorithm 1 on a finite graph `G`, running `algStep` for `2 * |V|` iterations
(sufficient to reach the unique terminal state, as proved in `algRun_halted`). -/
noncomputable def algRun [Fintype V] [DecidableEq V] (G : SimpleGraph V) (vSeed : V)
    (pick : NeighborPicker G) (nullAction : ∀ u : V, A u)
    (greedyChoice : ∀ (v : V), (∀ u : V, A u) → A v) : DistAlgState V A :=
  (algStep G pick greedyChoice)^[2 * Fintype.card V] (algStart vSeed nullAction greedyChoice)

/-- Communication time `T_alg(G, v_seed)` output by Algorithm 1 (`main.tex:225,245`). -/
noncomputable def algTime [Fintype V] (G : SimpleGraph V) (vSeed : V)
    (pick : NeighborPicker G) : ℕ := by
  classical
  exact (algRun (A := fun _ ↦ Unit) G vSeed pick (fun _ ↦ ()) (fun _ _ ↦ ())).time

end AlgorithmDef

/-! ### Loop Invariants, Termination, and Exact Runtime `2n - 2` -/

section AlgorithmProofs

variable {V : Type*} {A : V → Type*}

/-- Helper Boolean predicate: whether `order v = some m` with `m < k`. -/
private def orderLt (order : V → Option ℕ) (k : ℕ) (v : V) : Bool :=
  match order v with
  | some m => decide (m < k)
  | none => false

private theorem orderLt_eq_true_iff (order : V → Option ℕ) (k : ℕ) (v : V) :
    orderLt order k v = true ↔ ∃ m, order v = some m ∧ m < k := by
  cases h : order v with
  | none => simp [orderLt, h]
  | some m => simp [orderLt, h]

private theorem walk_getVert_concat {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (h : G.Adj v w) (t : ℕ) (ht : t ≤ p.length) :
    (p.concat h).getVert t = p.getVert t := by
  induction p generalizing t with
  | nil =>
    simp only [Walk.length_nil, Nat.le_zero] at ht
    subst ht
    rfl
  | cons hadj p ih =>
    cases t with
    | zero => rfl
    | succ t =>
      exact ih h t (Nat.le_of_succ_le_succ ht)

private theorem isChain_congr_of_mem {α : Type*} {R S : α → α → Prop} {l : List α}
    (h : l.IsChain R) (hRS : ∀ a ∈ l, ∀ b ∈ l, R a b → S a b) : l.IsChain S := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b rest =>
      rw [List.isChain_cons_cons] at h ⊢
      refine ⟨hRS a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self) h.1,
        ih h.2 (fun x hx y hy ↦
          hRS x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩

/-- Data-bearing loop invariant witness maintained by Algorithm 1 at every iteration. -/
private structure AlgInv [Fintype V] [DecidableEq V] (G : SimpleGraph V) (vSeed : V)
    (W : (∀ u : V, A u) → ℝ) (nullAction : ∀ u : V, A u)
    (s : DistAlgState V A) where
  finished : Finset V
  seed_mem : vSeed ∈ s.done
  cur_mem : s.cur ∈ s.done
  fin_sub : finished ⊆ s.done
  cur_not_fin : s.cur ∉ finished
  seed_not_fin : vSeed ∉ finished
  fin_closed : ∀ u ∈ finished, ∀ w : V, G.Adj u w → w ∈ s.done
  parent_seed : s.parent vSeed = none
  parent_spec : ∀ u ∈ s.done, u ≠ vSeed →
    ∃ p ∈ s.done, s.parent u = some p ∧ G.Adj u p
  order_isSome : ∀ u : V, (s.order u).isSome ↔ u ∈ s.done
  order_range : ∀ u k, s.order u = some k → 1 ≤ k ∧ k ≤ s.done.card
  order_inj : ∀ u₁ u₂ k, s.order u₁ = some k → s.order u₂ = some k → u₁ = u₂
  order_seed : s.order vSeed = some 1
  chain : List V
  chain_nodup : chain.Nodup
  chain_head : chain.head? = some s.cur
  chain_last : chain.getLast? = some vSeed
  chain_parent : chain.IsChain (fun x y ↦ s.parent x = some y)
  chain_mem : ∀ u : V, u ∈ chain ↔ u ∈ s.done ∧ u ∉ finished
  time_eq : s.time + 1 = s.done.card + finished.card
  actions_null : ∀ u : V, u ∉ s.done → s.curActions u = nullAction u
  actions_greedy : ∀ (u : V) (k : ℕ), s.order u = some k →
    ∀ x : A u,
      W (fun v ↦
          if hv : v = u then hv ▸ x
          else if orderLt s.order k v then s.curActions v
          else nullAction v) ≤
      W (fun v ↦
          if hv : v = u then hv ▸ s.curActions u
          else if orderLt s.order k v then s.curActions v
          else nullAction v)
  walk : G.Walk vSeed s.cur
  walk_len : walk.length = s.time
  discTime : V → ℕ
  disc_le : ∀ u ∈ s.done, discTime u ≤ s.time
  disc_vert : ∀ u ∈ s.done, walk.getVert (discTime u) = u
  disc_mono : ∀ u₁ u₂ k₁ k₂, s.order u₁ = some k₁ → s.order u₂ = some k₂ →
    k₁ < k₂ → discTime u₁ < discTime u₂

private noncomputable def algStart_inv [Fintype V] [DecidableEq V] (G : SimpleGraph V) (vSeed : V)
    (W : (∀ u : V, A u) → ℝ) (nullAction : ∀ u : V, A u)
    (greedyChoice : ∀ (v : V), (∀ u : V, A u) → A v)
    (hgreedy : ∀ (v : V) (α : ∀ u : V, A u) (x : A v),
      W (Function.update α v x) ≤ W (Function.update α v (greedyChoice v α))) :
    AlgInv G vSeed W nullAction (algStart vSeed nullAction greedyChoice) where
  finished := ∅
  seed_mem := by simp [algStart, algInit]
  cur_mem := by simp [algStart, algInit]
  fin_sub := Finset.empty_subset _
  cur_not_fin := by simp
  seed_not_fin := by simp
  fin_closed := fun _ h ↦ (Finset.notMem_empty _ h).elim
  parent_seed := by simp [algStart, algInit]
  parent_spec := fun u hu hne ↦ by
    have hu' : u = vSeed := by simpa [algStart, algInit] using hu
    exact (hne hu').elim
  order_isSome := fun u ↦ by
    by_cases hu : u = vSeed <;> simp [algStart, algInit, hu]
  order_range := fun u k hk ↦ by
    by_cases hu : u = vSeed
    · subst hu
      have hk' : k = 1 := by simpa [algStart, algInit] using hk.symm
      subst hk'
      simp [algStart, algInit]
    · simp [algStart, algInit, hu] at hk
  order_inj := fun u₁ u₂ k h1 h2 ↦ by
    by_cases hu1 : u₁ = vSeed <;> by_cases hu2 : u₂ = vSeed <;>
      simp [algStart, algInit, hu1, hu2] at h1 h2 ⊢
  order_seed := by simp [algStart, algInit]
  chain := [vSeed]
  chain_nodup := List.nodup_singleton vSeed
  chain_head := rfl
  chain_last := rfl
  chain_parent := List.isChain_singleton vSeed
  chain_mem := fun u ↦ by simp [algStart, algInit]
  time_eq := by simp [algStart, algInit]
  actions_null := fun u hu ↦ by
    have hne : u ≠ vSeed := by simpa [algStart, algInit] using hu
    simp [algStart, algInit, hne]
  actions_greedy := fun u k hk x ↦ by
    have hu : u = vSeed := by
      by_contra hne
      simp [algStart, algInit, hne] at hk
    subst hu
    have hk1 : k = 1 := by simpa [algStart, algInit] using hk.symm
    subst hk1
    have hno : ∀ v : V,
        orderLt (algStart u nullAction greedyChoice).order 1 v = false := by
      intro v
      by_cases hv : v = u
      · subst hv; simp [orderLt, algStart, algInit]
      · simp [orderLt, algStart, algInit, hv]
    have h1 : (fun v ↦
        if hv : v = u then hv ▸ x
        else if orderLt (algStart u nullAction greedyChoice).order 1 v then
          (algStart u nullAction greedyChoice).curActions v
        else nullAction v) = Function.update nullAction u x := by
      funext v
      by_cases hv : v = u
      · subst hv; simp
      · simp [hv, hno v]
    have h2 : (fun v ↦
        if hv : v = u then hv ▸ (algStart u nullAction greedyChoice).curActions u
        else if orderLt (algStart u nullAction greedyChoice).order 1 v then
          (algStart u nullAction greedyChoice).curActions v
        else nullAction v) = Function.update nullAction u (greedyChoice u nullAction) := by
      funext v
      by_cases hv : v = u
      · subst hv; simp [algStart, algInit]
      · simp [hv, hno v]
    rw [h1, h2]
    exact hgreedy u nullAction x
  walk := Walk.nil
  walk_len := rfl
  discTime := fun _ ↦ 0
  disc_le := fun _ _ ↦ le_rfl
  disc_vert := fun u hu ↦ by
    have h : u = vSeed := by simpa [algStart, algInit] using hu
    subst h
    rfl
  disc_mono := fun u₁ u₂ k₁ k₂ h1 h2 hlt ↦ by
    by_cases hu1 : u₁ = vSeed <;> by_cases hu2 : u₂ = vSeed <;>
      simp [algStart, algInit, hu1, hu2] at h1 h2
    omega

private theorem algStep_halted_of_halted [DecidableEq V] (G : SimpleGraph V)
    (pick : NeighborPicker G) (greedyChoice : ∀ (v : V), (∀ u : V, A u) → A v)
    {s : DistAlgState V A} (h : AlgHalted G s) :
    AlgHalted G (algStep G pick greedyChoice s) := by
  classical
  rcases h with ⟨hno, hpar⟩
  have hstep : algStep G pick greedyChoice s =
      { s with actions := Function.update s.actions s.cur s.curActions } := by
    simp [algStep, hno, hpar]
  rw [hstep]
  exact ⟨hno, hpar⟩

private theorem algStep_preserves_inv [Fintype V] [DecidableEq V] (G : SimpleGraph V) (vSeed : V)
    (pick : NeighborPicker G) (W : (∀ u : V, A u) → ℝ) (nullAction : ∀ u : V, A u)
    (greedyChoice : ∀ (v : V), (∀ u : V, A u) → A v)
    (hgreedy : ∀ (v : V) (α : ∀ u : V, A u) (x : A v),
      W (Function.update α v x) ≤ W (Function.update α v (greedyChoice v α)))
    {s : DistAlgState V A} (hinv : Nonempty (AlgInv G vSeed W nullAction s)) :
    Nonempty (AlgInv G vSeed W nullAction (algStep G pick greedyChoice s)) ∧
      (AlgHalted G s ∨ (algStep G pick greedyChoice s).time = s.time + 1) := by
  classical
  rcases hinv with ⟨inv⟩
  by_cases h : ∃ w : V, G.Adj s.cur w ∧ w ∉ s.done
  · -- Forward step: discover an unvisited neighbor `w` of `s.cur`.
    let w : V := (pick s.cur s.done h).1
    have hw_adj : G.Adj s.cur w := (pick s.cur s.done h).2.1
    have hw_not_done : w ∉ s.done := (pick s.cur s.done h).2.2
    have hstep_eq : algStep G pick greedyChoice s =
        algInit greedyChoice
          { s with
            actions := Function.update s.actions s.cur s.curActions
            time := s.time + 1 }
          w (some s.cur) s.curActions (s.done.card + 1) := by
      simp [algStep, h, w]
    have hdone_card : (insert w s.done).card = s.done.card + 1 :=
      Finset.card_insert_of_notMem hw_not_done
    have hw_not_fin : w ∉ inv.finished := fun hf ↦ hw_not_done (inv.fin_sub hf)
    have hw_ne_seed : w ≠ vSeed := fun heq ↦ hw_not_done (heq ▸ inv.seed_mem)
    have hw_not_chain : w ∉ inv.chain := fun hc ↦ hw_not_done ((inv.chain_mem w).mp hc).1
    have hwalk_get : ∀ t : ℕ, t ≤ s.time →
        (inv.walk.concat hw_adj).getVert t = inv.walk.getVert t := by
      intro t ht
      exact walk_getVert_concat inv.walk hw_adj t (by rw [inv.walk_len]; exact ht)
    have hinv' : Nonempty (AlgInv G vSeed W nullAction (algStep G pick greedyChoice s)) := by
      rw [hstep_eq]
      exact ⟨
        { finished := inv.finished
          seed_mem := by simp [algInit, inv.seed_mem]
          cur_mem := by simp [algInit]
          fin_sub := fun u hu ↦ by simp [algInit, inv.fin_sub hu]
          cur_not_fin := by simpa [algInit] using hw_not_fin
          seed_not_fin := inv.seed_not_fin
          fin_closed := fun u hu x hux ↦ by simp [algInit, inv.fin_closed u hu x hux]
          parent_seed := by simp [algInit, hw_ne_seed.symm, inv.parent_seed]
          parent_spec := fun u hu hne ↦ by
            simp only [algInit, Finset.mem_insert] at hu
            rcases hu with rfl | hu_old
            · exact ⟨s.cur, by simp [algInit, inv.cur_mem], by simp [algInit], hw_adj.symm⟩
            · have huw : u ≠ w := fun heq ↦ hw_not_done (heq ▸ hu_old)
              obtain ⟨p, hp_done, hp_par, hp_adj⟩ := inv.parent_spec u hu_old hne
              exact ⟨p, by simp [algInit, hp_done], by simp [algInit, huw, hp_par], hp_adj⟩
          order_isSome := fun u ↦ by
            by_cases huw : u = w
            · subst huw; simp [algInit]
            · simp [algInit, huw, inv.order_isSome u]
          order_range := fun u k hk ↦ by
            by_cases huw : u = w
            · subst huw
              simp only [algInit, Function.update_self, Option.some.injEq] at hk
              subst hk
              simp [algInit, hdone_card]
            · simp only [algInit, Function.update_of_ne huw] at hk
              have ⟨h1, h2⟩ := inv.order_range u k hk
              simp only [algInit, hdone_card]
              omega
          order_inj := fun u₁ u₂ k h1 h2 ↦ by
            by_cases h1w : u₁ = w <;> by_cases h2w : u₂ = w
            · exact h1w.trans h2w.symm
            · subst h1w
              simp only [algInit, Function.update_self, Option.some.injEq] at h1
              simp only [algInit, Function.update_of_ne h2w] at h2
              have ⟨_, hle⟩ := inv.order_range u₂ k h2
              omega
            · subst h2w
              simp only [algInit, Function.update_self, Option.some.injEq] at h2
              simp only [algInit, Function.update_of_ne h1w] at h1
              have ⟨_, hle⟩ := inv.order_range u₁ k h1
              omega
            · simp only [algInit, Function.update_of_ne h1w] at h1
              simp only [algInit, Function.update_of_ne h2w] at h2
              exact inv.order_inj u₁ u₂ k h1 h2
          order_seed := by simp [algInit, hw_ne_seed.symm, inv.order_seed]
          chain := w :: inv.chain
          chain_nodup := List.nodup_cons.mpr ⟨hw_not_chain, inv.chain_nodup⟩
          chain_head := rfl
          chain_last := by
            have hne : inv.chain ≠ [] := by
              intro hnil; have := inv.chain_head; simp [hnil] at this
            rw [List.getLast?_cons_of_ne_nil hne]
            exact inv.chain_last
          chain_parent := by
            cases hch : inv.chain with
            | nil => have := inv.chain_head; simp [hch] at this
            | cons a t =>
              have ha : a = s.cur := by
                have := inv.chain_head
                simpa [hch] using this
              subst a
              have htail_par : (s.cur :: t).IsChain
                  (fun x y ↦ Function.update s.parent w (some s.cur) x = some y) := by
                have hc := inv.chain_parent
                rw [hch] at hc
                refine isChain_congr_of_mem hc (fun x hx _ _ hxy ↦ ?_)
                have hxw : x ≠ w := fun heq ↦ hw_not_chain (hch ▸ heq ▸ hx)
                simpa [hxw] using hxy
              simp only [algInit]
              exact List.isChain_cons_cons.mpr ⟨by simp, htail_par⟩
          chain_mem := fun u ↦ by
            simp only [List.mem_cons, algInit, Finset.mem_insert, inv.chain_mem u]
            by_cases huw : u = w
            · subst huw; simp [hw_not_fin]
            · simp [huw]
          time_eq := by
            simp only [algInit, hdone_card]
            have := inv.time_eq
            omega
          actions_null := fun u hu ↦ by
            simp only [algInit, Finset.mem_insert, not_or] at hu
            simp only [algInit, Function.update_of_ne hu.1]
            exact inv.actions_null u hu.2
          actions_greedy := fun u k hk x ↦ by
            by_cases huw : u = w
            · subst huw
              have hkeq : k = s.done.card + 1 := by
                simpa [algInit] using hk.symm
              subst hkeq
              have hlt_iff : ∀ v : V, v ≠ w →
                  (orderLt (Function.update s.order w (some (s.done.card + 1)))
                      (s.done.card + 1) v = true ↔ v ∈ s.done) := by
                intro v hvw
                rw [orderLt_eq_true_iff]
                simp only [Function.update_of_ne hvw]
                constructor
                · rintro ⟨m, hm, _⟩
                  exact (inv.order_isSome v).mp (by simp [hm])
                · intro hv
                  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ((inv.order_isSome v).mpr hv)
                  exact ⟨m, hm, by have := (inv.order_range v m hm).2; omega⟩
              have hf1 : (fun v ↦
                  if hv : v = w then hv ▸ x
                  else if orderLt (algInit greedyChoice
                      { s with
                        actions := Function.update s.actions s.cur s.curActions
                        time := s.time + 1 }
                      w (some s.cur) s.curActions (s.done.card + 1)).order (s.done.card + 1) v then
                    (algInit greedyChoice
                      { s with
                        actions := Function.update s.actions s.cur s.curActions
                        time := s.time + 1 }
                      w (some s.cur) s.curActions (s.done.card + 1)).curActions v
                  else nullAction v) = Function.update s.curActions w x := by
                funext v
                by_cases hv : v = w
                · subst hv; simp
                · simp only [hv, ↓reduceDIte, algInit, Function.update_of_ne hv]
                  by_cases hvd : v ∈ s.done
                  · have hlt := (hlt_iff v hv).mpr hvd
                    simp [hlt]
                  · have hlt : orderLt (Function.update s.order w (some (s.done.card + 1)))
                        (s.done.card + 1) v = false := by
                      cases hval : orderLt (Function.update s.order w (some (s.done.card + 1)))
                          (s.done.card + 1) v
                      · rfl
                      · exact (hvd ((hlt_iff v hv).mp hval)).elim
                    simp [hlt, inv.actions_null v hvd]
              have hf2 : (fun v ↦
                  if hv : v = w then hv ▸ (algInit greedyChoice
                      { s with
                        actions := Function.update s.actions s.cur s.curActions
                        time := s.time + 1 }
                      w (some s.cur) s.curActions (s.done.card + 1)).curActions w
                  else if orderLt (algInit greedyChoice
                      { s with
                        actions := Function.update s.actions s.cur s.curActions
                        time := s.time + 1 }
                      w (some s.cur) s.curActions (s.done.card + 1)).order (s.done.card + 1) v then
                    (algInit greedyChoice
                      { s with
                        actions := Function.update s.actions s.cur s.curActions
                        time := s.time + 1 }
                      w (some s.cur) s.curActions (s.done.card + 1)).curActions v
                  else nullAction v) =
                  Function.update s.curActions w (greedyChoice w s.curActions) := by
                funext v
                by_cases hv : v = w
                · subst hv; simp [algInit]
                · simp only [hv, ↓reduceDIte, algInit, Function.update_of_ne hv]
                  by_cases hvd : v ∈ s.done
                  · have hlt := (hlt_iff v hv).mpr hvd
                    simp [hlt]
                  · have hlt : orderLt (Function.update s.order w (some (s.done.card + 1)))
                        (s.done.card + 1) v = false := by
                      cases hval : orderLt (Function.update s.order w (some (s.done.card + 1)))
                          (s.done.card + 1) v
                      · rfl
                      · exact (hvd ((hlt_iff v hv).mp hval)).elim
                    simp [hlt, inv.actions_null v hvd]
              rw [hf1, hf2]
              exact hgreedy w s.curActions x
            · simp only [algInit, Function.update_of_ne huw] at hk
              have hkle : k ≤ s.done.card := (inv.order_range u k hk).2
              have hlt_eq : ∀ v : V,
                  orderLt (Function.update s.order w (some (s.done.card + 1))) k v =
                    orderLt s.order k v := by
                intro v
                by_cases hvw : v = w
                · subst hvw
                  have hnone : s.order w = none := by
                    cases hw : s.order w with
                    | none => rfl
                    | some m => exact (hw_not_done ((inv.order_isSome w).mp (by simp [hw]))).elim
                  have hnotlt : ¬ (s.done.card + 1 < k) := by omega
                  simp [orderLt, hnone, hnotlt]
                · simp [orderLt, Function.update_of_ne hvw]
              have hf1 : (fun v ↦
                  if hv : v = u then hv ▸ x
                  else if orderLt (algInit greedyChoice
                      { s with
                        actions := Function.update s.actions s.cur s.curActions
                        time := s.time + 1 }
                      w (some s.cur) s.curActions (s.done.card + 1)).order k v then
                    (algInit greedyChoice
                      { s with
                        actions := Function.update s.actions s.cur s.curActions
                        time := s.time + 1 }
                      w (some s.cur) s.curActions (s.done.card + 1)).curActions v
                  else nullAction v) =
                  (fun v ↦
                    if hv : v = u then hv ▸ x
                    else if orderLt s.order k v then s.curActions v
                    else nullAction v) := by
                funext v
                by_cases hv : v = u
                · subst hv; simp
                · simp only [hv, ↓reduceDIte, algInit, hlt_eq v]
                  cases hlt : orderLt s.order k v
                  · simp
                  · have hvw : v ≠ w := by
                      rintro rfl
                      obtain ⟨m, hm, _⟩ := (orderLt_eq_true_iff s.order k w).mp hlt
                      exact hw_not_done ((inv.order_isSome w).mp (by simp [hm]))
                    simp [hvw]
              have hf2 : (fun v ↦
                  if hv : v = u then hv ▸ (algInit greedyChoice
                      { s with
                        actions := Function.update s.actions s.cur s.curActions
                        time := s.time + 1 }
                      w (some s.cur) s.curActions (s.done.card + 1)).curActions u
                  else if orderLt (algInit greedyChoice
                      { s with
                        actions := Function.update s.actions s.cur s.curActions
                        time := s.time + 1 }
                      w (some s.cur) s.curActions (s.done.card + 1)).order k v then
                    (algInit greedyChoice
                      { s with
                        actions := Function.update s.actions s.cur s.curActions
                        time := s.time + 1 }
                      w (some s.cur) s.curActions (s.done.card + 1)).curActions v
                  else nullAction v) =
                  (fun v ↦
                    if hv : v = u then hv ▸ s.curActions u
                    else if orderLt s.order k v then s.curActions v
                    else nullAction v) := by
                funext v
                by_cases hv : v = u
                · subst hv; simp [algInit, Function.update_of_ne huw]
                · simp only [hv, ↓reduceDIte, algInit, hlt_eq v]
                  cases hlt : orderLt s.order k v
                  · simp
                  · have hvw : v ≠ w := by
                      rintro rfl
                      obtain ⟨m, hm, _⟩ := (orderLt_eq_true_iff s.order k w).mp hlt
                      exact hw_not_done ((inv.order_isSome w).mp (by simp [hm]))
                    simp [hvw]
              rw [hf1, hf2]
              exact inv.actions_greedy u k hk x
          walk := inv.walk.concat hw_adj
          walk_len := by simp [algInit, inv.walk_len]
          discTime := Function.update inv.discTime w (s.time + 1)
          disc_le := fun u hu ↦ by
            simp only [algInit, Finset.mem_insert] at hu ⊢
            rcases hu with rfl | hu_old
            · simp
            · have huw : u ≠ w := fun heq ↦ hw_not_done (heq ▸ hu_old)
              simp only [Function.update_of_ne huw]
              have := inv.disc_le u hu_old
              omega
          disc_vert := fun u hu ↦ by
            simp only [algInit, Finset.mem_insert] at hu
            rcases hu with rfl | hu_old
            · simp only [Function.update_self]
              have hlen : (inv.walk.concat hw_adj).length = s.time + 1 := by
                simp [inv.walk_len]
              change (inv.walk.concat hw_adj).getVert (s.time + 1) = w
              rw [← hlen]
              exact (inv.walk.concat hw_adj).getVert_length
            · have huw : u ≠ w := fun heq ↦ hw_not_done (heq ▸ hu_old)
              simp only [Function.update_of_ne huw]
              change (inv.walk.concat hw_adj).getVert (inv.discTime u) = u
              rw [hwalk_get _ (inv.disc_le u hu_old)]
              exact inv.disc_vert u hu_old
          disc_mono := fun u₁ u₂ k₁ k₂ h1 h2 hlt ↦ by
            by_cases h1w : u₁ = w <;> by_cases h2w : u₂ = w
            · subst h1w; subst h2w
              simp only [algInit, Function.update_self, Option.some.injEq] at h1 h2
              omega
            · subst h1w
              simp only [algInit, Function.update_self, Option.some.injEq] at h1
              simp only [algInit, Function.update_of_ne h2w] at h2
              have := (inv.order_range u₂ k₂ h2).2
              omega
            · subst h2w
              simp only [algInit, Function.update_of_ne h1w] at h1
              simp only [Function.update_of_ne h1w, Function.update_self]
              have hu1_done : u₁ ∈ s.done := (inv.order_isSome u₁).mp (by simp [h1])
              have := inv.disc_le u₁ hu1_done
              omega
            · simp only [algInit, Function.update_of_ne h1w] at h1
              simp only [algInit, Function.update_of_ne h2w] at h2
              simp only [Function.update_of_ne h1w, Function.update_of_ne h2w]
              exact inv.disc_mono u₁ u₂ k₁ k₂ h1 h2 hlt }⟩
    exact ⟨hinv', Or.inr (by simp [hstep_eq, algInit])⟩
  · cases hpar : s.parent s.cur with
    | none =>
      have hstep_eq : algStep G pick greedyChoice s =
          { s with actions := Function.update s.actions s.cur s.curActions } := by
        simp [algStep, h, hpar]
      have hinv' : Nonempty (AlgInv G vSeed W nullAction (algStep G pick greedyChoice s)) := by
        rw [hstep_eq]
        exact ⟨
          { finished := inv.finished
            seed_mem := inv.seed_mem
            cur_mem := inv.cur_mem
            fin_sub := inv.fin_sub
            cur_not_fin := inv.cur_not_fin
            seed_not_fin := inv.seed_not_fin
            fin_closed := inv.fin_closed
            parent_seed := inv.parent_seed
            parent_spec := inv.parent_spec
            order_isSome := inv.order_isSome
            order_range := inv.order_range
            order_inj := inv.order_inj
            order_seed := inv.order_seed
            chain := inv.chain
            chain_nodup := inv.chain_nodup
            chain_head := inv.chain_head
            chain_last := inv.chain_last
            chain_parent := inv.chain_parent
            chain_mem := inv.chain_mem
            time_eq := inv.time_eq
            actions_null := inv.actions_null
            actions_greedy := inv.actions_greedy
            walk := inv.walk
            walk_len := inv.walk_len
            discTime := inv.discTime
            disc_le := inv.disc_le
            disc_vert := inv.disc_vert
            disc_mono := inv.disc_mono }⟩
      exact ⟨hinv', Or.inl ⟨h, hpar⟩⟩
    | some p =>
      have hstep_eq : algStep G pick greedyChoice s =
          { s with
            cur := p
            actions := Function.update (Function.update s.actions s.cur s.curActions) p s.curActions
            time := s.time + 1 } := by
        simp [algStep, h, hpar]
      have hcur_ne_seed : s.cur ≠ vSeed := by
        intro heq
        rw [heq, inv.parent_seed] at hpar
        simp at hpar
      obtain ⟨p', hp'_done, hp'_par, hp'_adj⟩ := inv.parent_spec s.cur inv.cur_mem hcur_ne_seed
      have hpp' : p = p' := by
        rw [hpar] at hp'_par
        exact Option.some.inj hp'_par
      subst hpp'
      have hchain_split : ∃ tail : List V, inv.chain = s.cur :: p :: tail := by
        cases hch : inv.chain with
        | nil => have := inv.chain_head; simp [hch] at this
        | cons a l =>
          have ha : a = s.cur := by simpa [hch] using inv.chain_head
          subst a
          cases l with
          | nil =>
            have hlast : s.cur = vSeed := by simpa [hch] using inv.chain_last
            exact (hcur_ne_seed hlast).elim
          | cons b t =>
            have hc := inv.chain_parent
            rw [hch] at hc
            have hpb : s.parent s.cur = some b := (List.isChain_cons_cons.mp hc).1
            rw [hpar] at hpb
            have hb : b = p := (Option.some.inj hpb).symm
            subst b
            exact ⟨t, rfl⟩
      obtain ⟨tail, hchain_eq⟩ := hchain_split
      have hp_not_fin : p ∉ insert s.cur inv.finished := by
        have hp_in_chain : p ∈ inv.chain := by rw [hchain_eq]; simp
        have hnodup : (s.cur :: p :: tail).Nodup := hchain_eq ▸ inv.chain_nodup
        have hne_cp : s.cur ≠ p := by
          intro heq
          have := (List.nodup_cons.mp hnodup).1
          rw [heq] at this
          exact this List.mem_cons_self
        have hp_nf : p ∉ inv.finished := ((inv.chain_mem p).mp hp_in_chain).2
        simp [hne_cp.symm, hp_nf]
      have hwalk_get : ∀ t : ℕ, t ≤ s.time →
          (inv.walk.concat hp'_adj).getVert t = inv.walk.getVert t := by
        intro t ht
        exact walk_getVert_concat inv.walk hp'_adj t (by rw [inv.walk_len]; exact ht)
      have hinv' : Nonempty (AlgInv G vSeed W nullAction (algStep G pick greedyChoice s)) := by
        rw [hstep_eq]
        exact ⟨
          { finished := insert s.cur inv.finished
            seed_mem := inv.seed_mem
            cur_mem := hp'_done
            fin_sub := Finset.insert_subset_iff.mpr ⟨inv.cur_mem, inv.fin_sub⟩
            cur_not_fin := hp_not_fin
            seed_not_fin := by simp [hcur_ne_seed.symm, inv.seed_not_fin]
            fin_closed := fun u hu x hux ↦ by
              rcases Finset.mem_insert.mp hu with rfl | hu_old
              · by_contra hx
                exact h ⟨x, hux, hx⟩
              · exact inv.fin_closed u hu_old x hux
            parent_seed := inv.parent_seed
            parent_spec := inv.parent_spec
            order_isSome := inv.order_isSome
            order_range := inv.order_range
            order_inj := inv.order_inj
            order_seed := inv.order_seed
            chain := p :: tail
            chain_nodup := by
              have hnodup := hchain_eq ▸ inv.chain_nodup
              exact (List.nodup_cons.mp hnodup).2
            chain_head := rfl
            chain_last := by
              have hlast := inv.chain_last
              rw [hchain_eq, List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hlast
              exact hlast
            chain_parent := by
              have hc := inv.chain_parent
              rw [hchain_eq] at hc
              exact (List.isChain_cons_cons.mp hc).2
            chain_mem := fun u ↦ by
              have hnodup := hchain_eq ▸ inv.chain_nodup
              have hcur_not_tail : s.cur ∉ p :: tail := (List.nodup_cons.mp hnodup).1
              have hcm := inv.chain_mem u
              rw [hchain_eq, List.mem_cons] at hcm
              by_cases hu : u = s.cur
              · subst hu
                simp [hcur_not_tail]
              · simp only [Finset.mem_insert, hu, false_or]
                simpa [hu] using hcm
            time_eq := by
              dsimp only
              rw [Finset.card_insert_of_notMem inv.cur_not_fin]
              have := inv.time_eq
              omega
            actions_null := inv.actions_null
            actions_greedy := inv.actions_greedy
            walk := inv.walk.concat hp'_adj
            walk_len := by simp [inv.walk_len]
            discTime := inv.discTime
            disc_le := fun u hu ↦ by
              dsimp only
              have := inv.disc_le u hu
              omega
            disc_vert := fun u hu ↦ by
              change (inv.walk.concat hp'_adj).getVert (inv.discTime u) = u
              rw [hwalk_get _ (inv.disc_le u hu)]
              exact inv.disc_vert u hu
            disc_mono := inv.disc_mono }⟩
      exact ⟨hinv', Or.inr (by simp [hstep_eq])⟩

private theorem algStep_iterate_inv [Fintype V] [DecidableEq V] (G : SimpleGraph V) (vSeed : V)
    (pick : NeighborPicker G) (W : (∀ u : V, A u) → ℝ) (nullAction : ∀ u : V, A u)
    (greedyChoice : ∀ (v : V), (∀ u : V, A u) → A v)
    (hgreedy : ∀ (v : V) (α : ∀ u : V, A u) (x : A v),
      W (Function.update α v x) ≤ W (Function.update α v (greedyChoice v α))) (k : ℕ) :
    let s := (algStep G pick greedyChoice)^[k] (algStart vSeed nullAction greedyChoice)
    Nonempty (AlgInv G vSeed W nullAction s) ∧ (AlgHalted G s ∨ s.time = k) := by
  induction k with
  | zero =>
    exact ⟨⟨algStart_inv G vSeed W nullAction greedyChoice hgreedy⟩, Or.inr rfl⟩
  | succ k ih =>
    rcases ih with ⟨hinv, hhalted | htime⟩
    · rw [Function.iterate_succ_apply']
      obtain ⟨hinv', _⟩ :=
        algStep_preserves_inv G vSeed pick W nullAction greedyChoice hgreedy hinv
      exact ⟨hinv', Or.inl (algStep_halted_of_halted G pick greedyChoice hhalted)⟩
    · rw [Function.iterate_succ_apply']
      obtain ⟨hinv', hstep⟩ :=
        algStep_preserves_inv G vSeed pick W nullAction greedyChoice hgreedy hinv
      rcases hstep with hhalt | hinc
      · exact ⟨hinv', Or.inl (algStep_halted_of_halted G pick greedyChoice hhalt)⟩
      · exact ⟨hinv', Or.inr (by omega)⟩

private theorem AlgInv.time_le [Fintype V] [DecidableEq V] {G : SimpleGraph V} {vSeed : V}
    {W : (∀ u : V, A u) → ℝ} {nullAction : ∀ u : V, A u} {s : DistAlgState V A}
    (inv : AlgInv G vSeed W nullAction s) : s.time ≤ 2 * Fintype.card V - 2 := by
  have h1 : s.done.card ≤ Fintype.card V := Finset.card_le_univ _
  have h2 : inv.finished.card + 1 ≤ s.done.card := by
    have hsub : insert vSeed inv.finished ⊆ s.done :=
      Finset.insert_subset_iff.mpr ⟨inv.seed_mem, inv.fin_sub⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem inv.seed_not_fin] at hc
    exact hc
  have h3 := inv.time_eq
  omega

private theorem AlgInv.done_eq_univ_of_halted [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {vSeed : V} {W : (∀ u : V, A u) → ℝ} {nullAction : ∀ u : V, A u} {s : DistAlgState V A}
    (inv : AlgInv G vSeed W nullAction s) (hconn : G.Connected) (hhalt : AlgHalted G s) :
    s.done = Finset.univ ∧ s.time = 2 * Fintype.card V - 2 := by
  have hcur_eq : s.cur = vSeed := by
    by_contra hne
    obtain ⟨p, _, hpar, _⟩ := inv.parent_spec s.cur inv.cur_mem hne
    rw [hhalt.2] at hpar
    simp at hpar
  have hchain_eq : inv.chain = [vSeed] := by
    cases hch : inv.chain with
    | nil => have := inv.chain_head; simp [hch] at this
    | cons a t =>
      have ha : a = vSeed := by
        have := inv.chain_head
        simpa [hch, hcur_eq] using this
      subst a
      cases t with
      | nil => rfl
      | cons b rest =>
        have hlast := inv.chain_last
        rw [hch, List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hlast
        have hmem_last : vSeed ∈ b :: rest := List.mem_of_getLast? hlast
        have hnodup := hch ▸ inv.chain_nodup
        exact ((List.nodup_cons.mp hnodup).1 hmem_last).elim
  have hclosed : ∀ u ∈ s.done, ∀ w : V, G.Adj u w → w ∈ s.done := by
    intro u hu w huw
    by_cases huf : u ∈ inv.finished
    · exact inv.fin_closed u huf w huw
    · have huc : u ∈ inv.chain := (inv.chain_mem u).mpr ⟨hu, huf⟩
      rw [hchain_eq, List.mem_singleton] at huc
      subst huc
      by_contra hwd
      exact hhalt.1 ⟨w, hcur_eq.symm ▸ huw, hwd⟩
  have hdone_univ : s.done = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨p⟩ := hconn vSeed x
    have hmem_of_walk : ∀ {a b : V} (q : G.Walk a b), a ∈ s.done → b ∈ s.done := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hclosed _ ha _ hadj)
    exact hmem_of_walk p inv.seed_mem
  have hfin_eq : inv.finished = (Finset.univ : Finset V).erase vSeed := by
    ext u
    have hcm := inv.chain_mem u
    rw [hchain_eq, List.mem_singleton, hdone_univ] at hcm
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hu : u = vSeed
    · subst hu; simp [inv.seed_not_fin]
    · constructor
      · intro _; exact hu
      · intro _; by_contra hnf; exact hu (hcm.mpr ⟨Finset.mem_univ _, hnf⟩)
  have hfin_card : inv.finished.card = Fintype.card V - 1 := by
    rw [hfin_eq, Finset.card_erase_of_mem (Finset.mem_univ vSeed), Finset.card_univ]
  have hdone_card : s.done.card = Fintype.card V := by
    rw [hdone_univ, Finset.card_univ]
  have hteq := inv.time_eq
  have hpos : 1 ≤ Fintype.card V := by
    have : Nonempty V := ⟨vSeed⟩
    exact Fintype.card_pos
  exact ⟨hdone_univ, by omega⟩

/-- Algorithm 1 always reaches a halted state within `2 * |V|` iterations. -/
theorem algRun_halted [Fintype V] [DecidableEq V] (G : SimpleGraph V) (vSeed : V)
    (pick : NeighborPicker G) (nullAction : ∀ u : V, A u)
    (greedyChoice : ∀ (v : V), (∀ u : V, A u) → A v) :
    AlgHalted G (algRun G vSeed pick nullAction greedyChoice) := by
  have htriv : ∀ (v : V) (α : ∀ u : V, A u) (x : A v),
      (fun _ : ∀ u : V, A u ↦ (0 : ℝ)) (Function.update α v x) ≤
      (fun _ : ∀ u : V, A u ↦ (0 : ℝ)) (Function.update α v (greedyChoice v α)) :=
    fun _ _ _ ↦ le_rfl
  obtain ⟨⟨hinv⟩, hhalt | htime⟩ :=
    algStep_iterate_inv G vSeed pick (fun _ ↦ (0 : ℝ)) nullAction greedyChoice htriv
      (2 * Fintype.card V)
  · exact hhalt
  · have hle := hinv.time_le
    have hpos : 1 ≤ Fintype.card V := by
      have : Nonempty V := ⟨vSeed⟩
      exact Fintype.card_pos
    omega

/-- On any connected undirected graph `G` and seed vertex `v_seed`, Algorithm 1 terminates with
communication time `t = 2 * |V| - 2` for every action space, greedy choice rule, and neighbor
picker (`main.tex:228,232`). -/
theorem algRun_time_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hconn : G.Connected)
    (vSeed : V) (pick : NeighborPicker G) (nullAction : ∀ u : V, A u)
    (greedyChoice : ∀ (v : V), (∀ u : V, A u) → A v) :
    (algRun G vSeed pick nullAction greedyChoice).time = 2 * Fintype.card V - 2 := by
  have htriv : ∀ (v : V) (α : ∀ u : V, A u) (x : A v),
      (fun _ : ∀ u : V, A u ↦ (0 : ℝ)) (Function.update α v x) ≤
      (fun _ : ∀ u : V, A u ↦ (0 : ℝ)) (Function.update α v (greedyChoice v α)) :=
    fun _ _ _ ↦ le_rfl
  obtain ⟨⟨hinv⟩, _⟩ :=
    algStep_iterate_inv G vSeed pick (fun _ ↦ (0 : ℝ)) nullAction greedyChoice htriv
      (2 * Fintype.card V)
  have hhalt := algRun_halted G vSeed pick nullAction greedyChoice
  exact (hinv.done_eq_univ_of_halted hconn hhalt).2

/-- For every connected graph `G`, seed `v_seed`, and neighbor picker, `T_alg(G, v_seed) = 2n - 2`
(`main.tex:228,232`). -/
theorem algTime_eq_two_mul_sub_two [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (vSeed : V) (pick : NeighborPicker G) :
    algTime G vSeed pick = 2 * Fintype.card V - 2 := by
  classical
  simpa [algTime] using algRun_time_eq (A := fun _ ↦ Unit) hconn vSeed pick (fun _ ↦ ())
    (fun _ _ ↦ ())

/-- **Proposition 1 (`eq:algtime`, `main.tex:224-230`)**: For any `n ≥ 1` agents, the maximum
communication time `max_{G, v_seed} T_alg(G, v_seed)` of Algorithm 1 over all undirected, connected
graphs `G` on `n` vertices and seed vertices `v_seed` is `2n - 2`. -/
theorem prop_alg_time {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest
      {t : ℕ | ∃ (G : SimpleGraph (Fin n)) (vSeed : Fin n) (pick : NeighborPicker G),
        G.Connected ∧ algTime G vSeed pick = t}
      (2 * n - 2) ∧
    sSup
      {t : ℕ | ∃ (G : SimpleGraph (Fin n)) (vSeed : Fin n) (pick : NeighborPicker G),
        G.Connected ∧ algTime G vSeed pick = t} = 2 * n - 2 := by
  let S : Set ℕ :=
    {t : ℕ | ∃ (G : SimpleGraph (Fin n)) (vSeed : Fin n) (pick : NeighborPicker G),
      G.Connected ∧ algTime G vSeed pick = t}
  have hmem : 2 * n - 2 ∈ S := by
    let v0 : Fin n := ⟨0, by omega⟩
    let G := starGraph v0
    refine ⟨G, v0, defaultNeighborPicker G, (isTree_starGraph v0).connected, ?_⟩
    simpa using algTime_eq_two_mul_sub_two (isTree_starGraph v0).connected v0
      (defaultNeighborPicker G)
  have hub : ∀ t ∈ S, t ≤ 2 * n - 2 := by
    rintro _ ⟨G, vSeed, pick, hconn, rfl⟩
    have h := algTime_eq_two_mul_sub_two hconn vSeed pick
    rw [Fintype.card_fin] at h
    omega
  have hgr : IsGreatest S (2 * n - 2) := ⟨hmem, hub⟩
  exact ⟨hgr, hgr.csSup_eq⟩

/-! ### Greedy Correctness and Communication Time of Algorithm 1's Ordering -/

/-- The bijection `π : V ≃ Fin (Fintype.card V)` assigned by Algorithm 1 on any connected graph `G`
(0-indexed from the 1-indexed `v.order ∈ {1, ..., n}`). -/
noncomputable def algOrdering [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hconn : G.Connected)
    (vSeed : V) (pick : NeighborPicker G) (nullAction : ∀ u : V, A u)
    (greedyChoice : ∀ (v : V), (∀ u : V, A u) → A v) : V ≃ Fin (Fintype.card V) := by
  classical
  have htriv : ∀ (v : V) (α : ∀ u : V, A u) (x : A v),
      (fun _ : ∀ u : V, A u ↦ (0 : ℝ)) (Function.update α v x) ≤
      (fun _ : ∀ u : V, A u ↦ (0 : ℝ)) (Function.update α v (greedyChoice v α)) :=
    fun _ _ _ ↦ le_rfl
  let s := algRun G vSeed pick nullAction greedyChoice
  have hinv : Nonempty (AlgInv G vSeed (fun _ ↦ (0 : ℝ)) nullAction s) :=
    (algStep_iterate_inv G vSeed pick (fun _ ↦ (0 : ℝ)) nullAction greedyChoice htriv
      (2 * Fintype.card V)).1
  let inv := Classical.choice hinv
  have hdone : s.done = Finset.univ :=
    (inv.done_eq_univ_of_halted hconn (algRun_halted G vSeed pick nullAction greedyChoice)).1
  have hsome : ∀ u : V, (s.order u).isSome := fun u ↦
    (inv.order_isSome u).mpr (hdone ▸ Finset.mem_univ u)
  let f : V → Fin (Fintype.card V) := fun u ↦
    ⟨(s.order u).get (hsome u) - 1, by
      have hk : s.order u = some ((s.order u).get (hsome u)) := (Option.some_get (hsome u)).symm
      have hr := inv.order_range u _ hk
      rw [hdone, Finset.card_univ] at hr
      omega⟩
  have hfinj : Function.Injective f := by
    intro u₁ u₂ heq
    have h1 : s.order u₁ = some ((s.order u₁).get (hsome u₁)) := (Option.some_get (hsome u₁)).symm
    have h2 : s.order u₂ = some ((s.order u₂).get (hsome u₂)) := (Option.some_get (hsome u₂)).symm
    have hr1 := inv.order_range u₁ _ h1
    have hr2 := inv.order_range u₂ _ h2
    have hval := congrArg Fin.val heq
    simp only [f] at hval
    have hkeq : (s.order u₁).get (hsome u₁) = (s.order u₂).get (hsome u₂) := by omega
    exact inv.order_inj u₁ u₂ _ h1 (hkeq ▸ h2)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp⟩)

theorem algOrdering_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hconn : G.Connected)
    (vSeed : V) (pick : NeighborPicker G) (nullAction : ∀ u : V, A u)
    (greedyChoice : ∀ (v : V), (∀ u : V, A u) → A v) (u : V) :
    (algRun G vSeed pick nullAction greedyChoice).order u =
      some ((algOrdering hconn vSeed pick nullAction greedyChoice u).val + 1) := by
  classical
  have htriv : ∀ (v : V) (α : ∀ u : V, A u) (x : A v),
      (fun _ : ∀ u : V, A u ↦ (0 : ℝ)) (Function.update α v x) ≤
      (fun _ : ∀ u : V, A u ↦ (0 : ℝ)) (Function.update α v (greedyChoice v α)) :=
    fun _ _ _ ↦ le_rfl
  let s := algRun G vSeed pick nullAction greedyChoice
  obtain ⟨inv⟩ :=
    (algStep_iterate_inv G vSeed pick (fun _ ↦ (0 : ℝ)) nullAction greedyChoice htriv
      (2 * Fintype.card V)).1
  have hdone : s.done = Finset.univ :=
    (inv.done_eq_univ_of_halted hconn (algRun_halted G vSeed pick nullAction greedyChoice)).1
  have hsome : (s.order u).isSome := (inv.order_isSome u).mpr (hdone ▸ Finset.mem_univ u)
  have hval : (algOrdering hconn vSeed pick nullAction greedyChoice u).val =
      (s.order u).get hsome - 1 := rfl
  have hk : s.order u = some ((s.order u).get hsome) := (Option.some_get hsome).symm
  have hr := inv.order_range u _ hk
  rw [hval]
  have heq : (s.order u).get hsome - 1 + 1 = (s.order u).get hsome := by omega
  rw [heq]
  exact hk

/-- **Algorithm 1 Greedy Execution Soundness (`main.tex:249-250`)**: if `greedyChoice` chooses a
local maximizer of `W` at each step, then the final profile `(algRun ...).curActions` satisfies
`IsGreedyProfile W nullAction (algOrdering ...) (algRun ...).curActions` (Eq. `eq:choice_gre`). -/
theorem algRun_isGreedyProfile [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hconn : G.Connected)
    (vSeed : V) (pick : NeighborPicker G)
    (W : (∀ u : V, A u) → ℝ) (nullAction : ∀ u : V, A u)
    (greedyChoice : ∀ (v : V), (∀ u : V, A u) → A v)
    (hgreedy : ∀ (v : V) (α : ∀ u : V, A u) (x : A v),
      W (Function.update α v x) ≤ W (Function.update α v (greedyChoice v α))) :
    IsGreedyProfile W nullAction
      (algOrdering hconn vSeed pick nullAction greedyChoice)
      (algRun G vSeed pick nullAction greedyChoice).curActions := by
  classical
  let s := algRun G vSeed pick nullAction greedyChoice
  let π := algOrdering hconn vSeed pick nullAction greedyChoice
  obtain ⟨inv⟩ :=
    (algStep_iterate_inv G vSeed pick W nullAction greedyChoice hgreedy (2 * Fintype.card V)).1
  rw [isGreedyProfile_iff]
  intro i x
  let u : V := π.symm i
  have hu_ord : s.order u = some (i.val + 1) := by
    have h := algOrdering_spec hconn vSeed pick nullAction greedyChoice u
    simpa [π, u] using h
  have hlt_iff : ∀ v : V, orderLt s.order (i.val + 1) v = true ↔ π v < i := by
    intro v
    rw [orderLt_eq_true_iff]
    have hv : s.order v = some ((π v).val + 1) :=
      algOrdering_spec hconn vSeed pick nullAction greedyChoice v
    constructor
    · rintro ⟨m, hm, hmlt⟩
      rw [hv, Option.some.injEq] at hm
      exact Fin.lt_def.mpr (by omega)
    · intro hlt
      exact ⟨(π v).val + 1, hv, by have := Fin.lt_def.mp hlt; omega⟩
  have h1 : partialGreedyProfile nullAction s.curActions π i x =
      (fun v ↦
        if hv : v = u then hv ▸ x
        else if orderLt s.order (i.val + 1) v then s.curActions v
        else nullAction v) := by
    funext v
    by_cases hv : v = u
    · subst hv
      simpa [u] using partialGreedyProfile_self nullAction s.curActions π i x
    · by_cases hlt : π v < i
      · rw [partialGreedyProfile_of_lt nullAction s.curActions π x hlt]
        have htrue := (hlt_iff v).mpr hlt
        simp [hv, htrue]
      · have hgt : i < π v := by
          have hne : π v ≠ i := fun heq ↦ hv ((Equiv.eq_symm_apply π).mpr heq)
          exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        rw [partialGreedyProfile_of_gt nullAction s.curActions π x hgt]
        have hfalse : orderLt s.order (i.val + 1) v = false := by
          cases hval : orderLt s.order (i.val + 1) v
          · rfl
          · exact (hlt ((hlt_iff v).mp hval)).elim
        simp [hv, hfalse]
  have h2 : partialGreedyProfile nullAction s.curActions π i (s.curActions u) =
      (fun v ↦
        if hv : v = u then hv ▸ s.curActions u
        else if orderLt s.order (i.val + 1) v then s.curActions v
        else nullAction v) := by
    funext v
    by_cases hv : v = u
    · subst hv
      simpa [u] using partialGreedyProfile_self nullAction s.curActions π i (s.curActions u)
    · by_cases hlt : π v < i
      · rw [partialGreedyProfile_of_lt nullAction s.curActions π (s.curActions u) hlt]
        have htrue := (hlt_iff v).mpr hlt
        simp [hv, htrue]
      · have hgt : i < π v := by
          have hne : π v ≠ i := fun heq ↦ hv ((Equiv.eq_symm_apply π).mpr heq)
          exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        rw [partialGreedyProfile_of_gt nullAction s.curActions π (s.curActions u) hgt]
        have hfalse : orderLt s.order (i.val + 1) v = false := by
          cases hval : orderLt s.order (i.val + 1) v
          · rfl
          · exact (hlt ((hlt_iff v).mp hval)).elim
        simp [hv, hfalse]
  rw [h1, h2]
  exact inv.actions_greedy u (i.val + 1) hu_ord x

/-- The ordering produced by Algorithm 1 has greedy communication time `T(G, π_alg) ≤ 2|V| - 2`
(`main.tex:235`). -/
theorem commTime_algOrdering_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (vSeed : V) (pick : NeighborPicker G)
    (nullAction : ∀ u : V, A u) (greedyChoice : ∀ (v : V), (∀ u : V, A u) → A v) :
    commTime G (algOrdering hconn vSeed pick nullAction greedyChoice) ≤ 2 * Fintype.card V - 2 := by
  classical
  have htriv : ∀ (v : V) (α : ∀ u : V, A u) (x : A v),
      (fun _ : ∀ u : V, A u ↦ (0 : ℝ)) (Function.update α v x) ≤
      (fun _ : ∀ u : V, A u ↦ (0 : ℝ)) (Function.update α v (greedyChoice v α)) :=
    fun _ _ _ ↦ le_rfl
  let s := algRun G vSeed pick nullAction greedyChoice
  let π := algOrdering hconn vSeed pick nullAction greedyChoice
  obtain ⟨inv⟩ :=
    (algStep_iterate_inv G vSeed pick (fun _ ↦ (0 : ℝ)) nullAction greedyChoice htriv
      (2 * Fintype.card V)).1
  have ⟨hdone, htime⟩ :=
    inv.done_eq_univ_of_halted hconn (algRun_halted G vSeed pick nullAction greedyChoice)
  have hpos : 0 < Fintype.card V := by
    have : Nonempty V := ⟨vSeed⟩
    exact Fintype.card_pos
  let t : Fin (Fintype.card V) → ℕ := fun i ↦ inv.discTime (π.symm i)
  have ht_mono : StrictMono t := by
    intro i j hij
    have h1 := algOrdering_spec hconn vSeed pick nullAction greedyChoice (π.symm i)
    have h2 := algOrdering_spec hconn vSeed pick nullAction greedyChoice (π.symm j)
    have hi : π (π.symm i) = i := Equiv.apply_symm_apply π i
    have hj : π (π.symm j) = j := Equiv.apply_symm_apply π j
    rw [show algOrdering hconn vSeed pick nullAction greedyChoice (π.symm i) = i from hi] at h1
    rw [show algOrdering hconn vSeed pick nullAction greedyChoice (π.symm j) = j from hj] at h2
    exact inv.disc_mono (π.symm i) (π.symm j) (i.val + 1) (j.val + 1) h1 h2
      (by have := Fin.lt_def.mp hij; omega)
  have ht_le : ∀ i : Fin (Fintype.card V), t i ≤ s.time := fun i ↦
    inv.disc_le (π.symm i) (hdone ▸ Finset.mem_univ _)
  have hterm : ∀ i : Fin (Fintype.card V - 1),
      G.dist (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) ≤
        t ⟨i.val + 1, by omega⟩ - t ⟨i.val, by omega⟩ := by
    intro i
    have hv1 : inv.walk.getVert (t ⟨i.val, by omega⟩) = π.symm ⟨i.val, by omega⟩ :=
      inv.disc_vert _ (hdone ▸ Finset.mem_univ _)
    have hv2 : inv.walk.getVert (t ⟨i.val + 1, by omega⟩) = π.symm ⟨i.val + 1, by omega⟩ :=
      inv.disc_vert _ (hdone ▸ Finset.mem_univ _)
    rw [← hv1, ← hv2]
    have hlt : t ⟨i.val, by omega⟩ < t ⟨i.val + 1, by omega⟩ :=
      ht_mono (Fin.lt_def.mpr (by simp))
    exact dist_getVert_le inv.walk (le_of_lt hlt) (by rw [inv.walk_len]; exact ht_le _)
  have htele : ∀ k : ℕ, (hk : k < Fintype.card V) →
      ∑ i : Fin k, (t ⟨i.val + 1, by omega⟩ - t ⟨i.val, by omega⟩) =
        t ⟨k, hk⟩ - t ⟨0, hpos⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have h1 : t ⟨0, hpos⟩ ≤ t ⟨k, by omega⟩ := ht_mono.monotone (by simp)
      have h2 : t ⟨k, by omega⟩ ≤ t ⟨k + 1, hk⟩ := ht_mono.monotone (Fin.le_def.mpr (by simp))
      omega
  change commTime G π ≤ 2 * Fintype.card V - 2
  rw [commTime_eq_sum]
  calc
    ∑ i : Fin (Fintype.card V - 1),
        G.dist (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩)
        ≤ ∑ i : Fin (Fintype.card V - 1), (t ⟨i.val + 1, by omega⟩ - t ⟨i.val, by omega⟩) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = t ⟨Fintype.card V - 1, by omega⟩ - t ⟨0, hpos⟩ :=
          htele (Fintype.card V - 1) (by omega)
    _ ≤ t ⟨Fintype.card V - 1, by omega⟩ := Nat.sub_le _ _
    _ ≤ s.time := ht_le _
    _ = 2 * Fintype.card V - 2 := htime

/-- Concrete witness for Proposition 1 (`eq:algtime`): on the `4`-node star graph `starGraph 0`
with seed `0`, Algorithm 1 terminates in `2 * 4 - 2 = 6` communication steps. -/
theorem algTime_starGraph_four :
    algTime (starGraph (0 : Fin 4)) 0 (defaultNeighborPicker (starGraph (0 : Fin 4))) = 6 := by
  simpa using algTime_eq_two_mul_sub_two (isTree_starGraph (0 : Fin 4)).connected 0
    (defaultNeighborPicker (starGraph (0 : Fin 4)))

end AlgorithmProofs

end Papers.arxiv_2111_09154

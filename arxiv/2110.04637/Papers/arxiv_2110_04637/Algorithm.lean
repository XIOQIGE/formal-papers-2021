module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritajit Majumdar, Debasmita Bhoumik, Dhiraj
   Madan, Dhinakaran Vinayagamurthy, Shesha Raghunathan, Susmita Sur-Kolay, "Depth Optimized
   Ansatz Circuit in QAOA for Max-Cut", arXiv:2110.04637, https://arxiv.org/abs/2110.04637.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2110_04637.Defs
public import Papers.arxiv_2110_04637.QuantumAnsatz

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2110_04637.TreeDepthExamples

/-!
# Cost Function, Algorithm 1, and Lemma 1 (`O(Δ · n²)` Spanning Tree Generation)

This module formalizes Section 4 of *Depth Optimized Ansatz Circuit in QAOA for Max-Cut*
(`arXiv:2110.04637`):

- **Cost Function (Eq. (3), `main.tex:319, 324-334`)**: `vertexCost n l B bf = (n - l) * (B - bf)`
  and its sign and level-monotonicity characterizations (`vertexCost_pos_iff`,
  `vertexCost_eq_zero_iff`, `vertexCost_neg_iff`, `vertexCost_strictAnti_level`,
  `vertexCost_strictMono_level`).
- **Algorithm 1 (`\label{alg:heuristic}`, `main.tex:336-369`)**: executable functional
  implementation `algorithm1` tracking `treeEdges`, `visited`, `bf`, `lvl`, `frontier`,
  `scanWork`, and total `work`, together with the output graph `algorithm1Tree`.
- **Lemma 1 (`main.tex:371-393`)**:
  - `algorithm1_isSpanningTree`: for any connected finite graph `G` on `n` vertices, any root `r`,
    and any parameter `B`, Algorithm 1 outputs a rooted spanning tree of `G`.
  - `algorithm1_validTreeEdgeOrder`: the discovered tree edge list satisfies Conditions (i) and
    (ii) of Section 2.2 (`ValidTreeEdgeOrder`), directly yielding a functionally equivalent QAOA
    ansatz circuit with `n - 1` fewer CNOT gates (`algorithm1_ansatz_equiv`).
  - `algorithm1_satisfies_problem1`: the output spanning tree satisfies Conditions (i) and (ii) of
    Problem 1 (admitting both an `AncestorEdgeColoring` and a `TreeStepSchedule` in `n - 1`
    colors/steps).
  - Exact per-iteration frontier bound `frontier.length ≤ i * Δ - (i - 1)`, exact closed-form
    sum identity (`sum_frontier_bound_eq`, `main.tex:386-387`), concrete total work bound
    `algorithm1_work_le : (algorithm1 G r B).work ≤ G.maxDegree * n ^ 2`, and asymptotic
    `Asymptotics.IsBigO` bounds (`algorithm1_work_isBigO` = `O(Δ · n²)`, sparse `O(n²)`
    `algorithm1_work_isBigO_sparse`, and dense `O(n³)` `algorithm1_work_isBigO_dense`,
    `main.tex:389-393`).
- **Concrete Non-Degenerate Witnesses & Formalization Note Witness**:
  - Joint non-vacuity witnesses on `cycleGraph 6` and `completeGraph (Fin 4)`
    (`witness_cycleGraph6`, `witness_completeGraph4`), plus a compiling witness
    (`selectBestEdge_zero_init_negative_note`) for the Line 9 (`c = 0`) initialization note
    (`main.tex:334, 350`).
-/

public section

namespace Papers.arxiv_2110_04637

open SimpleGraph Asymptotics Filter

/-! ### Cost Function (`Eq. (3)`, `main.tex:319, 324-334`) -/

section CostFunction

/-- **Vertex cost function (Eq. (3), `main.tex:319`)**:
`C_v = (n - l_v) * (B - v_{bf})`, where `n` is the vertex count, `l_v` is the level of `v`,
`B` is the target branching factor threshold, and `v_{bf}` is the current branching factor. -/
def vertexCost (n l B bf : ℕ) : ℤ :=
  ((n : ℤ) - (l : ℤ)) * ((B : ℤ) - (bf : ℤ))

/-- When `l < n`, `C_v > 0` iff `v_{bf} < B` (`main.tex:328`). -/
theorem vertexCost_pos_iff {n l B bf : ℕ} (hl : l < n) :
    0 < vertexCost n l B bf ↔ bf < B := by
  unfold vertexCost
  have hnl : (0 : ℤ) < (n : ℤ) - (l : ℤ) := by omega
  constructor
  · intro h
    have hpos : (0 : ℤ) < (B : ℤ) - (bf : ℤ) := pos_of_mul_pos_right h (le_of_lt hnl)
    omega
  · intro h
    have hpos : (0 : ℤ) < (B : ℤ) - (bf : ℤ) := by omega
    exact mul_pos hnl hpos

/-- When `l < n`, `C_v = 0` iff `v_{bf} = B` (`main.tex:329`). -/
theorem vertexCost_eq_zero_iff {n l B bf : ℕ} (hl : l < n) :
    vertexCost n l B bf = 0 ↔ bf = B := by
  unfold vertexCost
  have hnl : ((n : ℤ) - (l : ℤ)) ≠ 0 := by omega
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hnl
    · omega
  · intro h
    right; omega

/-- When `l < n`, `C_v < 0` iff `B < v_{bf}` (`main.tex:330`). -/
theorem vertexCost_neg_iff {n l B bf : ℕ} (hl : l < n) :
    vertexCost n l B bf < 0 ↔ B < bf := by
  unfold vertexCost
  have hnl : (0 : ℤ) < (n : ℤ) - (l : ℤ) := by omega
  constructor
  · intro h
    have hneg : (B : ℤ) - (bf : ℤ) < 0 := by nlinarith
    omega
  · intro h
    have hneg : (B : ℤ) - (bf : ℤ) < 0 := by omega
    exact mul_neg_of_pos_of_neg hnl hneg

/-- For equal branching factors below `B`, a vertex at a lower level strictly maximizes `C_v`
(`main.tex:334`), placing delayed starts closer to the root. -/
theorem vertexCost_strictAnti_level {n l₁ l₂ B bf : ℕ} (hbf : bf < B) (hl : l₁ < l₂) :
    vertexCost n l₂ B bf < vertexCost n l₁ B bf := by
  unfold vertexCost
  have hpos : (0 : ℤ) < (B : ℤ) - (bf : ℤ) := by omega
  have hlt : (n : ℤ) - (l₂ : ℤ) < (n : ℤ) - (l₁ : ℤ) := by omega
  exact mul_lt_mul_of_pos_right hlt hpos

/-- For equal branching factors above `B`, lower levels receive strictly more negative cost
(`main.tex:334`), strongly discouraging excessive branching near the root. -/
theorem vertexCost_strictMono_level {n l₁ l₂ B bf : ℕ} (hbf : B < bf) (hl : l₁ < l₂) :
    vertexCost n l₁ B bf < vertexCost n l₂ B bf := by
  unfold vertexCost
  have hneg : (B : ℤ) - (bf : ℤ) < 0 := by omega
  have hlt : (n : ℤ) - (l₂ : ℤ) < (n : ℤ) - (l₁ : ℤ) := by omega
  exact mul_lt_mul_of_neg_right hlt hneg

end CostFunction

/-! ### Executable Definition of Algorithm 1 (`main.tex:336-369`) -/

section AlgorithmDef

/-- Sorted duplicate-free adjacency list of `u` in `G : SimpleGraph (Fin n)`. -/
def adjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun v ↦ decide (G.Adj u v)

/-- `v ∈ adjList G u` iff `G.Adj u v`. -/
theorem mem_adjList_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    v ∈ adjList G u ↔ G.Adj u v := by
  simp [adjList, List.mem_finRange]

/-- `adjList G u` has no duplicate entries. -/
theorem nodup_adjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    (adjList G u).Nodup :=
  (List.nodup_finRange n).filter _

/-- The length of `adjList G u` equals the degree of `u` in `G`. -/
theorem length_adjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    (adjList G u).length = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  have hset : (adjList G u).toFinset = G.neighborFinset u := by
    ext v
    simp [mem_adjList_iff, mem_neighborFinset]
  rw [← hset, List.toFinset_card_of_nodup (nodup_adjList G u)]

/-- The length of `adjList G u` is at most the maximum degree `G.maxDegree`. -/
theorem length_adjList_le_maxDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) :
    (adjList G u).length ≤ G.maxDegree := by
  rw [length_adjList]
  exact G.degree_le_maxDegree u

/-- Execution state of **Algorithm 1** (`main.tex:336-369`), carrying both the data structures
and exact operation counters (`scanWork` and total `work`). -/
structure AlgState (n : ℕ) where
  /-- Tree edges `(parent, child)` added so far in discovery order (`T`). -/
  treeEdges : List (Fin n × Fin n)
  /-- Set of visited vertices (`Visited`). -/
  visited : Finset (Fin n)
  /-- Branching factor counter `u_{bf}`. -/
  bf : Fin n → ℕ
  /-- Vertex level `l_u`. -/
  lvl : Fin n → ℕ
  /-- Candidate frontier edges (`edges_to_add`). -/
  frontier : List (Fin n × Fin n)
  /-- Cumulative work: initial frontier build plus per-iteration scan, prune, and neighbor loop. -/
  work : ℕ
  /-- Cumulative frontier-scan work (sum of `edges_to_add.length` across all iterations,
  matching the sum bounded in the proof of Lemma 1, `main.tex:376-389`). -/
  scanWork : ℕ

/-- Inner `for`-loop of Algorithm 1 (Lines 8–16, `main.tex:349-357`): initializes `e = e₀`,
`c = 0`, and selects the edge maximizing `vertexCost n (lvl u) B (bf u)` over `e₀ :: rest`. -/
def selectBestEdge {n : ℕ} (B : ℕ) (lvl bf : Fin n → ℕ)
    (e₀ : Fin n × Fin n) (rest : List (Fin n × Fin n)) : Fin n × Fin n :=
  ((e₀ :: rest).foldl (fun acc edge ↦
      let cost := vertexCost n (lvl edge.1) B (bf edge.1)
      if cost > acc.2 then (edge, cost) else acc)
    (e₀, (0 : ℤ))).1

private theorem selectBestEdge_mem {n : ℕ} (B : ℕ) (lvl bf : Fin n → ℕ)
    (e₀ : Fin n × Fin n) (rest : List (Fin n × Fin n)) :
    selectBestEdge B lvl bf e₀ rest ∈ e₀ :: rest := by
  suffices h : ∀ (l : List (Fin n × Fin n)) (acc : (Fin n × Fin n) × ℤ),
      acc.1 ∈ e₀ :: rest → (∀ x ∈ l, x ∈ e₀ :: rest) →
      (l.foldl (fun a edge ↦
          let cost := vertexCost n (lvl edge.1) B (bf edge.1)
          if cost > a.2 then (edge, cost) else a) acc).1 ∈ e₀ :: rest from
    h (e₀ :: rest) (e₀, 0) List.mem_cons_self fun _ hx ↦ hx
  intro l
  induction l with
  | nil => intro acc hacc _; exact hacc
  | cons x l ih =>
    intro acc hacc hl
    rw [List.foldl_cons]
    refine ih _ ?_ fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    dsimp only
    split_ifs
    · exact hl x List.mem_cons_self
    · exact hacc

/-- Initialization of Algorithm 1 (Lines 1–6, `main.tex:342-347`): sets `T = ∅`, `Visited = {r}`,
`r_{bf} = 1` (and `0` elsewhere), `l_r = 0`, and `edges_to_add = neigh(r)`. -/
def initAlgState {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) :
    AlgState n where
  treeEdges := []
  visited := {r}
  bf := Function.update (fun _ ↦ 0) r 1
  lvl := fun _ ↦ 0
  frontier := (adjList G r).map fun v ↦ (r, v)
  work := (adjList G r).length
  scanWork := 0

/-- Single iteration of the `while |Visited| < n` loop of Algorithm 1 (Lines 7–26,
`main.tex:348-367`). -/
def algStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : ℕ)
    (s : AlgState n) : AlgState n :=
  match s.frontier with
  | [] => s
  | e₀ :: rest =>
    let e := selectBestEdge B s.lvl s.bf e₀ rest
    let x := e.1
    let y := e.2
    let visited' := insert y s.visited
    let bf' := Function.update s.bf x (s.bf x + 1)
    let lvl' := Function.update s.lvl y (s.lvl x + 1)
    let pruned := s.frontier.filter fun edge ↦ decide (edge.2 ≠ y)
    let added := ((adjList G y).filter fun q ↦ decide (q ∉ visited')).map fun q ↦ (y, q)
    { treeEdges := s.treeEdges ++ [(x, y)]
      visited := visited'
      bf := bf'
      lvl := lvl'
      frontier := pruned ++ added
      work := s.work + 2 * s.frontier.length + (adjList G y).length
      scanWork := s.scanWork + s.frontier.length }

/-- `k` iterations of Algorithm 1 starting from `initAlgState G r`. -/
def runAlg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) (B : ℕ) :
    ℕ → AlgState n
  | 0 => initAlgState G r
  | k + 1 => algStep G B (runAlg G r B k)

/-- **Algorithm 1 (`\label{alg:heuristic}`, `main.tex:336-369`)**: executes `n - 1` iterations
from root `r` with branching threshold `B`. -/
def algorithm1 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) (B : ℕ) :
    AlgState n :=
  runAlg G r B (n - 1)

/-- Undirected simple graph formed by a list of directed edges. -/
def edgesGraph {n : ℕ} (L : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ L ∨ (v, u) ∈ L)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `edgesGraph`. -/
theorem edgesGraph_adj {n : ℕ} (L : List (Fin n × Fin n)) (u v : Fin n) :
    (edgesGraph L).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ L ∨ (v, u) ∈ L) := by
  unfold edgesGraph
  exact Iff.rfl

/-- The rooted spanning tree graph produced by **Algorithm 1** on `(G, r, B)`. -/
def algorithm1Tree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n) (B : ℕ) : SimpleGraph (Fin n) :=
  edgesGraph (algorithm1 G r B).treeEdges

end AlgorithmDef

/-! ### Loop Invariants and Exact Work Analysis for Lemma 1 -/

section LoopInvariants

private theorem exists_cut_edge_of_connected {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {visited : Finset (Fin n)} {r : Fin n} (hr : r ∈ visited) (hcard : visited.card < n) :
    ∃ x y : Fin n, x ∈ visited ∧ y ∉ visited ∧ G.Adj x y := by
  have hne_univ : visited ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hcard
    exact lt_irrefl _ hcard
  have hex : ∃ v : Fin n, v ∉ visited := by
    by_contra hall
    push Not at hall
    apply hne_univ
    ext v
    simp [hall v]
  obtain ⟨v, hv⟩ := hex
  have hwalk : ∀ {a b : Fin n} (w : G.Walk a b), a ∈ visited → b ∉ visited →
      ∃ x y : Fin n, x ∈ visited ∧ y ∉ visited ∧ G.Adj x y := by
    intro a b w
    induction w with
    | nil => intro ha hb; exact absurd ha hb
    | @cons a u b hadj tail ih =>
      intro ha hb
      by_cases hu : u ∈ visited
      · exact ih hu hb
      · exact ⟨a, u, ha, hu, hadj⟩
  exact hwalk (hG r v).some hr hv

private theorem length_filter_lt_of_mem_false {α : Type*} {l : List α} {p : α → Bool} {a : α}
    (ha : a ∈ l) (hp : p a = false) :
    (l.filter p).length + 1 ≤ l.length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle := List.length_filter_le p xs
      omega
    · have hih := ih hmem
      rw [List.filter_cons, List.length_cons]
      split_ifs
      · rw [List.length_cons]; omega
      · omega

private structure AlgInv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n) (k : ℕ) (s : AlgState n) : Prop where
  len_edges : s.treeEdges.length = k
  root_mem : r ∈ s.visited
  card_visited : s.visited.card = k + 1
  root_not_target : r ∉ s.treeEdges.map Prod.snd
  nodup_targets : (s.treeEdges.map Prod.snd).Nodup
  visited_eq : ∀ v : Fin n, v ∈ s.visited ↔ v = r ∨ v ∈ s.treeEdges.map Prod.snd
  edges_in_G : ∀ e ∈ s.treeEdges, G.Adj e.1 e.2
  parent_earlier : ∀ j : Fin s.treeEdges.length,
    (s.treeEdges.get j).1 = r ∨
      ∃ i : Fin s.treeEdges.length, i < j ∧ (s.treeEdges.get i).2 = (s.treeEdges.get j).1
  frontier_nodup : s.frontier.Nodup
  frontier_mem : ∀ u v : Fin n, (u, v) ∈ s.frontier ↔ u ∈ s.visited ∧ v ∉ s.visited ∧ G.Adj u v
  frontier_len : s.frontier.length + 2 * k ≤ (k + 1) * G.maxDegree
  scan_bound : s.scanWork ≤ ∑ i ∈ Finset.Icc 1 k, (i * G.maxDegree - (i - 1))
  work_bound : s.work ≤ G.maxDegree +
    ∑ i ∈ Finset.Icc 1 k, (2 * (i * G.maxDegree - (i - 1)) + G.maxDegree)

private theorem algInv_init {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) :
    AlgInv G r 0 (initAlgState G r) where
  len_edges := rfl
  root_mem := Finset.mem_singleton_self r
  card_visited := Finset.card_singleton r
  root_not_target := by simp [initAlgState]
  nodup_targets := by simp [initAlgState]
  visited_eq v := by simp [initAlgState]
  edges_in_G _ h := by cases h
  parent_earlier j := Fin.elim0 j
  frontier_nodup := (nodup_adjList G r).map fun _ _ h ↦ (Prod.mk.inj h).2
  frontier_mem u v := by
    simp only [initAlgState, List.mem_map, Prod.mk.injEq, Finset.mem_singleton, mem_adjList_iff]
    constructor
    · rintro ⟨w, hw, rfl, rfl⟩
      exact ⟨rfl, hw.ne.symm, hw⟩
    · rintro ⟨rfl, _, huv⟩
      exact ⟨v, huv, rfl, rfl⟩
  frontier_len := by
    simp only [initAlgState, List.length_map, mul_zero, add_zero, zero_add, one_mul]
    exact length_adjList_le_maxDegree G r
  scan_bound := by simp [initAlgState]
  work_bound := by
    simp only [initAlgState, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero]
    exact length_adjList_le_maxDegree G r

private theorem algInv_step {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (r : Fin n) (B : ℕ) {k : ℕ} (hk : k + 1 < n) {s : AlgState n}
    (hs : AlgInv G r k s) :
    AlgInv G r (k + 1) (algStep G B s) := by
  have hcut := exists_cut_edge_of_connected hG hs.root_mem (by rw [hs.card_visited]; omega)
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := hcut
  have hmem₀ : (x₀, y₀) ∈ s.frontier := (hs.frontier_mem x₀ y₀).mpr ⟨hx₀, hy₀, hxy₀⟩
  cases hfr : s.frontier with
  | nil => rw [hfr] at hmem₀; cases hmem₀
  | cons e₀ rest =>
    set e := selectBestEdge B s.lvl s.bf e₀ rest with he_def
    set x := e.1
    set y := e.2
    have he_mem : (x, y) ∈ s.frontier := by
      rw [hfr]
      exact selectBestEdge_mem B s.lvl s.bf e₀ rest
    obtain ⟨hx_vis, hy_nvis, hxy_adj⟩ := (hs.frontier_mem x y).mp he_mem
    have hy_ne_r : y ≠ r := fun h ↦ hy_nvis (h ▸ hs.root_mem)
    have hy_not_tgt : y ∉ s.treeEdges.map Prod.snd := fun h ↦
      hy_nvis ((hs.visited_eq y).mpr (Or.inr h))
    have hstep_eq : algStep G B s =
        { treeEdges := s.treeEdges ++ [(x, y)]
          visited := insert y s.visited
          bf := Function.update s.bf x (s.bf x + 1)
          lvl := Function.update s.lvl y (s.lvl x + 1)
          frontier := (s.frontier.filter fun edge ↦ decide (edge.2 ≠ y)) ++
            ((adjList G y).filter fun q ↦ decide (q ∉ insert y s.visited)).map fun q ↦ (y, q)
          work := s.work + 2 * s.frontier.length + (adjList G y).length
          scanWork := s.scanWork + s.frontier.length } := by
      unfold algStep
      simp only [hfr]
      rfl
    rw [hstep_eq]
    have hpruned_len : (s.frontier.filter fun edge ↦ decide (edge.2 ≠ y)).length + 1 ≤
        s.frontier.length :=
      length_filter_lt_of_mem_false he_mem (by simp)
    have hx_in_adjy : x ∈ adjList G y := (mem_adjList_iff G y x).mpr hxy_adj.symm
    have hadded_len : (((adjList G y).filter fun q ↦ decide (q ∉ insert y s.visited)).map
        fun q ↦ (y, q)).length + 1 ≤ G.maxDegree := by
      rw [List.length_map]
      have h1 := length_filter_lt_of_mem_false hx_in_adjy
        (p := fun q ↦ decide (q ∉ insert y s.visited)) (by simp [hx_vis])
      have h2 := length_adjList_le_maxDegree G y
      omega
    have hfr_le_paper : s.frontier.length ≤ (k + 1) * G.maxDegree - k := by
      have h := hs.frontier_len
      omega
    refine
      { len_edges := by simp [hs.len_edges]
        root_mem := Finset.mem_insert_of_mem hs.root_mem
        card_visited := by rw [Finset.card_insert_of_notMem hy_nvis, hs.card_visited]
        root_not_target := by
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, not_or]
          exact ⟨hs.root_not_target, hy_ne_r.symm⟩
        nodup_targets := by
          rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
          refine ⟨hs.nodup_targets, List.nodup_singleton _, ?_⟩
          intro a ha b hb heq
          rw [List.mem_singleton.mp hb] at heq
          rw [heq] at ha
          exact hy_not_tgt ha
        visited_eq := fun v ↦ by
          simp only [Finset.mem_insert, hs.visited_eq, List.map_append, List.map_cons, List.map_nil,
            List.mem_append, List.mem_singleton]
          tauto
        edges_in_G := fun e' he' ↦ by
          rcases List.mem_append.mp he' with h1 | h2
          · exact hs.edges_in_G e' h1
          · rw [List.mem_singleton.mp h2]; exact hxy_adj
        parent_earlier := fun j ↦ by
          by_cases hj : j.1 < s.treeEdges.length
          · have hget_j : (s.treeEdges ++ [(x, y)]).get j = s.treeEdges.get ⟨j.1, hj⟩ := by
              simp [List.getElem_append_left hj]
            rw [hget_j]
            rcases hs.parent_earlier ⟨j.1, hj⟩ with hr_eq | ⟨i, hij, hiu⟩
            · exact Or.inl hr_eq
            · refine Or.inr ⟨⟨i.1, by rw [List.length_append]; omega⟩, ?_, ?_⟩
              · exact Fin.mk_lt_mk.mpr hij
              · rw [List.get_eq_getElem, List.getElem_append_left i.2]
                simpa only [List.get_eq_getElem] using hiu
          · have hjeq : j.1 = s.treeEdges.length := by
              have hlt := j.2; simp at hlt; omega
            have hget_j : (s.treeEdges ++ [(x, y)]).get j = (x, y) := by
              simp [hjeq]
            rw [hget_j]
            rcases (hs.visited_eq x).mp hx_vis with rfl | hx_mem
            · exact Or.inl rfl
            · obtain ⟨e', he', hx_snd⟩ := List.mem_map.mp hx_mem
              obtain ⟨i, hi_eq⟩ := List.mem_iff_get.mp he'
              refine Or.inr ⟨⟨i.1, by rw [List.length_append]; omega⟩, ?_, ?_⟩
              · exact Fin.mk_lt_mk.mpr (by omega)
              · rw [List.get_eq_getElem, List.getElem_append_left i.2]
                exact (congrArg Prod.snd (by simpa only [List.get_eq_getElem] using hi_eq)).trans
                  hx_snd
        frontier_nodup := by
          rw [List.nodup_append]
          refine ⟨hs.frontier_nodup.filter _,
            ((nodup_adjList G y).filter _).map fun _ _ h ↦ (Prod.mk.inj h).2, ?_⟩
          intro e₁ he₁ e₂ he₂ heq
          subst heq
          have h1 := (hs.frontier_mem e₁.1 e₁.2).mp (List.mem_filter.mp he₁).1
          rcases List.mem_map.mp he₂ with ⟨q, _, hq⟩
          have hfst : e₁.1 = y := (Prod.mk.inj hq).1.symm
          exact hy_nvis (hfst ▸ h1.1)
        frontier_mem := fun u v ↦ by
          simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_map,
            Prod.mk.injEq, Finset.mem_insert, not_or, hs.frontier_mem, mem_adjList_iff]
          constructor
          · rintro (⟨⟨hu, hv, huv⟩, hvy⟩ | ⟨q, ⟨hyq, hqy, hqv⟩, rfl, rfl⟩)
            · exact ⟨Or.inr hu, ⟨hvy, hv⟩, huv⟩
            · exact ⟨Or.inl rfl, ⟨hqy, hqv⟩, hyq⟩
          · rintro ⟨rfl | hu, ⟨hvy, hv⟩, huv⟩
            · right; exact ⟨v, ⟨huv, hvy, hv⟩, rfl, rfl⟩
            · left; exact ⟨⟨hu, hv, huv⟩, hvy⟩
        frontier_len := by
          rw [List.length_append]
          have hprev := hs.frontier_len
          have hmax : (k + 1) * G.maxDegree + G.maxDegree = (k + 1 + 1) * G.maxDegree := by
            ring
          omega
        scan_bound := by
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          dsimp only
          have hprev := hs.scan_bound
          omega
        work_bound := by
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          dsimp only
          have hprev := hs.work_bound
          have hdeg := length_adjList_le_maxDegree G y
          omega }

private theorem algInv_runAlg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (r : Fin n) (B : ℕ) :
    ∀ k : ℕ, k ≤ n - 1 → AlgInv G r k (runAlg G r B k) := by
  intro k
  induction k with
  | zero => intro _; exact algInv_init G r
  | succ k ih =>
    intro hk
    exact algInv_step G hG r B (by omega) (ih (by omega))

/-- **Exact Closed-Form Sum Identity (Proof of Lemma 1, `main.tex:386-387`)**:
`∑_{i=1}^{n-1} (i · Δ - (i - 1)) = Δ · (n (n - 1) / 2) - (n - 1) (n - 2) / 2` for `Δ ≥ 1`. -/
theorem sum_frontier_bound_eq (n Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∑ i ∈ Finset.Icc 1 (n - 1), (i * Δ - (i - 1)) =
      Δ * (n * (n - 1) / 2) - (n - 1) * (n - 2) / 2 := by
  suffices h : ∀ k : ℕ,
      ∑ i ∈ Finset.Icc 1 k, (i * Δ - (i - 1)) =
        Δ * ((k + 1) * k / 2) - k * (k - 1) / 2 by
    cases n with
    | zero => simp
    | succ m => simpa using h m
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have htri1 : (k + 2) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1) := by
      have heq : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    have htri2 : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => simp
      | succ m =>
        have heq : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        simp only [Nat.add_sub_cancel]
        rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    have hle1 : k * (k - 1) / 2 ≤ (k + 1) * k / 2 := by omega
    have hle2 : (k + 1) * k / 2 ≤ Δ * ((k + 1) * k / 2) := Nat.le_mul_of_pos_left _ hΔ
    have hle3 : k ≤ (k + 1) * Δ := by
      have : k + 1 ≤ (k + 1) * Δ := Nat.le_mul_of_pos_right _ hΔ
      omega
    have hdist : Δ * ((k + 1) * k / 2 + (k + 1)) = Δ * ((k + 1) * k / 2) + (k + 1) * Δ := by
      ring
    rw [htri1, hdist, Nat.add_sub_cancel]
    omega

/-- **Per-iteration frontier size bound (`main.tex:378-386`)**: after `k` iterations (`k ≤ n - 1`),
`edges_to_add` has at most `(k + 1) * Δ - k` edges. -/
theorem runAlg_frontier_length_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (r : Fin n) (B k : ℕ) (hk : k ≤ n - 1) :
    (runAlg G r B k).frontier.length ≤ (k + 1) * G.maxDegree - k := by
  have h := (algInv_runAlg G hG r B k hk).frontier_len
  omega

/-- **Frontier-scan work bound (Proof of Lemma 1, `main.tex:386`)**: total candidate edge
evaluations across all `n - 1` iterations of Algorithm 1 are bounded by
`∑_{i=1}^{n-1} (i · Δ - (i - 1))`. -/
theorem algorithm1_scanWork_le_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (r : Fin n) (B : ℕ) :
    (algorithm1 G r B).scanWork ≤
      ∑ i ∈ Finset.Icc 1 (n - 1), (i * G.maxDegree - (i - 1)) :=
  (algInv_runAlg G hG r B (n - 1) le_rfl).scan_bound

/-- **Explicit total work bound (`main.tex:371-391`)**: total work of Algorithm 1 (initial build,
frontier scans, frontier pruning, and neighbor scans) is at most `Δ · n²`. -/
theorem algorithm1_work_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (r : Fin n) (B : ℕ) :
    (algorithm1 G r B).work ≤ G.maxDegree * n ^ 2 := by
  unfold algorithm1
  have hw := (algInv_runAlg G hG r B (n - 1) le_rfl).work_bound
  have hsum_le :
      ∑ i ∈ Finset.Icc 1 (n - 1), (2 * (i * G.maxDegree - (i - 1)) + G.maxDegree) ≤
        ∑ i ∈ Finset.Icc 1 (n - 1), (2 * (i * G.maxDegree) + G.maxDegree) :=
    Finset.sum_le_sum fun i _ ↦ by omega
  have hsum_eval : ∀ k : ℕ,
      ∑ i ∈ Finset.Icc 1 k, (2 * (i * G.maxDegree) + G.maxDegree) =
        G.maxDegree * (k * (k + 2)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      ring
  have h1 := hw.trans (Nat.add_le_add_left hsum_le G.maxDegree)
  rw [hsum_eval (n - 1)] at h1
  cases n with
  | zero => exact Fin.elim0 r
  | succ m =>
    simp only [Nat.add_sub_cancel] at h1 ⊢
    have halg : G.maxDegree + G.maxDegree * (m * (m + 2)) = G.maxDegree * (m + 1) ^ 2 := by ring
    omega

end LoopInvariants

/-! ### Correctness of Algorithm 1, Lemma 1, and End-to-End QAOA Integration -/

section Lemma1

private theorem lt_of_isAncestor_ne_treeOfParent {m : ℕ} (p : Fin (m + 1) → Fin (m + 1))
    (hp : ∀ i : Fin (m + 1), i ≠ 0 → p i < i) {a b : Fin (m + 1)}
    (hanc : (isTree_treeOfParent p hp).IsAncestor 0 a b) (hne : a ≠ b) :
    a < b := by
  suffices h : ∀ k : ℕ, ∀ b : Fin (m + 1), b.1 = k →
      (isTree_treeOfParent p hp).IsAncestor 0 a b → a ≠ b → a < b from
    h b.1 b rfl hanc hne
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro b hb hanc hne
    by_cases hb0 : b = 0
    · rw [hb0, IsTree.isAncestor_root_iff] at hanc
      exact absurd (hanc.trans hb0.symm) hne
    · rw [(isTree_treeOfParent p hp).isAncestor_iff_eq_or_isAncestor_treeParent hb0] at hanc
      rcases hanc with rfl | hanc_p
      · exact absurd rfl hne
      · rw [treeParent_treeOfParent p hp hb0] at hanc_p
        have hlt_pb : p b < b := hp b hb0
        by_cases hap : a = p b
        · exact hap ▸ hlt_pb
        · exact (ih (p b).1 (hb ▸ Fin.lt_def.mp hlt_pb) (p b) rfl hanc_p hap).trans hlt_pb

private theorem algorithm1_tree_and_order {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (r : Fin n) (B : ℕ) :
    ∃ hST : IsSpanningTree G (algorithm1Tree G r B),
      ValidTreeEdgeOrder hST.isTree r (algorithm1 G r B).treeEdges := by
  cases n with
  | zero => exact Fin.elim0 r
  | succ m =>
    have hinv := algInv_runAlg G hG r B m (by simp)
    set s := algorithm1 G r B with hs_def
    have hs_eq : s = runAlg G r B m := rfl
    rw [← hs_eq] at hinv
    have hlen_edges : s.treeEdges.length = m := hinv.len_edges
    -- Build the discovery-order bijection `σ : Fin (m + 1) ≃ Fin (m + 1)`
    let order : List (Fin (m + 1)) := r :: s.treeEdges.map Prod.snd
    have horder_len : order.length = m + 1 := by simp [order, hlen_edges]
    have horder_nd : order.Nodup :=
      List.nodup_cons.mpr ⟨hinv.root_not_target, hinv.nodup_targets⟩
    let σFun : Fin (m + 1) → Fin (m + 1) := fun i ↦ order.get ⟨i.1, by omega⟩
    have hσ_inj : Function.Injective σFun := by
      intro i j hij
      have hnd := List.nodup_iff_injective_get.mp horder_nd
      have hidx := hnd hij
      have hval : i.1 = j.1 := congrArg (fun k : Fin order.length ↦ k.1) hidx
      exact Fin.ext hval
    let σ : Fin (m + 1) ≃ Fin (m + 1) :=
      Equiv.ofBijective σFun ((Finite.injective_iff_bijective).mp hσ_inj)
    have hσ0 : σ 0 = r := rfl
    have hσ_succ : ∀ j : Fin s.treeEdges.length,
        σ ⟨j.1 + 1, by have := j.2; omega⟩ = (s.treeEdges.get j).2 := by
      intro j
      change (r :: s.treeEdges.map Prod.snd)[j.1 + 1]'(by simp [hlen_edges]; omega) = _
      simp
    -- Define strictly decreasing parent map `p` on discovery indices
    let p : Fin (m + 1) → Fin (m + 1) := fun i ↦
      if h : i.1 = 0 then 0
      else σ.symm (s.treeEdges.get ⟨i.1 - 1, by omega⟩).1
    have hp : ∀ i : Fin (m + 1), i ≠ 0 → p i < i := by
      intro i hi
      have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp only [p, dite_eq_right hi0]
      let j : Fin s.treeEdges.length := ⟨i.1 - 1, by omega⟩
      rcases hinv.parent_earlier j with hr_eq | ⟨i', hi'j, hi'u⟩
      · have h0 : σ.symm (s.treeEdges.get j).1 = 0 := by rw [hr_eq, ← hσ0, Equiv.symm_apply_apply]
        rw [h0]
        exact Fin.pos_iff_ne_zero.mpr hi
      · have heq : (s.treeEdges.get j).1 = σ ⟨i'.1 + 1, by have := i'.2; omega⟩ := by
          rw [hσ_succ i', hi'u]
        rw [heq, Equiv.symm_apply_apply]
        exact Fin.mk_lt_mk.mpr (by have : i'.1 < i.1 - 1 := hi'j; omega)
    -- `σ` is a graph isomorphism `treeOfParent p hp ≃g algorithm1Tree G r B`
    have hiso_adj : ∀ a b : Fin (m + 1),
        (algorithm1Tree G r B).Adj (σ a) (σ b) ↔ (treeOfParent p hp).Adj a b := by
      intro a b
      rw [algorithm1Tree, edgesGraph_adj, treeOfParent_adj]
      have hdir : ∀ u v : Fin (m + 1), (σ u, σ v) ∈ s.treeEdges ↔ v ≠ 0 ∧ p v = u := by
        intro u v
        constructor
        · intro hmem
          obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
          have hv_eq : σ v = σ ⟨j.1 + 1, by have := j.2; omega⟩ := by
            rw [hσ_succ j, hj]
          have hv_idx : v = ⟨j.1 + 1, by have := j.2; omega⟩ := σ.injective hv_eq
          refine ⟨by rw [hv_idx]; intro h; simp at h, ?_⟩
          have hv0 : v.1 ≠ 0 := by rw [hv_idx]; simp
          simp only [p, dite_eq_right hv0]
          have hj_eq : (⟨v.1 - 1, by omega⟩ : Fin s.treeEdges.length) = j := by
            ext
            change v.1 - 1 = j.1
            rw [hv_idx]
            simp
          rw [hj_eq, hj, Equiv.symm_apply_apply]
        · rintro ⟨hv0, rfl⟩
          have hv0' : v.1 ≠ 0 := fun h ↦ hv0 (Fin.ext h)
          let j : Fin s.treeEdges.length := ⟨v.1 - 1, by omega⟩
          have hfst : σ (p v) = (s.treeEdges.get j).1 := by
            simp only [p, dite_eq_right hv0', Equiv.apply_symm_apply, j]
          have hsnd : σ v = (s.treeEdges.get j).2 := by
            have hv_eq : v = ⟨j.1 + 1, by have := j.2; omega⟩ := by ext; simp [j]; omega
            rw [hv_eq, hσ_succ j]
          rw [hfst, hsnd]
          exact List.get_mem s.treeEdges j
      constructor
      · rintro ⟨_, h1 | h2⟩
        · exact Or.inr ((hdir a b).mp h1)
        · exact Or.inl ((hdir b a).mp h2)
      · rintro (⟨ha, hpa⟩ | ⟨hb, hpb⟩)
        · refine ⟨fun heq ↦ ?_, Or.inr ((hdir b a).mpr ⟨ha, hpa⟩)⟩
          have hab : a = b := σ.injective heq
          have hlt := hp a ha; rw [hpa, ← hab] at hlt; exact lt_irrefl a hlt
        · refine ⟨fun heq ↦ ?_, Or.inl ((hdir a b).mpr ⟨hb, hpb⟩)⟩
          have hab : a = b := σ.injective heq
          have hlt := hp b hb; rw [hpb, hab] at hlt; exact lt_irrefl b hlt
    let iso : treeOfParent p hp ≃g algorithm1Tree G r B :=
      { toEquiv := σ
        map_rel_iff' := hiso_adj _ _ }
    have hT : (algorithm1Tree G r B).IsTree :=
      (iso.isTree_iff).mp (isTree_treeOfParent p hp)
    have hle : algorithm1Tree G r B ≤ G := by
      intro u v huv
      rcases (edgesGraph_adj s.treeEdges u v).mp huv with ⟨_, h1 | h2⟩
      · exact hinv.edges_in_G (u, v) h1
      · exact (hinv.edges_in_G (v, u) h2).symm
    have hST : IsSpanningTree G (algorithm1Tree G r B) := ⟨hle, hT⟩
    -- Transfer ancestor and child relations along `iso`
    have hiso_anc : ∀ a b : Fin (m + 1),
        (isTree_treeOfParent p hp).IsAncestor 0 a b ↔ hT.IsAncestor r (σ a) (σ b) := by
      intro a b
      rw [(isTree_treeOfParent p hp).isAncestor_iff_dist_add_dist_eq,
        hT.isAncestor_iff_dist_add_dist_eq]
      have hd : ∀ x y : Fin (m + 1), (treeOfParent p hp).dist x y =
          (algorithm1Tree G r B).dist (σ x) (σ y) := fun x y ↦ (iso.dist_eq x y).symm
      rw [hd 0 a, hd a b, hd 0 b, hσ0]
    have hiso_child : ∀ a b : Fin (m + 1),
        (isTree_treeOfParent p hp).IsChild 0 a b ↔ hT.IsChild r (σ a) (σ b) := by
      intro a b
      rw [IsTree.isChild_def, IsTree.isChild_def, hiso_anc, ← hiso_adj]
    -- Establish `ValidTreeEdgeOrder hT r s.treeEdges`
    have hisChild : ∀ e ∈ s.treeEdges, hT.IsChild r e.1 e.2 := by
      intro e he
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp he
      have hb_ne : (⟨j.1 + 1, by have := j.2; omega⟩ : Fin (m + 1)) ≠ 0 := by
        intro h; simp at h
      have hchild_p : (isTree_treeOfParent p hp).IsChild 0
          (p ⟨j.1 + 1, by have := j.2; omega⟩) ⟨j.1 + 1, by have := j.2; omega⟩ :=
        (isChild_treeOfParent_iff p hp).mpr ⟨hb_ne, rfl⟩
      have hchild_T := (hiso_child _ _).mp hchild_p
      have hfst : σ (p ⟨j.1 + 1, by have := j.2; omega⟩) = e.1 := by
        simp only [p, show ¬ (j.1 + 1 = 0) by omega, ↓reduceDIte, Nat.add_sub_cancel,
          Equiv.apply_symm_apply, hj]
      have hsnd : σ ⟨j.1 + 1, by have := j.2; omega⟩ = e.2 := by
        rw [hσ_succ j, hj]
      rwa [hfst, hsnd] at hchild_T
    have hcovers : ∀ v : Fin (m + 1), v ≠ r → v ∈ s.treeEdges.map Prod.snd := by
      intro v hv
      have hvis_univ : s.visited = Finset.univ :=
        Finset.eq_univ_of_card s.visited (by rw [hinv.card_visited, Fintype.card_fin])
      have hv_mem : v ∈ s.visited := hvis_univ ▸ Finset.mem_univ v
      exact ((hinv.visited_eq v).mp hv_mem).resolve_left hv
    refine ⟨hST, hisChild, hinv.nodup_targets, hcovers, ?_⟩
    intro i j hanc
    obtain ⟨hanc_c, hne_e⟩ := (isAncestorEdge_iff_strict_child hT).mp hanc
    simp only [edgeChild_parentEdge] at hanc_c
    let ai : Fin (m + 1) := ⟨i.1 + 1, by have := i.2; omega⟩
    let aj : Fin (m + 1) := ⟨j.1 + 1, by have := j.2; omega⟩
    have hanc_p : (isTree_treeOfParent p hp).IsAncestor 0 ai aj := by
      rw [hiso_anc, hσ_succ i, hσ_succ j]
      exact hanc_c
    have hne_a : ai ≠ aj := by
      intro ha
      apply hne_e
      have hij : i = j := Fin.ext (by have := congrArg Fin.val ha; simp [ai, aj] at this; omega)
      subst hij
      rfl
    have hlt := lt_of_isAncestor_ne_treeOfParent p hp hanc_p hne_a
    exact Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hlt; simp [ai, aj] at this; omega)

/-- **Correctness of Algorithm 1 (Lemma 1, `main.tex:371-373`)**: for any connected finite graph
`G` on `n` vertices, any root `r`, and any branching threshold `B`, Algorithm 1 returns a rooted
spanning tree of `G`. -/
theorem algorithm1_isSpanningTree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (r : Fin n) (B : ℕ) :
    IsSpanningTree G (algorithm1Tree G r B) :=
  (algorithm1_tree_and_order G hG r B).1

/-- The edge list emitted by Algorithm 1 satisfies Conditions (i) and (ii) of Section 2.2
(`ValidTreeEdgeOrder`). -/
theorem algorithm1_validTreeEdgeOrder {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (r : Fin n) (B : ℕ) :
    ValidTreeEdgeOrder (algorithm1_isSpanningTree G hG r B).isTree r
      (algorithm1 G r B).treeEdges :=
  (algorithm1_tree_and_order G hG r B).2

/-- The spanning tree produced by Algorithm 1 satisfies the conditions of Problem 1
(`AncestorEdgeColorable` and `TreeStepSchedule` in `n - 1` colors/steps, `main.tex:372`). -/
theorem algorithm1_satisfies_problem1 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (r : Fin n) (B : ℕ) :
    AncestorEdgeColorable (algorithm1_isSpanningTree G hG r B).isTree r (n - 1) ∧
      Nonempty (TreeStepSchedule (algorithm1_isSpanningTree G hG r B).isTree r (n - 1)) := by
  have h1 := ancestorEdgeColorable_card_sub_one (algorithm1_isSpanningTree G hG r B).isTree r
  have h2 := exists_treeStepSchedule_card_sub_one (algorithm1_isSpanningTree G hG r B).isTree r
  rw [Fintype.card_fin] at h1 h2
  exact ⟨h1, h2⟩

/-- **Asymptotic Complexity of Algorithm 1 (Lemma 1, `main.tex:371-391`)**: over any family of
connected finite graphs along any filter `l`, the work of Algorithm 1 is `O(Δ · n²)`. -/
theorem algorithm1_work_isBigO {α : Type*} (l : Filter α)
    (n : α → ℕ) (G : ∀ a, SimpleGraph (Fin (n a))) [∀ a, DecidableRel (G a).Adj]
    (hG : ∀ a, (G a).Connected) (r : ∀ a, Fin (n a)) (B : α → ℕ) :
    (fun a ↦ ((algorithm1 (G a) (r a) (B a)).work : ℝ)) =O[l]
      (fun a ↦ ((G a).maxDegree : ℝ) * (n a : ℝ) ^ 2) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun a ↦ ?_)
  have hw : (algorithm1 (G a) (r a) (B a)).work ≤ (G a).maxDegree * (n a) ^ 2 :=
    algorithm1_work_le (G a) (hG a) (r a) (B a)
  have hcast : ((algorithm1 (G a) (r a) (B a)).work : ℝ) ≤
      ((G a).maxDegree : ℝ) * (n a : ℝ) ^ 2 := by
    exact_mod_cast hw
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
  exact hcast

/-- **Sparse Graph Corollary (`main.tex:393`)**: when the maximum degree is bounded (`Δ ≤ C`),
Algorithm 1 runs in `O(n²)` work. -/
theorem algorithm1_work_isBigO_sparse {α : Type*} (l : Filter α) (C : ℕ)
    (n : α → ℕ) (G : ∀ a, SimpleGraph (Fin (n a))) [∀ a, DecidableRel (G a).Adj]
    (hG : ∀ a, (G a).Connected) (hΔ : ∀ a, (G a).maxDegree ≤ C)
    (r : ∀ a, Fin (n a)) (B : α → ℕ) :
    (fun a ↦ ((algorithm1 (G a) (r a) (B a)).work : ℝ)) =O[l]
      (fun a ↦ (n a : ℝ) ^ 2) := by
  refine IsBigO.of_bound (C : ℝ) (Eventually.of_forall fun a ↦ ?_)
  have hw : (algorithm1 (G a) (r a) (B a)).work ≤ C * (n a) ^ 2 :=
    (algorithm1_work_le (G a) (hG a) (r a) (B a)).trans (Nat.mul_le_mul_right _ (hΔ a))
  have hcast : ((algorithm1 (G a) (r a) (B a)).work : ℝ) ≤ (C : ℝ) * (n a : ℝ) ^ 2 := by
    exact_mod_cast hw
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hcast

/-- **Dense Graph Corollary (`main.tex:393`)**: unconditionally (since `Δ ≤ n`), Algorithm 1 runs
in `O(n³)` work. -/
theorem algorithm1_work_isBigO_dense {α : Type*} (l : Filter α)
    (n : α → ℕ) (G : ∀ a, SimpleGraph (Fin (n a))) [∀ a, DecidableRel (G a).Adj]
    (hG : ∀ a, (G a).Connected) (r : ∀ a, Fin (n a)) (B : α → ℕ) :
    (fun a ↦ ((algorithm1 (G a) (r a) (B a)).work : ℝ)) =O[l]
      (fun a ↦ (n a : ℝ) ^ 3) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun a ↦ ?_)
  have hΔ : (G a).maxDegree ≤ n a := by
    have : Nonempty (Fin (n a)) := ⟨r a⟩
    have h := (G a).maxDegree_lt_card_verts
    rw [Fintype.card_fin] at h
    exact le_of_lt h
  have hw : (algorithm1 (G a) (r a) (B a)).work ≤ (n a) ^ 3 := by
    calc (algorithm1 (G a) (r a) (B a)).work
        ≤ (G a).maxDegree * (n a) ^ 2 := algorithm1_work_le (G a) (hG a) (r a) (B a)
      _ ≤ (n a) * (n a) ^ 2 := Nat.mul_le_mul_right _ hΔ
      _ = (n a) ^ 3 := by ring
  have hcast : ((algorithm1 (G a) (r a) (B a)).work : ℝ) ≤ (n a : ℝ) ^ 3 := by
    exact_mod_cast hw
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
  exact hcast

/-- **Full Combined Statement of Lemma 1 (`main.tex:371-391`)**: Algorithm 1 finds a rooted
spanning tree of `G` satisfying Problem 1's conditions and Section 2.2's ordering conditions with
scan work at most `∑_{i=1}^{n-1} (i · Δ - (i - 1))` and total work at most `Δ · n²`. -/
theorem lemma_1_algorithm1_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (r : Fin n) (B : ℕ) :
    ∃ hST : IsSpanningTree G (algorithm1Tree G r B),
      AncestorEdgeColorable hST.isTree r (n - 1) ∧
        Nonempty (TreeStepSchedule hST.isTree r (n - 1)) ∧
        ValidTreeEdgeOrder hST.isTree r (algorithm1 G r B).treeEdges ∧
        (algorithm1 G r B).scanWork ≤
          ∑ i ∈ Finset.Icc 1 (n - 1), (i * G.maxDegree - (i - 1)) ∧
        (algorithm1 G r B).work ≤ G.maxDegree * n ^ 2 := by
  refine ⟨algorithm1_isSpanningTree G hG r B,
    (algorithm1_satisfies_problem1 G hG r B).1,
    (algorithm1_satisfies_problem1 G hG r B).2,
    algorithm1_validTreeEdgeOrder G hG r B,
    algorithm1_scanWork_le_sum G hG r B,
    algorithm1_work_le G hG r B⟩

/-- **End-to-End Ansatz Circuit Guarantee (`main.tex:102, 128, 176-206, 371-373`)**:
using the rooted spanning tree emitted by Algorithm 1, removing the first CNOT on all `n - 1`
tree edges yields a quantum circuit that produces the **exact same state** as the traditional
QAOA ansatz on `|+⟩^{⊗ n}` while using `n - 1` fewer CNOT gates. -/
theorem algorithm1_ansatz_equiv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (r : Fin n) (B : ℕ) (R : List (Fin n × Fin n))
    (hR : ∀ e ∈ R, e.1 ≠ e.2) (θ : ℝ) :
    (reducedEdgeListCircuit (algorithm1 G r B).treeEdges θ ++ fullEdgeListCircuit R θ).eval
        (uniformSuperposition n) =
      (fullEdgeListCircuit (algorithm1 G r B).treeEdges θ ++ fullEdgeListCircuit R θ).eval
        (uniformSuperposition n) ∧
      cnotCount (reducedEdgeListCircuit (algorithm1 G r B).treeEdges θ ++
          fullEdgeListCircuit R θ) + (n - 1) =
        cnotCount (fullEdgeListCircuit (algorithm1 G r B).treeEdges θ ++
          fullEdgeListCircuit R θ) := by
  have hord := algorithm1_validTreeEdgeOrder G hG r B
  exact ⟨ansatz_cnot_reduction_eval_eq (algorithm1_isSpanningTree G hG r B).isTree r
      (algorithm1 G r B).treeEdges R hord θ,
    optimizedAnsatzCircuit_cnotCount (algorithm1_isSpanningTree G hG r B).isTree r
      (algorithm1 G r B).treeEdges R hord hR θ⟩

end Lemma1

/-! ### Non-Degenerate Joint Witnesses and Line 9 Formalization Note -/

section Witnesses

/-- Non-degenerate joint witness on the 6-vertex cycle `C_6` (`Fig. 3`, `main.tex:187-204`,
`B = 3`): unconditionally inhabits all hypotheses of Lemma 1 and the CNOT-reduction theorem. -/
theorem witness_cycleGraph6 (θ : ℝ) :
    ∃ hST : IsSpanningTree (cycleGraph 6) (algorithm1Tree (cycleGraph 6) 0 3),
      AncestorEdgeColorable hST.isTree 0 5 ∧
        Nonempty (TreeStepSchedule hST.isTree 0 5) ∧
        ValidTreeEdgeOrder hST.isTree 0 (algorithm1 (cycleGraph 6) 0 3).treeEdges ∧
        (algorithm1 (cycleGraph 6) 0 3).work ≤ (cycleGraph 6).maxDegree * 6 ^ 2 ∧
        (reducedEdgeListCircuit (algorithm1 (cycleGraph 6) 0 3).treeEdges θ).eval
            (uniformSuperposition 6) =
          (fullEdgeListCircuit (algorithm1 (cycleGraph 6) 0 3).treeEdges θ).eval
            (uniformSuperposition 6) ∧
        cnotCount (reducedEdgeListCircuit (algorithm1 (cycleGraph 6) 0 3).treeEdges θ) + 5 =
          cnotCount (fullEdgeListCircuit (algorithm1 (cycleGraph 6) 0 3).treeEdges θ) := by
  have hconn : (cycleGraph 6).Connected := connected_cycleGraph_add_one (n := 5)
  obtain ⟨hST, hcol, hsched, hord, _, hwork⟩ := lemma_1_algorithm1_spec (cycleGraph 6) hconn 0 3
  have hans := algorithm1_ansatz_equiv (cycleGraph 6) hconn 0 3 [] (by simp) θ
  simp only [fullEdgeListCircuit_nil, List.append_nil] at hans
  exact ⟨hST, hcol, hsched, hord, hwork, hans.1, hans.2⟩

/-- Non-degenerate joint witness on the complete graph `K_4` (`Sec. 5`, `main.tex:482`, `B = 2`):
unconditionally inhabits all hypotheses of Lemma 1 and the CNOT-reduction theorem on a dense
non-bipartite cyclic graph. -/
theorem witness_completeGraph4 (θ : ℝ) :
    ∃ hST : IsSpanningTree (⊤ : SimpleGraph (Fin 4))
        (algorithm1Tree (⊤ : SimpleGraph (Fin 4)) 0 2),
      AncestorEdgeColorable hST.isTree 0 3 ∧
        Nonempty (TreeStepSchedule hST.isTree 0 3) ∧
        ValidTreeEdgeOrder hST.isTree 0
          (algorithm1 (⊤ : SimpleGraph (Fin 4)) 0 2).treeEdges ∧
        (algorithm1 (⊤ : SimpleGraph (Fin 4)) 0 2).work ≤
          (⊤ : SimpleGraph (Fin 4)).maxDegree * 4 ^ 2 ∧
        (reducedEdgeListCircuit
            (algorithm1 (⊤ : SimpleGraph (Fin 4)) 0 2).treeEdges θ).eval
            (uniformSuperposition 4) =
          (fullEdgeListCircuit
            (algorithm1 (⊤ : SimpleGraph (Fin 4)) 0 2).treeEdges θ).eval
            (uniformSuperposition 4) ∧
        cnotCount (reducedEdgeListCircuit
            (algorithm1 (⊤ : SimpleGraph (Fin 4)) 0 2).treeEdges θ) + 3 =
          cnotCount (fullEdgeListCircuit
            (algorithm1 (⊤ : SimpleGraph (Fin 4)) 0 2).treeEdges θ) := by
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected := SimpleGraph.connected_top
  obtain ⟨hST, hcol, hsched, hord, _, hwork⟩ :=
    lemma_1_algorithm1_spec (⊤ : SimpleGraph (Fin 4)) hconn 0 2
  have hans := algorithm1_ansatz_equiv (⊤ : SimpleGraph (Fin 4)) hconn 0 2 [] (by simp) θ
  simp only [fullEdgeListCircuit_nil, List.append_nil] at hans
  exact ⟨hST, hcol, hsched, hord, hwork, hans.1, hans.2⟩

/-- **Formalization Note Witness (`main.tex:334, 350`)**: because Line 9 of Algorithm 1 initializes
`c = 0` rather than `-∞`, whenever all candidate frontier edges satisfy `u_{bf} > B` (so all
costs are negative), the inner `if cost > c` guard never triggers and `selectBestEdge` keeps the
first frontier edge `e₀` even when a later candidate has strictly higher (less negative) cost. -/
theorem selectBestEdge_zero_init_negative_note :
    let lvl : Fin 6 → ℕ := fun u ↦ if u = 0 then 0 else 2
    let bf : Fin 6 → ℕ := fun _ ↦ 2
    vertexCost 6 (lvl 0) 1 (bf 0) < vertexCost 6 (lvl 1) 1 (bf 1) ∧
      selectBestEdge (n := 6) 1 lvl bf (0, 2) [(1, 3)] = (0, 2) := by
  constructor
  · decide
  · decide

end Witnesses

end Papers.arxiv_2110_04637

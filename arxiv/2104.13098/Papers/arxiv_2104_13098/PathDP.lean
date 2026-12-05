module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Angriman, Henning Meyerhenke,
   Christian Schulz, Bora Uçar, "Fully-dynamic Weighted Matching Approximation in Practice",
   arXiv:2104.13098, https://arxiv.org/abs/2104.13098. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13098.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Dynamic Programming for Maximum Weight Matching on Paths (Algorithm 1)

Formalization of Algorithm 1 (`algo:dynprog`, `main.tex:975-990`, after Maue and Sanders 2007)
and path-replacement feasibility (`main.tex:524`, `538-543`) for `arXiv:2104.13098`.

## Main definitions

* `Papers.«arxiv-2104.13098».IsPathIndexMatching`: non-consecutive subset of edge indices on a
  path of length `k`.
* `Papers.«arxiv-2104.13098».pathDPState`: exact DP recurrence `(W[k], M[k])` of Algorithm 1.
* `Papers.«arxiv-2104.13098».pathDPSubgraph`: matching subgraph selected by Algorithm 1 on a
  simple path `p : G.Walk u v`.
* `Papers.«arxiv-2104.13098».IsPathIsolatedFromMatching`: invariant that no vertex on `p` is
  incident to a matched edge outside `p` (`main.tex:524`).
* `Papers.«arxiv-2104.13098».replaceOnPath`: path-replacement step of `\dynrand`
  (`main.tex:538-540`).

## Main results

* `Papers.«arxiv-2104.13098».pathDPState_valid`, `pathDPState_weight`, `pathDPState_optimal`:
  correctness and optimality of Algorithm 1 on indexed edge weights.
* `Papers.«arxiv-2104.13098».pathDPSubgraph_isMatching`, `pathDPSubgraph_optimal`: Algorithm 1
  computes an optimal matching on any simple path `p` with nonnegative edge weights.
* `Papers.«arxiv-2104.13098».replaceOnPath_isMatching`, `replaceOnPath_weight_ge`: replacing the
  matching on an isolated path yields a feasible matching of non-decreasing weight.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2104_13098

variable {V : Type*}

/-! ### Indexed Dynamic Programming Recurrence (`algo:dynprog`, `main.tex:975-990`) -/

/-- A subset `S ⊆ {0, ..., k - 1}` of edge indices on a path of `k` edges forms a valid path
matching iff it contains no two consecutive indices. -/
def IsPathIndexMatching (k : ℕ) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, i < k) ∧ (∀ i ∈ S, i + 1 ∉ S)

theorem isPathIndexMatching_empty (k : ℕ) : IsPathIndexMatching k ∅ :=
  ⟨by simp, by simp⟩

theorem isPathIndexMatching_singleton_zero (k : ℕ) (hk : 1 ≤ k) :
    IsPathIndexMatching k {0} := by
  refine ⟨fun i hi ↦ ?_, fun i hi h1 ↦ ?_⟩
  · simp only [Finset.mem_singleton] at hi; omega
  · simp only [Finset.mem_singleton] at hi h1; omega

theorem isPathIndexMatching_mono {k₁ k₂ : ℕ} {S : Finset ℕ} (h : IsPathIndexMatching k₁ S)
    (hle : k₁ ≤ k₂) : IsPathIndexMatching k₂ S :=
  ⟨fun i hi ↦ lt_of_lt_of_le (h.1 i hi) hle, h.2⟩

theorem isPathIndexMatching_insert {k : ℕ} {S : Finset ℕ} (h : IsPathIndexMatching k S) :
    IsPathIndexMatching (k + 2) (insert (k + 1) S) := by
  refine ⟨fun i hi ↦ ?_, fun i hi h1 ↦ ?_⟩
  · rcases Finset.mem_insert.mp hi with rfl | hiS
    · omega
    · have := h.1 i hiS; omega
  · rcases Finset.mem_insert.mp hi with rfl | hiS
    · rcases Finset.mem_insert.mp h1 with hEq | hS
      · omega
      · have := h.1 _ hS; omega
    · rcases Finset.mem_insert.mp h1 with hEq | hS
      · have := h.1 i hiS; omega
      · exact h.2 i hiS hS

/-- Exact dynamic programming recurrence of Algorithm 1 (`algo:dynprog`, `main.tex:975-990`):
returns `(W[k], M[k])` for the first `k` edges with weights `wt 0, ..., wt (k - 1)`. -/
noncomputable def pathDPState (wt : ℕ → ℝ) : ℕ → ℝ × Finset ℕ
  | 0 => (0, ∅)
  | 1 => (wt 0, {0})
  | i + 2 =>
    let p2 := pathDPState wt i
    let p1 := pathDPState wt (i + 1)
    if wt (i + 1) + p2.1 > p1.1 then
      (wt (i + 1) + p2.1, insert (i + 1) p2.2)
    else
      p1

theorem pathDPState_zero (wt : ℕ → ℝ) : pathDPState wt 0 = (0, ∅) := by
  rw [pathDPState]

theorem pathDPState_one (wt : ℕ → ℝ) : pathDPState wt 1 = (wt 0, {0}) := by
  rw [pathDPState]

theorem pathDPState_add_two (wt : ℕ → ℝ) (i : ℕ) :
    pathDPState wt (i + 2) =
      if wt (i + 1) + (pathDPState wt i).1 > (pathDPState wt (i + 1)).1 then
        (wt (i + 1) + (pathDPState wt i).1, insert (i + 1) (pathDPState wt i).2)
      else
        pathDPState wt (i + 1) := by
  rw [pathDPState]

/-- The edge-index set `M[k]` produced by Algorithm 1 is always a valid path index matching. -/
theorem pathDPState_valid (wt : ℕ → ℝ) (k : ℕ) :
    IsPathIndexMatching k (pathDPState wt k).2 := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [pathDPState_zero]; exact isPathIndexMatching_empty 0
    | 1 => rw [pathDPState_one]; exact isPathIndexMatching_singleton_zero 1 le_rfl
    | i + 2 =>
      rw [pathDPState_add_two]
      split_ifs
      · exact isPathIndexMatching_insert (ih i (by omega))
      · exact isPathIndexMatching_mono (ih (i + 1) (by omega)) (by omega)

/-- The weight `W[k]` computed by Algorithm 1 equals the sum of weights of `M[k]`. -/
theorem pathDPState_weight (wt : ℕ → ℝ) (k : ℕ) :
    (pathDPState wt k).1 = ∑ j ∈ (pathDPState wt k).2, wt j := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [pathDPState_zero]
    | 1 => simp [pathDPState_one]
    | i + 2 =>
      rw [pathDPState_add_two]
      split_ifs
      · have hvalid := pathDPState_valid wt i
        have hnotmem : i + 1 ∉ (pathDPState wt i).2 := fun hm ↦ by
          have := hvalid.1 _ hm; omega
        rw [Finset.sum_insert hnotmem, ih i (by omega)]
      · exact ih (i + 1) (by omega)

/-- Optimality of Algorithm 1 (`algo:dynprog`, `main.tex:542-543`, `975-990`): when edge weights
are nonnegative, `W[k]` is at least the weight of every valid path index matching on
`{0, ..., k - 1}`. -/
theorem pathDPState_optimal (wt : ℕ → ℝ) (k : ℕ) (hwt : ∀ j < k, 0 ≤ wt j)
    {S : Finset ℕ} (hS : IsPathIndexMatching k S) :
    ∑ j ∈ S, wt j ≤ (pathDPState wt k).1 := by
  induction k using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    match n with
    | 0 =>
      have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
        Nat.not_lt_zero j (hS.1 j hj)
      simp [hSe, pathDPState_zero]
    | 1 =>
      rw [pathDPState_one]
      by_cases h0 : 0 ∈ S
      · have hSeq : S = {0} := by
          ext j
          simp only [Finset.mem_singleton]
          exact ⟨fun hj ↦ by have := hS.1 j hj; omega, fun hj ↦ hj ▸ h0⟩
        simp [hSeq]
      · have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
          have := hS.1 j hj
          have hj0 : j = 0 := by omega
          exact h0 (hj0 ▸ hj)
        simp [hSe, hwt 0 (by omega)]
    | i + 2 =>
      rw [pathDPState_add_two]
      have hge1 : (pathDPState wt (i + 1)).1 ≤
          (if wt (i + 1) + (pathDPState wt i).1 > (pathDPState wt (i + 1)).1 then
            (wt (i + 1) + (pathDPState wt i).1, insert (i + 1) (pathDPState wt i).2)
          else pathDPState wt (i + 1)).1 := by
        split_ifs with h <;> linarith
      have hge2 : wt (i + 1) + (pathDPState wt i).1 ≤
          (if wt (i + 1) + (pathDPState wt i).1 > (pathDPState wt (i + 1)).1 then
            (wt (i + 1) + (pathDPState wt i).1, insert (i + 1) (pathDPState wt i).2)
          else pathDPState wt (i + 1)).1 := by
        split_ifs with h <;> linarith
      by_cases hmem : i + 1 ∈ S
      · let S' := S.erase (i + 1)
        have hS' : IsPathIndexMatching i S' := by
          refine ⟨fun j hj ↦ ?_, fun j hj h1 ↦ ?_⟩
          · have hjS : j ∈ S := Finset.mem_of_mem_erase hj
            have hne : j ≠ i + 1 := Finset.ne_of_mem_erase hj
            have hlt := hS.1 j hjS
            have hne' : j ≠ i := by
              intro heq; subst heq; exact hS.2 j hjS hmem
            omega
          · exact hS.2 j (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase h1)
        have hsum : ∑ j ∈ S, wt j = wt (i + 1) + ∑ j ∈ S', wt j :=
          (Finset.add_sum_erase S wt hmem).symm
        have hih := ih i (by omega) (fun j hj ↦ hwt j (by omega)) hS'
        linarith
      · have hS1 : IsPathIndexMatching (i + 1) S := by
          refine ⟨fun j hj ↦ ?_, hS.2⟩
          have hlt := hS.1 j hj
          have hne : j ≠ i + 1 := fun h ↦ hmem (h ▸ hj)
          omega
        have hih := ih (i + 1) (by omega) (fun j hj ↦ hwt j (by omega)) hS1
        linarith

/-! ### Lifting Algorithm 1 to Graph Paths -/

/-- Edge weight at index `i` along a walk `p` (0 for out-of-range indices). -/
noncomputable def walkEdgeWeight {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V}
    (p : G.Walk u v) (i : ℕ) : ℝ :=
  if h : i < p.length then w (p.edges[i]'(p.length_edges ▸ h)) else 0

/-- Simple graph formed by selecting the edges of `p` at indices in `S`. -/
def walkIndexedGraph {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (S : Finset ℕ) :
    SimpleGraph V where
  Adj x y := ∃ i ∈ S, ∃ h : i < p.length,
    s(x, y) = p.edges[i]'(p.length_edges ▸ h)
  symm := ⟨fun _ _ ⟨i, hi, hlen, heq⟩ ↦ ⟨i, hi, hlen, by rw [Sym2.eq_swap]; exact heq⟩⟩
  loopless := ⟨fun x ⟨i, _, hlen, heq⟩ ↦ by
    have hmem : s(x, x) ∈ p.edges := heq ▸ List.getElem_mem _
    exact G.loopless.irrefl x (p.edges_subset_edgeSet hmem)⟩

theorem walkIndexedGraph_le {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (S : Finset ℕ) :
    walkIndexedGraph p S ≤ G := by
  rintro x y ⟨i, _, hlen, heq⟩
  have hmem : s(x, y) ∈ p.edges := heq ▸ List.getElem_mem _
  exact p.edges_subset_edgeSet hmem

/-- Support-tight subgraph of `G` formed by the edges of `p` at indices in `S`. -/
def walkIndexedSubgraph {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (S : Finset ℕ) :
    G.Subgraph :=
  subgraphOfEdges G (walkIndexedGraph p S) (walkIndexedGraph_le p S)

theorem walkIndexedSubgraph_le_toSubgraph {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (S : Finset ℕ) :
    walkIndexedSubgraph p S ≤ p.toSubgraph := by
  refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [walkIndexedSubgraph, subgraphOfEdges_verts] at hx
    obtain ⟨y, i, _, hlen, heq⟩ := hx
    have hmem : s(x, y) ∈ p.edges := heq ▸ List.getElem_mem _
    exact p.mem_verts_toSubgraph.mpr (p.fst_mem_support_of_mem_edges hmem)
  · rw [walkIndexedSubgraph, subgraphOfEdges_adj] at hxy
    obtain ⟨i, _, hlen, heq⟩ := hxy
    exact p.adj_toSubgraph_iff_mem_edges.mpr (heq ▸ List.getElem_mem _)

private lemma walk_getElem_edges_eq {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {i : ℕ} (hi : i < p.length) :
    p.edges[i]'(p.length_edges ▸ hi) = s(p.getVert i, p.getVert (i + 1)) :=
  Walk.getElem_edges (p := p) (i := i) (p.length_edges ▸ hi)

/-- On a simple path `p`, any non-consecutive index subset `S` induces a valid matching. -/
theorem walkIndexedSubgraph_isMatching {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {S : Finset ℕ} (hS : IsPathIndexMatching p.length S) :
    (walkIndexedSubgraph p S).IsMatching := by
  rw [walkIndexedSubgraph, isMatching_subgraphOfEdges_iff]
  intro x y z ⟨i, hiS, hi, hxy⟩ ⟨j, hjS, hj, hxz⟩
  rw [walk_getElem_edges_eq p hi] at hxy
  rw [walk_getElem_edges_eq p hj] at hxz
  have hx_i : x = p.getVert i ∨ x = p.getVert (i + 1) := by
    have := Sym2.mem_iff.mp (hxy ▸ Sym2.mem_mk_left x y)
    exact this
  have hx_j : x = p.getVert j ∨ x = p.getVert (j + 1) := by
    have := Sym2.mem_iff.mp (hxz ▸ Sym2.mem_mk_left x z)
    exact this
  have hij : i = j := by
    rcases hx_i with h1 | h1 <;> rcases hx_j with h2 | h2
    · exact hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) (h1.symm.trans h2)
    · have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) (h1.symm.trans h2)
      exact (hS.2 j hjS (this ▸ hiS)).elim
    · have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) (h1.symm.trans h2)
      exact (hS.2 i hiS (this.symm ▸ hjS)).elim
    · have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) (h1.symm.trans h2)
      omega
  subst hij
  have heq : s(x, y) = s(x, z) := hxy.trans hxz.symm
  rcases Sym2.eq_iff.mp heq with ⟨_, hyz⟩ | ⟨hxz', hyx⟩
  · exact hyz
  · exact hyx.trans hxz'

theorem walkIndexedSubgraph_edgeSet {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (S : Finset ℕ) :
    (walkIndexedSubgraph p S).edgeSet =
      {e | ∃ i ∈ S, ∃ h : i < p.length, e = p.edges[i]'(p.length_edges ▸ h)} := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp [walkIndexedSubgraph, walkIndexedGraph]

theorem matchingWeight_walkIndexedSubgraph {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {S : Finset ℕ} (hS : ∀ i ∈ S, i < p.length) :
    matchingWeight w (walkIndexedSubgraph p S) = ∑ i ∈ S, walkEdgeWeight w p i := by
  classical
  let f : ℕ → Sym2 V := fun i ↦
    if h : i < p.length then p.edges[i]'(p.length_edges ▸ h) else s(u, u)
  have hfinj : Set.InjOn f (S : Set ℕ) := by
    intro i hi j hj heq
    have hi' : i < p.length := hS i hi
    have hj' : j < p.length := hS j hj
    simp only [f, dite_eq_left, hi', hj'] at heq
    exact (List.Nodup.getElem_inj_iff hp.edges_nodup).mp heq
  have hedge : (walkIndexedSubgraph p S).edgeSet = (S.image f : Set (Sym2 V)) := by
    rw [walkIndexedSubgraph_edgeSet p S]
    ext e
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨i, hiS, hi, rfl⟩
      exact ⟨i, hiS, by simp [f, hi]⟩
    · rintro ⟨i, hiS, rfl⟩
      exact ⟨i, hiS, hS i hiS, by simp [f, hS i hiS]⟩
  rw [matchingWeight_eq_edgeSetWeight, hedge, edgeSetWeight_eq_sum_finset,
    Finset.sum_image hfinj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := hS i hi
  simp [f, walkEdgeWeight, hi']

/-- The matching subgraph on path `p` returned by Algorithm 1 (`algo:dynprog`,
`main.tex:975-990`). -/
noncomputable def pathDPSubgraph {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V}
    (p : G.Walk u v) : G.Subgraph :=
  walkIndexedSubgraph p (pathDPState (walkEdgeWeight w p) p.length).2

theorem pathDPSubgraph_isMatching {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) :
    (pathDPSubgraph w p).IsMatching :=
  walkIndexedSubgraph_isMatching hp (pathDPState_valid (walkEdgeWeight w p) p.length)

theorem pathDPSubgraph_le_toSubgraph {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V}
    (p : G.Walk u v) :
    pathDPSubgraph w p ≤ p.toSubgraph :=
  walkIndexedSubgraph_le_toSubgraph p _

theorem matchingWeight_pathDPSubgraph {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) :
    matchingWeight w (pathDPSubgraph w p) = (pathDPState (walkEdgeWeight w p) p.length).1 := by
  rw [pathDPSubgraph, matchingWeight_walkIndexedSubgraph w hp
    (pathDPState_valid (walkEdgeWeight w p) p.length).1, pathDPState_weight]

/-- Every matching contained in a simple path `p` corresponds to a valid `IsPathIndexMatching`
with equal weight. -/
theorem exists_indexMatching_of_le_toSubgraph {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {M : G.Subgraph} (hM : M.IsMatching)
    (hMp : M ≤ p.toSubgraph) :
    ∃ S : Finset ℕ, IsPathIndexMatching p.length S ∧
      matchingWeight w M = ∑ i ∈ S, walkEdgeWeight w p i := by
  classical
  let S : Finset ℕ := (Finset.range p.length).filter fun i ↦
    if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∈ M.edgeSet else False
  have hS_lt : ∀ i ∈ S, i < p.length := fun i hi ↦
    Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hS_mem : ∀ i (hi : i < p.length),
      i ∈ S ↔ (p.edges[i]'(p.length_edges ▸ hi)) ∈ M.edgeSet := by
    intro i hi
    simp [S, hi]
  have hS_valid : IsPathIndexMatching p.length S := by
    refine ⟨hS_lt, fun i hi h1 ↦ ?_⟩
    have hi' := hS_lt i hi
    have h1' := hS_lt (i + 1) h1
    have he1 := (hS_mem i hi').mp hi
    have he2 := (hS_mem (i + 1) h1').mp h1
    rw [walk_getElem_edges_eq p hi'] at he1
    rw [walk_getElem_edges_eq p h1'] at he2
    have hadj1 : M.Adj (p.getVert (i + 1)) (p.getVert i) := (Subgraph.mem_edgeSet.mp he1).symm
    have hadj2 : M.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) := Subgraph.mem_edgeSet.mp he2
    have heq : p.getVert i = p.getVert (i + 2) := hM.eq_of_adj_left hadj1 hadj2
    have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) heq
    omega
  refine ⟨S, hS_valid, ?_⟩
  have hedge : M.edgeSet = (walkIndexedSubgraph p S).edgeSet := by
    rw [walkIndexedSubgraph_edgeSet p S]
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro heM
        have heP : s(x, y) ∈ p.edges :=
          p.adj_toSubgraph_iff_mem_edges.mp (hMp.2 (Subgraph.mem_edgeSet.mp heM))
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem heP
        have hi' : i < p.length := p.length_edges ▸ hi
        refine ⟨i, (hS_mem i hi').mpr (heq.symm ▸ heM), hi', heq.symm⟩
      · rintro ⟨i, hiS, hi, heq⟩
        rw [heq]
        exact (hS_mem i hi).mp hiS
  rw [matchingWeight_congr_edgeSet w hedge, matchingWeight_walkIndexedSubgraph w hp hS_lt]

/-- **Optimality of Algorithm 1 on Graph Paths (`algo:dynprog`, `main.tex:542-543`, `975-990`)**:
on any simple path `p` with nonnegative edge weights, `pathDPSubgraph w p` is a matching on `p`
achieving weight at least that of every matching contained in `p.toSubgraph`. -/
theorem pathDPSubgraph_optimal {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {M' : G.Subgraph} (hM' : M'.IsMatching) (hM'p : M' ≤ p.toSubgraph) :
    matchingWeight w M' ≤ matchingWeight w (pathDPSubgraph w p) := by
  obtain ⟨S, hS, hwt⟩ := exists_indexMatching_of_le_toSubgraph w hp hM' hM'p
  rw [hwt, matchingWeight_pathDPSubgraph w hp]
  refine pathDPState_optimal (walkEdgeWeight w p) p.length (fun j hj ↦ ?_) hS
  simp only [walkEdgeWeight, hj, ↓reduceDIte]
  exact hw _ (p.edges_subset_edgeSet (List.getElem_mem _))

/-! ### Path-Replacement Feasibility (`main.tex:524`, `538-540`) -/

/-- The isolation invariant maintained by `\dynrand`'s random path construction (`main.tex:524`):
no vertex on the path `p` is incident to a matched edge of `M` that does not lie on `p`. -/
def IsPathIsolatedFromMatching {G : SimpleGraph V} (M : G.Subgraph) {u v : V}
    (p : G.Walk u v) : Prop :=
  ∀ x ∈ p.support, ∀ y : V, M.Adj x y → p.toSubgraph.Adj x y

theorem isPathIsolatedFromMatching_iff {G : SimpleGraph V} {M : G.Subgraph} {u v : V}
    {p : G.Walk u v} :
    IsPathIsolatedFromMatching M p ↔ ∀ x ∈ p.support, ∀ y : V, M.Adj x y → p.toSubgraph.Adj x y :=
  Iff.rfl

/-- Replace the edges of `M` lying on `p` with a matching `N ≤ p.toSubgraph`. -/
def replaceMatchingOnPath {G : SimpleGraph V} (M N : G.Subgraph) {u v : V}
    (p : G.Walk u v) : G.Subgraph :=
  subgraphOfEdges G ((M.spanningCoe \ p.toSubgraph.spanningCoe) ⊔ N.spanningCoe)
    (sup_le (sdiff_le.trans M.spanningCoe_le) N.spanningCoe_le)

/-- The path-update step of `\dynrand` (`main.tex:538-540`): compute the optimal matching
`pathDPSubgraph w p` on `p`, and replace `M` on `p` if its weight strictly exceeds the current
matching weight on `p`. -/
noncomputable def replaceOnPath {G : SimpleGraph V} (M : G.Subgraph) (w : Sym2 V → ℝ)
    {u v : V} (p : G.Walk u v) : G.Subgraph :=
  if matchingWeight w (M ⊓ p.toSubgraph) < matchingWeight w (pathDPSubgraph w p) then
    replaceMatchingOnPath M (pathDPSubgraph w p) p
  else
    M

/-- Feasibility of replacing `M` on an isolated path `p` by any matching `N ≤ p.toSubgraph`
(`main.tex:540`). -/
theorem replaceMatchingOnPath_isMatching {G : SimpleGraph V} {M N : G.Subgraph}
    (hM : M.IsMatching) (hN : N.IsMatching) {u v : V} {p : G.Walk u v}
    (hNp : N ≤ p.toSubgraph) (hiso : IsPathIsolatedFromMatching M p) :
    (replaceMatchingOnPath M N p).IsMatching := by
  rw [replaceMatchingOnPath, isMatching_subgraphOfEdges_iff]
  intro x y z hxy hxz
  simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, Subgraph.spanningCoe_adj] at hxy hxz
  rcases hxy with ⟨hMxy, hnpxy⟩ | hNxy <;> rcases hxz with ⟨hMxz, hnpxz⟩ | hNxz
  · exact hM.eq_of_adj_left hMxy hMxz
  · have hx : x ∈ p.support := p.mem_verts_toSubgraph.mp (hNp.1 (N.edge_vert hNxz))
    exact (hnpxy (hiso x hx y hMxy)).elim
  · have hx : x ∈ p.support := p.mem_verts_toSubgraph.mp (hNp.1 (N.edge_vert hNxy))
    exact (hnpxz (hiso x hx z hMxz)).elim
  · exact hN.eq_of_adj_left hNxy hNxz

theorem matchingWeight_replaceMatchingOnPath [Finite V] {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {M N : G.Subgraph} {u v : V} {p : G.Walk u v} (hNp : N ≤ p.toSubgraph) :
    matchingWeight w (replaceMatchingOnPath M N p) =
      matchingWeight w M - matchingWeight w (M ⊓ p.toSubgraph) + matchingWeight w N := by
  have hdisj : Disjoint (M.edgeSet \ p.toSubgraph.edgeSet) N.edgeSet := by
    rw [Set.disjoint_left]
    intro e he1 he2
    exact he1.2 (Subgraph.edgeSet_monotone hNp he2)
  have hedge : (replaceMatchingOnPath M N p).edgeSet =
      (M.edgeSet \ p.toSubgraph.edgeSet) ∪ N.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp [replaceMatchingOnPath, Subgraph.mem_edgeSet]
  have hinter : (M ⊓ p.toSubgraph).edgeSet = M.edgeSet ∩ p.toSubgraph.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y => simp [Subgraph.mem_edgeSet]
  rw [matchingWeight_eq_edgeSetWeight, matchingWeight_eq_edgeSetWeight,
    matchingWeight_eq_edgeSetWeight, matchingWeight_eq_edgeSetWeight,
    hedge, edgeSetWeight_union_disjoint w (Set.toFinite _) (Set.toFinite _) hdisj, hinter]
  have hsplit :=
    edgeSetWeight_sdiff_add_inter w (t := p.toSubgraph.edgeSet) (Set.toFinite M.edgeSet)
  linarith

/-- `\dynrand`'s path-DP update step preserves the matching invariant (`main.tex:540`). -/
theorem replaceOnPath_isMatching {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    (w : Sym2 V → ℝ) {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hiso : IsPathIsolatedFromMatching M p) :
    (replaceOnPath M w p).IsMatching := by
  unfold replaceOnPath
  split_ifs
  · exact replaceMatchingOnPath_isMatching hM (pathDPSubgraph_isMatching w hp)
      (pathDPSubgraph_le_toSubgraph w p) hiso
  · exact hM

/-- `\dynrand`'s path-DP update step never decreases matching weight, and strictly increases it
iff `pathDPSubgraph w p` beats `M` on `p` (`main.tex:539-540`). -/
theorem replaceOnPath_weight_ge [Finite V] {G : SimpleGraph V} (M : G.Subgraph) (w : Sym2 V → ℝ)
    {u v : V} (p : G.Walk u v) :
    matchingWeight w M ≤ matchingWeight w (replaceOnPath M w p) := by
  unfold replaceOnPath
  split_ifs with hlt
  · rw [matchingWeight_replaceMatchingOnPath w (pathDPSubgraph_le_toSubgraph w p)]
    linarith
  · exact le_rfl

theorem replaceOnPath_weight_gt_iff [Finite V] {G : SimpleGraph V} (M : G.Subgraph)
    (w : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    matchingWeight w M < matchingWeight w (replaceOnPath M w p) ↔
      matchingWeight w (M ⊓ p.toSubgraph) < matchingWeight w (pathDPSubgraph w p) := by
  unfold replaceOnPath
  split_ifs with hlt
  · rw [matchingWeight_replaceMatchingOnPath w (pathDPSubgraph_le_toSubgraph w p)]
    constructor <;> intro _ <;> linarith
  · simp [hlt]

/-! ### Non-Vacuity Witness on a Concrete Weighted Path -/

/-- Non-degenerate witness for Algorithm 1: on a 3-edge path with positive weights `(3, 5, 3)`,
the dynamic program returns edges `{0, 2}` with total weight `6` (beating the middle edge of
weight `5`). -/
theorem pathDP_nonvacuity_witness :
    let wt : ℕ → ℝ := fun i ↦ if i = 1 then 5 else 3
    IsPathIndexMatching 3 (pathDPState wt 3).2 ∧
      (pathDPState wt 3).1 = 6 ∧
      (pathDPState wt 3).2 = {0, 2} := by
  intro wt
  have h0 : pathDPState wt 0 = (0, ∅) := pathDPState_zero wt
  have h1 : pathDPState wt 1 = (3, {0}) := by simp [pathDPState_one, wt]
  have h2 : pathDPState wt 2 = (5, {1}) := by
    rw [pathDPState_add_two, h0, h1]
    have hw1 : wt 1 = 5 := by simp [wt]
    rw [hw1]
    norm_num
  have h3 : pathDPState wt 3 = (6, {2, 0}) := by
    rw [pathDPState_add_two, h1, h2]
    have hw2 : wt 2 = 3 := by simp [wt]
    rw [hw2]
    norm_num
  refine ⟨pathDPState_valid wt 3, by rw [h3], ?_⟩
  rw [h3]
  ext x
  simp [or_comm]

end Papers.arxiv_2104_13098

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

public import Papers.arxiv_2104_13098.SymmDiffDecomp

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path and Cycle Component Weight Bounds in `M ∆ M*`

Walk-slice utilities and component-wise weight bounds for alternating path and cycle components
of the symmetric difference `M ∆ M*` (`main.tex:1050-1155`), supporting the sharp repair of
Proposition `thm:kappx` / `th:kappx` (`main.tex:564-569`, `1020-1025`).

## Main results

* `Papers.«arxiv-2104.13098».alternating_cycle_even_length`: every simple alternating cycle in
  `M ∆ M'` has even length `2r ≥ 4`.
* `Papers.«arxiv-2104.13098».path_component_weight_bound`: on any path component of `M ∆ M'`,
  absence of weight-augmenting `j`-paths (`1 ≤ j < k`) gives `(k - 1) w(M' ∩ K) ≤ k w(M ∩ K)`.
* `Papers.«arxiv-2104.13098».cycle_component_weight_bound`: on any cycle component of `M ∆ M'`,
  absence of weight-augmenting `j`-paths and `j`-cycles (`1 ≤ j < k`) gives
  `(k - 1) w(M' ∩ K) ≤ k w(M ∩ K)`.
-/

public section

open scoped symmDiff
open SimpleGraph

namespace Papers.arxiv_2104_13098

variable {V : Type*}

/-! ### Prefix, Suffix, and Slice Operations on Walks -/

/-- Take the first `n` edges of a walk `p` (for `n ≤ p.length`). -/
private def walkTake {H : SimpleGraph V} {u v : V} :
    (p : H.Walk u v) → (n : ℕ) → n ≤ p.length → H.Walk u (p.getVert n)
  | Walk.nil, 0, _ => Walk.nil
  | Walk.cons _ _, 0, _ => Walk.nil
  | Walk.cons h q, n + 1, hn => Walk.cons h (walkTake q n (by simpa using hn))

/-- Drop the first `n` edges of a walk `p` (for `n ≤ p.length`). -/
private def walkDrop {H : SimpleGraph V} {u v : V} :
    (p : H.Walk u v) → (n : ℕ) → n ≤ p.length → H.Walk (p.getVert n) v
  | Walk.nil, 0, _ => Walk.nil
  | Walk.cons h q, 0, _ => Walk.cons h q
  | Walk.cons _ q, n + 1, hn => walkDrop q n (by simpa using hn)

private lemma walkTake_length {H : SimpleGraph V} {u v : V} :
    ∀ (p : H.Walk u v) (n : ℕ) (hn : n ≤ p.length), (walkTake p n hn).length = n
  | Walk.nil, 0, _ => rfl
  | Walk.cons _ _, 0, _ => rfl
  | Walk.cons _ q, n + 1, hn => by simp [walkTake, walkTake_length q n]

private lemma walkDrop_length {H : SimpleGraph V} {u v : V} :
    ∀ (p : H.Walk u v) (n : ℕ) (hn : n ≤ p.length), (walkDrop p n hn).length = p.length - n
  | Walk.nil, 0, _ => rfl
  | Walk.cons _ _, 0, _ => rfl
  | Walk.cons _ q, n + 1, hn => by simp [walkDrop, walkDrop_length q n]

private lemma walkTake_edges {H : SimpleGraph V} {u v : V} :
    ∀ (p : H.Walk u v) (n : ℕ) (hn : n ≤ p.length), (walkTake p n hn).edges = p.edges.take n
  | Walk.nil, 0, _ => rfl
  | Walk.cons _ _, 0, _ => rfl
  | Walk.cons _ q, n + 1, hn => by simp [walkTake, walkTake_edges q n]

private lemma walkDrop_edges {H : SimpleGraph V} {u v : V} :
    ∀ (p : H.Walk u v) (n : ℕ) (hn : n ≤ p.length), (walkDrop p n hn).edges = p.edges.drop n
  | Walk.nil, 0, _ => rfl
  | Walk.cons _ _, 0, _ => rfl
  | Walk.cons _ q, n + 1, hn => by simp [walkDrop, walkDrop_edges q n]

private lemma walkTake_support {H : SimpleGraph V} {u v : V} :
    ∀ (p : H.Walk u v) (n : ℕ) (hn : n ≤ p.length),
      (walkTake p n hn).support = p.support.take (n + 1)
  | Walk.nil, 0, _ => rfl
  | Walk.cons _ _, 0, _ => rfl
  | Walk.cons _ q, n + 1, hn => by simp [walkTake, walkTake_support q n]

private lemma walkDrop_support {H : SimpleGraph V} {u v : V} :
    ∀ (p : H.Walk u v) (n : ℕ) (hn : n ≤ p.length),
      (walkDrop p n hn).support = p.support.drop n
  | Walk.nil, 0, _ => rfl
  | Walk.cons _ _, 0, _ => rfl
  | Walk.cons _ q, n + 1, hn => by simp [walkDrop, walkDrop_support q n]

private lemma walkDrop_getVert {H : SimpleGraph V} {u v : V} :
    ∀ (p : H.Walk u v) (n : ℕ) (hn : n ≤ p.length) (i : ℕ) (_ : n + i ≤ p.length),
      (walkDrop p n hn).getVert i = p.getVert (n + i)
  | Walk.nil, 0, _, 0, _ => rfl
  | Walk.cons _ _, 0, _, 0, _ => rfl
  | Walk.cons _ _, 0, _, _ + 1, _ => by rw [Nat.zero_add]; rfl
  | Walk.cons _ q, n + 1, hn, i, hi => by
    have hq := walkDrop_getVert q n (by simpa using hn) i (by simp at hi; omega)
    simpa [walkDrop, Nat.succ_add] using hq

private lemma walkTake_isPath {H : SimpleGraph V} {u v : V} {p : H.Walk u v} (hp : p.IsPath)
    {n : ℕ} (hn : n ≤ p.length) : (walkTake p n hn).IsPath := by
  rw [Walk.isPath_def, walkTake_support]
  exact hp.support_nodup.take

private lemma walkDrop_isPath {H : SimpleGraph V} {u v : V} {p : H.Walk u v} (hp : p.IsPath)
    {n : ℕ} (hn : n ≤ p.length) : (walkDrop p n hn).IsPath := by
  rw [Walk.isPath_def, walkDrop_support]
  exact hp.support_nodup.drop

/-- Contiguous subwalk of `p` from index `i` to index `j` (`i ≤ j ≤ p.length`). -/
private def walkSlice {H : SimpleGraph V} {u v : V} (p : H.Walk u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) :
    H.Walk (p.getVert i) ((walkDrop p i (hij.trans hj)).getVert (j - i)) :=
  walkTake (walkDrop p i (hij.trans hj)) (j - i) (by rw [walkDrop_length]; omega)

private lemma walkSlice_length {H : SimpleGraph V} {u v : V} (p : H.Walk u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) :
    (walkSlice p hij hj).length = j - i :=
  walkTake_length _ _ _

private lemma walkSlice_edges {H : SimpleGraph V} {u v : V} (p : H.Walk u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) :
    (walkSlice p hij hj).edges = (p.edges.drop i).take (j - i) := by
  rw [walkSlice, walkTake_edges, walkDrop_edges]

private lemma walkSlice_isPath {H : SimpleGraph V} {u v : V} {p : H.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    (walkSlice p hij hj).IsPath :=
  walkTake_isPath (walkDrop_isPath hp (hij.trans hj)) _

private lemma list_take_eq_dropLast_take {α : Type*} (l : List α) {n : ℕ} (hn : n < l.length) :
    l.take n = l.dropLast.take n := by
  have hne : l ≠ [] := fun h ↦ by simp [h] at hn
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [List.take_append_of_le_length (by rw [List.length_dropLast]; omega)]

/-! ### Edge-Parity and Subpath Weight Inequalities on Alternating Paths and Cycles -/

/-- On a walk `p` in `H = M ∆ M'` with distinct edges (`M, M'` matchings), edges alternate
strictly between `M.edgeSet` and `M'.edgeSet` according to index parity. -/
private lemma alternating_walk_edge_parity {G : SimpleGraph V} {M M' : G.Subgraph}
    (hM : M.IsMatching) (hM' : M'.IsMatching) {u v : V}
    (p : (M.spanningCoe ∆ M'.spanningCoe).Walk u v) (hnd : p.edges.Nodup) :
    ∀ i (hi : i < p.length),
      (p.edges[i]'(p.length_edges ▸ hi) ∈ M.edgeSet ↔
        if i % 2 = 0 then p.edges[0]'(p.length_edges ▸ Nat.pos_of_ne_zero (by omega)) ∈ M.edgeSet
        else p.edges[0]'(p.length_edges ▸ Nat.pos_of_ne_zero (by omega)) ∉ M.edgeSet) := by
  have halt : ∀ t (ht : t + 1 < p.length),
      p.edges[t]'(p.length_edges ▸ Nat.lt_of_succ_lt ht) ∈ M.edgeSet ↔
        p.edges[t + 1]'(p.length_edges ▸ ht) ∉ M.edgeSet := by
    intro t ht
    have h1 := Walk.getElem_edges (p := p) (i := t) (p.length_edges ▸ Nat.lt_of_succ_lt ht)
    have h2 := Walk.getElem_edges (p := p) (i := t + 1) (p.length_edges ▸ ht)
    have hne_edge : p.edges[t]'(p.length_edges ▸ Nat.lt_of_succ_lt ht) ≠
        p.edges[t + 1]'(p.length_edges ▸ ht) := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
    have hne : p.getVert t ≠ p.getVert (t + 2) := by
      intro heq
      apply hne_edge
      rw [h1, h2, ← heq, Sym2.eq_swap]
    have ha1 : (M.spanningCoe ∆ M'.spanningCoe).Adj (p.getVert (t + 1)) (p.getVert t) := by
      have h := p.edges_subset_edgeSet (h1 ▸ List.getElem_mem _)
      rw [SimpleGraph.mem_edgeSet] at h
      exact h.symm
    have ha2 : (M.spanningCoe ∆ M'.spanningCoe).Adj (p.getVert (t + 1)) (p.getVert (t + 2)) := by
      have h := p.edges_subset_edgeSet (h2 ▸ List.getElem_mem _)
      rw [SimpleGraph.mem_edgeSet] at h
      exact h
    have hA := (hM.isAlternating_symmDiff hM') hne ha1 ha2
    simp only [Subgraph.spanningCoe_adj] at hA
    rw [h1, h2]
    simp only [Subgraph.mem_edgeSet]
    rw [Subgraph.adj_comm]
    exact hA
  intro i hi
  induction i with
  | zero => simp
  | succ t ih =>
    have ht : t < p.length := Nat.lt_of_succ_lt hi
    have hprev := ih ht
    have hstep := halt t hi
    by_cases hpar : t % 2 = 0
    · have hpar' : (t + 1) % 2 ≠ 0 := by omega
      simp only [hpar, ↓reduceIte] at hprev
      simp only [hpar', ↓reduceIte]
      tauto
    · have hpar' : (t + 1) % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte] at hprev
      simp only [hpar', ↓reduceIte]
      tauto

/-- On `H = M ∆ M'`, if `x` has degree `1` in `H` and its unique `H`-edge lies outside `M`,
then `x ∉ M.verts`. -/
private lemma not_mem_verts_of_deg_one_not_mem {G : SimpleGraph V} {M M' : G.Subgraph}
    (hM : M.IsMatching) (hM' : M'.IsMatching) {x y : V}
    (hdeg1 : ((M.spanningCoe ∆ M'.spanningCoe).neighborSet x).ncard = 1)
    (hxy : (M.spanningCoe ∆ M'.spanningCoe).Adj x y)
    (hnM : ¬M.Adj x y) :
    x ∉ M.verts := by
  have hodd : Odd ((M.spanningCoe ∆ M'.spanningCoe).neighborSet x).ncard := by
    rw [hdeg1]; exact odd_one
  rcases hM.xor_of_odd_ncard_neighborSet_symmDiff hM' hodd with ⟨_, hxM'⟩ | ⟨_, hxM⟩
  · exfalso
    rw [SimpleGraph.symmDiff_adj] at hxy
    simp only [Subgraph.spanningCoe_adj] at hxy
    rcases hxy with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hnM h1
    · exact hxM' (M'.edge_vert h2)
  · exact hxM

/-- Helper: given a non-nil simple path `q` in `H = M ∆ M'` whose start and end are each either
incident to a `q`-edge in `M` or uncovered by `M`, if `q` has `j` edges outside `M` and
`¬HasWeightAugmentingKPath w M j`, then `w(q \ M) ≤ w(M ∩ q)`. -/
private lemma subpath_weight_le [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {M M' : G.Subgraph} (hM : M.IsMatching) (hM' : M'.IsMatching)
    {u v : V} (q : (M.spanningCoe ∆ M'.spanningCoe).Walk u v) (hq : q.IsPath) (hqnil : ¬q.Nil)
    (hu : (∀ y, q.toSubgraph.Adj u y → ¬M.Adj u y) → u ∉ M.verts)
    (hv : (∀ y, q.toSubgraph.Adj v y → ¬M.Adj v y) → v ∉ M.verts)
    {j : ℕ} (hj : (q.toSubgraph.edgeSet \ M.edgeSet).ncard = j)
    (hno : ¬HasWeightAugmentingKPath w M j) :
    edgeSetWeight w (q.toSubgraph.edgeSet \ M.edgeSet) ≤
      edgeSetWeight w (M.edgeSet ∩ q.toSubgraph.edgeSet) := by
  have hHG : M.spanningCoe ∆ M'.spanningCoe ≤ G :=
    symmDiff_le_sup.trans (sup_le M.spanningCoe_le M'.spanningCoe_le)
  let qG : G.Walk u v := q.mapLe hHG
  have hqG_adj : ∀ a b, qG.toSubgraph.Adj a b ↔ q.toSubgraph.Adj a b := fun a b ↦ by
    simp [qG]
  have hqG_edges : qG.toSubgraph.edgeSet = q.toSubgraph.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b => exact hqG_adj a b
  have hqG_alt : qG.toSubgraph.spanningCoe.IsAlternating M.spanningCoe := by
    refine (hM.isAlternating_symmDiff hM').mono fun a b hab ↦ ?_
    rw [Subgraph.spanningCoe_adj, hqG_adj] at hab
    exact q.toSubgraph.adj_sub hab
  have hqG_match : (symmDiffSubgraph M qG.toSubgraph).IsMatching :=
    isMatching_of_symmDiff_path hM (hq.mapLe hHG) hqG_alt
      (fun h ↦ hu fun y hy ↦ h y ((hqG_adj u y).mpr hy))
      (fun h ↦ hv fun y hy ↦ h y ((hqG_adj v y).mpr hy))
  by_contra hlt
  push Not at hlt
  have hwt : matchingWeight w M < matchingWeight w (symmDiffSubgraph M qG.toSubgraph) := by
    rw [matchingWeight_symmDiffSubgraph_gt_iff, hqG_edges]
    exact hlt
  have hqG_nil : ¬qG.Nil := by
    intro hn
    have : q.length = 0 := by
      have := Walk.length_eq_zero_iff.mpr hn
      simpa [qG] using this
    exact hqnil (Walk.length_eq_zero_iff.mp this)
  have hcard : (qG.toSubgraph.edgeSet \ M.edgeSet).ncard = j := hqG_edges ▸ hj
  exact hno (hasWeightAugmentingKPath_iff.mpr
    ⟨u, v, qG, ⟨⟨hq.mapLe hHG, hqG_nil, hqG_alt, hqG_match, hwt⟩, hcard⟩⟩)

/-- Helper: for any walk `p` in `H` with `p.edges.Nodup` and any index set `S ⊆ range p.length`,
the image `{p.edges[i] | i ∈ S}` has cardinality `S.card` and total weight `∑ i ∈ S, w(p.edges[i])`.
-/
private lemma nodup_walk_edges_image_weight_card [DecidableEq V] {H : SimpleGraph V}
    {w : Sym2 V → ℝ} {u v : V} (p : H.Walk u v) (hnd : p.edges.Nodup) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i < p.length) :
    let f : ℕ → Sym2 V := fun i ↦ if h : i < p.length then p.edges[i]'(p.length_edges ▸ h)
      else s(u, u)
    ((S.image f : Set (Sym2 V)).ncard = S.card) ∧
    (edgeSetWeight w (S.image f : Set (Sym2 V)) = ∑ i ∈ S, w (f i)) := by
  intro f
  have hfinj : Set.InjOn f (S : Set ℕ) := by
    intro i hi j hj heq
    have hi' := hS i hi
    have hj' := hS j hj
    simp only [f, hi', hj', ↓reduceDIte] at heq
    exact (List.Nodup.getElem_inj_iff hnd).mp heq
  exact ⟨by rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hfinj],
    by rw [edgeSetWeight_eq_sum_finset, Finset.sum_image hfinj]⟩

/-- Helper: on any walk `p` in `H = M ∆ M'`, `M' ∩ p = p \ M`. -/
private lemma inter_right_eq_sdiff_left_of_symmDiff_walk {G : SimpleGraph V} {M M' : G.Subgraph}
    {u v : V} (p : (M.spanningCoe ∆ M'.spanningCoe).Walk u v) :
    M'.edgeSet ∩ p.toSubgraph.edgeSet = p.toSubgraph.edgeSet \ M.edgeSet := by
  have hedge_xor : ∀ e ∈ p.edges, (e ∈ M.edgeSet ∧ e ∉ M'.edgeSet) ∨
      (e ∈ M'.edgeSet ∧ e ∉ M.edgeSet) := by
    intro e he
    have hH : e ∈ (M.spanningCoe ∆ M'.spanningCoe).edgeSet := p.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.symmDiff_adj] at hH
      exact hH
  ext e
  simp only [Set.mem_inter_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨heM', hep⟩
    refine ⟨hep, ?_⟩
    have he_list : e ∈ p.edges := by
      induction e using Sym2.ind with | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mp hep
    rcases hedge_xor e he_list with ⟨_, hnM'⟩ | ⟨_, hnM⟩
    · exact (hnM' heM').elim
    · exact hnM
  · rintro ⟨hep, hnM⟩
    refine ⟨?_, hep⟩
    have he_list : e ∈ p.edges := by
      induction e using Sym2.ind with | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mp hep
    rcases hedge_xor e he_list with ⟨hM1, _⟩ | ⟨hM'1, _⟩
    · exact (hnM hM1).elim
    · exact hM'1

/-- On any path component `p` of `M ∆ M'` with degree-1 endpoints `u, v`, if `M` has no
weight-augmenting `j`-path for `1 ≤ j < k` (`k ≥ 2`), then
`(k - 1) * w(M' ∩ K) ≤ k * w(M ∩ K)` (`main.tex:1050-1114`, `1135-1155`). -/
theorem path_component_weight_bound [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {M M' : G.Subgraph} (hM : M.IsMatching) (hM' : M'.IsMatching)
    {k : ℕ} (hk : 2 ≤ k)
    (hno : ∀ j, 1 ≤ j → j < k → ¬HasWeightAugmentingKPath w M j)
    {u v : V} (p : (M.spanningCoe ∆ M'.spanningCoe).Walk u v)
    (hp : p.IsPath) (hpnil : ¬p.Nil)
    (hu1 : ((M.spanningCoe ∆ M'.spanningCoe).neighborSet u).ncard = 1)
    (hv1 : ((M.spanningCoe ∆ M'.spanningCoe).neighborSet v).ncard = 1) :
    ((k - 1 : ℕ) : ℝ) * edgeSetWeight w (M'.edgeSet ∩ p.toSubgraph.edgeSet) ≤
      (k : ℝ) * edgeSetWeight w (M.edgeSet ∩ p.toSubgraph.edgeSet) := by
  classical
  let H := M.spanningCoe ∆ M'.spanningCoe
  have hplen_pos : 0 < p.length := by
    by_contra h0; exact hpnil (Walk.length_eq_zero_iff.mp (by omega))
  have hpar := alternating_walk_edge_parity hM hM' p hp.edges_nodup
  let f : ℕ → Sym2 V := fun i ↦
    if h : i < p.length then p.edges[i]'(p.length_edges ▸ h) else s(u, u)
  let ew : ℕ → ℝ := fun i ↦ if h : i < p.length then w (p.edges[i]'(p.length_edges ▸ h)) else 0
  have hew_eq : ∀ i < p.length, w (f i) = ew i := fun i hi ↦ by simp [f, ew, hi]
  have hew_nn : ∀ i, 0 ≤ ew i := by
    intro i; simp only [ew]
    split_ifs with h
    · have hH := p.edges_subset_edgeSet (List.getElem_mem (p.length_edges ▸ h))
      have hG : H ≤ G := symmDiff_le_sup.trans (sup_le M.spanningCoe_le M'.spanningCoe_le)
      exact hw _ (SimpleGraph.edgeSet_mono hG hH)
    · exact le_rfl
  -- Slice edge sets expressed as `Finset.image f` of filtered index intervals
  have hslice_sets : ∀ {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ p.length),
      let q := walkSlice p hlo hhi
      let S_M := (Finset.Ico lo hi).filter (fun i ↦
        if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∈ M.edgeSet else False)
      let S_O := (Finset.Ico lo hi).filter (fun i ↦
        if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∉ M.edgeSet else False)
      M.edgeSet ∩ q.toSubgraph.edgeSet = (S_M.image f : Set (Sym2 V)) ∧
      q.toSubgraph.edgeSet \ M.edgeSet = (S_O.image f : Set (Sym2 V)) := by
    intro lo hi hlo hhi
    dsimp only
    have hq_edges : (walkSlice p hlo hhi).edges = (p.edges.drop lo).take (hi - lo) :=
      walkSlice_edges p hlo hhi
    have hq_mem : ∀ e, e ∈ (walkSlice p hlo hhi).toSubgraph.edgeSet ↔
        ∃ idx ∈ Finset.Ico lo hi, f idx = e := by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        rw [Subgraph.mem_edgeSet, Walk.adj_toSubgraph_iff_mem_edges, hq_edges]
        constructor
        · intro hm
          obtain ⟨t, ht, heq⟩ := List.getElem_of_mem hm
          rw [List.length_take, List.length_drop, p.length_edges] at ht
          have ht1 : t < hi - lo := by omega
          have hidx : lo + t < p.length := by omega
          refine ⟨lo + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          rw [List.getElem_take, List.getElem_drop] at heq
          simp only [f, hidx, ↓reduceDIte]
          exact heq
        · rintro ⟨idx, hidx, heq⟩
          rw [Finset.mem_Ico] at hidx
          have hlt : idx < p.length := by omega
          simp only [f, hlt, ↓reduceDIte] at heq
          have ht : idx - lo < ((p.edges.drop lo).take (hi - lo)).length := by
            rw [List.length_take, List.length_drop, p.length_edges]; omega
          have heq' : ((p.edges.drop lo).take (hi - lo))[idx - lo]'ht =
              p.edges[idx]'(p.length_edges ▸ hlt) := by
            rw [List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [← heq, ← heq']
          exact List.getElem_mem ht
    constructor
    · ext e
      simp only [Set.mem_inter_iff, hq_mem, Finset.mem_coe, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨heM, idx, hidx, rfl⟩
        have hlt : idx < p.length := by have := (Finset.mem_Ico.mp hidx).2; omega
        simp only [f, hlt, ↓reduceDIte] at heM
        exact ⟨idx, ⟨hidx, by simp [hlt, heM]⟩, rfl⟩
      · rintro ⟨idx, ⟨hidx, hM'⟩, rfl⟩
        have hlt : idx < p.length := by have := (Finset.mem_Ico.mp hidx).2; omega
        simp only [hlt, ↓reduceDIte] at hM'
        exact ⟨by simp [f, hlt, hM'], idx, hidx, rfl⟩
    · ext e
      simp only [Set.mem_sdiff, hq_mem, Finset.mem_coe, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨idx, hidx, rfl⟩, heM⟩
        have hlt : idx < p.length := by have := (Finset.mem_Ico.mp hidx).2; omega
        simp only [f, hlt, ↓reduceDIte] at heM
        exact ⟨idx, ⟨hidx, by simp [hlt, heM]⟩, rfl⟩
      · rintro ⟨idx, ⟨hidx, hM'⟩, rfl⟩
        have hlt : idx < p.length := by have := (Finset.mem_Ico.mp hidx).2; omega
        simp only [hlt, ↓reduceDIte] at hM'
        exact ⟨⟨idx, hidx, rfl⟩, by simp [f, hlt, hM']⟩
  have hwt_finset : ∀ S : Finset ℕ, (∀ i ∈ S, i < p.length) →
      edgeSetWeight w (S.image f : Set (Sym2 V)) = ∑ i ∈ S, ew i := by
    intro S hS
    rw [(nodup_walk_edges_image_weight_card p hp.edges_nodup S hS).2]
    exact Finset.sum_congr rfl fun i hi ↦ hew_eq i (hS i hi)
  -- Endpoint-checked slice inequality
  have hslice_ineq : ∀ {lo hi : ℕ} (hlo : lo < hi) (hhi : hi ≤ p.length),
      (lo = 0 ∨ p.edges[lo]'(p.length_edges ▸ (by omega)) ∈ M.edgeSet) →
      (hi = p.length ∨ p.edges[hi - 1]'(p.length_edges ▸ (by omega)) ∈ M.edgeSet) →
      let S_nonM := (Finset.Ico lo hi).filter (fun i ↦
        if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∉ M.edgeSet else False)
      let S_M := (Finset.Ico lo hi).filter (fun i ↦
        if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∈ M.edgeSet else False)
      1 ≤ S_nonM.card → S_nonM.card < k →
      ∑ i ∈ S_nonM, ew i ≤ ∑ i ∈ S_M, ew i := by
    intro lo hi hlo hhi hstart hend S_nonM S_M h1 hlt
    let q := walkSlice p (le_of_lt hlo) hhi
    have hq_path : q.IsPath := walkSlice_isPath hp (le_of_lt hlo) hhi
    have hq_nil : ¬q.Nil := by
      intro hn
      have := Walk.length_eq_zero_iff.mpr hn
      rw [walkSlice_length] at this
      omega
    have hsets := hslice_sets (le_of_lt hlo) hhi
    dsimp only at hsets
    have hS_nonM_lt : ∀ i ∈ S_nonM, i < p.length := fun i hi' ↦ by
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi').1).2; omega
    have hS_M_lt : ∀ i ∈ S_M, i < p.length := fun i hi' ↦ by
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi').1).2; omega
    have hcard_q : (q.toSubgraph.edgeSet \ M.edgeSet).ncard = S_nonM.card := by
      rw [hsets.2]
      exact (nodup_walk_edges_image_weight_card (w := w) p hp.edges_nodup S_nonM hS_nonM_lt).1
    have hstart_cond : (∀ y, q.toSubgraph.Adj (p.getVert lo) y → ¬M.Adj (p.getVert lo) y) →
        p.getVert lo ∉ M.verts := by
      intro hno_adj
      have he0_mem : p.edges[lo]'(p.length_edges ▸ (by omega)) ∈ q.edges := by
        rw [walkSlice_edges]
        have ht : 0 < ((p.edges.drop lo).take (hi - lo)).length := by
          rw [List.length_take, List.length_drop, p.length_edges]; omega
        have heq : ((p.edges.drop lo).take (hi - lo))[0]'ht =
            p.edges[lo]'(p.length_edges ▸ (by omega)) := by
          rw [List.getElem_take, List.getElem_drop]; simp
        rw [← heq]; exact List.getElem_mem ht
      have he0_eq := Walk.getElem_edges (p := p) (i := lo) (p.length_edges ▸ (by omega))
      have hq_adj0 : q.toSubgraph.Adj (p.getVert lo) (p.getVert (lo + 1)) :=
        q.adj_toSubgraph_iff_mem_edges.mpr (he0_eq ▸ he0_mem)
      have hnM0 : ¬M.Adj (p.getVert lo) (p.getVert (lo + 1)) := hno_adj _ hq_adj0
      rcases hstart with hlo0 | hM0
      · have hlo_u : p.getVert lo = u := by rw [hlo0, p.getVert_zero]
        have hlo_1 : p.getVert (lo + 1) = p.getVert 1 := by rw [hlo0, zero_add]
        have hadjH : H.Adj u (p.getVert 1) := by
          have hmem := p.edges_subset_edgeSet (he0_eq ▸ List.getElem_mem _)
          rw [SimpleGraph.mem_edgeSet, hlo_u, hlo_1] at hmem
          exact hmem
        have hnMu : ¬M.Adj u (p.getVert 1) := by rwa [hlo_u, hlo_1] at hnM0
        rw [hlo_u]
        exact not_mem_verts_of_deg_one_not_mem hM hM' hu1 hadjH hnMu
      · rw [he0_eq] at hM0
        exact (hnM0 hM0).elim
    have hend_cond : (∀ y, q.toSubgraph.Adj ((walkDrop p lo (by omega)).getVert (hi - lo)) y →
        ¬M.Adj ((walkDrop p lo (by omega)).getVert (hi - lo)) y) →
        ((walkDrop p lo (by omega)).getVert (hi - lo)) ∉ M.verts := by
      have hend_eq : (walkDrop p lo (by omega)).getVert (hi - lo) = p.getVert hi := by
        rw [walkDrop_getVert p lo (by omega) (hi - lo) (by omega)]
        congr 1; omega
      intro hno_adj
      rw [hend_eq]
      have heL_mem : p.edges[hi - 1]'(p.length_edges ▸ (by omega)) ∈ q.edges := by
        rw [walkSlice_edges]
        have ht : hi - lo - 1 < ((p.edges.drop lo).take (hi - lo)).length := by
          rw [List.length_take, List.length_drop, p.length_edges]; omega
        have heq : ((p.edges.drop lo).take (hi - lo))[hi - lo - 1]'ht =
            p.edges[hi - 1]'(p.length_edges ▸ (by omega)) := by
          rw [List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [← heq]; exact List.getElem_mem ht
      have heL_eq : p.edges[hi - 1]'(p.length_edges ▸ (by omega)) =
          s(p.getVert (hi - 1), p.getVert hi) := by
        have := Walk.getElem_edges (p := p) (i := hi - 1) (p.length_edges ▸ (by omega))
        have hidx : hi - 1 + 1 = hi := by omega
        rwa [hidx] at this
      have hq_adjL : q.toSubgraph.Adj (p.getVert hi) (p.getVert (hi - 1)) :=
        (q.adj_toSubgraph_iff_mem_edges.mpr (heL_eq ▸ heL_mem)).symm
      have hnML : ¬M.Adj (p.getVert hi) (p.getVert (hi - 1)) := by
        have hq_adjL' : q.toSubgraph.Adj ((walkDrop p lo (by omega)).getVert (hi - lo))
            (p.getVert (hi - 1)) :=
          @Eq.ndrec V (p.getVert hi) (fun x ↦ q.toSubgraph.Adj x (p.getVert (hi - 1)))
            hq_adjL _ hend_eq.symm
        have h' := hno_adj (p.getVert (hi - 1)) hq_adjL'
        rwa [hend_eq] at h'
      rcases hend with hhiL | hML
      · have hhi_v : p.getVert hi = v := by rw [hhiL, p.getVert_length]
        have hhi_p : p.getVert (hi - 1) = p.getVert (p.length - 1) := by rw [hhiL]
        have hadjH : H.Adj v (p.getVert (p.length - 1)) := by
          have hmem := p.edges_subset_edgeSet (heL_eq ▸ List.getElem_mem _)
          rw [SimpleGraph.mem_edgeSet, hhi_p, hhi_v] at hmem
          exact hmem.symm
        have hnMv : ¬M.Adj v (p.getVert (p.length - 1)) := by rwa [hhi_v, hhi_p] at hnML
        rw [hhi_v]
        exact not_mem_verts_of_deg_one_not_mem hM hM' hv1 hadjH hnMv
      · rw [heL_eq] at hML
        exact (hnML hML.symm).elim
    have hineq := subpath_weight_le hM hM' q hq_path hq_nil hstart_cond hend_cond hcard_q
      (hno S_nonM.card h1 hlt)
    rw [hsets.1, hsets.2, hwt_finset S_M hS_M_lt, hwt_finset S_nonM hS_nonM_lt] at hineq
    exact hineq
  have hM'_eq := inter_right_eq_sdiff_left_of_symmDiff_walk p
  have hfull_eq : (walkSlice p (Nat.zero_le p.length) le_rfl).toSubgraph.edgeSet =
      p.toSubgraph.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Subgraph.mem_edgeSet, Walk.adj_toSubgraph_iff_mem_edges, walkSlice_edges,
        List.drop_zero, Nat.sub_zero, ← p.length_edges, List.take_length]
  have hfull_sets := hslice_sets (Nat.zero_le p.length) le_rfl
  dsimp only at hfull_sets
  rw [hfull_eq] at hfull_sets
  rw [hM'_eq, hfull_sets.1, hfull_sets.2,
    hwt_finset _ (fun i hi' ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hi').1).2),
    hwt_finset _ (fun i hi' ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hi').1).2)]
  -- Case split on whether the first edge `p.edges[0]` is in `M` or in `M'`
  by_cases h0 : p.edges[0]'(p.length_edges ▸ hplen_pos) ∈ M.edgeSet
  · let r := p.length / 2
    let mseq : ℕ → ℝ := fun i ↦ if 2 * i < p.length then ew (2 * i) else 0
    let oseq : ℕ → ℝ := fun j ↦ ew (2 * j + 1)
    have hm_nn : ∀ i ≤ r, 0 ≤ mseq i := fun i _ ↦ by
      simp only [mseq]
      split_ifs
      · exact hew_nn _
      · exact le_rfl
    have hwin : ∀ a b : ℕ, a ≤ b → b < r → b - a + 1 < k →
        ∑ j ∈ Finset.Icc a b, oseq j ≤ ∑ i ∈ Finset.Icc a (b + 1), mseq i := by
      intro a b hab hbr hlen
      let lo := 2 * a
      let hi := min p.length (2 * b + 3)
      have hlo_lt : lo < hi := by omega
      have hhi_le : hi ≤ p.length := Nat.min_le_left _ _
      have hstart : lo = 0 ∨ p.edges[lo]'(p.length_edges ▸ (by omega)) ∈ M.edgeSet := by
        right
        have := hpar lo (by omega)
        have hev : lo % 2 = 0 := by omega
        simp only [hev, ↓reduceIte, h0, iff_true] at this
        exact this
      have hend : hi = p.length ∨ p.edges[hi - 1]'(p.length_edges ▸ (by omega)) ∈ M.edgeSet := by
        by_cases hcap : 2 * b + 3 ≤ p.length
        · right
          have hhi_eq : hi = 2 * b + 3 := Nat.min_eq_right hcap
          have := hpar (hi - 1) (by omega)
          have hev : (hi - 1) % 2 = 0 := by omega
          simp only [hev, ↓reduceIte, h0, iff_true] at this
          exact this
        · left; exact Nat.min_eq_left (by omega)
      let S_nonM := (Finset.Ico lo hi).filter (fun i ↦
        if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∉ M.edgeSet else False)
      let S_M := (Finset.Ico lo hi).filter (fun i ↦
        if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∈ M.edgeSet else False)
      have hS_nonM : S_nonM = (Finset.Icc a b).image (fun j ↦ 2 * j + 1) := by
        ext t
        simp only [S_nonM, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨ht1, ht2⟩, hnt⟩
          have hltp : t < p.length := by omega
          simp only [hltp, ↓reduceDIte] at hnt
          have hpt := hpar t hltp
          have hodd : t % 2 ≠ 0 := by
            intro hev; simp only [hev, ↓reduceIte, h0, iff_true] at hpt; exact hnt hpt
          exact ⟨t / 2, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          have hltp : 2 * j + 1 < p.length := by omega
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          simp only [hltp, ↓reduceDIte]
          have hpt := hpar (2 * j + 1) hltp
          have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte, h0, not_true_eq_false, iff_false] at hpt
          exact hpt
      have hcard_nonM : S_nonM.card = b - a + 1 := by
        rw [hS_nonM, Finset.card_image_of_injective _ (fun x y h ↦ by omega), Nat.card_Icc]; omega
      have hineq := hslice_ineq hlo_lt hhi_le hstart hend
        (by change 1 ≤ S_nonM.card; omega) (by change S_nonM.card < k; omega)
      have hsum_o : ∑ i ∈ S_nonM, ew i = ∑ j ∈ Finset.Icc a b, oseq j := by
        rw [hS_nonM, Finset.sum_image (fun x _ y _ h ↦ by omega)]
      have hsum_m : ∑ i ∈ S_M, ew i = ∑ i ∈ Finset.Icc a (b + 1), mseq i := by
        have hS_M_sub : S_M = ((Finset.Icc a (b + 1)).filter (fun i ↦ 2 * i < p.length)).image
            (fun i ↦ 2 * i) := by
          ext t
          simp only [S_M, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨ht1, ht2⟩, hmt⟩
            have hltp : t < p.length := by omega
            simp only [hltp, ↓reduceDIte] at hmt
            have hpt := hpar t hltp
            have hev : t % 2 = 0 := by
              by_contra hodd
              simp only [hodd, ↓reduceIte, h0, not_true_eq_false, iff_false] at hpt
              exact hpt hmt
            exact ⟨t / 2, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
          · rintro ⟨i, ⟨⟨hi1, hi2⟩, hltp⟩, rfl⟩
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            simp only [hltp, ↓reduceDIte]
            have hpt := hpar (2 * i) hltp
            have hev : (2 * i) % 2 = 0 := by omega
            simp only [hev, ↓reduceIte, h0, iff_true] at hpt
            exact hpt
        rw [hS_M_sub, Finset.sum_image (fun x _ y _ h ↦ by omega), Finset.sum_filter]
      linarith
    have hsw := sliding_window_ineq hk hm_nn hwin
    have htot_o : ∑ i ∈ (Finset.Ico 0 p.length).filter (fun i ↦
        if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∉ M.edgeSet else False), ew i =
        ∑ j ∈ Finset.range r, oseq j := by
      have hset : (Finset.Ico 0 p.length).filter (fun i ↦
          if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∉ M.edgeSet else False) =
          (Finset.range r).image (fun j ↦ 2 * j + 1) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, ht2⟩, hnt⟩
          simp only [ht2, ↓reduceDIte] at hnt
          have hpt := hpar t ht2
          have hodd : t % 2 ≠ 0 := by
            intro hev; simp only [hev, ↓reduceIte, h0, iff_true] at hpt; exact hnt hpt
          exact ⟨t / 2, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩
          have hltp : 2 * j + 1 < p.length := by omega
          refine ⟨⟨Nat.zero_le _, hltp⟩, ?_⟩
          simp only [hltp, ↓reduceDIte]
          have hpt := hpar (2 * j + 1) hltp
          have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte, h0, not_true_eq_false, iff_false] at hpt
          exact hpt
      rw [hset, Finset.sum_image (fun x _ y _ h ↦ by omega)]
    have htot_m : ∑ i ∈ (Finset.Ico 0 p.length).filter (fun i ↦
        if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∈ M.edgeSet else False), ew i =
        ∑ i ∈ Finset.range (r + 1), mseq i := by
      have hset : (Finset.Ico 0 p.length).filter (fun i ↦
          if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∈ M.edgeSet else False) =
          ((Finset.range (r + 1)).filter (fun i ↦ 2 * i < p.length)).image (fun i ↦ 2 * i) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, ht2⟩, hmt⟩
          simp only [ht2, ↓reduceDIte] at hmt
          have hpt := hpar t ht2
          have hev : t % 2 = 0 := by
            by_contra hodd
            simp only [hodd, ↓reduceIte, h0, not_true_eq_false, iff_false] at hpt
            exact hpt hmt
          exact ⟨t / 2, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨i, ⟨_, hltp⟩, rfl⟩
          refine ⟨⟨Nat.zero_le _, hltp⟩, ?_⟩
          simp only [hltp, ↓reduceDIte]
          have hpt := hpar (2 * i) hltp
          have hev : (2 * i) % 2 = 0 := by omega
          simp only [hev, ↓reduceIte, h0, iff_true] at hpt
          exact hpt
      rw [hset, Finset.sum_image (fun x _ y _ h ↦ by omega), Finset.sum_filter]
    rw [htot_o, htot_m]
    exact hsw
  · let r := (p.length + 1) / 2
    let mseq : ℕ → ℝ :=
      fun i ↦ if i = 0 then 0 else if 2 * i - 1 < p.length then ew (2 * i - 1) else 0
    let oseq : ℕ → ℝ := fun j ↦ ew (2 * j)
    have hm_nn : ∀ i ≤ r, 0 ≤ mseq i := fun i _ ↦ by
      simp only [mseq]
      split_ifs
      · exact le_rfl
      · exact hew_nn _
      · exact le_rfl
    have hwin : ∀ a b : ℕ, a ≤ b → b < r → b - a + 1 < k →
        ∑ j ∈ Finset.Icc a b, oseq j ≤ ∑ i ∈ Finset.Icc a (b + 1), mseq i := by
      intro a b hab hbr hlen
      let lo := if a = 0 then 0 else 2 * a - 1
      let hi := min p.length (2 * b + 2)
      have hlo_lt : lo < hi := by simp only [lo, hi]; split_ifs <;> omega
      have hhi_le : hi ≤ p.length := Nat.min_le_left _ _
      have hstart : lo = 0 ∨ p.edges[lo]'(p.length_edges ▸ (by omega)) ∈ M.edgeSet := by
        by_cases ha0 : a = 0
        · left; simp [lo, ha0]
        · right
          have hlo_eq : lo = 2 * a - 1 := by simp [lo, ha0]
          have := hpar lo (by omega)
          have hodd : lo % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte, h0, not_false_eq_true, iff_true] at this
          exact this
      have hend : hi = p.length ∨ p.edges[hi - 1]'(p.length_edges ▸ (by omega)) ∈ M.edgeSet := by
        by_cases hcap : 2 * b + 2 ≤ p.length
        · right
          have hhi_eq : hi = 2 * b + 2 := Nat.min_eq_right hcap
          have := hpar (hi - 1) (by omega)
          have hodd : (hi - 1) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte, h0, not_false_eq_true, iff_true] at this
          exact this
        · left; exact Nat.min_eq_left (by omega)
      let S_nonM := (Finset.Ico lo hi).filter (fun i ↦
        if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∉ M.edgeSet else False)
      let S_M := (Finset.Ico lo hi).filter (fun i ↦
        if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∈ M.edgeSet else False)
      have hS_nonM : S_nonM = (Finset.Icc a b).image (fun j ↦ 2 * j) := by
        ext t
        simp only [S_nonM, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨ht1, ht2⟩, hnt⟩
          have hltp : t < p.length := by omega
          simp only [hltp, ↓reduceDIte] at hnt
          have hpt := hpar t hltp
          have hev : t % 2 = 0 := by
            by_contra hodd
            simp only [hodd, ↓reduceIte, h0, not_false_eq_true, iff_true] at hpt
            exact hnt hpt
          refine ⟨t / 2, ⟨?_, ?_⟩, by omega⟩
          · simp only [lo] at ht1; split_ifs at ht1 <;> omega
          · omega
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          have hltp : 2 * j < p.length := by omega
          refine ⟨⟨?_, by omega⟩, ?_⟩
          · simp only [lo]; split_ifs <;> omega
          · simp only [hltp, ↓reduceDIte]
            have hpt := hpar (2 * j) hltp
            have hev : (2 * j) % 2 = 0 := by omega
            simp only [hev, ↓reduceIte, h0, iff_false] at hpt
            exact hpt
      have hcard_nonM : S_nonM.card = b - a + 1 := by
        rw [hS_nonM, Finset.card_image_of_injective _ (fun x y h ↦ by omega), Nat.card_Icc]; omega
      have hineq := hslice_ineq hlo_lt hhi_le hstart hend
        (by change 1 ≤ S_nonM.card; omega) (by change S_nonM.card < k; omega)
      have hsum_o : ∑ i ∈ S_nonM, ew i = ∑ j ∈ Finset.Icc a b, oseq j := by
        rw [hS_nonM, Finset.sum_image (fun x _ y _ h ↦ by omega)]
      have hsum_m : ∑ i ∈ S_M, ew i = ∑ i ∈ Finset.Icc a (b + 1), mseq i := by
        have hS_M_sub : S_M =
            ((Finset.Icc a (b + 1)).filter (fun i ↦ i ≠ 0 ∧ 2 * i - 1 < p.length)).image
              (fun i ↦ 2 * i - 1) := by
          ext t
          simp only [S_M, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨ht1, ht2⟩, hmt⟩
            have hltp : t < p.length := by omega
            simp only [hltp, ↓reduceDIte] at hmt
            have hpt := hpar t hltp
            have hodd : t % 2 ≠ 0 := by
              intro hev
              simp only [hev, ↓reduceIte, h0, iff_false] at hpt
              exact hpt hmt
            refine ⟨(t + 1) / 2, ⟨⟨?_, ?_⟩, by omega, by omega⟩, by omega⟩
            · simp only [lo] at ht1; split_ifs at ht1 <;> omega
            · omega
          · rintro ⟨i, ⟨⟨hi1, hi2⟩, hi0, hltp⟩, rfl⟩
            refine ⟨⟨?_, by omega⟩, ?_⟩
            · simp only [lo]; split_ifs <;> omega
            · simp only [hltp, ↓reduceDIte]
              have hpt := hpar (2 * i - 1) hltp
              have hodd : (2 * i - 1) % 2 ≠ 0 := by omega
              simp only [hodd, ↓reduceIte, h0, not_false_eq_true, iff_true] at hpt
              exact hpt
        have hinj_odd : Set.InjOn (fun i : ℕ ↦ 2 * i - 1)
            (((Finset.Icc a (b + 1)).filter (fun i ↦ i ≠ 0 ∧ 2 * i - 1 < p.length)) : Set ℕ) := by
          intro x hx y hy heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hx hy; dsimp only at heq; omega
        rw [hS_M_sub, Finset.sum_image hinj_odd, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi0 : i = 0
        · simp [mseq, hi0]
        · by_cases hltp : 2 * i - 1 < p.length <;> simp [mseq, hi0, hltp]
      linarith
    have hsw := sliding_window_ineq hk hm_nn hwin
    have htot_o : ∑ i ∈ (Finset.Ico 0 p.length).filter (fun i ↦
        if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∉ M.edgeSet else False), ew i =
        ∑ j ∈ Finset.range r, oseq j := by
      have hset : (Finset.Ico 0 p.length).filter (fun i ↦
          if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∉ M.edgeSet else False) =
          (Finset.range r).image (fun j ↦ 2 * j) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, ht2⟩, hnt⟩
          simp only [ht2, ↓reduceDIte] at hnt
          have hpt := hpar t ht2
          have hev : t % 2 = 0 := by
            by_contra hodd
            simp only [hodd, ↓reduceIte, h0, not_false_eq_true, iff_true] at hpt
            exact hnt hpt
          exact ⟨t / 2, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩
          have hltp : 2 * j < p.length := by omega
          refine ⟨⟨Nat.zero_le _, hltp⟩, ?_⟩
          simp only [hltp, ↓reduceDIte]
          have hpt := hpar (2 * j) hltp
          have hev : (2 * j) % 2 = 0 := by omega
          simp only [hev, ↓reduceIte, h0, iff_false] at hpt
          exact hpt
      rw [hset, Finset.sum_image (fun x _ y _ h ↦ by omega)]
    have htot_m : ∑ i ∈ (Finset.Ico 0 p.length).filter (fun i ↦
        if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∈ M.edgeSet else False), ew i =
        ∑ i ∈ Finset.range (r + 1), mseq i := by
      have hset : (Finset.Ico 0 p.length).filter (fun i ↦
          if h : i < p.length then (p.edges[i]'(p.length_edges ▸ h)) ∈ M.edgeSet else False) =
          ((Finset.range (r + 1)).filter (fun i ↦ i ≠ 0 ∧ 2 * i - 1 < p.length)).image
            (fun i ↦ 2 * i - 1) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, ht2⟩, hmt⟩
          simp only [ht2, ↓reduceDIte] at hmt
          have hpt := hpar t ht2
          have hodd : t % 2 ≠ 0 := by
            intro hev
            simp only [hev, ↓reduceIte, h0, iff_false] at hpt
            exact hpt hmt
          exact ⟨(t + 1) / 2, ⟨by omega, by omega, by omega⟩, by omega⟩
        · rintro ⟨i, ⟨_, hi0, hltp⟩, rfl⟩
          refine ⟨⟨Nat.zero_le _, hltp⟩, ?_⟩
          simp only [hltp, ↓reduceDIte]
          have hpt := hpar (2 * i - 1) hltp
          have hodd : (2 * i - 1) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte, h0, not_false_eq_true, iff_true] at hpt
          exact hpt
      have hinj_odd : Set.InjOn (fun i : ℕ ↦ 2 * i - 1)
          (((Finset.range (r + 1)).filter (fun i ↦ i ≠ 0 ∧ 2 * i - 1 < p.length)) : Set ℕ) := by
        intro x hx y hy heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy; dsimp only at heq; omega
      rw [hset, Finset.sum_image hinj_odd, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi0 : i = 0
      · simp [mseq, hi0]
      · by_cases hltp : 2 * i - 1 < p.length <;> simp [mseq, hi0, hltp]
    rw [htot_o, htot_m]
    exact hsw

/-- Every simple alternating cycle in `M ∆ M'` has even length `2 * r` with `r ≥ 2`. -/
theorem alternating_cycle_even_length {G : SimpleGraph V} {M M' : G.Subgraph}
    (hM : M.IsMatching) (hM' : M'.IsMatching) {u : V}
    (c : (M.spanningCoe ∆ M'.spanningCoe).Walk u u) (hc : c.IsCycle) :
    Even c.length ∧ 4 ≤ c.length := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hpar := alternating_walk_edge_parity hM hM' c hc.edges_nodup
  have h0_lt : 0 < c.length := by omega
  have hl_lt : c.length - 1 < c.length := by omega
  have he0 := Walk.getElem_edges (p := c) (i := 0) (c.length_edges ▸ h0_lt)
  have heL := Walk.getElem_edges (p := c) (i := c.length - 1) (c.length_edges ▸ hl_lt)
  have hidx : c.length - 1 + 1 = c.length := by omega
  rw [hidx, c.getVert_length] at heL
  rw [c.getVert_zero, zero_add] at he0
  have ha0 : (M.spanningCoe ∆ M'.spanningCoe).Adj u (c.getVert 1) := by
    have h := c.edges_subset_edgeSet (he0 ▸ List.getElem_mem _)
    rw [SimpleGraph.mem_edgeSet] at h
    exact h
  have haL : (M.spanningCoe ∆ M'.spanningCoe).Adj u (c.getVert (c.length - 1)) := by
    have h := c.edges_subset_edgeSet (heL ▸ List.getElem_mem _)
    rw [SimpleGraph.mem_edgeSet] at h
    exact h.symm
  have hne : c.getVert 1 ≠ c.getVert (c.length - 1) := by
    intro heq
    have hnd := hc.support_nodup
    have h1 : c.support.tail[0]'(by rw [List.length_tail, Walk.length_support]; omega) =
        c.getVert 1 := by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem c (by omega)]
    have h2 : c.support.tail[c.length - 2]'(by rw [List.length_tail, Walk.length_support]; omega) =
        c.getVert (c.length - 1) := by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem c (by omega)]
      congr 1; omega
    have hidx_eq := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans (heq.trans h2.symm))
    omega
  have halt := (hM.isAlternating_symmDiff hM') hne ha0 haL
  simp only [Subgraph.spanningCoe_adj] at halt
  have hlast_par := hpar (c.length - 1) hl_lt
  rw [he0, heL] at hlast_par
  simp only [Subgraph.mem_edgeSet] at hlast_par
  rw [Subgraph.adj_comm] at hlast_par
  have hodd_last : (c.length - 1) % 2 ≠ 0 := by
    intro hev
    simp only [hev, ↓reduceIte] at hlast_par
    tauto
  exact ⟨⟨c.length / 2, by omega⟩, by omega⟩

/-- One-step cyclic rotation of a simple cycle preserves `IsCycle` and `edgeSet` while shifting
`edges` left by 1. -/
private lemma cycle_rotate_one {H : SimpleGraph V} {u : V} (c : H.Walk u u) (hc : c.IsCycle) :
    ∃ (u₁ : V) (c₁ : H.Walk u₁ u₁), c₁.IsCycle ∧ c₁.toSubgraph.edgeSet = c.toSubgraph.edgeSet ∧
      c₁.edges = c.edges.drop 1 ++ c.edges.take 1 := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ v₁ _ hadj tail =>
    let c₁ : H.Walk v₁ v₁ := tail.append (Walk.cons hadj Walk.nil)
    have hc₁_edges : c₁.edges = tail.edges ++ [s(u, v₁)] := by
      simp [c₁, Walk.edges_append]
    have hc₁_edges_rot : c₁.edges =
        (Walk.cons hadj tail).edges.drop 1 ++ (Walk.cons hadj tail).edges.take 1 := by
      simp [hc₁_edges]
    have hc₁_perm_edges : c₁.edges.Perm (Walk.cons hadj tail).edges := by
      rw [hc₁_edges, Walk.edges_cons]
      exact List.perm_append_singleton _ _
    have hc₁_trail : c₁.IsTrail :=
      ⟨hc₁_perm_edges.nodup_iff.mpr hc.edges_nodup⟩
    have hc₁_ne_nil : c₁ ≠ Walk.nil := by
      intro hn
      have hlen := congrArg Walk.length hn
      simp [c₁, Walk.length_append] at hlen
    have hc₁_supp_tail : c₁.support.tail.Perm (Walk.cons hadj tail).support.tail := by
      have hts : tail.support = v₁ :: tail.support.tail := by
        cases tail with
        | nil => rfl
        | cons _ _ => rfl
      have hne_t : tail.support ≠ [] := Walk.support_ne_nil tail
      have hs1' : c₁.support = tail.support ++ [v₁] := by
        simp [c₁, Walk.support_append]
      rw [hs1', List.tail_append_of_ne_nil hne_t, Walk.support_cons, List.tail_cons, hts]
      exact List.perm_append_singleton v₁ tail.support.tail
    have hc₁_cyc : c₁.IsCycle :=
      ⟨⟨hc₁_trail, hc₁_ne_nil⟩, hc₁_supp_tail.nodup_iff.mpr hc.support_nodup⟩
    have hc₁_edgeSet : c₁.toSubgraph.edgeSet = (Walk.cons hadj tail).toSubgraph.edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Subgraph.mem_edgeSet, Walk.adj_toSubgraph_iff_mem_edges]
        exact hc₁_perm_edges.mem_iff
    exact ⟨v₁, c₁, hc₁_cyc, hc₁_edgeSet, hc₁_edges_rot⟩

/-- On any cycle component `c` of `M ∆ M'`, if `M` has no weight-augmenting `j`-path AND no
weight-augmenting `j`-cycle for `1 ≤ j < k` (`k ≥ 2`), then
`(k - 1) * w(M' ∩ K) ≤ k * w(M ∩ K)` (`main.tex:1116-1133`, repaired for `r < k`). -/
theorem cycle_component_weight_bound [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {M M' : G.Subgraph} (hM : M.IsMatching) (hM' : M'.IsMatching)
    {k : ℕ} (hk : 2 ≤ k)
    (hnoP : ∀ j, 1 ≤ j → j < k → ¬HasWeightAugmentingKPath w M j)
    (hnoC : ∀ j, 1 ≤ j → j < k → ¬HasWeightAugmentingKCycle w M j)
    {u : V} (c : (M.spanningCoe ∆ M'.spanningCoe).Walk u u) (hc : c.IsCycle) :
    ((k - 1 : ℕ) : ℝ) * edgeSetWeight w (M'.edgeSet ∩ c.toSubgraph.edgeSet) ≤
      (k : ℝ) * edgeSetWeight w (M.edgeSet ∩ c.toSubgraph.edgeSet) := by
  classical
  let H := M.spanningCoe ∆ M'.spanningCoe
  have hHG : H ≤ G := symmDiff_le_sup.trans (sup_le M.spanningCoe_le M'.spanningCoe_le)
  -- Rotate `c` by 1 step if necessary so the first edge belongs to `M.edgeSet`
  suffices hrot : ∀ {u₀ : V} (c₀ : H.Walk u₀ u₀) (hc₀ : c₀.IsCycle),
      c₀.edges[0]'(c₀.length_edges ▸ Nat.lt_of_lt_of_le (by omega) hc₀.three_le_length) ∈
          M.edgeSet →
      ((k - 1 : ℕ) : ℝ) * edgeSetWeight w (M'.edgeSet ∩ c₀.toSubgraph.edgeSet) ≤
        (k : ℝ) * edgeSetWeight w (M.edgeSet ∩ c₀.toSubgraph.edgeSet) by
    have h3 := hc.three_le_length
    by_cases h0 : c.edges[0]'(c.length_edges ▸ (by omega)) ∈ M.edgeSet
    · exact hrot c hc h0
    · obtain ⟨u₁, c₁, hc₁_cyc, hc₁_edgeSet, hc₁_edges⟩ := cycle_rotate_one c hc
      have hc₁_len : c₁.length = c.length := by
        have := congrArg List.length hc₁_edges
        rw [c₁.length_edges, List.length_append, List.length_drop, List.length_take,
          c.length_edges] at this
        omega
      have hc₁_first : c₁.edges[0]'(c₁.length_edges ▸ (by omega)) ∈ M.edgeSet := by
        have hpar := alternating_walk_edge_parity hM hM' c hc.edges_nodup 1 (by omega)
        simp only [Nat.one_mod, one_ne_zero, ↓reduceIte, h0, not_false_eq_true, iff_true] at hpar
        have heq : c₁.edges[0]'(c₁.length_edges ▸ (by omega)) =
            c.edges[1]'(c.length_edges ▸ (by omega)) := by
          simp only [hc₁_edges]
          rw [List.getElem_append_left (by rw [List.length_drop, c.length_edges]; omega),
            List.getElem_drop]
        rwa [heq]
      rw [← hc₁_edgeSet]
      exact hrot c₁ hc₁_cyc hc₁_first
  -- Now assume `c₀.edges[0] ∈ M.edgeSet`
  intro u₀ c₀ hc₀ h0
  obtain ⟨⟨r, hr2⟩, h4⟩ := alternating_cycle_even_length hM hM' c₀ hc₀
  have hlen : c₀.length = 2 * r := by omega
  have hpar := alternating_walk_edge_parity hM hM' c₀ hc₀.edges_nodup
  have hM'_eq := inter_right_eq_sdiff_left_of_symmDiff_walk c₀
  let ew : ℕ → ℝ := fun i ↦ if h : i < c₀.length then w (c₀.edges[i]'(c₀.length_edges ▸ h)) else 0
  let mseq : ℕ → ℝ := fun i ↦ ew (2 * i)
  let oseq : ℕ → ℝ := fun j ↦ ew (2 * j + 1)
  let fM0 : ℕ → Sym2 V := fun i ↦
    if h : 2 * i < c₀.length then c₀.edges[2 * i]'(c₀.length_edges ▸ h) else s(u₀, u₀)
  let fO0 : ℕ → Sym2 V := fun j ↦
    if h : 2 * j + 1 < c₀.length then c₀.edges[2 * j + 1]'(c₀.length_edges ▸ h) else s(u₀, u₀)
  have hinjM0 : Set.InjOn fM0 ((Finset.range r) : Set ℕ) := by
    intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    simp only [fM0, show 2 * i < c₀.length by omega, show 2 * j < c₀.length by omega,
      ↓reduceDIte] at heq
    have := (List.Nodup.getElem_inj_iff hc₀.edges_nodup).mp heq; omega
  have hinjO0 : Set.InjOn fO0 ((Finset.range r) : Set ℕ) := by
    intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    simp only [fO0, show 2 * i + 1 < c₀.length by omega, show 2 * j + 1 < c₀.length by omega,
      ↓reduceDIte] at heq
    have := (List.Nodup.getElem_inj_iff hc₀.edges_nodup).mp heq; omega
  have hsetM0 :
      M.edgeSet ∩ c₀.toSubgraph.edgeSet = ((Finset.range r).image fM0 : Set (Sym2 V)) := by
    ext e
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨heM, hec⟩
      have he_list : e ∈ c₀.edges := by
        induction e using Sym2.ind with | _ a b => exact c₀.adj_toSubgraph_iff_mem_edges.mp hec
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he_list
      have hlt : idx < c₀.length := c₀.length_edges ▸ hidx
      have hpt := hpar idx hlt
      have hev : idx % 2 = 0 := by
        by_contra hodd
        simp only [hodd, ↓reduceIte, h0, not_true_eq_false, iff_false] at hpt
        exact hpt heM
      refine ⟨idx / 2, by omega, ?_⟩
      have h2 : 2 * (idx / 2) = idx := by omega
      simp only [fM0, h2, hlt, ↓reduceDIte]
    · rintro ⟨i, hi, rfl⟩
      have hlt : 2 * i < c₀.length := by omega
      simp only [fM0, hlt, ↓reduceDIte]
      have hpt := hpar (2 * i) hlt
      have hev : (2 * i) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte, h0, iff_true] at hpt
      refine ⟨hpt, ?_⟩
      have hmem := List.getElem_mem (c₀.length_edges ▸ hlt)
      generalize c₀.edges[2 * i]'(c₀.length_edges ▸ hlt) = e at hmem
      induction e using Sym2.ind with | _ a b => exact c₀.adj_toSubgraph_iff_mem_edges.mpr hmem
  have hsetO0 :
      c₀.toSubgraph.edgeSet \ M.edgeSet = ((Finset.range r).image fO0 : Set (Sym2 V)) := by
    ext e
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hec, hnM⟩
      have he_list : e ∈ c₀.edges := by
        induction e using Sym2.ind with | _ a b => exact c₀.adj_toSubgraph_iff_mem_edges.mp hec
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he_list
      have hlt : idx < c₀.length := c₀.length_edges ▸ hidx
      have hpt := hpar idx hlt
      have hodd : idx % 2 ≠ 0 := by
        intro hev; simp only [hev, ↓reduceIte, h0, iff_true] at hpt; exact hnM hpt
      refine ⟨idx / 2, by omega, ?_⟩
      have h2 : 2 * (idx / 2) + 1 = idx := by omega
      simp only [fO0, h2, hlt, ↓reduceDIte]
    · rintro ⟨j, hj, rfl⟩
      have hlt : 2 * j + 1 < c₀.length := by omega
      simp only [fO0, hlt, ↓reduceDIte]
      have hpt := hpar (2 * j + 1) hlt
      have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte, h0, not_true_eq_false, iff_false] at hpt
      refine ⟨?_, hpt⟩
      have hmem := List.getElem_mem (c₀.length_edges ▸ hlt)
      generalize c₀.edges[2 * j + 1]'(c₀.length_edges ▸ hlt) = e at hmem
      induction e using Sym2.ind with | _ a b => exact c₀.adj_toSubgraph_iff_mem_edges.mpr hmem
  have htot_m : edgeSetWeight w (M.edgeSet ∩ c₀.toSubgraph.edgeSet) =
      ∑ i ∈ Finset.range r, mseq i := by
    rw [hsetM0, edgeSetWeight_eq_sum_finset, Finset.sum_image hinjM0]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp [fM0, mseq, ew, show 2 * i < c₀.length by omega]
  have htot_o : edgeSetWeight w (c₀.toSubgraph.edgeSet \ M.edgeSet) =
      ∑ j ∈ Finset.range r, oseq j := by
    rw [hsetO0, edgeSetWeight_eq_sum_finset, Finset.sum_image hinjO0]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    simp [fO0, oseq, ew, show 2 * j + 1 < c₀.length by omega]
  have hcard_o : (c₀.toSubgraph.edgeSet \ M.edgeSet).ncard = r := by
    rw [hsetO0, Set.ncard_coe_finset, Finset.card_image_of_injOn hinjO0, Finset.card_range]
  rw [hM'_eq]
  -- Case split: `r < k` (short even cycle) vs `k ≤ r` (cyclic shift of `(k-1)`-paths)
  by_cases hrk : r < k
  · have hle : edgeSetWeight w (c₀.toSubgraph.edgeSet \ M.edgeSet) ≤
        edgeSetWeight w (M.edgeSet ∩ c₀.toSubgraph.edgeSet) := by
      by_contra hlt
      push Not at hlt
      let cG : G.Walk u₀ u₀ := c₀.mapLe hHG
      have hcG_adj : ∀ a b, cG.toSubgraph.Adj a b ↔ c₀.toSubgraph.Adj a b := fun a b ↦ by
        simp [cG]
      have hcG_edges : cG.toSubgraph.edgeSet = c₀.toSubgraph.edgeSet := by
        ext e; induction e using Sym2.ind with | _ a b => exact hcG_adj a b
      have hcG_alt : cG.toSubgraph.spanningCoe.IsAlternating M.spanningCoe := by
        refine (hM.isAlternating_symmDiff hM').mono fun a b hab ↦ ?_
        rw [Subgraph.spanningCoe_adj, hcG_adj] at hab
        exact c₀.toSubgraph.adj_sub hab
      have hcG_match : (symmDiffSubgraph M cG.toSubgraph).IsMatching :=
        isMatching_of_symmDiff_cycle hM (hc₀.mapLe hHG) hcG_alt
      have hwt : matchingWeight w M < matchingWeight w (symmDiffSubgraph M cG.toSubgraph) := by
        rw [matchingWeight_symmDiffSubgraph_gt_iff, hcG_edges]; exact hlt
      exact hnoC r (by omega) hrk (hasWeightAugmentingKCycle_iff.mpr
        ⟨u₀, cG, ⟨hc₀.mapLe hHG, hcG_alt, hcG_match, hwt, hcG_edges ▸ hcard_o⟩⟩)
    have hnn : 0 ≤ edgeSetWeight w (M.edgeSet ∩ c₀.toSubgraph.edgeSet) :=
      edgeSetWeight_nonneg (Set.toFinite _) fun e he ↦ hw e (M.edgeSet_subset he.1)
    have hcast : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    nlinarith
  · push Not at hrk
    rw [htot_o, htot_m]
    refine cyclic_shift_ineq hk hrk fun t ht ↦ ?_
    let rot : H.Walk (c₀.getVert (2 * t)) (c₀.getVert (2 * t)) :=
      (walkDrop c₀ (2 * t) (by omega)).append (walkTake c₀ (2 * t) (by omega))
    have hrot_len : rot.length = 2 * r := by
      simp [rot, Walk.length_append, walkDrop_length, walkTake_length]; omega
    have hrot_edges : rot.edges = c₀.edges.drop (2 * t) ++ c₀.edges.take (2 * t) := by
      simp [rot, Walk.edges_append, walkDrop_edges, walkTake_edges]
    let q := walkTake rot (2 * k - 1) (by rw [hrot_len]; omega)
    have hq_len : q.length = 2 * k - 1 := walkTake_length _ _ _
    have hq_edges_len : q.edges.length = 2 * k - 1 := by rw [q.length_edges, hq_len]
    have hq_edges_elem : ∀ s (hs : s < 2 * k - 1),
        q.edges[s]'(by rw [hq_edges_len]; exact hs) =
          c₀.edges[(2 * t + s) % (2 * r)]'(by
            rw [c₀.length_edges, hlen]; exact Nat.mod_lt _ (by omega)) := by
      intro s hs
      have hq_e : q.edges = rot.edges.take (2 * k - 1) := walkTake_edges _ _ _
      simp only [hq_e, List.getElem_take, hrot_edges]
      by_cases hsplit : s < 2 * r - 2 * t
      · have hdl : s < (c₀.edges.drop (2 * t)).length := by
          rw [List.length_drop, c₀.length_edges, hlen]; omega
        rw [List.getElem_append_left hdl, List.getElem_drop]
        congr 1; rw [Nat.mod_eq_of_lt (by omega)]
      · have hdl : (c₀.edges.drop (2 * t)).length = 2 * r - 2 * t := by
          rw [List.length_drop, c₀.length_edges, hlen]
        rw [List.getElem_append_right (by omega), List.getElem_take]
        congr 1
        rw [hdl]
        have h1 : 2 * t + s = 1 * (2 * r) + (s - (2 * r - 2 * t)) := by omega
        rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hq_path : q.IsPath := by
      rw [Walk.isPath_def]
      have hrot_supp : rot.support =
          c₀.support.drop (2 * t) ++ (c₀.support.take (2 * t + 1)).tail := by
        simp [rot, Walk.support_append, walkDrop_support, walkTake_support]
      have hq_supp : q.support = rot.support.take (2 * k) := by
        have := walkTake_support rot (2 * k - 1) (by rw [hrot_len]; omega)
        have h2k : 2 * k - 1 + 1 = 2 * k := by omega
        rwa [h2k] at this
      have hrot_tail_nodup : rot.support.tail.Nodup := by
        have hperm : rot.support.tail.Perm c₀.support.tail := by
          have hhead_c : c₀.support.head (Walk.support_ne_nil c₀) = u₀ := Walk.head_support c₀
          have hcs : c₀.support = u₀ :: c₀.support.tail := by
            cases h : c₀.support with
            | nil => exact (Walk.support_ne_nil c₀ h).elim
            | cons hd tl =>
              have : hd = u₀ := by simpa [h] using hhead_c
              simp [this]
          have htail_eq : rot.support.tail =
              c₀.support.tail.drop (2 * t) ++ c₀.support.tail.take (2 * t) := by
            rw [hrot_supp, hcs]
            cases ht0 : 2 * t with
            | zero =>
              have htake1 : (c₀.support.take 1).tail = [] := by
                cases c₀.support <;> simp
              simp [List.drop_zero, List.take_zero, htake1]
            | succ m =>
              simp only [List.drop_succ_cons, List.take_succ_cons, List.tail_cons]
              have hne_drop : c₀.support.tail.drop m ≠ [] := by
                intro hemp
                have hlen_d := congrArg List.length hemp
                rw [List.length_drop, List.length_tail, Walk.length_support, hlen] at hlen_d
                simp at hlen_d; omega
              rw [List.tail_append_of_ne_nil hne_drop, List.tail_drop]
          rw [htail_eq]
          exact List.perm_append_comm.trans (by rw [List.take_append_drop])
        exact hperm.nodup_iff.mpr hc₀.support_nodup
      have hq_sub_dropLast : q.support = rot.support.dropLast.take (2 * k) := by
        rw [hq_supp]
        exact list_take_eq_dropLast_take rot.support (by rw [Walk.length_support, hrot_len]; omega)
      have hdl_perm : rot.support.dropLast.Perm rot.support.tail := by
        have hne := Walk.support_ne_nil rot
        have hhead : rot.support.head hne = c₀.getVert (2 * t) := Walk.head_support rot
        have hlast : rot.support.getLast hne = c₀.getVert (2 * t) := Walk.getLast_support rot
        have h1 : rot.support = rot.support.dropLast ++ [c₀.getVert (2 * t)] := by
          have hdl := (List.dropLast_append_getLast hne).symm
          rwa [hlast] at hdl
        have h2 : rot.support = c₀.getVert (2 * t) :: rot.support.tail := by
          cases hs : rot.support with
          | nil => exact (hne hs).elim
          | cons hd tl =>
            have : hd = c₀.getVert (2 * t) := by simpa [hs] using hhead
            simp [this]
        have heq : rot.support.dropLast ++ [c₀.getVert (2 * t)] =
            c₀.getVert (2 * t) :: rot.support.tail := h1.symm.trans h2
        have hperm := List.perm_append_singleton (c₀.getVert (2 * t)) rot.support.dropLast
        rw [heq] at hperm
        exact (List.perm_cons (c₀.getVert (2 * t))).mp hperm.symm
      rw [hq_sub_dropLast]
      exact (hdl_perm.nodup_iff.mpr hrot_tail_nodup).take
    have hq_nil : ¬q.Nil := by
      intro hn; have := Walk.length_eq_zero_iff.mpr hn; rw [hq_len] at this; omega
    have hq_first_M : q.edges[0]'(by rw [hq_edges_len]; omega) ∈ M.edgeSet := by
      rw [hq_edges_elem 0 (by omega)]
      have hlt : (2 * t + 0) % (2 * r) < c₀.length := by rw [hlen]; exact Nat.mod_lt _ (by omega)
      have hpt := hpar ((2 * t + 0) % (2 * r)) hlt
      have hev : (2 * t + 0) % (2 * r) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 r)]; omega
      simp only [hev, ↓reduceIte, h0, iff_true] at hpt
      exact hpt
    have hq_last_M : q.edges[2 * k - 2]'(by rw [hq_edges_len]; omega) ∈ M.edgeSet := by
      rw [hq_edges_elem (2 * k - 2) (by omega)]
      have hlt : (2 * t + (2 * k - 2)) % (2 * r) < c₀.length := by
        rw [hlen]; exact Nat.mod_lt _ (by omega)
      have hpt := hpar ((2 * t + (2 * k - 2)) % (2 * r)) hlt
      have hev : (2 * t + (2 * k - 2)) % (2 * r) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 r)]; omega
      simp only [hev, ↓reduceIte, h0, iff_true] at hpt
      exact hpt
    have hu_cond : (∀ y, q.toSubgraph.Adj (c₀.getVert (2 * t)) y →
        ¬M.Adj (c₀.getVert (2 * t)) y) → c₀.getVert (2 * t) ∉ M.verts := by
      intro hno_adj
      have he0 := Walk.getElem_edges (p := q) (i := 0) (by rw [hq_edges_len]; omega)
      have hq0 : q.getVert 0 = c₀.getVert (2 * t) := q.getVert_zero
      rw [hq0, zero_add] at he0
      have hq_a : q.toSubgraph.Adj (c₀.getVert (2 * t)) (q.getVert 1) :=
        q.adj_toSubgraph_iff_mem_edges.mpr (he0 ▸ List.getElem_mem _)
      exact (hno_adj _ hq_a (Subgraph.mem_edgeSet.mp (he0 ▸ hq_first_M))).elim
    have hv_cond : (∀ y, q.toSubgraph.Adj (rot.getVert (2 * k - 1)) y →
        ¬M.Adj (rot.getVert (2 * k - 1)) y) → rot.getVert (2 * k - 1) ∉ M.verts := by
      intro hno_adj
      have heL := Walk.getElem_edges (p := q) (i := 2 * k - 2) (by rw [hq_edges_len]; omega)
      have hidx : 2 * k - 2 + 1 = q.length := by rw [hq_len]; omega
      have hqL : q.getVert q.length = rot.getVert (2 * k - 1) := q.getVert_length
      rw [hidx, hqL] at heL
      have hq_a : q.toSubgraph.Adj (rot.getVert (2 * k - 1)) (q.getVert (2 * k - 2)) :=
        (q.adj_toSubgraph_iff_mem_edges.mpr (heL ▸ List.getElem_mem _)).symm
      exact (hno_adj _ hq_a ((Subgraph.mem_edgeSet.mp (heL ▸ hq_last_M)).symm)).elim
    let fM : ℕ → Sym2 V := fun s ↦
      if h : 2 * s < 2 * k - 1 then q.edges[2 * s]'(by rw [hq_edges_len]; exact h) else s(u₀, u₀)
    let fO : ℕ → Sym2 V := fun s ↦
      if h : 2 * s + 1 < 2 * k - 1 then q.edges[2 * s + 1]'(by rw [hq_edges_len]; exact h)
      else s(u₀, u₀)
    have hq_par := alternating_walk_edge_parity hM hM' q hq_path.edges_nodup
    have hset_M :
        M.edgeSet ∩ q.toSubgraph.edgeSet = ((Finset.range k).image fM : Set (Sym2 V)) := by
      ext e
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨heM, heq⟩
        have he_list : e ∈ q.edges := by
          induction e using Sym2.ind with | _ a b => exact q.adj_toSubgraph_iff_mem_edges.mp heq
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he_list
        have hlt : idx < q.length := q.length_edges ▸ hidx
        have hpt := hq_par idx hlt
        have hev : idx % 2 = 0 := by
          by_contra hodd
          simp only [hodd, ↓reduceIte, hq_first_M, not_true_eq_false, iff_false] at hpt
          exact hpt heM
        refine ⟨idx / 2, by omega, ?_⟩
        have h2 : 2 * (idx / 2) = idx := by omega
        have hlt' : idx < 2 * k - 1 := by omega
        simp only [fM, h2, hlt', ↓reduceDIte]
      · rintro ⟨s, hs, rfl⟩
        have hlt : 2 * s < 2 * k - 1 := by omega
        simp only [fM, hlt, ↓reduceDIte]
        have hpt := hq_par (2 * s) (by rw [hq_len]; exact hlt)
        have hev : (2 * s) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte, hq_first_M, iff_true] at hpt
        refine ⟨hpt, ?_⟩
        have hmem := List.getElem_mem (by rw [hq_edges_len]; exact hlt)
        generalize q.edges[2 * s]'(by rw [hq_edges_len]; exact hlt) = e at hmem
        induction e using Sym2.ind with | _ a b => exact q.adj_toSubgraph_iff_mem_edges.mpr hmem
    have hset_O : q.toSubgraph.edgeSet \ M.edgeSet =
        ((Finset.range (k - 1)).image fO : Set (Sym2 V)) := by
      ext e
      simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨heq, hnM⟩
        have he_list : e ∈ q.edges := by
          induction e using Sym2.ind with | _ a b => exact q.adj_toSubgraph_iff_mem_edges.mp heq
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he_list
        have hlt : idx < q.length := q.length_edges ▸ hidx
        have hpt := hq_par idx hlt
        have hodd : idx % 2 ≠ 0 := by
          intro hev; simp only [hev, ↓reduceIte, hq_first_M, iff_true] at hpt; exact hnM hpt
        refine ⟨idx / 2, by omega, ?_⟩
        have h2 : 2 * (idx / 2) + 1 = idx := by omega
        have hlt' : idx < 2 * k - 1 := by omega
        simp only [fO, h2, hlt', ↓reduceDIte]
      · rintro ⟨s, hs, rfl⟩
        have hlt : 2 * s + 1 < 2 * k - 1 := by omega
        simp only [fO, hlt, ↓reduceDIte]
        have hpt := hq_par (2 * s + 1) (by rw [hq_len]; exact hlt)
        have hodd : (2 * s + 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, hq_first_M, not_true_eq_false, iff_false] at hpt
        refine ⟨?_, hpt⟩
        have hmem := List.getElem_mem (by rw [hq_edges_len]; exact hlt)
        generalize q.edges[2 * s + 1]'(by rw [hq_edges_len]; exact hlt) = e at hmem
        induction e using Sym2.ind with | _ a b => exact q.adj_toSubgraph_iff_mem_edges.mpr hmem
    have hinjM : Set.InjOn fM ((Finset.range k) : Set ℕ) := by
      intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      simp only [fM, show 2 * i < 2 * k - 1 by omega, show 2 * j < 2 * k - 1 by omega,
        ↓reduceDIte] at heq
      have := (List.Nodup.getElem_inj_iff hq_path.edges_nodup).mp heq; omega
    have hinjO : Set.InjOn fO ((Finset.range (k - 1)) : Set ℕ) := by
      intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      simp only [fO, show 2 * i + 1 < 2 * k - 1 by omega, show 2 * j + 1 < 2 * k - 1 by omega,
        ↓reduceDIte] at heq
      have := (List.Nodup.getElem_inj_iff hq_path.edges_nodup).mp heq; omega
    have hcard_q : (q.toSubgraph.edgeSet \ M.edgeSet).ncard = k - 1 := by
      rw [hset_O, Set.ncard_coe_finset, Finset.card_image_of_injOn hinjO, Finset.card_range]
    have hle := subpath_weight_le hM hM' q hq_path hq_nil hu_cond hv_cond hcard_q
      (hnoP (k - 1) (by omega) (by omega))
    rw [hset_M, hset_O, edgeSetWeight_eq_sum_finset, edgeSetWeight_eq_sum_finset,
      Finset.sum_image hinjM, Finset.sum_image hinjO] at hle
    have hsumO : ∑ s ∈ Finset.range (k - 1), w (fO s) =
        ∑ s ∈ Finset.range (k - 1), oseq ((t + s) % r) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hlt : 2 * s + 1 < 2 * k - 1 := by omega
      simp only [fO, hlt, ↓reduceDIte, hq_edges_elem (2 * s + 1) hlt, oseq, ew]
      have hmod_lt : 2 * ((t + s) % r) + 1 < c₀.length := by
        rw [hlen]; have := Nat.mod_lt (t + s) (by omega : 0 < r); omega
      simp only [hmod_lt, ↓reduceDIte]
      congr 2
      have hdiv := Nat.div_add_mod (t + s) r
      have h1 : 2 * t + (2 * s + 1) = (t + s) / r * (2 * r) + (2 * ((t + s) % r) + 1) := by
        have := congrArg (2 * ·) hdiv; linarith
      rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hsumM : ∑ s ∈ Finset.range k, w (fM s) =
        ∑ s ∈ Finset.range k, mseq ((t + s) % r) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hlt : 2 * s < 2 * k - 1 := by omega
      simp only [fM, hlt, ↓reduceDIte, hq_edges_elem (2 * s) hlt, mseq, ew]
      have hmod_lt : 2 * ((t + s) % r) < c₀.length := by
        rw [hlen]; have := Nat.mod_lt (t + s) (by omega : 0 < r); omega
      simp only [hmod_lt, ↓reduceDIte]
      congr 2
      have hdiv := Nat.div_add_mod (t + s) r
      have h1 : 2 * t + 2 * s = (t + s) / r * (2 * r) + 2 * ((t + s) % r) := by
        have := congrArg (2 * ·) hdiv; linarith
      rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    linarith

end Papers.arxiv_2104_13098

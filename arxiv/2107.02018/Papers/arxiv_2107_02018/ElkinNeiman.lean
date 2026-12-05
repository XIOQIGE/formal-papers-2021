module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Finn Stutzenstein, "Spanner
   Approximations in Practice", arXiv:2107.02018, https://arxiv.org/abs/2107.02018. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02018.ConnectivityBounds
public import Papers.arxiv_2107_02018.Defs

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Elkin–Neiman (`EN`) Reversed-BFS Spanner Algorithm

This module formalizes the mathematical properties of the centralized reversed-BFS Elkin–Neiman
(`EN`) spanner implementation from Section 2 (`main.tex:154`), Section 3 (`main.tex:200-214`),
and Appendix A (`Algorithm 1`, `main.tex:420-464`) of Chimani and Stutzenstein, *"Spanner
Approximations in Practice"* (`arXiv:2107.02018`):

## Main definitions

* `enMessage`, `enSenderBall`, `enReceiverBall`: sender-centric broadcast messages
  `m_u(x) = r_u - d_G(u, x)` and distance-`k` sender/receiver neighborhoods
  (`main.tex:154, 207-212`).
* `IsShortestPathFirstStep`: shortest-path first-edge selector (`main.tex:203, 212`).
* `enMaxMsg`, `enSpanner`: receiver-centric aggregation `max_{u} m_u(x)` and resulting spanner
  subgraph (`main.tex:154, 210-212`).
* `enRate`, `enSingleVertexFailProb`: exponential rate `β = ln(3n/ε) / k` and per-vertex
  tail probability `exp(-β k)` (`main.tex:214, 430, 463`).

## Main results

* `enReceiverBall_eq_enSenderBall`, `enMessage_eq_reversed`,
  `enFirstEdge_iff_senderShortestPathEdge` (`main.tex:203, 207-212`): reversing `EN` from
  sender-centric broadcasts to receiver-centric depth-`k` BFS computes identical neighborhoods,
  message values, and shortest-path incident edges.
* `exists_isShortestPathFirstStep`: every simple graph admits a shortest-path first-step
  selector.
* `isUnweightedMultSpanner_enSpanner` (`main.tex:154, 205, 207-212`): whenever `1 ≤ k` and
  `0 ≤ r u < k` for every vertex `u`, `enSpanner G r k firstStep` is deterministically an
  unweighted multiplicative `(2k - 1)`-spanner of `G`.
* `card_sub_components_le_spannerSize_enSpanner` (`main.tex:205`): every valid `EN` output
  satisfies the corrected feasibility lower bound `|E'| ≥ n - c`.
* `enSingleVertexFailProb_eq`, `enSingleVertexFailProb_strictMono` (`main.tex:214, 430, 463`):
  exact tail probability `exp(-β k) = ε / (3n)` and strict monotonicity in `ε > 0`.
* `exists_en_mutatedEdge_bug_counterexample`: compiling counterexample illustrating the
  variable-reuse discrepancy in Appendix A Algorithm 1 line 445 (`main.tex:445`, documented in
  `README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2107_02018

open SimpleGraph

/-! ### Sender-centric vs. receiver-centric (reversed) formulation (`main.tex:154, 203, 207-212`) -/

section ReversedEquivalence

variable {V : Type*}

/-- Message value `m_u(x) = r_u - d_G(u, x)` broadcast by `u` and received at `x`
(`main.tex:154`). -/
noncomputable def enMessage (G : SimpleGraph V) (r : V → ℝ) (u x : V) : ℝ :=
  r u - (G.dist u x : ℝ)

/-- Vertices `u` whose depth-`k` broadcast reaches `x` (`d_G(u, x) ≤ k`, `main.tex:209`). -/
def enSenderBall (G : SimpleGraph V) (k : ℕ) (x : V) : Set V :=
  { u : V | G.edist u x ≤ k }

/-- Vertices `u` discovered by a receiver-centric depth-`k` BFS starting at `x`
(`d_G(x, u) ≤ k`, `main.tex:212`). -/
def enReceiverBall (G : SimpleGraph V) (k : ℕ) (x : V) : Set V :=
  { u : V | G.edist x u ≤ k }

/-- **Reversed-BFS neighborhood equivalence (`main.tex:212`)**: on an undirected graph,
a depth-`k` BFS from `x` discovers the exact set of vertices `u` that broadcast to `x`. -/
theorem enReceiverBall_eq_enSenderBall (G : SimpleGraph V) (k : ℕ) (x : V) :
    enReceiverBall G k x = enSenderBall G k x := by
  ext u
  simp only [enReceiverBall, enSenderBall, Set.mem_ofPred_eq, G.edist_comm]

/-- **Reversed-BFS message equivalence (`main.tex:212`)**: the message value `m_u(x)` computed
using receiver-centric distance `d_G(x, u)` equals the sender-centric value `r_u - d_G(u, x)`. -/
theorem enMessage_eq_reversed (G : SimpleGraph V) (r : V → ℝ) (u x : V) :
    enMessage G r u x = r u - (G.dist x u : ℝ) := by
  rw [enMessage, G.dist_comm]

/-- **Reversed-BFS shortest-path edge equivalence (`main.tex:203, 212`)**:
for an undirected graph, an edge `{x, y}` is the first edge on a shortest `x`-to-`u` path if
and only if `{x, y}` is adjacent to `x` and lies on a shortest `u`-to-`x` path. -/
theorem enFirstEdge_iff_senderShortestPathEdge (G : SimpleGraph V) {x y u : V} :
    (G.Adj x y ∧ G.dist y u + 1 = G.dist x u) ↔
      (G.Adj x y ∧ G.dist u y + 1 = G.dist u x) := by
  rw [G.dist_comm (u := y) (v := u), G.dist_comm (u := x) (v := u)]

/-- A shortest-path first-step selector `firstStep x u` chooses, for every reachable `u ≠ x`,
a neighbor `y` of `x` on a shortest `x`-to-`u` path (`main.tex:154, 203`). -/
def IsShortestPathFirstStep (G : SimpleGraph V) (firstStep : V → V → V) : Prop :=
  ∀ x u : V, G.Reachable x u → x ≠ u →
    G.Adj x (firstStep x u) ∧ G.dist (firstStep x u) u + 1 = G.dist x u

/-- Characterization of `IsShortestPathFirstStep`. -/
theorem isShortestPathFirstStep_iff {G : SimpleGraph V} {firstStep : V → V → V} :
    IsShortestPathFirstStep G firstStep ↔
      ∀ x u : V, G.Reachable x u → x ≠ u →
        G.Adj x (firstStep x u) ∧ G.dist (firstStep x u) u + 1 = G.dist x u :=
  Iff.rfl

private lemma edist_eq_natCast_dist {G : SimpleGraph V} {u v : V} (hr : G.Reachable u v) :
    G.edist u v = (G.dist u v : ℕ∞) := by
  rw [SimpleGraph.dist, ENat.natCast_toNat (G.edist_ne_top_iff_reachable.mpr hr)]

/-- Every simple graph admits a shortest-path first-step selector. -/
theorem exists_isShortestPathFirstStep (G : SimpleGraph V) :
    ∃ firstStep : V → V → V, IsShortestPathFirstStep G firstStep := by
  classical
  have hstep : ∀ x u : V, G.Reachable x u → x ≠ u →
      ∃ y : V, G.Adj x y ∧ G.dist y u + 1 = G.dist x u := by
    intro x u hr hne
    have hpos : 0 < G.dist x u :=
      Nat.pos_of_ne_zero fun h0 ↦ hne ((G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (not_not.mpr hr))
    have hed : G.edist u x = ((G.dist x u - 1 : ℕ) + 1 : ℕ) := by
      rw [G.edist_comm, edist_eq_natCast_dist hr, Nat.sub_add_cancel hpos]
    obtain ⟨y, hyx, huy⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hed
    have hxy : G.Adj x y := hyx.symm
    have hryu : G.Reachable y u := hxy.symm.reachable.trans hr
    have hdist_yu : G.dist y u = G.dist x u - 1 := by
      have h1 : ((G.dist y u : ℕ) : ℕ∞) = ((G.dist x u - 1 : ℕ) : ℕ∞) := by
        rw [← edist_eq_natCast_dist hryu, G.edist_comm, huy]
      exact_mod_cast h1
    exact ⟨y, hxy, by omega⟩
  refine ⟨fun x u ↦ if h : G.Reachable x u ∧ x ≠ u then (hstep x u h.1 h.2).choose else x,
    fun x u hr hne ↦ ?_⟩
  dsimp only
  split_ifs with h
  · exact (hstep x u hr hne).choose_spec
  · exact absurd ⟨hr, hne⟩ h

end ReversedEquivalence

/-! ### Deterministic `(2k - 1)`-spanner correctness of `EN` (`main.tex:154, 205, 207-212`) -/

section ENCorrectness

variable {V : Type*}

/-- Maximum message value `M(x) = max_{u : d_G(x, u) ≤ k} m_u(x)` aggregated at receiver `x`
(`main.tex:154, 210`). -/
noncomputable def enMaxMsg (G : SimpleGraph V) [Fintype V] (r : V → ℝ) (k : ℕ) (x : V) : ℝ :=
  (G.metricBallFinset x k).sup' (Finset.card_pos.mp (G.card_metricBallFinset_pos x k))
    (fun u ↦ enMessage G r u x)

/-- Every `u` in `G.metricBallFinset x k` satisfies `enMessage G r u x ≤ enMaxMsg G r k x`. -/
theorem enMessage_le_enMaxMsg [Fintype V] (G : SimpleGraph V) (r : V → ℝ) (k : ℕ)
    {x u : V} (hu : u ∈ G.metricBallFinset x k) :
    enMessage G r u x ≤ enMaxMsg G r k x :=
  Finset.le_sup' (fun v ↦ enMessage G r v x) hu

/-- Some vertex `u ∈ G.metricBallFinset x k` attains `enMaxMsg G r k x`. -/
theorem exists_mem_enMessage_eq_enMaxMsg [Fintype V] (G : SimpleGraph V) (r : V → ℝ)
    (k : ℕ) (x : V) :
    ∃ u ∈ G.metricBallFinset x k, enMessage G r u x = enMaxMsg G r k x := by
  obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup'
    (Finset.card_pos.mp (G.card_metricBallFinset_pos x k)) (fun v ↦ enMessage G r v x)
  exact ⟨u, hu, heq.symm⟩

/-- `r x ≤ enMaxMsg G r k x` (since `x` always belongs to its own distance-`k` ball). -/
theorem self_le_enMaxMsg [Fintype V] (G : SimpleGraph V) (r : V → ℝ) (k : ℕ) (x : V) :
    r x ≤ enMaxMsg G r k x := by
  have hle := enMessage_le_enMaxMsg G r k (G.self_mem_metricBallFinset x k)
  simpa [enMessage] using hle

/-- The spanner subgraph output by the Elkin–Neiman (`EN`) algorithm (`main.tex:154, 212`):
each receiver `x` adds `firstStep x u` for every `u` within distance `k` satisfying
`m_u(x) ≥ M(x) - 1`. -/
def enSpanner (G : SimpleGraph V) [Fintype V] (r : V → ℝ) (k : ℕ)
    (firstStep : V → V → V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧
    ((∃ u ∈ G.metricBallFinset a k, u ≠ a ∧
        enMaxMsg G r k a - 1 ≤ enMessage G r u a ∧ firstStep a u = b) ∨
     (∃ u ∈ G.metricBallFinset b k, u ≠ b ∧
        enMaxMsg G r k b - 1 ≤ enMessage G r u b ∧ firstStep b u = a))
  symm := ⟨fun _ _ ⟨hG, h⟩ ↦ ⟨hG.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hG, _⟩ ↦ G.loopless.irrefl _ hG⟩

/-- `enSpanner G r k firstStep` is a spanning subgraph of `G`. -/
theorem enSpanner_le [Fintype V] (G : SimpleGraph V) (r : V → ℝ) (k : ℕ)
    (firstStep : V → V → V) :
    enSpanner G r k firstStep ≤ G :=
  fun _ _ h ↦ h.1

/-- Adjacency characterization of `enSpanner`. -/
theorem enSpanner_adj [Fintype V] {G : SimpleGraph V} {r : V → ℝ} {k : ℕ}
    {firstStep : V → V → V} {a b : V} :
    (enSpanner G r k firstStep).Adj a b ↔ G.Adj a b ∧
      ((∃ u ∈ G.metricBallFinset a k, u ≠ a ∧
          enMaxMsg G r k a - 1 ≤ enMessage G r u a ∧ firstStep a u = b) ∨
       (∃ u ∈ G.metricBallFinset b k, u ≠ b ∧
          enMaxMsg G r k b - 1 ≤ enMessage G r u b ∧ firstStep b u = a)) :=
  Iff.rfl

private lemma edist_lt_top_of_mem_metricBallFinset [Fintype V] {G : SimpleGraph V}
    {x u : V} {k : ℕ} (hu : u ∈ G.metricBallFinset x k) :
    G.Reachable x u ∧ G.dist x u ≤ k := by
  have hed : G.edist x u ≤ (k : ℕ∞) := (G.mem_metricBallFinset_iff).mp hu
  have hne : G.edist x u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hed
  have hr : G.Reachable x u := G.edist_ne_top_iff_reachable.mp hne
  have hle : G.dist x u ≤ k := by
    rw [edist_eq_natCast_dist hr] at hed
    exact_mod_cast hed
  exact ⟨hr, hle⟩

private lemma enMaxMsg_le_add_one_of_adj [Fintype V] {G : SimpleGraph V} {r : V → ℝ}
    {k : ℕ} (hr_nn : ∀ v : V, 0 ≤ r v) (hr_lt : ∀ v : V, r v < (k : ℝ))
    {a b : V} (hab : G.Adj a b) :
    enMaxMsg G r k a ≤ enMaxMsg G r k b + 1 := by
  obtain ⟨u, hu_mem, hu_eq⟩ := exists_mem_enMessage_eq_enMaxMsg G r k a
  obtain ⟨hr_au, _⟩ := edist_lt_top_of_mem_metricBallFinset hu_mem
  have hM_nn : 0 ≤ enMaxMsg G r k a := (hr_nn a).trans (self_le_enMaxMsg G r k a)
  have hdist_lt_k : G.dist u a < k := by
    have h1 : (G.dist u a : ℝ) ≤ r u := by
      unfold enMessage at hu_eq
      linarith
    have h2 : (G.dist u a : ℝ) < (k : ℝ) := lt_of_le_of_lt h1 (hr_lt u)
    exact_mod_cast h2
  have hbu_mem : u ∈ G.metricBallFinset b k := by
    rw [G.mem_metricBallFinset_iff]
    calc G.edist b u
        ≤ G.edist a u + 1 := SimpleGraph.Adj.edist_le_edist_add_one hab.symm u
      _ = (G.dist u a : ℕ∞) + 1 := by rw [G.edist_comm, edist_eq_natCast_dist hr_au.symm]
      _ = ((G.dist u a + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (k : ℕ∞) := by exact_mod_cast hdist_lt_k
  have hdist_bu : G.dist u b ≤ G.dist u a + 1 := by
    have h1 : G.edist u b ≤ G.edist u a + 1 := by
      rw [G.edist_comm (u := u) (v := b), G.edist_comm (u := u) (v := a)]
      exact SimpleGraph.Adj.edist_le_edist_add_one hab.symm u
    have hr_ub : G.Reachable u b := hr_au.symm.trans hab.reachable
    rw [edist_eq_natCast_dist hr_ub, edist_eq_natCast_dist hr_au.symm] at h1
    exact_mod_cast h1
  have hmsg_le : enMessage G r u a ≤ enMessage G r u b + 1 := by
    unfold enMessage
    have hcast : (G.dist u b : ℝ) ≤ (G.dist u a : ℝ) + 1 := by exact_mod_cast hdist_bu
    linarith
  linarith [enMessage_le_enMaxMsg G r k hbu_mem]

private lemma enSpanner_dist_le_of_msg_ge [Fintype V] {G : SimpleGraph V} {r : V → ℝ}
    {k : ℕ} {firstStep : V → V → V}
    (hr_nn : ∀ v : V, 0 ≤ r v) (hr_lt : ∀ v : V, r v < (k : ℝ))
    (hstep : IsShortestPathFirstStep G firstStep) :
    ∀ d : ℕ, d ≤ k → ∀ w u : V,
      G.Reachable w u → G.dist w u = d →
      enMaxMsg G r k w - 1 ≤ enMessage G r u w →
      (enSpanner G r k firstStep).Reachable w u ∧
        (enSpanner G r k firstStep).dist w u ≤ d := by
  intro d
  induction d with
  | zero =>
    intro _ w u hr hdist _
    have heq : w = u :=
      (G.dist_eq_zero_iff_eq_or_not_reachable.mp hdist).resolve_right (not_not.mpr hr)
    subst heq
    exact ⟨.rfl, by simp⟩
  | succ d ih =>
    intro hdk w u hr hdist hmsg
    have hne : w ≠ u := by
      intro heq
      subst heq
      simp at hdist
    obtain ⟨hadj, hdist_next⟩ := hstep w u hr hne
    set w' := firstStep w u
    have hdist_w' : G.dist w' u = d := by omega
    have hr_w' : G.Reachable w' u := hadj.symm.reachable.trans hr
    have hu_mem : u ∈ G.metricBallFinset w k := by
      rw [G.mem_metricBallFinset_iff, edist_eq_natCast_dist hr, hdist]
      exact_mod_cast hdk
    have hadjH : (enSpanner G r k firstStep).Adj w w' :=
      ⟨hadj, Or.inl ⟨u, hu_mem, Ne.symm hne, hmsg, rfl⟩⟩
    have hmsg_w' : enMaxMsg G r k w' - 1 ≤ enMessage G r u w' := by
      have hlip := enMaxMsg_le_add_one_of_adj hr_nn hr_lt hadj.symm
      have hmeq : enMessage G r u w' = enMessage G r u w + 1 := by
        rw [enMessage_eq_reversed, enMessage_eq_reversed, hdist_w', hdist]
        push_cast
        ring
      linarith
    obtain ⟨hrH', hdH'⟩ := ih (by omega) w' u hr_w' hdist_w' hmsg_w'
    refine ⟨hadjH.reachable.trans hrH', ?_⟩
    have htri : (enSpanner G r k firstStep).edist w u ≤
        (enSpanner G r k firstStep).edist w' u + 1 :=
      SimpleGraph.Adj.edist_le_edist_add_one hadjH u
    rw [edist_eq_natCast_dist (hadjH.reachable.trans hrH'), edist_eq_natCast_dist hrH'] at htri
    have hnat : (enSpanner G r k firstStep).dist w u ≤
        (enSpanner G r k firstStep).dist w' u + 1 := by exact_mod_cast htri
    omega

/-- **Deterministic `(2k - 1)`-spanner correctness of `EN` (`main.tex:154, 205, 207-212`)**:
for any finite simple graph `G`, `k ≥ 1`, any radius assignment `r` satisfying `0 ≤ r u < k`
for all `u ∈ V`, and any shortest-path first-step selector `firstStep`, `enSpanner G r k firstStep`
is an unweighted multiplicative `(2k - 1)`-spanner of `G`. -/
theorem isUnweightedMultSpanner_enSpanner [Fintype V] (G : SimpleGraph V) {r : V → ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hr_nn : ∀ v : V, 0 ≤ r v) (hr_lt : ∀ v : V, r v < (k : ℝ))
    {firstStep : V → V → V} (hstep : IsShortestPathFirstStep G firstStep) :
    IsUnweightedMultSpanner G (2 * (k : ℝ) - 1) (enSpanner G r k firstStep) := by
  set H := enSpanner G r k firstStep
  rw [← isWeightedMultSpanner_const_one_iff]
  refine isWeightedMultSpanner_of_forall_adj (fun _ _ _ ↦ zero_le_one)
    (enSpanner_le G r k firstStep) fun x y hxy ↦ ?_
  have hpair : ∀ a b : V, G.Adj a b → enMaxMsg G r k b ≤ enMaxMsg G r k a →
      H.Reachable a b ∧ H.dist a b ≤ 2 * k - 1 := by
    intro a b hab hMle
    obtain ⟨u, hu_mem, hu_eq⟩ := exists_mem_enMessage_eq_enMaxMsg G r k a
    obtain ⟨hr_au, _⟩ := edist_lt_top_of_mem_metricBallFinset hu_mem
    have hM_nn : 0 ≤ enMaxMsg G r k a := (hr_nn a).trans (self_le_enMaxMsg G r k a)
    have hdist_au_lt : G.dist a u < k := by
      have h1 : (G.dist a u : ℝ) ≤ r u := by
        rw [enMessage_eq_reversed] at hu_eq
        linarith
      have h2 : (G.dist a u : ℝ) < (k : ℝ) := lt_of_le_of_lt h1 (hr_lt u)
      exact_mod_cast h2
    have hr_bu : G.Reachable b u := hab.symm.reachable.trans hr_au
    have hdist_bu_le : G.dist b u ≤ G.dist a u + 1 := by
      have h1 := SimpleGraph.Adj.edist_le_edist_add_one hab.symm u
      rw [edist_eq_natCast_dist hr_bu, edist_eq_natCast_dist hr_au] at h1
      exact_mod_cast h1
    obtain ⟨hrH_au, hdH_au⟩ := enSpanner_dist_le_of_msg_ge hr_nn hr_lt hstep
      (G.dist a u) (by omega) a u hr_au rfl (by linarith)
    have hmsg_b : enMaxMsg G r k b - 1 ≤ enMessage G r u b := by
      rw [enMessage_eq_reversed]
      rw [enMessage_eq_reversed] at hu_eq
      have hcast : (G.dist b u : ℝ) ≤ (G.dist a u : ℝ) + 1 := by exact_mod_cast hdist_bu_le
      linarith
    obtain ⟨hrH_bu, hdH_bu⟩ := enSpanner_dist_le_of_msg_ge hr_nn hr_lt hstep
      (G.dist b u) (by omega) b u hr_bu rfl hmsg_b
    refine ⟨hrH_au.trans hrH_bu.symm, ?_⟩
    have htri : H.edist a b ≤ H.edist a u + H.edist u b := H.edist_triangle
    rw [edist_eq_natCast_dist (hrH_au.trans hrH_bu.symm), edist_eq_natCast_dist hrH_au,
      edist_eq_natCast_dist hrH_bu.symm] at htri
    have hnat : H.dist a b ≤ H.dist a u + H.dist u b := by exact_mod_cast htri
    rw [H.dist_comm (u := u) (v := b)] at hnat
    change H.dist a u ≤ G.dist a u at hdH_au
    change H.dist b u ≤ G.dist b u at hdH_bu
    omega
  obtain ⟨hrH, hdH⟩ : H.Reachable x y ∧ H.dist x y ≤ 2 * k - 1 := by
    rcases le_total (enMaxMsg G r k y) (enMaxMsg G r k x) with hle | hle
    · exact hpair x y hxy hle
    · obtain ⟨hr, hd⟩ := hpair y x hxy.symm hle
      exact ⟨hr.symm, by rwa [H.dist_comm]⟩
  refine ⟨hrH, ?_⟩
  rw [vertexDist_const_one_eq_dist hrH, mul_one]
  have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [← hcast]
  exact_mod_cast hdH

/-- **Corrected `EN` feasibility check never rejects a valid run (`main.tex:205`)**:
every output of `enSpanner` under `0 ≤ r u < k` satisfies `|E'| ≥ n - c`. -/
theorem card_sub_components_le_spannerSize_enSpanner [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] {r : V → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hr_nn : ∀ v : V, 0 ≤ r v) (hr_lt : ∀ v : V, r v < (k : ℝ))
    {firstStep : V → V → V} (hstep : IsShortestPathFirstStep G firstStep) :
    Fintype.card V - Fintype.card G.ConnectedComponent ≤
      spannerSize (enSpanner G r k firstStep) :=
  card_sub_components_le_spannerSize_of_isUnweightedMultSpanner
    (isUnweightedMultSpanner_enSpanner G hk hr_nn hr_lt hstep)

end ENCorrectness

/-! ### Exponential parameter `β = ln(3n/ε) / k` (`main.tex:214, 430, 463`) -/

section ExponentialParameter

/-- Exponential distribution rate parameter `β = ln(3n/ε) / k` (`Algorithm 1`, `main.tex:430`). -/
noncomputable def enRate (n k : ℕ) (ε : ℝ) : ℝ :=
  Real.log (3 * (n : ℝ) / ε) / (k : ℝ)

/-- Per-vertex tail probability `P(r_u ≥ k) = exp(-β · k)` for `r_u ~ Exp(β)`
(`main.tex:430, 433, 463`). -/
noncomputable def enSingleVertexFailProb (n k : ℕ) (ε : ℝ) : ℝ :=
  Real.exp (-(enRate n k ε) * (k : ℝ))

/-- Exact closed-form per-vertex failure probability `exp(-β k) = ε / (3n)` and union bound
`n · exp(-β k) = ε / 3` (`main.tex:430, 463`). -/
theorem enSingleVertexFailProb_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    enSingleVertexFailProb n k ε = ε / (3 * (n : ℝ)) ∧
      (n : ℝ) * enSingleVertexFailProb n k ε = ε / 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg_pos : 0 < 3 * (n : ℝ) / ε := by positivity
  have h1 : enSingleVertexFailProb n k ε = ε / (3 * (n : ℝ)) := by
    unfold enSingleVertexFailProb enRate
    rw [neg_mul, div_mul_cancel₀ _ hk_ne, Real.exp_neg, Real.exp_log harg_pos, inv_div]
  refine ⟨h1, ?_⟩
  rw [h1]
  field_simp [hn_pos.ne']

/-- Increasing `ε > 0` (including values `ε ≥ 1`, `main.tex:214`) strictly increases the
per-vertex failure probability `exp(-β k)`. -/
theorem enSingleVertexFailProb_strictMono {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hlt : ε₁ < ε₂) :
    enSingleVertexFailProb n k ε₁ < enSingleVertexFailProb n k ε₂ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [(enSingleVertexFailProb_eq hn hk hε₁).1,
    (enSingleVertexFailProb_eq hn hk (hε₁.trans hlt)).1]
  exact div_lt_div_of_pos_right hlt (by positivity)

end ExponentialParameter

/-! ### Formalization-note witness for Appendix A Algorithm 1 (`main.tex:445`) -/

section AppendixAPseudocodeNote

/-- **Appendix A Algorithm 1 line 445 variable-reuse witness (`main.tex:444-456`)**:
on the 3-vertex path `0 - 1 - 2` (`Fin 3`, `k = 2`) with `r = (1/2, 1/2, 3/2)` (satisfying
`0 ≤ r u < 2`), replacing `firstStep 1 2 = 2` by `buggyFirstStep 1 2 = 0` (modeling the
in-place mutation `if e = null then e := {y, u}` inside the neighbor loop of Algorithm 1 line
445 when `x = 1` visits neighbor `0` before neighbor `2`) turns the valid `3`-spanner
`enSpanner G r 2 goodStep` into a disconnected non-spanner `enSpanner G r 2 buggyStep`. -/
theorem exists_en_mutatedEdge_bug_counterexample :
    ∃ (G : SimpleGraph (Fin 3)) (r : Fin 3 → ℝ) (goodStep buggyStep : Fin 3 → Fin 3 → Fin 3),
      G.Connected ∧
      (∀ u : Fin 3, 0 ≤ r u ∧ r u < 2) ∧
      IsShortestPathFirstStep G goodStep ∧
      (∀ x u : Fin 3, (x, u) ≠ (1, 2) → buggyStep x u = goodStep x u) ∧
      buggyStep 1 2 = 0 ∧
      IsUnweightedMultSpanner G 3 (enSpanner G r 2 goodStep) ∧
      ¬ IsUnweightedMultSpanner G 3 (enSpanner G r 2 buggyStep) := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
  let r : Fin 3 → ℝ := fun v ↦ if v = 2 then (3 / 2 : ℝ) else (1 / 2 : ℝ)
  let goodStep : Fin 3 → Fin 3 → Fin 3 := fun x u ↦
    if x = 0 then 1 else if x = 2 then 1 else u
  let buggyStep : Fin 3 → Fin 3 → Fin 3 := fun x u ↦
    if x = 1 ∧ u = 2 then 0 else goodStep x u
  have h01 : G.Adj 0 1 := by simp [G]
  have h12 : G.Adj 1 2 := by simp [G]
  have hn02 : ¬ G.Adj 0 2 := by simp [G]
  have hconn : G.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b
    · exact .rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact .rfl
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact .rfl
  have hd01 : G.dist 0 1 = 1 := G.dist_eq_one_iff_adj.mpr h01
  have hd12 : G.dist 1 2 = 1 := G.dist_eq_one_iff_adj.mpr h12
  have hd02 : G.dist 0 2 = 2 := by
    refine le_antisymm (G.dist_le (.cons h01 (.cons h12 .nil))) ?_
    have hne0 : G.dist 0 2 ≠ 0 := fun h0 ↦ by
      have := (G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right (not_not.mpr (hconn 0 2))
      exact absurd this (by decide)
    have hne1 : G.dist 0 2 ≠ 1 := fun h1 ↦ hn02 (G.dist_eq_one_iff_adj.mp h1)
    omega
  have hd10 : G.dist 1 0 = 1 := by rw [G.dist_comm, hd01]
  have hd21 : G.dist 2 1 = 1 := by rw [G.dist_comm, hd12]
  have hd20 : G.dist 2 0 = 2 := by rw [G.dist_comm, hd02]
  have hgood : IsShortestPathFirstStep G goodStep := by
    intro x u _ hne
    fin_cases x <;> fin_cases u
    · exact absurd rfl hne
    · exact ⟨h01, by simp [goodStep, hd01]⟩
    · exact ⟨h01, by simp [goodStep, hd12, hd02]⟩
    · exact ⟨h01.symm, by simp [goodStep, hd10]⟩
    · exact absurd rfl hne
    · exact ⟨h12, by simp [goodStep, hd12]⟩
    · exact ⟨h12.symm, by simp [goodStep, hd10, hd20]⟩
    · exact ⟨h12.symm, by simp [goodStep, hd21]⟩
    · exact absurd rfl hne
  have hr_nn : ∀ u : Fin 3, 0 ≤ r u := fun u ↦ by fin_cases u <;> simp only [r] <;> norm_num
  have hr_lt : ∀ u : Fin 3, r u < (2 : ℕ) := fun u ↦ by fin_cases u <;> simp only [r] <;> norm_num
  have hspan_good : IsUnweightedMultSpanner G 3 (enSpanner G r 2 goodStep) := by
    have h3 : (2 : ℝ) * ((2 : ℕ) : ℝ) - 1 = 3 := by norm_num
    rw [← h3]
    exact isUnweightedMultSpanner_enSpanner G (k := 2) (by omega) hr_nn hr_lt hgood
  refine ⟨G, r, goodStep, buggyStep, hconn, fun u ↦ ⟨hr_nn u, by simpa using hr_lt u⟩,
    hgood, fun x u hne ↦ by simp [buggyStep, show ¬ (x = 1 ∧ u = 2) from fun ⟨hx, hu⟩ ↦
      hne (Prod.ext hx hu)], by simp [buggyStep], hspan_good, ?_⟩
  intro hspan_bug
  have hno2 : ∀ a : Fin 3, ¬ (enSpanner G r 2 buggyStep).Adj a 2 := by
    intro a hbug
    obtain ⟨hGa2, hleft | hright⟩ := hbug
    · have ha1 : a = 1 := by
        fin_cases a
        · exact absurd hGa2 hn02
        · rfl
        · exact absurd hGa2 (G.loopless.irrefl 2)
      subst ha1
      obtain ⟨u, _, hu_ne, _, hstep_eq⟩ := hleft
      fin_cases u
      · simp [buggyStep, goodStep] at hstep_eq
      · exact hu_ne rfl
      · simp [buggyStep] at hstep_eq
    · obtain ⟨u, _, hu_ne, hmsg, _⟩ := hright
      have hM2 : (3 / 2 : ℝ) ≤ enMaxMsg G r 2 2 := by
        simpa [r] using self_le_enMaxMsg G r 2 2
      fin_cases u
      · change enMaxMsg G r 2 2 - 1 ≤ enMessage G r 0 2 at hmsg
        have hm0 : enMessage G r 0 2 = -(3 / 2 : ℝ) := by
          unfold enMessage; rw [hd02]; simp [r]; norm_num
        linarith
      · change enMaxMsg G r 2 2 - 1 ≤ enMessage G r 1 2 at hmsg
        have hm1 : enMessage G r 1 2 = -(1 / 2 : ℝ) := by
          unfold enMessage; rw [hd12]; simp [r]; norm_num
        linarith
      · exact hu_ne rfl
  have hreach : (enSpanner G r 2 buggyStep).Reachable 0 2 := (hspan_bug.2 0 2 (hconn 0 2)).1
  obtain ⟨p⟩ := hreach
  have hnot2 : ∀ {a b : Fin 3}, (enSpanner G r 2 buggyStep).Walk a b → a ≠ 2 → b ≠ 2 := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons x y _ hxy _ ih =>
      exact ih (fun hy2 ↦ hno2 x (hy2 ▸ hxy))
  exact hnot2 p (by decide) rfl

end AppendixAPseudocodeNote

end Papers.arxiv_2107_02018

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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2104_13098.SymmDiffDecomp

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2104_13098.ComponentBounds

/-!
# Weight-Augmenting Paths, Proposition `thm:kappx`, and Hopcroft–Karp Bounds

Sharp repair of Proposition `thm:kappx` / `th:kappx` (`main.tex:564-569`, `1020-1025`), exact
path-only corollaries for `k ≤ 2` and acyclic graphs, and the Hopcroft–Karp unweighted
approximation bounds (`main.tex:430`, `671`). The explicit counterexample refuting the literal
path-only statement for every `k ≥ 3` is proved in `KAppxCounterexample.lean`.

## Main results

* `Papers.«arxiv-2104.13098».prop_kappx_repaired`: sharp repair of Proposition `thm:kappx`
  (`main.tex:564-569`, `1020-1025`) under no weight-augmenting `j`-path and no weight-augmenting
  `j`-cycle for `1 ≤ j < k`.
* `Papers.«arxiv-2104.13098».IsWeightAugmentingKCycle.two_le`: every weight-augmenting `j`-cycle
  satisfies `2 ≤ j`.
* `Papers.«arxiv-2104.13098».prop_kappx_of_le_two`: literal path-only Proposition `thm:kappx`
  holds unconditionally for `k ≤ 2`.
* `Papers.«arxiv-2104.13098».prop_kappx_acyclic`: literal path-only Proposition `thm:kappx`
  holds on every acyclic graph.
* `Papers.«arxiv-2104.13098».hopcroft_karp_approx`, `hopcroft_karp_approx_eps`,
  `hopcroft_karp_approx_inv_nat`: unweighted Hopcroft–Karp bounds (`main.tex:430`, `671`).
* `Papers.«arxiv-2104.13098».prop_kappx_repaired_nonvacuity`: standing-hypothesis witness.
-/

public section

open scoped symmDiff
open SimpleGraph

namespace Papers.arxiv_2104_13098

variable {V : Type*}

/-! ### Sharp Repaired Proposition `thm:kappx` and Exact Corollaries -/

/-- **Repaired Proposition `thm:kappx` (`main.tex:564-569`, `1020-1025`; Drake–Hougardy 2003 /
Pothen et al. 2019)**: for any `k ≥ 1`, nonnegative edge weights `w`, matching `M`, and any
matching `M'` (in particular a maximum weight matching `M*`), if `M` admits neither a
weight-augmenting `j`-path nor a weight-augmenting `j`-cycle for any `1 ≤ j < k`, then
`w(M) ≥ ((k - 1) / k) * w(M')`. -/
theorem prop_kappx_repaired [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {M M' : G.Subgraph}
    (hM : M.IsMatching) (hM' : M'.IsMatching) {k : ℕ} (hk : 1 ≤ k)
    (hnoP : ∀ j, 1 ≤ j → j < k → ¬HasWeightAugmentingKPath w M j)
    (hnoC : ∀ j, 1 ≤ j → j < k → ¬HasWeightAugmentingKCycle w M j) :
    ((k - 1 : ℝ) / k) * matchingWeight w M' ≤ matchingWeight w M := by
  classical
  have := Fintype.ofFinite V
  by_cases hk1 : k = 1
  · subst hk1
    simp only [Nat.cast_one, sub_self, zero_div, zero_mul]
    exact matchingWeight_nonneg hw M
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
  have hcast_k : (k - 1 : ℝ) = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast_k, mul_comm (matchingWeight w M) (k : ℝ)]
  let H := M.spanningCoe ∆ M'.spanningCoe
  have hsplit_M : matchingWeight w M =
      edgeSetWeight w (M.edgeSet ∩ M'.edgeSet) + edgeSetWeight w (M.edgeSet \ M'.edgeSet) := by
    rw [matchingWeight_eq_edgeSetWeight, add_comm]
    exact (edgeSetWeight_sdiff_add_inter w (Set.toFinite M.edgeSet)).symm
  have hsplit_M' : matchingWeight w M' =
      edgeSetWeight w (M.edgeSet ∩ M'.edgeSet) + edgeSetWeight w (M'.edgeSet \ M.edgeSet) := by
    rw [matchingWeight_eq_edgeSetWeight, add_comm, Set.inter_comm]
    exact (edgeSetWeight_sdiff_add_inter w (Set.toFinite M'.edgeSet)).symm
  have hcomp_disj : ∀ (S : Set (Sym2 V)), S ⊆ H.edgeSet →
      edgeSetWeight w S =
        ∑ c : H.ConnectedComponent, edgeSetWeight w (S ∩ c.toSimpleGraph.spanningCoe.edgeSet) := by
    intro S hSH
    let Sfin := (Set.toFinite S).toFinset
    rw [edgeSetWeight_eq_sum_toFinset w (Set.toFinite S)]
    have hterm : ∀ c : H.ConnectedComponent,
        edgeSetWeight w (S ∩ c.toSimpleGraph.spanningCoe.edgeSet) =
          ∑ e ∈ Sfin.filter (fun e ↦ e ∈ c.toSimpleGraph.spanningCoe.edgeSet), w e := by
      intro c
      rw [edgeSetWeight_eq_sum_toFinset w (Set.toFinite _)]
      congr 1; ext e; simp [Sfin]
    simp_rw [hterm]
    have huniq : ∀ e ∈ Sfin, ∃! c : H.ConnectedComponent,
        e ∈ c.toSimpleGraph.spanningCoe.edgeSet := by
      intro e he
      have heH : e ∈ H.edgeSet := hSH ((Set.toFinite S).mem_toFinset.mp he)
      induction e using Sym2.ind with
      | _ a b =>
        refine ⟨H.connectedComponentMk a, ?_, ?_⟩
        · exact (H.connectedComponentMk a).adj_spanningCoe_toSimpleGraph.mpr
            ⟨by rw [ConnectedComponent.mem_supp_iff], heH⟩
        · intro c hc
          have hac : a ∈ c.supp := (c.adj_spanningCoe_toSimpleGraph.mp hc).1
          rw [ConnectedComponent.mem_supp_iff] at hac
          exact hac.symm
    have hsum_part : ∀ e ∈ Sfin,
        w e = ∑ c : H.ConnectedComponent,
          if e ∈ c.toSimpleGraph.spanningCoe.edgeSet then w e else 0 := by
      intro e he
      obtain ⟨c₀, hc₀, hc₀_uniq⟩ := huniq e he
      rw [Finset.sum_eq_single c₀]
      · simp [hc₀]
      · intro c _ hne
        have : e ∉ c.toSimpleGraph.spanningCoe.edgeSet := fun hc ↦ hne (hc₀_uniq c hc)
        simp [this]
      · intro hc; exact (hc (Finset.mem_univ c₀)).elim
    calc ∑ e ∈ Sfin, w e
        = ∑ e ∈ Sfin, ∑ c : H.ConnectedComponent,
            if e ∈ c.toSimpleGraph.spanningCoe.edgeSet then w e else 0 :=
          Finset.sum_congr rfl hsum_part
      _ = ∑ c : H.ConnectedComponent, ∑ e ∈ Sfin,
            if e ∈ c.toSimpleGraph.spanningCoe.edgeSet then w e else 0 := Finset.sum_comm
      _ = ∑ c : H.ConnectedComponent,
            ∑ e ∈ Sfin.filter (fun e ↦ e ∈ c.toSimpleGraph.spanningCoe.edgeSet), w e :=
          Finset.sum_congr rfl fun c _ ↦ by rw [Finset.sum_filter]
  have hM_sub : M.edgeSet \ M'.edgeSet ⊆ H.edgeSet := fun _ he ↦ by
    rw [SimpleGraph.edgeSet_symmDiff]; exact Or.inl he
  have hM'_sub : M'.edgeSet \ M.edgeSet ⊆ H.edgeSet := fun _ he ↦ by
    rw [SimpleGraph.edgeSet_symmDiff]; exact Or.inr he
  have hcomp_bound : ∀ c : H.ConnectedComponent,
      ((k - 1 : ℕ) : ℝ) *
          edgeSetWeight w ((M'.edgeSet \ M.edgeSet) ∩ c.toSimpleGraph.spanningCoe.edgeSet) ≤
        (k : ℝ) *
          edgeSetWeight w ((M.edgeSet \ M'.edgeSet) ∩ c.toSimpleGraph.spanningCoe.edgeSet) := by
    intro c
    set K := c.toSimpleGraph.spanningCoe
    have hKeM : (M.edgeSet \ M'.edgeSet) ∩ K.edgeSet = M.edgeSet ∩ K.edgeSet := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, _⟩, hK⟩; exact ⟨h1, hK⟩
      · rintro ⟨h1, hK⟩
        have hH : e ∈ H.edgeSet := by
          induction e using Sym2.ind with | _ a b => exact (c.adj_spanningCoe_toSimpleGraph.mp hK).2
        rw [SimpleGraph.edgeSet_symmDiff] at hH
        rcases hH with ⟨_, hnM'⟩ | ⟨_, hnM⟩
        · exact ⟨⟨h1, hnM'⟩, hK⟩
        · exact (hnM h1).elim
    have hKeM' : (M'.edgeSet \ M.edgeSet) ∩ K.edgeSet = M'.edgeSet ∩ K.edgeSet := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, _⟩, hK⟩; exact ⟨h1, hK⟩
      · rintro ⟨h1, hK⟩
        have hH : e ∈ H.edgeSet := by
          induction e using Sym2.ind with | _ a b => exact (c.adj_spanningCoe_toSimpleGraph.mp hK).2
        rw [SimpleGraph.edgeSet_symmDiff] at hH
        rcases hH with ⟨_, hnM'⟩ | ⟨_, hnM⟩
        · exact (hnM' h1).elim
        · exact ⟨⟨h1, hnM⟩, hK⟩
    rw [hKeM, hKeM']
    rcases symmDiff_component_classify hM hM' c with
      hempty | ⟨u, v, p, hp, hpnil, hu1, hv1, hKeq⟩ | ⟨u, cyc, hcyc, hKeq⟩
    · simp [K, hempty]
    · have hedge_eq : K.edgeSet = p.toSubgraph.edgeSet := by
        change c.toSimpleGraph.spanningCoe.edgeSet = p.toSubgraph.edgeSet
        rw [← hKeq]; simp [Subgraph.edgeSet_spanningCoe]
      rw [hedge_eq]
      exact path_component_weight_bound hw hM hM' hk2 hnoP p hp hpnil hu1 hv1
    · have hedge_eq : K.edgeSet = cyc.toSubgraph.edgeSet := by
        change c.toSimpleGraph.spanningCoe.edgeSet = cyc.toSubgraph.edgeSet
        rw [← hKeq]; simp [Subgraph.edgeSet_spanningCoe]
      rw [hedge_eq]
      exact cycle_component_weight_bound hw hM hM' hk2 hnoP hnoC cyc hcyc
  have hsum_comp :
      ((k - 1 : ℕ) : ℝ) * edgeSetWeight w (M'.edgeSet \ M.edgeSet) ≤
        (k : ℝ) * edgeSetWeight w (M.edgeSet \ M'.edgeSet) := by
    rw [hcomp_disj _ hM'_sub, hcomp_disj _ hM_sub, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ ↦ hcomp_bound c
  have hinter_nn : 0 ≤ edgeSetWeight w (M.edgeSet ∩ M'.edgeSet) :=
    edgeSetWeight_nonneg (Set.toFinite _) fun e he ↦ hw e (M.edgeSet_subset he.1)
  have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  rw [hsplit_M, hsplit_M']
  nlinarith

/-! ### Alternating-Walk Edge Parity, Endpoints, and Unit-Weight Characterization -/

/-- Consecutive edges along an `M`-alternating simple walk with distinct edges alternate strictly
in and out of `M`. -/
private lemma alternating_walk_step_iff {G : SimpleGraph V} {M : G.Subgraph} {u v : V}
    (p : G.Walk u v) (hnd : p.edges.Nodup)
    (halt : p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe) :
    ∀ i (hi : i + 1 < p.length),
      p.edges[i]'(p.length_edges ▸ Nat.lt_of_succ_lt hi) ∈ M.edgeSet ↔
        p.edges[i + 1]'(p.length_edges ▸ hi) ∉ M.edgeSet := by
  intro i hi
  have h1 := Walk.getElem_edges (p := p) (i := i) (p.length_edges ▸ Nat.lt_of_succ_lt hi)
  have h2 := Walk.getElem_edges (p := p) (i := i + 1) (p.length_edges ▸ hi)
  have hne_e : p.edges[i]'(p.length_edges ▸ Nat.lt_of_succ_lt hi) ≠
      p.edges[i + 1]'(p.length_edges ▸ hi) := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  have hne : p.getVert i ≠ p.getVert (i + 2) := fun h ↦
    hne_e (by rw [h1, h2, ← h, Sym2.eq_swap])
  have ha := halt hne
    (p.adj_toSubgraph_iff_mem_edges.mpr (h1 ▸ List.getElem_mem _)).symm
    (p.adj_toSubgraph_iff_mem_edges.mpr (h2 ▸ List.getElem_mem _))
  simp only [Subgraph.spanningCoe_adj] at ha
  rw [h1, h2]; simp only [Subgraph.mem_edgeSet]; rw [Subgraph.adj_comm]; exact ha

/-- Parity characterization of `M`-membership along an `M`-alternating walk with distinct edges. -/
private lemma alternating_walk_parity_iff {G : SimpleGraph V} {M : G.Subgraph} {u v : V}
    (p : G.Walk u v) (hnd : p.edges.Nodup)
    (halt : p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe) :
    ∀ i (hi : i < p.length),
      p.edges[i]'(p.length_edges ▸ hi) ∈ M.edgeSet ↔
        if i % 2 = 0 then p.edges[0]'(p.length_edges ▸ Nat.pos_of_ne_zero (by omega)) ∈ M.edgeSet
        else p.edges[0]'(p.length_edges ▸ Nat.pos_of_ne_zero (by omega)) ∉ M.edgeSet := by
  have hstep := alternating_walk_step_iff p hnd halt
  intro i hi
  induction i with
  | zero => simp
  | succ t ih =>
    have hprev := ih (Nat.lt_of_succ_lt hi)
    have hst := hstep t hi
    by_cases hp : t % 2 = 0
    · have hp' : (t + 1) % 2 ≠ 0 := by omega
      simp only [hp, ↓reduceIte] at hprev; simp only [hp', ↓reduceIte]; tauto
    · have hp' : (t + 1) % 2 = 0 := by omega
      simp only [hp, ↓reduceIte] at hprev; simp only [hp', ↓reduceIte]; tauto

/-- On a weight-augmenting path `p` with respect to a matching `M`, if the start vertex `u` is
matched in `M` then the first edge of `p` must lie in `M` (and similarly for `v` and the last edge).
-/
theorem isWeightAugmentingPath_endpoints_in_M {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {M : G.Subgraph} (hM : M.IsMatching) {u v : V} {p : G.Walk u v}
    (hp : IsWeightAugmentingPath w M p) :
    have hpos : 0 < p.length := by
      by_contra h0; exact hp.not_nil (Walk.length_eq_zero_iff.mp (by omega))
    (u ∈ M.verts → p.edges[0]'(by rw [p.length_edges]; exact hpos) ∈ M.edgeSet) ∧
    (v ∈ M.verts → p.edges[p.length - 1]'(by rw [p.length_edges]; omega) ∈ M.edgeSet) := by
  have hpos : 0 < p.length := by
    by_contra h0; exact hp.not_nil (Walk.length_eq_zero_iff.mp (by omega))
  refine ⟨fun huM ↦ ?_, fun hvM ↦ ?_⟩
  · by_contra hnM0
    have he0 := Walk.getElem_edges (p := p) (i := 0) (by rw [p.length_edges]; exact hpos)
    rw [p.getVert_zero, zero_add] at he0
    obtain ⟨z, hz, _⟩ := hM huM
    have hp1 : p.toSubgraph.Adj u (p.getVert 1) :=
      p.adj_toSubgraph_iff_mem_edges.mpr (he0 ▸ List.getElem_mem _)
    have hnpz : ¬p.toSubgraph.Adj u z := fun hpz ↦ by
      have h1 : z ∈ p.toSubgraph.neighborSet u := hpz
      rw [hp.isPath.neighborSet_toSubgraph_startpoint hp.not_nil, Set.mem_singleton_iff] at h1
      have hsnd : p.snd = p.getVert 1 := rfl
      rw [hsnd] at h1
      exact hnM0 (he0.symm ▸ (h1 ▸ hz))
    have hm := isMatching_symmDiffSubgraph_iff.mp hp.symmDiff_isMatching
    have h1 : (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj u z := by
      rw [SimpleGraph.symmDiff_adj]; exact Or.inl ⟨hz, hnpz⟩
    have h2 : (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj u (p.getVert 1) := by
      rw [SimpleGraph.symmDiff_adj]; exact Or.inr ⟨hp1, fun h ↦ hnM0 (he0.symm ▸ h)⟩
    exact hnM0 (he0.symm ▸ (hm u z (p.getVert 1) h1 h2 ▸ hz))
  · by_contra hnML
    have heL := Walk.getElem_edges (p := p) (i := p.length - 1) (by rw [p.length_edges]; omega)
    have hidx : p.length - 1 + 1 = p.length := by omega
    rw [hidx, p.getVert_length] at heL
    obtain ⟨z, hz, _⟩ := hM hvM
    have hpL : p.toSubgraph.Adj v (p.getVert (p.length - 1)) :=
      (p.adj_toSubgraph_iff_mem_edges.mpr (heL ▸ List.getElem_mem _)).symm
    have hnpz : ¬p.toSubgraph.Adj v z := fun hpz ↦ by
      have h1 : z ∈ p.toSubgraph.neighborSet v := hpz
      rw [hp.isPath.neighborSet_toSubgraph_endpoint hp.not_nil, Set.mem_singleton_iff] at h1
      have hpen : p.penultimate = p.getVert (p.length - 1) := rfl
      rw [hpen] at h1
      exact hnML (heL.symm ▸ (h1 ▸ hz).symm)
    have hm := isMatching_symmDiffSubgraph_iff.mp hp.symmDiff_isMatching
    have h1 : (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj v z := by
      rw [SimpleGraph.symmDiff_adj]; exact Or.inl ⟨hz, hnpz⟩
    have h2 : (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj v (p.getVert (p.length - 1)) := by
      rw [SimpleGraph.symmDiff_adj]; exact Or.inr ⟨hpL, fun h ↦ hnML (heL.symm ▸ h.symm)⟩
    exact hnML (heL.symm ▸ (hm v z (p.getVert (p.length - 1)) h1 h2 ▸ hz).symm)

/-- On any `M`-alternating simple cycle `c`, the length is even (`≥ 4`) and `M ∩ c` and `c \ M`
have equal cardinality `c.length / 2`. -/
private lemma alternating_cycle_even_and_card_eq {G : SimpleGraph V} {M : G.Subgraph}
    {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    (halt : c.toSubgraph.spanningCoe.IsAlternating M.spanningCoe) :
    Even c.length ∧ 4 ≤ c.length ∧
    (M.edgeSet ∩ c.toSubgraph.edgeSet).ncard = c.length / 2 ∧
    (c.toSubgraph.edgeSet \ M.edgeSet).ncard = c.length / 2 := by
  classical
  have h3 := hc.three_le_length
  have hpar := alternating_walk_parity_iff c hc.edges_nodup halt
  have he0 := Walk.getElem_edges (p := c) (i := 0) (by rw [c.length_edges]; omega)
  have heL := Walk.getElem_edges (p := c) (i := c.length - 1) (by rw [c.length_edges]; omega)
  have hidx : c.length - 1 + 1 = c.length := by omega
  rw [hidx, c.getVert_length] at heL
  rw [c.getVert_zero, zero_add] at he0
  have hne_last : c.getVert 1 ≠ c.getVert (c.length - 1) := by
    intro heq
    have h1 : c.support.tail[0]'(by rw [List.length_tail, Walk.length_support]; omega) =
        c.getVert 1 := by rw [List.getElem_tail, Walk.getVert_eq_support_getElem c (by omega)]
    have h2 : c.support.tail[c.length - 2]'(by rw [List.length_tail, Walk.length_support]; omega) =
        c.getVert (c.length - 1) := by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem c (by omega)]; congr 1; omega
    have := (List.Nodup.getElem_inj_iff hc.support_nodup).mp (h1.trans (heq.trans h2.symm))
    omega
  have h0L : c.edges[0]'(by rw [c.length_edges]; omega) ∈ M.edgeSet ↔
      c.edges[c.length - 1]'(by rw [c.length_edges]; omega) ∉ M.edgeSet := by
    have ha := halt hne_last
      (c.adj_toSubgraph_iff_mem_edges.mpr (he0 ▸ List.getElem_mem _))
      (c.adj_toSubgraph_iff_mem_edges.mpr (heL ▸ List.getElem_mem _)).symm
    simp only [Subgraph.spanningCoe_adj] at ha
    rw [he0, heL]
    simpa [Subgraph.mem_edgeSet, Subgraph.adj_comm] using ha
  have hodd_last : (c.length - 1) % 2 ≠ 0 := by
    intro hev
    have := hpar (c.length - 1) (by omega)
    simp only [hev, ↓reduceIte] at this
    tauto
  set r := c.length / 2
  have hlen : c.length = 2 * r := by omega
  let fE : ℕ → Sym2 V := fun s ↦
    if h : 2 * s < c.length then c.edges[2 * s]'(c.length_edges ▸ h) else s(u, u)
  let fO : ℕ → Sym2 V := fun s ↦
    if h : 2 * s + 1 < c.length then c.edges[2 * s + 1]'(c.length_edges ▸ h) else s(u, u)
  have hinjE : Set.InjOn fE ((Finset.range r) : Set ℕ) := fun a ha b hb heq ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    simp only [fE, show 2 * a < c.length by omega, show 2 * b < c.length by omega,
      ↓reduceDIte] at heq
    have := (List.Nodup.getElem_inj_iff hc.edges_nodup).mp heq; omega
  have hinjO : Set.InjOn fO ((Finset.range r) : Set ℕ) := fun a ha b hb heq ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    simp only [fO, show 2 * a + 1 < c.length by omega, show 2 * b + 1 < c.length by omega,
      ↓reduceDIte] at heq
    have := (List.Nodup.getElem_inj_iff hc.edges_nodup).mp heq; omega
  have hcardE : ((Finset.range r).image fE : Set (Sym2 V)).ncard = r := by
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinjE, Finset.card_range]
  have hcardO : ((Finset.range r).image fO : Set (Sym2 V)).ncard = r := by
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinjO, Finset.card_range]
  have hpair : (M.edgeSet ∩ c.toSubgraph.edgeSet).ncard = r ∧
      (c.toSubgraph.edgeSet \ M.edgeSet).ncard = r := by
    by_cases h0 : c.edges[0]'(c.length_edges ▸ (by omega)) ∈ M.edgeSet
    · have hM_eq : M.edgeSet ∩ c.toSubgraph.edgeSet =
      ((Finset.range r).image fE : Set (Sym2 V)) := by
        ext e; simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨heM, hec⟩
          have hm : e ∈ c.edges := by
            induction e using Sym2.ind with | _ a b => exact c.adj_toSubgraph_iff_mem_edges.mp hec
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
          have hi' : i < c.length := c.length_edges ▸ hi
          have hpi := hpar i hi'
          have hev : i % 2 = 0 := by
            by_contra ho; simp only [ho, ↓reduceIte, h0, not_true_eq_false,
              iff_false] at hpi; exact hpi heM
          refine ⟨i / 2, by omega, ?_⟩
          have h2 : 2 * (i / 2) = i := by omega
          simp only [fE, h2, hi', ↓reduceDIte]
        · rintro ⟨s, hs, rfl⟩
          have hlt : 2 * s < c.length := by omega
          simp only [fE, hlt, ↓reduceDIte]
          have hpi := hpar (2 * s) hlt
          have hev : (2 * s) % 2 = 0 := by omega
          simp only [hev, ↓reduceIte, h0, iff_true] at hpi
          refine ⟨hpi, ?_⟩
          have hm := List.getElem_mem (c.length_edges ▸ hlt)
          generalize c.edges[2 * s]'(c.length_edges ▸ hlt) = e' at hm
          induction e' using Sym2.ind with | _ a b => exact c.adj_toSubgraph_iff_mem_edges.mpr hm
      have hO_eq : c.toSubgraph.edgeSet \ M.edgeSet =
        ((Finset.range r).image fO : Set (Sym2 V)) := by
        ext e; simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hec, hnM⟩
          have hm : e ∈ c.edges := by
            induction e using Sym2.ind with | _ a b => exact c.adj_toSubgraph_iff_mem_edges.mp hec
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
          have hi' : i < c.length := c.length_edges ▸ hi
          have hpi := hpar i hi'
          have hodd : i % 2 ≠ 0 := fun hev ↦ by
            simp only [hev, ↓reduceIte, h0, iff_true] at hpi; exact hnM hpi
          refine ⟨i / 2, by omega, ?_⟩
          have h2 : 2 * (i / 2) + 1 = i := by omega
          simp only [fO, h2, hi', ↓reduceDIte]
        · rintro ⟨s, hs, rfl⟩
          have hlt : 2 * s + 1 < c.length := by omega
          simp only [fO, hlt, ↓reduceDIte]
          have hpi := hpar (2 * s + 1) hlt
          have hodd : (2 * s + 1) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte, h0, not_true_eq_false, iff_false] at hpi
          refine ⟨?_, hpi⟩
          have hm := List.getElem_mem (c.length_edges ▸ hlt)
          generalize c.edges[2 * s + 1]'(c.length_edges ▸ hlt) = e' at hm
          induction e' using Sym2.ind with | _ a b => exact c.adj_toSubgraph_iff_mem_edges.mpr hm
      exact ⟨hM_eq.symm ▸ hcardE, hO_eq.symm ▸ hcardO⟩
    · have hM_eq : M.edgeSet ∩ c.toSubgraph.edgeSet =
      ((Finset.range r).image fO : Set (Sym2 V)) := by
        ext e; simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨heM, hec⟩
          have hm : e ∈ c.edges := by
            induction e using Sym2.ind with | _ a b => exact c.adj_toSubgraph_iff_mem_edges.mp hec
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
          have hi' : i < c.length := c.length_edges ▸ hi
          have hpi := hpar i hi'
          have hodd : i % 2 ≠ 0 := fun hev ↦ by
            simp only [hev, ↓reduceIte, h0, iff_false] at hpi; exact hpi heM
          refine ⟨i / 2, by omega, ?_⟩
          have h2 : 2 * (i / 2) + 1 = i := by omega
          simp only [fO, h2, hi', ↓reduceDIte]
        · rintro ⟨s, hs, rfl⟩
          have hlt : 2 * s + 1 < c.length := by omega
          simp only [fO, hlt, ↓reduceDIte]
          have hpi := hpar (2 * s + 1) hlt
          have hodd : (2 * s + 1) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte, h0, not_false_eq_true, iff_true] at hpi
          refine ⟨hpi, ?_⟩
          have hm := List.getElem_mem (c.length_edges ▸ hlt)
          generalize c.edges[2 * s + 1]'(c.length_edges ▸ hlt) = e' at hm
          induction e' using Sym2.ind with | _ a b => exact c.adj_toSubgraph_iff_mem_edges.mpr hm
      have hO_eq : c.toSubgraph.edgeSet \ M.edgeSet =
        ((Finset.range r).image fE : Set (Sym2 V)) := by
        ext e; simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hec, hnM⟩
          have hm : e ∈ c.edges := by
            induction e using Sym2.ind with | _ a b => exact c.adj_toSubgraph_iff_mem_edges.mp hec
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
          have hi' : i < c.length := c.length_edges ▸ hi
          have hpi := hpar i hi'
          have hev : i % 2 = 0 := by
            by_contra ho; simp only [ho, ↓reduceIte, h0, not_false_eq_true,
              iff_true] at hpi; exact hnM hpi
          refine ⟨i / 2, by omega, ?_⟩
          have h2 : 2 * (i / 2) = i := by omega
          simp only [fE, h2, hi', ↓reduceDIte]
        · rintro ⟨s, hs, rfl⟩
          have hlt : 2 * s < c.length := by omega
          simp only [fE, hlt, ↓reduceDIte]
          have hpi := hpar (2 * s) hlt
          have hev : (2 * s) % 2 = 0 := by omega
          simp only [hev, ↓reduceIte, h0, iff_false] at hpi
          refine ⟨?_, hpi⟩
          have hm := List.getElem_mem (c.length_edges ▸ hlt)
          generalize c.edges[2 * s]'(c.length_edges ▸ hlt) = e' at hm
          induction e' using Sym2.ind with | _ a b => exact c.adj_toSubgraph_iff_mem_edges.mpr hm
      exact ⟨hM_eq.symm ▸ hcardO, hO_eq.symm ▸ hcardE⟩
  exact ⟨⟨r, by omega⟩, by omega, hpair.1, hpair.2⟩

/-- Every weight-augmenting `j`-cycle in a simple graph has `j ≥ 2` (since simple cycles have
length `≥ 3` and alternating cycles have even length `2j ≥ 4`). -/
theorem IsWeightAugmentingKCycle.two_le {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {M : G.Subgraph} {j : ℕ} {u : V} {c : G.Walk u u} (hc : IsWeightAugmentingKCycle w M j c) :
    2 ≤ j := by
  have ⟨_, h4, _, hcard⟩ := alternating_cycle_even_and_card_eq c hc.isCycle hc.isAlternating
  have := hc.card_nonMatching
  omega

/-- The literal path-only Proposition `thm:kappx` holds unconditionally for `k ≤ 2`
(since simple alternating cycles have at least `2` edges outside `M`). -/
theorem prop_kappx_of_le_two [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {M M' : G.Subgraph}
    (hM : M.IsMatching) (hM' : M'.IsMatching) {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2)
    (hnoP : ∀ j, 1 ≤ j → j < k → ¬HasWeightAugmentingKPath w M j) :
    ((k - 1 : ℝ) / k) * matchingWeight w M' ≤ matchingWeight w M := by
  refine prop_kappx_repaired hw hM hM' hk hnoP fun j _ hjk hC ↦ ?_
  obtain ⟨_, _, hc⟩ := hasWeightAugmentingKCycle_iff.mp hC
  have := hc.two_le
  omega

/-- On an acyclic graph (forest), no cycle exists at all, so the literal path-only
Proposition `thm:kappx` holds for every `k ≥ 1`. -/
theorem prop_kappx_acyclic [Finite V] {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {M M' : G.Subgraph}
    (hM : M.IsMatching) (hM' : M'.IsMatching) {k : ℕ} (hk : 1 ≤ k)
    (hnoP : ∀ j, 1 ≤ j → j < k → ¬HasWeightAugmentingKPath w M j) :
    ((k - 1 : ℝ) / k) * matchingWeight w M' ≤ matchingWeight w M := by
  refine prop_kappx_repaired hw hM hM' hk hnoP fun j _ _ hC ↦ ?_
  obtain ⟨u, c, hc⟩ := hasWeightAugmentingKCycle_iff.mp hC
  exact hacyc c hc.isCycle

/-- Any weight-augmenting `j`-path whose edges all have unit weight `1` is an unweighted
augmenting path (`SimpleGraph.Subgraph.IsAugmentingPath`) of exact length `2 * j - 1`. -/
theorem isWeightAugmentingKPath_unit_isAugmentingPath [Finite V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {M : G.Subgraph} (hM : M.IsMatching) {j : ℕ} {u v : V} {p : G.Walk u v}
    (hp : IsWeightAugmentingKPath w M j p) (hw1 : ∀ e ∈ p.toSubgraph.edgeSet, w e = 1) :
    M.IsAugmentingPath p ∧ p.length = 2 * j - 1 := by
  classical
  have hwt_set : ∀ S : Set (Sym2 V), S ⊆ p.toSubgraph.edgeSet →
      edgeSetWeight w S = (S.ncard : ℝ) := by
    intro S hSp
    rw [edgeSetWeight_eq_sum_toFinset w (Set.toFinite S)]
    have hconst : ∀ e ∈ (Set.toFinite S).toFinset, w e = 1 := fun e he ↦
      hw1 e (hSp ((Set.toFinite S).mem_toFinset.mp he))
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
      Set.ncard_eq_toFinset_card S (Set.toFinite S)]
  have hlt := (matchingWeight_symmDiffSubgraph_gt_iff w M p.toSubgraph).mp hp.weight_lt
  rw [hwt_set _ Set.inter_subset_right, hwt_set _ Set.sdiff_subset] at hlt
  have hcard_lt : (M.edgeSet ∩ p.toSubgraph.edgeSet).ncard <
      (p.toSubgraph.edgeSet \ M.edgeSet).ncard := by exact_mod_cast hlt
  have hpart : (M.edgeSet ∩ p.toSubgraph.edgeSet).ncard +
      (p.toSubgraph.edgeSet \ M.edgeSet).ncard = p.length := by
    have hunion : (M.edgeSet ∩ p.toSubgraph.edgeSet) ∪ (p.toSubgraph.edgeSet \ M.edgeSet) =
        p.toSubgraph.edgeSet := by
      ext e; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hdisj : Disjoint (M.edgeSet ∩ p.toSubgraph.edgeSet)
        (p.toSubgraph.edgeSet \ M.edgeSet) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]
    have hedge_set : p.toSubgraph.edgeSet = (p.edges.toFinset : Set (Sym2 V)) := by
      ext e; induction e using Sym2.ind with
      | _ a b => rw [Subgraph.mem_edgeSet, Walk.adj_toSubgraph_iff_mem_edges, Finset.mem_coe,
          List.mem_toFinset]
    rw [hedge_set, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.isPath.edges_nodup,
      p.length_edges]
  have hlen_eq : p.length = 2 * j - 1 := by
    have := hp.length_mem; have := hp.card_nonMatching; omega
  have hpos : 0 < p.length := by
    by_contra h0; exact hp.not_nil (Walk.length_eq_zero_iff.mp (by omega))
  have hpar := alternating_walk_parity_iff p hp.isPath.edges_nodup hp.isAlternating
  have hfirst_not_M : p.edges[0]'(p.length_edges ▸ hpos) ∉ M.edgeSet := by
    intro hM0
    let S_M := (Finset.range p.length).filter (fun i ↦ i % 2 = 0)
    let S_O := (Finset.range p.length).filter (fun i ↦ i % 2 ≠ 0)
    let f : ℕ → Sym2 V :=
      fun i ↦ if h : i < p.length then p.edges[i]'(p.length_edges ▸ h) else s(u, u)
    have hinj : Set.InjOn f ((Finset.range p.length) : Set ℕ) := fun a ha b hb heq ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      simp only [f, ha, hb, ↓reduceDIte] at heq
      exact (List.Nodup.getElem_inj_iff hp.isPath.edges_nodup).mp heq
    have h1 : (M.edgeSet ∩ p.toSubgraph.edgeSet).ncard = S_M.card := by
      have hset : M.edgeSet ∩ p.toSubgraph.edgeSet = (S_M.image f : Set (Sym2 V)) := by
        ext e; simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, S_M,
          Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨heM, hep⟩
          have hm : e ∈ p.edges := by
            induction e using Sym2.ind with | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mp hep
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
          have hi' : i < p.length := p.length_edges ▸ hi
          have hpi := hpar i hi'
          have hev : i % 2 = 0 := by
            by_contra ho; simp only [ho, ↓reduceIte, hM0, not_true_eq_false,
              iff_false] at hpi; exact hpi heM
          exact ⟨i, ⟨hi', hev⟩, by simp [f, hi']⟩
        · rintro ⟨i, ⟨hi', hev⟩, rfl⟩
          simp only [f, hi', ↓reduceDIte]
          have hpi := hpar i hi'; simp only [hev, ↓reduceIte, hM0, iff_true] at hpi
          refine ⟨hpi, ?_⟩
          have hm := List.getElem_mem (p.length_edges ▸ hi')
          generalize p.edges[i]'(p.length_edges ▸ hi') = e' at hm
          induction e' using Sym2.ind with | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mpr hm
      rw [hset, Set.ncard_coe_finset,
        Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    have h2 : (p.toSubgraph.edgeSet \ M.edgeSet).ncard = S_O.card := by
      have hset : p.toSubgraph.edgeSet \ M.edgeSet = (S_O.image f : Set (Sym2 V)) := by
        ext e; simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_image, S_O,
          Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hep, hnM⟩
          have hm : e ∈ p.edges := by
            induction e using Sym2.ind with | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mp hep
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
          have hi' : i < p.length := p.length_edges ▸ hi
          have hpi := hpar i hi'
          have hodd : i % 2 ≠ 0 := fun hev ↦ by
            simp only [hev, ↓reduceIte, hM0, iff_true] at hpi; exact hnM hpi
          exact ⟨i, ⟨hi', hodd⟩, by simp [f, hi']⟩
        · rintro ⟨i, ⟨hi', hodd⟩, rfl⟩
          simp only [f, hi', ↓reduceDIte]
          have hpi := hpar i hi'; simp only [hodd, ↓reduceIte, hM0, not_true_eq_false,
            iff_false] at hpi
          refine ⟨?_, hpi⟩
          have hm := List.getElem_mem (p.length_edges ▸ hi')
          generalize p.edges[i]'(p.length_edges ▸ hi') = e' at hm
          induction e' using Sym2.ind with | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mpr hm
      rw [hset, Set.ncard_coe_finset,
        Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    have hle : S_O.card ≤ S_M.card :=
      Finset.card_le_card_of_injOn (fun i ↦ i - 1)
        (fun i hi ↦ by
          simp only [Finset.mem_coe, S_O, S_M, Finset.mem_filter, Finset.mem_range] at hi ⊢; omega)
        (fun a ha b hb heq ↦ by
          simp only [Finset.mem_coe, S_O, Finset.mem_filter] at ha hb
          dsimp only at heq; omega)
    omega
  have hlast_not_M : p.edges[p.length - 1]'(by rw [p.length_edges]; omega) ∉ M.edgeSet := by
    have hpi := hpar (p.length - 1) (by omega)
    have hev : (p.length - 1) % 2 = 0 := by omega
    simp only [hev, ↓reduceIte, hfirst_not_M, iff_false] at hpi
    exact hpi
  have hends := isWeightAugmentingPath_endpoints_in_M hM hp.toIsWeightAugmentingPath
  have hu_free : u ∉ M.verts := fun h ↦ hfirst_not_M (hends.1 h)
  have hv_free : v ∉ M.verts := fun h ↦ hlast_not_M (hends.2 h)
  have huv : u ≠ v := by
    rintro rfl
    have := hp.isPath.getVert_injOn (by simp) (by simp)
      (p.getVert_zero.trans p.getVert_length.symm)
    omega
  exact ⟨⟨hp.isPath, huv, hu_free, hv_free, hp.isAlternating⟩, hlen_eq⟩

/-! ### Hopcroft–Karp Unweighted Approximation Bound (`main.tex:430`, `671`) -/

/-- **Hopcroft–Karp theorem (`main.tex:430`)**: in a finite graph, any matching `M` with no
unweighted augmenting path (`SimpleGraph.Subgraph.IsAugmentingPath`) of length at most `2k - 3`
(`k ≥ 2`) is a `(k / (k - 1))`-approximate maximum cardinality matching. Derived directly from
`prop_kappx_repaired` with unit weights `w ≡ 1`. -/
theorem hopcroft_karp_approx [Finite V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {k : ℕ} (hk : 2 ≤ k)
    (hno : ∀ (u v : V) (p : G.Walk u v), M.IsAugmentingPath p → 2 * k - 3 < p.length) :
    IsApproxMCM ((k : ℝ) / (k - 1)) M := by
  classical
  let w1 : Sym2 V → ℝ := fun _ ↦ 1
  have hw1_set : ∀ s : Set (Sym2 V), edgeSetWeight w1 s = (s.ncard : ℝ) := by
    intro s
    rw [edgeSetWeight_eq_sum_toFinset w1 (Set.toFinite s)]
    simp [w1, Set.ncard_eq_toFinset_card s (Set.toFinite s)]
  have hnoC : ∀ j, 1 ≤ j → j < k → ¬HasWeightAugmentingKCycle w1 M j := by
    intro j _ _ hC
    obtain ⟨u, c, hc⟩ := hasWeightAugmentingKCycle_iff.mp hC
    have hlt := (matchingWeight_symmDiffSubgraph_gt_iff w1 M c.toSubgraph).mp hc.weight_lt
    rw [hw1_set, hw1_set] at hlt
    have ⟨_, _, hM_card, hO_card⟩ :=
      alternating_cycle_even_and_card_eq c hc.isCycle hc.isAlternating
    rw [hM_card, hO_card] at hlt
    exact lt_irrefl _ hlt
  have hnoP : ∀ j, 1 ≤ j → j < k → ¬HasWeightAugmentingKPath w1 M j := by
    intro j _ hjk hP
    obtain ⟨u, v, p, hp⟩ := hasWeightAugmentingKPath_iff.mp hP
    have ⟨haug, hlen⟩ := isWeightAugmentingKPath_unit_isAugmentingPath hM hp (fun _ _ ↦ rfl)
    have := hno u v p haug
    omega
  refine ⟨hM, fun M' hM' ↦ ?_⟩
  have hbound := prop_kappx_repaired (w := w1) (fun _ _ ↦ zero_le_one) hM hM' (by omega) hnoP hnoC
  rw [matchingWeight_eq_edgeSetWeight, matchingWeight_eq_edgeSetWeight, hw1_set, hw1_set] at hbound
  have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [div_mul_eq_mul_div, le_div_iff₀ hkm1]
  rw [div_mul_eq_mul_div, div_le_iff₀ hkpos] at hbound
  linarith

/-- Epsilon-parameterized Hopcroft–Karp corollary (`main.tex:430`, `671`): for any `ε > 0`,
if a matching `M` has no unweighted augmenting path of length at most `2 * ⌈1 / ε⌉₊ - 1`, then
`M` is a `(1 + ε)`-approximate maximum cardinality matching. -/
theorem hopcroft_karp_approx_eps [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {ε : ℝ} (hε : 0 < ε)
    (hno : ∀ (u v : V) (p : G.Walk u v), M.IsAugmentingPath p → 2 * ⌈1 / ε⌉₊ - 1 < p.length) :
    IsApproxMCM (1 + ε) M := by
  let r := ⌈1 / ε⌉₊
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hle : (1 : ℝ) / ε ≤ (r : ℝ) := Nat.le_ceil _
    rw [h0, Nat.cast_zero] at hle
    have hpos : (0 : ℝ) < 1 / ε := div_pos one_pos hε
    linarith
  let k := r + 1
  have hhk := hopcroft_karp_approx hM (k := k) (by omega) fun u v p hp ↦ by
    have := hno u v p hp; omega
  refine ⟨hM, fun M' hM' ↦ ?_⟩
  have h1 := hhk.approx M' hM'
  have hratio : ((k : ℝ) / ((k : ℝ) - 1)) ≤ 1 + ε := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv : (1 : ℝ) / ε ≤ (r : ℝ) := Nat.le_ceil _
    have hkeq : (k : ℝ) - 1 = (r : ℝ) := by simp [k]
    rw [hkeq, div_le_iff₀ hr_pos]
    have hεr : 1 ≤ (r : ℝ) * ε := (div_le_iff₀ hε).mp hinv
    have hkr : (k : ℝ) = (r : ℝ) + 1 := by simp [k]
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))

/-- Exact `2 / ε - 1` form when `ε = 1 / r` (`r ≥ 1`, `main.tex:658`, `671`). -/
theorem hopcroft_karp_approx_inv_nat [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {r : ℕ} (hr : 1 ≤ r)
    (hno : ∀ (u v : V) (p : G.Walk u v), M.IsAugmentingPath p → 2 * r - 1 < p.length) :
    IsApproxMCM (1 + (1 : ℝ) / r) M := by
  have hε : (0 : ℝ) < 1 / r := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  refine hopcroft_karp_approx_eps hM hε fun u v p hp ↦ ?_
  have hceil : ⌈(1 : ℝ) / ((1 : ℝ) / r)⌉₊ = r := by
    rw [one_div_one_div, Nat.ceil_natCast]
  rw [hceil]
  exact hno u v p hp

/-! ### Standing-Hypothesis Non-Vacuity Witness -/

/-- Non-degenerate standing-hypothesis witness for `prop_kappx_repaired` and `prop_kappx_acyclic`:
on a 4-vertex path `0 - 1 - 2 - 3` with weights `(1, 1, 1)` and matching `M = {{1, 2}}`,
`M` has no weight-augmenting 1-path or 1-cycle, and `w(M) = 1 ≥ (1/2) * w(M')`. -/
theorem prop_kappx_repaired_nonvacuity :
    let G : SimpleGraph (Fin 4) := pathGraph 4
    let w : Sym2 (Fin 4) → ℝ := fun _ ↦ 1
    let M : G.Subgraph :=
      subgraphOfEdges G (SimpleGraph.fromEdgeSet {s((1 : Fin 4), (2 : Fin 4))}) (by
        intro x y h
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h
        rcases Sym2.eq_iff.mp h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [G, pathGraph_adj])
    (∀ e ∈ G.edgeSet, 0 < w e) ∧
    M.IsMatching ∧
    (∀ j, 1 ≤ j → j < 2 → ¬HasWeightAugmentingKPath w M j) ∧
    (∀ j, 1 ≤ j → j < 2 → ¬HasWeightAugmentingKCycle w M j) ∧
    ∀ M' : G.Subgraph, M'.IsMatching →
      ((2 - 1 : ℝ) / 2) * matchingWeight w M' ≤ matchingWeight w M := by
  intro G w M
  have hM : M.IsMatching := by
    rw [isMatching_subgraphOfEdges_iff]
    intro x y z hxy hxz
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hxy hxz
    rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp hxz.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have hnoP : ∀ j, 1 ≤ j → j < 2 → ¬HasWeightAugmentingKPath w M j := by
    intro j hj1 hj2 hP
    have hj : j = 1 := by omega
    subst hj
    obtain ⟨u, v, p, hp⟩ := hasWeightAugmentingKPath_iff.mp hP
    have ⟨haug, hlen1⟩ := isWeightAugmentingKPath_unit_isAugmentingPath hM hp (fun _ _ ↦ rfl)
    have huv_adj : G.Adj u v := by
      cases p with
      | nil => simp at hlen1
      | cons h tail =>
        cases tail with
        | nil => exact h
        | cons _ _ => simp at hlen1
    have h1M : (1 : Fin 4) ∈ M.verts := by
      rw [subgraphOfEdges_verts]
      exact ⟨2, by simp [SimpleGraph.fromEdgeSet_adj]⟩
    have h2M : (2 : Fin 4) ∈ M.verts := by
      rw [subgraphOfEdges_verts]
      exact ⟨1, by simp [SimpleGraph.fromEdgeSet_adj]⟩
    have hu_free := haug.start_notMem
    have hv_free := haug.end_notMem
    fin_cases u <;> fin_cases v <;> simp [G, pathGraph_adj] at huv_adj
    · exact hv_free h1M
    · exact hu_free h1M
    · exact hu_free h1M
    · exact hu_free h2M
    · exact hu_free h2M
    · exact hv_free h2M
  have hnoC : ∀ j, 1 ≤ j → j < 2 → ¬HasWeightAugmentingKCycle w M j := by
    intro j _ hj2 hC
    obtain ⟨_, _, hc⟩ := hasWeightAugmentingKCycle_iff.mp hC
    have := hc.two_le; omega
  refine ⟨fun _ _ ↦ zero_lt_one, hM, hnoP, hnoC, fun M' hM' ↦
    prop_kappx_repaired (fun _ _ ↦ zero_le_one) hM hM' (Nat.le_succ 1) hnoP hnoC⟩

end Papers.arxiv_2104_13098

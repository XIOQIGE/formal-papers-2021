module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Simard, Clémence Magnien, Matthieu
   Latapy, "Computing Betweenness Centrality in Link Streams", arXiv:2102.06543,
   https://arxiv.org/abs/2102.06543, DOI: https://doi.org/10.7155/jgaa.00620. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06543.Contribution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Centered Latency-Pair Partition and Discrete Sum (Section 5, Lemmas 5–6)

This module formalizes the centered latency-pair list `LP`, Lemma 5 (`lem:partition`), and Lemma 6
(`lem:contrib:sum`, `eq:sumcontrib`) of Frédéric Simard, Clémence Magnien, and Matthieu Latapy,
*"Computing Betweenness Centrality in Link Streams"* (`arXiv:2102.06543`):

## Main definitions

* `LinkStream.centeredLeftPairs`, `LinkStream.centeredRightPairs`,
  `LinkStream.centeredLatencyPairs`: the centered ordered list `LP` of optimal latency pairs
  (`main.tex:541-542`).
* `LinkStream.centeredStartSeq`, `LinkStream.centeredArrivalSeq`: the boundary-extended sequences
  `(s_{-l-1} = S, s_{-l}, ..., s_{-1}, s_0 = s)` and `(a_0 = a, a_1, ..., a_r, a_{r+1} = A)`.

## Main results

* `LinkStream.sfpSet_eq_biUnion_centeredLatencyPairs` (Lemma 5, `lem:partition`,
  `main.tex:544-554`): exact disjoint-union decomposition of `SFP((i, u), (j, w))` and its volume
  on `]S, s] × [a, A[`.
* `LinkStream.sfpThroughSet_eq_of_mem_contribBounds`: constancy of `SFP((i, u), (j, w), (t, v))`
  on `]S, s] × [a, A[`.
* `LinkStream.nodePairContribution_eq_sum` (Lemma 6, `lem:contrib:sum`, `eq:sumcontrib`,
  `main.tex:591-636`): exact reduction of the 2D Lebesgue integral `C_{tv}(u, w)` to a finite double
  sum.
-/

public section

namespace Papers.arxiv_2102_06543

namespace LinkStream

variable {V : Type*} [Fintype V]

/-! ### Centered latency-pair list `LP` and Lemma 5 (`lem:partition`, `main.tex:541-554`) -/

/-- Left half of the centered latency-pair list `LP` (`(s_{-l}, a_{-l}), ..., (s_{-1}, a_{-1})`,
`main.tex:541-542`). -/
@[expose] public noncomputable def centeredLeftPairs (L : LinkStream V) (u w : V) (s a : ℝ) :
    List (ℝ × ℝ) :=
  let _ : DecidablePred fun p : ℝ × ℝ ↦
      L.contribLeftBound u w s a ≤ p.1 ∧ p.1 < s ∧ p.2 - p.1 = a - s ∧
      L.edist p.1 u p.2 w = L.edist s u a w ∧
      ¬ (p.1 = p.2 ∧ (L.snapshotLeft p.1).edist u w = L.edist s u a w) := Classical.decPred _
  (L.latencyList u w).filter fun p ↦
    L.contribLeftBound u w s a ≤ p.1 ∧ p.1 < s ∧ p.2 - p.1 = a - s ∧
    L.edist p.1 u p.2 w = L.edist s u a w ∧
    ¬ (p.1 = p.2 ∧ (L.snapshotLeft p.1).edist u w = L.edist s u a w)

/-- Right half of the centered latency-pair list `LP` (`(s_1, a_1), ..., (s_r, a_r)`,
`main.tex:541-542`). -/
@[expose] public noncomputable def centeredRightPairs (L : LinkStream V) (u w : V) (s a : ℝ) :
    List (ℝ × ℝ) :=
  let _ : DecidablePred fun p : ℝ × ℝ ↦
      a < p.2 ∧ p.2 ≤ L.contribRightBound u w s a ∧ p.2 - p.1 = a - s ∧
      L.edist p.1 u p.2 w = L.edist s u a w ∧
      ¬ (p.1 = p.2 ∧ (L.snapshotRight p.2).edist u w = L.edist s u a w) := Classical.decPred _
  (L.latencyList u w).filter fun p ↦
    a < p.2 ∧ p.2 ≤ L.contribRightBound u w s a ∧ p.2 - p.1 = a - s ∧
    L.edist p.1 u p.2 w = L.edist s u a w ∧
    ¬ (p.1 = p.2 ∧ (L.snapshotRight p.2).edist u w = L.edist s u a w)

/-- Filter characterization of `centeredLeftPairs`. -/
public theorem centeredLeftPairs_eq_filter (L : LinkStream V) (u w : V) (s a : ℝ) :
    L.centeredLeftPairs u w s a =
      let _ : DecidablePred fun p : ℝ × ℝ ↦
          L.contribLeftBound u w s a ≤ p.1 ∧ p.1 < s ∧ p.2 - p.1 = a - s ∧
          L.edist p.1 u p.2 w = L.edist s u a w ∧
          ¬ (p.1 = p.2 ∧ (L.snapshotLeft p.1).edist u w = L.edist s u a w) := Classical.decPred _
      (L.latencyList u w).filter fun p ↦
        L.contribLeftBound u w s a ≤ p.1 ∧ p.1 < s ∧ p.2 - p.1 = a - s ∧
        L.edist p.1 u p.2 w = L.edist s u a w ∧
        ¬ (p.1 = p.2 ∧ (L.snapshotLeft p.1).edist u w = L.edist s u a w) := rfl

/-- Filter characterization of `centeredRightPairs`. -/
public theorem centeredRightPairs_eq_filter (L : LinkStream V) (u w : V) (s a : ℝ) :
    L.centeredRightPairs u w s a =
      let _ : DecidablePred fun p : ℝ × ℝ ↦
          a < p.2 ∧ p.2 ≤ L.contribRightBound u w s a ∧ p.2 - p.1 = a - s ∧
          L.edist p.1 u p.2 w = L.edist s u a w ∧
          ¬ (p.1 = p.2 ∧ (L.snapshotRight p.2).edist u w = L.edist s u a w) := Classical.decPred _
      (L.latencyList u w).filter fun p ↦
        a < p.2 ∧ p.2 ≤ L.contribRightBound u w s a ∧ p.2 - p.1 = a - s ∧
        L.edist p.1 u p.2 w = L.edist s u a w ∧
        ¬ (p.1 = p.2 ∧ (L.snapshotRight p.2).edist u w = L.edist s u a w) := rfl

/-- The centered ordered list `LP = (s_{-l}, a_{-l}), ..., (s_0 = s, a_0 = a), ..., (s_r, a_r)`
(`main.tex:541-542`). -/
public noncomputable def centeredLatencyPairs (L : LinkStream V) (u w : V) (s a : ℝ) :
    List (ℝ × ℝ) :=
  L.centeredLeftPairs u w s a ++ [(s, a)] ++ L.centeredRightPairs u w s a

/-- Membership characterization of `centeredLeftPairs`. -/
public theorem mem_centeredLeftPairs_iff (L : LinkStream V) (u w : V) (s a : ℝ) (p : ℝ × ℝ) :
    p ∈ L.centeredLeftPairs u w s a ↔
      p ∈ L.latencyList u w ∧ L.contribLeftBound u w s a ≤ p.1 ∧ p.1 < s ∧
      p.2 - p.1 = a - s ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
      ¬ (p.1 = p.2 ∧ (L.snapshotLeft p.1).edist u w = L.edist s u a w) := by
  classical
  simp only [centeredLeftPairs, List.mem_filter, decide_eq_true_eq]

/-- Membership characterization of `centeredRightPairs`. -/
public theorem mem_centeredRightPairs_iff (L : LinkStream V) (u w : V) (s a : ℝ) (p : ℝ × ℝ) :
    p ∈ L.centeredRightPairs u w s a ↔
      p ∈ L.latencyList u w ∧ a < p.2 ∧ p.2 ≤ L.contribRightBound u w s a ∧
      p.2 - p.1 = a - s ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
      ¬ (p.1 = p.2 ∧ (L.snapshotRight p.2).edist u w = L.edist s u a w) := by
  classical
  simp only [centeredRightPairs, List.mem_filter, decide_eq_true_eq]

/-- `centeredLeftPairs` is strictly componentwise increasing. -/
public theorem centeredLeftPairs_pairwise_strict (L : LinkStream V) (u w : V) (s a : ℝ) :
    (L.centeredLeftPairs u w s a).Pairwise fun p q ↦ p.1 < q.1 ∧ p.2 < q.2 := by
  classical
  exact (L.latencyList_pairwise_strict u w).filter _

/-- `centeredRightPairs` is strictly componentwise increasing. -/
public theorem centeredRightPairs_pairwise_strict (L : LinkStream V) (u w : V) (s a : ℝ) :
    (L.centeredRightPairs u w s a).Pairwise fun p q ↦ p.1 < q.1 ∧ p.2 < q.2 := by
  classical
  exact (L.latencyList_pairwise_strict u w).filter _

/-- Every pair in `centeredLeftPairs` has `a' < a` (when `(s, a)` is a latency pair). -/
public theorem centeredLeftPairs_snd_lt {L : LinkStream V} {u w : V} {s a : ℝ}
    (hlp : L.IsLatencyPair u w s a) {p : ℝ × ℝ} (hp : p ∈ L.centeredLeftPairs u w s a) :
    p.2 < a := by
  have hp' := (L.mem_centeredLeftPairs_iff u w s a p).mp hp
  have hqlp := ((L.mem_latencyList_iff u w p).mp hp'.1).2.2
  have hne : p ≠ (s, a) := fun h ↦ by rw [h] at hp'; exact lt_irrefl _ hp'.2.2.1
  rcases isLatencyPair_strict_order hqlp hlp hne with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · linarith [hp'.2.2.1]

/-- Every pair in `centeredRightPairs` has `s < s'` (when `(s, a)` is a latency pair). -/
public theorem centeredRightPairs_fst_gt {L : LinkStream V} {u w : V} {s a : ℝ}
    (hlp : L.IsLatencyPair u w s a) {p : ℝ × ℝ} (hp : p ∈ L.centeredRightPairs u w s a) :
    s < p.1 := by
  have hp' := (L.mem_centeredRightPairs_iff u w s a p).mp hp
  have hqlp := ((L.mem_latencyList_iff u w p).mp hp'.1).2.2
  have hne : p ≠ (s, a) := fun h ↦ by rw [h] at hp'; exact lt_irrefl _ hp'.2.1
  rcases isLatencyPair_strict_order hqlp hlp hne with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith [hp'.2.1]
  · exact h1

/-- Every pair in `centeredLatencyPairs` is a latency pair with the same duration and distance as
`(s, a)`. -/
public theorem centeredLatencyPairs_props {L : LinkStream V} {u w : V} {s a : ℝ}
    (hlp : L.IsLatencyPair u w s a) {p : ℝ × ℝ} (hp : p ∈ L.centeredLatencyPairs u w s a) :
    L.IsLatencyPair u w p.1 p.2 ∧ p.2 - p.1 = a - s ∧ L.edist p.1 u p.2 w = L.edist s u a w := by
  simp only [centeredLatencyPairs, List.mem_append, List.mem_singleton] at hp
  rcases hp with (hL | rfl) | hR
  · have h := (L.mem_centeredLeftPairs_iff u w s a p).mp hL
    exact ⟨((L.mem_latencyList_iff u w p).mp h.1).2.2, h.2.2.2.1, h.2.2.2.2.1⟩
  · exact ⟨hlp, rfl, rfl⟩
  · have h := (L.mem_centeredRightPairs_iff u w s a p).mp hR
    exact ⟨((L.mem_latencyList_iff u w p).mp h.1).2.2, h.2.2.2.1, h.2.2.2.2.1⟩

/-- The finset of centered latency pairs `(s_k, a_k) ∈ LP` contained in `[i, j]`. -/
public noncomputable def centeredWindowPairs (L : LinkStream V) (u w : V)
    (s a i j : ℝ) : Finset (ℝ × ℝ) :=
  let _ : DecidablePred fun q : ℝ × ℝ ↦ i ≤ q.1 ∧ q.2 ≤ j := Classical.decPred _
  (L.centeredLatencyPairs u w s a).toFinset.filter fun q ↦ i ≤ q.1 ∧ q.2 ≤ j

/-- Membership characterization of `centeredWindowPairs`. -/
public theorem mem_centeredWindowPairs_iff (L : LinkStream V) (u w : V) (s a i j : ℝ)
    (q : ℝ × ℝ) :
    q ∈ L.centeredWindowPairs u w s a i j ↔
      q ∈ L.centeredLatencyPairs u w s a ∧ i ≤ q.1 ∧ q.2 ≤ j := by
  classical
  simp [centeredWindowPairs]

/-- Lemma 5 (`lem:partition`, `main.tex:544-554`): for any `(i, j) ∈ ]S, s] × [a, A[`, the set
`SFP((i, u), (j, w))` is the finite disjoint union of `SFP((s_k, u), (a_k, w))` over all
`(s_k, a_k) ∈ LP` with `[s_k, a_k] ⊆ [i, j]`, and its volume is the `⊞`-sum of their volumes. -/
public theorem sfpSet_eq_biUnion_centeredLatencyPairs {L : LinkStream V} {u w : V} (huw : u ≠ w)
    {s a : ℝ} (hlp : L.IsLatencyPair u w s a)
    {i j : ℝ} (hi : i ∈ Set.Ioc (L.contribLeftBound u w s a) s)
    (hj : j ∈ Set.Ico a (L.contribRightBound u w s a)) :
    let F := L.centeredWindowPairs u w s a i j
    L.latency i u j w = a - s ∧
    L.sfpEdist i u j w = L.edist s u a w ∧
    (L.sfpInstTimes i u j w).Finite ∧
    (F : Set (ℝ × ℝ)).PairwiseDisjoint (fun q ↦ L.sfpSet q.1 u q.2 w) ∧
    L.sfpSet i u j w = ⋃ q ∈ F, L.sfpSet q.1 u q.2 w ∧
    L.sfpVolume i u j w = Volume.finsetSum F (fun q ↦ L.spVolume q.1 u q.2 w) := by
  classical
  set S := L.contribLeftBound u w s a
  set A := L.contribRightBound u w s a
  have hS_ge : L.alpha ≤ S := (L.contribLeftBound_bounds u w s a hlp.1).1
  have hA_le : A ≤ L.omega := (L.contribRightBound_bounds u w s a hlp.2.1).2
  have hi_dom : i ∈ L.timeDomain := ⟨hS_ge.trans (le_of_lt hi.1), hi.2.trans hlp.1.2⟩
  have hj_dom : j ∈ L.timeDomain := ⟨hlp.2.1.1.trans hj.1, (le_of_lt hj.2).trans hA_le⟩
  have hno := L.no_better_in_contribBounds huw hlp
  have hreach_ij : L.Reachable i u j w := hlp.2.2.1.mono hi.2 hj.1
  have hlat_ij : L.latency i u j w = a - s := by
    apply le_antisymm
    · rw [← hlp.2.2.2]; exact L.latency_anti hlp.2.2.1 hi.2 hj.1
    · obtain ⟨p, hp, hpdur⟩ := L.exists_fastestPath hreach_ij
      have hp_ne : p.steps ≠ [] := by
        intro hnil; apply huw
        have := hp.2.2.1; rw [p.last_of_steps_nil hnil, hp.2.1] at this; exact this
      have hq := L.isLatencyPair_of_isFastestPath hi_dom hj_dom ⟨hp, hpdur⟩ hp_ne
      by_contra hlt; push Not at hlt
      have hbet : L.StrictlyBetterPair u w s a (p.startTime hp_ne) (p.arrivalTime hp_ne) := by
        left; rw [← p.duration_eq_sub hp_ne, hpdur]; exact hlt
      exact hno.1 _ _ hq.2.2.1 (lt_of_lt_of_le hi.1 hq.1) (lt_of_le_of_lt hq.2.1 hj.2) hbet
  have hed_ij : L.sfpEdist i u j w = L.edist s u a w := by
    apply le_antisymm
    · obtain ⟨p, hp, hplen⟩ := L.exists_path_length_eq_edist hlp.2.2.1
      rw [← hplen]
      have hfast : L.IsFastestPath i u j w p := by
        refine ⟨hp.mono hi.2 hj.1, ?_⟩
        have := (L.isFastestPath_of_isLatencyPair hlp hp).2
        rw [hlp.2.2.2, ← hlat_ij] at this; exact this
      exact L.sfpEdist_le_length hfast
    · obtain ⟨p, hp⟩ := L.exists_shortestFastestPath hreach_ij
      rw [← hp.2]
      have hp_ne : p.steps ≠ [] := by
        intro hnil; apply huw
        have := hp.1.1.2.2.1; rw [p.last_of_steps_nil hnil, hp.1.1.2.1] at this; exact this
      have hq := L.isLatencyPair_of_isFastestPath hi_dom hj_dom hp.1 hp_ne
      have hdur_eq : p.arrivalTime hp_ne - p.startTime hp_ne = a - s := by
        rw [← p.duration_eq_sub hp_ne, hp.1.2, hlat_ij]
      have hge_d : L.edist s u a w ≤ L.edist (p.startTime hp_ne) u (p.arrivalTime hp_ne) w := by
        by_contra hlt; push Not at hlt
        exact hno.1 _ _ hq.2.2.1 (lt_of_lt_of_le hi.1 hq.1) (lt_of_le_of_lt hq.2.1 hj.2)
          (Or.inr ⟨hdur_eq, hlt⟩)
      exact hge_d.trans (L.edist_le_length hq.2.2.2)
  have hfin : (L.sfpInstTimes i u j w).Finite := by
    by_cases h0 : a - s = 0
    · refine (L.eventTimes.finite_toSet).subset fun τ hτ ↦ ?_
      by_contra hnot
      have hgt := hno.2 τ (lt_of_lt_of_le hi.1 hτ.1.1) (lt_of_le_of_lt hτ.1.2 hj.2) hnot h0
      rw [← hed_ij] at hgt
      exact lt_irrefl _ (hτ.2 ▸ hgt)
    · have h0' : 0 < a - s := lt_of_le_of_ne (sub_nonneg.mpr hlp.le) (Ne.symm h0)
      have hemp : L.sfpInstTimes i u j w = ∅ := by
        ext τ; rw [L.mem_sfpInstTimes_iff]; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hiτ, hτj⟩, hed⟩
        have hne_top : (L.snapshot τ).edist u w ≠ ⊤ := by
          rw [hed, hed_ij]; exact (L.edist_ne_top_iff_reachable s u a w).mpr hlp.2.2.1
        have htr : L.Reachable τ u τ w :=
          L.reachable_self_iff.mpr (SimpleGraph.reachable_of_edist_ne_top hne_top)
        have hle := L.latency_anti htr hiτ hτj
        have hle0 := L.latency_le_sub htr
        rw [sub_self] at hle0
        rw [hlat_ij] at hle
        linarith
      rw [hemp]; exact Set.finite_empty
  let F : Finset (ℝ × ℝ) := L.centeredWindowPairs u w s a i j
  have hdisj : (F : Set (ℝ × ℝ)).PairwiseDisjoint (fun q ↦ L.sfpSet q.1 u q.2 w) := by
    intro q₁ hq₁ q₂ hq₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have h1 := L.centeredLatencyPairs_props hlp
      ((L.mem_centeredWindowPairs_iff u w s a i j q₁).mp hq₁).1
    have h2 := L.centeredLatencyPairs_props hlp
      ((L.mem_centeredWindowPairs_iff u w s a i j q₂).mp hq₂).1
    have hp_ne : p.steps ≠ [] := by
      intro hnil; apply huw
      have := hp₁.1.1.2.2.1; rw [p.last_of_steps_nil hnil, hp₁.1.1.2.1] at this; exact this
    have hs1 := L.startTime_arrivalTime_of_isLatencyPair h1.1 hp₁.1.1 hp_ne
    have hs2 := L.startTime_arrivalTime_of_isLatencyPair h2.1 hp₂.1.1 hp_ne
    exact hne (Prod.ext (hs1.1.symm.trans hs2.1) (hs1.2.symm.trans hs2.2))
  have hunion : L.sfpSet i u j w = ⋃ q ∈ F, L.sfpSet q.1 u q.2 w := by
    ext p
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hp
      have hp_ne : p.steps ≠ [] := by
        intro hnil; apply huw
        have := hp.1.1.2.2.1; rw [p.last_of_steps_nil hnil, hp.1.1.2.1] at this; exact this
      have hq := L.isLatencyPair_of_isFastestPath hi_dom hj_dom hp.1 hp_ne
      set s' := p.startTime hp_ne
      set a' := p.arrivalTime hp_ne
      have hdur_eq : a' - s' = a - s := by rw [← p.duration_eq_sub hp_ne, hp.1.2, hlat_ij]
      have hed_eq : L.edist s' u a' w = L.edist s u a w := by
        apply le_antisymm
        · rw [← hed_ij, ← hp.2]; exact L.edist_le_length hq.2.2.2
        · by_contra hlt; push Not at hlt
          exact hno.1 s' a' hq.2.2.1 (lt_of_lt_of_le hi.1 hq.1) (lt_of_le_of_lt hq.2.1 hj.2)
            (Or.inr ⟨hdur_eq, hlt⟩)
      have hp_in_q : p ∈ L.sfpSet s' u a' w := by
        refine ⟨L.isFastestPath_of_isLatencyPair hq.2.2.1 hq.2.2.2, ?_⟩
        rw [L.sfpEdist_eq_edist_of_isLatencyPair hq.2.2.1, hed_eq, ← hed_ij, hp.2]
      have hq_mem_LP : (s', a') ∈ L.centeredLatencyPairs u w s a := by
        by_cases hsame : (s', a') = (s, a)
        · rw [hsame]; simp [centeredLatencyPairs]
        · have hll : (s', a') ∈ L.latencyList u w := by
            by_cases hne' : s' ≠ a'
            · have ⟨h1, h2⟩ := isLatencyPair_eventTimes_of_ne hq.2.2.1 hne'
              exact (L.mem_latencyList_iff u w (s', a')).mpr ⟨h1, h2, hq.2.2.1⟩
            · push Not at hne'
              have hs'_ev : s' ∈ L.eventTimes := by
                by_contra hnot
                have hgt := hno.2 s' (lt_of_lt_of_le hi.1 hq.1)
                  (lt_of_le_of_lt (hne' ▸ hq.2.1) hj.2) hnot (by linarith)
                rw [← L.edist_self_eq_snapshot_edist] at hgt
                have hed' : L.edist s' u s' w = L.edist s u a w := by
                  rw [hne'] at hed_eq ⊢; exact hed_eq
                rw [hed'] at hgt
                exact lt_irrefl _ hgt
              exact (L.mem_latencyList_iff u w (s', a')).mpr
                ⟨hs'_ev, hne' ▸ hs'_ev, hq.2.2.1⟩
          rcases isLatencyPair_strict_order hq.2.2.1 hlp hsame with ⟨hs_lt, _⟩ | ⟨_, ha_gt⟩
          · simp only [centeredLatencyPairs, List.mem_append]
            left; left
            refine (L.mem_centeredLeftPairs_iff u w s a (s', a')).mpr
              ⟨hll, le_of_lt (lt_of_lt_of_le hi.1 hq.1), hs_lt, hdur_eq, hed_eq, ?_⟩
            rintro ⟨heq', hleft⟩
            have hle_S := L.le_contribLeftBound_of_instLeft hll hs_lt heq' hed_eq hleft
            linarith [hi.1, hq.1]
          · simp only [centeredLatencyPairs, List.mem_append]
            right
            refine (L.mem_centeredRightPairs_iff u w s a (s', a')).mpr
              ⟨hll, ha_gt, le_of_lt (lt_of_le_of_lt hq.2.1 hj.2), hdur_eq, hed_eq, ?_⟩
            rintro ⟨heq', hright⟩
            have hge_A := L.contribRightBound_le_of_instRight hll ha_gt heq' hed_eq hright
            linarith [hj.2, hq.2.1]
      exact ⟨(s', a'), (L.mem_centeredWindowPairs_iff u w s a i j (s', a')).mpr
        ⟨hq_mem_LP, hq.1, hq.2.1⟩, hp_in_q⟩
    · rintro ⟨q, hqF, hpq⟩
      have ⟨hqLP, hiq, hqj⟩ := (L.mem_centeredWindowPairs_iff u w s a i j q).mp hqF
      have hqp := L.centeredLatencyPairs_props hlp hqLP
      have hfast : L.IsFastestPath i u j w p := by
        refine ⟨hpq.1.1.mono hiq hqj, ?_⟩
        rw [hpq.1.2, hqp.1.2.2.2, hqp.2.1, hlat_ij]
      refine ⟨hfast, ?_⟩
      rw [hpq.2, L.sfpEdist_eq_edist_of_isLatencyPair hqp.1, hqp.2.2, hed_ij]
  have hvol : L.sfpVolume i u j w = Volume.finsetSum F (fun q ↦ L.spVolume q.1 u q.2 w) := by
    have hsl : ∀ q ∈ F, IsFiniteDisjointUnionSliding (L.sfpSet q.1 u q.2 w) := by
      intro q hqF
      have hqp := L.centeredLatencyPairs_props hlp
        ((L.mem_centeredWindowPairs_iff u w s a i j q).mp hqF).1
      rw [L.sfpSet_eq_spSet_of_isLatencyPair hqp.1]
      exact L.sp_isFiniteDisjointUnion_slidingSet q.1 u q.2 w
    have hsum := (pathSetVolume_finset_biUnion F (fun q ↦ L.sfpSet q.1 u q.2 w) hsl hdisj).2
    rw [sfpVolume_eq_pathSetVolume, hunion, hsum]
    refine Volume.finsetSum_congr rfl fun q hqF ↦ ?_
    have hqp := L.centeredLatencyPairs_props hlp
      ((L.mem_centeredWindowPairs_iff u w s a i j q).mp hqF).1
    rw [L.sfpSet_eq_spSet_of_isLatencyPair hqp.1]; rfl
  exact ⟨hlat_ij, hed_ij, hfin, hdisj, hunion, hvol⟩

/-- On `]S, s] × [a, A[`, the set `SFP((i, u), (j, w), (t, v))` coincides with
`SFP((s, u), (a, w), (t, v))` (`main.tex:608-610`). -/
public theorem sfpThroughSet_eq_of_mem_contribBounds {L : LinkStream V} {u w : V} (huw : u ≠ w)
    {t : ℝ} {v : V} {s a : ℝ} (hlp : L.IsLatencyPair u w s a)
    (hthrough : L.sfpThroughVolume s u a w t v ≠ Volume.zero)
    {i j : ℝ} (hi : i ∈ Set.Ioc (L.contribLeftBound u w s a) s)
    (hj : j ∈ Set.Ico a (L.contribRightBound u w s a)) :
    L.sfpThroughSet i u j w t v = L.sfpThroughSet s u a w t v := by
  classical
  have hpart := L.sfpSet_eq_biUnion_centeredLatencyPairs huw hlp hi hj
  have hcond_sa := (L.sfpThroughVolume_ne_zero_iff huw hlp t v).mp hthrough
  ext p
  constructor
  · rintro ⟨hp_sfp, hp_inv⟩
    have hp_mem : p ∈ L.sfpSet i u j w := hp_sfp
    rw [hpart.2.2.2.2.1, Set.mem_iUnion] at hp_mem
    rcases hp_mem with ⟨q, hqF⟩
    rw [Set.mem_iUnion] at hqF
    rcases hqF with ⟨hqF, hpq⟩
    have hqp := L.centeredLatencyPairs_props hlp
      ((L.mem_centeredWindowPairs_iff u w s a i j q).mp hqF).1
    have hpq_th : p ∈ L.sfpThroughSet q.1 u q.2 w t v := ⟨hpq, hp_inv⟩
    have hcond_q : q.1 ≤ t ∧ t ≤ q.2 ∧ L.Reachable q.1 u t v ∧ L.Reachable t v q.2 w ∧
        L.edist q.1 u q.2 w = L.edist q.1 u t v + L.edist t v q.2 w := by
      by_contra hnot
      have hemp := (L.sfpThroughSet_eq_concat_of_isLatencyPair huw hqp.1 t v).2 hnot
      rw [hemp] at hpq_th
      exact hpq_th
    have hsame := L.unique_latencyPair_through hqp.1 hlp
      hcond_q.2.2.1 hcond_q.2.2.2.1 hcond_sa.2.2.1 hcond_sa.2.2.2.1
    rcases Prod.mk.inj hsame with ⟨h1, h2⟩
    simpa [h1, h2] using hpq_th
  · rintro ⟨hp_sfp, hp_inv⟩
    refine ⟨?_, hp_inv⟩
    change p ∈ L.sfpSet i u j w
    rw [hpart.2.2.2.2.1]
    refine Set.mem_biUnion (x := (s, a)) ?_ hp_sfp
    refine (L.mem_centeredWindowPairs_iff u w s a i j (s, a)).mpr ⟨?_, hi.2, hj.1⟩
    simp [centeredLatencyPairs]

/-! ### Lemma 6 (`lem:contrib:sum`, `eq:sumcontrib`, `main.tex:591-636`) -/

/-- The sequence of starting times `s_{-l-1} = S, s_{-l}, ..., s_{-1}, s_0 = s` (`main.tex:541`). -/
@[expose] public noncomputable def centeredStartSeq (L : LinkStream V) (u w : V) (s a : ℝ) :
    Fin ((L.centeredLeftPairs u w s a).length + 2) → ℝ := fun idx ↦
  let lp := L.centeredLeftPairs u w s a
  if idx.val = 0 then L.contribLeftBound u w s a
  else if hlt : idx.val - 1 < lp.length then (lp[idx.val - 1]'hlt).1
  else s

/-- The sequence of arrival times `a_0 = a, a_1, ..., a_r, a_{r+1} = A` (`main.tex:541`). -/
@[expose] public noncomputable def centeredArrivalSeq (L : LinkStream V) (u w : V) (s a : ℝ) :
    Fin ((L.centeredRightPairs u w s a).length + 2) → ℝ := fun idx ↦
  let rp := L.centeredRightPairs u w s a
  if idx.val = 0 then a
  else if hlt : idx.val - 1 < rp.length then (rp[idx.val - 1]'hlt).2
  else L.contribRightBound u w s a

/-- `centeredStartSeq` at index `0` equals `S = L.contribLeftBound u w s a`. -/
public theorem centeredStartSeq_zero (L : LinkStream V) (u w : V) (s a : ℝ) :
    L.centeredStartSeq u w s a 0 = L.contribLeftBound u w s a := rfl

/-- `centeredStartSeq` at any index with value `0` equals `S`. -/
public theorem centeredStartSeq_of_val_zero (L : LinkStream V) (u w : V) (s a : ℝ)
    {idx : Fin ((L.centeredLeftPairs u w s a).length + 2)} (h0 : idx.val = 0) :
    L.centeredStartSeq u w s a idx = L.contribLeftBound u w s a := by
  simp [centeredStartSeq, h0]

/-- `centeredStartSeq` at an interior index returns the corresponding left-pair start time. -/
public theorem centeredStartSeq_of_pos_lt (L : LinkStream V) (u w : V) (s a : ℝ)
    {idx : Fin ((L.centeredLeftPairs u w s a).length + 2)} (h0 : idx.val ≠ 0)
    (hlt : idx.val - 1 < (L.centeredLeftPairs u w s a).length) :
    L.centeredStartSeq u w s a idx = ((L.centeredLeftPairs u w s a)[idx.val - 1]'hlt).1 := by
  simp [centeredStartSeq, h0, hlt]

/-- `centeredStartSeq` at the final index returns `s`. -/
public theorem centeredStartSeq_of_last (L : LinkStream V) (u w : V) (s a : ℝ)
    {idx : Fin ((L.centeredLeftPairs u w s a).length + 2)} (h0 : idx.val ≠ 0)
    (hle : (L.centeredLeftPairs u w s a).length ≤ idx.val - 1) :
    L.centeredStartSeq u w s a idx = s := by
  simp [centeredStartSeq, h0, not_lt_of_ge hle]

/-- `centeredStartSeq` at `Fin.last` returns `s`. -/
public theorem centeredStartSeq_last (L : LinkStream V) (u w : V) (s a : ℝ) :
    L.centeredStartSeq u w s a (Fin.last ((L.centeredLeftPairs u w s a).length + 1)) = s := by
  simp [centeredStartSeq]

/-- `centeredArrivalSeq` at index `0` equals `a`. -/
public theorem centeredArrivalSeq_zero (L : LinkStream V) (u w : V) (s a : ℝ) :
    L.centeredArrivalSeq u w s a 0 = a := rfl

/-- `centeredArrivalSeq` at any index with value `0` equals `a`. -/
public theorem centeredArrivalSeq_of_val_zero (L : LinkStream V) (u w : V) (s a : ℝ)
    {idx : Fin ((L.centeredRightPairs u w s a).length + 2)} (h0 : idx.val = 0) :
    L.centeredArrivalSeq u w s a idx = a := by
  simp [centeredArrivalSeq, h0]

/-- `centeredArrivalSeq` at an interior index returns the corresponding right-pair arrival time. -/
public theorem centeredArrivalSeq_of_pos_lt (L : LinkStream V) (u w : V) (s a : ℝ)
    {idx : Fin ((L.centeredRightPairs u w s a).length + 2)} (h0 : idx.val ≠ 0)
    (hlt : idx.val - 1 < (L.centeredRightPairs u w s a).length) :
    L.centeredArrivalSeq u w s a idx = ((L.centeredRightPairs u w s a)[idx.val - 1]'hlt).2 := by
  simp [centeredArrivalSeq, h0, hlt]

/-- `centeredArrivalSeq` at the final index returns `A = L.contribRightBound u w s a`. -/
public theorem centeredArrivalSeq_of_last (L : LinkStream V) (u w : V) (s a : ℝ)
    {idx : Fin ((L.centeredRightPairs u w s a).length + 2)} (h0 : idx.val ≠ 0)
    (hle : (L.centeredRightPairs u w s a).length ≤ idx.val - 1) :
    L.centeredArrivalSeq u w s a idx = L.contribRightBound u w s a := by
  simp [centeredArrivalSeq, h0, not_lt_of_ge hle]

/-- `centeredArrivalSeq` at `Fin.last` returns `A = L.contribRightBound u w s a`. -/
public theorem centeredArrivalSeq_last (L : LinkStream V) (u w : V) (s a : ℝ) :
    L.centeredArrivalSeq u w s a (Fin.last ((L.centeredRightPairs u w s a).length + 1)) =
      L.contribRightBound u w s a := by
  simp [centeredArrivalSeq]

/-- `centeredStartSeq` is monotone nondecreasing. -/
public theorem centeredStartSeq_mono (L : LinkStream V) (u w : V) (s a : ℝ)
    (hs : s ∈ L.timeDomain) : Monotone (L.centeredStartSeq u w s a) := by
  have hS_le_s := (L.contribLeftBound_bounds u w s a hs).2
  have hpw := L.centeredLeftPairs_pairwise_strict u w s a
  intro x y hxy
  unfold centeredStartSeq
  by_cases hx0 : x.val = 0
  · simp only [hx0, ↓reduceIte]
    by_cases hy0 : y.val = 0
    · simp only [hy0, ↓reduceIte, le_rfl]
    · simp only [hy0, ↓reduceIte]
      split_ifs with hylt
      · exact ((L.mem_centeredLeftPairs_iff u w s a _).mp (List.getElem_mem hylt)).2.1
      · exact hS_le_s
  · have hy0 : y.val ≠ 0 := by have : x.val ≤ y.val := hxy; omega
    simp only [hx0, hy0, ↓reduceIte]
    split_ifs with hxlt hylt hylt'
    · rcases eq_or_lt_of_le (show x.val - 1 ≤ y.val - 1 by have : x.val ≤ y.val := hxy; omega) with
          heq | hlt
      · simp [heq]
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hpw) _ _ hxlt hylt hlt).1
    · exact le_of_lt ((L.mem_centeredLeftPairs_iff u w s a _).mp (List.getElem_mem hxlt)).2.2.1
    · have : x.val ≤ y.val := hxy; omega
    · exact le_rfl

/-- `centeredArrivalSeq` is monotone nondecreasing. -/
public theorem centeredArrivalSeq_mono (L : LinkStream V) (u w : V) (s a : ℝ)
    (ha : a ∈ L.timeDomain) : Monotone (L.centeredArrivalSeq u w s a) := by
  have ha_le_A := (L.contribRightBound_bounds u w s a ha).1
  have hpw := L.centeredRightPairs_pairwise_strict u w s a
  intro x y hxy
  unfold centeredArrivalSeq
  by_cases hx0 : x.val = 0
  · simp only [hx0, ↓reduceIte]
    by_cases hy0 : y.val = 0
    · simp only [hy0, ↓reduceIte, le_rfl]
    · simp only [hy0, ↓reduceIte]
      split_ifs with hylt
      · exact le_of_lt ((L.mem_centeredRightPairs_iff u w s a _).mp (List.getElem_mem hylt)).2.1
      · exact ha_le_A
  · have hy0 : y.val ≠ 0 := by have : x.val ≤ y.val := hxy; omega
    simp only [hx0, hy0, ↓reduceIte]
    split_ifs with hxlt hylt hylt'
    · rcases eq_or_lt_of_le (show x.val - 1 ≤ y.val - 1 by have : x.val ≤ y.val := hxy; omega) with
          heq | hlt
      · simp [heq]
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hpw) _ _ hxlt hylt hlt).2
    · exact ((L.mem_centeredRightPairs_iff u w s a _).mp (List.getElem_mem hxlt)).2.2.1
    · have : x.val ≤ y.val := hxy; omega
    · exact le_rfl

/-- Partition of `Set.Ioc (f 0) (f n)` into disjoint `Set.Ioc (f k) (f (k + 1))` for any monotone
sequence `f : Fin (n + 1) → ℝ`. -/
private theorem ioc_eq_biUnion_fin {n : ℕ} {f : Fin (n + 1) → ℝ} (hf : Monotone f) :
    Set.Ioc (f 0) (f (Fin.last n)) = ⋃ k : Fin n, Set.Ioc (f k.castSucc) (f k.succ) ∧
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun k : Fin n ↦ Set.Ioc (f k.castSucc) (f k.succ)) := by
  constructor
  · ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · rintro ⟨hlo, hhi⟩
      classical
      let S : Finset (Fin (n + 1)) := Finset.univ.filter fun m ↦ f m < x
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩⟩
      let m := S.max' hSne
      have hm_lt : f m < x := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hm_ne_last : m.val < n := by
        by_contra hge; push Not at hge
        have hml : m = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := m.isLt; omega)
        rw [hml] at hm_lt
        linarith
      let k : Fin n := ⟨m.val, hm_ne_last⟩
      refine ⟨k, hm_lt, ?_⟩
      by_contra hgt; push Not at hgt
      have hmem : k.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hle : k.succ ≤ m := Finset.le_max' S k.succ hmem
      have hle_val : k.succ.val ≤ m.val := hle
      simp only [k, Fin.val_succ] at hle_val
      omega
    · rintro ⟨k, h1, h2⟩
      exact ⟨lt_of_le_of_lt (hf (Fin.zero_le _)) h1, h2.trans (hf (Fin.le_last _))⟩
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : f k₁.succ ≤ f k₂.castSucc := hf (Nat.succ_le_of_lt hlt)
      linarith [hx₁.2, hx₂.1]
    · have hle : f k₂.succ ≤ f k₁.castSucc := hf (Nat.succ_le_of_lt hgt)
      linarith [hx₂.2, hx₁.1]

/-- Partition of `Set.Ico (f 0) (f n)` into disjoint `Set.Ico (f k) (f (k + 1))` for any monotone
sequence `f : Fin (n + 1) → ℝ`. -/
private theorem ico_eq_biUnion_fin {n : ℕ} {f : Fin (n + 1) → ℝ} (hf : Monotone f) :
    Set.Ico (f 0) (f (Fin.last n)) = ⋃ k : Fin n, Set.Ico (f k.castSucc) (f k.succ) ∧
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun k : Fin n ↦ Set.Ico (f k.castSucc) (f k.succ)) := by
  constructor
  · ext x
    simp only [Set.mem_iUnion, Set.mem_Ico]
    constructor
    · rintro ⟨hlo, hhi⟩
      classical
      let S : Finset (Fin (n + 1)) := Finset.univ.filter fun m ↦ f m ≤ x
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩⟩
      let m := S.max' hSne
      have hm_le : f m ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hm_ne_last : m.val < n := by
        by_contra hge; push Not at hge
        have hml : m = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := m.isLt; omega)
        rw [hml] at hm_le
        linarith
      let k : Fin n := ⟨m.val, hm_ne_last⟩
      refine ⟨k, hm_le, ?_⟩
      by_contra hge; push Not at hge
      have hmem : k.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have hle : k.succ ≤ m := Finset.le_max' S k.succ hmem
      have hle_val : k.succ.val ≤ m.val := hle
      simp only [k, Fin.val_succ] at hle_val
      omega
    · rintro ⟨k, h1, h2⟩
      exact ⟨(hf (Fin.zero_le _)).trans h1, lt_of_lt_of_le h2 (hf (Fin.le_last _))⟩
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : f k₁.succ ≤ f k₂.castSucc := hf (Nat.succ_le_of_lt hlt)
      linarith [hx₁.2, hx₂.1]
    · have hle : f k₂.succ ≤ f k₁.castSucc := hf (Nat.succ_le_of_lt hgt)
      linarith [hx₂.2, hx₁.1]

/-- Helper: `Volume.listSum` of a `Nodup` list equals `Volume.finsetSum` of its `toFinset`. -/
private theorem listSum_eq_finsetSum_toFinset {α : Type*} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (f : α → Volume) :
    Volume.listSum (l.map f) = Volume.finsetSum l.toFinset f := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    have ha' : a ∉ rest.toFinset := by simpa using ha
    rw [List.map_cons, Volume.listSum_cons, List.toFinset_cons, Volume.finsetSum_insert ha',
      ih hnd']

/-- Lemma 6 (`lem:contrib:sum`, `eq:sumcontrib`, `main.tex:591-636`): if `(s, a)` is the unique
latency pair from `u` to `w` with `SFP((s, u), (a, w), (t, v)) ≠ ∅`, then the 2D Lebesgue integral
`C_{tv}(u, w)` equals the discrete double sum over consecutive intervals of `centeredStartSeq` and
`centeredArrivalSeq`. -/
public theorem nodePairContribution_eq_sum {L : LinkStream V} {u w : V} {t : ℝ} {v : V}
    {s a : ℝ} (hlp : L.IsLatencyPair u w s a)
    (hthrough : L.sfpThroughVolume s u a w t v ≠ Volume.zero) :
    let lp := L.centeredLeftPairs u w s a
    let rp := L.centeredRightPairs u w s a
    let sSeq := L.centeredStartSeq u w s a
    let aSeq := L.centeredArrivalSeq u w s a
    let leftVol : Fin (lp.length + 1) → Volume := fun k ↦
      Volume.listSum ((lp.drop k.val).map fun q ↦ L.spVolume q.1 u q.2 w)
    let rightVol : Fin (rp.length + 1) → Volume := fun k' ↦
      Volume.listSum ((rp.take k'.val).map fun q ↦ L.spVolume q.1 u q.2 w)
    L.nodePairContribution u w t v =
      ∑ k : Fin (lp.length + 1), ∑ k' : Fin (rp.length + 1),
        (sSeq k.succ - sSeq k.castSucc) * (aSeq k'.succ - aSeq k'.castSucc) *
        (L.sfpThroughVolume s u a w t v).div
          ((leftVol k).add ((rightVol k').add (L.spVolume s u a w))) := by
  classical
  intro lp rp sSeq aSeq leftVol rightVol
  have huw : u ≠ w := by
    intro h; subst h
    apply hthrough
    rw [sfpThroughVolume_eq_pathSetVolume, L.sfpThroughSet_eq_empty_of_eq, pathSetVolume_empty]
  set S := L.contribLeftBound u w s a
  set A := L.contribRightBound u w s a
  let μ : MeasureTheory.Measure (ℝ × ℝ) := MeasureTheory.volume.prod MeasureTheory.volume
  let f : ℝ × ℝ → ℝ := fun z ↦ L.pairContribution u w t v z.1 z.2
  have hS_bd := L.contribLeftBound_bounds u w s a hlp.1
  have hA_bd := L.contribRightBound_bounds u w s a hlp.2.1
  have hsub_dom : Set.Ioc S s ×ˢ Set.Ico a A ⊆ L.timeDomain ×ˢ L.timeDomain := by
    rintro ⟨i, j⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨hS_bd.1.trans (le_of_lt h1), h2.trans hlp.1.2⟩,
      ⟨hlp.2.1.1.trans h3, (le_of_lt h4).trans hA_bd.2⟩⟩
  -- Step 1: reduce integral over `T × T` to `]S, s] × [a, A[`.
  have hred_dom : L.nodePairContribution u w t v =
      ∫ z in Set.Ioc S s ×ˢ Set.Ico a A, f z ∂μ := by
    change ∫ z in L.timeDomain ×ˢ L.timeDomain, f z ∂μ =
      ∫ z in Set.Ioc S s ×ˢ Set.Ico a A, f z ∂μ
    have hdiff_zero : ∀ᵐ z ∂(μ.restrict (L.timeDomain ×ˢ L.timeDomain)),
        z ∉ Set.Ioc S s ×ˢ Set.Ico a A → f z = 0 := by
      have hnull_bd : μ ((Set.Icc S s ×ˢ Set.Icc a A) \ (Set.Ioc S s ×ˢ Set.Ico a A)) = 0 := by
        have hsub : (Set.Icc S s ×ˢ Set.Icc a A) \ (Set.Ioc S s ×ˢ Set.Ico a A) ⊆
            ({S} ×ˢ Set.Icc a A) ∪ (Set.Icc S s ×ˢ {A}) := by
          rintro ⟨i, j⟩ ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hnot⟩
          by_cases hS_eq : i = S
          · left; exact ⟨hS_eq, h3, h4⟩
          · right
            have hA_eq : j = A := by
              by_contra hne
              exact hnot ⟨⟨lt_of_le_of_ne h1 (Ne.symm hS_eq), h2⟩,
                ⟨h3, lt_of_le_of_ne h4 hne⟩⟩
            exact ⟨⟨h1, h2⟩, hA_eq⟩
        refine MeasureTheory.measure_mono_null hsub ?_
        refine MeasureTheory.measure_union_null ?_ ?_
        · rw [MeasureTheory.Measure.prod_prod, Real.volume_singleton, zero_mul]
        · rw [MeasureTheory.Measure.prod_prod, Real.volume_singleton, mul_zero]
      have hae_not_bd : ∀ᵐ z ∂(μ.restrict (L.timeDomain ×ˢ L.timeDomain)),
          z ∉ (Set.Icc S s ×ˢ Set.Icc a A) \ (Set.Ioc S s ×ˢ Set.Ico a A) :=
        MeasureTheory.ae_restrict_of_ae (MeasureTheory.compl_mem_ae_iff.mpr
          (by simpa [compl_compl] using hnull_bd))
      have hae_dom : ∀ᵐ z ∂(μ.restrict (L.timeDomain ×ˢ L.timeDomain)),
          z ∈ L.timeDomain ×ˢ L.timeDomain :=
        MeasureTheory.ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
      filter_upwards [hae_not_bd, hae_dom] with z hnot_bd hdom hnot_box
      by_contra hne
      have hmem_cc := L.mem_contribBounds_of_pairContribution_ne_zero hlp hthrough hdom.1 hdom.2 hne
      exact hnot_bd ⟨hmem_cc, hnot_box⟩
    have hind : ∀ᵐ z ∂(μ.restrict (L.timeDomain ×ˢ L.timeDomain)),
        f z = (Set.Ioc S s ×ˢ Set.Ico a A).indicator f z := by
      filter_upwards [hdiff_zero] with z hz
      by_cases hmem : z ∈ Set.Ioc S s ×ˢ Set.Ico a A
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem, hz hmem]
    rw [MeasureTheory.integral_congr_ae hind,
      MeasureTheory.setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ico),
      Set.inter_eq_right.mpr hsub_dom]
  -- Step 2: partition `]S, s] × [a, A[` into disjoint rectangles `R (k, k')`.
  let R : Fin (lp.length + 1) × Fin (rp.length + 1) → Set (ℝ × ℝ) := fun p ↦
    Set.Ioc (sSeq p.1.castSucc) (sSeq p.1.succ) ×ˢ Set.Ico (aSeq p.2.castSucc) (aSeq p.2.succ)
  have hs0 : sSeq 0 = S := by simp [sSeq, centeredStartSeq, S]
  have hslast : sSeq (Fin.last (lp.length + 1)) = s := by
    simp [sSeq, centeredStartSeq, lp]
  have ha0 : aSeq 0 = a := by simp [aSeq, centeredArrivalSeq]
  have halast : aSeq (Fin.last (rp.length + 1)) = A := by
    simp [aSeq, centeredArrivalSeq, A, rp]
  have hpart_s := ioc_eq_biUnion_fin (L.centeredStartSeq_mono u w s a hlp.1)
  have hpart_a := ico_eq_biUnion_fin (L.centeredArrivalSeq_mono u w s a hlp.2.1)
  have hIoc_eq : Set.Ioc S s =
      ⋃ k : Fin (lp.length + 1), Set.Ioc (sSeq k.castSucc) (sSeq k.succ) := by
    have h := hpart_s.1; rw [show L.centeredStartSeq u w s a 0 = S from hs0,
      show L.centeredStartSeq u w s a (Fin.last (lp.length + 1)) = s from hslast] at h
    exact h
  have hIco_eq : Set.Ico a A =
      ⋃ k' : Fin (rp.length + 1), Set.Ico (aSeq k'.castSucc) (aSeq k'.succ) := by
    have h := hpart_a.1; rw [show L.centeredArrivalSeq u w s a 0 = a from ha0,
      show L.centeredArrivalSeq u w s a (Fin.last (rp.length + 1)) = A from halast] at h
    exact h
  have hbox_union : Set.Ioc S s ×ˢ Set.Ico a A =
      ⋃ p ∈ (Finset.univ : Finset (Fin (lp.length + 1) × Fin (rp.length + 1))), R p := by
    ext ⟨i, j⟩
    simp only [Set.mem_prod, Finset.mem_univ, Set.mem_iUnion, Prod.exists, exists_prop, true_and,
      R]
    rw [hIoc_eq, hIco_eq]
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ ↦ ⟨k, k', hk, hk'⟩,
      fun ⟨k, k', hk, hk'⟩ ↦ ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩⟩
  have hbox_disj :
      ((Finset.univ : Finset (Fin (lp.length + 1) × Fin (rp.length + 1))) : Set _).PairwiseDisjoint
        R := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro ⟨i, j⟩ ⟨hi₁, hj₁⟩ ⟨hi₂, hj₂⟩
    by_cases h1 : p₁.1 = p₂.1
    · have h2 : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext h1 h)
      exact Set.disjoint_left.mp (hpart_a.2 (Finset.mem_univ _) (Finset.mem_univ _) h2) hj₁ hj₂
    · exact Set.disjoint_left.mp (hpart_s.2 (Finset.mem_univ _) (Finset.mem_univ _) h1) hi₁ hi₂
  -- Step 3: `f` is constant on each rectangle `R (k, k')`.
  let c : Fin (lp.length + 1) × Fin (rp.length + 1) → ℝ := fun p ↦
    (L.sfpThroughVolume s u a w t v).div
      ((leftVol p.1).add ((rightVol p.2).add (L.spVolume s u a w)))
  have hf_const : ∀ p, ∀ z ∈ R p, f z = c p := by
    rintro ⟨k, k'⟩ ⟨i, j⟩ ⟨hi, hj⟩
    have hi_box : i ∈ Set.Ioc S s := by
      rw [hIoc_eq]; exact Set.mem_iUnion.mpr ⟨k, hi⟩
    have hj_box : j ∈ Set.Ico a A := by
      rw [hIco_eq]; exact Set.mem_iUnion.mpr ⟨k', hj⟩
    have hpart := L.sfpSet_eq_biUnion_centeredLatencyPairs huw hlp hi_box hj_box
    have hth_eq := L.sfpThroughSet_eq_of_mem_contribBounds huw hlp hthrough hi_box hj_box
    have hreach_ij : L.Reachable i u j w := hlp.2.2.1.mono hi_box.2 hj_box.1
    have hnot_inf : ¬ (L.latency i u j w = 0 ∧ (L.sfpInstTimes i u j w).Infinite) :=
      fun h ↦ h.2 hpart.2.2.1
    change L.pairContribution u w t v i j = c (k, k')
    rw [L.pairContribution_eq_div hreach_ij hnot_inf]
    have hth_vol : L.sfpThroughVolume i u j w t v = L.sfpThroughVolume s u a w t v := by
      rw [sfpThroughVolume_eq_pathSetVolume, sfpThroughVolume_eq_pathSetVolume, hth_eq]
    rw [hth_vol, hpart.2.2.2.2.2]
    let F : Finset (ℝ × ℝ) := L.centeredWindowPairs u w s a i j
    have hF_eq : F = (lp.drop k.val).toFinset ∪ ((rp.take k'.val).toFinset ∪ {(s, a)}) := by
      ext q
      simp only [F, L.mem_centeredWindowPairs_iff, List.mem_toFinset, Finset.mem_union,
        Finset.mem_singleton, centeredLatencyPairs, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨(hqL | rfl) | hqR, hiq, hqj⟩
        · left
          rcases List.getElem_of_mem hqL with ⟨m, hm, rfl⟩
          have hkm : k.val ≤ m := by
            by_contra hlt; push Not at hlt
            have hle_i : (lp[m]'hm).1 ≤ sSeq k.castSucc := by
              have hm' : m < (L.centeredLeftPairs u w s a).length := hm
              have hidx : (⟨m + 1, by omega⟩ :
                  Fin ((L.centeredLeftPairs u w s a).length + 2)) ≤ k.castSucc := by
                change m + 1 ≤ k.val; omega
              have hmono := L.centeredStartSeq_mono u w s a hlp.1 hidx
              have hval : L.centeredStartSeq u w s a ⟨m + 1, by omega⟩ = (lp[m]'hm).1 := by
                simp [centeredStartSeq, lp, hm']
              rwa [hval] at hmono
            linarith [hi.1]
          have hsub_lt : m - k.val < (lp.drop k.val).length := by simp [lp]; omega
          have hget : (lp.drop k.val)[m - k.val]'hsub_lt = lp[m]'hm := by
            simp [Nat.add_sub_of_le hkm]
          rw [← hget]
          exact List.getElem_mem hsub_lt
        · right; right; rfl
        · right; left
          rcases List.getElem_of_mem hqR with ⟨m, hm, rfl⟩
          have hmk' : m < k'.val := by
            by_contra hge; push Not at hge
            have hge_j : aSeq k'.succ ≤ (rp[m]'hm).2 := by
              have hm' : m < (L.centeredRightPairs u w s a).length := hm
              have hidx : k'.succ ≤ (⟨m + 1, by omega⟩ :
                  Fin ((L.centeredRightPairs u w s a).length + 2)) := by
                change k'.val + 1 ≤ m + 1; omega
              have hmono := L.centeredArrivalSeq_mono u w s a hlp.2.1 hidx
              have hval : L.centeredArrivalSeq u w s a ⟨m + 1, by omega⟩ = (rp[m]'hm).2 := by
                simp [centeredArrivalSeq, rp, hm']
              rwa [hval] at hmono
            linarith [hj.2]
          have hsub_lt : m < (rp.take k'.val).length := by simp [rp]; omega
          have hget : (rp.take k'.val)[m]'hsub_lt = rp[m]'hm := by simp
          rw [← hget]
          exact List.getElem_mem hsub_lt
      · rintro (hqL | hqR | rfl)
        · rcases List.getElem_of_mem hqL with ⟨m, hm, rfl⟩
          have hkm : k.val + m < lp.length := by simp at hm; omega
          have hget : (lp.drop k.val)[m]'hm = lp[k.val + m]'hkm := by simp
          rw [hget]
          refine ⟨Or.inl (Or.inl (List.getElem_mem hkm)), ?_,
            (le_of_lt (L.centeredLeftPairs_snd_lt hlp (List.getElem_mem hkm))).trans hj_box.1⟩
          have hge_k : sSeq k.succ ≤ (lp[k.val + m]'hkm).1 := by
            have hkm' : k.val + m < (L.centeredLeftPairs u w s a).length := hkm
            have hidx : k.succ ≤ (⟨k.val + m + 1, by omega⟩ :
                Fin ((L.centeredLeftPairs u w s a).length + 2)) := by
              change k.val + 1 ≤ k.val + m + 1; omega
            have hmono := L.centeredStartSeq_mono u w s a hlp.1 hidx
            have hval : L.centeredStartSeq u w s a ⟨k.val + m + 1, by omega⟩ =
                (lp[k.val + m]'hkm).1 := by
              simp [centeredStartSeq, lp, hkm']
            rwa [hval] at hmono
          exact hi.2.trans hge_k
        · rcases List.getElem_of_mem hqR with ⟨m, hm, rfl⟩
          have hm_r : m < rp.length := by simp at hm; omega
          have hmk' : m < k'.val := by simp at hm; omega
          have hget : (rp.take k'.val)[m]'hm = rp[m]'hm_r := by simp
          rw [hget]
          refine ⟨Or.inr (List.getElem_mem hm_r),
            hi_box.2.trans (le_of_lt (L.centeredRightPairs_fst_gt hlp (List.getElem_mem hm_r))), ?_⟩
          have hle_k' : (rp[m]'hm_r).2 ≤ aSeq k'.castSucc := by
            have hm_r' : m < (L.centeredRightPairs u w s a).length := hm_r
            have hidx : (⟨m + 1, by omega⟩ :
                Fin ((L.centeredRightPairs u w s a).length + 2)) ≤ k'.castSucc := by
              change m + 1 ≤ k'.val; omega
            have hmono := L.centeredArrivalSeq_mono u w s a hlp.2.1 hidx
            have hval : L.centeredArrivalSeq u w s a ⟨m + 1, by omega⟩ = (rp[m]'hm_r).2 := by
              simp [centeredArrivalSeq, rp, hm_r']
            rwa [hval] at hmono
          exact hle_k'.trans hj.1
        · exact ⟨Or.inl (Or.inr rfl), hi_box.2, hj_box.1⟩
    have hnd_lp0 : lp.Nodup :=
      (L.centeredLeftPairs_pairwise_strict u w s a).imp fun h heq ↦ by
        rw [heq] at h; exact lt_irrefl _ h.1
    have hnd_rp0 : rp.Nodup :=
      (L.centeredRightPairs_pairwise_strict u w s a).imp fun h heq ↦ by
        rw [heq] at h; exact lt_irrefl _ h.1
    have hnd_lp : (lp.drop k.val).Nodup := hnd_lp0.drop
    have hnd_rp : (rp.take k'.val).Nodup := hnd_rp0.take
    have hdisj_r_sa : Disjoint (rp.take k'.val).toFinset {(s, a)} := by
      rw [Finset.disjoint_singleton_right, List.mem_toFinset]
      intro hmem
      have hgt := ((L.mem_centeredRightPairs_iff u w s a (s, a)).mp
        (List.mem_of_mem_take hmem)).2.1
      exact lt_irrefl a hgt
    have hdisj_l_rsa :
        Disjoint (lp.drop k.val).toFinset ((rp.take k'.val).toFinset ∪ {(s, a)}) := by
      rw [Finset.disjoint_left]
      intro q hqL hqR
      have hlt_s := ((L.mem_centeredLeftPairs_iff u w s a q).mp (List.mem_of_mem_drop
        (List.mem_toFinset.mp hqL))).2.2.1
      rcases Finset.mem_union.mp hqR with hR | hS
      · have hgt_s := L.centeredRightPairs_fst_gt hlp
          (List.mem_of_mem_take (List.mem_toFinset.mp hR))
        linarith
      · rw [Finset.mem_singleton.mp hS] at hlt_s; exact lt_irrefl s hlt_s
    have hden_eq : Volume.finsetSum F (fun q ↦ L.spVolume q.1 u q.2 w) =
        (leftVol k).add ((rightVol k').add (L.spVolume s u a w)) := by
      rw [hF_eq, Volume.finsetSum_union hdisj_l_rsa, Volume.finsetSum_union hdisj_r_sa,
        Volume.finsetSum_singleton,
        ← listSum_eq_finsetSum_toFinset (lp.drop k.val) hnd_lp (fun q ↦ L.spVolume q.1 u q.2 w),
        ← listSum_eq_finsetSum_toFinset (rp.take k'.val) hnd_rp (fun q ↦ L.spVolume q.1 u q.2 w)]
    change (L.sfpThroughVolume s u a w t v).div
        (Volume.finsetSum F (fun q ↦ L.spVolume q.1 u q.2 w)) =
      (L.sfpThroughVolume s u a w t v).div
        ((leftVol k).add ((rightVol k').add (L.spVolume s u a w)))
    rw [hden_eq]
  -- Step 4: integrate over the finite disjoint union of rectangles.
  have hmeas_R : ∀ p, MeasurableSet (R p) := fun _ ↦ measurableSet_Ioc.prod measurableSet_Ico
  have hfin_R : ∀ p, μ (R p) < ⊤ := fun p ↦ by
    rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioc, Real.volume_Ico]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hint_R : ∀ p, MeasureTheory.IntegrableOn f (R p) μ := fun p ↦ by
    have hconst : MeasureTheory.IntegrableOn (fun _ ↦ c p) (R p) μ :=
      MeasureTheory.integrableOn_const (hs := ne_of_lt (hfin_R p))
    exact hconst.congr_fun (fun z hz ↦ (hf_const p z hz).symm) (hmeas_R p)
  rw [hred_dom, hbox_union,
    MeasureTheory.integral_biUnion_finset Finset.univ (fun p _ ↦ hmeas_R p) hbox_disj
      (fun p _ ↦ hint_R p),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [MeasureTheory.setIntegral_congr_fun (hmeas_R (k, k')) (hf_const (k, k')),
    MeasureTheory.setIntegral_const, smul_eq_mul]
  congr 1
  have hs_le : sSeq k.castSucc ≤ sSeq k.succ :=
    L.centeredStartSeq_mono u w s a hlp.1 (Nat.le_succ k.val)
  have ha_le : aSeq k'.castSucc ≤ aSeq k'.succ :=
    L.centeredArrivalSeq_mono u w s a hlp.2.1 (Nat.le_succ k'.val)
  rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.prod_prod, Real.volume_Ioc,
    Real.volume_Ico, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hs_le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha_le)]

end LinkStream

end Papers.arxiv_2102_06543

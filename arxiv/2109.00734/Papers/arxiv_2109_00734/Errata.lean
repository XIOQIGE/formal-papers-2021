module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masatoshi Osumi, "Ramsey Numbers of
   Trails", arXiv:2109.00734 (v1), https://arxiv.org/abs/2109.00734, DOI:
   https://doi.org/10.1587/transfun.2021DMP0003. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.ClassRamsey
public import PaperLib.Combinatorics.SimpleGraph.EulerianTrails
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2109_00734.LowerBound
public import Papers.arxiv_2109_00734.TrailClass

import Papers.arxiv_2109_00734.Preliminaries

/-!
# Proof-Step Discrepancies and Repaired Deductions

Formal counterexamples and repaired proof-step deductions for the three intermediate proof-step
discrepancies in Masatoshi Osumi, *Ramsey Numbers of Trails* (`arXiv:2109.00734v1`). All main
theorem statements and exact table values of the paper remain true; these results formalize the
exact boundary obstructions in the intermediate proofs together with valid replacements.

## Main declarations

- **Discrepancy 1 (even-$n$ avoidance at $n = 6, k = 9$)**:
  `Papers.arxiv_2109_00734.erratum_one_case_2_2_counterexample`,
  `Papers.arxiv_2109_00734.erratum_one_case_2_2_repaired`.
- **Discrepancy 2 (edge-count bound $2k - 1$ vs. $2k - 2$ at $k = 8, n = 6$)**:
  `Papers.arxiv_2109_00734.erratum_two_edge_bound_counterexample`,
  `Papers.arxiv_2109_00734.erratum_two_theorem_one_deduction_repaired`.
- **Discrepancy 3 (concatenated trail edge/vertex count in Case 3-3-2)**:
  `Papers.arxiv_2109_00734.erratum_three_concatenated_trail_length`,
  `Papers.arxiv_2109_00734.erratum_three_witness_k11`,
  `Papers.arxiv_2109_00734.erratum_three_case_3_3_2_repaired`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.00734v1`):
- `` (Case 2-2, lines 516–523):
  `erratum_one_case_2_2_counterexample`, `erratum_one_case_2_2_repaired`.
- `` (proof for $k \ge 7$, lines 429–441):
  `erratum_two_edge_bound_counterexample`, `erratum_two_theorem_one_deduction_repaired`.
- `` (Case 3-3-2, lines 885–886):
  `erratum_three_concatenated_trail_length`, `erratum_three_witness_k11`,
  `erratum_three_case_3_3_2_repaired`.

## Formalization Notes

1. In Case 2-2 of the avoidance lemma (``), the graph
   $K_n - C_n - \{\{v_i, v_{i + n/2}\}\}$ (`baseEulerianGraph n`) is claimed to be connected and
   Eulerian for all even $n > 5$ with $\binom{n}{2} = 2k - 3$; at $n = 6, k = 9$, it splits into
   two disjoint triangles $C_3 \sqcup C_3$ and has no 5-vertex trail (repaired by restricting
   `baseEulerianGraph n` to $n \ge 8$ and supplying a separate 6-vertex avoidance graph).
2. In the $k \ge 7$ reduction of the lower-bound theorem (``), the avoidance lemma
   is invoked for $K_n$ having at most $2k - 1$ edges, whereas the lemma only covers at most
   $2k - 2$ edges (falsified at $k = 8, n = 6$ because $R(\mathcal{T}_8, \mathcal{T}_8) = 6$;
   repaired because $n = \lceil (1 + \sqrt{16k - 7})/2 \rceil - 1$ satisfies
   $\binom{n}{2} < 2k - 1$, hence $\binom{n}{2} \le 2k - 2$).
3. In Case 3-3-2 of the upper-bound theorem (``), concatenating the length-$2(|U|-4)$
   trail $X$, two bridging edges, the length-$(|W|-1)$ trail $T'$, and one final edge yields
   $2|U| + |W| - 6$ edges and $2|U| + |W| - 5 = k + |U| - 5$ vertices rather than
   $2|U| + |W| - 5$ edges and $k + |U| - 4$ vertices; the repaired vertex count still strictly
   exceeds $k$ for $k \ge 11$ and $|U| > \lfloor k / 2 \rfloor$.
-/

public section

namespace Papers.arxiv_2109_00734

open SimpleGraph

/-! ### 1. Discrepancy 1: Even-`n` Avoidance Construction at `n = 6, k = 9` -/

section DiscrepancyOne

private lemma baseEulerianGraph_six_adj_iff (u v : Fin 6) :
    (baseEulerianGraph 6).Adj u v ↔ u ≠ v ∧ u.val % 2 = v.val % 2 := by
  rw [baseEulerianGraph_of_even (⟨3, rfl⟩ : Even 6), compl_adj, sup_adj,
    cycleGraph_adj, antipodalMatching_adj]
  fin_cases u <;> fin_cases v <;> decide

private lemma baseEulerianGraph_six_reachable_parity {a b : Fin 6}
    (h : (baseEulerianGraph 6).Reachable a b) : a.val % 2 = b.val % 2 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact ((baseEulerianGraph_six_adj_iff _ _).mp hadj).2.trans ih

private lemma baseEulerianGraph_six_walk_edge_parity {a b : Fin 6}
    (p : (baseEulerianGraph 6).Walk a b) :
    ∀ e ∈ p.edges, ∀ x ∈ e, x.val % 2 = a.val % 2 := by
  induction p with
  | nil =>
    intro e he
    simp at he
  | @cons u v w huv q ih =>
    intro e he x hx
    rw [Walk.edges_cons, List.mem_cons] at he
    have huvp : u.val % 2 = v.val % 2 := ((baseEulerianGraph_six_adj_iff u v).mp huv).2
    rcases he with rfl | hq
    · simp only [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact huvp.symm
    · exact (ih e hq x hx).trans huvp.symm

/-- At $n = 6, k = 9$, the hypotheses `Even 6`, `5 < 6`, and
`|E(K_6)| = 2 * 9 - 3` hold, yet `baseEulerianGraph 6` is isomorphic to $C_3 \sqcup C_3$: it is
disconnected, not actively connected, and contains no 5-vertex trail. -/
theorem erratum_one_case_2_2_counterexample :
    Even 6 ∧ 5 < 6 ∧ (⊤ : SimpleGraph (Fin 6)).edgeFinset.card = 2 * 9 - 3 ∧
      ¬ (baseEulerianGraph 6).Connected ∧ ¬ (baseEulerianGraph 6).IsActiveConnected ∧
      ¬ (baseEulerianGraph 6).HasTrailOfVertices 5 := by
  have heven : Even 6 := ⟨3, rfl⟩
  have h56 : 5 < 6 := by decide
  have hedge : (⊤ : SimpleGraph (Fin 6)).edgeFinset.card = 2 * 9 - 3 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  have hnreach : ¬ (baseEulerianGraph 6).Reachable 0 1 := fun h ↦ by
    have hp := baseEulerianGraph_six_reachable_parity h
    revert hp
    decide
  have hnot_conn : ¬ (baseEulerianGraph 6).Connected := fun hc ↦
    hnreach (hc.preconnected 0 1)
  have hnot_act : ¬ (baseEulerianGraph 6).IsActiveConnected := fun ha ↦ by
    have h02 : (baseEulerianGraph 6).Adj 0 2 :=
      (baseEulerianGraph_six_adj_iff 0 2).mpr (by decide)
    have h13 : (baseEulerianGraph 6).Adj 1 3 :=
      (baseEulerianGraph_six_adj_iff 1 3).mpr (by decide)
    have h0_niso : ¬ (baseEulerianGraph 6).IsIsolated 0 :=
      (exists_adj_iff_not_isIsolated (G := baseEulerianGraph 6)).mp ⟨2, h02⟩
    have h1_niso : ¬ (baseEulerianGraph 6).IsIsolated 1 :=
      (exists_adj_iff_not_isIsolated (G := baseEulerianGraph 6)).mp ⟨3, h13⟩
    exact hnreach ((isActiveConnected_iff.mp ha) h0_niso h1_niso)
  have hnot_trail5 : ¬ (baseEulerianGraph 6).HasTrailOfVertices 5 := by
    rw [hasTrailOfVertices_iff]
    rintro ⟨u, v, p, hp, hlen⟩
    classical
    have hplen : p.length = 4 := by
      rw [Walk.length_support] at hlen
      omega
    have hcard_eq : p.edges.toFinset.card = 4 := by
      rw [List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges, hplen]
    have hmod_cases : u.val % 2 = 0 ∨ u.val % 2 = 1 := by omega
    rcases hmod_cases with hu0 | hu1
    · have hsub : p.edges.toFinset ⊆ ({s(0, 2), s(0, 4), s(2, 4)} : Finset (Sym2 (Fin 6))) := by
        intro e he
        rw [List.mem_toFinset] at he
        induction e using Sym2.ind with | _ a b =>
          have ha : a.val % 2 = 0 :=
            (baseEulerianGraph_six_walk_edge_parity p s(a, b) he a (by simp)).trans hu0
          have hb : b.val % 2 = 0 :=
            (baseEulerianGraph_six_walk_edge_parity p s(a, b) he b (by simp)).trans hu0
          have hne : a ≠ b :=
            (baseEulerianGraph 6).ne_of_adj (p.edges_subset_edgeSet he)
          fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
      have hle := Finset.card_le_card hsub
      have h3 : ({s((0 : Fin 6), 2), s(0, 4), s(2, 4)} : Finset (Sym2 (Fin 6))).card = 3 := by
        decide
      omega
    · have hsub : p.edges.toFinset ⊆ ({s(1, 3), s(1, 5), s(3, 5)} : Finset (Sym2 (Fin 6))) := by
        intro e he
        rw [List.mem_toFinset] at he
        induction e using Sym2.ind with | _ a b =>
          have ha : a.val % 2 = 1 :=
            (baseEulerianGraph_six_walk_edge_parity p s(a, b) he a (by simp)).trans hu1
          have hb : b.val % 2 = 1 :=
            (baseEulerianGraph_six_walk_edge_parity p s(a, b) he b (by simp)).trans hu1
          have hne : a ≠ b :=
            (baseEulerianGraph 6).ne_of_adj (p.edges_subset_edgeSet he)
          fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
      have hle := Finset.card_le_card hsub
      have h3 : ({s((1 : Fin 6), 3), s(1, 5), s(3, 5)} : Finset (Sym2 (Fin 6))).card = 3 := by
        decide
      omega
  exact ⟨heven, h56, hedge, hnot_conn, hnot_act, hnot_trail5⟩

/-- Repaired even-$n$ construction: `baseEulerianGraph n` is connected, actively connected, and
even-degree for all even $n \ge 8$, while $n = 6, k = 9$ admits an explicit avoiding 6-vertex
graph. -/
theorem erratum_one_case_2_2_repaired :
    (∀ {n : ℕ}, 8 ≤ n → Even n →
      (baseEulerianGraph n).Connected ∧ (baseEulerianGraph n).IsActiveConnected ∧
        ∀ v : Fin n, Even ((baseEulerianGraph n).degree v)) ∧
      (∃ G : SimpleGraph (Fin 6),
        ¬ SimpleGraph.ClassContains (trailGraphClass 9) G ∧
          ¬ SimpleGraph.ClassContains (trailGraphClass 9) Gᶜ) := by
  refine ⟨fun {n} hn _ ↦ ⟨baseEulerianGraph_connected (by omega),
    baseEulerianGraph_isActiveConnected (by omega), even_baseEulerianGraph_degree (by omega)⟩, ?_⟩
  refine lemma_three_avoid_subgraph (k := 9) (n := 6) (by decide) ?_
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

end DiscrepancyOne

/-! ### 2. Discrepancy 2: Edge-Count Bound `2k - 1` vs. `2k - 2` -/

section DiscrepancyTwo

/-- Counterexample showing that the `2k - 1` edge-count bound stated in the $k \ge 7$ reduction
cannot produce an avoiding graph on $n = 6$ vertices when $k = 8$, because $K_6$ has
`15 = 2 * 8 - 1` edges while every 6-vertex graph or its complement contains an 8-vertex trail. -/
theorem erratum_two_edge_bound_counterexample :
    7 ≤ 8 ∧ (⊤ : SimpleGraph (Fin 6)).edgeFinset.card = 2 * 8 - 1 ∧
      ¬ (∃ G : SimpleGraph (Fin 6),
        ¬ SimpleGraph.ClassContains (trailGraphClass 8) G ∧
          ¬ SimpleGraph.ClassContains (trailGraphClass 8) Gᶜ) := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  · rintro ⟨G, hG, hGc⟩
    rw [classContains_trailGraphClass_iff] at hG hGc
    have hlt := lt_trailRamseyNumber_of_avoid (by decide) (by decide) hG hGc
    rw [Nat.card_fin, trailRamseyNumber_eight_eq_six] at hlt
    omega

/-- Repaired deduction for $k \ge 7$: taking $n = \lceil (1 + \sqrt{16k - 7}) / 2 \rceil - 1$
yields $|E(K_n)| < 2k - 1$, hence $|E(K_n)| \le 2k - 2$, so the avoidance lemma applies and
establishes the lower bound on `trailRamseyNumber k k`. -/
theorem erratum_two_theorem_one_deduction_repaired {k : ℕ} (hk : 7 ≤ k) :
    let n := Nat.ceil ((1 + Real.sqrt (16 * (k : ℝ) - 7)) / 2) - 1
    (⊤ : SimpleGraph (Fin n)).edgeFinset.card ≤ 2 * k - 2 ∧
      Nat.ceil ((1 + Real.sqrt (16 * (k : ℝ) - 7)) / 2) ≤ trailRamseyNumber k k := by
  dsimp only
  set x : ℝ := (1 + Real.sqrt (16 * (k : ℝ) - 7)) / 2
  set N : ℕ := Nat.ceil x
  set n : ℕ := N - 1
  have hkR : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hrad_gt : (10 : ℝ) ^ 2 < 16 * (k : ℝ) - 7 := by linarith
  have hsqrt_gt : (10 : ℝ) < Real.sqrt (16 * (k : ℝ) - 7) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) hrad_gt
  have hx_gt : (5 : ℝ) < x := by
    dsimp only [x]
    linarith
  have hN_gt : (5 : ℝ) < N := hx_gt.trans_le (Nat.le_ceil x)
  have hN_ge6 : 6 ≤ N := by
    have : (5 : ℕ) < N := by exact_mod_cast hN_gt
    omega
  have hn_ge5 : 5 ≤ n := by omega
  have hN_lt : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn_lt : (n : ℝ) < x := by
    have hcast : (n : ℝ) = (N : ℝ) - 1 := by
      dsimp only [n]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hlin : 2 * (n : ℝ) - 1 < Real.sqrt (16 * (k : ℝ) - 7) := by
    dsimp only [x] at hn_lt
    linarith
  have h2n1_nn : 0 ≤ 2 * (n : ℝ) - 1 := by
    have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn_ge5
    linarith
  have hsq_lt : (2 * (n : ℝ) - 1) ^ 2 < 16 * (k : ℝ) - 7 := (Real.lt_sqrt h2n1_nn).mp hlin
  set m : ℕ := (⊤ : SimpleGraph (Fin n)).edgeFinset.card
  have h2m : 2 * m = n * (n - 1) := by
    dsimp only [m]
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have h2mR : (2 : ℝ) * (m : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hcast : ((2 * m : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := congrArg Nat.cast h2m
    push_cast [show 1 ≤ n by omega] at hcast
    exact hcast
  have hm_ltR : (m : ℝ) < 2 * (k : ℝ) - 1 := by nlinarith
  have hm_lt : m < 2 * k - 1 := by
    have hcast : (m : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by
      push_cast [show 1 ≤ 2 * k by omega]
      exact hm_ltR
    exact_mod_cast hcast
  refine ⟨by omega, theorem_one_lower_bound_ge_seven hk⟩

end DiscrepancyTwo

/-! ### 3. Discrepancy 3: Concatenated Trail Length in Case 3-3-2 -/

section DiscrepancyThree

private def witnessGraph11AdjB (a b : Fin 11) : Bool :=
  let u := min a.val b.val
  let v := max a.val b.val
  (u == 0 && 6 <= v) || (u == 5 && 6 <= v) ||
  (u == 3 && (v == 6 || v == 7)) || (u == 4 && (v == 7 || v == 8)) ||
  (u == 6 && v == 7) || (u == 7 && v == 8) || (u == 8 && v == 9) || (u == 9 && v == 10)

private def witnessGraph11 : SimpleGraph (Fin 11) where
  Adj a b := witnessGraph11AdjB a b = true
  symm := ⟨fun _ _ h ↦ by simpa only [witnessGraph11AdjB, min_comm, max_comm] using h⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp [witnessGraph11AdjB] at h⟩

private instance instDecidableRelWitnessGraph11Adj : DecidableRel witnessGraph11.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (witnessGraph11AdjB a b = true))

private lemma witnessGraph11_adj (a b : Fin 11) :
    witnessGraph11.Adj a b ↔ witnessGraph11AdjB a b = true := Iff.rfl

/-- Exact edge-length and vertex-sequence length of the concatenated walk `Y` obtained by
joining a trail `X` of length `2 * (|U| - 4)`, two bridging edges, a trail `T'` of length
`|W| - 1`, and a final edge. -/
theorem erratum_three_concatenated_trail_length {V : Type*} {H : SimpleGraph V}
    {s t u₁ w x ulast : V} {U W : Finset V} (hU : 4 ≤ U.card) (hW : 1 ≤ W.card)
    (X : H.Walk s t) (hX : X.length = 2 * (U.card - 4)) (ht : H.Adj t u₁) (hw : H.Adj u₁ w)
    (T' : H.Walk w x) (hT' : T'.length = W.card - 1) (hx : H.Adj x ulast) :
    let Y : H.Walk s ulast :=
      X.append (SimpleGraph.Walk.cons ht
        (SimpleGraph.Walk.cons hw (T'.append (SimpleGraph.Walk.cons hx SimpleGraph.Walk.nil))))
    Y.length = 2 * U.card + W.card - 6 ∧ Y.support.length = 2 * U.card + W.card - 5 := by
  dsimp only
  have hlen :
      (X.append (Walk.cons ht (Walk.cons hw
        (T'.append (Walk.cons hx Walk.nil))))).length = 2 * U.card + W.card - 6 := by
    simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hX, hT']
    omega
  refine ⟨hlen, ?_⟩
  rw [Walk.length_support, hlen]
  omega

/-- Concrete non-vacuous 11-vertex trail witness with `|U| = 6` and `|W| = 5` showing that the
concatenated walk `Y` is a genuine trail of edge-length `11 ≠ 12` and vertex-sequence length
`12 ≠ 13`. -/
theorem erratum_three_witness_k11 :
    ∃ (H : SimpleGraph (Fin 11)) (s t u₁ w x ulast : Fin 11) (U W : Finset (Fin 11))
      (X : H.Walk s t) (ht : H.Adj t u₁) (hw : H.Adj u₁ w)
      (T' : H.Walk w x) (hx : H.Adj x ulast),
      4 ≤ U.card ∧ 1 ≤ W.card ∧ Disjoint U W ∧ U ∪ W = Finset.univ ∧
      U.card = 6 ∧ W.card = 5 ∧
      X.length = 2 * (U.card - 4) ∧ T'.length = W.card - 1 ∧
      let Y : H.Walk s ulast :=
        X.append (SimpleGraph.Walk.cons ht
          (SimpleGraph.Walk.cons hw (T'.append (SimpleGraph.Walk.cons hx SimpleGraph.Walk.nil))))
      Y.IsTrail ∧ Y.length = 11 ∧ Y.length ≠ 12 ∧
        Y.support.length = 12 ∧ Y.support.length ≠ 13 := by
  let U : Finset (Fin 11) := {0, 1, 2, 3, 4, 5}
  let W : Finset (Fin 11) := {6, 7, 8, 9, 10}
  have h63 : witnessGraph11.Adj 6 3 := by rw [witnessGraph11_adj]; decide
  have h37 : witnessGraph11.Adj 3 7 := by rw [witnessGraph11_adj]; decide
  have h74 : witnessGraph11.Adj 7 4 := by rw [witnessGraph11_adj]; decide
  have h48 : witnessGraph11.Adj 4 8 := by rw [witnessGraph11_adj]; decide
  let X : witnessGraph11.Walk 6 8 :=
    Walk.cons h63 (Walk.cons h37 (Walk.cons h74 (Walk.cons h48 Walk.nil)))
  have ht : witnessGraph11.Adj 8 0 := by rw [witnessGraph11_adj]; decide
  have hw : witnessGraph11.Adj 0 6 := by rw [witnessGraph11_adj]; decide
  have h67 : witnessGraph11.Adj 6 7 := by rw [witnessGraph11_adj]; decide
  have h78 : witnessGraph11.Adj 7 8 := by rw [witnessGraph11_adj]; decide
  have h89 : witnessGraph11.Adj 8 9 := by rw [witnessGraph11_adj]; decide
  have h910 : witnessGraph11.Adj 9 10 := by rw [witnessGraph11_adj]; decide
  let T' : witnessGraph11.Walk 6 10 :=
    Walk.cons h67 (Walk.cons h78 (Walk.cons h89 (Walk.cons h910 Walk.nil)))
  have hx : witnessGraph11.Adj 10 5 := by rw [witnessGraph11_adj]; decide
  let Y : witnessGraph11.Walk 6 5 :=
    X.append (Walk.cons ht (Walk.cons hw (T'.append (Walk.cons hx Walk.nil))))
  have hY_trail : Y.IsTrail := by
    rw [Walk.isTrail_def]
    dsimp only [Y, X, T']
    simp only [Walk.edges_append, Walk.edges_cons, Walk.edges_nil]
    decide
  have hY_len : Y.length = 11 := by
    dsimp only [Y, X, T']
    simp
  have hY_supp : Y.support.length = 12 := by
    rw [Walk.length_support, hY_len]
  have hU_card : U.card = 6 := by decide
  have hW_card : W.card = 5 := by decide
  refine ⟨witnessGraph11, 6, 8, 0, 6, 10, 5, U, W, X, ht, hw, T', hx,
    by omega, by omega, by decide, by decide, hU_card, hW_card,
    by rw [hU_card]; simp [X], by rw [hW_card]; simp [T'],
    hY_trail, hY_len, by rw [hY_len]; decide, hY_supp, by rw [hY_supp]; decide⟩

/-- Arithmetic repair for the concatenated-trail step: for `k ≥ 11` and `u > k / 2` with
`u + w = k`, the repaired vertex count `2 * u + w - 5` still strictly exceeds `k`. -/
theorem erratum_three_case_3_3_2_repaired {k u w : ℕ} (hk : 11 ≤ k) (hu : k / 2 < u)
    (hsum : u + w = k) : k < 2 * u + w - 5 := by
  omega

end DiscrepancyThree

end Papers.arxiv_2109_00734

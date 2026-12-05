module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "Local classical MAX-CUT
   algorithm outperforms $p=2$ QAOA on high-girth regular graphs", arXiv:2101.05513,
   https://arxiv.org/abs/2101.05513, DOI: https://doi.org/10.22331/q-2021-04-20-437. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05513.LocalClassicalDeg2
public import Papers.arxiv_2101_05513.ThresholdAnalysis

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate High-Girth Regular Graph Witnesses (`arXiv:2101.05513`)

This module constructs concrete, non-degenerate finite $D$-regular graphs of girth $> 5$ and
jointly instantiates every main theorem of `arXiv:2101.05513` (`qaoa2_expectedCutFraction_eq`,
`qaoa2_expectedCutFraction_two_le_five_sixths`, `qaoa2_outperforms_qaoa1_on_graph`,
`threshold2_expectedCutFraction_eq`, and `local_classical_outperforms_qaoa2_deg2`):

* The $6$-cycle $C_6$ (`cycle6Graph` on `Fin 6`): $2$-regular, girth $6 > 5$, $6$ edges.
* The Heawood graph (`heawoodGraph` on `Fin 14`, the Levi incidence graph of the Fano plane):
  $3$-regular, girth $6 > 5$, $21$ edges.

## Main definitions

* `Papers.«arxiv-2101.05513».cycle6Graph`: the $6$-cycle $C_6$ on `Fin 6`.
* `Papers.«arxiv-2101.05513».heawoodGraph`: the $14$-vertex $3$-regular Heawood graph.

## Main results

* `Papers.«arxiv-2101.05513».five_lt_egirth_of_no_short_cycles`: general girth-$>5$ criterion
  from absence of $3$-, $4$-, and $5$-cycles.
* `Papers.«arxiv-2101.05513».cycle6Graph_isRegularOfDegree_two`, `cycle6Graph_five_lt_egirth`,
  `cycle6Graph_edgeFinset_nonempty`: graph invariants for $C_6$.
* `Papers.«arxiv-2101.05513».heawoodGraph_isRegularOfDegree_three`,
  `heawoodGraph_five_lt_egirth`, `heawoodGraph_edgeFinset_nonempty`: graph invariants for the
  Heawood graph.
* `Papers.«arxiv-2101.05513».witness_qaoa2_cycle6`, `witness_qaoa2_heawood`,
  `witness_threshold2_cycle6`, `witness_threshold2_heawood`,
  `witness_local_classical_beats_qaoa2_cycle6`: joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2101_05513

open SimpleGraph

section GirthCriterion

/-- General girth-$>5$ criterion: a simple graph with no $3$-cycles, $4$-cycles, or $5$-cycles
satisfies `(5 : ℕ∞) < G.egirth`. -/
theorem five_lt_egirth_of_no_short_cycles {V : Type*} {G : SimpleGraph V}
    (h3 : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (h4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → False)
    (h5 : ∀ a b c d e : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
      a ≠ c → a ≠ d → b ≠ d → b ≠ e → c ≠ e → False) :
    (5 : ℕ∞) < G.egirth := by
  have h6 : (6 : ℕ∞) ≤ G.egirth := by
    rw [SimpleGraph.le_egirth]
    intro u p hp
    have h3le : 3 ≤ p.length := hp.three_le_length
    by_contra hlt
    have hle5 : p.length ≤ 5 := by
      have : (p.length : ℕ∞) < (6 : ℕ∞) := not_le.mp hlt
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hnodup := hp.support_nodup
    cases p with
    | nil => simp at h3le
    | cons h1 p1 =>
      cases p1 with
      | nil => simp at h3le
      | cons h2 p2 =>
        cases p2 with
        | nil => simp at h3le
        | cons h3' p3 =>
          cases p3 with
          | nil =>
            exact h3 _ _ _ h1 h2 h3'
          | cons h4' p4 =>
            cases p4 with
            | nil =>
              simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
                List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
              exact h4 _ _ _ _ h1 h2 h3' h4' (fun h ↦ hnodup.2.1.2 h.symm) hnodup.1.2.1
            | cons h5' p5 =>
              cases p5 with
              | nil =>
                simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
                  List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
                exact h5 _ _ _ _ _ h1 h2 h3' h4' h5'
                  (fun h ↦ hnodup.2.1.2.2 h.symm) (fun h ↦ hnodup.2.2.1.2 h.symm)
                  hnodup.1.2.1 hnodup.1.2.2.1 hnodup.2.1.2.1
              | cons _ _ =>
                simp only [Walk.length_cons] at hle5
                omega
  exact lt_of_lt_of_le (by decide : (5 : ℕ∞) < 6) h6

end GirthCriterion

section Cycle6Witness

private lemma degree_fin_eq_list_count {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    G.degree v = ((List.finRange n).filter (fun w ↦ decide (G.Adj v w))).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : G.neighborFinset v =
      ((List.finRange n).filter (fun w ↦ decide (G.Adj v w))).toFinset := by
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  rw [h, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]

/-- The $6$-cycle $C_6$ on `Fin 6`: a concrete finite $2$-regular graph of girth $6 > 5$. -/
@[expose] def cycle6Graph : SimpleGraph (Fin 6) where
  Adj u v := ((u.val + 1) % 6 == v.val || (v.val + 1) % 6 == u.val) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency for `cycle6Graph`. -/
instance instDecidableRelCycle6Adj : DecidableRel cycle6Graph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (((u.val + 1) % 6 == v.val || (v.val + 1) % 6 == u.val) = true))

/-- `cycle6Graph` is $2$-regular. -/
theorem cycle6Graph_isRegularOfDegree_two : cycle6Graph.IsRegularOfDegree 2 := by
  intro v
  rw [degree_fin_eq_list_count]
  revert v
  decide

/-- `cycle6Graph` has girth $> 5$. -/
theorem cycle6Graph_five_lt_egirth : (5 : ℕ∞) < cycle6Graph.egirth := by
  have hbip : ∀ u v : Fin 6, cycle6Graph.Adj u v → u.val % 2 ≠ v.val % 2 := by decide
  refine five_lt_egirth_of_no_short_cycles ?_ ?_ ?_
  · intro a b c hab hbc hca
    have h1 := hbip a b hab; have h2 := hbip b c hbc; have h3 := hbip c a hca; omega
  · decide
  · intro a b c d e hab hbc hcd hde hea _ _ _ _ _
    have h1 := hbip a b hab; have h2 := hbip b c hbc; have h3 := hbip c d hcd
    have h4 := hbip d e hde; have h5 := hbip e a hea; omega

/-- `cycle6Graph` has a nonempty edge set (`0 ~ 1`). -/
theorem cycle6Graph_edgeFinset_nonempty : cycle6Graph.edgeFinset.Nonempty :=
  ⟨s(0, 1), by simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; decide⟩

/-- Joint non-vacuity witness on $C_6$: QAOA$_2$ expected cut fraction equals
`qaoa2Formula 2` and is bounded above by $5/6$ for all angles. -/
theorem witness_qaoa2_cycle6 (γ₁ β₁ γ₂ β₂ : ℝ) :
    qaoaExpectedCutFraction cycle6Graph (qaoa2Unitary cycle6Graph γ₁ β₁ γ₂ β₂) =
        qaoa2Formula 2 γ₁ β₁ γ₂ β₂ ∧
      (qaoaExpectedCutFraction cycle6Graph (qaoa2Unitary cycle6Graph γ₁ β₁ γ₂ β₂)).re ≤ 5 / 6 :=
  ⟨qaoa2_expectedCutFraction_eq cycle6Graph_isRegularOfDegree_two cycle6Graph_five_lt_egirth
      cycle6Graph_edgeFinset_nonempty γ₁ β₁ γ₂ β₂,
    qaoa2_expectedCutFraction_two_le_five_sixths cycle6Graph_isRegularOfDegree_two
      cycle6Graph_five_lt_egirth cycle6Graph_edgeFinset_nonempty γ₁ β₁ γ₂ β₂⟩

/-- Joint non-vacuity witness on $C_6$: $2$-step threshold algorithm with
$(\tau_1, \tau_2) = (2, 2)$ achieves exact expected cut fraction $13/16 = 1/2 + 5/16$. -/
theorem witness_threshold2_cycle6 :
    thresholdExpectedCutFraction cycle6Graph [2, 2] = 13 / 16 := by
  rw [threshold2_expectedCutFraction_eq cycle6Graph_isRegularOfDegree_two
    cycle6Graph_five_lt_egirth cycle6Graph_edgeFinset_nonempty 2 2,
    threshold2CutFractionFormula_eq_half_add_improvement, threshold2_impr_two]
  norm_num

/-- Joint non-vacuity witness on $C_6$: Marwaha's $2$-step local classical algorithm achieves
expected cut fraction $19463 / 23328$ and strictly outperforms QAOA$_2$ at all angles. -/
theorem witness_local_classical_beats_qaoa2_cycle6 (γ₁ β₁ γ₂ β₂ : ℝ) :
    (qaoaExpectedCutFraction cycle6Graph (qaoa2Unitary cycle6Graph γ₁ β₁ γ₂ β₂)).re <
        linear2ExpectedCutFraction cycle6Graph marwahaDeg2C0 marwahaDeg2C1 marwahaDeg2Alphabet ∧
      linear2ExpectedCutFraction cycle6Graph marwahaDeg2C0 marwahaDeg2C1 marwahaDeg2Alphabet =
        19463 / 23328 :=
  ⟨local_classical_outperforms_qaoa2_deg2 cycle6Graph_isRegularOfDegree_two
      cycle6Graph_five_lt_egirth cycle6Graph_edgeFinset_nonempty γ₁ β₁ γ₂ β₂,
    marwaha_deg2_expectedCutFraction_eq cycle6Graph_isRegularOfDegree_two
      cycle6Graph_five_lt_egirth cycle6Graph_edgeFinset_nonempty⟩

end Cycle6Witness

section HeawoodWitness

/-- Incidence predicate of the Fano plane $\mathrm{PG}(2, 2)$ using $\{0, 1, 3\} \pmod 7$. -/
@[expose] def fanoInc (p l : Nat) : Bool :=
  let s := (p + l) % 7
  s == 0 || s == 1 || s == 3

/-- The $14$-vertex $3$-regular Heawood graph (Levi incidence graph of the Fano plane
$\mathrm{PG}(2, 2)$ using the cyclic difference set $\{0, 1, 3\} \pmod 7$): a concrete finite
$3$-regular graph of girth $6 > 5$. -/
@[expose] def heawoodGraph : SimpleGraph (Fin 14) where
  Adj u v :=
    ((u.val < 7 && 7 ≤ v.val && fanoInc u.val (v.val - 7)) ||
      (7 ≤ u.val && v.val < 7 && fanoInc v.val (u.val - 7))) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency for `heawoodGraph`. -/
instance instDecidableRelHeawoodAdj : DecidableRel heawoodGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable
      (((u.val < 7 && 7 ≤ v.val && fanoInc u.val (v.val - 7)) ||
        (7 ≤ u.val && v.val < 7 && fanoInc v.val (u.val - 7))) = true))

/-- `heawoodGraph` is $3$-regular. -/
theorem heawoodGraph_isRegularOfDegree_three : heawoodGraph.IsRegularOfDegree 3 := by
  intro v
  rw [degree_fin_eq_list_count]
  revert v
  decide

private lemma fano_no_four_cycle :
    ∀ p₁ p₂ l₁ l₂ : Fin 7,
      fanoInc p₁.val l₁.val = true → fanoInc p₁.val l₂.val = true →
      fanoInc p₂.val l₁.val = true → fanoInc p₂.val l₂.val = true →
      p₁ ≠ p₂ → l₁ ≠ l₂ → False := by
  decide

/-- `heawoodGraph` has girth $> 5$. -/
theorem heawoodGraph_five_lt_egirth : (5 : ℕ∞) < heawoodGraph.egirth := by
  have hbip : ∀ u v : Fin 14, heawoodGraph.Adj u v → (u.val < 7 ↔ 7 ≤ v.val) := by decide
  refine five_lt_egirth_of_no_short_cycles ?_ ?_ ?_
  · intro a b c hab hbc hca
    have h1 := hbip a b hab; have h2 := hbip b c hbc; have h3 := hbip c a hca; omega
  · intro a b c d hab hbc hcd hda hac hbd
    have h1 := hbip a b hab; have h2 := hbip b c hbc
    have h3 := hbip c d hcd; have h4 := hbip d a hda
    have hinc : ∀ u v : Fin 14, heawoodGraph.Adj u v → u.val < 7 →
        fanoInc u.val (v.val - 7) = true := by decide
    have hinc' : ∀ u v : Fin 14, heawoodGraph.Adj u v → 7 ≤ u.val →
        fanoInc v.val (u.val - 7) = true := by decide
    by_cases ha : a.val < 7
    · have hb : 7 ≤ b.val := h1.mp ha
      have hc : c.val < 7 := by omega
      have hd : 7 ≤ d.val := by omega
      exact fano_no_four_cycle ⟨a.val, ha⟩ ⟨c.val, hc⟩ ⟨b.val - 7, by omega⟩ ⟨d.val - 7, by omega⟩
        (hinc a b hab ha) (hinc a d hda.symm ha) (hinc c b hbc.symm hc) (hinc c d hcd hc)
        (fun h ↦ hac (Fin.ext (congrArg (fun x : Fin 7 ↦ x.val) h)))
        (fun h ↦ hbd (Fin.ext (by
          have hv := congrArg (fun x : Fin 7 ↦ x.val) h; dsimp at hv; omega)))
    · have ha7 : 7 ≤ a.val := by omega
      have hb : b.val < 7 := by omega
      have hc7 : 7 ≤ c.val := by omega
      have hd : d.val < 7 := by omega
      exact fano_no_four_cycle ⟨b.val, hb⟩ ⟨d.val, hd⟩ ⟨a.val - 7, by omega⟩ ⟨c.val - 7, by omega⟩
        (hinc' a b hab ha7) (hinc' c b hbc.symm hc7) (hinc' a d hda.symm ha7) (hinc' c d hcd hc7)
        (fun h ↦ hbd (Fin.ext (congrArg (fun x : Fin 7 ↦ x.val) h)))
        (fun h ↦ hac (Fin.ext (by
          have hv := congrArg (fun x : Fin 7 ↦ x.val) h; dsimp at hv; omega)))
  · intro a b c d e hab hbc hcd hde hea _ _ _ _ _
    have h1 := hbip a b hab; have h2 := hbip b c hbc; have h3 := hbip c d hcd
    have h4 := hbip d e hde; have h5 := hbip e a hea; omega

/-- `heawoodGraph` has a nonempty edge set (`0 ~ 7`). -/
theorem heawoodGraph_edgeFinset_nonempty : heawoodGraph.edgeFinset.Nonempty :=
  ⟨s(0, 7), by simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; decide⟩

/-- Joint non-vacuity witness on the Heawood graph ($D = 3$, girth $6 > 5$): QAOA$_2$ expected cut
fraction equals `qaoa2Formula 3` and strictly outperforms QAOA$_1$. -/
theorem witness_qaoa2_heawood :
    (∀ γ₁ β₁ γ₂ β₂ : ℝ,
      qaoaExpectedCutFraction heawoodGraph (qaoa2Unitary heawoodGraph γ₁ β₁ γ₂ β₂) =
        qaoa2Formula 3 γ₁ β₁ γ₂ β₂) ∧
    (∃ γ₁ β₁ γ₂ β₂ : ℝ, ∀ γ β : ℝ,
      (qaoaExpectedCutFraction heawoodGraph (qaoa1Unitary heawoodGraph γ β)).re <
        (qaoaExpectedCutFraction heawoodGraph (qaoa2Unitary heawoodGraph γ₁ β₁ γ₂ β₂)).re) :=
  ⟨qaoa2_expectedCutFraction_eq heawoodGraph_isRegularOfDegree_three
      heawoodGraph_five_lt_egirth heawoodGraph_edgeFinset_nonempty,
    qaoa2_outperforms_qaoa1_on_graph (by norm_num) heawoodGraph_isRegularOfDegree_three
      heawoodGraph_five_lt_egirth heawoodGraph_edgeFinset_nonempty⟩

/-- Joint non-vacuity witness on the Heawood graph ($D = 3$, girth $6 > 5$): $2$-step threshold
algorithm with $(\tau_1, \tau_2) = (2, 3)$ achieves exact expected cut fraction
$191 / 256 = 1/2 + 63/256$. -/
theorem witness_threshold2_heawood :
    thresholdExpectedCutFraction heawoodGraph [2, 3] = 191 / 256 := by
  rw [threshold2_expectedCutFraction_eq heawoodGraph_isRegularOfDegree_three
    heawoodGraph_five_lt_egirth heawoodGraph_edgeFinset_nonempty 2 3,
    threshold2CutFractionFormula_eq_half_add_improvement, threshold2_impr_three]
  norm_num

end HeawoodWitness

end Papers.arxiv_2101_05513

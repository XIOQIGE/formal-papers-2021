module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Lee, Samuel McCauley, Shikha
   Singh, Max Stein, "Telescoping Filter: A Practical Adaptive Filter", arXiv:2107.02866,
   https://arxiv.org/abs/2107.02866. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02866.AdaptiveRefutation
public import Papers.arxiv_2107_02866.ArithmeticCoding
public import Papers.arxiv_2107_02866.HashSelectorProb
public import Papers.arxiv_2107_02866.SpaceAnalysis
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses

This module proves unconditional joint-hypothesis non-vacuity witnesses on concrete,
non-degenerate intended-domain instances (`n ≥ 2`, `m ≥ 4` inverse powers of `2`, disjoint
multi-element stored sets `S` and query pools `Q`, repeated queries, genuinely history-dependent
adaptive adversaries, nonuniform arithmetic coding weights, and distinct EAF extensions) for all
main positive theorems and refutation theorems of `Papers.arxiv_2107_02866`.

## Main results

* `Papers.arxiv_2107_02866.witness_nonAdaptive_theorem1`
* `Papers.arxiv_2107_02866.witness_nonAdaptive_cslib_spec`
* `Papers.arxiv_2107_02866.witness_adaptive_card_one`
* `Papers.arxiv_2107_02866.witness_thm_fprate_refuted_conditional`
* `Papers.arxiv_2107_02866.witness_thm_fprate_refuted_unconditional`
* `Papers.arxiv_2107_02866.witness_selector_laws_and_refutations`
* `Papers.arxiv_2107_02866.witness_thm_aqfspace`
* `Papers.arxiv_2107_02866.witness_arithmetic_coding`
-/

public section

namespace Papers.arxiv_2107_02866

open Finset

/-- Intended-domain witness for non-adaptive Theorem 1 (`nonAdaptive_falsePositive_prob_le` and
`queryBool_eq_true_of_mem`) with `n = 2`, `ε = 1/4` (`m = 4`), `K = 4`, `S = {0, 1}`, and a
repeated query sequence `[insert 0, insert 1, query 2, query 2, query 3]`. -/
public theorem witness_nonAdaptive_theorem1 :
    let st := FilterState.empty (Fin 5)
    let ops : List (TafOp (Fin 5)) := [.insert 0, .insert 1, .query 2, .query 2, .query 3]
    (∀ h : HashFn (Fin 5) 2 4 4,
      queryBool h (runOps h st ops) 0 = true ∧ queryBool h (runOps h st ops) 1 = true) ∧
    hashProb {h : HashFn (Fin 5) 2 4 4 | answerAt h st ops 3 = true} ≤ 1 / (4 : ℝ) ∧
    hashProb {h : HashFn (Fin 5) 2 4 4 | answerAt h st ops 4 = true} ≤ 1 / (4 : ℝ) := by
  intro st ops
  have hact3 : activeAfter st.active (ops.take 3) = ({0, 1} : Finset (Fin 5)) := by
    simp only [st, ops, FilterState.active_empty, List.take_succ_cons, List.take_zero,
      activeAfter_cons, activeAfter_nil, stepActive_insert, stepActive_query]
    ext a; simp [or_comm]
  have hact4 : activeAfter st.active (ops.take 4) = ({0, 1} : Finset (Fin 5)) := by
    simp only [st, ops, FilterState.active_empty, List.take_succ_cons, List.take_zero,
      activeAfter_cons, activeAfter_nil, stepActive_insert, stepActive_query]
    ext a; simp [or_comm]
  have hact5 : activeAfter st.active ops = ({0, 1} : Finset (Fin 5)) := by
    simp only [st, ops, FilterState.active_empty, activeAfter_cons, activeAfter_nil,
      stepActive_insert, stepActive_query]
    ext a; simp [or_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hrun_act : (runOps h st ops).active = ({0, 1} : Finset (Fin 5)) := by
      rw [active_runOps, hact5]
    have hsel_lt : ∀ y : Fin 5, (runOps h st ops).selector y < 4 := by
      intro y
      have hstep := selector_runOps_le h (runOps h st [.insert 0, .insert 1])
        [.query 2, .query 2, .query 3] y
      have hsplit : runOps h st ops =
          runOps h (runOps h st [.insert 0, .insert 1]) [.query 2, .query 2, .query 3] := by
        simp [ops, runOps_cons, runOps_nil]
      have h0 : (runOps h st [.insert 0, .insert 1]).selector y = 0 := by
        simp only [runOps_cons, runOps_nil, step_insert]
        by_cases hy1 : y = 1
        · subst hy1
          rw [selector_insertElem_of_notMem _ (by simp [st])]
        · rw [selector_insertElem_of_ne _ hy1]
          by_cases hy0 : y = 0
          · subst hy0; rw [selector_insertElem_of_notMem _ (by simp [st])]
          · rw [selector_insertElem_of_ne _ hy0]; simp [st]
      rw [h0, zero_add] at hstep
      rw [hsplit]
      exact Nat.lt_succ_of_le (by simpa using hstep)
    exact ⟨queryBool_eq_true_of_mem h _ (by rw [hrun_act]; simp) (hsel_lt 0),
      queryBool_eq_true_of_mem h _ (by rw [hrun_act]; simp) (hsel_lt 1)⟩
  · exact nonAdaptive_falsePositive_prob_le (U := Fin 5) (n := 2) (m := 4) (K := 4)
      st ops 3 (x := 2) rfl (by rw [hact3]; decide) (by rw [hact3]; decide)
  · exact nonAdaptive_falsePositive_prob_le (U := Fin 5) (n := 2) (m := 4) (K := 4)
      st ops 4 (x := 3) rfl (by rw [hact4]; decide) (by rw [hact4]; decide)

/-- Intended-domain witness for the `Cslib.DataStructure.ApproximateMembership.spec` contract
(`nonAdaptive_satisfies_cslib_spec`) with `U = 5`, `n = 2`, `m = 4`, `K = 6`. -/
public theorem witness_nonAdaptive_cslib_spec :
    let ops : List (Cslib.DataStructure.ApproximateMembership.Op 5) :=
      [.insert 0, .insert 1, .query 2, .query 0, .query 3]
    (Cslib.DataStructure.ApproximateMembership.spec 5 2 ((4 : ENNReal)⁻¹)).Contract ops
      ((uniformHashLaw (Fin 5) 2 4 6).map fun h ↦
        runCslibTranscript h (FilterState.empty (Fin 5)) ops) := by
  intro ops
  refine nonAdaptive_satisfies_cslib_spec (U := 5) (n := 2) (m := 4) (K := 6) ops ?_ ?_ (by decide)
  · simp only [ops, Cslib.DataStructure.ApproximateMembership.ValidOpSeq,
      Cslib.DataStructure.ApproximateMembership.validOpSeqFrom_cons,
      Cslib.DataStructure.ApproximateMembership.validOpSeqFrom_nil,
      Cslib.DataStructure.ApproximateMembership.stepSet_insert,
      Cslib.DataStructure.ApproximateMembership.stepSet_query,
      Cslib.DataStructure.ApproximateMembership.ValidOp]
    decide
  · intro u hu
    simp only [ops, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hu

/-- Intended-domain witness for the exact boundary `n = 1` adaptive theorem
(`adaptive_falsePositive_prob_le_of_card_one`) with a genuinely history-dependent adversary. -/
public theorem witness_adaptive_card_one :
    let st := FilterState.ofSet ({0} : Finset (Fin 4))
    let adv : AdaptiveAdversary (Fin 4) :=
      ⟨fun hist ↦ if true ∈ hist then 2 else 1⟩
    hashProb {h : HashFn (Fin 4) 1 4 4 | adaptiveAnswerAt h st adv 2 = true} ≤ 1 / (4 : ℝ) := by
  intro st adv
  refine adaptive_falsePositive_prob_le_of_card_one (U := Fin 4) (m := 4) (K := 4)
    st adv 2 (by simp [st]) ?_
  intro hist
  dsimp only [adv, st]
  rw [FilterState.active_ofSet]
  split_ifs <;> decide

/-- Intended-domain standing-hypothesis witness for the universal conditional Theorem 1 refutation
(`thm_fprate_refuted_conditional`) at `n = 2 = 2^1`, `ε = 1/4 = 2⁻² < 1/2`, `K = 2`. -/
public theorem witness_thm_fprate_refuted_conditional :
    let S : Finset (Fin 3) := {0, 1}
    let st₀ := FilterState.ofSet S
    let FP₀ : Set (HashFn (Fin 3) 2 4 2) := {h | queryBool h st₀ 2 = true}
    let FP₁ : Set (HashFn (Fin 3) 2 4 2) := {h | queryBool h (adapt h st₀ 2) 2 = true}
    S.card = 2 ∧ (2 : Fin 3) ∉ S ∧
    0 < hashProb FP₀ ∧ (1 / (4 : ℝ)) * hashProb FP₀ < hashProb (FP₀ ∩ FP₁) := by
  intro S st₀ FP₀ FP₁
  have hS : S.card = 2 := by decide
  have hx : (2 : Fin 3) ∉ S := by decide
  have href := thm_fprate_refuted_conditional (U := Fin 3) (n := 2) (m := 4) (K := 2)
    (by omega) (by omega) (by omega) S hS hx
  exact ⟨hS, hx, href.1, href.2⟩

/-- Standing-hypothesis witness for the unconditional fixed-step Theorem 1 refutation
(`thm_fprate_refuted_unconditional_eps_quarter`) at `n = 2 = 2^1`, `ε = 1/4 = 2⁻² < 1/2`:
verifies `|S| = n`, `ε < 1/2`, every query of `firstFPAdversary` lies outside `S`, no selector
overflow occurs before step 4 (`selector ≤ 3 < K = 4`), and the step-4 false-positive rate
strictly exceeds `1/4`. -/
public theorem witness_thm_fprate_refuted_unconditional :
    let S : Finset (Fin 6) := {0, 1}
    let st := FilterState.ofSet S
    S.card = 2 ∧
    (1 / (4 : ℝ) < 1 / 2) ∧
    (∀ hist, firstFPAdversary.choose hist ∉ S) ∧
    (∀ h : HashFn (Fin 6) 2 4 4, ∀ y : Fin 6,
      (runAdaptive h st firstFPAdversary 3).1.selector y < 4) ∧
    (1 / 4 : ℝ) <
      hashProb {h : HashFn (Fin 6) 2 4 4 | adaptiveAnswerAt h st firstFPAdversary 3 = true} := by
  intro S st
  refine ⟨by decide, by norm_num, ?_, ?_, thm_fprate_refuted_unconditional_eps_quarter.2⟩
  · intro hist
    exact firstFPAdversary_choose_notMem_pair hist
  · intro h y
    have hle := selector_runAdaptive_le h st firstFPAdversary 3 y
    have h0 : st.selector y = 0 := FilterState.selector_ofSet S y
    rw [h0, zero_add] at hle
    omega

/-- Intended-domain standing-hypothesis witness for the positive `k = 0` / round-robin laws
(`selector_eq_zero_prob`, `selector_eq_zero_prob_lt_exp`, `selector_eq_prob_of_rounds`) and
refutations of Lemma 2 and Corollary 3 (`lem_hashprob_and_cor_refuted_concrete`,
`lem_hashprob_and_cor_refuted_asymptotic`) at `n = 2`, `ε = 1/8 = 2⁻³ < 1/2`,
`c = 2 < 7 = 1/ε - 1`. -/
public theorem witness_selector_laws_and_refutations :
    let S : Finset (Fin 6) := {0, 1}
    let Q : Finset (Fin 6) := {2, 3, 4, 5}
    let st₀ := FilterState.ofSet S
    let qs : List (Fin 6) := [2, 3, 4, 5]
    S.card = 2 ∧ Q.card = 4 ∧ Disjoint S Q ∧
    ((Q.card : ℝ) / 2 < (8 : ℝ) - 1) ∧
    hashProb {h : HashFn (Fin 6) 2 8 4 | (runQueries h st₀ qs).selector 0 = 0} =
      (1 - 1 / ((2 : ℝ) * 8)) ^ 4 ∧
    hashProb {h : HashFn (Fin 6) 2 8 4 | (runQueries h st₀ qs).selector 0 = 0} <
      Real.exp (-(((4 : ℝ) / 2) * (1 / 8))) ∧
    cor3Bound 2 8 4 3 <
      hashProb {h : HashFn (Fin 6) 2 8 4 |
        (runQueries h st₀ (repeatList qs 4)).selector 0 = 3} ∧
    lemma2Bound 2 8 4 3 <
      hashProb {h : HashFn (Fin 6) 2 8 4 |
        (runQueries h st₀ (repeatList qs 4)).selector 0 = 3} ∧
    (∃ k ≥ 1,
      cor3Bound 2 8 4 k <
        hashProb {h : HashFn (Fin 6) 2 8 (k + 1) |
          (runQueries h st₀ (repeatList qs (k + 1))).selector 0 = k} ∧
      lemma2Bound 2 8 4 k <
        hashProb {h : HashFn (Fin 6) 2 8 (k + 1) |
          (runQueries h st₀ (repeatList qs (k + 1))).selector 0 = k}) := by
  intro S Q st₀ qs
  have hS : S.card = 2 := by decide
  have hQ : Q.card = 4 := by decide
  have hdisj : Disjoint S Q := by decide
  have hnot : ∀ x ∈ Q, x ∉ st₀.active := fun x hx ↦ by
    rw [FilterState.active_ofSet]
    exact Finset.disjoint_right.1 hdisj hx
  have hmem : ∀ x : Fin 6, x ∈ qs ↔ x ∈ Q := fun x ↦ by simp [qs, Q]
  have hy0 : (0 : Fin 6) ∈ st₀.active := by simp [st₀, S]
  have hsel0 : st₀.selector 0 = 0 := FilterState.selector_ofSet S 0
  have hz := selector_eq_zero_prob (U := Fin 6) (n := 2) (m := 8) (K := 4)
    st₀ qs Q 0 hy0 hsel0 hnot hmem (by omega)
  have hze := selector_eq_zero_prob_lt_exp (U := Fin 6) (n := 2) (m := 8) (K := 4)
    st₀ qs Q 0 hy0 hsel0 hnot hmem (by omega) (by rw [hQ]; omega)
  have hasymp := lem_hashprob_and_cor_refuted_asymptotic (U := Fin 6) (n := 2) (m := 8)
    (by omega) st₀ qs Q 0 hy0 hsel0 hnot hmem (by rw [hQ]; omega)
  rw [hQ] at hz hze hasymp
  exact ⟨hS, hQ, hdisj, by norm_num [hQ], hz, hze,
    lem_hashprob_and_cor_refuted_concrete.1, lem_hashprob_and_cor_refuted_concrete.2, hasymp⟩

/-- Intended-domain tight witness for Theorem 4 (`thm_aqfspace_nonAdaptive` and
`thm_aqfspace_entropy_bound_adaptive`) at `n = 4`, `ε = 1/4 = 2⁻² < 1/2` (`m = 4`), `b = 2`,
`S = {0, 1, 2, 3}`, `Q = {4, 5, 6, 7}` (`#Q = 4 = n / (b · √ε)`, exact boundary tightness),
repeated non-adaptive query list `[4, 5, 4, 6]`, and an adaptive adversary querying in `Q`. -/
public theorem witness_thm_aqfspace :
    let S : Finset (Fin 8) := {0, 1, 2, 3}
    let Q : Finset (Fin 8) := {4, 5, 6, 7}
    let st := FilterState.ofSet S
    let qs : List (Fin 8) := [4, 5, 4, 6]
    let ops := qs.map TafOp.query
    let adv : AdaptiveAdversary (Fin 8) := ⟨fun hist ↦ if true ∈ hist then 5 else 4⟩
    S.card = 4 ∧ Q.card = 4 ∧ Disjoint S Q ∧
    (∀ h : HashFn (Fin 8) 4 4 5, ∀ y ∈ S, queryBool h (runOps h st ops) y = true) ∧
    (∀ i, i < qs.length →
      hashProb {h : HashFn (Fin 8) 4 4 5 | answerAt h st ops i = true} ≤ 1 / (4 : ℝ)) ∧
    (∀ y ∈ S,
      Cslib.Probability.PMF.entropy
          (hashNatLaw (U := Fin 8) (n := 4) (m := 4) (K := 5)
            fun h ↦ (runOps h st ops).selector y) ≤
        1 / Real.exp 1 + 2 / ((2 : ℝ) - 1) ^ 2) ∧
    (∀ y ∈ S,
      Cslib.Probability.PMF.entropy
          (hashNatLaw (U := Fin 8) (n := 4) (m := 4) (K := 5)
            fun h ↦ (runAdaptive h st adv 6).1.selector y) ≤
        1 / Real.exp 1 + 2 / ((2 : ℝ) - 1) ^ 2) := by
  intro S Q st qs ops adv
  have hS : S.card = 4 := by decide
  have hQ : Q.card = 4 := by decide
  have hdisj : Disjoint S Q := by decide
  have hsqrt : Real.sqrt (1 / (4 : ℝ)) = 1 / 2 := by
    rw [show (1 / (4 : ℝ)) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hQ_card : (Q.card : ℝ) ≤ (4 : ℝ) / ((2 : ℝ) * Real.sqrt (1 / (4 : ℝ))) := by
    rw [hQ, hsqrt]; norm_num
  have hna := thm_aqfspace_nonAdaptive (U := Fin 8) (n := 4) (m := 4) (K := 5)
    (by omega) S Q (by omega) hdisj qs
    (by intro x hx; simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide)
    (by decide) (b := 2) (by norm_num) hQ_card
  refine ⟨hS, hQ, hdisj, hna.1, hna.2.1, hna.2.2, ?_⟩
  intro y hy
  refine thm_aqfspace_entropy_bound_adaptive (U := Fin 8) (n := 4) (m := 4) (K := 5)
    (by omega) st adv Q 6 y (Finset.disjoint_left.1 hdisj hy)
    (FilterState.selector_ofSet S y) ?_ (b := 2) (by norm_num) hQ_card
  intro hist
  dsimp only [adv]
  split_ifs <;> decide

/-- Intended-domain witness for Appendix C arithmetic coding theorems (`bitShiftFloorMul_eq`,
`arithEncodeInterval_width`, `arithEncodeInterval_subset_unit`, `arithEncodeInterval_disjoint`,
`arithEncodeMidpoint_injective`, `arithEncodeInterval_negLog2_width`, `eafSubinterval_in_range`,
`eafSubinterval_disjoint`). -/
public theorem witness_arithmetic_coding :
    let w : Fin 3 → ℝ := fun a ↦ if a = 0 then 1 / 2 else if a = 1 then 1 / 3 else 1 / 6
    bitShiftFloorMul 13 3 = 11 ∧
    (arithEncodeInterval w [0, 1]).2 - (arithEncodeInterval w [0, 1]).1 = 1 / 6 ∧
    (0 ≤ (arithEncodeInterval w [0, 1]).1 ∧ (arithEncodeInterval w [0, 1]).2 ≤ 1) ∧
    arithMidpoint (arithEncodeInterval w [0, 1]) ≠
      arithMidpoint (arithEncodeInterval w [0, 2]) ∧
    -Real.logb 2 ((arithEncodeInterval w [0, 1]).2 - (arithEncodeInterval w [0, 1]).1) =
      ([0, 1].map fun a ↦ -Real.logb 2 (w a)).sum ∧
    (0 + 1 * (1 / 2 : ℝ) ≤ (eafSubinterval 0 1 (1 / 2) 1 0).1 ∧
      (eafSubinterval 0 1 (1 / 2) 1 0).2 ≤ 0 + 1) ∧
    ((eafSubinterval 0 1 (1 / 2) 1 0).2 ≤ (eafSubinterval 0 1 (1 / 2) 2 3).1 ∨
      (eafSubinterval 0 1 (1 / 2) 2 3).2 ≤ (eafSubinterval 0 1 (1 / 2) 1 0).1) := by
  intro w
  have hw_pos : ∀ a : Fin 3, 0 < w a := fun a ↦ by
    match a with
    | ⟨0, _⟩ => norm_num [w]
    | ⟨1, _⟩ => norm_num [w]
    | ⟨2, _⟩ => norm_num [w]
  have hw_nn : ∀ a : Fin 3, 0 ≤ w a := fun a ↦ le_of_lt (hw_pos a)
  have hsum : ∑ a : Fin 3, w a = 1 := by
    rw [Fin.sum_univ_three]; norm_num [w]
  have hsub := arithEncodeInterval_subset_unit hw_nn hsum [0, 1]
  have hrange := eafSubinterval_in_range (L := 0) (r := 1) (p₀ := 1 / 2)
    (by norm_num) (by norm_num) (ℓ := 1) (x := 0) (by omega) (by norm_num)
  refine ⟨?_, ?_, ⟨hsub.1, hsub.2.2⟩, ?_, arithEncodeInterval_negLog2_width hw_pos [0, 1],
    ⟨hrange.1, hrange.2.2⟩, ?_⟩
  · rw [bitShiftFloorMul_eq]; norm_num
  · rw [arithEncodeInterval_width]; norm_num [w]
  · intro heq
    have hmsg := arithEncodeMidpoint_injective hw_pos hsum (msg₁ := [0, 1]) (msg₂ := [0, 2])
      rfl heq
    exact (by decide : ([0, 1] : List (Fin 3)) ≠ [0, 2]) hmsg
  · exact eafSubinterval_disjoint (L := 0) (r := 1) (p₀ := 1 / 2)
      (by norm_num) (by norm_num) (ℓ₁ := 1) (x₁ := 0) (ℓ₂ := 2) (x₂ := 3)
      (by omega) (by norm_num) (by omega) (by norm_num) (by decide)

end Papers.arxiv_2107_02866

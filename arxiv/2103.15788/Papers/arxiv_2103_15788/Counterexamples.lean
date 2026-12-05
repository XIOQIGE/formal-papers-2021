module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kübra Tanınmış, Markus Sinnl, "A branch-and-cut algorithm for submodular interdiction games",
arXiv:2103.15788, https://arxiv.org/abs/2103.15788 (DOI: 10.1287/ijoc.2022.1196). Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2103_15788.Applications
public import Papers.arxiv_2103_15788.Dominance

import Mathlib.Tactic.Linarith

/-!
# Hypothesis-Sharpness Counterexamples and Non-Dominance Witnesses

This module formalizes concrete finite interdiction instances witnessing the hypothesis
requirements and non-dominance remarks across Sections 3 and 4 of Tanınmış and Sinnl
(arXiv:2103.15788):

* **Literal lower-inclusion bound in Theorem 3 (``)**:
  `counterexample_theorem3_literal_cond_ii` constructs a 3-item, 5-customer WMCIG instance
  (`erratum1Covers`, `erratum1Profit`) satisfying all standing hypotheses, condition `(i)`,
  literal condition `(ii)`, and strictly positive lifting coefficient (`2 > 0`), yet violating the
  lifted cut at `x = ![0, 1, 0]`.
* **Negative lifting coefficient and loss of dominance in Remark 1 (``)**:
  `remark1_negative_lifting_coeff_and_nondominance` constructs a 4-item, 1-target BIIG instance
  (`remark1Targets`, `remark1Prob`, `remark1Obj`) satisfying all standing hypotheses, knapsack
  feasibility, condition `(i)`, `LiftingExchangeCond`, and strict quality improvement under each
  single-pair replacement `a_k ↦ b_k`, yet having a strictly negative second lifting coefficient
  (`-1 / 100 < 0`) and failing to dominate the improved cut at `x = ![0, 0, 1, 0]`.
* **Submodularity and normalization in Proposition 3 (``)**:
  `counterexample_prop3_without_submodularity` and `counterexample_prop3_without_normalization`
  show that neither submodularity nor `z ∅ = 0` can be omitted from the coverage-dominance
  criterion.
* **Modularity case in Theorem 6 (``)**:
  `counterexample_theorem6_modular` constructs a 2-facility, 2-customer WMCIG instance
  (`erratum3Covers`, `erratum3Profit`) with maximal follower solution `{0, 1}` and proper subset
  `{0}` where `{1}` is leader-interdictable, yet the basic SIC for `{0, 1}` dominates that for
  `{0}` over all leader-feasible strategies.
* **Arbitrary-ordering non-dominance after Theorem 7 (``)**:
  `improvedSIC_arbitrary_ordering_not_dominates` constructs a 2-facility, 3-customer WMCIG instance
  (`arbitraryOrderCovers`, `arbitraryOrderProfit`, `arbitraryOrderObj`) with maximal follower
  solution `σ = ![0, 1]` and subset ordering `σ' = ![1]`, where neither improved cut dominates the
  other across leader-feasible strategies (`x₁ = ![0, 0]` vs. `x₂ = ![1, 0]`).
* **Three-cycle elimination in Theorem 5 (``)**:
  `counterexample_theorem5_three_cycle` constructs a 3-item symmetric WMCIG instance where a
  directed 3-cycle of valid dominance inequalities contains no 2-cycles yet eliminates every
  optimal leader solution.

## Main declarations

* `Papers.arxiv_2103_15788.erratum1Covers`,
  `Papers.arxiv_2103_15788.erratum1Profit`,
  `Papers.arxiv_2103_15788.counterexample_theorem3_literal_cond_ii`: Theorem 3 literal condition
  `(ii)` counterexample.
* `Papers.arxiv_2103_15788.remark1Targets`,
  `Papers.arxiv_2103_15788.remark1Prob`,
  `Papers.arxiv_2103_15788.remark1Obj`,
  `Papers.arxiv_2103_15788.remark1_negative_lifting_coeff_and_nondominance`: Remark 1 negative
  lifting coefficient and non-dominance witness.
* `Papers.arxiv_2103_15788.counterexample_prop3_without_submodularity`,
  `Papers.arxiv_2103_15788.counterexample_prop3_without_normalization`: Proposition 3
  hypothesis-sharpness counterexamples.
* `Papers.arxiv_2103_15788.erratum3Covers`,
  `Papers.arxiv_2103_15788.erratum3Profit`,
  `Papers.arxiv_2103_15788.counterexample_theorem6_modular`: Theorem 6 modular basic-SIC
  dominance counterexample.
* `Papers.arxiv_2103_15788.arbitraryOrderCovers`,
  `Papers.arxiv_2103_15788.arbitraryOrderProfit`,
  `Papers.arxiv_2103_15788.arbitraryOrderObj`,
  `Papers.arxiv_2103_15788.improvedSIC_arbitrary_ordering_not_dominates`: arbitrary-ordering
  non-dominance witness after Theorem 7.
* `Papers.arxiv_2103_15788.counterexample_theorem5_three_cycle`: Theorem 5 directed 3-cycle
  counterexample.

## Source correspondence

Formalizes the sharpness counterexamples and non-dominance remarks in Sections 3 and 4 of
Tanınmış and Sinnl (arXiv:2103.15788):

* `` (condition `(ii)`): `erratum1Covers`, `erratum1Profit`,
  `counterexample_theorem3_literal_cond_ii`.
* ``: `remark1Targets`, `remark1Prob`, `remark1Obj`,
  `remark1_negative_lifting_coeff_and_nondominance`.
* ``: `counterexample_prop3_without_submodularity`,
  `counterexample_prop3_without_normalization`.
* ``: `erratum3Covers`, `erratum3Profit`, `counterexample_theorem6_modular`.
* Section 4.2 remark after ``: `arbitraryOrderCovers`,
  `arbitraryOrderProfit`, `arbitraryOrderObj`, `improvedSIC_arbitrary_ordering_not_dominates`.
* ``: `counterexample_theorem5_three_cycle`.

## Formalization Notes

* **Theorem 3 (``)**: The compiled statement quantifies condition `(ii)` over
  `U` with `(S \ A) ∪ {a_k} ⊆ U ⊆ (S ∪ B) \ {b_k}`, which collapses to `U = S` when `K = 1`
  (`counterexample_theorem3_literal_cond_ii`).
* **Proposition 3 (``)**: The compiled statement repeats monotonicity
  without stating submodularity (`counterexample_prop3_without_submodularity`) and uses `z ∅ = 0`
  implicitly (`counterexample_prop3_without_normalization`).
* **Theorem 6 (``)**: The basic SIC for a maximal follower solution `S`
  dominates that for `S' ⊂ S` whenever `z` is modular across `S \ S'`
  (`counterexample_theorem6_modular`).
* **Theorem 5 (``)**: Ruling out only 2-cycles when adding multiple
  item-dominance inequalities permits a directed 3-cycle that eliminates all optimal leader
  solutions (`counterexample_theorem5_three_cycle`).
-/

public section

namespace Papers.arxiv_2103_15788

/-! ### Theorem 3 literal condition (ii) counterexample -/

section Theorem3Counterexample

/-- Facility-to-customer coverage map for the Theorem 3 literal condition `(ii)` counterexample. -/
def erratum1Covers : Fin 3 → Finset (Fin 5) :=
  ![({2, 3, 4} : Finset (Fin 5)), {0, 4}, {1, 2, 3}]

/-- Definitional formula for `erratum1Covers`. -/
theorem erratum1Covers_def :
    erratum1Covers = ![({2, 3, 4} : Finset (Fin 5)), {0, 4}, {1, 2, 3}] := by rfl

/-- Customer profits for the Theorem 3 literal condition `(ii)` counterexample. -/
def erratum1Profit : Fin 5 → ℝ :=
  ![10, 2, 6, 1, 1]

/-- Definitional formula for `erratum1Profit`. -/
theorem erratum1Profit_def : erratum1Profit = ![10, 2, 6, 1, 1] := by rfl

private lemma erratum1Obj_eval (S : Finset (Fin 3)) :
    wmcigObj erratum1Covers erratum1Profit S =
      (if (1 : Fin 3) ∈ S then 10 else 0) +
        (if (2 : Fin 3) ∈ S then 2 else 0) +
        (if (0 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S then 6 else 0) +
        (if (0 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S then 1 else 0) +
        (if (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S then 1 else 0) := by
  rw [wmcigObj_def, ← Finset.univ_inter (wmcigCovered erratum1Covers S),
    ← Finset.sum_ite_mem, Fin.sum_univ_five]
  have h0 : (0 : Fin 5) ∈ wmcigCovered erratum1Covers S ↔ (1 : Fin 3) ∈ S := by
    rw [mem_wmcigCovered_iff]
    constructor
    · rintro ⟨i, hiS, hi0⟩
      fin_cases i <;> simp_all [erratum1Covers_def]
    · intro h
      exact ⟨1, h, by simp [erratum1Covers_def]⟩
  have h1 : (1 : Fin 5) ∈ wmcigCovered erratum1Covers S ↔ (2 : Fin 3) ∈ S := by
    rw [mem_wmcigCovered_iff]
    constructor
    · rintro ⟨i, hiS, hi1⟩
      fin_cases i <;> simp_all [erratum1Covers_def]
    · intro h
      exact ⟨2, h, by simp [erratum1Covers_def]⟩
  have h2 : (2 : Fin 5) ∈ wmcigCovered erratum1Covers S ↔
      (0 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S := by
    rw [mem_wmcigCovered_iff]
    constructor
    · rintro ⟨i, hiS, hi2⟩
      fin_cases i <;> simp_all [erratum1Covers_def]
    · rintro (h | h) <;> exact ⟨_, h, by simp [erratum1Covers_def]⟩
  have h3 : (3 : Fin 5) ∈ wmcigCovered erratum1Covers S ↔
      (0 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S := by
    rw [mem_wmcigCovered_iff]
    constructor
    · rintro ⟨i, hiS, hi3⟩
      fin_cases i <;> simp_all [erratum1Covers_def]
    · rintro (h | h) <;> exact ⟨_, h, by simp [erratum1Covers_def]⟩
  have h4 : (4 : Fin 5) ∈ wmcigCovered erratum1Covers S ↔
      (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S := by
    rw [mem_wmcigCovered_iff]
    constructor
    · rintro ⟨i, hiS, hi4⟩
      fin_cases i <;> simp_all [erratum1Covers_def]
    · rintro (h | h) <;> exact ⟨_, h, by simp [erratum1Covers_def]⟩
  simp [h0, h1, h2, h3, h4, erratum1Profit_def]

/-- Counterexample showing that replacing `LiftingExchangeCond` by the literal lower-inclusion
bounds `(S \ A) ∪ {a_k} ⊆ U ⊆ (S ∪ B) \ {b_k}` renders the lifted SIC invalid on a genuine
three-item WMCIG instance with strictly positive lifting coefficient (`2 > 0`). -/
theorem counterexample_theorem3_literal_cond_ii :
    ∃ (z : Finset (Fin 3) → ℝ) (c : Unit → Fin 3 → ℝ) (Q : Unit → ℝ)
      (A : Matrix Unit (Fin 3) ℝ) (bL : Unit → ℝ) (σ : Fin 2 → Fin 3)
      (a b : Fin 1 → Fin 3) (w : ℝ) (x : Fin 3 → ℝ),
      z ∅ = 0 ∧ Monotone z ∧ TauCeti.IsSubmodular z ∧ (∀ l i, 0 ≤ c l i) ∧ (∀ l, 0 ≤ Q l) ∧
        Function.Injective σ ∧ IsKnapsackFeasible c Q (Finset.univ.image σ) ∧
        Function.Injective a ∧ Function.Injective b ∧
        (∀ k, a k ∈ Finset.univ.image σ) ∧ (∀ k, b k ∉ Finset.univ.image σ) ∧
        (∀ k l, c l (b k) ≤ c l (a k)) ∧
        (∀ k : Fin 1, ∀ U : Finset (Fin 3),
          ((Finset.univ.image σ \ Finset.univ.image a) ∪ {a k}) ⊆ U →
          U ⊆ (Finset.univ.image σ ∪ Finset.univ.image b) \ {b k} →
          ∀ i ∈ Finset.univ.image σ \ (U ∪ {b k}),
            marginalReturn z i (insert (b k) (U.erase (a k))) ≤ marginalReturn z i U) ∧
        (∀ k : Fin 1,
          0 < marginalReturn z (b k) (Finset.univ.image σ ∪ orderedPrefix b k) -
            marginalReturn z (a k) (insert (b k) ((Finset.univ.image σ).erase (a k)))) ∧
        IsSingleLevelFeasible z c Q A bL w x ∧ w < liftedSICRhs z σ a b x := by
  let z : Finset (Fin 3) → ℝ := wmcigObj erratum1Covers erratum1Profit
  let c : Unit → Fin 3 → ℝ := fun _ ↦ ![2, 1, 2]
  let Q : Unit → ℝ := fun _ ↦ 3
  let A : Matrix Unit (Fin 3) ℝ := 0
  let bL : Unit → ℝ := 0
  let σ : Fin 2 → Fin 3 := ![0, 1]
  let a : Fin 1 → Fin 3 := ![0]
  let b : Fin 1 → Fin 3 := ![2]
  let x : Fin 3 → ℝ := ![0, 1, 0]
  let w : ℝ := followerValue z c Q x
  have hp : ∀ j : Fin 5, 0 ≤ erratum1Profit j := fun j ↦ by
    fin_cases j <;> simp [erratum1Profit_def]
  have hc : ∀ l i, 0 ≤ c l i := fun _ i ↦ by
    fin_cases i <;> simp [c]
  have himgσ : Finset.univ.image σ = {0, 1} := by
    ext i; fin_cases i <;> simp [σ]
  have himga : Finset.univ.image a = {0} := by
    ext i; fin_cases i <;> simp [a]
  have himgb : Finset.univ.image b = {2} := by
    ext i; fin_cases i <;> simp [b]
  have hknap : IsKnapsackFeasible c Q (Finset.univ.image σ) := by
    rw [isKnapsackFeasible_iff, himgσ]
    intro _
    rw [Finset.sum_pair (by decide)]
    simp [c, Q]
    norm_num
  have hcond_ii : ∀ k : Fin 1, ∀ U : Finset (Fin 3),
      ((Finset.univ.image σ \ Finset.univ.image a) ∪ {a k}) ⊆ U →
      U ⊆ (Finset.univ.image σ ∪ Finset.univ.image b) \ {b k} →
      ∀ i ∈ Finset.univ.image σ \ (U ∪ {b k}),
        marginalReturn z i (insert (b k) (U.erase (a k))) ≤ marginalReturn z i U := by
    intro k U hU _ i hi
    fin_cases k
    rw [himgσ, himga] at hU
    rw [himgσ, Finset.mem_sdiff] at hi
    have h01 : ({0, 1} : Finset (Fin 3)) ⊆ (({0, 1} : Finset (Fin 3)) \ {0}) ∪ {0} := by
      decide
    exact absurd (hU (h01 hi.1)) (fun hiU ↦ hi.2 (Finset.mem_union_left _ hiU))
  have hcoeff : ∀ k : Fin 1,
      0 < marginalReturn z (b k) (Finset.univ.image σ ∪ orderedPrefix b k) -
        marginalReturn z (a k) (insert (b k) ((Finset.univ.image σ).erase (a k))) := by
    intro k
    rcases Fin.eq_zero k with rfl
    rw [orderedPrefix_zero, Finset.union_empty, himgσ]
    simp only [a, b, Matrix.cons_val_zero]
    have her : insert (2 : Fin 3) (({0, 1} : Finset (Fin 3)).erase 0) = {1, 2} := by decide
    have h12 : insert (0 : Fin 3) ({1, 2} : Finset (Fin 3)) = {0, 1, 2} := by decide
    have h01 : insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [her, marginalReturn_def, marginalReturn_def, h12, h01]
    simp only [z, erratum1Obj_eval]
    norm_num
  have hxbin : IsBinaryVec x := by
    rw [isBinaryVec_iff]
    intro i; fin_cases i <;> simp [x]
  have hleader : IsLeaderFeasible A bL x :=
    isLeaderFeasible_iff.mpr ⟨hxbin, fun _ ↦ by simp [A, bL]⟩
  have hfeas : IsSingleLevelFeasible z c Q A bL w x :=
    isSingleLevelFeasible_iff.mpr ⟨hleader, le_rfl⟩
  have hne : (followerFeasibleFinset c Q x).Nonempty :=
    followerFeasibleFinset_nonempty_of_nonneg (fun _ ↦ by simp [Q]) x
  have hc0 : c () 0 = 2 := rfl
  have hc2 : c () 2 = 2 := rfl
  have hQ0 : Q () = 3 := rfl
  have hw_le : w ≤ 9 := by
    rw [show w = followerValue z c Q x from rfl, followerValue_le_iff hne]
    intro S hS
    have h1not : (1 : Fin 3) ∉ S := fun h1 ↦
      Finset.disjoint_left.mp hS.disjoint h1 (mem_interdictedSet_iff.mpr (by simp [x]))
    have hnot02 : ¬ ((0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S) := by
      rintro ⟨h0, h2⟩
      have hsub : {0, 2} ⊆ S := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hc () i
      have hkn := hS.isKnapsackFeasible.apply ()
      rw [Finset.sum_pair (by decide), hc0, hc2] at hle
      rw [hQ0] at hkn
      linarith
    by_cases h2 : (2 : Fin 3) ∈ S
    · have h0not : (0 : Fin 3) ∉ S := fun h0 ↦ hnot02 ⟨h0, h2⟩
      simp only [z, erratum1Obj_eval, h0not, h1not, h2, ↓reduceIte, or_false, false_or]
      norm_num
    · by_cases h0 : (0 : Fin 3) ∈ S
      · simp only [z, erratum1Obj_eval, h0, h1not, h2, ↓reduceIte, or_false]
        norm_num
      · simp only [z, erratum1Obj_eval, h0, h1not, h2, ↓reduceIte, or_self]
        norm_num
  have hlifted : liftedSICRhs z σ a b x = 10 := by
    have hp1 : orderedPrefix σ 1 = {0} := by
      ext i; rw [mem_orderedPrefix_iff]; fin_cases i <;> simp [σ]
    have her : insert (2 : Fin 3) (({0, 1} : Finset (Fin 3)).erase 0) = {1, 2} := by decide
    have h12 : insert (0 : Fin 3) ({1, 2} : Finset (Fin 3)) = {0, 1, 2} := by decide
    have h01 : insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)) = {0, 1, 2} := by decide
    have hσ0 : σ 0 = 0 := rfl
    have hσ1 : σ 1 = 1 := rfl
    have ha0 : a 0 = 0 := rfl
    have hb0 : b 0 = 2 := rfl
    have hx0 : x 0 = 0 := rfl
    have hx1 : x 1 = 1 := rfl
    have hx2 : x 2 = 0 := rfl
    rw [liftedSICRhs_def, improvedSICRhs_def, Fin.sum_univ_two, Fin.sum_univ_one,
      orderedPrefix_zero, hp1, orderedPrefix_zero, himgσ, Finset.union_empty, hσ0, hσ1, ha0, hb0,
      hx0, hx1, hx2, her, marginalReturn_def, marginalReturn_def, marginalReturn_def,
      marginalReturn_def, h12, h01]
    simp only [z, erratum1Obj_eval]
    norm_num
  refine ⟨z, c, Q, A, bL, σ, a, b, w, x, wmcigObj_empty _ _, wmcigObj_monotone hp,
    wmcigObj_submodular hp, hc, fun _ ↦ by simp [Q], ?_, hknap, ?_, ?_, ?_, ?_, ?_, hcond_ii,
    hcoeff, hfeas, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [σ]
  · exact fun _ _ _ ↦ Subsingleton.elim _ _
  · exact fun _ _ _ ↦ Subsingleton.elim _ _
  · intro k; fin_cases k; simp [a, himgσ]
  · intro k; fin_cases k; simp [b, himgσ]
  · intro k _; fin_cases k; simp [a, b, c]
  · linarith

end Theorem3Counterexample

/-! ### Remark 1 witness: negative lifting coefficient and loss of dominance -/

section Remark1Witness

/-- Target incidence map for the four-item, one-target BIIG witness of Remark 1. -/
def remark1Targets : Fin 4 → Finset (Fin 1) :=
  fun _ ↦ {0}

/-- Definitional formula for `remark1Targets`. -/
theorem remark1Targets_def : (remark1Targets : Fin 4 → Finset (Fin 1)) = fun _ ↦ {0} := by rfl

/-- Activation probabilities `(1 / 2, 1 / 2, 4 / 5, 4 / 5)` for the Remark 1 BIIG witness. -/
noncomputable def remark1Prob : Fin 4 → ℝ :=
  ![1 / 2, 1 / 2, 4 / 5, 4 / 5]

/-- Definitional formula for `remark1Prob`. -/
theorem remark1Prob_def : remark1Prob = ![1 / 2, 1 / 2, 4 / 5, 4 / 5] := by rfl

/-- Expected target-activation objective `biigObj remark1Targets remark1Prob`. -/
noncomputable def remark1Obj : Finset (Fin 4) → ℝ :=
  biigObj remark1Targets remark1Prob

/-- Definitional formula for `remark1Obj`. -/
theorem remark1Obj_def : remark1Obj = biigObj remark1Targets remark1Prob := by rfl

private lemma remark1Prob_mem_Icc (i : Fin 4) : 0 ≤ remark1Prob i ∧ remark1Prob i ≤ 1 := by
  rw [remark1Prob_def]
  fin_cases i <;> simp <;> norm_num

private lemma remark1Obj_eval (S : Finset (Fin 4)) :
    remark1Obj S =
      1 - (if (0 : Fin 4) ∈ S then 1 / 2 else 1) *
          (if (1 : Fin 4) ∈ S then 1 / 2 else 1) *
          (if (2 : Fin 4) ∈ S then 1 / 5 else 1) *
          (if (3 : Fin 4) ∈ S then 1 / 5 else 1) := by
  rw [remark1Obj_def, biigObj_def, Fin.sum_univ_one, biigActivation_def]
  have hfilt : S.filter (fun i ↦ (0 : Fin 1) ∈ remark1Targets i) = S := by
    refine Finset.filter_eq_self.mpr fun i _ ↦ ?_
    simp [remark1Targets_def]
  have hprod :
      ∏ i ∈ S, (1 - remark1Prob i) =
        (if (0 : Fin 4) ∈ S then 1 / 2 else 1) *
          (if (1 : Fin 4) ∈ S then 1 / 2 else 1) *
          (if (2 : Fin 4) ∈ S then 1 / 5 else 1) *
          (if (3 : Fin 4) ∈ S then 1 / 5 else 1) := by
    rw [← Finset.univ_inter S, ← Finset.prod_ite_mem, Fin.prod_univ_four]
    by_cases h0 : (0 : Fin 4) ∈ S <;>
      by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;>
      by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0, h1, h2, h3, remark1Prob_def] <;> norm_num
  rw [hfilt, hprod]

/-- Witness for Remark 1 (``): on a genuine BIIG instance satisfying all
standing assumptions, knapsack feasibility, condition `(i)`, `LiftingExchangeCond`, and
non-degrading single-item replacements `z S ≤ z (insert (b k) (S.erase (a k)))`, the second
lifting coefficient can be strictly negative (`-1 / 100 < 0`), causing the lifted cut to fail to
dominate the improved cut at a leader-feasible binary vector `x` with `x (b 0) = 1` and
`x (b 1) = 0`. -/
theorem remark1_negative_lifting_coeff_and_nondominance :
    ∃ (z : Finset (Fin 4) → ℝ) (c : Unit → Fin 4 → ℝ) (Q : Unit → ℝ)
      (A : Matrix Unit (Fin 4) ℝ) (bL : Unit → ℝ) (σ : Fin 2 → Fin 4)
      (a b : Fin 2 → Fin 4) (x : Fin 4 → ℝ),
      z ∅ = 0 ∧ Monotone z ∧ TauCeti.IsSubmodular z ∧ (∀ l i, 0 ≤ c l i) ∧ (∀ l, 0 ≤ Q l) ∧
        Function.Injective σ ∧ IsKnapsackFeasible c Q (Finset.univ.image σ) ∧
        Function.Injective a ∧ Function.Injective b ∧
        (∀ k, a k ∈ Finset.univ.image σ) ∧ (∀ k, b k ∉ Finset.univ.image σ) ∧
        (∀ k l, c l (b k) ≤ c l (a k)) ∧
        LiftingExchangeCond z (Finset.univ.image σ) a b ∧
        (∀ k, z (Finset.univ.image σ) ≤
          z (insert (b k) ((Finset.univ.image σ).erase (a k)))) ∧
        marginalReturn z (b 1) (Finset.univ.image σ ∪ orderedPrefix b 1) -
          marginalReturn z (a 1) (insert (b 1) ((Finset.univ.image σ).erase (a 1))) < 0 ∧
        IsLeaderFeasible A bL x ∧ x (b 0) = 1 ∧ x (b 1) = 0 ∧
        liftedSICRhs z σ a b x < improvedSICRhs z σ x ∧
        ¬ (∀ y, IsLeaderFeasible A bL y → improvedSICRhs z σ y ≤ liftedSICRhs z σ a b y) := by
  let z : Finset (Fin 4) → ℝ := remark1Obj
  let c : Unit → Fin 4 → ℝ := unitCost
  let Q : Unit → ℝ := cardBudget 2
  let A : Matrix Unit (Fin 4) ℝ := cardLeaderMatrix
  let bL : Unit → ℝ := cardBudget 1
  let σ : Fin 2 → Fin 4 := ![0, 1]
  let a : Fin 2 → Fin 4 := ![0, 1]
  let b : Fin 2 → Fin 4 := ![2, 3]
  let x : Fin 4 → ℝ := ![0, 0, 1, 0]
  have hz0 : z ∅ = 0 := by
    rw [show z = remark1Obj from rfl, remark1Obj_def]
    exact biigObj_empty _ _
  have hmono : Monotone z := by
    rw [show z = remark1Obj from rfl, remark1Obj_def]
    exact biigObj_monotone remark1Prob_mem_Icc
  have hsub : TauCeti.IsSubmodular z := by
    rw [show z = remark1Obj from rfl, remark1Obj_def]
    exact biigObj_submodular remark1Prob_mem_Icc
  have himgσ : Finset.univ.image σ = {0, 1} := by
    ext i; fin_cases i <;> simp [σ]
  have hσinj : Function.Injective σ := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [σ]
  have hainj : Function.Injective a := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [a]
  have hbinj : Function.Injective b := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [b]
  have hknap : IsKnapsackFeasible c Q (Finset.univ.image σ) := by
    rw [himgσ, show c = unitCost from rfl, show Q = cardBudget 2 from rfl,
      isKnapsackFeasible_unitCost_iff]
    decide
  have haS : ∀ k, a k ∈ Finset.univ.image σ := fun k ↦ by
    rw [himgσ]
    fin_cases k <;> simp [a]
  have hbS : ∀ k, b k ∉ Finset.univ.image σ := fun k ↦ by
    rw [himgσ]
    fin_cases k <;> simp [b]
  have hexch : LiftingExchangeCond z (Finset.univ.image σ) a b := by
    rw [liftingExchangeCond_iff]
    intro k U hakU hbkU _ i hiU
    rw [himgσ, Finset.mem_sdiff] at hiU
    have hi_not : i ∉ insert (b k) U := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_, hiU.2⟩
      intro hEq
      fin_cases k <;> simp_all [b]
    rw [show z = remark1Obj from rfl, remark1Obj_def]
    refine biig_exchange_marginalReturn_le_family remark1Prob_mem_Icc (a := a) (b := b) ?_ k
      hakU hbkU hi_not
    intro r
    refine ⟨?_, ?_⟩
    · fin_cases r <;> simp [a, b, remark1Targets_def]
    · fin_cases r <;> simp [a, b, remark1Prob_def] <;> norm_num
  have hqual : ∀ k, z (Finset.univ.image σ) ≤
      z (insert (b k) ((Finset.univ.image σ).erase (a k))) := fun k ↦ by
    rw [himgσ]
    fin_cases k
    · dsimp
      have ha0 : a 0 = 0 := rfl
      have hb0 : b 0 = 2 := rfl
      have hrep0 : insert (2 : Fin 4) (({0, 1} : Finset (Fin 4)).erase 0) = {1, 2} := by decide
      rw [ha0, hb0, hrep0]
      simp only [z, remark1Obj_eval]
      norm_num
    · dsimp
      have ha1 : a 1 = 1 := rfl
      have hb1 : b 1 = 3 := rfl
      have hrep1 : insert (3 : Fin 4) (({0, 1} : Finset (Fin 4)).erase 1) = {0, 3} := by decide
      rw [ha1, hb1, hrep1]
      simp only [z, remark1Obj_eval]
      norm_num
  have hcoeff1 :
      marginalReturn z (b 1) (Finset.univ.image σ ∪ orderedPrefix b 1) -
        marginalReturn z (a 1) (insert (b 1) ((Finset.univ.image σ).erase (a 1))) < 0 := by
    have hpb1 : orderedPrefix b 1 = {2} := by
      ext i; rw [mem_orderedPrefix_iff]; fin_cases i <;> simp [b]
    have ha1 : a 1 = 1 := rfl
    have hb1 : b 1 = 3 := rfl
    have hu1 : ({0, 1} : Finset (Fin 4)) ∪ {2} = {0, 1, 2} := by decide
    have hi1 : insert (3 : Fin 4) ({0, 1, 2} : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    have her1 : insert (3 : Fin 4) (({0, 1} : Finset (Fin 4)).erase 1) = {0, 3} := by decide
    have hi2 : insert (1 : Fin 4) ({0, 3} : Finset (Fin 4)) = {0, 1, 3} := by decide
    rw [himgσ, hpb1, ha1, hb1, hu1, her1, marginalReturn_def, marginalReturn_def, hi1, hi2]
    simp only [z, remark1Obj_eval]
    norm_num
  have hxbin : IsBinaryVec x := by
    rw [isBinaryVec_iff]
    intro i; fin_cases i <;> simp [x]
  have hxset : interdictedSet x = {2} := by
    ext i; rw [mem_interdictedSet_iff]; fin_cases i <;> simp [x]
  have hleader : IsLeaderFeasible A bL x :=
    isLeaderFeasible_card_iff.mpr ⟨hxbin, by rw [hxset]; simp⟩
  have hxb0 : x (b 0) = 1 := by simp [x, b]
  have hxb1 : x (b 1) = 0 := by simp [x, b]
  have hlt : liftedSICRhs z σ a b x < improvedSICRhs z σ x := by
    rw [liftedSICRhs_def, Fin.sum_univ_two, hxb0, hxb1]
    simp only [sub_self, mul_zero, zero_add, sub_zero, mul_one]
    linarith [hcoeff1]
  have hnondom : ¬ (∀ y, IsLeaderFeasible A bL y → improvedSICRhs z σ y ≤ liftedSICRhs z σ a b y) :=
    fun hdom ↦ absurd (hdom x hleader) (not_le_of_gt hlt)
  refine ⟨z, c, Q, A, bL, σ, a, b, x, hz0, hmono, hsub, fun _ _ ↦ by simp [c],
    fun _ ↦ by simp [Q], hσinj, hknap, hainj, hbinj, haS, hbS, fun _ _ ↦ by simp [c], hexch,
    hqual, hcoeff1, hleader, hxb0, hxb1, hlt, hnondom⟩

end Remark1Witness

/-! ### Proposition 3 hypothesis-sharpness counterexamples -/

section Proposition3Counterexamples

/-- Counterexample showing that submodularity cannot be omitted from the coverage-dominance
criterion (`z ∅ = 0`, `z` monotone, `z {0, 1} = marginalReturn z 0 ∅`, yet
`marginalReturn z 0 {2} < marginalReturn z 1 {2}`). -/
theorem counterexample_prop3_without_submodularity :
    ∃ (z : Finset (Fin 3) → ℝ) (i j : Fin 3),
      z ∅ = 0 ∧ Monotone z ∧ z {i, j} = marginalReturn z i ∅ ∧
        ¬ ∀ S, marginalReturn z j S ≤ marginalReturn z i S := by
  let z : Finset (Fin 3) → ℝ := fun S ↦
    if (2 : Fin 3) ∈ S then
      (if (1 : Fin 3) ∈ S then 2 else if (0 : Fin 3) ∈ S then 1 else 0)
    else
      (if (0 : Fin 3) ∈ S then 1 else 0)
  have hz0 : z ∅ = 0 := by simp [z]
  have hmono : Monotone z := by
    intro S T hST
    by_cases h2S : (2 : Fin 3) ∈ S
    · have h2T : (2 : Fin 3) ∈ T := hST h2S
      by_cases h1S : (1 : Fin 3) ∈ S
      · simp [z, h2S, h2T, h1S, hST h1S]
      · by_cases h0S : (0 : Fin 3) ∈ S
        · by_cases h1T : (1 : Fin 3) ∈ T <;>
            simp only [z, h2S, h2T, h1S, h0S, hST h0S, h1T, ↓reduceIte] <;> norm_num
        · by_cases h1T : (1 : Fin 3) ∈ T <;> by_cases h0T : (0 : Fin 3) ∈ T <;>
            simp [z, h2S, h2T, h1S, h0S, h1T, h0T]
    · by_cases h0S : (0 : Fin 3) ∈ S
      · by_cases h2T : (2 : Fin 3) ∈ T <;> by_cases h1T : (1 : Fin 3) ∈ T <;>
          simp only [z, h2S, h0S, h2T, h1T, hST h0S, ↓reduceIte] <;> norm_num
      · by_cases h2T : (2 : Fin 3) ∈ T <;> by_cases h1T : (1 : Fin 3) ∈ T <;>
          by_cases h0T : (0 : Fin 3) ∈ T <;> simp [z, h2S, h0S, h2T, h1T, h0T]
  have hpair : z {0, 1} = marginalReturn z 0 ∅ := by
    rw [marginalReturn_def]
    simp [z]
  have hviol : ¬ ∀ S, marginalReturn z 1 S ≤ marginalReturn z 0 S := by
    intro h
    have h2 := h {2}
    rw [marginalReturn_def, marginalReturn_def] at h2
    have h12 : insert (1 : Fin 3) ({2} : Finset (Fin 3)) = {1, 2} := rfl
    have h02 : insert (0 : Fin 3) ({2} : Finset (Fin 3)) = {0, 2} := rfl
    rw [h12, h02] at h2
    simp only [z] at h2
    norm_num at h2
  exact ⟨z, 0, 1, hz0, hmono, hpair, hviol⟩

/-- Counterexample showing that the normalization hypothesis `z ∅ = 0` cannot be omitted from the
coverage-dominance criterion, even when `z` is both monotone and submodular. -/
theorem counterexample_prop3_without_normalization :
    ∃ (z : Finset (Fin 2) → ℝ) (i j : Fin 2),
      Monotone z ∧ TauCeti.IsSubmodular z ∧ z {i, j} = marginalReturn z i ∅ ∧
        ¬ ∀ S, marginalReturn z j S ≤ marginalReturn z i S := by
  let z : Finset (Fin 2) → ℝ := fun S ↦ -1 + if (1 : Fin 2) ∈ S then 1 else 0
  have hmono : Monotone z := by
    intro S T hST
    by_cases h1 : (1 : Fin 2) ∈ S
    · simp [z, h1, hST h1]
    · by_cases h1T : (1 : Fin 2) ∈ T <;> simp [z, h1, h1T]
  have hsub : TauCeti.IsSubmodular z := by
    rw [TauCeti.isSubmodular_def]
    intro S T
    by_cases h1S : (1 : Fin 2) ∈ S <;> by_cases h1T : (1 : Fin 2) ∈ T <;> simp [z, h1S, h1T]
  have hpair : z {0, 1} = marginalReturn z 0 ∅ := by
    rw [marginalReturn_def]
    simp [z]
  have hviol : ¬ ∀ S, marginalReturn z 1 S ≤ marginalReturn z 0 S := by
    intro h
    have h0 := h ∅
    rw [marginalReturn_def, marginalReturn_def] at h0
    simp only [z] at h0
    norm_num at h0
  exact ⟨z, 0, 1, hmono, hsub, hpair, hviol⟩

end Proposition3Counterexamples

/-! ### Theorem 6 modular basic-SIC dominance counterexample -/

section Theorem6Counterexample

/-- Disjoint facility-to-customer coverage map for the Theorem 6 modular counterexample. -/
def erratum3Covers : Fin 2 → Finset (Fin 2) :=
  ![({0} : Finset (Fin 2)), {1}]

/-- Definitional formula for `erratum3Covers`. -/
theorem erratum3Covers_def : erratum3Covers = ![({0} : Finset (Fin 2)), {1}] := by rfl

/-- Customer profits `(5, 7)` for the Theorem 6 modular counterexample. -/
def erratum3Profit : Fin 2 → ℝ :=
  ![5, 7]

/-- Definitional formula for `erratum3Profit`. -/
theorem erratum3Profit_def : erratum3Profit = ![5, 7] := by rfl

/-- Counterexample showing that for a modular WMCIG instance with maximal follower solution
`S = {0, 1}` and proper subset `S' = {0}`, the basic SIC for `S` dominates that for `S'` over
all leader-feasible strategies (strictly at `x = 0`), even though `S \ S'` is interdictable. -/
theorem counterexample_theorem6_modular :
    ∃ (z : Finset (Fin 2) → ℝ) (c : Unit → Fin 2 → ℝ) (Q : Unit → ℝ)
      (A : Matrix Unit (Fin 2) ℝ) (bL : Unit → ℝ) (S' S : Finset (Fin 2)),
      z ∅ = 0 ∧ Monotone z ∧ TauCeti.IsSubmodular z ∧ (∀ l i, 0 ≤ c l i) ∧
        IsMaximalFollowerSolution c Q S ∧ S' ⊂ S ∧
        (∃ x, IsLeaderFeasible A bL x ∧ S \ S' ⊆ interdictedSet x) ∧
        (∀ x, IsLeaderFeasible A bL x → basicSICRhs z S' x ≤ basicSICRhs z S x) ∧
        (∃ x, IsLeaderFeasible A bL x ∧ basicSICRhs z S' x < basicSICRhs z S x) := by
  let z : Finset (Fin 2) → ℝ := wmcigObj erratum3Covers erratum3Profit
  let c : Unit → Fin 2 → ℝ := unitCost
  let Q : Unit → ℝ := cardBudget 2
  let A : Matrix Unit (Fin 2) ℝ := cardLeaderMatrix
  let bL : Unit → ℝ := cardBudget 1
  let S' : Finset (Fin 2) := {0}
  let S : Finset (Fin 2) := {0, 1}
  have hp : ∀ j : Fin 2, 0 ≤ erratum3Profit j := fun j ↦ by
    fin_cases j <;> simp [erratum3Profit_def]
  have hmono : Monotone z := wmcigObj_monotone hp
  have hsub : TauCeti.IsSubmodular z := wmcigObj_submodular hp
  have hmax : IsMaximalFollowerSolution c Q S := by
    rw [isMaximalFollowerSolution_iff, isKnapsackFeasible_unitCost_iff]
    refine ⟨by decide, fun T _ hST ↦ ?_⟩
    ext i
    fin_cases i
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hST (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hST (by decide)⟩
  have hss : S' ⊂ S := by decide
  have hxint : ∃ x, IsLeaderFeasible A bL x ∧ S \ S' ⊆ interdictedSet x := by
    let x : Fin 2 → ℝ := ![0, 1]
    have hbin : IsBinaryVec x := by
      rw [isBinaryVec_iff]
      intro i; fin_cases i <;> simp [x]
    have hset : interdictedSet x = {1} := by
      ext i; rw [mem_interdictedSet_iff]; fin_cases i <;> simp [x]
    refine ⟨x, isLeaderFeasible_card_iff.mpr ⟨hbin, by rw [hset]; simp⟩, ?_⟩
    rw [hset]
    decide
  have hz0 : z {0} = 5 := by
    simp [z, wmcigObj_def, wmcigCovered_def, erratum3Covers_def, erratum3Profit_def]
  have hz1 : z {1} = 7 := by
    simp [z, wmcigObj_def, wmcigCovered_def, erratum3Covers_def, erratum3Profit_def]
  have hz01 : z {0, 1} = 12 := by
    have hc01 : wmcigCovered erratum3Covers {0, 1} = {0, 1} := by
      ext j; rw [mem_wmcigCovered_iff]; fin_cases j <;> simp [erratum3Covers_def]
    dsimp only [z]
    rw [wmcigObj_def, hc01, Finset.sum_pair (by decide)]
    simp [erratum3Profit_def]
    norm_num
  have hmod : z S - z S' = ∑ i ∈ S \ S', marginalReturn z i ∅ := by
    have hdiff : S \ S' = {1} := by decide
    have hmr1 : marginalReturn z 1 ∅ = 7 := by
      rw [marginalReturn_empty_of_map_empty (wmcigObj_empty _ _)]
      exact hz1
    rw [hdiff, Finset.sum_singleton, hmr1, show S = {0, 1} from rfl, show S' = {0} from rfl,
      hz01, hz0]
    norm_num
  have hdom : ∀ x, IsLeaderFeasible A bL x → basicSICRhs z S' x ≤ basicSICRhs z S x :=
    fun x hx ↦ basicSIC_dominates_of_modular hmono hss.subset hmod
      (IsUnitBoxVec.le_one hx.isUnitBoxVec)
  have hstrict : ∃ x, IsLeaderFeasible A bL x ∧ basicSICRhs z S' x < basicSICRhs z S x := by
    refine ⟨0, isLeaderFeasible_card_iff.mpr ⟨isBinaryVec_zero, by simp⟩, ?_⟩
    rw [basicSICRhs_zero, basicSICRhs_zero]
    change z {0} < z {0, 1}
    rw [hz0, hz01]
    norm_num
  exact ⟨z, c, Q, A, bL, S', S, wmcigObj_empty _ _, hmono, hsub, fun _ _ ↦ by simp [c], hmax,
    hss, hxint, hdom, hstrict⟩

end Theorem6Counterexample

/-! ### Arbitrary-ordering non-dominance witness after Theorem 7 -/

section ArbitraryOrderingWitness

/-- Facility-to-customer coverage map for the arbitrary-ordering non-dominance witness after
Theorem 7 (`J(0) = {0, 1}`, `J(1) = {1, 2}`). -/
def arbitraryOrderCovers : Fin 2 → Finset (Fin 3) :=
  ![({0, 1} : Finset (Fin 3)), {1, 2}]

/-- Definitional formula for `arbitraryOrderCovers`. -/
theorem arbitraryOrderCovers_def :
    arbitraryOrderCovers = ![({0, 1} : Finset (Fin 3)), {1, 2}] := by rfl

/-- Unit customer profits `(1, 1, 1)` for the arbitrary-ordering non-dominance witness. -/
def arbitraryOrderProfit : Fin 3 → ℝ :=
  fun _ ↦ 1

/-- Definitional formula for `arbitraryOrderProfit`. -/
theorem arbitraryOrderProfit_def : (arbitraryOrderProfit : Fin 3 → ℝ) = fun _ ↦ 1 := by rfl

/-- Coverage-profit objective `wmcigObj arbitraryOrderCovers arbitraryOrderProfit`. -/
def arbitraryOrderObj : Finset (Fin 2) → ℝ :=
  wmcigObj arbitraryOrderCovers arbitraryOrderProfit

/-- Definitional formula for `arbitraryOrderObj`. -/
theorem arbitraryOrderObj_def :
    arbitraryOrderObj = wmcigObj arbitraryOrderCovers arbitraryOrderProfit := by rfl

private lemma arbitraryOrderObj_eval (S : Finset (Fin 2)) :
    arbitraryOrderObj S =
      (if (0 : Fin 2) ∈ S then 1 else 0) +
        (if (0 : Fin 2) ∈ S ∨ (1 : Fin 2) ∈ S then 1 else 0) +
        (if (1 : Fin 2) ∈ S then 1 else 0) := by
  rw [arbitraryOrderObj_def, wmcigObj_def,
    ← Finset.univ_inter (wmcigCovered arbitraryOrderCovers S),
    ← Finset.sum_ite_mem, Fin.sum_univ_three]
  have h0 : (0 : Fin 3) ∈ wmcigCovered arbitraryOrderCovers S ↔ (0 : Fin 2) ∈ S := by
    rw [mem_wmcigCovered_iff]
    constructor
    · rintro ⟨i, hiS, hi0⟩
      fin_cases i <;> simp_all [arbitraryOrderCovers_def]
    · intro h
      exact ⟨0, h, by simp [arbitraryOrderCovers_def]⟩
  have h1 : (1 : Fin 3) ∈ wmcigCovered arbitraryOrderCovers S ↔
      (0 : Fin 2) ∈ S ∨ (1 : Fin 2) ∈ S := by
    rw [mem_wmcigCovered_iff]
    constructor
    · rintro ⟨i, hiS, hi1⟩
      fin_cases i <;> simp_all [arbitraryOrderCovers_def]
    · rintro (h | h) <;> exact ⟨_, h, by simp [arbitraryOrderCovers_def]⟩
  have h2 : (2 : Fin 3) ∈ wmcigCovered arbitraryOrderCovers S ↔ (1 : Fin 2) ∈ S := by
    rw [mem_wmcigCovered_iff]
    constructor
    · rintro ⟨i, hiS, hi2⟩
      fin_cases i <;> simp_all [arbitraryOrderCovers_def]
    · intro h
      exact ⟨1, h, by simp [arbitraryOrderCovers_def]⟩
  simp [h0, h1, h2, arbitraryOrderProfit_def]

/-- Witness for the remark after Theorem 7 (``): when orderings `σ` of a
maximal follower solution `S` and `σ'` of a proper subset `S' ⊂ S` are arbitrary (not sharing a
prefix), neither improved SIC dominates the other across leader-feasible strategies. -/
theorem improvedSIC_arbitrary_ordering_not_dominates :
    ∃ (z : Finset (Fin 2) → ℝ) (c : Unit → Fin 2 → ℝ) (Q : Unit → ℝ)
      (A : Matrix Unit (Fin 2) ℝ) (bL : Unit → ℝ) (σ : Fin 2 → Fin 2) (σ' : Fin 1 → Fin 2)
      (x₁ x₂ : Fin 2 → ℝ),
      z ∅ = 0 ∧ Monotone z ∧ TauCeti.IsSubmodular z ∧ (∀ l i, 0 ≤ c l i) ∧ (∀ l, 0 ≤ Q l) ∧
        Function.Injective σ ∧ Function.Injective σ' ∧
        IsMaximalFollowerSolution c Q (Finset.univ.image σ) ∧
        IsKnapsackFeasible c Q (Finset.univ.image σ') ∧
        Finset.univ.image σ' ⊂ Finset.univ.image σ ∧
        IsLeaderFeasible A bL x₁ ∧ IsLeaderFeasible A bL x₂ ∧
        improvedSICRhs z σ' x₁ < improvedSICRhs z σ x₁ ∧
        improvedSICRhs z σ x₂ < improvedSICRhs z σ' x₂ ∧
        ¬ (∀ x, IsLeaderFeasible A bL x → improvedSICRhs z σ' x ≤ improvedSICRhs z σ x) ∧
        ¬ (∀ x, IsLeaderFeasible A bL x → improvedSICRhs z σ x ≤ improvedSICRhs z σ' x) := by
  let z : Finset (Fin 2) → ℝ := arbitraryOrderObj
  let c : Unit → Fin 2 → ℝ := unitCost
  let Q : Unit → ℝ := cardBudget 2
  let A : Matrix Unit (Fin 2) ℝ := cardLeaderMatrix
  let bL : Unit → ℝ := cardBudget 1
  let σ : Fin 2 → Fin 2 := ![0, 1]
  let σ' : Fin 1 → Fin 2 := ![1]
  let x₁ : Fin 2 → ℝ := ![0, 0]
  let x₂ : Fin 2 → ℝ := ![1, 0]
  have hp : ∀ j : Fin 3, 0 ≤ arbitraryOrderProfit j := fun _ ↦ by
    simp [arbitraryOrderProfit_def]
  have hz0 : z ∅ = 0 := wmcigObj_empty _ _
  have hmono : Monotone z := by
    rw [show z = arbitraryOrderObj from rfl, arbitraryOrderObj_def]
    exact wmcigObj_monotone hp
  have hsub : TauCeti.IsSubmodular z := by
    rw [show z = arbitraryOrderObj from rfl, arbitraryOrderObj_def]
    exact wmcigObj_submodular hp
  have himgσ : Finset.univ.image σ = {0, 1} := by
    ext i; fin_cases i <;> simp [σ]
  have himgσ' : Finset.univ.image σ' = {1} := by
    ext i; fin_cases i <;> simp [σ']
  have hσinj : Function.Injective σ := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [σ]
  have hσ'inj : Function.Injective σ' := fun _ _ _ ↦ Subsingleton.elim _ _
  have hmax : IsMaximalFollowerSolution c Q (Finset.univ.image σ) := by
    rw [himgσ, show c = unitCost from rfl, show Q = cardBudget 2 from rfl,
      isMaximalFollowerSolution_iff, isKnapsackFeasible_unitCost_iff]
    refine ⟨by decide, fun T _ hST ↦ ?_⟩
    ext i
    fin_cases i
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hST (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hST (by decide)⟩
  have hknap' : IsKnapsackFeasible c Q (Finset.univ.image σ') := by
    rw [himgσ', show c = unitCost from rfl, show Q = cardBudget 2 from rfl,
      isKnapsackFeasible_unitCost_iff]
    decide
  have hss : Finset.univ.image σ' ⊂ Finset.univ.image σ := by
    rw [himgσ', himgσ]
    decide
  have hx₁_bin : IsBinaryVec x₁ := by
    rw [isBinaryVec_iff]
    intro i; fin_cases i <;> simp [x₁]
  have hx₁_set : interdictedSet x₁ = ∅ := by
    ext i; rw [mem_interdictedSet_iff]; fin_cases i <;> simp [x₁]
  have hx₁_feas : IsLeaderFeasible A bL x₁ :=
    isLeaderFeasible_card_iff.mpr ⟨hx₁_bin, by rw [hx₁_set]; simp⟩
  have hx₂_bin : IsBinaryVec x₂ := by
    rw [isBinaryVec_iff]
    intro i; fin_cases i <;> simp [x₂]
  have hx₂_set : interdictedSet x₂ = {0} := by
    ext i; rw [mem_interdictedSet_iff]; fin_cases i <;> simp [x₂]
  have hx₂_feas : IsLeaderFeasible A bL x₂ :=
    isLeaderFeasible_card_iff.mpr ⟨hx₂_bin, by rw [hx₂_set]; simp⟩
  have himpσ : ∀ x : Fin 2 → ℝ, improvedSICRhs z σ x = 3 - 2 * x 0 - x 1 := fun x ↦ by
    have hp1 : orderedPrefix σ 1 = {0} := by
      ext i; rw [mem_orderedPrefix_iff]; fin_cases i <;> simp [σ]
    have hσ0 : σ 0 = 0 := rfl
    have hσ1 : σ 1 = 1 := rfl
    rw [improvedSICRhs_def, himgσ, Fin.sum_univ_two, orderedPrefix_zero, hp1, hσ0, hσ1,
      marginalReturn_def, marginalReturn_def]
    simp only [z, arbitraryOrderObj_eval]
    norm_num
    ring
  have himpσ' : ∀ x : Fin 2 → ℝ, improvedSICRhs z σ' x = 2 - 2 * x 1 := fun x ↦ by
    have hσ'0 : σ' 0 = 1 := rfl
    rw [improvedSICRhs_def, himgσ', Fin.sum_univ_one, orderedPrefix_zero, hσ'0,
      marginalReturn_def]
    simp only [z, arbitraryOrderObj_eval]
    norm_num
  have hlt₁ : improvedSICRhs z σ' x₁ < improvedSICRhs z σ x₁ := by
    rw [himpσ', himpσ]
    simp only [x₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hlt₂ : improvedSICRhs z σ x₂ < improvedSICRhs z σ' x₂ := by
    rw [himpσ', himpσ]
    simp only [x₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hnot₁ : ¬ (∀ x, IsLeaderFeasible A bL x → improvedSICRhs z σ' x ≤ improvedSICRhs z σ x) :=
    fun hdom ↦ absurd (hdom x₂ hx₂_feas) (not_le_of_gt hlt₂)
  have hnot₂ : ¬ (∀ x, IsLeaderFeasible A bL x → improvedSICRhs z σ x ≤ improvedSICRhs z σ' x) :=
    fun hdom ↦ absurd (hdom x₁ hx₁_feas) (not_le_of_gt hlt₁)
  refine ⟨z, c, Q, A, bL, σ, σ', x₁, x₂, hz0, hmono, hsub, fun _ _ ↦ by simp [c],
    fun _ ↦ by simp [Q], hσinj, hσ'inj, hmax, hknap', hss, hx₁_feas, hx₂_feas, hlt₁, hlt₂,
    hnot₁, hnot₂⟩

end ArbitraryOrderingWitness

/-! ### Theorem 5 three-cycle counterexample -/

section Theorem5Counterexample

/-- Counterexample showing that adding a directed 3-cycle of mutually dominating items without an
acyclicity assumption can eliminate all optimal leader solutions. -/
theorem counterexample_theorem5_three_cycle :
    ∃ (z : Finset (Fin 3) → ℝ) (c : Unit → Fin 3 → ℝ) (Q : Unit → ℝ)
      (A : Matrix Unit (Fin 3) ℝ) (bL : Unit → ℝ) (D : Finset (Fin 3 × Fin 3)),
      z ∅ = 0 ∧ Monotone z ∧ TauCeti.IsSubmodular z ∧ (∀ l i, 0 ≤ c l i) ∧
        (∃ S, IsKnapsackFeasible c Q S) ∧
        (∀ p ∈ D, ItemDominates z c A p.1 p.2) ∧
        (∀ p ∈ D, (p.2, p.1) ∉ D) ∧
        (∃ x, IsLeaderOptimal z c Q A bL x) ∧
        ¬ ∃ x, IsLeaderOptimal z c Q A bL x ∧ ∀ p ∈ D, x p.2 ≤ x p.1 := by
  let covers : Fin 3 → Finset (Fin 3) := fun i ↦ {i}
  let profit : Fin 3 → ℝ := fun _ ↦ 1
  let z : Finset (Fin 3) → ℝ := wmcigObj covers profit
  let c : Unit → Fin 3 → ℝ := unitCost
  let Q : Unit → ℝ := cardBudget 2
  let A : Matrix Unit (Fin 3) ℝ := cardLeaderMatrix
  let bL : Unit → ℝ := cardBudget 2
  let D : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)}
  have hp : ∀ j : Fin 3, 0 ≤ profit j := fun _ ↦ by norm_num
  have hcov : ∀ S : Finset (Fin 3), wmcigCovered covers S = S := fun S ↦ by
    ext j
    rw [mem_wmcigCovered_iff]
    simp [covers]
  have hz_card : ∀ S : Finset (Fin 3), z S = (S.card : ℝ) := fun S ↦ by
    dsimp only [z]
    rw [wmcigObj_def, hcov S]
    simp [profit]
  have hD : ∀ p ∈ D, ItemDominates z c A p.1 p.2 := by
    intro p _
    rw [itemDominates_iff]
    refine ⟨fun _ ↦ by simp [c], fun S hi hj ↦ ?_, fun _ ↦ by simp [A]⟩
    rw [marginalReturn_def, marginalReturn_def, hz_card, hz_card, hz_card,
      Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hi]
  have hnorev : ∀ p ∈ D, (p.2, p.1) ∉ D := by
    intro p hpD
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hpD ⊢
    rcases hpD with rfl | rfl | rfl <;> decide
  have h0feas : IsLeaderFeasible A bL 0 :=
    isLeaderFeasible_card_iff.mpr ⟨isBinaryVec_zero, by simp⟩
  have hopt : ∃ x, IsLeaderOptimal z c Q A bL x :=
    exists_isLeaderOptimal z c Q A bL ⟨0, h0feas⟩
  have hcut : ¬ ∃ x, IsLeaderOptimal z c Q A bL x ∧ ∀ p ∈ D, x p.2 ≤ x p.1 := by
    rintro ⟨x, hxopt, hxD⟩
    have h01 : x 1 ≤ x 0 := hxD (0, 1) (by decide)
    have h12 : x 2 ≤ x 1 := hxD (1, 2) (by decide)
    have h20 : x 0 ≤ x 2 := hxD (2, 0) (by decide)
    have hx_eq01 : x 0 = x 1 := by linarith
    have hx_eq12 : x 1 = x 2 := by linarith
    have hx_const : ∀ i : Fin 3, x i = x 0 := fun i ↦ by
      fin_cases i
      · rfl
      · exact hx_eq01.symm
      · exact (hx_eq01.trans hx_eq12).symm
    rcases IsBinaryVec.apply hxopt.isLeaderFeasible.isBinaryVec 0 with hx0 | hx0
    · let x₁ : Fin 3 → ℝ := ![1, 1, 0]
      have hx₁_bin : IsBinaryVec x₁ := by
        rw [isBinaryVec_iff]
        intro i; fin_cases i <;> simp [x₁]
      have hx₁_set : interdictedSet x₁ = {0, 1} := by
        ext i; rw [mem_interdictedSet_iff]; fin_cases i <;> simp [x₁]
      have hx₁_feas : IsLeaderFeasible A bL x₁ :=
        isLeaderFeasible_card_iff.mpr ⟨hx₁_bin, by rw [hx₁_set]; decide⟩
      have hne₁ : (followerFeasibleFinset c Q x₁).Nonempty :=
        followerFeasibleFinset_nonempty_of_nonneg (fun _ ↦ by simp [Q]) x₁
      have hval₁ : followerValue z c Q x₁ ≤ 1 := by
        rw [followerValue_le_iff hne₁]
        intro S hS
        have hsub : S ⊆ {2} := by
          intro i hi
          have hnot : i ∉ interdictedSet x₁ := Finset.disjoint_left.mp hS.disjoint hi
          rw [hx₁_set] at hnot
          fin_cases i
          · exact absurd (by decide) hnot
          · exact absurd (by decide) hnot
          · simp
        calc
          z S = (S.card : ℝ) := hz_card S
          _ ≤ (({2} : Finset (Fin 3)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
          _ = 1 := by simp
      have hS01 : IsFollowerFeasible c Q x {0, 1} := by
        rw [isFollowerFeasible_iff, isKnapsackFeasible_unitCost_iff, Finset.disjoint_left]
        refine ⟨fun i _ hi_int ↦ ?_, by decide⟩
        rw [mem_interdictedSet_iff, hx_const i, hx0] at hi_int
        norm_num at hi_int
      have hval_x : 2 ≤ followerValue z c Q x := by
        have hz01 : z {0, 1} = 2 := by rw [hz_card]; norm_num
        exact hz01 ▸ le_followerValue hS01
      have hopt_le : followerValue z c Q x ≤ followerValue z c Q x₁ :=
        hxopt.le_followerValue hx₁_feas
      linarith
    · have huniv : interdictedSet x = Finset.univ := by
        ext i
        rw [mem_interdictedSet_iff, hx_const i, hx0]
        simp
      have hcard := (isLeaderFeasible_card_iff.mp hxopt.isLeaderFeasible).2
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
      omega
  exact ⟨z, c, Q, A, bL, D, wmcigObj_empty _ _, wmcigObj_monotone hp, wmcigObj_submodular hp,
    fun _ _ ↦ by simp [c], ⟨∅, isKnapsackFeasible_unitCost_iff.mpr (Nat.zero_le 2)⟩, hD, hnorev,
    hopt, hcut⟩

end Theorem5Counterexample

end Papers.arxiv_2103_15788

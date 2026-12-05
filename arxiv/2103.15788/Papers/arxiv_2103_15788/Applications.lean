module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kübra Tanınmış, Markus Sinnl, "A branch-and-cut algorithm for submodular interdiction games",
arXiv:2103.15788, https://arxiv.org/abs/2103.15788 (DOI: 10.1287/ijoc.2022.1196). Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2103_15788.Cuts
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Exemplary Submodular Interdiction Games: WMCIG and BIIG

This module formalizes the two exemplary submodular interdiction games studied in Tanınmış and
Sinnl (arXiv:2103.15788) together with their polymatroid properties, dominance and lifting
conditions, and the compact MIBLP follower and bilevel formulations of WMCIG:

* **Weighted Maximal Coverage Interdiction Game (WMCIG)**: covered customer sets (`wmcigCovered`),
  coverage profit objective (`wmcigObj`), exact marginal return formula (`wmcig_marginalReturn_eq`),
  monotonicity, submodularity, and polymatroid rank property under explicit nonnegative profits
  (`∀ j, 0 ≤ profit j`), the singleton-coverage dominance criterion and lifting exchange
  properties (`wmcig_marginalReturn_singleton_eq_zero_of_subset`,
  `wmcig_marginalReturn_singleton_eq_zero_iff` with explicit strict positivity `∀ j, 0 < profit j`
  for the converse direction, `wmcigObj_le_exchange`, and `wmcig_liftingExchangeCond`), and
  cardinality-constrained knapsack/leader characterizations (`unitCost`, `cardBudget`,
  `cardLeaderMatrix`, `isLeaderFeasible_card_iff`, `isLeaderFeasible_card_iff_sum_le`,
  `exists_isFollowerFeasible_card_eq_followerValue`).
* **Compact MIBLP Formulation of WMCIG**: follower feasibility (`IsWmcigMiblpFollowerFeasible`),
  linear objective (`wmcigMiblpObj`), follower and bilevel optimal value functions
  (`wmcigMiblpFollowerValue`, `wmcigMiblpValue`), leader optimality (`IsWmcigMiblpLeaderOptimal`),
  exact inner maximization equivalence (`isGreatest_wmcigMiblp_eq_followerValue`,
  `wmcigMiblpFollowerValue_eq_followerValue`, `isGreatest_wmcigMiblpFollowerValue`), and outer
  bilevel optimal-value and optimal-strategy equivalences (`isLeast_wmcigMiblp_iff`,
  `isLeast_wmcigMiblp_isGreatest_iff`, `isLeast_wmcigMiblpValue_eq_followerValue`,
  `isWmcigMiblpLeaderOptimal_iff_isLeaderOptimal`, `exists_isWmcigMiblpLeaderOptimal`), assuming
  `∀ j, 0 ≤ profit j` for the WMCIG equivalences.
* **Bipartite Inference Interdiction Game (BIIG)**: target activation probabilities
  (`biigActivation`), total expected activation objective (`biigObj`), exact marginal return
  formula (`biig_marginalReturn_eq`), and monotonicity, submodularity, and polymatroid rank
  property under explicit probability bounds `∀ i, 0 ≤ prob i ∧ prob i ≤ 1`.
* **BIIG dominance and lifting exchange conditions**: marginal-return dominance under target-set
  inclusion and higher activation probability (`biig_marginalReturn_ge_of_subset_of_le`), objective
  exchange monotonicity (`biigObj_le_exchange`), and the single-, family-indexed, and lifted-cut
  exchange diminishing-returns conditions (`biig_exchange_marginalReturn_le`,
  `biig_exchange_marginalReturn_le_family`, `biig_liftingExchangeCond`), each stated with explicit
  activation probability bounds in `[0, 1]`.

## Main declarations

* `Papers.arxiv_2103_15788.wmcigCovered`,
  `Papers.arxiv_2103_15788.wmcigObj`,
  `Papers.arxiv_2103_15788.wmcig_marginalReturn_eq`,
  `Papers.arxiv_2103_15788.wmcigObj_monotone`,
  `Papers.arxiv_2103_15788.wmcigObj_submodular`,
  `Papers.arxiv_2103_15788.wmcigObj_isPolymatroidFn`: WMCIG objective and polymatroid structure.
* `Papers.arxiv_2103_15788.wmcig_marginalReturn_singleton_eq_zero_of_subset`,
  `Papers.arxiv_2103_15788.wmcig_marginalReturn_singleton_eq_zero_iff`,
  `Papers.arxiv_2103_15788.wmcigObj_le_exchange`,
  `Papers.arxiv_2103_15788.wmcig_liftingExchangeCond`: WMCIG superiority and lifting exchange
  conditions for lifted cuts.
* `Papers.arxiv_2103_15788.unitCost`,
  `Papers.arxiv_2103_15788.cardBudget`,
  `Papers.arxiv_2103_15788.isKnapsackFeasible_unitCost_iff`,
  `Papers.arxiv_2103_15788.cardLeaderMatrix`,
  `Papers.arxiv_2103_15788.isLeaderFeasible_card_iff`,
  `Papers.arxiv_2103_15788.isLeaderFeasible_card_iff_sum_le`,
  `Papers.arxiv_2103_15788.exists_isFollowerFeasible_card_eq_followerValue`:
  cardinality-constrained WMCIG and BIIG feasibility helpers and optimal cardinality-attaining
  follower solutions.
* `Papers.arxiv_2103_15788.IsWmcigMiblpFollowerFeasible`,
  `Papers.arxiv_2103_15788.wmcigMiblpObj`,
  `Papers.arxiv_2103_15788.wmcigMiblpFollowerValue`,
  `Papers.arxiv_2103_15788.wmcigMiblpValue`,
  `Papers.arxiv_2103_15788.IsWmcigMiblpLeaderOptimal`,
  `Papers.arxiv_2103_15788.isGreatest_wmcigMiblp_eq_followerValue`,
  `Papers.arxiv_2103_15788.wmcigMiblpFollowerValue_eq_followerValue`,
  `Papers.arxiv_2103_15788.isGreatest_wmcigMiblpFollowerValue`,
  `Papers.arxiv_2103_15788.isLeast_wmcigMiblpValue`,
  `Papers.arxiv_2103_15788.isLeast_wmcigMiblp_iff`,
  `Papers.arxiv_2103_15788.isLeast_wmcigMiblp_isGreatest_iff`,
  `Papers.arxiv_2103_15788.isLeast_wmcigMiblpValue_eq_followerValue`,
  `Papers.arxiv_2103_15788.isWmcigMiblpLeaderOptimal_iff_isLeaderOptimal`,
  `Papers.arxiv_2103_15788.exists_isWmcigMiblpLeaderOptimal`: compact MIBLP formulation of
  WMCIG, inner follower value equivalence, and outer bilevel value/strategy equivalences.
* `Papers.arxiv_2103_15788.biigActivation`,
  `Papers.arxiv_2103_15788.biigObj`,
  `Papers.arxiv_2103_15788.biig_marginalReturn_eq`,
  `Papers.arxiv_2103_15788.biigObj_monotone`,
  `Papers.arxiv_2103_15788.biigObj_submodular`,
  `Papers.arxiv_2103_15788.biigObj_isPolymatroidFn`: BIIG objective and polymatroid structure.
* `Papers.arxiv_2103_15788.biig_marginalReturn_ge_of_subset_of_le`,
  `Papers.arxiv_2103_15788.biigObj_le_exchange`,
  `Papers.arxiv_2103_15788.biig_exchange_marginalReturn_le`,
  `Papers.arxiv_2103_15788.biig_exchange_marginalReturn_le_family`,
  `Papers.arxiv_2103_15788.biig_liftingExchangeCond`: BIIG dominance, exchange objective
  monotonicity, and lifting exchange conditions.

## Source correspondence

Formalizes Section 2.3, Remark 2, Section 4.1 (Proposition 4), and Appendix A of Tanınmış and
Sinnl (arXiv:2103.15788):

* `` (WMCIG definition): `wmcigCovered`, `wmcigObj`,
  `wmcig_marginalReturn_eq`, `wmcigObj_monotone`, `wmcigObj_submodular`, `wmcigObj_isPolymatroidFn`,
  `unitCost`, `cardBudget`, `isKnapsackFeasible_unitCost_iff`, `cardLeaderMatrix`,
  `isLeaderFeasible_card_iff`, `isLeaderFeasible_card_iff_sum_le`,
  `exists_isFollowerFeasible_card_eq_followerValue`.
* `` (BIIG definition): `biigActivation`, `biigObj`,
  `biig_marginalReturn_eq`, `biigObj_monotone`, `biigObj_submodular`, `biigObj_isPolymatroidFn`.
* ``: `wmcig_marginalReturn_singleton_eq_zero_of_subset`,
  `wmcig_marginalReturn_singleton_eq_zero_iff`, `wmcigObj_le_exchange`,
  `wmcig_liftingExchangeCond`, `biigObj_le_exchange`, `biig_exchange_marginalReturn_le`,
  `biig_exchange_marginalReturn_le_family`, `biig_liftingExchangeCond`.
* ``: `biig_marginalReturn_ge_of_subset_of_le`.
* ``: `IsWmcigMiblpFollowerFeasible`, `wmcigMiblpObj`,
  `wmcigMiblpFollowerValue`, `wmcigMiblpValue`, `IsWmcigMiblpLeaderOptimal`,
  `isGreatest_wmcigMiblp_eq_followerValue`, `wmcigMiblpFollowerValue_eq_followerValue`,
  `isGreatest_wmcigMiblpFollowerValue`, `isLeast_wmcigMiblpValue`, `isLeast_wmcigMiblp_iff`,
  `isLeast_wmcigMiblp_isGreatest_iff`, `isLeast_wmcigMiblpValue_eq_followerValue`,
  `isWmcigMiblpLeaderOptimal_iff_isLeaderOptimal`, `exists_isWmcigMiblpLeaderOptimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_15788

/-! ### Weighted Maximal Coverage Interdiction Game (WMCIG) -/

section Wmcig

variable {N J : Type*}

/-- The finite set of customers covered by a subset `S` of open facilities under coverage map
`covers : N → Finset J`. -/
def wmcigCovered [DecidableEq J] (covers : N → Finset J) (S : Finset N) : Finset J :=
  S.biUnion covers

/-- Definitional formula for `wmcigCovered`. -/
theorem wmcigCovered_def [DecidableEq J] (covers : N → Finset J) (S : Finset N) :
    wmcigCovered covers S = S.biUnion covers := by rfl

@[simp] theorem wmcigCovered_empty [DecidableEq J] (covers : N → Finset J) :
    wmcigCovered covers ∅ = ∅ := by
  simp [wmcigCovered_def]

@[simp] theorem mem_wmcigCovered_iff [DecidableEq J] {covers : N → Finset J} {S : Finset N}
    {j : J} : j ∈ wmcigCovered covers S ↔ ∃ i ∈ S, j ∈ covers i := by
  simp [wmcigCovered_def]

/-- Inserting a facility `i` into `S` adjoins `covers i` to the covered customer set. -/
theorem wmcigCovered_insert [DecidableEq N] [DecidableEq J] (covers : N → Finset J) (i : N)
    (S : Finset N) :
    wmcigCovered covers (insert i S) = covers i ∪ wmcigCovered covers S := by
  simp [wmcigCovered_def, Finset.biUnion_insert]

/-- The customers covered by a union of facility sets equal the union of their covered sets. -/
theorem wmcigCovered_union [DecidableEq N] [DecidableEq J] (covers : N → Finset J)
    (S T : Finset N) :
    wmcigCovered covers (S ∪ T) = wmcigCovered covers S ∪ wmcigCovered covers T :=
  Finset.union_biUnion

/-- `wmcigCovered covers` is monotone with respect to subset inclusion. -/
theorem wmcigCovered_mono [DecidableEq J] (covers : N → Finset J) :
    Monotone (wmcigCovered covers) := fun _ _ hST ↦
  Finset.biUnion_subset_biUnion_of_subset_left covers hST

/-- The weighted maximal coverage objective: total profit of all customers covered by at least one
open facility in `S`. -/
def wmcigObj [DecidableEq J] (covers : N → Finset J) (profit : J → ℝ) (S : Finset N) : ℝ :=
  ∑ j ∈ wmcigCovered covers S, profit j

/-- Definitional formula for `wmcigObj`. -/
theorem wmcigObj_def [DecidableEq J] (covers : N → Finset J) (profit : J → ℝ) (S : Finset N) :
    wmcigObj covers profit S = ∑ j ∈ wmcigCovered covers S, profit j := by rfl

@[simp] theorem wmcigObj_empty [DecidableEq J] (covers : N → Finset J) (profit : J → ℝ) :
    wmcigObj covers profit ∅ = 0 := by
  simp [wmcigObj_def]

/-- Exact marginal return of opening facility `i` given already-open facilities `S`: it equals the
total profit of customers newly covered by `i`. -/
theorem wmcig_marginalReturn_eq [DecidableEq N] [DecidableEq J] (covers : N → Finset J)
    (profit : J → ℝ) (i : N) (S : Finset N) :
    marginalReturn (wmcigObj covers profit) i S =
      ∑ j ∈ covers i \ wmcigCovered covers S, profit j := by
  rw [marginalReturn_def, wmcigObj_def, wmcigObj_def, wmcigCovered_insert]
  have hunion :
      covers i ∪ wmcigCovered covers S =
        (covers i \ wmcigCovered covers S) ∪ wmcigCovered covers S :=
    (Finset.sdiff_union_self_eq_union).symm
  rw [hunion, Finset.sum_union Finset.sdiff_disjoint, add_sub_cancel_right]

/-- Under nonnegative customer profits, the WMCIG objective `wmcigObj covers profit` is monotone. -/
theorem wmcigObj_monotone [DecidableEq J] {covers : N → Finset J} {profit : J → ℝ}
    (hp : ∀ j, 0 ≤ profit j) : Monotone (wmcigObj covers profit) := fun _ _ hST ↦ by
  rw [wmcigObj_def, wmcigObj_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (wmcigCovered_mono covers hST) fun j _ _ ↦ hp j

/-- Under nonnegative customer profits, the WMCIG objective `wmcigObj covers profit` is
submodular. -/
theorem wmcigObj_submodular [DecidableEq N] [DecidableEq J] {covers : N → Finset J}
    {profit : J → ℝ} (hp : ∀ j, 0 ≤ profit j) : TauCeti.IsSubmodular (wmcigObj covers profit) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST i _
  rw [wmcig_marginalReturn_eq, wmcig_marginalReturn_eq]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ hp j
  exact Finset.sdiff_subset_sdiff Finset.Subset.rfl (wmcigCovered_mono covers hST)

/-- Under nonnegative customer profits, the WMCIG objective is a polymatroid rank function. -/
theorem wmcigObj_isPolymatroidFn [DecidableEq N] [DecidableEq J] {covers : N → Finset J}
    {profit : J → ℝ} (hp : ∀ j, 0 ≤ profit j) : IsPolymatroidFn (wmcigObj covers profit) :=
  ⟨wmcigObj_empty covers profit, wmcigObj_monotone hp, wmcigObj_submodular hp⟩

/-- If facility `b` covers every customer covered by `a`, then adding `a` to `{b}` yields zero
marginal return in WMCIG. -/
theorem wmcig_marginalReturn_singleton_eq_zero_of_subset [DecidableEq N] [DecidableEq J]
    {covers : N → Finset J} (profit : J → ℝ) {a b : N} (hab : covers a ⊆ covers b) :
    marginalReturn (wmcigObj covers profit) a {b} = 0 := by
  rw [wmcig_marginalReturn_eq]
  have hcov : wmcigCovered covers {b} = covers b := by
    simp [wmcigCovered_def]
  rw [hcov, Finset.sdiff_eq_empty_iff_subset.mpr hab, Finset.sum_empty]

/-- Under strictly positive customer profits, the marginal return of facility `a` given `{b}` is
zero in WMCIG if and only if every customer covered by `a` is already covered by `b`. -/
theorem wmcig_marginalReturn_singleton_eq_zero_iff [DecidableEq N] [DecidableEq J]
    {covers : N → Finset J} {profit : J → ℝ} (hp : ∀ j, 0 < profit j) {a b : N} :
    marginalReturn (wmcigObj covers profit) a {b} = 0 ↔ covers a ⊆ covers b := by
  constructor
  · intro hzero
    rw [wmcig_marginalReturn_eq] at hzero
    have hcov : wmcigCovered covers {b} = covers b := by
      simp [wmcigCovered_def]
    rw [hcov] at hzero
    rw [← Finset.sdiff_eq_empty_iff_subset]
    by_contra hne
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpos : 0 < ∑ k ∈ covers a \ covers b, profit k :=
      Finset.sum_pos (fun k _ ↦ hp k) ⟨j, hj⟩
    linarith
  · exact wmcig_marginalReturn_singleton_eq_zero_of_subset profit

/-- If facility `b` covers every customer covered by `a` and profits are nonnegative, then
replacing `a` with `b` does not decrease `wmcigObj`. -/
theorem wmcigObj_le_exchange [DecidableEq N] [DecidableEq J] {covers : N → Finset J}
    {profit : J → ℝ} (hp : ∀ j, 0 ≤ profit j) (S : Finset N) {a b : N}
    (hab : covers a ⊆ covers b) :
    wmcigObj covers profit S ≤ wmcigObj covers profit (insert b (S.erase a)) := by
  have hcov : wmcigCovered covers S ⊆ wmcigCovered covers (insert b (S.erase a)) := by
    intro j hj
    rcases mem_wmcigCovered_iff.mp hj with ⟨i, hiS, hji⟩
    by_cases hia : i = a
    · exact mem_wmcigCovered_iff.mpr ⟨b, Finset.mem_insert_self _ _, hab (hia ▸ hji)⟩
    · exact mem_wmcigCovered_iff.mpr
        ⟨i, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hia, hiS⟩), hji⟩
  rw [wmcigObj_def, wmcigObj_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hcov fun j _ _ ↦ hp j

/-- Under nonnegative customer profits, if `covers (a k) ⊆ covers (b k)` for every `k`, then the
WMCIG objective satisfies `LiftingExchangeCond`. -/
theorem wmcig_liftingExchangeCond [DecidableEq N] [DecidableEq J] {K : ℕ}
    {covers : N → Finset J} {profit : J → ℝ} (hp : ∀ j, 0 ≤ profit j) (S : Finset N)
    {a b : Fin K → N} (hcov : ∀ k, covers (a k) ⊆ covers (b k)) :
    LiftingExchangeCond (wmcigObj covers profit) S a b :=
  (liftingExchangeCond_of_marginalReturn_singleton_eq_zero (wmcigObj_monotone hp)
    (wmcigObj_submodular hp) S fun k ↦
      wmcig_marginalReturn_singleton_eq_zero_of_subset profit (hcov k)).1

end Wmcig

/-! ### Cardinality-constrained feasibility helpers -/

section CardinalityConstraints

variable {N : Type*}

/-- Unit knapsack weight vector `c () i = 1` modeling a single cardinality constraint. -/
def unitCost : Unit → N → ℝ :=
  fun _ _ ↦ 1

/-- Definitional formula for `unitCost`. -/
theorem unitCost_def : (unitCost : Unit → N → ℝ) = fun _ _ ↦ 1 := by rfl

@[simp] theorem unitCost_apply (u : Unit) (i : N) : unitCost u i = 1 := by rfl

/-- Single-row budget vector mapping `()` to `(B : ℝ)`. -/
def cardBudget (B : ℕ) : Unit → ℝ :=
  fun _ ↦ (B : ℝ)

/-- Definitional formula for `cardBudget`. -/
theorem cardBudget_def (B : ℕ) : cardBudget B = fun _ ↦ (B : ℝ) := by rfl

@[simp] theorem cardBudget_apply (B : ℕ) (u : Unit) : cardBudget B u = (B : ℝ) := by rfl

/-- Knapsack feasibility under `unitCost` and `cardBudget B` is equivalent to `S.card ≤ B`. -/
theorem isKnapsackFeasible_unitCost_iff {B : ℕ} {S : Finset N} :
    IsKnapsackFeasible (unitCost (N := N)) (cardBudget B) S ↔ S.card ≤ B := by
  rw [isKnapsackFeasible_iff]
  simp only [unitCost_apply, cardBudget_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.cast_le, Unique.forall_iff]

/-- Single-row all-ones leader constraint matrix modeling a leader cardinality budget. -/
def cardLeaderMatrix : Matrix Unit N ℝ :=
  fun _ _ ↦ 1

/-- Definitional formula for `cardLeaderMatrix`. -/
theorem cardLeaderMatrix_def : (cardLeaderMatrix : Matrix Unit N ℝ) = fun _ _ ↦ 1 := by rfl

@[simp] theorem cardLeaderMatrix_apply (u : Unit) (i : N) : cardLeaderMatrix u i = 1 := by rfl

/-- Leader feasibility under `cardLeaderMatrix` and `cardBudget k` is equivalent to `x` being
binary and interdicting at most `k` items. -/
theorem isLeaderFeasible_card_iff [Fintype N] {k : ℕ} {x : N → ℝ} :
    IsLeaderFeasible (cardLeaderMatrix (N := N)) (cardBudget k) x ↔
      IsBinaryVec x ∧ (interdictedSet x).card ≤ k := by
  classical
  rw [isLeaderFeasible_iff]
  refine and_congr_right fun hx ↦ ?_
  have hmul : (cardLeaderMatrix (N := N)).mulVec x () = ((interdictedSet x).card : ℝ) := by
    rw [Matrix.mulVec, dotProduct]
    simp only [cardLeaderMatrix_apply, one_mul]
    have hsum :=
      IsBinaryVec.sum_mul_eq_sum_inter_interdictedSet hx Finset.univ (fun _ : N ↦ (1 : ℝ))
    simp only [one_mul, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum
  constructor
  · intro hle
    have h := hle ()
    rw [hmul, cardBudget_apply] at h
    exact Nat.cast_le.mp h
  · intro hcard u
    cases u
    rw [hmul, cardBudget_apply]
    exact Nat.cast_le.mpr hcard

/-- Leader feasibility under `cardLeaderMatrix` and `cardBudget k` is equivalent to `x` being
binary and satisfying `∑ i : N, x i ≤ k`. -/
theorem isLeaderFeasible_card_iff_sum_le [Fintype N] {k : ℕ} {x : N → ℝ} :
    IsLeaderFeasible (cardLeaderMatrix (N := N)) (cardBudget k) x ↔
      IsBinaryVec x ∧ ∑ i : N, x i ≤ (k : ℝ) := by
  rw [isLeaderFeasible_iff]
  refine and_congr_right fun _ ↦ ?_
  have hmul : (cardLeaderMatrix (N := N)).mulVec x () = ∑ i : N, x i := by
    rw [Matrix.mulVec, dotProduct]
    simp only [cardLeaderMatrix_apply, one_mul]
  constructor
  · intro hle
    have h := hle ()
    rwa [hmul, cardBudget_apply] at h
  · intro hsum u
    cases u
    rw [hmul, cardBudget_apply]
    exact hsum

/-- Under a monotone objective `z` and cardinality budget `B`, some optimal follower solution
under binary interdiction vector `x` attains the cardinality `min B (availableSet x).card`. -/
theorem exists_isFollowerFeasible_card_eq_followerValue [Fintype N]
    {z : Finset N → ℝ} (hmono : Monotone z) (B : ℕ) {x : N → ℝ} (hx : IsBinaryVec x) :
    ∃ S, IsFollowerFeasible (unitCost (N := N)) (cardBudget B) x S ∧
      S.card = min B (availableSet x).card ∧
      z S = followerValue z unitCost (cardBudget B) x := by
  classical
  have hne : (followerFeasibleFinset (unitCost (N := N)) (cardBudget B) x).Nonempty :=
    followerFeasibleFinset_nonempty_of_nonneg (fun _ ↦ Nat.cast_nonneg B) x
  obtain ⟨S₀, hS₀, hzS₀⟩ := exists_isFollowerFeasible_eq_followerValue (z := z) hne
  have hstep : ∀ (d : ℕ) (S : Finset N),
      IsFollowerFeasible (unitCost (N := N)) (cardBudget B) x S →
      z S = followerValue z unitCost (cardBudget B) x →
      min B (availableSet x).card - S.card = d →
      ∃ T, IsFollowerFeasible (unitCost (N := N)) (cardBudget B) x T ∧
        T.card = min B (availableSet x).card ∧
        z T = followerValue z unitCost (cardBudget B) x := by
    intro d
    induction d with
    | zero =>
      intro S hS hzS hdiff
      have hsub : S ⊆ availableSet x :=
        (IsBinaryVec.subset_availableSet_iff_disjoint hx).mpr hS.disjoint
      have hcardA : S.card ≤ (availableSet x).card := Finset.card_le_card hsub
      have hcardB : S.card ≤ B := isKnapsackFeasible_unitCost_iff.mp hS.isKnapsackFeasible
      have hle : S.card ≤ min B (availableSet x).card := le_min hcardB hcardA
      have hge : min B (availableSet x).card ≤ S.card := by omega
      exact ⟨S, hS, le_antisymm hle hge, hzS⟩
    | succ d ih =>
      intro S hS hzS hdiff
      have hsub : S ⊆ availableSet x :=
        (IsBinaryVec.subset_availableSet_iff_disjoint hx).mpr hS.disjoint
      have hcardA : S.card ≤ (availableSet x).card := Finset.card_le_card hsub
      have hcardB : S.card ≤ B := isKnapsackFeasible_unitCost_iff.mp hS.isKnapsackFeasible
      have hle : S.card ≤ min B (availableSet x).card := le_min hcardB hcardA
      have hlt : S.card < min B (availableSet x).card :=
        Nat.lt_of_le_of_ne hle fun hEq ↦ by rw [hEq, Nat.sub_self] at hdiff; cases hdiff
      have hltA : S.card < (availableSet x).card := lt_of_lt_of_le hlt (min_le_right _ _)
      have hltB : S.card < B := lt_of_lt_of_le hlt (min_le_left _ _)
      have hne_sdiff : (availableSet x \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsup : availableSet x ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hleA : (availableSet x).card ≤ S.card := Finset.card_le_card hsup
        omega
      obtain ⟨i, hi⟩ := hne_sdiff
      rcases Finset.mem_sdiff.mp hi with ⟨hiA, hiS⟩
      let S' : Finset N := insert i S
      have hS'sub : S' ⊆ availableSet x := Finset.insert_subset_iff.mpr ⟨hiA, hsub⟩
      have hS'disj : Disjoint S' (interdictedSet x) :=
        (IsBinaryVec.subset_availableSet_iff_disjoint hx).mp hS'sub
      have hS'card : S'.card ≤ B := by
        rw [Finset.card_insert_of_notMem hiS]
        exact hltB
      have hS'feas : IsFollowerFeasible (unitCost (N := N)) (cardBudget B) x S' :=
        isFollowerFeasible_iff.mpr ⟨hS'disj, isKnapsackFeasible_unitCost_iff.mpr hS'card⟩
      have hzS' : z S' = followerValue z unitCost (cardBudget B) x := by
        have hle' : z S' ≤ followerValue z unitCost (cardBudget B) x := le_followerValue hS'feas
        have hge' : followerValue z unitCost (cardBudget B) x ≤ z S' := by
          rw [← hzS]
          exact hmono (Finset.subset_insert i S)
        exact le_antisymm hle' hge'
      have hdiff' : min B (availableSet x).card - S'.card = d := by
        rw [Finset.card_insert_of_notMem hiS]
        omega
      exact ih S' hS'feas hzS' hdiff'
  exact hstep (min B (availableSet x).card - S₀.card) S₀ hS₀ hzS₀ rfl

end CardinalityConstraints

/-! ### Compact MIBLP formulation of WMCIG -/

section WmcigMiblp

variable {N J : Type*}

/-- Feasibility of follower variables `(y, zVar)` in the compact MIBLP formulation of WMCIG
for interdiction vector `x`, facility budget `B`, and coverage map `covers`. -/
def IsWmcigMiblpFollowerFeasible [Fintype N] [DecidableEq J] (covers : N → Finset J) (B : ℕ)
    (x : N → ℝ) (y : N → ℝ) (zVar : J → ℝ) : Prop :=
  IsBinaryVec y ∧ IsBinaryVec zVar ∧ (∑ i : N, y i ≤ (B : ℝ)) ∧
    (∀ j : J, zVar j ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ j ∈ covers i), y i) ∧
    (∀ i : N, y i ≤ 1 - x i)

/-- Definitional equality for `IsWmcigMiblpFollowerFeasible`. -/
theorem isWmcigMiblpFollowerFeasible_def [Fintype N] [DecidableEq J] (covers : N → Finset J)
    (B : ℕ) (x : N → ℝ) (y : N → ℝ) (zVar : J → ℝ) :
    IsWmcigMiblpFollowerFeasible covers B x y zVar =
      (IsBinaryVec y ∧ IsBinaryVec zVar ∧ (∑ i : N, y i ≤ (B : ℝ)) ∧
        (∀ j : J, zVar j ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ j ∈ covers i), y i) ∧
        (∀ i : N, y i ≤ 1 - x i)) := by rfl

@[simp] theorem isWmcigMiblpFollowerFeasible_iff [Fintype N] [DecidableEq J]
    {covers : N → Finset J} {B : ℕ} {x y : N → ℝ} {zVar : J → ℝ} :
    IsWmcigMiblpFollowerFeasible covers B x y zVar ↔
      IsBinaryVec y ∧ IsBinaryVec zVar ∧ (∑ i : N, y i ≤ (B : ℝ)) ∧
        (∀ j : J, zVar j ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ j ∈ covers i), y i) ∧
        (∀ i : N, y i ≤ 1 - x i) := by rfl

/-- Linear follower objective `∑ j : J, profit j * zVar j` in the compact MIBLP formulation of
WMCIG. -/
def wmcigMiblpObj [Fintype J] (profit : J → ℝ) (zVar : J → ℝ) : ℝ :=
  ∑ j : J, profit j * zVar j

/-- Definitional formula for `wmcigMiblpObj`. -/
theorem wmcigMiblpObj_def [Fintype J] (profit : J → ℝ) (zVar : J → ℝ) :
    wmcigMiblpObj profit zVar = ∑ j : J, profit j * zVar j := by rfl

/-- Optimal follower value of the compact MIBLP formulation of WMCIG for interdiction vector
`x`, facility budget `B`, coverage map `covers`, and customer profits `profit`. -/
noncomputable def wmcigMiblpFollowerValue [Fintype N] [Fintype J] [DecidableEq J]
    (covers : N → Finset J) (profit : J → ℝ) (B : ℕ) (x : N → ℝ) : ℝ :=
  sSup {v | ∃ y zVar, IsWmcigMiblpFollowerFeasible covers B x y zVar ∧
    v = wmcigMiblpObj profit zVar}

/-- Definitional formula for `wmcigMiblpFollowerValue`. -/
theorem wmcigMiblpFollowerValue_def [Fintype N] [Fintype J] [DecidableEq J]
    (covers : N → Finset J) (profit : J → ℝ) (B : ℕ) (x : N → ℝ) :
    wmcigMiblpFollowerValue covers profit B x =
      sSup {v | ∃ y zVar, IsWmcigMiblpFollowerFeasible covers B x y zVar ∧
        v = wmcigMiblpObj profit zVar} := by rfl

/-- Optimal outer bilevel value of the compact MIBLP formulation of WMCIG under leader
cardinality budget `k` and follower facility budget `B`. -/
noncomputable def wmcigMiblpValue [Fintype N] [Fintype J] [DecidableEq J]
    (covers : N → Finset J) (profit : J → ℝ) (k B : ℕ) : ℝ :=
  sInf (wmcigMiblpFollowerValue covers profit B ''
    {x | IsBinaryVec x ∧ ∑ i : N, x i ≤ (k : ℝ)})

/-- Definitional formula for `wmcigMiblpValue`. -/
theorem wmcigMiblpValue_def [Fintype N] [Fintype J] [DecidableEq J]
    (covers : N → Finset J) (profit : J → ℝ) (k B : ℕ) :
    wmcigMiblpValue covers profit k B =
      sInf (wmcigMiblpFollowerValue covers profit B ''
        {x | IsBinaryVec x ∧ ∑ i : N, x i ≤ (k : ℝ)}) := by rfl

/-- A leader decision `x` is optimal for the compact MIBLP formulation of WMCIG if `x` is binary,
satisfies `∑ i : N, x i ≤ k`, and minimizes `wmcigMiblpFollowerValue` over all such leader
strategies. -/
def IsWmcigMiblpLeaderOptimal [Fintype N] [Fintype J] [DecidableEq J]
    (covers : N → Finset J) (profit : J → ℝ) (k B : ℕ) (x : N → ℝ) : Prop :=
  (IsBinaryVec x ∧ ∑ i : N, x i ≤ (k : ℝ)) ∧
    ∀ x', IsBinaryVec x' → ∑ i : N, x' i ≤ (k : ℝ) →
      wmcigMiblpFollowerValue covers profit B x ≤ wmcigMiblpFollowerValue covers profit B x'

/-- Definitional equality for `IsWmcigMiblpLeaderOptimal`. -/
theorem isWmcigMiblpLeaderOptimal_def [Fintype N] [Fintype J] [DecidableEq J]
    (covers : N → Finset J) (profit : J → ℝ) (k B : ℕ) (x : N → ℝ) :
    IsWmcigMiblpLeaderOptimal covers profit k B x =
      ((IsBinaryVec x ∧ ∑ i : N, x i ≤ (k : ℝ)) ∧
        ∀ x', IsBinaryVec x' → ∑ i : N, x' i ≤ (k : ℝ) →
          wmcigMiblpFollowerValue covers profit B x ≤
            wmcigMiblpFollowerValue covers profit B x') := by rfl

@[simp] theorem isWmcigMiblpLeaderOptimal_iff [Fintype N] [Fintype J] [DecidableEq J]
    {covers : N → Finset J} {profit : J → ℝ} {k B : ℕ} {x : N → ℝ} :
    IsWmcigMiblpLeaderOptimal covers profit k B x ↔
      (IsBinaryVec x ∧ ∑ i : N, x i ≤ (k : ℝ)) ∧
        ∀ x', IsBinaryVec x' → ∑ i : N, x' i ≤ (k : ℝ) →
          wmcigMiblpFollowerValue covers profit B x ≤
            wmcigMiblpFollowerValue covers profit B x' := by rfl

/-- Exact equivalence between the compact MIBLP follower problem of WMCIG and the
cardinality-constrained set-function follower value `followerValue`. -/
theorem isGreatest_wmcigMiblp_eq_followerValue [Fintype N] [Fintype J]
    [DecidableEq J] {covers : N → Finset J} {profit : J → ℝ} {B : ℕ} {x : N → ℝ}
    (hp : ∀ j, 0 ≤ profit j) (hx : IsBinaryVec x) :
    IsGreatest
      {v | ∃ y zVar, IsWmcigMiblpFollowerFeasible covers B x y zVar ∧
        v = wmcigMiblpObj profit zVar}
      (followerValue (wmcigObj covers profit) unitCost (cardBudget B) x) := by
  classical
  have hne : (followerFeasibleFinset (unitCost (N := N)) (cardBudget B) x).Nonempty :=
    followerFeasibleFinset_nonempty_of_nonneg (fun _ ↦ Nat.cast_nonneg B) x
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS, hval⟩ :=
      exists_isFollowerFeasible_eq_followerValue (z := wmcigObj covers profit) hne
    let y : N → ℝ := fun i ↦ if i ∈ S then 1 else 0
    let zVar : J → ℝ := fun j ↦ if j ∈ wmcigCovered covers S then 1 else 0
    refine ⟨y, zVar, ?_, ?_⟩
    · refine ⟨isBinaryVec_indicator S, isBinaryVec_indicator (wmcigCovered covers S), ?_, ?_, ?_⟩
      · have hcard : S.card ≤ B := isKnapsackFeasible_unitCost_iff.mp hS.isKnapsackFeasible
        have hsumy : ∑ i : N, y i = (S.card : ℝ) := by
          simp [y]
        rw [hsumy]
        exact Nat.cast_le.mpr hcard
      · intro j
        by_cases hj : j ∈ wmcigCovered covers S
        · obtain ⟨i₀, hi₀S, hji₀⟩ := mem_wmcigCovered_iff.mp hj
          have hi₀mem : i₀ ∈ Finset.univ.filter (fun i ↦ j ∈ covers i) := by
            simp [hji₀]
          have hle : y i₀ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ j ∈ covers i), y i :=
            Finset.single_le_sum (f := y)
              (fun i _ ↦ IsBinaryVec.nonneg (isBinaryVec_indicator S) i) hi₀mem
          have hz1 : zVar j = 1 := ite_eq_left hj
          have hy1 : y i₀ = 1 := ite_eq_left hi₀S
          rw [hz1, ← hy1]
          exact hle
        · simp only [zVar, hj, ↓reduceIte]
          exact Finset.sum_nonneg fun i _ ↦ IsBinaryVec.nonneg (isBinaryVec_indicator S) i
      · intro i
        by_cases hiS : i ∈ S
        · have hnot : i ∉ interdictedSet x := Finset.disjoint_left.mp hS.disjoint hiS
          rw [(IsBinaryVec.notMem_interdictedSet_iff hx).mp hnot]
          simp [y, hiS]
        · simp only [y, hiS, ↓reduceIte]
          exact IsBinaryVec.sub_nonneg hx i
    · rw [← hval, wmcigMiblpObj_def, wmcigObj_def]
      symm
      calc
        ∑ j : J, profit j * zVar j =
            ∑ j : J, if j ∈ wmcigCovered covers S then profit j else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j ∈ wmcigCovered covers S <;> simp only [zVar, hj, ↓reduceIte, mul_one,
            mul_zero]
        _ = ∑ j ∈ wmcigCovered covers S, profit j := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
  · rintro _ ⟨y, zVar, hyz, rfl⟩
    rcases isWmcigMiblpFollowerFeasible_iff.mp hyz with ⟨hy, hz, hsumB, hcov, hlink⟩
    let S : Finset N := interdictedSet y
    have hdisj : Disjoint S (interdictedSet x) := by
      rw [Finset.disjoint_left]
      intro i hiS hix
      have hy1 : y i = 1 := mem_interdictedSet_iff.mp hiS
      have hx1 : x i = 1 := mem_interdictedSet_iff.mp hix
      linarith [hlink i]
    have hcard : S.card ≤ B := by
      have hsumy : ∑ i : N, y i = (S.card : ℝ) := by
        have h :=
          IsBinaryVec.sum_mul_eq_sum_inter_interdictedSet hy Finset.univ (fun _ : N ↦ (1 : ℝ))
        simpa [S] using h
      exact Nat.cast_le.mp (hsumy ▸ hsumB)
    have hSfeas : IsFollowerFeasible (unitCost (N := N)) (cardBudget B) x S :=
      isFollowerFeasible_iff.mpr ⟨hdisj, isKnapsackFeasible_unitCost_iff.mpr hcard⟩
    have hobj : wmcigMiblpObj profit zVar ≤ wmcigObj covers profit S := by
      rw [wmcigMiblpObj_def, wmcigObj_def]
      calc
        ∑ j : J, profit j * zVar j ≤
            ∑ j : J, if j ∈ wmcigCovered covers S then profit j else 0 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : j ∈ wmcigCovered covers S
          · simp only [hj, ↓reduceIte]
            exact mul_le_of_le_one_right (hp j) (IsBinaryVec.le_one hz j)
          · simp only [hj, ↓reduceIte]
            have hsum0 : ∑ i ∈ Finset.univ.filter (fun i ↦ j ∈ covers i), y i = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              have hji : j ∈ covers i := (Finset.mem_filter.mp hi).2
              have hinot : i ∉ S := fun hiS ↦ hj (mem_wmcigCovered_iff.mpr ⟨i, hiS, hji⟩)
              exact (IsBinaryVec.notMem_interdictedSet_iff hy).mp hinot
            have hzle0 : zVar j ≤ 0 := hsum0 ▸ hcov j
            have hz0 : zVar j = 0 := le_antisymm hzle0 (IsBinaryVec.nonneg hz j)
            rw [hz0, mul_zero]
        _ = ∑ j ∈ wmcigCovered covers S, profit j := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hobj.trans (le_followerValue (z := wmcigObj covers profit) hSfeas)

/-- Under nonnegative customer profits, the compact MIBLP follower optimal value
`wmcigMiblpFollowerValue` equals `followerValue (wmcigObj covers profit) unitCost (cardBudget B)`
for every binary leader vector `x`. -/
theorem wmcigMiblpFollowerValue_eq_followerValue [Fintype N] [Fintype J] [DecidableEq J]
    {covers : N → Finset J} {profit : J → ℝ} {B : ℕ} {x : N → ℝ}
    (hp : ∀ j, 0 ≤ profit j) (hx : IsBinaryVec x) :
    wmcigMiblpFollowerValue covers profit B x =
      followerValue (wmcigObj covers profit) unitCost (cardBudget B) x := by
  rw [wmcigMiblpFollowerValue_def]
  exact (isGreatest_wmcigMiblp_eq_followerValue hp hx).csSup_eq

/-- For every binary leader vector `x`, `wmcigMiblpFollowerValue covers profit B x` attains the
greatest objective value over all MIBLP-feasible follower variables `(y, zVar)`. -/
theorem isGreatest_wmcigMiblpFollowerValue [Fintype N] [Fintype J] [DecidableEq J]
    (covers : N → Finset J) (profit : J → ℝ) (B : ℕ) {x : N → ℝ} (hx : IsBinaryVec x) :
    IsGreatest
      {v | ∃ y zVar, IsWmcigMiblpFollowerFeasible covers B x y zVar ∧
        v = wmcigMiblpObj profit zVar}
      (wmcigMiblpFollowerValue covers profit B x) := by
  classical
  let S : Set ℝ :=
    {v | ∃ y zVar, IsWmcigMiblpFollowerFeasible covers B x y zVar ∧
      v = wmcigMiblpObj profit zVar}
  have hSne : S.Nonempty := by
    refine ⟨0, 0, 0, isWmcigMiblpFollowerFeasible_iff.mpr ?_, ?_⟩
    · refine ⟨isBinaryVec_zero, isBinaryVec_zero, by simp, fun _ ↦ by simp, fun i ↦ ?_⟩
      simpa using IsBinaryVec.sub_nonneg hx i
    · simp [wmcigMiblpObj_def]
  let img : Finset ℝ :=
    (Finset.univ : Finset (Finset J)).image
      fun T ↦ wmcigMiblpObj profit (fun j ↦ if j ∈ T then (1 : ℝ) else 0)
  have hSsub : S ⊆ (img : Set ℝ) := by
    rintro _ ⟨y, zVar, hyz, rfl⟩
    have hz : IsBinaryVec zVar := (isWmcigMiblpFollowerFeasible_iff.mp hyz).2.1
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨interdictedSet zVar, Finset.mem_univ _, ?_⟩)
    rw [← IsBinaryVec.eq_indicator_interdictedSet hz]
  have hSfin : S.Finite := img.finite_toSet.subset hSsub
  have hFne : hSfin.toFinset.Nonempty := by
    obtain ⟨v, hv⟩ := hSne
    exact ⟨v, hSfin.mem_toFinset.mpr hv⟩
  have hmax : IsGreatest S (hSfin.toFinset.max' hFne) := by
    simpa only [hSfin.coe_toFinset] using hSfin.toFinset.isGreatest_max' hFne
  rw [wmcigMiblpFollowerValue_def, hmax.csSup_eq]
  exact hmax

/-- `wmcigMiblpValue covers profit k B` is the least value of `wmcigMiblpFollowerValue` over all
binary leader vectors satisfying `∑ i : N, x i ≤ k`. -/
theorem isLeast_wmcigMiblpValue [Fintype N] [Fintype J] [DecidableEq J]
    (covers : N → Finset J) (profit : J → ℝ) (k B : ℕ) :
    IsLeast
      (wmcigMiblpFollowerValue covers profit B ''
        {x | IsBinaryVec x ∧ ∑ i : N, x i ≤ (k : ℝ)})
      (wmcigMiblpValue covers profit k B) := by
  classical
  let T : Set ℝ :=
    wmcigMiblpFollowerValue covers profit B '' {x | IsBinaryVec x ∧ ∑ i : N, x i ≤ (k : ℝ)}
  have hTne : T.Nonempty :=
    ⟨wmcigMiblpFollowerValue covers profit B 0, 0, ⟨isBinaryVec_zero, by simp⟩, rfl⟩
  let img : Finset ℝ :=
    (Finset.univ : Finset (Finset N)).image
      fun D ↦ wmcigMiblpFollowerValue covers profit B (fun i ↦ if i ∈ D then (1 : ℝ) else 0)
  have hTsub : T ⊆ (img : Set ℝ) := by
    rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨interdictedSet x, Finset.mem_univ _, ?_⟩)
    rw [← IsBinaryVec.eq_indicator_interdictedSet hx]
  have hTfin : T.Finite := img.finite_toSet.subset hTsub
  have hFne : hTfin.toFinset.Nonempty := by
    obtain ⟨v, hv⟩ := hTne
    exact ⟨v, hTfin.mem_toFinset.mpr hv⟩
  have hmin : IsLeast T (hTfin.toFinset.min' hFne) := by
    simpa only [hTfin.coe_toFinset] using hTfin.toFinset.isLeast_min' hFne
  rw [wmcigMiblpValue_def, hmin.csInf_eq]
  exact hmin

/-- Outer bilevel optimal-value equivalence between the compact MIBLP formulation of WMCIG and the
cardinality-constrained submodular interdiction game under nonnegative customer profits. -/
theorem isLeast_wmcigMiblp_iff [Fintype N] [Fintype J] [DecidableEq J]
    {covers : N → Finset J} {profit : J → ℝ} (hp : ∀ j, 0 ≤ profit j) {k B : ℕ} {v : ℝ} :
    IsLeast
        (wmcigMiblpFollowerValue covers profit B ''
          {x | IsBinaryVec x ∧ ∑ i : N, x i ≤ (k : ℝ)})
        v ↔
      IsLeast
        (followerValue (wmcigObj covers profit) unitCost (cardBudget B) ''
          {x | IsLeaderFeasible (cardLeaderMatrix (N := N)) (cardBudget k) x})
        v := by
  have hset :
      wmcigMiblpFollowerValue covers profit B ''
          {x | IsBinaryVec x ∧ ∑ i : N, x i ≤ (k : ℝ)} =
        followerValue (wmcigObj covers profit) unitCost (cardBudget B) ''
          {x | IsLeaderFeasible (cardLeaderMatrix (N := N)) (cardBudget k) x} := by
    ext w
    constructor
    · rintro ⟨x, ⟨hx, hsum⟩, rfl⟩
      exact ⟨x, isLeaderFeasible_card_iff_sum_le.mpr ⟨hx, hsum⟩,
        (wmcigMiblpFollowerValue_eq_followerValue hp hx).symm⟩
    · rintro ⟨x, hxfeas, rfl⟩
      rcases isLeaderFeasible_card_iff_sum_le.mp hxfeas with ⟨hx, hsum⟩
      exact ⟨x, ⟨hx, hsum⟩, wmcigMiblpFollowerValue_eq_followerValue hp hx⟩
  rw [hset]

/-- Outer bilevel optimal-value equivalence expressed directly via the inner `IsGreatest` MIBLP
follower relation without unfolding `wmcigMiblpFollowerValue`. -/
theorem isLeast_wmcigMiblp_isGreatest_iff [Fintype N] [Fintype J] [DecidableEq J]
    {covers : N → Finset J} {profit : J → ℝ} (hp : ∀ j, 0 ≤ profit j) {k B : ℕ} {v : ℝ} :
    IsLeast
        {w | ∃ x, IsBinaryVec x ∧ ∑ i : N, x i ≤ (k : ℝ) ∧
          IsGreatest
            {u | ∃ y zVar, IsWmcigMiblpFollowerFeasible covers B x y zVar ∧
              u = wmcigMiblpObj profit zVar}
            w}
        v ↔
      IsLeast
        (followerValue (wmcigObj covers profit) unitCost (cardBudget B) ''
          {x | IsLeaderFeasible (cardLeaderMatrix (N := N)) (cardBudget k) x})
        v := by
  have hset :
      {w | ∃ x, IsBinaryVec x ∧ ∑ i : N, x i ≤ (k : ℝ) ∧
          IsGreatest
            {u | ∃ y zVar, IsWmcigMiblpFollowerFeasible covers B x y zVar ∧
              u = wmcigMiblpObj profit zVar}
            w} =
        followerValue (wmcigObj covers profit) unitCost (cardBudget B) ''
          {x | IsLeaderFeasible (cardLeaderMatrix (N := N)) (cardBudget k) x} := by
    ext w
    constructor
    · rintro ⟨x, hx, hsum, hw⟩
      have hfv := isGreatest_wmcigMiblp_eq_followerValue (covers := covers) (B := B) hp hx
      exact ⟨x, isLeaderFeasible_card_iff_sum_le.mpr ⟨hx, hsum⟩, hfv.unique hw⟩
    · rintro ⟨x, hxfeas, rfl⟩
      rcases isLeaderFeasible_card_iff_sum_le.mp hxfeas with ⟨hx, hsum⟩
      exact ⟨x, hx, hsum, isGreatest_wmcigMiblp_eq_followerValue hp hx⟩
  rw [hset]

/-- Under nonnegative customer profits, `wmcigMiblpValue covers profit k B` is the least value of
`followerValue (wmcigObj covers profit) unitCost (cardBudget B)` over all leader-feasible
strategies. -/
theorem isLeast_wmcigMiblpValue_eq_followerValue [Fintype N] [Fintype J] [DecidableEq J]
    {covers : N → Finset J} {profit : J → ℝ} (hp : ∀ j, 0 ≤ profit j) (k B : ℕ) :
    IsLeast
      (followerValue (wmcigObj covers profit) unitCost (cardBudget B) ''
        {x | IsLeaderFeasible (cardLeaderMatrix (N := N)) (cardBudget k) x})
      (wmcigMiblpValue covers profit k B) :=
  (isLeast_wmcigMiblp_iff hp).mp (isLeast_wmcigMiblpValue covers profit k B)

/-- Equivalence of optimal leader strategies between the compact MIBLP formulation of WMCIG and
the cardinality-constrained submodular interdiction game under nonnegative customer profits. -/
theorem isWmcigMiblpLeaderOptimal_iff_isLeaderOptimal [Fintype N] [Fintype J] [DecidableEq J]
    {covers : N → Finset J} {profit : J → ℝ} (hp : ∀ j, 0 ≤ profit j) {k B : ℕ} {x : N → ℝ} :
    IsWmcigMiblpLeaderOptimal covers profit k B x ↔
      IsLeaderOptimal (wmcigObj covers profit) unitCost (cardBudget B)
        (cardLeaderMatrix (N := N)) (cardBudget k) x := by
  rw [isWmcigMiblpLeaderOptimal_iff, isLeaderOptimal_iff, isLeaderFeasible_card_iff_sum_le]
  refine and_congr_right fun ⟨hx, _⟩ ↦ ?_
  constructor
  · intro hopt x' hx'feas
    rcases isLeaderFeasible_card_iff_sum_le.mp hx'feas with ⟨hx', hsum'⟩
    rw [← wmcigMiblpFollowerValue_eq_followerValue hp hx,
      ← wmcigMiblpFollowerValue_eq_followerValue hp hx']
    exact hopt x' hx' hsum'
  · intro hopt x' hx' hsum'
    rw [wmcigMiblpFollowerValue_eq_followerValue hp hx,
      wmcigMiblpFollowerValue_eq_followerValue hp hx']
    exact hopt x' (isLeaderFeasible_card_iff_sum_le.mpr ⟨hx', hsum'⟩)

/-- There exists an optimal leader strategy for the compact MIBLP formulation of WMCIG. -/
theorem exists_isWmcigMiblpLeaderOptimal [Fintype N] [Fintype J] [DecidableEq J]
    (covers : N → Finset J) (profit : J → ℝ) (k B : ℕ) :
    ∃ x, IsWmcigMiblpLeaderOptimal covers profit k B x := by
  obtain ⟨⟨x, ⟨hx, hsum⟩, hval⟩, hlb⟩ := isLeast_wmcigMiblpValue covers profit k B
  refine ⟨x, isWmcigMiblpLeaderOptimal_iff.mpr ⟨⟨hx, hsum⟩, fun x' hx' hsum' ↦ ?_⟩⟩
  rw [hval]
  exact hlb ⟨x', ⟨hx', hsum'⟩, rfl⟩

end WmcigMiblp

/-! ### Bipartite Inference Interdiction Game (BIIG) -/

section Biig

variable {N M : Type*}

/-- Activation probability `p_S(j) = 1 - ∏_{i ∈ S, j ∈ targets i} (1 - prob i)` of target `j`
under item selection `S`. -/
def biigActivation [DecidableEq M] (targets : N → Finset M) (prob : N → ℝ) (S : Finset N)
    (j : M) : ℝ :=
  1 - ∏ i ∈ S.filter (fun i ↦ j ∈ targets i), (1 - prob i)

/-- Definitional formula for `biigActivation`. -/
theorem biigActivation_def [DecidableEq M] (targets : N → Finset M) (prob : N → ℝ) (S : Finset N)
    (j : M) :
    biigActivation targets prob S j =
      1 - ∏ i ∈ S.filter (fun i ↦ j ∈ targets i), (1 - prob i) := by rfl

@[simp] theorem biigActivation_empty [DecidableEq M] (targets : N → Finset M) (prob : N → ℝ)
    (j : M) : biigActivation targets prob ∅ j = 0 := by
  simp [biigActivation_def]

/-- Effect of inserting an item `i ∉ S` on the activation probability of target `j`. -/
theorem biigActivation_insert_of_notMem [DecidableEq N] [DecidableEq M] (targets : N → Finset M)
    (prob : N → ℝ) {i : N} {S : Finset N} (hi : i ∉ S) (j : M) :
    biigActivation targets prob (insert i S) j =
      if j ∈ targets i then
        1 - (1 - prob i) * ∏ r ∈ S.filter (fun r ↦ j ∈ targets r), (1 - prob r)
      else biigActivation targets prob S j := by
  rw [biigActivation_def, biigActivation_def, Finset.filter_insert]
  by_cases hj : j ∈ targets i
  · have hnot : i ∉ S.filter (fun r ↦ j ∈ targets r) := by simp [hi]
    simp [hj, Finset.prod_insert hnot]
  · simp [hj]

/-- Total expected activation objective `z(S) = ∑ j : M, biigActivation targets prob S j` of the
Bipartite Inference Interdiction Game. -/
def biigObj [Fintype M] [DecidableEq M] (targets : N → Finset M) (prob : N → ℝ)
    (S : Finset N) : ℝ :=
  ∑ j : M, biigActivation targets prob S j

/-- Definitional formula for `biigObj`. -/
theorem biigObj_def [Fintype M] [DecidableEq M] (targets : N → Finset M) (prob : N → ℝ)
    (S : Finset N) :
    biigObj targets prob S = ∑ j : M, biigActivation targets prob S j := by rfl

@[simp] theorem biigObj_empty [Fintype M] [DecidableEq M] (targets : N → Finset M)
    (prob : N → ℝ) : biigObj targets prob ∅ = 0 := by
  simp [biigObj_def]

private lemma prod_one_sub_nonneg {prob : N → ℝ} (hp : ∀ r, 0 ≤ prob r ∧ prob r ≤ 1)
    (A : Finset N) : 0 ≤ ∏ r ∈ A, (1 - prob r) :=
  Finset.prod_nonneg fun r _ ↦ sub_nonneg.mpr (hp r).2

private lemma prod_one_sub_le_of_subset {prob : N → ℝ}
    (hp : ∀ r, 0 ≤ prob r ∧ prob r ≤ 1) {A B : Finset N} (hAB : A ⊆ B) :
    ∏ r ∈ B, (1 - prob r) ≤ ∏ r ∈ A, (1 - prob r) := by
  classical
  have hsplit : ∏ r ∈ B, (1 - prob r) =
      (∏ r ∈ A, (1 - prob r)) * ∏ r ∈ B \ A, (1 - prob r) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAB]
  rw [hsplit]
  refine mul_le_of_le_one_right (prod_one_sub_nonneg hp A) ?_
  have hprod_le : ∀ C : Finset N, ∏ r ∈ C, (1 - prob r) ≤ 1 := fun C ↦ by
    induction C using Finset.induction_on with
    | empty => simp
    | @insert r C' hr ih =>
      rw [Finset.prod_insert hr]
      exact (mul_le_of_le_one_left (prod_one_sub_nonneg hp C') (sub_le_self 1 (hp r).1)).trans ih
  exact hprod_le (B \ A)

/-- Exact marginal return of adding item `i ∉ S` in BIIG: it sums, over all targets `j ∈ targets i`,
the probability that `j` is not yet activated by `S` multiplied by `prob i`. -/
theorem biig_marginalReturn_eq [Fintype M] [DecidableEq M] [DecidableEq N]
    (targets : N → Finset M) (prob : N → ℝ) {i : N} {S : Finset N} (hi : i ∉ S) :
    marginalReturn (biigObj targets prob) i S =
      ∑ j ∈ targets i, (∏ r ∈ S.filter (fun r ↦ j ∈ targets r), (1 - prob r)) * prob i := by
  rw [marginalReturn_def, biigObj_def, biigObj_def, ← Finset.sum_sub_distrib]
  have hterm :
      ∑ j : M, (biigActivation targets prob (insert i S) j - biigActivation targets prob S j) =
        ∑ j : M, if j ∈ targets i then
          (∏ r ∈ S.filter (fun r ↦ j ∈ targets r), (1 - prob r)) * prob i else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [biigActivation_insert_of_notMem targets prob hi j]
    by_cases hj : j ∈ targets i
    · simp only [hj, ↓reduceIte, biigActivation_def]
      ring
    · simp [hj]
  rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- When all item activation probabilities lie in `[0, 1]`, `biigObj targets prob` is monotone. -/
theorem biigObj_monotone [Fintype M] [DecidableEq M] {targets : N → Finset M}
    {prob : N → ℝ} (hp : ∀ i, 0 ≤ prob i ∧ prob i ≤ 1) : Monotone (biigObj targets prob) := by
  classical
  rw [monotone_iff_marginalReturn_nonneg]
  intro S i hi
  rw [biig_marginalReturn_eq targets prob hi]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (prod_one_sub_nonneg hp _) (hp i).1

/-- When all item activation probabilities lie in `[0, 1]`, `biigObj targets prob` is
submodular. -/
theorem biigObj_submodular [Fintype M] [DecidableEq M] [DecidableEq N] {targets : N → Finset M}
    {prob : N → ℝ} (hp : ∀ i, 0 ≤ prob i ∧ prob i ≤ 1) :
    TauCeti.IsSubmodular (biigObj targets prob) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST i hiT
  have hiS : i ∉ S := fun h ↦ hiT (hST h)
  rw [biig_marginalReturn_eq targets prob hiT, biig_marginalReturn_eq targets prob hiS]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hp i).1
  exact prod_one_sub_le_of_subset hp (Finset.filter_subset_filter _ hST)

/-- When all item activation probabilities lie in `[0, 1]`, `biigObj targets prob` is a polymatroid
rank function. -/
theorem biigObj_isPolymatroidFn [Fintype M] [DecidableEq M] [DecidableEq N]
    {targets : N → Finset M} {prob : N → ℝ} (hp : ∀ i, 0 ≤ prob i ∧ prob i ≤ 1) :
    IsPolymatroidFn (biigObj targets prob) :=
  ⟨biigObj_empty targets prob, biigObj_monotone hp, biigObj_submodular hp⟩

/-! ### BIIG dominance and lifting exchange inequalities -/

/-- Dominance criterion for BIIG: if item `i` covers every target of item `j` and satisfies
`prob j ≤ prob i`, then `marginalReturn (biigObj targets prob) j S ≤`
`marginalReturn (biigObj targets prob) i S` for every set `S` containing neither `i` nor `j`. -/
theorem biig_marginalReturn_ge_of_subset_of_le [Fintype M] [DecidableEq M] [DecidableEq N]
    {targets : N → Finset M} {prob : N → ℝ} (hp : ∀ r, 0 ≤ prob r ∧ prob r ≤ 1) {i j : N}
    {S : Finset N} (hM : targets j ⊆ targets i) (hprob : prob j ≤ prob i) (hi : i ∉ S)
    (hj : j ∉ S) :
    marginalReturn (biigObj targets prob) j S ≤ marginalReturn (biigObj targets prob) i S := by
  rw [biig_marginalReturn_eq targets prob hj, biig_marginalReturn_eq targets prob hi]
  calc
    ∑ k ∈ targets j, (∏ r ∈ S.filter (fun r ↦ k ∈ targets r), (1 - prob r)) * prob j ≤
        ∑ k ∈ targets j, (∏ r ∈ S.filter (fun r ↦ k ∈ targets r), (1 - prob r)) * prob i :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left hprob (prod_one_sub_nonneg hp _)
    _ ≤ ∑ k ∈ targets i, (∏ r ∈ S.filter (fun r ↦ k ∈ targets r), (1 - prob r)) * prob i :=
      Finset.sum_le_sum_of_subset_of_nonneg hM fun k _ _ ↦
        mul_nonneg (prod_one_sub_nonneg hp _) (hp i).1

/-- Replacing an item `a ∈ S` by a dominating item `b ∉ S` with `targets a ⊆ targets b` and
`prob a ≤ prob b` cannot decrease `biigObj`. -/
theorem biigObj_le_exchange [Fintype M] [DecidableEq M] [DecidableEq N]
    {targets : N → Finset M} {prob : N → ℝ} (hp : ∀ r, 0 ≤ prob r ∧ prob r ≤ 1)
    {S : Finset N} {a b : N} (hM : targets a ⊆ targets b) (hprob : prob a ≤ prob b)
    (ha : a ∈ S) (hb : b ∉ S) :
    biigObj targets prob S ≤ biigObj targets prob (insert b (S.erase a)) := by
  let R : Finset N := S.erase a
  have haR : a ∉ R := Finset.notMem_erase a S
  have hbR : b ∉ R := fun h ↦ hb (Finset.mem_of_mem_erase h)
  have hSR : insert a R = S := Finset.insert_erase ha
  have hdom := biig_marginalReturn_ge_of_subset_of_le hp hM hprob hbR haR
  rw [marginalReturn_def, marginalReturn_def, hSR] at hdom
  linarith

/-- Exchange diminishing-returns condition for BIIG: replacing an item `a ∈ S` by a dominating item
`b ∉ S` with `targets a ⊆ targets b` and `prob a ≤ prob b` cannot increase the marginal return of
any item `i ∉ insert b S`. -/
theorem biig_exchange_marginalReturn_le [Fintype M] [DecidableEq M] [DecidableEq N]
    {targets : N → Finset M} {prob : N → ℝ} (hp : ∀ r, 0 ≤ prob r ∧ prob r ≤ 1) {a b i : N}
    {S : Finset N} (hM : targets a ⊆ targets b) (hprob : prob a ≤ prob b) (ha : a ∈ S)
    (hb : b ∉ S) (hi : i ∉ insert b S) :
    marginalReturn (biigObj targets prob) i (insert b (S.erase a)) ≤
      marginalReturn (biigObj targets prob) i S := by
  have hiS : i ∉ S := fun h ↦ hi (Finset.mem_insert_of_mem h)
  have hib : i ≠ b := fun h ↦ hi (h ▸ Finset.mem_insert_self b S)
  have hiEx : i ∉ insert b (S.erase a) := by
    simp [hib, Finset.mem_erase, hiS]
  rw [biig_marginalReturn_eq targets prob hiEx, biig_marginalReturn_eq targets prob hiS]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (hp i).1
  have hba : b ∉ S.erase a := fun h ↦ hb (Finset.mem_of_mem_erase h)
  by_cases hka : k ∈ targets a
  · have hkb : k ∈ targets b := hM hka
    have haF : a ∈ S.filter (fun r ↦ k ∈ targets r) := Finset.mem_filter.mpr ⟨ha, hka⟩
    have hbF : b ∉ (S.erase a).filter (fun r ↦ k ∈ targets r) := by simp [hba]
    have hfiltS :
        (S.filter (fun r ↦ k ∈ targets r)).erase a =
          (S.erase a).filter (fun r ↦ k ∈ targets r) := by
      ext r; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
    have hprodS :
        ∏ r ∈ S.filter (fun r ↦ k ∈ targets r), (1 - prob r) =
          (1 - prob a) * ∏ r ∈ (S.erase a).filter (fun r ↦ k ∈ targets r), (1 - prob r) := by
      rw [← hfiltS, ← Finset.mul_prod_erase _ _ haF]
    have hprodEx :
        ∏ r ∈ (insert b (S.erase a)).filter (fun r ↦ k ∈ targets r), (1 - prob r) =
          (1 - prob b) * ∏ r ∈ (S.erase a).filter (fun r ↦ k ∈ targets r), (1 - prob r) := by
      rw [Finset.filter_insert, ite_eq_left hkb, Finset.prod_insert hbF]
    rw [hprodEx, hprodS]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hprob 1) (prod_one_sub_nonneg hp _)
  · have hsub :
        S.filter (fun r ↦ k ∈ targets r) ⊆
          (insert b (S.erase a)).filter (fun r ↦ k ∈ targets r) := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrS, hkr⟩
      have hra : r ≠ a := fun h ↦ hka (h ▸ hkr)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hra, hrS⟩), hkr⟩
    exact prod_one_sub_le_of_subset hp hsub

/-- Family-indexed version of the BIIG exchange diminishing-returns condition: if every pair
`(a k, b k)` satisfies `targets (a k) ⊆ targets (b k)` and `prob (a k) ≤ prob (b k)`, then the
exchange inequality holds for every index `k`, set `U` with `a k ∈ U` and `b k ∉ U`, and item
`i ∉ insert (b k) U`. -/
theorem biig_exchange_marginalReturn_le_family [Fintype M] [DecidableEq M] [DecidableEq N]
    {ι : Type*} {targets : N → Finset M} {prob : N → ℝ} (hp : ∀ r, 0 ≤ prob r ∧ prob r ≤ 1)
    {a b : ι → N} (hdom : ∀ k, targets (a k) ⊆ targets (b k) ∧ prob (a k) ≤ prob (b k))
    (k : ι) {U : Finset N} {i : N} (ha : a k ∈ U) (hb : b k ∉ U) (hi : i ∉ insert (b k) U) :
    marginalReturn (biigObj targets prob) i (insert (b k) (U.erase (a k))) ≤
      marginalReturn (biigObj targets prob) i U :=
  biig_exchange_marginalReturn_le hp (hdom k).1 (hdom k).2 ha hb hi

/-- Under activation probabilities in `[0, 1]`, if `b k ∉ S`, `targets (a k) ⊆ targets (b k)`,
and `prob (a k) ≤ prob (b k)` for every `k`, then the BIIG objective satisfies
`LiftingExchangeCond`. -/
theorem biig_liftingExchangeCond [Fintype M] [DecidableEq M] [DecidableEq N] {K : ℕ}
    {targets : N → Finset M} {prob : N → ℝ} (hp : ∀ r, 0 ≤ prob r ∧ prob r ≤ 1)
    (S : Finset N) {a b : Fin K → N} (hbS : ∀ k, b k ∉ S)
    (hdom : ∀ k, targets (a k) ⊆ targets (b k) ∧ prob (a k) ≤ prob (b k)) :
    LiftingExchangeCond (biigObj targets prob) S a b := by
  rw [liftingExchangeCond_iff]
  intro k U haU hbU _ i hi
  rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiU⟩
  have hi_ins : i ∉ insert (b k) U := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun hEq ↦ hbS k (hEq ▸ hiS), hiU⟩
  exact biig_exchange_marginalReturn_le_family hp hdom k haU hbU hi_ins

end Biig

end Papers.arxiv_2103_15788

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

import Mathlib.Tactic.Linarith

/-!
# Submodular Interdiction Games: Dominance Inequalities and Cut Dominance

This module formalizes item dominance inequalities for the leader problem and dominance relations
between basic and improved submodular interdiction cuts (SICs) for nested follower solutions:

* **Item dominance inequalities**: `ItemDominates` characterizes when item `i` dominates item `j`
  in knapsack weights, marginal returns, and leader constraint coefficients. Swapping an
  interdicted dominated item `j` for a non-interdicted dominating item `i` preserves leader
  optimality (`swap_dominance_optimal`), justifying a single dominance inequality `x j ≤ x i`
  (`dominance_ineq_preserves_optimal`) and any acyclic family of dominance inequalities
  (`acyclic_dominance_ineqs_preserve_optimal`).
* **Marginal-return dominance criterion**: for a monotone submodular set function `z`, vanishing
  marginal return `marginalReturn z j {i} = 0` (or `z {i, j} = marginalReturn z i ∅` when
  `z ∅ = 0`) implies `marginalReturn z j S ≤ marginalReturn z i S` for every finite subset `S`
  (`marginalReturn_ge_of_marginalReturn_singleton_eq_zero`,
  `marginalReturn_ge_of_pair_eq_marginalReturn_empty`).
* **Basic interdiction cut comparison for nested sets**: characterizes when the basic SIC for a
  superset `S` dominates that of `S' ⊆ S`. Strict diminishing returns together with a
  leader-feasible strategy interdicting `S \ S'` rules out dominance
  (`basicSIC_not_dominates_of_strict_diminishing`,
  `basicSIC_not_dominates_of_strict_marginalReturn`), whereas modularity across `S \ S'` implies
  dominance on the entire half-space `x ≤ 1` (`basicSIC_dominates_of_modular`), yielding an exact
  equivalence whenever the indicator of `S \ S'` is leader-feasible
  (`basicSIC_dominates_iff_of_indicator_mem`).
* **Improved interdiction cut dominance for ordered prefixes**: extending an item ordering `σ'`
  to a longer ordering `σ` of which `σ'` is an initial prefix always strengthens (dominates) the
  improved SIC on all vectors `x ≤ 1` (`improvedSIC_prefix_dominates`).

## Main declarations

* `Papers.arxiv_2103_15788.ItemDominates`,
  `Papers.arxiv_2103_15788.swap_dominance_optimal`,
  `Papers.arxiv_2103_15788.dominance_ineq_preserves_optimal`,
  `Papers.arxiv_2103_15788.acyclic_dominance_ineqs_preserve_optimal`: item dominance
  predicate, optimality-preserving swap, single dominance inequality, and simultaneous acyclic
  dominance inequalities.
* `Papers.arxiv_2103_15788.marginalReturn_ge_of_marginalReturn_singleton_eq_zero`,
  `Papers.arxiv_2103_15788.marginalReturn_ge_of_pair_eq_marginalReturn_empty`:
  sufficient marginal-return dominance criteria for monotone submodular functions.
* `Papers.arxiv_2103_15788.basicSIC_dominates_of_modular`,
  `Papers.arxiv_2103_15788.basicSIC_not_dominates_of_strict_diminishing`,
  `Papers.arxiv_2103_15788.basicSIC_not_dominates_of_strict_marginalReturn`,
  `Papers.arxiv_2103_15788.basicSIC_dominates_iff_of_indicator_mem`: dominance and
  non-dominance of basic SICs for nested subsets.
* `Papers.arxiv_2103_15788.improvedSIC_prefix_dominates`: dominance of improved SICs
  under prefix-preserving extensions of an item ordering.

## Source correspondence

Formalizes Section 4.1 and Section 4.2 of Tanınmış and Sinnl (arXiv:2103.15788):

* ``: `ItemDominates`, `swap_dominance_optimal`,
  `dominance_ineq_preserves_optimal`, `acyclic_dominance_ineqs_preserve_optimal`.
* ``: `marginalReturn_ge_of_marginalReturn_singleton_eq_zero`,
  `marginalReturn_ge_of_pair_eq_marginalReturn_empty`.
* ``: `basicSIC_dominates_of_modular`,
  `basicSIC_not_dominates_of_strict_diminishing`,
  `basicSIC_not_dominates_of_strict_marginalReturn`,
  `basicSIC_dominates_iff_of_indicator_mem`.
* ``: `improvedSIC_prefix_dominates`.

## Formalization Notes

* In ``, the paper rules out only 2-cycles (`x_j ≥ x_i` not already
  present) when adding multiple dominance inequalities simultaneously; a directed cycle of length
  `≥ 3` of mutually substituting items with a budget allowing only a proper subset to be
  interdicted can eliminate all optimal solutions. Here
  `acyclic_dominance_ineqs_preserve_optimal` states the acyclicity hypothesis explicitly via
  irreflexivity of `Relation.TransGen`.
* In ``, the compiled statement writes "non-decreasing and monotone"
  where "non-decreasing and submodular" is intended (the proof invokes submodularity), and omits
  the normalization hypothesis `z ∅ = 0` used in its proof. Both the sharp unnormalized form
  (`marginalReturn z j {i} = 0`) and the normalized form (`z ∅ = 0` and
  `z {i, j} = marginalReturn z i ∅`) are formalized here.
* In ``, the paper states unconditionally that the basic SIC for `S` does not
  dominate that for `S' ⊂ S`. Its proof implicitly requires both that some leader-feasible vector
  interdicts `S \ S'` and that the submodular upper bound is strict
  (`z S - z S' < ∑ i ∈ S \ S', marginalReturn z i ∅`). When `z` is modular across `S \ S'`, the
  basic SIC for `S` actually dominates that for `S'` (`basicSIC_dominates_of_modular`); the exact
  necessary and sufficient condition when the indicator of `S \ S'` is leader-feasible is given
  by `basicSIC_dominates_iff_of_indicator_mem`.
-/

public section

namespace Papers.arxiv_2103_15788

/-! ### Item dominance inequalities -/

section DominanceInequalities

variable {ι M N : Type*}

/-- Item `i` dominates item `j` in the submodular interdiction game if `i` has no larger knapsack
weight in every follower constraint, at least as large marginal return on every subset avoiding
`i` and `j`, and no larger coefficient in every leader constraint. -/
def ItemDominates [DecidableEq N] (z : Finset N → ℝ) (c : ι → N → ℝ) (A : Matrix M N ℝ)
    (i j : N) : Prop :=
  (∀ l, c l i ≤ c l j) ∧
    (∀ S : Finset N, i ∉ S → j ∉ S → marginalReturn z j S ≤ marginalReturn z i S) ∧
    (∀ m, A m i ≤ A m j)

/-- Definitional equality for `ItemDominates`. -/
theorem itemDominates_def [DecidableEq N] (z : Finset N → ℝ) (c : ι → N → ℝ) (A : Matrix M N ℝ)
    (i j : N) :
    ItemDominates z c A i j =
      ((∀ l, c l i ≤ c l j) ∧
        (∀ S : Finset N, i ∉ S → j ∉ S → marginalReturn z j S ≤ marginalReturn z i S) ∧
        (∀ m, A m i ≤ A m j)) := by rfl

@[simp] theorem itemDominates_iff [DecidableEq N] {z : Finset N → ℝ} {c : ι → N → ℝ}
    {A : Matrix M N ℝ} {i j : N} :
    ItemDominates z c A i j ↔
      (∀ l, c l i ≤ c l j) ∧
        (∀ S : Finset N, i ∉ S → j ∉ S → marginalReturn z j S ≤ marginalReturn z i S) ∧
        (∀ m, A m i ≤ A m j) := by rfl

namespace ItemDominates

/-- Every follower knapsack constraint assigns item `i` no greater weight than item `j`. -/
theorem weight_le [DecidableEq N] {z : Finset N → ℝ} {c : ι → N → ℝ} {A : Matrix M N ℝ}
    {i j : N} (h : ItemDominates z c A i j) (l : ι) : c l i ≤ c l j := h.1 l

/-- On every subset avoiding `i` and `j`, item `i` has marginal return at least that of `j`. -/
theorem marginalReturn_le [DecidableEq N] {z : Finset N → ℝ} {c : ι → N → ℝ} {A : Matrix M N ℝ}
    {i j : N} (h : ItemDominates z c A i j) {S : Finset N} (hi : i ∉ S) (hj : j ∉ S) :
    marginalReturn z j S ≤ marginalReturn z i S := h.2.1 S hi hj

/-- Every leader constraint assigns item `i` no greater coefficient than item `j`. -/
theorem matrix_le [DecidableEq N] {z : Finset N → ℝ} {c : ι → N → ℝ} {A : Matrix M N ℝ}
    {i j : N} (h : ItemDominates z c A i j) (m : M) : A m i ≤ A m j := h.2.2 m

end ItemDominates

/-- Swapping an interdicted dominated item `j` (`x j = 1`) for a non-interdicted dominating item
`i` (`x i = 0`) preserves leader optimality under nonnegative follower weights and nonempty
knapsack feasible region. -/
theorem swap_dominance_optimal [Fintype N] [DecidableEq N]
    {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {b : M → ℝ}
    {i j : N} (hdom : ItemDominates z c A i j) (hc : ∀ l r, 0 ≤ c l r)
    (hSne : ∃ S, IsKnapsackFeasible c Q S) {x : N → ℝ} (hx : IsLeaderOptimal z c Q A b x)
    (hxi : x i = 0) (hxj : x j = 1) :
    let x' := Function.update (Function.update x i 1) j 0
    IsLeaderOptimal z c Q A b x' ∧ x' i = 1 ∧ x' j = 0 ∧
      interdictedSet x' = insert i ((interdictedSet x).erase j) := by
  intro x'
  have hij : i ≠ j := by
    intro hEq
    rw [hEq] at hxi
    linarith
  have hx'i : x' i = 1 := by simp [x', hij]
  have hx'j : x' j = 0 := by simp [x']
  have hx'_other : ∀ k, k ≠ i → k ≠ j → x' k = x k := fun k hki hkj ↦ by
    simp [x', hki, hkj]
  have hbin' : IsBinaryVec x' := by
    rw [isBinaryVec_iff]
    intro k
    by_cases hkj : k = j
    · subst hkj; exact Or.inl hx'j
    · by_cases hki : k = i
      · subst hki; exact Or.inr hx'i
      · rw [hx'_other k hki hkj]
        exact IsBinaryVec.apply hx.isLeaderFeasible.isBinaryVec k
  have hset : interdictedSet x' = insert i ((interdictedSet x).erase j) := by
    ext k
    simp only [mem_interdictedSet_iff, Finset.mem_insert, Finset.mem_erase]
    by_cases hkj : k = j
    · subst hkj
      simp [hx'j, hij.symm]
    · by_cases hki : k = i
      · subst hki
        simp [hx'i]
      · simp [hx'_other k hki hkj, hki, hkj]
  have hmul' : A.mulVec x' ≤ b := by
    intro m
    have hdiff : A.mulVec x' m - A.mulVec x m = A m i - A m j := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
      have hsub :
          ∑ k : N, A m k * (x' k - x k) =
            ∑ k ∈ ({i, j} : Finset N), A m k * (x' k - x k) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [hx'_other k hk.1 hk.2, sub_self, mul_zero]
      rw [hsub, Finset.sum_pair hij, hx'i, hx'j, hxi, hxj]
      linarith
    have hAxm : A.mulVec x m ≤ b m := hx.isLeaderFeasible.mulVec_le m
    linarith [hdom.matrix_le m]
  have hfeas' : IsLeaderFeasible A b x' := isLeaderFeasible_iff.mpr ⟨hbin', hmul'⟩
  have hval' : followerValue z c Q x' ≤ followerValue z c Q x := by
    obtain ⟨S₀, hS₀⟩ := hSne
    have hempty : IsFollowerFeasible c Q x' ∅ :=
      isFollowerFeasible_iff.mpr
        ⟨Finset.disjoint_empty_left _, hS₀.of_subset hc (Finset.empty_subset S₀)⟩
    have hne' : (followerFeasibleFinset c Q x').Nonempty :=
      ⟨∅, mem_followerFeasibleFinset_iff.mpr hempty⟩
    rw [followerValue_le_iff hne']
    intro S' hS'
    have hiS' : i ∉ S' := by
      have hi_mem : i ∈ interdictedSet x' := mem_interdictedSet_iff.mpr hx'i
      exact fun hi_in ↦ Finset.disjoint_left.mp hS'.disjoint hi_in hi_mem
    by_cases hjS' : j ∈ S'
    · let R := S'.erase j
      let T := insert i R
      have hTknap : IsKnapsackFeasible c Q T :=
        hS'.isKnapsackFeasible.insert_erase_of_le hc hjS' hdom.weight_le
      have hTdisj : Disjoint T (interdictedSet x) := by
        rw [Finset.disjoint_left]
        intro k hkT hkx
        rw [mem_interdictedSet_iff] at hkx
        simp only [T, R, Finset.mem_insert, Finset.mem_erase] at hkT
        rcases hkT with rfl | ⟨hkj, hkS'⟩
        · linarith
        · have hki : k ≠ i := fun hEq ↦ hiS' (hEq ▸ hkS')
          have hkx' : x' k = 1 := by rw [hx'_other k hki hkj]; exact hkx
          exact Finset.disjoint_left.mp hS'.disjoint hkS' (mem_interdictedSet_iff.mpr hkx')
      have hTfeas : IsFollowerFeasible c Q x T := isFollowerFeasible_iff.mpr ⟨hTdisj, hTknap⟩
      have hiR : i ∉ R := fun hi_in ↦ hiS' (Finset.mem_of_mem_erase hi_in)
      have hjR : j ∉ R := Finset.notMem_erase j S'
      have hmr := hdom.marginalReturn_le hiR hjR
      rw [marginalReturn_def, marginalReturn_def, Finset.insert_erase hjS'] at hmr
      exact (by linarith : z S' ≤ z T).trans (le_followerValue hTfeas)
    · have hS'disj : Disjoint S' (interdictedSet x) := by
        rw [Finset.disjoint_left]
        intro k hkS' hkx
        rw [mem_interdictedSet_iff] at hkx
        have hki : k ≠ i := fun hEq ↦ hiS' (hEq ▸ hkS')
        have hkj : k ≠ j := fun hEq ↦ hjS' (hEq ▸ hkS')
        have hkx' : x' k = 1 := by rw [hx'_other k hki hkj]; exact hkx
        exact Finset.disjoint_left.mp hS'.disjoint hkS' (mem_interdictedSet_iff.mpr hkx')
      exact le_followerValue (isFollowerFeasible_iff.mpr ⟨hS'disj, hS'.isKnapsackFeasible⟩)
  have hopt' : IsLeaderOptimal z c Q A b x' :=
    isLeaderOptimal_iff.mpr ⟨hfeas', fun y hy ↦ hval'.trans (hx.le_followerValue hy)⟩
  exact ⟨hopt', hx'i, hx'j, hset⟩

/-- Adding a single valid item-dominance inequality `x j ≤ x i` preserves at least one optimal
leader strategy under nonnegative follower weights and nonempty knapsack feasible region. -/
theorem dominance_ineq_preserves_optimal [Fintype N] [DecidableEq N]
    {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {b : M → ℝ}
    {i j : N} (hdom : ItemDominates z c A i j) (hc : ∀ l r, 0 ≤ c l r)
    (hSne : ∃ S, IsKnapsackFeasible c Q S) (hopt : ∃ x, IsLeaderOptimal z c Q A b x) :
    ∃ x', IsLeaderOptimal z c Q A b x' ∧ x' j ≤ x' i := by
  obtain ⟨x, hx⟩ := hopt
  rcases IsBinaryVec.apply hx.isLeaderFeasible.isBinaryVec i with hxi | hxi
  · rcases IsBinaryVec.apply hx.isLeaderFeasible.isBinaryVec j with hxj | hxj
    · exact ⟨x, hx, by linarith⟩
    · obtain ⟨hopt', hx'i, hx'j, _⟩ := swap_dominance_optimal hdom hc hSne hx hxi hxj
      exact ⟨Function.update (Function.update x i 1) j 0, hopt', by linarith⟩
  · rcases IsBinaryVec.apply hx.isLeaderFeasible.isBinaryVec j with hxj | hxj
    · exact ⟨x, hx, by linarith⟩
    · exact ⟨x, hx, by linarith⟩

/-- Adding any acyclic family `D` of valid item-dominance inequalities `x p.2 ≤ x p.1`
simultaneously preserves at least one optimal leader strategy under nonnegative follower weights
and nonempty knapsack feasible region. -/
theorem acyclic_dominance_ineqs_preserve_optimal [Fintype N] [DecidableEq N]
    {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ} {b : M → ℝ}
    {D : Finset (N × N)} (hD : ∀ p ∈ D, ItemDominates z c A p.1 p.2)
    (hacyc : ∀ a : N, ¬ Relation.TransGen (fun u v ↦ (u, v) ∈ D) a a)
    (hc : ∀ l r, 0 ≤ c l r) (hSne : ∃ S, IsKnapsackFeasible c Q S)
    (hopt : ∃ x, IsLeaderOptimal z c Q A b x) :
    ∃ x', IsLeaderOptimal z c Q A b x' ∧ ∀ p ∈ D, x' p.2 ≤ x' p.1 := by
  classical
  let R : N → N → Prop := fun u v ↦ (u, v) ∈ D
  let reach : N → Finset N := fun u ↦ Finset.univ.filter (fun v ↦ Relation.TransGen R u v)
  let w : N → ℕ := fun u ↦ (reach u).card
  have hw_lt : ∀ {i j : N}, (i, j) ∈ D → w j < w i := by
    intro i j hij
    have hsub : reach j ⊆ reach i := by
      intro v hv
      simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact Relation.TransGen.head hij hv
    have hj_in : j ∈ reach i := by
      simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.TransGen.single hij
    have hj_not : j ∉ reach j := by
      simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hacyc j
    exact Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hj_not (hEq ▸ hj_in)⟩)
  let ind : Finset N → N → ℝ := fun S i ↦ if i ∈ S then 1 else 0
  let F : Finset (Finset N) := Finset.univ.filter (fun S ↦ IsLeaderOptimal z c Q A b (ind S))
  obtain ⟨x₀, hx₀⟩ := hopt
  have hFne : F.Nonempty := by
    refine ⟨interdictedSet x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hEq : ind (interdictedSet x₀) = x₀ :=
      (IsBinaryVec.eq_indicator_interdictedSet hx₀.isLeaderFeasible.isBinaryVec).symm
    rwa [hEq]
  obtain ⟨S, hSF, hSmax⟩ := F.exists_max_image (fun S ↦ ∑ u ∈ S, w u) hFne
  have hx : IsLeaderOptimal z c Q A b (ind S) := (Finset.mem_filter.mp hSF).2
  refine ⟨ind S, hx, fun p hp ↦ ?_⟩
  by_contra hviol
  have hxi : ind S p.1 = 0 := by
    rcases IsBinaryVec.apply hx.isLeaderFeasible.isBinaryVec p.1 with h1 | h1
    · exact h1
    · exfalso
      rcases IsBinaryVec.apply hx.isLeaderFeasible.isBinaryVec p.2 with h2 | h2 <;> linarith
  have hxj : ind S p.2 = 1 := by
    rcases IsBinaryVec.apply hx.isLeaderFeasible.isBinaryVec p.2 with h2 | h2
    · exfalso; linarith
    · exact h2
  obtain ⟨hopt', _, _, hset⟩ := swap_dominance_optimal (hD p hp) hc hSne hx hxi hxj
  let x' := Function.update (Function.update (ind S) p.1 1) p.2 0
  let S' := interdictedSet x'
  have hS'_eq : S' = insert p.1 (S.erase p.2) := by
    simpa [S', x', ind, interdictedSet_indicator] using hset
  have hS'F : S' ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hEq' : ind S' = x' :=
      (IsBinaryVec.eq_indicator_interdictedSet hopt'.isLeaderFeasible.isBinaryVec).symm
    rwa [hEq']
  have hp1_not : p.1 ∉ S := by
    have hnot := (IsBinaryVec.notMem_interdictedSet_iff hx.isLeaderFeasible.isBinaryVec).mpr hxi
    simpa [ind, interdictedSet_indicator] using hnot
  have hp2_mem : p.2 ∈ S := by
    have hmem := mem_interdictedSet_iff.mpr hxj
    simpa [ind, interdictedSet_indicator] using hmem
  have hp1_not_erase : p.1 ∉ S.erase p.2 := fun h ↦ hp1_not (Finset.mem_of_mem_erase h)
  have hsum_S' : ∑ u ∈ S', w u = w p.1 + ∑ u ∈ S.erase p.2, w u := by
    rw [hS'_eq, Finset.sum_insert hp1_not_erase]
  have hsum_S : w p.2 + ∑ u ∈ S.erase p.2, w u = ∑ u ∈ S, w u :=
    Finset.add_sum_erase S w hp2_mem
  have hle : ∑ u ∈ S', w u ≤ ∑ u ∈ S, w u := hSmax S' hS'F
  have hlt : w p.2 < w p.1 := hw_lt hp
  omega

end DominanceInequalities

/-! ### Marginal-return dominance criteria -/

section MarginalReturnDominance

variable {N : Type*} [DecidableEq N]

/-- For a monotone submodular set function `z`, if the marginal return of `j` at `{i}` vanishes,
then item `i` has marginal return at least that of `j` on every finite subset `S`. -/
theorem marginalReturn_ge_of_marginalReturn_singleton_eq_zero {z : Finset N → ℝ}
    (hmono : Monotone z) (hsub : TauCeti.IsSubmodular z) {i j : N}
    (hzero : marginalReturn z j {i} = 0) (S : Finset N) :
    marginalReturn z j S ≤ marginalReturn z i S := by
  have hzero_ins : marginalReturn z j (insert i S) = 0 := by
    refine le_antisymm ?_ (hmono.marginalReturn_nonneg j (insert i S))
    have hsub_ins : ({i} : Finset N) ⊆ insert i S :=
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i S)
    exact (marginalReturn_le_of_subset_of_monotone hmono hsub hsub_ins j).trans (le_of_eq hzero)
  have hle := submodular_le_add_sum_marginalReturn hmono hsub (insert i S) (insert j S)
  have hsum :
      ∑ a ∈ insert j S \ insert i S, marginalReturn z a (insert i S) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at ha
    rcases ha.1 with rfl | haS
    · exact hzero_ins
    · exact (ha.2.2 haS).elim
  rw [hsum, add_zero] at hle
  rw [marginalReturn_def, marginalReturn_def]
  linarith

/-- For a normalized monotone submodular set function `z` (`z ∅ = 0`), if
`z {i, j} = marginalReturn z i ∅`, then `marginalReturn z j S ≤ marginalReturn z i S` for every
finite subset `S`. -/
theorem marginalReturn_ge_of_pair_eq_marginalReturn_empty {z : Finset N → ℝ}
    (hmono : Monotone z) (hsub : TauCeti.IsSubmodular z) (h0 : z ∅ = 0)
    {i j : N} (hpair : z {i, j} = marginalReturn z i ∅) (S : Finset N) :
    marginalReturn z j S ≤ marginalReturn z i S := by
  have hzero : marginalReturn z j {i} = 0 := by
    rw [marginalReturn_def, Finset.pair_comm, hpair, marginalReturn_empty_of_map_empty h0 i,
      sub_self]
  exact marginalReturn_ge_of_marginalReturn_singleton_eq_zero hmono hsub hzero S

end MarginalReturnDominance

/-! ### Dominance of basic and improved interdiction cuts for nested sets -/

section BasicAndImprovedCutDominance

private lemma sum_sub_sum_of_subset {N : Type*} [DecidableEq N] {S' S : Finset N}
    (hSS' : S' ⊆ S) (f : N → ℝ) :
    ∑ i ∈ S, f i = (∑ i ∈ S', f i) + ∑ i ∈ S \ S', f i := by
  have hsplit : S' ∪ (S \ S') = S := Finset.union_sdiff_of_subset hSS'
  conv_lhs => rw [← hsplit]
  exact Finset.sum_union Finset.disjoint_sdiff

/-- When a monotone set function `z` is modular across `S \ S'` (meaning
`z S - z S' = ∑ i ∈ S \ S', marginalReturn z i ∅`) for `S' ⊆ S`, the basic interdiction cut for
`S` dominates the basic interdiction cut for `S'` at every vector `x` with `x ≤ 1`. -/
theorem basicSIC_dominates_of_modular {N : Type*} [DecidableEq N] {z : Finset N → ℝ}
    (hmono : Monotone z) {S' S : Finset N} (hSS' : S' ⊆ S)
    (hmod : z S - z S' = ∑ i ∈ S \ S', marginalReturn z i ∅)
    {x : N → ℝ} (hx : ∀ i, x i ≤ 1) :
    basicSICRhs z S' x ≤ basicSICRhs z S x := by
  rw [basicSICRhs_def, basicSICRhs_def]
  have hsum := sum_sub_sum_of_subset hSS' (fun i ↦ marginalReturn z i ∅ * x i)
  have hle :
      ∑ i ∈ S \ S', marginalReturn z i ∅ * x i ≤ ∑ i ∈ S \ S', marginalReturn z i ∅ := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_of_le_one_right (hmono.marginalReturn_nonneg i ∅) (hx i)
  linarith

/-- If `S' ⊆ S`, some leader-feasible vector interdicts every item in `S \ S'`, and `z` exhibits
strictly diminishing returns across `S \ S'` (`z S - z S' < ∑ i ∈ S \ S', marginalReturn z i ∅`),
then the basic interdiction cut for `S` does not dominate that for `S'` on the leader feasible
region. -/
theorem basicSIC_not_dominates_of_strict_diminishing {M N : Type*} [Fintype N] [DecidableEq N]
    {z : Finset N → ℝ} {A : Matrix M N ℝ} {b : M → ℝ} {S' S : Finset N} (hSS' : S' ⊆ S)
    (hx : ∃ x, IsLeaderFeasible A b x ∧ S \ S' ⊆ interdictedSet x)
    (hstrict : z S - z S' < ∑ i ∈ S \ S', marginalReturn z i ∅) :
    ¬ (∀ y, IsLeaderFeasible A b y → basicSICRhs z S' y ≤ basicSICRhs z S y) := by
  intro hdom
  obtain ⟨x, hxfeas, hxsub⟩ := hx
  have hcut := hdom x hxfeas
  rw [basicSICRhs_def, basicSICRhs_def] at hcut
  have hsum := sum_sub_sum_of_subset hSS' (fun i ↦ marginalReturn z i ∅ * x i)
  have hdiff :
      ∑ i ∈ S \ S', marginalReturn z i ∅ * x i = ∑ i ∈ S \ S', marginalReturn z i ∅ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mem_interdictedSet_iff.mp (hxsub hi), mul_one]
  linarith

/-- For a monotone submodular set function `z` and `S' ⊆ S`, if some leader-feasible vector
interdicts `S \ S'` and some item `i ∈ S \ S'` has strictly smaller marginal return at `S'` than
at `∅`, then the basic interdiction cut for `S` does not dominate that for `S'`. -/
theorem basicSIC_not_dominates_of_strict_marginalReturn {M N : Type*} [Fintype N] [DecidableEq N]
    {z : Finset N → ℝ} (hmono : Monotone z) (hsub : TauCeti.IsSubmodular z)
    {A : Matrix M N ℝ} {b : M → ℝ} {S' S : Finset N} (hSS' : S' ⊆ S)
    (hx : ∃ x, IsLeaderFeasible A b x ∧ S \ S' ⊆ interdictedSet x)
    (hstrict : ∃ i ∈ S \ S', marginalReturn z i S' < marginalReturn z i ∅) :
    ¬ (∀ y, IsLeaderFeasible A b y → basicSICRhs z S' y ≤ basicSICRhs z S y) := by
  refine basicSIC_not_dominates_of_strict_diminishing hSS' hx ?_
  have hupper := submodular_le_add_sum_marginalReturn hmono hsub S' S
  have hlt :
      ∑ i ∈ S \ S', marginalReturn z i S' < ∑ i ∈ S \ S', marginalReturn z i ∅ := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) hstrict
    exact marginalReturn_le_of_subset_of_monotone hmono hsub (Finset.empty_subset S') i
  linarith

/-- For a monotone submodular set function `z` and `S' ⊆ S` such that the indicator of `S \ S'` is
leader-feasible, the basic interdiction cut for `S` dominates that for `S'` over all
leader-feasible strategies if and only if `z` is modular across `S \ S'`. -/
theorem basicSIC_dominates_iff_of_indicator_mem {M N : Type*} [Fintype N] [DecidableEq N]
    {z : Finset N → ℝ} (hmono : Monotone z) (hsub : TauCeti.IsSubmodular z)
    {A : Matrix M N ℝ} {b : M → ℝ} {S' S : Finset N} (hSS' : S' ⊆ S)
    (hmem : IsLeaderFeasible A b (fun i ↦ if i ∈ S \ S' then 1 else 0)) :
    (∀ x, IsLeaderFeasible A b x → basicSICRhs z S' x ≤ basicSICRhs z S x) ↔
      z S - z S' = ∑ i ∈ S \ S', marginalReturn z i ∅ := by
  constructor
  · intro hdom
    have hupper := submodular_le_add_sum_marginalReturn hmono hsub S' S
    have hle_sum :
        ∑ i ∈ S \ S', marginalReturn z i S' ≤ ∑ i ∈ S \ S', marginalReturn z i ∅ :=
      Finset.sum_le_sum fun i _ ↦
        marginalReturn_le_of_subset_of_monotone hmono hsub (Finset.empty_subset S') i
    have hle : z S - z S' ≤ ∑ i ∈ S \ S', marginalReturn z i ∅ := by linarith
    have hge : ∑ i ∈ S \ S', marginalReturn z i ∅ ≤ z S - z S' := by
      refine not_lt.mp fun hlt ↦ ?_
      refine basicSIC_not_dominates_of_strict_diminishing hSS' ?_ hlt hdom
      refine ⟨fun i ↦ if i ∈ S \ S' then 1 else 0, hmem, ?_⟩
      rw [interdictedSet_indicator]
    exact le_antisymm hle hge
  · intro hmod x hx
    exact basicSIC_dominates_of_modular hmono hSS' hmod (IsUnitBoxVec.le_one hx.isUnitBoxVec)

/-- For a monotone set function `z`, an ordering `σ : Fin T → N`, and any prefix length `m ≤ T`,
the improved interdiction cut associated with `σ` dominates the improved interdiction cut
associated with its initial prefix `σ' : Fin m → N` at every vector `x` with `x ≤ 1`. -/
theorem improvedSIC_prefix_dominates {N : Type*} [DecidableEq N] {T m : ℕ} (hm : m ≤ T)
    {z : Finset N → ℝ} (hmono : Monotone z) (σ : Fin T → N) {x : N → ℝ} (hx : ∀ i, x i ≤ 1) :
    let σ' : Fin m → N := fun t ↦ σ (Fin.castLE hm t)
    improvedSICRhs z σ' x ≤ improvedSICRhs z σ x := by
  intro σ'
  rw [improvedSICRhs_def, improvedSICRhs_def]
  have h_img :
      Finset.univ.image σ' =
        (Finset.univ.filter (fun t : Fin T ↦ t.val < m)).image σ := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, σ']
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Fin.castLE hm t, t.isLt, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t.val, ht⟩, rfl⟩
  have h_pref : ∀ t : Fin m, orderedPrefix σ' t = orderedPrefix σ (Fin.castLE hm t) := by
    intro t
    ext a
    simp only [mem_orderedPrefix_iff, σ']
    constructor
    · rintro ⟨s, hst, rfl⟩
      exact ⟨Fin.castLE hm s, hst, rfl⟩
    · rintro ⟨s, hst, rfl⟩
      have hsm : s.val < m := lt_trans hst t.isLt
      exact ⟨⟨s.val, hsm⟩, hst, rfl⟩
  have h_sum_pref :
      ∑ t : Fin m, marginalReturn z (σ' t) (orderedPrefix σ' t) * x (σ' t) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.val < m),
          marginalReturn z (σ t) (orderedPrefix σ t) * x (σ t) := by
    refine Finset.sum_nbij (fun t : Fin m ↦ Fin.castLE hm t) ?_ ?_ ?_ ?_
    · intro t _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩
    · intro a _ b _ hEq
      exact Fin.castLE_injective hm hEq
    · intro s hs
      have hsm : s.val < m := (Finset.mem_filter.mp hs).2
      exact ⟨⟨s.val, hsm⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro t _
      rw [h_pref t]
  have h_ge_eq :
      Finset.univ.filter (fun t : Fin T ↦ m ≤ t.val) =
        Finset.univ.filter (fun t : Fin T ↦ ¬ t.val < m) := by
    ext t
    simp [not_lt]
  have h_split :
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.val < m),
          marginalReturn z (σ t) (orderedPrefix σ t) * x (σ t)) +
        (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ m ≤ t.val),
          marginalReturn z (σ t) (orderedPrefix σ t) * x (σ t)) =
        ∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t) * x (σ t) := by
    rw [h_ge_eq, Finset.sum_filter_add_sum_filter_not]
  have h_sub := sum_marginalReturn_orderedPrefix_sub_prefix z σ m
  rw [← h_img] at h_sub
  have h_le :
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ m ≤ t.val),
          marginalReturn z (σ t) (orderedPrefix σ t) * x (σ t) ≤
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ m ≤ t.val),
          marginalReturn z (σ t) (orderedPrefix σ t) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    exact mul_le_of_le_one_right (hmono.marginalReturn_nonneg _ _) (hx (σ t))
  linarith

end BasicAndImprovedCutDominance

end Papers.arxiv_2103_15788

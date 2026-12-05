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
# Separation Problems and Exact Integer Procedures for Submodular Interdiction Cuts

This module formalizes the separation mixed-integer program `(SEP)` and exact integer separation
characterizations and algorithms from Section 4.3.1 of Tanınmış and Sinnl (arXiv:2103.15788):

* **Separation MIP `(SEP)`**: the two families of Nemhauser-Wolsey-Fisher linearizations
  (`sepCut1Rhs`, `sepCut2Rhs`) on `availableSet x`, the precomputed outer approximation
  `sepCut1ApproxRhs`, feasibility predicates `IsSepMipFeasible` and `IsSepMipApproxFeasible`, cut
  validity (`sepCut1_valid`, `marginalReturn_univ_erase_le_availableSet_erase`,
  `sepCut1_le_sepCut1Approx`, `sepCut1_approx_valid`, `sepCut2_valid`), tightness and integer `y*`
  separation checks (`sepCut1Rhs_self`, `sepCut1ApproxRhs_self`, `sepCut2Rhs_self`,
  `sepCut1Rhs_indicator`, `sepCut2Rhs_indicator`, `le_sepCut1Rhs_indicator_iff`,
  `le_sepCut2Rhs_indicator_iff`, `forall_le_sepCut1Rhs_indicator_iff`,
  `forall_le_sepCut2Rhs_indicator_iff`, `sepMip_cuts_iff_le_of_isBinaryVec`), and equivalence
  between the maximum objective of `(SEP)` (both exact and precomputed) and the follower value
  function (`isGreatest_sepMip_eq_followerValue`, `isGreatest_sepMipApprox_eq_followerValue`). The
  cut-validity theorems and MIP value equivalences hold for general submodular functions `z`
  without requiring monotonicity.
* **Fractional `y*` heuristic in `(SEP)`**: `sepFracHeurPrefixLoop`, `sepFracHeurPrefix`,
  `sepFracHeurOrder`, and `sepFracHeur`, processing an ordering of `availableSet x` in
  non-increasing order of `y` until adding the next item would violate knapsack feasibility, with
  subset (`sepFracHeurPrefix_subset_availableSet`), knapsack-feasibility
  (`sepFracHeurPrefix_isKnapsackFeasible`), follower-feasibility, and prefix-stopping guarantees.
* **Exact integer separation and Algorithms 1--2**: exact evaluation of basic and improved
  submodular interdiction cuts (SICs) on non-interdicted sets (`basicSIC_eq_eval_of_disjoint`,
  `improvedSIC_eq_eval_of_disjoint`), exact iff characterizations of violated basic and improved
  SICs at binary leader solutions (`exists_violated_basicSIC_iff_lt_followerValue`,
  `exists_violated_improvedSIC_iff_lt_followerValue`), the greedy follower algorithm
  (`greedyFollowerLoop`, `greedyFollowerList`) with prefix, no-duplicate, subset,
  knapsack-feasibility, maximality, and per-step optimality guarantees, the enhanced exact integer
  separation procedure (`enhancedIntSeparation`, `enhancedIntSeparation_spec`), and the direct
  bridge connecting `(SEP)` to `followerValue` and Algorithm 2
  (`exists_sepMip_gt_iff_lt_followerValue`, `exists_sepMip_gt_iff_enhancedIntSeparation`).
  Starting the greedy procedures from `∅` uses explicit nonnegative knapsack capacities
  `∀ l, 0 ≤ Q l`.

## Main declarations

* `Papers.arxiv_2103_15788.sepCut1Rhs`,
  `Papers.arxiv_2103_15788.sepCut1ApproxRhs`,
  `Papers.arxiv_2103_15788.sepCut2Rhs`,
  `Papers.arxiv_2103_15788.IsSepMipFeasible`,
  `Papers.arxiv_2103_15788.IsSepMipApproxFeasible`,
  `Papers.arxiv_2103_15788.marginalReturn_univ_erase_le_availableSet_erase`,
  `Papers.arxiv_2103_15788.sepCut1_valid`,
  `Papers.arxiv_2103_15788.sepCut1_le_sepCut1Approx`,
  `Papers.arxiv_2103_15788.sepCut1_approx_valid`,
  `Papers.arxiv_2103_15788.sepCut2_valid`,
  `Papers.arxiv_2103_15788.sepCut1Rhs_self`,
  `Papers.arxiv_2103_15788.sepCut1ApproxRhs_self`,
  `Papers.arxiv_2103_15788.sepCut2Rhs_self`,
  `Papers.arxiv_2103_15788.sepCut1Rhs_indicator`,
  `Papers.arxiv_2103_15788.sepCut2Rhs_indicator`,
  `Papers.arxiv_2103_15788.le_sepCut1Rhs_indicator_iff`,
  `Papers.arxiv_2103_15788.le_sepCut2Rhs_indicator_iff`,
  `Papers.arxiv_2103_15788.forall_le_sepCut1Rhs_indicator_iff`,
  `Papers.arxiv_2103_15788.forall_le_sepCut2Rhs_indicator_iff`,
  `Papers.arxiv_2103_15788.sepMip_cuts_iff_le_of_isBinaryVec`,
  `Papers.arxiv_2103_15788.isGreatest_sepMip_eq_followerValue`,
  `Papers.arxiv_2103_15788.isGreatest_sepMipApprox_eq_followerValue`: separation MIP `(SEP)`,
  precomputed outer approximation, integer `y*` separation check, and equivalence with
  `followerValue`.
* `Papers.arxiv_2103_15788.sepFracHeurPrefixLoop`,
  `Papers.arxiv_2103_15788.sepFracHeurPrefix`,
  `Papers.arxiv_2103_15788.sepFracHeurPrefix_subset_availableSet`,
  `Papers.arxiv_2103_15788.sepFracHeurPrefix_isKnapsackFeasible`,
  `Papers.arxiv_2103_15788.sepFracHeurPrefix_isFollowerFeasible`,
  `Papers.arxiv_2103_15788.sepFracHeurPrefix_eq_take`,
  `Papers.arxiv_2103_15788.sepFracHeurOrder`,
  `Papers.arxiv_2103_15788.sepFracHeur`: fractional `y*` greedy heuristic in `(SEP)`.
* `Papers.arxiv_2103_15788.basicSIC_eq_eval_of_disjoint`,
  `Papers.arxiv_2103_15788.improvedSIC_eq_eval_of_disjoint`,
  `Papers.arxiv_2103_15788.exists_violated_basicSIC_iff_lt_followerValue`,
  `Papers.arxiv_2103_15788.exists_violated_improvedSIC_iff_lt_followerValue`:
  exact integer separation characterizations for basic and improved SICs.
* `Papers.arxiv_2103_15788.greedyCandidates`,
  `Papers.arxiv_2103_15788.greedyFollowerLoop`,
  `Papers.arxiv_2103_15788.greedyFollowerLoop_isPrefix`,
  `Papers.arxiv_2103_15788.greedyFollowerLoop_nodup`,
  `Papers.arxiv_2103_15788.greedyFollowerLoop_subset`,
  `Papers.arxiv_2103_15788.greedyFollowerLoop_isKnapsackFeasible`,
  `Papers.arxiv_2103_15788.greedyFollowerLoop_candidates_empty`,
  `Papers.arxiv_2103_15788.greedyFollowerLoop_step_optimal`,
  `Papers.arxiv_2103_15788.greedyFollowerList`,
  `Papers.arxiv_2103_15788.greedyFollowerList_nodup`,
  `Papers.arxiv_2103_15788.greedyFollowerList_subset`,
  `Papers.arxiv_2103_15788.greedyFollowerList_isKnapsackFeasible`,
  `Papers.arxiv_2103_15788.greedyFollowerList_maximal_on`,
  `Papers.arxiv_2103_15788.greedyFollowerList_step_optimal`,
  `Papers.arxiv_2103_15788.enhancedIntSeparation`,
  `Papers.arxiv_2103_15788.enhancedIntSeparation_spec`,
  `Papers.arxiv_2103_15788.exists_sepMip_gt_iff_lt_followerValue`,
  `Papers.arxiv_2103_15788.exists_sepMip_gt_iff_enhancedIntSeparation`: greedy follower
  heuristic, enhanced exact integer separation, and `(SEP)` bridge.

## Source correspondence

Formalizes Section 4.3.1 of Tanınmış and Sinnl (arXiv:2103.15788):

* ``, ``--``:
  `sepCut1Rhs`, `sepCut1ApproxRhs`, `sepCut2Rhs`, `IsSepMipFeasible`, `IsSepMipApproxFeasible`,
  `marginalReturn_univ_erase_le_availableSet_erase`, `sepCut1_valid`, `sepCut1_le_sepCut1Approx`,
  `sepCut1_approx_valid`, `sepCut2_valid`, `sepCut1Rhs_self`, `sepCut1ApproxRhs_self`,
  `sepCut2Rhs_self`, `sepCut1Rhs_indicator`, `sepCut1ApproxRhs_indicator`,
  `sepCut2Rhs_indicator`, `le_sepCut1Rhs_indicator_iff`, `le_sepCut1ApproxRhs_indicator_iff`,
  `le_sepCut2Rhs_indicator_iff`, `forall_le_sepCut1Rhs_indicator_iff`,
  `forall_le_sepCut1ApproxRhs_indicator_iff`, `forall_le_sepCut2Rhs_indicator_iff`,
  `sepMip_cuts_iff_le_of_isBinaryVec`, `isGreatest_sepMip_eq_followerValue`,
  `isGreatest_sepMipApprox_eq_followerValue`.
* Fractional `y*` heuristic in `(SEP)` (``):
  `sepFracHeurPrefixLoop`, `sepFracHeurPrefix`, `sepFracHeurPrefix_subset_toFinset`,
  `sepFracHeurPrefix_subset_availableSet`, `sepFracHeurPrefix_isKnapsackFeasible`,
  `sepFracHeurPrefix_isFollowerFeasible`, `sepFracHeurPrefix_eq_take`, `sepFracHeurOrder`,
  `sepFracHeur`.
* Exact integer separation (``):
  `basicSIC_eq_eval_of_disjoint`, `improvedSIC_eq_eval_of_disjoint`,
  `exists_violated_basicSIC_iff_lt_followerValue`,
  `exists_violated_improvedSIC_iff_lt_followerValue`.
* ``: `greedyCandidates`, `greedyFollowerLoop`,
  `greedyFollowerLoop_isPrefix`, `greedyFollowerLoop_nodup`, `greedyFollowerLoop_subset`,
  `greedyFollowerLoop_isKnapsackFeasible`, `greedyFollowerLoop_candidates_empty`,
  `greedyFollowerLoop_step_optimal`, `greedyFollowerList`, `greedyFollowerList_nodup`,
  `greedyFollowerList_subset`, `greedyFollowerList_isKnapsackFeasible`,
  `greedyFollowerList_maximal_on`, `greedyFollowerList_step_optimal`.
* ``: `enhancedIntSeparation`, `enhancedIntSeparation_spec`,
  `exists_sepMip_gt_iff_lt_followerValue_of_nonempty`, `exists_sepMip_gt_iff_lt_followerValue`,
  `exists_sepMip_gt_iff_exists_isFollowerFeasible`, `exists_sepMip_gt_iff_violated_basicSIC`,
  `exists_sepMip_gt_iff_violated_improvedSIC`, `exists_sepMip_gt_iff_enhancedIntSeparation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_15788

/-! ### Separation MIP `(SEP)` -/

section SeparationMip

variable {ι N : Type*} [Fintype N] [DecidableEq N]

/-- Right-hand side of the first submodular cut family in `(SEP)` at reference set `S` and
candidate vector `y`, restricted to the available items `availableSet x`. -/
noncomputable def sepCut1Rhs (z : Finset N → ℝ) (x : N → ℝ) (S : Finset N) (y : N → ℝ) : ℝ :=
  z S + ∑ i ∈ availableSet x \ S, marginalReturn z i S * y i -
    ∑ i ∈ S, marginalReturn z i ((availableSet x).erase i) * (1 - y i)

/-- Definitional formula for `sepCut1Rhs`. -/
theorem sepCut1Rhs_def (z : Finset N → ℝ) (x : N → ℝ) (S : Finset N) (y : N → ℝ) :
    sepCut1Rhs z x S y =
      z S + ∑ i ∈ availableSet x \ S, marginalReturn z i S * y i -
        ∑ i ∈ S, marginalReturn z i ((availableSet x).erase i) * (1 - y i) := by rfl

@[simp] theorem sepCut1Rhs_empty (z : Finset N → ℝ) (x : N → ℝ) (y : N → ℝ) :
    sepCut1Rhs z x ∅ y = z ∅ + ∑ i ∈ availableSet x, marginalReturn z i ∅ * y i := by
  simp [sepCut1Rhs_def]

/-- Precomputed outer approximation of `sepCut1Rhs` replacing `availableSet x` by `Finset.univ` in
the negative marginal-return coefficients. -/
noncomputable def sepCut1ApproxRhs (z : Finset N → ℝ) (x : N → ℝ) (S : Finset N) (y : N → ℝ) :
    ℝ :=
  z S + ∑ i ∈ availableSet x \ S, marginalReturn z i S * y i -
    ∑ i ∈ S, marginalReturn z i (Finset.univ.erase i) * (1 - y i)

/-- Definitional formula for `sepCut1ApproxRhs`. -/
theorem sepCut1ApproxRhs_def (z : Finset N → ℝ) (x : N → ℝ) (S : Finset N) (y : N → ℝ) :
    sepCut1ApproxRhs z x S y =
      z S + ∑ i ∈ availableSet x \ S, marginalReturn z i S * y i -
        ∑ i ∈ S, marginalReturn z i (Finset.univ.erase i) * (1 - y i) := by rfl

@[simp] theorem sepCut1ApproxRhs_empty (z : Finset N → ℝ) (x : N → ℝ) (y : N → ℝ) :
    sepCut1ApproxRhs z x ∅ y = z ∅ + ∑ i ∈ availableSet x, marginalReturn z i ∅ * y i := by
  simp [sepCut1ApproxRhs_def]

/-- Right-hand side of the second submodular cut family in `(SEP)` at reference set `S` and
candidate vector `y`, restricted to the available items `availableSet x`. -/
noncomputable def sepCut2Rhs (z : Finset N → ℝ) (x : N → ℝ) (S : Finset N) (y : N → ℝ) : ℝ :=
  z S + ∑ i ∈ availableSet x \ S, marginalReturn z i ∅ * y i -
    ∑ i ∈ S, marginalReturn z i (S.erase i) * (1 - y i)

/-- Definitional formula for `sepCut2Rhs`. -/
theorem sepCut2Rhs_def (z : Finset N → ℝ) (x : N → ℝ) (S : Finset N) (y : N → ℝ) :
    sepCut2Rhs z x S y =
      z S + ∑ i ∈ availableSet x \ S, marginalReturn z i ∅ * y i -
        ∑ i ∈ S, marginalReturn z i (S.erase i) * (1 - y i) := by rfl

@[simp] theorem sepCut2Rhs_empty (z : Finset N → ℝ) (x : N → ℝ) (y : N → ℝ) :
    sepCut2Rhs z x ∅ y = z ∅ + ∑ i ∈ availableSet x, marginalReturn z i ∅ * y i := by
  simp [sepCut2Rhs_def]

/-- Feasibility of `(θ, y)` in the separation MIP `(SEP)` for leader vector `x`: `y` is binary,
supported on `availableSet x`, satisfies the knapsack constraints `C y ≤ Q`, and `θ` satisfies all
first- and second-family submodular cuts for `S ⊆ availableSet x`. -/
def IsSepMipFeasible (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) (θ : ℝ)
    (y : N → ℝ) : Prop :=
  IsBinaryVec y ∧ (∀ i, i ∉ availableSet x → y i = 0) ∧
    (∀ l, ∑ i : N, c l i * y i ≤ Q l) ∧
    (∀ S, S ⊆ availableSet x → θ ≤ sepCut1Rhs z x S y) ∧
    (∀ S, S ⊆ availableSet x → θ ≤ sepCut2Rhs z x S y)

/-- Definitional equality for `IsSepMipFeasible`. -/
theorem isSepMipFeasible_def (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ)
    (θ : ℝ) (y : N → ℝ) :
    IsSepMipFeasible z c Q x θ y =
      (IsBinaryVec y ∧ (∀ i, i ∉ availableSet x → y i = 0) ∧
        (∀ l, ∑ i : N, c l i * y i ≤ Q l) ∧
        (∀ S, S ⊆ availableSet x → θ ≤ sepCut1Rhs z x S y) ∧
        (∀ S, S ⊆ availableSet x → θ ≤ sepCut2Rhs z x S y)) := by rfl

@[simp] theorem isSepMipFeasible_iff {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ}
    {θ : ℝ} {y : N → ℝ} :
    IsSepMipFeasible z c Q x θ y ↔
      IsBinaryVec y ∧ (∀ i, i ∉ availableSet x → y i = 0) ∧
        (∀ l, ∑ i : N, c l i * y i ≤ Q l) ∧
        (∀ S, S ⊆ availableSet x → θ ≤ sepCut1Rhs z x S y) ∧
        (∀ S, S ⊆ availableSet x → θ ≤ sepCut2Rhs z x S y) := Iff.rfl

namespace IsSepMipFeasible

/-- The vector component of a `(SEP)`-feasible pair is binary. -/
theorem isBinaryVec {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} {θ : ℝ}
    {y : N → ℝ} (h : IsSepMipFeasible z c Q x θ y) : IsBinaryVec y := h.1

/-- Any `(SEP)`-feasible vector vanishes outside `availableSet x`. -/
theorem eq_zero_of_notMem_availableSet {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ}
    {θ : ℝ} {y : N → ℝ} (h : IsSepMipFeasible z c Q x θ y) {i : N} (hi : i ∉ availableSet x) :
    y i = 0 := h.2.1 i hi

/-- Any `(SEP)`-feasible vector satisfies all knapsack inequalities. -/
theorem knapsack_le {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} {θ : ℝ}
    {y : N → ℝ} (h : IsSepMipFeasible z c Q x θ y) (l : ι) :
    ∑ i : N, c l i * y i ≤ Q l := h.2.2.1 l

/-- Any `(SEP)`-feasible pair satisfies every first-family submodular cut. -/
theorem le_sepCut1Rhs {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} {θ : ℝ}
    {y : N → ℝ} (h : IsSepMipFeasible z c Q x θ y) {S : Finset N} (hS : S ⊆ availableSet x) :
    θ ≤ sepCut1Rhs z x S y := h.2.2.2.1 S hS

/-- Any `(SEP)`-feasible pair satisfies every second-family submodular cut. -/
theorem le_sepCut2Rhs {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} {θ : ℝ}
    {y : N → ℝ} (h : IsSepMipFeasible z c Q x θ y) {S : Finset N} (hS : S ⊆ availableSet x) :
    θ ≤ sepCut2Rhs z x S y := h.2.2.2.2 S hS

end IsSepMipFeasible

/-- Feasibility of `(θ, y)` in the outer-approximated separation MIP `(SEP)` obtained by replacing
`sepCut1Rhs` with its precomputed outer approximation `sepCut1ApproxRhs`. -/
def IsSepMipApproxFeasible (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) (θ : ℝ)
    (y : N → ℝ) : Prop :=
  IsBinaryVec y ∧ (∀ i, i ∉ availableSet x → y i = 0) ∧
    (∀ l, ∑ i : N, c l i * y i ≤ Q l) ∧
    (∀ S, S ⊆ availableSet x → θ ≤ sepCut1ApproxRhs z x S y) ∧
    (∀ S, S ⊆ availableSet x → θ ≤ sepCut2Rhs z x S y)

/-- Definitional equality for `IsSepMipApproxFeasible`. -/
theorem isSepMipApproxFeasible_def (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ)
    (θ : ℝ) (y : N → ℝ) :
    IsSepMipApproxFeasible z c Q x θ y =
      (IsBinaryVec y ∧ (∀ i, i ∉ availableSet x → y i = 0) ∧
        (∀ l, ∑ i : N, c l i * y i ≤ Q l) ∧
        (∀ S, S ⊆ availableSet x → θ ≤ sepCut1ApproxRhs z x S y) ∧
        (∀ S, S ⊆ availableSet x → θ ≤ sepCut2Rhs z x S y)) := by rfl

@[simp] theorem isSepMipApproxFeasible_iff {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ}
    {x : N → ℝ} {θ : ℝ} {y : N → ℝ} :
    IsSepMipApproxFeasible z c Q x θ y ↔
      IsBinaryVec y ∧ (∀ i, i ∉ availableSet x → y i = 0) ∧
        (∀ l, ∑ i : N, c l i * y i ≤ Q l) ∧
        (∀ S, S ⊆ availableSet x → θ ≤ sepCut1ApproxRhs z x S y) ∧
        (∀ S, S ⊆ availableSet x → θ ≤ sepCut2Rhs z x S y) := Iff.rfl

namespace IsSepMipApproxFeasible

/-- The vector component of an approximated `(SEP)`-feasible pair is binary. -/
theorem isBinaryVec {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} {θ : ℝ}
    {y : N → ℝ} (h : IsSepMipApproxFeasible z c Q x θ y) : IsBinaryVec y := h.1

/-- Any approximated `(SEP)`-feasible vector vanishes outside `availableSet x`. -/
theorem eq_zero_of_notMem_availableSet {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ}
    {θ : ℝ} {y : N → ℝ} (h : IsSepMipApproxFeasible z c Q x θ y) {i : N}
    (hi : i ∉ availableSet x) : y i = 0 := h.2.1 i hi

/-- Any approximated `(SEP)`-feasible vector satisfies all knapsack inequalities. -/
theorem knapsack_le {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} {θ : ℝ}
    {y : N → ℝ} (h : IsSepMipApproxFeasible z c Q x θ y) (l : ι) :
    ∑ i : N, c l i * y i ≤ Q l := h.2.2.1 l

/-- Any approximated `(SEP)`-feasible pair satisfies every outer-approximated first-family cut. -/
theorem le_sepCut1ApproxRhs {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} {θ : ℝ}
    {y : N → ℝ} (h : IsSepMipApproxFeasible z c Q x θ y) {S : Finset N}
    (hS : S ⊆ availableSet x) : θ ≤ sepCut1ApproxRhs z x S y := h.2.2.2.1 S hS

/-- Any approximated `(SEP)`-feasible pair satisfies every second-family cut. -/
theorem le_sepCut2Rhs {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} {θ : ℝ}
    {y : N → ℝ} (h : IsSepMipApproxFeasible z c Q x θ y) {S : Finset N}
    (hS : S ⊆ availableSet x) : θ ≤ sepCut2Rhs z x S y := h.2.2.2.2 S hS

end IsSepMipApproxFeasible

end SeparationMip

section IndicatorHelpers

variable {N : Type*} [DecidableEq N]

private lemma sum_sdiff_mul_indicator {U S T : Finset N} (hT : T ⊆ U) (f : N → ℝ) :
    ∑ i ∈ U \ S, f i * (if i ∈ T then (1 : ℝ) else 0) = ∑ i ∈ T \ S, f i := by
  have hfilter : (U \ S).filter (fun i ↦ i ∈ T) = T \ S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨_, hiS⟩, hiT⟩ ↦ ⟨hiT, hiS⟩, fun ⟨hiT, hiS⟩ ↦ ⟨⟨hT hiT, hiS⟩, hiT⟩⟩
  rw [← hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ T <;> simp [hi]

private lemma sum_mul_one_sub_indicator (S T : Finset N) (f : N → ℝ) :
    ∑ i ∈ S, f i * (1 - if i ∈ T then (1 : ℝ) else 0) = ∑ i ∈ S \ T, f i := by
  have hfilter : S.filter (fun i ↦ i ∉ T) = S \ T := by
    ext i
    simp
  rw [← hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ T <;> simp [hi]

end IndicatorHelpers

section SeparationMipValidity

variable {ι N : Type*} [Fintype N] [DecidableEq N]

/-- Validity of the first submodular cut family in `(SEP)` at the characteristic vector of any
subset `T ⊆ availableSet x`, for any submodular set function `z`. -/
theorem sepCut1_valid {z : Finset N → ℝ} (hz : TauCeti.IsSubmodular z) {x : N → ℝ}
    {S T : Finset N} (hS : S ⊆ availableSet x) (hT : T ⊆ availableSet x) :
    z T ≤ sepCut1Rhs z x S (fun i ↦ if i ∈ T then (1 : ℝ) else 0) := by
  rw [sepCut1Rhs_def, sum_sdiff_mul_indicator hT, sum_mul_one_sub_indicator]
  have hupper := submodular_nemhauser_upper hz S T
  have hsum :
      ∑ i ∈ S \ T, marginalReturn z i ((availableSet x).erase i) ≤
        ∑ i ∈ S \ T, marginalReturn z i ((S ∪ T).erase i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsub : (S ∪ T).erase i ⊆ (availableSet x).erase i :=
      Finset.erase_subset_erase i (Finset.union_subset hS hT)
    exact hz.marginalReturn_le_of_subset hsub (Finset.notMem_erase i _)
  linarith

/-- For any submodular function `z`, the marginal return at `Finset.univ.erase i` lower-bounds
the marginal return at `(availableSet x).erase i`. -/
theorem marginalReturn_univ_erase_le_availableSet_erase {z : Finset N → ℝ}
    (hz : TauCeti.IsSubmodular z) (x : N → ℝ) (i : N) :
    marginalReturn z i (Finset.univ.erase i) ≤ marginalReturn z i ((availableSet x).erase i) :=
  hz.marginalReturn_le_of_subset (Finset.erase_subset_erase i (Finset.subset_univ _))
    (Finset.notMem_erase i _)

/-- Replacing `availableSet x` by `Finset.univ` in the negative marginal-return coefficients of
`sepCut1Rhs` relaxes the right-hand side whenever `y i ≤ 1` for all `i`. -/
theorem sepCut1_le_sepCut1Approx {z : Finset N → ℝ} (hz : TauCeti.IsSubmodular z) {x y : N → ℝ}
    (hy : ∀ i, y i ≤ 1) (S : Finset N) :
    sepCut1Rhs z x S y ≤ sepCut1ApproxRhs z x S y := by
  rw [sepCut1Rhs_def, sepCut1ApproxRhs_def]
  have hsum :
      ∑ i ∈ S, marginalReturn z i (Finset.univ.erase i) * (1 - y i) ≤
        ∑ i ∈ S, marginalReturn z i ((availableSet x).erase i) * (1 - y i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (marginalReturn_univ_erase_le_availableSet_erase hz x i)
      (sub_nonneg.mpr (hy i))
  linarith

/-- Validity of the precomputed outer approximation `sepCut1ApproxRhs` at the characteristic vector
of any subset `T ⊆ availableSet x`, for any submodular set function `z`. -/
theorem sepCut1_approx_valid {z : Finset N → ℝ} (hz : TauCeti.IsSubmodular z) {x : N → ℝ}
    {S T : Finset N} (hS : S ⊆ availableSet x) (hT : T ⊆ availableSet x) :
    z T ≤ sepCut1ApproxRhs z x S (fun i ↦ if i ∈ T then (1 : ℝ) else 0) :=
  (sepCut1_valid hz hS hT).trans
    (sepCut1_le_sepCut1Approx hz (IsBinaryVec.le_one (isBinaryVec_indicator T)) S)

/-- Validity of the second submodular cut family in `(SEP)` at the characteristic vector of any
subset `T ⊆ availableSet x`, for any submodular set function `z`. -/
theorem sepCut2_valid {z : Finset N → ℝ} (hz : TauCeti.IsSubmodular z) {x : N → ℝ}
    {S T : Finset N} (hT : T ⊆ availableSet x) :
    z T ≤ sepCut2Rhs z x S (fun i ↦ if i ∈ T then (1 : ℝ) else 0) := by
  rw [sepCut2Rhs_def, sum_sdiff_mul_indicator hT, sum_mul_one_sub_indicator]
  have hlower := submodular_nemhauser_lower hz S T
  have hsum :
      ∑ i ∈ T \ S, marginalReturn z i (S ∩ T) ≤ ∑ i ∈ T \ S, marginalReturn z i ∅ := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiST : i ∉ S ∩ T := fun hmem ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hmem).1
    exact hz.marginalReturn_le_of_subset (Finset.empty_subset _) hiST
  linarith

/-- Evaluating `sepCut1Rhs` at a set `T` and its own `{0, 1}`-indicator recovers `z T`. -/
@[simp] theorem sepCut1Rhs_self (z : Finset N → ℝ) (x : N → ℝ) (T : Finset N) :
    sepCut1Rhs z x T (fun i ↦ if i ∈ T then (1 : ℝ) else 0) = z T := by
  rw [sepCut1Rhs_def]
  have h1 : ∑ i ∈ availableSet x \ T,
      marginalReturn z i T * (if i ∈ T then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
  have h2 : ∑ i ∈ T,
      marginalReturn z i ((availableSet x).erase i) * (1 - if i ∈ T then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [hi]
  rw [h1, h2, add_zero, sub_zero]

/-- Evaluating `sepCut1ApproxRhs` at a set `T` and its own `{0, 1}`-indicator recovers `z T`. -/
@[simp] theorem sepCut1ApproxRhs_self (z : Finset N → ℝ) (x : N → ℝ) (T : Finset N) :
    sepCut1ApproxRhs z x T (fun i ↦ if i ∈ T then (1 : ℝ) else 0) = z T := by
  rw [sepCut1ApproxRhs_def]
  have h1 : ∑ i ∈ availableSet x \ T,
      marginalReturn z i T * (if i ∈ T then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
  have h2 : ∑ i ∈ T,
      marginalReturn z i (Finset.univ.erase i) * (1 - if i ∈ T then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [hi]
  rw [h1, h2, add_zero, sub_zero]

/-- Evaluating `sepCut2Rhs` at a set `T` and its own `{0, 1}`-indicator recovers `z T`. -/
@[simp] theorem sepCut2Rhs_self (z : Finset N → ℝ) (x : N → ℝ) (T : Finset N) :
    sepCut2Rhs z x T (fun i ↦ if i ∈ T then (1 : ℝ) else 0) = z T := by
  rw [sepCut2Rhs_def]
  have h1 : ∑ i ∈ availableSet x \ T,
      marginalReturn z i ∅ * (if i ∈ T then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
  have h2 : ∑ i ∈ T,
      marginalReturn z i (T.erase i) * (1 - if i ∈ T then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [hi]
  rw [h1, h2, add_zero, sub_zero]

/-- Evaluating `sepCut1Rhs` at `S` and its `{0, 1}`-indicator vector `y` equals `z S`. -/
theorem sepCut1Rhs_indicator (z : Finset N → ℝ) (x : N → ℝ) (S : Finset N) {y : N → ℝ}
    (hy : y = fun i ↦ if i ∈ S then (1 : ℝ) else 0) :
    sepCut1Rhs z x S y = z S := by
  subst hy
  exact sepCut1Rhs_self z x S

/-- Evaluating `sepCut1ApproxRhs` at `S` and its `{0, 1}`-indicator vector `y` equals `z S`. -/
theorem sepCut1ApproxRhs_indicator (z : Finset N → ℝ) (x : N → ℝ) (S : Finset N) {y : N → ℝ}
    (hy : y = fun i ↦ if i ∈ S then (1 : ℝ) else 0) :
    sepCut1ApproxRhs z x S y = z S := by
  subst hy
  exact sepCut1ApproxRhs_self z x S

/-- Evaluating `sepCut2Rhs` at `S` and its `{0, 1}`-indicator vector `y` equals `z S`. -/
theorem sepCut2Rhs_indicator (z : Finset N → ℝ) (x : N → ℝ) (S : Finset N) {y : N → ℝ}
    (hy : y = fun i ↦ if i ∈ S then (1 : ℝ) else 0) :
    sepCut2Rhs z x S y = z S := by
  subst hy
  exact sepCut2Rhs_self z x S

/-- Integer `y*` separation check for the first cut family in `(SEP)`: at the `{0, 1}`-indicator
`y` of `S`, `θ ≤ sepCut1Rhs z x S y` holds if and only if `θ ≤ z S`. -/
theorem le_sepCut1Rhs_indicator_iff (z : Finset N → ℝ) (x : N → ℝ) (S : Finset N) (θ : ℝ)
    {y : N → ℝ} (hy : y = fun i ↦ if i ∈ S then (1 : ℝ) else 0) :
    θ ≤ sepCut1Rhs z x S y ↔ θ ≤ z S := by
  rw [sepCut1Rhs_indicator z x S hy]

/-- Integer `y*` separation check for `sepCut1ApproxRhs`: at the `{0, 1}`-indicator `y` of `S`,
`θ ≤ sepCut1ApproxRhs z x S y` holds if and only if `θ ≤ z S`. -/
theorem le_sepCut1ApproxRhs_indicator_iff (z : Finset N → ℝ) (x : N → ℝ) (S : Finset N) (θ : ℝ)
    {y : N → ℝ} (hy : y = fun i ↦ if i ∈ S then (1 : ℝ) else 0) :
    θ ≤ sepCut1ApproxRhs z x S y ↔ θ ≤ z S := by
  rw [sepCut1ApproxRhs_indicator z x S hy]

/-- Integer `y*` separation check for the second cut family in `(SEP)`: at the `{0, 1}`-indicator
`y` of `S`, `θ ≤ sepCut2Rhs z x S y` holds if and only if `θ ≤ z S`. -/
theorem le_sepCut2Rhs_indicator_iff (z : Finset N → ℝ) (x : N → ℝ) (S : Finset N) (θ : ℝ)
    {y : N → ℝ} (hy : y = fun i ↦ if i ∈ S then (1 : ℝ) else 0) :
    θ ≤ sepCut2Rhs z x S y ↔ θ ≤ z S := by
  rw [sepCut2Rhs_indicator z x S hy]

/-- For submodular `z`, `S ⊆ availableSet x`, and `y` equal to the `{0, 1}`-indicator of `S`,
every first-family `(SEP)` cut holds at `(θ, y)` if and only if `θ ≤ z S`. -/
theorem forall_le_sepCut1Rhs_indicator_iff {z : Finset N → ℝ} (hz : TauCeti.IsSubmodular z)
    {x : N → ℝ} {S : Finset N} (hS : S ⊆ availableSet x) (θ : ℝ) {y : N → ℝ}
    (hy : y = fun i ↦ if i ∈ S then (1 : ℝ) else 0) :
    (∀ S', S' ⊆ availableSet x → θ ≤ sepCut1Rhs z x S' y) ↔ θ ≤ z S := by
  subst hy
  refine ⟨fun h ↦ ?_, fun h S' hS' ↦ h.trans (sepCut1_valid hz hS' hS)⟩
  simpa only [sepCut1Rhs_self] using h S hS

/-- For submodular `z`, `S ⊆ availableSet x`, and `y` equal to the `{0, 1}`-indicator of `S`,
every outer-approximated first-family `(SEP)` cut holds at `(θ, y)` if and only if `θ ≤ z S`. -/
theorem forall_le_sepCut1ApproxRhs_indicator_iff {z : Finset N → ℝ}
    (hz : TauCeti.IsSubmodular z) {x : N → ℝ} {S : Finset N} (hS : S ⊆ availableSet x) (θ : ℝ)
    {y : N → ℝ} (hy : y = fun i ↦ if i ∈ S then (1 : ℝ) else 0) :
    (∀ S', S' ⊆ availableSet x → θ ≤ sepCut1ApproxRhs z x S' y) ↔ θ ≤ z S := by
  subst hy
  refine ⟨fun h ↦ ?_, fun h S' hS' ↦ h.trans (sepCut1_approx_valid hz hS' hS)⟩
  simpa only [sepCut1ApproxRhs_self] using h S hS

/-- For submodular `z`, `S ⊆ availableSet x`, and `y` equal to the `{0, 1}`-indicator of `S`,
every second-family `(SEP)` cut holds at `(θ, y)` if and only if `θ ≤ z S`. -/
theorem forall_le_sepCut2Rhs_indicator_iff {z : Finset N → ℝ} (hz : TauCeti.IsSubmodular z)
    {x : N → ℝ} {S : Finset N} (hS : S ⊆ availableSet x) (θ : ℝ) {y : N → ℝ}
    (hy : y = fun i ↦ if i ∈ S then (1 : ℝ) else 0) :
    (∀ S', S' ⊆ availableSet x → θ ≤ sepCut2Rhs z x S' y) ↔ θ ≤ z S := by
  subst hy
  refine ⟨fun h ↦ ?_, fun h S' _ ↦ h.trans (sepCut2_valid hz hS)⟩
  simpa only [sepCut2Rhs_self] using h S hS

/-- Integer node separation check in `(SEP)`: for a binary vector `y` vanishing outside
`availableSet x`, all first- and second-family cuts hold at `(θ, y)` if and only if
`θ ≤ z (interdictedSet y)`. -/
theorem sepMip_cuts_iff_le_of_isBinaryVec {z : Finset N → ℝ} (hz : TauCeti.IsSubmodular z)
    {x : N → ℝ} {θ : ℝ} {y : N → ℝ} (hy : IsBinaryVec y)
    (hsupp : ∀ i, i ∉ availableSet x → y i = 0) :
    ((∀ S', S' ⊆ availableSet x → θ ≤ sepCut1Rhs z x S' y) ∧
      (∀ S', S' ⊆ availableSet x → θ ≤ sepCut2Rhs z x S' y)) ↔
      θ ≤ z (interdictedSet y) := by
  have hsub : interdictedSet y ⊆ availableSet x := by
    intro i hi
    by_contra hnot
    have h0 : y i = 0 := hsupp i hnot
    have h1 : y i = 1 := mem_interdictedSet_iff.mp hi
    linarith
  have hind : y = fun i ↦ if i ∈ interdictedSet y then (1 : ℝ) else 0 :=
    IsBinaryVec.eq_indicator_interdictedSet hy
  rw [forall_le_sepCut1Rhs_indicator_iff hz hsub θ hind,
    forall_le_sepCut2Rhs_indicator_iff hz hsub θ hind, and_self]

/-- Every `(SEP)`-feasible pair is also feasible for the outer-approximated `(SEP)` formulation
when `z` is submodular. -/
theorem IsSepMipFeasible.isSepMipApproxFeasible {z : Finset N → ℝ} (hz : TauCeti.IsSubmodular z)
    {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} {θ : ℝ} {y : N → ℝ}
    (h : IsSepMipFeasible z c Q x θ y) : IsSepMipApproxFeasible z c Q x θ y :=
  isSepMipApproxFeasible_iff.mpr
    ⟨h.isBinaryVec, fun _ hi ↦ h.eq_zero_of_notMem_availableSet hi, fun l ↦ h.knapsack_le l,
      fun S hS ↦ (h.le_sepCut1Rhs hS).trans
        (sepCut1_le_sepCut1Approx hz (IsBinaryVec.le_one h.isBinaryVec) S),
      fun _ hS ↦ h.le_sepCut2Rhs hS⟩

/-- Exactness of the separation MIP `(SEP)`: for any submodular function `z`, binary leader
vector `x`, and nonempty follower feasible region, `followerValue z c Q x` is the greatest value of
`θ` attained by a `(SEP)`-feasible pair `(θ, y)`. -/
theorem isGreatest_sepMip_eq_followerValue {z : Finset N → ℝ} (hz : TauCeti.IsSubmodular z)
    {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} (hx : IsBinaryVec x)
    (hne : (followerFeasibleFinset c Q x).Nonempty) :
    IsGreatest {θ | ∃ y, IsSepMipFeasible z c Q x θ y} (followerValue z c Q x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hTfeas, hzT⟩ := exists_isFollowerFeasible_eq_followerValue (z := z) hne
    have hTsub : T ⊆ availableSet x :=
      (IsBinaryVec.subset_availableSet_iff_disjoint hx).mpr hTfeas.disjoint
    let y : N → ℝ := fun i ↦ if i ∈ T then (1 : ℝ) else 0
    refine ⟨y, isSepMipFeasible_iff.mpr ⟨isBinaryVec_indicator T, ?_, ?_, ?_, ?_⟩⟩
    · intro i hi
      have hiT : i ∉ T := fun hmem ↦ hi (hTsub hmem)
      simp [y, hiT]
    · intro l
      have hsum : ∑ i : N, c l i * y i = ∑ i ∈ T, c l i := by
        simp [y]
      rw [hsum]
      exact hTfeas.isKnapsackFeasible.apply l
    · intro S hS
      rw [← hzT]
      exact sepCut1_valid hz hS hTsub
    · intro S _
      rw [← hzT]
      exact sepCut2_valid hz hTsub
  · rintro θ ⟨y, hy⟩
    let T : Finset N := interdictedSet y
    have hTsub : T ⊆ availableSet x := by
      intro i hi
      by_contra hnot
      have h0 : y i = 0 := hy.eq_zero_of_notMem_availableSet hnot
      have h1 : y i = 1 := mem_interdictedSet_iff.mp hi
      linarith
    have hTfeas : IsFollowerFeasible c Q x T :=
      isFollowerFeasible_iff.mpr ⟨(IsBinaryVec.subset_availableSet_iff_disjoint hx).mp hTsub,
        isKnapsackFeasible_iff.mpr fun l ↦ by
          have hsum : ∑ i ∈ T, c l i = ∑ i : N, c l i * y i := by
            simpa [T] using (IsBinaryVec.sum_mul_eq_sum_inter_interdictedSet hy.isBinaryVec
              Finset.univ (c l)).symm
          rw [hsum]
          exact hy.knapsack_le l⟩
    have hcut : θ ≤ sepCut1Rhs z x T y := hy.le_sepCut1Rhs hTsub
    have hself : sepCut1Rhs z x T y = z T := by
      conv_lhs => rw [IsBinaryVec.eq_indicator_interdictedSet hy.isBinaryVec]
      exact sepCut1Rhs_self z x T
    rw [hself] at hcut
    exact hcut.trans (le_followerValue hTfeas)

/-- Exactness of the precomputed outer-approximated separation MIP `(SEP)`: replacing `sepCut1Rhs`
by `sepCut1ApproxRhs` still yields maximum objective value `followerValue z c Q x`. -/
theorem isGreatest_sepMipApprox_eq_followerValue {z : Finset N → ℝ} (hz : TauCeti.IsSubmodular z)
    {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} (hx : IsBinaryVec x)
    (hne : (followerFeasibleFinset c Q x).Nonempty) :
    IsGreatest {θ | ∃ y, IsSepMipApproxFeasible z c Q x θ y} (followerValue z c Q x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy⟩ := (isGreatest_sepMip_eq_followerValue hz hx hne).1
    exact ⟨y, hy.isSepMipApproxFeasible hz⟩
  · rintro θ ⟨y, hy⟩
    let T : Finset N := interdictedSet y
    have hTsub : T ⊆ availableSet x := by
      intro i hi
      by_contra hnot
      have h0 : y i = 0 := hy.eq_zero_of_notMem_availableSet hnot
      have h1 : y i = 1 := mem_interdictedSet_iff.mp hi
      linarith
    have hTfeas : IsFollowerFeasible c Q x T :=
      isFollowerFeasible_iff.mpr ⟨(IsBinaryVec.subset_availableSet_iff_disjoint hx).mp hTsub,
        isKnapsackFeasible_iff.mpr fun l ↦ by
          have hsum : ∑ i ∈ T, c l i = ∑ i : N, c l i * y i := by
            simpa [T] using (IsBinaryVec.sum_mul_eq_sum_inter_interdictedSet hy.isBinaryVec
              Finset.univ (c l)).symm
          rw [hsum]
          exact hy.knapsack_le l⟩
    have hcut : θ ≤ sepCut1ApproxRhs z x T y := hy.le_sepCut1ApproxRhs hTsub
    have hself : sepCut1ApproxRhs z x T y = z T := by
      conv_lhs => rw [IsBinaryVec.eq_indicator_interdictedSet hy.isBinaryVec]
      exact sepCut1ApproxRhs_self z x T
    rw [hself] at hcut
    exact hcut.trans (le_followerValue hTfeas)

end SeparationMipValidity

/-! ### Fractional `y*` greedy heuristic in `(SEP)` -/

section SepFracHeuristic

variable {ι N : Type*} [DecidableEq N]

/-- Auxiliary loop for the fractional `y*` heuristic in `(SEP)`: processes an item list in order
starting from `S`, inserting each item while `IsKnapsackFeasible c Q` holds and stopping at the
first item whose insertion violates knapsack feasibility. -/
noncomputable def sepFracHeurPrefixLoop (c : ι → N → ℝ) (Q : ι → ℝ) :
    Finset N → List N → Finset N
  | S, [] => S
  | S, i :: rest =>
    @ite _ (IsKnapsackFeasible c Q (insert i S)) (Classical.propDecidable _)
      (sepFracHeurPrefixLoop c Q (insert i S) rest) S

@[simp] theorem sepFracHeurPrefixLoop_nil (c : ι → N → ℝ) (Q : ι → ℝ) (S : Finset N) :
    sepFracHeurPrefixLoop c Q S [] = S := by rfl

@[simp] theorem sepFracHeurPrefixLoop_cons (c : ι → N → ℝ) (Q : ι → ℝ) (S : Finset N) (i : N)
    (rest : List N) :
    sepFracHeurPrefixLoop c Q S (i :: rest) =
      @ite _ (IsKnapsackFeasible c Q (insert i S)) (Classical.propDecidable _)
        (sepFracHeurPrefixLoop c Q (insert i S) rest) S := by rfl

/-- Fractional `y*` greedy heuristic in `(SEP)`: starting from `∅`, adds items from `order` in
order until adding the next item would violate a knapsack constraint. -/
noncomputable def sepFracHeurPrefix (c : ι → N → ℝ) (Q : ι → ℝ) (order : List N) : Finset N :=
  sepFracHeurPrefixLoop c Q ∅ order

/-- Definitional formula for `sepFracHeurPrefix`. -/
theorem sepFracHeurPrefix_def (c : ι → N → ℝ) (Q : ι → ℝ) (order : List N) :
    sepFracHeurPrefix c Q order = sepFracHeurPrefixLoop c Q ∅ order := by rfl

/-- Every item in `sepFracHeurPrefixLoop c Q S order` lies in `S ∪ order.toFinset`. -/
theorem sepFracHeurPrefixLoop_subset (c : ι → N → ℝ) (Q : ι → ℝ) :
    ∀ (S : Finset N) (order : List N),
      sepFracHeurPrefixLoop c Q S order ⊆ S ∪ order.toFinset
  | S, [] => by simp
  | S, i :: rest => by
    rw [sepFracHeurPrefixLoop_cons]
    split_ifs with h
    · refine (sepFracHeurPrefixLoop_subset c Q (insert i S) rest).trans ?_
      intro j hj
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at hj ⊢
      tauto
    · exact Finset.subset_union_left

/-- Every item selected by `sepFracHeurPrefix c Q order` belongs to `order.toFinset`. -/
theorem sepFracHeurPrefix_subset_toFinset (c : ι → N → ℝ) (Q : ι → ℝ) (order : List N) :
    sepFracHeurPrefix c Q order ⊆ order.toFinset := by
  simpa only [sepFracHeurPrefix_def, Finset.empty_union] using
    sepFracHeurPrefixLoop_subset c Q ∅ order

/-- Whenever `order` consists of elements of `availableSet x`, the subset returned by
`sepFracHeurPrefix c Q order` lies in `availableSet x`. -/
theorem sepFracHeurPrefix_subset_availableSet [Fintype N] (c : ι → N → ℝ) (Q : ι → ℝ)
    {x : N → ℝ} {order : List N} (horder : ∀ i ∈ order, i ∈ availableSet x) :
    sepFracHeurPrefix c Q order ⊆ availableSet x := fun i hi ↦
  horder i (List.mem_toFinset.mp (sepFracHeurPrefix_subset_toFinset c Q order hi))

/-- Starting from a knapsack-feasible set `S`, `sepFracHeurPrefixLoop c Q S order` returns a
knapsack-feasible set. -/
theorem sepFracHeurPrefixLoop_isKnapsackFeasible (c : ι → N → ℝ) (Q : ι → ℝ) :
    ∀ (S : Finset N) (order : List N), IsKnapsackFeasible c Q S →
      IsKnapsackFeasible c Q (sepFracHeurPrefixLoop c Q S order)
  | _, [], hS => hS
  | S, i :: rest, hS => by
    rw [sepFracHeurPrefixLoop_cons]
    split_ifs with h
    · exact sepFracHeurPrefixLoop_isKnapsackFeasible c Q (insert i S) rest h
    · exact hS

/-- Assuming nonnegative knapsack capacities `∀ l, 0 ≤ Q l`, the set returned by
`sepFracHeurPrefix` is knapsack-feasible. -/
theorem sepFracHeurPrefix_isKnapsackFeasible {c : ι → N → ℝ} {Q : ι → ℝ} (hQ : ∀ l, 0 ≤ Q l)
    (order : List N) :
    IsKnapsackFeasible c Q (sepFracHeurPrefix c Q order) :=
  sepFracHeurPrefixLoop_isKnapsackFeasible c Q ∅ order (isKnapsackFeasible_empty_iff.mpr hQ)

/-- Assuming nonnegative knapsack capacities, a binary leader vector `x`, and `order` drawn from
`availableSet x`, `sepFracHeurPrefix c Q order` is follower-feasible for `x`. -/
theorem sepFracHeurPrefix_isFollowerFeasible [Fintype N] {c : ι → N → ℝ} {Q : ι → ℝ}
    (hQ : ∀ l, 0 ≤ Q l) {x : N → ℝ} (hx : IsBinaryVec x) {order : List N}
    (horder : ∀ i ∈ order, i ∈ availableSet x) :
    IsFollowerFeasible c Q x (sepFracHeurPrefix c Q order) :=
  isFollowerFeasible_iff.mpr
    ⟨(IsBinaryVec.subset_availableSet_iff_disjoint hx).mp
        (sepFracHeurPrefix_subset_availableSet c Q horder),
      sepFracHeurPrefix_isKnapsackFeasible hQ order⟩

/-- Exact prefix-stopping characterization for `sepFracHeurPrefixLoop`: the output equals
`S ∪ (order.take k).toFinset` for some `k ≤ order.length` such that either `k = order.length` or
adding `order[k]` would violate knapsack feasibility. -/
theorem sepFracHeurPrefixLoop_eq_union_take (c : ι → N → ℝ) (Q : ι → ℝ) :
    ∀ (S : Finset N) (order : List N),
      ∃ k ≤ order.length,
        sepFracHeurPrefixLoop c Q S order = S ∪ (order.take k).toFinset ∧
          (∀ hk : k < order.length,
            ¬ IsKnapsackFeasible c Q (insert order[k] (S ∪ (order.take k).toFinset)))
  | S, [] => ⟨0, le_rfl, by simp, fun hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | S, i :: rest => by
    rw [sepFracHeurPrefixLoop_cons]
    split_ifs with h
    · obtain ⟨k, hk_le, hEq, hstop⟩ := sepFracHeurPrefixLoop_eq_union_take c Q (insert i S) rest
      refine ⟨k + 1, Nat.succ_le_succ hk_le, ?_, fun hk ↦ ?_⟩
      · rw [hEq]
        ext a
        simp only [List.take_succ_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        tauto
      · have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
        have htake :
            S ∪ ((i :: rest).take (k + 1)).toFinset = insert i S ∪ (rest.take k).toFinset := by
          ext a
          simp only [List.take_succ_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
          tauto
        rw [htake]
        exact hstop hk'
    · refine ⟨0, Nat.zero_le _, by simp, fun _ ↦ ?_⟩
      simpa using h

/-- Exact prefix-stopping characterization for `sepFracHeurPrefix`: the output is the set of items
in a prefix `order.take k` (`k ≤ order.length`) such that either `k = order.length` or adding
`order[k]` violates knapsack feasibility. -/
theorem sepFracHeurPrefix_eq_take (c : ι → N → ℝ) (Q : ι → ℝ) (order : List N) :
    ∃ k ≤ order.length,
      sepFracHeurPrefix c Q order = (order.take k).toFinset ∧
        (∀ hk : k < order.length,
          ¬ IsKnapsackFeasible c Q (insert order[k] (order.take k).toFinset)) := by
  simpa only [sepFracHeurPrefix_def, Finset.empty_union] using
    sepFracHeurPrefixLoop_eq_union_take c Q ∅ order

end SepFracHeuristic

section SepFracHeuristicOrder

variable {ι N : Type*} [Fintype N]

/-- Canonical non-increasing ordering of `availableSet x` with respect to the fractional solution
`y : N → ℝ`. -/
noncomputable def sepFracHeurOrder (x y : N → ℝ) : List N :=
  (availableSet x).toList.mergeSort (fun i j ↦ @decide (y j ≤ y i) (Classical.propDecidable _))

/-- Definitional formula for `sepFracHeurOrder`. -/
theorem sepFracHeurOrder_def (x y : N → ℝ) :
    sepFracHeurOrder x y =
      (availableSet x).toList.mergeSort
        (fun i j ↦ @decide (y j ≤ y i) (Classical.propDecidable _)) := by rfl

/-- `sepFracHeurOrder x y` is duplicate-free. -/
theorem sepFracHeurOrder_nodup (x y : N → ℝ) : (sepFracHeurOrder x y).Nodup := by
  rw [sepFracHeurOrder_def, List.nodup_mergeSort]
  exact Finset.nodup_toList _

/-- The set of elements in `sepFracHeurOrder x y` equals `availableSet x`. -/
@[simp] theorem sepFracHeurOrder_toFinset [DecidableEq N] (x y : N → ℝ) :
    (sepFracHeurOrder x y).toFinset = availableSet x := by
  rw [sepFracHeurOrder_def]
  ext i
  rw [List.mem_toFinset, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]

/-- `sepFracHeurOrder x y` is sorted in non-increasing order of `y`. -/
theorem sepFracHeurOrder_pairwise (x y : N → ℝ) :
    (sepFracHeurOrder x y).Pairwise (fun i j ↦ y j ≤ y i) := by
  let le : N → N → Bool := fun i j ↦ @decide (y j ≤ y i) (Classical.propDecidable _)
  have htrans : ∀ a b c : N, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    simp only [le, decide_eq_true_eq] at hab hbc ⊢
    exact hbc.trans hab
  have htotal : ∀ a b : N, (le a b || le b a) = true := by
    intro a b
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total (y b) (y a)
  simpa only [sepFracHeurOrder_def, le, decide_eq_true_eq] using
    List.pairwise_mergeSort htrans htotal (availableSet x).toList

/-- Complete fractional `y*` heuristic in `(SEP)`: sorts `availableSet x` in non-increasing order
of `y` and applies `sepFracHeurPrefix`. -/
noncomputable def sepFracHeur [DecidableEq N] (c : ι → N → ℝ) (Q : ι → ℝ) (x y : N → ℝ) :
    Finset N :=
  sepFracHeurPrefix c Q (sepFracHeurOrder x y)

/-- Definitional formula for `sepFracHeur`. -/
theorem sepFracHeur_def [DecidableEq N] (c : ι → N → ℝ) (Q : ι → ℝ) (x y : N → ℝ) :
    sepFracHeur c Q x y = sepFracHeurPrefix c Q (sepFracHeurOrder x y) := by rfl

/-- The set produced by `sepFracHeur` is contained in `availableSet x`. -/
theorem sepFracHeur_subset_availableSet [DecidableEq N] (c : ι → N → ℝ) (Q : ι → ℝ)
    (x y : N → ℝ) :
    sepFracHeur c Q x y ⊆ availableSet x :=
  sepFracHeurPrefix_subset_availableSet c Q fun i hi ↦ by
    rw [← sepFracHeurOrder_toFinset x y, List.mem_toFinset]
    exact hi

/-- Under nonnegative knapsack capacities, `sepFracHeur` returns a knapsack-feasible set. -/
theorem sepFracHeur_isKnapsackFeasible [DecidableEq N] {c : ι → N → ℝ} {Q : ι → ℝ}
    (hQ : ∀ l, 0 ≤ Q l) (x y : N → ℝ) :
    IsKnapsackFeasible c Q (sepFracHeur c Q x y) :=
  sepFracHeurPrefix_isKnapsackFeasible hQ _

/-- Under nonnegative knapsack capacities and binary leader vector `x`, `sepFracHeur` returns a
follower-feasible set for `x`. -/
theorem sepFracHeur_isFollowerFeasible [DecidableEq N] {c : ι → N → ℝ} {Q : ι → ℝ}
    (hQ : ∀ l, 0 ≤ Q l) {x : N → ℝ} (hx : IsBinaryVec x) (y : N → ℝ) :
    IsFollowerFeasible c Q x (sepFracHeur c Q x y) :=
  sepFracHeurPrefix_isFollowerFeasible hQ hx fun i hi ↦ by
    rw [← sepFracHeurOrder_toFinset x y, List.mem_toFinset]
    exact hi

end SepFracHeuristicOrder

/-! ### Exact integer separation and Algorithms 1--2 -/

section IntegerSeparation

variable {ι N : Type*} [Fintype N] [DecidableEq N]

/-- At a binary interdiction vector `x`, the basic submodular interdiction cut for a subset `S`
disjoint from `interdictedSet x` evaluates to `z S`. -/
theorem basicSIC_eq_eval_of_disjoint (z : Finset N → ℝ) {x : N → ℝ} (hx : IsBinaryVec x)
    {S : Finset N} (hS : Disjoint S (interdictedSet x)) :
    basicSICRhs z S x = z S := by
  rw [basicSICRhs_def, IsBinaryVec.sum_mul_eq_zero_of_disjoint hx hS, sub_zero]

/-- At a binary interdiction vector `x`, the improved submodular interdiction cut for an ordering
`σ : Fin T → N` whose image is disjoint from `interdictedSet x` evaluates to
`z (Finset.univ.image σ)`. -/
theorem improvedSIC_eq_eval_of_disjoint {T : ℕ} (z : Finset N → ℝ) {x : N → ℝ} (hx : IsBinaryVec x)
    (σ : Fin T → N) (hS : Disjoint (Finset.univ.image σ) (interdictedSet x)) :
    improvedSICRhs z σ x = z (Finset.univ.image σ) := by
  have hzero : ∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t) * x (σ t) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hmem : σ t ∈ Finset.univ.image σ := Finset.mem_image_of_mem σ (Finset.mem_univ t)
    have hnot : σ t ∉ interdictedSet x := Finset.disjoint_left.mp hS hmem
    rw [(IsBinaryVec.notMem_interdictedSet_iff hx).mp hnot, mul_zero]
  rw [improvedSICRhs_def, hzero, sub_zero]

/-- Exact integer separation characterization for basic SICs: for a monotone submodular function
`z`, nonnegative knapsack weights `c`, binary leader vector `x`, and nonempty follower feasible
set, there exists a knapsack-feasible set `S` whose basic SIC is strictly violated at `(w, x)` if
and only if `w < followerValue z c Q x`. -/
theorem exists_violated_basicSIC_iff_lt_followerValue {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} (hc : ∀ l i, 0 ≤ c l i)
    {x : N → ℝ} (hx : IsBinaryVec x) (hne : (followerFeasibleFinset c Q x).Nonempty) {w : ℝ} :
    (∃ S, IsKnapsackFeasible c Q S ∧ w < basicSICRhs z S x) ↔ w < followerValue z c Q x := by
  constructor
  · rintro ⟨S, hS, hw⟩
    rw [basicSICRhs_def] at hw
    have hle : z S ≤
        z (S \ interdictedSet x) +
          ∑ i ∈ S \ (S \ interdictedSet x), marginalReturn z i (S \ interdictedSet x) :=
      submodular_le_add_sum_marginalReturn hmono hsub (S \ interdictedSet x) S
    have hsdiff : S \ (S \ interdictedSet x) = S ∩ interdictedSet x := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [hsdiff] at hle
    have hsum :
        ∑ i ∈ S ∩ interdictedSet x, marginalReturn z i (S \ interdictedSet x) ≤
          ∑ i ∈ S, marginalReturn z i ∅ * x i := by
      rw [IsBinaryVec.sum_mul_eq_sum_inter_interdictedSet hx S]
      exact Finset.sum_le_sum fun i _ ↦
        marginalReturn_le_of_subset_of_monotone hmono hsub (Finset.empty_subset _) i
    have hfeas : IsFollowerFeasible c Q x (S \ interdictedSet x) :=
      isFollowerFeasible_sdiff_interdictedSet hS hc x
    have hval : z (S \ interdictedSet x) ≤ followerValue z c Q x := le_followerValue hfeas
    linarith
  · intro hw
    obtain ⟨S, hS, hzS⟩ := exists_isFollowerFeasible_eq_followerValue (z := z) hne
    refine ⟨S, hS.isKnapsackFeasible, ?_⟩
    rw [basicSIC_eq_eval_of_disjoint z hx hS.disjoint, hzS]
    exact hw

/-- Exact integer separation characterization for improved SICs: for a monotone submodular function
`z`, nonnegative knapsack weights `c`, binary leader vector `x`, and nonempty follower feasible
set, there exists a knapsack-feasible set `S` and an ordering `σ : Fin S.card → N` enumerating `S`
whose improved SIC is strictly violated at `(w, x)` if and only if `w < followerValue z c Q x`. -/
theorem exists_violated_improvedSIC_iff_lt_followerValue {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} (hc : ∀ l i, 0 ≤ c l i)
    {x : N → ℝ} (hx : IsBinaryVec x) (hne : (followerFeasibleFinset c Q x).Nonempty) {w : ℝ} :
    (∃ (S : Finset N) (σ : Fin S.card → N),
        IsKnapsackFeasible c Q S ∧ Finset.univ.image σ = S ∧ w < improvedSICRhs z σ x) ↔
      w < followerValue z c Q x := by
  constructor
  · rintro ⟨S, σ, hS, himg, hw⟩
    rw [improvedSICRhs_def] at hw
    have hle := submodular_sdiff_ge_orderedPrefix hmono hsub σ hx
    rw [himg] at hle hw
    have hval : z (S \ interdictedSet x) ≤ followerValue z c Q x :=
      le_followerValue (isFollowerFeasible_sdiff_interdictedSet hS hc x)
    linarith
  · intro hw
    obtain ⟨S, hS, hzS⟩ := exists_isFollowerFeasible_eq_followerValue (z := z) hne
    let σ : Fin S.card → N := fun t ↦ (S.equivFin.symm t : N)
    have himg : Finset.univ.image σ = S := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, σ]
      constructor
      · rintro ⟨t, rfl⟩
        exact (S.equivFin.symm t).2
      · intro ha
        exact ⟨S.equivFin ⟨a, ha⟩, by simp⟩
    refine ⟨S, σ, hS.isKnapsackFeasible, himg, ?_⟩
    have hdisj : Disjoint (Finset.univ.image σ) (interdictedSet x) := by
      rw [himg]
      exact hS.disjoint
    have heval := improvedSIC_eq_eval_of_disjoint z hx σ hdisj
    rw [heval, himg, hzS]
    exact hw

end IntegerSeparation

section GreedyAlgorithm

variable {ι N : Type*} [DecidableEq N]

/-- The finite set of items in `U \ S` whose insertion into `S` preserves knapsack feasibility. -/
noncomputable def greedyCandidates (c : ι → N → ℝ) (Q : ι → ℝ) (U S : Finset N) : Finset N :=
  @Finset.filter N (fun i ↦ IsKnapsackFeasible c Q (insert i S)) (Classical.decPred _) (U \ S)

/-- Definitional formula for `greedyCandidates`. -/
theorem greedyCandidates_def (c : ι → N → ℝ) (Q : ι → ℝ) (U S : Finset N) :
    greedyCandidates c Q U S =
      @Finset.filter N (fun i ↦ IsKnapsackFeasible c Q (insert i S)) (Classical.decPred _)
        (U \ S) := by rfl

@[simp] theorem mem_greedyCandidates_iff {c : ι → N → ℝ} {Q : ι → ℝ} {U S : Finset N} {i : N} :
    i ∈ greedyCandidates c Q U S ↔ i ∈ U ∧ i ∉ S ∧ IsKnapsackFeasible c Q (insert i S) := by
  simp [greedyCandidates_def, and_assoc]

/-- Fueled loop for the greedy follower algorithm on ground set `U`: at each step, if
`greedyCandidates c Q U L.toFinset` is nonempty, it appends an item `i*` maximizing
`z (insert i L.toFinset)` over all feasible extensions in `U \ L.toFinset`. -/
noncomputable def greedyFollowerLoop (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (U : Finset N) : ℕ → List N → List N
  | 0, L => L
  | fuel + 1, L =>
    let cand := greedyCandidates c Q U L.toFinset
    if h : cand.Nonempty then
      let iStar := Classical.choose (cand.exists_max_image (fun i ↦ z (insert i L.toFinset)) h)
      greedyFollowerLoop z c Q U fuel (L ++ [iStar])
    else L

@[simp] theorem greedyFollowerLoop_zero (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (U : Finset N) (L : List N) :
    greedyFollowerLoop z c Q U 0 L = L := by rfl

/-- One-step recursion equation for `greedyFollowerLoop`. -/
theorem greedyFollowerLoop_succ (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (U : Finset N)
    (fuel : ℕ) (L : List N) :
    greedyFollowerLoop z c Q U (fuel + 1) L =
      if h : (greedyCandidates c Q U L.toFinset).Nonempty then
        greedyFollowerLoop z c Q U fuel
          (L ++ [Classical.choose ((greedyCandidates c Q U L.toFinset).exists_max_image
            (fun i ↦ z (insert i L.toFinset)) h)])
      else L := by rfl

/-- Ordered list of items produced by the greedy follower algorithm starting from the empty list on
ground set `U`. -/
noncomputable def greedyFollowerList (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (U : Finset N) : List N :=
  greedyFollowerLoop z c Q U U.card []

/-- Definitional formula for `greedyFollowerList`. -/
theorem greedyFollowerList_def (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (U : Finset N) :
    greedyFollowerList z c Q U = greedyFollowerLoop z c Q U U.card [] := by rfl

private lemma toFinset_append_singleton (L : List N) (a : N) :
    (L ++ [a]).toFinset = insert a L.toFinset := by
  ext x
  simp

/-- Any initial list `L` is a prefix of the list produced by `greedyFollowerLoop z c Q U fuel L`. -/
theorem greedyFollowerLoop_isPrefix (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (U : Finset N) (fuel : ℕ) (L : List N) :
    L <+: greedyFollowerLoop z c Q U fuel L := by
  induction fuel generalizing L with
  | zero => exact List.prefix_rfl
  | succ fuel ih =>
    rw [greedyFollowerLoop_succ]
    split_ifs with h
    · exact (List.prefix_append L _).trans (ih _)
    · exact List.prefix_rfl

/-- Starting from a duplicate-free list `L`, `greedyFollowerLoop z c Q U fuel L` returns a
duplicate-free list. -/
theorem greedyFollowerLoop_nodup (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (U : Finset N) :
    ∀ (fuel : ℕ) (L : List N), L.Nodup → (greedyFollowerLoop z c Q U fuel L).Nodup
  | 0, _, hL => hL
  | fuel + 1, L, hL => by
    rw [greedyFollowerLoop_succ]
    split_ifs with h
    · refine greedyFollowerLoop_nodup z c Q U fuel _ ?_
      have hspec := Classical.choose_spec
        ((greedyCandidates c Q U L.toFinset).exists_max_image
          (fun i ↦ z (insert i L.toFinset)) h)
      have hnotMem : Classical.choose ((greedyCandidates c Q U L.toFinset).exists_max_image
          (fun i ↦ z (insert i L.toFinset)) h) ∉ L := by
        simpa [List.mem_toFinset] using (mem_greedyCandidates_iff.mp hspec.1).2.1
      rw [List.nodup_append]
      exact ⟨hL, List.nodup_singleton _, fun x hx y hy hEq ↦ by
        simp only [List.mem_singleton] at hy
        subst hy; subst hEq
        exact hnotMem hx⟩
    · exact hL

/-- The greedy follower algorithm never selects the same item twice. -/
theorem greedyFollowerList_nodup (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (U : Finset N) :
    (greedyFollowerList z c Q U).Nodup :=
  greedyFollowerLoop_nodup z c Q U U.card [] List.nodup_nil

/-- Every item in the list produced by `greedyFollowerLoop z c Q U fuel L` belongs to
`L.toFinset ∪ U`. -/
theorem greedyFollowerLoop_subset (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (U : Finset N) :
    ∀ (fuel : ℕ) (L : List N), (greedyFollowerLoop z c Q U fuel L).toFinset ⊆ L.toFinset ∪ U
  | 0, _ => Finset.subset_union_left
  | fuel + 1, L => by
    rw [greedyFollowerLoop_succ]
    split_ifs with h
    · set iStar := Classical.choose
        ((greedyCandidates c Q U L.toFinset).exists_max_image
          (fun i ↦ z (insert i L.toFinset)) h)
      have hspec := Classical.choose_spec
        ((greedyCandidates c Q U L.toFinset).exists_max_image
          (fun i ↦ z (insert i L.toFinset)) h)
      have hih := greedyFollowerLoop_subset z c Q U fuel (L ++ [iStar])
      rw [toFinset_append_singleton] at hih
      refine hih.trans (Finset.union_subset ?_ Finset.subset_union_right)
      exact Finset.insert_subset
        (Finset.mem_union_right _ (mem_greedyCandidates_iff.mp hspec.1).1)
        Finset.subset_union_left
    · exact Finset.subset_union_left

/-- Every item selected by `greedyFollowerList` belongs to the ground set `U`. -/
theorem greedyFollowerList_subset (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (U : Finset N) :
    (greedyFollowerList z c Q U).toFinset ⊆ U := by
  simpa only [greedyFollowerList_def, List.toFinset_nil, Finset.empty_union] using
    greedyFollowerLoop_subset z c Q U U.card []

/-- Starting from a knapsack-feasible list `L`, `greedyFollowerLoop z c Q U fuel L` returns a
knapsack-feasible list. -/
theorem greedyFollowerLoop_isKnapsackFeasible (z : Finset N → ℝ) (c : ι → N → ℝ)
    (Q : ι → ℝ) (U : Finset N) :
    ∀ (fuel : ℕ) (L : List N), IsKnapsackFeasible c Q L.toFinset →
      IsKnapsackFeasible c Q (greedyFollowerLoop z c Q U fuel L).toFinset
  | 0, _, hL => hL
  | fuel + 1, L, hL => by
    rw [greedyFollowerLoop_succ]
    split_ifs with h
    · refine greedyFollowerLoop_isKnapsackFeasible z c Q U fuel _ ?_
      have hspec := Classical.choose_spec
        ((greedyCandidates c Q U L.toFinset).exists_max_image
          (fun i ↦ z (insert i L.toFinset)) h)
      rw [toFinset_append_singleton]
      exact (mem_greedyCandidates_iff.mp hspec.1).2.2
    · exact hL

/-- Assuming nonnegative knapsack capacities, the set returned by `greedyFollowerList` is
knapsack-feasible. -/
theorem greedyFollowerList_isKnapsackFeasible (z : Finset N → ℝ) {c : ι → N → ℝ} {Q : ι → ℝ}
    (hQ : ∀ l, 0 ≤ Q l) (U : Finset N) :
    IsKnapsackFeasible c Q (greedyFollowerList z c Q U).toFinset :=
  greedyFollowerLoop_isKnapsackFeasible z c Q U U.card [] (by
    rw [List.toFinset_nil]
    exact isKnapsackFeasible_empty_iff.mpr hQ)

/-- When the fuel suffices to cover `U \ L.toFinset`, no feasible extensions remain in `U` after
running `greedyFollowerLoop z c Q U fuel L`. -/
theorem greedyFollowerLoop_candidates_empty (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (U : Finset N) :
    ∀ (fuel : ℕ) (L : List N), (U \ L.toFinset).card ≤ fuel →
      greedyCandidates c Q U (greedyFollowerLoop z c Q U fuel L).toFinset = ∅
  | 0, L, hcard => by
    have hempty : U \ L.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [greedyFollowerLoop_zero]
    ext i
    simp only [mem_greedyCandidates_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hiU, hiL, _⟩
    have : i ∈ U \ L.toFinset := Finset.mem_sdiff.mpr ⟨hiU, hiL⟩
    rw [hempty] at this
    exact Finset.notMem_empty i this
  | fuel + 1, L, hcard => by
    rw [greedyFollowerLoop_succ]
    split_ifs with h
    · refine greedyFollowerLoop_candidates_empty z c Q U fuel _ ?_
      set iStar := Classical.choose ((greedyCandidates c Q U L.toFinset).exists_max_image
        (fun i ↦ z (insert i L.toFinset)) h)
      have hspec := Classical.choose_spec
        ((greedyCandidates c Q U L.toFinset).exists_max_image
          (fun i ↦ z (insert i L.toFinset)) h)
      have hiMem : iStar ∈ U \ L.toFinset := by
        have hm := mem_greedyCandidates_iff.mp hspec.1
        exact Finset.mem_sdiff.mpr ⟨hm.1, hm.2.1⟩
      have hsdiff : U \ (L ++ [iStar]).toFinset = (U \ L.toFinset).erase iStar := by
        rw [toFinset_append_singleton]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      rw [hsdiff, Finset.card_erase_of_mem hiMem]
      omega
    · exact Finset.not_nonempty_iff_eq_empty.mp h

/-- Maximality of the greedy output on `U`: no remaining item `i ∈ U \ S` can be added to the
set returned by `greedyFollowerList` without violating a knapsack constraint. -/
theorem greedyFollowerList_maximal_on (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (U : Finset N) {i : N} (hi : i ∈ U \ (greedyFollowerList z c Q U).toFinset) :
    ¬ IsKnapsackFeasible c Q (insert i (greedyFollowerList z c Q U).toFinset) := by
  intro hfeas
  have hempty : greedyCandidates c Q U (greedyFollowerList z c Q U).toFinset = ∅ :=
    greedyFollowerLoop_candidates_empty z c Q U U.card [] (by simp)
  have hmem : i ∈ greedyCandidates c Q U (greedyFollowerList z c Q U).toFinset :=
    mem_greedyCandidates_iff.mpr ⟨(Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2, hfeas⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty i hmem

/-- One-step greedy optimality of `greedyFollowerLoop`: whenever a feasible extension exists, the
loop appends an item `i* ∈ greedyCandidates c Q U L.toFinset` maximizing `z (insert i L.toFinset)`
over all feasible extensions `i ∈ U \ L.toFinset`. -/
theorem greedyFollowerLoop_step_optimal (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (U : Finset N) (fuel : ℕ) (L : List N)
    (h : (greedyCandidates c Q U L.toFinset).Nonempty) :
    ∃ iStar ∈ greedyCandidates c Q U L.toFinset,
      greedyFollowerLoop z c Q U (fuel + 1) L =
        greedyFollowerLoop z c Q U fuel (L ++ [iStar]) ∧
      ∀ j ∈ U \ L.toFinset, IsKnapsackFeasible c Q (insert j L.toFinset) →
        z (insert j L.toFinset) ≤ z (insert iStar L.toFinset) := by
  let iStar := Classical.choose
    ((greedyCandidates c Q U L.toFinset).exists_max_image (fun i ↦ z (insert i L.toFinset)) h)
  have hspec := Classical.choose_spec
    ((greedyCandidates c Q U L.toFinset).exists_max_image (fun i ↦ z (insert i L.toFinset)) h)
  refine ⟨iStar, hspec.1, ?_, fun j hj hfeas ↦ ?_⟩
  · rw [greedyFollowerLoop_succ, dite_eq_left_of_eq_true (eq_true h)]
  · exact hspec.2 j (mem_greedyCandidates_iff.mpr
      ⟨(Finset.mem_sdiff.mp hj).1, (Finset.mem_sdiff.mp hj).2, hfeas⟩)

private lemma greedyFollowerLoop_all_steps_optimal (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (U : Finset N) :
    ∀ (fuel : ℕ) (L : List N),
      (∀ (k : ℕ) (hk : k < L.length),
        L[k] ∈ greedyCandidates c Q U (L.take k).toFinset ∧
          ∀ j ∈ U \ (L.take k).toFinset, IsKnapsackFeasible c Q (insert j (L.take k).toFinset) →
            z (insert j (L.take k).toFinset) ≤ z (insert L[k] (L.take k).toFinset)) →
      ∀ (k : ℕ) (hk : k < (greedyFollowerLoop z c Q U fuel L).length),
        (greedyFollowerLoop z c Q U fuel L)[k] ∈
            greedyCandidates c Q U ((greedyFollowerLoop z c Q U fuel L).take k).toFinset ∧
          ∀ j ∈ U \ ((greedyFollowerLoop z c Q U fuel L).take k).toFinset,
            IsKnapsackFeasible c Q
              (insert j ((greedyFollowerLoop z c Q U fuel L).take k).toFinset) →
              z (insert j ((greedyFollowerLoop z c Q U fuel L).take k).toFinset) ≤
                z (insert (greedyFollowerLoop z c Q U fuel L)[k]
                  ((greedyFollowerLoop z c Q U fuel L).take k).toFinset)
  | 0, _, hL => hL
  | fuel + 1, L, hL => by
    rw [greedyFollowerLoop_succ]
    split_ifs with h
    · refine greedyFollowerLoop_all_steps_optimal z c Q U fuel _ ?_
      set iStar := Classical.choose ((greedyCandidates c Q U L.toFinset).exists_max_image
        (fun i ↦ z (insert i L.toFinset)) h)
      have hspec := Classical.choose_spec
        ((greedyCandidates c Q U L.toFinset).exists_max_image
          (fun i ↦ z (insert i L.toFinset)) h)
      intro k hk
      by_cases hkL : k < L.length
      · have htake : (L ++ [iStar]).take k = L.take k := List.take_append_of_le_length hkL.le
        have hget : (L ++ [iStar])[k] = L[k] := List.getElem_append_left hkL
        rw [htake, hget]
        exact hL k hkL
      · have hkEq : k = L.length := by
          simp only [List.length_append, List.length_singleton] at hk
          omega
        subst hkEq
        have htake : (L ++ [iStar]).take L.length = L := by simp
        have hget : (L ++ [iStar])[L.length] = iStar := by simp
        rw [htake, hget]
        refine ⟨hspec.1, fun j hj hfeas ↦ ?_⟩
        exact hspec.2 j (mem_greedyCandidates_iff.mpr
          ⟨(Finset.mem_sdiff.mp hj).1, (Finset.mem_sdiff.mp hj).2, hfeas⟩)
    · exact hL

/-- Per-step greedy optimality of `greedyFollowerList`: at every step `k` of the output ordering
`O = greedyFollowerList z c Q U`, the `k`-th chosen item `O[k]` is a feasible extension of
the prefix set `(O.take k).toFinset` attaining the maximum of `z (insert i (O.take k).toFinset)`
over all feasible extensions `i ∈ U \ (O.take k).toFinset`. -/
theorem greedyFollowerList_step_optimal (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (U : Finset N) (k : ℕ) (hk : k < (greedyFollowerList z c Q U).length) :
    (greedyFollowerList z c Q U)[k] ∈
        greedyCandidates c Q U ((greedyFollowerList z c Q U).take k).toFinset ∧
      ∀ j ∈ U \ ((greedyFollowerList z c Q U).take k).toFinset,
        IsKnapsackFeasible c Q (insert j ((greedyFollowerList z c Q U).take k).toFinset) →
          z (insert j ((greedyFollowerList z c Q U).take k).toFinset) ≤
            z (insert (greedyFollowerList z c Q U)[k]
              ((greedyFollowerList z c Q U).take k).toFinset) :=
  greedyFollowerLoop_all_steps_optimal z c Q U U.card [] (fun _ h0 ↦ absurd h0 (Nat.not_lt_zero _))
    k hk

end GreedyAlgorithm

section EnhancedSeparation

variable {ι N : Type*} [Fintype N] [DecidableEq N]

/-- Enhanced exact integer separation procedure: first runs the greedy follower algorithm on
`availableSet x`; if the greedy solution `Sg` satisfies `w < z Sg`, returns `Sg`; otherwise
searches for any follower-feasible set `S` with `w < z S` (corresponding to solving `(SEP)`), and
returns `∅` if no such set exists. -/
noncomputable def enhancedIntSeparation (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (w : ℝ) (x : N → ℝ) : Finset N :=
  let Sg := (greedyFollowerList z c Q (availableSet x)).toFinset
  if w < z Sg then Sg
  else @dite _ (∃ S, IsFollowerFeasible c Q x S ∧ w < z S) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ ∅)

/-- Definitional formula for `enhancedIntSeparation`. -/
theorem enhancedIntSeparation_def (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (w : ℝ)
    (x : N → ℝ) :
    enhancedIntSeparation z c Q w x =
      let Sg := (greedyFollowerList z c Q (availableSet x)).toFinset
      if w < z Sg then Sg
      else @dite _ (∃ S, IsFollowerFeasible c Q x S ∧ w < z S) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ ∅) := by rfl

/-- Correctness specification of `enhancedIntSeparation`: for nonnegative knapsack capacities and a
binary leader solution `x`, the procedure returns a follower-feasible set `S` with `w < z S`
whenever `w < followerValue z c Q x`, and returns `∅` whenever `followerValue z c Q x ≤ w`. -/
theorem enhancedIntSeparation_spec (z : Finset N → ℝ) {c : ι → N → ℝ} {Q : ι → ℝ}
    (hQ : ∀ l, 0 ≤ Q l) (w : ℝ) {x : N → ℝ} (hx : IsBinaryVec x) :
    (w < followerValue z c Q x →
        IsFollowerFeasible c Q x (enhancedIntSeparation z c Q w x) ∧
          w < z (enhancedIntSeparation z c Q w x)) ∧
      (followerValue z c Q x ≤ w → enhancedIntSeparation z c Q w x = ∅) := by
  let Sg := (greedyFollowerList z c Q (availableSet x)).toFinset
  have hSg : IsFollowerFeasible c Q x Sg :=
    isFollowerFeasible_iff.mpr
      ⟨(IsBinaryVec.subset_availableSet_iff_disjoint hx).mp
          (greedyFollowerList_subset z c Q (availableSet x)),
        greedyFollowerList_isKnapsackFeasible z hQ (availableSet x)⟩
  constructor
  · intro hw
    rw [enhancedIntSeparation_def]
    dsimp only
    by_cases hgt : w < z Sg
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hgt)]
      exact ⟨hSg, hgt⟩
    · have hex : ∃ S, IsFollowerFeasible c Q x S ∧ w < z S := by
        obtain ⟨S, hS, hzS⟩ := exists_isFollowerFeasible_eq_followerValue (z := z)
          (followerFeasibleFinset_nonempty_of_nonneg hQ x)
        exact ⟨S, hS, hzS.symm ▸ hw⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hgt), dite_eq_left_of_eq_true (eq_true hex)]
      exact Classical.choose_spec hex
  · intro hw
    rw [enhancedIntSeparation_def]
    dsimp only
    have hnotSg : ¬ w < z Sg := not_lt.mpr ((le_followerValue hSg).trans hw)
    have hnotEx : ¬ ∃ S, IsFollowerFeasible c Q x S ∧ w < z S := by
      rintro ⟨S, hS, hlt⟩
      exact not_lt.mpr ((le_followerValue hS).trans hw) hlt
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnotSg),
      dite_eq_right_of_eq_false (eq_false hnotEx)]

/-- Equivalence between finding a `(SEP)`-feasible pair `(θ, y)` with `w < θ` and strict violation
`w < followerValue z c Q x`, assuming nonempty follower feasible set. -/
theorem exists_sepMip_gt_iff_lt_followerValue_of_nonempty {z : Finset N → ℝ}
    (hz : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} (hx : IsBinaryVec x)
    (hne : (followerFeasibleFinset c Q x).Nonempty) {w : ℝ} :
    (∃ θ y, IsSepMipFeasible z c Q x θ y ∧ w < θ) ↔ w < followerValue z c Q x := by
  have hgreat := isGreatest_sepMip_eq_followerValue hz hx hne
  constructor
  · rintro ⟨θ, y, hy, hlt⟩
    exact hlt.trans_le (hgreat.2 ⟨y, hy⟩)
  · intro hw
    obtain ⟨y, hy⟩ := hgreat.1
    exact ⟨followerValue z c Q x, y, hy, hw⟩

/-- Bridge between `(SEP)` and the follower value function: under submodular `z`, nonnegative
knapsack capacities `0 ≤ Q`, and binary `x`, there exists a `(SEP)`-feasible pair `(θ, y)` with
`w < θ` if and only if `w < followerValue z c Q x`. -/
theorem exists_sepMip_gt_iff_lt_followerValue {z : Finset N → ℝ} (hz : TauCeti.IsSubmodular z)
    {c : ι → N → ℝ} {Q : ι → ℝ} (hQ : ∀ l, 0 ≤ Q l) {x : N → ℝ} (hx : IsBinaryVec x) {w : ℝ} :
    (∃ θ y, IsSepMipFeasible z c Q x θ y ∧ w < θ) ↔ w < followerValue z c Q x :=
  exists_sepMip_gt_iff_lt_followerValue_of_nonempty hz hx
    (followerFeasibleFinset_nonempty_of_nonneg hQ x)

/-- Bridge between `(SEP)` and the fallback search in Algorithm 2 (`enhancedIntSeparation`): a
`(SEP)`-feasible pair `(θ, y)` with `w < θ` exists if and only if there is a follower-feasible set
`S` with `w < z S`. -/
theorem exists_sepMip_gt_iff_exists_isFollowerFeasible {z : Finset N → ℝ}
    (hz : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} (hQ : ∀ l, 0 ≤ Q l)
    {x : N → ℝ} (hx : IsBinaryVec x) {w : ℝ} :
    (∃ θ y, IsSepMipFeasible z c Q x θ y ∧ w < θ) ↔ ∃ S, IsFollowerFeasible c Q x S ∧ w < z S := by
  rw [exists_sepMip_gt_iff_lt_followerValue hz hQ hx]
  refine ⟨fun hw ↦ ?_, fun ⟨S, hS, hlt⟩ ↦ hlt.trans_le (le_followerValue hS)⟩
  obtain ⟨S, hS, hzS⟩ := exists_isFollowerFeasible_eq_followerValue (z := z)
    (followerFeasibleFinset_nonempty_of_nonneg hQ x)
  exact ⟨S, hS, hzS.symm ▸ hw⟩

/-- Bridge between `(SEP)` and violated basic SICs in Algorithm 2: for monotone submodular `z`,
nonnegative `c` and `Q`, and binary `x`, `(SEP)` admits `θ > w` if and only if some
knapsack-feasible set yields a strictly violated basic SIC at `(w, x)`. -/
theorem exists_sepMip_gt_iff_violated_basicSIC {z : Finset N → ℝ} (hmono : Monotone z)
    (hz : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} (hc : ∀ l i, 0 ≤ c l i)
    (hQ : ∀ l, 0 ≤ Q l) {x : N → ℝ} (hx : IsBinaryVec x) {w : ℝ} :
    (∃ θ y, IsSepMipFeasible z c Q x θ y ∧ w < θ) ↔
      ∃ S, IsKnapsackFeasible c Q S ∧ w < basicSICRhs z S x := by
  rw [exists_sepMip_gt_iff_lt_followerValue hz hQ hx,
    exists_violated_basicSIC_iff_lt_followerValue hmono hz hc hx
      (followerFeasibleFinset_nonempty_of_nonneg hQ x)]

/-- Bridge between `(SEP)` and violated improved SICs in Algorithm 2: for monotone submodular `z`,
nonnegative `c` and `Q`, and binary `x`, `(SEP)` admits `θ > w` if and only if some ordered
knapsack-feasible set yields a strictly violated improved SIC at `(w, x)`. -/
theorem exists_sepMip_gt_iff_violated_improvedSIC {z : Finset N → ℝ} (hmono : Monotone z)
    (hz : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} (hc : ∀ l i, 0 ≤ c l i)
    (hQ : ∀ l, 0 ≤ Q l) {x : N → ℝ} (hx : IsBinaryVec x) {w : ℝ} :
    (∃ θ y, IsSepMipFeasible z c Q x θ y ∧ w < θ) ↔
      ∃ (S : Finset N) (σ : Fin S.card → N),
        IsKnapsackFeasible c Q S ∧ Finset.univ.image σ = S ∧ w < improvedSICRhs z σ x := by
  rw [exists_sepMip_gt_iff_lt_followerValue hz hQ hx,
    exists_violated_improvedSIC_iff_lt_followerValue hmono hz hc hx
      (followerFeasibleFinset_nonempty_of_nonneg hQ x)]

/-- Direct bridge between `(SEP)` and Algorithm 2 (`enhancedIntSeparation`): `(SEP)` admits a
feasible pair `(θ, y)` with `w < θ` if and only if `enhancedIntSeparation z c Q w x` returns a
follower-feasible set `S` satisfying `w < z S`. -/
theorem exists_sepMip_gt_iff_enhancedIntSeparation {z : Finset N → ℝ}
    (hz : TauCeti.IsSubmodular z) {c : ι → N → ℝ} {Q : ι → ℝ} (hQ : ∀ l, 0 ≤ Q l) (w : ℝ)
    {x : N → ℝ} (hx : IsBinaryVec x) :
    (∃ θ y, IsSepMipFeasible z c Q x θ y ∧ w < θ) ↔
      IsFollowerFeasible c Q x (enhancedIntSeparation z c Q w x) ∧
        w < z (enhancedIntSeparation z c Q w x) := by
  rw [exists_sepMip_gt_iff_lt_followerValue hz hQ hx]
  have hspec := enhancedIntSeparation_spec (c := c) z hQ w hx
  exact ⟨hspec.1, fun ⟨hfeas, hw⟩ ↦ hw.trans_le (le_followerValue hfeas)⟩

end EnhancedSeparation

end Papers.arxiv_2103_15788

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Malencia, Vijay Kumar, George
   Pappas, Amanda Prorok, "Fair Robust Assignment using Redundancy", arXiv:2102.06265v1,
   https://arxiv.org/abs/2102.06265v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06265.Algorithm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Theorem 1 and Eq. (6), Standing-Hypothesis Witness, and Sharp Repairs

Formal refutations of Theorem 1 (`\label{T}`, `main.tex:281-288`) and Eq. (`\label{alpha}`,
`main.tex:291-295`) of *Fair Robust Assignment using Redundancy* (`arXiv:2102.06265`), together
with a joint standing-hypothesis non-vacuity witness and two sharp repaired theorems proved
strictly under standard Lean axioms.

## Main results

* `Papers.arxiv_2102_06265.theorem_1_standing_hypotheses_nonvacuous`: proves that all standing
  and local hypotheses of Sections II–IV hold simultaneously on a concrete non-degenerate
  instance (`N = 25` agents, `M = 2` tasks, `N_d = 5`, mutually independent positive-integer
  edge cost random variables, exact first-come first-to-serve expected-minimum costs, valid
  initial assignment `O`, and `N_d ≤ (N - M) / α + M`).
* `Papers.arxiv_2102_06265.theorem_1_refuted_partition_constraint` and
  `theorem_1_refuted_concrete_gra`: refutation of Theorem 1 (`main.tex:281-288`). Under
  Problem 1's partition-matroid agent-exclusivity constraint, for **every** tie-breaking rule of
  GRA and **every** relaxation factor `r : ℝ`, Algorithm 1 returns `A_f` with
  `max_j J_j(A_f) ≥ 10 > 6 = min_{|A| ≤ N_d - M} max_j J_j(A)`.
* `Papers.arxiv_2102_06265.eq_alpha_refuted_unconstrained`: refutation of Eq. (`\label{alpha}`,
  `main.tex:293`) even when the agent-exclusivity constraint is dropped (`M = 6`, `J_j ∈ {1, 2}`,
  `paperAlpha = 1`, where unconstrained greedy requires `3 > 2 = OPT`).
* `Papers.arxiv_2102_06265.fsra_unconstrained_sharp_repair`: sharp repair in the unconstrained
  setting using integer-floored threshold `⌊ξ⌋` and
  `sharpUnconstrainedAlpha J = 1 + log (M * (max_j J_j(∅) - 1))`.
* `Papers.arxiv_2102_06265.fsra_homogeneous_exact`: sharp repair under the partition-matroid
  agent-exclusivity constraint for homogeneous task-local antitone discrete-convex costs (`α = 1`).
-/

public section

namespace Papers.arxiv_2102_06265

/-! ## Part 1: Refutation of Theorem 1 under Partition-Matroid Agent Exclusivity -/

section PartitionRefutation

/-- Concrete initial non-redundant assignment `O = {(0, 0), (1, 1)}` on `N = 25` agents and
`M = 2` tasks. -/
def ceInitial : Finset (Fin 25 × Fin 2) :=
  {(0, 0), (1, 1)}

/-- Uniform probability weights `1 / 4` on `Ω = Fin 2 × Fin 2`. -/
noncomputable def ceProb (_ : Fin 2 × Fin 2) : ℝ :=
  1 / 4

/-- Mutually independent strictly positive integer random costs on `Ω = Fin 2 × Fin 2`:
* On task `0`: agent `2` has deterministic cost `2`; agents `3` and `4` independently take values
  `2` or `18` with probability `1/2` each; all other agents (including `0`) have cost `18`.
* On task `1`: agent `2` has deterministic cost `6`; all other agents (including `1`) have cost
  `17`. -/
def ceRandomCost (ω : Fin 2 × Fin 2) (i : Fin 25) (j : Fin 2) : ℝ :=
  if j.val = 0 then
    if i.val = 2 then 2
    else if i.val = 3 then (if ω.1.val = 0 then 2 else 18)
    else if i.val = 4 then (if ω.2.val = 0 then 2 else 18)
    else 18
  else
    if i.val = 2 then 6 else 17

/-- `ceInitial` is a valid initial non-redundant assignment. -/
theorem ceInitial_isInitialAssignment : IsInitialAssignment ceInitial := by
  refine ⟨?_, ?_⟩
  · intro i
    rw [card_assignedTasks_le_one_iff]
    intro j₁ j₂ h₁ h₂
    simp only [ceInitial, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rfl
  · intro j
    fin_cases j
    · change (assignedAgents ceInitial 0).card = 1
      have h : assignedAgents ceInitial 0 = {0} := by
        ext i
        simp only [mem_assignedAgents_iff, ceInitial, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, Fin.isValue, and_true, Fin.reduceEq, and_false, or_false]
      rw [h, Finset.card_singleton]
    · change (assignedAgents ceInitial 1).card = 1
      have h : assignedAgents ceInitial 1 = {1} := by
        ext i
        simp only [mem_assignedAgents_iff, ceInitial, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_false, and_true, false_or]
      rw [h, Finset.card_singleton]

/-- Exact first-come first-to-serve expected-minimum cost functions for the counterexample. -/
noncomputable def ceCost (j : Fin 2) (A : Finset (Fin 25 × Fin 2)) : ℝ :=
  expectedMinCost ceInitial ceInitial_isInitialAssignment.assignedAgents_nonempty ceProb
    ceRandomCost j A

/-- Every probability weight in `ceProb` is nonnegative and sums to `1`. -/
theorem ceProb_isDistribution :
    (∀ ω, 0 ≤ ceProb ω) ∧ ∑ ω : Fin 2 × Fin 2, ceProb ω = 1 := by
  refine ⟨fun _ ↦ by norm_num [ceProb], ?_⟩
  simp only [ceProb, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

/-- Every edge cost realization `ceRandomCost ω i j` is a strictly positive integer. -/
theorem ceRandomCost_pos_int (ω : Fin 2 × Fin 2) (i : Fin 25) (j : Fin 2) :
    ∃ n : ℕ, 1 ≤ n ∧ ceRandomCost ω i j = n := by
  unfold ceRandomCost
  split_ifs
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨18, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨18, by omega, by norm_num⟩
  · exact ⟨18, by omega, by norm_num⟩
  · exact ⟨6, by omega, by norm_num⟩
  · exact ⟨17, by omega, by norm_num⟩

/-- Mutual independence of all edge cost random variables `ceRandomCost`: for any event predicate
`E : Fin 25 × Fin 2 → ℝ → Prop`, the joint probability under `ceProb` equals the product of the
marginal probabilities across all `50` edges. -/
theorem ceRandomCost_mutually_independent (E : Fin 25 × Fin 2 → ℝ → Prop)
    [∀ e x, Decidable (E e x)] :
    (∑ ω : Fin 2 × Fin 2, if ∀ e : Fin 25 × Fin 2, E e (ceRandomCost ω e.1 e.2) then ceProb ω
      else 0) =
    ∏ e : Fin 25 × Fin 2,
      (∑ ω : Fin 2 × Fin 2, if E e (ceRandomCost ω e.1 e.2) then ceProb ω else 0) := by
  -- Only `(3, 0)` (depending on `ω.1`) and `(4, 0)` (depending on `ω.2`) are non-constant.
  have hconst : ∀ e : Fin 25 × Fin 2, e ≠ (3, 0) → e ≠ (4, 0) →
      ∀ ω : Fin 2 × Fin 2, ceRandomCost ω e.1 e.2 = ceRandomCost (0, 0) e.1 e.2 := by
    intro ⟨i, j⟩ h3 h4 ω
    unfold ceRandomCost
    by_cases hj : j.val = 0
    · have hi3 : i.val ≠ 3 := fun h ↦ h3 (Prod.ext (Fin.ext h) (Fin.ext hj))
      have hi4 : i.val ≠ 4 := fun h ↦ h4 (Prod.ext (Fin.ext h) (Fin.ext hj))
      simp only [hj, hi3, hi4, ↓reduceIte]
    · simp only [hj, ↓reduceIte]
  have hmarg_const : ∀ e : Fin 25 × Fin 2, e ≠ (3, 0) → e ≠ (4, 0) →
      (∑ ω : Fin 2 × Fin 2, if E e (ceRandomCost ω e.1 e.2) then ceProb ω else 0) =
        if E e (ceRandomCost (0, 0) e.1 e.2) then 1 else 0 := by
    intro e h3 h4
    have heq : ∀ ω, ceRandomCost ω e.1 e.2 = ceRandomCost (0, 0) e.1 e.2 := hconst e h3 h4
    simp_rw [heq]
    split_ifs
    · exact ceProb_isDistribution.2
    · exact Finset.sum_const_zero
  by_cases hother : ∀ e : Fin 25 × Fin 2, e ≠ (3, 0) → e ≠ (4, 0) →
      E e (ceRandomCost (0, 0) e.1 e.2)
  · -- All constant edges satisfy `E`; both sides reduce to the product over `(3, 0)` and `(4, 0)`.
    have hprod_rest :
        ∏ e : Fin 25 × Fin 2,
          (∑ ω : Fin 2 × Fin 2, if E e (ceRandomCost ω e.1 e.2) then ceProb ω else 0) =
        (∑ ω : Fin 2 × Fin 2, if E (3, 0) (ceRandomCost ω 3 0) then ceProb ω else 0) *
        (∑ ω : Fin 2 × Fin 2, if E (4, 0) (ceRandomCost ω 4 0) then ceProb ω else 0) := by
      have hpair : ({(3, 0), (4, 0)} : Finset (Fin 25 × Fin 2)) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.prod_subset hpair]
      · rw [Finset.prod_pair (by decide : ((3 : Fin 25), (0 : Fin 2)) ≠ (4, 0))]
      · intro e _ he
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
        rw [hmarg_const e he.1 he.2]
        simp only [hother e he.1 he.2, ↓reduceIte]
    rw [hprod_rest]
    have hlhs :
        (∑ ω : Fin 2 × Fin 2, if ∀ e : Fin 25 × Fin 2, E e (ceRandomCost ω e.1 e.2) then ceProb ω
          else 0) =
        ∑ ω : Fin 2 × Fin 2,
          if E (3, 0) (ceRandomCost ω 3 0) ∧ E (4, 0) (ceRandomCost ω 4 0) then ceProb ω
          else 0 := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      congr 1
      refine propext ⟨fun h ↦ ⟨h (3, 0), h (4, 0)⟩, fun ⟨h3, h4⟩ e ↦ ?_⟩
      by_cases he3 : e = (3, 0)
      · exact he3 ▸ h3
      · by_cases he4 : e = (4, 0)
        · exact he4 ▸ h4
        · rw [hconst e he3 he4 ω]
          exact hother e he3 he4
    rw [hlhs]
    have hsum4 : ∀ f : Fin 2 × Fin 2 → ℝ,
        ∑ ω : Fin 2 × Fin 2, f ω = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
      intro f
      rw [Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_two]
      ring
    rw [hsum4, hsum4, hsum4]
    have hc3_00 : ceRandomCost (0, 0) 3 0 = 2 := by norm_num [ceRandomCost]
    have hc3_01 : ceRandomCost (0, 1) 3 0 = 2 := by norm_num [ceRandomCost]
    have hc3_10 : ceRandomCost (1, 0) 3 0 = 18 := by norm_num [ceRandomCost]
    have hc3_11 : ceRandomCost (1, 1) 3 0 = 18 := by norm_num [ceRandomCost]
    have hc4_00 : ceRandomCost (0, 0) 4 0 = 2 := by norm_num [ceRandomCost]
    have hc4_01 : ceRandomCost (0, 1) 4 0 = 18 := by norm_num [ceRandomCost]
    have hc4_10 : ceRandomCost (1, 0) 4 0 = 2 := by norm_num [ceRandomCost]
    have hc4_11 : ceRandomCost (1, 1) 4 0 = 18 := by norm_num [ceRandomCost]
    simp only [hc3_00, hc3_01, hc3_10, hc3_11, hc4_00, hc4_01, hc4_10, hc4_11, ceProb]
    by_cases p0 : E (3, 0) 2 <;> by_cases p1 : E (3, 0) 18 <;>
      by_cases q0 : E (4, 0) 2 <;> by_cases q1 : E (4, 0) 18 <;>
      simp only [p0, p1, q0, q1, and_true, and_false, ↓reduceIte] <;> norm_num
  · -- Some constant edge fails `E`, so both sides are `0`.
    push Not at hother
    obtain ⟨e₀, he3, he4, hnot⟩ := hother
    have hlhs :
        (∑ ω : Fin 2 × Fin 2, if ∀ e : Fin 25 × Fin 2, E e (ceRandomCost ω e.1 e.2) then ceProb ω
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      have hfail : ¬ ∀ e : Fin 25 × Fin 2, E e (ceRandomCost ω e.1 e.2) := fun hall ↦
        hnot (hconst e₀ he3 he4 ω ▸ hall e₀)
      simp only [hfail, ↓reduceIte]
    have hrhs :
        (∏ e : Fin 25 × Fin 2,
          (∑ ω : Fin 2 × Fin 2, if E e (ceRandomCost ω e.1 e.2) then ceProb ω else 0)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      rw [hmarg_const e₀ he3 he4]
      simp only [hnot, ↓reduceIte]
    rw [hlhs, hrhs]

/-- Exact closed-form evaluation of `detMinCost` for task `0` in the counterexample. -/
private theorem detMinCost_ce_zero (ω : Fin 2 × Fin 2) (A : Finset (Fin 25 × Fin 2)) :
    detMinCost ceInitial ceInitial_isInitialAssignment.assignedAgents_nonempty
      (ceRandomCost ω) 0 A =
    if (2, 0) ∈ A ∨ ((3, 0) ∈ A ∧ ω.1.val = 0) ∨ ((4, 0) ∈ A ∧ ω.2.val = 0) then 2 else 18 := by
  have h0mem : ((0 : Fin 25), (0 : Fin 2)) ∈ A ∪ ceInitial :=
    Finset.mem_union_right _ (by simp [ceInitial])
  have h0val : ceRandomCost ω 0 0 = 18 := by norm_num [ceRandomCost]
  have hge2 : ∀ i, (i, (0 : Fin 2)) ∈ A ∪ ceInitial → (2 : ℝ) ≤ ceRandomCost ω i 0 := by
    intro i _
    unfold ceRandomCost
    simp only [Fin.val_zero, ↓reduceIte]
    split_ifs <;> norm_num
  split_ifs with hcond
  · refine le_antisymm ?_ (le_detMinCost _ _ _ _ _ hge2)
    rcases hcond with h2 | ⟨h3, hω1⟩ | ⟨h4, hω2⟩
    · exact (detMinCost_le _ _ _ _ _ (Finset.mem_union_left _ h2)).trans_eq
        (by norm_num [ceRandomCost])
    · exact (detMinCost_le _ _ _ _ _ (Finset.mem_union_left _ h3)).trans_eq
        (by simp [ceRandomCost, hω1])
    · exact (detMinCost_le _ _ _ _ _ (Finset.mem_union_left _ h4)).trans_eq
        (by simp [ceRandomCost, hω2])
  · push Not at hcond
    obtain ⟨h2, h3, h4⟩ := hcond
    refine le_antisymm
      ((detMinCost_le _ _ _ _ _ h0mem).trans_eq h0val)
      (le_detMinCost _ _ _ _ _ fun i hi ↦ ?_)
    have himem : (i, (0 : Fin 2)) ∈ A ∨ (i, (0 : Fin 2)) ∈ ceInitial := Finset.mem_union.mp hi
    unfold ceRandomCost
    simp only [Fin.val_zero, ↓reduceIte]
    split_ifs with hi2 hi3 hω1 hi4 hω2
    · have hi_eq : i = 2 := Fin.ext hi2
      subst hi_eq
      rcases himem with hA | hO
      · exact absurd hA h2
      · simp [ceInitial] at hO
    · have hi_eq : i = 3 := Fin.ext hi3
      subst hi_eq
      rcases himem with hA | hO
      · exact absurd hω1 (h3 hA)
      · simp [ceInitial] at hO
    · exact le_rfl
    · have hi_eq : i = 4 := Fin.ext hi4
      subst hi_eq
      rcases himem with hA | hO
      · exact absurd hω2 (h4 hA)
      · simp [ceInitial] at hO
    · exact le_rfl
    · exact le_rfl

/-- Exact closed-form evaluation of `detMinCost` for task `1` in the counterexample. -/
private theorem detMinCost_ce_one (ω : Fin 2 × Fin 2) (A : Finset (Fin 25 × Fin 2)) :
    detMinCost ceInitial ceInitial_isInitialAssignment.assignedAgents_nonempty
      (ceRandomCost ω) 1 A =
    if (2, 1) ∈ A then 6 else 17 := by
  have h1mem : ((1 : Fin 25), (1 : Fin 2)) ∈ A ∪ ceInitial :=
    Finset.mem_union_right _ (by simp [ceInitial])
  have h1val : ceRandomCost ω 1 1 = 17 := by norm_num [ceRandomCost]
  have hge6 : ∀ i, (i, (1 : Fin 2)) ∈ A ∪ ceInitial → (6 : ℝ) ≤ ceRandomCost ω i 1 := by
    intro i _
    unfold ceRandomCost
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
    split_ifs <;> norm_num
  split_ifs with h2
  · refine le_antisymm ?_ (le_detMinCost _ _ _ _ _ hge6)
    exact (detMinCost_le _ _ _ _ _ (Finset.mem_union_left _ h2)).trans_eq
      (by norm_num [ceRandomCost])
  · refine le_antisymm
      ((detMinCost_le _ _ _ _ _ h1mem).trans_eq h1val)
      (le_detMinCost _ _ _ _ _ fun i hi ↦ ?_)
    have himem : (i, (1 : Fin 2)) ∈ A ∨ (i, (1 : Fin 2)) ∈ ceInitial := Finset.mem_union.mp hi
    unfold ceRandomCost
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
    split_ifs with hi2
    · have hi_eq : i = 2 := Fin.ext hi2
      subst hi_eq
      rcases himem with hA | hO
      · exact absurd hA h2
      · simp [ceInitial] at hO
    · exact le_rfl

/-- Exact closed-form evaluation of `ceCost 0 A`: takes values strictly in `{2, 6, 10, 18}`. -/
theorem ceCost_zero_eq (A : Finset (Fin 25 × Fin 2)) :
    ceCost 0 A =
      if (2, 0) ∈ A then 2
      else if (3, 0) ∈ A ∧ (4, 0) ∈ A then 6
      else if (3, 0) ∈ A ∨ (4, 0) ∈ A then 10
      else 18 := by
  unfold ceCost
  rw [expectedMinCost_eq_sum]
  simp_rw [detMinCost_ce_zero, ceProb]
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]
  by_cases h2 : ((2 : Fin 25), (0 : Fin 2)) ∈ A <;>
    by_cases h3 : ((3 : Fin 25), (0 : Fin 2)) ∈ A <;>
    by_cases h4 : ((4 : Fin 25), (0 : Fin 2)) ∈ A <;>
    simp only [h2, h3, h4, Fin.val_zero, Fin.val_one, one_ne_zero,
      and_true, and_false, or_true, or_false, ↓reduceIte] <;> norm_num

/-- Exact closed-form evaluation of `ceCost 1 A`: takes values strictly in `{6, 17}`. -/
theorem ceCost_one_eq (A : Finset (Fin 25 × Fin 2)) :
    ceCost 1 A = if (2, 1) ∈ A then 6 else 17 := by
  unfold ceCost
  rw [expectedMinCost_eq_sum]
  simp_rw [detMinCost_ce_one, ceProb]
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]
  by_cases h2 : ((2 : Fin 25), (1 : Fin 2)) ∈ A <;> simp only [h2, ↓reduceIte] <;> norm_num

/-- Every expected cost `ceCost j A` is a strictly positive integer (`∈ {2, 6, 10, 17, 18}`). -/
theorem ceCost_pos_int (j : Fin 2) (A : Finset (Fin 25 × Fin 2)) :
    ∃ n : ℕ, 1 ≤ n ∧ ceCost j A = n := by
  fin_cases j
  · change ∃ n : ℕ, 1 ≤ n ∧ ceCost 0 A = n
    rw [ceCost_zero_eq]
    split_ifs
    · exact ⟨2, by omega, by norm_num⟩
    · exact ⟨6, by omega, by norm_num⟩
    · exact ⟨10, by omega, by norm_num⟩
    · exact ⟨18, by omega, by norm_num⟩
  · change ∃ n : ℕ, 1 ≤ n ∧ ceCost 1 A = n
    rw [ceCost_one_eq]
    split_ifs
    · exact ⟨6, by omega, by norm_num⟩
    · exact ⟨17, by omega, by norm_num⟩

/-- Exact formula for `avgTruncatedCost ceCost ξ A`. -/
private theorem avgTruncatedCost_ceCost_eq (ξ : ℝ) (A : Finset (Fin 25 × Fin 2)) :
    avgTruncatedCost ceCost ξ A = (max (ceCost 0 A) ξ + max (ceCost 1 A) ξ) / 2 := by
  rw [avgTruncatedCost_eq, Fin.sum_univ_two, Fintype.card_fin]
  norm_num

/-- Optimal redundant assignment `A* = {(3, 0), (4, 0), (2, 1)}` of cardinality `3 = N_d - M`. -/
def ceOpt : Finset (Fin 25 × Fin 2) :=
  {(3, 0), (4, 0), (2, 1)}

/-- `ceOpt` is FSRA-feasible for `N_d = 5` and achieves maximum task cost `6`. -/
theorem ceOpt_feasible_and_cost :
    IsFSRAFeasible ceInitial 5 ceOpt ∧ maxCost ceCost ceOpt = 6 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    rw [mem_groundSet_iff]
    simp only [ceOpt, ceInitial, Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl <;> decide
  · have hcard : ceOpt.card = 3 := by decide
    rw [hcard, Fintype.card_fin]
  · rw [respectsAgentCap_iff]
    intro i
    rw [card_assignedTasks_le_one_iff]
    intro j₁ j₂ h₁ h₂
    simp only [Finset.mem_union, ceOpt, ceInitial, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at h₁ h₂
    rcases h₁ with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rcases h₂ with (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩) | (⟨h, rfl⟩ | ⟨h, rfl⟩) <;>
      first | rfl | exact absurd h (by decide)
  · rw [maxCost_fin2, ceCost_zero_eq, ceCost_one_eq]
    have h20 : ((2 : Fin 25), (0 : Fin 2)) ∉ ceOpt := by decide
    have h30 : ((3 : Fin 25), (0 : Fin 2)) ∈ ceOpt := by decide
    have h40 : ((4 : Fin 25), (0 : Fin 2)) ∈ ceOpt := by decide
    have h21 : ((2 : Fin 25), (1 : Fin 2)) ∈ ceOpt := by decide
    simp only [h20, h30, h40, h21, and_self, ↓reduceIte]
    norm_num

/-- Deployment-size constraint (`main.tex:254`): `paperAlpha ceCost * (5 - 2) ≤ 25 - 2`,
equivalently `5 ≤ (25 - 2) / paperAlpha ceCost + 2`. -/
theorem ce_deployment_size_bound :
    paperAlpha ceCost * ((5 : ℝ) - 2) ≤ (25 : ℝ) - 2 ∧
      (5 : ℝ) ≤ ((25 : ℝ) - 2) / paperAlpha ceCost + 2 := by
  have hmax0 : maxCost ceCost ∅ = 18 := by
    rw [maxCost_fin2, ceCost_zero_eq, ceCost_one_eq]
    norm_num
  have halpha_eq : paperAlpha ceCost = 1 + Real.log 17 := by
    rw [paperAlpha_eq, hmax0]
    norm_num
  have hlog_pos : 0 < Real.log 17 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 17 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
    have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp3] at hpow
    linarith [show (17 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]
  have h1 : paperAlpha ceCost * ((5 : ℝ) - 2) ≤ (25 : ℝ) - 2 := by
    rw [halpha_eq]
    linarith
  have hpos : 0 < paperAlpha ceCost := by rw [halpha_eq]; linarith
  exact ⟨h1, (deployment_size_bound_iff hpos).mp h1⟩

/-- **Standing-Hypothesis Non-Vacuity Witness** for Theorem 1 (`main.tex:281-288`): all standing
and local hypotheses of Sections II–IV hold simultaneously on the non-degenerate instance
`(Fin 25, Fin 2, ceInitial, 5, ceProb, ceRandomCost, ceCost)`. -/
theorem theorem_1_standing_hypotheses_nonvacuous :
    IsInitialAssignment ceInitial ∧
    (Fintype.card (Fin 2) ≤ 5) ∧
    (∀ ω, 0 ≤ ceProb ω) ∧
    (∑ ω : Fin 2 × Fin 2, ceProb ω = 1) ∧
    (∀ ω i j, ∃ n : ℕ, 1 ≤ n ∧ ceRandomCost ω i j = n) ∧
    (∀ j, IsSupermodular (ceCost j)) ∧
    (∀ j, Antitone (ceCost j)) ∧
    (∀ j A, ∃ n : ℕ, 1 ≤ n ∧ ceCost j A = n) ∧
    ((5 : ℝ) ≤ ((25 : ℝ) - 2) / paperAlpha ceCost + 2) ∧
    IsFSRAFeasible ceInitial 5 ceOpt := by
  refine ⟨ceInitial_isInitialAssignment, by decide, ceProb_isDistribution.1,
    ceProb_isDistribution.2, ceRandomCost_pos_int, ?_, ?_, ceCost_pos_int,
    ce_deployment_size_bound.2, ceOpt_feasible_and_cost.1⟩
  · intro j
    exact isSupermodular_expectedMinCost ceInitial
      ceInitial_isInitialAssignment.assignedAgents_nonempty ceProb_isDistribution.1 ceRandomCost j
  · intro j
    exact antitone_expectedMinCost ceInitial
      ceInitial_isInitialAssignment.assignedAgents_nonempty ceProb_isDistribution.1 ceRandomCost j

/-- Key Lemma A: for every threshold `ξ < 10` and **every** tie-breaking-independent greedy run
of GRA on `ceCost`, GRA uniquely picks `(2, 0)` at step 0, locking agent `2` out of task `1`, so
GRA never achieves `avgTruncatedCost ceCost ξ (S k) ≤ ξ`. -/
theorem ce_gra_fails_below_ten {ξ : ℝ} (hξ : ξ < 10) {S : ℕ → Finset (Fin 25 × Fin 2)} {k : ℕ}
    (hrun : IsGreedyCoverRun (groundSet ceInitial) (RespectsAgentCap ceInitial)
      (avgTruncatedCost ceCost ξ) ξ S k) :
    ¬ (avgTruncatedCost ceCost ξ (S k) ≤ ξ) := by
  have h20_ground : ((2 : Fin 25), (0 : Fin 2)) ∈ groundSet ceInitial := by
    rw [mem_groundSet_iff]
    decide
  have h20_cap : RespectsAgentCap ceInitial (insert ((2 : Fin 25), (0 : Fin 2)) ∅) := by
    rw [respectsAgentCap_iff]
    intro i
    rw [card_assignedTasks_le_one_iff]
    intro j₁ j₂ h₁ h₂
    simp only [Finset.mem_union, ceInitial, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      first | rfl | exact absurd h (by decide)
  have hkpos : 1 ≤ k := by
    by_contra hk0
    have hk : k = 0 := by omega
    subst hk
    rcases hrun.stop with hle | hnone
    · rw [hrun.init, avgTruncatedCost_ceCost_eq, ceCost_zero_eq, ceCost_one_eq] at hle
      have hmax1 : (18 : ℝ) ≤ max 18 ξ := le_max_left _ _
      have hmax2 : (17 : ℝ) ≤ max 17 ξ := le_max_left _ _
      norm_num at hle
      linarith
    · exact hnone (2, 0) h20_ground (hrun.init ▸ Finset.notMem_empty _)
        (hrun.init.symm ▸ h20_cap)
  obtain ⟨-, e, -, -, -, hS1, hmin⟩ := hrun.step 0 (by omega)
  rw [hrun.init] at hS1 hmin
  have hle20 := hmin (2, 0) h20_ground (Finset.notMem_empty _) h20_cap
  -- Prove `e = (2, 0)` by strict minimality of `avgTruncatedCost ceCost ξ {(2, 0)}`.
  have he_eq : e = (2, 0) := by
    by_contra hne
    rw [avgTruncatedCost_ceCost_eq, avgTruncatedCost_ceCost_eq] at hle20
    have hc20_0 : ceCost 0 (insert ((2 : Fin 25), (0 : Fin 2)) ∅) = 2 := by
      rw [ceCost_zero_eq]
      norm_num
    have hc20_1 : ceCost 1 (insert ((2 : Fin 25), (0 : Fin 2)) ∅) = 17 := by
      rw [ceCost_one_eq]
      have hnot : ((2 : Fin 25), (1 : Fin 2)) ∉
          insert ((2 : Fin 25), (0 : Fin 2)) (∅ : Finset (Fin 25 × Fin 2)) := by decide
      simp only [hnot, ↓reduceIte]
    rw [hc20_0, hc20_1] at hle20
    have h20not : ((2 : Fin 25), (0 : Fin 2)) ∉ insert e (∅ : Finset (Fin 25 × Fin 2)) := by
      simp [Ne.symm hne]
    by_cases he21 : e = (2, 1)
    · subst he21
      rw [ceCost_zero_eq, ceCost_one_eq] at hle20
      have h30 : ((3 : Fin 25), (0 : Fin 2)) ∉
          insert ((2 : Fin 25), (1 : Fin 2)) (∅ : Finset (Fin 25 × Fin 2)) := by decide
      have h40 : ((4 : Fin 25), (0 : Fin 2)) ∉
          insert ((2 : Fin 25), (1 : Fin 2)) (∅ : Finset (Fin 25 × Fin 2)) := by decide
      have h21in : ((2 : Fin 25), (1 : Fin 2)) ∈
          insert ((2 : Fin 25), (1 : Fin 2)) (∅ : Finset (Fin 25 × Fin 2)) :=
        Finset.mem_insert_self _ _
      simp only [h20not, h30, h40, h21in, and_self, or_self, ↓reduceIte] at hle20
      have hm1 : max (2 : ℝ) ξ ≤ max 6 ξ := max_le_max_right ξ (by norm_num)
      have hm2 : (18 : ℝ) ≤ max 18 ξ := le_max_left _ _
      have hm3 : max (17 : ℝ) ξ = 17 := max_eq_left (by linarith)
      linarith
    · have h21not : ((2 : Fin 25), (1 : Fin 2)) ∉ insert e (∅ : Finset (Fin 25 × Fin 2)) := by
        simp [Ne.symm he21]
      have hc1 : ceCost 1 (insert e ∅) = 17 := by
        rw [ceCost_one_eq]
        simp only [h21not, ↓reduceIte]
      have hc0_ge10 : 10 ≤ ceCost 0 (insert e ∅) := by
        rw [ceCost_zero_eq]
        have hnotboth : ¬ (((3 : Fin 25), (0 : Fin 2)) ∈ insert e (∅ : Finset (Fin 25 × Fin 2)) ∧
            ((4 : Fin 25), (0 : Fin 2)) ∈ insert e (∅ : Finset (Fin 25 × Fin 2))) := by
          rintro ⟨h3, h4⟩
          simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at h3 h4
          exact absurd (h3.trans h4.symm) (by decide)
        simp only [h20not, hnotboth, ↓reduceIte]
        split_ifs <;> norm_num
      rw [hc1] at hle20
      have hlt_max : max (2 : ℝ) ξ < max (ceCost 0 (insert e ∅)) ξ :=
        lt_of_lt_of_le (max_lt (by norm_num) hξ) (le_trans hc0_ge10 (le_max_left _ _))
      linarith
  -- Since `(2, 0) ∈ S 1 ⊆ S k` and `RespectsAgentCap ceInitial (S k)`, `(2, 1) ∉ S k`.
  have h20_in : ((2 : Fin 25), (0 : Fin 2)) ∈ S k :=
    hrun.mono hkpos le_rfl (hS1 ▸ he_eq ▸ Finset.mem_insert_self _ _)
  have hcap_k : RespectsAgentCap ceInitial (S k) :=
    hrun.feas (respectsAgentCap_empty ceInitial_isInitialAssignment.agent_cap) k le_rfl
  have h21_not : ((2 : Fin 25), (1 : Fin 2)) ∉ S k := by
    intro h21_in
    have huniq := card_assignedTasks_le_one_iff.mp (hcap_k.card_le_one 2) 0 1
      (Finset.mem_union_left _ h20_in) (Finset.mem_union_left _ h21_in)
    exact absurd huniq (by decide)
  intro hle
  have hJ1 : ceCost 1 (S k) ≤ ξ := (avgTruncatedCost_le_iff ceCost ξ (S k)).mp hle 1
  rw [ceCost_one_eq] at hJ1
  simp only [h21_not, ↓reduceIte] at hJ1
  linarith

/-- Key Lemma B: for every threshold `ξ ≥ 10` and **every** tie-breaking-independent greedy run
of GRA on `ceCost`, the returned assignment satisfies `10 ≤ maxCost ceCost (S k)`. -/
theorem ce_gra_cost_ge_ten_above {ξ : ℝ} (hξ : 10 ≤ ξ) {S : ℕ → Finset (Fin 25 × Fin 2)} {k : ℕ}
    (hrun : IsGreedyCoverRun (groundSet ceInitial) (RespectsAgentCap ceInitial)
      (avgTruncatedCost ceCost ξ) ξ S k) :
    10 ≤ maxCost ceCost (S k) := by
  by_contra hlt
  push Not at hlt
  rw [maxCost_fin2, max_lt_iff] at hlt
  obtain ⟨hJ0_lt, hJ1_lt⟩ := hlt
  have h21_in : ((2 : Fin 25), (1 : Fin 2)) ∈ S k := by
    by_contra h21
    rw [ceCost_one_eq] at hJ1_lt
    simp only [h21, ↓reduceIte] at hJ1_lt
    linarith
  have hcap_k : RespectsAgentCap ceInitial (S k) :=
    hrun.feas (respectsAgentCap_empty ceInitial_isInitialAssignment.agent_cap) k le_rfl
  have h20_not : ((2 : Fin 25), (0 : Fin 2)) ∉ S k := by
    intro h20_in
    have huniq := card_assignedTasks_le_one_iff.mp (hcap_k.card_le_one 2) 0 1
      (Finset.mem_union_left _ h20_in) (Finset.mem_union_left _ h21_in)
    exact absurd huniq (by decide)
  have h34_in : ((3 : Fin 25), (0 : Fin 2)) ∈ S k ∧ ((4 : Fin 25), (0 : Fin 2)) ∈ S k := by
    by_contra hnot
    rw [ceCost_zero_eq] at hJ0_lt
    simp only [h20_not, hnot, ↓reduceIte] at hJ0_lt
    split_ifs at hJ0_lt <;> linarith
  -- Find the exact insertion steps of `(3, 0)` and `(4, 0)`.
  have hex_step : ∀ x ∈ S k, ∃ t < k, x ∉ S t ∧ x ∈ S (t + 1) := by
    intro x hx
    classical
    have hex : ∃ t, x ∈ S t := ⟨k, hx⟩
    let m := Nat.find hex
    have hm_in : x ∈ S m := Nat.find_spec hex
    have hm_le : m ≤ k := Nat.find_min' hex hx
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, hrun.init] at hm_in
      exact Finset.notMem_empty x hm_in
    refine ⟨m - 1, by omega, Nat.find_min hex (by omega), ?_⟩
    rwa [Nat.sub_add_cancel hm_pos]
  obtain ⟨t₁, ht₁k, h3_not, h3_in⟩ := hex_step (3, 0) h34_in.1
  obtain ⟨t₂, ht₂k, h4_not, h4_in⟩ := hex_step (4, 0) h34_in.2
  have hne_t : t₁ ≠ t₂ := by
    intro heq
    subst heq
    obtain ⟨-, e, -, -, -, hSt, -⟩ := hrun.step t₁ ht₁k
    rw [hSt, Finset.mem_insert] at h3_in h4_in
    have he3 : ((3 : Fin 25), (0 : Fin 2)) = e := h3_in.resolve_right h3_not
    have he4 : ((4 : Fin 25), (0 : Fin 2)) = e := h4_in.resolve_right h4_not
    exact absurd (he3.trans he4.symm) (by decide)
  -- At `t = max t₁ t₂ < k`, one of `(3, 0), (4, 0)` is in `S t` and the other is inserted.
  have hsecond : ∃ t < k,
      (((3 : Fin 25), (0 : Fin 2)) ∈ S t ∨ ((4 : Fin 25), (0 : Fin 2)) ∈ S t) ∧
      ∃ e : Fin 25 × Fin 2, e.2 = 0 ∧ S (t + 1) = insert e (S t) := by
    rcases lt_or_gt_of_ne hne_t with hlt12 | hlt21
    · obtain ⟨-, e, -, -, -, hSt, -⟩ := hrun.step t₂ ht₂k
      have he4 : ((4 : Fin 25), (0 : Fin 2)) = e :=
        (Finset.mem_insert.mp (hSt ▸ h4_in)).resolve_right h4_not
      exact ⟨t₂, ht₂k, Or.inl (hrun.mono (Nat.succ_le_of_lt hlt12) (Nat.le_of_lt ht₂k) h3_in),
        e, he4 ▸ rfl, hSt⟩
    · obtain ⟨-, e, -, -, -, hSt, -⟩ := hrun.step t₁ ht₁k
      have he3 : ((3 : Fin 25), (0 : Fin 2)) = e :=
        (Finset.mem_insert.mp (hSt ▸ h3_in)).resolve_right h3_not
      exact ⟨t₁, ht₁k, Or.inr (hrun.mono (Nat.succ_le_of_lt hlt21) (Nat.le_of_lt ht₁k) h4_in),
        e, he3 ▸ rfl, hSt⟩
  obtain ⟨t, htk, h34_t, e, he_task0, hSt_eq⟩ := hsecond
  obtain ⟨hgt, e', -, -, -, hSt', hmin⟩ := hrun.step t htk
  have hJ0_t : ceCost 0 (S t) ≤ 10 := by
    rw [ceCost_zero_eq]
    split_ifs <;> norm_num
  have hJ0_t_le_ξ : ceCost 0 (S t) ≤ ξ := hJ0_t.trans hξ
  have h21_not_t : ((2 : Fin 25), (1 : Fin 2)) ∉ S t := by
    intro h21t
    rw [avgTruncatedCost_ceCost_eq, ceCost_one_eq, max_eq_right hJ0_t_le_ξ] at hgt
    simp only [h21t, ↓reduceIte, max_eq_right (by linarith : (6 : ℝ) ≤ ξ)] at hgt
    linarith
  have hξ_lt17 : ξ < 17 := by
    rw [avgTruncatedCost_ceCost_eq, ceCost_one_eq, max_eq_right hJ0_t_le_ξ] at hgt
    simp only [h21_not_t, ↓reduceIte] at hgt
    by_contra hge17
    push Not at hge17
    rw [max_eq_right hge17] at hgt
    linarith
  have h21_not_succ : ((2 : Fin 25), (1 : Fin 2)) ∉ S (t + 1) := by
    rw [hSt_eq, Finset.mem_insert]
    rintro (h | h)
    · have : (1 : Fin 2) = 0 := (congrArg Prod.snd h).trans he_task0
      exact absurd this (by decide)
    · exact h21_not_t h
  have hanti0 : Antitone (ceCost 0) :=
    antitone_expectedMinCost ceInitial ceInitial_isInitialAssignment.assignedAgents_nonempty
      ceProb_isDistribution.1 ceRandomCost 0
  have hJ0_succ_le_ξ : ceCost 0 (S (t + 1)) ≤ ξ :=
    (hanti0 (hrun.mono (Nat.le_succ t) (Nat.succ_le_of_lt htk))).trans hJ0_t_le_ξ
  have hval_succ : avgTruncatedCost ceCost ξ (S (t + 1)) = (ξ + 17) / 2 := by
    rw [avgTruncatedCost_ceCost_eq, max_eq_right hJ0_succ_le_ξ, ceCost_one_eq]
    simp only [h21_not_succ, ↓reduceIte, max_eq_left hξ_lt17.le]
  have h21_ground : ((2 : Fin 25), (1 : Fin 2)) ∈ groundSet ceInitial := by
    rw [mem_groundSet_iff]
    decide
  have h21_cap : RespectsAgentCap ceInitial (insert (2, 1) (S t)) :=
    hcap_k.subset (Finset.insert_subset h21_in (hrun.mono (Nat.le_of_lt htk) le_rfl))
  have hle_min := hmin (2, 1) h21_ground h21_not_t h21_cap
  rw [← hSt', hval_succ] at hle_min
  have hval_21 : avgTruncatedCost ceCost ξ (insert (2, 1) (S t)) = ξ := by
    have hJ0_21 : ceCost 0 (insert (2, 1) (S t)) ≤ ξ :=
      (hanti0 (Finset.subset_insert _ _)).trans hJ0_t_le_ξ
    rw [avgTruncatedCost_ceCost_eq, max_eq_right hJ0_21, ceCost_one_eq]
    simp only [Finset.mem_insert_self, ↓reduceIte, max_eq_right (by linarith : (6 : ℝ) ≤ ξ)]
    ring
  rw [hval_21] at hle_min
  linarith

/-- Quantitative cost-gap lower bound for Algorithm 1 on `ceCost`: for **every**
tie-breaking-consistent GRA solver `sub` and **every** relaxation factor `r : ℝ`, Algorithm 1
returns `A_f` with `maxCost ceCost A_f ≥ 10 > 6 = maxCost ceCost ceOpt`. -/
theorem theorem_1_refuted_cost_gap
    (sub : ℝ → Finset (Fin 25 × Fin 2))
    (hsub : ∀ ξ : ℝ, ∃ (S : ℕ → Finset (Fin 25 × Fin 2)) (k : ℕ),
      sub ξ = S k ∧
      IsGreedyCoverRun (groundSet ceInitial) (RespectsAgentCap ceInitial)
        (avgTruncatedCost ceCost ξ) ξ S k)
    (r : ℝ) :
    IsFSRAFeasible ceInitial 5 ceOpt ∧
    maxCost ceCost ceOpt = 6 ∧
    10 ≤ maxCost ceCost (fsraAlgorithm ceCost sub 5 r) ∧
    maxCost ceCost ceOpt < maxCost ceCost (fsraAlgorithm ceCost sub 5 r) := by
  have h10 : 10 ≤ maxCost ceCost (fsraAlgorithm ceCost sub 5 r) := by
    refine fsraAlgorithm_prop_of_accepted ceCost sub 5 r (fun A ↦ 10 ≤ maxCost ceCost A) ?_ ?_
    · rw [maxCost_fin2, ceCost_zero_eq, ceCost_one_eq]
      norm_num
    · intro ξ hacc _
      obtain ⟨S, k, hsub_eq, hrun⟩ := hsub ξ
      rw [hsub_eq] at hacc ⊢
      rcases lt_or_ge ξ 10 with hlt | hge
      · exact absurd hacc (ce_gra_fails_below_ten hlt hrun)
      · exact ce_gra_cost_ge_ten_above hge hrun
  exact ⟨ceOpt_feasible_and_cost.1, ceOpt_feasible_and_cost.2, h10,
    by linarith [ceOpt_feasible_and_cost.2]⟩

/-- **Refutation of Theorem 1** (`\label{T}`, `main.tex:281-288`): on the standing-hypothesis
instance `(Fin 25, Fin 2, ceInitial, 5, ceProb, ceRandomCost, ceCost)`, for **every**
tie-breaking-consistent GRA solver `sub` and **every** relaxation factor `r : ℝ` (including
`paperAlpha ceCost`), Algorithm 1 does **not** satisfy the claimed cost-optimality guarantee
`∀ A_opt, IsFSRAFeasible ceInitial 5 A_opt → max_j J_j(A_f) ≤ max_j J_j(A_opt)`. -/
theorem theorem_1_refuted_partition_constraint
    (sub : ℝ → Finset (Fin 25 × Fin 2))
    (hsub : ∀ ξ : ℝ, ∃ (S : ℕ → Finset (Fin 25 × Fin 2)) (k : ℕ),
      sub ξ = S k ∧
      IsGreedyCoverRun (groundSet ceInitial) (RespectsAgentCap ceInitial)
        (avgTruncatedCost ceCost ξ) ξ S k)
    (r : ℝ) :
    ¬ (∀ A_opt, IsFSRAFeasible ceInitial 5 A_opt →
        maxCost ceCost (fsraAlgorithm ceCost sub 5 r) ≤ maxCost ceCost A_opt) := by
  intro hall
  have hgap := theorem_1_refuted_cost_gap sub hsub r
  linarith [hall ceOpt hgap.1, hgap.2.2.2]

/-- Specialization of `theorem_1_refuted_partition_constraint` to the concrete executable `gra`
with any candidate ordering `u` of `groundSet ceInitial` and `paperAlpha ceCost`. -/
theorem theorem_1_refuted_concrete_gra (u : List (Fin 25 × Fin 2))
    (hu : u.toFinset = groundSet ceInitial) :
    ¬ (∀ A_opt, IsFSRAFeasible ceInitial 5 A_opt →
        maxCost ceCost
          (fsraAlgorithm ceCost (gra ceCost ceInitial u) 5 (paperAlpha ceCost)) ≤
          maxCost ceCost A_opt) := by
  exact theorem_1_refuted_partition_constraint (gra ceCost ceInitial u) (fun ξ ↦ by
    obtain ⟨S, k, -, heq, hrun⟩ := gra_isGreedyCoverRun ceCost ceInitial u ξ
    exact ⟨S, k, heq, hu ▸ hrun⟩) (paperAlpha ceCost)

end PartitionRefutation

/-! ## Part 2: Refutation of Eq. (6) even in the Unconstrained Setting (`main.tex:291-295`) -/

section UnconstrainedAlphaRefutation

/-- Coverage sets for the 6-task, 3-element unconstrained counterexample to Eq. (`\label{alpha}`):
* Element `0` covers `{0, 1, 3, 4}` (size `4`).
* Element `1` covers `{0, 1, 2}` (size `3`).
* Element `2` covers `{3, 4, 5}` (size `3`). -/
def uncCover : Fin 3 → Finset (Fin 6)
  | 0 => {0, 1, 3, 4}
  | 1 => {0, 1, 2}
  | 2 => {3, 4, 5}

/-- Unconstrained positive-integer supermodular task costs `J_j(A) ∈ {1, 2}`: `1` if task `j` is
covered by some `e ∈ A`, and `2` otherwise. -/
def uncCost (j : Fin 6) (A : Finset (Fin 3)) : ℝ :=
  if ∃ e ∈ A, j ∈ uncCover e then 1 else 2

/-- Each `uncCost j` is antitone. -/
theorem antitone_uncCost (j : Fin 6) : Antitone (uncCost j) := by
  intro A B hAB
  unfold uncCost
  split_ifs with hB hA hA
  · exact le_rfl
  · norm_num
  · obtain ⟨e, heA, hj⟩ := hA
    exact absurd ⟨e, hAB heA, hj⟩ hB
  · exact le_rfl

/-- Each `uncCost j` is supermodular. -/
theorem isSupermodular_uncCost (j : Fin 6) : IsSupermodular (uncCost j) := by
  rw [isSupermodular_iff_union_inter]
  intro A B
  unfold uncCost
  by_cases hA : ∃ e ∈ A, j ∈ uncCover e <;> by_cases hB : ∃ e ∈ B, j ∈ uncCover e
  · have hU : ∃ e ∈ A ∪ B, j ∈ uncCover e := by
      obtain ⟨e, he, hj⟩ := hA
      exact ⟨e, Finset.mem_union_left _ he, hj⟩
    simp only [hA, hB, hU, ↓reduceIte]
    split_ifs <;> norm_num
  · have hU : ∃ e ∈ A ∪ B, j ∈ uncCover e := by
      obtain ⟨e, he, hj⟩ := hA
      exact ⟨e, Finset.mem_union_left _ he, hj⟩
    have hI : ¬ ∃ e ∈ A ∩ B, j ∈ uncCover e := by
      rintro ⟨e, he, hj⟩
      exact hB ⟨e, (Finset.mem_inter.mp he).2, hj⟩
    simp only [hA, hB, hU, hI, ↓reduceIte]
    norm_num
  · have hU : ∃ e ∈ A ∪ B, j ∈ uncCover e := by
      obtain ⟨e, he, hj⟩ := hB
      exact ⟨e, Finset.mem_union_right _ he, hj⟩
    have hI : ¬ ∃ e ∈ A ∩ B, j ∈ uncCover e := by
      rintro ⟨e, he, hj⟩
      exact hA ⟨e, (Finset.mem_inter.mp he).1, hj⟩
    simp only [hA, hB, hU, hI, ↓reduceIte]
    norm_num
  · have hU : ¬ ∃ e ∈ A ∪ B, j ∈ uncCover e := by
      rintro ⟨e, he, hj⟩
      rcases Finset.mem_union.mp he with heA | heB
      · exact hA ⟨e, heA, hj⟩
      · exact hB ⟨e, heB, hj⟩
    have hI : ¬ ∃ e ∈ A ∩ B, j ∈ uncCover e := by
      rintro ⟨e, he, hj⟩
      exact hA ⟨e, (Finset.mem_inter.mp he).1, hj⟩
    simp only [hA, hB, hU, hI, ↓reduceIte]
    norm_num

/-- Each `uncCost j A` is a positive integer in `{1, 2}`. -/
theorem uncCost_pos_int (j : Fin 6) (A : Finset (Fin 3)) :
    ∃ n : ℕ, 1 ≤ n ∧ uncCost j A = n := by
  unfold uncCost
  split_ifs
  · exact ⟨1, le_rfl, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩

/-- For `uncCost`, `max_j J_j(∅) = 2` and therefore `paperAlpha uncCost = 1 + log(2 - 1) = 1`. -/
theorem paperAlpha_uncCost_eq_one :
    maxCost uncCost ∅ = 2 ∧ paperAlpha uncCost = 1 := by
  have hmax : maxCost uncCost ∅ = 2 := by
    refine le_antisymm ?_ ?_
    · rw [maxCost_le_iff]
      intro j
      simp [uncCost]
    · exact (le_maxCost uncCost ∅ 0).trans_eq' (by simp [uncCost])
  refine ⟨hmax, ?_⟩
  rw [paperAlpha_eq, hmax]
  norm_num

/-- Optimal unconstrained cover `{1, 2}` has size `2` and achieves maximum cost `1`. -/
theorem uncOpt_cost_eq_one :
    (({1, 2} : Finset (Fin 3)).card = 2) ∧ maxCost uncCost ({1, 2} : Finset (Fin 3)) = 1 := by
  refine ⟨by decide, le_antisymm ?_ ?_⟩
  · rw [maxCost_le_iff]
    intro j
    unfold uncCost
    have hex : ∃ e ∈ ({1, 2} : Finset (Fin 3)), j ∈ uncCover e := by
      fin_cases j
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
    simp only [hex, ↓reduceIte, le_rfl]
  · have h0 : (1 : ℝ) ≤ uncCost 0 ({1, 2} : Finset (Fin 3)) := by
      unfold uncCost
      split_ifs <;> norm_num
    exact h0.trans (le_maxCost uncCost _ 0)

/-- **Refutation of Eq. (`\label{alpha}`, `main.tex:291-295`) even in the unconstrained setting**:
for `M = 6` tasks with positive-integer antitone supermodular costs `uncCost j ∈ {1, 2}`,
`paperAlpha uncCost = 1`, yet every unconstrained greedy run covering `ξ < 2` selects element `0`
first and requires all `3 > 2 = paperAlpha * |OPT|` elements. Consequently, unconstrained
Algorithm 1 with `N_d = 8` (`N_d - M = 2`) and `paperAlpha uncCost = 1` fails to achieve the
optimal cost `1`. -/
theorem eq_alpha_refuted_unconstrained
    (sub : ℝ → Finset (Fin 3))
    (hsub : ∀ ξ : ℝ, ∃ (S : ℕ → Finset (Fin 3)) (k : ℕ),
      sub ξ = S k ∧
      IsGreedyCoverRun Finset.univ (fun _ ↦ True) (avgTruncatedCost uncCost ξ) ξ S k) :
    ¬ (∀ A_opt : Finset (Fin 3), A_opt.card ≤ 8 - Fintype.card (Fin 6) →
        maxCost uncCost (fsraAlgorithm uncCost sub 8 (paperAlpha uncCost)) ≤
          maxCost uncCost A_opt) := by
  intro hall
  have hge2 : 2 ≤ maxCost uncCost (fsraAlgorithm uncCost sub 8 (paperAlpha uncCost)) := by
    refine fsraAlgorithm_prop_of_accepted uncCost sub 8 (paperAlpha uncCost)
      (fun A ↦ 2 ≤ maxCost uncCost A) paperAlpha_uncCost_eq_one.1.ge ?_
    intro ξ hacc hcard
    rw [paperAlpha_uncCost_eq_one.2, Fintype.card_fin] at hcard
    have hcard_le2 : (sub ξ).card ≤ 2 := by
      have h' : ((sub ξ).card : ℝ) ≤ (2 : ℕ) := by norm_num at hcard ⊢; linarith
      exact_mod_cast h'
    obtain ⟨S, k, hsub_eq, hrun⟩ := hsub ξ
    rw [hsub_eq] at hacc hcard_le2 ⊢
    by_cases hξ2 : 2 ≤ ξ
    · have hk0 : k = 0 := by
        by_contra hkpos
        have hgt := (hrun.step 0 (Nat.pos_of_ne_zero hkpos)).1
        have hle0 : avgTruncatedCost uncCost ξ (S 0) ≤ ξ := by
          rw [hrun.init, avgTruncatedCost_le_iff_maxCost_le, paperAlpha_uncCost_eq_one.1]
          exact hξ2
        linarith
      rw [hk0, hrun.init, paperAlpha_uncCost_eq_one.1]
    · push Not at hξ2
      have hgt0 : ξ < avgTruncatedCost uncCost ξ ∅ := by
        by_contra hle0
        push Not at hle0
        have hmax := (avgTruncatedCost_le_iff_maxCost_le uncCost ξ ∅).mp hle0
        linarith [paperAlpha_uncCost_eq_one.1]
      have hkpos : 1 ≤ k := by
        by_contra hk0
        have hk : k = 0 := by omega
        rw [hk, hrun.init] at hacc
        linarith
      obtain ⟨-, e, -, -, -, hS1, hmin⟩ := hrun.step 0 (by omega)
      rw [hrun.init] at hS1 hmin
      have hle0 := hmin 0 (Finset.mem_univ 0) (Finset.notMem_empty _) trivial
      have hsum_single : ∀ c : Fin 3,
          avgTruncatedCost uncCost ξ (insert c ∅) =
            ((uncCover c).card * max 1 ξ + (6 - (uncCover c).card) * max 2 ξ) / 6 := by
        intro c
        rw [avgTruncatedCost_eq, Fintype.card_fin]
        have hval : ∀ j : Fin 6, uncCost j (insert c ∅) = if j ∈ uncCover c then 1 else 2 := by
          intro j
          simp [uncCost]
        simp_rw [hval]
        fin_cases c <;>
          (rw [Fin.sum_univ_six]; simp [uncCover]; ring)
      have he0 : e = 0 := by
        rw [hsum_single e, hsum_single 0] at hle0
        fin_cases e
        · rfl
        · have hc0 : (uncCover 0).card = 4 := by decide
          have hc1 : (uncCover 1).card = 3 := by decide
          change ((uncCover 1).card * max 1 ξ + (6 - (uncCover 1).card) * max 2 ξ) / 6 ≤
            ((uncCover 0).card * max 1 ξ + (6 - (uncCover 0).card) * max 2 ξ) / 6 at hle0
          rw [hc0, hc1] at hle0
          have hlt_max : max (1 : ℝ) ξ < max 2 ξ :=
            max_lt (by norm_num) (lt_of_lt_of_le hξ2 (le_max_left 2 ξ))
          linarith
        · have hc0 : (uncCover 0).card = 4 := by decide
          have hc2 : (uncCover 2).card = 3 := by decide
          change ((uncCover 2).card * max 1 ξ + (6 - (uncCover 2).card) * max 2 ξ) / 6 ≤
            ((uncCover 0).card * max 1 ξ + (6 - (uncCover 0).card) * max 2 ξ) / 6 at hle0
          rw [hc0, hc2] at hle0
          have hlt_max : max (1 : ℝ) ξ < max 2 ξ :=
            max_lt (by norm_num) (lt_of_lt_of_le hξ2 (le_max_left 2 ξ))
          linarith
      have h0_in : (0 : Fin 3) ∈ S k :=
        hrun.mono hkpos le_rfl (hS1 ▸ he0 ▸ Finset.mem_insert_self _ _)
      have h1_in : (1 : Fin 3) ∈ S k := by
        have hJ2 := (avgTruncatedCost_le_iff uncCost ξ (S k)).mp hacc 2
        by_contra h1not
        have hcov2 : ¬ ∃ a ∈ S k, (2 : Fin 6) ∈ uncCover a := by
          rintro ⟨a, ha, h2a⟩
          fin_cases a
          · exact absurd h2a (by decide)
          · exact h1not ha
          · exact absurd h2a (by decide)
        rw [uncCost] at hJ2
        simp only [hcov2, ↓reduceIte] at hJ2
        linarith
      have h2_in : (2 : Fin 3) ∈ S k := by
        have hJ5 := (avgTruncatedCost_le_iff uncCost ξ (S k)).mp hacc 5
        by_contra h2not
        have hcov5 : ¬ ∃ a ∈ S k, (5 : Fin 6) ∈ uncCover a := by
          rintro ⟨a, ha, h5a⟩
          fin_cases a
          · exact absurd h5a (by decide)
          · exact absurd h5a (by decide)
          · exact h2not ha
        rw [uncCost] at hJ5
        simp only [hcov5, ↓reduceIte] at hJ5
        linarith
      have hall : ({0, 1, 2} : Finset (Fin 3)) ⊆ S k := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
      have h3le : 3 ≤ (S k).card := by
        have h := Finset.card_le_card hall
        have h3 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
        omega
      omega
  have hopt := hall {1, 2} (by decide)
  linarith [uncOpt_cost_eq_one.2]

end UnconstrainedAlphaRefutation

/-! ## Part 3: Sharp Repair #1 — Unconstrained SATURATE with Floored Threshold and `M` Factor -/

section UnconstrainedSharpRepair

variable {E τ : Type*} [DecidableEq E] [Fintype τ] [Nonempty τ]

/-- Floored unconstrained greedy sub-problem solver: for `ξ < 1` returns `∅` (infeasible for
positive-integer costs), and for `1 ≤ ξ` runs unconstrained greedy on
`avgTruncatedCost J ⌊ξ⌋₊`. -/
noncomputable def flooredUnconstrainedGreedy (J : τ → Finset E → ℝ) (u : List E) (ξ : ℝ) :
    Finset E :=
  if ξ < 1 then ∅ else unconstrainedGreedy J u (Nat.floor ξ : ℝ)

/-- **Sharp Repair #1 (Wolsey–Krause Unconstrained SATURATE)**: dropping the partition-matroid
agent-exclusivity constraint, flooring `ξ` to `⌊ξ⌋₊` in `avgTruncatedCost`, and replacing
`paperAlpha J` with `sharpUnconstrainedAlpha J = 1 + log(M * (max_j J_j(∅) - 1))` restores
full bicriteria optimality for positive integer-valued antitone supermodular cost functions
with `2 ≤ max_j J_j(∅)`. -/
theorem fsra_unconstrained_sharp_repair
    (J : τ → Finset E → ℝ) (u : List E) (N_d : ℕ)
    (hsup : ∀ j, IsSupermodular (J j))
    (hanti : ∀ j, Antitone (J j))
    (hJint : ∀ j A, ∃ n : ℕ, 1 ≤ n ∧ J j A = n)
    (hV2 : 2 ≤ maxCost J ∅) :
    let A_f := fsraAlgorithm J (flooredUnconstrainedGreedy J u) N_d (sharpUnconstrainedAlpha J)
    (∀ A_opt, A_opt ⊆ u.toFinset → A_opt.card ≤ N_d - Fintype.card τ →
        maxCost J A_f ≤ maxCost J A_opt) ∧
      (A_f.card : ℝ) ≤ sharpUnconstrainedAlpha J * ((N_d - Fintype.card τ : ℕ) : ℝ) := by
  have hMpos : 0 < Fintype.card τ := Fintype.card_pos
  have hB1 : (1 : ℝ) ≤ Fintype.card τ * (maxCost J ∅ - 1) := by
    have hM1 : (1 : ℝ) ≤ Fintype.card τ := by exact_mod_cast hMpos
    nlinarith
  have halpha_nonneg : 0 ≤ sharpUnconstrainedAlpha J := by
    rw [sharpUnconstrainedAlpha_eq]
    linarith [Real.log_nonneg hB1]
  refine fsraAlgorithm_sound_of_oracle J hJint (fun A ↦ A ⊆ u.toFinset)
    (flooredUnconstrainedGreedy J u) N_d halpha_nonneg ?_
  intro ξ A_opt hAsub hAcard hAξ
  by_cases hξ1 : ξ < 1
  · exfalso
    obtain ⟨j₀⟩ := ‹Nonempty τ›
    obtain ⟨n, hn1, hn⟩ := hJint j₀ A_opt
    have hle := hAξ j₀
    rw [hn] at hle
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  · push Not at hξ1
    set m : ℕ := Nat.floor ξ
    have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hξ1)
    have hm_le_ξ : (m : ℝ) ≤ ξ := Nat.floor_le (by linarith)
    have hA_le_m : ∀ j, J j A_opt ≤ (m : ℝ) := fun j ↦ by
      obtain ⟨n, _, hn⟩ := hJint j A_opt
      have hle := hAξ j
      rw [hn] at hle ⊢
      exact_mod_cast Nat.le_floor hle
    have hsub_eq : flooredUnconstrainedGreedy J u ξ = unconstrainedGreedy J u (m : ℝ) := by
      simp only [flooredUnconstrainedGreedy, not_lt.mpr hξ1, ↓reduceIte, m]
    rw [hsub_eq]
    obtain ⟨S, k, -, hgreed_eq, hrun⟩ := unconstrainedGreedy_isGreedyCoverRun J u (m : ℝ)
    rw [hgreed_eq]
    have hOopt : avgTruncatedCost J (m : ℝ) A_opt ≤ (m : ℝ) :=
      (avgTruncatedCost_le_iff J (m : ℝ) A_opt).mpr hA_le_m
    have hach : avgTruncatedCost J (m : ℝ) (S k) ≤ (m : ℝ) :=
      wolsey_greedyCoverRun_achieves (antitone_avgTruncatedCost hanti (m : ℝ)) hAsub hOopt hrun
    have hJ_le_ξ : ∀ j, J j (S k) ≤ ξ := fun j ↦
      ((avgTruncatedCost_le_iff J (m : ℝ) (S k)).mp hach j).trans hm_le_ξ
    have hint : ∀ A ⊆ u.toFinset, ∃ n : ℕ,
        (Fintype.card τ : ℝ) * (avgTruncatedCost J (m : ℝ) A - (m : ℝ)) = n := by
      intro A _
      have hper : ∀ j : τ, ∃ d : ℕ, max (J j A) (m : ℝ) - (m : ℝ) = d := fun j ↦ by
        obtain ⟨nj, _, hnj⟩ := hJint j A
        rw [hnj]
        by_cases hcmp : nj ≤ m
        · refine ⟨0, ?_⟩
          rw [max_eq_right (by exact_mod_cast hcmp), sub_self, Nat.cast_zero]
        · push Not at hcmp
          refine ⟨nj - m, ?_⟩
          rw [max_eq_left (by exact_mod_cast hcmp.le), Nat.cast_sub hcmp.le]
      choose d hd using hper
      refine ⟨∑ j : τ, d j, ?_⟩
      rw [avgTruncatedCost_eq]
      have hMne : (Fintype.card τ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hMpos).ne'
      rw [mul_sub, mul_div_cancel₀ _ hMne]
      calc (∑ j : τ, max (J j A) (m : ℝ)) - (Fintype.card τ : ℝ) * (m : ℝ)
          = (∑ j : τ, max (J j A) (m : ℝ)) - ∑ _j : τ, (m : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ j : τ, (max (J j A) (m : ℝ) - (m : ℝ)) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ j : τ, (d j : ℝ) := Finset.sum_congr rfl fun j _ ↦ hd j
        _ = ((∑ j : τ, d j : ℕ) : ℝ) := by push_cast; rfl
    have hgap_le : (Fintype.card τ : ℝ) * (avgTruncatedCost J (m : ℝ) ∅ - (m : ℝ)) ≤
        Fintype.card τ * (maxCost J ∅ - 1) := by
      have havg_le : avgTruncatedCost J (m : ℝ) ∅ ≤ max (maxCost J ∅) (m : ℝ) :=
        avgTruncatedCost_le_max_maxCost J (m : ℝ) ∅
      have h1_le_m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hsub_le : avgTruncatedCost J (m : ℝ) ∅ - (m : ℝ) ≤ maxCost J ∅ - 1 := by
        rcases le_total (maxCost J ∅) (m : ℝ) with hle | hge
        · rw [max_eq_right hle] at havg_le
          linarith
        · rw [max_eq_left hge] at havg_le
          linarith
      exact mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg _)
    have hwolsey := wolsey_greedyCoverRun_int hMpos
      (isSupermodular_avgTruncatedCost hsup hanti (m : ℝ))
      (antitone_avgTruncatedCost hanti (m : ℝ)) hint hAsub hOopt hrun hB1 hgap_le
    refine ⟨hJ_le_ξ, ?_⟩
    rw [hrun.card_eq k le_rfl]
    rw [← sharpUnconstrainedAlpha_eq] at hwolsey
    calc (k : ℝ) ≤ (A_opt.card : ℝ) * sharpUnconstrainedAlpha J := hwolsey
      _ ≤ ((N_d - Fintype.card τ : ℕ) : ℝ) * sharpUnconstrainedAlpha J :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hAcard) halpha_nonneg
      _ = sharpUnconstrainedAlpha J * ((N_d - Fintype.card τ : ℕ) : ℝ) := mul_comm _ _

end UnconstrainedSharpRepair

/-! ## Part 4: Sharp Repair #2 — Homogeneous Task-Local Exactness under Partition Matroid -/

section HomogeneousRepair

variable {α τ : Type*} [DecidableEq α] [DecidableEq τ] [Fintype α] [Fintype τ] [Nonempty τ]

/-- Discrete convexity of a 1D cost curve `f : ℕ → ℝ` (diminishing marginal decreases in the
number of redundant agents assigned to a task). -/
def IsDiscreteConvex (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, f (n + 1) - f (n + 2) ≤ f n - f (n + 1)

/-- Concrete piecewise-linear discrete-convex cost curve `n ↦ if n = 0 then 5 else if n = 1 then 2
else 1`, serving as a canonical producer of `IsDiscreteConvex`. -/
theorem isDiscreteConvex_piecewise_example :
    IsDiscreteConvex (fun n ↦ if n = 0 then 5 else if n = 1 then 2 else 1) := by
  intro n
  cases n with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num
    | succ n => norm_num

omit [Fintype α] [Fintype τ] [Nonempty τ] in
/-- A homogeneous task-local cost function `A ↦ f (assignedAgents A j).card` induced by a
discrete-convex curve `f` is supermodular. -/
theorem isSupermodular_of_isDiscreteConvex {f : ℕ → ℝ} (hconv : IsDiscreteConvex f) (j : τ) :
    IsSupermodular (fun A : Finset (α × τ) ↦ f (assignedAgents A j).card) := by
  have hstep : ∀ a b : ℕ, a ≤ b → f b - f (b + 1) ≤ f a - f (a + 1) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact (hconv b).trans ih
  rw [isSupermodular_iff_neg_isSubmodular,
    Cslib.Algorithms.Lean.Submodular.isSubmodular_iff_marginalGain_le]
  intro A B e hAB heB
  rcases e with ⟨i, k⟩
  have heA : (i, k) ∉ A := fun h ↦ heB (hAB h)
  simp only [Cslib.Algorithms.Lean.Submodular.marginalGain, assignedAgents_insert]
  split_ifs with hkj
  · subst hkj
    have hiA : i ∉ assignedAgents A k := by rwa [mem_assignedAgents_iff]
    have hiB : i ∉ assignedAgents B k := by rwa [mem_assignedAgents_iff]
    rw [Finset.card_insert_of_notMem hiA, Finset.card_insert_of_notMem hiB]
    have hle := hstep (assignedAgents A k).card (assignedAgents B k).card
      (Finset.card_le_card (assignedAgents_mono hAB k))
    linarith
  · simp only [sub_self, le_rfl]

/-- For an antitone discrete-convex curve `f : ℕ → ℝ`, if `f b < f a` with `a ≤ b`, then the
very first step strictly decreases: `f (a + 1) < f a`. -/
private theorem strict_first_step_of_discreteConvex {f : ℕ → ℝ} (hanti : Antitone f)
    (hconv : IsDiscreteConvex f) {a b : ℕ} (hab : a ≤ b) (hlt : f b < f a) :
    f (a + 1) < f a := by
  by_contra hge
  have heq : f (a + 1) = f a := le_antisymm (hanti (Nat.le_succ a)) (not_lt.mp hge)
  have hzero : ∀ m : ℕ, f (a + m) = f a := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hstep : ∀ d : ℕ, f (a + d) - f (a + d + 1) ≤ f a - f (a + 1) := by
        intro d
        induction d with
        | zero => exact le_rfl
        | succ d ihd =>
          exact (hconv (a + d)).trans ihd
      have hle0 : f (a + m) - f (a + m + 1) ≤ 0 := by
        have h := hstep m
        rw [heq, sub_self] at h
        exact h
      have hge0 : 0 ≤ f (a + m) - f (a + m + 1) := sub_nonneg.mpr (hanti (Nat.le_succ _))
      have : f (a + m + 1) = f (a + m) := by linarith
      rw [← Nat.add_assoc, this, ih]
  have hb : f b = f a := by
    have := hzero (b - a)
    rwa [Nat.add_sub_of_le hab] at this
  linarith

omit [Fintype α] [Nonempty τ] in
/-- Total cardinality of an edge set equals the sum of per-task `assignedAgents` cardinalities. -/
private theorem card_eq_sum_card_assignedAgents (A : Finset (α × τ)) :
    A.card = ∑ j : τ, (assignedAgents A j).card := by
  have hpart : A.card = ∑ j : τ, (A.filter fun e ↦ e.2 = j).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
        exists_eq_right']
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · intro ⟨i, k⟩ hik
    obtain ⟨hmem, rfl⟩ := Finset.mem_filter.mp hik
    exact mem_assignedAgents_iff.mpr hmem
  · intro ⟨i₁, k₁⟩ h₁ ⟨i₂, k₂⟩ h₂ hfst
    have hk₁ := (Finset.mem_filter.mp h₁).2
    have hk₂ := (Finset.mem_filter.mp h₂).2
    exact Prod.ext hfst (hk₁.trans hk₂.symm)
  · intro i hi
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨mem_assignedAgents_iff.mp hi, rfl⟩, rfl⟩

omit [Fintype τ] [Nonempty τ] in
/-- When `(S ∪ O).card < Fintype.card α`, there exists an agent `i` unassigned in `S ∪ O`. -/
private theorem exists_unassigned_agent {O S : Finset (α × τ)}
    (hcard : (S ∪ O).card < Fintype.card α) :
    ∃ i : α, assignedTasks (S ∪ O) i = ∅ := by
  by_contra hall
  push Not at hall
  have hle : Fintype.card α ≤ (S ∪ O).card := by
    have hpart : (S ∪ O).card = ∑ i : α, ((S ∪ O).filter fun e ↦ e.1 = i).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨i, j⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
          exists_eq_right']
      · intro i₁ _ i₂ _ hne'
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        exact hne' ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
    rw [hpart]
    calc Fintype.card α = ∑ _i : α, 1 := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ ≤ ∑ i : α, ((S ∪ O).filter fun e ↦ e.1 = i).card := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          obtain ⟨j, hj⟩ := hall i
          exact Finset.card_pos.mpr ⟨(i, j),
            Finset.mem_filter.mpr ⟨mem_assignedTasks_iff.mp hj, rfl⟩⟩
  omega

/-- **Sharp Repair #2 (Homogeneous Task-Local Exactness under Partition Matroid)**: if redundant
agents are homogeneous and task-local (`J j A = f j (assignedAgents A j).card` with each `f j`
antitone, discrete-convex, and positive integer-valued), `O` is a valid initial assignment,
`N_d ≤ N`, and `u` enumerates `groundSet O`, then partition-constrained GRA is exact (`α = 1`)
and Algorithm 1 with `α = 1` achieves exact optimality on Problem 1 (`|A_f| ≤ N_d - M` and
`max_j J_j(A_f) ≤ min_{|A| ≤ N_d - M} max_j J_j(A)`). -/
theorem fsra_homogeneous_exact
    (O : Finset (α × τ)) (hO : IsInitialAssignment O)
    (f : τ → ℕ → ℝ) (J : τ → Finset (α × τ) → ℝ)
    (hJhom : ∀ j A, J j A = f j (assignedAgents A j).card)
    (hf_anti : ∀ j, Antitone (f j))
    (hf_conv : ∀ j, IsDiscreteConvex (f j))
    (hf_int : ∀ j n, ∃ m : ℕ, 1 ≤ m ∧ f j n = m)
    (u : List (α × τ)) (hu : u.toFinset = groundSet O)
    (N_d : ℕ) (hNd_le : N_d ≤ Fintype.card α) :
    let A_f := fsraAlgorithm J (gra J O u) N_d 1
    IsFSRAFeasible O N_d A_f ∧
      ∀ A_opt, IsFSRAFeasible O N_d A_opt → maxCost J A_f ≤ maxCost J A_opt := by
  have hJint : ∀ j A, ∃ m : ℕ, 1 ≤ m ∧ J j A = m := fun j A ↦ by
    rw [hJhom]
    exact hf_int j _
  have hsub_feas : ∀ ξ, gra J O u ξ ⊆ groundSet O ∧ RespectsAgentCap O (gra J O u ξ) := fun ξ ↦ by
    obtain ⟨S, k, -, heq, hrun⟩ := gra_isGreedyCoverRun J O u ξ
    rw [heq]
    exact ⟨hu ▸ hrun.subset_ground k le_rfl,
      hrun.feas (respectsAgentCap_empty hO.agent_cap) k le_rfl⟩
  have hmain := fsraAlgorithm_sound_of_oracle J hJint
    (fun A ↦ A ⊆ groundSet O ∧ RespectsAgentCap O A) (gra J O u) N_d (by norm_num : (0 : ℝ) ≤ 1)
    (by
      intro ξ A_opt _ hAcard hAξ
      obtain ⟨S, k, -, heq, hrun⟩ := gra_isGreedyCoverRun J O u ξ
      rw [heq]
      rw [hu] at hrun
      have hcount_le : ∀ t ≤ k, ∀ j : τ,
          (assignedAgents (S t) j).card ≤ (assignedAgents A_opt j).card := by
        intro t ht
        induction t with
        | zero =>
          intro j
          rw [hrun.init]
          have hempty : assignedAgents (∅ : Finset (α × τ)) j = ∅ := by
            ext i
            simp [mem_assignedAgents_iff]
          rw [hempty, Finset.card_empty]
          exact Nat.zero_le _
        | succ t ih =>
          have ih' := ih (Nat.le_of_succ_le ht)
          obtain ⟨hgt, e, heU, heS, hcap_e, hSt, hmin⟩ := hrun.step t (Nat.lt_of_succ_le ht)
          rcases e with ⟨i₀, j₀⟩
          intro j
          rw [hSt, assignedAgents_insert]
          split_ifs with hj
          · subst hj
            have hi₀_not : i₀ ∉ assignedAgents (S t) j₀ := by
              rwa [mem_assignedAgents_iff]
            rw [Finset.card_insert_of_notMem hi₀_not]
            by_contra hge
            have hge' : (assignedAgents A_opt j₀).card ≤ (assignedAgents (S t) j₀).card := by
              omega
            have hJ0_le : J j₀ (S t) ≤ ξ := by
              rw [hJhom]
              exact (hf_anti j₀ hge').trans (by rw [← hJhom]; exact hAξ j₀)
            have hJ0_ins_le : J j₀ (insert (i₀, j₀) (S t)) ≤ ξ := by
              rw [hJhom, assignedAgents_insert]
              simp only [↓reduceIte]
              exact (hf_anti j₀ (Finset.card_le_card (Finset.subset_insert _ _))).trans
                (by rw [← hJhom]; exact hJ0_le)
            have hzero_dec :
                avgTruncatedCost J ξ (insert (i₀, j₀) (S t)) = avgTruncatedCost J ξ (S t) := by
              rw [avgTruncatedCost_eq, avgTruncatedCost_eq]
              congr 1
              refine Finset.sum_congr rfl fun j' _ ↦ ?_
              by_cases hjj : j' = j₀
              · subst hjj
                rw [max_eq_right hJ0_ins_le, max_eq_right hJ0_le]
              · rw [hJhom, hJhom, assignedAgents_insert]
                simp only [Ne.symm hjj, ↓reduceIte]
            have hex_j1 : ∃ j₁ : τ, ξ < J j₁ (S t) := by
              by_contra hall
              push Not at hall
              exact absurd ((avgTruncatedCost_le_iff J ξ (S t)).mpr hall) (not_le.mpr hgt)
            obtain ⟨j₁, hj₁⟩ := hex_j1
            have hlt_c1 : (assignedAgents (S t) j₁).card < (assignedAgents A_opt j₁).card := by
              by_contra hge1
              push Not at hge1
              have hle1 : J j₁ (S t) ≤ ξ := by
                rw [hJhom]
                exact (hf_anti j₁ hge1).trans (by rw [← hJhom]; exact hAξ j₁)
              linarith
            have hi₀_unassigned : assignedTasks (S t ∪ O) i₀ = ∅ := by
              have hins := (respectsAgentCap_insert_iff.mp hcap_e).2
              refine hins.resolve_left ?_
              intro hmem
              rcases Finset.mem_union.mp hmem with hS | hO'
              · exact heS hS
              · exact mem_groundSet_iff.mp heU hO'
            have hi₀j₁_ground : (i₀, j₁) ∈ groundSet O := by
              rw [mem_groundSet_iff]
              intro hO'
              have : j₁ ∈ assignedTasks (S t ∪ O) i₀ :=
                mem_assignedTasks_iff.mpr (Finset.mem_union_right _ hO')
              rw [hi₀_unassigned] at this
              exact Finset.notMem_empty _ this
            have hi₀j₁_notS : (i₀, j₁) ∉ S t := by
              intro hS
              have : j₁ ∈ assignedTasks (S t ∪ O) i₀ :=
                mem_assignedTasks_iff.mpr (Finset.mem_union_left _ hS)
              rw [hi₀_unassigned] at this
              exact Finset.notMem_empty _ this
            have hi₀j₁_cap : RespectsAgentCap O (insert (i₀, j₁) (S t)) :=
              respectsAgentCap_insert_iff.mpr
                ⟨hrun.feas (respectsAgentCap_empty hO.agent_cap) t
                  (Nat.le_of_lt (Nat.lt_of_succ_le ht)), Or.inr hi₀_unassigned⟩
            have hstrict1 : f j₁ ((assignedAgents (S t) j₁).card + 1) <
                f j₁ (assignedAgents (S t) j₁).card := by
              refine strict_first_step_of_discreteConvex (hf_anti j₁) (hf_conv j₁) hlt_c1.le ?_
              have h1 := hAξ j₁
              rw [hJhom] at h1 hj₁
              linarith
            have hstrict_trunc :
                max (J j₁ (insert (i₀, j₁) (S t))) ξ < max (J j₁ (S t)) ξ := by
              rw [hJhom, hJhom, assignedAgents_insert]
              simp only [↓reduceIte]
              have hi₀_not1 : i₀ ∉ assignedAgents (S t) j₁ := by
                rwa [mem_assignedAgents_iff]
              rw [Finset.card_insert_of_notMem hi₀_not1]
              rw [hJhom] at hj₁
              exact max_lt (lt_of_lt_of_le hstrict1 (le_max_left _ _))
                (lt_of_lt_of_le hj₁ (le_max_left _ _))
            have hstrict_avg :
                avgTruncatedCost J ξ (insert (i₀, j₁) (S t)) < avgTruncatedCost J ξ (S t) := by
              rw [avgTruncatedCost_eq, avgTruncatedCost_eq]
              refine div_lt_div_of_pos_right ?_ (Nat.cast_pos.mpr Fintype.card_pos)
              refine Finset.sum_lt_sum (fun j' _ ↦ ?_) ⟨j₁, Finset.mem_univ j₁, hstrict_trunc⟩
              by_cases hjj : j' = j₁
              · subst hjj
                exact hstrict_trunc.le
              · rw [hJhom, hJhom, assignedAgents_insert]
                simp only [Ne.symm hjj, ↓reduceIte, le_rfl]
            have hle_min := hmin (i₀, j₁) hi₀j₁_ground hi₀j₁_notS hi₀j₁_cap
            linarith
          · exact ih' j
      have hSk_card_le : (S k).card ≤ A_opt.card := by
        rw [card_eq_sum_card_assignedAgents (S k), card_eq_sum_card_assignedAgents A_opt]
        exact Finset.sum_le_sum fun j _ ↦ hcount_le k le_rfl j
      have hach : avgTruncatedCost J ξ (S k) ≤ ξ := by
        rcases hrun.stop with hle | hnone
        · exact hle
        · by_contra hnotle
          push Not at hnotle
          have hex_j1 : ∃ j₁ : τ, ξ < J j₁ (S k) := by
            by_contra hall
            push Not at hall
            exact absurd ((avgTruncatedCost_le_iff J ξ (S k)).mpr hall) (not_le.mpr hnotle)
          obtain ⟨j₁, hj₁⟩ := hex_j1
          have hlt_c1 : (assignedAgents (S k) j₁).card < (assignedAgents A_opt j₁).card := by
            by_contra hge1
            push Not at hge1
            have hle1 : J j₁ (S k) ≤ ξ := by
              rw [hJhom]
              exact (hf_anti j₁ hge1).trans (by rw [← hJhom]; exact hAξ j₁)
            linarith
          have hSk_strict : (S k).card < A_opt.card := by
            rw [card_eq_sum_card_assignedAgents (S k), card_eq_sum_card_assignedAgents A_opt]
            exact Finset.sum_lt_sum (fun j _ ↦ hcount_le k le_rfl j)
              ⟨j₁, Finset.mem_univ j₁, hlt_c1⟩
          have hunion_lt : (S k ∪ O).card < Fintype.card α := by
            have hdisj : Disjoint (S k) O := by
              rw [Finset.disjoint_left]
              intro e he
              exact mem_groundSet_iff.mp (hrun.subset_ground k le_rfl he)
            rw [Finset.card_union_of_disjoint hdisj, hO.card_eq]
            have hMleN := hO.card_tasks_le_agents
            omega
          obtain ⟨i₀, hi₀⟩ := exists_unassigned_agent hunion_lt
          have hi₀j₁_ground : (i₀, j₁) ∈ groundSet O := by
            rw [mem_groundSet_iff]
            intro hO'
            have : j₁ ∈ assignedTasks (S k ∪ O) i₀ :=
              mem_assignedTasks_iff.mpr (Finset.mem_union_right _ hO')
            rw [hi₀] at this
            exact Finset.notMem_empty _ this
          have hi₀j₁_notS : (i₀, j₁) ∉ S k := by
            intro hS
            have : j₁ ∈ assignedTasks (S k ∪ O) i₀ :=
              mem_assignedTasks_iff.mpr (Finset.mem_union_left _ hS)
            rw [hi₀] at this
            exact Finset.notMem_empty _ this
          have hi₀j₁_cap : RespectsAgentCap O (insert (i₀, j₁) (S k)) :=
            respectsAgentCap_insert_iff.mpr
              ⟨hrun.feas (respectsAgentCap_empty hO.agent_cap) k le_rfl, Or.inr hi₀⟩
          exact hnone (i₀, j₁) hi₀j₁_ground hi₀j₁_notS hi₀j₁_cap
      refine ⟨(avgTruncatedCost_le_iff J ξ (S k)).mp hach, ?_⟩
      rw [one_mul]
      exact_mod_cast hSk_card_le.trans hAcard)
  have hfeas := fsraAlgorithm_feasible J O hO.agent_cap (gra J O u)
    (fun ξ ↦ (hsub_feas ξ).1) (fun ξ ↦ (hsub_feas ξ).2) N_d (by norm_num : (0 : ℝ) ≤ 1)
  have hcard_nat : (fsraAlgorithm J (gra J O u) N_d 1).card ≤ N_d - Fintype.card τ := by
    have h := hmain.2
    rw [one_mul] at h
    exact_mod_cast h
  exact ⟨⟨hfeas.1, hcard_nat, hfeas.2⟩,
    fun A_opt hA ↦ hmain.1 A_opt ⟨hA.subset_ground, hA.respects_cap⟩ hA.card_le⟩

/-- Joint non-vacuity witness for `fsra_unconstrained_sharp_repair` on the non-degenerate 6-task
set-cover instance `uncCost`. -/
theorem fsra_unconstrained_sharp_repair_nonvacuous :
    (∀ j, IsSupermodular (uncCost j)) ∧
    (∀ j, Antitone (uncCost j)) ∧
    (∀ j A, ∃ n : ℕ, 1 ≤ n ∧ uncCost j A = n) ∧
    (2 ≤ maxCost uncCost ∅) :=
  ⟨isSupermodular_uncCost, antitone_uncCost, uncCost_pos_int, paperAlpha_uncCost_eq_one.1.ge⟩

/-- Joint non-vacuity witness for `fsra_homogeneous_exact` on a non-degenerate instance with
`N = 4` agents, `M = 2` tasks, `N_d = 4`, and strictly decreasing discrete-convex cost curve
`n ↦ if n = 0 then 5 else if n = 1 then 2 else 1`. -/
theorem fsra_homogeneous_exact_nonvacuous :
    ∃ (O : Finset (Fin 4 × Fin 2)) (f : Fin 2 → ℕ → ℝ) (J : Fin 2 → Finset (Fin 4 × Fin 2) → ℝ),
      IsInitialAssignment O ∧
      (∀ j A, J j A = f j (assignedAgents A j).card) ∧
      (∀ j, Antitone (f j)) ∧
      (∀ j, IsDiscreteConvex (f j)) ∧
      (∀ j n, ∃ m : ℕ, 1 ≤ m ∧ f j n = m) ∧
      (4 ≤ Fintype.card (Fin 4)) := by
  let O : Finset (Fin 4 × Fin 2) := {(0, 0), (1, 1)}
  let f : Fin 2 → ℕ → ℝ := fun _ n ↦ if n = 0 then 5 else if n = 1 then 2 else 1
  refine ⟨O, f, fun j A ↦ f j (assignedAgents A j).card, ?_, fun _ _ ↦ rfl, ?_, ?_, ?_,
    by decide⟩
  · refine ⟨?_, ?_⟩
    · intro i
      rw [card_assignedTasks_le_one_iff]
      intro j₁ j₂ h₁ h₂
      simp only [O, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
        first | rfl | exact absurd h (by decide)
    · intro j
      fin_cases j
      · change (assignedAgents O 0).card = 1
        have h : assignedAgents O 0 = {0} := by
          ext i
          simp only [mem_assignedAgents_iff, O, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, Fin.isValue, and_true, Fin.reduceEq, and_false, or_false]
        rw [h, Finset.card_singleton]
      · change (assignedAgents O 1).card = 1
        have h : assignedAgents O 1 = {1} := by
          ext i
          simp only [mem_assignedAgents_iff, O, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_false, and_true, false_or]
        rw [h, Finset.card_singleton]
  · intro _ a b hab
    dsimp only [f]
    split_ifs <;> first | omega | norm_num
  · intro _ n
    dsimp only [IsDiscreteConvex, f]
    cases n with
    | zero => norm_num
    | succ n =>
      cases n with
      | zero => norm_num
      | succ n => norm_num
  · intro _ n
    dsimp only [f]
    split_ifs
    · exact ⟨5, by omega, by norm_num⟩
    · exact ⟨2, by omega, by norm_num⟩
    · exact ⟨1, le_rfl, by norm_num⟩

end HomogeneousRepair

end Papers.arxiv_2102_06265

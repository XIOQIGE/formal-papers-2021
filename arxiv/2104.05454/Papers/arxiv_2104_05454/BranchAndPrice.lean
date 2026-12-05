module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Benati, Diego Ponce, Justo Puerto,
   Antonio M. Rodríguez-Chía, "A Branch-and-price procedure for clustering data that are graph
   connected", arXiv:2104.05454 (v1), https://arxiv.org/abs/2104.05454. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2104_05454.MasterProblem

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ryan–Foster Branching, Farkas Pricing Analysis, and Branch-and-Price Soundness

This module formalizes the Ryan–Foster branching rule, node-level restricted master and pricing
problems, column-generation progress and optimality certification, branch-and-bound pruning
soundness, and the Farkas pricing feasibility analysis (including a counterexample on `Fin 3` and
two sharp repairs) under standard Lean axioms inside `namespace Papers.arxiv_2104_05454`.

## Main declarations

- `pairWeight`, `ryan_foster_integral_iff`, `exists_fractional_pairWeight_iff`,
  `exists_mostFractional_pair`: pairwise co-cluster weights, the Ryan–Foster integrality theorem,
  and existence of a most-fractional branching pair.
- `RFNode`, `RespectsRFCluster`, `RespectsRFNode`, `pairWeight_eq_zero_iff`,
  `pairWeight_eq_one_iff`, `leftBranch_indicator_iff`, `rightBranch_indicator_iff`,
  `respectsRFCluster_indicator_iff`, `respectsRFNode_leftBranch_iff`,
  `respectsRFNode_rightBranch_iff`: branching tree nodes, pricing/master constraint equivalence,
  and partition branching exhaustiveness and mutual exclusivity.
- `nodeClusters`, `IsNodePricingOptimal`, `isRelaxedMPOptimal_nodeClusters_of_nonneg_reducedCost`,
  `nodeCG_lowerBound_gccpCost`, `exists_connectedPartition_of_integral_nodeMP`,
  `nodeCG_step_progress`, `branchAndPrice_global_optimality`: node column generation, integral
  incumbent extraction, finite pool progress, and global branch-and-price optimality soundness.
- `sameRel`, `IsRFCompatible`, `eqvClassPartition`, `isRFCompatible_iff_eqvGen`,
  `farkas_singleton_pairs_fin3_counterexample`,
  `singletonPairs_feasible_iff_eqvClass_card_le_two`, `eqvClassPool_feasible_of_compatible`,
  `penalizedGCCPCost`, `penalizedGCCPCost_gt_zero_of_not_connected`: compatibility via
  equivalence classes, `Fin 3` disproof of singleton-and-pair sufficiency, and sharp repairs.

## Source correspondence

- `main.tex` (`arXiv:2104.05454v1`):
  - Section 2.2, Algorithm 1 (``, lines 258–297): branch-and-price main loop,
    node column generation, integral incumbent update, lower-bound fathoming, and branching.
  - Section 5.2 (`Ryan-and-Foster branching`, lines 704–730): left/right branching constraints in
    master and pricing problems, fractional pair selection, and most-fractional criterion.
  - Section 5.3 (`Farkas pricing`, lines 731–754): compatibility vs. pool insufficiency,
    fictitious columns with big-`M` penalty, and Farkas pricing Proposition.
  - Section 5.4 (`Convergence of column generation`, lines 764–770): heuristic
    negative-reduced-cost column addition during early iterations and exact pricing at
    termination.

## Formalization Notes

In `arXiv:2104.05454v1` Section 5.3 (lines 742–751), the Proposition states that initializing
the column pool with all singletons `y_{i}` and all pairs `y_{i, j}` (using fictitious `+M`
edges when `{i, j} ∉ E`) ensures feasibility at every compatible Ryan–Foster node. When
compatible same-cluster constraints transitively merge three or more vertices — for example
`samePairs = {(0, 1), (1, 2)}` and `diffPairs = ∅` on `G = ⊤` over `Fin 3`, where all singletons
and pairs are already connected without fictitious edges — every compatible partition must place
`{0, 1, 2}` in a single cluster of cardinality `3`, so no singleton or pair column respects the
node constraints (`farkas_singleton_pairs_fin3_counterexample`). We prove both the exact
characterization of when singletons and pairs suffice
(`singletonPairs_feasible_iff_eqvClass_card_le_two`: iff the node is compatible and every
`sameRel` equivalence class has cardinality at most `2`) and the repair adding equivalence-class
columns together with big-`M` penalty suboptimality of disconnected partitions
(`eqvClassPool_feasible_of_compatible`, `penalizedGCCPCost_gt_zero_of_not_connected`).
-/

public section

namespace Papers.arxiv_2104_05454

open Matrix SimpleGraph

private lemma relaxedMPObj_eq_sum {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (c : V → V → ℝ) (Sset : Finset (connectedClusters G)) (y : Sset → ℝ) :
    relaxedMPObj c Sset y = ∑ S : Sset, clusterCost c S.1.1 * y S := by
  rw [relaxedMPObj_eq_dotProduct]; simp [dotProduct]

private lemma partition_pool_isRelaxedMPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Sset : Finset (connectedClusters G)}
    {P : Finpartition (Finset.univ : Finset V)} (hconn : IsConnectedPartition G P)
    (hmem : ∀ T (hT : T ∈ P.parts), ⟨T, hconn.mem_connectedClusters hT⟩ ∈ Sset) :
    IsRelaxedMPFeasible G Sset (fun S ↦ if S.1.1 ∈ P.parts then 1 else 0) := by
  rw [isRelaxedMPFeasible_iff]
  refine ⟨fun i ↦ ?_, fun _ ↦ by split_ifs <;> norm_num⟩
  obtain ⟨T, hT, hiT⟩ := P.exists_mem (Finset.mem_univ i)
  let T' : Sset := ⟨⟨T, hconn.mem_connectedClusters hT⟩, hmem T hT⟩
  have hT' : T' ∈ Finset.univ.filter (fun S : Sset ↦ i ∈ S.1.1) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hiT⟩
  rw [Finset.sum_eq_single T']
  · simp [T', hT]
  · intro S hS hne
    have hiS : i ∈ S.1.1 := (Finset.mem_filter.1 hS).2
    have hnot : S.1.1 ∉ P.parts := fun hSp ↦
      hne (Subtype.ext (Subtype.ext (P.eq_of_mem_parts hSp hT hiS hiT)))
    simp [hnot]
  · intro hnot; exact absurd hT' hnot

section RyanFosterPairWeight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total weight `∑_{S ∋ i₁, i₂} y_S` on clusters containing both `i₁` and `i₂`. -/
def pairWeight {G : SimpleGraph V} (Sset : Finset (connectedClusters G)) (y : Sset → ℝ)
    (i₁ i₂ : V) : ℝ :=
  ∑ S : Sset with i₁ ∈ S.1.1 ∧ i₂ ∈ S.1.1, y S

/-- Definitional unfolding of `pairWeight`. -/
theorem pairWeight_def {G : SimpleGraph V} (Sset : Finset (connectedClusters G)) (y : Sset → ℝ)
    (i₁ i₂ : V) :
    pairWeight Sset y i₁ i₂ = ∑ S : Sset with i₁ ∈ S.1.1 ∧ i₂ ∈ S.1.1, y S := by
  rw [pairWeight]

/-- `pairWeight` is symmetric in `i₁` and `i₂`. -/
theorem pairWeight_comm {G : SimpleGraph V} (Sset : Finset (connectedClusters G)) (y : Sset → ℝ)
    (i₁ i₂ : V) :
    pairWeight Sset y i₁ i₂ = pairWeight Sset y i₂ i₁ := by
  simp only [pairWeight_def, and_comm]

/-- For a feasible `(Relaxed MP)_S` vector `y`, `pairWeight` on `(i, i)` equals `1`. -/
theorem pairWeight_self {G : SimpleGraph V} {Sset : Finset (connectedClusters G)} {y : Sset → ℝ}
    (hy : IsRelaxedMPFeasible G Sset y) (i : V) :
    pairWeight Sset y i i = 1 := by
  rw [pairWeight_def]
  simpa only [and_self] using ((isRelaxedMPFeasible_iff G Sset y).1 hy).1 i

/-- For a feasible `(Relaxed MP)_S` vector `y`, `pairWeight` is nonnegative. -/
theorem pairWeight_nonneg {G : SimpleGraph V} {Sset : Finset (connectedClusters G)} {y : Sset → ℝ}
    (hy : IsRelaxedMPFeasible G Sset y) (i₁ i₂ : V) :
    0 ≤ pairWeight Sset y i₁ i₂ := by
  rw [pairWeight_def]
  exact Finset.sum_nonneg fun S _ ↦ ((isRelaxedMPFeasible_iff G Sset y).1 hy).2 S

private lemma pairWeight_add_diff_eq_one {G : SimpleGraph V} {Sset : Finset (connectedClusters G)}
    {y : Sset → ℝ} (hy : IsRelaxedMPFeasible G Sset y) (i₁ i₂ : V) :
    pairWeight Sset y i₁ i₂ + (∑ S : Sset with i₁ ∈ S.1.1 ∧ i₂ ∉ S.1.1, y S) = 1 := by
  have hy' := (isRelaxedMPFeasible_iff G Sset y).1 hy
  rw [pairWeight_def]
  have h1 : (Finset.univ.filter fun S : Sset ↦ i₁ ∈ S.1.1 ∧ i₂ ∈ S.1.1) =
      (Finset.univ.filter fun S : Sset ↦ i₁ ∈ S.1.1).filter (fun S : Sset ↦ i₂ ∈ S.1.1) := by
    ext S; simp
  have h2 : (Finset.univ.filter fun S : Sset ↦ i₁ ∈ S.1.1 ∧ i₂ ∉ S.1.1) =
      (Finset.univ.filter fun S : Sset ↦ i₁ ∈ S.1.1).filter (fun S : Sset ↦ i₂ ∉ S.1.1) := by
    ext S; simp
  rw [h1, h2, Finset.sum_filter_add_sum_filter_not, hy'.1 i₁]

/-- For a feasible `(Relaxed MP)_S` vector `y`, `pairWeight` is at most `1`. -/
theorem pairWeight_le_one {G : SimpleGraph V} {Sset : Finset (connectedClusters G)} {y : Sset → ℝ}
    (hy : IsRelaxedMPFeasible G Sset y) (i₁ i₂ : V) :
    pairWeight Sset y i₁ i₂ ≤ 1 := by
  have h0 : 0 ≤ ∑ S : Sset with i₁ ∈ S.1.1 ∧ i₂ ∉ S.1.1, y S :=
    Finset.sum_nonneg fun S _ ↦ ((isRelaxedMPFeasible_iff G Sset y).1 hy).2 S
  linarith [pairWeight_add_diff_eq_one hy i₁ i₂]

/-- Bounds `0 ≤ pairWeight Sset y i₁ i₂ ≤ 1` for any feasible `(Relaxed MP)_S` vector `y`. -/
theorem pairWeight_bounds {G : SimpleGraph V} {Sset : Finset (connectedClusters G)} {y : Sset → ℝ}
    (hy : IsRelaxedMPFeasible G Sset y) (i₁ i₂ : V) :
    0 ≤ pairWeight Sset y i₁ i₂ ∧ pairWeight Sset y i₁ i₂ ≤ 1 :=
  ⟨pairWeight_nonneg hy i₁ i₂, pairWeight_le_one hy i₁ i₂⟩

/-- **Ryan–Foster Integrality Theorem**: a feasible `(Relaxed MP)_S` solution `y` is binary (`0`
or `1`) iff every distinct pair `(i₁, i₂)` has binary `pairWeight` (`0` or `1`). -/
theorem ryan_foster_integral_iff {G : SimpleGraph V} {Sset : Finset (connectedClusters G)}
    {y : Sset → ℝ} (hy : IsRelaxedMPFeasible G Sset y) :
    (∀ S : Sset, y S = 0 ∨ y S = 1) ↔
      ∀ i₁ i₂ : V, i₁ ≠ i₂ → pairWeight Sset y i₁ i₂ = 0 ∨ pairWeight Sset y i₁ i₂ = 1 := by
  have hy' := (isRelaxedMPFeasible_iff G Sset y).1 hy
  constructor
  · intro hint i₁ i₂ _
    let F := Finset.univ.filter fun S : Sset ↦ i₁ ∈ S.1.1 ∧ i₂ ∈ S.1.1
    by_cases hall : ∀ S ∈ F, y S = 0
    · exact Or.inl (pairWeight_def Sset y i₁ i₂ ▸ Finset.sum_eq_zero hall)
    · right
      push Not at hall
      obtain ⟨S, hSF, hyS⟩ := hall
      have hge : 1 ≤ pairWeight Sset y i₁ i₂ := by
        rw [pairWeight_def, ← (hint S).resolve_left hyS]
        exact Finset.single_le_sum (fun T _ ↦ hy'.2 T) hSF
      linarith [pairWeight_le_one hy i₁ i₂]
  · intro hpair S
    by_contra hnot
    push Not at hnot
    have hyS_pos : 0 < y S := lt_of_le_of_ne (hy'.2 S) hnot.1.symm
    have hyS_lt : y S < 1 := lt_of_le_of_ne (hy.le_one S) hnot.2
    obtain ⟨i₁, hi₁S⟩ := nonempty_of_mem_connectedClusters S.1.2
    let F₁ := Finset.univ.filter fun T : Sset ↦ i₁ ∈ T.1.1
    have hSF₁ : S ∈ F₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₁S⟩
    have herase_pos : (∑ T ∈ F₁.erase S, y T) ≠ 0 := fun hzero ↦ by
      have hsum := Finset.add_sum_erase F₁ y hSF₁
      rw [hzero, add_zero, hy'.1 i₁] at hsum; linarith
    obtain ⟨T, hTerase, hyT_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero herase_pos
    have hTS : T ≠ S := (Finset.mem_erase.1 hTerase).1
    have hi₁T : i₁ ∈ T.1.1 := (Finset.mem_filter.1 (Finset.mem_erase.1 hTerase).2).2
    have hyT_pos : 0 < y T := lt_of_le_of_ne (hy'.2 T) hyT_ne.symm
    have hsub : ∀ U₁ U₂ : Sset, i₁ ∈ U₁.1.1 → 0 < y U₁ → i₁ ∈ U₂.1.1 → 0 < y U₂ →
        U₁.1.1 ⊆ U₂.1.1 := fun U₁ U₂ hi₁U₁ hU₁ hi₁U₂ hU₂ j hjU₁ ↦ by
      by_cases hji : j = i₁
      · exact hji ▸ hi₁U₂
      · have hpw_pos : 0 < pairWeight Sset y i₁ j := by
          rw [pairWeight_def]
          exact lt_of_lt_of_le hU₁ (Finset.single_le_sum (fun W _ ↦ hy'.2 W)
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₁U₁, hjU₁⟩))
        have hpw_one : pairWeight Sset y i₁ j = 1 :=
          (hpair i₁ j (Ne.symm hji)).resolve_left (ne_of_gt hpw_pos)
        by_contra hjnot
        have hU₂_le : y U₂ ≤ ∑ W : Sset with i₁ ∈ W.1.1 ∧ j ∉ W.1.1, y W :=
          Finset.single_le_sum (fun W _ ↦ hy'.2 W)
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₁U₂, hjnot⟩)
        linarith [pairWeight_add_diff_eq_one hy i₁ j]
    have hEq : S.1.1 = T.1.1 := Finset.Subset.antisymm
      (hsub S T hi₁S hyS_pos hi₁T hyT_pos) (hsub T S hi₁T hyT_pos hi₁S hyS_pos)
    exact hTS (Subtype.ext (Subtype.ext hEq.symm))

/-- A feasible `(Relaxed MP)_S` solution `y` has a strictly fractional column variable iff some
distinct pair `(i₁, i₂)` has strictly fractional `pairWeight`. -/
theorem exists_fractional_pairWeight_iff {G : SimpleGraph V} {Sset : Finset (connectedClusters G)}
    {y : Sset → ℝ} (hy : IsRelaxedMPFeasible G Sset y) :
    (∃ S : Sset, 0 < y S ∧ y S < 1) ↔
      ∃ i₁ i₂ : V, i₁ ≠ i₂ ∧ 0 < pairWeight Sset y i₁ i₂ ∧ pairWeight Sset y i₁ i₂ < 1 := by
  have hy' := (isRelaxedMPFeasible_iff G Sset y).1 hy
  have hiff := (ryan_foster_integral_iff hy).not
  push Not at hiff
  have hlhs : (∃ S : Sset, 0 < y S ∧ y S < 1) ↔ ∃ S : Sset, y S ≠ 0 ∧ y S ≠ 1 :=
    exists_congr fun S ↦ ⟨fun ⟨h0, h1⟩ ↦ ⟨ne_of_gt h0, ne_of_lt h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨lt_of_le_of_ne (hy'.2 S) h0.symm, lt_of_le_of_ne (hy.le_one S) h1⟩⟩
  have hrhs : (∃ i₁ i₂ : V, i₁ ≠ i₂ ∧ pairWeight Sset y i₁ i₂ ≠ 0 ∧
        pairWeight Sset y i₁ i₂ ≠ 1) ↔
      ∃ i₁ i₂ : V, i₁ ≠ i₂ ∧ 0 < pairWeight Sset y i₁ i₂ ∧ pairWeight Sset y i₁ i₂ < 1 :=
    exists_congr fun i₁ ↦ exists_congr fun i₂ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨h0, h1⟩ ↦ ⟨lt_of_le_of_ne (pairWeight_nonneg hy i₁ i₂) h0.symm,
        lt_of_le_of_ne (pairWeight_le_one hy i₁ i₂) h1⟩,
       fun ⟨h0, h1⟩ ↦ ⟨ne_of_gt h0, ne_of_lt h1⟩⟩
  exact hlhs.trans (hiff.trans hrhs)

/-- Existence of a **most-fractional** branching pair `(i₁, i₂)` minimizing
`|pairWeight Sset y i₁ i₂ - 1 / 2|` among strictly fractional pairs whenever `y` is fractional. -/
theorem exists_mostFractional_pair {G : SimpleGraph V} {Sset : Finset (connectedClusters G)}
    {y : Sset → ℝ} (hy : IsRelaxedMPFeasible G Sset y) (hfrac : ∃ S : Sset, 0 < y S ∧ y S < 1) :
    ∃ i₁ i₂ : V, i₁ ≠ i₂ ∧ 0 < pairWeight Sset y i₁ i₂ ∧ pairWeight Sset y i₁ i₂ < 1 ∧
      ∀ j₁ j₂ : V, j₁ ≠ j₂ → 0 < pairWeight Sset y j₁ j₂ → pairWeight Sset y j₁ j₂ < 1 →
        |pairWeight Sset y i₁ i₂ - 1 / 2| ≤ |pairWeight Sset y j₁ j₂ - 1 / 2| := by
  classical
  obtain ⟨a, b, hab, hpos, hlt⟩ := (exists_fractional_pairWeight_iff hy).1 hfrac
  let F : Finset (V × V) := Finset.univ.filter fun p ↦
    p.1 ≠ p.2 ∧ 0 < pairWeight Sset y p.1 p.2 ∧ pairWeight Sset y p.1 p.2 < 1
  obtain ⟨⟨i₁, i₂⟩, hmem, hmin⟩ := Finset.exists_min_image F
    (fun p ↦ |pairWeight Sset y p.1 p.2 - 1 / 2|)
    ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, hpos, hlt⟩⟩
  obtain ⟨-, hi_ne, hi_pos, hi_lt⟩ := Finset.mem_filter.1 hmem
  exact ⟨i₁, i₂, hi_ne, hi_pos, hi_lt, fun j₁ j₂ hj_ne hj_pos hj_lt ↦
    hmin (j₁, j₂) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_ne, hj_pos, hj_lt⟩)⟩

/-- **Left-branch master equivalence**: `pairWeight Sset y i₁ i₂ = 0` iff every column containing
both `i₁` and `i₂` has `y S = 0`. -/
theorem pairWeight_eq_zero_iff {G : SimpleGraph V} {Sset : Finset (connectedClusters G)}
    {y : Sset → ℝ} (hy : IsRelaxedMPFeasible G Sset y) (i₁ i₂ : V) :
    pairWeight Sset y i₁ i₂ = 0 ↔ ∀ S : Sset, i₁ ∈ S.1.1 → i₂ ∈ S.1.1 → y S = 0 := by
  rw [pairWeight_def,
    Finset.sum_eq_zero_iff_of_nonneg fun S _ ↦ ((isRelaxedMPFeasible_iff G Sset y).1 hy).2 S]
  exact ⟨fun h S h1 h2 ↦ h S (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩),
    fun h S hS ↦ h S (Finset.mem_filter.1 hS).2.1 (Finset.mem_filter.1 hS).2.2⟩

/-- **Right-branch master equivalence**: `pairWeight Sset y i₁ i₂ = 1` iff every active column
(`0 < y S`) contains `i₁` iff it contains `i₂`. -/
theorem pairWeight_eq_one_iff {G : SimpleGraph V} {Sset : Finset (connectedClusters G)}
    {y : Sset → ℝ} (hy : IsRelaxedMPFeasible G Sset y) (i₁ i₂ : V) :
    pairWeight Sset y i₁ i₂ = 1 ↔ ∀ S : Sset, 0 < y S → (i₁ ∈ S.1.1 ↔ i₂ ∈ S.1.1) := by
  have hy' := (isRelaxedMPFeasible_iff G Sset y).1 hy
  have h12 := pairWeight_add_diff_eq_one hy i₁ i₂
  have h21 := pairWeight_add_diff_eq_one hy i₂ i₁
  rw [pairWeight_comm Sset y i₂ i₁] at h21
  constructor
  · intro h1 S hpos
    have hz12 : (∑ T : Sset with i₁ ∈ T.1.1 ∧ i₂ ∉ T.1.1, y T) = 0 := by linarith
    have hz21 : (∑ T : Sset with i₂ ∈ T.1.1 ∧ i₁ ∉ T.1.1, y T) = 0 := by linarith
    have h0_12 := (Finset.sum_eq_zero_iff_of_nonneg fun T _ ↦ hy'.2 T).1 hz12
    have h0_21 := (Finset.sum_eq_zero_iff_of_nonneg fun T _ ↦ hy'.2 T).1 hz21
    refine ⟨fun hi₁ ↦ by_contra fun hi₂ ↦ (ne_of_gt hpos)
        (h0_12 S (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₁, hi₂⟩)),
      fun hi₂ ↦ by_contra fun hi₁ ↦ (ne_of_gt hpos)
        (h0_21 S (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₂, hi₁⟩))⟩
  · intro hiff
    have hz12 : (∑ T : Sset with i₁ ∈ T.1.1 ∧ i₂ ∉ T.1.1, y T) = 0 :=
      Finset.sum_eq_zero fun T hT ↦ by_contra fun hne ↦
        (Finset.mem_filter.1 hT).2.2 ((hiff T (lt_of_le_of_ne (hy'.2 T) (Ne.symm hne))).1
          (Finset.mem_filter.1 hT).2.1)
    linarith

/-- Zero-fixing form of `pairWeight_eq_one_iff`: `pairWeight Sset y i₁ i₂ = 1` iff every column
separating `i₁` and `i₂` has `y S = 0`. -/
theorem pairWeight_eq_one_iff_eq_zero {G : SimpleGraph V} {Sset : Finset (connectedClusters G)}
    {y : Sset → ℝ} (hy : IsRelaxedMPFeasible G Sset y) (i₁ i₂ : V) :
    pairWeight Sset y i₁ i₂ = 1 ↔ ∀ S : Sset, ¬(i₁ ∈ S.1.1 ↔ i₂ ∈ S.1.1) → y S = 0 := by
  have hy' := (isRelaxedMPFeasible_iff G Sset y).1 hy
  rw [pairWeight_eq_one_iff hy i₁ i₂]
  exact forall_congr' fun S ↦ ⟨fun h hnot ↦ by_contra fun hne ↦
      hnot (h (lt_of_le_of_ne (hy'.2 S) (Ne.symm hne))),
    fun h hpos ↦ by_contra fun hnot ↦ (ne_of_gt hpos) (h hnot)⟩

/-- Any fractional `pairWeight` violates both child branching equations (`= 0` and `= 1`). -/
theorem pairWeight_ne_zero_and_ne_one_of_fractional {G : SimpleGraph V}
    {Sset : Finset (connectedClusters G)} {y : Sset → ℝ} {i₁ i₂ : V}
    (hpos : 0 < pairWeight Sset y i₁ i₂) (hlt : pairWeight Sset y i₁ i₂ < 1) :
    pairWeight Sset y i₁ i₂ ≠ 0 ∧ pairWeight Sset y i₁ i₂ ≠ 1 :=
  ⟨ne_of_gt hpos, ne_of_lt hlt⟩

end RyanFosterPairWeight

section RFBranchingNodes

/-- Node in a Ryan–Foster branch-and-price tree, recording same-cluster (`samePairs`) and
different-cluster (`diffPairs`) vertex-pair constraints. -/
@[ext]
structure RFNode (V : Type*) where
  /-- Pairs `(i₁, i₂)` forced to belong to the same cluster. -/
  samePairs : Finset (V × V)
  /-- Pairs `(i₁, i₂)` forced to belong to different clusters. -/
  diffPairs : Finset (V × V)

/-- Decidable equality on `RFNode V`. -/
instance instDecidableEqRFNode {V : Type*} [DecidableEq V] : DecidableEq (RFNode V) :=
  fun _ _ ↦ decidable_of_iff _ RFNode.ext_iff.symm

/-- Root node of the Ryan–Foster branching tree with empty constraint sets. -/
def RFNode.root {V : Type*} : RFNode V := ⟨∅, ∅⟩

/-- `samePairs` at `RFNode.root` is empty. -/
@[simp, grind =]
theorem RFNode.root_samePairs {V : Type*} : (RFNode.root : RFNode V).samePairs = ∅ := by rfl

/-- `diffPairs` at `RFNode.root` is empty. -/
@[simp, grind =]
theorem RFNode.root_diffPairs {V : Type*} : (RFNode.root : RFNode V).diffPairs = ∅ := by rfl

/-- Left child node forcing `i₁` and `i₂` into different clusters. -/
def RFNode.leftBranch {V : Type*} [DecidableEq V] (node : RFNode V) (i₁ i₂ : V) : RFNode V :=
  ⟨node.samePairs, insert (i₁, i₂) node.diffPairs⟩

/-- `samePairs` of `node.leftBranch i₁ i₂`. -/
@[simp, grind =]
theorem RFNode.leftBranch_samePairs {V : Type*} [DecidableEq V] (node : RFNode V) (i₁ i₂ : V) :
    (node.leftBranch i₁ i₂).samePairs = node.samePairs := by rfl

/-- `diffPairs` of `node.leftBranch i₁ i₂`. -/
@[simp, grind =]
theorem RFNode.leftBranch_diffPairs {V : Type*} [DecidableEq V] (node : RFNode V) (i₁ i₂ : V) :
    (node.leftBranch i₁ i₂).diffPairs = insert (i₁, i₂) node.diffPairs := by rfl

/-- Right child node forcing `i₁` and `i₂` into the same cluster. -/
def RFNode.rightBranch {V : Type*} [DecidableEq V] (node : RFNode V) (i₁ i₂ : V) : RFNode V :=
  ⟨insert (i₁, i₂) node.samePairs, node.diffPairs⟩

/-- `samePairs` of `node.rightBranch i₁ i₂`. -/
@[simp, grind =]
theorem RFNode.rightBranch_samePairs {V : Type*} [DecidableEq V] (node : RFNode V) (i₁ i₂ : V) :
    (node.rightBranch i₁ i₂).samePairs = insert (i₁, i₂) node.samePairs := by rfl

/-- `diffPairs` of `node.rightBranch i₁ i₂`. -/
@[simp, grind =]
theorem RFNode.rightBranch_diffPairs {V : Type*} [DecidableEq V] (node : RFNode V) (i₁ i₂ : V) :
    (node.rightBranch i₁ i₂).diffPairs = node.diffPairs := by rfl

/-- Predicate expressing that a candidate cluster `S` respects all `diffPairs` and `samePairs`
constraints at `node`. -/
def RespectsRFCluster {V : Type*} (node : RFNode V) (S : Finset V) : Prop :=
  (∀ p ∈ node.diffPairs, ¬(p.1 ∈ S ∧ p.2 ∈ S)) ∧ ∀ p ∈ node.samePairs, (p.1 ∈ S ↔ p.2 ∈ S)

/-- Definitional unfolding of `RespectsRFCluster`. -/
theorem respectsRFCluster_def {V : Type*} (node : RFNode V) (S : Finset V) :
    RespectsRFCluster node S =
      ((∀ p ∈ node.diffPairs, ¬(p.1 ∈ S ∧ p.2 ∈ S)) ∧
        ∀ p ∈ node.samePairs, (p.1 ∈ S ↔ p.2 ∈ S)) := by rw [RespectsRFCluster]

/-- Logical characterization of `RespectsRFCluster`. -/
@[simp, grind =]
theorem respectsRFCluster_iff {V : Type*} (node : RFNode V) (S : Finset V) :
    RespectsRFCluster node S ↔
      (∀ p ∈ node.diffPairs, ¬(p.1 ∈ S ∧ p.2 ∈ S)) ∧
        ∀ p ∈ node.samePairs, (p.1 ∈ S ↔ p.2 ∈ S) := by rw [respectsRFCluster_def]

/-- Every cluster respects `RFNode.root`. -/
theorem respectsRFCluster_root {V : Type*} (S : Finset V) :
    RespectsRFCluster (RFNode.root : RFNode V) S := by simp

/-- Characterization of `RespectsRFCluster` on `node.leftBranch i₁ i₂`. -/
theorem respectsRFCluster_leftBranch_iff {V : Type*} [DecidableEq V] (node : RFNode V)
    (i₁ i₂ : V) (S : Finset V) :
    RespectsRFCluster (node.leftBranch i₁ i₂) S ↔
      RespectsRFCluster node S ∧ ¬(i₁ ∈ S ∧ i₂ ∈ S) := by
  simp only [respectsRFCluster_iff, RFNode.leftBranch_diffPairs, RFNode.leftBranch_samePairs,
    Finset.forall_mem_insert]
  tauto

/-- Characterization of `RespectsRFCluster` on `node.rightBranch i₁ i₂`. -/
theorem respectsRFCluster_rightBranch_iff {V : Type*} [DecidableEq V] (node : RFNode V)
    (i₁ i₂ : V) (S : Finset V) :
    RespectsRFCluster (node.rightBranch i₁ i₂) S ↔
      RespectsRFCluster node S ∧ (i₁ ∈ S ↔ i₂ ∈ S) := by
  simp only [respectsRFCluster_iff, RFNode.rightBranch_diffPairs, RFNode.rightBranch_samePairs,
    Finset.forall_mem_insert]
  tauto

/-- **Left-branch pricing equivalence**: for `x v = if v ∈ S then 1 else 0`, `¬(i₁ ∈ S ∧ i₂ ∈ S)`
holds iff `x i₁ + x i₂ ≤ 1`. -/
theorem leftBranch_indicator_iff {V : Type*} [DecidableEq V] (S : Finset V) {x : V → ℝ}
    (hx : ∀ v, x v = if v ∈ S then 1 else 0) (i₁ i₂ : V) :
    ¬(i₁ ∈ S ∧ i₂ ∈ S) ↔ x i₁ + x i₂ ≤ 1 := by
  rw [hx i₁, hx i₂]; by_cases h1 : i₁ ∈ S <;> by_cases h2 : i₂ ∈ S <;> simp [h1, h2]

/-- **Right-branch pricing equivalence**: for `x v = if v ∈ S then 1 else 0`, `(i₁ ∈ S ↔ i₂ ∈ S)`
holds iff `x i₁ = x i₂`. -/
theorem rightBranch_indicator_iff {V : Type*} [DecidableEq V] (S : Finset V) {x : V → ℝ}
    (hx : ∀ v, x v = if v ∈ S then 1 else 0) (i₁ i₂ : V) :
    (i₁ ∈ S ↔ i₂ ∈ S) ↔ x i₁ = x i₂ := by
  rw [hx i₁, hx i₂]; by_cases h1 : i₁ ∈ S <;> by_cases h2 : i₂ ∈ S <;> simp [h1, h2]

/-- Linear pricing characterization of `RespectsRFCluster` via `x_{p.1} + x_{p.2} ≤ 1` and
`x_{p.1} = x_{p.2}` on the binary indicator vector `x` of `S`. -/
theorem respectsRFCluster_indicator_iff {V : Type*} [DecidableEq V] (node : RFNode V)
    (S : Finset V) {x : V → ℝ} (hx : ∀ v, x v = if v ∈ S then 1 else 0) :
    RespectsRFCluster node S ↔
      (∀ p ∈ node.diffPairs, x p.1 + x p.2 ≤ 1) ∧ ∀ p ∈ node.samePairs, x p.1 = x p.2 := by
  rw [respectsRFCluster_iff]
  exact and_congr (forall₂_congr fun p _ ↦ leftBranch_indicator_iff S hx p.1 p.2)
    (forall₂_congr fun p _ ↦ rightBranch_indicator_iff S hx p.1 p.2)

/-- Predicate expressing that every part of a partition `P` respects `node`. -/
def RespectsRFNode {V : Type*} [Fintype V] [DecidableEq V] (node : RFNode V)
    (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ S ∈ P.parts, RespectsRFCluster node S

/-- Definitional unfolding of `RespectsRFNode`. -/
theorem respectsRFNode_def {V : Type*} [Fintype V] [DecidableEq V] (node : RFNode V)
    (P : Finpartition (Finset.univ : Finset V)) :
    RespectsRFNode node P = ∀ S ∈ P.parts, RespectsRFCluster node S := by rw [RespectsRFNode]

/-- Logical characterization of `RespectsRFNode`. -/
@[simp, grind =]
theorem respectsRFNode_iff {V : Type*} [Fintype V] [DecidableEq V] (node : RFNode V)
    (P : Finpartition (Finset.univ : Finset V)) :
    RespectsRFNode node P ↔ ∀ S ∈ P.parts, RespectsRFCluster node S := by rw [respectsRFNode_def]

/-- Every partition of `Finset.univ` respects `RFNode.root`. -/
theorem respectsRFNode_root {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) :
    RespectsRFNode RFNode.root P := fun S _ ↦ respectsRFCluster_root S

/-- `P` respects `node.leftBranch i₁ i₂` iff `P` respects `node` and separates `i₁` and `i₂`. -/
theorem respectsRFNode_leftBranch_iff {V : Type*} [Fintype V] [DecidableEq V] (node : RFNode V)
    (i₁ i₂ : V) (P : Finpartition (Finset.univ : Finset V)) :
    RespectsRFNode (node.leftBranch i₁ i₂) P ↔
      RespectsRFNode node P ∧ ∀ S ∈ P.parts, ¬(i₁ ∈ S ∧ i₂ ∈ S) := by
  simp only [respectsRFNode_iff, respectsRFCluster_leftBranch_iff]
  exact ⟨fun h ↦ ⟨fun S hS ↦ (h S hS).1, fun S hS ↦ (h S hS).2⟩,
    fun h S hS ↦ ⟨h.1 S hS, h.2 S hS⟩⟩

/-- `P` respects `node.rightBranch i₁ i₂` iff `P` respects `node` and places `i₁, i₂` in one part.
-/
theorem respectsRFNode_rightBranch_iff {V : Type*} [Fintype V] [DecidableEq V] (node : RFNode V)
    (i₁ i₂ : V) (P : Finpartition (Finset.univ : Finset V)) :
    RespectsRFNode (node.rightBranch i₁ i₂) P ↔
      RespectsRFNode node P ∧ ∃ S ∈ P.parts, i₁ ∈ S ∧ i₂ ∈ S := by
  simp only [respectsRFNode_iff, respectsRFCluster_rightBranch_iff]
  constructor
  · intro h
    obtain ⟨S, hS, hi₁⟩ := P.exists_mem (Finset.mem_univ i₁)
    exact ⟨fun T hT ↦ (h T hT).1, S, hS, hi₁, (h S hS).2.1 hi₁⟩
  · rintro ⟨hnode, S₀, hS₀, hi₁, hi₂⟩ S hS
    exact ⟨hnode S hS, ⟨fun h1 ↦ P.eq_of_mem_parts hS hS₀ h1 hi₁ ▸ hi₂,
      fun h2 ↦ P.eq_of_mem_parts hS hS₀ h2 hi₂ ▸ hi₁⟩⟩

/-- **Branching exhaustiveness**: every `node`-respecting partition respects either
`node.leftBranch i₁ i₂` or `node.rightBranch i₁ i₂`. -/
theorem respectsRFNode_leftBranch_or_rightBranch {V : Type*} [Fintype V] [DecidableEq V]
    {node : RFNode V} {P : Finpartition (Finset.univ : Finset V)} (hP : RespectsRFNode node P)
    (i₁ i₂ : V) :
    RespectsRFNode (node.leftBranch i₁ i₂) P ∨ RespectsRFNode (node.rightBranch i₁ i₂) P := by
  rw [respectsRFNode_leftBranch_iff, respectsRFNode_rightBranch_iff]
  by_cases hex : ∃ S ∈ P.parts, i₁ ∈ S ∧ i₂ ∈ S
  · exact Or.inr ⟨hP, hex⟩
  · push Not at hex; exact Or.inl ⟨hP, fun S hS ⟨h1, h2⟩ ↦ hex S hS h1 h2⟩

/-- **Branching mutual exclusivity**: no partition respects both left and right child nodes. -/
theorem not_respectsRFNode_leftBranch_and_rightBranch {V : Type*} [Fintype V] [DecidableEq V]
    (node : RFNode V) (i₁ i₂ : V) (P : Finpartition (Finset.univ : Finset V)) :
    ¬(RespectsRFNode (node.leftBranch i₁ i₂) P ∧ RespectsRFNode (node.rightBranch i₁ i₂) P) := by
  rw [respectsRFNode_leftBranch_iff, respectsRFNode_rightBranch_iff]
  rintro ⟨⟨-, hno⟩, ⟨-, S, hS, hi₁, hi₂⟩⟩; exact hno S hS ⟨hi₁, hi₂⟩

/-- Exact dichotomy partitioning `node`-respecting partitions into left and right children. -/
theorem respectsRFNode_branch_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    {node : RFNode V} {P : Finpartition (Finset.univ : Finset V)} (hP : RespectsRFNode node P)
    (i₁ i₂ : V) :
    (RespectsRFNode (node.leftBranch i₁ i₂) P ∨ RespectsRFNode (node.rightBranch i₁ i₂) P) ∧
      ¬(RespectsRFNode (node.leftBranch i₁ i₂) P ∧ RespectsRFNode (node.rightBranch i₁ i₂) P) :=
  ⟨respectsRFNode_leftBranch_or_rightBranch hP i₁ i₂,
    not_respectsRFNode_leftBranch_and_rightBranch node i₁ i₂ P⟩

end RFBranchingNodes

section NodeClustersAndPricing

variable {V : Type*} [Fintype V]

/-- Connected clusters admissible at `node`, filtering `connectedClusters G` by
`RespectsRFCluster node`. -/
noncomputable def nodeClusters (G : SimpleGraph V) (node : RFNode V) :
    Finset (connectedClusters G) :=
  have := Classical.decPred fun S : connectedClusters G ↦ RespectsRFCluster node S.1
  Finset.univ.filter fun S ↦ RespectsRFCluster node S.1

/-- Membership in `nodeClusters G node` holds iff `S.1` respects `node`. -/
@[simp, grind =]
theorem mem_nodeClusters_iff (G : SimpleGraph V) (node : RFNode V) (S : connectedClusters G) :
    S ∈ nodeClusters G node ↔ RespectsRFCluster node S.1 := by simp [nodeClusters]

/-- At `RFNode.root`, `nodeClusters G RFNode.root` is `Finset.univ`. -/
@[simp]
theorem nodeClusters_root (G : SimpleGraph V) :
    nodeClusters G RFNode.root = Finset.univ := by ext S; simp

/-- Optimality predicate for the node pricing subproblem `Solve_Pricing_Problem(γ, node)`. -/
def IsNodePricingOptimal [LinearOrder V] (G : SimpleGraph V) (node : RFNode V) (c : V → V → ℝ)
    (γ : V → ℝ) (S : connectedClusters G) : Prop :=
  S ∈ nodeClusters G node ∧ ∀ T ∈ nodeClusters G node, mgcscObj c γ S.1 ≤ mgcscObj c γ T.1

/-- Definitional unfolding of `IsNodePricingOptimal`. -/
theorem isNodePricingOptimal_def [LinearOrder V] (G : SimpleGraph V) (node : RFNode V)
    (c : V → V → ℝ) (γ : V → ℝ) (S : connectedClusters G) :
    IsNodePricingOptimal G node c γ S =
      (S ∈ nodeClusters G node ∧
        ∀ T ∈ nodeClusters G node, mgcscObj c γ S.1 ≤ mgcscObj c γ T.1) := by
  rw [IsNodePricingOptimal]

/-- Logical characterization of `IsNodePricingOptimal`. -/
@[simp, grind =]
theorem isNodePricingOptimal_iff [LinearOrder V] (G : SimpleGraph V) (node : RFNode V)
    (c : V → V → ℝ) (γ : V → ℝ) (S : connectedClusters G) :
    IsNodePricingOptimal G node c γ S ↔
      S ∈ nodeClusters G node ∧
        ∀ T ∈ nodeClusters G node, mgcscObj c γ S.1 ≤ mgcscObj c γ T.1 := by
  rw [isNodePricingOptimal_def]

/-- Whenever `nodeClusters G node` is nonempty, an optimal node-pricing cluster exists. -/
theorem exists_isNodePricingOptimal [LinearOrder V] (G : SimpleGraph V) (node : RFNode V)
    (c : V → V → ℝ) (γ : V → ℝ) (hne : (nodeClusters G node).Nonempty) :
    ∃ S : connectedClusters G, IsNodePricingOptimal G node c γ S := by
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image (nodeClusters G node)
    (fun T ↦ mgcscObj c γ T.1) hne
  exact ⟨S, (isNodePricingOptimal_iff G node c γ S).2 ⟨hS, hmin⟩⟩

/-- Nonnegative reduced cost of an optimal node-pricing cluster certifies nonnegative reduced cost
over all of `nodeClusters G node`. -/
theorem nonneg_reducedCost_of_isNodePricingOptimal [LinearOrder V] {G : SimpleGraph V}
    {node : RFNode V} {c : V → V → ℝ} {γ : V → ℝ} {S : connectedClusters G}
    (hopt : IsNodePricingOptimal G node c γ S) (hrc : 0 ≤ reducedCost c γ S.1) :
    ∀ T ∈ nodeClusters G node, 0 ≤ reducedCost c γ T.1 := fun T hT ↦ by
  rw [reducedCost_eq_mgcscObj] at hrc ⊢
  exact hrc.trans (((isNodePricingOptimal_iff G node c γ S).1 hopt).2 T hT)

end NodeClustersAndPricing

section NodeColumnGenerationAndPruning

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasible vectors on `Sset ⊆ nodeClusters G (node.leftBranch i₁ i₂)` have `pairWeight = 0`. -/
theorem pairWeight_eq_zero_of_subset_leftBranch {G : SimpleGraph V} {node : RFNode V}
    {Sset : Finset (connectedClusters G)} {y : Sset → ℝ} {i₁ i₂ : V}
    (hsub : Sset ⊆ nodeClusters G (node.leftBranch i₁ i₂)) (hy : IsRelaxedMPFeasible G Sset y) :
    pairWeight Sset y i₁ i₂ = 0 :=
  (pairWeight_eq_zero_iff hy i₁ i₂).2 fun S hi₁ hi₂ ↦ False.elim
    (((respectsRFCluster_leftBranch_iff node i₁ i₂ S.1.1).1
      ((mem_nodeClusters_iff G _ S.1).1 (hsub S.2))).2 ⟨hi₁, hi₂⟩)

/-- Feasible solutions on `Sset ⊆ nodeClusters G (node.rightBranch i₁ i₂)` satisfy
`pairWeight = 1`. -/
theorem pairWeight_eq_one_of_subset_rightBranch {G : SimpleGraph V} {node : RFNode V}
    {Sset : Finset (connectedClusters G)} {y : Sset → ℝ} {i₁ i₂ : V}
    (hsub : Sset ⊆ nodeClusters G (node.rightBranch i₁ i₂)) (hy : IsRelaxedMPFeasible G Sset y) :
    pairWeight Sset y i₁ i₂ = 1 :=
  (pairWeight_eq_one_iff hy i₁ i₂).2 fun S _ ↦
    ((respectsRFCluster_rightBranch_iff node i₁ i₂ S.1.1).1
      ((mem_nodeClusters_iff G _ S.1).1 (hsub S.2))).2

/-- Zero-extension of a restricted `(Relaxed MP)` vector `y : Sset → ℝ` to a pool `Tset`. -/
noncomputable def extendPoolMP {G : SimpleGraph V} (Sset Tset : Finset (connectedClusters G))
    (y : Sset → ℝ) (S : Tset) : ℝ :=
  by classical exact if h : S.1 ∈ Sset then y ⟨S.1, h⟩ else 0

private lemma sum_extendPoolMP {G : SimpleGraph V} {Sset Tset : Finset (connectedClusters G)}
    (hsub : Sset ⊆ Tset) (y : Sset → ℝ) (w : connectedClusters G → ℝ) :
    (∑ S : Tset, w S.1 * extendPoolMP Sset Tset y S) = ∑ S : Sset, w S.1 * y S := by
  classical
  have hfilt : (∑ S : Tset, w S.1 * extendPoolMP Sset Tset y S) =
      ∑ S ∈ Finset.univ.filter (fun S : Tset ↦ S.1 ∈ Sset),
        w S.1 * extendPoolMP Sset Tset y S := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ ↦ by by_cases hS : S.1 ∈ Sset <;> simp [extendPoolMP, hS]
  rw [hfilt]
  exact Finset.sum_bij (fun S hS ↦ ⟨S.1, (Finset.mem_filter.1 hS).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Sset → connectedClusters G) h))
    (fun b _ ↦ ⟨⟨b.1, hsub b.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    (fun a ha ↦ by simp [extendPoolMP, (Finset.mem_filter.1 ha).2])

/-- Zero-extending a feasible `(Relaxed MP)` solution to `Tset ⊇ Sset` preserves feasibility. -/
theorem isRelaxedMPFeasible_extendPoolMP {G : SimpleGraph V}
    {Sset Tset : Finset (connectedClusters G)} (hsub : Sset ⊆ Tset) {y : Sset → ℝ}
    (hy : IsRelaxedMPFeasible G Sset y) :
    IsRelaxedMPFeasible G Tset (extendPoolMP Sset Tset y) := by
  classical
  have hy' := (isRelaxedMPFeasible_iff G Sset y).1 hy
  rw [isRelaxedMPFeasible_iff]
  refine ⟨fun i ↦ ?_, fun S ↦ by dsimp [extendPoolMP]; split_ifs; exacts [hy'.2 _, le_rfl]⟩
  have hbij := sum_extendPoolMP hsub y (fun S ↦ if i ∈ S.1 then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at hbij
  rw [Finset.sum_filter, hbij, ← Finset.sum_filter, hy'.1 i]

/-- Zero-extending `y` to `Tset ⊇ Sset` preserves `relaxedMPObj`. -/
theorem relaxedMPObj_extendPoolMP [LinearOrder V] {G : SimpleGraph V}
    {Sset Tset : Finset (connectedClusters G)} (hsub : Sset ⊆ Tset) (c : V → V → ℝ)
    (y : Sset → ℝ) :
    relaxedMPObj c Tset (extendPoolMP Sset Tset y) = relaxedMPObj c Sset y := by
  rw [relaxedMPObj_eq_sum, relaxedMPObj_eq_sum]
  exact sum_extendPoolMP hsub y (fun S ↦ clusterCost c S.1)

/-- **Node-level column generation optimality certificate**: if `Sset ⊆ nodeClusters G node`, `y`
is feasible for `(Relaxed MP)_S`, `∑ i, γ i = relaxedMPObj c Sset y`, and every cluster in
`nodeClusters G node` has nonnegative reduced cost, then zero-extending `y` solves
`(Relaxed MP)_{nodeClusters G node}`. -/
theorem isRelaxedMPOptimal_nodeClusters_of_nonneg_reducedCost [LinearOrder V] {G : SimpleGraph V}
    {node : RFNode V} {Sset : Finset (connectedClusters G)} {c : V → V → ℝ}
    {y : Sset → ℝ} {γ : V → ℝ} (hsub : Sset ⊆ nodeClusters G node)
    (hy : IsRelaxedMPFeasible G Sset y) (hEq : ∑ i : V, γ i = relaxedMPObj c Sset y)
    (hrc : ∀ S ∈ nodeClusters G node, 0 ≤ reducedCost c γ S.1) :
    IsRelaxedMPOptimal G (nodeClusters G node) c
      (extendPoolMP Sset (nodeClusters G node) y) := by
  have hγ_node : IsDPFeasible G (nodeClusters G node) c γ :=
    (isDPFeasible_iff G (nodeClusters G node) c γ).2 fun S ↦ by
      have h0 := hrc S.1 S.2; rw [reducedCost_def] at h0; linarith
  rw [isRelaxedMPOptimal_iff]
  refine ⟨isRelaxedMPFeasible_extendPoolMP hsub hy, fun y' hy' ↦ ?_⟩
  rw [relaxedMPObj_extendPoolMP hsub c y, ← hEq]
  exact relaxedMP_weak_duality hy' hγ_node

/-- Indicator vector in `nodeClusters G node` of a partition `P`. -/
noncomputable def partitionToNodeMP (G : SimpleGraph V) (node : RFNode V)
    (P : Finpartition (Finset.univ : Finset V)) (S : nodeClusters G node) : ℝ :=
  if S.1.1 ∈ P.parts then 1 else 0

/-- Every connected partition `P` respecting `node` embeds as a feasible solution of
`(Relaxed MP)_{nodeClusters G node}`. -/
theorem partitionToNodeMP_isRelaxedMPFeasible {G : SimpleGraph V} {node : RFNode V}
    {P : Finpartition (Finset.univ : Finset V)} (hconn : IsConnectedPartition G P)
    (hresp : RespectsRFNode node P) :
    IsRelaxedMPFeasible G (nodeClusters G node) (partitionToNodeMP G node P) :=
  partition_pool_isRelaxedMPFeasible hconn fun T hT ↦
    (mem_nodeClusters_iff G node _).2 (hresp T hT)

/-- `relaxedMPObj` on `partitionToNodeMP G node P` equals `gccpCost c P` for any `node`-respecting
connected partition `P`. -/
theorem relaxedMPObj_partitionToNodeMP [LinearOrder V] {G : SimpleGraph V} {node : RFNode V}
    (c : V → V → ℝ) {P : Finpartition (Finset.univ : Finset V)} (hconn : IsConnectedPartition G P)
    (hresp : RespectsRFNode node P) :
    relaxedMPObj c (nodeClusters G node) (partitionToNodeMP G node P) = gccpCost c P := by
  rw [relaxedMPObj_eq_sum, gccpCost_def]
  have h1 : (∑ S : nodeClusters G node, clusterCost c S.1.1 * partitionToNodeMP G node P S) =
      ∑ S ∈ Finset.univ.filter (fun S : nodeClusters G node ↦ S.1.1 ∈ P.parts),
        clusterCost c S.1.1 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ ↦ by
      by_cases hS : S.1.1 ∈ P.parts <;> simp [partitionToNodeMP, hS]
  rw [h1]
  exact Finset.sum_bij (fun S _ ↦ S.1.1) (fun S hS ↦ (Finset.mem_filter.1 hS).2)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
    (fun T hT ↦ ⟨⟨⟨T, hconn.mem_connectedClusters hT⟩,
      (mem_nodeClusters_iff G node _).2 (hresp T hT)⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Any optimal solution of `(Relaxed MP)_{nodeClusters G node}` bounds `gccpCost c P` from below
for every connected partition `P` respecting `node`. -/
theorem relaxedMPObj_nodeClusters_le_gccpCost [LinearOrder V] {G : SimpleGraph V}
    {node : RFNode V} {c : V → V → ℝ} {y : nodeClusters G node → ℝ}
    (hy : IsRelaxedMPOptimal G (nodeClusters G node) c y)
    {P : Finpartition (Finset.univ : Finset V)} (hconn : IsConnectedPartition G P)
    (hresp : RespectsRFNode node P) :
    relaxedMPObj c (nodeClusters G node) y ≤ gccpCost c P :=
  (((isRelaxedMPOptimal_iff G (nodeClusters G node) c y).1 hy).2 _
    (partitionToNodeMP_isRelaxedMPFeasible hconn hresp)).trans_eq
    (relaxedMPObj_partitionToNodeMP c hconn hresp)

/-- **Node column-generation lower bound**: at column-generation termination on `node`,
`relaxedMPObj c Sset y` bounds `gccpCost c P` below for every `node`-respecting connected `P`. -/
theorem nodeCG_lowerBound_gccpCost [LinearOrder V] {G : SimpleGraph V} {node : RFNode V}
    {Sset : Finset (connectedClusters G)} {c : V → V → ℝ} {y : Sset → ℝ} {γ : V → ℝ}
    (hsub : Sset ⊆ nodeClusters G node) (hy : IsRelaxedMPFeasible G Sset y)
    (hEq : ∑ i : V, γ i = relaxedMPObj c Sset y)
    (hrc : ∀ S ∈ nodeClusters G node, 0 ≤ reducedCost c γ S.1)
    {P : Finpartition (Finset.univ : Finset V)} (hconn : IsConnectedPartition G P)
    (hresp : RespectsRFNode node P) :
    relaxedMPObj c Sset y ≤ gccpCost c P := by
  rw [← relaxedMPObj_extendPoolMP hsub c y]
  exact relaxedMPObj_nodeClusters_le_gccpCost
    (isRelaxedMPOptimal_nodeClusters_of_nonneg_reducedCost hsub hy hEq hrc) hconn hresp

/-- Every integral feasible node LP solution `y` on `Sset ⊆ nodeClusters G node` yields a
`node`-respecting connected partition `P` with `gccpCost c P = relaxedMPObj c Sset y`. -/
theorem exists_connectedPartition_of_integral_nodeMP [LinearOrder V] {G : SimpleGraph V}
    {node : RFNode V} {Sset : Finset (connectedClusters G)} {y : Sset → ℝ}
    (hsub : Sset ⊆ nodeClusters G node) (hy : IsRelaxedMPFeasible G Sset y)
    (hint : ∀ S : Sset, y S = 0 ∨ y S = 1) (c : V → V → ℝ) :
    ∃ P : Finpartition (Finset.univ : Finset V), IsConnectedPartition G P ∧
      RespectsRFNode node P ∧ gccpCost c P = relaxedMPObj c Sset y := by
  classical
  let yFull : connectedClusters G → ℝ := fun S ↦ if h : S ∈ Sset then y ⟨S, h⟩ else 0
  have hyFull : IsMPFeasible G yFull := by
    have hy' := (isRelaxedMPFeasible_iff G Sset y).1 hy
    rw [isMPFeasible_iff]
    refine ⟨fun S ↦ by dsimp [yFull]; split_ifs with h; exacts [hint ⟨S, h⟩, Or.inl rfl],
      fun i ↦ ?_⟩
    have hbij : (∑ S ∈ Finset.univ.filter (fun S : connectedClusters G ↦ i ∈ S.1), yFull S) =
        ∑ S : Sset with i ∈ S.1.1, y S := by
      have h1 : (∑ S ∈ Finset.univ.filter (fun S : connectedClusters G ↦ i ∈ S.1), yFull S) =
          ∑ S ∈ Finset.univ.filter (fun S : connectedClusters G ↦ i ∈ S.1 ∧ S ∈ Sset),
            yFull S := by
        rw [Finset.sum_filter, Finset.sum_filter]
        exact Finset.sum_congr rfl fun S _ ↦ by
          by_cases hS : S ∈ Sset <;> simp [yFull, hS]
      rw [h1]
      exact Finset.sum_bij (fun S hS ↦ ⟨S, (Finset.mem_filter.1 hS).2.2⟩)
        (fun S hS ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hS).2.1⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun b hb ↦ ⟨b.1, Finset.mem_filter.2
          ⟨Finset.mem_univ _, (Finset.mem_filter.1 hb).2, b.2⟩, rfl⟩)
        (fun a ha ↦ by simp [yFull, (Finset.mem_filter.1 ha).2.2])
    rw [hbij, hy'.1 i]
  let P := mpToPartition G yFull hyFull
  refine ⟨P, mpToPartition_isConnectedPartition G yFull hyFull, fun T hT ↦ ?_, ?_⟩
  · obtain ⟨hTconn, hy1⟩ := (mem_mpToPartition_parts_iff G yFull hyFull T).1 hT
    have hmem : (⟨T, hTconn⟩ : connectedClusters G) ∈ Sset := by
      by_contra hnot; simp [yFull, hnot] at hy1
    exact (mem_nodeClusters_iff G node ⟨T, hTconn⟩).1 (hsub hmem)
  · rw [gccpCost_mpToPartition G c yFull hyFull, mpObj_def, relaxedMPObj_eq_sum]
    have h1 : (∑ S : connectedClusters G, clusterCost c S.1 * yFull S) =
        ∑ S ∈ Sset, clusterCost c S.1 * yFull S :=
      (Finset.sum_subset (Finset.subset_univ Sset) fun S _ hnot ↦ by simp [yFull, hnot]).symm
    rw [h1]
    exact Finset.sum_bij (fun S hS ↦ ⟨S, hS⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun b _ ↦ ⟨b.1, b.2, rfl⟩)
      (fun a ha ↦ by simp [yFull, ha])

/-- **Finite column-generation step progress**: any admissible column `S ∈ nodeClusters G node`
(found heuristically or exactly) with `reducedCost c γ S.1 < 0` is new to `Sset` and strictly
increases `Sset.card` within `(nodeClusters G node).card`. -/
theorem nodeCG_step_progress [LinearOrder V] {G : SimpleGraph V} {node : RFNode V}
    {Sset : Finset (connectedClusters G)} {c : V → V → ℝ} {γ : V → ℝ} {S : connectedClusters G}
    (hsub : Sset ⊆ nodeClusters G node) (hγ : IsDPFeasible G Sset c γ)
    (hS : S ∈ nodeClusters G node) (hneg : reducedCost c γ S.1 < 0) :
    S ∉ Sset ∧ insert S Sset ⊆ nodeClusters G node ∧
      (insert S Sset).card = Sset.card + 1 ∧ Sset.card + 1 ≤ (nodeClusters G node).card := by
  have hnot : S ∉ Sset := notMem_of_reducedCost_neg hγ hneg
  have hins : insert S Sset ⊆ nodeClusters G node := Finset.insert_subset_iff.2 ⟨hS, hsub⟩
  have hcard : (insert S Sset).card = Sset.card + 1 := Finset.card_insert_of_notMem hnot
  exact ⟨hnot, hins, hcard, hcard ▸ Finset.card_le_card hins⟩

/-- Initialization `{RFNode.root}` covers all connected partitions of `G`. -/
theorem coversConnectedPartitions_singleton_root (G : SimpleGraph V) :
    ∀ P : Finpartition (Finset.univ : Finset V), IsConnectedPartition G P →
      ∃ node ∈ ({RFNode.root} : Finset (RFNode V)), RespectsRFNode node P :=
  fun P _ ↦ ⟨RFNode.root, Finset.mem_singleton_self _, respectsRFNode_root P⟩

/-- Replacing `node` by `node.leftBranch i₁ i₂` and `node.rightBranch i₁ i₂` preserves coverage of
all connected partitions. -/
theorem coversConnectedPartitions_branch {G : SimpleGraph V} {openNodes : Finset (RFNode V)}
    (hcov : ∀ P, IsConnectedPartition G P → ∃ n ∈ openNodes, RespectsRFNode n P)
    (node : RFNode V) (i₁ i₂ : V) :
    ∀ P, IsConnectedPartition G P →
      ∃ n ∈ insert (node.leftBranch i₁ i₂) (insert (node.rightBranch i₁ i₂)
        (openNodes.erase node)), RespectsRFNode n P := fun P hP ↦ by
  obtain ⟨n, hn, hresp⟩ := hcov P hP
  by_cases hEq : n = node
  · subst hEq
    rcases respectsRFNode_leftBranch_or_rightBranch hresp i₁ i₂ with hl | hr
    · exact ⟨n.leftBranch i₁ i₂, Finset.mem_insert_self _ _, hl⟩
    · exact ⟨n.rightBranch i₁ i₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hr⟩
  · exact ⟨n, Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hEq, hn⟩)), hresp⟩

/-- Pruning an infeasible node preserves coverage of all connected partitions. -/
theorem coversConnectedPartitions_prune_infeasible {G : SimpleGraph V}
    {openNodes : Finset (RFNode V)}
    (hcov : ∀ P, IsConnectedPartition G P → ∃ n ∈ openNodes, RespectsRFNode n P)
    {node : RFNode V} (hinf : ¬∃ P, IsConnectedPartition G P ∧ RespectsRFNode node P) :
    ∀ P, IsConnectedPartition G P → ∃ n ∈ openNodes.erase node, RespectsRFNode n P := by
  intro P hP
  obtain ⟨n, hn, hresp⟩ := hcov P hP
  exact ⟨n, Finset.mem_erase.2 ⟨fun hEq ↦ hinf ⟨P, hP, hEq ▸ hresp⟩, hn⟩, hresp⟩

/-- **Branch-and-price global optimality soundness**: if `openNodes` covers all connected
partitions, `P_inc` is a connected incumbent, and every `node ∈ openNodes` has a valid lower bound
`LB node` with `gccpCost c P_inc ≤ LB node`, then `P_inc` is globally optimal for GCCP. -/
theorem branchAndPrice_global_optimality [LinearOrder V] {G : SimpleGraph V} {c : V → V → ℝ}
    {openNodes : Finset (RFNode V)} {LB : RFNode V → ℝ}
    {P_inc : Finpartition (Finset.univ : Finset V)} (hinc : IsConnectedPartition G P_inc)
    (hcov : ∀ P, IsConnectedPartition G P → ∃ node ∈ openNodes, RespectsRFNode node P)
    (hlb : ∀ node ∈ openNodes, ∀ P, IsConnectedPartition G P → RespectsRFNode node P →
      LB node ≤ gccpCost c P)
    (hprune : ∀ node ∈ openNodes, gccpCost c P_inc ≤ LB node) :
    IsOptimalGCCPPartition G c P_inc := by
  rw [isOptimalGCCPPartition_iff]
  refine ⟨hinc, fun Q hQ ↦ ?_⟩
  obtain ⟨node, hmem, hresp⟩ := hcov Q hQ
  exact (hprune node hmem).trans (hlb node hmem Q hQ hresp)

end NodeColumnGenerationAndPruning

section FarkasPricingClasses

/-- Symmetric one-step relation generated by `node.samePairs`. -/
def sameRel {V : Type*} (node : RFNode V) (u v : V) : Prop :=
  (u, v) ∈ node.samePairs ∨ (v, u) ∈ node.samePairs

/-- Definitional unfolding of `sameRel`. -/
theorem sameRel_def {V : Type*} (node : RFNode V) (u v : V) :
    sameRel node u v = ((u, v) ∈ node.samePairs ∨ (v, u) ∈ node.samePairs) := by rw [sameRel]

/-- Logical characterization of `sameRel`. -/
@[simp, grind =]
theorem sameRel_iff {V : Type*} (node : RFNode V) (u v : V) :
    sameRel node u v ↔ (u, v) ∈ node.samePairs ∨ (v, u) ∈ node.samePairs := by rw [sameRel_def]

private lemma mem_iff_of_eqvGen_sameRel {V : Type*} {node : RFNode V} {S : Finset V}
    (hS : RespectsRFCluster node S) {u v : V} (h : Relation.EqvGen (sameRel node) u v) :
    u ∈ S ↔ v ∈ S := by
  induction h with
  | rel x y hxy =>
    rcases (sameRel_iff node x y).1 hxy with hp | hp
    · exact hS.2 (x, y) hp
    · exact (hS.2 (y, x) hp).symm
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

variable {V : Type*} [Fintype V]

/-- Equivalence class of `u` under `Relation.EqvGen (sameRel node)`. -/
noncomputable def sameEqvClass (node : RFNode V) (u : V) : Finset V :=
  have := Classical.decPred fun v : V ↦ Relation.EqvGen (sameRel node) u v
  Finset.univ.filter fun v ↦ Relation.EqvGen (sameRel node) u v

/-- Membership in `sameEqvClass node u`. -/
@[simp, grind =]
theorem mem_sameEqvClass_iff (node : RFNode V) (u v : V) :
    v ∈ sameEqvClass node u ↔ Relation.EqvGen (sameRel node) u v := by simp [sameEqvClass]

private lemma self_mem_sameEqvClass (node : RFNode V) (u : V) : u ∈ sameEqvClass node u :=
  (mem_sameEqvClass_iff node u u).2 (Relation.EqvGen.refl u)

private lemma sameEqvClass_eq_iff (node : RFNode V) (u v : V) :
    sameEqvClass node u = sameEqvClass node v ↔ Relation.EqvGen (sameRel node) u v := by
  refine ⟨fun h ↦ ?_, fun huv ↦ ?_⟩
  · have hv := self_mem_sameEqvClass node v
    rwa [← h, mem_sameEqvClass_iff] at hv
  · ext w; simp only [mem_sameEqvClass_iff]
    exact ⟨fun huw ↦ Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ huv) huw,
      fun hvw ↦ Relation.EqvGen.trans _ _ _ huv hvw⟩

/-- Pool of all connected clusters of `G` having cardinality at most `2`. -/
noncomputable def singletonPairPool (G : SimpleGraph V) : Finset (connectedClusters G) :=
  Finset.univ.filter fun S : connectedClusters G ↦ S.1.card ≤ 2

/-- Membership in `singletonPairPool G`. -/
@[simp, grind =]
theorem mem_singletonPairPool_iff (G : SimpleGraph V) (S : connectedClusters G) :
    S ∈ singletonPairPool G ↔ S.1.card ≤ 2 := by simp [singletonPairPool]

end FarkasPricingClasses

section FarkasPricingAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Combinatorial compatibility of Ryan–Foster constraints at `node`. -/
def IsRFCompatible (node : RFNode V) : Prop :=
  ∃ P : Finpartition (Finset.univ : Finset V), RespectsRFNode node P

/-- Definitional unfolding of `IsRFCompatible`. -/
theorem isRFCompatible_def (node : RFNode V) :
    IsRFCompatible node = ∃ P : Finpartition (Finset.univ : Finset V), RespectsRFNode node P := by
  rw [IsRFCompatible]

/-- Logical characterization of `IsRFCompatible`. -/
@[simp, grind =]
theorem isRFCompatible_iff (node : RFNode V) :
    IsRFCompatible node ↔ ∃ P : Finpartition (Finset.univ : Finset V), RespectsRFNode node P := by
  rw [isRFCompatible_def]

/-- Partition of `Finset.univ` into the equivalence classes of
`Relation.EqvGen (sameRel node)`. -/
noncomputable def eqvClassPartition (node : RFNode V) : Finpartition (Finset.univ : Finset V) :=
  Finpartition.ofExistsUnique
    (Finset.univ.image (sameEqvClass node))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ ExistsUnique.intro (sameEqvClass node a)
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a), self_mem_sameEqvClass node a⟩
      (by
        rintro C ⟨hC, haC⟩
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hC
        exact (sameEqvClass_eq_iff node b a).2 ((mem_sameEqvClass_iff node b a).1 haC)))
    (fun hempty ↦ by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hempty
      exact Finset.notMem_empty a (ha ▸ self_mem_sameEqvClass node a))

/-- Parts of `eqvClassPartition node` are the equivalence classes `sameEqvClass node u`. -/
@[simp, grind =]
theorem mem_eqvClassPartition_parts_iff (node : RFNode V) (C : Finset V) :
    C ∈ (eqvClassPartition node).parts ↔ ∃ u : V, sameEqvClass node u = C := by
  simp only [eqvClassPartition, Finpartition.ofExistsUnique_parts, Finset.mem_image,
    Finset.mem_univ, true_and]

/-- Every partition `P` respecting `node` is coarser than `eqvClassPartition node`. -/
theorem exists_superset_of_respectsRFNode {node : RFNode V}
    {P : Finpartition (Finset.univ : Finset V)} (hP : RespectsRFNode node P)
    {C : Finset V} (hC : C ∈ (eqvClassPartition node).parts) :
    ∃ S ∈ P.parts, C ⊆ S := by
  obtain ⟨u, rfl⟩ := (mem_eqvClassPartition_parts_iff node C).1 hC
  obtain ⟨S, hS, huS⟩ := P.exists_mem (Finset.mem_univ u)
  exact ⟨S, hS, fun v hv ↦
    (mem_iff_of_eqvGen_sameRel (hP S hS) ((mem_sameEqvClass_iff node u v).1 hv)).1 huS⟩

/-- `eqvClassPartition node` respects `node` iff no `diffPairs` constraint links two
`sameRel`-equivalent vertices. -/
theorem respectsRFNode_eqvClassPartition_iff (node : RFNode V) :
    RespectsRFNode node (eqvClassPartition node) ↔
      ∀ p ∈ node.diffPairs, ¬Relation.EqvGen (sameRel node) p.1 p.2 := by
  constructor
  · intro h p hp heqv
    have hmem : sameEqvClass node p.1 ∈ (eqvClassPartition node).parts :=
      (mem_eqvClassPartition_parts_iff node _).2 ⟨p.1, rfl⟩
    exact (h _ hmem).1 p hp ⟨self_mem_sameEqvClass node p.1,
      (mem_sameEqvClass_iff node p.1 p.2).2 heqv⟩
  · intro hno C hC
    obtain ⟨u, rfl⟩ := (mem_eqvClassPartition_parts_iff node C).1 hC
    rw [respectsRFCluster_iff]
    refine ⟨fun p hp ⟨hp1, hp2⟩ ↦ hno p hp (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ ((mem_sameEqvClass_iff node u p.1).1 hp1))
      ((mem_sameEqvClass_iff node u p.2).1 hp2)), fun p hp ↦ ?_⟩
    have hrel := Relation.EqvGen.rel _ _ ((sameRel_iff node p.1 p.2).2 (Or.inl hp))
    simp only [mem_sameEqvClass_iff]
    exact ⟨fun h1 ↦ Relation.EqvGen.trans _ _ _ h1 hrel,
      fun h2 ↦ Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.symm _ _ hrel)⟩

/-- **Compatibility Theorem**: `node` is Ryan–Foster compatible iff no `diffPairs` constraint
links two `sameRel`-equivalent vertices. -/
theorem isRFCompatible_iff_eqvGen (node : RFNode V) :
    IsRFCompatible node ↔ ∀ p ∈ node.diffPairs, ¬Relation.EqvGen (sameRel node) p.1 p.2 := by
  refine ⟨fun ⟨P, hP⟩ p hp heqv ↦ ?_, fun hno ↦
    ⟨eqvClassPartition node, (respectsRFNode_eqvClassPartition_iff node).2 hno⟩⟩
  obtain ⟨S, hS, hp1⟩ := P.exists_mem (Finset.mem_univ p.1)
  exact (hP S hS).1 p hp ⟨hp1, (mem_iff_of_eqvGen_sameRel (hP S hS) heqv).1 hp1⟩

/-- Whenever `node` is compatible, `eqvClassPartition node` respects `node`. -/
theorem respectsRFNode_eqvClassPartition_of_isRFCompatible {node : RFNode V}
    (hcomp : IsRFCompatible node) :
    RespectsRFNode node (eqvClassPartition node) :=
  (respectsRFNode_eqvClassPartition_iff node).2 ((isRFCompatible_iff_eqvGen node).1 hcomp)

/-- Compatible Ryan–Foster node on `Fin 3` merging `(0, 1)` and `(1, 2)` with `diffPairs = ∅`. -/
def farkasCounterexampleNode : RFNode (Fin 3) := ⟨{(0, 1), (1, 2)}, ∅⟩

/-- **Section 5.3 Counterexample on `Fin 3`**: on `G = ⊤`, `farkasCounterexampleNode` is
compatible (admitting `⊤` as a connected `node`-respecting partition) and `singletonPairPool ⊤`
contains all singletons and pairs, yet `singletonPairPool ⊤ ∩ nodeClusters ⊤ node = ∅` (making the
node-filtered master LP infeasible) and even unfiltered `singletonPairPool ⊤` admits no feasible
`y` satisfying `pairWeight = 1` on `(0, 1)` and `(1, 2)`. -/
theorem farkas_singleton_pairs_fin3_counterexample :
    let G := (⊤ : SimpleGraph (Fin 3))
    let node := farkasCounterexampleNode
    let spPool := singletonPairPool G
    (IsRFCompatible node ∧
      IsConnectedPartition G (⊤ : Finpartition (Finset.univ : Finset (Fin 3))) ∧
      RespectsRFNode node (⊤ : Finpartition (Finset.univ : Finset (Fin 3)))) ∧
    ((∀ i : Fin 3, ⟨{i}, singleton_mem_connectedClusters G i⟩ ∈ spPool) ∧
      ∀ i j : Fin 3, ⟨{i, j}, (mem_connectedClusters_top_iff {i, j}).2
        ⟨i, Finset.mem_insert_self i {j}⟩⟩ ∈ spPool) ∧
    (spPool ∩ nodeClusters G node = ∅ ∧
      ¬∃ y : ↥(spPool ∩ nodeClusters G node) → ℝ,
        IsRelaxedMPFeasible G (spPool ∩ nodeClusters G node) y) ∧
    ¬∃ y : spPool → ℝ, IsRelaxedMPFeasible G spPool y ∧
      pairWeight spPool y 0 1 = 1 ∧ pairWeight spPool y 1 2 = 1 := by
  dsimp only
  have htop_resp : RespectsRFNode farkasCounterexampleNode
      (⊤ : Finpartition (Finset.univ : Finset (Fin 3))) := fun S hS ↦ by
    have hSu : S = Finset.univ :=
      Finset.mem_singleton.1 (Finpartition.parts_top_subset Finset.univ hS)
    subst hSu; simp [farkasCounterexampleNode, RespectsRFCluster]
  have hempty : singletonPairPool (⊤ : SimpleGraph (Fin 3)) ∩
      nodeClusters ⊤ farkasCounterexampleNode = ∅ := by
    ext S
    simp only [Finset.mem_inter, mem_singletonPairPool_iff, mem_nodeClusters_iff,
      Finset.notMem_empty, iff_false, not_and]
    intro hle hresp
    obtain ⟨v, hv⟩ := nonempty_of_mem_connectedClusters S.2
    have h01 := hresp.2 (0, 1) (by simp [farkasCounterexampleNode])
    have h12 := hresp.2 (1, 2) (by simp [farkasCounterexampleNode])
    have hall : S.1 = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]; fin_cases v <;> fin_cases x <;> tauto
    rw [hall] at hle; norm_num at hle
  refine ⟨⟨⟨⊤, htop_resp⟩, isConnectedPartition_top _, htop_resp⟩,
    ⟨fun i ↦ by simp, fun i j ↦ (mem_singletonPairPool_iff _ _).2 Finset.card_le_two⟩,
    ⟨hempty, ?_⟩, ?_⟩
  · rintro ⟨y, hy⟩
    have hsum := ((isRelaxedMPFeasible_iff (⊤ : SimpleGraph (Fin 3)) _ y).1 hy).1 0
    have hz : (∑ S : ↥(singletonPairPool (⊤ : SimpleGraph (Fin 3)) ∩
        nodeClusters ⊤ farkasCounterexampleNode) with (0 : Fin 3) ∈ S.1.1, y S) = 0 :=
      Finset.sum_eq_zero fun S _ ↦ False.elim (Finset.notMem_empty S.1 (hempty ▸ S.2))
    linarith
  · rintro ⟨y, hy, hpw01, hpw12⟩
    have hy' := (isRelaxedMPFeasible_iff (⊤ : SimpleGraph (Fin 3)) _ y).1 hy
    have hne0 : (∑ S : singletonPairPool (⊤ : SimpleGraph (Fin 3)) with (0 : Fin 3) ∈ S.1.1,
        y S) ≠ 0 := by rw [hy'.1 0]; norm_num
    obtain ⟨S, hSmem, hyS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    have h0S : (0 : Fin 3) ∈ S.1.1 := (Finset.mem_filter.1 hSmem).2
    have hpos : 0 < y S := lt_of_le_of_ne (hy'.2 S) (Ne.symm hyS)
    have h1S : (1 : Fin 3) ∈ S.1.1 := ((pairWeight_eq_one_iff hy 0 1).1 hpw01 S hpos).1 h0S
    have h2S : (2 : Fin 3) ∈ S.1.1 := ((pairWeight_eq_one_iff hy 1 2).1 hpw12 S hpos).1 h1S
    have hall : S.1.1 = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]; fin_cases x <;> assumption
    have hcard : S.1.1.card ≤ 2 := (mem_singletonPairPool_iff _ S.1).1 S.2
    rw [hall] at hcard; norm_num at hcard

/-- **Sharp Repair 1 (Partition form)**: `node` admits a `node`-respecting partition into parts of
size at most `2` iff `node` is compatible and every `sameRel` equivalence class has size `≤ 2`. -/
theorem exists_respectsRFNode_card_le_two_iff (node : RFNode V) :
    (∃ P : Finpartition (Finset.univ : Finset V),
        RespectsRFNode node P ∧ ∀ S ∈ P.parts, S.card ≤ 2) ↔
      IsRFCompatible node ∧ ∀ C ∈ (eqvClassPartition node).parts, C.card ≤ 2 := by
  refine ⟨fun ⟨P, hP, hcard⟩ ↦ ⟨⟨P, hP⟩, fun C hC ↦ ?_⟩, fun ⟨hcomp, hcard⟩ ↦
    ⟨eqvClassPartition node, respectsRFNode_eqvClassPartition_of_isRFCompatible hcomp, hcard⟩⟩
  obtain ⟨S, hS, hCS⟩ := exists_superset_of_respectsRFNode hP hC
  exact (Finset.card_le_card hCS).trans (hcard S hS)

/-- **Sharp Repair 1 (Master LP form)**: singletons and pairs on `⊤` make the node-filtered
restricted master LP feasible at `node` iff `node` is compatible and every `sameRel` equivalence
class has cardinality at most `2`. -/
theorem singletonPairs_feasible_iff_eqvClass_card_le_two (node : RFNode V) :
    (∃ y : ↥(singletonPairPool (⊤ : SimpleGraph V) ∩ nodeClusters ⊤ node) → ℝ,
        IsRelaxedMPFeasible ⊤ (singletonPairPool ⊤ ∩ nodeClusters ⊤ node) y) ↔
      IsRFCompatible node ∧ ∀ C ∈ (eqvClassPartition node).parts, C.card ≤ 2 := by
  constructor
  · rintro ⟨y, hy⟩
    have hy' := (isRelaxedMPFeasible_iff (⊤ : SimpleGraph V) _ y).1 hy
    have hcover : ∀ u : V, ∃ S : ↥(singletonPairPool (⊤ : SimpleGraph V) ∩ nodeClusters ⊤ node),
        u ∈ S.1.1 := fun u ↦ by
      have hne0 : (∑ S : ↥(singletonPairPool (⊤ : SimpleGraph V) ∩ nodeClusters ⊤ node) with
          u ∈ S.1.1, y S) ≠ 0 := by rw [hy'.1 u]; norm_num
      obtain ⟨S, hS, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
      exact ⟨S, (Finset.mem_filter.1 hS).2⟩
    refine ⟨(isRFCompatible_iff_eqvGen node).2 fun p hp heqv ↦ ?_, fun C hC ↦ ?_⟩
    · obtain ⟨S, hp1⟩ := hcover p.1
      have hresp := (mem_nodeClusters_iff ⊤ node S.1).1 (Finset.mem_inter.1 S.2).2
      exact hresp.1 p hp ⟨hp1, (mem_iff_of_eqvGen_sameRel hresp heqv).1 hp1⟩
    · obtain ⟨u, rfl⟩ := (mem_eqvClassPartition_parts_iff node C).1 hC
      obtain ⟨S, huS⟩ := hcover u
      have hresp := (mem_nodeClusters_iff ⊤ node S.1).1 (Finset.mem_inter.1 S.2).2
      have hsub : sameEqvClass node u ⊆ S.1.1 := fun v hv ↦
        (mem_iff_of_eqvGen_sameRel hresp ((mem_sameEqvClass_iff node u v).1 hv)).1 huS
      exact (Finset.card_le_card hsub).trans
        ((mem_singletonPairPool_iff ⊤ S.1).1 (Finset.mem_inter.1 S.2).1)
  · rintro ⟨hcomp, hcard⟩
    have hresp := respectsRFNode_eqvClassPartition_of_isRFCompatible hcomp
    have htop := isConnectedPartition_top (eqvClassPartition node)
    exact ⟨_, partition_pool_isRelaxedMPFeasible htop fun T hT ↦
      Finset.mem_inter.2 ⟨(mem_singletonPairPool_iff ⊤ _).2 (hcard T hT),
        (mem_nodeClusters_iff ⊤ node _).2 (hresp T hT)⟩⟩

/-- Pool of `sameRel` equivalence-class columns on `⊤` associated with `node`. -/
noncomputable def eqvClassPool (node : RFNode V) :
    Finset (connectedClusters (⊤ : SimpleGraph V)) :=
  Finset.univ.filter fun S : connectedClusters (⊤ : SimpleGraph V) ↦
    S.1 ∈ (eqvClassPartition node).parts

/-- Membership in `eqvClassPool node`. -/
@[simp, grind =]
theorem mem_eqvClassPool_iff (node : RFNode V) (S : connectedClusters (⊤ : SimpleGraph V)) :
    S ∈ eqvClassPool node ↔ S.1 ∈ (eqvClassPartition node).parts := by simp [eqvClassPool]

/-- **Sharp Repair 2 (Equivalence-class columns)**: for any compatible `node` and any column pool
`Sset` on `⊤` containing `eqvClassPool node`, both `Sset ∩ nodeClusters ⊤ node` and `Sset` admit
feasible `(Relaxed MP)` solutions. -/
theorem eqvClassPool_feasible_of_compatible {node : RFNode V} (hcomp : IsRFCompatible node)
    {Sset : Finset (connectedClusters (⊤ : SimpleGraph V))} (hpool : eqvClassPool node ⊆ Sset) :
    (∃ y : ↥(Sset ∩ nodeClusters ⊤ node) → ℝ,
        IsRelaxedMPFeasible ⊤ (Sset ∩ nodeClusters ⊤ node) y) ∧
      ∃ y : Sset → ℝ, IsRelaxedMPFeasible ⊤ Sset y := by
  have hresp := respectsRFNode_eqvClassPartition_of_isRFCompatible hcomp
  have hy := partition_pool_isRelaxedMPFeasible
    (Sset := Sset ∩ nodeClusters ⊤ node) (isConnectedPartition_top (eqvClassPartition node))
    fun T hT ↦ Finset.mem_inter.2 ⟨hpool ((mem_eqvClassPool_iff node _).2 hT),
      (mem_nodeClusters_iff ⊤ node _).2 (hresp T hT)⟩
  exact ⟨⟨_, hy⟩, ⟨_, isRelaxedMPFeasible_extendPoolMP Finset.inter_subset_left hy⟩⟩

/-- Big-`M` penalized partition cost adding `M` for every disconnected part of `P` in `G`. -/
noncomputable def penalizedGCCPCost [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ) (M : ℝ)
    (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  by
    classical
    exact gccpCost c P + ∑ S ∈ P.parts, if (G.induce (S : Set V)).Connected then 0 else M

/-- Definitional unfolding of `penalizedGCCPCost`. -/
theorem penalizedGCCPCost_def [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ) (M : ℝ)
    (P : Finpartition (Finset.univ : Finset V))
    [hdec : DecidablePred fun S : Finset V ↦ (G.induce (S : Set V)).Connected] :
    penalizedGCCPCost G c M P =
      gccpCost c P +
        ∑ S ∈ P.parts, @ite ℝ ((G.induce (S : Set V)).Connected) (hdec S) 0 M := by
  classical
  rw [penalizedGCCPCost]; congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : (G.induce (S : Set V)).Connected <;> simp [hS]

/-- On every connected partition `P` of `G`, `penalizedGCCPCost G c M P = gccpCost c P`. -/
theorem penalizedGCCPCost_eq_gccpCost_of_connected [LinearOrder V] {G : SimpleGraph V}
    (c : V → V → ℝ) (M : ℝ) {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsConnectedPartition G P) :
    penalizedGCCPCost G c M P = gccpCost c P := by
  classical
  rw [penalizedGCCPCost_def]
  have hz : (∑ S ∈ P.parts, if (G.induce (S : Set V)).Connected then (0 : ℝ) else M) = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by simp [(isConnectedPartition_iff G P).1 hP S hS]
  linarith

private lemma neg_sum_abs_le_gccpCost [LinearOrder V] (c : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) :
    -(∑ i : V, ∑ j : V with i < j, |c i j|) ≤ gccpCost c P := by
  have hpart : ∀ S ∈ P.parts, -(∑ i ∈ S, ∑ j : V with i < j, |c i j|) ≤ clusterCost c S := by
    intro S _
    rw [clusterCost_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : -(∑ j ∈ S with i < j, |c i j|) ≤ ∑ j ∈ S with i < j, c i j := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun j _ ↦ neg_abs_le (c i j)
    have h2 : (∑ j ∈ S with i < j, |c i j|) ≤ ∑ j : V with i < j, |c i j| :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ j, (Finset.mem_filter.1 hj).2⟩)
        (fun j _ _ ↦ abs_nonneg (c i j))
    linarith
  have hsum_eq : (∑ S ∈ P.parts, ∑ i ∈ S, ∑ j : V with i < j, |c i j|) =
      ∑ i : V, ∑ j : V with i < j, |c i j| := by
    let f : V → ℝ := fun i ↦ ∑ j : V with i < j, |c i j|
    change (∑ S ∈ P.parts, ∑ i ∈ S, f i) = ∑ i : V, f i
    calc
      (∑ S ∈ P.parts, ∑ i ∈ S, f i) = ∑ S ∈ P.parts, ∑ i : V, if i ∈ S then f i else 0 :=
        Finset.sum_congr rfl fun S _ ↦ by
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i; simp
      _ = ∑ i : V, ∑ S ∈ P.parts, if i ∈ S then f i else 0 := Finset.sum_comm
      _ = ∑ i : V, f i := Finset.sum_congr rfl fun i _ ↦ by
          obtain ⟨T, hT, hiT⟩ := P.exists_mem (Finset.mem_univ i)
          rw [Finset.sum_eq_single T]
          · simp [hiT]
          · intro S hS hne
            have hnot : i ∉ S := fun hiS ↦ hne (P.eq_of_mem_parts hS hT hiS hiT)
            simp [hnot]
          · intro hnot; exact absurd hT hnot
  rw [gccpCost_def, ← hsum_eq, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum hpart

/-- **Big-`M` penalty soundness**: if `M > ∑_{i < j} |c i j|` and `P` is not a connected partition
of `G`, then `0 = gccpCost c ⊥ < penalizedGCCPCost G c M P`. -/
theorem penalizedGCCPCost_gt_zero_of_not_connected [LinearOrder V] {G : SimpleGraph V}
    {c : V → V → ℝ} {M : ℝ} (hM : (∑ i : V, ∑ j : V with i < j, |c i j|) < M)
    {P : Finpartition (Finset.univ : Finset V)} (hnot : ¬IsConnectedPartition G P) :
    0 < penalizedGCCPCost G c M P := by
  classical
  rw [isConnectedPartition_iff] at hnot; push Not at hnot
  obtain ⟨S₀, hS₀, hdis⟩ := hnot
  have hM_pos : 0 < M := lt_of_le_of_lt
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (c i j)) hM
  have hpen : M ≤ ∑ S ∈ P.parts, if (G.induce (S : Set V)).Connected then 0 else M :=
    calc M = if (G.induce (S₀ : Set V)).Connected then (0 : ℝ) else M := by simp [hdis]
      _ ≤ ∑ S ∈ P.parts, if (G.induce (S : Set V)).Connected then (0 : ℝ) else M :=
        Finset.single_le_sum
          (f := fun S : Finset V ↦ if (G.induce (S : Set V)).Connected then (0 : ℝ) else M)
          (fun S _ ↦ by split_ifs <;> linarith) hS₀
  rw [penalizedGCCPCost_def]
  linarith [neg_sum_abs_le_gccpCost c P]

/-- Every disconnected partition has strictly larger `penalizedGCCPCost` than any optimal
connected GCCP partition `P_opt` whenever `M > ∑_{i < j} |c i j|`. -/
theorem penalizedGCCPCost_strict_suboptimal_of_not_connected [LinearOrder V] {G : SimpleGraph V}
    {c : V → V → ℝ} {M : ℝ} (hM : (∑ i : V, ∑ j : V with i < j, |c i j|) < M)
    {P_opt P : Finpartition (Finset.univ : Finset V)} (hopt : IsOptimalGCCPPartition G c P_opt)
    (hnot : ¬IsConnectedPartition G P) :
    penalizedGCCPCost G c M P_opt ≤ 0 ∧ 0 < penalizedGCCPCost G c M P := by
  have heq := penalizedGCCPCost_eq_gccpCost_of_connected c M hopt.isConnectedPartition
  have hle0 : gccpCost c P_opt ≤ 0 := by
    simpa only [gccpCost_bot] using hopt.le_gccpCost (isConnectedPartition_bot G)
  exact ⟨heq ▸ hle0, penalizedGCCPCost_gt_zero_of_not_connected hM hnot⟩

end FarkasPricingAnalysis

end Papers.arxiv_2104_05454

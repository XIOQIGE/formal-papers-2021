/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javiera Barrera, Eduardo Moreno, Gonzalo
   Muñoz, Pablo Romero, "Exact reliability optimization for series-parallel graphs using convex
   envelopes", arXiv:2107.13333, https://arxiv.org/abs/2107.13333, DOI:
   https://doi.org/10.1002/net.22089. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.IntegerLShaped
public import Papers.arxiv_2107_13333.Envelopes
public import Papers.arxiv_2107_13333.SeriesParallel

/-!
# Exact MINLP, Mixed-Integer Convex Relaxation, and Combinatorial Benders Cuts

Formalization of Sections 3.1 (``, lines 188–226), 3.3 (``,
lines 299–331), and 3.5.1 (`` and Remark 1, lines 398–432) of
Barrera, Moreno, Muñoz, and Romero (2022), *Exact reliability optimization for series-parallel
graphs using convex envelopes* (*Networks* 80:235–248, 2022, `arXiv:2107.13333`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Exact nonconvex MINLP & MIQCP formulation (``, eqs. `\eqref{eq:mainmodel}`)**:
  `LinearSideConstraints`, `selectedEdgeProb`, `trueSelectionReliability`,
  `trueSelectionReliability_eq_allTerminalReliability`, `ExactMINLPFeasible`,
  `ExactMINLPFeasible.eq_spRelY`, `ExactMINLPFeasible.eq_spRelOmega`,
  `ExactMINLPFeasible.eq_spRelCumOmega`, `ExactMINLPFeasible.objective_eq`,
  `exactMINLPFeasible_canonical`, and MIQCP equivalence `ExactMINLPFeasible.series_quadratic_eq` /
  `series_quadratic_iff_f3`.
* **Mixed-integer convex relaxation (``, eqs. `\eqref{eq:convexrelax}`)**:
  `ConvexRelaxBounds`, `canonicalBounds`, `canonicalBounds_valid`, `ConvexRelaxFeasible`,
  `ExactMINLPFeasible.toConvexRelax`, continuous fiber convexity
  `convex_fiber_convexRelaxFeasible`, active-envelope attainment
  `ConvexRelaxFeasible.le_relaxActiveObj` (redundancy of lower convex envelopes), and
  relaxation upper-bound theorem `trueSelectionReliability_le_relaxActiveObj`.
* **Combinatorial Benders cuts & Remark 1 (``, eqs. (7), (8), (9))**:
  `bendersCutBasic`, `bendersCutUpper`, `bendersCutLower`, cut dominance
  `bendersCutUpper_le_bendersCutBasic`, validity theorems
  `trueSelectionReliability_le_bendersCutBasic`,
  `trueSelectionReliability_le_bendersCutUpper`, `bendersCutLower_le_trueSelectionReliability`,
  intermediate-variable monotone cuts `spRelY_le_bendersCutUpper` /
  `spRelOmega_le_bendersCutUpper` /
  `spRelCumOmega_le_bendersCutUpper`, and Remark 1 global optimality theorems
  `remark1_exact_reliability_of_cut` and `remark1_global_optimality`.
* **Concrete intended-domain joint non-vacuity witness**:
  `exists_reliabilityOptimization_joint_witness`.

## Source correspondence

* Section 3.1 (``, eqs. `\eqref{eq:mainmodel}`, lines 188–226):
  `LinearSideConstraints`, `selectedEdgeProb`, `trueSelectionReliability`, `ExactMINLPFeasible`,
  `ExactMINLPFeasible.objective_eq`, `exactMINLPFeasible_canonical`, `series_quadratic_iff_f3`.
* Section 3.3 (``, eqs. `\eqref{eq:convexrelax}`, lines 299–331):
  `ConvexRelaxBounds`, `canonicalBounds`, `ConvexRelaxFeasible`,
  `convex_fiber_convexRelaxFeasible`, `ConvexRelaxFeasible.le_relaxActiveObj`,
  `trueSelectionReliability_le_relaxActiveObj`.
* Section 3.5.1 (``, eqs. (7), (8) `\eqref{eq:CombinatorialCut}`,
  (9) `\eqref{eq:CombinatorialCutLB}`, and Remark 1, lines 398–432): `bendersCutBasic`,
  `bendersCutUpper`, `bendersCutLower`, `trueSelectionReliability_le_bendersCutUpper`,
  `bendersCutLower_le_trueSelectionReliability`, `remark1_exact_reliability_of_cut`,
  `remark1_global_optimality`.

## Formalization Notes

None in the sections formalized in this module (see
[README.md#formalization-notes](../../README.md#formalization-notes) for Equations (2)
and (6) in [Envelopes.lean](Envelopes.lean)).
-/

@[expose] public section

namespace Papers.arxiv_2107_13333

open Convex Optimization

/-! ### 1. Exact Nonconvex MINLP & MIQCP Formulation (``, Section 3.1) -/

section ExactMINLP

/-- Linear side constraints $A X \le b$ (`\eqref{eq:sideConstraints}`, line 199) on binary edge
selection vectors $X \in \{0, 1\}^m$. -/
structure LinearSideConstraints (k m : ℕ) where
  /-- Constraint coefficient matrix `A`. -/
  A : Matrix (Fin k) (Fin m) ℝ
  /-- Right-hand side vector `b`. -/
  b : Fin k → ℝ

/-- Feasibility of `X : Fin m → ℝ` with respect to linear side constraints `A X ≤ b`. -/
def LinearSideConstraints.Satisfies {k m : ℕ} (sc : LinearSideConstraints k m)
    (X : Fin m → ℝ) : Prop :=
  ∀ c : Fin k, ∑ e : Fin m, sc.A c e * X e ≤ sc.b c

/-- Effective edge reliability vector `(p₁ X₁, ..., p_m X_m)` (`\eqref{eq1:original}`, line 195),
setting unselected edges (`X_e = 0`) to reliability `0`. -/
def selectedEdgeProb {m : ℕ} (p X : Fin m → ℝ) (e : Fin m) : ℝ :=
  p e * X e

@[simp, grind =]
theorem selectedEdgeProb_apply {m : ℕ} (p X : Fin m → ℝ) (e : Fin m) :
    selectedEdgeProb p X e = p e * X e := rfl

theorem selectedEdgeProb_mem_Icc {m : ℕ} {p X : Fin m → ℝ}
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) (hX : IsBinaryVec X) (e : Fin m) :
    selectedEdgeProb p X e ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hX e with h0 | h1
  · simp [selectedEdgeProb, h0]
  · simpa [selectedEdgeProb, h1] using hp e

theorem selectedEdgeProb_mono {m : ℕ} {p X₁ X₂ : Fin m → ℝ}
    (hp : ∀ e, 0 ≤ p e) (hle : X₁ ≤ X₂) (e : Fin m) :
    selectedEdgeProb p X₁ e ≤ selectedEdgeProb p X₂ e :=
  mul_le_mul_of_nonneg_left (hle e) (hp e)

/-- True subgraph reliability $\mathcal{R}(p_1 X_1, \dots, p_{|E|} X_{|E|})$ evaluated along the
series-parallel construction sequence `seq` (`\eqref{eq:original_start}`, line 198). -/
noncomputable def trueSelectionReliability {m : ℕ} (seq : SeriesParallelSeq m)
    (p X : Fin m → ℝ) : ℝ :=
  algComputeReliability seq (selectedEdgeProb p X)

/-- Bridge to multigraph all-terminal reliability: for any multigraph `G` isomorphic to
`seq.rootBlock.tt.graph`, `trueSelectionReliability seq p X` equals `G.allTerminalReliability`
under the effective link reliabilities `p_e X_e`. -/
theorem trueSelectionReliability_eq_allTerminalReliability {α β : Type*} {m : ℕ}
    {seq : SeriesParallelSeq m} {G : Graph α β} [Fintype G.edgeSet]
    (hG : G.Iso seq.rootBlock.tt.graph) {p X : Fin m → ℝ}
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) (hX : IsBinaryVec X) :
    G.allTerminalReliability (fun e ↦
        seq.rootEdgeProb (selectedEdgeProb p X) (hG.edgeEquiv e)) =
      trueSelectionReliability seq p X :=
  IsSeriesParallelWith.allTerminalReliability_eq hG (selectedEdgeProb_mem_Icc hp hX)

theorem trueSelectionReliability_mem_Icc {m : ℕ} (seq : SeriesParallelSeq m)
    {p X : Fin m → ℝ} (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) (hX : IsBinaryVec X) :
    trueSelectionReliability seq p X ∈ Set.Icc (0 : ℝ) 1 :=
  algComputeReliability_mem_Icc seq (selectedEdgeProb_mem_Icc hp hX)

theorem trueSelectionReliability_mono {m : ℕ} (seq : SeriesParallelSeq m)
    {p X₁ X₂ : Fin m → ℝ} (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1)
    (hX₁ : IsBinaryVec X₁) (hX₂ : IsBinaryVec X₂) (hle : X₁ ≤ X₂) :
    trueSelectionReliability seq p X₁ ≤ trueSelectionReliability seq p X₂ :=
  algComputeReliability_mono seq
    (fun e ↦ (selectedEdgeProb_mem_Icc hp hX₁ e).1)
    (fun e ↦ (selectedEdgeProb_mem_Icc hp hX₂ e).2)
    (selectedEdgeProb_mono (fun e ↦ (hp e).1) hle)

/-- Feasibility predicate for the lifted nonconvex MINLP `\eqref{eq:mainmodel}`
(eqs. `\eqref{eq:sideConstraints}`–`\eqref{eq:original_finish}`, lines 208–220). -/
structure ExactMINLPFeasible {k m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ)
    (sc : LinearSideConstraints k m) (X : Fin m → ℝ) (Y Ω ΩBar : ℕ → ℝ) (R : ℝ) : Prop where
  /-- Binary edge variables `X_i ∈ {0, 1}` (`\eqref{eq:original_finish}`). -/
  binary_X : IsBinaryVec X
  /-- Linear side constraints `A X ≤ b` (`\eqref{eq:sideConstraints}`). -/
  side_constraints : sc.Satisfies X
  /-- Base edge reliability equations `Y_i = p_i X_i` (`\eqref{eq1:original}`). -/
  base_Y : ∀ (i : ℕ) (hi : i < m), Y i = p ⟨i, hi⟩ * X ⟨i, hi⟩
  /-- Base correction factors `Ω_i = 1` (`\eqref{eq1:original2}`). -/
  base_Ω : ∀ i < m, Ω i = 1
  /-- Parallel step reliability `Y_{m+i} = 1 - (1 - Y_j)(1 - Y_k)` (`\eqref{eq1:parallel}`). -/
  step_parallel_Y : ∀ i < m - 1, (seq.steps i).op = .parallel →
    Y (m + i) = f2 (Y (seq.steps i).leftIdx, Y (seq.steps i).rightIdx)
  /-- Parallel step correction factor `Ω_{m+i} = 1` (`\eqref{eq1:parallel2}`). -/
  step_parallel_Ω : ∀ i < m - 1, (seq.steps i).op = .parallel → Ω (m + i) = 1
  /-- Series step reliability `Y_{m+i} = f₃(Y_j, Y_k)` (`\eqref{eq1:series}`). -/
  step_series_Y : ∀ i < m - 1, (seq.steps i).op = .series →
    Y (m + i) = f3 (Y (seq.steps i).leftIdx, Y (seq.steps i).rightIdx)
  /-- Series step correction factor `Ω_{m+i} = 1 - (1 - Y_j)(1 - Y_k)` (`\eqref{eq1:series2}`). -/
  step_series_Ω : ∀ i < m - 1, (seq.steps i).op = .series →
    Ω (m + i) = f2 (Y (seq.steps i).leftIdx, Y (seq.steps i).rightIdx)
  /-- Initial cumulative correction factor `\bar{Ω}_0 = Ω_0` (`\eqref{eq1:cumulative}`). -/
  cum_Ω_zero : ΩBar 0 = Ω 0
  /-- Cumulative correction product `\bar{Ω}_r = \bar{Ω}_{r-1} · Ω_r`
  (`\eqref{eq1:cumulative2}`). -/
  cum_Ω_succ : ∀ r, 1 ≤ r → r < 2 * m - 1 → ΩBar r = ΩBar (r - 1) * Ω r
  /-- Objective equation `R = Y_{2m-2} · \bar{Ω}_{2m-2}` (`\eqref{eq1:objetive}`). -/
  objective_def : R = Y (2 * m - 2) * ΩBar (2 * m - 2)
  /-- Unit-interval bounds `Y_r, Ω_r, \bar{Ω}_r ∈ [0, 1]` (line 218). -/
  bounds_Icc : ∀ r < 2 * m - 1,
    Y r ∈ Set.Icc (0 : ℝ) 1 ∧ Ω r ∈ Set.Icc (0 : ℝ) 1 ∧ ΩBar r ∈ Set.Icc (0 : ℝ) 1

private lemma spRel_tree_ind {m : ℕ} (seq : SeriesParallelSeq m) (P : ℕ → Prop)
    (hbase : ∀ r < m, P r)
    (hstep : ∀ i, i < m - 1 →
      P (seq.steps i).leftIdx → P (seq.steps i).rightIdx → P (m + i)) :
    ∀ r < 2 * m - 1, P r := by
  intro r hr
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hlt : r < m
    · exact hbase r hlt
    · have hi : r - m < m - 1 := by omega
      have heq : r = m + (r - m) := by omega
      have hl : (seq.steps (r - m)).leftIdx < r := by have := leftIdx_lt_add seq hi; omega
      have hr' : (seq.steps (r - m)).rightIdx < r := by have := rightIdx_lt_add seq hi; omega
      rw [heq]
      exact hstep (r - m) hi (ih _ hl (by omega)) (ih _ hr' (by omega))

/-- Every feasible point of `\eqref{eq:mainmodel}` uniquely determines `Y_r = spRelY seq (p * X) r`
for all `r < 2m - 1`. -/
theorem ExactMINLPFeasible.eq_spRelY {k m : ℕ} {seq : SeriesParallelSeq m} {p : Fin m → ℝ}
    {sc : LinearSideConstraints k m} {X : Fin m → ℝ} {Y Ω ΩBar : ℕ → ℝ} {R : ℝ}
    (h : ExactMINLPFeasible seq p sc X Y Ω ΩBar R) (r : ℕ) (hr : r < 2 * m - 1) :
    Y r = spRelY seq (selectedEdgeProb p X) r := by
  refine spRel_tree_ind seq (fun r ↦ Y r = spRelY seq (selectedEdgeProb p X) r)
    (fun r hlt ↦ by rw [h.base_Y r hlt, spRelY_base seq _ hlt, selectedEdgeProb_apply])
    (fun i hi ihl ihr ↦ ?_) r hr
  cases hop : (seq.steps i).op
  · rw [h.step_parallel_Y i hi hop, spRelY_step_parallel seq _ hi hop,
      ihl, ihr, f2_eq_parallelReductionProb]
  · rw [h.step_series_Y i hi hop, spRelY_step_series seq _ hi hop,
      ihl, ihr, f3_eq_seriesReductionProb]

/-- Every feasible point of `\eqref{eq:mainmodel}` uniquely determines
`Ω_r = spRelOmega seq (p * X) r` for all `r < 2m - 1`. -/
theorem ExactMINLPFeasible.eq_spRelOmega {k m : ℕ} {seq : SeriesParallelSeq m} {p : Fin m → ℝ}
    {sc : LinearSideConstraints k m} {X : Fin m → ℝ} {Y Ω ΩBar : ℕ → ℝ} {R : ℝ}
    (h : ExactMINLPFeasible seq p sc X Y Ω ΩBar R) (r : ℕ) (hr : r < 2 * m - 1) :
    Ω r = spRelOmega seq (selectedEdgeProb p X) r := by
  by_cases hlt : r < m
  · rw [h.base_Ω r hlt, spRelOmega_base seq _ hlt]
  · have hi : r - m < m - 1 := by omega
    have heq : r = m + (r - m) := by omega
    have hl : (seq.steps (r - m)).leftIdx < 2 * m - 1 := by
      have := leftIdx_lt_add seq hi; omega
    have hr' : (seq.steps (r - m)).rightIdx < 2 * m - 1 := by
      have := rightIdx_lt_add seq hi; omega
    rw [heq]
    cases hop : (seq.steps (r - m)).op
    · rw [h.step_parallel_Ω (r - m) hi hop, spRelOmega_step_parallel seq _ hi hop]
    · rw [h.step_series_Ω (r - m) hi hop, spRelOmega_step_series seq _ hi hop,
        h.eq_spRelY _ hl, h.eq_spRelY _ hr', f2_eq_parallelReductionProb]

/-- Every feasible point of `\eqref{eq:mainmodel}` uniquely determines `\bar{Ω}_r` for all
`r < 2m - 1`. -/
theorem ExactMINLPFeasible.eq_spRelCumOmega {k m : ℕ} {seq : SeriesParallelSeq m} {p : Fin m → ℝ}
    {sc : LinearSideConstraints k m} {X : Fin m → ℝ} {Y Ω ΩBar : ℕ → ℝ} {R : ℝ}
    (h : ExactMINLPFeasible seq p sc X Y Ω ΩBar R) :
    ∀ r < 2 * m - 1, ΩBar r = spRelCumOmega seq (selectedEdgeProb p X) r
  | 0, hr => by rw [h.cum_Ω_zero, spRelCumOmega_zero, h.eq_spRelOmega 0 hr]
  | r + 1, hr => by
    rw [h.cum_Ω_succ (r + 1) (by omega) hr, Nat.add_sub_cancel,
      h.eq_spRelCumOmega r (by omega), h.eq_spRelOmega (r + 1) hr, spRelCumOmega_succ]

/-- **Exactness of the lifted MINLP `\eqref{eq:mainmodel}`**: for every feasible solution
`(X, Y, Ω, \bar{Ω}, R)`, the objective value `R` equals `trueSelectionReliability seq p X`. -/
theorem ExactMINLPFeasible.objective_eq {k m : ℕ} {seq : SeriesParallelSeq m} {p : Fin m → ℝ}
    {sc : LinearSideConstraints k m} {X : Fin m → ℝ} {Y Ω ΩBar : ℕ → ℝ} {R : ℝ}
    (h : ExactMINLPFeasible seq p sc X Y Ω ΩBar R) :
    R = trueSelectionReliability seq p X := by
  have hm := seq.one_le
  rw [h.objective_def, h.eq_spRelY (2 * m - 2) (by omega),
    h.eq_spRelCumOmega (2 * m - 2) (by omega),
    ← algComputeReliability_eq_mul_cumOmega, trueSelectionReliability]

/-- Conversely, every binary edge vector `X` satisfying `A X ≤ b` lifts to a feasible solution of
`\eqref{eq:mainmodel}` via Algorithm 1. -/
theorem exactMINLPFeasible_canonical {k m : ℕ} (seq : SeriesParallelSeq m) {p : Fin m → ℝ}
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) {sc : LinearSideConstraints k m} {X : Fin m → ℝ}
    (hX : IsBinaryVec X) (hsc : sc.Satisfies X) :
    ExactMINLPFeasible seq p sc X
      (spRelY seq (selectedEdgeProb p X))
      (spRelOmega seq (selectedEdgeProb p X))
      (spRelCumOmega seq (selectedEdgeProb p X))
      (trueSelectionReliability seq p X) where
  binary_X := hX
  side_constraints := hsc
  base_Y i hi := by rw [spRelY_base seq _ hi, selectedEdgeProb_apply]
  base_Ω i hi := spRelOmega_base seq _ hi
  step_parallel_Y i hi hop := by
    rw [spRelY_step_parallel seq _ hi hop, f2_eq_parallelReductionProb]
  step_parallel_Ω i hi hop := spRelOmega_step_parallel seq _ hi hop
  step_series_Y i hi hop := by
    rw [spRelY_step_series seq _ hi hop, f3_eq_seriesReductionProb]
  step_series_Ω i hi hop := by
    rw [spRelOmega_step_series seq _ hi hop, f2_eq_parallelReductionProb]
  cum_Ω_zero := spRelCumOmega_zero seq _
  cum_Ω_succ r hr1 _ := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr1)
    rw [Nat.succ_sub_one, spRelCumOmega_succ]
  objective_def := algComputeReliability_eq_mul_cumOmega seq _
  bounds_Icc r _ :=
    ⟨spRelY_mem_Icc seq (selectedEdgeProb_mem_Icc hp hX) r,
     spRelOmega_mem_Icc seq (selectedEdgeProb_mem_Icc hp hX) r,
     spRelCumOmega_mem_Icc seq (selectedEdgeProb_mem_Icc hp hX) r⟩

/-- **MIQCP reformulation of series reduction** (Section 3.1, line 225): in `\eqref{eq:mainmodel}`,
every series step satisfies the quadratic equation `Y_{m+i} · Ω_{m+i} = Y_j · Y_k`. -/
theorem ExactMINLPFeasible.series_quadratic_eq {k m : ℕ} {seq : SeriesParallelSeq m}
    {p : Fin m → ℝ} {sc : LinearSideConstraints k m} {X : Fin m → ℝ} {Y Ω ΩBar : ℕ → ℝ}
    {R : ℝ} (h : ExactMINLPFeasible seq p sc X Y Ω ΩBar R)
    {i : ℕ} (hi : i < m - 1) (hop : (seq.steps i).op = .series) :
    Y (m + i) * Ω (m + i) = Y (seq.steps i).leftIdx * Y (seq.steps i).rightIdx := by
  rw [h.step_series_Y i hi hop, h.step_series_Ω i hi hop, f3_def, f2_eq_add_sub_mul]
  split_ifs with h0
  · rw [h0, mul_zero]
    have hly := (h.bounds_Icc (seq.steps i).leftIdx
      (by have := leftIdx_lt_add seq hi; omega)).1
    have hry := (h.bounds_Icc (seq.steps i).rightIdx
      (by have := rightIdx_lt_add seq hi; omega)).1
    have hpar :
        Graph.parallelReductionProb (Y (seq.steps i).leftIdx) (Y (seq.steps i).rightIdx) = 0 := by
      rw [Graph.parallelReductionProb_eq_add_sub_mul]; exact h0
    obtain ⟨h1, h2⟩ := (Graph.parallelReductionProb_eq_zero_iff hly hry).mp hpar
    simp [h1, h2]
  · exact div_mul_cancel₀ _ h0

/-- Equivalence between `y_step = f₃(x, y)` and the bilinear quadratic relation
`y_step * f₂(x, y) = x * y` on `[0, 1]^2` (with `y_step = 0` when `x = y = 0`). -/
theorem series_quadratic_iff_f3 {x y z : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz_deg : x + y - x * y = 0 → z = 0) :
    z * f2 (x, y) = x * y ↔ z = f3 (x, y) := by
  rw [f2_eq_add_sub_mul, f3_def]
  by_cases h0 : x + y - x * y = 0
  · simp only [h0, mul_zero, ↓reduceIte]
    have hpar : Graph.parallelReductionProb x y = 0 := by
      rw [Graph.parallelReductionProb_eq_add_sub_mul]; exact h0
    obtain ⟨hx0, hy0⟩ := (Graph.parallelReductionProb_eq_zero_iff hx hy).mp hpar
    simp [hx0, hy0, hz_deg h0]
  · simp only [h0, ↓reduceIte]
    exact ⟨fun hq ↦ eq_div_of_mul_eq h0 hq, fun hdiv ↦ by rw [hdiv, div_mul_cancel₀ _ h0]⟩

end ExactMINLP

/-! ### 2. Mixed-Integer Convex Relaxation (``, Section 3.3) -/

section ConvexRelaxation

/-- Valid variable lower and upper bounds `(L_i, U_i)`, `(L^Ω_i, U^Ω_i)`,
`(L^{\bar{Ω}}_i, U^{\bar{Ω}}_i)` in `[0, 1]` for the mixed-integer convex relaxation
`\eqref{eq:convexrelax}` (line 321). -/
structure ConvexRelaxBounds (m : ℕ) where
  /-- Lower bounds `L_r` on `Y_r`. -/
  LY : ℕ → ℝ
  /-- Upper bounds `U_r` on `Y_r`. -/
  UY : ℕ → ℝ
  /-- Lower bounds `L^Ω_r` on `Ω_r`. -/
  LΩ : ℕ → ℝ
  /-- Upper bounds `U^Ω_r` on `Ω_r`. -/
  UΩ : ℕ → ℝ
  /-- Lower bounds `L^{\bar{Ω}}_r` on `\bar{Ω}_r`. -/
  LΩBar : ℕ → ℝ
  /-- Upper bounds `U^{\bar{Ω}}_r` on `\bar{Ω}_r`. -/
  UΩBar : ℕ → ℝ
  /-- `[0, 1]` box ordering for `Y_r` bounds. -/
  bounds_Y : ∀ r < 2 * m - 1, 0 ≤ LY r ∧ LY r ≤ UY r ∧ UY r ≤ 1
  /-- `[0, 1]` box ordering for `Ω_r` bounds. -/
  bounds_Ω : ∀ r < 2 * m - 1, 0 ≤ LΩ r ∧ LΩ r ≤ UΩ r ∧ UΩ r ≤ 1
  /-- `[0, 1]` box ordering for `\bar{Ω}_r` bounds. -/
  bounds_ΩBar : ∀ r < 2 * m - 1, 0 ≤ LΩBar r ∧ LΩBar r ≤ UΩBar r ∧ UΩBar r ≤ 1

/-- Validity of `B : ConvexRelaxBounds m`: for every binary edge selection `X`, the Algorithm 1
trajectories `(spRelY, spRelOmega, spRelCumOmega)` lie inside `[L_r, U_r]`. -/
def ConvexRelaxBounds.ValidFor {m : ℕ} (B : ConvexRelaxBounds m)
    (seq : SeriesParallelSeq m) (p : Fin m → ℝ) : Prop :=
  ∀ X : Fin m → ℝ, IsBinaryVec X → ∀ r < 2 * m - 1,
    spRelY seq (selectedEdgeProb p X) r ∈ Set.Icc (B.LY r) (B.UY r) ∧
    spRelOmega seq (selectedEdgeProb p X) r ∈ Set.Icc (B.LΩ r) (B.UΩ r) ∧
    spRelCumOmega seq (selectedEdgeProb p X) r ∈ Set.Icc (B.LΩBar r) (B.UΩBar r)

/-- Canonical precomputed bounds (Section 3.3, lines 322–323): lower bounds `L_r = 0` and upper
bounds propagated from `U_i = p_i` (`i < m`) along `seq`. -/
noncomputable def canonicalBounds {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ)
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) : ConvexRelaxBounds m where
  LY _ := 0
  UY r := spRelY seq p r
  LΩ _ := 0
  UΩ r := spRelOmega seq p r
  LΩBar _ := 0
  UΩBar r := spRelCumOmega seq p r
  bounds_Y r _ := ⟨le_rfl, (spRelY_mem_Icc seq hp r).1, (spRelY_mem_Icc seq hp r).2⟩
  bounds_Ω r _ := ⟨le_rfl, (spRelOmega_mem_Icc seq hp r).1, (spRelOmega_mem_Icc seq hp r).2⟩
  bounds_ΩBar r _ :=
    ⟨le_rfl, (spRelCumOmega_mem_Icc seq hp r).1, (spRelCumOmega_mem_Icc seq hp r).2⟩

/-- The canonical precomputed bounds `canonicalBounds seq p hp` are valid for every binary edge
selection `X`. -/
theorem canonicalBounds_valid {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ)
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) :
    (canonicalBounds seq p hp).ValidFor seq p := by
  intro X hX r _
  have hpX := selectedEdgeProb_mem_Icc hp hX
  have hle : ∀ e, selectedEdgeProb p X e ≤ p e := fun e ↦ by
    rcases hX e with h0 | h1
    · simp [selectedEdgeProb, h0, (hp e).1]
    · simp [selectedEdgeProb, h1]
  exact ⟨⟨(spRelY_mem_Icc seq hpX r).1,
      spRelY_mono seq (fun e ↦ (hpX e).1) (fun e ↦ (hp e).2) hle r⟩,
    ⟨(spRelOmega_mem_Icc seq hpX r).1,
      spRelOmega_mono seq (fun e ↦ (hpX e).1) (fun e ↦ (hp e).2) hle r⟩,
    ⟨(spRelCumOmega_mem_Icc seq hpX r).1,
      spRelCumOmega_mono seq (fun e ↦ (hpX e).1) (fun e ↦ (hp e).2) hle r⟩⟩

/-- Feasibility predicate for the mixed-integer convex relaxation `\eqref{eq:convexrelax}`
(eqs. (5a)–(5k), lines 302–320), replacing each nonlinear equality with its concave envelope
upper bound over the variable box `B`. -/
structure ConvexRelaxFeasible {k m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ)
    (sc : LinearSideConstraints k m) (B : ConvexRelaxBounds m)
    (X : Fin m → ℝ) (Y Ω ΩBar : ℕ → ℝ) (R : ℝ) : Prop where
  /-- Binary edge variables `X_i ∈ {0, 1}` (line 318). -/
  binary_X : IsBinaryVec X
  /-- Linear side constraints `A X ≤ b` (line 305). -/
  side_constraints : sc.Satisfies X
  /-- Base step equalities `Y_i = p_i X_i`, `Ω_i = 1`, `\bar{Ω}_i = 1` for `i < m` (line 306). -/
  base_vars : ∀ (i : ℕ) (hi : i < m), Y i = p ⟨i, hi⟩ * X ⟨i, hi⟩ ∧ Ω i = 1 ∧ ΩBar i = 1
  /-- Parallel step concave envelope upper bound on `Y_{m+i}`
  (`\eqref{eq:final:parallel1}`–`\eqref{eq:final:parallel2}`). -/
  step_parallel_Y : ∀ i < m - 1, (seq.steps i).op = .parallel →
    Y (m + i) ≤ f2ConcaveEnv
      (B.LY (seq.steps i).leftIdx) (B.UY (seq.steps i).leftIdx)
      (B.LY (seq.steps i).rightIdx) (B.UY (seq.steps i).rightIdx)
      (Y (seq.steps i).leftIdx, Y (seq.steps i).rightIdx)
  /-- Parallel step correction equations `Ω_{m+i} = 1` and `\bar{Ω}_{m+i} = \bar{Ω}_{m+i-1}`
  (line 309). -/
  step_parallel_Ω : ∀ i < m - 1, (seq.steps i).op = .parallel →
    Ω (m + i) = 1 ∧ ΩBar (m + i) = ΩBar (m + i - 1)
  /-- Series step concave envelope upper bound `\eqref{eq:final:concave}` on `Y_{m+i}`
  (line 310). -/
  step_series_Y : ∀ i < m - 1, (seq.steps i).op = .series →
    Y (m + i) ≤ f3ConcaveEnv
      (B.UY (seq.steps i).leftIdx) (B.UY (seq.steps i).rightIdx)
      (Y (seq.steps i).leftIdx, Y (seq.steps i).rightIdx)
  /-- Series step concave envelope upper bound on `Ω_{m+i}` (lines 311–312). -/
  step_series_Ω : ∀ i < m - 1, (seq.steps i).op = .series →
    Ω (m + i) ≤ f2ConcaveEnv
      (B.LY (seq.steps i).leftIdx) (B.UY (seq.steps i).leftIdx)
      (B.LY (seq.steps i).rightIdx) (B.UY (seq.steps i).rightIdx)
      (Y (seq.steps i).leftIdx, Y (seq.steps i).rightIdx)
  /-- Series step McCormick concave envelope upper bound on `\bar{Ω}_{m+i}` (lines 313–314). -/
  step_series_ΩBar : ∀ i < m - 1, (seq.steps i).op = .series →
    ΩBar (m + i) ≤ mccormickConcaveEnv
      (B.LΩBar (m + i - 1)) (B.UΩBar (m + i - 1))
      (B.LΩ (m + i)) (B.UΩ (m + i))
      (ΩBar (m + i - 1), Ω (m + i))
  /-- McCormick concave envelope upper bound on objective `R` (lines 315–316). -/
  objective_le : R ≤ mccormickConcaveEnv
    (B.LY (2 * m - 2)) (B.UY (2 * m - 2))
    (B.LΩBar (2 * m - 2)) (B.UΩBar (2 * m - 2))
    (Y (2 * m - 2), ΩBar (2 * m - 2))
  /-- Variable box bounds `Y_r ∈ [L_r, U_r]`, `Ω_r ∈ [L^Ω_r, U^Ω_r]`,
  `\bar{Ω}_r ∈ [L^{\bar{Ω}}_r, U^{\bar{Ω}}_r]`. -/
  box_bounds : ∀ r < 2 * m - 1,
    Y r ∈ Set.Icc (B.LY r) (B.UY r) ∧
    Ω r ∈ Set.Icc (B.LΩ r) (B.UΩ r) ∧
    ΩBar r ∈ Set.Icc (B.LΩBar r) (B.UΩBar r)

/-- Every feasible solution of the exact MINLP `\eqref{eq:mainmodel}` (with bounds `B` valid for
`X`) is feasible for the mixed-integer convex relaxation `\eqref{eq:convexrelax}`. -/
theorem ExactMINLPFeasible.toConvexRelax {k m : ℕ} {seq : SeriesParallelSeq m} {p : Fin m → ℝ}
    {sc : LinearSideConstraints k m} {B : ConvexRelaxBounds m}
    {X : Fin m → ℝ} {Y Ω ΩBar : ℕ → ℝ} {R : ℝ}
    (h : ExactMINLPFeasible seq p sc X Y Ω ΩBar R)
    (hB : ∀ r < 2 * m - 1,
      Y r ∈ Set.Icc (B.LY r) (B.UY r) ∧
      Ω r ∈ Set.Icc (B.LΩ r) (B.UΩ r) ∧
      ΩBar r ∈ Set.Icc (B.LΩBar r) (B.UΩBar r)) :
    ConvexRelaxFeasible seq p sc B X Y Ω ΩBar R where
  binary_X := h.binary_X
  side_constraints := h.side_constraints
  base_vars i hi := by
    refine ⟨h.base_Y i hi, h.base_Ω i hi, ?_⟩
    induction i with
    | zero => rw [h.cum_Ω_zero, h.base_Ω 0 hi]
    | succ j ih =>
      rw [h.cum_Ω_succ (j + 1) (by omega) (by omega), Nat.add_sub_cancel,
        ih (by omega), h.base_Ω (j + 1) hi, mul_one]
  step_parallel_Y i hi hop := by
    have hl : (seq.steps i).leftIdx < 2 * m - 1 := by have := leftIdx_lt_add seq hi; omega
    have hr' : (seq.steps i).rightIdx < 2 * m - 1 := by have := rightIdx_lt_add seq hi; omega
    rw [h.step_parallel_Y i hi hop]
    exact (isConcaveEnvelopeOn_f2 (B.bounds_Y _ hl).2.1 (B.bounds_Y _ hr').2.1).1.2
      (x := (Y (seq.steps i).leftIdx, Y (seq.steps i).rightIdx))
      (Set.mk_mem_prod (hB _ hl).1 (hB _ hr').1)
  step_parallel_Ω i hi hop := by
    refine ⟨h.step_parallel_Ω i hi hop, ?_⟩
    have hm := seq.one_le
    rw [h.cum_Ω_succ (m + i) (by omega) (by omega), h.step_parallel_Ω i hi hop, mul_one]
  step_series_Y i hi hop := by
    have hl : (seq.steps i).leftIdx < 2 * m - 1 := by have := leftIdx_lt_add seq hi; omega
    have hr' : (seq.steps i).rightIdx < 2 * m - 1 := by have := rightIdx_lt_add seq hi; omega
    rw [h.step_series_Y i hi hop]
    exact f3_le_f3ConcaveEnv (B.bounds_Y _ hl).2.2 (B.bounds_Y _ hr').2.2
      ⟨⟨(B.bounds_Y _ hl).1.trans (hB _ hl).1.1, (hB _ hl).1.2⟩,
       ⟨(B.bounds_Y _ hr').1.trans (hB _ hr').1.1, (hB _ hr').1.2⟩⟩
  step_series_Ω i hi hop := by
    have hl : (seq.steps i).leftIdx < 2 * m - 1 := by have := leftIdx_lt_add seq hi; omega
    have hr' : (seq.steps i).rightIdx < 2 * m - 1 := by have := rightIdx_lt_add seq hi; omega
    rw [h.step_series_Ω i hi hop]
    exact (isConcaveEnvelopeOn_f2 (B.bounds_Y _ hl).2.1 (B.bounds_Y _ hr').2.1).1.2
      (x := (Y (seq.steps i).leftIdx, Y (seq.steps i).rightIdx))
      (Set.mk_mem_prod (hB _ hl).1 (hB _ hr').1)
  step_series_ΩBar i hi _ := by
    have hm := seq.one_le
    rw [h.cum_Ω_succ (m + i) (by omega) (by omega)]
    exact (isConcaveEnvelopeOn_f1 (B.bounds_ΩBar (m + i - 1) (by omega)).2.1
      (B.bounds_Ω (m + i) (by omega)).2.1).1.2
      (x := (ΩBar (m + i - 1), Ω (m + i)))
      (Set.mk_mem_prod (hB (m + i - 1) (by omega)).2.2 (hB (m + i) (by omega)).2.1)
  objective_le := by
    have hm := seq.one_le
    rw [h.objective_def]
    exact (isConcaveEnvelopeOn_f1 (B.bounds_Y (2 * m - 2) (by omega)).2.1
      (B.bounds_ΩBar (2 * m - 2) (by omega)).2.1).1.2
      (x := (Y (2 * m - 2), ΩBar (2 * m - 2)))
      (Set.mk_mem_prod (hB (2 * m - 2) (by omega)).1 (hB (2 * m - 2) (by omega)).2.2)
  box_bounds := hB

/-- **Continuous fiber convexity of `\eqref{eq:convexrelax}`**: for any fixed edge selection `X`,
the continuous feasible set in `(Y, Ω, \bar{Ω}, R)` is convex over `ℝ`. -/
theorem convex_fiber_convexRelaxFeasible {k m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ)
    (sc : LinearSideConstraints k m) (B : ConvexRelaxBounds m) (X : Fin m → ℝ) :
    Convex ℝ {w : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ |
      ConvexRelaxFeasible seq p sc B X w.1 w.2.1 w.2.2.1 w.2.2.2} := by
  rintro ⟨Y₁, Ω₁, ΩBar₁, R₁⟩ h₁ ⟨Y₂, Ω₂, ΩBar₂, R₂⟩ h₂ a b ha hb hab
  have hbox_lin : ∀ {L U u₁ u₂ : ℝ}, u₁ ∈ Set.Icc L U → u₂ ∈ Set.Icc L U →
      a * u₁ + b * u₂ ∈ Set.Icc L U := fun hu₁ hu₂ ↦
    convex_Icc _ _ hu₁ hu₂ ha hb hab
  refine
    { binary_X := h₁.binary_X
      side_constraints := h₁.side_constraints
      base_vars := fun i hi ↦ by
        obtain ⟨hy1, ho1, hob1⟩ := h₁.base_vars i hi
        obtain ⟨hy2, ho2, hob2⟩ := h₂.base_vars i hi
        dsimp only at hy1 ho1 hob1 hy2 ho2 hob2
        refine ⟨?_, ?_, ?_⟩
        · change a * Y₁ i + b * Y₂ i = p ⟨i, hi⟩ * X ⟨i, hi⟩
          rw [hy1, hy2, ← add_mul, hab, one_mul]
        · change a * Ω₁ i + b * Ω₂ i = 1
          rw [ho1, ho2, ← add_mul, hab, one_mul]
        · change a * ΩBar₁ i + b * ΩBar₂ i = 1
          rw [hob1, hob2, ← add_mul, hab, one_mul]
      step_parallel_Y := fun i hi hop ↦ by
        have hl : (seq.steps i).leftIdx < 2 * m - 1 := by have := leftIdx_lt_add seq hi; omega
        have hr' : (seq.steps i).rightIdx < 2 * m - 1 := by have := rightIdx_lt_add seq hi; omega
        have hconc := (isConcaveEnvelopeOn_f2
          (B.bounds_Y _ hl).2.1 (B.bounds_Y _ hr').2.1).concaveOn
        have hpt1 : (Y₁ (seq.steps i).leftIdx, Y₁ (seq.steps i).rightIdx) ∈
            Set.Icc (B.LY _) (B.UY _) ×ˢ Set.Icc (B.LY _) (B.UY _) :=
          ⟨(h₁.box_bounds _ hl).1, (h₁.box_bounds _ hr').1⟩
        have hpt2 : (Y₂ (seq.steps i).leftIdx, Y₂ (seq.steps i).rightIdx) ∈
            Set.Icc (B.LY _) (B.UY _) ×ˢ Set.Icc (B.LY _) (B.UY _) :=
          ⟨(h₂.box_bounds _ hl).1, (h₂.box_bounds _ hr').1⟩
        have hineq := hconc.2 hpt1 hpt2 ha hb hab
        dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hineq ⊢
        change a * Y₁ (m + i) + b * Y₂ (m + i) ≤ f2ConcaveEnv
          (B.LY (seq.steps i).leftIdx) (B.UY (seq.steps i).leftIdx)
          (B.LY (seq.steps i).rightIdx) (B.UY (seq.steps i).rightIdx)
          (a * Y₁ (seq.steps i).leftIdx + b * Y₂ (seq.steps i).leftIdx,
           a * Y₁ (seq.steps i).rightIdx + b * Y₂ (seq.steps i).rightIdx)
        linarith [mul_le_mul_of_nonneg_left (h₁.step_parallel_Y i hi hop) ha,
          mul_le_mul_of_nonneg_left (h₂.step_parallel_Y i hi hop) hb]
      step_parallel_Ω := fun i hi hop ↦ by
        obtain ⟨ho1, hob1⟩ := h₁.step_parallel_Ω i hi hop
        obtain ⟨ho2, hob2⟩ := h₂.step_parallel_Ω i hi hop
        dsimp only at ho1 hob1 ho2 hob2
        refine ⟨?_, ?_⟩
        · change a * Ω₁ (m + i) + b * Ω₂ (m + i) = 1
          rw [ho1, ho2, ← add_mul, hab, one_mul]
        · change a * ΩBar₁ (m + i) + b * ΩBar₂ (m + i) =
            a * ΩBar₁ (m + i - 1) + b * ΩBar₂ (m + i - 1)
          rw [hob1, hob2]
      step_series_Y := fun i hi hop ↦ by
        have hl : (seq.steps i).leftIdx < 2 * m - 1 := by have := leftIdx_lt_add seq hi; omega
        have hr' : (seq.steps i).rightIdx < 2 * m - 1 := by have := rightIdx_lt_add seq hi; omega
        have hconc := concaveOn_f3ConcaveEnv
          (B.bounds_Y _ hl).2.2 (B.bounds_Y _ hr').2.2
        have hpt1 : (Y₁ (seq.steps i).leftIdx, Y₁ (seq.steps i).rightIdx) ∈
            Set.Icc (0 : ℝ) (B.UY _) ×ˢ Set.Icc (0 : ℝ) (B.UY _) :=
          ⟨⟨(B.bounds_Y _ hl).1.trans (h₁.box_bounds _ hl).1.1, (h₁.box_bounds _ hl).1.2⟩,
           ⟨(B.bounds_Y _ hr').1.trans (h₁.box_bounds _ hr').1.1, (h₁.box_bounds _ hr').1.2⟩⟩
        have hpt2 : (Y₂ (seq.steps i).leftIdx, Y₂ (seq.steps i).rightIdx) ∈
            Set.Icc (0 : ℝ) (B.UY _) ×ˢ Set.Icc (0 : ℝ) (B.UY _) :=
          ⟨⟨(B.bounds_Y _ hl).1.trans (h₂.box_bounds _ hl).1.1, (h₂.box_bounds _ hl).1.2⟩,
           ⟨(B.bounds_Y _ hr').1.trans (h₂.box_bounds _ hr').1.1, (h₂.box_bounds _ hr').1.2⟩⟩
        have hineq := hconc.2 hpt1 hpt2 ha hb hab
        dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hineq ⊢
        change a * Y₁ (m + i) + b * Y₂ (m + i) ≤ f3ConcaveEnv
          (B.UY (seq.steps i).leftIdx) (B.UY (seq.steps i).rightIdx)
          (a * Y₁ (seq.steps i).leftIdx + b * Y₂ (seq.steps i).leftIdx,
           a * Y₁ (seq.steps i).rightIdx + b * Y₂ (seq.steps i).rightIdx)
        linarith [mul_le_mul_of_nonneg_left (h₁.step_series_Y i hi hop) ha,
          mul_le_mul_of_nonneg_left (h₂.step_series_Y i hi hop) hb]
      step_series_Ω := fun i hi hop ↦ by
        have hl : (seq.steps i).leftIdx < 2 * m - 1 := by have := leftIdx_lt_add seq hi; omega
        have hr' : (seq.steps i).rightIdx < 2 * m - 1 := by have := rightIdx_lt_add seq hi; omega
        have hconc := (isConcaveEnvelopeOn_f2
          (B.bounds_Y _ hl).2.1 (B.bounds_Y _ hr').2.1).concaveOn
        have hpt1 : (Y₁ (seq.steps i).leftIdx, Y₁ (seq.steps i).rightIdx) ∈
            Set.Icc (B.LY _) (B.UY _) ×ˢ Set.Icc (B.LY _) (B.UY _) :=
          ⟨(h₁.box_bounds _ hl).1, (h₁.box_bounds _ hr').1⟩
        have hpt2 : (Y₂ (seq.steps i).leftIdx, Y₂ (seq.steps i).rightIdx) ∈
            Set.Icc (B.LY _) (B.UY _) ×ˢ Set.Icc (B.LY _) (B.UY _) :=
          ⟨(h₂.box_bounds _ hl).1, (h₂.box_bounds _ hr').1⟩
        have hineq := hconc.2 hpt1 hpt2 ha hb hab
        dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hineq ⊢
        change a * Ω₁ (m + i) + b * Ω₂ (m + i) ≤ f2ConcaveEnv
          (B.LY (seq.steps i).leftIdx) (B.UY (seq.steps i).leftIdx)
          (B.LY (seq.steps i).rightIdx) (B.UY (seq.steps i).rightIdx)
          (a * Y₁ (seq.steps i).leftIdx + b * Y₂ (seq.steps i).leftIdx,
           a * Y₁ (seq.steps i).rightIdx + b * Y₂ (seq.steps i).rightIdx)
        linarith [mul_le_mul_of_nonneg_left (h₁.step_series_Ω i hi hop) ha,
          mul_le_mul_of_nonneg_left (h₂.step_series_Ω i hi hop) hb]
      step_series_ΩBar := fun i hi hop ↦ by
        have hm := seq.one_le
        have hconc := (isConcaveEnvelopeOn_f1
          (B.bounds_ΩBar (m + i - 1) (by omega)).2.1
          (B.bounds_Ω (m + i) (by omega)).2.1).concaveOn
        have hpt1 : (ΩBar₁ (m + i - 1), Ω₁ (m + i)) ∈
            Set.Icc (B.LΩBar _) (B.UΩBar _) ×ˢ Set.Icc (B.LΩ _) (B.UΩ _) :=
          ⟨(h₁.box_bounds _ (by omega)).2.2, (h₁.box_bounds _ (by omega)).2.1⟩
        have hpt2 : (ΩBar₂ (m + i - 1), Ω₂ (m + i)) ∈
            Set.Icc (B.LΩBar _) (B.UΩBar _) ×ˢ Set.Icc (B.LΩ _) (B.UΩ _) :=
          ⟨(h₂.box_bounds _ (by omega)).2.2, (h₂.box_bounds _ (by omega)).2.1⟩
        have hineq := hconc.2 hpt1 hpt2 ha hb hab
        dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hineq ⊢
        change a * ΩBar₁ (m + i) + b * ΩBar₂ (m + i) ≤ mccormickConcaveEnv
          (B.LΩBar (m + i - 1)) (B.UΩBar (m + i - 1))
          (B.LΩ (m + i)) (B.UΩ (m + i))
          (a * ΩBar₁ (m + i - 1) + b * ΩBar₂ (m + i - 1),
           a * Ω₁ (m + i) + b * Ω₂ (m + i))
        linarith [mul_le_mul_of_nonneg_left (h₁.step_series_ΩBar i hi hop) ha,
          mul_le_mul_of_nonneg_left (h₂.step_series_ΩBar i hi hop) hb]
      objective_le := by
        have hm := seq.one_le
        have hconc := (isConcaveEnvelopeOn_f1
          (B.bounds_Y (2 * m - 2) (by omega)).2.1
          (B.bounds_ΩBar (2 * m - 2) (by omega)).2.1).concaveOn
        have hpt1 : (Y₁ (2 * m - 2), ΩBar₁ (2 * m - 2)) ∈
            Set.Icc (B.LY _) (B.UY _) ×ˢ Set.Icc (B.LΩBar _) (B.UΩBar _) :=
          ⟨(h₁.box_bounds _ (by omega)).1, (h₁.box_bounds _ (by omega)).2.2⟩
        have hpt2 : (Y₂ (2 * m - 2), ΩBar₂ (2 * m - 2)) ∈
            Set.Icc (B.LY _) (B.UY _) ×ˢ Set.Icc (B.LΩBar _) (B.UΩBar _) :=
          ⟨(h₂.box_bounds _ (by omega)).1, (h₂.box_bounds _ (by omega)).2.2⟩
        have hineq := hconc.2 hpt1 hpt2 ha hb hab
        dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hineq ⊢
        change a * R₁ + b * R₂ ≤ mccormickConcaveEnv
          (B.LY (2 * m - 2)) (B.UY (2 * m - 2))
          (B.LΩBar (2 * m - 2)) (B.UΩBar (2 * m - 2))
          (a * Y₁ (2 * m - 2) + b * Y₂ (2 * m - 2),
           a * ΩBar₁ (2 * m - 2) + b * ΩBar₂ (2 * m - 2))
        linarith [mul_le_mul_of_nonneg_left h₁.objective_le ha,
          mul_le_mul_of_nonneg_left h₂.objective_le hb]
      box_bounds := fun r hr ↦
        ⟨hbox_lin (h₁.box_bounds r hr).1 (h₂.box_bounds r hr).1,
         hbox_lin (h₁.box_bounds r hr).2.1 (h₂.box_bounds r hr).2.1,
         hbox_lin (h₁.box_bounds r hr).2.2 (h₂.box_bounds r hr).2.2⟩ }

/-- Recursive evaluation of concave envelopes at equality for a binary edge vector `X`
(Section 3.3, lines 236–239). -/
noncomputable def relaxActiveY {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ)
    (B : ConvexRelaxBounds m) (X : Fin m → ℝ) (r : ℕ) : ℝ :=
  if hr : r < m then p ⟨r, hr⟩ * X ⟨r, hr⟩
  else if hi : r - m < m - 1 then
    have hl : (seq.steps (r - m)).leftIdx < r := by have := leftIdx_lt_add seq hi; omega
    have hr' : (seq.steps (r - m)).rightIdx < r := by have := rightIdx_lt_add seq hi; omega
    let j := (seq.steps (r - m)).leftIdx
    let k := (seq.steps (r - m)).rightIdx
    match (seq.steps (r - m)).op with
    | .parallel => f2ConcaveEnv (B.LY j) (B.UY j) (B.LY k) (B.UY k)
        (relaxActiveY seq p B X j, relaxActiveY seq p B X k)
    | .series => f3ConcaveEnv (B.UY j) (B.UY k)
        (relaxActiveY seq p B X j, relaxActiveY seq p B X k)
  else 0
termination_by r

/-- Recursive evaluation of `Ω_r` at concave-envelope equality (lines 236–239). -/
noncomputable def relaxActiveΩ {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ)
    (B : ConvexRelaxBounds m) (X : Fin m → ℝ) (r : ℕ) : ℝ :=
  if r < m then 1
  else if r - m < m - 1 then
    let j := (seq.steps (r - m)).leftIdx
    let k := (seq.steps (r - m)).rightIdx
    match (seq.steps (r - m)).op with
    | .parallel => 1
    | .series => f2ConcaveEnv (B.LY j) (B.UY j) (B.LY k) (B.UY k)
        (relaxActiveY seq p B X j, relaxActiveY seq p B X k)
  else 1

/-- Recursive evaluation of `\bar{Ω}_r` at McCormick concave-envelope equality (lines 236–239). -/
noncomputable def relaxActiveΩBar {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ)
    (B : ConvexRelaxBounds m) (X : Fin m → ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 =>
    if r + 1 < m then 1
    else if r + 1 - m < m - 1 then
      match (seq.steps (r + 1 - m)).op with
      | .parallel => relaxActiveΩBar seq p B X r
      | .series => mccormickConcaveEnv
          (B.LΩBar r) (B.UΩBar r) (B.LΩ (r + 1)) (B.UΩ (r + 1))
          (relaxActiveΩBar seq p B X r, relaxActiveΩ seq p B X (r + 1))
    else 1

/-- Active-envelope objective value `R* = \ave{f}_1(Y_{2m-2}, \bar{Ω}_{2m-2})`. -/
noncomputable def relaxActiveObj {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ)
    (B : ConvexRelaxBounds m) (X : Fin m → ℝ) : ℝ :=
  mccormickConcaveEnv
    (B.LY (2 * m - 2)) (B.UY (2 * m - 2))
    (B.LΩBar (2 * m - 2)) (B.UΩBar (2 * m - 2))
    (relaxActiveY seq p B X (2 * m - 2), relaxActiveΩBar seq p B X (2 * m - 2))

/-- **Active-constraint attainment & redundancy of lower convex envelopes** (Section 3.3,
lines 236–239): because all concave envelopes `\ave{f}_1, \ave{f}_2, \ave{f}_3` are coordinatewise
nondecreasing, any feasible point `(X, Y, Ω, \bar{Ω}, R)` of `ConvexRelaxFeasible` is dominated
(`R ≤ relaxActiveObj seq p B X`) by the active-envelope trajectory `(relaxActiveY, relaxActiveΩ,
relaxActiveΩBar)` on the same `X`. -/
theorem ConvexRelaxFeasible.le_relaxActiveObj {k m : ℕ} {seq : SeriesParallelSeq m}
    {p : Fin m → ℝ} {sc : LinearSideConstraints k m} {B : ConvexRelaxBounds m}
    {X : Fin m → ℝ} {Y Ω ΩBar : ℕ → ℝ} {R : ℝ}
    (h : ConvexRelaxFeasible seq p sc B X Y Ω ΩBar R) :
    R ≤ relaxActiveObj seq p B X := by
  have hY : ∀ r < 2 * m - 1, Y r ≤ relaxActiveY seq p B X r := by
    refine spRel_tree_ind seq (fun r ↦ Y r ≤ relaxActiveY seq p B X r)
      (fun r hlt ↦ by rw [relaxActiveY]; split_ifs; exact (h.base_vars r hlt).1.le)
      (fun i hi ihl ihr ↦ ?_)
    have hl : (seq.steps i).leftIdx < 2 * m - 1 := by have := leftIdx_lt_add seq hi; omega
    have hr' : (seq.steps i).rightIdx < 2 * m - 1 := by have := rightIdx_lt_add seq hi; omega
    have hY_unfold : relaxActiveY seq p B X (m + i) =
        match (seq.steps i).op with
        | .parallel => f2ConcaveEnv
            (B.LY (seq.steps i).leftIdx) (B.UY (seq.steps i).leftIdx)
            (B.LY (seq.steps i).rightIdx) (B.UY (seq.steps i).rightIdx)
            (relaxActiveY seq p B X (seq.steps i).leftIdx,
             relaxActiveY seq p B X (seq.steps i).rightIdx)
        | .series => f3ConcaveEnv
            (B.UY (seq.steps i).leftIdx) (B.UY (seq.steps i).rightIdx)
            (relaxActiveY seq p B X (seq.steps i).leftIdx,
             relaxActiveY seq p B X (seq.steps i).rightIdx) := by
      have hm := seq.one_le; rw [relaxActiveY]; split_ifs <;> try omega
      simp only [Nat.add_sub_cancel_left]
    rw [hY_unfold]
    cases hop : (seq.steps i).op
    · exact (h.step_parallel_Y i hi hop).trans
        (f2ConcaveEnv_mono (B.bounds_Y _ hl).2.1 (B.bounds_Y _ hl).2.2
          (B.bounds_Y _ hr').2.1 (B.bounds_Y _ hr').2.2 ihl ihr)
    · have hly := (h.box_bounds (seq.steps i).leftIdx hl).1
      have hry := (h.box_bounds (seq.steps i).rightIdx hr').1
      exact (h.step_series_Y i hi hop).trans
        (f3ConcaveEnv_mono (B.bounds_Y _ hl).2.2 (B.bounds_Y _ hr').2.2
          ((B.bounds_Y _ hl).1.trans hly.1) ((B.bounds_Y _ hr').1.trans hry.1) ihl ihr)
  have hΩ : ∀ r < 2 * m - 1, Ω r ≤ relaxActiveΩ seq p B X r := by
    intro r hr
    by_cases hlt : r < m
    · rw [relaxActiveΩ]; split_ifs; exact (h.base_vars r hlt).2.1.le
    · have hi : r - m < m - 1 := by omega
      have heq : r = m + (r - m) := by omega
      have hΩ_unfold : relaxActiveΩ seq p B X (m + (r - m)) =
          match (seq.steps (r - m)).op with
          | .parallel => 1
          | .series => f2ConcaveEnv
              (B.LY (seq.steps (r - m)).leftIdx) (B.UY (seq.steps (r - m)).leftIdx)
              (B.LY (seq.steps (r - m)).rightIdx) (B.UY (seq.steps (r - m)).rightIdx)
              (relaxActiveY seq p B X (seq.steps (r - m)).leftIdx,
               relaxActiveY seq p B X (seq.steps (r - m)).rightIdx) := by
        have hm := seq.one_le; rw [relaxActiveΩ]; split_ifs <;> try omega
        simp only [Nat.add_sub_cancel_left]
      rw [heq, hΩ_unfold]
      cases hop : (seq.steps (r - m)).op
      · exact (h.step_parallel_Ω (r - m) hi hop).1.le
      · have hl : (seq.steps (r - m)).leftIdx < 2 * m - 1 := by
          have := leftIdx_lt_add seq hi; omega
        have hr' : (seq.steps (r - m)).rightIdx < 2 * m - 1 := by
          have := rightIdx_lt_add seq hi; omega
        exact (h.step_series_Ω (r - m) hi hop).trans
          (f2ConcaveEnv_mono (B.bounds_Y _ hl).2.1 (B.bounds_Y _ hl).2.2
            (B.bounds_Y _ hr').2.1 (B.bounds_Y _ hr').2.2
            (hY _ hl) (hY _ hr'))
  have hΩBar : ∀ r < 2 * m - 1, ΩBar r ≤ relaxActiveΩBar seq p B X r := by
    intro r hr
    induction r with
    | zero =>
      have hm := seq.one_le
      rw [relaxActiveΩBar, (h.base_vars 0 hm).2.2]
    | succ s ih =>
      by_cases hlt : s + 1 < m
      · rw [relaxActiveΩBar]; split_ifs; exact (h.base_vars (s + 1) hlt).2.2.le
      · have hm := seq.one_le
        have hi : s + 1 - m < m - 1 := by omega
        have heq : s + 1 = m + (s + 1 - m) := by omega
        have hsub : m + (s + 1 - m) - 1 = s := by omega
        rw [relaxActiveΩBar]; (split_ifs; try omega)
        cases hop : (seq.steps (s + 1 - m)).op
        · have hpar := (h.step_parallel_Ω (s + 1 - m) hi hop).2
          rw [← heq, Nat.add_sub_cancel] at hpar
          rw [hpar]
          exact ih (by omega)
        · have hstep := h.step_series_ΩBar (s + 1 - m) hi hop
          rw [← heq, Nat.add_sub_cancel] at hstep
          exact hstep.trans (mccormickConcaveEnv_f1_mono
            (B.bounds_ΩBar s (by omega)).1 (B.bounds_ΩBar s (by omega)).2.1
            (B.bounds_Ω (s + 1) hr).1 (B.bounds_Ω (s + 1) hr).2.1
            (ih (by omega)) (hΩ (s + 1) hr))
  have hm := seq.one_le
  rw [relaxActiveObj]
  exact h.objective_le.trans (mccormickConcaveEnv_f1_mono
    (B.bounds_Y (2 * m - 2) (by omega)).1 (B.bounds_Y (2 * m - 2) (by omega)).2.1
    (B.bounds_ΩBar (2 * m - 2) (by omega)).1 (B.bounds_ΩBar (2 * m - 2) (by omega)).2.1
    (hY (2 * m - 2) (by omega)) (hΩBar (2 * m - 2) (by omega)))

/-- **Relaxation upper-bound validity (`\eqref{eq:convexrelax}`, Section 3.3)**: for any valid
variable bounds `B` (`B.ValidFor seq p`), the active convex-relaxation objective upper-bounds
the true reliability `trueSelectionReliability seq p X` for every binary edge selection `X`. -/
theorem trueSelectionReliability_le_relaxActiveObj {m : ℕ} {seq : SeriesParallelSeq m}
    {p : Fin m → ℝ} {B : ConvexRelaxBounds m}
    (hB : B.ValidFor seq p) (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1)
    {X : Fin m → ℝ} (hX : IsBinaryVec X) :
    trueSelectionReliability seq p X ≤ relaxActiveObj seq p B X :=
  ((exactMINLPFeasible_canonical (k := 0) (sc := { A := 0, b := 0 }) seq hp hX
    (fun c ↦ Fin.elim0 c)).toConvexRelax (hB X hX)).le_relaxActiveObj

end ConvexRelaxation

/-! ### 3. Combinatorial Benders Cuts & Remark 1 (``, Section 3.5.1) -/

section CombinatorialBendersCuts

/-- Basic combinatorial Benders upper cut (Section 3.5.1, Equation (7), line 403):
`R ≤ R_{X̂} + ∑_{e : X̂_e = 1} (1 - X_e) + ∑_{e : X̂_e = 0} X_e`. -/
noncomputable def bendersCutBasic {m : ℕ} (Xhat : Fin m → ℝ) (Rhat : ℝ) (X : Fin m → ℝ) : ℝ :=
  Rhat + binaryHammingDist Xhat X

/-- Strengthened combinatorial Benders upper cut (Section 3.5.1, Equation (8)
`\eqref{eq:CombinatorialCut}`, line 414):
`R ≤ R_{X̂} + ∑_{e : X̂_e = 0} X_e`. -/
noncomputable def bendersCutUpper {m : ℕ} (Xhat : Fin m → ℝ) (Rhat : ℝ) (X : Fin m → ℝ) : ℝ :=
  Rhat + binaryLowerExclusionSum Xhat X

/-- Combinatorial Benders lower cut (Section 3.5.1, Equation (9)
`\eqref{eq:CombinatorialCutLB}`, line 419):
`R ≥ R_{X̂} - ∑_{e : X̂_e = 1} (1 - X_e)`. -/
noncomputable def bendersCutLower {m : ℕ} (Xhat : Fin m → ℝ) (Rhat : ℝ) (X : Fin m → ℝ) : ℝ :=
  Rhat - binaryUpperExclusionSum Xhat X

theorem bendersCutBasic_self {m : ℕ} {Xhat : Fin m → ℝ} (hXhat : IsBinaryVec Xhat) (Rhat : ℝ) :
    bendersCutBasic Xhat Rhat Xhat = Rhat := by
  rw [bendersCutBasic, binaryHammingDist_self_of_isBinaryVec hXhat, add_zero]

theorem bendersCutUpper_self {m : ℕ} {Xhat : Fin m → ℝ} (hXhat : IsBinaryVec Xhat) (Rhat : ℝ) :
    bendersCutUpper Xhat Rhat Xhat = Rhat := by
  rw [bendersCutUpper,
    binaryLowerExclusionSum_eq_zero_of_le (fun e ↦ (hXhat e).nonneg) (fun _ ↦ le_rfl),
    add_zero]

theorem bendersCutLower_self {m : ℕ} {Xhat : Fin m → ℝ} (_hXhat : IsBinaryVec Xhat) (Rhat : ℝ) :
    bendersCutLower Xhat Rhat Xhat = Rhat := by
  have h0 : binaryUpperExclusionSum Xhat Xhat = 0 := by
    rw [binaryUpperExclusionSum_apply]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with h1
    · rw [h1, sub_self]
    · rfl
  rw [bendersCutLower, h0, sub_zero]

/-- Strengthened cut dominance (Section 3.5.1, lines 410–415): on `[0, 1]^m`,
`bendersCutUpper Xhat Rhat X ≤ bendersCutBasic Xhat Rhat X`. -/
theorem bendersCutUpper_le_bendersCutBasic {m : ℕ} (Xhat : Fin m → ℝ) (Rhat : ℝ)
    {X : Fin m → ℝ} (hX : IsUnitIntervalVec X) :
    bendersCutUpper Xhat Rhat X ≤ bendersCutBasic Xhat Rhat X := by
  rw [bendersCutUpper, bendersCutBasic]
  linarith [binaryLowerExclusionSum_le_binaryHammingDist Xhat hX]

/-- Validity of the strengthened combinatorial Benders upper cut `\eqref{eq:CombinatorialCut}`
(eq. (8), line 414) for every binary edge selection `X`. -/
theorem trueSelectionReliability_le_bendersCutUpper {m : ℕ} (seq : SeriesParallelSeq m)
    {p Xhat X : Fin m → ℝ} (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1)
    (hXhat : IsBinaryVec Xhat) (hX : IsBinaryVec X) :
    trueSelectionReliability seq p X ≤
      bendersCutUpper Xhat (trueSelectionReliability seq p Xhat) X := by
  rw [bendersCutUpper]
  by_cases hle : X ≤ Xhat
  · have hmono := trueSelectionReliability_mono seq hp hX hXhat hle
    have hnonneg := binaryLowerExclusionSum_nonneg Xhat (fun e ↦ (hX e).nonneg)
    linarith
  · have hge : 1 ≤ binaryLowerExclusionSum Xhat X :=
      (one_le_binaryLowerExclusionSum_iff hXhat hX).mpr hle
    have hR1 := (trueSelectionReliability_mem_Icc seq hp hX).2
    have hRhat0 := (trueSelectionReliability_mem_Icc seq hp hXhat).1
    linarith

/-- Validity of the basic combinatorial Benders upper cut (eq. (7), line 403) for every binary
edge selection `X`. -/
theorem trueSelectionReliability_le_bendersCutBasic {m : ℕ} (seq : SeriesParallelSeq m)
    {p Xhat X : Fin m → ℝ} (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1)
    (hXhat : IsBinaryVec Xhat) (hX : IsBinaryVec X) :
    trueSelectionReliability seq p X ≤
      bendersCutBasic Xhat (trueSelectionReliability seq p Xhat) X :=
  (trueSelectionReliability_le_bendersCutUpper seq hp hXhat hX).trans
    (bendersCutUpper_le_bendersCutBasic Xhat _ (fun e ↦ (hX e).mem_Icc))

/-- Validity of the combinatorial Benders lower cut `\eqref{eq:CombinatorialCutLB}` (eq. (9),
line 419) for every binary edge selection `X`. -/
theorem bendersCutLower_le_trueSelectionReliability {m : ℕ} (seq : SeriesParallelSeq m)
    {p Xhat X : Fin m → ℝ} (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1)
    (hXhat : IsBinaryVec Xhat) (hX : IsBinaryVec X) :
    bendersCutLower Xhat (trueSelectionReliability seq p Xhat) X ≤
      trueSelectionReliability seq p X := by
  rw [bendersCutLower]
  by_cases hle : Xhat ≤ X
  · have hmono := trueSelectionReliability_mono seq hp hXhat hX hle
    have hnonneg := binaryUpperExclusionSum_nonneg Xhat (fun e ↦ (hX e).le_one)
    linarith
  · have hge : 1 ≤ binaryUpperExclusionSum Xhat X :=
      (one_le_binaryUpperExclusionSum_iff hXhat hX).mpr hle
    have hRhat1 := (trueSelectionReliability_mem_Icc seq hp hXhat).2
    have hR0 := (trueSelectionReliability_mem_Icc seq hp hX).1
    linarith

private lemma monotone_unit_le_bendersCutUpper {m : ℕ} (f : (Fin m → ℝ) → ℝ)
    {Xhat X : Fin m → ℝ} (hXhat : IsBinaryVec Xhat) (hX : IsBinaryVec X)
    (hf_Icc : ∀ {Z : Fin m → ℝ}, IsBinaryVec Z → f Z ∈ Set.Icc (0 : ℝ) 1)
    (hf_mono : X ≤ Xhat → f X ≤ f Xhat) :
    f X ≤ bendersCutUpper Xhat (f Xhat) X := by
  rw [bendersCutUpper]
  by_cases hle : X ≤ Xhat
  · have hmono := hf_mono hle
    linarith [binaryLowerExclusionSum_nonneg Xhat (fun e ↦ (hX e).nonneg)]
  · have hge := (one_le_binaryLowerExclusionSum_iff hXhat hX).mpr hle
    linarith [(hf_Icc hX).2, (hf_Icc hXhat).1]

/-- Monotone combinatorial Benders cuts for intermediate variables `Y_r, Ω_r, \bar{Ω}_r`
(Section 3.5.1, line 424). -/
theorem spRelY_le_bendersCutUpper {m : ℕ} (seq : SeriesParallelSeq m)
    {p Xhat X : Fin m → ℝ} (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1)
    (hXhat : IsBinaryVec Xhat) (hX : IsBinaryVec X) (r : ℕ) :
    spRelY seq (selectedEdgeProb p X) r ≤
      bendersCutUpper Xhat (spRelY seq (selectedEdgeProb p Xhat) r) X :=
  monotone_unit_le_bendersCutUpper (fun Z ↦ spRelY seq (selectedEdgeProb p Z) r) hXhat hX
    (fun hZ ↦ spRelY_mem_Icc seq (selectedEdgeProb_mem_Icc hp hZ) r)
    (fun hle ↦ spRelY_mono seq
      (fun e ↦ (selectedEdgeProb_mem_Icc hp hX e).1)
      (fun e ↦ (selectedEdgeProb_mem_Icc hp hXhat e).2)
      (selectedEdgeProb_mono (fun e ↦ (hp e).1) hle) r)

theorem spRelOmega_le_bendersCutUpper {m : ℕ} (seq : SeriesParallelSeq m)
    {p Xhat X : Fin m → ℝ} (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1)
    (hXhat : IsBinaryVec Xhat) (hX : IsBinaryVec X) (r : ℕ) :
    spRelOmega seq (selectedEdgeProb p X) r ≤
      bendersCutUpper Xhat (spRelOmega seq (selectedEdgeProb p Xhat) r) X :=
  monotone_unit_le_bendersCutUpper (fun Z ↦ spRelOmega seq (selectedEdgeProb p Z) r) hXhat hX
    (fun hZ ↦ spRelOmega_mem_Icc seq (selectedEdgeProb_mem_Icc hp hZ) r)
    (fun hle ↦ spRelOmega_mono seq
      (fun e ↦ (selectedEdgeProb_mem_Icc hp hX e).1)
      (fun e ↦ (selectedEdgeProb_mem_Icc hp hXhat e).2)
      (selectedEdgeProb_mono (fun e ↦ (hp e).1) hle) r)

theorem spRelCumOmega_le_bendersCutUpper {m : ℕ} (seq : SeriesParallelSeq m)
    {p Xhat X : Fin m → ℝ} (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1)
    (hXhat : IsBinaryVec Xhat) (hX : IsBinaryVec X) (r : ℕ) :
    spRelCumOmega seq (selectedEdgeProb p X) r ≤
      bendersCutUpper Xhat (spRelCumOmega seq (selectedEdgeProb p Xhat) r) X :=
  monotone_unit_le_bendersCutUpper (fun Z ↦ spRelCumOmega seq (selectedEdgeProb p Z) r) hXhat hX
    (fun hZ ↦ spRelCumOmega_mem_Icc seq (selectedEdgeProb_mem_Icc hp hZ) r)
    (fun hle ↦ spRelCumOmega_mono seq
      (fun e ↦ (selectedEdgeProb_mem_Icc hp hX e).1)
      (fun e ↦ (selectedEdgeProb_mem_Icc hp hXhat e).2)
      (selectedEdgeProb_mono (fun e ↦ (hp e).1) hle) r)

/-- **Remark 1 (first claim, lines 429–431)**: whenever an optimal relaxation solution at binary
`X*` (having `R* ≥ trueSelectionReliability seq p X*`) satisfies its own combinatorial Benders
cut `\eqref{eq:CombinatorialCut}`, the relaxation objective `R*` equals the true reliability
`trueSelectionReliability seq p X*`. -/
theorem remark1_exact_reliability_of_cut {m : ℕ} {seq : SeriesParallelSeq m}
    {p : Fin m → ℝ} {XStar : Fin m → ℝ} {RStar : ℝ}
    (hXStar : IsBinaryVec XStar)
    (hopt : trueSelectionReliability seq p XStar ≤ RStar)
    (hcut : RStar ≤ bendersCutUpper XStar (trueSelectionReliability seq p XStar) XStar) :
    RStar = trueSelectionReliability seq p XStar := by
  rw [bendersCutUpper_self hXStar] at hcut
  linarith

/-- **Remark 1 (global optimality theorem, lines 429–431)**: if `(X*, Y*, Ω*, \bar{Ω}*, R*)` is
feasible for `\eqref{eq:convexrelax}`, upper-bounds the true reliability at `X*`, satisfies the
combinatorial Benders cut at `X*`, and maximizes `R` among all relaxation points satisfying the
combinatorial Benders cuts for every feasible binary vector `X̂`, then `X*` is a global optimal
solution of the exact reliability optimization problem `\eqref{eq:mainmodel}`. -/
theorem remark1_global_optimality {k m : ℕ} {seq : SeriesParallelSeq m}
    {p : Fin m → ℝ} {sc : LinearSideConstraints k m} {B : ConvexRelaxBounds m}
    (hB : B.ValidFor seq p)
    {XStar : Fin m → ℝ} {YStar ΩStar ΩBarStar : ℕ → ℝ} {RStar : ℝ}
    (hrel : ConvexRelaxFeasible seq p sc B XStar YStar ΩStar ΩBarStar RStar)
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1)
    (hoptStar : trueSelectionReliability seq p XStar ≤ RStar)
    (hcutStar : RStar ≤ bendersCutUpper XStar (trueSelectionReliability seq p XStar) XStar)
    (hmax : ∀ (X : Fin m → ℝ) (Y Ω ΩBar : ℕ → ℝ) (R : ℝ),
      ConvexRelaxFeasible seq p sc B X Y Ω ΩBar R →
      (∀ Xhat : Fin m → ℝ, IsBinaryVec Xhat → sc.Satisfies Xhat →
        R ≤ bendersCutUpper Xhat (trueSelectionReliability seq p Xhat) X) →
      R ≤ RStar) :
    ∀ X : Fin m → ℝ, IsBinaryVec X → sc.Satisfies X →
      trueSelectionReliability seq p X ≤ trueSelectionReliability seq p XStar := by
  intro X hX hsc
  have hex := exactMINLPFeasible_canonical seq hp hX hsc
  have hrelX := hex.toConvexRelax (hB X hX)
  have hcutsX : ∀ Xhat : Fin m → ℝ, IsBinaryVec Xhat → sc.Satisfies Xhat →
      trueSelectionReliability seq p X ≤
        bendersCutUpper Xhat (trueSelectionReliability seq p Xhat) X :=
    fun Xhat hXhat _ ↦ trueSelectionReliability_le_bendersCutUpper seq hp hXhat hX
  have hleStar := hmax X _ _ _ (trueSelectionReliability seq p X) hrelX hcutsX
  rwa [remark1_exact_reliability_of_cut hrel.binary_X hoptStar hcutStar] at hleStar

end CombinatorialBendersCuts

/-! ### 4. Concrete Intended-Domain Joint Non-Vacuity Witness -/

section JointWitness

/-- **Concrete intended-domain joint non-vacuity witness**: on the 3-edge series-parallel
multigraph `threeEdgeSPGraph`
(`(0 +_P 1) +_S 2`, `IsSeriesParallelWith threeEdgeSPSeq threeEdgeSPGraph`)
with heterogeneous link reliabilities `p = (4/5, 3/4, 9/10)` and cardinality budget
`X₀ + X₁ + X₂ ≤ 2`:
1. `X* = (1, 0, 1)` is feasible for `ExactMINLPFeasible` with exact reliability `18 / 25`
   matching `threeEdgeSPGraph.allTerminalReliability`;
2. Without combinatorial Benders cuts, `ConvexRelaxFeasible` admits an overestimating solution
   with objective `1791 / 2450 > 18 / 25` at `X*`, which is excluded by `bendersCutUpper`;
3. `X* = (1, 0, 1)` achieves the global maximum reliability `18 / 25` over all binary vectors
   satisfying `X₀ + X₁ + X₂ ≤ 2`. -/
theorem exists_reliabilityOptimization_joint_witness :
    ∃ (p : Fin 3 → ℝ) (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1)
      (sc : LinearSideConstraints 1 3) (XStar : Fin 3 → ℝ)
      (inst : Fintype ↑threeEdgeSPGraph.edgeSet),
      IsBinaryVec XStar ∧
      sc.Satisfies XStar ∧
      trueSelectionReliability threeEdgeSPSeq p XStar = 18 / 25 ∧
      @Graph.allTerminalReliability _ _ threeEdgeSPGraph inst
        (fun e ↦ threeEdgeSPSeq.rootEdgeProb (selectedEdgeProb p XStar)
          (threeEdgeSPGraph_iso_rootBlock.edgeEquiv e)) = 18 / 25 ∧
      (∃ (Y Ω ΩBar : ℕ → ℝ) (R : ℝ),
        ExactMINLPFeasible threeEdgeSPSeq p sc XStar Y Ω ΩBar R ∧ R = 18 / 25) ∧
      (∃ (Yrel Ωrel ΩBarRel : ℕ → ℝ),
        ConvexRelaxFeasible threeEdgeSPSeq p sc
          (canonicalBounds threeEdgeSPSeq p hp)
          XStar Yrel Ωrel ΩBarRel (1791 / 2450) ∧
        (18 / 25 : ℝ) < 1791 / 2450 ∧
        ¬ ((1791 / 2450 : ℝ) ≤ bendersCutUpper XStar
          (trueSelectionReliability threeEdgeSPSeq p XStar) XStar)) ∧
      (∀ X : Fin 3 → ℝ, IsBinaryVec X → sc.Satisfies X →
        trueSelectionReliability threeEdgeSPSeq p X ≤ 18 / 25) := by
  let p : Fin 3 → ℝ := fun e ↦ match e with | 0 => 4 / 5 | 1 => 3 / 4 | 2 => 9 / 10
  have hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ by fin_cases e <;> norm_num [p]
  let sc : LinearSideConstraints 1 3 := { A := Matrix.of fun _ _ ↦ 1, b := fun _ ↦ 2 }
  let XStar : Fin 3 → ℝ := fun e ↦ match e with | 0 => 1 | 1 => 0 | 2 => 1
  have hXStar : IsBinaryVec XStar := fun e ↦ by fin_cases e <;> simp [XStar]
  have hscStar : sc.Satisfies XStar := fun c ↦ by
    fin_cases c; simp [sc, XStar, Fin.sum_univ_three]; norm_num
  let inst : Fintype ↑threeEdgeSPGraph.edgeSet :=
    Fintype.ofEquiv (Fin 3) (Equiv.Set.univ (Fin 3)).symm
  have heval : ∀ X : Fin 3 → ℝ,
      trueSelectionReliability threeEdgeSPSeq p X =
        Graph.seriesReductionProb
          (Graph.parallelReductionProb ((4 / 5) * X 0) ((3 / 4) * X 1))
          ((9 / 10) * X 2) *
        Graph.parallelReductionProb
          (Graph.parallelReductionProb ((4 / 5) * X 0) ((3 / 4) * X 1))
          ((9 / 10) * X 2) := by
    intro X
    have hs0 : threeEdgeSPSeq.steps 0 = ⟨0, 1, .parallel⟩ := rfl
    have hs1 : threeEdgeSPSeq.steps 1 = ⟨3, 2, .series⟩ := rfl
    have hy0 : spRelY threeEdgeSPSeq (selectedEdgeProb p X) 0 = (4 / 5) * X 0 :=
      spRelY_base _ _ (by decide)
    have hy1 : spRelY threeEdgeSPSeq (selectedEdgeProb p X) 1 = (3 / 4) * X 1 :=
      spRelY_base _ _ (by decide)
    have hy2 : spRelY threeEdgeSPSeq (selectedEdgeProb p X) 2 = (9 / 10) * X 2 :=
      spRelY_base _ _ (by decide)
    have hy3 : spRelY threeEdgeSPSeq (selectedEdgeProb p X) 3 =
        Graph.parallelReductionProb ((4 / 5) * X 0) ((3 / 4) * X 1) := by
      have := spRelY_step_parallel threeEdgeSPSeq (selectedEdgeProb p X) (i := 0) (by decide)
        (by rw [hs0])
      simpa [hs0, hy0, hy1] using this
    have hy4 : spRelY threeEdgeSPSeq (selectedEdgeProb p X) 4 =
        Graph.seriesReductionProb
          (Graph.parallelReductionProb ((4 / 5) * X 0) ((3 / 4) * X 1))
          ((9 / 10) * X 2) := by
      have := spRelY_step_series threeEdgeSPSeq (selectedEdgeProb p X) (i := 1) (by decide)
        (by rw [hs1])
      simpa [hs1, hy3, hy2] using this
    have ho0 : spRelOmega threeEdgeSPSeq (selectedEdgeProb p X) 0 = 1 :=
      spRelOmega_base _ _ (by decide)
    have ho1 : spRelOmega threeEdgeSPSeq (selectedEdgeProb p X) 1 = 1 :=
      spRelOmega_base _ _ (by decide)
    have ho2 : spRelOmega threeEdgeSPSeq (selectedEdgeProb p X) 2 = 1 :=
      spRelOmega_base _ _ (by decide)
    have ho3 : spRelOmega threeEdgeSPSeq (selectedEdgeProb p X) 3 = 1 :=
      spRelOmega_step_parallel threeEdgeSPSeq (selectedEdgeProb p X) (i := 0) (by decide)
        (by rw [hs0])
    have ho4 : spRelOmega threeEdgeSPSeq (selectedEdgeProb p X) 4 =
        Graph.parallelReductionProb
          (Graph.parallelReductionProb ((4 / 5) * X 0) ((3 / 4) * X 1))
          ((9 / 10) * X 2) := by
      have := spRelOmega_step_series threeEdgeSPSeq (selectedEdgeProb p X) (i := 1) (by decide)
        (by rw [hs1])
      simpa [hs1, hy3, hy2] using this
    rw [trueSelectionReliability, algComputeReliability_def,
      Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [hy4, ho0, ho1, ho2, ho3, ho4]
    ring
  have hX0 : XStar 0 = 1 := rfl
  have hX1 : XStar 1 = 0 := rfl
  have hX2 : XStar 2 = 1 := rfl
  have hRStar : trueSelectionReliability threeEdgeSPSeq p XStar = 18 / 25 := by
    simp only [heval, hX0, hX1, Graph.seriesReductionProb_def, Graph.parallelReductionProb_def]
    norm_num
  have hgraphStar : @Graph.allTerminalReliability _ _ threeEdgeSPGraph inst
      (fun e ↦ threeEdgeSPSeq.rootEdgeProb (selectedEdgeProb p XStar)
        (threeEdgeSPGraph_iso_rootBlock.edgeEquiv e)) = 18 / 25 :=
    (trueSelectionReliability_eq_allTerminalReliability
      threeEdgeSPGraph_iso_rootBlock hp hXStar).trans hRStar
  let B := canonicalBounds threeEdgeSPSeq p hp
  have hU0 : B.UY 0 = 4 / 5 := spRelY_base threeEdgeSPSeq p (by decide)
  have hU1 : B.UY 1 = 3 / 4 := spRelY_base threeEdgeSPSeq p (by decide)
  have hU2 : B.UY 2 = 9 / 10 := spRelY_base threeEdgeSPSeq p (by decide)
  have hl1 : (threeEdgeSPSteps 1).leftIdx = 3 := rfl
  have hr1 : (threeEdgeSPSteps 1).rightIdx = 2 := rfl
  have hU3 : B.UY 3 = 19 / 20 := by
    have h := spRelY_step_parallel threeEdgeSPSeq p (i := 0) (by decide) rfl
    change spRelY threeEdgeSPSeq p 3 = _ at h
    change spRelY threeEdgeSPSeq p 3 = 19 / 20
    rw [h]; change Graph.parallelReductionProb (B.UY 0) (B.UY 1) = 19 / 20
    rw [hU0, hU1, Graph.parallelReductionProb_def]; norm_num
  have hU4 : B.UY 4 = 171 / 199 := by
    have h := spRelY_step_series threeEdgeSPSeq p (i := 1) (by decide) rfl
    rw [threeEdgeSPSeq_steps, hl1, hr1] at h
    dsimp only [B, canonicalBounds] at hU3 hU2 ⊢
    rw [show (4 : ℕ) = 3 + 1 from rfl]
    simp only [h, hU3, hU2, Graph.seriesReductionProb_def]
    norm_num
  have hUO0 : B.UΩ 0 = 1 := spRelOmega_base threeEdgeSPSeq p (r := 0) (by decide)
  have hUO1 : B.UΩ 1 = 1 := spRelOmega_base threeEdgeSPSeq p (r := 1) (by decide)
  have hUO2 : B.UΩ 2 = 1 := spRelOmega_base threeEdgeSPSeq p (r := 2) (by decide)
  have hUO3 : B.UΩ 3 = 1 := spRelOmega_step_parallel threeEdgeSPSeq p (i := 0) (by decide) rfl
  have hUO4 : B.UΩ 4 = 199 / 200 := by
    have h := spRelOmega_step_series threeEdgeSPSeq p (i := 1) (by decide) rfl
    rw [threeEdgeSPSeq_steps, hl1, hr1] at h
    dsimp only [B, canonicalBounds] at hU3 hU2 ⊢
    rw [show (4 : ℕ) = 3 + 1 from rfl]
    simp only [h, hU3, hU2, Graph.parallelReductionProb_def]
    norm_num
  have hUOB0 : B.UΩBar 0 = 1 := by
    change spRelCumOmega threeEdgeSPSeq p 0 = 1; rw [spRelCumOmega_zero]; exact hUO0
  have hUOB1 : B.UΩBar 1 = 1 := by
    change spRelCumOmega threeEdgeSPSeq p 1 = 1
    rw [spRelCumOmega_succ]; change B.UΩBar 0 * B.UΩ 1 = 1; rw [hUOB0, hUO1, one_mul]
  have hUOB2 : B.UΩBar 2 = 1 := by
    change spRelCumOmega threeEdgeSPSeq p 2 = 1
    rw [spRelCumOmega_succ]; change B.UΩBar 1 * B.UΩ 2 = 1; rw [hUOB1, hUO2, one_mul]
  have hUOB3 : B.UΩBar 3 = 1 := by
    change spRelCumOmega threeEdgeSPSeq p 3 = 1
    rw [spRelCumOmega_succ]; change B.UΩBar 2 * B.UΩ 3 = 1; rw [hUOB2, hUO3, one_mul]
  have hUOB4 : B.UΩBar 4 = 199 / 200 := by
    change spRelCumOmega threeEdgeSPSeq p 4 = 199 / 200
    rw [spRelCumOmega_succ]; change B.UΩBar 3 * B.UΩ 4 = 199 / 200
    rw [hUOB3, hUO4, one_mul]
  let Yrel : ℕ → ℝ := fun | 0 => 4 / 5 | 1 => 0 | 2 => 9 / 10 | 3 => 4 / 5 | _ => 36 / 49
  let Ωrel : ℕ → ℝ := fun | 4 => 49 / 50 | _ => 1
  let ΩBarRel : ℕ → ℝ := fun | 4 => 49 / 50 | _ => 1
  have hYr0 : Yrel 0 = 4 / 5 := rfl
  have hYr1 : Yrel 1 = 0 := rfl
  have hYr2 : Yrel 2 = 9 / 10 := rfl
  have hYr3 : Yrel 3 = 4 / 5 := rfl
  have hYr4 : Yrel 4 = 36 / 49 := rfl
  have hOr0 : Ωrel 0 = 1 := rfl
  have hOr1 : Ωrel 1 = 1 := rfl
  have hOr2 : Ωrel 2 = 1 := rfl
  have hOr3 : Ωrel 3 = 1 := rfl
  have hOr4 : Ωrel 4 = 49 / 50 := rfl
  have hOBr0 : ΩBarRel 0 = 1 := rfl
  have hOBr1 : ΩBarRel 1 = 1 := rfl
  have hOBr2 : ΩBarRel 2 = 1 := rfl
  have hOBr3 : ΩBarRel 3 = 1 := rfl
  have hOBr4 : ΩBarRel 4 = 49 / 50 := rfl
  have hrelWitness :
      ConvexRelaxFeasible threeEdgeSPSeq p sc B XStar Yrel Ωrel ΩBarRel (1791 / 2450) := by
    refine
      { binary_X := hXStar
        side_constraints := hscStar
        base_vars := fun i hi ↦ by
          interval_cases i
          · rw [hYr0, hOr0, hOBr0, hX0]; norm_num [p]
          · rw [hYr1, hOr1, hOBr1, hX1]; norm_num [p]
          · rw [hYr2, hOr2, hOBr2, hX2]; norm_num [p]
        step_parallel_Y := fun i hi hop ↦ by
          interval_cases i
          · rw [threeEdgeSPSeq_steps, threeEdgeSPSteps_zero]
            change Yrel 3 ≤ f2ConcaveEnv (B.LY 0) (B.UY 0) (B.LY 1) (B.UY 1) (Yrel 0, Yrel 1)
            rw [hU0, hU1, hYr3, hYr0, hYr1]; dsimp only [B, canonicalBounds]
            rw [f2ConcaveEnv_def, mccormickConvexEnv_mk]
            norm_num [le_max_iff]
          · cases hop
        step_parallel_Ω := fun i hi hop ↦ by
          interval_cases i
          · rw [hOr3, hOBr3, hOBr2]; norm_num
          · cases hop
        step_series_Y := fun i hi hop ↦ by
          interval_cases i
          · cases hop
          · rw [threeEdgeSPSeq_steps, hl1, hr1]
            change Yrel 4 ≤ f3ConcaveEnv (B.UY 3) (B.UY 2) (Yrel 3, Yrel 2)
            rw [hU3, hU2, hYr4, hYr3, hYr2]
            rw [f3ConcaveEnv_def, f3Branch1_def, f3Branch2_def]
            norm_num
        step_series_Ω := fun i hi hop ↦ by
          interval_cases i
          · cases hop
          · rw [threeEdgeSPSeq_steps, hl1, hr1]
            change Ωrel 4 ≤ f2ConcaveEnv (B.LY 3) (B.UY 3) (B.LY 2) (B.UY 2) (Yrel 3, Yrel 2)
            rw [hU3, hU2, hOr4, hYr3, hYr2]; dsimp only [B, canonicalBounds]
            rw [f2ConcaveEnv_def, mccormickConvexEnv_mk]
            norm_num [le_max_iff]
        step_series_ΩBar := fun i hi hop ↦ by
          interval_cases i
          · cases hop
          · change ΩBarRel 4 ≤ mccormickConcaveEnv (B.LΩBar 3) (B.UΩBar 3) (B.LΩ 4) (B.UΩ 4)
              (ΩBarRel 3, Ωrel 4)
            rw [hUOB3, hUO4, hOBr4, hOBr3, hOr4]; dsimp only [B, canonicalBounds]
            rw [mccormickConcaveEnv_mk]
            norm_num [le_min_iff]
        objective_le := by
          change (1791 / 2450 : ℝ) ≤ mccormickConcaveEnv (B.LY 4) (B.UY 4) (B.LΩBar 4) (B.UΩBar 4)
            (Yrel 4, ΩBarRel 4)
          rw [hU4, hUOB4, hYr4, hOBr4]; dsimp only [B, canonicalBounds]
          rw [mccormickConcaveEnv_mk]
          norm_num [le_min_iff]
        box_bounds := fun r hr ↦ by
          interval_cases r
          · rw [hU0, hUO0, hUOB0, hYr0, hOr0, hOBr0]
            dsimp only [B, canonicalBounds]; simp only [Set.mem_Icc]
            exact ⟨by norm_num, by norm_num, by norm_num⟩
          · rw [hU1, hUO1, hUOB1, hYr1, hOr1, hOBr1]
            dsimp only [B, canonicalBounds]; simp only [Set.mem_Icc]
            exact ⟨by norm_num, by norm_num, by norm_num⟩
          · rw [hU2, hUO2, hUOB2, hYr2, hOr2, hOBr2]
            dsimp only [B, canonicalBounds]; simp only [Set.mem_Icc]
            exact ⟨by norm_num, by norm_num, by norm_num⟩
          · rw [hU3, hUO3, hUOB3, hYr3, hOr3, hOBr3]
            dsimp only [B, canonicalBounds]; simp only [Set.mem_Icc]
            exact ⟨by norm_num, by norm_num, by norm_num⟩
          · rw [hU4, hUO4, hUOB4, hYr4, hOr4, hOBr4]
            dsimp only [B, canonicalBounds]; simp only [Set.mem_Icc]
            exact ⟨by norm_num, by norm_num, by norm_num⟩ }
  have hcutFail : ¬ ((1791 / 2450 : ℝ) ≤
      bendersCutUpper XStar (trueSelectionReliability threeEdgeSPSeq p XStar) XStar) := by
    rw [bendersCutUpper_self hXStar, hRStar]; norm_num
  have hglobal : ∀ X : Fin 3 → ℝ, IsBinaryVec X → sc.Satisfies X →
      trueSelectionReliability threeEdgeSPSeq p X ≤ 18 / 25 := by
    intro X hX hsc
    have hsum : X 0 + X 1 + X 2 ≤ 2 := by
      have := hsc 0; simpa [sc, Fin.sum_univ_three] using this
    rw [heval]
    rcases hX 0 with h0 | h0 <;> rcases hX 1 with h1 | h1 <;> rcases hX 2 with h2 | h2
    all_goals simp only [h0, h1, h2] at hsum ⊢
    all_goals first
      | linarith
      | (simp only [Graph.seriesReductionProb_def, Graph.parallelReductionProb_def]; norm_num)
  exact ⟨p, hp, sc, XStar, inst, hXStar, hscStar, hRStar, hgraphStar,
    ⟨_, _, _, _, exactMINLPFeasible_canonical threeEdgeSPSeq hp hXStar hscStar, hRStar⟩,
    ⟨Yrel, Ωrel, ΩBarRel, hrelWitness, by norm_num, hcutFail⟩,
    hglobal⟩

end JointWitness

end Papers.arxiv_2107_13333

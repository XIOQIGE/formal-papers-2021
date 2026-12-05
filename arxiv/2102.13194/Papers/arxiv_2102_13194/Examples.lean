/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Shambhavi Singh, Xianfu
   Wang, "Finding best approximation pairs for two intersections of closed convex sets",
   arXiv:2102.13194, https://arxiv.org/abs/2102.13194. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13194.Problem
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Performance Metrics, Polyhedral Examples, and Paired Projections

This module formalizes the mathematical definitions, performance evaluation metrics, polyhedral
benchmark problems with their exact best approximation pairs, and paired halfspace projection
identities from Section 5 of Bauschke, Singh, and Wang, *Finding best approximation pairs for two
intersections of closed convex sets* (`arXiv:2102.13194`).

## Main declarations

* **Section 5.1 (Known-solution metric & polyhedral benchmarks)**:
  * `Papers.«arxiv-2102.13194».knownSolMetric`: known-solution error metric
    $(x, y) \mapsto \|(x, y) - (\bar{x}, \bar{y})\|$ from Equation `(5.1)`.
  * `Papers.«arxiv-2102.13194».toyHalfspacesA`, `Papers.«arxiv-2102.13194».toyHalfspacesB`,
    `Papers.«arxiv-2102.13194».toySetA`, `Papers.«arxiv-2102.13194».toySetB`,
    `Papers.«arxiv-2102.13194».toySol`, and `Papers.«arxiv-2102.13194».isBestApproxPair_toySet_iff`:
    Example 5.1 (`\label{eg:toy}`, Equations `(5.2)`–`(5.3)`) in $\mathbb{R}^2$ and proof that
    $((-6, -5), (4, 5))$ is its unique best approximation pair.
  * `Papers.«arxiv-2102.13194».boxHalfspacesA`, `Papers.«arxiv-2102.13194».boxHalfspacesB`,
    `Papers.«arxiv-2102.13194».boxSetA`, `Papers.«arxiv-2102.13194».boxSetB`,
    `Papers.«arxiv-2102.13194».boxSol`, and `Papers.«arxiv-2102.13194».isBestApproxPair_boxSet_iff`:
    Example 5.2 (`\label{eg:bigtoycvg}`, Equation `(5.4)`) in $\mathbb{R}^n$ and proof that
    $((5, \dots, 5), (-5, \dots, -5))$ is its unique best approximation pair.
* **Section 5.2 (Unknown-solution merit function)**:
  * `Papers.«arxiv-2102.13194».unknownSolMetric` and
    `Papers.«arxiv-2102.13194».isBestApproxPair_iff_isMinOn_unknownSolMetric`: feasibility-penalized
    merit function $D_\delta(x, y) = \|x - y\| + \delta^{-1} \sum_{i \in I} d_{C_i}(x, y)$ from
    Equation `(5.5)`.
* **Section 5.3 (Combining constraints via paired projections)**:
  * `Papers.«arxiv-2102.13194».pairedHalfspaceProj` and
    `Papers.«arxiv-2102.13194».convexProj_halfspaceSet_inter_of_inner_eq_zero`: exact closed-form
    projection onto the intersection of two halfspaces with orthogonal normal vectors.

## Source correspondence

Read against `arxiv_final.tex` (`arXiv:2102.13194`):

* Section 5.1 (`\label{ss:known}`, `\label{e:knownsol}`, `\label{eg:toy}`, `\label{eg:bigtoycvg}`,
  Eqs. `(5.1)`–`(5.4)`, lines 1574–1792): `knownSolMetric`, `toyHalfspacesA`, `toyHalfspacesB`,
  `toySetA`, `toySetB`, `toySolA`, `toySolB`, `toySol`, `toyStart`,
  `isBestApproxPair_toySet_iff`, `boxHalfspacesA`, `boxHalfspacesB`, `boxSetA`, `boxSetB`,
  `boxSolA`, `boxSolB`, `boxSol`, `isBestApproxPair_boxSet_iff`.
* Section 5.2 (`\label{ss:unknown}`, `\label{e:unknownmetric}`, Eq. `(5.5)`, lines 1795–1831):
  `unknownSolMetric`, `unknownSolMetric_nonneg`, `unknownSolMetric_eq_norm_of_mem`,
  `isBestApproxPair_iff_isMinOn_unknownSolMetric`.
* Section 5.3 (`\label{sec:duo}`, lines 1833–1896): `pairedHalfspaceProj`,
  `convexProj_halfspaceSet_inter_of_inner_eq_zero`.

## Formalization notes

None for Section 5; see `README.md#formalization-notes` for a subscript typo in Section 3.3.
-/

public section

noncomputable section

open Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2102_13194

/-! ### Section 5.1: Known-Solution Metric (Equation `(5.1)`) -/

section KnownSolutionMetric

variable {Y : Type*} [NormedAddCommGroup Y]

/-- Known-solution error metric $(x, y) \mapsto \|(x, y) - (\bar{x}, \bar{y})\|$ from
Equation `(5.1)` (`\label{e:knownsol}`). -/
def knownSolMetric (zBar z : WithLp 2 (Y × Y)) : ℝ :=
  ‖z - zBar‖

/-- Definitional unfolding of `knownSolMetric`. -/
theorem knownSolMetric_def (zBar z : WithLp 2 (Y × Y)) :
    knownSolMetric zBar z = ‖z - zBar‖ := by
  unfold knownSolMetric
  rfl

/-- Nonnegativity of `knownSolMetric`. -/
theorem knownSolMetric_nonneg (zBar z : WithLp 2 (Y × Y)) :
    0 ≤ knownSolMetric zBar z :=
  norm_nonneg _

/-- `knownSolMetric zBar zBar = 0`. -/
@[simp] theorem knownSolMetric_self (zBar : WithLp 2 (Y × Y)) :
    knownSolMetric zBar zBar = 0 := by
  unfold knownSolMetric
  simp

/-- Definiteness of `knownSolMetric`: `knownSolMetric zBar z = 0 ↔ z = zBar`. -/
theorem knownSolMetric_eq_zero_iff (zBar z : WithLp 2 (Y × Y)) :
    knownSolMetric zBar z = 0 ↔ z = zBar := by
  unfold knownSolMetric
  exact norm_eq_zero.trans sub_eq_zero

end KnownSolutionMetric

/-! ### Example 5.1 (`\label{eg:toy}`, Equations `(5.2)`–`(5.3)`) -/

section ToyExample

/-- Constructor for points in $\mathbb{R}^2 =
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
def toyVec (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₁, x₂]

/-- Coordinate evaluation of `toyVec` at index `0`. -/
@[simp] theorem toyVec_ofLp_zero (x₁ x₂ : ℝ) : (toyVec x₁ x₂).ofLp 0 = x₁ := by
  unfold toyVec
  rfl

/-- Coordinate evaluation of `toyVec` at index `1`. -/
@[simp] theorem toyVec_ofLp_one (x₁ x₂ : ℝ) : (toyVec x₁ x₂).ofLp 1 = x₂ := by
  unfold toyVec
  rfl

private theorem forall_fin_four (P : Fin 4 → Prop) :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private theorem toy_inner_eq (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪toyVec a b, x⟫_ℝ = a * x.ofLp 0 + b * x.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, toyVec_ofLp_zero, toyVec_ofLp_one]
  ring

private theorem toy_norm_sq_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]

/-- The $m = 4$ halfspaces defining $A \subseteq \mathbb{R}^2$ in Example 5.1 (Equation `(5.2)`):
$4x_1 + 3x_2 \le 17$, $x_1 \le -4$, $x_1 + x_2 \le -11$, and $x_2 \le -5$. -/
def toyHalfspacesA : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => halfspaceSet (toyVec 4 3) 17
  | 1 => halfspaceSet (toyVec 1 0) (-4)
  | 2 => halfspaceSet (toyVec 1 1) (-11)
  | 3 => halfspaceSet (toyVec 0 1) (-5)

/-- The $m = 4$ halfspaces defining $B \subseteq \mathbb{R}^2$ in Example 5.1 (Equation `(5.2)`):
$5y_1 - 4y_2 \le 30$, $y_1 - 2y_2 \le 0$, $-y_1 - 4y_2 \le -24$, and $-2y_1 - y_2 \le -13$. -/
def toyHalfspacesB : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => halfspaceSet (toyVec 5 (-4)) 30
  | 1 => halfspaceSet (toyVec 1 (-2)) 0
  | 2 => halfspaceSet (toyVec (-1) (-4)) (-24)
  | 3 => halfspaceSet (toyVec (-2) (-1)) (-13)

/-- Polyhedron $A = \bigcap_{i=1}^4 A_i \subseteq \mathbb{R}^2$ in Example 5.1. -/
def toySetA : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂ i : Fin 4, toyHalfspacesA i

/-- Polyhedron $B = \bigcap_{i=1}^4 B_i \subseteq \mathbb{R}^2$ in Example 5.1. -/
def toySetB : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂ i : Fin 4, toyHalfspacesB i

/-- Coordinate inequality characterization of `toySetA`. -/
theorem mem_toySetA_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ toySetA ↔
      4 * x.ofLp 0 + 3 * x.ofLp 1 ≤ 17 ∧
        x.ofLp 0 ≤ -4 ∧
        x.ofLp 0 + x.ofLp 1 ≤ -11 ∧
        x.ofLp 1 ≤ -5 := by
  unfold toySetA
  rw [Set.mem_iInter, forall_fin_four]
  simp only [toyHalfspacesA, mem_halfspaceSet_iff, toy_inner_eq, one_mul, zero_mul, zero_add,
    add_zero]

/-- Coordinate inequality characterization of `toySetB`. -/
theorem mem_toySetB_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ toySetB ↔
      5 * y.ofLp 0 - 4 * y.ofLp 1 ≤ 30 ∧
        y.ofLp 0 - 2 * y.ofLp 1 ≤ 0 ∧
        -y.ofLp 0 - 4 * y.ofLp 1 ≤ -24 ∧
        -2 * y.ofLp 0 - y.ofLp 1 ≤ -13 := by
  unfold toySetB
  rw [Set.mem_iInter, forall_fin_four]
  simp only [toyHalfspacesB, mem_halfspaceSet_iff, toy_inner_eq, one_mul]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- First component $\bar{x} = (-6, -5)$ of the solution pair in Equation `(5.3)`. -/
def toySolA : EuclideanSpace ℝ (Fin 2) :=
  toyVec (-6) (-5)

/-- Second component $\bar{y} = (4, 5)$ of the solution pair in Equation `(5.3)`. -/
def toySolB : EuclideanSpace ℝ (Fin 2) :=
  toyVec 4 5

/-- Solution pair $((-6, -5), (4, 5)) \in X$ in Equation `(5.3)`. -/
def toySol : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (toySolA, toySolB)

/-- Common starting point $x_0 = y_0 = (8, -13)$ used in Example 5.1 (line 1691). -/
def toyStart : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (toyVec 8 (-13), toyVec 8 (-13))

/-- `toySolA` belongs to `toySetA`. -/
theorem toySolA_mem_toySetA : toySolA ∈ toySetA := by
  rw [mem_toySetA_iff]
  unfold toySolA
  simp only [toyVec_ofLp_zero, toyVec_ofLp_one]
  norm_num

/-- `toySolB` belongs to `toySetB`. -/
theorem toySolB_mem_toySetB : toySolB ∈ toySetB := by
  rw [mem_toySetB_iff]
  unfold toySolB
  simp only [toyVec_ofLp_zero, toyVec_ofLp_one]
  norm_num

/-- Squared distance $\|\bar{x} - \bar{y}\|^2 = 200$ for the solution pair of Example 5.1. -/
theorem norm_sq_toySolA_sub_toySolB : ‖toySolA - toySolB‖ ^ 2 = 200 := by
  rw [toy_norm_sq_sub]
  unfold toySolA toySolB
  simp only [toyVec_ofLp_zero, toyVec_ofLp_one]
  norm_num

private theorem toy_sq_decomp (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ ^ 2 - 200 =
      (y.ofLp 0 - x.ofLp 0 - 10) ^ 2 + (y.ofLp 1 - x.ofLp 1 - 10) ^ 2 -
        20 * (x.ofLp 0 + x.ofLp 1 + 11) -
        (20 / 7 : ℝ) * (-y.ofLp 0 - 4 * y.ofLp 1 + 24) -
        (60 / 7 : ℝ) * (-2 * y.ofLp 0 - y.ofLp 1 + 13) := by
  rw [toy_norm_sq_sub]
  ring

/-- `((-6, -5), (4, 5))` is a best approximation pair for `(toySetA, toySetB)` in Example 5.1. -/
theorem isBestApproxPair_toySol :
    IsBestApproxPair toySetA toySetB (toySolA, toySolB) := by
  rw [isBestApproxPair_iff]
  refine ⟨toySolA_mem_toySetA, toySolB_mem_toySetB, fun a ha b hb ↦ ?_⟩
  rw [mem_toySetA_iff] at ha
  rw [mem_toySetB_iff] at hb
  have hdecomp := toy_sq_decomp a b
  have hsq : 200 ≤ ‖a - b‖ ^ 2 := by
    nlinarith [sq_nonneg (b.ofLp 0 - a.ofLp 0 - 10), sq_nonneg (b.ofLp 1 - a.ofLp 1 - 10),
      ha.2.2.1, hb.2.2.1, hb.2.2.2]
  rw [← norm_sq_toySolA_sub_toySolB] at hsq
  nlinarith [norm_nonneg (toySolA - toySolB), norm_nonneg (a - b)]

/-- Exact characterization of Equation `(5.3)`: `((-6, -5), (4, 5))` is the **unique** best
approximation pair for `(toySetA, toySetB)` in Example 5.1. -/
theorem isBestApproxPair_toySet_iff {x y : EuclideanSpace ℝ (Fin 2)} :
    IsBestApproxPair toySetA toySetB (x, y) ↔ x = toySolA ∧ y = toySolB := by
  constructor
  · intro hxy
    obtain ⟨hx_mem, hy_mem, hmin⟩ := isBestApproxPair_iff.mp hxy
    have hx := mem_toySetA_iff.mp hx_mem
    have hy := mem_toySetB_iff.mp hy_mem
    have hnorm : ‖x - y‖ = ‖toySolA - toySolB‖ := by
      apply le_antisymm
      · exact hmin toySolA toySolA_mem_toySetA toySolB toySolB_mem_toySetB
      · exact (isBestApproxPair_iff.mp isBestApproxPair_toySol).2.2 x hx_mem y hy_mem
    have hsq200 : ‖x - y‖ ^ 2 = 200 := by
      rw [hnorm, norm_sq_toySolA_sub_toySolB]
    have hdecomp := toy_sq_decomp x y
    have hsq1 : (y.ofLp 0 - x.ofLp 0 - 10) ^ 2 = 0 := by
      nlinarith [sq_nonneg (y.ofLp 0 - x.ofLp 0 - 10), sq_nonneg (y.ofLp 1 - x.ofLp 1 - 10),
        hx.2.2.1, hy.2.2.1, hy.2.2.2]
    have hsq2 : (y.ofLp 1 - x.ofLp 1 - 10) ^ 2 = 0 := by
      nlinarith [sq_nonneg (y.ofLp 0 - x.ofLp 0 - 10), sq_nonneg (y.ofLp 1 - x.ofLp 1 - 10),
        hx.2.2.1, hy.2.2.1, hy.2.2.2]
    have heq1 : y.ofLp 0 - x.ofLp 0 - 10 = 0 := sq_eq_zero_iff.mp hsq1
    have heq2 : y.ofLp 1 - x.ofLp 1 - 10 = 0 := sq_eq_zero_iff.mp hsq2
    have hline1 : -y.ofLp 0 - 4 * y.ofLp 1 + 24 = 0 := by
      nlinarith [hx.2.2.1, hy.2.2.1, hy.2.2.2]
    have hline2 : -2 * y.ofLp 0 - y.ofLp 1 + 13 = 0 := by
      nlinarith [hx.2.2.1, hy.2.2.1, hy.2.2.2]
    constructor
    · apply WithLp.ofLp_injective
      ext i
      fin_cases i
      · dsimp only [Fin.zero_eta]
        simp only [toySolA, toyVec_ofLp_zero]
        linarith
      · dsimp only [Fin.mk_one]
        simp only [toySolA, toyVec_ofLp_one]
        linarith
    · apply WithLp.ofLp_injective
      ext i
      fin_cases i
      · dsimp only [Fin.zero_eta]
        simp only [toySolB, toyVec_ofLp_zero]
        linarith
      · dsimp only [Fin.mk_one]
        simp only [toySolB, toyVec_ofLp_one]
        linarith
  · rintro ⟨rfl, rfl⟩
    exact isBestApproxPair_toySol

end ToyExample

/-! ### Example 5.2 (`\label{eg:bigtoycvg}`, Equation `(5.4)`) -/

section BigToyExample

/-- The $i$-th halfspace $x_i \ge 5$ ($\langle -e_i, x \rangle \le -5$) defining
$A \subseteq \mathbb{R}^n$ in Example 5.2 (Equation `(5.4)`). -/
def boxHalfspacesA (n : ℕ) (i : Fin n) : Set (EuclideanSpace ℝ (Fin n)) :=
  halfspaceSet (-EuclideanSpace.single i (1 : ℝ)) (-5)

/-- The $i$-th halfspace $y_i \le -5$ ($\langle e_i, y \rangle \le -5$) defining
$B \subseteq \mathbb{R}^n$ in Example 5.2 (Equation `(5.4)`). -/
def boxHalfspacesB (n : ℕ) (i : Fin n) : Set (EuclideanSpace ℝ (Fin n)) :=
  halfspaceSet (EuclideanSpace.single i (1 : ℝ)) (-5)

/-- Box polyhedron $A = \{x \in \mathbb{R}^n \mid \forall i,\, x_i \ge 5\}$ in Example 5.2. -/
def boxSetA (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ i : Fin n, boxHalfspacesA n i

/-- Box polyhedron $B = \{y \in \mathbb{R}^n \mid \forall i,\, y_i \le -5\}$ in Example 5.2. -/
def boxSetB (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ i : Fin n, boxHalfspacesB n i

/-- Coordinate inequality characterization of `boxSetA n`. -/
theorem mem_boxSetA_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boxSetA n ↔ ∀ i : Fin n, 5 ≤ x.ofLp i := by
  unfold boxSetA boxHalfspacesA
  rw [Set.mem_iInter]
  refine forall_congr' fun i ↦ ?_
  rw [mem_halfspaceSet_iff, inner_neg_left, EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul]
  constructor <;> intro h <;> linarith

/-- Coordinate inequality characterization of `boxSetB n`. -/
theorem mem_boxSetB_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ boxSetB n ↔ ∀ i : Fin n, y.ofLp i ≤ -5 := by
  unfold boxSetB boxHalfspacesB
  rw [Set.mem_iInter]
  refine forall_congr' fun i ↦ ?_
  rw [mem_halfspaceSet_iff, EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul]

/-- Solution vector $\bar{x} = (5, \dots, 5) \in \mathbb{R}^n$ in Example 5.2. -/
def boxSolA (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ ↦ 5)

/-- Solution vector $\bar{y} = (-5, \dots, -5) \in \mathbb{R}^n$ in Example 5.2. -/
def boxSolB (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ ↦ -5)

/-- Solution pair $((5, \dots, 5), (-5, \dots, -5)) \in \mathbb{R}^n \times \mathbb{R}^n$ in
Example 5.2 (lines 1732–1733). -/
def boxSol (n : ℕ) : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  WithLp.toLp 2 (boxSolA n, boxSolB n)

/-- `boxSolA n` belongs to `boxSetA n`. -/
theorem boxSolA_mem_boxSetA (n : ℕ) : boxSolA n ∈ boxSetA n := by
  rw [mem_boxSetA_iff]
  intro _
  unfold boxSolA
  exact le_rfl

/-- `boxSolB n` belongs to `boxSetB n`. -/
theorem boxSolB_mem_boxSetB (n : ℕ) : boxSolB n ∈ boxSetB n := by
  rw [mem_boxSetB_iff]
  intro _
  unfold boxSolB
  exact le_rfl

/-- Squared distance $\|\bar{x} - \bar{y}\|^2 = 100 n$ for Example 5.2. -/
theorem norm_sq_boxSolA_sub_boxSolB (n : ℕ) : ‖boxSolA n - boxSolB n‖ ^ 2 = 100 * (n : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]
  unfold boxSolA boxSolB
  simp only [WithLp.ofLp_sub, Pi.sub_apply, sub_neg_eq_add, Real.norm_eq_abs, sq_abs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `((5, ..., 5), (-5, ..., -5))` is a best approximation pair for `(boxSetA n, boxSetB n)` in
Example 5.2. -/
theorem isBestApproxPair_boxSol (n : ℕ) :
    IsBestApproxPair (boxSetA n) (boxSetB n) (boxSolA n, boxSolB n) := by
  rw [isBestApproxPair_iff]
  refine ⟨boxSolA_mem_boxSetA n, boxSolB_mem_boxSetB n, fun a ha b hb ↦ ?_⟩
  rw [mem_boxSetA_iff] at ha
  rw [mem_boxSetB_iff] at hb
  have hsq : ‖boxSolA n - boxSolB n‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    rw [norm_sq_boxSolA_sub_boxSolB, PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ i : Fin n, (100 : ℝ) ≤ ‖(a - b).ofLp i‖ ^ 2 := by
      intro i
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [ha i, hb i]
    calc 100 * (n : ℝ) = ∑ _i : Fin n, (100 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i : Fin n, ‖(a - b).ofLp i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hterm i
  nlinarith [norm_nonneg (boxSolA n - boxSolB n), norm_nonneg (a - b)]

/-- Exact characterization of Example 5.2 (lines 1731–1733): `((5, ..., 5), (-5, ..., -5))` is
the **unique** best approximation pair for `(boxSetA n, boxSetB n)` for every `n : ℕ`. -/
theorem isBestApproxPair_boxSet_iff (n : ℕ) {x y : EuclideanSpace ℝ (Fin n)} :
    IsBestApproxPair (boxSetA n) (boxSetB n) (x, y) ↔ x = boxSolA n ∧ y = boxSolB n := by
  constructor
  · intro hxy
    obtain ⟨hx_mem, hy_mem, hmin⟩ := isBestApproxPair_iff.mp hxy
    have hx := mem_boxSetA_iff.mp hx_mem
    have hy := mem_boxSetB_iff.mp hy_mem
    have hnorm : ‖x - y‖ = ‖boxSolA n - boxSolB n‖ := by
      apply le_antisymm
      · exact hmin (boxSolA n) (boxSolA_mem_boxSetA n) (boxSolB n) (boxSolB_mem_boxSetB n)
      · exact (isBestApproxPair_iff.mp (isBestApproxPair_boxSol n)).2.2 x hx_mem y hy_mem
    have hsum_eq : ∑ i : Fin n, ‖(x - y).ofLp i‖ ^ 2 = ∑ _i : Fin n, (100 : ℝ) := by
      calc ∑ i : Fin n, ‖(x - y).ofLp i‖ ^ 2
          = ‖x - y‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 (x := x - y)).symm
        _ = ‖boxSolA n - boxSolB n‖ ^ 2 := by rw [hnorm]
        _ = 100 * (n : ℝ) := norm_sq_boxSolA_sub_boxSolB n
        _ = ∑ _i : Fin n, (100 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcoord : ∀ i : Fin n, x.ofLp i = 5 ∧ y.ofLp i = -5 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun i : Fin n ↦ ‖(x - y).ofLp i‖ ^ 2 - 100)
        (fun i _ ↦ by
          simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
          nlinarith [hx i, hy i])).mp (by rw [Finset.sum_sub_distrib, hsum_eq, sub_self])
      intro i
      have hi := hall i (Finset.mem_univ i)
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs] at hi
      exact ⟨by nlinarith [hx i, hy i], by nlinarith [hx i, hy i]⟩
    constructor
    · apply WithLp.ofLp_injective
      ext i
      exact (hcoord i).1
    · apply WithLp.ofLp_injective
      ext i
      exact (hcoord i).2
  · rintro ⟨rfl, rfl⟩
    exact isBestApproxPair_boxSol n

end BigToyExample

/-! ### Section 5.2: Unknown-Solution Merit Function (Equation `(5.5)`) -/

section UnknownSolutionMetric

variable {Y : Type*} [NormedAddCommGroup Y]

/-- Unknown-solution merit function
$D_\delta(x, y) := \|x - y\| + \frac{1}{\delta} \sum_{i \in I} d_{C_i}(x, y)$
from Equation `(5.5)` (`\label{e:unknownmetric}`). -/
def unknownSolMetric {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (δ : ℝ)
    (z : WithLp 2 (Y × Y)) : ℝ :=
  ‖z.ofLp.1 - z.ofLp.2‖ + δ⁻¹ * ∑ i : Fin m, Metric.infDist z (C i)

/-- Definitional unfolding of `unknownSolMetric`. -/
theorem unknownSolMetric_def {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (δ : ℝ)
    (z : WithLp 2 (Y × Y)) :
    unknownSolMetric C δ z =
      ‖z.ofLp.1 - z.ofLp.2‖ + δ⁻¹ * ∑ i : Fin m, Metric.infDist z (C i) := by
  unfold unknownSolMetric
  rfl

/-- Nonnegativity of `unknownSolMetric` for `0 ≤ δ`. -/
theorem unknownSolMetric_nonneg {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) {δ : ℝ} (hδ : 0 ≤ δ)
    (z : WithLp 2 (Y × Y)) :
    0 ≤ unknownSolMetric C δ z := by
  unfold unknownSolMetric
  have hsum : 0 ≤ ∑ i : Fin m, Metric.infDist z (C i) :=
    Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg
  exact add_nonneg (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hδ) hsum)

/-- On the feasible intersection $\bigcap_{i \in I} C_i$, the merit function $D_\delta(x, y)$
reduces identically to $\|x - y\|$. -/
theorem unknownSolMetric_eq_norm_of_mem {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (δ : ℝ)
    {z : WithLp 2 (Y × Y)} (hz : z ∈ ⋂ i : Fin m, C i) :
    unknownSolMetric C δ z = ‖z.ofLp.1 - z.ofLp.2‖ := by
  unfold unknownSolMetric
  rw [Set.mem_iInter] at hz
  have hzero : ∑ i : Fin m, Metric.infDist z (C i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Metric.infDist_zero_of_mem (hz i)
  rw [hzero, mul_zero, add_zero]

/-- On the feasible set $A \times B = \bigcap_{i \in I} (A_i \times B_i)$, minimizing
`unknownSolMetric` characterizes best approximation pairs. -/
theorem isBestApproxPair_iff_isMinOn_unknownSolMetric {m : ℕ}
    (A B : Fin m → Set Y) (δ : ℝ) {x y : Y}
    (hx : x ∈ ⋂ i : Fin m, A i) (hy : y ∈ ⋂ i : Fin m, B i) :
    IsBestApproxPair (⋂ i : Fin m, A i) (⋂ i : Fin m, B i) (x, y) ↔
      IsMinOn (unknownSolMetric (fun i ↦ prodSet (A i) (B i)) δ)
        (⋂ i : Fin m, prodSet (A i) (B i)) (WithLp.toLp 2 (x, y)) := by
  rw [isBestApproxPair_iff, isMinOn_iff]
  have hinter : (⋂ i : Fin m, prodSet (A i) (B i)) =
      prodSet (⋂ i : Fin m, A i) (⋂ i : Fin m, B i) :=
    iInter_prodSet A B
  have hxy_inter : WithLp.toLp 2 (x, y) ∈ ⋂ i : Fin m, prodSet (A i) (B i) := by
    rw [hinter, mem_prodSet_iff]
    exact ⟨hx, hy⟩
  rw [hinter]
  constructor
  · rintro ⟨_, _, hmin⟩ z hz
    rw [mem_prodSet_iff] at hz
    have hz_inter : z ∈ ⋂ i : Fin m, prodSet (A i) (B i) := by
      rw [hinter, mem_prodSet_iff]
      exact hz
    rw [unknownSolMetric_eq_norm_of_mem _ δ hxy_inter,
      unknownSolMetric_eq_norm_of_mem _ δ hz_inter]
    exact hmin z.ofLp.1 hz.1 z.ofLp.2 hz.2
  · intro hmin
    refine ⟨hx, hy, fun a ha b hb ↦ ?_⟩
    have hab_inter : WithLp.toLp 2 (a, b) ∈ ⋂ i : Fin m, prodSet (A i) (B i) := by
      rw [hinter, mem_prodSet_iff]
      exact ⟨ha, hb⟩
    have hab_prod : WithLp.toLp 2 (a, b) ∈ prodSet (⋂ i : Fin m, A i) (⋂ i : Fin m, B i) := by
      rw [mem_prodSet_iff]
      exact ⟨ha, hb⟩
    have hle := hmin (WithLp.toLp 2 (a, b)) hab_prod
    rw [unknownSolMetric_eq_norm_of_mem _ δ hxy_inter,
      unknownSolMetric_eq_norm_of_mem _ δ hab_inter] at hle
    exact hle

end UnknownSolutionMetric

/-! ### Section 5.3: Combining Constraints via Paired Halfspace Projections (`\label{sec:duo}`) -/

section PairedProjections

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Sequential projection $P_{H_2}(P_{H_1}(x))$ onto two halfspaces
$H_1 = \{y \mid \langle a_1, y \rangle \le b_1\}$ and
$H_2 = \{y \mid \langle a_2, y \rangle \le b_2\}$ (Section 5.3, `\label{sec:duo}`). -/
def pairedHalfspaceProj (a₁ : Y) (b₁ : ℝ) (a₂ : Y) (b₂ : ℝ) (x : Y) : Y :=
  halfspaceProj a₂ b₂ (halfspaceProj a₁ b₁ x)

/-- Exact paired projection formula (Section 5.3, `\label{sec:duo}`): when two halfspaces have
nonzero orthogonal normal vectors ($\langle a_1, a_2 \rangle = 0$), the orthogonal projector onto
their intersection equals the composition `pairedHalfspaceProj a₁ b₁ a₂ b₂`. -/
theorem convexProj_halfspaceSet_inter_of_inner_eq_zero [CompleteSpace Y]
    {a₁ a₂ : Y} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (horth : ⟪a₁, a₂⟫_ℝ = 0)
    (b₁ b₂ : ℝ) (x : Y) :
    convexProj (halfspaceSet a₁ b₁ ∩ halfspaceSet a₂ b₂) x =
      pairedHalfspaceProj a₁ b₁ a₂ b₂ x := by
  symm
  set H₁ := halfspaceSet a₁ b₁
  set H₂ := halfspaceSet a₂ b₂
  set p₁ := halfspaceProj a₁ b₁ x
  set p := pairedHalfspaceProj a₁ b₁ a₂ b₂ x
  have hp₁_eq : p₁ = convexProj H₁ x :=
    (convexProj_halfspaceSet ha₁ b₁ x).symm
  have hp_eq : p = convexProj H₂ p₁ :=
    (convexProj_halfspaceSet ha₂ b₂ p₁).symm
  have hp₁_mem : p₁ ∈ H₁ := by
    rw [hp₁_eq]
    exact convexProj_mem (nonempty_halfspaceSet ha₁ b₁) (isClosed_halfspaceSet a₁ b₁)
      (convex_halfspaceSet a₁ b₁) x
  have hp_mem₂ : p ∈ H₂ := by
    rw [hp_eq]
    exact convexProj_mem (nonempty_halfspaceSet ha₂ b₂) (isClosed_halfspaceSet a₂ b₂)
      (convex_halfspaceSet a₂ b₂) p₁
  have hp_sub_p₁ : p - p₁ = (-(max (⟪a₂, p₁⟫_ℝ - b₂) 0 / ‖a₂‖ ^ 2)) • a₂ := by
    change halfspaceProj a₂ b₂ p₁ - p₁ = _
    rw [halfspaceProj_def, max_comm]
    module
  have hp_mem₁ : p ∈ H₁ := by
    rw [mem_halfspaceSet_iff] at hp₁_mem ⊢
    have hinner : ⟪a₁, p⟫_ℝ = ⟪a₁, p₁⟫_ℝ := by
      have hsub : ⟪a₁, p - p₁⟫_ℝ = 0 := by
        rw [hp_sub_p₁, inner_smul_right, horth, mul_zero]
      rw [inner_sub_right] at hsub
      linarith
    linarith
  have hne_inter : (H₁ ∩ H₂).Nonempty := ⟨p, hp_mem₁, hp_mem₂⟩
  rw [eq_convexProj_iff hne_inter
    ((isClosed_halfspaceSet a₁ b₁).inter (isClosed_halfspaceSet a₂ b₂))
    ((convex_halfspaceSet a₁ b₁).inter (convex_halfspaceSet a₂ b₂))]
  refine ⟨⟨hp_mem₁, hp_mem₂⟩, fun z ⟨hz₁, hz₂⟩ ↦ ?_⟩
  have hx_sub_p₁ : x - p₁ = (max (⟪a₁, x⟫_ℝ - b₁) 0 / ‖a₁‖ ^ 2) • a₁ := by
    change x - halfspaceProj a₁ b₁ x = _
    rw [halfspaceProj_def, max_comm]
    abel
  have horth_steps : ⟪x - p₁, p - p₁⟫_ℝ = 0 := by
    rw [hx_sub_p₁, hp_sub_p₁, inner_smul_left, inner_smul_right, horth]
    simp
  have hstep1 : ⟪x - p₁, z - p₁⟫_ℝ ≤ 0 := by
    rw [hp₁_eq]
    exact inner_sub_convexProj_nonpos (nonempty_halfspaceSet ha₁ b₁) (isClosed_halfspaceSet a₁ b₁)
      (convex_halfspaceSet a₁ b₁) (x := x) (hz₁ : z ∈ halfspaceSet a₁ b₁)
  have hstep2 : ⟪p₁ - p, z - p⟫_ℝ ≤ 0 := by
    rw [hp_eq]
    exact inner_sub_convexProj_nonpos (nonempty_halfspaceSet ha₂ b₂) (isClosed_halfspaceSet a₂ b₂)
      (convex_halfspaceSet a₂ b₂) (x := p₁) (hz₂ : z ∈ halfspaceSet a₂ b₂)
  have hid : ⟪x - p, z - p⟫_ℝ =
      ⟪x - p₁, z - p₁⟫_ℝ - ⟪x - p₁, p - p₁⟫_ℝ + ⟪p₁ - p, z - p⟫_ℝ := by
    have hxp : x - p = (x - p₁) + (p₁ - p) := by abel
    have hzp : z - p = (z - p₁) - (p - p₁) := by abel
    calc ⟪x - p, z - p⟫_ℝ
        = ⟪x - p₁, z - p⟫_ℝ + ⟪p₁ - p, z - p⟫_ℝ := by rw [hxp, inner_add_left]
      _ = ⟪x - p₁, (z - p₁) - (p - p₁)⟫_ℝ + ⟪p₁ - p, z - p⟫_ℝ := by rw [hzp]
      _ = ⟪x - p₁, z - p₁⟫_ℝ - ⟪x - p₁, p - p₁⟫_ℝ + ⟪p₁ - p, z - p⟫_ℝ := by
          rw [inner_sub_right]
  linarith

end PairedProjections

end Papers.arxiv_2102_13194

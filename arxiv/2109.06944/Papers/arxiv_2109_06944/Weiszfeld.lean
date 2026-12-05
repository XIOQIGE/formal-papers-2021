module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler King, Michael Soltys, "Minimum Path
   Star Topology Algorithms for Weighted Regions and Obstacles", arXiv:2109.06944,
   https://arxiv.org/abs/2109.06944. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06944.Defs
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Weiszfeld's Algorithm and General Convergence (Section 5.1 / Appendix B)

This module formalizes the weighted geometric median problem and weighted Weiszfeld iteration from
Section 5.1 and Appendix B (Lemma 5.2 / Lemma B.1, `main.tex:292-302`, `593-610`) of
Tyler King and Michael Soltys, *Minimum Path Star Topology Algorithms for Weighted Regions and
Obstacles* (`arXiv:2109.06944`), unconditionally under standard Lean axioms.

## Main definitions

* `geometricMedianObj`: the weighted sum of Euclidean distances `∑ i, w i * dist q (c i)`.
* `IsGeometricMedian`: global optimality predicate `IsMinOn (geometricMedianObj c w) Set.univ q`.
* `weiszfeldDenom`, `weiszfeldStep`, `weiszfeldSeq`: the weighted Weiszfeld map and iterate
  sequence `q_{i+1} = (∑ n, (w n / ‖q_i - c n‖) • c n) / (∑ n, w n / ‖q_i - c n‖)`.
* `NotSupportedOnSingleEdge`: sharp geometric hypothesis that the positive-weight boundary nodes
  of a square `s` do not all lie on a single edge of `s`.
* `NonCollinearSupport`: non-collinearity of the positive-weight anchor points.

## Main results

* `weiszfeldStep_eq_multiplicity_sum`: exact equivalence between the weighted Weiszfeld formula
  and the integer-multiplicity sum (`main.tex:607-609`).
* `weiszfeld_hits_boundary_node_counterexample`: compiling counterexample on the unit square
  `[-1, 1]²` showing that if positive-weight nodes lie on a single edge (e.g. weights
  `(1, 1, 1, 0, 0, 0, 0, 0)` on the top edge), starting strictly inside at `(0, 0)` hits the
  boundary node `(0, 1)` in one step (clarifying `main.tex:604`).
* `weiszfeldSeq_mem_openInterior`: under `NotSupportedOnSingleEdge s w`, every Weiszfeld iterate
  from any `q₀ ∈ s.openInterior` remains in `s.openInterior` and never hits any boundary node.
* `weiszfeld_descent_ineq`: strict MM majorizer descent
  `f(q) - f(T q) ≥ (W(q) / 2) * dist q (T q) ^ 2`.
* `weiszfeld_mapClusterPt_isGeometricMedian`: Kuhn–Ostresh cluster-point optimality theorem
  showing every cluster point of a non-hitting Weiszfeld sequence is a geometric median.
* `weiszfeld_tendsto_unique_geometricMedian`: global convergence to the unique geometric median
  under non-collinearity and non-hitting iterates.
-/

public section

namespace Papers.arxiv_2109_06944

open scoped RealInnerProductSpace Topology
open Filter Set

/-! ### Definitions: Weighted Geometric Median and Weiszfeld Iteration -/

/-- Weighted geometric median objective `f(q) = ∑ i, w i * ‖q - c i‖` (`main.tex:293`). -/
public noncomputable def geometricMedianObj {m : ℕ} (c : Fin m → Plane) (w : Fin m → ℝ)
    (q : Plane) : ℝ :=
  ∑ i : Fin m, w i * dist q (c i)

public theorem geometricMedianObj_eq {m : ℕ} (c : Fin m → Plane) (w : Fin m → ℝ) (q : Plane) :
    geometricMedianObj c w q = ∑ i : Fin m, w i * dist q (c i) := by rfl

/-- `q` is a geometric median of anchor points `c` with weights `w` if it globally minimizes
`geometricMedianObj c w` over `Plane` (`main.tex:293`). -/
public def IsGeometricMedian {m : ℕ} (c : Fin m → Plane) (w : Fin m → ℝ) (q : Plane) : Prop :=
  IsMinOn (geometricMedianObj c w) Set.univ q

public theorem isGeometricMedian_iff {m : ℕ} (c : Fin m → Plane) (w : Fin m → ℝ) (q : Plane) :
    IsGeometricMedian c w q ↔ ∀ y : Plane, geometricMedianObj c w q ≤ geometricMedianObj c w y := by
  simp [IsGeometricMedian, IsMinOn, IsMinFilter]

/-- Denominator `W(q) = ∑ i, w i / dist q (c i)` of the weighted Weiszfeld step. -/
public noncomputable def weiszfeldDenom {m : ℕ} (c : Fin m → Plane) (w : Fin m → ℝ)
    (q : Plane) : ℝ :=
  ∑ i : Fin m, w i / dist q (c i)

public theorem weiszfeldDenom_eq {m : ℕ} (c : Fin m → Plane) (w : Fin m → ℝ) (q : Plane) :
    weiszfeldDenom c w q = ∑ i : Fin m, w i / dist q (c i) := by rfl

/-- One step of weighted Weiszfeld's algorithm (`main.tex:299`, `596`). -/
public noncomputable def weiszfeldStep {m : ℕ} (c : Fin m → Plane) (w : Fin m → ℝ)
    (q : Plane) : Plane :=
  (weiszfeldDenom c w q)⁻¹ • ∑ i : Fin m, (w i / dist q (c i)) • c i

public theorem weiszfeldStep_eq {m : ℕ} (c : Fin m → Plane) (w : Fin m → ℝ) (q : Plane) :
    weiszfeldStep c w q =
      (weiszfeldDenom c w q)⁻¹ • ∑ i : Fin m, (w i / dist q (c i)) • c i := by rfl

/-- Iterate sequence `q_k` of weighted Weiszfeld's algorithm starting from `q₀`. -/
public noncomputable def weiszfeldSeq {m : ℕ} (c : Fin m → Plane) (w : Fin m → ℝ)
    (q₀ : Plane) : ℕ → Plane :=
  fun k ↦ (weiszfeldStep c w)^[k] q₀

@[simp]
public theorem weiszfeldSeq_zero {m : ℕ} (c : Fin m → Plane) (w : Fin m → ℝ) (q₀ : Plane) :
    weiszfeldSeq c w q₀ 0 = q₀ := by rfl

@[simp]
public theorem weiszfeldSeq_succ {m : ℕ} (c : Fin m → Plane) (w : Fin m → ℝ) (q₀ : Plane)
    (k : ℕ) :
    weiszfeldSeq c w q₀ (k + 1) = weiszfeldStep c w (weiszfeldSeq c w q₀ k) :=
  Function.iterate_succ_apply' (weiszfeldStep c w) k q₀

/-- Multiplicity-sum identity from Appendix B (`main.tex:607-609`): repeating each point `c i`
`w i` times (for integer path counts `w : Fin m → ℕ`) produces the exact weighted Weiszfeld step. -/
public theorem weiszfeldStep_eq_multiplicity_sum {m : ℕ} (c : Fin m → Plane) (w : Fin m → ℕ)
    (q : Plane) :
    (∑ i : Fin m, ∑ _ : Fin (w i), (1 / dist q (c i)))⁻¹ •
        (∑ i : Fin m, ∑ _ : Fin (w i), (1 / dist q (c i)) • c i) =
      weiszfeldStep c (fun i ↦ (w i : ℝ)) q := by
  have hden : (∑ i : Fin m, ∑ _ : Fin (w i), (1 / dist q (c i))) =
      weiszfeldDenom c (fun i ↦ (w i : ℝ)) q := by
    rw [weiszfeldDenom_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hnum : (∑ i : Fin m, ∑ _ : Fin (w i), (1 / dist q (c i)) • c i) =
      ∑ i : Fin m, ((w i : ℝ) / dist q (c i)) • c i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    congr 1
    ring
  rw [weiszfeldStep_eq, hden, hnum]

/-! ### Counterexample to Single-Edge Non-Hitting Claim (`main.tex:604`) -/

/-- Counterexample (`main.tex:297-302`, `604`): on the unit square `s = [-1, 1]²` with integer
weights `w = (1, 1, 1, 0, 0, 0, 0, 0)` on the top edge `(-1, 1), (0, 1), (1, 1)` and interior
starting point `q₀ = (0, 0) ∈ s.openInterior`, the very first Weiszfeld iterate hits the
positive-weight boundary node `s.boundaryNodes 1 = (0, 1)`. -/
public theorem weiszfeld_hits_boundary_node_counterexample :
    ∃ (s : AxisSquare) (w : Fin 8 → ℝ) (q₀ : Plane),
      (∀ i, 0 ≤ w i) ∧
      0 < ∑ i, w i ∧
      q₀ ∈ s.openInterior ∧
      0 < w 1 ∧
      weiszfeldSeq s.boundaryNodes w q₀ 1 = s.boundaryNodes 1 := by
  let s : AxisSquare := ⟨0, 1, zero_lt_one⟩
  let w : Fin 8 → ℝ := fun i ↦ if i.1 < 3 then 1 else 0
  refine ⟨s, w, 0, ?_, ?_, s.center_mem_openInterior, ?_, ?_⟩
  · intro i; dsimp only [w]; split_ifs <;> norm_num
  · rw [Fin.sum_univ_eight]; norm_num [w]
  · norm_num [w]
  · rw [weiszfeldSeq_succ, weiszfeldSeq_zero]
    have hx0 : s.boundaryNodes 0 0 = -1 := by
      rw [s.boundaryNodes_zero_coord, AxisSquare.boundaryOffsetInt_zero_eq]; simp [s]
    have hx1 : s.boundaryNodes 1 0 = 0 := by
      rw [s.boundaryNodes_zero_coord, AxisSquare.boundaryOffsetInt_one_eq]; simp [s]
    have hx2 : s.boundaryNodes 2 0 = 1 := by
      rw [s.boundaryNodes_zero_coord, AxisSquare.boundaryOffsetInt_two_eq]; simp [s]
    have hy0 : s.boundaryNodes 0 1 = 1 := by
      rw [s.boundaryNodes_one_coord, AxisSquare.boundaryOffsetInt_zero_eq]; simp [s]
    have hy1 : s.boundaryNodes 1 1 = 1 := by
      rw [s.boundaryNodes_one_coord, AxisSquare.boundaryOffsetInt_one_eq]; simp [s]
    have hy2 : s.boundaryNodes 2 1 = 1 := by
      rw [s.boundaryNodes_one_coord, AxisSquare.boundaryOffsetInt_two_eq]; simp [s]
    have hd0 : dist (0 : Plane) (s.boundaryNodes 0) = Real.sqrt 2 := by
      rw [dist_eq_norm, zero_sub, norm_neg]
      have hsq : ‖s.boundaryNodes 0‖ ^ 2 = 2 := by
        rw [plane_norm_sq_eq, hx0, hy0]; norm_num
      nlinarith [norm_nonneg (s.boundaryNodes 0), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_nonneg 2]
    have hd1 : dist (0 : Plane) (s.boundaryNodes 1) = 1 := by
      rw [dist_eq_norm, zero_sub, norm_neg]
      have hsq : ‖s.boundaryNodes 1‖ ^ 2 = 1 := by
        rw [plane_norm_sq_eq, hx1, hy1]; norm_num
      nlinarith [norm_nonneg (s.boundaryNodes 1)]
    have hd2 : dist (0 : Plane) (s.boundaryNodes 2) = Real.sqrt 2 := by
      rw [dist_eq_norm, zero_sub, norm_neg]
      have hsq : ‖s.boundaryNodes 2‖ ^ 2 = 2 := by
        rw [plane_norm_sq_eq, hx2, hy2]; norm_num
      nlinarith [norm_nonneg (s.boundaryNodes 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_nonneg 2]
    have hW : weiszfeldDenom s.boundaryNodes w 0 = 2 / Real.sqrt 2 + 1 := by
      rw [weiszfeldDenom_eq, Fin.sum_univ_eight]
      simp only [w, hd0, hd1, hd2]
      have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2
      norm_num
      field_simp [hne2]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hWpos : 0 < 2 / Real.sqrt 2 + 1 := by positivity
    have hWne : 2 / Real.sqrt 2 + 1 ≠ 0 := ne_of_gt hWpos
    have hsum_coord : ∀ j : Fin 2,
        (weiszfeldStep s.boundaryNodes w 0) j =
          (2 / Real.sqrt 2 + 1)⁻¹ *
            ((1 / Real.sqrt 2) * s.boundaryNodes 0 j +
              s.boundaryNodes 1 j +
              (1 / Real.sqrt 2) * s.boundaryNodes 2 j) := by
      intro j
      rw [weiszfeldStep_eq, hW, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, hd0, hd1, hd2]
      norm_num
    apply plane_ext
    · rw [hsum_coord 0, hx0, hx1, hx2]
      ring
    · rw [hsum_coord 1, hy0, hy1, hy2]
      field_simp [hWne]
      ring

/-! ### Sharp Edge-Support Hypothesis and Interior Invariance on a Square -/

/-- Sharp non-degeneracy condition for weighted Weiszfeld iteration on a square `s`: the
positive-weight boundary nodes are not all contained in a single edge of `s`. -/
public def NotSupportedOnSingleEdge (s : AxisSquare) (w : Fin 8 → ℝ) : Prop :=
  (∃ i, 0 < w i ∧ s.boundaryNodes i 0 < s.center 0 + s.halfSide) ∧
  (∃ i, 0 < w i ∧ s.center 0 - s.halfSide < s.boundaryNodes i 0) ∧
  (∃ i, 0 < w i ∧ s.boundaryNodes i 1 < s.center 1 + s.halfSide) ∧
  (∃ i, 0 < w i ∧ s.center 1 - s.halfSide < s.boundaryNodes i 1)

/-- Characterization of `NotSupportedOnSingleEdge` in terms of the four edge inequalities. -/
public theorem notSupportedOnSingleEdge_iff (s : AxisSquare) (w : Fin 8 → ℝ) :
    NotSupportedOnSingleEdge s w ↔
      (∃ i, 0 < w i ∧ s.boundaryNodes i 0 < s.center 0 + s.halfSide) ∧
      (∃ i, 0 < w i ∧ s.center 0 - s.halfSide < s.boundaryNodes i 0) ∧
      (∃ i, 0 < w i ∧ s.boundaryNodes i 1 < s.center 1 + s.halfSide) ∧
      (∃ i, 0 < w i ∧ s.center 1 - s.halfSide < s.boundaryNodes i 1) := by
  rfl

public theorem weiszfeldDenom_pos {m : ℕ} {c : Fin m → Plane} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) {q : Plane}
    (hne : ∀ i, 0 < w i → q ≠ c i) :
    0 < weiszfeldDenom c w q := by
  obtain ⟨i₀, hi₀⟩ := hpos
  have hterm : 0 < w i₀ / dist q (c i₀) :=
    div_pos hi₀ (dist_pos.mpr (hne i₀ hi₀))
  have hnonneg : ∀ i, 0 ≤ w i / dist q (c i) := fun i ↦
    div_nonneg (hw i) dist_nonneg
  rw [weiszfeldDenom_eq]
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ i₀))

/-- Helper: coordinate extraction for a `Finset.sum` in `Plane`. -/
private theorem plane_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Plane) (j : Fin 2) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, (f i) j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Under `NotSupportedOnSingleEdge s w`, one Weiszfeld step preserves `s.openInterior`. -/
public theorem weiszfeldStep_mem_openInterior {s : AxisSquare} {w : Fin 8 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hedge : NotSupportedOnSingleEdge s w) {q : Plane}
    (hq : q ∈ s.openInterior) :
    weiszfeldStep s.boundaryNodes w q ∈ s.openInterior := by
  obtain ⟨⟨iR, hwR, hxR⟩, ⟨iL, hwL, hxL⟩, ⟨iT, hwT, hyT⟩, ⟨iB, hwB, hyB⟩⟩ := hedge
  have hne : ∀ i, 0 < w i → q ≠ s.boundaryNodes i := fun i _ ↦
    s.ne_boundaryNodes_of_mem_openInterior hq i
  have hWpos : 0 < weiszfeldDenom s.boundaryNodes w q :=
    weiszfeldDenom_pos hw ⟨iR, hwR⟩ hne
  let α : Fin 8 → ℝ := fun i ↦ w i / dist q (s.boundaryNodes i)
  have hα_nonneg : ∀ i, 0 ≤ α i := fun i ↦ div_nonneg (hw i) dist_nonneg
  have hα_sum : ∑ i : Fin 8, α i = weiszfeldDenom s.boundaryNodes w q := by
    rw [weiszfeldDenom_eq]
  have hcoord : ∀ j : Fin 2,
      weiszfeldStep s.boundaryNodes w q j =
        (∑ i : Fin 8, α i * s.boundaryNodes i j) / weiszfeldDenom s.boundaryNodes w q := by
    intro j
    rw [weiszfeldStep_eq, PiLp.smul_apply, smul_eq_mul, plane_finset_sum_apply, div_eq_inv_mul]
    congr 1
  have hbound : ∀ i : Fin 8,
      s.center 0 - s.halfSide ≤ s.boundaryNodes i 0 ∧
      s.boundaryNodes i 0 ≤ s.center 0 + s.halfSide ∧
      s.center 1 - s.halfSide ≤ s.boundaryNodes i 1 ∧
      s.boundaryNodes i 1 ≤ s.center 1 + s.halfSide := fun i ↦ by
    have hm := (s.mem_closedSquare_iff _).mp (s.boundaryNodes_mem_closedSquare i)
    have h0 := abs_le.mp hm.1
    have h1 := abs_le.mp hm.2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hαR : 0 < α iR := div_pos hwR (dist_pos.mpr (hne iR hwR))
  have hαL : 0 < α iL := div_pos hwL (dist_pos.mpr (hne iL hwL))
  have hαT : 0 < α iT := div_pos hwT (dist_pos.mpr (hne iT hwT))
  have hαB : 0 < α iB := div_pos hwB (dist_pos.mpr (hne iB hwB))
  have hx_lt : weiszfeldStep s.boundaryNodes w q 0 < s.center 0 + s.halfSide := by
    rw [hcoord 0, div_lt_iff₀ hWpos, ← hα_sum, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨iR, Finset.mem_univ _, ?_⟩
    · rw [mul_comm (s.center 0 + s.halfSide)]
      exact mul_le_mul_of_nonneg_left (hbound i).2.1 (hα_nonneg i)
    · rw [mul_comm (s.center 0 + s.halfSide)]
      exact mul_lt_mul_of_pos_left hxR hαR
  have hx_gt : s.center 0 - s.halfSide < weiszfeldStep s.boundaryNodes w q 0 := by
    rw [hcoord 0, lt_div_iff₀ hWpos, ← hα_sum, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨iL, Finset.mem_univ _, ?_⟩
    · rw [mul_comm (s.center 0 - s.halfSide)]
      exact mul_le_mul_of_nonneg_left (hbound i).1 (hα_nonneg i)
    · rw [mul_comm (s.center 0 - s.halfSide)]
      exact mul_lt_mul_of_pos_left hxL hαL
  have hy_lt : weiszfeldStep s.boundaryNodes w q 1 < s.center 1 + s.halfSide := by
    rw [hcoord 1, div_lt_iff₀ hWpos, ← hα_sum, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨iT, Finset.mem_univ _, ?_⟩
    · rw [mul_comm (s.center 1 + s.halfSide)]
      exact mul_le_mul_of_nonneg_left (hbound i).2.2.2 (hα_nonneg i)
    · rw [mul_comm (s.center 1 + s.halfSide)]
      exact mul_lt_mul_of_pos_left hyT hαT
  have hy_gt : s.center 1 - s.halfSide < weiszfeldStep s.boundaryNodes w q 1 := by
    rw [hcoord 1, lt_div_iff₀ hWpos, ← hα_sum, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨iB, Finset.mem_univ _, ?_⟩
    · rw [mul_comm (s.center 1 - s.halfSide)]
      exact mul_le_mul_of_nonneg_left (hbound i).2.2.1 (hα_nonneg i)
    · rw [mul_comm (s.center 1 - s.halfSide)]
      exact mul_lt_mul_of_pos_left hyB hαB
  rw [s.mem_openInterior_iff]
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Under `NotSupportedOnSingleEdge s w`, the entire Weiszfeld sequence starting in
`s.openInterior` stays in `s.openInterior` and never hits any boundary node. -/
public theorem weiszfeldSeq_mem_openInterior {s : AxisSquare} {w : Fin 8 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hedge : NotSupportedOnSingleEdge s w) {q₀ : Plane}
    (hq₀ : q₀ ∈ s.openInterior) (k : ℕ) :
    weiszfeldSeq s.boundaryNodes w q₀ k ∈ s.openInterior := by
  induction k with
  | zero => exact hq₀
  | succ k ih =>
    rw [weiszfeldSeq_succ]
    exact weiszfeldStep_mem_openInterior hw hedge ih

/-! ### MM Majorizer Descent and Square-Summable Steps -/

/-- Exact MM majorizer descent inequality for weighted Weiszfeld's algorithm:
`f(q) - f(T q) ≥ (W(q) / 2) * dist q (T q) ^ 2`. -/
public theorem weiszfeld_descent_ineq {m : ℕ} {c : Fin m → Plane} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) {q : Plane}
    (hne : ∀ i, 0 < w i → q ≠ c i) :
    (weiszfeldDenom c w q / 2) * dist q (weiszfeldStep c w q) ^ 2 ≤
      geometricMedianObj c w q - geometricMedianObj c w (weiszfeldStep c w q) := by
  let Tq : Plane := weiszfeldStep c w q
  let W : ℝ := weiszfeldDenom c w q
  have hWpos : 0 < W := weiszfeldDenom_pos hw hpos hne
  let Q : Plane → ℝ := fun y ↦
    (1 / 2) * ∑ i : Fin m, w i * (dist y (c i) ^ 2 / dist q (c i) + dist q (c i))
  have hQq : Q q = geometricMedianObj c w q := by
    rw [geometricMedianObj_eq]
    dsimp only [Q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hw i) with hw0 | hwi
    · simp [← hw0]
    · have hdne : dist q (c i) ≠ 0 := ne_of_gt (dist_pos.mpr (hne i hwi))
      field_simp [hdne]
      ring
  have hf_le_Q : ∀ y : Plane, geometricMedianObj c w y ≤ Q y := by
    intro y
    rw [geometricMedianObj_eq]
    dsimp only [Q]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hw i) with hw0 | hwi
    · simp [← hw0]
    · have hdpos : 0 < dist q (c i) := dist_pos.mpr (hne i hwi)
      have hamgm : 2 * dist y (c i) ≤ dist y (c i) ^ 2 / dist q (c i) + dist q (c i) := by
        rw [← mul_le_mul_iff_left₀ hdpos]
        have hne_d : dist q (c i) ≠ 0 := ne_of_gt hdpos
        have hsq : 0 ≤ (dist y (c i) - dist q (c i)) ^ 2 := sq_nonneg _
        have hmul : (dist y (c i) ^ 2 / dist q (c i) + dist q (c i)) * dist q (c i) =
            dist y (c i) ^ 2 + dist q (c i) ^ 2 := by
          field_simp [hne_d]
        rw [hmul]
        nlinarith
      nlinarith
  have horth : ∑ i : Fin m, (w i / dist q (c i)) * ⟪q - Tq, Tq - c i⟫ = 0 := by
    have hsum : ∑ i : Fin m, (w i / dist q (c i)) • (Tq - c i) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      change W • Tq - ∑ i : Fin m, (w i / dist q (c i)) • c i = 0
      dsimp only [Tq, W]
      rw [weiszfeldStep_eq, smul_smul, mul_inv_cancel₀ (ne_of_gt hWpos), one_smul, sub_self]
    calc
      ∑ i : Fin m, (w i / dist q (c i)) * ⟪q - Tq, Tq - c i⟫
          = ∑ i : Fin m, ⟪q - Tq, (w i / dist q (c i)) • (Tq - c i)⟫ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_smul_right]
      _ = ⟪q - Tq, ∑ i : Fin m, (w i / dist q (c i)) • (Tq - c i)⟫ := by
            rw [inner_sum]
      _ = 0 := by rw [hsum, inner_zero_right]
  have hQdiff : Q q - Q Tq = (W / 2) * dist q Tq ^ 2 := by
    dsimp only [Q]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hterm :
        ∑ i : Fin m,
          (w i * (dist q (c i) ^ 2 / dist q (c i) + dist q (c i)) -
            w i * (dist Tq (c i) ^ 2 / dist q (c i) + dist q (c i))) =
        ∑ i : Fin m,
          ((w i / dist q (c i)) * dist q Tq ^ 2 +
            2 * ((w i / dist q (c i)) * ⟪q - Tq, Tq - c i⟫)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : dist q (c i) ^ 2 - dist Tq (c i) ^ 2 =
          dist q Tq ^ 2 + 2 * ⟪q - Tq, Tq - c i⟫ := by
        simp only [dist_eq_norm]
        have hsplit : q - c i = (q - Tq) + (Tq - c i) := by abel
        rw [hsplit, norm_add_sq_real]
        ring
      calc
        w i * (dist q (c i) ^ 2 / dist q (c i) + dist q (c i)) -
            w i * (dist Tq (c i) ^ 2 / dist q (c i) + dist q (c i))
            = (w i / dist q (c i)) * (dist q (c i) ^ 2 - dist Tq (c i) ^ 2) := by ring
        _ = (w i / dist q (c i)) * (dist q Tq ^ 2 + 2 * ⟪q - Tq, Tq - c i⟫) := by rw [hsq]
        _ = (w i / dist q (c i)) * dist q Tq ^ 2 +
              2 * ((w i / dist q (c i)) * ⟪q - Tq, Tq - c i⟫) := by ring
    rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, horth, mul_zero,
      add_zero]
    change (1 / 2) * (W * dist q Tq ^ 2) = (W / 2) * dist q Tq ^ 2
    ring
  linarith [hQq, hf_le_Q Tq, hQdiff]

/-- Every Weiszfeld step lands inside `convexHull ℝ (Set.range c)`. -/
public theorem weiszfeldStep_mem_convexHull {m : ℕ} {c : Fin m → Plane} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) {q : Plane}
    (hne : ∀ i, 0 < w i → q ≠ c i) :
    weiszfeldStep c w q ∈ convexHull ℝ (Set.range c) := by
  have hWpos : 0 < weiszfeldDenom c w q := weiszfeldDenom_pos hw hpos hne
  let lam : Fin m → ℝ := fun i ↦ (w i / dist q (c i)) / weiszfeldDenom c w q
  have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i ↦
    div_nonneg (div_nonneg (hw i) dist_nonneg) hWpos.le
  have hlam_sum : ∑ i : Fin m, lam i = 1 := by
    dsimp only [lam]
    rw [← Finset.sum_div, ← weiszfeldDenom_eq]
    exact div_self (ne_of_gt hWpos)
  have hlam_eq : ∑ i : Fin m, lam i • c i = weiszfeldStep c w q := by
    rw [weiszfeldStep_eq]
    simp only [lam, div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
  rw [← convexHullOfPoints_eq_convexHull, mem_convexHullOfPoints_iff]
  exact ⟨lam, hlam_nonneg, hlam_sum, hlam_eq⟩

/-- Step sizes `dist (q_k) (q_{k+1})` of any non-hitting Weiszfeld sequence converge to `0`. -/
public theorem weiszfeld_tendsto_step_zero {m : ℕ} {c : Fin m → Plane} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) {q₀ : Plane}
    (hne : ∀ k i, 0 < w i → weiszfeldSeq c w q₀ k ≠ c i) :
    Tendsto (fun k ↦ dist (weiszfeldSeq c w q₀ k) (weiszfeldSeq c w q₀ (k + 1))) atTop (𝓝 0) := by
  have hKcomp : IsCompact (convexHull ℝ (Set.range c)) :=
    (Set.finite_range c).isCompact_convexHull (𝕜 := ℝ)
  have hKbdd : Bornology.IsBounded (insert q₀ (convexHull ℝ (Set.range c))) :=
    (hKcomp.isBounded).insert q₀
  rw [Metric.isBounded_iff] at hKbdd
  obtain ⟨D, hD⟩ := hKbdd
  let R : ℝ := max D 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right D 1)
  have hseq_mem : ∀ k, weiszfeldSeq c w q₀ k ∈ insert q₀ (convexHull ℝ (Set.range c)) := by
    intro k
    cases k with
    | zero => exact Set.mem_insert _ _
    | succ k =>
      rw [weiszfeldSeq_succ]
      exact Set.mem_insert_of_mem _
        (weiszfeldStep_mem_convexHull hw hpos (fun i hi ↦ hne k i hi))
  have hc_mem : ∀ i, c i ∈ insert q₀ (convexHull ℝ (Set.range c)) := fun i ↦
    Set.mem_insert_of_mem _ (subset_convexHull ℝ _ (Set.mem_range_self i))
  have hW_ge : ∀ k, (∑ i, w i) / R ≤ weiszfeldDenom c w (weiszfeldSeq c w q₀ k) := by
    intro k
    rw [weiszfeldDenom_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hw i) with hw0 | hwi
    · simp [← hw0]
    · have hdpos : 0 < dist (weiszfeldSeq c w q₀ k) (c i) :=
        dist_pos.mpr (hne k i hwi)
      have hdle : dist (weiszfeldSeq c w q₀ k) (c i) ≤ R :=
        (hD (hseq_mem k) (hc_mem i)).trans (le_max_left D 1)
      exact div_le_div_of_nonneg_left (hw i) hdpos hdle
  obtain ⟨i₀, hi₀⟩ := hpos
  have hsumw_pos : 0 < ∑ i, w i :=
    lt_of_lt_of_le hi₀ (Finset.single_le_sum (fun i _ ↦ hw i) (Finset.mem_univ i₀))
  let c₀ : ℝ := (∑ i, w i) / (2 * R)
  have hc₀_pos : 0 < c₀ := by positivity
  have hstep_le : ∀ k,
      c₀ * dist (weiszfeldSeq c w q₀ k) (weiszfeldSeq c w q₀ (k + 1)) ^ 2 ≤
        geometricMedianObj c w (weiszfeldSeq c w q₀ k) -
          geometricMedianObj c w (weiszfeldSeq c w q₀ (k + 1)) := by
    intro k
    have hdesc := weiszfeld_descent_ineq hw ⟨i₀, hi₀⟩ (fun i hi ↦ hne k i hi)
    have hWk : c₀ ≤ weiszfeldDenom c w (weiszfeldSeq c w q₀ k) / 2 := by
      have h1 := hW_ge k
      have hdiv : c₀ = ((∑ i, w i) / R) / 2 := by dsimp only [c₀]; ring
      rw [hdiv]
      linarith
    rw [weiszfeldSeq_succ]
    calc
      c₀ * dist (weiszfeldSeq c w q₀ k) (weiszfeldStep c w (weiszfeldSeq c w q₀ k)) ^ 2
          ≤ (weiszfeldDenom c w (weiszfeldSeq c w q₀ k) / 2) *
              dist (weiszfeldSeq c w q₀ k) (weiszfeldStep c w (weiszfeldSeq c w q₀ k)) ^ 2 :=
            mul_le_mul_of_nonneg_right hWk (sq_nonneg _)
      _ ≤ geometricMedianObj c w (weiszfeldSeq c w q₀ k) -
            geometricMedianObj c w (weiszfeldStep c w (weiszfeldSeq c w q₀ k)) := hdesc
  have hf_nonneg : ∀ x, 0 ≤ geometricMedianObj c w x := fun x ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) dist_nonneg
  have hpartial : ∀ n : ℕ,
      ∑ k ∈ Finset.range n,
          dist (weiszfeldSeq c w q₀ k) (weiszfeldSeq c w q₀ (k + 1)) ^ 2 ≤
        geometricMedianObj c w q₀ / c₀ := by
    intro n
    rw [le_div_iff₀ hc₀_pos, mul_comm, Finset.mul_sum]
    calc
      ∑ k ∈ Finset.range n,
          c₀ * dist (weiszfeldSeq c w q₀ k) (weiszfeldSeq c w q₀ (k + 1)) ^ 2
          ≤ ∑ k ∈ Finset.range n,
              (geometricMedianObj c w (weiszfeldSeq c w q₀ k) -
                geometricMedianObj c w (weiszfeldSeq c w q₀ (k + 1))) :=
            Finset.sum_le_sum fun k _ ↦ hstep_le k
      _ = geometricMedianObj c w (weiszfeldSeq c w q₀ 0) -
            geometricMedianObj c w (weiszfeldSeq c w q₀ n) := by
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Finset.sum_range_succ, ih]
              ring
      _ ≤ geometricMedianObj c w q₀ := by
            simp only [weiszfeldSeq_zero]
            linarith [hf_nonneg (weiszfeldSeq c w q₀ n)]
  have hsummable :
      Summable (fun k ↦ dist (weiszfeldSeq c w q₀ k) (weiszfeldSeq c w q₀ (k + 1)) ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hpartial
  have hsq_zero :
      Tendsto (fun k ↦ dist (weiszfeldSeq c w q₀ k) (weiszfeldSeq c w q₀ (k + 1)) ^ 2)
        atTop (𝓝 0) :=
    hsummable.tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  simp only [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k ↦ ?_
  exact Real.sqrt_sq dist_nonneg

/-! ### Optimality Conditions and Kuhn–Ostresh Cluster-Point Theorem -/

/-- Any non-node fixed point `weiszfeldStep c w x = x` is a global geometric median. -/
public theorem isGeometricMedian_of_weiszfeldStep_eq {m : ℕ} {c : Fin m → Plane} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) {x : Plane}
    (hne : ∀ i, 0 < w i → x ≠ c i) (hfix : weiszfeldStep c w x = x) :
    IsGeometricMedian c w x := by
  have hWpos : 0 < weiszfeldDenom c w x := weiszfeldDenom_pos hw hpos hne
  have hgrad : ∑ i : Fin m, (w i / dist x (c i)) • (x - c i) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    change weiszfeldDenom c w x • x - ∑ i : Fin m, (w i / dist x (c i)) • c i = 0
    have h1 : weiszfeldDenom c w x • weiszfeldStep c w x =
        ∑ i : Fin m, (w i / dist x (c i)) • c i := by
      rw [weiszfeldStep_eq, smul_smul, mul_inv_cancel₀ (ne_of_gt hWpos), one_smul]
    rw [hfix] at h1
    rw [h1, sub_self]
  rw [isGeometricMedian_iff]
  intro y
  have hcs : ∀ i : Fin m,
      w i * dist x (c i) + ⟪(w i / dist x (c i)) • (x - c i), y - x⟫ ≤ w i * dist y (c i) := by
    intro i
    rcases eq_or_lt_of_le (hw i) with hw0 | hwi
    · simp [← hw0]
    · have hdpos : 0 < ‖x - c i‖ := by
        rw [← dist_eq_norm]; exact dist_pos.mpr (hne i hwi)
      have h1 : ⟪x - c i, y - c i⟫ ≤ ‖x - c i‖ * ‖y - c i‖ := real_inner_le_norm _ _
      have hsplit : y - c i = (y - x) + (x - c i) := by abel
      have h1' : ⟪x - c i, y - x⟫ + ‖x - c i‖ ^ 2 ≤ ‖x - c i‖ * ‖y - c i‖ := by
        calc
          ⟪x - c i, y - x⟫ + ‖x - c i‖ ^ 2 = ⟪x - c i, (y - x) + (x - c i)⟫ := by
            rw [inner_add_right, real_inner_self_eq_norm_sq]
          _ = ⟪x - c i, y - c i⟫ := by rw [← hsplit]
          _ ≤ ‖x - c i‖ * ‖y - c i‖ := h1
      rw [inner_smul_left]
      simp only [conj_trivial, dist_eq_norm]
      have h2 : (w i / ‖x - c i‖) * (⟪x - c i, y - x⟫ + ‖x - c i‖ ^ 2) ≤
          (w i / ‖x - c i‖) * (‖x - c i‖ * ‖y - c i‖) :=
        mul_le_mul_of_nonneg_left h1' (div_nonneg hwi.le hdpos.le)
      have hne_n : ‖x - c i‖ ≠ 0 := ne_of_gt hdpos
      have hlhs : (w i / ‖x - c i‖) * (⟪x - c i, y - x⟫ + ‖x - c i‖ ^ 2) =
          w i * ‖x - c i‖ + w i / ‖x - c i‖ * ⟪x - c i, y - x⟫ := by
        field_simp [hne_n]; ring
      have hrhs : (w i / ‖x - c i‖) * (‖x - c i‖ * ‖y - c i‖) = w i * ‖y - c i‖ := by
        field_simp [hne_n]
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcs i
  rw [Finset.sum_add_distrib, ← sum_inner, hgrad, inner_zero_left, add_zero] at hsum
  simpa [geometricMedianObj_eq] using hsum

/-- Modified gradient vector `R_j = ∑_{i ≠ j} (w i / ‖c j - c i‖) • (c j - c i)` at node `c j`. -/
private noncomputable def modifiedGrad {m : ℕ} (c : Fin m → Plane) (w : Fin m → ℝ)
    (j : Fin m) : Plane :=
  ∑ i ∈ Finset.univ.erase j, (w i / dist (c j) (c i)) • (c j - c i)

/-- Necessary and sufficient condition for a distinct positive-weight node `c j` to be a geometric
median: `IsGeometricMedian c w (c j) ↔ ‖modifiedGrad c w j‖ ≤ w j`. -/
private theorem isGeometricMedian_at_node_iff {m : ℕ} {c : Fin m → Plane} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (hinj : ∀ i₁ i₂, 0 < w i₁ → 0 < w i₂ → c i₁ = c i₂ → i₁ = i₂)
    {j : Fin m} (hj : 0 < w j) :
    IsGeometricMedian c w (c j) ↔ ‖modifiedGrad c w j‖ ≤ w j := by
  let R : Plane := modifiedGrad c w j
  rw [isGeometricMedian_iff]
  constructor
  · intro hmin
    by_contra hgt
    push Not at hgt
    have hRpos : 0 < ‖R‖ := lt_trans hj hgt
    let C : ℝ := ∑ i ∈ Finset.univ.erase j, w i / (2 * dist (c j) (c i))
    have hCnonneg : 0 ≤ C :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg (hw i) (mul_nonneg zero_le_two dist_nonneg)
    let t : ℝ := (‖R‖ - w j) / (2 * (C * ‖R‖ + 1))
    have htpos : 0 < t := by
      have hnum : 0 < ‖R‖ - w j := sub_pos.mpr hgt
      have hden : 0 < 2 * (C * ‖R‖ + 1) := by positivity
      exact div_pos hnum hden
    let y : Plane := c j - t • R
    have hdiff_le : geometricMedianObj c w y - geometricMedianObj c w (c j) ≤
        t * ‖R‖ * (w j - ‖R‖ + t * C * ‖R‖) := by
      rw [geometricMedianObj_eq, geometricMedianObj_eq, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hj_term : w j * dist y (c j) - w j * dist (c j) (c j) = t * w j * ‖R‖ := by
        rw [dist_self, mul_zero, sub_zero, dist_eq_norm]
        have hyc : y - c j = -(t • R) := by simp [y]
        rw [hyc, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
        ring
      have hother :
          ∑ i ∈ Finset.univ.erase j, (w i * dist y (c i) - w i * dist (c j) (c i)) ≤
            -t * ‖R‖ ^ 2 + t ^ 2 * ‖R‖ ^ 2 * C := by
        have hterm : ∀ i ∈ Finset.univ.erase j,
            w i * dist y (c i) - w i * dist (c j) (c i) ≤
              -t * ⟪(w i / dist (c j) (c i)) • (c j - c i), R⟫ +
                t ^ 2 * ‖R‖ ^ 2 * (w i / (2 * dist (c j) (c i))) := by
          intro i hi
          rcases eq_or_lt_of_le (hw i) with hw0 | hwi
          · simp [← hw0]
          · have hij : i ≠ j := Finset.ne_of_mem_erase hi
            have hcne : c j ≠ c i := fun heq ↦ hij (hinj i j hwi hj heq.symm)
            have hdpos : 0 < dist (c j) (c i) := dist_pos.mpr hcne
            have hne_d : dist (c j) (c i) ≠ 0 := ne_of_gt hdpos
            have hamgm : 2 * dist (c j) (c i) * dist y (c i) ≤
                dist y (c i) ^ 2 + dist (c j) (c i) ^ 2 := by
              nlinarith [sq_nonneg (dist y (c i) - dist (c j) (c i))]
            have hsq : dist y (c i) ^ 2 =
                dist (c j) (c i) ^ 2 - 2 * t * ⟪c j - c i, R⟫ + t ^ 2 * ‖R‖ ^ 2 := by
              simp only [dist_eq_norm, y]
              have hsplit : c j - t • R - c i = (c j - c i) - t • R := by abel
              rw [hsplit, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
                abs_of_pos htpos]
              ring
            have hbound : dist y (c i) - dist (c j) (c i) ≤
                -t * (⟪c j - c i, R⟫ / dist (c j) (c i)) +
                  t ^ 2 * ‖R‖ ^ 2 / (2 * dist (c j) (c i)) := by
              rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * dist (c j) (c i))]
              have hrhs :
                  (2 * dist (c j) (c i)) *
                    (-t * (⟪c j - c i, R⟫ / dist (c j) (c i)) +
                      t ^ 2 * ‖R‖ ^ 2 / (2 * dist (c j) (c i))) =
                  -2 * t * ⟪c j - c i, R⟫ + t ^ 2 * ‖R‖ ^ 2 := by
                field_simp [hne_d]
              rw [hrhs]
              nlinarith
            have hmul := mul_le_mul_of_nonneg_left hbound hwi.le
            rw [inner_smul_left]
            simp only [conj_trivial]
            linarith [show w i * (-t * (⟪c j - c i, R⟫ / dist (c j) (c i)) +
                  t ^ 2 * ‖R‖ ^ 2 / (2 * dist (c j) (c i))) =
                -t * (w i / dist (c j) (c i) * ⟪c j - c i, R⟫) +
                  t ^ 2 * ‖R‖ ^ 2 * (w i / (2 * dist (c j) (c i))) by ring]
        calc
          ∑ i ∈ Finset.univ.erase j, (w i * dist y (c i) - w i * dist (c j) (c i))
              ≤ ∑ i ∈ Finset.univ.erase j,
                  (-t * ⟪(w i / dist (c j) (c i)) • (c j - c i), R⟫ +
                    t ^ 2 * ‖R‖ ^ 2 * (w i / (2 * dist (c j) (c i)))) :=
                Finset.sum_le_sum hterm
          _ = -t * ⟪R, R⟫ + t ^ 2 * ‖R‖ ^ 2 * C := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← sum_inner]
                rfl
          _ = -t * ‖R‖ ^ 2 + t ^ 2 * ‖R‖ ^ 2 * C := by rw [real_inner_self_eq_norm_sq]
      rw [hj_term]
      linarith
    have hlt_zero : w j - ‖R‖ + t * C * ‖R‖ < 0 := by
      have h1 : t * (C * ‖R‖) < (‖R‖ - w j) / 2 := by
        dsimp only [t]
        have hden : 0 < C * ‖R‖ + 1 := by positivity
        have hne_den : C * ‖R‖ + 1 ≠ 0 := ne_of_gt hden
        have hnum : 0 < ‖R‖ - w j := sub_pos.mpr hgt
        have hlt1 : C * ‖R‖ < C * ‖R‖ + 1 := by linarith
        have hrewrite : (‖R‖ - w j) / (2 * (C * ‖R‖ + 1)) * (C * ‖R‖) =
            ((‖R‖ - w j) / 2) * ((C * ‖R‖) / (C * ‖R‖ + 1)) := by
          field_simp [hne_den]
        rw [hrewrite]
        calc
          ((‖R‖ - w j) / 2) * ((C * ‖R‖) / (C * ‖R‖ + 1))
              < ((‖R‖ - w j) / 2) * 1 :=
                mul_lt_mul_of_pos_left ((div_lt_one hden).mpr hlt1) (by positivity)
          _ = (‖R‖ - w j) / 2 := mul_one _
      linarith
    have hneg : geometricMedianObj c w y - geometricMedianObj c w (c j) < 0 :=
      lt_of_le_of_lt hdiff_le (mul_neg_of_pos_of_neg (mul_pos htpos hRpos) hlt_zero)
    linarith [hmin y]
  · intro hle y
    rw [geometricMedianObj_eq, geometricMedianObj_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hcs_other :
        ∑ i ∈ Finset.univ.erase j, w i * dist (c j) (c i) + ⟪R, y - c j⟫ ≤
          ∑ i ∈ Finset.univ.erase j, w i * dist y (c i) := by
      have hterm : ∀ i ∈ Finset.univ.erase j,
          w i * dist (c j) (c i) + ⟪(w i / dist (c j) (c i)) • (c j - c i), y - c j⟫ ≤
            w i * dist y (c i) := by
        intro i hi
        rcases eq_or_lt_of_le (hw i) with hw0 | hwi
        · simp [← hw0]
        · have hij : i ≠ j := Finset.ne_of_mem_erase hi
          have hcne : c j ≠ c i := fun heq ↦ hij (hinj i j hwi hj heq.symm)
          have hdpos : 0 < ‖c j - c i‖ := by
            rw [← dist_eq_norm]; exact dist_pos.mpr hcne
          have h1 : ⟪c j - c i, y - c i⟫ ≤ ‖c j - c i‖ * ‖y - c i‖ := real_inner_le_norm _ _
          have hsplit : y - c i = (y - c j) + (c j - c i) := by abel
          have h1' : ⟪c j - c i, y - c j⟫ + ‖c j - c i‖ ^ 2 ≤ ‖c j - c i‖ * ‖y - c i‖ := by
            calc
              ⟪c j - c i, y - c j⟫ + ‖c j - c i‖ ^ 2 = ⟪c j - c i, (y - c j) + (c j - c i)⟫ := by
                rw [inner_add_right, real_inner_self_eq_norm_sq]
              _ = ⟪c j - c i, y - c i⟫ := by rw [← hsplit]
              _ ≤ ‖c j - c i‖ * ‖y - c i‖ := h1
          rw [inner_smul_left]
          simp only [conj_trivial, dist_eq_norm]
          have h2 : (w i / ‖c j - c i‖) * (⟪c j - c i, y - c j⟫ + ‖c j - c i‖ ^ 2) ≤
              (w i / ‖c j - c i‖) * (‖c j - c i‖ * ‖y - c i‖) :=
            mul_le_mul_of_nonneg_left h1' (div_nonneg hwi.le hdpos.le)
          have hne_n : ‖c j - c i‖ ≠ 0 := ne_of_gt hdpos
          have hlhs : (w i / ‖c j - c i‖) * (⟪c j - c i, y - c j⟫ + ‖c j - c i‖ ^ 2) =
              w i * ‖c j - c i‖ + w i / ‖c j - c i‖ * ⟪c j - c i, y - c j⟫ := by
            field_simp [hne_n]; ring
          have hrhs : (w i / ‖c j - c i‖) * (‖c j - c i‖ * ‖y - c i‖) = w i * ‖y - c i‖ := by
            field_simp [hne_n]
          linarith
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, ← sum_inner] at hsum
      exact hsum
    have hRbound : -⟪R, y - c j⟫ ≤ w j * dist y (c j) := by
      have h1 : -⟪R, y - c j⟫ ≤ ‖R‖ * ‖y - c j‖ := by
        rw [← inner_neg_left]
        simpa [norm_neg] using real_inner_le_norm (-R) (y - c j)
      rw [dist_eq_norm]
      exact h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    rw [dist_self, mul_zero, zero_add]
    linarith

/-- Helper: `ContinuousAt` for finite sums in any topological additive commutative monoid. -/
private theorem continuousAt_finsetSum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {a : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) : ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousAt_const]
  | insert i t hit ih =>
    have heq : (fun x ↦ ∑ k ∈ insert i t, f k x) = fun x ↦ f i x + ∑ k ∈ t, f k x := by
      ext x; exact Finset.sum_insert hit
    rw [heq]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Repelling neighborhood lemma (Kuhn 1973 / Ostresh 1978): if a positive-weight node `c j` is
NOT a geometric median, then `weiszfeldStep c w` expands distance from `c j` by a factor `ρ > 1`
on a punctured ball around `c j` containing no other positive-weight node. -/
private theorem weiszfeld_repelling_at_nonoptimal_node {m : ℕ} {c : Fin m → Plane}
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hinj : ∀ i₁ i₂, 0 < w i₁ → 0 < w i₂ → c i₁ = c i₂ → i₁ = i₂)
    {j : Fin m} (hj : 0 < w j) (hnot : ¬ IsGeometricMedian c w (c j)) :
    ∃ (δ ρ : ℝ), 0 < δ ∧ 1 < ρ ∧
      (∀ i, 0 < w i → i ≠ j → δ < dist (c j) (c i)) ∧
      ∀ x : Plane, x ≠ c j → dist x (c j) < δ →
        ρ * dist x (c j) ≤ dist (weiszfeldStep c w x) (c j) := by
  have hRgt : w j < ‖modifiedGrad c w j‖ :=
    lt_of_not_ge ((isGeometricMedian_at_node_iff hw hinj hj).not.mp hnot)
  let R : Plane := modifiedGrad c w j
  let fNum : Plane → Plane := fun x ↦
    ∑ i ∈ Finset.univ.erase j, (w i / dist x (c i)) • (c i - c j)
  let fDen : Plane → ℝ := fun x ↦
    w j + dist x (c j) * ∑ i ∈ Finset.univ.erase j, w i / dist x (c i)
  have hother_ne : ∀ i ∈ Finset.univ.erase j, 0 < w i → c j ≠ c i := fun i hi hwi heq ↦
    Finset.ne_of_mem_erase hi (hinj i j hwi hj heq.symm)
  have hcont_num : ContinuousAt fNum (c j) := by
    refine continuousAt_finsetSum (Finset.univ.erase j) fun i hi ↦ ?_
    rcases eq_or_lt_of_le (hw i) with hw0 | hwi
    · simp only [← hw0, zero_div, zero_smul]; exact continuousAt_const
    · have hne : dist (c j) (c i) ≠ 0 := ne_of_gt (dist_pos.mpr (hother_ne i hi hwi))
      exact (continuousAt_const.div (continuous_id.dist continuous_const).continuousAt hne).smul
        continuousAt_const
  have hcont_den : ContinuousAt fDen (c j) := by
    refine continuousAt_const.add ((continuous_id.dist continuous_const).continuousAt.mul ?_)
    refine continuousAt_finsetSum (Finset.univ.erase j) fun i hi ↦ ?_
    rcases eq_or_lt_of_le (hw i) with hw0 | hwi
    · simp only [← hw0, zero_div]; exact continuousAt_const
    · have hne : dist (c j) (c i) ≠ 0 := ne_of_gt (dist_pos.mpr (hother_ne i hi hwi))
      exact continuousAt_const.div (continuous_id.dist continuous_const).continuousAt hne
  have hfNum_at : fNum (c j) = -R := by
    dsimp only [fNum, R, modifiedGrad]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_neg, neg_sub]
  have hfDen_at : fDen (c j) = w j := by simp [fDen]
  let ratio : Plane → ℝ := fun x ↦ ‖fNum x‖ / fDen x
  have hcont_ratio : ContinuousAt ratio (c j) :=
    hcont_num.norm.div hcont_den (by rw [hfDen_at]; exact ne_of_gt hj)
  have hratio_at : ratio (c j) = ‖R‖ / w j := by simp [ratio, hfNum_at, hfDen_at]
  let ρ : ℝ := (1 + ‖R‖ / w j) / 2
  have hρ_gt : 1 < ρ := by
    have h1 : 1 < ‖R‖ / w j := (one_lt_div hj).mpr hRgt
    dsimp only [ρ]; linarith
  have hρ_lt : ρ < ratio (c j) := by
    rw [hratio_at]
    have h1 : 1 < ‖R‖ / w j := (one_lt_div hj).mpr hRgt
    dsimp only [ρ]; linarith
  have hev : ∀ᶠ x in 𝓝 (c j), ρ < ratio x :=
    hcont_ratio.eventually (Ioi_mem_nhds hρ_lt)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₁, hδ₁, hball₁⟩ := hev
  have hδ₂_ex : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ i : Fin m, 0 < w i → i ≠ j → δ₂ < dist (c j) (c i) := by
    let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 < w i ∧ i ≠ j)
    by_cases hS : S.Nonempty
    · let dmin : ℝ := S.inf' hS (fun i ↦ dist (c j) (c i))
      have hdmin_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact dist_pos.mpr (fun heq ↦ hi.2 (hinj i j hi.1 hj heq.symm))
      refine ⟨dmin / 2, half_pos hdmin_pos, fun i hwi hij ↦ ?_⟩
      have hiS : i ∈ S := by simp [S, hwi, hij]
      have hle : dmin ≤ dist (c j) (c i) := Finset.inf'_le _ hiS
      linarith
    · refine ⟨1, zero_lt_one, fun i hwi hij ↦ ?_⟩
      exfalso
      exact hS ⟨i, by simp [S, hwi, hij]⟩
  obtain ⟨δ₂, hδ₂, hsep⟩ := hδ₂_ex
  let δ : ℝ := min δ₁ δ₂
  have hδpos : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨δ, ρ, hδpos, hρ_gt, fun i hwi hij ↦ lt_of_le_of_lt (min_le_right _ _) (hsep i hwi hij),
    ?_⟩
  intro x hxne hxd
  have hrat : ρ < ratio x := hball₁ (lt_of_lt_of_le hxd (min_le_left _ _))
  have hxne_all : ∀ i, 0 < w i → x ≠ c i := by
    intro i hwi heq
    by_cases hij : i = j
    · exact hxne (hij ▸ heq)
    · have h1 := lt_of_le_of_lt (min_le_right δ₁ δ₂) (hsep i hwi hij)
      rw [← heq, dist_comm] at h1
      linarith
  have hWpos : 0 < weiszfeldDenom c w x := weiszfeldDenom_pos hw ⟨j, hj⟩ hxne_all
  have hdx_pos : 0 < dist x (c j) := dist_pos.mpr hxne
  have hW_eq : dist x (c j) * weiszfeldDenom c w x = fDen x := by
    rw [weiszfeldDenom_eq]
    dsimp only [fDen]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), mul_add,
      mul_div_cancel₀ _ (ne_of_gt hdx_pos)]
  have hstep_sub : weiszfeldStep c w x - c j =
      (dist x (c j) / fDen x) • fNum x := by
    have h1 : weiszfeldStep c w x - c j =
        (weiszfeldDenom c w x)⁻¹ • ∑ i : Fin m, (w i / dist x (c i)) • (c i - c j) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      change weiszfeldStep c w x - c j =
        weiszfeldStep c w x - (weiszfeldDenom c w x)⁻¹ • (weiszfeldDenom c w x • c j)
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hWpos), one_smul]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self, smul_zero, zero_add]
    congr 1
    rw [← hW_eq, div_mul_eq_div_div, div_self (ne_of_gt hdx_pos), one_div]
  have hfDen_pos : 0 < fDen x := by
    rw [← hW_eq]
    exact mul_pos hdx_pos hWpos
  have hnorm_step : dist (weiszfeldStep c w x) (c j) = (dist x (c j) / fDen x) * ‖fNum x‖ := by
    rw [dist_eq_norm, hstep_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hdx_pos hfDen_pos)]
  rw [hnorm_step]
  calc
    ρ * dist x (c j) ≤ ratio x * dist x (c j) := mul_le_mul_of_nonneg_right hrat.le hdx_pos.le
    _ = dist x (c j) / fDen x * ‖fNum x‖ := by dsimp only [ratio]; ring

/-- Helper: any cluster point avoiding all positive-weight anchors is a geometric median. -/
private theorem isGeometricMedian_of_mapClusterPt_avoiding {m : ℕ} {c : Fin m → Plane}
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i)
    {q₀ xStar : Plane}
    (hstep_zero : Tendsto (fun k ↦ dist (weiszfeldSeq c w q₀ k) (weiszfeldSeq c w q₀ (k + 1)))
      atTop (𝓝 0))
    (havoid : ∀ i, 0 < w i → xStar ≠ c i)
    (hclus : MapClusterPt xStar atTop (weiszfeldSeq c w q₀)) :
    IsGeometricMedian c w xStar := by
  have hWcont : ContinuousAt (weiszfeldDenom c w) xStar := by
    have heq : weiszfeldDenom c w = fun x ↦ ∑ i : Fin m, w i / dist x (c i) :=
      funext fun x ↦ weiszfeldDenom_eq c w x
    rw [heq]
    refine continuousAt_finsetSum Finset.univ fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hw i) with hw0 | hwi
    · simp only [← hw0, zero_div]; exact continuousAt_const
    · exact continuousAt_const.div (continuousAt_id.dist continuousAt_const)
        (ne_of_gt (dist_pos.mpr (havoid i hwi)))
  have hNcont : ContinuousAt (fun x ↦ ∑ i : Fin m, (w i / dist x (c i)) • c i) xStar := by
    refine continuousAt_finsetSum Finset.univ fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hw i) with hw0 | hwi
    · simp only [← hw0, zero_div, zero_smul]; exact continuousAt_const
    · exact (continuousAt_const.div (continuousAt_id.dist continuousAt_const)
        (ne_of_gt (dist_pos.mpr (havoid i hwi)))).smul continuousAt_const
  have hTcont : ContinuousAt (weiszfeldStep c w) xStar := by
    have heq : weiszfeldStep c w =
        fun x ↦ (weiszfeldDenom c w x)⁻¹ • ∑ i : Fin m, (w i / dist x (c i)) • c i :=
      funext fun x ↦ weiszfeldStep_eq c w x
    rw [heq]
    exact (hWcont.inv₀ (ne_of_gt (weiszfeldDenom_pos hw hpos havoid))).smul hNcont
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hclus.tendsto_subseq
  have hT_lim : Tendsto (fun k ↦ weiszfeldStep c w (weiszfeldSeq c w q₀ (φ k)))
      atTop (𝓝 (weiszfeldStep c w xStar)) :=
    hTcont.tendsto.comp hφ_lim
  have hstep_sub : Tendsto
      (fun k ↦ dist (weiszfeldSeq c w q₀ (φ k)) (weiszfeldStep c w (weiszfeldSeq c w q₀ (φ k))))
      atTop (𝓝 0) := by
    have h0 := hstep_zero.comp hφ_mono.tendsto_atTop
    exact h0.congr fun k ↦ by dsimp only [Function.comp_apply]; rw [weiszfeldSeq_succ]
  have hdist_lim : Tendsto
      (fun k ↦ dist (weiszfeldSeq c w q₀ (φ k)) (weiszfeldStep c w (weiszfeldSeq c w q₀ (φ k))))
      atTop (𝓝 (dist xStar (weiszfeldStep c w xStar))) :=
    hφ_lim.dist hT_lim
  have hdist_eq : dist xStar (weiszfeldStep c w xStar) = 0 :=
    tendsto_nhds_unique hdist_lim hstep_sub
  exact isGeometricMedian_of_weiszfeldStep_eq hw hpos havoid (dist_eq_zero.mp hdist_eq).symm

/-- Kuhn–Ostresh cluster-point optimality theorem: every cluster point `x*` of a non-hitting
weighted Weiszfeld sequence (with distinct positive-weight anchors) is a global geometric median. -/
public theorem weiszfeld_mapClusterPt_isGeometricMedian {m : ℕ} {c : Fin m → Plane}
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i)
    (hinj : ∀ i₁ i₂, 0 < w i₁ → 0 < w i₂ → c i₁ = c i₂ → i₁ = i₂)
    {q₀ xStar : Plane}
    (hne : ∀ k i, 0 < w i → weiszfeldSeq c w q₀ k ≠ c i)
    (hclus : MapClusterPt xStar atTop (weiszfeldSeq c w q₀)) :
    IsGeometricMedian c w xStar := by
  have hstep_zero := weiszfeld_tendsto_step_zero hw hpos hne
  by_cases hhit : ∃ j, 0 < w j ∧ xStar = c j
  · obtain ⟨j, hj, rfl⟩ := hhit
    by_contra hnot
    obtain ⟨δ, ρ, hδpos, hρgt, hsep, hrepel⟩ :=
      weiszfeld_repelling_at_nonoptimal_node hw hinj hj hnot
    have hK_ev : ∀ᶠ k in atTop,
        dist (weiszfeldSeq c w q₀ k) (weiszfeldSeq c w q₀ (k + 1)) < δ / 2 :=
      hstep_zero.eventually (Iio_mem_nhds (half_pos hδpos))
    rw [Filter.eventually_atTop] at hK_ev
    obtain ⟨K, hK⟩ := hK_ev
    let A : Set Plane := {y | δ / 2 ≤ dist y (c j) ∧ dist y (c j) ≤ δ}
    have hA_comp : IsCompact A := by
      have hsub : A ⊆ Metric.closedBall (c j) δ := fun y hy ↦ hy.2
      have hclosed : IsClosed A :=
        (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
          (isClosed_le (continuous_id.dist continuous_const) continuous_const)
      exact (isCompact_closedBall (c j) δ).of_isClosed_subset hclosed hsub
    have hfreq_ball : ∃ᶠ k in atTop, dist (weiszfeldSeq c w q₀ k) (c j) < δ / 2 := by
      rw [mapClusterPt_iff_frequently] at hclus
      exact hclus (Metric.ball (c j) (δ / 2)) (Metric.ball_mem_nhds (c j) (half_pos hδpos))
    have hfreq_A : ∃ᶠ k in atTop, weiszfeldSeq c w q₀ k ∈ A := by
      rw [Filter.frequently_atTop] at hfreq_ball ⊢
      intro N
      obtain ⟨k₀, hk₀_ge, hk₀_ball⟩ := hfreq_ball (max N K)
      have hexit : ∃ t : ℕ, δ / 2 ≤ dist (weiszfeldSeq c w q₀ (k₀ + t)) (c j) := by
        by_contra hall
        push Not at hall
        have hgrow : ∀ t : ℕ,
            ρ ^ t * dist (weiszfeldSeq c w q₀ k₀) (c j) ≤
              dist (weiszfeldSeq c w q₀ (k₀ + t)) (c j) := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            have hlt_δ : dist (weiszfeldSeq c w q₀ (k₀ + t)) (c j) < δ :=
              lt_trans (hall t) (half_lt_self hδpos)
            have hstep := hrepel (weiszfeldSeq c w q₀ (k₀ + t)) (hne (k₀ + t) j hj) hlt_δ
            have heq : weiszfeldSeq c w q₀ (k₀ + (t + 1)) =
                weiszfeldStep c w (weiszfeldSeq c w q₀ (k₀ + t)) := by
              rw [← add_assoc, weiszfeldSeq_succ]
            rw [heq, pow_succ']
            calc
              ρ * ρ ^ t * dist (weiszfeldSeq c w q₀ k₀) (c j)
                  = ρ * (ρ ^ t * dist (weiszfeldSeq c w q₀ k₀) (c j)) := by ring
              _ ≤ ρ * dist (weiszfeldSeq c w q₀ (k₀ + t)) (c j) :=
                    mul_le_mul_of_nonneg_left ih (by linarith)
              _ ≤ dist (weiszfeldStep c w (weiszfeldSeq c w q₀ (k₀ + t))) (c j) := hstep
        have hd0_pos : 0 < dist (weiszfeldSeq c w q₀ k₀) (c j) :=
          dist_pos.mpr (hne k₀ j hj)
        have htend := tendsto_pow_atTop_atTop_of_one_lt hρgt
        rw [Filter.tendsto_atTop_atTop] at htend
        obtain ⟨T, hT⟩ := htend ((δ / 2) / dist (weiszfeldSeq c w q₀ k₀) (c j) + 1)
        have h1 := hgrow T
        have h2 := hT T le_rfl
        have h3 := hall T
        have hmul := mul_le_mul_of_nonneg_right h2 hd0_pos.le
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hd0_pos)] at hmul
        linarith
      classical
      let t₀ : ℕ := Nat.find hexit
      have ht₀_spec : δ / 2 ≤ dist (weiszfeldSeq c w q₀ (k₀ + t₀)) (c j) := Nat.find_spec hexit
      have ht₀_pos : 0 < t₀ := by
        by_contra h0
        have : t₀ = 0 := by omega
        rw [this, add_zero] at ht₀_spec
        linarith
      have hprev_lt : dist (weiszfeldSeq c w q₀ (k₀ + (t₀ - 1))) (c j) < δ / 2 :=
        lt_of_not_ge (Nat.find_min hexit (by omega))
      have hstep_small :
          dist (weiszfeldSeq c w q₀ (k₀ + (t₀ - 1))) (weiszfeldSeq c w q₀ (k₀ + t₀)) < δ / 2 := by
        have hidx : k₀ + t₀ = (k₀ + (t₀ - 1)) + 1 := by omega
        rw [hidx]
        exact hK (k₀ + (t₀ - 1))
          (le_trans (le_max_right N K) (le_trans hk₀_ge (Nat.le_add_right _ _)))
      have htri : dist (weiszfeldSeq c w q₀ (k₀ + t₀)) (c j) ≤ δ := by
        calc
          dist (weiszfeldSeq c w q₀ (k₀ + t₀)) (c j)
              ≤ dist (weiszfeldSeq c w q₀ (k₀ + t₀)) (weiszfeldSeq c w q₀ (k₀ + (t₀ - 1))) +
                  dist (weiszfeldSeq c w q₀ (k₀ + (t₀ - 1))) (c j) := dist_triangle _ _ _
          _ = dist (weiszfeldSeq c w q₀ (k₀ + (t₀ - 1))) (weiszfeldSeq c w q₀ (k₀ + t₀)) +
                dist (weiszfeldSeq c w q₀ (k₀ + (t₀ - 1))) (c j) := by rw [dist_comm]
          _ ≤ δ := by linarith
      exact ⟨k₀ + t₀, le_trans (le_max_left N K) (le_trans hk₀_ge (Nat.le_add_right _ _)),
        ht₀_spec, htri⟩
    obtain ⟨yStar, hyA, hyclus⟩ := hA_comp.exists_mapClusterPt_of_frequently hfreq_A
    have hy_ne : ∀ i, 0 < w i → yStar ≠ c i := by
      intro i hwi heq
      by_cases hij : i = j
      · have h1 := hyA.1
        rw [heq, hij, dist_self] at h1
        linarith
      · have hsep_i := hsep i hwi hij
        rw [← heq, dist_comm] at hsep_i
        linarith [hyA.2]
    have hy_opt : IsGeometricMedian c w yStar :=
      isGeometricMedian_of_mapClusterPt_avoiding hw hpos hstep_zero hy_ne hyclus
    have hf_anti : Antitone (fun k ↦ geometricMedianObj c w (weiszfeldSeq c w q₀ k)) := by
      refine antitone_nat_of_succ_le fun k ↦ ?_
      have hdesc := weiszfeld_descent_ineq hw hpos (fun i hi ↦ hne k i hi)
      have hWpos : 0 < weiszfeldDenom c w (weiszfeldSeq c w q₀ k) :=
        weiszfeldDenom_pos hw hpos (fun i hi ↦ hne k i hi)
      have hnonneg : 0 ≤ (weiszfeldDenom c w (weiszfeldSeq c w q₀ k) / 2) *
          dist (weiszfeldSeq c w q₀ k) (weiszfeldStep c w (weiszfeldSeq c w q₀ k)) ^ 2 := by
        positivity
      rw [weiszfeldSeq_succ]
      linarith
    have hf_bdd : BddBelow (Set.range (fun k ↦ geometricMedianObj c w (weiszfeldSeq c w q₀ k))) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) dist_nonneg⟩
    have hf_lim : Tendsto (fun k ↦ geometricMedianObj c w (weiszfeldSeq c w q₀ k))
        atTop (𝓝 (⨅ k, geometricMedianObj c w (weiszfeldSeq c w q₀ k))) :=
      tendsto_atTop_ciInf hf_anti hf_bdd
    have hf_cont : Continuous (geometricMedianObj c w) := by
      have heq : geometricMedianObj c w = fun x ↦ ∑ i : Fin m, w i * dist x (c i) := by
        ext x; exact geometricMedianObj_eq c w x
      rw [heq]
      fun_prop
    obtain ⟨φ₁, hφ₁_mono, hφ₁_lim⟩ := hclus.tendsto_subseq
    obtain ⟨φ₂, hφ₂_mono, hφ₂_lim⟩ := hyclus.tendsto_subseq
    have hf_eq1 : geometricMedianObj c w (c j) =
        ⨅ k, geometricMedianObj c w (weiszfeldSeq c w q₀ k) :=
      tendsto_nhds_unique (hf_cont.continuousAt.tendsto.comp hφ₁_lim)
        (hf_lim.comp hφ₁_mono.tendsto_atTop)
    have hf_eq2 : geometricMedianObj c w yStar =
        ⨅ k, geometricMedianObj c w (weiszfeldSeq c w q₀ k) :=
      tendsto_nhds_unique (hf_cont.continuousAt.tendsto.comp hφ₂_lim)
        (hf_lim.comp hφ₂_mono.tendsto_atTop)
    have hcj_opt : IsGeometricMedian c w (c j) := by
      rw [isGeometricMedian_iff]
      intro z
      rw [hf_eq1, ← hf_eq2]
      exact (isGeometricMedian_iff c w yStar).mp hy_opt z
    exact hnot hcj_opt
  · push Not at hhit
    exact isGeometricMedian_of_mapClusterPt_avoiding hw hpos hstep_zero hhit hclus

/-! ### Uniqueness under Non-Collinearity and General Convergence Theorem -/

/-- Non-collinearity predicate: the positive-weight anchor points do not all lie on a single
affine line in `Plane`. -/
public def NonCollinearSupport {m : ℕ} (c : Fin m → Plane) (w : Fin m → ℝ) : Prop :=
  ∀ (a b : Plane), a ≠ b →
    ∃ i : Fin m, 0 < w i ∧
      (a 0 - b 0) * (c i 1 - a 1) ≠ (a 1 - b 1) * (c i 0 - a 0)

/-- Characterization of `NonCollinearSupport` via the planar cross-product condition. -/
public theorem nonCollinearSupport_iff {m : ℕ} (c : Fin m → Plane) (w : Fin m → ℝ) :
    NonCollinearSupport c w ↔
      ∀ (a b : Plane), a ≠ b →
        ∃ i : Fin m, 0 < w i ∧
          (a 0 - b 0) * (c i 1 - a 1) ≠ (a 1 - b 1) * (c i 0 - a 0) := by
  rfl

/-- When the positive-weight anchors are non-collinear, `geometricMedianObj c w` is strictly convex
and therefore has at most one global minimizer. -/
public theorem geometricMedian_unique_of_nonCollinear {m : ℕ} {c : Fin m → Plane}
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (hnc : NonCollinearSupport c w)
    {x y : Plane} (hx : IsGeometricMedian c w x) (hy : IsGeometricMedian c w y) :
    x = y := by
  by_contra hxy
  obtain ⟨i₀, hwi₀, hcross⟩ := hnc x y hxy
  let mid : Plane := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hle_all : ∀ i : Fin m,
      w i * dist mid (c i) ≤ (1 / 2) * (w i * dist x (c i) + w i * dist y (c i)) := by
    intro i
    have htri : dist mid (c i) ≤ (1 / 2) * (dist x (c i) + dist y (c i)) := by
      simp only [dist_eq_norm, mid]
      have hsplit : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - c i =
          (1 / 2 : ℝ) • (x - c i) + (1 / 2 : ℝ) • (y - c i) := by module
      rw [hsplit]
      calc
        ‖(1 / 2 : ℝ) • (x - c i) + (1 / 2 : ℝ) • (y - c i)‖
            ≤ ‖(1 / 2 : ℝ) • (x - c i)‖ + ‖(1 / 2 : ℝ) • (y - c i)‖ := norm_add_le _ _
        _ = (1 / 2) * (‖x - c i‖ + ‖y - c i‖) := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
              ring
    nlinarith [hw i]
  have hlt_i₀ :
      w i₀ * dist mid (c i₀) < (1 / 2) * (w i₀ * dist x (c i₀) + w i₀ * dist y (c i₀)) := by
    let u : Plane := x - c i₀
    let v : Plane := y - c i₀
    have hlagrange : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 = (u 0 * v 1 - u 1 * v 0) ^ 2 := by
      rw [plane_norm_sq_eq, plane_norm_sq_eq, plane_inner_eq]
      ring
    have hdet_ne : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
      intro h0
      apply hcross
      have hu0 : u 0 = x 0 - c i₀ 0 := rfl
      have hu1 : u 1 = x 1 - c i₀ 1 := rfl
      have hv0 : v 0 = y 0 - c i₀ 0 := rfl
      have hv1 : v 1 = y 1 - c i₀ 1 := rfl
      rw [hu0, hu1, hv0, hv1] at h0
      linarith
    have hinner_lt : ⟪u, v⟫ < ‖u‖ * ‖v‖ := by
      have hsq_pos : 0 < (u 0 * v 1 - u 1 * v 0) ^ 2 := sq_pos_of_ne_zero hdet_ne
      have hsq_lt : ⟪u, v⟫ ^ 2 < (‖u‖ * ‖v‖) ^ 2 := by nlinarith
      nlinarith [norm_nonneg u, norm_nonneg v, mul_nonneg (norm_nonneg u) (norm_nonneg v)]
    have hnorm_lt : ‖u + v‖ < ‖u‖ + ‖v‖ := by
      have h1 : ‖u + v‖ ^ 2 < (‖u‖ + ‖v‖) ^ 2 := by
        rw [norm_add_sq_real]; nlinarith
      nlinarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]
    have hmid_eq : dist mid (c i₀) = (1 / 2) * ‖u + v‖ := by
      rw [dist_eq_norm]
      have : mid - c i₀ = (1 / 2 : ℝ) • (u + v) := by
        simp only [mid, u, v]; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [hmid_eq, dist_eq_norm, dist_eq_norm]
    change w i₀ * ((1 / 2) * ‖u + v‖) < (1 / 2) * (w i₀ * ‖u‖ + w i₀ * ‖v‖)
    nlinarith
  have hsum_lt : geometricMedianObj c w mid <
      (1 / 2) * (geometricMedianObj c w x + geometricMedianObj c w y) := by
    rw [geometricMedianObj_eq, geometricMedianObj_eq, geometricMedianObj_eq,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_lt_sum (fun i _ ↦ hle_all i) ⟨i₀, Finset.mem_univ _, hlt_i₀⟩
  have hxle : geometricMedianObj c w x ≤ geometricMedianObj c w mid :=
    (isGeometricMedian_iff c w x).mp hx mid
  have hyle : geometricMedianObj c w y ≤ geometricMedianObj c w mid :=
    (isGeometricMedian_iff c w y).mp hy mid
  linarith

/-- General weighted Weiszfeld convergence theorem under non-collinearity and non-hitting iterates:
there exists a unique geometric median `q`, and `weiszfeldSeq c w q₀` converges to `q`. -/
public theorem weiszfeld_tendsto_unique_geometricMedian {m : ℕ} {c : Fin m → Plane}
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i)
    (hinj : ∀ i₁ i₂, 0 < w i₁ → 0 < w i₂ → c i₁ = c i₂ → i₁ = i₂)
    (hnc : NonCollinearSupport c w)
    {q₀ : Plane} (hne : ∀ k i, 0 < w i → weiszfeldSeq c w q₀ k ≠ c i) :
    ∃! q : Plane, IsGeometricMedian c w q ∧ Tendsto (weiszfeldSeq c w q₀) atTop (𝓝 q) := by
  let K : Set Plane := convexHull ℝ (Set.range c)
  have hKcomp : IsCompact K := (Set.finite_range c).isCompact_convexHull (𝕜 := ℝ)
  have hmem_ev : ∀ᶠ k in atTop, weiszfeldSeq c w q₀ k ∈ K := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun k hk ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [weiszfeldSeq_succ]
    exact weiszfeldStep_mem_convexHull hw hpos (fun i hi ↦ hne j i hi)
  have hclus_ex : ∃ q ∈ K, MapClusterPt q atTop (weiszfeldSeq c w q₀) :=
    hKcomp.exists_mapClusterPt_of_frequently hmem_ev.frequently
  obtain ⟨q, _, hqclus⟩ := hclus_ex
  have hqopt : IsGeometricMedian c w q :=
    weiszfeld_mapClusterPt_isGeometricMedian hw hpos hinj hne hqclus
  have htend : Tendsto (weiszfeldSeq c w q₀) atTop (𝓝 q) := by
    refine hKcomp.tendsto_nhds_of_unique_mapClusterPt hmem_ev fun x _ hxclus ↦ ?_
    have hxopt := weiszfeld_mapClusterPt_isGeometricMedian hw hpos hinj hne hxclus
    exact geometricMedian_unique_of_nonCollinear hw hnc hxopt hqopt
  refine ⟨q, ⟨hqopt, htend⟩, fun q' ⟨hq'opt, _⟩ ↦
    geometricMedian_unique_of_nonCollinear hw hnc hq'opt hqopt⟩

end Papers.arxiv_2109_06944

end

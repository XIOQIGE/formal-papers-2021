module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Mengchi Cai, Jiawei Wang, Kai Li,
Qing Xu, Jianqiang Wang, and Keqiang Li, "Cooperation Method of Connected and Automated Vehicles
at Unsignalized Intersections: Lane Changing and Arrival Scheduling", arXiv:2109.14175 (v1),
https://arxiv.org/abs/2109.14175. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Control Zone Decomposition, Relative Coordinate Snapping, and Vehicle-Target Assignment

Lean 4 formalization (under standard Lean axioms) of the control-zone geometry, relative
coordinate system (RCS) grid snapping, Euclidean assignment cost matrix, lane-preference Big-$M$
penalty matrix, $0$-$1$ assignment integer program, permutation equivalence, multiplicative
Big-$M$ preference enforcement, and ranked $k$-best assignment enumeration from Sections II,
III-A, III-B, and III-E of Chaoyi Chen, Mengchi Cai, Jiawei Wang, Kai Li, Qing Xu, Jianqiang Wang,
and Keqiang Li, *Cooperation Method of Connected and Automated Vehicles at Unsignalized
Intersections: Lane Changing and Arrival Scheduling* (`arXiv:2109.14175v1`).

## Main declarations

- **Control-zone decomposition**:
  - `Papers.arxiv_2109_14175.controlZoneLength`, `Papers.arxiv_2109_14175.controlZoneLength_pos`,
    `Papers.arxiv_2109_14175.controlZoneLength_five_hundred`.
- **Relative coordinate snapping onto $\mathbb{N} \times \mathbb{N}$**:
  - `Papers.arxiv_2109_14175.rcsSnapCost`, `Papers.arxiv_2109_14175.nearestNat`,
    `Papers.arxiv_2109_14175.nearestRCSPoint`.
  - `Papers.arxiv_2109_14175.sq_sub_nearestNat_le`,
    `Papers.arxiv_2109_14175.rcsSnapCost_nearestRCSPoint_le`,
    `Papers.arxiv_2109_14175.isLeast_rcsSnapCost_range`,
    `Papers.arxiv_2109_14175.rcsSnapCost_nearestRCSPoint_le_half`,
    `Papers.arxiv_2109_14175.rcsSnapCost_nearestRCSPoint_half_half`,
    `Papers.arxiv_2109_14175.nearestRCSPoint_natCast`.
- **Euclidean grid metric and assignment cost matrix**:
  - `Papers.arxiv_2109_14175.euclideanDistGrid`,
    `Papers.arxiv_2109_14175.one_le_euclideanDistGrid_of_ne`,
    `Papers.arxiv_2109_14175.euclideanDistGrid_triangle`,
    `Papers.arxiv_2109_14175.euclideanCostMatrix`.
  - `Papers.arxiv_2109_14175.paperLiteralRadicand`,
    `Papers.arxiv_2109_14175.erratum_eq2_literalRadicand_neg`.
- **Preference matrix, $0$-$1$ assignment bijection, and multiplicative Big-$M$ optimality**:
  - `Papers.arxiv_2109_14175.preferenceMatrix`, `Papers.arxiv_2109_14175.IsAssignmentMatrix`,
    `Papers.arxiv_2109_14175.permAssignmentMatrix`,
    `Papers.arxiv_2109_14175.isAssignmentMatrix_iff_exists_perm`,
    `Papers.arxiv_2109_14175.existsUnique_perm_of_isAssignmentMatrix`.
  - `Papers.arxiv_2109_14175.assignmentMatrixObjective`,
    `Papers.arxiv_2109_14175.permAssignmentObjective`,
    `Papers.arxiv_2109_14175.exists_optimal_permAssignment`,
    `Papers.arxiv_2109_14175.exists_optimal_assignmentMatrix`.
  - `Papers.arxiv_2109_14175.permitted_of_optimal_permAssignment_of_bigM`,
    `Papers.arxiv_2109_14175.sum_cost_le_of_optimal_permAssignment_of_bigM`,
    `Papers.arxiv_2109_14175.permitted_of_optimal_euclideanCostMatrix_of_bigM`,
    `Papers.arxiv_2109_14175.zero_dist_forbidden_permAssignment_counterexample`.
- **Ranked optimal and sub-optimal assignments**:
  - `Papers.arxiv_2109_14175.rankedAssignments`,
    `Papers.arxiv_2109_14175.rankedAssignments_nodup`,
    `Papers.arxiv_2109_14175.mem_rankedAssignments`,
    `Papers.arxiv_2109_14175.length_rankedAssignments`,
    `Papers.arxiv_2109_14175.rankedAssignments_ne_nil`,
    `Papers.arxiv_2109_14175.pairwise_le_rankedAssignments`,
    `Papers.arxiv_2109_14175.permAssignmentObjective_rankedAssignments_le_of_le`,
    `Papers.arxiv_2109_14175.head_rankedAssignments_optimal`,
    `Papers.arxiv_2109_14175.erratum_sec3e_ranked_cost_strict_lt`.

## Source correspondence

- `bare_jrnl_v1.tex` (`arXiv:2109.14175v1`):
  - Section II (`\label{Sec:ProblemStatement}`, Fig. `\label{fig:RoadSegmentation}`, lines
    568–580) and Table II (`\label{tab:Parameters}`, lines 1016–1019; Section V-A line 1042):
    decomposition of the control zone $L_{\mathrm{ctrl}} = L_{\mathrm{LCZ}} + L_{\mathrm{CFZ}}$
    and nominal parameters $500 + 500 = 1000\,\mathrm{m}$.
  - Section III-A (`\label{Sec:StageOne}`, Eq. (1), lines 599–606): nearest-lattice-point
    quadratic program $\min_{(x^r, y^r) \in \mathbb{N}^2} ((x_i - x^r_i)^2 + (y_i - y^r_i)^2)$
    solved in closed form by `Papers.arxiv_2109_14175.nearestRCSPoint`.
  - Section III-B (`\label{Sec:Hungary}`, Eqs. (2)–(5), `\label{equ:AssignmentProblem}`, lines
    609–663): Euclidean primary-to-target cost matrix $\mathcal{C}$, lane-preference matrix
    $\mathcal{L}$ with penalty $M > 0$, $0$-$1$ doubly stochastic assignment matrix $\mathcal{A}$,
    weighted $0$-$1$ integer program, equivalence with permutations $\sigma \in S_N$, Big-$M$
    lane-preference enforcement, and ranked assignments $A_1, A_2, \dots, A_{N!}$.
  - Section III-E (`\label{Sec:PathPlanning}`, line 745): non-decreasing cost ordering
    $C_1 \le C_2 \le \dots \le C_{N!}$ along the ranked assignment sequence.

## Formalization notes

- **Section III-B, Eq. (2) (`bare_jrnl_v1.tex`, line 615, `arXiv:2109.14175v1`)**: The displayed
  cost-entry formula reads $c_{ij} = \sqrt{(x^t_k - x^r_i)^2 + (y^t_k - y^r_i)}$, writing an
  unbound target subscript $k$ in place of $j$ and omitting the exponent $2$ on $(y^t_j - y^r_i)$.
  Without the square on the vertical displacement, the literal radicand becomes negative whenever
  $x^t_j = x^r_i$ and $y^t_j < y^r_i$, as witnessed on $(x^r_i, y^r_i) = (0, 2)$ and
  $(x^t_j, y^t_j) = (0, 0)$ in `Papers.arxiv_2109_14175.erratum_eq2_literalRadicand_neg`. Consistent
  with the surrounding prose ("where the Euclidean distance is used as the evaluation index", line
  611), `Papers.arxiv_2109_14175.euclideanDistGrid` and
  `Papers.arxiv_2109_14175.euclideanCostMatrix` use the true Euclidean formula
  $\sqrt{(x^t_j - x^r_i)^2 + (y^t_j - y^r_i)^2}$.
- **Section III-B, Eqs. (3) and (5) (`bare_jrnl_v1.tex`, lines 621–660, `arXiv:2109.14175v1`)**:
  Because the objective $\sum_{i,j} c_{ij} l_{ij} a_{ij}$ multiplies $l_{ij} = M$ by $c_{ij}$, any
  forbidden pair $(i, j)$ at zero Euclidean distance ($c_{ij} = 0$) incurs zero penalty
  $0 \cdot M = 0$ for every $M > 0$
  (`Papers.arxiv_2109_14175.zero_dist_forbidden_permAssignment_counterexample`).
  `Papers.arxiv_2109_14175.permitted_of_optimal_permAssignment_of_bigM` makes explicit the positive
  forbidden-cost lower bound $0 < c_{\min} \le c_{ij}$ (automatically satisfied with $c_{\min} = 1$
  whenever forbidden primary and target grid points are distinct,
  `Papers.arxiv_2109_14175.permitted_of_optimal_euclideanCostMatrix_of_bigM`).
- **Section III-E (`bare_jrnl_v1.tex`, line 745, `arXiv:2109.14175v1`)**: While introducing the
  ranked assignments $A_1, A_2, \dots$ in order of lowest cost, line 745 writes the reversed chain
  $C_1 \ge C_2 \ge C_k$ ($k > 2$), whereas the surrounding argument and line 752 require the
  non-decreasing inequality $C_1 \le C_2 \le C_k$
  (`Papers.arxiv_2109_14175.pairwise_le_rankedAssignments` and
  `Papers.arxiv_2109_14175.erratum_sec3e_ranked_cost_strict_lt`).
-/

@[expose] public section

namespace Papers.arxiv_2109_14175

/-! ### Control-zone decomposition -/

section ControlZone

/-- Total length $L_{\mathrm{ctrl}} = L_{\mathrm{LCZ}} + L_{\mathrm{CFZ}}$ of an intersection
control zone partitioned into a lane-changing zone of length `lLCZ` and a car-following zone of
length `lCFZ`. -/
def controlZoneLength (lLCZ lCFZ : ℝ) : ℝ :=
  lLCZ + lCFZ

/-- Unfolding identity for `controlZoneLength`. -/
theorem controlZoneLength_def (lLCZ lCFZ : ℝ) :
    controlZoneLength lLCZ lCFZ = lLCZ + lCFZ :=
  rfl

@[simp, grind =]
theorem controlZoneLength_zero_left (lCFZ : ℝ) :
    controlZoneLength 0 lCFZ = lCFZ :=
  zero_add lCFZ

@[simp, grind =]
theorem controlZoneLength_zero_right (lLCZ : ℝ) :
    controlZoneLength lLCZ 0 = lLCZ :=
  add_zero lLCZ

/-- Nonnegativity of `controlZoneLength` for nonnegative zone lengths. -/
theorem controlZoneLength_nonneg {lLCZ lCFZ : ℝ} (hLCZ : 0 ≤ lLCZ) (hCFZ : 0 ≤ lCFZ) :
    0 ≤ controlZoneLength lLCZ lCFZ :=
  add_nonneg hLCZ hCFZ

/-- Strict positivity of `controlZoneLength` when both sub-zones have positive length. -/
theorem controlZoneLength_pos {lLCZ lCFZ : ℝ} (hLCZ : 0 < lLCZ) (hCFZ : 0 < lCFZ) :
    0 < controlZoneLength lLCZ lCFZ :=
  add_pos hLCZ hCFZ

/-- Nominal control-zone length identity $500 + 500 = 1000$. -/
@[simp, grind =]
theorem controlZoneLength_five_hundred :
    controlZoneLength 500 500 = 1000 := by
  norm_num [controlZoneLength]

end ControlZone

/-! ### Relative coordinate system (RCS) snapping onto $\mathbb{N} \times \mathbb{N}$ -/

section RCSSnapping

/-- Squared Euclidean snapping cost $(p_1 - q_1)^2 + (p_2 - q_2)^2$ from a continuous planar
position $p \in \mathbb{R} \times \mathbb{R}$ to a nonnegative integer lattice point
$q \in \mathbb{N} \times \mathbb{N}$. -/
def rcsSnapCost (p : ℝ × ℝ) (q : ℕ × ℕ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Unfolding identity for `rcsSnapCost`. -/
theorem rcsSnapCost_def (p : ℝ × ℝ) (q : ℕ × ℕ) :
    rcsSnapCost p q = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 :=
  rfl

/-- The squared Euclidean snapping cost is everywhere nonnegative. -/
theorem rcsSnapCost_nonneg (p : ℝ × ℝ) (q : ℕ × ℕ) :
    0 ≤ rcsSnapCost p q := by
  unfold rcsSnapCost
  positivity

@[simp, grind =]
theorem rcsSnapCost_eq_zero_iff {p : ℝ × ℝ} {q : ℕ × ℕ} :
    rcsSnapCost p q = 0 ↔ p = ((q.1 : ℝ), (q.2 : ℝ)) := by
  rw [rcsSnapCost_def, Prod.ext_iff]
  constructor
  · intro h
    have h1 : (p.1 - q.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h2 : (p.2 - q.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have hp1 : p.1 - q.1 = 0 := sq_eq_zero_iff.mp h1
    have hp2 : p.2 - q.2 = 0 := sq_eq_zero_iff.mp h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hp1, hp2⟩
    simp [hp1, hp2]

/-- Nearest natural number to a real coordinate $x \in \mathbb{R}$, clamping nonpositive values to
$0$ and rounding positive values via $\lfloor x + 1/2 \rfloor_+$. -/
noncomputable def nearestNat (x : ℝ) : ℕ :=
  if x ≤ 0 then 0 else ⌊x + 1 / 2⌋₊

/-- Unfolding identity for `nearestNat`. -/
theorem nearestNat_def (x : ℝ) :
    nearestNat x = if x ≤ 0 then 0 else ⌊x + 1 / 2⌋₊ :=
  rfl

/-- `nearestNat` vanishes on nonpositive real inputs. -/
theorem nearestNat_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    nearestNat x = 0 :=
  ite_eq_left hx

/-- On positive real inputs, `nearestNat x` equals $\lfloor x + 1/2 \rfloor_+$. -/
theorem nearestNat_of_pos {x : ℝ} (hx : 0 < x) :
    nearestNat x = ⌊x + 1 / 2⌋₊ :=
  ite_eq_right (not_le.mpr hx)

@[simp, grind =]
theorem nearestNat_zero : nearestNat 0 = 0 := by
  simp [nearestNat]

@[simp, grind =]
theorem nearestNat_natCast (n : ℕ) : nearestNat (n : ℝ) = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [nearestNat_of_pos hpos, Nat.floor_eq_iff (by linarith)]
    exact ⟨by linarith, by linarith⟩

/-- One-dimensional optimality: `nearestNat x` minimizes $(x - n)^2$ over all $n \in \mathbb{N}$. -/
theorem sq_sub_nearestNat_le (x : ℝ) (n : ℕ) :
    (x - nearestNat x) ^ 2 ≤ (x - n) ^ 2 := by
  by_cases hx : x ≤ 0
  · rw [nearestNat_of_nonpos hx, Nat.cast_zero]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · push Not at hx
    rw [nearestNat_of_pos hx]
    set m := ⌊x + 1 / 2⌋₊
    have hm_le : (m : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
    have hlt_m : x + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (x + 1 / 2)
    rcases lt_trichotomy n m with hnm | rfl | hmn
    · have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hnm
      nlinarith
    · exact le_rfl
    · have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hmn
      nlinarith

/-- For any nonnegative real coordinate $x \ge 0$, rounding to `nearestNat x` incurs squared error
at most $1/4$. -/
theorem sq_sub_nearestNat_le_quarter {x : ℝ} (hx : 0 ≤ x) :
    (x - nearestNat x) ^ 2 ≤ 1 / 4 := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · norm_num [nearestNat]
  · rw [nearestNat_of_pos hpos]
    set m := ⌊x + 1 / 2⌋₊
    have hm_le : (m : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
    have hlt_m : x + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (x + 1 / 2)
    nlinarith

/-- Nearest lattice point $(x^r, y^r) \in \mathbb{N} \times \mathbb{N}$ in the relative coordinate
system to a planar vehicle position $p \in \mathbb{R} \times \mathbb{R}$. -/
noncomputable def nearestRCSPoint (p : ℝ × ℝ) : ℕ × ℕ :=
  (nearestNat p.1, nearestNat p.2)

/-- Unfolding identity for `nearestRCSPoint`. -/
theorem nearestRCSPoint_def (p : ℝ × ℝ) :
    nearestRCSPoint p = (nearestNat p.1, nearestNat p.2) :=
  rfl

@[simp, grind =]
theorem nearestRCSPoint_fst (p : ℝ × ℝ) :
    (nearestRCSPoint p).1 = nearestNat p.1 :=
  rfl

@[simp, grind =]
theorem nearestRCSPoint_snd (p : ℝ × ℝ) :
    (nearestRCSPoint p).2 = nearestNat p.2 :=
  rfl

@[simp, grind =]
theorem nearestRCSPoint_natCast (q : ℕ × ℕ) :
    nearestRCSPoint (q.1, q.2) = q :=
  Prod.ext (nearestNat_natCast q.1) (nearestNat_natCast q.2)

/-- Global optimality of `nearestRCSPoint`: for every planar position $p \in \mathbb{R}^2$ and
lattice point $q \in \mathbb{N}^2$, `nearestRCSPoint p` achieves no larger `rcsSnapCost` than
`q`. -/
theorem rcsSnapCost_nearestRCSPoint_le (p : ℝ × ℝ) (q : ℕ × ℕ) :
    rcsSnapCost p (nearestRCSPoint p) ≤ rcsSnapCost p q :=
  add_le_add (sq_sub_nearestNat_le p.1 q.1) (sq_sub_nearestNat_le p.2 q.2)

/-- Set-theoretic least-element characterization of `nearestRCSPoint p` over the full range of
`rcsSnapCost p` on $\mathbb{N} \times \mathbb{N}$. -/
theorem isLeast_rcsSnapCost_range (p : ℝ × ℝ) :
    IsLeast (Set.range (rcsSnapCost p)) (rcsSnapCost p (nearestRCSPoint p)) :=
  ⟨⟨nearestRCSPoint p, rfl⟩, by
    rintro _ ⟨q, rfl⟩
    exact rcsSnapCost_nearestRCSPoint_le p q⟩

/-- For any vehicle position $p \in \mathbb{R}_{\ge 0}^2$ in the nonnegative quadrant, snapping to
`nearestRCSPoint p` incurs total squared Euclidean error at most $1/2$. -/
theorem rcsSnapCost_nearestRCSPoint_le_half {p : ℝ × ℝ} (hx : 0 ≤ p.1) (hy : 0 ≤ p.2) :
    rcsSnapCost p (nearestRCSPoint p) ≤ 1 / 2 := by
  have hx' := sq_sub_nearestNat_le_quarter hx
  have hy' := sq_sub_nearestNat_le_quarter hy
  rw [rcsSnapCost_def, nearestRCSPoint_fst, nearestRCSPoint_snd]
  linarith

/-- Sharpness of the $1/2$ squared-snapping-error bound on $\mathbb{R}_{\ge 0}^2$, attained at the
cell center $(1/2, 1/2)$. -/
theorem rcsSnapCost_nearestRCSPoint_half_half :
    rcsSnapCost (1 / 2, 1 / 2) (nearestRCSPoint (1 / 2, 1 / 2)) = 1 / 2 := by
  have h1 : nearestNat (1 / 2 : ℝ) = 1 := by
    rw [nearestNat_of_pos (by norm_num), Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [rcsSnapCost_def, nearestRCSPoint_fst, nearestRCSPoint_snd, h1]
  norm_num

end RCSSnapping

/-! ### Euclidean grid distance and vehicle-target cost matrix -/

section EuclideanCost

/-- Euclidean distance $\sqrt{(q_1 - p_1)^2 + (q_2 - p_2)^2}$ between two grid points
$p, q \in \mathbb{N} \times \mathbb{N}$ in the relative coordinate system. -/
noncomputable def euclideanDistGrid (p q : ℕ × ℕ) : ℝ :=
  Real.sqrt (((q.1 : ℝ) - p.1) ^ 2 + ((q.2 : ℝ) - p.2) ^ 2)

/-- Unfolding identity for `euclideanDistGrid`. -/
theorem euclideanDistGrid_def (p q : ℕ × ℕ) :
    euclideanDistGrid p q = Real.sqrt (((q.1 : ℝ) - p.1) ^ 2 + ((q.2 : ℝ) - p.2) ^ 2) :=
  rfl

@[simp, grind =]
theorem euclideanDistGrid_self (p : ℕ × ℕ) :
    euclideanDistGrid p p = 0 := by
  simp [euclideanDistGrid]

/-- Symmetry of `euclideanDistGrid`. -/
theorem euclideanDistGrid_comm (p q : ℕ × ℕ) :
    euclideanDistGrid p q = euclideanDistGrid q p := by
  rw [euclideanDistGrid_def, euclideanDistGrid_def]
  exact congr_arg Real.sqrt (by ring)

/-- Nonnegativity of `euclideanDistGrid`. -/
theorem euclideanDistGrid_nonneg (p q : ℕ × ℕ) :
    0 ≤ euclideanDistGrid p q :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_euclideanDistGrid (p q : ℕ × ℕ) :
    euclideanDistGrid p q ^ 2 = ((q.1 : ℝ) - p.1) ^ 2 + ((q.2 : ℝ) - p.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp, grind =]
theorem euclideanDistGrid_eq_zero_iff {p q : ℕ × ℕ} :
    euclideanDistGrid p q = 0 ↔ p = q := by
  rw [euclideanDistGrid_def, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    have h1 : ((q.1 : ℝ) - p.1) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((q.1 : ℝ) - p.1), sq_nonneg ((q.2 : ℝ) - p.2)]
    have h2 : ((q.2 : ℝ) - p.2) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((q.1 : ℝ) - p.1), sq_nonneg ((q.2 : ℝ) - p.2)]
    have hq1 : (q.1 : ℝ) = p.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hq2 : (q.2 : ℝ) = p.2 := sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
    exact Prod.ext (Nat.cast_injective hq1).symm (Nat.cast_injective hq2).symm
  · rintro rfl
    simp

@[simp, grind =]
theorem euclideanDistGrid_pos_iff {p q : ℕ × ℕ} :
    0 < euclideanDistGrid p q ↔ p ≠ q := by
  constructor
  · rintro hpos rfl
    simp at hpos
  · intro hne
    exact lt_of_le_of_ne (euclideanDistGrid_nonneg p q)
      (Ne.symm (euclideanDistGrid_eq_zero_iff.not.mpr hne))

private lemma one_le_sq_sub_natCast_of_ne {m n : ℕ} (h : m ≠ n) :
    (1 : ℝ) ≤ ((n : ℝ) - m) ^ 2 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hle : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith
  · have hle : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hgt
    nlinarith

/-- Distinct lattice points in $\mathbb{N} \times \mathbb{N}$ lie at Euclidean distance at least
$1$. -/
theorem one_le_euclideanDistGrid_of_ne {p q : ℕ × ℕ} (hpq : p ≠ q) :
    1 ≤ euclideanDistGrid p q := by
  rw [euclideanDistGrid_def, Real.le_sqrt (by norm_num) (by positivity)]
  have h12 : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra h
    push Not at h
    exact hpq (Prod.ext h.1 h.2)
  rcases h12 with h1 | h2
  · have hsq := one_le_sq_sub_natCast_of_ne h1
    nlinarith [sq_nonneg ((q.2 : ℝ) - p.2)]
  · have hsq := one_le_sq_sub_natCast_of_ne h2
    nlinarith [sq_nonneg ((q.1 : ℝ) - p.1)]

/-- Triangle inequality for `euclideanDistGrid` on $\mathbb{N} \times \mathbb{N}$. -/
theorem euclideanDistGrid_triangle (p q r : ℕ × ℕ) :
    euclideanDistGrid p r ≤ euclideanDistGrid p q + euclideanDistGrid q r := by
  set a₁ : ℝ := (q.1 : ℝ) - p.1
  set b₁ : ℝ := (q.2 : ℝ) - p.2
  set a₂ : ℝ := (r.1 : ℝ) - q.1
  set b₂ : ℝ := (r.2 : ℝ) - q.2
  set d₁ : ℝ := euclideanDistGrid p q
  set d₂ : ℝ := euclideanDistGrid q r
  have hd₁_nonneg : 0 ≤ d₁ := euclideanDistGrid_nonneg p q
  have hd₂_nonneg : 0 ≤ d₂ := euclideanDistGrid_nonneg q r
  have hd₁_sq : d₁ ^ 2 = a₁ ^ 2 + b₁ ^ 2 := sq_euclideanDistGrid p q
  have hd₂_sq : d₂ ^ 2 = a₂ ^ 2 + b₂ ^ 2 := sq_euclideanDistGrid q r
  have hcs_sq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (d₁ * d₂) ^ 2 := by
    have hdiff : (d₁ * d₂) ^ 2 - (a₁ * a₂ + b₁ * b₂) ^ 2 = (a₁ * b₂ - a₂ * b₁) ^ 2 := by
      calc
        (d₁ * d₂) ^ 2 - (a₁ * a₂ + b₁ * b₂) ^ 2
            = d₁ ^ 2 * d₂ ^ 2 - (a₁ * a₂ + b₁ * b₂) ^ 2 := by ring
        _ = (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) - (a₁ * a₂ + b₁ * b₂) ^ 2 := by
              rw [hd₁_sq, hd₂_sq]
        _ = (a₁ * b₂ - a₂ * b₁) ^ 2 := by ring
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ d₁ * d₂ := by
    by_cases hpos : a₁ * a₂ + b₁ * b₂ ≤ 0
    · exact hpos.trans (mul_nonneg hd₁_nonneg hd₂_nonneg)
    · push Not at hpos
      have hdprod : 0 ≤ d₁ * d₂ := mul_nonneg hd₁_nonneg hd₂_nonneg
      nlinarith
  have hpr : ((r.1 : ℝ) - p.1) ^ 2 + ((r.2 : ℝ) - p.2) ^ 2 ≤ (d₁ + d₂) ^ 2 := by
    have hr1 : (r.1 : ℝ) - p.1 = a₁ + a₂ := by ring
    have hr2 : (r.2 : ℝ) - p.2 = b₁ + b₂ := by ring
    rw [hr1, hr2]
    nlinarith
  rw [euclideanDistGrid_def]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg hd₁_nonneg hd₂_nonneg, hpr⟩

/-- The $N \times N$ Euclidean assignment cost matrix $\mathcal{C} = [c_{ij}]$ whose $(i, j)$ entry
is the grid Euclidean distance from vehicle $i$'s primary position `primary i` to target position
`target j`. -/
noncomputable def euclideanCostMatrix {N : ℕ} (primary target : Fin N → ℕ × ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ euclideanDistGrid (primary i) (target j)

/-- Unfolding identity for `euclideanCostMatrix`. -/
theorem euclideanCostMatrix_def {N : ℕ} (primary target : Fin N → ℕ × ℕ) :
    euclideanCostMatrix primary target =
      Matrix.of fun i j ↦ euclideanDistGrid (primary i) (target j) :=
  rfl

@[simp, grind =]
theorem euclideanCostMatrix_apply {N : ℕ} (primary target : Fin N → ℕ × ℕ) (i j : Fin N) :
    euclideanCostMatrix primary target i j = euclideanDistGrid (primary i) (target j) :=
  rfl

/-- Every entry of `euclideanCostMatrix` is nonnegative. -/
theorem euclideanCostMatrix_nonneg {N : ℕ} (primary target : Fin N → ℕ × ℕ) (i j : Fin N) :
    0 ≤ euclideanCostMatrix primary target i j :=
  euclideanDistGrid_nonneg (primary i) (target j)

/-- Unsquared vertical-displacement expression $(q_1 - p_1)^2 + (q_2 - p_2)$ omitting the exponent
$2$ on the second coordinate difference. -/
def paperLiteralRadicand (p q : ℕ × ℕ) : ℝ :=
  ((q.1 : ℝ) - p.1) ^ 2 + ((q.2 : ℝ) - p.2)

/-- Unfolding identity for `paperLiteralRadicand`. -/
theorem paperLiteralRadicand_def (p q : ℕ × ℕ) :
    paperLiteralRadicand p q = ((q.1 : ℝ) - p.1) ^ 2 + ((q.2 : ℝ) - p.2) :=
  rfl

/-- Concrete lattice-point witness $p = (0, 2)$, $q = (0, 0)$ showing that `paperLiteralRadicand`
takes strictly negative values on $\mathbb{N} \times \mathbb{N}$ and its real square root differs
from `euclideanDistGrid`. -/
theorem erratum_eq2_literalRadicand_neg :
    paperLiteralRadicand (0, 2) (0, 0) < 0 ∧
      Real.sqrt (paperLiteralRadicand (0, 2) (0, 0)) ≠ euclideanDistGrid (0, 2) (0, 0) := by
  have hneg : paperLiteralRadicand (0, 2) (0, 0) = -2 := by
    norm_num [paperLiteralRadicand]
  refine ⟨by linarith, ?_⟩
  rw [hneg, Real.sqrt_eq_zero_of_nonpos (by norm_num)]
  have hpos : 0 < euclideanDistGrid (0, 2) (0, 0) :=
    euclideanDistGrid_pos_iff.mpr (by decide)
  linarith

end EuclideanCost

/-! ### Preference matrix, $0$-$1$ assignment matrices, and Big-$M$ optimality -/

section AssignmentProblem

/-- Lane-preference penalty matrix $\mathcal{L} = [l_{ij}]$ assigning weight $1$ when vehicle $i$
is permitted to occupy target $j$ and penalty weight $M$ otherwise. -/
def preferenceMatrix {N : ℕ} (permitted : Fin N → Fin N → Prop) [DecidableRel permitted]
    (M : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if permitted i j then 1 else M

/-- Unfolding identity for `preferenceMatrix`. -/
theorem preferenceMatrix_def {N : ℕ} (permitted : Fin N → Fin N → Prop) [DecidableRel permitted]
    (M : ℝ) :
    preferenceMatrix permitted M = Matrix.of fun i j ↦ if permitted i j then 1 else M :=
  rfl

@[simp, grind =]
theorem preferenceMatrix_apply {N : ℕ} (permitted : Fin N → Fin N → Prop) [DecidableRel permitted]
    (M : ℝ) (i j : Fin N) :
    preferenceMatrix permitted M i j = if permitted i j then 1 else M :=
  rfl

/-- Every entry of `preferenceMatrix permitted M` is strictly positive when $0 < M$. -/
theorem preferenceMatrix_pos {N : ℕ} (permitted : Fin N → Fin N → Prop) [DecidableRel permitted]
    {M : ℝ} (hM : 0 < M) (i j : Fin N) :
    0 < preferenceMatrix permitted M i j := by
  rw [preferenceMatrix_apply]
  split_ifs
  · exact zero_lt_one
  · exact hM

/-- A real $N \times N$ matrix $A$ is a $0$-$1$ assignment matrix if all entries lie in $\{0, 1\}$
and every column sum and row sum equals $1$. -/
def IsAssignmentMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ j, ∑ i, A i j = 1) ∧ (∀ i, ∑ j, A i j = 1)

/-- Unfolding equivalence for `IsAssignmentMatrix`. -/
theorem isAssignmentMatrix_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    IsAssignmentMatrix A ↔
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ j, ∑ i, A i j = 1) ∧ (∀ i, ∑ j, A i j = 1) :=
  Iff.rfl

/-- Every entry of a $0$-$1$ assignment matrix is nonnegative. -/
theorem IsAssignmentMatrix.entry_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsAssignmentMatrix A) (i j : Fin N) :
    0 ≤ A i j := by
  rcases hA.1 i j with h0 | h1 <;> linarith

/-- The $0$-$1$ permutation matrix associated with a bijection $\sigma \in S_N$, with $(i, j)$
entry $1$ when $\sigma(i) = j$ and $0$ otherwise. -/
def permAssignmentMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if σ i = j then 1 else 0

/-- Unfolding identity for `permAssignmentMatrix`. -/
theorem permAssignmentMatrix_def {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permAssignmentMatrix σ = Matrix.of fun i j ↦ if σ i = j then 1 else 0 :=
  rfl

@[simp, grind =]
theorem permAssignmentMatrix_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    permAssignmentMatrix σ i j = if σ i = j then 1 else 0 :=
  rfl

/-- Every permutation matrix `permAssignmentMatrix σ` satisfies the $0$-$1$ assignment-matrix
constraints. -/
theorem isAssignmentMatrix_permAssignmentMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    IsAssignmentMatrix (permAssignmentMatrix σ) := by
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [permAssignmentMatrix_apply]
    by_cases h : σ i = j <;> simp [h]
  · simp [permAssignmentMatrix_apply, ← σ.eq_symm_apply]
  · simp [permAssignmentMatrix_apply]

/-- The map $\sigma \mapsto \mathrm{permAssignmentMatrix}(\sigma)$ from permutations of `Fin N` to
real $N \times N$ matrices is injective. -/
theorem permAssignmentMatrix_injective {N : ℕ} :
    Function.Injective (@permAssignmentMatrix N) := by
  intro σ₁ σ₂ hmat
  ext i
  have h := congr_arg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i (σ₁ i)) hmat
  simp only [permAssignmentMatrix_apply, ↓reduceIte] at h
  by_contra hne
  have hne' : σ₂ i ≠ σ₁ i := Ne.symm (Fin.ext_iff.ne.mpr hne)
  simp [hne'] at h

/-- Exact characterization of $0$-$1$ assignment matrices: an $N \times N$ real matrix satisfies
`IsAssignmentMatrix` if and only if it is the permutation matrix of a permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,N)$. -/
theorem isAssignmentMatrix_iff_exists_perm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    IsAssignmentMatrix A ↔ ∃ σ : Equiv.Perm (Fin N), A = permAssignmentMatrix σ := by
  constructor
  · intro hA
    classical
    obtain ⟨h01, hcol, hrow⟩ := hA
    have hnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by
      rcases h01 i j with h0 | h1 <;> linarith
    have hex_row : ∀ i, ∃ j, A i j = 1 := by
      intro i
      by_contra hnone
      push Not at hnone
      have hzero : ∀ j, A i j = 0 := fun j ↦ (h01 i j).resolve_right (hnone j)
      have hsum := hrow i
      simp [hzero] at hsum
    have huniq_row : ∀ i j₁ j₂, A i j₁ = 1 → A i j₂ = 1 → j₁ = j₂ := by
      intro i j₁ j₂ hj₁ hj₂
      by_contra hne
      have hpair : ∑ j ∈ ({j₁, j₂} : Finset (Fin N)), A i j ≤ ∑ j, A i j :=
        Finset.sum_le_univ_sum_of_nonneg (fun j ↦ hnn i j)
      rw [Finset.sum_pair hne, hj₁, hj₂, hrow i] at hpair
      linarith
    have huniq_col : ∀ i₁ i₂ j, A i₁ j = 1 → A i₂ j = 1 → i₁ = i₂ := by
      intro i₁ i₂ j hi₁ hi₂
      by_contra hne
      have hpair : ∑ i ∈ ({i₁, i₂} : Finset (Fin N)), A i j ≤ ∑ i, A i j :=
        Finset.sum_le_univ_sum_of_nonneg (fun i ↦ hnn i j)
      rw [Finset.sum_pair hne, hi₁, hi₂, hcol j] at hpair
      linarith
    let f : Fin N → Fin N := fun i ↦ Classical.choose (hex_row i)
    have hf : ∀ i, A i (f i) = 1 := fun i ↦ Classical.choose_spec (hex_row i)
    have hf_inj : Function.Injective f := fun i₁ i₂ hfi ↦
      huniq_col i₁ i₂ (f i₁) (hf i₁) (hfi ▸ hf i₂)
    let σ : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hσ : ∀ i, σ i = f i := fun _ ↦ rfl
    refine ⟨σ, ?_⟩
    ext i j
    rw [permAssignmentMatrix_apply, hσ i]
    by_cases hij : f i = j
    · rw [ite_eq_left hij, ← hij, hf i]
    · rw [ite_eq_right hij]
      exact (h01 i j).resolve_right fun hij1 ↦ hij (huniq_row i (f i) j (hf i) hij1)
  · rintro ⟨σ, rfl⟩
    exact isAssignmentMatrix_permAssignmentMatrix σ

/-- Every $0$-$1$ assignment matrix corresponds to a unique permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,N)$. -/
theorem existsUnique_perm_of_isAssignmentMatrix {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsAssignmentMatrix A) :
    ∃! σ : Equiv.Perm (Fin N), A = permAssignmentMatrix σ := by
  obtain ⟨σ, rfl⟩ := (isAssignmentMatrix_iff_exists_perm A).mp hA
  exact ⟨σ, rfl, fun τ hτ ↦ permAssignmentMatrix_injective hτ.symm⟩

/-- Bilinear $0$-$1$ assignment objective $\sum_{i, j} C_{ij} L_{ij} A_{ij}$ for cost matrix $C$,
preference matrix $L$, and matrix variable $A$. -/
def assignmentMatrixObjective {N : ℕ} (C L A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * L i j * A i j

/-- Unfolding identity for `assignmentMatrixObjective`. -/
theorem assignmentMatrixObjective_def {N : ℕ} (C L A : Matrix (Fin N) (Fin N) ℝ) :
    assignmentMatrixObjective C L A = ∑ i, ∑ j, C i j * L i j * A i j :=
  rfl

/-- Permutation assignment objective $\sum_i C_{i, \sigma(i)} L_{i, \sigma(i)}$ induced by a
vehicle-to-target bijection $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,N)$. -/
def permAssignmentObjective {N : ℕ} (C L : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i, C i (σ i) * L i (σ i)

/-- Unfolding identity for `permAssignmentObjective`. -/
theorem permAssignmentObjective_def {N : ℕ} (C L : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    permAssignmentObjective C L σ = ∑ i, C i (σ i) * L i (σ i) :=
  rfl

@[simp, grind =]
theorem assignmentMatrixObjective_permAssignmentMatrix {N : ℕ}
    (C L : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) :
    assignmentMatrixObjective C L (permAssignmentMatrix σ) = permAssignmentObjective C L σ := by
  simp [assignmentMatrixObjective, permAssignmentObjective, permAssignmentMatrix_apply]

/-- Nonnegativity of `permAssignmentObjective` for entrywise nonnegative cost and preference
matrices. -/
theorem permAssignmentObjective_nonneg {N : ℕ} {C L : Matrix (Fin N) (Fin N) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hL : ∀ i j, 0 ≤ L i j) (σ : Equiv.Perm (Fin N)) :
    0 ≤ permAssignmentObjective C L σ :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i (σ i)) (hL i (σ i))

/-- On any lane-permitted bijection $\sigma$, `permAssignmentObjective` with
`preferenceMatrix permitted M` reduces to the unpenalized total cost $\sum_i C_{i, \sigma(i)}$. -/
theorem permAssignmentObjective_preferenceMatrix_of_permitted {N : ℕ}
    (C : Matrix (Fin N) (Fin N) ℝ) (permitted : Fin N → Fin N → Prop) [DecidableRel permitted]
    (M : ℝ) {σ : Equiv.Perm (Fin N)} (hσ : ∀ i, permitted i (σ i)) :
    permAssignmentObjective C (preferenceMatrix permitted M) σ = ∑ i, C i (σ i) := by
  rw [permAssignmentObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [preferenceMatrix_apply, ite_eq_left (hσ i), mul_one]

/-- Existence of a globally optimal vehicle-target permutation minimizing
`permAssignmentObjective C L` over $\mathrm{Perm}(\mathrm{Fin}\,N)$. -/
theorem exists_optimal_permAssignment {N : ℕ} (C L : Matrix (Fin N) (Fin N) ℝ) :
    ∃ σ_opt : Equiv.Perm (Fin N),
      ∀ σ : Equiv.Perm (Fin N),
        permAssignmentObjective C L σ_opt ≤ permAssignmentObjective C L σ := by
  obtain ⟨σ_opt, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (permAssignmentObjective C L) Finset.univ_nonempty
  exact ⟨σ_opt, fun σ ↦ hmin σ (Finset.mem_univ σ)⟩

/-- Existence of a globally optimal $0$-$1$ assignment matrix minimizing
`assignmentMatrixObjective C L` over all matrices satisfying `IsAssignmentMatrix`. -/
theorem exists_optimal_assignmentMatrix {N : ℕ} (C L : Matrix (Fin N) (Fin N) ℝ) :
    ∃ A_opt : Matrix (Fin N) (Fin N) ℝ,
      IsAssignmentMatrix A_opt ∧
        ∀ A : Matrix (Fin N) (Fin N) ℝ, IsAssignmentMatrix A →
          assignmentMatrixObjective C L A_opt ≤ assignmentMatrixObjective C L A := by
  obtain ⟨σ_opt, hopt⟩ := exists_optimal_permAssignment C L
  refine ⟨permAssignmentMatrix σ_opt, isAssignmentMatrix_permAssignmentMatrix σ_opt, ?_⟩
  intro A hA
  obtain ⟨σ, rfl⟩ := (isAssignmentMatrix_iff_exists_perm A).mp hA
  simpa using hopt σ

/-- Multiplicative Big-$M$ lane-preference enforcement: if costs are nonnegative, a permitted
assignment $\sigma_0$ exists, every forbidden pair $(i, j)$ has cost bounded below by
$0 < c_{\min} \le C_{ij}$, and $(\sum_i C_{i, \sigma_0(i)}) / c_{\min} < M$, then every optimal
permutation $\sigma_{\mathrm{opt}}$ assigns all vehicles to permitted targets and achieves total
unpenalized cost $\sum_i C_{i, \sigma_{\mathrm{opt}}(i)}$. -/
theorem permitted_of_optimal_permAssignment_of_bigM {N : ℕ} {C : Matrix (Fin N) (Fin N) ℝ}
    (hC_nonneg : ∀ i j, 0 ≤ C i j) {permitted : Fin N → Fin N → Prop} [DecidableRel permitted]
    {M cMin : ℝ} {σ₀ σ_opt : Equiv.Perm (Fin N)} (hσ₀ : ∀ i, permitted i (σ₀ i))
    (hcMin_pos : 0 < cMin) (hcMin_le : ∀ i j, ¬ permitted i j → cMin ≤ C i j)
    (hM : (∑ i, C i (σ₀ i)) / cMin < M)
    (hopt : ∀ σ : Equiv.Perm (Fin N),
      permAssignmentObjective C (preferenceMatrix permitted M) σ_opt ≤
        permAssignmentObjective C (preferenceMatrix permitted M) σ) :
    (∀ i, permitted i (σ_opt i)) ∧
      permAssignmentObjective C (preferenceMatrix permitted M) σ_opt = ∑ i, C i (σ_opt i) := by
  have hsum₀_nonneg : 0 ≤ ∑ i, C i (σ₀ i) :=
    Finset.sum_nonneg fun i _ ↦ hC_nonneg i (σ₀ i)
  have hM_pos : 0 < M := lt_of_le_of_lt (div_nonneg hsum₀_nonneg hcMin_pos.le) hM
  have hterm_nonneg : ∀ i, 0 ≤ C i (σ_opt i) * preferenceMatrix permitted M i (σ_opt i) :=
    fun i ↦ mul_nonneg (hC_nonneg i (σ_opt i))
      (preferenceMatrix_pos permitted hM_pos i (σ_opt i)).le
  have hperm : ∀ i, permitted i (σ_opt i) := by
    intro i₀
    by_contra hi₀
    have hc_le : cMin ≤ C i₀ (σ_opt i₀) := hcMin_le i₀ (σ_opt i₀) hi₀
    have hsingle : cMin * M ≤ C i₀ (σ_opt i₀) * preferenceMatrix permitted M i₀ (σ_opt i₀) := by
      rw [preferenceMatrix_apply, ite_eq_right hi₀]
      exact mul_le_mul_of_nonneg_right hc_le hM_pos.le
    have hsum_ge :
        cMin * M ≤ permAssignmentObjective C (preferenceMatrix permitted M) σ_opt := by
      rw [permAssignmentObjective_def]
      exact hsingle.trans (Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ i₀))
    have hsum_le :
        permAssignmentObjective C (preferenceMatrix permitted M) σ_opt ≤ ∑ i, C i (σ₀ i) :=
      (hopt σ₀).trans_eq (permAssignmentObjective_preferenceMatrix_of_permitted C permitted M hσ₀)
    have hlt_prod : ∑ i, C i (σ₀ i) < cMin * M := by
      have h' := (div_lt_iff₀ hcMin_pos).mp hM
      linarith
    linarith
  exact ⟨hperm, permAssignmentObjective_preferenceMatrix_of_permitted C permitted M hperm⟩

/-- Under the Big-$M$ hypotheses of `permitted_of_optimal_permAssignment_of_bigM`, any optimal
permutation minimizes the unpenalized cost $\sum_i C_{i, \sigma(i)}$ over all permitted
assignments. -/
theorem sum_cost_le_of_optimal_permAssignment_of_bigM {N : ℕ} {C : Matrix (Fin N) (Fin N) ℝ}
    (hC_nonneg : ∀ i j, 0 ≤ C i j) {permitted : Fin N → Fin N → Prop} [DecidableRel permitted]
    {M cMin : ℝ} {σ₀ σ_opt : Equiv.Perm (Fin N)} (hσ₀ : ∀ i, permitted i (σ₀ i))
    (hcMin_pos : 0 < cMin) (hcMin_le : ∀ i j, ¬ permitted i j → cMin ≤ C i j)
    (hM : (∑ i, C i (σ₀ i)) / cMin < M)
    (hopt : ∀ σ : Equiv.Perm (Fin N),
      permAssignmentObjective C (preferenceMatrix permitted M) σ_opt ≤
        permAssignmentObjective C (preferenceMatrix permitted M) σ)
    {σ : Equiv.Perm (Fin N)} (hσ : ∀ i, permitted i (σ i)) :
    ∑ i, C i (σ_opt i) ≤ ∑ i, C i (σ i) := by
  have hopt_eq :=
    (permitted_of_optimal_permAssignment_of_bigM hC_nonneg hσ₀ hcMin_pos hcMin_le hM hopt).2
  rw [← hopt_eq, ← permAssignmentObjective_preferenceMatrix_of_permitted C permitted M hσ]
  exact hopt σ

/-- Specialization of Big-$M$ preference enforcement to `euclideanCostMatrix`: whenever every
forbidden vehicle-target pair $(i, j)$ occupies distinct lattice coordinates
(`primary i ≠ target j`), taking
$M > \sum_i \mathrm{euclideanDistGrid}(\mathrm{primary}(i), \mathrm{target}(\sigma_0(i)))$ ensures
every optimal assignment is permitted. -/
theorem permitted_of_optimal_euclideanCostMatrix_of_bigM {N : ℕ}
    {primary target : Fin N → ℕ × ℕ} {permitted : Fin N → Fin N → Prop} [DecidableRel permitted]
    {M : ℝ} {σ₀ σ_opt : Equiv.Perm (Fin N)} (hσ₀ : ∀ i, permitted i (σ₀ i))
    (hne : ∀ i j, ¬ permitted i j → primary i ≠ target j)
    (hM : (∑ i, euclideanDistGrid (primary i) (target (σ₀ i))) < M)
    (hopt : ∀ σ : Equiv.Perm (Fin N),
      permAssignmentObjective (euclideanCostMatrix primary target)
          (preferenceMatrix permitted M) σ_opt ≤
        permAssignmentObjective (euclideanCostMatrix primary target)
          (preferenceMatrix permitted M) σ) :
    (∀ i, permitted i (σ_opt i)) ∧
      permAssignmentObjective (euclideanCostMatrix primary target)
          (preferenceMatrix permitted M) σ_opt =
        ∑ i, euclideanDistGrid (primary i) (target (σ_opt i)) :=
  permitted_of_optimal_permAssignment_of_bigM
    (euclideanCostMatrix_nonneg primary target) hσ₀ zero_lt_one
    (fun i j hij ↦ one_le_euclideanDistGrid_of_ne (hne i j hij))
    (by simpa [div_one] using hM) hopt

/-- Sharpness witness for the positive forbidden-cost lower bound $0 < c_{\min}$: on a two-vehicle
Euclidean grid instance where each vehicle's primary position coincides with its forbidden target
($c_{0,0} = c_{1,1} = 0$), a permitted bijection exists ($\sigma_0 = \mathrm{swap}(0, 1)$), yet for
every $M > 0$ the completely forbidden identity assignment achieves strictly smaller objective $0$
than every permitted assignment and is globally optimal. -/
theorem zero_dist_forbidden_permAssignment_counterexample :
    let primary : Fin 2 → ℕ × ℕ := fun i ↦ if i = 0 then (0, 0) else (0, 2)
    let target : Fin 2 → ℕ × ℕ := fun j ↦ if j = 0 then (0, 0) else (0, 2)
    let permitted : Fin 2 → Fin 2 → Prop := fun i j ↦ i ≠ j
    let C := euclideanCostMatrix primary target
    (∃ σ₀ : Equiv.Perm (Fin 2), ∀ i, permitted i (σ₀ i)) ∧
      ∀ M : ℝ, 0 < M →
        (∀ σ : Equiv.Perm (Fin 2),
          permAssignmentObjective C (preferenceMatrix permitted M) 1 ≤
            permAssignmentObjective C (preferenceMatrix permitted M) σ) ∧
          ¬ ∀ i, permitted i ((1 : Equiv.Perm (Fin 2)) i) := by
  intro primary target permitted C
  refine ⟨⟨Equiv.swap 0 1, ?_⟩, fun M hM ↦ ⟨?_, ?_⟩⟩
  · intro i
    fin_cases i <;> decide
  · intro σ
    have hzero : permAssignmentObjective C (preferenceMatrix permitted M) 1 = 0 := by
      simp [permAssignmentObjective, C, primary, target]
    rw [hzero]
    exact permAssignmentObjective_nonneg (euclideanCostMatrix_nonneg primary target)
      (fun i j ↦ (preferenceMatrix_pos permitted hM i j).le) σ
  · intro hperm
    exact hperm 0 rfl

end AssignmentProblem

/-! ### Ranked optimal and sub-optimal assignments $A_1, A_2, \dots, A_{N!}$ -/

section RankedAssignments

/-- Complete duplicate-free enumeration of all $N!$ vehicle-target permutations in
$\mathrm{Perm}(\mathrm{Fin}\,N)$, ordered in non-decreasing order of
`permAssignmentObjective C L`. -/
noncomputable def rankedAssignments {N : ℕ} (C L : Matrix (Fin N) (Fin N) ℝ) :
    List (Equiv.Perm (Fin N)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin N))).toList.mergeSort fun σ₁ σ₂ ↦
    @decide (permAssignmentObjective C L σ₁ ≤ permAssignmentObjective C L σ₂)
      (Classical.propDecidable _)

/-- Unfolding identity for `rankedAssignments`. -/
theorem rankedAssignments_def {N : ℕ} (C L : Matrix (Fin N) (Fin N) ℝ) :
    rankedAssignments C L =
      (Finset.univ : Finset (Equiv.Perm (Fin N))).toList.mergeSort fun σ₁ σ₂ ↦
        @decide (permAssignmentObjective C L σ₁ ≤ permAssignmentObjective C L σ₂)
          (Classical.propDecidable _) :=
  rfl

/-- `rankedAssignments C L` contains no duplicate permutations. -/
theorem rankedAssignments_nodup {N : ℕ} (C L : Matrix (Fin N) (Fin N) ℝ) :
    (rankedAssignments C L).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr Finset.univ.nodup_toList

/-- Every permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,N)$ belongs to
`rankedAssignments C L`. -/
@[simp]
theorem mem_rankedAssignments {N : ℕ} (C L : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    σ ∈ rankedAssignments C L :=
  (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ σ))

/-- The length of `rankedAssignments C L` equals $N!$. -/
@[simp, grind =]
theorem length_rankedAssignments {N : ℕ} (C L : Matrix (Fin N) (Fin N) ℝ) :
    (rankedAssignments C L).length = Nat.factorial N := by
  rw [rankedAssignments_def, (List.mergeSort_perm _ _).length_eq, Finset.length_toList,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- `rankedAssignments C L` is nonempty for every group size $N \in \mathbb{N}$. -/
theorem rankedAssignments_ne_nil {N : ℕ} (C L : Matrix (Fin N) (Fin N) ℝ) :
    rankedAssignments C L ≠ [] := by
  intro hnil
  have hmem := mem_rankedAssignments C L 1
  rw [hnil] at hmem
  exact List.not_mem_nil hmem

/-- `rankedAssignments C L` is pairwise ordered in non-decreasing order of
`permAssignmentObjective C L`. -/
theorem pairwise_le_rankedAssignments {N : ℕ} (C L : Matrix (Fin N) (Fin N) ℝ) :
    (rankedAssignments C L).Pairwise
      (fun σ₁ σ₂ ↦ permAssignmentObjective C L σ₁ ≤ permAssignmentObjective C L σ₂) := by
  let leBool : Equiv.Perm (Fin N) → Equiv.Perm (Fin N) → Bool := fun σ₁ σ₂ ↦
    @decide (permAssignmentObjective C L σ₁ ≤ permAssignmentObjective C L σ₂)
      (Classical.propDecidable _)
  have htrans : ∀ a b c, leBool a b = true → leBool b c = true → leBool a c = true := by
    intro a b c hab hbc
    simp only [leBool, decide_eq_true_eq] at hab hbc ⊢
    exact hab.trans hbc
  have htotal : ∀ a b, (leBool a b || leBool b a) = true := by
    intro a b
    simp only [leBool, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hpw := List.pairwise_mergeSort htrans htotal
    (Finset.univ : Finset (Equiv.Perm (Fin N))).toList
  exact hpw.imp (by
    intro a b hab
    simpa only [leBool, decide_eq_true_eq] using hab)

/-- Indexed monotonicity along `rankedAssignments C L`: for $i \le j < N!$, the $i$-th ranked
assignment has objective at most that of the $j$-th ranked assignment. -/
theorem permAssignmentObjective_rankedAssignments_le_of_le {N : ℕ}
    (C L : Matrix (Fin N) (Fin N) ℝ) {i j : ℕ} (hij : i ≤ j)
    (hj : j < (rankedAssignments C L).length) :
    permAssignmentObjective C L (rankedAssignments C L)[i] ≤
      permAssignmentObjective C L (rankedAssignments C L)[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (pairwise_le_rankedAssignments C L) i j
      (hlt.trans hj) hj hlt

/-- The first assignment $A_1$ at the head of `rankedAssignments C L` achieves the minimum
`permAssignmentObjective C L` over all permutations $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,N)$. -/
theorem head_rankedAssignments_optimal {N : ℕ} (C L : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    permAssignmentObjective C L ((rankedAssignments C L).head (rankedAssignments_ne_nil C L)) ≤
      permAssignmentObjective C L σ := by
  have h0_lt : 0 < (rankedAssignments C L).length :=
    List.length_pos_of_ne_nil (rankedAssignments_ne_nil C L)
  rw [List.head_eq_getElem_zero (rankedAssignments_ne_nil C L)]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_rankedAssignments C L σ)
  exact permAssignmentObjective_rankedAssignments_le_of_le C L (Nat.zero_le j) hj

/-- Concrete two-vehicle Euclidean grid witness showing that the first ranked cost $C_1$ is
strictly smaller than the second ranked cost $C_2$ ($C_1 < C_2$, hence $\neg(C_1 \ge C_2)$). -/
theorem erratum_sec3e_ranked_cost_strict_lt :
    let primary : Fin 2 → ℕ × ℕ := fun i ↦ if i = 0 then (0, 0) else (0, 2)
    let target : Fin 2 → ℕ × ℕ := fun j ↦ if j = 0 then (0, 0) else (0, 2)
    let C := euclideanCostMatrix primary target
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    have h0 : 0 < (rankedAssignments C L).length := by simp [Nat.factorial]
    have h1 : 1 < (rankedAssignments C L).length := by simp [Nat.factorial]
    permAssignmentObjective C L (rankedAssignments C L)[0] <
      permAssignmentObjective C L (rankedAssignments C L)[1] := by
  intro primary target C L h0 h1
  set s0 := (rankedAssignments C L)[0]
  set s1 := (rankedAssignments C L)[1]
  have hs0_min : ∀ σ : Equiv.Perm (Fin 2),
      permAssignmentObjective C L s0 ≤ permAssignmentObjective C L σ := by
    intro σ
    have hhead : (rankedAssignments C L).head (rankedAssignments_ne_nil C L) = s0 :=
      List.head_eq_getElem_zero (rankedAssignments_ne_nil C L)
    rw [← hhead]
    exact head_rankedAssignments_optimal C L σ
  have hs0_le_zero : permAssignmentObjective C L s0 ≤ 0 := by
    have hid : permAssignmentObjective C L 1 = 0 := by
      simp [permAssignmentObjective, C, L, primary, target]
    exact (hs0_min 1).trans_eq hid
  have hne : s0 ≠ s1 := by
    intro heq
    have hidx : (⟨0, h0⟩ : Fin (rankedAssignments C L).length) = ⟨1, h1⟩ :=
      (List.nodup_iff_injective_getElem.mp (rankedAssignments_nodup C L)) heq
    exact absurd (congr_arg Fin.val hidx) (by decide)
  have hperm_pos : ∀ τ : Equiv.Perm (Fin 2), τ ≠ 1 → 0 < permAssignmentObjective C L τ := by
    intro τ hτ
    have hτ0 : τ 0 = 1 := by
      have h0_cases : τ 0 = 0 ∨ τ 0 = 1 := by
        have hlt := (τ 0).isLt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt1 | heq1
        · left
          exact Fin.ext (Nat.lt_one_iff.mp hlt1)
        · right
          exact Fin.ext heq1
      rcases h0_cases with h00 | h01
      · exfalso
        apply hτ
        have h1_cases : τ 1 = 0 ∨ τ 1 = 1 := by
          have hlt := (τ 1).isLt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt1 | heq1
          · left
            exact Fin.ext (Nat.lt_one_iff.mp hlt1)
          · right
            exact Fin.ext heq1
        have h11 : τ 1 = 1 :=
          h1_cases.resolve_left fun h10 ↦ absurd (τ.injective (h10.trans h00.symm)) (by decide)
        apply Equiv.ext
        intro i
        fin_cases i
        · exact h00
        · exact h11
      · exact h01
    have hc01 : 0 < C 0 (τ 0) * L 0 (τ 0) := by
      rw [hτ0]
      have hpos : 0 < euclideanDistGrid (0, 0) (0, 2) :=
        euclideanDistGrid_pos_iff.mpr (by decide)
      simp [C, L, primary, target]
    have hc1 : 0 ≤ C 1 (τ 1) * L 1 (τ 1) :=
      mul_nonneg (euclideanCostMatrix_nonneg primary target 1 (τ 1)) (by simp [L])
    simp only [permAssignmentObjective, Fin.sum_univ_two]
    linarith
  have hs1_ne_one : s1 ≠ 1 := by
    intro hs1_eq
    have hs0_ne_one : s0 ≠ 1 := by rwa [← hs1_eq]
    linarith [hperm_pos s0 hs0_ne_one]
  linarith [hperm_pos s1 hs1_ne_one]

end RankedAssignments

end Papers.arxiv_2109_14175

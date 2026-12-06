module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Deyo and Veit Elser, "Avoiding Traps in
   Nonconvex Problems", arXiv:2106.05206 (v2), https://arxiv.org/abs/2106.05206. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Papers.arxiv_2106_05206.DouglasRachford

/-!
# Affine-Subspace Trap Reduction and One-Dimensional Trap Dynamics

Formalization of Section 3 (lines 119–141, `\eqref{doubleref1D}`, Eq. (3.4), `\eqref{1Dfixedpoint}`)
of Sean Deyo and Veit Elser, *Avoiding Traps in Nonconvex Problems* (`arXiv:2106.05206v2`), covering
the exact isometric reduction of ambient affine-subspace trap dynamics to a one-dimensional line,
closed-form analysis of the one-dimensional trap recurrence $\mathrm{DR}_n[\delta]$ and
pure-reflection escape $\mathrm{DR}_n[0]$ / $\mathrm{DR}_1[0]$, small-$\delta$ asymptotics, and
coordinate and composition-order discrepancy repairs.

## Main declarations

- **Ambient affine-subspace trap line reduction**:
  `Papers.arxiv_2106_05206.trapLinePoint`, `Papers.arxiv_2106_05206.trapUnitLinePoint`,
  `Papers.arxiv_2106_05206.isometry_trapUnitLinePoint`,
  `Papers.arxiv_2106_05206.apply_trapUnitLinePoint_eq`,
  `Papers.arxiv_2106_05206.doubleReflectStep_trapUnitLinePoint`,
  `Papers.arxiv_2106_05206.doubleReflectDR_trapUnitLinePoint`,
  `Papers.arxiv_2106_05206.doubleReflectDR_trapUnitLinePoint_of_local`,
  `Papers.arxiv_2106_05206.eq_of_isMetricProj_of_forall_dist_lt`,
  `Papers.arxiv_2106_05206.doubleReflectDR_trapUnitLinePoint_of_voronoi`,
  `Papers.arxiv_2106_05206.doubleReflectDR_trapUnitLinePoint_of_orthogonal`.
- **One-dimensional trap dynamics, asymptotics, discrepancy witness, and repaired forms**:
  `Papers.arxiv_2106_05206.trapQ`, `Papers.arxiv_2106_05206.trapGamma`,
  `Papers.arxiv_2106_05206.trapGamma_eq_geom_div`,
  `Papers.arxiv_2106_05206.trapGamma_eq_one_sub`,
  `Papers.arxiv_2106_05206.trapGamma_mem_Ioo`,
  `Papers.arxiv_2106_05206.iterate_doubleReflectStep_const`,
  `Papers.arxiv_2106_05206.doubleReflectDR_const`,
  `Papers.arxiv_2106_05206.doubleReflectDR_zero_const`,
  `Papers.arxiv_2106_05206.iterate_doubleReflectDR_zero_const`,
  `Papers.arxiv_2106_05206.doubleReflectDR_zero_const_eq_iterate_one`,
  `Papers.arxiv_2106_05206.dist_iterate_doubleReflectDR_one_zero_const`,
  `Papers.arxiv_2106_05206.lipschitzWith_doubleReflectDR_const`,
  `Papers.arxiv_2106_05206.isFixedPt_doubleReflectDR_const_iff`,
  `Papers.arxiv_2106_05206.tendsto_iterate_doubleReflectDR_const`,
  `Papers.arxiv_2106_05206.tendsto_one_sub_trapGamma_div_nhdsWithin_zero`,
  `Papers.arxiv_2106_05206.printedTrapConst`,
  `Papers.arxiv_2106_05206.printedTrapFixedPt`,
  `Papers.arxiv_2106_05206.doubleReflectDR_zero_neg_delta`,
  `Papers.arxiv_2106_05206.doubleReflectDR_one_zero_neg_delta`,
  `Papers.arxiv_2106_05206.isFixedPt_doubleReflectDR_zero_neg_delta_iff`,
  `Papers.arxiv_2106_05206.erratum_1d_trap_zero_neg_delta_counterexample`,
  `Papers.arxiv_2106_05206.doubleReflectDR_zero_neg_delta_ne_printed`,
  `Papers.arxiv_2106_05206.doubleReflectDR_neg_delta_zero`,
  `Papers.arxiv_2106_05206.doubleReflectDR_one_zero_neg_delta_zero`,
  `Papers.arxiv_2106_05206.isFixedPt_doubleReflectDR_neg_delta_zero_iff`,
  `Papers.arxiv_2106_05206.tendsto_iterate_doubleReflectDR_neg_delta_zero`,
  `Papers.arxiv_2106_05206.tendsto_printedTrapConst_nhdsWithin_zero`,
  `Papers.arxiv_2106_05206.tendsto_neg_trapConst_nhdsWithin_zero`,
  `Papers.arxiv_2106_05206.doubleReflectDR_reversed_zero_neg_delta`,
  `Papers.arxiv_2106_05206.doubleReflectDR_reversed_trapUnitLinePoint`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.05206v2`):

- Section 3 affine-subspace trap line reduction (lines 119–120): `trapLinePoint`,
  `trapUnitLinePoint`, `isometry_trapUnitLinePoint`, `apply_trapUnitLinePoint_eq`,
  `doubleReflectStep_trapUnitLinePoint`, `doubleReflectDR_trapUnitLinePoint`,
  `doubleReflectDR_trapUnitLinePoint_of_local`, `doubleReflectDR_trapUnitLinePoint_of_orthogonal`.
- Section 3 one-dimensional trap analysis (lines 120–141, `\eqref{doubleref1D}`, Eq. (3.4),
  `\eqref{1Dfixedpoint}`): `trapQ`, `trapGamma`, `trapGamma_eq_one_sub`, `trapGamma_mem_Ioo`,
  `doubleReflectDR_const`, `doubleReflectDR_zero_const`, `iterate_doubleReflectDR_zero_const`,
  `doubleReflectDR_zero_const_eq_iterate_one`, `dist_iterate_doubleReflectDR_one_zero_const`,
  `isFixedPt_doubleReflectDR_const_iff`, `tendsto_iterate_doubleReflectDR_const`,
  `tendsto_one_sub_trapGamma_div_nhdsWithin_zero`, `printedTrapConst`, `printedTrapFixedPt`,
  `doubleReflectDR_zero_neg_delta`, `doubleReflectDR_neg_delta_zero`,
  `tendsto_printedTrapConst_nhdsWithin_zero`, `doubleReflectDR_reversed_zero_neg_delta`.

## Formalization Notes

In Section 3 (lines 120–139, `\eqref{doubleref1D}`, Eq. (3.4), `\eqref{1Dfixedpoint}`), the text
places the proximal point $a \in A$ at $x = 0$ and $b \in B$ at $x = -\Delta$ ($\Delta > 0$) while
defining $\mathrm{DR}_n[\delta]$ via the composition $R_B[\delta] \circ R_A[\delta]$ in
`\eqref{doubleref}`. Under that coordinate and composition convention,
$\mathrm{DR}_n[\delta](x) = \gamma x - (1 - \gamma)(\Delta / \delta)$,
$\mathrm{DR}_1[0](x) = x - \Delta$, and the unique fixed point is $-\Delta / \delta$
(`doubleReflectDR_zero_neg_delta`, `doubleReflectDR_one_zero_neg_delta`,
`isFixedPt_doubleReflectDR_zero_neg_delta_iff`,
`erratum_1d_trap_zero_neg_delta_counterexample`), rather than the printed constant term
$c = (1 - \gamma)\frac{1 - \delta}{\delta}\Delta$, step $x + \Delta$, and fixed point
$x^* = \frac{1 - \delta}{\delta}\Delta$. The printed formulas hold verbatim either in shifted
coordinates $a = -\Delta$, $b = 0$ under $R_B[\delta] \circ R_A[\delta]$
(`doubleReflectDR_neg_delta_zero`, `doubleReflectDR_one_zero_neg_delta_zero`,
`isFixedPt_doubleReflectDR_neg_delta_zero_iff`) or in the original coordinates $a = 0$,
$b = -\Delta$ under the reversed reflection order $R_A[\delta] \circ R_B[\delta]$
(`doubleReflectDR_reversed_zero_neg_delta`).
-/

public section
noncomputable section

namespace Papers.arxiv_2106_05206

open Filter Finset Function Metric Set
open scoped Topology NNReal

/-! ### Ambient Affine-Subspace Trap Line Reduction -/

section TrapLineParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine parameterization $t \mapsto a + t (a - b)$ of the line passing through $a$ (at $t = 0$)
and $b$ (at $t = -1$). -/
@[expose] def trapLinePoint (a b : E) (t : ℝ) : E := a + t • (a - b)

/-- Definitional unfolding of `trapLinePoint`. -/
theorem trapLinePoint_def (a b : E) : trapLinePoint a b = fun t ↦ a + t • (a - b) := rfl

/-- Pointwise evaluation of `trapLinePoint`. -/
@[grind =]
theorem trapLinePoint_apply (a b : E) (t : ℝ) : trapLinePoint a b t = a + t • (a - b) := rfl

/-- At parameter $t = 0$, `trapLinePoint a b 0 = a`. -/
@[simp, grind =]
theorem trapLinePoint_zero (a b : E) : trapLinePoint a b 0 = a := by
  rw [trapLinePoint_apply, zero_smul, add_zero]

/-- At parameter $t = -1$, `trapLinePoint a b (-1) = b`. -/
@[simp, grind =]
theorem trapLinePoint_neg_one (a b : E) : trapLinePoint a b (-1) = b := by
  rw [trapLinePoint_apply, neg_one_smul]; abel

/-- Every `trapLinePoint a b t` lies on the affine line `affineSpan ℝ {a, b}`. -/
theorem trapLinePoint_mem_affineSpan_pair (a b : E) (t : ℝ) :
    trapLinePoint a b t ∈ affineSpan ℝ ({a, b} : Set E) := by
  have hmap : AffineMap.lineMap b a (1 + t) = trapLinePoint a b t := by
    rw [AffineMap.lineMap_apply_module', trapLinePoint_apply, add_smul, one_smul]; abel
  rw [← hmap, Set.pair_comm]
  exact AffineMap.lineMap_mem_affineSpan_pair (1 + t) b a

/-- Unit-speed coordinate parameterization $x \mapsto a + (x / \|a - b\|) (a - b)$ of the line
through $a$ and $b$, placing $a$ at $x = 0$ and (for $a \ne b$) $b$ at $x = -\|a - b\|$. -/
@[expose] def trapUnitLinePoint (a b : E) (x : ℝ) : E := a + (x / ‖a - b‖) • (a - b)

/-- Definitional unfolding of `trapUnitLinePoint`. -/
theorem trapUnitLinePoint_def (a b : E) :
    trapUnitLinePoint a b = fun x ↦ a + (x / ‖a - b‖) • (a - b) := rfl

/-- Pointwise evaluation of `trapUnitLinePoint`. -/
@[grind =]
theorem trapUnitLinePoint_apply (a b : E) (x : ℝ) :
    trapUnitLinePoint a b x = a + (x / ‖a - b‖) • (a - b) := rfl

/-- Representation of `trapUnitLinePoint` via `trapLinePoint` rescaled by $\|a - b\|^{-1}$. -/
theorem trapUnitLinePoint_eq_trapLinePoint (a b : E) (x : ℝ) :
    trapUnitLinePoint a b x = trapLinePoint a b (x / ‖a - b‖) := rfl

/-- At coordinate $x = 0$, `trapUnitLinePoint a b 0 = a`. -/
@[simp, grind =]
theorem trapUnitLinePoint_zero (a b : E) : trapUnitLinePoint a b 0 = a := by
  rw [trapUnitLinePoint_apply, zero_div, zero_smul, add_zero]

/-- At coordinate $x = -\|a - b\|$, `trapUnitLinePoint a b (-‖a - b‖) = b`. -/
@[simp, grind =]
theorem trapUnitLinePoint_neg_norm (a b : E) : trapUnitLinePoint a b (-‖a - b‖) = b := by
  rcases eq_or_ne a b with rfl | hab
  · simp [trapUnitLinePoint_apply]
  · rw [trapUnitLinePoint_eq_trapLinePoint, neg_div_self (norm_sub_eq_zero_iff.not.mpr hab),
      trapLinePoint_neg_one]

/-- Every `trapUnitLinePoint a b x` belongs to `affineSpan ℝ {a, b}`. -/
theorem trapUnitLinePoint_mem_affineSpan_pair (a b : E) (x : ℝ) :
    trapUnitLinePoint a b x ∈ affineSpan ℝ ({a, b} : Set E) :=
  trapLinePoint_mem_affineSpan_pair a b (x / ‖a - b‖)

/-- When $a \ne b$, `trapUnitLinePoint a b` preserves Euclidean distances:
$\|u(x) - u(y)\| = |x - y|$. -/
theorem norm_trapUnitLinePoint_sub {a b : E} (hab : a ≠ b) (x y : ℝ) :
    ‖trapUnitLinePoint a b x - trapUnitLinePoint a b y‖ = |x - y| := by
  have hpos : 0 < ‖a - b‖ := norm_sub_pos_iff.mpr hab
  have hsub : trapUnitLinePoint a b x - trapUnitLinePoint a b y =
      ((x - y) / ‖a - b‖) • (a - b) := by
    rw [trapUnitLinePoint_apply, trapUnitLinePoint_apply, sub_div, sub_smul]; abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']

/-- When $a \ne b$, `trapUnitLinePoint a b : ℝ → E` is an isometry from $\mathbb{R}$ onto the
ambient line through $a$ and $b$. -/
theorem isometry_trapUnitLinePoint {a b : E} (hab : a ≠ b) :
    Isometry (trapUnitLinePoint a b) :=
  Isometry.of_dist_eq fun x y ↦ by rw [dist_eq_norm, Real.dist_eq, norm_trapUnitLinePoint_sub hab]

/-- Damped reflection toward a constant point $a$ conjugates along `trapUnitLinePoint a b` to
one-dimensional damped reflection toward $0$. -/
theorem dampedReflectOp_const_left_trapUnitLinePoint (δ : ℝ) (a b : E) (x : ℝ) :
    dampedReflectOp δ (fun _ ↦ a) (trapUnitLinePoint a b x) =
      trapUnitLinePoint a b (dampedReflectOp δ (fun _ : ℝ ↦ 0) x) := by
  rw [dampedReflectOp_apply, dampedReflectOp_apply, trapUnitLinePoint_apply,
    trapUnitLinePoint_apply, smul_add, smul_smul]
  have hlin : (2 - δ) • a - ((1 - δ) • a + ((1 - δ) * (x / ‖a - b‖)) • (a - b)) =
      a + (-((1 - δ) * (x / ‖a - b‖))) • (a - b) := by
    have hcoeff : (2 - δ) - (1 - δ) = (1 : ℝ) := by ring
    rw [sub_add_eq_sub_sub, ← sub_smul, hcoeff, one_smul, neg_smul, sub_eq_add_neg]
  rw [hlin]; congr 2; ring

/-- If a map $P_B : E \to E$ sends `trapUnitLinePoint a b x` to $b$, then `dampedReflectOp δ P_B`
conjugates at `trapUnitLinePoint a b x` to one-dimensional damped reflection toward $-\|a - b\|$. -/
theorem dampedReflectOp_trapUnitLinePoint_of_apply_eq (δ : ℝ) {P_B : E → E} {a b : E} {x : ℝ}
    (hPBx : P_B (trapUnitLinePoint a b x) = b) :
    dampedReflectOp δ P_B (trapUnitLinePoint a b x) =
      trapUnitLinePoint a b (dampedReflectOp δ (fun _ : ℝ ↦ -‖a - b‖) x) := by
  rcases eq_or_ne a b with rfl | hab
  · simp only [trapUnitLinePoint_apply, sub_self, norm_zero, smul_zero, add_zero] at hPBx ⊢
    rw [dampedReflectOp_apply, hPBx, ← sub_smul]; norm_num
  · have hne : ‖a - b‖ ≠ 0 := norm_sub_eq_zero_iff.not.mpr hab
    rw [dampedReflectOp_apply, hPBx, dampedReflectOp_apply, trapUnitLinePoint_apply,
      trapUnitLinePoint_apply]
    have hb : b = a - (1 : ℝ) • (a - b) := by rw [one_smul]; abel
    nth_rw 1 [hb]
    rw [smul_sub, smul_add, smul_smul, smul_smul, mul_one]
    have hcomb : ((2 - δ) • a - (2 - δ) • (a - b)) -
        ((1 - δ) • a + ((1 - δ) * (x / ‖a - b‖)) • (a - b)) =
        a + (-(2 - δ) - (1 - δ) * (x / ‖a - b‖)) • (a - b) := by
      have ha : (2 - δ) • a - (1 - δ) • a = a := by
        have h1 : (2 - δ) - (1 - δ) = (1 : ℝ) := by ring
        rw [← sub_smul, h1, one_smul]
      have hrearr : ∀ u v w z : E, (u - v) - (w + z) = (u - w) + (-v + -z) := by
        intro u v w z; abel
      rw [hrearr, ha, ← neg_smul, ← neg_smul, ← add_smul, ← sub_eq_add_neg]
    rw [hcomb]; congr 2; field_simp [hne]; ring

/-- Average compatibility of `trapUnitLinePoint a b` with normalized sums of length $n + 1$. -/
theorem trapUnitLinePoint_avg_sum (a b : E) (n : ℕ) (f : ℕ → ℝ) :
    (1 + (n : ℝ))⁻¹ • ∑ r ∈ Finset.range (n + 1), trapUnitLinePoint a b (f r) =
      trapUnitLinePoint a b ((1 + (n : ℝ))⁻¹ * ∑ r ∈ Finset.range (n + 1), f r) := by
  have hpos : (1 + (n : ℝ)) ≠ 0 := by positivity
  simp only [trapUnitLinePoint_apply]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_smul,
    ← Finset.sum_div, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one,
    add_comm (n : ℝ) 1, smul_smul, inv_mul_cancel₀ hpos, one_smul, smul_smul, mul_div_assoc]

end TrapLineParam

section AffineSubspaceTrapReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Constancy of an affine-subspace metric projection along `trapLinePoint a (P_B a)`:
for every $t \in \mathbb{R}$, $P_B(a + t(a - P_B(a))) = P_B(a)$. -/
theorem apply_trapLinePoint_eq {B : AffineSubspace ℝ E} {P_B : E → E}
    (hPB : VariationalAnalysis.IsMetricProj (B : Set E) P_B) (a : E) (t : ℝ) :
    P_B (trapLinePoint a (P_B a) t) = P_B a :=
  hPB.apply_eq_of_mem_affineSpan_pair (trapLinePoint_mem_affineSpan_pair a (P_B a) t)

/-- Constancy of an affine-subspace metric projection along the unit-speed line
`trapUnitLinePoint a (P_B a)`: for every $x \in \mathbb{R}$, $P_B(u(x)) = P_B(a)$. -/
theorem apply_trapUnitLinePoint_eq {B : AffineSubspace ℝ E} {P_B : E → E}
    (hPB : VariationalAnalysis.IsMetricProj (B : Set E) P_B) (a : E) (x : ℝ) :
    P_B (trapUnitLinePoint a (P_B a) x) = P_B a :=
  apply_trapLinePoint_eq hPB a (x / ‖a - P_B a‖)

/-- One-step reduction of `doubleReflectStep δ (fun _ ↦ a) P_B` on an affine subspace $B$ to the
one-dimensional scalar step `doubleReflectStep δ (fun _ ↦ 0) (fun _ ↦ -‖a - P_B a‖)`. -/
theorem doubleReflectStep_trapUnitLinePoint {B : AffineSubspace ℝ E} {P_B : E → E}
    (hPB : VariationalAnalysis.IsMetricProj (B : Set E) P_B) (δ : ℝ) (a : E) (x : ℝ) :
    doubleReflectStep δ (fun _ ↦ a) P_B (trapUnitLinePoint a (P_B a) x) =
      trapUnitLinePoint a (P_B a)
        (doubleReflectStep δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -‖a - P_B a‖) x) := by
  rw [doubleReflectStep_apply, dampedReflectOp_const_left_trapUnitLinePoint,
    dampedReflectOp_trapUnitLinePoint_of_apply_eq δ (apply_trapUnitLinePoint_eq hPB a _),
    ← doubleReflectStep_apply]

/-- Iterated reduction of `(doubleReflectStep δ (fun _ ↦ a) P_B)^[r]` along
`trapUnitLinePoint a (P_B a)` to the $r$-th one-dimensional scalar iterate. -/
theorem iterate_doubleReflectStep_trapUnitLinePoint {B : AffineSubspace ℝ E} {P_B : E → E}
    (hPB : VariationalAnalysis.IsMetricProj (B : Set E) P_B) (r : ℕ) (δ : ℝ) (a : E) (x : ℝ) :
    ((doubleReflectStep δ (fun _ ↦ a) P_B)^[r]) (trapUnitLinePoint a (P_B a) x) =
      trapUnitLinePoint a (P_B a)
        (((doubleReflectStep δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -‖a - P_B a‖))^[r]) x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      doubleReflectStep_trapUnitLinePoint hPB]

/-- Exact ambient-to-1D conjugation of the multi-double-reflector operator `doubleReflectDR` for a
singleton trap `fun _ ↦ a` and an affine-subspace metric projection `P_B` onto $B$. -/
theorem doubleReflectDR_trapUnitLinePoint {B : AffineSubspace ℝ E} {P_B : E → E}
    (hPB : VariationalAnalysis.IsMetricProj (B : Set E) P_B) (n : ℕ) (δ : ℝ) (a : E) (x : ℝ) :
    doubleReflectDR n δ (fun _ ↦ a) P_B (trapUnitLinePoint a (P_B a) x) =
      trapUnitLinePoint a (P_B a)
        (doubleReflectDR n δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -‖a - P_B a‖) x) := by
  rw [doubleReflectDR_apply, doubleReflectDR_apply]
  simp_rw [iterate_doubleReflectStep_trapUnitLinePoint hPB]
  rw [trapUnitLinePoint_avg_sum, smul_eq_mul]

/-- Local-basin ambient-to-1D conjugation: for an arbitrary map $P_A : E \to E$ that maps each
intermediate trap-line point $u(x_r)$ ($r < n$) to the proximal trap point $a$, the ambient step
`doubleReflectDR n δ P_A P_B (u(x))` coincides with the 1D model along `trapUnitLinePoint`. -/
theorem doubleReflectDR_trapUnitLinePoint_of_local {B : AffineSubspace ℝ E} {P_A P_B : E → E}
    (hPB : VariationalAnalysis.IsMetricProj (B : Set E) P_B) (n : ℕ) (δ : ℝ) (a : E) (x : ℝ)
    (hPA : ∀ r < n,
      P_A (trapUnitLinePoint a (P_B a)
        (((doubleReflectStep δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -‖a - P_B a‖))^[r]) x)) = a) :
    doubleReflectDR n δ P_A P_B (trapUnitLinePoint a (P_B a) x) =
      trapUnitLinePoint a (P_B a)
        (doubleReflectDR n δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -‖a - P_B a‖) x) := by
  have hiter : ∀ r ≤ n,
      ((doubleReflectStep δ P_A P_B)^[r]) (trapUnitLinePoint a (P_B a) x) =
        trapUnitLinePoint a (P_B a)
          (((doubleReflectStep δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -‖a - P_B a‖))^[r]) x) := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      have hr_lt : r < n := Nat.lt_of_succ_le hr
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hr_lt.le,
        doubleReflectStep_apply, dampedReflectOp_apply δ P_A, hPA r hr_lt,
        ← dampedReflectOp_apply δ (fun _ ↦ a), dampedReflectOp_const_left_trapUnitLinePoint,
        dampedReflectOp_trapUnitLinePoint_of_apply_eq δ (apply_trapUnitLinePoint_eq hPB a _),
        ← doubleReflectStep_apply]
  have hsum : ∑ r ∈ Finset.range (n + 1),
        ((doubleReflectStep δ P_A P_B)^[r]) (trapUnitLinePoint a (P_B a) x) =
      ∑ r ∈ Finset.range (n + 1),
        trapUnitLinePoint a (P_B a)
          (((doubleReflectStep δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -‖a - P_B a‖))^[r]) x) :=
    Finset.sum_congr rfl fun r hr ↦ hiter r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  rw [doubleReflectDR_apply, doubleReflectDR_apply, hsum, trapUnitLinePoint_avg_sum, smul_eq_mul]

/-- Orthogonal-projection form of `doubleReflectDR_trapUnitLinePoint` for an affine subspace $B$
with $P_B(z) \in B$ and orthogonal residual $z - P_B(z) \in B.\mathrm{direction}^\perp$. -/
theorem doubleReflectDR_trapUnitLinePoint_of_orthogonal {B : AffineSubspace ℝ E} {P_B : E → E}
    (hPB : ∀ z : E, P_B z ∈ (B : Set E) ∧ z - P_B z ∈ B.directionᗮ)
    (n : ℕ) (δ : ℝ) (a : E) (x : ℝ) :
    doubleReflectDR n δ (fun _ ↦ a) P_B (trapUnitLinePoint a (P_B a) x) =
      trapUnitLinePoint a (P_B a)
        (doubleReflectDR n δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -‖a - P_B a‖) x) :=
  doubleReflectDR_trapUnitLinePoint
    (VariationalAnalysis.isMetricProj_affineSubspace_of_orthogonal hPB) n δ a x

omit [InnerProductSpace ℝ E] in
/-- A metric projection selector onto $A$ maps $z$ to $a \in A$ whenever $a$ is strictly closer to
$z$ than every other point $a' \in A$. -/
theorem eq_of_isMetricProj_of_forall_dist_lt {A : Set E} {P_A : E → E}
    (hPA : VariationalAnalysis.IsMetricProj A P_A) {a : E} (ha : a ∈ A) {z : E}
    (hlt : ∀ a' ∈ A, a' ≠ a → dist z a < dist z a') : P_A z = a := by
  by_contra hne
  exact (hlt (P_A z) (hPA.apply_mem z) hne).not_ge (hPA.dist_le z ha)

/-- Voronoi-basin ambient-to-1D conjugation: if $P_A$ is a metric projection onto $A$ and every
intermediate trap-line point $u(x_r)$ ($r < n$) lies strictly closer to $a \in A$ than to every
other $a' \in A$, then `doubleReflectDR n δ P_A P_B (u(x))` coincides with the 1D model along
`trapUnitLinePoint`. -/
theorem doubleReflectDR_trapUnitLinePoint_of_voronoi {A : Set E} {B : AffineSubspace ℝ E}
    {P_A P_B : E → E} (hPA : VariationalAnalysis.IsMetricProj A P_A)
    (hPB : VariationalAnalysis.IsMetricProj (B : Set E) P_B) (n : ℕ) (δ : ℝ) {a : E}
    (ha : a ∈ A) (x : ℝ)
    (hvor : ∀ r < n, ∀ a' ∈ A, a' ≠ a →
      dist (trapUnitLinePoint a (P_B a)
        (((doubleReflectStep δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -‖a - P_B a‖))^[r]) x)) a <
      dist (trapUnitLinePoint a (P_B a)
        (((doubleReflectStep δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -‖a - P_B a‖))^[r]) x)) a') :
    doubleReflectDR n δ P_A P_B (trapUnitLinePoint a (P_B a) x) =
      trapUnitLinePoint a (P_B a)
        (doubleReflectDR n δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -‖a - P_B a‖) x) :=
  doubleReflectDR_trapUnitLinePoint_of_local hPB n δ a x fun r hr ↦
    eq_of_isMetricProj_of_forall_dist_lt hPA ha (hvor r hr)

end AffineSubspaceTrapReduction

/-! ### Exact One-Dimensional Trap Dynamics, Asymptotics, and Discrepancy Repair -/

section OneDimTrapParameters

/-- Squared damping factor $q(\delta) = (1 - \delta)^2$ governing a single 1D double reflection. -/
@[expose] def trapQ (δ : ℝ) : ℝ := (1 - δ) ^ 2

/-- Definitional unfolding of `trapQ`. -/
theorem trapQ_def (δ : ℝ) : trapQ δ = (1 - δ) ^ 2 := rfl

/-- At $\delta = 0$, `trapQ 0 = 1`. -/
@[simp, grind =]
theorem trapQ_zero : trapQ 0 = 1 := by norm_num [trapQ_def]

/-- At $\delta = 1$, `trapQ 1 = 0`. -/
@[simp, grind =]
theorem trapQ_one : trapQ 1 = 0 := by norm_num [trapQ_def]

/-- At $\delta = 2$, `trapQ 2 = 1`. -/
@[simp, grind =]
theorem trapQ_two : trapQ 2 = 1 := by norm_num [trapQ_def]

/-- Nonnegativity of `trapQ δ` for every $\delta \in \mathbb{R}$. -/
theorem trapQ_nonneg (δ : ℝ) : 0 ≤ trapQ δ := sq_nonneg _

/-- Algebraic factorization $1 - q(\delta) = \delta (2 - \delta)$. -/
theorem one_sub_trapQ (δ : ℝ) : 1 - trapQ δ = δ * (2 - δ) := by rw [trapQ_def]; ring

/-- Characterization of $q(\delta) = 1$ by $\delta = 0$ or $\delta = 2$. -/
theorem trapQ_eq_one_iff {δ : ℝ} : trapQ δ = 1 ↔ δ = 0 ∨ δ = 2 := by
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, one_sub_trapQ, mul_eq_zero, sub_eq_zero,
    eq_comm (a := (2 : ℝ))]

/-- Characterization of $q(\delta) \ne 1$ by $\delta \ne 0$ and $\delta \ne 2$. -/
theorem trapQ_ne_one_iff {δ : ℝ} : trapQ δ ≠ 1 ↔ δ ≠ 0 ∧ δ ≠ 2 := by
  rw [ne_eq, trapQ_eq_one_iff, not_or]

/-- For $\delta \in (0, 2)$, $q(\delta) < 1$. -/
theorem trapQ_lt_one_of_mem_Ioo {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 2) : trapQ δ < 1 := by
  have hpos : 0 < 1 - trapQ δ := by
    rw [one_sub_trapQ]; exact mul_pos hδ.1 (by linarith [hδ.2])
  linarith

/-- Effective contraction slope
$\gamma_n(\delta) = \frac{1}{1 + n} \sum_{r = 0}^n q(\delta)^r$ of the 1D multi-double-reflector
operator $\mathrm{DR}_n[\delta]$, defined without division-by-zero singularities for all
$\delta \in \mathbb{R}$. -/
@[expose] def trapGamma (n : ℕ) (δ : ℝ) : ℝ :=
  (1 + (n : ℝ))⁻¹ * ∑ r ∈ Finset.range (n + 1), (trapQ δ) ^ r

/-- Definitional unfolding of `trapGamma`. -/
theorem trapGamma_def (n : ℕ) (δ : ℝ) :
    trapGamma n δ = (1 + (n : ℝ))⁻¹ * ∑ r ∈ Finset.range (n + 1), (trapQ δ) ^ r := rfl

/-- At $n = 0$, `trapGamma 0 δ = 1` for all $\delta \in \mathbb{R}$. -/
@[simp, grind =]
theorem trapGamma_zero_left (δ : ℝ) : trapGamma 0 δ = 1 := by simp [trapGamma_def]

/-- At $\delta = 0$, `trapGamma n 0 = 1` for all $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem trapGamma_zero_right (n : ℕ) : trapGamma n 0 = 1 := by
  have hpos : (1 + (n : ℝ)) ≠ 0 := by positivity
  rw [trapGamma_def]
  simp only [trapQ_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one]
  rw [add_comm (n : ℝ) 1, inv_mul_cancel₀ hpos]

/-- At $\delta = 1$, `trapGamma n 1 = (1 + n)⁻¹` for all $n \in \mathbb{N}$. -/
theorem trapGamma_one_right (n : ℕ) : trapGamma n 1 = (1 + (n : ℝ))⁻¹ := by
  rw [trapGamma_def, Finset.sum_range_succ']; simp

/-- Positivity $0 < \gamma_n(\delta)$ for every $n \in \mathbb{N}$ and $\delta \in \mathbb{R}$. -/
theorem trapGamma_pos (n : ℕ) (δ : ℝ) : 0 < trapGamma n δ := by
  rw [trapGamma_def, Finset.sum_range_succ', pow_zero]
  have hsum : 0 ≤ ∑ k ∈ Finset.range n, (trapQ δ) ^ (k + 1) :=
    Finset.sum_nonneg fun k _ ↦ pow_nonneg (trapQ_nonneg δ) _
  exact mul_pos (by positivity) (by linarith)

/-- Nonnegativity of `trapGamma n δ` for all $n \in \mathbb{N}$ and $\delta \in \mathbb{R}$. -/
theorem trapGamma_nonneg (n : ℕ) (δ : ℝ) : 0 ≤ trapGamma n δ := (trapGamma_pos n δ).le

private lemma one_sub_mul_sum_pow (u : ℝ) (m : ℕ) :
    (1 - u) * ∑ r ∈ Finset.range m, u ^ r = 1 - u ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- Geometric-sum rational formula
$\gamma_n(\delta) = \frac{1 - q(\delta)^{n + 1}}{(1 + n)(1 - q(\delta))}$ for $q(\delta) \ne 1$. -/
theorem trapGamma_eq_geom_div {n : ℕ} {δ : ℝ} (hq : trapQ δ ≠ 1) :
    trapGamma n δ = (1 - (trapQ δ) ^ (n + 1)) / ((1 + (n : ℝ)) * (1 - trapQ δ)) := by
  have hpos : (1 + (n : ℝ)) ≠ 0 := by positivity
  have h1q : 1 - trapQ δ ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [trapGamma_def, eq_div_iff (mul_ne_zero hpos h1q)]
  calc ((1 + (n : ℝ))⁻¹ * ∑ r ∈ Finset.range (n + 1), (trapQ δ) ^ r) *
        ((1 + (n : ℝ)) * (1 - trapQ δ))
      = ((1 + (n : ℝ))⁻¹ * (1 + (n : ℝ))) *
          ((1 - trapQ δ) * ∑ r ∈ Finset.range (n + 1), (trapQ δ) ^ r) := by ring
    _ = 1 - (trapQ δ) ^ (n + 1) := by
        rw [inv_mul_cancel₀ hpos, one_mul, one_sub_mul_sum_pow]

/-- Closed-form rational identity
$\gamma_n(\delta) = 1 - \frac{n(1 - q) - q(1 - q^n)}{(1 + n)(1 - q)}$ whenever $q(\delta) \ne 1$. -/
theorem trapGamma_eq_one_sub {n : ℕ} {δ : ℝ} (hq : trapQ δ ≠ 1) :
    trapGamma n δ =
      1 - ((n : ℝ) * (1 - trapQ δ) - trapQ δ * (1 - (trapQ δ) ^ n)) /
        ((1 + (n : ℝ)) * (1 - trapQ δ)) := by
  have hpos : (1 + (n : ℝ)) ≠ 0 := by positivity
  have h1q : 1 - trapQ δ ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [trapGamma_eq_geom_div hq, one_sub_div (mul_ne_zero hpos h1q)]
  congr 1; rw [pow_succ']; ring

/-- For $n \ge 1$ and $\delta \in (0, 2)$, $\gamma_n(\delta) < 1$. -/
theorem trapGamma_lt_one_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 2) :
    trapGamma n δ < 1 := by
  have hpos : 0 < 1 + (n : ℝ) := by positivity
  have hq : trapQ δ < 1 := trapQ_lt_one_of_mem_Ioo hδ
  have hlt : ∑ r ∈ Finset.range (n + 1), (trapQ δ) ^ r <
      ∑ _r ∈ Finset.range (n + 1), (1 : ℝ) := by
    refine Finset.sum_lt_sum (fun r _ ↦ pow_le_one₀ (trapQ_nonneg δ) hq.le) ?_
    exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hq⟩
  rw [trapGamma_def, inv_mul_lt_iff₀ hpos, mul_one]
  simpa [add_comm] using hlt

/-- Exact characterization of strict contractivity $\gamma_n(\delta) < 1$ for $n \ge 1$. -/
theorem trapGamma_lt_one_iff {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} :
    trapGamma n δ < 1 ↔ δ ∈ Set.Ioo 0 2 := by
  refine ⟨fun hlt ↦ ?_, trapGamma_lt_one_of_mem_Ioo hn⟩
  by_contra hnot
  have hq_ge : 1 ≤ trapQ δ := by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
    rw [trapQ_def]; rcases hnot with hle0 | hge2 <;> nlinarith
  have hsum_ge : 1 + (n : ℝ) ≤ ∑ r ∈ Finset.range (n + 1), (trapQ δ) ^ r := by
    calc 1 + (n : ℝ) = ∑ _r ∈ Finset.range (n + 1), (1 : ℝ) := by simp [add_comm]
      _ ≤ ∑ r ∈ Finset.range (n + 1), (trapQ δ) ^ r :=
        Finset.sum_le_sum fun r _ ↦ one_le_pow₀ hq_ge
  have hge1 : 1 ≤ trapGamma n δ := by
    rw [trapGamma_def, le_inv_mul_iff₀ (by positivity), mul_one]; exact hsum_ge
  linarith

/-- Strict contractivity bounds $0 < \gamma_n(\delta) < 1$ for $n \ge 1$ and $\delta \in (0, 1)$. -/
theorem trapGamma_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    trapGamma n δ ∈ Set.Ioo 0 1 :=
  ⟨trapGamma_pos n δ, trapGamma_lt_one_of_mem_Ioo hn ⟨hδ.1, by linarith [hδ.2]⟩⟩

end OneDimTrapParameters

section OneDimGeneralDynamics

/-- Closed-form affine action of a single 1D double-reflection step for constant projections
$P_A \equiv a$ and $P_B \equiv b$ on $\mathbb{R}$. -/
theorem doubleReflectStep_const_apply (δ a b x : ℝ) :
    doubleReflectStep δ (fun _ : ℝ ↦ a) (fun _ : ℝ ↦ b) x =
      trapQ δ * x + (2 - δ) * (b - (1 - δ) * a) := by
  rw [doubleReflectStep_apply, dampedReflectOp_apply, dampedReflectOp_apply, trapQ_def]
  simp only [smul_eq_mul]; ring

/-- Unconditional $r$-th iterate formula for `doubleReflectStep δ (fun _ ↦ a) (fun _ ↦ b)` valid
for every $\delta \in \mathbb{R}$. -/
theorem iterate_doubleReflectStep_const_sum (r : ℕ) (δ a b x : ℝ) :
    ((doubleReflectStep δ (fun _ : ℝ ↦ a) (fun _ : ℝ ↦ b))^[r]) x =
      (trapQ δ) ^ r * x +
        (∑ k ∈ Finset.range r, (trapQ δ) ^ k) * ((2 - δ) * (b - (1 - δ) * a)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, doubleReflectStep_const_apply, Finset.sum_range_succ',
      pow_zero]
    have hpow : ∑ k ∈ Finset.range r, (trapQ δ) ^ (k + 1) =
        trapQ δ * ∑ k ∈ Finset.range r, (trapQ δ) ^ k := by
      simp_rw [pow_succ', ← Finset.mul_sum]
    rw [hpow]; ring

/-- Exact $r$-th iterate formula for `doubleReflectStep δ (fun _ ↦ a) (fun _ ↦ b)` whenever
$\delta \ne 0$:
$(R_B[\delta] \circ R_A[\delta])^r(x) = q(\delta)^r x +
(1 - q(\delta)^r) \frac{b - (1 - \delta) a}{\delta}$. -/
theorem iterate_doubleReflectStep_const {δ : ℝ} (hδ : δ ≠ 0) (r : ℕ) (a b x : ℝ) :
    ((doubleReflectStep δ (fun _ : ℝ ↦ a) (fun _ : ℝ ↦ b))^[r]) x =
      (trapQ δ) ^ r * x + (1 - (trapQ δ) ^ r) * ((b - (1 - δ) * a) / δ) := by
  rw [iterate_doubleReflectStep_const_sum]
  congr 1
  have hmul : δ * ((∑ k ∈ Finset.range r, (trapQ δ) ^ k) * ((2 - δ) * (b - (1 - δ) * a))) =
      (1 - (trapQ δ) ^ r) * (b - (1 - δ) * a) := by
    calc δ * ((∑ k ∈ Finset.range r, (trapQ δ) ^ k) * ((2 - δ) * (b - (1 - δ) * a)))
        = ((δ * (2 - δ)) * ∑ k ∈ Finset.range r, (trapQ δ) ^ k) * (b - (1 - δ) * a) := by ring
      _ = (1 - (trapQ δ) ^ r) * (b - (1 - δ) * a) := by
          rw [← one_sub_trapQ, one_sub_mul_sum_pow]
  rw [← mul_div_assoc, eq_div_iff hδ, mul_comm _ δ, hmul]

/-- General 1D closed-form evaluation of `doubleReflectDR` for constant projections
$P_A \equiv a$, $P_B \equiv b$ on $\mathbb{R}$ whenever $\delta \ne 0$:
$\mathrm{DR}_n[\delta](x) = \gamma_n(\delta) x +
(1 - \gamma_n(\delta)) \frac{b - (1 - \delta) a}{\delta}$. -/
theorem doubleReflectDR_const {δ : ℝ} (hδ : δ ≠ 0) (n : ℕ) (a b x : ℝ) :
    doubleReflectDR n δ (fun _ : ℝ ↦ a) (fun _ : ℝ ↦ b) x =
      trapGamma n δ * x + (1 - trapGamma n δ) * ((b - (1 - δ) * a) / δ) := by
  have hpos : (1 + (n : ℝ)) ≠ 0 := by positivity
  rw [doubleReflectDR_apply, smul_eq_mul]
  simp_rw [iterate_doubleReflectStep_const hδ]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one,
    add_comm (n : ℝ) 1, mul_add, ← mul_assoc, ← trapGamma_def, ← mul_assoc, mul_sub,
    inv_mul_cancel₀ hpos, one_sub_mul, ← trapGamma_def]
  ring

private lemma sum_range_two_mul_eq (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), (2 * (r : ℝ)) = (n : ℝ) * (1 + (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring

/-- General pure-reflection ($\delta = 0$) 1D escape law:
$\mathrm{DR}_n[0](x) = x + n (b - a)$ for all $n \in \mathbb{N}$ and $a, b, x \in \mathbb{R}$. -/
theorem doubleReflectDR_zero_const (n : ℕ) (a b x : ℝ) :
    doubleReflectDR n 0 (fun _ : ℝ ↦ a) (fun _ : ℝ ↦ b) x = x + (n : ℝ) * (b - a) := by
  have hpos : (1 + (n : ℝ)) ≠ 0 := by positivity
  have hiter : ∀ r : ℕ,
      ((doubleReflectStep 0 (fun _ : ℝ ↦ a) (fun _ : ℝ ↦ b))^[r]) x =
        x + (2 * (r : ℝ)) * (b - a) := fun r ↦ by
    rw [iterate_doubleReflectStep_const_sum]
    simp only [trapQ_zero, one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sub_zero, one_mul]
    ring
  rw [doubleReflectDR_apply, smul_eq_mul]
  simp_rw [hiter]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_mul, sum_range_two_mul_eq, Nat.cast_add, Nat.cast_one, add_comm (n : ℝ) 1,
    mul_add, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  field_simp [hpos]

/-- At $n = 1$ and $\delta = 0$, $\mathrm{DR}_1[0](x) = x + (b - a)$. -/
theorem doubleReflectDR_one_zero_const (a b x : ℝ) :
    doubleReflectDR 1 0 (fun _ : ℝ ↦ a) (fun _ : ℝ ↦ b) x = x + (b - a) := by
  simpa using doubleReflectDR_zero_const 1 a b x

/-- Closed-form $k$-th outer iterate of the pure-reflection operator $\mathrm{DR}_n[0]$ on
$\mathbb{R}$: $(\mathrm{DR}_n[0])^k(x) = x + k n (b - a)$ for all $n, k \in \mathbb{N}$ and
$a, b, x \in \mathbb{R}$. -/
theorem iterate_doubleReflectDR_zero_const (n k : ℕ) (a b x : ℝ) :
    ((doubleReflectDR n (0 : ℝ) (fun _ ↦ a) (fun _ ↦ b))^[k]) x =
      x + (k : ℝ) * (n : ℝ) * (b - a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, doubleReflectDR_zero_const, Nat.cast_add, Nat.cast_one]
    ring

/-- Exact equivalence between a single iteration of $\mathrm{DR}_n[0]$ and $n$ iterations of
$\mathrm{DR}_1[0]$ on $\mathbb{R}$: $\mathrm{DR}_n[0](x) = (\mathrm{DR}_1[0])^n(x)$. -/
theorem doubleReflectDR_zero_const_eq_iterate_one (n : ℕ) (a b x : ℝ) :
    doubleReflectDR n (0 : ℝ) (fun _ ↦ a) (fun _ ↦ b) x =
      ((doubleReflectDR 1 (0 : ℝ) (fun _ ↦ a) (fun _ ↦ b))^[n]) x := by
  rw [doubleReflectDR_zero_const, iterate_doubleReflectDR_zero_const, Nat.cast_one, mul_one]

/-- Linear escape distance for $k$ iterations of $\mathrm{DR}_1[0]$ on $\mathbb{R}$:
$\mathrm{dist}((\mathrm{DR}_1[0])^k(x), x) = k |b - a|$. -/
theorem dist_iterate_doubleReflectDR_one_zero_const (k : ℕ) (a b x : ℝ) :
    dist (((doubleReflectDR 1 (0 : ℝ) (fun _ ↦ a) (fun _ ↦ b))^[k]) x) x =
      (k : ℝ) * |b - a| := by
  rw [iterate_doubleReflectDR_zero_const, Nat.cast_one, mul_one, Real.dist_eq,
    add_sub_cancel_left, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]

/-- Exact difference identity for `doubleReflectDR` with constant projections on $\mathbb{R}$,
valid for every $n \in \mathbb{N}$ and $\delta \in \mathbb{R}$. -/
theorem doubleReflectDR_const_sub (n : ℕ) (δ a b x y : ℝ) :
    doubleReflectDR n δ (fun _ : ℝ ↦ a) (fun _ : ℝ ↦ b) x -
        doubleReflectDR n δ (fun _ : ℝ ↦ a) (fun _ : ℝ ↦ b) y =
      trapGamma n δ * (x - y) := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · rw [doubleReflectDR_zero_const, doubleReflectDR_zero_const, trapGamma_zero_right]; ring
  · rw [doubleReflectDR_const hδ, doubleReflectDR_const hδ]; ring

/-- `doubleReflectDR n δ (fun _ ↦ a) (fun _ ↦ b)` is Lipschitz with constant `trapGamma n δ`
(which satisfies $\gamma_n(\delta) < 1$ whenever $n \ge 1$ and $\delta \in (0, 2)$). -/
theorem lipschitzWith_doubleReflectDR_const (n : ℕ) (δ a b : ℝ) :
    LipschitzWith (Real.toNNReal (trapGamma n δ))
      (doubleReflectDR n δ (fun _ : ℝ ↦ a) (fun _ : ℝ ↦ b)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (trapGamma_nonneg n δ), Real.dist_eq, Real.dist_eq,
    doubleReflectDR_const_sub, abs_mul, abs_of_nonneg (trapGamma_nonneg n δ)]

/-- Closed-form $k$-th outer iterate of $\mathrm{DR}_n[\delta]$ on $\mathbb{R}$ centered at
$x^* = \frac{b - (1 - \delta) a}{\delta}$ for $\delta \ne 0$. -/
theorem iterate_doubleReflectDR_const {δ : ℝ} (hδ : δ ≠ 0) (n k : ℕ) (a b x₀ : ℝ) :
    ((doubleReflectDR n δ (fun _ : ℝ ↦ a) (fun _ : ℝ ↦ b))^[k]) x₀ =
      (b - (1 - δ) * a) / δ + (trapGamma n δ) ^ k * (x₀ - (b - (1 - δ) * a) / δ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, doubleReflectDR_const hδ]; ring

/-- Unique fixed-point characterization for `doubleReflectDR` with constant 1D projections when
$n \ge 1$ and $\delta \in (0, 2)$ (including $\delta \in (0, 1)$ and $\delta \in (0, 1]$):
$\mathrm{DR}_n[\delta](x) = x \iff x = \frac{b - (1 - \delta) a}{\delta}$. -/
theorem isFixedPt_doubleReflectDR_const_iff {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 2) (a b x : ℝ) :
    IsFixedPt (doubleReflectDR n δ (fun _ : ℝ ↦ a) (fun _ : ℝ ↦ b)) x ↔
      x = (b - (1 - δ) * a) / δ := by
  have h1γ : 1 - trapGamma n δ ≠ 0 := sub_ne_zero.mpr (trapGamma_lt_one_of_mem_Ioo hn hδ).ne'
  change doubleReflectDR n δ (fun _ : ℝ ↦ a) (fun _ : ℝ ↦ b) x = x ↔ _
  rw [doubleReflectDR_const hδ.1.ne']
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
  have hlin : (1 - trapGamma n δ) * (x - (b - (1 - δ) * a) / δ) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left h1γ)

/-- Geometric convergence of outer iterates $(\mathrm{DR}_n[\delta])^k(x_0)$ to the unique fixed
point $\frac{b - (1 - \delta) a}{\delta}$ for $n \ge 1$ and $\delta \in (0, 2)$ (in particular for
$\delta \in (0, 1)$ and $\delta \in (0, 1]$). -/
theorem tendsto_iterate_doubleReflectDR_const {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 2) (a b x₀ : ℝ) :
    Tendsto (fun k ↦ ((doubleReflectDR n δ (fun _ : ℝ ↦ a) (fun _ : ℝ ↦ b))^[k]) x₀)
      atTop (𝓝 ((b - (1 - δ) * a) / δ)) := by
  simp_rw [iterate_doubleReflectDR_const hδ.1.ne']
  have hpow : Tendsto (fun k ↦ (trapGamma n δ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (trapGamma_nonneg n δ)
      (trapGamma_lt_one_of_mem_Ioo hn hδ)
  simpa using tendsto_const_nhds.add (hpow.mul_const (x₀ - (b - (1 - δ) * a) / δ))

private lemma continuous_sum_range_real {k : ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ Finset.range k, f i x) := by
  induction k with
  | zero => simpa using continuous_const
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact Continuous.add ih (hf k)

/-- Small-$\delta$ asymptotic $\lim_{\delta \to 0^+} \frac{1 - \gamma_n(\delta)}{\delta} = n$
governing the linear-in-$n$ escape rate of $\mathrm{DR}_n[\delta]$ as $\delta \to 0^+$. -/
theorem tendsto_one_sub_trapGamma_div_nhdsWithin_zero (n : ℕ) :
    Tendsto (fun δ : ℝ ↦ (1 - trapGamma n δ) / δ) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
  have hpos : (1 + (n : ℝ)) ≠ 0 := by positivity
  let g : ℝ → ℝ := fun δ ↦
    (1 + (n : ℝ))⁻¹ * ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (2 * r), (1 - δ) ^ j
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_sum_range_real fun _ ↦
      continuous_sum_range_real fun j ↦ (continuous_const.sub continuous_id).pow j)
  have hg0 : g 0 = (n : ℝ) := by
    dsimp only [g]
    simp only [sub_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [sum_range_two_mul_eq]; field_simp [hpos]
  have heq : ∀ δ : ℝ, δ ≠ 0 → (1 - trapGamma n δ) / δ = g δ := by
    intro δ hδ
    have hterm : ∀ r : ℕ, 1 - (trapQ δ) ^ r = δ * ∑ j ∈ Finset.range (2 * r), (1 - δ) ^ j := by
      intro r
      have hpow : (trapQ δ) ^ r = (1 - δ) ^ (2 * r) := by rw [trapQ_def, ← pow_mul]
      have hsub : 1 - (1 - δ) = δ := by ring
      rw [hpow, ← one_sub_mul_sum_pow (1 - δ) (2 * r), hsub]
    have hnum : 1 - trapGamma n δ = δ * g δ := by
      calc 1 - trapGamma n δ
          = (1 + (n : ℝ))⁻¹ * ((1 + (n : ℝ)) - ∑ r ∈ Finset.range (n + 1), (trapQ δ) ^ r) := by
              rw [trapGamma_def, mul_sub, inv_mul_cancel₀ hpos]
        _ = (1 + (n : ℝ))⁻¹ * ∑ r ∈ Finset.range (n + 1), (1 - (trapQ δ) ^ r) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                mul_one, Nat.cast_add, Nat.cast_one, add_comm (n : ℝ) 1]
        _ = (1 + (n : ℝ))⁻¹ * ∑ r ∈ Finset.range (n + 1),
              (δ * ∑ j ∈ Finset.range (2 * r), (1 - δ) ^ j) := by simp_rw [hterm]
        _ = δ * g δ := by dsimp only [g]; rw [← Finset.mul_sum, mul_left_comm]
    rw [hnum, mul_div_cancel_left₀ _ hδ]
  have htend0 : Tendsto g (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    rw [← hg0]; exact (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine htend0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (heq δ (Set.mem_Ioi.mp hδ).ne').symm

end OneDimGeneralDynamics

section SourceDiscrepancyAndRepair

/-- Printed constant term $c = (1 - \gamma_n(\delta)) \frac{1 - \delta}{\delta} \Delta$ in the
one-dimensional trap model. -/
@[expose] def printedTrapConst (n : ℕ) (δ Δ : ℝ) : ℝ := (1 - trapGamma n δ) * ((1 - δ) / δ) * Δ

/-- Definitional unfolding of `printedTrapConst`. -/
theorem printedTrapConst_def (n : ℕ) (δ Δ : ℝ) :
    printedTrapConst n δ Δ = (1 - trapGamma n δ) * ((1 - δ) / δ) * Δ := rfl

/-- Printed 1D fixed-point expression $x^* = \frac{1 - \delta}{\delta} \Delta$. -/
@[expose] def printedTrapFixedPt (δ Δ : ℝ) : ℝ := ((1 - δ) / δ) * Δ

/-- Definitional unfolding of `printedTrapFixedPt`. -/
theorem printedTrapFixedPt_def (δ Δ : ℝ) : printedTrapFixedPt δ Δ = ((1 - δ) / δ) * Δ := rfl

/-- Algebraic relation `printedTrapConst n δ Δ = (1 - trapGamma n δ) * printedTrapFixedPt δ Δ`. -/
theorem printedTrapConst_eq_mul_printedTrapFixedPt (n : ℕ) (δ Δ : ℝ) :
    printedTrapConst n δ Δ = (1 - trapGamma n δ) * printedTrapFixedPt δ Δ := by
  rw [printedTrapConst_def, printedTrapFixedPt_def, mul_assoc]

/-- Exact evaluation of $\mathrm{DR}_n[\delta]$ under the coordinate choice $a = 0$, $b = -\Delta$
and composition $R_B[\delta] \circ R_A[\delta]$: for $\delta \ne 0$,
$\mathrm{DR}_n[\delta](x) = \gamma_n(\delta) x - (1 - \gamma_n(\delta)) (\Delta / \delta)$. -/
theorem doubleReflectDR_zero_neg_delta {n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (Δ x : ℝ) :
    doubleReflectDR n δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -Δ) x =
      trapGamma n δ * x - (1 - trapGamma n δ) * (Δ / δ) := by
  rw [doubleReflectDR_const hδ]; ring

/-- Exact evaluation of $\mathrm{DR}_1[0]$ under $a = 0$, $b = -\Delta$ and $R_B[0] \circ R_A[0]$:
$\mathrm{DR}_1[0](x) = x - \Delta$. -/
theorem doubleReflectDR_one_zero_neg_delta (Δ x : ℝ) :
    doubleReflectDR 1 0 (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -Δ) x = x - Δ := by
  rw [doubleReflectDR_one_zero_const]; ring

/-- Unique fixed point under $a = 0$, $b = -\Delta$ and $R_B[\delta] \circ R_A[\delta]$ for
$n \ge 1$ and $\delta \in (0, 1)$: the unique fixed point is $-\Delta / \delta$. -/
theorem isFixedPt_doubleReflectDR_zero_neg_delta_iff {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (Δ x : ℝ) :
    IsFixedPt (doubleReflectDR n δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -Δ)) x ↔ x = -Δ / δ := by
  have heq : (-Δ - (1 - δ) * 0) / δ = -Δ / δ := by ring
  rw [isFixedPt_doubleReflectDR_const_iff hn ⟨hδ.1, by linarith [hδ.2]⟩, heq]

/-- Concrete numerical witness at $n = 1$, $\delta = 1 / 2 \in (0, 1)$, $\Delta = 1 > 0$, $x = 0$
demonstrating the coordinate/order sign discrepancy between $R_B[\delta] \circ R_A[\delta]$ at
$a = 0, b = -\Delta$ and the expressions `printedTrapConst`, $x + \Delta$, and
`printedTrapFixedPt`. -/
theorem erratum_1d_trap_zero_neg_delta_counterexample :
    doubleReflectDR 1 0 (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -1) 0 = -1 ∧
      doubleReflectDR 1 0 (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -1) 0 ≠ 0 + 1 ∧
      doubleReflectDR 1 (1 / 2) (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -1) 0 = -3 / 4 ∧
      printedTrapConst 1 (1 / 2) 1 = 3 / 8 ∧
      doubleReflectDR 1 (1 / 2) (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -1) 0 ≠
        trapGamma 1 (1 / 2) * 0 + printedTrapConst 1 (1 / 2) 1 ∧
      IsFixedPt (doubleReflectDR 1 (1 / 2) (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -1)) (-2) ∧
      printedTrapFixedPt (1 / 2) 1 = 1 ∧
      ¬ IsFixedPt (doubleReflectDR 1 (1 / 2) (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -1))
          (printedTrapFixedPt (1 / 2) 1) := by
  have hγ : trapGamma 1 (1 / 2) = 5 / 8 := by
    rw [trapGamma_def, Finset.sum_range_succ, Finset.sum_range_one, trapQ_def]; norm_num
  have hdr0 : doubleReflectDR 1 0 (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -1) 0 = -1 := by
    rw [doubleReflectDR_one_zero_neg_delta]; norm_num
  have hdr_half : doubleReflectDR 1 (1 / 2) (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -1) 0 = -3 / 4 := by
    rw [doubleReflectDR_zero_neg_delta (by norm_num), hγ]; norm_num
  have hc : printedTrapConst 1 (1 / 2) 1 = 3 / 8 := by rw [printedTrapConst_def, hγ]; norm_num
  have hfp_printed : printedTrapFixedPt (1 / 2) 1 = 1 := by rw [printedTrapFixedPt_def]; norm_num
  have hfix_iff : ∀ x : ℝ,
      IsFixedPt (doubleReflectDR 1 (1 / 2) (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -1)) x ↔ x = -2 := by
    intro x
    rw [isFixedPt_doubleReflectDR_zero_neg_delta_iff le_rfl ⟨by norm_num, by norm_num⟩]; norm_num
  refine ⟨hdr0, by rw [hdr0]; norm_num, hdr_half, hc, by rw [hdr_half, hc]; norm_num,
    (hfix_iff (-2)).mpr rfl, hfp_printed, ?_⟩
  rw [hfp_printed, hfix_iff]; norm_num

/-- Uniform parameter-wide discrepancy theorem: for every $n \ge 1$, $\delta \in (0, 1)$, and
$\Delta > 0$, the coordinate assignment $a = 0$, $b = -\Delta$ under $R_B[\delta] \circ R_A[\delta]$
strictly disagrees with `printedTrapConst`, $x \mapsto x + \Delta$ at $0$, and
`printedTrapFixedPt`. -/
theorem doubleReflectDR_zero_neg_delta_ne_printed {n : ℕ} (hn : 1 ≤ n) {δ Δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (hΔ : 0 < Δ) :
    doubleReflectDR n δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -Δ) 0 ≠ printedTrapConst n δ Δ ∧
      doubleReflectDR 1 0 (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -Δ) 0 ≠ Δ ∧
      ¬ IsFixedPt (doubleReflectDR n δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -Δ))
          (printedTrapFixedPt δ Δ) := by
  have hγ : trapGamma n δ ∈ Set.Ioo 0 1 := trapGamma_mem_Ioo hn hδ
  have h1γ : 0 < 1 - trapGamma n δ := sub_pos.mpr hγ.2
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hlhs_neg : doubleReflectDR n δ (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ -Δ) 0 < 0 := by
    rw [doubleReflectDR_zero_neg_delta hδ.1.ne', mul_zero, zero_sub, neg_lt_zero]
    exact mul_pos h1γ (div_pos hΔ hδ.1)
  have hrhs_pos : 0 < printedTrapConst n δ Δ := by
    rw [printedTrapConst_def]
    exact mul_pos (mul_pos h1γ (div_pos h1δ hδ.1)) hΔ
  refine ⟨by linarith, ?_, ?_⟩
  · rw [doubleReflectDR_one_zero_neg_delta]; linarith
  · rw [isFixedPt_doubleReflectDR_zero_neg_delta_iff hn hδ, printedTrapFixedPt_def]
    have hfp_pos : 0 < ((1 - δ) / δ) * Δ := mul_pos (div_pos h1δ hδ.1) hΔ
    have hfp_neg : -Δ / δ < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hΔ) hδ.1
    linarith

/-- **Coordinate-origin repair (`a = -Δ, b = 0` under `R_B[δ] ∘ R_A[δ]`)**: placing the trap point
at $a = -\Delta$ and the hyperplane foot at $b = 0$ yields
$\mathrm{DR}_n[\delta](x) = \gamma_n(\delta) x + \mathrm{printedTrapConst}(n, \delta, \Delta)$ for
every $\delta \ne 0$. -/
theorem doubleReflectDR_neg_delta_zero {n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (Δ x : ℝ) :
    doubleReflectDR n δ (fun _ : ℝ ↦ -Δ) (fun _ : ℝ ↦ 0) x =
      trapGamma n δ * x + printedTrapConst n δ Δ := by
  rw [doubleReflectDR_const hδ, printedTrapConst_def]; ring

/-- Under the repaired coordinate origin $a = -\Delta$, $b = 0$, the pure-reflection step satisfies
$\mathrm{DR}_1[0](x) = x + \Delta$. -/
theorem doubleReflectDR_one_zero_neg_delta_zero (Δ x : ℝ) :
    doubleReflectDR 1 0 (fun _ : ℝ ↦ -Δ) (fun _ : ℝ ↦ 0) x = x + Δ := by
  rw [doubleReflectDR_one_zero_const]; ring

/-- Under the repaired coordinate origin $a = -\Delta$, $b = 0$, the unique fixed point for
$n \ge 1$ and $\delta \in (0, 1)$ is `printedTrapFixedPt δ Δ`. -/
theorem isFixedPt_doubleReflectDR_neg_delta_zero_iff {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (Δ x : ℝ) :
    IsFixedPt (doubleReflectDR n δ (fun _ : ℝ ↦ -Δ) (fun _ : ℝ ↦ 0)) x ↔
      x = printedTrapFixedPt δ Δ := by
  have heq : (0 - (1 - δ) * (-Δ)) / δ = printedTrapFixedPt δ Δ := by
    rw [printedTrapFixedPt_def]; ring
  rw [isFixedPt_doubleReflectDR_const_iff hn ⟨hδ.1, by linarith [hδ.2]⟩, heq]

/-- Geometric convergence of outer iterates $(\mathrm{DR}_n[\delta])^k(x_0)$ under $a = -\Delta$,
$b = 0$ to `printedTrapFixedPt δ Δ` for $n \ge 1$ and $\delta \in (0, 1)$. -/
theorem tendsto_iterate_doubleReflectDR_neg_delta_zero {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (Δ x₀ : ℝ) :
    Tendsto (fun k ↦ ((doubleReflectDR n δ (fun _ : ℝ ↦ -Δ) (fun _ : ℝ ↦ 0))^[k]) x₀)
      atTop (𝓝 (printedTrapFixedPt δ Δ)) := by
  have heq : (0 - (1 - δ) * (-Δ)) / δ = printedTrapFixedPt δ Δ := by
    rw [printedTrapFixedPt_def]; ring
  rw [← heq]
  exact tendsto_iterate_doubleReflectDR_const hn ⟨hδ.1, by linarith [hδ.2]⟩ (-Δ) 0 x₀

/-- Small-$\delta$ escape asymptotic for `printedTrapConst`:
$\lim_{\delta \to 0^+} c_n(\delta, \Delta) = n \Delta$. -/
theorem tendsto_printedTrapConst_nhdsWithin_zero (n : ℕ) (Δ : ℝ) :
    Tendsto (fun δ : ℝ ↦ printedTrapConst n δ Δ) (𝓝[>] 0) (𝓝 ((n : ℝ) * Δ)) := by
  have h1 : Tendsto (fun δ : ℝ ↦ (1 - trapGamma n δ) / δ) (𝓝[>] 0) (𝓝 (n : ℝ)) :=
    tendsto_one_sub_trapGamma_div_nhdsWithin_zero n
  have h2 : Tendsto (fun δ : ℝ ↦ 1 - δ) (𝓝[>] 0) (𝓝 (1 - 0)) :=
    ((continuous_const.sub continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [sub_zero] at h2
  have hprod := (h1.mul h2).mul_const Δ
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ _
  rw [printedTrapConst_def]; ring

/-- Small-$\delta$ escape asymptotic for the $a = 0, b = -\Delta$ constant term:
$\lim_{\delta \to 0^+} -(1 - \gamma_n(\delta))(\Delta / \delta) = -n \Delta$. -/
theorem tendsto_neg_trapConst_nhdsWithin_zero (n : ℕ) (Δ : ℝ) :
    Tendsto (fun δ : ℝ ↦ -((1 - trapGamma n δ) * (Δ / δ))) (𝓝[>] 0) (𝓝 (-((n : ℝ) * Δ))) := by
  have h := ((tendsto_one_sub_trapGamma_div_nhdsWithin_zero n).mul_const Δ).neg
  refine h.congr fun δ ↦ ?_
  ring

/-- **Reversed-reflection-order repair (`R_A[δ] ∘ R_B[δ]` with `a = 0, b = -Δ`)**: keeping the
coordinates $P_A \equiv 0$, $P_B \equiv -\Delta$ while reversing the inner composition order to
`doubleReflectDR n δ P_B P_A` yields
$\mathrm{DR}_n[\delta](x) = \gamma_n(\delta) x + \mathrm{printedTrapConst}(n, \delta, \Delta)$ for
every $\delta \ne 0$. -/
theorem doubleReflectDR_reversed_zero_neg_delta {n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) {P_A P_B : ℝ → ℝ}
    (Δ x : ℝ) (hPA : P_A = fun _ ↦ 0) (hPB : P_B = fun _ ↦ -Δ) :
    doubleReflectDR n δ P_B P_A x = trapGamma n δ * x + printedTrapConst n δ Δ := by
  rw [hPA, hPB]
  exact doubleReflectDR_neg_delta_zero hδ Δ x

/-- Ambient Hilbert-space reversed-order conjugation: on `trapUnitLinePoint a (P_B a)` (where
$x = 0$ is $a$ and $x = -\|a - P_B(a)\|$ is $P_B(a)$), reversing the reflection order to
`doubleReflectDR n δ P_B (fun _ ↦ a)` yields the affine map with slope `trapGamma n δ` and
constant term `printedTrapConst n δ ‖a - P_B a‖` for every $\delta \ne 0$. -/
theorem doubleReflectDR_reversed_trapUnitLinePoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : AffineSubspace ℝ E} {P_B : E → E}
    (hPB : VariationalAnalysis.IsMetricProj (B : Set E) P_B) {n : ℕ} {δ : ℝ} (hδ : δ ≠ 0)
    (a : E) (x : ℝ) :
    doubleReflectDR n δ P_B (fun _ ↦ a) (trapUnitLinePoint a (P_B a) x) =
      trapUnitLinePoint a (P_B a)
        (trapGamma n δ * x + printedTrapConst n δ ‖a - P_B a‖) := by
  have hstep : ∀ y : ℝ,
      doubleReflectStep δ P_B (fun _ ↦ a) (trapUnitLinePoint a (P_B a) y) =
        trapUnitLinePoint a (P_B a)
          (doubleReflectStep δ (fun _ : ℝ ↦ -‖a - P_B a‖) (fun _ : ℝ ↦ 0) y) := fun y ↦ by
    rw [doubleReflectStep_apply,
      dampedReflectOp_trapUnitLinePoint_of_apply_eq δ (apply_trapUnitLinePoint_eq hPB a y),
      dampedReflectOp_const_left_trapUnitLinePoint, ← doubleReflectStep_apply]
  have hiter : ∀ r : ℕ,
      ((doubleReflectStep δ P_B (fun _ ↦ a))^[r]) (trapUnitLinePoint a (P_B a) x) =
        trapUnitLinePoint a (P_B a)
          (((doubleReflectStep δ (fun _ : ℝ ↦ -‖a - P_B a‖) (fun _ : ℝ ↦ 0))^[r]) x) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]
  rw [doubleReflectDR_apply]
  simp_rw [hiter]
  rw [trapUnitLinePoint_avg_sum, ← smul_eq_mul, ← doubleReflectDR_apply,
    doubleReflectDR_neg_delta_zero hδ]

end SourceDiscrepancyAndRepair

end Papers.arxiv_2106_05206

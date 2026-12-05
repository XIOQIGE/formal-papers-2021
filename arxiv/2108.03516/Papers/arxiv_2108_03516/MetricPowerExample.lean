module

/- Source paper attribution (adapted work):
   Adapted from: Hülya Aytimur and Nihal Taş,
   "A Geometric Interpretation to Fixed-Point Theory on S_b-Metric Spaces",
   arXiv:2108.03516 (v1), https://arxiv.org/abs/2108.03516.
   Copyright (c) 2021 Hülya Aytimur and Nihal Taş, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/
public import PaperLib.Topology.MetricSpace.SbMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.SbMetricSpace.FixedFigure
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Positivity

/-!
# Power-Sum $S_b$-Metric Examples on Metric Spaces and $\mathbb{R}^3$

This module formalizes the power-sum $S_b$-metric construction on arbitrary metric spaces and its
cubic Euclidean specialization on $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), together with
coordinate characterizations, nonemptiness witnesses for the true cubic Euclidean figures,
and Lean disproofs of the six coordinate formulas printed in `arXiv:2108.03516v1`:

1. **General metric power-sum $S_b$-metric (`Papers.arxiv_2108_03516.metricPowSbMetric`)**: for any
   metric space $(X, d)$ and exponent $p > 1$, `(dist x y + dist y z + dist x z) ^ p` is a
   diagonally symmetric $S_b$-metric with constant $3^{p - 1}$ and diagonal value
   `(2 * dist x y) ^ p`.
2. **Cubic Euclidean $S_b$-metric on $\mathbb{R}^3$ (`Papers.arxiv_2108_03516.euc3SbMetric`)**:
   specialization at $X = \mathbb{R}^3$ and $p = 3$ with constant $b = 9$ and diagonal formula
   `8 * dist u v ^ 3`, focal points `Papers.arxiv_2108_03516.ex1Focus1` ($(1, 1, 1)$) and
   `Papers.arxiv_2108_03516.ex1Focus2` ($(-1, -1, -1)$), exact coordinate characterizations of
   circles, discs, ellipses, hyperbolas, Cassini curves, and Apollonius circles, and nonemptiness
   witnesses at the paper's parameter choices.
3. **Printed coordinate discrepancies (`Papers.arxiv_2108_03516.printedEx1Circle`, etc.)**:
   explicit witness disproofs showing that each of the six coordinate formulas printed in
   `arXiv:2108.03516v1` differs from the corresponding geometric figure of
   `Papers.arxiv_2108_03516.euc3SbMetric`.

## Main declarations

- `Papers.arxiv_2108_03516.metricPowSbMetric`, `Papers.arxiv_2108_03516.metricPowSbMetric_def`,
  `Papers.arxiv_2108_03516.metricPowSbMetric_apply`,
  `Papers.arxiv_2108_03516.metricPowSbMetric_diag`,
  `Papers.arxiv_2108_03516.isSbMetric_metricPowSbMetric`,
  `Papers.arxiv_2108_03516.isSymmetric_metricPowSbMetric`.
- `Papers.arxiv_2108_03516.euc3SbMetric`, `Papers.arxiv_2108_03516.euc3SbMetric_def`,
  `Papers.arxiv_2108_03516.euc3SbMetric_apply`, `Papers.arxiv_2108_03516.euc3SbMetric_diag`,
  `Papers.arxiv_2108_03516.isSbMetric_nine_euc3SbMetric`,
  `Papers.arxiv_2108_03516.isSymmetric_euc3SbMetric`.
- `Papers.arxiv_2108_03516.ex1Focus1`, `Papers.arxiv_2108_03516.ex1Focus2`,
  `Papers.arxiv_2108_03516.mem_circle_euc3SbMetric_iff`,
  `Papers.arxiv_2108_03516.mem_disc_euc3SbMetric_iff`,
  `Papers.arxiv_2108_03516.mem_ellipse_euc3SbMetric_iff`,
  `Papers.arxiv_2108_03516.mem_hyperbola_euc3SbMetric_iff`,
  `Papers.arxiv_2108_03516.mem_cassiniCurve_euc3SbMetric_iff`,
  `Papers.arxiv_2108_03516.mem_apolloniusCircle_euc3SbMetric_iff`.
- `Papers.arxiv_2108_03516.circle_euc3SbMetric_ex1_nonempty`,
  `Papers.arxiv_2108_03516.disc_euc3SbMetric_ex1_nonempty`,
  `Papers.arxiv_2108_03516.ellipse_euc3SbMetric_ex1_nonempty`,
  `Papers.arxiv_2108_03516.hyperbola_euc3SbMetric_ex1_nonempty`,
  `Papers.arxiv_2108_03516.cassiniCurve_euc3SbMetric_ex1_nonempty`,
  `Papers.arxiv_2108_03516.apolloniusCircle_euc3SbMetric_ex1_nonempty`.
- `Papers.arxiv_2108_03516.printedEx1Circle`, `Papers.arxiv_2108_03516.printedEx1Disc`,
  `Papers.arxiv_2108_03516.printedEx1Ellipse`, `Papers.arxiv_2108_03516.printedEx1Hyperbola`,
  `Papers.arxiv_2108_03516.printedEx1Cassini`, `Papers.arxiv_2108_03516.printedEx1Apollonius`,
  `Papers.arxiv_2108_03516.circle_euc3SbMetric_ne_printedEx1Circle`,
  `Papers.arxiv_2108_03516.disc_euc3SbMetric_ne_printedEx1Disc`,
  `Papers.arxiv_2108_03516.ellipse_euc3SbMetric_ne_printedEx1Ellipse`,
  `Papers.arxiv_2108_03516.hyperbola_euc3SbMetric_ne_printedEx1Hyperbola`,
  `Papers.arxiv_2108_03516.cassiniCurve_euc3SbMetric_ne_printedEx1Cassini`,
  `Papers.arxiv_2108_03516.apolloniusCircle_euc3SbMetric_ne_printedEx1Apollonius`,
  `Papers.arxiv_2108_03516.apolloniusCircle_euc3SbMetric_ne_unguardedEx1Apollonius`.

## Source correspondence

- `fixed_figure_Sb_metric.tex` (`arXiv:2108.03516v1`), Example 2.1 (lines 281–472):
  - Lines 282–288: `Papers.arxiv_2108_03516.metricPowSbMetric`,
    `Papers.arxiv_2108_03516.metricPowSbMetric_def`,
    `Papers.arxiv_2108_03516.metricPowSbMetric_apply`,
    `Papers.arxiv_2108_03516.metricPowSbMetric_diag`,
    `Papers.arxiv_2108_03516.isSbMetric_metricPowSbMetric`,
    `Papers.arxiv_2108_03516.isSymmetric_metricPowSbMetric`.
  - Lines 288–295: `Papers.arxiv_2108_03516.euc3SbMetric`,
    `Papers.arxiv_2108_03516.euc3SbMetric_def`, `Papers.arxiv_2108_03516.euc3SbMetric_apply`,
    `Papers.arxiv_2108_03516.euc3SbMetric_diag`,
    `Papers.arxiv_2108_03516.isSbMetric_nine_euc3SbMetric`,
    `Papers.arxiv_2108_03516.isSymmetric_euc3SbMetric`,
    `Papers.arxiv_2108_03516.ex1Focus1`, `Papers.arxiv_2108_03516.ex1Focus2`,
    `Papers.arxiv_2108_03516.ex1Focus1_apply`, `Papers.arxiv_2108_03516.ex1Focus2_apply`,
    `Papers.arxiv_2108_03516.ex1Focus1_ne_ex1Focus2`.
  - Lines 296–445 (true figure characterizations and nonemptiness):
    `Papers.arxiv_2108_03516.mem_circle_euc3SbMetric_iff`,
    `Papers.arxiv_2108_03516.mem_disc_euc3SbMetric_iff`,
    `Papers.arxiv_2108_03516.mem_ellipse_euc3SbMetric_iff`,
    `Papers.arxiv_2108_03516.mem_hyperbola_euc3SbMetric_iff`,
    `Papers.arxiv_2108_03516.mem_cassiniCurve_euc3SbMetric_iff`,
    `Papers.arxiv_2108_03516.mem_apolloniusCircle_euc3SbMetric_iff`,
    `Papers.arxiv_2108_03516.circle_euc3SbMetric_ex1_nonempty`,
    `Papers.arxiv_2108_03516.disc_euc3SbMetric_ex1_nonempty`,
    `Papers.arxiv_2108_03516.ellipse_euc3SbMetric_ex1_nonempty`,
    `Papers.arxiv_2108_03516.hyperbola_euc3SbMetric_ex1_nonempty`,
    `Papers.arxiv_2108_03516.cassiniCurve_euc3SbMetric_ex1_nonempty`,
    `Papers.arxiv_2108_03516.apolloniusCircle_euc3SbMetric_ex1_nonempty`.
  - Lines 296–445 (discrepancy witnesses): `Papers.arxiv_2108_03516.printedEx1Circle`,
    `Papers.arxiv_2108_03516.printedEx1Circle_def`,
    `Papers.arxiv_2108_03516.mem_printedEx1Circle_iff`,
    `Papers.arxiv_2108_03516.printedEx1Disc`, `Papers.arxiv_2108_03516.printedEx1Disc_def`,
    `Papers.arxiv_2108_03516.mem_printedEx1Disc_iff`,
    `Papers.arxiv_2108_03516.printedEx1Ellipse`, `Papers.arxiv_2108_03516.printedEx1Ellipse_def`,
    `Papers.arxiv_2108_03516.mem_printedEx1Ellipse_iff`,
    `Papers.arxiv_2108_03516.printedEx1Hyperbola`,
    `Papers.arxiv_2108_03516.printedEx1Hyperbola_def`,
    `Papers.arxiv_2108_03516.mem_printedEx1Hyperbola_iff`,
    `Papers.arxiv_2108_03516.printedEx1Cassini`, `Papers.arxiv_2108_03516.printedEx1Cassini_def`,
    `Papers.arxiv_2108_03516.mem_printedEx1Cassini_iff`,
    `Papers.arxiv_2108_03516.printedEx1Apollonius`,
    `Papers.arxiv_2108_03516.printedEx1Apollonius_def`,
    `Papers.arxiv_2108_03516.mem_printedEx1Apollonius_iff`,
    `Papers.arxiv_2108_03516.circle_euc3SbMetric_ne_printedEx1Circle`,
    `Papers.arxiv_2108_03516.disc_euc3SbMetric_ne_printedEx1Disc`,
    `Papers.arxiv_2108_03516.ellipse_euc3SbMetric_ne_printedEx1Ellipse`,
    `Papers.arxiv_2108_03516.hyperbola_euc3SbMetric_ne_printedEx1Hyperbola`,
    `Papers.arxiv_2108_03516.cassiniCurve_euc3SbMetric_ne_printedEx1Cassini`,
    `Papers.arxiv_2108_03516.apolloniusCircle_euc3SbMetric_ne_printedEx1Apollonius`,
    `Papers.arxiv_2108_03516.apolloniusCircle_euc3SbMetric_ne_unguardedEx1Apollonius`.

## Formalization notes

- In `fixed_figure_Sb_metric.tex` (`arXiv:2108.03516v1`), Example 2.1 (lines 281–472) contains the
  following statement discrepancies:
  1. Lines 296–310 (`circle`): the printed coordinate equation
     $|x - 1|^3 + |y - 1|^3 + |z - 1|^3 = 5$ replaces the Euclidean norm cubed
     $((x - 1)^2 + (y - 1)^2 + (z - 1)^2)^{3/2}$ by the $\ell_3$-norm cubed
     (`Papers.arxiv_2108_03516.circle_euc3SbMetric_ne_printedEx1Circle`).
  2. Lines 311–326 (`disc`): the printed inequality
     $|x - 1|^3 + |y - 1|^3 + |z - 1|^3 \le 5$ likewise replaces the Euclidean norm cubed by the
     $\ell_3$-norm cubed (`Papers.arxiv_2108_03516.disc_euc3SbMetric_ne_printedEx1Disc`).
  3. Lines 346–370 (`ellipse`): the text repeats $x_1$ in place of $x_2$, turns the defining
     equality into $\le$, and replaces $S_b(u, u, x_1) + S_b(u, u, x_2) = 400$ by a coordinatewise
     sum of cubes $\le 50$ (`Papers.arxiv_2108_03516.ellipse_euc3SbMetric_ne_printedEx1Ellipse`).
  4. Lines 379–403 (`hyperbola`): the text repeats $x_1$ in place of $x_2$, turns the defining
     equality into $\le$, and replaces $|S_b(u, u, x_1) - S_b(u, u, x_2)| = 40$ by a
     coordinatewise difference sum $\le 5$
     (`Papers.arxiv_2108_03516.hyperbola_euc3SbMetric_ne_printedEx1Hyperbola`).
  5. Lines 404–426 (`cassiniCurve`): the printed formula turns the defining equality into $\le$,
     omits the second factor of $8$ in $8 \cdot 8 = 64$, and sums coordinatewise products $\le 5$
     (`Papers.arxiv_2108_03516.cassiniCurve_euc3SbMetric_ne_printedEx1Cassini`).
  6. Lines 427–445 (`apolloniusCircle`): the printed formula turns the defining equality into
     $\le$, divides $40$ by $8$ even though the factor $8$ cancels in the ratio, sums
     coordinatewise ratios, and omits the division-by-zero guard $u \ne x_2$. At $u = (1, 1, 1)$,
     both the guarded printed set (`Papers.arxiv_2108_03516.printedEx1Apollonius`) and the
     unguarded printed inequality give $0 \le 5$ while
     `euc3SbMetric u u ex1Focus1 / euc3SbMetric u u ex1Focus2 = 0 ≠ 40`, refuting both
     (`Papers.arxiv_2108_03516.apolloniusCircle_euc3SbMetric_ne_printedEx1Apollonius`,
     `Papers.arxiv_2108_03516.apolloniusCircle_euc3SbMetric_ne_unguardedEx1Apollonius`).
-/

@[expose] public section

namespace Papers.arxiv_2108_03516

open PaperLib
open SbMetric

/-! ### General Power-Sum $S_b$-Metric on Any Metric Space -/

section MetricPow

/-- The $p$-power sum $S_b$-metric $S_{d, p}(x, y, z) = (d(x, y) + d(y, z) + d(x, z))^p$ on an
arbitrary metric space $(X, d)$. -/
noncomputable def metricPowSbMetric (X : Type*) [MetricSpace X] (p : ℝ) : X → X → X → ℝ :=
  powSumMetric dist p

/-- Definitional unfolding of `Papers.arxiv_2108_03516.metricPowSbMetric`. -/
lemma metricPowSbMetric_def (X : Type*) [MetricSpace X] (p : ℝ) :
    metricPowSbMetric X p = powSumMetric dist p := rfl

/-- Pointwise formula for `Papers.arxiv_2108_03516.metricPowSbMetric`. -/
@[scoped simp, scoped grind =]
lemma metricPowSbMetric_apply {X : Type*} [MetricSpace X] (p : ℝ) (x y z : X) :
    metricPowSbMetric X p x y z = (dist x y + dist y z + dist x z) ^ p := by
  rw [metricPowSbMetric_def, powSumMetric_apply]

/-- Diagonal evaluation of `Papers.arxiv_2108_03516.metricPowSbMetric`:
$S_{d, p}(x, x, y) = (2 d(x, y))^p$. -/
lemma metricPowSbMetric_diag {X : Type*} [MetricSpace X] (p : ℝ) (x y : X) :
    metricPowSbMetric X p x x y = (2 * dist x y) ^ p := by
  rw [metricPowSbMetric_def, powSumMetric_diag (dist_self x)]

/-- On any metric space, `Papers.arxiv_2108_03516.metricPowSbMetric X p` is an $S_b$-metric with
constant $3^{p - 1}$ for every $p > 1$. -/
theorem isSbMetric_metricPowSbMetric {X : Type*} [MetricSpace X] {p : ℝ} (hp : 1 < p) :
    IsSbMetric ((3 : ℝ) ^ (p - 1)) (metricPowSbMetric X p) := by
  rw [metricPowSbMetric_def]
  exact isSbMetric_powSumMetric_dist hp

/-- On any metric space, `Papers.arxiv_2108_03516.metricPowSbMetric X p` is diagonally symmetric
for every exponent $p \in \mathbb{R}$. -/
theorem isSymmetric_metricPowSbMetric {X : Type*} [MetricSpace X] (p : ℝ) :
    IsSymmetric (metricPowSbMetric X p) := by
  rw [metricPowSbMetric_def]
  exact isSymmetric_powSumMetric_dist p

end MetricPow

/-! ### Cubic Euclidean Specialization on $\mathbb{R}^3$ -/

section Euclidean3

/-- The cubic power-sum $S_b$-metric on $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), given by
$S(u, v, w) = (d(u, v) + d(v, w) + d(u, w))^3$. -/
noncomputable def euc3SbMetric :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
  metricPowSbMetric (EuclideanSpace ℝ (Fin 3)) 3

/-- Definitional unfolding of `Papers.arxiv_2108_03516.euc3SbMetric`. -/
lemma euc3SbMetric_def :
    euc3SbMetric = metricPowSbMetric (EuclideanSpace ℝ (Fin 3)) 3 := rfl

/-- Pointwise formula for `Papers.arxiv_2108_03516.euc3SbMetric`. -/
@[scoped simp, scoped grind =]
lemma euc3SbMetric_apply (u v w : EuclideanSpace ℝ (Fin 3)) :
    euc3SbMetric u v w = (dist u v + dist v w + dist u w) ^ 3 := by
  rw [euc3SbMetric_def, metricPowSbMetric_apply]
  norm_cast

/-- Diagonal evaluation of `Papers.arxiv_2108_03516.euc3SbMetric`:
$S(u, u, v) = 8 d(u, v)^3$. -/
lemma euc3SbMetric_diag (u v : EuclideanSpace ℝ (Fin 3)) :
    euc3SbMetric u u v = 8 * dist u v ^ 3 := by
  rw [euc3SbMetric_def, metricPowSbMetric_diag]
  norm_cast
  ring

/-- `Papers.arxiv_2108_03516.euc3SbMetric` is an $S_b$-metric on $\mathbb{R}^3$ with constant
$b = 9$. -/
theorem isSbMetric_nine_euc3SbMetric : IsSbMetric 9 euc3SbMetric := by
  have h : IsSbMetric ((3 : ℝ) ^ ((3 : ℝ) - 1)) euc3SbMetric := by
    rw [euc3SbMetric_def]
    exact isSbMetric_metricPowSbMetric (by norm_num : (1 : ℝ) < 3)
  have h9 : (3 : ℝ) ^ ((3 : ℝ) - 1) = 9 := by norm_num
  rwa [h9] at h

/-- `Papers.arxiv_2108_03516.euc3SbMetric` is diagonally symmetric on $\mathbb{R}^3$. -/
theorem isSymmetric_euc3SbMetric : IsSymmetric euc3SbMetric := by
  rw [euc3SbMetric_def]
  exact isSymmetric_metricPowSbMetric 3

/-- First focal point $x_0 = x_1 = (1, 1, 1) \in \mathbb{R}^3$. -/
noncomputable def ex1Focus1 : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 1, 1]

/-- Second focal point $x_2 = (-1, -1, -1) \in \mathbb{R}^3$. -/
noncomputable def ex1Focus2 : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-1, -1, -1]

/-- Coordinate evaluation of `Papers.arxiv_2108_03516.ex1Focus1`. -/
@[scoped simp, scoped grind =]
lemma ex1Focus1_apply (i : Fin 3) : ex1Focus1 i = 1 := by
  fin_cases i <;> rfl

/-- Coordinate evaluation of `Papers.arxiv_2108_03516.ex1Focus2`. -/
@[scoped simp, scoped grind =]
lemma ex1Focus2_apply (i : Fin 3) : ex1Focus2 i = -1 := by
  fin_cases i <;> rfl

/-- The two focal points $(1, 1, 1)$ and $(-1, -1, -1)$ are distinct. -/
lemma ex1Focus1_ne_ex1Focus2 : ex1Focus1 ≠ ex1Focus2 := by
  intro h
  have h0 : ex1Focus1 0 = ex1Focus2 0 := congrArg (fun u ↦ u 0) h
  norm_num at h0

private lemma dist_euc3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs, Fin.isValue]

private lemma euc3SbMetric_diag_coords (u v : EuclideanSpace ℝ (Fin 3)) :
    euc3SbMetric u u v =
      8 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2) ^ (3 / 2 : ℝ) := by
  have hss : 0 ≤ (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by positivity
  rw [euc3SbMetric_diag, dist_euc3_eq, Real.sqrt_eq_rpow]
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hss]
  norm_num

/-- Coordinate characterization of `SbMetric.circle euc3SbMetric v r` on $\mathbb{R}^3$. -/
theorem mem_circle_euc3SbMetric_iff {v u : EuclideanSpace ℝ (Fin 3)} {r : ℝ} :
    u ∈ circle euc3SbMetric v r ↔
      8 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2) ^ (3 / 2 : ℝ) = r := by
  rw [mem_circle_iff, euc3SbMetric_diag_coords]

/-- Coordinate characterization of `SbMetric.disc euc3SbMetric v r` on $\mathbb{R}^3$. -/
theorem mem_disc_euc3SbMetric_iff {v u : EuclideanSpace ℝ (Fin 3)} {r : ℝ} :
    u ∈ disc euc3SbMetric v r ↔
      8 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2) ^ (3 / 2 : ℝ) ≤ r := by
  rw [mem_disc_iff, euc3SbMetric_diag_coords]

/-- Coordinate characterization of `SbMetric.ellipse euc3SbMetric v₁ v₂ r` on $\mathbb{R}^3$. -/
theorem mem_ellipse_euc3SbMetric_iff {v₁ v₂ u : EuclideanSpace ℝ (Fin 3)} {r : ℝ} :
    u ∈ ellipse euc3SbMetric v₁ v₂ r ↔
      8 * ((u 0 - v₁ 0) ^ 2 + (u 1 - v₁ 1) ^ 2 + (u 2 - v₁ 2) ^ 2) ^ (3 / 2 : ℝ) +
        8 * ((u 0 - v₂ 0) ^ 2 + (u 1 - v₂ 1) ^ 2 + (u 2 - v₂ 2) ^ 2) ^ (3 / 2 : ℝ) = r := by
  rw [mem_ellipse_iff, euc3SbMetric_diag_coords, euc3SbMetric_diag_coords]

/-- Coordinate characterization of `SbMetric.hyperbola euc3SbMetric v₁ v₂ r` on $\mathbb{R}^3$. -/
theorem mem_hyperbola_euc3SbMetric_iff {v₁ v₂ u : EuclideanSpace ℝ (Fin 3)} {r : ℝ} :
    u ∈ hyperbola euc3SbMetric v₁ v₂ r ↔
      |8 * ((u 0 - v₁ 0) ^ 2 + (u 1 - v₁ 1) ^ 2 + (u 2 - v₁ 2) ^ 2) ^ (3 / 2 : ℝ) -
        8 * ((u 0 - v₂ 0) ^ 2 + (u 1 - v₂ 1) ^ 2 + (u 2 - v₂ 2) ^ 2) ^ (3 / 2 : ℝ)| = r := by
  rw [mem_hyperbola_iff, euc3SbMetric_diag_coords, euc3SbMetric_diag_coords]

/-- Coordinate characterization of `SbMetric.cassiniCurve euc3SbMetric v₁ v₂ r` on
$\mathbb{R}^3$. -/
theorem mem_cassiniCurve_euc3SbMetric_iff {v₁ v₂ u : EuclideanSpace ℝ (Fin 3)} {r : ℝ} :
    u ∈ cassiniCurve euc3SbMetric v₁ v₂ r ↔
      64 * (((u 0 - v₁ 0) ^ 2 + (u 1 - v₁ 1) ^ 2 + (u 2 - v₁ 2) ^ 2) ^ (3 / 2 : ℝ) *
        ((u 0 - v₂ 0) ^ 2 + (u 1 - v₂ 1) ^ 2 + (u 2 - v₂ 2) ^ 2) ^ (3 / 2 : ℝ)) = r := by
  rw [mem_cassiniCurve_iff, euc3SbMetric_diag_coords, euc3SbMetric_diag_coords]
  ring_nf

/-- Coordinate characterization of `SbMetric.apolloniusCircle euc3SbMetric v₁ v₂ r` on
$\mathbb{R}^3$. -/
theorem mem_apolloniusCircle_euc3SbMetric_iff {v₁ v₂ u : EuclideanSpace ℝ (Fin 3)} {r : ℝ} :
    u ∈ apolloniusCircle euc3SbMetric v₁ v₂ r ↔
      u ≠ v₂ ∧
        ((u 0 - v₁ 0) ^ 2 + (u 1 - v₁ 1) ^ 2 + (u 2 - v₁ 2) ^ 2) ^ (3 / 2 : ℝ) /
          ((u 0 - v₂ 0) ^ 2 + (u 1 - v₂ 1) ^ 2 + (u 2 - v₂ 2) ^ 2) ^ (3 / 2 : ℝ) = r := by
  rw [mem_apolloniusCircle_iff, euc3SbMetric_diag_coords, euc3SbMetric_diag_coords,
    mul_div_mul_left _ _ (by norm_num : (8 : ℝ) ≠ 0)]

end Euclidean3

/-! ### Nonemptiness Witnesses for True Geometric Figures -/

section Nonemptiness

private noncomputable def ex1Ray (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![t, t, t]

private lemma ex1Ray_apply (t : ℝ) (i : Fin 3) : ex1Ray t i = t := by
  fin_cases i <;> rfl

private lemma continuous_ex1Ray : Continuous ex1Ray := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> exact continuous_id

private lemma continuous_euc3SbMetric_diag (v : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun t : ℝ ↦ euc3SbMetric (ex1Ray t) (ex1Ray t) v) := by
  have hfun : (fun t : ℝ ↦ euc3SbMetric (ex1Ray t) (ex1Ray t) v) =
      fun t ↦ 8 * dist (ex1Ray t) v ^ 3 :=
    funext fun t ↦ euc3SbMetric_diag (ex1Ray t) v
  rw [hfun]
  exact continuous_const.mul ((continuous_ex1Ray.dist continuous_const).pow 3)

private lemma three_rpow_three_halves_gt_five : (5 : ℝ) < (3 : ℝ) ^ (3 / 2 : ℝ) := by
  by_contra hle
  push Not at hle
  have hsq : ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 5 ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at hsq
  norm_num at hsq

/-- The true cubic $S_b$-circle of radius $40$ centered at $(1, 1, 1)$ is nonempty. -/
theorem circle_euc3SbMetric_ex1_nonempty :
    (circle euc3SbMetric ex1Focus1 40).Nonempty := by
  let c : ℝ := (5 : ℝ) ^ (1 / 3 : ℝ)
  refine ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1 + c, 1, 1], ?_⟩
  rw [mem_circle_euc3SbMetric_iff]
  have h0 : ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1 + c, 1, 1] : EuclideanSpace ℝ (Fin 3)) 0 =
      1 + c := rfl
  have h1 : ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1 + c, 1, 1] : EuclideanSpace ℝ (Fin 3)) 1 =
      1 := rfl
  have h2 : ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1 + c, 1, 1] : EuclideanSpace ℝ (Fin 3)) 2 =
      1 := rfl
  rw [h0, h1, h2, ex1Focus1_apply, ex1Focus1_apply, ex1Focus1_apply]
  have hsum : (1 + c - 1) ^ 2 + (1 - 1) ^ 2 + (1 - 1) ^ 2 = c ^ 2 := by ring
  rw [hsum]
  dsimp [c]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
  norm_num

/-- The true cubic $S_b$-disc of radius $40$ centered at $(1, 1, 1)$ is nonempty. -/
theorem disc_euc3SbMetric_ex1_nonempty :
    (disc euc3SbMetric ex1Focus1 40).Nonempty :=
  ⟨ex1Focus1, mem_disc_self isSbMetric_nine_euc3SbMetric ex1Focus1 (by norm_num)⟩

/-- The true cubic $S_b$-ellipse $E_{400}^{S_b}((1, 1, 1), (-1, -1, -1))$ is nonempty. -/
theorem ellipse_euc3SbMetric_ex1_nonempty :
    (ellipse euc3SbMetric ex1Focus1 ex1Focus2 400).Nonempty := by
  let f : ℝ → ℝ := fun t ↦
    euc3SbMetric (ex1Ray t) (ex1Ray t) ex1Focus1 + euc3SbMetric (ex1Ray t) (ex1Ray t) ex1Focus2
  have hf_cont : Continuous f :=
    (continuous_euc3SbMetric_diag ex1Focus1).add (continuous_euc3SbMetric_diag ex1Focus2)
  have hf0_lt : f 0 ≤ 400 := by
    dsimp [f]
    rw [euc3SbMetric_diag_coords, euc3SbMetric_diag_coords]
    simp only [ex1Ray_apply, ex1Focus1_apply, ex1Focus2_apply, zero_sub, neg_sq, one_pow,
      sub_neg_eq_add, zero_add]
    have hpow : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 25 := by
      by_contra hlt
      push Not at hlt
      have hsq : 25 ^ 2 ≤ ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hlt.le 2
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity)] at hsq
      norm_num at hsq
    norm_num
    linarith
  have hf2_gt : 400 ≤ f 2 := by
    dsimp [f]
    rw [euc3SbMetric_diag_coords, euc3SbMetric_diag_coords]
    simp only [ex1Ray_apply, ex1Focus1_apply, ex1Focus2_apply, sub_neg_eq_add]
    have hsum1 : ((2 : ℝ) - 1) ^ 2 + ((2 : ℝ) - 1) ^ 2 + ((2 : ℝ) - 1) ^ 2 = 3 := by norm_num
    have hsum2 : ((2 : ℝ) + 1) ^ 2 + ((2 : ℝ) + 1) ^ 2 + ((2 : ℝ) + 1) ^ 2 = 27 := by norm_num
    have h27 : (27 : ℝ) ^ (3 / 2 : ℝ) = 27 * (3 : ℝ) ^ (3 / 2 : ℝ) := by
      have h9 : (9 : ℝ) ^ (3 / 2 : ℝ) = 27 := by
        rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by positivity)]
        norm_num
      calc
        (27 : ℝ) ^ (3 / 2 : ℝ) = (9 * 3 : ℝ) ^ (3 / 2 : ℝ) := by norm_num
        _ = (9 : ℝ) ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by positivity) (by positivity)
        _ = 27 * (3 : ℝ) ^ (3 / 2 : ℝ) := by rw [h9]
    rw [hsum1, hsum2, h27]
    linarith [three_rpow_three_halves_gt_five]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hf_cont.continuousOn
    ⟨hf0_lt, hf2_gt⟩
  exact ⟨ex1Ray t, (mem_ellipse_iff).mpr ht⟩

/-- The true cubic $S_b$-hyperbola $H_{40}^{S_b}((1, 1, 1), (-1, -1, -1))$ is nonempty. -/
theorem hyperbola_euc3SbMetric_ex1_nonempty :
    (hyperbola euc3SbMetric ex1Focus1 ex1Focus2 40).Nonempty := by
  let f : ℝ → ℝ := fun t ↦
    |euc3SbMetric (ex1Ray t) (ex1Ray t) ex1Focus1 - euc3SbMetric (ex1Ray t) (ex1Ray t) ex1Focus2|
  have hf_cont : Continuous f :=
    ((continuous_euc3SbMetric_diag ex1Focus1).sub (continuous_euc3SbMetric_diag ex1Focus2)).abs
  have hf0_le : f 0 ≤ 40 := by
    dsimp [f]
    rw [euc3SbMetric_diag_coords, euc3SbMetric_diag_coords]
    simp only [ex1Ray_apply, ex1Focus1_apply, ex1Focus2_apply, zero_sub, neg_sq, one_pow,
      sub_neg_eq_add, zero_add, sub_self, abs_zero]
    norm_num
  have hf1_ge : 40 ≤ f 1 := by
    dsimp [f]
    have hex1 : ex1Ray 1 = ex1Focus1 := by
      ext i
      rw [ex1Ray_apply, ex1Focus1_apply]
    rw [hex1, isSbMetric_nine_euc3SbMetric.self ex1Focus1, zero_sub, abs_neg,
      abs_of_nonneg (isSbMetric_nine_euc3SbMetric.nonneg _ _ _), euc3SbMetric_diag_coords]
    simp only [ex1Focus1_apply, ex1Focus2_apply, sub_neg_eq_add]
    have hsum : ((1 : ℝ) + 1) ^ 2 + ((1 : ℝ) + 1) ^ 2 + ((1 : ℝ) + 1) ^ 2 = 12 := by norm_num
    rw [hsum]
    have h12 : (5 : ℝ) ≤ (12 : ℝ) ^ (3 / 2 : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hsq : ((12 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 5 ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlt.le 2
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at hsq
      norm_num at hsq
    linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn
    ⟨hf0_le, hf1_ge⟩
  exact ⟨ex1Ray t, (mem_hyperbola_iff).mpr ht⟩

/-- The true cubic $S_b$-Cassini curve $C_{40}^{S_b}((1, 1, 1), (-1, -1, -1))$ is nonempty. -/
theorem cassiniCurve_euc3SbMetric_ex1_nonempty :
    (cassiniCurve euc3SbMetric ex1Focus1 ex1Focus2 40).Nonempty := by
  let f : ℝ → ℝ := fun t ↦
    euc3SbMetric (ex1Ray t) (ex1Ray t) ex1Focus1 * euc3SbMetric (ex1Ray t) (ex1Ray t) ex1Focus2
  have hf_cont : Continuous f :=
    (continuous_euc3SbMetric_diag ex1Focus1).mul (continuous_euc3SbMetric_diag ex1Focus2)
  have hf1_le : f 1 ≤ 40 := by
    dsimp [f]
    have hex1 : ex1Ray 1 = ex1Focus1 := by
      ext i
      rw [ex1Ray_apply, ex1Focus1_apply]
    rw [hex1, isSbMetric_nine_euc3SbMetric.self ex1Focus1, zero_mul]
    norm_num
  have hf2_ge : 40 ≤ f 2 := by
    dsimp [f]
    rw [euc3SbMetric_diag_coords, euc3SbMetric_diag_coords]
    simp only [ex1Ray_apply, ex1Focus1_apply, ex1Focus2_apply, sub_neg_eq_add]
    have hsum1 : ((2 : ℝ) - 1) ^ 2 + ((2 : ℝ) - 1) ^ 2 + ((2 : ℝ) - 1) ^ 2 = 3 := by norm_num
    have hsum2 : ((2 : ℝ) + 1) ^ 2 + ((2 : ℝ) + 1) ^ 2 + ((2 : ℝ) + 1) ^ 2 = 27 := by norm_num
    rw [hsum1, hsum2]
    have h3 : (5 : ℝ) ≤ (3 : ℝ) ^ (3 / 2 : ℝ) := three_rpow_three_halves_gt_five.le
    have h27 : (5 : ℝ) ≤ (27 : ℝ) ^ (3 / 2 : ℝ) := by
      have h3le : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ (27 : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      linarith
    nlinarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hf_cont.continuousOn
    ⟨hf1_le, hf2_ge⟩
  exact ⟨ex1Ray t, (mem_cassiniCurve_iff).mpr ht⟩

/-- The true cubic $S_b$-Apollonius circle $A_{40}^{S_b}((1, 1, 1), (-1, -1, -1))$ is
nonempty. -/
theorem apolloniusCircle_euc3SbMetric_ex1_nonempty :
    (apolloniusCircle euc3SbMetric ex1Focus1 ex1Focus2 40).Nonempty := by
  let f : ℝ → ℝ := fun t ↦
    euc3SbMetric (ex1Ray t) (ex1Ray t) ex1Focus1 / euc3SbMetric (ex1Ray t) (ex1Ray t) ex1Focus2
  have hne : ∀ t ∈ Set.Icc (-3 / 4 : ℝ) 1, ex1Ray t ≠ ex1Focus2 := by
    intro t ht heq
    have h0 : ex1Ray t 0 = ex1Focus2 0 := congrArg (fun u ↦ u 0) heq
    rw [ex1Ray_apply, ex1Focus2_apply] at h0
    linarith [ht.1]
  have hf_cont : ContinuousOn f (Set.Icc (-3 / 4 : ℝ) 1) := by
    refine ContinuousOn.div (continuous_euc3SbMetric_diag ex1Focus1).continuousOn
      (continuous_euc3SbMetric_diag ex1Focus2).continuousOn fun t ht ↦ ?_
    exact (isSbMetric_nine_euc3SbMetric.pos_diag_of_ne (hne t ht)).ne'
  have hf1_le : f 1 ≤ 40 := by
    dsimp [f]
    have hex1 : ex1Ray 1 = ex1Focus1 := by
      ext i
      rw [ex1Ray_apply, ex1Focus1_apply]
    rw [hex1, isSbMetric_nine_euc3SbMetric.self ex1Focus1, zero_div]
    norm_num
  have hfm_ge : 40 ≤ f (-3 / 4) := by
    dsimp [f]
    rw [euc3SbMetric_diag_coords, euc3SbMetric_diag_coords]
    simp only [ex1Ray_apply, ex1Focus1_apply, ex1Focus2_apply, sub_neg_eq_add]
    have hsum1 : ((-3 / 4 : ℝ) - 1) ^ 2 + ((-3 / 4 : ℝ) - 1) ^ 2 + ((-3 / 4 : ℝ) - 1) ^ 2 =
        147 / 16 := by norm_num
    have hsum2 : ((-3 / 4 : ℝ) + 1) ^ 2 + ((-3 / 4 : ℝ) + 1) ^ 2 + ((-3 / 4 : ℝ) + 1) ^ 2 =
        3 / 16 := by norm_num
    rw [hsum1, hsum2, mul_div_mul_left _ _ (by norm_num : (8 : ℝ) ≠ 0),
      ← Real.div_rpow (by norm_num) (by norm_num)]
    have hdiv : (147 / 16 : ℝ) / (3 / 16) = 7 ^ (2 : ℕ) := by norm_num
    rw [hdiv, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  obtain ⟨t, ht_mem, ht⟩ := intermediate_value_Icc' (by norm_num : (-3 / 4 : ℝ) ≤ 1) hf_cont
    ⟨hf1_le, hfm_ge⟩
  exact ⟨ex1Ray t, (mem_apolloniusCircle_iff).mpr ⟨hne t ht_mem, ht⟩⟩

end Nonemptiness

/-! ### Disproofs of the Printed Coordinate Formulas -/

section PrintedDiscrepancies

/-- The coordinate set printed for the circle in `arXiv:2108.03516v1`. -/
def printedEx1Circle : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | |u 0 - 1| ^ 3 + |u 1 - 1| ^ 3 + |u 2 - 1| ^ 3 = 5}

/-- Definitional unfolding of `Papers.arxiv_2108_03516.printedEx1Circle`. -/
lemma printedEx1Circle_def :
    printedEx1Circle =
      {u : EuclideanSpace ℝ (Fin 3) | |u 0 - 1| ^ 3 + |u 1 - 1| ^ 3 + |u 2 - 1| ^ 3 = 5} := rfl

/-- Membership characterization of `Papers.arxiv_2108_03516.printedEx1Circle`. -/
@[scoped simp, scoped grind =]
lemma mem_printedEx1Circle_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ printedEx1Circle ↔ |u 0 - 1| ^ 3 + |u 1 - 1| ^ 3 + |u 2 - 1| ^ 3 = 5 := Iff.rfl

/-- The coordinate set printed for the closed disc in `arXiv:2108.03516v1`. -/
def printedEx1Disc : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | |u 0 - 1| ^ 3 + |u 1 - 1| ^ 3 + |u 2 - 1| ^ 3 ≤ 5}

/-- Definitional unfolding of `Papers.arxiv_2108_03516.printedEx1Disc`. -/
lemma printedEx1Disc_def :
    printedEx1Disc =
      {u : EuclideanSpace ℝ (Fin 3) | |u 0 - 1| ^ 3 + |u 1 - 1| ^ 3 + |u 2 - 1| ^ 3 ≤ 5} := rfl

/-- Membership characterization of `Papers.arxiv_2108_03516.printedEx1Disc`. -/
@[scoped simp, scoped grind =]
lemma mem_printedEx1Disc_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ printedEx1Disc ↔ |u 0 - 1| ^ 3 + |u 1 - 1| ^ 3 + |u 2 - 1| ^ 3 ≤ 5 := Iff.rfl

/-- The coordinate set printed for the ellipse in `arXiv:2108.03516v1`. -/
def printedEx1Ellipse : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | (|u 0 - 1| + |u 0 + 1|) ^ 3 + (|u 1 - 1| + |u 1 + 1|) ^ 3 +
    (|u 2 - 1| + |u 2 + 1|) ^ 3 ≤ 50}

/-- Definitional unfolding of `Papers.arxiv_2108_03516.printedEx1Ellipse`. -/
lemma printedEx1Ellipse_def :
    printedEx1Ellipse =
      {u : EuclideanSpace ℝ (Fin 3) |
        (|u 0 - 1| + |u 0 + 1|) ^ 3 + (|u 1 - 1| + |u 1 + 1|) ^ 3 +
          (|u 2 - 1| + |u 2 + 1|) ^ 3 ≤ 50} := rfl

/-- Membership characterization of `Papers.arxiv_2108_03516.printedEx1Ellipse`. -/
@[scoped simp, scoped grind =]
lemma mem_printedEx1Ellipse_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ printedEx1Ellipse ↔
      (|u 0 - 1| + |u 0 + 1|) ^ 3 + (|u 1 - 1| + |u 1 + 1|) ^ 3 +
        (|u 2 - 1| + |u 2 + 1|) ^ 3 ≤ 50 := Iff.rfl

/-- The coordinate set printed for the hyperbola in `arXiv:2108_03516v1`. -/
def printedEx1Hyperbola : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | |(|u 0 - 1| - |u 0 + 1|)| ^ 3 + |(|u 1 - 1| - |u 1 + 1|)| ^ 3 +
    |(|u 2 - 1| - |u 2 + 1|)| ^ 3 ≤ 5}

/-- Definitional unfolding of `Papers.arxiv_2108_03516.printedEx1Hyperbola`. -/
lemma printedEx1Hyperbola_def :
    printedEx1Hyperbola =
      {u : EuclideanSpace ℝ (Fin 3) |
        |(|u 0 - 1| - |u 0 + 1|)| ^ 3 + |(|u 1 - 1| - |u 1 + 1|)| ^ 3 +
          |(|u 2 - 1| - |u 2 + 1|)| ^ 3 ≤ 5} := rfl

/-- Membership characterization of `Papers.arxiv_2108_03516.printedEx1Hyperbola`. -/
@[scoped simp, scoped grind =]
lemma mem_printedEx1Hyperbola_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ printedEx1Hyperbola ↔
      |(|u 0 - 1| - |u 0 + 1|)| ^ 3 + |(|u 1 - 1| - |u 1 + 1|)| ^ 3 +
        |(|u 2 - 1| - |u 2 + 1|)| ^ 3 ≤ 5 := Iff.rfl

/-- The coordinate set printed for the Cassini curve in `arXiv:2108.03516v1`. -/
def printedEx1Cassini : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | (|u 0 - 1| * |u 0 + 1|) ^ 3 + (|u 1 - 1| * |u 1 + 1|) ^ 3 +
    (|u 2 - 1| * |u 2 + 1|) ^ 3 ≤ 5}

/-- Definitional unfolding of `Papers.arxiv_2108_03516.printedEx1Cassini`. -/
lemma printedEx1Cassini_def :
    printedEx1Cassini =
      {u : EuclideanSpace ℝ (Fin 3) |
        (|u 0 - 1| * |u 0 + 1|) ^ 3 + (|u 1 - 1| * |u 1 + 1|) ^ 3 +
          (|u 2 - 1| * |u 2 + 1|) ^ 3 ≤ 5} := rfl

/-- Membership characterization of `Papers.arxiv_2108_03516.printedEx1Cassini`. -/
@[scoped simp, scoped grind =]
lemma mem_printedEx1Cassini_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ printedEx1Cassini ↔
      (|u 0 - 1| * |u 0 + 1|) ^ 3 + (|u 1 - 1| * |u 1 + 1|) ^ 3 +
        (|u 2 - 1| * |u 2 + 1|) ^ 3 ≤ 5 := Iff.rfl

/-- The coordinate set printed for the Apollonius circle in `arXiv:2108.03516v1`, guarded away
from $u = (-1, -1, -1)$ where the denominator vanishes. -/
def printedEx1Apollonius : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | u ≠ ex1Focus2 ∧
    (|u 0 - 1| / |u 0 + 1|) ^ 3 + (|u 1 - 1| / |u 1 + 1|) ^ 3 +
      (|u 2 - 1| / |u 2 + 1|) ^ 3 ≤ 5}

/-- Definitional unfolding of `Papers.arxiv_2108_03516.printedEx1Apollonius`. -/
lemma printedEx1Apollonius_def :
    printedEx1Apollonius =
      {u : EuclideanSpace ℝ (Fin 3) | u ≠ ex1Focus2 ∧
        (|u 0 - 1| / |u 0 + 1|) ^ 3 + (|u 1 - 1| / |u 1 + 1|) ^ 3 +
          (|u 2 - 1| / |u 2 + 1|) ^ 3 ≤ 5} := rfl

/-- Membership characterization of `Papers.arxiv_2108_03516.printedEx1Apollonius`. -/
@[scoped simp, scoped grind =]
lemma mem_printedEx1Apollonius_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ printedEx1Apollonius ↔
      u ≠ ex1Focus2 ∧
        (|u 0 - 1| / |u 0 + 1|) ^ 3 + (|u 1 - 1| / |u 1 + 1|) ^ 3 +
          (|u 2 - 1| / |u 2 + 1|) ^ 3 ≤ 5 := Iff.rfl

/-- Disproof of the printed circle coordinate equation: the point
$(1 + (5 / 2)^{1 / 3}, 1 + (5 / 2)^{1 / 3}, 1)$ lies in `Papers.arxiv_2108_03516.printedEx1Circle`
but not in `SbMetric.circle euc3SbMetric ex1Focus1 40`. -/
theorem circle_euc3SbMetric_ne_printedEx1Circle :
    circle euc3SbMetric ex1Focus1 40 ≠ printedEx1Circle := by
  let c : ℝ := (5 / 2 : ℝ) ^ (1 / 3 : ℝ)
  let u : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1 + c, 1 + c, 1]
  have hc_pos : 0 < c := by positivity
  have hc_cube : c ^ 3 = 5 / 2 := by
    dsimp [c]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hmem_printed : u ∈ printedEx1Circle := by
    rw [mem_printedEx1Circle_iff]
    have h0 : u 0 = 1 + c := rfl
    have h1 : u 1 = 1 + c := rfl
    have h2 : u 2 = 1 := rfl
    rw [h0, h1, h2]
    simp only [add_sub_cancel_left, sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, abs_of_pos hc_pos, hc_cube]
    norm_num
  have hnot_true : u ∉ circle euc3SbMetric ex1Focus1 40 := by
    rw [mem_circle_euc3SbMetric_iff]
    have h0 : u 0 = 1 + c := rfl
    have h1 : u 1 = 1 + c := rfl
    have h2 : u 2 = 1 := rfl
    rw [h0, h1, h2, ex1Focus1_apply, ex1Focus1_apply, ex1Focus1_apply]
    intro heq
    have hpow : (2 * c ^ 2) ^ (3 / 2 : ℝ) = 5 := by
      have hsum : (1 + c - 1) ^ 2 + (1 + c - 1) ^ 2 + (1 - 1) ^ 2 = 2 * c ^ 2 := by ring
      rw [hsum] at heq
      linarith
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hpow
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at hsq
    norm_num at hsq
    have hlhs : (2 * c ^ 2) ^ 3 = 50 := by
      calc
        (2 * c ^ 2) ^ 3 = 8 * (c ^ 3) ^ 2 := by ring
        _ = 8 * (5 / 2) ^ 2 := by rw [hc_cube]
        _ = 50 := by norm_num
    linarith
  intro heq
  exact hnot_true (heq ▸ hmem_printed)

/-- Disproof of the printed disc coordinate inequality: $(2, 2, 2)$ lies in
`Papers.arxiv_2108_03516.printedEx1Disc` but not in `SbMetric.disc euc3SbMetric ex1Focus1 40`. -/
theorem disc_euc3SbMetric_ne_printedEx1Disc :
    disc euc3SbMetric ex1Focus1 40 ≠ printedEx1Disc := by
  let u : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![2, 2, 2]
  have hmem_printed : u ∈ printedEx1Disc := by
    rw [mem_printedEx1Disc_iff]
    have h0 : u 0 = 2 := rfl
    have h1 : u 1 = 2 := rfl
    have h2 : u 2 = 2 := rfl
    rw [h0, h1, h2]
    norm_num
  have hnot_true : u ∉ disc euc3SbMetric ex1Focus1 40 := by
    rw [mem_disc_euc3SbMetric_iff]
    have h0 : u 0 = 2 := rfl
    have h1 : u 1 = 2 := rfl
    have h2 : u 2 = 2 := rfl
    rw [h0, h1, h2, ex1Focus1_apply, ex1Focus1_apply, ex1Focus1_apply]
    intro hle
    have hpow : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 5 := by
      have hsum : ((2 : ℝ) - 1) ^ 2 + ((2 : ℝ) - 1) ^ 2 + ((2 : ℝ) - 1) ^ 2 = 3 := by norm_num
      rw [hsum] at hle
      linarith
    have hsq : ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 5 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpow 2
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at hsq
    norm_num at hsq
  intro heq
  exact hnot_true (heq ▸ hmem_printed)

/-- Disproof of the printed ellipse coordinate inequality: $(0, 0, 0)$ lies in
`Papers.arxiv_2108_03516.printedEx1Ellipse` but not in
`SbMetric.ellipse euc3SbMetric ex1Focus1 ex1Focus2 400`. -/
theorem ellipse_euc3SbMetric_ne_printedEx1Ellipse :
    ellipse euc3SbMetric ex1Focus1 ex1Focus2 400 ≠ printedEx1Ellipse := by
  have hmem_printed : (0 : EuclideanSpace ℝ (Fin 3)) ∈ printedEx1Ellipse := by
    rw [mem_printedEx1Ellipse_iff]
    norm_num
  have hnot_true :
      (0 : EuclideanSpace ℝ (Fin 3)) ∉ ellipse euc3SbMetric ex1Focus1 ex1Focus2 400 := by
    rw [mem_ellipse_euc3SbMetric_iff]
    simp only [PiLp.zero_apply, ex1Focus1_apply, ex1Focus2_apply, zero_sub, neg_sq, one_pow,
      sub_neg_eq_add, zero_add]
    intro heq
    have hpow : (3 : ℝ) ^ (3 / 2 : ℝ) = 25 := by linarith
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hpow
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at hsq
    norm_num at hsq
  intro heq
  exact hnot_true (heq ▸ hmem_printed)

/-- Disproof of the printed hyperbola coordinate inequality: $(0, 0, 0)$ lies in
`Papers.arxiv_2108_03516.printedEx1Hyperbola` but not in
`SbMetric.hyperbola euc3SbMetric ex1Focus1 ex1Focus2 40`. -/
theorem hyperbola_euc3SbMetric_ne_printedEx1Hyperbola :
    hyperbola euc3SbMetric ex1Focus1 ex1Focus2 40 ≠ printedEx1Hyperbola := by
  have hmem_printed : (0 : EuclideanSpace ℝ (Fin 3)) ∈ printedEx1Hyperbola := by
    rw [mem_printedEx1Hyperbola_iff]
    norm_num
  have hnot_true :
      (0 : EuclideanSpace ℝ (Fin 3)) ∉ hyperbola euc3SbMetric ex1Focus1 ex1Focus2 40 := by
    rw [mem_hyperbola_euc3SbMetric_iff]
    simp only [PiLp.zero_apply, ex1Focus1_apply, ex1Focus2_apply, zero_sub, neg_sq, one_pow,
      sub_neg_eq_add, zero_add, sub_self, abs_zero]
    norm_num
  intro heq
  exact hnot_true (heq ▸ hmem_printed)

/-- Disproof of the printed Cassini curve coordinate inequality: $(1, 1, 1)$ lies in
`Papers.arxiv_2108_03516.printedEx1Cassini` but not in
`SbMetric.cassiniCurve euc3SbMetric ex1Focus1 ex1Focus2 40`. -/
theorem cassiniCurve_euc3SbMetric_ne_printedEx1Cassini :
    cassiniCurve euc3SbMetric ex1Focus1 ex1Focus2 40 ≠ printedEx1Cassini := by
  have hmem_printed : ex1Focus1 ∈ printedEx1Cassini := by
    rw [mem_printedEx1Cassini_iff, ex1Focus1_apply, ex1Focus1_apply, ex1Focus1_apply]
    norm_num
  have hnot_true : ex1Focus1 ∉ cassiniCurve euc3SbMetric ex1Focus1 ex1Focus2 40 := by
    rw [mem_cassiniCurve_iff, isSbMetric_nine_euc3SbMetric.self ex1Focus1, zero_mul]
    norm_num
  intro heq
  exact hnot_true (heq ▸ hmem_printed)

/-- Disproof of the printed Apollonius circle coordinate inequality: $(1, 1, 1)$ lies in
`Papers.arxiv_2108_03516.printedEx1Apollonius` but not in
`SbMetric.apolloniusCircle euc3SbMetric ex1Focus1 ex1Focus2 40`. -/
theorem apolloniusCircle_euc3SbMetric_ne_printedEx1Apollonius :
    apolloniusCircle euc3SbMetric ex1Focus1 ex1Focus2 40 ≠ printedEx1Apollonius := by
  have hmem_printed : ex1Focus1 ∈ printedEx1Apollonius := by
    rw [mem_printedEx1Apollonius_iff]
    refine ⟨ex1Focus1_ne_ex1Focus2, ?_⟩
    rw [ex1Focus1_apply, ex1Focus1_apply, ex1Focus1_apply]
    norm_num
  have hnot_true : ex1Focus1 ∉ apolloniusCircle euc3SbMetric ex1Focus1 ex1Focus2 40 := by
    rw [mem_apolloniusCircle_iff]
    intro ⟨_, hdiv⟩
    rw [isSbMetric_nine_euc3SbMetric.self ex1Focus1, zero_div] at hdiv
    norm_num at hdiv
  intro heq
  exact hnot_true (heq ▸ hmem_printed)

/-- Disproof of the unguarded printed Apollonius coordinate inequality (omitting `u ≠ ex1Focus2`):
$(1, 1, 1)$ satisfies the inequality while failing the true Apollonius ratio $40$. -/
theorem apolloniusCircle_euc3SbMetric_ne_unguardedEx1Apollonius :
    apolloniusCircle euc3SbMetric ex1Focus1 ex1Focus2 40 ≠
      {u : EuclideanSpace ℝ (Fin 3) |
        (|u 0 - 1| / |u 0 + 1|) ^ 3 + (|u 1 - 1| / |u 1 + 1|) ^ 3 +
          (|u 2 - 1| / |u 2 + 1|) ^ 3 ≤ 5} := by
  have hmem_printed : ex1Focus1 ∈
      {u : EuclideanSpace ℝ (Fin 3) |
        (|u 0 - 1| / |u 0 + 1|) ^ 3 + (|u 1 - 1| / |u 1 + 1|) ^ 3 +
          (|u 2 - 1| / |u 2 + 1|) ^ 3 ≤ 5} := by
    change (|ex1Focus1 0 - 1| / |ex1Focus1 0 + 1|) ^ 3 +
        (|ex1Focus1 1 - 1| / |ex1Focus1 1 + 1|) ^ 3 +
        (|ex1Focus1 2 - 1| / |ex1Focus1 2 + 1|) ^ 3 ≤ 5
    rw [ex1Focus1_apply, ex1Focus1_apply, ex1Focus1_apply]
    norm_num
  have hnot_true : ex1Focus1 ∉ apolloniusCircle euc3SbMetric ex1Focus1 ex1Focus2 40 := by
    rw [mem_apolloniusCircle_iff]
    intro ⟨_, hdiv⟩
    rw [isSbMetric_nine_euc3SbMetric.self ex1Focus1, zero_div] at hdiv
    norm_num at hdiv
  intro heq
  exact hnot_true (heq ▸ hmem_printed)

end PrintedDiscrepancies

end Papers.arxiv_2108_03516

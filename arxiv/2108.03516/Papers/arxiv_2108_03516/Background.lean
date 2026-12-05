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

/-!
# Preliminaries on $b$-Metric, $S$-Metric, and $S_b$-Metric Spaces

This module formalizes the Section 1 preliminaries and Section 2 geometric figure definitions from
Hülya Aytimur and Nihal Taş, *A Geometric Interpretation to Fixed-Point Theory on $S_b$-Metric
Spaces* (`arXiv:2108.03516v1`, `fixed_figure_Sb_metric.tex`), reusing the definitions and
witnesses from `PaperLib.Topology.MetricSpace.SbMetricSpace`:

1. **$b$-metrics, $S$-metrics, $S_b$-metrics, and diagonal symmetry**: `BMetric.IsBMetric`,
   `SbMetric.IsSMetric`, `SbMetric.IsSbMetric`, and `SbMetric.IsSymmetric`, together with the
   separating witness `SbMetric.realSqSbMetric` on $\mathbb{R}$ ($b = 4$, failing to be an
   $S$-metric).
2. **Bidirectional bridges between $b$-metrics and $S_b$-metrics**: the induced diagonal function
   `SbMetric.inducedBMetric` ($d(x, y) = S(x, x, y)$) of a diagonally symmetric $S_b$-metric (which
   is a $b$-metric with constant $\frac{3}{2} b$, and not in general with the same constant $b$),
   and the canonical ternary extension `SbMetric.ofBMetric` ($S_d(x, y, z) = d(x, z) + d(y, z)$) of
   a $b$-metric.
3. **Geometric figures and fixed figures**: `SbMetric.circle`, `SbMetric.disc`, `SbMetric.ellipse`,
   `SbMetric.hyperbola`, `SbMetric.cassiniCurve`, `SbMetric.apolloniusCircle`, and
   `SbMetric.IsFixedFigure`, along with basic containment and focal separation properties used in
   Section 2.

## Main declarations

- `Papers.arxiv_2108_03516.isSbMetric_four_realSqSbMetric_and_not_isSMetric`
- `Papers.arxiv_2108_03516.inducedBMetric_isBMetric_of_isSymmetric`
- `Papers.arxiv_2108_03516.inducedBMetric_isBMetric_three_halves_of_isSymmetric`
- `Papers.arxiv_2108_03516.not_always_same_const_inducedBMetric`
- `Papers.arxiv_2108_03516.ofBMetric_isSbMetric`
- `Papers.arxiv_2108_03516.fixedFigure_disc_implies_circle`
- `Papers.arxiv_2108_03516.apolloniusCircle_mem_ne_snd`
- `Papers.arxiv_2108_03516.ellipse_mem_ne_foci_of_pos`
- `Papers.arxiv_2108_03516.cassiniCurve_mem_ne_foci_of_pos`
- `Papers.arxiv_2108_03516.isFixedFigure_iff_forall_fixed`

## Source correspondence

Formalizes `arXiv:2108.03516v1` (`fixed_figure_Sb_metric.tex`):
- Section 1:
  - Definition 1.1 (lines 102–115): `BMetric.IsBMetric`.
  - Definition 1.2 (lines 117–128): `SbMetric.IsSMetric`.
  - Definition 1.3 (lines 130–141): `SbMetric.IsSbMetric` (and `SbMetric.IsSymmetric`).
  - Example 1.1 (lines 147–165): `SbMetric.realSqSbMetric`,
    `Papers.arxiv_2108_03516.isSbMetric_four_realSqSbMetric_and_not_isSMetric`.
  - Lemma 1.1 (lines 170–178): `SbMetric.inducedBMetric`,
    `Papers.arxiv_2108_03516.inducedBMetric_isBMetric_of_isSymmetric`,
    `Papers.arxiv_2108_03516.inducedBMetric_isBMetric_three_halves_of_isSymmetric`,
    `Papers.arxiv_2108_03516.not_always_same_const_inducedBMetric`.
  - Lemma 1.2 (lines 180–188): `SbMetric.ofBMetric`,
    `Papers.arxiv_2108_03516.ofBMetric_isSbMetric`.
  - Definition 1.4 (lines 200–207): `SbMetric.circle`.
  - Definition 1.5 (lines 209–215): `SbMetric.IsFixedFigure` on `SbMetric.circle`,
    `Papers.arxiv_2108_03516.isFixedFigure_iff_forall_fixed`.
- Section 2:
  - Definition 2.1 (lines 242–277): `SbMetric.disc`, `SbMetric.ellipse`, `SbMetric.hyperbola`,
    `SbMetric.cassiniCurve`, `SbMetric.apolloniusCircle`, together with
    `Papers.arxiv_2108_03516.fixedFigure_disc_implies_circle`,
    `Papers.arxiv_2108_03516.apolloniusCircle_mem_ne_snd`,
    `Papers.arxiv_2108_03516.ellipse_mem_ne_foci_of_pos`,
    `Papers.arxiv_2108_03516.cassiniCurve_mem_ne_foci_of_pos`.
  - Definition 2.2 (lines 476–481): `SbMetric.IsFixedFigure`,
    `SbMetric.isFixedFigure_iff_subset_fixedPoints`,
    `Papers.arxiv_2108_03516.isFixedFigure_iff_forall_fixed`.
-/

@[expose] public section

namespace Papers.arxiv_2108_03516

open PaperLib
open SbMetric

/-! ### Separating Witness and $b$-Metric / $S_b$-Metric Bridges -/

/-- On $\mathbb{R}$, the scaled squared perimeter `SbMetric.realSqSbMetric` is an $S_b$-metric
with constant $b = 4$, yet fails to be an $S$-metric. -/
theorem isSbMetric_four_realSqSbMetric_and_not_isSMetric :
    IsSbMetric 4 realSqSbMetric ∧ ¬ IsSMetric realSqSbMetric :=
  ⟨isSbMetric_four_realSqSbMetric, not_isSMetric_realSqSbMetric⟩

/-- For any diagonally symmetric $S_b$-metric $S$ with constant $b$, the induced diagonal function
`SbMetric.inducedBMetric S` is a $b$-metric on $X$. -/
theorem inducedBMetric_isBMetric_of_isSymmetric {X : Type*} {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) (hSymm : IsSymmetric S) :
    ∃ s, BMetric.IsBMetric s (inducedBMetric S) :=
  hS.exists_isBMetric hSymm

/-- For any diagonally symmetric $S_b$-metric $S$ with constant $b$, the induced diagonal function
`SbMetric.inducedBMetric S` is a $b$-metric with constant $\frac{3}{2} b$. -/
theorem inducedBMetric_isBMetric_three_halves_of_isSymmetric {X : Type*} {b : ℝ}
    {S : X → X → X → ℝ} (hS : IsSbMetric b S) (hSymm : IsSymmetric S) :
    BMetric.IsBMetric (3 / 2 * b) (inducedBMetric S) :=
  hS.isBMetric_three_halves_mul hSymm

/-- For every $b \ge 1$, there exists a diagonally symmetric $S_b$-metric on `Fin 3` with constant
$b$ whose induced diagonal function `SbMetric.inducedBMetric S` is not a $b$-metric with the same
constant $b$. -/
theorem not_always_same_const_inducedBMetric (b : ℝ) (hb : 1 ≤ b) :
    ∃ (S : Fin 3 → Fin 3 → Fin 3 → ℝ),
      IsSbMetric b S ∧ IsSymmetric S ∧ ¬ BMetric.IsBMetric b (inducedBMetric S) :=
  ⟨threePtScaledSbMetric b, isSbMetric_threePtScaledSbMetric hb,
    isSymmetric_threePtScaledSbMetric b, not_isBMetric_same_const_threePtScaledSbMetric hb⟩

/-- Every $b$-metric $d$ with constant $b$ induces an $S_b$-metric `SbMetric.ofBMetric d` with
constant $b$. -/
theorem ofBMetric_isSbMetric {X : Type*} {b : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric b d) : IsSbMetric b (ofBMetric d) :=
  isSbMetric_ofBMetric hd

/-! ### Geometric Figure Relationships -/

/-- Every self-map fixing the closed disc `SbMetric.disc S x₀ r` also fixes the circle
`SbMetric.circle S x₀ r`. -/
theorem fixedFigure_disc_implies_circle {X : Type*} {S : X → X → X → ℝ} {f : X → X}
    {x₀ : X} {r : ℝ} (h : IsFixedFigure f (disc S x₀ r)) :
    IsFixedFigure f (circle S x₀ r) :=
  h.circle_of_disc

/-- Any point on the Apollonius circle `SbMetric.apolloniusCircle S x₁ x₂ r` is distinct from the
second focus $x_2$. -/
theorem apolloniusCircle_mem_ne_snd {X : Type*} {S : X → X → X → ℝ} {x₁ x₂ x : X} {r : ℝ}
    (hx : x ∈ apolloniusCircle S x₁ x₂ r) : x ≠ x₂ :=
  (mem_apolloniusCircle_iff.mp hx).1

/-- In any $S_b$-metric space, a point lying on an ellipse `SbMetric.ellipse S x₁ x₂ r` of
strictly positive parameter $r > 0$ cannot coincide with both foci $x_1$ and $x_2$
simultaneously. -/
theorem ellipse_mem_ne_foci_of_pos {X : Type*} {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) {x₁ x₂ x : X} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ ellipse S x₁ x₂ r) : x ≠ x₁ ∨ x ≠ x₂ := by
  by_contra h
  have h1 : x = x₁ := Classical.byContradiction fun hne ↦ h (Or.inl hne)
  have h2 : x = x₂ := Classical.byContradiction fun hne ↦ h (Or.inr hne)
  have h10 : S x x x₁ = 0 := h1 ▸ hS.self x
  have h20 : S x x x₂ = 0 := h2 ▸ hS.self x
  have h0 : S x x x₁ + S x x x₂ = 0 := by rw [h10, h20, add_zero]
  exact hr.ne' ((mem_ellipse_iff.mp hx).symm.trans h0)

/-- In any $S_b$-metric space, every point on a Cassini curve `SbMetric.cassiniCurve S x₁ x₂ r`
of strictly positive parameter $r > 0$ is distinct from both foci $x_1$ and $x_2$. -/
theorem cassiniCurve_mem_ne_foci_of_pos {X : Type*} {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) {x₁ x₂ x : X} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ cassiniCurve S x₁ x₂ r) : x ≠ x₁ ∧ x ≠ x₂ := by
  have hmul : S x x x₁ * S x x x₂ = r := mem_cassiniCurve_iff.mp hx
  refine ⟨?_, ?_⟩
  · intro h1
    have h10 : S x x x₁ = 0 := h1 ▸ hS.self x
    rw [h10, zero_mul] at hmul
    exact hr.ne' hmul.symm
  · intro h2
    have h20 : S x x x₂ = 0 := h2 ▸ hS.self x
    rw [h20, mul_zero] at hmul
    exact hr.ne' hmul.symm

/-- A subset $F \subseteq X$ is a fixed figure of $f : X \to X$ if and only if $f(x) = x$ for
every $x \in F$. -/
theorem isFixedFigure_iff_forall_fixed {X : Type*} {f : X → X} {F : Set X} :
    IsFixedFigure f F ↔ ∀ x ∈ F, f x = x :=
  isFixedFigure_iff

end Papers.arxiv_2108_03516

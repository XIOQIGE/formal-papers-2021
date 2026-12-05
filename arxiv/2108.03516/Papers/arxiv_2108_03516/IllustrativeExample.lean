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

public import Papers.arxiv_2108_03516.FixedFigureTheorems

/-!
# Illustrative Fixed-Figure Example on a Subset of $\mathbb{R}$

This module formalizes the illustrative example on a subset of $\mathbb{R}$ from Section 2 of
Hülya Aytimur and Nihal Taş, *A Geometric Interpretation to Fixed-Point Theory on $S_b$-Metric
Spaces* (`arXiv:2108.03516v1`, `fixed_figure_Sb_metric.tex`):

1. **Ambient $S$-metric space (`Papers.arxiv_2108_03516.ex2Space`,
   `Papers.arxiv_2108_03516.ex2SMetric`)**: the subset
   $X = [-1, 1] \cup \{-7, -\sqrt{2}, \sqrt{2}, 7 / 3, 7, 8, 21\} \subseteq \mathbb{R}$ equipped
   with the restriction of `SbMetric.absLinearSMetric`, which is an $S$-metric (and hence an
   $S_b$-metric with constant $b = 1$).
2. **Self-map, control function, and displacement radius (`Papers.arxiv_2108_03516.ex2Map`,
   `Papers.arxiv_2108_03516.ex2Phi`, `Papers.arxiv_2108_03516.fixedRadius_ex2SMetric_ex2Map`)**: the
   map sending $8 \mapsto 7$ and fixing every point of $X \setminus \{8\}$, paired with
   $\varphi(t) = t + 1$, giving minimal non-fixed displacement radius $r = 2$.
3. **Jleli–Samet contractions and fixed-figure conclusions**: proofs that
   `Papers.arxiv_2108_03516.ex2Map` satisfies all five Jleli–Samet contraction conditions (disc at
   $0$ with $\alpha = 1 / 2$, ellipse at $(-1 / 2, 1 / 2)$ with $\alpha = 1 / 2$, hyperbola at
   $(-1, 1)$ with $\alpha = 9 / 10$, Cassini curve at $(-1, 1)$ with $\alpha = 1 / 2$, and
   Apollonius circle at $(-7, 7)$ with $\alpha = 1 / 2$), together with the resulting fixed-figure
   theorems at $r = 2$.
4. **Exact figure identifications and Cassini curve discrepancy**: explicit characterizations of
   all five figures at $r = 2$ (plus the Cassini curve at $r = 4$), and a Lean disproof showing
   that the true Cassini curve $C_2^{S_b}(-1, 1) = \{-1 / \sqrt{2}, 1 / \sqrt{2}\}$ differs from
   the printed set $\{-\sqrt{2}, 0, \sqrt{2}\}$.

## Main declarations

- `Papers.arxiv_2108_03516.ex2SpaceSet`, `Papers.arxiv_2108_03516.ex2Space`,
  `Papers.arxiv_2108_03516.ex2Zero`, `Papers.arxiv_2108_03516.ex2NegHalf`,
  `Papers.arxiv_2108_03516.ex2PosHalf`, `Papers.arxiv_2108_03516.ex2NegOne`,
  `Papers.arxiv_2108_03516.ex2PosOne`, `Papers.arxiv_2108_03516.ex2NegSeven`,
  `Papers.arxiv_2108_03516.ex2PosSeven`, `Papers.arxiv_2108_03516.ex2Seven`,
  `Papers.arxiv_2108_03516.ex2Eight`.
- `Papers.arxiv_2108_03516.ex2SMetric`, `Papers.arxiv_2108_03516.ex2SMetric_diag`,
  `Papers.arxiv_2108_03516.isSMetric_ex2SMetric`,
  `Papers.arxiv_2108_03516.isSbMetric_one_ex2SMetric`.
- `Papers.arxiv_2108_03516.ex2Map`, `Papers.arxiv_2108_03516.ex2Map_eight`,
  `Papers.arxiv_2108_03516.ex2Map_of_ne`, `Papers.arxiv_2108_03516.ex2Map_ne_self_iff`,
  `Papers.arxiv_2108_03516.ex2Phi`, `Papers.arxiv_2108_03516.isJleliSametFunction_ex2Phi`,
  `Papers.arxiv_2108_03516.fixedRadius_ex2SMetric_ex2Map`.
- `Papers.arxiv_2108_03516.isJleliSametDiscContractionAt_ex2Map`,
  `Papers.arxiv_2108_03516.isJleliSametDiscContraction_ex2Map`,
  `Papers.arxiv_2108_03516.isJleliSametEllipseContractionAt_ex2Map`,
  `Papers.arxiv_2108_03516.isJleliSametEllipseContraction_ex2Map`,
  `Papers.arxiv_2108_03516.isJleliSametHyperbolaContractionAt_ex2Map`,
  `Papers.arxiv_2108_03516.isJleliSametHyperbolaContraction_ex2Map`,
  `Papers.arxiv_2108_03516.isJleliSametCassiniContractionAt_ex2Map`,
  `Papers.arxiv_2108_03516.isJleliSametCassiniContraction_ex2Map`,
  `Papers.arxiv_2108_03516.isJleliSametApolloniusContractionAt_ex2Map`,
  `Papers.arxiv_2108_03516.isJleliSametApolloniusContraction_ex2Map`.
- `Papers.arxiv_2108_03516.image_disc_ex2SMetric_eq`,
  `Papers.arxiv_2108_03516.image_ellipse_ex2SMetric_eq`,
  `Papers.arxiv_2108_03516.image_hyperbola_ex2SMetric_eq`,
  `Papers.arxiv_2108_03516.image_cassiniCurve_ex2SMetric_eq`,
  `Papers.arxiv_2108_03516.image_cassiniCurve_four_ex2SMetric_eq`,
  `Papers.arxiv_2108_03516.image_apolloniusCircle_ex2SMetric_eq`,
  `Papers.arxiv_2108_03516.image_cassiniCurve_ex2SMetric_ne_printed`,
  `Papers.arxiv_2108_03516.cassiniCurve_ex2SMetric_discrepancy_witnesses`,
  `Papers.arxiv_2108_03516.ex2_figures_nonempty`.
- `Papers.arxiv_2108_03516.isFixedFigure_disc_ex2Map`,
  `Papers.arxiv_2108_03516.isFixedFigure_ellipse_ex2Map`,
  `Papers.arxiv_2108_03516.isFixedFigure_hyperbola_ex2Map`,
  `Papers.arxiv_2108_03516.isFixedFigure_cassiniCurve_ex2Map`,
  `Papers.arxiv_2108_03516.isFixedFigure_apolloniusCircle_ex2Map`.

## Source correspondence

- `fixed_figure_Sb_metric.tex` (`arXiv:2108.03516v1`), Example 2.2 (lines 776–827):
  - Lines 777–788: `Papers.arxiv_2108_03516.ex2SpaceSet`, `Papers.arxiv_2108_03516.ex2Space`,
    `Papers.arxiv_2108_03516.ex2SMetric`, `Papers.arxiv_2108_03516.isSMetric_ex2SMetric`,
    `Papers.arxiv_2108_03516.isSbMetric_one_ex2SMetric`.
  - Lines 788–802: `Papers.arxiv_2108_03516.ex2Map`, `Papers.arxiv_2108_03516.ex2Phi`,
    `Papers.arxiv_2108_03516.isJleliSametFunction_ex2Phi`,
    `Papers.arxiv_2108_03516.fixedRadius_ex2SMetric_ex2Map`.
  - Lines 804–806 (disc): `Papers.arxiv_2108_03516.isJleliSametDiscContractionAt_ex2Map`,
    `Papers.arxiv_2108_03516.isJleliSametDiscContraction_ex2Map`,
    `Papers.arxiv_2108_03516.image_disc_ex2SMetric_eq`,
    `Papers.arxiv_2108_03516.isFixedFigure_disc_ex2Map`.
  - Lines 808–811 (ellipse): `Papers.arxiv_2108_03516.isJleliSametEllipseContractionAt_ex2Map`,
    `Papers.arxiv_2108_03516.isJleliSametEllipseContraction_ex2Map`,
    `Papers.arxiv_2108_03516.image_ellipse_ex2SMetric_eq`,
    `Papers.arxiv_2108_03516.isFixedFigure_ellipse_ex2Map`.
  - Lines 813–816 (hyperbola): `Papers.arxiv_2108_03516.isJleliSametHyperbolaContractionAt_ex2Map`,
    `Papers.arxiv_2108_03516.isJleliSametHyperbolaContraction_ex2Map`,
    `Papers.arxiv_2108_03516.image_hyperbola_ex2SMetric_eq`,
    `Papers.arxiv_2108_03516.isFixedFigure_hyperbola_ex2Map`.
  - Lines 818–821 (Cassini curve):
    `Papers.arxiv_2108_03516.isJleliSametCassiniContractionAt_ex2Map`,
    `Papers.arxiv_2108_03516.isJleliSametCassiniContraction_ex2Map`,
    `Papers.arxiv_2108_03516.image_cassiniCurve_ex2SMetric_eq`,
    `Papers.arxiv_2108_03516.image_cassiniCurve_four_ex2SMetric_eq`,
    `Papers.arxiv_2108_03516.image_cassiniCurve_ex2SMetric_ne_printed`,
    `Papers.arxiv_2108_03516.isFixedFigure_cassiniCurve_ex2Map`.
  - Lines 823–826 (Apollonius circle):
    `Papers.arxiv_2108_03516.isJleliSametApolloniusContractionAt_ex2Map`,
    `Papers.arxiv_2108_03516.isJleliSametApolloniusContraction_ex2Map`,
    `Papers.arxiv_2108_03516.image_apolloniusCircle_ex2SMetric_eq`,
    `Papers.arxiv_2108_03516.isFixedFigure_apolloniusCircle_ex2Map`.

## Formalization notes

- In `fixed_figure_Sb_metric.tex` (`arXiv:2108.03516v1`), Example 2.2 (lines 818–821) states that
  the Cassini curve of parameter $r = 2$ with foci $-1$ and $1$ is
  $C_2^{S_b}(-1, 1) = \{-\sqrt{2}, 0, \sqrt{2}\}$. Because $S(x, x, y) = 2 |x - y|$ on
  $\mathbb{R}$, one has $S(x, x, -1) S(x, x, 1) = 4 |x^2 - 1|$, so the true Cassini curve in $X$
  at $r = 2$ is $\{-1 / \sqrt{2}, 1 / \sqrt{2}\}$
  (`Papers.arxiv_2108_03516.image_cassiniCurve_ex2SMetric_eq`), whereas $\{-\sqrt{2}, 0, \sqrt{2}\}$
  is instead the Cassini curve at $r = 4$
  (`Papers.arxiv_2108_03516.image_cassiniCurve_four_ex2SMetric_eq`). At $x = 0$, the product is
  $4 \ne 2$, while $1 / \sqrt{2} \in [-1, 1] \subseteq X$ lies in $C_2^{S_b}(-1, 1)$ and not in
  $\{-\sqrt{2}, 0, \sqrt{2}\}$ (`Papers.arxiv_2108_03516.image_cassiniCurve_ex2SMetric_ne_printed`).
-/

@[expose] public section

namespace Papers.arxiv_2108_03516

open PaperLib
open SbMetric

/-! ### Underlying Space, Metric, Mapping, and Control Function -/

section SpaceAndMetric

/-- Underlying subset $X = [-1, 1] \cup \{-7, -\sqrt{2}, \sqrt{2}, \frac{7}{3}, 7, 8, 21\}$ of
$\mathbb{R}$. -/
noncomputable def ex2SpaceSet : Set ℝ :=
  Set.Icc (-1 : ℝ) 1 ∪ {-7, -Real.sqrt 2, Real.sqrt 2, 7 / 3, 7, 8, 21}

/-- Definitional unfolding of `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
lemma ex2SpaceSet_def :
    ex2SpaceSet = Set.Icc (-1 : ℝ) 1 ∪ {-7, -Real.sqrt 2, Real.sqrt 2, 7 / 3, 7, 8, 21} := rfl

/-- Membership characterization of `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
@[scoped simp, scoped grind =]
lemma mem_ex2SpaceSet_iff {x : ℝ} :
    x ∈ ex2SpaceSet ↔
      (-1 ≤ x ∧ x ≤ 1) ∨ x = -7 ∨ x = -Real.sqrt 2 ∨ x = Real.sqrt 2 ∨
        x = 7 / 3 ∨ x = 7 ∨ x = 8 ∨ x = 21 := by
  simp only [ex2SpaceSet_def, Set.mem_union, Set.mem_Icc, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- The carrier subtype $X = [-1, 1] \cup \{-7, -\sqrt{2}, \sqrt{2}, \frac{7}{3}, 7, 8, 21\}$ of
$\mathbb{R}$. -/
abbrev ex2Space : Type := ex2SpaceSet

private lemma one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 :=
  Real.le_sqrt_of_sq_le (by norm_num)

private lemma inv_sqrt_two_le_one : (1 : ℝ) / Real.sqrt 2 ≤ 1 :=
  div_le_self zero_le_one one_le_sqrt_two

/-- Membership of $-7$ in `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
lemma neg_seven_mem_ex2SpaceSet : (-7 : ℝ) ∈ ex2SpaceSet :=
  mem_ex2SpaceSet_iff.mpr (Or.inr (Or.inl rfl))

/-- Membership of $-1$ in `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
lemma neg_one_mem_ex2SpaceSet : (-1 : ℝ) ∈ ex2SpaceSet :=
  mem_ex2SpaceSet_iff.mpr (Or.inl (by constructor <;> norm_num))

/-- Membership of $-1 / 2$ in `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
lemma neg_half_mem_ex2SpaceSet : (-1 / 2 : ℝ) ∈ ex2SpaceSet :=
  mem_ex2SpaceSet_iff.mpr (Or.inl (by constructor <;> norm_num))

/-- Membership of $-1 / \sqrt{2}$ in `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
lemma neg_inv_sqrt_two_mem_ex2SpaceSet : (-1 / Real.sqrt 2 : ℝ) ∈ ex2SpaceSet := by
  refine mem_ex2SpaceSet_iff.mpr (Or.inl ⟨?_, ?_⟩)
  · rw [neg_div]
    linarith [inv_sqrt_two_le_one]
  · have hnn : 0 ≤ 1 / Real.sqrt 2 := by positivity
    rw [neg_div]
    linarith

/-- Membership of $0$ in `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
lemma zero_mem_ex2SpaceSet : (0 : ℝ) ∈ ex2SpaceSet :=
  mem_ex2SpaceSet_iff.mpr (Or.inl (by constructor <;> norm_num))

/-- Membership of $1 / \sqrt{2}$ in `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
lemma inv_sqrt_two_mem_ex2SpaceSet : (1 / Real.sqrt 2 : ℝ) ∈ ex2SpaceSet := by
  have hnn : (0 : ℝ) ≤ 1 / Real.sqrt 2 := div_nonneg zero_le_one (Real.sqrt_nonneg 2)
  exact mem_ex2SpaceSet_iff.mpr (Or.inl ⟨by linarith, inv_sqrt_two_le_one⟩)

/-- Membership of $1 / 2$ in `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
lemma half_mem_ex2SpaceSet : (1 / 2 : ℝ) ∈ ex2SpaceSet :=
  mem_ex2SpaceSet_iff.mpr (Or.inl (by constructor <;> norm_num))

/-- Membership of $1$ in `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
lemma one_mem_ex2SpaceSet : (1 : ℝ) ∈ ex2SpaceSet :=
  mem_ex2SpaceSet_iff.mpr (Or.inl (by constructor <;> norm_num))

/-- Membership of $-\sqrt{2}$ in `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
lemma neg_sqrt_two_mem_ex2SpaceSet : (-Real.sqrt 2 : ℝ) ∈ ex2SpaceSet :=
  mem_ex2SpaceSet_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))

/-- Membership of $\sqrt{2}$ in `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
lemma sqrt_two_mem_ex2SpaceSet : (Real.sqrt 2 : ℝ) ∈ ex2SpaceSet :=
  mem_ex2SpaceSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

/-- Membership of $7 / 3$ in `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
lemma seven_thirds_mem_ex2SpaceSet : (7 / 3 : ℝ) ∈ ex2SpaceSet :=
  mem_ex2SpaceSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-- Membership of $7$ in `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
lemma seven_mem_ex2SpaceSet : (7 : ℝ) ∈ ex2SpaceSet :=
  mem_ex2SpaceSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

/-- Membership of $8$ in `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
lemma eight_mem_ex2SpaceSet : (8 : ℝ) ∈ ex2SpaceSet :=
  mem_ex2SpaceSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))

/-- Membership of $21$ in `Papers.arxiv_2108_03516.ex2SpaceSet`. -/
lemma twenty_one_mem_ex2SpaceSet : (21 : ℝ) ∈ ex2SpaceSet :=
  mem_ex2SpaceSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

/-- Point $0 \in \mathrm{ex2Space}$. -/
def ex2Zero : ex2Space := ⟨0, zero_mem_ex2SpaceSet⟩

/-- Point $-1 / 2 \in \mathrm{ex2Space}$. -/
noncomputable def ex2NegHalf : ex2Space := ⟨-1 / 2, neg_half_mem_ex2SpaceSet⟩

/-- Point $1 / 2 \in \mathrm{ex2Space}$. -/
noncomputable def ex2PosHalf : ex2Space := ⟨1 / 2, half_mem_ex2SpaceSet⟩

/-- Point $-1 \in \mathrm{ex2Space}$. -/
def ex2NegOne : ex2Space := ⟨-1, neg_one_mem_ex2SpaceSet⟩

/-- Point $1 \in \mathrm{ex2Space}$. -/
def ex2PosOne : ex2Space := ⟨1, one_mem_ex2SpaceSet⟩

/-- Point $-7 \in \mathrm{ex2Space}$. -/
def ex2NegSeven : ex2Space := ⟨-7, neg_seven_mem_ex2SpaceSet⟩

/-- Point $7 \in \mathrm{ex2Space}$ (second focus of the Apollonius circle). -/
def ex2PosSeven : ex2Space := ⟨7, seven_mem_ex2SpaceSet⟩

/-- Point $7 \in \mathrm{ex2Space}$ (image of $8$ under `Papers.arxiv_2108_03516.ex2Map`). -/
def ex2Seven : ex2Space := ⟨7, seven_mem_ex2SpaceSet⟩

/-- Point $8 \in \mathrm{ex2Space}$. -/
def ex2Eight : ex2Space := ⟨8, eight_mem_ex2SpaceSet⟩

@[scoped simp] lemma ex2Zero_val : (ex2Zero : ℝ) = 0 := rfl
@[scoped simp] lemma ex2NegHalf_val : (ex2NegHalf : ℝ) = -1 / 2 := rfl
@[scoped simp] lemma ex2PosHalf_val : (ex2PosHalf : ℝ) = 1 / 2 := rfl
@[scoped simp] lemma ex2NegOne_val : (ex2NegOne : ℝ) = -1 := rfl
@[scoped simp] lemma ex2PosOne_val : (ex2PosOne : ℝ) = 1 := rfl
@[scoped simp] lemma ex2NegSeven_val : (ex2NegSeven : ℝ) = -7 := rfl
@[scoped simp] lemma ex2PosSeven_val : (ex2PosSeven : ℝ) = 7 := rfl
@[scoped simp] lemma ex2Seven_val : (ex2Seven : ℝ) = 7 := rfl
@[scoped simp] lemma ex2Eight_val : (ex2Eight : ℝ) = 8 := rfl

/-- Definitional equality between `Papers.arxiv_2108_03516.ex2PosSeven` and
`Papers.arxiv_2108_03516.ex2Seven`. -/
lemma ex2PosSeven_eq_ex2Seven : ex2PosSeven = ex2Seven := rfl

/-- Restriction of `SbMetric.absLinearSMetric` to `Papers.arxiv_2108_03516.ex2Space`. -/
def ex2SMetric (x y z : ex2Space) : ℝ :=
  absLinearSMetric x.1 y.1 z.1

/-- Definitional unfolding of `Papers.arxiv_2108_03516.ex2SMetric`. -/
lemma ex2SMetric_def (x y z : ex2Space) :
    ex2SMetric x y z = absLinearSMetric x.1 y.1 z.1 := rfl

/-- Pointwise formula for `Papers.arxiv_2108_03516.ex2SMetric`. -/
@[scoped simp, scoped grind =]
lemma ex2SMetric_apply (x y z : ex2Space) :
    ex2SMetric x y z = absLinearSMetric x.1 y.1 z.1 := rfl

/-- Diagonal evaluation of `Papers.arxiv_2108_03516.ex2SMetric`: $S(x, x, y) = 2 |x - y|$. -/
lemma ex2SMetric_diag (x y : ex2Space) :
    ex2SMetric x x y = 2 * |(x : ℝ) - (y : ℝ)| := by
  rw [ex2SMetric_apply, absLinearSMetric_diag]

/-- `Papers.arxiv_2108_03516.ex2SMetric` is an $S$-metric on `Papers.arxiv_2108_03516.ex2Space`. -/
theorem isSMetric_ex2SMetric : IsSMetric ex2SMetric :=
  isSMetric_absLinearSMetric.comp_injective Subtype.val_injective

/-- `Papers.arxiv_2108_03516.ex2SMetric` is an $S_b$-metric with constant $b = 1$ on
`Papers.arxiv_2108_03516.ex2Space`. -/
theorem isSbMetric_one_ex2SMetric : IsSbMetric 1 ex2SMetric :=
  isSMetric_ex2SMetric.isSbMetric

/-- Self-map on `Papers.arxiv_2108_03516.ex2Space` sending $8 \mapsto 7$ and fixing every
$x \ne 8$. -/
noncomputable def ex2Map (x : ex2Space) : ex2Space :=
  @ite _ ((x : ℝ) = 8) (Classical.propDecidable _) ex2Seven x

/-- Definitional unfolding of `Papers.arxiv_2108_03516.ex2Map`. -/
lemma ex2Map_def (x : ex2Space) :
    ex2Map x = @ite _ ((x : ℝ) = 8) (Classical.propDecidable _) ex2Seven x := rfl

/-- Evaluation of `Papers.arxiv_2108_03516.ex2Map` at `ex2Eight`. -/
@[scoped simp]
lemma ex2Map_eight : ex2Map ex2Eight = ex2Seven := by
  simp [ex2Map_def]

/-- Evaluation of `Papers.arxiv_2108_03516.ex2Map` away from $8$. -/
@[scoped simp]
lemma ex2Map_of_ne {x : ex2Space} (hx : (x : ℝ) ≠ 8) : ex2Map x = x := by
  simp [ex2Map_def, hx]

/-- Characterization of non-fixed points of `Papers.arxiv_2108_03516.ex2Map`. -/
@[scoped simp]
lemma ex2Map_ne_self_iff {x : ex2Space} : ex2Map x ≠ x ↔ (x : ℝ) = 8 := by
  by_cases hx : (x : ℝ) = 8
  · have hx8 : x = ex2Eight := Subtype.ext hx
    subst hx8
    rw [ex2Map_eight]
    refine ⟨fun _ ↦ rfl, fun _ heq ↦ ?_⟩
    have hval := congrArg Subtype.val heq
    norm_num at hval
  · rw [ex2Map_of_ne hx]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hx⟩

/-- Auxiliary Jleli–Samet control function $\varphi(t) = t + 1$. -/
def ex2Phi (t : ℝ) : ℝ :=
  t + 1

/-- Definitional unfolding of `Papers.arxiv_2108_03516.ex2Phi`. -/
lemma ex2Phi_def (t : ℝ) : ex2Phi t = t + 1 := rfl

/-- Pointwise formula for `Papers.arxiv_2108_03516.ex2Phi`. -/
@[scoped simp, scoped grind =]
lemma ex2Phi_apply (t : ℝ) : ex2Phi t = t + 1 := rfl

/-- `Papers.arxiv_2108_03516.ex2Phi` satisfies `SbMetric.IsJleliSametFunction`. -/
theorem isJleliSametFunction_ex2Phi : IsJleliSametFunction ex2Phi :=
  isJleliSametFunction_add_one

/-- Minimal non-fixed displacement radius of `Papers.arxiv_2108_03516.ex2Map` under
`Papers.arxiv_2108_03516.ex2SMetric` is $2$. -/
theorem fixedRadius_ex2SMetric_ex2Map : fixedRadius ex2SMetric ex2Map = 2 := by
  rw [fixedRadius_eq_of_unique_ne ex2SMetric (ex2Map_ne_self_iff.mpr ex2Eight_val)
    fun _ hx ↦ ex2Map_of_ne fun hval ↦ hx (Subtype.ext hval), ex2Map_eight, ex2SMetric_diag]
  norm_num

end SpaceAndMetric

/-! ### Five Jleli–Samet Contraction Properties -/

section Contractions

private lemma eq_ex2Eight_of_pos_ex2SMetric {x : ex2Space}
    (hx : 0 < ex2SMetric x x (ex2Map x)) : x = ex2Eight := by
  refine Subtype.ext (ex2Map_ne_self_iff.mp fun heq ↦ ?_)
  rw [heq, isSMetric_ex2SMetric.self x] at hx
  exact (lt_irrefl 0 hx).elim

private lemma le_rpow_half_of_sq_le {a b : ℝ} (hab : a ^ 2 ≤ b) : a ≤ b ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le hab

/-- `Papers.arxiv_2108_03516.ex2Map` is a Jleli–Samet $(D_{0}, \varphi, 1 / 2)$-$S_b$-contraction
on `Papers.arxiv_2108_03516.ex2Space`. -/
theorem isJleliSametDiscContractionAt_ex2Map :
    IsJleliSametDiscContractionAt ex2SMetric ex2Phi (1 / 2) ex2Zero ex2Map := by
  refine IsJleliSametDiscContractionAt.of_ne_center isSbMetric_one_ex2SMetric
    isJleliSametFunction_ex2Phi (by norm_num) (by norm_num)
    (ex2Map_of_ne (by norm_num)) fun x _ hx ↦ ?_
  have hx8 : x = ex2Eight := eq_ex2Eight_of_pos_ex2SMetric hx
  subst hx8
  rw [ex2Map_eight, ex2SMetric_diag, ex2SMetric_diag, ex2Phi_apply, ex2Phi_apply]
  refine le_rpow_half_of_sq_le ?_
  norm_num

/-- `Papers.arxiv_2108_03516.ex2Map` is a Jleli–Samet $D_0$-$S_b$-contraction on
`Papers.arxiv_2108_03516.ex2Space`. -/
theorem isJleliSametDiscContraction_ex2Map :
    IsJleliSametDiscContraction ex2SMetric ex2Zero ex2Map :=
  isJleliSametDiscContractionAt_ex2Map.isJleliSametDiscContraction

/-- `Papers.arxiv_2108_03516.ex2Map` is a Jleli–Samet
$(E_{-1/2, 1/2}, \varphi, 1 / 2)$-$S_b$-contraction on `Papers.arxiv_2108_03516.ex2Space`. -/
theorem isJleliSametEllipseContractionAt_ex2Map :
    IsJleliSametEllipseContractionAt ex2SMetric ex2Phi (1 / 2) ex2NegHalf ex2PosHalf ex2Map := by
  refine ⟨isJleliSametFunction_ex2Phi, by norm_num, by norm_num, fun x _ _ hx ↦ ?_⟩
  have hx8 : x = ex2Eight := eq_ex2Eight_of_pos_ex2SMetric hx
  subst hx8
  rw [ex2Map_eight, ex2SMetric_diag, ex2SMetric_diag, ex2SMetric_diag, ex2Phi_apply, ex2Phi_apply]
  refine le_rpow_half_of_sq_le ?_
  norm_num

/-- `Papers.arxiv_2108_03516.ex2Map` is a Jleli–Samet $E_{-1/2, 1/2}$-$S_b$-contraction on
`Papers.arxiv_2108_03516.ex2Space`. -/
theorem isJleliSametEllipseContraction_ex2Map :
    IsJleliSametEllipseContraction ex2SMetric ex2NegHalf ex2PosHalf ex2Map :=
  isJleliSametEllipseContractionAt_ex2Map.isJleliSametEllipseContraction

/-- `Papers.arxiv_2108_03516.ex2Map` is a Jleli–Samet
$(H_{-1, 1}, \varphi, 9 / 10)$-$S_b$-contraction on `Papers.arxiv_2108_03516.ex2Space`. -/
theorem isJleliSametHyperbolaContractionAt_ex2Map :
    IsJleliSametHyperbolaContractionAt ex2SMetric ex2Phi (9 / 10) ex2NegOne ex2PosOne ex2Map := by
  refine ⟨isJleliSametFunction_ex2Phi, by norm_num, by norm_num, fun x _ _ hx _ ↦ ?_⟩
  have hx8 : x = ex2Eight := eq_ex2Eight_of_pos_ex2SMetric hx
  subst hx8
  rw [ex2Map_eight, ex2SMetric_diag, ex2SMetric_diag, ex2SMetric_diag, ex2Phi_apply, ex2Phi_apply]
  norm_num
  by_contra hlt
  push Not at hlt
  have hpow : ((5 : ℝ) ^ (9 / 10 : ℝ)) ^ 10 < 3 ^ 10 :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul (by positivity)] at hpow
  norm_num at hpow

/-- `Papers.arxiv_2108_03516.ex2Map` is a Jleli–Samet $H_{-1, 1}$-$S_b$-contraction on
`Papers.arxiv_2108_03516.ex2Space`. -/
theorem isJleliSametHyperbolaContraction_ex2Map :
    IsJleliSametHyperbolaContraction ex2SMetric ex2NegOne ex2PosOne ex2Map :=
  isJleliSametHyperbolaContractionAt_ex2Map.isJleliSametHyperbolaContraction

/-- `Papers.arxiv_2108_03516.ex2Map` is a Jleli–Samet
$(C_{-1, 1}, \varphi, 1 / 2)$-$S_b$-contraction on `Papers.arxiv_2108_03516.ex2Space`. -/
theorem isJleliSametCassiniContractionAt_ex2Map :
    IsJleliSametCassiniContractionAt ex2SMetric ex2Phi (1 / 2) ex2NegOne ex2PosOne ex2Map := by
  refine ⟨isJleliSametFunction_ex2Phi, by norm_num, by norm_num, fun x _ _ hx ↦ ?_⟩
  have hx8 : x = ex2Eight := eq_ex2Eight_of_pos_ex2SMetric hx
  subst hx8
  rw [ex2Map_eight, ex2SMetric_diag, ex2SMetric_diag, ex2SMetric_diag, ex2Phi_apply, ex2Phi_apply]
  refine le_rpow_half_of_sq_le ?_
  norm_num

/-- `Papers.arxiv_2108_03516.ex2Map` is a Jleli–Samet $C_{-1, 1}$-$S_b$-contraction on
`Papers.arxiv_2108_03516.ex2Space`. -/
theorem isJleliSametCassiniContraction_ex2Map :
    IsJleliSametCassiniContraction ex2SMetric ex2NegOne ex2PosOne ex2Map :=
  isJleliSametCassiniContractionAt_ex2Map.isJleliSametCassiniContraction

/-- `Papers.arxiv_2108_03516.ex2Map` is a Jleli–Samet
$(A_{-7, 7}, \varphi, 1 / 2)$-$S_b$-contraction on `Papers.arxiv_2108_03516.ex2Space`. -/
theorem isJleliSametApolloniusContractionAt_ex2Map :
    IsJleliSametApolloniusContractionAt ex2SMetric ex2Phi (1 / 2) ex2NegSeven ex2PosSeven
      ex2Map := by
  refine ⟨isJleliSametFunction_ex2Phi, by norm_num, by norm_num, fun x _ _ hx ↦ ?_⟩
  have hx8 : x = ex2Eight := eq_ex2Eight_of_pos_ex2SMetric hx
  subst hx8
  rw [ex2Map_eight, ex2SMetric_diag, ex2SMetric_diag, ex2SMetric_diag, ex2Phi_apply, ex2Phi_apply]
  refine le_rpow_half_of_sq_le ?_
  norm_num

/-- `Papers.arxiv_2108_03516.ex2Map` is a Jleli–Samet $A_{-7, 7}$-$S_b$-contraction on
`Papers.arxiv_2108_03516.ex2Space`. -/
theorem isJleliSametApolloniusContraction_ex2Map :
    IsJleliSametApolloniusContraction ex2SMetric ex2NegSeven ex2PosSeven ex2Map :=
  isJleliSametApolloniusContractionAt_ex2Map.isJleliSametApolloniusContraction

end Contractions

/-! ### Exact Figure Identifications and Cassini Discrepancy -/

section FigureIdentifications

private lemma mem_image_val_iff {A : Set ex2Space} {y : ℝ} :
    y ∈ Subtype.val '' A ↔ ∃ hy : y ∈ ex2SpaceSet, (⟨y, hy⟩ : ex2Space) ∈ A :=
  ⟨fun ⟨x, hxA, hy⟩ ↦ hy ▸ ⟨x.2, hxA⟩, fun ⟨hy, hmem⟩ ↦ ⟨⟨y, hy⟩, hmem, rfl⟩⟩

private lemma abs_add_half_add_abs_sub_half_eq_one_iff (y : ℝ) :
    |y + 1 / 2| + |y - 1 / 2| = 1 ↔ -1 / 2 ≤ y ∧ y ≤ 1 / 2 := by
  constructor
  · intro h
    have h1 : -(y + 1 / 2) - (y - 1 / 2) ≤ 1 := by
      linarith [neg_le_abs (y + 1 / 2), neg_le_abs (y - 1 / 2)]
    have h2 : (y + 1 / 2) + (y - 1 / 2) ≤ 1 := by
      linarith [le_abs_self (y + 1 / 2), le_abs_self (y - 1 / 2)]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hy1, hy2⟩
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    ring

private lemma abs_sub_abs_neg_one_pos_one_eq_one_iff (y : ℝ) :
    |(|y + 1| - |y - 1|)| = 1 ↔ y = -1 / 2 ∨ y = 1 / 2 := by
  rcases le_or_gt y (-1) with hy1 | hy1
  · have ha : |y + 1| = -(y + 1) := abs_of_nonpos (by linarith)
    have hb : |y - 1| = -(y - 1) := abs_of_nonpos (by linarith)
    rw [ha, hb, show -(y + 1) - -(y - 1) = -2 by ring]
    constructor
    · intro h; norm_num at h
    · rintro (rfl | rfl) <;> norm_num at hy1
  · rcases le_or_gt y 1 with hy2 | hy2
    · have ha : |y + 1| = y + 1 := abs_of_pos (by linarith)
      have hb : |y - 1| = -(y - 1) := abs_of_nonpos (by linarith)
      rw [ha, hb, show (y + 1) - -(y - 1) = 2 * y by ring]
      constructor
      · intro h
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with h2 | h2
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rintro (rfl | rfl) <;> norm_num
    · have ha : |y + 1| = y + 1 := abs_of_pos (by linarith)
      have hb : |y - 1| = y - 1 := abs_of_pos (by linarith)
      rw [ha, hb, show (y + 1) - (y - 1) = 2 by ring]
      constructor
      · intro h; norm_num at h
      · rintro (rfl | rfl) <;> norm_num at hy2

private lemma cassini_prod_ex2SMetric_eq (x : ex2Space) :
    ex2SMetric x x ex2NegOne * ex2SMetric x x ex2PosOne = 4 * |(x : ℝ) ^ 2 - 1| := by
  rw [ex2SMetric_diag, ex2SMetric_diag, ex2NegOne_val, ex2PosOne_val, sub_neg_eq_add]
  calc
    2 * |(x : ℝ) + 1| * (2 * |(x : ℝ) - 1|)
      = 4 * (|(x : ℝ) + 1| * |(x : ℝ) - 1|) := by ring
    _ = 4 * |((x : ℝ) + 1) * ((x : ℝ) - 1)| := by rw [← abs_mul]
    _ = 4 * |(x : ℝ) ^ 2 - 1| := by ring_nf

private lemma abs_sq_sub_one_of_Icc {y : ℝ} (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    |y ^ 2 - 1| = 1 - y ^ 2 := by
  have hsq : y ^ 2 ≤ 1 := by nlinarith
  rw [abs_of_nonpos (by linarith)]
  ring

private lemma apollonius_cond_iff (y : ℝ) :
    (y ≠ 7 ∧ |y + 7| / |y - 7| = 2) ↔ y = 7 / 3 ∨ y = 21 := by
  rcases lt_trichotomy y 7 with hy7 | rfl | hy7
  · have hne : y ≠ 7 := hy7.ne
    have hden : |y - 7| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    rw [and_iff_right hne, div_eq_iff hden, abs_of_neg (sub_neg.mpr hy7)]
    rcases le_or_gt y (-7) with hyneg7 | hyneg7
    · rw [abs_of_nonpos (by linarith)]
      constructor
      · intro h; linarith
      · rintro (rfl | rfl) <;> norm_num at hyneg7
    · rw [abs_of_pos (by linarith)]
      constructor
      · intro h; exact Or.inl (by linarith)
      · rintro (rfl | rfl) <;> [norm_num; norm_num at hy7]
  · simp only [ne_eq, not_true_eq_false, false_and, false_iff]
    rintro (h | h) <;> norm_num at h
  · have hne : y ≠ 7 := hy7.ne'
    have hden : |y - 7| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    rw [and_iff_right hne, div_eq_iff hden, abs_of_pos (sub_pos.mpr hy7),
      abs_of_pos (by linarith)]
    constructor
    · intro h; exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> [norm_num at hy7; norm_num]

/-- Exact identification of the disc $D_{0, 2}^{S_b} = [-1, 1]$ inside $\mathbb{R}$. -/
theorem image_disc_ex2SMetric_eq :
    Subtype.val '' disc ex2SMetric ex2Zero 2 = Set.Icc (-1 : ℝ) 1 := by
  ext y
  rw [mem_image_val_iff, Set.mem_Icc]
  constructor
  · rintro ⟨_, hx⟩
    rw [mem_disc_iff, ex2SMetric_diag, ex2Zero_val, sub_zero] at hx
    exact abs_le.mp (by linarith)
  · rintro ⟨hy1, hy2⟩
    refine ⟨mem_ex2SpaceSet_iff.mpr (Or.inl ⟨hy1, hy2⟩), ?_⟩
    rw [mem_disc_iff, ex2SMetric_diag, ex2Zero_val, sub_zero]
    linarith [abs_le.mpr ⟨hy1, hy2⟩]

/-- Exact identification of the ellipse $E_2^{S_b}(-1 / 2, 1 / 2) = [-1 / 2, 1 / 2]$ inside
$\mathbb{R}$. -/
theorem image_ellipse_ex2SMetric_eq :
    Subtype.val '' ellipse ex2SMetric ex2NegHalf ex2PosHalf 2 = Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  ext y
  rw [mem_image_val_iff, Set.mem_Icc]
  constructor
  · rintro ⟨_, hx⟩
    rw [mem_ellipse_iff, ex2SMetric_diag, ex2SMetric_diag, ex2NegHalf_val, ex2PosHalf_val] at hx
    have hsum : |y + 1 / 2| + |y - 1 / 2| = 1 := by
      rw [show y - (-1 / 2 : ℝ) = y + 1 / 2 by ring] at hx
      linarith
    exact (abs_add_half_add_abs_sub_half_eq_one_iff y).mp hsum
  · rintro ⟨hy1, hy2⟩
    refine ⟨mem_ex2SpaceSet_iff.mpr (Or.inl ⟨by linarith, by linarith⟩), ?_⟩
    rw [mem_ellipse_iff, ex2SMetric_diag, ex2SMetric_diag, ex2NegHalf_val, ex2PosHalf_val,
      show y - (-1 / 2 : ℝ) = y + 1 / 2 by ring]
    have hsum := (abs_add_half_add_abs_sub_half_eq_one_iff y).mpr ⟨hy1, hy2⟩
    linarith

/-- Exact identification of the hyperbola $H_2^{S_b}(-1, 1) = \{-1 / 2, 1 / 2\}$ inside
$\mathbb{R}$. -/
theorem image_hyperbola_ex2SMetric_eq :
    Subtype.val '' hyperbola ex2SMetric ex2NegOne ex2PosOne 2 = {-1 / 2, 1 / 2} := by
  ext y
  rw [mem_image_val_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hx⟩
    rw [mem_hyperbola_iff, ex2SMetric_diag, ex2SMetric_diag, ex2NegOne_val, ex2PosOne_val,
      sub_neg_eq_add, ← mul_sub, abs_mul, abs_two] at hx
    exact (abs_sub_abs_neg_one_pos_one_eq_one_iff y).mp (by linarith)
  · rintro (rfl | rfl)
    · refine ⟨neg_half_mem_ex2SpaceSet, ?_⟩
      rw [mem_hyperbola_iff, ex2SMetric_diag, ex2SMetric_diag]
      norm_num
    · refine ⟨half_mem_ex2SpaceSet, ?_⟩
      rw [mem_hyperbola_iff, ex2SMetric_diag, ex2SMetric_diag]
      norm_num

/-- Exact identification of the true Cassini curve
$C_2^{S_b}(-1, 1) = \{-1 / \sqrt{2}, 1 / \sqrt{2}\}$ inside $\mathbb{R}$. -/
theorem image_cassiniCurve_ex2SMetric_eq :
    Subtype.val '' cassiniCurve ex2SMetric ex2NegOne ex2PosOne 2 =
      {-1 / Real.sqrt 2, 1 / Real.sqrt 2} := by
  ext y
  rw [mem_image_val_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy, hx⟩
    rw [mem_cassiniCurve_iff, cassini_prod_ex2SMetric_eq] at hx
    dsimp only at hx
    rcases mem_ex2SpaceSet_iff.mp hy with ⟨hy1, hy2⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [abs_sq_sub_one_of_Icc hy1 hy2] at hx
      have hsq : y ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact Or.inr h
      · exact Or.inl (by rw [h, neg_div])
    · norm_num at hx
    · rw [neg_sq, Real.sq_sqrt (by norm_num)] at hx; norm_num at hx
    · rw [Real.sq_sqrt (by norm_num)] at hx; norm_num at hx
    · norm_num at hx
    · norm_num at hx
    · norm_num at hx
    · norm_num at hx
  · rintro (rfl | rfl)
    · refine ⟨neg_inv_sqrt_two_mem_ex2SpaceSet, ?_⟩
      rw [mem_cassiniCurve_iff, cassini_prod_ex2SMetric_eq]
      norm_num [div_pow]
    · refine ⟨inv_sqrt_two_mem_ex2SpaceSet, ?_⟩
      rw [mem_cassiniCurve_iff, cassini_prod_ex2SMetric_eq]
      norm_num [div_pow]

/-- Exact identification of the parameter-$4$ Cassini curve
$C_4^{S_b}(-1, 1) = \{-\sqrt{2}, 0, \sqrt{2}\}$ inside $\mathbb{R}$. -/
theorem image_cassiniCurve_four_ex2SMetric_eq :
    Subtype.val '' cassiniCurve ex2SMetric ex2NegOne ex2PosOne 4 =
      {-Real.sqrt 2, 0, Real.sqrt 2} := by
  ext y
  rw [mem_image_val_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy, hx⟩
    rw [mem_cassiniCurve_iff, cassini_prod_ex2SMetric_eq] at hx
    dsimp only at hx
    rcases mem_ex2SpaceSet_iff.mp hy with ⟨hy1, hy2⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [abs_sq_sub_one_of_Icc hy1 hy2] at hx
      have hsq : y ^ 2 = 0 := by linarith
      exact Or.inr (Or.inl (sq_eq_zero_iff.mp hsq))
    · norm_num at hx
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · norm_num at hx
    · norm_num at hx
    · norm_num at hx
    · norm_num at hx
  · rintro (rfl | rfl | rfl)
    · refine ⟨neg_sqrt_two_mem_ex2SpaceSet, ?_⟩
      rw [mem_cassiniCurve_iff, cassini_prod_ex2SMetric_eq]
      norm_num [neg_sq]
    · refine ⟨zero_mem_ex2SpaceSet, ?_⟩
      rw [mem_cassiniCurve_iff, cassini_prod_ex2SMetric_eq]
      norm_num
    · refine ⟨sqrt_two_mem_ex2SpaceSet, ?_⟩
      rw [mem_cassiniCurve_iff, cassini_prod_ex2SMetric_eq]
      norm_num

/-- Exact identification of the Apollonius circle $A_2^{S_b}(-7, 7) = \{7 / 3, 21\}$ inside
$\mathbb{R}$. -/
theorem image_apolloniusCircle_ex2SMetric_eq :
    Subtype.val '' apolloniusCircle ex2SMetric ex2NegSeven ex2PosSeven 2 = {7 / 3, 21} := by
  ext y
  rw [mem_image_val_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hx⟩
    rw [mem_apolloniusCircle_iff, ex2SMetric_diag, ex2SMetric_diag, ex2NegSeven_val,
      ex2PosSeven_val, sub_neg_eq_add, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at hx
    have hne : y ≠ 7 := fun hy7 ↦ hx.1 (Subtype.ext hy7)
    exact (apollonius_cond_iff y).mp ⟨hne, hx.2⟩
  · rintro (rfl | rfl)
    · refine ⟨seven_thirds_mem_ex2SpaceSet, ?_⟩
      rw [mem_apolloniusCircle_iff, ex2SMetric_diag, ex2SMetric_diag]
      refine ⟨fun h ↦ by have hv := congrArg Subtype.val h; norm_num at hv, by norm_num⟩
    · refine ⟨twenty_one_mem_ex2SpaceSet, ?_⟩
      rw [mem_apolloniusCircle_iff, ex2SMetric_diag, ex2SMetric_diag]
      refine ⟨fun h ↦ by have hv := congrArg Subtype.val h; norm_num at hv, by norm_num⟩

private lemma zero_notMem_image_cassiniCurve_ex2SMetric :
    (0 : ℝ) ∉ Subtype.val '' cassiniCurve ex2SMetric ex2NegOne ex2PosOne 2 := by
  rintro ⟨x, hx, hx0⟩
  have hx_zero : x = ex2Zero := Subtype.ext hx0
  subst hx_zero
  have hprod := mem_cassiniCurve_iff.mp hx
  rw [cassini_prod_ex2SMetric_eq] at hprod
  norm_num at hprod

/-- Disproof of the printed Cassini curve equality at $r = 2$: $0 \in \{-\sqrt{2}, 0, \sqrt{2}\}$
has Cassini product $4 \ne 2$, so $0 \notin C_2^{S_b}(-1, 1)$. -/
theorem image_cassiniCurve_ex2SMetric_ne_printed :
    Subtype.val '' cassiniCurve ex2SMetric ex2NegOne ex2PosOne 2 ≠
      {-Real.sqrt 2, 0, Real.sqrt 2} := by
  have hzero_printed : (0 : ℝ) ∈ ({-Real.sqrt 2, 0, Real.sqrt 2} : Set ℝ) :=
    Or.inr (Or.inl rfl)
  intro heq
  exact zero_notMem_image_cassiniCurve_ex2SMetric (heq ▸ hzero_printed)

/-- Mutual separation witnesses between the true Cassini curve $C_2^{S_b}(-1, 1)$ and the printed
set $\{-\sqrt{2}, 0, \sqrt{2}\}$: $0$ lies in the printed set with Cassini product $4 \ne 2$,
while $1 / \sqrt{2}$ lies in $C_2^{S_b}(-1, 1)$ and outside $\{-\sqrt{2}, 0, \sqrt{2}\}$. -/
theorem cassiniCurve_ex2SMetric_discrepancy_witnesses :
    (0 : ℝ) ∈ ({-Real.sqrt 2, 0, Real.sqrt 2} : Set ℝ) ∧
      (0 : ℝ) ∉ Subtype.val '' cassiniCurve ex2SMetric ex2NegOne ex2PosOne 2 ∧
      (1 / Real.sqrt 2 : ℝ) ∈ Subtype.val '' cassiniCurve ex2SMetric ex2NegOne ex2PosOne 2 ∧
      (1 / Real.sqrt 2 : ℝ) ∉ ({-Real.sqrt 2, 0, Real.sqrt 2} : Set ℝ) := by
  refine ⟨Or.inr (Or.inl rfl), zero_notMem_image_cassiniCurve_ex2SMetric, ?_, ?_⟩
  · rw [image_cassiniCurve_ex2SMetric_eq]
    exact Or.inr rfl
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h)
    · have hpos : (0 : ℝ) < 1 / Real.sqrt 2 :=
        div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
      have hneg : -Real.sqrt 2 < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num))
      linarith
    · have hpos : (0 : ℝ) < 1 / Real.sqrt 2 :=
        div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
      linarith
    · have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq

/-- Nonemptiness of all five $r = 2$ geometric figures in `Papers.arxiv_2108_03516.ex2Space`. -/
theorem ex2_figures_nonempty :
    (disc ex2SMetric ex2Zero 2).Nonempty ∧
      (ellipse ex2SMetric ex2NegHalf ex2PosHalf 2).Nonempty ∧
      (hyperbola ex2SMetric ex2NegOne ex2PosOne 2).Nonempty ∧
      (cassiniCurve ex2SMetric ex2NegOne ex2PosOne 2).Nonempty ∧
      (apolloniusCircle ex2SMetric ex2NegSeven ex2PosSeven 2).Nonempty := by
  refine ⟨⟨ex2Zero, ?_⟩, ⟨ex2Zero, ?_⟩, ⟨ex2NegHalf, ?_⟩,
    ⟨⟨1 / Real.sqrt 2, inv_sqrt_two_mem_ex2SpaceSet⟩, ?_⟩,
    ⟨⟨7 / 3, seven_thirds_mem_ex2SpaceSet⟩, ?_⟩⟩
  · rw [mem_disc_iff, ex2SMetric_diag]; norm_num
  · rw [mem_ellipse_iff, ex2SMetric_diag, ex2SMetric_diag]; norm_num
  · rw [mem_hyperbola_iff, ex2SMetric_diag, ex2SMetric_diag]; norm_num
  · rw [mem_cassiniCurve_iff, cassini_prod_ex2SMetric_eq]; norm_num [div_pow]
  · rw [mem_apolloniusCircle_iff, ex2SMetric_diag, ex2SMetric_diag]
    exact ⟨fun h ↦ by have hv := congrArg Subtype.val h; norm_num at hv, by norm_num⟩

end FigureIdentifications

/-! ### Fixed-Figure Conclusions -/

section FixedFigureConclusions

/-- `Papers.arxiv_2108_03516.ex2Map` fixes the disc `SbMetric.disc ex2SMetric ex2Zero 2`. -/
theorem isFixedFigure_disc_ex2Map :
    IsFixedFigure ex2Map (disc ex2SMetric ex2Zero 2) := by
  rw [← fixedRadius_ex2SMetric_ex2Map]
  exact isJleliSametDiscContraction_ex2Map.isFixedFigure_disc_of_isSMetric isSMetric_ex2SMetric

/-- `Papers.arxiv_2108_03516.ex2Map` fixes the ellipse
`SbMetric.ellipse ex2SMetric ex2NegHalf ex2PosHalf 2`. -/
theorem isFixedFigure_ellipse_ex2Map :
    IsFixedFigure ex2Map (ellipse ex2SMetric ex2NegHalf ex2PosHalf 2) := by
  rw [← fixedRadius_ex2SMetric_ex2Map]
  exact isJleliSametEllipseContraction_ex2Map.isFixedFigure_ellipse_of_isSMetric
    isSMetric_ex2SMetric (ex2Map_of_ne (by norm_num)) (ex2Map_of_ne (by norm_num))

/-- `Papers.arxiv_2108_03516.ex2Map` fixes the hyperbola
`SbMetric.hyperbola ex2SMetric ex2NegOne ex2PosOne 2`. -/
theorem isFixedFigure_hyperbola_ex2Map :
    IsFixedFigure ex2Map (hyperbola ex2SMetric ex2NegOne ex2PosOne 2) := by
  rw [← fixedRadius_ex2SMetric_ex2Map]
  exact isJleliSametHyperbolaContraction_ex2Map.isFixedFigure_hyperbola_of_isSMetric
    isSMetric_ex2SMetric (ex2Map_of_ne (by norm_num)) (ex2Map_of_ne (by norm_num))
    (by rw [fixedRadius_ex2SMetric_ex2Map]; norm_num)

/-- `Papers.arxiv_2108_03516.ex2Map` fixes the Cassini curve
`SbMetric.cassiniCurve ex2SMetric ex2NegOne ex2PosOne 2`. -/
theorem isFixedFigure_cassiniCurve_ex2Map :
    IsFixedFigure ex2Map (cassiniCurve ex2SMetric ex2NegOne ex2PosOne 2) := by
  rw [← fixedRadius_ex2SMetric_ex2Map]
  exact isJleliSametCassiniContraction_ex2Map.isFixedFigure_cassiniCurve_of_isSMetric
    isSMetric_ex2SMetric (ex2Map_of_ne (by norm_num)) (ex2Map_of_ne (by norm_num))

/-- `Papers.arxiv_2108_03516.ex2Map` fixes the Apollonius circle
`SbMetric.apolloniusCircle ex2SMetric ex2NegSeven ex2PosSeven 2`. -/
theorem isFixedFigure_apolloniusCircle_ex2Map :
    IsFixedFigure ex2Map (apolloniusCircle ex2SMetric ex2NegSeven ex2PosSeven 2) := by
  rw [← fixedRadius_ex2SMetric_ex2Map]
  exact isJleliSametApolloniusContraction_ex2Map.isFixedFigure_apolloniusCircle_of_isSMetric
    isSMetric_ex2SMetric (ex2Map_of_ne (by norm_num))

end FixedFigureConclusions

end Papers.arxiv_2108_03516

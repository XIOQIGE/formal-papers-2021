module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov and S. S. Xudayarov,
   "Quadratic non-stochastic operators: Examples of splitted chaos", arXiv:2106.15958 (v1),
   https://arxiv.org/abs/2106.15958. Original paper copyright (c) 2021 U. A. Rozikov and
   S. S. Xudayarov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2106_15958.OneDimQnSO

import Mathlib.Analysis.Real.Cardinality

/-!
# Section 4.1: Two-Dimensional QnSO and Splitted Chaos on $S^2$

This module formalizes Section 4.1 of U. A. Rozikov and S. S. Xudayarov, *Quadratic
non-stochastic operators: Examples of splitted chaos* (`arXiv:2106.15958v1`, lines 500–578),
analyzing the one-parameter cubic matrix family `splittedChaosCubic a` on $S^2$
(`simplexSet 3`, Eq. `\label{V2}`):

1. **Operator definition, simplex preservation, and QnSO characterization**:
   `splittedChaosCubic a`, exact symmetry and coordinate formulas, exact simplex
   preservation iff $a \in [-2, 2]$ (and in particular for $a \in [0, 2]$), and exact QnSO
   characterization `IsQuadNonStochasticOp (splittedChaosCubic a) ↔ a ∈ (0, 2]`.
2. **Fixed points**: `splittedFixedPtZero` ($p_0 = (1, 0, 0)$) and the
   continuous segment `splittedFixedPt a y` for $y \in [0, 1 - 1/(2+a)]$.
3. **Invariant sets and ray geometry**: `splittedSetM0` ($y = 0$),
   `splittedSetM1` ($z = 0$), `splittedSetMOmega ω` ($y = \omega z$), and
   `splittedSetX a` ($x = 1/(2+a)$), covering $S^2 = M_0 \cup M_1 \cup
   \bigcup_{\omega > 0} M_\omega$ over an uncountable index set `(0, +∞)`, pairwise intersection
   equal to `{p₀}`, pairwise disjointness of the punctured leaves, and intersections `X ∩ M_ω`.
4. **Dimension reduction and leaf conjugacies**: continuous
   semiconjugacy `splittedToOneDim` onto `oneDimCubic 1 (-a/2) 1` and
   `logisticMap (2 + a)`, limit compatibility along trajectories, and explicit homeomorphisms
   `splittedSetM0HomeomorphIcc`, `splittedSetM1HomeomorphIcc`, and
   `splittedSetMOmegaHomeomorphIcc ω` conjugating each leaf to `logisticMap (2 + a)` on
   $[0, 1]$.
5. **Global non-transitivity, splitted Devaney chaos at $a = 2$, and Remark 4 periodic window**:
   unconditional failure of topological transitivity and Devaney chaos on all of $S^2$ for every
   $a \in [-2, 2]$; full splitted Devaney (and Li–Yorke) chaos on every single leaf at $a = 2$;
   and at $a = 229/125 \in (1.56995, 2]$ ($\mu = 479/125$), failure of Devaney chaos alongside
   Li–Yorke chaos on every single leaf.

All declarations in this module live in `namespace Papers.arxiv_2106_15958`.

## Main declarations

- `splittedChaosCubic`, `isSymmetricCubic_splittedChaosCubic`,
  `mapsTo_quadOp_splittedChaosCubic_iff`, `mapsTo_quadOp_splittedChaosCubic`,
  `isQuadNonStochasticOp_splittedChaosCubic_iff`.
- `splittedFixedPtZero`, `splittedFixedPt`,
  `isFixedPt_splittedChaosCubic_iff`.
- `splittedSetM0`, `splittedSetM1`, `splittedSetMOmega`,
  `splittedSetX`, `simplexSet_three_eq_union_splittedSets`,
  `not_countable_Ioi_zero`, `pairwiseDisjoint_punctured_splittedSets`,
  `splittedSetX_inter_splittedSetMOmega`.
- `splittedToOneDim`, `semiconj_splittedToOneDim`,
  `isTopologicalSemiconj_splittedToOneDim`,
  `isTopologicalSemiconj_splittedToLogistic`,
  `tendsto_splitted_of_tendsto_logistic`, `tendsto_splitted_of_mem_Ioc`,
  `splittedSetM0HomeomorphIcc`, `splittedSetM1HomeomorphIcc`,
  `splittedSetMOmegaHomeomorphIcc`,
  `isTopologicalConjugacy_splittedSetM0_logistic`,
  `isTopologicalConjugacy_splittedSetM1_logistic`,
  `isTopologicalConjugacy_splittedSetMOmega_logistic`.
- `not_isTopologicallyTransitive_splittedChaosCubic`,
  `not_isDevaneyChaoticOn_splittedChaosCubic_simplexSet`,
  `isDevaneyChaoticOn_splittedSetM0_two`,
  `isDevaneyChaoticOn_splittedSetM1_two`,
  `isDevaneyChaoticOn_splittedSetMOmega_two`,
  `splittedChaosCubic_two_splittedDevaneyChaos`,
  `not_isDevaneyChaoticOn_splittedSetMOmega_witness`,
  `isLiYorkeChaoticOn_splittedSets_witness`,
  `splittedChaosCubic_229_125_remark4_counterexample`.

## Source correspondence

- `RX-nsQSO.tex` (Section 4.1, lines 500–578, Remark 4):
  `splittedChaosCubic`, `isFixedPt_splittedChaosCubic_iff`,
  `splittedSetM0`, `splittedSetM1`, `splittedSetMOmega`,
  `splittedSetX`, `splittedToOneDim`,
  `splittedSetM0HomeomorphIcc`, `splittedSetM1HomeomorphIcc`,
  `splittedSetMOmegaHomeomorphIcc`,
  `not_isDevaneyChaoticOn_splittedChaosCubic_simplexSet`,
  `splittedChaosCubic_two_splittedDevaneyChaos`,
  `splittedChaosCubic_229_125_remark4_counterexample`.

## Formalization Notes

- **Section 4.1, lines 569–570 & Remark 4 (lines 572–578 of `RX-nsQSO.tex`,
  `arXiv:2106.15958v1`)**: The compiled text states that for *every* $a \in (1.56995, 2]$,
  "the restriction of the operator (\ref{V2}) on each invariant set is chaos in the sense of
  Devaney" (and on lines 569–570, "under condition $1.56995 < a \le 2$ each one-dimensional
  dynamical system is chaotic"). In fact, at $a = 229/125 = 1.832 \in (1.56995, 2]$, the
  conjugated logistic parameter is $\mu = 2 + a = 479/125 = 3.832$, which lies in the period-$3$
  window and fails topological transitivity on $[0, 1]$
  (`not_isDevaneyChaoticOn_logisticMap_479_125`).
  Consequently, the restriction of `quadOp (splittedChaosCubic (229/125))` to every leaf $M_0$,
  $M_1$, and $M_\omega$ ($\omega \ge 0$) is *not* Devaney chaotic
  (`splittedChaosCubic_229_125_remark4_counterexample`), though it *is* Li–Yorke chaotic
  on every leaf. At $a = 2$ ($\mu = 4$), every leaf satisfies full Devaney chaos
  (`splittedChaosCubic_two_splittedDevaneyChaos`).
- **Section 4.1, Abstract (lines 175–177) & Remark 4 (lines 575–577 of `RX-nsQSO.tex`,
  `arXiv:2106.15958v1`)**: The paper describes $S^2 = M_0 \cup M_1 \cup \bigcup_{\omega > 0}
  M_\omega$ as a "partition" into invariant subsets. Strictly speaking, every leaf contains the
  fixed vertex $p_0 = (1, 0, 0)$, so distinct leaves satisfy $L_1 \cap L_2 = \{p_0\} \ne \emptyset$
  (`not_disjoint_splittedSetM0_splittedSetM1`). Removing $p_0$ makes the punctured leaves
  pairwise disjoint (`pairwiseDisjoint_punctured_splittedSets`), but breaks forward
  invariance since $(0, 1, 0) \mapsto (1, 0, 0)$ (`not_mapsTo_punctured_splittedSetM1`).
- **Section 4.1, line 552 of `RX-nsQSO.tex` (`arXiv:2106.15958v1`)**: The formula $p_y = X \cap
  M_\omega$ with $\omega = (2+a)y / (1+a-(2+a)y)$ has vanishing denominator at the upper endpoint
  $y = 1 - 1/(2+a)$ of `[0, 1 - 1/(2+a)]`, where $p_y$ instead lies in $X \cap M_1$
  (`splittedSetX_inter_splittedSetM1`); for $y \in (0, 1 - 1/(2+a))$, $\omega > 0$ and
  $X \cap M_\omega = \{p_y\}$ holds (`splittedSetX_inter_splittedSetMOmega`).
-/

@[expose] public section

namespace Papers.arxiv_2106_15958

open Dynamics

open Filter Function Set

section SplittedOperator

/-- Cubic matrix on `Fin 3` defining the parametric two-dimensional QnSO family on $S^2$:
$x' = x^2 + y^2 + z^2 - a x y - a x z + 2 y z$, $y' = (2 + a) x y$, $z' = (2 + a) x z$. -/
noncomputable def splittedChaosCubic (a : ℝ) (i j k : Fin 3) : ℝ :=
  if k = 0 then
    if i = j then 1
    else if i = 0 ∨ j = 0 then -a / 2
    else 1
  else if k = 1 then
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (2 + a) / 2 else 0
  else
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (2 + a) / 2 else 0

/-- Definitional unfolding of `splittedChaosCubic`. -/
theorem splittedChaosCubic_def (a : ℝ) :
    splittedChaosCubic a = fun i j k : Fin 3 ↦
      if k = 0 then
        if i = j then 1
        else if i = 0 ∨ j = 0 then -a / 2
        else 1
      else if k = 1 then
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (2 + a) / 2 else 0
      else
        if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (2 + a) / 2 else 0 := rfl

/-- Entrywise evaluation of `splittedChaosCubic`. -/
@[simp, grind =]
theorem splittedChaosCubic_apply (a : ℝ) (i j k : Fin 3) :
    splittedChaosCubic a i j k =
      if k = 0 then
        if i = j then 1
        else if i = 0 ∨ j = 0 then -a / 2
        else 1
      else if k = 1 then
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (2 + a) / 2 else 0
      else
        if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (2 + a) / 2 else 0 := rfl

/-- `splittedChaosCubic a` is symmetric in its first two indices. -/
theorem isSymmetricCubic_splittedChaosCubic (a : ℝ) :
    IsSymmetricCubic (splittedChaosCubic a) := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- Every slice of `splittedChaosCubic a` sums to $1$. -/
theorem sum_splittedChaosCubic (a : ℝ) (i j : Fin 3) :
    ∑ k : Fin 3, splittedChaosCubic a i j k = 1 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

/-- Zeroth coordinate of `quadOp (splittedChaosCubic a) u`:
$u_0^2 + u_1^2 + u_2^2 - a u_0 u_1 - a u_0 u_2 + 2 u_1 u_2$. -/
theorem quadOp_splittedChaosCubic_apply_zero (a : ℝ) (u : Fin 3 → ℝ) :
    quadOp (splittedChaosCubic a) u 0 =
      u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - a * u 0 * u 1 - a * u 0 * u 2 + 2 * u 1 * u 2 := by
  rw [quadOp_apply]
  simp only [Fin.sum_univ_three, splittedChaosCubic_apply]
  norm_num
  ring

/-- First coordinate of `quadOp (splittedChaosCubic a) u`: $(2 + a) u_0 u_1$. -/
theorem quadOp_splittedChaosCubic_apply_one (a : ℝ) (u : Fin 3 → ℝ) :
    quadOp (splittedChaosCubic a) u 1 = (2 + a) * u 0 * u 1 := by
  rw [quadOp_apply]
  simp only [Fin.sum_univ_three, splittedChaosCubic_apply]
  norm_num
  ring

/-- Second coordinate of `quadOp (splittedChaosCubic a) u`: $(2 + a) u_0 u_2$. -/
theorem quadOp_splittedChaosCubic_apply_two (a : ℝ) (u : Fin 3 → ℝ) :
    quadOp (splittedChaosCubic a) u 2 = (2 + a) * u 0 * u 2 := by
  rw [quadOp_apply]
  simp only [Fin.sum_univ_three, splittedChaosCubic_apply]
  norm_num
  ring

private lemma quadOp_splittedChaosCubic_apply_zero_of_sum_one (a : ℝ) {u : Fin 3 → ℝ}
    (hsum : u 0 + u 1 + u 2 = 1) :
    quadOp (splittedChaosCubic a) u 0 = 1 - (2 + a) * u 0 * (u 1 + u 2) := by
  rw [quadOp_splittedChaosCubic_apply_zero]
  linear_combination (u 0 + u 1 + u 2 + 1) * hsum

/-- Exact simplex-preservation criterion for `splittedChaosCubic a`:
`quadOp (splittedChaosCubic a)` maps `simplexSet 3` into itself if and only if $a \in [-2, 2]$. -/
theorem mapsTo_quadOp_splittedChaosCubic_iff {a : ℝ} :
    Set.MapsTo (quadOp (splittedChaosCubic a)) (simplexSet 3) (simplexSet 3) ↔
      a ∈ Set.Icc (-2) 2 := by
  constructor
  · intro hmaps
    let u : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    have hu : u ∈ simplexSet 3 := mem_simplexSet_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num [u], by simp [u, Fin.sum_univ_three]; norm_num⟩
    have h0 := nonneg_of_mem_simplexSet (hmaps hu) 0
    have h1 := nonneg_of_mem_simplexSet (hmaps hu) 1
    simp only [u, quadOp_splittedChaosCubic_apply_zero, quadOp_splittedChaosCubic_apply_one]
      at h0 h1
    dsimp at h0 h1
    exact ⟨by linarith, by linarith⟩
  · intro ha u hu
    rw [mem_simplexSet_iff]
    have hsum : u 0 + u 1 + u 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hu
    have hu0 := nonneg_of_mem_simplexSet hu 0
    have hu1 := nonneg_of_mem_simplexSet hu 1
    have hu2 := nonneg_of_mem_simplexSet hu 2
    have h2a_nn : 0 ≤ 2 + a := by linarith [ha.1]
    have h2a_le : 2 + a ≤ 4 := by linarith [ha.2]
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k
      · change 0 ≤ quadOp (splittedChaosCubic a) u 0
        rw [quadOp_splittedChaosCubic_apply_zero_of_sum_one a hsum]
        have hu12 : u 1 + u 2 = 1 - u 0 := by linarith
        rw [hu12]
        have hprod : u 0 * (1 - u 0) ≤ 1 / 4 := by nlinarith [sq_nonneg (u 0 - 1 / 2)]
        have hmul : (2 + a) * (u 0 * (1 - u 0)) ≤ 4 * (1 / 4) :=
          mul_le_mul h2a_le hprod (mul_nonneg hu0 (by linarith)) (by norm_num)
        linarith
      · change 0 ≤ quadOp (splittedChaosCubic a) u 1
        rw [quadOp_splittedChaosCubic_apply_one]
        positivity
      · change 0 ≤ quadOp (splittedChaosCubic a) u 2
        rw [quadOp_splittedChaosCubic_apply_two]
        positivity
    · simp only [Fin.sum_univ_three, Fin.isValue,
        quadOp_splittedChaosCubic_apply_zero_of_sum_one a hsum,
        quadOp_splittedChaosCubic_apply_one, quadOp_splittedChaosCubic_apply_two]
      ring

/-- For every parameter $a \in [0, 2]$, `quadOp (splittedChaosCubic a)` maps `simplexSet 3` into
itself. -/
theorem mapsTo_quadOp_splittedChaosCubic {a : ℝ} (ha : a ∈ Set.Icc 0 2) :
    Set.MapsTo (quadOp (splittedChaosCubic a)) (simplexSet 3) (simplexSet 3) :=
  mapsTo_quadOp_splittedChaosCubic_iff.mpr ⟨by linarith [ha.1], ha.2⟩

/-- Exact QnSO characterization for `splittedChaosCubic a`:
`IsQuadNonStochasticOp (splittedChaosCubic a)` holds if and only if $a \in (0, 2]$. -/
theorem isQuadNonStochasticOp_splittedChaosCubic_iff {a : ℝ} :
    IsQuadNonStochasticOp (splittedChaosCubic a) ↔ a ∈ Set.Ioc 0 2 := by
  rw [isQuadNonStochasticOp_iff, mapsTo_quadOp_splittedChaosCubic_iff]
  constructor
  · rintro ⟨_, ha, i, j, k, hij, hneg⟩
    refine ⟨?_, ha.2⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [splittedChaosCubic_apply] at hneg <;> norm_num at hneg <;>
      linarith [ha.1]
  · intro ha
    refine ⟨isSymmetricCubic_splittedChaosCubic a, ⟨by linarith [ha.1], ha.2⟩,
      0, 1, 0, by decide, ?_⟩
    simp only [splittedChaosCubic_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_ne_one, true_or]
    linarith [ha.1]

end SplittedOperator

section FixedPointsAndInvariantSets

/-- Isolated apex fixed point $p_0 = (1, 0, 0)$ of `quadOp (splittedChaosCubic a)`. -/
def splittedFixedPtZero : Fin 3 → ℝ := ![1, 0, 0]

/-- Definitional unfolding of `splittedFixedPtZero`. -/
theorem splittedFixedPtZero_def : splittedFixedPtZero = ![1, 0, 0] := rfl
/-- Coordinate values of `splittedFixedPtZero`. -/
@[simp, grind =]
theorem splittedFixedPtZero_apply (i : Fin 3) :
    splittedFixedPtZero i = (![(1 : ℝ), 0, 0] : Fin 3 → ℝ) i := rfl

/-- `splittedFixedPtZero` lies in `simplexSet 3`. -/
theorem splittedFixedPtZero_mem_simplexSet : splittedFixedPtZero ∈ simplexSet 3 := by
  rw [mem_simplexSet_iff]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num [splittedFixedPtZero_apply],
    by simp [splittedFixedPtZero_apply, Fin.sum_univ_three]⟩

/-- `splittedFixedPtZero` is a fixed point of
`quadOp (splittedChaosCubic a)` for every
$a \in \mathbb{R}$. -/
theorem isFixedPt_splittedFixedPtZero (a : ℝ) :
    Function.IsFixedPt (quadOp (splittedChaosCubic a)) splittedFixedPtZero := by
  rw [Function.IsFixedPt]
  ext i
  fin_cases i
  · change quadOp (splittedChaosCubic a) splittedFixedPtZero 0 = splittedFixedPtZero 0
    rw [quadOp_splittedChaosCubic_apply_zero]
    simp [splittedFixedPtZero_apply]
  · change quadOp (splittedChaosCubic a) splittedFixedPtZero 1 = splittedFixedPtZero 1
    rw [quadOp_splittedChaosCubic_apply_one]
    simp [splittedFixedPtZero_apply]
  · change quadOp (splittedChaosCubic a) splittedFixedPtZero 2 = splittedFixedPtZero 2
    rw [quadOp_splittedChaosCubic_apply_two]
    simp [splittedFixedPtZero_apply]

/-- Parametric fixed point $p_y = \left(\frac{1}{2 + a}, y, 1 - \frac{1}{2 + a} - y\right)$ of
`quadOp (splittedChaosCubic a)`. -/
noncomputable def splittedFixedPt (a y : ℝ) : Fin 3 → ℝ :=
  ![1 / (2 + a), y, 1 - 1 / (2 + a) - y]

/-- Definitional unfolding of `splittedFixedPt`. -/
theorem splittedFixedPt_def (a y : ℝ) :
    splittedFixedPt a y = ![1 / (2 + a), y, 1 - 1 / (2 + a) - y] := rfl

/-- Coordinate evaluation of `splittedFixedPt`. -/
@[simp, grind =]
theorem splittedFixedPt_apply (a y : ℝ) (i : Fin 3) :
    splittedFixedPt a y i = (![1 / (2 + a), y, 1 - 1 / (2 + a) - y] : Fin 3 → ℝ) i := rfl

/-- For $-1 < a$, `splittedFixedPt a y` belongs to `simplexSet 3` if and only if
$y \in [0, 1 - 1/(2+a)]$. -/
theorem splittedFixedPt_mem_simplexSet_iff {a y : ℝ} (ha : -1 < a) :
    splittedFixedPt a y ∈ simplexSet 3 ↔ y ∈ Set.Icc 0 (1 - 1 / (2 + a)) := by
  rw [mem_simplexSet_iff]
  constructor
  · intro h
    refine ⟨by simpa [splittedFixedPt_apply] using h.1 1, ?_⟩
    have h2 := h.1 2
    dsimp [splittedFixedPt] at h2
    linarith
  · intro hy
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simp [splittedFixedPt_apply]; linarith
      · simp [splittedFixedPt_apply, hy.1]
      · dsimp [splittedFixedPt]; linarith [hy.2]
    · rw [Fin.sum_univ_three]
      dsimp [splittedFixedPt]
      ring

/-- For any $a \ne -2$ and $y \in \mathbb{R}$, `splittedFixedPt a y` is a fixed point of
`quadOp (splittedChaosCubic a)`. -/
theorem isFixedPt_splittedFixedPt {a : ℝ} (ha : a ≠ -2) (y : ℝ) :
    Function.IsFixedPt (quadOp (splittedChaosCubic a)) (splittedFixedPt a y) := by
  have h2a : 2 + a ≠ 0 := by intro h; apply ha; linarith
  rw [Function.IsFixedPt]
  ext i
  fin_cases i
  · change quadOp (splittedChaosCubic a) (splittedFixedPt a y) 0 = splittedFixedPt a y 0
    rw [quadOp_splittedChaosCubic_apply_zero]
    dsimp [splittedFixedPt]
    field_simp
    ring
  · change quadOp (splittedChaosCubic a) (splittedFixedPt a y) 1 = splittedFixedPt a y 1
    rw [quadOp_splittedChaosCubic_apply_one]
    dsimp [splittedFixedPt]
    field_simp
  · change quadOp (splittedChaosCubic a) (splittedFixedPt a y) 2 = splittedFixedPt a y 2
    rw [quadOp_splittedChaosCubic_apply_two]
    dsimp [splittedFixedPt]
    field_simp

/-- Complete characterization of fixed points of `quadOp (splittedChaosCubic a)` in `simplexSet 3`
for $a > -1$: the fixed-point set equals $\{p_0\} \cup \{p_y \mid y \in [0, 1 - 1/(2+a)]\}$. -/
theorem isFixedPt_splittedChaosCubic_iff {a : ℝ} (ha : -1 < a) {u : Fin 3 → ℝ} :
    (u ∈ simplexSet 3 ∧ Function.IsFixedPt (quadOp (splittedChaosCubic a)) u) ↔
      u = splittedFixedPtZero ∨
        ∃ y ∈ Set.Icc 0 (1 - 1 / (2 + a)), u = splittedFixedPt a y := by
  have h2a : 2 + a ≠ 0 := by linarith
  constructor
  · rintro ⟨hu, hfix⟩
    have hsum : u 0 + u 1 + u 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hu
    have h1 := congrFun hfix.eq 1
    have h2 := congrFun hfix.eq 2
    simp only [quadOp_splittedChaosCubic_apply_one, quadOp_splittedChaosCubic_apply_two] at h1 h2
    by_cases hy : u 1 = 0
    · by_cases hz : u 2 = 0
      · left
        ext i; fin_cases i
        · dsimp [splittedFixedPtZero]; linarith
        · simp [splittedFixedPtZero_apply, hy]
        · simp [splittedFixedPtZero_apply, hz]
      · have hx0 : u 0 = 1 / (2 + a) := by
          have hm : ((2 + a) * u 0 - 1) * u 2 = 0 := by linear_combination h2
          rcases mul_eq_zero.mp hm with hlin | hz0
          · field_simp; linarith
          · exact absurd hz0 hz
        right
        refine ⟨u 1, ?_, ?_⟩
        · exact ⟨nonneg_of_mem_simplexSet hu 1, by
            have hu2 := nonneg_of_mem_simplexSet hu 2
            linarith⟩
        · ext i; fin_cases i
          · simp [splittedFixedPt_apply, hx0]
          · simp [splittedFixedPt_apply]
          · dsimp [splittedFixedPt]; linarith
    · have hx0 : u 0 = 1 / (2 + a) := by
        have hm : ((2 + a) * u 0 - 1) * u 1 = 0 := by linear_combination h1
        rcases mul_eq_zero.mp hm with hlin | hy0
        · field_simp; linarith
        · exact absurd hy0 hy
      right
      refine ⟨u 1, ?_, ?_⟩
      · exact ⟨nonneg_of_mem_simplexSet hu 1, by
          have hu2 := nonneg_of_mem_simplexSet hu 2
          linarith⟩
      · ext i; fin_cases i
        · simp [splittedFixedPt_apply, hx0]
        · simp [splittedFixedPt_apply]
        · dsimp [splittedFixedPt]; linarith
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨splittedFixedPtZero_mem_simplexSet, isFixedPt_splittedFixedPtZero a⟩
    · exact ⟨(splittedFixedPt_mem_simplexSet_iff ha).mpr hy,
        isFixedPt_splittedFixedPt (by linarith : a ≠ -2) y⟩

/-- Invariant boundary leaf $M_0 = \{(x, y, z) \in S^2 \mid y = 0\}$. -/
def splittedSetM0 : Set (Fin 3 → ℝ) := {u ∈ simplexSet 3 | u 1 = 0}

/-- Definitional unfolding of `splittedSetM0`. -/
theorem splittedSetM0_def : splittedSetM0 = {u ∈ simplexSet 3 | u 1 = 0} := rfl
/-- Membership characterization for `splittedSetM0`. -/
@[simp, grind =]
theorem mem_splittedSetM0_iff {u : Fin 3 → ℝ} :
    u ∈ splittedSetM0 ↔ u ∈ simplexSet 3 ∧ u 1 = 0 := Iff.rfl

/-- Invariant boundary leaf $M_1 = \{(x, y, z) \in S^2 \mid z = 0\}$. -/
def splittedSetM1 : Set (Fin 3 → ℝ) := {u ∈ simplexSet 3 | u 2 = 0}

/-- Definitional unfolding of `splittedSetM1`. -/
theorem splittedSetM1_def : splittedSetM1 = {u ∈ simplexSet 3 | u 2 = 0} := rfl
/-- Membership characterization for `splittedSetM1`. -/
@[simp, grind =]
theorem mem_splittedSetM1_iff {u : Fin 3 → ℝ} :
    u ∈ splittedSetM1 ↔ u ∈ simplexSet 3 ∧ u 2 = 0 := Iff.rfl

/-- Parametric invariant ray $M_\omega = \{(x, y, z) \in S^2 \mid y = \omega z\}$. -/
def splittedSetMOmega (ω : ℝ) : Set (Fin 3 → ℝ) := {u ∈ simplexSet 3 | u 1 = ω * u 2}

/-- Definitional unfolding of `splittedSetMOmega`. -/
theorem splittedSetMOmega_def (ω : ℝ) :
    splittedSetMOmega ω = {u ∈ simplexSet 3 | u 1 = ω * u 2} := rfl

/-- Membership characterization for `splittedSetMOmega`. -/
@[simp, grind =]
theorem mem_splittedSetMOmega_iff {ω : ℝ} {u : Fin 3 → ℝ} :
    u ∈ splittedSetMOmega ω ↔ u ∈ simplexSet 3 ∧ u 1 = ω * u 2 := Iff.rfl

/-- Fixed-point hyperplane slice $X = \{(x, y, z) \in S^2 \mid x = 1 / (2 + a)\}$. -/
def splittedSetX (a : ℝ) : Set (Fin 3 → ℝ) := {u ∈ simplexSet 3 | u 0 = 1 / (2 + a)}

/-- Definitional unfolding of `splittedSetX`. -/
theorem splittedSetX_def (a : ℝ) :
    splittedSetX a = {u ∈ simplexSet 3 | u 0 = 1 / (2 + a)} := rfl

/-- Membership characterization for `splittedSetX`. -/
@[simp, grind =]
theorem mem_splittedSetX_iff {a : ℝ} {u : Fin 3 → ℝ} :
    u ∈ splittedSetX a ↔ u ∈ simplexSet 3 ∧ u 0 = 1 / (2 + a) := Iff.rfl

/-- At $\omega = 0$, $M_0$ and $M_\omega$ coincide. -/
theorem splittedSetMOmega_zero_eq : splittedSetMOmega 0 = splittedSetM0 := by
  ext u
  simp

/-- `splittedSetM0` is closed in `Fin 3 → ℝ`. -/
theorem isClosed_splittedSetM0 : IsClosed splittedSetM0 :=
  (isClosed_simplexSet 3).inter (isClosed_eq (continuous_apply 1) continuous_const)

/-- `splittedSetM0` is compact in `Fin 3 → ℝ`. -/
theorem isCompact_splittedSetM0 : IsCompact splittedSetM0 :=
  (isCompact_simplexSet 3).of_isClosed_subset isClosed_splittedSetM0 (fun _ hu ↦ hu.1)

/-- `splittedSetM1` is closed in `Fin 3 → ℝ`. -/
theorem isClosed_splittedSetM1 : IsClosed splittedSetM1 :=
  (isClosed_simplexSet 3).inter (isClosed_eq (continuous_apply 2) continuous_const)

/-- `splittedSetM1` is compact in `Fin 3 → ℝ`. -/
theorem isCompact_splittedSetM1 : IsCompact splittedSetM1 :=
  (isCompact_simplexSet 3).of_isClosed_subset isClosed_splittedSetM1 (fun _ hu ↦ hu.1)

/-- `splittedSetMOmega ω` is closed in `Fin 3 → ℝ`. -/
theorem isClosed_splittedSetMOmega (ω : ℝ) : IsClosed (splittedSetMOmega ω) :=
  (isClosed_simplexSet 3).inter
    (isClosed_eq (continuous_apply 1) (continuous_const.mul (continuous_apply 2)))

/-- `splittedSetMOmega ω` is compact in `Fin 3 → ℝ`. -/
theorem isCompact_splittedSetMOmega (ω : ℝ) : IsCompact (splittedSetMOmega ω) :=
  (isCompact_simplexSet 3).of_isClosed_subset (isClosed_splittedSetMOmega ω) (fun _ hu ↦ hu.1)

/-- Forward invariance of `splittedSetM0` under
`quadOp (splittedChaosCubic a)` for
$a \in [-2, 2]$. -/
theorem mapsTo_splittedSetM0 {a : ℝ} (ha : a ∈ Set.Icc (-2) 2) :
    Set.MapsTo (quadOp (splittedChaosCubic a)) splittedSetM0 splittedSetM0 := by
  rintro u ⟨hu, hu1⟩
  refine ⟨mapsTo_quadOp_splittedChaosCubic_iff.mpr ha hu, ?_⟩
  change quadOp (splittedChaosCubic a) u 1 = 0
  rw [quadOp_splittedChaosCubic_apply_one, hu1]
  ring

/-- Forward invariance of `splittedSetM1` under
`quadOp (splittedChaosCubic a)` for
$a \in [-2, 2]$. -/
theorem mapsTo_splittedSetM1 {a : ℝ} (ha : a ∈ Set.Icc (-2) 2) :
    Set.MapsTo (quadOp (splittedChaosCubic a)) splittedSetM1 splittedSetM1 := by
  rintro u ⟨hu, hu2⟩
  refine ⟨mapsTo_quadOp_splittedChaosCubic_iff.mpr ha hu, ?_⟩
  change quadOp (splittedChaosCubic a) u 2 = 0
  rw [quadOp_splittedChaosCubic_apply_two, hu2]
  ring

/-- Forward invariance of `splittedSetMOmega ω` under
`quadOp (splittedChaosCubic a)`
for $a \in [-2, 2]$. -/
theorem mapsTo_splittedSetMOmega {a : ℝ} (ha : a ∈ Set.Icc (-2) 2) (ω : ℝ) :
    Set.MapsTo (quadOp (splittedChaosCubic a)) (splittedSetMOmega ω) (splittedSetMOmega ω) := by
  rintro u ⟨hu, hu1⟩
  refine ⟨mapsTo_quadOp_splittedChaosCubic_iff.mpr ha hu, ?_⟩
  simp only [quadOp_splittedChaosCubic_apply_one, quadOp_splittedChaosCubic_apply_two, hu1]
  ring

/-- Forward invariance of `splittedSetX a` under
`quadOp (splittedChaosCubic a)` for
$a \in (-1, 2]$ (in particular all $a \in [0, 2]$). -/
theorem mapsTo_splittedSetX {a : ℝ} (ha1 : -1 < a) (ha2 : a ≤ 2) :
    Set.MapsTo (quadOp (splittedChaosCubic a)) (splittedSetX a) (splittedSetX a) := by
  rintro u ⟨hu, hu0⟩
  refine ⟨mapsTo_quadOp_splittedChaosCubic_iff.mpr ⟨by linarith, ha2⟩ hu, ?_⟩
  have hsum : u 0 + u 1 + u 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hu
  rw [quadOp_splittedChaosCubic_apply_zero_of_sum_one a hsum, hu0]
  have hu12 : u 1 + u 2 = 1 - 1 / (2 + a) := by linarith
  rw [hu12]
  have h2a : 2 + a ≠ 0 := by linarith
  field_simp
  ring

/-- Full covering of `simplexSet 3`:
$S^2 = M_0 \cup M_1 \cup \bigcup_{\omega > 0} M_\omega$. -/
theorem simplexSet_three_eq_union_splittedSets :
    simplexSet 3 = splittedSetM0 ∪ splittedSetM1 ∪
      ⋃ ω ∈ Set.Ioi (0 : ℝ), splittedSetMOmega ω := by
  ext u
  constructor
  · intro hu
    by_cases hu1 : u 1 = 0
    · exact Or.inl (Or.inl ⟨hu, hu1⟩)
    · by_cases hu2 : u 2 = 0
      · exact Or.inl (Or.inr ⟨hu, hu2⟩)
      · right
        have hp1 : 0 < u 1 := lt_of_le_of_ne (nonneg_of_mem_simplexSet hu 1) (Ne.symm hu1)
        have hp2 : 0 < u 2 := lt_of_le_of_ne (nonneg_of_mem_simplexSet hu 2) (Ne.symm hu2)
        refine Set.mem_iUnion.mpr ⟨u 1 / u 2, Set.mem_iUnion.mpr ⟨div_pos hp1 hp2, hu, ?_⟩⟩
        field_simp
  · rintro ((hu0 | hu1) | huω)
    · exact hu0.1
    · exact hu1.1
    · obtain ⟨ω, _, hmem⟩ := Set.mem_iUnion₂.mp huω
      exact hmem.1

/-- The parameter index set `(0, +∞)` of the invariant rays $M_\omega$ is uncountable. -/
theorem not_countable_Ioi_zero : ¬ (Set.Ioi (0 : ℝ)).Countable := by
  intro hcnt
  have hle : (1 : ℝ) ≤ 0 :=
    (Cardinal.Real.Ioo_countable_iff (x := (0 : ℝ)) (y := 1)).mp
      (hcnt.mono fun _ hx ↦ hx.1)
  norm_num at hle

/-- Every pair of distinct rays among $M_0$, $M_1$, and $M_\omega$ ($\omega > 0$) intersects
precisely at `splittedFixedPtZero` ($p_0 = (1, 0, 0)$). -/
theorem splittedSetM0_inter_splittedSetM1 :
    splittedSetM0 ∩ splittedSetM1 = {splittedFixedPtZero} := by
  ext u
  constructor
  · rintro ⟨⟨hu, hu1⟩, ⟨_, hu2⟩⟩
    have hsum : u 0 + u 1 + u 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hu
    simp only [Set.mem_singleton_iff]
    ext i; fin_cases i
    · dsimp [splittedFixedPtZero]; linarith
    · simp [splittedFixedPtZero_apply, hu1]
    · simp [splittedFixedPtZero_apply, hu2]
  · rintro rfl
    exact ⟨⟨splittedFixedPtZero_mem_simplexSet, rfl⟩, ⟨splittedFixedPtZero_mem_simplexSet, rfl⟩⟩

/-- Intersection of $M_0$ and $M_\omega$ ($\omega > 0$) is `{splittedFixedPtZero}`. -/
theorem splittedSetM0_inter_splittedSetMOmega {ω : ℝ} (hω : 0 < ω) :
    splittedSetM0 ∩ splittedSetMOmega ω = {splittedFixedPtZero} := by
  ext u
  constructor
  · rintro ⟨⟨hu, hu1⟩, ⟨_, huω⟩⟩
    have hu2 : u 2 = 0 := by
      have h0 : ω * u 2 = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left hω.ne'
    have hu_m1 : u ∈ splittedSetM0 ∩ splittedSetM1 := ⟨⟨hu, hu1⟩, ⟨hu, hu2⟩⟩
    rwa [splittedSetM0_inter_splittedSetM1] at hu_m1
  · rintro rfl
    exact ⟨⟨splittedFixedPtZero_mem_simplexSet, rfl⟩,
      ⟨splittedFixedPtZero_mem_simplexSet, by simp [splittedFixedPtZero_apply]⟩⟩

/-- Intersection of $M_1$ and $M_\omega$ ($\omega \in \mathbb{R}$) is `{splittedFixedPtZero}`. -/
theorem splittedSetM1_inter_splittedSetMOmega (ω : ℝ) :
    splittedSetM1 ∩ splittedSetMOmega ω = {splittedFixedPtZero} := by
  ext u
  constructor
  · rintro ⟨⟨hu, hu2⟩, ⟨_, huω⟩⟩
    have hu1 : u 1 = 0 := by rw [huω, hu2, mul_zero]
    have hu_m1 : u ∈ splittedSetM0 ∩ splittedSetM1 := ⟨⟨hu, hu1⟩, ⟨hu, hu2⟩⟩
    rwa [splittedSetM0_inter_splittedSetM1] at hu_m1
  · rintro rfl
    exact ⟨⟨splittedFixedPtZero_mem_simplexSet, rfl⟩,
      ⟨splittedFixedPtZero_mem_simplexSet, by simp [splittedFixedPtZero_apply]⟩⟩

/-- Intersection of $M_{\omega_1}$ and $M_{\omega_2}$ ($\omega_1 \ne \omega_2$) is
`{splittedFixedPtZero}`. -/
theorem splittedSetMOmega_inter_splittedSetMOmega {ω₁ ω₂ : ℝ} (hne : ω₁ ≠ ω₂) :
    splittedSetMOmega ω₁ ∩ splittedSetMOmega ω₂ = {splittedFixedPtZero} := by
  ext u
  constructor
  · rintro ⟨⟨hu, hu1⟩, ⟨_, hu2⟩⟩
    have hz : (ω₁ - ω₂) * u 2 = 0 := by
      calc
        (ω₁ - ω₂) * u 2 = ω₁ * u 2 - ω₂ * u 2 := by ring
        _ = u 1 - u 1 := by rw [← hu1, ← hu2]
        _ = 0 := sub_self _
    have hu2z : u 2 = 0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
    have hu1z : u 1 = 0 := by rw [hu1, hu2z, mul_zero]
    have hu_m1 : u ∈ splittedSetM0 ∩ splittedSetM1 := ⟨⟨hu, hu1z⟩, ⟨hu, hu2z⟩⟩
    rwa [splittedSetM0_inter_splittedSetM1] at hu_m1
  · rintro rfl
    exact ⟨⟨splittedFixedPtZero_mem_simplexSet, by simp [splittedFixedPtZero_apply]⟩,
      ⟨splittedFixedPtZero_mem_simplexSet, by simp [splittedFixedPtZero_apply]⟩⟩

/-- `splittedSetM0` and `splittedSetM1` are not literally disjoint because they share
`splittedFixedPtZero`. -/
theorem not_disjoint_splittedSetM0_splittedSetM1 :
    ¬ Disjoint splittedSetM0 splittedSetM1 := by
  intro hdisj
  exact Set.disjoint_left.mp hdisj
    ⟨splittedFixedPtZero_mem_simplexSet, rfl⟩ ⟨splittedFixedPtZero_mem_simplexSet, rfl⟩

/-- Punctured leaves $M_0 \setminus \{p_0\}$, $M_1 \setminus \{p_0\}$, and
$\{M_\omega \setminus \{p_0\} \mid \omega > 0\}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_punctured_splittedSets :
    Disjoint (splittedSetM0 \ {splittedFixedPtZero}) (splittedSetM1 \ {splittedFixedPtZero}) ∧
      (∀ ω : ℝ, 0 < ω →
        Disjoint (splittedSetM0 \ {splittedFixedPtZero})
          (splittedSetMOmega ω \ {splittedFixedPtZero}) ∧
        Disjoint (splittedSetM1 \ {splittedFixedPtZero})
          (splittedSetMOmega ω \ {splittedFixedPtZero})) ∧
      (∀ ω₁ ω₂ : ℝ, ω₁ ≠ ω₂ →
        Disjoint (splittedSetMOmega ω₁ \ {splittedFixedPtZero})
          (splittedSetMOmega ω₂ \ {splittedFixedPtZero})) := by
  refine ⟨?_, fun ω hω ↦ ⟨?_, ?_⟩, fun ω₁ ω₂ hne ↦ ?_⟩
  · rw [Set.disjoint_left]
    rintro u ⟨hu0, hnot⟩ ⟨hu1, _⟩
    have hm : u ∈ splittedSetM0 ∩ splittedSetM1 := ⟨hu0, hu1⟩
    rw [splittedSetM0_inter_splittedSetM1] at hm
    exact hnot hm
  · rw [Set.disjoint_left]
    rintro u ⟨hu0, hnot⟩ ⟨huω, _⟩
    have hm : u ∈ splittedSetM0 ∩ splittedSetMOmega ω := ⟨hu0, huω⟩
    rw [splittedSetM0_inter_splittedSetMOmega hω] at hm
    exact hnot hm
  · rw [Set.disjoint_left]
    rintro u ⟨hu1, hnot⟩ ⟨huω, _⟩
    have hm : u ∈ splittedSetM1 ∩ splittedSetMOmega ω := ⟨hu1, huω⟩
    rw [splittedSetM1_inter_splittedSetMOmega ω] at hm
    exact hnot hm
  · rw [Set.disjoint_left]
    rintro u ⟨hu1, hnot⟩ ⟨hu2, _⟩
    have hm : u ∈ splittedSetMOmega ω₁ ∩ splittedSetMOmega ω₂ := ⟨hu1, hu2⟩
    rw [splittedSetMOmega_inter_splittedSetMOmega hne] at hm
    exact hnot hm

/-- Puncturing $p_0$ out of $M_1$ breaks forward invariance, since $(0, 1, 0) \in M_1 \setminus
\{p_0\}$ maps to $p_0 = (1, 0, 0)$. -/
theorem not_mapsTo_punctured_splittedSetM1 (a : ℝ) :
    ¬ Set.MapsTo (quadOp (splittedChaosCubic a))
        (splittedSetM1 \ {splittedFixedPtZero}) (splittedSetM1 \ {splittedFixedPtZero}) := by
  intro hmaps
  let e1 : Fin 3 → ℝ := ![0, 1, 0]
  have he1 : e1 ∈ splittedSetM1 \ {splittedFixedPtZero} := by
    refine ⟨⟨mem_simplexSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [e1],
      by simp [e1, Fin.sum_univ_three]⟩, rfl⟩, ?_⟩
    intro heq
    have h0 := congrFun heq 0
    simp [e1, splittedFixedPtZero_apply] at h0
  have himg := hmaps he1
  have hval : quadOp (splittedChaosCubic a) e1 = splittedFixedPtZero := by
    ext i
    fin_cases i
    · change quadOp (splittedChaosCubic a) e1 0 = splittedFixedPtZero 0
      rw [quadOp_splittedChaosCubic_apply_zero]
      simp [e1, splittedFixedPtZero_apply]
    · change quadOp (splittedChaosCubic a) e1 1 = splittedFixedPtZero 1
      rw [quadOp_splittedChaosCubic_apply_one]
      simp [e1, splittedFixedPtZero_apply]
    · change quadOp (splittedChaosCubic a) e1 2 = splittedFixedPtZero 2
      rw [quadOp_splittedChaosCubic_apply_two]
      simp [e1, splittedFixedPtZero_apply]
  exact himg.2 hval

/-- Intersection $X \cap M_0 = \{p_y\mid_{y=0}\}$, where $p_0 = (1,0,0)$ is separate. -/
theorem splittedSetX_inter_splittedSetM0 {a : ℝ} (ha : -1 < a) :
    splittedSetX a ∩ splittedSetM0 = {splittedFixedPt a 0} := by
  ext u
  constructor
  · rintro ⟨⟨hu, hu0⟩, ⟨_, hu1⟩⟩
    have hsum : u 0 + u 1 + u 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hu
    simp only [Set.mem_singleton_iff]
    ext i; fin_cases i
    · simp [splittedFixedPt_apply, hu0]
    · simp [splittedFixedPt_apply, hu1]
    · dsimp [splittedFixedPt]; linarith
  · rintro rfl
    have h0 : (0 : ℝ) ∈ Set.Icc 0 (1 - 1 / (2 + a)) :=
      ⟨le_rfl, sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))⟩
    exact ⟨⟨(splittedFixedPt_mem_simplexSet_iff ha).mpr h0, rfl⟩,
      ⟨(splittedFixedPt_mem_simplexSet_iff ha).mpr h0, rfl⟩⟩

/-- Intersection $X \cap M_1 = \{p_{1 - 1/(2+a)}\}$ at the upper endpoint of
$[0, 1 - 1/(2+a)]$ for $-1 < a$. -/
theorem splittedSetX_inter_splittedSetM1 {a : ℝ} (ha : -1 < a) :
    splittedSetX a ∩ splittedSetM1 = {splittedFixedPt a (1 - 1 / (2 + a))} := by
  ext u
  constructor
  · rintro ⟨⟨hu, hu0⟩, ⟨_, hu2⟩⟩
    have hsum : u 0 + u 1 + u 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hu
    simp only [Set.mem_singleton_iff]
    ext i; fin_cases i
    · simp [splittedFixedPt_apply, hu0]
    · dsimp [splittedFixedPt]; linarith
    · dsimp [splittedFixedPt]; rw [hu2]; ring
  · rintro rfl
    have hend : 1 - 1 / (2 + a) ∈ Set.Icc 0 (1 - 1 / (2 + a)) :=
      ⟨sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)), le_rfl⟩
    exact ⟨⟨(splittedFixedPt_mem_simplexSet_iff ha).mpr hend, rfl⟩,
      ⟨(splittedFixedPt_mem_simplexSet_iff ha).mpr hend, by simp [splittedFixedPt_apply]⟩⟩

/-- Intersection $X \cap M_\omega = \{p_y\}$ for $y \in (0, 1 - 1/(2+a))$ and $-1 < a$, with
$\omega = (2+a) y / (1 + a - (2+a) y) > 0$. -/
theorem splittedSetX_inter_splittedSetMOmega {a y : ℝ} (ha : -1 < a)
    (hy : y ∈ Set.Ioo 0 (1 - 1 / (2 + a))) :
    let ω : ℝ := (2 + a) * y / (1 + a - (2 + a) * y)
    0 < ω ∧ splittedSetX a ∩ splittedSetMOmega ω = {splittedFixedPt a y} := by
  have h2a_pos : 0 < 2 + a := by linarith
  have hden : 0 < 1 + a - (2 + a) * y := by
    have hlt : (2 + a) * y < (2 + a) * (1 - 1 / (2 + a)) :=
      mul_lt_mul_of_pos_left hy.2 h2a_pos
    have hid : (2 + a) * (1 - 1 / (2 + a)) = 1 + a := by field_simp; ring
    linarith
  let ω : ℝ := (2 + a) * y / (1 + a - (2 + a) * y)
  have hω_pos : 0 < ω := div_pos (mul_pos h2a_pos hy.1) hden
  refine ⟨hω_pos, ?_⟩
  ext u
  constructor
  · rintro ⟨⟨hu, hu0⟩, ⟨_, huω⟩⟩
    have hsum : u 0 + u 1 + u 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hu
    have hu12 : u 1 + u 2 = (1 + a) / (2 + a) := by
      calc
        u 1 + u 2 = 1 - u 0 := by linarith
        _ = 1 - 1 / (2 + a) := by rw [hu0]
        _ = (1 + a) / (2 + a) := by field_simp [h2a_pos.ne']; ring
    have hu2_val : u 2 = (1 + a - (2 + a) * y) / (2 + a) := by
      have heq : (1 + ω) * u 2 = (1 + a) / (2 + a) := by
        calc
          (1 + ω) * u 2 = u 2 + ω * u 2 := by ring
          _ = u 2 + u 1 := by rw [← huω]
          _ = u 1 + u 2 := by ring
          _ = (1 + a) / (2 + a) := hu12
      have h1ω : 1 + ω = (1 + a) / (1 + a - (2 + a) * y) := by
        dsimp [ω]; field_simp [hden.ne']; ring
      rw [h1ω] at heq
      have h1a_ne : 1 + a ≠ 0 := by linarith
      field_simp at heq ⊢
      linarith
    have hu1_val : u 1 = y := by
      rw [huω, hu2_val]
      field_simp [hden.ne', h2a_pos.ne']
    simp only [Set.mem_singleton_iff]
    ext i; fin_cases i
    · simp [splittedFixedPt_apply, hu0]
    · simp [splittedFixedPt_apply, hu1_val]
    · dsimp [splittedFixedPt]
      rw [hu2_val]
      field_simp
      ring
  · rintro rfl
    refine ⟨⟨(splittedFixedPt_mem_simplexSet_iff ha).mpr (Set.Ioo_subset_Icc_self hy), rfl⟩,
      ⟨(splittedFixedPt_mem_simplexSet_iff ha).mpr (Set.Ioo_subset_Icc_self hy), ?_⟩⟩
    change (splittedFixedPt a y) 1 = ω * (splittedFixedPt a y) 2
    have hz : (splittedFixedPt a y) 2 = (1 + a - (2 + a) * y) / (2 + a) := by
      dsimp [splittedFixedPt]; field_simp [h2a_pos.ne']; ring
    have hy_eq : (splittedFixedPt a y) 1 = y := rfl
    rw [hz, hy_eq]
    dsimp [ω]
    have hden' : 1 + a - y * (2 + a) ≠ 0 := by linarith
    field_simp [hden']

end FixedPointsAndInvariantSets

section ReductionAndLeafConjugacies

/-- Dimension reduction projection $(x, y, z) \mapsto (x, y + z)$ from $\mathbb{R}^3$ to
$\mathbb{R}^2$. -/
def splittedToOneDim (u : Fin 3 → ℝ) : Fin 2 → ℝ := ![u 0, u 1 + u 2]

/-- Definitional unfolding of `splittedToOneDim`. -/
theorem splittedToOneDim_def :
    splittedToOneDim = fun u : Fin 3 → ℝ ↦ ![u 0, u 1 + u 2] := rfl

/-- Coordinatewise evaluation of `splittedToOneDim`. -/
@[simp, grind =]
theorem splittedToOneDim_apply (u : Fin 3 → ℝ) (i : Fin 2) :
    splittedToOneDim u i = (![u 0, u 1 + u 2] : Fin 2 → ℝ) i := rfl

/-- `splittedToOneDim` is continuous on `Fin 3 → ℝ`. -/
@[continuity, fun_prop]
theorem continuous_splittedToOneDim : Continuous splittedToOneDim := by
  rw [splittedToOneDim_def]
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_apply 0
  · exact (continuous_apply 1).add (continuous_apply 2)

/-- `splittedToOneDim` maps `simplexSet 3` onto `simplexSet 2`. -/
theorem mapsTo_splittedToOneDim_simplexSet :
    Set.MapsTo splittedToOneDim (simplexSet 3) (simplexSet 2) := by
  intro u hu
  rw [mem_simplexSet_iff]
  have hsum : u 0 + u 1 + u 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hu
  refine ⟨fun i ↦ ?_, by rw [Fin.sum_univ_two]; dsimp [splittedToOneDim]; linarith⟩
  fin_cases i
  · exact nonneg_of_mem_simplexSet hu 0
  · exact add_nonneg (nonneg_of_mem_simplexSet hu 1) (nonneg_of_mem_simplexSet hu 2)

/-- `splittedToOneDim` surjects `simplexSet 3` onto `simplexSet 2`. -/
theorem surjOn_splittedToOneDim_simplexSet :
    Set.SurjOn splittedToOneDim (simplexSet 3) (simplexSet 2) := by
  intro v hv
  have hsum : v 0 + v 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_simplexSet hv
  refine ⟨![v 0, v 1, 0], mem_simplexSet_iff.mpr ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · fin_cases i
    · exact nonneg_of_mem_simplexSet hv 0
    · exact nonneg_of_mem_simplexSet hv 1
    · exact le_rfl
  · simp [Fin.sum_univ_three, hsum]
  · ext i; fin_cases i <;> simp [splittedToOneDim_apply]

/-- `splittedToOneDim` semiconjugates `quadOp (splittedChaosCubic a)` to
`quadOp (oneDimCubic 1 (-a / 2) 1)` globally on $\mathbb{R}^3$. -/
theorem semiconj_splittedToOneDim (a : ℝ) :
    Function.Semiconj splittedToOneDim
      (quadOp (splittedChaosCubic a)) (quadOp (oneDimCubic 1 (-a / 2) 1)) := by
  intro u
  ext i
  fin_cases i
  · change quadOp (splittedChaosCubic a) u 0 =
      quadOp (oneDimCubic 1 (-a / 2) 1) ![u 0, u 1 + u 2] 0
    rw [quadOp_splittedChaosCubic_apply_zero, quadOp_oneDimCubic_apply_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · change quadOp (splittedChaosCubic a) u 1 + quadOp (splittedChaosCubic a) u 2 =
      quadOp (oneDimCubic 1 (-a / 2) 1) ![u 0, u 1 + u 2] 1
    rw [quadOp_splittedChaosCubic_apply_one, quadOp_splittedChaosCubic_apply_two,
      quadOp_oneDimCubic_apply_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- For every $a \in \mathbb{R}$, `splittedToOneDim` restricts to a topological semiconjugacy from
`quadOp (splittedChaosCubic a)` on `simplexSet 3` to `quadOp (oneDimCubic 1 (-a / 2) 1)` on
`simplexSet 2`. -/
theorem isTopologicalSemiconj_splittedToOneDim (a : ℝ)
    (hmaps3 : Set.MapsTo (quadOp (splittedChaosCubic a)) (simplexSet 3) (simplexSet 3))
    (hmaps2 : Set.MapsTo (quadOp (oneDimCubic 1 (-a / 2) 1)) (simplexSet 2) (simplexSet 2)) :
    IsTopologicalSemiconj
      (fun u : ↥(simplexSet 3) ↦
        (⟨splittedToOneDim u.1, mapsTo_splittedToOneDim_simplexSet u.2⟩ : ↥(simplexSet 2)))
      (hmaps3.restrict (quadOp (splittedChaosCubic a)) (simplexSet 3) (simplexSet 3))
      (hmaps2.restrict (quadOp (oneDimCubic 1 (-a / 2) 1)) (simplexSet 2) (simplexSet 2)) := by
  refine ⟨(continuous_splittedToOneDim.comp continuous_subtype_val).subtype_mk _, ?_, ?_⟩
  · intro v
    obtain ⟨u, hu3, hu_eq⟩ := surjOn_splittedToOneDim_simplexSet v.2
    exact ⟨⟨u, hu3⟩, Subtype.ext hu_eq⟩
  · intro u
    exact Subtype.ext (semiconj_splittedToOneDim a u.1)

/-- For $a \in [-2, 2]$, `splittedToOneDim` restricts to a topological semiconjugacy from
`quadOp (splittedChaosCubic a)` on `simplexSet 3` to `logisticMap (2 + a)` on `[0, 1]` via the
second coordinate $t = y + z$. -/
theorem isTopologicalSemiconj_splittedToLogistic {a : ℝ} (ha : a ∈ Set.Icc (-2) 2)
    (hmaps3 : Set.MapsTo (quadOp (splittedChaosCubic a)) (simplexSet 3) (simplexSet 3))
    (hlog : Set.MapsTo (logisticMap (2 + a)) (Set.Icc 0 1) (Set.Icc 0 1)) :
    IsTopologicalSemiconj
      (fun u : ↥(simplexSet 3) ↦
        simplexTwoHomeomorphIccSnd ⟨splittedToOneDim u.1, mapsTo_splittedToOneDim_simplexSet u.2⟩)
      (hmaps3.restrict (quadOp (splittedChaosCubic a)) (simplexSet 3) (simplexSet 3))
      (hlog.restrict (logisticMap (2 + a)) (Set.Icc 0 1) (Set.Icc 0 1)) := by
  have hmaps2 : Set.MapsTo (quadOp (oneDimCubic 1 (-a / 2) 1)) (simplexSet 2) (simplexSet 2) :=
    mapsTo_quadOp_oneDimCubic_one_one_iff.mpr ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hlog' : Set.MapsTo (logisticMap (2 * (1 - -a / 2))) (Set.Icc 0 1) (Set.Icc 0 1) := by
    simpa only [show (2 : ℝ) * (1 - -a / 2) = 2 + a by ring] using hlog
  have hconj := isTopologicalConjugacy_oneDimCubic_one_one_logistic hmaps2 hlog'
  refine ⟨?_, ?_, ?_⟩
  · exact simplexTwoHomeomorphIccSnd.continuous.comp
      ((continuous_splittedToOneDim.comp continuous_subtype_val).subtype_mk _)
  · intro y
    obtain ⟨u, hu3, hu_eq⟩ :=
      surjOn_splittedToOneDim_simplexSet (simplexTwoHomeomorphIccSnd.symm y).2
    refine ⟨⟨u, hu3⟩, ?_⟩
    have hsub :
        (⟨splittedToOneDim u, mapsTo_splittedToOneDim_simplexSet hu3⟩ : ↥(simplexSet 2)) =
          simplexTwoHomeomorphIccSnd.symm y := Subtype.ext hu_eq
    dsimp only
    rw [hsub, simplexTwoHomeomorphIccSnd.apply_symm_apply]
  · intro u
    ext1
    have h1 := congrArg Subtype.val
      (hconj.eq ⟨splittedToOneDim u.1, mapsTo_splittedToOneDim_simplexSet u.2⟩)
    have h2 := congrFun (semiconj_splittedToOneDim a u.1) 1
    dsimp at h1 ⊢
    rw [show (2 : ℝ) * (1 - -a / 2) = 2 + a by ring] at h1
    change splittedToOneDim (quadOp (splittedChaosCubic a) u.1) 1 =
      logisticMap (2 + a) (splittedToOneDim u.1 1)
    rw [h2]
    simpa [splittedToOneDim_apply] using h1

/-- Limit compatibility along the reduction `splittedToOneDim`: if
`((logisticMap (2 + a))^[n] (u₀ 1 + u₀ 2)) → β`, then `(u_n 0) → 1 - β` and
`(u_n 1 + u_n 2) → β`. -/
theorem tendsto_splitted_of_tendsto_logistic (a : ℝ) {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ simplexSet 3)
    {β : ℝ}
    (hlim : Filter.Tendsto (fun n : ℕ ↦ (logisticMap (2 + a))^[n] (u₀ 1 + u₀ 2))
      Filter.atTop (nhds β)) :
    Filter.Tendsto (fun n : ℕ ↦ ((quadOp (splittedChaosCubic a))^[n] u₀) 0)
        Filter.atTop (nhds (1 - β)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ((quadOp (splittedChaosCubic a))^[n] u₀) 1 +
          ((quadOp (splittedChaosCubic a))^[n] u₀) 2)
        Filter.atTop (nhds β) := by
  have hsum : u₀ 0 + u₀ 1 + u₀ 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hu₀
  have hiter_eq : ∀ n : ℕ,
      splittedToOneDim ((quadOp (splittedChaosCubic a))^[n] u₀) =
        ![1 - (logisticMap (2 + a))^[n] (u₀ 1 + u₀ 2),
          (logisticMap (2 + a))^[n] (u₀ 1 + u₀ 2)] := by
    intro n
    rw [(semiconj_splittedToOneDim a).iterate_right n u₀]
    have hs : splittedToOneDim u₀ = ![1 - (u₀ 1 + u₀ 2), u₀ 1 + u₀ 2] := by
      ext i; fin_cases i
      · dsimp [splittedToOneDim]; linarith
      · rfl
    rw [hs, quadOp_oneDimCubic_one_one_iterate_eq]
    rw [show (2 : ℝ) * (1 - (-a / 2)) = 2 + a by ring]
  have h0 : (fun n : ℕ ↦ ((quadOp (splittedChaosCubic a))^[n] u₀) 0) =
      fun n : ℕ ↦ 1 - (logisticMap (2 + a))^[n] (u₀ 1 + u₀ 2) := by
    ext n
    have hi := congrFun (hiter_eq n) 0
    simpa [splittedToOneDim_apply] using hi
  have h1 :
      (fun n : ℕ ↦ ((quadOp (splittedChaosCubic a))^[n] u₀) 1 +
        ((quadOp (splittedChaosCubic a))^[n] u₀) 2) =
      fun n : ℕ ↦ (logisticMap (2 + a))^[n] (u₀ 1 + u₀ 2) := by
    ext n
    have hi := congrFun (hiter_eq n) 1
    simpa [splittedToOneDim_apply] using hi
  rw [h0, h1]
  exact ⟨tendsto_const_nhds.sub hlim, hlim⟩

/-- Convergence of `u_n 0` and `u_n 1 + u_n 2` for $a \in (0, 1]$ ($2 + a \in (2, 3]$) and every
$u_0 \in S^2$ with $(u_0)_0 \in (0, 1)$: $x_n \to 1/(2+a)$ and $y_n + z_n \to 1 - 1/(2+a)$. -/
theorem tendsto_splitted_of_mem_Ioc {a : ℝ} (ha : a ∈ Set.Ioc 0 1) {u₀ : Fin 3 → ℝ}
    (hu₀ : u₀ ∈ simplexSet 3) (hx₀ : u₀ 0 ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun n : ℕ ↦ ((quadOp (splittedChaosCubic a))^[n] u₀) 0)
        Filter.atTop (nhds (1 / (2 + a))) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ((quadOp (splittedChaosCubic a))^[n] u₀) 1 +
          ((quadOp (splittedChaosCubic a))^[n] u₀) 2)
        Filter.atTop (nhds (1 - 1 / (2 + a))) := by
  have hsum : u₀ 0 + u₀ 1 + u₀ 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hu₀
  have ht : u₀ 1 + u₀ 2 ∈ Set.Ioo 0 1 := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
  have hlog := tendsto_logisticMap_iterate_of_mem_Ioc (μ := 2 + a)
    (by linarith [ha.1]) (by linarith [ha.2]) ht
  have hres := tendsto_splitted_of_tendsto_logistic a hu₀ hlog
  simpa only [sub_sub_cancel] using hres

/-- Canonical homeomorphism $\uparrow M_0 \simeq_t [0, 1]$ sending $(x, 0, z)$ to $z$ and
$z \in [0, 1]$ to $(1 - z, 0, z)$. -/
noncomputable def splittedSetM0HomeomorphIcc : ↥splittedSetM0 ≃ₜ Set.Icc (0 : ℝ) 1 where
  toFun u := ⟨u.1 2, nonneg_of_mem_simplexSet u.2.1 2, le_one_of_mem_simplexSet u.2.1 2⟩
  invFun z :=
    ⟨![1 - z.1, 0, z.1],
      ⟨mem_simplexSet_iff.mpr ⟨fun i ↦ by
        fin_cases i
        · exact sub_nonneg.mpr z.2.2
        · exact le_rfl
        · exact z.2.1, by simp [Fin.sum_univ_three]⟩, rfl⟩⟩
  left_inv u := Subtype.ext <| by
    have hsum : u.1 0 + u.1 1 + u.1 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet u.2.1
    have hu1 : u.1 1 = 0 := u.2.2
    ext i; fin_cases i
    · dsimp; linarith
    · dsimp; exact hu1.symm
    · rfl
  right_inv z := Subtype.ext rfl
  continuous_toFun := ((continuous_apply 2).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_const
    · exact continuous_subtype_val

/-- Definitional unfolding of `splittedSetM0HomeomorphIcc`. -/
theorem splittedSetM0HomeomorphIcc_def (u : ↥splittedSetM0) :
    (splittedSetM0HomeomorphIcc u : ℝ) = u.1 2 := rfl

/-- Coercion of `splittedSetM0HomeomorphIcc u` to $\mathbb{R}$. -/
@[simp, grind =]
theorem coe_splittedSetM0HomeomorphIcc_apply (u : ↥splittedSetM0) :
    (splittedSetM0HomeomorphIcc u : ℝ) = u.1 2 := rfl

/-- Inverse formula for `splittedSetM0HomeomorphIcc`. -/
@[simp, grind =]
theorem coe_splittedSetM0HomeomorphIcc_symm_apply (z : Set.Icc (0 : ℝ) 1) :
    (splittedSetM0HomeomorphIcc.symm z : Fin 3 → ℝ) = ![1 - z.1, 0, z.1] := rfl

/-- Canonical homeomorphism $\uparrow M_1 \simeq_t [0, 1]$ sending $(x, y, 0)$ to $y$ and
$y \in [0, 1]$ to $(1 - y, y, 0)$. -/
noncomputable def splittedSetM1HomeomorphIcc : ↥splittedSetM1 ≃ₜ Set.Icc (0 : ℝ) 1 where
  toFun u := ⟨u.1 1, nonneg_of_mem_simplexSet u.2.1 1, le_one_of_mem_simplexSet u.2.1 1⟩
  invFun y :=
    ⟨![1 - y.1, y.1, 0],
      ⟨mem_simplexSet_iff.mpr ⟨fun i ↦ by
        fin_cases i
        · exact sub_nonneg.mpr y.2.2
        · exact y.2.1
        · exact le_rfl, by simp [Fin.sum_univ_three]⟩, rfl⟩⟩
  left_inv u := Subtype.ext <| by
    have hsum : u.1 0 + u.1 1 + u.1 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet u.2.1
    have hu2 : u.1 2 = 0 := u.2.2
    ext i; fin_cases i
    · dsimp; linarith
    · rfl
    · dsimp; exact hu2.symm
  right_inv y := Subtype.ext rfl
  continuous_toFun := ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_subtype_val
    · exact continuous_const

/-- Definitional unfolding of `splittedSetM1HomeomorphIcc`. -/
theorem splittedSetM1HomeomorphIcc_def (u : ↥splittedSetM1) :
    (splittedSetM1HomeomorphIcc u : ℝ) = u.1 1 := rfl

/-- Coercion of `splittedSetM1HomeomorphIcc u` to $\mathbb{R}$. -/
@[simp, grind =]
theorem coe_splittedSetM1HomeomorphIcc_apply (u : ↥splittedSetM1) :
    (splittedSetM1HomeomorphIcc u : ℝ) = u.1 1 := rfl

/-- Inverse formula for `splittedSetM1HomeomorphIcc`. -/
@[simp, grind =]
theorem coe_splittedSetM1HomeomorphIcc_symm_apply (y : Set.Icc (0 : ℝ) 1) :
    (splittedSetM1HomeomorphIcc.symm y : Fin 3 → ℝ) = ![1 - y.1, y.1, 0] := rfl

/-- Canonical homeomorphism $\uparrow M_\omega \simeq_t [0, 1]$ ($\omega \ge 0$) sending
$(x, \omega z, z)$ to $\zeta = (1 + \omega) z$ and $\zeta \in [0, 1]$ to
$(1 - \zeta, \frac{\omega}{1 + \omega} \zeta, \frac{1}{1 + \omega} \zeta)$. -/
noncomputable def splittedSetMOmegaHomeomorphIcc (ω : ℝ) (hω : 0 ≤ ω) :
    ↥(splittedSetMOmega ω) ≃ₜ Set.Icc (0 : ℝ) 1 where
  toFun u :=
    ⟨(1 + ω) * u.1 2, by
      have hu2 := nonneg_of_mem_simplexSet u.2.1 2
      have hu0 := nonneg_of_mem_simplexSet u.2.1 0
      have hsum : u.1 0 + u.1 1 + u.1 2 = 1 := by
        simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet u.2.1
      have huω : u.1 1 = ω * u.1 2 := u.2.2
      exact ⟨mul_nonneg (by linarith) hu2, by linarith⟩⟩
  invFun ζ :=
    ⟨![1 - ζ.1, (ω / (1 + ω)) * ζ.1, ζ.1 / (1 + ω)], by
      have h1ω : 0 < 1 + ω := by linarith
      have h1ω_ne : 1 + ω ≠ 0 := h1ω.ne'
      refine ⟨mem_simplexSet_iff.mpr ⟨fun i ↦ ?_, ?_⟩, ?_⟩
      · fin_cases i
        · exact sub_nonneg.mpr ζ.2.2
        · exact mul_nonneg (div_nonneg hω h1ω.le) ζ.2.1
        · exact div_nonneg ζ.2.1 h1ω.le
      · rw [Fin.sum_univ_three]
        dsimp
        field_simp
        ring
      · dsimp
        ring⟩
  left_inv u := Subtype.ext <| by
    have h1ω_ne : 1 + ω ≠ 0 := by linarith
    have hsum : u.1 0 + u.1 1 + u.1 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet u.2.1
    have huω : u.1 1 = ω * u.1 2 := u.2.2
    ext i; fin_cases i
    · dsimp; linarith
    · dsimp; field_simp; linarith
    · dsimp; field_simp
  right_inv ζ := Subtype.ext <| by
    have h1ω_ne : 1 + ω ≠ 0 := by linarith
    dsimp
    field_simp
  continuous_toFun :=
    (continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_const.mul continuous_subtype_val
    · exact continuous_subtype_val.div_const _

/-- Definitional unfolding of `splittedSetMOmegaHomeomorphIcc`. -/
theorem splittedSetMOmegaHomeomorphIcc_def (ω : ℝ) (hω : 0 ≤ ω) (u : ↥(splittedSetMOmega ω)) :
    (splittedSetMOmegaHomeomorphIcc ω hω u : ℝ) = (1 + ω) * u.1 2 := rfl

/-- Coercion of `splittedSetMOmegaHomeomorphIcc ω hω u` to $\mathbb{R}$.
-/
@[simp, grind =]
theorem coe_splittedSetMOmegaHomeomorphIcc_apply (ω : ℝ) (hω : 0 ≤ ω)
    (u : ↥(splittedSetMOmega ω)) :
    (splittedSetMOmegaHomeomorphIcc ω hω u : ℝ) = (1 + ω) * u.1 2 := rfl

/-- Inverse formula for `splittedSetMOmegaHomeomorphIcc`. -/
@[simp, grind =]
theorem coe_splittedSetMOmegaHomeomorphIcc_symm_apply (ω : ℝ) (hω : 0 ≤ ω)
    (ζ : Set.Icc (0 : ℝ) 1) :
    ((splittedSetMOmegaHomeomorphIcc ω hω).symm ζ : Fin 3 → ℝ) =
      ![1 - ζ.1, (ω / (1 + ω)) * ζ.1, ζ.1 / (1 + ω)] := rfl

/-- Topological conjugacy between `quadOp (splittedChaosCubic a)` on `splittedSetM0` and
`logisticMap (2 + a)` on `[0, 1]` for $a \in [-2, 2]$. -/
theorem isTopologicalConjugacy_splittedSetM0_logistic {a : ℝ} (ha : a ∈ Set.Icc (-2) 2)
    (hlog : Set.MapsTo (logisticMap (2 + a)) (Set.Icc 0 1) (Set.Icc 0 1)) :
    splittedSetM0HomeomorphIcc.IsTopologicalConjugacy
      ((mapsTo_splittedSetM0 ha).restrict (quadOp (splittedChaosCubic a))
        splittedSetM0 splittedSetM0)
      (hlog.restrict (logisticMap (2 + a)) (Set.Icc 0 1) (Set.Icc 0 1)) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro u
  ext1
  have hsum : u.1 0 + u.1 1 + u.1 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet u.2.1
  have hu1 : u.1 1 = 0 := u.2.2
  change quadOp (splittedChaosCubic a) u.1 2 = logisticMap (2 + a) (u.1 2)
  rw [quadOp_splittedChaosCubic_apply_two, logisticMap_apply]
  have hx0 : u.1 0 = 1 - u.1 2 := by linarith
  rw [hx0]
  ring

/-- Topological conjugacy between `quadOp (splittedChaosCubic a)` on `splittedSetM1` and
`logisticMap (2 + a)` on `[0, 1]` for $a \in [-2, 2]$. -/
theorem isTopologicalConjugacy_splittedSetM1_logistic {a : ℝ} (ha : a ∈ Set.Icc (-2) 2)
    (hlog : Set.MapsTo (logisticMap (2 + a)) (Set.Icc 0 1) (Set.Icc 0 1)) :
    splittedSetM1HomeomorphIcc.IsTopologicalConjugacy
      ((mapsTo_splittedSetM1 ha).restrict (quadOp (splittedChaosCubic a))
        splittedSetM1 splittedSetM1)
      (hlog.restrict (logisticMap (2 + a)) (Set.Icc 0 1) (Set.Icc 0 1)) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro u
  ext1
  have hsum : u.1 0 + u.1 1 + u.1 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet u.2.1
  have hu2 : u.1 2 = 0 := u.2.2
  change quadOp (splittedChaosCubic a) u.1 1 = logisticMap (2 + a) (u.1 1)
  rw [quadOp_splittedChaosCubic_apply_one, logisticMap_apply]
  have hx0 : u.1 0 = 1 - u.1 1 := by linarith
  rw [hx0]
  ring

/-- Topological conjugacy between `quadOp (splittedChaosCubic a)` on `splittedSetMOmega ω`
($\omega \ge 0$) and `logisticMap (2 + a)` on `[0, 1]` for $a \in [-2, 2]$. -/
theorem isTopologicalConjugacy_splittedSetMOmega_logistic {a : ℝ} (ha : a ∈ Set.Icc (-2) 2)
    (ω : ℝ) (hω : 0 ≤ ω)
    (hlog : Set.MapsTo (logisticMap (2 + a)) (Set.Icc 0 1) (Set.Icc 0 1)) :
    (splittedSetMOmegaHomeomorphIcc ω hω).IsTopologicalConjugacy
      ((mapsTo_splittedSetMOmega ha ω).restrict (quadOp (splittedChaosCubic a))
        (splittedSetMOmega ω) (splittedSetMOmega ω))
      (hlog.restrict (logisticMap (2 + a)) (Set.Icc 0 1) (Set.Icc 0 1)) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro u
  ext1
  have hsum : u.1 0 + u.1 1 + u.1 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet u.2.1
  have huω : u.1 1 = ω * u.1 2 := u.2.2
  change (1 + ω) * quadOp (splittedChaosCubic a) u.1 2 = logisticMap (2 + a) ((1 + ω) * u.1 2)
  rw [quadOp_splittedChaosCubic_apply_two, logisticMap_apply]
  have hx0 : u.1 0 = 1 - (1 + ω) * u.1 2 := by linarith
  rw [hx0]
  ring

end ReductionAndLeafConjugacies

section SplittedChaosAndRemarkFour

/-- For *every* $a \in [-2, 2]$ (and in particular all $a \in [0, 2]$), `quadOp
(splittedChaosCubic a)` fails topological transitivity on `simplexSet 3`, because the nonempty
open half-simplex $\{u \in S^2 \mid u_2 < u_1\}$ remains inside $\{u \in S^2 \mid u_2 \le u_1\}$
and never reaches the nonempty open half-simplex $\{u \in S^2 \mid u_1 < u_2\}$. -/
theorem not_isTopologicallyTransitive_splittedChaosCubic {a : ℝ} (ha : a ∈ Set.Icc (-2) 2) :
    ¬ IsTopologicallyTransitive
        ((mapsTo_quadOp_splittedChaosCubic_iff.mpr ha).restrict (quadOp (splittedChaosCubic a))
          (simplexSet 3) (simplexSet 3)) := by
  let U : Set ↥(simplexSet 3) := {u | u.1 2 < u.1 1}
  let I : Set ↥(simplexSet 3) := {u | u.1 2 ≤ u.1 1}
  let V : Set ↥(simplexSet 3) := {u | u.1 1 < u.1 2}
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_apply 2).comp continuous_subtype_val)
      ((continuous_apply 1).comp continuous_subtype_val)
  have hV_open : IsOpen V :=
    isOpen_lt ((continuous_apply 1).comp continuous_subtype_val)
      ((continuous_apply 2).comp continuous_subtype_val)
  have hU_ne : U.Nonempty := by
    refine ⟨⟨![0, 1, 0], mem_simplexSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_three]⟩⟩, by norm_num [U]⟩
  have hV_ne : V.Nonempty := by
    refine ⟨⟨![0, 0, 1], mem_simplexSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_three]⟩⟩, by norm_num [V]⟩
  have hUI : U ⊆ I := fun u hu ↦ by
    dsimp only [U, I, Set.mem_ofPred_eq] at hu ⊢
    exact le_of_lt hu
  have hI_maps :
      Set.MapsTo
        ((mapsTo_quadOp_splittedChaosCubic_iff.mpr ha).restrict (quadOp (splittedChaosCubic a))
          (simplexSet 3) (simplexSet 3)) I I := by
    intro u hu
    dsimp only [I, Set.mem_ofPred_eq] at hu ⊢
    change quadOp (splittedChaosCubic a) u.1 2 ≤ quadOp (splittedChaosCubic a) u.1 1
    rw [quadOp_splittedChaosCubic_apply_two, quadOp_splittedChaosCubic_apply_one]
    have hu0 := nonneg_of_mem_simplexSet u.2 0
    have h2a : 0 ≤ 2 + a := by linarith [ha.1]
    exact mul_le_mul_of_nonneg_left hu (mul_nonneg h2a hu0)
  have hdisj : Disjoint I V := by
    rw [Set.disjoint_left]
    intro u huI huV
    dsimp only [I, V, Set.mem_ofPred_eq] at huI huV
    exact not_lt_of_ge huI huV
  exact not_isTopologicallyTransitive_of_open_disjoint_invariant
    hU_open hU_ne hV_open hV_ne hUI hI_maps hdisj

/-- For every $a \in [-2, 2]$ (and in particular all $a \in [0, 2]$), `quadOp
(splittedChaosCubic a)` is **not** Devaney chaotic on the whole simplex `simplexSet 3`. -/
theorem not_isDevaneyChaoticOn_splittedChaosCubic_simplexSet {a : ℝ} (ha : a ∈ Set.Icc (-2) 2) :
    ¬ IsMetricDevaneyChaoticOn (quadOp (splittedChaosCubic a)) (simplexSet 3) := by
  intro hdev
  have htrans := ((isMetricDevaneyChaoticOn_iff_of_mapsTo
    (mapsTo_quadOp_splittedChaosCubic_iff.mpr ha)).mp hdev).isTopologicallyTransitive
  exact not_isTopologicallyTransitive_splittedChaosCubic ha htrans

private lemma isLiYorkeChaoticOn_of_leaf_compact {a : ℝ} {A : Set (Fin 3 → ℝ)}
    (hAc : IsCompact A) (hmaps : Set.MapsTo (quadOp (splittedChaosCubic a)) A A)
    (hlog : Set.MapsTo (logisticMap (2 + a)) (Set.Icc 0 1) (Set.Icc 0 1))
    {e : ↥A ≃ₜ Set.Icc (0 : ℝ) 1}
    (he : e.IsTopologicalConjugacy (hmaps.restrict (quadOp (splittedChaosCubic a)) A A)
      (hlog.restrict (logisticMap (2 + a)) (Set.Icc 0 1) (Set.Icc 0 1)))
    (hchaos : IsLiYorkeChaoticOn (logisticMap (2 + a)) (Set.Icc 0 1)) :
    IsLiYorkeChaoticOn (quadOp (splittedChaosCubic a)) A := by
  refine (isLiYorkeChaoticOn_iff_of_homeomorph_compact hAc isCompact_Icc hmaps hlog e ?_).mpr
    hchaos
  intro x
  exact congrArg Subtype.val (he.eq x)

private lemma logisticMap_add_two_mapsTo_Icc :
    Set.MapsTo (logisticMap (2 + 2)) (Set.Icc 0 1) (Set.Icc 0 1) := by
  simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using mapsTo_logisticFour_Icc

/-- At $a = 2$, `quadOp (splittedChaosCubic 2)` is Devaney chaotic on `splittedSetM0`. -/
theorem isDevaneyChaoticOn_splittedSetM0_two :
    IsMetricDevaneyChaoticOn (quadOp (splittedChaosCubic 2)) splittedSetM0 := by
  have hlog4 := isTopologicalConjugacy_splittedSetM0_logistic ⟨by norm_num, le_rfl⟩
    logisticMap_add_two_mapsTo_Icc
  refine (isMetricDevaneyChaoticOn_iff_of_isTopologicalConjugacy
    (mapsTo_splittedSetM0 ⟨by norm_num, le_rfl⟩) logisticMap_add_two_mapsTo_Icc hlog4).mpr ?_
  simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using isMetricDevaneyChaoticOn_logisticFour_Icc

/-- At $a = 2$, `quadOp (splittedChaosCubic 2)` is Devaney chaotic on `splittedSetM1`. -/
theorem isDevaneyChaoticOn_splittedSetM1_two :
    IsMetricDevaneyChaoticOn (quadOp (splittedChaosCubic 2)) splittedSetM1 := by
  have hlog4 := isTopologicalConjugacy_splittedSetM1_logistic ⟨by norm_num, le_rfl⟩
    logisticMap_add_two_mapsTo_Icc
  refine (isMetricDevaneyChaoticOn_iff_of_isTopologicalConjugacy
    (mapsTo_splittedSetM1 ⟨by norm_num, le_rfl⟩) logisticMap_add_two_mapsTo_Icc hlog4).mpr ?_
  simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using isMetricDevaneyChaoticOn_logisticFour_Icc

/-- At $a = 2$, `quadOp (splittedChaosCubic 2)` is Devaney chaotic on `splittedSetMOmega ω` for
every $\omega \ge 0$ (and in particular every $\omega \in (0, +\infty)$). -/
theorem isDevaneyChaoticOn_splittedSetMOmega_two (ω : ℝ) (hω : 0 ≤ ω) :
    IsMetricDevaneyChaoticOn (quadOp (splittedChaosCubic 2)) (splittedSetMOmega ω) := by
  have hlog4 := isTopologicalConjugacy_splittedSetMOmega_logistic ⟨by norm_num, le_rfl⟩ ω hω
    logisticMap_add_two_mapsTo_Icc
  refine (isMetricDevaneyChaoticOn_iff_of_isTopologicalConjugacy
    (mapsTo_splittedSetMOmega ⟨by norm_num, le_rfl⟩ ω) logisticMap_add_two_mapsTo_Icc
    hlog4).mpr ?_
  simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using isMetricDevaneyChaoticOn_logisticFour_Icc

/-- At $a = 2$, `quadOp (splittedChaosCubic 2)` is Li–Yorke chaotic on `splittedSetM0`,
`splittedSetM1`, and `splittedSetMOmega ω` ($\omega \ge 0$). -/
theorem isLiYorkeChaoticOn_splittedSets_two (ω : ℝ) (hω : 0 ≤ ω) :
    IsLiYorkeChaoticOn (quadOp (splittedChaosCubic 2)) splittedSetM0 ∧
      IsLiYorkeChaoticOn (quadOp (splittedChaosCubic 2)) splittedSetM1 ∧
      IsLiYorkeChaoticOn (quadOp (splittedChaosCubic 2)) (splittedSetMOmega ω) := by
  have ha : (2 : ℝ) ∈ Set.Icc (-2) 2 := ⟨by norm_num, le_rfl⟩
  have hlog : Set.MapsTo (logisticMap (2 + 2)) (Set.Icc 0 1) (Set.Icc 0 1) := by
    simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using mapsTo_logisticFour_Icc
  have hly : IsLiYorkeChaoticOn (logisticMap (2 + 2)) (Set.Icc 0 1) := by
    simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using isLiYorkeChaoticOn_logisticFour
  exact ⟨isLiYorkeChaoticOn_of_leaf_compact isCompact_splittedSetM0
      (mapsTo_splittedSetM0 ha) hlog (isTopologicalConjugacy_splittedSetM0_logistic ha hlog) hly,
    isLiYorkeChaoticOn_of_leaf_compact isCompact_splittedSetM1
      (mapsTo_splittedSetM1 ha) hlog (isTopologicalConjugacy_splittedSetM1_logistic ha hlog) hly,
    isLiYorkeChaoticOn_of_leaf_compact (isCompact_splittedSetMOmega ω)
      (mapsTo_splittedSetMOmega ha ω) hlog
      (isTopologicalConjugacy_splittedSetMOmega_logistic ha ω hω hlog) hly⟩

/-- **Splitted Devaney chaos at $a = 2$**: `splittedChaosCubic 2` is a QnSO on $S^2$, $S^2$ is
covered by the uncountable family of forward-invariant leaves $M_0$, $M_1$, and
$\{M_\omega \mid \omega > 0\}$ (pairwise intersecting only at $p_0 = (1, 0, 0)$), the global
operator is *not* Devaney chaotic on $S^2$, and *every invariant leaf* is Devaney chaotic. -/
theorem splittedChaosCubic_two_splittedDevaneyChaos :
    IsQuadNonStochasticOp (splittedChaosCubic 2) ∧
      simplexSet 3 = splittedSetM0 ∪ splittedSetM1 ∪
        ⋃ ω ∈ Set.Ioi (0 : ℝ), splittedSetMOmega ω ∧
      ¬ (Set.Ioi (0 : ℝ)).Countable ∧
      Set.MapsTo (quadOp (splittedChaosCubic 2)) splittedSetM0 splittedSetM0 ∧
      Set.MapsTo (quadOp (splittedChaosCubic 2)) splittedSetM1 splittedSetM1 ∧
      (∀ ω : ℝ, 0 < ω →
        Set.MapsTo (quadOp (splittedChaosCubic 2)) (splittedSetMOmega ω) (splittedSetMOmega ω)) ∧
      ¬ IsMetricDevaneyChaoticOn (quadOp (splittedChaosCubic 2)) (simplexSet 3) ∧
      IsMetricDevaneyChaoticOn (quadOp (splittedChaosCubic 2)) splittedSetM0 ∧
      IsMetricDevaneyChaoticOn (quadOp (splittedChaosCubic 2)) splittedSetM1 ∧
      (∀ ω : ℝ, 0 < ω →
        IsMetricDevaneyChaoticOn (quadOp (splittedChaosCubic 2)) (splittedSetMOmega ω)) := by
  have ha : (2 : ℝ) ∈ Set.Icc (-2) 2 := ⟨by norm_num, le_rfl⟩
  refine ⟨isQuadNonStochasticOp_splittedChaosCubic_iff.mpr ⟨by norm_num, le_rfl⟩,
    simplexSet_three_eq_union_splittedSets, not_countable_Ioi_zero,
    mapsTo_splittedSetM0 ha, mapsTo_splittedSetM1 ha,
    fun ω _ ↦ mapsTo_splittedSetMOmega ha ω,
    not_isDevaneyChaoticOn_splittedChaosCubic_simplexSet ha,
    isDevaneyChaoticOn_splittedSetM0_two,
    isDevaneyChaoticOn_splittedSetM1_two,
    fun ω hω ↦ isDevaneyChaoticOn_splittedSetMOmega_two ω hω.le⟩

private lemma logisticMap_add_229_125_mapsTo_Icc :
    Set.MapsTo (logisticMap (2 + 229 / 125)) (Set.Icc 0 1) (Set.Icc 0 1) :=
  mapsTo_logisticMap_unitInterval (by norm_num) (by norm_num)

private lemma not_isDevaneyChaoticOn_of_leaf_229_125 {A : Set (Fin 3 → ℝ)}
    (hmaps : Set.MapsTo (quadOp (splittedChaosCubic (229 / 125))) A A)
    {e : ↥A ≃ₜ Set.Icc (0 : ℝ) 1}
    (he : e.IsTopologicalConjugacy
      (hmaps.restrict (quadOp (splittedChaosCubic (229 / 125))) A A)
      (logisticMap_add_229_125_mapsTo_Icc.restrict (logisticMap (2 + 229 / 125))
        (Set.Icc 0 1) (Set.Icc 0 1))) :
    ¬ IsMetricDevaneyChaoticOn (quadOp (splittedChaosCubic (229 / 125))) A := by
  rw [isMetricDevaneyChaoticOn_iff_of_isTopologicalConjugacy hmaps
      logisticMap_add_229_125_mapsTo_Icc he,
    show (2 : ℝ) + 229 / 125 = 479 / 125 by norm_num]
  exact not_isDevaneyChaoticOn_logisticMap_479_125

/-- At $a = 229/125 \in (1.56995, 2]$ ($\mu = 479/125$), `quadOp (splittedChaosCubic (229/125))`
is *not* Devaney chaotic on `splittedSetM0`. -/
theorem not_isDevaneyChaoticOn_splittedSetM0_witness :
    ¬ IsMetricDevaneyChaoticOn (quadOp (splittedChaosCubic (229 / 125))) splittedSetM0 :=
  not_isDevaneyChaoticOn_of_leaf_229_125
    (mapsTo_splittedSetM0 ⟨by norm_num, by norm_num⟩)
    (isTopologicalConjugacy_splittedSetM0_logistic ⟨by norm_num, by norm_num⟩
      logisticMap_add_229_125_mapsTo_Icc)

/-- At $a = 229/125 \in (1.56995, 2]$, `quadOp (splittedChaosCubic (229/125))` is *not* Devaney
chaotic on `splittedSetM1`. -/
theorem not_isDevaneyChaoticOn_splittedSetM1_witness :
    ¬ IsMetricDevaneyChaoticOn (quadOp (splittedChaosCubic (229 / 125))) splittedSetM1 :=
  not_isDevaneyChaoticOn_of_leaf_229_125
    (mapsTo_splittedSetM1 ⟨by norm_num, by norm_num⟩)
    (isTopologicalConjugacy_splittedSetM1_logistic ⟨by norm_num, by norm_num⟩
      logisticMap_add_229_125_mapsTo_Icc)

/-- At $a = 229/125 \in (1.56995, 2]$, `quadOp (splittedChaosCubic (229/125))` is *not* Devaney
chaotic on `splittedSetMOmega ω` for any $\omega \ge 0$. -/
theorem not_isDevaneyChaoticOn_splittedSetMOmega_witness (ω : ℝ) (hω : 0 ≤ ω) :
    ¬ IsMetricDevaneyChaoticOn (quadOp (splittedChaosCubic (229 / 125))) (splittedSetMOmega ω) :=
  not_isDevaneyChaoticOn_of_leaf_229_125
    (mapsTo_splittedSetMOmega ⟨by norm_num, by norm_num⟩ ω)
    (isTopologicalConjugacy_splittedSetMOmega_logistic ⟨by norm_num, by norm_num⟩ ω hω
      logisticMap_add_229_125_mapsTo_Icc)

/-- At $a = 229/125 \in (1.56995, 2]$ ($\mu = 479/125$), `quadOp (splittedChaosCubic (229/125))`
is Li–Yorke chaotic on `splittedSetM0`, `splittedSetM1`, and `splittedSetMOmega ω` ($\omega \ge 0$).
-/
theorem isLiYorkeChaoticOn_splittedSets_witness (ω : ℝ) (hω : 0 ≤ ω) :
    IsLiYorkeChaoticOn (quadOp (splittedChaosCubic (229 / 125))) splittedSetM0 ∧
      IsLiYorkeChaoticOn (quadOp (splittedChaosCubic (229 / 125))) splittedSetM1 ∧
      IsLiYorkeChaoticOn (quadOp (splittedChaosCubic (229 / 125))) (splittedSetMOmega ω) := by
  have ha : (229 / 125 : ℝ) ∈ Set.Icc (-2) 2 := ⟨by norm_num, by norm_num⟩
  have hly : IsLiYorkeChaoticOn (logisticMap (2 + 229 / 125)) (Set.Icc 0 1) := by
    simpa only [show (2 : ℝ) + 229 / 125 = 479 / 125 by norm_num] using
      isLiYorkeChaoticOn_logisticMap_479_125
  exact ⟨isLiYorkeChaoticOn_of_leaf_compact isCompact_splittedSetM0
      (mapsTo_splittedSetM0 ha) logisticMap_add_229_125_mapsTo_Icc
      (isTopologicalConjugacy_splittedSetM0_logistic ha logisticMap_add_229_125_mapsTo_Icc) hly,
    isLiYorkeChaoticOn_of_leaf_compact isCompact_splittedSetM1
      (mapsTo_splittedSetM1 ha) logisticMap_add_229_125_mapsTo_Icc
      (isTopologicalConjugacy_splittedSetM1_logistic ha logisticMap_add_229_125_mapsTo_Icc) hly,
    isLiYorkeChaoticOn_of_leaf_compact (isCompact_splittedSetMOmega ω)
      (mapsTo_splittedSetMOmega ha ω) logisticMap_add_229_125_mapsTo_Icc
      (isTopologicalConjugacy_splittedSetMOmega_logistic ha ω hω
        logisticMap_add_229_125_mapsTo_Icc) hly⟩

/-- At $a = 229/125 \in (1.56995, 2]$, `splittedChaosCubic (229/125)` is a QnSO on $S^2$ for
which every invariant leaf fails `IsMetricDevaneyChaoticOn` while satisfying `IsLiYorkeChaoticOn`
via the period-$3$ orbit at $\mu = 479/125$. -/
theorem splittedChaosCubic_229_125_remark4_counterexample :
    (229 / 125 : ℝ) ∈ Set.Ioo (156995 / 100000) 2 ∧
      IsQuadNonStochasticOp (splittedChaosCubic (229 / 125)) ∧
      ¬ IsMetricDevaneyChaoticOn (quadOp (splittedChaosCubic (229 / 125))) splittedSetM0 ∧
      ¬ IsMetricDevaneyChaoticOn (quadOp (splittedChaosCubic (229 / 125))) splittedSetM1 ∧
      (∀ ω : ℝ, 0 ≤ ω →
        ¬ IsMetricDevaneyChaoticOn
            (quadOp (splittedChaosCubic (229 / 125))) (splittedSetMOmega ω)) ∧
      IsLiYorkeChaoticOn (quadOp (splittedChaosCubic (229 / 125))) splittedSetM0 ∧
      IsLiYorkeChaoticOn (quadOp (splittedChaosCubic (229 / 125))) splittedSetM1 ∧
      (∀ ω : ℝ, 0 ≤ ω →
        IsLiYorkeChaoticOn (quadOp (splittedChaosCubic (229 / 125))) (splittedSetMOmega ω)) := by
  refine ⟨⟨by norm_num, by norm_num⟩,
    isQuadNonStochasticOp_splittedChaosCubic_iff.mpr ⟨by norm_num, by norm_num⟩,
    not_isDevaneyChaoticOn_splittedSetM0_witness,
    not_isDevaneyChaoticOn_splittedSetM1_witness,
    not_isDevaneyChaoticOn_splittedSetMOmega_witness,
    (isLiYorkeChaoticOn_splittedSets_witness 0 le_rfl).1,
    (isLiYorkeChaoticOn_splittedSets_witness 0 le_rfl).2.1,
    fun ω hω ↦ (isLiYorkeChaoticOn_splittedSets_witness ω hω).2.2⟩

end SplittedChaosAndRemarkFour

end Papers.arxiv_2106_15958

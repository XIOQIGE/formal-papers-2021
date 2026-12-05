/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "A new look at the
   Hardy-Littlewood-Pólya inequality of majorization", arXiv:2104.11605 (arXiv:2104.11605v1),
   https://arxiv.org/abs/2104.11605, DOI: https://doi.org/10.1016/j.jmaa.2021.125211. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11605.MajorizationInequalities
public import Papers.arxiv_2104_11605.TwoBoxApprox

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Nondifferentiable Multivariate Majorization, Necessity of `2`-Box Monotonicity, and Weak Variants

This module formalizes Section 4.3 (`main.tex:911–1001`) of
`main.tex` (`arXiv:2104.11605v1`):

1. **Nondifferentiable majorization for `2`-box monotone convex maps**:
   by enclosing the finite supports in a compact sub-box `K ⊆ C` and passing to the uniform limit
   along smooth strongly convex approximants from `TwoBoxApprox.lean`, every scalar (`Φ : C → ℝ`)
   and vector-valued (`Φ : C → F` into an ordered normed space with closed positive cone, via
   positive continuous linear functionals `le_iff_forall_isPositiveCLM`) `2`-box monotone convex
   map on an open box `C ⊆ ℝ^d` satisfies the full-sum `L↓`- and `R↑`-majorization inequalities,
   together with positive-orthant (`C ⊆ (0, ∞)^d`) and discrete Dirac Bochner-integral
   specializations. Counterexamples on `(0, ∞)^2` show that the printed partial-sum upper limit
   `n` in `main.tex:924–925` must be the full index `N` when monotonicity of `Φ` is not assumed.
2. **Necessity of isotone differentials and `2`-box monotonicity**:
   explicit planar counterexamples for `negTwoGeomMean(u₀, u₁) = -2 √(u₀ u₁)` both on the closed
   nonnegative quadrant (`y₁ = (0, 0)` as written in `main.tex:978`) and strictly inside `(0, ∞)^2`
   (`y = ((7/4, 7/4), (1/4, 1/4))`), together with general converse theorems proving that two-point
   uniform `L↓`-majorization forces `IsIsotoneDerivOn Φ C` for any Gâteaux-differentiable map on an
   open set `C ⊆ E` and forces `IsTwoBoxMonotoneOn C Φ` for any continuous (in particular, convex)
   real-valued map on an open box `C ⊆ ℝ^d`.
3. **Weak majorization for `2`-box monotone convex maps (`main.tex:993–1000`)**:
   Prefix and full-sum inequalities under `WeakLDownMajorized` and `MonotoneOn Φ C` (scalar and
   vector-valued), a counterexample on `(0, ∞)^2` disproving `MonotoneOn Φ C` under
   `WeakRUpMajorized`, repaired prefix and full-sum inequalities under `WeakRUpMajorized` and
   `AntitoneOn Φ C`, and a nondifferentiable planar witness on `(0, ∞)^2`.

## Main declarations

* `not_ldownMajorized_twoBoxMonotone_prefix_unrepaired`,
  `not_rupMajorized_twoBoxMonotone_prefix_unrepaired`
* `LDownMajorized.twoBoxMonotone_convexOn_le`,
  `RUpMajorized.twoBoxMonotone_convexOn_le`,
  `LDownMajorized.vectorTwoBoxMonotone_convexOn_le`,
  `RUpMajorized.vectorTwoBoxMonotone_convexOn_le`,
  `LDownMajorized.integral_weightedDiracMeasure_vectorTwoBoxMonotone_convexOn_le`,
  `RUpMajorized.integral_weightedDiracMeasure_vectorTwoBoxMonotone_convexOn_le`
* `negTwoGeomMean_nonnegQuadrant_counterexample`,
  `negTwoGeomMean_posOrthant_counterexample`,
  `isIsotoneDerivOn_of_forall_ldownMajorized_two_le`,
  `isTwoBoxMonotoneOn_of_forall_ldownMajorized_two_le`,
  `ldownMajorized_convexOn_iff_isTwoBoxMonotoneOn`
* `WeakLDownMajorized.twoBoxMonotone_convexOn_prefix_le`,
  `WeakLDownMajorized.twoBoxMonotone_convexOn_le`,
  `WeakLDownMajorized.vectorTwoBoxMonotone_convexOn_prefix_le`,
  `WeakLDownMajorized.vectorTwoBoxMonotone_convexOn_le`,
  `not_weakRUpMajorized_twoBoxMonotone_monotoneOn_unrepaired`,
  `WeakRUpMajorized.twoBoxMonotone_convexOn_prefix_le`,
  `WeakRUpMajorized.twoBoxMonotone_convexOn_le`,
  `WeakRUpMajorized.vectorTwoBoxMonotone_convexOn_prefix_le`,
  `WeakRUpMajorized.vectorTwoBoxMonotone_convexOn_le`,
  `hinge_antitoneOn_convexOn_twoBoxMonotone_posOrthant`

## Source correspondence

Read against `main.tex` (`arXiv:2104.11605v1`, `main.tex:911–1001`):

* `\label{thmHLPgen2}` (`main.tex:915–961`):
  `not_ldownMajorized_twoBoxMonotone_prefix_unrepaired`,
  `not_rupMajorized_twoBoxMonotone_prefix_unrepaired`,
  `LDownMajorized.twoBoxMonotone_convexOn_le`,
  `RUpMajorized.twoBoxMonotone_convexOn_le`,
  `LDownMajorized.vectorTwoBoxMonotone_convexOn_le`,
  `RUpMajorized.vectorTwoBoxMonotone_convexOn_le`,
  `LDownMajorized.integral_weightedDiracMeasure_vectorTwoBoxMonotone_convexOn_le`,
  `RUpMajorized.integral_weightedDiracMeasure_vectorTwoBoxMonotone_convexOn_le`.
* `\label{remsuf}` (`main.tex:963–991`):
  `negTwoGeomMean_nonnegQuadrant_counterexample`,
  `negTwoGeomMean_posOrthant_counterexample`,
  `isIsotoneDerivOn_of_forall_ldownMajorized_two_le`,
  `isTwoBoxMonotoneOn_of_forall_ldownMajorized_two_le`,
  `ldownMajorized_convexOn_iff_isTwoBoxMonotoneOn`.
* Weak-majorization remark (`main.tex:993–1000`):
  `WeakLDownMajorized.twoBoxMonotone_convexOn_prefix_le` through
  `hinge_antitoneOn_convexOn_twoBoxMonotone_posOrthant`.

## Formalization notes

* **Theorem 6 (`\label{thmHLPgen2}`, `main.tex:924–925`)**: the displayed inequality writes upper
  summation index `n` instead of `N`, whereas the proof (`main.tex:945–956`) establishes the full
  sum `∑_{k=1}^N`; without `MonotoneOn` / `AntitoneOn`, strict prefix sums fail on `(0, ∞)^2`
  (`not_ldownMajorized_twoBoxMonotone_prefix_unrepaired`,
  `not_rupMajorized_twoBoxMonotone_prefix_unrepaired`).
* **Remark 5 (`\label{remsuf}`, `main.tex:978`)**: `y_2 = (0, 0)` lies on the boundary of
  `(0, ∞)^2`; `negTwoGeomMean_nonnegQuadrant_counterexample` verifies the printed pair on
  `[0, ∞)^2` and `negTwoGeomMean_posOrthant_counterexample` gives the interior repair
  `y = ((7/4, 7/4), (1/4, 1/4)) ∈ (0, ∞)^2`.
* **Remark 6 (`main.tex:994–996`)**: keeping `MonotoneOn Φ C` under `WeakRUpMajorized` fails on
  `(0, ∞)^2` (`not_weakRUpMajorized_twoBoxMonotone_monotoneOn_unrepaired`), repaired via
  `AntitoneOn Φ C` in `WeakRUpMajorized.twoBoxMonotone_convexOn_prefix_le` and
  `WeakRUpMajorized.vectorTwoBoxMonotone_convexOn_prefix_le`.
-/

public section

namespace Papers.arxiv_2104_11605

open Filter Finset Function MeasureTheory
open scoped Topology ContDiff

/-! ### 1. Private helpers: compact box hulls, reflection of boxes, and 2-point majorization -/

section Helpers

private lemma tendsto_sum_finset {ι α β : Type*} [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {g : ι → β}
    {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma convexOn_comp_neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    {C : Set E} {Φ : E → F} (hconv : ConvexOn ℝ C Φ) :
    ConvexOn ℝ {z | -z ∈ C} (fun z ↦ Φ (-z)) := by
  have hω := omegaConvexOn_zero_iff_convexOn.mpr hconv
  refine omegaConvexOn_zero_iff_convexOn.mp (omegaConvexOn_def _ _ _ |>.mpr
    ⟨fun u hu v hv a b ha hb hab ↦ ?_, fun u hu v hv t ht0 ht1 ↦ ?_⟩)
  · change -(a • u + b • v) ∈ C
    rw [neg_add, ← smul_neg, ← smul_neg]
    exact hω.convex hu hv ha hb hab
  · have hcomb : (1 - t) • (-u) + t • (-v) = -((1 - t) • u + t • v) := by
      rw [smul_neg, smul_neg, neg_add]
    simpa only [hcomb, Pi.zero_apply, smul_zero, sub_zero] using hω.ineq hu hv ht0 ht1

private lemma pair_mem_posOrthant_two {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) :
    ∀ k : Fin 2, (![WithLp.toLp 2 ![a₀, a₁], WithLp.toLp 2 ![b₀, b₁]] :
      Fin 2 → EuclideanSpace ℝ (Fin 2)) k ∈ posOrthant 2 := fun k ↦ by
  rw [mem_posOrthant_iff]
  intro j
  fin_cases k <;> fin_cases j <;> [exact ha₀; exact ha₁; exact hb₀; exact hb₁]

private lemma isTwoBoxMonotoneOn_comp_coord0 {C : Set (EuclideanSpace ℝ (Fin 2))} (g : ℝ → ℝ) :
    IsTwoBoxMonotoneOn C (fun u ↦ g (u 0)) :=
  isTwoBoxMonotoneOn_def C _ |>.mpr fun i j hij u vi wi vj wj _ _ _ ↦ by
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    simp [twoBoxIncrement_def, twoBoxUpdate_apply]

private lemma exists_isCompactBox_containing_pair {N d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)),
      IsCompactBox K ∧ (∀ k, x k ∈ K) ∧ (∀ k, y k ∈ K) ∧ K ⊆ C := by
  classical
  let s : Finset (EuclideanSpace ℝ (Fin d)) := univ.image x ∪ univ.image y
  have hsC : (s : Set (EuclideanSpace ℝ (Fin d))) ⊆ C := by
    intro z hz
    rcases mem_union.mp hz with hzx | hzy
    · obtain ⟨k, _, rfl⟩ := mem_image.mp hzx; exact hx k
    · obtain ⟨k, _, rfl⟩ := mem_image.mp hzy; exact hy k
  obtain ⟨K, hK, hsK, hKC⟩ := hC.exists_isCompactBox_subset hsC
  refine ⟨K, hK, fun k ↦ hsK ?_, fun k ↦ hsK ?_, hKC⟩
  · exact Finset.mem_coe.mpr (mem_union_left _ (mem_image_of_mem x (mem_univ k)))
  · exact Finset.mem_coe.mpr (mem_union_right _ (mem_image_of_mem y (mem_univ k)))

private lemma convexOn_comp_isPositiveCLM {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F]
    [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]
    {C : Set E} {Φ : E → F} (hconv : ConvexOn ℝ C Φ)
    {φ : F →L[ℝ] ℝ} (hφ : IsPositiveCLM φ) :
    ConvexOn ℝ C (φ ∘ Φ) := by
  have hω := omegaConvexOn_iff_forall_isPositiveCLM.mp
    (omegaConvexOn_zero_iff_convexOn.mpr hconv) φ hφ
  have hzero : φ ∘ (0 : ℝ → F) = 0 := by ext; simp
  rw [hzero] at hω
  exact omegaConvexOn_zero_iff_convexOn.mp hω

private lemma isOpenBox_neg {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C) :
    IsOpenBox {z | -z ∈ C} := by
  rcases isOpenBox_def C |>.mp hC with rfl | ⟨I, hI, rfl⟩
  · exact isOpenBox_def _ |>.mpr (Or.inl (by ext; simp))
  · refine isOpenBox_def _ |>.mpr (Or.inr ⟨fun k ↦ {t : ℝ | -t ∈ I k}, fun k ↦ ⟨?_, ?_⟩, ?_⟩)
    · exact (hI k).1.preimage continuous_neg
    · intro s hs t ht a b ha hb hab
      change -(a • s + b • t) ∈ I k
      rw [neg_add, ← smul_neg, ← smul_neg]
      exact (hI k).2 hs ht ha hb hab
    · ext z; simp

private lemma twoBoxUpdate_neg {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i j : Fin d)
    (ti tj : ℝ) :
    -twoBoxUpdate u i j ti tj = twoBoxUpdate (-u) i j (-ti) (-tj) := by
  ext k; simp only [PiLp.neg_apply, twoBoxUpdate_apply]
  split_ifs <;> rfl

private lemma isVectorTwoBoxMonotoneOn_comp_neg {d : ℕ} {F : Type*}
    [AddCommGroup F] [PartialOrder F]
    {C : Set (EuclideanSpace ℝ (Fin d))} {Φ : EuclideanSpace ℝ (Fin d) → F}
    (h2box : IsVectorTwoBoxMonotoneOn C Φ) :
    IsVectorTwoBoxMonotoneOn {z | -z ∈ C} (fun z ↦ Φ (-z)) := by
  refine isVectorTwoBoxMonotoneOn_def _ _ |>.mpr fun i j hij u vi wi vj wj hvi hvj hB ↦ ?_
  have hinc := isVectorTwoBoxMonotoneOn_def C Φ |>.mp h2box i j hij (-u)
    (-wi) (-vi) (-wj) (-vj) (neg_lt_neg hvi) (neg_lt_neg hvj) fun ti hti tj htj ↦ by
      have hmem : twoBoxUpdate u i j (-ti) (-tj) ∈ {z | -z ∈ C} :=
        hB (-ti) ⟨by linarith [hti.2], by linarith [hti.1]⟩ (-tj)
          ⟨by linarith [htj.2], by linarith [htj.1]⟩
      change -twoBoxUpdate u i j (-ti) (-tj) ∈ C at hmem
      rwa [twoBoxUpdate_neg, neg_neg, neg_neg] at hmem
  have heq : twoBoxIncrement (fun z ↦ Φ (-z)) u i j vi wi vj wj =
      twoBoxIncrement Φ (-u) i j (-wi) (-vi) (-wj) (-vj) := by
    simp only [twoBoxIncrement_def, twoBoxUpdate_neg]; abel
  rwa [heq]

private lemma isProbWeight_half : IsProbWeight (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
  isProbWeight_def _ |>.mpr ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩

private lemma ldownMajorized_half_fin2 {E : Type*} [AddCommMonoid E] [PartialOrder E]
    [Module ℝ E] [IsOrderedModule ℝ E] {x y : Fin 2 → E}
    (hx : x 1 ≤ x 0) (h0 : x 0 ≤ y 0)
    (hsum : (1 / 2 : ℝ) • x 0 + (1 / 2 : ℝ) • x 1 = (1 / 2 : ℝ) • y 0 + (1 / 2 : ℝ) • y 1) :
    LDownMajorized (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) x y := by
  refine ldownMajorized_def _ x y |>.mpr
    ⟨weakLDownMajorized_def _ x y |>.mpr ⟨isProbWeight_half, fun i j hij ↦ ?_, fun n ↦ ?_⟩,
      by rw [Fin.sum_univ_two, Fin.sum_univ_two]; exact hsum⟩
  · fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hx
    · exact absurd hij (by decide)
    · exact le_rfl
  · fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [show Iic (0 : Fin 2) = {0} by decide, sum_singleton, sum_singleton]
      exact smul_le_smul_of_nonneg_left h0 (by norm_num)
    · rw [show Iic (1 : Fin 2) = univ by decide, Fin.sum_univ_two, Fin.sum_univ_two, hsum]

private lemma weakRUpMajorized_half_fin2_local {E : Type*} [AddCommMonoid E] [PartialOrder E]
    [Module ℝ E] [IsOrderedModule ℝ E] {x y : Fin 2 → E}
    (hy : y 0 ≤ y 1) (h0 : x 0 ≤ y 0)
    (h1 : (1 / 2 : ℝ) • x 0 + (1 / 2 : ℝ) • x 1 ≤ (1 / 2 : ℝ) • y 0 + (1 / 2 : ℝ) • y 1) :
    WeakRUpMajorized (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) x y := by
  refine weakRUpMajorized_def _ x y |>.mpr ⟨isProbWeight_half, fun i j hij ↦ ?_, fun n ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hy
    · exact absurd hij (by decide)
    · exact le_rfl
  · fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [show Iic (0 : Fin 2) = {0} by decide, sum_singleton, sum_singleton]
      exact smul_le_smul_of_nonneg_left h0 (by norm_num)
    · rw [show Iic (1 : Fin 2) = univ by decide, Fin.sum_univ_two, Fin.sum_univ_two]
      exact h1

private lemma rupMajorized_half_fin2_local {E : Type*} [AddCommMonoid E] [PartialOrder E]
    [Module ℝ E] [IsOrderedModule ℝ E] {x y : Fin 2 → E}
    (hy : y 0 ≤ y 1) (h0 : x 0 ≤ y 0)
    (hsum : (1 / 2 : ℝ) • x 0 + (1 / 2 : ℝ) • x 1 = (1 / 2 : ℝ) • y 0 + (1 / 2 : ℝ) • y 1) :
    RUpMajorized (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) x y :=
  rupMajorized_def _ x y |>.mpr
    ⟨weakRUpMajorized_half_fin2_local hy h0 hsum.le,
      by rw [Fin.sum_univ_two, Fin.sum_univ_two]; exact hsum⟩

end Helpers

/-! ### 2. Nondifferentiable majorization for `2`-box monotone convex maps -/

section NondiffStrongMajorization

/-- Counterexample showing that without `MonotoneOn`, the partial-sum inequality
`∑ k ∈ Iic n, w k * Φ (x k) ≤ ∑ k ∈ Iic n, w k * Φ (y k)` fails at proper prefixes `n < N - 1`
under `LDownMajorized` on `(0, ∞)²`: `Φ(u₀, u₁) = -u₀` is convex and `2`-box monotone on
`posOrthant 2`, `x = ![(2, 1), (1, 1)] ≺_{L↓} y = ![(5/2, 1), (1/2, 1)]` with uniform weights
`1/2`, yet at `n = 0` one has `-1 > -5/4`. -/
theorem not_ldownMajorized_twoBoxMonotone_prefix_unrepaired :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := posOrthant 2
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ -u 0
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![1, 1]]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![5 / 2, 1], WithLp.toLp 2 ![1 / 2, 1]]
    IsOpenBox C ∧ C ⊆ posOrthant 2 ∧ (∀ k, x k ∈ C) ∧ (∀ k, y k ∈ C) ∧
      ConvexOn ℝ C Φ ∧ IsTwoBoxMonotoneOn C Φ ∧ LDownMajorized w x y ∧
      ¬ (∑ k ∈ Iic (0 : Fin 2), w k * Φ (x k) ≤ ∑ k ∈ Iic (0 : Fin 2), w k * Φ (y k)) := by
  intro C Φ w x y
  have hconv : ConvexOn ℝ C Φ :=
    ((-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap).convexOn (convex_posOrthant 2))
  have hmaj : LDownMajorized w x y :=
    ldownMajorized_half_fin2 (fun j ↦ by fin_cases j <;> norm_num [x])
      (fun j ↦ by fin_cases j <;> norm_num [x, y])
      (by ext j; fin_cases j <;> norm_num [x, y])
  refine ⟨isOpenBox_posOrthant 2, Set.Subset.rfl,
    pair_mem_posOrthant_two (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    pair_mem_posOrthant_two (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hconv, isTwoBoxMonotoneOn_comp_coord0 Neg.neg, hmaj, ?_⟩
  rw [show Iic (0 : Fin 2) = {0} by decide, sum_singleton, sum_singleton]
  norm_num [w, Φ, x, y]

/-- Dual counterexample showing that without `AntitoneOn`, the partial-sum inequality
`∑ k ∈ Iic n, w k * Φ (y k) ≤ ∑ k ∈ Iic n, w k * Φ (x k)` fails at `n = 0` under `RUpMajorized`
on `(0, ∞)²`: `Φ(u₀, u₁) = u₀` is convex and `2`-box monotone on `posOrthant 2`,
`x = ![(1/2, 1), (5/2, 1)] ≺_{R↑} y = ![(1, 1), (2, 1)]` with weights `1/2`, yet `1/2 > 1/4`. -/
theorem not_rupMajorized_twoBoxMonotone_prefix_unrepaired :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := posOrthant 2
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ u 0
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 2, 1], WithLp.toLp 2 ![5 / 2, 1]]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![2, 1]]
    IsOpenBox C ∧ C ⊆ posOrthant 2 ∧ (∀ k, x k ∈ C) ∧ (∀ k, y k ∈ C) ∧
      ConvexOn ℝ C Φ ∧ IsTwoBoxMonotoneOn C Φ ∧ RUpMajorized w x y ∧
      ¬ (∑ k ∈ Iic (0 : Fin 2), w k * Φ (y k) ≤ ∑ k ∈ Iic (0 : Fin 2), w k * Φ (x k)) := by
  intro C Φ w x y
  have hconv : ConvexOn ℝ C Φ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.convexOn (convex_posOrthant 2))
  have hmaj : RUpMajorized w x y :=
    rupMajorized_half_fin2_local (fun j ↦ by fin_cases j <;> norm_num [y])
      (fun j ↦ by fin_cases j <;> norm_num [x, y])
      (by ext j; fin_cases j <;> norm_num [x, y])
  refine ⟨isOpenBox_posOrthant 2, Set.Subset.rfl,
    pair_mem_posOrthant_two (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    pair_mem_posOrthant_two (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hconv, isTwoBoxMonotoneOn_comp_coord0 id, hmaj, ?_⟩
  rw [show Iic (0 : Fin 2) = {0} by decide, sum_singleton, sum_singleton]
  norm_num [w, Φ, x, y]

/-- **Nondifferentiable multivariate `L↓`-majorization inequality (scalar case)**: if `C ⊆ ℝ^d` is
an open box, `x ≺_{L↓} y` with supports in `C`, and `Φ : ℝ^d → ℝ` is convex and `2`-box monotone
on `C`, then `∑ k, w k * Φ (x k) ≤ ∑ k, w k * Φ (y k)`. -/
theorem LDownMajorized.twoBoxMonotone_convexOn_le {N d : ℕ} {w : Fin N → ℝ}
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (h : LDownMajorized w x y)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hconv : ConvexOn ℝ C Φ)
    (h2box : IsTwoBoxMonotoneOn C Φ) :
    ∑ k, w k * Φ (x k) ≤ ∑ k, w k * Φ (y k) := by
  obtain ⟨K, hK, hxK, hyK, hKC⟩ := exists_isCompactBox_containing_pair hC hx hy
  obtain ⟨U, Φseq, αseq, hU, hKU, _, hα, hcd, hsc, hiso, htend⟩ :=
    approx_twoBoxMonotone_convexOn hC hK hKC hconv h2box
  have hstep : ∀ m : ℕ, ∑ k, w k * Φseq m (x k) ≤ ∑ k, w k * Φseq m (y k) := fun m ↦ by
    have hdiff : GateauxDifferentiableOn (Φseq m) U :=
      gateauxDifferentiableOn_of_differentiableOn
        ((hcd m).differentiable (by simp)).differentiableOn hU.isOpen
    simpa only [smul_eq_mul] using h.convexOn_le (fun k ↦ hKU (hxK k)) (fun k ↦ hKU (hyK k))
      ((hsc m).convexOn fun r ↦ by have := (hα m).le; positivity) hdiff (hiso m)
  have htend_x : Tendsto (fun m ↦ ∑ k, w k * Φseq m (x k)) atTop (𝓝 (∑ k, w k * Φ (x k))) :=
    tendsto_sum_finset univ fun k _ ↦ tendsto_const_nhds.mul (htend.tendsto_at (hxK k))
  have htend_y : Tendsto (fun m ↦ ∑ k, w k * Φseq m (y k)) atTop (𝓝 (∑ k, w k * Φ (y k))) :=
    tendsto_sum_finset univ fun k _ ↦ tendsto_const_nhds.mul (htend.tendsto_at (hyK k))
  exact le_of_tendsto_of_tendsto htend_x htend_y (Eventually.of_forall hstep)

/-- **Nondifferentiable multivariate `R↑`-majorization inequality (scalar case)**: if `C ⊆ ℝ^d` is
an open box, `x ≺_{R↑} y` with supports in `C`, and `Φ : ℝ^d → ℝ` is convex and `2`-box monotone
on `C`, then `∑ k, w k * Φ (y k) ≤ ∑ k, w k * Φ (x k)`. -/
theorem RUpMajorized.twoBoxMonotone_convexOn_le {N d : ℕ} {w : Fin N → ℝ}
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (h : RUpMajorized w x y)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hconv : ConvexOn ℝ C Φ)
    (h2box : IsTwoBoxMonotoneOn C Φ) :
    ∑ k, w k * Φ (y k) ≤ ∑ k, w k * Φ (x k) := by
  have hneg := (rupMajorized_iff_neg.mp h).twoBoxMonotone_convexOn_le (isOpenBox_neg hC)
    (fun k ↦ by simpa using hy k) (fun k ↦ by simpa using hx k)
    (convexOn_comp_neg hconv)
    (isVectorTwoBoxMonotoneOn_real_iff.mp
      (isVectorTwoBoxMonotoneOn_comp_neg (isVectorTwoBoxMonotoneOn_real_iff.mpr h2box)))
  simpa only [Pi.neg_apply, neg_neg] using hneg

/-- **Nondifferentiable multivariate `L↓`-majorization inequality (vector-valued case)**: if
`C ⊆ ℝ^d` is an open box, `F` is an ordered real normed space with closed positive cone,
`x ≺_{L↓} y` with supports in `C`, and `Φ : ℝ^d → F` is convex and vector `2`-box monotone on `C`,
then `∑ k, w k • Φ (x k) ≤ ∑ k, w k • Φ (y k)`. -/
theorem LDownMajorized.vectorTwoBoxMonotone_convexOn_le {N d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]
    {w : Fin N → ℝ} {x y : Fin N → EuclideanSpace ℝ (Fin d)} (h : LDownMajorized w x y)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : EuclideanSpace ℝ (Fin d) → F} (hconv : ConvexOn ℝ C Φ)
    (h2box : IsVectorTwoBoxMonotoneOn C Φ) :
    ∑ k, w k • Φ (x k) ≤ ∑ k, w k • Φ (y k) := by
  refine le_iff_forall_isPositiveCLM.mpr fun φ hφ ↦ ?_
  simp only [map_sum, map_smul, smul_eq_mul]
  exact h.twoBoxMonotone_convexOn_le hC hx hy (convexOn_comp_isPositiveCLM hconv hφ)
    (isVectorTwoBoxMonotoneOn_iff_forall_isPositiveCLM.mp h2box φ hφ)

/-- **Nondifferentiable multivariate `R↑`-majorization inequality (vector-valued case)**: if
`C ⊆ ℝ^d` is an open box, `F` is an ordered real normed space with closed positive cone,
`x ≺_{R↑} y` with supports in `C`, and `Φ : ℝ^d → F` is convex and vector `2`-box monotone on `C`,
then `∑ k, w k • Φ (y k) ≤ ∑ k, w k • Φ (x k)`. -/
theorem RUpMajorized.vectorTwoBoxMonotone_convexOn_le {N d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]
    {w : Fin N → ℝ} {x y : Fin N → EuclideanSpace ℝ (Fin d)} (h : RUpMajorized w x y)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : EuclideanSpace ℝ (Fin d) → F} (hconv : ConvexOn ℝ C Φ)
    (h2box : IsVectorTwoBoxMonotoneOn C Φ) :
    ∑ k, w k • Φ (y k) ≤ ∑ k, w k • Φ (x k) := by
  refine le_iff_forall_isPositiveCLM.mpr fun φ hφ ↦ ?_
  simp only [map_sum, map_smul, smul_eq_mul]
  exact h.twoBoxMonotone_convexOn_le hC hx hy (convexOn_comp_isPositiveCLM hconv hφ)
    (isVectorTwoBoxMonotoneOn_iff_forall_isPositiveCLM.mp h2box φ hφ)

/-- Bochner-integral formulation of `LDownMajorized.vectorTwoBoxMonotone_convexOn_le` for discrete
probability measures `weightedDiracMeasure w x` and `weightedDiracMeasure w y`. -/
theorem LDownMajorized.integral_weightedDiracMeasure_vectorTwoBoxMonotone_convexOn_le {N d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    [MeasurableSingletonClass (EuclideanSpace ℝ (Fin d))]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]
    {w : Fin N → ℝ} {x y : Fin N → EuclideanSpace ℝ (Fin d)} (h : LDownMajorized w x y)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : EuclideanSpace ℝ (Fin d) → F} (hconv : ConvexOn ℝ C Φ)
    (h2box : IsVectorTwoBoxMonotoneOn C Φ) :
    ∫ z, Φ z ∂(weightedDiracMeasure w x) ≤ ∫ z, Φ z ∂(weightedDiracMeasure w y) := by
  rw [h.isProbWeight.integral_weightedDiracMeasure x Φ,
    h.isProbWeight.integral_weightedDiracMeasure y Φ]
  exact h.vectorTwoBoxMonotone_convexOn_le hC hx hy hconv h2box

/-- Bochner-integral formulation of `RUpMajorized.vectorTwoBoxMonotone_convexOn_le` for discrete
probability measures `weightedDiracMeasure w x` and `weightedDiracMeasure w y`. -/
theorem RUpMajorized.integral_weightedDiracMeasure_vectorTwoBoxMonotone_convexOn_le {N d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    [MeasurableSingletonClass (EuclideanSpace ℝ (Fin d))]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]
    {w : Fin N → ℝ} {x y : Fin N → EuclideanSpace ℝ (Fin d)} (h : RUpMajorized w x y)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : EuclideanSpace ℝ (Fin d) → F} (hconv : ConvexOn ℝ C Φ)
    (h2box : IsVectorTwoBoxMonotoneOn C Φ) :
    ∫ z, Φ z ∂(weightedDiracMeasure w y) ≤ ∫ z, Φ z ∂(weightedDiracMeasure w x) := by
  rw [h.isProbWeight.integral_weightedDiracMeasure x Φ,
    h.isProbWeight.integral_weightedDiracMeasure y Φ]
  exact h.vectorTwoBoxMonotone_convexOn_le hC hx hy hconv h2box

end NondiffStrongMajorization

/-! ### 3. Necessity of isotone differentials and `2`-box monotonicity -/

section Necessity

private lemma sqrt_three_halves_add_sqrt_half_lt_two :
    Real.sqrt (3 / 2) + Real.sqrt (1 / 2) < 2 := by
  have hs_pos : 0 ≤ Real.sqrt (3 / 2) + Real.sqrt (1 / 2) := by positivity
  have hprod : Real.sqrt (3 / 2) * Real.sqrt (1 / 2) = Real.sqrt (3 / 4) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  have hlt1 : Real.sqrt (3 / 4) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : (Real.sqrt (3 / 2) + Real.sqrt (1 / 2)) ^ 2 < 4 := by
    calc (Real.sqrt (3 / 2) + Real.sqrt (1 / 2)) ^ 2
        = Real.sqrt (3 / 2) ^ 2 + Real.sqrt (1 / 2) ^ 2 +
            2 * (Real.sqrt (3 / 2) * Real.sqrt (1 / 2)) := by ring
      _ = 3 / 2 + 1 / 2 + 2 * Real.sqrt (3 / 4) := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), hprod]
      _ < 4 := by linarith
  nlinarith

/-- Planar boundary counterexample on `[0, ∞)²` showing that convexity without `2`-box
monotonicity is insufficient for `L↓`-majorization: `negTwoGeomMean(u₀, u₁) = -2 √(u₀ u₁)` is
convex on `{u | ∀ k, 0 ≤ u k}` and `x = ![(3/2, 1), (1/2, 1)] ≺_{L↓} y = ![(2, 2), (0, 0)]` with
weights `1/2`, yet `negTwoGeomMean (y 0) + negTwoGeomMean (y 1) = -4 <
negTwoGeomMean (x 0) + negTwoGeomMean (x 1)`. -/
theorem negTwoGeomMean_nonnegQuadrant_counterexample :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := {u | ∀ k, 0 ≤ u k}
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![3 / 2, 1], WithLp.toLp 2 ![1 / 2, 1]]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 2], WithLp.toLp 2 ![0, 0]]
    ConvexOn ℝ Q negTwoGeomMean ∧ (∀ k, x k ∈ Q) ∧ (∀ k, y k ∈ Q) ∧ LDownMajorized w x y ∧
      negTwoGeomMean (y 0) + negTwoGeomMean (y 1) = -4 ∧
      negTwoGeomMean (y 0) + negTwoGeomMean (y 1) <
        negTwoGeomMean (x 0) + negTwoGeomMean (x 1) := by
  intro Q w x y
  have hQ_conv : Convex ℝ Q := fun u hu v hv a b ha hb _ k ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hu k)) (mul_nonneg hb (hv k))
  have hconv : ConvexOn ℝ Q negTwoGeomMean := by
    refine ⟨hQ_conv, fun u hu v hv a b ha hb _ ↦ ?_⟩
    simp only [negTwoGeomMean_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hu0 : 0 ≤ u 0 := hu 0; have hu1 : 0 ≤ u 1 := hu 1
    have hv0 : 0 ≤ v 0 := hv 0; have hv1 : 0 ≤ v 1 := hv 1
    have hsq : (a * Real.sqrt (u 0 * u 1) + b * Real.sqrt (v 0 * v 1)) ^ 2 ≤
        (a * u 0 + b * v 0) * (a * u 1 + b * v 1) := by
      rw [Real.sqrt_mul hu0, Real.sqrt_mul hv0]
      let r0 := Real.sqrt (u 0); let r1 := Real.sqrt (u 1)
      let s0 := Real.sqrt (v 0); let s1 := Real.sqrt (v 1)
      have h1 : (a * r0 ^ 2 + b * s0 ^ 2) * (a * r1 ^ 2 + b * s1 ^ 2) -
          (a * (r0 * r1) + b * (s0 * s1)) ^ 2 = a * b * (r0 * s1 - s0 * r1) ^ 2 := by ring
      rw [show r0 ^ 2 = u 0 from Real.sq_sqrt hu0, show r1 ^ 2 = u 1 from Real.sq_sqrt hu1,
        show s0 ^ 2 = v 0 from Real.sq_sqrt hv0, show s1 ^ 2 = v 1 from Real.sq_sqrt hv1] at h1
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (r0 * s1 - s0 * r1))]
    linarith [Real.le_sqrt_of_sq_le hsq]
  have hxQ : ∀ k, x k ∈ Q := fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num [x]
  have hyQ : ∀ k, y k ∈ Q := fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num [y]
  have hmaj : LDownMajorized w x y :=
    ldownMajorized_half_fin2 (fun j ↦ by fin_cases j <;> norm_num [x])
      (fun j ↦ by fin_cases j <;> norm_num [x, y])
      (by ext j; fin_cases j <;> norm_num [x, y])
  have hy_val : negTwoGeomMean (y 0) + negTwoGeomMean (y 1) = -4 := by
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, negTwoGeomMean_apply]
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨hconv, hxQ, hyQ, hmaj, hy_val, ?_⟩
  rw [hy_val]
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, negTwoGeomMean_apply, mul_one]
  linarith [sqrt_three_halves_add_sqrt_half_lt_two]

/-- Interior planar counterexample strictly inside `(0, ∞)²`: `negTwoGeomMean` is `C^∞` and
convex on `posOrthant 2` (with non-isotone differential), and
`x = ![(3/2, 1), (1/2, 1)] ≺_{L↓} y = ![(7/4, 7/4), (1/4, 1/4)]` in `posOrthant 2` with weights
`1/2`, yet `∑ k, w k * negTwoGeomMean (y k) < ∑ k, w k * negTwoGeomMean (x k)`. -/
theorem negTwoGeomMean_posOrthant_counterexample :
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![3 / 2, 1], WithLp.toLp 2 ![1 / 2, 1]]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![7 / 4, 7 / 4], WithLp.toLp 2 ![1 / 4, 1 / 4]]
    ContDiffOn ℝ ∞ negTwoGeomMean (posOrthant 2) ∧ ConvexOn ℝ (posOrthant 2) negTwoGeomMean ∧
      ¬ IsIsotoneDerivOn negTwoGeomMean (posOrthant 2) ∧
      (∀ k, x k ∈ posOrthant 2) ∧ (∀ k, y k ∈ posOrthant 2) ∧ LDownMajorized w x y ∧
      ∑ k, w k * negTwoGeomMean (y k) = -2 ∧
      ∑ k, w k * negTwoGeomMean (y k) < ∑ k, w k * negTwoGeomMean (x k) := by
  intro w x y
  have hxP : ∀ k, x k ∈ posOrthant 2 := pair_mem_posOrthant_two (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hyP : ∀ k, y k ∈ posOrthant 2 := pair_mem_posOrthant_two (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hmaj : LDownMajorized w x y :=
    ldownMajorized_half_fin2 (fun j ↦ by fin_cases j <;> norm_num [x])
      (fun j ↦ by fin_cases j <;> norm_num [x, y])
      (by ext j; fin_cases j <;> norm_num [x, y])
  have hy_sum : ∑ k, w k * negTwoGeomMean (y k) = -2 := by
    rw [Fin.sum_univ_two]
    simp only [w, y, Matrix.cons_val_zero, Matrix.cons_val_one, negTwoGeomMean_apply]
    rw [show (7 / 4 : ℝ) * (7 / 4) = (7 / 4) ^ 2 by ring, Real.sqrt_sq (by norm_num),
      show (1 / 4 : ℝ) * (1 / 4) = (1 / 4) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨contDiffOn_negTwoGeomMean, convexOn_negTwoGeomMean, not_isIsotoneDerivOn_negTwoGeomMean,
    hxP, hyP, hmaj, hy_sum, ?_⟩
  rw [hy_sum, Fin.sum_univ_two]
  simp only [w, x, Matrix.cons_val_zero, Matrix.cons_val_one, negTwoGeomMean_apply, mul_one]
  linarith [sqrt_three_halves_add_sqrt_half_lt_two]

/-- **Necessity of isotone Gâteaux differential**: in ordered real normed spaces `E` and `F` with
closed positive cone in `F`, if `C ⊆ E` is open, `Φ : E → F` is Gâteaux differentiable on `C`, and
every uniform `2`-point `L↓`-majorized pair in `C` satisfies
`∑ k, (1 / 2 : ℝ) • Φ (x k) ≤ ∑ k, (1 / 2 : ℝ) • Φ (y k)`, then `Φ` has an isotone Gâteaux
differential on `C`. -/
theorem isIsotoneDerivOn_of_forall_ldownMajorized_two_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]
    {C : Set E} (hC : IsOpen C) {Φ : E → F} (hdiff : GateauxDifferentiableOn Φ C)
    (hmaj : ∀ x y : Fin 2 → E, (∀ k, x k ∈ C) → (∀ k, y k ∈ C) →
      LDownMajorized (fun _ ↦ (1 / 2 : ℝ)) x y →
      ∑ k, (1 / 2 : ℝ) • Φ (x k) ≤ ∑ k, (1 / 2 : ℝ) • Φ (y k)) :
    IsIsotoneDerivOn Φ C := by
  refine isIsotoneDerivOn_def Φ C |>.mpr fun a ha b hb hab ↦
    operatorConeLe_def _ _ |>.mpr fun v hv ↦ ?_
  have hmem_a : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), a - t • v ∈ C := by
    have hcont : Continuous (fun t : ℝ ↦ a - t • v) := by fun_prop
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hC.mem_nhds ha)
  have hmem_b : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), b + t • v ∈ C := by
    have hcont : Continuous (fun t : ℝ ↦ b + t • v) := by fun_prop
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hC.mem_nhds hb)
  have hda : HasLineDerivAt ℝ Φ (_root_.gateauxDeriv ℝ Φ a (-v)) a (-v) :=
    _root_.hasGateauxDerivAt_iff.mp
      (gateauxDifferentiableOn_def Φ C |>.mp hdiff a ha).hasGateauxDerivAt (-v)
  have hdb : HasLineDerivAt ℝ Φ (_root_.gateauxDeriv ℝ Φ b v) b v :=
    _root_.hasGateauxDerivAt_iff.mp
      (gateauxDifferentiableOn_def Φ C |>.mp hdiff b hb).hasGateauxDerivAt v
  have htend_a : Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ a - Φ (a - t • v)))
      (𝓝[>] 0) (𝓝 (_root_.gateauxDeriv ℝ Φ a v)) := by
    have hneg := hda.tendsto_slope_zero_right.neg
    rw [map_neg, neg_neg] at hneg
    refine hneg.congr fun t ↦ ?_
    rw [smul_neg, ← sub_eq_add_neg, ← smul_neg, neg_sub]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ • (Φ a - Φ (a - t • v)) ≤ t⁻¹ • (Φ (b + t • v) - Φ b) := by
    filter_upwards [nhdsWithin_le_nhds hmem_a, nhdsWithin_le_nhds hmem_b,
      self_mem_nhdsWithin] with t hta htb (ht0 : 0 < t)
    let x : Fin 2 → E := ![b, a]
    let y : Fin 2 → E := ![b + t • v, a - t • v]
    have hxC : ∀ k, x k ∈ C := fun k ↦ by fin_cases k <;> [exact hb; exact ha]
    have hyC : ∀ k, y k ∈ C := fun k ↦ by fin_cases k <;> [exact htb; exact hta]
    have hxy : LDownMajorized (fun _ ↦ (1 / 2 : ℝ)) x y :=
      ldownMajorized_half_fin2 hab (le_add_of_nonneg_right (smul_nonneg ht0.le hv))
        (by dsimp only [x, y]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_add, smul_sub]; abel)
    have hle := hmaj x y hxC hyC hxy
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hle
    have htwo := smul_le_smul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, ← mul_smul] at htwo
    norm_num at htwo
    have hsub : Φ a - Φ (a - t • v) ≤ Φ (b + t • v) - Φ b := calc
      Φ a - Φ (a - t • v)
          = -Φ b + (Φ b + Φ a) - Φ (a - t • v) := by abel
      _ ≤ -Φ b + (Φ (b + t • v) + Φ (a - t • v)) - Φ (a - t • v) :=
          sub_le_sub_right (add_le_add_right htwo _) _
      _ = Φ (b + t • v) - Φ b := by abel
    exact smul_le_smul_of_nonneg_left hsub (inv_nonneg.mpr ht0.le)
  exact le_of_tendsto_of_tendsto htend_a hdb.tendsto_slope_zero_right hev

/-- **Necessity of `2`-box monotonicity**: if `Φ : ℝ^d → ℝ` is continuous on `C ⊆ ℝ^d` and every
uniform `2`-point `L↓`-majorized pair in `C` satisfies
`∑ k, (1 / 2 : ℝ) * Φ (x k) ≤ ∑ k, (1 / 2 : ℝ) * Φ (y k)`, then `Φ` is `2`-box monotone on `C`. -/
theorem isTwoBoxMonotoneOn_of_forall_ldownMajorized_two_le {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : ContinuousOn Φ C)
    (hmaj : ∀ x y : Fin 2 → EuclideanSpace ℝ (Fin d), (∀ k, x k ∈ C) → (∀ k, y k ∈ C) →
      LDownMajorized (fun _ ↦ (1 / 2 : ℝ)) x y →
      ∑ k, (1 / 2 : ℝ) * Φ (x k) ≤ ∑ k, (1 / 2 : ℝ) * Φ (y k)) :
    IsTwoBoxMonotoneOn C Φ := by
  refine isTwoBoxMonotoneOn_def C Φ |>.mpr fun i j hij u vi wi vj wj hvi hvj hB ↦ ?_
  let δ : ℕ → ℝ := fun n ↦ (wj - vj) / ((n : ℝ) + 2)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ div_pos (sub_pos.mpr hvj) (by positivity)
  have hδ_le : ∀ n : ℕ, δ n ≤ wj - vj := fun n ↦ div_le_self (sub_nonneg.mpr hvj.le) (by linarith)
  have htel : ∀ n : ℕ,
      Φ (twoBoxUpdate u i j vi (wj - δ n)) - Φ (twoBoxUpdate u i j vi vj) ≤
        Φ (twoBoxUpdate u i j wi wj) - Φ (twoBoxUpdate u i j wi (vj + δ n)) := fun n ↦ by
    have hstep : ∀ k ∈ range (n + 1),
        Φ (twoBoxUpdate u i j vi (vj + ((k : ℝ) + 1) * δ n)) -
            Φ (twoBoxUpdate u i j vi (vj + (k : ℝ) * δ n)) ≤
          Φ (twoBoxUpdate u i j wi (vj + ((k : ℝ) + 2) * δ n)) -
            Φ (twoBoxUpdate u i j wi (vj + ((k : ℝ) + 1) * δ n)) := fun k hk ↦ by
      have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hk))
      have hmul_tot : ((n : ℝ) + 2) * δ n = wj - vj := mul_div_cancel₀ _ (by positivity)
      let s0 := vj + (k : ℝ) * δ n
      let s1 := vj + ((k : ℝ) + 1) * δ n
      let s2 := vj + ((k : ℝ) + 2) * δ n
      have hs0 : s0 ∈ Set.Icc vj wj :=
        ⟨by dsimp only [s0]; nlinarith [Nat.cast_nonneg (α := ℝ) k, hδ_pos n],
         by dsimp only [s0]; nlinarith [hδ_pos n, hmul_tot]⟩
      have hs1 : s1 ∈ Set.Icc vj wj :=
        ⟨by dsimp only [s1]; nlinarith [Nat.cast_nonneg (α := ℝ) k, hδ_pos n],
         by dsimp only [s1]; nlinarith [hδ_pos n, hmul_tot]⟩
      have hs2 : s2 ∈ Set.Icc vj wj :=
        ⟨by dsimp only [s2]; nlinarith [Nat.cast_nonneg (α := ℝ) k, hδ_pos n],
         by dsimp only [s2]; nlinarith [hδ_pos n, hmul_tot]⟩
      let x : Fin 2 → EuclideanSpace ℝ (Fin d) :=
        ![twoBoxUpdate u i j wi s1, twoBoxUpdate u i j vi s1]
      let y : Fin 2 → EuclideanSpace ℝ (Fin d) :=
        ![twoBoxUpdate u i j wi s2, twoBoxUpdate u i j vi s0]
      have hxC : ∀ r, x r ∈ C := fun r ↦ by
        fin_cases r
        · exact hB wi (Set.right_mem_Icc.mpr hvi.le) s1 hs1
        · exact hB vi (Set.left_mem_Icc.mpr hvi.le) s1 hs1
      have hyC : ∀ r, y r ∈ C := fun r ↦ by
        fin_cases r
        · exact hB wi (Set.right_mem_Icc.mpr hvi.le) s2 hs2
        · exact hB vi (Set.left_mem_Icc.mpr hvi.le) s0 hs0
      have hxy : LDownMajorized (fun _ ↦ (1 / 2 : ℝ)) x y :=
        ldownMajorized_half_fin2
          (fun r ↦ by
            change twoBoxUpdate u i j vi s1 r ≤ twoBoxUpdate u i j wi s1 r
            simp only [twoBoxUpdate_apply]; split_ifs <;> linarith)
          (fun r ↦ by
            change twoBoxUpdate u i j wi s1 r ≤ twoBoxUpdate u i j wi s2 r
            dsimp only [s1, s2]
            simp only [twoBoxUpdate_apply]; split_ifs <;> linarith [hδ_pos n])
          (by
            ext r
            simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
              PiLp.smul_apply, smul_eq_mul, twoBoxUpdate_apply]
            dsimp only [s0, s1, s2]
            split_ifs <;> ring)
      have hle := hmaj x y hxC hyC hxy
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at hle
      simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
      linarith
    have hsum := sum_le_sum hstep
    have hlhs : ∑ k ∈ range (n + 1),
        (Φ (twoBoxUpdate u i j vi (vj + ((k : ℝ) + 1) * δ n)) -
          Φ (twoBoxUpdate u i j vi (vj + (k : ℝ) * δ n))) =
        Φ (twoBoxUpdate u i j vi (wj - δ n)) - Φ (twoBoxUpdate u i j vi vj) := by
      have h1 := sum_range_sub (fun k : ℕ ↦ Φ (twoBoxUpdate u i j vi (vj + (k : ℝ) * δ n))) (n + 1)
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero] at h1
      have htop : vj + ((n : ℝ) + 1) * δ n = wj - δ n := by
        dsimp only [δ]; field_simp; ring
      rwa [htop] at h1
    have hrhs : ∑ k ∈ range (n + 1),
        (Φ (twoBoxUpdate u i j wi (vj + ((k : ℝ) + 2) * δ n)) -
          Φ (twoBoxUpdate u i j wi (vj + ((k : ℝ) + 1) * δ n))) =
        Φ (twoBoxUpdate u i j wi wj) - Φ (twoBoxUpdate u i j wi (vj + δ n)) := by
      have h2 := sum_range_sub
        (fun k : ℕ ↦ Φ (twoBoxUpdate u i j wi (vj + ((k : ℝ) + 1) * δ n))) (n + 1)
      have hcongr : ∑ k ∈ range (n + 1),
          (Φ (twoBoxUpdate u i j wi (vj + ((k : ℝ) + 2) * δ n)) -
            Φ (twoBoxUpdate u i j wi (vj + ((k : ℝ) + 1) * δ n))) =
          ∑ k ∈ range (n + 1),
            (Φ (twoBoxUpdate u i j wi (vj + (((k + 1 : ℕ) : ℝ) + 1) * δ n)) -
              Φ (twoBoxUpdate u i j wi (vj + ((k : ℝ) + 1) * δ n))) :=
        sum_congr rfl fun k _ ↦ by
          rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
      rw [hcongr, h2]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, one_mul]
      have htop : vj + ((n : ℝ) + 1 + 1) * δ n = wj := by
        dsimp only [δ]; rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
        field_simp; ring
      rw [htop]
    linarith [hsum, hlhs, hrhs]
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [δ, div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have hcont_upd : ∀ c : ℝ, Continuous (fun t : ℝ ↦ twoBoxUpdate u i j c t) := fun c ↦ by
    rw [funext (twoBoxUpdate_eq_add_smul_right u i j c)]; fun_prop
  have htend_left : Tendsto (fun n : ℕ ↦ Φ (twoBoxUpdate u i j vi (wj - δ n)) -
      Φ (twoBoxUpdate u i j vi vj)) atTop
      (𝓝 (Φ (twoBoxUpdate u i j vi wj) - Φ (twoBoxUpdate u i j vi vj))) := by
    refine Tendsto.sub ?_ tendsto_const_nhds
    refine (hcont _ (hB vi (Set.left_mem_Icc.mpr hvi.le) wj
      (Set.right_mem_Icc.mpr hvj.le))).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
        hB vi (Set.left_mem_Icc.mpr hvi.le) (wj - δ n) ⟨by linarith [hδ_le n],
          by linarith [hδ_pos n]⟩⟩)
    have hsub : Tendsto (fun n : ℕ ↦ wj - δ n) atTop (𝓝 (wj - 0)) :=
      tendsto_const_nhds.sub hδ_zero
    rw [sub_zero] at hsub
    exact (hcont_upd vi).tendsto wj |>.comp hsub
  have htend_right : Tendsto (fun n : ℕ ↦ Φ (twoBoxUpdate u i j wi wj) -
      Φ (twoBoxUpdate u i j wi (vj + δ n))) atTop
      (𝓝 (Φ (twoBoxUpdate u i j wi wj) - Φ (twoBoxUpdate u i j wi vj))) := by
    refine tendsto_const_nhds.sub ?_
    refine (hcont _ (hB wi (Set.right_mem_Icc.mpr hvi.le) vj
      (Set.left_mem_Icc.mpr hvj.le))).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
        hB wi (Set.right_mem_Icc.mpr hvi.le) (vj + δ n) ⟨by linarith [hδ_pos n],
          by linarith [hδ_le n]⟩⟩)
    have hadd : Tendsto (fun n : ℕ ↦ vj + δ n) atTop (𝓝 (vj + 0)) :=
      tendsto_const_nhds.add hδ_zero
    rw [add_zero] at hadd
    exact (hcont_upd wi).tendsto vj |>.comp hadd
  have hlim := le_of_tendsto_of_tendsto htend_left htend_right (Eventually.of_forall htel)
  rw [twoBoxIncrement_def]
  linarith

/-- **Exact characterization of `L↓`-majorization for convex functions on open boxes**: for a
convex function `Φ : ℝ^d → ℝ` on an open box `C ⊆ ℝ^d`, `∑ k, w k * Φ (x k) ≤ ∑ k, w k * Φ (y k)`
holds for all `L↓`-majorized pairs supported in `C` if and only if `Φ` is `2`-box monotone on
`C`. -/
theorem ldownMajorized_convexOn_iff_isTwoBoxMonotoneOn {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hconv : ConvexOn ℝ C Φ) :
    (∀ (N : ℕ) (w : Fin N → ℝ) (x y : Fin N → EuclideanSpace ℝ (Fin d)),
      (∀ k, x k ∈ C) → (∀ k, y k ∈ C) → LDownMajorized w x y →
      ∑ k, w k * Φ (x k) ≤ ∑ k, w k * Φ (y k)) ↔ IsTwoBoxMonotoneOn C Φ :=
  ⟨fun h ↦ isTwoBoxMonotoneOn_of_forall_ldownMajorized_two_le (hconv.continuousOn hC.isOpen)
    (fun x y hx hy hmaj ↦ h 2 _ x y hx hy hmaj),
   fun h2box _ _ _ _ hx hy hmaj ↦ hmaj.twoBoxMonotone_convexOn_le hC hx hy hconv h2box⟩

end Necessity

/-! ### 4. Weak majorization for `2`-box monotone convex maps -/

section NondiffWeakMajorization

/-- **Weak `wL↓`-majorization prefix inequality for `2`-box monotone convex functions (scalar)**:
if `C ⊆ ℝ^d` is an open box, `x ≺_{wL↓} y` with supports in `C`, and `Φ : ℝ^d → ℝ` is monotone,
convex, and `2`-box monotone on `C`, then for every `n : Fin N`,
`∑ k ∈ Iic n, w k * Φ (x k) ≤ ∑ k ∈ Iic n, w k * Φ (y k)`. -/
theorem WeakLDownMajorized.twoBoxMonotone_convexOn_prefix_le {N d : ℕ} {w : Fin N → ℝ}
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (h : WeakLDownMajorized w x y)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hmono : MonotoneOn Φ C) (hconv : ConvexOn ℝ C Φ)
    (h2box : IsTwoBoxMonotoneOn C Φ) (n : Fin N) :
    ∑ k ∈ Iic n, w k * Φ (x k) ≤ ∑ k ∈ Iic n, w k * Φ (y k) := by
  obtain ⟨K, hK, hxK, hyK, hKC⟩ := exists_isCompactBox_containing_pair hC hx hy
  obtain ⟨U, Φseq, αseq, hU, hKU, _, hα, hcd, hsc, hiso, hmonoU, htend⟩ :=
    approx_twoBoxMonotone_convexOn_monotoneOn hC hK hKC hconv h2box hmono
  have hstep : ∀ m : ℕ, ∑ k ∈ Iic n, w k * Φseq m (x k) ≤ ∑ k ∈ Iic n, w k * Φseq m (y k) :=
    fun m ↦ by
      have hdiff : GateauxDifferentiableOn (Φseq m) U :=
        gateauxDifferentiableOn_of_differentiableOn
          ((hcd m).differentiable (by simp)).differentiableOn hU.isOpen
      simpa only [smul_eq_mul] using h.convexOn_prefix_le hU.isOpen
        (fun k ↦ hKU (hxK k)) (fun k ↦ hKU (hyK k)) (hmonoU m)
        ((hsc m).convexOn fun r ↦ by have := (hα m).le; positivity) hdiff (hiso m) n
  have htend_x : Tendsto (fun m ↦ ∑ k ∈ Iic n, w k * Φseq m (x k))
      atTop (𝓝 (∑ k ∈ Iic n, w k * Φ (x k))) :=
    tendsto_sum_finset (Iic n) fun k _ ↦ tendsto_const_nhds.mul (htend.tendsto_at (hxK k))
  have htend_y : Tendsto (fun m ↦ ∑ k ∈ Iic n, w k * Φseq m (y k))
      atTop (𝓝 (∑ k ∈ Iic n, w k * Φ (y k))) :=
    tendsto_sum_finset (Iic n) fun k _ ↦ tendsto_const_nhds.mul (htend.tendsto_at (hyK k))
  exact le_of_tendsto_of_tendsto htend_x htend_y (Eventually.of_forall hstep)

/-- Full-sum corollary of `WeakLDownMajorized.twoBoxMonotone_convexOn_prefix_le`. -/
theorem WeakLDownMajorized.twoBoxMonotone_convexOn_le {N d : ℕ} {w : Fin N → ℝ}
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (h : WeakLDownMajorized w x y)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hmono : MonotoneOn Φ C) (hconv : ConvexOn ℝ C Φ)
    (h2box : IsTwoBoxMonotoneOn C Φ) :
    ∑ k, w k * Φ (x k) ≤ ∑ k, w k * Φ (y k) := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩
  have hIic : Iic last = univ := by
    ext k; have hk := k.isLt; simp only [mem_Iic, mem_univ, iff_true, Fin.le_def, last]; omega
  simpa only [hIic] using h.twoBoxMonotone_convexOn_prefix_le hC hx hy hmono hconv h2box last

/-- **Weak `wL↓`-majorization prefix inequality for vector `2`-box monotone convex maps**: if
`C ⊆ ℝ^d` is an open box, `F` has a closed positive cone, `x ≺_{wL↓} y` in `C`, and `Φ : ℝ^d → F`
is monotone, convex, and vector `2`-box monotone on `C`, then for every `n : Fin N`,
`∑ k ∈ Iic n, w k • Φ (x k) ≤ ∑ k ∈ Iic n, w k • Φ (y k)`. -/
theorem WeakLDownMajorized.vectorTwoBoxMonotone_convexOn_prefix_le {N d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]
    {w : Fin N → ℝ} {x y : Fin N → EuclideanSpace ℝ (Fin d)} (h : WeakLDownMajorized w x y)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : EuclideanSpace ℝ (Fin d) → F} (hmono : MonotoneOn Φ C) (hconv : ConvexOn ℝ C Φ)
    (h2box : IsVectorTwoBoxMonotoneOn C Φ) (n : Fin N) :
    ∑ k ∈ Iic n, w k • Φ (x k) ≤ ∑ k ∈ Iic n, w k • Φ (y k) := by
  refine le_iff_forall_isPositiveCLM.mpr fun φ hφ ↦ ?_
  have hmono_φ : MonotoneOn (φ ∘ Φ) C := fun u hu v hv huv ↦
    le_iff_forall_isPositiveCLM.mp (hmono hu hv huv) φ hφ
  simp only [map_sum, map_smul, smul_eq_mul]
  exact h.twoBoxMonotone_convexOn_prefix_le hC hx hy hmono_φ
    (convexOn_comp_isPositiveCLM hconv hφ)
    (isVectorTwoBoxMonotoneOn_iff_forall_isPositiveCLM.mp h2box φ hφ) n

/-- Full-sum corollary of `WeakLDownMajorized.vectorTwoBoxMonotone_convexOn_prefix_le`. -/
theorem WeakLDownMajorized.vectorTwoBoxMonotone_convexOn_le {N d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]
    {w : Fin N → ℝ} {x y : Fin N → EuclideanSpace ℝ (Fin d)} (h : WeakLDownMajorized w x y)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : EuclideanSpace ℝ (Fin d) → F} (hmono : MonotoneOn Φ C) (hconv : ConvexOn ℝ C Φ)
    (h2box : IsVectorTwoBoxMonotoneOn C Φ) :
    ∑ k, w k • Φ (x k) ≤ ∑ k, w k • Φ (y k) := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩
  have hIic : Iic last = univ := by
    ext k; have hk := k.isLt; simp only [mem_Iic, mem_univ, iff_true, Fin.le_def, last]; omega
  simpa only [hIic] using h.vectorTwoBoxMonotone_convexOn_prefix_le hC hx hy hmono hconv h2box last

/-- Counterexample on `(0, ∞)²` showing that keeping `MonotoneOn Φ C` under `WeakRUpMajorized`
fails for `2`-box monotone convex functions: `Φ(u₀, u₁) = u₀` is monotone, convex, and `2`-box
monotone on `posOrthant 2`, and `x = ![(1, 1), (1, 1)] ≺_{wR↑} y = ![(2, 1), (3, 1)]` with weights
`1/2`, yet `∑ k, w k * Φ (y k) ≤ ∑ k, w k * Φ (x k)` fails (`5/2 ≤ 1`). -/
theorem not_weakRUpMajorized_twoBoxMonotone_monotoneOn_unrepaired :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := posOrthant 2
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ u 0
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 1]]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![3, 1]]
    IsOpenBox C ∧ C ⊆ posOrthant 2 ∧ (∀ k, x k ∈ C) ∧ (∀ k, y k ∈ C) ∧
      MonotoneOn Φ C ∧ ConvexOn ℝ C Φ ∧ IsTwoBoxMonotoneOn C Φ ∧ WeakRUpMajorized w x y ∧
      ¬ (∑ k ∈ Iic (0 : Fin 2), w k * Φ (y k) ≤ ∑ k ∈ Iic (0 : Fin 2), w k * Φ (x k)) ∧
      ¬ (∑ k, w k * Φ (y k) ≤ ∑ k, w k * Φ (x k)) := by
  intro C Φ w x y
  have hmono : MonotoneOn Φ C := fun _ _ _ _ huv ↦ huv 0
  have hconv : ConvexOn ℝ C Φ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.convexOn (convex_posOrthant 2))
  have hwrup : WeakRUpMajorized w x y :=
    weakRUpMajorized_half_fin2_local (fun r ↦ by fin_cases r <;> norm_num [y])
      (fun r ↦ by fin_cases r <;> norm_num [x, y])
      (fun r ↦ by fin_cases r <;> norm_num [x, y])
  refine ⟨isOpenBox_posOrthant 2, Set.Subset.rfl,
    pair_mem_posOrthant_two (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    pair_mem_posOrthant_two (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hmono, hconv, isTwoBoxMonotoneOn_comp_coord0 id, hwrup, ?_, ?_⟩
  · rw [show Iic (0 : Fin 2) = {0} by decide, sum_singleton, sum_singleton]
    norm_num [w, Φ, x, y]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [w, Φ, x, y]

/-- **Repaired weak `wR↑`-majorization prefix inequality for vector `2`-box monotone convex maps**:
if `C ⊆ ℝ^d` is an open box, `F` has a closed positive cone, `x ≺_{wR↑} y` in `C`, and
`Φ : ℝ^d → F` is **antitone**, convex, and vector `2`-box monotone on `C`, then for every
`n : Fin N`, `∑ k ∈ Iic n, w k • Φ (y k) ≤ ∑ k ∈ Iic n, w k • Φ (x k)`. -/
theorem WeakRUpMajorized.vectorTwoBoxMonotone_convexOn_prefix_le {N d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]
    {w : Fin N → ℝ} {x y : Fin N → EuclideanSpace ℝ (Fin d)} (h : WeakRUpMajorized w x y)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : EuclideanSpace ℝ (Fin d) → F} (hanti : AntitoneOn Φ C) (hconv : ConvexOn ℝ C Φ)
    (h2box : IsVectorTwoBoxMonotoneOn C Φ) (n : Fin N) :
    ∑ k ∈ Iic n, w k • Φ (y k) ≤ ∑ k ∈ Iic n, w k • Φ (x k) := by
  have hmono_neg : MonotoneOn (fun z ↦ Φ (-z)) {z | -z ∈ C} :=
    fun _ hu _ hv huv ↦ hanti hv hu (neg_le_neg huv)
  have hneg := (weakRUpMajorized_iff_neg.mp h).vectorTwoBoxMonotone_convexOn_prefix_le
    (isOpenBox_neg hC) (fun k ↦ by simpa using hy k) (fun k ↦ by simpa using hx k)
    hmono_neg (convexOn_comp_neg hconv) (isVectorTwoBoxMonotoneOn_comp_neg h2box) n
  simpa only [Pi.neg_apply, neg_neg] using hneg

/-- Full-sum corollary of `WeakRUpMajorized.vectorTwoBoxMonotone_convexOn_prefix_le`. -/
theorem WeakRUpMajorized.vectorTwoBoxMonotone_convexOn_le {N d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]
    {w : Fin N → ℝ} {x y : Fin N → EuclideanSpace ℝ (Fin d)} (h : WeakRUpMajorized w x y)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : EuclideanSpace ℝ (Fin d) → F} (hanti : AntitoneOn Φ C) (hconv : ConvexOn ℝ C Φ)
    (h2box : IsVectorTwoBoxMonotoneOn C Φ) :
    ∑ k, w k • Φ (y k) ≤ ∑ k, w k • Φ (x k) := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩
  have hIic : Iic last = univ := by
    ext k; have hk := k.isLt; simp only [mem_Iic, mem_univ, iff_true, Fin.le_def, last]; omega
  simpa only [hIic] using h.vectorTwoBoxMonotone_convexOn_prefix_le hC hx hy hanti hconv h2box last

/-- **Repaired weak `wR↑`-majorization prefix inequality (scalar case)**: under `AntitoneOn Φ C`,
`ConvexOn ℝ C Φ`, and `IsTwoBoxMonotoneOn C Φ` on an open box `C ⊆ ℝ^d`, `x ≺_{wR↑} y` in `C`
implies `∑ k ∈ Iic n, w k * Φ (y k) ≤ ∑ k ∈ Iic n, w k * Φ (x k)` for every `n : Fin N`. -/
theorem WeakRUpMajorized.twoBoxMonotone_convexOn_prefix_le {N d : ℕ} {w : Fin N → ℝ}
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (h : WeakRUpMajorized w x y)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hanti : AntitoneOn Φ C) (hconv : ConvexOn ℝ C Φ)
    (h2box : IsTwoBoxMonotoneOn C Φ) (n : Fin N) :
    ∑ k ∈ Iic n, w k * Φ (y k) ≤ ∑ k ∈ Iic n, w k * Φ (x k) := by
  simpa only [smul_eq_mul] using h.vectorTwoBoxMonotone_convexOn_prefix_le hC hx hy hanti hconv
    (isVectorTwoBoxMonotoneOn_real_iff.mpr h2box) n

/-- Scalar full-sum corollary of `WeakRUpMajorized.twoBoxMonotone_convexOn_prefix_le`. -/
theorem WeakRUpMajorized.twoBoxMonotone_convexOn_le {N d : ℕ} {w : Fin N → ℝ}
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (h : WeakRUpMajorized w x y)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsOpenBox C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hanti : AntitoneOn Φ C) (hconv : ConvexOn ℝ C Φ)
    (h2box : IsTwoBoxMonotoneOn C Φ) :
    ∑ k, w k * Φ (y k) ≤ ∑ k, w k * Φ (x k) := by
  simpa only [smul_eq_mul] using h.vectorTwoBoxMonotone_convexOn_le hC hx hy hanti hconv
    (isVectorTwoBoxMonotoneOn_real_iff.mpr h2box)

/-- Nondifferentiable planar witness on `(0, ∞)²` for repaired `WeakRUpMajorized`:
`Φ(u₀, u₁) = max (3 - u₀ - u₁) 0` is antitone, convex, `2`-box monotone, and nondifferentiable
at `(3/2, 3/2) ∈ posOrthant 2`, and satisfies the prefix inequality for the strictly weak pair
`x = ![(1/2, 1/2), (1, 1)] ≺_{wR↑} y = ![(1, 1), (2, 2)]`. -/
theorem hinge_antitoneOn_convexOn_twoBoxMonotone_posOrthant :
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ frechetLower2 (WithLp.toLp 2 ![2, 2] - u)
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 2, 1 / 2], WithLp.toLp 2 ![1, 1]]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![2, 2]]
    (∀ u, Φ u = max (3 - u 0 - u 1) 0) ∧
      AntitoneOn Φ (posOrthant 2) ∧ ConvexOn ℝ (posOrthant 2) Φ ∧
      IsTwoBoxMonotoneOn (posOrthant 2) Φ ∧
      ¬ _root_.GateauxDifferentiableAt ℝ Φ (WithLp.toLp 2 ![3 / 2, 3 / 2]) ∧
      (∀ k, x k ∈ posOrthant 2) ∧ (∀ k, y k ∈ posOrthant 2) ∧
      WeakRUpMajorized w x y ∧ ¬ RUpMajorized w x y ∧
      (∀ n : Fin 2, ∑ k ∈ Iic n, w k * Φ (y k) ≤ ∑ k ∈ Iic n, w k * Φ (x k)) := by
  intro Φ w x y
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  have hΦ_eq : ∀ u, Φ u = max (3 - u 0 - u 1) 0 := fun u ↦ by
    simp only [Φ, frechetLower2_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; ring
  have hanti : AntitoneOn Φ (posOrthant 2) := fun u _ v _ huv ↦ by
    have h0 : u 0 ≤ v 0 := huv 0
    have h1 : u 1 ≤ v 1 := huv 1
    rw [hΦ_eq u, hΦ_eq v]
    exact max_le_max_right 0 (by linarith)
  have hconv : ConvexOn ℝ (posOrthant 2) Φ := by
    refine ⟨convex_posOrthant 2, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hlin : c - (a • u + b • v) = a • (c - u) + b • (c - v) := by
      calc c - (a • u + b • v) = (a + b) • c - (a • u + b • v) := by rw [hab, one_smul]
        _ = a • (c - u) + b • (c - v) := by rw [add_smul, smul_sub, smul_sub]; abel
    change frechetLower2 (c - (a • u + b • v)) ≤ _
    rw [hlin]
    exact convexOn_frechetLower2.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have h2box : IsTwoBoxMonotoneOn (posOrthant 2) Φ := by
    have hshift : IsTwoBoxMonotoneOn Set.univ (fun z ↦ frechetLower2 (z + c)) :=
      isTwoBoxMonotoneOn_def _ _ |>.mpr fun i j hij u vi wi vj wj hvi hvj _ ↦ by
        have hinc := isTwoBoxMonotoneOn_def Set.univ frechetLower2 |>.mp
          isTwoBoxMonotoneOn_frechetLower2 i j hij (u + c)
          (vi + c i) (wi + c i) (vj + c j) (wj + c j) (by linarith) (by linarith)
          fun _ _ _ _ ↦ Set.mem_univ _
        have hupd : ∀ ti tj, twoBoxUpdate u i j ti tj + c =
            twoBoxUpdate (u + c) i j (ti + c i) (tj + c j) := fun ti tj ↦ by
          ext r; simp only [PiLp.add_apply, twoBoxUpdate_apply]
          split_ifs with hrj hri <;> [subst hrj; subst hri; skip] <;> rfl
        simpa only [twoBoxIncrement_def, hupd] using hinc
    have hneg_all : IsTwoBoxMonotoneOn Set.univ (fun u ↦ frechetLower2 (-u + c)) :=
      isVectorTwoBoxMonotoneOn_real_iff.mp (by
        simpa using isVectorTwoBoxMonotoneOn_comp_neg
          (isVectorTwoBoxMonotoneOn_real_iff.mpr hshift))
    have hΦ_congr : Φ = fun u ↦ frechetLower2 (-u + c) := by
      ext u; dsimp only [Φ, c]; rw [sub_eq_neg_add]
    rw [hΦ_congr]
    exact hneg_all.mono (Set.subset_univ _)
  have hnot_diff : ¬ _root_.GateauxDifferentiableAt ℝ Φ (WithLp.toLp 2 ![3 / 2, 3 / 2]) := by
    intro hda
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 3 / 2]
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hline : HasDerivAt (fun t : ℝ ↦ Φ (p + t • e0)) (_root_.gateauxDeriv ℝ Φ p e0) 0 :=
      _root_.hasGateauxDerivAt_iff.mp hda.hasGateauxDerivAt e0
    have hval : ∀ t : ℝ, Φ (p + t • e0) = max (-t) 0 := fun t ↦ by
      rw [hΦ_eq]
      simp only [p, e0, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      congr 1; ring
    have hslope_pos : Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ (p + (0 + t) • e0) - Φ (p + (0 : ℝ) • e0)))
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_add, zero_smul, add_zero, hval t,
        show Φ p = 0 by simpa using hval 0, sub_zero, max_eq_right (by linarith), smul_zero]
    have hslope_neg : Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ (p + (0 + t) • e0) - Φ (p + (0 : ℝ) • e0)))
        (𝓝[<] 0) (𝓝 (-1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      rw [zero_add, zero_smul, add_zero, hval t,
        show Φ p = 0 by simpa using hval 0, sub_zero, max_eq_left (by linarith), smul_eq_mul]
      field_simp [ht.ne]
    have hd_right : _root_.gateauxDeriv ℝ Φ p e0 = 0 :=
      tendsto_nhds_unique hline.tendsto_slope_zero_right hslope_pos
    have hd_left : _root_.gateauxDeriv ℝ Φ p e0 = -1 :=
      tendsto_nhds_unique
        (hline.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 (s := Set.Iio 0) fun _ ht ↦ ne_of_lt ht))
        hslope_neg
    linarith
  have hxP : ∀ k, x k ∈ posOrthant 2 := pair_mem_posOrthant_two (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hyP : ∀ k, y k ∈ posOrthant 2 := pair_mem_posOrthant_two (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hwrup : WeakRUpMajorized w x y :=
    weakRUpMajorized_half_fin2_local (fun r ↦ by fin_cases r <;> norm_num [y])
      (fun r ↦ by fin_cases r <;> norm_num [x, y])
      (fun r ↦ by fin_cases r <;> norm_num [x, y])
  have hnot_rup : ¬ RUpMajorized w x y := fun hrup ↦ by
    have hsum := congrArg (fun z ↦ z 0) hrup.sum_eq
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    norm_num [w, x, y] at hsum
  exact ⟨hΦ_eq, hanti, hconv, h2box, hnot_diff, hxP, hyP, hwrup, hnot_rup,
    hwrup.twoBoxMonotone_convexOn_prefix_le (isOpenBox_posOrthant 2) hxP hyP hanti hconv h2box⟩

end NondiffWeakMajorization

end Papers.arxiv_2104_11605

end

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

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Papers.arxiv_2104_11605.StrongSmoothness

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Vector Majorization Inequalities, Smooth Dual Inequalities, and Doubly Stochastic Matrices

This module formalizes Section 4 (`main.tex:730–910`) of `main.tex`
(`arXiv:2104.11605v1`):

1. **Differentiable $\omega$-convex vector majorization**:
   Abel summation on lower intervals `Finset.Iic n` yields the ordered-normed-space inequality for
   `LDownMajorized` and `OmegaConvexOn` with `IsIsotoneDerivOn` (generalizing the source by
   dropping `IsOpen C` for strong majorization), `ConvexOn` and `weightedDiracMeasure`
   Bochner-integral corollaries, `RUpMajorized` discrepancy disproof and repaired `RUpMajorized`
   theorem, `WeakLDownMajorized` prefix and full-sum inequalities under `MonotoneOn`,
   `WeakRUpMajorized` discrepancy disproof and repaired theorem under `AntitoneOn` with witness
   $t \mapsto e^{-t}$, and specializations to `StrongConvexOn`, `IsSemiconvexOn`,
   `StrongConcaveOn`, and `IsSemiconcaveOn`.
2. **Smooth dual majorization**:
   vector-valued (`IsVectorSmoothOn`) and scalar (`IsStronglySmoothOn`) inequalities under
   `LDownMajorized` with `IsAntitoneDerivOn`, `RUpMajorized` discrepancy disproof on $\mathbb{R}^2$
   and repaired `RUpMajorized` inequalities, `WeakLDownMajorized` prefix and full-sum inequalities
   under `AntitoneOn`, `WeakRUpMajorized` discrepancy disproofs, and repaired `WeakRUpMajorized`
   inequalities under `MonotoneOn` with witness $t \mapsto -e^{-t}$ on $(0, \infty)$.
3. **Doubly stochastic matrices (`main.tex:845–909`)**:
   an explicit $\mathbb{R}^2$ counterexample (`ldownMajorized_not_exists_matrix_mul`) and
   Ostrowski's converse (`ldownMajorized_uniform_of_doublyStochastic`) in any ordered `ℝ`-module.

## Main declarations

* `LDownMajorized.omegaConvexOn_le`, `LDownMajorized.convexOn_le`,
  `LDownMajorized.integral_weightedDiracMeasure_omegaConvexOn_le`,
  `LDownMajorized.integral_weightedDiracMeasure_convexOn_le`
* `not_rupMajorized_reversed_cons1_unrepaired`,
  `RUpMajorized.omegaConvexOn_le`, `RUpMajorized.convexOn_le`,
  `RUpMajorized.integral_weightedDiracMeasure_omegaConvexOn_le`,
  `RUpMajorized.integral_weightedDiracMeasure_convexOn_le`
* `WeakLDownMajorized.omegaConvexOn_prefix_le`,
  `WeakLDownMajorized.omegaConvexOn_le`,
  `WeakLDownMajorized.convexOn_prefix_le`, `WeakLDownMajorized.convexOn_le`,
  `not_weakRUpMajorized_monotoneOn_unrepaired`,
  `WeakRUpMajorized.omegaConvexOn_prefix_le`,
  `WeakRUpMajorized.omegaConvexOn_le`,
  `WeakRUpMajorized.convexOn_prefix_le`, `WeakRUpMajorized.convexOn_le`,
  `exp_neg_antitoneOn_convexOn_isIsotoneDerivOn`
* `LDownMajorized.strongConvexOn_le`, `RUpMajorized.strongConvexOn_le`,
  `LDownMajorized.isSemiconvexOn_le`, `RUpMajorized.isSemiconvexOn_le`,
  `LDownMajorized.strongConcaveOn_le`, `RUpMajorized.strongConcaveOn_le`,
  `LDownMajorized.isSemiconcaveOn_le`, `RUpMajorized.isSemiconcaveOn_le`
* `LDownMajorized.isVectorSmoothOn_le`, `LDownMajorized.isStronglySmoothOn_le`,
  `not_rupMajorized_maj2sm_unrepaired`,
  `RUpMajorized.isVectorSmoothOn_le`, `RUpMajorized.isStronglySmoothOn_le`,
  `WeakLDownMajorized.isVectorSmoothOn_prefix_le`,
  `WeakLDownMajorized.isVectorSmoothOn_le`,
  `WeakLDownMajorized.isStronglySmoothOn_prefix_le`,
  `WeakLDownMajorized.isStronglySmoothOn_le`,
  `not_weakRUpMajorized_smooth_antitoneOn_unrepaired`,
  `WeakRUpMajorized.isVectorSmoothOn_prefix_le`,
  `WeakRUpMajorized.isVectorSmoothOn_le`,
  `WeakRUpMajorized.isStronglySmoothOn_prefix_le`,
  `WeakRUpMajorized.isStronglySmoothOn_le`,
  `neg_exp_neg_monotoneOn_isStronglySmoothOn_isAntitoneDerivOn`
* `ldownMajorized_not_exists_matrix_mul`,
  `ldownMajorized_uniform_of_doublyStochastic`

## Source correspondence

Read against `main.tex` (`arXiv:2104.11605v1`, `main.tex:730–910`):

* `\label{thmHLPgen}` (`main.tex:734–804`): `LDownMajorized.omegaConvexOn_le` through
  `exp_neg_antitoneOn_convexOn_isIsotoneDerivOn`.
* Quadratic convexity/concavity exercise (`main.tex:806–809`): `LDownMajorized.strongConvexOn_le`
  through `RUpMajorized.isSemiconcaveOn_le`.
* `\label{thmdualmaj}` (`main.tex:813–843`): `LDownMajorized.isVectorSmoothOn_le` through
  `neg_exp_neg_monotoneOn_isStronglySmoothOn_isAntitoneDerivOn`.
* Doubly stochastic counterexample & Ostrowski remark (`main.tex:845–909`):
  `ldownMajorized_not_exists_matrix_mul`, `ldownMajorized_uniform_of_doublyStochastic`.

## Formalization notes

* **Theorem 4 (`\label{thmHLPgen}`, `main.tex:747–750` & `main.tex:760–763`)**: literal reversal of
  `\label{Cons1}` under `RUpMajorized` fails when $\omega < 0$
  (`not_rupMajorized_reversed_cons1_unrepaired`), repaired by `RUpMajorized.omegaConvexOn_le`;
  keeping `MonotoneOn Φ C` under `WeakRUpMajorized` fails even for $\omega = 0$,
  $\Phi = \mathrm{id}$ (`not_weakRUpMajorized_monotoneOn_unrepaired`), repaired via `AntitoneOn Φ C`
  in `WeakRUpMajorized.omegaConvexOn_prefix_le`.
* **Theorem 5 (`\label{thmdualmaj}`, `main.tex:828–835` & `main.tex:838–842`)**: `\label{maj2sm}`
  writes an unbound symbol $\omega$ and reverses the inequality direction under `RUpMajorized`
  (`not_rupMajorized_maj2sm_unrepaired`), repaired by `RUpMajorized.isVectorSmoothOn_le` and
  `RUpMajorized.isStronglySmoothOn_le`; keeping `AntitoneOn Φ C` under `WeakRUpMajorized` fails
  (`not_weakRUpMajorized_smooth_antitoneOn_unrepaired`), repaired via `MonotoneOn Φ C` in
  `WeakRUpMajorized.isVectorSmoothOn_prefix_le` and
  `WeakRUpMajorized.isStronglySmoothOn_prefix_le`.
-/

public section

namespace Papers.arxiv_2104_11605

open Filter Finset Function MeasureTheory
open scoped Topology

/-! ### 1. Core Abel summation, reflection duality, and directional monotonicity helpers -/

section CoreHelpers

private lemma Iic_last_eq_univ {N : ℕ} (hN : 0 < N) :
    Iic (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N) = univ := by
  ext k; have hk := k.isLt; simp only [mem_Iic, mem_univ, iff_true, Fin.le_def]; omega

section AbelOnly

variable {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [PartialOrder E] [Module ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module ℝ F]

/-- Abel summation lower bound on `Finset.Iic n` for cone-antitone operators and nonnegative prefix
sums. -/
private lemma abel_sum_Iic_ge {N : ℕ} (L : Fin N → E →L[ℝ] F) (d : Fin N → E) (n : Fin N)
    (hpref : ∀ m : Fin N, m ≤ n → 0 ≤ ∑ k ∈ Iic m, d k)
    (hanti : ∀ i j : Fin N, i ≤ j → j ≤ n → OperatorConeLe (L j) (L i)) :
    L n (∑ k ∈ Iic n, d k) ≤ ∑ k ∈ Iic n, L k (d k) := by
  suffices ∀ (m : ℕ) (hm : m < N), ⟨m, hm⟩ ≤ n →
      L ⟨m, hm⟩ (∑ k ∈ Iic ⟨m, hm⟩, d k) ≤ ∑ k ∈ Iic ⟨m, hm⟩, L k (d k) from
    this n.val n.isLt le_rfl
  intro m
  induction m with
  | zero =>
    intro hm _
    have hIic : Iic (⟨0, hm⟩ : Fin N) = {⟨0, hm⟩} := by
      ext k; simp only [mem_Iic, mem_singleton, Fin.ext_iff, Fin.le_def]; omega
    rw [hIic, sum_singleton, sum_singleton]
  | succ m ih =>
    intro hm hle
    set n' : Fin N := ⟨m, Nat.lt_of_succ_lt hm⟩
    set n₁ : Fin N := ⟨m + 1, hm⟩
    have hn'_le_n₁ : n' ≤ n₁ := Fin.le_def.mpr (Nat.le_succ m)
    have hn'_le_n : n' ≤ n := hn'_le_n₁.trans hle
    have hnotmem : n₁ ∉ Iic n' := by
      simp only [mem_Iic, Fin.le_def, n', n₁]; omega
    have hIic : Iic n₁ = insert n₁ (Iic n') := by
      ext k; simp only [mem_Iic, mem_insert, Fin.ext_iff, Fin.le_def, n', n₁]; omega
    have hstep : L n₁ (∑ k ∈ Iic n', d k) ≤ L n' (∑ k ∈ Iic n', d k) :=
      operatorConeLe_def _ _ |>.mp (hanti n' n₁ hn'_le_n₁ hle) (hpref n' hn'_le_n)
    calc L n₁ (∑ k ∈ Iic n₁, d k)
        = L n₁ (d n₁ + ∑ k ∈ Iic n', d k) := by rw [hIic, sum_insert hnotmem]
      _ = L n₁ (d n₁) + L n₁ (∑ k ∈ Iic n', d k) := map_add _ _ _
      _ ≤ L n₁ (d n₁) + ∑ k ∈ Iic n', L k (d k) :=
          add_le_add_right (hstep.trans (ih _ hn'_le_n)) _
      _ = ∑ k ∈ Iic n₁, L k (d k) := by rw [hIic, sum_insert hnotmem]

end AbelOnly

section SubgradientSums

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PartialOrder E] [IsOrderedAddMonoid E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F]

/-- Master subgradient prefix inequality under `WeakLDownMajorized`. -/
private lemma weakLDownMajorized_subgradient_prefix_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakLDownMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    (ω : ℝ → F) {Φ : E → F}
    (hgrad : ∀ a ∈ C, ∀ z ∈ C, _root_.gateauxDeriv ℝ Φ a (z - a) + ω ‖z - a‖ ≤ Φ z - Φ a)
    (hiso : IsIsotoneDerivOn Φ C) (n : Fin N) :
    _root_.gateauxDeriv ℝ Φ (x n) (∑ k ∈ Iic n, (w k • y k - w k • x k)) +
        ∑ k ∈ Iic n, w k • ω ‖x k - y k‖ ≤
      ∑ k ∈ Iic n, w k • Φ (y k) - ∑ k ∈ Iic n, w k • Φ (x k) := by
  have hterm : ∀ k ∈ Iic n,
      _root_.gateauxDeriv ℝ Φ (x k) (w k • y k - w k • x k) + w k • ω ‖x k - y k‖ ≤
        w k • Φ (y k) - w k • Φ (x k) := fun k _ ↦ by
    have hg := smul_le_smul_of_nonneg_left (hgrad (x k) (hx k) (y k) (hy k))
      (h.isProbWeight.nonneg k)
    rwa [smul_add, smul_sub, ← ContinuousLinearMap.map_smul, smul_sub, norm_sub_rev (y k) (x k)]
      at hg
  have hsum_grad := sum_le_sum hterm
  simp only [sum_add_distrib, sum_sub_distrib] at hsum_grad
  have habel : _root_.gateauxDeriv ℝ Φ (x n) (∑ k ∈ Iic n, (w k • y k - w k • x k)) ≤
      ∑ k ∈ Iic n, _root_.gateauxDeriv ℝ Φ (x k) (w k • y k - w k • x k) :=
    abel_sum_Iic_ge (fun k ↦ _root_.gateauxDeriv ℝ Φ (x k)) (fun k ↦ w k • y k - w k • x k) n
      (fun m _ ↦ by rw [sum_sub_distrib]; exact sub_nonneg.mpr (h.prefix_sum_le m))
      (fun i j hij _ ↦ isIsotoneDerivOn_def Φ C |>.mp hiso (hx j) (hx i) (h.antitone_left hij))
  exact (add_le_add_left habel _).trans hsum_grad

/-- Master subgradient total-sum inequality under `LDownMajorized`. -/
private lemma ldownMajorized_subgradient_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : LDownMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    (ω : ℝ → F) {Φ : E → F}
    (hgrad : ∀ a ∈ C, ∀ z ∈ C, _root_.gateauxDeriv ℝ Φ a (z - a) + ω ‖z - a‖ ≤ Φ z - Φ a)
    (hiso : IsIsotoneDerivOn Φ C) :
    ∑ k, w k • Φ (x k) + ∑ k, w k • ω ‖x k - y k‖ ≤ ∑ k, w k • Φ (y k) := by
  have hpref := weakLDownMajorized_subgradient_prefix_le h.weakLDownMajorized hx hy ω hgrad hiso
    ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩
  rw [Iic_last_eq_univ h.isProbWeight.pos_len, sum_sub_distrib, h.sum_eq, sub_self, map_zero,
    zero_add] at hpref
  calc ∑ k, w k • Φ (x k) + ∑ k, w k • ω ‖x k - y k‖
      = ∑ k, w k • ω ‖x k - y k‖ + ∑ k, w k • Φ (x k) := add_comm _ _
    _ ≤ (∑ k, w k • Φ (y k) - ∑ k, w k • Φ (x k)) + ∑ k, w k • Φ (x k) :=
        add_le_add_left hpref _
    _ = ∑ k, w k • Φ (y k) := sub_add_cancel _ _

end SubgradientSums

section ReflectionDuality

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasGateauxDerivAt_comp_neg [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} {L : E →L[ℝ] F} {a : E} (h : _root_.HasGateauxDerivAt Φ L (-a)) :
    _root_.HasGateauxDerivAt (fun z ↦ Φ (-z)) (-L) a := by
  refine _root_.hasGateauxDerivAt_iff.mpr fun v ↦ ?_
  have hv := _root_.hasGateauxDerivAt_iff.mp h (-v)
  have heq : (fun t : ℝ ↦ Φ (-(a + t • v))) = (fun t : ℝ ↦ Φ (-a + t • (-v))) := by
    ext t; congr 1; rw [neg_add, smul_neg]
  change HasDerivAt (fun t : ℝ ↦ Φ (-(a + t • v))) ((-L) v) 0
  rw [heq, neg_apply, ← map_neg]
  exact hv

private lemma gateauxDifferentiableOn_comp_neg [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} {C : Set E} (hdiff : GateauxDifferentiableOn Φ C) :
    GateauxDifferentiableOn (fun z ↦ Φ (-z)) {z | -z ∈ C} :=
  gateauxDifferentiableOn_def _ _ |>.mpr fun a ha ↦
    (hasGateauxDerivAt_comp_neg
      (gateauxDifferentiableOn_def Φ C |>.mp hdiff (-a) ha).hasGateauxDerivAt
    ).gateauxDifferentiableAt

private lemma gateauxDeriv_comp_neg_of_mem [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} {C : Set E} (hdiff : GateauxDifferentiableOn Φ C) {a : E} (ha : -a ∈ C) :
    _root_.gateauxDeriv ℝ (fun z ↦ Φ (-z)) a = -_root_.gateauxDeriv ℝ Φ (-a) :=
  (hasGateauxDerivAt_comp_neg
    (gateauxDifferentiableOn_def Φ C |>.mp hdiff (-a) ha).hasGateauxDerivAt).gateauxDeriv

private lemma omegaConvexOn_comp_neg [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    {C : Set E} {ω : ℝ → F} {Φ : E → F} (hconv : OmegaConvexOn C ω Φ) :
    OmegaConvexOn {z | -z ∈ C} ω (fun z ↦ Φ (-z)) := by
  refine omegaConvexOn_def _ _ _ |>.mpr ⟨fun u hu v hv a b ha hb hab ↦ ?_,
    fun u hu v hv t ht0 ht1 ↦ ?_⟩
  · change -(a • u + b • v) ∈ C
    rw [neg_add, ← smul_neg, ← smul_neg]
    exact hconv.convex hu hv ha hb hab
  · have hineq := hconv.ineq hu hv ht0 ht1
    have hcomb : (1 - t) • (-u) + t • (-v) = -((1 - t) • u + t • v) := by
      rw [smul_neg, smul_neg, neg_add]
    rwa [hcomb, neg_sub_neg, norm_sub_rev] at hineq

private lemma isIsotoneDerivOn_comp_neg [PartialOrder E] [IsOrderedAddMonoid E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F] [IsOrderedAddMonoid F]
    {Φ : E → F} {C : Set E} (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    IsIsotoneDerivOn (fun z ↦ Φ (-z)) {z | -z ∈ C} := by
  refine isIsotoneDerivOn_def _ _ |>.mpr fun u hu v hv huv ↦ ?_
  rw [gateauxDeriv_comp_neg_of_mem hdiff hu, gateauxDeriv_comp_neg_of_mem hdiff hv]
  refine operatorConeLe_def _ _ |>.mpr fun h hh ↦ ?_
  simp only [neg_apply, neg_le_neg_iff]
  exact operatorConeLe_def _ _ |>.mp
    (isIsotoneDerivOn_def Φ C |>.mp hiso hv hu (neg_le_neg huv)) hh

private lemma isAntitoneDerivOn_comp_neg [PartialOrder E] [IsOrderedAddMonoid E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F] [IsOrderedAddMonoid F]
    {Φ : E → F} {C : Set E} (hdiff : GateauxDifferentiableOn Φ C)
    (hanti : IsAntitoneDerivOn Φ C) :
    IsAntitoneDerivOn (fun z ↦ Φ (-z)) {z | -z ∈ C} := by
  refine isAntitoneDerivOn_def _ _ |>.mpr fun u hu v hv huv ↦ ?_
  rw [gateauxDeriv_comp_neg_of_mem hdiff hu, gateauxDeriv_comp_neg_of_mem hdiff hv]
  refine operatorConeLe_def _ _ |>.mpr fun h hh ↦ ?_
  simp only [neg_apply, neg_le_neg_iff]
  exact operatorConeLe_def _ _ |>.mp
    (isAntitoneDerivOn_def Φ C |>.mp hanti hv hu (neg_le_neg huv)) hh

private lemma isVectorSmoothOn_comp_neg [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F]
    {C : Set E} {s : F} {Φ : E → F} (hsmooth : IsVectorSmoothOn C s Φ) :
    IsVectorSmoothOn {z | -z ∈ C} s (fun z ↦ Φ (-z)) := by
  obtain ⟨hC_conv, hdiff, hineq⟩ := isVectorSmoothOn_def C s Φ |>.mp hsmooth
  refine isVectorSmoothOn_def _ s _ |>.mpr
    ⟨fun u hu v hv a b ha hb hab ↦ ?_, gateauxDifferentiableOn_comp_neg hdiff, fun u hu v hv ↦ ?_⟩
  · change -(a • u + b • v) ∈ C
    rw [neg_add, ← smul_neg, ← smul_neg]
    exact hC_conv hu hv ha hb hab
  · rw [gateauxDeriv_comp_neg_of_mem hdiff hu, neg_apply, ← map_neg]
    have h1 := hineq hu hv
    rw [neg_sub_neg, norm_sub_rev] at h1
    rwa [neg_sub v u]

end ReflectionDuality

section PositiveGateauxDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]

/-- On an open set `C`, any `MonotoneOn` Gâteaux-differentiable map has positive Gâteaux
differential at every point of `C` (requiring neither convexity nor `ω ≥ 0`). -/
private lemma isPositiveCLM_gateauxDeriv_of_monotoneOn {C : Set E} (hC : IsOpen C)
    {Φ : E → F} (hmono : MonotoneOn Φ C) (hdiff : GateauxDifferentiableOn Φ C)
    {a : E} (ha : a ∈ C) :
    IsPositiveCLM (_root_.gateauxDeriv ℝ Φ a) := by
  refine isPositiveCLM_def _ |>.mpr fun v hv ↦ ?_
  have hda := gateauxDifferentiableOn_def Φ C |>.mp hdiff a ha
  have hline : HasLineDerivAt ℝ Φ (_root_.gateauxDeriv ℝ Φ a v) a v :=
    _root_.hasGateauxDerivAt_iff.mp hda.hasGateauxDerivAt v
  have hcont_ray : Continuous (fun t : ℝ ↦ a + t • v) := by fun_prop
  have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), a + t • v ∈ C :=
    hcont_ray.continuousAt.preimage_mem_nhds (by simpa using hC.mem_nhds ha)
  refine ge_of_tendsto hline.tendsto_slope_zero_right ?_
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t htC ht_pos
  have ht0 : (0 : ℝ) < t := ht_pos
  exact smul_nonneg (inv_nonneg.mpr ht0.le)
    (sub_nonneg.mpr (hmono ha htC (le_add_of_nonneg_right (smul_nonneg ht0.le hv))))

end PositiveGateauxDeriv

section Fin2MajorizationHelpers

private lemma isProbWeight_half_fin2 : IsProbWeight (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
  isProbWeight_def _ |>.mpr ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩

private lemma weakRUpMajorized_half_fin2 {E : Type*} [AddCommMonoid E] [PartialOrder E]
    [Module ℝ E] [IsOrderedModule ℝ E] {x y : Fin 2 → E}
    (hy : y 0 ≤ y 1) (h0 : x 0 ≤ y 0)
    (h1 : (1 / 2 : ℝ) • x 0 + (1 / 2 : ℝ) • x 1 ≤ (1 / 2 : ℝ) • y 0 + (1 / 2 : ℝ) • y 1) :
    WeakRUpMajorized (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) x y := by
  refine weakRUpMajorized_def _ x y |>.mpr ⟨isProbWeight_half_fin2, fun i j hij ↦ ?_, fun n ↦ ?_⟩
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

private lemma rupMajorized_half_fin2 {E : Type*} [AddCommMonoid E] [PartialOrder E]
    [Module ℝ E] [IsOrderedModule ℝ E] {x y : Fin 2 → E}
    (hy : y 0 ≤ y 1) (h0 : x 0 ≤ y 0)
    (hsum : (1 / 2 : ℝ) • x 0 + (1 / 2 : ℝ) • x 1 = (1 / 2 : ℝ) • y 0 + (1 / 2 : ℝ) • y 1) :
    RUpMajorized (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) x y :=
  rupMajorized_def _ x y |>.mpr
    ⟨weakRUpMajorized_half_fin2 hy h0 hsum.le,
      by rw [Fin.sum_univ_two, Fin.sum_univ_two]; exact hsum⟩

end Fin2MajorizationHelpers

end CoreHelpers

/-! ### 2. Differentiable `ω`-convex majorization and
literal-statement counterexamples -/

section OmegaConvexStrong

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PartialOrder E] [IsOrderedAddMonoid E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]

/-- **Vector Hardy–Littlewood–Pólya inequality for `L↓`-majorization**: if `x ≺_{L↓} y` with
support in `C ⊆ E` and `Φ : E → F` is `ω`-convex and Gâteaux differentiable on `C` with isotone
Gâteaux differential, then
`∑ k, w k • Φ (x k) + ∑ k, w k • ω ‖x k - y k‖ ≤ ∑ k, w k • Φ (y k)`
(holding without requiring `C` to be open). -/
theorem LDownMajorized.omegaConvexOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : LDownMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {ω : ℝ → F} {Φ : E → F} (hconv : OmegaConvexOn C ω Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∑ k, w k • Φ (x k) + ∑ k, w k • ω ‖x k - y k‖ ≤ ∑ k, w k • Φ (y k) :=
  ldownMajorized_subgradient_le h hx hy ω
    (fun _ ha _ hz ↦ hconv.gateauxDeriv_add_omega_le_sub hdiff ha hz) hiso

/-- Unperturbed (`0`-convex) vector Hardy–Littlewood–Pólya inequality under `L↓`-majorization. -/
theorem LDownMajorized.convexOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : LDownMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : E → F} (hconv : ConvexOn ℝ C Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∑ k, w k • Φ (x k) ≤ ∑ k, w k • Φ (y k) := by
  simpa using h.omegaConvexOn_le hx hy (omegaConvexOn_zero_iff_convexOn.mpr hconv) hdiff hiso

/-- Bochner-integral formulation of `LDownMajorized.omegaConvexOn_le` for discrete Dirac
probability measures `weightedDiracMeasure w x` and `weightedDiracMeasure w y`. -/
theorem LDownMajorized.integral_weightedDiracMeasure_omegaConvexOn_le
    [MeasurableSpace E] [MeasurableSingletonClass E] [CompleteSpace F]
    {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E} (h : LDownMajorized w x y)
    {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {ω : ℝ → F} {Φ : E → F} (hconv : OmegaConvexOn C ω Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∫ z, Φ z ∂(weightedDiracMeasure w x) + ∑ k, w k • ω ‖x k - y k‖ ≤
      ∫ z, Φ z ∂(weightedDiracMeasure w y) := by
  rw [h.isProbWeight.integral_weightedDiracMeasure x Φ,
    h.isProbWeight.integral_weightedDiracMeasure y Φ]
  exact h.omegaConvexOn_le hx hy hconv hdiff hiso

/-- Bochner-integral formulation of `LDownMajorized.convexOn_le` for `weightedDiracMeasure`. -/
theorem LDownMajorized.integral_weightedDiracMeasure_convexOn_le
    [MeasurableSpace E] [MeasurableSingletonClass E] [CompleteSpace F]
    {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E} (h : LDownMajorized w x y)
    {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : E → F} (hconv : ConvexOn ℝ C Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∫ z, Φ z ∂(weightedDiracMeasure w x) ≤ ∫ z, Φ z ∂(weightedDiracMeasure w y) := by
  rw [h.isProbWeight.integral_weightedDiracMeasure x Φ,
    h.isProbWeight.integral_weightedDiracMeasure y Φ]
  exact h.convexOn_le hx hy hconv hdiff hiso

/-- **Vector Hardy–Littlewood–Pólya inequality for `R↑`-majorization (repaired)**: if
`x ≺_{R↑} y` with support in `C ⊆ E` and `Φ : E → F` is `ω`-convex and Gâteaux differentiable on
`C` with isotone Gâteaux differential, then
`∑ k, w k • Φ (y k) + ∑ k, w k • ω ‖x k - y k‖ ≤ ∑ k, w k • Φ (x k)`. -/
theorem RUpMajorized.omegaConvexOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : RUpMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {ω : ℝ → F} {Φ : E → F} (hconv : OmegaConvexOn C ω Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∑ k, w k • Φ (y k) + ∑ k, w k • ω ‖x k - y k‖ ≤ ∑ k, w k • Φ (x k) := by
  have hneg := (rupMajorized_iff_neg.mp h).omegaConvexOn_le
    (C := {z | -z ∈ C}) (fun k ↦ by simpa using hy k) (fun k ↦ by simpa using hx k)
    (omegaConvexOn_comp_neg hconv) (gateauxDifferentiableOn_comp_neg hdiff)
    (isIsotoneDerivOn_comp_neg hdiff hiso)
  have hnorm (k : Fin N) : ‖-y k - -x k‖ = ‖x k - y k‖ := by rw [neg_sub_neg]
  simpa only [Pi.neg_apply, neg_neg, hnorm] using hneg

/-- Unperturbed (`0`-convex) vector Hardy–Littlewood–Pólya inequality under `R↑`-majorization. -/
theorem RUpMajorized.convexOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : RUpMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : E → F} (hconv : ConvexOn ℝ C Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∑ k, w k • Φ (y k) ≤ ∑ k, w k • Φ (x k) := by
  simpa using h.omegaConvexOn_le hx hy (omegaConvexOn_zero_iff_convexOn.mpr hconv) hdiff hiso

/-- Bochner-integral formulation of `RUpMajorized.omegaConvexOn_le` for `weightedDiracMeasure`. -/
theorem RUpMajorized.integral_weightedDiracMeasure_omegaConvexOn_le
    [MeasurableSpace E] [MeasurableSingletonClass E] [CompleteSpace F]
    {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E} (h : RUpMajorized w x y)
    {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {ω : ℝ → F} {Φ : E → F} (hconv : OmegaConvexOn C ω Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∫ z, Φ z ∂(weightedDiracMeasure w y) + ∑ k, w k • ω ‖x k - y k‖ ≤
      ∫ z, Φ z ∂(weightedDiracMeasure w x) := by
  rw [h.isProbWeight.integral_weightedDiracMeasure x Φ,
    h.isProbWeight.integral_weightedDiracMeasure y Φ]
  exact h.omegaConvexOn_le hx hy hconv hdiff hiso

/-- Bochner-integral formulation of `RUpMajorized.convexOn_le` for `weightedDiracMeasure`. -/
theorem RUpMajorized.integral_weightedDiracMeasure_convexOn_le
    [MeasurableSpace E] [MeasurableSingletonClass E] [CompleteSpace F]
    {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E} (h : RUpMajorized w x y)
    {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {Φ : E → F} (hconv : ConvexOn ℝ C Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∫ z, Φ z ∂(weightedDiracMeasure w y) ≤ ∫ z, Φ z ∂(weightedDiracMeasure w x) := by
  rw [h.isProbWeight.integral_weightedDiracMeasure x Φ,
    h.isProbWeight.integral_weightedDiracMeasure y Φ]
  exact h.convexOn_le hx hy hconv hdiff hiso

end OmegaConvexStrong

section OmegaConvexWeak

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]

/-- **Weak `wL↓`-majorization prefix inequality**: on an open set `C ⊆ E`, if `x ≺_{wL↓} y` with
support in `C` and `Φ : E → F` is monotone, `ω`-convex, and Gâteaux differentiable on `C` with
isotone Gâteaux differential, then for every `n : Fin N`,
`∑ k ∈ Iic n, w k • Φ (x k) + ∑ k ∈ Iic n, w k • ω ‖x k - y k‖ ≤ ∑ k ∈ Iic n, w k • Φ (y k)`. -/
theorem WeakLDownMajorized.omegaConvexOn_prefix_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakLDownMajorized w x y) {C : Set E} (hC : IsOpen C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {ω : ℝ → F} {Φ : E → F}
    (hmono : MonotoneOn Φ C) (hconv : OmegaConvexOn C ω Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) (n : Fin N) :
    ∑ k ∈ Iic n, w k • Φ (x k) + ∑ k ∈ Iic n, w k • ω ‖x k - y k‖ ≤
      ∑ k ∈ Iic n, w k • Φ (y k) := by
  have hpref := weakLDownMajorized_subgradient_prefix_le h hx hy ω
    (fun _ ha _ hz ↦ hconv.gateauxDeriv_add_omega_le_sub hdiff ha hz) hiso n
  have hpos_clm := isPositiveCLM_gateauxDeriv_of_monotoneOn hC hmono hdiff (hx n)
  have hrem_nonneg :
      0 ≤ _root_.gateauxDeriv ℝ Φ (x n) (∑ k ∈ Iic n, (w k • y k - w k • x k)) :=
    isPositiveCLM_def _ |>.mp hpos_clm
      (by rw [sum_sub_distrib]; exact sub_nonneg.mpr (h.prefix_sum_le n))
  have hsub : ∑ k ∈ Iic n, w k • ω ‖x k - y k‖ ≤
      ∑ k ∈ Iic n, w k • Φ (y k) - ∑ k ∈ Iic n, w k • Φ (x k) :=
    (le_add_of_nonneg_left hrem_nonneg).trans hpref
  calc ∑ k ∈ Iic n, w k • Φ (x k) + ∑ k ∈ Iic n, w k • ω ‖x k - y k‖
      = ∑ k ∈ Iic n, w k • ω ‖x k - y k‖ + ∑ k ∈ Iic n, w k • Φ (x k) := add_comm _ _
    _ ≤ (∑ k ∈ Iic n, w k • Φ (y k) - ∑ k ∈ Iic n, w k • Φ (x k)) +
          ∑ k ∈ Iic n, w k • Φ (x k) := add_le_add_left hsub _
    _ = ∑ k ∈ Iic n, w k • Φ (y k) := sub_add_cancel _ _

/-- Full-sum corollary of `WeakLDownMajorized.omegaConvexOn_prefix_le`. -/
theorem WeakLDownMajorized.omegaConvexOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakLDownMajorized w x y) {C : Set E} (hC : IsOpen C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {ω : ℝ → F} {Φ : E → F}
    (hmono : MonotoneOn Φ C) (hconv : OmegaConvexOn C ω Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∑ k, w k • Φ (x k) + ∑ k, w k • ω ‖x k - y k‖ ≤ ∑ k, w k • Φ (y k) := by
  simpa only [Iic_last_eq_univ h.isProbWeight.pos_len] using
    h.omegaConvexOn_prefix_le hC hx hy hmono hconv hdiff hiso
      ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩

/-- Unperturbed (`0`-convex) prefix inequality under `WeakLDownMajorized`. -/
theorem WeakLDownMajorized.convexOn_prefix_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakLDownMajorized w x y) {C : Set E} (hC : IsOpen C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {Φ : E → F}
    (hmono : MonotoneOn Φ C) (hconv : ConvexOn ℝ C Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) (n : Fin N) :
    ∑ k ∈ Iic n, w k • Φ (x k) ≤ ∑ k ∈ Iic n, w k • Φ (y k) := by
  simpa using h.omegaConvexOn_prefix_le hC hx hy hmono
    (omegaConvexOn_zero_iff_convexOn.mpr hconv) hdiff hiso n

/-- Unperturbed (`0`-convex) full-sum inequality under `WeakLDownMajorized`. -/
theorem WeakLDownMajorized.convexOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakLDownMajorized w x y) {C : Set E} (hC : IsOpen C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {Φ : E → F}
    (hmono : MonotoneOn Φ C) (hconv : ConvexOn ℝ C Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∑ k, w k • Φ (x k) ≤ ∑ k, w k • Φ (y k) := by
  simpa using h.omegaConvexOn_le hC hx hy hmono
    (omegaConvexOn_zero_iff_convexOn.mpr hconv) hdiff hiso

/-- **Weak `wR↑`-majorization prefix inequality (repaired)**: on an open set `C ⊆ E`, if
`x ≺_{wR↑} y` with support in `C` and `Φ : E → F` is **antitone**, `ω`-convex, and Gâteaux
differentiable on `C` with isotone Gâteaux differential, then for every `n : Fin N`,
`∑ k ∈ Iic n, w k • Φ (y k) + ∑ k ∈ Iic n, w k • ω ‖x k - y k‖ ≤ ∑ k ∈ Iic n, w k • Φ (x k)`. -/
theorem WeakRUpMajorized.omegaConvexOn_prefix_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakRUpMajorized w x y) {C : Set E} (hC : IsOpen C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {ω : ℝ → F} {Φ : E → F}
    (hanti : AntitoneOn Φ C) (hconv : OmegaConvexOn C ω Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) (n : Fin N) :
    ∑ k ∈ Iic n, w k • Φ (y k) + ∑ k ∈ Iic n, w k • ω ‖x k - y k‖ ≤
      ∑ k ∈ Iic n, w k • Φ (x k) := by
  have hD_open : IsOpen {z : E | -z ∈ C} := hC.preimage continuous_neg
  have hmono_neg : MonotoneOn (fun z : E ↦ Φ (-z)) {z | -z ∈ C} :=
    fun _ hu _ hv huv ↦ hanti hv hu (neg_le_neg huv)
  have hneg := (weakRUpMajorized_iff_neg.mp h).omegaConvexOn_prefix_le hD_open
    (fun k ↦ by simpa using hy k) (fun k ↦ by simpa using hx k)
    hmono_neg (omegaConvexOn_comp_neg hconv) (gateauxDifferentiableOn_comp_neg hdiff)
    (isIsotoneDerivOn_comp_neg hdiff hiso) n
  have hnorm (k : Fin N) : ‖-y k - -x k‖ = ‖x k - y k‖ := by rw [neg_sub_neg]
  simpa only [Pi.neg_apply, neg_neg, hnorm] using hneg

/-- Full-sum corollary of `WeakRUpMajorized.omegaConvexOn_prefix_le`. -/
theorem WeakRUpMajorized.omegaConvexOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakRUpMajorized w x y) {C : Set E} (hC : IsOpen C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {ω : ℝ → F} {Φ : E → F}
    (hanti : AntitoneOn Φ C) (hconv : OmegaConvexOn C ω Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∑ k, w k • Φ (y k) + ∑ k, w k • ω ‖x k - y k‖ ≤ ∑ k, w k • Φ (x k) := by
  simpa only [Iic_last_eq_univ h.isProbWeight.pos_len] using
    h.omegaConvexOn_prefix_le hC hx hy hanti hconv hdiff hiso
      ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩

/-- Unperturbed (`0`-convex) prefix inequality under `WeakRUpMajorized` and `AntitoneOn`. -/
theorem WeakRUpMajorized.convexOn_prefix_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakRUpMajorized w x y) {C : Set E} (hC : IsOpen C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {Φ : E → F}
    (hanti : AntitoneOn Φ C) (hconv : ConvexOn ℝ C Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) (n : Fin N) :
    ∑ k ∈ Iic n, w k • Φ (y k) ≤ ∑ k ∈ Iic n, w k • Φ (x k) := by
  simpa using h.omegaConvexOn_prefix_le hC hx hy hanti
    (omegaConvexOn_zero_iff_convexOn.mpr hconv) hdiff hiso n

/-- Unperturbed (`0`-convex) full-sum inequality under `WeakRUpMajorized` and `AntitoneOn`. -/
theorem WeakRUpMajorized.convexOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakRUpMajorized w x y) {C : Set E} (hC : IsOpen C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {Φ : E → F}
    (hanti : AntitoneOn Φ C) (hconv : ConvexOn ℝ C Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∑ k, w k • Φ (y k) ≤ ∑ k, w k • Φ (x k) := by
  simpa using h.omegaConvexOn_le hC hx hy hanti
    (omegaConvexOn_zero_iff_convexOn.mpr hconv) hdiff hiso

end OmegaConvexWeak

section Theorem4CounterexamplesAndWitness

/-- Counterexample showing that the literal reversal
`∑ k, w k • Φ (y k) ≤ ∑ k, w k • Φ (x k) + ∑ k, w k • ω ‖x k - y k‖` fails under
`RUpMajorized w x y` when `ω` takes negative values: on `C = Set.univ ⊆ ℝ`, `Φ = 0`,
`ω r = -r ^ 2`, `w = (1/2, 1/2)`, `x = ![-1, 1]`, and `y = ![0, 0]`, all hypotheses hold while
`0 ≤ -1` fails. -/
theorem not_rupMajorized_reversed_cons1_unrepaired :
    let C : Set ℝ := Set.univ
    let Φ : ℝ → ℝ := 0
    let ω : ℝ → ℝ := fun r ↦ -r ^ 2
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → ℝ := ![-1, 1]
    let y : Fin 2 → ℝ := ![0, 0]
    IsOpen C ∧ (∀ k, x k ∈ C) ∧ (∀ k, y k ∈ C) ∧ RUpMajorized w x y ∧
      OmegaConvexOn C ω Φ ∧ GateauxDifferentiableOn Φ C ∧ IsIsotoneDerivOn Φ C ∧
      ¬ (∑ k, w k • Φ (y k) ≤ ∑ k, w k • Φ (x k) + ∑ k, w k • ω ‖x k - y k‖) := by
  intro C Φ ω w x y
  have hrup : RUpMajorized w x y := rupMajorized_half_fin2 (by norm_num [y])
    (by norm_num [x, y]) (by norm_num [x, y])
  have hconv0 : OmegaConvexOn C (0 : ℝ → ℝ) Φ :=
    omegaConvexOn_zero_iff_convexOn.mpr (convexOn_const 0 convex_univ)
  have hconv : OmegaConvexOn C ω Φ :=
    hconv0.mono_omega fun r _ ↦ by simp only [ω, Pi.zero_apply]; nlinarith [sq_nonneg r]
  have hfderiv : ∀ a : ℝ, _root_.HasGateauxDerivAt Φ (0 : ℝ →L[ℝ] ℝ) a :=
    fun a ↦ (hasFDerivAt_const (0 : ℝ) a).hasGateauxDerivAt
  have hdiff : GateauxDifferentiableOn Φ C :=
    gateauxDifferentiableOn_def Φ C |>.mpr fun a _ ↦ (hfderiv a).gateauxDifferentiableAt
  have hiso : IsIsotoneDerivOn Φ C :=
    isIsotoneDerivOn_def Φ C |>.mpr fun a _ b _ _ ↦ by
      rw [(hfderiv a).gateauxDeriv, (hfderiv b).gateauxDeriv]
      exact OperatorConeLe.refl 0
  refine ⟨isOpen_univ, fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _, hrup, hconv, hdiff,
    hiso, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Φ, ω, w, x, y, Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]
  norm_num

/-- Counterexample showing that keeping `MonotoneOn Φ C` under `WeakRUpMajorized w x y` fails even
for `ω = 0`: on `C = Set.univ ⊆ ℝ`, `ω = 0`, `Φ = id`, `w = (1/2, 1/2)`, `x = ![0, 0]`, and
`y = ![1, 2]`, all hypotheses hold while both the full-sum and prefix reversed inequalities
fail. -/
theorem not_weakRUpMajorized_monotoneOn_unrepaired :
    let C : Set ℝ := Set.univ
    let ω : ℝ → ℝ := 0
    let Φ : ℝ → ℝ := id
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → ℝ := ![0, 0]
    let y : Fin 2 → ℝ := ![1, 2]
    IsOpen C ∧ (∀ k, x k ∈ C) ∧ (∀ k, y k ∈ C) ∧ WeakRUpMajorized w x y ∧
      MonotoneOn Φ C ∧ OmegaConvexOn C ω Φ ∧ GateauxDifferentiableOn Φ C ∧
      IsIsotoneDerivOn Φ C ∧
      ¬ (∑ k, w k • Φ (y k) + ∑ k, w k • ω ‖x k - y k‖ ≤ ∑ k, w k • Φ (x k)) ∧
      ¬ (∑ k, w k • Φ (y k) ≤ ∑ k, w k • Φ (x k) + ∑ k, w k • ω ‖x k - y k‖) := by
  intro C ω Φ w x y
  have hwrup : WeakRUpMajorized w x y := weakRUpMajorized_half_fin2 (by norm_num [y])
    (by norm_num [x, y]) (by norm_num [x, y])
  have hconv : OmegaConvexOn C ω Φ :=
    omegaConvexOn_zero_iff_convexOn.mpr (convexOn_id convex_univ)
  have hfderiv : ∀ a : ℝ, _root_.HasGateauxDerivAt Φ (ContinuousLinearMap.id ℝ ℝ) a :=
    fun a ↦ (hasFDerivAt_id a).hasGateauxDerivAt
  have hdiff : GateauxDifferentiableOn Φ C :=
    gateauxDifferentiableOn_def Φ C |>.mpr fun a _ ↦ (hfderiv a).gateauxDifferentiableAt
  have hiso : IsIsotoneDerivOn Φ C :=
    isIsotoneDerivOn_def Φ C |>.mpr fun a _ b _ _ ↦ by
      rw [(hfderiv a).gateauxDeriv, (hfderiv b).gateauxDeriv]
      exact OperatorConeLe.refl _
  refine ⟨isOpen_univ, fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _, hwrup, monotoneOn_id,
    hconv, hdiff, hiso, ?_, ?_⟩ <;>
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [ω, Φ, w, x, y]

/-- **Joint non-vacuity witness for repaired `WeakRUpMajorized`**: `Φ t = Real.exp (-t)` on
`Set.univ ⊆ ℝ` simultaneously satisfies `AntitoneOn`, `ConvexOn`, `GateauxDifferentiableOn`, and
`IsIsotoneDerivOn`, with a strictly weak `WeakRUpMajorized` pair `x = ![0, 0]`, `y = ![1, 2]`. -/
theorem exp_neg_antitoneOn_convexOn_isIsotoneDerivOn :
    let Φ : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → ℝ := ![0, 0]
    let y : Fin 2 → ℝ := ![1, 2]
    AntitoneOn Φ Set.univ ∧ ConvexOn ℝ Set.univ Φ ∧
      GateauxDifferentiableOn Φ Set.univ ∧ IsIsotoneDerivOn Φ Set.univ ∧
      WeakRUpMajorized w x y ∧ ¬ RUpMajorized w x y ∧
      (∀ n : Fin 2, ∑ k ∈ Iic n, w k • Φ (y k) ≤ ∑ k ∈ Iic n, w k • Φ (x k)) := by
  intro Φ w x y
  have hanti : AntitoneOn Φ Set.univ :=
    fun a _ b _ hab ↦ Real.exp_le_exp.mpr (neg_le_neg hab)
  have hconv : ConvexOn ℝ Set.univ Φ := by
    simpa [Φ, Function.comp_def] using convexOn_exp.comp_linearMap (-LinearMap.id)
  have hderiv : ∀ a : ℝ,
      _root_.HasGateauxDerivAt Φ ((-Real.exp (-a)) • ContinuousLinearMap.id ℝ ℝ) a :=
    fun a ↦ by
      have hd : HasDerivAt Φ (-Real.exp (-a)) a :=
        ((hasDerivAt_id' a).neg.exp).congr_deriv (by simp)
      exact (hd.hasFDerivAt.congr_fderiv (by ext; simp)).hasGateauxDerivAt
  have hdiff : GateauxDifferentiableOn Φ Set.univ :=
    gateauxDifferentiableOn_def Φ Set.univ |>.mpr fun a _ ↦ (hderiv a).gateauxDifferentiableAt
  have hiso : IsIsotoneDerivOn Φ Set.univ :=
    isIsotoneDerivOn_def Φ Set.univ |>.mpr fun a _ b _ hab ↦ by
      rw [(hderiv a).gateauxDeriv, (hderiv b).gateauxDeriv]
      refine operatorConeLe_def _ _ |>.mpr fun v hv ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (neg_le_neg (Real.exp_le_exp.mpr (neg_le_neg hab))) hv
  have hwrup : WeakRUpMajorized w x y := weakRUpMajorized_half_fin2 (by norm_num [y])
    (by norm_num [x, y]) (by norm_num [x, y])
  have hnot_rup : ¬ RUpMajorized w x y := fun hrup ↦ by
    have hsum := hrup.sum_eq
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    norm_num [w, x, y] at hsum
  exact ⟨hanti, hconv, hdiff, hiso, hwrup, hnot_rup, fun n ↦
    hwrup.convexOn_prefix_le isOpen_univ (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)
      hanti hconv hdiff hiso n⟩

end Theorem4CounterexamplesAndWitness

/-! ### 3. Quadratic convexity and concavity specializations (`main.tex:806–809`) -/

section QuadraticSpecializations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PartialOrder E] [IsOrderedAddMonoid E]

/-- Specialization of `LDownMajorized.omegaConvexOn_le` to `α`-strongly convex scalar functions:
`∑ k, w k * Φ (x k) + (α / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (y k)`. -/
theorem LDownMajorized.strongConvexOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : LDownMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {α : ℝ} {Φ : E → ℝ} (hconv : StrongConvexOn C α Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∑ k, w k * Φ (x k) + (α / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (y k) := by
  have hle := h.omegaConvexOn_le hx hy (strongConvexOn_iff_omegaConvexOn.mp hconv) hdiff hiso
  simp only [smul_eq_mul] at hle
  have hquad : ∑ k, w k * (α / 2 * ‖x k - y k‖ ^ 2) = (α / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Specialization of `RUpMajorized.omegaConvexOn_le` to `α`-strongly convex scalar functions:
`∑ k, w k * Φ (y k) + (α / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (x k)`. -/
theorem RUpMajorized.strongConvexOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : RUpMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {α : ℝ} {Φ : E → ℝ} (hconv : StrongConvexOn C α Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∑ k, w k * Φ (y k) + (α / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (x k) := by
  have hle := h.omegaConvexOn_le hx hy (strongConvexOn_iff_omegaConvexOn.mp hconv) hdiff hiso
  simp only [smul_eq_mul] at hle
  have hquad : ∑ k, w k * (α / 2 * ‖x k - y k‖ ^ 2) = (α / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Specialization of `LDownMajorized.omegaConvexOn_le` to `β`-semiconvex scalar functions:
`∑ k, w k * Φ (x k) - (β / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (y k)`. -/
theorem LDownMajorized.isSemiconvexOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : LDownMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {β : ℝ} {Φ : E → ℝ} (hsemi : IsSemiconvexOn C β Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∑ k, w k * Φ (x k) - (β / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (y k) := by
  linarith [h.strongConvexOn_le hx hy (isSemiconvexOn_iff_strongConvexOn.mp hsemi) hdiff hiso]

/-- Specialization of `RUpMajorized.omegaConvexOn_le` to `β`-semiconvex scalar functions:
`∑ k, w k * Φ (y k) - (β / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (x k)`. -/
theorem RUpMajorized.isSemiconvexOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : RUpMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {β : ℝ} {Φ : E → ℝ} (hsemi : IsSemiconvexOn C β Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∑ k, w k * Φ (y k) - (β / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (x k) := by
  linarith [h.strongConvexOn_le hx hy (isSemiconvexOn_iff_strongConvexOn.mp hsemi) hdiff hiso]

/-- Translation of `LDownMajorized.strongConvexOn_le` to `α`-strongly concave scalar functions
with antitone Gâteaux differential:
`∑ k, w k * Φ (y k) + (α / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (x k)`. -/
theorem LDownMajorized.strongConcaveOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : LDownMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {α : ℝ} {Φ : E → ℝ} (hconc : StrongConcaveOn C α Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hanti : IsAntitoneDerivOn Φ C) :
    ∑ k, w k * Φ (y k) + (α / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (x k) := by
  have hsc : StrongConvexOn C α (-Φ) :=
    strongConvexOn_iff_omegaConvexOn.mpr
      (omegaConcaveOn_iff.mp (strongConcaveOn_iff_omegaConcaveOn.mp hconc))
  have hle := h.strongConvexOn_le hx hy hsc
    (gateauxDifferentiableOn_neg_iff.mpr hdiff) (isIsotoneDerivOn_neg_iff.mpr hanti)
  simp only [Pi.neg_apply, mul_neg, sum_neg_distrib] at hle
  linarith

/-- Translation of `RUpMajorized.strongConvexOn_le` to `α`-strongly concave scalar functions
with antitone Gâteaux differential:
`∑ k, w k * Φ (x k) + (α / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (y k)`. -/
theorem RUpMajorized.strongConcaveOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : RUpMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {α : ℝ} {Φ : E → ℝ} (hconc : StrongConcaveOn C α Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hanti : IsAntitoneDerivOn Φ C) :
    ∑ k, w k * Φ (x k) + (α / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (y k) := by
  have hsc : StrongConvexOn C α (-Φ) :=
    strongConvexOn_iff_omegaConvexOn.mpr
      (omegaConcaveOn_iff.mp (strongConcaveOn_iff_omegaConcaveOn.mp hconc))
  have hle := h.strongConvexOn_le hx hy hsc
    (gateauxDifferentiableOn_neg_iff.mpr hdiff) (isIsotoneDerivOn_neg_iff.mpr hanti)
  simp only [Pi.neg_apply, mul_neg, sum_neg_distrib] at hle
  linarith

/-- Translation of `LDownMajorized.isSemiconvexOn_le` to `β`-semiconcave scalar functions
with antitone Gâteaux differential:
`∑ k, w k * Φ (y k) - (β / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (x k)`. -/
theorem LDownMajorized.isSemiconcaveOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : LDownMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {β : ℝ} {Φ : E → ℝ} (hsemi : IsSemiconcaveOn C β Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hanti : IsAntitoneDerivOn Φ C) :
    ∑ k, w k * Φ (y k) - (β / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (x k) := by
  have hle := h.isSemiconvexOn_le hx hy (isSemiconcaveOn_iff_neg.mp hsemi)
    (gateauxDifferentiableOn_neg_iff.mpr hdiff) (isIsotoneDerivOn_neg_iff.mpr hanti)
  simp only [Pi.neg_apply, mul_neg, sum_neg_distrib] at hle
  linarith

/-- Translation of `RUpMajorized.isSemiconvexOn_le` to `β`-semiconcave scalar functions
with antitone Gâteaux differential:
`∑ k, w k * Φ (x k) - (β / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (y k)`. -/
theorem RUpMajorized.isSemiconcaveOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : RUpMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {β : ℝ} {Φ : E → ℝ} (hsemi : IsSemiconcaveOn C β Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hanti : IsAntitoneDerivOn Φ C) :
    ∑ k, w k * Φ (x k) - (β / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 ≤ ∑ k, w k * Φ (y k) := by
  have hle := h.isSemiconvexOn_le hx hy (isSemiconcaveOn_iff_neg.mp hsemi)
    (gateauxDifferentiableOn_neg_iff.mpr hdiff) (isIsotoneDerivOn_neg_iff.mpr hanti)
  simp only [Pi.neg_apply, mul_neg, sum_neg_distrib] at hle
  linarith

end QuadraticSpecializations

/-! ### 4. Smooth dual majorization inequalities and
literal-statement counterexamples -/

section SmoothNegSubgradient

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F] [IsOrderedAddMonoid F]

private lemma neg_subgradient_of_isVectorSmoothOn {C : Set E} {s : F} {Φ : E → F}
    (hsmooth : IsVectorSmoothOn C s Φ) :
    ∀ a ∈ C, ∀ z ∈ C,
      _root_.gateauxDeriv ℝ (-Φ) a (z - a) +
          (fun r : ℝ ↦ -(((1 / 2 : ℝ) * r ^ 2) • s)) ‖z - a‖ ≤
        (-Φ) z - (-Φ) a := by
  obtain ⟨_, _, hineq⟩ := isVectorSmoothOn_def C s Φ |>.mp hsmooth
  intro a ha z hz
  have h1 := neg_le_neg (hineq ha hz)
  rw [neg_add, show -(Φ z - Φ a) = (-Φ) z - (-Φ) a by simp only [Pi.neg_apply]; abel] at h1
  simpa only [show _root_.gateauxDeriv ℝ (-Φ) a = -_root_.gateauxDeriv ℝ Φ a from
    _root_.gateauxDeriv_neg (𝕜 := ℝ) Φ a, neg_apply] using h1

end SmoothNegSubgradient

section SmoothMajorizationStrong

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PartialOrder E] [IsOrderedAddMonoid E]

section VectorValued

variable [NormedAddCommGroup F] [NormedSpace ℝ F]
  [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F]

/-- **Dual smooth majorization inequality for `L↓`-majorization (vector-valued)**: if
`x ≺_{L↓} y` with support in `C ⊆ E` and `Φ : E → F` satisfies `IsVectorSmoothOn C s Φ` and
has antitone Gâteaux differential on `C`, then
`∑ k, w k • Φ (y k) ≤ ∑ k, w k • Φ (x k) + ∑ k, (w k * (1 / 2) * ‖x k - y k‖ ^ 2) • s`. -/
theorem LDownMajorized.isVectorSmoothOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : LDownMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {s : F} {Φ : E → F} (hsmooth : IsVectorSmoothOn C s Φ)
    (hanti_deriv : IsAntitoneDerivOn Φ C) :
    ∑ k, w k • Φ (y k) ≤ ∑ k, w k • Φ (x k) + ∑ k, (w k * (1 / 2) * ‖x k - y k‖ ^ 2) • s := by
  have hle := ldownMajorized_subgradient_le h hx hy
    (fun r : ℝ ↦ -(((1 / 2 : ℝ) * r ^ 2) • s))
    (neg_subgradient_of_isVectorSmoothOn hsmooth) (isIsotoneDerivOn_neg_iff.mpr hanti_deriv)
  have hneg := neg_le_neg hle
  simpa only [Pi.neg_apply, smul_neg, sum_neg_distrib, neg_add_rev, neg_neg, smul_smul,
    ← mul_assoc, add_comm (∑ k, (w k * (1 / 2) * ‖x k - y k‖ ^ 2) • s)] using hneg

/-- **Dual smooth majorization inequality for `R↑`-majorization (repaired, vector-valued)**: if
`x ≺_{R↑} y` with support in `C ⊆ E` and `Φ : E → F` satisfies `IsVectorSmoothOn C s Φ` and
has antitone Gâteaux differential on `C`, then
`∑ k, w k • Φ (x k) ≤ ∑ k, w k • Φ (y k) + ∑ k, (w k * (1 / 2) * ‖x k - y k‖ ^ 2) • s`. -/
theorem RUpMajorized.isVectorSmoothOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : RUpMajorized w x y) {C : Set E} (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C)
    {s : F} {Φ : E → F} (hsmooth : IsVectorSmoothOn C s Φ)
    (hanti_deriv : IsAntitoneDerivOn Φ C) :
    ∑ k, w k • Φ (x k) ≤ ∑ k, w k • Φ (y k) + ∑ k, (w k * (1 / 2) * ‖x k - y k‖ ^ 2) • s := by
  obtain ⟨_, hdiff, _⟩ := isVectorSmoothOn_def C s Φ |>.mp hsmooth
  have hneg := (rupMajorized_iff_neg.mp h).isVectorSmoothOn_le
    (C := {z | -z ∈ C}) (fun k ↦ by simpa using hy k) (fun k ↦ by simpa using hx k)
    (isVectorSmoothOn_comp_neg hsmooth) (isAntitoneDerivOn_comp_neg hdiff hanti_deriv)
  have hnorm (k : Fin N) : ‖-y k - -x k‖ = ‖x k - y k‖ := by rw [neg_sub_neg]
  simpa only [Pi.neg_apply, neg_neg, hnorm] using hneg

end VectorValued

/-- **Dual smooth majorization inequality for `L↓`-majorization (scalar `σ`-smooth)**: on an open
convex set `C ⊆ E`, if `x ≺_{L↓} y` with support in `C` and `Φ : E → ℝ` is `σ`-strongly smooth on
`C` with antitone Gâteaux differential, then
`∑ k, w k * Φ (y k) ≤ ∑ k, w k * Φ (x k) + (σ / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2`. -/
theorem LDownMajorized.isStronglySmoothOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : LDownMajorized w x y) {C : Set E} (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {σ : ℝ} {Φ : E → ℝ}
    (hsmooth : IsStronglySmoothOn C σ Φ) (hanti_deriv : IsAntitoneDerivOn Φ C) :
    ∑ k, w k * Φ (y k) ≤ ∑ k, w k * Φ (x k) + (σ / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 := by
  have hle := h.isVectorSmoothOn_le hx hy (hsmooth.isVectorSmoothOn hC_open hC_conv) hanti_deriv
  simp only [smul_eq_mul] at hle
  have hquad : ∑ k, w k * (1 / 2) * ‖x k - y k‖ ^ 2 * σ =
      (σ / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
  linarith

/-- **Dual smooth majorization inequality for `R↑`-majorization (repaired, scalar `σ`-smooth)**:
on an open convex set `C ⊆ E`, if `x ≺_{R↑} y` with support in `C` and `Φ : E → ℝ` is `σ`-strongly
smooth on `C` with antitone Gâteaux differential, then
`∑ k, w k * Φ (x k) ≤ ∑ k, w k * Φ (y k) + (σ / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2`. -/
theorem RUpMajorized.isStronglySmoothOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : RUpMajorized w x y) {C : Set E} (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {σ : ℝ} {Φ : E → ℝ}
    (hsmooth : IsStronglySmoothOn C σ Φ) (hanti_deriv : IsAntitoneDerivOn Φ C) :
    ∑ k, w k * Φ (x k) ≤ ∑ k, w k * Φ (y k) + (σ / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 := by
  have hle := h.isVectorSmoothOn_le hx hy (hsmooth.isVectorSmoothOn hC_open hC_conv) hanti_deriv
  simp only [smul_eq_mul] at hle
  have hquad : ∑ k, w k * (1 / 2) * ‖x k - y k‖ ^ 2 * σ =
      (σ / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
  linarith

end SmoothMajorizationStrong

section SmoothMajorizationWeak

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]

section VectorValued

variable [NormedAddCommGroup F] [NormedSpace ℝ F]
  [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]

/-- **Dual smooth prefix inequality for `wL↓`-majorization (vector-valued)**: on an open set `C`,
if `x ≺_{wL↓} y` with support in `C` and `Φ : E → F` is antitone, satisfies
`IsVectorSmoothOn C s Φ`, and has antitone Gâteaux differential on `C`, then for every `n : Fin N`,
`∑ k ∈ Iic n, w k • Φ (y k) ≤ ∑ k ∈ Iic n, w k • Φ (x k) +
  ∑ k ∈ Iic n, (w k * (1 / 2) * ‖x k - y k‖ ^ 2) • s`. -/
theorem WeakLDownMajorized.isVectorSmoothOn_prefix_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakLDownMajorized w x y) {C : Set E} (hC : IsOpen C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {s : F} {Φ : E → F}
    (hanti : AntitoneOn Φ C) (hsmooth : IsVectorSmoothOn C s Φ)
    (hanti_deriv : IsAntitoneDerivOn Φ C) (n : Fin N) :
    ∑ k ∈ Iic n, w k • Φ (y k) ≤
      ∑ k ∈ Iic n, w k • Φ (x k) + ∑ k ∈ Iic n, (w k * (1 / 2) * ‖x k - y k‖ ^ 2) • s := by
  obtain ⟨_, hdiff, _⟩ := isVectorSmoothOn_def C s Φ |>.mp hsmooth
  have hmono_neg : MonotoneOn (-Φ) C := fun _ ha _ hb hab ↦ neg_le_neg (hanti ha hb hab)
  have hdiff_neg : GateauxDifferentiableOn (-Φ) C := gateauxDifferentiableOn_neg_iff.mpr hdiff
  have hpref := weakLDownMajorized_subgradient_prefix_le h hx hy
    (fun r : ℝ ↦ -(((1 / 2 : ℝ) * r ^ 2) • s))
    (neg_subgradient_of_isVectorSmoothOn hsmooth) (isIsotoneDerivOn_neg_iff.mpr hanti_deriv) n
  have hpos_clm := isPositiveCLM_gateauxDeriv_of_monotoneOn hC hmono_neg hdiff_neg (hx n)
  have hrem_nonneg :
      0 ≤ _root_.gateauxDeriv ℝ (-Φ) (x n) (∑ k ∈ Iic n, (w k • y k - w k • x k)) :=
    isPositiveCLM_def _ |>.mp hpos_clm
      (by rw [sum_sub_distrib]; exact sub_nonneg.mpr (h.prefix_sum_le n))
  have hsub : ∑ k ∈ Iic n, w k • -(((1 / 2 : ℝ) * ‖x k - y k‖ ^ 2) • s) ≤
      ∑ k ∈ Iic n, w k • (-Φ) (y k) - ∑ k ∈ Iic n, w k • (-Φ) (x k) :=
    (le_add_of_nonneg_left hrem_nonneg).trans hpref
  have hle : ∑ k ∈ Iic n, w k • (-Φ) (x k) +
      ∑ k ∈ Iic n, w k • -(((1 / 2 : ℝ) * ‖x k - y k‖ ^ 2) • s) ≤
      ∑ k ∈ Iic n, w k • (-Φ) (y k) := by
    calc ∑ k ∈ Iic n, w k • (-Φ) (x k) +
          ∑ k ∈ Iic n, w k • -(((1 / 2 : ℝ) * ‖x k - y k‖ ^ 2) • s)
        = ∑ k ∈ Iic n, w k • -(((1 / 2 : ℝ) * ‖x k - y k‖ ^ 2) • s) +
            ∑ k ∈ Iic n, w k • (-Φ) (x k) := add_comm _ _
      _ ≤ (∑ k ∈ Iic n, w k • (-Φ) (y k) - ∑ k ∈ Iic n, w k • (-Φ) (x k)) +
            ∑ k ∈ Iic n, w k • (-Φ) (x k) := add_le_add_left hsub _
      _ = ∑ k ∈ Iic n, w k • (-Φ) (y k) := sub_add_cancel _ _
  have hneg := neg_le_neg hle
  simpa only [Pi.neg_apply, smul_neg, sum_neg_distrib, neg_add_rev, neg_neg, smul_smul,
    ← mul_assoc, add_comm (∑ k ∈ Iic n, (w k * (1 / 2) * ‖x k - y k‖ ^ 2) • s)] using hneg

/-- Full-sum corollary of `WeakLDownMajorized.isVectorSmoothOn_prefix_le`. -/
theorem WeakLDownMajorized.isVectorSmoothOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakLDownMajorized w x y) {C : Set E} (hC : IsOpen C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {s : F} {Φ : E → F}
    (hanti : AntitoneOn Φ C) (hsmooth : IsVectorSmoothOn C s Φ)
    (hanti_deriv : IsAntitoneDerivOn Φ C) :
    ∑ k, w k • Φ (y k) ≤ ∑ k, w k • Φ (x k) + ∑ k, (w k * (1 / 2) * ‖x k - y k‖ ^ 2) • s := by
  simpa only [Iic_last_eq_univ h.isProbWeight.pos_len] using
    h.isVectorSmoothOn_prefix_le hC hx hy hanti hsmooth hanti_deriv
      ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩

/-- **Dual smooth prefix inequality for `wR↑`-majorization (repaired, vector-valued)**: on an open
set `C`, if `x ≺_{wR↑} y` with support in `C` and `Φ : E → F` is **monotone**, satisfies
`IsVectorSmoothOn C s Φ`, and has antitone Gâteaux differential on `C`, then for every `n : Fin N`,
`∑ k ∈ Iic n, w k • Φ (x k) ≤ ∑ k ∈ Iic n, w k • Φ (y k) +
  ∑ k ∈ Iic n, (w k * (1 / 2) * ‖x k - y k‖ ^ 2) • s`. -/
theorem WeakRUpMajorized.isVectorSmoothOn_prefix_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakRUpMajorized w x y) {C : Set E} (hC : IsOpen C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {s : F} {Φ : E → F}
    (hmono : MonotoneOn Φ C) (hsmooth : IsVectorSmoothOn C s Φ)
    (hanti_deriv : IsAntitoneDerivOn Φ C) (n : Fin N) :
    ∑ k ∈ Iic n, w k • Φ (x k) ≤
      ∑ k ∈ Iic n, w k • Φ (y k) + ∑ k ∈ Iic n, (w k * (1 / 2) * ‖x k - y k‖ ^ 2) • s := by
  obtain ⟨_, hdiff, _⟩ := isVectorSmoothOn_def C s Φ |>.mp hsmooth
  have hD_open : IsOpen {z : E | -z ∈ C} := hC.preimage continuous_neg
  have hanti_neg : AntitoneOn (fun z : E ↦ Φ (-z)) {z | -z ∈ C} :=
    fun _ hu _ hv huv ↦ hmono hv hu (neg_le_neg huv)
  have hneg := (weakRUpMajorized_iff_neg.mp h).isVectorSmoothOn_prefix_le hD_open
    (fun k ↦ by simpa using hy k) (fun k ↦ by simpa using hx k)
    hanti_neg (isVectorSmoothOn_comp_neg hsmooth) (isAntitoneDerivOn_comp_neg hdiff hanti_deriv) n
  have hnorm (k : Fin N) : ‖-y k - -x k‖ = ‖x k - y k‖ := by rw [neg_sub_neg]
  simpa only [Pi.neg_apply, neg_neg, hnorm] using hneg

/-- Full-sum corollary of `WeakRUpMajorized.isVectorSmoothOn_prefix_le`. -/
theorem WeakRUpMajorized.isVectorSmoothOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakRUpMajorized w x y) {C : Set E} (hC : IsOpen C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {s : F} {Φ : E → F}
    (hmono : MonotoneOn Φ C) (hsmooth : IsVectorSmoothOn C s Φ)
    (hanti_deriv : IsAntitoneDerivOn Φ C) :
    ∑ k, w k • Φ (x k) ≤ ∑ k, w k • Φ (y k) + ∑ k, (w k * (1 / 2) * ‖x k - y k‖ ^ 2) • s := by
  simpa only [Iic_last_eq_univ h.isProbWeight.pos_len] using
    h.isVectorSmoothOn_prefix_le hC hx hy hmono hsmooth hanti_deriv
      ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩

end VectorValued

/-- **Dual smooth prefix inequality for `wL↓`-majorization (scalar `σ`-smooth)**. -/
theorem WeakLDownMajorized.isStronglySmoothOn_prefix_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakLDownMajorized w x y) {C : Set E} (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {σ : ℝ} {Φ : E → ℝ}
    (hanti : AntitoneOn Φ C) (hsmooth : IsStronglySmoothOn C σ Φ)
    (hanti_deriv : IsAntitoneDerivOn Φ C) (n : Fin N) :
    ∑ k ∈ Iic n, w k * Φ (y k) ≤
      ∑ k ∈ Iic n, w k * Φ (x k) + (σ / 2) * ∑ k ∈ Iic n, w k * ‖x k - y k‖ ^ 2 := by
  have hle := h.isVectorSmoothOn_prefix_le hC_open hx hy hanti
    (hsmooth.isVectorSmoothOn hC_open hC_conv) hanti_deriv n
  simp only [smul_eq_mul] at hle
  have hquad : ∑ k ∈ Iic n, w k * (1 / 2) * ‖x k - y k‖ ^ 2 * σ =
      (σ / 2) * ∑ k ∈ Iic n, w k * ‖x k - y k‖ ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Full-sum corollary of `WeakLDownMajorized.isStronglySmoothOn_prefix_le`. -/
theorem WeakLDownMajorized.isStronglySmoothOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakLDownMajorized w x y) {C : Set E} (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {σ : ℝ} {Φ : E → ℝ}
    (hanti : AntitoneOn Φ C) (hsmooth : IsStronglySmoothOn C σ Φ)
    (hanti_deriv : IsAntitoneDerivOn Φ C) :
    ∑ k, w k * Φ (y k) ≤ ∑ k, w k * Φ (x k) + (σ / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 := by
  simpa only [Iic_last_eq_univ h.isProbWeight.pos_len] using
    h.isStronglySmoothOn_prefix_le hC_open hC_conv hx hy hanti hsmooth hanti_deriv
      ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩

/-- **Dual smooth prefix inequality for `wR↑`-majorization (repaired, scalar `σ`-smooth)**:
replacing `AntitoneOn Φ C` with `MonotoneOn Φ C`. -/
theorem WeakRUpMajorized.isStronglySmoothOn_prefix_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakRUpMajorized w x y) {C : Set E} (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {σ : ℝ} {Φ : E → ℝ}
    (hmono : MonotoneOn Φ C) (hsmooth : IsStronglySmoothOn C σ Φ)
    (hanti_deriv : IsAntitoneDerivOn Φ C) (n : Fin N) :
    ∑ k ∈ Iic n, w k * Φ (x k) ≤
      ∑ k ∈ Iic n, w k * Φ (y k) + (σ / 2) * ∑ k ∈ Iic n, w k * ‖x k - y k‖ ^ 2 := by
  have hle := h.isVectorSmoothOn_prefix_le hC_open hx hy hmono
    (hsmooth.isVectorSmoothOn hC_open hC_conv) hanti_deriv n
  simp only [smul_eq_mul] at hle
  have hquad : ∑ k ∈ Iic n, w k * (1 / 2) * ‖x k - y k‖ ^ 2 * σ =
      (σ / 2) * ∑ k ∈ Iic n, w k * ‖x k - y k‖ ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Full-sum corollary of `WeakRUpMajorized.isStronglySmoothOn_prefix_le`. -/
theorem WeakRUpMajorized.isStronglySmoothOn_le {N : ℕ} {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakRUpMajorized w x y) {C : Set E} (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (hx : ∀ k, x k ∈ C) (hy : ∀ k, y k ∈ C) {σ : ℝ} {Φ : E → ℝ}
    (hmono : MonotoneOn Φ C) (hsmooth : IsStronglySmoothOn C σ Φ)
    (hanti_deriv : IsAntitoneDerivOn Φ C) :
    ∑ k, w k * Φ (x k) ≤ ∑ k, w k * Φ (y k) + (σ / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2 := by
  simpa only [Iic_last_eq_univ h.isProbWeight.pos_len] using
    h.isStronglySmoothOn_prefix_le hC_open hC_conv hx hy hmono hsmooth hanti_deriv
      ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩

end SmoothMajorizationWeak

section Theorem5CounterexamplesAndSmoothWitness

private noncomputable def negProdLin (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(z 0 * z 1) - c * (z 0 + z 1)

private noncomputable def negProdLinFDeriv (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  -(z 1 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      z 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) -
    c • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

private lemma hasFDerivAt_negProdLin (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (negProdLin c) (negProdLinFDeriv c z) z := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z)
  refine ((hp0.mul hp1).neg.sub ((hp0.add hp1).const_mul c)).congr_fderiv ?_
  ext v
  simp only [negProdLinFDeriv, sub_apply, neg_apply, add_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  ring

private lemma contDiff_negProdLin (c : ℝ) : ContDiff ℝ 1 (negProdLin c) := by
  have hp0 : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (hp0.mul hp1).neg.sub (contDiff_const.mul (hp0.add hp1))

private lemma norm_sq_euclidean_fin2 (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma isStronglySmoothOn_negProdLin (c : ℝ) (C : Set (EuclideanSpace ℝ (Fin 2))) :
    IsStronglySmoothOn C 1 (negProdLin c) := by
  refine isStronglySmoothOn_def C 1 (negProdLin c) |>.mpr
    ⟨zero_le_one, (contDiff_negProdLin c).contDiffOn, fun u _ v _ ↦ ?_⟩
  rw [(hasFDerivAt_negProdLin c u).fderiv, (hasFDerivAt_negProdLin c v).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [one_mul, Real.norm_eq_abs]
  have happ : (negProdLinFDeriv c u - negProdLinFDeriv c v) h =
      -((u 1 - v 1) * h 0 + (u 0 - v 0) * h 1) := by
    simp only [negProdLinFDeriv, sub_apply, neg_apply, add_apply, smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  rw [happ, abs_neg]
  have hcs : ((u 1 - v 1) * h 0 + (u 0 - v 0) * h 1) ^ 2 ≤ (‖u - v‖ * ‖h‖) ^ 2 := by
    rw [mul_pow, norm_sq_euclidean_fin2 (u - v), norm_sq_euclidean_fin2 h]
    simp only [PiLp.sub_apply]
    nlinarith [sq_nonneg ((u 1 - v 1) * h 1 - (u 0 - v 0) * h 0)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hcs (by positivity))

private lemma isAntitoneDerivOn_negProdLin (c : ℝ) (C : Set (EuclideanSpace ℝ (Fin 2))) :
    IsAntitoneDerivOn (negProdLin c) C := by
  refine isAntitoneDerivOn_def (negProdLin c) C |>.mpr fun u _ v _ huv ↦ ?_
  rw [(hasFDerivAt_negProdLin c u).hasGateauxDerivAt.gateauxDeriv,
    (hasFDerivAt_negProdLin c v).hasGateauxDerivAt.gateauxDeriv]
  refine operatorConeLe_def _ _ |>.mpr fun h hh ↦ ?_
  have hu0 : u 0 ≤ v 0 := huv 0
  have hu1 : u 1 ≤ v 1 := huv 1
  have hh0 : 0 ≤ h 0 := hh 0
  have hh1 : 0 ≤ h 1 := hh 1
  simp only [negProdLinFDeriv, sub_apply, neg_apply, add_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  nlinarith

/-- Counterexample showing that the reversed inequality
`∑ k, w k * Φ (y k) ≤ ∑ k, w k * Φ (x k) + (σ / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2`
fails under `RUpMajorized w x y`: on `E = EuclideanSpace ℝ (Fin 2)`, `C = Set.univ`, `σ = 1`, and
`Φ z = -(z 0 * z 1)`, `Φ` is `1`-strongly smooth with antitone Gâteaux differential, and
`x = ![0, !₂[4, 2]]`, `y = ![!₂[0, 1], !₂[4, 1]]` satisfy `RUpMajorized w x y` while
`-2 ≤ -4 + 1 / 2` fails. -/
theorem not_rupMajorized_maj2sm_unrepaired :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let σ : ℝ := 1
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ -(z 0 * z 1)
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![4, 2]]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![4, 1]]
    IsOpen C ∧ Convex ℝ C ∧ (∀ k, x k ∈ C) ∧ (∀ k, y k ∈ C) ∧
      RUpMajorized w x y ∧ GateauxDifferentiableOn Φ C ∧
      IsStronglySmoothOn C σ Φ ∧ IsAntitoneDerivOn Φ C ∧
      ¬ (∑ k, w k * Φ (y k) ≤ ∑ k, w k * Φ (x k) + (σ / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2) := by
  intro C σ Φ w x y
  have hΦ_eq : Φ = negProdLin 0 := by ext z; simp [Φ, negProdLin]
  have hsmooth : IsStronglySmoothOn C σ Φ := hΦ_eq ▸ isStronglySmoothOn_negProdLin 0 C
  have hdiff : GateauxDifferentiableOn Φ C :=
    gateauxDifferentiableOn_of_differentiableOn hsmooth.contDiffOn.differentiableOn_one isOpen_univ
  have hanti_deriv : IsAntitoneDerivOn Φ C := hΦ_eq ▸ isAntitoneDerivOn_negProdLin 0 C
  have hrup : RUpMajorized w x y := rupMajorized_half_fin2
    (fun k ↦ by fin_cases k <;> norm_num [y])
    (fun k ↦ by fin_cases k <;> norm_num [x, y])
    (by ext k; fin_cases k <;> norm_num [x, y])
  refine ⟨isOpen_univ, convex_univ, fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _,
    hrup, hdiff, hsmooth, hanti_deriv, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    norm_sq_euclidean_fin2 (x 0 - y 0), norm_sq_euclidean_fin2 (x 1 - y 1)]
  norm_num [σ, Φ, w, x, y]

private lemma theorem5_weakRUp_maj2sm_box :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0 ∧ z 0 < 5 ∧ 0 < z 1 ∧ z 1 < 5}
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ -(z 0 * z 1) - 10 * (z 0 + z 1)
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 2, 1 / 2], WithLp.toLp 2 ![9 / 2, 5 / 2]]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 2, 3 / 2], WithLp.toLp 2 ![9 / 2, 3 / 2]]
    IsOpen C ∧ Convex ℝ C ∧ (∀ k, x k ∈ C) ∧ (∀ k, y k ∈ C) ∧
      WeakRUpMajorized w x y ∧ AntitoneOn Φ C ∧ GateauxDifferentiableOn Φ C ∧
      IsStronglySmoothOn C 1 Φ ∧ IsAntitoneDerivOn Φ C ∧
      ¬ (∑ k, w k * Φ (y k) ≤ ∑ k, w k * Φ (x k) + (1 / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2) := by
  intro C Φ w x y
  have hC_open : IsOpen C := by
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    have heq : C = (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ⁻¹' Set.Ioo 0 5 ∩
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ⁻¹' Set.Ioo 0 5 := by
      ext z; simp [C, and_assoc]
    exact heq ▸ (isOpen_Ioo.preimage hp0).inter (isOpen_Ioo.preimage hp1)
  have hC_conv : Convex ℝ C := by
    intro u hu v hv a b ha hb hab
    simp only [C, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · obtain rfl : b = 1 := by linarith
      simpa using hv
    · refine ⟨by nlinarith [hu.1, hv.1], ?_, by nlinarith [hu.2.2.1, hv.2.2.1], ?_⟩
      · calc a * u 0 + b * v 0 < a * 5 + b * 5 :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu.2.1 ha_pos)
              (mul_le_mul_of_nonneg_left hv.2.1.le hb)
          _ = 5 := by linear_combination 5 * hab
      · calc a * u 1 + b * v 1 < a * 5 + b * 5 :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu.2.2.2 ha_pos)
              (mul_le_mul_of_nonneg_left hv.2.2.2.le hb)
          _ = 5 := by linear_combination 5 * hab
  have hxC : ∀ k, x k ∈ C := fun k ↦ by fin_cases k <;> norm_num [C, x]
  have hyC : ∀ k, y k ∈ C := fun k ↦ by fin_cases k <;> norm_num [C, y]
  have hwrup : WeakRUpMajorized w x y := weakRUpMajorized_half_fin2
    (fun k ↦ by fin_cases k <;> norm_num [y])
    (fun k ↦ by fin_cases k <;> norm_num [x, y])
    (fun k ↦ by fin_cases k <;> norm_num [x, y])
  have hanti : AntitoneOn Φ C := fun u hu v hv huv ↦ by
    have h0 : u 0 ≤ v 0 := huv 0
    have h1 : u 1 ≤ v 1 := huv 1
    have hmul : u 0 * u 1 ≤ v 0 * v 1 :=
      (mul_le_mul_of_nonneg_left h1 hu.1.le).trans (mul_le_mul_of_nonneg_right h0 hv.2.2.1.le)
    simp only [Φ]; linarith
  have hsmooth : IsStronglySmoothOn C 1 Φ := isStronglySmoothOn_negProdLin 10 C
  have hdiff : GateauxDifferentiableOn Φ C :=
    gateauxDifferentiableOn_of_differentiableOn hsmooth.contDiffOn.differentiableOn_one hC_open
  refine ⟨hC_open, hC_conv, hxC, hyC, hwrup, hanti, hdiff, hsmooth,
    isAntitoneDerivOn_negProdLin 10 C, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    norm_sq_euclidean_fin2 (x 0 - y 0), norm_sq_euclidean_fin2 (x 1 - y 1)]
  norm_num [Φ, w, x, y]

/-- Counterexample showing that under `WeakRUpMajorized w x y`, assuming `AntitoneOn Φ C` fails
both for `∑ k, w k * Φ (y k) ≤ ∑ k, w k * Φ (x k) + (σ / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2` (via
`Φ z = -(z 0 * z 1) - 10 * (z 0 + z 1)` on `(0, 5) × (0, 5) ⊆ ℝ²`) and for the swapped direction
`∑ k, w k * Φ (x k) ≤ ∑ k, w k * Φ (y k) + (σ / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2` (via
`Φ t = -t` on `ℝ`). -/
theorem not_weakRUpMajorized_smooth_antitoneOn_unrepaired :
    (let C : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0 ∧ z 0 < 5 ∧ 0 < z 1 ∧ z 1 < 5}
      let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ -(z 0 * z 1) - 10 * (z 0 + z 1)
      let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
      let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
        ![WithLp.toLp 2 ![1 / 2, 1 / 2], WithLp.toLp 2 ![9 / 2, 5 / 2]]
      let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
        ![WithLp.toLp 2 ![1 / 2, 3 / 2], WithLp.toLp 2 ![9 / 2, 3 / 2]]
      IsOpen C ∧ Convex ℝ C ∧ (∀ k, x k ∈ C) ∧ (∀ k, y k ∈ C) ∧
        WeakRUpMajorized w x y ∧ AntitoneOn Φ C ∧ GateauxDifferentiableOn Φ C ∧
        IsStronglySmoothOn C 1 Φ ∧ IsAntitoneDerivOn Φ C ∧
        ¬ (∑ k, w k * Φ (y k) ≤
            ∑ k, w k * Φ (x k) + (1 / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2)) ∧
    (let C : Set ℝ := Set.univ
      let Φ : ℝ → ℝ := fun t ↦ -t
      let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
      let x : Fin 2 → ℝ := ![0, 0]
      let y : Fin 2 → ℝ := ![1, 2]
      IsOpen C ∧ Convex ℝ C ∧ (∀ k, x k ∈ C) ∧ (∀ k, y k ∈ C) ∧
        WeakRUpMajorized w x y ∧ AntitoneOn Φ C ∧ GateauxDifferentiableOn Φ C ∧
        IsStronglySmoothOn C 0 Φ ∧ IsAntitoneDerivOn Φ C ∧
        ¬ (∑ k, w k * Φ (x k) ≤
            ∑ k, w k * Φ (y k) + (0 / 2) * ∑ k, w k * ‖x k - y k‖ ^ 2)) := by
  refine ⟨theorem5_weakRUp_maj2sm_box, ?_⟩
  intro C Φ w x y
  have hwrup : WeakRUpMajorized w x y := weakRUpMajorized_half_fin2 (by norm_num [y])
    (by norm_num [x, y]) (by norm_num [x, y])
  have hfderiv : ∀ a : ℝ, HasFDerivAt Φ (-ContinuousLinearMap.id ℝ ℝ) a :=
    fun a ↦ (hasFDerivAt_id a).neg
  have hsmooth : IsStronglySmoothOn C 0 Φ := isStronglySmoothOn_def C 0 Φ |>.mpr
    ⟨le_rfl, contDiff_id.neg.contDiffOn, fun u _ v _ ↦ by
      rw [(hfderiv u).fderiv, (hfderiv v).fderiv, sub_self, norm_zero, zero_mul]⟩
  have hdiff : GateauxDifferentiableOn Φ C :=
    gateauxDifferentiableOn_def Φ C |>.mpr fun a _ ↦
      (hfderiv a).hasGateauxDerivAt.gateauxDifferentiableAt
  have hanti_deriv : IsAntitoneDerivOn Φ C :=
    isAntitoneDerivOn_def Φ C |>.mpr fun u _ v _ _ ↦ by
      rw [(hfderiv u).hasGateauxDerivAt.gateauxDeriv,
        (hfderiv v).hasGateauxDerivAt.gateauxDeriv]
      exact OperatorConeLe.refl _
  refine ⟨isOpen_univ, convex_univ, fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _,
    hwrup, fun _ _ _ _ h ↦ neg_le_neg h, hdiff, hsmooth, hanti_deriv, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [Φ, w, x, y]

/-- **Joint non-vacuity witness for repaired smooth `WeakRUpMajorized`**: on `C = Set.Ioi (0 : ℝ)`,
`Φ t = -Real.exp (-t)` simultaneously satisfies `MonotoneOn`, `IsStronglySmoothOn C 1 Φ`, and
`IsAntitoneDerivOn Φ C`, with a strictly weak `WeakRUpMajorized` pair `x = ![1, 1]`,
`y = ![2, 3]`. -/
theorem neg_exp_neg_monotoneOn_isStronglySmoothOn_isAntitoneDerivOn :
    let C : Set ℝ := Set.Ioi 0
    let Φ : ℝ → ℝ := fun t ↦ -Real.exp (-t)
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![2, 3]
    IsOpen C ∧ Convex ℝ C ∧ (∀ k, x k ∈ C) ∧ (∀ k, y k ∈ C) ∧
      MonotoneOn Φ C ∧ IsStronglySmoothOn C 1 Φ ∧ IsAntitoneDerivOn Φ C ∧
      WeakRUpMajorized w x y ∧ ¬ RUpMajorized w x y ∧
      (∀ n : Fin 2, ∑ k ∈ Iic n, w k * Φ (x k) ≤
        ∑ k ∈ Iic n, w k * Φ (y k) + (1 / 2) * ∑ k ∈ Iic n, w k * ‖x k - y k‖ ^ 2) := by
  intro C Φ w x y
  have hmono : MonotoneOn Φ C :=
    fun a _ b _ hab ↦ neg_le_neg (Real.exp_le_exp.mpr (neg_le_neg hab))
  have hgderiv : ∀ a : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-a)) a :=
    fun a ↦ ((hasDerivAt_id' a).neg.exp).congr_deriv (by simp)
  have hfderiv : ∀ a : ℝ,
      HasFDerivAt Φ (Real.exp (-a) • ContinuousLinearMap.id ℝ ℝ) a := fun a ↦ by
    have hd : HasDerivAt Φ (Real.exp (-a)) a := (hgderiv a).neg.congr_deriv (by ring)
    exact hd.hasFDerivAt.congr_fderiv (by ext; simp)
  have hsmooth : IsStronglySmoothOn C 1 Φ := by
    refine isStronglySmoothOn_def C 1 Φ |>.mpr
      ⟨zero_le_one, (Real.contDiff_exp.comp contDiff_id.neg).neg.contDiffOn, fun u hu v hv ↦ ?_⟩
    rw [(hfderiv u).fderiv, (hfderiv v).fderiv, ← sub_smul, norm_smul,
      ContinuousLinearMap.norm_id, mul_one]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hgderiv t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt ht)))
      (convex_Ioi 0) hv hu
  have hanti_deriv : IsAntitoneDerivOn Φ C :=
    isAntitoneDerivOn_def Φ C |>.mpr fun u _ v _ huv ↦ by
      rw [(hfderiv u).hasGateauxDerivAt.gateauxDeriv,
        (hfderiv v).hasGateauxDerivAt.gateauxDeriv]
      refine operatorConeLe_def _ _ |>.mpr fun h hh ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg huv)) hh
  have hxC : ∀ k, x k ∈ C := fun k ↦ by fin_cases k <;> norm_num [C, x]
  have hyC : ∀ k, y k ∈ C := fun k ↦ by fin_cases k <;> norm_num [C, y]
  have hwrup : WeakRUpMajorized w x y := weakRUpMajorized_half_fin2 (by norm_num [y])
    (by norm_num [x, y]) (by norm_num [x, y])
  have hnot_rup : ¬ RUpMajorized w x y := fun hrup ↦ by
    have hsum := hrup.sum_eq
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    norm_num [w, x, y] at hsum
  exact ⟨isOpen_Ioi, convex_Ioi 0, hxC, hyC, hmono, hsmooth, hanti_deriv, hwrup, hnot_rup,
    fun n ↦ hwrup.isStronglySmoothOn_prefix_le isOpen_Ioi (convex_Ioi 0) hxC hyC hmono hsmooth
      hanti_deriv n⟩

end Theorem5CounterexamplesAndSmoothWitness

/-! ### 5. Doubly stochastic counterexample and Ostrowski (`main.tex:845–909`) -/

section DoublyStochastic

/-- **Vector majorization is not characterized by doubly stochastic matrices**: for
`x = ![!₂[2, 1], !₂[0, 1]]` and `y = ![!₂[2, 2], 0]` in `EuclideanSpace ℝ (Fin 2)`, `x` and `y`
are antitone with `y 1 = 0`, `x 0 ≤ y 0`, and `LDownMajorized (fun _ ↦ 1 / 2) x y`, yet no real
matrix `A : Matrix (Fin 2) (Fin 2) ℝ` (a fortiori no doubly stochastic matrix) satisfies
`∀ i, x i = ∑ j, A i j • y j`. -/
theorem ldownMajorized_not_exists_matrix_mul :
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![0, 1]]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![2, 2], 0]
    Antitone x ∧ Antitone y ∧ y 1 = 0 ∧ x 0 ≤ y 0 ∧ LDownMajorized w x y ∧
      (¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, ∀ i : Fin 2, x i = ∑ j : Fin 2, A i j • y j) ∧
      (¬ ∃ P ∈ doublyStochastic ℝ (Fin 2), ∀ i : Fin 2, x i = ∑ j : Fin 2, P i j • y j) := by
  intro w x y
  have hanti_x : Antitone x := fun i j hij k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [x, Matrix.cons_val_zero, Matrix.cons_val_one] at hij ⊢
  have hanti_y : Antitone y := fun i j hij k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [y, Matrix.cons_val_zero, Matrix.cons_val_one] at hij ⊢
  have hx0_le : x 0 ≤ y 0 := fun k ↦ by fin_cases k <;> norm_num [x, y]
  have hmaj : LDownMajorized w x y := by
    refine ldownMajorized_def w x y |>.mpr ⟨weakLDownMajorized_def w x y |>.mpr
      ⟨isProbWeight_half_fin2, hanti_x, fun n ↦ ?_⟩, ?_⟩
    · fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [show Iic (0 : Fin 2) = {0} by decide, sum_singleton, sum_singleton]
        exact smul_le_smul_of_nonneg_left hx0_le (by norm_num [w])
      · rw [show Iic (1 : Fin 2) = univ by decide, Fin.sum_univ_two, Fin.sum_univ_two]
        intro k; fin_cases k <;> norm_num [w, x, y]
    · ext k; rw [Fin.sum_univ_two, Fin.sum_univ_two]; fin_cases k <;> norm_num [w, x, y]
  have hno_mat : ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      ∀ i : Fin 2, x i = ∑ j : Fin 2, A i j • y j := by
    rintro ⟨A, hA⟩
    have h0 := hA 0
    rw [Fin.sum_univ_two] at h0
    have hc0 : (x 0) 0 = (A 0 0 • y 0 + A 0 1 • y 1) 0 := congrArg (· 0) h0
    have hc1 : (x 0) 1 = (A 0 0 • y 0 + A 0 1 • y 1) 1 := congrArg (· 1) h0
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, smul_zero, add_zero,
      PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul] at hc0 hc1
    linarith
  exact ⟨hanti_x, hanti_y, rfl, hx0_le, hmaj, hno_mat, fun ⟨P, _, hP⟩ ↦ hno_mat ⟨P, hP⟩⟩

/-- **Ostrowski's doubly stochastic sufficiency theorem in ordered `ℝ`-modules**: for `N ≠ 0`, if
`x, y : Fin N → E` are antitone families in an ordered `ℝ`-module `E` and `P` is an `N × N` doubly
stochastic real matrix such that `x i = ∑ j, P i j • y j` for every `i`, then `x` is uniformly
`L↓`-majorized by `y` (`LDownMajorized (fun _ ↦ (N : ℝ)⁻¹) x y`). -/
theorem ldownMajorized_uniform_of_doublyStochastic {E : Type*}
    [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [Module ℝ E] [IsOrderedModule ℝ E]
    {N : ℕ} [NeZero N] {x y : Fin N → E} (hx : Antitone x) (hy : Antitone y)
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P ∈ doublyStochastic ℝ (Fin N))
    (hxy : ∀ i : Fin N, x i = ∑ j : Fin N, P i j • y j) :
    LDownMajorized (fun _ : Fin N ↦ (N : ℝ)⁻¹) x y := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hw : IsProbWeight (fun _ : Fin N ↦ (N : ℝ)⁻¹) :=
    isProbWeight_def _ |>.mpr ⟨fun _ ↦ inv_pos.mpr hN_pos, by
      simp [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']⟩
  have htot_unweighted : ∑ i : Fin N, x i = ∑ j : Fin N, y j := by
    calc ∑ i : Fin N, x i
        = ∑ i : Fin N, ∑ j : Fin N, P i j • y j := sum_congr rfl fun i _ ↦ hxy i
      _ = ∑ j : Fin N, ∑ i : Fin N, P i j • y j := sum_comm
      _ = ∑ j : Fin N, (∑ i : Fin N, P i j) • y j :=
          sum_congr rfl fun j _ ↦ (sum_smul ..).symm
      _ = ∑ j : Fin N, y j :=
          sum_congr rfl fun j _ ↦ by rw [sum_col_of_mem_doublyStochastic hP j, one_smul]
  have htot : ∑ i : Fin N, (N : ℝ)⁻¹ • x i = ∑ j : Fin N, (N : ℝ)⁻¹ • y j := by
    rw [← smul_sum, ← smul_sum, htot_unweighted]
  refine ldownMajorized_def _ _ _ |>.mpr
    ⟨weakLDownMajorized_def _ _ _ |>.mpr ⟨hw, hx, fun n ↦ ?_⟩, htot⟩
  rw [← smul_sum, ← smul_sum]
  refine smul_le_smul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
  let c : Fin N → ℝ := fun j ↦ ∑ i ∈ Iic n, P i j
  have hc_nonneg : ∀ j : Fin N, 0 ≤ c j :=
    fun j ↦ sum_nonneg fun i _ ↦ nonneg_of_mem_doublyStochastic hP
  have hc_le_one : ∀ j : Fin N, c j ≤ 1 := fun j ↦ by
    rw [← sum_col_of_mem_doublyStochastic hP j]
    exact sum_le_univ_sum_of_nonneg fun i ↦ nonneg_of_mem_doublyStochastic hP
  have hsum_c : ∑ j : Fin N, c j = ∑ _j ∈ Iic n, (1 : ℝ) := by
    calc ∑ j : Fin N, c j
        = ∑ i ∈ Iic n, ∑ j : Fin N, P i j := sum_comm
      _ = ∑ _i ∈ Iic n, (1 : ℝ) :=
          sum_congr rfl fun i _ ↦ sum_row_of_mem_doublyStochastic hP i
  have hbal : ∑ j ∈ (Iic n)ᶜ, c j = ∑ j ∈ Iic n, (1 - c j) := by
    have hsplit : ∑ j ∈ Iic n, c j + ∑ j ∈ (Iic n)ᶜ, c j = ∑ j : Fin N, c j :=
      sum_add_sum_compl (Iic n) c
    have hsub : ∑ j ∈ Iic n, (1 - c j) = (∑ _j ∈ Iic n, (1 : ℝ)) - ∑ j ∈ Iic n, c j :=
      sum_sub_distrib _ _
    linarith
  have hx_eq : ∑ i ∈ Iic n, x i = ∑ j : Fin N, c j • y j := by
    calc ∑ i ∈ Iic n, x i
        = ∑ i ∈ Iic n, ∑ j : Fin N, P i j • y j := sum_congr rfl fun i _ ↦ hxy i
      _ = ∑ j : Fin N, ∑ i ∈ Iic n, P i j • y j := sum_comm
      _ = ∑ j : Fin N, c j • y j := sum_congr rfl fun j _ ↦ (sum_smul ..).symm
  have hcompl_le : ∑ j ∈ (Iic n)ᶜ, c j • y j ≤ (∑ j ∈ (Iic n)ᶜ, c j) • y n := by
    rw [sum_smul]
    refine sum_le_sum fun j hj ↦ ?_
    have hnj : n ≤ j := le_of_lt (not_le.mp (mem_Iic.not.mp (mem_compl.mp hj)))
    exact smul_le_smul_of_nonneg_left (hy hnj) (hc_nonneg j)
  have hIic_ge : (∑ j ∈ Iic n, (1 - c j)) • y n ≤ ∑ j ∈ Iic n, (1 - c j) • y j := by
    rw [sum_smul]
    exact sum_le_sum fun j hj ↦
      smul_le_smul_of_nonneg_left (hy (mem_Iic.mp hj)) (sub_nonneg.mpr (hc_le_one j))
  rw [hbal] at hcompl_le
  calc ∑ i ∈ Iic n, x i
      = ∑ j ∈ Iic n, c j • y j + ∑ j ∈ (Iic n)ᶜ, c j • y j := by
          rw [hx_eq, ← sum_add_sum_compl (Iic n)]
    _ ≤ ∑ j ∈ Iic n, c j • y j + ∑ j ∈ Iic n, (1 - c j) • y j :=
          add_le_add_right (hcompl_le.trans hIic_ge) _
    _ = ∑ j ∈ Iic n, y j := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [← add_smul, add_sub_cancel, one_smul]

end DoublyStochastic

end Papers.arxiv_2104_11605

end

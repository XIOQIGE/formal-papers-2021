module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Kadets, Dmytro Seliutin,
   "Completeness in topological vector spaces and filters on N", arXiv:2106.15192,
   https://arxiv.org/abs/2106.15192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2106_15192.FilterCompleteness

import PaperLib.NumberTheory.LSeries.LambertSeries.Basic

/-!
# Bounded Completeness Over Filters, B-UBP Filters, and Locally Convex Statistical Completeness

This module formalizes Section 4.2 (*Completeness and boundedness*) of Vladimir Kadets and Dmytro
Seliutin, *"Completeness in topological vector spaces and filters on $\mathbb{N}$"*
(`arXiv:2106.15192v1`), under standard Lean axioms. It develops pointwise `F`-bounded,
`F`-bounded, and stationary `F`-bounded sequences in dual normed spaces, De Bondt–Vernaeve B-UBP
and stationary B-UBP filters on `ℕ` (establishing that the Fréchet filter `Filter.atTop` is a B-UBP
filter by the Banach–Steinhaus theorem), bounded completeness over filters
(`IsBoundedlyCompleteOver`,
`IsBoundedlyCountablyComplete`, `IsBoundedlySeqComplete`) and its permanence properties, bounded
countable completeness of weak-star duals `(Y^*, σ(Y^*, Y))` of Banach spaces, `F`-completeness of
weak-star duals of Banach spaces over stationary B-UBP filters, Cesàro averaging of bounded
statistically Cauchy sequences in locally convex topological vector spaces, and bounded
`f`-statistical completeness of boundedly sequentially complete locally convex spaces for all
unbounded modulus functions `f`.

## Main declarations

* `Papers.arxiv_2106_15192.IsPointwiseFilterBounded`, `Papers.arxiv_2106_15192.IsFilterBounded`,
  `Papers.arxiv_2106_15192.IsStationaryFilterBounded`, `Papers.arxiv_2106_15192.IsBUBPFilter`,
  `Papers.arxiv_2106_15192.IsStationaryBUBPFilter`,
  `Papers.arxiv_2106_15192.isBUBPFilter_atTop`: pointwise `F`-bounded, `F`-bounded, and stationary
  `F`-bounded dual sequences, (stationary) B-UBP filters, and the Banach–Steinhaus B-UBP property of
  `Filter.atTop`.
* `Papers.arxiv_2106_15192.IsBoundedlyCompleteOver`,
  `Papers.arxiv_2106_15192.IsBoundedlySeqComplete`,
  `Papers.arxiv_2106_15192.IsBoundedlyCountablyComplete`,
  `Papers.arxiv_2106_15192.isBoundedlyCompleteOver_iff_forall_clusterPt`,
  `Papers.arxiv_2106_15192.IsBoundedlyCompleteOver.of_le`: bounded completeness over filters on
  `ℕ`, bounded sequential and countable completeness, and downward filter-refinement permanence.
* `Papers.arxiv_2106_15192.isBoundedlyCountablyComplete_weakDual`,
  `Papers.arxiv_2106_15192.isCompleteOver_weakDual_of_isStationaryBUBPFilter`,
  `Papers.arxiv_2106_15192.isCompleteOver_weakDual_of_isBUBPFilter`,
  `Papers.arxiv_2106_15192.isSeqCompleteTVS_weakDual_of_atTop_bubp`: bounded countable
  completeness of `WeakDual 𝕜 Y` for Banach spaces `Y`, and completeness of `WeakDual 𝕜 Y` over
  stationary B-UBP filters (in particular over `Filter.atTop`).
* `Papers.arxiv_2106_15192.cesaroAvg`, `Papers.arxiv_2106_15192.cesaroAvgZero`,
  `Papers.arxiv_2106_15192.isVonNBounded_and_cauchy_cesaroAvg`,
  `Papers.arxiv_2106_15192.isBoundedlyCompleteOver_statisticalFilter`,
  `Papers.arxiv_2106_15192.isBoundedlyCompleteOver_modulusFilter`: Cesàro Cauchyness of bounded
  `statisticalFilter`-Cauchy sequences in locally convex spaces, bounded `statisticalFilter`
  completeness, and bounded `modulusFilter` completeness for every unbounded modulus function `f`.

## Source correspondence

Corresponds to Section 4.2 (`\subsection{Completeness and boundedness}`, lines 335–435) of
`main.tex` (`arXiv:2106.15192`):
* Lines 339–347: `IsPointwiseFilterBounded`, `IsFilterBounded`, `IsStationaryFilterBounded`,
  `isStationaryFilterBounded_iff_exists_isStationary_bddAbove`, `IsBUBPFilter`,
  `IsStationaryBUBPFilter`, `IsBUBPFilter.isStationaryBUBPFilter`,
  `isStationaryBUBPFilter_ultrafilter_iff`, `isBUBPFilter_atTop`.
* `\label{def-F-complete}` (lines 350–352): `IsBoundedlyCompleteOver`, `IsBoundedlySeqComplete`,
  `IsBoundedlyCountablyComplete`, and permanence properties.
* `\label{thm-dual-bcompl}` (lines 356–363): `isBounded_toStrongDual_iff_isVonNBounded`,
  `isBoundedlyCountablyComplete_weakDual`.
* `\label{thm-bcompl-Fcoml}` (lines 365–370):
  `isCompleteOver_weakDual_of_isStationaryBUBPFilter`,
  `isCompleteOver_weakDual_of_isBUBPFilter`, `isSeqCompleteTVS_weakDual_of_atTop_bubp`.
* `\label{lem-loc-conv-stat-Cesaro}` (lines 382–408): `cesaroAvg`, `cesaroAvgZero`,
  `isVonNBounded_and_cauchy_cesaroAvg`, `isVonNBounded_and_cauchy_cesaroAvg_real`,
  `isVonNBounded_and_cauchy_cesaroAvgZero`.
* `\label{thm-loc-conv-bFst-compl}` (lines 411–427):
  `isBoundedlyCompleteOver_statisticalFilter`, `isBoundedlyCompleteOver_statisticalFilter_real`.
* `\label{cor-loc-conv-bFst-compl}` (lines 429–434):
  `isBoundedlyCompleteOver_modulusFilter`, `isBoundedlyCompleteOver_modulusFilter_real`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal Pointwise Topology Uniformity
open PaperLib

namespace Papers.arxiv_2106_15192

/-! ### Pointwise `F`-boundedness, `F`-boundedness, and (stationary) B-UBP filters -/

/-- A sequence of continuous linear functionals `xStar : ℕ → StrongDual 𝕜 X` on a normed space `X`
is *pointwise `F`-bounded* along a filter `F` on `ℕ` if for every `x : X`, there exists `C > 0`
such that `{n : ℕ | ‖xStar n x‖ < C} ∈ F`. -/
def IsPointwiseFilterBounded {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (F : Filter ℕ) (xStar : ℕ → StrongDual 𝕜 X) : Prop :=
  ∀ x : X, ∃ C : ℝ, 0 < C ∧ {n : ℕ | ‖xStar n x‖ < C} ∈ F

/-- Definitional unfolding of `IsPointwiseFilterBounded`. -/
lemma isPointwiseFilterBounded_def {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (F : Filter ℕ) (xStar : ℕ → StrongDual 𝕜 X) :
    IsPointwiseFilterBounded F xStar =
      (∀ x : X, ∃ C : ℝ, 0 < C ∧ {n : ℕ | ‖xStar n x‖ < C} ∈ F) := rfl

/-- Logical equivalence unfolding `IsPointwiseFilterBounded`. -/
@[simp, grind =]
lemma isPointwiseFilterBounded_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {F : Filter ℕ} {xStar : ℕ → StrongDual 𝕜 X} :
    IsPointwiseFilterBounded F xStar ↔
      ∀ x : X, ∃ C : ℝ, 0 < C ∧ {n : ℕ | ‖xStar n x‖ < C} ∈ F := Iff.rfl

/-- A sequence of continuous linear functionals `xStar : ℕ → StrongDual 𝕜 X` is *`F`-bounded* along
a filter `F` on `ℕ` if there exists `C > 0` such that `{n : ℕ | ‖xStar n‖ < C} ∈ F`. -/
def IsFilterBounded {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (F : Filter ℕ) (xStar : ℕ → StrongDual 𝕜 X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ {n : ℕ | ‖xStar n‖ < C} ∈ F

/-- Definitional unfolding of `IsFilterBounded`. -/
lemma isFilterBounded_def {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (F : Filter ℕ) (xStar : ℕ → StrongDual 𝕜 X) :
    IsFilterBounded F xStar = (∃ C : ℝ, 0 < C ∧ {n : ℕ | ‖xStar n‖ < C} ∈ F) := rfl

/-- Logical equivalence unfolding `IsFilterBounded`. -/
@[simp, grind =]
lemma isFilterBounded_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] {F : Filter ℕ} {xStar : ℕ → StrongDual 𝕜 X} :
    IsFilterBounded F xStar ↔ ∃ C : ℝ, 0 < C ∧ {n : ℕ | ‖xStar n‖ < C} ∈ F := Iff.rfl

/-- A sequence of continuous linear functionals `xStar : ℕ → StrongDual 𝕜 X` is *stationary
`F`-bounded* along a filter `F` on `ℕ` if there exists `C > 0` such that
`{n : ℕ | ‖xStar n‖ < C}` is `F`-stationary. -/
def IsStationaryFilterBounded {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (F : Filter ℕ) (xStar : ℕ → StrongDual 𝕜 X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ IsStationary F {n : ℕ | ‖xStar n‖ < C}

/-- Definitional unfolding of `IsStationaryFilterBounded`. -/
lemma isStationaryFilterBounded_def {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (F : Filter ℕ) (xStar : ℕ → StrongDual 𝕜 X) :
    IsStationaryFilterBounded F xStar =
      (∃ C : ℝ, 0 < C ∧ IsStationary F {n : ℕ | ‖xStar n‖ < C}) := rfl

/-- Logical equivalence unfolding `IsStationaryFilterBounded`. -/
@[simp, grind =]
lemma isStationaryFilterBounded_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {F : Filter ℕ} {xStar : ℕ → StrongDual 𝕜 X} :
    IsStationaryFilterBounded F xStar ↔
      ∃ C : ℝ, 0 < C ∧ IsStationary F {n : ℕ | ‖xStar n‖ < C} := Iff.rfl

/-- Every `F`-bounded sequence in `StrongDual 𝕜 X` is pointwise `F`-bounded. -/
theorem IsFilterBounded.isPointwiseFilterBounded {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {F : Filter ℕ} {xStar : ℕ → StrongDual 𝕜 X}
    (hx : IsFilterBounded F xStar) : IsPointwiseFilterBounded F xStar := by
  obtain ⟨C, hC, hCF⟩ := hx
  intro x
  refine ⟨C * (‖x‖ + 1), by positivity, Filter.mem_of_superset hCF fun n hn ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hn ⊢
  calc ‖xStar n x‖ ≤ ‖xStar n‖ * ‖x‖ := (xStar n).le_opNorm x
    _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right hn.le (norm_nonneg x)
    _ < C * (‖x‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖x‖) hC

/-- For any proper filter `F`, every `F`-bounded sequence in `StrongDual 𝕜 X` is stationary
`F`-bounded. -/
theorem IsFilterBounded.isStationaryFilterBounded {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {F : Filter ℕ} [F.NeBot]
    {xStar : ℕ → StrongDual 𝕜 X} (hx : IsFilterBounded F xStar) :
    IsStationaryFilterBounded F xStar :=
  let ⟨C, hC, hCF⟩ := hx; ⟨C, hC, IsStationary.of_mem hCF⟩

/-- Along an ultrafilter `U` on `ℕ`, stationary `U`-boundedness coincides with `U`-boundedness. -/
theorem isStationaryFilterBounded_ultrafilter_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (U : Ultrafilter ℕ)
    {xStar : ℕ → StrongDual 𝕜 X} :
    IsStationaryFilterBounded (U : Filter ℕ) xStar ↔ IsFilterBounded (U : Filter ℕ) xStar := by
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  rw [isStationary_iff_compl_notMem]
  exact Ultrafilter.compl_notMem_iff

/-- A dual sequence `xStar` is stationary `F`-bounded if and only if there exists an `F`-stationary
set `A ⊆ ℕ` on which `n ↦ ‖xStar n‖` is bounded above. -/
theorem isStationaryFilterBounded_iff_exists_isStationary_bddAbove {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {F : Filter ℕ}
    {xStar : ℕ → StrongDual 𝕜 X} :
    IsStationaryFilterBounded F xStar ↔
      ∃ A : Set ℕ, IsStationary F A ∧ BddAbove ((fun n : ℕ ↦ ‖xStar n‖) '' A) := by
  refine ⟨fun ⟨C, _, hC⟩ ↦ ⟨{n : ℕ | ‖xStar n‖ < C}, hC, ⟨C, ?_⟩⟩, fun ⟨A, hA, C, hC⟩ ↦ ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact hn.le
  · have hpos : 0 < max C 0 + 1 := add_pos_of_nonneg_of_pos (le_max_right C 0) one_pos
    refine ⟨max C 0 + 1, hpos, fun B hB ↦ ?_⟩
    obtain ⟨n, hnA, hnB⟩ := hA B hB
    refine ⟨n, ?_, hnB⟩
    rw [Set.mem_ofPred_eq]
    have hnC : ‖xStar n‖ ≤ C := hC (Set.mem_image_of_mem _ hnA)
    exact lt_of_le_of_lt hnC (lt_of_le_of_lt (le_max_left C 0) (lt_add_one _))

section BUBPFilters

universe u v

/-- A free filter `F` on `ℕ` is a *B-UBP filter* over a nontrivially normed field `𝕜` (at Banach
space universe `v`) if for every Banach space `X : Type v` over `𝕜`, every pointwise `F`-bounded
sequence in `StrongDual 𝕜 X` is `F`-bounded. -/
def IsBUBPFilter (𝕜 : Type u) [NontriviallyNormedField 𝕜] (F : Filter ℕ) : Prop :=
  F.IsFree ∧ ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (xStar : ℕ → StrongDual 𝕜 X), IsPointwiseFilterBounded F xStar → IsFilterBounded F xStar

/-- Definitional unfolding of `IsBUBPFilter`. -/
lemma isBUBPFilter_def (𝕜 : Type u) [NontriviallyNormedField 𝕜] (F : Filter ℕ) :
    IsBUBPFilter.{u, v} 𝕜 F =
      (F.IsFree ∧ ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        (xStar : ℕ → StrongDual 𝕜 X),
        IsPointwiseFilterBounded F xStar → IsFilterBounded F xStar) := rfl

/-- Logical equivalence unfolding `IsBUBPFilter`. -/
@[simp, grind =]
lemma isBUBPFilter_iff {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Filter ℕ} :
    IsBUBPFilter.{u, v} 𝕜 F ↔
      F.IsFree ∧ ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        (xStar : ℕ → StrongDual 𝕜 X),
        IsPointwiseFilterBounded F xStar → IsFilterBounded F xStar := Iff.rfl

/-- A free filter `F` on `ℕ` is a *stationary B-UBP filter* over `𝕜` (at Banach space universe `v`)
if for every Banach space `X : Type v` over `𝕜`, every pointwise `F`-bounded sequence in
`StrongDual 𝕜 X` is stationary `F`-bounded. -/
def IsStationaryBUBPFilter (𝕜 : Type u) [NontriviallyNormedField 𝕜] (F : Filter ℕ) : Prop :=
  F.IsFree ∧ ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (xStar : ℕ → StrongDual 𝕜 X),
    IsPointwiseFilterBounded F xStar → IsStationaryFilterBounded F xStar

/-- Definitional unfolding of `IsStationaryBUBPFilter`. -/
lemma isStationaryBUBPFilter_def (𝕜 : Type u) [NontriviallyNormedField 𝕜] (F : Filter ℕ) :
    IsStationaryBUBPFilter.{u, v} 𝕜 F =
      (F.IsFree ∧ ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        (xStar : ℕ → StrongDual 𝕜 X),
        IsPointwiseFilterBounded F xStar → IsStationaryFilterBounded F xStar) := rfl

/-- Logical equivalence unfolding `IsStationaryBUBPFilter`. -/
@[simp, grind =]
lemma isStationaryBUBPFilter_iff {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Filter ℕ} :
    IsStationaryBUBPFilter.{u, v} 𝕜 F ↔
      F.IsFree ∧ ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        (xStar : ℕ → StrongDual 𝕜 X),
        IsPointwiseFilterBounded F xStar → IsStationaryFilterBounded F xStar := Iff.rfl

/-- Every B-UBP filter is free. -/
theorem IsBUBPFilter.isFree {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Filter ℕ}
    (hF : IsBUBPFilter.{u, v} 𝕜 F) : F.IsFree := hF.1

/-- Every stationary B-UBP filter is free. -/
theorem IsStationaryBUBPFilter.isFree {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Filter ℕ}
    (hF : IsStationaryBUBPFilter.{u, v} 𝕜 F) : F.IsFree := hF.1

/-- Every B-UBP filter is a stationary B-UBP filter. -/
theorem IsBUBPFilter.isStationaryBUBPFilter {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Filter ℕ}
    (hF : IsBUBPFilter.{u, v} 𝕜 F) : IsStationaryBUBPFilter.{u, v} 𝕜 F := by
  have : F.NeBot := hF.1.neBot
  exact ⟨hF.1, fun X _ _ _ xStar hx ↦ (hF.2 X xStar hx).isStationaryFilterBounded⟩

/-- For an ultrafilter `U` on `ℕ`, being a stationary B-UBP filter coincides with being a B-UBP
filter. -/
theorem isStationaryBUBPFilter_ultrafilter_iff (𝕜 : Type u) [NontriviallyNormedField 𝕜]
    (U : Ultrafilter ℕ) :
    IsStationaryBUBPFilter.{u, v} 𝕜 (U : Filter ℕ) ↔ IsBUBPFilter.{u, v} 𝕜 (U : Filter ℕ) := by
  rw [isStationaryBUBPFilter_iff, isBUBPFilter_iff]
  exact and_congr_right fun _ ↦
    forall_congr' fun X ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      forall_congr' fun xStar ↦ imp_congr_right fun _ ↦ isStationaryFilterBounded_ultrafilter_iff U

/-- By the Banach–Steinhaus theorem, the Fréchet filter `Filter.atTop` on `ℕ` is a B-UBP filter in
every Banach space universe. -/
theorem isBUBPFilter_atTop (𝕜 : Type u) [NontriviallyNormedField 𝕜] :
    IsBUBPFilter.{u, v} 𝕜 Filter.atTop := by
  refine ⟨Filter.isFree_atTop, fun X _ _ _ xStar hx ↦ ?_⟩
  have hpt : ∀ x : X, ∃ C : ℝ, ∀ n : ℕ, ‖xStar n x‖ ≤ C := by
    intro x
    obtain ⟨C, _, hC⟩ := hx x
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hC
    let S : Finset ℝ := (Finset.range (N + 1)).image (fun k : ℕ ↦ ‖xStar k x‖)
    have hSne : S.Nonempty := ⟨‖xStar 0 x‖, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
    refine ⟨max C (S.sup' hSne id) + 1, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have hlt : ‖xStar n x‖ < C := hN n hn
      linarith [le_max_left C (S.sup' hSne id)]
    · have hmem : ‖xStar n x‖ ∈ S :=
        Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
      have hle : ‖xStar n x‖ ≤ S.sup' hSne id := Finset.le_sup' id hmem
      linarith [le_max_right C (S.sup' hSne id)]
  obtain ⟨M, hM⟩ := banach_steinhaus hpt
  have hpos : 0 < max M 0 + 1 := add_pos_of_nonneg_of_pos (le_max_right M 0) one_pos
  refine ⟨max M 0 + 1, hpos, Filter.Eventually.of_forall fun n ↦ ?_⟩
  exact lt_of_le_of_lt (hM n) (lt_of_le_of_lt (le_max_left M 0) (lt_add_one _))

/-- The Fréchet filter `Filter.atTop` on `ℕ` is a stationary B-UBP filter in every Banach space
universe. -/
theorem isStationaryBUBPFilter_atTop (𝕜 : Type u) [NontriviallyNormedField 𝕜] :
    IsStationaryBUBPFilter.{u, v} 𝕜 Filter.atTop :=
  (isBUBPFilter_atTop 𝕜).isStationaryBUBPFilter

end BUBPFilters

/-! ### Bounded completeness over filters on `ℕ` and permanence properties -/

/-- A topological additive group `X` with `𝕜`-scalar action is *boundedly complete over a filter `F`
on `ℕ`* (`IsBoundedlyCompleteOver 𝕜 F X`) if every von Neumann `𝕜`-bounded Cauchy sequence over `F`
in `X` converges along `F` to a limit in `X`. -/
def IsBoundedlyCompleteOver (𝕜 : Type*) (F : Filter ℕ) (X : Type*) [SeminormedRing 𝕜]
    [AddCommGroup X] [TopologicalSpace X] [SMul 𝕜 X] : Prop :=
  ∀ x : ℕ → X, Bornology.IsVonNBounded 𝕜 (Set.range x) → IsFilterCauchySeq F x →
    ∃ y : X, Filter.Tendsto x F (𝓝 y)

/-- Definitional unfolding of `IsBoundedlyCompleteOver`. -/
lemma isBoundedlyCompleteOver_def (𝕜 : Type*) (F : Filter ℕ) (X : Type*) [SeminormedRing 𝕜]
    [AddCommGroup X] [TopologicalSpace X] [SMul 𝕜 X] :
    IsBoundedlyCompleteOver 𝕜 F X =
      (∀ x : ℕ → X, Bornology.IsVonNBounded 𝕜 (Set.range x) → IsFilterCauchySeq F x →
        ∃ y : X, Filter.Tendsto x F (𝓝 y)) := rfl

/-- Logical equivalence unfolding `IsBoundedlyCompleteOver`. -/
@[grind =]
lemma isBoundedlyCompleteOver_iff {𝕜 : Type*} {F : Filter ℕ} {X : Type*} [SeminormedRing 𝕜]
    [AddCommGroup X] [TopologicalSpace X] [SMul 𝕜 X] :
    IsBoundedlyCompleteOver 𝕜 F X ↔
      ∀ x : ℕ → X, Bornology.IsVonNBounded 𝕜 (Set.range x) → IsFilterCauchySeq F x →
        ∃ y : X, Filter.Tendsto x F (𝓝 y) := Iff.rfl

/-- Bounded sequential completeness of `X` over `𝕜`, defined as bounded completeness over the
Fréchet filter `Filter.atTop` on `ℕ`. -/
def IsBoundedlySeqComplete (𝕜 : Type*) (X : Type*) [SeminormedRing 𝕜] [AddCommGroup X]
    [TopologicalSpace X] [SMul 𝕜 X] : Prop :=
  IsBoundedlyCompleteOver 𝕜 Filter.atTop X

/-- Definitional unfolding of `IsBoundedlySeqComplete`. -/
lemma isBoundedlySeqComplete_def (𝕜 : Type*) (X : Type*) [SeminormedRing 𝕜] [AddCommGroup X]
    [TopologicalSpace X] [SMul 𝕜 X] :
    IsBoundedlySeqComplete 𝕜 X = IsBoundedlyCompleteOver 𝕜 Filter.atTop X := rfl

/-- Logical equivalence unfolding `IsBoundedlySeqComplete`. -/
@[simp, grind =]
lemma isBoundedlySeqComplete_iff {𝕜 : Type*} {X : Type*} [SeminormedRing 𝕜] [AddCommGroup X]
    [TopologicalSpace X] [SMul 𝕜 X] :
    IsBoundedlySeqComplete 𝕜 X ↔ IsBoundedlyCompleteOver 𝕜 Filter.atTop X := Iff.rfl

/-- Bounded countable completeness of `X` over `𝕜`: bounded completeness over every filter `F` on
`ℕ`. -/
def IsBoundedlyCountablyComplete (𝕜 : Type*) (X : Type*) [SeminormedRing 𝕜] [AddCommGroup X]
    [TopologicalSpace X] [SMul 𝕜 X] : Prop :=
  ∀ F : Filter ℕ, IsBoundedlyCompleteOver 𝕜 F X

/-- Definitional unfolding of `IsBoundedlyCountablyComplete`. -/
lemma isBoundedlyCountablyComplete_def (𝕜 : Type*) (X : Type*) [SeminormedRing 𝕜] [AddCommGroup X]
    [TopologicalSpace X] [SMul 𝕜 X] :
    IsBoundedlyCountablyComplete 𝕜 X = ∀ F : Filter ℕ, IsBoundedlyCompleteOver 𝕜 F X := rfl

/-- Logical equivalence unfolding `IsBoundedlyCountablyComplete`. -/
@[grind =]
lemma isBoundedlyCountablyComplete_iff {𝕜 : Type*} {X : Type*} [SeminormedRing 𝕜] [AddCommGroup X]
    [TopologicalSpace X] [SMul 𝕜 X] :
    IsBoundedlyCountablyComplete 𝕜 X ↔ ∀ F : Filter ℕ, IsBoundedlyCompleteOver 𝕜 F X := Iff.rfl

/-- Every space complete over `F` is boundedly complete over `F`. -/
theorem IsCompleteOver.isBoundedlyCompleteOver (𝕜 : Type*) [SeminormedRing 𝕜] {F : Filter ℕ}
    {X : Type*} [AddCommGroup X] [TopologicalSpace X] [SMul 𝕜 X] (hX : IsCompleteOver F X) :
    IsBoundedlyCompleteOver 𝕜 F X :=
  fun x _ hx ↦ hX x hx

/-- Every sequentially complete space is boundedly sequentially complete. -/
theorem IsSeqCompleteTVS.isBoundedlySeqComplete (𝕜 : Type*) [SeminormedRing 𝕜] {X : Type*}
    [AddCommGroup X] [TopologicalSpace X] [SMul 𝕜 X] (hX : IsSeqCompleteTVS X) :
    IsBoundedlySeqComplete 𝕜 X :=
  IsCompleteOver.isBoundedlyCompleteOver 𝕜 hX

/-- Every boundedly countably complete space is boundedly sequentially complete. -/
theorem IsBoundedlyCountablyComplete.isBoundedlySeqComplete {𝕜 X : Type*} [SeminormedRing 𝕜]
    [AddCommGroup X] [TopologicalSpace X] [SMul 𝕜 X] (hX : IsBoundedlyCountablyComplete 𝕜 X) :
    IsBoundedlySeqComplete 𝕜 X :=
  hX Filter.atTop

/-- Cluster-point criterion for bounded completeness over a filter: `X` is boundedly complete over
`F` if and only if every bounded `F`-Cauchy sequence in `X` admits a cluster point along `F`. -/
theorem isBoundedlyCompleteOver_iff_forall_clusterPt {𝕜 X : Type*} [SeminormedRing 𝕜]
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [SMul 𝕜 X] {F : Filter ℕ} :
    IsBoundedlyCompleteOver 𝕜 F X ↔
      ∀ x : ℕ → X, Bornology.IsVonNBounded 𝕜 (Set.range x) → IsFilterCauchySeq F x →
        ∃ y : X, MapClusterPt y F x := by
  refine ⟨fun h x hbdd hx ↦ ?_, fun h x hbdd hx ↦ ?_⟩
  · have : F.NeBot := hx.neBot
    exact let ⟨y, hy⟩ := h x hbdd hx; ⟨y, hy.mapClusterPt⟩
  · exact let ⟨y, hy⟩ := h x hbdd hx; ⟨y, tendsto_of_isTVSCauchy_of_clusterPt hx hy⟩

/-- Downward filter-refinement permanence of bounded completeness over filters: if `F₂` is a proper
filter on `ℕ` refining `F₁` (`F₂ ≤ F₁`, meaning `F₁.sets ⊆ F₂.sets` as set families) and `X` is
boundedly complete over `F₂`, then `X` is boundedly complete over `F₁`. -/
theorem IsBoundedlyCompleteOver.of_le {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [SMul 𝕜 X] {F₁ F₂ : Filter ℕ} [F₂.NeBot]
    (h : F₂ ≤ F₁) (hX : IsBoundedlyCompleteOver 𝕜 F₂ X) : IsBoundedlyCompleteOver 𝕜 F₁ X := by
  rw [isBoundedlyCompleteOver_iff_forall_clusterPt]
  intro x hbdd hx
  obtain ⟨y, hy⟩ := hX x hbdd (hx.mono h)
  exact ⟨y, hy.mapClusterPt.mono (Filter.map_mono h)⟩

/-- Bounded countable completeness is equivalent to bounded completeness over every free filter on
`ℕ`. -/
theorem isBoundedlyCountablyComplete_iff_forall_isFree {𝕜 X : Type*} [SeminormedRing 𝕜]
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [SMul 𝕜 X] :
    IsBoundedlyCountablyComplete 𝕜 X ↔
      ∀ F : Filter ℕ, F.IsFree → IsBoundedlyCompleteOver 𝕜 F X := by
  refine ⟨fun h F _ ↦ h F, fun h F ↦ ?_⟩
  by_cases hne : F.NeBot
  · obtain ⟨U, hUF⟩ := Ultrafilter.exists_le F
    rcases U.le_cofinite_or_eq_pure with hfree | ⟨n₀, rfl⟩
    · have hUfree : (U : Filter ℕ).IsFree := ⟨U.neBot, hfree⟩
      exact (h (U : Filter ℕ) hUfree).of_le hUF
    · have hpure : IsBoundedlyCompleteOver 𝕜 (pure n₀) X :=
        (isCompleteOver_pure X n₀).isBoundedlyCompleteOver 𝕜
      exact hpure.of_le hUF
  · intro x _ hx
    exact (hne hx.neBot).elim

/-- In a normed space over a nontrivially normed field `𝕜`, bounded completeness over `F` is
equivalent to convergence of all norm-bounded (`Bornology.IsBounded`) `F`-Cauchy sequences. -/
theorem isBoundedlyCompleteOver_normed_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {F : Filter ℕ} :
    IsBoundedlyCompleteOver 𝕜 F X ↔
      ∀ x : ℕ → X, Bornology.IsBounded (Set.range x) → IsFilterCauchySeq F x →
        ∃ y : X, Filter.Tendsto x F (𝓝 y) :=
  forall_congr' fun _ ↦ imp_congr_left (NormedSpace.isVonNBounded_iff 𝕜)

/-- Over `[RCLike 𝕜]`, von Neumann boundedness over `𝕜` coincides with von Neumann boundedness over
`ℝ` in any topological `𝕜`-vector space. -/
theorem isVonNBounded_rclike_iff_real (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [ContinuousSMul 𝕜 X]
    {s : Set X} :
    Bornology.IsVonNBounded 𝕜 s ↔ Bornology.IsVonNBounded ℝ s :=
  ⟨fun h ↦ h.restrict_scalars ℝ, fun h ↦ h.extend_scalars 𝕜⟩

/-- Over `[RCLike 𝕜]`, bounded completeness over `F` with respect to `𝕜` coincides with bounded
completeness over `F` with respect to `ℝ`. -/
theorem isBoundedlyCompleteOver_rclike_iff_real (𝕜 : Type*) [RCLike 𝕜] {F : Filter ℕ} {X : Type*}
    [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [ContinuousSMul 𝕜 X] :
    IsBoundedlyCompleteOver 𝕜 F X ↔ IsBoundedlyCompleteOver ℝ F X :=
  forall_congr' fun _ ↦ imp_congr_left (isVonNBounded_rclike_iff_real 𝕜)

/-! ### Weak-star bounded countable completeness and B-UBP filter completeness -/

/-- Evaluation at `y : Y` as a continuous linear map `WeakDual 𝕜 Y →L[𝕜] 𝕜`. -/
private noncomputable def weakDualEvalCLM {𝕜 Y : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid Y] [Module 𝕜 Y]
    [TopologicalSpace Y] (y : Y) : WeakDual 𝕜 Y →L[𝕜] 𝕜 :=
  WeakBilin.eval (topDualPairing 𝕜 Y) y

@[simp]
private lemma weakDualEvalCLM_apply {𝕜 Y : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid Y] [Module 𝕜 Y]
    [TopologicalSpace Y] (y : Y) (f : WeakDual 𝕜 Y) :
    weakDualEvalCLM y f = f y := rfl

/-- The canonical map `StrongDual 𝕜 Y → WeakDual 𝕜 Y` is a continuous linear map (the weak-star
topology is coarser than the operator-norm topology). -/
noncomputable def toWeakDualCLM (𝕜 Y : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] : StrongDual 𝕜 Y →L[𝕜] WeakDual 𝕜 Y where
  toLinearMap := (StrongDual.toWeakDual (𝕜 := 𝕜) (E := Y)).toLinearMap
  cont := WeakDual.continuous_of_continuous_eval fun y ↦ continuous_eval_const y

@[simp]
lemma toWeakDualCLM_apply {𝕜 Y : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] (f : StrongDual 𝕜 Y) :
    toWeakDualCLM 𝕜 Y f = StrongDual.toWeakDual f := rfl

/-- On the weak-star dual `WeakDual 𝕜 Y` of a Banach space `Y` over a nontrivially normed field `𝕜`,
von Neumann `𝕜`-boundedness coincides with operator-norm boundedness in `StrongDual 𝕜 Y`. -/
theorem isBounded_toStrongDual_iff_isVonNBounded {𝕜 Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] {s : Set (WeakDual 𝕜 Y)} :
    Bornology.IsBounded (WeakDual.toStrongDual '' s) ↔ Bornology.IsVonNBounded 𝕜 s := by
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · have hv : Bornology.IsVonNBounded 𝕜 (WeakDual.toStrongDual '' s) :=
      (NormedSpace.isVonNBounded_iff 𝕜).mpr hs
    have himg : toWeakDualCLM 𝕜 Y '' (WeakDual.toStrongDual '' s) = s := by
      ext f
      simp only [Set.mem_image, toWeakDualCLM_apply]
      refine ⟨?_, fun hf ↦ ⟨WeakDual.toStrongDual f, ⟨f, hf, rfl⟩,
        WeakDual.toWeakDual_toStrongDual f⟩⟩
      rintro ⟨g, ⟨h, hmem, rfl⟩, hgf⟩
      rw [← hgf, WeakDual.toWeakDual_toStrongDual]
      exact hmem
    exact himg ▸ hv.image (toWeakDualCLM 𝕜 Y)
  · rw [isBounded_iff_forall_norm_le]
    let g : s → Y →L[𝕜] 𝕜 := fun f ↦ WeakDual.toStrongDual f.1
    have hpt : ∀ y : Y, ∃ C : ℝ, ∀ f : s, ‖g f y‖ ≤ C := by
      intro y
      have hy : Bornology.IsVonNBounded 𝕜 (weakDualEvalCLM y '' s) :=
        hs.image (weakDualEvalCLM y)
      obtain ⟨C, hC⟩ := (NormedSpace.isVonNBounded_iff' 𝕜).mp hy
      exact ⟨C, fun f ↦ hC (f.1 y) ⟨f.1, f.2, rfl⟩⟩
    obtain ⟨C, hC⟩ := banach_steinhaus hpt
    refine ⟨C, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact hC ⟨f, hf⟩

/-- Every von Neumann bounded sequence in `WeakDual 𝕜 Y` (for a Banach space `Y`) is uniformly
bounded in operator norm. -/
theorem exists_norm_toStrongDual_le_of_isVonNBounded {𝕜 Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] {xStar : ℕ → WeakDual 𝕜 Y}
    (hbdd : Bornology.IsVonNBounded 𝕜 (Set.range xStar)) :
    ∃ C ≥ 0, ∀ n : ℕ, ‖WeakDual.toStrongDual (xStar n)‖ ≤ C := by
  have hb : Bornology.IsBounded (WeakDual.toStrongDual '' Set.range xStar) :=
    isBounded_toStrongDual_iff_isVonNBounded.mpr hbdd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨max C 0, le_max_right C 0, fun n ↦ ?_⟩
  exact (hC _ ⟨xStar n, Set.mem_range_self n, rfl⟩).trans (le_max_left C 0)

/-- If `xStar : ℕ → WeakDual 𝕜 Y` is Cauchy over `F` in the weak-star topology, then for every
`y : Y` the scalar evaluation sequence `n ↦ xStar n y` is Cauchy over `F` in `𝕜`. -/
theorem isFilterCauchySeq_eval_of_weakDual {𝕜 Y : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalAddGroup 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] {F : Filter ℕ} {xStar : ℕ → WeakDual 𝕜 Y}
    (hx : IsFilterCauchySeq F xStar) (y : Y) :
    IsFilterCauchySeq F (fun n : ℕ ↦ xStar n y) := by
  have : F.NeBot := hx.neBot
  rw [isFilterCauchySeq_iff_image_sub] at hx ⊢
  intro U hU
  have hpre : (weakDualEvalCLM y) ⁻¹' U ∈ 𝓝 (0 : WeakDual 𝕜 Y) :=
    (weakDualEvalCLM y).continuous.tendsto' 0 0 (map_zero _) hU
  obtain ⟨B, hBF, hBU⟩ := hx _ hpre
  refine ⟨B, hBF, ?_⟩
  rintro _ ⟨_, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
  have hdiff : xStar n - xStar m ∈ (weakDualEvalCLM y) ⁻¹' U :=
    hBU (Set.sub_mem_sub (Set.mem_image_of_mem xStar hn) (Set.mem_image_of_mem xStar hm))
  simpa only [Set.mem_preimage, map_sub, weakDualEvalCLM_apply] using hdiff

/-- Every weak-star `F`-Cauchy sequence in `WeakDual 𝕜 Y` is pointwise `F`-bounded. -/
theorem isPointwiseFilterBounded_of_isFilterCauchySeq_weakDual {𝕜 Y : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {F : Filter ℕ}
    {xStar : ℕ → WeakDual 𝕜 Y} (hx : IsFilterCauchySeq F xStar) :
    IsPointwiseFilterBounded F (fun n : ℕ ↦ WeakDual.toStrongDual (xStar n)) := by
  have : F.NeBot := hx.neBot
  intro y
  have hy : IsFilterCauchySeq F (fun n : ℕ ↦ xStar n y) :=
    isFilterCauchySeq_eval_of_weakDual hx y
  obtain ⟨B, hBF, hBball⟩ :=
    (isFilterCauchySeq_iff_image_sub.mp hy) (Metric.ball (0 : 𝕜) 1)
      (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨n₀, hn₀⟩ := Filter.nonempty_of_mem hBF
  refine ⟨‖xStar n₀ y‖ + 1, by positivity, Filter.mem_of_superset hBF fun n hn ↦ ?_⟩
  rw [Set.mem_ofPred_eq, WeakDual.toStrongDual_apply]
  have hmem : xStar n y - xStar n₀ y ∈ Metric.ball (0 : 𝕜) 1 :=
    hBball (Set.sub_mem_sub (Set.mem_image_of_mem _ hn) (Set.mem_image_of_mem _ hn₀))
  rw [Metric.mem_ball, dist_zero_right] at hmem
  calc ‖xStar n y‖ = ‖(xStar n y - xStar n₀ y) + xStar n₀ y‖ := by rw [sub_add_cancel]
    _ ≤ ‖xStar n y - xStar n₀ y‖ + ‖xStar n₀ y‖ := norm_add_le _ _
    _ < 1 + ‖xStar n₀ y‖ := add_lt_add_of_lt_of_le hmem le_rfl
    _ = ‖xStar n₀ y‖ + 1 := add_comm _ _

/-- For any Banach space `Y` over a complete nontrivially normed field `𝕜` (in particular over
`ℝ` or `ℂ` via `[RCLike 𝕜]`), the dual space `WeakDual 𝕜 Y` equipped with the weak-star topology
`σ(Y^*, Y)` is boundedly countably complete. -/
theorem isBoundedlyCountablyComplete_weakDual_of_completeField {𝕜 Y : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] :
    IsBoundedlyCountablyComplete 𝕜 (WeakDual 𝕜 Y) := by
  intro F xStar hbdd hx
  have hF : F.NeBot := hx.neBot
  obtain ⟨C, _, hC⟩ := exists_norm_toStrongDual_le_of_isVonNBounded hbdd
  have hconv : ∀ y : Y, ∃ val : 𝕜, Filter.Tendsto (fun n : ℕ ↦ xStar n y) F (𝓝 val) := by
    intro y
    exact (isTVSComplete_iff_completeSpace_of_isUniformAddGroup.mpr ‹CompleteSpace 𝕜›)
      (Filter.map (fun n : ℕ ↦ xStar n y) F) (isFilterCauchySeq_eval_of_weakDual hx y)
  choose f hf using hconv
  have hf_add : ∀ y₁ y₂ : Y, f (y₁ + y₂) = f y₁ + f y₂ := by
    intro y₁ y₂
    have hsum : Filter.Tendsto (fun n : ℕ ↦ xStar n (y₁ + y₂)) F (𝓝 (f y₁ + f y₂)) := by
      simpa only [map_add] using (hf y₁).add (hf y₂)
    exact tendsto_nhds_unique (hf (y₁ + y₂)) hsum
  have hf_smul : ∀ (a : 𝕜) (y : Y), f (a • y) = a • f y := by
    intro a y
    have hsm : Filter.Tendsto (fun n : ℕ ↦ xStar n (a • y)) F (𝓝 (a • f y)) := by
      simpa only [map_smul] using (hf y).const_smul a
    exact tendsto_nhds_unique (hf (a • y)) hsm
  let fLin : Y →ₗ[𝕜] 𝕜 :=
    { toFun := f
      map_add' := hf_add
      map_smul' := hf_smul }
  have hf_bound : ∀ y : Y, ‖fLin y‖ ≤ C * ‖y‖ := by
    intro y
    refine le_of_tendsto (hf y).norm (Filter.Eventually.of_forall fun n ↦ ?_)
    calc ‖xStar n y‖ = ‖WeakDual.toStrongDual (xStar n) y‖ := rfl
      _ ≤ ‖WeakDual.toStrongDual (xStar n)‖ * ‖y‖ := (WeakDual.toStrongDual (xStar n)).le_opNorm y
      _ ≤ C * ‖y‖ := mul_le_mul_of_nonneg_right (hC n) (norm_nonneg y)
  let fStrong : StrongDual 𝕜 Y := fLin.mkContinuous C hf_bound
  refine ⟨StrongDual.toWeakDual fStrong, ?_⟩
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  intro y
  exact hf y

/-- For any Banach space `Y` over `𝕜` (`[RCLike 𝕜]`, i.e., `𝕜 = ℝ` or `𝕜 = ℂ`), the weak-star dual
`(Y^*, σ(Y^*, Y))` (`WeakDual 𝕜 Y`) is boundedly countably complete. -/
theorem isBoundedlyCountablyComplete_weakDual {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [CompleteSpace Y] :
    IsBoundedlyCountablyComplete 𝕜 (WeakDual 𝕜 Y) :=
  isBoundedlyCountablyComplete_weakDual_of_completeField

section WeakDualBUBP

universe u v

/-- Let `Y` be a Banach space over a complete nontrivially normed field `𝕜`, and let `F` be a
stationary B-UBP filter on `ℕ`. Then `WeakDual 𝕜 Y` is complete over `F`. -/
theorem isCompleteOver_weakDual_of_isStationaryBUBPFilter_of_completeField {𝕜 : Type u}
    {Y : Type v} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [CompleteSpace Y] {F : Filter ℕ}
    (hF : IsStationaryBUBPFilter.{u, v} 𝕜 F) :
    IsCompleteOver F (WeakDual 𝕜 Y) := by
  intro xStar hx
  have hpt : IsPointwiseFilterBounded F (fun n : ℕ ↦ WeakDual.toStrongDual (xStar n)) :=
    isPointwiseFilterBounded_of_isFilterCauchySeq_weakDual hx
  obtain ⟨C, _, hstat⟩ := hF.2 Y (fun n : ℕ ↦ WeakDual.toStrongDual (xStar n)) hpt
  let A : Set ℕ := {n : ℕ | ‖WeakDual.toStrongDual (xStar n)‖ < C}
  have hA_pos : F.IsPositiveSet A := isStationary_iff_isPositiveSet.mp hstat
  have hA_inf : A.Infinite := hF.1.isPositiveSet_infinite hA_pos
  have hFA_neBot : (F ⊓ Filter.principal A).NeBot := hA_pos.neBot_inf_principal
  let g : ℕ → ℕ := Nat.nth (· ∈ A)
  have hg_range : Set.range g = A := Nat.range_nth_of_infinite hA_inf
  have hg_mem : ∀ k : ℕ, g k ∈ A := Nat.nth_mem_of_infinite hA_inf
  let Fg : Filter ℕ := Filter.comap g (F ⊓ Filter.principal A)
  have hmap_Fg : Filter.map g Fg = F ⊓ Filter.principal A := by
    apply Filter.map_comap_of_mem
    rw [hg_range]
    exact Filter.mem_inf_of_right (Filter.mem_principal_self A)
  have hFg_neBot : Fg.NeBot := by
    rw [← Filter.map_neBot_iff g, hmap_Fg]
    exact hFA_neBot
  let yStar : ℕ → WeakDual 𝕜 Y := xStar ∘ g
  have hy_bdd : Bornology.IsVonNBounded 𝕜 (Set.range yStar) := by
    refine isBounded_toStrongDual_iff_isVonNBounded.mp ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (hg_mem k).le
  have hy_cauchy : IsFilterCauchySeq Fg yStar := by
    rw [isFilterCauchySeq_iff, ← Filter.map_map, hmap_Fg]
    exact hx.mono inf_le_left
  obtain ⟨f, hf⟩ :=
    isBoundedlyCountablyComplete_weakDual_of_completeField Fg yStar hy_bdd hy_cauchy
  have hFA_tendsto : Filter.Tendsto xStar (F ⊓ Filter.principal A) (𝓝 f) := by
    rw [← hmap_Fg, Filter.tendsto_map'_iff]
    exact hf
  have hcl : MapClusterPt f F xStar :=
    hFA_tendsto.mapClusterPt.mono (Filter.map_mono inf_le_left)
  exact ⟨f, tendsto_of_isTVSCauchy_of_clusterPt hx hcl⟩

/-- Let `Y` be a Banach space over `𝕜` (`[RCLike 𝕜]`), and let `F` be a stationary B-UBP filter on
`ℕ`. Then `(Y^*, σ(Y^*, Y))` (`WeakDual 𝕜 Y`) is complete over `F`. -/
theorem isCompleteOver_weakDual_of_isStationaryBUBPFilter {𝕜 : Type u} {Y : Type v} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] {F : Filter ℕ}
    (hF : IsStationaryBUBPFilter.{u, v} 𝕜 F) :
    IsCompleteOver F (WeakDual 𝕜 Y) :=
  isCompleteOver_weakDual_of_isStationaryBUBPFilter_of_completeField hF

/-- Let `Y` be a Banach space over `𝕜` (`[RCLike 𝕜]`), and let `F` be a B-UBP filter on `ℕ`. Then
`WeakDual 𝕜 Y` is complete over `F`. -/
theorem isCompleteOver_weakDual_of_isBUBPFilter {𝕜 : Type u} {Y : Type v} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] {F : Filter ℕ}
    (hF : IsBUBPFilter.{u, v} 𝕜 F) :
    IsCompleteOver F (WeakDual 𝕜 Y) :=
  isCompleteOver_weakDual_of_isStationaryBUBPFilter hF.isStationaryBUBPFilter

/-- For every Banach space `Y` over `𝕜` (`[RCLike 𝕜]`), the B-UBP property of `Filter.atTop`
recovers sequential completeness of the weak-star dual `WeakDual 𝕜 Y`. -/
theorem isSeqCompleteTVS_weakDual_of_atTop_bubp {𝕜 : Type u} {Y : Type v} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] :
    IsSeqCompleteTVS (WeakDual 𝕜 Y) :=
  isCompleteOver_weakDual_of_isBUBPFilter (isBUBPFilter_atTop 𝕜)

end WeakDualBUBP

/-! ### Cesàro averages and bounded statistical / modulus-statistical completeness in LCS -/

/-- The one-based Cesàro average sequence `y_n = \frac{1}{n} \sum_{k=1}^n x_k` for `n ≥ 1` (with
`y_0 = x_0` at `n = 0` so that every term belongs to the convex hull of `Set.range x`). -/
noncomputable def cesaroAvg {X : Type*} [AddCommMonoid X] [Module ℝ X] (x : ℕ → X) (n : ℕ) : X :=
  if n = 0 then x 0 else (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, x k

/-- Definitional unfolding of `cesaroAvg`. -/
lemma cesaroAvg_def {X : Type*} [AddCommMonoid X] [Module ℝ X] (x : ℕ → X) (n : ℕ) :
    cesaroAvg x n = if n = 0 then x 0 else (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, x k := rfl

/-- Value of `cesaroAvg x` at `n = 0`. -/
@[simp, grind =]
lemma cesaroAvg_zero {X : Type*} [AddCommMonoid X] [Module ℝ X] (x : ℕ → X) :
    cesaroAvg x 0 = x 0 := by
  simp [cesaroAvg]

/-- Value of `cesaroAvg x` for `n ≠ 0`: `(n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, x k`. -/
@[simp, grind =]
lemma cesaroAvg_of_ne_zero {X : Type*} [AddCommMonoid X] [Module ℝ X] (x : ℕ → X) {n : ℕ}
    (hn : n ≠ 0) :
    cesaroAvg x n = (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, x k := by
  rw [cesaroAvg, ite_eq_right_iff.mpr fun h ↦ (hn h).elim]

/-- Value of `cesaroAvg x` for `1 ≤ n`: `(n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, x k`. -/
lemma cesaroAvg_of_pos {X : Type*} [AddCommMonoid X] [Module ℝ X] (x : ℕ → X) {n : ℕ}
    (hn : 0 < n) :
    cesaroAvg x n = (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, x k :=
  cesaroAvg_of_ne_zero x hn.ne'

/-- The zero-based Cesàro average sequence `y_n = \frac{1}{n + 1} \sum_{k=0}^n x_k`. -/
noncomputable def cesaroAvgZero {X : Type*} [AddCommMonoid X] [Module ℝ X] (x : ℕ → X)
    (n : ℕ) : X :=
  ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (n + 1), x k

/-- Definitional unfolding of `cesaroAvgZero`. -/
@[simp, grind =]
lemma cesaroAvgZero_apply {X : Type*} [AddCommMonoid X] [Module ℝ X] (x : ℕ → X) (n : ℕ) :
    cesaroAvgZero x n = ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (n + 1), x k := rfl

/-- Zero-based and one-based Cesàro averages are linked via `cesaroAvg (fun k ↦ x (k - 1)) (n + 1)
= cesaroAvgZero x n`. -/
lemma cesaroAvg_shift_succ {X : Type*} [AddCommMonoid X] [Module ℝ X] (x : ℕ → X) (n : ℕ) :
    cesaroAvg (fun k : ℕ ↦ x (k - 1)) (n + 1) = cesaroAvgZero x n := by
  rw [cesaroAvg_of_ne_zero _ (Nat.succ_ne_zero n), cesaroAvgZero_apply]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
  · intro k _
    rfl

/-- Every term of `cesaroAvg x` lies in `convexHull ℝ (Set.range x)`. -/
lemma cesaroAvg_mem_convexHull_range {X : Type*} [AddCommGroup X] [Module ℝ X] (x : ℕ → X)
    (n : ℕ) :
    cesaroAvg x n ∈ convexHull ℝ (Set.range x) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [cesaroAvg_zero]
    exact subset_convexHull ℝ (Set.range x) (Set.mem_range_self 0)
  · rw [cesaroAvg_of_ne_zero x hn]
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcard : (Finset.Icc 1 n).card = n := by
      rw [Nat.card_Icc]
      omega
    have hsum : ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) = n := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    have hmem : (Finset.Icc 1 n).centerMass (fun _ ↦ (1 : ℝ)) x ∈ convexHull ℝ (Set.range x) :=
      (Finset.Icc 1 n).centerMass_mem_convexHull (fun _ _ ↦ zero_le_one)
        (by rw [hsum]; exact hn_pos) (fun k _ ↦ Set.mem_range_self k)
    simpa only [Finset.centerMass, hsum, one_smul] using hmem

/-- Every term of `cesaroAvgZero x` lies in `convexHull ℝ (Set.range x)`. -/
lemma cesaroAvgZero_mem_convexHull_range {X : Type*} [AddCommGroup X] [Module ℝ X] (x : ℕ → X)
    (n : ℕ) :
    cesaroAvgZero x n ∈ convexHull ℝ (Set.range x) := by
  rw [cesaroAvgZero_apply]
  have hn_pos : 0 < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hsum : ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hmem : (Finset.range (n + 1)).centerMass (fun _ ↦ (1 : ℝ)) x ∈
      convexHull ℝ (Set.range x) :=
    (Finset.range (n + 1)).centerMass_mem_convexHull (fun _ _ ↦ zero_le_one)
      (by rw [hsum]; exact hn_pos) (fun k _ ↦ Set.mem_range_self k)
  simpa only [Finset.centerMass, hsum, one_smul] using hmem

/-- Subadditivity of a seminorm over a finite sum. -/
private lemma seminorm_sum_le {ι X : Type*} [AddCommGroup X] [Module ℝ X] (p : Seminorm ℝ X)
    (s : Finset ι) (f : ι → X) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) :=
  Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) s f

/-- In a locally convex topological vector space, every zero neighborhood contains the open unit
ball `{z : X | p z < 1}` of a continuous `ℝ`-seminorm `p : Seminorm ℝ X`. -/
private lemma exists_continuous_seminorm_ball_subset {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [Module ℝ X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {V : Set X} (hV : V ∈ 𝓝 (0 : X)) :
    ∃ p : Seminorm ℝ X, Continuous p ∧ {z : X | p z < 1} ⊆ V ∧ {z : X | p z < 1} ∈ 𝓝 (0 : X) := by
  obtain ⟨U, ⟨hU0, hUopen, hUabs⟩, hUV⟩ := (nhds_hasBasis_absConvex_open ℝ X).mem_iff.mp hV
  have hUnhds : U ∈ 𝓝 (0 : X) := hUopen.mem_nhds hU0
  have hUabs' : Absorbent ℝ U := absorbent_nhds_zero hUnhds
  let p : Seminorm ℝ X := gaugeSeminorm hUabs.1 hUabs.2 hUabs'
  have hp_cont : Continuous p := continuous_gauge hUabs.2 hUnhds
  have hball : {z : X | p z < 1} = U := by
    rw [← Seminorm.ball_zero_eq, gaugeSeminorm_ball_one hUopen]
  exact ⟨p, hp_cont, hball.symm ▸ hUV, hball.symm ▸ hUnhds⟩

/-- Every continuous `ℝ`-seminorm `p` is bounded on any `ℝ`-von Neumann bounded set `s` by a
strictly positive constant `C ≥ 1`. -/
private lemma exists_ge_one_seminorm_le_of_isVonNBounded {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [Module ℝ X] {s : Set X} (hs : Bornology.IsVonNBounded ℝ s)
    (p : Seminorm ℝ X) (hp : Continuous p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ s, p z ≤ C := by
  have hball : p.ball 0 1 ∈ 𝓝 (0 : X) := Seminorm.ball_mem_nhds hp one_pos
  obtain ⟨r, hr_pos, hr⟩ := (hs hball).exists_pos
  refine ⟨max r 1, le_max_right r 1, fun z hz ↦ ?_⟩
  have hc_pos : 0 < max r 1 := zero_lt_one.trans_le (le_max_right r 1)
  have hmem : z ∈ max r 1 • p.ball 0 1 :=
    hr (max r 1) (by rw [Real.norm_of_nonneg hc_pos.le]; exact le_max_left r 1) hz
  rw [Seminorm.smul_ball_zero hc_pos.ne', mul_one, p.mem_ball_zero,
    Real.norm_of_nonneg hc_pos.le] at hmem
  exact hmem.le

/-- Core quantitative identity and seminorm estimate for one-based Cesàro averages on a subset
`A ⊆ ℕ`: if `p (x k) ≤ C` for all `k` (`C ≥ 1`), `p (x k - x j) < 1 / 2` on `A`, and the complement
counts in `{1, ..., n}` and `{1, ..., m}` are `< n / (8 * C)` and `< m / (8 * C)`, then
`p (cesaroAvg x n - cesaroAvg x m) < 1` and, for `n ∈ A`, `p (x n - cesaroAvg x n) < 3 / 4`. -/
private lemma cesaroAvg_seminorm_estimates {X : Type*} [AddCommGroup X] [Module ℝ X]
    (p : Seminorm ℝ X) (x : ℕ → X) {C : ℝ} (hC1 : 1 ≤ C) (hCx : ∀ k : ℕ, p (x k) ≤ C)
    {A : Set ℕ} (hA_diff : ∀ k ∈ A, ∀ j ∈ A, p (x k - x j) < 1 / 2) :
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m →
      (Dynamics.prefixCardIcc Aᶜ n : ℝ) / (n : ℝ) < 1 / (8 * C) →
      (Dynamics.prefixCardIcc Aᶜ m : ℝ) / (m : ℝ) < 1 / (8 * C) →
      p (cesaroAvg x n - cesaroAvg x m) < 1) ∧
    (∀ {n : ℕ}, 1 ≤ n → n ∈ A →
      (Dynamics.prefixCardIcc Aᶜ n : ℝ) / (n : ℝ) < 1 / (8 * C) →
      p (x n - cesaroAvg x n) < 3 / 4) := by
  classical
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  let An (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (· ∈ A)
  let Acn (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (· ∈ Aᶜ)
  have hpart : ∀ n : ℕ, 1 ≤ n →
      An n ∪ Acn n = Finset.Icc 1 n ∧ Disjoint (An n) (Acn n) ∧
      (An n).card + (Acn n).card = n ∧ (Acn n).card = Dynamics.prefixCardIcc Aᶜ n := by
    intro n hn
    have hunion : An n ∪ Acn n = Finset.Icc 1 n := by
      ext k
      simp only [An, Acn, Finset.mem_union, Finset.mem_filter, Set.mem_compl_iff]
      tauto
    have hdisj : Disjoint (An n) (Acn n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [An, Acn, Finset.mem_filter, Set.mem_compl_iff] at hk1 hk2
      exact hk2.2 hk1.2
    have hcard_sum : (An n).card + (Acn n).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]
      omega
    have hcard_c : (Acn n).card = Dynamics.prefixCardIcc Aᶜ n :=
      (Dynamics.prefixCardIcc_eq_card_filter Aᶜ n).symm
    exact ⟨hunion, hdisj, hcard_sum, hcard_c⟩
  have hAn_pos : ∀ {n : ℕ}, 1 ≤ n →
      (Dynamics.prefixCardIcc Aᶜ n : ℝ) / (n : ℝ) < 1 / (8 * C) →
      0 < (An n).card := by
    intro n hn hrat
    obtain ⟨_, _, hsum, hcard_c⟩ := hpart n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have h8C : 1 / (8 * C) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hlt_n : ((Acn n).card : ℝ) < n := by
      rw [hcard_c]
      exact (div_lt_one hn_pos).mp (hrat.trans h8C)
    have hlt_nat : (Acn n).card < n := Nat.cast_lt.mp hlt_n
    omega
  have hdecomp : ∀ {n : ℕ}, 1 ≤ n → 0 < (An n).card →
      cesaroAvg x n - ((An n).card : ℝ)⁻¹ • ∑ k ∈ An n, x k =
        (n : ℝ)⁻¹ • ∑ k ∈ Acn n, x k -
          (((An n).card : ℝ)⁻¹ - (n : ℝ)⁻¹) • ∑ k ∈ An n, x k := by
    intro n hn _
    obtain ⟨hunion, hdisj, _, _⟩ := hpart n hn
    rw [cesaroAvg_of_pos x hn, ← hunion, Finset.sum_union hdisj, smul_add, sub_smul]
    abel
  have herr : ∀ {n : ℕ}, 1 ≤ n →
      (Dynamics.prefixCardIcc Aᶜ n : ℝ) / (n : ℝ) < 1 / (8 * C) →
      p (cesaroAvg x n - ((An n).card : ℝ)⁻¹ • ∑ k ∈ An n, x k) < 1 / 4 := by
    intro n hn hrat
    obtain ⟨_, _, hsum, hcard_c⟩ := hpart n hn
    have hposA : 0 < (An n).card := hAn_pos hn hrat
    have hposA_r : 0 < ((An n).card : ℝ) := Nat.cast_pos.mpr hposA
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [hdecomp hn hposA]
    have hle_An : ((An n).card : ℝ) ≤ n := by exact_mod_cast (by omega : (An n).card ≤ n)
    have hdiff_nonneg : 0 ≤ ((An n).card : ℝ)⁻¹ - (n : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ hposA_r hle_An)
    have hterm1 : p ((n : ℝ)⁻¹ • ∑ k ∈ Acn n, x k) ≤ C * ((Acn n).card : ℝ) / (n : ℝ) := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hsum_le : p (∑ k ∈ Acn n, x k) ≤ ((Acn n).card : ℝ) * C := by
        calc p (∑ k ∈ Acn n, x k) ≤ ∑ k ∈ Acn n, p (x k) := seminorm_sum_le p (Acn n) x
          _ ≤ ∑ _k ∈ Acn n, C := Finset.sum_le_sum fun k _ ↦ hCx k
          _ = ((Acn n).card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
      calc (n : ℝ)⁻¹ * p (∑ k ∈ Acn n, x k)
          ≤ (n : ℝ)⁻¹ * (((Acn n).card : ℝ) * C) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
        _ = C * ((Acn n).card : ℝ) / (n : ℝ) := by ring
    have hterm2 : p ((((An n).card : ℝ)⁻¹ - (n : ℝ)⁻¹) • ∑ k ∈ An n, x k) ≤
        C * ((Acn n).card : ℝ) / (n : ℝ) := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg hdiff_nonneg]
      have hsum_le : p (∑ k ∈ An n, x k) ≤ ((An n).card : ℝ) * C := by
        calc p (∑ k ∈ An n, x k) ≤ ∑ k ∈ An n, p (x k) := seminorm_sum_le p (An n) x
          _ ≤ ∑ _k ∈ An n, C := Finset.sum_le_sum fun k _ ↦ hCx k
          _ = ((An n).card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
      have hsum_cast : ((An n).card : ℝ) + ((Acn n).card : ℝ) = n := by exact_mod_cast hsum
      have hid : (((An n).card : ℝ)⁻¹ - (n : ℝ)⁻¹) * (((An n).card : ℝ) * C) =
          C * ((Acn n).card : ℝ) / (n : ℝ) := by
        have h1 : (n : ℝ) - ((An n).card : ℝ) = ((Acn n).card : ℝ) := by linarith
        field_simp [hposA_r.ne', hn_pos.ne']
        nlinarith [h1]
      calc (((An n).card : ℝ)⁻¹ - (n : ℝ)⁻¹) * p (∑ k ∈ An n, x k)
          ≤ (((An n).card : ℝ)⁻¹ - (n : ℝ)⁻¹) * (((An n).card : ℝ) * C) :=
            mul_le_mul_of_nonneg_left hsum_le hdiff_nonneg
        _ = C * ((Acn n).card : ℝ) / (n : ℝ) := hid
    have hbound_rat : C * ((Acn n).card : ℝ) / (n : ℝ) < 1 / 8 := by
      rw [hcard_c, mul_div_assoc]
      calc C * ((Dynamics.prefixCardIcc Aᶜ n : ℝ) / (n : ℝ))
          < C * (1 / (8 * C)) := mul_lt_mul_of_pos_left hrat hC_pos
        _ = 1 / 8 := by field_simp [hC_pos.ne']
    calc p ((n : ℝ)⁻¹ • ∑ k ∈ Acn n, x k -
            (((An n).card : ℝ)⁻¹ - (n : ℝ)⁻¹) • ∑ k ∈ An n, x k)
        ≤ p ((n : ℝ)⁻¹ • ∑ k ∈ Acn n, x k) +
            p ((((An n).card : ℝ)⁻¹ - (n : ℝ)⁻¹) • ∑ k ∈ An n, x k) := map_sub_le_add p _ _
      _ ≤ C * ((Acn n).card : ℝ) / (n : ℝ) + C * ((Acn n).card : ℝ) / (n : ℝ) :=
            add_le_add hterm1 hterm2
      _ < 1 / 8 + 1 / 8 := add_lt_add hbound_rat hbound_rat
      _ = 1 / 4 := by norm_num
  refine ⟨fun {n m} hn hm hratn hratm ↦ ?_, fun {n} hn hnA hratn ↦ ?_⟩
  · have hposAn : 0 < (An n).card := hAn_pos hn hratn
    have hposAm : 0 < (An m).card := hAn_pos hm hratm
    have hposAn_r : 0 < ((An n).card : ℝ) := Nat.cast_pos.mpr hposAn
    have hposAm_r : 0 < ((An m).card : ℝ) := Nat.cast_pos.mpr hposAm
    let aAvg : ℕ → X := fun r ↦ ((An r).card : ℝ)⁻¹ • ∑ k ∈ An r, x k
    have hmid_eq : aAvg n - aAvg m =
        (((An n).card : ℝ) * ((An m).card : ℝ))⁻¹ •
          ∑ k ∈ An n, ∑ j ∈ An m, (x k - x j) := by
      simp only [aAvg, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [smul_sub, ← Finset.smul_sum, smul_smul, smul_smul]
      have h1 : (((An n).card : ℝ) * ((An m).card : ℝ))⁻¹ * ((An m).card : ℝ) =
          ((An n).card : ℝ)⁻¹ := by field_simp [hposAn_r.ne', hposAm_r.ne']
      have h2 : (((An n).card : ℝ) * ((An m).card : ℝ))⁻¹ * ((An n).card : ℝ) =
          ((An m).card : ℝ)⁻¹ := by field_simp [hposAn_r.ne', hposAm_r.ne']
      rw [h1, h2]
    have hmid_lt : p (aAvg n - aAvg m) < 1 / 2 := by
      rw [hmid_eq, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
      have hprod_pos : 0 < ((An n).card : ℝ) * ((An m).card : ℝ) := mul_pos hposAn_r hposAm_r
      have hdouble_lt : ∑ k ∈ An n, ∑ j ∈ An m, p (x k - x j) <
          (((An n).card : ℝ) * ((An m).card : ℝ)) * (1 / 2) := by
        have hinner : ∀ k ∈ An n, ∑ j ∈ An m, p (x k - x j) < ((An m).card : ℝ) * (1 / 2) := by
          intro k hk
          have hkA : k ∈ A := (Finset.mem_filter.mp hk).2
          calc ∑ j ∈ An m, p (x k - x j)
              < ∑ _j ∈ An m, (1 / 2 : ℝ) :=
                Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hposAm) fun j hj ↦
                  hA_diff k hkA j (Finset.mem_filter.mp hj).2
            _ = ((An m).card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        calc ∑ k ∈ An n, ∑ j ∈ An m, p (x k - x j)
            < ∑ _k ∈ An n, ((An m).card : ℝ) * (1 / 2) :=
              Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hposAn) hinner
          _ = (((An n).card : ℝ) * ((An m).card : ℝ)) * (1 / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      calc (((An n).card : ℝ) * ((An m).card : ℝ))⁻¹ *
            p (∑ k ∈ An n, ∑ j ∈ An m, (x k - x j))
          ≤ (((An n).card : ℝ) * ((An m).card : ℝ))⁻¹ *
              ∑ k ∈ An n, p (∑ j ∈ An m, (x k - x j)) :=
            mul_le_mul_of_nonneg_left (seminorm_sum_le p _ _) (by positivity)
        _ ≤ (((An n).card : ℝ) * ((An m).card : ℝ))⁻¹ *
              ∑ k ∈ An n, ∑ j ∈ An m, p (x k - x j) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k _ ↦ seminorm_sum_le p _ _) (by positivity)
        _ < (((An n).card : ℝ) * ((An m).card : ℝ))⁻¹ *
              ((((An n).card : ℝ) * ((An m).card : ℝ)) * (1 / 2)) :=
            mul_lt_mul_of_pos_left hdouble_lt (inv_pos.mpr hprod_pos)
        _ = 1 / 2 := inv_mul_cancel_left₀ hprod_pos.ne' (1 / 2)
    have hsplit : cesaroAvg x n - cesaroAvg x m =
        (cesaroAvg x n - aAvg n) + (aAvg n - aAvg m) - (cesaroAvg x m - aAvg m) := by abel
    rw [hsplit]
    calc p ((cesaroAvg x n - aAvg n) + (aAvg n - aAvg m) - (cesaroAvg x m - aAvg m))
        ≤ p ((cesaroAvg x n - aAvg n) + (aAvg n - aAvg m)) + p (cesaroAvg x m - aAvg m) :=
          map_sub_le_add p _ _
      _ ≤ p (cesaroAvg x n - aAvg n) + p (aAvg n - aAvg m) + p (cesaroAvg x m - aAvg m) :=
          add_le_add (map_add_le_add p _ _) le_rfl
      _ < 1 / 4 + 1 / 2 + 1 / 4 :=
          add_lt_add (add_lt_add (herr hn hratn) hmid_lt) (herr hm hratm)
      _ = 1 := by norm_num
  · have hposAn : 0 < (An n).card := hAn_pos hn hratn
    have hposAn_r : 0 < ((An n).card : ℝ) := Nat.cast_pos.mpr hposAn
    let aAvg_n : X := ((An n).card : ℝ)⁻¹ • ∑ k ∈ An n, x k
    have hxn_eq : x n - aAvg_n = ((An n).card : ℝ)⁻¹ • ∑ k ∈ An n, (x n - x k) := by
      simp only [aAvg_n, Finset.sum_sub_distrib, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hposAn_r.ne', one_smul]
    have hxn_lt : p (x n - aAvg_n) < 1 / 2 := by
      rw [hxn_eq, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hposAn_r.le)]
      have hsum_lt : ∑ k ∈ An n, p (x n - x k) < ((An n).card : ℝ) * (1 / 2) := by
        calc ∑ k ∈ An n, p (x n - x k)
            < ∑ _k ∈ An n, (1 / 2 : ℝ) :=
              Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hposAn) fun k hk ↦
                hA_diff n hnA k (Finset.mem_filter.mp hk).2
          _ = ((An n).card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      calc ((An n).card : ℝ)⁻¹ * p (∑ k ∈ An n, (x n - x k))
          ≤ ((An n).card : ℝ)⁻¹ * ∑ k ∈ An n, p (x n - x k) :=
            mul_le_mul_of_nonneg_left (seminorm_sum_le p _ _) (inv_nonneg.mpr hposAn_r.le)
        _ < ((An n).card : ℝ)⁻¹ * (((An n).card : ℝ) * (1 / 2)) :=
            mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hposAn_r)
        _ = 1 / 2 := inv_mul_cancel_left₀ hposAn_r.ne' (1 / 2)
    have hsplit : x n - cesaroAvg x n = (x n - aAvg_n) - (cesaroAvg x n - aAvg_n) := by abel
    rw [hsplit]
    calc p ((x n - aAvg_n) - (cesaroAvg x n - aAvg_n))
        ≤ p (x n - aAvg_n) + p (cesaroAvg x n - aAvg_n) := map_sub_le_add p _ _
      _ < 1 / 2 + 1 / 4 := add_lt_add hxn_lt (herr hn hratn)
      _ = 3 / 4 := by norm_num

/-- In a real locally convex topological vector space `X`, if `x : ℕ → X` is von Neumann bounded
and `statisticalFilter`-Cauchy, then its one-based Cesàro average sequence `cesaroAvg x` is von
Neumann bounded and Cauchy (`IsFilterCauchySeq Filter.atTop (cesaroAvg x)`). -/
theorem isVonNBounded_and_cauchy_cesaroAvg_real {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [Module ℝ X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {x : ℕ → X} (hbdd : Bornology.IsVonNBounded ℝ (Set.range x))
    (hx : IsFilterCauchySeq statisticalFilter x) :
    Bornology.IsVonNBounded ℝ (Set.range (cesaroAvg x)) ∧
      IsFilterCauchySeq Filter.atTop (cesaroAvg x) := by
  refine ⟨hbdd.convexHull.subset ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact cesaroAvg_mem_convexHull_range x n
  · rw [isFilterCauchySeq_atTop_iff]
    intro V hV
    obtain ⟨p, hp_cont, hpV, _⟩ := exists_continuous_seminorm_ball_subset hV
    obtain ⟨C, hC1, hC⟩ := exists_ge_one_seminorm_le_of_isVonNBounded hbdd p hp_cont
    have hball_half : p.ball 0 (1 / 2) ∈ 𝓝 (0 : X) := Seminorm.ball_mem_nhds hp_cont (by norm_num)
    obtain ⟨A, hA_stat, hA_diff⟩ :=
      (isFilterCauchySeq_iff_image_sub.mp hx) (p.ball 0 (1 / 2)) hball_half
    have hA_p : ∀ k ∈ A, ∀ j ∈ A, p (x k - x j) < 1 / 2 := by
      intro k hk j hj
      have hmem : x k - x j ∈ p.ball 0 (1 / 2) :=
        hA_diff (Set.sub_mem_sub (Set.mem_image_of_mem x hk) (Set.mem_image_of_mem x hj))
      exact p.mem_ball_zero.mp hmem
    have hAc_zero : Filter.Tendsto
        (fun n : ℕ ↦ (Dynamics.prefixCardIcc Aᶜ n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
      (ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc.mp
        (mem_statisticalFilter_iff.mp hA_stat))
    have hC_pos : 0 < 1 / (8 * C) := by positivity
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hAc_zero.eventually (gt_mem_nhds hC_pos))
    refine ⟨max N₀ 1, fun n hn m hm ↦ hpV ?_⟩
    rw [Set.mem_ofPred_eq]
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
    have hm1 : 1 ≤ m := (le_max_right N₀ 1).trans hm
    have hn0 : N₀ ≤ n := (le_max_left N₀ 1).trans hn
    have hm0 : N₀ ≤ m := (le_max_left N₀ 1).trans hm
    exact (cesaroAvg_seminorm_estimates p x hC1 (fun k ↦ hC (x k) (Set.mem_range_self k))
      hA_p).1 hn1 hm1 (hN₀ n hn0) (hN₀ m hm0)

/-- In a locally convex topological vector space `X` over `𝕜` (`[RCLike 𝕜]`, i.e., `ℝ` or `ℂ`), if
`x : ℕ → X` is `𝕜`-von Neumann bounded and `statisticalFilter`-Cauchy, then `cesaroAvg x` is
`𝕜`-von Neumann bounded and Cauchy (`IsFilterCauchySeq Filter.atTop (cesaroAvg x)`). -/
theorem isVonNBounded_and_cauchy_cesaroAvg {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [Module 𝕜 X] [Module ℝ X]
    [IsScalarTower ℝ 𝕜 X] [ContinuousSMul 𝕜 X] [LocallyConvexSpace ℝ X] {x : ℕ → X}
    (hbdd : Bornology.IsVonNBounded 𝕜 (Set.range x))
    (hx : IsFilterCauchySeq statisticalFilter x) :
    Bornology.IsVonNBounded 𝕜 (Set.range (cesaroAvg x)) ∧
      IsFilterCauchySeq Filter.atTop (cesaroAvg x) := by
  have : ContinuousSMul ℝ X := IsScalarTower.continuousSMul 𝕜
  obtain ⟨hbdd_r, hcauchy⟩ :=
    isVonNBounded_and_cauchy_cesaroAvg_real ((isVonNBounded_rclike_iff_real 𝕜).mp hbdd) hx
  exact ⟨(isVonNBounded_rclike_iff_real 𝕜).mpr hbdd_r, hcauchy⟩

private lemma tendsto_natCast_add_div_atTop (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + c) / (n : ℝ)) Filter.atTop (𝓝 1) := by
  refine Filter.Tendsto.congr' ?_
    (by simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat c))
  filter_upwards [Filter.eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [add_div, div_self hn']

/-- Shift invariance of `statisticalFilter` under `n ↦ n + 1`: a set `A ⊆ ℕ` belongs to
`statisticalFilter` if and only if `(· + 1) ⁻¹' A` belongs to `statisticalFilter`. -/
private lemma preimage_succ_mem_statisticalFilter_iff {A : Set ℕ} :
    (fun n : ℕ ↦ n + 1) ⁻¹' A ∈ statisticalFilter ↔ A ∈ statisticalFilter := by
  rw [mem_statisticalFilter_iff, mem_statisticalFilter_iff,
    ProbabilityTheory.hasAsymptoticDensity_iff, ProbabilityTheory.hasAsymptoticDensity_iff]
  let B : Set ℕ := Aᶜ
  have hcompl : ((fun n : ℕ ↦ n + 1) ⁻¹' A)ᶜ = (fun n : ℕ ↦ n + 1) ⁻¹' B := rfl
  rw [hcompl]
  have hcount : ∀ n : ℕ, ProbabilityTheory.natInitialCount B (n + 1) =
      ProbabilityTheory.natInitialCount B 1 +
        ProbabilityTheory.natInitialCount ((fun k : ℕ ↦ k + 1) ⁻¹' B) n := by
    intro n
    simp only [ProbabilityTheory.natInitialCount_def]
    rw [Finset.sum_range_succ', Finset.range_one, Finset.sum_singleton]
    have hshift : ∑ k ∈ Finset.range n, B.indicator (1 : ℕ → ℕ) (k + 1) =
        ∑ k ∈ Finset.range n, ((fun k : ℕ ↦ k + 1) ⁻¹' B).indicator (1 : ℕ → ℕ) k :=
      Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k + 1 ∈ B <;> simp [hk]
    rw [hshift, add_comm]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) +
          ProbabilityTheory.natInitialDensity ((fun k : ℕ ↦ k + 1) ⁻¹' B) n)
        Filter.atTop (𝓝 0) := by
      simpa only [zero_add] using (tendsto_const_div_atTop_nhds_zero_nat 1).add h
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
        ProbabilityTheory.natInitialDensity_nonneg B (n + 1)) ?_ hlim
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have h1 : (ProbabilityTheory.natInitialCount B 1 : ℝ) ≤ 1 := by
      exact_mod_cast ProbabilityTheory.natInitialCount_le B 1
    rw [ProbabilityTheory.natInitialDensity_def, hcount n, Nat.cast_add, add_div]
    refine add_le_add ?_ ?_
    · calc (ProbabilityTheory.natInitialCount B 1 : ℝ) / ((n + 1 : ℕ) : ℝ)
          ≤ 1 / ((n + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right h1 hpos.le
        _ ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos hn
    · rw [ProbabilityTheory.natInitialDensity_def]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn_pos hn
  · have hsucc := (Filter.tendsto_add_atTop_iff_nat 1).mpr h
    refine squeeze_zero (ProbabilityTheory.natInitialDensity_nonneg _) (fun n ↦ ?_)
      (by simpa using hsucc.mul (tendsto_natCast_add_div_atTop (1 : ℝ)))
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hcnt_le : ProbabilityTheory.natInitialCount ((fun k ↦ k + 1) ⁻¹' B) n ≤
          ProbabilityTheory.natInitialCount B (n + 1) := by
        rw [hcount n]
        exact Nat.le_add_left _ _
      have hle_cnt : (ProbabilityTheory.natInitialCount ((fun k ↦ k + 1) ⁻¹' B) n : ℝ) ≤
          (ProbabilityTheory.natInitialCount B (n + 1) : ℝ) :=
        Nat.cast_le.mpr hcnt_le
      rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialDensity_def]
      calc (ProbabilityTheory.natInitialCount ((fun k ↦ k + 1) ⁻¹' B) n : ℝ) / (n : ℝ)
          ≤ (ProbabilityTheory.natInitialCount B (n + 1) : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_right hle_cnt hn_pos.le
        _ = ((ProbabilityTheory.natInitialCount B (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              (((n : ℝ) + 1) / (n : ℝ)) := by
            have hpos1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
            push_cast
            field_simp [hn_pos.ne', hpos1]
        _ = _ := by push_cast; rfl

/-- Companion zero-based Cesàro lemma: in a locally convex topological vector space `X` over `𝕜`
(`[RCLike 𝕜]`), if `x : ℕ → X` is `𝕜`-von Neumann bounded and `statisticalFilter`-Cauchy, then
`cesaroAvgZero x` is `𝕜`-von Neumann bounded and Cauchy. -/
theorem isVonNBounded_and_cauchy_cesaroAvgZero {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [Module 𝕜 X] [Module ℝ X]
    [IsScalarTower ℝ 𝕜 X] [ContinuousSMul 𝕜 X] [LocallyConvexSpace ℝ X] {x : ℕ → X}
    (hbdd : Bornology.IsVonNBounded 𝕜 (Set.range x))
    (hx : IsFilterCauchySeq statisticalFilter x) :
    Bornology.IsVonNBounded 𝕜 (Set.range (cesaroAvgZero x)) ∧
      IsFilterCauchySeq Filter.atTop (cesaroAvgZero x) := by
  have : ContinuousSMul ℝ X := IsScalarTower.continuousSMul 𝕜
  let x' : ℕ → X := fun k ↦ x (k - 1)
  have hbdd' : Bornology.IsVonNBounded 𝕜 (Set.range x') :=
    hbdd.subset (by rintro _ ⟨k, rfl⟩; exact Set.mem_range_self (k - 1))
  have hx' : IsFilterCauchySeq statisticalFilter x' := by
    rw [isFilterCauchySeq_iff_image_sub] at hx ⊢
    intro U hU
    obtain ⟨B, hB, hBU⟩ := hx U hU
    refine ⟨(fun n : ℕ ↦ n + 1) '' B, ?_, ?_⟩
    · have hpre : (fun n : ℕ ↦ n + 1) ⁻¹' ((fun n : ℕ ↦ n + 1) '' B) = B :=
        Set.preimage_image_eq B Nat.succ_injective
      exact preimage_succ_mem_statisticalFilter_iff.mp (hpre.symm ▸ hB)
    · rintro _ ⟨_, ⟨_, ⟨n, hn, rfl⟩, rfl⟩, _, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, rfl⟩
      simpa only [x', Nat.add_sub_cancel] using
        hBU (Set.sub_mem_sub (Set.mem_image_of_mem x hn) (Set.mem_image_of_mem x hm))
  obtain ⟨_, hcauchy_avg⟩ := isVonNBounded_and_cauchy_cesaroAvg hbdd' hx'
  have hbdd_r : Bornology.IsVonNBounded ℝ (Set.range (cesaroAvgZero x)) :=
    ((isVonNBounded_rclike_iff_real 𝕜).mp hbdd).convexHull.subset
      (by rintro _ ⟨n, rfl⟩; exact cesaroAvgZero_mem_convexHull_range x n)
  refine ⟨(isVonNBounded_rclike_iff_real 𝕜).mpr hbdd_r, ?_⟩
  rw [isFilterCauchySeq_atTop_iff] at hcauchy_avg ⊢
  intro U hU
  obtain ⟨N, hN⟩ := hcauchy_avg U hU
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  have hstep := hN (n + 1) (by omega) (m + 1) (by omega)
  dsimp only [x'] at hstep
  simpa only [cesaroAvg_shift_succ] using hstep

/-- Every boundedly sequentially complete real locally convex topological vector space is boundedly
complete over `statisticalFilter`. -/
theorem isBoundedlyCompleteOver_statisticalFilter_real {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [Module ℝ X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] (hseq : IsBoundedlyCompleteOver ℝ Filter.atTop X) :
    IsBoundedlyCompleteOver ℝ statisticalFilter X := by
  intro x hbdd hx
  obtain ⟨hbdd_y, hcauchy_y⟩ := isVonNBounded_and_cauchy_cesaroAvg_real hbdd hx
  obtain ⟨a, ha⟩ := hseq (cesaroAvg x) hbdd_y hcauchy_y
  refine ⟨a, ?_⟩
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro W hW
  have hW0 : (fun z : X ↦ z - a) '' W ∈ 𝓝 (0 : X) := by
    have hsub : {z : X | z + a ∈ W} ∈ 𝓝 (0 : X) := by
      have hc : Continuous (fun z : X ↦ z + a) := continuous_id.add continuous_const
      exact hc.tendsto' 0 a (zero_add a) hW
    refine Filter.mem_of_superset hsub fun z hz ↦ ⟨z + a, hz, add_sub_cancel_right z a⟩
  obtain ⟨p, hp_cont, hpW, _⟩ := exists_continuous_seminorm_ball_subset hW0
  obtain ⟨C, hC1, hC⟩ := exists_ge_one_seminorm_le_of_isVonNBounded hbdd p hp_cont
  have hball_half : p.ball 0 (1 / 2) ∈ 𝓝 (0 : X) := Seminorm.ball_mem_nhds hp_cont (by norm_num)
  obtain ⟨A, hA_stat, hA_diff⟩ :=
    (isFilterCauchySeq_iff_image_sub.mp hx) (p.ball 0 (1 / 2)) hball_half
  have hA_p : ∀ k ∈ A, ∀ j ∈ A, p (x k - x j) < 1 / 2 := by
    intro k hk j hj
    exact p.mem_ball_zero.mp
      (hA_diff (Set.sub_mem_sub (Set.mem_image_of_mem x hk) (Set.mem_image_of_mem x hj)))
  have hAc_zero : Filter.Tendsto
      (fun n : ℕ ↦ (Dynamics.prefixCardIcc Aᶜ n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
    ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc.mp
      (mem_statisticalFilter_iff.mp hA_stat)
  have hC_pos : 0 < 1 / (8 * C) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hAc_zero.eventually (gt_mem_nhds hC_pos))
  have ha_zero : Filter.Tendsto (fun n : ℕ ↦ cesaroAvg x n - a) Filter.atTop (𝓝 0) := by
    simpa only [sub_self] using ha.sub_const a
  have hball_quarter : p.ball 0 (1 / 4) ∈ 𝓝 (0 : X) := Seminorm.ball_mem_nhds hp_cont (by norm_num)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (ha_zero.eventually hball_quarter)
  let M : ℕ := max (max N M₀) 1
  have hfin_compl : (Set.Iic M)ᶜ ∈ statisticalFilter :=
    isFree_statisticalFilter.compl_mem_of_finite (Set.finite_Iic M)
  refine Filter.mem_of_superset (Filter.inter_mem hA_stat hfin_compl) fun n ⟨hnA, hnM⟩ ↦ ?_
  rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at hnM
  have hn1 : 1 ≤ n := (le_max_right (max N M₀) 1).trans hnM.le
  have hnN : N ≤ n := ((le_max_left N M₀).trans (le_max_left _ 1)).trans hnM.le
  have hnM₀ : M₀ ≤ n := ((le_max_right N M₀).trans (le_max_left _ 1)).trans hnM.le
  have hy_lt : p (cesaroAvg x n - a) < 1 / 4 := p.mem_ball_zero.mp (hM₀ n hnM₀)
  have hx_lt : p (x n - cesaroAvg x n) < 3 / 4 :=
    (cesaroAvg_seminorm_estimates p x hC1 (fun k ↦ hC (x k) (Set.mem_range_self k)) hA_p).2
      hn1 hnA (hN n hnN)
  have htot : p (x n - a) < 1 := by
    have hsplit : x n - a = (x n - cesaroAvg x n) + (cesaroAvg x n - a) := by abel
    rw [hsplit]
    calc p ((x n - cesaroAvg x n) + (cesaroAvg x n - a))
        ≤ p (x n - cesaroAvg x n) + p (cesaroAvg x n - a) := map_add_le_add p _ _
      _ < 3 / 4 + 1 / 4 := add_lt_add hx_lt hy_lt
      _ = 1 := by norm_num
  obtain ⟨w, hwW, hweq⟩ := hpW htot
  have hxn : x n = w := by
    have := congr_arg (· + a) hweq
    simpa only [sub_add_cancel] using this.symm
  change x n ∈ W
  rwa [hxn]

/-- Every boundedly sequentially complete locally convex topological vector space `X` over `𝕜`
(`[RCLike 𝕜]`, i.e., `ℝ` or `ℂ`) is boundedly complete over `statisticalFilter`. -/
theorem isBoundedlyCompleteOver_statisticalFilter {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [Module 𝕜 X] [Module ℝ X]
    [IsScalarTower ℝ 𝕜 X] [ContinuousSMul 𝕜 X] [LocallyConvexSpace ℝ X]
    (hseq : IsBoundedlyCompleteOver 𝕜 Filter.atTop X) :
    IsBoundedlyCompleteOver 𝕜 statisticalFilter X := by
  have : ContinuousSMul ℝ X := IsScalarTower.continuousSMul 𝕜
  rw [isBoundedlyCompleteOver_rclike_iff_real 𝕜] at hseq ⊢
  exact isBoundedlyCompleteOver_statisticalFilter_real hseq

/-- If a real locally convex topological vector space `X` is boundedly sequentially complete, then
`X` is boundedly complete over `modulusFilter f hf` for every unbounded modulus function `f`. -/
theorem isBoundedlyCompleteOver_modulusFilter_real {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [Module ℝ X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] (hseq : IsBoundedlyCompleteOver ℝ Filter.atTop X)
    (f : ℝ≥0 → ℝ≥0) (hf : Filter.IsUnboundedModulus f) :
    IsBoundedlyCompleteOver ℝ (modulusFilter f hf) X :=
  (isBoundedlyCompleteOver_statisticalFilter_real hseq).of_le
    (statisticalFilter_le_modulusFilter f hf)

/-- If a locally convex topological vector space `X` over `𝕜` (`[RCLike 𝕜]`, i.e., `ℝ` or `ℂ`) is
boundedly sequentially complete, then `X` is boundedly complete over `modulusFilter f hf` for every
unbounded modulus function `f`. -/
theorem isBoundedlyCompleteOver_modulusFilter {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [Module 𝕜 X] [Module ℝ X]
    [IsScalarTower ℝ 𝕜 X] [ContinuousSMul 𝕜 X] [LocallyConvexSpace ℝ X]
    (hseq : IsBoundedlyCompleteOver 𝕜 Filter.atTop X)
    (f : ℝ≥0 → ℝ≥0) (hf : Filter.IsUnboundedModulus f) :
    IsBoundedlyCompleteOver 𝕜 (modulusFilter f hf) X :=
  (isBoundedlyCompleteOver_statisticalFilter hseq).of_le (statisticalFilter_le_modulusFilter f hf)

/-- Concrete non-vacuity specialization: for any Banach space `Y` over `𝕜` (`[RCLike 𝕜]`), its
weak-star dual `WeakDual 𝕜 Y` is boundedly complete over `modulusFilter f hf` for every unbounded
modulus function `f`. -/
theorem isBoundedlyCompleteOver_modulusFilter_weakDual {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (f : ℝ≥0 → ℝ≥0) (hf : Filter.IsUnboundedModulus f) :
    IsBoundedlyCompleteOver 𝕜 (modulusFilter f hf) (WeakDual 𝕜 Y) :=
  isBoundedlyCountablyComplete_weakDual (modulusFilter f hf)

end Papers.arxiv_2106_15192

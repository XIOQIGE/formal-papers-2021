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

public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.Basic
public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.ModulusDensity
public import PaperLib.Order.Filter.Stationary
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Rat

/-!
# Completeness Over Filters on `ℕ` and Modulus-Statistical Completeness

This module formalizes Sections 1–3 of Vladimir Kadets and Dmytro Seliutin, *"Completeness in
topological vector spaces and filters on $\mathbb{N}$"* (`arXiv:2106.15192v1`), in Lean with
standard axioms. It develops `statisticalFilter` and `modulusFilter` on `ℕ`, `f`-statistical
convergence, Cauchyness, and `f`-completeness on seminormed spaces, filter stationarity and compact
ultrafilter convergence, Cauchy filters and completeness over filters on `ℕ` for topological
additive groups, permanence of filter completeness, and the equivalence of completeness, sequential
completeness, and free-filter / modulus completeness in first-countable spaces.

## Main declarations

* `Papers.arxiv_2106_15192.statisticalFilter`, `Papers.arxiv_2106_15192.modulusFilter`,
  `Papers.arxiv_2106_15192.IsModulusStatLimit`, `Papers.arxiv_2106_15192.IsModulusStatCauchy`,
  `Papers.arxiv_2106_15192.IsModulusComplete`: statistical and modulus-statistical filters on `ℕ`,
  `f`-statistical limits, Cauchyness, `f`-completeness, and filter bridges.
* `Papers.arxiv_2106_15192.IsStationary`, `Papers.arxiv_2106_15192.eq_of_le_nhds_of_clusterPt`,
  `Papers.arxiv_2106_15192.exists_tendsto_ultrafilter_of_forall_mem_isCompact`: filter
  stationarity, Hausdorff cluster-point uniqueness, and compact ultrafilter limits.
* `Papers.arxiv_2106_15192.IsTVSCauchy`, `Papers.arxiv_2106_15192.IsTVSComplete`,
  `Papers.arxiv_2106_15192.tendsto_of_isTVSCauchy_of_clusterPt`,
  `Papers.arxiv_2106_15192.IsFilterCauchySeq`, `Papers.arxiv_2106_15192.IsCompleteOver`,
  `Papers.arxiv_2106_15192.IsSeqCompleteTVS`: Cauchy filters, completeness, cluster-point Cauchy
  convergence, filter-Cauchy sequences, and completeness over filters on `ℕ`.
* `Papers.arxiv_2106_15192.IsTVSComplete.isCompleteOver`,
  `Papers.arxiv_2106_15192.isCompleteOver_iff_forall_clusterPt`,
  `Papers.arxiv_2106_15192.IsCompleteOver.of_le`, `Papers.arxiv_2106_15192.IsCompleteOver.map`,
  `Papers.arxiv_2106_15192.IsCompleteOver.of_map_of_injective`,
  `Papers.arxiv_2106_15192.isTVSComplete_tfae_of_firstCountable`,
  `Papers.arxiv_2106_15192.completeSpace_isModulusComplete_tfae`: permanence properties,
  first-countable equivalence, and normed-space modulus-completeness equivalence.

## Source correspondence

Corresponds to Sections 1–3 of `main.tex` (`arXiv:2106.15192v1`):
* Section 1 (lines 107–135): `statisticalFilter`, `modulusFilter`, `IsModulusStatLimit`,
  `IsModulusStatCauchy`, `IsModulusComplete`, filter bridges, and
  `completeSpace_isModulusComplete_tfae`.
* Section 2 (lines 142–165): `IsStationary`, `eq_of_le_nhds_of_clusterPt`, `clusterPt_mono_of_le`,
  `le_nhds_of_le`, `exists_tendsto_ultrafilter_of_forall_mem_isCompact`.
* Section 3,
  `\label{thm-metriz-compl}`: `IsTVSCauchy`, `IsTVSComplete`,
  `tendsto_of_isTVSCauchy_of_clusterPt`, `IsFilterCauchySeq`, `IsCompleteOver`, `IsSeqCompleteTVS`,
  permanence properties, `ℚ` sharpness witness, and `isTVSComplete_tfae_of_firstCountable`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal Pointwise Topology Uniformity
open PaperLib

namespace Papers.arxiv_2106_15192

/-! ### Section 1: Statistical and modulus-statistical filters on `ℕ` -/

/-- The dual filter of the Fréchet ideal `Order.Ideal.fin Ω` coincides with `Filter.cofinite`. -/
private lemma complFilter_fin_eq_cofinite (Ω : Type*) :
    (Order.Ideal.fin Ω).complFilter = Filter.cofinite := by
  ext A
  simp [Filter.mem_cofinite]

/-- The statistical filter on `ℕ`, consisting of subsets `A ⊆ ℕ` whose complement `Aᶜ` has
asymptotic natural density `0` (equivalently, subsets of asymptotic natural density `1`). -/
noncomputable def statisticalFilter : Filter ℕ := Order.Ideal.statisticalIdeal.complFilter

/-- Definitional unfolding of `statisticalFilter`. -/
lemma statisticalFilter_def : statisticalFilter = Order.Ideal.statisticalIdeal.complFilter := rfl

/-- Membership characterization for `statisticalFilter` via zero asymptotic density of the
complement. -/
@[simp, grind =]
theorem mem_statisticalFilter_iff {A : Set ℕ} :
    A ∈ statisticalFilter ↔ ProbabilityTheory.HasAsymptoticDensity Aᶜ 0 := Iff.rfl

/-- Membership characterization for `statisticalFilter` via asymptotic natural density `1`. -/
theorem mem_statisticalFilter_iff_density_one {A : Set ℕ} :
    A ∈ statisticalFilter ↔ ProbabilityTheory.HasAsymptoticDensity A 1 := by
  rw [mem_statisticalFilter_iff]
  exact ⟨fun h ↦ by simpa only [compl_compl, sub_zero] using h.compl,
    fun h ↦ by simpa only [sub_self] using h.compl⟩

/-- The statistical filter on `ℕ` is proper (`Filter.NeBot`). -/
instance instNeBotStatisticalFilter : statisticalFilter.NeBot :=
  Order.Ideal.isProper_iff_complFilter_neBot.mp Order.Ideal.instIsProperStatisticalIdeal

/-- The statistical filter on `ℕ` is a free filter (`Filter.IsFree`). -/
theorem isFree_statisticalFilter : statisticalFilter.IsFree := by
  refine ⟨inferInstance, ?_⟩
  rw [statisticalFilter_def, ← complFilter_fin_eq_cofinite ℕ, Order.Ideal.complFilter_le_iff]
  exact Order.Ideal.fin_le_statisticalIdeal

/-- The modulus-statistical filter on `ℕ` associated with an unbounded modulus function `f`,
consisting of subsets `B ⊆ ℕ` whose complement `Bᶜ` has `f`-density `0`. -/
noncomputable def modulusFilter (f : ℝ≥0 → ℝ≥0) (hf : Filter.IsUnboundedModulus f) : Filter ℕ :=
  (Order.Ideal.modulusIdeal f hf).complFilter

/-- Definitional unfolding of `modulusFilter`. -/
lemma modulusFilter_def (f : ℝ≥0 → ℝ≥0) (hf : Filter.IsUnboundedModulus f) :
    modulusFilter f hf = (Order.Ideal.modulusIdeal f hf).complFilter := rfl

/-- Membership characterization for `modulusFilter` via zero `f`-density of the complement. -/
@[simp, grind =]
theorem mem_modulusFilter_iff {f : ℝ≥0 → ℝ≥0} {hf : Filter.IsUnboundedModulus f} {A : Set ℕ} :
    A ∈ modulusFilter f hf ↔ Filter.HasModulusDensity f Aᶜ 0 := Iff.rfl

/-- For every unbounded modulus function `f`, `modulusFilter f hf` is proper (`Filter.NeBot`). -/
instance instNeBotModulusFilter (f : ℝ≥0 → ℝ≥0) (hf : Filter.IsUnboundedModulus f) :
    (modulusFilter f hf).NeBot :=
  Order.Ideal.isProper_iff_complFilter_neBot.mp (Order.Ideal.instIsProperModulusIdeal f hf)

/-- For every unbounded modulus function `f`, `modulusFilter f hf` is a free filter on `ℕ`. -/
theorem isFree_modulusFilter (f : ℝ≥0 → ℝ≥0) (hf : Filter.IsUnboundedModulus f) :
    (modulusFilter f hf).IsFree := by
  refine ⟨inferInstance, ?_⟩
  rw [modulusFilter_def, ← complFilter_fin_eq_cofinite ℕ, Order.Ideal.complFilter_le_iff]
  exact Order.Ideal.fin_le_modulusIdeal f hf

/-- Every member of `modulusFilter f hf` belongs to `statisticalFilter`: in Lean's filter
refinement order, `statisticalFilter ≤ modulusFilter f hf` (meaning
`(modulusFilter f hf).sets ⊆ statisticalFilter.sets` as set families). -/
theorem statisticalFilter_le_modulusFilter (f : ℝ≥0 → ℝ≥0) (hf : Filter.IsUnboundedModulus f) :
    statisticalFilter ≤ modulusFilter f hf := by
  rw [statisticalFilter_def, modulusFilter_def, Order.Ideal.complFilter_le_iff]
  exact Order.Ideal.modulusIdeal_le_statisticalIdeal f hf

/-- Explicit set-membership inclusion from `modulusFilter f hf` into `statisticalFilter`. -/
theorem mem_statisticalFilter_of_mem_modulusFilter {f : ℝ≥0 → ℝ≥0}
    {hf : Filter.IsUnboundedModulus f} {A : Set ℕ} (hA : A ∈ modulusFilter f hf) :
    A ∈ statisticalFilter := statisticalFilter_le_modulusFilter f hf hA

/-- At the identity modulus `id`, `modulusFilter id Filter.isUnboundedModulus_id` coincides with
`statisticalFilter`. -/
@[simp]
theorem modulusFilter_id : modulusFilter id Filter.isUnboundedModulus_id = statisticalFilter := by
  rw [modulusFilter_def, statisticalFilter_def, Order.Ideal.modulusIdeal_id]

/-! ### Section 1: `f`-statistical limits, Cauchyness, and `f`-completeness -/

/-- A point `a : X` in a seminormed additive group is an `f`-statistical limit of `x : ℕ → X` if
for every `ε > 0`, the set `{n : ℕ | ε < ‖x n - a‖}` has `f`-density `0`. -/
def IsModulusStatLimit (f : ℝ≥0 → ℝ≥0) {X : Type*} [SeminormedAddCommGroup X] (x : ℕ → X)
    (a : X) : Prop :=
  ∀ ε > 0, Filter.HasModulusDensity f {n : ℕ | ε < ‖x n - a‖} 0

/-- Definitional unfolding of `IsModulusStatLimit`. -/
lemma isModulusStatLimit_def (f : ℝ≥0 → ℝ≥0) {X : Type*} [SeminormedAddCommGroup X] (x : ℕ → X)
    (a : X) :
    IsModulusStatLimit f x a =
      (∀ ε > 0, Filter.HasModulusDensity f {n : ℕ | ε < ‖x n - a‖} 0) := rfl

/-- Logical equivalence unfolding `IsModulusStatLimit`. -/
@[grind =]
lemma isModulusStatLimit_iff {f : ℝ≥0 → ℝ≥0} {X : Type*} [SeminormedAddCommGroup X] {x : ℕ → X}
    {a : X} :
    IsModulusStatLimit f x a ↔
      ∀ ε > 0, Filter.HasModulusDensity f {n : ℕ | ε < ‖x n - a‖} 0 := Iff.rfl

/-- For any modulus function `f`, strict (`ε < ‖x n - a‖`) and non-strict (`ε ≤ ‖x n - a‖`)
deviation sets yield equivalent characterizations of `IsModulusStatLimit f x a`. -/
theorem isModulusStatLimit_iff_le {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) {X : Type*}
    [SeminormedAddCommGroup X] {x : ℕ → X} {a : X} :
    IsModulusStatLimit f x a ↔
      ∀ ε > 0, Filter.HasModulusDensity f {n : ℕ | ε ≤ ‖x n - a‖} 0 := by
  refine ⟨fun hx ε hε ↦ (hx (ε / 2) (half_pos hε)).mono_zero hf fun n hn ↦ ?_,
    fun hx ε hε ↦ (hx ε hε).mono_zero hf fun n hn ↦ ?_⟩
  · rw [Set.mem_ofPred_eq] at hn ⊢; linarith
  · rw [Set.mem_ofPred_eq] at hn ⊢; exact hn.le

/-- At the identity modulus `id`, `IsModulusStatLimit id x a` coincides with classical statistical
convergence `Filter.IsStatisticallyConvergentTo x a`. -/
theorem isModulusStatLimit_id_iff {X : Type*} [SeminormedAddCommGroup X] {x : ℕ → X} {a : X} :
    IsModulusStatLimit id x a ↔ Filter.IsStatisticallyConvergentTo x a := by
  rw [isModulusStatLimit_iff_le Filter.isModulusFunction_id,
    Filter.isStatisticallyConvergentTo_iff_compl_zero]
  exact forall₂_congr fun _ _ ↦ by simp only [Filter.hasModulusDensity_id_iff, dist_eq_norm]

/-- For an unbounded modulus function `f`, `a` is an `f`-statistical limit of `x` if and only if
`x` converges to `a` along `modulusFilter f hf`. -/
theorem isModulusStatLimit_iff_tendsto {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsUnboundedModulus f)
    {X : Type*} [SeminormedAddCommGroup X] {x : ℕ → X} {a : X} :
    IsModulusStatLimit f x a ↔ Filter.Tendsto x (modulusFilter f hf) (𝓝 a) := by
  rw [isModulusStatLimit_iff_le hf.isModulusFunction, Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ ?_
  have hset : ({n : ℕ | dist (x n) a < ε} : Set ℕ)ᶜ = {n : ℕ | ε ≤ ‖x n - a‖} := by
    ext n; simp [dist_eq_norm, not_lt]
  change Filter.HasModulusDensity f {n : ℕ | ε ≤ ‖x n - a‖} 0 ↔
    {n : ℕ | dist (x n) a < ε} ∈ modulusFilter f hf
  rw [mem_modulusFilter_iff, hset]

/-- At the identity modulus `id`, classical statistical convergence is equivalent to convergence
along `statisticalFilter`. -/
theorem isStatisticallyConvergentTo_iff_tendsto_statisticalFilter {X : Type*}
    [SeminormedAddCommGroup X] {x : ℕ → X} {a : X} :
    Filter.IsStatisticallyConvergentTo x a ↔ Filter.Tendsto x statisticalFilter (𝓝 a) := by
  rw [← isModulusStatLimit_id_iff,
    isModulusStatLimit_iff_tendsto Filter.isUnboundedModulus_id, modulusFilter_id]

/-- A sequence `x : ℕ → X` in a seminormed additive group is `f`-statistically Cauchy if for every
`ε > 0`, there exists `m : ℕ` such that `{n : ℕ | ε < ‖x n - x m‖}` has `f`-density `0`. -/
def IsModulusStatCauchy (f : ℝ≥0 → ℝ≥0) {X : Type*} [SeminormedAddCommGroup X] (x : ℕ → X) :
    Prop :=
  ∀ ε > 0, ∃ m : ℕ, Filter.HasModulusDensity f {n : ℕ | ε < ‖x n - x m‖} 0

/-- Definitional unfolding of `IsModulusStatCauchy`. -/
lemma isModulusStatCauchy_def (f : ℝ≥0 → ℝ≥0) {X : Type*} [SeminormedAddCommGroup X]
    (x : ℕ → X) :
    IsModulusStatCauchy f x =
      (∀ ε > 0, ∃ m : ℕ, Filter.HasModulusDensity f {n : ℕ | ε < ‖x n - x m‖} 0) := rfl

/-- Logical equivalence unfolding `IsModulusStatCauchy`. -/
@[grind =]
lemma isModulusStatCauchy_iff {f : ℝ≥0 → ℝ≥0} {X : Type*} [SeminormedAddCommGroup X]
    {x : ℕ → X} :
    IsModulusStatCauchy f x ↔
      ∀ ε > 0, ∃ m : ℕ, Filter.HasModulusDensity f {n : ℕ | ε < ‖x n - x m‖} 0 := Iff.rfl

/-- For any modulus function `f`, strict (`ε < ‖x n - x m‖`) and non-strict (`ε ≤ ‖x n - x m‖`)
deviation sets yield equivalent characterizations of `IsModulusStatCauchy f x`. -/
theorem isModulusStatCauchy_iff_le {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) {X : Type*}
    [SeminormedAddCommGroup X] {x : ℕ → X} :
    IsModulusStatCauchy f x ↔
      ∀ ε > 0, ∃ m : ℕ, Filter.HasModulusDensity f {n : ℕ | ε ≤ ‖x n - x m‖} 0 := by
  refine ⟨fun hx ε hε ↦ ?_, fun hx ε hε ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hx (ε / 2) (half_pos hε)
    exact ⟨m, hm.mono_zero hf fun n hn ↦ by rw [Set.mem_ofPred_eq] at hn ⊢; linarith⟩
  · obtain ⟨m, hm⟩ := hx ε hε
    exact ⟨m, hm.mono_zero hf fun n hn ↦ by rw [Set.mem_ofPred_eq] at hn ⊢; exact hn.le⟩

/-- At the identity modulus `id`, `IsModulusStatCauchy id x` coincides with classical statistical
Cauchyness `Filter.IsStatisticallyCauchy x`. -/
theorem isModulusStatCauchy_id_iff {X : Type*} [SeminormedAddCommGroup X] {x : ℕ → X} :
    IsModulusStatCauchy id x ↔ Filter.IsStatisticallyCauchy x := by
  rw [isModulusStatCauchy_iff_le Filter.isModulusFunction_id, Filter.isStatisticallyCauchy_iff]
  refine forall₂_congr fun ε _ ↦ exists_congr fun m ↦ ?_
  rw [Filter.hasModulusDensity_id_iff]
  have hcompl : ({n : ℕ | dist (x n) (x m) < ε} : Set ℕ)ᶜ = {n : ℕ | ε ≤ ‖x n - x m‖} := by
    ext n; simp [dist_eq_norm, not_lt]
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa only [hcompl, sub_self] using h.compl⟩
  have hcompl2 : ({n : ℕ | ε ≤ ‖x n - x m‖} : Set ℕ)ᶜ = {n : ℕ | dist (x n) (x m) < ε} := by
    ext n; simp [dist_eq_norm, not_le]
  simpa only [hcompl2, sub_zero] using h.compl

/-- Every `f`-statistically convergent sequence with respect to an unbounded modulus function `f`
is `f`-statistically Cauchy. -/
theorem IsModulusStatLimit.isModulusStatCauchy {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsUnboundedModulus f)
    {X : Type*} [SeminormedAddCommGroup X] {x : ℕ → X} {a : X} (hx : IsModulusStatLimit f x a) :
    IsModulusStatCauchy f x := by
  intro ε hε
  have hA : {n : ℕ | ‖x n - a‖ ≤ ε / 2} ∈ modulusFilter f hf := by
    rw [mem_modulusFilter_iff]
    have hcompl : ({n : ℕ | ‖x n - a‖ ≤ ε / 2} : Set ℕ)ᶜ = {n : ℕ | ε / 2 < ‖x n - a‖} := by
      ext n; simp [not_le]
    exact hcompl ▸ hx (ε / 2) (half_pos hε)
  obtain ⟨m, hm⟩ := Filter.nonempty_of_mem hA
  rw [Set.mem_ofPred_eq] at hm
  refine ⟨m, (hx (ε / 2) (half_pos hε)).mono_zero hf.isModulusFunction fun n hn ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hn ⊢
  by_contra! hle
  have htri : ‖x n - x m‖ ≤ ‖x n - a‖ + ‖x m - a‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (x n - a) (x m - a)
  linarith

/-- A seminormed additive group `X` is `f`-complete if every `f`-statistically Cauchy sequence in
`X` admits an `f`-statistical limit in `X`. -/
def IsModulusComplete (f : ℝ≥0 → ℝ≥0) (X : Type*) [SeminormedAddCommGroup X] : Prop :=
  ∀ x : ℕ → X, IsModulusStatCauchy f x → ∃ a : X, IsModulusStatLimit f x a

/-- Definitional unfolding of `IsModulusComplete`. -/
lemma isModulusComplete_def (f : ℝ≥0 → ℝ≥0) (X : Type*) [SeminormedAddCommGroup X] :
    IsModulusComplete f X =
      (∀ x : ℕ → X, IsModulusStatCauchy f x → ∃ a : X, IsModulusStatLimit f x a) := rfl

/-- Logical equivalence unfolding `IsModulusComplete`. -/
@[grind =]
lemma isModulusComplete_iff {f : ℝ≥0 → ℝ≥0} {X : Type*} [SeminormedAddCommGroup X] :
    IsModulusComplete f X ↔
      ∀ x : ℕ → X, IsModulusStatCauchy f x → ∃ a : X, IsModulusStatLimit f x a := Iff.rfl

/-! ### Section 2: Filter stationarity, cluster points, and ultrafilter limits -/

/-- A subset `A ⊆ Ω` is `F`-stationary if `A` has nonempty intersection with every set `B ∈ F`. -/
def IsStationary {Ω : Type*} (F : Filter Ω) (A : Set Ω) : Prop :=
  ∀ B ∈ F, (A ∩ B).Nonempty

/-- Definitional unfolding of `IsStationary`. -/
lemma isStationary_def {Ω : Type*} (F : Filter Ω) (A : Set Ω) :
    IsStationary F A = (∀ B ∈ F, (A ∩ B).Nonempty) := rfl

/-- Logical equivalence unfolding `IsStationary`. -/
@[simp, grind =]
lemma isStationary_iff {Ω : Type*} {F : Filter Ω} {A : Set Ω} :
    IsStationary F A ↔ ∀ B ∈ F, (A ∩ B).Nonempty := Iff.rfl

/-- A subset `A ⊆ Ω` is `F`-stationary if and only if its complement `Aᶜ` does not belong to `F`. -/
theorem isStationary_iff_compl_notMem {Ω : Type*} {F : Filter Ω} {A : Set Ω} :
    IsStationary F A ↔ Aᶜ ∉ F := by
  refine ⟨fun h hAc ↦ let ⟨_, hωA, hωAc⟩ := h Aᶜ hAc; hωAc hωA, fun hAc B hB ↦ ?_⟩
  by_contra hne
  exact hAc (Filter.mem_of_superset hB fun ω hωB hωA ↦ hne ⟨ω, hωA, hωB⟩)

/-- Equivalence between `IsStationary F A` and `Filter.IsPositiveSet F A`. -/
theorem isStationary_iff_isPositiveSet {Ω : Type*} {F : Filter Ω} {A : Set Ω} :
    IsStationary F A ↔ F.IsPositiveSet A := isStationary_iff_compl_notMem

/-- Equivalence between `IsStationary F A` and `∃ᶠ ω in F, ω ∈ A`. -/
theorem isStationary_iff_frequently {Ω : Type*} {F : Filter Ω} {A : Set Ω} :
    IsStationary F A ↔ ∃ᶠ ω in F, ω ∈ A := by
  rw [isStationary_iff_isPositiveSet, Filter.isPositiveSet_iff_frequently]

/-- Any filter admitting a stationary subset is proper (`Filter.NeBot`). -/
theorem IsStationary.neBot {Ω : Type*} {F : Filter Ω} {A : Set Ω} (h : IsStationary F A) :
    F.NeBot := (isStationary_iff_isPositiveSet.mp h).neBot

/-- Every member of a proper filter `F` is `F`-stationary. -/
theorem IsStationary.of_mem {Ω : Type*} {F : Filter Ω} [F.NeBot] {A : Set Ω} (hA : A ∈ F) :
    IsStationary F A := isStationary_iff_isPositiveSet.mpr (Filter.IsPositiveSet.of_mem hA)

/-- A point `z` in a topological space is a cluster point of `F` if and only if every neighborhood
of `z` is `F`-stationary. -/
theorem clusterPt_iff_forall_nhds_isStationary {Y : Type*} [TopologicalSpace Y] {z : Y}
    {F : Filter Y} : ClusterPt z F ↔ ∀ U ∈ 𝓝 z, IsStationary F U := by
  simp only [clusterPt_iff_nonempty, isStationary_iff]

/-- In a Hausdorff topological space, any cluster point of a filter `F` converging to `z`
(`F ≤ 𝓝 z`) coincides with `z`. -/
theorem eq_of_le_nhds_of_clusterPt {Y : Type*} [TopologicalSpace Y] [T2Space Y] {F : Filter Y}
    {z w : Y} (hz : F ≤ 𝓝 z) (hw : ClusterPt w F) : w = z :=
  eq_of_nhds_neBot (hw.neBot.mono (inf_le_inf_left (𝓝 w) hz))

/-- In a Hausdorff topological space, the limit `z` of a proper filter `F` (`F ≤ 𝓝 z`) is its unique
cluster point. -/
theorem clusterPt_iff_eq_of_le_nhds {Y : Type*} [TopologicalSpace Y] [T2Space Y] {F : Filter Y}
    [F.NeBot] {z w : Y} (hz : F ≤ 𝓝 z) : ClusterPt w F ↔ w = z :=
  ⟨eq_of_le_nhds_of_clusterPt hz, fun h ↦ h ▸ ClusterPt.of_le_nhds hz⟩

/-- Monotonicity of cluster points under filter inclusion: if `F₂ ≤ F₁` (meaning `F₁.sets ⊆ F₂.sets`
as set families), every cluster point of `F₂` is a cluster point of `F₁`. -/
theorem clusterPt_mono_of_le {Y : Type*} [TopologicalSpace Y] {F₁ F₂ : Filter Y} (h : F₂ ≤ F₁)
    {z : Y} (hz : ClusterPt z F₂) : ClusterPt z F₁ := hz.mono h

/-- Set-family inclusion form of cluster-point monotonicity: if `∀ A ∈ F₁, A ∈ F₂`, every cluster
point of `F₂` is a cluster point of `F₁`. -/
theorem clusterPt_mono_of_sets_subset {Y : Type*} [TopologicalSpace Y] {F₁ F₂ : Filter Y}
    (h : ∀ A ∈ F₁, A ∈ F₂) {z : Y} (hz : ClusterPt z F₂) : ClusterPt z F₁ := hz.mono h

/-- Monotonicity of filter limits under filter inclusion: if `F₂ ≤ F₁` (meaning `F₁.sets ⊆ F₂.sets`)
and `z` is a limit of `F₁` (`F₁ ≤ 𝓝 z`), then `z` is a limit of `F₂` (`F₂ ≤ 𝓝 z`). -/
theorem le_nhds_of_le {Y : Type*} [TopologicalSpace Y] {F₁ F₂ : Filter Y} (h : F₂ ≤ F₁) {z : Y}
    (hz : F₁ ≤ 𝓝 z) : F₂ ≤ 𝓝 z := h.trans hz

/-- Set-family inclusion form of filter-limit monotonicity: if `∀ A ∈ F₁, A ∈ F₂` and `F₁ ≤ 𝓝 z`,
then `F₂ ≤ 𝓝 z`. -/
theorem le_nhds_of_sets_subset {Y : Type*} [TopologicalSpace Y] {F₁ F₂ : Filter Y}
    (h : ∀ A ∈ F₁, A ∈ F₂) {z : Y} (hz : F₁ ≤ 𝓝 z) : F₂ ≤ 𝓝 z := le_trans h hz

/-- Every sequence `x : ℕ → Y` taking values in a compact set `K ⊆ Y` converges along every
ultrafilter `U` on `ℕ` to an element of `K`. -/
theorem exists_tendsto_ultrafilter_of_forall_mem_isCompact {Y : Type*} [TopologicalSpace Y]
    (U : Ultrafilter ℕ) {K : Set Y} (hK : IsCompact K) {x : ℕ → Y} (hx : ∀ n : ℕ, x n ∈ K) :
    ∃ y ∈ K, Filter.Tendsto x U (𝓝 y) :=
  hK.ultrafilter_le_nhds (Ultrafilter.map x U)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hx)))

/-- Every bounded sequence in a proper metric or normed space (in particular, every bounded real or
complex sequence) converges along every ultrafilter `U` on `ℕ`. -/
theorem exists_tendsto_ultrafilter_of_isBounded_range {E : Type*} [PseudoMetricSpace E]
    [ProperSpace E] (U : Ultrafilter ℕ) {x : ℕ → E}
    (hx : Bornology.IsBounded (Set.range x)) :
    ∃ y : E, Filter.Tendsto x U (𝓝 y) := by
  obtain ⟨y, -, hy⟩ := exists_tendsto_ultrafilter_of_forall_mem_isCompact U
    hx.isCompact_closure (fun n ↦ subset_closure (Set.mem_range_self n))
  exact ⟨y, hy⟩

/-! ### Section 3: Cauchy filters, completeness, and completeness over a filter on `ℕ` -/

/-- A proper filter `F` on a topological additive group `X` is a Cauchy filter if for every zero
neighborhood `U ∈ 𝓝 0`, there exists `A ∈ F` such that `A - A ⊆ U`. -/
def IsTVSCauchy {X : Type*} [AddCommGroup X] [TopologicalSpace X] (F : Filter X) : Prop :=
  F.NeBot ∧ ∀ U ∈ 𝓝 (0 : X), ∃ A ∈ F, A - A ⊆ U

/-- Definitional unfolding of `IsTVSCauchy`. -/
lemma isTVSCauchy_def {X : Type*} [AddCommGroup X] [TopologicalSpace X] (F : Filter X) :
    IsTVSCauchy F = (F.NeBot ∧ ∀ U ∈ 𝓝 (0 : X), ∃ A ∈ F, A - A ⊆ U) := rfl

/-- Logical equivalence unfolding `IsTVSCauchy`. -/
@[simp, grind =]
lemma isTVSCauchy_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X] {F : Filter X} :
    IsTVSCauchy F ↔ F.NeBot ∧ ∀ U ∈ 𝓝 (0 : X), ∃ A ∈ F, A - A ⊆ U := Iff.rfl

/-- Every `IsTVSCauchy` filter is proper (`Filter.NeBot`). -/
theorem IsTVSCauchy.neBot {X : Type*} [AddCommGroup X] [TopologicalSpace X] {F : Filter X}
    (hF : IsTVSCauchy F) : F.NeBot := hF.1

/-- Monotonicity of `IsTVSCauchy`: if `F₂ ≤ F₁` (`F₁.sets ⊆ F₂.sets`) with `F₂` proper and `F₁`
Cauchy, then `F₂` is Cauchy. -/
theorem IsTVSCauchy.mono {X : Type*} [AddCommGroup X] [TopologicalSpace X] {F₁ F₂ : Filter X}
    [F₂.NeBot] (h : F₂ ≤ F₁) (hF₁ : IsTVSCauchy F₁) : IsTVSCauchy F₂ :=
  ⟨inferInstance, fun U hU ↦ let ⟨A, hA, hAU⟩ := hF₁.2 U hU; ⟨A, h hA, hAU⟩⟩

/-- Bridge between `IsTVSCauchy` and Mathlib's `Cauchy` with respect to
`IsTopologicalAddGroup.rightUniformSpace X`. -/
theorem isTVSCauchy_iff_cauchy {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] {F : Filter X} :
    IsTVSCauchy F ↔ @Cauchy X (IsTopologicalAddGroup.rightUniformSpace X) F := by
  let u : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  rw [isTVSCauchy_iff, @cauchy_iff X u F]
  refine and_congr_right fun _ ↦ ?_
  have hunif : @uniformity X u = Filter.comap (fun p : X × X ↦ p.2 + (-p.1)) (𝓝 (0 : X)) := rfl
  rw [hunif]
  refine ⟨fun h s hs ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨U, hU, hUs⟩ := Filter.mem_comap.mp hs
    obtain ⟨A, hAF, hAU⟩ := h U hU
    refine ⟨A, hAF, fun p hp ↦ hUs ?_⟩
    change p.2 + -p.1 ∈ U
    exact sub_eq_add_neg p.2 p.1 ▸ hAU (Set.sub_mem_sub hp.2 hp.1)
  · obtain ⟨A, hAF, hAU⟩ := h ((fun p : X × X ↦ p.2 + (-p.1)) ⁻¹' U) (Filter.preimage_mem_comap hU)
    refine ⟨A, hAF, ?_⟩
    rintro _ ⟨y, hy, x, hx, rfl⟩
    have hmem : (x, y) ∈ (fun p : X × X ↦ p.2 + (-p.1)) ⁻¹' U := hAU ⟨hx, hy⟩
    simpa only [Set.mem_preimage, ← sub_eq_add_neg] using hmem

/-- In a uniform additive group `[UniformSpace X] [IsUniformAddGroup X]`, `IsTVSCauchy F` coincides
with `Cauchy F`. -/
theorem isTVSCauchy_iff_cauchy_of_isUniformAddGroup {X : Type*} [AddCommGroup X]
    [u : UniformSpace X] [IsUniformAddGroup X] {F : Filter X} :
    IsTVSCauchy F ↔ Cauchy F := by
  rw [isTVSCauchy_iff_cauchy]; congr! 1; exact IsUniformAddGroup.rightUniformSpace_eq

/-- A topological additive group `X` is complete (`IsTVSComplete X`) if every Cauchy filter on `X`
converges to a limit in `X`. -/
def IsTVSComplete (X : Type*) [AddCommGroup X] [TopologicalSpace X] : Prop :=
  ∀ F : Filter X, IsTVSCauchy F → ∃ z : X, F ≤ 𝓝 z

/-- Definitional unfolding of `IsTVSComplete`. -/
lemma isTVSComplete_def (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    IsTVSComplete X = (∀ F : Filter X, IsTVSCauchy F → ∃ z : X, F ≤ 𝓝 z) := rfl

/-- Logical equivalence unfolding `IsTVSComplete`. -/
@[grind =]
lemma isTVSComplete_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X] :
    IsTVSComplete X ↔ ∀ F : Filter X, IsTVSCauchy F → ∃ z : X, F ≤ 𝓝 z := Iff.rfl

/-- Equivalent formulation of `IsTVSComplete` via `Filter.Tendsto id F (𝓝 z)`. -/
lemma isTVSComplete_iff_tendsto_id {X : Type*} [AddCommGroup X] [TopologicalSpace X] :
    IsTVSComplete X ↔ ∀ F : Filter X, IsTVSCauchy F → ∃ z : X, Filter.Tendsto id F (𝓝 z) := Iff.rfl

/-- Bridge between `IsTVSComplete X` and `@CompleteSpace X` under
`IsTopologicalAddGroup.rightUniformSpace X`. -/
theorem isTVSComplete_iff_completeSpace {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] :
    IsTVSComplete X ↔ @CompleteSpace X (IsTopologicalAddGroup.rightUniformSpace X) := by
  let u : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  have htop : u.toTopologicalSpace = ‹TopologicalSpace X› := rfl
  exact ⟨fun h ↦ @CompleteSpace.mk X u fun {F} hF ↦ by
      simpa [htop] using h F (isTVSCauchy_iff_cauchy.mpr hF),
    fun h F hF ↦ @CompleteSpace.complete X u h F (isTVSCauchy_iff_cauchy.mp hF)⟩

/-- In a uniform additive group `[UniformSpace X] [IsUniformAddGroup X]`, `IsTVSComplete X`
coincides with `CompleteSpace X`. -/
theorem isTVSComplete_iff_completeSpace_of_isUniformAddGroup {X : Type*} [AddCommGroup X]
    [u : UniformSpace X] [IsUniformAddGroup X] :
    IsTVSComplete X ↔ CompleteSpace X := by
  rw [isTVSComplete_iff_completeSpace]; congr! 1; exact IsUniformAddGroup.rightUniformSpace_eq

/-- Every Cauchy filter `F` in a topological additive group `X` admitting a cluster point `z : X`
converges to `z` (`F ≤ 𝓝 z`). -/
theorem tendsto_of_isTVSCauchy_of_clusterPt {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] {F : Filter X} {z : X} (hF : IsTVSCauchy F)
    (hz : ClusterPt z F) : F ≤ 𝓝 z :=
  @le_nhds_of_cauchy_adhp X (IsTopologicalAddGroup.rightUniformSpace X) F z
    (isTVSCauchy_iff_cauchy.mp hF) hz

/-- A sequence `x : ℕ → X` is a Cauchy sequence over a filter `F` on `ℕ` if the pushforward filter
`Filter.map x F` is a Cauchy filter on `X`. -/
def IsFilterCauchySeq {X : Type*} [AddCommGroup X] [TopologicalSpace X] (F : Filter ℕ)
    (x : ℕ → X) : Prop :=
  IsTVSCauchy (Filter.map x F)

/-- Definitional unfolding of `IsFilterCauchySeq`. -/
lemma isFilterCauchySeq_def {X : Type*} [AddCommGroup X] [TopologicalSpace X] (F : Filter ℕ)
    (x : ℕ → X) :
    IsFilterCauchySeq F x = IsTVSCauchy (Filter.map x F) := rfl

/-- Logical equivalence unfolding `IsFilterCauchySeq`. -/
@[simp, grind =]
lemma isFilterCauchySeq_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X] {F : Filter ℕ}
    {x : ℕ → X} :
    IsFilterCauchySeq F x ↔ IsTVSCauchy (Filter.map x F) := Iff.rfl

/-- If `x` is a Cauchy sequence over `F`, then `F` is proper (`Filter.NeBot`). -/
theorem IsFilterCauchySeq.neBot {X : Type*} [AddCommGroup X] [TopologicalSpace X] {F : Filter ℕ}
    {x : ℕ → X} (hx : IsFilterCauchySeq F x) : F.NeBot :=
  (Filter.map_neBot_iff x).mp hx.1

/-- Explicit zero-neighborhood and image-difference characterization of `IsFilterCauchySeq F x` for
any proper filter `F` on `ℕ`. -/
theorem isFilterCauchySeq_iff_image_sub {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {F : Filter ℕ} [F.NeBot] {x : ℕ → X} :
    IsFilterCauchySeq F x ↔ ∀ U ∈ 𝓝 (0 : X), ∃ B ∈ F, x '' B - x '' B ⊆ U := by
  rw [isFilterCauchySeq_iff, isTVSCauchy_iff]
  refine ⟨fun h U hU ↦ ?_, fun h ↦ ⟨Filter.map_neBot, fun U hU ↦ ?_⟩⟩
  · obtain ⟨A, hA, hAU⟩ := h.2 U hU
    exact ⟨x ⁻¹' A, Filter.mem_map.mp hA, (Set.sub_subset_sub (Set.image_preimage_subset x A)
      (Set.image_preimage_subset x A)).trans hAU⟩
  · obtain ⟨B, hB, hBU⟩ := h U hU
    exact ⟨x '' B, Filter.image_mem_map hB, hBU⟩

/-- Monotonicity of `IsFilterCauchySeq` under filter refinement: if `F₂ ≤ F₁` with `F₂` proper and
`x` is Cauchy over `F₁`, then `x` is Cauchy over `F₂`. -/
theorem IsFilterCauchySeq.mono {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {F₁ F₂ : Filter ℕ} [F₂.NeBot] (h : F₂ ≤ F₁) {x : ℕ → X} (hx : IsFilterCauchySeq F₁ x) :
    IsFilterCauchySeq F₂ x :=
  have : (Filter.map x F₂).NeBot := Filter.map_neBot
  IsTVSCauchy.mono (Filter.map_mono h) hx

/-- Over the Fréchet filter `Filter.atTop` on `ℕ`, `IsFilterCauchySeq Filter.atTop x` coincides with
the classical topological-group Cauchy sequence condition. -/
theorem isFilterCauchySeq_atTop_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {x : ℕ → X} :
    IsFilterCauchySeq Filter.atTop x ↔
      ∀ U ∈ 𝓝 (0 : X), ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, x n - x m ∈ U := by
  rw [isFilterCauchySeq_iff_image_sub]
  refine forall₂_congr fun U _ ↦ ⟨fun ⟨B, hB, hBU⟩ ↦ ?_, fun ⟨N, hN⟩ ↦ ?_⟩
  · obtain ⟨N, hNB⟩ := Filter.mem_atTop_sets.mp hB
    exact ⟨N, fun n hn m hm ↦ hBU
      (Set.sub_mem_sub (Set.mem_image_of_mem x (hNB n hn)) (Set.mem_image_of_mem x (hNB m hm)))⟩
  · refine ⟨Set.Ici N, Filter.Ici_mem_atTop N, ?_⟩
    rintro _ ⟨_, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
    exact hN n hn m hm

/-- Over `Filter.cofinite` on `ℕ`, `IsFilterCauchySeq Filter.cofinite x` coincides with
`IsFilterCauchySeq Filter.atTop x`. -/
theorem isFilterCauchySeq_cofinite_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {x : ℕ → X} :
    IsFilterCauchySeq Filter.cofinite x ↔ IsFilterCauchySeq Filter.atTop x := by
  rw [Nat.cofinite_eq_atTop]

/-- Bridge between `IsFilterCauchySeq Filter.atTop x` and `CauchySeq x` under
`IsTopologicalAddGroup.rightUniformSpace X`. -/
theorem isFilterCauchySeq_atTop_iff_cauchySeq {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] {x : ℕ → X} :
    IsFilterCauchySeq Filter.atTop x ↔
      @CauchySeq X ℕ (IsTopologicalAddGroup.rightUniformSpace X) _ x :=
  isTVSCauchy_iff_cauchy

/-- In a uniform additive group `[UniformSpace X] [IsUniformAddGroup X]`,
`IsFilterCauchySeq Filter.atTop x` coincides with `CauchySeq x`. -/
theorem isFilterCauchySeq_atTop_iff_cauchySeq_of_isUniformAddGroup {X : Type*} [AddCommGroup X]
    [UniformSpace X] [IsUniformAddGroup X] {x : ℕ → X} :
    IsFilterCauchySeq Filter.atTop x ↔ CauchySeq x :=
  isTVSCauchy_iff_cauchy_of_isUniformAddGroup

/-- A topological additive group `X` is complete over a filter `F` on `ℕ` (`IsCompleteOver F X`) if
every Cauchy sequence over `F` in `X` converges along `F` to a limit in `X`. -/
def IsCompleteOver (F : Filter ℕ) (X : Type*) [AddCommGroup X] [TopologicalSpace X] : Prop :=
  ∀ x : ℕ → X, IsFilterCauchySeq F x → ∃ y : X, Filter.Tendsto x F (𝓝 y)

/-- Definitional unfolding of `IsCompleteOver`. -/
lemma isCompleteOver_def (F : Filter ℕ) (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    IsCompleteOver F X =
      (∀ x : ℕ → X, IsFilterCauchySeq F x → ∃ y : X, Filter.Tendsto x F (𝓝 y)) := rfl

/-- Logical equivalence unfolding `IsCompleteOver`. -/
@[grind =]
lemma isCompleteOver_iff {F : Filter ℕ} {X : Type*} [AddCommGroup X] [TopologicalSpace X] :
    IsCompleteOver F X ↔
      ∀ x : ℕ → X, IsFilterCauchySeq F x → ∃ y : X, Filter.Tendsto x F (𝓝 y) := Iff.rfl

/-- Sequential completeness of a topological additive group `X`, defined as completeness over the
Fréchet filter `Filter.atTop` on `ℕ`. -/
def IsSeqCompleteTVS (X : Type*) [AddCommGroup X] [TopologicalSpace X] : Prop :=
  IsCompleteOver Filter.atTop X

/-- Definitional unfolding of `IsSeqCompleteTVS`. -/
lemma isSeqCompleteTVS_def (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    IsSeqCompleteTVS X = IsCompleteOver Filter.atTop X := rfl

/-- Logical equivalence unfolding `IsSeqCompleteTVS`. -/
@[simp, grind =]
lemma isSeqCompleteTVS_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X] :
    IsSeqCompleteTVS X ↔ IsCompleteOver Filter.atTop X := Iff.rfl

/-- Completeness over `Filter.cofinite` on `ℕ` coincides with sequential completeness
`IsSeqCompleteTVS X`. -/
theorem isCompleteOver_cofinite_iff_isSeqCompleteTVS {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] :
    IsCompleteOver Filter.cofinite X ↔ IsSeqCompleteTVS X := by
  rw [Nat.cofinite_eq_atTop, isSeqCompleteTVS_iff]

/-- Bridge between `IsSeqCompleteTVS X` and convergence of all `CauchySeq` sequences under
`IsTopologicalAddGroup.rightUniformSpace X`. -/
theorem isSeqCompleteTVS_iff_seqComplete {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] :
    IsSeqCompleteTVS X ↔
      ∀ x : ℕ → X, @CauchySeq X ℕ (IsTopologicalAddGroup.rightUniformSpace X) _ x →
        ∃ y : X, Filter.Tendsto x Filter.atTop (𝓝 y) :=
  forall_congr' fun _ ↦ imp_congr_left isFilterCauchySeq_atTop_iff_cauchySeq

/-- In a uniform additive group `[UniformSpace X] [IsUniformAddGroup X]`, `IsSeqCompleteTVS X` is
equivalent to convergence of all `CauchySeq` sequences. -/
theorem isSeqCompleteTVS_iff_seqComplete_of_isUniformAddGroup {X : Type*} [AddCommGroup X]
    [UniformSpace X] [IsUniformAddGroup X] :
    IsSeqCompleteTVS X ↔
      ∀ x : ℕ → X, CauchySeq x → ∃ y : X, Filter.Tendsto x Filter.atTop (𝓝 y) :=
  forall_congr' fun _ ↦ imp_congr_left isFilterCauchySeq_atTop_iff_cauchySeq_of_isUniformAddGroup

/-! ### Section 3: Permanence properties of completeness over filters -/

/-- Every complete topological additive group is complete over every filter `F` on `ℕ` (and in
particular over every free filter on `ℕ`). -/
theorem IsTVSComplete.isCompleteOver {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (hX : IsTVSComplete X) (F : Filter ℕ) : IsCompleteOver F X :=
  fun x hx ↦ hX (Filter.map x F) hx

/-- Every complete topological additive group is sequentially complete. -/
theorem IsTVSComplete.isSeqCompleteTVS {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (hX : IsTVSComplete X) : IsSeqCompleteTVS X :=
  hX.isCompleteOver Filter.atTop

/-- Cluster-point criterion for completeness over a filter: `X` is complete over `F` if and only if
every Cauchy sequence over `F` in `X` has a cluster point along `F`. -/
theorem isCompleteOver_iff_forall_clusterPt {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] {F : Filter ℕ} :
    IsCompleteOver F X ↔ ∀ x : ℕ → X, IsFilterCauchySeq F x → ∃ y : X, MapClusterPt y F x := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have : F.NeBot := hx.neBot
    exact let ⟨y, hy⟩ := h x hx; ⟨y, hy.mapClusterPt⟩
  · exact let ⟨y, hy⟩ := h x hx; ⟨y, tendsto_of_isTVSCauchy_of_clusterPt hx hy⟩

/-- Downward filter-refinement permanence of completeness over filters: if `F₂` is a proper filter
on `ℕ` refining `F₁` (`F₂ ≤ F₁`, meaning `F₁.sets ⊆ F₂.sets` as set families) and `X` is complete
over `F₂`, then `X` is complete over `F₁`. -/
theorem IsCompleteOver.of_le {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] {F₁ F₂ : Filter ℕ} [F₂.NeBot] (h : F₂ ≤ F₁)
    (hX : IsCompleteOver F₂ X) : IsCompleteOver F₁ X := by
  rw [isCompleteOver_iff_forall_clusterPt]
  intro x hx
  obtain ⟨y, hy⟩ := hX x (hx.mono h)
  exact ⟨y, hy.mapClusterPt.mono (Filter.map_mono h)⟩

/-- Pushforward permanence of completeness over filters: if `X` is complete over `F` and
`f : ℕ → ℕ`, then `X` is complete over `Filter.map f F`. -/
theorem IsCompleteOver.map {X : Type*} [AddCommGroup X] [TopologicalSpace X] {F : Filter ℕ}
    (f : ℕ → ℕ) (hX : IsCompleteOver F X) : IsCompleteOver (Filter.map f F) X := by
  intro x hx
  rw [IsFilterCauchySeq, Filter.map_map] at hx
  obtain ⟨y, hy⟩ := hX (x ∘ f) hx
  exact ⟨y, Filter.tendsto_map'_iff.mpr hy⟩

/-- Pullback permanence of completeness over filters under an injective map: if `f : ℕ → ℕ` is
injective and `X` is complete over `Filter.map f F`, then `X` is complete over `F`. -/
theorem IsCompleteOver.of_map_of_injective {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {F : Filter ℕ} {f : ℕ → ℕ} (hf : Function.Injective f)
    (hX : IsCompleteOver (Filter.map f F) X) : IsCompleteOver F X := by
  classical
  have hmap : Filter.map (Function.invFun f) (Filter.map f F) = F := by
    rw [Filter.map_map, (Function.leftInverse_invFun hf).comp_eq_id, Filter.map_id]
  exact hmap ▸ hX.map (Function.invFun f)

/-! ### Section 3: Equivalence of completeness notions in first-countable spaces -/

/-- In a topological additive group, `FirstCountableTopology X` is equivalent to `𝓝 (0 : X)` being
countably generated. -/
theorem firstCountableTopology_iff_nhds_zero_isCountablyGenerated (X : Type*) [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] :
    FirstCountableTopology X ↔ (𝓝 (0 : X)).IsCountablyGenerated := by
  refine ⟨fun h ↦ h.nhds_generated_countable 0, fun h0 ↦ ⟨fun x ↦ ?_⟩⟩
  have heq : 𝓝 x = Filter.comap (fun y : X ↦ y - x) (𝓝 (0 : X)) := by
    simpa [sub_self] using (Homeomorph.subRight x).nhds_eq_comap x
  exact heq ▸ Filter.comap.isCountablyGenerated (𝓝 (0 : X)) (fun y : X ↦ y - x)

/-- For a topological additive group `X` possessing a countable neighborhood basis at `0`, the
following four assertions are equivalent:
1. `X` is complete (`IsTVSComplete X`);
2. `X` is complete over every free filter `F` on `ℕ`;
3. `X` is complete over some free filter `F` on `ℕ`;
4. `X` is sequentially complete (`IsSeqCompleteTVS X`). -/
theorem isTVSComplete_tfae_of_nhds_zero_isCountablyGenerated (X : Type*) [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [(𝓝 (0 : X)).IsCountablyGenerated] :
    List.TFAE
      [IsTVSComplete X,
       ∀ F : Filter ℕ, F.IsFree → IsCompleteOver F X,
       ∃ F : Filter ℕ, F.IsFree ∧ IsCompleteOver F X,
       IsSeqCompleteTVS X] := by
  tfae_have 1 → 2 := fun hX F _ ↦ hX.isCompleteOver F
  tfae_have 2 → 3 := fun h ↦ ⟨Filter.atTop, Filter.isFree_atTop, h Filter.atTop Filter.isFree_atTop⟩
  tfae_have 3 → 4 := fun ⟨F, hF_free, hF_compl⟩ ↦
    have : F.NeBot := hF_free.neBot
    hF_compl.of_le hF_free.le_atTop
  tfae_have 4 → 1 := fun hseq ↦ by
    let u : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
    have hcg : (@uniformity X u).IsCountablyGenerated :=
      Filter.comap.isCountablyGenerated (𝓝 (0 : X)) (fun p : X × X ↦ p.2 + (-p.1))
    exact isTVSComplete_iff_completeSpace.mpr
      (@UniformSpace.complete_of_cauchySeq_tendsto X u hcg
        (isSeqCompleteTVS_iff_seqComplete.mp hseq))
  tfae_finish

/-- For a first-countable topological additive group `X`, the following four assertions are
equivalent: (1) `IsTVSComplete X`; (2) `∀ F, F.IsFree → IsCompleteOver F X`;
(3) `∃ F, F.IsFree ∧ IsCompleteOver F X`; (4) `IsSeqCompleteTVS X`. -/
theorem isTVSComplete_tfae_of_firstCountable (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [FirstCountableTopology X] :
    List.TFAE [IsTVSComplete X, ∀ F : Filter ℕ, F.IsFree → IsCompleteOver F X,
      ∃ F : Filter ℕ, F.IsFree ∧ IsCompleteOver F X, IsSeqCompleteTVS X] :=
  isTVSComplete_tfae_of_nhds_zero_isCountablyGenerated X

/-- In a first-countable topological additive group, completeness coincides with sequential
completeness. -/
theorem isTVSComplete_iff_isSeqCompleteTVS {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [FirstCountableTopology X] :
    IsTVSComplete X ↔ IsSeqCompleteTVS X :=
  (isTVSComplete_tfae_of_firstCountable X).out 1 4

/-- In a first-countable topological additive group, completeness is equivalent to completeness over
every free filter on `ℕ`. -/
theorem isTVSComplete_iff_forall_isFree_isCompleteOver {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [FirstCountableTopology X] :
    IsTVSComplete X ↔ ∀ F : Filter ℕ, F.IsFree → IsCompleteOver F X :=
  (isTVSComplete_tfae_of_firstCountable X).out 1 2

/-- In a first-countable topological additive group, completeness is equivalent to completeness over
at least one free filter on `ℕ`. -/
theorem isTVSComplete_iff_exists_isFree_isCompleteOver {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [FirstCountableTopology X] :
    IsTVSComplete X ↔ ∃ F : Filter ℕ, F.IsFree ∧ IsCompleteOver F X :=
  (isTVSComplete_tfae_of_firstCountable X).out 1 3

/-! ### Section 1 & 3 Bridge: Modulus-statistical Cauchyness and normed-space equivalence -/

/-- For an unbounded modulus function `f`, a sequence `x : ℕ → X` in a seminormed additive group is
`f`-statistically Cauchy if and only if `x` is a Cauchy sequence over `modulusFilter f hf`. -/
theorem isModulusStatCauchy_iff_isFilterCauchySeq {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsUnboundedModulus f) {X : Type*} [SeminormedAddCommGroup X] {x : ℕ → X} :
    IsModulusStatCauchy f x ↔ IsFilterCauchySeq (modulusFilter f hf) x := by
  rw [isFilterCauchySeq_iff_image_sub]
  refine ⟨fun hx U hU ↦ ?_, fun hx ε hε ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨m, hm⟩ := hx (ε / 3) (by positivity)
    let B : Set ℕ := {n : ℕ | ‖x n - x m‖ ≤ ε / 3}
    have hB : B ∈ modulusFilter f hf := by
      rw [mem_modulusFilter_iff]
      have hcompl : Bᶜ = {n : ℕ | ε / 3 < ‖x n - x m‖} := by ext n; simp [B, not_le]
      rwa [hcompl]
    refine ⟨B, hB, ?_⟩
    rintro _ ⟨_, ⟨n₁, hn₁, rfl⟩, _, ⟨n₂, hn₂, rfl⟩, rfl⟩
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    rw [Set.mem_ofPred_eq] at hn₁ hn₂
    have htri : ‖x n₁ - x n₂‖ ≤ ‖x n₁ - x m‖ + ‖x n₂ - x m‖ := by
      simpa only [sub_sub_sub_cancel_right] using norm_sub_le (x n₁ - x m) (x n₂ - x m)
    linarith
  · obtain ⟨B, hB, hBU⟩ := hx (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
    obtain ⟨m, hmB⟩ := Filter.nonempty_of_mem hB
    refine ⟨m, (mem_modulusFilter_iff.mp hB).mono_zero hf.isModulusFunction fun n hn ↦ ?_⟩
    rw [Set.mem_ofPred_eq] at hn
    intro hnB
    have hdiff : x n - x m ∈ Metric.ball (0 : X) ε :=
      hBU (Set.sub_mem_sub (Set.mem_image_of_mem x hnB) (Set.mem_image_of_mem x hmB))
    rw [Metric.mem_ball, dist_zero_right] at hdiff
    exact not_lt_of_ge hn.le hdiff

/-- At the identity modulus `id`, classical statistical Cauchyness `Filter.IsStatisticallyCauchy x`
is equivalent to `IsFilterCauchySeq statisticalFilter x`. -/
theorem isStatisticallyCauchy_iff_isFilterCauchySeq_statisticalFilter {X : Type*}
    [SeminormedAddCommGroup X] {x : ℕ → X} :
    Filter.IsStatisticallyCauchy x ↔ IsFilterCauchySeq statisticalFilter x := by
  rw [← isModulusStatCauchy_id_iff,
    isModulusStatCauchy_iff_isFilterCauchySeq Filter.isUnboundedModulus_id, modulusFilter_id]

/-- For an unbounded modulus function `f`, a seminormed additive group `X` is `f`-complete if and
only if `X` is complete over `modulusFilter f hf`. -/
theorem isModulusComplete_iff_isCompleteOver {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsUnboundedModulus f)
    (X : Type*) [SeminormedAddCommGroup X] :
    IsModulusComplete f X ↔ IsCompleteOver (modulusFilter f hf) X :=
  forall_congr' fun _ ↦ imp_congr (isModulusStatCauchy_iff_isFilterCauchySeq hf)
    (exists_congr fun _ ↦ isModulusStatLimit_iff_tendsto hf)

/-- **Aizpuru–Listán-García–Rambla-Barreno Modulus-Completeness Equivalence**: for any seminormed or
normed additive group `X`, completeness (`CompleteSpace X`), `f`-completeness for every unbounded
modulus `f`, and `f`-completeness for at least one unbounded modulus `f` are equivalent. -/
theorem completeSpace_isModulusComplete_tfae (X : Type*) [SeminormedAddCommGroup X] :
    List.TFAE [CompleteSpace X,
      ∀ f : ℝ≥0 → ℝ≥0, Filter.IsUnboundedModulus f → IsModulusComplete f X,
      ∃ f : ℝ≥0 → ℝ≥0, Filter.IsUnboundedModulus f ∧ IsModulusComplete f X] := by
  tfae_have 1 → 2 := fun hX f hf ↦ (isModulusComplete_iff_isCompleteOver hf X).mpr
    ((isTVSComplete_iff_completeSpace_of_isUniformAddGroup.mpr hX).isCompleteOver
      (modulusFilter f hf))
  tfae_have 2 → 3 := fun h ↦
    ⟨id, Filter.isUnboundedModulus_id, h id Filter.isUnboundedModulus_id⟩
  tfae_have 3 → 1 := fun ⟨f, hf, hcompl⟩ ↦
    isTVSComplete_iff_completeSpace_of_isUniformAddGroup.mp
      (isTVSComplete_iff_exists_isFree_isCompleteOver.mpr
        ⟨modulusFilter f hf, isFree_modulusFilter f hf,
          (isModulusComplete_iff_isCompleteOver hf X).mp hcompl⟩)
  tfae_finish

/-- A seminormed or normed additive group is complete if and only if it is `f`-complete for every
unbounded modulus function `f`. -/
theorem completeSpace_iff_forall_isModulusComplete {X : Type*} [SeminormedAddCommGroup X] :
    CompleteSpace X ↔ ∀ f : ℝ≥0 → ℝ≥0, Filter.IsUnboundedModulus f → IsModulusComplete f X :=
  (completeSpace_isModulusComplete_tfae X).out 1 2

/-- A seminormed or normed additive group is complete if and only if it is `f`-complete for at least
one unbounded modulus function `f`. -/
theorem completeSpace_iff_exists_isModulusComplete {X : Type*} [SeminormedAddCommGroup X] :
    CompleteSpace X ↔ ∃ f : ℝ≥0 → ℝ≥0, Filter.IsUnboundedModulus f ∧ IsModulusComplete f X :=
  (completeSpace_isModulusComplete_tfae X).out 1 3

/-! ### Sharpness of injectivity and concrete non-vacuity witnesses -/

/-- Every topological additive group is complete over every principal filter `pure n₀` on `ℕ`. -/
theorem isCompleteOver_pure (X : Type*) [AddCommGroup X] [TopologicalSpace X] (n₀ : ℕ) :
    IsCompleteOver (pure n₀) X := fun x _ ↦ ⟨x n₀, tendsto_pure_nhds x n₀⟩

/-- Pushing `Filter.atTop` forward along a constant map `fun _ ↦ n₀` yields a principal filter over
which every topological additive group is complete. -/
theorem isCompleteOver_map_const_atTop (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    (n₀ : ℕ) : IsCompleteOver (Filter.map (fun _ : ℕ ↦ n₀) Filter.atTop) X := by
  rw [Filter.map_const]; exact isCompleteOver_pure X n₀

/-- The normed field `ℚ` of rational numbers is not complete. -/
theorem not_completeSpace_rat : ¬ CompleteSpace ℚ := by
  intro hQ
  have hcl : IsClosed (Set.range ((↑) : ℚ → ℝ)) :=
    ((completeSpace_iff_isComplete_range
      Rat.isUniformEmbedding_coe_real.isUniformInducing).mp hQ).isClosed
  have huniv : Set.range ((↑) : ℚ → ℝ) = Set.univ :=
    hcl.closure_eq ▸ Rat.denseRange_cast.closure_eq
  exact irrational_sqrt_two (huniv ▸ Set.mem_univ (Real.sqrt 2))

/-- `ℚ` is not complete as a topological additive group (`¬ IsTVSComplete ℚ`). -/
theorem not_isTVSComplete_rat : ¬ IsTVSComplete ℚ :=
  fun h ↦ not_completeSpace_rat (isTVSComplete_iff_completeSpace_of_isUniformAddGroup.mp h)

/-- `ℚ` is not sequentially complete (`¬ IsCompleteOver Filter.atTop ℚ`). -/
theorem not_isCompleteOver_atTop_rat : ¬ IsCompleteOver Filter.atTop ℚ :=
  fun h ↦ not_isTVSComplete_rat (isTVSComplete_iff_isSeqCompleteTVS.mpr h)

/-- `ℚ` is not complete over `statisticalFilter`. -/
theorem not_isCompleteOver_statisticalFilter_rat : ¬ IsCompleteOver statisticalFilter ℚ :=
  fun h ↦ not_isTVSComplete_rat (isTVSComplete_iff_exists_isFree_isCompleteOver.mpr
    ⟨statisticalFilter, isFree_statisticalFilter, h⟩)

/-- For every unbounded modulus function `f`, `ℚ` is not `f`-complete. -/
theorem not_isModulusComplete_rat {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsUnboundedModulus f) :
    ¬ IsModulusComplete f ℚ :=
  fun h ↦ not_completeSpace_rat (completeSpace_iff_exists_isModulusComplete.mpr ⟨f, hf, h⟩)

/-- Sharpness of injectivity in `IsCompleteOver.of_map_of_injective`: for the constant map
`fun _ : ℕ ↦ 0` and `F = Filter.atTop`, `ℚ` is complete over `Filter.map (fun _ ↦ 0) Filter.atTop`
even though `¬ IsCompleteOver Filter.atTop ℚ`. -/
theorem isCompleteOver_map_const_zero_atTop_rat :
    IsCompleteOver (Filter.map (fun _ : ℕ ↦ 0) Filter.atTop) ℚ ∧
      ¬ IsCompleteOver Filter.atTop ℚ :=
  ⟨isCompleteOver_map_const_atTop ℚ 0, not_isCompleteOver_atTop_rat⟩

/-- Non-vacuity witness on `ℝ`: `ℝ` is complete (`IsTVSComplete ℝ`). -/
theorem isTVSComplete_real : IsTVSComplete ℝ :=
  isTVSComplete_iff_completeSpace_of_isUniformAddGroup.mpr inferInstance

/-- Non-vacuity witness on `ℝ`: `ℝ` is `f`-complete for every unbounded modulus function `f`. -/
theorem isModulusComplete_real (f : ℝ≥0 → ℝ≥0) (hf : Filter.IsUnboundedModulus f) :
    IsModulusComplete f ℝ :=
  completeSpace_iff_forall_isModulusComplete.mp inferInstance f hf

end Papers.arxiv_2106_15192

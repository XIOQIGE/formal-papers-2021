module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Topology.Sequences

/-!
# Coercivity, Minimizer Compactness, and Lyapunov Energy-Level Stability

This module develops the abstract topological and metric-space Lyapunov stability framework for
continuous coercive energy functionals `E : X → ℝ` on metric (and topological/pseudometric) spaces:

1. **Coercivity (`IsCoercive`) and global minimizers (`argminSet`)**: compactness of all closed
   sublevel sets `{x : X | E x ≤ h}`, full definitional and membership API, and `[Nontrivial]`
   positive and negative witnesses on `ℝ` (`x ↦ x ^ 2`, `fun _ ↦ 0`, `id`).
2. **Attainment and compactness of minimizers**: for a continuous coercive functional `E`,
   `argminSet E` is compact (and nonempty whenever `X` is nonempty).
3. **Lyapunov energy-level sandwich and stability**: for any `ε > 0`, there exist `δ > 0` and
   `h : ℝ` such that `Metric.thickening δ (argminSet E) ⊆ {x : X | E x < h}` and
   `{x : X | E x < h} ⊆ Metric.thickening ε (argminSet E)` (with the `Metric.infDist` equivalence
   handled cleanly including the empty-space edge case), yielding uniform Lyapunov stability of
   energy-nonincreasing trajectories and precompactness / convergence to `argminSet E` for
   bounded-energy trajectories and minimizing sequences.

## Main declarations

* `Papers.«arxiv-2107.11718».IsCoercive`, `Papers.«arxiv-2107.11718».isCoercive_def`,
  `Papers.«arxiv-2107.11718».isCoercive_iff`,
  `Papers.«arxiv-2107.11718».isCoercive_of_le_of_continuous`,
  `Papers.«arxiv-2107.11718».isCoercive_of_compactSpace`,
  `Papers.«arxiv-2107.11718».isCoercive_sq`,
  `Papers.«arxiv-2107.11718».not_isCoercive_const_zero`,
  `Papers.«arxiv-2107.11718».exists_isCoercive_real`,
  `Papers.«arxiv-2107.11718».exists_not_isCoercive_real`,
  `Papers.«arxiv-2107.11718».exists_continuous_isCoercive_real`.
* `Papers.«arxiv-2107.11718».argminSet`, `Papers.«arxiv-2107.11718».argminSet_def`,
  `Papers.«arxiv-2107.11718».mem_argminSet_iff`,
  `Papers.«arxiv-2107.11718».mem_argminSet_iff_isMinOn`,
  `Papers.«arxiv-2107.11718».eq_of_mem_argminSet`,
  `Papers.«arxiv-2107.11718».argminSet_eq_sublevel`,
  `Papers.«arxiv-2107.11718».sInf_range_eq_of_mem_argminSet`,
  `Papers.«arxiv-2107.11718».isClosed_argminSet`,
  `Papers.«arxiv-2107.11718».Continuous.mem_argminSet_of_mapClusterPt`,
  `Papers.«arxiv-2107.11718».argminSet_sq`, `Papers.«arxiv-2107.11718».argminSet_id_real`.
* `Papers.«arxiv-2107.11718».IsCoercive.argminSet_nonempty`,
  `Papers.«arxiv-2107.11718».IsCoercive.isCompact_argminSet`,
  `Papers.«arxiv-2107.11718».IsCoercive.bddBelow_range`.
* `Papers.«arxiv-2107.11718».IsCoercive.thickening_argminSet_eq_setOf_infDist_lt`,
  `Papers.«arxiv-2107.11718».IsCoercive.exists_thickening_argminSet_subset`,
  `Papers.«arxiv-2107.11718».IsCoercive.exists_infDist_argminSet_subset`,
  `Papers.«arxiv-2107.11718».IsCoercive.lyapunov_stability`,
  `Papers.«arxiv-2107.11718».IsCoercive.lyapunov_stability_infDist`,
  `Papers.«arxiv-2107.11718».IsCoercive.isCompact_closure_image_trajectory`,
  `Papers.«arxiv-2107.11718».IsCoercive.exists_subseq_tendsto_of_bddAbove`,
  `Papers.«arxiv-2107.11718».IsCoercive.exists_subseq_tendsto_trajectory`,
  `Papers.«arxiv-2107.11718».IsCoercive.exists_subseq_tendsto_mem_argminSet`,
  `Papers.«arxiv-2107.11718».IsCoercive.tendsto_thickening_argminSet`,
  `Papers.«arxiv-2107.11718».IsCoercive.tendsto_infDist_argminSet`.

## Source correspondence

* `main.tex`:
  - Section 4, coercivity definition (lines 1011–1012): `Papers.«arxiv-2107.11718».IsCoercive`.
  - Section 4, Lemma 4.3 (`\label{L:Lyapunov}`, lines 1013–1032):
    `Papers.«arxiv-2107.11718».IsCoercive.argminSet_nonempty`,
    `Papers.«arxiv-2107.11718».IsCoercive.isCompact_argminSet`,
    `Papers.«arxiv-2107.11718».IsCoercive.exists_thickening_argminSet_subset`,
    `Papers.«arxiv-2107.11718».IsCoercive.exists_infDist_argminSet_subset`,
    `Papers.«arxiv-2107.11718».IsCoercive.lyapunov_stability`,
    `Papers.«arxiv-2107.11718».IsCoercive.lyapunov_stability_infDist`,
    `Papers.«arxiv-2107.11718».IsCoercive.exists_subseq_tendsto_mem_argminSet`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2107_11718

/-! ### Coercivity and Global Minimizer Sets -/

section Definitions

/-- A real-valued function `E : X → ℝ` on a topological space is *coercive* if every closed
sublevel set `{x : X | E x ≤ h}` (`h : ℝ`) is compact. -/
def IsCoercive {X : Type*} [TopologicalSpace X] (E : X → ℝ) : Prop :=
  ∀ h : ℝ, IsCompact {x : X | E x ≤ h}

/-- Definitional unfolding of `IsCoercive`. -/
theorem isCoercive_def {X : Type*} [TopologicalSpace X] (E : X → ℝ) :
    IsCoercive E = ∀ h : ℝ, IsCompact {x : X | E x ≤ h} := by
  rw [IsCoercive]

/-- Characterization of `IsCoercive` by compactness of closed sublevel sets. -/
@[simp, grind =]
theorem isCoercive_iff {X : Type*} [TopologicalSpace X] {E : X → ℝ} :
    IsCoercive E ↔ ∀ h : ℝ, IsCompact {x : X | E x ≤ h} := by
  rw [IsCoercive]

/-- A continuous function bounded below by a coercive function is itself coercive. -/
theorem isCoercive_of_le_of_continuous {X : Type*} [TopologicalSpace X] {E₁ E₂ : X → ℝ}
    (hC : IsCoercive E₁) (hE₂ : Continuous E₂) (hle : ∀ x : X, E₁ x ≤ E₂ x) :
    IsCoercive E₂ := by
  intro h
  refine (hC h).of_isClosed_subset (isClosed_le hE₂ continuous_const) ?_
  intro x hx
  exact (hle x).trans hx

/-- Every continuous real-valued function on a compact topological space is coercive. -/
theorem isCoercive_of_compactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {E : X → ℝ} (hE : Continuous E) : IsCoercive E :=
  fun _ ↦ (isClosed_le hE continuous_const).isCompact

/-- The set of global minimizers of a real-valued function `E : X → ℝ`. -/
def argminSet {X : Type*} (E : X → ℝ) : Set X :=
  {x : X | ∀ y : X, E x ≤ E y}

/-- Definitional unfolding of `argminSet`. -/
theorem argminSet_def {X : Type*} (E : X → ℝ) :
    argminSet E = {x : X | ∀ y : X, E x ≤ E y} := by
  rw [argminSet]

/-- Membership characterization for `argminSet`. -/
@[simp, grind =]
theorem mem_argminSet_iff {X : Type*} {E : X → ℝ} {x : X} :
    x ∈ argminSet E ↔ ∀ y : X, E x ≤ E y := by
  rw [argminSet]; rfl

/-- Membership in `argminSet E` is equivalent to `IsMinOn E Set.univ x`. -/
theorem mem_argminSet_iff_isMinOn {X : Type*} {E : X → ℝ} {x : X} :
    x ∈ argminSet E ↔ IsMinOn E Set.univ x := by
  simp [isMinOn_univ_iff]

/-- Any two points in `argminSet E` achieve the same value of `E`. -/
theorem eq_of_mem_argminSet {X : Type*} {E : X → ℝ} {x₁ x₂ : X}
    (hx₁ : x₁ ∈ argminSet E) (hx₂ : x₂ ∈ argminSet E) : E x₁ = E x₂ :=
  le_antisymm (hx₁ x₂) (hx₂ x₁)

/-- Given a global minimizer `x₀ ∈ argminSet E`, the global minimizer set coincides with the
sublevel set `{x : X | E x ≤ E x₀}`. -/
theorem argminSet_eq_sublevel {X : Type*} {E : X → ℝ} {x₀ : X} (hx₀ : x₀ ∈ argminSet E) :
    argminSet E = {x : X | E x ≤ E x₀} := by
  ext x
  exact ⟨fun hx ↦ hx x₀, fun hx y ↦ hx.trans (hx₀ y)⟩

/-- Given a global minimizer `x₀ ∈ argminSet E`, the infimum of `Set.range E` equals `E x₀`. -/
theorem sInf_range_eq_of_mem_argminSet {X : Type*} {E : X → ℝ} {x₀ : X}
    (hx₀ : x₀ ∈ argminSet E) : sInf (Set.range E) = E x₀ :=
  IsLeast.csInf_eq ⟨⟨x₀, rfl⟩, forall_mem_range.mpr hx₀⟩

/-- The global minimizer set of a continuous real-valued function is closed. -/
theorem isClosed_argminSet {X : Type*} [TopologicalSpace X] {E : X → ℝ}
    (hE : Continuous E) : IsClosed (argminSet E) := by
  have hEq : argminSet E = ⋂ y : X, {x : X | E x ≤ E y} := by
    ext x
    simp
  rw [hEq]
  exact isClosed_iInter fun y ↦ isClosed_le hE continuous_const

/-- Every cluster point of a net or sequence whose `E`-values converge to the global minimum
belongs to `argminSet E`. -/
theorem Continuous.mem_argminSet_of_mapClusterPt {X ι : Type*} [TopologicalSpace X]
    {E : X → ℝ} (hE : Continuous E) {l : Filter ι} {u : ι → X} {x₀ : X}
    (hx₀ : x₀ ∈ argminSet E) (hLim : Tendsto (fun i ↦ E (u i)) l (𝓝 (E x₀)))
    {a : X} (ha : MapClusterPt a l u) : a ∈ argminSet E := by
  have hClusterE : MapClusterPt (E a) l (fun i ↦ E (u i)) :=
    ha.continuousAt_comp hE.continuousAt
  have hNeBot : NeBot (𝓝 (E a) ⊓ 𝓝 (E x₀)) := (hClusterE.clusterPt.mono hLim).neBot
  have hEq : E a = E x₀ := eq_of_nhds_neBot hNeBot
  exact mem_argminSet_iff.mpr fun y ↦ hEq.le.trans (hx₀ y)

end Definitions

/-! ### `[Nontrivial]` Witnesses on `ℝ` -/

section Witnesses

/-- Positive witness: `x ↦ x ^ 2` is coercive on `ℝ`. -/
theorem isCoercive_sq : IsCoercive (fun x : ℝ ↦ x ^ 2) := by
  intro h
  refine (isCompact_Icc (a := -max 1 h) (b := max 1 h)).of_isClosed_subset
    (isClosed_le (continuous_pow 2) continuous_const) fun x hx ↦ ?_
  have hx_abs : |x| ≤ max 1 h := by
    rcases le_or_gt |x| 1 with hx1 | hx1
    · exact hx1.trans (le_max_left 1 h)
    · have hsq : |x| ≤ x ^ 2 := by
        calc |x| = 1 * |x| := (one_mul _).symm
          _ ≤ |x| * |x| := by gcongr
          _ = x ^ 2 := by rw [← sq, sq_abs]
      exact (hsq.trans hx).trans (le_max_right 1 h)
  exact abs_le.mp hx_abs

/-- Negative witness: the constant `0` function is not coercive on `ℝ`. -/
theorem not_isCoercive_const_zero : ¬ IsCoercive (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro hC
  have hUniv : {x : ℝ | (0 : ℝ) ≤ 0} = univ := by
    ext x
    simp
  have hComp : IsCompact (univ : Set ℝ) := hUniv ▸ hC 0
  exact not_compactSpace_iff.mpr (by infer_instance) (isCompact_univ_iff.mp hComp)

/-- Non-vacuity witness on `ℝ`: there exists a coercive real-valued function. -/
theorem exists_isCoercive_real : ∃ E : ℝ → ℝ, IsCoercive E :=
  ⟨fun x ↦ x ^ 2, isCoercive_sq⟩

/-- Non-tautology witness on `ℝ`: there exists a non-coercive real-valued function. -/
theorem exists_not_isCoercive_real : ∃ E : ℝ → ℝ, ¬ IsCoercive E :=
  ⟨fun _ ↦ 0, not_isCoercive_const_zero⟩

/-- Active witness on `ℝ`: there exists a continuous coercive real-valued function, witnessing
non-vacuity of the hypotheses for minimizer attainment and Lyapunov stability. -/
theorem exists_continuous_isCoercive_real : ∃ E : ℝ → ℝ, Continuous E ∧ IsCoercive E :=
  ⟨fun x ↦ x ^ 2, continuous_pow 2, isCoercive_sq⟩

/-- The global minimizer set of `x ↦ x ^ 2` on `ℝ` is `{0}`. -/
theorem argminSet_sq : argminSet (fun x : ℝ ↦ x ^ 2) = {0} := by
  ext x
  simp only [mem_argminSet_iff, mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx y ↦ ?_⟩
  · have hle : x ^ 2 ≤ 0 := by simpa using hx 0
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg x))
  · subst hx
    simpa using sq_nonneg y

/-- Sharpness witness without coercivity: `id : ℝ → ℝ` is continuous yet has empty
`argminSet`. -/
theorem argminSet_id_real : argminSet (id : ℝ → ℝ) = ∅ := by
  ext x
  simp only [mem_argminSet_iff, id_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
  exact ⟨x - 1, sub_one_lt x⟩

end Witnesses

/-! ### Attainment and Compactness of Minimizers -/

section Attainment

/-- A continuous coercive function on a nonempty topological space attains its global minimum. -/
theorem IsCoercive.argminSet_nonempty {X : Type*} [TopologicalSpace X] [Nonempty X]
    {E : X → ℝ} (hC : IsCoercive E) (hE : Continuous E) : (argminSet E).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hK_comp : IsCompact {x : X | E x ≤ E x₀} := hC (E x₀)
  have hK_ne : ({x : X | E x ≤ E x₀}).Nonempty := ⟨x₀, show E x₀ ≤ E x₀ from le_rfl⟩
  obtain ⟨xMin, hxMin_mem, hxMin_le⟩ := hK_comp.exists_isMinOn hK_ne hE.continuousOn
  refine ⟨xMin, mem_argminSet_iff.mpr fun y ↦ ?_⟩
  by_cases hy : y ∈ {x : X | E x ≤ E x₀}
  · exact hxMin_le hy
  · have hx₀_lt : E x₀ < E y := lt_of_not_ge hy
    exact (hxMin_le (show E x₀ ≤ E x₀ from le_rfl)).trans hx₀_lt.le

/-- For a continuous coercive function on a topological space, `argminSet E` is compact. -/
theorem IsCoercive.isCompact_argminSet {X : Type*} [TopologicalSpace X] {E : X → ℝ}
    (hC : IsCoercive E) (hE : Continuous E) : IsCompact (argminSet E) := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [Set.eq_empty_of_isEmpty (argminSet E)]
    exact isCompact_empty
  · obtain ⟨x₀, hx₀⟩ := hC.argminSet_nonempty hE
    rw [argminSet_eq_sublevel hx₀]
    exact hC (E x₀)

/-- A continuous coercive function is bounded below on its domain. -/
theorem IsCoercive.bddBelow_range {X : Type*} [TopologicalSpace X] {E : X → ℝ}
    (hC : IsCoercive E) (hE : Continuous E) : BddBelow (Set.range E) := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [Set.range_eq_empty]
    exact bddBelow_empty
  · obtain ⟨x₀, hx₀⟩ := hC.argminSet_nonempty hE
    exact ⟨E x₀, forall_mem_range.mpr hx₀⟩

end Attainment

/-! ### Lyapunov Energy-Level Stability and Trajectory Precompactness -/

section Lyapunov

/-- Under continuity and coercivity on a pseudometric space, `Metric.thickening r (argminSet E)`
coincides with the `infDist` sublevel set `{x : X | Metric.infDist x (argminSet E) < r}` for
every `r : ℝ`. -/
theorem IsCoercive.thickening_argminSet_eq_setOf_infDist_lt {X : Type*} [PseudoMetricSpace X]
    {E : X → ℝ} (hC : IsCoercive E) (hE : Continuous E) (r : ℝ) :
    Metric.thickening r (argminSet E) = {x : X | Metric.infDist x (argminSet E) < r} := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact (Set.eq_empty_of_isEmpty _).trans (Set.eq_empty_of_isEmpty _).symm
  · ext x
    exact Metric.mem_thickening_iff_infDist_lt (hC.argminSet_nonempty hE)

/-- **Lyapunov energy-level sandwich:** for a continuous coercive function `E : X → ℝ` on a
pseudometric space and any `ε > 0`, there exist `δ > 0` and `h : ℝ` such that
`Metric.thickening δ (argminSet E) ⊆ {x : X | E x < h}` and
`{x : X | E x < h} ⊆ Metric.thickening ε (argminSet E)`. -/
theorem IsCoercive.exists_thickening_argminSet_subset {X : Type*} [PseudoMetricSpace X]
    {E : X → ℝ} (hC : IsCoercive E) (hE : Continuous E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ h : ℝ,
      Metric.thickening δ (argminSet E) ⊆ {x : X | E x < h} ∧
        {x : X | E x < h} ⊆ Metric.thickening ε (argminSet E) := by
  rcases isEmpty_or_nonempty X with hEmpty | _
  · refine ⟨1, one_pos, 0, ?_, ?_⟩ <;>
      · intro x _
        exact False.elim (hEmpty.false x)
  obtain ⟨x₀, hx₀⟩ := hC.argminSet_nonempty hE
  let U : Set X := Metric.thickening ε (argminSet E)
  have hU_open : IsOpen U := Metric.isOpen_thickening
  have hSub_U : ∀ h : ℝ, E x₀ < h → {x : X | E x < h} ⊆ U →
      ∃ δ > 0, Metric.thickening δ (argminSet E) ⊆ {x : X | E x < h} ∧
        {x : X | E x < h} ⊆ U := by
    intro h hh hSub
    have hMin_sub : argminSet E ⊆ {x : X | E x < h} := fun x hx ↦
      show E x < h from (eq_of_mem_argminSet hx hx₀).trans_lt hh
    obtain ⟨δ, hδ, hThick⟩ := (hC.isCompact_argminSet hE).exists_thickening_subset_open
      (isOpen_Iio.preimage hE) hMin_sub
    exact ⟨δ, hδ, hThick, hSub⟩
  have hK : IsCompact ({x : X | E x ≤ E x₀ + 1} ∩ Uᶜ) :=
    (hC (E x₀ + 1)).inter_right hU_open.isClosed_compl
  rcases ({x : X | E x ≤ E x₀ + 1} ∩ Uᶜ).eq_empty_or_nonempty with hKU_empty | hKU_ne
  · obtain ⟨δ, hδ, h1, h2⟩ := hSub_U (E x₀ + 1) (lt_add_one (E x₀)) fun x hx ↦ by
      by_contra hxU
      have hxKU : x ∈ {x : X | E x ≤ E x₀ + 1} ∩ Uᶜ :=
        ⟨show E x ≤ E x₀ + 1 from le_of_lt hx, hxU⟩
      rw [hKU_empty] at hxKU
      exact hxKU
    exact ⟨δ, hδ, E x₀ + 1, h1, h2⟩
  · obtain ⟨x₁, hx₁_mem, hx₁_min⟩ := hK.exists_isMinOn hKU_ne hE.continuousOn
    have hx₁_not_argmin : x₁ ∉ argminSet E := fun hx₁_min_all ↦
      hx₁_mem.2 (Metric.self_subset_thickening hε (argminSet E) hx₁_min_all)
    have hx₀_lt_x₁ : E x₀ < E x₁ := by
      by_contra hle
      push Not at hle
      exact hx₁_not_argmin (mem_argminSet_iff.mpr fun y ↦ hle.trans (hx₀ y))
    obtain ⟨δ, hδ, h1, h2⟩ := hSub_U (E x₁) hx₀_lt_x₁ fun x hx ↦ by
      by_contra hxU
      have hxK₀ : E x ≤ E x₀ + 1 := (le_of_lt hx).trans hx₁_mem.1
      have hx_ge : E x₁ ≤ E x := hx₁_min ⟨hxK₀, hxU⟩
      exact hx.not_ge hx_ge
    exact ⟨δ, hδ, E x₁, h1, h2⟩

/-- **`infDist` form of the Lyapunov energy-level sandwich:** for a continuous coercive function
`E : X → ℝ` on a pseudometric space and any `ε > 0`, there exist `δ > 0` and `h : ℝ` such that
`{x : X | Metric.infDist x (argminSet E) < δ} ⊆ {x : X | E x < h}` and
`{x : X | E x < h} ⊆ {x : X | Metric.infDist x (argminSet E) < ε}`. -/
theorem IsCoercive.exists_infDist_argminSet_subset {X : Type*} [PseudoMetricSpace X]
    {E : X → ℝ} (hC : IsCoercive E) (hE : Continuous E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ h : ℝ,
      {x : X | Metric.infDist x (argminSet E) < δ} ⊆ {x : X | E x < h} ∧
        {x : X | E x < h} ⊆ {x : X | Metric.infDist x (argminSet E) < ε} := by
  simpa only [← hC.thickening_argminSet_eq_setOf_infDist_lt hE] using
    hC.exists_thickening_argminSet_subset hE hε

/-- **Lyapunov stability of energy-nonincreasing trajectories:** for a continuous coercive
function `E : X → ℝ` on a pseudometric space and any `ε > 0`, there exists `δ > 0` such that
any trajectory `γ : ℝ → X` starting at `t₀` in `Metric.thickening δ (argminSet E)` along which
`E (γ t) ≤ E (γ t₀)` for all `t ≥ t₀` remains in `Metric.thickening ε (argminSet E)` for all
`t ≥ t₀`. -/
theorem IsCoercive.lyapunov_stability {X : Type*} [PseudoMetricSpace X]
    {E : X → ℝ} (hC : IsCoercive E) (hE : Continuous E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (γ : ℝ → X) (t₀ : ℝ),
      γ t₀ ∈ Metric.thickening δ (argminSet E) →
      (∀ t ≥ t₀, E (γ t) ≤ E (γ t₀)) →
      ∀ t ≥ t₀, γ t ∈ Metric.thickening ε (argminSet E) := by
  obtain ⟨δ, hδ, h, hLow, hUp⟩ := hC.exists_thickening_argminSet_subset hE hε
  refine ⟨δ, hδ, fun γ t₀ ht₀ hDec t ht ↦ hUp ?_⟩
  exact (hDec t ht).trans_lt (hLow ht₀)

/-- **`infDist` form of Lyapunov stability for energy-nonincreasing trajectories.** -/
theorem IsCoercive.lyapunov_stability_infDist {X : Type*} [PseudoMetricSpace X]
    {E : X → ℝ} (hC : IsCoercive E) (hE : Continuous E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (γ : ℝ → X) (t₀ : ℝ),
      Metric.infDist (γ t₀) (argminSet E) < δ →
      (∀ t ≥ t₀, E (γ t) ≤ E (γ t₀)) →
      ∀ t ≥ t₀, Metric.infDist (γ t) (argminSet E) < ε := by
  obtain ⟨δ, hδ, hStab⟩ := hC.lyapunov_stability hE hε
  refine ⟨δ, hδ, fun γ t₀ ht₀ hDec t ht ↦ ?_⟩
  have ht₀_thick : γ t₀ ∈ Metric.thickening δ (argminSet E) := by
    rw [hC.thickening_argminSet_eq_setOf_infDist_lt hE δ]
    exact ht₀
  have ht_thick : γ t ∈ Metric.thickening ε (argminSet E) := hStab γ t₀ ht₀_thick hDec t ht
  rwa [hC.thickening_argminSet_eq_setOf_infDist_lt hE ε] at ht_thick

/-- **Trajectory precompactness:** for a continuous coercive function `E : X → ℝ`, any
energy-nonincreasing forward trajectory `γ '' Set.Ici t₀` has compact closure. -/
theorem IsCoercive.isCompact_closure_image_trajectory {X : Type*} [TopologicalSpace X]
    {E : X → ℝ} (hC : IsCoercive E) (hE : Continuous E) {γ : ℝ → X} {t₀ : ℝ}
    (hDec : ∀ t ≥ t₀, E (γ t) ≤ E (γ t₀)) :
    IsCompact (closure (γ '' Ici t₀)) := by
  refine (hC (E (γ t₀))).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ (isClosed_le hE continuous_const)
  rintro x ⟨t, ht, rfl⟩
  exact hDec t ht

/-- **Bounded-energy sequence precompactness:** on a first-countable topological space, every
sequence `u : ℕ → X` with `E (u n) ≤ h` admits a convergent subsequence whose limit lies in the
sublevel set `{x : X | E x ≤ h}`. -/
theorem IsCoercive.exists_subseq_tendsto_of_bddAbove {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {E : X → ℝ} (hC : IsCoercive E) {u : ℕ → X} {h : ℝ}
    (hu : ∀ n : ℕ, E (u n) ≤ h) :
    ∃ a : X, E a ≤ h ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a) :=
  (hC h).tendsto_subseq hu

/-- **Trajectory subsequential precompactness:** on a first-countable topological space, every
sequence of times `t : ℕ → ℝ` with `t₀ ≤ t n` along an energy-nonincreasing trajectory
`γ : ℝ → X` admits a convergent subsequence whose limit has energy at most `E (γ t₀)`. -/
theorem IsCoercive.exists_subseq_tendsto_trajectory {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {E : X → ℝ} (hC : IsCoercive E) {γ : ℝ → X} {t₀ : ℝ}
    (hDec : ∀ t ≥ t₀, E (γ t) ≤ E (γ t₀)) {t : ℕ → ℝ} (ht : ∀ n : ℕ, t₀ ≤ t n) :
    ∃ a : X, E a ≤ E (γ t₀) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ γ (t (φ n))) atTop (𝓝 a) :=
  hC.exists_subseq_tendsto_of_bddAbove (u := fun n ↦ γ (t n)) fun n ↦ hDec (t n) (ht n)

/-- **Minimizing-sequence precompactness and convergence to `argminSet`:** on a first-countable
topological space, any sequence `u : ℕ → X` whose energies converge to the global minimum
`E x₀` (`x₀ ∈ argminSet E`) admits a convergent subsequence whose limit belongs to `argminSet E`. -/
theorem IsCoercive.exists_subseq_tendsto_mem_argminSet {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {E : X → ℝ} (hC : IsCoercive E) (hE : Continuous E)
    {u : ℕ → X} {x₀ : X} (hx₀ : x₀ ∈ argminSet E)
    (hLim : Tendsto (fun n ↦ E (u n)) atTop (𝓝 (E x₀))) :
    ∃ a ∈ argminSet E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a) := by
  have hEvt : ∀ᶠ n in atTop, E (u n) ≤ E x₀ + 1 :=
    hLim.eventually (Iic_mem_nhds (lt_add_one (E x₀)))
  obtain ⟨a, _, φ, hφ, hTend⟩ :=
    (hC (E x₀ + 1)).tendsto_subseq' hEvt.frequently
  have hLimSub : Tendsto (fun n ↦ E (u (φ n))) atTop (𝓝 (E a)) :=
    hE.continuousAt.tendsto.comp hTend
  have hLimOrig : Tendsto (fun n ↦ E (u (φ n))) atTop (𝓝 (E x₀)) :=
    hLim.comp hφ.tendsto_atTop
  have hEq : E a = E x₀ := tendsto_nhds_unique hLimSub hLimOrig
  refine ⟨a, mem_argminSet_iff.mpr fun y ↦ ?_, φ, hφ, hTend⟩
  rw [hEq]
  exact hx₀ y

/-- **Filter convergence to thickenings of `argminSet E`:** for a continuous coercive function
`E : X → ℝ` on a pseudometric space and any `x₀ ∈ argminSet E`, if `E (u i) → E x₀` along a
filter `l`, then for every `ε > 0`, `u i` eventually lies in `Metric.thickening ε (argminSet E)`. -/
theorem IsCoercive.tendsto_thickening_argminSet {X ι : Type*} [PseudoMetricSpace X]
    {E : X → ℝ} (hC : IsCoercive E) (hE : Continuous E) {l : Filter ι} {u : ι → X}
    {x₀ : X} (hx₀ : x₀ ∈ argminSet E) (hLim : Tendsto (fun i ↦ E (u i)) l (𝓝 (E x₀)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, u i ∈ Metric.thickening ε (argminSet E) := by
  obtain ⟨δ, hδ, h, hLow, hUp⟩ := hC.exists_thickening_argminSet_subset hE hε
  have hx₀_lt : E x₀ < h := hLow (Metric.self_subset_thickening hδ (argminSet E) hx₀)
  filter_upwards [hLim.eventually (Iio_mem_nhds hx₀_lt)] with i hi
  exact hUp hi

/-- **Distance convergence of minimizing trajectories/sequences:** for a continuous coercive
function `E : X → ℝ` on a pseudometric space and any `x₀ ∈ argminSet E`, if `E (u i) → E x₀`
along a filter `l`, then `Metric.infDist (u i) (argminSet E) → 0` along `l`. -/
theorem IsCoercive.tendsto_infDist_argminSet {X ι : Type*} [PseudoMetricSpace X]
    {E : X → ℝ} (hC : IsCoercive E) (hE : Continuous E) {l : Filter ι} {u : ι → X}
    {x₀ : X} (hx₀ : x₀ ∈ argminSet E) (hLim : Tendsto (fun i ↦ E (u i)) l (𝓝 (E x₀))) :
    Tendsto (fun i ↦ Metric.infDist (u i) (argminSet E)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hC.tendsto_thickening_argminSet hE hx₀ hLim hε] with i hi
  have hi_dist : Metric.infDist (u i) (argminSet E) < ε := by
    rwa [hC.thickening_argminSet_eq_setOf_infDist_lt hE ε] at hi
  simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hi_dist

end Lyapunov

end Papers.arxiv_2107_11718

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, "$p$-adic dynamical systems
   of the function $a x^{-2}$", arXiv:2101.05750 (v1), https://arxiv.org/abs/2101.05750.
   Original paper copyright (c) 2021 U. A. Rozikov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.Multiplier.Defs
public import PaperLib.Dynamics.Complex.Multiplier.Basin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Padics.Complex

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Section 1 Dynamical Systems Definitions on Topological, Metric, and Normed Spaces

This module formalizes the foundational Section 1 discrete-time dynamical definitions from
U. A. Rozikov, *"$p$-adic dynamical systems of the function $a x^{-2}$"*, arXiv:2101.05750v1,
under standard Lean axioms:

- **Prime periods**: `Dynamics.isLeast_minimalPeriod`, characterizing `Function.minimalPeriod f x`
  as the least positive period of `x ∈ Function.periodicPts f`.
- **Attractors and basins of attraction**: `Dynamics.IsAttractorOn`, `Dynamics.IsAttractor`,
  `Dynamics.basinOn`, and `Dynamics.basin` (aliasing `PaperLib`'s `Dynamics.attractingBasin`),
  together with unfolding, invariance, and `T2Space` disjointness lemmas.
- **Metric repellers**: `Dynamics.IsRepellerOn` and `Dynamics.IsRepeller`, including norm-difference
  characterizations in seminormed additive groups.
- **Multiplier classification at fixed points**: `Dynamics.IsAttractiveFixedPt`,
  `Dynamics.IsIndifferentFixedPt`, and `Dynamics.IsRepellingFixedPt` (aliasing `PaperLib`'s
  canonical `Dynamics.IsAttractingFixedPt`, `Dynamics.IsSuperattractingFixedPt`,
  `Dynamics.IsIndifferentFixedPt`, and `Dynamics.IsRepellingFixedPt`), mutual exclusivity,
  differentiability, and `Dynamics.IsRepellingFixedPt.isRepeller` (with an unconditional witness
  on `ℂ_[p]` in `Dynamics.PadicComplex`).
- **Siegel disks and maximum Siegel disks**: `Dynamics.IsSiegelDiskRadiusOn`,
  `Dynamics.IsSiegelDiskRadius`, `Dynamics.maxSiegelDiskOn`, and `Dynamics.maxSiegelDisk`, with
  one-step sphere invariance, monotonicity, open-interval supremum closure, openness, forward
  invariance, and exact ball identification.
-/

@[expose] public section

namespace Papers.arxiv_2101_05750

open scoped Topology

namespace Dynamics

/-! ### Prime period -/

section Periodic

variable {X : Type*} {f : X → X} {x : X}

/-- For a periodic point `x ∈ Function.periodicPts f`, `Function.minimalPeriod f x` is the least
positive integer `m` satisfying `Function.IsPeriodicPt f m x`. -/
theorem isLeast_minimalPeriod (hx : x ∈ Function.periodicPts f) :
    IsLeast {m : ℕ | 0 < m ∧ Function.IsPeriodicPt f m x} (Function.minimalPeriod f x) :=
  ⟨⟨Function.minimalPeriod_pos_of_mem_periodicPts hx, Function.isPeriodicPt_minimalPeriod f x⟩,
    fun _ hm ↦ hm.2.minimalPeriod_le hm.1⟩

end Periodic

/-! ### Attractors and basins of attraction -/

section Attractor

variable {X : Type*} [TopologicalSpace X] {f : X → X} {U : Set X} {x₀ x : X}

/-- A point `x₀ ∈ U` is an attractor of `f` relative to `U` if `f x₀ = x₀` and forward iterates
converge to `x₀` on some neighborhood of `x₀` within `U`. -/
def IsAttractorOn (f : X → X) (U : Set X) (x₀ : X) : Prop :=
  x₀ ∈ U ∧ Function.IsFixedPt f x₀ ∧
    ∃ V ∈ nhdsWithin x₀ U, ∀ x ∈ V, Filter.Tendsto (fun n ↦ f^[n] x) Filter.atTop (nhds x₀)

/-- A point `x₀` is an attractor of `f` if `f x₀ = x₀` and forward iterates converge to `x₀` on
some neighborhood of `x₀`. -/
def IsAttractor (f : X → X) (x₀ : X) : Prop :=
  Function.IsFixedPt f x₀ ∧
    ∃ V ∈ nhds x₀, ∀ x ∈ V, Filter.Tendsto (fun n ↦ f^[n] x) Filter.atTop (nhds x₀)

/-- The basin of attraction of `x₀` under `f` restricted to `U`. -/
abbrev basinOn (f : X → X) (U : Set X) (x₀ : X) : Set X :=
  U ∩ _root_.Dynamics.attractingBasin f x₀

/-- The global basin of attraction of `x₀` under `f`. -/
abbrev basin (f : X → X) (x₀ : X) : Set X :=
  _root_.Dynamics.attractingBasin f x₀

/-- Definitional unfolding of `IsAttractorOn`. -/
theorem isAttractorOn_def (f : X → X) (U : Set X) (x₀ : X) :
    IsAttractorOn f U x₀ = (x₀ ∈ U ∧ Function.IsFixedPt f x₀ ∧
      ∃ V ∈ nhdsWithin x₀ U, ∀ x ∈ V, Filter.Tendsto (fun n ↦ f^[n] x) Filter.atTop (nhds x₀)) :=
  rfl

/-- Definitional unfolding of `IsAttractor`. -/
theorem isAttractor_def (f : X → X) (x₀ : X) :
    IsAttractor f x₀ = (Function.IsFixedPt f x₀ ∧
      ∃ V ∈ nhds x₀, ∀ x ∈ V, Filter.Tendsto (fun n ↦ f^[n] x) Filter.atTop (nhds x₀)) :=
  rfl

/-- Definitional unfolding of `basinOn`. -/
theorem basinOn_def (f : X → X) (U : Set X) (x₀ : X) :
    basinOn f U x₀ = {x ∈ U | Filter.Tendsto (fun n ↦ f^[n] x) Filter.atTop (nhds x₀)} := rfl

/-- Definitional unfolding of `basin`. -/
theorem basin_def (f : X → X) (x₀ : X) :
    basin f x₀ = {x : X | Filter.Tendsto (fun n ↦ f^[n] x) Filter.atTop (nhds x₀)} := rfl

/-- Logical characterization of `IsAttractorOn`. -/
theorem isAttractorOn_iff :
    IsAttractorOn f U x₀ ↔ x₀ ∈ U ∧ Function.IsFixedPt f x₀ ∧
      ∃ V ∈ nhdsWithin x₀ U, ∀ x ∈ V, Filter.Tendsto (fun n ↦ f^[n] x) Filter.atTop (nhds x₀) :=
  Iff.rfl

/-- Logical characterization of `IsAttractor`. -/
theorem isAttractor_iff :
    IsAttractor f x₀ ↔ Function.IsFixedPt f x₀ ∧
      ∃ V ∈ nhds x₀, ∀ x ∈ V, Filter.Tendsto (fun n ↦ f^[n] x) Filter.atTop (nhds x₀) :=
  Iff.rfl

/-- Membership characterization for `basinOn`. -/
theorem mem_basinOn_iff :
    x ∈ basinOn f U x₀ ↔ x ∈ U ∧ Filter.Tendsto (fun n ↦ f^[n] x) Filter.atTop (nhds x₀) :=
  Iff.rfl

/-- Membership characterization for `basin`. -/
theorem mem_basin_iff :
    x ∈ basin f x₀ ↔ Filter.Tendsto (fun n ↦ f^[n] x) Filter.atTop (nhds x₀) := Iff.rfl

/-- `basinOn f U x₀` is the intersection of `U` with `basin f x₀`. -/
theorem basinOn_eq_inter_basin (f : X → X) (U : Set X) (x₀ : X) :
    basinOn f U x₀ = U ∩ basin f x₀ := rfl

/-- `basinOn f U x₀` is contained in `U`. -/
theorem basinOn_subset : basinOn f U x₀ ⊆ U := Set.inter_subset_left

/-- `basinOn f U x₀` is contained in `basin f x₀`. -/
theorem basinOn_subset_basin : basinOn f U x₀ ⊆ basin f x₀ := Set.inter_subset_right

/-- Relative basin on `Set.univ` coincides with the global basin. -/
theorem basinOn_univ (f : X → X) (x₀ : X) : basinOn f Set.univ x₀ = basin f x₀ :=
  Set.univ_inter _

/-- Relative attractor on `Set.univ` coincides with a global attractor. -/
@[simp, grind =]
theorem isAttractorOn_univ_iff : IsAttractorOn f Set.univ x₀ ↔ IsAttractor f x₀ := by
  simp [IsAttractorOn, IsAttractor]

/-- An attractor relative to `U` belongs to `U`. -/
theorem IsAttractorOn.mem (h : IsAttractorOn f U x₀) : x₀ ∈ U := h.1

/-- An attractor relative to `U` is a fixed point of `f`. -/
theorem IsAttractorOn.isFixedPt (h : IsAttractorOn f U x₀) : Function.IsFixedPt f x₀ := h.2.1

/-- A global attractor is a fixed point of `f`. -/
theorem IsAttractor.isFixedPt (h : IsAttractor f x₀) : Function.IsFixedPt f x₀ := h.1

/-- Every global attractor `x₀ ∈ U` is an attractor relative to `U`. -/
theorem IsAttractor.isAttractorOn (h : IsAttractor f x₀) (hx₀ : x₀ ∈ U) : IsAttractorOn f U x₀ :=
  let ⟨hfix, V, hV, hconv⟩ := h
  ⟨hx₀, hfix, V, nhdsWithin_le_nhds hV, hconv⟩

/-- On an open set `U`, `IsAttractorOn f U x₀` is equivalent to `x₀ ∈ U ∧ IsAttractor f x₀`. -/
theorem isAttractorOn_of_isOpen (hU : IsOpen U) :
    IsAttractorOn f U x₀ ↔ x₀ ∈ U ∧ IsAttractor f x₀ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, ?_⟩, fun ⟨hx₀, h⟩ ↦ h.isAttractorOn hx₀⟩
  obtain ⟨V, hV, hconv⟩ := h.2.2
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds h.1)] at hV
  exact ⟨V, hV, hconv⟩

/-- Characterization of `IsAttractorOn` via `basinOn f U x₀ ∈ nhdsWithin x₀ U`. -/
theorem isAttractorOn_iff_basinOn_mem_nhdsWithin :
    IsAttractorOn f U x₀ ↔
      x₀ ∈ U ∧ Function.IsFixedPt f x₀ ∧ basinOn f U x₀ ∈ nhdsWithin x₀ U := by
  refine ⟨fun ⟨hx₀, hfix, V, hV, hconv⟩ ↦ ⟨hx₀, hfix, ?_⟩,
    fun ⟨hx₀, hfix, hmem⟩ ↦ ⟨hx₀, hfix, basinOn f U x₀, hmem, fun _ hy ↦ hy.2⟩⟩
  filter_upwards [hV, self_mem_nhdsWithin] with y hyV hyU
  exact ⟨hyU, hconv y hyV⟩

/-- Characterization of `IsAttractor` via `basin f x₀ ∈ nhds x₀`. -/
theorem isAttractor_iff_basin_mem_nhds :
    IsAttractor f x₀ ↔ Function.IsFixedPt f x₀ ∧ basin f x₀ ∈ nhds x₀ := by
  rw [← isAttractorOn_univ_iff, isAttractorOn_iff_basinOn_mem_nhdsWithin, basinOn_univ,
    nhdsWithin_univ]
  simp

/-- Every fixed point belongs to its own basin of attraction. -/
theorem fixedPt_mem_basin (hf : Function.IsFixedPt f x₀) : x₀ ∈ basin f x₀ :=
  hf.mem_attractingBasin

/-- Every fixed point in `U` belongs to `basinOn f U x₀`. -/
theorem fixedPt_mem_basinOn (hx₀ : x₀ ∈ U) (hf : Function.IsFixedPt f x₀) :
    x₀ ∈ basinOn f U x₀ :=
  ⟨hx₀, fixedPt_mem_basin hf⟩

/-- One-step invariance of membership in `basin f x₀`. -/
theorem apply_mem_basin_iff : f x ∈ basin f x₀ ↔ x ∈ basin f x₀ :=
  Set.ext_iff.mp (_root_.Dynamics.preimage_attractingBasin f x₀) x

/-- Iterate invariance of membership in `basin f x₀`. -/
theorem iterate_mem_basin_iff (n : ℕ) : f^[n] x ∈ basin f x₀ ↔ x ∈ basin f x₀ :=
  Set.ext_iff.mp (_root_.Dynamics.preimage_iterate_attractingBasin f x₀ n) x

/-- Complete invariance of the global basin of attraction: `f ⁻¹' basin f x₀ = basin f x₀`. -/
theorem preimage_basin (f : X → X) (x₀ : X) : f ⁻¹' basin f x₀ = basin f x₀ :=
  _root_.Dynamics.preimage_attractingBasin f x₀

/-- Forward invariance of the global basin of attraction. -/
theorem mapsTo_basin (f : X → X) (x₀ : X) : Set.MapsTo f (basin f x₀) (basin f x₀) :=
  _root_.Dynamics.mapsTo_attractingBasin f x₀

/-- Forward invariance of `basinOn f U x₀` when `U` is `f`-invariant. -/
theorem mapsTo_basinOn (hU : Set.MapsTo f U U) :
    Set.MapsTo f (basinOn f U x₀) (basinOn f U x₀) :=
  fun _ hx ↦ ⟨hU hx.1, apply_mem_basin_iff.mpr hx.2⟩

/-- In a `T2Space`, distinct points have disjoint basins of attraction. -/
theorem disjoint_basin_of_ne [T2Space X] {y₀ : X} (hne : x₀ ≠ y₀) :
    Disjoint (basin f x₀) (basin f y₀) :=
  _root_.Dynamics.disjoint_attractingBasin hne

/-- In a `T2Space`, distinct points have disjoint relative basins of attraction. -/
theorem disjoint_basinOn_of_ne [T2Space X] {y₀ : X} (hne : x₀ ≠ y₀) :
    Disjoint (basinOn f U x₀) (basinOn f U y₀) :=
  (disjoint_basin_of_ne hne).mono basinOn_subset_basin basinOn_subset_basin

end Attractor

/-! ### Repellers -/

section Repeller

variable {X : Type*} [PseudoMetricSpace X] {f : X → X} {U : Set X} {x₀ : X}

/-- A point `x₀ ∈ U` is a repeller of `f` relative to `U` if `f x₀ = x₀` and `dist x x₀ <
dist (f x) x₀` for `x ≠ x₀` in a neighborhood of `x₀` within `U`. -/
def IsRepellerOn (f : X → X) (U : Set X) (x₀ : X) : Prop :=
  x₀ ∈ U ∧ Function.IsFixedPt f x₀ ∧
    ∃ V ∈ nhdsWithin x₀ U, ∀ x ∈ V, x ≠ x₀ → dist x x₀ < dist (f x) x₀

/-- A point `x₀` is a repeller of `f` if `f x₀ = x₀` and `dist x x₀ < dist (f x) x₀` for `x ≠ x₀`
in a neighborhood of `x₀`. -/
def IsRepeller (f : X → X) (x₀ : X) : Prop :=
  Function.IsFixedPt f x₀ ∧
    ∃ V ∈ nhds x₀, ∀ x ∈ V, x ≠ x₀ → dist x x₀ < dist (f x) x₀

/-- Definitional unfolding of `IsRepellerOn`. -/
theorem isRepellerOn_def (f : X → X) (U : Set X) (x₀ : X) :
    IsRepellerOn f U x₀ = (x₀ ∈ U ∧ Function.IsFixedPt f x₀ ∧
      ∃ V ∈ nhdsWithin x₀ U, ∀ x ∈ V, x ≠ x₀ → dist x x₀ < dist (f x) x₀) := rfl

/-- Definitional unfolding of `IsRepeller`. -/
theorem isRepeller_def (f : X → X) (x₀ : X) :
    IsRepeller f x₀ = (Function.IsFixedPt f x₀ ∧
      ∃ V ∈ nhds x₀, ∀ x ∈ V, x ≠ x₀ → dist x x₀ < dist (f x) x₀) := rfl

/-- Logical characterization of `IsRepellerOn`. -/
theorem isRepellerOn_iff :
    IsRepellerOn f U x₀ ↔ x₀ ∈ U ∧ Function.IsFixedPt f x₀ ∧
      ∃ V ∈ nhdsWithin x₀ U, ∀ x ∈ V, x ≠ x₀ → dist x x₀ < dist (f x) x₀ := Iff.rfl

/-- Logical characterization of `IsRepeller`. -/
theorem isRepeller_iff :
    IsRepeller f x₀ ↔ Function.IsFixedPt f x₀ ∧
      ∃ V ∈ nhds x₀, ∀ x ∈ V, x ≠ x₀ → dist x x₀ < dist (f x) x₀ := Iff.rfl

/-- Relative repeller on `Set.univ` coincides with a global repeller. -/
@[simp, grind =]
theorem isRepellerOn_univ_iff : IsRepellerOn f Set.univ x₀ ↔ IsRepeller f x₀ := by
  simp [IsRepellerOn, IsRepeller]

/-- A repeller relative to `U` belongs to `U`. -/
theorem IsRepellerOn.mem (h : IsRepellerOn f U x₀) : x₀ ∈ U := h.1

/-- A repeller relative to `U` is a fixed point of `f`. -/
theorem IsRepellerOn.isFixedPt (h : IsRepellerOn f U x₀) : Function.IsFixedPt f x₀ := h.2.1

/-- A global repeller is a fixed point of `f`. -/
theorem IsRepeller.isFixedPt (h : IsRepeller f x₀) : Function.IsFixedPt f x₀ := h.1

/-- Every global repeller `x₀ ∈ U` is a repeller relative to `U`. -/
theorem IsRepeller.isRepellerOn (h : IsRepeller f x₀) (hx₀ : x₀ ∈ U) : IsRepellerOn f U x₀ :=
  let ⟨hfix, V, hV, hrep⟩ := h
  ⟨hx₀, hfix, V, nhdsWithin_le_nhds hV, hrep⟩

/-- On an open set `U`, `IsRepellerOn f U x₀` is equivalent to `x₀ ∈ U ∧ IsRepeller f x₀`. -/
theorem isRepellerOn_of_isOpen (hU : IsOpen U) :
    IsRepellerOn f U x₀ ↔ x₀ ∈ U ∧ IsRepeller f x₀ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, ?_⟩, fun ⟨hx₀, h⟩ ↦ h.isRepellerOn hx₀⟩
  obtain ⟨V, hV, hrep⟩ := h.2.2
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds h.1)] at hV
  exact ⟨V, hV, hrep⟩

end Repeller

section RepellerNorm

variable {E : Type*} [SeminormedAddCommGroup E] {f : E → E} {U : Set E} {x₀ : E}

/-- Norm-difference characterization of `IsRepellerOn` in a seminormed additive group. -/
theorem isRepellerOn_iff_norm :
    IsRepellerOn f U x₀ ↔ x₀ ∈ U ∧ Function.IsFixedPt f x₀ ∧
      ∃ V ∈ nhdsWithin x₀ U, ∀ x ∈ V, x ≠ x₀ → ‖x - x₀‖ < ‖f x - x₀‖ := by
  simp_rw [isRepellerOn_iff, dist_eq_norm]

/-- Norm-difference characterization of `IsRepeller` in a seminormed additive group. -/
theorem isRepeller_iff_norm :
    IsRepeller f x₀ ↔ Function.IsFixedPt f x₀ ∧
      ∃ V ∈ nhds x₀, ∀ x ∈ V, x ≠ x₀ → ‖x - x₀‖ < ‖f x - x₀‖ := by
  simp_rw [isRepeller_iff, dist_eq_norm]

end RepellerNorm

/-! ### Multiplier classification at a fixed point -/

section Multiplier

variable {K : Type*} [NontriviallyNormedField K] {f : K → K} {x₀ : K}

/-- A fixed point `x₀` of `f : K → K` is attractive if it is attracting and not superattracting
(equivalently `0 < ‖deriv f x₀‖ < 1`). -/
abbrev IsAttractiveFixedPt (f : K → K) (x₀ : K) : Prop :=
  _root_.Dynamics.IsAttractingFixedPt f x₀ ∧ ¬ _root_.Dynamics.IsSuperattractingFixedPt f x₀

/-- A fixed point `x₀` of `f : K → K` is indifferent if `‖deriv f x₀‖ = 1`. -/
abbrev IsIndifferentFixedPt (f : K → K) (x₀ : K) : Prop :=
  _root_.Dynamics.IsIndifferentFixedPt f x₀

/-- A fixed point `x₀` of `f : K → K` is repelling if `1 < ‖deriv f x₀‖`. -/
abbrev IsRepellingFixedPt (f : K → K) (x₀ : K) : Prop :=
  _root_.Dynamics.IsRepellingFixedPt f x₀

/-- Definitional unfolding of `IsAttractiveFixedPt`. -/
theorem isAttractiveFixedPt_def (f : K → K) (x₀ : K) :
    IsAttractiveFixedPt f x₀ =
      (_root_.Dynamics.IsAttractingFixedPt f x₀ ∧
        ¬ _root_.Dynamics.IsSuperattractingFixedPt f x₀) :=
  rfl

/-- Definitional unfolding of `IsIndifferentFixedPt`. -/
theorem isIndifferentFixedPt_def (f : K → K) (x₀ : K) :
    IsIndifferentFixedPt f x₀ =
      (Function.IsFixedPt f x₀ ∧ DifferentiableAt K f x₀ ∧ ‖deriv f x₀‖ = 1) :=
  rfl

/-- Definitional unfolding of `IsRepellingFixedPt`. -/
theorem isRepellingFixedPt_def (f : K → K) (x₀ : K) :
    IsRepellingFixedPt f x₀ =
      (Function.IsFixedPt f x₀ ∧ DifferentiableAt K f x₀ ∧ 1 < ‖deriv f x₀‖) :=
  rfl

/-- Logical characterization of `IsAttractiveFixedPt`. -/
theorem isAttractiveFixedPt_iff :
    IsAttractiveFixedPt f x₀ ↔ Function.IsFixedPt f x₀ ∧ 0 < ‖deriv f x₀‖ ∧ ‖deriv f x₀‖ < 1 := by
  rw [isAttractiveFixedPt_def, _root_.Dynamics.isAttractingFixedPt_iff,
    _root_.Dynamics.isSuperattractingFixedPt_iff]
  refine ⟨fun ⟨⟨hf, hd, hlt⟩, hns⟩ ↦ ⟨hf, norm_pos_iff.mpr fun hz ↦ hns ⟨hf, hd, hz⟩, hlt⟩,
    fun ⟨hf, hpos, hlt⟩ ↦ ?_⟩
  have hd : DifferentiableAt K f x₀ := by
    by_contra hnd
    have hz := deriv_zero_of_not_differentiableAt hnd
    simp [hz] at hpos
  exact ⟨⟨hf, hd, hlt⟩, fun ⟨_, _, hz⟩ ↦ by simp [hz] at hpos⟩

/-- Logical characterization of `IsIndifferentFixedPt`. -/
theorem isIndifferentFixedPt_iff :
    IsIndifferentFixedPt f x₀ ↔ Function.IsFixedPt f x₀ ∧ ‖deriv f x₀‖ = 1 := by
  rw [isIndifferentFixedPt_def]
  refine ⟨fun ⟨hf, _, hn⟩ ↦ ⟨hf, hn⟩, fun ⟨hf, hn⟩ ↦ ⟨hf, ?_, hn⟩⟩
  by_contra hnd
  have hz := deriv_zero_of_not_differentiableAt hnd
  simp [hz] at hn

/-- Logical characterization of `IsRepellingFixedPt`. -/
theorem isRepellingFixedPt_iff :
    IsRepellingFixedPt f x₀ ↔ Function.IsFixedPt f x₀ ∧ 1 < ‖deriv f x₀‖ := by
  rw [isRepellingFixedPt_def]
  refine ⟨fun ⟨hf, _, hn⟩ ↦ ⟨hf, hn⟩, fun ⟨hf, hn⟩ ↦ ⟨hf, ?_, hn⟩⟩
  by_contra hnd
  have hz := deriv_zero_of_not_differentiableAt hnd
  rw [hz, norm_zero] at hn
  linarith

/-- An attractive fixed point is a fixed point of `f`. -/
theorem IsAttractiveFixedPt.isFixedPt (h : IsAttractiveFixedPt f x₀) : Function.IsFixedPt f x₀ :=
  h.1.isFixedPt

/-- An indifferent fixed point is a fixed point of `f`. -/
theorem IsIndifferentFixedPt.isFixedPt (h : IsIndifferentFixedPt f x₀) : Function.IsFixedPt f x₀ :=
  h.1

/-- A repelling fixed point is a fixed point of `f`. -/
theorem IsRepellingFixedPt.isFixedPt (h : IsRepellingFixedPt f x₀) : Function.IsFixedPt f x₀ :=
  _root_.Dynamics.IsRepellingFixedPt.isFixedPt h

/-- An attractive fixed point satisfies `DifferentiableAt K f x₀`. -/
theorem IsAttractiveFixedPt.differentiableAt (h : IsAttractiveFixedPt f x₀) :
    DifferentiableAt K f x₀ :=
  h.1.differentiableAt

/-- An indifferent fixed point satisfies `DifferentiableAt K f x₀`. -/
theorem IsIndifferentFixedPt.differentiableAt (h : IsIndifferentFixedPt f x₀) :
    DifferentiableAt K f x₀ :=
  h.2.1

/-- A repelling fixed point satisfies `DifferentiableAt K f x₀`. -/
theorem IsRepellingFixedPt.differentiableAt (h : IsRepellingFixedPt f x₀) :
    DifferentiableAt K f x₀ :=
  _root_.Dynamics.IsRepellingFixedPt.differentiableAt h

/-- An attractive fixed point has strictly positive multiplier norm `0 < ‖deriv f x₀‖`. -/
theorem IsAttractiveFixedPt.norm_deriv_pos (h : IsAttractiveFixedPt f x₀) :
    0 < ‖deriv f x₀‖ :=
  (isAttractiveFixedPt_iff.mp h).2.1

/-- An attractive fixed point has multiplier norm `‖deriv f x₀‖ < 1`. -/
theorem IsAttractiveFixedPt.norm_deriv_lt_one (h : IsAttractiveFixedPt f x₀) :
    ‖deriv f x₀‖ < 1 :=
  h.1.norm_deriv_lt_one

/-- An indifferent fixed point has unit multiplier norm `‖deriv f x₀‖ = 1`. -/
theorem IsIndifferentFixedPt.norm_deriv_eq_one (h : IsIndifferentFixedPt f x₀) :
    ‖deriv f x₀‖ = 1 :=
  h.2.2

/-- A repelling fixed point has multiplier norm `1 < ‖deriv f x₀‖`. -/
theorem IsRepellingFixedPt.one_lt_norm_deriv (h : IsRepellingFixedPt f x₀) :
    1 < ‖deriv f x₀‖ :=
  _root_.Dynamics.IsRepellingFixedPt.one_lt_norm_deriv h

/-- An attractive fixed point is not indifferent. -/
theorem IsAttractiveFixedPt.not_isIndifferentFixedPt (h : IsAttractiveFixedPt f x₀) :
    ¬ IsIndifferentFixedPt f x₀ := fun hi ↦ h.norm_deriv_lt_one.ne hi.norm_deriv_eq_one

/-- An attractive fixed point is not repelling. -/
theorem IsAttractiveFixedPt.not_isRepellingFixedPt (h : IsAttractiveFixedPt f x₀) :
    ¬ IsRepellingFixedPt f x₀ := fun hr ↦ (h.norm_deriv_lt_one.trans hr.one_lt_norm_deriv).false

/-- An indifferent fixed point is not attractive. -/
theorem IsIndifferentFixedPt.not_isAttractiveFixedPt (h : IsIndifferentFixedPt f x₀) :
    ¬ IsAttractiveFixedPt f x₀ := fun ha ↦ ha.not_isIndifferentFixedPt h

/-- An indifferent fixed point is not repelling. -/
theorem IsIndifferentFixedPt.not_isRepellingFixedPt (h : IsIndifferentFixedPt f x₀) :
    ¬ IsRepellingFixedPt f x₀ := fun hr ↦ hr.one_lt_norm_deriv.ne' h.norm_deriv_eq_one

/-- A repelling fixed point is not attractive. -/
theorem IsRepellingFixedPt.not_isAttractiveFixedPt (h : IsRepellingFixedPt f x₀) :
    ¬ IsAttractiveFixedPt f x₀ := fun ha ↦ ha.not_isRepellingFixedPt h

/-- A repelling fixed point is not indifferent. -/
theorem IsRepellingFixedPt.not_isIndifferentFixedPt (h : IsRepellingFixedPt f x₀) :
    ¬ IsIndifferentFixedPt f x₀ := fun hi ↦ hi.not_isRepellingFixedPt h

/-- Every repelling fixed point (`1 < ‖deriv f x₀‖`) is a metric repeller. -/
theorem IsRepellingFixedPt.isRepeller (h : IsRepellingFixedPt f x₀) : IsRepeller f x₀ := by
  rw [isRepeller_iff_norm]
  refine ⟨h.1, ?_⟩
  set ε : ℝ := (‖deriv f x₀‖ - 1) / 2 with hε_def
  have hε : 0 < ε := by linarith [h.one_lt_norm_deriv, hε_def]
  have hd : HasDerivAt f (deriv f x₀) x₀ := h.differentiableAt.hasDerivAt
  refine ⟨{x | ‖f x - f x₀ - (x - x₀) * deriv f x₀‖ ≤ ε * ‖x - x₀‖}, hd.isLittleO.bound hε,
    fun x hx hne ↦ ?_⟩
  have hx' : ‖f x - x₀ - (x - x₀) * deriv f x₀‖ ≤ ε * ‖x - x₀‖ := by
    simpa [h.1.eq] using Set.mem_ofPred.mp hx
  have hpos : 0 < ‖x - x₀‖ := norm_sub_pos_iff.mpr hne
  have htri : ‖x - x₀‖ * ‖deriv f x₀‖ - ‖f x - x₀ - (x - x₀) * deriv f x₀‖ ≤ ‖f x - x₀‖ := by
    have h1 := norm_sub_norm_le ((x - x₀) * deriv f x₀) (-(f x - x₀ - (x - x₀) * deriv f x₀))
    rw [sub_neg_eq_add, norm_neg, norm_mul] at h1
    have h2 : (x - x₀) * deriv f x₀ + (f x - x₀ - (x - x₀) * deriv f x₀) = f x - x₀ := by ring
    rwa [h2] at h1
  have hlow : (‖deriv f x₀‖ - ε) * ‖x - x₀‖ ≤ ‖f x - x₀‖ := by nlinarith
  have hgt : 1 < ‖deriv f x₀‖ - ε := by linarith [h.one_lt_norm_deriv, hε_def]
  nlinarith

end Multiplier

/-! ### Siegel disks and maximum Siegel disks -/

section SiegelDisk

variable {X : Type*} [PseudoMetricSpace X] {f : X → X} {V W : Set X} {x₀ x : X} {r r' R : ℝ}

/-- Radius `r > 0` defines a Siegel disk `Metric.ball x₀ r` of `f` inside `V` if
`Metric.ball x₀ r ⊆ V` and every concentric sphere `Metric.sphere x₀ ρ` with `ρ < r` is invariant
under all positive iterates `f^[n]` (`n ≥ 1`). -/
def IsSiegelDiskRadiusOn (f : X → X) (V : Set X) (x₀ : X) (r : ℝ) : Prop :=
  0 < r ∧ Metric.ball x₀ r ⊆ V ∧
    ∀ ρ < r, ∀ x ∈ Metric.sphere x₀ ρ, ∀ n ≥ 1, f^[n] x ∈ Metric.sphere x₀ ρ

/-- Radius `r > 0` defines a Siegel disk `Metric.ball x₀ r` of `f` if every concentric sphere
`Metric.sphere x₀ ρ` with `ρ < r` is invariant under all positive iterates `f^[n]` (`n ≥ 1`). -/
def IsSiegelDiskRadius (f : X → X) (x₀ : X) (r : ℝ) : Prop :=
  0 < r ∧ ∀ ρ < r, ∀ x ∈ Metric.sphere x₀ ρ, ∀ n ≥ 1, f^[n] x ∈ Metric.sphere x₀ ρ

/-- The maximum Siegel disk `SI(x₀)` of `f` inside `V`. -/
def maxSiegelDiskOn (f : X → X) (V : Set X) (x₀ : X) : Set X :=
  ⋃ (r : ℝ) (_ : IsSiegelDiskRadiusOn f V x₀ r), Metric.ball x₀ r

/-- The global maximum Siegel disk `SI(x₀)` of `f`. -/
def maxSiegelDisk (f : X → X) (x₀ : X) : Set X :=
  ⋃ (r : ℝ) (_ : IsSiegelDiskRadius f x₀ r), Metric.ball x₀ r

/-- Definitional unfolding of `IsSiegelDiskRadiusOn`. -/
theorem isSiegelDiskRadiusOn_def (f : X → X) (V : Set X) (x₀ : X) (r : ℝ) :
    IsSiegelDiskRadiusOn f V x₀ r = (0 < r ∧ Metric.ball x₀ r ⊆ V ∧
      ∀ ρ < r, ∀ x ∈ Metric.sphere x₀ ρ, ∀ n ≥ 1, f^[n] x ∈ Metric.sphere x₀ ρ) := rfl

/-- Definitional unfolding of `IsSiegelDiskRadius`. -/
theorem isSiegelDiskRadius_def (f : X → X) (x₀ : X) (r : ℝ) :
    IsSiegelDiskRadius f x₀ r =
      (0 < r ∧ ∀ ρ < r, ∀ x ∈ Metric.sphere x₀ ρ, ∀ n ≥ 1, f^[n] x ∈ Metric.sphere x₀ ρ) := rfl

/-- Definitional unfolding of `maxSiegelDiskOn`. -/
theorem maxSiegelDiskOn_def (f : X → X) (V : Set X) (x₀ : X) :
    maxSiegelDiskOn f V x₀ = ⋃ (r : ℝ) (_ : IsSiegelDiskRadiusOn f V x₀ r), Metric.ball x₀ r := rfl

/-- Definitional unfolding of `maxSiegelDisk`. -/
theorem maxSiegelDisk_def (f : X → X) (x₀ : X) :
    maxSiegelDisk f x₀ = ⋃ (r : ℝ) (_ : IsSiegelDiskRadius f x₀ r), Metric.ball x₀ r := rfl

/-- Logical characterization of `IsSiegelDiskRadiusOn`. -/
theorem isSiegelDiskRadiusOn_iff :
    IsSiegelDiskRadiusOn f V x₀ r ↔ 0 < r ∧ Metric.ball x₀ r ⊆ V ∧
      ∀ ρ < r, ∀ x ∈ Metric.sphere x₀ ρ, ∀ n ≥ 1, f^[n] x ∈ Metric.sphere x₀ ρ := Iff.rfl

/-- Logical characterization of `IsSiegelDiskRadius`. -/
theorem isSiegelDiskRadius_iff :
    IsSiegelDiskRadius f x₀ r ↔
      0 < r ∧ ∀ ρ < r, ∀ x ∈ Metric.sphere x₀ ρ, ∀ n ≥ 1, f^[n] x ∈ Metric.sphere x₀ ρ := Iff.rfl

/-- Membership characterization for `maxSiegelDiskOn`. -/
@[simp, grind =]
theorem mem_maxSiegelDiskOn_iff :
    x ∈ maxSiegelDiskOn f V x₀ ↔ ∃ r, IsSiegelDiskRadiusOn f V x₀ r ∧ x ∈ Metric.ball x₀ r := by
  simp [maxSiegelDiskOn]

/-- Membership characterization for `maxSiegelDisk`. -/
@[simp, grind =]
theorem mem_maxSiegelDisk_iff :
    x ∈ maxSiegelDisk f x₀ ↔ ∃ r, IsSiegelDiskRadius f x₀ r ∧ x ∈ Metric.ball x₀ r := by
  simp [maxSiegelDisk]

/-- Every Siegel disk radius inside `V` is strictly positive. -/
theorem IsSiegelDiskRadiusOn.pos (h : IsSiegelDiskRadiusOn f V x₀ r) : 0 < r := h.1

/-- A Siegel disk of radius `r` inside `V` satisfies `Metric.ball x₀ r ⊆ V`. -/
theorem IsSiegelDiskRadiusOn.ball_subset (h : IsSiegelDiskRadiusOn f V x₀ r) :
    Metric.ball x₀ r ⊆ V := h.2.1

/-- Sphere invariance under positive iterates inside a Siegel disk in `V`. -/
theorem IsSiegelDiskRadiusOn.iterate_mem_sphere (h : IsSiegelDiskRadiusOn f V x₀ r)
    {ρ : ℝ} (hρ : ρ < r) {y : X} (hy : y ∈ Metric.sphere x₀ ρ) {n : ℕ} (hn : 1 ≤ n) :
    f^[n] y ∈ Metric.sphere x₀ ρ :=
  h.2.2 ρ hρ y hy n hn

/-- Every Siegel disk radius is strictly positive. -/
theorem IsSiegelDiskRadius.pos (h : IsSiegelDiskRadius f x₀ r) : 0 < r := h.1

/-- Sphere invariance under positive iterates inside a Siegel disk. -/
theorem IsSiegelDiskRadius.iterate_mem_sphere (h : IsSiegelDiskRadius f x₀ r)
    {ρ : ℝ} (hρ : ρ < r) {y : X} (hy : y ∈ Metric.sphere x₀ ρ) {n : ℕ} (hn : 1 ≤ n) :
    f^[n] y ∈ Metric.sphere x₀ ρ :=
  h.2 ρ hρ y hy n hn

/-- Decomposition of `IsSiegelDiskRadiusOn` into `Metric.ball x₀ r ⊆ V` and `IsSiegelDiskRadius`.
-/
theorem isSiegelDiskRadiusOn_iff_isSiegelDiskRadius :
    IsSiegelDiskRadiusOn f V x₀ r ↔ Metric.ball x₀ r ⊆ V ∧ IsSiegelDiskRadius f x₀ r := by
  rw [isSiegelDiskRadiusOn_iff, isSiegelDiskRadius_iff]; tauto

/-- Every Siegel disk radius inside `V` is a global Siegel disk radius. -/
theorem IsSiegelDiskRadiusOn.isSiegelDiskRadius (h : IsSiegelDiskRadiusOn f V x₀ r) :
    IsSiegelDiskRadius f x₀ r :=
  (isSiegelDiskRadiusOn_iff_isSiegelDiskRadius.mp h).2

/-- Siegel disk radius relative to `Set.univ` coincides with `IsSiegelDiskRadius`. -/
@[simp, grind =]
theorem isSiegelDiskRadiusOn_univ_iff :
    IsSiegelDiskRadiusOn f Set.univ x₀ r ↔ IsSiegelDiskRadius f x₀ r := by
  simp [isSiegelDiskRadiusOn_iff_isSiegelDiskRadius]

/-- Maximum Siegel disk relative to `Set.univ` coincides with `maxSiegelDisk`. -/
@[simp, grind =]
theorem maxSiegelDiskOn_univ (f : X → X) (x₀ : X) :
    maxSiegelDiskOn f Set.univ x₀ = maxSiegelDisk f x₀ := by
  ext y; simp

/-- One-step sphere invariance suffices to characterize `IsSiegelDiskRadius`. -/
theorem isSiegelDiskRadius_iff_mapsTo_sphere :
    IsSiegelDiskRadius f x₀ r ↔
      0 < r ∧ ∀ ρ < r, Set.MapsTo f (Metric.sphere x₀ ρ) (Metric.sphere x₀ ρ) := by
  refine ⟨fun ⟨hr, hinv⟩ ↦ ⟨hr, fun ρ hρ y hy ↦ by simpa using hinv ρ hρ y hy 1 le_rfl⟩,
    fun ⟨hr, hmap⟩ ↦ ⟨hr, fun ρ hρ y hy n hn ↦ ?_⟩⟩
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · simpa using hmap ρ hρ hy
    · rw [Function.iterate_succ_apply']
      exact hmap ρ hρ (ih hk)

/-- One-step sphere invariance suffices to characterize `IsSiegelDiskRadiusOn`. -/
theorem isSiegelDiskRadiusOn_iff_mapsTo_sphere :
    IsSiegelDiskRadiusOn f V x₀ r ↔
      0 < r ∧ Metric.ball x₀ r ⊆ V ∧
        ∀ ρ < r, Set.MapsTo f (Metric.sphere x₀ ρ) (Metric.sphere x₀ ρ) := by
  rw [isSiegelDiskRadiusOn_iff_isSiegelDiskRadius, isSiegelDiskRadius_iff_mapsTo_sphere]; tauto

/-- Monotonicity of `IsSiegelDiskRadius` in the radius. -/
theorem IsSiegelDiskRadius.mono (hr' : 0 < r') (hle : r' ≤ r) (h : IsSiegelDiskRadius f x₀ r) :
    IsSiegelDiskRadius f x₀ r' :=
  ⟨hr', fun ρ hρ ↦ h.2 ρ (hρ.trans_le hle)⟩

/-- Monotonicity of `IsSiegelDiskRadiusOn` in the radius. -/
theorem IsSiegelDiskRadiusOn.mono_radius (hr' : 0 < r') (hle : r' ≤ r)
    (h : IsSiegelDiskRadiusOn f V x₀ r) :
    IsSiegelDiskRadiusOn f V x₀ r' :=
  ⟨hr', (Metric.ball_subset_ball hle).trans h.2.1, fun ρ hρ ↦ h.2.2 ρ (hρ.trans_le hle)⟩

/-- Monotonicity of `IsSiegelDiskRadiusOn` in the ambient set `V`. -/
theorem IsSiegelDiskRadiusOn.mono_set (hVW : V ⊆ W) (h : IsSiegelDiskRadiusOn f V x₀ r) :
    IsSiegelDiskRadiusOn f W x₀ r :=
  ⟨h.1, h.2.1.trans hVW, h.2.2⟩

/-- Open-interval supremum closure of `IsSiegelDiskRadius`. -/
theorem isSiegelDiskRadius_of_Ioo (h : ∀ r' ∈ Set.Ioo 0 r, IsSiegelDiskRadius f x₀ r')
    (hr : 0 < r) :
    IsSiegelDiskRadius f x₀ r := by
  refine ⟨hr, fun ρ hρ y hy n hn ↦ ?_⟩
  have hρ0 : 0 ≤ ρ := (Metric.mem_sphere.mp hy) ▸ dist_nonneg
  exact (h ((ρ + r) / 2) ⟨by linarith, by linarith⟩).2 ρ (by linarith) y hy n hn

/-- Open-interval supremum closure of `IsSiegelDiskRadiusOn`. -/
theorem isSiegelDiskRadiusOn_of_Ioo (h : ∀ r' ∈ Set.Ioo 0 r, IsSiegelDiskRadiusOn f V x₀ r')
    (hr : 0 < r) (hV : Metric.ball x₀ r ⊆ V) :
    IsSiegelDiskRadiusOn f V x₀ r :=
  isSiegelDiskRadiusOn_iff_isSiegelDiskRadius.mpr
    ⟨hV, isSiegelDiskRadius_of_Ioo (fun r' hr' ↦ (h r' hr').isSiegelDiskRadius) hr⟩

/-- Any Siegel disk `Metric.ball x₀ r` inside `V` is contained in `maxSiegelDiskOn f V x₀`. -/
theorem ball_subset_maxSiegelDiskOn_of_isSiegelDiskRadiusOn
    (h : IsSiegelDiskRadiusOn f V x₀ r) :
    Metric.ball x₀ r ⊆ maxSiegelDiskOn f V x₀ :=
  fun _ hy ↦ mem_maxSiegelDiskOn_iff.mpr ⟨r, h, hy⟩

/-- Any Siegel disk `Metric.ball x₀ r` is contained in `maxSiegelDisk f x₀`. -/
theorem ball_subset_maxSiegelDisk_of_isSiegelDiskRadius (h : IsSiegelDiskRadius f x₀ r) :
    Metric.ball x₀ r ⊆ maxSiegelDisk f x₀ :=
  fun _ hy ↦ mem_maxSiegelDisk_iff.mpr ⟨r, h, hy⟩

/-- `maxSiegelDiskOn f V x₀` is contained in `V`. -/
theorem maxSiegelDiskOn_subset : maxSiegelDiskOn f V x₀ ⊆ V :=
  fun _ hy ↦ let ⟨_, hr, hyr⟩ := mem_maxSiegelDiskOn_iff.mp hy; hr.ball_subset hyr

/-- `maxSiegelDiskOn f V x₀` is contained in `maxSiegelDisk f x₀`. -/
theorem maxSiegelDiskOn_subset_maxSiegelDisk : maxSiegelDiskOn f V x₀ ⊆ maxSiegelDisk f x₀ :=
  fun _ hy ↦ let ⟨r, hr, hyr⟩ := mem_maxSiegelDiskOn_iff.mp hy
    mem_maxSiegelDisk_iff.mpr ⟨r, hr.isSiegelDiskRadius, hyr⟩

/-- `maxSiegelDiskOn f V x₀` is open. -/
theorem isOpen_maxSiegelDiskOn : IsOpen (maxSiegelDiskOn f V x₀) := by
  rw [maxSiegelDiskOn_def]
  exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball

/-- `maxSiegelDisk f x₀` is open. -/
theorem isOpen_maxSiegelDisk : IsOpen (maxSiegelDisk f x₀) := by
  rw [maxSiegelDisk_def]
  exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball

/-- Forward invariance of `maxSiegelDiskOn f V x₀` under `f`. -/
theorem mapsTo_maxSiegelDiskOn :
    Set.MapsTo f (maxSiegelDiskOn f V x₀) (maxSiegelDiskOn f V x₀) := by
  intro y hy
  obtain ⟨r, hr, hyr⟩ := mem_maxSiegelDiskOn_iff.mp hy
  have hfy : f y ∈ Metric.sphere x₀ (dist y x₀) := by
    simpa using hr.iterate_mem_sphere (Metric.mem_ball.mp hyr) (Metric.mem_sphere.mpr rfl) le_rfl
  exact mem_maxSiegelDiskOn_iff.mpr
    ⟨r, hr, Metric.mem_ball.mpr ((Metric.mem_sphere.mp hfy).trans_lt (Metric.mem_ball.mp hyr))⟩

/-- Forward invariance of `maxSiegelDisk f x₀` under `f`. -/
theorem mapsTo_maxSiegelDisk : Set.MapsTo f (maxSiegelDisk f x₀) (maxSiegelDisk f x₀) := by
  rw [← maxSiegelDiskOn_univ]
  exact mapsTo_maxSiegelDiskOn

/-- Exact identification of `maxSiegelDiskOn f V x₀` with `Metric.ball x₀ R` when `R` is the
largest Siegel disk radius inside `V`. -/
theorem maxSiegelDiskOn_eq_ball (hR : IsSiegelDiskRadiusOn f V x₀ R)
    (hmax : ∀ r > R, ¬ IsSiegelDiskRadiusOn f V x₀ r) :
    maxSiegelDiskOn f V x₀ = Metric.ball x₀ R := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_)
    (ball_subset_maxSiegelDiskOn_of_isSiegelDiskRadiusOn hR)
  obtain ⟨r, hr, hyr⟩ := mem_maxSiegelDiskOn_iff.mp hy
  exact Metric.ball_subset_ball (le_of_not_gt fun hgt ↦ hmax r hgt hr) hyr

/-- Exact identification of `maxSiegelDisk f x₀` with `Metric.ball x₀ R` when `R` is the largest
Siegel disk radius. -/
theorem maxSiegelDisk_eq_ball (hR : IsSiegelDiskRadius f x₀ R)
    (hmax : ∀ r > R, ¬ IsSiegelDiskRadius f x₀ r) :
    maxSiegelDisk f x₀ = Metric.ball x₀ R := by
  rw [← maxSiegelDiskOn_univ]
  exact maxSiegelDiskOn_eq_ball (isSiegelDiskRadiusOn_univ_iff.mpr hR)
    (fun r hr h ↦ hmax r hr (isSiegelDiskRadiusOn_univ_iff.mp h))

end SiegelDisk

/-! ### Repelling fixed-point witness on `ℂ_[p]` -/

namespace PadicComplex

/-- Unconditional non-degenerate witness of a repelling fixed point and metric repeller on
`ℂ_[p]`: `φ x = (p : ℂ_[p])⁻¹ * x` fixes `0` with multiplier `(p : ℂ_[p])⁻¹` of norm `p > 1`. -/
theorem exists_isRepellingFixedPt_and_isRepeller_padicComplex (p : ℕ) [Fact p.Prime] :
    ∃ φ : ℂ_[p] → ℂ_[p],
      Function.IsFixedPt φ 0 ∧
      deriv φ 0 = (p : ℂ_[p])⁻¹ ∧
      ‖deriv φ 0‖ = (p : ℝ) ∧
      (1 : ℝ) < p ∧
      IsRepellingFixedPt φ 0 ∧
      IsRepeller φ 0 := by
  let φ : ℂ_[p] → ℂ_[p] := fun x ↦ (p : ℂ_[p])⁻¹ * x
  have hfix : Function.IsFixedPt φ 0 := by simp [Function.IsFixedPt, φ]
  have hderiv : deriv φ 0 = (p : ℂ_[p])⁻¹ := by
    have hd : HasDerivAt φ ((p : ℂ_[p])⁻¹ * 1) 0 := by
      simpa only [φ, id_eq] using (hasDerivAt_id (0 : ℂ_[p])).const_mul (p : ℂ_[p])⁻¹
    simpa only [mul_one] using hd.deriv
  have hnorm : ‖deriv φ 0‖ = (p : ℝ) := by
    have hcast : ((p : ℚ_[p]) : ℂ_[p]) = (p : ℂ_[p]) := by norm_cast
    rw [hderiv, norm_inv, ← hcast, _root_.PadicComplex.norm_extends', Padic.norm_p, inv_inv]
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hrepPt : IsRepellingFixedPt φ 0 := isRepellingFixedPt_iff.mpr ⟨hfix, hnorm ▸ hp1⟩
  exact ⟨φ, hfix, hderiv, hnorm, hp1, hrepPt, hrepPt.isRepeller⟩

end PadicComplex

end Dynamics

end Papers.arxiv_2101_05750

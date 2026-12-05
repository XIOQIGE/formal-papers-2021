module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rezki Chemlal, "A note on combining chaotic
   dynamical systems using the fuzzy logic XOR operator", arXiv:2101.00053,
   https://arxiv.org/abs/2101.00053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.CellularAutomaton.Equicontinuity
public import PaperLib.Dynamics.Ergodic.ErgodicBasin
public import PaperLib.Dynamics.Interval.VellekoopBerglund
public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2101_00053.Defs

import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Topological Dynamics, Ergodicity, and Devaney Chaos on Real Intervals

This module formalizes Section 2 (`main.tex:89-183`) of Rezki Chemlal's paper *"A note on
combining chaotic dynamical systems using the fuzzy logic XOR operator"* (`arXiv:2101.00053`),
bridging the paper's topological-dynamics, ergodic-theoretic, and interval-chaos definitions to
canonical `Mathlib` and `PaperLib` foundations under standard Lean axioms.

## Main declarations

- **Equicontinuity, sensitivity, expansivity, transitivity, mixing, and witnesses**:
  `isPointwiseSensitive_iff_not_isEquicontinuousAt`,
  `isPointwiseSensitive_iff_equicontinuityPoints_eq_empty`,
  `hasSensitiveDependence_isPointwiseSensitive`, `isPositivelyExpansive_iff_le`,
  `IsPositiveTransitive.isTopologicallyTransitive`,
  `isPositiveTransitive_iff_isTopologicallyTransitive_of_noIsolatedPoints`,
  `isPositiveTransitive_iff_isPointTransitive_of_noIsolatedPoints`,
  `isPositiveTransitive_iff_isPointTransitive_compact`,
  `IsTopologicallyMixing.isPositiveTransitive`,
  `tentMapIcc_half_isEventuallyPeriodicPt_not_periodic`,
  `constZeroIcc_isEventuallyPeriodicSystem_not_periodic`.
- **Measure preservation, topological support, and ergodicity**:
  `ergodic_iff_forall_measure_inter_preimage_pos`, `mapsTo_support_of_measurePreserving_continuous`,
  `isTopologicallyTransitiveOn_iff_restrict`, `isTopologicallyTransitiveOn_support_of_ergodic`,
  `isTopologicallyTransitive_restrict_support_of_ergodic`, `support_volume_real_eq_univ`,
  `support_volume_restrict_Icc`, `isTopologicallyTransitive_Icc_of_ergodic_lebesgue`,
  `isTopologicallyTransitive_restrict_unitIcc_of_ergodic_lebesgue`,
  `isTopologicallyTransitiveOn_unitIcc_of_ergodic_lebesgue`,
  `isTopologicallyTransitiveOn_unitIcc_of_ergodic_volume_restrict`.
- **Devaney chaos, Banks--Brooks, and Vellekoop--Berglund (Proposition 2)**:
  `banks_brooks_sensitive`, `banks_brooks_sensitive_of_isPositiveTransitive`,
  `banks_brooks_devaney_iff`, `prop1_devaney_iff_transitive_Icc`,
  `prop1_devaney_iff_positiveTransitive_Icc`, `prop1_devaney_iff_pointTransitive_Icc`,
  `prop1_devaney_iff_transitive_unitIcc`, `prop1_devaney_iff_transitiveOn_unitIcc`,
  `prop1_devaney_iff_positiveTransitive_unitIcc`, `prop1_devaney_iff_transitive_interval`,
  `prop1_devaney_iff_transitive_subtype_interval`, `prop1_ergodic_lebesgue_implies_devaney_unitIcc`,
  `prop1_ergodic_lebesgue_implies_devaneyOn_unitIcc`.
-/

public section

namespace Papers.arxiv_2101_00053

open Filter Function MeasureTheory Set Topology

/-! ### 1. Equicontinuity, sensitivity, expansivity, transitivity, and mixing -/

section TopologicalDynamicsSection2

/-- A map $F : X \to X$ on a pseudometric space is pointwise sensitive if and only if no point of
$X$ is an equicontinuity point of the forward iterates of $F$. -/
theorem isPointwiseSensitive_iff_not_isEquicontinuousAt
    {X : Type*} [PseudoMetricSpace X] {F : X → X} :
    IsPointwiseSensitive F ↔ ∀ x : X, ¬ Dynamics.IsEquicontinuousAt F x := by
  simp only [isPointwiseSensitive_iff, Dynamics.isEquicontinuousAt_iff_dist]
  push Not
  refine forall_congr' fun x ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦
    forall_congr' fun δ ↦ imp_congr_right fun _ ↦ exists_congr fun y ↦ ?_
  rw [dist_comm y x]
  refine and_congr_right fun _ ↦ exists_congr fun n ↦ ?_
  rw [dist_comm (F^[n] y) (F^[n] x)]

/-- Pointwise sensitivity of $F$ holds if and only if the set of equicontinuity points of $F$ is
empty. -/
theorem isPointwiseSensitive_iff_equicontinuityPoints_eq_empty
    {X : Type*} [PseudoMetricSpace X] {F : X → X} :
    IsPointwiseSensitive F ↔ Dynamics.equicontinuityPoints F = ∅ := by
  rw [isPointwiseSensitive_iff_not_isEquicontinuousAt, Set.eq_empty_iff_forall_notMem]
  simp only [Dynamics.mem_equicontinuityPoints_iff]

/-- Uniform metric sensitive dependence implies pointwise sensitivity. -/
theorem hasSensitiveDependence_isPointwiseSensitive
    {X : Type*} [PseudoMetricSpace X] {F : X → X}
    (h : Dynamics.HasSensitiveDependence F) : IsPointwiseSensitive F := by
  obtain ⟨δ, hδ, hsens⟩ := Dynamics.hasSensitiveDependence_iff.mp h
  rw [isPointwiseSensitive_iff]
  intro x
  refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
  obtain ⟨y, hxy, n, hn⟩ := hsens x ε hε
  exact ⟨y, by rwa [dist_comm], n, by rwa [dist_comm]⟩

/-- Metric positive expansivity is equivalent to separation by at least $\varepsilon > 0$ ($\ge$)
for every pair of distinct points. -/
theorem isPositivelyExpansive_iff_le
    {X : Type*} [PseudoMetricSpace X] {F : X → X} :
    Dynamics.IsPositivelyExpansive F ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ n : ℕ, ε ≤ dist (F^[n] x) (F^[n] y) := by
  simp only [Dynamics.isPositivelyExpansive_iff, Dynamics.isPositivelyExpansiveWith_iff_exists_gt]
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun x y hxy ↦ ?_⟩,
    fun ⟨ε, hε, h⟩ ↦ ⟨ε / 2, half_pos hε, fun x y hxy ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := h hxy
    exact ⟨n, hn.le⟩
  · obtain ⟨n, hn⟩ := h hxy
    exact ⟨n, (half_lt_self hε).trans_le hn⟩

/-- Positive-time topological transitivity implies standard topological transitivity. -/
theorem IsPositiveTransitive.isTopologicallyTransitive
    {X : Type*} [TopologicalSpace X] {F : X → X} (h : IsPositiveTransitive F) :
    Dynamics.IsTopologicallyTransitive F := by
  rw [Dynamics.isTopologicallyTransitive_iff_preimage]
  intro U V hU hUne hV hVne
  obtain ⟨n, _, hn⟩ := (isPositiveTransitive_iff.mp h) U V hU hUne hV hVne
  exact ⟨n, hn⟩

/-- On a Hausdorff space without isolated points (`[PerfectSpace X]`), positive-time topological
transitivity is equivalent to standard topological transitivity. -/
theorem isPositiveTransitive_iff_isTopologicallyTransitive_of_noIsolatedPoints
    {X : Type*} [TopologicalSpace X] [T2Space X] [PerfectSpace X] {F : X → X} :
    IsPositiveTransitive F ↔ Dynamics.IsTopologicallyTransitive F := by
  rw [Dynamics.isTopologicallyTransitive_iff_exists_pos_of_noIsolatedPoints,
    isPositiveTransitive_iff]
  simp only [Set.image_inter_nonempty_iff]

/-- On a nonempty second-countable Baire Hausdorff space without isolated points, a continuous
self-map is positively transitive if and only if it is point-transitive (admits a dense forward
orbit). -/
theorem isPositiveTransitive_iff_isPointTransitive_of_noIsolatedPoints
    {X : Type*} [TopologicalSpace X] [T2Space X] [PerfectSpace X]
    [SecondCountableTopology X] [BaireSpace X] [Nonempty X]
    {F : X → X} (hF : Continuous F) :
    IsPositiveTransitive F ↔ Dynamics.IsPointTransitive F :=
  isPositiveTransitive_iff_isTopologicallyTransitive_of_noIsolatedPoints.trans
    (Dynamics.isTopologicallyTransitive_iff_isPointTransitive_of_noIsolatedPoints hF)

/-- On a nonempty compact metric space without isolated points, a continuous self-map is positively
transitive if and only if it admits a point with dense forward orbit. -/
theorem isPositiveTransitive_iff_isPointTransitive_compact
    {X : Type*} [MetricSpace X] [CompactSpace X] [PerfectSpace X] [Nonempty X]
    {F : X → X} (hF : Continuous F) :
    IsPositiveTransitive F ↔ Dynamics.IsPointTransitive F :=
  isPositiveTransitive_iff_isPointTransitive_of_noIsolatedPoints hF

/-- Every topologically mixing self-map is positively topologically transitive. -/
theorem IsTopologicallyMixing.isPositiveTransitive
    {X : Type*} [TopologicalSpace X] {F : X → X}
    (h : Dynamics.IsTopologicallyMixing F) : IsPositiveTransitive F := by
  rw [isPositiveTransitive_iff]
  intro U V hU hUne hV hVne
  obtain ⟨N, hN⟩ := (Dynamics.isTopologicallyMixing_iff_preimage.mp h) U V hU hUne hV hVne
  exact ⟨N + 1, Nat.le_add_left 1 N, hN (N + 1) (Nat.le_succ N)⟩

/-- Witness separating eventual periodicity from periodicity of a point: for `Dynamics.tentMapIcc`,
$x = 1 / 2$ maps in two steps to the fixed point $0$, so it is eventually periodic yet not
periodic. -/
theorem tentMapIcc_half_isEventuallyPeriodicPt_not_periodic :
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    IsEventuallyPeriodicPt Dynamics.tentMapIcc x₀ ∧
      x₀ ∉ Function.periodicPts Dynamics.tentMapIcc := by
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let z₁ : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hx₀1 : Dynamics.tentMapIcc x₀ = z₁ := by
    apply Subtype.ext
    rw [Dynamics.coe_tentMapIcc, Dynamics.tentMap_of_le_half (by norm_num)]
    norm_num
  have hz₁0 : Dynamics.tentMapIcc z₁ = z₀ := by
    apply Subtype.ext
    rw [Dynamics.coe_tentMapIcc, Dynamics.tentMap_one]
  have hz₀0 : Dynamics.tentMapIcc z₀ = z₀ := by
    apply Subtype.ext
    rw [Dynamics.coe_tentMapIcc, Dynamics.tentMap_zero]
  have hiter0 : ∀ k : ℕ, Dynamics.tentMapIcc^[k] z₀ = z₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hz₀0]
  have hx₀2 : Dynamics.tentMapIcc^[2] x₀ = z₀ := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hx₀1, hz₁0]
  refine ⟨isEventuallyPeriodicPt_iff.mpr ⟨2, ?_⟩, ?_⟩
  · refine ⟨1, Nat.zero_lt_one, ?_⟩
    rw [hx₀2, Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one, hz₀0]
  · rintro ⟨p, hp_pos, hp⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp_pos) with h1 | hp_gt
    · rw [← h1, Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one, hx₀1] at hp
      have := congrArg Subtype.val hp
      dsimp [z₁, x₀] at this
      norm_num at this
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 2 := ⟨p - 2, by omega⟩
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_add_apply, hx₀2,
        hiter0 k] at hp
      have := congrArg Subtype.val hp
      dsimp [z₀, x₀] at this
      norm_num at this

/-- Witness separating eventually periodic systems from periodic systems: the constant map
$x \mapsto 0$ on $[0, 1]$ is eventually periodic ($m = 1, p = 1$) yet not periodic. -/
theorem constZeroIcc_isEventuallyPeriodicSystem_not_periodic :
    let F : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
      fun _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩
    IsEventuallyPeriodicSystem F ∧ ¬ IsPeriodicSystem F := by
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let z₁ : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let F : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun _ ↦ z₀
  refine ⟨isEventuallyPeriodicSystem_iff.mpr ⟨1, 1, Nat.zero_lt_one, fun x ↦ ?_⟩, ?_⟩
  · rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one]
  · rw [isPeriodicSystem_iff]
    rintro ⟨p, hp, hfix⟩
    have h1 := hfix z₁
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 1 := ⟨p - 1, by omega⟩
    rw [Function.iterate_succ_apply'] at h1
    have := congrArg Subtype.val h1
    dsimp [F, z₀, z₁] at this
    norm_num at this

end TopologicalDynamicsSection2

/-! ### 2. Measure-preserving maps, topological support, and ergodicity -/

section ErgodicAndSupport

private lemma coe_restrict_iterate {X : Type*} {F : X → X} {s : Set X} (hs : Set.MapsTo F s s)
    (n : ℕ) (x : s) : ((hs.restrict F s s)^[n] x : X) = F^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg F (ih x)

/-- Orbit-intersection characterization of ergodicity for a finite measure-preserving
transformation: $(X, F, \mu)$ is ergodic if and only if for every pair of measurable sets $U, V$
of positive measure there exists $n \in \mathbb{N}$ with $\mu(U \cap F^{[-n]}(V)) > 0$. -/
theorem ergodic_iff_forall_measure_inter_preimage_pos
    {X : Type*} [MeasurableSpace X] {F : X → X} {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsFiniteMeasure μ] (hmp : MeasureTheory.MeasurePreserving F μ μ) :
    Ergodic F μ ↔
      ∀ U V : Set X, MeasurableSet U → 0 < μ U → MeasurableSet V → 0 < μ V →
        ∃ n : ℕ, 0 < μ (U ∩ F^[n] ⁻¹' V) := by
  rw [hmp.ergodic_iff_exists_measure_inter_ne_zero]
  refine ⟨fun h U V hU hμU hV hμV ↦ ?_, fun h V U hV hU hμV hμU ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h V U hV hU hμV.ne' hμU.ne'
    exact ⟨n, by rwa [Set.inter_comm, pos_iff_ne_zero]⟩
  · obtain ⟨n, hn⟩ := h U V hU (pos_iff_ne_zero.mpr hμU) hV (pos_iff_ne_zero.mpr hμV)
    exact ⟨n, by rwa [Set.inter_comm, ← pos_iff_ne_zero]⟩

/-- A continuous $\mu$-preserving map leaves the topological support `Measure.support μ`
forward-invariant. -/
theorem mapsTo_support_of_measurePreserving_continuous
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : X → X} {μ : MeasureTheory.Measure X}
    (hF : Continuous F) (hmp : MeasureTheory.MeasurePreserving F μ μ) :
    Set.MapsTo F (MeasureTheory.Measure.support μ) (MeasureTheory.Measure.support μ) := by
  intro x hx
  rw [MeasureTheory.Measure.support_eq_forall_isOpen] at hx ⊢
  intro U hxU hU
  have hpos : 0 < μ (F ⁻¹' U) := hx (F ⁻¹' U) hxU (hU.preimage hF)
  rwa [hmp.measure_preimage hU.measurableSet.nullMeasurableSet] at hpos

/-- Equivalence between subset-relative topological transitivity `IsTopologicallyTransitiveOn F s`
and standard topological transitivity of the induced restriction `hs.restrict F s s` on `↥s`. -/
theorem isTopologicallyTransitiveOn_iff_restrict
    {X : Type*} [TopologicalSpace X] {F : X → X} {s : Set X} (hs : Set.MapsTo F s s) :
    Dynamics.IsTopologicallyTransitiveOn F s ↔
      Dynamics.IsTopologicallyTransitive (hs.restrict F s s) := by
  rw [Dynamics.isTopologicallyTransitiveOn_iff, Dynamics.isTopologicallyTransitive_iff]
  constructor
  · intro h U' V' hU' ⟨x, hx⟩ hV' ⟨y, hy⟩
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hU'
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hV'
    obtain ⟨n, z, ⟨w, ⟨hwU, hws⟩, hw_eq⟩, hzV, _⟩ :=
      h U V hU hV ⟨x.1, hx, x.2⟩ ⟨y.1, hy, y.2⟩
    refine ⟨n, (hs.restrict F s s)^[n] ⟨w, hws⟩, ⟨⟨w, hws⟩, hwU, rfl⟩, ?_⟩
    change ((hs.restrict F s s)^[n] ⟨w, hws⟩ : X) ∈ V
    rwa [coe_restrict_iterate, hw_eq]
  · intro h U V hU hV ⟨x, hxU, hxs⟩ ⟨y, hyV, hys⟩
    obtain ⟨n, z, ⟨w, hwU, hfw⟩, hzV⟩ := h (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' V)
      (hU.preimage continuous_subtype_val) ⟨⟨x, hxs⟩, hxU⟩
      (hV.preimage continuous_subtype_val) ⟨⟨y, hys⟩, hyV⟩
    refine ⟨n, (z : X), ⟨(w : X), ⟨hwU, w.2⟩, ?_⟩, hzV, z.2⟩
    calc F^[n] (w : X) = ((hs.restrict F s s)^[n] w : X) := (coe_restrict_iterate hs n w).symm
      _ = (z : X) := congrArg Subtype.val hfw

/-- Every continuous ergodic transformation on a second-countable Borel space with a finite
invariant measure is topologically transitive on the topological support of the measure. -/
theorem isTopologicallyTransitiveOn_support_of_ergodic
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {F : X → X} {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure μ]
    (hF : Continuous F) (herg : Ergodic F μ) :
    Dynamics.IsTopologicallyTransitiveOn F (MeasureTheory.Measure.support μ) := by
  rw [Dynamics.isTopologicallyTransitiveOn_iff]
  intro U V hU hV ⟨u, huU, hu_supp⟩ ⟨v, hvV, hv_supp⟩
  rw [MeasureTheory.Measure.support_eq_forall_isOpen] at hu_supp hv_supp
  have hμU : 0 < μ U := hu_supp U huU hU
  have hμV : 0 < μ V := hv_supp V hvV hV
  obtain ⟨n, hn_pos⟩ :=
    (ergodic_iff_forall_measure_inter_preimage_pos herg.toMeasurePreserving).mp herg
      U V hU.measurableSet hμU hV.measurableSet hμV
  obtain ⟨x, ⟨hxU, hxV⟩, hx_supp⟩ := MeasureTheory.Measure.nonempty_inter_support_of_pos hn_pos
  have hmaps :=
    (mapsTo_support_of_measurePreserving_continuous hF herg.toMeasurePreserving).iterate n
  exact ⟨n, F^[n] x, ⟨x, ⟨hxU, hx_supp⟩, rfl⟩, hxV, hmaps hx_supp⟩

/-- Restriction of a continuous ergodic transformation to the subtype of its measure support is
topologically transitive. -/
theorem isTopologicallyTransitive_restrict_support_of_ergodic
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {F : X → X} {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure μ]
    (hF : Continuous F) (herg : Ergodic F μ) :
    Dynamics.IsTopologicallyTransitive
      ((mapsTo_support_of_measurePreserving_continuous hF herg.toMeasurePreserving).restrict
        F (MeasureTheory.Measure.support μ) (MeasureTheory.Measure.support μ)) :=
  (isTopologicallyTransitiveOn_iff_restrict _).mp
    (isTopologicallyTransitiveOn_support_of_ergodic hF herg)

/-- The topological support of Lebesgue measure on $\mathbb{R}$ is all of $\mathbb{R}$. -/
theorem support_volume_real_eq_univ :
    MeasureTheory.Measure.support (MeasureTheory.volume : MeasureTheory.Measure ℝ) = Set.univ :=
  MeasureTheory.Measure.support_eq_univ

/-- The topological support of Lebesgue measure restricted to $[a, b]$ ($a < b$) equals $[a, b]$. -/
theorem support_volume_restrict_Icc {a b : ℝ} (hab : a < b) :
    MeasureTheory.Measure.support
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc a b)) =
        Set.Icc a b := by
  refine Subset.antisymm
    (MeasureTheory.Measure.support_subset_of_isClosed isClosed_Icc
      (ae_restrict_mem measurableSet_Icc)) ?_
  · intro x hx
    rw [MeasureTheory.Measure.support_eq_forall_isOpen]
    intro U hxU hU
    have hx_cl : x ∈ closure (Set.Ioo a b) := by rwa [closure_Ioo hab.ne]
    obtain ⟨y, hyU, hyIoo⟩ := (mem_closure_iff_nhds.mp hx_cl) U (hU.mem_nhds hxU)
    have hpos : 0 < MeasureTheory.volume (U ∩ Set.Ioo a b) :=
      (hU.inter isOpen_Ioo).measure_pos _ ⟨y, hyU, hyIoo⟩
    rw [MeasureTheory.Measure.restrict_apply hU.measurableSet]
    exact hpos.trans_le (measure_mono (Set.inter_subset_inter_right U Set.Ioo_subset_Icc_self))

private lemma isFiniteMeasure_volume_comap_Icc (a b : ℝ) :
    MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.comap (Subtype.val : Set.Icc a b → ℝ)) := by
  refine ⟨?_⟩
  have hmem := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := a) (b := b))
  rw [hmem.comap_apply, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private lemma isOpenPosMeasure_volume_comap_Icc {a b : ℝ} (hab : a < b) :
    (MeasureTheory.volume.comap (Subtype.val : Set.Icc a b → ℝ)).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hxU⟩ ↦ ?_⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  have hx_cl : (x : ℝ) ∈ closure (Set.Ioo a b) := by rw [closure_Ioo hab.ne]; exact x.2
  obtain ⟨y, hyV, hyIoo⟩ := (mem_closure_iff_nhds.mp hx_cl) V (hV.mem_nhds hxU)
  have hpos : 0 < MeasureTheory.volume (V ∩ Set.Ioo a b) :=
    (hV.inter isOpen_Ioo).measure_pos _ ⟨y, hyV, hyIoo⟩
  have hmem := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := a) (b := b))
  rw [hmem.comap_apply, Subtype.image_preimage_coe, Set.inter_comm]
  exact (hpos.trans_le
    (measure_mono (Set.inter_subset_inter_right V Set.Ioo_subset_Icc_self))).ne'

/-- Any continuous map $f : [a, b] \to [a, b]$ ($a < b$) that is ergodic with respect to the
subspace Lebesgue measure is topologically transitive. -/
theorem isTopologicallyTransitive_Icc_of_ergodic_lebesgue
    {a b : ℝ} (hab : a < b) {f : Set.Icc a b → Set.Icc a b} (hf : Continuous f)
    (herg : Ergodic f (MeasureTheory.volume.comap Subtype.val)) :
    Dynamics.IsTopologicallyTransitive f := by
  have _ : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.comap (Subtype.val : Set.Icc a b → ℝ)) :=
    isFiniteMeasure_volume_comap_Icc a b
  have _ : (MeasureTheory.volume.comap (Subtype.val : Set.Icc a b → ℝ)).IsOpenPosMeasure :=
    isOpenPosMeasure_volume_comap_Icc hab
  exact MeasureTheory.isTopologicallyTransitive_of_ergodic hf herg

/-- Any continuous map $f : [0, 1] \to [0, 1]$ ergodic with respect to the subspace Lebesgue
measure is topologically transitive. -/
theorem isTopologicallyTransitive_restrict_unitIcc_of_ergodic_lebesgue
    {f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1} (hf : Continuous f)
    (herg : Ergodic f (MeasureTheory.volume.comap Subtype.val)) :
    Dynamics.IsTopologicallyTransitive f :=
  isTopologicallyTransitive_Icc_of_ergodic_lebesgue zero_lt_one hf herg

/-- If $F : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, 1]$, leaves $[0, 1]$ invariant, and
restricts to an ergodic map with respect to the subspace Lebesgue measure on $[0, 1]$, then $F$ is
topologically transitive on $[0, 1]$. -/
theorem isTopologicallyTransitiveOn_unitIcc_of_ergodic_lebesgue
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Icc 0 1))
    (hmaps : Set.MapsTo F (Set.Icc 0 1) (Set.Icc 0 1))
    (herg : Ergodic (hmaps.restrict F (Set.Icc 0 1) (Set.Icc 0 1))
      (MeasureTheory.volume.comap Subtype.val)) :
    Dynamics.IsTopologicallyTransitiveOn F (Set.Icc 0 1) := by
  have hcont_sub : Continuous (hmaps.restrict F (Set.Icc 0 1) (Set.Icc 0 1)) :=
    (continuous_induced_rng (f := Subtype.val)).mpr
      (continuousOn_iff_continuous_domRestrict.mp hcont)
  exact (isTopologicallyTransitiveOn_iff_restrict hmaps).mpr
    (isTopologicallyTransitive_restrict_unitIcc_of_ergodic_lebesgue hcont_sub herg)

/-- If $F : \mathbb{R} \to \mathbb{R}$ is continuous and ergodic for the ambient Lebesgue measure
restricted to $[0, 1]$, then $F$ is topologically transitive on $[0, 1]$. -/
theorem isTopologicallyTransitiveOn_unitIcc_of_ergodic_volume_restrict
    {F : ℝ → ℝ} (hF : Continuous F)
    (herg : Ergodic F
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc 0 1))) :
    Dynamics.IsTopologicallyTransitiveOn F (Set.Icc 0 1) := by
  have hsupp := support_volume_restrict_Icc (a := (0 : ℝ)) (b := 1) zero_lt_one
  rw [← hsupp]
  exact isTopologicallyTransitiveOn_support_of_ergodic hF herg

end ErgodicAndSupport

/-! ### 3. Devaney chaos, Banks--Brooks, and Vellekoop--Berglund -/

section DevaneyAndVellekoopBerglund

private lemma perfectSpace_Icc {a b : ℝ} (hab : a < b) : PerfectSpace ↥(Set.Icc a b) := by
  have _ : ConnectedSpace ↥(Set.Icc a b) := Subtype.connectedSpace (isConnected_Icc hab.le)
  have _ : Nontrivial ↥(Set.Icc a b) :=
    ⟨⟨⟨a, left_mem_Icc.mpr hab.le⟩, ⟨b, right_mem_Icc.mpr hab.le⟩,
      fun h ↦ hab.ne (congrArg Subtype.val h)⟩⟩
  infer_instance

/-- Banks--Brooks--Cairns--Davis--Stacey redundancy theorem: on any infinite metric space,
continuity, topological transitivity, and dense periodic points imply sensitive dependence on
initial conditions. -/
theorem banks_brooks_sensitive
    {X : Type*} [MetricSpace X] [Infinite X] {f : X → X}
    (hcont : Continuous f) (htrans : Dynamics.IsTopologicallyTransitive f)
    (hdense : Dense (Function.periodicPts f)) :
    Dynamics.HasSensitiveDependence f :=
  Dynamics.hasSensitiveDependence_of_isTopologicallyTransitive_dense_periodicPts hcont htrans hdense

/-- Positive-time formulation of the Banks--Brooks--Cairns--Davis--Stacey theorem. -/
theorem banks_brooks_sensitive_of_isPositiveTransitive
    {X : Type*} [MetricSpace X] [Infinite X] {f : X → X}
    (hcont : Continuous f) (htrans : IsPositiveTransitive f)
    (hdense : Dense (Function.periodicPts f)) :
    Dynamics.HasSensitiveDependence f :=
  banks_brooks_sensitive hcont htrans.isTopologicallyTransitive hdense

/-- Three-condition characterization of Devaney chaos on an infinite metric space. -/
theorem banks_brooks_devaney_iff
    {X : Type*} [MetricSpace X] [Infinite X] {f : X → X} :
    Dynamics.IsMetricDevaneyChaotic f ↔
      Continuous f ∧ Dynamics.IsTopologicallyTransitive f ∧ Dense (Function.periodicPts f) :=
  Dynamics.isMetricDevaneyChaotic_iff_of_infinite

/-- Vellekoop--Berglund characterization on a compact interval $[a, b]$ ($a < b$): a self-map is
metric Devaney chaotic if and only if it is continuous and topologically transitive. -/
theorem prop1_devaney_iff_transitive_Icc
    {a b : ℝ} (hab : a < b) {f : Set.Icc a b → Set.Icc a b} :
    Dynamics.IsMetricDevaneyChaotic f ↔ Continuous f ∧ Dynamics.IsTopologicallyTransitive f :=
  Dynamics.isMetricDevaneyChaotic_iff_isTopologicallyTransitive_Icc hab

/-- Positive-time transitivity characterization of Devaney chaos on $[a, b]$ ($a < b$). -/
theorem prop1_devaney_iff_positiveTransitive_Icc
    {a b : ℝ} (hab : a < b) {f : Set.Icc a b → Set.Icc a b} :
    Dynamics.IsMetricDevaneyChaotic f ↔ Continuous f ∧ IsPositiveTransitive f := by
  have _ : PerfectSpace ↥(Set.Icc a b) := perfectSpace_Icc hab
  rw [prop1_devaney_iff_transitive_Icc hab,
    isPositiveTransitive_iff_isTopologicallyTransitive_of_noIsolatedPoints]

/-- Dense-orbit characterization of Devaney chaos on $[a, b]$ ($a < b$). -/
theorem prop1_devaney_iff_pointTransitive_Icc
    {a b : ℝ} (hab : a < b) {f : Set.Icc a b → Set.Icc a b} :
    Dynamics.IsMetricDevaneyChaotic f ↔ Continuous f ∧ Dynamics.IsPointTransitive f := by
  have _ : PerfectSpace ↥(Set.Icc a b) := perfectSpace_Icc hab
  have _ : Nonempty ↥(Set.Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab.le⟩⟩
  rw [prop1_devaney_iff_transitive_Icc hab]
  refine and_congr_right fun hcont ↦ ?_
  exact Dynamics.isTopologicallyTransitive_iff_isPointTransitive_of_noIsolatedPoints hcont

/-- Vellekoop--Berglund characterization on $[0, 1]$ for an invariant self-map of $\mathbb{R}$. -/
theorem prop1_devaney_iff_transitive_unitIcc
    {f : ℝ → ℝ} (hmaps : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1)) :
    Dynamics.IsMetricDevaneyChaoticOn f (Set.Icc 0 1) ↔
      ContinuousOn f (Set.Icc 0 1) ∧
        Dynamics.IsTopologicallyTransitive (hmaps.restrict f (Set.Icc 0 1) (Set.Icc 0 1)) :=
  Dynamics.isMetricDevaneyChaoticOn_iff_isTopologicallyTransitive_interval ordConnected_Icc
    ⟨0, left_mem_Icc.mpr zero_le_one, 1, right_mem_Icc.mpr zero_le_one, zero_ne_one⟩ hmaps

/-- Subset-relative transitivity formulation of Devaney chaos on $[0, 1]$. -/
theorem prop1_devaney_iff_transitiveOn_unitIcc
    {f : ℝ → ℝ} (hmaps : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1)) :
    Dynamics.IsMetricDevaneyChaoticOn f (Set.Icc 0 1) ↔
      ContinuousOn f (Set.Icc 0 1) ∧ Dynamics.IsTopologicallyTransitiveOn f (Set.Icc 0 1) := by
  rw [prop1_devaney_iff_transitive_unitIcc hmaps, isTopologicallyTransitiveOn_iff_restrict hmaps]

/-- Positive-time transitivity formulation of Devaney chaos on $[0, 1]$. -/
theorem prop1_devaney_iff_positiveTransitive_unitIcc
    {f : ℝ → ℝ} (hmaps : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1)) :
    Dynamics.IsMetricDevaneyChaoticOn f (Set.Icc 0 1) ↔
      ContinuousOn f (Set.Icc 0 1) ∧
        IsPositiveTransitive (hmaps.restrict f (Set.Icc 0 1) (Set.Icc 0 1)) := by
  have _ : PerfectSpace ↥(Set.Icc (0 : ℝ) 1) := perfectSpace_Icc zero_lt_one
  rw [prop1_devaney_iff_transitive_unitIcc hmaps,
    isPositiveTransitive_iff_isTopologicallyTransitive_of_noIsolatedPoints]

/-- Vellekoop--Berglund characterization on any forward-invariant nondegenerate real interval. -/
theorem prop1_devaney_iff_transitive_interval
    {I : Set ℝ} (hI : I.OrdConnected) (hI_nt : I.Nontrivial)
    {f : ℝ → ℝ} (hmaps : Set.MapsTo f I I) :
    Dynamics.IsMetricDevaneyChaoticOn f I ↔
      ContinuousOn f I ∧ Dynamics.IsTopologicallyTransitive (hmaps.restrict f I I) :=
  Dynamics.isMetricDevaneyChaoticOn_iff_isTopologicallyTransitive_interval hI hI_nt hmaps

/-- Vellekoop--Berglund characterization on the subtype of any nondegenerate real interval. -/
theorem prop1_devaney_iff_transitive_subtype_interval
    {I : Set ℝ} (hI : I.OrdConnected) (hI_nt : I.Nontrivial) {f : ↥I → ↥I} :
    Dynamics.IsMetricDevaneyChaotic f ↔ Continuous f ∧ Dynamics.IsTopologicallyTransitive f :=
  Dynamics.isMetricDevaneyChaotic_iff_isTopologicallyTransitive_interval hI hI_nt

/-- A continuous map $f : [0, 1] \to [0, 1]$ ergodic with respect to the subspace Lebesgue measure
is metric Devaney chaotic. -/
theorem prop1_ergodic_lebesgue_implies_devaney_unitIcc
    {f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1} (hf : Continuous f)
    (herg : Ergodic f (MeasureTheory.volume.comap Subtype.val)) :
    Dynamics.IsMetricDevaneyChaotic f :=
  (prop1_devaney_iff_transitive_Icc zero_lt_one).mpr
    ⟨hf, isTopologicallyTransitive_restrict_unitIcc_of_ergodic_lebesgue hf herg⟩

/-- If $f : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, 1]$, leaves $[0, 1]$ invariant, and
restricts to an ergodic map with respect to the subspace Lebesgue measure, then $f$ is metric
Devaney chaotic on $[0, 1]$. -/
theorem prop1_ergodic_lebesgue_implies_devaneyOn_unitIcc
    {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc 0 1))
    (hmaps : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1))
    (herg : Ergodic (hmaps.restrict f (Set.Icc 0 1) (Set.Icc 0 1))
      (MeasureTheory.volume.comap Subtype.val)) :
    Dynamics.IsMetricDevaneyChaoticOn f (Set.Icc 0 1) :=
  (prop1_devaney_iff_transitiveOn_unitIcc hmaps).mpr
    ⟨hcont, isTopologicallyTransitiveOn_unitIcc_of_ergodic_lebesgue hcont hmaps herg⟩

end DevaneyAndVellekoopBerglund

end Papers.arxiv_2101_00053

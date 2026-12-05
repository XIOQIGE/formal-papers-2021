module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Logan S. Fox, "Geodesic bicombings on some
   hyperspaces", arXiv:2106.12681v2, https://arxiv.org/abs/2106.12681. Original paper copyright
   (c) 2021-2022 Logan S. Fox, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.RealTree
public import PaperLib.Analysis.MetricGraph.TreeConvexity
public import PaperLib.Geometry.Metric.BusemannSpace
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import Papers.arxiv_2106_12681.ConicalBicombing
public import Papers.arxiv_2106_12681.Hyperspace
public import Papers.arxiv_2106_12681.NormedCases

import Mathlib.Topology.MetricSpace.Isometry

/-!
# $\mathbb{R}$-Tree Bicombings, Tripod Counterexamples, and Linear $\mathbb{R}$-Tree Equivalence

Formalization of Definition 4.4 and Proposition 4.5 of Section 4 of Logan S. Fox,
*Geodesic bicombings on some hyperspaces* (`arXiv:2106.12681v2`), with explicit counterexamples
on `Metric.StarTree (Fin 3)` and the sharp linear-$\mathbb{R}$-tree equivalence, in Lean with
standard axioms.

## Main declarations

- `IsLinearGeodesic`, `IsUnitSpeedGeodesic`, `IsFoxRealTree`, `isFoxRealTree_iff_unitSpeed`,
  `isFoxRealTree_iff_isRealTree`: Fox's $\mathbb{R}$-tree definition and equivalence with unit-speed
  geodesics and `Metric.IsRealTree`.
- `realTreeBicombing`, `realTreeBicombing_eq`, `isReversible_realTreeBicombing`,
  `isConsistent_realTreeBicombing`, `isConical_realTreeBicombing`,
  `isConvexBicombing_realTreeBicombing`: unique reversible consistent convex bicombing on any
  `Metric.IsRealTree T`.
- `isConvexSet_realTreeBicombing_iff_isPreconnected`,
  `isConnected_bicombingJoin_realTreeBicombing`, `coe_hyperspaceBicombing_realTree`,
  `realTreeHyperspaceBicombing`, `isConical_realTreeHyperspaceBicombing`,
  `isReversible_realTreeHyperspaceBicombing`: convexity = preconnectedness, closure formula for
  $\Sigma$, and reversible conical bicombing on $CB(T)$.
- `not_isConsistent_realTreeHyperspaceBicombing_starTree`,
  `not_isConvexBicombing_realTreeHyperspaceBicombing_starTree`, `IsLinearRealTree`,
  `isConsistent_realTreeHyperspaceBicombing_iff`,
  `isConvexBicombing_realTreeHyperspaceBicombing_iff`: counterexamples on `Metric.StarTree (Fin 3)`
  and equivalence of consistency/convexity of `realTreeHyperspaceBicombing T` with
  `IsLinearRealTree T`.

## Source correspondence

- Section 4 (`\label{sec: cases}`, `BicombingHyperspace.tex`, lines 441–460): Definition 4.4
  (lines 443–445) in `FoxRealTree`; Proposition 4.5 valid core (lines 448–460) in
  `RealTreeBicombing`; sharpness and repair in `StarTreeCounterexamples` and `LinearRealTree`.

## Formalization notes

In `arXiv:2106.12681v2` (`BicombingHyperspace.tex`, Proposition 4.5, lines 448–460), the valid
core holds for every $\mathbb{R}$-tree $T$ (unique reversible consistent convex bicombing $\sigma$,
$\sigma$-convexity = preconnectedness, closure formula for $\Sigma$, reversible conical bicombing
on $CB(T)$), whereas consistency and convexity of $\Sigma$ fail on `Metric.StarTree (Fin 3)`
(`not_isConsistent_realTreeHyperspaceBicombing_starTree`,
`not_isConvexBicombing_realTreeHyperspaceBicombing_starTree`). For an $\mathbb{R}$-tree $T$,
consistency and convexity of `realTreeHyperspaceBicombing T` are each equivalent to
`IsLinearRealTree T`.
-/

public section
noncomputable section

open Bornology Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_12681

/-! ### Definition of $\mathbb{R}$-Trees and Equivalence with `Metric.IsRealTree` -/

section FoxRealTree

/-- A *linearly reparametrized geodesic* joining $x$ to $y$ in a metric space $T$:
$\gamma(0) = x$, $\gamma(1) = y$, and $d(\gamma(s), \gamma(t)) = |t - s|\, d(x, y)$. -/
def IsLinearGeodesic {T : Type*} [MetricSpace T] (γ : unitInterval → T) (x y : T) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
    ∀ s t : unitInterval, dist (γ s) (γ t) = |(t : ℝ) - (s : ℝ)| * dist x y

theorem isLinearGeodesic_def {T : Type*} [MetricSpace T] (γ : unitInterval → T) (x y : T) :
    IsLinearGeodesic γ x y = (γ 0 = x ∧ γ 1 = y ∧
      ∀ s t : unitInterval, dist (γ s) (γ t) = |(t : ℝ) - (s : ℝ)| * dist x y) := by rfl

@[grind =]
theorem isLinearGeodesic_iff {T : Type*} [MetricSpace T] {γ : unitInterval → T} {x y : T} :
    IsLinearGeodesic γ x y ↔ γ 0 = x ∧ γ 1 = y ∧
      ∀ s t : unitInterval, dist (γ s) (γ t) = |(t : ℝ) - (s : ℝ)| * dist x y := by rfl

/-- A *unit-speed isometric geodesic* joining $x$ to $y$ in a metric space $T$, parametrized on
$[0, d(x, y)]$. -/
def IsUnitSpeedGeodesic {T : Type*} [MetricSpace T] (x y : T)
    (c : Set.Icc (0 : ℝ) (dist x y) → T) : Prop :=
  c ⟨0, le_rfl, dist_nonneg⟩ = x ∧ c ⟨dist x y, dist_nonneg, le_rfl⟩ = y ∧
    ∀ s t : Set.Icc (0 : ℝ) (dist x y), dist (c s) (c t) = |(t : ℝ) - (s : ℝ)|

theorem isUnitSpeedGeodesic_def {T : Type*} [MetricSpace T] (x y : T)
    (c : Set.Icc (0 : ℝ) (dist x y) → T) :
    IsUnitSpeedGeodesic x y c = (c ⟨0, le_rfl, dist_nonneg⟩ = x ∧
      c ⟨dist x y, dist_nonneg, le_rfl⟩ = y ∧
      ∀ s t : Set.Icc (0 : ℝ) (dist x y), dist (c s) (c t) = |(t : ℝ) - (s : ℝ)|) := by rfl

@[grind =]
theorem isUnitSpeedGeodesic_iff {T : Type*} [MetricSpace T] {x y : T}
    {c : Set.Icc (0 : ℝ) (dist x y) → T} :
    IsUnitSpeedGeodesic x y c ↔ c ⟨0, le_rfl, dist_nonneg⟩ = x ∧
      c ⟨dist x y, dist_nonneg, le_rfl⟩ = y ∧
      ∀ s t : Set.Icc (0 : ℝ) (dist x y), dist (c s) (c t) = |(t : ℝ) - (s : ℝ)| := by rfl

section GeodesicHelpers

variable {T : Type*} [MetricSpace T]

private lemma isLinearGeodesic_extend_iff {γ : unitInterval → T} {x y : T} :
    IsLinearGeodesic γ x y ↔
      TauCeti.IsGeodesicSegment (fun t ↦ γ (Set.projIcc 0 1 zero_le_one t)) x y := by
  refine ⟨fun h ↦ ⟨by simp [h.1], by simp [h.2.1], fun s hs t ht ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [Set.projIcc_of_mem zero_le_one hs, Set.projIcc_of_mem zero_le_one ht, h.2.2, abs_sub_comm]
  · refine ⟨by simpa using h.source, by simpa using h.target, fun s t ↦ ?_⟩
    simpa [abs_sub_comm] using h.dist_eq s s.2 t t.2

private lemma isLinearGeodesic_rev {γ : unitInterval → T} {x y : T} (h : IsLinearGeodesic γ x y) :
    IsLinearGeodesic (fun t ↦ γ (unitInterval.symm t)) y x :=
  ⟨by simp [h.2.1], by simp [h.1], fun s t ↦ by
    simp only [h.2.2, unitInterval.coe_symm_eq, dist_comm y x]
    rw [show (1 - (t : ℝ)) - (1 - (s : ℝ)) = -((t : ℝ) - (s : ℝ)) by ring, abs_neg]⟩

private lemma isLinearGeodesic_subsegment {γ : unitInterval → T} {x y : T}
    (h : IsLinearGeodesic γ x y) (a b : unitInterval) :
    IsLinearGeodesic (fun t ↦ γ (unitComb a b t)) (γ a) (γ b) := by
  refine ⟨by simp, by simp, fun s t ↦ ?_⟩
  rw [h.2.2, h.2.2 a b, coe_unitComb, coe_unitComb,
    show ((1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ)) -
      ((1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ)) =
      ((t : ℝ) - (s : ℝ)) * ((b : ℝ) - (a : ℝ)) by ring, abs_mul, mul_assoc]

private lemma isLinearGeodesic_mem_metricSegment {γ : unitInterval → T} {x y : T}
    (h : IsLinearGeodesic γ x y) (t : unitInterval) : γ t ∈ Metric.metricSegment T x y := by
  simpa using (isLinearGeodesic_extend_iff.1 h).apply_mem_metricSegment t.2

private lemma lipschitzWith_of_isLinearGeodesic {γ : unitInterval → T} {x y : T}
    (h : IsLinearGeodesic γ x y) : LipschitzWith (nndist x y) γ :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [h.2.2 s t, coe_nndist, mul_comm, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]

private lemma isLinearGeodesic_self_iff {x : T} {γ : unitInterval → T} :
    IsLinearGeodesic γ x x ↔ γ = fun _ ↦ x :=
  ⟨fun h ↦ funext fun t ↦ dist_eq_zero.1 (by rw [← h.1, dist_comm, h.2.2 0 t, dist_self, mul_zero]),
    fun h ↦ by subst h; exact ⟨rfl, rfl, fun _ _ ↦ by simp⟩⟩

private lemma isUnitSpeedGeodesic_self_iff {x : T} {c : Set.Icc (0 : ℝ) (dist x x) → T} :
    IsUnitSpeedGeodesic x x c ↔ c = fun _ ↦ x := by
  refine ⟨fun h ↦ funext fun s ↦ ?_, ?_⟩
  · rw [← h.1]; congr 1; exact Subtype.ext (le_antisymm (s.2.2.trans_eq (dist_self x)) s.2.1)
  · rintro rfl; refine ⟨rfl, rfl, fun s t ↦ ?_⟩
    simp [le_antisymm (s.2.2.trans_eq (dist_self x)) s.2.1,
      le_antisymm (t.2.2.trans_eq (dist_self x)) t.2.1]

private def linearToUnitSpeed (x y : T) (hd : 0 < dist x y) (γ : unitInterval → T)
    (s : Set.Icc (0 : ℝ) (dist x y)) : T :=
  γ ⟨s.1 / dist x y, div_nonneg s.2.1 hd.le, (div_le_one hd).2 s.2.2⟩

private def unitSpeedToLinear (x y : T) (c : Set.Icc (0 : ℝ) (dist x y) → T)
    (t : unitInterval) : T :=
  c ⟨(t : ℝ) * dist x y, mul_nonneg t.2.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg t.2.2⟩

private lemma linearToUnitSpeed_isUnitSpeed {x y : T} (hd : 0 < dist x y)
    {γ : unitInterval → T} (h : IsLinearGeodesic γ x y) :
    IsUnitSpeedGeodesic x y (linearToUnitSpeed x y hd γ) := by
  refine ⟨by simp only [linearToUnitSpeed, zero_div]; convert h.1,
    by simp only [linearToUnitSpeed, div_self hd.ne']; convert h.2.1, fun s t ↦ ?_⟩
  simp only [linearToUnitSpeed, h.2.2]
  rw [← sub_div, abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']

private lemma unitSpeedToLinear_isLinear {x y : T}
    {c : Set.Icc (0 : ℝ) (dist x y) → T} (h : IsUnitSpeedGeodesic x y c) :
    IsLinearGeodesic (unitSpeedToLinear x y c) x y :=
  ⟨by simpa [unitSpeedToLinear] using h.1, by simpa [unitSpeedToLinear] using h.2.1, fun s t ↦ by
    simp only [unitSpeedToLinear, h.2.2, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]⟩

end GeodesicHelpers

/-- Fox's definition of an $\mathbb{R}$-tree: every pair of points is joined by a unique linearly
reparametrized geodesic $[0, 1] \to T$, and whenever $[x, y]$ and $[y, z]$ intersect only at
$\{y\}$, their union equals $[x, z]$. -/
def IsFoxRealTree (T : Type*) [MetricSpace T] : Prop :=
  (∀ x y : T, ∃! γ : unitInterval → T, IsLinearGeodesic γ x y) ∧
    ∀ ⦃x y z : T⦄ {γxy γyz γxz : unitInterval → T},
      IsLinearGeodesic γxy x y → IsLinearGeodesic γyz y z → IsLinearGeodesic γxz x z →
        Set.range γxy ∩ Set.range γyz = {y} → Set.range γxy ∪ Set.range γyz = Set.range γxz

theorem isFoxRealTree_def (T : Type*) [MetricSpace T] :
    IsFoxRealTree T = ((∀ x y : T, ∃! γ : unitInterval → T, IsLinearGeodesic γ x y) ∧
      ∀ ⦃x y z : T⦄ {γxy γyz γxz : unitInterval → T},
        IsLinearGeodesic γxy x y → IsLinearGeodesic γyz y z → IsLinearGeodesic γxz x z →
          Set.range γxy ∩ Set.range γyz = {y} → Set.range γxy ∪ Set.range γyz = Set.range γxz) :=
  by rfl

@[grind =]
theorem isFoxRealTree_iff {T : Type*} [MetricSpace T] :
    IsFoxRealTree T ↔ (∀ x y : T, ∃! γ : unitInterval → T, IsLinearGeodesic γ x y) ∧
      ∀ ⦃x y z : T⦄ {γxy γyz γxz : unitInterval → T},
        IsLinearGeodesic γxy x y → IsLinearGeodesic γyz y z → IsLinearGeodesic γxz x z →
          Set.range γxy ∩ Set.range γyz = {y} →
            Set.range γxy ∪ Set.range γyz = Set.range γxz := by rfl

/-- Equivalence between uniqueness of linearly reparametrized $[0, 1]$-geodesics and uniqueness
of unit-speed isometric $[0, d(x, y)]$-geodesics. -/
theorem existsUnique_isLinearGeodesic_iff_existsUnique_isUnitSpeedGeodesic {T : Type*}
    [MetricSpace T] (x y : T) :
    (∃! γ : unitInterval → T, IsLinearGeodesic γ x y) ↔
      ∃! c : Set.Icc (0 : ℝ) (dist x y) → T, IsUnitSpeedGeodesic x y c := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd | hd
  · obtain rfl : x = y := dist_eq_zero.1 hd.symm
    exact ⟨fun _ ↦ ⟨fun _ ↦ x, isUnitSpeedGeodesic_self_iff.2 rfl, fun _ hc ↦
        isUnitSpeedGeodesic_self_iff.1 hc⟩,
      fun _ ↦ ⟨fun _ ↦ x, isLinearGeodesic_self_iff.2 rfl, fun _ hγ ↦
        isLinearGeodesic_self_iff.1 hγ⟩⟩
  · constructor
    · rintro ⟨γ, hγ, huniq⟩
      refine ⟨linearToUnitSpeed x y hd γ, linearToUnitSpeed_isUnitSpeed hd hγ, fun c hc ↦ ?_⟩
      have hEq := huniq (unitSpeedToLinear x y c) (unitSpeedToLinear_isLinear hc)
      ext s; have := congrFun hEq ⟨s.1 / dist x y, div_nonneg s.2.1 hd.le, (div_le_one hd).2 s.2.2⟩
      simpa [linearToUnitSpeed, unitSpeedToLinear, div_mul_cancel₀ s.1 hd.ne'] using this
    · rintro ⟨c, hc, huniq⟩
      refine ⟨unitSpeedToLinear x y c, unitSpeedToLinear_isLinear hc, fun γ hγ ↦ ?_⟩
      have hEq := huniq (linearToUnitSpeed x y hd γ) (linearToUnitSpeed_isUnitSpeed hd hγ)
      ext t; have := congrFun hEq ⟨(t : ℝ) * dist x y, mul_nonneg t.2.1 hd.le,
        mul_le_of_le_one_left hd.le t.2.2⟩
      simpa [linearToUnitSpeed, unitSpeedToLinear, mul_div_cancel_right₀ (t : ℝ) hd.ne'] using this

private lemma range_linear_eq_unitSpeed {T : Type*} [MetricSpace T] {x y : T}
    {γ : unitInterval → T} (h : IsLinearGeodesic γ x y) :
    ∃ c : Set.Icc (0 : ℝ) (dist x y) → T,
      IsUnitSpeedGeodesic x y c ∧ Set.range c = Set.range γ := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd | hd
  · obtain rfl : x = y := dist_eq_zero.1 hd.symm
    exact ⟨fun _ ↦ x, isUnitSpeedGeodesic_self_iff.2 rfl,
      by ext z; simp [isLinearGeodesic_self_iff.1 h]⟩
  · refine ⟨linearToUnitSpeed x y hd γ, linearToUnitSpeed_isUnitSpeed hd h, Set.ext fun z ↦ ?_⟩
    refine ⟨fun ⟨s, hs⟩ ↦ ⟨_, hs⟩, fun ⟨t, ht⟩ ↦ ⟨⟨(t : ℝ) * dist x y, mul_nonneg t.2.1 hd.le,
      mul_le_of_le_one_left hd.le t.2.2⟩, by
        simp only [linearToUnitSpeed]; convert ht; exact mul_div_cancel_right₀ (t : ℝ) hd.ne'⟩⟩

private lemma range_unitSpeed_eq_linear {T : Type*} [MetricSpace T] {x y : T}
    {c : Set.Icc (0 : ℝ) (dist x y) → T} (h : IsUnitSpeedGeodesic x y c) :
    ∃ γ : unitInterval → T, IsLinearGeodesic γ x y ∧ Set.range γ = Set.range c := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd | hd
  · obtain rfl : x = y := dist_eq_zero.1 hd.symm
    exact ⟨fun _ ↦ x, isLinearGeodesic_self_iff.2 rfl,
      by ext z; simp [isUnitSpeedGeodesic_self_iff.1 h]⟩
  · refine ⟨unitSpeedToLinear x y c, unitSpeedToLinear_isLinear h, Set.ext fun z ↦ ?_⟩
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨_, ht⟩, fun ⟨s, hs⟩ ↦ ⟨⟨s.1 / dist x y, div_nonneg s.2.1 hd.le,
      (div_le_one hd).2 s.2.2⟩, by
        simp only [unitSpeedToLinear]; convert hs; exact div_mul_cancel₀ s.1 hd.ne'⟩⟩

/-- Equivalent formulation of `IsFoxRealTree` using unit-speed isometric geodesics
$[0, d(x, y)] \to T$. -/
theorem isFoxRealTree_iff_unitSpeed (T : Type*) [MetricSpace T] :
    IsFoxRealTree T ↔
      (∀ x y : T, ∃! c : Set.Icc (0 : ℝ) (dist x y) → T, IsUnitSpeedGeodesic x y c) ∧
        ∀ ⦃x y z : T⦄ {cxy : Set.Icc (0 : ℝ) (dist x y) → T}
          {cyz : Set.Icc (0 : ℝ) (dist y z) → T} {cxz : Set.Icc (0 : ℝ) (dist x z) → T},
          IsUnitSpeedGeodesic x y cxy → IsUnitSpeedGeodesic y z cyz →
            IsUnitSpeedGeodesic x z cxz → Set.range cxy ∩ Set.range cyz = {y} →
            Set.range cxy ∪ Set.range cyz = Set.range cxz := by
  rw [isFoxRealTree_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x y ↦
      (existsUnique_isLinearGeodesic_iff_existsUnique_isUnitSpeedGeodesic x y).1 (h1 x y),
      fun x y z cxy cyz cxz hxy hyz hxz hinter ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun x y ↦
      (existsUnique_isLinearGeodesic_iff_existsUnique_isUnitSpeedGeodesic x y).2 (h1 x y),
      fun x y z γxy γyz γxz hxy hyz hxz hinter ↦ ?_⟩⟩
  · obtain ⟨γxy, hγxy, rxy⟩ := range_unitSpeed_eq_linear hxy
    obtain ⟨γyz, hγyz, ryz⟩ := range_unitSpeed_eq_linear hyz
    obtain ⟨γxz, hγxz, rxz⟩ := range_unitSpeed_eq_linear hxz
    rw [← rxy, ← ryz] at hinter; rw [← rxy, ← ryz, ← rxz]; exact h2 hγxy hγyz hγxz hinter
  · obtain ⟨cxy, hcxy, rxy⟩ := range_linear_eq_unitSpeed hxy
    obtain ⟨cyz, hcyz, ryz⟩ := range_linear_eq_unitSpeed hyz
    obtain ⟨cxz, hcxz, rxz⟩ := range_linear_eq_unitSpeed hxz
    rw [← rxy, ← ryz] at hinter; rw [← rxy, ← ryz, ← rxz]; exact h2 hcxy hcyz hcxz hinter

private lemma range_eq_metricSegment_of_isRealTree {T : Type*} [MetricSpace T]
    [Metric.IsRealTree T] {γ : unitInterval → T} {x y : T} (h : IsLinearGeodesic γ x y) :
    Set.range γ = Metric.metricSegment T x y := by
  rw [← Metric.IsRealTree.image_Icc_eq_metricSegment (isLinearGeodesic_extend_iff.1 h)]
  ext z; simp only [Set.mem_range, Set.mem_image]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.1, t.2, by simpa using ht⟩,
    fun ⟨r, hr, hz⟩ ↦ ⟨⟨r, hr⟩, by simpa [Set.projIcc_of_mem zero_le_one hr] using hz⟩⟩

private lemma tripodPoint_mem_metricSegments {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    (y x z : T) :
    let p := Metric.IsRealTree.pointAtDist y x ⟨Metric.gromovProduct y x z,
      Metric.gromovProduct_nonneg y x z, Metric.gromovProduct_le_dist_left y x z⟩
    p ∈ Metric.metricSegment T y x ∧ p ∈ Metric.metricSegment T y z ∧
      p ∈ Metric.metricSegment T x z := by
  set s : Set.Icc (0 : ℝ) (dist y x) := ⟨Metric.gromovProduct y x z,
    Metric.gromovProduct_nonneg y x z, Metric.gromovProduct_le_dist_left y x z⟩
  set p := Metric.IsRealTree.pointAtDist y x s
  have hp_yx := Metric.IsRealTree.pointAtDist_mem_metricSegment y x s
  have hpy := Metric.IsRealTree.dist_left_pointAtDist y x s
  have hpx := Metric.IsRealTree.dist_pointAtDist_right y x s
  have hp_yz : p ∈ Metric.metricSegment T y z := by
    rcases Metric.IsRealTree.metricSegment_subset_union y z x hp_yx with hp_yz | hp_zx
    · exact hp_yz
    · rw [Metric.mem_metricSegment_iff] at hp_zx ⊢; have hgp := Metric.gromovProduct_eq y x z
      linarith [dist_comm z p, dist_comm p y, dist_comm z x, dist_comm y x]
  refine ⟨hp_yx, hp_yz, ?_⟩; rw [Metric.mem_metricSegment_iff] at hp_yx hp_yz ⊢
  have hgp := Metric.gromovProduct_eq y x z; linarith [dist_comm p x, dist_comm y x, dist_comm y z]

/-- Every metric tree (`Metric.IsRealTree`) satisfies Fox's $\mathbb{R}$-tree axioms
(`IsFoxRealTree`). -/
theorem isFoxRealTree_of_isRealTree {T : Type*} [MetricSpace T] [Metric.IsRealTree T] :
    IsFoxRealTree T := by
  let _ := Metric.IsRealTree.toIsBusemannSpace (T := T)
  refine ⟨fun x y ↦ ?_, fun x y z γxy γyz γxz hxy hyz hxz hinter ↦ ?_⟩
  · obtain ⟨γ₀, hγ₀⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
    refine ⟨fun t ↦ γ₀ t.1, ⟨hγ₀.source, hγ₀.target, fun s t ↦ by
        simpa [abs_sub_comm] using hγ₀.dist_eq s s.2 t t.2⟩, fun γ₁ hγ₁ ↦ funext fun t ↦ by
        simpa using (isLinearGeodesic_extend_iff.1 hγ₁).eqOn_of_isBusemannSpace hγ₀ t.2⟩
  · rw [range_eq_metricSegment_of_isRealTree hxy,
      range_eq_metricSegment_of_isRealTree hyz] at hinter
    rw [range_eq_metricSegment_of_isRealTree hxy, range_eq_metricSegment_of_isRealTree hyz,
      range_eq_metricSegment_of_isRealTree hxz]
    obtain ⟨hp_yx, hp_yz, _⟩ := tripodPoint_mem_metricSegments y x z
    set p := Metric.IsRealTree.pointAtDist y x ⟨Metric.gromovProduct y x z,
      Metric.gromovProduct_nonneg y x z, Metric.gromovProduct_le_dist_left y x z⟩
    have hp_mem : p ∈ Metric.metricSegment T x y ∩ Metric.metricSegment T y z :=
      ⟨Metric.metricSegment_comm x y ▸ hp_yx, hp_yz⟩
    rw [hinter, Set.mem_singleton_iff] at hp_mem
    have hgp0 : Metric.gromovProduct y x z = 0 := by
      have hd := Metric.IsRealTree.dist_left_pointAtDist y x ⟨Metric.gromovProduct y x z,
        Metric.gromovProduct_nonneg y x z, Metric.gromovProduct_le_dist_left y x z⟩
      change dist y p = _ at hd; rw [hp_mem, dist_self] at hd; exact hd.symm
    have hsum : dist x y + dist y z = dist x z := by
      have hgp := Metric.gromovProduct_eq y x z; linarith [dist_comm x y]
    refine Set.Subset.antisymm (fun w hw ↦ ?_) (Metric.IsRealTree.metricSegment_subset_union x y z)
    rw [Metric.mem_metricSegment_iff]
    rcases hw with hw | hw <;> rw [Metric.mem_metricSegment_iff] at hw
    · exact le_antisymm (by linarith [dist_triangle w y z]) (dist_triangle x w z)
    · exact le_antisymm (by linarith [dist_triangle x y w]) (dist_triangle x w z)

/-- Every metric space satisfying Fox's $\mathbb{R}$-tree axioms (`IsFoxRealTree`) is a
`Metric.IsRealTree`. -/
theorem IsFoxRealTree.isRealTree {T : Type*} [MetricSpace T] (h : IsFoxRealTree T) :
    Metric.IsRealTree T := by
  let γ (x y : T) : unitInterval → T := (h.1 x y).choose
  have hγ : ∀ x y : T, IsLinearGeodesic (γ x y) x y := fun x y ↦ (h.1 x y).choose_spec.1
  have huniq : ∀ {x y : T} {δ : unitInterval → T}, IsLinearGeodesic δ x y → δ = γ x y :=
    fun {_ _ _} hδ ↦ (h.1 _ _).choose_spec.2 _ hδ
  have hgeo : TauCeti.IsGeodesicSpace T :=
    ⟨fun x y ↦ ⟨_, isLinearGeodesic_extend_iff.1 (hγ x y)⟩⟩
  have hrev : ∀ x y : T, Set.range (γ y x) = Set.range (γ x y) := fun x y ↦ by
    have heq := huniq (isLinearGeodesic_rev (hγ x y)); ext z; simp only [Set.mem_range, ← heq]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, ht⟩,
      fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, by simpa using ht⟩⟩
  have htripod : ∀ x y z : T,
      ∃ p : T, p ∈ Set.range (γ x y) ∧ p ∈ Set.range (γ y z) ∧
        p ∈ Set.range (γ x z) ∧ Set.range (γ x z) ⊆ Set.range (γ x y) ∪ Set.range (γ y z) := by
    intro x y z; let K : Set unitInterval := (γ y x) ⁻¹' Set.range (γ y z)
    have hK_closed : IsClosed K :=
      (isCompact_range (lipschitzWith_of_isLinearGeodesic (hγ y z)).continuous).isClosed.preimage
        (lipschitzWith_of_isLinearGeodesic (hγ y x)).continuous
    let S : Set ℝ := Subtype.val '' K
    have hS_comp : IsCompact S := hK_closed.isCompact.image continuous_subtype_val
    have hS_ne : S.Nonempty := ⟨0, 0, ⟨0, (hγ y z).1.trans (hγ y x).1.symm⟩, rfl⟩
    obtain ⟨t₀, ht₀K, ht₀_eq⟩ := hS_comp.isClosed.csSup_mem hS_ne hS_comp.bddAbove
    set p : T := γ y x t₀; obtain ⟨s₀, hs₀⟩ := ht₀K
    have heq_px : (fun t ↦ γ y x (unitComb t₀ 1 t)) = γ p x :=
      huniq (by simpa [(hγ y x).2.1] using isLinearGeodesic_subsegment (hγ y x) t₀ 1)
    have heq_xp := huniq (isLinearGeodesic_rev (hγ p x))
    let f : unitInterval → unitInterval := fun v ↦ unitComb t₀ 1 (unitInterval.symm v)
    have hf_ge : ∀ v, (t₀ : ℝ) ≤ (f v : ℝ) := fun v ↦ by
      rw [coe_unitComb]; simp only [Set.Icc.coe_one]
      nlinarith [t₀.2.1, t₀.2.2, (unitInterval.symm v).2.1, (unitInterval.symm v).2.2]
    have h_xp_range : Set.range (γ x p) = Set.range (fun v ↦ γ y x (f v)) := by
      ext q; constructor <;> rintro ⟨v, rfl⟩ <;> exact ⟨v, by rw [← heq_xp, ← heq_px]⟩
    have h_pz_range : Set.range (γ p z) = Set.range (fun v ↦ γ y z (unitComb s₀ 1 v)) := by
      have hsub := isLinearGeodesic_subsegment (hγ y z) s₀ 1
      rw [hs₀, (hγ y z).2.1] at hsub; rw [← huniq hsub]
    have hinter : Set.range (γ x p) ∩ Set.range (γ p z) = {p} := by
      ext q; refine ⟨fun ⟨hq1, hq2⟩ ↦ ?_,
        fun hq ↦ by rcases hq with rfl; exact ⟨⟨1, (hγ x p).2.1⟩, ⟨0, (hγ p z).1⟩⟩⟩
      rw [h_xp_range] at hq1; rcases hq1 with ⟨v, rfl⟩
      rw [h_pz_range] at hq2; rcases hq2 with ⟨w, hw⟩
      have hle : (f v : ℝ) ≤ (t₀ : ℝ) := ht₀_eq ▸
        le_csSup hS_comp.bddAbove ⟨f v, ⟨unitComb s₀ 1 w, hw⟩, rfl⟩
      dsimp only; rw [Subtype.ext (le_antisymm hle (hf_ge v))]; rfl
    have hunion := h.2 (hγ x p) (hγ p z) (hγ x z) hinter
    refine ⟨p, hrev x y ▸ ⟨t₀, rfl⟩, ⟨s₀, hs₀⟩, hunion ▸ Or.inl ⟨1, (hγ x p).2.1⟩, fun q hq ↦ ?_⟩
    rw [← hunion] at hq; exact hq.imp
      (fun h1 ↦ by rw [h_xp_range] at h1; rw [← hrev x y]; rcases h1 with ⟨v, rfl⟩; exact ⟨_, rfl⟩)
      (fun h2 ↦ by rw [h_pz_range] at h2; rcases h2 with ⟨v, rfl⟩; exact ⟨_, rfl⟩)
  refine (Metric.isRealTree_iff T).2 ⟨hgeo, Metric.isGromovHyperbolicWith_iff_four_point.2
    ⟨le_rfl, fun x y z w ↦ ?_⟩⟩
  rw [mul_zero, add_zero, le_max_iff]
  obtain ⟨p, hpxy, hpyz, hpxz, _⟩ := htripod x y z
  have hmem : ∀ {a b q : T}, q ∈ Set.range (γ a b) → dist a q + dist q b = dist a b := by
    rintro a b q ⟨t, rfl⟩
    exact Metric.mem_metricSegment_iff.1 (isLinearGeodesic_mem_metricSegment (hγ a b) t)
  have hp1 := hmem hpxy; have hp2 := hmem hpyz; have hp3 := hmem hpxz
  have htri_zw : dist z w ≤ dist z p + dist p w := dist_triangle z p w
  obtain ⟨_, _, _, _, hsub⟩ := htripod x w y
  rcases hsub hpxy with hpxw | hpwy
  · right; have hp4 := hmem hpxw; linarith [dist_comm z p, dist_comm y p]
  · left; have hp4 := hmem hpwy; linarith [dist_comm z p, dist_comm w y, dist_comm w p]

/-- Fox's $\mathbb{R}$-tree axioms (`IsFoxRealTree`) are equivalent to `Metric.IsRealTree`. -/
theorem isFoxRealTree_iff_isRealTree {T : Type*} [MetricSpace T] :
    IsFoxRealTree T ↔ Metric.IsRealTree T :=
  ⟨IsFoxRealTree.isRealTree, fun h ↦ @isFoxRealTree_of_isRealTree T _ h⟩

end FoxRealTree

/-! ### Unique Geodesic Bicombing and Hyperspace Bicombing on $\mathbb{R}$-Trees -/

section RealTreeBicombing

variable {T : Type*} [MetricSpace T] [Metric.IsRealTree T]

variable (T) in
/-- The canonical geodesic bicombing on an $\mathbb{R}$-tree $T$, sending $(x, y, t)$ to the
unique point on $[x, y]_T$ at distance $t \cdot d(x, y)$ from $x$. -/
def realTreeBicombing : GeodesicBicombing T where
  toFun x y t := Metric.IsRealTree.pointAtDist x y
    ⟨(t : ℝ) * dist x y, mul_nonneg t.2.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg t.2.2⟩
  apply_zero' x y := by
    apply (dist_eq_zero.1 _).symm; simp [Metric.IsRealTree.dist_left_pointAtDist]
  apply_one' x y := by apply dist_eq_zero.1; simp [Metric.IsRealTree.dist_pointAtDist_right]
  dist_apply_eq' x y s t := by
    rw [Metric.IsRealTree.dist_eq_abs_sub_of_mem_metricSegment
        (Metric.IsRealTree.pointAtDist_mem_metricSegment x y _)
        (Metric.IsRealTree.pointAtDist_mem_metricSegment x y _),
      Metric.IsRealTree.dist_left_pointAtDist, Metric.IsRealTree.dist_left_pointAtDist,
      ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg, abs_sub_comm]

theorem realTreeBicombing_def (x y : T) (t : unitInterval) :
    realTreeBicombing T x y t = Metric.IsRealTree.pointAtDist x y
      ⟨(t : ℝ) * dist x y, mul_nonneg t.2.1 dist_nonneg,
        mul_le_of_le_one_left dist_nonneg t.2.2⟩ := by rfl

@[simp, grind =]
theorem realTreeBicombing_apply (x y : T) (t : unitInterval) :
    realTreeBicombing T x y t = Metric.IsRealTree.pointAtDist x y
      ⟨(t : ℝ) * dist x y, mul_nonneg t.2.1 dist_nonneg,
        mul_le_of_le_one_left dist_nonneg t.2.2⟩ := by rfl

/-- Every geodesic bicombing on an $\mathbb{R}$-tree $T$ coincides with `realTreeBicombing T`. -/
theorem realTreeBicombing_eq (σ : GeodesicBicombing T) : σ = realTreeBicombing T := by
  ext x y t
  exact Metric.IsRealTree.eq_pointAtDist_of_mem_metricSegment
    (by simpa using (σ.isGeodesicSegment x y).apply_mem_metricSegment t.2) (σ.dist_left_apply x y t)

/-- Every metric tree admits at most one geodesic bicombing. -/
theorem subsingleton_geodesicBicombing_of_isRealTree : Subsingleton (GeodesicBicombing T) :=
  ⟨fun σ₁ σ₂ ↦ (realTreeBicombing_eq σ₁).trans (realTreeBicombing_eq σ₂).symm⟩

/-- Unique geodesic bicombing instance on any metric tree (`Metric.IsRealTree`). -/
instance instUniqueGeodesicBicombingOfIsRealTree : Unique (GeodesicBicombing T) where
  default := realTreeBicombing T; uniq := realTreeBicombing_eq

variable (T) in
/-- On an $\mathbb{R}$-tree $T$, `realTreeBicombing T` is reversible. -/
theorem isReversible_realTreeBicombing : (realTreeBicombing T).IsReversible := by
  let τ : GeodesicBicombing T :=
    { toFun := fun x y t ↦ realTreeBicombing T y x (unitInterval.symm t)
      apply_zero' := fun _ _ ↦ by simp
      apply_one' := fun _ _ ↦ by simp
      dist_apply_eq' := fun x y s t ↦ by
        rw [(realTreeBicombing T).dist_apply_eq, unitInterval.coe_symm_eq,
          unitInterval.coe_symm_eq, dist_comm y x,
          show (1 - (t : ℝ)) - (1 - (s : ℝ)) = -((t : ℝ) - (s : ℝ)) by ring, abs_neg] }
  rw [GeodesicBicombing.isReversible_iff]
  exact fun x y t ↦ congrArg (fun b : GeodesicBicombing T ↦ b x y t) (realTreeBicombing_eq τ).symm

variable (T) in
/-- On an $\mathbb{R}$-tree $T$, `realTreeBicombing T` is consistent. -/
theorem isConsistent_realTreeBicombing : (realTreeBicombing T).IsConsistent := by
  rw [GeodesicBicombing.isConsistent_iff]
  intro x y r s t hrs
  let σ := realTreeBicombing T; let u := σ x y r; let v := σ x y s; let w := σ u v t
  have huv : dist u v = ((s : ℝ) - (r : ℝ)) * dist x y := by
    rw [σ.dist_apply_eq x y r s, abs_of_nonneg (sub_nonneg.2 hrs.le)]
  have hxu := σ.dist_left_apply x y r; have hvy := σ.dist_apply_right x y s
  have huw := σ.dist_left_apply u v t; have hwv := σ.dist_apply_right u v t
  have hcomb : (r : ℝ) + (t : ℝ) * ((s : ℝ) - (r : ℝ)) = (unitComb r s t : ℝ) := by
    rw [coe_unitComb]; ring
  have hxw : dist x w ≤ (unitComb r s t : ℝ) * dist x y :=
    (dist_triangle x u w).trans_eq (by rw [hxu, huw, huv, ← hcomb]; ring)
  have hwy : dist w y ≤ (1 - (unitComb r s t : ℝ)) * dist x y :=
    (dist_triangle w v y).trans_eq (by rw [hwv, hvy, huv, ← hcomb]; ring)
  have htri := dist_triangle x w y
  exact Metric.IsRealTree.eq_pointAtDist_of_mem_metricSegment
    (Metric.mem_metricSegment_iff.2 (by linarith)) (by linarith)

variable (T) in
/-- On an $\mathbb{R}$-tree $T$, `realTreeBicombing T` is conical. -/
theorem isConical_realTreeBicombing : (realTreeBicombing T).IsConical := by
  let _ := Metric.IsRealTree.toIsBusemannSpace (T := T)
  rw [GeodesicBicombing.isConical_iff]; intro a b c d t
  simpa using ((realTreeBicombing T).isGeodesicSegment a b).dist_le_convex_comb
    ((realTreeBicombing T).isGeodesicSegment c d) t.2

variable (T) in
/-- On an $\mathbb{R}$-tree $T$, `realTreeBicombing T` is convex. -/
theorem isConvexBicombing_realTreeBicombing : (realTreeBicombing T).IsConvexBicombing :=
  (isConical_realTreeBicombing T).isConvexBicombing_of_isConsistent
    (isConsistent_realTreeBicombing T)

/-- The image of `realTreeBicombing T x y` coincides with `Metric.metricSegment T x y`. -/
theorem range_realTreeBicombing (x y : T) :
    Set.range (realTreeBicombing T x y) = Metric.metricSegment T x y :=
  range_eq_metricSegment_of_isRealTree
    (isLinearGeodesic_extend_iff.2 ((realTreeBicombing T).isGeodesicSegment x y))

/-- In an $\mathbb{R}$-tree $T$, a subset is $\sigma$-convex iff it is geodesically convex. -/
theorem isConvexSet_realTreeBicombing_iff_isGeodesicallyConvex {C : Set T} :
    (realTreeBicombing T).IsConvexSet C ↔ Metric.IsGeodesicallyConvex C := by
  rw [Metric.IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment,
    GeodesicBicombing.isConvexSet_iff]
  refine ⟨fun h x hx y hy z hz ↦ ?_,
    fun h x hx y hy t ↦ h x hx y hy (range_realTreeBicombing x y ▸ ⟨t, rfl⟩)⟩
  rw [← range_realTreeBicombing x y] at hz; rcases hz with ⟨t, rfl⟩; exact h hx hy t

/-- In an $\mathbb{R}$-tree $T$, a subset is $\sigma$-convex iff it is preconnected. -/
theorem isConvexSet_realTreeBicombing_iff_isPreconnected {C : Set T} :
    (realTreeBicombing T).IsConvexSet C ↔ IsPreconnected C :=
  isConvexSet_realTreeBicombing_iff_isGeodesicallyConvex.trans
    Metric.IsRealTree.isPreconnected_iff_isGeodesicallyConvex.symm

/-- In an $\mathbb{R}$-tree $T$, a nonempty subset is $\sigma$-convex iff it is connected. -/
theorem isConvexSet_realTreeBicombing_iff_isConnected {C : Set T} (hC : C.Nonempty) :
    (realTreeBicombing T).IsConvexSet C ↔ IsConnected C :=
  ⟨fun h ↦ ⟨hC, isConvexSet_realTreeBicombing_iff_isPreconnected.1 h⟩,
    fun h ↦ isConvexSet_realTreeBicombing_iff_isPreconnected.2 h.isPreconnected⟩

private lemma bicombingJoin_eq_image_prod {X : Type*} [MetricSpace X]
    (σ : GeodesicBicombing X) (A B : Set X) (t : unitInterval) :
    bicombingJoin σ A B t = (fun p : X × X ↦ σ p.1 p.2 t) '' (A ×ˢ B) := by
  ext z; simp only [mem_bicombingJoin_iff, Set.mem_image, Set.mem_prod, Prod.exists]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩, fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩⟩

private lemma continuous_realTreeBicombing_uncurry (t : unitInterval) :
    Continuous (fun p : T × T ↦ realTreeBicombing T p.1 p.2 t) :=
  (isConical_realTreeBicombing T).continuous_uncurry.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

/-- In an $\mathbb{R}$-tree $T$, `bicombingJoin` of two elements of $CB(T)$ is connected. -/
theorem isConnected_bicombingJoin_realTreeBicombing
    (A B : ConvexClosedBoundeds (realTreeBicombing T)) (t : unitInterval) :
    IsConnected (bicombingJoin (realTreeBicombing T) (A : Set T) (B : Set T) t) := by
  rw [bicombingJoin_eq_image_prod]
  exact (((isConvexSet_realTreeBicombing_iff_isConnected A.nonempty).1 A.isConvexSet).prod
    ((isConvexSet_realTreeBicombing_iff_isConnected B.nonempty).1 B.isConvexSet)).image _
    (continuous_realTreeBicombing_uncurry t).continuousOn

/-- In an $\mathbb{R}$-tree $T$, `bicombingJoin` of two $\sigma$-convex subsets is convex. -/
theorem isConvexSet_bicombingJoin_realTreeBicombing {A B : Set T}
    (hA : (realTreeBicombing T).IsConvexSet A) (hB : (realTreeBicombing T).IsConvexSet B)
    (t : unitInterval) :
    (realTreeBicombing T).IsConvexSet (bicombingJoin (realTreeBicombing T) A B t) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · rw [GeodesicBicombing.isConvexSet_iff]; intro _ hx
    rw [mem_bicombingJoin_iff] at hx; rcases hx with ⟨_, ha, _⟩; exact False.elim ha
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · rw [GeodesicBicombing.isConvexSet_iff]; intro _ hx
    rw [mem_bicombingJoin_iff] at hx; rcases hx with ⟨_, _, _, hb, _⟩; exact False.elim hb
  rw [isConvexSet_realTreeBicombing_iff_isPreconnected, bicombingJoin_eq_image_prod]
  exact (((isConvexSet_realTreeBicombing_iff_isConnected hAne).1 hA).prod
    ((isConvexSet_realTreeBicombing_iff_isConnected hBne).1 hB)).image _
    (continuous_realTreeBicombing_uncurry t).continuousOn |>.isPreconnected

variable (T) in
/-- The hyperspace geodesic bicombing on $CB(T)$ induced by `realTreeBicombing T`. -/
def realTreeHyperspaceBicombing : GeodesicBicombing (ConvexClosedBoundeds (realTreeBicombing T)) :=
  hyperspaceBicombing (isConsistent_realTreeBicombing T) (isConvexBicombing_realTreeBicombing T)

theorem realTreeHyperspaceBicombing_def :
    realTreeHyperspaceBicombing T = hyperspaceBicombing (isConsistent_realTreeBicombing T)
      (isConvexBicombing_realTreeBicombing T) := by rfl

/-- Simplified formula for `hyperspaceBicombing` on an $\mathbb{R}$-tree without convex hull:
$\Sigma(A, B, t) = \overline{\bigcup_{a \in A,\, b \in B} \{\sigma(a, b, t)\}}$. -/
theorem coe_hyperspaceBicombing_realTree (A B : ConvexClosedBoundeds (realTreeBicombing T))
    (t : unitInterval) :
    ((hyperspaceBicombing (isConsistent_realTreeBicombing T)
        (isConvexBicombing_realTreeBicombing T) A B t :
        ConvexClosedBoundeds (realTreeBicombing T)) : Set T) =
      closure (bicombingJoin (realTreeBicombing T) (A : Set T) (B : Set T) t) := by
  rw [coe_hyperspaceBicombing, (isConical_realTreeBicombing T).closedConvexHull_eq_closure
    (isConvexSet_bicombingJoin_realTreeBicombing A.isConvexSet B.isConvexSet t)]

@[simp, grind =]
theorem coe_realTreeHyperspaceBicombing (A B : ConvexClosedBoundeds (realTreeBicombing T))
    (t : unitInterval) : ((realTreeHyperspaceBicombing T A B t :
      ConvexClosedBoundeds (realTreeBicombing T)) : Set T) =
      closure (bicombingJoin (realTreeBicombing T) (A : Set T) (B : Set T) t) :=
  coe_hyperspaceBicombing_realTree A B t

/-- For compact $A, B \in CB(T)$, `bicombingJoin` under `realTreeBicombing T` is compact. -/
theorem isCompact_bicombingJoin_realTreeBicombing {A B : Set T} (hA : IsCompact A)
    (hB : IsCompact B) (t : unitInterval) :
    IsCompact (bicombingJoin (realTreeBicombing T) A B t) := by
  rw [bicombingJoin_eq_image_prod]
  exact (hA.prod hB).image (continuous_realTreeBicombing_uncurry t)

/-- For compact $A, B \in CB(T)$, `realTreeHyperspaceBicombing` requires no closure. -/
theorem coe_realTreeHyperspaceBicombing_of_isCompact
    {A B : ConvexClosedBoundeds (realTreeBicombing T)} (hA : IsCompact (A : Set T))
    (hB : IsCompact (B : Set T)) (t : unitInterval) :
    ((realTreeHyperspaceBicombing T A B t : ConvexClosedBoundeds (realTreeBicombing T)) : Set T) =
      bicombingJoin (realTreeBicombing T) (A : Set T) (B : Set T) t := by
  rw [coe_realTreeHyperspaceBicombing,
    (isCompact_bicombingJoin_realTreeBicombing hA hB t).isClosed.closure_eq]

/-- Compactness of `realTreeHyperspaceBicombing` on compact inputs $A, B \in CB(T)$. -/
theorem isCompact_coe_realTreeHyperspaceBicombing
    {A B : ConvexClosedBoundeds (realTreeBicombing T)} (hA : IsCompact (A : Set T))
    (hB : IsCompact (B : Set T)) (t : unitInterval) :
    IsCompact (realTreeHyperspaceBicombing T A B t : Set T) :=
  coe_realTreeHyperspaceBicombing_of_isCompact hA hB t ▸
    isCompact_bicombingJoin_realTreeBicombing hA hB t

variable (T) in
/-- On any $\mathbb{R}$-tree $T$, `realTreeHyperspaceBicombing T` is conical on $CB(T)$. -/
theorem isConical_realTreeHyperspaceBicombing : (realTreeHyperspaceBicombing T).IsConical :=
  isConical_hyperspaceBicombing (isConsistent_realTreeBicombing T)
    (isConvexBicombing_realTreeBicombing T)

variable (T) in
/-- On any $\mathbb{R}$-tree $T$, `realTreeHyperspaceBicombing T` is reversible on $CB(T)$. -/
theorem isReversible_realTreeHyperspaceBicombing : (realTreeHyperspaceBicombing T).IsReversible :=
  isReversible_hyperspaceBicombing (isConsistent_realTreeBicombing T)
    (isConvexBicombing_realTreeBicombing T) (isReversible_realTreeBicombing T)

end RealTreeBicombing

/-! ### Tripod Counterexamples on `Metric.StarTree (Fin 3)` -/

section StarTreeCounterexamples

open Metric (StarTree)

/-- The branching tripod `Metric.StarTree (Fin 3)` satisfies `IsFoxRealTree`. -/
theorem isFoxRealTree_starTree_fin_three : IsFoxRealTree (StarTree (Fin 3)) :=
  isFoxRealTree_iff_isRealTree.2 inferInstance

section StarTreeGeodesics

variable {ι : Type*}

private lemma realTreeBicombing_starTree_center_spoke (j : ι) (s : Set.Ioc (0 : ℝ) 1)
    {t : unitInterval} (ht : 0 < (t : ℝ)) :
    realTreeBicombing (StarTree ι) StarTree.center (StarTree.spoke j s) t =
      StarTree.spoke j ⟨(t : ℝ) * s.1, mul_pos ht s.2.1,
        (mul_le_of_le_one_left s.2.1.le t.2.2).trans s.2.2⟩ := by
  refine (Metric.IsRealTree.eq_pointAtDist_of_mem_metricSegment ?_ (by simp)).symm
  rw [Metric.mem_metricSegment_iff, StarTree.dist_center_spoke, StarTree.dist_spoke_spoke_same,
    StarTree.dist_center_spoke, abs_of_nonpos (sub_nonpos.2 (mul_le_of_le_one_left s.2.1.le t.2.2))]
  dsimp only; ring

private lemma realTreeBicombing_starTree_spoke_center (i : ι) (r : Set.Ioc (0 : ℝ) 1)
    {t : unitInterval} (ht : (t : ℝ) < 1) :
    realTreeBicombing (StarTree ι) (StarTree.spoke i r) StarTree.center t =
      StarTree.spoke i ⟨(1 - (t : ℝ)) * r.1, mul_pos (sub_pos.2 ht) r.2.1,
        (mul_le_of_le_one_left r.2.1.le (unitInterval.one_sub_le_one t)).trans r.2.2⟩ := by
  rw [GeodesicBicombing.isReversible_iff.1 (isReversible_realTreeBicombing (StarTree ι)),
    realTreeBicombing_starTree_center_spoke i r (by simpa using sub_pos.2 ht)]; rfl

private lemma realTreeBicombing_starTree_spoke_spoke_same (i : ι) (r s : Set.Ioc (0 : ℝ) 1)
    (t : unitInterval) :
    realTreeBicombing (StarTree ι) (StarTree.spoke i r) (StarTree.spoke i s) t =
      StarTree.spoke i ⟨(1 - (t : ℝ)) * r.1 + (t : ℝ) * s.1,
        by rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
           · rw [← ht0]; simpa using r.2.1
           · exact add_pos_of_nonneg_of_pos (mul_nonneg (unitInterval.one_sub_nonneg t) r.2.1.le)
               (mul_pos ht0 s.2.1),
        by nlinarith [r.2.2, s.2.2, t.2.1, unitInterval.one_sub_nonneg t]⟩ := by
  refine (Metric.IsRealTree.eq_pointAtDist_of_mem_metricSegment ?_ ?_).symm
  · rw [Metric.mem_metricSegment_iff, StarTree.dist_spoke_spoke_same,
      StarTree.dist_spoke_spoke_same, StarTree.dist_spoke_spoke_same]; dsimp only
    rw [show r.1 - ((1 - (t : ℝ)) * r.1 + (t : ℝ) * s.1) = (t : ℝ) * (r.1 - s.1) by ring,
      show ((1 - (t : ℝ)) * r.1 + (t : ℝ) * s.1) - s.1 = (1 - (t : ℝ)) * (r.1 - s.1) by ring,
      abs_mul, abs_mul, abs_of_nonneg t.2.1, abs_of_nonneg (unitInterval.one_sub_nonneg t)]; ring
  · dsimp only; rw [StarTree.dist_spoke_spoke_same, StarTree.dist_spoke_spoke_same]; dsimp only
    rw [show r.1 - ((1 - (t : ℝ)) * r.1 + (t : ℝ) * s.1) = (t : ℝ) * (r.1 - s.1) by ring,
      abs_mul, abs_of_nonneg t.2.1]

private lemma realTreeBicombing_starTree_spoke_spoke_ne_lt {i j : ι} (hij : i ≠ j)
    (r s : Set.Ioc (0 : ℝ) 1) {t : unitInterval} (hlt : (t : ℝ) * (r.1 + s.1) < r.1) :
    realTreeBicombing (StarTree ι) (StarTree.spoke i r) (StarTree.spoke j s) t =
      StarTree.spoke i ⟨r.1 - (t : ℝ) * (r.1 + s.1), sub_pos.2 hlt,
        (sub_le_self _ (mul_nonneg t.2.1 (add_pos r.2.1 s.2.1).le)).trans r.2.2⟩ := by
  have hd_nn : 0 ≤ (t : ℝ) * (r.1 + s.1) := mul_nonneg t.2.1 (add_pos r.2.1 s.2.1).le
  refine (Metric.IsRealTree.eq_pointAtDist_of_mem_metricSegment ?_ ?_).symm
  · rw [Metric.mem_metricSegment_iff, StarTree.dist_spoke_spoke_same,
      StarTree.dist_spoke_spoke_ne hij, StarTree.dist_spoke_spoke_ne hij]; dsimp only
    rw [show r.1 - (r.1 - (t : ℝ) * (r.1 + s.1)) = (t : ℝ) * (r.1 + s.1) by ring,
      abs_of_nonneg hd_nn]; ring
  · dsimp only; rw [StarTree.dist_spoke_spoke_same, StarTree.dist_spoke_spoke_ne hij]; dsimp only
    rw [show r.1 - (r.1 - (t : ℝ) * (r.1 + s.1)) = (t : ℝ) * (r.1 + s.1) by ring,
      abs_of_nonneg hd_nn]

private lemma realTreeBicombing_starTree_spoke_spoke_ne_eq {i j : ι} (hij : i ≠ j)
    (r s : Set.Ioc (0 : ℝ) 1) {t : unitInterval} (heq : (t : ℝ) * (r.1 + s.1) = r.1) :
    realTreeBicombing (StarTree ι) (StarTree.spoke i r) (StarTree.spoke j s) t =
      StarTree.center := by
  refine (Metric.IsRealTree.eq_pointAtDist_of_mem_metricSegment ?_ ?_).symm
  · rw [Metric.mem_metricSegment_iff, StarTree.dist_spoke_center,
      StarTree.dist_center_spoke, StarTree.dist_spoke_spoke_ne hij]
  · dsimp only; rw [StarTree.dist_spoke_center, StarTree.dist_spoke_spoke_ne hij, heq]

private lemma realTreeBicombing_starTree_spoke_spoke_ne_gt {i j : ι} (hij : i ≠ j)
    (r s : Set.Ioc (0 : ℝ) 1) {t : unitInterval} (hgt : r.1 < (t : ℝ) * (r.1 + s.1)) :
    realTreeBicombing (StarTree ι) (StarTree.spoke i r) (StarTree.spoke j s) t =
      StarTree.spoke j ⟨(t : ℝ) * (r.1 + s.1) - r.1, sub_pos.2 hgt,
        by nlinarith [t.2.2, r.2.1, s.2.1, s.2.2]⟩ := by
  have hle : (t : ℝ) * (r.1 + s.1) ≤ r.1 + s.1 :=
    mul_le_of_le_one_left (add_pos r.2.1 s.2.1).le t.2.2
  have hd := StarTree.dist_spoke_spoke_ne hij r s
  refine (Metric.IsRealTree.eq_pointAtDist_of_mem_metricSegment ?_ ?_).symm
  · rw [Metric.mem_metricSegment_iff, StarTree.dist_spoke_spoke_ne hij,
      StarTree.dist_spoke_spoke_same, hd]; dsimp only
    rw [show (t : ℝ) * (r.1 + s.1) - r.1 - s.1 = (t : ℝ) * (r.1 + s.1) - (r.1 + s.1) by ring,
      abs_of_nonpos (sub_nonpos.2 hle)]; ring
  · dsimp only; rw [StarTree.dist_spoke_spoke_ne hij, hd]; dsimp only; ring

private lemma mem_metricSegment_center_spoke_iff (i : ι) (r : Set.Ioc (0 : ℝ) 1)
    {z : StarTree ι} :
    z ∈ Metric.metricSegment (StarTree ι) StarTree.center (StarTree.spoke i r) ↔
      z = StarTree.center ∨ ∃ ρ : Set.Ioc (0 : ℝ) 1, ρ.1 ≤ r.1 ∧ z = StarTree.spoke i ρ := by
  refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
  · rw [Metric.mem_metricSegment_iff, StarTree.dist_center_spoke] at hz
    rcases StarTree.eq_center_or_spoke z with rfl | ⟨k, ρ, rfl⟩
    · exact Or.inl rfl
    · by_cases hki : k = i
      · subst hki; rw [StarTree.dist_center_spoke, StarTree.dist_spoke_spoke_same] at hz
        refine Or.inr ⟨ρ, ?_, rfl⟩
        by_contra! hlt; rw [abs_of_pos (sub_pos.2 hlt)] at hz; linarith [r.2.1]
      · rw [StarTree.dist_center_spoke, StarTree.dist_spoke_spoke_ne hki] at hz
        exfalso; linarith [ρ.2.1]
  · rcases h with rfl | ⟨ρ, hρ, rfl⟩
    · exact Metric.left_mem_metricSegment _ _
    · rw [Metric.mem_metricSegment_iff, StarTree.dist_center_spoke, StarTree.dist_center_spoke,
        StarTree.dist_spoke_spoke_same, abs_of_nonpos (sub_nonpos.2 hρ)]; ring

end StarTreeGeodesics

private def rThird : Set.Ioc (0 : ℝ) 1 := ⟨1 / 3, by norm_num, by norm_num⟩
private def rSixth : Set.Ioc (0 : ℝ) 1 := ⟨1 / 6, by norm_num, by norm_num⟩
private def rNinth : Set.Ioc (0 : ℝ) 1 := ⟨1 / 9, by norm_num, by norm_num⟩
private def rOne : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
private def qQuarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
private def qHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
private def qThreeQuarter : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

/-- Compact branching subset $[o, \mathrm{spoke}_1(1/3)] \cup [o, \mathrm{spoke}_2(1)]$ of
`Metric.StarTree (Fin 3)` used to refute consistency and convexity of `realTreeHyperspaceBicombing`.
-/
def starCounterexampleA : ConvexClosedBoundeds (realTreeBicombing (StarTree (Fin 3))) :=
  let S : Set (StarTree (Fin 3)) :=
    Metric.metricSegment (StarTree (Fin 3)) StarTree.center (StarTree.spoke 1 rThird) ∪
      Metric.metricSegment (StarTree (Fin 3)) StarTree.center (StarTree.spoke 2 rOne)
  have hcomp := (Metric.IsRealTree.isCompact_metricSegment _ _).union
    (Metric.IsRealTree.isCompact_metricSegment _ _)
  have hconn := (Metric.IsRealTree.isConnected_metricSegment _ _).union
    ⟨StarTree.center, Metric.left_mem_metricSegment _ _, Metric.left_mem_metricSegment _ _⟩
    (Metric.IsRealTree.isConnected_metricSegment _ _)
  ⟨⟨S, hcomp.isClosedBounded hconn.nonempty⟩,
    (isConvexSet_realTreeBicombing_iff_isConnected hconn.nonempty).2 hconn⟩

theorem starCounterexampleA_def :
    (starCounterexampleA : Set (StarTree (Fin 3))) =
      Metric.metricSegment (StarTree (Fin 3)) StarTree.center
          (StarTree.spoke 1 ⟨1 / 3, by norm_num, by norm_num⟩) ∪
        Metric.metricSegment (StarTree (Fin 3)) StarTree.center
          (StarTree.spoke 2 ⟨1, zero_lt_one, le_rfl⟩) := by rfl

private lemma isCompact_starCounterexampleA :
    IsCompact (starCounterexampleA : Set (StarTree (Fin 3))) :=
  (Metric.IsRealTree.isCompact_metricSegment _ _).union
    (Metric.IsRealTree.isCompact_metricSegment _ _)

private lemma mem_starCounterexampleA_iff {z : StarTree (Fin 3)} :
    z ∈ (starCounterexampleA : Set (StarTree (Fin 3))) ↔
      z = StarTree.center ∨ (∃ ρ : Set.Ioc (0 : ℝ) 1, ρ.1 ≤ 1 / 3 ∧ z = StarTree.spoke 1 ρ) ∨
        (∃ ρ : Set.Ioc (0 : ℝ) 1, z = StarTree.spoke 2 ρ) := by
  change z ∈ Metric.metricSegment (StarTree (Fin 3)) StarTree.center (StarTree.spoke 1 rThird) ∪
    Metric.metricSegment (StarTree (Fin 3)) StarTree.center (StarTree.spoke 2 rOne) ↔ _
  rw [Set.mem_union, mem_metricSegment_center_spoke_iff 1 rThird,
    mem_metricSegment_center_spoke_iff 2 rOne]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (rfl | ⟨ρ, hρ, rfl⟩) | (rfl | ⟨ρ, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨ρ, hρ, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨ρ, rfl⟩)
  · rcases h with rfl | ⟨ρ, hρ, rfl⟩ | ⟨ρ, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨ρ, hρ, rfl⟩)
    · exact Or.inr (Or.inr ⟨ρ, ρ.2.2, rfl⟩)

/-- Singleton element $\{\mathrm{spoke}_0(1)\} \in CB(\mathrm{StarTree}(\mathrm{Fin}\ 3))$. -/
def starCounterexampleB : ConvexClosedBoundeds (realTreeBicombing (StarTree (Fin 3))) :=
  ConvexClosedBoundeds.singleton (StarTree.spoke 0 rOne)

private lemma isCompact_singleton_cb (x : StarTree (Fin 3)) :
    IsCompact ((ConvexClosedBoundeds.singleton x :
      ConvexClosedBoundeds (realTreeBicombing (StarTree (Fin 3)))) : Set (StarTree (Fin 3))) := by
  rw [ConvexClosedBoundeds.coe_singleton]; exact isCompact_singleton

private lemma isCompact_starCounterexampleB :
    IsCompact (starCounterexampleB : Set (StarTree (Fin 3))) := isCompact_singleton_cb _

private lemma starTree_consistency_witness :
    realTreeHyperspaceBicombing (StarTree (Fin 3))
        (realTreeHyperspaceBicombing (StarTree (Fin 3)) starCounterexampleA starCounterexampleB 0)
        (realTreeHyperspaceBicombing (StarTree (Fin 3))
          starCounterexampleA starCounterexampleB qHalf) qHalf ≠
      realTreeHyperspaceBicombing (StarTree (Fin 3))
        starCounterexampleA starCounterexampleB (unitComb 0 qHalf qHalf) := by
  let T := StarTree (Fin 3); let σ := realTreeBicombing T
  have hq : unitComb 0 qHalf qHalf = qQuarter := by ext; norm_num [qHalf, qQuarter]
  have hs1A : StarTree.spoke (1 : Fin 3) rThird ∈ (starCounterexampleA : Set T) :=
    mem_starCounterexampleA_iff.2 (Or.inr (Or.inl ⟨rThird, le_rfl, rfl⟩))
  have hs2A : StarTree.spoke (2 : Fin 3) rOne ∈ (starCounterexampleA : Set T) :=
    mem_starCounterexampleA_iff.2 (Or.inr (Or.inr ⟨rOne, rfl⟩))
  have hs0B : StarTree.spoke (0 : Fin 3) rOne ∈ (starCounterexampleB : Set T) := by
    simp [starCounterexampleB]
  have hcenter_s : StarTree.center ∈
      (realTreeHyperspaceBicombing T starCounterexampleA starCounterexampleB qHalf : Set T) := by
    have hmid : σ (StarTree.spoke 2 rOne) (StarTree.spoke 0 rOne) qHalf = StarTree.center :=
      realTreeBicombing_starTree_spoke_spoke_ne_eq (by decide) rOne rOne (by norm_num [qHalf, rOne])
    rw [← hmid, coe_realTreeHyperspaceBicombing]
    exact subset_closure (apply_mem_bicombingJoin hs2A hs0B qHalf)
  have hs1_r : StarTree.spoke (1 : Fin 3) rThird ∈
      (realTreeHyperspaceBicombing T starCounterexampleA starCounterexampleB 0 : Set T) := by
    simpa using hs1A
  have hlhs : StarTree.spoke (1 : Fin 3) rSixth ∈ (realTreeHyperspaceBicombing T
      (realTreeHyperspaceBicombing T starCounterexampleA starCounterexampleB 0)
      (realTreeHyperspaceBicombing T starCounterexampleA starCounterexampleB qHalf)
      qHalf : Set T) := by
    have hpt : σ (StarTree.spoke 1 rThird) StarTree.center qHalf = StarTree.spoke 1 rSixth := by
      rw [realTreeBicombing_starTree_spoke_center 1 rThird (by norm_num [qHalf])]
      congr 1; ext; norm_num [qHalf, rThird, rSixth]
    rw [← hpt, coe_realTreeHyperspaceBicombing]
    exact subset_closure (apply_mem_bicombingJoin hs1_r hcenter_s qHalf)
  have hnot_rhs : StarTree.spoke (1 : Fin 3) rSixth ∉ (realTreeHyperspaceBicombing T
      starCounterexampleA starCounterexampleB (unitComb 0 qHalf qHalf) : Set T) := by
    rw [coe_realTreeHyperspaceBicombing_of_isCompact isCompact_starCounterexampleA
      isCompact_starCounterexampleB, hq, mem_bicombingJoin_iff]
    rintro ⟨a, ha, b, hb, hab⟩
    have hb0 : b = StarTree.spoke 0 rOne := by simpa [starCounterexampleB] using hb
    subst hb0
    rcases mem_starCounterexampleA_iff.1 ha with rfl | ⟨ρ, hρ, rfl⟩ | ⟨ρ, rfl⟩
    · rw [realTreeBicombing_starTree_center_spoke 0 rOne (by norm_num [qQuarter])] at hab
      exact absurd (StarTree.spoke_inj.1 hab).1 (by decide)
    · have hcase : ρ.1 < (qQuarter : ℝ) * (ρ.1 + rOne.1) ∨
          (qQuarter : ℝ) * (ρ.1 + rOne.1) = ρ.1 := by
        change ρ.1 < (1 / 4 : ℝ) * (ρ.1 + 1) ∨ (1 / 4 : ℝ) * (ρ.1 + 1) = ρ.1
        rcases lt_or_eq_of_le hρ with h | h <;> [left; right] <;> linarith
      rcases hcase with hgt | heq
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_gt (by decide) ρ rOne hgt] at hab
        exact absurd (StarTree.spoke_inj.1 hab).1 (by decide)
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_eq (by decide) ρ rOne heq] at hab
        exact StarTree.center_ne_spoke 1 rSixth hab
    · rcases lt_trichotomy ((qQuarter : ℝ) * (ρ.1 + rOne.1)) ρ.1 with hlt | heq | hgt
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_lt (by decide) ρ rOne hlt] at hab
        exact absurd (StarTree.spoke_inj.1 hab).1 (by decide)
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_eq (by decide) ρ rOne heq] at hab
        exact StarTree.center_ne_spoke 1 rSixth hab
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_gt (by decide) ρ rOne hgt] at hab
        exact absurd (StarTree.spoke_inj.1 hab).1 (by decide)
  intro hEq; rw [hEq] at hlhs; exact hnot_rhs hlhs

/-- Consistency fails for `realTreeHyperspaceBicombing` on `Metric.StarTree (Fin 3)`. -/
theorem not_isConsistent_realTreeHyperspaceBicombing_starTree :
    ¬ (realTreeHyperspaceBicombing (StarTree (Fin 3))).IsConsistent := fun hcons ↦
  starTree_consistency_witness <| GeodesicBicombing.isConsistent_iff.1 hcons
    starCounterexampleA starCounterexampleB 0 qHalf qHalf (by norm_num [qHalf])

private def starConvexA₀ : ConvexClosedBoundeds (realTreeBicombing (StarTree (Fin 3))) :=
  ConvexClosedBoundeds.singleton (StarTree.spoke 0 rThird)

private def starConvexC₀ : ConvexClosedBoundeds (realTreeBicombing (StarTree (Fin 3))) :=
  ConvexClosedBoundeds.singleton (StarTree.spoke 1 rThird)

private lemma mem_join_singleton_spoke_starA {k : Fin 3} {t : unitInterval} {z : StarTree (Fin 3)} :
    z ∈ (realTreeHyperspaceBicombing (StarTree (Fin 3))
        (ConvexClosedBoundeds.singleton (StarTree.spoke k rThird))
        starCounterexampleA t : Set (StarTree (Fin 3))) ↔
      ∃ b ∈ (starCounterexampleA : Set (StarTree (Fin 3))),
        realTreeBicombing (StarTree (Fin 3)) (StarTree.spoke k rThird) b t = z := by
  rw [coe_realTreeHyperspaceBicombing_of_isCompact (isCompact_singleton_cb _)
    isCompact_starCounterexampleA, mem_bicombingJoin_iff]
  refine ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ?_,
    fun ⟨b, hb, h⟩ ↦ ⟨_, ConvexClosedBoundeds.mem_singleton.2 rfl, b, hb, h⟩⟩
  rw [ConvexClosedBoundeds.mem_singleton.1 ha] at h; exact ⟨b, hb, h⟩

private lemma starTree_convexity_half_ge :
    1 / 3 ≤ dist (realTreeHyperspaceBicombing (StarTree (Fin 3))
        starConvexA₀ starCounterexampleA qHalf)
      (realTreeHyperspaceBicombing (StarTree (Fin 3))
        starConvexC₀ starCounterexampleA qHalf) := by
  let T := StarTree (Fin 3)
  have hs1B : StarTree.spoke (1 : Fin 3) rThird ∈ (starCounterexampleA : Set T) :=
    mem_starCounterexampleA_iff.2 (Or.inr (Or.inl ⟨rThird, le_rfl, rfl⟩))
  have hs1C : StarTree.spoke (1 : Fin 3) rThird ∈
      (realTreeHyperspaceBicombing T starConvexC₀ starCounterexampleA qHalf : Set T) :=
    mem_join_singleton_spoke_starA.2 ⟨_, hs1B, (realTreeBicombing T).apply_self _ qHalf⟩
  have hinf : 1 / 3 ≤ Metric.infDist (StarTree.spoke (1 : Fin 3) rThird)
      (realTreeHyperspaceBicombing T starConvexA₀ starCounterexampleA qHalf : Set T) := by
    rw [Metric.le_infDist
      (realTreeHyperspaceBicombing T starConvexA₀ starCounterexampleA qHalf).nonempty]
    intro z hz; obtain ⟨b, hb, rfl⟩ := mem_join_singleton_spoke_starA.1 hz
    rcases mem_starCounterexampleA_iff.1 hb with rfl | ⟨ρ, hρ, rfl⟩ | ⟨ρ, rfl⟩
    · rw [realTreeBicombing_starTree_spoke_center 0 rThird (by norm_num [qHalf]),
        StarTree.dist_spoke_spoke_ne (by decide)]
      dsimp only; change 1 / 3 ≤ (1 / 3 : ℝ) + (1 - (1 / 2 : ℝ)) * (1 / 3); norm_num
    · rcases lt_or_eq_of_le hρ with hρ_lt | hρ_eq
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_lt (by decide) rThird ρ
          (by change (1 / 2 : ℝ) * (1 / 3 + ρ.1) < 1 / 3; linarith),
          StarTree.dist_spoke_spoke_ne (by decide)]
        change 1 / 3 ≤ (1 / 3 : ℝ) + (1 / 3 - (1 / 2) * (1 / 3 + ρ.1)); linarith [ρ.2.1]
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_eq (by decide) rThird ρ
          (by change (1 / 2 : ℝ) * (1 / 3 + ρ.1) = 1 / 3; linarith), StarTree.dist_spoke_center]
        rfl
    · rcases lt_trichotomy ((qHalf : ℝ) * (rThird.1 + ρ.1)) rThird.1 with hlt | heq | hgt
      · have hlt' : (1 / 2 : ℝ) * (1 / 3 + ρ.1) < 1 / 3 := hlt
        rw [realTreeBicombing_starTree_spoke_spoke_ne_lt (by decide) rThird ρ hlt,
          StarTree.dist_spoke_spoke_ne (by decide)]
        change 1 / 3 ≤ (1 / 3 : ℝ) + (1 / 3 - (1 / 2) * (1 / 3 + ρ.1)); linarith
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_eq (by decide) rThird ρ heq,
          StarTree.dist_spoke_center]; rfl
      · have hgt' : 1 / 3 < (1 / 2 : ℝ) * (1 / 3 + ρ.1) := hgt
        rw [realTreeBicombing_starTree_spoke_spoke_ne_gt (by decide) rThird ρ hgt,
          StarTree.dist_spoke_spoke_ne (by decide)]
        change 1 / 3 ≤ (1 / 3 : ℝ) + ((1 / 2) * (1 / 3 + ρ.1) - 1 / 3); linarith
  rw [dist_comm]; exact hinf.trans ((realTreeHyperspaceBicombing T
    starConvexC₀ starCounterexampleA qHalf).infDist_le_dist_of_mem hs1C)

private lemma starTree_convexity_quarter_le :
    dist (realTreeHyperspaceBicombing (StarTree (Fin 3)) starConvexA₀ starCounterexampleA qQuarter)
      (realTreeHyperspaceBicombing (StarTree (Fin 3))
        starConvexC₀ starCounterexampleA qQuarter) ≤ 1 / 3 := by
  let T := StarTree (Fin 3)
  have hs2B : StarTree.spoke (2 : Fin 3) rOne ∈ (starCounterexampleA : Set T) :=
    mem_starCounterexampleA_iff.2 (Or.inr (Or.inr ⟨rOne, rfl⟩))
  have hc_mem : ∀ k : Fin 3, k ≠ 2 → StarTree.center ∈ (realTreeHyperspaceBicombing T
      (ConvexClosedBoundeds.singleton (StarTree.spoke k rThird))
      starCounterexampleA qQuarter : Set T) := fun k hk ↦ mem_join_singleton_spoke_starA.2
    ⟨_, hs2B, realTreeBicombing_starTree_spoke_spoke_ne_eq hk rThird rOne
      (by norm_num [qQuarter, rThird, rOne])⟩
  have hle_c : ∀ {k : Fin 3}, k ≠ 2 → ∀ z : T, (∃ b ∈ (starCounterexampleA : Set T),
      realTreeBicombing T (StarTree.spoke k rThird) b qQuarter = z) →
      dist z StarTree.center ≤ 1 / 3 := by
    rintro k hk2 z ⟨b, hb, rfl⟩
    rcases mem_starCounterexampleA_iff.1 hb with rfl | ⟨ρ, hρ, rfl⟩ | ⟨ρ, rfl⟩
    · rw [realTreeBicombing_starTree_spoke_center k rThird (by norm_num [qQuarter]),
        StarTree.dist_spoke_center]; change (1 - (1 / 4 : ℝ)) * (1 / 3) ≤ 1 / 3; norm_num
    · by_cases hk1 : k = 1
      · subst hk1; rw [realTreeBicombing_starTree_spoke_spoke_same 1 rThird ρ qQuarter,
          StarTree.dist_spoke_center]
        change (1 - (1 / 4 : ℝ)) * (1 / 3) + (1 / 4 : ℝ) * ρ.1 ≤ 1 / 3; linarith
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_lt hk1 rThird ρ
          (by change (1 / 4 : ℝ) * (1 / 3 + ρ.1) < 1 / 3; linarith), StarTree.dist_spoke_center]
        change 1 / 3 - (1 / 4 : ℝ) * (1 / 3 + ρ.1) ≤ 1 / 3; linarith [ρ.2.1]
    · rcases lt_or_eq_of_le ρ.2.2 with hρ1 | hρ1
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_lt hk2 rThird ρ
          (by change (1 / 4 : ℝ) * (1 / 3 + ρ.1) < 1 / 3; linarith), StarTree.dist_spoke_center]
        change 1 / 3 - (1 / 4 : ℝ) * (1 / 3 + ρ.1) ≤ 1 / 3; linarith [ρ.2.1]
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_eq hk2 rThird ρ
          (by change (1 / 4 : ℝ) * (1 / 3 + ρ.1) = 1 / 3; linarith), dist_self]; norm_num
  rw [ConvexClosedBoundeds.dist_eq]
  refine Metric.hausdorffDist_le_of_mem_dist (by norm_num) (fun z hz ↦ ?_) (fun w hw ↦ ?_)
  · exact ⟨StarTree.center, hc_mem 1 (by decide),
      hle_c (by decide) z (mem_join_singleton_spoke_starA.1 hz)⟩
  · exact ⟨StarTree.center, hc_mem 0 (by decide),
      hle_c (by decide) w (mem_join_singleton_spoke_starA.1 hw)⟩

private lemma starTree_convexity_threeQuarter_le :
    dist (realTreeHyperspaceBicombing (StarTree (Fin 3))
        starConvexA₀ starCounterexampleA qThreeQuarter)
      (realTreeHyperspaceBicombing (StarTree (Fin 3))
        starConvexC₀ starCounterexampleA qThreeQuarter) ≤ 1 / 6 := by
  let T := StarTree (Fin 3); let σ := realTreeBicombing T
  have hs1B : StarTree.spoke (1 : Fin 3) rThird ∈ (starCounterexampleA : Set T) :=
    mem_starCounterexampleA_iff.2 (Or.inr (Or.inl ⟨rThird, le_rfl, rfl⟩))
  have hs2B : StarTree.spoke (2 : Fin 3) rNinth ∈ (starCounterexampleA : Set T) :=
    mem_starCounterexampleA_iff.2 (Or.inr (Or.inr ⟨rNinth, rfl⟩))
  have hc_mem : ∀ k : Fin 3, k ≠ 2 → StarTree.center ∈ (realTreeHyperspaceBicombing T
      (ConvexClosedBoundeds.singleton (StarTree.spoke k rThird))
      starCounterexampleA qThreeQuarter : Set T) := fun k hk ↦ mem_join_singleton_spoke_starA.2
    ⟨_, hs2B, realTreeBicombing_starTree_spoke_spoke_ne_eq hk rThird rNinth
      (by norm_num [qThreeQuarter, rThird, rNinth])⟩
  have hcA := hc_mem 0 (by decide); have hcC := hc_mem 1 (by decide)
  have h16A : StarTree.spoke (1 : Fin 3) rSixth ∈
      (realTreeHyperspaceBicombing T starConvexA₀ starCounterexampleA qThreeQuarter : Set T) :=
    mem_join_singleton_spoke_starA.2 ⟨_, hs1B, by
      rw [realTreeBicombing_starTree_spoke_spoke_ne_gt (by decide) rThird rThird
        (by norm_num [qThreeQuarter, rThird])]
      congr 1; ext; norm_num [qThreeQuarter, rThird, rSixth]⟩
  have h13C : StarTree.spoke (1 : Fin 3) rThird ∈
      (realTreeHyperspaceBicombing T starConvexC₀ starCounterexampleA qThreeQuarter : Set T) :=
    mem_join_singleton_spoke_starA.2 ⟨_, hs1B, σ.apply_self _ qThreeQuarter⟩
  have hseg : ∀ {A : ConvexClosedBoundeds (realTreeBicombing T)} {r₀ : Set.Ioc (0 : ℝ) 1},
      StarTree.center ∈ (A : Set T) → StarTree.spoke 1 r₀ ∈ (A : Set T) →
        ∀ u : Set.Ioc (0 : ℝ) 1, u.1 ≤ r₀.1 → StarTree.spoke 1 u ∈ (A : Set T) :=
    fun {A r₀} hc hr u hu ↦ (Metric.IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.1
      (isConvexSet_realTreeBicombing_iff_isGeodesicallyConvex.1 A.isConvexSet) _ hc _ hr)
      ((mem_metricSegment_center_spoke_iff 1 r₀).2 (Or.inr ⟨u, hu, rfl⟩))
  have hsegA := hseg hcA h16A; have hsegC := hseg hcC h13C
  rw [ConvexClosedBoundeds.dist_eq]
  refine Metric.hausdorffDist_le_of_mem_dist (by norm_num) (fun z hz ↦ ?_) (fun w hw ↦ ?_)
  · obtain ⟨b, hb, rfl⟩ := mem_join_singleton_spoke_starA.1 hz
    rcases mem_starCounterexampleA_iff.1 hb with rfl | ⟨ρ, hρ, rfl⟩ | ⟨ρ, rfl⟩
    · refine ⟨StarTree.center, hcC, ?_⟩
      rw [realTreeBicombing_starTree_spoke_center 0 rThird (by norm_num [qThreeQuarter]),
        StarTree.dist_spoke_center]; change (1 - (3 / 4 : ℝ)) * (1 / 3) ≤ 1 / 6; norm_num
    · rcases lt_trichotomy ((qThreeQuarter : ℝ) * (rThird.1 + ρ.1)) rThird.1 with hlt | heq | hgt
      · refine ⟨StarTree.center, hcC, ?_⟩
        rw [realTreeBicombing_starTree_spoke_spoke_ne_lt (by decide) rThird ρ hlt,
          StarTree.dist_spoke_center]; change 1 / 3 - (3 / 4 : ℝ) * (1 / 3 + ρ.1) ≤ 1 / 6
        linarith [ρ.2.1]
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_eq (by decide) rThird ρ heq]
        exact ⟨StarTree.center, hcC, by simp⟩
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_gt (by decide) rThird ρ hgt]
        refine ⟨_, ?_, (dist_self _).le.trans (by norm_num)⟩
        exact hsegC _ (by change (3 / 4 : ℝ) * (1 / 3 + ρ.1) - 1 / 3 ≤ 1 / 3; linarith)
    · rcases lt_trichotomy ((qThreeQuarter : ℝ) * (rThird.1 + ρ.1)) rThird.1 with hlt | heq | hgt
      · refine ⟨StarTree.center, hcC, ?_⟩
        rw [realTreeBicombing_starTree_spoke_spoke_ne_lt (by decide) rThird ρ hlt,
          StarTree.dist_spoke_center]; change 1 / 3 - (3 / 4 : ℝ) * (1 / 3 + ρ.1) ≤ 1 / 6
        linarith [ρ.2.1]
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_eq (by decide) rThird ρ heq]
        exact ⟨StarTree.center, hcC, by simp⟩
      · exact ⟨_, mem_join_singleton_spoke_starA.2 ⟨_, mem_starCounterexampleA_iff.2
          (Or.inr (Or.inr ⟨ρ, rfl⟩)), rfl⟩, (dist_eq_zero.2 (by
          rw [realTreeBicombing_starTree_spoke_spoke_ne_gt (by decide) rThird ρ hgt,
            realTreeBicombing_starTree_spoke_spoke_ne_gt (by decide) rThird ρ hgt])).le.trans
          (by norm_num)⟩
  · obtain ⟨b, hb, rfl⟩ := mem_join_singleton_spoke_starA.1 hw
    rcases mem_starCounterexampleA_iff.1 hb with rfl | ⟨ρ, hρ, rfl⟩ | ⟨ρ, rfl⟩
    · rw [realTreeBicombing_starTree_spoke_center 1 rThird (by norm_num [qThreeQuarter])]
      refine ⟨_, ?_, (dist_self _).le.trans (by norm_num)⟩
      exact hsegA _ (by change (1 - (3 / 4 : ℝ)) * (1 / 3) ≤ 1 / 6; norm_num)
    · rw [realTreeBicombing_starTree_spoke_spoke_same 1 rThird ρ qThreeQuarter]
      by_cases hu : (1 - (qThreeQuarter : ℝ)) * rThird.1 + (qThreeQuarter : ℝ) * ρ.1 ≤ 1 / 6
      · refine ⟨_, ?_, (dist_self _).le.trans (by norm_num)⟩; exact hsegA _ hu
      · refine ⟨StarTree.spoke 1 rSixth, h16A, ?_⟩
        rw [StarTree.dist_spoke_spoke_same]; dsimp only
        change |(1 - (3 / 4 : ℝ)) * (1 / 3) + (3 / 4 : ℝ) * ρ.1 - 1 / 6| ≤ 1 / 6
        have hu' : ¬(1 - (3 / 4 : ℝ)) * (1 / 3) + (3 / 4 : ℝ) * ρ.1 ≤ 1 / 6 := hu
        rw [abs_of_pos (by linarith)]; linarith
    · rcases lt_trichotomy ((qThreeQuarter : ℝ) * (rThird.1 + ρ.1)) rThird.1 with hlt | heq | hgt
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_lt (by decide) rThird ρ hlt]
        refine ⟨_, ?_, (dist_self _).le.trans (by norm_num)⟩
        exact hsegA _ (by change 1 / 3 - (3 / 4 : ℝ) * (1 / 3 + ρ.1) ≤ 1 / 6; linarith [ρ.2.1])
      · rw [realTreeBicombing_starTree_spoke_spoke_ne_eq (by decide) rThird ρ heq]
        exact ⟨StarTree.center, hcA, by simp⟩
      · exact ⟨_, mem_join_singleton_spoke_starA.2 ⟨_, mem_starCounterexampleA_iff.2
          (Or.inr (Or.inr ⟨ρ, rfl⟩)), rfl⟩, (dist_eq_zero.2 (by
          rw [realTreeBicombing_starTree_spoke_spoke_ne_gt (by decide) rThird ρ hgt,
            realTreeBicombing_starTree_spoke_spoke_ne_gt (by decide) rThird ρ hgt])).le.trans
          (by norm_num)⟩

/-- Convexity fails for `realTreeHyperspaceBicombing` on `Metric.StarTree (Fin 3)`. -/
theorem not_isConvexBicombing_realTreeHyperspaceBicombing_starTree :
    ¬ (realTreeHyperspaceBicombing (StarTree (Fin 3))).IsConvexBicombing := by
  intro hconv
  have hm : unitComb qQuarter qThreeQuarter qHalf = qHalf := by
    ext; norm_num [qQuarter, qThreeQuarter, qHalf]
  have hle := GeodesicBicombing.isConvexBicombing_iff_unitComb.1 hconv
    starConvexA₀ starCounterexampleA starConvexC₀ starCounterexampleA qQuarter qThreeQuarter qHalf
  rw [hm] at hle
  have h1 := starTree_convexity_half_ge; have h2 := starTree_convexity_quarter_le
  have h3 := starTree_convexity_threeQuarter_le
  change _ ≤ (1 - (1 / 2 : ℝ)) * _ + (1 / 2 : ℝ) * _ at hle; linarith

end StarTreeCounterexamples

/-! ### Sharp Linear $\mathbb{R}$-Tree Equivalence -/

section LinearRealTree

/-- A metric space $T$ is a *linear $\mathbb{R}$-tree* if it is a metric tree (`Metric.IsRealTree`)
in which no three points form a non-degenerate tripod. -/
def IsLinearRealTree (T : Type*) [MetricSpace T] : Prop :=
  Metric.IsRealTree T ∧ ∀ x y z : T, z ∈ Metric.metricSegment T x y ∨
    x ∈ Metric.metricSegment T y z ∨ y ∈ Metric.metricSegment T x z

theorem isLinearRealTree_def (T : Type*) [MetricSpace T] :
    IsLinearRealTree T = (Metric.IsRealTree T ∧ ∀ x y z : T, z ∈ Metric.metricSegment T x y ∨
      x ∈ Metric.metricSegment T y z ∨ y ∈ Metric.metricSegment T x z) := by rfl

@[grind =]
theorem isLinearRealTree_iff {T : Type*} [MetricSpace T] :
    IsLinearRealTree T ↔ Metric.IsRealTree T ∧ ∀ x y z : T, z ∈ Metric.metricSegment T x y ∨
      x ∈ Metric.metricSegment T y z ∨ y ∈ Metric.metricSegment T x z := by rfl

private lemma real_mem_metricSegment_of_le {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    b ∈ Metric.metricSegment ℝ a c := by
  rw [Metric.mem_metricSegment_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.2 hab), abs_of_nonpos (sub_nonpos.2 hbc),
    abs_of_nonpos (sub_nonpos.2 (hab.trans hbc))]; ring

/-- The real line $\mathbb{R}$ is a linear $\mathbb{R}$-tree. -/
theorem isLinearRealTree_real : IsLinearRealTree ℝ := by
  refine ⟨Metric.isRealTree_real, fun x y z ↦ ?_⟩
  rcases le_total x y with hxy | hyx
  · rcases le_total z x with hzx | hxz
    · exact Or.inr (Or.inl (Metric.metricSegment_comm y z ▸ real_mem_metricSegment_of_le hzx hxy))
    · rcases le_total z y with hzy | hyz
      · exact Or.inl (real_mem_metricSegment_of_le hxz hzy)
      · exact Or.inr (Or.inr (real_mem_metricSegment_of_le hxy hyz))
  · rcases le_total z y with hzy | hyz
    · exact Or.inr (Or.inr (Metric.metricSegment_comm x z ▸ real_mem_metricSegment_of_le hzy hyx))
    · rcases le_total z x with hzx | hxz
      · exact Or.inl (Metric.metricSegment_comm x y ▸ real_mem_metricSegment_of_le hyz hzx)
      · exact Or.inr (Or.inl (real_mem_metricSegment_of_le hyx hxz))

/-- The branching tripod `Metric.StarTree (Fin 3)` is not a linear $\mathbb{R}$-tree. -/
theorem not_isLinearRealTree_starTree_fin_three : ¬ IsLinearRealTree (Metric.StarTree (Fin 3)) := by
  intro hlin
  rcases hlin.2 (Metric.StarTree.spoke 0 rOne) (Metric.StarTree.spoke 1 rOne)
      (Metric.StarTree.spoke 2 rOne) with h | h | h <;>
    · rw [Metric.mem_metricSegment_iff, Metric.StarTree.dist_spoke_spoke_ne (by decide),
        Metric.StarTree.dist_spoke_spoke_ne (by decide),
        Metric.StarTree.dist_spoke_spoke_ne (by decide)] at h; norm_num [rOne] at h

private lemma subsingleton_convexClosedBoundeds_of_subsingleton {X : Type*} [MetricSpace X]
    [Subsingleton X] (σ : GeodesicBicombing X) : Subsingleton (ConvexClosedBoundeds σ) := by
  refine ⟨fun A B ↦ ConvexClosedBoundeds.ext ?_⟩
  have hU : ∀ C : ConvexClosedBoundeds σ, (C : Set X) = Set.univ := fun C ↦ by
    obtain ⟨c, hc⟩ := C.nonempty
    exact Set.eq_univ_iff_forall.2 fun x ↦ (Subsingleton.elim x c).symm ▸ hc
  rw [hU A, hU B]

private lemma real_eq_lineMap_of_dist_eq {α β γ : ℝ} {t : unitInterval}
    (h1 : |α - γ| = (t : ℝ) * |α - β|) (h2 : |γ - β| = (1 - (t : ℝ)) * |α - β|) :
    γ = (1 - (t : ℝ)) * α + (t : ℝ) * β := by
  rcases le_total α β with hab | hba
  · have hsum : |α - γ| + |γ - β| = β - α := by
      rw [h1, h2, abs_of_nonpos (sub_nonpos.2 hab)]; ring
    have hαγ : α ≤ γ := by
      by_contra! hlt; rw [abs_of_pos (sub_pos.2 hlt)] at hsum; linarith [neg_le_abs (γ - β)]
    rw [abs_of_nonpos (sub_nonpos.2 hαγ), abs_of_nonpos (sub_nonpos.2 hab)] at h1; linarith
  · have hsum : |β - γ| + |γ - α| = α - β := by
      rw [abs_sub_comm β γ, h2, abs_sub_comm γ α, h1, abs_of_nonneg (sub_nonneg.2 hba)]; ring
    have hγα : γ ≤ α := by
      by_contra! hlt; rw [abs_of_pos (sub_pos.2 hlt)] at hsum; linarith [neg_le_abs (β - γ)]
    rw [abs_of_nonneg (sub_nonneg.2 hγα), abs_of_nonneg (sub_nonneg.2 hba)] at h1; linarith

private lemma isConsistent_and_isConvexBicombing_of_isLinearRealTree {T : Type*} [MetricSpace T]
    (hlin : IsLinearRealTree T) : let _ := hlin.1
    (realTreeHyperspaceBicombing T).IsConsistent ∧
      (realTreeHyperspaceBicombing T).IsConvexBicombing := by
  let _ := hlin.1
  by_cases hsub : Subsingleton T
  · have _ : Subsingleton (ConvexClosedBoundeds (realTreeBicombing T)) :=
      subsingleton_convexClosedBoundeds_of_subsingleton _
    refine ⟨?_, ?_⟩
    · rw [GeodesicBicombing.isConsistent_iff]; intro _ _ _ _ _ _; exact Subsingleton.elim _ _
    · rw [GeodesicBicombing.isConvexBicombing_iff_unitComb]; intro a b c d r s t
      rw [Subsingleton.elim (realTreeHyperspaceBicombing T a b _)
          (realTreeHyperspaceBicombing T c d _),
        Subsingleton.elim (realTreeHyperspaceBicombing T a b r)
          (realTreeHyperspaceBicombing T c d r),
        Subsingleton.elim (realTreeHyperspaceBicombing T a b s)
          (realTreeHyperspaceBicombing T c d s), dist_self, dist_self, dist_self]; norm_num
  · obtain ⟨o, p₁, hne⟩ := not_subsingleton_iff_nontrivial.1 hsub |>.exists_pair_ne
    have hop_pos : 0 < dist o p₁ := dist_pos.2 hne
    classical
    let f : T → ℝ := fun x ↦ if o ∈ Metric.metricSegment T p₁ x then -dist o x else dist o x
    have hf_iso : Isometry f := Isometry.of_dist_eq fun x y ↦ by
      rw [Real.dist_eq]
      by_cases hx : o ∈ Metric.metricSegment T p₁ x <;>
        by_cases hy : o ∈ Metric.metricSegment T p₁ y
      · simp only [f, hx, hy, ↓reduceIte, neg_sub_neg]; rw [abs_sub_comm]
        rw [Metric.mem_metricSegment_iff] at hx hy
        rcases hlin.2 p₁ x y with h | h | h <;> rw [Metric.mem_metricSegment_iff] at h
        · rw [abs_of_nonneg (by linarith [dist_nonneg (x := y) (y := x)])]; linarith [dist_comm y x]
        · exfalso; linarith [dist_triangle x o y, dist_comm o x, dist_comm x p₁, dist_comm p₁ o]
        · rw [abs_of_nonpos (by linarith [dist_nonneg (x := x) (y := y)])]; linarith
      · have hoy := Metric.mem_metricSegment_iff.1 (Metric.metricSegment_comm x y ▸
          (Metric.IsRealTree.metricSegment_subset_union p₁ y x hx).resolve_left hy)
        simp only [f, hx, hy, ↓reduceIte, show -dist o x - dist o y = -(dist o x + dist o y) by
          ring, abs_neg, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
        linarith [dist_comm x o]
      · have hox := Metric.mem_metricSegment_iff.1
          ((Metric.IsRealTree.metricSegment_subset_union p₁ x y hy).resolve_left hx)
        simp only [f, hx, hy, ↓reduceIte, show dist o x - -dist o y = dist o x + dist o y by ring,
          abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]; linarith [dist_comm x o]
      · simp only [f, hx, hy, ↓reduceIte]
        rcases hlin.2 o x y with h | h | h <;> rw [Metric.mem_metricSegment_iff] at h
        · rw [abs_of_nonneg (by linarith [dist_nonneg (x := y) (y := x)])]; linarith [dist_comm y x]
        · exfalso; rcases Metric.IsRealTree.metricSegment_subset_union x p₁ y
              (Metric.mem_metricSegment_iff.2 h) with h1 | h2
          · exact hx (Metric.metricSegment_comm x p₁ ▸ h1)
          · exact hy h2
        · rw [abs_of_nonpos (by linarith [dist_nonneg (x := x) (y := y)])]; linarith
    have hf_interp : ∀ (x y : T) (t : unitInterval),
        f (realTreeBicombing T x y t) = (1 - (t : ℝ)) * f x + (t : ℝ) * f y := fun x y t ↦ by
      refine real_eq_lineMap_of_dist_eq ?_ ?_
      · rw [← Real.dist_eq, hf_iso.dist_eq, (realTreeBicombing T).dist_left_apply,
          ← hf_iso.dist_eq x y, Real.dist_eq]
      · rw [← Real.dist_eq, hf_iso.dist_eq, (realTreeBicombing T).dist_apply_right,
          ← hf_iso.dist_eq x y, Real.dist_eq]
    have hconv : Convex ℝ (Set.range f) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
      let t : unitInterval := ⟨b, hb, by linarith⟩
      refine ⟨realTreeBicombing T x y t, ?_⟩
      simpa [smul_eq_mul, show a = 1 - (t : ℝ) by change a = 1 - b; linarith] using hf_interp x y t
    let e : T ≃ᵢ Set.range f := hf_iso.isometryEquivOnRange
    have hfe : ∀ z : Set.range f, f (e.symm z) = (z : ℝ) :=
      fun z ↦ congrArg Subtype.val (e.apply_symm_apply z)
    have he_symm : ∀ (x y : Set.range f) (t : unitInterval),
        e.symm (convexSubsetBicombing hconv x y t) = realTreeBicombing T (e.symm x) (e.symm y) t :=
      fun x y t ↦ by
        apply e.injective; rw [e.apply_symm_apply]; refine Subtype.ext ?_
        simpa [e, coe_convexSubsetBicombing_apply, smul_eq_mul, hfe x, hfe y] using
          (hf_interp (e.symm x) (e.symm y) t).symm
    have h1 := isConsistent_convexSubsetBicombing hconv
    have h2 := isConvexBicombing_convexSubsetBicombing hconv
    exact ⟨isConsistent_hyperspaceBicombing_of_isometrySemiconj h1 h2
        (isConsistent_realTreeBicombing T) (isConvexBicombing_realTreeBicombing T)
        e.symm he_symm (isConsistent_hyperspaceBicombing_convexSubset hconv),
      isConvexBicombing_hyperspaceBicombing_of_isometrySemiconj h1 h2
        (isConsistent_realTreeBicombing T) (isConvexBicombing_realTreeBicombing T)
        e.symm he_symm (isConvexBicombing_hyperspaceBicombing_convexSubset hconv)⟩

section RescaledStarEmbedding

private lemma scaled_lipschitz {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {φ : X → Y} {L : ℝ} (hL : 0 < L) (hφ : ∀ u v : X, dist (φ u) (φ v) = L * dist u v) :
    LipschitzWith (⟨L, hL.le⟩ : ℝ≥0) φ :=
  LipschitzWith.of_dist_le_mul (K := (⟨L, hL.le⟩ : ℝ≥0)) fun u v ↦ by
    change dist (φ u) (φ v) ≤ L * dist u v; exact (hφ u v).le

private lemma scaled_infDist_image {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {φ : X → Y} {L : ℝ} (hL : 0 < L) (hφ : ∀ u v : X, dist (φ u) (φ v) = L * dist u v)
    (x : X) {C : Set X} (hC : C.Nonempty) :
    Metric.infDist (φ x) (φ '' C) = L * Metric.infDist x C := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨c, hc, hxc⟩ := (Metric.infDist_lt_iff hC).1
      (lt_add_of_pos_right (Metric.infDist x C) (div_pos hε hL))
    calc Metric.infDist (φ x) (φ '' C) ≤ dist (φ x) (φ c) :=
          Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem φ hc)
      _ = L * dist x c := hφ x c
      _ ≤ L * (Metric.infDist x C + ε / L) := by gcongr
      _ = L * Metric.infDist x C + ε := by field_simp [hL.ne']
  · rw [Metric.le_infDist (hC.image φ)]; rintro _ ⟨c, hc, rfl⟩; rw [hφ x c]
    exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hc) hL.le

private lemma scaled_hausdorffDist_image {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {φ : X → Y} {L : ℝ} (hL : 0 < L) (hφ : ∀ u v : X, dist (φ u) (φ v) = L * dist u v)
    {A B : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) :
    Metric.hausdorffDist (φ '' A) (φ '' B) = L * Metric.hausdorffDist A B := by
  have hlip := scaled_lipschitz hL hφ
  have hfinAB := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hAbdd hBbdd
  have hfinφ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hAne.image φ) (hBne.image φ)
    (hlip.isBounded_image hAbdd) (hlip.isBounded_image hBbdd)
  refine le_antisymm ?_ ?_
  · refine Metric.hausdorffDist_le_of_infDist (mul_nonneg hL.le Metric.hausdorffDist_nonneg)
      (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · rcases hy with ⟨a, ha, rfl⟩; rw [scaled_infDist_image hL hφ a hBne]
      exact mul_le_mul_of_nonneg_left (Metric.infDist_le_hausdorffDist_of_mem ha hfinAB) hL.le
    · rcases hy with ⟨b, hb, rfl⟩; rw [scaled_infDist_image hL hφ b hAne, Metric.hausdorffDist_comm]
      have hfinBA : Metric.hausdorffEDist B A ≠ ⊤ := by rwa [Metric.hausdorffEDist_comm]
      exact mul_le_mul_of_nonneg_left (Metric.infDist_le_hausdorffDist_of_mem hb hfinBA) hL.le
  · rw [← le_div_iff₀' hL]
    refine Metric.hausdorffDist_le_of_infDist (div_nonneg Metric.hausdorffDist_nonneg hL.le)
      (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    · rw [le_div_iff₀' hL, ← scaled_infDist_image hL hφ a hBne]
      exact Metric.infDist_le_hausdorffDist_of_mem (Set.mem_image_of_mem φ ha) hfinφ
    · rw [le_div_iff₀' hL, ← scaled_infDist_image hL hφ b hAne, Metric.hausdorffDist_comm]
      have hfinφ' : Metric.hausdorffEDist (φ '' B) (φ '' A) ≠ ⊤ := by
        rwa [Metric.hausdorffEDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem (Set.mem_image_of_mem φ hb) hfinφ'

private lemma exists_scaled_starTree_map {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    (hnot : ¬ IsLinearRealTree T) : ∃ (L : ℝ) (φ : Metric.StarTree (Fin 3) → T),
      0 < L ∧ ∀ u v : Metric.StarTree (Fin 3), dist (φ u) (φ v) = L * dist u v := by
  have hnot_tripod : ¬ ∀ x y z : T, z ∈ Metric.metricSegment T x y ∨
      x ∈ Metric.metricSegment T y z ∨ y ∈ Metric.metricSegment T x z :=
    fun h ↦ hnot ⟨inferInstance, h⟩
  push Not at hnot_tripod; obtain ⟨x₀, x₁, x₂, hx2, hx0, hx1⟩ := hnot_tripod
  obtain ⟨ho10, ho12, ho02⟩ := tripodPoint_mem_metricSegments x₁ x₀ x₂
  set o := Metric.IsRealTree.pointAtDist x₁ x₀ ⟨Metric.gromovProduct x₁ x₀ x₂,
    Metric.gromovProduct_nonneg x₁ x₀ x₂, Metric.gromovProduct_le_dist_left x₁ x₀ x₂⟩
  let x : Fin 3 → T := ![x₀, x₁, x₂]
  have hx_pos : ∀ i : Fin 3, 0 < dist o (x i) := fun i ↦ by
    fin_cases i <;> dsimp [x]
    · exact dist_pos.2 (fun h ↦ hx0 (h ▸ ho12))
    · exact dist_pos.2 (fun h ↦ hx1 (h ▸ ho02))
    · exact dist_pos.2 (fun h ↦ hx2 (Metric.metricSegment_comm x₁ x₀ ▸ h ▸ ho10))
  have ho_seg : ∀ {i j : Fin 3}, i ≠ j → o ∈ Metric.metricSegment T (x i) (x j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      simp only [ne_eq, not_true_eq_false] at hij <;> dsimp [x]
    · exact Metric.metricSegment_comm x₁ x₀ ▸ ho10
    · exact ho02
    · exact ho10
    · exact ho12
    · exact Metric.metricSegment_comm x₀ x₂ ▸ ho02
    · exact Metric.metricSegment_comm x₁ x₂ ▸ ho12
  let L : ℝ := min (dist o x₀) (min (dist o x₁) (dist o x₂))
  have hL_pos : 0 < L := lt_min (hx_pos 0) (lt_min (hx_pos 1) (hx_pos 2))
  have hL_le : ∀ i : Fin 3, L ≤ dist o (x i) := fun i ↦ by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  let rx (i : Fin 3) (r : Set.Ioc (0 : ℝ) 1) : Set.Icc (0 : ℝ) (dist o (x i)) :=
    ⟨r.1 * L, mul_nonneg r.2.1.le hL_pos.le,
      (mul_le_of_le_one_left hL_pos.le r.2.2).trans (hL_le i)⟩
  let φ : Metric.StarTree (Fin 3) → T
    | .center => o | .spoke i r => Metric.IsRealTree.pointAtDist o (x i) (rx i r)
  have hφ_c : φ .center = o := rfl
  have hφ_s : ∀ i r, φ (.spoke i r) = Metric.IsRealTree.pointAtDist o (x i) (rx i r) :=
    fun _ _ ↦ rfl
  refine ⟨L, φ, hL_pos, fun u v ↦ ?_⟩
  rcases Metric.StarTree.eq_center_or_spoke u with rfl | ⟨i, r, rfl⟩ <;>
    rcases Metric.StarTree.eq_center_or_spoke v with rfl | ⟨j, s, rfl⟩
  · simp
  · rw [hφ_c, hφ_s, Metric.IsRealTree.dist_left_pointAtDist, Metric.StarTree.dist_center_spoke]
    change s.1 * L = L * s.1; ring
  · rw [dist_comm, hφ_c, hφ_s, Metric.IsRealTree.dist_left_pointAtDist,
      Metric.StarTree.dist_spoke_center]; change r.1 * L = L * r.1; ring
  · by_cases hij : i = j
    · subst hij; rw [Metric.StarTree.dist_spoke_spoke_same]
      have hseg := Metric.IsRealTree.dist_eq_abs_sub_of_mem_metricSegment
        (Metric.IsRealTree.pointAtDist_mem_metricSegment o (x i) (rx i r))
        (Metric.IsRealTree.pointAtDist_mem_metricSegment o (x i) (rx i s))
      rw [hφ_s, hφ_s, hseg, Metric.IsRealTree.dist_left_pointAtDist,
        Metric.IsRealTree.dist_left_pointAtDist]
      change |r.1 * L - s.1 * L| = L * |r.1 - s.1|
      rw [← sub_mul, abs_mul, abs_of_pos hL_pos, mul_comm]
    · rw [Metric.StarTree.dist_spoke_spoke_ne hij]
      have hu_mem := Metric.mem_metricSegment_iff.1
        (hφ_s i r ▸ Metric.IsRealTree.pointAtDist_mem_metricSegment o (x i) (rx i r))
      have hv_mem := Metric.mem_metricSegment_iff.1
        (hφ_s j s ▸ Metric.IsRealTree.pointAtDist_mem_metricSegment o (x j) (rx j s))
      have hoij := Metric.mem_metricSegment_iff.1 (ho_seg hij)
      have hou : dist o (φ (.spoke i r)) = r.1 * L := by
        rw [hφ_s, Metric.IsRealTree.dist_left_pointAtDist]
      have hov : dist o (φ (.spoke j s)) = s.1 * L := by
        rw [hφ_s, Metric.IsRealTree.dist_left_pointAtDist]
      have htri4 := dist_triangle4 (x i) (φ (.spoke i r)) (φ (.spoke j s)) (x j)
      have htri := dist_triangle (φ (.spoke i r)) o (φ (.spoke j s))
      have heq : dist (φ (.spoke i r)) (φ (.spoke j s)) = r.1 * L + s.1 * L := by
        linarith [dist_comm (x i) o, dist_comm (x i) (φ (.spoke i r)), dist_comm (φ (.spoke i r)) o]
      rw [heq]; ring

private def pushCompactCB {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    {L : ℝ} {φ : Metric.StarTree (Fin 3) → T} (hL : 0 < L)
    (hφ : ∀ u v : Metric.StarTree (Fin 3), dist (φ u) (φ v) = L * dist u v)
    (K : ConvexClosedBoundeds (realTreeBicombing (Metric.StarTree (Fin 3))))
    (hK : IsCompact (K : Set (Metric.StarTree (Fin 3)))) :
    ConvexClosedBoundeds (realTreeBicombing T) :=
  ⟨⟨φ '' (K : Set (Metric.StarTree (Fin 3))),
      (hK.image (scaled_lipschitz hL hφ).continuous).isClosedBounded (K.nonempty.image φ)⟩,
    (isConvexSet_realTreeBicombing_iff_isConnected (K.nonempty.image φ)).2
      (((isConvexSet_realTreeBicombing_iff_isConnected K.nonempty).1 K.isConvexSet).image φ
        (scaled_lipschitz hL hφ).continuous.continuousOn)⟩

private lemma coe_pushCompactCB {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    {L : ℝ} {φ : Metric.StarTree (Fin 3) → T} (hL : 0 < L)
    (hφ : ∀ u v : Metric.StarTree (Fin 3), dist (φ u) (φ v) = L * dist u v)
    (K : ConvexClosedBoundeds (realTreeBicombing (Metric.StarTree (Fin 3))))
    (hK : IsCompact (K : Set (Metric.StarTree (Fin 3)))) :
    ((pushCompactCB hL hφ K hK : ConvexClosedBoundeds (realTreeBicombing T)) : Set T) =
      φ '' (K : Set (Metric.StarTree (Fin 3))) := rfl

private lemma pushCompactCB_bicombing {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    {L : ℝ} {φ : Metric.StarTree (Fin 3) → T}
    (hφ : ∀ u v : Metric.StarTree (Fin 3), dist (φ u) (φ v) = L * dist u v)
    (u v : Metric.StarTree (Fin 3)) (t : unitInterval) :
    φ (realTreeBicombing (Metric.StarTree (Fin 3)) u v t) = realTreeBicombing T (φ u) (φ v) t := by
  let w := realTreeBicombing (Metric.StarTree (Fin 3)) u v t
  have hw_seg : φ w ∈ Metric.metricSegment T (φ u) (φ v) := by
    rw [Metric.mem_metricSegment_iff, hφ, hφ, hφ]
    have hmem := (realTreeBicombing _).isGeodesicSegment u v |>.apply_mem_metricSegment t.2
    rw [Set.projIcc_val, Metric.mem_metricSegment_iff] at hmem
    change dist u w + dist w v = dist u v at hmem; rw [← mul_add, hmem]
  have hw_dist : dist (φ u) (φ w) = (t : ℝ) * dist (φ u) (φ v) := by
    rw [hφ, hφ, (realTreeBicombing _).dist_left_apply]; ring
  exact Metric.IsRealTree.eq_pointAtDist_of_mem_metricSegment hw_seg hw_dist

private lemma pushCompactCB_hyperspaceBicombing {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    {L : ℝ} {φ : Metric.StarTree (Fin 3) → T} (hL : 0 < L)
    (hφ : ∀ u v : Metric.StarTree (Fin 3), dist (φ u) (φ v) = L * dist u v)
    {K₁ K₂ : ConvexClosedBoundeds (realTreeBicombing (Metric.StarTree (Fin 3)))}
    (hK₁ : IsCompact (K₁ : Set (Metric.StarTree (Fin 3))))
    (hK₂ : IsCompact (K₂ : Set (Metric.StarTree (Fin 3)))) (t : unitInterval) :
    realTreeHyperspaceBicombing T (pushCompactCB hL hφ K₁ hK₁) (pushCompactCB hL hφ K₂ hK₂) t =
      pushCompactCB hL hφ (realTreeHyperspaceBicombing (Metric.StarTree (Fin 3)) K₁ K₂ t)
        (isCompact_coe_realTreeHyperspaceBicombing hK₁ hK₂ t) := by
  have hcont := (scaled_lipschitz hL hφ).continuous
  apply ConvexClosedBoundeds.ext
  rw [coe_realTreeHyperspaceBicombing_of_isCompact (hK₁.image hcont) (hK₂.image hcont),
    coe_pushCompactCB, coe_pushCompactCB, coe_pushCompactCB,
    coe_realTreeHyperspaceBicombing_of_isCompact hK₁ hK₂]
  ext y; simp only [mem_bicombingJoin_iff, Set.mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hy⟩
    exact ⟨_, ⟨a, ha, b, hb, rfl⟩, by rw [← hy, pushCompactCB_bicombing hφ]⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, hy⟩
    exact ⟨φ a, ⟨a, ha, rfl⟩, φ b, ⟨b, hb, rfl⟩, by rw [← hy, pushCompactCB_bicombing hφ]⟩

private lemma not_isConsistent_and_not_isConvex_of_not_isLinearRealTree {T : Type*}
    [MetricSpace T] [Metric.IsRealTree T] (hnot : ¬ IsLinearRealTree T) :
    ¬ (realTreeHyperspaceBicombing T).IsConsistent ∧
      ¬ (realTreeHyperspaceBicombing T).IsConvexBicombing := by
  obtain ⟨L, φ, hL, hφ⟩ := exists_scaled_starTree_map hnot
  have hφ_inj : Function.Injective φ := fun u v huv ↦ dist_eq_zero.1 <|
    (mul_eq_zero.1 (by rw [← hφ u v, huv, dist_self])).resolve_left hL.ne'
  refine ⟨fun hcons ↦ ?_, fun hconv ↦ ?_⟩
  · have hA := isCompact_starCounterexampleA; have hB := isCompact_starCounterexampleB
    have hr := isCompact_coe_realTreeHyperspaceBicombing hA hB 0
    have hs := isCompact_coe_realTreeHyperspaceBicombing hA hB qHalf
    have hEq := GeodesicBicombing.isConsistent_iff.1 hcons
      (pushCompactCB hL hφ starCounterexampleA hA) (pushCompactCB hL hφ starCounterexampleB hB)
      0 qHalf qHalf (by norm_num [qHalf])
    rw [pushCompactCB_hyperspaceBicombing hL hφ hA hB 0,
      pushCompactCB_hyperspaceBicombing hL hφ hA hB qHalf,
      pushCompactCB_hyperspaceBicombing hL hφ hr hs qHalf,
      pushCompactCB_hyperspaceBicombing hL hφ hA hB (unitComb 0 qHalf qHalf)] at hEq
    have hset := congrArg (SetLike.coe : ConvexClosedBoundeds (realTreeBicombing T) → Set T) hEq
    rw [coe_pushCompactCB, coe_pushCompactCB] at hset
    exact starTree_consistency_witness <|
      ConvexClosedBoundeds.ext ((Set.image_injective.2 hφ_inj) hset)
  · have hm : unitComb qQuarter qThreeQuarter qHalf = qHalf := by
      ext; norm_num [qQuarter, qThreeQuarter, qHalf]
    have hA₀ : IsCompact (starConvexA₀ : Set (Metric.StarTree (Fin 3))) := isCompact_singleton_cb _
    have hC₀ : IsCompact (starConvexC₀ : Set (Metric.StarTree (Fin 3))) := isCompact_singleton_cb _
    have hB₀ := isCompact_starCounterexampleA
    have hle := GeodesicBicombing.isConvexBicombing_iff_unitComb.1 hconv
      (pushCompactCB hL hφ starConvexA₀ hA₀) (pushCompactCB hL hφ starCounterexampleA hB₀)
      (pushCompactCB hL hφ starConvexC₀ hC₀) (pushCompactCB hL hφ starCounterexampleA hB₀)
      qQuarter qThreeQuarter qHalf
    rw [hm, pushCompactCB_hyperspaceBicombing hL hφ hA₀ hB₀ qHalf,
      pushCompactCB_hyperspaceBicombing hL hφ hC₀ hB₀ qHalf,
      pushCompactCB_hyperspaceBicombing hL hφ hA₀ hB₀ qQuarter,
      pushCompactCB_hyperspaceBicombing hL hφ hC₀ hB₀ qQuarter,
      pushCompactCB_hyperspaceBicombing hL hφ hA₀ hB₀ qThreeQuarter,
      pushCompactCB_hyperspaceBicombing hL hφ hC₀ hB₀ qThreeQuarter] at hle
    have hdist_eq : ∀ {K₁ K₂ : ConvexClosedBoundeds (realTreeBicombing (Metric.StarTree (Fin 3)))}
        (hK₁ : IsCompact (K₁ : Set (Metric.StarTree (Fin 3))))
        (hK₂ : IsCompact (K₂ : Set (Metric.StarTree (Fin 3)))),
        dist (pushCompactCB hL hφ K₁ hK₁) (pushCompactCB hL hφ K₂ hK₂) = L * dist K₁ K₂ := by
      intro K₁ K₂ hK₁ hK₂; rw [ConvexClosedBoundeds.dist_eq, ConvexClosedBoundeds.dist_eq,
        coe_pushCompactCB, coe_pushCompactCB]
      exact scaled_hausdorffDist_image hL hφ K₁.nonempty K₂.nonempty K₁.isBounded K₂.isBounded
    rw [hdist_eq, hdist_eq, hdist_eq] at hle
    have h1 := mul_le_mul_of_nonneg_left starTree_convexity_half_ge hL.le
    have h2 := mul_le_mul_of_nonneg_left starTree_convexity_quarter_le hL.le
    have h3 := mul_le_mul_of_nonneg_left starTree_convexity_threeQuarter_le hL.le
    change _ ≤ (1 - (1 / 2 : ℝ)) * _ + (1 / 2 : ℝ) * _ at hle; nlinarith

end RescaledStarEmbedding

/-- For any $\mathbb{R}$-tree $T$, `realTreeHyperspaceBicombing T` is consistent on $CB(T)$ if and
only if $T$ is a linear $\mathbb{R}$-tree (`IsLinearRealTree T`). -/
theorem isConsistent_realTreeHyperspaceBicombing_iff {T : Type*} [MetricSpace T]
    [Metric.IsRealTree T] :
    (realTreeHyperspaceBicombing T).IsConsistent ↔ IsLinearRealTree T := by
  refine ⟨fun hcons ↦ ?_,
    fun hlin ↦ (isConsistent_and_isConvexBicombing_of_isLinearRealTree hlin).1⟩
  by_contra hnot; exact (not_isConsistent_and_not_isConvex_of_not_isLinearRealTree hnot).1 hcons

/-- For any $\mathbb{R}$-tree $T$, `realTreeHyperspaceBicombing T` is a convex bicombing on
$CB(T)$ if and only if $T$ is a linear $\mathbb{R}$-tree (`IsLinearRealTree T`). -/
theorem isConvexBicombing_realTreeHyperspaceBicombing_iff {T : Type*} [MetricSpace T]
    [Metric.IsRealTree T] :
    (realTreeHyperspaceBicombing T).IsConvexBicombing ↔ IsLinearRealTree T := by
  refine ⟨fun hconv ↦ ?_,
    fun hlin ↦ (isConsistent_and_isConvexBicombing_of_isLinearRealTree hlin).2⟩
  by_contra hnot; exact (not_isConsistent_and_not_isConvex_of_not_isLinearRealTree hnot).2 hconv

end LinearRealTree

end Papers.arxiv_2106_12681

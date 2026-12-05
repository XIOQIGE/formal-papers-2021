module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yibo Ji, Alexey A. Tuzhilin,
   "Gromov-Hausdorff Distance Between Segment and Circle", arXiv:2101.05762 (v1),
   https://arxiv.org/abs/2101.05762. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.ComplexGeometricAnalysis.TangentCone
public import PaperLib.Topology.FixedPoint.Nadler
public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.Topology.EMetricSpace.Weak

/-!
# Metric Hyperspaces and Gromov–Hausdorff Preliminaries

This module formalizes Section 2 (`Preliminaries`) of Yibo Ji and Alexey A. Tuzhilin,
*"Gromov–Hausdorff Distance Between Segment and Circle"* (`arXiv:2101.05762v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Hausdorff hyperspace $\mathcal{H}(X)$** (`Metric.ClosedBoundeds X`): simultaneous
   completeness, total boundedness, and compactness of $X$ and $\mathcal{H}(X)$, with scoped
   hyperspace and element compactness instances.
2. **Subspace Hausdorff comparison and closed correspondences**: subspace Gromov–Hausdorff upper
   bounds, closure vanishing, closure-invariance of correspondence distortion,
   closed-correspondence infimum formulas, and isometric invariance transfers.
3. **Elementary Gromov–Hausdorff properties**: single-point distance, diameter-difference lower
   bound, maximum-diameter upper bound, bounded finiteness, and `Metric.WithScaledDist` scaling.

## Main declarations

- Hyperspace properties: `Papers.arxiv_2101_05762.instCompleteSpaceClosedBoundeds`,
  `Papers.arxiv_2101_05762.instCompactSpaceClosedBoundeds`,
  `Papers.arxiv_2101_05762.instNonemptyElemClosedBoundeds`,
  `Papers.arxiv_2101_05762.instCompactSpaceElemClosedBoundeds`,
  `Papers.arxiv_2101_05762.closedBoundeds_completeness_totallyBounded_compactness_iff`.
- Subspace comparison, closed correspondences, and isometric transfers:
  `Papers.arxiv_2101_05762.correspondenceEGHDist_subtype_le_hausdorffEDist`,
  `Papers.arxiv_2101_05762.ghDist_subtype_le_hausdorffDist`,
  `Papers.arxiv_2101_05762.correspondenceEGHDist_subtype_closure`,
  `Papers.arxiv_2101_05762.ghDist_subtype_closure`,
  `Papers.arxiv_2101_05762.isCorrespondence_closure`,
  `Papers.arxiv_2101_05762.edistortion_closure`, `Papers.arxiv_2101_05762.distortion_closure`,
  `Papers.arxiv_2101_05762.correspondenceEGHDist_eq_iInf_isClosed`,
  `Papers.arxiv_2101_05762.ghDist_eq_half_sInf_isClosed_distortion`,
  `Papers.arxiv_2101_05762.ghDist_congr_right_of_isometryEquiv`,
  `Papers.arxiv_2101_05762.correspondenceEGHDist_congr_right_of_isometryEquiv`.
- Elementary diameter bounds and rescaling:
  `Papers.arxiv_2101_05762.correspondenceEGHDist_of_subsingleton_left`,
  `Papers.arxiv_2101_05762.ghDist_of_subsingleton_left`,
  `Papers.arxiv_2101_05762.correspondenceEGHDist_le_half_max_ediam`,
  `Papers.arxiv_2101_05762.ghDist_le_half_max_diam`,
  `Papers.arxiv_2101_05762.half_edist_ediam_le_correspondenceEGHDist`,
  `Papers.arxiv_2101_05762.half_abs_diam_sub_le_ghDist`,
  `Papers.arxiv_2101_05762.correspondenceEGHDist_withScaledDist`,
  `Papers.arxiv_2101_05762.ghDist_withScaledDist`.

## Source correspondence

In `JiTuzhilin.tex` (`arXiv:2101.05762v1`, inside
`Papers.arxiv_2101_05762`):
- `` (Section 2, lines 298–300): `instCompleteSpaceClosedBoundeds`,
  `closedBoundeds_completeSpace_iff`, `closedBoundeds_totallyBounded_univ_iff`,
  `closedBoundeds_compactSpace_iff`, `instCompactSpaceClosedBoundeds`,
  `closedBoundeds_completeness_totallyBounded_compactness_iff`.
- Section 2 subspace comparison & closed correspondences (lines 312–319):
  `correspondenceEGHDist_subtype_le_hausdorffEDist`, `ghDist_subtype_le_hausdorffDist`,
  `correspondenceEGHDist_subtype_closure`, `ghDist_subtype_closure`, `isCorrespondence_closure`,
  `edistortion_closure`, `distortion_closure`, `correspondenceEGHDist_eq_iInf_isClosed`,
  `ghDist_eq_half_sInf_isClosed_distortion`, `ghDist_congr_right_of_isometryEquiv`,
  `ghDist_congr_left_of_isometryEquiv`, `correspondenceEGHDist_congr_right_of_isometryEquiv`,
  `correspondenceEGHDist_congr_left_of_isometryEquiv`.
- `` (``–``, lines 323–334):
  `correspondenceEGHDist_of_subsingleton_left`, `correspondenceEGHDist_of_subsingleton_right`,
  `ghDist_of_subsingleton_left`, `ghDist_of_subsingleton_right`,
  `half_edist_ediam_le_correspondenceEGHDist`, `half_abs_diam_sub_le_toReal_correspondenceEGHDist`,
  `half_abs_diam_sub_le_ghDist`, `correspondenceEGHDist_le_half_max_ediam`,
  `correspondenceEGHDist_ne_top_of_boundedSpace`, `ghDist_le_half_max_diam`,
  `correspondenceEGHDist_withScaledDist`, `ghDist_withScaledDist`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_05762

open Bornology Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Section 2.1: Completeness, Total Boundedness, and Compactness of $\mathcal{H}(X)$ -/

section HyperspaceProperties

variable {X : Type*} [MetricSpace X]

/-- When $X$ is a complete metric space, the closed-bounded hyperspace `Metric.ClosedBoundeds X`
equipped with the Hausdorff metric is complete. -/
scoped instance instCompleteSpaceClosedBoundeds [CompleteSpace X] :
    CompleteSpace (Metric.ClosedBoundeds X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hv : CauchySeq (fun n ↦ (u n).toCloseds) :=
    Metric.ClosedBoundeds.isometry_toCloseds.lipschitzWith.uniformContinuous.comp_cauchySeq hu
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete hv
  obtain ⟨N, hN⟩ := EMetric.tendsto_atTop.mp hZ 1 zero_lt_one
  have hed : Metric.hausdorffEDist (u N : Set X) (Z : Set X) < 1 := hN N le_rfl
  obtain ⟨x₀, hx₀⟩ := (u N).nonempty
  obtain ⟨z₀, hz₀, -⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hx₀ hed
  obtain ⟨R, hR⟩ := (u N).isBounded.subset_closedBall x₀
  have hZ_bdd : Bornology.IsBounded (Z : Set X) := by
    refine Metric.isBounded_closedBall.subset (t := Metric.closedBall x₀ (1 + R)) fun z hz ↦ ?_
    have hed' : Metric.hausdorffEDist (Z : Set X) (u N : Set X) < 1 := by
      rwa [Metric.hausdorffEDist_comm]
    obtain ⟨y, hy, hzy⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hz hed'
    exact Metric.mem_closedBall.mpr ((dist_triangle z y x₀).trans (by
      linarith [ENNReal.ofReal_lt_one.mp (edist_dist z y ▸ hzy), Metric.mem_closedBall.mp (hR hy)]))
  let A : Metric.ClosedBoundeds X := ⟨Z, ⟨⟨z₀, hz₀⟩, Z.isClosed, hZ_bdd⟩⟩
  have hAZ : A.toCloseds = Z := Closeds.ext rfl
  refine ⟨A, ?_⟩
  rw [Metric.ClosedBoundeds.isometry_toCloseds.isUniformInducing.isInducing.tendsto_nhds_iff]
  simpa only [Function.comp_def, hAZ] using hZ

/-- A metric space $X$ is complete if and only if its closed-bounded hyperspace
`Metric.ClosedBoundeds X` is complete. -/
theorem closedBoundeds_completeSpace_iff :
    CompleteSpace X ↔ CompleteSpace (Metric.ClosedBoundeds X) := by
  refine ⟨fun _ ↦ instCompleteSpaceClosedBoundeds, fun hCB ↦ ?_⟩
  have : CompleteSpace (Metric.ClosedBoundeds X) := hCB
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  have hu : CauchySeq (fun n ↦ Metric.ClosedBoundeds.singleton (x n)) :=
    Metric.ClosedBoundeds.isometry_singleton.lipschitzWith.uniformContinuous.comp_cauchySeq hx
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hu; obtain ⟨a, ha⟩ := A.nonempty
  refine ⟨a, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hA ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨y, hy, hay⟩ :=
    Metric.ClosedBoundeds.exists_dist_lt_of_dist_lt ha (dist_comm A _ ▸ hN n hn)
  obtain rfl : y = x n := Metric.ClosedBoundeds.mem_singleton.mp hy
  rwa [dist_comm]

/-- A metric space $X$ is totally bounded if and only if its closed-bounded hyperspace
`Metric.ClosedBoundeds X` is totally bounded. -/
theorem closedBoundeds_totallyBounded_univ_iff :
    TotallyBounded (Set.univ : Set X) ↔
      TotallyBounded (Set.univ : Set (Metric.ClosedBoundeds X)) := by
  refine ⟨fun hX ↦ ?_,
    totallyBounded_preimage Metric.ClosedBoundeds.isometry_singleton.isUniformInducing⟩
  have hCloseds : TotallyBounded (Set.univ : Set (Closeds X)) := by
    simpa only [Set.subset_univ, Set.ofPred_true] using
      Closeds.totallyBounded_subsets_of_totallyBounded hX
  exact totallyBounded_preimage Metric.ClosedBoundeds.isometry_toCloseds.isUniformInducing hCloseds

/-- A metric space $X$ is compact if and only if its closed-bounded hyperspace
`Metric.ClosedBoundeds X` is compact. -/
theorem closedBoundeds_compactSpace_iff :
    CompactSpace X ↔ CompactSpace (Metric.ClosedBoundeds X) := by
  rw [← isCompact_univ_iff, ← isCompact_univ_iff, isCompact_iff_totallyBounded_isComplete,
    isCompact_iff_totallyBounded_isComplete, ← completeSpace_iff_isComplete_univ,
    ← completeSpace_iff_isComplete_univ, closedBoundeds_totallyBounded_univ_iff,
    closedBoundeds_completeSpace_iff]

/-- When $X$ is a compact metric space, its closed-bounded hyperspace `Metric.ClosedBoundeds X` is
compact. -/
scoped instance instCompactSpaceClosedBoundeds [CompactSpace X] :
    CompactSpace (Metric.ClosedBoundeds X) :=
  closedBoundeds_compactSpace_iff.mp ‹_›

end HyperspaceProperties

/-- Completeness, total boundedness, and compactness hold simultaneously for a metric space $X$ and
for its Hausdorff hyperspace `Metric.ClosedBoundeds X` of nonempty closed bounded subsets. -/
theorem closedBoundeds_completeness_totallyBounded_compactness_iff (X : Type*) [MetricSpace X] :
    (CompleteSpace X ↔ CompleteSpace (Metric.ClosedBoundeds X)) ∧
      (TotallyBounded (Set.univ : Set X) ↔
        TotallyBounded (Set.univ : Set (Metric.ClosedBoundeds X))) ∧
      (CompactSpace X ↔ CompactSpace (Metric.ClosedBoundeds X)) :=
  ⟨closedBoundeds_completeSpace_iff, closedBoundeds_totallyBounded_univ_iff,
    closedBoundeds_compactSpace_iff⟩

/-- Every element `Z : Metric.ClosedBoundeds X` is nonempty as a subtype. -/
scoped instance instNonemptyElemClosedBoundeds {X : Type*} [PseudoMetricSpace X]
    (Z : Metric.ClosedBoundeds X) : Nonempty Z := Z.nonempty.to_subtype

/-- Every element `Z : Metric.ClosedBoundeds ℝ` is compact as a subtype. -/
scoped instance instCompactSpaceElemClosedBoundeds (Z : Metric.ClosedBoundeds ℝ) :
    CompactSpace Z :=
  isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded Z.isClosed Z.isBounded)

/-! ### Section 2.2: Subspace Hausdorff Comparison and Closed Correspondences -/

section SubspaceAndClosure

/-- For any two nonempty subsets $A, B \subseteq X$ of a pseudometric space, the extended
correspondence Gromov–Hausdorff distance between $A$ and $B$ is at most their extended Hausdorff
distance in $X$. -/
theorem correspondenceEGHDist_subtype_le_hausdorffEDist {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    Metric.correspondenceEGHDist A B ≤ Metric.hausdorffEDist A B := by
  by_cases hfin : Metric.hausdorffEDist A B = ⊤
  · rw [hfin]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hδ : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    let r : ℝ := Metric.hausdorffDist A B + (ε : ℝ)
    let R : Set (A × B) := {p | dist (p.1 : X) (p.2 : X) < r}
    have hR : Metric.IsCorrespondence R := by
      rw [Metric.isCorrespondence_iff]; refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
      · obtain ⟨y, hyB, hay⟩ := (Metric.infDist_lt_iff hB).mp
          ((Metric.infDist_le_hausdorffDist_of_mem a.2 hfin).trans_lt (lt_add_of_pos_right _ hδ))
        exact ⟨⟨y, hyB⟩, hay⟩
      · have hfin' : Metric.hausdorffEDist B A ≠ ⊤ := by rwa [Metric.hausdorffEDist_comm]
        obtain ⟨x, hxA, hbx⟩ := (Metric.infDist_lt_iff hA).mp
          ((Metric.infDist_le_hausdorffDist_of_mem b.2 hfin').trans_lt
            (by rw [Metric.hausdorffDist_comm]; exact lt_add_of_pos_right _ hδ))
        rw [dist_comm] at hbx; exact ⟨⟨x, hxA⟩, hbx⟩
    have hedis : Metric.edistortion R ≤ ENNReal.ofReal (2 * r) :=
      Metric.edistortion_le_iff.mpr fun ⟨a₁, b₁⟩ hp ⟨a₂, b₂⟩ hq ↦ by
        change dist (a₁ : X) (b₁ : X) < r at hp; change dist (a₂ : X) (b₂ : X) < r at hq
        rw [edist_dist, Real.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
        refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
        · linarith [dist_triangle4 (a₁ : X) (b₁ : X) (b₂ : X) (a₂ : X), dist_comm (b₂ : X) (a₂ : X)]
        · linarith [dist_triangle4 (b₁ : X) (a₁ : X) (a₂ : X) (b₂ : X), dist_comm (b₁ : X) (a₁ : X)]
    have h2r : ENNReal.ofReal (2 * r) / 2 = Metric.hausdorffEDist A B + (ε : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
        ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top,
        ENNReal.ofReal_add Metric.hausdorffDist_nonneg hδ.le, Metric.hausdorffDist,
        ENNReal.ofReal_toReal hfin, ENNReal.ofReal_coe_nnreal]
    rw [Metric.correspondenceEGHDist_def, ← h2r]; gcongr; exact iInf₂_le_of_le R hR hedis

/-- For any two nonempty compact subsets $A, B \subseteq X$ of a metric space $X$, the
Gromov–Hausdorff distance between $A$ and $B$ is at most their Hausdorff distance in $X$. -/
theorem ghDist_subtype_le_hausdorffDist {X : Type*} [MetricSpace X] (A B : Set X)
    [CompactSpace A] [Nonempty A] [CompactSpace B] [Nonempty B] :
    GromovHausdorff.ghDist A B ≤ Metric.hausdorffDist A B := by
  simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
    GromovHausdorff.ghDist_le_hausdorffDist
      (Isometry.of_dist_eq (f := ((↑) : A → X)) fun _ _ ↦ rfl)
      (Isometry.of_dist_eq (f := ((↑) : B → X)) fun _ _ ↦ rfl)

/-- The extended correspondence Gromov–Hausdorff distance between a nonempty subset $A \subseteq X$
of a pseudometric space and its closure $\overline{A}$ vanishes. -/
theorem correspondenceEGHDist_subtype_closure {X : Type*} [PseudoMetricSpace X]
    {A : Set X} (hA : A.Nonempty) : Metric.correspondenceEGHDist A (closure A) = 0 :=
  nonpos_iff_eq_zero.mp <|
    (correspondenceEGHDist_subtype_le_hausdorffEDist hA hA.closure).trans_eq
      Metric.hausdorffEDist_self_closure

/-- The Gromov–Hausdorff distance between a nonempty compact subset $A \subseteq X$ of a metric
space and its compact closure $\overline{A}$ vanishes. -/
theorem ghDist_subtype_closure {X : Type*} [MetricSpace X] (A : Set X)
    [CompactSpace A] [Nonempty A] [CompactSpace (closure A)] [Nonempty (closure A)] :
    GromovHausdorff.ghDist A (closure A) = 0 := by
  rw [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist,
    correspondenceEGHDist_subtype_closure (Set.nonempty_coe_sort.mp ‹Nonempty A›),
    ENNReal.toReal_zero]

/-- If $R \subseteq X \times Y$ is a metric correspondence between topological spaces, then its
closure $\overline{R} \subseteq X \times Y$ is also a metric correspondence. -/
theorem isCorrespondence_closure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R : Set (X × Y)} (hR : Metric.IsCorrespondence R) :
    Metric.IsCorrespondence (closure R) := by
  rw [Metric.isCorrespondence_iff] at hR ⊢
  exact ⟨fun x ↦ let ⟨y, hy⟩ := hR.1 x; ⟨y, subset_closure hy⟩,
    fun y ↦ let ⟨x, hx⟩ := hR.2 y; ⟨x, subset_closure hx⟩⟩

/-- Taking the topological closure of a binary relation $R \subseteq X \times Y$ between
pseudometric spaces preserves its extended metric distortion. -/
@[simp]
theorem edistortion_closure {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) : Metric.edistortion (closure R) = Metric.edistortion R := by
  refine le_antisymm ?_ (Metric.edistortion_mono subset_closure)
  rw [Metric.edistortion_le_iff]; intro p hp q hq
  have hclosed : IsClosed {w : (X × Y) × (X × Y) |
      edist (dist w.1.1 w.2.1) (dist w.1.2 w.2.2) ≤ Metric.edistortion R} :=
    isClosed_le (by fun_prop) continuous_const
  have hmem : (p, q) ∈ closure (R ×ˢ R) := by rw [closure_prod_eq]; exact ⟨hp, hq⟩
  exact closure_minimal (fun w hw ↦ Metric.edist_dist_le_edistortion
    (Set.mem_prod.mp hw).1 (Set.mem_prod.mp hw).2) hclosed hmem

/-- Taking the topological closure of a binary relation $R \subseteq X \times Y$ between
pseudometric spaces preserves its real metric distortion. -/
@[simp]
theorem distortion_closure {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) : Metric.distortion (closure R) = Metric.distortion R := by
  rw [Metric.distortion_def, Metric.distortion_def, edistortion_closure]

/-- Closed-correspondence infimum representation of `Metric.correspondenceEGHDist`: on arbitrary
pseudometric spaces $X$ and $Y$, the infimum of extended distortions over all correspondences agrees
with the infimum over closed correspondences. -/
theorem correspondenceEGHDist_eq_iInf_isClosed (X Y : Type*)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Metric.correspondenceEGHDist X Y =
      (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R) (_ : IsClosed R),
        Metric.edistortion R) / 2 := by
  rw [Metric.correspondenceEGHDist_def]; congr 1
  exact le_antisymm (le_iInf₂ fun R hR ↦ le_iInf fun _ ↦ iInf₂_le R hR)
    (le_iInf₂ fun R hR ↦ iInf₂_le_of_le (closure R) (isCorrespondence_closure hR)
      (iInf_le_of_le isClosed_closure (edistortion_closure R).le))

/-- Closed-correspondence infimum formula for the Gromov–Hausdorff distance between nonempty
compact metric spaces: $\mathrm{d}_{\mathrm{GH}}(X, Y) = \frac{1}{2} \inf \{\mathrm{dis}(R) :
R \subseteq X \times Y \text{ closed correspondence}\}$. -/
theorem ghDist_eq_half_sInf_isClosed_distortion (X Y : Type*)
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    GromovHausdorff.ghDist X Y =
      sInf (Metric.distortion ''
        {R : Set (X × Y) | Metric.IsCorrespondence R ∧ IsClosed R}) / 2 := by
  set S : Set ℝ := Metric.distortion '' {R : Set (X × Y) | Metric.IsCorrespondence R ∧ IsClosed R}
  have hleast : IsLeast S (2 * GromovHausdorff.ghDist X Y) := by
    refine ⟨⟨closure (GromovHausdorff.optimalCorrespondence X Y),
      ⟨isCorrespondence_closure (GromovHausdorff.isCorrespondence_optimalCorrespondence X Y),
        isClosed_closure⟩, ?_⟩, ?_⟩
    · rw [distortion_closure, GromovHausdorff.distortion_optimalCorrespondence]
    · rintro _ ⟨R, ⟨hR, -⟩, rfl⟩; linarith [GromovHausdorff.ghDist_le_half_distortion hR]
  rw [hleast.csInf_eq]; ring

/-- Right-hand isometric invariance of `GromovHausdorff.ghDist`. -/
theorem ghDist_congr_right_of_isometryEquiv {X Y Y' : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MetricSpace Y'] [CompactSpace Y'] [Nonempty Y'] (e : Y ≃ᵢ Y') :
    GromovHausdorff.ghDist X Y = GromovHausdorff.ghDist X Y' := by
  simp only [GromovHausdorff.ghDist,
    GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨e⟩]

/-- Left-hand isometric invariance of `GromovHausdorff.ghDist`. -/
theorem ghDist_congr_left_of_isometryEquiv {X X' Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace X'] [CompactSpace X'] [Nonempty X']
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (e : X ≃ᵢ X') :
    GromovHausdorff.ghDist X Y = GromovHausdorff.ghDist X' Y := by
  simp only [GromovHausdorff.ghDist,
    GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨e⟩]

private lemma correspondenceEGHDist_le_of_isometryEquiv_right {X Y Y' : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Y'] (e : Y ≃ᵢ Y') :
    Metric.correspondenceEGHDist X Y' ≤ Metric.correspondenceEGHDist X Y := by
  rw [Metric.correspondenceEGHDist_def, Metric.correspondenceEGHDist_def]; gcongr
  refine le_iInf₂ fun R hR ↦ ?_
  refine iInf₂_le_of_le {p | (p.1, e.symm p.2) ∈ R}
    ⟨fun x ↦ ?_, fun y' ↦ hR.2 (e.symm y')⟩ (Metric.edistortion_le_iff.mpr fun p hp q hq ↦ ?_)
  · obtain ⟨y, hxy⟩ := hR.1 x
    exact ⟨e y, by simpa only [Set.mem_ofPred_eq, e.symm_apply_apply] using hxy⟩
  · rw [← e.symm.isometry.dist_eq p.2 q.2]
    exact Metric.edist_dist_le_edistortion (p := (p.1, e.symm p.2)) (q := (q.1, e.symm q.2)) hp hq

/-- Right-hand isometric invariance of `Metric.correspondenceEGHDist`. -/
theorem correspondenceEGHDist_congr_right_of_isometryEquiv {X Y Y' : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Y'] (e : Y ≃ᵢ Y') :
    Metric.correspondenceEGHDist X Y = Metric.correspondenceEGHDist X Y' :=
  le_antisymm (correspondenceEGHDist_le_of_isometryEquiv_right e.symm)
    (correspondenceEGHDist_le_of_isometryEquiv_right e)

/-- Left-hand isometric invariance of `Metric.correspondenceEGHDist`. -/
theorem correspondenceEGHDist_congr_left_of_isometryEquiv {X X' Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace X'] [PseudoMetricSpace Y] (e : X ≃ᵢ X') :
    Metric.correspondenceEGHDist X Y = Metric.correspondenceEGHDist X' Y := by
  rw [Metric.correspondenceEGHDist_comm, correspondenceEGHDist_congr_right_of_isometryEquiv e,
    Metric.correspondenceEGHDist_comm]

end SubspaceAndClosure

/-! ### Section 2.3: Elementary Diameter and Scaling Properties of GH Distance -/

section SimpleProperties

private lemma isCorrespondence_univ_of_nonempty {X Y : Type*} [Nonempty X] [Nonempty Y] :
    Metric.IsCorrespondence (Set.univ : Set (X × Y)) :=
  let ⟨x₀⟩ := ‹Nonempty X›; let ⟨y₀⟩ := ‹Nonempty Y›
  Metric.isCorrespondence_iff.mpr ⟨fun _ ↦ ⟨y₀, trivial⟩, fun _ ↦ ⟨x₀, trivial⟩⟩

private lemma edistortion_eq_ediam_of_subsingleton_left {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [Subsingleton X]
    {R : Set (X × Y)} (hR : Metric.IsCorrespondence R) :
    Metric.edistortion R = Metric.ediam (Set.univ : Set Y) := by
  refine le_antisymm (Metric.edistortion_le_iff.mpr fun p _ q _ ↦ ?_)
    (Metric.ediam_le fun y₁ _ y₂ _ ↦ ?_)
  · rw [Subsingleton.elim p.1 q.1, dist_self, edist_dist, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg dist_nonneg, ← edist_dist]
    exact Metric.edist_le_ediam_of_mem trivial trivial
  · obtain ⟨x₁, hx₁⟩ := hR.exists_left y₁; obtain ⟨x₂, hx₂⟩ := hR.exists_left y₂
    simpa only [Subsingleton.elim x₁ x₂, dist_self, edist_dist, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg dist_nonneg] using
      Metric.edist_dist_le_edistortion (p := (x₁, y₁)) (q := (x₂, y₂)) hx₁ hx₂

/-- If $X$ is a nonempty single-point pseudometric space and $Y$ is nonempty, then the extended
correspondence Gromov–Hausdorff distance between $X$ and $Y$ equals
$\frac{1}{2}\mathrm{ediam}(Y)$. -/
theorem correspondenceEGHDist_of_subsingleton_left {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [Nonempty X] [Subsingleton X] [Nonempty Y] :
    Metric.correspondenceEGHDist X Y = Metric.ediam (Set.univ : Set Y) / 2 := by
  rw [Metric.correspondenceEGHDist_def]; congr 1
  exact le_antisymm
    (iInf₂_le_of_le Set.univ isCorrespondence_univ_of_nonempty
      (edistortion_eq_ediam_of_subsingleton_left isCorrespondence_univ_of_nonempty).le)
    (le_iInf₂ fun _ hR ↦ (edistortion_eq_ediam_of_subsingleton_left hR).ge)

/-- If $Y$ is a nonempty single-point pseudometric space and $X$ is nonempty, then the extended
correspondence Gromov–Hausdorff distance between $X$ and $Y$ equals
$\frac{1}{2}\mathrm{ediam}(X)$. -/
theorem correspondenceEGHDist_of_subsingleton_right {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [Nonempty X] [Nonempty Y] [Subsingleton Y] :
    Metric.correspondenceEGHDist X Y = Metric.ediam (Set.univ : Set X) / 2 := by
  rw [Metric.correspondenceEGHDist_comm, correspondenceEGHDist_of_subsingleton_left]

/-- If $X$ is a single-point metric space and $Y$ is a nonempty compact metric space, then
$\mathrm{d}_{\mathrm{GH}}(X, Y) = \frac{1}{2}\mathrm{diam}(Y)$. -/
theorem ghDist_of_subsingleton_left {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [Subsingleton X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    GromovHausdorff.ghDist X Y = Metric.diam (Set.univ : Set Y) / 2 := by
  rw [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist,
    correspondenceEGHDist_of_subsingleton_left, ENNReal.toReal_div, ENNReal.toReal_ofNat,
    Metric.diam]

/-- If $Y$ is a single-point metric space and $X$ is a nonempty compact metric space, then
$\mathrm{d}_{\mathrm{GH}}(X, Y) = \frac{1}{2}\mathrm{diam}(X)$. -/
theorem ghDist_of_subsingleton_right {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [Subsingleton Y] :
    GromovHausdorff.ghDist X Y = Metric.diam (Set.univ : Set X) / 2 := by
  rw [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist,
    correspondenceEGHDist_of_subsingleton_right, ENNReal.toReal_div, ENNReal.toReal_ofNat,
    Metric.diam]

private lemma ediam_univ_le_add_edistortion {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {R : Set (X × Y)}
    (hR : Metric.IsCorrespondence R) :
    Metric.ediam (Set.univ : Set Y) ≤ Metric.ediam (Set.univ : Set X) + Metric.edistortion R := by
  refine Metric.ediam_le fun y₁ _ y₂ _ ↦ ?_
  obtain ⟨x₁, hx₁⟩ := hR.exists_left y₁; obtain ⟨x₂, hx₂⟩ := hR.exists_left y₂
  have hle : dist y₁ y₂ ≤ dist x₁ x₂ + |dist x₁ x₂ - dist y₁ y₂| := by
    linarith [le_abs_self (dist y₁ y₂ - dist x₁ x₂), abs_sub_comm (dist x₁ x₂) (dist y₁ y₂)]
  refine (edist_dist y₁ y₂ ▸ ENNReal.ofReal_le_ofReal hle).trans ?_
  rw [ENNReal.ofReal_add dist_nonneg (abs_nonneg _), ← edist_dist x₁ x₂, ← Real.dist_eq,
    ← edist_dist]
  exact add_le_add (Metric.edist_le_ediam_of_mem trivial trivial)
    (Metric.edist_dist_le_edistortion (p := (x₁, y₁)) (q := (x₂, y₂)) hx₁ hx₂)

/-- For any two nonempty pseudometric spaces $X$ and $Y$, the extended correspondence
Gromov–Hausdorff distance is at most $\frac{1}{2}\max\{\mathrm{ediam}(X), \mathrm{ediam}(Y)\}$. -/
theorem correspondenceEGHDist_le_half_max_ediam {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [Nonempty X] [Nonempty Y] :
    Metric.correspondenceEGHDist X Y ≤
      max (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) / 2 := by
  rw [Metric.correspondenceEGHDist_def]; gcongr
  refine iInf₂_le_of_le Set.univ isCorrespondence_univ_of_nonempty
    (Metric.edistortion_le_iff.mpr fun p _ q _ ↦ ?_)
  have habs : |dist p.1 q.1 - dist p.2 q.2| ≤ max (dist p.1 q.1) (dist p.2 q.2) :=
    abs_sub_le_iff.mpr
      ⟨by linarith [dist_nonneg (x := p.2) (y := q.2), le_max_left (dist p.1 q.1) (dist p.2 q.2)],
       by linarith [dist_nonneg (x := p.1) (y := q.1), le_max_right (dist p.1 q.1) (dist p.2 q.2)]⟩
  calc edist (dist p.1 q.1) (dist p.2 q.2)
      = ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2| := by rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (max (dist p.1 q.1) (dist p.2 q.2)) := ENNReal.ofReal_le_ofReal habs
    _ = max (edist p.1 q.1) (edist p.2 q.2) := by
        rw [edist_dist, edist_dist]; exact Monotone.map_max fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
    _ ≤ max (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) :=
      max_le_max (Metric.edist_le_ediam_of_mem trivial trivial)
        (Metric.edist_le_ediam_of_mem trivial trivial)

/-- For any two nonempty bounded pseudometric spaces $X$ and $Y$, their extended correspondence
Gromov–Hausdorff distance is finite. -/
theorem correspondenceEGHDist_ne_top_of_boundedSpace {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [BoundedSpace X] [BoundedSpace Y]
    [Nonempty X] [Nonempty Y] : Metric.correspondenceEGHDist X Y ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.div_ne_top (max_lt_iff.mpr ⟨BoundedSpace.bounded_univ.ediam_ne_top.lt_top,
      BoundedSpace.bounded_univ.ediam_ne_top.lt_top⟩).ne two_ne_zero)
    correspondenceEGHDist_le_half_max_ediam

/-- Maximum-diameter upper bound for the Gromov–Hausdorff distance between nonempty compact metric
spaces: $\mathrm{d}_{\mathrm{GH}}(X, Y) \le
\frac{1}{2}\max\{\mathrm{diam}(X), \mathrm{diam}(Y)\}$. -/
theorem ghDist_le_half_max_diam {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    GromovHausdorff.ghDist X Y ≤
      max (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y)) / 2 := by
  have hX : Metric.ediam (Set.univ : Set X) ≠ ⊤ := isCompact_univ.isBounded.ediam_ne_top
  have hY : Metric.ediam (Set.univ : Set Y) ≠ ⊤ := isCompact_univ.isBounded.ediam_ne_top
  have hfin : max (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) / 2 ≠ ⊤ :=
    ENNReal.div_ne_top (max_lt_iff.mpr ⟨hX.lt_top, hY.lt_top⟩).ne two_ne_zero
  rw [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist]
  refine (ENNReal.toReal_mono hfin correspondenceEGHDist_le_half_max_ediam).trans_eq ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_max hX hY, ENNReal.toReal_ofNat, Metric.diam, Metric.diam]

private lemma edist_ofReal_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    edist (ENNReal.ofReal a) (ENNReal.ofReal b) = ENNReal.ofReal |a - b| := by
  rw [ENNReal.edist_eq_max, ← ENNReal.ofReal_sub a hb, ← ENNReal.ofReal_sub b ha]
  rcases le_total a b with h | h
  · simp [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
  · simp [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]

/-- Real diameter difference lower bound for `Metric.correspondenceEGHDist` on nonempty bounded
pseudometric spaces:
$\frac{1}{2}|\mathrm{diam}(X) - \mathrm{diam}(Y)| \le
(\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, Y)).\mathrm{toReal}$. -/
theorem half_abs_diam_sub_le_toReal_correspondenceEGHDist {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [BoundedSpace X] [BoundedSpace Y]
    [Nonempty X] [Nonempty Y] :
    |Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)| / 2 ≤
      (Metric.correspondenceEGHDist X Y).toReal := by
  have hX : Metric.ediam (Set.univ : Set X) ≠ ⊤ := BoundedSpace.bounded_univ.ediam_ne_top
  have hY : Metric.ediam (Set.univ : Set Y) ≠ ⊤ := BoundedSpace.bounded_univ.ediam_ne_top
  have hfin : Metric.correspondenceEGHDist X Y ≠ ⊤ := correspondenceEGHDist_ne_top_of_boundedSpace
  have hed : edist (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) / 2 ≤
      Metric.correspondenceEGHDist X Y := by
    rw [Metric.correspondenceEGHDist_def]; gcongr
    refine le_iInf₂ fun R hR ↦ (ENNReal.edist_le_iff_le_add_right _ _ _).mpr
      ⟨Metric.edistortion_inv R ▸ ediam_univ_le_add_edistortion hR.inv,
        ediam_univ_le_add_edistortion hR⟩
  have heq : edist (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) =
      ENNReal.ofReal |Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)| := by
    rw [← ENNReal.ofReal_toReal hX, ← ENNReal.ofReal_toReal hY, ← Metric.diam, ← Metric.diam,
      edist_ofReal_eq Metric.diam_nonneg Metric.diam_nonneg]
  rw [heq, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos zero_lt_two] at hed
  simpa only [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) zero_le_two)] using
    ENNReal.toReal_mono hfin hed

/-- Diameter difference lower bound for `Metric.correspondenceEGHDist`: if $X$ and $Y$ are nonempty
pseudometric spaces with $\mathrm{ediam}(X) \ne \top$, then
$\frac{1}{2}\mathrm{edist}(\mathrm{ediam}(X), \mathrm{ediam}(Y)) \le
\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, Y)$. -/
theorem half_edist_ediam_le_correspondenceEGHDist {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [Nonempty X] [Nonempty Y]
    (hX : Metric.ediam (Set.univ : Set X) ≠ ⊤) :
    edist (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) / 2 ≤
      Metric.correspondenceEGHDist X Y := by
  by_cases hY : Metric.ediam (Set.univ : Set Y) = ⊤
  · have htop : (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R),
        Metric.edistortion R) = ⊤ :=
      iInf_eq_top.mpr fun R ↦ iInf_eq_top.mpr fun hR ↦ by
      by_contra hR_ne
      exact ENNReal.add_ne_top.mpr ⟨hX, hR_ne⟩ (top_unique (hY ▸ ediam_univ_le_add_edistortion hR))
    rw [Metric.correspondenceEGHDist_def, htop, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]
    exact le_top
  · let _ : BoundedSpace X := ⟨Metric.isBounded_iff_ediam_ne_top.mpr hX⟩
    let _ : BoundedSpace Y := ⟨Metric.isBounded_iff_ediam_ne_top.mpr hY⟩
    have hfin : Metric.correspondenceEGHDist X Y ≠ ⊤ := correspondenceEGHDist_ne_top_of_boundedSpace
    have heq : edist (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) / 2 =
        ENNReal.ofReal (|Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)| / 2) := by
      rw [← ENNReal.ofReal_toReal hX, ← ENNReal.ofReal_toReal hY, ← Metric.diam, ← Metric.diam,
        edist_ofReal_eq Metric.diam_nonneg Metric.diam_nonneg,
        ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [heq, ← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal half_abs_diam_sub_le_toReal_correspondenceEGHDist

/-- Diameter difference lower bound for the Gromov–Hausdorff distance between nonempty compact
metric spaces: $\frac{1}{2}|\mathrm{diam}(X) - \mathrm{diam}(Y)| \le
\mathrm{d}_{\mathrm{GH}}(X, Y)$. -/
theorem half_abs_diam_sub_le_ghDist {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    |Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)| / 2 ≤
      GromovHausdorff.ghDist X Y := by
  let _ : BoundedSpace X := Bornology.isBounded_univ.mp isCompact_univ.isBounded
  let _ : BoundedSpace Y := Bornology.isBounded_univ.mp isCompact_univ.isBounded
  rw [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist]
  exact half_abs_diam_sub_le_toReal_correspondenceEGHDist

private lemma isCorrespondence_withScaledDistProdEquiv_iff {s : ℝ} {X Y : Type*}
    {R : Set (X × Y)} :
    Metric.IsCorrespondence (GromovHausdorff.withScaledDistProdEquiv s X Y '' R) ↔
      Metric.IsCorrespondence R := by
  rw [Metric.isCorrespondence_iff, Metric.isCorrespondence_iff]
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun ⟨hL, hR⟩ ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩⟩
  · obtain ⟨_, ⟨⟨x₀, y₀⟩, hmem, heq⟩⟩ := hL (Metric.toWithScaledDist x)
    exact ⟨y₀, Metric.toWithScaledDist_inj.mp (Prod.mk.inj heq).1 ▸ hmem⟩
  · obtain ⟨_, ⟨⟨x₀, y₀⟩, hmem, heq⟩⟩ := hR (Metric.toWithScaledDist y)
    exact ⟨x₀, Metric.toWithScaledDist_inj.mp (Prod.mk.inj heq).2 ▸ hmem⟩
  · obtain ⟨y₀, hmem⟩ := hL (Metric.ofWithScaledDist x)
    exact ⟨Metric.toWithScaledDist y₀, ⟨(Metric.ofWithScaledDist x, y₀), hmem, by simp⟩⟩
  · obtain ⟨x₀, hmem⟩ := hR (Metric.ofWithScaledDist y)
    exact ⟨Metric.toWithScaledDist x₀, ⟨(x₀, Metric.ofWithScaledDist y), hmem, by simp⟩⟩

private lemma edistortion_withScaledDistProdEquiv (s : ℝ) [Fact (0 < s)]
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (R : Set (X × Y)) :
    Metric.edistortion (GromovHausdorff.withScaledDistProdEquiv s X Y '' R) =
      ENNReal.ofReal s * Metric.edistortion R := by
  have hs : 0 < s := Fact.out
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hmul_edist : ∀ a b : ℝ, edist (s * a) (s * b) = ENNReal.ofReal s * edist a b := fun a b ↦ by
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg hs.le, ENNReal.ofReal_mul hs.le]
  refine le_antisymm ?_ ?_
  · rw [Metric.edistortion_le_iff]; rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    simp only [GromovHausdorff.withScaledDistProdEquiv_apply, Metric.dist_withScaledDist,
      Metric.ofWithScaledDist_toWithScaledDist, hmul_edist]
    gcongr; exact Metric.edist_dist_le_edistortion hp hq
  · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl ENNReal.ofReal_ne_top),
      Metric.edistortion_le_iff]
    intro p hp q hq
    rw [ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
      ← hmul_edist]
    exact Metric.edist_dist_le_edistortion
      (p := GromovHausdorff.withScaledDistProdEquiv s X Y p)
      (q := GromovHausdorff.withScaledDistProdEquiv s X Y q) ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩

/-- Metric-rescaling homogeneity of `Metric.correspondenceEGHDist`: for any pseudometric spaces $X$
and $Y$ and any positive scale factor $s > 0$, rescaling both metrics by $s$ multiplies their
extended correspondence Gromov–Hausdorff distance by `ENNReal.ofReal s`. -/
theorem correspondenceEGHDist_withScaledDist (s : ℝ) [Fact (0 < s)]
    (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Metric.correspondenceEGHDist (Metric.WithScaledDist s X) (Metric.WithScaledDist s Y) =
      ENNReal.ofReal s * Metric.correspondenceEGHDist X Y := by
  have hs : 0 < s := Fact.out
  set c : ℝ≥0∞ := ENNReal.ofReal s
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  set iL := ⨅ (R' : Set (Metric.WithScaledDist s X × Metric.WithScaledDist s Y))
    (_ : Metric.IsCorrespondence R'), Metric.edistortion R'
  set iR := ⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R
  rw [Metric.correspondenceEGHDist_def, Metric.correspondenceEGHDist_def,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc, mul_comm c 2⁻¹, mul_assoc]
  congr 1; change iL = c * iR; refine le_antisymm ?_ ?_
  · have hinv : c⁻¹ * iL ≤ iR := le_iInf₂ fun R hR ↦ by
      calc c⁻¹ * iL
        _ ≤ c⁻¹ * Metric.edistortion (GromovHausdorff.withScaledDistProdEquiv s X Y '' R) := by
            gcongr; exact iInf₂_le _ (isCorrespondence_withScaledDistProdEquiv_iff.mpr hR)
        _ = Metric.edistortion R := by
            rw [edistortion_withScaledDistProdEquiv, ← mul_assoc,
              ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
    calc iL = c * (c⁻¹ * iL) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ c * iR := by gcongr
  · refine le_iInf₂ fun R' hR' ↦ ?_
    let R : Set (X × Y) := (GromovHausdorff.withScaledDistProdEquiv s X Y).symm '' R'
    have hRR' : GromovHausdorff.withScaledDistProdEquiv s X Y '' R = R' := by ext p; simp [R]
    have hR : Metric.IsCorrespondence R :=
      isCorrespondence_withScaledDistProdEquiv_iff (s := s).mp (hRR'.symm ▸ hR')
    calc c * iR ≤ c * Metric.edistortion R := by gcongr; exact iInf₂_le R hR
      _ = Metric.edistortion R' := by rw [← edistortion_withScaledDistProdEquiv, hRR']

/-- Metric-rescaling homogeneity of `GromovHausdorff.ghDist`: for nonempty compact metric spaces
$X, Y$ and $s > 0$, $d_{\mathrm{GH}}(X_s, Y_s) = s \, d_{\mathrm{GH}}(X, Y)$. -/
theorem ghDist_withScaledDist (s : ℝ) [Fact (0 < s)] (X Y : Type*)
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    GromovHausdorff.ghDist (Metric.WithScaledDist s X) (Metric.WithScaledDist s Y) =
      s * GromovHausdorff.ghDist X Y :=
  GromovHausdorff.ghDist_withScaledDist s X Y

end SimpleProperties

end Papers.arxiv_2101_05762

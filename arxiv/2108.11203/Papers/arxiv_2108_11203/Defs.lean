module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, T. D. Narang, "Metrically
   Round and Sleek Metric Spaces", arXiv:2108.11203, https://arxiv.org/abs/2108.11203, DOI:
   https://doi.org/10.1007/s41478-022-00459-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Round and Sleek Metric Spaces: Definitions, Characterizations, and Bounded Metrics

Foundational definitions, variational and accumulation-point characterizations, subspace
invariance, topological obstructions, and canonical equivalent bounded metrics for round and sleek
metric spaces, formalizing Sections 1 and 2 of Jitender Singh and T. D. Narang, *Metrically Round
and Sleek Metric Spaces* (`article2021.tex`, `arXiv:2108.11203v1`).

A metric space $(X, d)$ is *round* (`Metric.IsRound`) if $\overline{B_d(x, r)} = B_d[x, r]$ for
every $x \in X$ and $r > 0$, and *sleek* (`Metric.IsSleek`) if $B_d^\circ[x, r] = B_d(x, r)$ for
every $x \in X$ and $r > 0$. A topological space is *metrically round*
(`TopologicalSpace.IsMetricallyRound`) or *metrically sleek* (`TopologicalSpace.IsMetricallySleek`)
if its topology is induced by a round or sleek metric, respectively.

## Main declarations

- **Core predicates, equivalences, and standard instances**:
  - `Metric.IsRound`, `Metric.isRound_iff`, `Metric.closure_ball_eq_of_isRound`,
    `Metric.mem_closure_ball_of_isRound`, `Metric.isRound_iff_forall_ne_mem_closure_ball`:
    round metric spaces and boundary-point closure characterization.
  - `Metric.IsSleek`, `Metric.isSleek_iff`, `Metric.interior_closedBall_eq_of_isSleek`:
    sleek metric spaces.
  - `Metric.instIsRoundOfSubsingleton`, `Metric.instIsSleekOfSubsingleton`,
    `Metric.instIsRoundOfNormedSpace`, `Metric.instIsSleekOfNormedSpace`: subsingleton and real
    normed vector space instances.
  - `IsometryEquiv.isRound_iff`, `IsometryEquiv.isSleek_iff`: invariance under isometric
    equivalences.
  - `TopologicalSpace.IsMetricallyRound`, `TopologicalSpace.IsMetricallySleek`,
    `TopologicalSpace.isMetricallyRound_def`, `TopologicalSpace.isMetricallySleek_def`,
    `Metric.IsRound.isMetricallyRound`, `Metric.IsSleek.isMetricallySleek`,
    `TopologicalSpace.IsMetricallyRound.metrizableSpace`,
    `TopologicalSpace.IsMetricallySleek.metrizableSpace`,
    `Homeomorph.isMetricallyRound_iff`, `Homeomorph.isMetricallySleek_iff`: metrically round and
    metrically sleek topological spaces, metrizability, and homeomorphism invariance.
- **Open and dense subspaces**:
  - `IsOpen.isRound`, `Dense.isRound`, `IsOpen.isSleek`, `Dense.isSleek`: preservation of metric
    roundness and metric sleekness on open and dense subsets.
- **Variational characterizations, accumulation-point criteria, and obstructions**:
  - `Metric.not_isRound_iff_exists_isOpen_isMinOn`: characterization of non-round metrics via
    attainment of a minimum of $d(x, \cdot)$ on an open set $U$ for $x \in X \setminus U$.
  - `Metric.not_isRound_of_isOpen_singleton`, `TopologicalSpace.not_isMetricallyRound_of_isolated`,
    `Metric.not_isRound_of_union_isClosed_isCompact`,
    `TopologicalSpace.not_isMetricallyRound_of_union_isClosed_isCompact`: isolated-point and
    compact-clopen-summand obstructions to roundness.
  - `Metric.isSleek_iff_accPt_compl_closedBall`,
    `Metric.isSleek_iff_forall_ne_accPt_compl_closedBall`,
    `Metric.IsSleek.exists_seq_tendsto_and_dist_gt`: characterization of sleek metrics via
    accumulation points of complements of closed balls and strictly farther approximating sequences.
  - `Metric.not_isSleek_iff_exists_isOpen_isMaxOn`: characterization of non-sleek metrics on
    nontrivial spaces via attainment of a maximum of $d(x, \cdot)$ on an open neighborhood of $x$.
  - `Metric.IsSleek.accPt_univ`, `Metric.IsSleek.exists_seq_ne_tendsto`,
    `Metric.not_isSleek_of_isOpen_singleton`, `TopologicalSpace.not_isMetricallySleek_of_isolated`,
    `Metric.not_isSleek_of_compactSpace`, `TopologicalSpace.not_isMetricallySleek_of_compactSpace`:
    absence of isolated points and non-compactness of nontrivial sleek spaces.
  - `Metric.isSleek_iUnion_of_pairwise_union`: sleekness of an arbitrary union of subspaces whose
    pairwise unions are sleek.
- **Canonical equivalent bounded metrics**:
  - `Metric.boundedShrinkDist`, `Metric.boundedShrinkMetricSpace`,
    `Metric.boundedShrinkDist_lt_iff`, `Metric.boundedShrinkDist_le_iff`,
    `Metric.boundedShrinkDist_lt_iff_of_lt_one`, `Metric.boundedShrinkDist_le_iff_of_lt_one`,
    `Metric.boundedShrinkDist_triangle`, `Metric.isBounded_univ_boundedShrinkMetricSpace`,
    `Metric.diam_univ_boundedShrinkMetricSpace_le_one`,
    `Metric.isIsometricVAdd_boundedShrinkMetricSpace`: the equivalent bounded metric
    $d'(x, y) = d(x, y) / (1 + d(x, y))$ of diameter at most $1$.
  - `Metric.truncDist`, `Metric.truncDist_triangle`, `Metric.truncMetricSpace`,
    `Metric.isBounded_univ_truncMetricSpace`, `Metric.isIsometricVAdd_truncMetricSpace`,
    `Metric.not_isRound_truncMetricSpace`, `Metric.not_isSleek_truncMetricSpace`,
    `Metric.exists_equiv_bounded_not_isRound`, `Metric.exists_equiv_bounded_not_isSleek`:
    the truncated metric $d'(x, y) = \min(d(x, y), r)$ and existence of equivalent bounded
    non-round and non-sleek metrics on any nontrivial metric space.

## Source correspondence

- Section 1, Property A (`\label{P1}`), Property B (`\label{P2}`), and lines 88–100:
  `Metric.IsRound`, `Metric.IsSleek`, `TopologicalSpace.IsMetricallyRound`,
  `TopologicalSpace.IsMetricallySleek`, `Metric.instIsRoundOfNormedSpace`,
  `Metric.instIsSleekOfNormedSpace`.
- Section 1, line 124 and Section 2, line 257 (open and dense subspaces):
  `IsOpen.isRound`, `Dense.isRound`, `IsOpen.isSleek`, `Dense.isSleek`.
- Section 1, Theorem A (`\label{Na1}`, lines 126–128):
  `Metric.not_isRound_of_union_isClosed_isCompact`,
  `TopologicalSpace.not_isMetricallyRound_of_union_isClosed_isCompact`.
- Section 1, Theorem C (`\label{Na3}`, lines 132–134):
  `Metric.exists_equiv_bounded_not_isRound`.
- Section 2, Theorem 1 (`\label{t1}`, lines 202–209) and Corollary 2 (lines 210–215):
  `Metric.not_isRound_iff_exists_isOpen_isMinOn`, `Metric.not_isRound_of_isOpen_singleton`,
  `TopologicalSpace.not_isMetricallyRound_of_isolated`.
- Section 2, Theorem E (`\label{thA}`, lines 230–232):
  `Metric.isSleek_iff_accPt_compl_closedBall`,
  `Metric.isSleek_iff_forall_ne_accPt_compl_closedBall`,
  `Metric.IsSleek.exists_seq_tendsto_and_dist_gt`.
- Section 2, Theorem 4 (`\label{th4}`, lines 234–244) and Corollary 5(a), (b) (`\label{th0}`,
  `\label{th1}`, lines 245–255):
  `Metric.not_isSleek_iff_exists_isOpen_isMaxOn`, `Metric.not_isSleek_of_isOpen_singleton`,
  `TopologicalSpace.not_isMetricallySleek_of_isolated`, `Metric.not_isSleek_of_compactSpace`,
  `TopologicalSpace.not_isMetricallySleek_of_compactSpace`, `Metric.IsSleek.accPt_univ`,
  `Metric.IsSleek.exists_seq_ne_tendsto`.
- Section 2, Theorem 7 (`\label{th2.6}`, lines 268–273):
  `Metric.isSleek_iUnion_of_pairwise_union`.
- Section 2, Corollary 9 (`\label{c1}`, lines 286, 292–296) and Theorem 10 (`\label{th6}`,
  lines 298–305):
  `Metric.boundedShrinkDist`, `Metric.boundedShrinkMetricSpace`, `Metric.truncDist`,
  `Metric.truncMetricSpace`, `Metric.not_isRound_truncMetricSpace`,
  `Metric.not_isSleek_truncMetricSpace`, `Metric.exists_equiv_bounded_not_isSleek`.

## Formalization notes

Note that Section 1 (line 97) adopts the standing convention that $X$ has at least two
points; results depending on this standing assumption include `[Nontrivial X]` explicitly, while
definitions and characterizations that remain valid on empty and singleton spaces are stated
without cardinality restrictions.
-/

@[expose] public section

open Set Filter Metric
open _root_.TopologicalSpace (MetrizableSpace)
open scoped Topology Uniformity ENNReal

namespace Papers.arxiv_2108_11203

/-! ### Core Round and Sleek Predicates -/

namespace Metric

/-- A metric space is *round* if the closure of every open ball of positive radius equals the
corresponding closed ball. -/
class IsRound (X : Type*) [MetricSpace X] : Prop where
  /-- The closure of any open ball of positive radius is the closed ball of the same center and
  radius. -/
  closure_ball_eq_closedBall :
    ∀ (x : X) {r : ℝ}, 0 < r → closure (ball x r) = closedBall x r

/-- A metric space is *sleek* if the interior of every closed ball of positive radius equals the
corresponding open ball. -/
class IsSleek (X : Type*) [MetricSpace X] : Prop where
  /-- The interior of any closed ball of positive radius is the open ball of the same center and
  radius. -/
  interior_closedBall_eq_ball :
    ∀ (x : X) {r : ℝ}, 0 < r → interior (closedBall x r) = ball x r

section BasicAPI

variable {X : Type*} [MetricSpace X]

/-- Explicit ball-closure characterization of `Metric.IsRound`. -/
@[grind =]
theorem isRound_iff :
    IsRound X ↔ ∀ (x : X) {r : ℝ}, 0 < r → closure (ball x r) = closedBall x r :=
  ⟨fun h ↦ h.closure_ball_eq_closedBall, fun h ↦ ⟨h⟩⟩

/-- In a round metric space, the closure of an open ball of positive radius is the corresponding
closed ball. -/
theorem closure_ball_eq_of_isRound [IsRound X] (x : X) {r : ℝ} (hr : 0 < r) :
    closure (ball x r) = closedBall x r := IsRound.closure_ball_eq_closedBall x hr

/-- In a round metric space, any point `y` within distance `r > 0` of `x` belongs to the closure of
the open ball `Metric.ball x r`. -/
theorem mem_closure_ball_of_isRound [IsRound X] {x y : X} {r : ℝ} (hxy : dist x y ≤ r)
    (hr : 0 < r) : y ∈ closure (ball x r) := by
  rwa [closure_ball_eq_of_isRound x hr, mem_closedBall']

/-- A metric space is round if and only if for every pair of distinct points `x ≠ y`, `y` lies in
the closure of the open ball centered at `x` of radius `dist x y`. -/
theorem isRound_iff_forall_ne_mem_closure_ball :
    IsRound X ↔ ∀ ⦃x y : X⦄, x ≠ y → y ∈ closure (ball x (dist x y)) := by
  rw [isRound_iff]
  refine ⟨fun h x y hxy ↦ by rw [h x (dist_pos.mpr hxy), mem_closedBall'],
    fun h x r hr ↦ Subset.antisymm closure_ball_subset_closedBall fun y hy ↦ ?_⟩
  rcases (mem_closedBall'.mp hy).lt_or_eq with hlt | rfl
  · exact subset_closure (mem_ball'.mpr hlt)
  · exact h (dist_pos.mp hr)

/-- Explicit closed-ball interior characterization of `Metric.IsSleek`. -/
@[grind =] theorem isSleek_iff :
    IsSleek X ↔ ∀ (x : X) {r : ℝ}, 0 < r → interior (closedBall x r) = ball x r :=
  ⟨fun h ↦ h.interior_closedBall_eq_ball, fun h ↦ ⟨h⟩⟩

/-- In a sleek metric space, the interior of a closed ball of positive radius is the corresponding
open ball. -/
theorem interior_closedBall_eq_of_isSleek [IsSleek X] (x : X) {r : ℝ} (hr : 0 < r) :
    interior (closedBall x r) = ball x r := IsSleek.interior_closedBall_eq_ball x hr

/-- Every subsingleton metric space is round. -/
instance instIsRoundOfSubsingleton [Subsingleton X] : IsRound X where
  closure_ball_eq_closedBall := fun x {r} hr ↦ by
    have hball : ball x r = univ :=
      eq_univ_of_forall fun y ↦ by rw [mem_ball, Subsingleton.elim y x, dist_self]; exact hr
    have hcball : closedBall x r = univ := eq_univ_of_forall fun y ↦ by
      rw [mem_closedBall, Subsingleton.elim y x, dist_self]; exact hr.le
    rw [hball, hcball, closure_univ]

/-- Every subsingleton metric space is sleek. -/
instance instIsSleekOfSubsingleton [Subsingleton X] : IsSleek X where
  interior_closedBall_eq_ball := fun x {r} hr ↦ by
    have hball : ball x r = univ :=
      eq_univ_of_forall fun y ↦ by rw [mem_ball, Subsingleton.elim y x, dist_self]; exact hr
    have hcball : closedBall x r = univ := eq_univ_of_forall fun y ↦ by
      rw [mem_closedBall, Subsingleton.elim y x, dist_self]; exact hr.le
    rw [hball, hcball, interior_univ]

end BasicAPI

section NormedInstances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every real normed vector space is a round metric space with respect to its norm metric. -/
instance instIsRoundOfNormedSpace : IsRound E where
  closure_ball_eq_closedBall := fun x {r} hr ↦ closure_ball x (r := r) hr.ne'

/-- Every real normed vector space is a sleek metric space with respect to its norm metric. -/
instance instIsSleekOfNormedSpace : IsSleek E where
  interior_closedBall_eq_ball := fun x {r} hr ↦ interior_closedBall x (r := r) hr.ne'

end NormedInstances

end Metric

section IsometryEquiv

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

private lemma isRound_of_isometryEquiv (e : X ≃ᵢ Y) [Metric.IsRound X] : Metric.IsRound Y where
  closure_ball_eq_closedBall := fun y {r} hr ↦ by
    have hball : Metric.ball y r = e.toHomeomorph '' Metric.ball (e.symm y) r := by
      rw [e.coe_toHomeomorph, e.image_ball, e.apply_symm_apply]
    have hcball : Metric.closedBall y r = e.toHomeomorph '' Metric.closedBall (e.symm y) r := by
      rw [e.coe_toHomeomorph, e.image_closedBall, e.apply_symm_apply]
    rw [hball, hcball, ← e.toHomeomorph.image_closure,
      Metric.closure_ball_eq_of_isRound (e.symm y) hr]

private lemma isSleek_of_isometryEquiv (e : X ≃ᵢ Y) [Metric.IsSleek X] : Metric.IsSleek Y where
  interior_closedBall_eq_ball := fun y {r} hr ↦ by
    have hball : Metric.ball y r = e.toHomeomorph '' Metric.ball (e.symm y) r := by
      rw [e.coe_toHomeomorph, e.image_ball, e.apply_symm_apply]
    have hcball : Metric.closedBall y r = e.toHomeomorph '' Metric.closedBall (e.symm y) r := by
      rw [e.coe_toHomeomorph, e.image_closedBall, e.apply_symm_apply]
    rw [hball, hcball, ← e.toHomeomorph.image_interior,
      Metric.interior_closedBall_eq_of_isSleek (e.symm y) hr]

/-- Isometric equivalences preserve roundness of metric spaces. -/
theorem IsometryEquiv.isRound_iff (e : X ≃ᵢ Y) : Metric.IsRound X ↔ Metric.IsRound Y :=
  ⟨fun _ ↦ isRound_of_isometryEquiv e, fun _ ↦ isRound_of_isometryEquiv e.symm⟩

/-- Isometric equivalences preserve sleekness of metric spaces. -/
theorem IsometryEquiv.isSleek_iff (e : X ≃ᵢ Y) : Metric.IsSleek X ↔ Metric.IsSleek Y :=
  ⟨fun _ ↦ isSleek_of_isometryEquiv e, fun _ ↦ isSleek_of_isometryEquiv e.symm⟩

end IsometryEquiv

namespace TopologicalSpace

/-- A topological space is *metrically round* if its topology is induced by a round metric. -/
def IsMetricallyRound (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› ∧
    @Metric.IsRound X m

/-- A topological space is *metrically sleek* if its topology is induced by a sleek metric. -/
def IsMetricallySleek (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› ∧
    @Metric.IsSleek X m

section TopologicalAPI

variable {X : Type*} [TopologicalSpace X]

/-- Definitional characterization of `TopologicalSpace.IsMetricallyRound`. -/
theorem isMetricallyRound_def :
    IsMetricallyRound X ↔
      ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› ∧
        @Metric.IsRound X m := Iff.rfl

/-- Definitional characterization of `TopologicalSpace.IsMetricallySleek`. -/
theorem isMetricallySleek_def :
    IsMetricallySleek X ↔
      ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› ∧
        @Metric.IsSleek X m := Iff.rfl

/-- Every metrically round topological space is metrizable. -/
theorem IsMetricallyRound.metrizableSpace (h : IsMetricallyRound X) : MetrizableSpace X := by
  obtain ⟨m, hm, _⟩ := h; subst hm; let _ : MetricSpace X := m; infer_instance

/-- Every metrically sleek topological space is metrizable. -/
theorem IsMetricallySleek.metrizableSpace (h : IsMetricallySleek X) : MetrizableSpace X := by
  obtain ⟨m, hm, _⟩ := h; subst hm; let _ : MetricSpace X := m; infer_instance

end TopologicalAPI

end TopologicalSpace

section MetricToTopological

variable {X : Type*} [MetricSpace X]

/-- Every round metric space is metrically round in its metric topology. -/
theorem Metric.IsRound.isMetricallyRound [Metric.IsRound X] :
    TopologicalSpace.IsMetricallyRound X := ⟨‹MetricSpace X›, rfl, ‹Metric.IsRound X›⟩

/-- Every sleek metric space is metrically sleek in its metric topology. -/
theorem Metric.IsSleek.isMetricallySleek [Metric.IsSleek X] :
    TopologicalSpace.IsMetricallySleek X := ⟨‹MetricSpace X›, rfl, ‹Metric.IsSleek X›⟩

end MetricToTopological

section Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma isMetricallyRound_of_homeomorph (e : X ≃ₜ Y)
    (hY : TopologicalSpace.IsMetricallyRound Y) : TopologicalSpace.IsMetricallyRound X := by
  obtain ⟨mY, hmY, hRoundY⟩ := hY; subst hmY
  let _ : MetricSpace Y := mY
  let mX : MetricSpace X := e.isEmbedding.comapMetricSpace e
  let eIso : @IsometryEquiv X Y mX.toPseudoEMetricSpace mY.toPseudoEMetricSpace :=
    @IsometryEquiv.mk X Y mX.toPseudoEMetricSpace mY.toPseudoEMetricSpace e.toEquiv fun _ _ ↦ rfl
  exact ⟨mX, rfl, (@IsometryEquiv.isRound_iff X Y mX mY eIso).mpr hRoundY⟩

private lemma isMetricallySleek_of_homeomorph (e : X ≃ₜ Y)
    (hY : TopologicalSpace.IsMetricallySleek Y) : TopologicalSpace.IsMetricallySleek X := by
  obtain ⟨mY, hmY, hSleekY⟩ := hY; subst hmY
  let _ : MetricSpace Y := mY
  let mX : MetricSpace X := e.isEmbedding.comapMetricSpace e
  let eIso : @IsometryEquiv X Y mX.toPseudoEMetricSpace mY.toPseudoEMetricSpace :=
    @IsometryEquiv.mk X Y mX.toPseudoEMetricSpace mY.toPseudoEMetricSpace e.toEquiv fun _ _ ↦ rfl
  exact ⟨mX, rfl, (@IsometryEquiv.isSleek_iff X Y mX mY eIso).mpr hSleekY⟩

/-- Homeomorphisms preserve metric roundness of topological spaces. -/
theorem Homeomorph.isMetricallyRound_iff (e : X ≃ₜ Y) :
    TopologicalSpace.IsMetricallyRound X ↔ TopologicalSpace.IsMetricallyRound Y :=
  ⟨isMetricallyRound_of_homeomorph e.symm, isMetricallyRound_of_homeomorph e⟩

/-- Homeomorphisms preserve metric sleekness of topological spaces. -/
theorem Homeomorph.isMetricallySleek_iff (e : X ≃ₜ Y) :
    TopologicalSpace.IsMetricallySleek X ↔ TopologicalSpace.IsMetricallySleek Y :=
  ⟨isMetricallySleek_of_homeomorph e.symm, isMetricallySleek_of_homeomorph e⟩

end Homeomorph

/-! ### Open and Dense Subspaces -/

section Subspaces

variable {X : Type*} [MetricSpace X]

/-- Any open subset of a round metric space is a round metric space in the induced metric. -/
theorem IsOpen.isRound [Metric.IsRound X] {s : Set X} (hs : IsOpen s) : Metric.IsRound s := by
  rw [Metric.isRound_iff_forall_ne_mem_closure_ball]
  intro x y hxy
  have hxy' : (x : X) ≠ y := Subtype.coe_ne_coe.mpr hxy
  have hy_cl : (y : X) ∈ closure (Metric.ball (x : X) (dist (x : X) y)) :=
    Metric.isRound_iff_forall_ne_mem_closure_ball.mp ‹Metric.IsRound X› hxy'
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.mp hs y y.2
  obtain ⟨w, hwb, hwy⟩ := Metric.mem_closure_iff.mp hy_cl (min ε δ) (lt_min hε hδ)
  refine ⟨⟨w, hδs (Metric.mem_ball'.mpr (hwy.trans_le (min_le_right ε δ)))⟩, hwb, ?_⟩
  exact hwy.trans_le (min_le_left ε δ)

/-- Any dense subset of a round metric space is a round metric space in the induced metric. -/
theorem Dense.isRound [Metric.IsRound X] {s : Set X} (hs : Dense s) : Metric.IsRound s := by
  rw [Metric.isRound_iff_forall_ne_mem_closure_ball]
  intro x y hxy
  have hxy' : (x : X) ≠ y := Subtype.coe_ne_coe.mpr hxy
  have hy_cl : (y : X) ∈ closure (Metric.ball (x : X) (dist (x : X) y)) :=
    Metric.isRound_iff_forall_ne_mem_closure_ball.mp ‹Metric.IsRound X› hxy'
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hne : (Metric.ball (y : X) ε ∩ Metric.ball (x : X) (dist (x : X) y)).Nonempty :=
    _root_.mem_closure_iff.mp hy_cl _ Metric.isOpen_ball (Metric.mem_ball_self hε)
  obtain ⟨w, hws, hwy, hwx⟩ :=
    hs.exists_mem_open (Metric.isOpen_ball.inter Metric.isOpen_ball) hne
  exact ⟨⟨w, hws⟩, hwx, Metric.mem_ball'.mp hwy⟩

/-- Any open subset of a sleek metric space is a sleek metric space in the induced metric. -/
theorem IsOpen.isSleek [Metric.IsSleek X] {s : Set X} (hs : IsOpen s) : Metric.IsSleek s := by
  refine ⟨fun x {r} hr ↦ Subset.antisymm (fun y hy ↦ ?_) Metric.ball_subset_interior_closedBall⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.mp hs y y.2
  have hy_int : (y : X) ∈ interior (Metric.closedBall (x : X) r) := by
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (y : X) (lt_min hε hδ)) fun w hw ↦ ?_
    have hws : w ∈ s :=
      hδs (Metric.mem_ball.mpr ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _)))
    have hw_sub : (⟨w, hws⟩ : s) ∈ Metric.ball y ε :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hw).trans_le (min_le_left _ _))
    exact hsub hw_sub
  rwa [Metric.interior_closedBall_eq_of_isSleek (x : X) hr] at hy_int

/-- Any dense subset of a sleek metric space is a sleek metric space in the induced metric. -/
theorem Dense.isSleek [Metric.IsSleek X] {s : Set X} (hs : Dense s) : Metric.IsSleek s := by
  refine ⟨fun x {r} hr ↦ Subset.antisymm (fun y hy ↦ ?_) Metric.ball_subset_interior_closedBall⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have hy_int : (y : X) ∈ interior (Metric.closedBall (x : X) r) := by
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (y : X) hε) fun w hw ↦ ?_
    by_contra hwnot
    obtain ⟨z, hzs, hzb, hznot⟩ := hs.exists_mem_open
      (Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl) ⟨w, hw, hwnot⟩
    exact hznot (hsub (show (⟨z, hzs⟩ : s) ∈ Metric.ball y ε from hzb))
  rwa [Metric.interior_closedBall_eq_of_isSleek (x : X) hr] at hy_int

end Subspaces

/-! ### Variational & Limit-Point Characterizations and Obstructions -/

namespace Metric

section RoundVariational

variable {X : Type*} [MetricSpace X]

/-- A metric space fails to be round if and only if there exist an open set `U` and a point
`x ∈ Uᶜ` such that `dist x` attains a minimum on `U`. -/
theorem not_isRound_iff_exists_isOpen_isMinOn :
    ¬ IsRound X ↔ ∃ U : Set X, IsOpen U ∧ ∃ x ∈ Uᶜ, ∃ y ∈ U, IsMinOn (dist x) U y := by
  rw [isRound_iff_forall_ne_mem_closure_ball]
  push Not
  constructor
  · rintro ⟨u, v, huv, hv⟩
    refine ⟨(closure (ball u (dist u v)))ᶜ, isClosed_closure.isOpen_compl, u, ?_, v, hv, ?_⟩
    · rw [compl_compl]
      exact subset_closure (mem_ball_self (dist_pos.mpr huv))
    · intro z hz
      have hzb : z ∉ ball u (dist u v) := fun h ↦ hz (subset_closure h)
      rw [mem_ball'] at hzb
      exact not_lt.mp hzb
  · rintro ⟨U, hUo, x, hxU, y, hyU, hmin⟩
    have hxy : x ≠ y := fun h ↦ hxU (h ▸ hyU)
    refine ⟨x, y, hxy, fun hy_cl ↦ ?_⟩
    obtain ⟨t, htU, htb⟩ := _root_.mem_closure_iff.mp hy_cl U hUo hyU
    exact (mem_ball'.mp htb).not_ge (hmin htU)

/-- A nontrivial metric space containing an isolated point is not round. -/
theorem not_isRound_of_isOpen_singleton [Nontrivial X] {y : X} (hy : IsOpen ({y} : Set X)) :
    ¬ IsRound X := by
  obtain ⟨x, hxy⟩ := exists_ne y
  refine not_isRound_iff_exists_isOpen_isMinOn.mpr
    ⟨{y}, hy, x, hxy, y, rfl, isMinOn_iff.mpr fun z hz ↦ ?_⟩
  rw [mem_singleton_iff.mp hz]

/-- If a metric space is partitioned into two nonempty disjoint closed subsets `A` and `K` with
`K` compact, then the metric is not round. -/
theorem not_isRound_of_union_isClosed_isCompact {A K : Set X} (huniv : A ∪ K = univ)
    (hA : A.Nonempty) (hK : K.Nonempty) (hdisj : Disjoint A K) (hAc : IsClosed A)
    (hKc : IsClosed K) (hKcomp : IsCompact K) : ¬ IsRound X := by
  have hcover : univ ⊆ Kᶜ ∪ Aᶜ := by
    rw [← compl_inter, disjoint_iff_inter_eq_empty.mp hdisj.symm, compl_empty]
  have hdisj_compl : Disjoint Kᶜ Aᶜ := by
    rw [disjoint_iff_inter_eq_empty, ← compl_union, union_comm, huniv, compl_univ]
  have hKo : IsOpen K := by
    rw [← compl_compl K]
    exact (isClopen_of_disjoint_cover_open hcover hKc.isOpen_compl hAc.isOpen_compl
      hdisj_compl).compl.2
  obtain ⟨x, hxA⟩ := hA
  obtain ⟨y, hyK, hmin⟩ :=
    hKcomp.exists_isMinOn hK (continuous_const.dist continuous_id).continuousOn
  exact not_isRound_iff_exists_isOpen_isMinOn.mpr
    ⟨K, hKo, x, hdisj.subset_compl_right hxA, y, hyK, hmin⟩

end RoundVariational

end Metric

namespace TopologicalSpace

section RoundObstructions

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X]

/-- A nontrivial metrizable topological space possessing an isolated point is not metrically
round. -/
theorem not_isMetricallyRound_of_isolated [Nontrivial X] (h : ∃ y : X, IsOpen ({y} : Set X)) :
    ¬ IsMetricallyRound X := by
  rintro ⟨m, hm, hRound⟩
  subst hm
  obtain ⟨y, hy⟩ := h
  exact @Metric.not_isRound_of_isOpen_singleton X m ‹_› y hy hRound

/-- If a metrizable topological space is the union of two nonempty disjoint closed sets `A` and `K`
with `K` compact, then no compatible metric on `X` is round. -/
theorem not_isMetricallyRound_of_union_isClosed_isCompact {A K : Set X} (huniv : A ∪ K = univ)
    (hA : A.Nonempty) (hK : K.Nonempty) (hdisj : Disjoint A K) (hAc : IsClosed A)
    (hKc : IsClosed K) (hKcomp : IsCompact K) : ¬ IsMetricallyRound X := by
  rintro ⟨m, hm, hRound⟩
  subst hm
  exact @Metric.not_isRound_of_union_isClosed_isCompact X m A K huniv hA hK hdisj hAc hKc hKcomp
    hRound

end RoundObstructions

end TopologicalSpace

namespace Metric

section SleekCharacterizations

variable {X : Type*} [MetricSpace X]

/-- A metric space is sleek if and only if for every `x` and `r > 0`, every boundary point `y` of
`Metric.closedBall x r` with `dist x y = r` is an accumulation point of `(Metric.closedBall x r)ᶜ`.
-/
theorem isSleek_iff_accPt_compl_closedBall :
    IsSleek X ↔ ∀ (x : X) {r : ℝ}, 0 < r → ∀ y ∈ closedBall x r, dist x y = r →
      AccPt y (𝓟 (closedBall x r)ᶜ) := by
  rw [isSleek_iff]
  constructor
  · intro h x r hr y hy hdist
    have hynot : y ∉ interior (closedBall x r) := by rw [h x hr, mem_ball', not_lt]; exact hdist.ge
    rw [accPt_iff_nhds]
    intro U hU
    by_contra! hcon
    refine hynot (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hU fun z hzU ↦ ?_))
    by_contra hznot
    exact absurd (hcon z ⟨hzU, hznot⟩) (fun hzy ↦ hznot (hzy ▸ hy))
  · intro h x r hr
    refine Subset.antisymm (fun y hy ↦ ?_) ball_subset_interior_closedBall
    rcases (mem_closedBall'.mp (interior_subset hy)).lt_or_eq with hlt | heq
    · exact mem_ball'.mpr hlt
    · obtain ⟨z, ⟨hz1, hz2⟩, _⟩ := accPt_iff_nhds.mp (h x hr y (interior_subset hy) heq) _
        (mem_interior_iff_mem_nhds.mp hy)
      exact False.elim (hz2 hz1)

/-- A metric space is sleek if and only if for every pair of distinct points `x ≠ y`, `y` is an
accumulation point of `(Metric.closedBall x (dist x y))ᶜ`. -/
theorem isSleek_iff_forall_ne_accPt_compl_closedBall :
    IsSleek X ↔ ∀ ⦃x y : X⦄, x ≠ y → AccPt y (𝓟 (closedBall x (dist x y))ᶜ) := by
  rw [isSleek_iff_accPt_compl_closedBall]
  refine ⟨fun h x y hxy ↦ h x (dist_pos.mpr hxy) y (mem_closedBall'.mpr le_rfl) rfl,
    fun h x r hr y _ hdist ↦ ?_⟩
  subst hdist; exact h (dist_pos.mp hr)

/-- In a sleek metric space, for any distinct points `x ≠ y` there exists a sequence `z` converging
to `y` with `dist x y < dist x (z n)` for every `n`. -/
theorem IsSleek.exists_seq_tendsto_and_dist_gt [IsSleek X] {x y : X} (hxy : x ≠ y) :
    ∃ z : ℕ → X, Tendsto z atTop (𝓝 y) ∧ ∀ n, dist x y < dist x (z n) := by
  have hacc := isSleek_iff_forall_ne_accPt_compl_closedBall.mp ‹IsSleek X› hxy
  have hex : ∀ n : ℕ, ∃ z : X, z ∈ ball y (1 / ((n : ℝ) + 1)) ∧ dist x y < dist x z := by
    intro n
    have hnhds : ball y (1 / ((n : ℝ) + 1)) ∈ 𝓝 y := ball_mem_nhds y (by positivity)
    obtain ⟨z, ⟨hzb, hzc⟩, _⟩ := accPt_iff_nhds.mp hacc _ hnhds
    rw [mem_compl_iff, mem_closedBall', not_le] at hzc
    exact ⟨z, hzb, hzc⟩
  choose z hzb hzd using hex
  refine ⟨z, tendsto_atTop_nhds.mpr fun U hUy hUo ↦ ?_, hzd⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hUo y hUy
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ hεU (Metric.mem_ball.mpr ((Metric.mem_ball.mp (hzb n)).trans ?_))⟩
  rw [one_div_lt (by positivity) hε]
  exact hN.trans_le (by exact_mod_cast Nat.le_add_right_of_le hn)

/-- A nontrivial metric space fails to be sleek if and only if there exist a point `x` and an open
neighborhood `U` of `x` such that `dist x` attains a maximum on `U`. -/
theorem not_isSleek_iff_exists_isOpen_isMaxOn [Nontrivial X] :
    ¬ IsSleek X ↔ ∃ (x : X) (U : Set X), IsOpen U ∧ x ∈ U ∧ ∃ y ∈ U, IsMaxOn (dist x) U y := by
  constructor
  · intro h
    rw [isSleek_iff] at h; push Not at h
    obtain ⟨x, r, hr, hne⟩ := h
    obtain ⟨y, hy_int, hy_not_ball⟩ := not_subset.mp fun hsub ↦
      hne (Subset.antisymm hsub ball_subset_interior_closedBall)
    have hy_eq : dist x y = r := le_antisymm (mem_closedBall'.mp (interior_subset hy_int))
      (not_lt.mp (hy_not_ball ∘ mem_ball'.mpr))
    refine ⟨x, interior (closedBall x r), isOpen_interior,
      ball_subset_interior_closedBall (mem_ball_self hr), y, hy_int, fun z hz ↦ ?_⟩
    exact (mem_closedBall'.mp (interior_subset hz)).trans_eq hy_eq.symm
  · rintro ⟨x, U, hUo, hxU, y, hyU, hmax⟩ hSleek
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨w, hwx⟩ := exists_ne x
      have hU_sub : U ⊆ closedBall w (dist w x) := fun z hz ↦ by
        have hxz : dist x z ≤ dist x x := hmax hz
        rw [dist_self, dist_le_zero] at hxz
        exact hxz ▸ mem_closedBall'.mpr le_rfl
      have hx_int : x ∈ interior (closedBall w (dist w x)) := mem_interior.mpr ⟨U, hU_sub, hUo, hxU⟩
      rw [@interior_closedBall_eq_of_isSleek X _ hSleek w _ (dist_pos.mpr hwx), mem_ball'] at hx_int
      exact hx_int.false
    · have hU_sub : U ⊆ closedBall x (dist x y) := fun z hz ↦ mem_closedBall'.mpr (hmax hz)
      have hy_int : y ∈ interior (closedBall x (dist x y)) := mem_interior.mpr ⟨U, hU_sub, hUo, hyU⟩
      rw [@interior_closedBall_eq_of_isSleek X _ hSleek x _ (dist_pos.mpr hxy), mem_ball'] at hy_int
      exact hy_int.false

/-- Every point of a nontrivial sleek metric space is a non-isolated accumulation point of the
ambient space. -/
theorem IsSleek.accPt_univ [Nontrivial X] [IsSleek X] (x : X) : AccPt x ⊤ := by
  obtain ⟨y, hyx⟩ := exists_ne x
  exact (isSleek_iff_forall_ne_accPt_compl_closedBall.mp ‹IsSleek X› hyx).mono le_top

/-- Every point `x` of a nontrivial sleek metric space is the limit of a sequence of points all
distinct from `x`. -/
theorem IsSleek.exists_seq_ne_tendsto [Nontrivial X] [IsSleek X] (x : X) :
    ∃ z : ℕ → X, (∀ n, z n ≠ x) ∧ Tendsto z atTop (𝓝 x) := by
  obtain ⟨y, hyx⟩ := exists_ne x
  obtain ⟨z, hz_tendsto, hz_gt⟩ := IsSleek.exists_seq_tendsto_and_dist_gt hyx
  exact ⟨z, fun n hzx ↦ (by have hlt := hz_gt n; rw [hzx] at hlt; exact hlt.false), hz_tendsto⟩

/-- A nontrivial metric space containing an isolated point is not sleek. -/
theorem not_isSleek_of_isOpen_singleton [Nontrivial X] {x : X} (hx : IsOpen ({x} : Set X)) :
    ¬ IsSleek X :=
  not_isSleek_iff_exists_isOpen_isMaxOn.mpr
    ⟨x, {x}, hx, rfl, x, rfl, isMaxOn_iff.mpr fun z hz ↦ by rw [mem_singleton_iff.mp hz]⟩

/-- A nontrivial compact metric space is not sleek. -/
theorem not_isSleek_of_compactSpace [CompactSpace X] [Nontrivial X] : ¬ IsSleek X := by
  obtain ⟨x, y₀, _⟩ := exists_pair_ne X
  obtain ⟨y, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨y₀, trivial⟩
    (continuous_const.dist continuous_id).continuousOn
  exact not_isSleek_iff_exists_isOpen_isMaxOn.mpr ⟨x, univ, isOpen_univ, trivial, y, trivial, hmax⟩

end SleekCharacterizations

/-- If `A` is a family of subsets of a metric space such that `A α ∪ A β` is sleek for every pair
of indices `α, β`, then the union `⋃ α, A α` is sleek. -/
theorem isSleek_iUnion_of_pairwise_union {J : Sort*} {X : Type*} [MetricSpace X] (A : J → Set X)
    (h : ∀ α β : J, IsSleek ↥(A α ∪ A β)) : IsSleek ↥(⋃ α, A α) := by
  rw [isSleek_iff_forall_ne_accPt_compl_closedBall]
  intro x y hxy
  obtain ⟨α, hxα⟩ := mem_iUnion.mp x.2
  obtain ⟨β, hyβ⟩ := mem_iUnion.mp y.2
  let x' : ↥(A α ∪ A β) := ⟨x.1, Or.inl hxα⟩
  let y' : ↥(A α ∪ A β) := ⟨y.1, Or.inr hyβ⟩
  have hxy' : x' ≠ y' := fun heq ↦ hxy (Subtype.ext (congrArg (·.1) heq))
  have _ : IsSleek ↥(A α ∪ A β) := h α β
  obtain ⟨z, hz_tendsto, hz_gt⟩ := IsSleek.exists_seq_tendsto_and_dist_gt hxy'
  have hsub : A α ∪ A β ⊆ ⋃ γ, A γ := union_subset (subset_iUnion A α) (subset_iUnion A β)
  let ι : ↥(A α ∪ A β) → ↥(⋃ γ, A γ) := Set.inclusion hsub
  have hcont : Continuous ι := continuous_inclusion hsub
  have h_tendsto_ι : Tendsto (ι ∘ z) atTop (𝓝 y) := by
    have hy_eq : ι y' = y := Subtype.ext rfl
    simpa [hy_eq] using (hcont.tendsto y').comp hz_tendsto
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h_tendsto_ι hU)
  refine ⟨ι (z N), ⟨hN N le_rfl, ?_⟩, ?_⟩
  · rw [mem_compl_iff, mem_closedBall', not_le]
    exact hz_gt N
  · intro heq
    have hd : dist x (ι (z N)) = dist x y := by rw [heq]
    exact (hz_gt N).ne' hd

end Metric

namespace TopologicalSpace

section SleekObstructions

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X]

/-- A nontrivial metrizable topological space possessing an isolated point is not metrically
sleek. -/
theorem not_isMetricallySleek_of_isolated [Nontrivial X] (h : ∃ x : X, IsOpen ({x} : Set X)) :
    ¬ IsMetricallySleek X := by
  rintro ⟨m, hm, hSleek⟩
  subst hm
  obtain ⟨x, hx⟩ := h
  exact @Metric.not_isSleek_of_isOpen_singleton X m ‹_› x hx hSleek

/-- A nontrivial compact metrizable topological space is not metrically sleek. -/
theorem not_isMetricallySleek_of_compactSpace [CompactSpace X] [Nontrivial X] :
    ¬ IsMetricallySleek X := by
  rintro ⟨m, hm, hSleek⟩
  subst hm
  exact @Metric.not_isSleek_of_compactSpace X m ‹_› ‹_› hSleek

end SleekObstructions

end TopologicalSpace

/-! ### Canonical Equivalent Bounded Metrics -/

namespace Metric

/-- The bounded shrinking transformation `dist x y / (1 + dist x y)` associated to a distance
function. -/
noncomputable def boundedShrinkDist {X : Type*} [Dist X] (x y : X) : ℝ :=
  dist x y / (1 + dist x y)

/-- Definitional unfolding of `Metric.boundedShrinkDist`. -/
theorem boundedShrinkDist_def {X : Type*} [Dist X] (x y : X) :
    boundedShrinkDist x y = dist x y / (1 + dist x y) := rfl

section BoundedShrinkPseudo

variable {X : Type*} [PseudoMetricSpace X]

/-- Self-distance vanishes under `Metric.boundedShrinkDist`. -/
@[simp, grind =]
theorem boundedShrinkDist_self (x : X) : boundedShrinkDist x x = 0 := by simp [boundedShrinkDist]

/-- Symmetry of `Metric.boundedShrinkDist`. -/
theorem boundedShrinkDist_comm (x y : X) : boundedShrinkDist x y = boundedShrinkDist y x := by
  simp [boundedShrinkDist, dist_comm]

/-- Nonnegativity of `Metric.boundedShrinkDist`. -/
@[simp]
theorem boundedShrinkDist_nonneg (x y : X) : 0 ≤ boundedShrinkDist x y :=
  div_nonneg dist_nonneg (by linarith [dist_nonneg (x := x) (y := y)])

/-- Strict upper bound `Metric.boundedShrinkDist x y < 1`. -/
@[simp]
theorem boundedShrinkDist_lt_one (x y : X) : boundedShrinkDist x y < 1 := by
  rw [boundedShrinkDist, div_lt_one (by linarith [dist_nonneg (x := x) (y := y)])]; linarith

/-- Pointwise dominance `Metric.boundedShrinkDist x y ≤ dist x y`. -/
theorem boundedShrinkDist_le_dist (x y : X) : boundedShrinkDist x y ≤ dist x y := by
  rw [boundedShrinkDist, div_le_iff₀ (by linarith [dist_nonneg (x := x) (y := y)])]
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- Strict order preservation of `Metric.boundedShrinkDist`. -/
@[simp, grind =]
theorem boundedShrinkDist_lt_iff {x y z w : X} :
    boundedShrinkDist x y < boundedShrinkDist z w ↔ dist x y < dist z w := by
  have h1 : 0 < 1 + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  have h2 : 0 < 1 + dist z w := by linarith [dist_nonneg (x := z) (y := w)]
  rw [boundedShrinkDist, boundedShrinkDist, div_lt_div_iff₀ h1 h2]
  constructor <;> intro h <;> nlinarith

/-- Non-strict order preservation of `Metric.boundedShrinkDist`. -/
@[simp, grind =]
theorem boundedShrinkDist_le_iff {x y z w : X} :
    boundedShrinkDist x y ≤ boundedShrinkDist z w ↔ dist x y ≤ dist z w := by
  have h1 : 0 < 1 + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  have h2 : 0 < 1 + dist z w := by linarith [dist_nonneg (x := z) (y := w)]
  rw [boundedShrinkDist, boundedShrinkDist, div_le_div_iff₀ h1 h2]
  constructor <;> intro h <;> nlinarith

/-- Comparison of `Metric.boundedShrinkDist x y < r` against a threshold `r < 1`. -/
theorem boundedShrinkDist_lt_iff_of_lt_one {x y : X} {r : ℝ} (hr : r < 1) :
    boundedShrinkDist x y < r ↔ dist x y < r / (1 - r) := by
  have h1 : 0 < 1 + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  rw [boundedShrinkDist, div_lt_iff₀ h1, lt_div_iff₀ (sub_pos.mpr hr)]
  constructor <;> intro h <;> linarith

/-- Comparison of `Metric.boundedShrinkDist x y ≤ r` against a threshold `r < 1`. -/
theorem boundedShrinkDist_le_iff_of_lt_one {x y : X} {r : ℝ} (hr : r < 1) :
    boundedShrinkDist x y ≤ r ↔ dist x y ≤ r / (1 - r) := by
  have h1 : 0 < 1 + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  rw [boundedShrinkDist, div_le_iff₀ h1, le_div_iff₀ (sub_pos.mpr hr)]
  constructor <;> intro h <;> linarith

/-- Triangle inequality for `Metric.boundedShrinkDist`. -/
theorem boundedShrinkDist_triangle (x y z : X) :
    boundedShrinkDist x z ≤ boundedShrinkDist x y + boundedShrinkDist y z := by
  have hxy : 0 ≤ dist x y := dist_nonneg
  have hyz : 0 ≤ dist y z := dist_nonneg
  have hxz : 0 ≤ dist x z := dist_nonneg
  have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  have d1 : 0 < 1 + dist x z := by linarith
  have d2 : 0 < 1 + dist x y := by linarith
  have d3 : 0 < 1 + dist y z := by linarith
  rw [boundedShrinkDist, boundedShrinkDist, boundedShrinkDist,
    div_add_div _ _ d2.ne' d3.ne', div_le_div_iff₀ d1 (mul_pos d2 d3)]
  nlinarith [mul_nonneg hxy hyz]

end BoundedShrinkPseudo

section BoundedShrinkMetric

variable {X : Type*} [MetricSpace X]

/-- `Metric.boundedShrinkDist x y = 0` if and only if `x = y`. -/
@[simp, grind =]
theorem boundedShrinkDist_eq_zero {x y : X} : boundedShrinkDist x y = 0 ↔ x = y := by
  rw [boundedShrinkDist, div_eq_zero_iff]
  have hpos : 1 + dist x y ≠ 0 := by linarith [dist_nonneg (x := x) (y := y)]
  simp [hpos]

/-- `0 < Metric.boundedShrinkDist x y` if and only if `x ≠ y`. -/
@[simp, grind =]
theorem boundedShrinkDist_pos {x y : X} : 0 < boundedShrinkDist x y ↔ x ≠ y := by
  rw [boundedShrinkDist, div_pos_iff_of_pos_right (by linarith [dist_nonneg (x := x) (y := y)]),
    dist_pos]

variable (X) in
/-- The canonical equivalent bounded metric space structure on `X` with distance
`dist x y / (1 + dist x y)`, sharing the exact `UniformSpace` and `TopologicalSpace` of `X`. -/
@[instance_reducible]
noncomputable def boundedShrinkMetricSpace : MetricSpace X where
  dist := boundedShrinkDist
  dist_self := boundedShrinkDist_self
  dist_comm := boundedShrinkDist_comm
  dist_triangle := boundedShrinkDist_triangle
  edist x y := ENNReal.ofReal (boundedShrinkDist x y)
  edist_dist _ _ := rfl
  toUniformSpace := ‹MetricSpace X›.toUniformSpace
  uniformity_dist := by
    rw [PseudoMetricSpace.uniformity_dist]
    refine le_antisymm (le_iInf₂ fun ε hε ↦ ?_) (le_iInf₂ fun δ hδ ↦ ?_)
    · exact iInf₂_le_of_le ε hε (principal_mono.mpr fun p hp ↦
        (boundedShrinkDist_le_dist p.1 p.2).trans_lt hp)
    · refine iInf₂_le_of_le (δ / (1 + δ)) (by positivity) (principal_mono.mpr fun p hp ↦ ?_)
      have h1 : 0 < 1 + dist p.1 p.2 := by linarith [dist_nonneg (x := p.1) (y := p.2)]
      rw [mem_ofPred_eq, boundedShrinkDist, div_lt_div_iff₀ h1 (by linarith)] at hp
      rw [mem_ofPred_eq]; nlinarith
  eq_of_dist_eq_zero h := boundedShrinkDist_eq_zero.mp h

/-- Evaluation of `dist` in `Metric.boundedShrinkMetricSpace X`. -/
@[simp, grind =]
theorem boundedShrinkMetricSpace_dist (x y : X) :
    @Dist.dist X (boundedShrinkMetricSpace X).toDist x y = boundedShrinkDist x y := rfl

variable (X) in
/-- `Metric.boundedShrinkMetricSpace X` shares the ambient `UniformSpace` of `X`. -/
@[simp, grind =]
theorem boundedShrinkMetricSpace_toUniformSpace :
    (boundedShrinkMetricSpace X).toUniformSpace = ‹MetricSpace X›.toUniformSpace := rfl

variable (X) in
/-- `Metric.boundedShrinkMetricSpace X` shares the ambient `TopologicalSpace` of `X`. -/
@[simp, grind =]
theorem boundedShrinkMetricSpace_toTopologicalSpace :
    (boundedShrinkMetricSpace X).toUniformSpace.toTopologicalSpace =
      ‹MetricSpace X›.toUniformSpace.toTopologicalSpace := rfl

/-- The ambient space `Set.univ` is bounded in `Metric.boundedShrinkMetricSpace X`. -/
theorem isBounded_univ_boundedShrinkMetricSpace :
    @Bornology.IsBounded X (boundedShrinkMetricSpace X).toBornology univ := by
  rw [@Metric.isBounded_iff X (boundedShrinkMetricSpace X).toPseudoMetricSpace]
  exact ⟨1, fun x _ y _ ↦ (boundedShrinkDist_lt_one x y).le⟩

/-- The diameter of `Set.univ` in `Metric.boundedShrinkMetricSpace X` is at most `1`. -/
theorem diam_univ_boundedShrinkMetricSpace_le_one :
    @Metric.diam X (boundedShrinkMetricSpace X).toPseudoMetricSpace univ ≤ 1 :=
  @Metric.diam_le_of_forall_dist_le X univ (boundedShrinkMetricSpace X).toPseudoMetricSpace 1
    zero_le_one fun x _ y _ ↦ (boundedShrinkDist_lt_one x y).le

/-- Any isometric additive action on `X` remains isometric with respect to
`Metric.boundedShrinkMetricSpace X`. -/
theorem isIsometricVAdd_boundedShrinkMetricSpace [VAdd X X] [IsIsometricVAdd X X] :
    @IsIsometricVAdd X X (boundedShrinkMetricSpace X).toPseudoEMetricSpace _ :=
  @IsIsometricVAdd.mk X X (boundedShrinkMetricSpace X).toPseudoEMetricSpace _ fun c ↦
    @Isometry.of_dist_eq X X (boundedShrinkMetricSpace X).toPseudoMetricSpace
      (boundedShrinkMetricSpace X).toPseudoMetricSpace (c +ᵥ ·) fun x y ↦ by
      rw [boundedShrinkMetricSpace_dist, boundedShrinkMetricSpace_dist, boundedShrinkDist,
        boundedShrinkDist, (isometry_vadd X c).dist_eq x y]

end BoundedShrinkMetric

/-- The truncated distance `min (dist x y) r` at threshold `r`. -/
noncomputable def truncDist {X : Type*} [Dist X] (r : ℝ) (x y : X) : ℝ := min (dist x y) r

/-- Definitional unfolding of `Metric.truncDist`. -/
theorem truncDist_def {X : Type*} [Dist X] (r : ℝ) (x y : X) :
    truncDist r x y = min (dist x y) r := rfl

/-- `Metric.truncDist r x y` is bounded above by `dist x y`. -/
theorem truncDist_le_dist {X : Type*} [Dist X] (r : ℝ) (x y : X) :
    truncDist r x y ≤ dist x y := min_le_left _ _

/-- `Metric.truncDist r x y` is bounded above by the truncation threshold `r`. -/
@[simp]
theorem truncDist_le_right {X : Type*} [Dist X] (r : ℝ) (x y : X) :
    truncDist r x y ≤ r := min_le_right _ _

/-- Nonnegativity of `Metric.truncDist r x y` when `0 ≤ r`. -/
theorem truncDist_nonneg {X : Type*} [PseudoMetricSpace X] {r : ℝ} (hr : 0 ≤ r) (x y : X) :
    0 ≤ truncDist r x y := le_min dist_nonneg hr

/-- Strict upper-bound characterization of `Metric.truncDist r x y < s`. -/
@[simp, grind =]
theorem truncDist_lt_iff {X : Type*} [Dist X] {r s : ℝ} {x y : X} :
    truncDist r x y < s ↔ dist x y < s ∨ r < s := min_lt_iff

section TruncMetric

variable {X : Type*} [MetricSpace X]

/-- Triangle inequality for `Metric.truncDist` whenever `0 ≤ r`. -/
theorem truncDist_triangle {r : ℝ} (hr : 0 ≤ r) (x y z : X) :
    truncDist r x z ≤ truncDist r x y + truncDist r y z := by
  rw [truncDist, truncDist, truncDist]
  rcases le_total (dist x y) r with hxy | hxy <;> rcases le_total (dist y z) r with hyz | hyz
  · rw [min_eq_left hxy, min_eq_left hyz]; exact (min_le_left _ _).trans (dist_triangle x y z)
  · rw [min_eq_left hxy, min_eq_right hyz]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left dist_nonneg)
  · rw [min_eq_right hxy, min_eq_left hyz]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right dist_nonneg)
  · rw [min_eq_right hxy, min_eq_right hyz]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left hr)

variable (X) in
/-- The canonical equivalent bounded metric space structure on `X` with truncated distance
`min (dist x y) r` for `0 < r`, sharing the exact `UniformSpace` and `TopologicalSpace` of `X`. -/
@[instance_reducible]
noncomputable def truncMetricSpace (r : ℝ) (hr : 0 < r) : MetricSpace X where
  dist := truncDist r
  dist_self x := by simp [truncDist, hr.le]
  dist_comm x y := by simp [truncDist, dist_comm]
  dist_triangle := truncDist_triangle hr.le
  edist x y := ENNReal.ofReal (truncDist r x y)
  edist_dist _ _ := rfl
  toUniformSpace := ‹MetricSpace X›.toUniformSpace
  uniformity_dist := by
    rw [PseudoMetricSpace.uniformity_dist]
    refine le_antisymm (le_iInf₂ fun ε hε ↦ ?_) (le_iInf₂ fun δ hδ ↦ ?_)
    · exact iInf₂_le_of_le ε hε (principal_mono.mpr fun p hp ↦
        (truncDist_le_dist r p.1 p.2).trans_lt hp)
    · refine iInf₂_le_of_le (min δ r) (lt_min hδ hr) (principal_mono.mpr fun p hp ↦ ?_)
      rw [mem_ofPred_eq, truncDist_lt_iff] at hp
      exact hp.elim (fun h ↦ h.trans_le (min_le_left δ r))
        (fun h ↦ False.elim ((min_le_right δ r).not_gt h))
  eq_of_dist_eq_zero {x y} h := by
    rw [truncDist] at h
    rcases min_cases (dist x y) r with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact eq_of_dist_eq_zero (h0 ▸ h)
    · linarith

/-- Evaluation of `dist` in `Metric.truncMetricSpace X r hr`. -/
theorem truncMetricSpace_dist (r : ℝ) (hr : 0 < r) (x y : X) :
    @Dist.dist X (truncMetricSpace X r hr).toDist x y = truncDist r x y := rfl

variable (X) in
/-- `Metric.truncMetricSpace X r hr` shares the ambient `UniformSpace` of `X`. -/
theorem truncMetricSpace_toUniformSpace (r : ℝ) (hr : 0 < r) :
    (truncMetricSpace X r hr).toUniformSpace = ‹MetricSpace X›.toUniformSpace := rfl

variable (X) in
/-- `Metric.truncMetricSpace X r hr` shares the ambient `TopologicalSpace` of `X`. -/
theorem truncMetricSpace_toTopologicalSpace (r : ℝ) (hr : 0 < r) :
    (truncMetricSpace X r hr).toUniformSpace.toTopologicalSpace =
      ‹MetricSpace X›.toUniformSpace.toTopologicalSpace := rfl

/-- The ambient space `Set.univ` is bounded in `Metric.truncMetricSpace X r hr`. -/
theorem isBounded_univ_truncMetricSpace (r : ℝ) (hr : 0 < r) :
    @Bornology.IsBounded X (truncMetricSpace X r hr).toBornology univ := by
  rw [@Metric.isBounded_iff X (truncMetricSpace X r hr).toPseudoMetricSpace]
  exact ⟨r, fun x _ y _ ↦ truncDist_le_right r x y⟩

/-- Any isometric additive action on `X` remains isometric with respect to
`Metric.truncMetricSpace X r hr`. -/
theorem isIsometricVAdd_truncMetricSpace [VAdd X X] [IsIsometricVAdd X X] (r : ℝ) (hr : 0 < r) :
    @IsIsometricVAdd X X (truncMetricSpace X r hr).toPseudoEMetricSpace _ :=
  @IsIsometricVAdd.mk X X (truncMetricSpace X r hr).toPseudoEMetricSpace _ fun c ↦
    @Isometry.of_dist_eq X X (truncMetricSpace X r hr).toPseudoMetricSpace
      (truncMetricSpace X r hr).toPseudoMetricSpace (c +ᵥ ·) fun x y ↦ by
      rw [truncMetricSpace_dist, truncMetricSpace_dist, truncDist, truncDist,
        (isometry_vadd X c).dist_eq x y]

/-- If `a ≠ b` and `0 < r < dist a b`, then `Metric.truncMetricSpace X r hr` is not round. -/
theorem not_isRound_truncMetricSpace {r : ℝ} {hr : 0 < r} {a b : X} (hab : a ≠ b)
    (hrab : r < dist a b) : ¬ @IsRound X (truncMetricSpace X r hr) := by
  intro hRound
  have hb : b ∈ closure (@ball X (truncMetricSpace X r hr).toPseudoMetricSpace a
      (@Dist.dist X (truncMetricSpace X r hr).toDist a b)) :=
    (@isRound_iff_forall_ne_mem_closure_ball X (truncMetricSpace X r hr)).mp hRound hab
  have hd : @Dist.dist X (truncMetricSpace X r hr).toDist a b = r := min_eq_right hrab.le
  have hball : @ball X (truncMetricSpace X r hr).toPseudoMetricSpace a r = ball a r := by
    ext z
    rw [@mem_ball X (truncMetricSpace X r hr).toPseudoMetricSpace, mem_ball,
      truncMetricSpace_dist, truncDist, min_lt_iff]
    simp
  rw [hd, hball] at hb
  exact hrab.not_ge (mem_closedBall'.mp (closure_ball_subset_closedBall hb))

/-- If `a ≠ b` and `0 < r < dist a b`, then `Metric.truncMetricSpace X r hr` is not sleek. -/
theorem not_isSleek_truncMetricSpace {r : ℝ} {hr : 0 < r} {a b : X} (hab : a ≠ b)
    (hrab : r < dist a b) : ¬ @IsSleek X (truncMetricSpace X r hr) := by
  intro hSleek
  have hacc : AccPt b (𝓟 (@closedBall X (truncMetricSpace X r hr).toPseudoMetricSpace a
      (@Dist.dist X (truncMetricSpace X r hr).toDist a b))ᶜ) :=
    (@isSleek_iff_forall_ne_accPt_compl_closedBall X (truncMetricSpace X r hr)).mp hSleek hab
  have hd : @Dist.dist X (truncMetricSpace X r hr).toDist a b = r := min_eq_right hrab.le
  have hcball : @closedBall X (truncMetricSpace X r hr).toPseudoMetricSpace a r = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    rw [@mem_closedBall X (truncMetricSpace X r hr).toPseudoMetricSpace, truncMetricSpace_dist]
    exact truncDist_le_right r z a
  rw [hd, hcball, compl_univ, principal_empty] at hacc
  rw [AccPt, inf_bot_eq] at hacc
  exact hacc.ne rfl

end TruncMetric

section ExistsBoundedNotRoundSleek

variable {X : Type*} [m₀ : MetricSpace X] [Nontrivial X]

/-- Every nontrivial metric space admits a topologically equivalent bounded metric that is not
round. -/
theorem exists_equiv_bounded_not_isRound :
    ∃ m : MetricSpace X,
      m.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace ∧
      @Bornology.IsBounded X m.toBornology univ ∧ ¬ @IsRound X m := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have hd : 0 < dist a b := dist_pos.mpr hab
  have hr : 0 < dist a b / 2 := half_pos hd
  refine ⟨truncMetricSpace X (dist a b / 2) hr, rfl, isBounded_univ_truncMetricSpace _ hr,
    not_isRound_truncMetricSpace hab (half_lt_self hd)⟩

/-- Every nontrivial metric space admits a topologically equivalent bounded metric that is not
sleek. -/
theorem exists_equiv_bounded_not_isSleek :
    ∃ m : MetricSpace X,
      m.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace ∧
      @Bornology.IsBounded X m.toBornology univ ∧ ¬ @IsSleek X m := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have hd : 0 < dist a b := dist_pos.mpr hab
  have hr : 0 < dist a b / 2 := half_pos hd
  refine ⟨truncMetricSpace X (dist a b / 2) hr, rfl, isBounded_univ_truncMetricSpace _ hr,
    not_isSleek_truncMetricSpace hab (half_lt_self hd)⟩

end ExistsBoundedNotRoundSleek

end Metric

end Papers.arxiv_2108_11203

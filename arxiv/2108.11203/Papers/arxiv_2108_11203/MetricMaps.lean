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

public import PaperLib.Topology.MetricSpace.MengerConvex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2108_11203.Defs

/-!
# Metric Convexity Bridges, Distance-Order-Preserving Surjections, and Gauge Metrics

This module establishes the metric-convexity sufficient conditions for round and sleek metrics,
the invariance of roundness and sleekness under distance-order-preserving surjections and
surjective isometries, the bounded shrinking and strictly increasing gauge transformations, and
the explicit logarithmic metric $d'(x, y) = \log(1 + d(x, y))$, formalizing the map-theoretic and
convexity results of Sections 1 and 2 of Jitender Singh and T. D. Narang, *Metrically Round and
Sleek Metric Spaces* (`article2021.tex`, `arXiv:2108.11203v1`).

## Main declarations

- **Metric segments, geodesic spaces, Menger convexity, and external convexity bridges**:
  - `Metric.isRound_of_forall_exists_isMetricSegmentBetween`,
    `Metric.isRound_of_isGeodesicSpace`: metric spaces in which distinct points are joined by
    metric segments (equivalently, geodesic spaces) are round.
  - `Metric.isRound_of_complete_isMengerConvex`,
    `Metric.isMetricallyRound_of_complete_isMengerConvex`: complete Menger-convex metric spaces
    are round and metrically round.
  - `Metric.IsLambdaConvexWith.isRound`, `Metric.IsLambdaConvex.isRound`: proportionally
    $\lambda$-convex metric spaces are round.
  - `Metric.isSleek_of_complete_isMengerConvex_isExternallyConvex`: complete Menger-convex
    externally convex metric spaces are sleek.
  - `Metric.isSleek_of_isStronglyExternallyConvex`: strongly externally convex metric spaces are
    sleek.
- **Distance-order-preserving surjections and statement discrepancy witness**:
  - `Metric.bijective_of_surjective_dist_lt_imp`,
    `Metric.continuous_of_surjective_dist_lt_imp`,
    `Metric.homeomorphOfSurjectiveDistLtImp`,
    `Metric.homeomorphOfSurjectiveDistLtImp_apply`,
    `Metric.isHomeomorph_of_surjective_dist_lt_imp`: bijectivity, continuity (assuming no isolated
    points in the codomain), and homeomorphism upgrading (assuming no isolated points in either
    space) for surjections preserving strict radial distance inequalities.
  - `Metric.isRound_of_continuous_surjective_dist_lt_imp`,
    `Metric.isRound_of_surjective_dist_lt_imp`: transfer of roundness along continuous or
    non-isolated distance-order-preserving surjections.
  - `Metric.ShiftedReal`, `Metric.instDecidableEqShiftedReal`, `Metric.instNontrivialShiftedReal`,
    `Metric.instMetricSpaceShiftedReal`, `Metric.ShiftedReal.dist_def`,
    `Metric.ShiftedReal.dist_of_ne`, `Metric.ShiftedReal.ball_one`,
    `Metric.ShiftedReal.isOpen_singleton`, `Metric.instDiscreteTopologyShiftedReal`,
    `Metric.not_isRound_shiftedReal`, `Metric.not_isSleek_shiftedReal`,
    `Metric.not_forall_isSleek_of_surjective_dist_gt_imp`: the shifted Euclidean metric
    $d(u, v) = 1 + |u - v|$ ($u \neq v$) on $\mathbb{R}$, witnessing that a strict
    distance-order-preserving surjection out of a nontrivial sleek space need not have a sleek
    codomain when the codomain has isolated points.
  - `Metric.isSleek_of_continuous_surjective_dist_gt_imp`,
    `Metric.isSleek_of_surjective_dist_gt_imp`: repaired sleekness transfer theorems under either
    continuity of the surjection or absence of isolated points in the codomain.
- **Equivalent metrics, bounded sleek/round metrics, surjective isometries, and gauge metrics**:
  - `Metric.isSleek_of_equiv_dist_lt_imp`, `Metric.isRound_of_equiv_dist_lt_imp`: preservation of
    sleekness and roundness by topologically equivalent metrics preserving strict radial distance
    order.
  - `Metric.isSleek_boundedShrinkMetricSpace`, `Metric.exists_equiv_bounded_isSleek`,
    `Metric.isRound_boundedShrinkMetricSpace`, `Metric.exists_equiv_bounded_isRound`: sleekness
    and roundness of $d / (1 + d)$, yielding equivalent bounded sleek and round metrics.
  - `Metric.isSleek_iff_of_surjective_isometry`, `Metric.isRound_iff_of_surjective_isometry`:
    invariance of sleekness and roundness under global (surjective) isometries.
  - `Metric.isSleek_of_equiv_strictMonoOn_comp`, `Metric.isRound_of_equiv_strictMonoOn_comp`,
    `Metric.not_forall_isSleek_of_strictMonoOn_comp`,
    `Metric.toTopologicalSpace_eq_of_continuousWithinAt_zero_strictMonoOn_comp`,
    `Metric.isSleek_of_continuousWithinAt_zero_strictMonoOn_comp`,
    `Metric.isRound_of_continuousWithinAt_zero_strictMonoOn_comp`: preservation of sleekness and
    roundness under topologically equivalent strictly increasing gauge compositions $\phi \circ d$,
    the counterexample refuting the unqualified $\phi \circ d$ sleekness claim when $\phi$ is
    discontinuous at $0$, and automatic topological equivalence and preservation of sleekness and
    roundness when $\phi$ is right-continuous at $0$.
  - `Metric.logOneAddDist`, `Metric.logOneAddDist_def`, `Metric.logOneAddDist_triangle`,
    `Metric.logOneAddMetricSpace`, `Metric.isSleek_logOneAddMetricSpace`,
    `Metric.isRound_logOneAddMetricSpace`: the equivalent logarithmic metric
    $d'(x, y) = \log(1 + d(x, y))$ and its preservation of sleekness and roundness.

## Source correspondence

- Section 1, Theorem B (`\label{Na2}`, lines 129–131):
  `Metric.bijective_of_surjective_dist_lt_imp`, `Metric.continuous_of_surjective_dist_lt_imp`,
  `Metric.homeomorphOfSurjectiveDistLtImp`, `Metric.isHomeomorph_of_surjective_dist_lt_imp`,
  `Metric.isRound_of_surjective_dist_lt_imp`.
- Section 1, Remarks 1–3 (lines 191–198):
  `Metric.IsLambdaConvexWith.isRound`, `Metric.IsLambdaConvex.isRound`,
  `Metric.isSleek_of_complete_isMengerConvex_isExternallyConvex`,
  `Metric.isSleek_of_isStronglyExternallyConvex`.
- Section 2, Theorem 3 (`\label{t2}`, lines 216–228):
  `Metric.isRound_of_forall_exists_isMetricSegmentBetween`, `Metric.isRound_of_isGeodesicSpace`,
  `Metric.isRound_of_complete_isMengerConvex`,
  `Metric.isMetricallyRound_of_complete_isMengerConvex`.
- Section 2, Theorem 8 (`\label{th2}`, lines 275–280):
  `Metric.ShiftedReal`, `Metric.not_isSleek_shiftedReal`,
  `Metric.not_forall_isSleek_of_surjective_dist_gt_imp`,
  `Metric.isSleek_of_continuous_surjective_dist_gt_imp`,
  `Metric.isSleek_of_surjective_dist_gt_imp`.
- Section 2, Corollary 9(a)–(c) (`\label{c1}`, lines 281–297):
  `Metric.isSleek_of_equiv_dist_lt_imp`, `Metric.isRound_of_equiv_dist_lt_imp`,
  `Metric.isSleek_boundedShrinkMetricSpace`, `Metric.exists_equiv_bounded_isSleek`,
  `Metric.isRound_boundedShrinkMetricSpace`, `Metric.exists_equiv_bounded_isRound`,
  `Metric.isSleek_iff_of_surjective_isometry`, `Metric.isRound_iff_of_surjective_isometry`.
- Section 2, Examples, item 2 (lines 421–424):
  `Metric.isSleek_of_equiv_strictMonoOn_comp`, `Metric.isRound_of_equiv_strictMonoOn_comp`,
  `Metric.not_forall_isSleek_of_strictMonoOn_comp`,
  `Metric.toTopologicalSpace_eq_of_continuousWithinAt_zero_strictMonoOn_comp`,
  `Metric.isSleek_of_continuousWithinAt_zero_strictMonoOn_comp`,
  `Metric.isRound_of_continuousWithinAt_zero_strictMonoOn_comp`,
  `Metric.logOneAddDist`, `Metric.logOneAddMetricSpace`,
  `Metric.isSleek_logOneAddMetricSpace`, `Metric.isRound_logOneAddMetricSpace`.

## Formalization notes

- **Section 2, Theorem 8 (`\label{th2}`, lines 275–280 of `arXiv:2108.11203v1`)**: The statement of
  `\label{th2}` omits the hypothesis that the codomain $(Y, d_2)$ has no isolated points (which
  appears in Nathanson's corresponding roundness theorem `\label{Na2}` on line 130), while line 278
  of the proof invokes Nathanson's lemma to assert that $f : X \to Y$ is a homeomorphism. Without
  excluding isolated points in $Y$ (or assuming continuity of $f$), the statement does not hold:
  taking $X = \mathbb{R}$ with the Euclidean metric $d_1(x, y) = |x - y|$ and
  $Y = \mathbb{R}$ with the shifted metric $d_2(u, v) = 1 + |u - v|$ for $u \neq v$
  (`Metric.ShiftedReal`), both spaces have at least two points, $(X, d_1)$ is sleek, and the
  identity bijection preserves strict radial distance inequalities, yet $(Y, d_2)$ is discrete and
  therefore not sleek (`Metric.not_forall_isSleek_of_surjective_dist_gt_imp`). Adding either
  continuity of $f$ (`Metric.isSleek_of_continuous_surjective_dist_gt_imp`) or the hypothesis that
  every point of $Y$ is non-isolated (`Metric.isSleek_of_surjective_dist_gt_imp`) restores the
  proof and leaves Corollary 9 (`\label{c1}`) unconditional.
- **Section 2, Examples, item 2 (lines 421–424 of `arXiv:2108.11203v1`)**: Lines 421–422 state
  that for any metric space $(X, d)$ and strictly increasing $\phi : [0, \infty) \to [0, \infty)$
  for which $\phi \circ d$ is a metric on $X$, sleekness of $d$ implies sleekness of $\phi \circ d$
  via Corollary 9(a) (`\label{c1}`). Applying Corollary 9(a) requires $\phi \circ d$ to be
  topologically equivalent to $d$, which fails when $\phi$ is not right-continuous at $0$: on
  $X = \mathbb{R}$ with $d_1(x, y) = |x - y|$ and $\phi(0) = 0$, $\phi(t) = 1 + t$ for $t > 0$,
  $\phi$ maps $[0, \infty)$ strictly increasingly into $[0, \infty)$ and $d_2 = \phi \circ d_1$ is
  a metric on $\mathbb{R}$, yet $(\mathbb{R}, d_2)$ is discrete and not sleek
  (`Metric.not_forall_isSleek_of_strictMonoOn_comp`). Assuming either topological equivalence
  (`Metric.isSleek_of_equiv_strictMonoOn_comp`, `Metric.isRound_of_equiv_strictMonoOn_comp`) or
  right-continuity of $\phi$ at $0$
  (`Metric.toTopologicalSpace_eq_of_continuousWithinAt_zero_strictMonoOn_comp`,
  `Metric.isSleek_of_continuousWithinAt_zero_strictMonoOn_comp`,
  `Metric.isRound_of_continuousWithinAt_zero_strictMonoOn_comp`) restores the claim, as satisfied
  by $\phi(t) = \log(1 + t)$ (`Metric.isSleek_logOneAddMetricSpace`,
  `Metric.isRound_logOneAddMetricSpace`).
-/

@[expose] public section

open Set Filter Metric
open scoped Topology Uniformity ENNReal

namespace Papers.arxiv_2108_11203

namespace Metric

/-! ### Metric Segments, Geodesic Spaces, Menger Convexity, and External Convexity -/

section ConvexityBridges

/-- If every pair of distinct points in a metric space can be joined by a metric segment, then the
metric space is round. -/
theorem isRound_of_forall_exists_isMetricSegmentBetween {X : Type*} [MetricSpace X]
    (h : ∀ ⦃x y : X⦄, x ≠ y → ∃ S : Set X, IsMetricSegmentBetween S x y) : IsRound X := by
  rw [isRound_iff_forall_ne_mem_closure_ball]
  intro x y hxy
  obtain ⟨-, γ, hγ⟩ := exists_isMetricSegmentBetween_iff.mp (h hxy)
  have hd : 0 < dist x y := dist_pos.mpr hxy
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min (1 / 2) (ε / (2 * dist x y))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_eps : t ≤ ε / (2 * dist x y) := min_le_right _ _
  have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨γ (1 - t), mem_ball'.mpr ?_, ?_⟩
  · rw [hγ.dist_source_apply h1t]
    nlinarith
  · rw [dist_comm, hγ.dist_apply_target h1t, sub_sub_cancel]
    have hle : t * dist x y ≤ ε / 2 := by
      have hmul := mul_le_mul_of_nonneg_right ht_eps hd.le
      have hdiv : ε / (2 * dist x y) * dist x y = ε / 2 := by
        field_simp [hd.ne']
      linarith
    linarith

/-- Every geodesic metric space is round. -/
theorem isRound_of_isGeodesicSpace {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X] :
    IsRound X :=
  isRound_of_forall_exists_isMetricSegmentBetween fun x y hxy ↦
    forall_exists_isMetricSegmentBetween_iff_isGeodesicSpace.mpr ‹_› x y hxy

/-- Every complete Menger-convex metric space is round. -/
theorem isRound_of_complete_isMengerConvex {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsMengerConvex X] : IsRound X :=
  isRound_of_forall_exists_isMetricSegmentBetween fun _ _ hxy ↦
    exists_isMetricSegmentBetween_of_complete_isMengerConvex hxy

/-- Every complete Menger-convex metric space is metrically round in its induced topology. -/
theorem isMetricallyRound_of_complete_isMengerConvex {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsMengerConvex X] : TopologicalSpace.IsMetricallyRound X := by
  have : IsRound X := isRound_of_complete_isMengerConvex
  exact IsRound.isMetricallyRound

/-- Every metric space satisfying proportional `λ`-convexity `IsLambdaConvexWith X lam` is round. -/
theorem IsLambdaConvexWith.isRound {X : Type*} [MetricSpace X] {lam : ℝ}
    (h : IsLambdaConvexWith X lam) : IsRound X := by
  obtain ⟨hlam0, hlam1, hmid⟩ := isLambdaConvexWith_iff.mp h
  choose mid hmid_left hmid_right using hmid
  rw [isRound_iff_forall_ne_mem_closure_ball]
  intro x y hxy
  have hd : 0 < dist x y := dist_pos.mpr hxy
  let w : ℕ → X := fun n ↦ Nat.rec x (fun _ u ↦ mid u y) n
  have hw_zero : w 0 = x := rfl
  have hw_succ : ∀ n, w (n + 1) = mid (w n) y := fun _ ↦ rfl
  have hdist_y : ∀ n : ℕ, dist (w n) y = lam ^ n * dist x y := by
    intro n
    induction n with
    | zero => simp [hw_zero]
    | succ n ih =>
      rw [hw_succ, hmid_right, ih, pow_succ', mul_assoc]
  have hdist_x : ∀ n : ℕ, dist x (w n) ≤ (1 - lam ^ n) * dist x y := by
    intro n
    induction n with
    | zero => simp [hw_zero]
    | succ n ih =>
      have hstep : dist (w n) (w (n + 1)) = (1 - lam) * (lam ^ n * dist x y) := by
        rw [hw_succ, dist_comm, hmid_left, hdist_y]
      calc
        dist x (w (n + 1)) ≤ dist x (w n) + dist (w n) (w (n + 1)) := dist_triangle _ _ _
        _ ≤ (1 - lam ^ n) * dist x y + (1 - lam) * (lam ^ n * dist x y) := by linarith
        _ = (1 - lam ^ (n + 1)) * dist x y := by rw [pow_succ']; ring
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hd) hlam1
  have hpow_pos : 0 < lam ^ (N + 1) := pow_pos hlam0 (N + 1)
  have hpow_le : lam ^ (N + 1) ≤ lam ^ N := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hlam0.le N) hlam1.le
  refine ⟨w (N + 1), mem_ball'.mpr ?_, ?_⟩
  · exact (hdist_x (N + 1)).trans_lt (by nlinarith)
  · rw [dist_comm, hdist_y (N + 1)]
    exact (mul_le_mul_of_nonneg_right hpow_le hd.le).trans_lt ((lt_div_iff₀ hd).mp hN)

/-- Every proportionally `λ`-convex metric space is round. -/
theorem IsLambdaConvex.isRound {X : Type*} [MetricSpace X] (h : IsLambdaConvex X) : IsRound X :=
  let ⟨_, hlam⟩ := isLambdaConvex_iff.mp h
  IsLambdaConvexWith.isRound hlam

/-- Every complete Menger-convex and externally convex metric space is sleek. -/
theorem isSleek_of_complete_isMengerConvex_isExternallyConvex {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsMengerConvex X] [IsExternallyConvex X] : IsSleek X := by
  have hgeo : TauCeti.IsGeodesicSpace X := menger_isGeodesicSpace X
  rw [isSleek_iff_forall_ne_accPt_compl_closedBall]
  intro x y hxy
  obtain ⟨w, -, hwy, hsum⟩ := exists_external hxy
  have hdyw : 0 < dist y w := dist_pos.mpr hwy.symm
  obtain ⟨γ, hγ⟩ := hgeo.exists_isGeodesicSegment y w
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  let t : ℝ := min 1 (ε / (2 * dist y w))
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  have ht_one : t ≤ 1 := min_le_left _ _
  have ht_eps : t ≤ ε / (2 * dist y w) := min_le_right _ _
  have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_one⟩
  have hgt : dist x y < dist x (γ t) := by
    have htri : dist x w ≤ dist x (γ t) + dist (γ t) w := dist_triangle x (γ t) w
    rw [← hsum, hγ.dist_apply_target ht_mem] at htri
    nlinarith
  refine ⟨γ t, ⟨hεU (mem_ball.mpr ?_), ?_⟩, ?_⟩
  · rw [dist_comm, hγ.dist_source_apply ht_mem]
    have hle : t * dist y w ≤ ε / 2 := by
      have hmul := mul_le_mul_of_nonneg_right ht_eps hdyw.le
      have hdiv : ε / (2 * dist y w) * dist y w = ε / 2 := by
        field_simp [hdyw.ne']
      linarith
    linarith
  · rw [mem_compl_iff, mem_closedBall', not_le]
    exact hgt
  · intro heq
    rw [heq] at hgt
    exact lt_irrefl _ hgt

/-- Every strongly externally convex metric space is sleek. -/
theorem isSleek_of_isStronglyExternallyConvex {X : Type*} [MetricSpace X]
    [IsStronglyExternallyConvex X] : IsSleek X := by
  rw [isSleek_iff_forall_ne_accPt_compl_closedBall]
  intro x y hxy
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  have hs : dist x y < dist x y + ε / 2 := by linarith
  obtain ⟨z, hsum, hxz⟩ := exists_external_of_lt hxy hs
  have hgt : dist x y < dist x z := by linarith
  refine ⟨z, ⟨hεU (mem_ball.mpr ?_), ?_⟩, ?_⟩
  · rw [dist_comm]
    linarith
  · rw [mem_compl_iff, mem_closedBall', not_le]
    exact hgt
  · intro heq
    rw [heq] at hgt
    exact lt_irrefl _ hgt

end ConvexityBridges

/-! ### Distance-Order-Preserving Surjections -/

section DistanceOrderSurjections

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Any surjection `f : X → Y` between metric spaces satisfying
`dist x z < dist x y → dist (f x) (f z) < dist (f x) (f y)` is bijective. -/
theorem bijective_of_surjective_dist_lt_imp {f : X → Y} (hf : Function.Surjective f)
    (hord : ∀ x y z : X, dist x z < dist x y → dist (f x) (f z) < dist (f x) (f y)) :
    Function.Bijective f := by
  refine ⟨fun x y hxy ↦ ?_, hf⟩
  by_contra hne
  have hlt : dist x x < dist x y := by
    rw [dist_self]
    exact dist_pos.mpr hne
  have hflt := hord x y x hlt
  rw [hxy, dist_self] at hflt
  exact lt_irrefl 0 hflt

/-- If `Y` has no isolated points (`∀ y : Y, AccPt y ⊤`), then any surjection `f : X → Y`
satisfying `dist x z < dist x y → dist (f x) (f z) < dist (f x) (f y)` is continuous. -/
theorem continuous_of_surjective_dist_lt_imp (hY : ∀ y : Y, AccPt y ⊤) {f : X → Y}
    (hf : Function.Surjective f)
    (hord : ∀ x y z : X, dist x z < dist x y → dist (f x) (f z) < dist (f x) (f y)) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hacc : AccPt (f x) (𝓟 (univ : Set Y)) := by
    rw [principal_univ]
    exact hY (f x)
  obtain ⟨w, ⟨hwb, -⟩, hwne⟩ := accPt_iff_nhds.mp hacc (ball (f x) ε) (ball_mem_nhds (f x) hε)
  obtain ⟨y, rfl⟩ := hf w
  have hxy : x ≠ y := fun h ↦ hwne (congrArg f h.symm)
  refine ⟨dist x y, dist_pos.mpr hxy, fun z hzx ↦ ?_⟩
  rw [dist_comm] at hzx ⊢
  exact (hord x y z hzx).trans (mem_ball'.mp hwb)

/-- When neither `X` nor `Y` has isolated points, any surjection `f : X → Y` preserving strict
radial distance inequalities `dist x z < dist x y → dist (f x) (f z) < dist (f x) (f y)` upgrades
to a bundled homeomorphism `X ≃ₜ Y`. -/
noncomputable def homeomorphOfSurjectiveDistLtImp (hX : ∀ x : X, AccPt x ⊤)
    (hY : ∀ y : Y, AccPt y ⊤) {f : X → Y} (hf : Function.Surjective f)
    (hord : ∀ x y z : X, dist x z < dist x y → dist (f x) (f z) < dist (f x) (f y)) :
    X ≃ₜ Y where
  toEquiv := Equiv.ofBijective f (bijective_of_surjective_dist_lt_imp hf hord)
  continuous_toFun := continuous_of_surjective_dist_lt_imp hY hf hord
  continuous_invFun := by
    let e := Equiv.ofBijective f (bijective_of_surjective_dist_lt_imp hf hord)
    change Continuous e.symm
    rw [Metric.continuous_iff]
    intro u ε hε
    let x : X := e.symm u
    have hfx : f x = u := e.apply_symm_apply u
    have hacc : AccPt x (𝓟 (univ : Set X)) := by
      rw [principal_univ]
      exact hX x
    obtain ⟨y, ⟨hyb, -⟩, hyne⟩ := accPt_iff_nhds.mp hacc (ball x ε) (ball_mem_nhds x hε)
    have hfy_ne : f x ≠ f y := fun h ↦ hyne (e.injective h).symm
    refine ⟨dist (f x) (f y), dist_pos.mpr hfy_ne, fun w hwu ↦ ?_⟩
    let z : X := e.symm w
    have hfz : f z = w := e.apply_symm_apply w
    have hlt_f : dist (f x) (f z) < dist (f x) (f y) := by
      rw [← hfx, ← hfz, dist_comm] at hwu
      exact hwu
    have hle_x : dist x z ≤ dist x y := by
      by_contra! hgt
      exact (hord x z y hgt).not_gt hlt_f
    change dist z x < ε
    rw [dist_comm]
    exact hle_x.trans_lt (mem_ball'.mp hyb)

/-- Evaluation of `Metric.homeomorphOfSurjectiveDistLtImp` agrees with `f`. -/
@[simp, grind =]
theorem homeomorphOfSurjectiveDistLtImp_apply (hX : ∀ x : X, AccPt x ⊤)
    (hY : ∀ y : Y, AccPt y ⊤) {f : X → Y} (hf : Function.Surjective f)
    (hord : ∀ x y z : X, dist x z < dist x y → dist (f x) (f z) < dist (f x) (f y)) (x : X) :
    homeomorphOfSurjectiveDistLtImp hX hY hf hord x = f x := rfl

/-- When neither `X` nor `Y` has isolated points, any surjection `f : X → Y` satisfying
`dist x z < dist x y → dist (f x) (f z) < dist (f x) (f y)` is a homeomorphism. -/
theorem isHomeomorph_of_surjective_dist_lt_imp (hX : ∀ x : X, AccPt x ⊤)
    (hY : ∀ y : Y, AccPt y ⊤) {f : X → Y} (hf : Function.Surjective f)
    (hord : ∀ x y z : X, dist x z < dist x y → dist (f x) (f z) < dist (f x) (f y)) :
    IsHomeomorph f :=
  (homeomorphOfSurjectiveDistLtImp hX hY hf hord).isHomeomorph

/-- If `f : X → Y` is a continuous surjection preserving strict radial distance inequalities
`dist x z < dist x y → dist (f x) (f z) < dist (f x) (f y)` and `X` is round, then `Y` is round. -/
theorem isRound_of_continuous_surjective_dist_lt_imp {f : X → Y} (hcont : Continuous f)
    (hf : Function.Surjective f)
    (hord : ∀ x y z : X, dist x z < dist x y → dist (f x) (f z) < dist (f x) (f y))
    [IsRound X] : IsRound Y := by
  rw [isRound_iff_forall_ne_mem_closure_ball]
  intro u v huv
  obtain ⟨x, rfl⟩ := hf u
  obtain ⟨y, rfl⟩ := hf v
  have hxy : x ≠ y := fun h ↦ huv (congrArg f h)
  have hy_cl : y ∈ closure (ball x (dist x y)) :=
    isRound_iff_forall_ne_mem_closure_ball.mp ‹IsRound X› hxy
  have hfy : f y ∈ closure (f '' ball x (dist x y)) :=
    image_closure_subset_closure_image hcont (mem_image_of_mem f hy_cl)
  refine closure_mono ?_ hfy
  rintro _ ⟨z, hz, rfl⟩
  exact mem_ball'.mpr (hord x y z (mem_ball'.mp hz))

/-- Let `X` and `Y` be metric spaces without isolated points, and let `f : X → Y` be a surjection
satisfying `dist x z < dist x y → dist (f x) (f z) < dist (f x) (f y)`. If `X` is round, then `Y`
is round. -/
theorem isRound_of_surjective_dist_lt_imp (hX : ∀ x : X, AccPt x ⊤) (hY : ∀ y : Y, AccPt y ⊤)
    {f : X → Y} (hf : Function.Surjective f)
    (hord : ∀ x y z : X, dist x z < dist x y → dist (f x) (f z) < dist (f x) (f y))
    [IsRound X] : IsRound Y :=
  isRound_of_continuous_surjective_dist_lt_imp
    (isHomeomorph_of_surjective_dist_lt_imp hX hY hf hord).continuous hf hord

end DistanceOrderSurjections

/-! ### Shifted Euclidean Counterexample and Repaired Sleekness Transfer -/

/-- A wrapper around `ℝ` carrying the shifted discrete metric `dist u v = 1 + |u.val - v.val|` for
`u ≠ v`. The map `ShiftedReal.mk : ℝ → ShiftedReal` is a bijection preserving strict radial
distance inequalities out of the sleek space `ℝ`, while `ShiftedReal` is discrete and not sleek. -/
@[ext]
structure ShiftedReal where
  /-- The underlying real coordinate. -/
  val : ℝ

/-- Decidable equality on `Metric.ShiftedReal`, inherited from `ℝ`. -/
noncomputable instance instDecidableEqShiftedReal : DecidableEq ShiftedReal :=
  fun u v ↦ decidable_of_iff (u.val = v.val) ShiftedReal.ext_iff.symm

/-- `Metric.ShiftedReal` has at least two distinct points. -/
instance instNontrivialShiftedReal : Nontrivial ShiftedReal :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg ShiftedReal.val h)⟩

/-- Metric space structure on `Metric.ShiftedReal` given by `0` on the diagonal and
`1 + |u.val - v.val|` off the diagonal. -/
noncomputable instance instMetricSpaceShiftedReal : MetricSpace ShiftedReal where
  dist u v := if u = v then 0 else 1 + |u.val - v.val|
  dist_self u := by simp
  dist_comm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h', abs_sub_comm]
  dist_triangle u v w := by
    by_cases huw : u = w
    · subst huw
      simp only [↓reduceIte]
      refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity
    · by_cases huv : u = v
      · subst huv; simp [huw]
      · by_cases hvw : v = w
        · subst hvw; simp [huw]
        · simp only [huw, huv, hvw, ↓reduceIte]
          linarith [abs_sub_le u.val v.val w.val]
  eq_of_dist_eq_zero {u v} h := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h
    linarith [abs_nonneg (u.val - v.val)]

/-- Definitional formula for distance in `Metric.ShiftedReal`. -/
theorem ShiftedReal.dist_def (u v : ShiftedReal) :
    dist u v = if u = v then 0 else 1 + |u.val - v.val| := rfl

/-- Off-diagonal distance formula in `Metric.ShiftedReal`. -/
@[simp, grind =]
theorem ShiftedReal.dist_of_ne {u v : ShiftedReal} (h : u ≠ v) :
    dist u v = 1 + |u.val - v.val| := by
  simp [ShiftedReal.dist_def, h]

/-- In `Metric.ShiftedReal`, the open unit ball centered at `u` is the singleton `{u}`. -/
@[simp]
theorem ShiftedReal.ball_one (u : ShiftedReal) : ball u 1 = {u} := by
  ext v
  simp only [mem_ball, ShiftedReal.dist_def, mem_singleton_iff]
  by_cases h : v = u
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false, not_lt]
    linarith [abs_nonneg (v.val - u.val)]

/-- Every singleton in `Metric.ShiftedReal` is open. -/
theorem ShiftedReal.isOpen_singleton (u : ShiftedReal) : IsOpen ({u} : Set ShiftedReal) := by
  rw [← ShiftedReal.ball_one u]
  exact isOpen_ball

/-- `Metric.ShiftedReal` carries the discrete topology. -/
instance instDiscreteTopologyShiftedReal : DiscreteTopology ShiftedReal :=
  discreteTopology_iff_isOpen_singleton.mpr ShiftedReal.isOpen_singleton

/-- `Metric.ShiftedReal` is not a round metric space. -/
theorem not_isRound_shiftedReal : ¬ IsRound ShiftedReal :=
  not_isRound_of_isOpen_singleton (ShiftedReal.isOpen_singleton ⟨0⟩)

/-- `Metric.ShiftedReal` is not a sleek metric space. -/
theorem not_isSleek_shiftedReal : ¬ IsSleek ShiftedReal :=
  not_isSleek_of_isOpen_singleton (ShiftedReal.isOpen_singleton ⟨0⟩)

/-- Counterexample showing that a surjection `f : X → Y` between nontrivial metric spaces
satisfying `dist x z > dist x y → dist (f x) (f z) > dist (f x) (f y)` with `X` sleek need not make
`Y` sleek when `Y` is allowed to have isolated points (`X = ℝ`, `Y = ShiftedReal`). -/
theorem not_forall_isSleek_of_surjective_dist_gt_imp :
    ∃ (X Y : Type) (mX : MetricSpace X) (mY : MetricSpace Y),
      @Nontrivial X ∧ @Nontrivial Y ∧
      ∃ f : X → Y, Function.Surjective f ∧
        (∀ x y z : X, @dist X mX.toDist x z > @dist X mX.toDist x y →
          @dist Y mY.toDist (f x) (f z) > @dist Y mY.toDist (f x) (f y)) ∧
        @IsSleek X mX ∧ ¬ @IsSleek Y mY := by
  refine ⟨ℝ, ShiftedReal, inferInstance, inferInstance, inferInstance, inferInstance,
    ShiftedReal.mk, fun u ↦ ⟨u.val, rfl⟩, ?_, inferInstance, not_isSleek_shiftedReal⟩
  intro x y z hgt
  change dist x y < dist x z at hgt
  rw [Real.dist_eq, Real.dist_eq] at hgt
  have hxz : ShiftedReal.mk x ≠ ShiftedReal.mk z := by
    intro h
    have heq : x = z := congrArg ShiftedReal.val h
    subst heq
    rw [sub_self, abs_zero] at hgt
    linarith [abs_nonneg (x - y)]
  change dist (ShiftedReal.mk x) (ShiftedReal.mk y) < dist (ShiftedReal.mk x) (ShiftedReal.mk z)
  rw [ShiftedReal.dist_of_ne hxz]
  by_cases hxy : x = y
  · subst hxy
    rw [dist_self]
    linarith [abs_nonneg (x - z)]
  · have hxy' : ShiftedReal.mk x ≠ ShiftedReal.mk y := fun h ↦ hxy (congrArg ShiftedReal.val h)
    rw [ShiftedReal.dist_of_ne hxy']
    linarith

section RepairedSleekSurjections

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- If `f : X → Y` is a continuous surjection between metric spaces satisfying
`dist x z > dist x y → dist (f x) (f z) > dist (f x) (f y)` and `X` is sleek, then `Y` is sleek. -/
theorem isSleek_of_continuous_surjective_dist_gt_imp {f : X → Y} (hcont : Continuous f)
    (hf : Function.Surjective f)
    (hord : ∀ x y z : X, dist x z > dist x y → dist (f x) (f z) > dist (f x) (f y))
    [IsSleek X] : IsSleek Y := by
  rw [isSleek_iff_forall_ne_accPt_compl_closedBall]
  intro u v huv
  obtain ⟨x, rfl⟩ := hf u
  obtain ⟨x', rfl⟩ := hf v
  have hxx' : x ≠ x' := fun h ↦ huv (congrArg f h)
  obtain ⟨z, hz_tendsto, hz_gt⟩ := IsSleek.exists_seq_tendsto_and_dist_gt hxx'
  have h_tendsto_f : Tendsto (f ∘ z) atTop (𝓝 (f x')) := (hcont.tendsto x').comp hz_tendsto
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h_tendsto_f hU)
  have hgtN : dist (f x) (f (z N)) > dist (f x) (f x') := hord x x' (z N) (hz_gt N)
  refine ⟨f (z N), ⟨hN N le_rfl, ?_⟩, ?_⟩
  · rw [mem_compl_iff, mem_closedBall', not_le]
    exact hgtN
  · intro heq
    rw [heq] at hgtN
    exact lt_irrefl _ hgtN

/-- If `Y` has no isolated points (`∀ y : Y, AccPt y ⊤`) and `f : X → Y` is a surjection
satisfying `dist x z > dist x y → dist (f x) (f z) > dist (f x) (f y)` with `X` sleek, then `Y`
is sleek. -/
theorem isSleek_of_surjective_dist_gt_imp (hY : ∀ y : Y, AccPt y ⊤) {f : X → Y}
    (hf : Function.Surjective f)
    (hord : ∀ x y z : X, dist x z > dist x y → dist (f x) (f z) > dist (f x) (f y))
    [IsSleek X] : IsSleek Y :=
  isSleek_of_continuous_surjective_dist_gt_imp
    (continuous_of_surjective_dist_lt_imp hY hf fun x y z hlt ↦ hord x z y hlt) hf hord

end RepairedSleekSurjections

/-! ### Equivalent Metrics, Bounded Metrics, Surjective Isometries, and Gauge Metrics -/

/-- If `m₁` and `m₂` are topologically equivalent metrics on `X` such that `m₂` preserves strict
radial distance inequalities of `m₁`, and `m₁` is sleek, then `m₂` is sleek. -/
theorem isSleek_of_equiv_dist_lt_imp {X : Type*} (m₁ m₂ : MetricSpace X)
    (heq : m₂.toUniformSpace.toTopologicalSpace = m₁.toUniformSpace.toTopologicalSpace)
    (hord : ∀ x y z : X, @dist X m₁.toDist x z < @dist X m₁.toDist x y →
      @dist X m₂.toDist x z < @dist X m₂.toDist x y)
    (hs : @IsSleek X m₁) : @IsSleek X m₂ := by
  have hcont : @Continuous X X m₁.toUniformSpace.toTopologicalSpace
      m₂.toUniformSpace.toTopologicalSpace id := by
    rw [heq]
    exact @continuous_id X m₁.toUniformSpace.toTopologicalSpace
  exact @isSleek_of_continuous_surjective_dist_gt_imp X X m₁ m₂ id hcont Function.surjective_id
    (fun x y z hgt ↦ hord x z y hgt) hs

/-- If `m₁` and `m₂` are topologically equivalent metrics on `X` such that `m₂` preserves strict
radial distance inequalities of `m₁`, and `m₁` is round, then `m₂` is round. -/
theorem isRound_of_equiv_dist_lt_imp {X : Type*} (m₁ m₂ : MetricSpace X)
    (heq : m₂.toUniformSpace.toTopologicalSpace = m₁.toUniformSpace.toTopologicalSpace)
    (hord : ∀ x y z : X, @dist X m₁.toDist x z < @dist X m₁.toDist x y →
      @dist X m₂.toDist x z < @dist X m₂.toDist x y)
    (hr : @IsRound X m₁) : @IsRound X m₂ := by
  have hcont : @Continuous X X m₁.toUniformSpace.toTopologicalSpace
      m₂.toUniformSpace.toTopologicalSpace id := by
    rw [heq]
    exact @continuous_id X m₁.toUniformSpace.toTopologicalSpace
  exact @isRound_of_continuous_surjective_dist_lt_imp X X m₁ m₂ id hcont Function.surjective_id
    hord hr

section BoundedAndIsometries

/-- For any sleek metric space `X`, the equivalent bounded metric `d / (1 + d)` on `X` is sleek. -/
theorem isSleek_boundedShrinkMetricSpace {X : Type*} [MetricSpace X] [IsSleek X] :
    @IsSleek X (boundedShrinkMetricSpace X) :=
  isSleek_of_equiv_dist_lt_imp ‹MetricSpace X› (boundedShrinkMetricSpace X)
    (boundedShrinkMetricSpace_toTopologicalSpace X)
    (fun x y z hlt ↦ by
      rw [boundedShrinkMetricSpace_dist, boundedShrinkMetricSpace_dist, boundedShrinkDist_lt_iff]
      exact hlt)
    ‹IsSleek X›

/-- Every sleek metric space admits a topologically equivalent bounded sleek metric. -/
theorem exists_equiv_bounded_isSleek {X : Type*} [m₀ : MetricSpace X] [IsSleek X] :
    ∃ m : MetricSpace X,
      m.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace ∧
      @Bornology.IsBounded X m.toBornology Set.univ ∧ @IsSleek X m :=
  ⟨boundedShrinkMetricSpace X, boundedShrinkMetricSpace_toTopologicalSpace X,
    isBounded_univ_boundedShrinkMetricSpace, isSleek_boundedShrinkMetricSpace⟩

/-- For any round metric space `X`, the equivalent bounded metric `d / (1 + d)` on `X` is round. -/
theorem isRound_boundedShrinkMetricSpace {X : Type*} [MetricSpace X] [IsRound X] :
    @IsRound X (boundedShrinkMetricSpace X) :=
  isRound_of_equiv_dist_lt_imp ‹MetricSpace X› (boundedShrinkMetricSpace X)
    (boundedShrinkMetricSpace_toTopologicalSpace X)
    (fun x y z hlt ↦ by
      rw [boundedShrinkMetricSpace_dist, boundedShrinkMetricSpace_dist, boundedShrinkDist_lt_iff]
      exact hlt)
    ‹IsRound X›

/-- Every round metric space admits a topologically equivalent bounded round metric. -/
theorem exists_equiv_bounded_isRound {X : Type*} [m₀ : MetricSpace X] [IsRound X] :
    ∃ m : MetricSpace X,
      m.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace ∧
      @Bornology.IsBounded X m.toBornology Set.univ ∧ @IsRound X m :=
  ⟨boundedShrinkMetricSpace X, boundedShrinkMetricSpace_toTopologicalSpace X,
    isBounded_univ_boundedShrinkMetricSpace, isRound_boundedShrinkMetricSpace⟩

/-- A global (surjective) isometry `f : X → Y` between metric spaces preserves and reflects
sleekness. -/
theorem isSleek_iff_of_surjective_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf_surj : Function.Surjective f) (hf_iso : Isometry f) :
    IsSleek X ↔ IsSleek Y :=
  IsometryEquiv.isSleek_iff
    { Equiv.ofBijective f ⟨hf_iso.injective, hf_surj⟩ with isometry_toFun := hf_iso }

/-- A global (surjective) isometry `f : X → Y` between metric spaces preserves and reflects
roundness. -/
theorem isRound_iff_of_surjective_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf_surj : Function.Surjective f) (hf_iso : Isometry f) :
    IsRound X ↔ IsRound Y :=
  IsometryEquiv.isRound_iff
    { Equiv.ofBijective f ⟨hf_iso.injective, hf_surj⟩ with isometry_toFun := hf_iso }

end BoundedAndIsometries

section GaugeAndLogMetric

/-- If `φ : ℝ → ℝ` is strictly increasing on `[0, ∞)` and `m₂` is a topologically equivalent
metric on a sleek metric space `X` satisfying `dist_{m₂} x y = φ (dist x y)`, then `m₂` is sleek. -/
theorem isSleek_of_equiv_strictMonoOn_comp {X : Type*} [m₁ : MetricSpace X] [IsSleek X]
    (m₂ : MetricSpace X)
    (heq : m₂.toUniformSpace.toTopologicalSpace = m₁.toUniformSpace.toTopologicalSpace)
    {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Ici 0))
    (hdist : ∀ x y : X, @dist X m₂.toDist x y = φ (@dist X m₁.toDist x y)) : @IsSleek X m₂ :=
  isSleek_of_equiv_dist_lt_imp m₁ m₂ heq
    (fun x y z hlt ↦ by
      rw [hdist x z, hdist x y]
      exact hφ (mem_Ici.mpr (@dist_nonneg X m₁.toPseudoMetricSpace x z))
        (mem_Ici.mpr (@dist_nonneg X m₁.toPseudoMetricSpace x y)) hlt)
    ‹@IsSleek X m₁›

/-- If `φ : ℝ → ℝ` is strictly increasing on `[0, ∞)` and `m₂` is a topologically equivalent
metric on a round metric space `X` satisfying `dist_{m₂} x y = φ (dist x y)`, then `m₂` is round. -/
theorem isRound_of_equiv_strictMonoOn_comp {X : Type*} [m₁ : MetricSpace X] [IsRound X]
    (m₂ : MetricSpace X)
    (heq : m₂.toUniformSpace.toTopologicalSpace = m₁.toUniformSpace.toTopologicalSpace)
    {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Ici 0))
    (hdist : ∀ x y : X, @dist X m₂.toDist x y = φ (@dist X m₁.toDist x y)) : @IsRound X m₂ :=
  isRound_of_equiv_dist_lt_imp m₁ m₂ heq
    (fun x y z hlt ↦ by
      rw [hdist x z, hdist x y]
      exact hφ (mem_Ici.mpr (@dist_nonneg X m₁.toPseudoMetricSpace x z))
        (mem_Ici.mpr (@dist_nonneg X m₁.toPseudoMetricSpace x y)) hlt)
    ‹@IsRound X m₁›

/-- Counterexample showing that for a strictly increasing function `φ : ℝ → ℝ` mapping `[0, ∞)` into
`[0, ∞)` such that `φ ∘ dist` is a metric on a nontrivial sleek metric space `X`, the composite
metric `φ ∘ dist` need not be sleek when `φ` is discontinuous at `0` (`X = ℝ`,
`φ t = 1 + t` for `t > 0` and `φ t = 0` for `t ≤ 0`). -/
theorem not_forall_isSleek_of_strictMonoOn_comp :
    ∃ (X : Type) (m₁ m₂ : MetricSpace X) (φ : ℝ → ℝ),
      @Nontrivial X ∧
      Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧
      StrictMonoOn φ (Set.Ici 0) ∧
      (∀ x y : X, @Dist.dist X m₂.toDist x y = φ (@Dist.dist X m₁.toDist x y)) ∧
      @IsSleek X m₁ ∧ ¬ @IsSleek X m₂ := by
  let m₁ : MetricSpace ℝ := inferInstance
  have hs₁ : @IsSleek ℝ m₁ := inferInstance
  let m₂ : MetricSpace ℝ :=
    MetricSpace.induced ShiftedReal.mk (fun _ _ h ↦ congrArg ShiftedReal.val h)
      instMetricSpaceShiftedReal
  let φ : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else 1 + t
  refine ⟨ℝ, m₁, m₂, φ, inferInstance, ?_, ?_, ?_, hs₁, ?_⟩
  · intro t ht
    change 0 ≤ if t ≤ 0 then 0 else 1 + t
    split_ifs <;> linarith [mem_Ici.mp ht]
  · intro a ha b _ hab
    change (if a ≤ 0 then 0 else 1 + a) < if b ≤ 0 then 0 else 1 + b
    have hb_pos : 0 < b := (mem_Ici.mp ha).trans_lt hab
    split_ifs <;> linarith
  · intro x y
    change @dist ShiftedReal instMetricSpaceShiftedReal.toDist
        (ShiftedReal.mk x) (ShiftedReal.mk y) =
      if @dist ℝ m₁.toDist x y ≤ 0 then 0 else 1 + @dist ℝ m₁.toDist x y
    rw [ShiftedReal.dist_def, Real.dist_eq]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hmk : ShiftedReal.mk x ≠ ShiftedReal.mk y := fun h ↦ hxy (congrArg ShiftedReal.val h)
      have habs : ¬ |x - y| ≤ 0 := not_le.mpr (abs_pos.mpr (sub_ne_zero.mpr hxy))
      simp [hmk, habs]
  · have hiso : @Isometry ℝ ShiftedReal m₂.toPseudoEMetricSpace
        instMetricSpaceShiftedReal.toPseudoEMetricSpace ShiftedReal.mk :=
      @Isometry.of_dist_eq ℝ ShiftedReal m₂.toPseudoMetricSpace
        instMetricSpaceShiftedReal.toPseudoMetricSpace ShiftedReal.mk fun _ _ ↦ rfl
    have hiff : @IsSleek ℝ m₂ ↔ IsSleek ShiftedReal :=
      @isSleek_iff_of_surjective_isometry ℝ ShiftedReal m₂ instMetricSpaceShiftedReal
        ShiftedReal.mk (fun u ↦ ⟨u.val, rfl⟩) hiso
    exact fun hs ↦ not_isSleek_shiftedReal (hiff.mp hs)

/-- If `φ : ℝ → ℝ` is strictly increasing on `[0, ∞)` and right-continuous at `0`, then any metric
`m₂` on `X` satisfying `dist_{m₂} x y = φ (dist x y)` induces the same topology as the ambient
metric `m₁` on `X`. -/
theorem toTopologicalSpace_eq_of_continuousWithinAt_zero_strictMonoOn_comp {X : Type*}
    [m₁ : MetricSpace X] (m₂ : MetricSpace X) {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.Ici 0))
    (hcont : ContinuousWithinAt φ (Set.Ici 0) 0)
    (hcomp : ∀ x y : X, @Dist.dist X m₂.toDist x y = φ (@Dist.dist X m₁.toDist x y)) :
    m₂.toUniformSpace.toTopologicalSpace = m₁.toUniformSpace.toTopologicalSpace := by
  have hφ0 (x : X) : φ 0 = 0 := by
    have hxx := hcomp x x
    rw [@dist_self X m₂.toPseudoMetricSpace, @dist_self X m₁.toPseudoMetricSpace] at hxx
    exact hxx.symm
  refine TopologicalSpace.ext_iff.mpr fun s ↦ ?_
  rw [@Metric.isOpen_iff X m₂.toPseudoMetricSpace, @Metric.isOpen_iff X m₁.toPseudoMetricSpace]
  constructor
  · intro hs x hxs
    obtain ⟨ε, hε, hεs⟩ := hs x hxs
    obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
    refine ⟨δ, hδ, fun y hy ↦ hεs ?_⟩
    rw [@mem_ball X m₁.toPseudoMetricSpace] at hy
    rw [@mem_ball X m₂.toPseudoMetricSpace, hcomp y x]
    have ht0 : 0 ≤ @dist X m₁.toDist y x := @dist_nonneg X m₁.toPseudoMetricSpace y x
    have ht_dist : dist (@dist X m₁.toDist y x) 0 < δ := by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
    have hlt := hδφ (mem_Ici.mpr ht0) ht_dist
    rw [hφ0 x, Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans_lt hlt
  · intro hs x hxs
    obtain ⟨δ, hδ, hδs⟩ := hs x hxs
    have hφδ : 0 < φ δ := by
      have hlt := hφ (mem_Ici.mpr le_rfl) (mem_Ici.mpr hδ.le) hδ
      rwa [hφ0 x] at hlt
    refine ⟨φ δ, hφδ, fun y hy ↦ hδs ?_⟩
    rw [@mem_ball X m₂.toPseudoMetricSpace, hcomp y x] at hy
    rw [@mem_ball X m₁.toPseudoMetricSpace]
    by_contra! hle
    exact hy.not_ge
      (hφ.monotoneOn (mem_Ici.mpr hδ.le)
        (mem_Ici.mpr (@dist_nonneg X m₁.toPseudoMetricSpace y x)) hle)

/-- If `φ : ℝ → ℝ` is strictly increasing on `[0, ∞)` and right-continuous at `0`, and `m₂` is a
metric on a sleek metric space `X` satisfying `dist_{m₂} x y = φ (dist x y)`, then `m₂` is sleek. -/
theorem isSleek_of_continuousWithinAt_zero_strictMonoOn_comp {X : Type*} [m₁ : MetricSpace X]
    [IsSleek X] (m₂ : MetricSpace X) {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.Ici 0))
    (hcont : ContinuousWithinAt φ (Set.Ici 0) 0)
    (hcomp : ∀ x y : X, @Dist.dist X m₂.toDist x y = φ (@Dist.dist X m₁.toDist x y)) :
    @IsSleek X m₂ :=
  @isSleek_of_equiv_strictMonoOn_comp X m₁ ‹_› m₂
    (@toTopologicalSpace_eq_of_continuousWithinAt_zero_strictMonoOn_comp X m₁ m₂ φ hφ hcont hcomp)
    φ hφ hcomp

/-- If `φ : ℝ → ℝ` is strictly increasing on `[0, ∞)` and right-continuous at `0`, and `m₂` is a
metric on a round metric space `X` satisfying `dist_{m₂} x y = φ (dist x y)`, then `m₂` is round. -/
theorem isRound_of_continuousWithinAt_zero_strictMonoOn_comp {X : Type*} [m₁ : MetricSpace X]
    [IsRound X] (m₂ : MetricSpace X) {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.Ici 0))
    (hcont : ContinuousWithinAt φ (Set.Ici 0) 0)
    (hcomp : ∀ x y : X, @Dist.dist X m₂.toDist x y = φ (@Dist.dist X m₁.toDist x y)) :
    @IsRound X m₂ :=
  @isRound_of_equiv_strictMonoOn_comp X m₁ ‹_› m₂
    (@toTopologicalSpace_eq_of_continuousWithinAt_zero_strictMonoOn_comp X m₁ m₂ φ hφ hcont hcomp)
    φ hφ hcomp

/-- The logarithmic distance transformation `Real.log (1 + dist x y)` associated to a distance
function. -/
noncomputable def logOneAddDist {X : Type*} [Dist X] (x y : X) : ℝ :=
  Real.log (1 + dist x y)

/-- Definitional unfolding of `Metric.logOneAddDist`. -/
theorem logOneAddDist_def {X : Type*} [Dist X] (x y : X) :
    logOneAddDist x y = Real.log (1 + dist x y) := rfl

section LogOneAddPseudo

variable {X : Type*} [PseudoMetricSpace X]

/-- Self-distance vanishes under `Metric.logOneAddDist`. -/
@[simp, grind =]
theorem logOneAddDist_self (x : X) : logOneAddDist x x = 0 := by
  simp [logOneAddDist]

/-- Symmetry of `Metric.logOneAddDist`. -/
theorem logOneAddDist_comm (x y : X) : logOneAddDist x y = logOneAddDist y x := by
  simp [logOneAddDist, dist_comm]

/-- Nonnegativity of `Metric.logOneAddDist`. -/
@[simp]
theorem logOneAddDist_nonneg (x y : X) : 0 ≤ logOneAddDist x y :=
  Real.log_nonneg (by linarith [dist_nonneg (x := x) (y := y)])

/-- Pointwise dominance `Metric.logOneAddDist x y ≤ dist x y`. -/
theorem logOneAddDist_le_dist (x y : X) : logOneAddDist x y ≤ dist x y := by
  have hpos : 0 < 1 + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  linarith [Real.log_le_sub_one_of_pos hpos, logOneAddDist_def x y]

/-- Strict order preservation of `Metric.logOneAddDist`. -/
@[simp, grind =]
theorem logOneAddDist_lt_iff {x y z w : X} :
    logOneAddDist x y < logOneAddDist z w ↔ dist x y < dist z w := by
  have h1 : 0 < 1 + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  have h2 : 0 < 1 + dist z w := by linarith [dist_nonneg (x := z) (y := w)]
  rw [logOneAddDist, logOneAddDist, Real.log_lt_log_iff h1 h2, add_lt_add_iff_left]

/-- Non-strict order preservation of `Metric.logOneAddDist`. -/
@[simp, grind =]
theorem logOneAddDist_le_iff {x y z w : X} :
    logOneAddDist x y ≤ logOneAddDist z w ↔ dist x y ≤ dist z w := by
  have h1 : 0 < 1 + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  have h2 : 0 < 1 + dist z w := by linarith [dist_nonneg (x := z) (y := w)]
  rw [logOneAddDist, logOneAddDist, Real.log_le_log_iff h1 h2, add_le_add_iff_left]

/-- Triangle inequality for `Metric.logOneAddDist`. -/
theorem logOneAddDist_triangle (x y z : X) :
    logOneAddDist x z ≤ logOneAddDist x y + logOneAddDist y z := by
  have hxy : 0 ≤ dist x y := dist_nonneg
  have hyz : 0 ≤ dist y z := dist_nonneg
  have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  have d1 : 0 < 1 + dist x z := by linarith [dist_nonneg (x := x) (y := z)]
  have d2 : 0 < 1 + dist x y := by linarith
  have d3 : 0 < 1 + dist y z := by linarith
  rw [logOneAddDist, logOneAddDist, logOneAddDist, ← Real.log_mul d2.ne' d3.ne']
  exact Real.log_le_log d1 (by nlinarith [mul_nonneg hxy hyz])

end LogOneAddPseudo

section LogOneAddMetric

variable {X : Type*} [MetricSpace X]

/-- `Metric.logOneAddDist x y = 0` if and only if `x = y`. -/
@[simp, grind =]
theorem logOneAddDist_eq_zero {x y : X} : logOneAddDist x y = 0 ↔ x = y := by
  have hpos : 0 < 1 + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact logOneAddDist_self x⟩
  have hone : 1 + dist x y = 1 := Real.eq_one_of_pos_of_log_eq_zero hpos h
  exact dist_eq_zero.mp (by linarith)

/-- `0 < Metric.logOneAddDist x y` if and only if `x ≠ y`. -/
@[simp, grind =]
theorem logOneAddDist_pos {x y : X} : 0 < logOneAddDist x y ↔ x ≠ y := by
  rw [logOneAddDist, Real.log_pos_iff (by linarith [dist_nonneg (x := x) (y := y)])]
  exact ⟨fun h ↦ dist_pos.mp (by linarith), fun h ↦ by linarith [dist_pos.mpr h]⟩

variable (X) in
/-- The equivalent metric space structure on `X` with logarithmic distance
`Real.log (1 + dist x y)`, sharing the exact `UniformSpace` and `TopologicalSpace` of `X`. -/
@[instance_reducible]
noncomputable def logOneAddMetricSpace : MetricSpace X where
  dist := logOneAddDist
  dist_self := logOneAddDist_self
  dist_comm := logOneAddDist_comm
  dist_triangle := logOneAddDist_triangle
  edist x y := ENNReal.ofReal (logOneAddDist x y)
  edist_dist _ _ := rfl
  toUniformSpace := ‹MetricSpace X›.toUniformSpace
  uniformity_dist := by
    rw [PseudoMetricSpace.uniformity_dist]
    refine le_antisymm (le_iInf₂ fun ε hε ↦ ?_) (le_iInf₂ fun δ hδ ↦ ?_)
    · exact iInf₂_le_of_le ε hε (principal_mono.mpr fun p hp ↦
        (logOneAddDist_le_dist p.1 p.2).trans_lt hp)
    · have hlogδ : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
      refine iInf₂_le_of_le (Real.log (1 + δ)) hlogδ (principal_mono.mpr fun p hp ↦ ?_)
      have h1 : 0 < 1 + dist p.1 p.2 := by linarith [dist_nonneg (x := p.1) (y := p.2)]
      have h2 : 0 < 1 + δ := by linarith
      rw [mem_ofPred_eq, logOneAddDist, Real.log_lt_log_iff h1 h2] at hp
      rw [mem_ofPred_eq]
      linarith
  eq_of_dist_eq_zero h := logOneAddDist_eq_zero.mp h

/-- Evaluation of `dist` in `Metric.logOneAddMetricSpace X`. -/
@[simp, grind =]
theorem logOneAddMetricSpace_dist (x y : X) :
    @Dist.dist X (logOneAddMetricSpace X).toDist x y = logOneAddDist x y := rfl

variable (X) in
/-- `Metric.logOneAddMetricSpace X` shares the ambient `UniformSpace` of `X`. -/
@[simp, grind =]
theorem logOneAddMetricSpace_toUniformSpace :
    (logOneAddMetricSpace X).toUniformSpace = ‹MetricSpace X›.toUniformSpace := rfl

variable (X) in
/-- `Metric.logOneAddMetricSpace X` shares the ambient `TopologicalSpace` of `X`. -/
@[simp, grind =]
theorem logOneAddMetricSpace_toTopologicalSpace :
    (logOneAddMetricSpace X).toUniformSpace.toTopologicalSpace =
      ‹MetricSpace X›.toUniformSpace.toTopologicalSpace := rfl

private lemma strictMonoOn_log_one_add : StrictMonoOn (fun t : ℝ ↦ Real.log (1 + t)) (Ici 0) :=
  fun _ ha _ _ hab ↦ Real.log_lt_log (by linarith [mem_Ici.mp ha]) (by linarith)

/-- For any sleek metric space `X`, the equivalent logarithmic metric `Real.log (1 + dist x y)` on
`X` is sleek. -/
theorem isSleek_logOneAddMetricSpace [IsSleek X] : @IsSleek X (logOneAddMetricSpace X) :=
  isSleek_of_equiv_strictMonoOn_comp (logOneAddMetricSpace X)
    (logOneAddMetricSpace_toTopologicalSpace X) strictMonoOn_log_one_add
    fun x y ↦ (logOneAddMetricSpace_dist x y).trans (logOneAddDist_def x y)

/-- For any round metric space `X`, the equivalent logarithmic metric `Real.log (1 + dist x y)` on
`X` is round. -/
theorem isRound_logOneAddMetricSpace [IsRound X] : @IsRound X (logOneAddMetricSpace X) :=
  isRound_of_equiv_strictMonoOn_comp (logOneAddMetricSpace X)
    (logOneAddMetricSpace_toTopologicalSpace X) strictMonoOn_log_one_add
    fun x y ↦ (logOneAddMetricSpace_dist x y).trans (logOneAddDist_def x y)

end LogOneAddMetric

end GaugeAndLogMetric

end Metric

end Papers.arxiv_2108_11203

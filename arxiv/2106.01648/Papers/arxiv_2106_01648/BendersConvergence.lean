module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mina Roohnavazfar, Seyed Hamid Reza
   Pasandideh, "Decomposition Algorithm for the Multi-Trip Single Vehicle Routing Problem with
   AND-type Precedence Constraints", arXiv:2106.01648, https://arxiv.org/abs/2106.01648.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.Benders.IntegerLShaped
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Papers.arxiv_2106_01648.CircleBenchmark

/-!
# Exact LBBD Finite Convergence and Heuristic Master-Gap Optimality Guarantees

This module formalizes the iteration-level convergence theory of Logic-Based Benders Decomposition
(LBBD) for the Multi-Trip Single Vehicle Routing Problem with AND-Type Precedence Constraints,
together with the percentage relative optimality gap and the quality guarantee for the heuristic
`LBBD3` variant in which the master problem terminates within a prescribed relative optimality gap,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_01648.iterSubproblemBound`,
  `Papers.arxiv_2106_01648.IsValidTightCutScheme`,
  `Papers.arxiv_2106_01648.integerLShapedTripCut`,
  `Papers.arxiv_2106_01648.isValidTightCutScheme_integerLShapedTripCut`:
  total sequencing-subproblem upper bound `∑ r, clusterOptimalCost I (masterCluster x r)`, valid
  tight trip-cut schemes, and their concrete Laporte–Louveaux instantiation on every well-formed
  routing instance.
- `Papers.arxiv_2106_01648.accumulatedCuts`, `Papers.arxiv_2106_01648.incumbentUpperBound`:
  monotone accumulated Benders cut families and antitone incumbent upper bounds across iterations.
- `Papers.arxiv_2106_01648.zMaster_le_iterSubproblemBound_of_isMin`,
  `Papers.arxiv_2106_01648.not_iterSubproblemBound_lt_sum_sigma_of_isMin`,
  `Papers.arxiv_2106_01648.exact_optimality_of_iterSubproblemBound_le_zMaster`,
  `Papers.arxiv_2106_01648.exact_optimality_of_sum_sigma_eq_iterSubproblemBound`,
  `Papers.arxiv_2106_01648.master_assign_ne_of_lt_before_termination`,
  `Papers.arxiv_2106_01648.master_assign_ne_of_lt_incumbentUpperBound`:
  complete three-case termination and non-repetition analysis for master-subproblem iterations.
- `Papers.arxiv_2106_01648.IsExactLbbdTrajectory`,
  `Papers.arxiv_2106_01648.exactLbbd_bounds_and_monotone`,
  `Papers.arxiv_2106_01648.finite_masterAssignment_x`,
  `Papers.arxiv_2106_01648.ncard_masterAssignment_x_le`,
  `Papers.arxiv_2106_01648.exactLbbd_finite_convergence`,
  `Papers.arxiv_2106_01648.exists_exactLbbdTrajectory_integerLShaped`,
  `Papers.arxiv_2106_01648.exists_nontrivial_exactLbbdTrajectory_circleInstance`,
  `Papers.arxiv_2106_01648.exists_exactLbbdTrajectory_of_cutFn_from_step0`,
  `Papers.arxiv_2106_01648.exists_exactLbbdTrajectory_of_cutFn`:
  monotone lower- and upper-bound sandwiching, binary assignment cardinality bound
  `2 ^ ((n + 1) * I.maxTrips)`, finite exact convergence, general trajectory existence for
  integer L-shaped and arbitrary lower-bound cut functionals, and a multi-iteration benchmark
  trajectory on `circleInstance`.
- `Papers.arxiv_2106_01648.optimalityGapPercent`,
  `Papers.arxiv_2106_01648.lbbd3_relative_gap_guarantee`,
  `Papers.arxiv_2106_01648.lbbd3_five_percent_guarantee`,
  `Papers.arxiv_2106_01648.exists_lbbd3_master_gt_optimalRoutingCost_circleInstance`:
  percentage relative optimality gap `100 * ((ub - lb) / ub)`, worst-case incumbent gap guarantee
  under `ε`-approximate master termination (`LBBD3`), `5%` specialization, and concrete verification
  on `circleInstance` that an `LBBD3` master objective within `5%` of the master optimum can
  strictly exceed `optimalRoutingCost circleInstance` while satisfying the scaled lower bound.

## Source correspondence

- `arXiv:2106.01648v1`, `manuscript.tex`:
  - Section 4 (``, lines 548–552): master lower bounds, subproblem upper bounds,
    cut-driven exclusion of suboptimal master assignments, and convergence or early stopping.
  - Section 4.3 (``, Theorem 1 proof, lines 760–774, ``,
    ``): three-way comparison between `∑_r σ_r^l` and `∑_r Z_{SP(r)}^l` and
    elimination of repeated suboptimal master allocations.
  - Section 5 and Section 5.2 (``, ``,
    ``, lines 898–924): exact zero-gap termination of `LBBD1`/`LBBD2`,
    `5%`-gap master stopping rule of `LBBD3`, loss of the unscaled master lower-bound property, and
    preservation of the `5%` solution-quality bound.

## Formalization Notes

- In the proof of Theorem 1 (Section 4.3, line 762), the first case `∑_r σ_r^l > ∑_r Z_{SP(r)}^l`
  cannot arise when the master problem is solved to global optimality over valid optimality cuts,
  since `∑_r σ_r ≤ zMaster ≤ optimalRoutingCost I ≤ iterSubproblemBound I x`
  (`zMaster_le_iterSubproblemBound_of_isMin`, `not_iterSubproblemBound_lt_sum_sigma_of_isMin`). By
  contrast, when the master MIP stops within a positive optimality gap as in `LBBD3` (Section 5,
  line 901), `zMaster = ∑_r σ_r` can indeed strictly exceed `optimalRoutingCost I` while still
  certifying the prescribed relative optimality gap once `scheduleCost ≤ zMaster`
  (`lbbd3_five_percent_guarantee`, `exists_lbbd3_master_gt_optimalRoutingCost_circleInstance`).
-/

public section

namespace Papers.arxiv_2106_01648

/-! ### 1. Subproblem Upper Bounds, Valid Tight Trip-Cut Schemes, and Iteration State -/

/-- Total sequencing-subproblem travel cost `∑ r, clusterOptimalCost I (masterCluster x r)` induced
by a master node-to-trip allocation `x`. -/
noncomputable def iterSubproblemBound {n : ℕ} (I : RoutingInstance n)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) : ℝ :=
  ∑ r : Fin I.maxTrips, clusterOptimalCost I (masterCluster x r)
theorem iterSubproblemBound_def {n : ℕ} (I : RoutingInstance n)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) :
    iterSubproblemBound I x = ∑ r : Fin I.maxTrips, clusterOptimalCost I (masterCluster x r) := by
  rfl
@[simp, grind =] theorem iterSubproblemBound_apply {n : ℕ} (I : RoutingInstance n)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) :
    iterSubproblemBound I x = ∑ r : Fin I.maxTrips, clusterOptimalCost I (masterCluster x r) := by
  rfl

private lemma clusterOptimalCost_nonneg_of_mem_masterActiveDomain {n : ℕ} {I : RoutingInstance n}
    (hWF : IsWellFormedInstance I) {x : Fin (n + 1) → Fin I.maxTrips → ℝ}
    {u : Fin I.maxTrips → ℝ} (hDom : (x, u) ∈ masterActiveDomain I) (r : Fin I.maxTrips) :
    0 ≤ clusterOptimalCost I (masterCluster x r) := by
  rw [mem_masterActiveDomain_iff] at hDom
  rcases (isMasterAssignment_iff.mp hDom.1).2.1 r with hu0 | hu1
  · have hEmpty : masterCluster x r = ∅ := by
      ext i; simp only [mem_masterCluster_iff, Finset.notMem_empty, iff_false]
      linarith [(isMasterAssignment_iff.mp hDom.1).2.2.2.1 i r, hDom.1.nonneg_x i r]
    rw [hEmpty, clusterOptimalCost_empty]
  · have h0Mem : 0 ∈ masterCluster x r :=
      mem_masterCluster_iff.mpr (((isMasterAssignment_iff.mp hDom.1).2.2.1 r).trans hu1)
    have hNe := exists_isClusterTour_of_acyclic (isWellFormedInstance_iff.mp hWF).2.2.2.2.2.2
      h0Mem (hDom.2 r hu1)
    obtain ⟨route, _, hOpt, _⟩ := exists_optimal_clusterTour hNe
    exact hOpt ▸ tripCost_nonneg (isWellFormedInstance_iff.mp hWF).2.2.2.2.2.1 route

private lemma sum_sigma_and_zMaster_nonneg {n : ℕ} {I : RoutingInstance n}
    (hWF : IsWellFormedInstance I) {x : Fin (n + 1) → Fin I.maxTrips → ℝ}
    {y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ}
    {σ : Fin I.maxTrips → ℝ} {zMaster : ℝ}
    (hRel : IsRelaxedSubproblemFeasible I x y σ zMaster) :
    0 ≤ ∑ r, σ r ∧ 0 ≤ zMaster := by
  rw [isRelaxedSubproblemFeasible_iff] at hRel
  have hCostNN := (isWellFormedInstance_iff.mp hWF).2.2.2.2.2.1
  have hσNN : ∀ r, 0 ≤ σ r := fun r ↦ le_trans (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hCostNN i j) (hRel.2.1 i j r).1) (hRel.2.2.2.2.1 r)
  have hSum : 0 ≤ ∑ r, σ r := Finset.sum_nonneg fun r _ ↦ hσNN r
  exact ⟨hSum, le_trans hSum hRel.2.2.2.2.2⟩

/-- A trip-level optimality-cut generator `genCut` is valid and tight on `masterActiveDomain I`
when every cut `genCut xBar r` generated from `(xBar, uBar) ∈ masterActiveDomain I` is a valid
`IsTripOptimalityCut I` and enforces `clusterOptimalCost I (masterCluster xBar r) ≤ σ r` whenever
evaluated at the same assignment `xBar`. -/
def IsValidTightCutScheme {n : ℕ} (I : RoutingInstance n)
    (genCut : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → Prop) : Prop :=
  ∀ ⦃xBar : Fin (n + 1) → Fin I.maxTrips → ℝ⦄ ⦃uBar : Fin I.maxTrips → ℝ⦄,
    (xBar, uBar) ∈ masterActiveDomain I → ∀ r : Fin I.maxTrips,
      IsTripOptimalityCut I (genCut xBar r) ∧
        ∀ u σ, genCut xBar r xBar u σ → clusterOptimalCost I (masterCluster xBar r) ≤ σ r
theorem isValidTightCutScheme_def {n : ℕ} (I : RoutingInstance n)
    (genCut : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → Prop) :
    IsValidTightCutScheme I genCut =
      (∀ ⦃xBar : Fin (n + 1) → Fin I.maxTrips → ℝ⦄ ⦃uBar : Fin I.maxTrips → ℝ⦄,
        (xBar, uBar) ∈ masterActiveDomain I → ∀ r : Fin I.maxTrips,
          IsTripOptimalityCut I (genCut xBar r) ∧
            ∀ u σ, genCut xBar r xBar u σ →
              clusterOptimalCost I (masterCluster xBar r) ≤ σ r) := by rfl
@[simp, grind =] theorem isValidTightCutScheme_iff {n : ℕ} {I : RoutingInstance n}
    {genCut : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → Prop} :
    IsValidTightCutScheme I genCut ↔
      ∀ ⦃xBar : Fin (n + 1) → Fin I.maxTrips → ℝ⦄ ⦃uBar : Fin I.maxTrips → ℝ⦄,
        (xBar, uBar) ∈ masterActiveDomain I → ∀ r : Fin I.maxTrips,
          IsTripOptimalityCut I (genCut xBar r) ∧
            ∀ u σ, genCut xBar r xBar u σ →
              clusterOptimalCost I (masterCluster xBar r) ≤ σ r := by rfl

/-- Concrete Laporte–Louveaux integer L-shaped trip cut imposing
`Optimization.integerOptimalityCut (xBar · r) (clusterOptimalCost I (masterCluster xBar r)) 0
(x · r) ≤ σ r`. -/
noncomputable def integerLShapedTripCut {n : ℕ} (I : RoutingInstance n)
    (xBar : Fin (n + 1) → Fin I.maxTrips → ℝ) (r : Fin I.maxTrips) :
    (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) → Prop :=
  fun x _ σ ↦ Optimization.integerOptimalityCut (fun i ↦ xBar i r)
    (clusterOptimalCost I (masterCluster xBar r)) 0 (fun i ↦ x i r) ≤ σ r
theorem integerLShapedTripCut_def {n : ℕ} (I : RoutingInstance n)
    (xBar : Fin (n + 1) → Fin I.maxTrips → ℝ) (r : Fin I.maxTrips) :
    integerLShapedTripCut I xBar r = fun x _ σ ↦
      Optimization.integerOptimalityCut (fun i ↦ xBar i r)
        (clusterOptimalCost I (masterCluster xBar r)) 0 (fun i ↦ x i r) ≤ σ r := by rfl
@[simp, grind =] theorem integerLShapedTripCut_apply {n : ℕ} (I : RoutingInstance n)
    (xBar : Fin (n + 1) → Fin I.maxTrips → ℝ) (r : Fin I.maxTrips)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u σ : Fin I.maxTrips → ℝ) :
    integerLShapedTripCut I xBar r x u σ ↔
      Optimization.integerOptimalityCut (fun i ↦ xBar i r)
        (clusterOptimalCost I (masterCluster xBar r)) 0 (fun i ↦ x i r) ≤ σ r := by rfl

/-- On every well-formed routing instance, `integerLShapedTripCut I` is a valid and tight trip-cut
scheme on `masterActiveDomain I`. -/
theorem isValidTightCutScheme_integerLShapedTripCut {n : ℕ} {I : RoutingInstance n}
    (hWF : IsWellFormedInstance I) : IsValidTightCutScheme I (integerLShapedTripCut I) := by
  rw [isValidTightCutScheme_iff]; intro xBar uBar hDomBar r
  have hxBarBin : Optimization.IsBinaryVec (fun i ↦ xBar i r) :=
    Optimization.isBinaryVec_iff.mpr fun i ↦ (Optimization.isBinary_iff _).mpr
      ((isMasterAssignment_iff.mp (mem_masterActiveDomain_iff.mp hDomBar).1).1 i r)
  have hCostBarNN := clusterOptimalCost_nonneg_of_mem_masterActiveDomain hWF hDomBar r
  refine ⟨isTripOptimalityCut_iff.mpr fun x u σ hM hAct hLe ↦ ?_, fun u σ hCut ↦ ?_⟩
  · rw [integerLShapedTripCut_apply]
    have hxBin : Optimization.IsBinaryVec (fun i ↦ x i r) :=
      Optimization.isBinaryVec_iff.mpr fun i ↦
        (Optimization.isBinary_iff _).mpr ((isMasterAssignment_iff.mp hM).1 i r)
    by_cases hEq : (fun i ↦ x i r) = (fun i ↦ xBar i r)
    · have hClustEq : masterCluster x r = masterCluster xBar r := by
        ext i; simp [mem_masterCluster_iff, congrFun hEq i]
      rw [hEq, Optimization.integerOptimalityCut_self hxBarBin, ← hClustEq]; exact hLe r
    · have hCostXNN := clusterOptimalCost_nonneg_of_mem_masterActiveDomain hWF
        (mem_masterActiveDomain_iff.mpr ⟨hM, hAct⟩) r
      exact le_trans (Optimization.integerOptimalityCut_le_of_ne hxBarBin hxBin hEq hCostBarNN)
        (le_trans hCostXNN (hLe r))
  · rw [integerLShapedTripCut_apply, Optimization.integerOptimalityCut_self hxBarBin] at hCut
    exact hCut

/-- Set of trip-level Benders cuts accumulated strictly prior to iteration `t` along the master
assignment sequence `xSeq` under cut generator `genCut`. -/
def accumulatedCuts {n : ℕ} {I : RoutingInstance n}
    (genCut : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → Prop)
    (xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ) (t : ℕ) :
    Set ((Fin (n + 1) → Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) → Prop) :=
  {cut | ∃ s < t, ∃ r : Fin I.maxTrips, cut = genCut (xSeq s) r}
theorem accumulatedCuts_def {n : ℕ} {I : RoutingInstance n}
    (genCut : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → Prop)
    (xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ) (t : ℕ) :
    accumulatedCuts genCut xSeq t =
      {cut | ∃ s < t, ∃ r : Fin I.maxTrips, cut = genCut (xSeq s) r} := by rfl
@[simp, grind =] theorem mem_accumulatedCuts_iff {n : ℕ} {I : RoutingInstance n}
    {genCut : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → Prop}
    {xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ} {t : ℕ}
    {cut : (Fin (n + 1) → Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) → Prop} :
    cut ∈ accumulatedCuts genCut xSeq t ↔
      ∃ s < t, ∃ r : Fin I.maxTrips, cut = genCut (xSeq s) r := by rfl
@[simp] theorem accumulatedCuts_zero {n : ℕ} {I : RoutingInstance n}
    (genCut : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → Prop)
    (xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ) :
    accumulatedCuts genCut xSeq 0 = ∅ := by ext cut; simp

/-- Accumulated cut sets grow monotonically with the iteration counter `t`. -/
theorem accumulatedCuts_mono {n : ℕ} {I : RoutingInstance n}
    (genCut : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → Prop)
    (xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ) : Monotone (accumulatedCuts genCut xSeq) := by
  intro t₁ t₂ hle cut hMem
  rcases mem_accumulatedCuts_iff.mp hMem with ⟨s, hs, r, rfl⟩
  exact mem_accumulatedCuts_iff.mpr ⟨s, lt_of_lt_of_le hs hle, r, rfl⟩

/-- Best (minimum) multi-trip subproblem upper bound observed across iterations `0, ..., t`. -/
noncomputable def incumbentUpperBound {n : ℕ} (I : RoutingInstance n)
    (xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ) (t : ℕ) : ℝ :=
  ((Finset.range (t + 1)).image (fun s ↦ iterSubproblemBound I (xSeq s))).min' (by simp)
theorem incumbentUpperBound_def {n : ℕ} (I : RoutingInstance n)
    (xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ) (t : ℕ) :
    incumbentUpperBound I xSeq t =
      ((Finset.range (t + 1)).image (fun s ↦ iterSubproblemBound I (xSeq s))).min' (by simp) := by
  rfl
@[simp] theorem incumbentUpperBound_zero {n : ℕ} (I : RoutingInstance n)
    (xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ) :
    incumbentUpperBound I xSeq 0 = iterSubproblemBound I (xSeq 0) := by
  simp [incumbentUpperBound_def]

/-- For every `s ≤ t`, `incumbentUpperBound I xSeq t` is bounded by
`iterSubproblemBound I (xSeq s)`. -/
theorem incumbentUpperBound_le_of_le {n : ℕ} (I : RoutingInstance n)
    (xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ) {s t : ℕ} (hst : s ≤ t) :
    incumbentUpperBound I xSeq t ≤ iterSubproblemBound I (xSeq s) := by
  rw [incumbentUpperBound_def]
  exact Finset.min'_le _ _
    (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (Nat.lt_succ_of_le hst), rfl⟩)

/-- The incumbent upper bound `incumbentUpperBound I xSeq` is antitone in the iteration index. -/
theorem incumbentUpperBound_antitone {n : ℕ} (I : RoutingInstance n)
    (xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ) : Antitone (incumbentUpperBound I xSeq) := by
  intro t₁ t₂ hle; rw [incumbentUpperBound_def, incumbentUpperBound_def]
  exact Finset.min'_subset _ (Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hle)))

/-- At every iteration `t`, `incumbentUpperBound I xSeq t` is attained by `iterSubproblemBound` at
some iterate `s ≤ t`. -/
theorem exists_le_eq_incumbentUpperBound {n : ℕ} (I : RoutingInstance n)
    (xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ) (t : ℕ) :
    ∃ s ≤ t, iterSubproblemBound I (xSeq s) = incumbentUpperBound I xSeq t := by
  rw [incumbentUpperBound_def]
  have hMem := Finset.min'_mem
    ((Finset.range (t + 1)).image (fun s ↦ iterSubproblemBound I (xSeq s))) (by simp)
  rcases Finset.mem_image.mp hMem with ⟨s, hs, hEq⟩
  exact ⟨s, Nat.lt_succ_iff.mp (Finset.mem_range.mp hs), hEq⟩

/-! ### 2. Three-Case Master-Subproblem Termination and Non-Repetition Analysis -/

section MasterOptimumBounds

variable {n : ℕ} {I : RoutingInstance n}
  {cuts : Set ((Fin (n + 1) → Fin I.maxTrips → ℝ) →
    (Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) → Prop)}
  {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
  {y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ}
  {σ : Fin I.maxTrips → ℝ} {zMaster : ℝ}

/-- Every master-with-cuts feasible tuple projects onto `(x, u) ∈ masterActiveDomain I`. -/
theorem IsMasterWithCutsFeasible.mem_masterActiveDomain
    (hFeas : IsMasterWithCutsFeasible I cuts x u y σ zMaster) : (x, u) ∈ masterActiveDomain I := by
  rw [isMasterWithCutsFeasible_iff] at hFeas; rw [mem_masterActiveDomain_iff]
  exact ⟨hFeas.1, fun r hu1 ↦
    (hFeas.2.1.two_le_card_masterCluster_of_active hFeas.1 r).2 hu1 |>.2.2⟩

/-- Sandwich inequality at any exact master optimum over valid optimality cuts:
`∑ r, σ r ≤ zMaster ≤ optimalRoutingCost I ≤ iterSubproblemBound I x`. -/
theorem zMaster_le_iterSubproblemBound_of_isMin
    (hWF : IsWellFormedInstance I) (hCuts : ∀ cut ∈ cuts, IsTripOptimalityCut I cut)
    (hFeas : IsMasterWithCutsFeasible I cuts x u y σ zMaster)
    (hMin : ∀ x' u' y' σ' z', IsMasterWithCutsFeasible I cuts x' u' y' σ' z' → zMaster ≤ z') :
    ∑ r, σ r ≤ zMaster ∧ zMaster ≤ optimalRoutingCost I ∧
      optimalRoutingCost I ≤ iterSubproblemBound I x := by
  have hDom := mem_masterActiveDomain_iff.mp hFeas.mem_masterActiveDomain
  obtain ⟨_, _, _, _, _, hOptLe⟩ := exists_feasibleSchedule_of_masterAssignment hWF hDom.1 hDom.2
  have hRel := (isMasterWithCutsFeasible_iff.mp hFeas).2.1
  exact ⟨(isRelaxedSubproblemFeasible_iff.mp hRel).2.2.2.2.2,
    zMaster_le_optimalRoutingCost_of_isMin hWF hCuts hFeas hMin,
    (iterSubproblemBound_def I x).symm ▸ hOptLe⟩

/-- At any exact master optimum over valid optimality cuts, the strict inequality
`iterSubproblemBound I x < ∑ r, σ r` is impossible. -/
theorem not_iterSubproblemBound_lt_sum_sigma_of_isMin
    (hWF : IsWellFormedInstance I) (hCuts : ∀ cut ∈ cuts, IsTripOptimalityCut I cut)
    (hFeas : IsMasterWithCutsFeasible I cuts x u y σ zMaster)
    (hMin : ∀ x' u' y' σ' z', IsMasterWithCutsFeasible I cuts x' u' y' σ' z' → zMaster ≤ z') :
    ¬ (iterSubproblemBound I x < ∑ r, σ r) := by
  obtain ⟨h1, h2, h3⟩ := zMaster_le_iterSubproblemBound_of_isMin hWF hCuts hFeas hMin; linarith

/-- Exact global optimality criterion when `iterSubproblemBound I x ≤ zMaster` at an exact master
optimum over valid optimality cuts: both equal `optimalRoutingCost I`, and `x` reconstructs a
globally optimal feasible schedule. -/
theorem exact_optimality_of_iterSubproblemBound_le_zMaster
    (hWF : IsWellFormedInstance I) (hCuts : ∀ cut ∈ cuts, IsTripOptimalityCut I cut)
    (hFeas : IsMasterWithCutsFeasible I cuts x u y σ zMaster)
    (hMin : ∀ x' u' y' σ' z', IsMasterWithCutsFeasible I cuts x' u' y' σ' z' → zMaster ≤ z')
    (hClose : iterSubproblemBound I x ≤ zMaster) :
    zMaster = optimalRoutingCost I ∧ iterSubproblemBound I x = optimalRoutingCost I ∧
      ∃ trips, IsFeasibleSchedule I trips ∧ scheduleCost I.cost trips = optimalRoutingCost I := by
  obtain ⟨_, hZLe, hOptLe⟩ := zMaster_le_iterSubproblemBound_of_isMin hWF hCuts hFeas hMin
  have hzEq : zMaster = optimalRoutingCost I := by linarith
  have hIterEq : iterSubproblemBound I x = optimalRoutingCost I := by linarith
  have hDom := mem_masterActiveDomain_iff.mp hFeas.mem_masterActiveDomain
  obtain ⟨trips, hTrips, _, _, hCostEq, _⟩ :=
    exists_feasibleSchedule_of_masterAssignment hWF hDom.1 hDom.2
  exact ⟨hzEq, hIterEq, trips, hTrips,
    hCostEq.trans ((iterSubproblemBound_def I x).symm.trans hIterEq)⟩

/-- Exact global optimality when `∑ r, σ r = iterSubproblemBound I x` at an exact master optimum
over valid optimality cuts. -/
theorem exact_optimality_of_sum_sigma_eq_iterSubproblemBound
    (hWF : IsWellFormedInstance I) (hCuts : ∀ cut ∈ cuts, IsTripOptimalityCut I cut)
    (hFeas : IsMasterWithCutsFeasible I cuts x u y σ zMaster)
    (hMin : ∀ x' u' y' σ' z', IsMasterWithCutsFeasible I cuts x' u' y' σ' z' → zMaster ≤ z')
    (hEq : ∑ r, σ r = iterSubproblemBound I x) :
    ∑ r, σ r = zMaster ∧ zMaster = optimalRoutingCost I ∧
      iterSubproblemBound I x = optimalRoutingCost I ∧
      ∃ trips, IsFeasibleSchedule I trips ∧ scheduleCost I.cost trips = optimalRoutingCost I := by
  obtain ⟨hSigLe, _, _⟩ := zMaster_le_iterSubproblemBound_of_isMin hWF hCuts hFeas hMin
  obtain ⟨hzEq, hIterEq, hEx⟩ :=
    exact_optimality_of_iterSubproblemBound_le_zMaster hWF hCuts hFeas hMin (hEq ▸ hSigLe)
  exact ⟨by linarith, hzEq, hIterEq, hEx⟩

end MasterOptimumBounds

/-! ### 3. Exact LBBD Trajectories and Finite Global Convergence -/

/-- Exact LBBD trajectory predicate under cut generator `genCut`: at every iteration `t : ℕ`,
`(xSeq t, uSeq t, ySeq t, σSeq t, zSeq t)` globally minimizes `zMaster` over
`IsMasterWithCutsFeasible I (accumulatedCuts genCut xSeq t)`. -/
def IsExactLbbdTrajectory {n : ℕ} (I : RoutingInstance n)
    (genCut : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → Prop)
    (xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ) (uSeq : ℕ → Fin I.maxTrips → ℝ)
    (ySeq : ℕ → Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ)
    (σSeq : ℕ → Fin I.maxTrips → ℝ) (zSeq : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, IsMasterWithCutsFeasible I (accumulatedCuts genCut xSeq t)
      (xSeq t) (uSeq t) (ySeq t) (σSeq t) (zSeq t) ∧
    ∀ x' u' y' σ' z',
      IsMasterWithCutsFeasible I (accumulatedCuts genCut xSeq t) x' u' y' σ' z' → zSeq t ≤ z'
theorem isExactLbbdTrajectory_def {n : ℕ} (I : RoutingInstance n)
    (genCut : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → Prop)
    (xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ) (uSeq : ℕ → Fin I.maxTrips → ℝ)
    (ySeq : ℕ → Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ)
    (σSeq : ℕ → Fin I.maxTrips → ℝ) (zSeq : ℕ → ℝ) :
    IsExactLbbdTrajectory I genCut xSeq uSeq ySeq σSeq zSeq =
      (∀ t : ℕ, IsMasterWithCutsFeasible I (accumulatedCuts genCut xSeq t)
          (xSeq t) (uSeq t) (ySeq t) (σSeq t) (zSeq t) ∧
        ∀ x' u' y' σ' z',
          IsMasterWithCutsFeasible I (accumulatedCuts genCut xSeq t) x' u' y' σ' z' →
            zSeq t ≤ z') := by rfl

private lemma masterAssignment_x_subset_bool_image {n : ℕ} (I : RoutingInstance n) :
    ∃ B : Finset (Fin (n + 1) → Fin I.maxTrips → ℝ),
      {x : Fin (n + 1) → Fin I.maxTrips → ℝ | ∃ u, IsMasterAssignment I x u} ⊆ (B : Set _) ∧
      B.card ≤ 2 ^ ((n + 1) * I.maxTrips) := by
  classical
  let f : (Fin (n + 1) → Fin I.maxTrips → Bool) → (Fin (n + 1) → Fin I.maxTrips → ℝ) :=
    fun b i r ↦ if b i r then 1 else 0
  let B : Finset (Fin (n + 1) → Fin I.maxTrips → ℝ) := Finset.univ.image f
  refine ⟨B, ?_, ?_⟩
  · rintro x ⟨u, hM⟩; rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨fun i r ↦ decide (x i r = 1), Finset.mem_univ _, ?_⟩
    ext i r; rcases (isMasterAssignment_iff.mp hM).1 i r with h | h <;> simp [f, h]
  · calc
      B.card ≤ (Finset.univ : Finset (Fin (n + 1) → Fin I.maxTrips → Bool)).card :=
        Finset.card_image_le
      _ = Fintype.card (Fin (n + 1) → Fin I.maxTrips → Bool) := Finset.card_univ
      _ = 2 ^ ((n + 1) * I.maxTrips) := by simp [← pow_mul, Nat.mul_comm]

/-- The set of feasible master node-to-trip assignment matrices `x` is finite. -/
theorem finite_masterAssignment_x {n : ℕ} (I : RoutingInstance n) :
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ | ∃ u, IsMasterAssignment I x u}.Finite := by
  obtain ⟨B, hSub, _⟩ := masterAssignment_x_subset_bool_image I
  exact B.finite_toSet.subset hSub

/-- The number of distinct feasible master assignment matrices `x` is at most
`2 ^ ((n + 1) * I.maxTrips)`. -/
theorem ncard_masterAssignment_x_le {n : ℕ} (I : RoutingInstance n) :
    Set.ncard {x : Fin (n + 1) → Fin I.maxTrips → ℝ | ∃ u, IsMasterAssignment I x u} ≤
      2 ^ ((n + 1) * I.maxTrips) := by
  obtain ⟨B, hSub, hCard⟩ := masterAssignment_x_subset_bool_image I
  exact le_trans (Set.ncard_le_ncard hSub B.finite_toSet)
    ((Set.ncard_coe_finset B).trans_le hCard)

section TrajectoryTheory

variable {n : ℕ} {I : RoutingInstance n}
  {genCut : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips →
    (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) →
    (Fin I.maxTrips → ℝ) → Prop}
  {xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ} {uSeq : ℕ → Fin I.maxTrips → ℝ}
  {ySeq : ℕ → Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ}
  {σSeq : ℕ → Fin I.maxTrips → ℝ} {zSeq : ℕ → ℝ}

@[simp, grind =] theorem isExactLbbdTrajectory_iff :
    IsExactLbbdTrajectory I genCut xSeq uSeq ySeq σSeq zSeq ↔
      ∀ t : ℕ, IsMasterWithCutsFeasible I (accumulatedCuts genCut xSeq t)
          (xSeq t) (uSeq t) (ySeq t) (σSeq t) (zSeq t) ∧
        ∀ x' u' y' σ' z',
          IsMasterWithCutsFeasible I (accumulatedCuts genCut xSeq t) x' u' y' σ' z' →
            zSeq t ≤ z' := by rfl

/-- Exclusion of prior suboptimal master allocations: if cuts from a valid tight cut scheme have
been accumulated up to step `t`, then for any `s < t` with `(xSeq s, uSeq s) ∈ masterActiveDomain I`
and `zSeq t < iterSubproblemBound I (xSeq s)`, the step-`t` assignment cannot repeat `xSeq s`. -/
theorem master_assign_ne_of_lt_before_termination
    (hScheme : IsValidTightCutScheme I genCut) {s t : ℕ} (hst : s < t)
    (hDomS : (xSeq s, uSeq s) ∈ masterActiveDomain I)
    (hFeasT : IsMasterWithCutsFeasible I (accumulatedCuts genCut xSeq t)
      (xSeq t) (uSeq t) (ySeq t) (σSeq t) (zSeq t))
    (hLt : zSeq t < iterSubproblemBound I (xSeq s)) : xSeq s ≠ xSeq t := by
  intro hEq
  rw [isValidTightCutScheme_iff] at hScheme; rw [isMasterWithCutsFeasible_iff] at hFeasT
  have hTightR : ∀ r : Fin I.maxTrips,
      clusterOptimalCost I (masterCluster (xSeq s) r) ≤ σSeq t r := fun r ↦ by
    have hCutSat := hFeasT.2.2 (genCut (xSeq s) r) (mem_accumulatedCuts_iff.mpr ⟨s, hst, r, rfl⟩)
    rw [← hEq] at hCutSat
    exact (hScheme hDomS r).2 (uSeq t) (σSeq t) hCutSat
  have hSumLe : iterSubproblemBound I (xSeq s) ≤ ∑ r, σSeq t r := by
    rw [iterSubproblemBound_def]; exact Finset.sum_le_sum fun r _ ↦ hTightR r
  linarith [(isRelaxedSubproblemFeasible_iff.mp hFeasT.2.1).2.2.2.2.2]

/-- Whenever `zSeq t < incumbentUpperBound I xSeq t`, `xSeq t` is distinct from `xSeq s` for every
prior iteration `s < t` in `masterActiveDomain I`. -/
theorem master_assign_ne_of_lt_incumbentUpperBound
    (hScheme : IsValidTightCutScheme I genCut) {s t : ℕ} (hst : s < t)
    (hDomS : (xSeq s, uSeq s) ∈ masterActiveDomain I)
    (hFeasT : IsMasterWithCutsFeasible I (accumulatedCuts genCut xSeq t)
      (xSeq t) (uSeq t) (ySeq t) (σSeq t) (zSeq t))
    (hGap : zSeq t < incumbentUpperBound I xSeq t) : xSeq s ≠ xSeq t :=
  master_assign_ne_of_lt_before_termination hScheme hst hDomS hFeasT
    (lt_of_lt_of_le hGap (incumbentUpperBound_le_of_le I xSeq hst.le))

private lemma valid_accumulatedCuts_of_trajectory
    (hScheme : IsValidTightCutScheme I genCut)
    (hTraj : IsExactLbbdTrajectory I genCut xSeq uSeq ySeq σSeq zSeq) (t : ℕ) :
    ∀ cut ∈ accumulatedCuts genCut xSeq t, IsTripOptimalityCut I cut := by
  rw [isValidTightCutScheme_iff] at hScheme; rw [isExactLbbdTrajectory_iff] at hTraj
  intro cut hMem; rcases mem_accumulatedCuts_iff.mp hMem with ⟨s, _, r, rfl⟩
  exact (hScheme (hTraj s).1.mem_masterActiveDomain r).1

/-- Monotonicity and global sandwich bounds along any exact LBBD trajectory on a well-formed
routing instance: `zSeq` is monotone nondecreasing, `incumbentUpperBound I xSeq` is antitone
nonincreasing, and at every step `t`, `0 ≤ zSeq t ≤ optimalRoutingCost I ≤
incumbentUpperBound I xSeq t ≤ iterSubproblemBound I (xSeq t)`. -/
theorem exactLbbd_bounds_and_monotone
    (hWF : IsWellFormedInstance I) (hScheme : IsValidTightCutScheme I genCut)
    (hTraj : IsExactLbbdTrajectory I genCut xSeq uSeq ySeq σSeq zSeq) :
    Monotone zSeq ∧ Antitone (incumbentUpperBound I xSeq) ∧
      ∀ t : ℕ, 0 ≤ zSeq t ∧ ∑ r, σSeq t r ≤ zSeq t ∧ zSeq t ≤ optimalRoutingCost I ∧
        optimalRoutingCost I ≤ incumbentUpperBound I xSeq t ∧
        incumbentUpperBound I xSeq t ≤ iterSubproblemBound I (xSeq t) := by
  have hTrajU := isExactLbbdTrajectory_iff.mp hTraj
  have hMono : Monotone zSeq := fun t₁ t₂ hle ↦ by
    have hFeas₂ := isMasterWithCutsFeasible_iff.mp (hTrajU t₂).1
    exact (hTrajU t₁).2 _ _ _ _ _ (isMasterWithCutsFeasible_iff.mpr
      ⟨hFeas₂.1, hFeas₂.2.1, fun cut hc ↦ hFeas₂.2.2 cut (accumulatedCuts_mono genCut xSeq hle hc)⟩)
  refine ⟨hMono, incumbentUpperBound_antitone I xSeq, fun t ↦ ?_⟩
  have hCuts := valid_accumulatedCuts_of_trajectory hScheme hTraj t
  obtain ⟨hSigLe, hZLe, _⟩ :=
    zMaster_le_iterSubproblemBound_of_isMin hWF hCuts (hTrajU t).1 (hTrajU t).2
  have hzNN := (sum_sigma_and_zMaster_nonneg hWF
    (isMasterWithCutsFeasible_iff.mp (hTrajU t).1).2.1).2
  obtain ⟨s, _, hsEq⟩ := exists_le_eq_incumbentUpperBound I xSeq t
  have hCutsS := valid_accumulatedCuts_of_trajectory hScheme hTraj s
  obtain ⟨_, _, hOptLeS⟩ :=
    zMaster_le_iterSubproblemBound_of_isMin hWF hCutsS (hTrajU s).1 (hTrajU s).2
  exact ⟨hzNN, hSigLe, hZLe, hsEq ▸ hOptLeS, incumbentUpperBound_le_of_le I xSeq le_rfl⟩

/-- Finite global convergence of exact LBBD: for any exact LBBD trajectory under a valid tight cut
scheme on a well-formed routing instance, within `t ≤ 2 ^ ((n + 1) * I.maxTrips)` iterations both
`zSeq t` and `incumbentUpperBound I xSeq t` equal `optimalRoutingCost I`, and a globally optimal
schedule is attained. -/
theorem exactLbbd_finite_convergence
    (hWF : IsWellFormedInstance I) (hScheme : IsValidTightCutScheme I genCut)
    (hTraj : IsExactLbbdTrajectory I genCut xSeq uSeq ySeq σSeq zSeq) :
    ∃ t ≤ 2 ^ ((n + 1) * I.maxTrips), zSeq t = optimalRoutingCost I ∧
      incumbentUpperBound I xSeq t = optimalRoutingCost I ∧
      ∃ trips, IsFeasibleSchedule I trips ∧ scheduleCost I.cost trips = optimalRoutingCost I := by
  classical
  have hTrajU := isExactLbbdTrajectory_iff.mp hTraj
  obtain ⟨hMono, _, hBounds⟩ := exactLbbd_bounds_and_monotone hWF hScheme hTraj
  let T := 2 ^ ((n + 1) * I.maxTrips)
  have hNoGapAtT : ¬ (zSeq T < incumbentUpperBound I xSeq T) := fun hGapT ↦ by
    have hPairNe : ∀ {a b : ℕ}, a < b → b ≤ T → xSeq a ≠ xSeq b := fun hab hbT ↦
      master_assign_ne_of_lt_before_termination hScheme hab (hTrajU _).1.mem_masterActiveDomain
        (hTrajU _).1 (lt_of_le_of_lt (hMono hbT)
          (lt_of_lt_of_le hGapT (incumbentUpperBound_le_of_le I xSeq (by omega))))
    have hInj : Function.Injective (fun k : Fin (T + 1) ↦ xSeq k.1) := fun i j hEq ↦ by
      by_contra hNe
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hNe) with hlt | hgt
      · exact hPairNe hlt (Nat.lt_succ_iff.mp j.2) hEq
      · exact hPairNe hgt (Nat.lt_succ_iff.mp i.2) hEq.symm
    let img : Finset (Fin (n + 1) → Fin I.maxTrips → ℝ) :=
      Finset.univ.image (fun k : Fin (T + 1) ↦ xSeq k.1)
    have hImgCard : img.card = T + 1 := by
      rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
    have hImgSub : (img : Set _) ⊆ {x | ∃ u, IsMasterAssignment I x u} := fun x hx ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨k, _, rfl⟩
      exact ⟨uSeq k.1, (isMasterWithCutsFeasible_iff.mp (hTrajU k.1).1).1⟩
    have hCardLe : T + 1 ≤ T := calc
      T + 1 = Set.ncard (img : Set _) := hImgCard.symm.trans (Set.ncard_coe_finset img).symm
      _ ≤ Set.ncard {x | ∃ u, IsMasterAssignment I x u} :=
        Set.ncard_le_ncard hImgSub (finite_masterAssignment_x I)
      _ ≤ T := ncard_masterAssignment_x_le I
    omega
  obtain ⟨_, _, hZLeT, hOptLeIncT, _⟩ := hBounds T
  have hzEq : zSeq T = optimalRoutingCost I := by linarith
  have hIncEq : incumbentUpperBound I xSeq T = optimalRoutingCost I := by linarith
  obtain ⟨s, _, hsEq⟩ := exists_le_eq_incumbentUpperBound I xSeq T
  have hDomS := mem_masterActiveDomain_iff.mp (hTrajU s).1.mem_masterActiveDomain
  obtain ⟨trips, hTrips, _, _, hSchedEq, _⟩ :=
    exists_feasibleSchedule_of_masterAssignment hWF hDomS.1 hDomS.2
  exact ⟨T, le_rfl, hzEq, hIncEq, trips, hTrips,
    hSchedEq.trans ((iterSubproblemBound_def I (xSeq s)).symm.trans (hsEq.trans hIncEq))⟩

end TrajectoryTheory

/-! ### 4. Intended-Domain Trajectory Existence and Multi-Step Benchmark Realization -/

private lemma finite_masterActiveDomain {n : ℕ} (I : RoutingInstance n) :
    (masterActiveDomain I).Finite := by
  classical
  let g : (Fin I.maxTrips → Bool) → (Fin I.maxTrips → ℝ) := fun b r ↦ if b r then 1 else 0
  have hU : {u : Fin I.maxTrips → ℝ | ∀ r, u r = 0 ∨ u r = 1}.Finite := by
    refine (Finset.univ.image g).finite_toSet.subset fun u hu ↦ ?_
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨fun r ↦ decide (u r = 1), Finset.mem_univ _, ?_⟩
    ext r; rcases hu r with h | h <;> simp [g, h]
  refine ((finite_masterAssignment_x I).prod hU).subset ?_
  rintro ⟨x, u⟩ hDom; rw [mem_masterActiveDomain_iff] at hDom
  exact ⟨⟨u, hDom.1⟩, (isMasterAssignment_iff.mp hDom.1).2.1⟩

private lemma exists_master_min_for_accumulated_integerLShaped {n : ℕ} {I : RoutingInstance n}
    (hNe : {trips | IsFeasibleSchedule I trips}.Nonempty)
    (xPrev : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ) (t : ℕ) :
    ∃ (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
      (y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ) (σ : Fin I.maxTrips → ℝ) (z : ℝ),
      IsMasterWithCutsFeasible I (accumulatedCuts (integerLShapedTripCut I) xPrev t) x u y σ z ∧
      ∀ x' u' y' σ' z',
        IsMasterWithCutsFeasible I
          (accumulatedCuts (integerLShapedTripCut I) xPrev t) x' u' y' σ' z' → z ≤ z' := by
  classical
  let cuts := accumulatedCuts (integerLShapedTripCut I) xPrev t
  let cutVal : ℕ → Fin I.maxTrips → (Fin (n + 1) → Fin I.maxTrips → ℝ) → ℝ :=
    fun s r x ↦ Optimization.integerOptimalityCut (fun i ↦ xPrev s i r)
      (clusterOptimalCost I (masterCluster (xPrev s) r)) 0 (fun i ↦ x i r)
  let candSet : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips → Finset ℝ := fun x r ↦
    insert (clusterAssignmentBound I (masterCluster x r))
      ((Finset.range t).image (fun s ↦ cutVal s r x))
  let σOpt : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips → ℝ :=
    fun x r ↦ (candSet x r).max' (Finset.insert_nonempty _ _)
  let zOpt : (Fin (n + 1) → Fin I.maxTrips → ℝ) → ℝ := fun x ↦ ∑ r, σOpt x r
  have hClusterDichot : ∀ {x u}, (x, u) ∈ masterActiveDomain I →
      ∀ r, masterCluster x r = ∅ ∨ 2 ≤ (masterCluster x r).card := by
    intro x u hDom r; rw [mem_masterActiveDomain_iff] at hDom
    rcases (isMasterAssignment_iff.mp hDom.1).2.1 r with hu0 | hu1
    · left; ext i; simp only [mem_masterCluster_iff, Finset.notMem_empty, iff_false]
      linarith [(isMasterAssignment_iff.mp hDom.1).2.2.2.1 i r, hDom.1.nonneg_x i r]
    · exact Or.inr (hDom.2 r hu1)
  have hAttainFixed : ∀ p ∈ masterActiveDomain I,
      ∃ y, IsMasterWithCutsFeasible I cuts p.1 p.2 y (σOpt p.1) (zOpt p.1) := by
    rintro ⟨x, u⟩ hDom
    have hH := hClusterDichot hDom; rw [mem_masterActiveDomain_iff] at hDom
    choose w hwFlow _ hwCost _ using fun r ↦
      exists_binary_min_clusterFractionalFlow I (masterCluster x r) (hH r)
    let y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ := fun i j r ↦ w r i j
    have hRel : IsRelaxedSubproblemFeasible I x y (σOpt x) (zOpt x) :=
      isRelaxedSubproblemFeasible_iff.mpr
        ⟨fun i r ↦ (isClusterFractionalFlow_iff.mp (hwFlow r)).1 i,
          fun i j r ↦ (isClusterFractionalFlow_iff.mp (hwFlow r)).2.1 i j,
          fun j r ↦ ((isClusterFractionalFlow_iff.mp (hwFlow r)).2.2.1 j).trans
            (hDom.1.apply_eq_ite_mem_masterCluster j r).symm,
          fun i r ↦ ((isClusterFractionalFlow_iff.mp (hwFlow r)).2.2.2 i).trans
            (hDom.1.apply_eq_ite_mem_masterCluster i r).symm,
          fun r ↦ by
            change ∑ i, ∑ j ∈ Finset.univ.erase i, I.cost i j * w r i j ≤ σOpt x r
            rw [hwCost r]; exact Finset.le_max' (candSet x r) _ (Finset.mem_insert_self _ _),
          le_rfl⟩
    refine ⟨y, isMasterWithCutsFeasible_iff.mpr ⟨hDom.1, hRel, fun cut hMem ↦ ?_⟩⟩
    rcases mem_accumulatedCuts_iff.mp hMem with ⟨s, hs, r, rfl⟩
    rw [integerLShapedTripCut_apply]
    exact Finset.le_max' (candSet x r) (cutVal s r x)
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩)))
  have hLowerFixed : ∀ x' u' y' σ' z',
      IsMasterWithCutsFeasible I cuts x' u' y' σ' z' → zOpt x' ≤ z' := by
    intro x' u' y' σ' z' hFeas'
    have hH' := hClusterDichot hFeas'.mem_masterActiveDomain
    have hDom' := mem_masterActiveDomain_iff.mp hFeas'.mem_masterActiveDomain
    rw [isMasterWithCutsFeasible_iff] at hFeas'
    have hRel' := isRelaxedSubproblemFeasible_iff.mp hFeas'.2.1
    have hσLe : ∀ r, σOpt x' r ≤ σ' r := fun r ↦
      Finset.max'_le (candSet x' r) _ _ fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hvImg
        · have hFlow' : IsClusterFractionalFlow (masterCluster x' r) (fun i j ↦ y' i j r) :=
            isClusterFractionalFlow_iff.mpr ⟨fun i ↦ hRel'.1 i r, fun i j ↦ hRel'.2.1 i j r,
              fun j ↦ (hRel'.2.2.1 j r).trans (hDom'.1.apply_eq_ite_mem_masterCluster j r),
              fun i ↦ (hRel'.2.2.2.1 i r).trans (hDom'.1.apply_eq_ite_mem_masterCluster i r)⟩
          obtain ⟨w₀, _, _, hw₀Bound, hw₀Min⟩ :=
            exists_binary_min_clusterFractionalFlow I (masterCluster x' r) (hH' r)
          exact le_trans (hw₀Bound ▸ hw₀Min _ hFlow') (hRel'.2.2.2.2.1 r)
        · rcases Finset.mem_image.mp hvImg with ⟨s, hs, rfl⟩
          exact (integerLShapedTripCut_apply I (xPrev s) r x' u' σ').mp
            (hFeas'.2.2 _ (mem_accumulatedCuts_iff.mpr ⟨s, Finset.mem_range.mp hs, r, rfl⟩))
    exact le_trans (Finset.sum_le_sum fun r _ ↦ hσLe r) hRel'.2.2.2.2.2
  rcases hNe with ⟨trips₀, hTrips₀⟩
  obtain ⟨_, _, hFeas₀, _, _⟩ :=
    schedule_induces_masterWithCutsFeasible (cuts := ∅) (fun _ h ↦ False.elim h) hTrips₀
  have hDomFin := finite_masterActiveDomain I
  obtain ⟨pMin, hpMinMem, hpMinLe⟩ := Finset.exists_min_image hDomFin.toFinset (fun p ↦ zOpt p.1)
    ⟨(scheduleAssignment trips₀, scheduleTripActive trips₀),
      hDomFin.mem_toFinset.mpr hFeas₀.mem_masterActiveDomain⟩
  obtain ⟨yMin, hFeasMin⟩ := hAttainFixed pMin (hDomFin.mem_toFinset.mp hpMinMem)
  exact ⟨pMin.1, pMin.2, yMin, σOpt pMin.1, zOpt pMin.1, hFeasMin, fun x' u' y' σ' z' hFeas' ↦
    le_trans (hpMinLe (x', u') (hDomFin.mem_toFinset.mpr hFeas'.mem_masterActiveDomain))
      (hLowerFixed x' u' y' σ' z' hFeas')⟩

private lemma exists_exactLbbdTrajectory_from_step0 {n : ℕ} {I : RoutingInstance n}
    (hNe : {trips | IsFeasibleSchedule I trips}.Nonempty)
    (x₀ : Fin (n + 1) → Fin I.maxTrips → ℝ) (u₀ : Fin I.maxTrips → ℝ)
    (y₀ : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ)
    (σ₀ : Fin I.maxTrips → ℝ) (z₀ : ℝ)
    (hFeas₀ : IsMasterWithCutsFeasible I ∅ x₀ u₀ y₀ σ₀ z₀)
    (hMin₀ : ∀ x' u' y' σ' z', IsMasterWithCutsFeasible I ∅ x' u' y' σ' z' → z₀ ≤ z') :
    ∃ xSeq uSeq ySeq σSeq zSeq, xSeq 0 = x₀ ∧ uSeq 0 = u₀ ∧ zSeq 0 = z₀ ∧
      IsExactLbbdTrajectory I (integerLShapedTripCut I) xSeq uSeq ySeq σSeq zSeq := by
  classical
  let StepTuple :=
    (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ) ×
      (Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ) × ℝ
  have hExStep : ∀ xPrev t, ∃ st : StepTuple,
      IsMasterWithCutsFeasible I (accumulatedCuts (integerLShapedTripCut I) xPrev t)
        st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ∧
      ∀ x' u' y' σ' z',
        IsMasterWithCutsFeasible I (accumulatedCuts (integerLShapedTripCut I) xPrev t)
          x' u' y' σ' z' → st.2.2.2.2 ≤ z' := fun xPrev t ↦ by
    obtain ⟨x, u, y, σ, z, h1, h2⟩ := exists_master_min_for_accumulated_integerLShaped hNe xPrev t
    exact ⟨(x, u, y, σ, z), h1, h2⟩
  choose nextOpt hNextOptSpec using hExStep
  let stepZero : StepTuple := (x₀, u₀, y₀, σ₀, z₀)
  let F : (t : ℕ) → ((s : ℕ) → s < t → StepTuple) → StepTuple := fun t rec ↦
    if t = 0 then stepZero else nextOpt (fun s ↦ if h : s < t then (rec s h).1 else x₀) t
  let seq : ℕ → StepTuple := WellFounded.fix Nat.lt_wfRel.wf F
  let xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ := fun t ↦ (seq t).1
  let uSeq : ℕ → Fin I.maxTrips → ℝ := fun t ↦ (seq t).2.1
  let ySeq : ℕ → Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ := fun t ↦ (seq t).2.2.1
  let σSeq : ℕ → Fin I.maxTrips → ℝ := fun t ↦ (seq t).2.2.2.1
  let zSeq : ℕ → ℝ := fun t ↦ (seq t).2.2.2.2
  have hSeq0 : seq 0 = stepZero := by simpa [seq, F] using WellFounded.fix_eq Nat.lt_wfRel.wf F 0
  refine ⟨xSeq, uSeq, ySeq, σSeq, zSeq, congrArg Prod.fst hSeq0,
    congrArg (fun p ↦ p.2.1) hSeq0, congrArg (fun p ↦ p.2.2.2.2) hSeq0, ?_⟩
  rw [isExactLbbdTrajectory_iff]; intro t
  by_cases ht0 : t = 0
  · subst ht0; dsimp only [xSeq, uSeq, ySeq, σSeq, zSeq]
    rw [hSeq0, accumulatedCuts_zero]; exact ⟨hFeas₀, hMin₀⟩
  · let xAux : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ :=
      fun s ↦ if h : s < t then (seq s).1 else x₀
    have hSeqT : seq t = nextOpt xAux t := by
      simpa [seq, F, ht0, xAux] using WellFounded.fix_eq Nat.lt_wfRel.wf F t
    have hCutsEq : accumulatedCuts (integerLShapedTripCut I) xAux t =
        accumulatedCuts (integerLShapedTripCut I) xSeq t := by
      ext cut; simp only [mem_accumulatedCuts_iff]
      exact ⟨fun ⟨s, hs, r, hEq⟩ ↦ ⟨s, hs, r, by simpa [xAux, hs, xSeq] using hEq⟩,
        fun ⟨s, hs, r, hEq⟩ ↦ ⟨s, hs, r, by simpa [xAux, hs, xSeq] using hEq⟩⟩
    dsimp only [xSeq, uSeq, ySeq, σSeq, zSeq]
    rw [hSeqT, ← hCutsEq]; exact hNextOptSpec xAux t

/-- Every feasible routing instance admits an exact LBBD trajectory under
`integerLShapedTripCut I`. -/
theorem exists_exactLbbdTrajectory_integerLShaped {n : ℕ} {I : RoutingInstance n}
    (hNe : {trips | IsFeasibleSchedule I trips}.Nonempty) :
    ∃ xSeq uSeq ySeq σSeq zSeq,
      IsExactLbbdTrajectory I (integerLShapedTripCut I) xSeq uSeq ySeq σSeq zSeq := by
  obtain ⟨x₀, u₀, y₀, σ₀, z₀, hFeas₀, hMin₀⟩ :=
    exists_master_min_for_accumulated_integerLShaped hNe (fun _ _ _ ↦ 0) 0
  rw [accumulatedCuts_zero] at hFeas₀ hMin₀
  obtain ⟨xSeq, uSeq, ySeq, σSeq, zSeq, _, _, _, hTraj⟩ :=
    exists_exactLbbdTrajectory_from_step0 hNe x₀ u₀ y₀ σ₀ z₀ hFeas₀ hMin₀
  exact ⟨xSeq, uSeq, ySeq, σSeq, zSeq, hTraj⟩

/-- Concrete multi-iteration exact LBBD trajectory on `circleInstance`: starting from the unique
Iteration-1 cut-free master optimum `(circleIter1X, 352)` (`352 < 432`), the trajectory strictly
improves its master lower bound and converges in `1 ≤ t ≤ 2 ^ 12` iterations to
`zSeq t = incumbentUpperBound circleInstance xSeq t = 432`. -/
theorem exists_nontrivial_exactLbbdTrajectory_circleInstance :
    ∃ xSeq uSeq ySeq σSeq zSeq,
      xSeq 0 = circleIter1X ∧ uSeq 0 = circleIter1U ∧ zSeq 0 = 352 ∧
      IsExactLbbdTrajectory circleInstance (integerLShapedTripCut circleInstance)
        xSeq uSeq ySeq σSeq zSeq ∧
      ∃ t, 1 ≤ t ∧ t ≤ 2 ^ 12 ∧ zSeq 0 < zSeq t ∧
        zSeq t = 432 ∧ incumbentUpperBound circleInstance xSeq t = 432 := by
  have hOpt0 := circleInstance_iter1_master_optimal
  have hNe : {trips | IsFeasibleSchedule circleInstance trips}.Nonempty :=
    ⟨circleSchedule, isFeasibleSchedule_circleSchedule.2.1⟩
  obtain ⟨xSeq, uSeq, ySeq, σSeq, zSeq, hx0, hu0, hz0, hTraj⟩ :=
    exists_exactLbbdTrajectory_from_step0 hNe circleIter1X circleIter1U circleIter1Y
      circleIter1Sigma 352 hOpt0.1 hOpt0.2.1
  have hWF := (isMetricInstance_iff.mp isMetricInstance_circleInstance).1
  obtain ⟨t, htBound, hzEq, hIncEq, _⟩ :=
    exactLbbd_finite_convergence hWF (isValidTightCutScheme_integerLShapedTripCut hWF) hTraj
  rw [optimalRoutingCost_circleInstance] at hzEq hIncEq
  have htBound12 : t ≤ 2 ^ 12 := by simpa [circleInstance_maxTrips] using htBound
  have htPos : 1 ≤ t := by
    by_contra hZero; have htEq0 : t = 0 := by omega
    subst htEq0; linarith
  exact ⟨xSeq, uSeq, ySeq, σSeq, zSeq, hx0, hu0, hz0, hTraj,
    t, htPos, htBound12, by linarith, hzEq, hIncEq⟩

private lemma exists_master_min_for_accumulated_cutFn {n : ℕ} {I : RoutingInstance n}
    (hNe : {trips | IsFeasibleSchedule I trips}.Nonempty)
    (cutFn : Finset (Fin (n + 1)) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ) → ℝ)
    (xPrev : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ) (t : ℕ) :
    ∃ (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
      (y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ) (σ : Fin I.maxTrips → ℝ) (z : ℝ),
      IsMasterWithCutsFeasible I (accumulatedCuts
          (fun xBar r x u σ ↦ cutFn (masterCluster xBar r) r (x, u) ≤ σ r) xPrev t)
        x u y σ z ∧
      ∀ x' u' y' σ' z',
        IsMasterWithCutsFeasible I (accumulatedCuts
            (fun xBar r x u σ ↦ cutFn (masterCluster xBar r) r (x, u) ≤ σ r) xPrev t)
          x' u' y' σ' z' → z ≤ z' := by
  classical
  let genCut : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → Prop :=
    fun xBar r x u σ ↦ cutFn (masterCluster xBar r) r (x, u) ≤ σ r
  let cuts := accumulatedCuts genCut xPrev t
  let candSet : ((Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) →
      Fin I.maxTrips → Finset ℝ := fun p r ↦
    insert (clusterAssignmentBound I (masterCluster p.1 r))
      ((Finset.range t).image (fun s ↦ cutFn (masterCluster (xPrev s) r) r p))
  let σOpt : ((Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) →
      Fin I.maxTrips → ℝ :=
    fun p r ↦ (candSet p r).max' (Finset.insert_nonempty _ _)
  let zOpt : ((Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) → ℝ :=
    fun p ↦ ∑ r, σOpt p r
  have hClusterDichot : ∀ {x u}, (x, u) ∈ masterActiveDomain I →
      ∀ r, masterCluster x r = ∅ ∨ 2 ≤ (masterCluster x r).card := by
    intro x u hDom r; rw [mem_masterActiveDomain_iff] at hDom
    rcases (isMasterAssignment_iff.mp hDom.1).2.1 r with hu0 | hu1
    · left; ext i; simp only [mem_masterCluster_iff, Finset.notMem_empty, iff_false]
      linarith [(isMasterAssignment_iff.mp hDom.1).2.2.2.1 i r, hDom.1.nonneg_x i r]
    · exact Or.inr (hDom.2 r hu1)
  have hAttainFixed : ∀ p ∈ masterActiveDomain I,
      ∃ y, IsMasterWithCutsFeasible I cuts p.1 p.2 y (σOpt p) (zOpt p) := by
    rintro ⟨x, u⟩ hDom
    have hH := hClusterDichot hDom; rw [mem_masterActiveDomain_iff] at hDom
    choose w hwFlow _ hwCost _ using fun r ↦
      exists_binary_min_clusterFractionalFlow I (masterCluster x r) (hH r)
    let y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ := fun i j r ↦ w r i j
    have hRel : IsRelaxedSubproblemFeasible I x y (σOpt (x, u)) (zOpt (x, u)) :=
      isRelaxedSubproblemFeasible_iff.mpr
        ⟨fun i r ↦ (isClusterFractionalFlow_iff.mp (hwFlow r)).1 i,
          fun i j r ↦ (isClusterFractionalFlow_iff.mp (hwFlow r)).2.1 i j,
          fun j r ↦ ((isClusterFractionalFlow_iff.mp (hwFlow r)).2.2.1 j).trans
            (hDom.1.apply_eq_ite_mem_masterCluster j r).symm,
          fun i r ↦ ((isClusterFractionalFlow_iff.mp (hwFlow r)).2.2.2 i).trans
            (hDom.1.apply_eq_ite_mem_masterCluster i r).symm,
          fun r ↦ by
            change ∑ i, ∑ j ∈ Finset.univ.erase i, I.cost i j * w r i j ≤ σOpt (x, u) r
            rw [hwCost r]
            exact Finset.le_max' (candSet (x, u) r) _ (Finset.mem_insert_self _ _),
          le_rfl⟩
    refine ⟨y, isMasterWithCutsFeasible_iff.mpr ⟨hDom.1, hRel, fun cut hMem ↦ ?_⟩⟩
    rcases mem_accumulatedCuts_iff.mp hMem with ⟨s, hs, r, rfl⟩
    exact Finset.le_max' (candSet (x, u) r) (cutFn (masterCluster (xPrev s) r) r (x, u))
      (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩)))
  have hLowerFixed : ∀ x' u' y' σ' z',
      IsMasterWithCutsFeasible I cuts x' u' y' σ' z' → zOpt (x', u') ≤ z' := by
    intro x' u' y' σ' z' hFeas'
    have hH' := hClusterDichot hFeas'.mem_masterActiveDomain
    have hDom' := mem_masterActiveDomain_iff.mp hFeas'.mem_masterActiveDomain
    rw [isMasterWithCutsFeasible_iff] at hFeas'
    have hRel' := isRelaxedSubproblemFeasible_iff.mp hFeas'.2.1
    have hσLe : ∀ r, σOpt (x', u') r ≤ σ' r := fun r ↦
      Finset.max'_le (candSet (x', u') r) _ _ fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hvImg
        · have hFlow' : IsClusterFractionalFlow (masterCluster x' r) (fun i j ↦ y' i j r) :=
            isClusterFractionalFlow_iff.mpr ⟨fun i ↦ hRel'.1 i r, fun i j ↦ hRel'.2.1 i j r,
              fun j ↦ (hRel'.2.2.1 j r).trans (hDom'.1.apply_eq_ite_mem_masterCluster j r),
              fun i ↦ (hRel'.2.2.2.1 i r).trans (hDom'.1.apply_eq_ite_mem_masterCluster i r)⟩
          obtain ⟨w₀, _, _, hw₀Bound, hw₀Min⟩ :=
            exists_binary_min_clusterFractionalFlow I (masterCluster x' r) (hH' r)
          exact le_trans (hw₀Bound ▸ hw₀Min _ hFlow') (hRel'.2.2.2.2.1 r)
        · rcases Finset.mem_image.mp hvImg with ⟨s, hs, rfl⟩
          exact hFeas'.2.2 _ (mem_accumulatedCuts_iff.mpr ⟨s, Finset.mem_range.mp hs, r, rfl⟩)
    exact le_trans (Finset.sum_le_sum fun r _ ↦ hσLe r) hRel'.2.2.2.2.2
  rcases hNe with ⟨trips₀, hTrips₀⟩
  obtain ⟨_, _, hFeas₀, _, _⟩ :=
    schedule_induces_masterWithCutsFeasible (cuts := ∅) (fun _ h ↦ False.elim h) hTrips₀
  have hDomFin := finite_masterActiveDomain I
  obtain ⟨pMin, hpMinMem, hpMinLe⟩ := Finset.exists_min_image hDomFin.toFinset zOpt
    ⟨(scheduleAssignment trips₀, scheduleTripActive trips₀),
      hDomFin.mem_toFinset.mpr hFeas₀.mem_masterActiveDomain⟩
  obtain ⟨yMin, hFeasMin⟩ := hAttainFixed pMin (hDomFin.mem_toFinset.mp hpMinMem)
  exact ⟨pMin.1, pMin.2, yMin, σOpt pMin, zOpt pMin, hFeasMin, fun x' u' y' σ' z' hFeas' ↦
    le_trans (hpMinLe (x', u') (hDomFin.mem_toFinset.mpr hFeas'.mem_masterActiveDomain))
      (hLowerFixed x' u' y' σ' z' hFeas')⟩

/-- Starting from any cut-free exact master optimum `(x₀, u₀, y₀, σ₀, z₀)`, every feasible
routing instance admits an exact LBBD trajectory under the cut generator induced by an arbitrary
lower-bound functional `cutFn`. -/
theorem exists_exactLbbdTrajectory_of_cutFn_from_step0 {n : ℕ} {I : RoutingInstance n}
    (hNe : {trips | IsFeasibleSchedule I trips}.Nonempty)
    (cutFn : Finset (Fin (n + 1)) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ) → ℝ)
    (x₀ : Fin (n + 1) → Fin I.maxTrips → ℝ) (u₀ : Fin I.maxTrips → ℝ)
    (y₀ : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ)
    (σ₀ : Fin I.maxTrips → ℝ) (z₀ : ℝ)
    (hFeas₀ : IsMasterWithCutsFeasible I ∅ x₀ u₀ y₀ σ₀ z₀)
    (hMin₀ : ∀ x' u' y' σ' z', IsMasterWithCutsFeasible I ∅ x' u' y' σ' z' → z₀ ≤ z') :
    ∃ xSeq uSeq ySeq σSeq zSeq, xSeq 0 = x₀ ∧ uSeq 0 = u₀ ∧ zSeq 0 = z₀ ∧
      IsExactLbbdTrajectory I
        (fun xBar r x u σ ↦ cutFn (masterCluster xBar r) r (x, u) ≤ σ r)
        xSeq uSeq ySeq σSeq zSeq := by
  classical
  let genCut : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → Prop :=
    fun xBar r x u σ ↦ cutFn (masterCluster xBar r) r (x, u) ≤ σ r
  let StepTuple :=
    (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ) ×
      (Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ) × ℝ
  have hExStep : ∀ xPrev t, ∃ st : StepTuple,
      IsMasterWithCutsFeasible I (accumulatedCuts genCut xPrev t)
        st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ∧
      ∀ x' u' y' σ' z',
        IsMasterWithCutsFeasible I (accumulatedCuts genCut xPrev t)
          x' u' y' σ' z' → st.2.2.2.2 ≤ z' := fun xPrev t ↦ by
    obtain ⟨x, u, y, σ, z, h1, h2⟩ := exists_master_min_for_accumulated_cutFn hNe cutFn xPrev t
    exact ⟨(x, u, y, σ, z), h1, h2⟩
  choose nextOpt hNextOptSpec using hExStep
  let stepZero : StepTuple := (x₀, u₀, y₀, σ₀, z₀)
  let F : (t : ℕ) → ((s : ℕ) → s < t → StepTuple) → StepTuple := fun t rec ↦
    if t = 0 then stepZero else nextOpt (fun s ↦ if h : s < t then (rec s h).1 else x₀) t
  let seq : ℕ → StepTuple := WellFounded.fix Nat.lt_wfRel.wf F
  let xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ := fun t ↦ (seq t).1
  let uSeq : ℕ → Fin I.maxTrips → ℝ := fun t ↦ (seq t).2.1
  let ySeq : ℕ → Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ := fun t ↦ (seq t).2.2.1
  let σSeq : ℕ → Fin I.maxTrips → ℝ := fun t ↦ (seq t).2.2.2.1
  let zSeq : ℕ → ℝ := fun t ↦ (seq t).2.2.2.2
  have hSeq0 : seq 0 = stepZero := by
    simpa [seq, F] using WellFounded.fix_eq Nat.lt_wfRel.wf F 0
  refine ⟨xSeq, uSeq, ySeq, σSeq, zSeq, congrArg Prod.fst hSeq0,
    congrArg (fun p ↦ p.2.1) hSeq0, congrArg (fun p ↦ p.2.2.2.2) hSeq0, ?_⟩
  rw [isExactLbbdTrajectory_iff]; intro t
  by_cases ht0 : t = 0
  · subst ht0; dsimp only [xSeq, uSeq, ySeq, σSeq, zSeq]
    rw [hSeq0, accumulatedCuts_zero]; exact ⟨hFeas₀, hMin₀⟩
  · let xAux : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ :=
      fun s ↦ if h : s < t then (seq s).1 else x₀
    have hSeqT : seq t = nextOpt xAux t := by
      simpa [seq, F, ht0, xAux] using WellFounded.fix_eq Nat.lt_wfRel.wf F t
    have hCutsEq : accumulatedCuts genCut xAux t = accumulatedCuts genCut xSeq t := by
      ext cut; simp only [mem_accumulatedCuts_iff]
      exact ⟨fun ⟨s, hs, r, hEq⟩ ↦ ⟨s, hs, r, by simpa [xAux, hs, xSeq] using hEq⟩,
        fun ⟨s, hs, r, hEq⟩ ↦ ⟨s, hs, r, by simpa [xAux, hs, xSeq] using hEq⟩⟩
    dsimp only [xSeq, uSeq, ySeq, σSeq, zSeq]
    rw [hSeqT, ← hCutsEq]; exact hNextOptSpec xAux t

/-- Every feasible routing instance admits an exact LBBD trajectory under the cut generator
induced by an arbitrary lower-bound functional `cutFn`. -/
theorem exists_exactLbbdTrajectory_of_cutFn {n : ℕ} {I : RoutingInstance n}
    (hNe : {trips | IsFeasibleSchedule I trips}.Nonempty)
    (cutFn : Finset (Fin (n + 1)) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ) → ℝ) :
    ∃ xSeq uSeq ySeq σSeq zSeq,
      IsExactLbbdTrajectory I
        (fun xBar r x u σ ↦ cutFn (masterCluster xBar r) r (x, u) ≤ σ r)
        xSeq uSeq ySeq σSeq zSeq := by
  obtain ⟨x₀, u₀, y₀, σ₀, z₀, hFeas₀, hMin₀⟩ :=
    exists_master_min_for_accumulated_cutFn hNe cutFn (fun _ _ _ ↦ 0) 0
  rw [accumulatedCuts_zero] at hFeas₀ hMin₀
  obtain ⟨xSeq, uSeq, ySeq, σSeq, zSeq, _, _, _, hTraj⟩ :=
    exists_exactLbbdTrajectory_of_cutFn_from_step0 hNe cutFn x₀ u₀ y₀ σ₀ z₀ hFeas₀ hMin₀
  exact ⟨xSeq, uSeq, ySeq, σSeq, zSeq, hTraj⟩

/-! ### 5. Percentage Relative Optimality Gap and Heuristic `LBBD3` Guarantee -/

/-- Percentage relative optimality gap `100 * Optimization.relativeOptimalityGap ub lb`
(`100 * ((ub - lb) / ub)`). -/
noncomputable def optimalityGapPercent (ub lb : ℝ) : ℝ :=
  100 * Optimization.relativeOptimalityGap ub lb
theorem optimalityGapPercent_def (ub lb : ℝ) :
    optimalityGapPercent ub lb = 100 * Optimization.relativeOptimalityGap ub lb := by rfl
@[simp, grind =] theorem optimalityGapPercent_apply (ub lb : ℝ) :
    optimalityGapPercent ub lb = 100 * ((ub - lb) / ub) := by simp [optimalityGapPercent_def]

/-- Algebraic rearrangement `(ub - lb) / ub * 100` matching the printed optimality-gap formula. -/
theorem optimalityGapPercent_eq_formula (ub lb : ℝ) :
    optimalityGapPercent ub lb = (ub - lb) / ub * 100 := by
  rw [optimalityGapPercent_apply, mul_comm]

/-- For `0 < ub` and `lb ≤ ub`, `optimalityGapPercent ub lb` is nonnegative. -/
theorem optimalityGapPercent_nonneg {ub lb : ℝ} (hub : 0 < ub) (hle : lb ≤ ub) :
    0 ≤ optimalityGapPercent ub lb := by
  rw [optimalityGapPercent_def]
  exact mul_nonneg (by norm_num) (Optimization.relativeOptimalityGap_nonneg hub hle)

/-- For `0 < ub`, `optimalityGapPercent ub lb = 0` if and only if `ub = lb`. -/
theorem optimalityGapPercent_eq_zero_iff {ub lb : ℝ} (hub : 0 < ub) :
    optimalityGapPercent ub lb = 0 ↔ ub = lb := by
  rw [optimalityGapPercent_apply, mul_eq_zero, div_eq_zero_iff]
  have h100 : (100 : ℝ) ≠ 0 := by norm_num
  simp only [h100, hub.ne', false_or, or_false, sub_eq_zero]

/-- For `0 < ub`, `optimalityGapPercent ub lb ≤ 100 * ε` if and only if `(1 - ε) * ub ≤ lb`. -/
theorem optimalityGapPercent_le_mul_iff {ub lb ε : ℝ} (hub : 0 < ub) :
    optimalityGapPercent ub lb ≤ 100 * ε ↔ (1 - ε) * ub ≤ lb := by
  rw [optimalityGapPercent_def, ← Optimization.relativeOptimalityGap_le_iff hub]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Along any exact LBBD trajectory on a well-formed instance with `0 < optimalRoutingCost I`,
the iteration gap `t ↦ optimalityGapPercent (incumbentUpperBound I xSeq t) (zSeq t)` is antitone
and reaches `0` within `2 ^ ((n + 1) * I.maxTrips)` iterations. -/
theorem exactLbbd_optimalityGapPercent_antitone_and_zero {n : ℕ} {I : RoutingInstance n}
    {genCut : (Fin (n + 1) → Fin I.maxTrips → ℝ) → Fin I.maxTrips →
      (Fin (n + 1) → Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → Prop}
    {xSeq : ℕ → Fin (n + 1) → Fin I.maxTrips → ℝ} {uSeq : ℕ → Fin I.maxTrips → ℝ}
    {ySeq : ℕ → Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ}
    {σSeq : ℕ → Fin I.maxTrips → ℝ} {zSeq : ℕ → ℝ}
    (hWF : IsWellFormedInstance I) (hOptPos : 0 < optimalRoutingCost I)
    (hScheme : IsValidTightCutScheme I genCut)
    (hTraj : IsExactLbbdTrajectory I genCut xSeq uSeq ySeq σSeq zSeq) :
    Antitone (fun t ↦ optimalityGapPercent (incumbentUpperBound I xSeq t) (zSeq t)) ∧
      ∃ t ≤ 2 ^ ((n + 1) * I.maxTrips),
        optimalityGapPercent (incumbentUpperBound I xSeq t) (zSeq t) = 0 := by
  obtain ⟨hMono, hAnti, hBounds⟩ := exactLbbd_bounds_and_monotone hWF hScheme hTraj
  have hIncPos : ∀ t, 0 < incumbentUpperBound I xSeq t :=
    fun t ↦ lt_of_lt_of_le hOptPos (hBounds t).2.2.2.1
  have hRelAnti := Optimization.antitone_relativeOptimalityGap_of_antitone_monotone
    hAnti hMono hIncPos (fun t ↦ (hBounds t).1)
  have hGapAnti : Antitone
      (fun t ↦ optimalityGapPercent (incumbentUpperBound I xSeq t) (zSeq t)) := fun t₁ t₂ hle ↦ by
    dsimp only; rw [optimalityGapPercent_def, optimalityGapPercent_def]
    exact mul_le_mul_of_nonneg_left (hRelAnti hle) (by norm_num)
  obtain ⟨t, htLe, hzEq, hIncEq, _⟩ := exactLbbd_finite_convergence hWF hScheme hTraj
  exact ⟨hGapAnti, t, htLe, by rw [optimalityGapPercent_eq_zero_iff (hIncPos t), hIncEq, hzEq]⟩

section Lbbd3Guarantees

variable {n : ℕ} {I : RoutingInstance n}
  {cuts : Set ((Fin (n + 1) → Fin I.maxTrips → ℝ) →
    (Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) → Prop)}
  {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
  {y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ}
  {σ : Fin I.maxTrips → ℝ} {zMaster lbMaster : ℝ}

/-- Relative optimality-gap guarantee for heuristic master stopping (`LBBD3`): if `(x, u, y, σ,
zMaster)` is feasible for the master problem over valid `cuts` within percentage gap `100 * ε` of a
valid master lower bound `lbMaster`, and an incumbent feasible schedule `trips` satisfies
`0 < scheduleCost I.cost trips ≤ zMaster`, then the master gap is nonnegative, `(1 - ε) * zMaster`
bounds `optimalRoutingCost I` from below, and `trips` has global percentage optimality gap in
`[0, 100 * ε]`. -/
theorem lbbd3_relative_gap_guarantee {ε : ℝ} {trips : Fin I.maxTrips → List (Fin (n + 1))}
    (hWF : IsWellFormedInstance I) (hCuts : ∀ cut ∈ cuts, IsTripOptimalityCut I cut)
    (hLbMaster : ∀ x' u' y' σ' z', IsMasterWithCutsFeasible I cuts x' u' y' σ' z' → lbMaster ≤ z')
    (hMFeas : IsMasterWithCutsFeasible I cuts x u y σ zMaster)
    (hGapMaster : optimalityGapPercent zMaster lbMaster ≤ 100 * ε)
    (hTrips : IsFeasibleSchedule I trips) (hCostPos : 0 < scheduleCost I.cost trips)
    (hStop : scheduleCost I.cost trips ≤ zMaster) :
    0 ≤ optimalityGapPercent zMaster lbMaster ∧ (1 - ε) * zMaster ≤ optimalRoutingCost I ∧
      ((1 - ε) * scheduleCost I.cost trips ≤ optimalRoutingCost I ∧
        optimalRoutingCost I ≤ scheduleCost I.cost trips) ∧
      (0 ≤ optimalityGapPercent (scheduleCost I.cost trips) (optimalRoutingCost I) ∧
        optimalityGapPercent (scheduleCost I.cost trips) (optimalRoutingCost I) ≤ 100 * ε) := by
  have hzPos : 0 < zMaster := lt_of_lt_of_le hCostPos hStop
  have hGapMNN := optimalityGapPercent_nonneg hzPos (hLbMaster x u y σ zMaster hMFeas)
  have hLbLeOpt : lbMaster ≤ optimalRoutingCost I :=
    le_optimalRoutingCost ⟨trips, hTrips⟩ fun t ht ↦
      zMaster_le_scheduleCost_of_isMin hCuts hLbMaster ht
  have hOptNN : 0 ≤ optimalRoutingCost I :=
    le_optimalRoutingCost ⟨trips, hTrips⟩ fun t _ ↦
      scheduleCost_nonneg (isWellFormedInstance_iff.mp hWF).2.2.2.2.2.1 t
  have hScaledZ : (1 - ε) * zMaster ≤ optimalRoutingCost I :=
    le_trans ((optimalityGapPercent_le_mul_iff hzPos).mp hGapMaster) hLbLeOpt
  have hScaledSched : (1 - ε) * scheduleCost I.cost trips ≤ optimalRoutingCost I := by
    rcases le_or_gt ε 1 with hε1 | h1ε
    · exact le_trans (mul_le_mul_of_nonneg_left hStop (by linarith)) hScaledZ
    · linarith [mul_neg_of_neg_of_pos (by linarith : 1 - ε < 0) hCostPos]
  have hOptLeSched : optimalRoutingCost I ≤ scheduleCost I.cost trips :=
    optimalRoutingCost_le_of_feasible hTrips
  exact ⟨hGapMNN, hScaledZ, ⟨hScaledSched, hOptLeSched⟩,
    ⟨optimalityGapPercent_nonneg hCostPos hOptLeSched,
      (optimalityGapPercent_le_mul_iff hCostPos).mpr hScaledSched⟩⟩

/-- Five-percent master optimality-gap specialization of `lbbd3_relative_gap_guarantee`: stopping
the master MIP within `5%` relative optimality gap and terminating LBBD once an incumbent schedule
satisfies `0 < scheduleCost I.cost trips ≤ zMaster` guarantees global optimality gap at most
`5%`. -/
theorem lbbd3_five_percent_guarantee {trips : Fin I.maxTrips → List (Fin (n + 1))}
    (hWF : IsWellFormedInstance I) (hCuts : ∀ cut ∈ cuts, IsTripOptimalityCut I cut)
    (hLbMaster : ∀ x' u' y' σ' z', IsMasterWithCutsFeasible I cuts x' u' y' σ' z' → lbMaster ≤ z')
    (hMFeas : IsMasterWithCutsFeasible I cuts x u y σ zMaster)
    (hGapMaster : optimalityGapPercent zMaster lbMaster ≤ 5)
    (hTrips : IsFeasibleSchedule I trips) (hCostPos : 0 < scheduleCost I.cost trips)
    (hStop : scheduleCost I.cost trips ≤ zMaster) :
    0 ≤ optimalityGapPercent zMaster lbMaster ∧ (1 - 5 / 100) * zMaster ≤ optimalRoutingCost I ∧
      ((1 - 5 / 100) * scheduleCost I.cost trips ≤ optimalRoutingCost I ∧
        optimalRoutingCost I ≤ scheduleCost I.cost trips) ∧
      (0 ≤ optimalityGapPercent (scheduleCost I.cost trips) (optimalRoutingCost I) ∧
        optimalityGapPercent (scheduleCost I.cost trips) (optimalRoutingCost I) ≤ 5) := by
  have hGapEps : optimalityGapPercent zMaster lbMaster ≤ 100 * (5 / 100 : ℝ) := by linarith
  obtain ⟨h0, h1, h2, h3, h4⟩ :=
    lbbd3_relative_gap_guarantee hWF hCuts hLbMaster hMFeas hGapEps hTrips hCostPos hStop
  exact ⟨h0, h1, h2, h3, by linarith⟩

end Lbbd3Guarantees

/-- Concrete realization on `circleInstance` of the loss of the unscaled master lower-bound
property under a `5%` master optimality gap: over a valid family of `integerLShapedTripCut`s with
exact master lower bound `lbMaster = 432`, there exists an integer-`σ` master-feasible solution
with `zMaster = ∑ r, σ r = 450` (`optimalityGapPercent zMaster lbMaster = 4 ≤ 5`) such that
`optimalRoutingCost circleInstance < zMaster`, while `(1 - 5 / 100) * zMaster ≤
optimalRoutingCost circleInstance`. -/
theorem exists_lbbd3_master_gt_optimalRoutingCost_circleInstance :
    ∃ (cuts : Set ((Fin 6 → Fin circleInstance.maxTrips → ℝ) →
        (Fin circleInstance.maxTrips → ℝ) → (Fin circleInstance.maxTrips → ℝ) → Prop))
      (lbMaster : ℝ) (x : Fin 6 → Fin circleInstance.maxTrips → ℝ)
      (u : Fin circleInstance.maxTrips → ℝ) (y : Fin 6 → Fin 6 → Fin circleInstance.maxTrips → ℝ)
      (σ : Fin circleInstance.maxTrips → ℝ) (zMaster : ℝ),
      (∀ cut ∈ cuts, IsTripOptimalityCut circleInstance cut) ∧
      IsMasterWithCutsFeasible circleInstance cuts x u y σ zMaster ∧ zMaster = ∑ r, σ r ∧
      (∀ x' u' y' σ' z',
        IsMasterWithCutsFeasible circleInstance cuts x' u' y' σ' z' → lbMaster ≤ z') ∧
      optimalityGapPercent zMaster lbMaster ≤ 5 ∧ optimalRoutingCost circleInstance < zMaster ∧
      (1 - 5 / 100) * zMaster ≤ optimalRoutingCost circleInstance := by
  have hWF := (isMetricInstance_iff.mp isMetricInstance_circleInstance).1
  have hScheme := isValidTightCutScheme_iff.mp (isValidTightCutScheme_integerLShapedTripCut hWF)
  let cuts : Set ((Fin 6 → Fin circleInstance.maxTrips → ℝ) →
      (Fin circleInstance.maxTrips → ℝ) → (Fin circleInstance.maxTrips → ℝ) → Prop) :=
    {cut | ∃ xBar uBar, (xBar, uBar) ∈ masterActiveDomain circleInstance ∧
      ∃ r, cut = integerLShapedTripCut circleInstance xBar r}
  have hCutsValid : ∀ cut ∈ cuts, IsTripOptimalityCut circleInstance cut := by
    rintro cut ⟨xBar, uBar, hDom, r, rfl⟩; exact (hScheme hDom r).1
  have hLb : ∀ x' u' y' σ' z',
      IsMasterWithCutsFeasible circleInstance cuts x' u' y' σ' z' → (432 : ℝ) ≤ z' := by
    intro x' u' y' σ' z' hFeas'
    have hDom' := hFeas'.mem_masterActiveDomain
    rw [isMasterWithCutsFeasible_iff] at hFeas'
    have hTight : ∀ r, clusterOptimalCost circleInstance (masterCluster x' r) ≤ σ' r :=
      fun r ↦ (hScheme hDom' r).2 u' σ' (hFeas'.2.2 _ ⟨x', u', hDom', r, rfl⟩)
    have hDomPair := mem_masterActiveDomain_iff.mp hDom'
    obtain ⟨_, _, _, _, _, hOptLe⟩ :=
      exists_feasibleSchedule_of_masterAssignment hWF hDomPair.1 hDomPair.2
    have hSigLeZ : ∑ r, σ' r ≤ z' :=
      (isRelaxedSubproblemFeasible_iff.mp hFeas'.2.1).2.2.2.2.2
    have hSumLe : ∑ r, clusterOptimalCost circleInstance (masterCluster x' r) ≤ ∑ r, σ' r :=
      Finset.sum_le_sum fun r _ ↦ hTight r
    rw [optimalRoutingCost_circleInstance] at hOptLe; linarith
  have hCirc := isFeasibleSchedule_circleSchedule.2
  obtain ⟨y₀, σ₀, hFeas₀, _, _⟩ :=
    schedule_induces_masterWithCutsFeasible hCutsValid hCirc.1
  rw [hCirc.2, isMasterWithCutsFeasible_iff] at hFeas₀
  have hRel₀ := isRelaxedSubproblemFeasible_iff.mp hFeas₀.2.1
  let σ₁ : Fin circleInstance.maxTrips → ℝ := fun r ↦ σ₀ r + 9
  let z₁ : ℝ := ∑ r : Fin circleInstance.maxTrips, σ₁ r
  have hCardTrips : (Finset.univ : Finset (Fin circleInstance.maxTrips)).card = 2 := by
    rw [Finset.card_univ, Fintype.card_fin, circleInstance_maxTrips]
  have hSum : z₁ = (∑ r, σ₀ r) + 18 := by
    dsimp only [z₁, σ₁]; rw [Finset.sum_add_distrib, Finset.sum_const, hCardTrips]; norm_num
  have hFeas₁ : IsMasterWithCutsFeasible circleInstance cuts
      (scheduleAssignment circleSchedule) (scheduleTripActive circleSchedule) y₀ σ₁ z₁ := by
    rw [isMasterWithCutsFeasible_iff]
    refine ⟨hFeas₀.1, isRelaxedSubproblemFeasible_iff.mpr
      ⟨hRel₀.1, hRel₀.2.1, hRel₀.2.2.1, hRel₀.2.2.2.1,
        fun r ↦ le_trans (hRel₀.2.2.2.2.1 r) (by dsimp only [σ₁]; linarith), le_rfl⟩, ?_⟩
    rintro cut ⟨xBar, uBar, hDom, r, rfl⟩; rw [integerLShapedTripCut_apply]
    have h0 := (integerLShapedTripCut_apply circleInstance xBar r _ _ _).mp
      (hFeas₀.2.2 _ ⟨xBar, uBar, hDom, r, rfl⟩)
    exact le_trans h0 (by dsimp only [σ₁]; linarith)
  have hSig₀Ge : (432 : ℝ) ≤ ∑ r, σ₀ r := hLb _ _ _ _ _ (isMasterWithCutsFeasible_iff.mpr
    ⟨hFeas₀.1, isRelaxedSubproblemFeasible_iff.mpr ⟨hRel₀.1, hRel₀.2.1, hRel₀.2.2.1,
      hRel₀.2.2.2.1, hRel₀.2.2.2.2.1, le_rfl⟩, hFeas₀.2.2⟩)
  have hz₁Eq450 : z₁ = 450 := by linarith [hRel₀.2.2.2.2.2]
  refine ⟨cuts, 432, scheduleAssignment circleSchedule, scheduleTripActive circleSchedule,
    y₀, σ₁, z₁, hCutsValid, hFeas₁, rfl, hLb, ?_, ?_, ?_⟩
  · rw [hz₁Eq450, optimalityGapPercent_apply]; norm_num
  · rw [optimalRoutingCost_circleInstance, hz₁Eq450]; norm_num
  · rw [optimalRoutingCost_circleInstance, hz₁Eq450]; norm_num

end Papers.arxiv_2106_01648

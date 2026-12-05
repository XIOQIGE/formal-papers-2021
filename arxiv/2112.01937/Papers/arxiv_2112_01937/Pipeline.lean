module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayukh Ghosh, Alex Kuiper, Roshan Mahes,
   Donato Maragno, "Learn Global and Optimize Local: A Data-Driven Methodology for Last-Mile
   Routing", arXiv:2112.01937, https://arxiv.org/abs/2112.01937. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01937.CostMatrix
public import Papers.arxiv_2112_01937.HierarchicalTSP
public import Papers.arxiv_2112_01937.Metrics
public import Papers.arxiv_2112_01937.ZoneSequence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Learn-Global-Optimize-Local Pipeline and Worked Instantiation

This module integrates `ZoneSequence`, `CostMatrix`, `HierarchicalTSP`, and `Metrics` into the
complete Learn-Global-Optimize-Local pipeline (Algorithms 1 and 2, Sections 3.1–3.3 and 4.1–4.3)
of Ghosh, Kuiper, Mahes, and Maragno (*Learn Global and Optimize Local: A Data-Driven Methodology
for Last-Mile Routing*, `arXiv:2112.01937`) under standard Lean axioms, together with a concrete
non-degenerate 3-zone, 6-stop planar Euclidean instantiation.

## Main declarations

- **Learning and cost construction**: `learnTransitionMatrix`,
  `learnTransitionMatrix_mem_rowStochastic`, `learnStationAdjustedCost`,
  `learnStationAdjustedCost_mem_Icc`, `learnLinearCost`,
  `learnLinearCost_eq_learnStationAdjustedCost`, and `learnStationAdjustedCost_return_eq_dist`.
- **Prediction and evaluation bridge**: `extractZoneSeq`, `zoneTourFromMTZ`, `predictedZoneSeq`,
  `optionStopCoords`, `euclideanStopCost`, `pipeline_isTSPTour`, `patchedDeliveryStops_nodup`,
  `pipeline_recovers_zoneSeq`, `pipeline_telescoping_cost`, `pipeline_fullTSP_lower_bound`,
  `pipeline_sdZone_self`, `pipeline_routeScore_self`, and `pipeline_routeScore_reverse`.
- **3-zone, 6-stop planar Euclidean instantiation**: `demoZoneOf`, `demoStation`,
  `demoStopCoords`, `demoHist`, `demoCenters`, `demo_transitionMatrix_mem_rowStochastic`,
  `demoCostMatrix`, `demoZoneTour`, `demoZoneTour_is_optimal`, `demoPaths`, `demoPaths_isChain`,
  `demoPatchedTour_isTSPTour`, `demoPaths_telescoping_cost`, `demo_fullTSP_lower_bound`,
  and `pipeline_routeScore_reverse_counterexample`.

## Source correspondence

- Appendix, Algorithm 1 and Section 3.1: `learnTransitionMatrix`,
  `learnTransitionMatrix_mem_rowStochastic`, `demoHist`.
- Sections 3.2 and 4.3, Eqs. (2)–(3): `learnStationAdjustedCost`, `learnLinearCost`,
  `learnLinearCost_eq_learnStationAdjustedCost`, `learnStationAdjustedCost_return_eq_dist`.
- Appendix, Algorithm 2 and Section 3.3: `extractZoneSeq`, `zoneTourFromMTZ`, `predictedZoneSeq`,
  `pipeline_isTSPTour`, `pipeline_recovers_zoneSeq`, `pipeline_telescoping_cost`,
  `pipeline_fullTSP_lower_bound`, and the 3-zone, 6-stop Euclidean instantiation.
- Section 4.1: `pipeline_sdZone_self`, `pipeline_routeScore_self`,
  `pipeline_routeScore_reverse`, and `pipeline_routeScore_reverse_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`: (1) Section 3.3 / Algorithm 2 patching uses fixed-endpoint
`IsFixedOTSP` (`IsOTSPPatchChain`), and (2) Section 4.1 `route_score` vanishes on full reversals
(`pipeline_routeScore_reverse`, `pipeline_routeScore_reverse_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2112_01937

section LearningAndCost

/-- Empirical zone-to-zone Markov transition matrix learned from historical stop-zone sequences
via `countMatrix` and row normalization `transitionMatrix`. -/
noncomputable def learnTransitionMatrix {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) : Matrix (Option Z) (Option Z) ℝ :=
  transitionMatrix (countMatrix hist)

/-- Definitional unfolding of `learnTransitionMatrix`. -/
lemma learnTransitionMatrix_def {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) :
    learnTransitionMatrix hist = transitionMatrix (countMatrix hist) :=
  rfl

/-- Entrywise evaluation of `learnTransitionMatrix`. -/
@[simp, grind =]
lemma learnTransitionMatrix_apply {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) (i j : Option Z) :
    learnTransitionMatrix hist i j = transitionMatrix (countMatrix hist) i j :=
  rfl

/-- Every entry of `learnTransitionMatrix hist` is nonnegative. -/
lemma learnTransitionMatrix_nonneg {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) (i j : Option Z) :
    0 ≤ learnTransitionMatrix hist i j :=
  transitionMatrix_nonneg (countMatrix hist) i j

/-- Every entry of `learnTransitionMatrix hist` is at most `1`. -/
lemma learnTransitionMatrix_le_one {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) (i j : Option Z) :
    learnTransitionMatrix hist i j ≤ 1 :=
  transitionMatrix_le_one (countMatrix hist) i j

private lemma exists_seqTransitions_pos_of_split {α : Type*} [DecidableEq α] :
    ∀ (l₁ : List α) (x : α) {l₂ : List α}, l₂ ≠ [] →
      ∃ y : α, 0 < seqTransitions (l₁ ++ x :: l₂) x y
  | [], x, [], hl₂ => absurd rfl hl₂
  | [], x, y :: ys, _ => by
    refine ⟨y, ?_⟩
    rw [List.nil_append, seqTransitions_cons_cons]
    simp
  | a :: l₁, x, l₂, hl₂ => by
    obtain ⟨y, hy⟩ := exists_seqTransitions_pos_of_split l₁ x hl₂
    refine ⟨y, ?_⟩
    have hne : l₁ ++ x :: l₂ ≠ [] := by
      cases l₁ <;> simp
    obtain ⟨b, rest, hbr⟩ := List.exists_cons_of_ne_nil hne
    rw [List.cons_append, hbr, seqTransitions_cons_cons]
    rw [hbr] at hy
    omega

private lemma le_sum_of_mem_nat {α : Type*} (f : α → ℕ) {a : α} {l : List α} (ha : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | hxs
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hxs) (Nat.le_add_left _ _)

/-- If `hist` is nonempty and every zone `z : Z` is visited in at least one historical route, then
`learnTransitionMatrix hist` is a row-stochastic Markov matrix on `Option Z`. -/
theorem learnTransitionMatrix_mem_rowStochastic {Z : Type*} [DecidableEq Z] [Fintype Z]
    {hist : List (List Z)} (hne : hist ≠ []) (hcov : ∀ z : Z, ∃ r ∈ hist, z ∈ r) :
    learnTransitionMatrix hist ∈ Matrix.rowStochastic ℝ (Option Z) := by
  rw [learnTransitionMatrix_def]
  refine transitionMatrix_mem_rowStochastic fun i => ?_
  cases i with
  | none =>
    rw [countMatrix_station_out hist]
    exact List.length_pos_of_ne_nil hne
  | some z =>
    obtain ⟨r, hr, hzr⟩ := hcov z
    have hzm : some z ∈ (toZoneSeq r).map some :=
      List.mem_map_of_mem (mem_toZoneSeq_iff.2 hzr)
    obtain ⟨m₁, m₂, hm⟩ := List.mem_iff_append.1 hzm
    have hm2 : m₂ ++ [none] ≠ [] := List.append_ne_nil_of_right_ne_nil m₂ (by simp)
    obtain ⟨j, hj⟩ := exists_seqTransitions_pos_of_split (none :: m₁) (some z) hm2
    have haug : augmentedZoneSeq (toZoneSeq r) = (none :: m₁) ++ some z :: (m₂ ++ [none]) := by
      rw [augmentedZoneSeq_def, hm]
      simp [List.append_assoc]
    rw [← haug] at hj
    have hle_cnt : seqTransitions (augmentedZoneSeq (toZoneSeq r)) (some z) j ≤
        countMatrix hist (some z) j := by
      rw [countMatrix_apply]
      exact le_sum_of_mem_nat
        (fun s => seqTransitions (augmentedZoneSeq (toZoneSeq s)) (some z) j) hr
    have hle_row : countMatrix hist (some z) j ≤ ∑ k : Option Z, countMatrix hist (some z) k :=
      Finset.single_le_sum (f := fun k => countMatrix hist (some z) k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

/-- Corollary deriving row stochasticity directly when `allZones hist = Finset.univ` on a nonempty
historical route list. -/
theorem learnTransitionMatrix_mem_rowStochastic_of_allZones {Z : Type*} [DecidableEq Z] [Fintype Z]
    {hist : List (List Z)} (hne : hist ≠ []) (hall : allZones hist = Finset.univ) :
    learnTransitionMatrix hist ∈ Matrix.rowStochastic ℝ (Option Z) := by
  refine learnTransitionMatrix_mem_rowStochastic hne fun z => ?_
  have hmem : (some z : Option Z) ∈ allZones hist := by
    rw [hall]
    exact Finset.mem_univ _
  rcases (mem_allZones_iff).1 hmem with hc | ⟨z', hz', hr⟩
  · exact absurd hc (Option.some_ne_none z)
  · exact (Option.some.inj hz') ▸ hr

/-- Station-adjusted global zone cost matrix learned from historical routes `hist`, zone/station
centers `centers`, and station-departure, zone-to-zone, and station-return weights
`ω_F`, `ω_Z`, `ω_L`. -/
noncomputable def learnStationAdjustedCost {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) (centers : Option Z → EuclideanSpace ℝ (Fin 2))
    (ω_F ω_Z ω_L : ℝ) : Matrix (Option Z) (Option Z) ℝ :=
  generalCostMatrix (stationWeightMatrix none ω_F ω_Z ω_L)
    (normalizedDistMatrix centers) (learnTransitionMatrix hist)

/-- Definitional unfolding of `learnStationAdjustedCost`. -/
lemma learnStationAdjustedCost_def {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) (centers : Option Z → EuclideanSpace ℝ (Fin 2))
    (ω_F ω_Z ω_L : ℝ) :
    learnStationAdjustedCost hist centers ω_F ω_Z ω_L =
      generalCostMatrix (stationWeightMatrix none ω_F ω_Z ω_L)
        (normalizedDistMatrix centers) (learnTransitionMatrix hist) :=
  rfl

/-- Entrywise evaluation of `learnStationAdjustedCost`. -/
@[simp, grind =]
lemma learnStationAdjustedCost_apply {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) (centers : Option Z → EuclideanSpace ℝ (Fin 2))
    (ω_F ω_Z ω_L : ℝ) (i j : Option Z) :
    learnStationAdjustedCost hist centers ω_F ω_Z ω_L i j =
      generalCostMatrix (stationWeightMatrix none ω_F ω_Z ω_L)
        (normalizedDistMatrix centers) (learnTransitionMatrix hist) i j :=
  rfl

/-- Diagonal entries of `learnStationAdjustedCost` vanish. -/
lemma learnStationAdjustedCost_diag {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) (centers : Option Z → EuclideanSpace ℝ (Fin 2))
    (ω_F ω_Z ω_L : ℝ) (i : Option Z) :
    learnStationAdjustedCost hist centers ω_F ω_Z ω_L i i = 0 := by
  rw [learnStationAdjustedCost_apply, generalCostMatrix_diag]

/-- Every entry of `learnStationAdjustedCost` lies in `[0, 1]` whenever `ω_F, ω_Z, ω_L ∈ [0, 1]`. -/
theorem learnStationAdjustedCost_mem_Icc {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) (centers : Option Z → EuclideanSpace ℝ (Fin 2))
    {ω_F ω_Z ω_L : ℝ} (hF : ω_F ∈ Set.Icc (0 : ℝ) 1) (hZ : ω_Z ∈ Set.Icc (0 : ℝ) 1)
    (hL : ω_L ∈ Set.Icc (0 : ℝ) 1) (i j : Option Z) :
    learnStationAdjustedCost hist centers ω_F ω_Z ω_L i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [learnStationAdjustedCost_apply, learnTransitionMatrix_def]
  exact generalCostMatrix_mem_Icc
    (stationWeightMatrix_mem_Icc none hF hZ hL i j)
    ⟨normalizedDistMatrix_nonneg centers i j, normalizedDistMatrix_le_one centers i j⟩
    ⟨transitionMatrix_nonneg (countMatrix hist) i j,
      transitionMatrix_le_one (countMatrix hist) i j⟩

/-- Uniform-weight linear cost matrix learned from historical routes `hist`, zone/station centers
`centers`, and scalar weight `ω`. -/
noncomputable def learnLinearCost {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) (centers : Option Z → EuclideanSpace ℝ (Fin 2))
    (ω : ℝ) : Matrix (Option Z) (Option Z) ℝ :=
  linearCostMatrix ω (normalizedDistMatrix centers) (learnTransitionMatrix hist)

/-- Definitional unfolding of `learnLinearCost`. -/
lemma learnLinearCost_def {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) (centers : Option Z → EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    learnLinearCost hist centers ω =
      linearCostMatrix ω (normalizedDistMatrix centers) (learnTransitionMatrix hist) :=
  rfl

/-- Entrywise evaluation of `learnLinearCost`. -/
@[simp, grind =]
lemma learnLinearCost_apply {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) (centers : Option Z → EuclideanSpace ℝ (Fin 2))
    (ω : ℝ) (i j : Option Z) :
    learnLinearCost hist centers ω i j =
      linearCostMatrix ω (normalizedDistMatrix centers) (learnTransitionMatrix hist) i j :=
  rfl

/-- Every entry of `learnLinearCost` lies in `[0, 1]` whenever `ω ∈ [0, 1]`. -/
theorem learnLinearCost_mem_Icc {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) (centers : Option Z → EuclideanSpace ℝ (Fin 2))
    {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) (i j : Option Z) :
    learnLinearCost hist centers ω i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [learnLinearCost_apply, learnTransitionMatrix_def, linearCostMatrix_eq_generalCostMatrix none]
  exact generalCostMatrix_mem_Icc
    (stationWeightMatrix_mem_Icc none hω hω hω i j)
    ⟨normalizedDistMatrix_nonneg centers i j, normalizedDistMatrix_le_one centers i j⟩
    ⟨transitionMatrix_nonneg (countMatrix hist) i j,
      transitionMatrix_le_one (countMatrix hist) i j⟩

/-- The uniform-weight cost matrix `learnLinearCost` coincides with `learnStationAdjustedCost`
when `ω_F = ω_Z = ω_L = ω`. -/
theorem learnLinearCost_eq_learnStationAdjustedCost {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) (centers : Option Z → EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    learnLinearCost hist centers ω = learnStationAdjustedCost hist centers ω ω ω := by
  rw [learnLinearCost_def, learnStationAdjustedCost_def]
  exact linearCostMatrix_eq_generalCostMatrix none ω _ _

/-- When the return weight is set to `ω_L = 1`, the learned cost of returning from any zone `z` to
the station `none` depends solely on normalized distance. -/
theorem learnStationAdjustedCost_return_eq_dist {Z : Type*} [DecidableEq Z] [Fintype Z]
    (hist : List (List Z)) (centers : Option Z → EuclideanSpace ℝ (Fin 2))
    (ω_F ω_Z : ℝ) (z : Z) :
    learnStationAdjustedCost hist centers ω_F ω_Z 1 (some z) none =
      normalizedDistMatrix centers (some z) none := by
  rw [learnStationAdjustedCost_apply]
  exact generalCostMatrix_stationWeight_omegaL_one none ω_F ω_Z _ _ (Option.some_ne_none z)

end LearningAndCost

section PredictionAndEvaluationBridge

/-- Extracts the ordered sequence of zones visited after departing the station from a global
tour on `Option Z`. -/
def extractZoneSeq {Z : Type*} (zoneTour : List (Option Z)) : List Z :=
  zoneTour.tail.filterMap id

/-- Definitional unfolding of `extractZoneSeq`. -/
lemma extractZoneSeq_def {Z : Type*} (zoneTour : List (Option Z)) :
    extractZoneSeq zoneTour = zoneTour.tail.filterMap id :=
  rfl

/-- Membership in `extractZoneSeq zoneTour` is equivalent to membership of `some z` in
`zoneTour.tail`. -/
@[simp]
theorem mem_extractZoneSeq_iff {Z : Type*} {zoneTour : List (Option Z)} {z : Z} :
    z ∈ extractZoneSeq zoneTour ↔ some z ∈ zoneTour.tail := by
  rw [extractZoneSeq_def, List.mem_filterMap]
  exact ⟨fun ⟨_, ha, hid⟩ => hid ▸ ha, fun hz => ⟨some z, hz, rfl⟩⟩

private lemma map_some_filterMap_id {α : Type*} :
    ∀ l : List (Option α), (∀ v ∈ l, ∃ a : α, v = some a) → (l.filterMap id).map some = l
  | [], _ => rfl
  | v :: ls, hl => by
    rcases hl v List.mem_cons_self with ⟨a, rfl⟩
    dsimp only [List.filterMap_cons, id_eq]
    rw [List.map_cons, map_some_filterMap_id ls (fun w hw => hl w (List.mem_cons_of_mem _ hw))]

/-- Lifting `extractZoneSeq zoneTour` back through `some` recovers `zoneTour.tail` for any valid
global TSP tour starting at `none`. -/
theorem map_some_extractZoneSeq {Z : Type*} [Fintype Z] {zoneTour : List (Option Z)}
    (ht : IsTSPTour (none : Option Z) zoneTour) :
    (extractZoneSeq zoneTour).map some = zoneTour.tail := by
  obtain ⟨rest, hrest⟩ := isTSPTour_head ht
  have hnodup : (none :: rest).Nodup := hrest ▸ ((isTSPTour_def none zoneTour).1 ht).2.1
  have hnone : none ∉ rest := (List.nodup_cons.1 hnodup).1
  rw [extractZoneSeq_def, hrest, List.tail_cons]
  refine map_some_filterMap_id rest fun v hv => ?_
  cases v with
  | none => exact absurd hv hnone
  | some z => exact ⟨z, rfl⟩

/-- The extracted zone sequence of a valid global TSP tour has no duplicate zones. -/
theorem extractZoneSeq_nodup {Z : Type*} [Fintype Z] {zoneTour : List (Option Z)}
    (ht : IsTSPTour (none : Option Z) zoneTour) :
    (extractZoneSeq zoneTour).Nodup := by
  obtain ⟨rest, hrest⟩ := isTSPTour_head ht
  have hnodup : (none :: rest).Nodup := hrest ▸ ((isTSPTour_def none zoneTour).1 ht).2.1
  have htail : zoneTour.tail.Nodup := by
    rw [hrest, List.tail_cons]
    exact (List.nodup_cons.1 hnodup).2
  rw [← map_some_extractZoneSeq ht] at htail
  exact List.Nodup.of_map some htail

/-- Every zone `z : Z` occurs in the extracted zone sequence of any valid global TSP tour on
`Option Z`. -/
theorem mem_extractZoneSeq_of_isTSPTour {Z : Type*} [Fintype Z] {zoneTour : List (Option Z)}
    (ht : IsTSPTour (none : Option Z) zoneTour) (z : Z) :
    z ∈ extractZoneSeq zoneTour := by
  obtain ⟨rest, hrest⟩ := isTSPTour_head ht
  have hmem : (some z : Option Z) ∈ zoneTour := mem_of_isTSPTour ht (some z)
  rw [hrest, List.mem_cons] at hmem
  rcases hmem with hnone | hrest_mem
  · exact absurd hnone (Option.some_ne_none z)
  · rw [mem_extractZoneSeq_iff, hrest, List.tail_cons]
    exact hrest_mem

/-- Length of `extractZoneSeq zoneTour` equals `Fintype.card Z` for any valid global TSP tour. -/
theorem extractZoneSeq_length_of_isTSPTour {Z : Type*} [Fintype Z] {zoneTour : List (Option Z)}
    (ht : IsTSPTour (none : Option Z) zoneTour) :
    (extractZoneSeq zoneTour).length = Fintype.card Z := by
  have hlen : zoneTour.length = Fintype.card (Option Z) :=
    ((isTSPTour_def none zoneTour).1 ht).2.2
  have hcard : Fintype.card (Option Z) = Fintype.card Z + 1 := Fintype.card_option
  obtain ⟨rest, hrest⟩ := isTSPTour_head ht
  have hmap := congrArg List.length (map_some_extractZoneSeq ht)
  rw [List.length_map] at hmap
  rw [hrest, List.length_cons] at hlen
  have htail : zoneTour.tail.length = rest.length := by rw [hrest, List.tail_cons]
  omega

/-- For nonempty zone type `Z`, the extracted zone sequence of any valid global TSP tour is
nonempty. -/
theorem extractZoneSeq_ne_nil {Z : Type*} [Fintype Z] [Nonempty Z] {zoneTour : List (Option Z)}
    (ht : IsTSPTour (none : Option Z) zoneTour) :
    extractZoneSeq zoneTour ≠ [] := by
  obtain ⟨z⟩ := ‹Nonempty Z›
  exact List.ne_nil_of_mem (mem_extractZoneSeq_of_isTSPTour ht z)

/-- Global zone TSP tour extracted from a feasible MTZ solution on `Option Z`. -/
noncomputable def zoneTourFromMTZ {Z : Type*} [Fintype Z]
    {x : Option Z → Option Z → ℕ} {u : Option Z → ℝ}
    (h : IsMTZSolution (none : Option Z) x u) : List (Option Z) :=
  (isTSPTour_of_isMTZSolution h).choose

/-- `zoneTourFromMTZ` produces a valid Hamiltonian TSP tour anchored at the station `none`. -/
theorem zoneTourFromMTZ_isTSPTour {Z : Type*} [Fintype Z]
    {x : Option Z → Option Z → ℕ} {u : Option Z → ℝ}
    (h : IsMTZSolution (none : Option Z) x u) :
    IsTSPTour (none : Option Z) (zoneTourFromMTZ h) :=
  (isTSPTour_of_isMTZSolution h).choose_spec.1

/-- `zoneTourFromMTZ` preserves the MTZ objective cost for every arc cost function `c`. -/
theorem tourCost_zoneTourFromMTZ {Z : Type*} [Fintype Z]
    {x : Option Z → Option Z → ℕ} {u : Option Z → ℝ}
    (h : IsMTZSolution (none : Option Z) x u) (c : Option Z → Option Z → ℝ) :
    tourCost c (zoneTourFromMTZ h) = mtzObj c x :=
  (isTSPTour_of_isMTZSolution h).choose_spec.2 c

/-- Predicted zone sequence extracted from a feasible MTZ solution on `Option Z`. -/
noncomputable def predictedZoneSeq {Z : Type*} [Fintype Z]
    {x : Option Z → Option Z → ℕ} {u : Option Z → ℝ}
    (h : IsMTZSolution (none : Option Z) x u) : List Z :=
  extractZoneSeq (zoneTourFromMTZ h)

/-- Definitional unfolding of `predictedZoneSeq`. -/
lemma predictedZoneSeq_def {Z : Type*} [Fintype Z]
    {x : Option Z → Option Z → ℕ} {u : Option Z → ℝ}
    (h : IsMTZSolution (none : Option Z) x u) :
    predictedZoneSeq h = extractZoneSeq (zoneTourFromMTZ h) :=
  rfl

/-- `predictedZoneSeq` is duplicate-free. -/
theorem predictedZoneSeq_nodup {Z : Type*} [Fintype Z]
    {x : Option Z → Option Z → ℕ} {u : Option Z → ℝ}
    (h : IsMTZSolution (none : Option Z) x u) :
    (predictedZoneSeq h).Nodup :=
  extractZoneSeq_nodup (zoneTourFromMTZ_isTSPTour h)

/-- Every zone belongs to `predictedZoneSeq h`. -/
theorem mem_predictedZoneSeq {Z : Type*} [Fintype Z]
    {x : Option Z → Option Z → ℕ} {u : Option Z → ℝ}
    (h : IsMTZSolution (none : Option Z) x u) (z : Z) :
    z ∈ predictedZoneSeq h :=
  mem_extractZoneSeq_of_isTSPTour (zoneTourFromMTZ_isTSPTour h) z

/-- For nonempty zone type `Z`, `predictedZoneSeq h` is nonempty. -/
theorem predictedZoneSeq_ne_nil {Z : Type*} [Fintype Z] [Nonempty Z]
    {x : Option Z → Option Z → ℕ} {u : Option Z → ℝ}
    (h : IsMTZSolution (none : Option Z) x u) :
    predictedZoneSeq h ≠ [] :=
  extractZoneSeq_ne_nil (zoneTourFromMTZ_isTSPTour h)

/-- Lifts station and delivery-stop planar coordinates to `Option S`. -/
noncomputable def optionStopCoords {S : Type*} (station : EuclideanSpace ℝ (Fin 2))
    (stopCoords : S → EuclideanSpace ℝ (Fin 2)) : Option S → EuclideanSpace ℝ (Fin 2)
  | none => station
  | some s => stopCoords s

/-- Entrywise evaluation of `optionStopCoords` at the station `none`. -/
@[simp]
lemma optionStopCoords_none {S : Type*} (station : EuclideanSpace ℝ (Fin 2))
    (stopCoords : S → EuclideanSpace ℝ (Fin 2)) :
    optionStopCoords station stopCoords none = station :=
  rfl

/-- Entrywise evaluation of `optionStopCoords` at a delivery stop `some s`. -/
@[simp]
lemma optionStopCoords_some {S : Type*} (station : EuclideanSpace ℝ (Fin 2))
    (stopCoords : S → EuclideanSpace ℝ (Fin 2)) (s : S) :
    optionStopCoords station stopCoords (some s) = stopCoords s :=
  rfl

/-- Euclidean travel cost matrix over `Option S` induced by station coordinates `station` and
stop coordinates `stopCoords`. -/
noncomputable def euclideanStopCost {S : Type*} (station : EuclideanSpace ℝ (Fin 2))
    (stopCoords : S → EuclideanSpace ℝ (Fin 2)) : Option S → Option S → ℝ :=
  fun u v => rawDistMatrix (optionStopCoords station stopCoords) u v

/-- Definitional unfolding of `euclideanStopCost`. -/
@[simp, grind =]
lemma euclideanStopCost_apply {S : Type*} (station : EuclideanSpace ℝ (Fin 2))
    (stopCoords : S → EuclideanSpace ℝ (Fin 2)) (u v : Option S) :
    euclideanStopCost station stopCoords u v =
      dist (optionStopCoords station stopCoords u) (optionStopCoords station stopCoords v) :=
  rawDistMatrix_apply _ u v

/-- End-to-end tour validity: patching local fixed-endpoint OTSP paths along the global tour's
extracted zone sequence yields a valid Hamiltonian TSP tour covering the station and all stops. -/
theorem pipeline_isTSPTour {S Z : Type*} [Fintype S] [DecidableEq S] [Fintype Z] [DecidableEq Z]
    {zoneOf : S → Z} {zoneTour : List (Option Z)} {paths : List (List (Option S))}
    (ht : IsTSPTour (none : Option Z) zoneTour)
    (hchain : IsOTSPPatchChain zoneOf none (extractZoneSeq zoneTour) paths) :
    IsTSPTour (none : Option S) (patchOTSPPaths none paths) :=
  patchOTSPPaths_isTSPTour hchain fun s => mem_extractZoneSeq_of_isTSPTour ht (zoneOf s)

/-- Every vertex in `Option S` (both the station `none` and every delivery stop `some s`) is
visited by the patched pipeline tour. -/
theorem pipeline_covers_all_stops {S Z : Type*} [Fintype S] [DecidableEq S]
    [Fintype Z] [DecidableEq Z] {zoneOf : S → Z} {zoneTour : List (Option Z)}
    {paths : List (List (Option S))} (ht : IsTSPTour (none : Option Z) zoneTour)
    (hchain : IsOTSPPatchChain zoneOf none (extractZoneSeq zoneTour) paths) (v : Option S) :
    v ∈ patchOTSPPaths none paths :=
  mem_of_isTSPTour (pipeline_isTSPTour ht hchain) v

/-- End-to-end tour validity starting directly from a feasible MTZ solution on `Option Z`. -/
theorem pipeline_isTSPTour_of_mtz {S Z : Type*} [Fintype S] [DecidableEq S]
    [Fintype Z] [DecidableEq Z] {zoneOf : S → Z}
    {x : Option Z → Option Z → ℕ} {u : Option Z → ℝ}
    (hmtz : IsMTZSolution (none : Option Z) x u) {paths : List (List (Option S))}
    (hchain : IsOTSPPatchChain zoneOf none (predictedZoneSeq hmtz) paths) :
    IsTSPTour (none : Option S) (patchOTSPPaths none paths) :=
  pipeline_isTSPTour (zoneTourFromMTZ_isTSPTour hmtz) hchain

/-- The sequence of patched delivery stops extracted from any OTSP patch chain has no duplicate
stops. -/
theorem patchedDeliveryStops_nodup {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    {zoneOf : S → Z} {zones : List Z} {paths : List (List (Option S))}
    (hchain : IsOTSPPatchChain zoneOf none zones paths) :
    (patchedDeliveryStops paths).Nodup := by
  have hnodup : (patchOTSPPaths none paths).Nodup := (patchOTSPPaths_covers hchain).2.1
  have htail : (patchOTSPPaths none paths).tail.Nodup := by
    rw [patchOTSPPaths_def, List.tail_cons]
    rw [patchOTSPPaths_def, List.nodup_cons] at hnodup
    exact hnodup.2
  rw [← map_some_patchedDeliveryStops hchain] at htail
  exact List.Nodup.of_map some htail

/-- End-to-end zone recovery: reducing the zone sequence of the patched delivery stops via
`toZoneSeq` recovers `extractZoneSeq zoneTour` identically. -/
theorem pipeline_recovers_zoneSeq {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    {zoneOf : S → Z} {zoneTour : List (Option Z)} {paths : List (List (Option S))}
    (hchain : IsOTSPPatchChain zoneOf none (extractZoneSeq zoneTour) paths) :
    toZoneSeq ((patchedDeliveryStops paths).map zoneOf) = extractZoneSeq zoneTour :=
  toZoneSeq_patchOTSPPaths_eq hchain

/-- End-to-end telescoping cost identity for the hierarchical pipeline under stop cost
`stopCost`. -/
theorem pipeline_telescoping_cost {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    (stopCost : Option S → Option S → ℝ) {zoneOf : S → Z} {zoneTour : List (Option Z)}
    {paths : List (List (Option S))}
    (hchain : IsOTSPPatchChain zoneOf none (extractZoneSeq zoneTour) paths) :
    (paths.map (pathCost stopCost)).sum =
      tourCost stopCost (patchOTSPPaths none paths) +
        (paths.dropLast.map (patchBridgePenalty stopCost)).sum :=
  sum_pathCost_isOTSPPatchChain stopCost hchain

/-- End-to-end global lower bound: the full-route optimal TSP cost is at most the patched tour
cost produced by the hierarchical pipeline. -/
theorem pipeline_fullTSP_lower_bound {S Z : Type*} [Fintype S] [DecidableEq S]
    [Fintype Z] [DecidableEq Z] (stopCost : Option S → Option S → ℝ)
    {zoneOf : S → Z} {zoneTour : List (Option Z)} {paths : List (List (Option S))}
    (ht : IsTSPTour (none : Option Z) zoneTour)
    (hchain : IsOTSPPatchChain zoneOf none (extractZoneSeq zoneTour) paths) :
    optimalTSPCost stopCost (none : Option S) ≤ tourCost stopCost (patchOTSPPaths none paths) :=
  optimalTSPCost_le_tourCost stopCost (pipeline_isTSPTour ht hchain)

/-- The predicted zone sequence and the reduced zone sequence of the patched delivery stops have
zero zone sequence deviation (`sdZone = 0`). -/
theorem pipeline_sdZone_self {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    {zoneOf : S → Z} {zoneTour : List (Option Z)} {paths : List (List (Option S))}
    (hchain : IsOTSPPatchChain zoneOf none (extractZoneSeq zoneTour) paths) :
    sdZone (extractZoneSeq zoneTour) (toZoneSeq ((patchedDeliveryStops paths).map zoneOf)) = 0 := by
  rw [sdZone_def, toZoneSeq_patchOTSPPaths_eq hchain]
  exact sdSeq_self (isOTSPPatchChain_zones_nodup hchain)

/-- On an exactly recovered delivery tour `tour := patchedDeliveryStops paths` under a
diagonal-minimal travel-time matrix `t`, both `sdSeq` and `routeScore` vanish identically. -/
theorem pipeline_routeScore_self {m : ℕ} [NeZero m] {Z : Type*} [DecidableEq Z]
    {t : Fin m → Fin m → ℝ} (hdiag : ∀ i a b, t i i ≤ t a b)
    {zoneOf : Fin m → Z} {zones : List Z}
    {paths : List (List (Option (Fin m)))}
    (hchain : IsOTSPPatchChain zoneOf none zones paths) :
    let tour := patchedDeliveryStops paths
    sdSeq tour tour = 0 ∧ routeScore t tour tour = 0 :=
  ⟨sdSeq_self (patchedDeliveryStops_nodup hchain),
    routeScore_self hdiag (patchedDeliveryStops_nodup hchain)⟩

/-- General reversal degeneracy for any patched pipeline delivery tour with at least `3` stops:
reversing the delivery tour strictly changes the sequence (`0 < erpEdit`) while scoring `0`. -/
theorem pipeline_routeScore_reverse {m : ℕ} [NeZero m] {Z : Type*} [Fintype Z] [DecidableEq Z]
    (t : Fin m → Fin m → ℝ) {zoneOf : Fin m → Z} {zoneTour : List (Option Z)}
    {paths : List (List (Option (Fin m)))} (hm : 3 ≤ m)
    (ht : IsTSPTour (none : Option Z) zoneTour)
    (hchain : IsOTSPPatchChain zoneOf none (extractZoneSeq zoneTour) paths) :
    let tour := patchedDeliveryStops paths
    tour.reverse ≠ tour ∧ 0 < erpEdit tour tour.reverse ∧ routeScore t tour tour.reverse = 0 := by
  have htour := pipeline_isTSPTour ht hchain
  have hlen_full : (patchOTSPPaths none paths).length = Fintype.card (Option (Fin m)) :=
    ((isTSPTour_def none _).1 htour).2.2
  have hlen_tail : (patchOTSPPaths none paths).tail.length = m := by
    have hcard : Fintype.card (Option (Fin m)) = m + 1 := by simp
    rw [patchOTSPPaths_def, List.length_cons] at hlen_full
    rw [patchOTSPPaths_def, List.tail_cons]
    omega
  have hlen : (patchedDeliveryStops paths).length = m := by
    have hmap := congrArg List.length (map_some_patchedDeliveryStops hchain)
    simpa [hlen_tail] using hmap
  exact routeScore_reverse_eq_zero t (patchedDeliveryStops_nodup hchain) (hlen.symm ▸ hm)

end PredictionAndEvaluationBridge

section ThreeZoneSixStopDemo

/-- Zone assignment for the 3-zone, 6-stop planar Euclidean benchmark: stops `0, 1` in Zone `0`,
`2, 3` in Zone `1`, and `4, 5` in Zone `2`. -/
def demoZoneOf : Fin 6 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2

/-- Depot station coordinate `(0, 0)` for the 3-zone, 6-stop planar benchmark. -/
noncomputable def demoStation : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]

/-- Planar Euclidean coordinates of the 6 delivery stops: Zone `0` at `(1, 0), (2, 0)`, Zone `1`
at `(3, 2), (3, 4)`, and Zone `2` at `(0, 4), (0, 2)`. -/
noncomputable def demoStopCoords : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[2, 0]
  | 2 => !₂[3, 2]
  | 3 => !₂[3, 4]
  | 4 => !₂[0, 4]
  | 5 => !₂[0, 2]

/-- Historical stop-zone sequences matching the three worked route-reduction examples. -/
def demoHist : List (List (Fin 3)) :=
  [[0, 0, 0, 1, 2, 2], [2, 0, 0, 1, 2, 2], [0, 2, 0, 1, 1, 0]]

/-- `demoHist` agrees with the zone sequences extracted from `benchmarkRoute1..3`. -/
theorem demoHist_eq_benchmark :
    demoHist = [routeZones benchmarkRoute1, routeZones benchmarkRoute2,
      routeZones benchmarkRoute3] :=
  benchmark_routeZones.symm

/-- Zone and station centers computed as centroids `zoneCenter` of the stops belonging to each
zone, anchored at `demoStation` for `none`. -/
noncomputable def demoCenters : Option (Fin 3) → EuclideanSpace ℝ (Fin 2)
  | none => demoStation
  | some z => zoneCenter demoStopCoords (Finset.univ.filter fun s : Fin 6 => demoZoneOf s = z)

/-- The station center `demoCenters none` equals `(0, 0)`. -/
theorem demoCenters_none : demoCenters none = !₂[0, 0] := rfl

/-- The centroid `demoCenters (some 0)` of Zone `0` equals `(3 / 2, 0)`. -/
theorem demoCenters_zero : demoCenters (some 0) = !₂[3 / 2, 0] := by
  have hfil : (Finset.univ.filter fun s : Fin 6 => demoZoneOf s = 0) = {0, 1} := by decide
  rw [demoCenters, zoneCenter_def, hfil, Finset.card_pair (by decide),
    Finset.sum_pair (by decide)]
  ext i
  fin_cases i
  · simp [demoStopCoords]; norm_num
  · simp [demoStopCoords]

/-- The centroid `demoCenters (some 1)` of Zone `1` equals `(3, 3)`. -/
theorem demoCenters_one : demoCenters (some 1) = !₂[3, 3] := by
  have hfil : (Finset.univ.filter fun s : Fin 6 => demoZoneOf s = 1) = {2, 3} := by decide
  rw [demoCenters, zoneCenter_def, hfil, Finset.card_pair (by decide),
    Finset.sum_pair (by decide)]
  ext i
  fin_cases i <;> simp [demoStopCoords] <;> norm_num

/-- The centroid `demoCenters (some 2)` of Zone `2` equals `(0, 3)`. -/
theorem demoCenters_two : demoCenters (some 2) = !₂[0, 3] := by
  have hfil : (Finset.univ.filter fun s : Fin 6 => demoZoneOf s = 2) = {4, 5} := by decide
  rw [demoCenters, zoneCenter_def, hfil, Finset.card_pair (by decide),
    Finset.sum_pair (by decide)]
  ext i
  fin_cases i
  · simp [demoStopCoords]
  · simp [demoStopCoords]; norm_num

/-- The Markov transition matrix learned from `demoHist` is row-stochastic on `Option (Fin 3)`. -/
theorem demo_transitionMatrix_mem_rowStochastic :
    learnTransitionMatrix demoHist ∈ Matrix.rowStochastic ℝ (Option (Fin 3)) := by
  refine learnTransitionMatrix_mem_rowStochastic (by simp [demoHist]) fun z => ?_
  fin_cases z
  · exact ⟨[0, 0, 0, 1, 2, 2], by simp [demoHist], by decide⟩
  · exact ⟨[0, 0, 0, 1, 2, 2], by simp [demoHist], by decide⟩
  · exact ⟨[0, 0, 0, 1, 2, 2], by simp [demoHist], by decide⟩

private lemma demoDist_none_zero : dist (demoCenters none) (demoCenters (some 0)) = 3 / 2 := by
  have hsum : ∑ i : Fin 2, dist ((!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) i)
      ((!₂[3 / 2, 0] : EuclideanSpace ℝ (Fin 2)) i) ^ 2 = (3 / 2) ^ 2 := by
    simp [Fin.sum_univ_two, Real.dist_eq]
  rw [demoCenters_none, demoCenters_zero, EuclideanSpace.dist_eq, hsum, Real.sqrt_sq (by norm_num)]

private lemma demoDist_none_one :
    dist (demoCenters none) (demoCenters (some 1)) = Real.sqrt 18 := by
  rw [demoCenters_none, demoCenters_one, EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq]
  norm_num

private lemma demoDist_none_two : dist (demoCenters none) (demoCenters (some 2)) = 3 := by
  rw [demoCenters_none, demoCenters_two, EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq]

private lemma demoDist_zero_one :
    dist (demoCenters (some 0)) (demoCenters (some 1)) = Real.sqrt (45 / 4) := by
  rw [demoCenters_zero, demoCenters_one, EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq]
  norm_num

private lemma demoDist_zero_two :
    dist (demoCenters (some 0)) (demoCenters (some 2)) = Real.sqrt (45 / 4) := by
  rw [demoCenters_zero, demoCenters_two, EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq]
  norm_num

private lemma demoDist_one_two : dist (demoCenters (some 1)) (demoCenters (some 2)) = 3 := by
  rw [demoCenters_one, demoCenters_two, EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq]

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i; decide

/-- Maximum pairwise Euclidean distance between `demoCenters` is `Real.sqrt 18`. -/
theorem demo_maxDist : maxMatrixEntry (rawDistMatrix demoCenters) = Real.sqrt 18 := by
  apply le_antisymm
  · refine maxMatrixEntry_le fun i j => ?_
    have h3 : (3 : ℝ) ≤ Real.sqrt 18 := by
      rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h32 : (3 / 2 : ℝ) ≤ Real.sqrt 18 := by linarith
    have h45 : Real.sqrt (45 / 4) ≤ Real.sqrt 18 := Real.sqrt_le_sqrt (by norm_num)
    rcases i with _ | i <;> rcases j with _ | j <;> simp only [rawDistMatrix_apply]
    · simp
    · rcases fin3_cases j with rfl | rfl | rfl
      · rw [demoDist_none_zero]; exact h32
      · rw [demoDist_none_one]
      · rw [demoDist_none_two]; exact h3
    · rcases fin3_cases i with rfl | rfl | rfl
      · rw [dist_comm, demoDist_none_zero]; exact h32
      · rw [dist_comm, demoDist_none_one]
      · rw [dist_comm, demoDist_none_two]; exact h3
    · rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl
      · simp
      · rw [demoDist_zero_one]; exact h45
      · rw [demoDist_zero_two]; exact h45
      · rw [dist_comm, demoDist_zero_one]; exact h45
      · simp
      · rw [demoDist_one_two]; exact h3
      · rw [dist_comm, demoDist_zero_two]; exact h45
      · rw [dist_comm, demoDist_one_two]; exact h3
      · simp
  · rw [← demoDist_none_one]
    exact le_maxMatrixEntry (rawDistMatrix demoCenters) none (some 1)

/-- Station-adjusted learned cost matrix on the 3-zone benchmark with `(ω_F, ω_Z, ω_L) =
(1 / 5, 4 / 5, 1)`. -/
noncomputable def demoCostMatrix : Matrix (Option (Fin 3)) (Option (Fin 3)) ℝ :=
  learnStationAdjustedCost demoHist demoCenters (1 / 5) (4 / 5) 1

/-- Every entry of `demoCostMatrix` lies in `[0, 1]`. -/
theorem demoCostMatrix_mem_Icc (i j : Option (Fin 3)) :
    demoCostMatrix i j ∈ Set.Icc (0 : ℝ) 1 :=
  learnStationAdjustedCost_mem_Icc demoHist demoCenters
    (by norm_num) (by norm_num) (by norm_num) i j

/-- Predicted global zone tour `[none, some 0, some 1, some 2]`. -/
def demoZoneTour : List (Option (Fin 3)) :=
  [none, some 0, some 1, some 2]

/-- `demoZoneTour` is a valid Hamiltonian TSP tour anchored at station `none`. -/
theorem demoZoneTour_isTSPTour : IsTSPTour (none : Option (Fin 3)) demoZoneTour := by
  rw [isTSPTour_def]
  refine ⟨rfl, ?_, rfl⟩
  decide

/-- Existence of a feasible MTZ solution on `Option (Fin 3)` matching `demoZoneTour` in cost. -/
theorem demoZoneTour_exists_isMTZSolution :
    ∃ (x : Option (Fin 3) → Option (Fin 3) → ℕ) (u : Option (Fin 3) → ℝ),
      IsMTZSolution (none : Option (Fin 3)) x u ∧
        ∀ c : Option (Fin 3) → Option (Fin 3) → ℝ, mtzObj c x = tourCost c demoZoneTour :=
  isMTZSolution_of_isTSPTour demoZoneTour_isTSPTour (by decide)

/-- Extracting the zone sequence from `demoZoneTour` produces `[0, 1, 2]`. -/
theorem demoZoneTour_extractZoneSeq : extractZoneSeq demoZoneTour = [0, 1, 2] := rfl

private lemma demoCount_row_sum (i : Option (Fin 3)) :
    ∑ k : Option (Fin 3), countMatrix demoHist i k = 3 := by
  rcases i with _ | i
  · rw [countMatrix_station_out]; rfl
  · fin_cases i <;>
    · simp only [Fintype.sum_option, Fin.sum_univ_three, countMatrix_apply, demoHist,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        example1_toZoneSeq, example2a_toZoneSeq, example2b_toZoneSeq, augmentedZoneSeq_def,
        List.cons_append, List.nil_append, seqTransitions_cons_cons, seqTransitions_singleton]
      decide

private lemma demoCount_eval (i j : Option (Fin 3)) :
    countMatrix demoHist i j =
      if i = none ∧ j = some 0 then 3
      else if i = some 0 ∧ j = some 1 then 2
      else if i = some 0 ∧ j = some 2 then 1
      else if i = some 1 ∧ j = some 2 then 2
      else if i = some 1 ∧ j = none then 1
      else if i = some 2 ∧ j = some 1 then 1
      else if i = some 2 ∧ j = none then 2
      else 0 := by
  simp only [countMatrix_apply, demoHist, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, example1_toZoneSeq, example2a_toZoneSeq, example2b_toZoneSeq,
    augmentedZoneSeq_def, List.cons_append, List.nil_append, seqTransitions_cons_cons,
    seqTransitions_singleton]
  rcases i with _ | i <;> rcases j with _ | j
  · decide
  · fin_cases j <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> fin_cases j <;> decide

private lemma demoProb_eq (i j : Option (Fin 3)) :
    learnTransitionMatrix demoHist i j = (countMatrix demoHist i j : ℝ) / 3 := by
  rw [learnTransitionMatrix_apply, transitionMatrix_apply]
  have hsum : (∑ k : Option (Fin 3), (countMatrix demoHist i k : ℝ)) = 3 := by
    exact_mod_cast demoCount_row_sum i
  rw [hsum]

private lemma sqrt18_bounds : 4 < Real.sqrt 18 ∧ Real.sqrt 18 < 9 / 2 := by
  constructor
  · rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (9 / 2 : ℝ) = Real.sqrt ((9 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma demoCost_none_zero :
    demoCostMatrix none (some 0) = (3 / 10 : ℝ) / Real.sqrt 18 := by
  rw [demoCostMatrix, learnStationAdjustedCost_apply, generalCostMatrix_apply,
    ite_eq_right_iff.mpr (by decide),
    stationWeightMatrix_from_station none (1 / 5) (4 / 5) 1 (by decide),
    normalizedDistMatrix_apply, rawDistMatrix_apply, demoDist_none_zero, demo_maxDist,
    demoProb_eq, demoCount_eval]
  norm_num; ring

private lemma demoCost_none_one : demoCostMatrix none (some 1) = 1 := by
  rw [demoCostMatrix, learnStationAdjustedCost_apply, generalCostMatrix_apply,
    ite_eq_right_iff.mpr (by decide),
    stationWeightMatrix_from_station none (1 / 5) (4 / 5) 1 (by decide),
    normalizedDistMatrix_apply, rawDistMatrix_apply, demoDist_none_one, demo_maxDist,
    demoProb_eq, demoCount_eval]
  have hne : Real.sqrt 18 ≠ 0 := (by linarith [sqrt18_bounds.1] : 0 < Real.sqrt 18).ne'
  simp [hne]

private lemma demoCost_none_two :
    demoCostMatrix none (some 2) = (3 / 5 : ℝ) / Real.sqrt 18 + 4 / 5 := by
  rw [demoCostMatrix, learnStationAdjustedCost_apply, generalCostMatrix_apply,
    ite_eq_right_iff.mpr (by decide),
    stationWeightMatrix_from_station none (1 / 5) (4 / 5) 1 (by decide),
    normalizedDistMatrix_apply, rawDistMatrix_apply, demoDist_none_two, demo_maxDist,
    demoProb_eq, demoCount_eval]
  norm_num; ring

private lemma demoCost_zero_one :
    demoCostMatrix (some 0) (some 1) =
      (4 / 5 : ℝ) * (Real.sqrt (45 / 4) / Real.sqrt 18) + 1 / 15 := by
  rw [demoCostMatrix, learnStationAdjustedCost_apply, generalCostMatrix_apply,
    ite_eq_right_iff.mpr (by decide),
    stationWeightMatrix_zone_to_zone none (1 / 5) (4 / 5) 1 (by decide) (by decide) (by decide),
    normalizedDistMatrix_apply, rawDistMatrix_apply, demoDist_zero_one, demo_maxDist,
    demoProb_eq, demoCount_eval]
  norm_num

private lemma demoCost_zero_two :
    demoCostMatrix (some 0) (some 2) =
      (4 / 5 : ℝ) * (Real.sqrt (45 / 4) / Real.sqrt 18) + 2 / 15 := by
  rw [demoCostMatrix, learnStationAdjustedCost_apply, generalCostMatrix_apply,
    ite_eq_right_iff.mpr (by decide),
    stationWeightMatrix_zone_to_zone none (1 / 5) (4 / 5) 1 (by decide) (by decide) (by decide),
    normalizedDistMatrix_apply, rawDistMatrix_apply, demoDist_zero_two, demo_maxDist,
    demoProb_eq, demoCount_eval]
  norm_num

private lemma demoCost_one_zero :
    demoCostMatrix (some 1) (some 0) =
      (4 / 5 : ℝ) * (Real.sqrt (45 / 4) / Real.sqrt 18) + 1 / 5 := by
  rw [demoCostMatrix, learnStationAdjustedCost_apply, generalCostMatrix_apply,
    ite_eq_right_iff.mpr (by decide),
    stationWeightMatrix_zone_to_zone none (1 / 5) (4 / 5) 1 (by decide) (by decide) (by decide),
    normalizedDistMatrix_apply, rawDistMatrix_apply, dist_comm, demoDist_zero_one, demo_maxDist,
    demoProb_eq, demoCount_eval]
  norm_num

private lemma demoCost_two_zero :
    demoCostMatrix (some 2) (some 0) =
      (4 / 5 : ℝ) * (Real.sqrt (45 / 4) / Real.sqrt 18) + 1 / 5 := by
  rw [demoCostMatrix, learnStationAdjustedCost_apply, generalCostMatrix_apply,
    ite_eq_right_iff.mpr (by decide),
    stationWeightMatrix_zone_to_zone none (1 / 5) (4 / 5) 1 (by decide) (by decide) (by decide),
    normalizedDistMatrix_apply, rawDistMatrix_apply, dist_comm, demoDist_zero_two, demo_maxDist,
    demoProb_eq, demoCount_eval]
  norm_num

private lemma demoCost_one_two :
    demoCostMatrix (some 1) (some 2) = (12 / 5 : ℝ) / Real.sqrt 18 + 1 / 15 := by
  rw [demoCostMatrix, learnStationAdjustedCost_apply, generalCostMatrix_apply,
    ite_eq_right_iff.mpr (by decide),
    stationWeightMatrix_zone_to_zone none (1 / 5) (4 / 5) 1 (by decide) (by decide) (by decide),
    normalizedDistMatrix_apply, rawDistMatrix_apply, demoDist_one_two, demo_maxDist,
    demoProb_eq, demoCount_eval]
  norm_num; ring

private lemma demoCost_two_one :
    demoCostMatrix (some 2) (some 1) = (12 / 5 : ℝ) / Real.sqrt 18 + 2 / 15 := by
  rw [demoCostMatrix, learnStationAdjustedCost_apply, generalCostMatrix_apply,
    ite_eq_right_iff.mpr (by decide),
    stationWeightMatrix_zone_to_zone none (1 / 5) (4 / 5) 1 (by decide) (by decide) (by decide),
    normalizedDistMatrix_apply, rawDistMatrix_apply, dist_comm, demoDist_one_two, demo_maxDist,
    demoProb_eq, demoCount_eval]
  norm_num; ring

private lemma demoCost_zero_none : demoCostMatrix (some 0) none = (3 / 2 : ℝ) / Real.sqrt 18 := by
  rw [demoCostMatrix, learnStationAdjustedCost_return_eq_dist,
    normalizedDistMatrix_apply, rawDistMatrix_apply, dist_comm, demoDist_none_zero, demo_maxDist]

private lemma demoCost_one_none : demoCostMatrix (some 1) none = 1 := by
  rw [demoCostMatrix, learnStationAdjustedCost_return_eq_dist,
    normalizedDistMatrix_apply, rawDistMatrix_apply, dist_comm, demoDist_none_one, demo_maxDist]
  have hne : Real.sqrt 18 ≠ 0 := (by linarith [sqrt18_bounds.1] : 0 < Real.sqrt 18).ne'
  exact div_self hne

private lemma demoCost_two_none : demoCostMatrix (some 2) none = (3 : ℝ) / Real.sqrt 18 := by
  rw [demoCostMatrix, learnStationAdjustedCost_return_eq_dist,
    normalizedDistMatrix_apply, rawDistMatrix_apply, dist_comm, demoDist_none_two, demo_maxDist]

/-- `demoZoneTour = [none, some 0, some 1, some 2]` achieves the global minimum TSP cost over
`demoCostMatrix`. -/
theorem demoZoneTour_is_optimal :
    tourCost demoCostMatrix demoZoneTour = optimalTSPCost demoCostMatrix none := by
  refine le_antisymm ?_ (optimalTSPCost_le_tourCost _ demoZoneTour_isTSPTour)
  refine le_optimalTSPCost _ none fun tour ht => ?_
  change tourCost (fun i j => demoCostMatrix i j) demoZoneTour ≤
    tourCost (fun i j => demoCostMatrix i j) tour
  obtain ⟨rest, hrest⟩ := isTSPTour_head ht
  have hlen : tour.length = Fintype.card (Option (Fin 3)) :=
    ((isTSPTour_def none tour).1 ht).2.2
  have hrlen : rest.length = 3 := by
    rw [hrest, List.length_cons] at hlen
    have : Fintype.card (Option (Fin 3)) = 4 := by decide
    omega
  match rest with
  | [a, b, c] =>
    have hnd : (none :: [a, b, c]).Nodup := hrest ▸ ((isTSPTour_def none tour).1 ht).2.1
    rw [hrest]
    have hMpos : 0 < Real.sqrt 18 := by linarith [sqrt18_bounds.1]
    have hMgt : 4 < Real.sqrt 18 := sqrt18_bounds.1
    have h45_gt : 3 < Real.sqrt (45 / 4) := by
      rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv_hi : (1 : ℝ) / Real.sqrt 18 < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hMgt
    have hdiv_lt : (3 : ℝ) * (Real.sqrt 18)⁻¹ < Real.sqrt (45 / 4) * (Real.sqrt 18)⁻¹ :=
      mul_lt_mul_of_pos_right h45_gt (inv_pos.mpr hMpos)
    have h45_cmp : (12 / 5 : ℝ) * (Real.sqrt 18)⁻¹ <
        (4 / 5 : ℝ) * (Real.sqrt (45 / 4) * (Real.sqrt 18)⁻¹) := by
      rw [show (12 / 5 : ℝ) * (Real.sqrt 18)⁻¹ = 4 / 5 * (3 * (Real.sqrt 18)⁻¹) by ring]
      exact mul_lt_mul_of_pos_left hdiv_lt (by norm_num)
    rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c
    all_goals try (simp at hnd; done)
    rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;>
      rcases fin3_cases c with rfl | rfl | rfl
    all_goals try (simp at hnd; done)
    · rfl
    · simp only [demoZoneTour, tourCost_cons, List.cons_append, List.nil_append, pathCost_cons_cons,
        pathCost_singleton, add_zero, demoCost_none_zero, demoCost_zero_one, demoCost_zero_two,
        demoCost_one_two, demoCost_two_one, demoCost_two_none, demoCost_one_none]
      have h3M : (3 : ℝ) / Real.sqrt 18 < 1 := by
        rw [div_lt_one hMpos]; linarith
      linarith
    · simp only [demoZoneTour, tourCost_cons, List.cons_append, List.nil_append, pathCost_cons_cons,
        pathCost_singleton, add_zero, demoCost_none_zero, demoCost_none_one, demoCost_zero_one,
        demoCost_one_zero, demoCost_one_two, demoCost_zero_two, demoCost_two_none, div_eq_mul_inv]
        at hinv_hi ⊢
      have h03 : (3 / 10 : ℝ) * (Real.sqrt 18)⁻¹ < 1 := by linarith
      linarith
    · simp only [demoZoneTour, tourCost_cons, List.cons_append, List.nil_append, pathCost_cons_cons,
        pathCost_singleton, add_zero, demoCost_none_zero, demoCost_none_one, demoCost_zero_one,
        demoCost_one_two, demoCost_two_zero, demoCost_zero_none, demoCost_two_none,
        div_eq_mul_inv] at hinv_hi ⊢
      linarith
    · simp only [demoZoneTour, tourCost_cons, List.cons_append, List.nil_append, pathCost_cons_cons,
        pathCost_singleton, add_zero, demoCost_none_zero, demoCost_none_two, demoCost_zero_one,
        demoCost_two_zero, demoCost_one_two, demoCost_one_none, demoCost_two_none,
        div_eq_mul_inv] at hinv_hi ⊢
      have h03 : (3 / 10 : ℝ) * (Real.sqrt 18)⁻¹ < (3 / 5 : ℝ) * (Real.sqrt 18)⁻¹ := by
        nlinarith [inv_pos.mpr hMpos]
      have h3M : (3 : ℝ) * (Real.sqrt 18)⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one hMpos]; linarith
      linarith
    · simp only [demoZoneTour, tourCost_cons, List.cons_append, List.nil_append, pathCost_cons_cons,
        pathCost_singleton, add_zero, demoCost_none_zero, demoCost_none_two, demoCost_zero_one,
        demoCost_one_two, demoCost_two_one, demoCost_one_zero, demoCost_zero_none,
        demoCost_two_none, div_eq_mul_inv] at hinv_hi ⊢
      linarith

/-- Stop `2` at `(3, 2)` minimizes Euclidean distance to `demoCenters (some 1) = (3, 3)` among
Zone `1` stops. -/
theorem demo_closest_zone1 :
    ∀ s ∈ Finset.univ.filter (fun s : Fin 6 => demoZoneOf s = 1),
      dist (demoStopCoords 2) (demoCenters (some 1)) ≤
        dist (demoStopCoords s) (demoCenters (some 1)) := by
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have hs23 : s = 2 ∨ s = 3 := by
    fin_cases s <;> simp [demoZoneOf] at hs <;> decide
  have hd2 : dist (demoStopCoords 2) (demoCenters (some 1)) = 1 := by
    rw [demoCenters_one, EuclideanSpace.dist_eq]
    simp [demoStopCoords, Fin.sum_univ_two, Real.dist_eq]; norm_num
  have hd3 : dist (demoStopCoords 3) (demoCenters (some 1)) = 1 := by
    rw [demoCenters_one, EuclideanSpace.dist_eq]
    simp [demoStopCoords, Fin.sum_univ_two, Real.dist_eq]; norm_num
  rcases hs23 with rfl | rfl <;> [exact le_rfl; rw [hd2, hd3]]

/-- Stop `4` at `(0, 4)` minimizes Euclidean distance to `demoCenters (some 2) = (0, 3)` among
Zone `2` stops. -/
theorem demo_closest_zone2 :
    ∀ s ∈ Finset.univ.filter (fun s : Fin 6 => demoZoneOf s = 2),
      dist (demoStopCoords 4) (demoCenters (some 2)) ≤
        dist (demoStopCoords s) (demoCenters (some 2)) := by
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have hs45 : s = 4 ∨ s = 5 := by
    fin_cases s <;> simp [demoZoneOf] at hs <;> decide
  have hd4 : dist (demoStopCoords 4) (demoCenters (some 2)) = 1 := by
    rw [demoCenters_two, EuclideanSpace.dist_eq]
    simp [demoStopCoords, Fin.sum_univ_two, Real.dist_eq]; norm_num
  have hd5 : dist (demoStopCoords 5) (demoCenters (some 2)) = 1 := by
    rw [demoCenters_two, EuclideanSpace.dist_eq]
    simp [demoStopCoords, Fin.sum_univ_two, Real.dist_eq]; norm_num
  rcases hs45 with rfl | rfl <;> [exact le_rfl; rw [hd4, hd5]]

/-- Local fixed-endpoint OTSP paths for the three zones `[0, 1, 2]` on `Option (Fin 6)`. -/
def demoPaths : List (List (Option (Fin 6))) :=
  [ [none, some 0, some 1, some 2],
    [some 1, some 2, some 3, some 4],
    [some 3, some 4, some 5, none] ]

/-- Euclidean stop travel cost matrix for the 3-zone, 6-stop planar benchmark. -/
noncomputable def demoStopCost : Option (Fin 6) → Option (Fin 6) → ℝ :=
  euclideanStopCost demoStation demoStopCoords

/-- The local OTSP paths `demoPaths` form a valid `IsOTSPPatchChain` over `[0, 1, 2]`. -/
theorem demoPaths_isChain :
    IsOTSPPatchChain demoZoneOf none ([0, 1, 2] : List (Fin 3)) demoPaths := by
  have hfix0 : IsFixedOTSP (none : Option (Fin 6)) (some 2)
      (zoneStops demoZoneOf 0) [none, some 0, some 1, some 2] := by
    refine (isFixedOTSP_iff_exists_mid none (some 2) _ _).2 ?_
    refine ⟨by simp, by simp [demoZoneOf], (Option.some_ne_none 2).symm,
      [some 0, some 1], rfl, by decide, fun v => ?_⟩
    rcases v with _ | s <;> [simp; fin_cases s <;> simp [demoZoneOf]]
  have hfix1 : IsFixedOTSP (some 1 : Option (Fin 6)) (some 4)
      (zoneStops demoZoneOf 1) [some 1, some 2, some 3, some 4] := by
    refine (isFixedOTSP_iff_exists_mid (some 1) (some 4) _ _).2 ?_
    refine ⟨by simp [demoZoneOf], by simp [demoZoneOf], by decide,
      [some 2, some 3], rfl, by decide, fun v => ?_⟩
    rcases v with _ | s <;> [simp; fin_cases s <;> simp [demoZoneOf]]
  have hsingle2 : IsOTSPPatchChain demoZoneOf (some 3) ([2] : List (Fin 3))
      [[some 3, some 4, some 5, none]] := by
    refine IsOTSPPatchChain.single (some 3) 2 [some 3, some 4, some 5, none] ⟨4, rfl⟩
      (Or.inr ⟨3, rfl, by decide⟩) ⟨[some 4, some 5], rfl, by decide, fun v => ?_⟩
    rcases v with _ | s <;> [simp; fin_cases s <;> simp [demoZoneOf]]
  have hchain12 : IsOTSPPatchChain demoZoneOf (some 1) ([1, 2] : List (Fin 3))
      [[some 1, some 2, some 3, some 4], [some 3, some 4, some 5, none]] :=
    IsOTSPPatchChain.cons (some 1) 1 2 [] [some 1, some 2, some 3, some 4]
      [[some 3, some 4, some 5, none]] 4 3 ⟨2, rfl⟩ (by decide) rfl hfix1 rfl hsingle2
  exact IsOTSPPatchChain.cons none 0 1 [2] [none, some 0, some 1, some 2]
    [[some 1, some 2, some 3, some 4], [some 3, some 4, some 5, none]]
    2 1 ⟨0, rfl⟩ (by decide) rfl hfix0 rfl hchain12

/-- `demoPaths` also satisfies `IsOTSPPatchChain` directly over `extractZoneSeq demoZoneTour`. -/
theorem demoPaths_isChain_extractZoneSeq :
    IsOTSPPatchChain demoZoneOf none (extractZoneSeq demoZoneTour) demoPaths :=
  demoPaths_isChain

/-- The patched 6-stop tour is a valid Hamiltonian TSP tour on `Option (Fin 6)` anchored at
the station `none`. -/
theorem demoPatchedTour_isTSPTour :
    IsTSPTour (none : Option (Fin 6)) (patchOTSPPaths none demoPaths) :=
  pipeline_isTSPTour demoZoneTour_isTSPTour demoPaths_isChain_extractZoneSeq

/-- Extracting the delivery stops from `demoPaths` yields `[0, 1, 2, 3, 4, 5]`. -/
theorem demoPatchedDeliveryStops :
    patchedDeliveryStops demoPaths = [0, 1, 2, 3, 4, 5] := by
  rw [patchedDeliveryStops_def]
  decide

/-- Reducing the zone sequence of the patched delivery stops recovers `[0, 1, 2]`. -/
theorem demoPatchedTour_zoneSeq :
    toZoneSeq ((patchedDeliveryStops demoPaths).map demoZoneOf) = [0, 1, 2] :=
  pipeline_recovers_zoneSeq demoPaths_isChain_extractZoneSeq

private lemma demoStopCost_none_0 : demoStopCost none (some 0) = 1 := by
  rw [demoStopCost, euclideanStopCost_apply, optionStopCoords_none, optionStopCoords_some,
    EuclideanSpace.dist_eq]
  simp [demoStation, demoStopCoords, Fin.sum_univ_two, Real.dist_eq]

private lemma demoStopCost_0_1 : demoStopCost (some 0) (some 1) = 1 := by
  rw [demoStopCost, euclideanStopCost_apply, optionStopCoords_some, optionStopCoords_some,
    EuclideanSpace.dist_eq]
  simp [demoStopCoords, Fin.sum_univ_two, Real.dist_eq]; norm_num

private lemma demoStopCost_1_2 : demoStopCost (some 1) (some 2) = Real.sqrt 5 := by
  rw [demoStopCost, euclideanStopCost_apply, optionStopCoords_some, optionStopCoords_some,
    EuclideanSpace.dist_eq]
  simp [demoStopCoords, Fin.sum_univ_two, Real.dist_eq]
  norm_num

private lemma demoStopCost_2_3 : demoStopCost (some 2) (some 3) = 2 := by
  have hsum : ∑ i : Fin 2, dist (demoStopCoords 2 i) (demoStopCoords 3 i) ^ 2 = 2 ^ 2 := by
    simp [demoStopCoords, Fin.sum_univ_two, Real.dist_eq]
    norm_num
  rw [demoStopCost, euclideanStopCost_apply, optionStopCoords_some, optionStopCoords_some,
    EuclideanSpace.dist_eq, hsum, Real.sqrt_sq (by norm_num)]

private lemma demoStopCost_3_4 : demoStopCost (some 3) (some 4) = 3 := by
  rw [demoStopCost, euclideanStopCost_apply, optionStopCoords_some, optionStopCoords_some,
    EuclideanSpace.dist_eq]
  simp [demoStopCoords, Fin.sum_univ_two, Real.dist_eq]

private lemma demoStopCost_4_5 : demoStopCost (some 4) (some 5) = 2 := by
  have hsum : ∑ i : Fin 2, dist (demoStopCoords 4 i) (demoStopCoords 5 i) ^ 2 = 2 ^ 2 := by
    simp [demoStopCoords, Fin.sum_univ_two, Real.dist_eq]
    norm_num
  rw [demoStopCost, euclideanStopCost_apply, optionStopCoords_some, optionStopCoords_some,
    EuclideanSpace.dist_eq, hsum, Real.sqrt_sq (by norm_num)]

private lemma demoStopCost_5_none : demoStopCost (some 5) none = 2 := by
  rw [demoStopCost, euclideanStopCost_apply, optionStopCoords_some, optionStopCoords_none,
    EuclideanSpace.dist_eq]
  simp [demoStation, demoStopCoords, Fin.sum_univ_two, Real.dist_eq]

/-- Total sum of the three local fixed-endpoint OTSP path costs equals `14 + 2 * √5`. -/
theorem demoPaths_sum_pathCost :
    (demoPaths.map (pathCost demoStopCost)).sum = 14 + 2 * Real.sqrt 5 := by
  simp only [demoPaths, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    pathCost_cons_cons, pathCost_singleton]
  rw [demoStopCost_none_0, demoStopCost_0_1, demoStopCost_1_2, demoStopCost_2_3,
    demoStopCost_3_4, demoStopCost_4_5, demoStopCost_5_none]
  ring

/-- Closed Euclidean tour cost of the patched 6-stop tour equals `11 + √5`. -/
theorem demoPatchedTour_tourCost :
    tourCost demoStopCost (patchOTSPPaths none demoPaths) = 11 + Real.sqrt 5 := by
  have hpatch : patchOTSPPaths none demoPaths =
      [none, some 0, some 1, some 2, some 3, some 4, some 5] := by
    rw [patchOTSPPaths_def]
    decide
  rw [hpatch, tourCost_cons]
  simp only [List.cons_append, List.nil_append, pathCost_cons_cons, pathCost_singleton, add_zero]
  rw [demoStopCost_none_0, demoStopCost_0_1, demoStopCost_1_2, demoStopCost_2_3,
    demoStopCost_3_4, demoStopCost_4_5, demoStopCost_5_none]
  ring

/-- Sum of the two inter-zone bridge edge penalties equals `√5 + 3`. -/
theorem demoPaths_bridge_sum :
    (demoPaths.dropLast.map (patchBridgePenalty demoStopCost)).sum = Real.sqrt 5 + 3 := by
  have hdrop : demoPaths.dropLast =
      [[none, some 0, some 1, some 2], [some 1, some 2, some 3, some 4]] := rfl
  rw [hdrop, List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton]
  have hp0 : patchBridgePenalty demoStopCost ([none, some 0, some 1, some 2]) = Real.sqrt 5 := by
    rw [show ([none, some 0, some 1, some 2] : List (Option (Fin 6))) =
        none :: [some 0, some 1] ++ [some 2] from rfl,
      patchBridgePenalty_cons_append_singleton demoStopCost none (some 2) (by simp)]
    exact demoStopCost_1_2
  have hp1 : patchBridgePenalty demoStopCost ([some 1, some 2, some 3, some 4]) = 3 := by
    rw [show ([some 1, some 2, some 3, some 4] : List (Option (Fin 6))) =
        some 1 :: [some 2, some 3] ++ [some 4] from rfl,
      patchBridgePenalty_cons_append_singleton demoStopCost (some 1) (some 4) (by simp)]
    exact demoStopCost_3_4
  rw [hp0, hp1]

/-- Exact telescoping cost identity on the 3-zone, 6-stop planar Euclidean benchmark. -/
theorem demoPaths_telescoping_cost :
    (demoPaths.map (pathCost demoStopCost)).sum =
      tourCost demoStopCost (patchOTSPPaths none demoPaths) +
        (demoPaths.dropLast.map (patchBridgePenalty demoStopCost)).sum :=
  pipeline_telescoping_cost demoStopCost demoPaths_isChain_extractZoneSeq

/-- Full-route optimal TSP cost is bounded above by the patched Euclidean tour cost `11 + √5`. -/
theorem demo_fullTSP_lower_bound :
    optimalTSPCost demoStopCost (none : Option (Fin 6)) ≤
      tourCost demoStopCost (patchOTSPPaths none demoPaths) :=
  pipeline_fullTSP_lower_bound demoStopCost demoZoneTour_isTSPTour demoPaths_isChain_extractZoneSeq

private lemma two_elem_mid_cases {α : Type*} {a b : α} (hab : a ≠ b)
    {mid : List α} (hnd : mid.Nodup) (hmem : ∀ v, v ∈ mid ↔ v = a ∨ v = b) :
    mid = [a, b] ∨ mid = [b, a] := by
  classical
  have hset : mid.toFinset = ({a, b} : Finset α) := by
    ext v
    rw [List.mem_toFinset, hmem v, Finset.mem_insert, Finset.mem_singleton]
  have hlen : mid.length = 2 := by
    rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_pair hab]
  match mid with
  | [x, y] =>
    have hxy : x ≠ y := fun h => (List.nodup_cons.1 hnd).1 (h ▸ List.mem_cons_self)
    have hx := (hmem x).1 List.mem_cons_self
    have hy := (hmem y).1 (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hxy

/-- The local Zone `0` path `[none, some 0, some 1, some 2]` minimizes Euclidean cost among all
fixed-endpoint OTSP paths from `none` to `some 2` through Zone `0`. -/
theorem demoPath0_is_min {p : List (Option (Fin 6))}
    (hp : IsFixedOTSP (none : Option (Fin 6)) (some 2) (zoneStops demoZoneOf 0) p) :
    pathCost demoStopCost [none, some 0, some 1, some 2] ≤ pathCost demoStopCost p := by
  obtain ⟨_, _, _, mid, rfl, hnd, hmem⟩ := (isFixedOTSP_iff_exists_mid _ _ _ p).1 hp
  have hmem01 : ∀ v, v ∈ mid ↔ v = some 0 ∨ v = some 1 := by
    intro v
    rw [hmem v]
    rcases v with _ | s
    · simp
    · fin_cases s <;> simp [demoZoneOf]
  rcases two_elem_mid_cases (by decide : (some 0 : Option (Fin 6)) ≠ some 1) hnd hmem01 with
    rfl | rfl
  · exact le_rfl
  · have hc_n1 : demoStopCost none (some 1) = 2 := by
      rw [demoStopCost, euclideanStopCost_apply, optionStopCoords_none, optionStopCoords_some,
        EuclideanSpace.dist_eq]
      simp [demoStation, demoStopCoords, Fin.sum_univ_two, Real.dist_eq]
    have hc_10 : demoStopCost (some 1) (some 0) = 1 := by
      rw [demoStopCost, euclideanStopCost_apply, dist_comm, ← euclideanStopCost_apply]
      exact demoStopCost_0_1
    have hc_02 : demoStopCost (some 0) (some 2) = Real.sqrt 8 := by
      rw [demoStopCost, euclideanStopCost_apply, optionStopCoords_some, optionStopCoords_some,
        EuclideanSpace.dist_eq]
      simp [demoStopCoords, Fin.sum_univ_two, Real.dist_eq]
      norm_num
    have hsqrt : Real.sqrt 5 ≤ Real.sqrt 8 := Real.sqrt_le_sqrt (by norm_num)
    simp only [List.cons_append, List.nil_append, pathCost_cons_cons, pathCost_singleton, add_zero]
    rw [demoStopCost_none_0, demoStopCost_0_1, demoStopCost_1_2, hc_n1, hc_10, hc_02]
    linarith

/-- The local Zone `1` path `[some 1, some 2, some 3, some 4]` minimizes Euclidean cost among all
fixed-endpoint OTSP paths from `some 1` to `some 4` through Zone `1`. -/
theorem demoPath1_is_min {p : List (Option (Fin 6))}
    (hp : IsFixedOTSP (some 1 : Option (Fin 6)) (some 4) (zoneStops demoZoneOf 1) p) :
    pathCost demoStopCost [some 1, some 2, some 3, some 4] ≤ pathCost demoStopCost p := by
  obtain ⟨_, _, _, mid, rfl, hnd, hmem⟩ := (isFixedOTSP_iff_exists_mid _ _ _ p).1 hp
  have hmem23 : ∀ v, v ∈ mid ↔ v = some 2 ∨ v = some 3 := by
    intro v
    rw [hmem v]
    rcases v with _ | s
    · simp
    · fin_cases s <;> simp [demoZoneOf]
  rcases two_elem_mid_cases (by decide : (some 2 : Option (Fin 6)) ≠ some 3) hnd hmem23 with
    rfl | rfl
  · exact le_rfl
  · have hc_13 : demoStopCost (some 1) (some 3) = Real.sqrt 17 := by
      rw [demoStopCost, euclideanStopCost_apply, optionStopCoords_some, optionStopCoords_some,
        EuclideanSpace.dist_eq]
      simp [demoStopCoords, Fin.sum_univ_two, Real.dist_eq]
      norm_num
    have hc_32 : demoStopCost (some 3) (some 2) = 2 := by
      rw [demoStopCost, euclideanStopCost_apply, dist_comm, ← euclideanStopCost_apply]
      exact demoStopCost_2_3
    have hc_24 : demoStopCost (some 2) (some 4) = Real.sqrt 13 := by
      rw [demoStopCost, euclideanStopCost_apply, optionStopCoords_some, optionStopCoords_some,
        EuclideanSpace.dist_eq]
      simp [demoStopCoords, Fin.sum_univ_two, Real.dist_eq]
      norm_num
    have h1 : Real.sqrt 5 ≤ Real.sqrt 17 := Real.sqrt_le_sqrt (by norm_num)
    have h2 : (3 : ℝ) ≤ Real.sqrt 13 := by
      rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    simp only [List.cons_append, List.nil_append, pathCost_cons_cons, pathCost_singleton, add_zero]
    rw [demoStopCost_1_2, demoStopCost_2_3, demoStopCost_3_4, hc_13, hc_32, hc_24]
    linarith

/-- The local Zone `2` path `[some 3, some 4, some 5, none]` minimizes Euclidean cost among all
fixed-endpoint OTSP paths from `some 3` to `none` through Zone `2`. -/
theorem demoPath2_is_min {p : List (Option (Fin 6))}
    (hp : IsFixedOTSP (some 3 : Option (Fin 6)) none (zoneStops demoZoneOf 2) p) :
    pathCost demoStopCost [some 3, some 4, some 5, none] ≤ pathCost demoStopCost p := by
  obtain ⟨_, _, _, mid, rfl, hnd, hmem⟩ := (isFixedOTSP_iff_exists_mid _ _ _ p).1 hp
  have hmem45 : ∀ v, v ∈ mid ↔ v = some 4 ∨ v = some 5 := by
    intro v
    rw [hmem v]
    rcases v with _ | s
    · simp
    · fin_cases s <;> simp [demoZoneOf]
  rcases two_elem_mid_cases (by decide : (some 4 : Option (Fin 6)) ≠ some 5) hnd hmem45 with
    rfl | rfl
  · exact le_rfl
  · have hc_35 : demoStopCost (some 3) (some 5) = Real.sqrt 13 := by
      rw [demoStopCost, euclideanStopCost_apply, optionStopCoords_some, optionStopCoords_some,
        EuclideanSpace.dist_eq]
      simp [demoStopCoords, Fin.sum_univ_two, Real.dist_eq]
      norm_num
    have hc_54 : demoStopCost (some 5) (some 4) = 2 := by
      rw [demoStopCost, euclideanStopCost_apply, dist_comm, ← euclideanStopCost_apply]
      exact demoStopCost_4_5
    have hc_4n : demoStopCost (some 4) none = 4 := by
      rw [demoStopCost, euclideanStopCost_apply, optionStopCoords_some, optionStopCoords_none,
        EuclideanSpace.dist_eq]
      simp [demoStation, demoStopCoords, Fin.sum_univ_two, Real.dist_eq]
    have h1 : (1 : ℝ) ≤ Real.sqrt 13 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    simp only [List.cons_append, List.nil_append, pathCost_cons_cons, pathCost_singleton, add_zero]
    rw [demoStopCost_3_4, demoStopCost_4_5, demoStopCost_5_none, hc_35, hc_54, hc_4n]
    linarith

/-- Concrete 6-stop `routeScore` reversal counterexample linked to the patched delivery tour
`[0, 1, 2, 3, 4, 5]`: reversing the predicted tour yields a completely distinct route with
strictly positive edit count (`0 < erpEdit`), yet `routeScore` vanishes. -/
theorem pipeline_routeScore_reverse_counterexample (t : Fin 6 → Fin 6 → ℝ) :
    let tour := patchedDeliveryStops demoPaths
    tour = [0, 1, 2, 3, 4, 5] ∧
    tour.reverse ≠ tour ∧
    0 < erpEdit tour tour.reverse ∧
    routeScore t tour tour.reverse = 0 := by
  dsimp only
  have hrev := pipeline_routeScore_reverse t (by decide : 3 ≤ 6)
    demoZoneTour_isTSPTour demoPaths_isChain_extractZoneSeq
  exact ⟨demoPatchedDeliveryStops, hrev⟩

end ThreeZoneSixStopDemo

end Papers.arxiv_2112_01937

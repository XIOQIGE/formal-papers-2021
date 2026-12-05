module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudesh K. Agrawal, John J. Hasenbein,
   "Detecting Viruses in Contact Networks with Unreliable Detectors", arXiv:2106.07788,
   https://arxiv.org/abs/2106.07788. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Probability.MarkovChain.BlockChernoff
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Optimal Detector Placement in Wheel Networks (TN11C, One Step)

Formalization of the analytical wheel-network study in Agrawal and Hasenbein,
*Detecting Viruses in Contact Networks with Unreliable Detectors* (`arXiv:2106.07788`),
concerning one-step (`t₀ = 1`) placement of two unreliable detectors (`0 ≤ r < 1`) on the wheel
graph `SimpleGraph.wheelGraph (v - 1)` with `v ≥ 5` vertices under the uniform-start `TN11C`
Markov walk and independent `Bernoulli(1 - r)` virtual-detection checks.

## Main declarations

- **Wheel graph carrier and degrees**: `WVert`, `WGraph`, `wGraph_degree_none`,
  `wGraph_degree_some`, `wGraph_degree_pos`, `exists_oppRimPair`.
- **Probabilistic model**: `unifWheelPMF`, `wheelWalkLaw`, `stepVisitCount`, `pathDetectProb`,
  `wheelTwoDetProb`, `wheelTwoDetProb_eq_sum_pair`, `wheelTwoDetProb_eq_sum_neighbors`,
  `bernoulliCoinMeasure`, `twoDetJointEvent`, `wheelTwoDetProb_eq_joint_bernoulli`.
- **Closed-form detection probabilities**: `pAdj`, `pDo`, `pSameRim`, `pCe`, `pCc`,
  `wheelTwoDetProb_adj`, `wheelTwoDetProb_nonadj`, `wheelTwoDetProb_same_rim`,
  `wheelTwoDetProb_center_edge`, `wheelTwoDetProb_edge_center`, `wheelTwoDetProb_center_center`.
- **Asymptotic limits and optimality**: `tendsto_wheelTwoDetProb_adj`,
  `tendsto_wheelTwoDetProb_nonadj`, `tendsto_wheelTwoDetProb_center_edge`,
  `tendsto_wheelTwoDetProb_center_center`, `eventually_center_center_strict_optimal`,
  `wheelTwoDetProb_center_center_lt_center_edge_of_r_zero`,
  `wheelTwoDetProb_center_edge_global_optimal_of_r_zero`, `eventually_center_optimal_of_r_zero`.
- **Finite-`v` comparisons and threshold analysis**: `wheelTwoDetProb_adj_lt_nonadj`,
  `wheelTwoDetProb_same_rim_lt_nonadj`, `wheelTwoDetProb_nonadj_lt_center_edge_of_six_le`,
  `wheelTwoDetProb_five_nonadj_lt_center_edge_iff`,
  `wheelTwoDetProb_five_center_edge_eq_nonadj_iff`,
  `wheelTwoDetProb_five_center_edge_lt_nonadj_iff`,
  `wheelTwoDetProb_center_edge_le_center_center_iff`,
  `wheelTwoDetProb_global_optimal_center_center`, `vMin`, `quad_nonneg_iff_vMin_le`,
  `vMin_strictAntiOn`, `vMin_sixteen_div_twentyone`, `natCeil_vMin_one_div_hundred`,
  `natCeil_vMin_one_div_twenty`, `natCeil_vMin_one_div_ten`, and concrete `v = 5, 6` witnesses.

## Source correspondence

- `falsenegative.tex` (Section 6, Figure 2, Table 7, Table 8, and analytical claims):
  - `wheelTwoDetProb` and `wheelTwoDetProb_eq_joint_bernoulli` formalize the one-step `TN11C`
    model with uniform initial distribution on `v ≥ 5` vertices and independent false-negative
    probability `r ∈ [0, 1)`.
  - `wheelTwoDetProb_adj`, `wheelTwoDetProb_nonadj`, `wheelTwoDetProb_center_edge`,
    `wheelTwoDetProb_center_center`, and `tendsto_wheelTwoDetProb_*` match the entries of
    Table 7. For `r = 0`, center-edge placement is globally optimal for all
    `v ≥ 6` (matching the limiting result and finite-`v` comparison), while at `v = 5, r = 0`
    non-adjacent rim placement strictly exceeds center-edge placement.
  - `natCeil_vMin_one_div_hundred`, `natCeil_vMin_one_div_twenty`, and `natCeil_vMin_one_div_ten`
    match Table 8 (`400`, `80`, `40`), and `vMin_sixteen_div_twentyone` verifies `v_min(16/21) = 5`.
- `appendix.tex` (Appendix C, Equations (14)--(16)):
  - `wheelTwoDetProb_adj`, `wheelTwoDetProb_nonadj`, `wheelTwoDetProb_center_edge`,
    `wheelTwoDetProb_center_center`: closed-form derivations.
  - `wheelTwoDetProb_adj_lt_nonadj` (Result 1), `wheelTwoDetProb_nonadj_lt_center_edge_of_six_le`
    and `wheelTwoDetProb_five_*_iff` (Result 2), and
    `wheelTwoDetProb_center_edge_le_center_center_iff`,
    `wheelTwoDetProb_global_optimal_center_center`, `vMin_strictAntiOn` (Result 3; threshold
    monotonicity formalized on `(0, 1)` where `1 / r` is defined).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_2106_07788

/-! ### 1. Wheel Network Geometry and Degrees -/

section Geometry

/-- Paper-scoped `MeasurableSingletonClass` instance on `Option (Fin n)` compatible with
`TauCeti.MeasureTheory.MeasurableSpace.Option`. -/
scoped instance instMeasurableSingletonClassOptionFin (n : ℕ) :
    MeasurableSingletonClass (Option (Fin n)) where
  measurableSet_singleton
    | none => Option.measurableSet_none
    | some i => by
        rw [← Set.image_singleton]
        exact Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton i)

/-- Vertex type of the `v`-vertex wheel network: center hub `none` and rim `some i`. -/
abbrev WVert (v : ℕ) : Type := Option (Fin (v - 1))

/-- The `v`-vertex wheel network `SimpleGraph.wheelGraph (v - 1)`. -/
abbrev WGraph (v : ℕ) : SimpleGraph (WVert v) := SimpleGraph.wheelGraph (v - 1)

/-- Cardinality of `WVert v` equals `v` whenever `1 ≤ v`. -/
theorem fintype_card_wVert {v : ℕ} (hv : 1 ≤ v) : Fintype.card (WVert v) = v := by
  rw [Fintype.card_option, Fintype.card_fin]
  omega

/-- The neighbor finset of the center hub `none` in `WGraph v` consists of all rim vertices. -/
theorem wGraph_neighborFinset_none (v : ℕ) :
    (WGraph v).neighborFinset none = Finset.univ.map ⟨some, Option.some_injective _⟩ := by
  ext u
  cases u <;> simp

/-- The neighbor finset of a rim vertex `some i` in `WGraph v` consists of `none` and its two
cycle neighbors. -/
theorem wGraph_neighborFinset_some (v : ℕ) (i : Fin (v - 1)) :
    (WGraph v).neighborFinset (some i) =
      insert none (((cycleGraph (v - 1)).neighborFinset i).map ⟨some, Option.some_injective _⟩) :=
  by
  ext u
  cases u <;> simp

/-- The center hub `none` in `WGraph v` has degree `v - 1`. -/
@[simp]
theorem wGraph_degree_none (v : ℕ) : (WGraph v).degree none = v - 1 := by
  rw [SimpleGraph.degree, wGraph_neighborFinset_none, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

private lemma cycleGraph_degree_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∀ i : Fin n, (cycleGraph n).degree i = 2 := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  subst hm
  exact fun _ ↦ cycleGraph_degree_three_le

/-- For `5 ≤ v`, every rim vertex `some i` of `WGraph v` has degree `3`. -/
@[simp]
theorem wGraph_degree_some {v : ℕ} (hv : 5 ≤ v) (i : Fin (v - 1)) :
    (WGraph v).degree (some i) = 3 := by
  rw [SimpleGraph.degree, wGraph_neighborFinset_some, Finset.card_insert_of_notMem (by simp),
    Finset.card_map, ← SimpleGraph.degree, cycleGraph_degree_of_three_le (by omega) i]

/-- For `5 ≤ v`, every vertex of `WGraph v` has strictly positive degree. -/
theorem wGraph_degree_pos (v : ℕ) (hv : 5 ≤ v) (x : WVert v) : 0 < (WGraph v).degree x := by
  cases x with
  | none => rw [wGraph_degree_none]; omega
  | some i => rw [wGraph_degree_some hv i]; omega

private lemma fin_one_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n) + 1 = 2 := by
  ext
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n)]

private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h
  have h1 : ((1 : Fin n) : ℕ) = 0 := by
    have h' := congrArg (fun x : Fin n ↦ (x - i).val) h
    simpa [add_sub_cancel_left, sub_self] using h'
  rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)] at h1
  omega

private lemma fin_sub_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i - 1 ≠ i :=
  fun h ↦ fin_add_one_ne_self hn (i - 1) (by rw [sub_add_cancel, h])

private lemma fin_sub_one_ne_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i - 1 ≠ i + 1 := by
  intro h
  have h2 : ((1 : Fin n) + 1 : Fin n).val = 0 := by
    have h' := congrArg (fun x : Fin n ↦ (x + 1 - i).val) h
    have hL : i - 1 + 1 - i = 0 := by rw [sub_add_cancel, sub_self]
    have hR : i + 1 + 1 - i = (1 : Fin n) + 1 := by rw [add_assoc, add_sub_cancel_left]
    rw [hL, hR] at h'; exact h'.symm
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega : 2 < n)] at h2

private lemma fin_add_two_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i + 2 ≠ i := by
  intro h
  have h2 : ((1 : Fin n) + 1 : Fin n).val = 0 := by
    have h' := congrArg (fun x : Fin n ↦ (x - i).val) h
    rw [← fin_one_add_one hn, add_sub_cancel_left, sub_self] at h'
    exact h'
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega : 2 < n)] at h2

private lemma fin_add_two_ne_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i + 2 ≠ i + 1 :=
  fun h ↦ fin_add_one_ne_self (by omega) (i + 1)
    (by simpa [add_assoc, fin_one_add_one hn] using h)

private lemma cycleGraph_adj_iff_succ_add_two {m : ℕ} (i j : Fin (m + 2)) :
    (cycleGraph (m + 2)).Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
  rw [cycleGraph_adj]
  constructor <;> rintro (h | h)
  · exact Or.inr (sub_eq_iff_eq_add'.mp h)
  · exact Or.inl (sub_eq_iff_eq_add'.mp h)
  · exact Or.inr (sub_eq_iff_eq_add'.mpr h)
  · exact Or.inl (sub_eq_iff_eq_add'.mpr h)

/-- Canonical adjacent rim edge `(0, 1)` on `WGraph v` for `5 ≤ v`. -/
theorem cycleGraph_adj_zero_one {v : ℕ} (hv : 5 ≤ v) :
    (cycleGraph (v - 1)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 5 := ⟨v - 5, by omega⟩
  change (cycleGraph ((k + 2) + 2)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [cycleGraph_adj_iff_succ_add_two]
  left; ext; simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2 + 2)]

/-- Canonical non-adjacent rim pair `(0, 2)` on `WGraph v` for `5 ≤ v`. -/
theorem not_cycleGraph_adj_zero_two {v : ℕ} (hv : 5 ≤ v) :
    ¬ (cycleGraph (v - 1)).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 5 := ⟨v - 5, by omega⟩
  change ¬ (cycleGraph ((k + 2) + 2)).Adj ⟨0, by omega⟩ ⟨2, by omega⟩
  rw [cycleGraph_adj_iff_succ_add_two]
  rintro (h | h) <;> have hval := congrArg Fin.val h
  · simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2 + 2)] at hval
  · simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < k + 2 + 2)] at hval

/-- For `5 ≤ v`, there exists a pair of distinct non-adjacent rim vertices in `WGraph v`. -/
theorem exists_oppRimPair {v : ℕ} (hv : 5 ≤ v) :
    ∃ i j : Fin (v - 1), i ≠ j ∧ ¬ (cycleGraph (v - 1)).Adj i j :=
  ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], not_cycleGraph_adj_zero_two hv⟩

end Geometry

/-! ### 2. One-Step TN11C Markov Walk and Two-Detector Probability -/

section WalkModel

/-- Uniform initial distribution over all `v` vertices of `WGraph v` (`5 ≤ v`). -/
def unifWheelPMF (v : ℕ) (hv : 5 ≤ v) : PMF (WVert v) :=
  PMF.ofFintype (fun _ : WVert v ↦ ((v : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, fintype_card_wVert (by omega), nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top v))

/-- Definitional evaluation of `unifWheelPMF`. -/
@[simp]
theorem unifWheelPMF_apply (v : ℕ) (hv : 5 ≤ v) (x : WVert v) :
    unifWheelPMF v hv x = ((v : ℝ≥0∞))⁻¹ := rfl

/-- The `TN11C` Markov chain path law on `ℕ → WVert v` with uniform start and simple random
walk transition kernel on `WGraph v`. -/
def wheelWalkLaw (v : ℕ) (hv : 5 ≤ v) : Measure (ℕ → WVert v) :=
  markovChainLaw (unifWheelPMF v hv).toMeasure ((WGraph v).srwKernel (wGraph_degree_pos v hv))

/-- `wheelWalkLaw v hv` is a probability measure. -/
theorem wheelWalkLaw_isProbabilityMeasure (v : ℕ) (hv : 5 ≤ v) :
    IsProbabilityMeasure (wheelWalkLaw v hv) := by
  dsimp [wheelWalkLaw]
  infer_instance

/-- Number of visits to vertex `u` along the one-step trajectory `(x₀, x₁)` (times `0` and `1`). -/
def stepVisitCount {v : ℕ} (x₀ x₁ u : WVert v) : ℕ :=
  (if x₀ = u then 1 else 0) + (if x₁ = u then 1 else 0)

/-- Definitional unfolding of `stepVisitCount`. -/
theorem stepVisitCount_def {v : ℕ} (x₀ x₁ u : WVert v) :
    stepVisitCount x₀ x₁ u = (if x₀ = u then 1 else 0) + (if x₁ = u then 1 else 0) := rfl

/-- Conditional detection probability on trajectory `(x₀, x₁)` when two detectors at `d₁` and
`d₂` independently produce false negatives with probability `r` at every node visit. -/
def pathDetectProb {v : ℕ} (r : ℝ) (d₁ d₂ x₀ x₁ : WVert v) : ℝ :=
  1 - r ^ (stepVisitCount x₀ x₁ d₁ + stepVisitCount x₀ x₁ d₂)

/-- Definitional unfolding of `pathDetectProb`. -/
theorem pathDetectProb_def {v : ℕ} (r : ℝ) (d₁ d₂ x₀ x₁ : WVert v) :
    pathDetectProb r d₁ d₂ x₀ x₁ = 1 - r ^ (stepVisitCount x₀ x₁ d₁ + stepVisitCount x₀ x₁ d₂) :=
  rfl

/-- Symmetry of `pathDetectProb` in the two detector locations `d₁` and `d₂`. -/
theorem pathDetectProb_comm {v : ℕ} (r : ℝ) (d₁ d₂ x₀ x₁ : WVert v) :
    pathDetectProb r d₁ d₂ x₀ x₁ = pathDetectProb r d₂ d₁ x₀ x₁ := by
  simp [pathDetectProb, add_comm]

/-- Symmetry of `pathDetectProb` in the two trajectory points `x₀` and `x₁`. -/
theorem pathDetectProb_swap {v : ℕ} (r : ℝ) (d₁ d₂ x₀ x₁ : WVert v) :
    pathDetectProb r d₁ d₂ x₀ x₁ = pathDetectProb r d₁ d₂ x₁ x₀ := by
  simp [pathDetectProb, stepVisitCount, add_comm]

/-- One-step (`t₀ = 1`) two-detector `TN11C` detection probability on the `v`-vertex wheel
network for false-negative rate `r` and detector placements `d₁, d₂ : WVert v`, defined as the
expectation of `pathDetectProb` under `wheelWalkLaw v hv`. -/
def wheelTwoDetProb (v : ℕ) (hv : 5 ≤ v) (r : ℝ) (d₁ d₂ : WVert v) : ℝ :=
  ∫ ω, pathDetectProb r d₁ d₂ (ω 0) (ω 1) ∂wheelWalkLaw v hv

/-- Definitional unfolding of `wheelTwoDetProb`. -/
theorem wheelTwoDetProb_def (v : ℕ) (hv : 5 ≤ v) (r : ℝ) (d₁ d₂ : WVert v) :
    wheelTwoDetProb v hv r d₁ d₂ =
      ∫ ω, pathDetectProb r d₁ d₂ (ω 0) (ω 1) ∂wheelWalkLaw v hv := rfl

/-- Symmetry of `wheelTwoDetProb` in the two detector locations `d₁` and `d₂`. -/
theorem wheelTwoDetProb_comm (v : ℕ) (hv : 5 ≤ v) (r : ℝ) (d₁ d₂ : WVert v) :
    wheelTwoDetProb v hv r d₁ d₂ = wheelTwoDetProb v hv r d₂ d₁ := by
  simp [wheelTwoDetProb, pathDetectProb_comm]

/-- Exact one-step marginal mass of `(ω 0, ω 1) = (x₀, x₁)` under `wheelWalkLaw v hv`. -/
theorem wheelWalkLaw_map_pair_apply_singleton (v : ℕ) (hv : 5 ≤ v) (x₀ x₁ : WVert v) :
    ((wheelWalkLaw v hv).map fun ω ↦ (ω 0, ω 1)) {(x₀, x₁)} =
      unifWheelPMF v hv x₀ * (WGraph v).srwPMF (wGraph_degree_pos v hv) x₀ x₁ := by
  have hpi : Measurable (fun (ω : ℕ → WVert v) (i : Fin 2) ↦ ω i.1) := by fun_prop
  have hpair : Measurable (fun ω : ℕ → WVert v ↦ (ω 0, ω 1)) := by fun_prop
  have hpre : (fun ω : ℕ → WVert v ↦ (ω 0, ω 1)) ⁻¹' {(x₀, x₁)} =
      (fun ω (i : Fin 2) ↦ ω i.1) ⁻¹' {![x₀, x₁]} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff,
      Fin.forall_fin_two]
    rfl
  rw [Measure.map_apply hpair (measurableSet_singleton _), hpre,
    ← Measure.map_apply hpi (measurableSet_singleton _)]
  have hpref := markovChainLaw_map_prefix_apply_singleton (unifWheelPMF v hv).toMeasure
    ((WGraph v).srwKernel (wGraph_degree_pos v hv)) 1 ![x₀, x₁]
  simpa [wheelWalkLaw, Fin.prod_univ_one, PMF.toMeasure_apply_singleton] using hpref

/-- Expressing `wheelTwoDetProb` as a finite sum over `(x₀, x₁)` weighted by the one-step path
marginal mass. -/
theorem wheelTwoDetProb_eq_sum_pair (v : ℕ) (hv : 5 ≤ v) (r : ℝ) (d₁ d₂ : WVert v) :
    wheelTwoDetProb v hv r d₁ d₂ =
      ∑ x₀ : WVert v, ∑ x₁ : WVert v,
        (((wheelWalkLaw v hv).map fun ω ↦ (ω 0, ω 1)) {(x₀, x₁)}).toReal *
          pathDetectProb r d₁ d₂ x₀ x₁ := by
  have hprob := wheelWalkLaw_isProbabilityMeasure v hv
  have hpair : Measurable (fun ω : ℕ → WVert v ↦ (ω 0, ω 1)) := by fun_prop
  let g : WVert v × WVert v → ℝ := fun p ↦ pathDetectProb r d₁ d₂ p.1 p.2
  have hint : Integrable g ((wheelWalkLaw v hv).map fun ω ↦ (ω 0, ω 1)) :=
    Integrable.of_finite
  rw [wheelTwoDetProb_def, ← integral_map hpair.aemeasurable hint.aestronglyMeasurable,
    integral_fintype hint]
  simp only [measureReal_def, smul_eq_mul, Fintype.sum_prod_type]
  rfl

/-- Expressing `wheelTwoDetProb` as a sum over starting vertices `x₀` and graph neighbors `x₁`. -/
theorem wheelTwoDetProb_eq_sum_neighbors (v : ℕ) (hv : 5 ≤ v) (r : ℝ) (d₁ d₂ : WVert v) :
    wheelTwoDetProb v hv r d₁ d₂ =
      ∑ x₀ : WVert v, ∑ x₁ ∈ (WGraph v).neighborFinset x₀,
        (1 / (v : ℝ)) * (1 / ((WGraph v).degree x₀ : ℝ)) * pathDetectProb r d₁ d₂ x₀ x₁ := by
  rw [wheelTwoDetProb_eq_sum_pair]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [← Finset.sum_subset (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun x₁ hx₁ ↦ ?_
    have hadj : (WGraph v).Adj x₀ x₁ := (WGraph v).mem_neighborFinset x₀ x₁ |>.mp hx₁
    rw [wheelWalkLaw_map_pair_apply_singleton, unifWheelPMF_apply,
      SimpleGraph.srwPMF_apply_of_adj (WGraph v) (wGraph_degree_pos v hv) hadj,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, one_div, one_div]
  · intro x₁ _ hx₁
    have hnadj : ¬ (WGraph v).Adj x₀ x₁ :=
      fun h ↦ hx₁ ((WGraph v).mem_neighborFinset x₀ x₁ |>.mpr h)
    rw [wheelWalkLaw_map_pair_apply_singleton,
      SimpleGraph.srwPMF_apply_of_not_adj (WGraph v) (wGraph_degree_pos v hv) hnadj,
      mul_zero, ENNReal.toReal_zero, zero_mul]

/-- Independent `4`-coin-flip `Bernoulli(1 - r)` measure for the two detectors at times `0` and
`1` (`0, 1` index detector 1 at times `0, 1`; `2, 3` index detector 2 at times `0, 1`). -/
def bernoulliCoinMeasure (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : Measure (Fin 4 → Bool) :=
  Measure.pi fun _ : Fin 4 ↦
    bernoulliMeasure true false ⟨1 - r, by constructor <;> linarith⟩

/-- Joint detection event on `(ω, c)` where at least one of the two detectors at `d₁` or `d₂`
successfully triggers at time `0` or time `1`. -/
def twoDetJointEvent {v : ℕ} (d₁ d₂ : WVert v) : Set ((ℕ → WVert v) × (Fin 4 → Bool)) :=
  {p | (p.1 0 = d₁ ∧ p.2 0 = true) ∨ (p.1 1 = d₁ ∧ p.2 1 = true) ∨
       (p.1 0 = d₂ ∧ p.2 2 = true) ∨ (p.1 1 = d₂ ∧ p.2 3 = true)}

private lemma bernoulliCoinMeasure_isProb (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsProbabilityMeasure (bernoulliCoinMeasure r hr0 hr1) := by
  dsimp [bernoulliCoinMeasure]; infer_instance

private lemma measurableSet_twoDetJointEvent {v : ℕ} (d₁ d₂ : WVert v) :
    MeasurableSet (twoDetJointEvent d₁ d₂) := by
  have h01 : Measurable fun p : (ℕ → WVert v) × (Fin 4 → Bool) ↦ p.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  have h11 : Measurable fun p : (ℕ → WVert v) × (Fin 4 → Bool) ↦ p.1 1 :=
    (measurable_pi_apply 1).comp measurable_fst
  have hc (k : Fin 4) : Measurable fun p : (ℕ → WVert v) × (Fin 4 → Bool) ↦ p.2 k :=
    (measurable_pi_apply k).comp measurable_snd
  have hm0 := (measurableSet_eq_fun h01 (measurable_const (a := d₁))).inter
    (measurableSet_eq_fun (hc 0) (measurable_const (a := true)))
  have hm1 := (measurableSet_eq_fun h11 (measurable_const (a := d₁))).inter
    (measurableSet_eq_fun (hc 1) (measurable_const (a := true)))
  have hm2 := (measurableSet_eq_fun h01 (measurable_const (a := d₂))).inter
    (measurableSet_eq_fun (hc 2) (measurable_const (a := true)))
  have hm3 := (measurableSet_eq_fun h11 (measurable_const (a := d₂))).inter
    (measurableSet_eq_fun (hc 3) (measurable_const (a := true)))
  exact hm0.union (hm1.union (hm2.union hm3))

private lemma coin_compl_section_measure {v : ℕ} (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (d₁ d₂ : WVert v) (ω : ℕ → WVert v) :
    bernoulliCoinMeasure r hr0 hr1 (Prod.mk ω ⁻¹' (twoDetJointEvent d₁ d₂)ᶜ) =
      ENNReal.ofReal (r ^ (stepVisitCount (ω 0) (ω 1) d₁ + stepVisitCount (ω 0) (ω 1) d₂)) := by
  let q : I := ⟨1 - r, by constructor <;> linarith⟩
  let hit : Fin 4 → Prop
    | 0 => ω 0 = d₁
    | 1 => ω 1 = d₁
    | 2 => ω 0 = d₂
    | 3 => ω 1 = d₂
  let s : Fin 4 → Set Bool := fun k ↦ by classical exact if hit k then {false} else Set.univ
  have hpre : Prod.mk ω ⁻¹' (twoDetJointEvent d₁ d₂)ᶜ = Set.univ.pi s := by
    ext c
    simp only [Set.mem_preimage, Set.mem_compl_iff, twoDetJointEvent, Set.mem_ofPred_eq,
      not_or, not_and, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h k
      have hk : ¬ (hit k ∧ c k = true) := by
        fin_cases k <;> simp_all [hit]
      dsimp [s]; split_ifs with hhit
      · cases hck : c k
        · rfl
        · exact absurd ⟨hhit, hck⟩ hk
      · exact trivial
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      dsimp [s, hit] at h0 h1 h2 h3
      refine ⟨fun hh ↦ ?_, fun hh ↦ ?_, fun hh ↦ ?_, fun hh ↦ ?_⟩
      · rw [ite_eq_left hh] at h0; simp_all
      · rw [ite_eq_left hh] at h1; simp_all
      · rw [ite_eq_left hh] at h2; simp_all
      · rw [ite_eq_left hh] at h3; simp_all
  have hpi : bernoulliCoinMeasure r hr0 hr1 (Set.univ.pi s) =
      ∏ k : Fin 4, bernoulliMeasure true false q (s k) := by
    simp [bernoulliCoinMeasure, q]
  have hterm (k : Fin 4) : bernoulliMeasure true false q (s k) =
      ENNReal.ofReal (r ^ (by classical exact if hit k then 1 else 0)) := by
    classical
    dsimp [s]
    split_ifs with hk
    · rw [bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false)
        (by simp) rfl, ← ENNReal.ofReal_coe_nnreal]
      simp [q]
    · simp
  have hpow : (∏ k : Fin 4, r ^ (by classical exact if hit k then 1 else 0)) =
      r ^ (stepVisitCount (ω 0) (ω 1) d₁ + stepVisitCount (ω 0) (ω 1) d₂) := by
    classical
    by_cases h0 : ω 0 = d₁ <;> by_cases h1 : ω 1 = d₁ <;>
      by_cases h2 : ω 0 = d₂ <;> by_cases h3 : ω 1 = d₂ <;>
      simp [Fin.prod_univ_four, hit, stepVisitCount, h0, h1, h2, h3, pow_add] <;>
      split_ifs <;> ring
  rw [hpre, hpi]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ by positivity), hpow]

/-- **Joint probability equivalence**: on the product probability space of the one-step `TN11C`
Markov walk and four independent `Bernoulli(1 - r)` virtual-detection coin flips (`0 ≤ r ≤ 1`),
the probability of detecting the virus equals `wheelTwoDetProb v hv r d₁ d₂`. -/
theorem wheelTwoDetProb_eq_joint_bernoulli (v : ℕ) (hv : 5 ≤ v) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (d₁ d₂ : WVert v) :
    ((wheelWalkLaw v hv).prod (bernoulliCoinMeasure r hr0 hr1)).real (twoDetJointEvent d₁ d₂) =
      wheelTwoDetProb v hv r d₁ d₂ := by
  have hprobW := wheelWalkLaw_isProbabilityMeasure v hv
  have hprobC := bernoulliCoinMeasure_isProb r hr0 hr1
  have hmeas := measurableSet_twoDetJointEvent d₁ d₂
  have hcompl_eq : ((wheelWalkLaw v hv).prod (bernoulliCoinMeasure r hr0 hr1)).real
      (twoDetJointEvent d₁ d₂)ᶜ = 1 - wheelTwoDetProb v hv r d₁ d₂ := by
    rw [measureReal_def, Measure.prod_apply hmeas.compl]
    simp_rw [coin_compl_section_measure r hr0 hr1 d₁ d₂]
    let f : (ℕ → WVert v) → ℝ :=
      fun ω ↦ r ^ (stepVisitCount (ω 0) (ω 1) d₁ + stepVisitCount (ω 0) (ω 1) d₂)
    have hf_meas : Measurable f := by
      have hdisc : Measurable (fun p : WVert v × WVert v ↦
          r ^ (stepVisitCount p.1 p.2 d₁ + stepVisitCount p.1 p.2 d₂)) :=
        Measurable.of_discrete
      have hpair : Measurable (fun ω : ℕ → WVert v ↦ (ω 0, ω 1)) := by fun_prop
      exact hdisc.comp hpair
    have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ pow_nonneg hr0 _
    have hf_int : Integrable f (wheelWalkLaw v hv) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hf_nn ω)]; exact pow_le_one₀ hr0 hr1)
    have htoReal : (∫⁻ ω, ENNReal.ofReal (f ω) ∂wheelWalkLaw v hv).toReal =
        ∫ ω, f ω ∂wheelWalkLaw v hv :=
      (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn)
        hf_meas.aestronglyMeasurable).symm
    have hsub : wheelTwoDetProb v hv r d₁ d₂ =
        (∫ _ : ℕ → WVert v, (1 : ℝ) ∂wheelWalkLaw v hv) - ∫ ω, f ω ∂wheelWalkLaw v hv :=
      integral_sub (integrable_const 1) hf_int
    have hconst : (∫ _ : ℕ → WVert v, (1 : ℝ) ∂wheelWalkLaw v hv) = 1 := by
      simp [probReal_univ]
    rw [htoReal]
    linarith
  have hsum := measureReal_add_measureReal_compl hmeas
    (μ := (wheelWalkLaw v hv).prod (bernoulliCoinMeasure r hr0 hr1))
  rw [probReal_univ] at hsum
  linarith

/-- For `0 ≤ r ≤ 1`, `wheelTwoDetProb v hv r d₁ d₂` is nonnegative. -/
theorem wheelTwoDetProb_nonneg (v : ℕ) (hv : 5 ≤ v) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (d₁ d₂ : WVert v) : 0 ≤ wheelTwoDetProb v hv r d₁ d₂ := by
  rw [← wheelTwoDetProb_eq_joint_bernoulli v hv hr0 hr1 d₁ d₂]
  exact measureReal_nonneg

/-- For `0 ≤ r ≤ 1`, `wheelTwoDetProb v hv r d₁ d₂ ≤ 1`. -/
theorem wheelTwoDetProb_le_one (v : ℕ) (hv : 5 ≤ v) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (d₁ d₂ : WVert v) : wheelTwoDetProb v hv r d₁ d₂ ≤ 1 := by
  have hprobW := wheelWalkLaw_isProbabilityMeasure v hv
  have hprobC := bernoulliCoinMeasure_isProb r hr0 hr1
  rw [← wheelTwoDetProb_eq_joint_bernoulli v hv hr0 hr1 d₁ d₂]
  exact measureReal_le_one

private lemma wheelTwoDetProb_eq_wheelSums_add_five (m : ℕ) (r : ℝ) (d₁ d₂ : WVert (m + 5)) :
    wheelTwoDetProb (m + 5) (by omega) r d₁ d₂ =
      (∑ j : Fin (m + 4), pathDetectProb (v := m + 5) r d₁ d₂ none (some j)) /
        (((m + 5 : ℕ) : ℝ) * (m + 4)) +
      (∑ k : Fin (m + 4),
        (pathDetectProb (v := m + 5) r d₁ d₂ (some k) none +
          pathDetectProb (v := m + 5) r d₁ d₂ (some k) (some (k - (1 : Fin (m + 4)))) +
          pathDetectProb (v := m + 5) r d₁ d₂ (some k) (some (k + (1 : Fin (m + 4)))))) /
        (3 * ((m + 5 : ℕ) : ℝ)) := by
  have hopt : ∀ f : WVert (m + 5) → ℝ,
      (∑ x₀ : WVert (m + 5), f x₀) = f none + ∑ k : Fin (m + 4), f (some k) := fun f ↦
    Fintype.sum_option (α := Fin (m + 4)) f
  rw [wheelTwoDetProb_eq_sum_neighbors, hopt]
  have hnone : ∑ x₁ ∈ (WGraph (m + 5)).neighborFinset none,
      (1 / ((m + 5 : ℕ) : ℝ)) * (1 / ((WGraph (m + 5)).degree none : ℝ)) *
        pathDetectProb r d₁ d₂ none x₁ =
      (∑ j : Fin (m + 4), pathDetectProb (v := m + 5) r d₁ d₂ none (some j)) /
        (((m + 5 : ℕ) : ℝ) * (m + 4)) := by
    rw [wGraph_neighborFinset_none, Finset.sum_map, wGraph_degree_none]
    simp only [Function.Embedding.coeFn_mk, ← Finset.mul_sum]
    push_cast
    change (1 / ((m : ℝ) + 5)) * (1 / ((m : ℝ) + 4)) *
        (∑ j : Fin (m + 4), pathDetectProb (v := m + 5) r d₁ d₂ none (some j)) =
      (∑ j : Fin (m + 4), pathDetectProb (v := m + 5) r d₁ d₂ none (some j)) /
        (((m : ℝ) + 5) * ((m : ℝ) + 4))
    have hm4 : (m : ℝ) + 4 ≠ 0 := by positivity
    have hm5 : (m : ℝ) + 5 ≠ 0 := by positivity
    field_simp [hm4, hm5]
  have hsome : ∀ k : Fin (m + 4), ∑ x₁ ∈ (WGraph (m + 5)).neighborFinset (some k),
      (1 / ((m + 5 : ℕ) : ℝ)) * (1 / ((WGraph (m + 5)).degree (some k) : ℝ)) *
        pathDetectProb r d₁ d₂ (some k) x₁ =
      (pathDetectProb (v := m + 5) r d₁ d₂ (some k) none +
        pathDetectProb (v := m + 5) r d₁ d₂ (some k) (some (k - (1 : Fin (m + 4)))) +
        pathDetectProb (v := m + 5) r d₁ d₂ (some k) (some (k + (1 : Fin (m + 4))))) /
        (3 * ((m + 5 : ℕ) : ℝ)) := fun k ↦ by
    have hdeg : (WGraph (m + 5)).degree (some k) = 3 :=
      wGraph_degree_some (v := m + 5) (by omega) k
    rw [wGraph_neighborFinset_some, Finset.sum_insert (by simp), hdeg, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.cast_ofNat]
    change 1 / ↑(m + 5) * (1 / 3) * pathDetectProb (v := m + 5) r d₁ d₂ (some k) none +
        ∑ x ∈ (cycleGraph (m + 4)).neighborFinset k,
          1 / ↑(m + 5) * (1 / 3) * pathDetectProb (v := m + 5) r d₁ d₂ (some k) (some x) =
      (pathDetectProb (v := m + 5) r d₁ d₂ (some k) none +
          pathDetectProb (v := m + 5) r d₁ d₂ (some k) (some (k - (1 : Fin (m + 4)))) +
          pathDetectProb (v := m + 5) r d₁ d₂ (some k) (some (k + (1 : Fin (m + 4))))) /
        (3 * ↑(m + 5))
    have hnb : (cycleGraph (m + 4)).neighborFinset k =
        {k - (1 : Fin (m + 4)), k + (1 : Fin (m + 4))} :=
      cycleGraph_neighborFinset (n := m + 2)
    have hne : k - (1 : Fin (m + 4)) ≠ k + (1 : Fin (m + 4)) :=
      fin_sub_one_ne_add_one (by omega) k
    rw [hnb, Finset.sum_pair hne]
    ring
  rw [hnone]
  simp_rw [hsome, ← Finset.sum_div]

end WalkModel

/-! ### 3. Closed-Form Detection Probabilities (`tab:detectionprobability`) -/

section ClosedForms

/-- Closed-form one-step detection probability for adjacent rim detectors (`A_adj`). -/
def pAdj (r : ℝ) (v : ℕ) : ℝ :=
  2 * (1 - r) * (4 * (v : ℝ) - 1 + r * v - r) / (3 * v * (v - 1))

/-- Definitional unfolding of `pAdj`. -/
theorem pAdj_def (r : ℝ) (v : ℕ) :
    pAdj r v = 2 * (1 - r) * (4 * (v : ℝ) - 1 + r * v - r) / (3 * v * (v - 1)) := rfl

/-- Closed-form one-step detection probability for distinct non-adjacent rim detectors (`A_do`). -/
def pDo (r : ℝ) (v : ℕ) : ℝ :=
  2 * (1 - r) * (5 * (v : ℝ) - 2) / (3 * v * (v - 1))

/-- Definitional unfolding of `pDo`. -/
theorem pDo_def (r : ℝ) (v : ℕ) :
    pDo r v = 2 * (1 - r) * (5 * (v : ℝ) - 2) / (3 * v * (v - 1)) := rfl

/-- Closed-form one-step detection probability when both detectors coincide on a rim vertex. -/
def pSameRim (r : ℝ) (v : ℕ) : ℝ :=
  (1 - r ^ 2) * (5 * (v : ℝ) - 2) / (3 * v * (v - 1))

/-- Definitional unfolding of `pSameRim`. -/
theorem pSameRim_def (r : ℝ) (v : ℕ) :
    pSameRim r v = (1 - r ^ 2) * (5 * (v : ℝ) - 2) / (3 * v * (v - 1)) := rfl

/-- Closed-form one-step detection probability for center-edge placement (`A_ce`). -/
def pCe (r : ℝ) (v : ℕ) : ℝ :=
  (1 - r) * ((v : ℝ) ^ 2 + 5 * v + r * v + 2 * r - 6) / (3 * v * (v - 1))

/-- Definitional unfolding of `pCe`. -/
theorem pCe_def (r : ℝ) (v : ℕ) :
    pCe r v = (1 - r) * ((v : ℝ) ^ 2 + 5 * v + r * v + 2 * r - 6) / (3 * v * (v - 1)) := rfl

/-- Closed-form one-step detection probability for center-center placement (`A_cc`). -/
def pCc (r : ℝ) (v : ℕ) : ℝ :=
  (1 - r) * (1 + r) * ((v : ℝ) + 2) / (3 * v)

/-- Definitional unfolding of `pCc`. -/
theorem pCc_def (r : ℝ) (v : ℕ) :
    pCc r v = (1 - r) * (1 + r) * ((v : ℝ) + 2) / (3 * v) := rfl

private lemma sum_fin_ite_eq {n : ℕ} [NeZero n] (i : Fin n) (a b : ℝ) :
    ∑ k : Fin n, (if k = i then a else b) = a + ((n : ℝ) - 1) * b := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl]
  have hrest : ∑ k ∈ Finset.univ.erase i, (if k = i then a else b) =
      ∑ _k ∈ Finset.univ.erase i, b :=
    Finset.sum_congr rfl fun k hk ↦ ite_eq_right (Finset.mem_erase.mp hk).1
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]

private lemma sum_fin_ite_eq_zero {n : ℕ} (i : Fin n) (a : ℝ) :
    ∑ k : Fin n, (if k = i then a else 0) = a := by simp

private lemma sum_fin_ite_sub_one {n : ℕ} [NeZero n] (i : Fin n) (a : ℝ) :
    ∑ k : Fin n, (if k - 1 = i then a else 0) = a := by
  rw [Fintype.sum_equiv (Equiv.subRight (1 : Fin n)) (fun k ↦ if k - 1 = i then a else 0)
    (fun y ↦ if y = i then a else 0) (fun _ ↦ rfl)]
  simp

private lemma sum_fin_ite_add_one {n : ℕ} [NeZero n] (i : Fin n) (a : ℝ) :
    ∑ k : Fin n, (if k + 1 = i then a else 0) = a := by
  rw [Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) (fun k ↦ if k + 1 = i then a else 0)
    (fun y ↦ if y = i then a else 0) (fun _ ↦ rfl)]
  simp

private lemma pathDetectProb_rim_pair_disjoint {v : ℕ} (r : ℝ)
    {i j : Fin (v - 1)} (hij : i ≠ j) {u w : Fin (v - 1)} (huw : u ≠ w)
    (hnadj : ¬ (i = u ∧ j = w) ∧ ¬ (i = w ∧ j = u)) :
    pathDetectProb r (some i) (some j) (some u) (some w) =
      (if u = i ∨ w = i then 1 - r else 0) + (if u = j ∨ w = j then 1 - r else 0) := by
  by_cases hui : u = i <;> by_cases hwi : w = i <;>
    by_cases huj : u = j <;> by_cases hwj : w = j <;>
    simp_all [pathDetectProb, stepVisitCount]

private lemma add_five_den_ne (m : ℕ) :
    ((m : ℝ) + 4 ≠ 0) ∧ ((m : ℝ) + 5 ≠ 0) ∧ ((4 : ℝ) + m ≠ 0) ∧ ((5 : ℝ) + m ≠ 0) :=
  ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- Closed-form one-step detection probability for both detectors at the center node (`A_cc`). -/
theorem wheelTwoDetProb_center_center {v : ℕ} (hv : 5 ≤ v) (r : ℝ) :
    wheelTwoDetProb v hv r none none =
      (1 - r) * (1 + r) * ((v : ℝ) + 2) / (3 * v) := by
  obtain ⟨m, rfl⟩ : ∃ m, v = m + 5 := ⟨v - 5, by omega⟩
  rw [wheelTwoDetProb_eq_wheelSums_add_five]
  have h1 : ∀ j : Fin (m + 4),
      pathDetectProb (v := m + 5) r none none none (some j) = 1 - r ^ 2 := fun j ↦ by
    simp [pathDetectProb, stepVisitCount]
  have h2 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r none none (some k) none = 1 - r ^ 2 := fun k ↦ by
    rw [pathDetectProb_swap]; exact h1 k
  have h3 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r none none (some k) (some (k - (1 : Fin (m + 4)))) = 0 :=
    fun k ↦ by simp [pathDetectProb, stepVisitCount]
  have h4 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r none none (some k) (some (k + (1 : Fin (m + 4)))) = 0 :=
    fun k ↦ by simp [pathDetectProb, stepVisitCount]
  simp_rw [h1, h2, h3, h4, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; obtain ⟨h1', h2', h3', h4'⟩ := add_five_den_ne m
  field_simp [h1', h2', h3', h4']; ring

private lemma wheelTwoDetProb_center_edge_add_five (m : ℕ) (r : ℝ) (i : Fin (m + 4)) :
    wheelTwoDetProb (m + 5) (by omega) r none (some i) =
      (1 - r) * (((m + 5 : ℕ) : ℝ) ^ 2 + 5 * (m + 5 : ℕ) + r * (m + 5 : ℕ) + 2 * r - 6) /
        (3 * (m + 5 : ℕ) * ((m + 5 : ℕ) - 1)) := by
  rw [wheelTwoDetProb_eq_wheelSums_add_five]
  have h1 : ∀ j : Fin (m + 4),
      pathDetectProb (v := m + 5) r none (some i) none (some j) =
        if j = i then 1 - r ^ 2 else 1 - r := fun j ↦ by
    by_cases hj : j = i <;> simp [pathDetectProb, stepVisitCount, hj]
  have h2 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r none (some i) (some k) none =
        if k = i then 1 - r ^ 2 else 1 - r := fun k ↦ by
    rw [pathDetectProb_swap]; exact h1 k
  have h3 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r none (some i) (some k) (some (k - (1 : Fin (m + 4)))) =
        (if k = i then 1 - r else 0) + (if k - 1 = i then 1 - r else 0) := fun k ↦ by
    have hne : k ≠ k - 1 := (fin_sub_one_ne_self (by omega) k).symm
    by_cases hk1 : k = i <;> by_cases hk2 : k - 1 = i <;> simp_all [pathDetectProb, stepVisitCount]
  have h4 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r none (some i) (some k) (some (k + (1 : Fin (m + 4)))) =
        (if k = i then 1 - r else 0) + (if k + 1 = i then 1 - r else 0) := fun k ↦ by
    have hne : k ≠ k + 1 := (fin_add_one_ne_self (by omega) k).symm
    by_cases hk1 : k = i <;> by_cases hk2 : k + 1 = i <;> simp_all [pathDetectProb, stepVisitCount]
  simp_rw [Finset.sum_add_distrib, h1, h2, h3, h4, Finset.sum_add_distrib, sum_fin_ite_eq,
    sum_fin_ite_sub_one, sum_fin_ite_add_one]
  push_cast; rw [show (m : ℝ) + 5 - 1 = (m : ℝ) + 4 by ring]
  obtain ⟨h1', h2', h3', h4'⟩ := add_five_den_ne m
  field_simp [h1', h2', h3', h4']; ring

/-- Closed-form one-step detection probability for center-edge placement (`A_ce`). -/
theorem wheelTwoDetProb_center_edge {v : ℕ} (hv : 5 ≤ v) (r : ℝ) (i : Fin (v - 1)) :
    wheelTwoDetProb v hv r none (some i) =
      (1 - r) * ((v : ℝ) ^ 2 + 5 * v + r * v + 2 * r - 6) / (3 * v * (v - 1)) := by
  revert i; obtain ⟨m, rfl⟩ : ∃ m, v = m + 5 := ⟨v - 5, by omega⟩
  exact wheelTwoDetProb_center_edge_add_five m r

/-- Symmetric closed-form one-step detection probability for edge-center placement. -/
theorem wheelTwoDetProb_edge_center {v : ℕ} (hv : 5 ≤ v) (r : ℝ) (i : Fin (v - 1)) :
    wheelTwoDetProb v hv r (some i) none =
      (1 - r) * ((v : ℝ) ^ 2 + 5 * v + r * v + 2 * r - 6) / (3 * v * (v - 1)) := by
  rw [wheelTwoDetProb_comm, wheelTwoDetProb_center_edge]

private lemma wheelTwoDetProb_nonadj_add_five (m : ℕ) (r : ℝ) {i j : Fin (m + 4)}
    (hij : i ≠ j) (hnadj : ¬ (cycleGraph (m + 4)).Adj i j) :
    wheelTwoDetProb (m + 5) (by omega) r (some i) (some j) =
      2 * (1 - r) * (5 * ((m + 5 : ℕ) : ℝ) - 2) /
        (3 * (m + 5 : ℕ) * ((m + 5 : ℕ) - 1)) := by
  rw [wheelTwoDetProb_eq_wheelSums_add_five]
  have hcyc : ¬ (j = i + 1 ∨ i = j + 1) := by
    simpa [cycleGraph_adj_iff_succ_add_two (m := m + 2)] using hnadj
  have h1 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r (some i) (some j) none (some k) =
        (if k = i then 1 - r else 0) + (if k = j then 1 - r else 0) := fun k ↦ by
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [pathDetectProb, stepVisitCount]
  have h2 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r (some i) (some j) (some k) none =
        (if k = i then 1 - r else 0) + (if k = j then 1 - r else 0) := fun k ↦ by
    rw [pathDetectProb_swap]; exact h1 k
  have h3 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r (some i) (some j) (some k) (some (k - (1 : Fin (m + 4)))) =
        ((if k = i then 1 - r else 0) + (if k - 1 = i then 1 - r else 0)) +
        ((if k = j then 1 - r else 0) + (if k - 1 = j then 1 - r else 0)) := fun k ↦ by
    rw [pathDetectProb_rim_pair_disjoint (v := m + 5) r hij
      (fin_sub_one_ne_self (by omega) k).symm ?_]
    · have hsplit (u : Fin (m + 4)) : (if k = u ∨ k - 1 = u then 1 - r else 0) =
          (if k = u then 1 - r else 0) + (if k - 1 = u then 1 - r else 0) := by
        have hne : k ≠ k - 1 := (fin_sub_one_ne_self (by omega) k).symm
        by_cases hk1 : k = u <;> by_cases hk2 : k - 1 = u <;> simp_all
      rw [hsplit i, hsplit j]
    · constructor
      · rintro ⟨hik, hjk⟩; exact hcyc (Or.inr (by rw [hik, hjk, sub_add_cancel]))
      · rintro ⟨hik, hjk⟩; exact hcyc (Or.inl (by rw [hik, hjk, sub_add_cancel]))
  have h4 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r (some i) (some j) (some k) (some (k + (1 : Fin (m + 4)))) =
        ((if k = i then 1 - r else 0) + (if k + 1 = i then 1 - r else 0)) +
        ((if k = j then 1 - r else 0) + (if k + 1 = j then 1 - r else 0)) := fun k ↦ by
    rw [pathDetectProb_rim_pair_disjoint (v := m + 5) r hij
      (fin_add_one_ne_self (by omega) k).symm ?_]
    · have hsplit (u : Fin (m + 4)) : (if k = u ∨ k + 1 = u then 1 - r else 0) =
          (if k = u then 1 - r else 0) + (if k + 1 = u then 1 - r else 0) := by
        have hne : k ≠ k + 1 := (fin_add_one_ne_self (by omega) k).symm
        by_cases hk1 : k = u <;> by_cases hk2 : k + 1 = u <;> simp_all
      rw [hsplit i, hsplit j]
    · constructor
      · rintro ⟨hik, hjk⟩; exact hcyc (Or.inl (by rw [hik, hjk]))
      · rintro ⟨hik, hjk⟩; exact hcyc (Or.inr (by rw [hik, hjk]))
  simp_rw [Finset.sum_add_distrib, h1, h2, h3, h4, Finset.sum_add_distrib, sum_fin_ite_eq_zero,
    sum_fin_ite_sub_one, sum_fin_ite_add_one]
  push_cast; rw [show (m : ℝ) + 5 - 1 = (m : ℝ) + 4 by ring]
  obtain ⟨h1', h2', h3', h4'⟩ := add_five_den_ne m
  field_simp [h1', h2', h3', h4']; ring

/-- Closed-form one-step detection probability for distinct non-adjacent rim detectors (`A_do`). -/
theorem wheelTwoDetProb_nonadj {v : ℕ} (hv : 5 ≤ v) (r : ℝ) {i j : Fin (v - 1)}
    (hij : i ≠ j) (hnadj : ¬ (cycleGraph (v - 1)).Adj i j) :
    wheelTwoDetProb v hv r (some i) (some j) =
      2 * (1 - r) * (5 * (v : ℝ) - 2) / (3 * v * (v - 1)) := by
  revert i j hij hnadj; obtain ⟨m, rfl⟩ : ∃ m, v = m + 5 := ⟨v - 5, by omega⟩
  intro i j hij hnadj; exact wheelTwoDetProb_nonadj_add_five m r hij hnadj

private lemma wheelTwoDetProb_adj_succ (m : ℕ) (r : ℝ) (i : Fin (m + 4)) :
    wheelTwoDetProb (m + 5) (by omega) r (some i) (some (i + (1 : Fin (m + 4)))) =
      2 * (1 - r) * (4 * (((m + 5 : ℕ) : ℝ)) - 1 + r * (m + 5 : ℕ) - r) /
        (3 * (m + 5 : ℕ) * ((m + 5 : ℕ) - 1)) := by
  rw [wheelTwoDetProb_eq_wheelSums_add_five]
  have hne : i ≠ i + 1 := (fin_add_one_ne_self (by omega) i).symm
  have hi20 : i + 2 ≠ i := fin_add_two_ne_self (by omega) i
  have hi21 : i + 2 ≠ i + 1 := fin_add_two_ne_add_one (by omega) i
  have hi0m : i - 1 ≠ i := fin_sub_one_ne_self (by omega) i
  have hi1m : i - 1 ≠ i + 1 := fin_sub_one_ne_add_one (by omega) i
  have h12_eq : (1 : Fin (m + 4)) + 1 = 2 := fin_one_add_one (by omega)
  have h21_ne : (1 : Fin (m + 4)) ≠ 2 := fun h ↦
    hi21.symm (by rw [← h12_eq]; exact congrArg (i + ·) h)
  have h20_ne : (2 : Fin (m + 4)) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < m + 4)] at hv
  have h1 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r (some i) (some (i + (1 : Fin (m + 4)))) none (some k) =
        (if k = i then 1 - r else 0) + (if k = i + 1 then 1 - r else 0) := fun k ↦ by
    by_cases hki : k = i <;> by_cases hkj : k = i + 1 <;> simp_all [pathDetectProb, stepVisitCount]
  have h2 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r (some i) (some (i + (1 : Fin (m + 4)))) (some k) none =
        (if k = i then 1 - r else 0) + (if k = i + 1 then 1 - r else 0) := fun k ↦ by
    rw [pathDetectProb_swap]; exact h1 k
  have h3 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r (some i) (some (i + (1 : Fin (m + 4)))) (some k)
          (some (k - (1 : Fin (m + 4)))) =
        (if k = i + 1 then 1 - r ^ 2 else 0) + (if k = i then 1 - r else 0) +
        (if k = i + 2 then 1 - r else 0) := fun k ↦ by
    by_cases hk1 : k = i + 1 <;> by_cases hk0 : k = i <;> by_cases hk2 : k = i + 2
    · exact absurd (hk0.symm.trans hk1) hne
    · exact absurd (hk0.symm.trans hk1) hne
    · exact absurd (hk1.symm.trans hk2) hi21.symm
    · subst hk1; simp [pathDetectProb, stepVisitCount, add_sub_cancel_right, hne.symm, h21_ne]
    · exact absurd (hk0.symm.trans hk2) hi20.symm
    · subst hk0; simp [pathDetectProb, stepVisitCount, hne, hi0m, hi1m, hi20.symm]
    · subst hk2
      have hksub : i + 2 - 1 = i + 1 := by
        rw [← h12_eq, ← add_assoc, add_sub_cancel_right]
      simp [pathDetectProb, stepVisitCount, hksub, hi20, hi21, hne.symm]
    · have hksub0 : k - 1 ≠ i := fun h ↦ hk1 (by rw [← h, sub_add_cancel])
      have hksub1 : k - 1 ≠ i + 1 := fun h ↦ hk2 (by
        have hk' := congrArg (· + (1 : Fin (m + 4))) h
        rw [sub_add_cancel, add_assoc, h12_eq] at hk'; exact hk')
      simp [pathDetectProb, stepVisitCount, hk0, hk1, hk2, hksub0, hksub1]
  have h4 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r (some i) (some (i + (1 : Fin (m + 4)))) (some k)
          (some (k + (1 : Fin (m + 4)))) =
        (if k = i then 1 - r ^ 2 else 0) + (if k = i - 1 then 1 - r else 0) +
        (if k = i + 1 then 1 - r else 0) := fun k ↦ by
    by_cases hk0 : k = i <;> by_cases hkm : k = i - 1 <;> by_cases hk1 : k = i + 1
    · exact absurd (hk0.symm.trans hkm) hi0m.symm
    · exact absurd (hk0.symm.trans hkm) hi0m.symm
    · exact absurd (hk0.symm.trans hk1) hne
    · subst hk0; simp [pathDetectProb, stepVisitCount, hne, hi0m.symm]
    · exact absurd (hkm.symm.trans hk1) hi1m
    · subst hkm; simp [pathDetectProb, stepVisitCount, sub_add_cancel, hi0m, hi1m]
    · subst hk1
      simp [pathDetectProb, stepVisitCount, add_assoc, h12_eq, hne.symm, hi1m.symm, h20_ne,
        h21_ne.symm]
    · have hkadd0 : k + 1 ≠ i := fun h ↦ hkm (by rw [← h, add_sub_cancel_right])
      have hkadd1 : k + 1 ≠ i + 1 := fun h ↦ hk0 (add_right_cancel h)
      simp [pathDetectProb, stepVisitCount, hk0, hkm, hk1, hkadd0, hkadd1]
  simp_rw [Finset.sum_add_distrib, h1, h2, h3, h4, Finset.sum_add_distrib, sum_fin_ite_eq_zero]
  push_cast
  rw [show (m : ℝ) + 5 - 1 = (m : ℝ) + 4 by ring]
  obtain ⟨h1', h2', h3', h4'⟩ := add_five_den_ne m
  field_simp [h1', h2', h3', h4']; ring

/-- Closed-form one-step detection probability for adjacent rim detectors (`A_adj`). -/
theorem wheelTwoDetProb_adj {v : ℕ} (hv : 5 ≤ v) (r : ℝ) {i j : Fin (v - 1)}
    (hij : (cycleGraph (v - 1)).Adj i j) :
    wheelTwoDetProb v hv r (some i) (some j) =
      2 * (1 - r) * (4 * (v : ℝ) - 1 + r * v - r) / (3 * v * (v - 1)) := by
  revert i j hij; obtain ⟨m, rfl⟩ : ∃ m, v = m + 5 := ⟨v - 5, by omega⟩
  intro i j hij
  rcases (cycleGraph_adj_iff_succ_add_two (m := m + 2) i j).mp hij with rfl | rfl
  · exact wheelTwoDetProb_adj_succ m r i
  · rw [wheelTwoDetProb_comm]; exact wheelTwoDetProb_adj_succ m r j

private lemma wheelTwoDetProb_same_rim_add_five (m : ℕ) (r : ℝ) (i : Fin (m + 4)) :
    wheelTwoDetProb (m + 5) (by omega) r (some i) (some i) =
      (1 - r ^ 2) * (5 * ((m + 5 : ℕ) : ℝ) - 2) /
        (3 * (m + 5 : ℕ) * ((m + 5 : ℕ) - 1)) := by
  rw [wheelTwoDetProb_eq_wheelSums_add_five]
  have h1 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r (some i) (some i) none (some k) =
        if k = i then 1 - r ^ 2 else 0 := fun k ↦ by
    by_cases hk : k = i <;> simp [pathDetectProb, stepVisitCount, hk]
  have h2 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r (some i) (some i) (some k) none =
        if k = i then 1 - r ^ 2 else 0 := fun k ↦ by
    rw [pathDetectProb_swap]; exact h1 k
  have h3 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r (some i) (some i) (some k) (some (k - (1 : Fin (m + 4)))) =
        (if k = i then 1 - r ^ 2 else 0) + (if k - 1 = i then 1 - r ^ 2 else 0) := fun k ↦ by
    have hne : k ≠ k - 1 := (fin_sub_one_ne_self (by omega) k).symm
    by_cases hk1 : k = i <;> by_cases hk2 : k - 1 = i <;> simp_all [pathDetectProb, stepVisitCount]
  have h4 : ∀ k : Fin (m + 4),
      pathDetectProb (v := m + 5) r (some i) (some i) (some k) (some (k + (1 : Fin (m + 4)))) =
        (if k = i then 1 - r ^ 2 else 0) + (if k + 1 = i then 1 - r ^ 2 else 0) := fun k ↦ by
    have hne : k ≠ k + 1 := (fin_add_one_ne_self (by omega) k).symm
    by_cases hk1 : k = i <;> by_cases hk2 : k + 1 = i <;> simp_all [pathDetectProb, stepVisitCount]
  simp_rw [Finset.sum_add_distrib, h1, h2, h3, h4, Finset.sum_add_distrib, sum_fin_ite_eq_zero,
    sum_fin_ite_sub_one, sum_fin_ite_add_one]
  push_cast
  rw [show (m : ℝ) + 5 - 1 = (m : ℝ) + 4 by ring]
  obtain ⟨h1', h2', h3', h4'⟩ := add_five_den_ne m
  field_simp [h1', h2', h3', h4']; ring

/-- Closed-form one-step detection probability when both detectors are placed on the same rim
vertex `some i`. -/
theorem wheelTwoDetProb_same_rim {v : ℕ} (hv : 5 ≤ v) (r : ℝ) (i : Fin (v - 1)) :
    wheelTwoDetProb v hv r (some i) (some i) =
      (1 - r ^ 2) * (5 * (v : ℝ) - 2) / (3 * v * (v - 1)) := by
  revert i; obtain ⟨m, rfl⟩ : ∃ m, v = m + 5 := ⟨v - 5, by omega⟩
  exact wheelTwoDetProb_same_rim_add_five m r

/-- Simplified center-edge detection probability at `r = 0`: `(v + 6) / (3 * v)`. -/
theorem wheelTwoDetProb_center_edge_zero {v : ℕ} (hv : 5 ≤ v) (i : Fin (v - 1)) :
    wheelTwoDetProb v hv 0 none (some i) = ((v : ℝ) + 6) / (3 * v) := by
  rw [wheelTwoDetProb_center_edge]
  have hv5 : (5 : ℝ) ≤ v := by exact_mod_cast hv
  have hv0 : (v : ℝ) ≠ 0 := by linarith
  have hvm1 : (v : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hv0, hvm1]; ring

/-- Simplified center-center detection probability at `r = 0`: `(v + 2) / (3 * v)`. -/
theorem wheelTwoDetProb_center_center_zero {v : ℕ} (hv : 5 ≤ v) :
    wheelTwoDetProb v hv 0 none none = ((v : ℝ) + 2) / (3 * v) := by
  rw [wheelTwoDetProb_center_center]; ring

end ClosedForms

/-! ### 4. Asymptotic Limits (`v → ∞`) -/

section Asymptotics

private lemma tendsto_inv_natCast : Tendsto (fun v : ℕ ↦ ((v : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_inv_natCast_sub_one :
    Tendsto (fun v : ℕ ↦ ((v : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ)
    tendsto_natCast_atTop_atTop)

private lemma five_le_ne {v : ℕ} (hv : 5 ≤ v) : (v : ℝ) ≠ 0 ∧ (v : ℝ) - 1 ≠ 0 := by
  have hv5 : (5 : ℝ) ≤ v := by exact_mod_cast hv
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic limit of `pAdj r v` as `v → ∞`: `0`. -/
theorem tendsto_pAdj (r : ℝ) : Tendsto (pAdj r) atTop (𝓝 0) := by
  have h1 := ((tendsto_inv_natCast_sub_one.const_mul (4 + r)).add
    ((tendsto_inv_natCast.const_mul (-1 - r)).mul tendsto_inv_natCast_sub_one)).const_mul
      (2 * (1 - r) / 3)
  simp only [mul_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with v hv
  obtain ⟨hv0, hvm1⟩ := five_le_ne hv
  rw [pAdj_def]; field_simp [hv0, hvm1]; ring

/-- Asymptotic limit of `pDo r v` as `v → ∞`: `0`. -/
theorem tendsto_pDo (r : ℝ) : Tendsto (pDo r) atTop (𝓝 0) := by
  have h1 := ((tendsto_inv_natCast_sub_one.const_mul 5).add
    ((tendsto_inv_natCast.const_mul (-2)).mul tendsto_inv_natCast_sub_one)).const_mul
      (2 * (1 - r) / 3)
  simp only [mul_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with v hv
  obtain ⟨hv0, hvm1⟩ := five_le_ne hv
  rw [pDo_def]; field_simp [hv0, hvm1]; ring

/-- Asymptotic limit of `pCe r v` as `v → ∞`: `(1 - r) / 3`. -/
theorem tendsto_pCe (r : ℝ) : Tendsto (pCe r) atTop (𝓝 ((1 - r) / 3)) := by
  have hfrac := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_natCast_sub_one.const_mul (6 + r))).add
    ((tendsto_inv_natCast.const_mul (2 * r - 6)).mul tendsto_inv_natCast_sub_one)
  have hlim := hfrac.const_mul ((1 - r) / 3)
  simp only [mul_zero, add_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with v hv
  obtain ⟨hv0, hvm1⟩ := five_le_ne hv
  rw [pCe_def]; field_simp [hv0, hvm1]; ring

/-- Asymptotic limit of `pCc r v` as `v → ∞`: `(1 - r ^ 2) / 3`. -/
theorem tendsto_pCc (r : ℝ) : Tendsto (pCc r) atTop (𝓝 ((1 - r ^ 2) / 3)) := by
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_natCast.const_mul 2)).const_mul ((1 - r ^ 2) / 3)
  simp only [mul_zero, add_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with v hv
  obtain ⟨hv0, _⟩ := five_le_ne hv
  rw [pCc_def]; field_simp [hv0]; ring

/-- Asymptotic limit of `wheelTwoDetProb` on adjacent rim nodes (`A_adj`) as `v → ∞`: `0`. -/
theorem tendsto_wheelTwoDetProb_adj (r : ℝ) :
    Tendsto (fun v : ℕ ↦
      if hv : 5 ≤ v then wheelTwoDetProb v hv r (some ⟨0, by omega⟩) (some ⟨1, by omega⟩) else 0)
      atTop (𝓝 0) := by
  refine (tendsto_pAdj r).congr' ?_
  filter_upwards [eventually_ge_atTop 5] with v hv
  rw [dite_eq_left hv, wheelTwoDetProb_adj hv r (cycleGraph_adj_zero_one hv), pAdj_def]

/-- Asymptotic limit of `wheelTwoDetProb` on non-adjacent rim nodes (`A_do`) as `v → ∞`: `0`. -/
theorem tendsto_wheelTwoDetProb_nonadj (r : ℝ) :
    Tendsto (fun v : ℕ ↦
      if hv : 5 ≤ v then wheelTwoDetProb v hv r (some ⟨0, by omega⟩) (some ⟨2, by omega⟩) else 0)
      atTop (𝓝 0) := by
  refine (tendsto_pDo r).congr' ?_
  filter_upwards [eventually_ge_atTop 5] with v hv
  rw [dite_eq_left hv, wheelTwoDetProb_nonadj hv r (by simp [Fin.ext_iff])
    (not_cycleGraph_adj_zero_two hv), pDo_def]

/-- Asymptotic limit of `wheelTwoDetProb` on center-edge placement (`A_ce`) as `v → ∞`:
`(1 - r) / 3`. -/
theorem tendsto_wheelTwoDetProb_center_edge (r : ℝ) :
    Tendsto (fun v : ℕ ↦
      if hv : 5 ≤ v then wheelTwoDetProb v hv r none (some ⟨0, by omega⟩) else 0)
      atTop (𝓝 ((1 - r) / 3)) := by
  refine (tendsto_pCe r).congr' ?_
  filter_upwards [eventually_ge_atTop 5] with v hv
  rw [dite_eq_left hv, wheelTwoDetProb_center_edge hv r _, pCe_def]

/-- Asymptotic limit of `wheelTwoDetProb` on center-center placement (`A_cc`) as `v → ∞`:
`(1 - r ^ 2) / 3`. -/
theorem tendsto_wheelTwoDetProb_center_center (r : ℝ) :
    Tendsto (fun v : ℕ ↦
      if hv : 5 ≤ v then wheelTwoDetProb v hv r none none else 0)
      atTop (𝓝 ((1 - r ^ 2) / 3)) := by
  refine (tendsto_pCc r).congr' ?_
  filter_upwards [eventually_ge_atTop 5] with v hv
  rw [dite_eq_left hv, wheelTwoDetProb_center_center hv r, pCc_def]

end Asymptotics

/-! ### 5. Finite-`v` Comparisons, Threshold Monotonicity, and Concrete Witnesses -/

section Comparisons

private lemma den_pos_of_five_le {v : ℕ} (hv : 5 ≤ v) : (0 : ℝ) < 3 * v * (v - 1) := by
  have hv5 : (5 : ℝ) ≤ v := by exact_mod_cast hv
  have hv1 : (0 : ℝ) < (v : ℝ) - 1 := by linarith
  positivity

/-- For all `v ≥ 5` and `r < 1`, placing detectors on distinct non-adjacent rim nodes strictly
beats placing them on adjacent rim nodes. -/
theorem wheelTwoDetProb_adj_lt_nonadj {v : ℕ} (hv : 5 ≤ v) {r : ℝ} (hr1 : r < 1)
    {i₁ j₁ i₂ j₂ : Fin (v - 1)} (hadj : (cycleGraph (v - 1)).Adj i₁ j₁)
    (hne : i₂ ≠ j₂) (hnadj : ¬ (cycleGraph (v - 1)).Adj i₂ j₂) :
    wheelTwoDetProb v hv r (some i₁) (some j₁) <
      wheelTwoDetProb v hv r (some i₂) (some j₂) := by
  rw [wheelTwoDetProb_adj hv r hadj, wheelTwoDetProb_nonadj hv r hne hnadj]
  have hv5 : (5 : ℝ) ≤ v := by exact_mod_cast hv
  have hv1 : (0 : ℝ) < (v : ℝ) - 1 := by linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hdiff : 2 * (1 - r) * (5 * (v : ℝ) - 2) - 2 * (1 - r) * (4 * v - 1 + r * v - r) =
      2 * (1 - r) ^ 2 * (v - 1) := by ring
  have hpos : 0 < 2 * (1 - r) ^ 2 * ((v : ℝ) - 1) := by positivity
  exact div_lt_div_of_pos_right (by linarith) (den_pos_of_five_le hv)

/-- For all `v ≥ 5` and `r < 1`, distinct non-adjacent rim placement strictly beats placing both
detectors on the same rim node. -/
theorem wheelTwoDetProb_same_rim_lt_nonadj {v : ℕ} (hv : 5 ≤ v) {r : ℝ} (hr1 : r < 1)
    (i₀ : Fin (v - 1)) {i₂ j₂ : Fin (v - 1)} (hne : i₂ ≠ j₂)
    (hnadj : ¬ (cycleGraph (v - 1)).Adj i₂ j₂) :
    wheelTwoDetProb v hv r (some i₀) (some i₀) <
      wheelTwoDetProb v hv r (some i₂) (some j₂) := by
  rw [wheelTwoDetProb_same_rim hv r i₀, wheelTwoDetProb_nonadj hv r hne hnadj]
  have hv5 : (5 : ℝ) ≤ v := by exact_mod_cast hv
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h5v : 0 < 5 * (v : ℝ) - 2 := by linarith
  have hdiff : 2 * (1 - r) * (5 * (v : ℝ) - 2) - (1 - r ^ 2) * (5 * v - 2) =
      (1 - r) ^ 2 * (5 * v - 2) := by ring
  have hpos : 0 < (1 - r) ^ 2 * (5 * (v : ℝ) - 2) := by positivity
  exact div_lt_div_of_pos_right (by linarith) (den_pos_of_five_le hv)

/-- For all `v ≥ 6` and `0 ≤ r < 1`, center-edge placement strictly beats distinct non-adjacent
rim placement. -/
theorem wheelTwoDetProb_nonadj_lt_center_edge_of_six_le {v : ℕ} (hv : 6 ≤ v) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {i₁ j₁ : Fin (v - 1)} (hne : i₁ ≠ j₁)
    (hnadj : ¬ (cycleGraph (v - 1)).Adj i₁ j₁) (i₂ : Fin (v - 1)) :
    wheelTwoDetProb v (by omega) r (some i₁) (some j₁) <
      wheelTwoDetProb v (by omega) r none (some i₂) := by
  have hv5 : 5 ≤ v := by omega
  rw [wheelTwoDetProb_nonadj hv5 r hne hnadj, wheelTwoDetProb_center_edge hv5 r i₂]
  have hv6 : (6 : ℝ) ≤ v := by exact_mod_cast hv
  have hpoly : 0 < (v : ℝ) ^ 2 + (r - 5) * v + (2 * r - 2) := by
    have hv0 : (0 : ℝ) < (v : ℝ) ^ 2 - 5 * v - 2 := by nlinarith
    have hrv : 0 ≤ r * ((v : ℝ) + 2) := by positivity
    linarith
  have hdiff : (1 - r) * ((v : ℝ) ^ 2 + 5 * v + r * v + 2 * r - 6) -
      2 * (1 - r) * (5 * v - 2) = (1 - r) * (v ^ 2 + (r - 5) * v + (2 * r - 2)) := by ring
  have hpos : 0 < (1 - r) * ((v : ℝ) ^ 2 + (r - 5) * v + (2 * r - 2)) :=
    mul_pos (sub_pos.mpr hr1) hpoly
  exact div_lt_div_of_pos_right (by linarith) (den_pos_of_five_le hv5)

private lemma wheelTwoDetProb_rim_lt_center_edge_of_six_le {v : ℕ} (hv : 6 ≤ v) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (a b i₂ : Fin (v - 1)) :
    wheelTwoDetProb v (by omega) r (some a) (some b) <
      wheelTwoDetProb v (by omega) r none (some i₂) := by
  have hv5 : 5 ≤ v := by omega
  by_cases hab : a = b
  · subst hab
    obtain ⟨u, w, huw, hnuw⟩ := exists_oppRimPair hv5
    exact lt_trans (wheelTwoDetProb_same_rim_lt_nonadj hv5 hr1 a huw hnuw)
      (wheelTwoDetProb_nonadj_lt_center_edge_of_six_le hv hr0 hr1 huw hnuw i₂)
  · by_cases hadj : (cycleGraph (v - 1)).Adj a b
    · obtain ⟨u, w, huw, hnuw⟩ := exists_oppRimPair hv5
      exact lt_trans (wheelTwoDetProb_adj_lt_nonadj hv5 hr1 hadj huw hnuw)
        (wheelTwoDetProb_nonadj_lt_center_edge_of_six_le hv hr0 hr1 huw hnuw i₂)
    · exact wheelTwoDetProb_nonadj_lt_center_edge_of_six_le hv hr0 hr1 hab hadj i₂

private lemma wheelTwoDetProb_five_sub_nonadj {r : ℝ} {i₁ j₁ : Fin 4} (hne : i₁ ≠ j₁)
    (hnadj : ¬ (cycleGraph 4).Adj i₁ j₁) (i₂ : Fin 4) :
    wheelTwoDetProb 5 (by omega) r none (some i₂) -
        wheelTwoDetProb 5 (by omega) r (some i₁) (some j₁) =
      (1 - r) * (7 * r - 2) / 60 := by
  rw [wheelTwoDetProb_nonadj (v := 5) (by omega) r hne hnadj,
    wheelTwoDetProb_center_edge (v := 5) (by omega) r i₂]
  norm_num; ring

/-- At `v = 5` and `r < 1`, center-edge placement strictly beats non-adjacent rim placement iff
`2 / 7 < r`. -/
theorem wheelTwoDetProb_five_nonadj_lt_center_edge_iff {r : ℝ} (hr1 : r < 1)
    {i₁ j₁ : Fin 4} (hne : i₁ ≠ j₁) (hnadj : ¬ (cycleGraph 4).Adj i₁ j₁) (i₂ : Fin 4) :
    wheelTwoDetProb 5 (by omega) r (some i₁) (some j₁) <
      wheelTwoDetProb 5 (by omega) r none (some i₂) ↔ 2 / 7 < r := by
  have hd := wheelTwoDetProb_five_sub_nonadj (r := r) hne hnadj i₂
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  constructor
  · intro h
    have h7 : 0 < 7 * r - 2 := (mul_pos_iff_of_pos_left h1r).mp (by linarith)
    linarith
  · intro h
    have hm : 0 < (1 - r) * (7 * r - 2) := mul_pos h1r (by linarith)
    linarith

/-- At `v = 5` and `r < 1`, center-edge and non-adjacent rim placements achieve equal detection
probability iff `r = 2 / 7`. -/
theorem wheelTwoDetProb_five_center_edge_eq_nonadj_iff {r : ℝ} (hr1 : r < 1)
    {i₁ j₁ : Fin 4} (hne : i₁ ≠ j₁) (hnadj : ¬ (cycleGraph 4).Adj i₁ j₁) (i₂ : Fin 4) :
    wheelTwoDetProb 5 (by omega) r none (some i₂) =
      wheelTwoDetProb 5 (by omega) r (some i₁) (some j₁) ↔ r = 2 / 7 := by
  have hd := wheelTwoDetProb_five_sub_nonadj (r := r) hne hnadj i₂
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  constructor
  · intro h
    rcases mul_eq_zero.mp (by linarith : (1 - r) * (7 * r - 2) = 0) with h0 | h7
    · exact absurd h0 h1r
    · linarith
  · intro h; subst h; linarith

/-- At `v = 5` and `r < 1`, non-adjacent rim placement strictly beats center-edge placement iff
`r < 2 / 7`. -/
theorem wheelTwoDetProb_five_center_edge_lt_nonadj_iff {r : ℝ} (hr1 : r < 1)
    {i₁ j₁ : Fin 4} (hne : i₁ ≠ j₁) (hnadj : ¬ (cycleGraph 4).Adj i₁ j₁) (i₂ : Fin 4) :
    wheelTwoDetProb 5 (by omega) r none (some i₂) <
      wheelTwoDetProb 5 (by omega) r (some i₁) (some j₁) ↔ r < 2 / 7 := by
  have hd := wheelTwoDetProb_five_sub_nonadj (r := r) hne hnadj i₂
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  constructor
  · intro h
    have hm : 0 < (1 - r) * (2 - 7 * r) := by linarith
    have h7 : 0 < 2 - 7 * r := (mul_pos_iff_of_pos_left h1r).mp hm
    linarith
  · intro h
    have hm : 0 < (1 - r) * (2 - 7 * r) := mul_pos h1r (by linarith)
    linarith

private lemma center_edge_diff_factor {v : ℕ} (hv : 5 ≤ v) (r : ℝ) :
    (1 - r) * (1 + r) * ((v : ℝ) + 2) / (3 * v) =
      (1 - r) * ((1 + r) * (v + 2) * (v - 1)) / (3 * v * (v - 1)) ∧
    (1 - r) * ((1 + r) * ((v : ℝ) + 2) * (v - 1)) -
      (1 - r) * ((v : ℝ) ^ 2 + 5 * v + r * v + 2 * r - 6) =
      (1 - r) * (r * v ^ 2 - 4 * v - 4 * r + 4) := by
  have hv5 : (5 : ℝ) ≤ v := by exact_mod_cast hv
  have hv0 : (v : ℝ) ≠ 0 := by linarith
  have hvm1 : (v : ℝ) - 1 ≠ 0 := by linarith
  exact ⟨by field_simp [hv0, hvm1], by ring⟩

/-- For all `v ≥ 5` and `r < 1`, center-center placement is at least as good as center-edge
placement iff `0 ≤ r * v ^ 2 - 4 * v - 4 * r + 4`. -/
theorem wheelTwoDetProb_center_edge_le_center_center_iff {v : ℕ} (hv : 5 ≤ v) {r : ℝ}
    (hr1 : r < 1) (i : Fin (v - 1)) :
    wheelTwoDetProb v hv r none (some i) ≤ wheelTwoDetProb v hv r none none ↔
      0 ≤ r * (v : ℝ) ^ 2 - 4 * v - 4 * r + 4 := by
  obtain ⟨hcc_eq, hdiff⟩ := center_edge_diff_factor hv r
  rw [wheelTwoDetProb_center_edge hv r i, wheelTwoDetProb_center_center hv r, hcc_eq,
    div_le_div_iff_of_pos_right (den_pos_of_five_le hv)]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  exact ⟨fun h ↦ nonneg_of_mul_nonneg_right (by linarith) h1r,
    fun h ↦ by linarith [mul_nonneg h1r.le h]⟩

/-- For all `v ≥ 5` and `r < 1`, center-center placement strictly beats center-edge placement iff
`0 < r * v ^ 2 - 4 * v - 4 * r + 4`. -/
theorem wheelTwoDetProb_center_edge_lt_center_center_iff {v : ℕ} (hv : 5 ≤ v) {r : ℝ}
    (hr1 : r < 1) (i : Fin (v - 1)) :
    wheelTwoDetProb v hv r none (some i) < wheelTwoDetProb v hv r none none ↔
      0 < r * (v : ℝ) ^ 2 - 4 * v - 4 * r + 4 := by
  obtain ⟨hcc_eq, hdiff⟩ := center_edge_diff_factor hv r
  rw [wheelTwoDetProb_center_edge hv r i, wheelTwoDetProb_center_center hv r, hcc_eq,
    div_lt_div_iff_of_pos_right (den_pos_of_five_le hv)]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  exact ⟨fun h ↦ (mul_pos_iff_of_pos_left h1r).mp (by linarith),
    fun h ↦ by linarith [mul_pos h1r h]⟩

/-- For `16 / 21 ≤ r < 1` and all `v ≥ 5`, center-center placement is at least as good as
center-edge placement. -/
theorem wheelTwoDetProb_center_edge_le_center_center_of_sixteen_div_twentyone_le {v : ℕ}
    (hv : 5 ≤ v) {r : ℝ} (hr : 16 / 21 ≤ r) (hr1 : r < 1) (i : Fin (v - 1)) :
    wheelTwoDetProb v hv r none (some i) ≤ wheelTwoDetProb v hv r none none := by
  rw [wheelTwoDetProb_center_edge_le_center_center_iff hv hr1 i]
  have hv5 : (5 : ℝ) ≤ v := by exact_mod_cast hv
  have hv2 : (0 : ℝ) < (v : ℝ) ^ 2 - 4 := by nlinarith
  have h1 : 16 / 21 * ((v : ℝ) ^ 2 - 4) - 4 * (v - 1) = 4 * (v - 5) * (4 * v - 1) / 21 := by ring
  have h2 : 0 ≤ 4 * ((v : ℝ) - 5) * (4 * v - 1) / 21 := by
    have : 0 ≤ (v : ℝ) - 5 := by linarith
    have : 0 ≤ 4 * (v : ℝ) - 1 := by linarith
    positivity
  have h3 : 16 / 21 * ((v : ℝ) ^ 2 - 4) ≤ r * ((v : ℝ) ^ 2 - 4) :=
    mul_le_mul_of_nonneg_right hr hv2.le
  linarith [show r * (v : ℝ) ^ 2 - 4 * v - 4 * r + 4 = r * ((v : ℝ) ^ 2 - 4) - 4 * (v - 1) by
    ring]

/-- Global `r ≥ 16/21` optimality: for `16 / 21 ≤ r < 1` and all `v ≥ 5`, placing both detectors
at the central node `none` maximizes detection probability over all vertex pairs
`(d₁, d₂) : WVert v × WVert v`. -/
theorem wheelTwoDetProb_global_optimal_center_center {v : ℕ} (hv : 5 ≤ v) {r : ℝ}
    (hr : 16 / 21 ≤ r) (hr1 : r < 1) (d₁ d₂ : WVert v) :
    wheelTwoDetProb v hv r d₁ d₂ ≤ wheelTwoDetProb v hv r none none := by
  have hr0 : 0 ≤ r := by linarith
  have hce := wheelTwoDetProb_center_edge_le_center_center_of_sixteen_div_twentyone_le hv hr hr1
  rcases d₁ with _ | a <;> rcases d₂ with _ | b
  · exact le_rfl
  · exact hce b
  · rw [wheelTwoDetProb_comm]; exact hce a
  · by_cases hv6 : 6 ≤ v
    · exact (lt_of_lt_of_le (wheelTwoDetProb_rim_lt_center_edge_of_six_le hv6 hr0 hr1 a b
        ⟨0, by omega⟩) (hce ⟨0, by omega⟩)).le
    · have hv_eq : v = 5 := by omega
      subst hv_eq
      have hdo : ∀ i j : Fin 4, i ≠ j → ¬ (cycleGraph 4).Adj i j →
          wheelTwoDetProb 5 (by omega) r (some i) (some j) ≤
            wheelTwoDetProb 5 (by omega) r none none := fun i j hij hnadj ↦
        (lt_of_lt_of_le ((wheelTwoDetProb_five_nonadj_lt_center_edge_iff hr1 hij hnadj 0).mpr
          (by linarith)) (hce 0)).le
      by_cases hab : a = b
      · subst hab
        obtain ⟨u, w, huw, hnuw⟩ := exists_oppRimPair (by omega : 5 ≤ 5)
        exact (wheelTwoDetProb_same_rim_lt_nonadj (v := 5) (by omega) hr1 a huw hnuw).le.trans
          (hdo u w huw hnuw)
      · by_cases hadj : (cycleGraph 4).Adj a b
        · obtain ⟨u, w, huw, hnuw⟩ := exists_oppRimPair (by omega : 5 ≤ 5)
          exact (wheelTwoDetProb_adj_lt_nonadj (v := 5) (by omega) hr1 hadj huw hnuw).le.trans
            (hdo u w huw hnuw)
        · exact hdo a b hab hadj

/-- Asymptotic optimality for `0 < r < 1`: for sufficiently large `v`, placing both detectors at
`none` strictly outperforms every other detector pair `(d₁, d₂) ≠ (none, none)`. -/
theorem eventually_center_center_strict_optimal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ᶠ v : ℕ in atTop, ∀ (hv : 5 ≤ v) (d₁ d₂ : WVert v),
      (d₁, d₂) ≠ (none, none) →
      wheelTwoDetProb v hv r d₁ d₂ < wheelTwoDetProb v hv r none none := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / r)
  filter_upwards [eventually_ge_atTop (max 6 N)] with v hv
  have hv6 : 6 ≤ v := le_of_max_le_left hv
  have hvR : 4 / r < (v : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_of_max_le_right hv)
  have hrv : 4 < r * (v : ℝ) := by linarith [(div_lt_iff₀ hr0).mp hvR]
  have hquad : 0 < r * (v : ℝ) ^ 2 - 4 * v - 4 * r + 4 := by
    have hv5 : (5 : ℝ) ≤ v := by exact_mod_cast (by omega : 5 ≤ v)
    nlinarith
  intro hv5 d₁ d₂ hne
  have hce := fun i ↦ (wheelTwoDetProb_center_edge_lt_center_center_iff hv5 hr1 i).mpr hquad
  rcases d₁ with _ | a <;> rcases d₂ with _ | b
  · exact absurd rfl hne
  · exact hce b
  · rw [wheelTwoDetProb_comm]; exact hce a
  · exact lt_trans (wheelTwoDetProb_rim_lt_center_edge_of_six_le hv6 hr0.le hr1 a b ⟨0, by omega⟩)
      (hce ⟨0, by omega⟩)

/-- At `r = 0` and for every `v ≥ 5`, center-edge placement strictly beats center-center
placement (`(v + 2) / (3 * v) < (v + 6) / (3 * v)`). -/
theorem wheelTwoDetProb_center_center_lt_center_edge_of_r_zero {v : ℕ} (hv : 5 ≤ v)
    (i : Fin (v - 1)) :
    wheelTwoDetProb v hv 0 none none < wheelTwoDetProb v hv 0 none (some i) := by
  rw [wheelTwoDetProb_center_center_zero hv, wheelTwoDetProb_center_edge_zero hv i]
  have hvpos : (0 : ℝ) < 3 * v := by
    have : (5 : ℝ) ≤ v := by exact_mod_cast hv
    positivity
  exact div_lt_div_of_pos_right (by linarith) hvpos

/-- At `r = 0` and for all `v ≥ 6`, center-edge placement maximizes detection probability over
all placements `(d₁, d₂) : WVert v × WVert v`. -/
theorem wheelTwoDetProb_center_edge_global_optimal_of_r_zero {v : ℕ} (hv : 6 ≤ v)
    (i : Fin (v - 1)) (d₁ d₂ : WVert v) :
    wheelTwoDetProb v (by omega) 0 d₁ d₂ ≤ wheelTwoDetProb v (by omega) 0 none (some i) := by
  have hv5 : 5 ≤ v := by omega
  rcases d₁ with _ | a <;> rcases d₂ with _ | b
  · exact (wheelTwoDetProb_center_center_lt_center_edge_of_r_zero hv5 i).le
  · rw [wheelTwoDetProb_center_edge hv5 0 b, wheelTwoDetProb_center_edge hv5 0 i]
  · rw [wheelTwoDetProb_edge_center hv5 0 a, wheelTwoDetProb_center_edge hv5 0 i]
  · exact (wheelTwoDetProb_rim_lt_center_edge_of_six_le hv le_rfl zero_lt_one a b i).le

/-- Asymptotic optimality characterization for completely reliable detectors (`r = 0`): for
sufficiently large `v` (all `v ≥ 6`), every optimal two-detector placement puts at least one
detector at the central node `none`. -/
theorem eventually_center_optimal_of_r_zero :
    ∀ᶠ v : ℕ in atTop, ∀ (hv : 5 ≤ v) (d₁ d₂ : WVert v),
      (∀ d₁' d₂', wheelTwoDetProb v hv 0 d₁' d₂' ≤ wheelTwoDetProb v hv 0 d₁ d₂) →
      d₁ = none ∨ d₂ = none := by
  filter_upwards [eventually_ge_atTop 6] with v hv hv5 d₁ d₂ hopt
  by_contra hnone
  push Not at hnone
  rcases d₁ with _ | a
  · exact hnone.1 rfl
  · rcases d₂ with _ | b
    · exact hnone.2 rfl
    · exact absurd (hopt none (some ⟨0, by omega⟩))
        (not_le.mpr (wheelTwoDetProb_rim_lt_center_edge_of_six_le hv le_rfl zero_lt_one a b _))

/-- At `v = 5` and `r = 0`, center-edge placement is strictly worse than non-adjacent rim
placement (`22 / 30 < 23 / 30`), showing that `v ≥ 6` is tight for `r = 0` global optimality. -/
theorem wheelTwoDetProb_five_r_zero_center_edge_lt_nonadj :
    wheelTwoDetProb 5 (by omega) 0 none (some 0) <
      wheelTwoDetProb 5 (by omega) 0 (some 0) (some ⟨2, by omega⟩) :=
  (wheelTwoDetProb_five_center_edge_lt_nonadj_iff zero_lt_one (by simp [Fin.ext_iff])
    (not_cycleGraph_adj_zero_two (v := 5) (by omega)) 0).mpr (by norm_num)

/-- Threshold node count `v_min(r) = 2 / r + 2 * √(1 - 1 / r + 1 / r ^ 2)` above which
center-center placement beats center-edge placement (`0 < r < 1`). -/
def vMin (r : ℝ) : ℝ := 2 / r + 2 * Real.sqrt (1 - 1 / r + 1 / r ^ 2)

/-- Definitional unfolding of `vMin`. -/
theorem vMin_def (r : ℝ) :
    vMin r = 2 / r + 2 * Real.sqrt (1 - 1 / r + 1 / r ^ 2) := rfl

private lemma poly_disc_pos {r : ℝ} (hr : r ≠ 0) : 0 < 1 - 1 / r + 1 / r ^ 2 := by
  have h : 1 - 1 / r + 1 / r ^ 2 = (1 - 1 / (2 * r)) ^ 2 + 3 / (4 * r ^ 2) := by
    field_simp [hr]; ring
  rw [h]
  positivity

/-- Positivity of `vMin r` for `0 < r`. -/
theorem vMin_pos {r : ℝ} (hr : 0 < r) : 0 < vMin r := by
  rw [vMin_def]
  have h1 : 0 < 2 / r := by positivity
  have h2 : 0 ≤ 2 * Real.sqrt (1 - 1 / r + 1 / r ^ 2) := by positivity
  linarith

/-- For `0 < r < 1` and `1 ≤ v`, the quadratic sign condition `0 ≤ r * v ^ 2 - 4 * v - 4 * r + 4`
is equivalent to `vMin r ≤ v`. -/
theorem quad_nonneg_iff_vMin_le {r v : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hv1 : 1 ≤ v) :
    0 ≤ r * v ^ 2 - 4 * v - 4 * r + 4 ↔ vMin r ≤ v := by
  let s : ℝ := Real.sqrt (1 - 1 / r + 1 / r ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (poly_disc_pos hr0.ne')
  have hs_sq : s ^ 2 = 1 - 1 / r + 1 / r ^ 2 :=
    Real.sq_sqrt (poly_disc_pos hr0.ne').le
  let vMinus : ℝ := 2 / r - 2 * s
  have hv_fac : r * v ^ 2 - 4 * v - 4 * r + 4 = (r * (v - vMinus)) * (v - vMin r) := by
    have hsum : vMinus + vMin r = 4 / r := by dsimp [vMinus, vMin, s]; ring
    have hprod : vMinus * vMin r = 4 / r - 4 := by
      dsimp [vMinus, vMin, s]
      calc
        (2 / r - 2 * s) * (2 / r + 2 * s) = 4 / r ^ 2 - 4 * s ^ 2 := by ring
        _ = 4 / r ^ 2 - 4 * (1 - 1 / r + 1 / r ^ 2) := by rw [hs_sq]
        _ = 4 / r - 4 := by field_simp [hr0.ne']; ring
    calc
      r * v ^ 2 - 4 * v - 4 * r + 4 = r * (v ^ 2 - (4 / r) * v + (4 / r - 4)) := by
        field_simp [hr0.ne']; ring
      _ = r * (v ^ 2 - (vMinus + vMin r) * v + vMinus * vMin r) := by rw [hsum, hprod]
      _ = (r * (v - vMinus)) * (v - vMin r) := by ring
  have hvMinus_lt_one : vMinus < 1 := by
    have h2r : 2 / r = 2 * (1 / r) := by ring
    have h1r : 1 < 1 / r := one_lt_one_div hr0 hr1
    have h2r1 : 0 < 2 / r - 1 := by linarith
    have hsq_lt : (2 / r - 1) ^ 2 < (2 * s) ^ 2 := by
      calc
        (2 / r - 1) ^ 2 = 4 / r ^ 2 - 4 / r + 1 := by ring
        _ < 4 / r ^ 2 - 4 / r + 4 := by linarith
        _ = (2 * s) ^ 2 := by rw [mul_pow, hs_sq]; ring
    have hlt : 2 / r - 1 < 2 * s := (sq_lt_sq₀ h2r1.le (by linarith)).mp hsq_lt
    dsimp [vMinus]
    linarith
  have hpos_left : 0 < r * (v - vMinus) := mul_pos hr0 (by linarith)
  rw [hv_fac]
  exact ⟨fun h ↦ by linarith [nonneg_of_mul_nonneg_right h hpos_left],
    fun h ↦ mul_nonneg hpos_left.le (sub_nonneg.mpr h)⟩

/-- Threshold characterization of center-center dominance via `vMin` and `Nat.ceil (vMin r)`. -/
theorem wheelTwoDetProb_center_edge_le_center_center_iff_vMin {v : ℕ} (hv : 5 ≤ v) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (i : Fin (v - 1)) :
    wheelTwoDetProb v hv r none (some i) ≤ wheelTwoDetProb v hv r none none ↔
      Nat.ceil (vMin r) ≤ v := by
  rw [wheelTwoDetProb_center_edge_le_center_center_iff hv hr1 i,
    quad_nonneg_iff_vMin_le hr0 hr1 (by exact_mod_cast (by omega : 1 ≤ v)), Nat.ceil_le]

/-- `vMin` is strictly decreasing on `(0, 1)`. -/
theorem vMin_strictAntiOn : StrictAntiOn vMin (Set.Ioo 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁0 : 0 < r₁ := hr₁.1; have hr₂0 : 0 < r₂ := hr₂.1
  have hu₂ : 1 < 1 / r₂ := one_lt_one_div hr₂0 hr₂.2
  have hu : 1 / r₂ < 1 / r₁ := one_div_lt_one_div_of_lt hr₁0 hlt
  have hpoly : 1 - 1 / r₂ + 1 / r₂ ^ 2 < 1 - 1 / r₁ + 1 / r₁ ^ 2 := by
    have hpos : 0 < (1 / r₁ - 1 / r₂) * (1 / r₁ + 1 / r₂ - 1) := mul_pos (by linarith) (by linarith)
    linarith [show (1 - 1 / r₁ + 1 / r₁ ^ 2) - (1 - 1 / r₂ + 1 / r₂ ^ 2) =
      (1 / r₁ - 1 / r₂) * (1 / r₁ + 1 / r₂ - 1) by ring]
  have hsqrt := Real.sqrt_lt_sqrt (poly_disc_pos hr₂0.ne').le hpoly
  have hinv : 2 / r₂ < 2 / r₁ := by
    have : 2 / r₁ = 2 * (1 / r₁) := by ring
    have : 2 / r₂ = 2 * (1 / r₂) := by ring
    linarith
  dsimp [vMin]; linarith

/-- Exact threshold root at `r = 16 / 21`: `vMin (16 / 21) = 5`. -/
theorem vMin_sixteen_div_twentyone : vMin (16 / 21) = 5 := by
  rw [vMin_def, show (1 - 1 / (16 / 21 : ℝ) + 1 / (16 / 21 : ℝ) ^ 2) = (19 / 16 : ℝ) ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Exact ceiling at `r = 16 / 21`: `Nat.ceil (vMin (16 / 21)) = 5`. -/
theorem natCeil_vMin_sixteen_div_twentyone : Nat.ceil (vMin (16 / 21)) = 5 := by
  rw [vMin_sixteen_div_twentyone]; norm_num

private lemma natCeil_vMin_one_div_nat {k : ℕ} (hk : 2 ≤ k) :
    Nat.ceil (vMin (1 / (k : ℝ))) = 4 * k := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  rw [Nat.ceil_eq_iff (by omega), vMin_def,
    show 1 - 1 / (1 / (k : ℝ)) + 1 / (1 / (k : ℝ)) ^ 2 = (k : ℝ) ^ 2 - k + 1 by
      field_simp [hk0]; ring,
    show 2 / (1 / (k : ℝ)) = 2 * k by field_simp [hk0]]
  have hlo : (k : ℝ) - 1 / 2 < Real.sqrt ((k : ℝ) ^ 2 - k + 1) :=
    (Real.lt_sqrt (by linarith)).mpr (by nlinarith)
  have hhi : Real.sqrt ((k : ℝ) ^ 2 - k + 1) < k :=
    (Real.sqrt_lt' (by linarith)).mpr (by linarith)
  rw [show ((4 * k - 1 : ℕ) : ℝ) = 4 * (k : ℝ) - 1 by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one],
    Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨by linarith, by linarith⟩

/-- Exact ceiling threshold at `r = 1 / 100`: `Nat.ceil (vMin (1 / 100)) = 400`. -/
theorem natCeil_vMin_one_div_hundred : Nat.ceil (vMin (1 / 100)) = 400 := by
  simpa using natCeil_vMin_one_div_nat (k := 100) (by omega)

/-- Exact ceiling threshold at `r = 1 / 20`: `Nat.ceil (vMin (1 / 20)) = 80`. -/
theorem natCeil_vMin_one_div_twenty : Nat.ceil (vMin (1 / 20)) = 80 := by
  simpa using natCeil_vMin_one_div_nat (k := 20) (by omega)

/-- Exact ceiling threshold at `r = 1 / 10`: `Nat.ceil (vMin (1 / 10)) = 40`. -/
theorem natCeil_vMin_one_div_ten : Nat.ceil (vMin (1 / 10)) = 40 := by
  simpa using natCeil_vMin_one_div_nat (k := 10) (by omega)

/-- Concrete intended-domain witness at `v = 5` and `r = 1 / 5 < 2 / 7`:
exact rational values for `A_cc < A_adj < A_ce < A_do`. -/
theorem wheelTwoDetProb_five_one_fifth_witness :
    wheelTwoDetProb 5 (by omega) (1 / 5) none none = 168 / 375 ∧
      wheelTwoDetProb 5 (by omega) (1 / 5) (some 0) (some 1) = 198 / 375 ∧
      wheelTwoDetProb 5 (by omega) (1 / 5) none (some 0) = 227 / 375 ∧
      wheelTwoDetProb 5 (by omega) (1 / 5) (some 0) (some ⟨2, by omega⟩) = 230 / 375 ∧
      wheelTwoDetProb 5 (by omega) (1 / 5) none (some 0) <
        wheelTwoDetProb 5 (by omega) (1 / 5) (some 0) (some ⟨2, by omega⟩) := by
  have hce : wheelTwoDetProb 5 (by omega) (1 / 5) none (some 0) = 227 / 375 := by
    rw [wheelTwoDetProb_center_edge]; norm_num
  have hdo : wheelTwoDetProb 5 (by omega) (1 / 5) (some 0) (some ⟨2, by omega⟩) = 230 / 375 := by
    rw [wheelTwoDetProb_nonadj (v := 5) (by omega) _ (i := 0) (j := ⟨2, by omega⟩)
      (by simp [Fin.ext_iff]) (by simpa using not_cycleGraph_adj_zero_two (v := 5) (by omega))]
    norm_num
  refine ⟨by rw [wheelTwoDetProb_center_center]; norm_num,
    by rw [wheelTwoDetProb_adj (v := 5) (by omega) _ (i := 0) (j := 1)
      (by simpa using cycleGraph_adj_zero_one (v := 5) (by omega))]; norm_num,
    hce, hdo, by linarith⟩

/-- Concrete intended-domain witness at `v = 5` and `r = 4 / 5 ≥ 16 / 21`:
center-center placement achieves `21 / 125` and globally maximizes detection probability. -/
theorem wheelTwoDetProb_five_four_fifths_witness :
    wheelTwoDetProb 5 (by omega) (4 / 5) (some 0) (some ⟨2, by omega⟩) = 115 / 750 ∧
      wheelTwoDetProb 5 (by omega) (4 / 5) none (some 0) = 124 / 750 ∧
      wheelTwoDetProb 5 (by omega) (4 / 5) none none = 126 / 750 ∧
      (∀ d₁ d₂ : WVert 5,
        wheelTwoDetProb 5 (by omega) (4 / 5) d₁ d₂ ≤
          wheelTwoDetProb 5 (by omega) (4 / 5) none none) := by
  refine ⟨?_, by rw [wheelTwoDetProb_center_edge]; norm_num,
    by rw [wheelTwoDetProb_center_center]; norm_num,
    wheelTwoDetProb_global_optimal_center_center (by omega) (by norm_num) (by norm_num)⟩
  rw [wheelTwoDetProb_nonadj (v := 5) (by omega) _ (i := 0) (j := ⟨2, by omega⟩)
    (by simp [Fin.ext_iff]) (by simpa using not_cycleGraph_adj_zero_two (v := 5) (by omega))]
  norm_num

/-- Concrete intended-domain witness at `v = 6` and `r = 1 / 10`:
exact rational values showing `A_cc (11/25) < A_do (14/25) < A_ce (76/125)`. -/
theorem wheelTwoDetProb_six_one_tenth_witness :
    wheelTwoDetProb 6 (by omega) (1 / 10) none none = 11 / 25 ∧
      wheelTwoDetProb 6 (by omega) (1 / 10) (some 0) (some ⟨2, by omega⟩) = 14 / 25 ∧
      wheelTwoDetProb 6 (by omega) (1 / 10) none (some 0) = 76 / 125 ∧
      wheelTwoDetProb 6 (by omega) (1 / 10) none none <
        wheelTwoDetProb 6 (by omega) (1 / 10) none (some 0) ∧
      wheelTwoDetProb 6 (by omega) (1 / 10) (some 0) (some ⟨2, by omega⟩) <
        wheelTwoDetProb 6 (by omega) (1 / 10) none (some 0) := by
  have hcc : wheelTwoDetProb 6 (by omega) (1 / 10) none none = 11 / 25 := by
    rw [wheelTwoDetProb_center_center]; norm_num
  have hdo : wheelTwoDetProb 6 (by omega) (1 / 10) (some 0) (some ⟨2, by omega⟩) = 14 / 25 := by
    rw [wheelTwoDetProb_nonadj (v := 6) (by omega) _ (i := 0) (j := ⟨2, by omega⟩)
      (by simp [Fin.ext_iff]) (by simpa using not_cycleGraph_adj_zero_two (v := 6) (by omega))]
    norm_num
  have hce : wheelTwoDetProb 6 (by omega) (1 / 10) none (some 0) = 76 / 125 := by
    rw [wheelTwoDetProb_center_edge]; norm_num
  exact ⟨hcc, hdo, hce, by linarith, by linarith⟩

end Comparisons

end Papers.arxiv_2106_07788

end

end

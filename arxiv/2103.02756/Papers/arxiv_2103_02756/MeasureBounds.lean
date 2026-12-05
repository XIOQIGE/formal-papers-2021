module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Probability of Consensus of
   Hegselmann-Krause Dynamics", arXiv:2103.02756, https://arxiv.org/abs/2103.02756. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2103_02756.Consensus

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Measure-Theoretic Preliminaries and Consensus Probability Bounds

Formalizes the measure-theoretic lemmas (`pL6`–`pL9`) and the general-dimension consensus
probability lower bounds (`pT1`, `pCo1`) from Hsin-Lun Li, "Probability of Consensus of
Hegselmann-Krause Dynamics" (`arXiv:2103.02756`).

## Main declarations

- `Papers.arxiv_2103_02756.setLIntegral_pos_of_pos`,
  `Papers.arxiv_2103_02756.setIntegral_pos_of_pos` (`pL6`): strict positivity of Lebesgue and
  Bochner integrals of strictly positive functions on sets of positive measure.
- `Papers.arxiv_2103_02756.convex_iInter_of_convex`,
  `Papers.arxiv_2103_02756.convex_inter_of_convex`,
  `Papers.arxiv_2103_02756.convex_closure_of_convex` (`pL7`): convexity under arbitrary
  intersections and closures.
- `Papers.arxiv_2103_02756.volume_frontier_eq_zero_of_convex`,
  `Papers.arxiv_2103_02756.nullMeasurableSet_of_convex` (`pL8`): null frontier and Lebesgue
  measurability of convex sets in `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2103_02756.volume_inter_ball_pos_of_convex` (`pL9`): positive measure of
  intersections of convex sets of positive volume with balls centered in their closure.
- `Papers.arxiv_2103_02756.prob_consensus_ge_connected_of_le_four`,
  `Papers.arxiv_2103_02756.probReal_consensus_ge_connected_of_le_four`,
  `Papers.arxiv_2103_02756.prob_consensus_ge_integral_pos` (`pT1`): consensus probability lower
  bounds for `n ≤ 4` and general `n ≥ 1`.
- `Papers.arxiv_2103_02756.uniformBoxMeasure_eq_volume_restrict`,
  `Papers.arxiv_2103_02756.prob_consensus_uniformBox_ge` (`pCo1`): explicit lower bound for
  i.i.d. uniform opinions on `[0, 1]^d`.

## Source correspondence

- `main.tex`, Section 2 (`pT1`, `pCo1`, L72–86) and Section 3
  (`pL6`–`pL9`, L229–293).

## Formalization notes

None in `pL6`–`pL9`, `pT1`, or `pCo1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal

namespace Papers.arxiv_2103_02756

section MeasurePreliminaries

/-- Lemma `pL6` (`ENNReal` form): if `g` is measurable and strictly positive on `A` with
`0 < μ A`, then `0 < ∫⁻ x in A, g x ∂μ`. -/
theorem setLIntegral_pos_of_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : Set α} (hA_pos : 0 < μ A) {g : α → ℝ≥0∞} (hg_meas : Measurable g)
    (hg_pos : ∀ x ∈ A, 0 < g x) : 0 < ∫⁻ x in A, g x ∂μ := by
  rw [setLIntegral_pos_iff hg_meas]
  have hsub : A ⊆ Function.support g ∩ A := fun x hx ↦ ⟨(hg_pos x hx).ne', hx⟩
  exact lt_of_lt_of_le hA_pos (measure_mono hsub)

/-- Lemma `pL6` (Bochner form): if `A` is null-measurable with `0 < μ A` and `g` is integrable on
`A` with `0 < g x` on `A`, then `0 < ∫ x in A, g x ∂μ`. -/
theorem setIntegral_pos_of_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : Set α} (hA_meas : NullMeasurableSet A μ) (hA_pos : 0 < μ A)
    {g : α → ℝ} (hgi : IntegrableOn g A μ) (hg_pos : ∀ x ∈ A, 0 < g x) :
    0 < ∫ x in A, g x ∂μ := by
  have hnn : 0 ≤ᵐ[μ.restrict A] g := by
    filter_upwards [ae_restrict_mem₀ hA_meas] with x hx
    exact (hg_pos x hx).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hgi]
  have hsub : A ⊆ Function.support g ∩ A := fun x hx ↦ ⟨(hg_pos x hx).ne', hx⟩
  exact lt_of_lt_of_le hA_pos (measure_mono hsub)

/-- Arbitrary intersections of convex sets are convex (`pL7`). -/
theorem convex_iInter_of_convex {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {ι : Sort*} {s : ι → Set E} (hs : ∀ i, Convex ℝ (s i)) :
    Convex ℝ (⋂ i, s i) :=
  convex_iInter hs

/-- Pairwise intersections of convex sets are convex (`pL7`). -/
theorem convex_inter_of_convex {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {s t : Set E} (hs : Convex ℝ s) (ht : Convex ℝ t) :
    Convex ℝ (s ∩ t) :=
  hs.inter ht

/-- The closure of a convex set in a real topological vector space is convex (`pL7`). -/
theorem convex_closure_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] {s : Set E} (hs : Convex ℝ s) :
    Convex ℝ (closure s) :=
  hs.closure

/-- The frontier of any convex set in `EuclideanSpace ℝ (Fin d)` has Lebesgue measure zero
(`pL8` claim). -/
theorem volume_frontier_eq_zero_of_convex {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : Convex ℝ V) : volume (frontier V) = 0 :=
  hV.addHaar_frontier volume

/-- Every convex set in `EuclideanSpace ℝ (Fin d)` is Lebesgue measurable (`pL8`). -/
theorem nullMeasurableSet_of_convex {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : Convex ℝ V) : NullMeasurableSet V volume :=
  hV.nullMeasurableSet volume

/-- If `V` is convex with positive Lebesgue measure, then `V ∩ Metric.ball x r` has positive
Lebesgue measure for every `x ∈ closure V` and `r > 0` (`pL9`). -/
theorem volume_inter_ball_pos_of_convex {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : Convex ℝ V) (hV_pos : 0 < volume V) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure V) {r : ℝ} (hr : 0 < r) :
    0 < volume (V ∩ Metric.ball x r) := by
  have hint_pos : 0 < volume (interior V) := by
    have hsub : V ⊆ interior V ∪ frontier V := fun w hw ↦
      by_cases (fun h : w ∈ interior V ↦ Or.inl h) (fun h ↦ Or.inr ⟨subset_closure hw, h⟩)
    have hle : volume V ≤ volume (interior V) + volume (frontier V) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [volume_frontier_eq_zero_of_convex hV, add_zero] at hle
    exact lt_of_lt_of_le hV_pos hle
  have hint_ne : (interior V).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hint_pos
    exact lt_irrefl 0 hint_pos
  obtain ⟨y, hy⟩ := hint_ne
  let b : ℝ := min (1 / 2) (r / (2 * (dist y x + 1)))
  have hb_pos : 0 < b := lt_min (by positivity) (by positivity)
  have hb_le : b ≤ 1 / 2 := min_le_left _ _
  let z : EuclideanSpace ℝ (Fin d) := x + b • (y - x)
  have hz_int : z ∈ interior V :=
    hV.add_smul_sub_mem_interior' hx hy ⟨hb_pos, by linarith⟩
  have hz_ball : z ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : z - x = b • (y - x) := by dsimp [z]; exact add_sub_cancel_left x _
    rw [hdiff, norm_smul, Real.norm_of_nonneg hb_pos.le, ← dist_eq_norm]
    have hb_div : b ≤ r / (2 * (dist y x + 1)) := min_le_right _ _
    have hpos_den : 0 < dist y x + 1 := by positivity
    calc b * dist y x ≤ (r / (2 * (dist y x + 1))) * dist y x :=
          mul_le_mul_of_nonneg_right hb_div dist_nonneg
      _ < (r / (2 * (dist y x + 1))) * (dist y x + 1) := by
          gcongr; linarith
      _ = r / 2 := by field_simp
      _ < r := by linarith
  have hopen : IsOpen (interior V ∩ Metric.ball x r) := isOpen_interior.inter Metric.isOpen_ball
  have hpos_open : 0 < volume (interior V ∩ Metric.ball x r) :=
    hopen.measure_pos volume ⟨z, hz_int, hz_ball⟩
  exact lt_of_lt_of_le hpos_open
    (measure_mono (Set.inter_subset_inter_left (Metric.ball x r) interior_subset))

end MeasurePreliminaries

section ConsensusLowerBounds

/-- For `n ≤ 4`, initial graph connectivity implies consensus in probability (`pT1`, part 1). -/
theorem prob_consensus_ge_connected_of_le_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n : ℕ} (hn : n ≤ 4) {ε : ℝ} {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} :
    P {ω | (hkGraph ε (fun i ↦ X₀ i ω)).Connected} ≤ P (consensusEvent ε X₀) := by
  refine measure_mono fun ω hω ↦ ?_
  rw [mem_consensusEvent_iff]
  exact isConsensus_of_connected_le_four hn hω

/-- Real-valued probability version of `prob_consensus_ge_connected_of_le_four`. -/
theorem probReal_consensus_ge_connected_of_le_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n : ℕ} (hn : n ≤ 4) {ε : ℝ}
    {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} :
    P.real {ω | (hkGraph ε (fun i ↦ X₀ i ω)).Connected} ≤ P.real (consensusEvent ε X₀) :=
  measureReal_mono (fun ω hω ↦ (mem_consensusEvent_iff ε X₀ ω).mpr
    (isConsensus_of_connected_le_four hn hω)) (measure_ne_top P _)

/-- Ball confinement around agent `0` of radius `ε / 2` implies `ε`-triviality in probability. -/
theorem probReal_ball_le_isEpsTrivial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} :
    P.real {ω | ∀ i, X₀ i ω ∈ Metric.ball (X₀ ⟨0, hn⟩ ω) (ε / 2)} ≤
      P.real {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω)} := by
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  change ∀ i, X₀ i ω ∈ Metric.ball (X₀ ⟨0, hn⟩ ω) (ε / 2) at hω
  change IsEpsTrivial ε (fun i ↦ X₀ i ω)
  rw [isEpsTrivial_iff]
  intro i j
  have hi : dist (X₀ i ω) (X₀ ⟨0, hn⟩ ω) < ε / 2 := Metric.mem_ball.mp (hω i)
  have hj : dist (X₀ ⟨0, hn⟩ ω) (X₀ j ω) < ε / 2 := by
    rw [dist_comm]; exact Metric.mem_ball.mp (hω j)
  linarith [dist_triangle (X₀ i ω) (X₀ ⟨0, hn⟩ ω) (X₀ j ω)]

/-- Initial `ε`-triviality implies consensus in probability (`0 ≤ ε`). -/
theorem probReal_isEpsTrivial_le_consensus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} :
    P.real {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω)} ≤ P.real (consensusEvent ε X₀) := by
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  rw [mem_consensusEvent_iff]
  exact isConsensus_of_isEpsTrivial hε hω

private theorem integrable_of_withDensity_isProbability {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E] {μ₀ : Measure E}
    {f : E → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {X : Ω → E} (h_law : HasLaw X (μ₀.withDensity (fun x ↦ ENNReal.ofReal (f x))) P) :
    IsProbabilityMeasure (μ₀.withDensity (fun x ↦ ENNReal.ofReal (f x))) ∧ Integrable f μ₀ := by
  let μ : Measure E := μ₀.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    rw [← h_law.map_eq, Measure.map_apply_of_aemeasurable h_law.aemeasurable MeasurableSet.univ]
    simp
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂μ₀ = 1 := by
    have huniv : μ Set.univ = 1 := hμ_prob.measure_univ
    simpa [μ, withDensity_apply _ MeasurableSet.univ] using huniv
  have hf_int : Integrable f μ₀ := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have hnorm : (fun x ↦ ‖f x‖ₑ) = fun x ↦ ENNReal.ofReal (f x) := by
      funext x
      exact Real.eNorm_of_nonneg (hf_nonneg x)
    rw [HasFiniteIntegral, hnorm, hlint]
    exact ENNReal.one_lt_top
  exact ⟨hμ_prob, hf_int⟩

private theorem measurable_setIntegral_ball {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (r : ℝ) :
    Measurable (fun x₁ : EuclideanSpace ℝ (Fin d) ↦ ∫ x in Metric.ball x₁ r, f x) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ν : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hnorm : (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ ‖f x‖ₑ := by
      funext x
      exact (Real.eNorm_of_nonneg (hf_nonneg x)).symm
    rw [hnorm]
    exact hf_int.2
  have hν_meas : Measurable (fun x₁ : E ↦ ν (Metric.ball x₁ r)) := by
    have hdiag : MeasurableSet {p : E × E | dist p.2 p.1 < r} :=
      measurableSet_lt (Measurable.dist measurable_snd measurable_fst) measurable_const
    have hset : (fun x₁ : E ↦ ν (Metric.ball x₁ r)) =
        fun x₁ ↦ ν (Prod.mk x₁ ⁻¹' {p : E × E | dist p.2 p.1 < r}) := by
      funext x₁; congr 1
    rw [hset]
    exact measurable_measure_prodMk_left hdiag
  have heq : (fun x₁ : E ↦ ∫ x in Metric.ball x₁ r, f x) =
      fun x₁ ↦ (ν (Metric.ball x₁ r)).toReal := by
    funext x₁
    have hν_ball : ν (Metric.ball x₁ r) = ENNReal.ofReal (∫ x in Metric.ball x₁ r, f x) := by
      rw [withDensity_apply _ measurableSet_ball,
        ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (Eventually.of_forall hf_nonneg)]
    rw [hν_ball, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hf_nonneg _)]
  rw [heq]
  exact hν_meas.ennreal_toReal

private theorem integrable_ball_density_mul {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (r : ℝ) :
    Integrable (fun x₁ : EuclideanSpace ℝ (Fin d) ↦
      f x₁ * (∫ x in Metric.ball x₁ r, f x) ^ k) volume := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x₁ ↦ f x₁ * (∫ x in Metric.ball x₁ r, f x) ^ k
  have hg_meas : Measurable g :=
    hf_meas.mul ((measurable_setIntegral_ball hf_nonneg hf_int r).pow_const k)
  let C : ℝ := ∫ x, f x
  refine (hf_int.mul_const (C ^ k)).mono' hg_meas.aestronglyMeasurable
    (Eventually.of_forall fun x₁ ↦ ?_)
  have hint_nn : 0 ≤ ∫ x in Metric.ball x₁ r, f x := integral_nonneg fun _ ↦ hf_nonneg _
  have hint_le : ∫ x in Metric.ball x₁ r, f x ≤ C :=
    setIntegral_le_integral hf_int (Eventually.of_forall hf_nonneg)
  have hg_nn : 0 ≤ g x₁ := mul_nonneg (hf_nonneg x₁) (pow_nonneg hint_nn _)
  rw [Real.norm_of_nonneg hg_nn]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hint_nn hint_le k) (hf_nonneg x₁)

/-- Integral representation of `P(∀ i, X₀ i ∈ B(X₀ 0, ε / 2))` for i.i.d. opinions with density
`f` on `EuclideanSpace ℝ (Fin d)`. -/
theorem probReal_ball_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) P) :
    P.real {ω | ∀ i, X₀ i ω ∈ Metric.ball (X₀ ⟨0, hn⟩ ω) (ε / 2)} =
      ∫ x₁, f x₁ * (∫ x in Metric.ball x₁ (ε / 2), f x) ^ (n - 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  obtain ⟨hμ_prob, hf_int⟩ :=
    integrable_of_withDensity_isProbability hf_meas hf_nonneg (h_law ⟨0, hn⟩)
  have := hμ_prob
  have hμ_ball : ∀ x₁ : E, μ (Metric.ball x₁ (ε / 2)) =
      ENNReal.ofReal (∫ x in Metric.ball x₁ (ε / 2), f x) := by
    intro x₁
    rw [withDensity_apply _ measurableSet_ball,
      ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (Eventually.of_forall hf_nonneg)]
  have hball_meas : Measurable (fun x₁ : E ↦ μ (Metric.ball x₁ (ε / 2))) := by
    have hdiag : MeasurableSet {p : E × E | dist p.2 p.1 < ε / 2} :=
      measurableSet_lt (Measurable.dist measurable_snd measurable_fst) measurable_const
    have hset : (fun x₁ : E ↦ μ (Metric.ball x₁ (ε / 2))) =
        fun x₁ ↦ μ (Prod.mk x₁ ⁻¹' {p : E × E | dist p.2 p.1 < ε / 2}) := by
      funext x₁; congr 1
    rw [hset]
    exact measurable_measure_prodMk_left hdiag
  rcases n with _ | k
  · omega
  · have hpi_law : HasLaw (fun ω i ↦ X₀ i ω) (Measure.pi fun _ : Fin (k + 1) ↦ μ) P :=
      h_indep.hasLaw_pi h_law
    let S_pi : Set (Fin (k + 1) → E) := {x | ∀ i, x i ∈ Metric.ball (x 0) (ε / 2)}
    have hS_pi_meas : MeasurableSet S_pi := by
      have heq : S_pi = ⋂ i : Fin (k + 1), {x : Fin (k + 1) → E | dist (x i) (x 0) < ε / 2} := by
        ext x; simp [S_pi, Metric.mem_ball]
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ measurableSet_lt
        (Measurable.dist (measurable_pi_apply i) (measurable_pi_apply 0)) measurable_const
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ E) 0
    let S_prod : Set (E × (Fin k → E)) := {p | ∀ j : Fin k, p.2 j ∈ Metric.ball p.1 (ε / 2)}
    have hS_prod_meas : MeasurableSet S_prod := by
      have heq : S_prod = ⋂ j : Fin k,
          {p : E × (Fin k → E) | dist (p.2 j) p.1 < ε / 2} := by
        ext p; simp [S_prod, Metric.mem_ball]
      rw [heq]
      refine MeasurableSet.iInter fun j ↦ measurableSet_lt
        (Measurable.dist ((measurable_pi_apply j).comp measurable_snd) measurable_fst)
        measurable_const
    have hpre : S_pi = e ⁻¹' S_prod := by
      ext x
      simp only [S_pi, S_prod, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [Fin.forall_fin_succ]
      have h0 : x 0 ∈ Metric.ball (x 0) (ε / 2) := Metric.mem_ball_self (half_pos hε)
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, h0, true_and]
      rfl
    have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin (k + 1) ↦ μ)
        (μ.prod (Measure.pi fun _ : Fin k ↦ μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0
    have hmeasure : P {ω | ∀ i, X₀ i ω ∈ Metric.ball (X₀ ⟨0, hn⟩ ω) (ε / 2)} =
        ∫⁻ x₁, ENNReal.ofReal (f x₁ * (∫ x in Metric.ball x₁ (ε / 2), f x) ^ k) := by
      calc P {ω | ∀ i, X₀ i ω ∈ Metric.ball (X₀ ⟨0, hn⟩ ω) (ε / 2)}
          = (Measure.pi fun _ : Fin (k + 1) ↦ μ) S_pi := hpi_law.measure_eq hS_pi_meas
        _ = (μ.prod (Measure.pi fun _ : Fin k ↦ μ)) S_prod := by
            rw [hpre, he_mp.measure_preimage hS_prod_meas.nullMeasurableSet]
        _ = ∫⁻ x₁, (Measure.pi fun _ : Fin k ↦ μ) (Prod.mk x₁ ⁻¹' S_prod) ∂μ :=
            Measure.prod_apply hS_prod_meas
        _ = ∫⁻ x₁, (μ (Metric.ball x₁ (ε / 2))) ^ k ∂μ := by
            refine lintegral_congr fun x₁ ↦ ?_
            have hslice : Prod.mk x₁ ⁻¹' S_prod =
                Set.univ.pi (fun _ : Fin k ↦ Metric.ball x₁ (ε / 2)) := by
              ext y; simp [S_prod]
            rw [hslice, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∫⁻ x₁, ENNReal.ofReal (f x₁) * (μ (Metric.ball x₁ (ε / 2))) ^ k := by
            simpa [μ] using lintegral_withDensity_eq_lintegral_mul volume
              hf_meas.ennreal_ofReal (hball_meas.pow_const k)
        _ = ∫⁻ x₁, ENNReal.ofReal (f x₁ * (∫ x in Metric.ball x₁ (ε / 2), f x) ^ k) := by
            refine lintegral_congr fun x₁ ↦ ?_
            have hnn_int : 0 ≤ ∫ x in Metric.ball x₁ (ε / 2), f x :=
              integral_nonneg fun _ ↦ hf_nonneg _
            rw [hμ_ball x₁, ← ENNReal.ofReal_pow hnn_int, ← ENNReal.ofReal_mul (hf_nonneg x₁)]
    let g : E → ℝ := fun x₁ ↦ f x₁ * (∫ x in Metric.ball x₁ (ε / 2), f x) ^ k
    have hg_nn : ∀ x₁, 0 ≤ g x₁ := fun x₁ ↦
      mul_nonneg (hf_nonneg x₁) (pow_nonneg (integral_nonneg fun _ ↦ hf_nonneg _) _)
    have hg_int : Integrable g volume :=
      integrable_ball_density_mul hf_meas hf_nonneg hf_int (ε / 2)
    have hlint_eq : ∫⁻ x₁, ENNReal.ofReal (g x₁) = ENNReal.ofReal (∫ x₁, g x₁) :=
      (ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)).symm
    change P.real {ω | ∀ i, X₀ i ω ∈ Metric.ball (X₀ ⟨0, hn⟩ ω) (ε / 2)} = ∫ x₁, g x₁
    rw [measureReal_def, hmeasure, hlint_eq, ENNReal.toReal_ofReal (integral_nonneg hg_nn)]

/-- Strict positivity of the ball-density integral in `pT1`. -/
theorem integral_ball_density_pos {d k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_conv : Convex ℝ S) (hS_pos : 0 < volume S)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f volume) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_pos : ∀ x ∈ S, 0 < f x) (hf_zero : ∀ x ∉ S, f x = 0) :
    0 < ∫ x₁, f x₁ * (∫ x in Metric.ball x₁ (ε / 2), f x) ^ k := by
  let E := EuclideanSpace ℝ (Fin d)
  let g : E → ℝ := fun x₁ ↦ f x₁ * (∫ x in Metric.ball x₁ (ε / 2), f x) ^ k
  have hS_meas : NullMeasurableSet S volume := nullMeasurableSet_of_convex hS_conv
  have hg_pos : ∀ x₁ ∈ S, 0 < g x₁ := by
    intro x₁ hx₁
    have hball_pos : 0 < volume (S ∩ Metric.ball x₁ (ε / 2)) :=
      volume_inter_ball_pos_of_convex hS_conv hS_pos (subset_closure hx₁) (half_pos hε)
    have hsub_meas : NullMeasurableSet (S ∩ Metric.ball x₁ (ε / 2)) volume :=
      hS_meas.inter measurableSet_ball.nullMeasurableSet
    have hinner_pos : 0 < ∫ x in S ∩ Metric.ball x₁ (ε / 2), f x :=
      setIntegral_pos_of_pos hsub_meas hball_pos hf_int.integrableOn fun x hx ↦ hf_pos x hx.1
    have hinner_le : ∫ x in S ∩ Metric.ball x₁ (ε / 2), f x ≤
        ∫ x in Metric.ball x₁ (ε / 2), f x :=
      setIntegral_mono_set hf_int.integrableOn (Eventually.of_forall hf_nonneg)
        (Eventually.of_forall fun _ hx ↦ hx.2)
    exact mul_pos (hf_pos x₁ hx₁) (pow_pos (lt_of_lt_of_le hinner_pos hinner_le) k)
  have hg_int : Integrable g volume :=
    integrable_ball_density_mul hf_meas hf_nonneg hf_int (ε / 2)
  have hsplit : ∫ x₁, g x₁ = ∫ x₁ in S, g x₁ := by
    have hadd := integral_add_compl₀ hS_meas hg_int
    have hcompl : ∫ x₁ in Sᶜ, g x₁ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x₁ hx₁ ↦ ?_
      simp [g, hf_zero x₁ hx₁]
    linarith
  rw [hsplit]
  exact setIntegral_pos_of_pos hS_meas hS_pos hg_int.integrableOn hg_pos

/-- Theorem `pT1` (general `n ≥ 1`): chain of consensus lower bounds and strict positivity of
the ball-density lower bound under convex positive-measure support. -/
theorem prob_consensus_ge_integral_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_conv : Convex ℝ S) (hS_pos : 0 < volume S)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_pos : ∀ x ∈ S, 0 < f x) (hf_zero : ∀ x ∉ S, f x = 0)
    {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) P) :
    P.real {ω | ∀ i, X₀ i ω ∈ Metric.ball (X₀ ⟨0, hn⟩ ω) (ε / 2)} ≤
        P.real {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω)} ∧
      P.real {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω)} ≤ P.real (consensusEvent ε X₀) ∧
      P.real {ω | ∀ i, X₀ i ω ∈ Metric.ball (X₀ ⟨0, hn⟩ ω) (ε / 2)} =
        ∫ x₁, f x₁ * (∫ x in Metric.ball x₁ (ε / 2), f x) ^ (n - 1) ∧
      0 < ∫ x₁, f x₁ * (∫ x in Metric.ball x₁ (ε / 2), f x) ^ (n - 1) := by
  have hf_int : Integrable f volume :=
    (integrable_of_withDensity_isProbability hf_meas hf_nonneg (h_law ⟨0, hn⟩)).2
  exact ⟨probReal_ball_le_isEpsTrivial hn,
    probReal_isEpsTrivial_le_consensus hε.le,
    probReal_ball_eq_integral hn hε hf_meas hf_nonneg h_indep h_law,
    integral_ball_density_pos hε hS_conv hS_pos hf_meas hf_int hf_nonneg hf_pos hf_zero⟩

/-- Particular consequence of `pT1`: consensus occurs with strictly positive probability. -/
theorem probReal_consensus_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_conv : Convex ℝ S) (hS_pos : 0 < volume S)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_pos : ∀ x ∈ S, 0 < f x) (hf_zero : ∀ x ∉ S, f x = 0)
    {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) P) :
    0 < P.real (consensusEvent ε X₀) := by
  obtain ⟨h1, h2, h3, h4⟩ := prob_consensus_ge_integral_pos hn hε hS_conv hS_pos hf_meas
    hf_nonneg hf_pos hf_zero h_indep h_law
  linarith

end ConsensusLowerBounds

section UniformBoxCorollary

/-- The unit box `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)` is Borel measurable. -/
theorem measurableSet_unitBox (d : ℕ) : MeasurableSet (unitBox d) := by
  have heq : unitBox d =
      ⋂ k : Fin d, {x : EuclideanSpace ℝ (Fin d) | x k ∈ Set.Icc (0 : ℝ) 1} := by
    ext x; simp [mem_unitBox_iff]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ k).measurable

/-- The uniform distribution on `[0, 1]^d` equals Lebesgue measure restricted to `unitBox d`. -/
theorem uniformBoxMeasure_eq_volume_restrict (d : ℕ) :
    uniformBoxMeasure d = volume.restrict (unitBox d) := by
  rw [uniformBoxMeasure_def]
  have hunif : TauCeti.Probability.uniformMeasure (0 : ℝ) 1 =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
      one_smul, restrict_Ioc_eq_restrict_Icc]
  simp_rw [hunif]
  rw [← Measure.restrict_pi_pi (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
    (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)]
  have hpi_vol : (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) = volume := rfl
  rw [hpi_vol]
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have he_mp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  refine Measure.ext fun s hs ↦ ?_
  change ((volume.restrict (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)).map e) s =
    (volume.restrict (unitBox d)) s
  rw [e.map_apply s, Measure.restrict_apply (e.measurable hs), Measure.restrict_apply hs]
  have hpre : e ⁻¹' (s ∩ unitBox d) =
      (e ⁻¹' s) ∩ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp [e, mem_unitBox_iff, Pi.le_def, forall_and]
  rw [← hpre, ← he_mp.measure_preimage (hs.inter (measurableSet_unitBox d)).nullMeasurableSet]

/-- Real Lebesgue volume of the unit ball in `EuclideanSpace ℝ (Fin d)` for all `d : ℕ`. -/
theorem volumeReal_unitBall_euclideanSpace (d : ℕ) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Measure.real, volume_euclideanSpace_eq_dirac, Measure.dirac_apply_of_mem]
    · simp
    · simp
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hball := EuclideanSpace.volume_ball (Fin d) (0 : EuclideanSpace ℝ (Fin d)) 1
    rw [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin] at hball
    have hpi : √Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
      ring_nf
    have hnn : 0 ≤ Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) :=
      div_nonneg (Real.rpow_nonneg Real.pi_nonneg _)
        (Real.Gamma_pos_of_pos (by positivity)).le
    rw [Measure.real, hball, hpi, ENNReal.toReal_ofReal hnn]

private def innerBox (d : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, x k ∈ Set.Icc (ε / 2) (1 - ε / 2)}

private theorem measurableSet_innerBox (d : ℕ) (ε : ℝ) : MeasurableSet (innerBox d ε) := by
  have heq : innerBox d ε =
      ⋂ k : Fin d, {x : EuclideanSpace ℝ (Fin d) | x k ∈ Set.Icc (ε / 2) (1 - ε / 2)} := by
    ext x; simp [innerBox]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ k).measurable

private theorem volumeReal_ball_eq_pow_mul_unitBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x r) =
      r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp only [pow_zero, one_mul, Measure.real, volume_euclideanSpace_eq_dirac]
    rw [Measure.dirac_apply_of_mem (Metric.mem_ball_self hr),
      Measure.dirac_apply_of_mem (Metric.mem_ball_self zero_lt_one)]
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have h1 : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
      let k : Fin d := ⟨0, hd⟩
      exact ⟨⟨0, EuclideanSpace.single k 1, fun h ↦ by
        have := congrArg (fun v ↦ v k) h
        simp at this⟩⟩
    have hball := Measure.addHaar_ball (volume : Measure (EuclideanSpace ℝ (Fin d))) x hr.le
    rw [finrank_euclideanSpace_fin] at hball
    rw [Measure.real, hball, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]
    rfl

/-- Corollary `pCo1`: explicit consensus probability lower bound for i.i.d. uniform opinions on
`[0, 1]^d` (`d : ℕ`, `1 ≤ n`, `ε ∈ (0, 1)`). -/
theorem prob_consensus_uniformBox_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (uniformBoxMeasure d) P) :
    ((ε / 2) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (n - 1) *
        (1 - ε) ^ d ≤ P.real (consensusEvent ε X₀) ∧
      ((ε / 2) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (n - 1) *
        (1 - ε) ^ d =
      ((ε / 2) ^ d * (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1))) ^ (n - 1) *
        (1 - ε) ^ d := by
  have heq_gamma :
      ((ε / 2) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (n - 1) *
          (1 - ε) ^ d =
        ((ε / 2) ^ d * (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1))) ^ (n - 1) *
          (1 - ε) ^ d := by
    rw [volumeReal_unitBall_euclideanSpace d]
  refine ⟨?_, heq_gamma⟩
  let E := EuclideanSpace ℝ (Fin d)
  let f : E → ℝ := (unitBox d).indicator (fun _ ↦ 1)
  have hf_meas : Measurable f := measurable_const.indicator (measurableSet_unitBox d)
  have hf_nonneg : ∀ x, 0 ≤ f x := Set.indicator_nonneg fun _ _ ↦ zero_le_one
  have hdens : volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) = uniformBoxMeasure d := by
    rw [uniformBoxMeasure_eq_volume_restrict]
    have hfun : (fun x ↦ ENNReal.ofReal (f x)) = (unitBox d).indicator 1 := by
      funext x
      by_cases hx : x ∈ unitBox d <;> simp [f, hx]
    rw [hfun, withDensity_indicator_one (measurableSet_unitBox d)]
  have h_law' : ∀ i, HasLaw (X₀ i) (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) P :=
    fun i ↦ hdens.symm ▸ h_law i
  have hf_int : Integrable f volume :=
    (integrable_of_withDensity_isProbability hf_meas hf_nonneg (h_law' ⟨0, hn⟩)).2
  have h1 : P.real {ω | ∀ i, X₀ i ω ∈ Metric.ball (X₀ ⟨0, hn⟩ ω) (ε / 2)} ≤
      P.real (consensusEvent ε X₀) :=
    (probReal_ball_le_isEpsTrivial hn).trans (probReal_isEpsTrivial_le_consensus hε.1.le)
  have h2 : P.real {ω | ∀ i, X₀ i ω ∈ Metric.ball (X₀ ⟨0, hn⟩ ω) (ε / 2)} =
      ∫ x₁, f x₁ * (∫ x in Metric.ball x₁ (ε / 2), f x) ^ (n - 1) :=
    probReal_ball_eq_integral hn hε.1 hf_meas hf_nonneg h_indep h_law'
  let g : E → ℝ := fun x₁ ↦ f x₁ * (∫ x in Metric.ball x₁ (ε / 2), f x) ^ (n - 1)
  have hg_int : Integrable g volume :=
    integrable_ball_density_mul hf_meas hf_nonneg hf_int (ε / 2)
  have hg_nn : ∀ x₁, 0 ≤ g x₁ := fun x₁ ↦
    mul_nonneg (hf_nonneg x₁) (pow_nonneg (integral_nonneg fun _ ↦ hf_nonneg _) _)
  have h3 : ∫ x₁ in innerBox d ε, g x₁ ≤ ∫ x₁, g x₁ :=
    setIntegral_le_integral hg_int (Eventually.of_forall hg_nn)
  have hinner_val : ∀ x₁ ∈ innerBox d ε,
      g x₁ = ((ε / 2) ^ d * volume.real (Metric.ball (0 : E) 1)) ^ (n - 1) := by
    intro x₁ hx₁
    have hx₁_box : x₁ ∈ unitBox d := by
      rw [mem_unitBox_iff]
      intro k
      have hk := hx₁ k
      exact ⟨by linarith [hk.1, hε.1], by linarith [hk.2, hε.1]⟩
    have hball_sub : Metric.ball x₁ (ε / 2) ⊆ unitBox d := by
      intro x hx
      rw [mem_unitBox_iff]
      intro k
      have hk_dist : |x k - x₁ k| < ε / 2 := by
        have hle := PiLp.dist_apply_le x x₁ k
        rw [Real.dist_eq] at hle
        exact hle.trans_lt (Metric.mem_ball.mp hx)
      have hk_x₁ := hx₁ k
      rw [abs_sub_lt_iff] at hk_dist
      exact ⟨by linarith [hk_x₁.1, hk_dist.2], by linarith [hk_x₁.2, hk_dist.1]⟩
    have hint_eq : ∫ x in Metric.ball x₁ (ε / 2), f x = volume.real (Metric.ball x₁ (ε / 2)) := by
      have hcongr : ∫ x in Metric.ball x₁ (ε / 2), f x =
          ∫ _ in Metric.ball x₁ (ε / 2), (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_ball fun x hx ↦
          Set.indicator_of_mem (hball_sub hx) _
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
    dsimp [g, f]
    rw [Set.indicator_of_mem hx₁_box, one_mul, hint_eq,
      volumeReal_ball_eq_pow_mul_unitBall x₁ (half_pos hε.1)]
  have hbox_vol : volume.real (innerBox d ε) = (1 - ε) ^ d := by
    let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
    have he_mp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
    have hpre : e ⁻¹' innerBox d ε =
        Set.univ.pi (fun _ : Fin d ↦ Set.Icc (ε / 2) (1 - ε / 2)) := by
      ext x; simp [e, innerBox, Pi.le_def, forall_and]
    have hvol_enn : volume (innerBox d ε) = (ENNReal.ofReal (1 - ε)) ^ d := by
      rw [← he_mp.measure_preimage (measurableSet_innerBox d ε).nullMeasurableSet, hpre]
      have hpi : (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ : Fin d ↦ volume := rfl
      rw [hpi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Real.volume_Icc]
      congr 2
      ring
    rw [Measure.real, hvol_enn, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr hε.2.le)]
  have h4 : ∫ x₁ in innerBox d ε, g x₁ =
      ((ε / 2) ^ d * volume.real (Metric.ball (0 : E) 1)) ^ (n - 1) * (1 - ε) ^ d := by
    have hcongr : ∫ x₁ in innerBox d ε, g x₁ =
        ∫ _ in innerBox d ε,
          ((ε / 2) ^ d * volume.real (Metric.ball (0 : E) 1)) ^ (n - 1) :=
      setIntegral_congr_fun (measurableSet_innerBox d ε) hinner_val
    rw [hcongr, setIntegral_const, smul_eq_mul, hbox_vol, mul_comm]
  linarith

end UniformBoxCorollary

end Papers.arxiv_2103_02756

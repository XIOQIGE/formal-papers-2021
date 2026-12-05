module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.NearestNeighborLLN
public import Papers.arxiv_2109_06958.StructuralLowerBound
public import Papers.arxiv_2109_06958.UpperBoundHelpers

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound on the Approximation Ratio of ITP (`thm:better-ratio`, `sec:multi-depot`)

This module proves Theorem `thm:better-ratio` (`main.tex` lines 141–148) and its multiple-depot
generalization from Section 4.4 (`sec:multi-depot`, `main.tex` lines 852–885) of Mathieu and Zhou
(`arXiv:2109.06958`), unconditionally under standard Lean axioms.

## Main results

- `multiDepot_itp_approx_ratio_upper_bound` (`sec:multi-depot`): asymptotically almost surely,
  uniformly over all capacities `1 ≤ k ≤ n`, closest-depot assignments, and `α`-approximate depot
  tours (`1 ≤ α`), the multiple-depot ITP approximation ratio is at most `0.915 + α`.
- `itp_approx_ratio_upper_bound` (`thm:better-ratio`): single-depot specialization showing that for
  any depot `O ∈ ℝ²` and `α ≥ 1`, asymptotically almost surely, uniformly over all `1 ≤ k ≤ n` and
  all `α`-approximate TSP tours on `V ∪ {O}`, `ITP(T) / OPT ≤ 0.915 + α`.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2109_06958

section UpperBoundRatio

private theorem exists_upper_ratio_eps (α : ℝ) :
    ∃ eps : ℝ, 0 < eps ∧ lamStar + eps < 1 ∧ 2 * eps < tspBeta ∧ eps < xi lamStar ∧
      1 + (α * (tspBeta + 3 * eps) - (1 - lamStar - eps) * (xi lamStar - eps)) /
        (tspBeta - 2 * eps) < (915 / 1000 : ℝ) + α := by
  have hbeta_gt : betaLower < tspBeta := betaLower_lt_tspBeta
  have hbeta_lt : tspBeta < betaUpper := tspBeta_lt_betaUpper
  have hbeta_pos : 0 < tspBeta := lt_trans (by rw [betaLower_eq]; norm_num) hbeta_gt
  have hlam1 : lamStar < 1 := lamStar_lt_one
  have hprod := lamStar_xi_lower_bound
  have hxi_pos : 0 < xi lamStar := by
    by_contra hle
    push Not at hle
    have : (1 - lamStar) * xi lamStar ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
    linarith [hprod.1]
  have hf0_lt : 1 + (α * tspBeta - (1 - lamStar) * xi lamStar) / tspBeta <
      (915 / 1000 : ℝ) + α := by
    have hdiv_gt : (1 - lamStar) * xi lamStar / betaUpper <
        (1 - lamStar) * xi lamStar / tspBeta :=
      div_lt_div_of_pos_left (lt_trans (by norm_num) hprod.1) hbeta_pos hbeta_lt
    have hrew : 1 + (α * tspBeta - (1 - lamStar) * xi lamStar) / tspBeta =
        (1 - (1 - lamStar) * xi lamStar / tspBeta) + α := by
      field_simp [hbeta_pos.ne']; ring
    rw [hrew]
    linarith [hprod.2, hdiv_gt]
  let f : ℝ → ℝ := fun e ↦
    1 + (α * (tspBeta + 3 * e) - (1 - lamStar - e) * (xi lamStar - e)) / (tspBeta - 2 * e)
  have hf_cont : ContinuousAt f 0 := by
    have hden : tspBeta - 2 * (0 : ℝ) ≠ 0 := by simp [hbeta_pos.ne']
    dsimp only [f]
    fun_prop (disch := assumption)
  have hf0 : f 0 < (915 / 1000 : ℝ) + α := by
    simpa [f] using hf0_lt
  have hev : ∀ᶠ e : ℝ in 𝓝 (0 : ℝ), f e < (915 / 1000 : ℝ) + α :=
    hf_cont.tendsto.eventually (gt_mem_nhds hf0)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hev
  let eps : ℝ := min (r / 2) (min ((1 - lamStar) / 2) (min (tspBeta / 4) (xi lamStar / 2)))
  have heps_pos : 0 < eps :=
    lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have heps_r : eps < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have heps_lam : lamStar + eps < 1 := by
    have h1 : eps ≤ (1 - lamStar) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have heps_beta : 2 * eps < tspBeta := by
    have h1 : eps ≤ tspBeta / 4 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  have heps_xi : eps < xi lamStar := by
    have h1 : eps ≤ xi lamStar / 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith
  refine ⟨eps, heps_pos, heps_lam, heps_beta, heps_xi, ?_⟩
  apply hr_ball
  rw [Real.dist_eq, sub_zero, abs_of_pos heps_pos]
  exact heps_r

/-- **Multiple-depot upper bound (`sec:multi-depot`, `main.tex:852-885`)**: for any fixed nonempty
finite set of depots `S ⊆ ℝ²` and any constant `α ≥ 1`, asymptotically almost surely for `n` i.i.d.
uniform random points `V` in `[0, 1]²`, simultaneously for every capacity `1 ≤ k ≤ n`, every
closest-depot assignment `assign`, and every family of `α`-approximate TSP tours `tours O` on
`V_O ∪ {O}`, the optimal multiple-depot CVRP cost is strictly positive and
`multiDepotItpCost S k tours / multiDepotCvrpOpt S k V ≤ 0.915 + α`. -/
theorem multiDepot_itp_approx_ratio_upper_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare)
    {S : Finset Plane} (hS : S.Nonempty) {α : ℝ} (hα : 1 ≤ α) :
    EventAAS P (fun n ↦ { ω |
      ∀ (k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (assign : Plane → Plane), IsClosestDepotAssignment S (sampleFinset X n ω) assign →
          ∀ (tours : Plane → List Plane),
            (∀ O ∈ S,
              IsTSPTour ((sampleFinset X n ω).filter (fun x ↦ assign x = O)) (tours O) ∧
              depotTourCost O (tours O) ≤
                α * tspCost (insert O ((sampleFinset X n ω).filter (fun x ↦ assign x = O)))) →
            0 < multiDepotCvrpOpt S k (sampleFinset X n ω) ∧
            multiDepotItpCost S k tours / multiDepotCvrpOpt S k (sampleFinset X n ω) ≤
              (915 / 1000 : ℝ) + α }) := by
  classical
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  obtain ⟨eps, heps_pos, hlam_sum, h2eps_beta, heps_xi, hratio_lt⟩ := exists_upper_ratio_eps α
  obtain ⟨K_S, R_S, hKS_nn, hRS_nn, hvoronoi⟩ := multiDepot_voronoi_tsp_sum_le hS
  set μRad : ℝ := ∫ p, nnDist p S ∂uniformMeasure unitSquare
  have hμRad_pos : 0 < μRad := integral_nnDist_pos hS
  have hnn_aas := random_nn_sum_lower_bound hX lamStar_pos heps_pos hlam_sum
  have hbhh : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ tspCost (sampleFinset X n ω) / Real.sqrt (n : ℝ))
        atTop (𝓝 tspBeta) := by
    have h := (lemma_TSP measurableSet_unitSquare
      (by
        rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨2, fun p hp ↦ ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [mem_unitSquare_iff] at hp
        have h1 := dist_plane_le_l1 p 0
        simp only [dist_zero_right, PiLp.zero_apply, sub_zero] at h1
        rw [abs_of_nonneg hp.1.1, abs_of_nonneg hp.2.1] at h1
        linarith [hp.1.2, hp.2.2])
      (by rw [volume_unitSquare]; exact zero_lt_one) hX).1
    have hvol : volume.real unitSquare = 1 := by
      rw [Measure.real, volume_unitSquare, ENNReal.toReal_one]
    simpa only [hvol, one_mul] using h
  have hinj : ∀ᵐ ω ∂P, ∀ n : ℕ, Function.Injective (fun i : Fin n ↦ X i.val ω) :=
    ae_all_iff.mpr fun n ↦ ae_injective_sample hX n
  have hho := ae_mem_openUnitSquare hX
  have hrad_slln := ae_tendsto_nnDist_avg hX hS
  let K₀ : ℕ := Nat.ceil (16 / eps) + 1
  have hK0_pos : 0 < K₀ := by positivity
  have hK0_ge : 16 / eps ≤ (K₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (16 / eps)))
  let m₀ : ℕ := Nat.ceil (9 * (S.card : ℝ) ^ 2 * K_S / (eps / 2) ^ 2) + 1
  have hm0_1 : 1 ≤ m₀ := by omega
  have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm0_1
  have hgrid_coeff : 3 * (S.card : ℝ) * Real.sqrt (K_S / (m₀ : ℝ)) ≤ eps / 2 := by
    have hsq_le : (3 * (S.card : ℝ) * Real.sqrt (K_S / (m₀ : ℝ))) ^ 2 ≤ (eps / 2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hKS_nn (le_of_lt hm0_pos))]
      have hm0_ge : 9 * (S.card : ℝ) ^ 2 * K_S / (eps / 2) ^ 2 ≤ (m₀ : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
      have h1 : 9 * (S.card : ℝ) ^ 2 * K_S ≤ (m₀ : ℝ) * (eps / 2) ^ 2 :=
        (div_le_iff₀ (by positivity)).mp hm0_ge
      rw [← mul_div_assoc, div_le_iff₀ hm0_pos]
      linarith
    have hnn : 0 ≤ 3 * (S.card : ℝ) * Real.sqrt (K_S / (m₀ : ℝ)) := by positivity
    nlinarith [sq_nonneg (3 * (S.card : ℝ) * Real.sqrt (K_S / (m₀ : ℝ)) - eps / 2)]
  set C_grid : ℝ := (S.card : ℝ) * (6 * (m₀ : ℝ) + 2 + 6 * K_S) + 12 * (m₀ : ℝ) + R_S
  have hCgrid_nn : 0 ≤ C_grid := by dsimp only [C_grid]; positivity
  let E_ae (n : ℕ) : Set Ω :=
    { ω | (∀ i : ℕ, X i ω ∈ openUnitSquare) ∧
          Function.Injective (fun i : Fin n ↦ X i.val ω) } ∩
    { ω | (tspBeta - eps) * Real.sqrt (n : ℝ) < tspCostFin n (fun i : Fin n ↦ X i.val ω) ∧
          tspCostFin n (fun i : Fin n ↦ X i.val ω) < (tspBeta + eps) * Real.sqrt (n : ℝ) } ∩
    { ω | (μRad / 2) * (n : ℝ) ≤ ∑ i ∈ Finset.range n, nnDist (X i ω) S }
  have hE_ae_null : ∀ n : ℕ, NullMeasurableSet (E_ae n) P := by
    intro n
    have hLaw := (isUniformIID_iff.mp hX).2.2
    have hfin_aem : AEMeasurable (fun ω (i : Fin n) ↦ X i.val ω) P :=
      aemeasurable_pi_iff.mpr fun i ↦ (hLaw i.val).aemeasurable
    have h1 : NullMeasurableSet
        { ω | (∀ i : ℕ, X i ω ∈ openUnitSquare) ∧
              Function.Injective (fun i : Fin n ↦ X i.val ω) } P := by
      have hae1 : ∀ᵐ ω ∂P, (∀ i : ℕ, X i ω ∈ openUnitSquare) ∧
          Function.Injective (fun i : Fin n ↦ X i.val ω) := hho.and (ae_injective_sample hX n)
      simpa only [Set.compl_ofPred, not_not] using
        (NullMeasurableSet.of_null (ae_iff.mp hae1)).compl
    have h2 : NullMeasurableSet
        { ω | (tspBeta - eps) * Real.sqrt (n : ℝ) < tspCostFin n (fun i : Fin n ↦ X i.val ω) ∧
              tspCostFin n (fun i : Fin n ↦ X i.val ω) <
                (tspBeta + eps) * Real.sqrt (n : ℝ) } P := by
      have hmS : MeasurableSet { x : Fin n → Plane |
          (tspBeta - eps) * Real.sqrt (n : ℝ) < tspCostFin n x ∧
          tspCostFin n x < (tspBeta + eps) * Real.sqrt (n : ℝ) } :=
        (measurableSet_lt measurable_const (measurable_tspCostFin n)).inter
          (measurableSet_lt (measurable_tspCostFin n) measurable_const)
      refine ((hfin_aem.measurable_mk hmS).nullMeasurableSet).congr ?_
      filter_upwards [hfin_aem.ae_eq_mk] with ω hω
      change (hfin_aem.mk _ ω ∈ { x : Fin n → Plane |
          (tspBeta - eps) * Real.sqrt (n : ℝ) < tspCostFin n x ∧
          tspCostFin n x < (tspBeta + eps) * Real.sqrt (n : ℝ) }) ↔
        ((fun i : Fin n ↦ X i.val ω) ∈ { x : Fin n → Plane |
          (tspBeta - eps) * Real.sqrt (n : ℝ) < tspCostFin n x ∧
          tspCostFin n x < (tspBeta + eps) * Real.sqrt (n : ℝ) })
      rw [hω]
    have h3 : NullMeasurableSet
        { ω | (μRad / 2) * (n : ℝ) ≤ ∑ i ∈ Finset.range n, nnDist (X i ω) S } P := by
      have hf_meas : Measurable (fun x : Fin n → Plane ↦ ∑ i : Fin n, nnDist (x i) S) :=
        Finset.measurable_sum _ fun i _ ↦
          (continuous_nnDist_right hS).measurable.comp (measurable_pi_apply i)
      have hmS : MeasurableSet { x : Fin n → Plane |
          (μRad / 2) * (n : ℝ) ≤ ∑ i : Fin n, nnDist (x i) S } :=
        measurableSet_le measurable_const hf_meas
      refine ((hfin_aem.measurable_mk hmS).nullMeasurableSet).congr ?_
      filter_upwards [hfin_aem.ae_eq_mk] with ω hω
      have hsum_eq : ∑ i : Fin n, nnDist (X i.val ω) S =
          ∑ i ∈ Finset.range n, nnDist (X i ω) S :=
        Fin.sum_univ_eq_sum_range (fun i ↦ nnDist (X i ω) S) n
      change (hfin_aem.mk _ ω ∈ { x : Fin n → Plane |
          (μRad / 2) * (n : ℝ) ≤ ∑ i : Fin n, nnDist (x i) S }) ↔
        (μRad / 2) * (n : ℝ) ≤ ∑ i ∈ Finset.range n, nnDist (X i ω) S
      rw [← hsum_eq, ← hω]; rfl
    exact (h1.inter h2).inter h3
  have hae_ev : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∈ E_ae n := by
    filter_upwards [hbhh, hinj, hho, hrad_slln] with ω hω_bhh hω_inj hω_ho hω_rad
    have h1 : ∀ᶠ n : ℕ in atTop,
        |tspCost (sampleFinset X n ω) / Real.sqrt (n : ℝ) - tspBeta| < eps :=
      hω_bhh.eventually (Metric.ball_mem_nhds tspBeta heps_pos)
    have h2 : ∀ᶠ n : ℕ in atTop,
        |(∑ i ∈ Finset.range n, nnDist (X i ω) S) / (n : ℝ) - μRad| < μRad / 2 :=
      hω_rad.eventually (Metric.ball_mem_nhds μRad (by linarith))
    filter_upwards [h1, h2, eventually_ge_atTop 1] with n hn1 hn2 hn_pos
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
    have htsp_eq : tspCostFin n (fun i : Fin n ↦ X i.val ω) = tspCost (sampleFinset X n ω) := by
      rw [tspCostFin_eq, sampleFinset_eq_image_fin]
    refine ⟨⟨⟨hω_ho, hω_inj n⟩, ?_, ?_⟩, ?_⟩
    · rw [htsp_eq]
      have hlo : tspBeta - eps < tspCost (sampleFinset X n ω) / Real.sqrt (n : ℝ) := by
        linarith [(abs_lt.mp hn1).1]
      exact (lt_div_iff₀ hsq_pos).mp hlo
    · rw [htsp_eq]
      have hhi : tspCost (sampleFinset X n ω) / Real.sqrt (n : ℝ) < tspBeta + eps := by
        linarith [(abs_lt.mp hn1).2]
      exact (div_lt_iff₀ hsq_pos).mp hhi
    · have hlo : μRad / 2 < (∑ i ∈ Finset.range n, nnDist (X i ω) S) / (n : ℝ) := by
        linarith [(abs_lt.mp hn2).1]
      exact le_of_lt ((lt_div_iff₀ hnR).mp hlo)
  have hjoint : EventAAS P (fun n ↦
      { ω | ∀ U : Finset Plane, U ⊆ sampleFinset X n ω →
          (lamStar + eps / 2) * (n : ℝ) < (U.card : ℝ) →
          (xi lamStar - eps) * Real.sqrt (n : ℝ) <
            ∑ x ∈ U, nnDist x ((sampleFinset X n ω).erase x) } ∩ E_ae n) :=
    hnn_aas.inter₀ (eventAAS_of_ae_eventually hae_ev) hE_ae_null
  let N₀ : ℕ := max 4 (max (Nat.ceil (8 * (S.card : ℝ) / eps) + 1)
    (max (Nat.ceil (2 / (lamStar + eps / 2)) + 1)
      (max (Nat.ceil ((tspCost S / eps) ^ 2) + 1)
        (max (Nat.ceil ((C_grid / (eps / 2)) ^ 2) + 1)
          (Nat.ceil ((α * (tspBeta + 3 * eps) * (K₀ : ℝ) / (915 / 1000 * μRad)) ^ 2) + 1)))))
  refine hjoint.mono ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn ω ⟨hω_nn, ⟨⟨hω_ho, hω_inj⟩, htsp_lo, htsp_hi⟩,
      hω_rad⟩ k hk1 hkn assign hassign tours htours
  set V := sampleFinset X n ω
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hcard : V.card = n := by
    dsimp only [V]
    rw [sampleFinset_eq_image_fin, Finset.card_image_of_injective _ hω_inj,
      Finset.card_univ, Fintype.card_fin]
  have htsp_eq : tspCostFin n (fun i : Fin n ↦ X i.val ω) = tspCost V := by
    dsimp only [V]; rw [tspCostFin_eq, sampleFinset_eq_image_fin]
  rw [htsp_eq] at htsp_lo htsp_hi
  have hV_ho : ∀ p ∈ V, p ∈ openUnitSquare := fun p hp ↦ by
    obtain ⟨i, _, rfl⟩ := mem_sampleFinset_iff.mp hp
    exact hω_ho i
  have hrad_sum : (μRad / 2) * (n : ℝ) ≤ ∑ x ∈ V, nearestDepotDist S x := by
    have heq : ∑ x ∈ V, nnDist x S = ∑ i ∈ Finset.range n, nnDist (X i ω) S := by
      dsimp only [V]
      rw [sampleFinset_eq_image_fin, Finset.sum_image (fun a _ b _ h ↦ hω_inj h)]
      exact Fin.sum_univ_eq_sum_range (fun i ↦ nnDist (X i ω) S) n
    have hle : ∑ x ∈ V, nnDist x S ≤ ∑ x ∈ V, nearestDepotDist S x := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have ha := (isClosestDepotAssignment_iff.mp hassign) x hx
      rw [← ha.2, dist_comm]
      exact nnDist_le_dist ha.1
    have hω_rad' : (μRad / 2) * (n : ℝ) ≤ ∑ i ∈ Finset.range n, nnDist (X i ω) S := hω_rad
    linarith
  have htspS_lt : tspCost S ≤ eps * Real.sqrt (n : ℝ) := by
    have hN3 : Nat.ceil ((tspCost S / eps) ^ 2) + 1 ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
    have hsq : (tspCost S / eps) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((tspCost S / eps) ^ 2) ≤ n))
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (div_nonneg (tspCost_nonneg S) (le_of_lt heps_pos))] at h1
    linarith [(div_le_iff₀ heps_pos).mp h1]
  have hopt_gt_beta : (tspBeta - 2 * eps) * Real.sqrt (n : ℝ) < multiDepotCvrpOpt S k V := by
    have h1 : tspCost V ≤ tspCost (S ∪ V) := tspCost_mono Finset.subset_union_right
    have h2 := multiDepot_tspCost_le_opt_add hS hk1 V
    linarith
  have hopt_pos : 0 < multiDepotCvrpOpt S k V :=
    lt_trans (mul_pos (by linarith) hsq_pos) hopt_gt_beta
  have hCgrid_le : C_grid ≤ (eps / 2) * Real.sqrt (n : ℝ) := by
    have hN4 : Nat.ceil ((C_grid / (eps / 2)) ^ 2) + 1 ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hn
    have hsq : (C_grid / (eps / 2)) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast
        (by omega : Nat.ceil ((C_grid / (eps / 2)) ^ 2) ≤ n))
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (div_nonneg hCgrid_nn (by positivity))] at h1
    linarith [(div_le_iff₀ (show 0 < eps / 2 by positivity)).mp h1]
  have hsum_tours_le : ∑ O ∈ S, depotTourCost O (tours O) ≤
      α * (tspBeta + 3 * eps) * Real.sqrt (n : ℝ) := by
    have h1 : ∑ O ∈ S, depotTourCost O (tours O) ≤
        α * ∑ O ∈ S, tspCost (insert O (V.filter (fun x ↦ assign x = O))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun O hO ↦ (htours O hO).2
    have h2 := hvoronoi hm0_1 hV_ho hassign
    rw [hcard] at h2
    have h3 : 3 * (S.card : ℝ) * Real.sqrt (K_S / (m₀ : ℝ)) * Real.sqrt (n : ℝ) ≤
        (eps / 2) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hgrid_coeff (le_of_lt hsq_pos)
    have h4 : ∑ O ∈ S, tspCost (insert O (V.filter (fun x ↦ assign x = O))) ≤
        (tspBeta + 3 * eps) * Real.sqrt (n : ℝ) := by
      have hC_eq : (S.card : ℝ) * (6 * (m₀ : ℝ) + 2 + 6 * K_S) + 12 * (m₀ : ℝ) + R_S = C_grid := rfl
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ α)
    linarith
  have hbdo8 := multiDepot_itpCost_le hk1 hassign (fun O hO ↦ (htours O hO).1)
  refine ⟨hopt_pos, ?_⟩
  rw [div_le_iff₀ hopt_pos]
  by_cases hk_big : K₀ ≤ k
  · have h2S : 2 * (S.card : ℝ) ≤ (eps / 4) * (n : ℝ) := by
      have hN1 : Nat.ceil (8 * (S.card : ℝ) / eps) + 1 ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have h1 : 8 * (S.card : ℝ) / eps ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast
          (by omega : Nat.ceil (8 * (S.card : ℝ) / eps) ≤ n))
      have h2 := (div_le_iff₀ heps_pos).mp h1
      linarith
    have h4k : 4 * (n : ℝ) / (k : ℝ) ≤ (eps / 4) * (n : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hk_ge : 16 / eps ≤ (k : ℝ) := hK0_ge.trans (by exact_mod_cast hk_big)
      have h16 : 16 ≤ (k : ℝ) * eps := (div_le_iff₀ heps_pos).mp hk_ge
      rw [div_le_iff₀ hk_pos]
      nlinarith
    have hthresh : 4 * (V.card : ℝ) / (k : ℝ) + 2 * (S.card : ℝ) ≤ (eps / 2) * (V.card : ℝ) := by
      rw [hcard]; linarith
    obtain ⟨U, hUV, hUcard, hnlb⟩ :=
      multiDepot_new_lower_bound_quantitative hS hk1 V lamStar_pos heps_pos hlam_sum hthresh
    rw [hcard] at hUcard
    have hU_ge2 : 2 ≤ U.card := by
      have hN2 : Nat.ceil (2 / (lamStar + eps / 2)) + 1 ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
      have hlam_eps : 0 < lamStar + eps / 2 := by linarith [lamStar_pos]
      have h1 : 2 / (lamStar + eps / 2) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast
          (by omega : Nat.ceil (2 / (lamStar + eps / 2)) ≤ n))
      have h2 : (2 : ℝ) ≤ (lamStar + eps / 2) * (n : ℝ) := by
        have := (div_le_iff₀ hlam_eps).mp h1; linarith
      have h3 : (2 : ℝ) < (U.card : ℝ) := lt_of_le_of_lt h2 hUcard
      exact le_of_lt (by exact_mod_cast h3)
    have hnn_U : (xi lamStar - eps) * Real.sqrt (n : ℝ) < ∑ x ∈ U, nnDist x (U.erase x) := by
      have h1 : (xi lamStar - eps) * Real.sqrt (n : ℝ) < ∑ x ∈ U, nnDist x (V.erase x) :=
        hω_nn U hUV hUcard
      have h2 : ∑ x ∈ U, nnDist x (V.erase x) ≤ ∑ x ∈ U, nnDist x (U.erase x) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hne : (U.erase x).Nonempty := by
          have : 0 < (U.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
          exact Finset.card_pos.mp this
        exact nnDist_anti hne (Finset.erase_subset_erase x hUV)
      exact lt_of_lt_of_le h1 h2
    have hrad_le : multiDepotRadialCost S k V ≤
        multiDepotCvrpOpt S k V - (1 - lamStar - eps) * (xi lamStar - eps) * Real.sqrt (n : ℝ) := by
      have hmul : (1 - lamStar - eps) * ((xi lamStar - eps) * Real.sqrt (n : ℝ)) <
          (1 - lamStar - eps) * ∑ x ∈ U, nnDist x (U.erase x) :=
        mul_lt_mul_of_pos_left hnn_U (by linarith)
      linarith
    set C : ℝ := α * (tspBeta + 3 * eps) - (1 - lamStar - eps) * (xi lamStar - eps)
    have hitp_le : multiDepotItpCost S k tours ≤
        multiDepotCvrpOpt S k V + C * Real.sqrt (n : ℝ) := by
      dsimp only [C]; linarith [hbdo8.2, hrad_le, hsum_tours_le]
    have hC_nn : 0 ≤ C := by
      by_contra hneg
      push Not at hneg
      have : C * Real.sqrt (n : ℝ) < 0 := mul_neg_of_neg_of_pos hneg hsq_pos
      linarith [hbdo8.1, hitp_le]
    have hsq_le_opt : Real.sqrt (n : ℝ) ≤ multiDepotCvrpOpt S k V / (tspBeta - 2 * eps) :=
      (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hitp_le2 : multiDepotItpCost S k tours ≤
        (1 + C / (tspBeta - 2 * eps)) * multiDepotCvrpOpt S k V := by
      have h1 : C * Real.sqrt (n : ℝ) ≤ C * (multiDepotCvrpOpt S k V / (tspBeta - 2 * eps)) :=
        mul_le_mul_of_nonneg_left hsq_le_opt hC_nn
      have h2 : multiDepotCvrpOpt S k V + C * (multiDepotCvrpOpt S k V / (tspBeta - 2 * eps)) =
          (1 + C / (tspBeta - 2 * eps)) * multiDepotCvrpOpt S k V := by ring
      linarith
    have h3 : (1 + C / (tspBeta - 2 * eps)) * multiDepotCvrpOpt S k V ≤
        ((915 / 1000 : ℝ) + α) * multiDepotCvrpOpt S k V :=
      mul_le_mul_of_nonneg_right (le_of_lt hratio_lt) (le_of_lt hopt_pos)
    linarith
  · push Not at hk_big
    have hk_le_K0 : (k : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast le_of_lt hk_big
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hrad_lin : (μRad / (K₀ : ℝ)) * (n : ℝ) ≤ multiDepotRadialCost S k V := by
      rw [multiDepotRadialCost_eq]
      have h1 : 2 / (K₀ : ℝ) ≤ 2 / (k : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hk_pos hk_le_K0
      calc (μRad / (K₀ : ℝ)) * (n : ℝ)
          = (2 / (K₀ : ℝ)) * ((μRad / 2) * (n : ℝ)) := by ring
        _ ≤ (2 / (k : ℝ)) * (∑ x ∈ V, nearestDepotDist S x) :=
            mul_le_mul h1 hrad_sum (by positivity) (by positivity)
    have hopt_lin : (μRad / (K₀ : ℝ)) * (n : ℝ) ≤ multiDepotCvrpOpt S k V :=
      hrad_lin.trans (multiDepotCvrpOpt_ge_radialCost hS hk1 V)
    have hN5 : Nat.ceil ((α * (tspBeta + 3 * eps) * (K₀ : ℝ) / (915 / 1000 * μRad)) ^ 2) + 1 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hn
    have hsmall_n : α * (tspBeta + 3 * eps) * Real.sqrt (n : ℝ) ≤
        (915 / 1000 : ℝ) * ((μRad / (K₀ : ℝ)) * (n : ℝ)) := by
      have hden_pos : 0 < (915 / 1000 : ℝ) * μRad := by positivity
      have hnum_nn : 0 ≤ α * (tspBeta + 3 * eps) * (K₀ : ℝ) := by
        have : 0 < tspBeta := by linarith
        positivity
      have hsq : (α * (tspBeta + 3 * eps) * (K₀ : ℝ) / ((915 / 1000 : ℝ) * μRad)) ^ 2 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast
          (by omega : Nat.ceil ((α * (tspBeta + 3 * eps) * (K₀ : ℝ) /
            (915 / 1000 * μRad)) ^ 2) ≤ n))
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (div_nonneg hnum_nn (le_of_lt hden_pos))] at h1
      have h2 := (div_le_iff₀ hden_pos).mp h1
      have hK0R : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK0_pos
      have h3 : α * (tspBeta + 3 * eps) ≤
          (915 / 1000 : ℝ) * (μRad / (K₀ : ℝ)) * Real.sqrt (n : ℝ) := by
        rw [show (915 / 1000 : ℝ) * (μRad / (K₀ : ℝ)) * Real.sqrt (n : ℝ) =
            ((915 / 1000 : ℝ) * μRad * Real.sqrt (n : ℝ)) / (K₀ : ℝ) by ring,
          le_div_iff₀ hK0R]
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hsq_pos)
      have hsq_mul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      calc α * (tspBeta + 3 * eps) * Real.sqrt (n : ℝ)
          ≤ (915 / 1000 : ℝ) * (μRad / (K₀ : ℝ)) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := h4
        _ = (915 / 1000 : ℝ) * (μRad / (K₀ : ℝ)) *
              (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = (915 / 1000 : ℝ) * ((μRad / (K₀ : ℝ)) * (n : ℝ)) := by rw [hsq_mul]; ring
    have hopt_rad_le : multiDepotRadialCost S k V ≤ multiDepotCvrpOpt S k V :=
      multiDepotCvrpOpt_ge_radialCost hS hk1 V
    nlinarith [hbdo8.2, hsum_tours_le, hsmall_n, hopt_lin, hopt_rad_le, hopt_pos, hα]

/-- **Theorem `thm:better-ratio`** (`main.tex` lines 141–148): for any depot `O ∈ ℝ²` and any
constant `α ≥ 1`, asymptotically almost surely for `n` i.i.d. uniform random points `V` in
`[0, 1]²`, simultaneously for every capacity `1 ≤ k ≤ n` and every `α`-approximate traveling
salesman tour `c` on `V ∪ {O}`, the optimal CVRP cost is strictly positive and
`itpCost O k c / cvrpOpt O k V ≤ 0.915 + α`. -/
theorem itp_approx_ratio_upper_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare)
    (O : Plane) {α : ℝ} (hα : 1 ≤ α) :
    EventAAS P (fun n ↦ { ω |
      ∀ (k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (c : List Plane), IsTSPTour (sampleFinset X n ω) c →
          depotTourCost O c ≤ α * tspCost (insert O (sampleFinset X n ω)) →
          0 < cvrpOpt O k (sampleFinset X n ω) ∧
          itpCost O k c / cvrpOpt O k (sampleFinset X n ω) ≤ (915 / 1000 : ℝ) + α }) := by
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  refine (multiDepot_itp_approx_ratio_upper_bound hX (Finset.singleton_nonempty O) hα).mono ?_
  refine Eventually.of_forall fun n ω hω k hk1 hkn c hc happrox ↦ ?_
  have hassign : IsClosestDepotAssignment ({O} : Finset Plane) (sampleFinset X n ω) (fun _ ↦ O) :=
    isClosestDepotAssignment_iff.mpr fun x _ ↦
      ⟨Finset.mem_singleton_self O, (nearestDepotDist_singleton O x).symm⟩
  have htours : ∀ O' ∈ ({O} : Finset Plane),
      IsTSPTour ((sampleFinset X n ω).filter (fun _ ↦ O = O')) c ∧
      depotTourCost O' c ≤
        α * tspCost (insert O' ((sampleFinset X n ω).filter (fun _ ↦ O = O'))) := by
    intro O' hO'
    rcases Finset.mem_singleton.mp hO' with rfl
    simpa only [Finset.filter_true] using ⟨hc, happrox⟩
  have hres := hω k hk1 hkn (fun _ ↦ O) hassign (fun _ ↦ c) htours
  rw [multiDepotCvrpOpt_singleton, multiDepotItpCost_eq, Finset.sum_singleton] at hres
  exact hres

end UpperBoundRatio

end Papers.arxiv_2109_06958

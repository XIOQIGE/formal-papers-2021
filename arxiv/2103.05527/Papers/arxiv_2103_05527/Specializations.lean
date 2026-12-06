module

/- Source paper attribution (adapted work):
   Adapted from: Rasoul Abazari, "Statistical convergence in g-metric spaces",
   arXiv:2103.05527 (2021-02-26), https://arxiv.org/abs/2103.05527.
   Copyright (c) 2021 Rasoul Abazari, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.Basic
public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.TupleDensity
public import PaperLib.Topology.MetricSpace.GMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.GMetricSpace.Convergence
public import PaperLib.Topology.MetricSpace.GMetricSpace.MustafaSimsConvergence
public import PaperLib.Topology.MetricSpace.GMetricSpace.SymmetricGMetric
public import Papers.arxiv_2103_05527.Preliminaries
public import Papers.arxiv_2103_05527.MainResults

import Mathlib.Data.Nat.Nth
import Mathlib.Tactic

/-!
# Section 3 Specializations for Statistical Convergence in $g$-Metric Spaces

This module formalizes Section 3 of Rasoul Abazari, *Statistical convergence in $g$-metric
spaces* (`arXiv:2103.05527v1`, `main.tex` Section 3, lines 382–385),
together with statistical completeness on real supremum $g$-metric spaces and joint
intended-domain witnesses:

1. **Metric and order-$1$ specializations**
   (`Papers.arxiv_2103_05527.supDist_statisticallyConvergent_iff`,
   `Papers.arxiv_2103_05527.supDist_statisticallyCauchy_iff`,
   `Papers.arxiv_2103_05527.metricSpace_statisticallyConvergent_iff`,
   `Papers.arxiv_2103_05527.metricSpace_statisticallyCauchy_iff`,
   `Papers.arxiv_2103_05527.metricSpace_statisticallyComplete_iff`,
   `Papers.arxiv_2103_05527.isStatisticallyConvergentTo_one_iff`).
2. **Real-line statistical completeness**
   (`Papers.arxiv_2103_05527.isStatisticallyComplete_supDist_real`).
3. **General Mustafa–Sims $G$-metric specializations (without symmetry)**
   (`Papers.arxiv_2103_05527.mustafaSims_convergesTo_iff`,
   `Papers.arxiv_2103_05527.mustafaSims_isCauchySeq_iff`,
   `Papers.arxiv_2103_05527.mustafaSims_isComplete_iff`,
   `Papers.arxiv_2103_05527.mustafaSims_isStatisticallyConvergentTo_iff_metric`,
   `Papers.arxiv_2103_05527.mustafaSims_isStatisticallyCauchy_iff_metric`,
   `Papers.arxiv_2103_05527.mustafaSims_isStatisticallyConvergentTo_of_convergesTo`,
   `Papers.arxiv_2103_05527.mustafaSims_isStatisticallyConvergentTo_unique`,
   `Papers.arxiv_2103_05527.mustafaSims_statisticallyConvergent_tfae`,
   `Papers.arxiv_2103_05527.mustafaSims_statisticallyConvergent_tfae_tuple`,
   `Papers.arxiv_2103_05527.mustafaSims_exists_convergent_subseq_of_isStatisticallyConvergentTo`,
   `Papers.arxiv_2103_05527.mustafaSims_isStatisticallyCauchy_of_isStatisticallyConvergentTo`,
   `Papers.arxiv_2103_05527.mustafaSims_isComplete_of_isStatisticallyComplete`).
4. **Symmetric Mustafa–Sims $G$-metric ($l = 2$) specializations**
   (`Papers.arxiv_2103_05527.isStatisticallyConvergentTo_of_convergesTo_of_symm`,
   `Papers.arxiv_2103_05527.isStatisticallyConvergentTo_unique_of_symm`,
   `Papers.arxiv_2103_05527.statisticallyConvergent_tfae_of_symm`,
   `Papers.arxiv_2103_05527.statisticallyConvergent_tfae_tuple_of_symm`,
   `Papers.arxiv_2103_05527.exists_convergent_subseq_of_isStatisticallyConvergentTo_of_symm`,
   `Papers.arxiv_2103_05527.isStatisticallyCauchy_of_isStatisticallyConvergentTo_of_symm`,
   `Papers.arxiv_2103_05527.isComplete_of_isStatisticallyComplete_of_symm`,
   `Papers.arxiv_2103_05527.isStatisticallyComplete_realMaxThreeMetric`).
5. **Joint intended-domain witnesses** (`Papers.arxiv_2103_05527.intended_domain_joint_witness`,
   `Papers.arxiv_2103_05527.intended_domain_symm_gmetric_witness`,
   `Papers.arxiv_2103_05527.intended_domain_asym_mustafaSims_witness`).
-/

public section

namespace Papers.arxiv_2103_05527

open PaperLib
open Filter Set GMetric ProbabilityTheory
open scoped Topology

/-! ### Metric Space and Order-1 Specializations -/

section MetricSpecializations

/-- For any metric space `X` and `1 ≤ l`, statistical $g$-convergence with respect to
`GMetric.supDist l` coincides with classical statistical convergence
`Filter.IsStatisticallyConvergentTo`. -/
theorem supDist_statisticallyConvergent_iff {X : Type*} [MetricSpace X] {l : ℕ} (hl : 1 ≤ l)
    {xseq : ℕ → X} {x : X} :
    IsStatisticallyConvergentTo (supDist (X := X) l) xseq x ↔
      Filter.IsStatisticallyConvergentTo xseq x := by
  rw [isStatisticallyConvergentTo_iff_asymptoticDensity (isGMetric_supDist hl),
    Filter.isStatisticallyConvergentTo_iff]
  refine forall₂_congr fun ε _ ↦ iff_of_eq (congrArg (fun S ↦
    ProbabilityTheory.HasAsymptoticDensity S 1) ?_)
  ext k
  simp only [Set.mem_ofPred_eq, supDist_pairVec hl, dist_comm]

/-- For any metric space `X` and `1 ≤ l`, statistical $g$-Cauchyness with respect to
`GMetric.supDist l` coincides with classical statistical Cauchyness
`Filter.IsStatisticallyCauchy`. -/
theorem supDist_statisticallyCauchy_iff {X : Type*} [MetricSpace X] {l : ℕ} (hl : 1 ≤ l)
    {xseq : ℕ → X} :
    IsStatisticallyCauchy (supDist (X := X) l) xseq ↔
      Filter.IsStatisticallyCauchy xseq := by
  have hg := isGMetric_supDist (X := X) hl
  rw [isStatisticallyCauchy_iff_toMetricSpace hg,
    @Filter.isStatisticallyCauchy_iff X hg.toMetricSpace.toPseudoMetricSpace,
    Filter.isStatisticallyCauchy_iff]
  refine forall₂_congr fun ε _ ↦ exists_congr fun i₀ ↦
    iff_of_eq (congrArg (fun S ↦ ProbabilityTheory.HasAsymptoticDensity S 1) ?_)
  ext k
  have hdist : @Dist.dist X hg.toMetricSpace.toDist (xseq k) (xseq i₀) =
      dist (xseq k) (xseq i₀) := by
    rw [hg.toMetricSpace_dist, inducedDist_apply, supDist_pairVec hl]
  simp only [Set.mem_ofPred_eq, hdist]

/-- At order $l = 1$, statistical $g$-convergence for the metric distance
`fun v : Fin 2 → X ↦ dist (v 0) (v 1)` coincides with classical statistical convergence. -/
theorem metricSpace_statisticallyConvergent_iff {X : Type*} [MetricSpace X]
    {xseq : ℕ → X} {x : X} :
    IsStatisticallyConvergentTo (fun v : Fin 2 → X ↦ dist (v 0) (v 1)) xseq x ↔
      Filter.IsStatisticallyConvergentTo xseq x := by
  have hfn : (fun v : Fin 2 → X ↦ dist (v 0) (v 1)) = supDist (X := X) 1 := by
    funext v
    exact (supDist_one_eq v).symm
  rw [hfn]
  exact supDist_statisticallyConvergent_iff (X := X) le_rfl

/-- At order $l = 1$, statistical $g$-Cauchyness for the metric distance
`fun v : Fin 2 → X ↦ dist (v 0) (v 1)` coincides with classical statistical Cauchyness. -/
theorem metricSpace_statisticallyCauchy_iff {X : Type*} [MetricSpace X] {xseq : ℕ → X} :
    IsStatisticallyCauchy (fun v : Fin 2 → X ↦ dist (v 0) (v 1)) xseq ↔
      Filter.IsStatisticallyCauchy xseq := by
  have hfn : (fun v : Fin 2 → X ↦ dist (v 0) (v 1)) = supDist (X := X) 1 := by
    funext v
    exact (supDist_one_eq v).symm
  rw [hfn]
  exact supDist_statisticallyCauchy_iff (X := X) le_rfl

/-- At order $l = 1$, statistical $g$-completeness for the metric distance
`fun v : Fin 2 → X ↦ dist (v 0) (v 1)` coincides with classical statistical completeness. -/
theorem metricSpace_statisticallyComplete_iff {X : Type*} [MetricSpace X] :
    IsStatisticallyComplete (fun v : Fin 2 → X ↦ dist (v 0) (v 1)) ↔
      ∀ xseq : ℕ → X, Filter.IsStatisticallyCauchy xseq →
        ∃ x : X, Filter.IsStatisticallyConvergentTo xseq x := by
  rw [isStatisticallyComplete_iff]
  refine forall_congr' fun xseq ↦ imp_congr metricSpace_statisticallyCauchy_iff
    (exists_congr fun x ↦ metricSpace_statisticallyConvergent_iff)

/-- On $\mathbb{R}$, statistical convergence with respect to `GMetric.supDist 1` coincides with
classical statistical convergence. -/
theorem isStatisticallyConvergentTo_one_iff {xseq : ℕ → ℝ} {x : ℝ} :
    IsStatisticallyConvergentTo (supDist (X := ℝ) 1) xseq x ↔
      Filter.IsStatisticallyConvergentTo xseq x :=
  supDist_statisticallyConvergent_iff le_rfl

end MetricSpecializations

/-! ### Statistical Completeness on Real Supremum Spaces -/

section RealCompleteness

private theorem exists_isStatisticallyConvergentTo_of_isStatisticallyCauchy
    {X : Type*} [MetricSpace X] [CompleteSpace X] {xseq : ℕ → X}
    (hx : Filter.IsStatisticallyCauchy xseq) :
    ∃ x : X, Filter.IsStatisticallyConvergentTo xseq x := by
  have hex : ∀ m : ℕ, ∃ p : ℕ, ProbabilityTheory.HasAsymptoticDensity
      {k : ℕ | dist (xseq k) (xseq p) < (1 / 2 : ℝ) ^ (m + 1)} 1 :=
    fun m ↦ Filter.isStatisticallyCauchy_iff.mp hx ((1 / 2 : ℝ) ^ (m + 1)) (by positivity)
  choose p hp using hex
  let S : ℕ → Set ℕ := fun m ↦ {k : ℕ | dist (xseq k) (xseq (p m)) < (1 / 2 : ℝ) ^ (m + 1)}
  have hI : ∀ n : ℕ, ProbabilityTheory.HasAsymptoticDensity
      (⋂ m ∈ Finset.range (n + 1), S m) 1 :=
    fun n ↦ ProbabilityTheory.HasAsymptoticDensity.biInter_one (Finset.range (n + 1))
      fun m _ ↦ hp m
  have hInonempty : ∀ n : ℕ, (⋂ m ∈ Finset.range (n + 1), S m).Nonempty :=
    fun n ↦ ((hI n).infinite_of_pos one_pos).nonempty
  choose q hq using hInonempty
  have hq_mem : ∀ {m n : ℕ}, m ≤ n →
      dist (xseq (q n)) (xseq (p m)) < (1 / 2 : ℝ) ^ (m + 1) :=
    fun hmn ↦ Set.mem_iInter₂.mp (hq _) _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))
  have hpow_zero : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hcauchy : CauchySeq (fun n ↦ xseq (q n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow_zero.eventually (gt_mem_nhds hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    calc dist (xseq (q m)) (xseq (q n))
        ≤ dist (xseq (q m)) (xseq (p N)) + dist (xseq (p N)) (xseq (q n)) :=
          dist_triangle _ _ _
      _ = dist (xseq (q m)) (xseq (p N)) + dist (xseq (q n)) (xseq (p N)) := by
          rw [dist_comm (xseq (p N)) (xseq (q n))]
      _ < (1 / 2 : ℝ) ^ (N + 1) + (1 / 2 : ℝ) ^ (N + 1) :=
          add_lt_add (hq_mem hm) (hq_mem hn)
      _ = (1 / 2 : ℝ) ^ N := by ring
      _ < ε := hN N le_rfl
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨a, Filter.isStatisticallyConvergentTo_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hpow_zero.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (half_pos hε)
  let n : ℕ := max m N₁
  have hqn_pm : dist (xseq (q n)) (xseq (p m)) < (1 / 2 : ℝ) ^ (m + 1) :=
    hq_mem (le_max_left m N₁)
  have hqn_a : dist (xseq (q n)) a < ε / 2 := hN₁ n (le_max_right m N₁)
  have hpow_lt : (1 / 2 : ℝ) ^ m < ε / 2 := hm m le_rfl
  refine (hp m).mono_one fun k hk ↦ ?_
  rw [Set.mem_ofPred_eq] at hk ⊢
  calc dist (xseq k) a
      ≤ dist (xseq k) (xseq (p m)) + dist (xseq (p m)) (xseq (q n)) + dist (xseq (q n)) a :=
        dist_triangle4 _ _ _ _
    _ = dist (xseq k) (xseq (p m)) + dist (xseq (q n)) (xseq (p m)) + dist (xseq (q n)) a := by
        rw [dist_comm (xseq (p m)) (xseq (q n))]
    _ < (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) + ε / 2 :=
        add_lt_add (add_lt_add hk hqn_pm) hqn_a
    _ = (1 / 2 : ℝ) ^ m + ε / 2 := by ring
    _ < ε := by linarith

/-- For every order `1 ≤ l`, `(ℝ, GMetric.supDist l)` is statistically complete. -/
theorem isStatisticallyComplete_supDist_real {l : ℕ} (hl : 1 ≤ l) :
    IsStatisticallyComplete (supDist (X := ℝ) l) := by
  intro xseq hx
  obtain ⟨x, hx_conv⟩ := exists_isStatisticallyConvergentTo_of_isStatisticallyCauchy
    ((supDist_statisticallyCauchy_iff hl).mp hx)
  exact ⟨x, (supDist_statisticallyConvergent_iff hl).mpr hx_conv⟩

end RealCompleteness

/-! ### General Mustafa–Sims $G$-Metric Specializations -/

section GeneralMustafaSimsSpecializations

private lemma mustafaSims_le_add_dist {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (x y z : X) :
    G x y z ≤ mustafaSimsDist G x y + mustafaSimsDist G x z := by
  have h1 : G x y z ≤ G y x x + G x x z :=
    (hG.symm_yxz x y z).le.trans (hG.rect_ineq y x z x)
  have h2 : G y x x ≤ mustafaSimsDist G x y := by
    rw [mustafaSimsDist_apply]
    linarith [hG.nonneg x y y]
  have h3 : G x x z ≤ mustafaSimsDist G x z := by
    rw [hG.symm_zxy x x z, mustafaSimsDist_apply]
    linarith [hG.nonneg x z z]
  linarith

private lemma mustafaSimsDist_le_three_mul_triple_left {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (x y z : X) :
    mustafaSimsDist G x y ≤ 3 * G x y z := by
  by_cases hyz : y = z
  · subst hyz
    exact hG.mustafaSimsDist_le_three_mul x y
  · have hle : G y x x ≤ G x y z := by
      rw [← hG.symm_zxy x x y]
      exact hG.le_of_ne (Ne.symm hyz)
    have hdist : mustafaSimsDist G x y ≤ 3 * G y x x := by
      rw [mustafaSimsDist_comm]
      exact hG.mustafaSimsDist_le_three_mul y x
    linarith

private lemma mustafaSimsDist_le_three_mul_triple_right {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (x y z : X) :
    mustafaSimsDist G x z ≤ 3 * G x y z := by
  rw [hG.symm_xzy x y z]
  exact mustafaSimsDist_le_three_mul_triple_left hG x z y

/-- For any Mustafa–Sims $G$-metric `G`, order-$2$ convergence with respect to
`(v : Fin 3 → X) ↦ G (v 0) (v 1) (v 2)` coincides with `GMetric.MustafaSimsConvergesTo`. -/
theorem mustafaSims_convergesTo_iff {X : Type*} {G : X → X → X → ℝ}
    {xseq : ℕ → X} {x : X} :
    ConvergesTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x ↔
      MustafaSimsConvergesTo G xseq x := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    have hf : ∀ j : Fin 2, N ≤ (![m, n] : Fin 2 → ℕ) j := Fin.forall_fin_two.mpr ⟨hm, hn⟩
    have hcall := hN ![m, n] hf
    dsimp only at hcall
    have h0 : consVec x (xseq ∘ ![m, n]) 0 = x := rfl
    have h1 : consVec x (xseq ∘ ![m, n]) 1 = xseq m := rfl
    have h2 : consVec x (xseq ∘ ![m, n]) 2 = xseq n := rfl
    rwa [h0, h1, h2] at hcall
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun f hf ↦ ?_⟩
    dsimp only
    have h0 : consVec x (xseq ∘ f) 0 = x := rfl
    have h1 : consVec x (xseq ∘ f) 1 = xseq (f 0) := rfl
    have h2 : consVec x (xseq ∘ f) 2 = xseq (f 1) := rfl
    rw [h0, h1, h2]
    exact hN (f 0) (f 1) (hf 0) (hf 1)

/-- For any Mustafa–Sims $G$-metric `G`, order-$2$ Cauchyness with respect to
`(v : Fin 3 → X) ↦ G (v 0) (v 1) (v 2)` coincides with `GMetric.IsMustafaSimsCauchySeq`. -/
theorem mustafaSims_isCauchySeq_iff {X : Type*} {G : X → X → X → ℝ} {xseq : ℕ → X} :
    IsCauchySeq (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq ↔
      IsMustafaSimsCauchySeq G xseq := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n m l hn hm hl ↦ ?_⟩
    have hf : ∀ j : Fin 3, N ≤ (![n, m, l] : Fin 3 → ℕ) j := by
      intro j
      fin_cases j <;> assumption
    exact hN ![n, m, l] hf
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun f hf ↦ ?_⟩
    exact hN (f 0) (f 1) (f 2) (hf 0) (hf 1) (hf 2)

/-- For any Mustafa–Sims $G$-metric `G`, order-$2$ completeness with respect to
`(v : Fin 3 → X) ↦ G (v 0) (v 1) (v 2)` coincides with `GMetric.IsMustafaSimsComplete`. -/
theorem mustafaSims_isComplete_iff {X : Type*} {G : X → X → X → ℝ} :
    IsComplete (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) ↔
      IsMustafaSimsComplete G := by
  simp only [isComplete_iff, isMustafaSimsComplete_iff, mustafaSims_isCauchySeq_iff,
    mustafaSims_convergesTo_iff]

/-- In any (possibly asymmetric) Mustafa–Sims $G$-metric space, statistical $G$-convergence
coincides with classical 1D statistical convergence in the induced metric space
`hG.toMustafaSimsMetricSpace`. -/
theorem mustafaSims_isStatisticallyConvergentTo_iff_metric
    {X : Type*} {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    {xseq : ℕ → X} {x : X} :
    IsStatisticallyConvergentTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x ↔
      @Filter.IsStatisticallyConvergentTo X hG.toMustafaSimsMetricSpace.toPseudoMetricSpace
        xseq x := by
  let instM : MetricSpace X := hG.toMustafaSimsMetricSpace
  rw [isStatisticallyConvergentTo_iff, Filter.isStatisticallyConvergentTo_iff]
  constructor
  · intro h ε hε
    refine (ProbabilityTheory.hasTupleDensity_pi_univ_one_iff (by omega : 1 ≤ 2)).mp ?_
    refine ProbabilityTheory.HasTupleDensity.mono_one (fun v hv ↦ ?_) (h (ε / 3) (by positivity))
    rw [Set.mem_ofPred_eq] at hv
    have h0 : consVec x (xseq ∘ v) 0 = x := rfl
    have h1 : consVec x (xseq ∘ v) 1 = xseq (v 0) := rfl
    have h2 : consVec x (xseq ∘ v) 2 = xseq (v 1) := rfl
    rw [h0, h1, h2] at hv
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq]
    intro j
    fin_cases j
    · change @Dist.dist X instM.toDist (xseq (v 0)) x < ε
      have hdist_eq : @Dist.dist X instM.toDist (xseq (v 0)) x =
          mustafaSimsDist G x (xseq (v 0)) := mustafaSimsDist_comm G (xseq (v 0)) x
      rw [hdist_eq]
      exact (mustafaSimsDist_le_three_mul_triple_left hG x (xseq (v 0)) (xseq (v 1))).trans_lt
        (by linarith)
    · change @Dist.dist X instM.toDist (xseq (v 1)) x < ε
      have hdist_eq : @Dist.dist X instM.toDist (xseq (v 1)) x =
          mustafaSimsDist G x (xseq (v 1)) := mustafaSimsDist_comm G (xseq (v 1)) x
      rw [hdist_eq]
      exact (mustafaSimsDist_le_three_mul_triple_right hG x (xseq (v 0)) (xseq (v 1))).trans_lt
        (by linarith)
  · intro h ε hε
    have hpi : ProbabilityTheory.HasTupleDensity 2
        (Set.pi Set.univ fun _ : Fin 2 ↦
          {k : ℕ | @Dist.dist X instM.toDist (xseq k) x < ε / 2}) 1 :=
      (ProbabilityTheory.hasTupleDensity_pi_univ_one_iff (by omega : 1 ≤ 2)).mpr
        (h (ε / 2) (by positivity))
    refine ProbabilityTheory.HasTupleDensity.mono_one (fun v hv ↦ ?_) hpi
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at hv ⊢
    have h0' : consVec x (xseq ∘ v) 0 = x := rfl
    have h1' : consVec x (xseq ∘ v) 1 = xseq (v 0) := rfl
    have h2' : consVec x (xseq ∘ v) 2 = xseq (v 1) := rfl
    rw [h0', h1', h2']
    have h0 : mustafaSimsDist G x (xseq (v 0)) < ε / 2 := by
      have hd := hv 0
      rwa [hG.toMustafaSimsMetricSpace_dist, mustafaSimsDist_comm] at hd
    have h1 : mustafaSimsDist G x (xseq (v 1)) < ε / 2 := by
      have hd := hv 1
      rwa [hG.toMustafaSimsMetricSpace_dist, mustafaSimsDist_comm] at hd
    exact (mustafaSims_le_add_dist hG x (xseq (v 0)) (xseq (v 1))).trans_lt (by linarith)

/-- In any (possibly asymmetric) Mustafa–Sims $G$-metric space, statistical $G$-Cauchyness coincides
with classical 1D statistical Cauchyness in the induced metric space
`hG.toMustafaSimsMetricSpace`. -/
theorem mustafaSims_isStatisticallyCauchy_iff_metric
    {X : Type*} {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G) {xseq : ℕ → X} :
    IsStatisticallyCauchy (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq ↔
      @Filter.IsStatisticallyCauchy X hG.toMustafaSimsMetricSpace.toPseudoMetricSpace xseq := by
  let instM : MetricSpace X := hG.toMustafaSimsMetricSpace
  rw [isStatisticallyCauchy_iff, Filter.isStatisticallyCauchy_iff]
  constructor
  · intro h ε hε
    rcases h (ε / 3) (by positivity) with ⟨i₀, hi₀⟩
    refine ⟨i₀, (ProbabilityTheory.hasTupleDensity_pi_univ_one_iff (by omega : 1 ≤ 2)).mp ?_⟩
    refine ProbabilityTheory.HasTupleDensity.mono_one (fun v hv ↦ ?_) hi₀
    rw [Set.mem_ofPred_eq] at hv
    have h0 : consVec (xseq i₀) (xseq ∘ v) 0 = xseq i₀ := rfl
    have h1 : consVec (xseq i₀) (xseq ∘ v) 1 = xseq (v 0) := rfl
    have h2 : consVec (xseq i₀) (xseq ∘ v) 2 = xseq (v 1) := rfl
    rw [h0, h1, h2] at hv
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq]
    intro j
    fin_cases j
    · change @Dist.dist X instM.toDist (xseq (v 0)) (xseq i₀) < ε
      have hdist_eq : @Dist.dist X instM.toDist (xseq (v 0)) (xseq i₀) =
          mustafaSimsDist G (xseq i₀) (xseq (v 0)) :=
        mustafaSimsDist_comm G (xseq (v 0)) (xseq i₀)
      rw [hdist_eq]
      exact (mustafaSimsDist_le_three_mul_triple_left hG
        (xseq i₀) (xseq (v 0)) (xseq (v 1))).trans_lt (by linarith)
    · change @Dist.dist X instM.toDist (xseq (v 1)) (xseq i₀) < ε
      have hdist_eq : @Dist.dist X instM.toDist (xseq (v 1)) (xseq i₀) =
          mustafaSimsDist G (xseq i₀) (xseq (v 1)) :=
        mustafaSimsDist_comm G (xseq (v 1)) (xseq i₀)
      rw [hdist_eq]
      exact (mustafaSimsDist_le_three_mul_triple_right hG
        (xseq i₀) (xseq (v 0)) (xseq (v 1))).trans_lt (by linarith)
  · intro h ε hε
    rcases h (ε / 2) (by positivity) with ⟨i₀, hi₀⟩
    refine ⟨i₀, ProbabilityTheory.HasTupleDensity.mono_one (fun v hv ↦ ?_)
      ((ProbabilityTheory.hasTupleDensity_pi_univ_one_iff (by omega : 1 ≤ 2)).mpr hi₀)⟩
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at hv ⊢
    have h0' : consVec (xseq i₀) (xseq ∘ v) 0 = xseq i₀ := rfl
    have h1' : consVec (xseq i₀) (xseq ∘ v) 1 = xseq (v 0) := rfl
    have h2' : consVec (xseq i₀) (xseq ∘ v) 2 = xseq (v 1) := rfl
    rw [h0', h1', h2']
    have h0 : mustafaSimsDist G (xseq i₀) (xseq (v 0)) < ε / 2 := by
      have hd := hv 0
      rwa [hG.toMustafaSimsMetricSpace_dist, mustafaSimsDist_comm] at hd
    have h1 : mustafaSimsDist G (xseq i₀) (xseq (v 1)) < ε / 2 := by
      have hd := hv 1
      rwa [hG.toMustafaSimsMetricSpace_dist, mustafaSimsDist_comm] at hd
    exact (mustafaSims_le_add_dist hG (xseq i₀) (xseq (v 0)) (xseq (v 1))).trans_lt (by linarith)

/-- In any (possibly asymmetric) Mustafa–Sims $G$-metric space, ordinary convergence implies
statistical convergence to the same limit. -/
theorem mustafaSims_isStatisticallyConvergentTo_of_convergesTo
    {X : Type*} {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    {xseq : ℕ → X} {x : X}
    (hx : ConvergesTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x) :
    IsStatisticallyConvergentTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x := by
  let instM : MetricSpace X := hG.toMustafaSimsMetricSpace
  exact (mustafaSims_isStatisticallyConvergentTo_iff_metric hG).mpr
    (@Filter.Tendsto.isStatisticallyConvergentTo X instM.toPseudoMetricSpace xseq x
      (hG.mustafaSimsConvergesTo_iff_tendsto_metric.mp (mustafaSims_convergesTo_iff.mp hx)))

/-- In any (possibly asymmetric) Mustafa–Sims $G$-metric space, statistical limits are unique. -/
theorem mustafaSims_isStatisticallyConvergentTo_unique
    {X : Type*} {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    {xseq : ℕ → X} {x y : X}
    (hx : IsStatisticallyConvergentTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x)
    (hy : IsStatisticallyConvergentTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq y) :
    x = y :=
  @Filter.IsStatisticallyConvergentTo.unique X hG.toMustafaSimsMetricSpace xseq x y
    ((mustafaSims_isStatisticallyConvergentTo_iff_metric hG).mp hx)
    ((mustafaSims_isStatisticallyConvergentTo_iff_metric hG).mp hy)

/-- Four-way Fast–Fridy characterization of statistical convergence in any (possibly asymmetric)
Mustafa–Sims $G$-metric space using one-dimensional asymptotic density for agreement indices. -/
theorem mustafaSims_statisticallyConvergent_tfae
    {X : Type*} {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G) (xseq : ℕ → X) :
    List.TFAE
      [∃ x : X, IsStatisticallyConvergentTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x,
       ∃ yseq : ℕ → X,
         (∃ x : X, ConvergesTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) yseq x) ∧
           ProbabilityTheory.HasAsymptoticDensity {n : ℕ | xseq n = yseq n} 1,
       ∃ φ : ℕ → ℕ, IsStatisticallyDenseSubseq 2 φ ∧
         ∃ x : X, ConvergesTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) (xseq ∘ φ) x,
       ∃ φ : ℕ → ℕ, IsStatisticallyDenseSubseq 2 φ ∧
         ∃ x : X, IsStatisticallyConvergentTo
           (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) (xseq ∘ φ) x] := by
  let instM : MetricSpace X := hG.toMustafaSimsMetricSpace
  tfae_have 1 → 2 := by
    rintro ⟨x, hx⟩
    obtain ⟨yseq, hy_tend, hdens⟩ :=
      @Filter.IsStatisticallyConvergentTo.exists_tendsto_eq_density_one
        X instM.toPseudoMetricSpace xseq x
        ((mustafaSims_isStatisticallyConvergentTo_iff_metric hG).mp hx)
    exact ⟨yseq, ⟨x, mustafaSims_convergesTo_iff.mpr
      (hG.mustafaSimsConvergesTo_iff_tendsto_metric.mpr hy_tend)⟩, hdens⟩
  tfae_have 2 → 3 := by
    rintro ⟨yseq, ⟨x, hy⟩, hdens⟩
    have hinf : {n : ℕ | xseq n = yseq n}.Infinite := hdens.infinite_of_pos one_pos
    let φ : ℕ → ℕ := Nat.nth (· ∈ {n : ℕ | xseq n = yseq n})
    have hφ_mono : StrictMono φ := Nat.nth_strictMono hinf
    have hφ_range : Set.range φ = {n : ℕ | xseq n = yseq n} := Nat.range_nth_of_infinite hinf
    have hφ_dense : IsStatisticallyDenseSet 2 (Set.range φ) := by
      rw [hφ_range, isStatisticallyDenseSet_iff_hasAsymptoticDensity (by omega)]
      exact hdens
    have heq : xseq ∘ φ = yseq ∘ φ := by
      ext k
      have hmem : φ k ∈ {n : ℕ | xseq n = yseq n} := hφ_range ▸ ⟨k, rfl⟩
      exact hmem
    refine ⟨φ, isStatisticallyDenseSubseq_iff.mpr ⟨hφ_mono, hφ_dense⟩, x, ?_⟩
    rw [heq, mustafaSims_convergesTo_iff]
    exact (hG.mustafaSimsConvergesTo_iff_tendsto_metric.mpr
      ((hG.mustafaSimsConvergesTo_iff_tendsto_metric.mp
        (mustafaSims_convergesTo_iff.mp hy)).comp hφ_mono.tendsto_atTop))
  tfae_have 3 → 4 := by
    rintro ⟨φ, hφ, x, hx⟩
    exact ⟨φ, hφ, x, mustafaSims_isStatisticallyConvergentTo_of_convergesTo hG hx⟩
  tfae_have 4 → 1 := by
    rintro ⟨φ, hφ, x, hx⟩
    obtain ⟨hφ_mono, hφ_dense⟩ := isStatisticallyDenseSubseq_iff.mp hφ
    have hφd : ProbabilityTheory.HasAsymptoticDensity (Set.range φ) 1 :=
      (isStatisticallyDenseSet_iff_hasAsymptoticDensity (by omega)).mp hφ_dense
    refine ⟨x, isStatisticallyConvergentTo_iff.mpr fun ε hε ↦ ?_⟩
    exact ProbabilityTheory.HasTupleDensity.of_comp_strictMono_of_density_one hφ_mono hφd
      (isStatisticallyConvergentTo_iff.mp hx ε hε)
  tfae_finish

/-- Four-way Fast–Fridy characterization of statistical convergence in any (possibly asymmetric)
Mustafa–Sims $G$-metric space using zero $2$-tuple density for disagreement pairs. -/
theorem mustafaSims_statisticallyConvergent_tfae_tuple
    {X : Type*} {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G) (xseq : ℕ → X) :
    List.TFAE
      [∃ x : X, IsStatisticallyConvergentTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x,
       ∃ yseq : ℕ → X,
         (∃ x : X, ConvergesTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) yseq x) ∧
           ProbabilityTheory.HasTupleDensity 2
             {v : Fin 2 → ℕ | ∃ j, xseq (v j) ≠ yseq (v j)} 0,
       ∃ φ : ℕ → ℕ, IsStatisticallyDenseSubseq 2 φ ∧
         ∃ x : X, ConvergesTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) (xseq ∘ φ) x,
       ∃ φ : ℕ → ℕ, IsStatisticallyDenseSubseq 2 φ ∧
         ∃ x : X, IsStatisticallyConvergentTo
           (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) (xseq ∘ φ) x] := by
  let g : (Fin 3 → X) → ℝ := fun v ↦ G (v 0) (v 1) (v 2)
  have hbase := mustafaSims_statisticallyConvergent_tfae hG xseq
  have h2iff := exists_convergent_eq_tupleDensity_one_iff (by omega : 1 ≤ 2) g xseq
  have hzero_iff :
      (∃ yseq : ℕ → X, (∃ x : X, ConvergesTo g yseq x) ∧
          ProbabilityTheory.HasAsymptoticDensity {n : ℕ | xseq n = yseq n} 1) ↔
        ∃ yseq : ℕ → X, (∃ x : X, ConvergesTo g yseq x) ∧
          ProbabilityTheory.HasTupleDensity 2
            {v : Fin 2 → ℕ | ∃ j, xseq (v j) ≠ yseq (v j)} 0 := by
    rw [h2iff]
    refine exists_congr fun yseq ↦ and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨_, h0⟩
      exact h0
    · intro h0
      have hcompl : {v : Fin 2 → ℕ | ∃ j, xseq (v j) ≠ yseq (v j)}ᶜ =
          {v : Fin 2 → ℕ | ∀ j, xseq (v j) = yseq (v j)} := by
        ext v
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_ne_iff]
      have h1 : ProbabilityTheory.HasTupleDensity 2
          {v : Fin 2 → ℕ | ∀ j, xseq (v j) = yseq (v j)} 1 := by
        rw [← hcompl]
        simpa only [sub_zero] using h0.compl
      exact ⟨h1, h0⟩
  tfae_have 1 → 2 := fun h1 ↦ hzero_iff.mp ((hbase.out 1 2).mp h1)
  tfae_have 2 → 3 := fun h2 ↦ (hbase.out 2 3).mp (hzero_iff.mpr h2)
  tfae_have 3 → 4 := (hbase.out 3 4).mp
  tfae_have 4 → 1 := (hbase.out 4 1).mp
  tfae_finish

/-- In any (possibly asymmetric) Mustafa–Sims $G$-metric space, every statistically convergent
sequence admits an ordinarily convergent subsequence with the same limit. -/
theorem mustafaSims_exists_convergent_subseq_of_isStatisticallyConvergentTo
    {X : Type*} {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    {xseq : ℕ → X} {x : X}
    (hx : IsStatisticallyConvergentTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ConvergesTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) (xseq ∘ φ) x := by
  let instM : MetricSpace X := hG.toMustafaSimsMetricSpace
  obtain ⟨yseq, hy_tend, hdens⟩ :=
    @Filter.IsStatisticallyConvergentTo.exists_tendsto_eq_density_one
      X instM.toPseudoMetricSpace xseq x
      ((mustafaSims_isStatisticallyConvergentTo_iff_metric hG).mp hx)
  have hinf : {n : ℕ | xseq n = yseq n}.Infinite := hdens.infinite_of_pos one_pos
  let φ : ℕ → ℕ := Nat.nth (· ∈ {n : ℕ | xseq n = yseq n})
  have hφ_mono : StrictMono φ := Nat.nth_strictMono hinf
  have hφ_range : Set.range φ = {n : ℕ | xseq n = yseq n} := Nat.range_nth_of_infinite hinf
  have heq : xseq ∘ φ = yseq ∘ φ := by
    ext k
    have hmem : φ k ∈ {n : ℕ | xseq n = yseq n} := hφ_range ▸ ⟨k, rfl⟩
    exact hmem
  refine ⟨φ, hφ_mono, ?_⟩
  rw [heq, mustafaSims_convergesTo_iff]
  exact hG.mustafaSimsConvergesTo_iff_tendsto_metric.mpr (hy_tend.comp hφ_mono.tendsto_atTop)

/-- In any (possibly asymmetric) Mustafa–Sims $G$-metric space, every statistically convergent
sequence is statistically $G$-Cauchy. -/
theorem mustafaSims_isStatisticallyCauchy_of_isStatisticallyConvergentTo
    {X : Type*} {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    {xseq : ℕ → X} {x : X}
    (hx : IsStatisticallyConvergentTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x) :
    IsStatisticallyCauchy (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq := by
  let instM : MetricSpace X := hG.toMustafaSimsMetricSpace
  exact (mustafaSims_isStatisticallyCauchy_iff_metric hG).mpr
    (@Filter.IsStatisticallyConvergentTo.isStatisticallyCauchy
      X instM.toPseudoMetricSpace xseq x
      ((mustafaSims_isStatisticallyConvergentTo_iff_metric hG).mp hx))

/-- Every statistically complete (possibly asymmetric) Mustafa–Sims $G$-metric space is
complete. -/
theorem mustafaSims_isComplete_of_isStatisticallyComplete
    {X : Type*} {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    (hc : IsStatisticallyComplete (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2))) :
    IsComplete (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) := by
  let instM : MetricSpace X := hG.toMustafaSimsMetricSpace
  rw [mustafaSims_isComplete_iff, isMustafaSimsComplete_iff]
  intro xseq hx_cauchy
  have hx_cauchy_m : @CauchySeq X ℕ instM.toUniformSpace _ xseq :=
    hG.isMustafaSimsCauchySeq_iff_cauchySeq_metric.mp hx_cauchy
  have hx_scauchy :
      @Filter.IsStatisticallyCauchy X instM.toPseudoMetricSpace xseq := by
    rw [Filter.isStatisticallyCauchy_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx_cauchy_m ε hε
    have hpi : Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ici N) =
        {v : Fin 1 → ℕ | ∀ j : Fin 1, N ≤ v j} := by
      ext v
      simp [Pi.le_def]
    have hIci : ProbabilityTheory.HasAsymptoticDensity (Set.Ici N) 1 :=
      (ProbabilityTheory.hasTupleDensity_pi_univ_one_iff (by omega : 1 ≤ 1)).mp
        (hpi ▸ ProbabilityTheory.hasTupleDensity_pi_univ_Ici_one 1 N)
    refine ⟨N, ProbabilityTheory.HasAsymptoticDensity.mono_one (fun k hk ↦ ?_) hIci⟩
    exact hN k hk N le_rfl
  obtain ⟨x, hx_st⟩ := hc xseq ((mustafaSims_isStatisticallyCauchy_iff_metric hG).mpr hx_scauchy)
  obtain ⟨φ, hφ_mono, hsub⟩ :=
    mustafaSims_exists_convergent_subseq_of_isStatisticallyConvergentTo hG hx_st
  have hsub_tend : Tendsto (xseq ∘ φ) atTop (@nhds X instM.toUniformSpace.toTopologicalSpace x) :=
    hG.mustafaSimsConvergesTo_iff_tendsto_metric.mp (mustafaSims_convergesTo_iff.mp hsub)
  refine ⟨x, hG.mustafaSimsConvergesTo_iff_tendsto_metric.mpr ?_⟩
  exact tendsto_nhds_of_cauchySeq_of_subseq hx_cauchy_m hφ_mono.tendsto_atTop hsub_tend

end GeneralMustafaSimsSpecializations

/-! ### Symmetric Mustafa–Sims $G$-Metric Specializations -/

section SymmetricGMetricSpecializations

/-- In a symmetric Mustafa–Sims $G$-metric space, ordinary convergence implies statistical
convergence to the same limit. -/
theorem isStatisticallyConvergentTo_of_convergesTo_of_symm
    {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hsym : ∀ x y, G x x y = G y y x)
    {xseq : ℕ → X} {x : X}
    (hx : ConvergesTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x) :
    IsStatisticallyConvergentTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x :=
  isStatisticallyConvergentTo_of_convergesTo (isGMetric_two_of_mustafaSims hG hsym) hx

/-- In a symmetric Mustafa–Sims $G$-metric space, statistical limits are unique. -/
theorem isStatisticallyConvergentTo_unique_of_symm
    {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hsym : ∀ x y, G x x y = G y y x)
    {xseq : ℕ → X} {x y : X}
    (hx : IsStatisticallyConvergentTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x)
    (hy : IsStatisticallyConvergentTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq y) :
    x = y :=
  isStatisticallyConvergentTo_unique (isGMetric_two_of_mustafaSims hG hsym) hx hy

/-- Four-way Fast–Fridy characterization of statistical convergence in a symmetric Mustafa–Sims
$G$-metric space using one-dimensional asymptotic density for agreement indices. -/
theorem statisticallyConvergent_tfae_of_symm
    {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hsym : ∀ x y, G x x y = G y y x)
    (xseq : ℕ → X) :
    List.TFAE
      [∃ x : X, IsStatisticallyConvergentTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x,
       ∃ yseq : ℕ → X,
         (∃ x : X, ConvergesTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) yseq x) ∧
           ProbabilityTheory.HasAsymptoticDensity {n : ℕ | xseq n = yseq n} 1,
       ∃ φ : ℕ → ℕ, IsStatisticallyDenseSubseq 2 φ ∧
         ∃ x : X, ConvergesTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) (xseq ∘ φ) x,
       ∃ φ : ℕ → ℕ, IsStatisticallyDenseSubseq 2 φ ∧
         ∃ x : X, IsStatisticallyConvergentTo
           (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) (xseq ∘ φ) x] :=
  statisticallyConvergent_tfae (isGMetric_two_of_mustafaSims hG hsym) xseq

/-- Four-way Fast–Fridy characterization of statistical convergence in a symmetric Mustafa–Sims
$G$-metric space using zero $2$-tuple density for disagreement pairs. -/
theorem statisticallyConvergent_tfae_tuple_of_symm
    {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hsym : ∀ x y, G x x y = G y y x)
    (xseq : ℕ → X) :
    List.TFAE
      [∃ x : X, IsStatisticallyConvergentTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x,
       ∃ yseq : ℕ → X,
         (∃ x : X, ConvergesTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) yseq x) ∧
           ProbabilityTheory.HasTupleDensity 2
             {v : Fin 2 → ℕ | ∃ j, xseq (v j) ≠ yseq (v j)} 0,
       ∃ φ : ℕ → ℕ, IsStatisticallyDenseSubseq 2 φ ∧
         ∃ x : X, ConvergesTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) (xseq ∘ φ) x,
       ∃ φ : ℕ → ℕ, IsStatisticallyDenseSubseq 2 φ ∧
         ∃ x : X, IsStatisticallyConvergentTo
           (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) (xseq ∘ φ) x] :=
  statisticallyConvergent_tfae_tuple (isGMetric_two_of_mustafaSims hG hsym) xseq

/-- In a symmetric Mustafa–Sims $G$-metric space, every statistically convergent sequence admits
an ordinarily convergent subsequence with the same limit. -/
theorem exists_convergent_subseq_of_isStatisticallyConvergentTo_of_symm
    {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hsym : ∀ x y, G x x y = G y y x)
    {xseq : ℕ → X} {x : X}
    (hx : IsStatisticallyConvergentTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ConvergesTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) (xseq ∘ φ) x :=
  exists_convergent_subseq_of_isStatisticallyConvergentTo (isGMetric_two_of_mustafaSims hG hsym) hx

/-- In a symmetric Mustafa–Sims $G$-metric space, every statistically convergent sequence is
statistically $G$-Cauchy. -/
theorem isStatisticallyCauchy_of_isStatisticallyConvergentTo_of_symm
    {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hsym : ∀ x y, G x x y = G y y x)
    {xseq : ℕ → X} {x : X}
    (hx : IsStatisticallyConvergentTo (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq x) :
    IsStatisticallyCauchy (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) xseq :=
  isStatisticallyCauchy_of_isStatisticallyConvergentTo (isGMetric_two_of_mustafaSims hG hsym) hx

/-- Every statistically complete symmetric Mustafa–Sims $G$-metric space is complete. -/
theorem isComplete_of_isStatisticallyComplete_of_symm
    {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hsym : ∀ x y, G x x y = G y y x)
    (hc : IsStatisticallyComplete (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2))) :
    IsComplete (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) :=
  isComplete_of_isStatisticallyComplete (isGMetric_two_of_mustafaSims hG hsym) hc

/-- The real-line three-point supremum $g$-metric `Papers.arxiv_2103_05527.realMaxThreeMetric`
is statistically complete. -/
theorem isStatisticallyComplete_realMaxThreeMetric :
    IsStatisticallyComplete realMaxThreeMetric := by
  have h : realMaxThreeMetric = supDist (X := ℝ) 2 := funext realMaxThreeMetric_def
  rw [h]
  exact isStatisticallyComplete_supDist_real (by omega)

end SymmetricGMetricSpecializations

/-! ### Unconditional Non-Degenerate Intended-Domain Witnesses -/

section IntendedDomainWitnesses

/-- Unconditional non-degenerate intended-domain witness on `(ℝ, GMetric.supDist l)` for every
`1 ≤ l`: `GMetric.supDist l` is a statistically complete and complete order-$l$ $g$-metric on
`ℝ` for which `Filter.squareIndicatorSeq` converges statistically to `0` without converging
ordinarily. -/
theorem intended_domain_joint_witness {l : ℕ} (hl : 1 ≤ l) :
    IsGMetric l (supDist (X := ℝ) l) ∧
      IsStatisticallyComplete (supDist (X := ℝ) l) ∧
      IsComplete (supDist (X := ℝ) l) ∧
      IsStatisticallyConvergentTo (supDist (X := ℝ) l) Filter.squareIndicatorSeq 0 ∧
      ∀ x : ℝ, ¬ ConvergesTo (supDist (X := ℝ) l) Filter.squareIndicatorSeq x :=
  ⟨isGMetric_supDist_real hl,
    isStatisticallyComplete_supDist_real hl,
    isComplete_supDist_real hl,
    (supDist_statisticallyConvergent_iff hl).mpr
      Filter.isStatisticallyConvergentTo_squareIndicatorSeq_zero,
    fun x hx ↦ Filter.not_tendsto_squareIndicatorSeq x ((convergesTo_supDist_iff_tendsto hl).mp hx)⟩

/-- Unconditional non-degenerate symmetric Mustafa–Sims $G$-metric witness on `ℝ`:
`(x, y, z) ↦ max |x - y| (max |x - z| |y - z|)` is a Mustafa–Sims $G$-metric and
`Papers.arxiv_2103_05527.realMaxThreeMetric` is a statistically complete and complete order-$2$
$g$-metric on `ℝ` for which `Filter.squareIndicatorSeq` converges statistically to `0` without
converging ordinarily. -/
theorem intended_domain_symm_gmetric_witness :
    IsMustafaSimsGMetric (fun x y z : ℝ ↦ max |x - y| (max |x - z| |y - z|)) ∧
      IsGMetric 2 realMaxThreeMetric ∧
      IsStatisticallyComplete realMaxThreeMetric ∧
      IsComplete realMaxThreeMetric ∧
      IsStatisticallyConvergentTo realMaxThreeMetric Filter.squareIndicatorSeq 0 ∧
      ∀ x : ℝ, ¬ ConvergesTo realMaxThreeMetric Filter.squareIndicatorSeq x :=
  ⟨isMustafaSimsGMetric_realMaxThreeMetric,
    isGMetric_realMaxThreeMetric,
    isStatisticallyComplete_realMaxThreeMetric,
    isComplete_of_isStatisticallyComplete isGMetric_realMaxThreeMetric
      isStatisticallyComplete_realMaxThreeMetric,
    ex2_1_isStatisticallyConvergentTo,
    ex2_1_not_convergesTo⟩

/-- Unconditional witness on `Bool` showing that the general Mustafa–Sims $G$-metric
specializations hold even for an asymmetric $G$-metric (`asymMustafaSims`) that fails `IsGMetric 2`:
`asymMustafaSims` is statistically complete and complete, while failing to be an order-$2$
$g$-metric. -/
theorem intended_domain_asym_mustafaSims_witness :
    IsMustafaSimsGMetric asymMustafaSims ∧
      ¬ IsGMetric 2 (fun v : Fin 3 → Bool ↦ asymMustafaSims (v 0) (v 1) (v 2)) ∧
      IsStatisticallyComplete (fun v : Fin 3 → Bool ↦ asymMustafaSims (v 0) (v 1) (v 2)) ∧
      IsComplete (fun v : Fin 3 → Bool ↦ asymMustafaSims (v 0) (v 1) (v 2)) := by
  have hG := isMustafaSimsGMetric_asymMustafaSims
  have hsc :
      IsStatisticallyComplete (fun v : Fin 3 → Bool ↦ asymMustafaSims (v 0) (v 1) (v 2)) := by
    intro xseq hx
    have hx' := (mustafaSims_isStatisticallyCauchy_iff_metric hG).mp hx
    let instM : MetricSpace Bool := hG.toMustafaSimsMetricSpace
    obtain ⟨i₀, hi₀⟩ := hx' 1 one_pos
    refine ⟨xseq i₀, (mustafaSims_isStatisticallyConvergentTo_iff_metric hG).mpr fun ε hε ↦ ?_⟩
    refine ProbabilityTheory.HasAsymptoticDensity.mono_one (fun k hk ↦ ?_) hi₀
    rw [Set.mem_ofPred_eq] at hk ⊢
    have heq : xseq k = xseq i₀ := by
      by_contra hne
      have hpos : (1 : ℝ) ≤ @Dist.dist Bool instM.toDist (xseq k) (xseq i₀) := by
        have h1 : (0 : ℝ) < @Dist.dist Bool instM.toDist (xseq k) (xseq i₀) := by
          exact dist_pos.mpr hne
        have hlt : @Dist.dist Bool instM.toDist (xseq k) (xseq i₀) =
            mustafaSimsDist asymMustafaSims (xseq k) (xseq i₀) := rfl
        rw [hlt, mustafaSimsDist_apply]
        cases hxk : xseq k <;> cases hxi : xseq i₀ <;>
          simp_all [asymMustafaSims_false_true_true, asymMustafaSims_true_false_false]
      linarith
    simp [heq, hε]
  exact ⟨hG, not_isGMetric_asymMustafaSims, hsc,
    mustafaSims_isComplete_of_isStatisticallyComplete hG hsc⟩

end IntendedDomainWitnesses

end Papers.arxiv_2103_05527

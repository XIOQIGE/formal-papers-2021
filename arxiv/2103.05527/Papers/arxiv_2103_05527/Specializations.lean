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
public import PaperLib.Topology.MetricSpace.GMetricSpace.SymmetricGMetric
public import Papers.arxiv_2103_05527.Preliminaries
public import Papers.arxiv_2103_05527.MainResults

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
3. **Symmetric Mustafa–Sims $G$-metric ($l = 2$) specializations**
   (`Papers.arxiv_2103_05527.isStatisticallyConvergentTo_of_convergesTo_of_symm`,
   `Papers.arxiv_2103_05527.isStatisticallyConvergentTo_unique_of_symm`,
   `Papers.arxiv_2103_05527.statisticallyConvergent_tfae_of_symm`,
   `Papers.arxiv_2103_05527.statisticallyConvergent_tfae_tuple_of_symm`,
   `Papers.arxiv_2103_05527.exists_convergent_subseq_of_isStatisticallyConvergentTo_of_symm`,
   `Papers.arxiv_2103_05527.isStatisticallyCauchy_of_isStatisticallyConvergentTo_of_symm`,
   `Papers.arxiv_2103_05527.isComplete_of_isStatisticallyComplete_of_symm`,
   `Papers.arxiv_2103_05527.isStatisticallyComplete_realMaxThreeMetric`).
4. **Joint intended-domain witnesses** (`Papers.arxiv_2103_05527.intended_domain_joint_witness`,
   `Papers.arxiv_2103_05527.intended_domain_symm_gmetric_witness`).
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

end IntendedDomainWitnesses

end Papers.arxiv_2103_05527

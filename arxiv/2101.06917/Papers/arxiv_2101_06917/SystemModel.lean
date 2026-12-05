module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sissi Xiaoxiao Wu, Gangqiang Li,
   Shengli Zhang, and Xiaohui Lin, "Detection of Insider Attacks in Distributed Projected
   Subgradient Algorithms", arXiv:2101.06917 (v1), https://arxiv.org/abs/2101.06917. Original
   paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2101_06917.Defs

import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Time-Varying Network Properties and DPS Consensus Convergence

This module formalizes the network properties, DPS feasibility invariants, and agent consensus
convergence from Section II of Wu, Li, Zhang, and Lin,
*"Detection of Insider Attacks in Distributed Projected Subgradient Algorithms"*
(`arXiv:2101.06917v1`):

1. **Periodic network characterization and weight bounds (`isPeriodicNetwork_iff`,
   `isPeriodicNetworkWithSelfLoops_iff`, `IsPeriodicNetwork.*`,
   `IsPeriodicNetworkWithSelfLoops.le_weight_of_pos`,
   `IsPeriodicNetworkWithSelfLoops.isPeriodicStronglyConnected`)**:
   vertex nonemptiness, uniform positive edge and self-loop bounds `A_{ij}(t) ≥ ζ`, row/column
   stochasticity, and reduction to `Matrix.IsPeriodicStronglyConnected`.
2. **Subgradient and feasibility lemmas (`convexOn_univ_isSubdifferentiableOn`,
   `abs_sub_le_of_hasBoundedSubgradOn`, `isDPSTrajectory_iff`,
   `IsDPSTrajectory.mem_constraintSet`, `IsDPSTrajectory.neighborFusion_mem_constraintSet`)**:
   global convexity implies subdifferentiability on `X`, bounded subgradients imply Lipschitz
   continuity on `X`, and DPS iterates and neighbor fusions stay inside `X`.
3. **DPS consensus convergence (`dps_consensus_estimates`, `fact1_consensus_convergence`)**:
   proof that `lim_{t → ∞} ‖x_i(t) - x_j(t)‖ = 0` under repaired Assumption 1 with positive
   self-loops `A_{ii}(t) ≥ ζ`.
-/

public section

namespace Papers.arxiv_2101_06917

open Filter Finset Topology
open scoped BigOperators Matrix InnerProductSpace

/-! ### 1. Periodic Network Properties -/

section NetworkModel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Characterization of `IsPeriodicNetwork`. -/
@[simp, grind =]
theorem isPeriodicNetwork_iff (net : TimeVaryingNetwork V) (ζ : ℝ) (B₀ : ℕ) :
    IsPeriodicNetwork net ζ B₀ ↔
      (0 < ζ ∧ ζ < 1) ∧ 1 ≤ B₀ ∧
        (∀ t : ℕ, 1 ≤ t → ∀ i j : V, (net.adj t).Adj i j → ζ ≤ net.weight t i j) ∧
        (∀ t : ℕ, 1 ≤ t → net.weight t ∈ doublyStochastic ℝ V) ∧
        (∀ t : ℕ, 1 ≤ t → (net.weight t).IsSymm) ∧
        (∀ t : ℕ, 1 ≤ t → (unionGraphFrom net.adj t B₀).Connected) :=
  iff_of_eq (isPeriodicNetwork_def net ζ B₀)

/-- Characterization of `IsPeriodicNetworkWithSelfLoops`. -/
@[simp, grind =]
theorem isPeriodicNetworkWithSelfLoops_iff (net : TimeVaryingNetwork V) (ζ : ℝ) (B₀ : ℕ) :
    IsPeriodicNetworkWithSelfLoops net ζ B₀ ↔
      IsPeriodicNetwork net ζ B₀ ∧ ∀ t : ℕ, 1 ≤ t → ∀ i : V, ζ ≤ net.weight t i i :=
  iff_of_eq (isPeriodicNetworkWithSelfLoops_def net ζ B₀)

theorem IsPeriodicNetwork.nonempty_vertex {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (h : IsPeriodicNetwork net ζ B₀) : Nonempty V :=
  (((isPeriodicNetwork_iff net ζ B₀).mp h).2.2.2.2.2 1 le_rfl).nonempty

theorem IsPeriodicNetwork.zeta_pos {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (h : IsPeriodicNetwork net ζ B₀) : 0 < ζ :=
  ((isPeriodicNetwork_iff net ζ B₀).mp h).1.1

theorem IsPeriodicNetwork.zeta_lt_one {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (h : IsPeriodicNetwork net ζ B₀) : ζ < 1 :=
  ((isPeriodicNetwork_iff net ζ B₀).mp h).1.2

theorem IsPeriodicNetwork.one_le_period {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (h : IsPeriodicNetwork net ζ B₀) : 1 ≤ B₀ :=
  ((isPeriodicNetwork_iff net ζ B₀).mp h).2.1

theorem IsPeriodicNetwork.doublyStochastic {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (h : IsPeriodicNetwork net ζ B₀) {t : ℕ} (ht : 1 ≤ t) :
    net.weight t ∈ doublyStochastic ℝ V :=
  ((isPeriodicNetwork_iff net ζ B₀).mp h).2.2.2.1 t ht

theorem IsPeriodicNetwork.weight_nonneg {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (h : IsPeriodicNetwork net ζ B₀) {t : ℕ} (ht : 1 ≤ t) (i j : V) :
    0 ≤ net.weight t i j :=
  nonneg_of_mem_doublyStochastic (h.doublyStochastic ht)

theorem IsPeriodicNetwork.sum_row_weight {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (h : IsPeriodicNetwork net ζ B₀) {t : ℕ} (ht : 1 ≤ t) (i : V) :
    ∑ j : V, net.weight t i j = 1 :=
  sum_row_of_mem_doublyStochastic (h.doublyStochastic ht) i

theorem IsPeriodicNetwork.sum_col_weight {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (h : IsPeriodicNetwork net ζ B₀) {t : ℕ} (ht : 1 ≤ t) (j : V) :
    ∑ i : V, net.weight t i j = 1 :=
  sum_col_of_mem_doublyStochastic (h.doublyStochastic ht) j

/-- Every strictly positive entry of `net.weight t` (`t ≥ 1`) in `IsPeriodicNetworkWithSelfLoops`
is bounded below by `ζ`. -/
theorem IsPeriodicNetworkWithSelfLoops.le_weight_of_pos {net : TimeVaryingNetwork V} {ζ : ℝ}
    {B₀ : ℕ} (h : IsPeriodicNetworkWithSelfLoops net ζ B₀) {t : ℕ} (ht : 1 ≤ t) (i j : V)
    (hpos : 0 < net.weight t i j) : ζ ≤ net.weight t i j := by
  obtain ⟨hnet, hself⟩ := (isPeriodicNetworkWithSelfLoops_iff net ζ B₀).mp h
  rcases eq_or_ne i j with rfl | hij
  · exact hself t ht i
  · by_cases hadj : (net.adj t).Adj i j
    · exact ((isPeriodicNetwork_iff net ζ B₀).mp hnet).2.2.1 t ht i j hadj
    · linarith [net.weight_eq_zero_of_not_adj t ht i j hij hadj]

/-- Shifting `net.weight` by `1` (`k ↦ net.weight (k + 1)`) yields a `B₀`-periodically strongly
connected matrix sequence in the sense of `Matrix.IsPeriodicStronglyConnected`. -/
theorem IsPeriodicNetworkWithSelfLoops.isPeriodicStronglyConnected
    {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (h : IsPeriodicNetworkWithSelfLoops net ζ B₀) :
    Matrix.IsPeriodicStronglyConnected (fun k ↦ net.weight (k + 1)) B₀ := by
  obtain ⟨hnet, _⟩ := (isPeriodicNetworkWithSelfLoops_iff net ζ B₀).mp h
  have hp := (isPeriodicNetwork_iff net ζ B₀).mp hnet
  refine ⟨hnet.one_le_period, fun k u v ↦ ?_⟩
  have hreach : (unionGraphFrom net.adj (k + 1) B₀).Reachable u v :=
    (hp.2.2.2.2.2 (k + 1) (Nat.le_add_left 1 k)).preconnected u v
  set D := Digraph.ofArcSet
    {(j, i) | ∃ l ∈ Finset.Icc 1 B₀, 0 < net.weight (k + l + 1) i j}
  have hedge : ∀ {a b : V}, (unionGraphFrom net.adj (k + 1) B₀).Adj a b → D.Adj a b := by
    intro a b hab
    obtain ⟨l, hl, hadj⟩ := (unionGraphFrom_adj net.adj (k + 1) B₀ a b).mp hab
    simp only [D, Digraph.ofArcSet_adj, Set.mem_ofPred_eq]
    refine ⟨l, hl, lt_of_lt_of_le hnet.zeta_pos ?_⟩
    have hadj' : (net.adj (k + l + 1)).Adj b a := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 l] using
        (net.adj (k + 1 + l)).symm.symm _ _ hadj
    exact hp.2.2.1 (k + l + 1) (by omega) b a hadj'
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | @cons a b c hab _ ih => exact Relation.ReflTransGen.head (hedge hab) ih

end NetworkModel

/-! ### 2. Subgradient Bounds and DPS Feasibility Invariants -/

section DPSAlgorithm

variable {V : Type*} [Fintype V]

/-- Every globally convex function `f : ℝ^d → ℝ` is subdifferentiable on any subset `X`. -/
theorem convexOn_univ_isSubdifferentiableOn {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (X : Set (EuclideanSpace ℝ (Fin d))) :
    Optimization.IsSubdifferentiableOn X f := by
  intro x _
  obtain ⟨p, hp⟩ := hf.exists_forall_add_inner_le isOpen_univ (Set.mem_univ x)
  refine ⟨p, Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
  simpa only [real_inner_comm] using hp y (Set.mem_univ y)

/-- Bounded subgradients on `X` imply Lipschitz continuity on `X`. -/
theorem abs_sub_le_of_hasBoundedSubgradOn {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hsub : Optimization.IsSubdifferentiableOn X f)
    (hb : Optimization.HasBoundedSubgradOn X f C)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hy : y ∈ X) :
    |f x - f y| ≤ C * ‖x - y‖ := by
  have hone : ∀ {u v : EuclideanSpace ℝ (Fin d)}, u ∈ X → v ∈ X → f u - f v ≤ C * ‖u - v‖ := by
    intro u v hu hv
    obtain ⟨gu, hgu⟩ := hsub u hu
    have hle := Optimization.mem_hilbertSubdiff_iff.mp hgu v
    calc f u - f v ≤ -⟪gu, v - u⟫_ℝ := by linarith
      _ = ⟪gu, u - v⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      _ ≤ ‖gu‖ * ‖u - v‖ := real_inner_le_norm _ _
      _ ≤ C * ‖u - v‖ := mul_le_mul_of_nonneg_right (hb u hu gu hgu) (norm_nonneg _)
  exact abs_sub_le_iff.mpr ⟨hone hx hy, by simpa only [norm_sub_rev] using hone hy hx⟩

/-- Characterization of `IsDPSTrajectory`. -/
@[simp, grind =]
theorem isDPSTrajectory_iff {d : ℕ} (net : TimeVaryingNetwork V)
    (prob : DistributedConvexProblem V d) (γ : ℕ → ℝ)
    (x g : ℕ → V → EuclideanSpace ℝ (Fin d)) :
    IsDPSTrajectory net prob γ x g ↔
      (∀ i : V, x 1 i ∈ prob.constraintSet) ∧
        (∀ t : ℕ, 1 ≤ t → ∀ i : V,
          g t i ∈ Optimization.hilbertSubdiff (prob.localObj i)
            (neighborFusion (net.weight t) (x t) i)) ∧
        (∀ t : ℕ, 1 ≤ t → ∀ i : V,
          x (t + 1) i = dpsStep prob.constraintSet (γ t) (g t i)
            (neighborFusion (net.weight t) (x t) i)) :=
  iff_of_eq (isDPSTrajectory_def net prob γ x g)

/-- Every iterate `x t i` (`t ≥ 1`) of a DPS trajectory belongs to `prob.constraintSet`. -/
theorem IsDPSTrajectory.mem_constraintSet {d : ℕ} {net : TimeVaryingNetwork V}
    {prob : DistributedConvexProblem V d} {γ : ℕ → ℝ}
    {x g : ℕ → V → EuclideanSpace ℝ (Fin d)} (htraj : IsDPSTrajectory net prob γ x g)
    {t : ℕ} (ht : 1 ≤ t) (i : V) : x t i ∈ prob.constraintSet := by
  have ht' := (isDPSTrajectory_iff net prob γ x g).mp htraj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with
  | zero => exact ht'.1 i
  | succ m _ =>
    rw [show m + 1 + 1 = (m + 1) + 1 by omega, ht'.2.2 (m + 1) (by omega) i, dpsStep_apply]
    exact Optimization.metricProj_mem prob.nonempty_constraint prob.isClosed_constraint
      prob.convex_constraint _

/-- Every neighbor-fused point `neighborFusion (net.weight t) (x t) i` (`t ≥ 1`) belongs to
`prob.constraintSet` under `IsPeriodicNetwork`. -/
theorem IsDPSTrajectory.neighborFusion_mem_constraintSet [DecidableEq V] {d : ℕ}
    {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ} (hnet : IsPeriodicNetwork net ζ B₀)
    {prob : DistributedConvexProblem V d} {γ : ℕ → ℝ}
    {x g : ℕ → V → EuclideanSpace ℝ (Fin d)} (htraj : IsDPSTrajectory net prob γ x g)
    {t : ℕ} (ht : 1 ≤ t) (i : V) :
    neighborFusion (net.weight t) (x t) i ∈ prob.constraintSet := by
  rw [neighborFusion_apply]
  exact prob.convex_constraint.sum_mem
    (fun j _ ↦ hnet.weight_nonneg ht i j) (hnet.sum_row_weight ht i)
    (fun j _ ↦ htraj.mem_constraintSet ht j)

end DPSAlgorithm

/-! ### 3. Consensus Convergence of the Attack-Free DPS Algorithm -/

section Fact1Consensus

private lemma geom_sum_le_inv_one_sub {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, θ ^ j ≤ (1 - θ)⁻¹ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hmul : (1 - θ) * ∑ j ∈ Finset.range n, θ ^ j = 1 - θ ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring
  rw [inv_eq_one_div, le_div_iff₀' h1θ]
  linarith [pow_nonneg hθ0 n]

private lemma sum_rev_geom_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (n : ℕ) :
    ∑ r ∈ Finset.range n, θ ^ (n - 1 - r) ≤ (1 - θ)⁻¹ := by
  have hre : ∑ r ∈ Finset.range n, θ ^ (n - 1 - r) = ∑ j ∈ Finset.range n, θ ^ j := by
    refine Finset.sum_bij (fun r _ ↦ n - 1 - r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_range] at hr₁ hr₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hre]
  exact geom_sum_le_inv_one_sub hθ0 hθ1 n

private lemma tendsto_geom_conv_zero {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {u : ℕ → ℝ}
    (hu0 : ∀ r, 0 ≤ u r) (hulim : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∑ r ∈ Finset.range (m + 1), θ ^ (m - r) * u r) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hulim ⊢
  intro ε hε
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  obtain ⟨M, hM⟩ := hulim (ε * (1 - θ) / 2) (by positivity)
  let S : ℝ := ∑ r ∈ Finset.range (M + 1), u r
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ hu0 r
  have hpow : Tendsto (fun m ↦ θ ^ (m - M) * S) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).comp (tendsto_sub_atTop_nat M)
    simpa using h0.mul_const S
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (by positivity)
  refine ⟨max N₁ (M + 1), fun m hm ↦ ?_⟩
  have hmN : N₁ ≤ m := (le_max_left _ _).trans hm
  have hmM : M + 1 ≤ m := (le_max_right _ _).trans hm
  have hsum_nn : 0 ≤ ∑ r ∈ Finset.range (m + 1), θ ^ (m - r) * u r :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg hθ0 _) (hu0 r)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn,
    show m + 1 = (M + 1) + (m - M) by omega, Finset.sum_range_add]
  have hhead : ∑ r ∈ Finset.range (M + 1), θ ^ (m - r) * u r ≤ θ ^ (m - M) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hrM : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hθ0 hθ1.le (by omega)) (hu0 r)
  have htail : ∑ x ∈ Finset.range (m - M), θ ^ (m - (M + 1 + x)) * u (M + 1 + x) ≤ ε / 2 := by
    have hle1 : ∑ x ∈ Finset.range (m - M), θ ^ (m - (M + 1 + x)) * u (M + 1 + x) ≤
        (ε * (1 - θ) / 2) * ∑ x ∈ Finset.range (m - M), θ ^ (m - (M + 1 + x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hx_ub : M + 1 + x ≤ m := by simp only [Finset.mem_range] at hx; omega
      have hd := hM (M + 1 + x) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu0 _)] at hd
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hd.le (pow_nonneg hθ0 _)
    have hgeom : ∑ x ∈ Finset.range (m - M), θ ^ (m - (M + 1 + x)) ≤ (1 - θ)⁻¹ := by
      convert sum_rev_geom_le hθ0 hθ1 (m - M) using 2 with x
      congr 1; omega
    calc ∑ x ∈ Finset.range (m - M), θ ^ (m - (M + 1 + x)) * u (M + 1 + x)
        ≤ (ε * (1 - θ) / 2) * ∑ x ∈ Finset.range (m - M), θ ^ (m - (M + 1 + x)) := hle1
      _ ≤ (ε * (1 - θ) / 2) * (1 - θ)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = ε / 2 := by field_simp [h1θ.ne']
  have hhead_lt : θ ^ (m - M) * S < ε / 2 := by
    have hd := hN₁ m hmN
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hθ0 _) hS_nn)] at hd
  linarith

private lemma summable_geom_conv_sq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {η : ℕ → ℝ}
    (hη0 : ∀ k, 0 ≤ η k) (hη_sq : Summable (fun k ↦ η k ^ 2)) :
    Summable (fun m ↦ η (m + 1) * ∑ r ∈ Finset.range (m + 1), θ ^ (m - r) * η r) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let b : ℕ → ℝ := fun m ↦ ∑ r ∈ Finset.range (m + 1), θ ^ (m - r) * η r ^ 2
  have hb_nn : ∀ m, 0 ≤ b m := fun m ↦
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg hθ0 _) (sq_nonneg _)
  have hb_rec : ∀ m, b (m + 1) = θ * b m + η (m + 1) ^ 2 := fun m ↦ by
    dsimp [b]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show m + 1 - r = (m - r) + 1 by omega, pow_succ', mul_assoc]
  have hb_sum : Summable b := by
    refine summable_of_sum_range_le hb_nn (c := (1 - θ)⁻¹ * (η 0 ^ 2 + ∑' k, η k ^ 2)) fun N ↦ ?_
    have hlin : (1 - θ) * ∑ m ∈ Finset.range N, b m ≤
        b 0 + ∑ m ∈ Finset.range N, η (m + 1) ^ 2 := by
      have hid : (1 - θ) * ∑ m ∈ Finset.range N, b m =
          (∑ m ∈ Finset.range N, (b (m + 1) - θ * b m)) -
            (∑ m ∈ Finset.range N, (b (m + 1) - b m)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have htel : ∑ m ∈ Finset.range N, (b (m + 1) - θ * b m) =
          ∑ m ∈ Finset.range N, η (m + 1) ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ by rw [hb_rec m]; ring
      rw [hid, htel, Finset.sum_range_sub]
      linarith [hb_nn N]
    have hpart : ∑ m ∈ Finset.range N, η (m + 1) ^ 2 ≤ ∑' k, η k ^ 2 := by
      have hshift : Summable (fun m ↦ η (m + 1) ^ 2) := (summable_nat_add_iff 1).mpr hη_sq
      calc ∑ m ∈ Finset.range N, η (m + 1) ^ 2
          ≤ ∑' m, η (m + 1) ^ 2 := hshift.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)
        _ ≤ ∑' k, η k ^ 2 := by
          rw [← hη_sq.sum_add_tsum_nat_add 1, Finset.sum_range_one]
          linarith [sq_nonneg (η 0)]
    have hb0 : b 0 = η 0 ^ 2 := by simp [b]
    rw [le_inv_mul_iff₀ h1θ]; linarith
  have hdom : Summable (fun m ↦ (2 * (1 - θ))⁻¹ * η (m + 1) ^ 2 + (2 : ℝ)⁻¹ * b m) :=
    (((summable_nat_add_iff 1).mpr hη_sq).mul_left _).add (hb_sum.mul_left _)
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (hη0 (m + 1))
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg hθ0 _) (hη0 r)))
    (fun m ↦ ?_) hdom
  have hgeom : ∑ r ∈ Finset.range (m + 1), θ ^ (m - r) ≤ (1 - θ)⁻¹ := by
    simpa [Nat.add_sub_cancel] using sum_rev_geom_le hθ0 hθ1 (m + 1)
  calc η (m + 1) * ∑ r ∈ Finset.range (m + 1), θ ^ (m - r) * η r
      = ∑ r ∈ Finset.range (m + 1), θ ^ (m - r) * (η (m + 1) * η r) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ ≤ ∑ r ∈ Finset.range (m + 1), θ ^ (m - r) * ((η (m + 1) ^ 2 + η r ^ 2) / 2) := by
        refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hθ0 _)
        nlinarith [sq_nonneg (η (m + 1) - η r)]
    _ = (2 : ℝ)⁻¹ * (η (m + 1) ^ 2 * ∑ r ∈ Finset.range (m + 1), θ ^ (m - r)) +
          (2 : ℝ)⁻¹ * b m := by
        simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ ≤ (2 * (1 - θ))⁻¹ * η (m + 1) ^ 2 + (2 : ℝ)⁻¹ * b m := by
        have h1 : (2 : ℝ)⁻¹ * (η (m + 1) ^ 2 * ∑ r ∈ Finset.range (m + 1), θ ^ (m - r)) ≤
            (2 * (1 - θ))⁻¹ * η (m + 1) ^ 2 := by
          calc (2 : ℝ)⁻¹ * (η (m + 1) ^ 2 * ∑ r ∈ Finset.range (m + 1), θ ^ (m - r))
              ≤ (2 : ℝ)⁻¹ * (η (m + 1) ^ 2 * (1 - θ)⁻¹) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hgeom (sq_nonneg _)) (by norm_num)
            _ = (2 * (1 - θ))⁻¹ * η (m + 1) ^ 2 := by rw [mul_inv]; ring
        linarith

private lemma norm_piLp_entry_le {V : Type*} [Fintype V] {d : ℕ}
    (z : PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d))) (i : V) :
    ‖z i‖ ≤ ‖z‖ := by
  have hsq : ‖z i‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (f := fun j : V ↦ ‖z.ofLp j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_kronIdMap_completeConsensus_le {V : Type*} [Fintype V]
    [Nonempty V] {d : ℕ} (z : PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d))) :
    ‖Matrix.kronIdMap (Matrix.completeConsensus V) z‖ ≤ ‖z‖ := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖Matrix.kronIdMap (Matrix.completeConsensus V) z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have havg_norm : ‖(Fintype.card V : ℝ)⁻¹ • ∑ j : V, z j‖ ≤
        (Fintype.card V : ℝ)⁻¹ * ∑ j : V, ‖z j‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    have hcs : ((Fintype.card V : ℝ)⁻¹ * ∑ j : V, ‖z j‖) ^ 2 ≤
        (Fintype.card V : ℝ)⁻¹ * ∑ j : V, ‖z j‖ ^ 2 := by
      have h1 : (∑ j : V, (1 : ℝ) * ‖z j‖) ^ 2 ≤
          (∑ _j : V, (1 : ℝ) ^ 2) * (∑ j : V, ‖z j‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
      rw [mul_pow, sq ((Fintype.card V : ℝ)⁻¹)]
      calc (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹ * (∑ j : V, ‖z j‖) ^ 2
          ≤ (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹ *
              ((Fintype.card V : ℝ) * ∑ j : V, ‖z j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Fintype.card V : ℝ)⁻¹ * ∑ j : V, ‖z j‖ ^ 2 := by field_simp [hn_pos.ne']
    calc ∑ i : V, ‖Matrix.kronIdMap (Matrix.completeConsensus V) z i‖ ^ 2
        = ∑ _i : V, ‖(Fintype.card V : ℝ)⁻¹ • ∑ j : V, z j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.kronIdMap_apply, Matrix.completeConsensus_apply, Finset.smul_sum]
      _ = (Fintype.card V : ℝ) * ‖(Fintype.card V : ℝ)⁻¹ • ∑ j : V, z j‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ)⁻¹ * ∑ j : V, ‖z j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) havg_norm 2).trans hcs)
            hn_pos.le
      _ = ∑ j : V, ‖z j‖ ^ 2 := by field_simp [hn_pos.ne']
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma dps_step_error_norm_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ} (hnet : IsPeriodicNetwork net ζ B₀)
    {prob : DistributedConvexProblem V d} {γ : ℕ → ℝ}
    {x g : ℕ → V → EuclideanSpace ℝ (Fin d)} (htraj : IsDPSTrajectory net prob γ x g)
    {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hgrad : ∀ i : V, Optimization.HasBoundedSubgradOn prob.constraintSet (prob.localObj i) C₁)
    {t : ℕ} (ht : 1 ≤ t) (hγt : 0 ≤ γ t) :
    ‖(WithLp.toLp 2 fun i : V ↦ x (t + 1) i - neighborFusion (net.weight t) (x t) i :
        PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d)))‖ ≤
      Real.sqrt (Fintype.card V) * (C₁ * γ t) := by
  have ht' := (isDPSTrajectory_iff net prob γ x g).mp htraj
  have hentry : ∀ i : V, ‖x (t + 1) i - neighborFusion (net.weight t) (x t) i‖ ≤ C₁ * γ t := by
    intro i
    have hx_eq : x (t + 1) i =
        Optimization.projSubgradStep prob.constraintSet (γ t) (g t i)
          (neighborFusion (net.weight t) (x t) i) := by
      simpa [dpsStep_apply, Optimization.projSubgradStep_def] using ht'.2.2 t ht i
    have hxb_mem := htraj.neighborFusion_mem_constraintSet hnet ht i
    have hg_bd : ‖g t i‖ ≤ C₁ := hgrad i _ hxb_mem _ (ht'.2.1 t ht i)
    calc ‖x (t + 1) i - neighborFusion (net.weight t) (x t) i‖
        ≤ ‖neighborFusion (net.weight t) (x t) i - γ t • g t i -
            neighborFusion (net.weight t) (x t) i‖ := by
          rw [hx_eq]; exact Optimization.norm_projSubgradStep_sub_le _ _ _ hxb_mem
      _ = γ t * ‖g t i‖ := by
          rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hγt]
      _ ≤ C₁ * γ t := by nlinarith
  have hn_pos : (0 : ℝ) < Fintype.card V :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hnet.nonempty_vertex)
  have hsq : ‖(WithLp.toLp 2 fun i : V ↦ x (t + 1) i - neighborFusion (net.weight t) (x t) i :
      PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d)))‖ ^ 2 ≤
      (Real.sqrt (Fintype.card V) * (C₁ * γ t)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hn_pos.le]
    calc ∑ i : V, ‖x (t + 1) i - neighborFusion (net.weight t) (x t) i‖ ^ 2
        ≤ ∑ _i : V, (C₁ * γ t) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hentry i) 2
      _ = (Fintype.card V : ℝ) * (C₁ * γ t) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hC₁_nn hγt))

private lemma dps_dev_estimates {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (hnet : IsPeriodicNetworkWithSelfLoops net ζ B₀)
    {prob : DistributedConvexProblem V d} {γ : ℕ → ℝ}
    {x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (htraj : IsDPSTrajectory net prob γ x g) {C₁ : ℝ}
    (hgrad : ∀ i : V, Optimization.HasBoundedSubgradOn prob.constraintSet (prob.localObj i) C₁)
    (hγ_pos : ∀ t : ℕ, 1 ≤ t → 0 < γ t)
    (hγ_sq : Summable (fun t ↦ (γ (t + 1)) ^ 2)) :
    let J : Matrix V V ℝ := Matrix.completeConsensus V
    let y : ℕ → PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d)) :=
      fun k ↦ WithLp.toLp 2 (x (k + 1))
    Tendsto (fun k ↦ ‖y k - Matrix.kronIdMap J (y k)‖) atTop (𝓝 0) ∧
      Summable (fun k ↦ γ (k + 1) * ‖y k - Matrix.kronIdMap J (y k)‖) := by
  classical
  obtain ⟨hnet₀, hself⟩ := (isPeriodicNetworkWithSelfLoops_iff net ζ B₀).mp hnet
  have : Nonempty V := hnet₀.nonempty_vertex
  have hC₁_nn : 0 ≤ C₁ :=
    (hgrad (Classical.arbitrary V)).nonneg prob.nonempty_constraint
      (convexOn_univ_isSubdifferentiableOn (prob.convexOn_localObj _) prob.constraintSet)
  let W : ℕ → Matrix V V ℝ := fun k ↦ net.weight (k + 1)
  let y : ℕ → PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ WithLp.toLp 2 (x (k + 1))
  let η : ℕ → ℝ := fun k ↦ γ (k + 1)
  let e : ℕ → PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ WithLp.toLp 2 fun i ↦ x (k + 2) i - neighborFusion (W k) (x (k + 1)) i
  have hW_ds : ∀ k, W k ∈ doublyStochastic ℝ V :=
    fun k ↦ hnet₀.doublyStochastic (Nat.le_add_left 1 k)
  have hW_diag : ∀ k i, ζ ≤ W k i i := fun k i ↦ hself (k + 1) (Nat.le_add_left 1 k) i
  have hW_pos : ∀ k i j, 0 < W k i j → ζ ≤ W k i j :=
    fun k i j hpos ↦ hnet.le_weight_of_pos (Nat.le_add_left 1 k) i j hpos
  have hW_conn : Matrix.IsPeriodicStronglyConnected W B₀ := hnet.isPeriodicStronglyConnected
  have hη_nn : ∀ k, 0 ≤ η k := fun k ↦ (hγ_pos (k + 1) (Nat.le_add_left 1 k)).le
  have he_norm : ∀ k, ‖e k‖ ≤ Real.sqrt (Fintype.card V) * (C₁ * η k) := fun k ↦
    dps_step_error_norm_le hnet₀ htraj hC₁_nn hgrad (Nat.le_add_left 1 k) (hη_nn k)
  have hy_rec : ∀ k, y (k + 1) = Matrix.kronIdMap (W k) (y k) + e k := fun k ↦ by
    ext i; simp [y, e, W, Matrix.kronIdMap_apply, neighborFusion_apply]
  let q : ℝ := 1 - ζ / (4 * (Fintype.card V : ℝ) ^ 2)
  have hq_pos : 0 < q := by
    have h1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
    have h4 : (4 : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ 2 := by nlinarith
    have hdiv : ζ / (4 * (Fintype.card V : ℝ) ^ 2) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [hnet₀.zeta_lt_one]
    dsimp [q]; linarith
  have hq_lt_one : q < 1 := by
    have hdiv : 0 < ζ / (4 * (Fintype.card V : ℝ) ^ 2) := div_pos hnet₀.zeta_pos (by positivity)
    dsimp [q]; linarith
  let C : ℝ := q⁻¹ ^ 2
  let θ : ℝ := q ^ ((B₀ : ℝ)⁻¹)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hq_pos _
  have hθ_lt_one : θ < 1 :=
    Real.rpow_lt_one hq_pos.le hq_lt_one (inv_pos.mpr (Nat.cast_pos.mpr hnet₀.one_le_period))
  let J : Matrix V V ℝ := Matrix.completeConsensus V
  let K_conv : ℝ := max (C * θ⁻¹) 2 * (Real.sqrt (Fintype.card V) * C₁)
  have hdev_bound : ∀ m : ℕ, ‖y (m + 1) - Matrix.kronIdMap J (y (m + 1))‖ ≤
      C * θ ^ m * ‖y 0‖ + K_conv * ∑ r ∈ Finset.range (m + 1), θ ^ (m - r) * η r := fun m ↦ by
    have hduh := Matrix.kronIdMap_recurrence_eq_timeVaryingTransition W y e hy_rec
      (k := m) (s := 0) (Nat.zero_le _)
    have hJ_comp : ∀ {A : Matrix V V ℝ} (_hA : A ∈ doublyStochastic ℝ V)
        (z : PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d))),
        Matrix.kronIdMap A z - Matrix.kronIdMap J (Matrix.kronIdMap A z) =
          Matrix.kronIdMap (A - J) z := fun {A} hA z ↦ by
      refine PiLp.ext fun i ↦ ?_
      rw [Matrix.kronIdMap_sub, LinearMap.sub_apply]
      change (Matrix.kronIdMap A z) i - (Matrix.kronIdMap J (Matrix.kronIdMap A z)) i =
        (Matrix.kronIdMap A z) i - (Matrix.kronIdMap J z) i
      congr 1
      have h1 : (Matrix.kronIdMap J (Matrix.kronIdMap A z)) i =
          (Fintype.card V : ℝ)⁻¹ • ∑ j : V, (Matrix.kronIdMap A z).ofLp j := by
        simp [J, Matrix.kronIdMap_apply, Matrix.completeConsensus_apply, Finset.smul_sum]
      have h2 : (Matrix.kronIdMap J z) i = (Fintype.card V : ℝ)⁻¹ • ∑ j : V, z.ofLp j := by
        simp [J, Matrix.kronIdMap_apply, Matrix.completeConsensus_apply, Finset.smul_sum]
      rw [h1, h2, Matrix.sum_kronIdMap_of_mem_doublyStochastic hA z]
    have hsub_id : y (m + 1) - Matrix.kronIdMap J (y (m + 1)) =
        Matrix.kronIdMap (Matrix.timeVaryingTransition W m 0 - J) (y 0) +
          ∑ r ∈ Finset.Ico 0 (m + 1),
            Matrix.kronIdMap (Matrix.timeVaryingTransition W m (r + 1) - J) (e r) := by
      rw [hduh, map_add, map_sum, add_sub_add_comm,
        hJ_comp (Matrix.timeVaryingTransition_mem_doublyStochastic hW_ds m 0) (y 0),
        ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun r _ ↦
        hJ_comp (Matrix.timeVaryingTransition_mem_doublyStochastic hW_ds m (r + 1)) (e r)
    have h0_le : ‖Matrix.kronIdMap (Matrix.timeVaryingTransition W m 0 - J) (y 0)‖ ≤
        C * θ ^ m * ‖y 0‖ := by
      simpa [C, θ, q, J] using
        Matrix.norm_kronIdMap_timeVaryingTransition_sub_le hnet₀.zeta_pos hnet₀.zeta_lt_one
          hW_ds hW_diag hW_pos hW_conn (Nat.zero_le m) (y 0)
    rw [hsub_id, Finset.sum_Ico_succ_top (Nat.zero_le m), Matrix.timeVaryingTransition_succ_right]
    have hlast : ‖Matrix.kronIdMap (1 - J) (e m)‖ ≤ K_conv * (θ ^ (m - m) * η m) := by
      have htri : ‖Matrix.kronIdMap (1 - J) (e m)‖ ≤ 2 * ‖e m‖ := by
        rw [Matrix.kronIdMap_sub, Matrix.kronIdMap_id, LinearMap.sub_apply, LinearMap.id_apply]
        linarith [norm_sub_le (e m) (Matrix.kronIdMap J (e m)),
          norm_kronIdMap_completeConsensus_le (e m)]
      have hnn : 0 ≤ Real.sqrt (Fintype.card V) * (C₁ * η m) :=
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hC₁_nn (hη_nn m))
      calc ‖Matrix.kronIdMap (1 - J) (e m)‖
          ≤ 2 * ‖e m‖ := htri
        _ ≤ 2 * (Real.sqrt (Fintype.card V) * (C₁ * η m)) :=
            mul_le_mul_of_nonneg_left (he_norm m) (by norm_num)
        _ ≤ max (C * θ⁻¹) 2 * (Real.sqrt (Fintype.card V) * (C₁ * η m)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hnn
        _ = K_conv * (θ ^ (m - m) * η m) := by simp [K_conv]; ring
    have hsum_le : ‖∑ r ∈ Finset.Ico 0 m,
          Matrix.kronIdMap (Matrix.timeVaryingTransition W m (r + 1) - J) (e r)‖ ≤
        K_conv * ∑ r ∈ Finset.range m, θ ^ (m - r) * η r := by
      rw [Nat.Ico_zero_eq_range, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
      have hrm : r < m := Finset.mem_range.mp hr
      have hstep := Matrix.norm_kronIdMap_timeVaryingTransition_sub_le
        hnet₀.zeta_pos hnet₀.zeta_lt_one hW_ds hW_diag hW_pos hW_conn hrm (e r)
      have hpow_eq : θ ^ (m - (r + 1)) = θ⁻¹ * θ ^ (m - r) := by
        rw [show m - r = (m - (r + 1)) + 1 by omega, pow_succ', ← mul_assoc,
          inv_mul_cancel₀ hθ_pos.ne', one_mul]
      calc ‖Matrix.kronIdMap (Matrix.timeVaryingTransition W m (r + 1) - J) (e r)‖
          ≤ C * θ ^ (m - (r + 1)) * ‖e r‖ := by simpa [C, θ, q, J] using hstep
        _ = (C * θ⁻¹) * θ ^ (m - r) * ‖e r‖ := by rw [hpow_eq]; ring
        _ ≤ max (C * θ⁻¹) 2 * θ ^ (m - r) * (Real.sqrt (Fintype.card V) * (C₁ * η r)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hθ_pos.le _))
              (he_norm r) (norm_nonneg _) (by positivity)
        _ = K_conv * (θ ^ (m - r) * η r) := by dsimp [K_conv]; ring
    rw [Finset.sum_range_succ]
    have htri :
        ‖Matrix.kronIdMap (Matrix.timeVaryingTransition W m 0 - J) (y 0) +
          (∑ r ∈ Finset.Ico 0 m,
            Matrix.kronIdMap (Matrix.timeVaryingTransition W m (r + 1) - J) (e r) +
          Matrix.kronIdMap (1 - J) (e m))‖ ≤
        ‖Matrix.kronIdMap (Matrix.timeVaryingTransition W m 0 - J) (y 0)‖ +
          (‖∑ r ∈ Finset.Ico 0 m,
            Matrix.kronIdMap (Matrix.timeVaryingTransition W m (r + 1) - J) (e r)‖ +
          ‖Matrix.kronIdMap (1 - J) (e m)‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    linarith [htri.trans (add_le_add h0_le (add_le_add hsum_le hlast))]
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun m : ℕ ↦ √(η m ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hγ_sq.tendsto_atTop_zero
    simp_rw [Real.sqrt_sq (hη_nn _)] at hsqrt
    exact hsqrt
  have hconv_lim : Tendsto (fun m ↦ C * θ ^ m * ‖y 0‖ +
      K_conv * ∑ r ∈ Finset.range (m + 1), θ ^ (m - r) * η r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ C * θ ^ m * ‖y 0‖) atTop (𝓝 0) := by
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt_one).const_mul C
      simpa using hpow.mul_const ‖y 0‖
    have h2 : Tendsto (fun m ↦ K_conv * ∑ r ∈ Finset.range (m + 1), θ ^ (m - r) * η r)
        atTop (𝓝 0) := by
      simpa using (tendsto_geom_conv_zero hθ_pos.le hθ_lt_one hη_nn hη_lim).const_mul K_conv
    simpa using h1.add h2
  refine ⟨?_, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hdev_bound hconv_lim
  · rw [← summable_nat_add_iff 1]
    have h1 : Summable (fun m ↦ η (m + 1) * (C * θ ^ m * ‖y 0‖)) := by
      have hgeom_sq : Summable (fun m ↦ θ ^ (2 * m)) := by
        simpa [pow_mul] using summable_geometric_of_lt_one (sq_nonneg θ) (by nlinarith)
      have hsum1 : Summable (fun m ↦ (C * ‖y 0‖) * ((η (m + 1) ^ 2 + θ ^ (2 * m)) / 2)) :=
        (((summable_nat_add_iff 1).mpr hγ_sq).add hgeom_sq).div_const 2 |>.mul_left _
      refine Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (hη_nn (m + 1)) (by positivity)) (fun m ↦ ?_) hsum1
      have hamgm : η (m + 1) * θ ^ m ≤ (η (m + 1) ^ 2 + θ ^ (2 * m)) / 2 := by
        have hsq_eq : (θ ^ m) ^ 2 = θ ^ (2 * m) := by rw [← pow_mul, mul_comm]
        nlinarith [sq_nonneg (η (m + 1) - θ ^ m), hsq_eq]
      calc η (m + 1) * (C * θ ^ m * ‖y 0‖)
          = (C * ‖y 0‖) * (η (m + 1) * θ ^ m) := by ring
        _ ≤ (C * ‖y 0‖) * ((η (m + 1) ^ 2 + θ ^ (2 * m)) / 2) :=
            mul_le_mul_of_nonneg_left hamgm (by positivity)
    have h2 : Summable (fun m ↦
        η (m + 1) * (K_conv * ∑ r ∈ Finset.range (m + 1), θ ^ (m - r) * η r)) := by
      simpa only [mul_left_comm K_conv] using
        (summable_geom_conv_sq hθ_pos.le hθ_lt_one hη_nn hγ_sq).mul_left K_conv
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (hη_nn (m + 1)) (norm_nonneg _)) (fun m ↦ ?_) (h1.add h2)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hdev_bound m) (hη_nn (m + 1))

/-- Consensus deviation decay and step-size-weighted summability estimates for attack-free DPS
iterates under `IsPeriodicNetworkWithSelfLoops`. -/
theorem dps_consensus_estimates {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (hnet : IsPeriodicNetworkWithSelfLoops net ζ B₀)
    {prob : DistributedConvexProblem V d} {γ : ℕ → ℝ}
    {x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (htraj : IsDPSTrajectory net prob γ x g) {C₁ : ℝ}
    (hgrad : ∀ i : V, Optimization.HasBoundedSubgradOn prob.constraintSet (prob.localObj i) C₁)
    (hγ_pos : ∀ t : ℕ, 1 ≤ t → 0 < γ t)
    (hγ_sq : Summable (fun t ↦ (γ (t + 1)) ^ 2)) :
    let avg : ℕ → EuclideanSpace ℝ (Fin d) :=
      fun k ↦ (Fintype.card V : ℝ)⁻¹ • ∑ j : V, x (k + 1) j
    (∀ k : ℕ, avg k ∈ prob.constraintSet) ∧
      (∀ i : V, Tendsto (fun k ↦ ‖x (k + 1) i - avg k‖) atTop (𝓝 0)) ∧
      Summable (fun k ↦ γ (k + 1) *
        ∑ i : V, ‖neighborFusion (net.weight (k + 1)) (x (k + 1)) i - avg k‖) := by
  classical
  obtain ⟨hnet₀, _⟩ := (isPeriodicNetworkWithSelfLoops_iff net ζ B₀).mp hnet
  have : Nonempty V := hnet₀.nonempty_vertex
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hη_nn : ∀ k, 0 ≤ γ (k + 1) := fun k ↦ (hγ_pos (k + 1) (Nat.le_add_left 1 k)).le
  obtain ⟨hdev_lim, hdev_summable⟩ := dps_dev_estimates hnet htraj hgrad hγ_pos hγ_sq
  let J : Matrix V V ℝ := Matrix.completeConsensus V
  let y : ℕ → PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ WithLp.toLp 2 (x (k + 1))
  let avg : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ (Fintype.card V : ℝ)⁻¹ • ∑ j : V, x (k + 1) j
  have havg_eq : ∀ k i, Matrix.kronIdMap J (y k) i = avg k := fun k i ↦ by
    simp [J, y, avg, Matrix.kronIdMap_apply, Matrix.completeConsensus_apply, Finset.smul_sum]
  refine ⟨fun k ↦ ?_, fun i ↦ ?_, ?_⟩
  · dsimp only
    rw [Finset.smul_sum]
    refine prob.convex_constraint.sum_mem (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) ?_
      (fun j _ ↦ htraj.mem_constraintSet (Nat.le_add_left 1 k) j)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdev_lim
    simpa [y, havg_eq k i] using norm_piLp_entry_le (y k - Matrix.kronIdMap J (y k)) i
  · refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hη_nn k) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      (fun k ↦ ?_) (hdev_summable.mul_left (Fintype.card V : ℝ))
    have hsum_i : ∑ i : V, ‖neighborFusion (net.weight (k + 1)) (x (k + 1)) i - avg k‖ ≤
        (Fintype.card V : ℝ) * ‖y k - Matrix.kronIdMap J (y k)‖ := by
      calc ∑ i : V, ‖neighborFusion (net.weight (k + 1)) (x (k + 1)) i - avg k‖
          ≤ ∑ _i : V, ‖y k - Matrix.kronIdMap J (y k)‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hdiff : neighborFusion (net.weight (k + 1)) (x (k + 1)) i - avg k =
                ∑ j : V, net.weight (k + 1) i j • (x (k + 1) j - avg k) := by
              have havg1 : avg k = ∑ j : V, net.weight (k + 1) i j • avg k := by
                rw [← Finset.sum_smul, hnet₀.sum_row_weight (Nat.le_add_left 1 k) i, one_smul]
              conv_lhs => rw [neighborFusion_apply, havg1, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
            rw [hdiff]
            calc ‖∑ j : V, net.weight (k + 1) i j • (x (k + 1) j - avg k)‖
                ≤ ∑ j : V, ‖net.weight (k + 1) i j • (x (k + 1) j - avg k)‖ := norm_sum_le _ _
              _ = ∑ j : V, net.weight (k + 1) i j * ‖x (k + 1) j - avg k‖ := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [norm_smul,
                    Real.norm_of_nonneg (hnet₀.weight_nonneg (Nat.le_add_left 1 k) i j)]
              _ ≤ ∑ j : V, net.weight (k + 1) i j * ‖y k - Matrix.kronIdMap J (y k)‖ := by
                  refine Finset.sum_le_sum fun j _ ↦
                    mul_le_mul_of_nonneg_left ?_ (hnet₀.weight_nonneg (Nat.le_add_left 1 k) i j)
                  simpa [y, havg_eq k j] using norm_piLp_entry_le (y k - Matrix.kronIdMap J (y k)) j
              _ = ‖y k - Matrix.kronIdMap J (y k)‖ := by
                  rw [← Finset.sum_mul, hnet₀.sum_row_weight (Nat.le_add_left 1 k) i, one_mul]
        _ = (Fintype.card V : ℝ) * ‖y k - Matrix.kronIdMap J (y k)‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc γ (k + 1) * ∑ i : V, ‖neighborFusion (net.weight (k + 1)) (x (k + 1)) i - avg k‖
        ≤ γ (k + 1) * ((Fintype.card V : ℝ) * ‖y k - Matrix.kronIdMap J (y k)‖) :=
          mul_le_mul_of_nonneg_left hsum_i (hη_nn k)
      _ = (Fintype.card V : ℝ) * (γ (k + 1) * ‖y k - Matrix.kronIdMap J (y k)‖) := by ring

/-- **Fact 1 (Consensus convergence)**: under repaired Assumption 1 (with
positive self-loops `A_{ii}(t) ≥ ζ`), bounded subgradients on `X`, positive step sizes `γ(t) > 0`,
and `∑_{t=1}^∞ γ(t)^2 < ∞`, all agents' iterates converge to consensus:
`lim_{t → ∞} ‖x_i(t) - x_j(t)‖ = 0`. -/
theorem fact1_consensus_convergence {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (hnet : IsPeriodicNetworkWithSelfLoops net ζ B₀)
    {prob : DistributedConvexProblem V d} {γ : ℕ → ℝ}
    {x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (htraj : IsDPSTrajectory net prob γ x g) {C₁ : ℝ}
    (hgrad : ∀ i : V, Optimization.HasBoundedSubgradOn prob.constraintSet (prob.localObj i) C₁)
    (hγ_pos : ∀ t : ℕ, 1 ≤ t → 0 < γ t)
    (hγ_sq : Summable (fun t ↦ (γ (t + 1)) ^ 2)) (i j : V) :
    Tendsto (fun t ↦ ‖x t i - x t j‖) atTop (𝓝 0) := by
  obtain ⟨_, hcons, _⟩ := dps_consensus_estimates hnet htraj hgrad hγ_pos hγ_sq
  have hshift : Tendsto (fun k ↦ ‖x (k + 1) i - x (k + 1) j‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (hcons i).add (hcons j))
    simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub
      (x (k + 1) i) ((Fintype.card V : ℝ)⁻¹ • ∑ l : V, x (k + 1) l) (x (k + 1) j)
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

end Fact1Consensus

end Papers.arxiv_2101_06917

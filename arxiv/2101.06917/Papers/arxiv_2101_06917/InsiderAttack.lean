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

public import Papers.arxiv_2101_06917.GossipAttackModel
public import Papers.arxiv_2101_06917.SystemModel

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# State-Steering Convergence Under Insider Data-Injection Attacks

This module formalizes Fact 2 of Section II-A of
Wu, Li, Zhang, and Lin, *"Detection of Insider Attacks in Distributed Projected Subgradient
Algorithms"* (`arXiv:2101.06917v1`), building on `Defs`, `SystemModel`, and `GossipAttackModel`
using standard Lean axioms:

- `fact2_attack_convergence`, `fact2_attack_convergence_tendsto_nhds`,
  `fact2_attack_convergence_zero_noise`, `fact2_attack_convergence_of_compact`:
  state-steering convergence $\lim_{t \to \infty} \max_{i \in \mathcal{V}_t}
  \|\mathbf{x}_i(t) - \boldsymbol{\alpha}\| = 0$ under repaired Assumption 1
  (`IsPeriodicNetworkWithSelfLoops`), Assumption 2 (`IsAttackConnected`), target feasibility
  $\boldsymbol{\alpha} \in X$, and bounded subgradients on $X$ (or compactness of $X$).
- `fact2_counterexample_without_self_loops`, `fact2_counterexample_target_outside_constraint`:
  sharp counterexamples showing necessity of $A_{ii}(t) \ge \zeta$ and $\boldsymbol{\alpha} \in X$.
-/

public section

namespace Papers.arxiv_2101_06917

open Filter Finset Topology
open scoped BigOperators Matrix InnerProductSpace NNReal

/-! ### 1. State-Steering Convergence Proof (Fact 2) -/

section Fact2Proof

private lemma exists_malicious_noise_bound {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {part : AgentPartition V} {r : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (hr_lim : ∀ j ∈ part.malicious, Tendsto (fun t ↦ r t j) atTop (𝓝 0)) :
    ∃ R_r : ℝ, 0 ≤ R_r ∧ ∀ t : ℕ, 1 ≤ t → ∀ j ∈ part.malicious, ‖r t j‖ ≤ R_r := by
  have hr_bdd : ∀ j ∈ part.malicious, ∃ Rj : ℝ, 0 ≤ Rj ∧ ∀ t : ℕ, 1 ≤ t → ‖r t j‖ ≤ Rj := by
    intro j hj
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hr_lim j hj) 1 zero_lt_one
    let S : Finset ℕ := Finset.Icc 1 (max T 1)
    refine ⟨max 1 (S.sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_max_right T 1⟩⟩
      (fun t ↦ ‖r t j‖)), le_trans zero_le_one (le_max_left _ _), fun t ht ↦ ?_⟩
    by_cases htT : t ≤ max T 1
    · exact (Finset.le_sup' (fun s ↦ ‖r s j‖) (Finset.mem_Icc.mpr ⟨ht, htT⟩)).trans
        (le_max_right _ _)
    · have hd := hT t (by omega); rw [dist_zero_right] at hd; exact hd.le.trans (le_max_left _ _)
  choose Rj hRj_nn hRj_bd using hr_bdd
  exact ⟨∑ j ∈ part.malicious.attach, Rj j.1 j.2,
    Finset.sum_nonneg fun j _ ↦ hRj_nn j.1 j.2, fun t ht j hj ↦ (hRj_bd j hj t ht).trans
      (Finset.single_le_sum (fun u _ ↦ hRj_nn u.1 u.2) (Finset.mem_attach _ ⟨j, hj⟩))⟩

private lemma attack_subgrad_linear_bound {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (hnet : IsPeriodicNetworkWithSelfLoops net ζ B₀)
    {prob : DistributedConvexProblem V d} {part : AgentPartition V}
    {B₁ B₂ : ℕ} (hatt : IsAttackConnected net part B₁ B₂)
    {γ : ℕ → ℝ} {α : EuclideanSpace ℝ (Fin d)} (hα : α ∈ prob.constraintSet)
    {r x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAttackTrajectory net prob part γ α r x g)
    {C₂ R_r : ℝ} (hC₂ : 0 ≤ C₂) (hRr : 0 ≤ R_r)
    (hr_bd : ∀ t : ℕ, 1 ≤ t → ∀ m ∈ part.malicious, ‖r t m‖ ≤ R_r)
    (hgrad : ∀ i ∈ part.trustworthy,
      Optimization.HasBoundedSubgradOn prob.constraintSet (prob.localObj i) C₂)
    {Li : ∀ i ∈ part.trustworthy, ℝ≥0}
    (hLi : ∀ (i : V) (hi : i ∈ part.trustworthy),
      LipschitzOnWith (Li i hi) (prob.localObj i) (Metric.closedBall α (R_r + 1))) :
    let L_max : ℝ := ∑ i ∈ part.trustworthy.attach, (Li i.1 i.2 : ℝ)
    ∀ t : ℕ, 2 ≤ t → ∀ i ∈ part.trustworthy,
      ‖g t i‖ ≤ (2 * C₂ / ζ) *
        Finset.sup' part.trustworthy hatt.nonempty_trustworthy (fun j ↦ ‖x t j - α‖) +
        max C₂ ((C₂ * R_r + L_max * (R_r + 1)) / ζ) := by
  classical
  obtain ⟨hnet₀, hself⟩ := (isPeriodicNetworkWithSelfLoops_iff net ζ B₀).mp hnet
  have hζ0 : 0 < ζ := hnet₀.zeta_pos
  intro L_max t ht i hi
  have ht1 : 1 ≤ t := by omega
  let M : ℝ := Finset.sup' part.trustworthy hatt.nonempty_trustworthy (fun j ↦ ‖x t j - α‖)
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖x t j - α‖) hi)
  let xbar : EuclideanSpace ℝ (Fin d) := neighborFusion (net.weight t) (x t) i
  have hg_sub : g t i ∈ Optimization.hilbertSubdiff (prob.localObj i) xbar :=
    htraj.subgrad t ht1 i hi
  let s : ℝ := ∑ m ∈ part.malicious, net.weight t i m
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun m _ ↦ hnet₀.weight_nonneg ht1 i m
  have hVt_sum : ∑ j ∈ part.trustworthy, net.weight t i j = 1 - s := by
    have hsplit : (∑ j ∈ part.trustworthy, net.weight t i j) + s = 1 := by
      rw [← Finset.sum_union part.disjoint, part.union_eq]
      exact hnet₀.sum_row_weight ht1 i
    linarith
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hxb_mem : xbar ∈ prob.constraintSet := by
      have hm0 : ∀ m ∈ part.malicious, net.weight t i m = 0 := fun m hm ↦ le_antisymm
        ((Finset.single_le_sum (fun u _ ↦ hnet₀.weight_nonneg ht1 i u) hm).trans hs0.symm.le)
        (hnet₀.weight_nonneg ht1 i m)
      have hmz : ∑ m ∈ part.malicious, net.weight t i m • x t m = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by rw [hm0 m hm, zero_smul]
      have hxb_eq : xbar = ∑ j ∈ part.trustworthy, net.weight t i j • x t j := by
        dsimp [xbar]
        rw [neighborFusion_apply, ← part.union_eq, Finset.sum_union part.disjoint, hmz, add_zero]
      rw [hxb_eq]
      exact prob.convex_constraint.sum_mem (fun j _ ↦ hnet₀.weight_nonneg ht1 i j)
        (by rw [hVt_sum, ← hs0, sub_zero]) (fun j hj ↦ htraj.mem_constraintSet_of_two_le ht hj)
    have hg_le : ‖g t i‖ ≤ C₂ := hgrad i hi xbar hxb_mem (g t i) hg_sub
    have hA_nn : 0 ≤ (2 * C₂ / ζ) * M := mul_nonneg (by positivity) hM_nn
    linarith [le_max_left C₂ ((C₂ * R_r + L_max * (R_r + 1)) / ζ)]
  · obtain ⟨m₀, hm₀, hm₀_pos⟩ : ∃ m₀ ∈ part.malicious, 0 < net.weight t i m₀ := by
      by_contra hnone; push Not at hnone
      linarith [Finset.sum_nonpos fun m hm ↦ hnone m hm]
    have hζ_le_s : ζ ≤ s := (hnet.le_weight_of_pos ht1 i m₀ hm₀_pos).trans
      (Finset.single_le_sum (fun m _ ↦ hnet₀.weight_nonneg ht1 i m) hm₀)
    have hζ_le_1s : ζ ≤ 1 - s := (hself t ht1 i).trans
      ((Finset.single_le_sum (fun j _ ↦ hnet₀.weight_nonneg ht1 i j) hi).trans_eq hVt_sum)
    have h1s_pos : 0 < 1 - s := hζ0.trans_le hζ_le_1s
    have hs_lt_one : s < 1 := by linarith
    let p : EuclideanSpace ℝ (Fin d) :=
      (1 - s)⁻¹ • ∑ j ∈ part.trustworthy, net.weight t i j • x t j
    let r_avg : EuclideanSpace ℝ (Fin d) :=
      s⁻¹ • ∑ m ∈ part.malicious, net.weight t i m • r t m
    have hp_eq_sum : p = ∑ j ∈ part.trustworthy, ((1 - s)⁻¹ * net.weight t i j) • x t j := by
      dsimp [p]; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
    have hp_wsum : ∑ j ∈ part.trustworthy, (1 - s)⁻¹ * net.weight t i j = 1 := by
      rw [← Finset.mul_sum, hVt_sum, inv_mul_cancel₀ h1s_pos.ne']
    have hp_mem : p ∈ prob.constraintSet := by
      rw [hp_eq_sum]
      exact prob.convex_constraint.sum_mem
        (fun j _ ↦ mul_nonneg (inv_nonneg.mpr h1s_pos.le) (hnet₀.weight_nonneg ht1 i j))
        hp_wsum (fun j hj ↦ htraj.mem_constraintSet_of_two_le ht hj)
    have hp_norm : ‖p - α‖ ≤ M := by
      have hp_diff : p - α =
          ∑ j ∈ part.trustworthy, ((1 - s)⁻¹ * net.weight t i j) • (x t j - α) := by
        have hα_sum : α = ∑ j ∈ part.trustworthy, ((1 - s)⁻¹ * net.weight t i j) • α := by
          rw [← Finset.sum_smul, hp_wsum, one_smul]
        conv_lhs => rw [hp_eq_sum, hα_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
      rw [hp_diff]
      calc ‖∑ j ∈ part.trustworthy, ((1 - s)⁻¹ * net.weight t i j) • (x t j - α)‖
          ≤ ∑ j ∈ part.trustworthy, ((1 - s)⁻¹ * net.weight t i j) * ‖x t j - α‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg
                (mul_nonneg (inv_nonneg.mpr h1s_pos.le) (hnet₀.weight_nonneg ht1 i j))])
        _ ≤ ∑ j ∈ part.trustworthy, ((1 - s)⁻¹ * net.weight t i j) * M :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun w ↦ ‖x t w - α‖) hj)
              (mul_nonneg (inv_nonneg.mpr h1s_pos.le) (hnet₀.weight_nonneg ht1 i j))
        _ = M := by rw [← Finset.sum_mul, hp_wsum, one_mul]
    have hr_avg_norm : ‖r_avg‖ ≤ R_r := by
      dsimp [r_avg]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      have hs_rr : ∑ m ∈ part.malicious, net.weight t i m * R_r = s * R_r := by
        rw [← Finset.sum_mul]
      calc s⁻¹ * ‖∑ m ∈ part.malicious, net.weight t i m • r t m‖
          ≤ s⁻¹ * ∑ m ∈ part.malicious, net.weight t i m * ‖r t m‖ :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦
              by rw [norm_smul, Real.norm_of_nonneg (hnet₀.weight_nonneg ht1 i m)]))
              (inv_nonneg.mpr hs_pos.le)
        _ ≤ s⁻¹ * (s * R_r) := by
            rw [← hs_rr]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦
              mul_le_mul_of_nonneg_left (hr_bd t ht1 m hm) (hnet₀.weight_nonneg ht1 i m))
              (inv_nonneg.mpr hs_pos.le)
        _ = R_r := by rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
    have hxb_eq : xbar = (1 - s) • p + s • (α + r_avg) := by
      have h1 : (1 - s) • p = ∑ j ∈ part.trustworthy, net.weight t i j • x t j := by
        dsimp [p]; rw [smul_smul, mul_inv_cancel₀ h1s_pos.ne', one_smul]
      have h2 : s • (α + r_avg) = ∑ m ∈ part.malicious, net.weight t i m • x t m := by
        have hb : s • r_avg = ∑ m ∈ part.malicious, net.weight t i m • r t m := by
          dsimp [r_avg]; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
        rw [smul_add, show s • α = ∑ m ∈ part.malicious, net.weight t i m • α by
          rw [← Finset.sum_smul], hb, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m hm ↦ by rw [← smul_add, htraj.malicious_eq t ht1 m hm]
      dsimp [xbar]
      rw [neighborFusion_apply, ← part.union_eq, Finset.sum_union part.disjoint, h1, h2]
    by_cases hg0 : g t i = 0
    · rw [hg0, norm_zero]
      exact add_nonneg (mul_nonneg (by positivity) hM_nn) (hC₂.trans (le_max_left _ _))
    · let e : EuclideanSpace ℝ (Fin d) := ‖g t i‖⁻¹ • g t i
      let y : EuclideanSpace ℝ (Fin d) := α + r_avg + (ζ / s) • e
      have he_norm : ‖e‖ = 1 := by
        dsimp [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg0)]
      have hζs_nn : 0 ≤ ζ / s := div_nonneg hζ0.le hs_pos.le
      have hζs_le : ζ / s ≤ 1 := (div_le_one hs_pos).mpr hζ_le_s
      have hy_ball : y ∈ Metric.closedBall α (R_r + 1) := by
        rw [Metric.mem_closedBall, dist_eq_norm, show y - α = r_avg + (ζ / s) • e by
          dsimp [y]; abel]
        calc ‖r_avg + (ζ / s) • e‖ ≤ ‖r_avg‖ + ‖(ζ / s) • e‖ := norm_add_le _ _
          _ = ‖r_avg‖ + (ζ / s) * ‖e‖ := by rw [norm_smul (ζ / s) e, Real.norm_of_nonneg hζs_nn]
          _ ≤ R_r + 1 := by rw [he_norm]; linarith
      have hconv_pt : xbar + ζ • e = (1 - s) • p + s • y := by
        dsimp [y]
        rw [smul_add, smul_smul s (ζ / s) e, mul_div_cancel₀ _ hs_pos.ne', ← add_assoc, ← hxb_eq]
      have hsub_lb : prob.localObj i xbar + ζ * ‖g t i‖ ≤ prob.localObj i (xbar + ζ • e) := by
        have h1 := Optimization.mem_hilbertSubdiff_iff.mp hg_sub (xbar + ζ • e)
        have hinner : ⟪g t i, (xbar + ζ • e) - xbar⟫_ℝ = ζ * ‖g t i‖ := by
          rw [add_sub_cancel_left, real_inner_smul_right]; dsimp [e]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
          field_simp [norm_ne_zero_iff.mpr hg0]
        linarith
      have hconv_ub : prob.localObj i (xbar + ζ • e) ≤
          (1 - s) * prob.localObj i p + s * prob.localObj i y := by
        rw [hconv_pt]
        exact (prob.convexOn_localObj i).2 (Set.mem_univ p) (Set.mem_univ y)
          h1s_pos.le hs_pos.le (by ring)
      have hsub_p : prob.localObj i p - prob.localObj i xbar ≤ C₂ * (M + R_r) := by
        obtain ⟨gp, hgp⟩ := (convexOn_univ_isSubdifferentiableOn
          (prob.convexOn_localObj i) prob.constraintSet) p hp_mem
        have h1 := Optimization.mem_hilbertSubdiff_iff.mp hgp xbar
        have hneg : -⟪gp, xbar - p⟫_ℝ = ⟪gp, p - xbar⟫_ℝ := by rw [← inner_neg_right, neg_sub]
        have hnorm_xbp : ‖xbar - p‖ ≤ M + R_r := by
          rw [show xbar - p = s • (r_avg - (p - α)) by
            rw [hxb_eq]; simp only [sub_smul, one_smul, smul_sub, smul_add]; abel,
            norm_smul, Real.norm_of_nonneg hs_pos.le]
          calc s * ‖r_avg - (p - α)‖ ≤ s * (‖r_avg‖ + ‖p - α‖) :=
                mul_le_mul_of_nonneg_left (norm_sub_le _ _) hs_pos.le
            _ ≤ 1 * (R_r + M) := mul_le_mul hs_lt_one.le (by linarith)
                (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
            _ = M + R_r := by ring
        calc prob.localObj i p - prob.localObj i xbar ≤ ⟪gp, p - xbar⟫_ℝ := by linarith
          _ ≤ ‖gp‖ * ‖xbar - p‖ := by rw [norm_sub_rev]; exact real_inner_le_norm _ _
          _ ≤ C₂ * (M + R_r) := mul_le_mul (hgrad i hi p hp_mem gp hgp) hnorm_xbp
              (norm_nonneg _) hC₂
      have hlip_pα : prob.localObj i α - prob.localObj i p ≤ C₂ * M :=
        (le_abs_self _).trans ((abs_sub_le_of_hasBoundedSubgradOn
          (convexOn_univ_isSubdifferentiableOn (prob.convexOn_localObj i) prob.constraintSet)
          (hgrad i hi) hα hp_mem).trans
          (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hp_norm) hC₂))
      have hlip_yα : prob.localObj i y - prob.localObj i α ≤ L_max * (R_r + 1) := by
        have hd := (hLi i hi).dist_le_mul y hy_ball α (Metric.mem_closedBall_self (by linarith))
        rw [Real.dist_eq, dist_eq_norm] at hd
        have hy_norm : ‖y - α‖ ≤ R_r + 1 := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hy_ball
        exact (le_abs_self _).trans (hd.trans (mul_le_mul
          (Finset.single_le_sum (fun u _ ↦ (Li u.1 u.2).coe_nonneg) (Finset.mem_attach _ ⟨i, hi⟩))
          hy_norm (norm_nonneg _) (Finset.sum_nonneg fun u _ ↦ (Li u.1 u.2).coe_nonneg)))
      have hζ_norm : ζ * ‖g t i‖ ≤ (2 * C₂) * M + (C₂ * R_r + L_max * (R_r + 1)) := by
        have hs1 : s * (prob.localObj i α - prob.localObj i p) ≤ C₂ * M :=
          (mul_le_mul_of_nonneg_left hlip_pα hs_pos.le).trans
            (mul_le_of_le_one_left (mul_nonneg hC₂ hM_nn) hs_lt_one.le)
        have hs2 : s * (prob.localObj i y - prob.localObj i α) ≤ L_max * (R_r + 1) :=
          (mul_le_mul_of_nonneg_left hlip_yα hs_pos.le).trans (mul_le_of_le_one_left
            (mul_nonneg (Finset.sum_nonneg fun u _ ↦ (Li u.1 u.2).coe_nonneg) (by linarith))
            hs_lt_one.le)
        linarith
      have hdiv : ‖g t i‖ ≤ (2 * C₂ / ζ) * M + (C₂ * R_r + L_max * (R_r + 1)) / ζ := by
        rw [show (2 * C₂ / ζ) * M + (C₂ * R_r + L_max * (R_r + 1)) / ζ =
          ((2 * C₂) * M + (C₂ * R_r + L_max * (R_r + 1))) / ζ by ring]
        exact (le_div_iff₀' hζ0).mpr hζ_norm
      linarith [le_max_right C₂ ((C₂ * R_r + L_max * (R_r + 1)) / ζ)]

/-- **Fact 2**: under Assumptions 1 (with positive self-loops `ζ ≤ A_{ii}(t)`)
and 2, if `α ∈ X`, `γ(t) → 0`, `r_j(t) → 0` for all `j ∈ 𝒱_m`, and each
trustworthy agent's objective has `C₂`-bounded subgradients on `X`, then
`lim_{t → ∞} max_{i ∈ 𝒱_t} ‖x_i(t) - α‖ = 0`. -/
theorem fact2_attack_convergence {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (hnet : IsPeriodicNetworkWithSelfLoops net ζ B₀)
    {prob : DistributedConvexProblem V d} {part : AgentPartition V}
    {B₁ B₂ : ℕ} (hatt : IsAttackConnected net part B₁ B₂)
    {γ : ℕ → ℝ} (hγ_lim : Tendsto γ atTop (𝓝 0))
    {α : EuclideanSpace ℝ (Fin d)} (hα : α ∈ prob.constraintSet)
    {r x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAttackTrajectory net prob part γ α r x g)
    (hr_lim : ∀ j ∈ part.malicious, Tendsto (fun t ↦ r t j) atTop (𝓝 0))
    {C₂ : ℝ} (hgrad : ∀ i ∈ part.trustworthy,
      Optimization.HasBoundedSubgradOn prob.constraintSet (prob.localObj i) C₂) :
    Tendsto (fun t ↦ Finset.sup' part.trustworthy hatt.nonempty_trustworthy
      (fun i ↦ ‖x t i - α‖)) atTop (𝓝 0) := by
  obtain ⟨i₀, hi₀⟩ := hatt.nonempty_trustworthy
  have hC₂ : 0 ≤ C₂ := (hgrad i₀ hi₀).nonneg prob.nonempty_constraint
    (convexOn_univ_isSubdifferentiableOn (prob.convexOn_localObj i₀) prob.constraintSet)
  obtain ⟨hnet₀, _⟩ := (isPeriodicNetworkWithSelfLoops_iff net ζ B₀).mp hnet
  have hζ0 : 0 < ζ := hnet₀.zeta_pos
  obtain ⟨R_r, hRr, hr_bd⟩ := exists_malicious_noise_bound hr_lim
  have hlip_i : ∀ i ∈ part.trustworthy, ∃ Li : ℝ≥0,
      LipschitzOnWith Li (prob.localObj i) (Metric.closedBall α (R_r + 1)) := fun i _ ↦
    (prob.convexOn_localObj i).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall α (R_r + 1))
  choose Li hLi using hlip_i
  exact attack_convergence_of_linear_subgrad_bound hnet hatt hγ_lim hα htraj hr_lim
    (by positivity : 0 ≤ 2 * C₂ / ζ) (hC₂.trans (le_max_left _ _))
    (attack_subgrad_linear_bound hnet hatt hα htraj hC₂ hRr hr_bd hgrad hLi)

/-- Pointwise convergence `lim_{t → ∞} x_i(t) = α` for every trustworthy agent `i ∈ 𝒱_t` under the
hypotheses of `fact2_attack_convergence`. -/
theorem fact2_attack_convergence_tendsto_nhds {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (hnet : IsPeriodicNetworkWithSelfLoops net ζ B₀)
    {prob : DistributedConvexProblem V d} {part : AgentPartition V}
    {B₁ B₂ : ℕ} (hatt : IsAttackConnected net part B₁ B₂)
    {γ : ℕ → ℝ} (hγ_lim : Tendsto γ atTop (𝓝 0))
    {α : EuclideanSpace ℝ (Fin d)} (hα : α ∈ prob.constraintSet)
    {r x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAttackTrajectory net prob part γ α r x g)
    (hr_lim : ∀ j ∈ part.malicious, Tendsto (fun t ↦ r t j) atTop (𝓝 0))
    {C₂ : ℝ} (hgrad : ∀ i ∈ part.trustworthy,
      Optimization.HasBoundedSubgradOn prob.constraintSet (prob.localObj i) C₂)
    {i : V} (hi : i ∈ part.trustworthy) :
    Tendsto (fun t ↦ x t i) atTop (𝓝 α) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ Finset.le_sup' (fun j ↦ ‖x t j - α‖) hi)
    (fact2_attack_convergence hnet hatt hγ_lim hα htraj hr_lim hgrad)

/-- **Fact 2 under zero attack noise (`r_j(t) = 0`)**: specialization of
`fact2_attack_convergence` when attackers broadcast the unperturbed target state `α`. -/
theorem fact2_attack_convergence_zero_noise {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (hnet : IsPeriodicNetworkWithSelfLoops net ζ B₀)
    {prob : DistributedConvexProblem V d} {part : AgentPartition V}
    {B₁ B₂ : ℕ} (hatt : IsAttackConnected net part B₁ B₂)
    {γ : ℕ → ℝ} (hγ_lim : Tendsto γ atTop (𝓝 0))
    {α : EuclideanSpace ℝ (Fin d)} (hα : α ∈ prob.constraintSet)
    {r x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAttackTrajectory net prob part γ α r x g)
    (hr0 : ∀ t : ℕ, 1 ≤ t → ∀ j ∈ part.malicious, r t j = 0)
    {C₂ : ℝ} (hgrad : ∀ i ∈ part.trustworthy,
      Optimization.HasBoundedSubgradOn prob.constraintSet (prob.localObj i) C₂) :
    Tendsto (fun t ↦ Finset.sup' part.trustworthy hatt.nonempty_trustworthy
      (fun i ↦ ‖x t i - α‖)) atTop (𝓝 0) :=
  fact2_attack_convergence hnet hatt hγ_lim hα htraj (fun j hj ↦
    tendsto_const_nhds.congr' <|
      Filter.eventually_ge_atTop 1 |>.mono fun t ht ↦ (hr0 t ht j hj).symm) hgrad

/-- **Fact 2 on compact constraint sets**: when `X` is compact, global convexity of `f_i`
automatically supplies uniform subgradient bounds on `X`, requiring no explicit `C₂`
hypothesis. -/
theorem fact2_attack_convergence_of_compact {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (hnet : IsPeriodicNetworkWithSelfLoops net ζ B₀)
    {prob : DistributedConvexProblem V d} (hcomp : IsCompact prob.constraintSet)
    {part : AgentPartition V} {B₁ B₂ : ℕ} (hatt : IsAttackConnected net part B₁ B₂)
    {γ : ℕ → ℝ} (hγ_lim : Tendsto γ atTop (𝓝 0))
    {α : EuclideanSpace ℝ (Fin d)} (hα : α ∈ prob.constraintSet)
    {r x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAttackTrajectory net prob part γ α r x g)
    (hr_lim : ∀ j ∈ part.malicious, Tendsto (fun t ↦ r t j) atTop (𝓝 0)) :
    Tendsto (fun t ↦ Finset.sup' part.trustworthy hatt.nonempty_trustworthy
      (fun i ↦ ‖x t i - α‖)) atTop (𝓝 0) := by
  obtain ⟨R₁, hR₁⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₁ 0
  have hlip_i : ∀ i ∈ part.trustworthy, ∃ Li : ℝ≥0,
      LipschitzOnWith Li (prob.localObj i) (Metric.closedBall 0 (R + 1)) := fun i _ ↦
    (prob.convexOn_localObj i).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall 0 (R + 1))
  choose Li hLi using hlip_i
  refine fact2_attack_convergence hnet hatt hγ_lim hα htraj hr_lim
    (C₂ := ∑ i ∈ part.trustworthy.attach, (Li i.1 i.2 : ℝ)) fun i hi z hz g hg ↦ ?_
  have hz_norm : ‖z‖ ≤ R := by
    have h1 : ‖z‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ hz
    exact h1.trans (le_max_left _ _)
  have hz_mem : z ∈ Metric.closedBall 0 (R + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  by_cases hg0 : g = 0
  · rw [hg0, norm_zero]; exact Finset.sum_nonneg fun u _ ↦ (Li u.1 u.2).coe_nonneg
  · set y : EuclideanSpace ℝ (Fin d) := z + ‖g‖⁻¹ • g
    have hyz : y - z = ‖g‖⁻¹ • g := add_sub_cancel_left z _
    have hyz_norm : ‖y - z‖ = 1 := by
      rw [hyz, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg0)]
    have hy_mem : y ∈ Metric.closedBall 0 (R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right, ← add_sub_cancel z y]
      exact (norm_add_le _ _).trans (by linarith)
    have hsub_ineq : prob.localObj i z + ‖g‖ ≤ prob.localObj i y := by
      have h1 := Optimization.mem_hilbertSubdiff_iff.mp hg y
      have hinner : ⟪g, y - z⟫_ℝ = ‖g‖ := by
        rw [hyz, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg0), one_mul]
      linarith
    have hlip_ineq : prob.localObj i y - prob.localObj i z ≤ (Li i hi : ℝ) := by
      have hd := (hLi i hi).dist_le_mul y hy_mem z hz_mem
      rw [Real.dist_eq, dist_eq_norm, hyz_norm, mul_one] at hd
      exact (le_abs_self _).trans hd
    exact (by linarith : ‖g‖ ≤ (Li i hi : ℝ)).trans
      (Finset.single_le_sum (fun u _ ↦ (Li u.1 u.2).coe_nonneg) (Finset.mem_attach _ ⟨i, hi⟩))

end Fact2Proof

/-! ### 2. Self-Loop and Target-Feasibility Counterexamples for Fact 2 -/

section Fact2Counterexamples

private lemma tendsto_one_div_nat_zero : Tendsto (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [one_div] using h

private lemma hasBoundedSubgradOn_const_zero {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (part : AgentPartition V) (X : Set (EuclideanSpace ℝ (Fin d))) :
    ∀ i ∈ part.trustworthy, Optimization.HasBoundedSubgradOn X (fun _ ↦ (0 : ℝ)) 0 := by
  intro _ _ x _ g hg
  have hg0 : g = 0 := by
    have h1 := Optimization.mem_hilbertSubdiff_iff.mp hg (x + g)
    simp only [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
    exact norm_le_zero_iff.mp (by nlinarith [sq_nonneg ‖g‖])
  simp [hg0]

/-- Weight matrix `W(t)` for the 4-agent periodic counterexample without self-loops:
- `t % 4 = 1`: transposition `(0 1)`
- `t % 4 = 2`: transposition `(1 2)`
- `t % 4 = 3`: transposition `(0 2)`
- `t % 4 = 0`: `1 / 2` averaging on `{0, 3}` and identity on `{1, 2}`. -/
noncomputable def fourAgentNoLoopWeight (t : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if t % 4 = 1 then
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1 else 0
    else if t % 4 = 2 then
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then 1 else 0
    else if t % 4 = 3 then
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then 1 else 0
    else
      if (i = 0 ∨ i = 3) ∧ (j = 0 ∨ j = 3) then (1 / 2 : ℝ) else if i = j then 1 else 0

/-- Definitional unfolding of `fourAgentNoLoopWeight`. -/
theorem fourAgentNoLoopWeight_def (t : ℕ) :
    fourAgentNoLoopWeight t =
      Matrix.of fun i j ↦
        if t % 4 = 1 then
          if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1 else 0
        else if t % 4 = 2 then
          if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then 1 else 0
        else if t % 4 = 3 then
          if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then 1 else 0
        else
          if (i = 0 ∨ i = 3) ∧ (j = 0 ∨ j = 3) then (1 / 2 : ℝ)
          else if i = j then 1 else 0 := by
  unfold fourAgentNoLoopWeight; rfl

/-- 4-agent periodic network with `𝒱_t = {0, 1, 2}` and `𝒱_m = {3}` lacking self-loops at `0, 1`
on steps `t % 4 = 1`. -/
noncomputable def fourAgentNoLoopNetwork : TimeVaryingNetwork (Fin 4) where
  adj t := SimpleGraph.fromRel (fun i j ↦ fourAgentNoLoopWeight t i j ≠ 0)
  weight := fourAgentNoLoopWeight
  weight_eq_zero_of_not_adj _ _ i j hij hnot := by by_contra hne; exact hnot ⟨hij, Or.inl hne⟩

/-- Definitional unfolding of `fourAgentNoLoopNetwork`. -/
theorem fourAgentNoLoopNetwork_def :
    fourAgentNoLoopNetwork =
      { adj := fun t ↦ SimpleGraph.fromRel (fun i j ↦ fourAgentNoLoopWeight t i j ≠ 0)
        weight := fourAgentNoLoopWeight
        weight_eq_zero_of_not_adj := fun _ _ _ _ hij hnot ↦ by
          by_contra hne; exact hnot ⟨hij, Or.inl hne⟩ } := by
  unfold fourAgentNoLoopNetwork; rfl

/-- Agent partition of `Fin 4` into `𝒱_t = {0, 1, 2}` and `𝒱_m = {3}`. -/
def fourAgentPartition : AgentPartition (Fin 4) where
  trustworthy := {0, 1, 2}
  malicious := {3}
  disjoint := by decide
  union_eq := by decide

/-- Definitional unfolding of `fourAgentPartition`. -/
theorem fourAgentPartition_def :
    fourAgentPartition =
      { trustworthy := {0, 1, 2}, malicious := {3},
        disjoint := by decide, union_eq := by decide } := by
  unfold fourAgentPartition; rfl

/-- Unconstrained zero-objective convex problem on `ℝ^1` for `Fin 4`. -/
noncomputable def fourAgentZeroProblem : DistributedConvexProblem (Fin 4) 1 where
  constraintSet := Set.univ
  localObj _ _ := 0
  nonempty_constraint := Set.univ_nonempty
  isClosed_constraint := isClosed_univ
  convex_constraint := convex_univ
  convexOn_localObj _ := convexOn_const 0 convex_univ

/-- Definitional unfolding of `fourAgentZeroProblem`. -/
theorem fourAgentZeroProblem_def :
    fourAgentZeroProblem =
      { constraintSet := Set.univ, localObj := fun _ _ ↦ 0,
        nonempty_constraint := Set.univ_nonempty, isClosed_constraint := isClosed_univ,
        convex_constraint := convex_univ,
        convexOn_localObj := fun _ ↦ convexOn_const 0 convex_univ } := by
  unfold fourAgentZeroProblem; rfl

private lemma fourAgentNoLoopWeight_ds (t : ℕ) :
    fourAgentNoLoopWeight t ∈ doublyStochastic ℝ (Fin 4) := by
  rw [mem_doublyStochastic_iff_sum]
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases hmod with h | h | h | h <;> fin_cases i <;> fin_cases j <;> simp [fourAgentNoLoopWeight,
    h]
  · rcases hmod with h | h | h | h <;> fin_cases i <;>
      simp [fourAgentNoLoopWeight, h, Fin.sum_univ_four] <;> norm_num
  · rcases hmod with h | h | h | h <;> fin_cases j <;>
      simp [fourAgentNoLoopWeight, h, Fin.sum_univ_four] <;> norm_num

private lemma fourAgentNoLoopWeight_symm (t : ℕ) : (fourAgentNoLoopWeight t).IsSymm := by
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [fourAgentNoLoopWeight, h]

private lemma fourAgentNoLoopWeight_pos_ge_half (t : ℕ) (i j : Fin 4)
    (h : fourAgentNoLoopWeight t i j ≠ 0) : (1 / 2 : ℝ) ≤ fourAgentNoLoopWeight t i j := by
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with hm | hm | hm | hm <;>
    fin_cases i <;> fin_cases j <;> simp [fourAgentNoLoopWeight, hm] at h ⊢ <;> norm_num

/-- Periodic base state vector `(0, 1, -1, 0)` cycled through `Fin 4` by `t % 4`. -/
def fourAgentBaseState (m : ℕ) (i : Fin 4) : ℝ :=
  if m = 0 then if i = 1 then -1 else if i = 2 then 1 else 0
  else if m = 1 then if i = 1 then 1 else if i = 2 then -1 else 0
  else if m = 2 then if i = 0 then 1 else if i = 2 then -1 else 0
  else if m = 3 then if i = 0 then 1 else if i = 1 then -1 else 0
  else 0

/-- Definitional unfolding of `fourAgentBaseState`. -/
theorem fourAgentBaseState_def (m : ℕ) (i : Fin 4) :
    fourAgentBaseState m i =
      if m = 0 then if i = 1 then -1 else if i = 2 then 1 else 0
      else if m = 1 then if i = 1 then 1 else if i = 2 then -1 else 0
      else if m = 2 then if i = 0 then 1 else if i = 2 then -1 else 0
      else if m = 3 then if i = 0 then 1 else if i = 1 then -1 else 0
      else 0 := by
  unfold fourAgentBaseState; rfl

private lemma fourAgent_step_formula (t : ℕ) (ht : 1 ≤ t) :
    let x : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 1) :=
      fun s i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
        (if Odd ((s - 1) / 4) then (-1 : ℝ) else 1) * fourAgentBaseState (s % 4) i)
    ∀ i : Fin 4, neighborFusion (fourAgentNoLoopNetwork.weight t) (x t) i = x (t + 1) i := by
  intro x i
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  ext k; fin_cases k
  rcases hmod with hm | hm | hm | hm
  · have hm1 : (t + 1) % 4 = 1 := by omega
    have hdiv : t / 4 = (t - 1) / 4 + 1 := by omega
    by_cases hodd : Odd ((t - 1) / 4)
    · have hodd1 : ¬ Odd ((t - 1) / 4 + 1) := by simpa [Nat.odd_add_one] using hodd
      fin_cases i <;> simp [x, neighborFusion_apply, Fin.sum_univ_four, fourAgentNoLoopNetwork,
        fourAgentNoLoopWeight, fourAgentBaseState, hm, hm1, hdiv, hodd, hodd1]
    · have hodd1 : Odd ((t - 1) / 4 + 1) := Nat.odd_add_one.mpr hodd
      fin_cases i <;> simp [x, neighborFusion_apply, Fin.sum_univ_four, fourAgentNoLoopNetwork,
        fourAgentNoLoopWeight, fourAgentBaseState, hm, hm1, hdiv, hodd, hodd1]
  all_goals
    have hdiv : t / 4 = (t - 1) / 4 := by omega
    fin_cases i <;> simp [x, neighborFusion_apply, fourAgentNoLoopNetwork, fourAgentNoLoopWeight,
      fourAgentBaseState, hm, show (t + 1) % 4 = (t % 4 + 1) % 4 by omega, hdiv]

/-- **Self-loop necessity counterexample (`\label{ass:graph}` / `\label{fact:att}`)**: without the
self-loop
condition `A_{ii}(t) ≥ ζ`, `fourAgentNoLoopNetwork` satisfies every hypothesis of Assumption 1
(`ζ = 1 / 2`, `B₀ = 4`), Assumption 2 (`B₁ = 4`, `B₂ = 4`), and Fact 2 (`γ(t) = 1 / t`, `r = 0`,
`C₂ = 0`, `α = 0 ∈ X`), yet `max_{i ∈ 𝒱_t} ‖x_i(t) - α‖ = 1` for all `t ≥ 1`. -/
theorem fact2_counterexample_without_self_loops :
    let γ : ℕ → ℝ := fun t ↦ 1 / (t : ℝ)
    let α : EuclideanSpace ℝ (Fin 1) := 0
    let r : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let x : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 1) :=
      fun s i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
        (if Odd ((s - 1) / 4) then (-1 : ℝ) else 1) * fourAgentBaseState (s % 4) i)
    let g : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    IsPeriodicNetwork fourAgentNoLoopNetwork (1 / 2) 4 ∧
      IsAttackConnected fourAgentNoLoopNetwork fourAgentPartition 4 4 ∧
      IsAttackTrajectory fourAgentNoLoopNetwork fourAgentZeroProblem fourAgentPartition
        γ α r x g ∧
      α ∈ fourAgentZeroProblem.constraintSet ∧
      Tendsto γ atTop (𝓝 0) ∧
      (∀ j ∈ fourAgentPartition.malicious, Tendsto (fun t ↦ r t j) atTop (𝓝 0)) ∧
      (∀ i ∈ fourAgentPartition.trustworthy,
        Optimization.HasBoundedSubgradOn fourAgentZeroProblem.constraintSet
          (fourAgentZeroProblem.localObj i) 0) ∧
      (∀ t : ℕ, 1 ≤ t →
        Finset.sup' fourAgentPartition.trustworthy
          ⟨0, by simp [fourAgentPartition]⟩ (fun i ↦ ‖x t i - α‖) = 1) := by
  dsimp only
  have hadj_mod : ∀ (t r : ℕ), ∃ l ∈ Finset.Icc 1 4, (t + l) % 4 = r % 4 := fun t r ↦
    ⟨1 + (r % 4 + 3 - t % 4) % 4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hnet : IsPeriodicNetwork fourAgentNoLoopNetwork (1 / 2) 4 := by
    rw [isPeriodicNetwork_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, by omega, ?_,
      fun t _ ↦ fourAgentNoLoopWeight_ds t, fun t _ ↦ fourAgentNoLoopWeight_symm t, fun t _ ↦ ?_⟩
    · intro t _ i j hadj
      change (1 / 2 : ℝ) ≤ fourAgentNoLoopWeight t i j
      rcases hadj with ⟨_, hne | hne⟩
      · exact fourAgentNoLoopWeight_pos_ge_half t i j hne
      · rw [(fourAgentNoLoopWeight_symm t).apply]; exact fourAgentNoLoopWeight_pos_ge_half t j i hne
    · have hedge : ∀ r (a b : Fin 4), a ≠ b →
          (∀ l, (t + l) % 4 = r % 4 → fourAgentNoLoopWeight (t + l) a b ≠ 0) →
          (unionGraphFrom fourAgentNoLoopNetwork.adj t 4).Adj a b := fun r a b hab hw ↦ by
        obtain ⟨l, hl, hmod⟩ := hadj_mod t r; exact ⟨l, hl, hab, Or.inl (hw l hmod)⟩
      have h01 := hedge 1 0 1 (by decide) fun _ h ↦ by simp [fourAgentNoLoopWeight, h]
      have h12 := hedge 2 1 2 (by decide) fun _ h ↦ by simp [fourAgentNoLoopWeight, h]
      have h03 := hedge 0 0 3 (by decide) fun _ h ↦ by simp [fourAgentNoLoopWeight, h]
      refine ⟨fun u v ↦ ?_⟩
      have hreach0 : ∀ w : Fin 4,
          (unionGraphFrom fourAgentNoLoopNetwork.adj t 4).Reachable 0 w := fun w ↦ by
        fin_cases w <;> first | exact .refl 0 | exact h01.reachable |
          exact h01.reachable.trans h12.reachable | exact h03.reachable
      exact (hreach0 u).symm.trans (hreach0 v)
  have hatt : IsAttackConnected fourAgentNoLoopNetwork fourAgentPartition 4 4 := by
    rw [isAttackConnected_iff]
    refine ⟨by omega, by omega, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hm : ∀ i : Fin 4, i ≠ 3 → i ∈ (fourAgentPartition.trustworthy : Set (Fin 4)) :=
        fun i hi ↦ by fin_cases i <;> simp_all [fourAgentPartition]
      let G := unionGraphFrom (fun s ↦ (fourAgentNoLoopNetwork.adj s).induce
        (fourAgentPartition.trustworthy : Set (Fin 4))) t 4
      refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, nonempty := ⟨⟨0, hm 0 (by decide)⟩⟩ }
      obtain ⟨l₁, hl₁, hm₁⟩ := hadj_mod t 1
      obtain ⟨l₂, hl₂, hm₂⟩ := hadj_mod t 2
      have hg01 : G.Adj ⟨0, hm 0 (by decide)⟩ ⟨1, hm 1 (by decide)⟩ :=
        ⟨l₁, hl₁, fun h ↦ by simp at h, Or.inl (by simp [fourAgentNoLoopWeight, hm₁])⟩
      have hg12 : G.Adj ⟨1, hm 1 (by decide)⟩ ⟨2, hm 2 (by decide)⟩ :=
        ⟨l₂, hl₂, fun h ↦ by simp at h, Or.inl (by simp [fourAgentNoLoopWeight, hm₂])⟩
      have hreach0 : ∀ w : ↥(fourAgentPartition.trustworthy : Set (Fin 4)),
          G.Reachable ⟨0, hm 0 (by decide)⟩ w := fun ⟨w, hw⟩ ↦ by
        have hw' : w ∈ fourAgentPartition.trustworthy := by simpa using hw
        simp only [fourAgentPartition, Finset.mem_insert, Finset.mem_singleton] at hw'
        rcases hw' with rfl | rfl | rfl
        · exact .refl _
        · exact hg01.reachable
        · exact hg01.reachable.trans hg12.reachable
      exact (hreach0 ⟨u, hu⟩).symm.trans (hreach0 ⟨v, hv⟩)
    · refine ⟨(4 - t % 4) % 4, Finset.mem_range.mpr (by omega), 0, by simp [fourAgentPartition],
        3, by simp [fourAgentPartition], by decide, Or.inl ?_⟩
      simp [fourAgentNoLoopWeight, show (t + (4 - t % 4) % 4) % 4 = 0 by omega]
  have htraj : IsAttackTrajectory fourAgentNoLoopNetwork fourAgentZeroProblem fourAgentPartition
      (fun t ↦ 1 / (t : ℝ)) 0 (fun _ _ ↦ 0)
      (fun s i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
        (if Odd ((s - 1) / 4) then (-1 : ℝ) else 1) * fourAgentBaseState (s % 4) i))
      (fun _ _ ↦ 0) := by
    rw [isAttackTrajectory_iff]
    refine ⟨fun _ _ _ _ ↦ Optimization.mem_hilbertSubdiff_iff.mpr fun _ ↦ by
      simp [fourAgentZeroProblem], fun t ht i _ ↦ ?_, fun s _ j hj ↦ ?_⟩
    · simp only [fourAgentZeroProblem, dpsStep_apply, smul_zero, sub_zero,
        Optimization.metricProj_eq_self (Set.mem_univ _)]
      exact (fourAgent_step_formula t ht i).symm
    · have hj3 : j = 3 := by simpa [fourAgentPartition] using hj
      subst hj3; ext k; fin_cases k
      rcases (by omega : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3) with hm | hm | hm | hm <;>
        simp [fourAgentBaseState, hm]
  have hsup : ∀ t : ℕ, 1 ≤ t →
      Finset.sup' fourAgentPartition.trustworthy ⟨0, by simp [fourAgentPartition]⟩
        (fun i ↦ ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦
          (if Odd ((t - 1) / 4) then (-1 : ℝ) else 1) * fourAgentBaseState (t % 4) i) :
          EuclideanSpace ℝ (Fin 1)) - 0‖) = 1 := fun t _ ↦ by
    have hnorm_i : ∀ i : Fin 4,
        ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦
          (if Odd ((t - 1) / 4) then (-1 : ℝ) else 1) * fourAgentBaseState (t % 4) i) :
          EuclideanSpace ℝ (Fin 1)) - 0‖ = |fourAgentBaseState (t % 4) i| := fun i ↦ by
      rw [sub_zero, EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      simp only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_mul]; split_ifs <;> norm_num
    simp_rw [hnorm_i]
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) ?_
    · simp only [fourAgentPartition, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> rcases hmod with hm | hm | hm | hm <;>
        simp [fourAgentBaseState, hm]
    · refine le_trans ?_ (Finset.le_sup' (fun i ↦ |fourAgentBaseState (t % 4) i|)
        (show (if t % 4 ≤ 1 then (1 : Fin 4) else 0) ∈ fourAgentPartition.trustworthy by
          split_ifs <;> simp [fourAgentPartition]))
      rcases hmod with hm | hm | hm | hm <;> simp [fourAgentBaseState, hm]
  exact ⟨hnet, hatt, htraj, Set.mem_univ _, tendsto_one_div_nat_zero, fun _ _ ↦ tendsto_const_nhds,
    hasBoundedSubgradOn_const_zero fourAgentPartition fourAgentZeroProblem.constraintSet, hsup⟩

/-- Explicit non-convergence of the state-steering error under
`fact2_counterexample_without_self_loops`. -/
theorem fact2_not_attack_convergence_without_self_loops :
    let γ : ℕ → ℝ := fun t ↦ 1 / (t : ℝ)
    let α : EuclideanSpace ℝ (Fin 1) := 0
    let r : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let x : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 1) :=
      fun s i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
        (if Odd ((s - 1) / 4) then (-1 : ℝ) else 1) * fourAgentBaseState (s % 4) i)
    let g : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    IsPeriodicNetwork fourAgentNoLoopNetwork (1 / 2) 4 ∧
      IsAttackConnected fourAgentNoLoopNetwork fourAgentPartition 4 4 ∧
      IsAttackTrajectory fourAgentNoLoopNetwork fourAgentZeroProblem fourAgentPartition
        γ α r x g ∧
      α ∈ fourAgentZeroProblem.constraintSet ∧
      Tendsto γ atTop (𝓝 0) ∧
      (∀ j ∈ fourAgentPartition.malicious, Tendsto (fun t ↦ r t j) atTop (𝓝 0)) ∧
      (∀ i ∈ fourAgentPartition.trustworthy,
        Optimization.HasBoundedSubgradOn fourAgentZeroProblem.constraintSet
          (fourAgentZeroProblem.localObj i) 0) ∧
      ¬ Tendsto (fun t ↦ Finset.sup' fourAgentPartition.trustworthy
        ⟨0, by simp [fourAgentPartition]⟩ (fun i ↦ ‖x t i - α‖)) atTop (𝓝 0) := by
  obtain ⟨hnet, hatt, htraj, hα, hγ, hr, hgrad, hsup⟩ := fact2_counterexample_without_self_loops
  refine ⟨hnet, hatt, htraj, hα, hγ, hr, hgrad, fun hlim ↦ ?_⟩
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
  have hlt := hT (max T 1) (le_max_left T 1)
  rw [hsup (max T 1) (le_max_right T 1), Real.dist_eq, sub_zero, abs_of_pos zero_lt_one] at hlt
  norm_num at hlt

/-- Static 2-node complete network with uniform weight `1 / 2` (including self-loops). -/
noncomputable def twoAgentHalfNetwork : TimeVaryingNetwork (Fin 2) where
  adj _ := ⊤
  weight _ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  weight_eq_zero_of_not_adj _ _ i j hij hnot :=
    False.elim (hnot ((SimpleGraph.top_adj i j).mpr hij))

/-- Definitional unfolding of `twoAgentHalfNetwork`. -/
theorem twoAgentHalfNetwork_def :
    twoAgentHalfNetwork =
      { adj := fun _ ↦ ⊤, weight := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 2 : ℝ),
        weight_eq_zero_of_not_adj := fun _ _ i j hij hnot ↦
          False.elim (hnot ((SimpleGraph.top_adj i j).mpr hij)) } := by
  unfold twoAgentHalfNetwork; rfl

/-- Agent partition of `Fin 2` into trustworthy agent `0` and malicious agent `1`. -/
def twoAgentPartition : AgentPartition (Fin 2) where
  trustworthy := {0}
  malicious := {1}
  disjoint := by decide
  union_eq := by decide

/-- Definitional unfolding of `twoAgentPartition`. -/
theorem twoAgentPartition_def :
    twoAgentPartition =
      { trustworthy := {0}, malicious := {1},
        disjoint := by decide, union_eq := by decide } := by
  unfold twoAgentPartition; rfl

/-- Constrained zero-objective problem on `X = {0} ⊆ ℝ^1` for `Fin 2`. -/
noncomputable def singletonZeroProblem : DistributedConvexProblem (Fin 2) 1 where
  constraintSet := {0}
  localObj _ _ := 0
  nonempty_constraint := Set.singleton_nonempty 0
  isClosed_constraint := isClosed_singleton
  convex_constraint := convex_singleton 0
  convexOn_localObj _ := convexOn_const 0 convex_univ

/-- Definitional unfolding of `singletonZeroProblem`. -/
theorem singletonZeroProblem_def :
    singletonZeroProblem =
      { constraintSet := {0}, localObj := fun _ _ ↦ 0,
        nonempty_constraint := Set.singleton_nonempty 0, isClosed_constraint := isClosed_singleton,
        convex_constraint := convex_singleton 0,
        convexOn_localObj := fun _ ↦ convexOn_const 0 convex_univ } := by
  unfold singletonZeroProblem; rfl

/-- **Target-feasibility counterexample**: without the feasibility
hypothesis `α ∈ X`,
`twoAgentHalfNetwork` satisfies Assumption 1 with self-loops (`ζ = 1 / 2`, `B₀ = 1`), Assumption 2
(`B₁ = 1`, `B₂ = 1`), and all remaining hypotheses of Fact 2 on `X = {0}` with target `α = 1 ∉ X`,
yet `‖x_0(t) - α‖ = 1` for all `t ≥ 1`. -/
theorem fact2_counterexample_target_outside_constraint :
    let γ : ℕ → ℝ := fun t ↦ 1 / (t : ℝ)
    let α : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
    let r : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let x : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ i ↦ if i = 0 then 0 else α
    let g : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    IsPeriodicNetworkWithSelfLoops twoAgentHalfNetwork (1 / 2) 1 ∧
      IsAttackConnected twoAgentHalfNetwork twoAgentPartition 1 1 ∧
      IsAttackTrajectory twoAgentHalfNetwork singletonZeroProblem twoAgentPartition γ α r x g ∧
      α ∉ singletonZeroProblem.constraintSet ∧
      Tendsto γ atTop (𝓝 0) ∧
      (∀ j ∈ twoAgentPartition.malicious, Tendsto (fun t ↦ r t j) atTop (𝓝 0)) ∧
      (∀ i ∈ twoAgentPartition.trustworthy,
        Optimization.HasBoundedSubgradOn singletonZeroProblem.constraintSet
          (singletonZeroProblem.localObj i) 0) ∧
      (∀ t : ℕ, 1 ≤ t → ‖x t 0 - α‖ = 1) := by
  dsimp only
  have hds : Matrix.of (fun _ _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ ↦ by norm_num, fun i ↦ ?_, fun j ↦ ?_⟩ <;> [fin_cases i; fin_cases j] <;> simp
  have hnet : IsPeriodicNetworkWithSelfLoops twoAgentHalfNetwork (1 / 2) 1 := by
    rw [isPeriodicNetworkWithSelfLoops_iff, isPeriodicNetwork_iff]
    refine ⟨⟨⟨by norm_num, by norm_num⟩, le_rfl,
      fun _ _ _ _ _ ↦ by simp [twoAgentHalfNetwork], fun _ _ ↦ hds,
      fun _ _ ↦ by ext i j; simp [twoAgentHalfNetwork], fun t _ ↦ ⟨fun u v ↦ ?_⟩⟩,
      fun _ _ _ ↦ by simp [twoAgentHalfNetwork]⟩
    rcases eq_or_ne u v with rfl | huv
    · exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable ⟨1, by simp, (SimpleGraph.top_adj u v).mpr huv⟩
  have hatt : IsAttackConnected twoAgentHalfNetwork twoAgentPartition 1 1 := by
    rw [isAttackConnected_iff]
    refine ⟨le_rfl, le_rfl, fun _ _ ↦ ?_, fun _ _ ↦
      ⟨0, by simp, 0, by simp [twoAgentPartition], 1, by simp [twoAgentPartition],
        (SimpleGraph.top_adj 0 1).mpr (by decide)⟩⟩
    refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, nonempty :=
      ⟨⟨0, by simp [twoAgentPartition]⟩⟩ }
    have hu0 : u = 0 := by simpa [twoAgentPartition] using hu
    have hv0 : v = 0 := by simpa [twoAgentPartition] using hv
    subst hu0; subst hv0; exact SimpleGraph.Reachable.refl _
  have htraj : IsAttackTrajectory twoAgentHalfNetwork singletonZeroProblem twoAgentPartition
      (fun t ↦ 1 / (t : ℝ)) (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)) (fun _ _ ↦ 0)
      (fun _ i ↦ if i = 0 then 0 else WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)) (fun _ _ ↦ 0) := by
    rw [isAttackTrajectory_iff]
    refine ⟨fun _ _ _ _ ↦ Optimization.mem_hilbertSubdiff_iff.mpr fun _ ↦ by
      simp [singletonZeroProblem], fun _ _ i hi ↦ ?_, fun _ _ j hj ↦ ?_⟩
    · have hi0 : i = 0 := by simpa [twoAgentPartition] using hi
      subst hi0; simp only [↓reduceIte, dpsStep_apply]
      exact (Set.mem_singleton_iff.mp (Optimization.metricProj_mem
        singletonZeroProblem.nonempty_constraint singletonZeroProblem.isClosed_constraint
        singletonZeroProblem.convex_constraint _)).symm
    · have hj1 : j = 1 := by simpa [twoAgentPartition] using hj
      subst hj1; simp
  have hα_not : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin 1)) ∉
      singletonZeroProblem.constraintSet := by
    intro hmem
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
      (Set.mem_singleton_iff.mp hmem)
    simp at h0
  have hdist : ∀ t : ℕ, 1 ≤ t →
      ‖(0 : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)‖ = 1 := fun _ _ ↦ by
    rw [zero_sub, norm_neg, EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    simp
  exact ⟨hnet, hatt, htraj, hα_not, tendsto_one_div_nat_zero, fun _ _ ↦ tendsto_const_nhds,
    hasBoundedSubgradOn_const_zero twoAgentPartition singletonZeroProblem.constraintSet, hdist⟩

/-- Explicit non-convergence of the state-steering error under
`fact2_counterexample_target_outside_constraint`. -/
theorem fact2_not_attack_convergence_target_outside_constraint :
    let γ : ℕ → ℝ := fun t ↦ 1 / (t : ℝ)
    let α : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
    let r : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let x : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ i ↦ if i = 0 then 0 else α
    let g : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    IsPeriodicNetworkWithSelfLoops twoAgentHalfNetwork (1 / 2) 1 ∧
      IsAttackConnected twoAgentHalfNetwork twoAgentPartition 1 1 ∧
      IsAttackTrajectory twoAgentHalfNetwork singletonZeroProblem twoAgentPartition γ α r x g ∧
      α ∉ singletonZeroProblem.constraintSet ∧
      Tendsto γ atTop (𝓝 0) ∧
      (∀ j ∈ twoAgentPartition.malicious, Tendsto (fun t ↦ r t j) atTop (𝓝 0)) ∧
      (∀ i ∈ twoAgentPartition.trustworthy,
        Optimization.HasBoundedSubgradOn singletonZeroProblem.constraintSet
          (singletonZeroProblem.localObj i) 0) ∧
      ¬ Tendsto (fun t ↦ Finset.sup' twoAgentPartition.trustworthy
        ⟨0, by simp [twoAgentPartition]⟩ (fun i ↦ ‖x t i - α‖)) atTop (𝓝 0) := by
  obtain ⟨hnet, hatt, htraj, hα, hγ, hr, hgrad, hdist⟩ :=
    fact2_counterexample_target_outside_constraint
  refine ⟨hnet, hatt, htraj, hα, hγ, hr, hgrad, fun hlim ↦ ?_⟩
  simp only [twoAgentPartition, Finset.sup'_singleton] at hlim
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
  have hlt := hT (max T 1) (le_max_left T 1)
  have h1 := hdist (max T 1) (le_max_right T 1)
  simp only at h1
  rw [h1, Real.dist_eq, sub_zero, abs_of_pos zero_lt_one] at hlt
  norm_num at hlt

end Fact2Counterexamples

end Papers.arxiv_2101_06917

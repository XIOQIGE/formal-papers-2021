module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sissi Xiaoxiao Wu, Gangqiang Li,
   Shengli Zhang, and Xiaohui Lin, "Detection of Insider Attacks in Distributed Projected
   Subgradient Algorithms", arXiv:2101.06917 (v1), https://arxiv.org/abs/2101.06917. Original
   paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2101_06917.SystemModel

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.PSeries

/-!
# DPS Objective Value Convergence and Self-Loop Counterexample

This module formalizes the objective-value convergence half of Fact 1 and
the self-loop necessity counterexample for Assumption 1 from Section II
of Wu, Li, Zhang, and Lin, *"Detection of Insider Attacks in Distributed Projected Subgradient
Algorithms"* (`arXiv:2101.06917v1`):

1. `fact1_objective_convergence`: under repaired Assumption 1 (`IsPeriodicNetworkWithSelfLoops`),
   bounded subgradients, and diminishing square-summable non-summable step sizes, every agent's
   objective value converges to `optimalValue prob`.
2. `swapNetwork`, `unitIntervalZeroProblem`, and `fact1_counterexample_without_self_loops`:
   explicit 2-node counterexample showing that without positive self-loops `A_{ii}(t) ≥ ζ`,
   consensus fails even when every remaining hypothesis of Assumption 1 and Fact 1 holds.
-/

public section

namespace Papers.arxiv_2101_06917

open Filter Finset Topology
open scoped BigOperators Matrix InnerProductSpace

/-! ### 1. Fact 1: Objective Value Convergence -/

section Fact1Proof

private lemma sq_sum_weighted_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ ∑ i ∈ s, w i * a i ^ 2 := by
  have hlhs : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * a i) = ∑ i ∈ s, w i * a i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have hr1 : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = 1 :=
    (Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw i hi)).trans hsum
  have hr2 : ∑ i ∈ s, (Real.sqrt (w i) * a i) ^ 2 = ∑ i ∈ s, w i * a i ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]
  simpa [hlhs, hr1, hr2] using
    Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * a i)

/-- **Fact 1 (Objective value convergence)**: under repaired Assumption 1
(with positive self-loops `A_{ii}(t) ≥ ζ`), bounded subgradients on `X`, positive diminishing
step sizes satisfying `∑_{t=1}^∞ γ(t) = ∞` and `∑_{t=1}^∞ γ(t)^2 < ∞`, and finite optimal value
`f^\star = \inf_{x ∈ X} f(x)`, every agent's objective value converges to `f^\star`:
`lim_{t → ∞} f(x_i(t)) = f^\star`. -/
theorem fact1_objective_convergence {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (hnet : IsPeriodicNetworkWithSelfLoops net ζ B₀)
    {prob : DistributedConvexProblem V d} {γ : ℕ → ℝ} {x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (htraj : IsDPSTrajectory net prob γ x g) {C₁ : ℝ}
    (hgrad : ∀ i : V, Optimization.HasBoundedSubgradOn prob.constraintSet (prob.localObj i) C₁)
    (hbdd : BddBelow (globalObj prob '' prob.constraintSet))
    (hγ_pos : ∀ t : ℕ, 1 ≤ t → 0 < γ t) (hγ_sum : ¬ Summable (fun t ↦ γ (t + 1)))
    (hγ_sq : Summable (fun t ↦ (γ (t + 1)) ^ 2)) (i₀ : V) :
    Tendsto (fun t ↦ globalObj prob (x t i₀)) atTop (𝓝 (optimalValue prob)) := by
  classical obtain ⟨hnet₀, _⟩ := (isPeriodicNetworkWithSelfLoops_iff net ζ B₀).mp hnet
  have ht' := (isDPSTrajectory_iff net prob γ x g).mp htraj
  have : Nonempty V := hnet₀.nonempty_vertex
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : ∀ i : V, Optimization.IsSubdifferentiableOn prob.constraintSet (prob.localObj i) :=
    fun i ↦ convexOn_univ_isSubdifferentiableOn (prob.convexOn_localObj i) prob.constraintSet
  have hC₁_nn : 0 ≤ C₁ := (hgrad i₀).nonneg prob.nonempty_constraint (hsub i₀)
  obtain ⟨havg_mem, hcons, hη_dev_sum⟩ := dps_consensus_estimates hnet htraj hgrad hγ_pos hγ_sq
  let avg : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ (Fintype.card V : ℝ)⁻¹ • ∑ j : V, x (k + 1) j
  let W : ℕ → Matrix V V ℝ := fun k ↦ net.weight (k + 1); let η : ℕ → ℝ := fun k ↦ γ (k + 1)
  let ε : ℕ → ℝ := fun k ↦
    2 * C₁ * (η k * ∑ i : V, ‖neighborFusion (W k) (x (k + 1)) i - avg k‖) +
      (Fintype.card V : ℝ) * C₁ ^ 2 * η k ^ 2
  have hε_nn : ∀ k, 0 ≤ ε k := fun k ↦ by
    have hη := (hγ_pos (k + 1) (Nat.le_add_left 1 k)).le
    have hsum := Finset.sum_nonneg (s := Finset.univ)
      (f := fun i ↦ ‖neighborFusion (W k) (x (k + 1)) i - avg k‖) (fun _ _ ↦ norm_nonneg _)
    dsimp [ε]; positivity
  have hε_sum : Summable ε :=
    (hη_dev_sum.mul_left (2 * C₁)).add (hγ_sq.mul_left ((Fintype.card V : ℝ) * C₁ ^ 2))
  have hlyap : ∀ z ∈ prob.constraintSet, ∀ k : ℕ,
      (∑ i : V, ‖x (k + 2) i - z‖ ^ 2) ≤ (∑ i : V, ‖x (k + 1) i - z‖ ^ 2) -
        2 * (Fintype.card V : ℝ) * η k * (globalObj prob (avg k) - globalObj prob z) + ε k := by
    intro z hz k; have hη_nn : 0 ≤ η k := (hγ_pos (k + 1) (Nat.le_add_left 1 k)).le
    have hstep_i : ∀ i : V, ‖x (k + 2) i - z‖ ^ 2 ≤
        ‖neighborFusion (W k) (x (k + 1)) i - z‖ ^ 2 -
          2 * η k * (prob.localObj i (avg k) - prob.localObj i z) +
          2 * C₁ * η k * ‖neighborFusion (W k) (x (k + 1)) i - avg k‖ + C₁ ^ 2 * η k ^ 2 := by
      intro i; let xbar := neighborFusion (W k) (x (k + 1)) i
      have hxb_mem := htraj.neighborFusion_mem_constraintSet hnet₀ (Nat.le_add_left 1 k) i
      have hg_mem := ht'.2.1 (k + 1) (Nat.le_add_left 1 k) i
      have hx_eq : x (k + 2) i =
          Optimization.projSubgradStep prob.constraintSet (η k) (g (k + 1) i) xbar := by
        simpa [W, η, xbar, dpsStep_apply, Optimization.projSubgradStep_def] using
          ht'.2.2 (k + 1) (Nat.le_add_left 1 k) i
      have hproj : ‖x (k + 2) i - z‖ ^ 2 ≤ ‖(xbar - z) - η k • g (k + 1) i‖ ^ 2 := by
        rw [hx_eq, sub_right_comm]; exact pow_le_pow_left₀ (norm_nonneg _)
          (Optimization.norm_projSubgradStep_sub_le _ _ _ hz) 2
      have hexp : ‖(xbar - z) - η k • g (k + 1) i‖ ^ 2 =
          ‖xbar - z‖ ^ 2 - 2 * η k * ⟪g (k + 1) i, xbar - z⟫_ℝ + η k ^ 2 * ‖g (k + 1) i‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη_nn, real_inner_smul_right,
          real_inner_comm]; ring
      have hsub_ineq : prob.localObj i xbar - prob.localObj i z ≤ ⟪g (k + 1) i, xbar - z⟫_ℝ := by
        rw [← neg_neg (⟪g (k + 1) i, xbar - z⟫_ℝ), ← inner_neg_right, neg_sub]
        linarith [Optimization.mem_hilbertSubdiff_iff.mp hg_mem z]
      have hlip : prob.localObj i (avg k) - prob.localObj i xbar ≤ C₁ * ‖xbar - avg k‖ := by
        have habs := abs_sub_le_of_hasBoundedSubgradOn (hsub i) (hgrad i) (havg_mem k) hxb_mem
        rw [norm_sub_rev] at habs; exact (le_abs_self _).trans habs
      have hgn_sq : η k ^ 2 * ‖g (k + 1) i‖ ^ 2 ≤ C₁ ^ 2 * η k ^ 2 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (hgrad i xbar hxb_mem (g (k + 1) i) hg_mem) 2) (sq_nonneg _)).trans_eq (mul_comm _ _)
      linarith [mul_le_mul_of_nonneg_left hsub_ineq (by positivity : 0 ≤ 2 * η k),
        mul_le_mul_of_nonneg_left hlip (by positivity : 0 ≤ 2 * η k)]
    have hconv_sum : ∑ i : V, ‖neighborFusion (W k) (x (k + 1)) i - z‖ ^ 2 ≤
        ∑ j : V, ‖x (k + 1) j - z‖ ^ 2 := by
      calc ∑ i : V, ‖neighborFusion (W k) (x (k + 1)) i - z‖ ^ 2
          ≤ ∑ i : V, ∑ j : V, W k i j * ‖x (k + 1) j - z‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hz1 : z = ∑ j : V, W k i j • z := by
              rw [← Finset.sum_smul, hnet₀.sum_row_weight (Nat.le_add_left 1 k) i, one_smul]
            have hdiff : neighborFusion (W k) (x (k + 1)) i - z =
                ∑ j : V, W k i j • (x (k + 1) j - z) := by
              conv_lhs => rw [neighborFusion_apply, hz1, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
            have hnorm_le : ‖∑ j : V, W k i j • (x (k + 1) j - z)‖ ≤
                ∑ j : V, W k i j * ‖x (k + 1) j - z‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul,
                  Real.norm_of_nonneg (hnet₀.weight_nonneg (Nat.le_add_left 1 k) i j)])
            rw [hdiff]; exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
              (sq_sum_weighted_le Finset.univ (W k i) (fun j ↦ ‖x (k + 1) j - z‖)
                (fun j _ ↦ hnet₀.weight_nonneg (Nat.le_add_left 1 k) i j)
                (hnet₀.sum_row_weight (Nat.le_add_left 1 k) i))
        _ = ∑ j : V, (∑ i : V, W k i j) * ‖x (k + 1) j - z‖ ^ 2 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ j : V, ‖x (k + 1) j - z‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
            rw [hnet₀.sum_col_weight (Nat.le_add_left 1 k) j, one_mul]
    have hobj_sum : (∑ i : V, prob.localObj i (avg k)) - (∑ i : V, prob.localObj i z) =
        (Fintype.card V : ℝ) * (globalObj prob (avg k) - globalObj prob z) := by
      rw [globalObj_def, globalObj_def]; field_simp [hn_pos.ne']
    have hsum_i := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hstep_i i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul] at hsum_i
    rw [Finset.card_univ, hobj_sum] at hsum_i; dsimp [ε]; linarith
  have hfreq_le : ∀ z ∈ prob.constraintSet, ∀ δ > 0,
      ∃ᶠ k in atTop, globalObj prob (avg k) < globalObj prob z + δ := by
    intro z hz δ hδ; rw [Filter.frequently_atTop]; intro K; by_contra hno; push Not at hno
    have hη_tail : ¬ Summable (fun m ↦ η (K + m)) := fun hs ↦
      hγ_sum ((summable_nat_add_iff K).mp (by simpa [Nat.add_comm] using hs))
    have hcoeff_pos : 0 < 2 * (Fintype.card V : ℝ) * δ := by positivity
    let c₀ := ((∑ i : V, ‖x (K + 1) i - z‖ ^ 2) + ∑' k, ε k) / (2 * (Fintype.card V : ℝ) * δ)
    refine hη_tail (summable_of_sum_range_le
      (fun m ↦ (hγ_pos (K + m + 1) (by omega)).le) (c := c₀) fun N ↦ ?_)
    dsimp [c₀]; rw [le_div_iff₀ hcoeff_pos, mul_comm]
    have htel : ∑ m ∈ Finset.range N, ((∑ i : V, ‖x (K + m + 1) i - z‖ ^ 2) -
          (∑ i : V, ‖x (K + m + 2) i - z‖ ^ 2) + ε (K + m)) =
        (∑ i : V, ‖x (K + 1) i - z‖ ^ 2) - (∑ i : V, ‖x (K + N + 1) i - z‖ ^ 2) +
          ∑ m ∈ Finset.range N, ε (K + m) := by
      rw [Finset.sum_add_distrib]; congr 1
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih, show K + N + 2 = K + (N + 1) + 1 by omega]; ring
    have hsum_ineq : 2 * (Fintype.card V : ℝ) * δ * ∑ m ∈ Finset.range N, η (K + m) ≤
        ∑ m ∈ Finset.range N, ((∑ i : V, ‖x (K + m + 1) i - z‖ ^ 2) -
          (∑ i : V, ‖x (K + m + 2) i - z‖ ^ 2) + ε (K + m)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
      have hkm := hno (K + m) (by omega); have hl := hlyap z hz (K + m)
      have hη_nn : 0 ≤ η (K + m) := (hγ_pos (K + m + 1) (by omega)).le
      have hprod : 2 * (Fintype.card V : ℝ) * δ * η (K + m) ≤ 2 * (Fintype.card V : ℝ) * η (K + m) *
          (globalObj prob (avg (K + m)) - globalObj prob z) := by
        nlinarith [mul_le_mul_of_nonneg_left
          (show δ ≤ globalObj prob (avg (K + m)) - globalObj prob z by linarith)
          (by positivity : 0 ≤ 2 * (Fintype.card V : ℝ) * η (K + m))]
      rw [show K + m + 2 = (K + m) + 2 by omega]; linarith
    have hε_part : ∑ m ∈ Finset.range N, ε (K + m) ≤ ∑' k, ε k := by
      have hsK : Summable (fun m ↦ ε (K + m)) := by
        simpa [Nat.add_comm] using (summable_nat_add_iff K).mpr hε_sum
      refine (hsK.sum_le_tsum (Finset.range N) (fun _ _ ↦ hε_nn _)).trans ?_
      rw [← hε_sum.sum_add_tsum_nat_add K]
      have hconv : ∑' m, ε (m + K) = ∑' m, ε (K + m) := by congr 1; ext m; rw [Nat.add_comm]
      linarith [Finset.sum_nonneg (s := Finset.range K) (f := ε) (fun k _ ↦ hε_nn k), hconv]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      (f := fun i ↦ ‖x (K + N + 1) i - z‖ ^ 2) (fun _ _ ↦ sq_nonneg _)]
  have hlimsup : ∀ eps > 0, ∀ᶠ k in atTop, globalObj prob (avg k) < optimalValue prob + eps := by
    intro eps heps
    obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hz₀_lt⟩ := exists_lt_of_csInf_lt
      (prob.nonempty_constraint.image (globalObj prob))
      ((optimalValue_def prob).symm ▸
        lt_add_of_pos_right (optimalValue prob) (by linarith : (0 : ℝ) < eps / 4))
    rw [← optimalValue_def prob] at hz₀_lt
    let S : Set (EuclideanSpace ℝ (Fin d)) :=
      {w ∈ prob.constraintSet | globalObj prob w ≤ optimalValue prob + eps / 2}
    have hdef : globalObj prob = fun x ↦ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, prob.localObj i x :=
      funext (globalObj_def prob)
    have hcont : Continuous (globalObj prob) := by
      rw [hdef]; refine continuous_const.mul ?_
      have hsum_cont : ∀ s : Finset V, Continuous (fun x ↦ ∑ i ∈ s, prob.localObj i x) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert a s ha ih =>
          have hstep : (fun x ↦ ∑ i ∈ insert a s, prob.localObj i x) =
              fun x ↦ prob.localObj a x + ∑ i ∈ s, prob.localObj i x := by
            ext x; exact Finset.sum_insert ha
          rw [hstep]; exact (prob.convexOn_localObj a).locallyLipschitz.continuous.add ih
      exact hsum_cont Finset.univ
    have hS_closed : IsClosed S :=
      prob.isClosed_constraint.inter (isClosed_le hcont continuous_const)
    have hS_conv : Convex ℝ S := fun a ha b hb u v hu hv huv ↦ by
      refine ⟨prob.convex_constraint ha.1 hb.1 hu hv huv, ?_⟩
      have hconv_g : ConvexOn ℝ Set.univ (globalObj prob) := by
        rw [hdef]; refine ConvexOn.smul (inv_nonneg.mpr hn_pos.le)
          ⟨convex_univ, fun x _ y _ a' b' ha' hb' hab' ↦ ?_⟩
        simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ by
          simpa only [smul_eq_mul] using
            (prob.convexOn_localObj i).2 (Set.mem_univ x) (Set.mem_univ y) ha' hb' hab'
      have hle := hconv_g.2 (Set.mem_univ a)
        (Set.mem_univ b) hu hv huv; simp only [smul_eq_mul] at hle
      have hlin : u * (optimalValue prob + eps / 2) + v * (optimalValue prob + eps / 2) =
          optimalValue prob + eps / 2 := by linear_combination (optimalValue prob + eps / 2) * huv
      linarith [mul_le_mul_of_nonneg_left ha.2 hu, mul_le_mul_of_nonneg_left hb.2 hv]
    let H := PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d))
    let D : Set H := {w : H | ∃ z ∈ S, ∀ i : V, w.ofLp i = z}
    have hD_ne : D.Nonempty := ⟨WithLp.toLp 2 (fun _ ↦ z₀), z₀, ⟨hz₀, by linarith⟩, fun _ ↦ rfl⟩
    have hD_closed : IsClosed D := by
      have heq : D = (⋂ i : V, {w : H | w.ofLp i ∈ S}) ∩
          ⋂ (i : V) (j : V), {w : H | w.ofLp i = w.ofLp j} := by
        ext w; simp only [D, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        exact ⟨fun ⟨z, hz, hw⟩ ↦ ⟨fun i ↦ hw i ▸ hz, fun i j ↦ (hw i).trans (hw j).symm⟩,
          fun ⟨hm, hij⟩ ↦ ⟨w.ofLp (Classical.arbitrary V), hm _, fun i ↦ hij i _⟩⟩
      rw [heq]
      exact (isClosed_iInter fun i ↦ hS_closed.preimage (PiLp.continuous_apply 2 _ i)).inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_eq (PiLp.continuous_apply 2 _ i) (PiLp.continuous_apply 2 _ j))
    have hD_conv : Convex ℝ D := fun w₁ ⟨z₁, hz₁, hw₁⟩ w₂ ⟨z₂, hz₂, hw₂⟩ a b ha hb huv ↦
      ⟨a • z₁ + b • z₂, hS_conv hz₁ hz₂ ha hb huv, fun i ↦ by
        change a • w₁.ofLp i + b • w₂.ofLp i = a • z₁ + b • z₂; rw [hw₁ i, hw₂ i]⟩
    let y : ℕ → H := fun k ↦ WithLp.toLp 2 (x (k + 1))
    let U : ℕ → ℝ := fun k ↦ ‖y k - Optimization.metricProj D (y k)‖ ^ 2
    have hU_eq_of : ∀ k z, (∀ i : V, (Optimization.metricProj D (y k)).ofLp i = z) →
        U k = ∑ i : V, ‖x (k + 1) i - z‖ ^ 2 := fun k z hzk ↦ by
      dsimp [U]; rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ by
        change ‖x (k + 1) i - (Optimization.metricProj D (y k)).ofLp i‖ ^ 2 =
          ‖x (k + 1) i - z‖ ^ 2; rw [hzk i]
    have hU_le_diag : ∀ k, ∀ z ∈ S, U k ≤ ∑ i : V, ‖x (k + 1) i - z‖ ^ 2 := fun k z hz ↦ by
      let wz : H := WithLp.toLp 2 (fun _ ↦ z); let p := Optimization.metricProj D (y k)
      have hvi := Optimization.inner_sub_metricProj_le_zero hD_ne hD_closed hD_conv (y k)
        (show wz ∈ D from ⟨z, hz, fun _ ↦ rfl⟩)
      have hsq : ‖y k - wz‖ ^ 2 = ‖y k - p‖ ^ 2 - 2 * ⟪y k - p, wz - p⟫_ℝ + ‖wz - p‖ ^ 2 := by
        rw [show y k - wz = (y k - p) - (wz - p) by abel, norm_sub_sq_real]
      have hdist : U k ≤ ‖y k - wz‖ ^ 2 := by dsimp [U]; linarith [sq_nonneg ‖wz - p‖]
      exact hdist.trans_eq (by rw [PiLp.norm_sq_eq_of_L2]; rfl)
    let c : ℕ → ℝ := fun k ↦ ∑ i : V, ‖x (k + 1) i - avg k‖ ^ 2
    have hc_lim : Tendsto c atTop (𝓝 0) := by
      have hsum_lim : ∀ s : Finset V,
          Tendsto (fun k ↦ ∑ i ∈ s, ‖x (k + 1) i - avg k‖ ^ 2) atTop (𝓝 0) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simpa [Finset.sum_insert ha] using
            (show Tendsto (fun k ↦ ‖x (k + 1) a - avg k‖ ^ 2) atTop (𝓝 0) by
              simpa using (hcons a).pow 2).add ih
      exact hsum_lim Finset.univ
    have hstep_U : ∀ k : ℕ, (globalObj prob (avg k) ≤ optimalValue prob + eps / 2 ∧
        U k ≤ c k ∧ U (k + 1) ≤ c k + ε k) ∨
        (optimalValue prob + eps / 2 < globalObj prob (avg k) ∧ U (k + 1) ≤ U k + ε k) := by
      intro k; by_cases hle : globalObj prob (avg k) ≤ optimalValue prob + eps / 2
      · left; refine ⟨hle, hU_le_diag k (avg k) ⟨havg_mem k, hle⟩, ?_⟩
        have h1 := hU_le_diag (k + 1) (avg k) ⟨havg_mem k, hle⟩
        have h2 := hlyap (avg k) (havg_mem k) k
        simp only [sub_self, mul_zero, sub_zero] at h2; exact h1.trans h2
      · right; push Not at hle; refine ⟨hle, ?_⟩
        obtain ⟨zk, hzk_S, hzk_eq⟩ := Optimization.metricProj_mem hD_ne hD_closed hD_conv (y k)
        have hU_eq := hU_eq_of k zk hzk_eq; have h1 := hU_le_diag (k + 1) zk hzk_S
        have h2 := hlyap zk hzk_S.1 k
        have hpos : 0 ≤ 2 * (Fintype.card V : ℝ) * η k *
            (globalObj prob (avg k) - globalObj prob zk) :=
          mul_nonneg (by positivity [(hγ_pos (k + 1) (Nat.le_add_left 1 k)).le])
            (by linarith [hzk_S.2])
        linarith
    have hfreq_S : ∃ᶠ k in atTop, globalObj prob (avg k) ≤ optimalValue prob + eps / 2 :=
      (hfreq_le z₀ hz₀ (eps / 4) (by linarith)).mono fun _ hk ↦ by linarith
    let δ : ℝ := (eps / (4 * max C₁ 1)) ^ 2; have hδ_pos : 0 < δ := by positivity
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hc_lim (δ / 2) (by positivity)
    obtain ⟨K₂, hK₂⟩ :=
      Metric.tendsto_atTop.mp hε_sum.hasSum.tendsto_sum_nat (δ / 4) (by positivity)
    obtain ⟨k₀, hk₀_ge, hk₀_S⟩ := Filter.frequently_atTop.mp hfreq_S (max K₁ K₂)
    have hU_bound : ∀ m : ℕ, U (k₀ + m) ≤ δ / 2 + ∑ r ∈ Finset.range m, ε (k₀ + r) := by
      have hc_lt : ∀ k, K₁ ≤ k → c k < δ / 2 := fun k hk ↦ by
        have hd := hK₁ k hk; rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hd
      intro m; induction m with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero]
                have := hc_lt k₀ ((le_max_left K₁ K₂).trans hk₀_ge)
                rcases hstep_U k₀ with ⟨_, _, _⟩ | ⟨_, _⟩ <;> linarith
      | succ m ih =>
        rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega, Finset.sum_range_succ, ← add_assoc]
        rcases hstep_U (k₀ + m) with ⟨_, _, _⟩ | ⟨_, _⟩
        · have := hc_lt (k₀ + m) ((le_max_left K₁ K₂).trans (hk₀_ge.trans (Nat.le_add_right k₀ m)))
          linarith [Finset.sum_nonneg (s := Finset.range m) (f := fun r ↦ ε (k₀ + r)) fun r _ ↦
            hε_nn _]
        · linarith
    rw [Filter.eventually_atTop]; refine ⟨k₀, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hsum_eps_lt : ∑ r ∈ Finset.range m, ε (k₀ + r) < δ / 2 := by
      have hk₀_K₂ : K₂ ≤ k₀ := (le_max_right K₁ K₂).trans hk₀_ge
      have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hK₂ k₀ hk₀_K₂)
      have h2 := abs_lt.mp (by
        simpa [Real.dist_eq] using hK₂ (k₀ + m) (hk₀_K₂.trans (Nat.le_add_right k₀ m)))
      linarith [Finset.sum_range_add ε k₀ m]
    obtain ⟨zk, hzk_S, hzk_eq⟩ := Optimization.metricProj_mem hD_ne hD_closed hD_conv (y (k₀ + m))
    have hnorm_avg_zk : ‖avg (k₀ + m) - zk‖ ^ 2 ≤ U (k₀ + m) := by
      have hdiff_eq : avg (k₀ + m) - zk =
          (Fintype.card V : ℝ)⁻¹ • ∑ i : V, (x (k₀ + m + 1) i - zk) := by
        dsimp [avg]; rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
      rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have h2 : ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖x (k₀ + m + 1) i - zk‖) ^ 2 ≤
          (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖x (k₀ + m + 1) i - zk‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact sq_sum_weighted_le Finset.univ (fun _ ↦ (Fintype.card V : ℝ)⁻¹)
          (fun i ↦ ‖x (k₀ + m + 1) i - zk‖) (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
      have h3 : (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖x (k₀ + m + 1) i - zk‖ ^ 2 ≤
          ∑ i : V, ‖x (k₀ + m + 1) i - zk‖ ^ 2 := mul_le_of_le_one_left
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos))
      rw [hU_eq_of (k₀ + m) zk hzk_eq]; exact (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)) 2).trans
          (h2.trans h3)
    have hnorm_lt : ‖avg (k₀ + m) - zk‖ < eps / (4 * max C₁ 1) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (hnorm_avg_zk.trans_lt (by linarith [hU_bound m]))
    have hobj_diff : globalObj prob (avg (k₀ + m)) - globalObj prob zk ≤
        C₁ * ‖avg (k₀ + m) - zk‖ := by
      rw [globalObj_def, globalObj_def, ← mul_sub, ← Finset.sum_sub_distrib]
      calc (Fintype.card V : ℝ)⁻¹ * ∑ i : V, (prob.localObj i (avg (k₀ + m)) - prob.localObj i zk)
          ≤ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, C₁ * ‖avg (k₀ + m) - zk‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans
              (abs_sub_le_of_hasBoundedSubgradOn (hsub i) (hgrad i) (havg_mem (k₀ + m)) hzk_S.1))
              (inv_nonneg.mpr hn_pos.le)
        _ = C₁ * ‖avg (k₀ + m) - zk‖ := by simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
    have hmax_pos : 0 < max C₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1)
    have hprod_lt : C₁ * ‖avg (k₀ + m) - zk‖ < eps / 4 := by
      calc C₁ * ‖avg (k₀ + m) - zk‖ ≤ max C₁ 1 * ‖avg (k₀ + m) - zk‖ :=
            mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (norm_nonneg _)
        _ < max C₁ 1 * (eps / (4 * max C₁ 1)) := mul_lt_mul_of_pos_left hnorm_lt hmax_pos
        _ = eps / 4 := by field_simp [hmax_pos.ne']
    linarith [hzk_S.2]
  have havg_lim : Tendsto (fun k ↦ globalObj prob (avg k)) atTop (𝓝 (optimalValue prob)) := by
    rw [Metric.tendsto_atTop]; intro eps heps
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hlimsup eps heps)
    refine ⟨K, fun k hk ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
    have hge := (optimalValue_def prob).symm ▸ csInf_le hbdd ⟨avg k, havg_mem k, rfl⟩
    exact ⟨by linarith, by linarith [hK k hk]⟩
  have hdiff_lim : Tendsto (fun k ↦ globalObj prob (x (k + 1) i₀) - globalObj prob (avg k))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using (hcons i₀).const_mul C₁)
    rw [Real.norm_eq_abs, globalObj_def, globalObj_def, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_sub_le_of_hasBoundedSubgradOn (hsub i) (hgrad i)
        (htraj.mem_constraintSet (Nat.le_add_left 1 k) i₀) (havg_mem k)))
      (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
  exact (tendsto_add_atTop_iff_nat 1).mp (by simpa using hdiff_lim.add havg_lim)

end Fact1Proof

/-! ### 2. Self-Loop Necessity Counterexample: Necessity of Positive Self-Loops in Fact 1 -/

section Fact1Counterexample

/-- Static 2-node complete graph `K_2` without self-loops and swap transition matrix
`[[0, 1], [1, 0]]`. -/
@[expose] noncomputable def swapNetwork : TimeVaryingNetwork (Fin 2) where
  adj _ := ⊤
  weight _ := Matrix.swapFinTwo 0
  weight_eq_zero_of_not_adj _ _ i j hij hnot :=
    False.elim (hnot ((SimpleGraph.top_adj i j).mpr hij))

@[simp, grind =] theorem swapNetwork_adj (t : ℕ) : swapNetwork.adj t = ⊤ := rfl
@[simp, grind =]
theorem swapNetwork_weight (t : ℕ) : swapNetwork.weight t = Matrix.swapFinTwo 0 := rfl

/-- Zero-objective constrained problem on `X = [-1, 1] ⊆ ℝ^1`. -/
@[expose] noncomputable def unitIntervalZeroProblem : DistributedConvexProblem (Fin 2) 1 where
  constraintSet := {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1}
  localObj _ _ := 0
  nonempty_constraint := ⟨0, by simp⟩
  isClosed_constraint := isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)
  convex_constraint := by
    rintro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hx hy
    change a • x.ofLp 0 + b • y.ofLp 0 ∈ Set.Icc (-1 : ℝ) 1
    simp only [Set.mem_Icc, smul_eq_mul]; constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  convexOn_localObj _ := convexOn_const 0 convex_univ

private lemma metricProj_unitInterval (u : EuclideanSpace ℝ (Fin 1)) (hu : u 0 ∈ Set.Icc (-1 : ℝ) 1)
    :
    Optimization.metricProj unitIntervalZeroProblem.constraintSet u = u :=
  Optimization.metricProj_eq_self hu

/-- **Self-loop necessity counterexample (`\label{ass:graph}` / `\label{fact:dgd}`)**: without the
self-loop condition `A_{ii}(t) ≥ ζ`, `swapNetwork` satisfies every hypothesis of Assumption 1
(`ζ = 1 / 2`, `B₀ = 1`) and Fact 1 (`γ(t) = 1 / t`, `C₁ = 0`), yet the DPS iterates starting from
`(1, -1)` oscillate forever with constant distance `‖x_0(t) - x_1(t)‖ = 2`. -/
theorem fact1_counterexample_without_self_loops :
    let γ : ℕ → ℝ := fun t ↦ 1 / (t : ℝ)
    let x : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun t i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ if (i = 0) ↔ Odd t then (1 : ℝ) else -1)
    let g : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    IsPeriodicNetwork swapNetwork (1 / 2) 1 ∧
      IsDPSTrajectory swapNetwork unitIntervalZeroProblem γ x g ∧
      (∀ i : Fin 2, Optimization.HasBoundedSubgradOn
        unitIntervalZeroProblem.constraintSet (unitIntervalZeroProblem.localObj i) 0) ∧
      (∀ t : ℕ, 1 ≤ t → 0 < γ t) ∧ (¬ Summable (fun t ↦ γ (t + 1))) ∧
      Summable (fun t ↦ (γ (t + 1)) ^ 2) ∧ (∀ t : ℕ, 1 ≤ t → ‖x t 0 - x t 1‖ = 2) := by
  dsimp only; let x₀ : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun t i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ if (i = 0) ↔ Odd t then (1 : ℝ) else -1)
  have hnet : IsPeriodicNetwork swapNetwork (1 / 2) 1 := by
    refine (isPeriodicNetwork_iff _ _ _).mpr ⟨⟨by norm_num, by norm_num⟩, le_rfl, ?_,
      fun _ _ ↦ Matrix.swapFinTwo_sharpness.1 0, ?_, ?_⟩
    · intro _ _ i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Matrix.swapFinTwo_def] <;> norm_num
    · intro _ _; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.swapFinTwo_def]
    · intro t _; refine ⟨fun u v ↦ ?_⟩; rcases eq_or_ne u v with rfl | huv
      · exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable ⟨1, by simp, (SimpleGraph.top_adj u v).mpr huv⟩
  have htraj : IsDPSTrajectory swapNetwork unitIntervalZeroProblem (fun t ↦ 1 / (t : ℝ))
      x₀ (fun _ _ ↦ 0) := by
    refine (isDPSTrajectory_iff _ _ _ _ _).mpr ⟨fun i ↦ ?_, fun t _ i ↦ ?_, fun t _ i ↦ ?_⟩
    · fin_cases i <;> simp [x₀, unitIntervalZeroProblem]
    · exact Optimization.mem_hilbertSubdiff_iff.mpr fun _ ↦ by simp [unitIntervalZeroProblem]
    · have hfus : neighborFusion (swapNetwork.weight t) (x₀ t) i = x₀ (t + 1) i := by
        ext k; fin_cases k; fin_cases i <;>
          simp [x₀, neighborFusion_apply, Fin.sum_univ_two, Matrix.swapFinTwo_def, Nat.odd_add_one]
      rw [dpsStep_apply, hfus, smul_zero, sub_zero, metricProj_unitInterval]
      change (if (i = 0) ↔ Odd (t + 1) then (1 : ℝ) else -1) ∈ Set.Icc (-1 : ℝ) 1
      split_ifs <;> simp
  have hgrad : ∀ i : Fin 2, Optimization.HasBoundedSubgradOn
      unitIntervalZeroProblem.constraintSet (unitIntervalZeroProblem.localObj i) 0 := by
    intro i x _ g hg; have hg0 : g = 0 := norm_le_zero_iff.mp (by
      have h1 := Optimization.mem_hilbertSubdiff_iff.mp hg (x + g)
      simp only [unitIntervalZeroProblem, add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
      nlinarith [sq_nonneg ‖g‖])
    simp [hg0]
  refine ⟨hnet, htraj, hgrad, fun t _ ↦ by positivity, ?_, ?_, fun t _ ↦ ?_⟩
  · simp only [one_div]; exact mt
      (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).mp Real.not_summable_natCast_inv
  · simpa [one_div, inv_pow] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  · have hsq : ‖x₀ t 0 - x₀ t 1‖ ^ 2 = 4 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [x₀, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply]
      by_cases ho : Odd t <;> simp [ho] <;> norm_num
    exact le_antisymm (le_of_sq_le_sq (by linarith) (by norm_num))
      (le_of_sq_le_sq (by linarith) (norm_nonneg _))

/-- Explicit negated-consensus corollary of `fact1_counterexample_without_self_loops`: under all
remaining hypotheses of Assumption 1 and Fact 1 without positive self-loops, `‖x_0(t) - x_1(t)‖`
does not converge to `0`. -/
theorem fact1_not_consensus_without_self_loops :
    let γ : ℕ → ℝ := fun t ↦ 1 / (t : ℝ)
    let x : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun t i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ if (i = 0) ↔ Odd t then (1 : ℝ) else -1)
    let g : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    IsPeriodicNetwork swapNetwork (1 / 2) 1 ∧
      IsDPSTrajectory swapNetwork unitIntervalZeroProblem γ x g ∧
      (∀ i : Fin 2, Optimization.HasBoundedSubgradOn
        unitIntervalZeroProblem.constraintSet (unitIntervalZeroProblem.localObj i) 0) ∧
      (∀ t : ℕ, 1 ≤ t → 0 < γ t) ∧ (¬ Summable (fun t ↦ γ (t + 1))) ∧
      Summable (fun t ↦ (γ (t + 1)) ^ 2) ∧
      ¬ Tendsto (fun t ↦ ‖x t 0 - x t 1‖) atTop (𝓝 0) := by
  dsimp only
  obtain ⟨hnet, htraj, hgrad, hγ_pos, hγ_sum, hγ_sq, hdist⟩ :=
    fact1_counterexample_without_self_loops
  refine ⟨hnet, htraj, hgrad, hγ_pos, hγ_sum, hγ_sq, fun hlim ↦ ?_⟩
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  have h1 := hT (max T 1) (le_max_left T 1)
  rw [hdist (max T 1) (le_max_right T 1), Real.dist_eq, sub_zero] at h1
  norm_num at h1

end Fact1Counterexample

end Papers.arxiv_2101_06917

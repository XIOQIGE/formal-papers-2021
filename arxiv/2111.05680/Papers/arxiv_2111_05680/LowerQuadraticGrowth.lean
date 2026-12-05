module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Liwei Zhang, "Stability for
   Constrained Minimax Optimization", arXiv:2111.05680v1, https://arxiv.org/abs/2111.05680.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05680.ImplicitLower

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Uniform Lower Quadratic Growth and Active KKT Matrix Nonsingularity (`ns`)

Formalizes uniform local quadratic growth around a lower JUC trajectory, local minimax
optimality of the lower optimal value function on the upper feasible set, and invertibility
of the active lower-level KKT matrix `K_\alpha` from Section 2 of
Dai and Zhang (2021, `arXiv:2111.05680v1`).

## Main declarations

- `exists_uniform_lower_quadratic_growth`: uniform quadratic growth along a lower KKT branch.
- `exists_nhds_valueFunction_le_of_isLocalMinimax`: local optimality of `\varphi(x) = f(x, y(x))`
  on `\Phi`.
- `isUnit_kktMatrix`, `det_kktMatrix_ne_zero`, `eventually_isUnit_kktMatrix`: nonsingularity of
  `K_\alpha`.
-/

public section

open Filter Set Matrix
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_05680

/-! ### 1. Uniform Lower Quadratic Growth and Upper Local Minimization -/

section UniformQuadraticGrowth

private lemma segment_mem_ball {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {yStar y z : Y} {r t : ℝ} (hy : y ∈ Metric.ball yStar r) (hz : z ∈ Metric.ball yStar r)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : y + t • (z - y) ∈ Metric.ball yStar r :=
  (show (1 - t) • y + t • z = y + t • (z - y) by
    simp only [smul_sub, sub_smul, one_smul]; abel) ▸
    (convex_ball yStar r).segment_subset hy hz
      ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel 1 t, rfl⟩

private lemma tendsto_diff_quot_snd {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X × Y → ℝ} {xStar : X} {yStar uStar : Y}
    (hF : ContDiffAt ℝ 2 F (xStar, yStar)) {x : ℕ → X} {y z : ℕ → Y}
    (hx : Tendsto x atTop (𝓝 xStar)) (hy : Tendsto y atTop (𝓝 yStar))
    (hz : Tendsto z atTop (𝓝 yStar)) (hne : ∀ k, z k - y k ≠ 0)
    (hu : Tendsto (fun k ↦ ‖z k - y k‖⁻¹ • (z k - y k)) atTop (𝓝 uStar)) :
    Tendsto (fun k ↦ (F (x k, z k) - F (x k, y k)) / ‖z k - y k‖) atTop
      (𝓝 (fderiv ℝ (fun y' ↦ F (xStar, y')) yStar uStar)) := by
  let DFy : X × Y → StrongDual ℝ Y := fun q ↦ fderiv ℝ (fun y' ↦ F (q.1, y')) q.2
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 ((hF.eventually (by simp)).and
    ((((hF.fderiv_slice (m := 1) le_rfl).continuousAt.tendsto.eventually
      (Metric.closedBall_mem_nhds _ (half_pos hε)))).mono
      fun _ h ↦ by simpa [dist_eq_norm] using h))
  have hu_lim : Tendsto (fun k ↦ DFy (xStar, yStar) (‖z k - y k‖⁻¹ • (z k - y k)))
      atTop (𝓝 (DFy (xStar, yStar) uStar)) :=
    ((DFy (xStar, yStar)).continuous.tendsto uStar).comp hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hx.eventually (Metric.ball_mem_nhds xStar hr)).and
    ((hy.eventually (Metric.ball_mem_nhds yStar hr)).and
      ((hz.eventually (Metric.ball_mem_nhds yStar hr)).and
        (hu_lim.eventually (Metric.ball_mem_nhds _ (half_pos hε))))))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hxk, hyk, hzk, huk⟩ := hN k hk; let d := z k - y k
  have hpt : ∀ w ∈ Metric.ball yStar r, (x k, w) ∈ Metric.ball (xStar, yStar) r :=
    fun w hw ↦ by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hxk, hw⟩
  have hf1 : ∀ w ∈ Metric.ball yStar r, DifferentiableAt ℝ (fun w' ↦ F (x k, w')) w :=
    fun w hw ↦ ((hball (hpt w hw)).1.comp w
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt two_ne_zero
  have herr1 : |(F (x k, z k) - F (x k, y k)) - DFy (xStar, yStar) d| ≤ (ε / 2) * ‖d‖ := by
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hf1 w hw).sub (DFy (xStar, yStar)).differentiableAt)
      (fun w hw ↦ by
        rw [fderiv_sub (hf1 w hw) (DFy (xStar, yStar)).differentiableAt,
          ContinuousLinearMap.fderiv]
        exact (hball (hpt w hw)).2)
      (convex_ball yStar r) hyk hzk
    simpa [d, map_sub, Real.norm_eq_abs, sub_sub_sub_comm] using hmv
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 (hne k)
  have herr2 : |(F (x k, z k) - F (x k, y k)) / ‖d‖ -
      DFy (xStar, yStar) (‖d‖⁻¹ • d)| ≤ ε / 2 := by
    rw [map_smul, smul_eq_mul, ← inv_mul_eq_div, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.2 hdn), inv_mul_le_iff₀ hdn]
    linarith [herr1]
  rw [Real.dist_eq] at huk ⊢
  linarith [abs_sub_le ((F (x k, z k) - F (x k, y k)) / ‖d‖)
    (DFy (xStar, yStar) (‖d‖⁻¹ • d)) (DFy (xStar, yStar) uStar)]

/-- **Uniform lower-level quadratic growth**: near `(xStar, yStar)`, along any continuous KKT
trajectory `(y, μ, lam)` through a lower JUC point, `y x` is uniformly a quadratic-growth
maximizer of `P.obj x` on `P.lowerSet x ∩ closedBall yStar ε₁`. -/
theorem exists_uniform_lower_quadratic_growth {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {xStar : X} {yStar : Y} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar))
    (hh : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hg : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hjuc : P.HasLowerJUC xStar yStar μStar lamStar)
    {y : X → Y} {μ : X → ιh → ℝ} {lam : X → ιg → ℝ}
    (hy₀ : y xStar = yStar) (hμ₀ : μ xStar = μStar) (hlam₀ : lam xStar = lamStar)
    (hy_cont : ContinuousAt y xStar) (hμ_cont : ContinuousAt μ xStar)
    (hlam_cont : ContinuousAt lam xStar)
    (hkkt : ∀ᶠ x in 𝓝 xStar, P.HasLowerKKT x (y x) (μ x) (lam x)) :
    ∃ δ₁ > (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xStar δ₁, ∀ z ∈ P.lowerSet x ∩ Metric.closedBall yStar ε₁,
        P.obj x z + c * ‖z - y x‖ ^ 2 ≤ P.obj x (y x) := by
  by_contra hnot; push Not at hnot
  have hseq : ∀ n : ℕ, ∃ x ∈ Metric.closedBall xStar (1 / (n + 1 : ℝ)),
      ∃ z ∈ P.lowerSet x ∩ Metric.closedBall yStar (1 / (n + 1 : ℝ)),
        P.obj x (y x) < P.obj x z + (1 / (n + 1 : ℝ)) * ‖z - y x‖ ^ 2 := fun n ↦
    hnot _ (one_div_pos.2 (Nat.cast_add_one_pos n)) _ (one_div_pos.2 (Nat.cast_add_one_pos n))
      _ (one_div_pos.2 (Nat.cast_add_one_pos n))
  choose x hx_mem z hz_mem hlt using hseq
  have hd_ne : ∀ n : ℕ, z n - y (x n) ≠ 0 := fun n h0 ↦ by
    have h := hlt n; rw [sub_eq_zero.1 h0, sub_self, norm_zero, sq] at h; linarith
  have hx_tend : Tendsto x atTop (𝓝 xStar) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
    (fun _ ↦ dist_nonneg) (fun n ↦ Metric.mem_closedBall.1 (hx_mem n))
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hz_tend : Tendsto z atTop (𝓝 yStar) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
    (fun _ ↦ dist_nonneg) (fun n ↦ Metric.mem_closedBall.1 (hz_mem n).2)
    tendsto_one_div_add_atTop_nhds_zero_nat
  let d : ℕ → Y := fun n ↦ z n - y (x n); let u : ℕ → Y := fun n ↦ ‖d n‖⁻¹ • d n
  obtain ⟨uStar, huStar_mem, φ, hφ_mono, hu_tend⟩ := (isCompact_sphere (0 : Y) 1).tendsto_subseq
    (x := u) fun n ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hd_ne n))]
  have huStar_ne : uStar ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at huStar_mem; norm_num at huStar_mem
  have hxφ := hx_tend.comp hφ_mono.tendsto_atTop; have hzφ := hz_tend.comp hφ_mono.tendsto_atTop
  have hyφ : Tendsto (fun k ↦ y (x (φ k))) atTop (𝓝 yStar) := hy₀ ▸ hy_cont.tendsto.comp hxφ
  have hμφ : Tendsto (fun k ↦ μ (x (φ k))) atTop (𝓝 μStar) := hμ₀ ▸ hμ_cont.tendsto.comp hxφ
  have hlamφ : Tendsto (fun k ↦ lam (x (φ k))) atTop (𝓝 lamStar) :=
    hlam₀ ▸ hlam_cont.tendsto.comp hxφ
  have hd_norm_tend : Tendsto (fun k ↦ ‖d (φ k)‖) atTop (𝓝 0) := by
    simpa [d] using (hzφ.sub hyφ).norm
  have hdiff_quot : ∀ {F : X × Y → ℝ}, ContDiffAt ℝ 2 F (xStar, yStar) →
      Tendsto (fun k ↦ (F (x (φ k), z (φ k)) - F (x (φ k), y (x (φ k)))) / ‖d (φ k)‖)
        atTop (𝓝 (fderiv ℝ (fun y' ↦ F (xStar, y')) yStar uStar)) := fun hF ↦
    tendsto_diff_quot_snd hF hxφ hyφ hzφ (fun k ↦ hd_ne (φ k)) hu_tend
  have hkkt_ev := hxφ.eventually hkkt
  have heq_zero : ∀ i : ιh, fderiv ℝ (P.lowerEq i xStar) yStar uStar = 0 := fun i ↦
    tendsto_nhds_unique (hdiff_quot (hh i)) (tendsto_const_nhds.congr'
      (hkkt_ev.mono fun k hk ↦ by
        dsimp only [Function.comp_apply] at hk ⊢
        rw [((P.mem_lowerSet_iff).1 (hz_mem (φ k)).1).1 i, hk.1.1 i, sub_self, zero_div]))
  have hineq_le : ∀ j ∈ P.lowerActive xStar yStar,
      fderiv ℝ (P.lowerIneq j xStar) yStar uStar ≤ 0 := fun j hj ↦ by
    have hlam_pos : 0 < lamStar j := by linarith [(P.mem_lowerActive_iff).1 hj, hjuc.2.2.1 j]
    refine le_of_tendsto (hdiff_quot (hg j)) ?_
    filter_upwards [hkkt_ev,
      (tendsto_pi_nhds.1 hlamφ j).eventually (Ioi_mem_nhds hlam_pos)] with k hk hpos
    dsimp only [Function.comp_apply] at hk ⊢
    rw [(mul_eq_zero.1 (hk.2.2.1 j)).resolve_left hpos.ne', sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (((P.mem_lowerSet_iff).1 (hz_mem (φ k)).1).2 j)
      (norm_nonneg _)
  have hobj_ge : 0 ≤ fderiv ℝ (P.obj xStar) yStar uStar := by
    have hrhs : Tendsto (fun k ↦ -((1 / ((φ k : ℝ) + 1)) * ‖d (φ k)‖)) atTop (𝓝 0) := by
      simpa [Function.comp_def, mul_zero, neg_zero] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).mul
          hd_norm_tend).neg
    exact le_of_tendsto_of_tendsto hrhs (hdiff_quot hf) (Eventually.of_forall fun k ↦ by
      dsimp only
      rw [le_div_iff₀ (norm_pos_iff.2 (hd_ne (φ k)))]; nlinarith [hlt (φ k), sq (‖d (φ k)‖)])
  let H2 := lowerHessianY P; let pStar := ((xStar, yStar), (μStar, lamStar))
  let H2_star := H2 pStar; let α : ℝ := -(H2_star uStar uStar)
  have hα : 0 < α := by
    have hlt0 := hjuc.2.2.2 uStar ⟨heq_zero, hineq_le, hobj_ge⟩ huStar_ne
    have hL2 := congr_arg (fun L : Y →L[ℝ] StrongDual ℝ Y ↦ L uStar uStar)
      (fderiv2_y_lagrangian P xStar yStar μStar lamStar hf hh hg)
    dsimp only [α, H2_star, H2, pStar]; rw [lowerHessianY_def]; linarith
  have hH2_bd : ∀ᶠ p in 𝓝 pStar, ‖H2 p - H2_star‖ ≤ α / 8 :=
    ((continuousAt_lowerHessianY P μStar lamStar hf hh hg).tendsto.eventually
      (Metric.closedBall_mem_nhds H2_star (div_pos hα (by norm_num : (0 : ℝ) < 8)))).mono
      fun _ h ↦ by simpa [dist_eq_norm] using h
  have hcd_q : ∀ᶠ q in 𝓝 (xStar, yStar),
      ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) q ∧
      (∀ i, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) q) ∧
      (∀ j, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) q) :=
    (hf.eventually (by simp)).and
      ((Filter.eventually_all.2 fun i ↦ (hh i).eventually (by simp)).and
        (Filter.eventually_all.2 fun j ↦ (hg j).eventually (by simp)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((continuousAt_fst.eventually hcd_q).and hH2_bd)
  have hB_ev : ∀ᶠ k in atTop, H2_star (u (φ k)) (u (φ k)) < -(α / 2) :=
    (tendsto_clm_apply (tendsto_clm_apply tendsto_const_nhds hu_tend) hu_tend).eventually
      (Iio_mem_nhds (by dsimp only [α]; linarith))
  have hc_ev : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < α / 8 := by
    simpa [Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
        (Iio_mem_nhds (div_pos hα (by norm_num)))
  obtain ⟨k, hkkt_k, hxk, hyk, hzk, hμk, hlamk, hB_k, hc_k⟩ :=
    (hkkt_ev.and ((hxφ.eventually (Metric.ball_mem_nhds xStar hr)).and
      ((hyφ.eventually (Metric.ball_mem_nhds yStar hr)).and
        ((hzφ.eventually (Metric.ball_mem_nhds yStar hr)).and
          ((hμφ.eventually (Metric.ball_mem_nhds μStar hr)).and
            ((hlamφ.eventually (Metric.ball_mem_nhds lamStar hr)).and
              (hB_ev.and hc_ev))))))).exists
  let xk := x (φ k); let yk := y xk; let zk := z (φ k)
  let μk := μ xk; let lamk := lam xk; let dk := d (φ k)
  change P.HasLowerKKT xk yk μk lamk at hkkt_k
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((xk, yk + t • dk), (μk, lamk)) ∈ Metric.ball pStar r :=
    fun t ht ↦ by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff,
        max_lt_iff]
      exact ⟨⟨hxk, segment_mem_ball hyk hzk ht⟩, hμk, hlamk⟩
  have hL_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (fun w ↦ P.lagrangian xk w μk lamk) (yk + t • dk) := fun t ht ↦ by
    have hc := (hball (hseg t ht)).1
    rw [show (fun w ↦ P.lagrangian xk w μk lamk) = fun w ↦ P.obj xk w +
        (∑ i : ιh, μk i * P.lowerEq i xk w) - (∑ j : ιg, lamk j * P.lowerIneq j xk w) from
      funext fun w ↦ P.lagrangian_apply xk w μk lamk]
    exact ((hc.1.comp (yk + t • dk) (contDiffAt_const.prodMk contDiffAt_id)).add
      (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul
        ((hc.2.1 i).comp (yk + t • dk) (contDiffAt_const.prodMk contDiffAt_id)))).sub
      (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul
        ((hc.2.2 j).comp (yk + t • dk) (contDiffAt_const.prodMk contDiffAt_id)))
  let ψ : ℝ → ℝ := fun t ↦ P.lagrangian xk (yk + t • dk) μk lamk -
    P.lagrangian xk yk μk lamk - (t ^ 2 / 2) * H2_star dk dk
  let ψ' : ℝ → ℝ := fun t ↦
    fderiv ℝ (fun w ↦ P.lagrangian xk w μk lamk) (yk + t • dk) dk - t * H2_star dk dk
  let ψ'' : ℝ → ℝ := fun t ↦ H2 ((xk, yk + t • dk), (μk, lamk)) dk dk - H2_star dk dk
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ yk + s • dk) dk t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const dk).const_add yk
  have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; norm_num
    exact ((((hL_cd t ht).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (hline t)).sub_const _).fun_sub (hsq.mul_const _)
  have hd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' t) t := fun t ht ↦ by
    have h1 := (ContDiffAt.hasFDerivAt_fderiv_apply (hL_cd t ht) le_rfl dk).comp_hasDerivAt t
      (hline t)
    have h2 := ((hasDerivAt_id' t).mul_const (H2_star dk dk)).congr_deriv (one_mul _)
    have hc := (hball (hseg t ht)).1
    have hH2 := congr_arg (fun L : Y →L[ℝ] StrongDual ℝ Y ↦ L dk dk)
      (fderiv2_y_lagrangian P xk (yk + t • dk) μk lamk hc.1 hc.2.1 hc.2.2)
    refine (h1.fun_sub h2).congr_deriv ?_
    dsimp only [ψ'', H2]; rw [lowerHessianY_def]
    simp only [ContinuousLinearMap.flip_apply, sub_left_inj]
    simpa [add_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply] using hH2
  obtain ⟨c, hc, hs1⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one
    (fun t ht ↦ (hd1 t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd1 t (Ioo_subset_Icc_self ht))
  obtain ⟨s, hs, hs2⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' hc.1
    (fun t ht ↦ (hd2 t ⟨ht.1, ht.2.trans hc.2.le⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd2 t ⟨ht.1.le, ht.2.le.trans hc.2.le⟩)
  have hψ1 : ψ 1 = P.lagrangian xk zk μk lamk - P.lagrangian xk yk μk lamk -
      (1 / 2 : ℝ) * H2_star dk dk := by
    have hyz : yk + (1 : ℝ) • dk = zk := by rw [one_smul]; dsimp only [dk, d, yk, xk, zk]; abel
    dsimp only [ψ]; rw [hyz]; ring
  rw [show ψ 0 = 0 by simp [ψ], sub_zero, sub_zero, div_one] at hs1
  rw [show ψ' 0 = 0 by
      dsimp only [ψ']; rw [zero_smul, add_zero, hkkt_k.2.2.2, zero_apply, zero_mul, sub_zero],
    sub_zero, sub_zero, hs1, eq_div_iff hc.1.ne'] at hs2
  have hdn2 : 0 < ‖dk‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (hd_ne (φ k)))
  have hψ_bd : ψ 1 ≤ (α / 8) * ‖dk‖ ^ 2 := by
    have hbd := (hball (hseg s ⟨hs.1.le, hs.2.le.trans hc.2.le⟩)).2
    have h_abs : |ψ'' s| ≤ (α / 8) * ‖dk‖ ^ 2 := by
      rw [show ψ'' s = (H2 ((xk, yk + s • dk), (μk, lamk)) - H2_star) dk dk from rfl,
        ← Real.norm_eq_abs]
      calc ‖(H2 ((xk, yk + s • dk), (μk, lamk)) - H2_star) dk dk‖
          ≤ ‖(H2 ((xk, yk + s • dk), (μk, lamk)) - H2_star) dk‖ * ‖dk‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖H2 ((xk, yk + s • dk), (μk, lamk)) - H2_star‖ * ‖dk‖) * ‖dk‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg dk)
        _ ≤ ((α / 8) * ‖dk‖) * ‖dk‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbd (norm_nonneg dk)) (norm_nonneg dk)
        _ = (α / 8) * ‖dk‖ ^ 2 := by ring
    have hle_mul : ψ'' s * c ≤ (α / 8 * ‖dk‖ ^ 2) * 1 :=
      mul_le_mul (le_abs_self _ |>.trans h_abs) hc.2.le hc.1.le
        (mul_nonneg (div_nonneg hα.le (by norm_num)) (sq_nonneg _))
    rw [← hs2]; exact hle_mul.trans_eq (mul_one _)
  have hB_upper : H2_star dk dk ≤ -(α / 2) * ‖dk‖ ^ 2 := by
    have hsc : H2_star dk dk = ‖dk‖ ^ 2 * H2_star (u (φ k)) (u (φ k)) := by
      have hdn := (norm_pos_iff.2 (hd_ne (φ k))).ne'
      have hdk_eq : dk = ‖dk‖ • u (φ k) := by
        dsimp only [u, dk]; rw [smul_smul, mul_inv_cancel₀ hdn, one_smul]
      calc H2_star dk dk = H2_star (‖dk‖ • u (φ k)) (‖dk‖ • u (φ k)) := by conv_lhs => rw [hdk_eq]
        _ = ‖dk‖ ^ 2 * H2_star (u (φ k)) (u (φ k)) := by
            simp only [map_smul, smul_apply, smul_eq_mul]; ring
    rw [hsc]; nlinarith [hB_k, hdn2]
  have hLk_y : P.lagrangian xk yk μk lamk = P.obj xk yk := by
    rw [P.lagrangian_apply, Finset.sum_eq_zero (fun i _ ↦ by rw [hkkt_k.1.1 i, mul_zero]),
      Finset.sum_eq_zero (fun j _ ↦ hkkt_k.2.2.1 j)]; ring
  have hLk_z : P.obj xk zk ≤ P.lagrangian xk zk μk lamk := by
    have hzf := (P.mem_lowerSet_iff).1 (hz_mem (φ k)).1
    rw [P.lagrangian_apply, Finset.sum_eq_zero (fun i _ ↦ by rw [hzf.1 i, mul_zero]), add_zero]
    have hsum_le : (∑ j : ιg, lamk j * P.lowerIneq j xk zk) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hkkt_k.2.1 j) (hzf.2 j)
    linarith [hsum_le]
  have hquad : (1 / ((φ k : ℝ) + 1)) * ‖dk‖ ^ 2 < (α / 8) * ‖dk‖ ^ 2 :=
    mul_lt_mul_of_pos_right hc_k hdn2
  linarith [hLk_y, hLk_z, hψ1, hψ_bd, hB_upper, hlt (φ k), hquad]

/-- **Upper-level local optimality of the implicit value function** at a local minimax point:
`φ x := P.obj x (y x)` has a local minimum on `P.upperSet` at `xStar` along any continuous
local lower-KKT trajectory `(y, μ, lam)` through a lower JUC point. -/
theorem exists_nhds_valueFunction_le_of_isLocalMinimax {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {xStar : X} {yStar : Y} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar))
    (hh : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hg : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hminimax : P.IsLocalMinimax xStar yStar) (hjuc : P.HasLowerJUC xStar yStar μStar lamStar)
    {y : X → Y} {μ : X → ιh → ℝ} {lam : X → ιg → ℝ}
    (hy₀ : y xStar = yStar) (hμ₀ : μ xStar = μStar) (hlam₀ : lam xStar = lamStar)
    (hy_cont : ContinuousAt y xStar) (hμ_cont : ContinuousAt μ xStar)
    (hlam_cont : ContinuousAt lam xStar)
    (hkkt : ∀ᶠ x in 𝓝 xStar, P.HasLowerKKT x (y x) (μ x) (lam x)) :
    IsLocalMinOn (fun x ↦ P.obj x (y x)) P.upperSet xStar := by
  obtain ⟨δ₁, hδ₁, ε₁, hε₁, c, hc, hgrow⟩ := exists_uniform_lower_quadratic_growth P hf hh hg
    hjuc hy₀ hμ₀ hlam₀ hy_cont hμ_cont hlam_cont hkkt
  obtain ⟨-, -, δₘ, hδₘ, η, -, hη_tend, -, hsup⟩ := hminimax
  obtain ⟨r, hr, hη_lt⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hη_tend.eventually (Iio_mem_nhds hε₁)))
  let δ := min δ₁ (min δₘ (r / 2))
  have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min hδₘ (half_pos hr))
  have hηδ : η δ ≤ ε₁ := (hη_lt (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr)) hδ_pos).le
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [Metric.closedBall_mem_nhds xStar hδ_pos] with x hx hx_upper
  obtain ⟨z, ⟨hz_lower, hz_ball⟩, hz_le⟩ :=
    hsup δ ⟨hδ_pos, (min_le_right _ _).trans (min_le_left _ _)⟩ x ⟨hx_upper, hx⟩
  have hgrow_xz := hgrow x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx) z
    ⟨hz_lower, Metric.closedBall_subset_closedBall hηδ hz_ball⟩
  have hsq : 0 ≤ c * ‖z - y x‖ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  rw [hy₀]; linarith

end UniformQuadraticGrowth

/-! ### 2. Nonsingularity of the Active KKT Matrix (`ns`) -/

section KKTNonsingular

/-- Invertibility of `P.kktMatrix A x y μ lam` when `A` matches `P.lowerActive x y` under
`HasLowerJUC`. -/
theorem isUnit_kktMatrix_of_active_iff {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιh] [Fintype ιg] [DecidableEq ιh] [DecidableEq ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (A : Finset ιg) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (μ : ιh → ℝ) (lam : ιg → ℝ) (hA : ∀ j, j ∈ A ↔ j ∈ P.lowerActive x y)
    (hf : DifferentiableAt ℝ (P.obj x) y) (hh : ∀ i, DifferentiableAt ℝ (P.lowerEq i x) y)
    (hg : ∀ j, DifferentiableAt ℝ (P.lowerIneq j x) y) (hjuc : P.HasLowerJUC x y μ lam) :
    IsUnit (P.kktMatrix A x y μ lam) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (P.kktMatrix A x y μ lam).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  let v₁ : Fin m → ℝ := fun k ↦ v (.inl k); let v₂ : ιh → ℝ := fun i ↦ v (.inr (.inl i))
  let v₃ : A → ℝ := fun j ↦ v (.inr (.inr j))
  have hv_eq : v = Sum.elim v₁ (Sum.elim v₂ v₃) := by ext k; rcases k with k | (i | j) <;> rfl
  let G22 := Optimization.hessianMatrix (fun y' ↦ P.lagrangian x y' μ lam) y
  let Jy : Matrix (ιh ⊕ A) (Fin m) ℝ := Matrix.fromRows
    (ConstrainedMinimax.jacobianMatrix (fun y' i ↦ P.lowerEq i x y') y)
    (-ConstrainedMinimax.jacobianMatrix (fun y' (j : A) ↦ P.lowerIneq j.1 x y') y)
  rw [P.kktMatrix_def, hv_eq, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero] at hv
  have htop : G22 *ᵥ v₁ + Jyᵀ *ᵥ Sum.elim v₂ v₃ = 0 := congr_arg (fun w ↦ w ∘ Sum.inl) hv
  have hbot : Jy *ᵥ v₁ = 0 := congr_arg (fun w ↦ w ∘ Sum.inr) hv
  have hd_eq : ∀ i : ιh, fderiv ℝ (P.lowerEq i x) y (WithLp.toLp 2 v₁) = 0 := fun i ↦ by
    rw [ConstrainedMinimax.fderiv_eq_jacobianMatrix_mulVec (fun y' i ↦ P.lowerEq i x y') y
      (WithLp.toLp 2 v₁) i]
    simpa [Jy, Matrix.mulVec, dotProduct] using congr_fun hbot (.inl i)
  have hd_ineq : ∀ j ∈ P.lowerActive x y,
      fderiv ℝ (P.lowerIneq j x) y (WithLp.toLp 2 v₁) = 0 := fun j hj ↦ by
    rw [ConstrainedMinimax.fderiv_eq_jacobianMatrix_mulVec
      (fun y' (r : A) ↦ P.lowerIneq r.1 x y') y (WithLp.toLp 2 v₁) ⟨j, (hA j).2 hj⟩]
    simpa [Jy, Matrix.mulVec, dotProduct] using congr_fun hbot (.inr ⟨j, (hA j).2 hj⟩)
  have hd_cone : WithLp.toLp 2 v₁ ∈ P.lowerCriticalCone x y := by
    have hk := hjuc.1.lowerCriticalCone_eq_activeKernel hjuc.2.2.1 hf hh hg
    have hmem : WithLp.toLp 2 v₁ ∈ ((P.lowerProgram x).activeKernel y : Set _) := by
      rw [SetLike.mem_coe, Optimization.NonlinearProgram.mem_activeKernel_iff]
      refine ⟨hd_eq, fun j hj ↦ ?_⟩
      rw [funext (P.lowerProgram_ineqCon x j), fderiv_fun_neg, neg_apply,
        hd_ineq j (by simpa using hj), neg_zero]
    rwa [← hk] at hmem
  have hd0 : WithLp.toLp 2 v₁ = 0 := by
    by_contra hne
    have hdot : v₁ ⬝ᵥ (G22 *ᵥ v₁ + Jyᵀ *ᵥ Sum.elim v₂ v₃) = 0 := by rw [htop, dotProduct_zero]
    have hJy0 : v₁ ⬝ᵥ (Jyᵀ *ᵥ Sum.elim v₂ v₃) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hbot, zero_dotProduct]
    rw [dotProduct_add, hJy0, add_zero] at hdot
    dsimp only [G22] at hdot
    rw [← show (WithLp.toLp 2 v₁).ofLp = v₁ from rfl,
      ← Optimization.fderiv_fderiv_eq_dotProduct_mulVec] at hdot
    linarith [hjuc.2.2.2 _ hd_cone hne]
  have hv1_0 : v₁ = 0 := funext fun k ↦ congr_arg (fun w : EuclideanSpace ℝ (Fin m) ↦ w k) hd0
  rw [hv1_0, Matrix.mulVec_zero, zero_add] at htop
  have hsum : (∑ i : ιh, v₂ i • fderiv ℝ (P.lowerEq i x) y) +
      (∑ j : A, (-v₃ j) • fderiv ℝ (P.lowerIneq j.1 x) y) = 0 := by
    apply ContinuousLinearMap.ext; intro w
    conv_lhs => rw [← sum_ofLp_smul_single w, map_sum]
    simp only [zero_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, map_smul,
      smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := congr_fun htop k; dsimp only [Jy] at hk
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.neg_apply, ConstrainedMinimax.jacobianMatrix_apply, Pi.zero_apply] at hk
    rw [show (∑ i : ιh, v₂ i * fderiv ℝ (P.lowerEq i x) y (EuclideanSpace.single k 1)) +
        ∑ j : A, -v₃ j * fderiv ℝ (P.lowerIneq j.1 x) y (EuclideanSpace.single k 1) = 0 by
      simpa [mul_comm, mul_neg, neg_mul] using hk, mul_zero]
  let e : (ιh ⊕ A) ≃ (ιh ⊕ {j : ιg // j ∈ P.lowerActive x y}) :=
    Equiv.sumCongr (Equiv.refl ιh) (Equiv.subtypeEquiv (Equiv.refl ιg) fun j ↦ hA j)
  have hlicq_A : LinearIndependent ℝ (Sum.elim (fun i : ιh ↦ fderiv ℝ (P.lowerEq i x) y)
      (fun j : A ↦ fderiv ℝ (P.lowerIneq j.1 x) y)) := by
    have heq : Sum.elim (fun i : ιh ↦ fderiv ℝ (P.lowerEq i x) y)
        (fun j : A ↦ fderiv ℝ (P.lowerIneq j.1 x) y) =
        Sum.elim (fun i : ιh ↦ fderiv ℝ (P.lowerEq i x) y)
          (fun j : {j : ιg // j ∈ P.lowerActive x y} ↦ fderiv ℝ (P.lowerIneq j.1 x) y) ∘ e := by
      ext p; cases p <;> rfl
    rw [heq]; exact (linearIndependent_equiv' e rfl).2 ((P.hasLowerLICQ_iff).1 hjuc.2.1)
  have hzero_c := Fintype.linearIndependent_iff.1 hlicq_A (Sum.elim v₂ (-v₃))
    (by simpa [Fintype.sum_sum_type] using hsum)
  rw [hv_eq, hv1_0, show v₂ = 0 from funext fun i ↦ hzero_c (.inl i),
    show v₃ = 0 from funext fun j ↦ neg_eq_zero.1 (hzero_c (.inr j))]
  ext p; rcases p with k | (i | j) <;> rfl

/-- **Nonsingularity of the active lower-level KKT matrix**: under
`HasLowerJUC` and lower differentiability at `(x, y)`, `P.kktMatrix (P.lowerActiveFinset x y) x
y μ lam` is invertible (`IsUnit`). -/
theorem isUnit_kktMatrix {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιh] [Fintype ιg] [DecidableEq ιh] [DecidableEq ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    {μ : ιh → ℝ} {lam : ιg → ℝ}
    (hf : DifferentiableAt ℝ (P.obj x) y) (hh : ∀ i, DifferentiableAt ℝ (P.lowerEq i x) y)
    (hg : ∀ j, DifferentiableAt ℝ (P.lowerIneq j x) y) (hjuc : P.HasLowerJUC x y μ lam) :
    IsUnit (P.kktMatrix (P.lowerActiveFinset x y) x y μ lam) :=
  isUnit_kktMatrix_of_active_iff P (P.lowerActiveFinset x y) x y μ lam
    (fun _ ↦ P.mem_lowerActiveFinset_iff) hf hh hg hjuc

/-- Nonvanishing determinant of `P.kktMatrix (P.lowerActiveFinset x y) x y μ lam` under
`HasLowerJUC`. -/
theorem det_kktMatrix_ne_zero {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιh] [Fintype ιg] [DecidableEq ιh] [DecidableEq ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    {μ : ιh → ℝ} {lam : ιg → ℝ}
    (hf : DifferentiableAt ℝ (P.obj x) y) (hh : ∀ i, DifferentiableAt ℝ (P.lowerEq i x) y)
    (hg : ∀ j, DifferentiableAt ℝ (P.lowerIneq j x) y) (hjuc : P.HasLowerJUC x y μ lam) :
    (P.kktMatrix (P.lowerActiveFinset x y) x y μ lam).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_kktMatrix P hf hh hg hjuc)).ne_zero

/-- **Eventual nonsingularity of `P.kktMatrix`** along a continuous trajectory through a lower
JUC point. -/
theorem eventually_isUnit_kktMatrix {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιh] [Fintype ιg] [DecidableEq ιh] [DecidableEq ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    {xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)}
    {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.obj p.1 p.2) (xStar, yStar))
    (hh : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.lowerEq i p.1 p.2) (xStar, yStar))
    (hg : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hjuc : P.HasLowerJUC xStar yStar μStar lamStar)
    {y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {μ : EuclideanSpace ℝ (Fin n) → ιh → ℝ} {lam : EuclideanSpace ℝ (Fin n) → ιg → ℝ}
    (hy₀ : y xStar = yStar) (hμ₀ : μ xStar = μStar) (hlam₀ : lam xStar = lamStar)
    (hy_cont : ContinuousAt y xStar) (hμ_cont : ContinuousAt μ xStar)
    (hlam_cont : ContinuousAt lam xStar) :
    ∀ᶠ x in 𝓝 xStar,
      IsUnit (P.kktMatrix (P.lowerActiveFinset xStar yStar) x (y x) (μ x) (lam x)) := by
  let A := P.lowerActiveFinset xStar yStar
  obtain ⟨hf_diff, hh_diff, hg_diff⟩ := lower_differentiableAt_y P hf hh hg
  have hdet0 := det_kktMatrix_ne_zero P hf_diff hh_diff hg_diff hjuc
  have hxy_cont : ContinuousAt (fun x ↦ (x, y x)) xStar := continuousAt_id.prodMk hy_cont
  have hfd_ev := eventually_contDiffAt_lower_graph P (hy₀ ▸ hf) (fun i ↦ hy₀ ▸ hh i)
    (fun r ↦ hy₀ ▸ hg r) hy_cont
  have hG22_cont : ∀ j k : Fin m, ContinuousAt
      (fun x ↦ Optimization.hessianMatrix (fun y' ↦ P.lagrangian x y' (μ x) (lam x)) (y x) j k)
      xStar := fun j k ↦ by
    have hHc : ContinuousAt (fun x ↦ lowerHessianY P ((x, y x), (μ x, lam x))
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))) xStar :=
      tendsto_clm_apply (tendsto_clm_apply
        ((continuousAt_lowerHessianY P μStar lamStar hf hh hg).comp_of_eq
          (hxy_cont.prodMk (hμ_cont.prodMk hlam_cont))
          (by simp [hy₀, hμ₀, hlam₀])).tendsto tendsto_const_nhds) tendsto_const_nhds
    refine hHc.congr (hfd_ev.mono fun x hx ↦ ?_)
    simp only [Optimization.hessianMatrix_apply]
    rw [fderiv2_y_lagrangian P x (y x) (μ x) (lam x) hx.1 hx.2.1 hx.2.2, lowerHessianY_def]
  have h_df : ∀ {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ},
      ContDiffAt ℝ 2 F (xStar, yStar) → ∀ k : Fin m, ContinuousAt
        (fun x ↦ fderiv ℝ (fun y' ↦ F (x, y')) (y x) (EuclideanSpace.single k 1)) xStar :=
    fun hF k ↦ tendsto_clm_apply (((hF.fderiv_slice (m := 1) le_rfl).continuousAt.comp_of_eq
      hxy_cont (by simp [hy₀])).tendsto) tendsto_const_nhds
  have hK_entry : ∀ a b : Fin m ⊕ (ιh ⊕ A),
      ContinuousAt (fun x ↦ P.kktMatrix A x (y x) (μ x) (lam x) a b) xStar := fun a b ↦ by
    rcases a with j | (i | r) <;> rcases b with k | (l | s)
    · simpa [P.kktMatrix_def, Matrix.fromBlocks_apply₁₁] using hG22_cont j k
    · simpa [P.kktMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply,
        Matrix.fromRows_apply_inl, ConstrainedMinimax.jacobianMatrix_apply] using h_df (hh l) j
    · simpa [P.kktMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply,
        Matrix.fromRows_apply_inr, Matrix.neg_apply, ConstrainedMinimax.jacobianMatrix_apply]
        using (h_df (hg s.1) j).neg
    · simpa [P.kktMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.fromRows_apply_inl,
        ConstrainedMinimax.jacobianMatrix_apply] using h_df (hh i) k
    · simpa [P.kktMatrix_def, Matrix.fromBlocks_apply₂₂] using continuousAt_const
    · simpa [P.kktMatrix_def, Matrix.fromBlocks_apply₂₂] using continuousAt_const
    · simpa [P.kktMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.fromRows_apply_inr,
        Matrix.neg_apply, ConstrainedMinimax.jacobianMatrix_apply] using (h_df (hg r.1) k).neg
    · simpa [P.kktMatrix_def, Matrix.fromBlocks_apply₂₂] using continuousAt_const
    · simpa [P.kktMatrix_def, Matrix.fromBlocks_apply₂₂] using continuousAt_const
  have hdet_cont : ContinuousAt (fun x ↦ (P.kktMatrix A x (y x) (μ x) (lam x)).det) xStar := by
    simp_rw [Matrix.det_apply]
    exact tendsto_finsetSum _ fun σ _ ↦
      (tendsto_finsetProd _ fun i _ ↦ (hK_entry (σ i) i).tendsto).const_smul _
  exact (hdet_cont.tendsto.eventually
    (isOpen_ne.mem_nhds (by simpa [hy₀, hμ₀, hlam₀] using hdet0))).mono fun x hx ↦
    (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hx)

end KKTNonsingular

end Papers.arxiv_2111_05680

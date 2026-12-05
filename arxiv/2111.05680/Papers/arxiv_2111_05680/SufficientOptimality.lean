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

public import Papers.arxiv_2111_05680.ValueFunction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Second-Order Sufficient Optimality Conditions and Two-Level Quadratic Growth (`th:Sc`)

Formalizes the second-order sufficient optimality conditions and two-level
quadratic growth inequality for constrained minimax optimization from
Section 2 of Dai and Zhang (2021, `arXiv:2111.05680v1`).

## Main declarations

- `localMinimax_and_quadraticGrowth_of_upperSSOSC`: under `$C^2$` regularity, `HasLowerJUC`,
  nonempty upper KKT multiplier set, and strict positivity of the supremum over `\Lambda(x*)`
  of the Schur-reduced Hessian on nonzero critical directions, two-level
  quadratic growth holds and `(x*, y*)` is a local minimax point.
-/

public section

open Filter Set Matrix
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_05680

section TaylorAndQuotients

private lemma second_order_taylor_error_le_suff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : E → ℝ} {x : E} (hh : ContDiffAt ℝ 2 h x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |h y - h x - fderiv ℝ h x (y - x) -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ h) x (y - x) (y - x)| ≤ ε * ‖y - x‖ ^ 2 := by
  have hdiff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ h z :=
    (hh.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt two_ne_zero
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hh.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 hdiff2.hasFDerivAt.isLittleO hε)
  refine Metric.eventually_nhds_iff.2 ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ ?_⟩
  let v := y - x; let H := fderiv ℝ (fderiv ℝ h) x
  have hvn : ‖v‖ < min r₁ r₂ := by rwa [dist_eq_norm] at hy
  let φ : ℝ → ℝ := fun t ↦ h (x + t • v) - h x - t * fderiv ℝ h x v - (t * t / 2) * H v v
  let φ' : ℝ → ℝ := fun t ↦ (fderiv ℝ h (x + t • v) - fderiv ℝ h x - H (t • v)) v
  have hdt : ∀ {t r : ℝ}, 0 ≤ t → t ≤ 1 → min r₁ r₂ ≤ r → dist (x + t • v) x < r := by
    intro t r h0 h1 hr
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg v) h1).trans_lt (hvn.trans_le hr)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    have hlin : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ h x v) (fderiv ℝ h x v) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (fderiv ℝ h x v)
    have hsq : HasDerivAt (fun s : ℝ ↦ s * s / 2) t t :=
      (((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2).congr_deriv (by ring)
    exact ((((hb₁ (hdt ht.1 ht.2 (min_le_left _ _))).hasFDerivAt.comp_hasDerivAt t hline).sub_const
      (h x)).fun_sub hlin).fun_sub (hsq.mul_const (H v v)) |>.congr_deriv (by simp [φ', map_smul])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hφ1 : φ 1 - φ 0 = h y - h x - fderiv ℝ h x v - (1 / 2 : ℝ) * H v v := by simp [φ, v]
  rw [sub_zero, div_one, hφ1] at hslope
  have hbd : ‖fderiv ℝ h (x + c • v) - fderiv ℝ h x - H (c • v)‖ ≤ ε * ‖c • v‖ := by
    simpa only [add_sub_cancel_left] using hb₂ (hdt hc.1.le hc.2.le (min_le_right _ _))
  have hcv : ‖c • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1.le]
    exact mul_le_of_le_one_left (norm_nonneg v) hc.2.le
  rw [← hslope, ← Real.norm_eq_abs]
  calc ‖φ' c‖
      ≤ ‖fderiv ℝ h (x + c • v) - fderiv ℝ h x - H (c • v)‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (ε * ‖c • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
    _ ≤ (ε * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcv hε.le) (norm_nonneg v)
    _ = ε * ‖v‖ ^ 2 := by ring

private lemma tendsto_diff_quot_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {xStar uStar : E} (hh : DifferentiableAt ℝ h xStar)
    {x : ℕ → E} (hx : Tendsto x atTop (𝓝 xStar)) (hne : ∀ k, x k - xStar ≠ 0)
    (hu : Tendsto (fun k ↦ ‖x k - xStar‖⁻¹ • (x k - xStar)) atTop (𝓝 uStar)) :
    Tendsto (fun k ↦ (h (x k) - h xStar) / ‖x k - xStar‖) atTop (𝓝 (fderiv ℝ h xStar uStar)) := by
  have hu_lim : Tendsto (fun k ↦ fderiv ℝ h xStar (‖x k - xStar‖⁻¹ • (x k - xStar))) atTop
      (𝓝 (fderiv ℝ h xStar uStar)) :=
    ((fderiv ℝ h xStar).continuous.tendsto uStar).comp hu
  have ho : Tendsto (fun k ↦ (h (x k) - h xStar) / ‖x k - xStar‖ -
      fderiv ℝ h xStar (‖x k - xStar‖⁻¹ • (x k - xStar))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hx.eventually (Asymptotics.isLittleO_iff.1 hh.hasFDerivAt.isLittleO (half_pos hε)))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hbd := hN k hk
    have hdn : 0 < ‖x k - xStar‖ := norm_pos_iff.2 (hne k)
    rw [dist_zero_right, Real.norm_eq_abs]
    have heq : (h (x k) - h xStar) / ‖x k - xStar‖ -
        fderiv ℝ h xStar (‖x k - xStar‖⁻¹ • (x k - xStar)) =
        (h (x k) - h xStar - fderiv ℝ h xStar (x k - xStar)) / ‖x k - xStar‖ := by
      rw [map_smul, smul_eq_mul, inv_mul_eq_div]; ring
    rw [heq, abs_div, abs_of_pos hdn]
    have hle : |h (x k) - h xStar - fderiv ℝ h xStar (x k - xStar)| / ‖x k - xStar‖ ≤ ε / 2 := by
      rw [div_le_iff₀ hdn]
      simpa [Real.norm_eq_abs] using hbd
    linarith [hle, half_lt_self hε]
  simpa using ho.add hu_lim

end TaylorAndQuotients

/-- **Second-order sufficient optimality conditions and two-level quadratic growth**: under
`$C^2$` regularity, `HasLowerJUC`, and strict
positivity of `\sup_{(u,v) \in \Lambda(x*)} d^T schurReducedHessian ... d` for all nonzero
`d \in C(x*)`, lower and upper quadratic growth hold and `(xStar, yStar)`
is a local minimax point. (Note: when `C(x*) \ {0}` is nonempty, `hssosc` provides multipliers
in `\Lambda(x*)` directly; when `C(x*) = {0}`, quadratic growth holds automatically without
constructing an auxiliary multiplier.) -/
theorem localMinimax_and_quadraticGrowth_of_upperSSOSC
    {n m : ℕ} {ιH ιG ιh ιg : Type*} [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    {xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)}
    {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hx_feas : xStar ∈ P.upperSet) (hy_feas : yStar ∈ P.lowerSet xStar)
    (hf : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.obj p.1 p.2) (xStar, yStar))
    (hh : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hg : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hH : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hG : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar)
    (hjuc : P.HasLowerJUC xStar yStar μStar lamStar)
    (hssosc : ∀ d ∈ P.upperCriticalCone xStar yStar μStar lamStar, d ≠ 0 →
      ∃ p ∈ P.upperMultiplierSet xStar yStar μStar lamStar,
        0 < d.ofLp ⬝ᵥ
          (P.schurReducedHessian (P.lowerActiveFinset xStar yStar) xStar p.1 p.2 yStar μStar
            lamStar *ᵥ d.ofLp)) :
    ∃ δ₁ > (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∃ γ₁ > (0 : ℝ), ∃ γ₂ > (0 : ℝ),
      (∀ y ∈ P.lowerSet xStar ∩ Metric.closedBall yStar ε₁,
        P.obj xStar y + (γ₁ / 2) * ‖y - yStar‖ ^ 2 ≤ P.obj xStar yStar) ∧
      (∀ x ∈ P.upperSet ∩ Metric.closedBall xStar δ₁,
        ∃ z ∈ P.lowerSet x ∩ Metric.closedBall yStar ε₁,
          P.obj xStar yStar + (γ₂ / 2) * ‖x - xStar‖ ^ 2 ≤ P.obj x z) ∧
      P.IsLocalMinimax xStar yStar := by
  classical
  let X := EuclideanSpace ℝ (Fin n)
  let Y := EuclideanSpace ℝ (Fin m)
  obtain ⟨δ₀, hδ₀, ε₀, _, y, μ, lam, hy0, hμ0, hlam0, hcd_all, _, hjuc_all, _⟩ :=
    exists_lowerJUC_trajectory P hf hh hg hjuc
  have hcb := Metric.closedBall_mem_nhds xStar hδ₀
  have hcd_star := hcd_all xStar (Metric.mem_closedBall_self hδ₀.le)
  have hkkt_ev : ∀ᶠ x in 𝓝 xStar, P.HasLowerKKT x (y x) (μ x) (lam x) :=
    Filter.eventually_of_mem hcb fun x hx ↦ (hjuc_all x hx).1
  obtain ⟨δ_low, hδ_low, ε₁, hε₁, c_low, hc_low, hgrow_low⟩ :=
    exists_uniform_lower_quadratic_growth P hf hh hg hjuc hy0 hμ0 hlam0
      hcd_star.1.continuousAt hcd_star.2.1.continuousAt hcd_star.2.2.continuousAt hkkt_ev
  let φ : X → ℝ := fun x ↦ P.obj x (y x)
  have hf_d : DifferentiableAt ℝ (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, y xStar) := by
    rw [hy0]; exact hf.differentiableAt two_ne_zero
  have hh_d : ∀ i, DifferentiableAt ℝ (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, y xStar) :=
    fun i ↦ by rw [hy0]; exact (hh i).differentiableAt two_ne_zero
  have hg_d : ∀ j, DifferentiableAt ℝ (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, y xStar) :=
    fun j ↦ by rw [hy0]; exact (hg j).differentiableAt two_ne_zero
  have hφ_fd :
      fderiv ℝ φ xStar = fderiv ℝ (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar := by
    have hfd := (hasFDerivAt_valueFunction P hf_d hh_d hg_d
      (hcd_star.1.differentiableAt one_ne_zero) hcd_star.2.2.continuousAt hkkt_ev).fderiv
    simpa [φ, hy0, hμ0, hlam0] using hfd
  have hφ_cd : ContDiffAt ℝ 2 φ xStar := contDiffAt_valueFunction P
    (hy0.symm ▸ hf) (fun i ↦ hy0.symm ▸ hh i) (fun j ↦ hy0.symm ▸ hg j)
    hcd_star.1 hcd_star.2.1 hcd_star.2.2 hkkt_ev
  have hupper_grow : ∃ δ₂ > (0 : ℝ), ∃ c_up > (0 : ℝ),
      ∀ x ∈ P.upperSet ∩ Metric.closedBall xStar δ₂,
        P.obj xStar yStar + c_up * ‖x - xStar‖ ^ 2 ≤ φ x := by
    by_contra hnot; push Not at hnot
    have hseq : ∀ k : ℕ, ∃ x ∈ P.upperSet ∩ Metric.closedBall xStar (1 / (k + 1 : ℝ)),
        φ x < P.obj xStar yStar + (1 / (k + 1 : ℝ)) * ‖x - xStar‖ ^ 2 := fun k ↦
      hnot _ (one_div_pos.2 (Nat.cast_add_one_pos k)) _ (one_div_pos.2 (Nat.cast_add_one_pos k))
    choose x hx_mem hlt using hseq
    have hne : ∀ k : ℕ, x k - xStar ≠ 0 := fun k h0 ↦ by
      have h := hlt k
      rw [sub_eq_zero.1 h0, show φ xStar = P.obj xStar yStar by simp [φ, hy0], sub_self,
        norm_zero, sq] at h
      linarith
    have hx_tend : Tendsto x atTop (𝓝 xStar) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
      (fun _ ↦ dist_nonneg) (fun k ↦ Metric.mem_closedBall.1 (hx_mem k).2)
      tendsto_one_div_add_atTop_nhds_zero_nat
    let d : ℕ → X := fun k ↦ x k - xStar
    let u : ℕ → X := fun k ↦ ‖d k‖⁻¹ • d k
    obtain ⟨uStar, huStar_mem, ψ, hψ_mono, hu_tend⟩ := (isCompact_sphere (0 : X) 1).tendsto_subseq
      (x := u) fun k ↦ by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne k))]
    have huStar_ne : uStar ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, h0, dist_self] at huStar_mem; norm_num at huStar_mem
    have hxψ := hx_tend.comp hψ_mono.tendsto_atTop
    have huStar_cone : uStar ∈ P.upperCriticalCone xStar yStar μStar lamStar := by
      refine ⟨fun j ↦ ?_, fun i hi ↦ ?_, ?_⟩
      · have hq := tendsto_diff_quot_pt ((hH j).differentiableAt two_ne_zero) hxψ
          (fun k ↦ hne (ψ k)) hu_tend
        exact tendsto_nhds_unique hq (tendsto_const_nhds.congr fun k ↦ by
          dsimp only [Function.comp_apply]
          rw [(hx_mem (ψ k)).1.1 j, hx_feas.1 j, sub_self, zero_div])
      · have hq := tendsto_diff_quot_pt ((hG i).differentiableAt two_ne_zero) hxψ
          (fun k ↦ hne (ψ k)) hu_tend
        refine le_of_tendsto hq (Eventually.of_forall fun k ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [P.mem_upperActive_iff.1 hi, sub_zero]
        exact div_nonpos_of_nonpos_of_nonneg ((hx_mem (ψ k)).1.2 i) (norm_nonneg _)
      · rw [← hφ_fd]
        have hq := tendsto_diff_quot_pt (hφ_cd.differentiableAt two_ne_zero) hxψ
          (fun k ↦ hne (ψ k)) hu_tend
        have hdψ : Tendsto (fun k ↦ ‖d (ψ k)‖) atTop (𝓝 0) := by
          have hn : Tendsto (fun k ↦ ‖x (ψ k) - xStar‖) atTop (𝓝 ‖xStar - xStar‖) :=
            (hxψ.sub tendsto_const_nhds).norm
          simpa [d] using hn
        have hrhs : Tendsto (fun k ↦ (1 / ((ψ k : ℝ) + 1)) * ‖d (ψ k)‖) atTop (𝓝 0) := by
          simpa [Function.comp_def, mul_zero] using
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop).mul hdψ
        exact le_of_tendsto_of_tendsto hq hrhs (Eventually.of_forall fun k ↦ by
          dsimp only [Function.comp_apply]
          have hdn : 0 < ‖d (ψ k)‖ := norm_pos_iff.2 (hne (ψ k))
          have h1 := hlt (ψ k)
          rw [show P.obj xStar yStar = φ xStar by simp [φ, hy0]] at h1
          change (φ (x (ψ k)) - φ xStar) / ‖d (ψ k)‖ ≤ (1 / ((ψ k : ℝ) + 1)) * ‖d (ψ k)‖
          rw [div_le_iff₀ hdn]
          nlinarith [sq (‖d (ψ k)‖)])
    obtain ⟨⟨u₀, v₀⟩, hΛ₀, hpos_schur⟩ := hssosc uStar huStar_cone huStar_ne
    let L_up : X → ℝ := fun x' ↦
      φ x' + (∑ j : ιH, u₀ j * P.upperEq j x') + (∑ i : ιG, v₀ i * P.upperIneq i x')
    have hL_cd : ContDiffAt ℝ 2 L_up xStar :=
      (hφ_cd.add (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hH j))).add
        (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hG i))
    have hL_star : L_up xStar = P.obj xStar yStar := by
      dsimp only [L_up, φ]
      rw [hy0, Finset.sum_eq_zero (fun j _ ↦ by rw [hx_feas.1 j, mul_zero]),
        Finset.sum_eq_zero (fun i _ ↦ hΛ₀.2.2.1 i), add_zero, add_zero]
    have hL_le : ∀ x' ∈ P.upperSet, L_up x' ≤ φ x' := fun x' hx' ↦ by
      dsimp only [L_up]
      rw [Finset.sum_eq_zero (fun j _ ↦ by rw [hx'.1 j, mul_zero]), add_zero]
      have hsum : (∑ i : ιG, v₀ i * P.upperIneq i x') ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hΛ₀.2.1 i) (hx'.2 i)
      linarith
    have hL_d0 : fderiv ℝ L_up xStar = 0 := by
      have h1 : fderiv ℝ L_up xStar = fderiv ℝ φ xStar +
          (∑ j : ιH, u₀ j • fderiv ℝ (P.upperEq j) xStar) +
          (∑ i : ιG, v₀ i • fderiv ℝ (P.upperIneq i) xStar) :=
        (((hφ_cd.differentiableAt two_ne_zero).hasFDerivAt.add (HasFDerivAt.fun_sum fun j _ ↦
          ((hH j).differentiableAt two_ne_zero).hasFDerivAt.const_mul (u₀ j))).add
          (HasFDerivAt.fun_sum fun i _ ↦
            ((hG i).differentiableAt two_ne_zero).hasFDerivAt.const_mul (v₀ i))).fderiv
      rw [h1, hφ_fd]; exact hΛ₀.2.2.2
    have hL_hess : Optimization.hessianMatrix L_up xStar =
        P.schurReducedHessian (P.lowerActiveFinset xStar yStar)
          xStar u₀ v₀ yStar μStar lamStar := by
      have hres := hessianMatrix_upperLagrangian_valueFunction_eq P
        (P.lowerActiveFinset xStar yStar) u₀ v₀
        (hy0.symm ▸ hf) (fun i ↦ hy0.symm ▸ hh i) (fun j ↦ hy0.symm ▸ hg j) hH hG
        hcd_star.1 hcd_star.2.1 hcd_star.2.2 hkkt_ev (hy0 ▸ hμ0 ▸ hlam0 ▸ hjuc)
        (fun _ ↦ by simp [hy0])
      simpa [L_up, φ, hy0, hμ0, hlam0] using hres
    let α : ℝ := fderiv ℝ (fderiv ℝ L_up) xStar uStar uStar
    have hα : 0 < α := by
      dsimp only [α]
      rwa [Optimization.fderiv_fderiv_eq_dotProduct_mulVec, hL_hess]
    have htay := hxψ.eventually
      (second_order_taylor_error_le_suff hL_cd (div_pos hα (by norm_num : (0 : ℝ) < 8)))
    have hq_lim : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ L_up) xStar (u (ψ k)) (u (ψ k)))
        atTop (𝓝 α) :=
      tendsto_clm_apply (tendsto_clm_apply tendsto_const_nhds hu_tend) hu_tend
    have hq_ev : ∀ᶠ k in atTop, α / 2 < fderiv ℝ (fderiv ℝ L_up) xStar (u (ψ k)) (u (ψ k)) :=
      hq_lim.eventually (Ioi_mem_nhds (half_lt_self hα))
    have hc_ev : ∀ᶠ k in atTop, 1 / ((ψ k : ℝ) + 1) < α / 8 := by
      simpa [Function.comp_def] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop).eventually
          (Iio_mem_nhds (div_pos hα (by norm_num)))
    obtain ⟨k, hk_tay, hk_q, hk_c⟩ := (htay.and (hq_ev.and hc_ev)).exists
    have hdn2 : 0 < ‖d (ψ k)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (hne (ψ k)))
    have hq_d : fderiv ℝ (fderiv ℝ L_up) xStar (d (ψ k)) (d (ψ k)) =
        ‖d (ψ k)‖ ^ 2 * fderiv ℝ (fderiv ℝ L_up) xStar (u (ψ k)) (u (ψ k)) := by
      have hdn := (norm_pos_iff.2 (hne (ψ k))).ne'
      have hdk : d (ψ k) = ‖d (ψ k)‖ • u (ψ k) := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hdn, one_smul]
      calc fderiv ℝ (fderiv ℝ L_up) xStar (d (ψ k)) (d (ψ k))
          = fderiv ℝ (fderiv ℝ L_up) xStar (‖d (ψ k)‖ • u (ψ k)) (‖d (ψ k)‖ • u (ψ k)) := by
            conv_lhs => rw [hdk]
        _ = ‖d (ψ k)‖ ^ 2 * fderiv ℝ (fderiv ℝ L_up) xStar (u (ψ k)) (u (ψ k)) := by
            simp only [map_smul, smul_apply, smul_eq_mul]; ring
    have hq_lb : (α / 4) * ‖d (ψ k)‖ ^ 2 <
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ L_up) xStar (d (ψ k)) (d (ψ k)) := by
      rw [hq_d]; nlinarith [hk_q, hdn2]
    rw [hL_d0, zero_apply, sub_zero, hL_star] at hk_tay
    dsimp only [Function.comp_apply] at hk_tay
    have hk_tay' : |L_up (x (ψ k)) - P.obj xStar yStar -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ L_up) xStar (d (ψ k)) (d (ψ k))| ≤
        α / 8 * ‖d (ψ k)‖ ^ 2 := hk_tay
    have hL_lb : P.obj xStar yStar + (α / 8) * ‖d (ψ k)‖ ^ 2 < L_up (x (ψ k)) := by
      linarith [(abs_le.1 hk_tay').1, hq_lb]
    have hL_ub : L_up (x (ψ k)) ≤ φ (x (ψ k)) := hL_le (x (ψ k)) (hx_mem (ψ k)).1
    have hquad : (1 / ((ψ k : ℝ) + 1)) * ‖d (ψ k)‖ ^ 2 < (α / 8) * ‖d (ψ k)‖ ^ 2 :=
      mul_lt_mul_of_pos_right hk_c hdn2
    linarith [hlt (ψ k), hL_lb, hL_ub, hquad]
  obtain ⟨δ₂, hδ₂, c_up, hc_up, hgrow_up⟩ := hupper_grow
  obtain ⟨K, U_y, hU_y, hy_lip⟩ :=
    (ContDiffAt.hasStrictFDerivAt_fderiv hcd_star.1 one_ne_zero).exists_lipschitzOnWith
  obtain ⟨r_y, hr_y, hr_y_ball⟩ := Metric.mem_nhds_iff.1 hU_y
  let δ₁ : ℝ := min (min δ₀ (r_y / 2)) (min δ₂ (ε₁ / ((K : ℝ) + 1)))
  have hδ₁ : 0 < δ₁ :=
    lt_min (lt_min hδ₀ (half_pos hr_y)) (lt_min hδ₂ (div_pos hε₁ (by positivity)))
  have h_yx_ball : ∀ x ∈ Metric.closedBall xStar δ₁, ‖y x - yStar‖ ≤ (K : ℝ) * ‖x - xStar‖ :=
    fun x hx ↦ by
      have hx_r : dist x xStar < r_y :=
        (Metric.mem_closedBall.1 (Metric.closedBall_subset_closedBall
          ((min_le_left _ _).trans (min_le_right _ _)) hx)).trans_lt (half_lt_self hr_y)
      have hx_U : x ∈ U_y := hr_y_ball (Metric.mem_ball.2 hx_r)
      have hxStar_U : xStar ∈ U_y := hr_y_ball (Metric.mem_ball_self hr_y)
      simpa [dist_eq_norm, hy0] using hy_lip.dist_le_mul x hx_U xStar hxStar_U
  have h_yx_eps : ∀ x ∈ Metric.closedBall xStar δ₁, y x ∈ Metric.closedBall yStar ε₁ :=
    fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := h_yx_ball x hx
    have h2 : ‖x - xStar‖ ≤ ε₁ / ((K : ℝ) + 1) := by
      simpa [dist_eq_norm] using
        Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _)) hx
    calc ‖y x - yStar‖ ≤ (K : ℝ) * ‖x - xStar‖ := h1
      _ ≤ ((K : ℝ) + 1) * (ε₁ / ((K : ℝ) + 1)) :=
          mul_le_mul (by linarith [K.coe_nonneg]) h2 (norm_nonneg _) (by positivity)
      _ = ε₁ := mul_div_cancel₀ ε₁ (by positivity)
  refine ⟨δ₁, hδ₁, ε₁, hε₁, 2 * c_low, by linarith, 2 * c_up, by linarith,
    fun y' hy' ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have hgl := hgrow_low xStar (Metric.mem_closedBall_self hδ_low.le) y' hy'
    rw [hy0] at hgl
    linarith [show (2 * c_low) / 2 = c_low by ring]
  · have hx0 : x ∈ Metric.closedBall xStar δ₀ :=
      Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _)) hx.2
    have hx2 : x ∈ P.upperSet ∩ Metric.closedBall xStar δ₂ :=
      ⟨hx.1, Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) hx.2⟩
    refine ⟨y x, ⟨(hjuc_all x hx0).1.1, h_yx_eps x hx.2⟩, ?_⟩
    have hgu := hgrow_up x hx2
    linarith [show (2 * c_up) / 2 = c_up by ring]
  · refine ⟨hx_feas, hy_feas, min δ₁ ε₁, lt_min hδ₁ hε₁, fun δ ↦ ((K : ℝ) + 1) * δ,
      fun δ hδ ↦ mul_nonneg (by positivity) hδ.1.le, ?_, fun δ hδ y' hy' ↦ ?_, fun δ hδ x hx ↦ ?_⟩
    · simpa using ((tendsto_const_nhds (x := (K : ℝ) + 1)).mul
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left nhdsWithin_le_nhds
    · have hy'_eps : y' ∈ P.lowerSet xStar ∩ Metric.closedBall yStar ε₁ :=
        ⟨hy'.1, Metric.closedBall_subset_closedBall (hδ.2.trans (min_le_right _ _)) hy'.2⟩
      have hgl := hgrow_low xStar (Metric.mem_closedBall_self hδ_low.le) y' hy'_eps
      rw [hy0] at hgl
      linarith [mul_nonneg hc_low.le (sq_nonneg ‖y' - yStar‖)]
    · have hx1 : x ∈ Metric.closedBall xStar δ₁ :=
        Metric.closedBall_subset_closedBall (hδ.2.trans (min_le_left _ _)) hx.2
      have hx0 : x ∈ Metric.closedBall xStar δ₀ :=
        Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _)) hx1
      have hx2 : x ∈ P.upperSet ∩ Metric.closedBall xStar δ₂ :=
        ⟨hx.1, Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) hx1⟩
      refine ⟨y x, ⟨(hjuc_all x hx0).1.1, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖y x - yStar‖ ≤ (K : ℝ) * ‖x - xStar‖ := h_yx_ball x hx1
          _ ≤ ((K : ℝ) + 1) * δ := mul_le_mul (by linarith [K.coe_nonneg])
              (by simpa [dist_eq_norm] using hx.2) (norm_nonneg _) (by positivity)
      · linarith [hgrow_up x hx2, mul_nonneg hc_up.le (sq_nonneg ‖x - xStar‖)]

end Papers.arxiv_2111_05680

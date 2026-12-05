module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, "Quantum confinement in
   $\alpha$-Grushin planes", arXiv:2101.04412 (v1), https://arxiv.org/abs/2101.04412. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04412.GrushinSliceFourier

import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Inclusion $A_\alpha \le B_\alpha$ and Formal Symmetry

This module proves that the unitary gauge and partial Fourier transform intertwine the minimal
Laplace–Beltrami operator $\Delta_\alpha$ with the 1D fiber Sturm–Liouville operators
$A_\alpha(\xi)$, establishing $A_\alpha \le B_\alpha$ (part of Theorem 1(1))
and hence the formal symmetry and closability of $A_\alpha$, $\Delta_\alpha$, and
`grushinLaplaceBeltramiHalfPlaneOp`.

## Main results

* `Papers.«arxiv-2101.04412».grushinSchrodingerOp_apply_ambientToLp` and
  `Papers.«arxiv-2101.04412».grushinSchrodingerOp_apply_ambientToLp_slice`: explicit action of
  $A_\alpha$ on $\mathcal{F}_2 C_c^\infty(\mathbb{R}^+ \times \mathbb{R})$ as fiberwise action by
  $A_\alpha(\xi)$.
* `Papers.«arxiv-2101.04412».grushinSchrodingerOp_le_grushinDirectIntegralOp`: $A_\alpha \le
  B_\alpha$, and consequently $\overline{A_\alpha} \le B_\alpha$.
* `Papers.«arxiv-2101.04412».isFormalAdjoint_grushinSchrodingerOp` and
  `Papers.«arxiv-2101.04412».isFormalAdjoint_grushinLaplaceBeltramiOp`: $A_\alpha$ and
  $\Delta_\alpha$ are formally self-adjoint (symmetric) and closable.
-/

public section

open Complex MeasureTheory Set
open scoped ContDiff Distributions ENNReal InnerProductSpace LineDeriv LinearPMap Topology

noncomputable section

namespace Papers.arxiv_2101_04412

private lemma grushinGauge_laplace_real (α : ℝ) {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hFG : ∀ s t : ℝ, 0 < s → F (s, t) = s ^ (α / 2) * G (s, t))
    {x : ℝ} (hx : 0 < x) (y : ℝ) :
    x ^ (-α / 2) * grushinLaplaceBeltramiExpr α (fun s t ↦ F (s, t)) x y =
      deriv (deriv (fun s ↦ G (s, y))) x + grushinFiberPotential α 0 x * G (x, y) +
        x ^ (2 * α) * deriv (deriv (fun t ↦ G (x, t))) y := by
  have hF_diff : ∀ s > 0, DifferentiableAt ℝ (fun r ↦ F (r, y)) s := fun s _ ↦
    ((hF.differentiable (by norm_num)).differentiableAt).comp s
      (differentiableAt_id.prodMk (differentiableAt_const y))
  have hF_diff2 : ∀ s > 0, DifferentiableAt ℝ (deriv (fun r ↦ F (r, y))) s := by
    intro s _
    have hfd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ F p ((1, 0) : ℝ × ℝ)) (s, y) :=
      ((hF.contDiffAt.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
    have hd : DifferentiableAt ℝ (fun r ↦ fderiv ℝ F (r, y) ((1, 0) : ℝ × ℝ)) s :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ fderiv ℝ F p ((1, 0) : ℝ × ℝ)) s
        (hfd.differentiableAt one_ne_zero)
        (differentiableAt_id.prodMk (differentiableAt_const y))
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    have h1 : HasFDerivAt (fun t : ℝ ↦ (t, y)) (ContinuousLinearMap.inl ℝ ℝ ℝ) r :=
      (hasFDerivAt_id r).prodMk (hasFDerivAt_const y r)
    exact (((hF.differentiable (by norm_num)).differentiableAt).hasFDerivAt.comp r
      h1).hasDerivAt.deriv
  have hint := grushinFiberDiffExpr_grushinGaugeMap α 0 hF_diff hF_diff2 hx
  have hev_gauge : grushinGaugeMap α (fun r ↦ F (r, y)) =ᶠ[𝓝 x] fun r ↦ G (r, y) := by
    filter_upwards [lt_mem_nhds hx] with s hs
    rw [grushinGaugeMap_apply, hFG s y hs, ← mul_assoc, ← Real.rpow_add hs,
      show -α / 2 + α / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hev_deriv : deriv (grushinGaugeMap α (fun r ↦ F (r, y))) =ᶠ[𝓝 x]
      deriv (fun r ↦ G (r, y)) := by
    filter_upwards [lt_mem_nhds hx] with s hs
    have hev_s : grushinGaugeMap α (fun r ↦ F (r, y)) =ᶠ[𝓝 s] fun r ↦ G (r, y) := by
      filter_upwards [lt_mem_nhds hs] with r hr
      rw [grushinGaugeMap_apply, hFG r y hr, ← mul_assoc, ← Real.rpow_add hr,
        show -α / 2 + α / 2 = 0 by ring, Real.rpow_zero, one_mul]
    exact hev_s.deriv_eq
  have hfiber_eq : grushinFiberDiffExpr α 0 (grushinGaugeMap α (fun r ↦ F (r, y))) x =
      deriv (deriv (fun s ↦ G (s, y))) x + grushinFiberPotential α 0 x * G (x, y) := by
    rw [grushinFiberDiffExpr_def, hev_deriv.deriv_eq, hev_gauge.self_of_nhds]
  have hred_eq : grushinReducedDiffExpr α 0 (fun r ↦ F (r, y)) x =
      deriv (deriv (fun s ↦ F (s, y))) x - (α / x) * deriv (fun s ↦ F (s, y)) x := by
    rw [grushinReducedDiffExpr_def]
    ring
  have hy_eq : deriv (deriv (fun t ↦ F (x, t))) y =
      x ^ (α / 2) * deriv (deriv (fun t ↦ G (x, t))) y := by
    have hfun : (fun t : ℝ ↦ F (x, t)) = fun t : ℝ ↦ x ^ (α / 2) * G (x, t) :=
      funext fun t ↦ hFG x t hx
    have hG_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun r ↦ G (x, r)) t := fun t ↦
      ((hG.differentiable (by norm_num)).differentiableAt).comp t
        ((differentiableAt_const x).prodMk differentiableAt_id)
    have hG_diff2 : DifferentiableAt ℝ (deriv (fun r ↦ G (x, r))) y := by
      have hfd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ G p ((0, 1) : ℝ × ℝ)) (x, y) :=
        ((hG.contDiffAt.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
      have hd : DifferentiableAt ℝ (fun t ↦ fderiv ℝ G (x, t) ((0, 1) : ℝ × ℝ)) y :=
        DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ fderiv ℝ G p ((0, 1) : ℝ × ℝ)) y
          (hfd.differentiableAt one_ne_zero)
          ((differentiableAt_const x).prodMk differentiableAt_id)
      refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      have h1 : HasFDerivAt (fun r : ℝ ↦ (x, r)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
        (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
      exact (((hG.differentiable (by norm_num)).differentiableAt).hasFDerivAt.comp t
        h1).hasDerivAt.deriv
    have hder1 : deriv (fun t : ℝ ↦ x ^ (α / 2) * G (x, t)) =
        fun t : ℝ ↦ x ^ (α / 2) * deriv (fun r ↦ G (x, r)) t :=
      funext fun t ↦ deriv_const_mul _ (hG_diff t)
    rw [hfun, hder1, deriv_const_mul _ hG_diff2]
  rw [grushinLaplaceBeltramiExpr_def, mul_sub, mul_add, add_sub_right_comm,
    show x ^ (-α / 2) * deriv (deriv (fun s ↦ F (s, y))) x -
        x ^ (-α / 2) * ((α / x) * deriv (fun s ↦ F (s, y)) x) =
      x ^ (-α / 2) * grushinReducedDiffExpr α 0 (fun r ↦ F (r, y)) x by rw [hred_eq]; ring,
    ← hint, hfiber_eq, hy_eq]
  have hpow :
      x ^ (-α / 2) * (x ^ (2 * α) * (x ^ (α / 2) * deriv (deriv (fun t ↦ G (x, t))) y)) =
        x ^ (2 * α) * deriv (deriv (fun t ↦ G (x, t))) y := by
    rw [mul_left_comm (x ^ (-α / 2)) (x ^ (2 * α)), ← mul_assoc (x ^ (-α / 2)),
      ← Real.rpow_add hx, show -α / 2 + α / 2 = 0 by ring, Real.rpow_zero, one_mul]
  linarith [hpow]

private lemma grushinGaugeTestFun_laplace_gaugeTestFun (α : ℝ) (ψ : 𝓓(grushinPlaneOpen, ℂ))
    {x : ℝ} (hx : 0 < x) (y : ℝ) :
    grushinGaugeTestFun (-α) (grushinLaplaceTestFun α (grushinGaugeTestFun α ψ)) (x, y) =
      deriv (deriv (fun s ↦ ψ (s, y))) x +
        ((grushinFiberPotential α 0 x : ℝ) : ℂ) * ψ (x, y) +
        ((x ^ (2 * α) : ℝ) : ℂ) * deriv (deriv (fun t ↦ ψ (x, t))) y := by
  let φ : 𝓓(grushinPlaneOpen, ℂ) := grushinGaugeTestFun α ψ
  have hφ_cd : ContDiff ℝ 2 (φ : ℝ × ℝ → ℂ) := φ.contDiff.of_le (by simp)
  have hψ_cd : ContDiff ℝ 2 (ψ : ℝ × ℝ → ℂ) := ψ.contDiff.of_le (by simp)
  have hF_re : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (φ p).re) := Complex.reCLM.contDiff.comp hφ_cd
  have hG_re : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (ψ p).re) := Complex.reCLM.contDiff.comp hψ_cd
  have hF_im : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (φ p).im) := Complex.imCLM.contDiff.comp hφ_cd
  have hG_im : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (ψ p).im) := Complex.imCLM.contDiff.comp hψ_cd
  have hre_id : ∀ s t : ℝ, 0 < s → (φ (s, t)).re = s ^ (α / 2) * (ψ (s, t)).re := by
    intro s t _
    change ((grushinGaugeTestFun α ψ (s, t))).re = _
    rw [grushinGaugeTestFun_apply]
    simp
  have him_id : ∀ s t : ℝ, 0 < s → (φ (s, t)).im = s ^ (α / 2) * (ψ (s, t)).im := by
    intro s t _
    change ((grushinGaugeTestFun α ψ (s, t))).im = _
    rw [grushinGaugeTestFun_apply]
    simp
  have hre := grushinGauge_laplace_real α hF_re hG_re hre_id hx y
  have him := grushinGauge_laplace_real α hF_im hG_im him_id hx y
  have hψ_diff_x : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ (fun r ↦ ψ (r, y)) s :=
    Filter.Eventually.of_forall fun s ↦
      ((hψ_cd.differentiable (by norm_num)).differentiableAt).comp s
        (differentiableAt_id.prodMk (differentiableAt_const y))
  have hψ_diff_y : ∀ᶠ t in 𝓝 y, DifferentiableAt ℝ (fun r ↦ ψ (x, r)) t :=
    Filter.Eventually.of_forall fun t ↦
      ((hψ_cd.differentiable (by norm_num)).differentiableAt).comp t
        ((differentiableAt_const x).prodMk differentiableAt_id)
  have hψ_diff1_x : DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ ψ (r, y)) s) x := by
    have hfd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ ψ p ((1, 0) : ℝ × ℝ)) (x, y) :=
      ((hψ_cd.contDiffAt.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
    have hd : DifferentiableAt ℝ (fun s ↦ fderiv ℝ ψ (s, y) ((1, 0) : ℝ × ℝ)) x :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ fderiv ℝ ψ p ((1, 0) : ℝ × ℝ)) x
        (hfd.differentiableAt one_ne_zero)
        (differentiableAt_id.prodMk (differentiableAt_const y))
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    have h1 : HasFDerivAt (fun r : ℝ ↦ (r, y)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
      (hasFDerivAt_id s).prodMk (hasFDerivAt_const y s)
    exact (((hψ_cd.differentiable (by norm_num)).differentiableAt).hasFDerivAt.comp s
      h1).hasDerivAt.deriv
  have hψ_diff1_y : DifferentiableAt ℝ (fun t ↦ deriv (fun r ↦ ψ (x, r)) t) y := by
    have hfd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ ψ p ((0, 1) : ℝ × ℝ)) (x, y) :=
      ((hψ_cd.contDiffAt.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
    have hd : DifferentiableAt ℝ (fun t ↦ fderiv ℝ ψ (x, t) ((0, 1) : ℝ × ℝ)) y :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ fderiv ℝ ψ p ((0, 1) : ℝ × ℝ)) y
        (hfd.differentiableAt one_ne_zero)
        ((differentiableAt_const x).prodMk differentiableAt_id)
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    have h1 : HasFDerivAt (fun r : ℝ ↦ (x, r)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
      (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
    exact (((hψ_cd.differentiable (by norm_num)).differentiableAt).hasFDerivAt.comp t
      h1).hasDerivAt.deriv
  have hev_re_x : (fun s ↦ deriv (fun r ↦ (ψ (r, y)).re) s) =ᶠ[𝓝 x]
      fun s ↦ (deriv (fun r ↦ ψ (r, y)) s).re :=
    hψ_diff_x.mono fun s hs ↦ deriv_comp_re_prod_fst hs
  have hev_im_x : (fun s ↦ deriv (fun r ↦ (ψ (r, y)).im) s) =ᶠ[𝓝 x]
      fun s ↦ (deriv (fun r ↦ ψ (r, y)) s).im :=
    hψ_diff_x.mono fun s hs ↦ deriv_comp_im_prod_fst hs
  have hev_re_y : (fun t ↦ deriv (fun r ↦ (ψ (x, r)).re) t) =ᶠ[𝓝 y]
      fun t ↦ (deriv (fun r ↦ ψ (x, r)) t).re :=
    hψ_diff_y.mono fun t ht ↦ deriv_comp_re_prod_snd ht
  have hev_im_y : (fun t ↦ deriv (fun r ↦ (ψ (x, r)).im) t) =ᶠ[𝓝 y]
      fun t ↦ (deriv (fun r ↦ ψ (x, r)) t).im :=
    hψ_diff_y.mono fun t ht ↦ deriv_comp_im_prod_snd ht
  have hxx_re : deriv (deriv (fun s ↦ (ψ (s, y)).re)) x =
      (deriv (deriv (fun s ↦ ψ (s, y))) x).re := by
    rw [hev_re_x.deriv_eq]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hψ_diff1_x.hasDerivAt).deriv
  have hxx_im : deriv (deriv (fun s ↦ (ψ (s, y)).im)) x =
      (deriv (deriv (fun s ↦ ψ (s, y))) x).im := by
    rw [hev_im_x.deriv_eq]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hψ_diff1_x.hasDerivAt).deriv
  have hyy_re : deriv (deriv (fun t ↦ (ψ (x, t)).re)) y =
      (deriv (deriv (fun t ↦ ψ (x, t))) y).re := by
    rw [hev_re_y.deriv_eq]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hψ_diff1_y.hasDerivAt).deriv
  have hyy_im : deriv (deriv (fun t ↦ (ψ (x, t)).im)) y =
      (deriv (deriv (fun t ↦ ψ (x, t))) y).im := by
    rw [hev_im_y.deriv_eq]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hψ_diff1_y.hasDerivAt).deriv
  rw [grushinGaugeTestFun_apply, grushinLaplaceTestFun_apply,
    grushinLaplaceBeltramiComplexExpr_eq_re_add_I_im α hφ_cd.contDiffAt]
  change ((x ^ (-α / 2) : ℝ) : ℂ) *
      ((grushinLaplaceBeltramiExpr α (fun s t ↦ (φ (s, t)).re) x y : ℂ) +
        Complex.I * (grushinLaplaceBeltramiExpr α (fun s t ↦ (φ (s, t)).im) x y : ℂ)) = _
  rw [mul_add, ← mul_assoc, mul_comm ((x ^ (-α / 2) : ℝ) : ℂ) Complex.I, mul_assoc]
  norm_cast
  rw [hre, him, hxx_re, hxx_im, hyy_re, hyy_im]
  apply Complex.ext <;> simp <;> ring

private lemma sliceFourierTest_laplace_gauge (α : ℝ) (ψ : 𝓓(grushinPlaneOpen, ℂ))
    (ξ : ℝ) {x : ℝ} (hx : 0 < x) :
    sliceFourierTest
        (grushinGaugeTestFun (-α) (grushinLaplaceTestFun α (grushinGaugeTestFun α ψ))) ξ x =
      deriv (deriv (sliceFourierTest ψ ξ : ℝ → ℂ)) x +
        ((grushinFiberPotential α ξ x : ℝ) : ℂ) * sliceFourierTest ψ ξ x := by
  rw [sliceFourierTest_apply]
  have hfn : (fun y : ℝ ↦
      grushinGaugeTestFun (-α) (grushinLaplaceTestFun α (grushinGaugeTestFun α ψ)) (x, y)) =
      fun y : ℝ ↦ deriv (deriv (fun s ↦ ψ (s, y))) x +
        ((grushinFiberPotential α 0 x : ℝ) : ℂ) * ψ (x, y) +
        ((x ^ (2 * α) : ℝ) : ℂ) * deriv (deriv (fun t ↦ ψ (x, t))) y :=
    funext fun y ↦ grushinGaugeTestFun_laplace_gaugeTestFun α ψ hx y
  let f1 : ℝ → ℂ := fun y ↦ deriv (deriv (fun s ↦ ψ (s, y))) x
  let f2 : ℝ → ℂ := fun y ↦ ((grushinFiberPotential α 0 x : ℝ) : ℂ) * ψ (x, y)
  let f3 : ℝ → ℂ := fun y ↦ ((x ^ (2 * α) : ℝ) : ℂ) * deriv (deriv (fun t ↦ ψ (x, t))) y
  have hf1_eq : f1 =
      fun y : ℝ ↦ ∂_{((1, 0) : ℝ × ℝ)} (∂_{((1, 0) : ℝ × ℝ)} ψ) (x, y) :=
    funext fun y ↦ (lineDeriv_fst_twice_eq_deriv ψ (x, y)).symm
  have hf1_int : Integrable (fun y : ℝ ↦ Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * f1 y)
      (volume : Measure ℝ) := by
    rw [hf1_eq]
    have hc : Continuous (fun y : ℝ ↦ Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) *
        ∂_{((1, 0) : ℝ × ℝ)} (∂_{((1, 0) : ℝ × ℝ)} ψ) (x, y)) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg.mul
          continuous_const)).mul
        ((∂_{((1, 0) : ℝ × ℝ)} (∂_{((1, 0) : ℝ × ℝ)} ψ)).continuous.comp
          (continuous_const.prodMk continuous_id))
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (ψ.hasCompactSupport.image continuous_snd) fun y hy ↦ ?_
    by_contra hy_not
    apply hy
    have hnot : (x, y) ∉ tsupport (ψ : ℝ × ℝ → ℂ) := fun h ↦ hy_not ⟨(x, y), h, rfl⟩
    have hnot1 : (x, y) ∉
        tsupport ((∂_{((1, 0) : ℝ × ℝ)} (∂_{((1, 0) : ℝ × ℝ)} ψ) :
          𝓓(grushinPlaneOpen, ℂ)) : ℝ × ℝ → ℂ) :=
      fun h ↦ hnot (TestFunction.tsupport_lineDerivOp_subset ψ ((1, 0) : ℝ × ℝ)
        (TestFunction.tsupport_lineDerivOp_subset (∂_{((1, 0) : ℝ × ℝ)} ψ) ((1, 0) : ℝ × ℝ) h))
    simp only [image_eq_zero_of_notMem_tsupport hnot1, mul_zero]
  have hf2_int : Integrable (fun y : ℝ ↦ Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * f2 y)
      (volume : Measure ℝ) := by
    have hc : Continuous (fun y : ℝ ↦ Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * f2 y) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg.mul
          continuous_const)).mul
        (continuous_const.mul (ψ.continuous.comp (continuous_const.prodMk continuous_id)))
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (ψ.hasCompactSupport.image continuous_snd) fun y hy ↦ ?_
    by_contra hy_not
    apply hy
    have hnot : (x, y) ∉ tsupport (ψ : ℝ × ℝ → ℂ) := fun h ↦ hy_not ⟨(x, y), h, rfl⟩
    simp only [f2, image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  have hf3_int : Integrable (fun y : ℝ ↦ Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * f3 y)
      (volume : Measure ℝ) := by
    have hf3_eq : ∀ y : ℝ, deriv (deriv (fun t ↦ ψ (x, t))) y =
        ∂_{((0, 1) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} ψ) (x, y) := fun y ↦
      (lineDeriv_snd_twice_eq_deriv ψ (x, y)).symm
    have hc : Continuous (fun y : ℝ ↦ Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * f3 y) := by
      simp only [f3, hf3_eq]
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg.mul
          continuous_const)).mul
        (continuous_const.mul ((∂_{((0, 1) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} ψ)).continuous.comp
          (continuous_const.prodMk continuous_id)))
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (ψ.hasCompactSupport.image continuous_snd) fun y hy ↦ ?_
    by_contra hy_not
    apply hy
    have hnot : (x, y) ∉ tsupport (ψ : ℝ × ℝ → ℂ) := fun h ↦ hy_not ⟨(x, y), h, rfl⟩
    have hnot1 : (x, y) ∉
        tsupport ((∂_{((0, 1) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} ψ) :
          𝓓(grushinPlaneOpen, ℂ)) : ℝ × ℝ → ℂ) :=
      fun h ↦ hnot (TestFunction.tsupport_lineDerivOp_subset ψ ((0, 1) : ℝ × ℝ)
        (TestFunction.tsupport_lineDerivOp_subset (∂_{((0, 1) : ℝ × ℝ)} ψ) ((0, 1) : ℝ × ℝ) h))
    simp only [f3, hf3_eq, image_eq_zero_of_notMem_tsupport hnot1, mul_zero]
  have hadd : bochnerFourier (fun y : ℝ ↦ f1 y + f2 y + f3 y) ξ =
      bochnerFourier f1 ξ + bochnerFourier f2 ξ + bochnerFourier f3 ξ := by
    rw [bochnerFourier_def, bochnerFourier_def, bochnerFourier_def, bochnerFourier_def]
    simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial,
      Complex.real_smul, smul_eq_mul]
    have hmul : (fun y : ℝ ↦ Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * (f1 y + f2 y + f3 y)) =
        fun y : ℝ ↦
          (Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * f1 y +
            Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * f2 y) +
          Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * f3 y := by
      ext y; ring
    have h12_int : Integrable (fun y : ℝ ↦
        Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * f1 y +
          Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * f2 y) (volume : Measure ℝ) :=
      hf1_int.add hf2_int
    rw [hmul, integral_add h12_int hf3_int, integral_add hf1_int hf2_int]
    ring
  have hc2 : bochnerFourier f2 ξ =
      ((grushinFiberPotential α 0 x : ℝ) : ℂ) * bochnerFourier (fun y ↦ ψ (x, y)) ξ := by
    rw [bochnerFourier_def, bochnerFourier_def]
    simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial,
      Complex.real_smul, smul_eq_mul, f2, mul_left_comm (Complex.exp _), integral_const_mul]
    ring
  have hc3 : bochnerFourier f3 ξ =
      ((x ^ (2 * α) : ℝ) : ℂ) *
        bochnerFourier (fun y ↦ deriv (deriv (fun t ↦ ψ (x, t))) y) ξ := by
    rw [bochnerFourier_def, bochnerFourier_def]
    simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial,
      Complex.real_smul, smul_eq_mul, f3, mul_left_comm (Complex.exp _), integral_const_mul]
    ring
  rw [hfn]
  change bochnerFourier (fun y : ℝ ↦ f1 y + f2 y + f3 y) ξ = _
  rw [hadd, hc2, hc3, ← deriv_deriv_sliceFourierTest_eq ψ ξ x,
    bochnerFourier_secondDeriv_snd ψ ξ x, ← sliceFourierTest_apply ψ ξ x]
  simp only [grushinFiberPotential_def]
  push_cast
  ring

private lemma linearPMap_congr_apply {H : Type*} [AddCommGroup H] [Module ℂ H]
    {A B : H →ₗ.[ℂ] H} (hAB : A = B) {x : H} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst hAB
  rfl

/-- Action of $A_\alpha$ on `grushinPartialFourierEquiv (ambientToLp 2 _ ψ)`. -/
theorem grushinSchrodingerOp_apply_ambientToLp (α : ℝ) (ψ : 𝓓(grushinPlaneOpen, ℂ)) :
    grushinSchrodingerOp α
        ⟨grushinPartialFourierEquiv (TestFunction.ambientToLp 2
            ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) ψ),
          grushinSchrodingerOp_domain_mem α ψ⟩ =
      grushinPartialFourierEquiv (TestFunction.ambientToLp 2
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ))
        (grushinGaugeTestFun (-α) (grushinLaplaceTestFun α (grushinGaugeTestFun α ψ)))) := by
  let φ : 𝓓(grushinPlaneOpen, ℂ) := grushinGaugeTestFun α ψ
  let x₀ : GrushinManifoldL2 α := (grushinManifoldToHalfPlaneL2 α).symm (grushinTestToLp α φ)
  let u : GrushinDirectIntL2 := grushinPartialFourierEquiv (TestFunction.ambientToLp 2
    ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) ψ)
  have hx₀_dom : x₀ ∈ (grushinLaplaceBeltramiOp α).domain := by
    rw [grushinLaplaceBeltramiOp_def]
    exact LinearPMap.map_mem_unitaryConj_domain (grushinManifoldToHalfPlaneL2 α).symm
      (grushinLaplaceBeltramiHalfPlaneOp α)
      ⟨grushinTestToLp α φ, grushinTestToLp_mem_laplaceHalfPlaneDomain α φ⟩
  have hx₀_eq : grushinTotalEquiv α x₀ = u := by
    dsimp only [x₀, u]
    rw [grushinTotalEquiv_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      (grushinManifoldToHalfPlaneL2 α).apply_symm_apply, grushinGaugeEquiv_grushinTestToLp,
      grushinGaugeTestFun_cancel_neg]
  have hu_conj : u ∈
      (LinearPMap.unitaryConj (grushinTotalEquiv α) (grushinLaplaceBeltramiOp α)).domain := by
    rw [← hx₀_eq]
    exact LinearPMap.map_mem_unitaryConj_domain (grushinTotalEquiv α) (grushinLaplaceBeltramiOp α)
      ⟨x₀, hx₀_dom⟩
  have h1 : grushinSchrodingerOp α ⟨u, grushinSchrodingerOp_domain_mem α ψ⟩ =
      LinearPMap.unitaryConj (grushinTotalEquiv α) (grushinLaplaceBeltramiOp α)
        ⟨u, hu_conj⟩ :=
    linearPMap_congr_apply (grushinSchrodingerOp_def α) (grushinSchrodingerOp_domain_mem α ψ)
      hu_conj
  have hsub1 : (⟨u, hu_conj⟩ :
      (LinearPMap.unitaryConj (grushinTotalEquiv α) (grushinLaplaceBeltramiOp α)).domain) =
      ⟨grushinTotalEquiv α x₀, LinearPMap.map_mem_unitaryConj_domain (grushinTotalEquiv α)
        (grushinLaplaceBeltramiOp α) ⟨x₀, hx₀_dom⟩⟩ :=
    Subtype.ext hx₀_eq.symm
  have hx₀_conj : x₀ ∈ (LinearPMap.unitaryConj (grushinManifoldToHalfPlaneL2 α).symm
      (grushinLaplaceBeltramiHalfPlaneOp α)).domain :=
    LinearPMap.map_mem_unitaryConj_domain (grushinManifoldToHalfPlaneL2 α).symm
      (grushinLaplaceBeltramiHalfPlaneOp α)
      ⟨grushinTestToLp α φ, grushinTestToLp_mem_laplaceHalfPlaneDomain α φ⟩
  rw [h1, hsub1, LinearPMap.unitaryConj_apply_map (grushinTotalEquiv α)
      (grushinLaplaceBeltramiOp α) ⟨x₀, hx₀_dom⟩,
    linearPMap_congr_apply (grushinLaplaceBeltramiOp_def α) hx₀_dom hx₀_conj,
    LinearPMap.unitaryConj_apply_map (grushinManifoldToHalfPlaneL2 α).symm
      (grushinLaplaceBeltramiHalfPlaneOp α)
      ⟨grushinTestToLp α φ, grushinTestToLp_mem_laplaceHalfPlaneDomain α φ⟩,
    grushinLaplaceBeltramiHalfPlaneOp_apply,
    grushinTotalEquiv_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    (grushinManifoldToHalfPlaneL2 α).apply_symm_apply, grushinGaugeEquiv_grushinTestToLp]

/-- Slicewise action of $A_\alpha$ as the fiber operator $A_\alpha(\xi)$ acting on
`sliceFourierTest ψ ξ` (`Quantum_confinement.tex:324-338`). -/
theorem grushinSchrodingerOp_apply_ambientToLp_slice (α : ℝ) (ψ : 𝓓(grushinPlaneOpen, ℂ)) :
    ⇑(grushinSchrodingerOp α
        ⟨grushinPartialFourierEquiv (TestFunction.ambientToLp 2
            ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) ψ),
          grushinSchrodingerOp_domain_mem α ψ⟩) =ᵐ[volume]
      fun ξ : ℝ ↦
        grushinFiberOp α ξ
          ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) (sliceFourierTest ψ ξ),
            ambientToLp_mem_grushinFiberOp_domain α ξ (sliceFourierTest ψ ξ)⟩ := by
  let χ := grushinGaugeTestFun (-α) (grushinLaplaceTestFun α (grushinGaugeTestFun α ψ))
  have h1 := grushinPartialFourierEquiv_ambientToLp_slice χ
  rw [grushinSchrodingerOp_apply_ambientToLp]
  filter_upwards [h1] with ξ hξ
  rw [hξ]
  apply Lp.ext
  filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := volume.restrict (Ioi (0 : ℝ)))
      (sliceFourierTest χ ξ),
    grushinFiberOp_apply_ambientToLp_ae α ξ (sliceFourierTest ψ ξ),
    ae_restrict_mem measurableSet_Ioi] with x hx1 hx2 hx_pos
  rw [hx1, hx2, sliceFourierTest_laplace_gauge α ψ ξ hx_pos]

private lemma grushinSchrodingerOp_mem_directIntegral_and_eq (α : ℝ) (u : GrushinDirectIntL2)
    (hu : u ∈ (grushinSchrodingerOp α).domain) :
    ∃ hu_B : u ∈ (grushinDirectIntegralOp α).domain,
      grushinSchrodingerOp α ⟨u, hu⟩ = grushinDirectIntegralOp α ⟨u, hu_B⟩ := by
  classical
  obtain ⟨ψ, rfl⟩ := (mem_grushinSchrodingerOp_domain_iff α u).mp hu
  let w : GrushinDirectIntL2 :=
    grushinPartialFourierEquiv (TestFunction.ambientToLp 2
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) ψ)
  have hw_slice := grushinPartialFourierEquiv_ambientToLp_slice ψ
  have haw_slice := grushinSchrodingerOp_apply_ambientToLp_slice α ψ
  have hdom_ae : ∀ᵐ ξ ∂(volume : Measure ℝ),
      w ξ ∈ (grushinFiberOp α ξ).closure.domain := by
    filter_upwards [hw_slice] with ξ hξ
    rw [hξ]
    exact (grushinFiberOp α ξ).le_closure.1
      (ambientToLp_mem_grushinFiberOp_domain α ξ (sliceFourierTest ψ ξ))
  have hcl_ae : (fun ξ : ℝ ↦
      if h : w ξ ∈ (grushinFiberOp α ξ).closure.domain then
        (grushinFiberOp α ξ).closure ⟨w ξ, h⟩
      else 0) =ᵐ[volume] ⇑(grushinSchrodingerOp α ⟨w, hu⟩) := by
    filter_upwards [hw_slice, haw_slice] with ξ hξ1 hξ2
    have hmem : w ξ ∈ (grushinFiberOp α ξ).closure.domain := by
      rw [hξ1]
      exact (grushinFiberOp α ξ).le_closure.1
        (ambientToLp_mem_grushinFiberOp_domain α ξ (sliceFourierTest ψ ξ))
    simp only [hmem, ↓reduceDIte]
    rw [hξ2]
    have hsub : (⟨w ξ, hmem⟩ : (grushinFiberOp α ξ).closure.domain) =
        ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) (sliceFourierTest ψ ξ),
          (grushinFiberOp α ξ).le_closure.1
            (ambientToLp_mem_grushinFiberOp_domain α ξ (sliceFourierTest ψ ξ))⟩ :=
      Subtype.ext hξ1
    rw [hsub]
    exact ((grushinFiberOp α ξ).le_closure.2 rfl).symm
  have hw_B_fib : w ∈
      (MeasureTheory.fiberedOp (volume : Measure ℝ)
        (fun ξ ↦ (grushinFiberOp α ξ).closure)).domain := by
    rw [mem_fiberedOp_domain_iff]
    exact ⟨hdom_ae, (Lp.memLp (grushinSchrodingerOp α ⟨w, hu⟩)).ae_eq hcl_ae.symm⟩
  have hw_B : w ∈ (grushinDirectIntegralOp α).domain := by
    rw [grushinDirectIntegralOp_def]
    exact hw_B_fib
  refine ⟨hw_B, Lp.ext ?_⟩
  rw [linearPMap_congr_apply (grushinDirectIntegralOp_def α) hw_B hw_B_fib]
  filter_upwards [fiberedOp_apply_ae_mem (volume : Measure ℝ)
      (fun ξ ↦ (grushinFiberOp α ξ).closure) ⟨w, hw_B_fib⟩, hcl_ae] with ξ ⟨hmem, hBξ⟩ hclξ
  rw [hBξ, ← hclξ]
  simp only [hmem, ↓reduceDIte]

/-- Part of Theorem 1(1) (`Quantum_confinement.tex:348`):
$B_\alpha$ extends $A_\alpha$, i.e. $A_\alpha \le B_\alpha$. -/
theorem grushinSchrodingerOp_le_grushinDirectIntegralOp (α : ℝ) :
    grushinSchrodingerOp α ≤ grushinDirectIntegralOp α := by
  refine ⟨fun u hu ↦ (grushinSchrodingerOp_mem_directIntegral_and_eq α u hu).1, ?_⟩
  intro x y hxy
  obtain ⟨hw_B, heq⟩ := grushinSchrodingerOp_mem_directIntegral_and_eq α x.1 x.2
  rw [heq]
  exact congrArg (grushinDirectIntegralOp α) (Subtype.ext hxy)

theorem isFormalAdjoint_grushinSchrodingerOp (α : ℝ) :
    (grushinSchrodingerOp α).IsFormalAdjoint (grushinSchrodingerOp α) :=
  (isFormalAdjoint_grushinDirectIntegralOp α).mono
    (grushinSchrodingerOp_le_grushinDirectIntegralOp α)
    (grushinSchrodingerOp_le_grushinDirectIntegralOp α)

theorem isClosable_grushinSchrodingerOp (α : ℝ) :
    (grushinSchrodingerOp α).IsClosable :=
  (isFormalAdjoint_grushinSchrodingerOp α).isClosable (dense_grushinSchrodingerOp_domain α)

theorem grushinSchrodingerOp_closure_le_grushinDirectIntegralOp (α : ℝ) :
    (grushinSchrodingerOp α).closure ≤ grushinDirectIntegralOp α :=
  (isClosed_grushinDirectIntegralOp α).closure_eq ▸
    (isClosed_grushinDirectIntegralOp α).isClosable.closure_mono
      (grushinSchrodingerOp_le_grushinDirectIntegralOp α)

theorem isFormalAdjoint_grushinLaplaceBeltramiOp (α : ℝ) :
    (grushinLaplaceBeltramiOp α).IsFormalAdjoint (grushinLaplaceBeltramiOp α) := by
  have h := isFormalAdjoint_grushinSchrodingerOp α
  rw [grushinSchrodingerOp_def, LinearPMap.isFormalAdjoint_unitaryConj_iff] at h
  exact h

theorem isClosable_grushinLaplaceBeltramiOp (α : ℝ) :
    (grushinLaplaceBeltramiOp α).IsClosable :=
  (isFormalAdjoint_grushinLaplaceBeltramiOp α).isClosable
    (dense_grushinLaplaceBeltramiOp_domain α)

theorem isFormalAdjoint_grushinLaplaceBeltramiHalfPlaneOp (α : ℝ) :
    (grushinLaplaceBeltramiHalfPlaneOp α).IsFormalAdjoint
      (grushinLaplaceBeltramiHalfPlaneOp α) := by
  have h := isFormalAdjoint_grushinLaplaceBeltramiOp α
  rw [grushinLaplaceBeltramiOp_def, LinearPMap.isFormalAdjoint_unitaryConj_iff] at h
  exact h

theorem isClosable_grushinLaplaceBeltramiHalfPlaneOp (α : ℝ) :
    (grushinLaplaceBeltramiHalfPlaneOp α).IsClosable :=
  (isFormalAdjoint_grushinLaplaceBeltramiHalfPlaneOp α).isClosable
    (dense_grushinLaplaceBeltramiHalfPlaneOp_domain α)

end Papers.arxiv_2101_04412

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

public import Papers.arxiv_2111_05680.KojimaLinearization
public import Papers.arxiv_2111_05680.SufficientOptimality

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Perturbed Derivative Continuity and Lower-Level Persistence Helpers

Formalizes continuity of first- and second-order partial derivatives, the lower-level KKT/cross
block matrices (`kktMatrix`, `crossBlock`), and the Schur-reduced Hessian `schurReducedHessian`,
together with local persistence of `HasLowerJUC`, along continuous primal-dual trajectories of a
`$C^2$` perturbation in Dai and Zhang (2021, `arXiv:2111.05680v1`).

## Main declarations

- `contAt_pert_lower_derivs`, `contAt_pert_upper_derivs`: continuity of gradients, Hessians, and
  mixed cross-Hessians along perturbed continuous trajectories.
- `pert_eventually_hasLowerJUC`: persistence of `HasLowerJUC` along a perturbed KKT trajectory.
- `pert_schurReducedHessian_continuousAt`: continuity of `schurReducedHessian` at `\theta_0`.
-/

public section

open Filter Set Matrix
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_05680

/-! ### 1. Partial Derivative Continuity Along Perturbed Trajectories -/

section PartialDerivativeContinuity

private lemma cross_fderiv_yx_eq_fderiv2_stab {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X × Y → ℝ} {x : X} {y : Y}
    (hF : ContDiffAt ℝ 2 F (x, y)) (dx : X) (dy : Y) :
    fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ F (x', y')) y dy) x dx =
      fderiv ℝ (fderiv ℝ F) (x, y) (dx, 0) (0, dy) := by
  have hev : (fun x' ↦ fderiv ℝ (fun y' ↦ F (x', y')) y dy) =ᶠ[𝓝 x]
      fun x' ↦ fderiv ℝ F (x', y) (0, dy) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      ((hF.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero)] with x' hx'
    have hx'' : DifferentiableAt ℝ F (x', y) := hx'
    rw [TauCeti.fderiv_slice_right hx'', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
  have h0 := (hF.hasFDerivAt_fderiv_apply le_rfl (0, dy)).comp x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
  simpa [ContinuousLinearMap.flip_apply] using
    congr_arg (fun L : StrongDual ℝ X ↦ L dx) (h0.congr_of_eventuallyEq hev).fderiv

/-- Continuity of lower-level partial gradients, Hessians, and mixed cross derivatives along a
continuous curve `(x θ, y θ)` under joint `$C^2$` regularity at `(xStar, yStar, theta0)`. -/
theorem contAt_pert_lower_derivs {n m : ℕ} {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Θ → ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)} {theta0 : Θ}
    (hF : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × Θ ↦
      F p.1 p.2.1 p.2.2) (xStar, yStar, theta0))
    {x : Θ → EuclideanSpace ℝ (Fin n)} {y : Θ → EuclideanSpace ℝ (Fin m)}
    (hx0 : x theta0 = xStar) (hy0 : y theta0 = yStar)
    (hx : ContinuousAt x theta0) (hy : ContinuousAt y theta0) :
    ContinuousAt (fun θ ↦ fderiv ℝ (fun x' ↦ F x' (y θ) θ) (x θ)) theta0 ∧
    ContinuousAt (fun θ ↦ fderiv ℝ (fun y' ↦ F (x θ) y' θ) (y θ)) theta0 ∧
    (∀ i k : Fin n, ContinuousAt
      (fun θ ↦ Optimization.hessianMatrix (fun x' ↦ F x' (y θ) θ) (x θ) i k) theta0) ∧
    (∀ i k : Fin m, ContinuousAt
      (fun θ ↦ Optimization.hessianMatrix (fun y' ↦ F (x θ) y' θ) (y θ) i k) theta0) ∧
    (∀ (i : Fin n) (j : Fin m), ContinuousAt
      (fun θ ↦ fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ F x' y' θ) (y θ)
        (EuclideanSpace.single j 1)) (x θ) (EuclideanSpace.single i 1)) theta0) := by
  let X := EuclideanSpace ℝ (Fin n)
  let Y := EuclideanSpace ℝ (Fin m)
  let G : Θ × (X × Y) → ℝ := fun q ↦ F q.2.1 q.2.2 q.1
  have hG : ContDiffAt ℝ 2 G (theta0, (xStar, yStar)) :=
    ContDiffAt.fun_comp (theta0, (xStar, yStar)) hF
      (by fun_prop : ContDiff ℝ 2 (fun q : Θ × (X × Y) ↦ (q.2.1, q.2.2, q.1))).contDiffAt
  have hG1 : ContDiffAt ℝ 1 (fun q : Θ × (X × Y) ↦ fderiv ℝ (fun p ↦ G (q.1, p)) q.2)
      (theta0, (xStar, yStar)) := hG.fderiv_slice (m := 1) le_rfl
  have hG2 : ContinuousAt
      (fun q : Θ × (X × Y) ↦ fderiv ℝ (fun p ↦ fderiv ℝ (fun r ↦ G (q.1, r)) p) q.2)
      (theta0, (xStar, yStar)) := (hG1.fderiv_slice (m := 0) le_rfl).continuousAt
  let qθ : Θ → Θ × (X × Y) := fun θ ↦ (θ, (x θ, y θ))
  have hqθ_cont : ContinuousAt qθ theta0 := continuousAt_id.prodMk (hx.prodMk hy)
  have hqθ_eq : qθ theta0 = (theta0, (xStar, yStar)) := by simp [qθ, hx0, hy0]
  have hqθ_tend : Tendsto qθ (𝓝 theta0) (𝓝 (theta0, (xStar, yStar))) := by
    simpa [qθ, hx0, hy0] using hqθ_cont.tendsto
  have hG_ev : ∀ᶠ θ in 𝓝 theta0, ContDiffAt ℝ 2 (fun p ↦ G (θ, p)) (x θ, y θ) :=
    (hqθ_tend.eventually (hG.eventually (by simp))).mono fun θ hθ ↦
      ContDiffAt.fun_comp (x θ, y θ) hθ (contDiffAt_const.prodMk contDiffAt_id)
  have hgrad_cont : ContinuousAt (fun θ ↦ fderiv ℝ (fun p ↦ G (θ, p)) (x θ, y θ)) theta0 :=
    hG1.continuousAt.comp_of_eq hqθ_cont hqθ_eq
  have hhess_cont :
      ContinuousAt (fun θ ↦ fderiv ℝ (fderiv ℝ (fun p ↦ G (θ, p))) (x θ, y θ)) theta0 :=
    hG2.comp_of_eq hqθ_cont hqθ_eq
  have hdx : ContinuousAt (fun θ ↦ fderiv ℝ (fun x' ↦ F x' (y θ) θ) (x θ)) theta0 := by
    refine (((ContinuousLinearMap.compL ℝ X (X × Y) ℝ).flip
      (ContinuousLinearMap.inl ℝ X Y)).continuous.continuousAt.comp hgrad_cont).congr ?_
    filter_upwards [hG_ev] with θ hθ
    exact (TauCeti.fderiv_slice_left (hθ.differentiableAt two_ne_zero)).symm
  have hdy : ContinuousAt (fun θ ↦ fderiv ℝ (fun y' ↦ F (x θ) y' θ) (y θ)) theta0 := by
    refine (((ContinuousLinearMap.compL ℝ Y (X × Y) ℝ).flip
      (ContinuousLinearMap.inr ℝ X Y)).continuous.continuousAt.comp hgrad_cont).congr ?_
    filter_upwards [hG_ev] with θ hθ
    exact (TauCeti.fderiv_slice_right (hθ.differentiableAt two_ne_zero)).symm
  have hxx : ∀ i k : Fin n, ContinuousAt
      (fun θ ↦ Optimization.hessianMatrix (fun x' ↦ F x' (y θ) θ) (x θ) i k) theta0 :=
    fun i k ↦ by
      have hc : ContinuousAt (fun θ ↦ fderiv ℝ (fderiv ℝ (fun p ↦ G (θ, p))) (x θ, y θ)
          (EuclideanSpace.single i 1, 0) (EuclideanSpace.single k 1, 0)) theta0 :=
        (hhess_cont.clm_apply continuousAt_const).clm_apply continuousAt_const
      refine hc.congr (hG_ev.mono fun θ hθ ↦ ?_)
      have h2 := TauCeti.fderiv_fderiv_comp_apply (φ := fun x' : X ↦ (x', y θ)) hθ
        (contDiffAt_id.prodMk contDiffAt_const)
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
      have hD : ∀ x' : X, fderiv ℝ (fun z : X ↦ (z, y θ)) x' = ContinuousLinearMap.inl ℝ X Y :=
        fun x' ↦ (hasFDerivAt_prodMk_left x' (y θ)).fderiv
      have hD2 : fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦ (z, y θ)) x') (x θ) = 0 := by
        have hfun : (fun x' ↦ fderiv ℝ (fun z : X ↦ (z, y θ)) x') =
            Function.const X (ContinuousLinearMap.inl ℝ X Y) := funext hD
        rw [hfun, fderiv_const]; rfl
      rw [hD (x θ), hD2, ContinuousLinearMap.inl_apply, zero_apply, zero_apply, map_zero,
        add_zero] at h2
      change fderiv ℝ (fderiv ℝ (fun x' ↦ F x' (y θ) θ)) (x θ)
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) = _ at h2
      dsimp only
      rw [Optimization.hessianMatrix_apply]
      exact h2.symm
  have hyy : ∀ i k : Fin m, ContinuousAt
      (fun θ ↦ Optimization.hessianMatrix (fun y' ↦ F (x θ) y' θ) (y θ) i k) theta0 :=
    fun i k ↦ by
      have hc : ContinuousAt (fun θ ↦ fderiv ℝ (fderiv ℝ (fun p ↦ G (θ, p))) (x θ, y θ)
          (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single k 1)) theta0 :=
        (hhess_cont.clm_apply continuousAt_const).clm_apply continuousAt_const
      refine hc.congr (hG_ev.mono fun θ hθ ↦ ?_)
      have h2 := TauCeti.fderiv_fderiv_slice_right_apply hθ
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
      change fderiv ℝ (fderiv ℝ (fun y' ↦ F (x θ) y' θ)) (y θ)
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) = _ at h2
      dsimp only
      rw [Optimization.hessianMatrix_apply]
      exact h2.symm
  have hxy : ∀ (i : Fin n) (j : Fin m), ContinuousAt
      (fun θ ↦ fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ F x' y' θ) (y θ)
        (EuclideanSpace.single j 1)) (x θ) (EuclideanSpace.single i 1)) theta0 :=
    fun i j ↦ by
      have hc : ContinuousAt (fun θ ↦ fderiv ℝ (fderiv ℝ (fun p ↦ G (θ, p))) (x θ, y θ)
          (EuclideanSpace.single i 1, 0) (0, EuclideanSpace.single j 1)) theta0 :=
        (hhess_cont.clm_apply continuousAt_const).clm_apply continuousAt_const
      refine hc.congr (hG_ev.mono fun θ hθ ↦ ?_)
      exact (cross_fderiv_yx_eq_fderiv2_stab hθ
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).symm
  exact ⟨hdx, hdy, hxx, hyy, hxy⟩

/-- Continuity of upper-level gradients and Hessians along a continuous curve `x θ` under joint
`$C^2$` regularity at `(xStar, theta0)`. -/
theorem contAt_pert_upper_derivs {n : ℕ} {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (U : EuclideanSpace ℝ (Fin n) → Θ → ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)} {theta0 : Θ}
    (hU : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × Θ ↦ U p.1 p.2) (xStar, theta0))
    {x : Θ → EuclideanSpace ℝ (Fin n)} (hx0 : x theta0 = xStar) (hx : ContinuousAt x theta0) :
    ContinuousAt (fun θ ↦ fderiv ℝ (fun x' ↦ U x' θ) (x θ)) theta0 ∧
    (∀ i k : Fin n, ContinuousAt
      (fun θ ↦ Optimization.hessianMatrix (fun x' ↦ U x' θ) (x θ) i k) theta0) := by
  let X := EuclideanSpace ℝ (Fin n)
  let G : Θ × X → ℝ := fun q ↦ U q.2 q.1
  have hG : ContDiffAt ℝ 2 G (theta0, xStar) :=
    ContDiffAt.fun_comp (theta0, xStar) hU
      (by fun_prop : ContDiff ℝ 2 (fun q : Θ × X ↦ (q.2, q.1))).contDiffAt
  have hG1 : ContDiffAt ℝ 1 (fun q : Θ × X ↦ fderiv ℝ (fun x' ↦ G (q.1, x')) q.2)
      (theta0, xStar) := hG.fderiv_slice (m := 1) le_rfl
  have hG2 : ContinuousAt
      (fun q : Θ × X ↦ fderiv ℝ (fun p ↦ fderiv ℝ (fun x' ↦ G (q.1, x')) p) q.2)
      (theta0, xStar) := (hG1.fderiv_slice (m := 0) le_rfl).continuousAt
  let qθ : Θ → Θ × X := fun θ ↦ (θ, x θ)
  have hqθ_cont : ContinuousAt qθ theta0 := continuousAt_id.prodMk hx
  have hqθ_eq : qθ theta0 = (theta0, xStar) := by simp [qθ, hx0]
  refine ⟨hG1.continuousAt.comp_of_eq hqθ_cont hqθ_eq, fun i k ↦ ?_⟩
  let hc := ((hG2.comp_of_eq hqθ_cont hqθ_eq).clm_apply
    (continuousAt_const : ContinuousAt (fun _ : Θ ↦ (EuclideanSpace.single i 1 : X)) theta0)
    ).clm_apply
    (continuousAt_const : ContinuousAt (fun _ : Θ ↦ (EuclideanSpace.single k 1 : X)) theta0)
  refine hc.congr (Eventually.of_forall fun θ ↦ ?_)
  dsimp only [Function.comp_apply, qθ, G]
  rw [Optimization.hessianMatrix_apply]

end PartialDerivativeContinuity

/-! ### 2. Lower JUC Persistence and Schur-Reduced Hessian Continuity -/

section LowerJUCAndSchur

private lemma pert_lowerHessY_cont {n m : ℕ} {ιH ιG ιh ιg : Type*} {Θ : Type*}
    [Fintype ιh] [Fintype ιg] [TopologicalSpace Θ]
    (Ppert : Θ → ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
      ιH ιG ιh ιg)
    {μStar : ιh → ℝ} {lamStar : ιg → ℝ} {theta0 : Θ}
    {x : Θ → EuclideanSpace ℝ (Fin n)} {y : Θ → EuclideanSpace ℝ (Fin m)}
    {μ : Θ → ιh → ℝ} {lam : Θ → ιg → ℝ}
    (hμ0 : μ theta0 = μStar) (hlam0 : lam theta0 = lamStar)
    (hμ_cont : ContinuousAt μ theta0) (hlam_cont : ContinuousAt lam theta0)
    (hcd_pert : ∀ᶠ θ in 𝓝 theta0,
      ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        (Ppert θ).obj p.1 p.2) (x θ, y θ) ∧
      (∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) ↦ (Ppert θ).lowerEq i p.1 p.2) (x θ, y θ)) ∧
      (∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) ↦ (Ppert θ).lowerIneq j p.1 p.2) (x θ, y θ)))
    (hobj_mat : ∀ i k : Fin m, ContinuousAt
      (fun θ ↦ Optimization.hessianMatrix (fun y' ↦ (Ppert θ).obj (x θ) y') (y θ) i k) theta0)
    (hlowEq_mat : ∀ r : ιh, ∀ i k : Fin m, ContinuousAt
      (fun θ ↦ Optimization.hessianMatrix
        (fun y' ↦ (Ppert θ).lowerEq r (x θ) y') (y θ) i k) theta0)
    (hlowIneq_mat : ∀ s : ιg, ∀ i k : Fin m, ContinuousAt
      (fun θ ↦ Optimization.hessianMatrix
        (fun y' ↦ (Ppert θ).lowerIneq s (x θ) y') (y θ) i k) theta0) :
    ContinuousAt (fun θ ↦ fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦
      (Ppert θ).lagrangian (x θ) z (μ θ) (lam θ)) y') (y θ)) theta0 := by
  have hev : ∀ᶠ θ in 𝓝 theta0,
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ (Ppert θ).lagrangian (x θ) z (μ θ) (lam θ)) y')
        (y θ) =
      fderiv ℝ (fun y' ↦ fderiv ℝ ((Ppert θ).obj (x θ)) y') (y θ) +
        (∑ i : ιh, μ θ i • fderiv ℝ (fun y' ↦ fderiv ℝ ((Ppert θ).lowerEq i (x θ)) y') (y θ)) -
        (∑ j : ιg, lam θ j • fderiv ℝ (fun y' ↦ fderiv ℝ ((Ppert θ).lowerIneq j (x θ)) y')
          (y θ)) :=
    hcd_pert.mono fun θ hcd ↦ fderiv2_y_lagrangian (Ppert θ) (x θ) (y θ) (μ θ) (lam θ)
      hcd.1 hcd.2.1 hcd.2.2
  have h_op : ∀ (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ),
      (∀ i k : Fin m, ContinuousAt
        (fun θ ↦ Optimization.hessianMatrix (F θ) (y θ) i k) theta0) →
      ContinuousAt (fun θ ↦ fderiv ℝ (fun y' ↦ fderiv ℝ (F θ) y') (y θ)) theta0 := by
    intro F hF_mat
    have hvec : ContinuousAt (fun θ ↦ ∑ i : Fin m, ∑ k : Fin m,
        Optimization.hessianMatrix (F θ) (y θ) i k •
          (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) k)) theta0 :=
      tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun k _ ↦
        (hF_mat i k).tendsto.smul tendsto_const_nhds
    refine hvec.congr (Eventually.of_forall fun θ ↦ ?_)
    ext v w
    have hv := (sum_ofLp_smul_single v).symm
    have hw := (sum_ofLp_smul_single w).symm
    calc (∑ i : Fin m, ∑ k : Fin m,
          Optimization.hessianMatrix (F θ) (y θ) i k •
            (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) k)) v w
        = ∑ i : Fin m, ∑ k : Fin m,
            fderiv ℝ (fun y' ↦ fderiv ℝ (F θ) y') (y θ)
              (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) * (v i * w k) := by
          simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
            ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_eq_mul,
            Optimization.hessianMatrix_apply]
      _ = fderiv ℝ (fun y' ↦ fderiv ℝ (F θ) y') (y θ) v w := by
          conv_rhs => rw [hv, map_sum, FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_apply, smul_eq_mul]
          conv_rhs => rw [hw, map_sum]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, smul_eq_mul]; ring
  have hobj_op := h_op (fun θ ↦ (Ppert θ).obj (x θ)) hobj_mat
  have heq_op : ∀ i : ιh, ContinuousAt
      (fun θ ↦ fderiv ℝ (fun y' ↦ fderiv ℝ ((Ppert θ).lowerEq i (x θ)) y') (y θ)) theta0 :=
    fun i ↦ h_op (fun θ ↦ (Ppert θ).lowerEq i (x θ)) (hlowEq_mat i)
  have hineq_op : ∀ j : ιg, ContinuousAt
      (fun θ ↦ fderiv ℝ (fun y' ↦ fderiv ℝ ((Ppert θ).lowerIneq j (x θ)) y') (y θ)) theta0 :=
    fun j ↦ h_op (fun θ ↦ (Ppert θ).lowerIneq j (x θ)) (hlowIneq_mat j)
  have hμ_ev : ∀ i : ιh, ContinuousAt (fun θ ↦ μ θ i) theta0 :=
    fun i ↦ (continuousAt_apply i μStar).comp_of_eq hμ_cont hμ0
  have hlam_ev : ∀ j : ιg, ContinuousAt (fun θ ↦ lam θ j) theta0 :=
    fun j ↦ (continuousAt_apply j lamStar).comp_of_eq hlam_cont hlam0
  have hsum_eq : ContinuousAt (fun θ ↦ ∑ i : ιh, μ θ i •
      fderiv ℝ (fun y' ↦ fderiv ℝ ((Ppert θ).lowerEq i (x θ)) y') (y θ)) theta0 :=
    tendsto_finsetSum Finset.univ fun i _ ↦ (hμ_ev i).tendsto.smul (heq_op i).tendsto
  have hsum_ineq : ContinuousAt (fun θ ↦ ∑ j : ιg, lam θ j •
      fderiv ℝ (fun y' ↦ fderiv ℝ ((Ppert θ).lowerIneq j (x θ)) y') (y θ)) theta0 :=
    tendsto_finsetSum Finset.univ fun j _ ↦ (hlam_ev j).tendsto.smul (hineq_op j).tendsto
  refine ContinuousAt.congr ?_ (EventuallyEq.symm hev)
  exact (hobj_op.fun_add hsum_eq).fun_sub hsum_ineq

/-- Local persistence of `HasLowerJUC` along a continuous KKT/LICQ/strict-complementarity curve
near `theta0`. -/
theorem pert_eventually_hasLowerJUC {n m : ℕ} {ιH ιG ιh ιg : Type*} {Θ : Type*}
    [Fintype ιh] [Fintype ιg] [NormedAddCommGroup Θ]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (Ppert : Θ → ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
      ιH ιG ιh ιg)
    {xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)}
    {μStar : ιh → ℝ} {lamStar : ιg → ℝ} {theta0 : Θ}
    {x : Θ → EuclideanSpace ℝ (Fin n)} {y : Θ → EuclideanSpace ℝ (Fin m)}
    {μ : Θ → ιh → ℝ} {lam : Θ → ιg → ℝ}
    (hP0 : Ppert theta0 = P)
    (hx0 : x theta0 = xStar) (hy0 : y theta0 = yStar)
    (hμ0 : μ theta0 = μStar) (hlam0 : lam theta0 = lamStar)
    (hμ_cont : ContinuousAt μ theta0) (hlam_cont : ContinuousAt lam theta0)
    (hjuc : P.HasLowerJUC xStar yStar μStar lamStar)
    (hact_low : ∀ᶠ θ in 𝓝 theta0,
      (Ppert θ).HasLowerKKT (x θ) (y θ) (μ θ) (lam θ) ∧
      (Ppert θ).HasLowerLICQ (x θ) (y θ) ∧
      (Ppert θ).HasLowerStrictCompl (x θ) (y θ) (lam θ) ∧
      (Ppert θ).lowerActive (x θ) (y θ) = P.lowerActive xStar yStar)
    (hcd_pert : ∀ᶠ θ in 𝓝 theta0,
      ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        (Ppert θ).obj p.1 p.2) (x θ, y θ) ∧
      (∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) ↦ (Ppert θ).lowerEq i p.1 p.2) (x θ, y θ)) ∧
      (∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) ↦ (Ppert θ).lowerIneq j p.1 p.2) (x θ, y θ)))
    (hobj_dy : ContinuousAt (fun θ ↦ fderiv ℝ (fun y' ↦ (Ppert θ).obj (x θ) y') (y θ)) theta0)
    (hlowEq_dy : ∀ i : ιh,
      ContinuousAt (fun θ ↦ fderiv ℝ (fun y' ↦ (Ppert θ).lowerEq i (x θ) y') (y θ)) theta0)
    (hlowIneq_dy : ∀ j : ιg,
      ContinuousAt (fun θ ↦ fderiv ℝ (fun y' ↦ (Ppert θ).lowerIneq j (x θ) y') (y θ)) theta0)
    (hobj_mat : ∀ i k : Fin m, ContinuousAt
      (fun θ ↦ Optimization.hessianMatrix (fun y' ↦ (Ppert θ).obj (x θ) y') (y θ) i k) theta0)
    (hlowEq_mat : ∀ r : ιh, ∀ i k : Fin m, ContinuousAt
      (fun θ ↦ Optimization.hessianMatrix
        (fun y' ↦ (Ppert θ).lowerEq r (x θ) y') (y θ) i k) theta0)
    (hlowIneq_mat : ∀ s : ιg, ∀ i k : Fin m, ContinuousAt
      (fun θ ↦ Optimization.hessianMatrix
        (fun y' ↦ (Ppert θ).lowerIneq s (x θ) y') (y θ) i k) theta0) :
    ∀ᶠ θ in 𝓝 theta0, (Ppert θ).HasLowerJUC (x θ) (y θ) (μ θ) (lam θ) := by
  let Y := EuclideanSpace ℝ (Fin m)
  have hLy_cont := pert_lowerHessY_cont Ppert hμ0 hlam0 hμ_cont hlam_cont
    hcd_pert hobj_mat hlowEq_mat hlowIneq_mat
  have hlow_ssosc : ∀ᶠ θ in 𝓝 theta0, (Ppert θ).HasLowerSSOSC (x θ) (y θ) (μ θ) (lam θ) := by
    by_contra hnot
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.eventually_nhds_iff.1 (hact_low.and hcd_pert)
    have hseq : ∀ k : ℕ, ∃ θ ∈ Metric.ball theta0 (min r₀ (1 / (k + 1 : ℝ))),
        ¬ (Ppert θ).HasLowerSSOSC (x θ) (y θ) (μ θ) (lam θ) := fun k ↦ by
      by_contra hall; push Not at hall
      exact hnot (Metric.eventually_nhds_iff.2 ⟨min r₀ (1 / (k + 1 : ℝ)),
        lt_min hr₀ (one_div_pos.2 (Nat.cast_add_one_pos k)), hall⟩)
    choose θs hθ_mem hnot_s using hseq
    have hθ_tend : Tendsto θs atTop (𝓝 theta0) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
      (fun _ ↦ dist_nonneg) (fun k ↦ (Metric.mem_ball.1 (hθ_mem k)).le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hd_ex : ∀ k : ℕ, ∃ d ∈ (Ppert (θs k)).lowerCriticalCone (x (θs k)) (y (θs k)),
        d ≠ 0 ∧ 0 ≤ fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ (Ppert (θs k)).lagrangian
          (x (θs k)) z (μ (θs k)) (lam (θs k))) y') (y (θs k)) d d := fun k ↦ by
      have h := hnot_s k; rw [ConstrainedMinimax.hasLowerSSOSC_iff] at h; push Not at h; exact h
    choose d hd_cone hd_ne hd_nn using hd_ex
    let w : ℕ → Y := fun k ↦ ‖d k‖⁻¹ • d k
    obtain ⟨wStar, hwStar_mem, φ, hφ_mono, hw_tend⟩ := (isCompact_sphere (0 : Y) 1).tendsto_subseq
      (x := w) fun k ↦ by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hd_ne k))]
    have hwStar_ne : wStar ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, h0, dist_self] at hwStar_mem; norm_num at hwStar_mem
    have hθφ := hθ_tend.comp hφ_mono.tendsto_atTop
    have hd_w_eq : ∀ i : ιh, fderiv ℝ (P.lowerEq i xStar) yStar wStar = 0 := fun i ↦
      tendsto_nhds_unique (tendsto_clm_apply (by
          simpa [hP0, hx0, hy0] using (hlowEq_dy i).tendsto.comp hθφ) hw_tend)
        (tendsto_const_nhds.congr fun k ↦ by
          have hi := (hd_cone (φ k)).1 i
          simp [w, Function.comp_apply, map_smul, hi])
    have hd_w_ineq : ∀ j ∈ P.lowerActive xStar yStar,
        fderiv ℝ (P.lowerIneq j xStar) yStar wStar ≤ 0 := fun j hj ↦
      le_of_tendsto (tendsto_clm_apply (by
          simpa [hP0, hx0, hy0] using (hlowIneq_dy j).tendsto.comp hθφ) hw_tend)
        (Eventually.of_forall fun k ↦ by
          have hb := hball₀ ((Metric.mem_ball.1 (hθ_mem (φ k))).trans_le (min_le_left _ _))
          have hj' : j ∈ (Ppert (θs (φ k))).lowerActive (x (θs (φ k))) (y (θs (φ k))) := by
            rw [hb.1.2.2.2]; exact hj
          have hi := (hd_cone (φ k)).2.1 j hj'
          dsimp only [Function.comp_apply, w]
          rw [map_smul, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) hi)
    have hd_w_obj : 0 ≤ fderiv ℝ (P.obj xStar) yStar wStar :=
      ge_of_tendsto (tendsto_clm_apply (by
          simpa [hP0, hx0, hy0] using hobj_dy.tendsto.comp hθφ) hw_tend)
        (Eventually.of_forall fun k ↦ by
          have hi := (hd_cone (φ k)).2.2
          dsimp only [Function.comp_apply, w]
          rw [map_smul, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hi)
    have hlim_nn : 0 ≤ fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian xStar z μStar lamStar)
        y') yStar wStar wStar := by
      have hL_tend : Tendsto (fun k ↦ fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦
          (Ppert (θs (φ k))).lagrangian (x (θs (φ k))) z (μ (θs (φ k))) (lam (θs (φ k)))) y')
          (y (θs (φ k)))) atTop
          (𝓝 (fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian xStar z μStar lamStar) y')
            yStar)) := by
        simpa only [Function.comp_def, hP0, hx0, hy0, hμ0, hlam0] using hLy_cont.tendsto.comp hθφ
      refine ge_of_tendsto (tendsto_clm_apply (tendsto_clm_apply hL_tend hw_tend) hw_tend)
        (Eventually.of_forall fun k ↦ ?_)
      simp only [Function.comp_apply, w, map_smul, smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 (norm_nonneg _))
        (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hd_nn (φ k)))
    linarith [hjuc.2.2.2 wStar ⟨hd_w_eq, hd_w_ineq, hd_w_obj⟩ hwStar_ne]
  exact (hact_low.and hlow_ssosc).mono fun θ ⟨⟨hk, hl, hs, _⟩, ho⟩ ↦ ⟨hk, hl, hs, ho⟩

/-- Continuity of the Schur-reduced Hessian `schurReducedHessian α` at `theta0` along a
continuous KKT trajectory. -/
theorem pert_schurReducedHessian_continuousAt {n m : ℕ} {ιH ιG ιh ιg : Type*} {Θ : Type*}
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg] [TopologicalSpace Θ]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (Ppert : Θ → ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
      ιH ιG ιh ιg)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin m)} {μStar : ιh → ℝ} {lamStar : ιg → ℝ} {theta0 : Θ}
    {x : Θ → EuclideanSpace ℝ (Fin n)} {u : Θ → ιH → ℝ} {v : Θ → ιG → ℝ}
    {y : Θ → EuclideanSpace ℝ (Fin m)} {μ : Θ → ιh → ℝ} {lam : Θ → ιg → ℝ}
    (hP0 : Ppert theta0 = P)
    (hx0 : x theta0 = xStar)
    (hy0 : y theta0 = yStar) (hμ0 : μ theta0 = μStar) (hlam0 : lam theta0 = lamStar)
    (hu_cont : ContinuousAt u theta0) (hv_cont : ContinuousAt v theta0)
    (hμ_cont : ContinuousAt μ theta0) (hlam_cont : ContinuousAt lam theta0)
    (hf0 : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.obj p.1 p.2) (xStar, yStar))
    (hh0 : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hg0 : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hlow0 : P.HasLowerJUC xStar yStar μStar lamStar)
    (hcd_pert : ∀ᶠ θ in 𝓝 theta0,
      ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        (Ppert θ).obj p.1 p.2) (x θ, y θ) ∧
      (∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) ↦ (Ppert θ).lowerEq i p.1 p.2) (x θ, y θ)) ∧
      (∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) ↦ (Ppert θ).lowerIneq j p.1 p.2) (x θ, y θ)))
    (hobj_d : ContinuousAt (fun θ ↦ fderiv ℝ (fun x' ↦ (Ppert θ).obj x' (y θ)) (x θ)) theta0 ∧
      ContinuousAt (fun θ ↦ fderiv ℝ (fun y' ↦ (Ppert θ).obj (x θ) y') (y θ)) theta0 ∧
      (∀ i k : Fin n, ContinuousAt
        (fun θ ↦ Optimization.hessianMatrix (fun x' ↦ (Ppert θ).obj x' (y θ)) (x θ) i k) theta0) ∧
      (∀ i k : Fin m, ContinuousAt
        (fun θ ↦ Optimization.hessianMatrix (fun y' ↦ (Ppert θ).obj (x θ) y') (y θ) i k) theta0) ∧
      (∀ (i : Fin n) (j : Fin m), ContinuousAt
        (fun θ ↦ fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ (Ppert θ).obj x' y') (y θ)
          (EuclideanSpace.single j 1)) (x θ) (EuclideanSpace.single i 1)) theta0))
    (hlowEq_d : ∀ r : ιh,
      ContinuousAt (fun θ ↦ fderiv ℝ (fun x' ↦ (Ppert θ).lowerEq r x' (y θ)) (x θ)) theta0 ∧
      ContinuousAt (fun θ ↦ fderiv ℝ (fun y' ↦ (Ppert θ).lowerEq r (x θ) y') (y θ)) theta0 ∧
      (∀ i k : Fin n, ContinuousAt
        (fun θ ↦ Optimization.hessianMatrix
          (fun x' ↦ (Ppert θ).lowerEq r x' (y θ)) (x θ) i k) theta0) ∧
      (∀ i k : Fin m, ContinuousAt
        (fun θ ↦ Optimization.hessianMatrix
          (fun y' ↦ (Ppert θ).lowerEq r (x θ) y') (y θ) i k) theta0) ∧
      (∀ (i : Fin n) (j : Fin m), ContinuousAt
        (fun θ ↦ fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ (Ppert θ).lowerEq r x' y') (y θ)
          (EuclideanSpace.single j 1)) (x θ) (EuclideanSpace.single i 1)) theta0))
    (hlowIneq_d : ∀ s : ιg,
      ContinuousAt (fun θ ↦ fderiv ℝ (fun x' ↦ (Ppert θ).lowerIneq s x' (y θ)) (x θ)) theta0 ∧
      ContinuousAt (fun θ ↦ fderiv ℝ (fun y' ↦ (Ppert θ).lowerIneq s (x θ) y') (y θ)) theta0 ∧
      (∀ i k : Fin n, ContinuousAt
        (fun θ ↦ Optimization.hessianMatrix
          (fun x' ↦ (Ppert θ).lowerIneq s x' (y θ)) (x θ) i k) theta0) ∧
      (∀ i k : Fin m, ContinuousAt
        (fun θ ↦ Optimization.hessianMatrix
          (fun y' ↦ (Ppert θ).lowerIneq s (x θ) y') (y θ) i k) theta0) ∧
      (∀ (i : Fin n) (j : Fin m), ContinuousAt
        (fun θ ↦ fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ (Ppert θ).lowerIneq s x' y') (y θ)
          (EuclideanSpace.single j 1)) (x θ) (EuclideanSpace.single i 1)) theta0))
    (hupEq_H : ∀ j : ιH, ∀ i k : Fin n, ContinuousAt
      (fun θ ↦ Optimization.hessianMatrix ((Ppert θ).upperEq j) (x θ) i k) theta0)
    (hupIneq_H : ∀ r : ιG, ∀ i k : Fin n, ContinuousAt
      (fun θ ↦ Optimization.hessianMatrix ((Ppert θ).upperIneq r) (x θ) i k) theta0) :
    let α := P.lowerActiveFinset xStar yStar
    ∀ i k : Fin n, ContinuousAt (fun θ ↦ (Ppert θ).schurReducedHessian α
      (x θ) (u θ) (v θ) (y θ) (μ θ) (lam θ) i k) theta0 := by
  classical
  intro α
  let X := EuclideanSpace ℝ (Fin n)
  let Y := EuclideanSpace ℝ (Fin m)
  have hK_cont : ContinuousAt (fun θ ↦ (Ppert θ).kktMatrix α (x θ) (y θ) (μ θ) (lam θ)) theta0 := by
    refine continuousAt_pi.2 fun a ↦ continuousAt_pi.2 fun b ↦ ?_
    rcases a with l | (r | s) <;> rcases b with l' | (r' | s')
    · have heq_m : ∀ᶠ θ in 𝓝 theta0, Optimization.hessianMatrix
          (fun y' ↦ (Ppert θ).lagrangian (x θ) y' (μ θ) (lam θ)) (y θ) l l' =
          Optimization.hessianMatrix (fun y' ↦ (Ppert θ).obj (x θ) y') (y θ) l l' +
          (∑ i : ιh, μ θ i * Optimization.hessianMatrix (fun y' ↦ (Ppert θ).lowerEq i (x θ) y')
            (y θ) l l') -
          (∑ j : ιg, lam θ j * Optimization.hessianMatrix
            (fun y' ↦ (Ppert θ).lowerIneq j (x θ) y') (y θ) l l') :=
        hcd_pert.mono fun θ hcd ↦ by
          simp only [Optimization.hessianMatrix_apply]
          rw [fderiv2_y_lagrangian (Ppert θ) (x θ) (y θ) (μ θ) (lam θ) hcd.1 hcd.2.1 hcd.2.2]
          simp [add_apply, sub_apply, smul_apply, smul_eq_mul]
      have h_op_c := hobj_d.2.2.2.1 l l'
      have hc := (h_op_c.add (tendsto_finsetSum Finset.univ fun i _ ↦
        ((continuousAt_apply i μStar).comp_of_eq hμ_cont hμ0).tendsto.mul
          ((hlowEq_d i).2.2.2.1 l l').tendsto)).sub
        (tendsto_finsetSum Finset.univ fun j _ ↦
          ((continuousAt_apply j lamStar).comp_of_eq hlam_cont hlam0).tendsto.mul
            ((hlowIneq_d j).2.2.2.1 l l').tendsto)
      exact ContinuousAt.congr hc (EventuallyEq.symm heq_m)
    · simpa [ConstrainedMinimax.kktMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply,
        Matrix.fromRows_apply_inl, ConstrainedMinimax.jacobianMatrix_apply] using
        (hlowEq_d r').2.1.clm_apply continuousAt_const
    · simpa [ConstrainedMinimax.kktMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply,
        Matrix.fromRows_apply_inr, Matrix.neg_apply, ConstrainedMinimax.jacobianMatrix_apply] using
        ((hlowIneq_d s'.1).2.1.clm_apply continuousAt_const).fun_neg
    · simpa [ConstrainedMinimax.kktMatrix_def, Matrix.fromBlocks_apply₂₁,
        Matrix.fromRows_apply_inl, ConstrainedMinimax.jacobianMatrix_apply] using
        (hlowEq_d r).2.1.clm_apply continuousAt_const
    · simpa [ConstrainedMinimax.kktMatrix_def, Matrix.fromBlocks_apply₂₂] using continuousAt_const
    · simpa [ConstrainedMinimax.kktMatrix_def, Matrix.fromBlocks_apply₂₂] using continuousAt_const
    · simpa [ConstrainedMinimax.kktMatrix_def, Matrix.fromBlocks_apply₂₁,
        Matrix.fromRows_apply_inr, Matrix.neg_apply, ConstrainedMinimax.jacobianMatrix_apply] using
        ((hlowIneq_d s.1).2.1.clm_apply continuousAt_const).fun_neg
    · simpa [ConstrainedMinimax.kktMatrix_def, Matrix.fromBlocks_apply₂₂] using continuousAt_const
    · simpa [ConstrainedMinimax.kktMatrix_def, Matrix.fromBlocks_apply₂₂] using continuousAt_const
  have hKdet0 : (P.kktMatrix α xStar yStar μStar lamStar).det ≠ 0 := by
    obtain ⟨hfd, hhd, hgd⟩ := lower_differentiableAt_y P hf0 hh0 hg0
    exact det_kktMatrix_ne_zero P hfd hhd hgd hlow0
  have hKinv_cont : ContinuousAt (fun θ ↦ ((Ppert θ).kktMatrix α (x θ) (y θ) (μ θ) (lam θ))⁻¹)
      theta0 := by
    have hc : ContinuousAt Inv.inv (P.kktMatrix α xStar yStar μStar lamStar) :=
      continuousAt_matrix_inv _ ((continuousAt_inv₀ hKdet0).congr
        (Eventually.of_forall fun r ↦ (Ring.inverse_eq_inv r).symm))
    exact hc.comp_of_eq hK_cont (by simp [hP0, hx0, hy0, hμ0, hlam0])
  have hN_cont : ContinuousAt (fun θ ↦ (Ppert θ).crossBlock α (x θ) (y θ) (μ θ) (lam θ))
      theta0 := by
    refine continuousAt_pi.2 fun a ↦ continuousAt_pi.2 fun k ↦ ?_
    rcases a with j | (i | r)
    · have hc : ContinuousAt (fun θ ↦ fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦
          (Ppert θ).lagrangian x' y' (μ θ) (lam θ)) (y θ) (EuclideanSpace.single j 1))
          (x θ) (EuclideanSpace.single k 1)) theta0 := by
        have hev : ∀ᶠ θ in 𝓝 theta0,
            fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ (Ppert θ).lagrangian x' y' (μ θ) (lam θ))
              (y θ) (EuclideanSpace.single j 1)) (x θ) (EuclideanSpace.single k 1) =
            fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ (Ppert θ).obj x' y') (y θ)
              (EuclideanSpace.single j 1)) (x θ) (EuclideanSpace.single k 1) +
            (∑ i : ιh, μ θ i * fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦
              (Ppert θ).lowerEq i x' y') (y θ) (EuclideanSpace.single j 1)) (x θ)
              (EuclideanSpace.single k 1)) -
            (∑ l : ιg, lam θ l * fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦
              (Ppert θ).lowerIneq l x' y') (y θ) (EuclideanSpace.single j 1)) (x θ)
              (EuclideanSpace.single k 1)) := by
          filter_upwards [hcd_pert] with θ hcd
          have hev_x : (fun x' ↦ fderiv ℝ (fun y' ↦ (Ppert θ).lagrangian x' y' (μ θ) (lam θ))
              (y θ) (EuclideanSpace.single j 1)) =ᶠ[𝓝 (x θ)] fun x' ↦
              fderiv ℝ ((Ppert θ).obj x') (y θ) (EuclideanSpace.single j 1) +
              (∑ i : ιh, μ θ i * fderiv ℝ ((Ppert θ).lowerEq i x') (y θ)
                (EuclideanSpace.single j 1)) -
              (∑ l : ιg, lam θ l * fderiv ℝ ((Ppert θ).lowerIneq l x') (y θ)
                (EuclideanSpace.single j 1)) := by
            filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
              ((hcd.1.eventually (by simp)).and ((Filter.eventually_all.2 fun i ↦
                (hcd.2.1 i).eventually (by simp)).and (Filter.eventually_all.2 fun l ↦
                  (hcd.2.2 l).eventually (by simp))))] with x' hx'
            obtain ⟨h1, h2, h3⟩ := lower_differentiableAt_y (Ppert θ) hx'.1 hx'.2.1 hx'.2.2
            rw [fderiv_y_lagrangian (Ppert θ) x' (y θ) (μ θ) (lam θ) h1 h2 h3]
            simp [add_apply, sub_apply, smul_apply, smul_eq_mul]
          rw [hev_x.fderiv_eq]
          let evj := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))
          have h0d : DifferentiableAt ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ (Ppert θ).obj x' y')
              (y θ) (EuclideanSpace.single j 1)) (x θ) :=
            evj.differentiableAt.comp (x θ) (((hcd.1.fderiv_slice le_rfl).comp (x θ)
              (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero)
          have h1d : ∀ i : ιh, DifferentiableAt ℝ (fun x' ↦ fderiv ℝ (fun y' ↦
              (Ppert θ).lowerEq i x' y') (y θ) (EuclideanSpace.single j 1)) (x θ) :=
            fun i ↦ evj.differentiableAt.comp (x θ)
              ((((hcd.2.1 i).fderiv_slice le_rfl).comp (x θ)
                (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero)
          have h2d : ∀ l : ιg, DifferentiableAt ℝ (fun x' ↦ fderiv ℝ (fun y' ↦
              (Ppert θ).lowerIneq l x' y') (y θ) (EuclideanSpace.single j 1)) (x θ) :=
            fun l ↦ evj.differentiableAt.comp (x θ)
              ((((hcd.2.2 l).fderiv_slice le_rfl).comp (x θ)
                (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero)
          have h0 := h0d.hasFDerivAt
          have h1 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
            (h1d i).hasFDerivAt.const_mul (μ θ i)
          have h2 := HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
            (h2d l).hasFDerivAt.const_mul (lam θ l)
          rw [((h0.fun_add h1).fun_sub h2).fderiv]
          simp [add_apply, sub_apply, smul_apply, smul_eq_mul]
        refine ContinuousAt.congr (((hobj_d.2.2.2.2 k j).add
          (tendsto_finsetSum Finset.univ fun i _ ↦
            ((continuousAt_apply i μStar).comp_of_eq hμ_cont hμ0).tendsto.mul
              ((hlowEq_d i).2.2.2.2 k j).tendsto)).sub
          (tendsto_finsetSum Finset.univ fun l _ ↦
            ((continuousAt_apply l lamStar).comp_of_eq hlam_cont hlam0).tendsto.mul
              ((hlowIneq_d l).2.2.2.2 k j).tendsto)) (EventuallyEq.symm hev)
      simpa [ConstrainedMinimax.crossBlock_def, Matrix.fromRows_apply_inl, Matrix.transpose_apply,
        ConstrainedMinimax.crossHessian_apply] using hc
    · simpa [ConstrainedMinimax.crossBlock_def, Matrix.fromRows_apply_inr,
        Matrix.fromRows_apply_inl, ConstrainedMinimax.jacobianMatrix_apply] using
        (hlowEq_d i).1.clm_apply continuousAt_const
    · simpa [ConstrainedMinimax.crossBlock_def, Matrix.fromRows_apply_inr, Matrix.neg_apply,
        ConstrainedMinimax.jacobianMatrix_apply] using
        ((hlowIneq_d r.1).1.clm_apply continuousAt_const).fun_neg
  have hLxx_cont : ∀ i k : Fin n, ContinuousAt (fun θ ↦ Optimization.hessianMatrix
      (fun x' ↦ (Ppert θ).lagrangian x' (y θ) (μ θ) (lam θ)) (x θ) i k) theta0 :=
    fun i k ↦ by
      have hev : ∀ᶠ θ in 𝓝 theta0, Optimization.hessianMatrix
          (fun x' ↦ (Ppert θ).lagrangian x' (y θ) (μ θ) (lam θ)) (x θ) i k =
          Optimization.hessianMatrix (fun x' ↦ (Ppert θ).obj x' (y θ)) (x θ) i k +
          (∑ r : ιh, μ θ r * Optimization.hessianMatrix
            (fun x' ↦ (Ppert θ).lowerEq r x' (y θ)) (x θ) i k) -
          (∑ s : ιg, lam θ s * Optimization.hessianMatrix
            (fun x' ↦ (Ppert θ).lowerIneq s x' (y θ)) (x θ) i k) := by
        filter_upwards [hcd_pert] with θ hcd
        have hev_x : (fun x' ↦ fderiv ℝ (fun z ↦ (Ppert θ).lagrangian z (y θ) (μ θ) (lam θ))
            x') =ᶠ[𝓝 (x θ)] fun x' ↦
            fderiv ℝ (fun z ↦ (Ppert θ).obj z (y θ)) x' +
            (∑ r : ιh, μ θ r • fderiv ℝ (fun z ↦ (Ppert θ).lowerEq r z (y θ)) x') -
            (∑ s : ιg, lam θ s • fderiv ℝ (fun z ↦ (Ppert θ).lowerIneq s z (y θ)) x') := by
          filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
            ((hcd.1.eventually (by simp)).and ((Filter.eventually_all.2 fun r ↦
              (hcd.2.1 r).eventually (by simp)).and (Filter.eventually_all.2 fun s ↦
                (hcd.2.2 s).eventually (by simp))))] with x' hx'
          have hfd := (hx'.1.fun_comp x' (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
            two_ne_zero
          have hhd := fun r ↦ ((hx'.2.1 r).fun_comp x'
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt two_ne_zero
          have hgd := fun s ↦ ((hx'.2.2 s).fun_comp x'
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt two_ne_zero
          rw [show (fun z ↦ (Ppert θ).lagrangian z (y θ) (μ θ) (lam θ)) = fun z ↦
              (Ppert θ).obj z (y θ) + (∑ r : ιh, μ θ r * (Ppert θ).lowerEq r z (y θ)) -
              (∑ s : ιg, lam θ s * (Ppert θ).lowerIneq s z (y θ)) from
            funext fun z ↦ (Ppert θ).lagrangian_apply ..]
          exact fderiv_combo _ _ _ (μ θ) (lam θ) x' hfd hhd hgd
        simp only [Optimization.hessianMatrix_apply]
        rw [hev_x.fderiv_eq]
        have hcd_obj : ContDiffAt ℝ 2 (fun x' ↦ (Ppert θ).obj x' (y θ)) (x θ) :=
          hcd.1.fun_comp (x θ) (contDiffAt_id.prodMk contDiffAt_const)
        have hcd_eq : ∀ r, ContDiffAt ℝ 2 (fun x' ↦ (Ppert θ).lowerEq r x' (y θ)) (x θ) :=
          fun r ↦ (hcd.2.1 r).fun_comp (x θ) (contDiffAt_id.prodMk contDiffAt_const)
        have hcd_ineq : ∀ s, ContDiffAt ℝ 2 (fun x' ↦ (Ppert θ).lowerIneq s x' (y θ)) (x θ) :=
          fun s ↦ (hcd.2.2 s).fun_comp (x θ) (contDiffAt_id.prodMk contDiffAt_const)
        have h0 := ((hcd_obj.fderiv_right (m := 1) le_rfl).differentiableAt
          one_ne_zero).hasFDerivAt
        have h1 := HasFDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦
          (((hcd_eq r).fderiv_right (m := 1) le_rfl).differentiableAt
            one_ne_zero).hasFDerivAt.const_smul (μ θ r)
        have h2 := HasFDerivAt.fun_sum fun s (_ : s ∈ Finset.univ) ↦
          (((hcd_ineq s).fderiv_right (m := 1) le_rfl).differentiableAt
            one_ne_zero).hasFDerivAt.const_smul (lam θ s)
        have hsum_eq : (fun x' ↦ fderiv ℝ (fun z ↦ (Ppert θ).obj z (y θ)) x' +
            (∑ r : ιh, μ θ r • fderiv ℝ (fun z ↦ (Ppert θ).lowerEq r z (y θ)) x') -
            (∑ s : ιg, lam θ s • fderiv ℝ (fun z ↦ (Ppert θ).lowerIneq s z (y θ)) x')) =
            fun x' ↦ fderiv ℝ (fun z ↦ (Ppert θ).obj z (y θ)) x' +
            (∑ r : ιh, (μ θ r • fderiv ℝ (fun z ↦ (Ppert θ).lowerEq r z (y θ))) x') -
            (∑ s : ιg, (lam θ s • fderiv ℝ (fun z ↦ (Ppert θ).lowerIneq s z (y θ))) x') :=
          rfl
        rw [hsum_eq, ((h0.fun_add h1).fun_sub h2).fderiv]
        simp [add_apply, sub_apply, smul_apply, smul_eq_mul]
      exact ContinuousAt.congr (((hobj_d.2.2.1 i k).add
        (tendsto_finsetSum Finset.univ fun r _ ↦
          ((continuousAt_apply r μStar).comp_of_eq hμ_cont hμ0).tendsto.mul
            ((hlowEq_d r).2.2.1 i k).tendsto)).sub
        (tendsto_finsetSum Finset.univ fun s _ ↦
          ((continuousAt_apply s lamStar).comp_of_eq hlam_cont hlam0).tendsto.mul
            ((hlowIneq_d s).2.2.1 i k).tendsto)) (EventuallyEq.symm hev)
  intro i k
  have hNt_cont : ContinuousAt
      (fun θ ↦ ((Ppert θ).crossBlock α (x θ) (y θ) (μ θ) (lam θ))ᵀ) theta0 :=
    (Continuous.matrix_transpose continuous_id).continuousAt.comp hN_cont
  have hprod : ContinuousAt (fun θ ↦ ((Ppert θ).crossBlock α (x θ) (y θ) (μ θ) (lam θ))ᵀ *
      ((Ppert θ).kktMatrix α (x θ) (y θ) (μ θ) (lam θ))⁻¹ *
      (Ppert θ).crossBlock α (x θ) (y θ) (μ θ) (lam θ)) theta0 :=
    (Continuous.matrix_mul continuous_fst continuous_snd).continuousAt.comp
      (((Continuous.matrix_mul continuous_fst continuous_snd).continuousAt.comp
        (hNt_cont.prodMk hKinv_cont)).prodMk hN_cont)
  have hmain : ContinuousAt (fun θ ↦ Optimization.hessianMatrix
      (fun x' ↦ (Ppert θ).lagrangian x' (y θ) (μ θ) (lam θ)) (x θ) +
      (∑ j : ιH, u θ j • Optimization.hessianMatrix ((Ppert θ).upperEq j) (x θ)) +
      (∑ r : ιG, v θ r • Optimization.hessianMatrix ((Ppert θ).upperIneq r) (x θ)) -
      ((Ppert θ).crossBlock α (x θ) (y θ) (μ θ) (lam θ))ᵀ *
      ((Ppert θ).kktMatrix α (x θ) (y θ) (μ θ) (lam θ))⁻¹ *
      (Ppert θ).crossBlock α (x θ) (y θ) (μ θ) (lam θ)) theta0 := by
    refine continuousAt_pi.2 fun i' ↦ continuousAt_pi.2 fun k' ↦ ?_
    have hu_c : ∀ j : ιH, ContinuousAt (fun θ ↦ u θ j) theta0 := fun j ↦
      continuousAt_pi.1 hu_cont j
    have hv_c : ∀ r : ιG, ContinuousAt (fun θ ↦ v θ r) theta0 := fun r ↦
      continuousAt_pi.1 hv_cont r
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((hLxx_cont i' k').fun_add
      (tendsto_finsetSum Finset.univ fun j _ ↦
        ((hu_c j).fun_mul (hupEq_H j i' k')).tendsto)).fun_add
      (tendsto_finsetSum Finset.univ fun r _ ↦
        ((hv_c r).fun_mul (hupIneq_H r i' k')).tendsto)).fun_sub
      (continuousAt_pi.1 (continuousAt_pi.1 hprod i') k')
  simpa only [(Ppert _).schurReducedHessian_def] using
    continuousAt_pi.1 (continuousAt_pi.1 hmain i) k

end LowerJUCAndSchur

end Papers.arxiv_2111_05680

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, "Variants of the A-HPE
   and large-step A-HPE algorithms for strongly convex problems with applications to accelerated
   high-order tensor methods", arXiv:2102.02045, https://arxiv.org/abs/2102.02045. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves,
"Variants of the A-HPE and large-step A-HPE algorithms for strongly convex problems with
applications to accelerated high-order tensor methods", arXiv:2102.02045 (v2),
https://arxiv.org/abs/2102.02045. Original paper copyright (c) 2021 M. Marques Alves, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import PaperLib.Optimization.HighOrder.Taylor
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2102_02045.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2102_02045.AuxiliaryLemmas
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Regularized High-Order Tensor Subproblems and Auxiliary Anchor Curves

This module formalizes the regularized $p$-th order Taylor model, localized Nesterov gradient
approximation error, relative-error approximate tensor subproblem solutions, their reduction to
strongly convex HPE relative-error steps, and the smoothness and derivative bounds of the
strongly convex A-HPE auxiliary anchor curve for M. Marques Alves (`arXiv:2102.02045v2`),
proved under standard Lean axioms.

## Main declarations

* Extended-real convex gradient subgradient membership:
  `gradient_toReal_mem_subdifferential`.
* Regularized $p$-th order Taylor model and localized Nesterov gradient error:
  `tensorModel`, `tensorModel_def`, `tensorModel_self`,
  `tensorModel_eq_regularizedTaylorModel`, `hasGradientAt_tensorModel`,
  `gradient_tensorModel_eq`,
  `norm_gradient_sub_gradient_tensorModel_le`.
* Relative-error approximate tensor solutions and exact (`σ_hat = 0`) characterization:
  `IsApproxTensorSol`, `isApproxTensorSol_def`,
  `isApproxTensorSol_iff`, `IsApproxTensorSol.sigma_hat_nonneg`,
  `IsApproxTensorSol.lam_pos`, `IsApproxTensorSol.eps_nonneg`,
  `IsApproxTensorSol.u_mem`, `IsApproxTensorSol.rel_err_le`,
  `IsApproxTensorSol.f_y_ne_top`, `isApproxTensorSol_zero_iff`.
* Reduction of approximate tensor solutions to composite HPE relative-error steps:
  `IsApproxTensorSol.v_mem_and_rel_err`.
* Strongly convex A-HPE auxiliary anchor curve `τ(λ)` for bisection / line search:
  `strongAHPETauCurve`, `strongAHPETauCurve_def`,
  `strongAHPETauCurve_pos`, `strongAHPETauCurve_le_one`,
  `strongAHPETauCurve_zero_left`, `strongAHPETildeX_eq_add_tau_smul`,
  `monotoneOn_strongAHPETauCurve`, `deriv_strongAHPETauCurve_le_inv`.

## Source correspondence

Read against `main.tex` (`arXiv:2102.02045v2`):

* Extended-real convex subgradient representation of `∇g(y)` (Section 4, ``,
  lines 1841–1844, 1957–1958, and Section 5, ``):
  `gradient_toReal_mem_subdifferential`.
* Section 4 composite high-order setup (`\eqref{eq:co4}`, `\eqref{eq:mg}`, lines 1832–1864),
  regularized $p$-th order Taylor model `g_{x,p}` (line 1858), and localized Nesterov gradient
  approximation bound (`\eqref{eq:error_p}`, line 1870, evaluated on `Ω × Ω`):
  `tensorModel`, `tensorModel_def`, `tensorModel_self`,
  `tensorModel_eq_regularizedTaylorModel`, `hasGradientAt_tensorModel`,
  `gradient_tensorModel_eq`,
  `norm_gradient_sub_gradient_tensorModel_le`.
* Proximal-tensor subproblem (`\eqref{eq:manu}`, `\eqref{eq:manux}`, lines 1874–1907),
  Definition 4.1 (``, `\eqref{eq:mbarros2}`, lines 1909–1925), and exact
  `σ_hat = 0` characterization (lines 1927–1929):
  `IsApproxTensorSol`, `isApproxTensorSol_def`,
  `isApproxTensorSol_iff`, `isApproxTensorSol_zero_iff`.
* Proposition 4.2 (``, `\eqref{eq:gulliver}`, `\eqref{eq:gulliver02}`,
  lines 1938–2018): `IsApproxTensorSol.v_mem_and_rel_err`.
* Section 4, Remark (ii) following Algorithm 3 (``, lines 2124–2157):
  `strongAHPETauCurve`, `strongAHPETauCurve_def`,
  `strongAHPETauCurve_pos`, `strongAHPETauCurve_le_one`,
  `strongAHPETauCurve_zero_left`, `strongAHPETildeX_eq_add_tau_smul`,
  `monotoneOn_strongAHPETauCurve`, `deriv_strongAHPETauCurve_le_inv`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Pointwise InnerProductSpace

namespace Papers.arxiv_2102_02045

open Optimization

/-! ### Gradient-to-subdifferential bridge for extended-real convex functions -/

section GradientSubdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `g : H → EReal` avoids `⊥`, has convex real epigraph, is finite on a neighborhood of `y`,
and its real representative `w ↦ (g w).toReal` is Fréchet differentiable at `y`, then the Hilbert
gradient `gradient (fun w ↦ (g w).toReal) y` belongs to the exact subdifferential
`TauCeti.subdifferential (innerₗ H) g y`. -/
theorem gradient_toReal_mem_subdifferential {g : H → EReal} (hg_bot : ∀ w, g w ≠ ⊥)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ ↑p.2}) {y : H} (hy_fin : ∀ᶠ w in 𝓝 y, g w ≠ ⊤)
    (hy_diff : DifferentiableAt ℝ (fun w ↦ (g w).toReal) y) :
    gradient (fun w ↦ (g w).toReal) y ∈ TauCeti.subdifferential (innerₗ H) g y := by
  have hy_top : g y ≠ ⊤ := hy_fin.self_of_nhds
  set φ : H → ℝ := fun w ↦ (g w).toReal
  have hconv : ConvexOn ℝ {w : H | g w ≠ ⊤} φ := TauCeti.convexOn_toReal hg_conv hg_bot
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hg_bot hy_top).mpr ?_
  intro x' hx'
  set L : ℝ →ᵃ[ℝ] H := AffineMap.lineMap y x'
  have hconv_ray : ConvexOn ℝ (L ⁻¹' {w : H | g w ≠ ⊤}) (φ ∘ L) := hconv.comp_affineMap L
  have h0_mem : (0 : ℝ) ∈ L ⁻¹' {w : H | g w ≠ ⊤} := by
    simpa [L] using hy_top
  have h1_mem : (1 : ℝ) ∈ L ⁻¹' {w : H | g w ≠ ⊤} := by
    simpa [L] using hx'
  have hL_eq : (fun t : ℝ ↦ L t) = fun t : ℝ ↦ y + t • (x' - y) := by
    ext t
    rw [AffineMap.lineMap_apply_module, sub_smul, one_smul, smul_sub]
    abel
  have hL_deriv : HasDerivAt (fun t : ℝ ↦ L t) (x' - y) 0 := by
    rw [hL_eq]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x' - y)).const_add y
  have hφ_At : HasFDerivAt φ (fderiv ℝ φ (L 0)) (L 0) := by
    simpa [L] using hy_diff.hasFDerivAt
  have hcomp_deriv : HasDerivAt (φ ∘ L) (fderiv ℝ φ y (x' - y)) 0 := by
    simpa [L] using hφ_At.comp_hasDerivAt (0 : ℝ) hL_deriv
  have hslope := hconv_ray.le_slope_of_hasDerivAt h0_mem h1_mem zero_lt_one hcomp_deriv
  rw [slope_def_field, Function.comp_apply, Function.comp_apply] at hslope
  simp only [L, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, sub_zero,
    div_one] at hslope
  rw [innerₗ_apply_apply, real_inner_comm, inner_gradient_left]
  linarith

end GradientSubdifferential

/-! ### Regularized high-order Taylor model and localized Nesterov gradient error -/

section TensorModel

private lemma integral_one_sub_pow_eq (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ k = 1 / ((k : ℝ) + 1) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ -((1 - u) ^ (k + 1) / ((k : ℝ) + 1))) ((1 - t) ^ k) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      have h2 := ((h1.pow (k + 1)).div_const ((k : ℝ) + 1)).neg
      convert h2 using 1
      · push_cast
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp

private lemma integral_one_sub_pow_mul_self_eq (r : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ r * t = 1 / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
  simp_rw [show ∀ t : ℝ, (1 - t) ^ r * t = (1 - t) ^ r - (1 - t) ^ (r + 1) from fun t ↦ by ring]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    integral_one_sub_pow_eq r, integral_one_sub_pow_eq (r + 1)]
  push_cast
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have hr2 : (r : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp [hr1, hr2]
  ring

private lemma norm_iteratedFDeriv_fderiv_sub_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : E → ℝ) (n : ℕ) (z w : E) :
    ‖iteratedFDeriv ℝ n (fderiv ℝ φ) z - iteratedFDeriv ℝ n (fderiv ℝ φ) w‖ =
      ‖iteratedFDeriv ℝ (n + 1) φ z - iteratedFDeriv ℝ (n + 1) φ w‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm, iteratedFDeriv_succ_eq_comp_right,
    iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, Function.comp_apply,
    (continuousMultilinearCurryRightEquiv' ℝ n E ℝ).symm.isometry.dist_eq]

private lemma norm_fderiv_sub_fderiv_highOrderTaylorPoly_le_on {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ} {Ω : Set E} {p : ℕ} (hp : 1 ≤ p)
    {L_p : ℝ} (hΩ_conv : Convex ℝ Ω) (hcd : ∀ w ∈ Ω, ContDiffAt ℝ p φ w)
    (hlip : ∀ x' ∈ Ω, ∀ y' ∈ Ω,
      ‖iteratedFDeriv ℝ p φ x' - iteratedFDeriv ℝ p φ y'‖ ≤ L_p * ‖x' - y'‖)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖fderiv ℝ φ y - fderiv ℝ (highOrderTaylorPoly φ p x) y‖ ≤
      (L_p / (p.factorial : ℝ)) * ‖y - x‖ ^ p := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have hsum_eq : fderiv ℝ (highOrderTaylorPoly φ (q + 1) x) y =
      ∑ k ∈ Finset.range (q + 1),
        (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k (fderiv ℝ φ) x (fun _ ↦ y - x) := by
    ext u
    rw [fderiv_highOrderTaylorPoly_apply (hcd x hx) y u, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [smul_apply, smul_eq_mul, one_div]
    congr 1
    have hkp : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ((q + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hsnoc : Function.update (fun _ : Fin (k + 1) ↦ y - x) 0 u =
        Fin.snoc (fun _ : Fin k ↦ y - x) u ∘ Equiv.swap 0 (Fin.last k) := by
      ext i
      by_cases hi0 : i = 0
      · subst hi0
        simp [Equiv.swap_apply_left]
      · by_cases hil : i = Fin.last k
        · subst hil
          rw [Function.comp_apply, Equiv.swap_apply_right, Function.update_of_ne hi0]
          obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last (Ne.symm hi0)
          rw [← hj, Fin.snoc_castSucc]
        · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi0 hil,
            Function.update_of_ne hi0]
          obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hil
          simp
    rw [hsnoc, iteratedFDeriv_perm_eq ((hcd x hx).of_le hkp), iteratedFDeriv_succ_apply_right]
    simp
  cases q with
  | zero =>
    rw [hsum_eq, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Nat.factorial_one, div_one,
      pow_one, iteratedFDeriv_zero_apply]
    have hiso0 : ‖fderiv ℝ φ y - fderiv ℝ φ x‖ =
        ‖iteratedFDeriv ℝ 0 (fderiv ℝ φ) y - iteratedFDeriv ℝ 0 (fderiv ℝ φ) x‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        Function.comp_apply]
      exact ((continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] ℝ)).symm.isometry.dist_eq _ _).symm
    rw [hiso0, norm_iteratedFDeriv_fderiv_sub_eq φ 0 y x]
    exact hlip y hy x hx
  | succ r =>
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := fun t ht ↦ by
      have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [← hcomb]
      exact hΩ_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hcd_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ (r + 1) (fderiv ℝ φ) (x + t • (y - x)) := fun t ht ↦
      (hcd _ (hseg t ht)).fderiv_right (by norm_cast)
    have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := fderiv ℝ φ) (n := r)
      (x := x) (y := y - x) hcd_seg
    rw [add_sub_cancel] at htay
    rw [hsum_eq, Finset.sum_range_succ, htay]
    have hint_const :
        ((r.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
          (1 - t) ^ r • iteratedFDeriv ℝ (r + 1) (fderiv ℝ φ) x (fun _ ↦ y - x)) =
        (((r + 1).factorial : ℝ)⁻¹ •
          iteratedFDeriv ℝ (r + 1) (fderiv ℝ φ) x (fun _ ↦ y - x)) := by
      rw [intervalIntegral.integral_smul_const, smul_smul, integral_one_sub_pow_eq r,
        Nat.factorial_succ]
      congr 1
      push_cast
      field_simp
    rw [← hint_const, add_sub_add_left_eq_sub, ← smul_sub]
    have hcont1 : ContinuousOn (fun t : ℝ ↦
        (1 - t) ^ r • iteratedFDeriv ℝ (r + 1) (fderiv ℝ φ) (x + t • (y - x)) (fun _ ↦ y - x))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      have h_cont : ContinuousAt (iteratedFDeriv ℝ (r + 1) (fderiv ℝ φ)) (x + t • (y - x)) :=
        ((hcd_seg t ht).iteratedFDeriv_right (i := r + 1) (m := 0) (by simp)).continuousAt
      exact ((continuous_const.sub continuous_id).pow r).continuousWithinAt.smul
        ((h_cont.comp (x := t) (by fun_prop)).continuousWithinAt.eval_const _)
    rw [← intervalIntegral.integral_sub hcont1.intervalIntegrable
      (Continuous.intervalIntegrable (by fun_prop) 0 1), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hbound :
        ‖∫ t in (0 : ℝ)..1,
            ((1 - t) ^ r •
                iteratedFDeriv ℝ (r + 1) (fderiv ℝ φ) (x + t • (y - x)) (fun _ ↦ y - x) -
              (1 - t) ^ r • iteratedFDeriv ℝ (r + 1) (fderiv ℝ φ) x (fun _ ↦ y - x))‖ ≤
          ∫ t in (0 : ℝ)..1, (1 - t) ^ r * (L_p * (t * ‖y - x‖) * ‖y - x‖ ^ (r + 1)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun t ht ↦ ?_)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) r)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr ht.2) r)
      have hdiff_app :
          iteratedFDeriv ℝ (r + 1) (fderiv ℝ φ) (x + t • (y - x)) (fun _ ↦ y - x) -
            iteratedFDeriv ℝ (r + 1) (fderiv ℝ φ) x (fun _ ↦ y - x) =
          (iteratedFDeriv ℝ (r + 1) (fderiv ℝ φ) (x + t • (y - x)) -
            iteratedFDeriv ℝ (r + 1) (fderiv ℝ φ) x) (fun _ ↦ y - x) := rfl
      rw [hdiff_app]
      have hop := (iteratedFDeriv ℝ (r + 1) (fderiv ℝ φ) (x + t • (y - x)) -
        iteratedFDeriv ℝ (r + 1) (fderiv ℝ φ) x).le_opNorm (fun _ ↦ y - x)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        norm_iteratedFDeriv_fderiv_sub_eq φ (r + 1) (x + t • (y - x)) x] at hop
      have hlip_t := hlip (x + t • (y - x)) (hseg t ⟨ht.1.le, ht.2⟩) x hx
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at hlip_t
      exact hop.trans (mul_le_mul_of_nonneg_right hlip_t (pow_nonneg (norm_nonneg _) _))
    have hRHS :
        ∫ t in (0 : ℝ)..1, (1 - t) ^ r * (L_p * (t * ‖y - x‖) * ‖y - x‖ ^ (r + 1)) =
          (L_p * ‖y - x‖ ^ (r + 2)) * (1 / (((r : ℝ) + 1) * ((r : ℝ) + 2))) := by
      rw [show (fun t : ℝ ↦ (1 - t) ^ r * (L_p * (t * ‖y - x‖) * ‖y - x‖ ^ (r + 1))) =
          fun t : ℝ ↦ (L_p * ‖y - x‖ ^ (r + 2)) * ((1 - t) ^ r * t) from by
        ext t; rw [pow_succ]; ring, intervalIntegral.integral_const_mul,
        integral_one_sub_pow_mul_self_eq r]
    refine (mul_le_mul_of_nonneg_left (hbound.trans_eq hRHS)
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
    rw [show r + 1 + 1 = r + 2 from rfl, Nat.factorial_succ (r + 1), Nat.factorial_succ r]
    push_cast
    have hr0 : (r.factorial : ℝ) ≠ 0 := by positivity
    have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    have hr2 : ((r : ℝ) + 2) ≠ 0 := by positivity
    have hr2' : ((r : ℝ) + 1 + 1) = (r : ℝ) + 2 := by ring
    rw [hr2']
    field_simp [hr0, hr1, hr2]

section NormedModel

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Regularized $p$-th order Taylor model
`highOrderTaylorPoly (fun w ↦ (g w).toReal) p x y + (M / (p + 1)!) * ‖y - x‖ ^ (p + 1)`
of the real representative of `g : H → EReal` anchored at `x` with regularization parameter `M`. -/
noncomputable def tensorModel (g : H → EReal) (p : ℕ) (M : ℝ) (x y : H) : ℝ :=
  highOrderTaylorPoly (fun w ↦ (g w).toReal) p x y +
    (M / ((p + 1).factorial : ℝ)) * ‖y - x‖ ^ (p + 1)

/-- Explicit defining formula for `tensorModel`. -/
theorem tensorModel_def (g : H → EReal) (p : ℕ) (M : ℝ) (x y : H) :
    tensorModel g p M x y =
      highOrderTaylorPoly (fun w ↦ (g w).toReal) p x y +
        (M / ((p + 1).factorial : ℝ)) * ‖y - x‖ ^ (p + 1) := by rfl

@[simp, grind =]
theorem tensorModel_self (g : H → EReal) (p : ℕ) (M : ℝ) (x : H) :
    tensorModel g p M x x = (g x).toReal := by
  rw [tensorModel_def, highOrderTaylorPoly_self, sub_self, norm_zero,
    zero_pow (Nat.succ_ne_zero p), mul_zero, add_zero]

/-- For `1 ≤ p`, `tensorModel g p M x y` coincides with
`regularizedTaylorModel (fun w ↦ (g w).toReal) p (M / p) x y`. -/
theorem tensorModel_eq_regularizedTaylorModel (g : H → EReal) {p : ℕ} (hp : 1 ≤ p) (M : ℝ)
    (x y : H) :
    tensorModel g p M x y =
      regularizedTaylorModel (fun w ↦ (g w).toReal) p (M / (p : ℝ)) x y := by
  rw [tensorModel_def, regularizedTaylorModel_def]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  rw [mul_div_cancel₀ M hp_ne]

end NormedModel

section HilbertModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For `1 ≤ p` and `ContDiffAt ℝ p (fun w ↦ (g w).toReal) x`, the regularized $p$-th order
Taylor model `tensorModel g p M x` has explicit Hilbert gradient
`gradient (highOrderTaylorPoly (fun w ↦ (g w).toReal) p x) y +
  (M / p! * ‖y - x‖ ^ (p - 1)) • (y - x)` at every `y : H`. -/
theorem hasGradientAt_tensorModel {g : H → EReal} {p : ℕ} (hp : 1 ≤ p) (M : ℝ) {x : H}
    (hcd : ContDiffAt ℝ p (fun w ↦ (g w).toReal) x) (y : H) :
    HasGradientAt (tensorModel g p M x)
      (gradient (highOrderTaylorPoly (fun w ↦ (g w).toReal) p x) y +
        (M / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • (y - x)) y := by
  set φ : H → ℝ := fun w ↦ (g w).toReal
  have hpoly_diff : DifferentiableAt ℝ (highOrderTaylorPoly φ p x) y :=
    (hasFDerivAt_highOrderTaylorPoly hcd y).differentiableAt
  have hpoly_grad : HasFDerivAt (highOrderTaylorPoly φ p x)
      (innerSL ℝ (gradient (highOrderTaylorPoly φ p x) y)) y := by
    have hfd := hpoly_diff.hasGradientAt.hasFDerivAt
    have heq_clm : InnerProductSpace.toDual ℝ H (gradient (highOrderTaylorPoly φ p x) y) =
        innerSL ℝ (gradient (highOrderTaylorPoly φ p x) y) := by
      ext u
      rfl
    rwa [heq_clm] at hfd
  have hreg := hasFDerivAt_regularizedTaylorModel hp (M / (p : ℝ)) hpoly_grad
  have hfun_eq : tensorModel g p M x = regularizedTaylorModel φ p (M / (p : ℝ)) x := by
    ext w
    exact tensorModel_eq_regularizedTaylorModel g hp M x w
  have heq_f' :
      InnerProductSpace.toDual ℝ H
          (gradient (highOrderTaylorPoly φ p x) y +
            (M / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • (y - x)) =
        innerSL ℝ
          (gradient (highOrderTaylorPoly φ p x) y +
            (M / (p : ℝ) / ((p - 1).factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • (y - x)) := by
    have hcoeff : M / (p.factorial : ℝ) = M / (p : ℝ) / ((p - 1).factorial : ℝ) := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
      rw [show q + 1 - 1 = q from Nat.add_sub_cancel q 1, Nat.factorial_succ]
      push_cast
      have hq0 : (q.factorial : ℝ) ≠ 0 := by positivity
      have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hq0, hq1]
    rw [hcoeff]
    ext u
    rfl
  rwa [hfun_eq, hasGradientAt_iff_hasFDerivAt, heq_f']

/-- Explicit formula for `gradient (tensorModel g p M x) y` when `1 ≤ p` and
`ContDiffAt ℝ p (fun w ↦ (g w).toReal) x`. -/
theorem gradient_tensorModel_eq {g : H → EReal} {p : ℕ} (hp : 1 ≤ p) (M : ℝ) {x : H}
    (hcd : ContDiffAt ℝ p (fun w ↦ (g w).toReal) x) (y : H) :
    gradient (tensorModel g p M x) y =
      gradient (highOrderTaylorPoly (fun w ↦ (g w).toReal) p x) y +
        (M / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • (y - x) :=
  (hasGradientAt_tensorModel hp M hcd y).gradient

/-- Localized Nesterov gradient approximation bound on a convex domain `Ω`: if `1 ≤ p`, `0 ≤ M`,
`w ↦ (g w).toReal` is `C^p` at every point of `Ω`, and its $p$-th iterated Fréchet derivative is
`L_p`-Lipschitz on `Ω`, then for all `x, y ∈ Ω`,
`‖gradient (fun u ↦ (g u).toReal) y - gradient (tensorModel g p M x) y‖ ≤
  ((L_p + M) / p!) * ‖y - x‖ ^ p`. -/
theorem norm_gradient_sub_gradient_tensorModel_le {g : H → EReal} {Ω : Set H} {p : ℕ}
    (hp : 1 ≤ p) {L_p M : ℝ} (hM : 0 ≤ M) (hΩ_conv : Convex ℝ Ω)
    (hcd : ∀ w ∈ Ω, ContDiffAt ℝ p (fun u ↦ (g u).toReal) w)
    (hlip : ∀ x' ∈ Ω, ∀ y' ∈ Ω,
      ‖iteratedFDeriv ℝ p (fun u ↦ (g u).toReal) x' -
        iteratedFDeriv ℝ p (fun u ↦ (g u).toReal) y'‖ ≤ L_p * ‖x' - y'‖)
    {x y : H} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖gradient (fun u ↦ (g u).toReal) y - gradient (tensorModel g p M x) y‖ ≤
      ((L_p + M) / (p.factorial : ℝ)) * ‖y - x‖ ^ p := by
  set φ : H → ℝ := fun u ↦ (g u).toReal
  rw [gradient_tensorModel_eq hp M (hcd x hx) y, sub_add_eq_sub_sub]
  have htri := norm_sub_le (gradient φ y - gradient (highOrderTaylorPoly φ p x) y)
    ((M / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • (y - x))
  have hgrad_norm : ‖gradient φ y - gradient (highOrderTaylorPoly φ p x) y‖ =
      ‖fderiv ℝ φ y - fderiv ℝ (highOrderTaylorPoly φ p x) y‖ := by
    rw [← (InnerProductSpace.toDual ℝ H).norm_map
        (gradient φ y - gradient (highOrderTaylorPoly φ p x) y),
      map_sub, toDual_gradient, toDual_gradient]
  have hpoly_le : ‖gradient φ y - gradient (highOrderTaylorPoly φ p x) y‖ ≤
      (L_p / (p.factorial : ℝ)) * ‖y - x‖ ^ p := by
    rw [hgrad_norm]
    exact norm_fderiv_sub_fderiv_highOrderTaylorPoly_le_on hp hΩ_conv hcd hlip hx hy
  have hreg_eq : ‖(M / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • (y - x)‖ =
      (M / (p.factorial : ℝ)) * ‖y - x‖ ^ p := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, ← pow_succ,
      Nat.sub_add_cancel hp]
  calc
    ‖gradient φ y - gradient (highOrderTaylorPoly φ p x) y -
        (M / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • (y - x)‖
        ≤ (L_p / (p.factorial : ℝ)) * ‖y - x‖ ^ p +
            (M / (p.factorial : ℝ)) * ‖y - x‖ ^ p := by
          linarith [htri, hpoly_le, hreg_eq]
    _ = ((L_p + M) / (p.factorial : ℝ)) * ‖y - x‖ ^ p := by ring

end HilbertModel

end TensorModel

/-! ### Relative-error approximate tensor solutions and HPE reduction -/

section ApproxTensorSol

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Relative-error `σ_hat`-approximate tensor subproblem solution `(y, u, ε)` at `(x, lam)`:
`0 ≤ σ_hat`, `0 < lam`, `0 ≤ ε`, `u ∈ ∂_ε f(y)`, and
`‖lam • (u + gradient (tensorModel g p M (Metric.nearestPointProj Ω x)) y) + y - x‖ ^ 2 /
  (1 + lam * μ) + 2 * lam * ε ≤ σ_hat ^ 2 * ‖y - x‖ ^ 2`. -/
def IsApproxTensorSol (f g : H → EReal) (Ω : Set H) (p : ℕ) (μ M σ_hat : ℝ) (x : H) (lam : ℝ)
    (y u : H) (ε : ℝ) : Prop :=
  0 ≤ σ_hat ∧ 0 < lam ∧ 0 ≤ ε ∧
    u ∈ TauCeti.epsSubdifferential (innerₗ H) f ε y ∧
    ‖lam • (u + gradient (tensorModel g p M (Metric.nearestPointProj Ω x)) y) + y - x‖ ^ 2 /
        (1 + lam * μ) + 2 * lam * ε ≤ σ_hat ^ 2 * ‖y - x‖ ^ 2

/-- Explicit defining formula for `IsApproxTensorSol`. -/
theorem isApproxTensorSol_def (f g : H → EReal) (Ω : Set H) (p : ℕ) (μ M σ_hat : ℝ) (x : H)
    (lam : ℝ) (y u : H) (ε : ℝ) :
    IsApproxTensorSol f g Ω p μ M σ_hat x lam y u ε ↔
      0 ≤ σ_hat ∧ 0 < lam ∧ 0 ≤ ε ∧
        u ∈ TauCeti.epsSubdifferential (innerₗ H) f ε y ∧
        ‖lam • (u + gradient (tensorModel g p M (Metric.nearestPointProj Ω x)) y) + y - x‖ ^ 2 /
            (1 + lam * μ) + 2 * lam * ε ≤ σ_hat ^ 2 * ‖y - x‖ ^ 2 := Iff.rfl

@[simp, grind =]
theorem isApproxTensorSol_iff {f g : H → EReal} {Ω : Set H} {p : ℕ} {μ M σ_hat : ℝ} {x : H}
    {lam : ℝ} {y u : H} {ε : ℝ} :
    IsApproxTensorSol f g Ω p μ M σ_hat x lam y u ε ↔
      0 ≤ σ_hat ∧ 0 < lam ∧ 0 ≤ ε ∧
        u ∈ TauCeti.epsSubdifferential (innerₗ H) f ε y ∧
        ‖lam • (u + gradient (tensorModel g p M (Metric.nearestPointProj Ω x)) y) + y - x‖ ^ 2 /
            (1 + lam * μ) + 2 * lam * ε ≤ σ_hat ^ 2 * ‖y - x‖ ^ 2 := Iff.rfl

namespace IsApproxTensorSol

variable {f g : H → EReal} {Ω : Set H} {p : ℕ} {μ M σ_hat : ℝ} {x : H} {lam : ℝ} {y u : H} {ε : ℝ}

/-- Nonnegativity `0 ≤ σ_hat` of the tensor subproblem relative-error tolerance. -/
theorem sigma_hat_nonneg (hsol : IsApproxTensorSol f g Ω p μ M σ_hat x lam y u ε) : 0 ≤ σ_hat :=
  hsol.1

/-- Strict positivity `0 < lam` of the proximal step size in `IsApproxTensorSol`. -/
theorem lam_pos (hsol : IsApproxTensorSol f g Ω p μ M σ_hat x lam y u ε) : 0 < lam := hsol.2.1

/-- Nonnegativity `0 ≤ ε` of the approximate subdifferential tolerance in `IsApproxTensorSol`. -/
theorem eps_nonneg (hsol : IsApproxTensorSol f g Ω p μ M σ_hat x lam y u ε) : 0 ≤ ε := hsol.2.2.1

/-- Approximate subdifferential membership `u ∈ ∂_ε f(y)` in `IsApproxTensorSol`. -/
theorem u_mem (hsol : IsApproxTensorSol f g Ω p μ M σ_hat x lam y u ε) :
    u ∈ TauCeti.epsSubdifferential (innerₗ H) f ε y := hsol.2.2.2.1

/-- Relative-error tensor residual inequality in `IsApproxTensorSol`. -/
theorem rel_err_le (hsol : IsApproxTensorSol f g Ω p μ M σ_hat x lam y u ε) :
    ‖lam • (u + gradient (tensorModel g p M (Metric.nearestPointProj Ω x)) y) + y - x‖ ^ 2 /
        (1 + lam * μ) + 2 * lam * ε ≤ σ_hat ^ 2 * ‖y - x‖ ^ 2 := hsol.2.2.2.2

/-- Finiteness `f y ≠ ⊤` at the approximate tensor solution point `y`. -/
theorem f_y_ne_top (hsol : IsApproxTensorSol f g Ω p μ M σ_hat x lam y u ε) : f y ≠ ⊤ :=
  TauCeti.ne_top_of_mem_epsSubdifferential (innerₗ H) hsol.u_mem

end IsApproxTensorSol

/-- At `σ_hat = 0` and `0 ≤ μ`, `(y, u, ε)` is an `IsApproxTensorSol` at `(x, lam)` if and only if
`0 < lam`, `ε = 0`, `u ∈ ∂f(y)`, and
`lam • (u + gradient (tensorModel g p M (Metric.nearestPointProj Ω x)) y) + y - x = 0`. -/
theorem isApproxTensorSol_zero_iff {f g : H → EReal} {Ω : Set H} {p : ℕ} {μ M : ℝ} (hμ : 0 ≤ μ)
    {x : H} {lam : ℝ} {y u : H} {ε : ℝ} :
    IsApproxTensorSol f g Ω p μ M 0 x lam y u ε ↔
      0 < lam ∧ ε = 0 ∧ u ∈ TauCeti.subdifferential (innerₗ H) f y ∧
        lam • (u + gradient (tensorModel g p M (Metric.nearestPointProj Ω x)) y) + y - x = 0 := by
  rw [isApproxTensorSol_def]
  set r : H := lam • (u + gradient (tensorModel g p M (Metric.nearestPointProj Ω x)) y) + y - x
  constructor
  · rintro ⟨-, hlam, hε, hu, hrel⟩
    rw [zero_pow two_ne_zero, zero_mul] at hrel
    have hden : 0 < 1 + lam * μ := by linarith [mul_nonneg hlam.le hμ]
    have hdiv_nonneg : 0 ≤ ‖r‖ ^ 2 / (1 + lam * μ) := div_nonneg (sq_nonneg _) hden.le
    have h2_nonneg : 0 ≤ 2 * lam * ε := by positivity
    have hε0 : ε = 0 := by nlinarith
    have hdiv0 : ‖r‖ ^ 2 / (1 + lam * μ) = 0 := by linarith
    have hsq0 : ‖r‖ ^ 2 = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hden.ne'
    have hr0 : r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    subst hε0
    rw [TauCeti.epsSubdifferential_zero] at hu
    exact ⟨hlam, rfl, hu, hr0⟩
  · rintro ⟨hlam, rfl, hu, hr0⟩
    refine ⟨le_rfl, hlam, le_rfl, ?_, ?_⟩
    · rwa [TauCeti.epsSubdifferential_zero]
    · rw [hr0, norm_zero]
      simp

/-- Given a `σ_hat`-approximate tensor subproblem solution `(y, u, ε)` at `(x, lam)`, setting
`v = u + gradient (fun w ↦ (g w).toReal) y` and
`σ = lam * (L_p + M) * ‖y - x‖ ^ (p - 1) / (p! * √(1 + lam * μ)) + σ_hat` yields
`v ∈ ∂_ε f(y) + {∇g(y)}`, `v ∈ ∂_ε f(y) + ∂g(y)`, and the HPE relative-error bound
`‖lam • v + y - x‖ ^ 2 / (1 + lam * μ) + 2 * lam * ε ≤ σ ^ 2 * ‖y - x‖ ^ 2`. -/
theorem IsApproxTensorSol.v_mem_and_rel_err {f g : H → EReal} {Ω : Set H} {p : ℕ}
    {μ L_p M σ_hat : ℝ} {x : H} {lam : ℝ} {y u : H} {ε : ℝ}
    (hsol : IsApproxTensorSol f g Ω p μ M σ_hat x lam y u ε)
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {q : H × ℝ | f q.1 ≤ ↑q.2})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ ↑q.2})
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_dom : {w : H | (TauCeti.subdifferential (innerₗ H) f w).Nonempty} ⊆ Ω)
    (hp : 1 ≤ p) (hμ : 0 ≤ μ) (hLp : 0 ≤ L_p) (hM : 0 ≤ M)
    (hg_fin : ∀ w ∈ Ω, ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤)
    (hg_cd : ∀ w ∈ Ω, ContDiffAt ℝ p (fun w' ↦ (g w').toReal) w)
    (hg_lip : ∀ x' ∈ Ω, ∀ y' ∈ Ω,
      ‖iteratedFDeriv ℝ p (fun w' ↦ (g w').toReal) x' -
        iteratedFDeriv ℝ p (fun w' ↦ (g w').toReal) y'‖ ≤ L_p * ‖x' - y'‖) :
    let v : H := u + gradient (fun w ↦ (g w).toReal) y
    let σ : ℝ :=
      lam * (L_p + M) * ‖y - x‖ ^ (p - 1) /
        ((p.factorial : ℝ) * Real.sqrt (1 + lam * μ)) + σ_hat
    v ∈ TauCeti.epsSubdifferential (innerₗ H) f ε y + {gradient (fun w ↦ (g w).toReal) y} ∧
      v ∈ TauCeti.epsSubdifferential (innerₗ H) f ε y + TauCeti.subdifferential (innerₗ H) g y ∧
      ‖lam • v + y - x‖ ^ 2 / (1 + lam * μ) + 2 * lam * ε ≤ σ ^ 2 * ‖y - x‖ ^ 2 := by
  dsimp only
  set φ : H → ℝ := fun w ↦ (g w).toReal
  set v : H := u + gradient φ y
  set s : ℝ := Real.sqrt (1 + lam * μ)
  set σ : ℝ := lam * (L_p + M) * ‖y - x‖ ^ (p - 1) / ((p.factorial : ℝ) * s) + σ_hat
  have hlam : 0 < lam := hsol.lam_pos
  have hε : 0 ≤ ε := hsol.eps_nonneg
  have hσ_hat : 0 ≤ σ_hat := hsol.sigma_hat_nonneg
  have hu : u ∈ TauCeti.epsSubdifferential (innerₗ H) f ε y := hsol.u_mem
  have hy_cl : y ∈ closure {w : H | (TauCeti.subdifferential (innerₗ H) f w).Nonempty} :=
    TauCeti.subset_closure_dom_subdifferential_innerₗ hf_prop hf_lsc hf_conv hsol.f_y_ne_top
  have hy_Ω : y ∈ Ω := closure_minimal hΩ_dom hΩ_closed hy_cl
  have hΩ_ne : Ω.Nonempty := ⟨y, hy_Ω⟩
  set z : H := Metric.nearestPointProj Ω x
  have hz_Ω : z ∈ Ω := nearestPointProj_mem_of_isClosed_convex hΩ_ne hΩ_closed hΩ_conv x
  have hyz_le : ‖y - z‖ ≤ ‖y - x‖ :=
    norm_sub_nearestPointProj_le hΩ_ne hΩ_closed hΩ_conv x hy_Ω
  have hy_diff : DifferentiableAt ℝ φ y :=
    (hg_cd y hy_Ω).differentiableAt (by exact_mod_cast (Nat.ne_of_gt hp))
  have hgrad_mem : gradient φ y ∈ TauCeti.subdifferential (innerₗ H) g y :=
    gradient_toReal_mem_subdifferential hg_bot hg_conv (hg_fin y hy_Ω) hy_diff
  refine ⟨Set.add_mem_add hu (Set.mem_singleton _), Set.add_mem_add hu hgrad_mem, ?_⟩
  set r_z : H := lam • (u + gradient (tensorModel g p M z) y) + y - x
  have hv_decomp :
      lam • v + y - x = r_z + lam • (gradient φ y - gradient (tensorModel g p M z) y) := by
    simp only [v, r_z, smul_add, smul_sub]
    abel
  have herr_z : ‖gradient φ y - gradient (tensorModel g p M z) y‖ ≤
      ((L_p + M) / (p.factorial : ℝ)) * ‖y - z‖ ^ p :=
    norm_gradient_sub_gradient_tensorModel_le hp hM hΩ_conv hg_cd hg_lip hz_Ω hy_Ω
  have hLM_nonneg : 0 ≤ L_p + M := add_nonneg hLp hM
  have hcoeff_nonneg : 0 ≤ (L_p + M) / (p.factorial : ℝ) :=
    div_nonneg hLM_nonneg (Nat.cast_nonneg _)
  have herr_x : ‖gradient φ y - gradient (tensorModel g p M z) y‖ ≤
      ((L_p + M) / (p.factorial : ℝ)) * ‖y - x‖ ^ p :=
    herr_z.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyz_le p)
      hcoeff_nonneg)
  have hnorm_v : ‖lam • v + y - x‖ ≤
      ‖r_z‖ + lam * (((L_p + M) / (p.factorial : ℝ)) * ‖y - x‖ ^ p) := by
    rw [hv_decomp]
    calc
      ‖r_z + lam • (gradient φ y - gradient (tensorModel g p M z) y)‖
          ≤ ‖r_z‖ + ‖lam • (gradient φ y - gradient (tensorModel g p M z) y)‖ := norm_add_le _ _
      _ = ‖r_z‖ + lam * ‖gradient φ y - gradient (tensorModel g p M z) y‖ := by
          rw [norm_smul, Real.norm_of_nonneg hlam.le]
      _ ≤ ‖r_z‖ + lam * (((L_p + M) / (p.factorial : ℝ)) * ‖y - x‖ ^ p) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left herr_x hlam.le)
  have hden_pos : 0 < 1 + lam * μ := by linarith [mul_nonneg hlam.le hμ]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hden_pos
  have hs_sq : s ^ 2 = 1 + lam * μ := Real.sq_sqrt hden_pos.le
  set a : ℝ := ‖r_z‖ / s
  set b : ℝ := lam * (L_p + M) * ‖y - x‖ ^ p / ((p.factorial : ℝ) * s)
  set c : ℝ := 2 * lam * ε
  have ha : 0 ≤ a := div_nonneg (norm_nonneg _) hs_pos.le
  have hb : 0 ≤ b := div_nonneg (mul_nonneg (mul_nonneg hlam.le hLM_nonneg)
    (pow_nonneg (norm_nonneg _) _)) (mul_nonneg (Nat.cast_nonneg _) hs_pos.le)
  have hc : 0 ≤ c := by positivity
  have hfac_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hab_eq : (a + b) ^ 2 =
      (‖r_z‖ + lam * (((L_p + M) / (p.factorial : ℝ)) * ‖y - x‖ ^ p)) ^ 2 / (1 + lam * μ) := by
    rw [← hs_sq]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    simp only [a, b]
    field_simp [hs_ne, hfac_ne]
  have hlhs_le : ‖lam • v + y - x‖ ^ 2 / (1 + lam * μ) + 2 * lam * ε ≤ (a + b) ^ 2 + c := by
    rw [hab_eq]
    refine add_le_add ?_ le_rfl
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm_v 2) hden_pos.le
  have hac_eq : a ^ 2 + c = ‖r_z‖ ^ 2 / (1 + lam * μ) + 2 * lam * ε := by
    simp only [a, c, div_pow, hs_sq]
  have hsqrt_le : Real.sqrt (a ^ 2 + c) ≤ σ_hat * ‖y - x‖ := by
    calc
      Real.sqrt (a ^ 2 + c)
          ≤ Real.sqrt (σ_hat ^ 2 * ‖y - x‖ ^ 2) := by
            rw [hac_eq]
            exact Real.sqrt_le_sqrt hsol.rel_err_le
      _ = Real.sqrt ((σ_hat * ‖y - x‖) ^ 2) := by rw [mul_pow]
      _ = σ_hat * ‖y - x‖ := Real.sqrt_sq (mul_nonneg hσ_hat (norm_nonneg _))
  have hb_sigma : b + σ_hat * ‖y - x‖ = σ * ‖y - x‖ := by
    simp only [b, σ]
    have hpow : ‖y - x‖ ^ p = ‖y - x‖ ^ (p - 1) * ‖y - x‖ := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    rw [hpow]
    ring
  calc
    ‖lam • v + y - x‖ ^ 2 / (1 + lam * μ) + 2 * lam * ε
        ≤ (a + b) ^ 2 + c := hlhs_le
    _ ≤ (b + Real.sqrt (a ^ 2 + c)) ^ 2 := sq_add_le_sq_add_sqrt ha hb hc
    _ ≤ (b + σ_hat * ‖y - x‖) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg hb (Real.sqrt_nonneg _)) (add_le_add le_rfl hsqrt_le) 2
    _ = (σ * ‖y - x‖) ^ 2 := by rw [hb_sigma]
    _ = σ ^ 2 * ‖y - x‖ ^ 2 := mul_pow σ ‖y - x‖ 2

end ApproxTensorSol

/-! ### Auxiliary anchor curve `τ(λ)` for bisection / line search -/

section TauCurve

/-- Auxiliary convex-combination curve
`τ(lam) = (strongAHPEStepA μ A lam - μ * A * lam) / (A + strongAHPEStepA μ A lam)`
parameterizing the search ray `y + τ(lam) • (x - y)` in strongly convex accelerated tensor
methods. -/
noncomputable def strongAHPETauCurve (μ A lam : ℝ) : ℝ :=
  (strongAHPEStepA μ A lam - μ * A * lam) / (A + strongAHPEStepA μ A lam)

/-- Explicit defining formula for `strongAHPETauCurve`. -/
theorem strongAHPETauCurve_def (μ A lam : ℝ) :
    strongAHPETauCurve μ A lam =
      (strongAHPEStepA μ A lam - μ * A * lam) / (A + strongAHPEStepA μ A lam) := by rfl

/-- For `0 ≤ μ`, `0 ≤ A`, and `0 < lam`, `0 < strongAHPETauCurve μ A lam`. -/
theorem strongAHPETauCurve_pos {μ A lam : ℝ} (hμ : 0 ≤ μ) (hA : 0 ≤ A) (hlam : 0 < lam) :
    0 < strongAHPETauCurve μ A lam := by
  rw [strongAHPETauCurve_def]
  exact div_pos (strongAHPEStepA_sub_mu_mul_pos hμ hA hlam)
    (by linarith [strongAHPEStepA_pos hμ hA hlam])

/-- For `0 ≤ μ`, `0 ≤ A`, and `0 < lam`, `strongAHPETauCurve μ A lam ≤ 1`. -/
theorem strongAHPETauCurve_le_one {μ A lam : ℝ} (hμ : 0 ≤ μ) (hA : 0 ≤ A) (hlam : 0 < lam) :
    strongAHPETauCurve μ A lam ≤ 1 := by
  rw [strongAHPETauCurve_def]
  have hden : 0 < A + strongAHPEStepA μ A lam := by
    linarith [strongAHPEStepA_pos hμ hA hlam]
  rw [div_le_one hden]
  linarith [mul_nonneg (mul_nonneg hμ hA) hlam.le]

/-- At `A = 0` and `0 < lam`, `strongAHPETauCurve μ 0 lam = 1`. -/
theorem strongAHPETauCurve_zero_left (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    strongAHPETauCurve μ 0 lam = 1 := by
  rw [strongAHPETauCurve_def, strongAHPEStepA_zero_left μ hlam.le, mul_zero, zero_mul, sub_zero,
    zero_add, div_self hlam.ne']

/-- Ray parameterization of the strongly convex A-HPE auxiliary anchor: for `0 ≤ μ`, `0 ≤ A`,
and `0 < lam`,
`strongAHPETildeX μ A (strongAHPEStepA μ A lam) lam x y =
  y + strongAHPETauCurve μ A lam • (x - y)`. -/
theorem strongAHPETildeX_eq_add_tau_smul {H : Type*} [AddCommGroup H] [Module ℝ H]
    {μ A lam : ℝ} (hμ : 0 ≤ μ) (hA : 0 ≤ A) (hlam : 0 < lam) (x y : H) :
    strongAHPETildeX μ A (strongAHPEStepA μ A lam) lam x y =
      y + strongAHPETauCurve μ A lam • (x - y) := by
  rw [strongAHPETildeX_def, strongAHPETauCurve_def]
  set a : ℝ := strongAHPEStepA μ A lam
  have hden : 0 < A + a := by linarith [strongAHPEStepA_pos hμ hA hlam]
  have h1 : (A + μ * A * lam) / (A + a) = 1 - (a - μ * A * lam) / (A + a) := by
    rw [one_sub_div hden.ne']
    congr 1
    ring
  rw [h1, sub_smul, one_smul, smul_sub]
  abel

private lemma strongAHPETauCurve_eq_inv_sqrt_form {μ A w : ℝ} (hμ : 0 ≤ μ) (hA : 0 ≤ A)
    (hw : 0 < w) :
    strongAHPETauCurve μ A w =
      2 * (1 + μ * A) /
        ((1 + 2 * μ * A) +
          Real.sqrt ((1 + 2 * μ * A) ^ 2 + 4 * (1 + μ * A) * A / w)) := by
  set a : ℝ := strongAHPEStepA μ A w
  set c : ℝ := 1 + 2 * μ * A
  set B : ℝ := 4 * (1 + μ * A) * A
  have ha_pos : 0 < a := strongAHPEStepA_pos hμ hA hw
  have hden_pos : 0 < A + a := by linarith
  have hquad := strongAHPEStepA_quadratic_eq hμ hA hw.le
  have htau_ratio : strongAHPETauCurve μ A w = w * (1 + μ * A) / a := by
    rw [strongAHPETauCurve_def, div_eq_div_iff hden_pos.ne' ha_pos.ne']
    change (a - μ * A * w) * a = w * (1 + μ * A) * (A + a)
    linear_combination hquad
  have hrad_eq : c ^ 2 * w ^ 2 + B * w = w ^ 2 * (c ^ 2 + B / w) := by
    field_simp [hw.ne']
  have ha_eq : a = w * (c + Real.sqrt (c ^ 2 + B / w)) / 2 := by
    rw [show a = (c * w + Real.sqrt (c ^ 2 * w ^ 2 + B * w)) / 2 from strongAHPEStepA_def μ A w,
      hrad_eq, Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw.le]
    ring
  have hc_pos : 0 < c := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  have hS_nonneg : 0 ≤ Real.sqrt (c ^ 2 + B / w) := Real.sqrt_nonneg _
  have hcS_pos : 0 < c + Real.sqrt (c ^ 2 + B / w) := by linarith
  rw [htau_ratio, ha_eq]
  field_simp [hw.ne', hcS_pos.ne']

/-- For `0 ≤ μ` and `0 ≤ A`, the curve `strongAHPETauCurve μ A` is monotone (nondecreasing) on
`(0, ∞)`. -/
theorem monotoneOn_strongAHPETauCurve {μ A : ℝ} (hμ : 0 ≤ μ) (hA : 0 ≤ A) :
    MonotoneOn (strongAHPETauCurve μ A) (Set.Ioi 0) := by
  intro w₁ hw₁ w₂ hw₂ hw₁₂
  have hw₁_pos : 0 < w₁ := hw₁
  have hw₂_pos : 0 < w₂ := hw₂
  rw [strongAHPETauCurve_eq_inv_sqrt_form hμ hA hw₁_pos,
    strongAHPETauCurve_eq_inv_sqrt_form hμ hA hw₂_pos]
  set c : ℝ := 1 + 2 * μ * A
  set B : ℝ := 4 * (1 + μ * A) * A
  have hc_pos : 0 < c := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  have hdiv_le : B / w₂ ≤ B / w₁ := div_le_div_of_nonneg_left hB_nonneg hw₁_pos hw₁₂
  have hsqrt_le : Real.sqrt (c ^ 2 + B / w₂) ≤ Real.sqrt (c ^ 2 + B / w₁) :=
    Real.sqrt_le_sqrt (add_le_add le_rfl hdiv_le)
  have hden2_pos : 0 < c + Real.sqrt (c ^ 2 + B / w₂) :=
    add_pos_of_pos_of_nonneg hc_pos (Real.sqrt_nonneg _)
  exact div_le_div_of_nonneg_left (by positivity) hden2_pos (add_le_add le_rfl hsqrt_le)

/-- For `0 ≤ μ`, `0 ≤ A`, and `0 < lam`, `strongAHPETauCurve μ A` is differentiable at `lam` and
satisfies `deriv (strongAHPETauCurve μ A) lam ≤ 1 / lam`. -/
theorem deriv_strongAHPETauCurve_le_inv {μ A lam : ℝ} (hμ : 0 ≤ μ) (hA : 0 ≤ A) (hlam : 0 < lam) :
    DifferentiableAt ℝ (strongAHPETauCurve μ A) lam ∧
      deriv (strongAHPETauCurve μ A) lam ≤ 1 / lam := by
  set c : ℝ := 1 + 2 * μ * A
  set B : ℝ := 4 * (1 + μ * A) * A
  set R : ℝ → ℝ := fun w ↦ c ^ 2 + B / w
  set S : ℝ → ℝ := fun w ↦ Real.sqrt (R w)
  set ψ : ℝ → ℝ := fun w ↦ 2 * (1 + μ * A) / (c + S w)
  have hc_pos : 0 < c := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  have hR_pos : 0 < R lam := add_pos_of_pos_of_nonneg (sq_pos_of_pos hc_pos)
    (div_nonneg hB_nonneg hlam.le)
  have hS_pos : 0 < S lam := Real.sqrt_pos.mpr hR_pos
  have hcS_pos : 0 < c + S lam := add_pos hc_pos hS_pos
  have hev : strongAHPETauCurve μ A =ᶠ[𝓝 lam] ψ := by
    filter_upwards [isOpen_Ioi.mem_nhds hlam] with w hw
    exact strongAHPETauCurve_eq_inv_sqrt_form hμ hA hw
  have hR_deriv : HasDerivAt R (-(B / lam ^ 2)) lam := by
    have hinv : HasDerivAt (fun w : ℝ ↦ B * w⁻¹) (B * -(lam ^ 2)⁻¹) lam :=
      (hasDerivAt_inv hlam.ne').const_mul B
    have hdiv : HasDerivAt (fun w : ℝ ↦ B / w) (-(B / lam ^ 2)) lam := by
      simpa [div_eq_mul_inv, mul_neg] using hinv
    simpa [R] using hdiv.const_add (c ^ 2)
  have hS_deriv : HasDerivAt S (-(B / lam ^ 2) / (2 * S lam)) lam :=
    hR_deriv.sqrt hR_pos.ne'
  have hcS_deriv : HasDerivAt (fun w : ℝ ↦ c + S w) (-(B / lam ^ 2) / (2 * S lam)) lam := by
    simpa using hS_deriv.const_add c
  have hψ_deriv : HasDerivAt ψ
      ((2 * (1 + μ * A)) * (-((-(B / lam ^ 2) / (2 * S lam)) / (c + S lam) ^ 2))) lam := by
    have hinv := hcS_deriv.inv hcS_pos.ne'
    simpa [ψ, div_eq_mul_inv] using hinv.const_mul (2 * (1 + μ * A))
  have htau_deriv : HasDerivAt (strongAHPETauCurve μ A)
      ((2 * (1 + μ * A)) * (-((-(B / lam ^ 2) / (2 * S lam)) / (c + S lam) ^ 2))) lam :=
    hψ_deriv.congr_of_eventuallyEq hev
  refine ⟨htau_deriv.differentiableAt, ?_⟩
  rw [htau_deriv.deriv]
  have hS_sq : S lam ^ 2 = c ^ 2 + B / lam := Real.sq_sqrt hR_pos.le
  have hB_div : B / lam = (S lam - c) * (c + S lam) := by
    linarith [show (S lam - c) * (c + S lam) = S lam ^ 2 - c ^ 2 by ring]
  have hS_ge_c : c ≤ S lam := by
    rw [← Real.sqrt_sq hc_pos.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (div_nonneg hB_nonneg hlam.le))
  have hsimp : (2 * (1 + μ * A)) * (-((-(B / lam ^ 2) / (2 * S lam)) / (c + S lam) ^ 2)) =
      ((1 + μ * A) * (S lam - c)) / (lam * S lam * (c + S lam)) := by
    have hB_lam2 : B / lam ^ 2 = (B / lam) / lam := by rw [sq, div_div]
    rw [hB_lam2, hB_div]
    field_simp [hlam.ne', hS_pos.ne', hcS_pos.ne']
  rw [hsimp, div_le_div_iff₀ (mul_pos (mul_pos hlam hS_pos) hcS_pos) hlam]
  have h1_le_S : 1 + μ * A ≤ S lam := by
    have h1_le_c : 1 + μ * A ≤ c := by simp only [c]; linarith [mul_nonneg hμ hA]
    exact h1_le_c.trans hS_ge_c
  have hSc_nonneg : 0 ≤ S lam - c := sub_nonneg.mpr hS_ge_c
  have hsub_le_add : S lam - c ≤ c + S lam := by linarith
  have hprod_le : (1 + μ * A) * (S lam - c) ≤ S lam * (c + S lam) :=
    mul_le_mul h1_le_S hsub_le_add hSc_nonneg hS_pos.le
  have hmul := mul_le_mul_of_nonneg_right hprod_le hlam.le
  linarith

end TauCurve

end Papers.arxiv_2102_02045

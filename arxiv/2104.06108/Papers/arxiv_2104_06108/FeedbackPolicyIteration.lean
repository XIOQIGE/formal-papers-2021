module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Leon Sallandt, Reinhold
   Schneider, "Approximating Optimal feedback Controllers of Finite Horizon Control Problems
   Using Hierarchical Tensor Formats", arXiv:2104.06108, https://arxiv.org/abs/2104.06108, DOI:
   https://doi.org/10.1137/21m1412190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2104_06108.ClosedLoopControl

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optimal Feedback Synthesis, Pontryagin Bridge, and Local Policy Iteration

This module formalizes the explicit optimal feedback control law
$\alpha^*(t, x) = -\frac{1}{2} R(t)^{-1} g(t, x)^* \nabla_x v^*(t, x)$ with pointwise quadratic
Hamiltonian completion of squares and classical $C^1$ Hamilton–Jacobi–Bellman verification, the
Pontryagin Maximum Principle co-state and open-loop initial-control sensitivity bridge, and
continuous-space local policy iteration with linear time interpolation and Howard policy
improvement under standard Lean axioms for Section 2, Section 3, Section 4, and Section 6 of
Oster, Sallandt, and Schneider (`arXiv:2104.06108`).

## Main declarations

* `optimalFeedbackLaw`, `optimalSpatialFeedback`, `hamiltonian_eq_optimalFeedbackLaw_add_quad`,
  `fderiv_hamiltonian_unique_min_iff`, `bolzaStageCost_eq_add_integral_hjb_defect`,
  `policyStageCost_optimalFeedbackLaw_eq_optimalValueFun`.
* `pontryaginOptimalControl`, `pontryaginHamiltonian_unique_min_iff`,
  `pontryaginOptimalControl_eq_optimalFeedbackLaw`, `openLoopOptimal_init_eq_optimalFeedbackLaw`.
* `localPolicyEval`, `localBellmanValue_le_localPolicyEval`, `localPolicyEval_eq_localBellmanValue`,
  `policyIterInterpolatedValue`, `policyIterGreedyUpdate`, `localPolicyIterationSeq`,
  `policyStageCost_optimalFeedbackLaw_add_integral_eq`, `localPolicyEval_optimalFeedbackLaw_le`,
  `strict_policy_improvement_integrator_euclidean_fin2`.

## Source correspondence

* `main.tex` (`arXiv:2104.06108`):
  - `\label{thm:optimality_condition}` (Theorem 3, lines 430–436): `optimalFeedbackLaw`,
    `hamiltonian_eq_optimalFeedbackLaw_add_quad`,
    `policyStageCost_optimalFeedbackLaw_eq_optimalValueFun`.
  - Section 3 PMP bridge (lines 453–463) and Section 6 Eq. (999) (lines 998–1000):
    `pontryaginOptimalControl`, `pontryaginHamiltonian_unique_min_iff`,
    `openLoopOptimal_init_eq_optimalFeedbackLaw`.
  - Section 4 `\label{sect:polit}`, `\label{eq:pol_it_time}`
    (Algorithm 2, lines 498–556): `localPolicyEval`, `policyIterInterpolatedValue`,
    `policyIterGreedyUpdate`, `localPolicyIterationSeq`, `localPolicyEval_optimalFeedbackLaw_le`.

## Formalization notes

None in this module (in Algorithm 2 line 540, `B(t)^{-1}` denotes $R(t)^{-1}$ matching Theorem 3
line 433).
-/

public section

namespace Papers.arxiv_2104_06108

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Optimal Feedback Control Law, Completion of Squares, and Classical HJB Verification -/

section OptimalFeedbackAndVerification
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Explicit optimal feedback control law
$\alpha^*(t, x) = -\frac{1}{2} R(t)^{-1} g(t, x)^* \nabla_x v(t, x)$. -/
noncomputable def optimalFeedbackLaw (g : ℝ → E → (U →L[ℝ] E)) (R : ℝ → (U →L[ℝ] U))
    (v : ℝ → E → ℝ) (t : ℝ) (x : E) : U :=
  -(1 / 2 : ℝ) • clmInv (R t) ((g t x).adjoint (gradient (v t) x))
/-- Function-level unfolding of `optimalFeedbackLaw`. -/
theorem optimalFeedbackLaw_def (g : ℝ → E → (U →L[ℝ] E)) (R : ℝ → (U →L[ℝ] U)) (v : ℝ → E → ℝ) :
    optimalFeedbackLaw g R v =
      fun t x ↦ -(1 / 2 : ℝ) • clmInv (R t) ((g t x).adjoint (gradient (v t) x)) := by rfl
@[simp, grind =]
theorem optimalFeedbackLaw_apply (g : ℝ → E → (U →L[ℝ] E)) (R : ℝ → (U →L[ℝ] U))
    (v : ℝ → E → ℝ) (t : ℝ) (x : E) : optimalFeedbackLaw g R v t x =
      -(1 / 2 : ℝ) • clmInv (R t) ((g t x).adjoint (gradient (v t) x)) := by rfl

/-- Spatial feedback operator $-\frac{1}{2} R_t^{-1} g_t(x)^* \nabla w(x)$ at a fixed time slice. -/
noncomputable def optimalSpatialFeedback (g_t : E → (U →L[ℝ] E)) (R_t : U →L[ℝ] U)
    (w : E → ℝ) (x : E) : U := -(1 / 2 : ℝ) • clmInv R_t ((g_t x).adjoint (gradient w x))
/-- Function-level unfolding of `optimalSpatialFeedback`. -/
theorem optimalSpatialFeedback_def (g_t : E → (U →L[ℝ] E)) (R_t : U →L[ℝ] U) (w : E → ℝ) :
    optimalSpatialFeedback g_t R_t w =
      fun x ↦ -(1 / 2 : ℝ) • clmInv R_t ((g_t x).adjoint (gradient w x)) := by rfl
@[simp, grind =]
theorem optimalSpatialFeedback_apply (g_t : E → (U →L[ℝ] E)) (R_t : U →L[ℝ] U)
    (w : E → ℝ) (x : E) : optimalSpatialFeedback g_t R_t w x =
      -(1 / 2 : ℝ) • clmInv R_t ((g_t x).adjoint (gradient w x)) := by rfl

/-- Pontryagin co-state optimal control map
$u^*(t, y, \lambda) = -\frac{1}{2} R(t)^{-1} g(t, y)^* \lambda$. -/
noncomputable def pontryaginOptimalControl (g : ℝ → E → (U →L[ℝ] E)) (R : ℝ → (U →L[ℝ] U))
    (t : ℝ) (y costate : E) : U := -(1 / 2 : ℝ) • clmInv (R t) ((g t y).adjoint costate)
/-- Function-level unfolding of `pontryaginOptimalControl`. -/
theorem pontryaginOptimalControl_def (g : ℝ → E → (U →L[ℝ] E)) (R : ℝ → (U →L[ℝ] U)) :
    pontryaginOptimalControl g R =
      fun t y costate ↦ -(1 / 2 : ℝ) • clmInv (R t) ((g t y).adjoint costate) := by rfl
@[simp, grind =]
theorem pontryaginOptimalControl_apply (g : ℝ → E → (U →L[ℝ] E)) (R : ℝ → (U →L[ℝ] U))
    (t : ℝ) (y costate : E) : pontryaginOptimalControl g R t y costate =
      -(1 / 2 : ℝ) • clmInv (R t) ((g t y).adjoint costate) := by rfl

section PointwiseHamiltonian
variable (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (c : ℝ → E → ℝ) {R : ℝ → (U →L[ℝ] U)} {t ℓ₀ : ℝ}

/-- Exact quadratic completion of squares for `Dynamics.pontryaginHamiltonian` around
`pontryaginOptimalControl`. -/
theorem pontryaginHamiltonian_eq_pontryaginOptimalControl_add_quad (y costate : E) (u : U)
    (hsym : ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ) (hℓ₀ : 0 < ℓ₀)
    (hcoerc : ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ) :
    Dynamics.pontryaginHamiltonian (controlAffineRHS f g) (quadControlRunningCost c R)
        t y costate u =
      Dynamics.pontryaginHamiltonian (controlAffineRHS f g) (quadControlRunningCost c R)
          t y costate (pontryaginOptimalControl g R t y costate) +
        ⟪u - pontryaginOptimalControl g R t y costate,
          R t (u - pontryaginOptimalControl g R t y costate)⟫_ℝ := by
  set uStar := pontryaginOptimalControl g R t y costate
  have hRuStar : R t uStar = -(1 / 2 : ℝ) • ((g t y).adjoint costate) := by
    dsimp only [uStar, pontryaginOptimalControl]
    rw [map_smul, clmInv_apply_cancel_right_of_symm_coercive hsym hℓ₀ hcoerc]
  have hadj_eq : (g t y).adjoint costate = -(2 : ℝ) • (R t uStar) := by
    rw [hRuStar, smul_smul]; norm_num
  have hlin : ∀ w : U, ⟪costate, g t y w⟫_ℝ = -2 * ⟪uStar, R t w⟫_ℝ := fun w ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left (g t y) w costate, hadj_eq,
      real_inner_smul_left, hsym uStar w]
  have hquad_sub : ⟪u - uStar, R t (u - uStar)⟫_ℝ =
      ⟪u, R t u⟫_ℝ - 2 * ⟪uStar, R t u⟫_ℝ + ⟪uStar, R t uStar⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    linarith [real_inner_comm u (R t uStar), hsym uStar u]
  simp only [Dynamics.pontryaginHamiltonian_apply, quadControlRunningCost_apply,
    controlAffineRHS_apply, inner_add_right, hlin u, hlin uStar, hquad_sub]; ring

/-- Closed-form minimum value of `Dynamics.pontryaginHamiltonian` at `pontryaginOptimalControl`. -/
theorem pontryaginHamiltonian_pontryaginOptimalControl_eq (y costate : E)
    (hsym : ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ) (hℓ₀ : 0 < ℓ₀)
    (hcoerc : ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ) :
    Dynamics.pontryaginHamiltonian (controlAffineRHS f g) (quadControlRunningCost c R)
        t y costate (pontryaginOptimalControl g R t y costate) =
      c t y + ⟪costate, f t y⟫_ℝ -
        (1 / 4 : ℝ) * ⟪(g t y).adjoint costate, clmInv (R t) ((g t y).adjoint costate)⟫_ℝ := by
  set q := (g t y).adjoint costate
  have hRq := clmInv_apply_cancel_right_of_symm_coercive hsym hℓ₀ hcoerc q
  have hq_in : ⟪costate, g t y (pontryaginOptimalControl g R t y costate)⟫_ℝ =
      -(1 / 2 : ℝ) * ⟪q, clmInv (R t) q⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, pontryaginOptimalControl_apply,
      real_inner_smul_right]
  have hquad_in : ⟪pontryaginOptimalControl g R t y costate,
      R t (pontryaginOptimalControl g R t y costate)⟫_ℝ = (1 / 4 : ℝ) * ⟪q, clmInv (R t) q⟫_ℝ := by
    rw [pontryaginOptimalControl_apply, map_smul, hRq, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (clmInv (R t) q) q]; ring
  simp only [Dynamics.pontryaginHamiltonian_apply, quadControlRunningCost_apply,
    controlAffineRHS_apply, inner_add_right, hq_in, hquad_in]; ring

/-- Unique global minimization of `Dynamics.pontryaginHamiltonian` at `pontryaginOptimalControl`
for symmetric coercive `R t`. -/
theorem pontryaginHamiltonian_unique_min_iff (y costate : E) (u : U)
    (hsym : ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ) (hℓ₀ : 0 < ℓ₀)
    (hcoerc : ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ) :
    (∀ w : U, Dynamics.pontryaginHamiltonian (controlAffineRHS f g) (quadControlRunningCost c R)
          t y costate u ≤
        Dynamics.pontryaginHamiltonian (controlAffineRHS f g) (quadControlRunningCost c R)
          t y costate w) ↔ u = pontryaginOptimalControl g R t y costate := by
  set uStar := pontryaginOptimalControl g R t y costate
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hcomp := pontryaginHamiltonian_eq_pontryaginOptimalControl_add_quad f g c y costate u
      hsym hℓ₀ hcoerc
    have hnorm_sq : ℓ₀ * ‖u - uStar‖ ^ 2 ≤ 0 :=
      (hcoerc (u - uStar)).trans (by linarith [hmin uStar])
    have hsq0 : ‖u - uStar‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith [hℓ₀, sq_nonneg ‖u - uStar‖]) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · rintro rfl w
    have hcomp := pontryaginHamiltonian_eq_pontryaginOptimalControl_add_quad f g c y costate w
      hsym hℓ₀ hcoerc
    linarith [(mul_nonneg hℓ₀.le (sq_nonneg _)).trans (hcoerc (w - uStar))]

/-- **Pointwise quadratic completion of squares** for the HJB control Hamiltonian around
`optimalFeedbackLaw`. -/
theorem hamiltonian_eq_optimalFeedbackLaw_add_quad (v : ℝ → E → ℝ) (x : E) (u : U)
    (hsym : ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ) (hℓ₀ : 0 < ℓ₀)
    (hcoerc : ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ) :
    ⟪gradient (v t) x, controlAffineRHS f g t x u⟫_ℝ + quadControlRunningCost c R t x u =
      ⟪gradient (v t) x, controlAffineRHS f g t x (optimalFeedbackLaw g R v t x)⟫_ℝ +
        quadControlRunningCost c R t x (optimalFeedbackLaw g R v t x) +
        ⟪u - optimalFeedbackLaw g R v t x, R t (u - optimalFeedbackLaw g R v t x)⟫_ℝ := by
  have h := pontryaginHamiltonian_eq_pontryaginOptimalControl_add_quad f g c x
    (gradient (v t) x) u hsym hℓ₀ hcoerc
  simp only [Dynamics.pontryaginHamiltonian_apply, pontryaginOptimalControl_apply,
    ← optimalFeedbackLaw_apply] at h; linarith

/-- Fréchet-derivative completion of squares when `v t` is differentiable at `x`. -/
theorem fderiv_hamiltonian_eq_optimalFeedbackLaw_add_quad {v : ℝ → E → ℝ} {x : E}
    (hv : DifferentiableAt ℝ (v t) x) (u : U)
    (hsym : ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ) (hℓ₀ : 0 < ℓ₀)
    (hcoerc : ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ) :
    fderiv ℝ (v t) x (controlAffineRHS f g t x u) + quadControlRunningCost c R t x u =
      fderiv ℝ (v t) x (controlAffineRHS f g t x (optimalFeedbackLaw g R v t x)) +
        quadControlRunningCost c R t x (optimalFeedbackLaw g R v t x) +
        ⟪u - optimalFeedbackLaw g R v t x, R t (u - optimalFeedbackLaw g R v t x)⟫_ℝ := by
  rw [hv.hasGradientAt.fderiv_apply, hv.hasGradientAt.fderiv_apply]
  exact hamiltonian_eq_optimalFeedbackLaw_add_quad f g c v x u hsym hℓ₀ hcoerc

/-- Unique global minimization characterization of `optimalFeedbackLaw` for the inner-product
control Hamiltonian under symmetric coercive `R t`. -/
theorem hamiltonian_unique_min_iff (v : ℝ → E → ℝ) (x : E) (u : U)
    (hsym : ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ) (hℓ₀ : 0 < ℓ₀)
    (hcoerc : ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ) :
    (∀ w : U, ⟪gradient (v t) x, controlAffineRHS f g t x u⟫_ℝ + quadControlRunningCost c R t x u ≤
        ⟪gradient (v t) x, controlAffineRHS f g t x w⟫_ℝ + quadControlRunningCost c R t x w) ↔
      u = optimalFeedbackLaw g R v t x := by
  have h := pontryaginHamiltonian_unique_min_iff f g c x (gradient (v t) x) u hsym hℓ₀ hcoerc
  simp only [Dynamics.pontryaginHamiltonian_apply, pontryaginOptimalControl_apply,
    ← optimalFeedbackLaw_apply, add_comm] at h; exact h

/-- Unique global minimization characterization of `optimalFeedbackLaw` for the Fréchet-derivative
control Hamiltonian under `DifferentiableAt ℝ (v t) x` and symmetric coercive `R t`. -/
theorem fderiv_hamiltonian_unique_min_iff {v : ℝ → E → ℝ} {x : E}
    (hv : DifferentiableAt ℝ (v t) x) (u : U)
    (hsym : ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ) (hℓ₀ : 0 < ℓ₀)
    (hcoerc : ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ) :
    (∀ w : U, fderiv ℝ (v t) x (controlAffineRHS f g t x u) + quadControlRunningCost c R t x u ≤
        fderiv ℝ (v t) x (controlAffineRHS f g t x w) + quadControlRunningCost c R t x w) ↔
      u = optimalFeedbackLaw g R v t x := by
  simp_rw [hv.hasGradientAt.fderiv_apply]
  exact hamiltonian_unique_min_iff f g c v x u hsym hℓ₀ hcoerc
end PointwiseHamiltonian

section Verification
variable {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
  {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ} {v : ℝ → E → ℝ} {t₀ T ℓ₀ : ℝ} {x : E}

/-- **Exact HJB verification defect identity** along every admissible open-loop trajectory `(u, y)`
for a classical $C^1$ solution `v` of the HJB PDE on `[t₀, T] × Ω` with terminal value `c_T`. -/
theorem bolzaStageCost_eq_add_integral_hjb_defect {u : ℝ → U} {y : ℝ → E}
    (hadm : IsAdmissibleControlTrajOn f g Ω t₀ T x u y)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc t₀ T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc t₀ T))
    (hR_symm : ∀ t ∈ Icc t₀ T, ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ)
    (hℓ₀ : 0 < ℓ₀) (hR_coerc : ∀ t ∈ Icc t₀ T, ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ)
    (hv_reg : ∀ t ∈ Icc t₀ T, ∀ z ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry v) (t, z))
    (hhjb : ∀ t ∈ Icc t₀ T, ∀ z ∈ Ω, -deriv (fun s ↦ v s z) t -
      ⟪gradient (v t) z, controlAffineRHS f g t z (optimalFeedbackLaw g R v t z)⟫_ℝ -
      quadControlRunningCost c R t z (optimalFeedbackLaw g R v t z) = 0)
    (hv_term : ∀ z ∈ Ω, v T z = c_T z) :
    bolzaStageCost c R c_T t₀ T u y = v t₀ x + ∫ t in t₀..T,
      ⟪u t - optimalFeedbackLaw g R v t (y t), R t (u t - optimalFeedbackLaw g R v t (y t))⟫_ℝ := by
  have hℓ_ii := intervalIntegrable_quadControlRunningCost_of_continuousOn hadm.le hc_cont hR_cont
    hadm.continuousOn hadm.mem_domain hadm.memLp_control
  have hv_traj : ∀ t ∈ Icc t₀ T, ContDiffAt ℝ 1 (Function.uncurry v) (t, y t) :=
    fun t ht ↦ hv_reg t ht (y t) (hadm.mem_domain t ht)
  have hpt : ∀ t ∈ Icc t₀ T,
      ⟪u t - optimalFeedbackLaw g R v t (y t), R t (u t - optimalFeedbackLaw g R v t (y t))⟫_ℝ =
        quadControlRunningCost c R t (y t) (u t) + (deriv (fun τ ↦ v τ (y t)) t +
          fderiv ℝ (v t) (y t) (controlAffineRHS f g t (y t) (u t))) := fun t ht ↦ by
    have hcomp := hamiltonian_eq_optimalFeedbackLaw_add_quad f g c v (y t) (u t)
      (hR_symm t ht) hℓ₀ (hR_coerc t ht)
    have hpde := hhjb t ht (y t) (hadm.mem_domain t ht)
    rw [← inner_gradient_left]; linarith
  have hint_eq : (∫ t in t₀..T,
      ⟪u t - optimalFeedbackLaw g R v t (y t), R t (u t - optimalFeedbackLaw g R v t (y t))⟫_ℝ) =
      (∫ t in t₀..T, quadControlRunningCost c R t (y t) (u t)) + (v T (y T) - v t₀ (y t₀)) := by
    rw [hadm.sub_eq_integral_deriv_add_fderiv hv_traj,
      ← intervalIntegral.integral_add hℓ_ii (hadm.intervalIntegrable_deriv_add_fderiv hv_traj)]
    exact intervalIntegral.integral_congr fun t ht ↦ hpt t (uIcc_of_le hadm.le ▸ ht)
  rw [hint_eq, hv_term (y T) hadm.terminal_mem, hadm.init_eq, bolzaStageCost_apply]; ring

/-- Lower-bound verification inequality `v t₀ x ≤ bolzaStageCost c R c_T t₀ T u y`. -/
theorem le_bolzaStageCost_of_hjb {u : ℝ → U} {y : ℝ → E}
    (hadm : IsAdmissibleControlTrajOn f g Ω t₀ T x u y)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc t₀ T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc t₀ T))
    (hR_symm : ∀ t ∈ Icc t₀ T, ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ)
    (hℓ₀ : 0 < ℓ₀) (hR_coerc : ∀ t ∈ Icc t₀ T, ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ)
    (hv_reg : ∀ t ∈ Icc t₀ T, ∀ z ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry v) (t, z))
    (hhjb : ∀ t ∈ Icc t₀ T, ∀ z ∈ Ω, -deriv (fun s ↦ v s z) t -
      ⟪gradient (v t) z, controlAffineRHS f g t z (optimalFeedbackLaw g R v t z)⟫_ℝ -
      quadControlRunningCost c R t z (optimalFeedbackLaw g R v t z) = 0)
    (hv_term : ∀ z ∈ Ω, v T z = c_T z) : v t₀ x ≤ bolzaStageCost c R c_T t₀ T u y := by
  rw [bolzaStageCost_eq_add_integral_hjb_defect hadm hc_cont hR_cont hR_symm hℓ₀ hR_coerc
    hv_reg hhjb hv_term]
  have hint_nn : 0 ≤ ∫ t in t₀..T,
      ⟪u t - optimalFeedbackLaw g R v t (y t), R t (u t - optimalFeedbackLaw g R v t (y t))⟫_ℝ :=
    intervalIntegral.integral_nonneg hadm.le fun t ht ↦
      (mul_nonneg hℓ₀.le (sq_nonneg _)).trans (hR_coerc t ht _)
  linarith

/-- **Closed-loop HJB Verification Theorem**: along any closed-loop trajectory `y_star` of
`optimalFeedbackLaw g R v` on `[t₀, T]` in `Ω`, both `policyStageCost` and `optimalValueFun`
equal `v t₀ x`. -/
theorem policyStageCost_optimalFeedbackLaw_eq_optimalValueFun {y_star : ℝ → E}
    (hy_star : IsClosedLoopTrajOn f g Ω (optimalFeedbackLaw g R v) t₀ T x y_star)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc t₀ T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc t₀ T))
    (hR_symm : ∀ t ∈ Icc t₀ T, ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ)
    (hℓ₀ : 0 < ℓ₀) (hR_coerc : ∀ t ∈ Icc t₀ T, ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ)
    (hv_reg : ∀ t ∈ Icc t₀ T, ∀ z ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry v) (t, z))
    (hhjb : ∀ t ∈ Icc t₀ T, ∀ z ∈ Ω, -deriv (fun s ↦ v s z) t -
      ⟪gradient (v t) z, controlAffineRHS f g t z (optimalFeedbackLaw g R v t z)⟫_ℝ -
      quadControlRunningCost c R t z (optimalFeedbackLaw g R v t z) = 0)
    (hv_term : ∀ z ∈ Ω, v T z = c_T z) :
    policyStageCost c R c_T (optimalFeedbackLaw g R v) t₀ T y_star = v t₀ x ∧
      optimalValueFun f g Ω c R c_T T t₀ x = v t₀ x := by
  have hcost : policyStageCost c R c_T (optimalFeedbackLaw g R v) t₀ T y_star = v t₀ x := by
    rw [policyStageCost_apply, bolzaStageCost_eq_add_integral_hjb_defect
      hy_star.isAdmissibleControlTrajOn hc_cont hR_cont hR_symm hℓ₀ hR_coerc hv_reg hhjb hv_term]
    simp
  refine ⟨hcost, le_antisymm ?_ ?_⟩
  · refine hcost ▸ optimalValueFun_le_policyStageCost ⟨v t₀ x, fun J hJ ↦ ?_⟩ hy_star
    obtain ⟨u, y, hadm, rfl⟩ := mem_admissibleCostSet_iff.mp hJ
    exact le_bolzaStageCost_of_hjb hadm hc_cont hR_cont hR_symm hℓ₀ hR_coerc hv_reg hhjb hv_term
  · rw [optimalValueFun_def]
    exact le_localBellmanValue
      ⟨_, bolzaStageCost_mem_admissibleCostSet hy_star.isAdmissibleControlTrajOn⟩ fun u y hadm ↦
      le_bolzaStageCost_of_hjb hadm hc_cont hR_cont hR_symm hℓ₀ hR_coerc hv_reg hhjb hv_term
end Verification
end OptimalFeedbackAndVerification

/-! ### 4. Pontryagin Maximum Principle Bridge and Open-Loop Initial-Control Identity -/

section PontryaginBridge
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Co-state sensitivity bridge: when `costate = gradient (v t) x`, `pontryaginOptimalControl`
coincides with `optimalFeedbackLaw`. -/
theorem pontryaginOptimalControl_eq_optimalFeedbackLaw
    (g : ℝ → E → (U →L[ℝ] E)) (R : ℝ → (U →L[ℝ] U)) (v : ℝ → E → ℝ)
    {t : ℝ} {x costate : E} (hcostate : costate = gradient (v t) x) :
    pontryaginOptimalControl g R t x costate = optimalFeedbackLaw g R v t x := by rw [hcostate]; rfl

/-- Any open-loop control `u_star` minimizing `Dynamics.pontryaginHamiltonian` at `(t_l, x_i)`
under co-state sensitivity `costate t_l = gradient (v t_l) x_i` satisfies
`u_star t_l = optimalFeedbackLaw g R v t_l x_i`. -/
theorem openLoopControl_eq_optimalFeedbackLaw_of_pontryagin_min
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {v : ℝ → E → ℝ} {u_star : ℝ → U} {costate : ℝ → E} {t_l ℓ₀ : ℝ} {x_i : E}
    (hsym : ∀ u₁ u₂ : U, ⟪R t_l u₁, u₂⟫_ℝ = ⟪u₁, R t_l u₂⟫_ℝ) (hℓ₀ : 0 < ℓ₀)
    (hcoerc : ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t_l w⟫_ℝ)
    (hmin : ∀ w : U,
      Dynamics.pontryaginHamiltonian (controlAffineRHS f g) (quadControlRunningCost c R)
          t_l x_i (costate t_l) (u_star t_l) ≤
        Dynamics.pontryaginHamiltonian (controlAffineRHS f g) (quadControlRunningCost c R)
          t_l x_i (costate t_l) w)
    (hsens : costate t_l = gradient (v t_l) x_i) :
    u_star t_l = optimalFeedbackLaw g R v t_l x_i := by
  rw [(pontryaginHamiltonian_unique_min_iff f g c x_i (costate t_l) (u_star t_l)
    hsym hℓ₀ hcoerc).mp hmin, pontryaginOptimalControl_eq_optimalFeedbackLaw g R v hsens]

omit [CompleteSpace U] in
private lemma hasDerivWithinAt_value_plus_runningCost_Icc_right
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {v : ℝ → E → ℝ}
    {t₀ t₁ : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E}
    (hadm : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) (hlt : t₀ < t₁)
    (hf : ContinuousAt (Function.uncurry f) (t₀, x))
    (hg : ContinuousAt (Function.uncurry g) (t₀, x))
    (hc : ContinuousAt (Function.uncurry c) (t₀, x)) (hR : ContinuousAt R t₀)
    (hc_on : ContinuousOn (Function.uncurry c) (Icc t₀ t₁ ×ˢ Ω))
    (hR_on : ContinuousOn R (Icc t₀ t₁)) (hu_cont : ContinuousWithinAt u (Icc t₀ t₁) t₀)
    (hv_diff : DifferentiableAt ℝ (Function.uncurry v) (t₀, x)) :
    HasDerivWithinAt
      (fun s ↦ (∫ τ in t₀..s, quadControlRunningCost c R τ (y τ) (u τ)) + v s (y s))
      (deriv (fun s ↦ v s x) t₀ + ⟪gradient (v t₀) x, controlAffineRHS f g t₀ x (u t₀)⟫_ℝ +
        quadControlRunningCost c R t₀ x (u t₀))
      (Icc t₀ t₁) t₀ := by
  have ht₀_mem : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, hlt.le⟩
  have hy₀ : y t₀ = x := hadm.init_eq
  have hy_deriv := hadm.hasDerivWithinAt_Icc_right hlt
    (hadm.continuousWithinAt_rhs ht₀_mem (hy₀ ▸ hf) (hy₀ ▸ hg) hu_cont)
  set Dv := fderiv ℝ (Function.uncurry v) (t₀, x); set V₀ := controlAffineRHS f g t₀ x (u t₀)
  have hdv : HasFDerivAt (Function.uncurry v) Dv (t₀, x) := hv_diff.hasFDerivAt
  have hd_t : HasDerivAt (fun τ ↦ v τ x) (Dv (1, 0)) t₀ :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry v) (f := fun τ ↦ (τ, x)) t₀ hdv
      ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x))
  have hd_x : HasFDerivAt (v t₀) (Dv.comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    HasFDerivAt.comp (g := Function.uncurry v) x hdv
      ((hasFDerivAt_const t₀ x).prodMk (hasFDerivAt_id x))
  have hvy_deriv : HasDerivWithinAt (fun s ↦ v s (y s))
      (deriv (fun s ↦ v s x) t₀ + ⟪gradient (v t₀) x, V₀⟫_ℝ) (Icc t₀ t₁) t₀ := by
    have hcomp := (HasFDerivAt.comp_hasFDerivWithinAt (g := Function.uncurry v)
      (f := fun s ↦ (s, y s)) t₀ (by rw [hy₀]; exact hdv)
      ((hasDerivWithinAt_id t₀ (Icc t₀ t₁)).hasFDerivWithinAt.prodMk
        hy_deriv.hasFDerivWithinAt)).hasDerivWithinAt
    refine hcomp.congr_deriv ?_
    have hsplit : ((1 : ℝ), V₀) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), V₀) := by simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [hsplit, map_add, ← hd_t.deriv, inner_gradient_left, hd_x.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have hℓ_int := integrableOn_quadControlRunningCost_of_continuousOn hc_on hR_on
    hadm.continuousOn hadm.mem_domain hadm.memLp_control
  have hℓ_cont : ContinuousWithinAt (fun τ ↦ quadControlRunningCost c R τ (y τ) (u τ))
      (Icc t₀ t₁) t₀ := by
    have hc_w := ContinuousAt.comp_continuousWithinAt (g := Function.uncurry c)
      (f := fun τ ↦ (τ, y τ)) (hy₀ ▸ hc)
      ((continuousWithinAt_id (s := Icc t₀ t₁)).prodMk (hadm.continuousOn t₀ ht₀_mem))
    have hRu_w := ContinuousAt.comp_continuousWithinAt (g := fun p : (U →L[ℝ] U) × U ↦ p.1 p.2)
      (f := fun τ ↦ (R τ, u τ))
      (ContinuousLinearMap.id ℝ (U →L[ℝ] U)).isBoundedBilinearMap.continuous.continuousAt
      (hR.continuousWithinAt.prodMk hu_cont)
    have hquad_w := ContinuousAt.comp_continuousWithinAt (g := fun p : U × U ↦ ⟪p.1, p.2⟫_ℝ)
      (f := fun τ ↦ (u τ, R τ (u τ))) continuous_inner.continuousAt (hu_cont.prodMk hRu_w)
    exact (hc_w.add hquad_w).congr (fun τ _ ↦ quadControlRunningCost_apply c R τ (y τ) (u τ))
      (quadControlRunningCost_apply c R t₀ (y t₀) (u t₀))
  have : Fact (t₀ ∈ Icc t₀ t₁) := ⟨ht₀_mem⟩
  have hint_deriv : HasDerivWithinAt
      (fun s ↦ ∫ τ in t₀..s, quadControlRunningCost c R τ (y τ) (u τ))
      (quadControlRunningCost c R t₀ x (u t₀)) (Icc t₀ t₁) t₀ := by
    have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc t₀ t₁) (t := Icc t₀ t₁)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le le_rfl).mpr
        (hℓ_int.mono_set (Icc_subset_Icc_right hlt.le)))
      ⟨Icc t₀ t₁, self_mem_nhdsWithin, hℓ_int.aestronglyMeasurable⟩ hℓ_cont
    rwa [hy₀] at hd
  exact (hint_deriv.add hvy_deriv).congr_deriv (by ring)

/-- **Direct dynamic-programming proof of the initial open-loop control identity**:
if $v^* = \mathrm{optimalValueFun}$ is differentiable at $(t_l, x_i)$ with $t_l < T$, and
$(u^*, y^*)$ is an optimal admissible trajectory on $[t_l, T]$ whose control $u^*$ is
right-continuous at $t_l$, then
$u^*(t_l) = -\frac{1}{2} R(t_l)^{-1} g(t_l, x_i)^* \nabla_x v^*(t_l, x_i)$. -/
theorem openLoopOptimal_init_eq_optimalFeedbackLaw
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ}
    {t_l T L_f L_g ℓ₀ : ℝ} {x_i : E} {u_star : ℝ → U} {y_star : ℝ → E} (hlt : t_l < T)
    (hadm_star : IsAdmissibleControlTrajOn f g Set.univ t_l T x_i u_star y_star)
    (hopt : bolzaStageCost c R c_T t_l T u_star y_star =
      optimalValueFun f g Set.univ c R c_T T t_l x_i)
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hf_lip : ∀ t ∈ Icc t_l T, ∀ z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hg_lip : ∀ t ∈ Icc t_l T, ∀ z₁ z₂, ‖g t z₁ - g t z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hc_nn : ∀ t ∈ Icc t_l T, ∀ z, 0 ≤ c t z) (hR_psd : ∀ t ∈ Icc t_l T, ∀ w : U, 0 ≤ ⟪w, R t w⟫_ℝ)
    (hcT_bdd : BddBelow (range c_T))
    (hR_symm : ∀ u₁ u₂ : U, ⟪R t_l u₁, u₂⟫_ℝ = ⟪u₁, R t_l u₂⟫_ℝ) (hℓ₀ : 0 < ℓ₀)
    (hR_coerc : ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t_l w⟫_ℝ)
    (hu_cont : ContinuousWithinAt u_star (Icc t_l T) t_l)
    (hv_diff : DifferentiableAt ℝ
      (Function.uncurry (optimalValueFun f g Set.univ c R c_T T)) (t_l, x_i)) :
    u_star t_l = optimalFeedbackLaw g R (optimalValueFun f g Set.univ c R c_T T) t_l x_i := by
  set vStar := optimalValueFun f g Set.univ c R c_T T
  have hbell : ∀ s ∈ Icc t_l T,
      vStar t_l x_i = localBellmanValue f g Set.univ c R (vStar s) t_l s x_i := fun s hs ↦
    optimalValueFun_eq_localBellmanValue_univ hs.1 hs.2 x_i hf_cont hg_cont hf_lip hg_lip
      hc_cont hR_cont hc_nn hR_psd hcT_bdd
  have ⟨B, hB⟩ := hcT_bdd
  have hbdd_step : ∀ s ∈ Icc t_l T,
      BddBelow (admissibleCostSet f g Set.univ c R (vStar s) t_l s x_i) := fun s hs ↦
    bddBelow_admissibleCostSet x_i (fun t ht z _ ↦ hc_nn t (Icc_subset_Icc_right hs.2 ht) z)
      (fun t ht ↦ hR_psd t (Icc_subset_Icc_right hs.2 ht))
      ⟨B, by
        rintro _ ⟨z, _, rfl⟩; dsimp only [vStar]; rw [optimalValueFun_def]
        obtain ⟨y, hy⟩ := exists_admissibleControlTrajOn_univ hs.2 z hf_cont hg_cont
          (fun t ht ↦ hf_lip t (Icc_subset_Icc_left hs.1 ht))
          (fun t ht ↦ hg_lip t (Icc_subset_Icc_left hs.1 ht)) MemLp.zero
        refine le_localBellmanValue ⟨_, bolzaStageCost_mem_admissibleCostSet hy⟩ fun u y hadm ↦ ?_
        rw [bolzaStageCost_apply]
        have hint_nn : 0 ≤ ∫ t in s..T, quadControlRunningCost c R t (y t) (u t) :=
          intervalIntegral.integral_nonneg hs.2 fun t ht ↦
            quadControlRunningCost_nonneg (hc_nn t (Icc_subset_Icc_left hs.1 ht) (y t))
              (hR_psd t (Icc_subset_Icc_left hs.1 ht) (u t))
        linarith [hB ⟨y T, rfl⟩]⟩
  have hstar_eq : ∀ s ∈ Icc t_l T,
      (∫ τ in t_l..s, quadControlRunningCost c R τ (y_star τ) (u_star τ)) +
        vStar s (y_star s) = vStar t_l x_i := fun s hs ↦ by
    have h1 : vStar t_l x_i ≤ (∫ τ in t_l..s, quadControlRunningCost c R τ (y_star τ) (u_star τ)) +
        vStar s (y_star s) := by
      rw [hbell s hs, ← bolzaStageCost_apply]
      exact localBellmanValue_le_of_admissible (hbdd_step s hs) (hadm_star.restrict_left hs.1 hs.2)
    have h2 : vStar s (y_star s) ≤ bolzaStageCost c R c_T s T u_star y_star := by
      dsimp only [vStar]; rw [optimalValueFun_def]
      exact localBellmanValue_le_of_admissible
        (bddBelow_admissibleCostSet (y_star s)
          (fun t ht z _ ↦ hc_nn t (Icc_subset_Icc_left hs.1 ht) z)
          (fun t ht ↦ hR_psd t (Icc_subset_Icc_left hs.1 ht))
          (by simpa only [image_univ] using hcT_bdd))
        (hadm_star.restrict_right hs.1 hs.2)
    have hℓ_all := integrableOn_quadControlRunningCost hc_cont hR_cont hadm_star.continuousOn
      hadm_star.memLp_control
    have hsplit := bolzaStageCost_split (ψ := c_T)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hℓ_all.mono_set (Icc_subset_Icc_right hs.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
        (hℓ_all.mono_set (Icc_subset_Icc_left hs.1)))
    linarith [hopt, hsplit]
  have hd_star := hasDerivWithinAt_value_plus_runningCost_Icc_right hadm_star hlt
    hf_cont.continuousAt hg_cont.continuousAt hc_cont.continuousAt hR_cont.continuousAt
    hc_cont.continuousOn hR_cont.continuousOn hu_cont hv_diff
  have hd_zero := (hasDerivWithinAt_const t_l (Icc t_l T) (vStar t_l x_i)).congr
    (fun s hs ↦ hstar_eq s hs) (hstar_eq t_l ⟨le_rfl, hlt.le⟩)
  have huniq_diff := uniqueDiffOn_Icc hlt t_l ⟨le_rfl, hlt.le⟩
  have hstar_zero : deriv (fun s ↦ vStar s x_i) t_l +
      ⟪gradient (vStar t_l) x_i, controlAffineRHS f g t_l x_i (u_star t_l)⟫_ℝ +
      quadControlRunningCost c R t_l x_i (u_star t_l) = 0 :=
    (hd_star.derivWithin huniq_diff).symm.trans (hd_zero.derivWithin huniq_diff)
  refine (hamiltonian_unique_min_iff f g c vStar x_i (u_star t_l) hR_symm hℓ₀ hR_coerc).mp
    fun w ↦ ?_
  have : Fact (volume (Icc t_l T) < ∞) := ⟨measure_Icc_lt_top⟩
  obtain ⟨y_w, hy_w⟩ := exists_admissibleControlTrajOn_univ hlt.le x_i hf_cont hg_cont
    hf_lip hg_lip (memLp_const w)
  have hd_w := hasDerivWithinAt_value_plus_runningCost_Icc_right hy_w hlt
    hf_cont.continuousAt hg_cont.continuousAt hc_cont.continuousAt hR_cont.continuousAt
    hc_cont.continuousOn hR_cont.continuousOn continuousWithinAt_const hv_diff
  have hslope_nn : 0 ≤ deriv (fun s ↦ vStar s x_i) t_l +
      ⟪gradient (vStar t_l) x_i, controlAffineRHS f g t_l x_i w⟫_ℝ +
      quadControlRunningCost c R t_l x_i w := by
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t_l)).mp
      ((hd_w.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hlt)).mono Ioi_subset_Ici_self)) ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
    have hval_t0 : (∫ τ in t_l..t_l, quadControlRunningCost c R τ (y_w τ) w) +
        vStar t_l (y_w t_l) = vStar t_l x_i := by
      rw [intervalIntegral.integral_same, zero_add, hy_w.init_eq]
    have hge : vStar t_l x_i ≤ (∫ τ in t_l..s, quadControlRunningCost c R τ (y_w τ) w) +
        vStar s (y_w s) := by
      rw [hbell s (Ioo_subset_Icc_self hs), ← bolzaStageCost_apply]
      exact localBellmanValue_le_of_admissible (hbdd_step s (Ioo_subset_Icc_self hs))
        (hy_w.restrict_left hs.1.le hs.2.le)
    rw [slope_def_field, hval_t0]
    exact div_nonneg (sub_nonneg.mpr hge) (sub_pos.mpr hs.1).le
  linarith
end PontryaginBridge

/-! ### 5. Local Policy Iteration, Linear Time Interpolation, and Howard Policy Improvement -/

section LocalPolicyIteration

section PolicyEvalAndInterpolation
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U))

/-- Local policy evaluation operator $v^\alpha(t_0, x)$ on $[t_0, t_1]$ with terminal cost
$\psi$. -/
noncomputable def localPolicyEval (α : ℝ → E → U) (ψ : E → ℝ) (t₀ t₁ : ℝ) (x : E) : ℝ :=
  policyStageCost c R ψ α t₀ t₁ (closedLoopTrajectory f g α t₀ t₁ x)
/-- Function-level unfolding of `localPolicyEval`. -/
theorem localPolicyEval_def (α : ℝ → E → U) (ψ : E → ℝ) :
    localPolicyEval f g c R α ψ =
      fun t₀ t₁ x ↦ policyStageCost c R ψ α t₀ t₁ (closedLoopTrajectory f g α t₀ t₁ x) := by rfl
@[simp, grind =]
theorem localPolicyEval_apply (α : ℝ → E → U) (ψ : E → ℝ) (t₀ t₁ : ℝ) (x : E) :
    localPolicyEval f g c R α ψ t₀ t₁ x =
      policyStageCost c R ψ α t₀ t₁ (closedLoopTrajectory f g α t₀ t₁ x) := by rfl

/-- Flow representation of `localPolicyEval` in terms of `closedLoopStateFlow`. -/
theorem localPolicyEval_eq_integral_add_flow (α : ℝ → E → U) (ψ : E → ℝ) (t₀ t₁ : ℝ) (x : E) :
    localPolicyEval f g c R α ψ t₀ t₁ x =
      (∫ t in t₀..t₁, quadControlRunningCost c R t
        (closedLoopTrajectory f g α t₀ t₁ x t) (α t (closedLoopTrajectory f g α t₀ t₁ x t))) +
      ψ (closedLoopStateFlow f g α (t₁ - t₀) t₀ x) := by
  simp [localPolicyEval_apply, policyStageCost_apply, bolzaStageCost_apply,
    closedLoopStateFlow_apply]

/-- Zero-horizon evaluation of `localPolicyEval` at $t_1 = t_0$ recovers $\psi(x)$. -/
theorem localPolicyEval_self (α : ℝ → E → U) (ψ : E → ℝ) (t₀ : ℝ) (x : E) :
    localPolicyEval f g c R α ψ t₀ t₀ x = ψ x := by
  simp [localPolicyEval_apply, policyStageCost_apply]

/-- `localBellmanValue` bounds `localPolicyEval` below whenever `closedLoopTrajectory` stays in
$\Omega$. -/
theorem localBellmanValue_le_localPolicyEval {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {α : ℝ → E → U} {ψ : E → ℝ} {t₀ t₁ : ℝ} {x : E}
    (hbdd : BddBelow (admissibleCostSet f g Ω c R ψ t₀ t₁ x))
    (hcl : IsClosedLoopTrajOn f g Ω α t₀ t₁ x (closedLoopTrajectory f g α t₀ t₁ x)) :
    localBellmanValue f g Ω c R ψ t₀ t₁ x ≤ localPolicyEval f g c R α ψ t₀ t₁ x := by
  rw [localPolicyEval_apply, policyStageCost_apply]
  exact localBellmanValue_le_of_admissible hbdd hcl.isAdmissibleControlTrajOn

/-- Linearly interpolated policy value on $[t_l, t_{l+1}]$ between `localPolicyEval` at $t_l$ and
terminal approximation $\hat v$ at $t_{l+1}$. -/
noncomputable def policyIterInterpolatedValue (α : ℝ → E → U) (vHat : E → ℝ)
    (t_l t_next t : ℝ) (x : E) : ℝ :=
  timeLinearInterp t_l t_next (localPolicyEval f g c R α vHat t_l t_next) vHat t x
/-- Function-level unfolding of `policyIterInterpolatedValue`. -/
theorem policyIterInterpolatedValue_def (α : ℝ → E → U) (vHat : E → ℝ) (t_l t_next : ℝ) :
    policyIterInterpolatedValue f g c R α vHat t_l t_next =
      timeLinearInterp t_l t_next (localPolicyEval f g c R α vHat t_l t_next) vHat := by rfl
@[simp, grind =]
theorem policyIterInterpolatedValue_apply (α : ℝ → E → U) (vHat : E → ℝ)
    (t_l t_next t : ℝ) (x : E) :
    policyIterInterpolatedValue f g c R α vHat t_l t_next t x =
      timeLinearInterp t_l t_next (localPolicyEval f g c R α vHat t_l t_next) vHat t x := by rfl

/-- Left-endpoint evaluation of `policyIterInterpolatedValue` at $t = t_l$ ($t_l < t_{l+1}$). -/
theorem policyIterInterpolatedValue_left (α : ℝ → E → U) (vHat : E → ℝ)
    {t_l t_next : ℝ} (hlt : t_l < t_next) (x : E) :
    policyIterInterpolatedValue f g c R α vHat t_l t_next t_l x =
      localPolicyEval f g c R α vHat t_l t_next x := timeLinearInterp_left hlt _ _ x

/-- Right-endpoint evaluation of `policyIterInterpolatedValue` at $t = t_{l+1}$. -/
theorem policyIterInterpolatedValue_right (α : ℝ → E → U) (vHat : E → ℝ)
    {t_l t_next : ℝ} (hlt : t_l < t_next) (x : E) :
    policyIterInterpolatedValue f g c R α vHat t_l t_next t_next x = vHat x :=
  timeLinearInterp_right hlt _ _ x
end PolicyEvalAndInterpolation

section GreedyAndHoward
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- **Exact Bellman recovery at the optimal feedback policy**: if `v` solves the classical $C^1$
HJB equation on `[t₀, t₁] × Ω` with terminal condition `ψ`, and `closedLoopTrajectory` of
`optimalFeedbackLaw g R v` stays in `Ω`, then `localPolicyEval` recovers `localBellmanValue`. -/
theorem localPolicyEval_eq_localBellmanValue
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {ψ : E → ℝ} {v : ℝ → E → ℝ} {t₀ t₁ ℓ₀ : ℝ} {x : E}
    (hcl : IsClosedLoopTrajOn f g Ω (optimalFeedbackLaw g R v) t₀ t₁ x
      (closedLoopTrajectory f g (optimalFeedbackLaw g R v) t₀ t₁ x))
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc t₀ t₁ ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc t₀ t₁))
    (hR_symm : ∀ t ∈ Icc t₀ t₁, ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ)
    (hℓ₀ : 0 < ℓ₀) (hR_coerc : ∀ t ∈ Icc t₀ t₁, ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ)
    (hv_reg : ∀ t ∈ Icc t₀ t₁, ∀ z ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry v) (t, z))
    (hhjb : ∀ t ∈ Icc t₀ t₁, ∀ z ∈ Ω, -deriv (fun s ↦ v s z) t -
      ⟪gradient (v t) z, controlAffineRHS f g t z (optimalFeedbackLaw g R v t z)⟫_ℝ -
      quadControlRunningCost c R t z (optimalFeedbackLaw g R v t z) = 0)
    (hv_term : ∀ z ∈ Ω, v t₁ z = ψ z) :
    localPolicyEval f g c R (optimalFeedbackLaw g R v) ψ t₀ t₁ x =
      localBellmanValue f g Ω c R ψ t₀ t₁ x := by
  obtain ⟨hstage, hval⟩ := policyStageCost_optimalFeedbackLaw_eq_optimalValueFun hcl
    hc_cont hR_cont hR_symm hℓ₀ hR_coerc hv_reg hhjb hv_term
  rw [localPolicyEval_apply, hstage, ← hval, optimalValueFun_def]

omit [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] in
/-- Spatial gradient of `timeLinearInterp` as the convex combination of endpoint gradients. -/
theorem gradient_timeLinearInterp {t₀ t₁ t : ℝ} {v₀ v₁ : E → ℝ} {x : E}
    (hv₀ : DifferentiableAt ℝ v₀ x) (hv₁ : DifferentiableAt ℝ v₁ x) :
    gradient (timeLinearInterp t₀ t₁ v₀ v₁ t) x =
      ((t₁ - t) / (t₁ - t₀)) • gradient v₀ x + ((t - t₀) / (t₁ - t₀)) • gradient v₁ x := by
  apply (toDual ℝ E).injective
  rw [toDual_gradient, fderiv_timeLinearInterp hv₀ hv₁, map_add, map_smul, map_smul,
    toDual_gradient, toDual_gradient]

/-- Greedy policy update $\alpha_{k+1}(t, x) = -\frac{1}{2} R(t)^{-1} g(t, x)^* \nabla_x v(t, x)$
from an interpolated value function `v_interp`. -/
noncomputable def policyIterGreedyUpdate (g : ℝ → E → (U →L[ℝ] E)) (R : ℝ → (U →L[ℝ] U))
    (v_interp : ℝ → E → ℝ) (t : ℝ) (x : E) : U := optimalFeedbackLaw g R v_interp t x
/-- Function-level unfolding of `policyIterGreedyUpdate`. -/
theorem policyIterGreedyUpdate_def (g : ℝ → E → (U →L[ℝ] E)) (R : ℝ → (U →L[ℝ] U))
    (v_interp : ℝ → E → ℝ) :
    policyIterGreedyUpdate g R v_interp = optimalFeedbackLaw g R v_interp := by rfl
@[simp, grind =]
theorem policyIterGreedyUpdate_apply (g : ℝ → E → (U →L[ℝ] E)) (R : ℝ → (U →L[ℝ] U))
    (v_interp : ℝ → E → ℝ) (t : ℝ) (x : E) :
    policyIterGreedyUpdate g R v_interp t x = optimalFeedbackLaw g R v_interp t x := by rfl

/-- Local policy iteration sequence $(\alpha_k)_{k \in \mathbb{N}}$ on $[t_l, t_{l+1}]$. -/
noncomputable def localPolicyIterationSeq (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (vHat : E → ℝ) (t_l t_next : ℝ)
    (α₀ : ℝ → E → U) : ℕ → ℝ → E → U
  | 0 => α₀
  | k + 1 => policyIterGreedyUpdate g R (policyIterInterpolatedValue f g c R
      (localPolicyIterationSeq f g c R vHat t_l t_next α₀ k) vHat t_l t_next)
@[simp, grind =]
theorem localPolicyIterationSeq_zero (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (vHat : E → ℝ) (t_l t_next : ℝ) (α₀ : ℝ → E → U) :
    localPolicyIterationSeq f g c R vHat t_l t_next α₀ 0 = α₀ := by rfl
@[simp, grind =]
theorem localPolicyIterationSeq_succ (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (vHat : E → ℝ) (t_l t_next : ℝ)
    (α₀ : ℝ → E → U) (k : ℕ) :
    localPolicyIterationSeq f g c R vHat t_l t_next α₀ (k + 1) =
      policyIterGreedyUpdate g R (policyIterInterpolatedValue f g c R
        (localPolicyIterationSeq f g c R vHat t_l t_next α₀ k) vHat t_l t_next) := by rfl

section LinearizedPDE
variable {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E} {c : ℝ → E → ℝ}
  {R : ℝ → (U →L[ℝ] U)} {vHat : E → ℝ} {α_k : ℝ → E → U} {v_k : ℝ → E → ℝ}
  {t_l t_next ℓ₀ : ℝ} {x : E}

omit [CompleteSpace U] in
/-- Exact PDE-to-trajectory evaluation identity for a classical $C^1$ solution of the linearized
Bellman PDE for $\alpha_k$ on $[t_l, t_{l+1}] \times \Omega$. -/
theorem policyStageCost_eq_of_linearizedBellmanPDE {y_k : ℝ → E}
    (hy_k : IsClosedLoopTrajOn f g Ω α_k t_l t_next x y_k)
    (hv_reg : ∀ t ∈ Icc t_l t_next, ∀ z ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry v_k) (t, z))
    (hpde : ∀ t ∈ Icc t_l t_next, ∀ z ∈ Ω, -deriv (fun s ↦ v_k s z) t -
      ⟪gradient (v_k t) z, controlAffineRHS f g t z (α_k t z)⟫_ℝ -
      quadControlRunningCost c R t z (α_k t z) = 0)
    (hv_term : ∀ z ∈ Ω, v_k t_next z = vHat z) :
    policyStageCost c R vHat α_k t_l t_next y_k = v_k t_l x := by
  have hadm := hy_k.isAdmissibleControlTrajOn
  have hv_traj : ∀ t ∈ Icc t_l t_next, ContDiffAt ℝ 1 (Function.uncurry v_k) (t, y_k t) :=
    fun t ht ↦ hv_reg t ht (y_k t) (hadm.mem_domain t ht)
  have hint_eq : (∫ t in t_l..t_next, (deriv (fun τ ↦ v_k τ (y_k t)) t +
      fderiv ℝ (v_k t) (y_k t) (controlAffineRHS f g t (y_k t) (α_k t (y_k t))))) =
      - ∫ t in t_l..t_next, quadControlRunningCost c R t (y_k t) (α_k t (y_k t)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have h := hpde t (uIcc_of_le hadm.le ▸ ht) (y_k t) (hadm.mem_domain t (uIcc_of_le hadm.le ▸ ht))
    rw [← inner_gradient_left]; linarith
  have h1 : vHat (y_k t_next) - v_k t_l x =
      - ∫ t in t_l..t_next, quadControlRunningCost c R t (y_k t) (α_k t (y_k t)) := by
    rw [← hv_term (y_k t_next) hadm.terminal_mem, ← hadm.init_eq,
      hadm.sub_eq_integral_deriv_add_fderiv hv_traj, hint_eq]
  rw [policyStageCost_apply, bolzaStageCost_apply]; linarith

/-- **Howard continuous-time policy improvement identity**: if $v_k$ is $C^1$ and solves the
linearized Bellman PDE for $\alpha_k$ on $[t_l, t_{l+1}] \times \Omega$ with terminal value
$\hat v$, then along any closed-loop trajectory $y_{k+1}$ of
$\alpha_{k+1} = \mathrm{optimalFeedbackLaw}\,g\,R\,v_k$ in $\Omega$,
$\mathrm{policyStageCost}(\alpha_{k+1}, y_{k+1}) + \int_{t_l}^{t_{l+1}}
\langle \alpha_{k+1} - \alpha_k, R (\alpha_{k+1} - \alpha_k)\rangle\,dt = v_k(t_l, x)$. -/
theorem policyStageCost_optimalFeedbackLaw_add_integral_eq {y_next : ℝ → E}
    (hy_next : IsClosedLoopTrajOn f g Ω (optimalFeedbackLaw g R v_k) t_l t_next x y_next)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc t_l t_next ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc t_l t_next))
    (hR_symm : ∀ t ∈ Icc t_l t_next, ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ)
    (hℓ₀ : 0 < ℓ₀) (hR_coerc : ∀ t ∈ Icc t_l t_next, ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ)
    (hv_reg : ∀ t ∈ Icc t_l t_next, ∀ z ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry v_k) (t, z))
    (hpde : ∀ t ∈ Icc t_l t_next, ∀ z ∈ Ω, -deriv (fun s ↦ v_k s z) t -
      ⟪gradient (v_k t) z, controlAffineRHS f g t z (α_k t z)⟫_ℝ -
      quadControlRunningCost c R t z (α_k t z) = 0)
    (hv_term : ∀ z ∈ Ω, v_k t_next z = vHat z) :
    policyStageCost c R vHat (optimalFeedbackLaw g R v_k) t_l t_next y_next +
      (∫ t in t_l..t_next, ⟪optimalFeedbackLaw g R v_k t (y_next t) - α_k t (y_next t),
        R t (optimalFeedbackLaw g R v_k t (y_next t) - α_k t (y_next t))⟫_ℝ) = v_k t_l x := by
  set α_next := optimalFeedbackLaw g R v_k
  have hadm := hy_next.isAdmissibleControlTrajOn
  have hℓ_ii := intervalIntegrable_quadControlRunningCost_of_continuousOn hadm.le hc_cont hR_cont
    hadm.continuousOn hadm.mem_domain hadm.memLp_control
  have hv_traj : ∀ t ∈ Icc t_l t_next, ContDiffAt ℝ 1 (Function.uncurry v_k) (t, y_next t) :=
    fun t ht ↦ hv_reg t ht (y_next t) (hadm.mem_domain t ht)
  have hpt : ∀ t ∈ Icc t_l t_next,
      ⟪α_next t (y_next t) - α_k t (y_next t), R t (α_next t (y_next t) - α_k t (y_next t))⟫_ℝ =
        -((deriv (fun τ ↦ v_k τ (y_next t)) t +
            fderiv ℝ (v_k t) (y_next t) (controlAffineRHS f g t (y_next t) (α_next t (y_next t)))) +
          quadControlRunningCost c R t (y_next t) (α_next t (y_next t))) := fun t ht ↦ by
    have hcomp := hamiltonian_eq_optimalFeedbackLaw_add_quad f g c v_k (y_next t)
      (α_k t (y_next t)) (hR_symm t ht) hℓ₀ (hR_coerc t ht)
    have hlin := hpde t ht (y_next t) (hadm.mem_domain t ht)
    have hneg_sq : ⟪α_next t (y_next t) - α_k t (y_next t),
        R t (α_next t (y_next t) - α_k t (y_next t))⟫_ℝ =
        ⟪α_k t (y_next t) - α_next t (y_next t),
          R t (α_k t (y_next t) - α_next t (y_next t))⟫_ℝ := by
      have hsub : α_next t (y_next t) - α_k t (y_next t) =
          -(α_k t (y_next t) - α_next t (y_next t)) := by abel
      rw [hsub, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    rw [hneg_sq, ← inner_gradient_left]; linarith
  have hint_eq : (∫ t in t_l..t_next,
      ⟪α_next t (y_next t) - α_k t (y_next t), R t (α_next t (y_next t) - α_k t (y_next t))⟫_ℝ) =
      -((v_k t_next (y_next t_next) - v_k t_l (y_next t_l)) +
        ∫ t in t_l..t_next, quadControlRunningCost c R t (y_next t) (α_next t (y_next t))) := by
    rw [hadm.sub_eq_integral_deriv_add_fderiv hv_traj,
      ← intervalIntegral.integral_add (hadm.intervalIntegrable_deriv_add_fderiv hv_traj) hℓ_ii,
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t ht ↦ hpt t (uIcc_of_le hadm.le ▸ ht)
  rw [hint_eq, hv_term (y_next t_next) hadm.terminal_mem, hadm.init_eq,
    policyStageCost_apply, bolzaStageCost_apply]; ring

/-- **Howard continuous-time policy improvement inequality**: under the hypotheses of
`policyStageCost_optimalFeedbackLaw_add_integral_eq` with `closedLoopTrajectory` of
`optimalFeedbackLaw g R v_k` staying in `Ω`, $v^{\alpha_{k+1}}(t_l, x) \le v_k(t_l, x)$. -/
theorem localPolicyEval_optimalFeedbackLaw_le
    (hcl : IsClosedLoopTrajOn f g Ω (optimalFeedbackLaw g R v_k) t_l t_next x
      (closedLoopTrajectory f g (optimalFeedbackLaw g R v_k) t_l t_next x))
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc t_l t_next ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc t_l t_next))
    (hR_symm : ∀ t ∈ Icc t_l t_next, ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ)
    (hℓ₀ : 0 < ℓ₀) (hR_coerc : ∀ t ∈ Icc t_l t_next, ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ)
    (hv_reg : ∀ t ∈ Icc t_l t_next, ∀ z ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry v_k) (t, z))
    (hpde : ∀ t ∈ Icc t_l t_next, ∀ z ∈ Ω, -deriv (fun s ↦ v_k s z) t -
      ⟪gradient (v_k t) z, controlAffineRHS f g t z (α_k t z)⟫_ℝ -
      quadControlRunningCost c R t z (α_k t z) = 0)
    (hv_term : ∀ z ∈ Ω, v_k t_next z = vHat z) :
    localPolicyEval f g c R (optimalFeedbackLaw g R v_k) vHat t_l t_next x ≤ v_k t_l x := by
  set y_next := closedLoopTrajectory f g (optimalFeedbackLaw g R v_k) t_l t_next x
  have hid := policyStageCost_optimalFeedbackLaw_add_integral_eq hcl hc_cont hR_cont
    hR_symm hℓ₀ hR_coerc hv_reg hpde hv_term
  have hint_nn : 0 ≤ ∫ t in t_l..t_next,
      ⟪optimalFeedbackLaw g R v_k t (y_next t) - α_k t (y_next t),
        R t (optimalFeedbackLaw g R v_k t (y_next t) - α_k t (y_next t))⟫_ℝ :=
    intervalIntegral.integral_nonneg hcl.le fun t ht ↦
      (mul_nonneg hℓ₀.le (sq_nonneg _)).trans (hR_coerc t ht _)
  rw [localPolicyEval_apply]; linarith
end LinearizedPDE
end GreedyAndHoward
end LocalPolicyIteration

/-! ### 6. Domain-Authentic Optimal Feedback and Strict Policy Improvement Witness on
`EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma memLp_two_of_continuousOn_Icc {U : Type*} [NormedAddCommGroup U]
    {t₀ t₁ : ℝ} {u : ℝ → U}
    (hu : ContinuousOn u (Icc t₀ t₁)) : MemLp u 2 (volume.restrict (Icc t₀ t₁)) := by
  have : Fact (volume (Icc t₀ t₁) < ∞) := ⟨measure_Icc_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  exact MemLp.of_bound (hu.aestronglyMeasurable measurableSet_Icc) M
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hM))

private lemma gradient_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (z : E) : gradient (fun w : E ↦ ‖w‖ ^ 2) z = (2 : ℝ) • z := by
  apply (toDual ℝ E).injective; ext w; simp [toDual_gradient]

/-- **Strict Howard policy improvement and optimal feedback verification on
`EuclideanSpace ℝ (Fin 2)`**: for $\dot y = u$ on $[0, 1]$ with running cost $\|u\|^2$ and
terminal cost $\|y(1)\|^2$, one Howard greedy step from $\alpha_0 = 0$ ($v_0(t, z) = \|z\|^2$)
yields $\alpha_1(t, z) = -z$ with $v^*(0, x) = \frac{1}{2}\|x\|^2 <
v^{\alpha_1}(0, x) = \frac{1 + e^{-2}}{2}\|x\|^2 < v^{\alpha_0}(0, x) = \|x\|^2$ for $x \ne 0$. -/
theorem strict_policy_improvement_integrator_euclidean_fin2
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let idE2 : E2 →L[ℝ] E2 := ContinuousLinearMap.id ℝ E2
    let f : ℝ → E2 → E2 := 0
    let g : ℝ → E2 → (E2 →L[ℝ] E2) := fun _ _ ↦ idE2
    let c : ℝ → E2 → ℝ := 0
    let R : ℝ → (E2 →L[ℝ] E2) := fun _ ↦ idE2
    let c_T : E2 → ℝ := fun z ↦ ‖z‖ ^ 2
    let v₀ : ℝ → E2 → ℝ := fun _ z ↦ ‖z‖ ^ 2
    let α₁ : ℝ → E2 → E2 := optimalFeedbackLaw g R v₀
    optimalValueFun f g Set.univ c R c_T 1 0 x < localPolicyEval f g c R α₁ c_T 0 1 x ∧
      localPolicyEval f g c R α₁ c_T 0 1 x < localPolicyEval f g c R 0 c_T 0 1 x := by
  intro E2 idE2 f g c R c_T v₀ α₁
  have hα₁_eq : ∀ t z, α₁ t z = -z := fun t z ↦ by
    dsimp only [α₁]; rw [optimalFeedbackLaw_apply]
    simp only [R, g, idE2, clmInv_id, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      v₀, gradient_norm_sq, smul_smul]; norm_num
  have : Fact (volume (Icc (0 : ℝ) 1) < ∞) := ⟨measure_Icc_lt_top⟩
  have hy₀ : IsClosedLoopTrajOn f g Set.univ 0 0 1 x (fun _ ↦ x) := by
    rw [isClosedLoopTrajOn_iff]
    refine IsAdmissibleControlTrajOn.of_hasDerivAt zero_le_one continuousOn_const
      (fun _ _ ↦ mem_univ _) rfl MemLp.zero
      ((integrableOn_const (C := (0 : E2)) (hs := measure_Icc_lt_top.ne)).congr_fun
        (fun _ _ ↦ by simp [f, g, controlAffineRHS_apply]) measurableSet_Icc) fun t _ ↦ ?_
    simpa [f, g, controlAffineRHS_apply] using hasDerivAt_const t x
  have hy₁ : IsClosedLoopTrajOn f g Set.univ α₁ 0 1 x (fun t ↦ Real.exp (-t) • x) := by
    rw [isClosedLoopTrajOn_iff]
    have hy_cont : Continuous (fun t : ℝ ↦ Real.exp (-t) • x) :=
      (Real.continuous_exp.comp continuous_neg).smul continuous_const
    have hu_cont : Continuous (fun t : ℝ ↦ α₁ t (Real.exp (-t) • x)) :=
      (funext fun t ↦ hα₁_eq t _) ▸ hy_cont.neg
    refine IsAdmissibleControlTrajOn.of_hasDerivAt zero_le_one hy_cont.continuousOn
      (fun _ _ ↦ mem_univ _) (by simp) (memLp_two_of_continuousOn_Icc hu_cont.continuousOn)
      ((hu_cont.continuousOn.integrableOn_Icc).congr_fun
        (fun s _ ↦ by simp [f, g, idE2, controlAffineRHS_apply]) measurableSet_Icc) fun t _ ↦ ?_
    simpa [f, g, idE2, controlAffineRHS_apply, hα₁_eq, neg_smul] using
      ((hasDerivAt_neg t).exp.smul_const x)
  have heq₀ : EqOn (fun _ ↦ x) (closedLoopTrajectory f g 0 0 1 x) (Icc 0 1) :=
    hy₀.eq_on_closedLoopTrajectory (L_f := 0) (L_g := 0) (L_α := 0)
      continuousOn_const continuousOn_const
      (fun _ _ _ _ ↦ by simp [f]) (fun _ _ _ _ ↦ by simp [g]) (fun _ _ _ _ ↦ by simp)
  have heq₁ : EqOn (fun t ↦ Real.exp (-t) • x) (closedLoopTrajectory f g α₁ 0 1 x) (Icc 0 1) :=
    hy₁.eq_on_closedLoopTrajectory (L_f := 0) (L_g := 0) (L_α := 1) continuousOn_const
      (continuous_snd.neg.continuousOn.congr fun p _ ↦ hα₁_eq p.1 p.2)
      (fun _ _ _ _ ↦ by simp [f]) (fun _ _ _ _ ↦ by simp [g])
      (fun t _ z₁ z₂ ↦ by rw [hα₁_eq, hα₁_eq, one_mul, neg_sub_neg, norm_sub_rev])
  have heval₀ : localPolicyEval f g c R 0 c_T 0 1 x = ‖x‖ ^ 2 := by
    rw [localPolicyEval_apply, policyStageCost_apply,
      ← bolzaStageCost_congr_ae zero_le_one Filter.EventuallyEq.rfl heq₀]
    simp [bolzaStageCost_apply, quadControlRunningCost_apply, c, c_T]
  have heval₁ : localPolicyEval f g c R α₁ c_T 0 1 x = ((1 + Real.exp (-2)) / 2) * ‖x‖ ^ 2 := by
    rw [localPolicyEval_apply, policyStageCost_apply, ← bolzaStageCost_congr_ae zero_le_one
      ((ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun t ht ↦ congrArg (α₁ t) (heq₁ ht))) heq₁]
    have hrun : ∀ t : ℝ,
        quadControlRunningCost c R t (Real.exp (-t) • x) (α₁ t (Real.exp (-t) • x)) =
          Real.exp (-2 * t) * ‖x‖ ^ 2 := fun t ↦ by
      rw [quadControlRunningCost_apply, hα₁_eq]
      simp only [c, Pi.zero_apply, zero_add, R, idE2, ContinuousLinearMap.id_apply,
        inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hint_exp : (∫ t in (0 : ℝ)..1, Real.exp (-2 * t)) = (1 - Real.exp (-2)) / 2 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * Real.exp (-2 * s)) (Real.exp (-2 * t)) t :=
        fun t _ ↦ (((hasDerivAt_id' t).const_mul (-2)).exp.const_mul
          (-(1 / 2 : ℝ))).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
      norm_num; ring
    have hterm : c_T (Real.exp (-(1 : ℝ)) • x) = Real.exp (-2) * ‖x‖ ^ 2 := by
      dsimp only [c_T]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
      ring_nf
    rw [bolzaStageCost_apply]; simp_rw [hrun]
    rw [intervalIntegral.integral_mul_const, hint_exp, hterm]; ring
  rw [optimalValueFun_integrator_euclidean_fin2 x, heval₁, heval₀]
  have hx_sq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have hexp_lt_one : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  constructor <;> nlinarith

end Witnesses
end Papers.arxiv_2104_06108

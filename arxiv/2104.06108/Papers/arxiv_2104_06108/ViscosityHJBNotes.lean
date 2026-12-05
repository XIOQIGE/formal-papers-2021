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

public import Papers.arxiv_2104_06108.ViscosityHJB

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 2 HJB Counterexamples and Sharp Repairs

This module formalizes exact linear-quadratic counterexamples to the printed forward time-derivative
sign (`main.tex:414`) and literal control-independent growth bound (`main.tex:410`) together with
its sharp coercivity repair under standard Lean axioms for Section 2 of Oster, Sallandt, and
Schneider (`arXiv:2104.06108`).

## Main declarations

* `Papers.arxiv_2104_06108.optimalValueFun_quadIntegrator_fin_two`,
  `Papers.arxiv_2104_06108.isTerminalHJBViscositySolution_quadIntegrator_fin_two`,
  `Papers.arxiv_2104_06108.not_isForwardSignPrintedHJBSolution_quadIntegrator_fin_two`:
  exact quadratic-integrator witness refuting `IsForwardSignPrintedHJBSolution`.
* `Papers.arxiv_2104_06108.coerciveRiccatiCoeff`,
  `Papers.arxiv_2104_06108.optimalValueFun_coerciveLQR_fin_two`,
  `Papers.arxiv_2104_06108.isTerminalHJBViscositySolution_coerciveLQR_fin_two`,
  `Papers.arxiv_2104_06108.not_isForwardSignPrintedHJBSolution_coerciveLQR_fin_two`:
  strictly coercive running- and terminal-cost LQR witness refuting
  `IsForwardSignPrintedHJBSolution`.
* `Papers.arxiv_2104_06108.linear_control_bound_indep_of_control_implies_g_zero`,
  `Papers.arxiv_2104_06108.exists_euclidean_fin_two_counterexample_to_control_independent_growth`,
  `Papers.arxiv_2104_06108.repaired_controlAffineRHS_growth_dominated_by_coercivity`:
  refutation of the control-independent growth inequality and its sharp coercivity repair.

## Source correspondence

* `main.tex` (`arXiv:2104.06108`):
  - Lines 388, 407–417 (Theorem 2 standing assumptions, growth bound, and HJB PDE).

## Formalization notes

* Line 414 prints $+\partial_t v^*(t, x) + \sup_u [-\nabla v^*(t, x)\cdot(f + gu) - \ell] = 0$
  with terminal condition $v^*(T, \cdot) = c_T$; for terminal-value minimization the backward HJB
  equation carries $-\partial_t v^* + H = 0$, proved via explicit non-coercive and strictly
  coercive LQR witnesses on `EuclideanSpace ℝ (Fin 2)`.
* Line 410 omits $\|u\|^\sigma$ from the growth bound $\|f(x,u)\| \le f_K(1 + \|x\|^\sigma)$
  (forcing $g(t, x) = 0$); the sharp condition adds $\|u\|^\sigma$ with $\sigma < \delta$.
-/

public section

namespace Papers.arxiv_2104_06108

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

section LQRSignCounterexamples

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private abbrev idE2 : E2 →L[ℝ] E2 := ContinuousLinearMap.id ℝ E2

private theorem contDiff_prod_snd_norm_sq : ContDiff ℝ 1 (fun q : ℝ × E2 ↦ ‖q.2‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp contDiff_snd

private theorem hjbHamiltonian_fin_two_sq_smul (c : ℝ → E2 → ℝ) (t a : ℝ) (x : E2) :
    hjbHamiltonian (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2) c (fun _ ↦ idE2) t x
        (gradient (fun z ↦ a * ‖z‖ ^ 2) x) = -c t x + a ^ 2 * ‖x‖ ^ 2 := by
  have hgrad : gradient (fun z : E2 ↦ a * ‖z‖ ^ 2) x = (2 * a) • x := by
    rw [show (fun z : E2 ↦ a * ‖z‖ ^ 2) = fun z ↦ (2 * a) / 2 * ‖z‖ ^ 2 + 0 by ext z; ring]
    exact TauCeti.gradient_mul_norm_sq_add (2 * a) 0 x
  have hR : ∀ u : E2, (1 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, idE2 u⟫_ℝ := fun u ↦ by simp
  rw [hjbHamiltonian_eq_quadratic_closed_form (ℓ₀ := 1) _ _ _ _ x _
    (fun _ _ ↦ rfl) zero_lt_one hR, hgrad]
  have hS : (coerciveOperatorEquiv (R_op := idE2) zero_lt_one hR).symm ((2 * a) • x) =
      (2 * a) • x := by
    simpa using apply_coerciveOperatorEquiv_symm (R_op := idE2) zero_lt_one hR ((2 * a) • x)
  simp only [Pi.zero_apply, inner_zero_right, neg_zero, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, hS, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

private theorem lqr_fin_two_bolza_eq {p : ℝ → ℝ} {c_run c_term t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp_cd : ∀ s ∈ Icc t 1, ∀ z : E2, ContDiffAt ℝ 1 (fun q : ℝ × E2 ↦ p q.1) (s, z))
    (hp_deriv : ∀ s ∈ Icc t 1, HasDerivAt p (p s ^ 2 - c_run) s) (hp_end : p 1 = c_term)
    {x : E2} {u y : ℝ → E2}
    (hy : IsAdmissibleControlTrajOn (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2) Set.univ t 1 x u y) :
    bolzaStageCost (fun _ (z : E2) ↦ c_run * ‖z‖ ^ 2) (fun _ ↦ idE2)
        (fun z ↦ c_term * ‖z‖ ^ 2) t 1 u y =
      p t * ‖x‖ ^ 2 + ∫ s in t..1, ‖u s + p s • y s‖ ^ 2 := by
  let V : ℝ → E2 → ℝ := fun s z ↦ p s * ‖z‖ ^ 2
  have hV_cd : ∀ s ∈ Icc t 1, ContDiffAt ℝ 1 (Function.uncurry V) (s, y s) := fun s hs ↦
    (hp_cd s hs (y s)).mul contDiff_prod_snd_norm_sq.contDiffAt
  have hftc := hy.sub_eq_integral_deriv_add_fderiv hV_cd
  rw [hy.init_eq] at hftc
  have hint : EqOn (fun s ↦ deriv (fun τ ↦ V τ (y s)) s +
      fderiv ℝ (V s) (y s) (controlAffineRHS (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2) s (y s) (u s)))
      (fun s ↦ (p s ^ 2 - c_run) * ‖y s‖ ^ 2 + 2 * p s * ⟪y s, u s⟫_ℝ) (Icc t 1) := fun s hs ↦ by
    have hdt := (hp_deriv s hs).mul_const (‖y s‖ ^ 2)
    have hfx : HasFDerivAt (V s) (p s • (2 • innerSL ℝ (y s))) (y s) :=
      (hasStrictFDerivAt_norm_sq (y s)).hasFDerivAt.const_mul (p s)
    dsimp only; rw [hdt.deriv, hfx.fderiv, controlAffineRHS_apply]
    simp only [Pi.zero_apply, ContinuousLinearMap.id_apply, zero_add, smul_apply,
      innerSL_apply_apply, smul_eq_mul]; ring
  have hftc_eq : c_term * ‖y 1‖ ^ 2 - p t * ‖x‖ ^ 2 =
      ∫ s in t..1, ((p s ^ 2 - c_run) * ‖y s‖ ^ 2 + 2 * p s * ⟪y s, u s⟫_ℝ) := by
    rw [← show V 1 (y 1) - V t x = c_term * ‖y 1‖ ^ 2 - p t * ‖x‖ ^ 2 by dsimp [V]; rw [hp_end],
      hftc]
    exact intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le ht.2] at hs; exact hint hs
  have hc_cont : Continuous (Function.uncurry (fun (_ : ℝ) (z : E2) ↦ c_run * ‖z‖ ^ 2)) :=
    continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2)
  have hi_run : IntervalIntegrable (fun s ↦ c_run * ‖y s‖ ^ 2 + ‖u s‖ ^ 2) volume t 1 := by
    simpa [quadControlRunningCost_apply] using intervalIntegrable_quadControlRunningCost ht.2
      hc_cont (continuous_const : Continuous fun _ : ℝ ↦ idE2) hy.continuousOn hy.memLp_control
  have hi_ftc : IntervalIntegrable
      (fun s ↦ (p s ^ 2 - c_run) * ‖y s‖ ^ 2 + 2 * p s * ⟪y s, u s⟫_ℝ) volume t 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mp
        (hy.intervalIntegrable_deriv_add_fderiv hV_cd)).congr_fun hint measurableSet_Icc)
  have hsq_int : (∫ s in t..1, ‖u s + p s • y s‖ ^ 2) =
      ∫ s in t..1, (((p s ^ 2 - c_run) * ‖y s‖ ^ 2 + 2 * p s * ⟪y s, u s⟫_ℝ) +
        (c_run * ‖y s‖ ^ 2 + ‖u s‖ ^ 2)) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
        real_inner_comm (u s) (y s), mul_pow, sq_abs]; ring
  rw [bolzaStageCost_apply, show (∫ s in t..1, quadControlRunningCost
      (fun _ (z : E2) ↦ c_run * ‖z‖ ^ 2) (fun _ ↦ idE2) s (y s) (u s)) =
      ∫ s in t..1, (c_run * ‖y s‖ ^ 2 + ‖u s‖ ^ 2) from
    intervalIntegral.integral_congr fun s _ ↦ by simp [quadControlRunningCost_apply],
    hsq_int, intervalIntegral.integral_add hi_ftc hi_run, ← hftc_eq]
  ring

private theorem lqr_fin_two_optimalValueFun {p : ℝ → ℝ} {c_run c_term t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hc_run : 0 ≤ c_run) (hc_term : 0 ≤ c_term)
    (hp_cd : ∀ s ∈ Icc t 1, ∀ z : E2, ContDiffAt ℝ 1 (fun q : ℝ × E2 ↦ p q.1) (s, z))
    (hp_deriv : ∀ s ∈ Icc t 1, HasDerivAt p (p s ^ 2 - c_run) s) (hp_end : p 1 = c_term)
    {x : E2} {u_opt y_opt : ℝ → E2}
    (hy_opt : IsAdmissibleControlTrajOn (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2)
      Set.univ t 1 x u_opt y_opt)
    (hopt_zero : ∀ s ∈ Icc t 1, u_opt s + p s • y_opt s = 0) :
    optimalValueFun (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2) Set.univ
        (fun _ z ↦ c_run * ‖z‖ ^ 2) (fun _ ↦ idE2) (fun z ↦ c_term * ‖z‖ ^ 2) 1 t x =
      p t * ‖x‖ ^ 2 := by
  let c : ℝ → E2 → ℝ := fun _ z ↦ c_run * ‖z‖ ^ 2
  let R : ℝ → (E2 →L[ℝ] E2) := fun _ ↦ idE2
  let c_T : E2 → ℝ := fun z ↦ c_term * ‖z‖ ^ 2
  have hne : (admissibleCostSet 0 (fun _ _ ↦ idE2) Set.univ c R c_T t 1 x).Nonempty :=
    ⟨_, bolzaStageCost_mem_admissibleCostSet hy_opt⟩
  have hbdd : BddBelow (admissibleCostSet 0 (fun _ _ ↦ idE2) Set.univ c R c_T t 1 x) :=
    bddBelow_admissibleCostSet x (fun _ _ z _ ↦ mul_nonneg hc_run (sq_nonneg ‖z‖))
      (fun _ _ v ↦ by simp [R]) ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ mul_nonneg hc_term (sq_nonneg _)⟩
  refine le_antisymm ?_ ?_
  · have hle := localBellmanValue_le_of_admissible hbdd hy_opt
    rw [← optimalValueFun_def, lqr_fin_two_bolza_eq ht hp_cd hp_deriv hp_end hy_opt] at hle
    have hint_zero : (∫ s in t..1, ‖u_opt s + p s • y_opt s‖ ^ 2) = 0 :=
      (intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.2] at hs; rw [hopt_zero s hs, norm_zero, sq, zero_mul]).trans
        intervalIntegral.integral_zero
    rwa [hint_zero, add_zero] at hle
  · rw [optimalValueFun_def]
    refine le_localBellmanValue hne fun u y hy ↦ ?_
    rw [lqr_fin_two_bolza_eq ht hp_cd hp_deriv hp_end hy]
    have hnonneg : 0 ≤ ∫ s in t..1, ‖u s + p s • y s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.2 fun s _ ↦ sq_nonneg _
    linarith

private theorem lqr_fin_two_isTerminalHJBViscositySolution {p : ℝ → ℝ} {c_run c_term : ℝ}
    (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_cd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : E2, ContDiffAt ℝ 1 (fun q : ℝ × E2 ↦ p q.1) (t, z))
    (hp_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt p (p t ^ 2 - c_run) t) (hp_end : p 1 = c_term) :
    IsTerminalHJBViscositySolution (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2)
      (fun _ z ↦ c_run * ‖z‖ ^ 2) (fun _ ↦ idE2) (fun z ↦ c_term * ‖z‖ ^ 2) 1
      (fun t z ↦ p t * ‖z‖ ^ 2) := by
  let v : ℝ → E2 → ℝ := fun t z ↦ p t * ‖z‖ ^ 2
  have hcont : ContinuousOn (Function.uncurry v) (Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    (hp_cont.comp continuousOn_fst fun (q : ℝ × E2) (hq : q ∈ Icc 0 1 ×ˢ Set.univ) ↦ hq.1).mul
      ((continuous_norm.comp continuous_snd).pow 2).continuousOn
  have hcd : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo (0 : ℝ) 1 ×ˢ Set.univ) := fun q hq ↦
    ((hp_cd q.1 hq.1 q.2).mul contDiff_prod_snd_norm_sq.contDiffAt).contDiffWithinAt
  have hpde : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : E2,
      -deriv (fun τ ↦ v τ x) t + hjbHamiltonian (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2)
        (fun _ z ↦ c_run * ‖z‖ ^ 2) (fun _ ↦ idE2) t x (gradient (v t) x) = 0 := fun t ht x ↦ by
    have hdt := ((hp_deriv t ht).mul_const (‖x‖ ^ 2)).deriv
    have hH : hjbHamiltonian (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2) (fun _ z ↦ c_run * ‖z‖ ^ 2)
        (fun _ ↦ idE2) t x (gradient (v t) x) = (p t ^ 2 - c_run) * ‖x‖ ^ 2 := by
      change hjbHamiltonian _ _ _ _ t x (gradient (fun z ↦ p t * ‖z‖ ^ 2) x) = _
      rw [hjbHamiltonian_fin_two_sq_smul]; ring
    rw [hdt, hH, neg_add_cancel]
  exact isTerminalHJBViscositySolution_iff.mpr ⟨hcont, fun x ↦ by simp [hp_end],
    (isHJBSubsolutionOn_and_supersolutionOn_iff_eq_zero_of_contDiffOn hcd).mpr hpde⟩

private theorem lqr_fin_two_not_isForwardSignPrinted {p : ℝ → ℝ} {c_run c_term : ℝ}
    (hp_cd : ContDiffAt ℝ 1 (fun q : ℝ × E2 ↦ p q.1) (1 / 2, WithLp.toLp 2 ![1, 0]))
    (hp_deriv : HasDerivAt p (p (1 / 2) ^ 2 - c_run) (1 / 2))
    (hp_pos : 0 < p (1 / 2) ^ 2 - c_run) :
    ¬ IsForwardSignPrintedHJBSolution (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2)
        (fun _ z ↦ c_run * ‖z‖ ^ 2) (fun _ ↦ idE2) (fun z ↦ c_term * ‖z‖ ^ 2) 1
        (fun t z ↦ p t * ‖z‖ ^ 2) := by
  intro hfwd
  let v : ℝ → E2 → ℝ := fun t z ↦ p t * ‖z‖ ^ 2
  let x₀ : E2 := WithLp.toLp 2 ![1, 0]
  have hx₀_sq : ‖x₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; norm_num [x₀, Fin.sum_univ_two]
  have hcd : ContDiffAt ℝ 1 (Function.uncurry v) (1 / 2, x₀) :=
    hp_cd.mul contDiff_prod_snd_norm_sq.contDiffAt
  have hmax : IsLocalMax (fun q : ℝ × E2 ↦ v q.1 q.2 - v q.1 q.2) (1 / 2, x₀) := by
    simp only [sub_self]; exact isLocalMax_const
  have hineq := (isForwardSignPrintedHJBSolution_iff.mp hfwd).2.2.1 (1 / 2)
    (by constructor <;> norm_num) x₀ v hcd hmax
  have hdt : deriv (fun τ ↦ v τ x₀) (1 / 2) = p (1 / 2) ^ 2 - c_run := by
    rw [show (fun τ ↦ v τ x₀) = fun τ ↦ p τ * ‖x₀‖ ^ 2 from rfl,
      (hp_deriv.mul_const (‖x₀‖ ^ 2)).deriv, hx₀_sq, mul_one]
  have hH_val : hjbHamiltonian (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2) (fun _ z ↦ c_run * ‖z‖ ^ 2)
      (fun _ ↦ idE2) (1 / 2) x₀ (gradient (v (1 / 2)) x₀) = p (1 / 2) ^ 2 - c_run := by
    change hjbHamiltonian _ _ _ _ (1 / 2) x₀ (gradient (fun z ↦ p (1 / 2) * ‖z‖ ^ 2) x₀) = _
    rw [hjbHamiltonian_fin_two_sq_smul, hx₀_sq]; ring
  rw [hdt, hH_val] at hineq; linarith

private theorem contDiffAt_inv_two_sub {t : ℝ} (ht : t ≤ 1) (z : E2) :
    ContDiffAt ℝ 1 (fun q : ℝ × E2 ↦ (2 - q.1)⁻¹) (t, z) :=
  (contDiffAt_const.sub contDiffAt_fst).inv (by linarith)

private theorem hasDerivAt_inv_two_sub {t : ℝ} (ht : t ≤ 1) :
    HasDerivAt (fun s : ℝ ↦ (2 - s)⁻¹) ((2 - t)⁻¹ ^ 2 - 0) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t :=
    ((hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by norm_num)
  exact (hd.inv (by linarith)).congr_deriv (by rw [sub_zero, inv_pow]; ring)

/-- **Exact quadratic-integrator value function (`main.tex:414` counterexample).**
On $E = U = \mathbb{R}^2$ with $T = 1$, $f = 0$, $g = \mathrm{id}$, $c = 0$, $R = \mathrm{id}$,
and $c_T(x) = \|x\|^2$, we have $v^*(t, x) = \|x\|^2 / (2 - t)$ for all $t \in [0, 1]$ and $x$. -/
theorem optimalValueFun_quadIntegrator_fin_two (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    optimalValueFun (0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) Set.univ
        (0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
        (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ ‖z‖ ^ 2) 1 t x = ‖x‖ ^ 2 / (2 - t) := by
  let u_opt : ℝ → E2 := fun _ ↦ -(1 / (2 - t)) • x
  let y_opt : ℝ → E2 := fun s ↦ ((2 - s) / (2 - t)) • x
  have h2t : 2 - t ≠ 0 := by linarith [ht.2]
  have hy_opt : IsAdmissibleControlTrajOn (0 : ℝ → E2 → E2)
      (fun _ _ ↦ idE2) Set.univ t 1 x u_opt y_opt := by
    have hrhs : Continuous (fun s ↦ controlAffineRHS (0 : ℝ → E2 → E2)
        (fun _ _ ↦ idE2) s (y_opt s) (u_opt s)) := by
      simpa [controlAffineRHS_apply, u_opt] using
        (continuous_const : Continuous fun _ : ℝ ↦ -(1 / (2 - t)) • x)
    refine IsAdmissibleControlTrajOn.of_hasDerivAt ht.2
      (((continuous_const.sub continuous_id).div_const _).continuousOn.smul continuousOn_const)
      (fun _ _ ↦ mem_univ _) (by dsimp only [y_opt]; rw [div_self h2t, one_smul])
      (memLp_const _) hrhs.continuousOn.integrableOn_Icc fun s _ ↦ ?_
    have hlin : HasDerivAt (fun τ : ℝ ↦ (2 - τ) / (2 - t)) (-(1 / (2 - t))) s :=
      (((hasDerivAt_const s (2 : ℝ)).fun_sub (hasDerivAt_id s)).div_const (2 - t)).congr_deriv
        (by ring)
    exact (hlin.smul_const x).congr_deriv
      (by simp [controlAffineRHS_apply, u_opt])
  have hopt_zero : ∀ s ∈ Icc t 1, u_opt s + (2 - s)⁻¹ • y_opt s = 0 := fun s hs ↦ by
    have h2s : 2 - s ≠ 0 := by linarith [ht.1, hs.1, hs.2]
    dsimp only [u_opt, y_opt]
    rw [smul_smul, ← add_smul, show -(1 / (2 - t)) + (2 - s)⁻¹ * ((2 - s) / (2 - t)) = 0 by
      field_simp [h2s, h2t]; ring, zero_smul]
  have h := lqr_fin_two_optimalValueFun (p := fun s ↦ (2 - s)⁻¹) (c_run := 0) (c_term := 1)
    ht le_rfl zero_le_one (fun s hs z ↦ contDiffAt_inv_two_sub hs.2 z)
    (fun s hs ↦ hasDerivAt_inv_two_sub hs.2) (by norm_num) hy_opt hopt_zero
  rw [show (fun _ (z : E2) ↦ (0 : ℝ) * ‖z‖ ^ 2) = 0 by ext; simp,
    show (fun z : E2 ↦ (1 : ℝ) * ‖z‖ ^ 2) = fun z ↦ ‖z‖ ^ 2 by ext; simp] at h
  rw [h]; ring

/-- The quadratic-integrator value function $v^*(t, x) = \|x\|^2 / (2 - t)$ satisfies
`IsTerminalHJBViscositySolution`. -/
theorem isTerminalHJBViscositySolution_quadIntegrator_fin_two :
    IsTerminalHJBViscositySolution
      (0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ ‖z‖ ^ 2) 1 (fun t z ↦ ‖z‖ ^ 2 / (2 - t)) := by
  have hp_cont : ContinuousOn (fun t : ℝ ↦ (2 - t)⁻¹) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun t (ht : t ∈ Icc (0 : ℝ) 1) ↦
      show 2 - t ≠ 0 by linarith [ht.2]
  have h := lqr_fin_two_isTerminalHJBViscositySolution (p := fun t : ℝ ↦ (2 - t)⁻¹)
    (c_run := 0) (c_term := 1) hp_cont (fun t ht z ↦ contDiffAt_inv_two_sub ht.2.le z)
    (fun t ht ↦ hasDerivAt_inv_two_sub ht.2.le) (by norm_num)
  rwa [show (fun _ (z : E2) ↦ (0 : ℝ) * ‖z‖ ^ 2) = 0 by ext; simp,
    show (fun z : E2 ↦ (1 : ℝ) * ‖z‖ ^ 2) = fun z ↦ ‖z‖ ^ 2 by ext; simp,
    show (fun t (z : E2) ↦ (2 - t)⁻¹ * ‖z‖ ^ 2) = fun t z ↦ ‖z‖ ^ 2 / (2 - t) by
      ext t z; ring] at h

/-- **Refutation of printed forward sign (`main.tex:414`)**: the exact quadratic-integrator
optimal value function $v^*(t, x) = \|x\|^2 / (2 - t)$ does NOT satisfy
`IsForwardSignPrintedHJBSolution`. -/
theorem not_isForwardSignPrintedHJBSolution_quadIntegrator_fin_two :
    ¬ IsForwardSignPrintedHJBSolution
        (0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
        (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ ‖z‖ ^ 2) 1 (fun t z ↦ ‖z‖ ^ 2 / (2 - t)) := by
  have h := lqr_fin_two_not_isForwardSignPrinted (p := fun t : ℝ ↦ (2 - t)⁻¹) (c_run := 0)
    (c_term := 1) (contDiffAt_inv_two_sub (by norm_num) _)
    (hasDerivAt_inv_two_sub (by norm_num)) (by norm_num)
  rwa [show (fun _ (z : E2) ↦ (0 : ℝ) * ‖z‖ ^ 2) = 0 by ext; simp,
    show (fun z : E2 ↦ (1 : ℝ) * ‖z‖ ^ 2) = fun z ↦ ‖z‖ ^ 2 by ext; simp,
    show (fun t (z : E2) ↦ (2 - t)⁻¹ * ‖z‖ ^ 2) = fun t z ↦ ‖z‖ ^ 2 / (2 - t) by
      ext t z; ring] at h

/-- Riccati feedback coefficient $p(t) = \frac{3 e^{1 - t} + e^{t - 1}}{3 e^{1 - t} - e^{t - 1}}$
for the strictly coercive LQR problem on $[0, 1]$ with $c(t, x) = \|x\|^2$, $c_T(x) = 2 \|x\|^2$,
and $R = \mathrm{id}$. -/
noncomputable def coerciveRiccatiCoeff (t : ℝ) : ℝ :=
  (3 * Real.exp (1 - t) + Real.exp (t - 1)) / (3 * Real.exp (1 - t) - Real.exp (t - 1))

/-- Definitional unfolding of `coerciveRiccatiCoeff`. -/
theorem coerciveRiccatiCoeff_def :
    coerciveRiccatiCoeff = fun t : ℝ ↦
      (3 * Real.exp (1 - t) + Real.exp (t - 1)) / (3 * Real.exp (1 - t) - Real.exp (t - 1)) := by
  rfl

/-- Pointwise evaluation of `coerciveRiccatiCoeff`. -/
@[simp, grind =]
theorem coerciveRiccatiCoeff_apply (t : ℝ) :
    coerciveRiccatiCoeff t =
      (3 * Real.exp (1 - t) + Real.exp (t - 1)) / (3 * Real.exp (1 - t) - Real.exp (t - 1)) := by
  rfl

private theorem coerciveRiccatiDenom_pos {t : ℝ} (ht : t ≤ 1) :
    0 < 3 * Real.exp (1 - t) - Real.exp (t - 1) := by
  linarith [Real.exp_le_one_iff.mpr (show t - 1 ≤ 0 by linarith),
    Real.one_le_exp (show 0 ≤ 1 - t by linarith)]

private theorem hasDerivAt_coerciveRiccatiDenom (t : ℝ) :
    HasDerivAt (fun τ ↦ 3 * Real.exp (1 - τ) - Real.exp (τ - 1))
      (-(3 * Real.exp (1 - t) + Real.exp (t - 1))) t := by
  have hd : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by norm_num)
  have hd1 : HasDerivAt (fun τ : ℝ ↦ 3 * Real.exp (1 - τ)) (-3 * Real.exp (1 - t)) t :=
    (hd.exp.const_mul 3).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (τ - 1)) (Real.exp (t - 1)) t := by
    simpa using ((hasDerivAt_id t).sub_const 1).exp
  exact (hd1.fun_sub hd2).congr_deriv (by ring)

private theorem hasDerivAt_coerciveRiccatiCoeff {t : ℝ} (ht : t ≤ 1) :
    HasDerivAt coerciveRiccatiCoeff (coerciveRiccatiCoeff t ^ 2 - 1) t := by
  have hden_pos := coerciveRiccatiDenom_pos ht
  have hd : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by norm_num)
  have hd1 : HasDerivAt (fun τ : ℝ ↦ 3 * Real.exp (1 - τ)) (-3 * Real.exp (1 - t)) t :=
    (hd.exp.const_mul 3).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (τ - 1)) (Real.exp (t - 1)) t := by
    simpa using ((hasDerivAt_id t).sub_const 1).exp
  have hnum := (hd1.fun_add hd2).congr_deriv
    (show (-3 * Real.exp (1 - t) + Real.exp (t - 1) : ℝ) =
      -(3 * Real.exp (1 - t) - Real.exp (t - 1)) by ring)
  refine ((hnum.fun_div (hasDerivAt_coerciveRiccatiDenom t) hden_pos.ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ (coerciveRiccatiCoeff_apply τ).symm)).congr_deriv ?_
  rw [coerciveRiccatiCoeff_apply]; field_simp [hden_pos.ne']; ring

private theorem contDiffAt_coerciveRiccatiCoeff {t : ℝ} (ht : t ≤ 1) (z : E2) :
    ContDiffAt ℝ 1 (fun q : ℝ × E2 ↦ coerciveRiccatiCoeff q.1) (t, z) :=
  (((contDiff_const.mul (contDiff_const.sub contDiff_fst).exp).add
    (contDiff_fst.sub contDiff_const).exp).contDiffAt.div
    ((contDiff_const.mul (contDiff_const.sub contDiff_fst).exp).sub
      (contDiff_fst.sub contDiff_const).exp).contDiffAt
    (coerciveRiccatiDenom_pos ht).ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ (coerciveRiccatiCoeff_apply q.1).symm)

/-- **Strictly coercive LQR optimal value function (`main.tex:388, 414`)**: on
$E = U = \mathbb{R}^2$ with $T = 1$, $f = 0$, $g = \mathrm{id}$, $R = \mathrm{id}$, coercive
running cost $c(t, x) = \|x\|^2$, and coercive terminal cost $c_T(x) = 2 \|x\|^2$, we have
$v^*(t, x) = p(t) \|x\|^2$ for all $t \in [0, 1]$ and $x$, attained by the feedback trajectory
$y(s) = \frac{3 e^{1 - s} - e^{s - 1}}{3 e^{1 - t} - e^{t - 1}} x$ and $u(s) = -p(s) y(s)$. -/
theorem optimalValueFun_coerciveLQR_fin_two (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    optimalValueFun (0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) Set.univ
        (fun _ z ↦ ‖z‖ ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ 2 * ‖z‖ ^ 2) 1 t x = coerciveRiccatiCoeff t * ‖x‖ ^ 2 := by
  let D : ℝ → ℝ := fun s ↦ 3 * Real.exp (1 - s) - Real.exp (s - 1)
  let y_opt : ℝ → E2 := fun s ↦ (D s / D t) • x
  let u_opt : ℝ → E2 := fun s ↦ -((3 * Real.exp (1 - s) + Real.exp (s - 1)) / D t) • x
  have hDt_pos : 0 < D t := coerciveRiccatiDenom_pos ht.2
  have hu_cont : Continuous u_opt :=
    ((((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.sub continuous_id))).add
      (Real.continuous_exp.comp (continuous_id.sub continuous_const))).div_const (D t)).neg).smul
      continuous_const
  have hy_cont : Continuous y_opt :=
    (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub continuous_id))).sub
      (Real.continuous_exp.comp (continuous_id.sub continuous_const))).div_const (D t)).smul
      continuous_const
  have hy_opt : IsAdmissibleControlTrajOn (0 : ℝ → E2 → E2)
      (fun _ _ ↦ idE2) Set.univ t 1 x u_opt y_opt := by
    have hfin : IsFiniteMeasure (volume.restrict (Icc t 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    obtain ⟨M_u, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont.continuousOn
    have hu_lp : MemLp u_opt 2 (volume.restrict (Icc t 1)) :=
      MemLp.of_bound (hu_cont.continuousOn.aestronglyMeasurable measurableSet_Icc) M_u
        (ae_restrict_of_forall_mem measurableSet_Icc hMu)
    have hrhs_cont : Continuous (fun s ↦ controlAffineRHS (0 : ℝ → E2 → E2)
        (fun _ _ ↦ idE2) s (y_opt s) (u_opt s)) := by
      simpa [controlAffineRHS_apply] using hu_cont
    refine IsAdmissibleControlTrajOn.of_hasDerivAt ht.2 hy_cont.continuousOn
      (fun _ _ ↦ mem_univ _) (by dsimp only [y_opt]; rw [div_self hDt_pos.ne', one_smul])
      hu_lp hrhs_cont.continuousOn.integrableOn_Icc fun s _ ↦ ?_
    refine (((hasDerivAt_coerciveRiccatiDenom s).div_const (D t)).smul_const x).congr_deriv ?_
    simp only [controlAffineRHS_apply, u_opt, Pi.zero_apply, ContinuousLinearMap.id_apply,
      zero_add]
    congr 1; ring
  have hopt_zero : ∀ s ∈ Icc t 1, u_opt s + coerciveRiccatiCoeff s • y_opt s = 0 := fun s hs ↦ by
    have hDs : 0 < D s := coerciveRiccatiDenom_pos hs.2
    dsimp only [u_opt, y_opt, coerciveRiccatiCoeff, D]
    rw [smul_smul, ← add_smul, show
      -((3 * Real.exp (1 - s) + Real.exp (s - 1)) / D t) +
        (3 * Real.exp (1 - s) + Real.exp (s - 1)) /
          (3 * Real.exp (1 - s) - Real.exp (s - 1)) * (D s / D t) = 0 by
      dsimp only [D] at hDs ⊢; field_simp [hDs.ne', hDt_pos.ne']; ring, zero_smul]
  simpa only [one_mul] using lqr_fin_two_optimalValueFun (p := coerciveRiccatiCoeff)
    (c_run := 1) (c_term := 2) ht zero_le_one (by norm_num)
    (fun s hs z ↦ contDiffAt_coerciveRiccatiCoeff hs.2 z)
    (fun s hs ↦ hasDerivAt_coerciveRiccatiCoeff hs.2)
    (by dsimp only [coerciveRiccatiCoeff]; norm_num) hy_opt hopt_zero

/-- The strictly coercive LQR value function $v^*(t, x) = p(t) \|x\|^2$ satisfies
`IsTerminalHJBViscositySolution`. -/
theorem isTerminalHJBViscositySolution_coerciveLQR_fin_two :
    IsTerminalHJBViscositySolution
      (0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun _ z ↦ ‖z‖ ^ 2)
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ 2 * ‖z‖ ^ 2) 1 (fun t z ↦ coerciveRiccatiCoeff t * ‖z‖ ^ 2) := by
  have hp_cont : ContinuousOn coerciveRiccatiCoeff (Icc 0 1) := by
    have hnum : Continuous (fun s : ℝ ↦ 3 * Real.exp (1 - s) + Real.exp (s - 1)) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub continuous_id))).add
        (Real.continuous_exp.comp (continuous_id.sub continuous_const))
    have hden : Continuous (fun s : ℝ ↦ 3 * Real.exp (1 - s) - Real.exp (s - 1)) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub continuous_id))).sub
        (Real.continuous_exp.comp (continuous_id.sub continuous_const))
    exact ((hnum.continuousOn.mono (subset_univ _)).div (hden.continuousOn.mono (subset_univ _))
      fun (s : ℝ) (hs : s ∈ Icc 0 1) ↦ (coerciveRiccatiDenom_pos hs.2).ne').congr fun s _ ↦
      (coerciveRiccatiCoeff_apply s).symm
  simpa only [one_mul] using lqr_fin_two_isTerminalHJBViscositySolution
    (p := coerciveRiccatiCoeff) (c_run := 1) (c_term := 2) hp_cont
    (fun t ht z ↦ contDiffAt_coerciveRiccatiCoeff ht.2.le z)
    (fun t ht ↦ hasDerivAt_coerciveRiccatiCoeff ht.2.le)
    (by dsimp only [coerciveRiccatiCoeff]; norm_num)

/-- **Refutation of printed forward sign (`main.tex:414`) with strictly coercive costs**: the
coercive LQR value function $v^*(t, x) = p(t) \|x\|^2$ does NOT satisfy
`IsForwardSignPrintedHJBSolution`. -/
theorem not_isForwardSignPrintedHJBSolution_coerciveLQR_fin_two :
    ¬ IsForwardSignPrintedHJBSolution
        (0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (fun _ z ↦ ‖z‖ ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ 2 * ‖z‖ ^ 2) 1 (fun t z ↦ coerciveRiccatiCoeff t * ‖z‖ ^ 2) := by
  have hp_gt : 1 < coerciveRiccatiCoeff (1 / 2) := by
    rw [coerciveRiccatiCoeff_apply,
      lt_div_iff₀ (coerciveRiccatiDenom_pos (t := 1 / 2) (by norm_num))]
    linarith [Real.exp_pos (1 / 2 - 1)]
  simpa only [one_mul] using lqr_fin_two_not_isForwardSignPrinted
    (p := coerciveRiccatiCoeff) (c_run := 1) (c_term := 2)
    (contDiffAt_coerciveRiccatiCoeff (by norm_num) _)
    (hasDerivAt_coerciveRiccatiCoeff (t := 1 / 2) (by norm_num)) (by nlinarith)

end LQRSignCounterexamples

section GrowthBoundCounterexample

/-- **Refutation of control-independent growth (`main.tex:410`)**: any bound
$\|f(t, x) + g(t, x) u\| \le f_K(1 + \|x\|^\sigma)$ uniform over all $u \in U$ forces
$g(t, x) = 0$ for every $x \in K$. -/
theorem linear_control_bound_indep_of_control_implies_g_zero
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {K : Set E} {t f_K σ : ℝ}
    (hbound : ∀ x ∈ K, ∀ u : U, ‖controlAffineRHS f g t x u‖ ≤ f_K * (1 + ‖x‖ ^ σ)) :
    ∀ x ∈ K, g t x = 0 := by
  intro x hx; ext u; rw [zero_apply]; by_contra hne
  have hgu_pos : 0 < ‖g t x u‖ := norm_pos_iff.mpr hne
  set B : ℝ := max (f_K * (1 + ‖x‖ ^ σ) + ‖f t x‖) 0 + 1
  set r : ℝ := B / ‖g t x u‖
  have hr_pos : 0 < r := div_pos (by positivity) hgu_pos
  have h1 : ‖g t x (r • u)‖ ≤ f_K * (1 + ‖x‖ ^ σ) + ‖f t x‖ := by
    rw [show g t x (r • u) = controlAffineRHS f g t x (r • u) - f t x by
      simp [controlAffineRHS_apply]]
    exact (norm_sub_le _ _).trans (add_le_add (hbound x hx (r • u)) le_rfl)
  have h2 : ‖g t x (r • u)‖ = B := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, div_mul_cancel₀ B hgu_pos.ne']
  linarith [le_max_left (f_K * (1 + ‖x‖ ^ σ) + ‖f t x‖) 0]

/-- **Explicit witness refuting `main.tex:410`** on $E = U = \mathbb{R}^2$ with $f = 0$ and
$g(t, x) = \mathrm{id}$: $g(t, x) \ne 0$, no control-independent bound holds on any nonempty
set $K$, and the sharp repaired bound with $\|u\|^1$ holds globally. -/
theorem exists_euclidean_fin_two_counterexample_to_control_independent_growth :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let f : ℝ → E2 → E2 := 0
    let g : ℝ → E2 → (E2 →L[ℝ] E2) := fun _ _ ↦ ContinuousLinearMap.id ℝ E2
    (∀ t x, g t x ≠ 0) ∧
      (∀ (t : ℝ) (K : Set E2), K.Nonempty → ∀ f_K σ : ℝ,
        ¬ (∀ x ∈ K, ∀ u : E2, ‖controlAffineRHS f g t x u‖ ≤ f_K * (1 + ‖x‖ ^ σ))) ∧
      (∀ t : ℝ, ∀ x u : E2,
        ‖controlAffineRHS f g t x u‖ ≤ 1 * (1 + ‖x‖ ^ (1 : ℝ) + ‖u‖ ^ (1 : ℝ))) := by
  intro E2 f g
  have hne : ∀ t x, g t x ≠ 0 := fun t x heq ↦ by
    let e₀ : E2 := WithLp.toLp 2 ![1, 0]
    have he₀ : e₀ = 0 := by simpa [g] using show g t x e₀ = 0 by rw [heq]; rfl
    have h1 : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; norm_num [e₀, Fin.sum_univ_two]
    rw [he₀, norm_zero, sq, zero_mul] at h1; norm_num at h1
  refine ⟨hne, fun t K ⟨x, hx⟩ f_K σ hbound ↦
    hne t x (linear_control_bound_indep_of_control_implies_g_zero hbound x hx), fun t x u ↦ ?_⟩
  simp only [controlAffineRHS_apply, f, g, Pi.zero_apply, ContinuousLinearMap.id_apply, zero_add,
    Real.rpow_one, one_mul]
  linarith [norm_nonneg x]

/-- **Sharp repair of `main.tex:410–411`**: adding $\|u\|^\sigma$ with $1 \le \sigma < \delta$
to the growth bound guarantees that on every compact $K \subset E$,
$B + M_p \|f(t, x) + g(t, x) u\|$ is dominated by the coercive lower bound
$c(t, x) + \ell_0 \|u\|^\delta$ for all sufficiently large $\|u\|$. -/
theorem repaired_controlAffineRHS_growth_dominated_by_coercivity
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ}
    {K : Set E} (hK : IsCompact K) {t f_K σ δ ℓ₀ : ℝ}
    (hσ : 1 ≤ σ) (hσδ : σ < δ) (hℓ₀ : 0 < ℓ₀) (hfK : 0 ≤ f_K)
    (hc_nn : ∀ x ∈ K, 0 ≤ c t x)
    (hgrowth : ∀ x ∈ K, ∀ u : U,
      ‖controlAffineRHS f g t x u‖ ≤ f_K * (1 + ‖x‖ ^ σ + ‖u‖ ^ σ)) :
    ∀ B M_p : ℝ, 0 ≤ M_p → ∃ M_u : ℝ, 0 ≤ M_u ∧
      ∀ x ∈ K, ∀ u : U, M_u ≤ ‖u‖ →
        B + M_p * ‖controlAffineRHS f g t x u‖ ≤ c t x + ℓ₀ * ‖u‖ ^ δ := by
  intro B M_p hMp
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  set R_K : ℝ := max R₀ 0
  obtain ⟨M_u, hMu_nn, hMu⟩ := exists_norm_bound_superlinear_coercivity (U := U)
    (C₀ := M_p * f_K * (1 + R_K ^ σ)) (C₁ := M_p * f_K) (B := B) hσ hσδ hℓ₀
  refine ⟨M_u, hMu_nn, fun x hx u hu ↦ ?_⟩
  have hx_rpow : ‖x‖ ^ σ ≤ R_K ^ σ :=
    Real.rpow_le_rpow (norm_nonneg x) ((hR₀ x hx).trans (le_max_left _ _)) (zero_le_one.trans hσ)
  have h1 := mul_le_mul_of_nonneg_left (hgrowth x hx u) hMp
  have h2 : M_p * (f_K * (1 + ‖x‖ ^ σ + ‖u‖ ^ σ)) ≤ M_p * (f_K * (1 + R_K ^ σ + ‖u‖ ^ σ)) := by
    gcongr
  have hdom := hMu u hu; rw [abs_of_nonneg (mul_nonneg hMp hfK)] at hdom
  linarith [hc_nn x hx]

end GrowthBoundCounterexample

end Papers.arxiv_2104_06108

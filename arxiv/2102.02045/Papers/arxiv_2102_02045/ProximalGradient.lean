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

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2102_02045.StrongAHPE
public import Papers.arxiv_2102_02045.TensorSubproblem

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2102_02045.AuxiliaryLemmas

/-!
# Accelerated Inexact Proximal-Gradient Method for Strongly Convex Problems

This module formalizes Section 5 of M. Marques Alves (`arXiv:2102.02045v2`) under standard Lean
axioms, covering the relative-error approximate proximal-gradient (PG) subproblem criterion, its
reduction to strongly convex HPE relative-error steps, the accelerated inexact proximal-gradient
algorithm with constant step size `λ = proxGradStepLam μ L σ_u`, its embedding into the strongly
convex A-HPE framework, linear convergence rates in terms of the condition number `L / μ`, a
singleton-domain boundary counterexample when `L < μ`, and intended-domain non-vacuity witnesses.

## Main declarations

* Relative-error approximate PG solutions and exact (`σ_hat = 0`) characterization:
  `IsApproxPGSol`, `isApproxPGSol_def`, `isApproxPGSol_iff`, `IsApproxPGSol.sigma_hat_nonneg`,
  `IsApproxPGSol.lam_pos`, `IsApproxPGSol.eps_nonneg`, `IsApproxPGSol.u_mem`,
  `IsApproxPGSol.rel_err_le`, `IsApproxPGSol.f_y_ne_top`, `isApproxPGSol_zero_iff`.
* Lipschitz-gradient helper and HPE reduction:
  `norm_gradient_sub_le_of_lipschitzOnWith`, `IsApproxPGSol.v_mem_and_rel_err`.
* Accelerated inexact PG step size, algebraic identities, trajectory predicate, and A-HPE
  embedding: `proxGradStepLam`, `proxGradStepLam_def`, `proxGradStepLam_pos`,
  `proxGradStepLam_gt_div`, `proxGradStepLam_quadratic_eq`, `proxGradStepLam_watson`,
  `proxGradStepLam_sigma_eq`, `IsAccelPGSeq`, `isAccelPGSeq_def`, `isAccelPGSeq_iff`,
  `IsAccelPGSeq.isStrongAHPESeq`.
* Automatic `μ ≤ L` on nontrivial `Ω`, rate comparison, linear convergence rates, boundary
  counterexample, and non-vacuity witnesses:
  `mu_le_lip_of_nontrivial`, `proxGradRateGamma`, `proxGradRateGamma_def`, `proxGrad_alpha_gt`,
  `accelPG_convergence_a`, `accelPG_convergence_b`, `accelPG_convergence_of_nontrivial_a`,
  `accelPG_convergence_of_nontrivial_b`, `exists_singleton_omega_not_accelPG_convergence`,
  `exists_nontrivial_isAccelPGSeq`, `exists_nontrivial_isAccelPGSeq_euclideanSpace`.

## Source correspondence

Read against `main.tex` (`arXiv:2102.02045v2`):

* Composite first-order setup (`\eqref{eq:co2}`, `\eqref{eq:ite.fb}`, `\eqref{eq:vhalen}`,
  lines 2297–2328), Definition 5.1 (``, `\eqref{eq:mbarros4}`,
  lines 2330–2358), and exact `σ_hat = 0` remark (lines 2360–2361):
  `IsApproxPGSol`, `isApproxPGSol_def`, `isApproxPGSol_iff`, `isApproxPGSol_zero_iff`.
* Proposition 5.2 (``, `\eqref{eq:vhalen2}`, `\eqref{eq:vhalen3}`,
  lines 2365–2395): `norm_gradient_sub_le_of_lipschitzOnWith`, `IsApproxPGSol.v_mem_and_rel_err`.
* Algorithm 4 (``, `\eqref{eq:first_lambda}`–`\eqref{eq:alg_xne4}`,
  lines 2411–2480) and Remark 5(i) (`\eqref{eq:watson}`, `\eqref{eq:watson2}`,
  lines 2495–2515): `proxGradStepLam`, `proxGradStepLam_pos`, `proxGradStepLam_gt_div`,
  `proxGradStepLam_quadratic_eq`, `proxGradStepLam_watson`, `proxGradStepLam_sigma_eq`,
  `IsAccelPGSeq`.
* Proposition 5.3 (``, lines 2525–2540): `IsAccelPGSeq.isStrongAHPESeq`.
* Theorem 5.4 (``, `\eqref{eq:viola}`, lines 2547–2610):
  `mu_le_lip_of_nontrivial`, `proxGradRateGamma`, `proxGrad_alpha_gt`, `accelPG_convergence_a`,
  `accelPG_convergence_b`, `accelPG_convergence_of_nontrivial_a`,
  `accelPG_convergence_of_nontrivial_b`.

## Formalization Notes

In the proof of Theorem 5.4 (``, line 2595 of `arXiv:2102.02045v2`), the
inequality `L ≥ μ` is used to derive `\eqref{eq:viola}`. When `Ω` contains at least two distinct
points (`Ω.Nontrivial`), `μ ≤ L` follows automatically from `μ`-strong convexity of `g` and
`L`-Lipschitz continuity of `∇g` on `Ω` (`mu_le_lip_of_nontrivial`). In the degenerate case
where `Ω` is a singleton (so the Lipschitz condition on `Ω` holds for every `L > 0`), choosing
`0 < L < μ` can make `1 - γ * √(μ / L) < 0`, violating both `\eqref{eq:viola}` and the `k = 2`
upper bound of Theorem 5.4(a) (`exists_singleton_omega_not_accelPG_convergence`). Adding the
explicit hypothesis `μ ≤ L` (or `Ω.Nontrivial`) restores Theorem 5.4 verbatim.
-/

public section

open Filter Set Topology
open scoped Pointwise InnerProductSpace

namespace Papers.arxiv_2102_02045

/-! ### Private algebraic and calculus helpers -/

section PrivateHelpers

private lemma le_of_sq_le_sq_nonneg_pg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (b - a)]

private lemma eq_of_sq_eq_sq_nonneg_pg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  nlinarith [sq_nonneg (a - b)]

private lemma inv_six_rpow_neg_half_le_six : (1 : ℝ) / (6 : ℝ) ^ (-(1 : ℝ) / 2) ≤ 6 := by
  have h1 : (1 : ℝ) / (6 : ℝ) ^ (-(1 : ℝ) / 2) = Real.sqrt 6 := by
    rw [one_div, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num),
      inv_inv, ← Real.sqrt_eq_rpow]
  rw [h1]
  have hsq : (Real.sqrt 6) ^ 2 ≤ (6 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  exact le_of_sq_le_sq_nonneg_pg (by norm_num) hsq

private lemma hasGradientAt_const_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : ℝ) (w : H) :
    HasGradientAt (fun z : H ↦ c * ‖z‖ ^ 2) ((2 * c) • w) w := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hid : ∀ z : H, c * ‖z‖ ^ 2 - c * ‖w‖ ^ 2 - ⟪(2 * c) • w, z - w⟫_ℝ = c * ‖z - w‖ ^ 2 := by
    intro z
    have hnorm : ‖z‖ ^ 2 = ‖z - w‖ ^ 2 + 2 * ⟪w, z - w⟫_ℝ + ‖w‖ ^ 2 := by
      have hz : z = (z - w) + w := (sub_add_cancel z w).symm
      conv_lhs => rw [hz]
      rw [norm_add_sq_real, real_inner_comm (z - w) w]
    rw [hnorm, real_inner_smul_left]
    ring
  simp_rw [hid]
  have hδ : 0 < ε / (|c| + 1) := div_pos hε (by positivity)
  filter_upwards [Metric.ball_mem_nhds w hδ] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖z - w‖), sq, ← mul_assoc]
  have hle1 : |c| * ‖z - w‖ ≤ (|c| + 1) * (ε / (|c| + 1)) := by
    refine mul_le_mul (by linarith) hz.le (norm_nonneg _) (by positivity)
  have hden : |c| + 1 ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hden] at hle1
  exact mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)

private lemma gradient_const_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : ℝ) (w : H) :
    gradient (fun z : H ↦ c * ‖z‖ ^ 2) w = (2 * c) • w :=
  (hasGradientAt_const_mul_norm_sq c w).gradient

private lemma differentiableAt_const_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : ℝ) (w : H) :
    DifferentiableAt ℝ (fun z : H ↦ c * ‖z‖ ^ 2) w :=
  (hasGradientAt_const_mul_norm_sq c w).differentiableAt

end PrivateHelpers

/-! ### Relative-error approximate proximal-gradient solutions and HPE reduction -/

section ApproxPGSol

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Relative-error `σ_hat`-approximate proximal-gradient (PG) solution `(y, u, ε)` at `(x, lam)`:
`0 ≤ σ_hat`, `0 < lam`, `0 ≤ ε`, `u ∈ ∂_ε f(y)`, and
`‖lam • (u + gradient (fun w ↦ (g w).toReal) (Metric.nearestPointProj Ω x)) + y - x‖ ^ 2 /
  (1 + lam * μ) + 2 * lam * ε ≤ σ_hat ^ 2 * ‖y - x‖ ^ 2`. -/
def IsApproxPGSol (f g : H → EReal) (Ω : Set H) (μ σ_hat : ℝ) (x : H) (lam : ℝ) (y u : H)
    (ε : ℝ) : Prop :=
  0 ≤ σ_hat ∧ 0 < lam ∧ 0 ≤ ε ∧
    u ∈ TauCeti.epsSubdifferential (innerₗ H) f ε y ∧
    ‖lam • (u + gradient (fun w ↦ (g w).toReal) (Metric.nearestPointProj Ω x)) + y - x‖ ^ 2 /
        (1 + lam * μ) + 2 * lam * ε ≤ σ_hat ^ 2 * ‖y - x‖ ^ 2

/-- Explicit defining formula for `IsApproxPGSol`. -/
theorem isApproxPGSol_def (f g : H → EReal) (Ω : Set H) (μ σ_hat : ℝ) (x : H) (lam : ℝ)
    (y u : H) (ε : ℝ) :
    IsApproxPGSol f g Ω μ σ_hat x lam y u ε ↔
      0 ≤ σ_hat ∧ 0 < lam ∧ 0 ≤ ε ∧
        u ∈ TauCeti.epsSubdifferential (innerₗ H) f ε y ∧
        ‖lam • (u + gradient (fun w ↦ (g w).toReal) (Metric.nearestPointProj Ω x)) + y - x‖ ^ 2 /
            (1 + lam * μ) + 2 * lam * ε ≤ σ_hat ^ 2 * ‖y - x‖ ^ 2 := Iff.rfl

@[simp, grind =]
theorem isApproxPGSol_iff {f g : H → EReal} {Ω : Set H} {μ σ_hat : ℝ} {x : H} {lam : ℝ}
    {y u : H} {ε : ℝ} :
    IsApproxPGSol f g Ω μ σ_hat x lam y u ε ↔
      0 ≤ σ_hat ∧ 0 < lam ∧ 0 ≤ ε ∧
        u ∈ TauCeti.epsSubdifferential (innerₗ H) f ε y ∧
        ‖lam • (u + gradient (fun w ↦ (g w).toReal) (Metric.nearestPointProj Ω x)) + y - x‖ ^ 2 /
            (1 + lam * μ) + 2 * lam * ε ≤ σ_hat ^ 2 * ‖y - x‖ ^ 2 := Iff.rfl

namespace IsApproxPGSol

variable {f g : H → EReal} {Ω : Set H} {μ σ_hat : ℝ} {x : H} {lam : ℝ} {y u : H} {ε : ℝ}

/-- Nonnegativity `0 ≤ σ_hat` of the PG subproblem relative-error tolerance. -/
theorem sigma_hat_nonneg (hsol : IsApproxPGSol f g Ω μ σ_hat x lam y u ε) : 0 ≤ σ_hat := hsol.1

/-- Strict positivity `0 < lam` of the step size in `IsApproxPGSol`. -/
theorem lam_pos (hsol : IsApproxPGSol f g Ω μ σ_hat x lam y u ε) : 0 < lam := hsol.2.1

/-- Nonnegativity `0 ≤ ε` of the approximate subdifferential tolerance in `IsApproxPGSol`. -/
theorem eps_nonneg (hsol : IsApproxPGSol f g Ω μ σ_hat x lam y u ε) : 0 ≤ ε := hsol.2.2.1

/-- Approximate subdifferential membership `u ∈ ∂_ε f(y)` in `IsApproxPGSol`. -/
theorem u_mem (hsol : IsApproxPGSol f g Ω μ σ_hat x lam y u ε) :
    u ∈ TauCeti.epsSubdifferential (innerₗ H) f ε y := hsol.2.2.2.1

/-- Relative-error PG residual inequality in `IsApproxPGSol`. -/
theorem rel_err_le (hsol : IsApproxPGSol f g Ω μ σ_hat x lam y u ε) :
    ‖lam • (u + gradient (fun w ↦ (g w).toReal) (Metric.nearestPointProj Ω x)) + y - x‖ ^ 2 /
        (1 + lam * μ) + 2 * lam * ε ≤ σ_hat ^ 2 * ‖y - x‖ ^ 2 := hsol.2.2.2.2

/-- Finiteness `f y ≠ ⊤` at the approximate PG solution point `y`. -/
theorem f_y_ne_top (hsol : IsApproxPGSol f g Ω μ σ_hat x lam y u ε) : f y ≠ ⊤ :=
  TauCeti.ne_top_of_mem_epsSubdifferential (innerₗ H) hsol.u_mem

end IsApproxPGSol

/-- At `σ_hat = 0` and `0 ≤ μ`, `(y, u, ε)` is an `IsApproxPGSol` at `(x, lam)` if and only if
`0 < lam`, `ε = 0`, `u ∈ ∂f(y)`, and
`lam • (u + gradient (fun w ↦ (g w).toReal) (Metric.nearestPointProj Ω x)) + y - x = 0`. -/
theorem isApproxPGSol_zero_iff {f g : H → EReal} {Ω : Set H} {μ : ℝ} (hμ : 0 ≤ μ)
    {x : H} {lam : ℝ} {y u : H} {ε : ℝ} :
    IsApproxPGSol f g Ω μ 0 x lam y u ε ↔
      0 < lam ∧ ε = 0 ∧ u ∈ TauCeti.subdifferential (innerₗ H) f y ∧
        lam • (u + gradient (fun w ↦ (g w).toReal) (Metric.nearestPointProj Ω x)) +
          y - x = 0 := by
  rw [isApproxPGSol_def]
  set r : H := lam • (u + gradient (fun w ↦ (g w).toReal) (Metric.nearestPointProj Ω x)) + y - x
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

/-- Convenience bridge converting `LipschitzOnWith L (gradient (fun w ↦ (g w).toReal)) Ω` into
the norm inequality `‖∇g(x') - ∇g(y')‖ ≤ (L : ℝ) * ‖x' - y'‖` on `Ω`. -/
theorem norm_gradient_sub_le_of_lipschitzOnWith {g : H → EReal} {Ω : Set H} {L : NNReal}
    (hL : LipschitzOnWith L (gradient (fun w ↦ (g w).toReal)) Ω) :
    ∀ x' ∈ Ω, ∀ y' ∈ Ω,
      ‖gradient (fun w ↦ (g w).toReal) x' - gradient (fun w ↦ (g w).toReal) y'‖ ≤
        (L : ℝ) * ‖x' - y'‖ := by
  intro x' hx' y' hy'
  simpa only [dist_eq_norm] using hL.dist_le_mul x' hx' y' hy'

/-- Given a `σ_hat`-approximate PG solution `(y, u, ε)` at `(x, lam)`, setting
`v = u + gradient (fun w ↦ (g w).toReal) y` and `σ = lam * L / √(1 + lam * μ) + σ_hat` yields
`v ∈ ∂_ε f(y) + {∇g(y)}`, `v ∈ ∂_ε f(y) + ∂g(y)`, and the HPE relative-error bound
`‖lam • v + y - x‖ ^ 2 / (1 + lam * μ) + 2 * lam * ε ≤ σ ^ 2 * ‖y - x‖ ^ 2`. -/
theorem IsApproxPGSol.v_mem_and_rel_err {f g : H → EReal} {Ω : Set H} {μ L σ_hat : ℝ}
    {x : H} {lam : ℝ} {y u : H} {ε : ℝ}
    (hsol : IsApproxPGSol f g Ω μ σ_hat x lam y u ε)
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ ↑q.2})
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_dom : {w : H | f w ≠ ⊤} ⊆ Ω)
    (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hg_fin : ∀ w ∈ Ω, ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤)
    (hg_diff : ∀ w ∈ Ω, DifferentiableAt ℝ (fun w' ↦ (g w').toReal) w)
    (hg_lip : ∀ x' ∈ Ω, ∀ y' ∈ Ω,
      ‖gradient (fun w' ↦ (g w').toReal) x' - gradient (fun w' ↦ (g w').toReal) y'‖ ≤
        L * ‖x' - y'‖) :
    let v : H := u + gradient (fun w ↦ (g w).toReal) y
    let σ : ℝ := lam * L / Real.sqrt (1 + lam * μ) + σ_hat
    v ∈ TauCeti.epsSubdifferential (innerₗ H) f ε y + {gradient (fun w ↦ (g w).toReal) y} ∧
      v ∈ TauCeti.epsSubdifferential (innerₗ H) f ε y + TauCeti.subdifferential (innerₗ H) g y ∧
      ‖lam • v + y - x‖ ^ 2 / (1 + lam * μ) + 2 * lam * ε ≤ σ ^ 2 * ‖y - x‖ ^ 2 := by
  dsimp only
  set φ : H → ℝ := fun w ↦ (g w).toReal
  set v : H := u + gradient φ y
  set s : ℝ := Real.sqrt (1 + lam * μ)
  set σ : ℝ := lam * L / s + σ_hat
  have hlam : 0 < lam := hsol.lam_pos
  have hε : 0 ≤ ε := hsol.eps_nonneg
  have hσ_hat : 0 ≤ σ_hat := hsol.sigma_hat_nonneg
  have hu : u ∈ TauCeti.epsSubdifferential (innerₗ H) f ε y := hsol.u_mem
  have hy_Ω : y ∈ Ω := hΩ_dom hsol.f_y_ne_top
  have hΩ_ne : Ω.Nonempty := ⟨y, hy_Ω⟩
  set z : H := Metric.nearestPointProj Ω x
  have hz_Ω : z ∈ Ω := nearestPointProj_mem_of_isClosed_convex hΩ_ne hΩ_closed hΩ_conv x
  have hyz_le : ‖y - z‖ ≤ ‖y - x‖ :=
    norm_sub_nearestPointProj_le hΩ_ne hΩ_closed hΩ_conv x hy_Ω
  have hgrad_mem : gradient φ y ∈ TauCeti.subdifferential (innerₗ H) g y :=
    gradient_toReal_mem_subdifferential hg_bot hg_conv (hg_fin y hy_Ω) (hg_diff y hy_Ω)
  refine ⟨Set.add_mem_add hu (Set.mem_singleton _), Set.add_mem_add hu hgrad_mem, ?_⟩
  set r_z : H := lam • (u + gradient φ z) + y - x
  have hv_decomp : lam • v + y - x = r_z + lam • (gradient φ y - gradient φ z) := by
    simp only [v, r_z, smul_add, smul_sub]
    abel
  have herr_x : ‖gradient φ y - gradient φ z‖ ≤ L * ‖y - x‖ :=
    (hg_lip y hy_Ω z hz_Ω).trans (mul_le_mul_of_nonneg_left hyz_le hL)
  have hnorm_v : ‖lam • v + y - x‖ ≤ ‖r_z‖ + lam * (L * ‖y - x‖) := by
    rw [hv_decomp]
    calc
      ‖r_z + lam • (gradient φ y - gradient φ z)‖
          ≤ ‖r_z‖ + ‖lam • (gradient φ y - gradient φ z)‖ := norm_add_le _ _
      _ = ‖r_z‖ + lam * ‖gradient φ y - gradient φ z‖ := by
          rw [norm_smul, Real.norm_of_nonneg hlam.le]
      _ ≤ ‖r_z‖ + lam * (L * ‖y - x‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left herr_x hlam.le)
  have hden_pos : 0 < 1 + lam * μ := by linarith [mul_nonneg hlam.le hμ]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hden_pos
  have hs_sq : s ^ 2 = 1 + lam * μ := Real.sq_sqrt hden_pos.le
  set a : ℝ := ‖r_z‖ / s
  set b : ℝ := lam * L * ‖y - x‖ / s
  set c : ℝ := 2 * lam * ε
  have ha : 0 ≤ a := div_nonneg (norm_nonneg _) hs_pos.le
  have hb : 0 ≤ b := div_nonneg (mul_nonneg (mul_nonneg hlam.le hL) (norm_nonneg _)) hs_pos.le
  have hc : 0 ≤ c := by positivity
  have hab_eq : (a + b) ^ 2 = (‖r_z‖ + lam * (L * ‖y - x‖)) ^ 2 / (1 + lam * μ) := by
    rw [← hs_sq]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    simp only [a, b]
    field_simp [hs_ne]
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
    ring
  calc
    ‖lam • v + y - x‖ ^ 2 / (1 + lam * μ) + 2 * lam * ε
        ≤ (a + b) ^ 2 + c := hlhs_le
    _ ≤ (b + Real.sqrt (a ^ 2 + c)) ^ 2 := sq_add_le_sq_add_sqrt ha hb hc
    _ ≤ (b + σ_hat * ‖y - x‖) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg hb (Real.sqrt_nonneg _)) (add_le_add le_rfl hsqrt_le) 2
    _ = (σ * ‖y - x‖) ^ 2 := by rw [hb_sigma]
    _ = σ ^ 2 * ‖y - x‖ ^ 2 := mul_pow σ ‖y - x‖ 2

end ApproxPGSol

/-! ### Accelerated proximal-gradient step size, trajectory, and A-HPE reduction -/

section AccelPGStep

/-- Constant step size `σ_u / (√((σ_u * μ / 2) ^ 2 + L ^ 2) - σ_u * μ / 2)` for the accelerated
inexact proximal-gradient algorithm. -/
noncomputable def proxGradStepLam (μ L σ_u : ℝ) : ℝ :=
  σ_u / (Real.sqrt ((σ_u * μ / 2) ^ 2 + L ^ 2) - σ_u * μ / 2)

/-- Explicit defining formula for `proxGradStepLam`. -/
theorem proxGradStepLam_def (μ L σ_u : ℝ) :
    proxGradStepLam μ L σ_u =
      σ_u / (Real.sqrt ((σ_u * μ / 2) ^ 2 + L ^ 2) - σ_u * μ / 2) := by rfl

private lemma proxGradStepLam_denom_pos {μ L σ_u : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hσ_u : 0 < σ_u) :
    0 < Real.sqrt ((σ_u * μ / 2) ^ 2 + L ^ 2) - σ_u * μ / 2 := by
  have ha : 0 < σ_u * μ / 2 := by positivity
  have hlt : σ_u * μ / 2 < Real.sqrt ((σ_u * μ / 2) ^ 2 + L ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq ha.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  linarith

/-- Strict positivity `0 < proxGradStepLam μ L σ_u` when `0 < μ`, `0 < L`, and `0 < σ_u`. -/
theorem proxGradStepLam_pos {μ L σ_u : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hσ_u : 0 < σ_u) :
    0 < proxGradStepLam μ L σ_u := by
  rw [proxGradStepLam_def]
  exact div_pos hσ_u (proxGradStepLam_denom_pos hμ hL hσ_u)

/-- Strict lower bound `σ_u / L < proxGradStepLam μ L σ_u` for `0 < μ`, `0 < L`, and `0 < σ_u`. -/
theorem proxGradStepLam_gt_div {μ L σ_u : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hσ_u : 0 < σ_u) :
    σ_u / L < proxGradStepLam μ L σ_u := by
  rw [proxGradStepLam_def]
  have hden := proxGradStepLam_denom_pos hμ hL hσ_u
  have hlt_L : Real.sqrt ((σ_u * μ / 2) ^ 2 + L ^ 2) - σ_u * μ / 2 < L := by
    have hsq_lt : (σ_u * μ / 2) ^ 2 + L ^ 2 < (L + σ_u * μ / 2) ^ 2 := by
      have hcross : 0 < L * (σ_u * μ) := by positivity
      linarith [show (L + σ_u * μ / 2) ^ 2 - ((σ_u * μ / 2) ^ 2 + L ^ 2) = L * (σ_u * μ) by ring]
    have hsqrt_lt : Real.sqrt ((σ_u * μ / 2) ^ 2 + L ^ 2) < L + σ_u * μ / 2 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ L + σ_u * μ / 2)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
    linarith
  exact div_lt_div_of_pos_left hσ_u hden hlt_L

/-- Quadratic root identity satisfied by `lam = proxGradStepLam μ L σ_u`:
`L ^ 2 * lam ^ 2 - σ_u ^ 2 * μ * lam - σ_u ^ 2 = 0`. -/
theorem proxGradStepLam_quadratic_eq {μ L σ_u : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hσ_u : 0 < σ_u) :
    L ^ 2 * proxGradStepLam μ L σ_u ^ 2 - σ_u ^ 2 * μ * proxGradStepLam μ L σ_u -
      σ_u ^ 2 = 0 := by
  rw [proxGradStepLam_def]
  set r : ℝ := Real.sqrt ((σ_u * μ / 2) ^ 2 + L ^ 2)
  set a : ℝ := σ_u * μ / 2
  have hden_ne : r - a ≠ 0 := (proxGradStepLam_denom_pos hμ hL hσ_u).ne'
  have hr_sq : r ^ 2 = a ^ 2 + L ^ 2 := Real.sq_sqrt (by positivity)
  have halg : L ^ 2 - μ * σ_u * (r - a) - (r - a) ^ 2 = 0 := by
    have h1 : μ * σ_u = 2 * a := by simp only [a]; ring
    rw [h1]
    linarith [show L ^ 2 - 2 * a * (r - a) - (r - a) ^ 2 = L ^ 2 + a ^ 2 - r ^ 2 by ring]
  field_simp [hden_ne]
  linear_combination σ_u ^ 2 * halg

/-- Step-size variance identity `(lam ^ 2 * L ^ 2) / (1 + lam * μ) = σ_u ^ 2` for
`lam = proxGradStepLam μ L σ_u`. -/
theorem proxGradStepLam_watson {μ L σ_u : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hσ_u : 0 < σ_u) :
    (proxGradStepLam μ L σ_u ^ 2 * L ^ 2) / (1 + proxGradStepLam μ L σ_u * μ) = σ_u ^ 2 := by
  set lam : ℝ := proxGradStepLam μ L σ_u
  have hlam : 0 < lam := proxGradStepLam_pos hμ hL hσ_u
  have hden : 0 < 1 + lam * μ := by positivity
  rw [div_eq_iff hden.ne']
  linarith [proxGradStepLam_quadratic_eq hμ hL hσ_u]

/-- Effective relative-error tolerance identity
`lam * L / √(1 + lam * μ) + σ_hat = σ_u + σ_hat` for `lam = proxGradStepLam μ L σ_u`. -/
theorem proxGradStepLam_sigma_eq {μ L σ_u : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hσ_u : 0 < σ_u)
    (σ_hat : ℝ) :
    proxGradStepLam μ L σ_u * L / Real.sqrt (1 + proxGradStepLam μ L σ_u * μ) + σ_hat =
      σ_u + σ_hat := by
  set lam : ℝ := proxGradStepLam μ L σ_u
  have hlam : 0 < lam := proxGradStepLam_pos hμ hL hσ_u
  have hden : 0 < 1 + lam * μ := by positivity
  have hsq : (lam * L / Real.sqrt (1 + lam * μ)) ^ 2 = σ_u ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hden.le]
    exact proxGradStepLam_watson hμ hL hσ_u
  have hlhs_nn : 0 ≤ lam * L / Real.sqrt (1 + lam * μ) := by positivity
  have heq : lam * L / Real.sqrt (1 + lam * μ) = σ_u :=
    eq_of_sq_eq_sq_nonneg_pg hlhs_nn hσ_u.le hsq
  rw [heq]

end AccelPGStep

section AccelPGSeq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Predicate asserting that `(x, y, u, v, ε, a, A)` is an iterate and parameter trajectory
generated by the accelerated inexact proximal-gradient method for `(f, g)` on `Ω` with strong
convexity parameter `μ`, gradient Lipschitz constant `L`, and tolerances `σ_u`, `σ_hat`. -/
def IsAccelPGSeq (f g : H → EReal) (Ω : Set H) (μ L σ_u σ_hat : ℝ) (x y u v : ℕ → H)
    (ε a A : ℕ → ℝ) : Prop :=
  0 < μ ∧ 0 < L ∧ 0 ≤ σ_hat ∧ 0 < σ_u ∧ σ_u ≤ 1 ∧ σ_u + σ_hat < 1 ∧ A 0 = 0 ∧
    ∀ k : ℕ,
      a (k + 1) = strongAHPEStepA μ (A k) (proxGradStepLam μ L σ_u) ∧
      A (k + 1) = A k + a (k + 1) ∧
      IsApproxPGSol f g Ω μ σ_hat
        (strongAHPETildeX μ (A k) (a (k + 1)) (proxGradStepLam μ L σ_u) (x k) (y k))
        (proxGradStepLam μ L σ_u) (y (k + 1)) (u (k + 1)) (ε (k + 1)) ∧
      v (k + 1) = u (k + 1) + gradient (fun w ↦ (g w).toReal) (y (k + 1)) ∧
      x (k + 1) = strongAHPENextX μ (A k) (A (k + 1)) (a (k + 1)) (x k) (y (k + 1)) (v (k + 1))

/-- Explicit defining formula for `IsAccelPGSeq`. -/
theorem isAccelPGSeq_def (f g : H → EReal) (Ω : Set H) (μ L σ_u σ_hat : ℝ) (x y u v : ℕ → H)
    (ε a A : ℕ → ℝ) :
    IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A ↔
      0 < μ ∧ 0 < L ∧ 0 ≤ σ_hat ∧ 0 < σ_u ∧ σ_u ≤ 1 ∧ σ_u + σ_hat < 1 ∧ A 0 = 0 ∧
        ∀ k : ℕ,
          a (k + 1) = strongAHPEStepA μ (A k) (proxGradStepLam μ L σ_u) ∧
          A (k + 1) = A k + a (k + 1) ∧
          IsApproxPGSol f g Ω μ σ_hat
            (strongAHPETildeX μ (A k) (a (k + 1)) (proxGradStepLam μ L σ_u) (x k) (y k))
            (proxGradStepLam μ L σ_u) (y (k + 1)) (u (k + 1)) (ε (k + 1)) ∧
          v (k + 1) = u (k + 1) + gradient (fun w ↦ (g w).toReal) (y (k + 1)) ∧
          x (k + 1) =
            strongAHPENextX μ (A k) (A (k + 1)) (a (k + 1)) (x k) (y (k + 1)) (v (k + 1)) :=
  Iff.rfl

@[simp, grind =]
theorem isAccelPGSeq_iff {f g : H → EReal} {Ω : Set H} {μ L σ_u σ_hat : ℝ} {x y u v : ℕ → H}
    {ε a A : ℕ → ℝ} :
    IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A ↔
      0 < μ ∧ 0 < L ∧ 0 ≤ σ_hat ∧ 0 < σ_u ∧ σ_u ≤ 1 ∧ σ_u + σ_hat < 1 ∧ A 0 = 0 ∧
        ∀ k : ℕ,
          a (k + 1) = strongAHPEStepA μ (A k) (proxGradStepLam μ L σ_u) ∧
          A (k + 1) = A k + a (k + 1) ∧
          IsApproxPGSol f g Ω μ σ_hat
            (strongAHPETildeX μ (A k) (a (k + 1)) (proxGradStepLam μ L σ_u) (x k) (y k))
            (proxGradStepLam μ L σ_u) (y (k + 1)) (u (k + 1)) (ε (k + 1)) ∧
          v (k + 1) = u (k + 1) + gradient (fun w ↦ (g w).toReal) (y (k + 1)) ∧
          x (k + 1) =
            strongAHPENextX μ (A k) (A (k + 1)) (a (k + 1)) (x k) (y (k + 1)) (v (k + 1)) :=
  Iff.rfl

namespace IsAccelPGSeq

variable {f g : H → EReal} {Ω : Set H} {μ L σ_u σ_hat : ℝ} {x y u v : ℕ → H} {ε a A : ℕ → ℝ}

/-- Positivity `0 < μ` of the strong-convexity modulus in `IsAccelPGSeq`. -/
theorem mu_pos (hS : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A) : 0 < μ := hS.1

/-- Positivity `0 < L` of the gradient Lipschitz constant in `IsAccelPGSeq`. -/
theorem L_pos (hS : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A) : 0 < L := hS.2.1

/-- Nonnegativity `0 ≤ σ_hat` of the inner subproblem tolerance in `IsAccelPGSeq`. -/
theorem sigma_hat_nonneg (hS : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A) : 0 ≤ σ_hat :=
  hS.2.2.1

/-- Positivity `0 < σ_u` of the outer tolerance parameter in `IsAccelPGSeq`. -/
theorem sigma_u_pos (hS : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A) : 0 < σ_u := hS.2.2.2.1

/-- Upper bound `σ_u ≤ 1` in `IsAccelPGSeq`. -/
theorem sigma_u_le_one (hS : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A) : σ_u ≤ 1 :=
  hS.2.2.2.2.1

/-- Strict bound `σ_u + σ_hat < 1` on the combined tolerance in `IsAccelPGSeq`. -/
theorem sigma_lt_one (hS : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A) : σ_u + σ_hat < 1 :=
  hS.2.2.2.2.2.1

/-- Initial cumulative weight `A 0 = 0` in `IsAccelPGSeq`. -/
theorem A_zero (hS : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A) : A 0 = 0 :=
  hS.2.2.2.2.2.2.1

/-- Step-weight recurrence `a (k + 1) = strongAHPEStepA μ (A k) (proxGradStepLam μ L σ_u)`. -/
theorem a_succ_eq (hS : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A) (k : ℕ) :
    a (k + 1) = strongAHPEStepA μ (A k) (proxGradStepLam μ L σ_u) :=
  (hS.2.2.2.2.2.2.2 k).1

/-- Cumulative weight recurrence `A (k + 1) = A k + a (k + 1)`. -/
theorem A_succ_eq (hS : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A) (k : ℕ) :
    A (k + 1) = A k + a (k + 1) :=
  (hS.2.2.2.2.2.2.2 k).2.1

/-- Approximate PG subproblem condition at iteration `k`. -/
theorem approx_sol (hS : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A) (k : ℕ) :
    IsApproxPGSol f g Ω μ σ_hat
      (strongAHPETildeX μ (A k) (a (k + 1)) (proxGradStepLam μ L σ_u) (x k) (y k))
      (proxGradStepLam μ L σ_u) (y (k + 1)) (u (k + 1)) (ε (k + 1)) :=
  (hS.2.2.2.2.2.2.2 k).2.2.1

/-- Composite dual update `v (k + 1) = u (k + 1) + ∇g(y (k + 1))`. -/
theorem v_succ_eq (hS : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A) (k : ℕ) :
    v (k + 1) = u (k + 1) + gradient (fun w ↦ (g w).toReal) (y (k + 1)) :=
  (hS.2.2.2.2.2.2.2 k).2.2.2.1

/-- Primal anchor recurrence `x (k + 1) = strongAHPENextX ...`. -/
theorem x_succ_eq (hS : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A) (k : ℕ) :
    x (k + 1) = strongAHPENextX μ (A k) (A (k + 1)) (a (k + 1)) (x k) (y (k + 1)) (v (k + 1)) :=
  (hS.2.2.2.2.2.2.2 k).2.2.2.2

/-- Strict positivity `0 < proxGradStepLam μ L σ_u` of the constant step size. -/
theorem lam_pos (hS : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A) :
    0 < proxGradStepLam μ L σ_u :=
  proxGradStepLam_pos hS.mu_pos hS.L_pos hS.sigma_u_pos

/-- Nonnegativity `0 ≤ ε (k + 1)` of the subdifferential tolerance at iteration `k`. -/
theorem eps_succ_nonneg (hS : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A) (k : ℕ) :
    0 ≤ ε (k + 1) :=
  (hS.approx_sol k).eps_nonneg

/-- Every accelerated inexact proximal-gradient trajectory is a strongly convex A-HPE trajectory
with constant step size `lam_k ≡ proxGradStepLam μ L σ_u` and combined tolerance `σ_u + σ_hat`. -/
theorem isStrongAHPESeq (hS : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A)
    (hg_sc : IsStronglyConvexEReal μ g)
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_dom : {w : H | f w ≠ ⊤} ⊆ Ω)
    (hg_fin : ∀ w ∈ Ω, ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤)
    (hg_diff : ∀ w ∈ Ω, DifferentiableAt ℝ (fun w' ↦ (g w').toReal) w)
    (hg_lip : ∀ x' ∈ Ω, ∀ y' ∈ Ω,
      ‖gradient (fun w' ↦ (g w').toReal) x' - gradient (fun w' ↦ (g w').toReal) y'‖ ≤
        L * ‖x' - y'‖) :
    IsStrongAHPESeq f g μ (σ_u + σ_hat) x y v (fun _ ↦ proxGradStepLam μ L σ_u) ε a A := by
  rw [isStrongAHPESeq_def]
  refine ⟨hS.mu_pos, ⟨by linarith [hS.sigma_u_pos, hS.sigma_hat_nonneg], hS.sigma_lt_one.le⟩,
    hS.A_zero, fun k ↦ ?_⟩
  have hred := (hS.approx_sol k).v_mem_and_rel_err hg_sc.ne_bot hg_sc.convex_epigraph hΩ_closed
    hΩ_conv hΩ_dom hS.mu_pos.le hS.L_pos.le hg_fin hg_diff hg_lip
  dsimp only at hred
  rw [← hS.v_succ_eq k, proxGradStepLam_sigma_eq hS.mu_pos hS.L_pos hS.sigma_u_pos σ_hat] at hred
  exact ⟨hS.lam_pos, hS.eps_succ_nonneg k, hS.a_succ_eq k, hS.A_succ_eq k, hred.2.1, hred.2.2,
    hS.x_succ_eq k⟩

end IsAccelPGSeq

end AccelPGSeq

/-! ### Condition-number bound, linear convergence rates, and nontrivial-domain corollaries -/

section AccelPGConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `g : H → EReal` is `μ`-strongly convex and Fréchet differentiable on a set `Ω` containing
at least two distinct points with `L`-Lipschitz gradient on `Ω`, then `μ ≤ L`. -/
theorem mu_le_lip_of_nontrivial {g : H → EReal} {Ω : Set H} {μ L : ℝ}
    (hg_sc : IsStronglyConvexEReal μ g) (hΩ : Ω.Nontrivial)
    (hg_fin : ∀ w ∈ Ω, ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤)
    (hg_diff : ∀ w ∈ Ω, DifferentiableAt ℝ (fun w' ↦ (g w').toReal) w)
    (hg_lip : ∀ x' ∈ Ω, ∀ y' ∈ Ω,
      ‖gradient (fun w' ↦ (g w').toReal) x' - gradient (fun w' ↦ (g w').toReal) y'‖ ≤
        L * ‖x' - y'‖) :
    μ ≤ L := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hΩ
  set φ : H → ℝ := fun w ↦ (g w).toReal
  have hx₁_top : g x₁ ≠ ⊤ := (hg_fin x₁ hx₁).self_of_nhds
  have hx₂_top : g x₂ ≠ ⊤ := (hg_fin x₂ hx₂).self_of_nhds
  have hs₁ : gradient φ x₁ ∈ TauCeti.subdifferential (innerₗ H) g x₁ :=
    gradient_toReal_mem_subdifferential hg_sc.ne_bot hg_sc.convex_epigraph
      (hg_fin x₁ hx₁) (hg_diff x₁ hx₁)
  have hs₂ : gradient φ x₂ ∈ TauCeti.subdifferential (innerₗ H) g x₂ :=
    gradient_toReal_mem_subdifferential hg_sc.ne_bot hg_sc.convex_epigraph
      (hg_fin x₂ hx₂) (hg_diff x₂ hx₂)
  have h1 := hg_sc.toReal_add_inner_add_quad_le hs₁ hx₂_top
  have h2 := hg_sc.toReal_add_inner_add_quad_le hs₂ hx₁_top
  rw [norm_sub_rev x₂ x₁] at h1
  have hinner_sum : ⟪gradient φ x₁, x₂ - x₁⟫_ℝ + ⟪gradient φ x₂, x₁ - x₂⟫_ℝ =
      -⟪gradient φ x₁ - gradient φ x₂, x₁ - x₂⟫_ℝ := by
    rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right, inner_sub_left]
    ring
  have hmon : μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪gradient φ x₁ - gradient φ x₂, x₁ - x₂⟫_ℝ := by
    linarith
  have hcs : ⟪gradient φ x₁ - gradient φ x₂, x₁ - x₂⟫_ℝ ≤
      ‖gradient φ x₁ - gradient φ x₂‖ * ‖x₁ - x₂‖ :=
    real_inner_le_norm _ _
  have hlip_mul : ‖gradient φ x₁ - gradient φ x₂‖ * ‖x₁ - x₂‖ ≤ L * ‖x₁ - x₂‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (hg_lip x₁ hx₁ x₂ hx₂) (norm_nonneg (x₁ - x₂))
    simpa [mul_assoc, sq] using this
  have hnorm_pos : 0 < ‖x₁ - x₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  nlinarith

/-- Condition-number contraction factor `γ = √((1 + σ_u)⁻¹ * σ_u)` for the accelerated inexact
proximal-gradient method. -/
noncomputable def proxGradRateGamma (σ_u : ℝ) : ℝ :=
  Real.sqrt ((1 + σ_u)⁻¹ * σ_u)

/-- Explicit defining formula for `proxGradRateGamma`. -/
theorem proxGradRateGamma_def (σ_u : ℝ) :
    proxGradRateGamma σ_u = Real.sqrt ((1 + σ_u)⁻¹ * σ_u) := by rfl

/-- Rate comparison inequality for `0 < μ`, `μ ≤ L`, and `0 < σ_u`:
`proxGradRateGamma σ_u * √(μ / L) < strongAHPERateAlpha μ (proxGradStepLam μ L σ_u)` and
`proxGradRateGamma σ_u * √(μ / L) ∈ Set.Ioo 0 1`. -/
theorem proxGrad_alpha_gt {μ L σ_u : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hσ_u : 0 < σ_u) :
    proxGradRateGamma σ_u * Real.sqrt (μ / L) <
        strongAHPERateAlpha μ (proxGradStepLam μ L σ_u) ∧
      proxGradRateGamma σ_u * Real.sqrt (μ / L) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  set lam : ℝ := proxGradStepLam μ L σ_u
  have hlam : 0 < lam := proxGradStepLam_pos hμ hL hσ_u
  have hlam_gt : σ_u / L < lam := proxGradStepLam_gt_div hμ hL hσ_u
  have hprod_lt : σ_u * μ / L < μ * lam := by
    have := mul_lt_mul_of_pos_left hlam_gt hμ
    linarith [show μ * (σ_u / L) = σ_u * μ / L by ring]
  have hfrac_lt : (σ_u * μ / L) / (1 + σ_u * μ / L) < (μ * lam) / (1 + μ * lam) := by
    have hd1 : 0 < 1 + σ_u * μ / L := by positivity
    have hd2 : 0 < 1 + μ * lam := by positivity
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith
  have hfrac_le : ((1 + σ_u)⁻¹ * σ_u) * (μ / L) ≤ (σ_u * μ / L) / (1 + σ_u * μ / L) := by
    have hd0 : 0 < 1 + σ_u := by positivity
    have hd1 : 0 < 1 + σ_u * μ / L := by positivity
    have hmuL_le : μ / L ≤ 1 := (div_le_one hL).mpr hμL
    have hden_le : 1 + σ_u * μ / L ≤ 1 + σ_u := by
      have : σ_u * μ / L = σ_u * (μ / L) := by ring
      nlinarith
    have hnum_nn : 0 ≤ σ_u * μ / L := by positivity
    have hlhs : ((1 + σ_u)⁻¹ * σ_u) * (μ / L) = (σ_u * μ / L) / (1 + σ_u) := by
      field_simp [hd0.ne', hL.ne']
    rw [hlhs]
    exact div_le_div_of_nonneg_left hnum_nn hd1 hden_le
  have hlt : proxGradRateGamma σ_u * Real.sqrt (μ / L) < strongAHPERateAlpha μ lam := by
    rw [proxGradRateGamma_def, strongAHPERateAlpha_def,
      ← Real.sqrt_mul (by positivity : 0 ≤ (1 + σ_u)⁻¹ * σ_u)]
    exact Real.sqrt_lt_sqrt (by positivity) (hfrac_le.trans_lt hfrac_lt)
  have hpos : 0 < proxGradRateGamma σ_u * Real.sqrt (μ / L) := by
    rw [proxGradRateGamma_def]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (div_pos hμ hL))
  exact ⟨hlt, hpos, hlt.trans (strongAHPERateAlpha_mem_Ioo hμ hlam).2⟩

section MainConvergenceTheorems

variable {f g : H → EReal} {Ω : Set H} {μ L σ_u σ_hat : ℝ} {x y u v : ℕ → H} {ε a A : ℕ → ℝ}
  (hf_bot : ∀ z : H, f z ≠ ⊥) (hf_lsc : LowerSemicontinuous f)
  (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
  (hg_sc : IsStronglyConvexEReal μ g) (hdom : ∃ x₀ : H, f x₀ + g x₀ ≠ ⊤)
  (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_dom : {w : H | f w ≠ ⊤} ⊆ Ω)
  (hg_fin : ∀ w ∈ Ω, ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤)
  (hg_diff : ∀ w ∈ Ω, DifferentiableAt ℝ (fun w' ↦ (g w').toReal) w)
  (hg_lip : ∀ x' ∈ Ω, ∀ y' ∈ Ω,
    ‖gradient (fun w' ↦ (g w').toReal) x' - gradient (fun w' ↦ (g w').toReal) y'‖ ≤
      L * ‖x' - y'‖)
  (hseq : IsAccelPGSeq f g Ω μ L σ_u σ_hat x y u v ε a A)
include hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom hΩ_closed hΩ_conv hΩ_dom hg_fin hg_diff hg_lip
  hseq

/-- Linear convergence of objective values and iterate distances for the accelerated inexact
proximal-gradient method under `μ ≤ L` for all `k ≥ 1`. -/
theorem accelPG_convergence_a (hμL : μ ≤ L) {k : ℕ} (hk : 1 ≤ k) :
    (f (y k) + g (y k)).toReal -
        (f (compositeMinimizer f g) + g (compositeMinimizer f g)).toReal ≤
      (L * ‖compositeMinimizer f g - x 0‖ ^ 2 / (2 * σ_u)) *
        (1 - proxGradRateGamma σ_u * Real.sqrt (μ / L)) ^ (k - 1) ∧
    max ‖compositeMinimizer f g - y k‖ ‖compositeMinimizer f g - x k‖ ≤
      Real.sqrt (L / (σ_u * μ)) * ‖compositeMinimizer f g - x 0‖ *
        (1 - proxGradRateGamma σ_u * Real.sqrt (μ / L)) ^ (((k - 1 : ℕ) : ℝ) / 2) := by
  set xStar : H := compositeMinimizer f g
  set d₀ : ℝ := ‖xStar - x 0‖
  set lam : ℝ := proxGradStepLam μ L σ_u
  set α : ℝ := strongAHPERateAlpha μ lam
  set β : ℝ := proxGradRateGamma σ_u * Real.sqrt (μ / L)
  have hμ := hseq.mu_pos
  have hL := hseq.L_pos
  have hσ_u := hseq.sigma_u_pos
  have hlam : 0 < lam := hseq.lam_pos
  have hlam_gt : σ_u / L < lam := proxGradStepLam_gt_div hμ hL hσ_u
  have hAHPE := hseq.isStrongAHPESeq hg_sc hΩ_closed hΩ_conv hΩ_dom hg_fin hg_diff hg_lip
  have hlin := strongAHPE_linear_convergence_a hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom hAHPE hlam
    (fun _ _ ↦ le_rfl) hk
  obtain ⟨hβα, hβ_Ioo⟩ := proxGrad_alpha_gt hμ hμL hσ_u
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr (strongAHPERateAlpha_mem_Ioo hμ hlam).2.le
  have h1α_le : 1 - α ≤ 1 - β := by linarith
  have hpow_le : (1 - α) ^ (k - 1) ≤ (1 - β) ^ (k - 1) :=
    pow_le_pow_left₀ h1α_nn h1α_le (k - 1)
  have hrpow_le : (1 - α) ^ (((k - 1 : ℕ) : ℝ) / 2) ≤ (1 - β) ^ (((k - 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_le_rpow h1α_nn h1α_le (by positivity)
  refine ⟨?_, ?_⟩
  · have hcoeff : d₀ ^ 2 / (2 * lam) ≤ L * d₀ ^ 2 / (2 * σ_u) := by
      have h1 : d₀ ^ 2 / (2 * lam) ≤ d₀ ^ 2 / (2 * (σ_u / L)) :=
        div_le_div_of_nonneg_left (sq_nonneg d₀) (by positivity) (by linarith)
      have h2 : d₀ ^ 2 / (2 * (σ_u / L)) = L * d₀ ^ 2 / (2 * σ_u) := by
        field_simp [hL.ne', hσ_u.ne']
      exact h1.trans_eq h2
    exact hlin.1.trans (mul_le_mul hcoeff hpow_le (pow_nonneg h1α_nn _) (by positivity))
  · have hcoeff : d₀ / Real.sqrt (μ * lam) ≤ Real.sqrt (L / (σ_u * μ)) * d₀ := by
      have hsq_le : Real.sqrt (μ * (σ_u / L)) ≤ Real.sqrt (μ * lam) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlam_gt.le hμ.le)
      have h1 : d₀ / Real.sqrt (μ * lam) ≤ d₀ / Real.sqrt (μ * (σ_u / L)) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.mpr (by positivity)) hsq_le
      have h2 : d₀ / Real.sqrt (μ * (σ_u / L)) = Real.sqrt (L / (σ_u * μ)) * d₀ := by
        have hsqrt_eq : Real.sqrt (L / (σ_u * μ)) = 1 / Real.sqrt (μ * (σ_u / L)) := by
          rw [show μ * (σ_u / L) = (σ_u * μ) / L by ring, Real.sqrt_div hL.le,
            Real.sqrt_div (by positivity)]
          have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
          have hsμ : 0 < Real.sqrt (σ_u * μ) := Real.sqrt_pos.mpr (by positivity)
          field_simp [hsL.ne', hsμ.ne']
        rw [hsqrt_eq]
        ring
      exact h1.trans_eq h2
    exact hlin.2.trans (mul_le_mul hcoeff hrpow_le (Real.rpow_nonneg h1α_nn _) (by positivity))

/-- Linear convergence of approximate composite stationarity residuals for the accelerated inexact
proximal-gradient method under `μ ≤ L` for all `k ≥ 1`. -/
theorem accelPG_convergence_b (hμL : μ ≤ L) {k : ℕ} (hk : 1 ≤ k) :
    v (k + 1) ∈ TauCeti.epsSubdifferential (innerₗ H) f (ε (k + 1)) (y (k + 1)) +
        TauCeti.subdifferential (innerₗ H) g (y (k + 1)) ∧
      ‖v (k + 1)‖ ≤
        (6 * ‖compositeMinimizer f g - x 0‖ * L ^ ((3 : ℝ) / 2) /
          (μ ^ ((1 : ℝ) / 2) * σ_u ^ ((3 : ℝ) / 2))) *
          (1 + (σ_u + σ_hat) * Real.sqrt (1 + σ_u * μ / L)) *
          (1 - proxGradRateGamma σ_u * Real.sqrt (μ / L)) ^ (((k - 1 : ℕ) : ℝ) / 2) ∧
      ε (k + 1) ≤
        (3 * (σ_u + σ_hat) ^ 2 * ‖compositeMinimizer f g - x 0‖ ^ 2 * L ^ 2 / (σ_u ^ 2 * μ)) *
          (1 - proxGradRateGamma σ_u * Real.sqrt (μ / L)) ^ (k - 1) := by
  set xStar : H := compositeMinimizer f g
  set d₀ : ℝ := ‖xStar - x 0‖
  set lam : ℝ := proxGradStepLam μ L σ_u
  set σ : ℝ := σ_u + σ_hat
  set α : ℝ := strongAHPERateAlpha μ lam
  set β : ℝ := proxGradRateGamma σ_u * Real.sqrt (μ / L)
  have hμ := hseq.mu_pos
  have hL := hseq.L_pos
  have hσ_u := hseq.sigma_u_pos
  have hσ_nn : 0 ≤ σ := by linarith [hseq.sigma_u_pos, hseq.sigma_hat_nonneg]
  have hlam : 0 < lam := hseq.lam_pos
  have hlam_gt : σ_u / L < lam := proxGradStepLam_gt_div hμ hL hσ_u
  have hAHPE := hseq.isStrongAHPESeq hg_sc hΩ_closed hΩ_conv hΩ_dom hg_fin hg_diff hg_lip
  have hlin := strongAHPE_linear_convergence_b hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom hAHPE hlam
    (fun _ _ ↦ le_rfl) hk
  obtain ⟨hβα, _⟩ := proxGrad_alpha_gt hμ hμL hσ_u
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr (strongAHPERateAlpha_mem_Ioo hμ hlam).2.le
  have h1α_le : 1 - α ≤ 1 - β := by linarith
  have hpow_le : (1 - α) ^ (k - 1) ≤ (1 - β) ^ (k - 1) :=
    pow_le_pow_left₀ h1α_nn h1α_le (k - 1)
  have hrpow_le : (1 - α) ^ (((k - 1 : ℕ) : ℝ) / 2) ≤ (1 - β) ^ (((k - 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_le_rpow h1α_nn h1α_le (by positivity)
  refine ⟨hlin.1, ?_, ?_⟩
  · have hanti := antitoneOn_one_add_mul_sqrt_div_rpow hσ_nn hμ.le
      (Set.mem_Ioi.mpr (div_pos hσ_u hL)) (Set.mem_Ioi.mpr hlam) hlam_gt.le
    dsimp only at hanti
    have hfac1 : (1 : ℝ) / (6 : ℝ) ^ (-(1 : ℝ) / 2) ≤ 6 := inv_six_rpow_neg_half_le_six
    have hcoeff :
        ((1 + σ * Real.sqrt (1 + μ * lam)) /
          ((6 : ℝ) ^ (-(1 : ℝ) / 2) * μ ^ ((1 : ℝ) / 2) * lam ^ ((3 : ℝ) / 2))) * d₀ ≤
        (6 * d₀ * L ^ ((3 : ℝ) / 2) / (μ ^ ((1 : ℝ) / 2) * σ_u ^ ((3 : ℝ) / 2))) *
          (1 + σ * Real.sqrt (1 + σ_u * μ / L)) := by
      have h6_ne : (6 : ℝ) ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hμ_rpow : 0 < μ ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hμ _
      have hlam_rpow : 0 < lam ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlam _
      have hσ_rpow : 0 < σ_u ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hσ_u _
      have hL_rpow : 0 < L ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hL _
      have hdiv_rpow : (σ_u / L) ^ ((3 : ℝ) / 2) = σ_u ^ ((3 : ℝ) / 2) / L ^ ((3 : ℝ) / 2) :=
        Real.div_rpow hσ_u.le hL.le _
      have hrew_l :
          ((1 + σ * Real.sqrt (1 + μ * lam)) /
            ((6 : ℝ) ^ (-(1 : ℝ) / 2) * μ ^ ((1 : ℝ) / 2) * lam ^ ((3 : ℝ) / 2))) * d₀ =
          ((1 : ℝ) / (6 : ℝ) ^ (-(1 : ℝ) / 2)) * (d₀ / μ ^ ((1 : ℝ) / 2)) *
            ((1 + σ * Real.sqrt (1 + μ * lam)) / lam ^ ((3 : ℝ) / 2)) := by
        field_simp [h6_ne, hμ_rpow.ne', hlam_rpow.ne']
      have hrew_r :
          (6 * d₀ * L ^ ((3 : ℝ) / 2) / (μ ^ ((1 : ℝ) / 2) * σ_u ^ ((3 : ℝ) / 2))) *
            (1 + σ * Real.sqrt (1 + σ_u * μ / L)) =
          6 * (d₀ / μ ^ ((1 : ℝ) / 2)) *
            ((1 + σ * Real.sqrt (1 + μ * (σ_u / L))) / (σ_u / L) ^ ((3 : ℝ) / 2)) := by
        rw [hdiv_rpow, show μ * (σ_u / L) = σ_u * μ / L by ring]
        field_simp [hμ_rpow.ne', hσ_rpow.ne', hL_rpow.ne']
      rw [hrew_l, hrew_r]
      have hstep1 :
          ((1 : ℝ) / (6 : ℝ) ^ (-(1 : ℝ) / 2)) * (d₀ / μ ^ ((1 : ℝ) / 2)) ≤
            6 * (d₀ / μ ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hfac1 (div_nonneg (norm_nonneg _) hμ_rpow.le)
      exact mul_le_mul hstep1 hanti (by positivity) (by positivity)
    exact hlin.2.1.trans (mul_le_mul hcoeff hrpow_le (Real.rpow_nonneg h1α_nn _) (by positivity))
  · have hcoeff :
        (3 * σ ^ 2 * d₀ ^ 2) / (μ * lam ^ 2) ≤ 3 * σ ^ 2 * d₀ ^ 2 * L ^ 2 / (σ_u ^ 2 * μ) := by
      have hsq_lt : (σ_u / L) ^ 2 ≤ lam ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hσ_u.le hL.le) hlam_gt.le 2
      have h1 : (3 * σ ^ 2 * d₀ ^ 2) / (μ * lam ^ 2) ≤
          (3 * σ ^ 2 * d₀ ^ 2) / (μ * (σ_u / L) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hsq_lt hμ.le)
      have h2 : (3 * σ ^ 2 * d₀ ^ 2) / (μ * (σ_u / L) ^ 2) =
          3 * σ ^ 2 * d₀ ^ 2 * L ^ 2 / (σ_u ^ 2 * μ) := by
        field_simp [hμ.ne', hσ_u.ne', hL.ne']
      exact h1.trans_eq h2
    exact hlin.2.2.trans (mul_le_mul hcoeff hpow_le (pow_nonneg h1α_nn _) (by positivity))

/-- Objective-value and iterate-distance linear convergence corollary for any nontrivial closed
convex domain `Ω`, deriving `μ ≤ L` automatically from `Ω.Nontrivial`. -/
theorem accelPG_convergence_of_nontrivial_a (hΩ_nt : Ω.Nontrivial) {k : ℕ} (hk : 1 ≤ k) :
    (f (y k) + g (y k)).toReal -
        (f (compositeMinimizer f g) + g (compositeMinimizer f g)).toReal ≤
      (L * ‖compositeMinimizer f g - x 0‖ ^ 2 / (2 * σ_u)) *
        (1 - proxGradRateGamma σ_u * Real.sqrt (μ / L)) ^ (k - 1) ∧
    max ‖compositeMinimizer f g - y k‖ ‖compositeMinimizer f g - x k‖ ≤
      Real.sqrt (L / (σ_u * μ)) * ‖compositeMinimizer f g - x 0‖ *
        (1 - proxGradRateGamma σ_u * Real.sqrt (μ / L)) ^ (((k - 1 : ℕ) : ℝ) / 2) :=
  accelPG_convergence_a hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom hΩ_closed hΩ_conv hΩ_dom hg_fin
    hg_diff hg_lip hseq (mu_le_lip_of_nontrivial hg_sc hΩ_nt hg_fin hg_diff hg_lip) hk

/-- Approximate composite stationarity residual linear convergence corollary for any nontrivial
closed convex domain `Ω`, deriving `μ ≤ L` automatically from `Ω.Nontrivial`. -/
theorem accelPG_convergence_of_nontrivial_b (hΩ_nt : Ω.Nontrivial) {k : ℕ} (hk : 1 ≤ k) :
    v (k + 1) ∈ TauCeti.epsSubdifferential (innerₗ H) f (ε (k + 1)) (y (k + 1)) +
        TauCeti.subdifferential (innerₗ H) g (y (k + 1)) ∧
      ‖v (k + 1)‖ ≤
        (6 * ‖compositeMinimizer f g - x 0‖ * L ^ ((3 : ℝ) / 2) /
          (μ ^ ((1 : ℝ) / 2) * σ_u ^ ((3 : ℝ) / 2))) *
          (1 + (σ_u + σ_hat) * Real.sqrt (1 + σ_u * μ / L)) *
          (1 - proxGradRateGamma σ_u * Real.sqrt (μ / L)) ^ (((k - 1 : ℕ) : ℝ) / 2) ∧
      ε (k + 1) ≤
        (3 * (σ_u + σ_hat) ^ 2 * ‖compositeMinimizer f g - x 0‖ ^ 2 * L ^ 2 / (σ_u ^ 2 * μ)) *
          (1 - proxGradRateGamma σ_u * Real.sqrt (μ / L)) ^ (k - 1) :=
  accelPG_convergence_b hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom hΩ_closed hΩ_conv hΩ_dom hg_fin
    hg_diff hg_lip hseq (mu_le_lip_of_nontrivial hg_sc hΩ_nt hg_fin hg_diff hg_lip) hk

end MainConvergenceTheorems

end AccelPGConvergence

/-! ### Singleton-domain boundary counterexample and intended-domain non-vacuity -/

section CounterexampleAndNonVacuity

private noncomputable def singletonPGIter {H : Type*} [AddCommGroup H] [Module ℝ H]
    (x₀ : H) (lam : ℝ) (a A : ℕ → ℝ) : ℕ → H
  | 0 => x₀
  | k + 1 =>
    let xk := singletonPGIter x₀ lam a A k
    let xTil := strongAHPETildeX 4 (A k) (a (k + 1)) lam xk 0
    let uk := (1 / lam) • xTil
    strongAHPENextX 4 (A k) (A (k + 1)) (a (k + 1)) xk 0 uk

/-- On `EuclideanSpace ℝ (Fin 2)`, when `Ω = {0}` is a singleton and `L = 1 < 4 = μ`, all standing
assumptions of the composite first-order setup and `IsAccelPGSeq` hold for `f = ι_{0}`,
`g(z) = 2 * ‖z‖ ^ 2`, `σ_u = 1 / 2`, `σ_hat = 0`, and an exact proximal-gradient trajectory with
`x 0 ≠ 0`, yet both the rate comparison
`proxGradRateGamma σ_u * √(μ / L) < strongAHPERateAlpha μ λ` and the `k = 2` objective bound
fail. -/
theorem exists_singleton_omega_not_accelPG_convergence :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → EReal) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (x y u v : ℕ → EuclideanSpace ℝ (Fin 2)) (ε a A : ℕ → ℝ),
      (∀ z, f z ≠ ⊥) ∧ LowerSemicontinuous f ∧
      Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | f q.1 ≤ q.2} ∧
      LowerSemicontinuous g ∧ IsStronglyConvexEReal 4 g ∧
      (∃ z₀, f z₀ + g z₀ ≠ ⊤) ∧
      IsClosed Ω ∧ Convex ℝ Ω ∧ {w | f w ≠ ⊤} ⊆ Ω ∧
      (∀ w ∈ Ω, ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤) ∧
      (∀ w ∈ Ω, DifferentiableAt ℝ (fun w' ↦ (g w').toReal) w) ∧
      (∀ x' ∈ Ω, ∀ y' ∈ Ω,
        ‖gradient (fun w' ↦ (g w').toReal) x' - gradient (fun w' ↦ (g w').toReal) y'‖ ≤
          (1 : ℝ) * ‖x' - y'‖) ∧
      IsAccelPGSeq f g Ω 4 1 (1 / 2) 0 x y u v ε a A ∧
      0 < ‖compositeMinimizer f g - x 0‖ ∧
      strongAHPERateAlpha 4 (proxGradStepLam 4 1 (1 / 2)) ≤
        proxGradRateGamma (1 / 2) * Real.sqrt (4 / 1) ∧
      ((1 : ℝ) * ‖compositeMinimizer f g - x 0‖ ^ 2 / (2 * (1 / 2))) *
          (1 - proxGradRateGamma (1 / 2) * Real.sqrt (4 / 1)) ^ (2 - 1) <
        (f (y 2) + g (y 2)).toReal -
          (f (compositeMinimizer f g) + g (compositeMinimizer f g)).toReal := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let f : E → EReal := fun z ↦ if z = 0 then ((0 : ℝ) : EReal) else ⊤
  let g : E → EReal := fun z ↦ (((2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
  let Ω : Set E := {0}
  let lam : ℝ := proxGradStepLam 4 1 (1 / 2)
  have hlam_pos : 0 < lam := proxGradStepLam_pos (by norm_num) one_pos (by norm_num)
  let A : ℕ → ℝ := strongAHPECumA 4 (fun _ ↦ lam)
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else strongAHPEStepA 4 (A (k - 1)) lam
  let x : ℕ → E := singletonPGIter x₀ lam a A
  let y : ℕ → E := fun _ ↦ 0
  let u : ℕ → E := fun k ↦
    if k = 0 then 0
    else (1 / lam) • strongAHPETildeX 4 (A (k - 1)) (a k) lam (x (k - 1)) 0
  let v : ℕ → E := u
  let ε : ℕ → ℝ := fun _ ↦ 0
  have hf_bot : ∀ z : E, f z ≠ ⊥ := by
    intro z
    by_cases hz : z = 0 <;> simp [f, hz]
  have hf_epi : {q : E × ℝ | f q.1 ≤ q.2} = ({0} : Set E) ×ˢ Set.Ici (0 : ℝ) := by
    ext ⟨z, r⟩
    by_cases hz : z = 0 <;> simp [f, hz]
  have hf_lsc : LowerSemicontinuous f := by
    rw [← isClosed_epigraph_iff_lowerSemicontinuous hf_bot, hf_epi]
    exact isClosed_singleton.prod isClosed_Ici
  have hf_conv : Convex ℝ {q : E × ℝ | f q.1 ≤ q.2} := by
    rw [hf_epi]
    exact (convex_singleton (0 : E)).prod (convex_Ici (0 : ℝ))
  have hg_lsc : LowerSemicontinuous g :=
    (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous
  have hg_sc : IsStronglyConvexEReal 4 g := by
    rw [isStronglyConvexEReal_iff_convex_epigraph_sub_sq]
    refine ⟨by norm_num, fun _ ↦ EReal.coe_ne_bot _, ?_⟩
    have hzero_epi :
        {p : E × ℝ | g p.1 - (((4 / 2 : ℝ) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
          (Set.univ : Set E) ×ˢ Set.Ici (0 : ℝ) := by
      ext ⟨z, r⟩
      have hsub : (2 : ℝ) * ‖z‖ ^ 2 - (4 / 2 : ℝ) * ‖z‖ ^ 2 = 0 := by ring
      simp only [g, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ici,
        ← EReal.coe_sub, hsub, EReal.coe_le_coe_iff]
    rw [hzero_epi]
    exact convex_univ.prod (convex_Ici (0 : ℝ))
  have hdom : ∃ z₀ : E, f z₀ + g z₀ ≠ ⊤ := ⟨0, by simp [f, g]⟩
  have hΩ_closed : IsClosed Ω := isClosed_singleton
  have hΩ_conv : Convex ℝ Ω := convex_singleton 0
  have hΩ_dom : {w : E | f w ≠ ⊤} ⊆ Ω := by
    intro w hw
    by_contra hne
    exact hw (by simp [f, show w ≠ 0 from hne])
  have hg_toReal : (fun w' : E ↦ (g w').toReal) = fun w' : E ↦ (2 : ℝ) * ‖w'‖ ^ 2 := by
    ext w'; exact EReal.toReal_coe _
  have hg_fin : ∀ w ∈ Ω, ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤ :=
    fun _ _ ↦ Filter.Eventually.of_forall (fun _ ↦ EReal.coe_ne_top _)
  have hg_diff : ∀ w ∈ Ω, DifferentiableAt ℝ (fun w' ↦ (g w').toReal) w := by
    intro w _
    rw [hg_toReal]
    exact differentiableAt_const_mul_norm_sq 2 w
  have hg_lip : ∀ x' ∈ Ω, ∀ y' ∈ Ω,
      ‖gradient (fun w' ↦ (g w').toReal) x' - gradient (fun w' ↦ (g w').toReal) y'‖ ≤
        (1 : ℝ) * ‖x' - y'‖ := by
    rintro x' rfl y' rfl
    simp
  have hgrad0 : gradient (fun w' ↦ (g w').toReal) 0 = 0 := by
    rw [hg_toReal, gradient_const_mul_norm_sq]
    simp
  have hmin0 : compositeMinimizer f g = 0 := by
    symm
    rw [eq_compositeMinimizer_iff hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom, isMinOn_univ_iff]
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · simp only [Pi.add_apply, f, g, hz, ↓reduceIte,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), le_top]
  have hseq : IsAccelPGSeq f g Ω 4 1 (1 / 2) 0 x y u v ε a A := by
    rw [isAccelPGSeq_def]
    refine ⟨by norm_num, one_pos, le_rfl, by norm_num, by norm_num, by norm_num,
      strongAHPECumA_zero 4 _, fun k ↦ ?_⟩
    refine ⟨rfl, strongAHPECumA_succ 4 _ k, ?_, ?_, rfl⟩
    · rw [isApproxPGSol_zero_iff (by norm_num : (0 : ℝ) ≤ 4)]
      have hproj : Metric.nearestPointProj Ω
          (strongAHPETildeX 4 (A k) (a (k + 1)) lam (x k) (y k)) = 0 := by
        have hmem := nearestPointProj_mem_of_isClosed_convex ⟨(0 : E), rfl⟩ hΩ_closed hΩ_conv
          (strongAHPETildeX 4 (A k) (a (k + 1)) lam (x k) (y k))
        exact Set.mem_singleton_iff.mp hmem
      refine ⟨hlam_pos, rfl, ?_, ?_⟩
      · rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hf_bot
          (by simp [f] : f 0 ≠ ⊤)]
        intro x' hx'
        have hx'0 : x' = 0 := hΩ_dom hx'
        subst hx'0
        simp [f]
      · rw [hproj, hgrad0, add_zero]
        dsimp [u, y]
        change lam • ((1 / lam) • strongAHPETildeX 4 (A k) (a (k + 1)) lam (x k) 0 + 0) -
          strongAHPETildeX 4 (A k) (a (k + 1)) lam (x k) 0 = 0
        rw [add_zero, smul_smul, mul_one_div_cancel hlam_pos.ne', one_smul, sub_self]
    · dsimp [v, y]
      rw [hgrad0, add_zero]
  have hrate_gt_one : (1 : ℝ) < proxGradRateGamma (1 / 2) * Real.sqrt (4 / 1) := by
    rw [proxGradRateGamma_def, ← Real.sqrt_mul (by norm_num)]
    have h43 : (1 : ℝ) < ((1 + (1 / 2 : ℝ))⁻¹ * (1 / 2)) * (4 / 1) := by norm_num
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one h43
  have halpha_le :
      strongAHPERateAlpha 4 (proxGradStepLam 4 1 (1 / 2)) ≤
        proxGradRateGamma (1 / 2) * Real.sqrt (4 / 1) :=
    ((strongAHPERateAlpha_mem_Ioo (by norm_num) hlam_pos).2.trans hrate_gt_one).le
  have hd0_pos : 0 < ‖compositeMinimizer f g - x 0‖ := by
    rw [hmin0, zero_sub, norm_neg]
    exact norm_pos_iff.mpr hx₀
  have hfail :
      ((1 : ℝ) * ‖compositeMinimizer f g - x 0‖ ^ 2 / (2 * (1 / 2))) *
          (1 - proxGradRateGamma (1 / 2) * Real.sqrt (4 / 1)) ^ (2 - 1) <
        (f (y 2) + g (y 2)).toReal -
          (f (compositeMinimizer f g) + g (compositeMinimizer f g)).toReal := by
    rw [hmin0]
    simp only [y, f, g, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_self, Nat.reduceSub, pow_one]
    have hcoeff_pos : 0 < (1 : ℝ) * ‖(0 : E) - x 0‖ ^ 2 / (2 * (1 / 2)) := by
      have : 0 < ‖(0 : E) - x 0‖ := by simpa [hmin0] using hd0_pos
      positivity
    have hneg : 1 - proxGradRateGamma (1 / 2) * Real.sqrt (4 / 1) < 0 := sub_neg.mpr hrate_gt_one
    exact mul_neg_of_pos_of_neg hcoeff_pos hneg
  exact ⟨f, g, Ω, x, y, u, v, ε, a, A, hf_bot, hf_lsc, hf_conv, hg_lsc, hg_sc, hdom, hΩ_closed,
    hΩ_conv, hΩ_dom, hg_fin, hg_diff, hg_lip, hseq, hd0_pos, halpha_le, hfail⟩

private noncomputable def exactPGQuadIter {H : Type*} [AddCommGroup H] [Module ℝ H]
    (x₀ : H) (lam : ℝ) (a A : ℕ → ℝ) : ℕ → H × H
  | 0 => (x₀, x₀)
  | k + 1 =>
    let prev := exactPGQuadIter x₀ lam a A k
    let xTil := strongAHPETildeX 1 (A k) (a (k + 1)) lam prev.1 prev.2
    let yNext := (1 - lam) • xTil
    (strongAHPENextX 1 (A k) (A (k + 1)) (a (k + 1)) prev.1 yNext yNext, yNext)

/-- On every nontrivial complete real inner product space `H`, there exist `f = 0`,
`g(z) = (1 / 2) * ‖z‖ ^ 2`, `Ω = Set.univ` (nontrivial), and an exact (`σ_hat = 0`, `ε_k = 0`)
accelerated proximal-gradient trajectory with `μ = 1`, `L = 1`, `σ_u = 1 / 2`, and
`0 < ‖compositeMinimizer f g - x 0‖`. -/
theorem exists_nontrivial_isAccelPGSeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (f g : H → EReal) (Ω : Set H) (x y u v : ℕ → H) (ε a A : ℕ → ℝ),
      (∀ z : H, f z ≠ ⊥) ∧ LowerSemicontinuous f ∧ Convex ℝ {q : H × ℝ | f q.1 ≤ q.2} ∧
      LowerSemicontinuous g ∧ IsStronglyConvexEReal 1 g ∧ (∃ z₀ : H, f z₀ + g z₀ ≠ ⊤) ∧
      IsClosed Ω ∧ Convex ℝ Ω ∧ Ω.Nontrivial ∧ {w : H | f w ≠ ⊤} ⊆ Ω ∧
      (∀ w ∈ Ω, ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤) ∧
      (∀ w ∈ Ω, DifferentiableAt ℝ (fun w' ↦ (g w').toReal) w) ∧
      (∀ x' ∈ Ω, ∀ y' ∈ Ω,
        ‖gradient (fun w' ↦ (g w').toReal) x' - gradient (fun w' ↦ (g w').toReal) y'‖ ≤
          (1 : ℝ) * ‖x' - y'‖) ∧
      IsAccelPGSeq f g Ω 1 1 (1 / 2) 0 x y u v ε a A ∧
      0 < ‖compositeMinimizer f g - x 0‖ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let f : H → EReal := fun _ ↦ ((0 : ℝ) : EReal)
  let g : H → EReal := fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
  let Ω : Set H := Set.univ
  let lam : ℝ := proxGradStepLam 1 1 (1 / 2)
  have hlam_pos : 0 < lam := proxGradStepLam_pos one_pos one_pos (by norm_num)
  let A : ℕ → ℝ := strongAHPECumA 1 (fun _ ↦ lam)
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else strongAHPEStepA 1 (A (k - 1)) lam
  let xy : ℕ → H × H := exactPGQuadIter x₀ lam a A
  let x : ℕ → H := fun k ↦ (xy k).1
  let y : ℕ → H := fun k ↦ (xy k).2
  let u : ℕ → H := fun _ ↦ 0
  let v : ℕ → H := fun k ↦ if k = 0 then 0 else y k
  let ε : ℕ → ℝ := fun _ ↦ 0
  have hf_bot : ∀ z : H, f z ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot 0
  have hf_lsc : LowerSemicontinuous f := lowerSemicontinuous_const
  have hf_conv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2} := by
    rintro ⟨z₁, α₁⟩ h₁ ⟨z₂, α₂⟩ h₂ p q hp hq _
    simp only [f, Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at h₁ h₂ ⊢
    positivity
  have hg_lsc : LowerSemicontinuous g :=
    (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous
  have hg_sc : IsStronglyConvexEReal 1 g := by
    rw [isStronglyConvexEReal_iff_convex_epigraph_sub_sq]
    refine ⟨one_pos, fun _ ↦ EReal.coe_ne_bot _, ?_⟩
    convert hf_conv using 1
    ext ⟨z, α⟩
    simp only [f, g, Set.mem_ofPred_eq, ← EReal.coe_sub, sub_self]
  have hdom : ∃ z₀ : H, f z₀ + g z₀ ≠ ⊤ := ⟨0, by simp [f, g]⟩
  have hΩ_closed : IsClosed Ω := isClosed_univ
  have hΩ_conv : Convex ℝ Ω := convex_univ
  have hΩ_nt : Ω.Nontrivial := Set.nontrivial_univ
  have hΩ_dom : {w : H | f w ≠ ⊤} ⊆ Ω := Set.subset_univ _
  have hg_toReal : (fun w' : H ↦ (g w').toReal) = fun w' : H ↦ (1 / 2 : ℝ) * ‖w'‖ ^ 2 := by
    ext w'; exact EReal.toReal_coe _
  have hg_fin : ∀ w ∈ Ω, ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤ :=
    fun _ _ ↦ Filter.Eventually.of_forall (fun _ ↦ EReal.coe_ne_top _)
  have hg_diff : ∀ w ∈ Ω, DifferentiableAt ℝ (fun w' ↦ (g w').toReal) w := by
    intro w _
    rw [hg_toReal]
    exact differentiableAt_const_mul_norm_sq (1 / 2) w
  have hgrad_id : ∀ w : H, gradient (fun w' ↦ (g w').toReal) w = w := by
    intro w
    rw [hg_toReal, gradient_const_mul_norm_sq]
    norm_num
  have hg_lip : ∀ x' ∈ Ω, ∀ y' ∈ Ω,
      ‖gradient (fun w' ↦ (g w').toReal) x' - gradient (fun w' ↦ (g w').toReal) y'‖ ≤
        (1 : ℝ) * ‖x' - y'‖ := by
    intro x' _ y' _
    rw [hgrad_id x', hgrad_id y', one_mul]
  have hproj_univ : ∀ w : H, Metric.nearestPointProj Ω w = w := by
    intro w
    have hle :=
      norm_sub_nearestPointProj_le ⟨w, Set.mem_univ w⟩ hΩ_closed hΩ_conv w (Set.mem_univ w)
    rw [sub_self, norm_zero] at hle
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm
  have hmin0 : compositeMinimizer f g = 0 := by
    symm
    rw [eq_compositeMinimizer_iff hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom, isMinOn_univ_iff]
    intro z
    simp only [Pi.add_apply, f, g, ← EReal.coe_add, EReal.coe_le_coe_iff, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
    positivity
  have hseq : IsAccelPGSeq f g Ω 1 1 (1 / 2) 0 x y u v ε a A := by
    rw [isAccelPGSeq_def]
    refine ⟨one_pos, one_pos, le_rfl, by norm_num, by norm_num, by norm_num,
      strongAHPECumA_zero 1 _, fun k ↦ ?_⟩
    refine ⟨rfl, strongAHPECumA_succ 1 _ k, ?_, ?_, rfl⟩
    · rw [isApproxPGSol_zero_iff zero_le_one]
      refine ⟨hlam_pos, rfl, ?_, ?_⟩
      · change (0 : H) ∈
          TauCeti.subdifferential (innerₗ H) (fun _ ↦ ((0 : ℝ) : EReal)) (y (k + 1))
        rw [TauCeti.mem_subdifferential_coe_iff]
        intro _
        simp
      · set xTil : H := strongAHPETildeX 1 (A k) (a (k + 1)) lam (x k) (y k)
        rw [hproj_univ xTil, hgrad_id xTil]
        have hy_eq : y (k + 1) = (1 - lam) • xTil := rfl
        dsimp [u]
        rw [zero_add, hy_eq, ← add_smul, add_sub_cancel, one_smul, sub_self]
    · dsimp [v, u]
      rw [zero_add, hgrad_id (y (k + 1))]
  refine ⟨f, g, Ω, x, y, u, v, ε, a, A, hf_bot, hf_lsc, hf_conv, hg_lsc, hg_sc, hdom, hΩ_closed,
    hΩ_conv, hΩ_nt, hΩ_dom, hg_fin, hg_diff, hg_lip, hseq, ?_⟩
  rw [hmin0, zero_sub, norm_neg]
  exact norm_pos_iff.mpr hx₀

/-- Concrete specialization of `exists_nontrivial_isAccelPGSeq` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nontrivial_isAccelPGSeq_euclideanSpace :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → EReal) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (x y u v : ℕ → EuclideanSpace ℝ (Fin 2)) (ε a A : ℕ → ℝ),
      (∀ z, f z ≠ ⊥) ∧ LowerSemicontinuous f ∧
      Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | f q.1 ≤ q.2} ∧
      LowerSemicontinuous g ∧ IsStronglyConvexEReal 1 g ∧
      (∃ z₀, f z₀ + g z₀ ≠ ⊤) ∧
      IsClosed Ω ∧ Convex ℝ Ω ∧ Ω.Nontrivial ∧ {w | f w ≠ ⊤} ⊆ Ω ∧
      (∀ w ∈ Ω, ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤) ∧
      (∀ w ∈ Ω, DifferentiableAt ℝ (fun w' ↦ (g w').toReal) w) ∧
      (∀ x' ∈ Ω, ∀ y' ∈ Ω,
        ‖gradient (fun w' ↦ (g w').toReal) x' - gradient (fun w' ↦ (g w').toReal) y'‖ ≤
          (1 : ℝ) * ‖x' - y'‖) ∧
      IsAccelPGSeq f g Ω 1 1 (1 / 2) 0 x y u v ε a A ∧
      0 < ‖compositeMinimizer f g - x 0‖ :=
  exists_nontrivial_isAccelPGSeq

end CounterexampleAndNonVacuity

end Papers.arxiv_2102_02045

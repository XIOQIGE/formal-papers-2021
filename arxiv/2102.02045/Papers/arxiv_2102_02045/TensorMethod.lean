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

public import Papers.arxiv_2102_02045.LargeStepAHPE
public import Papers.arxiv_2102_02045.TensorSubproblem

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2102_02045.AuxiliaryLemmas

/-!
# Accelerated Inexact High-Order Tensor Method and Superlinear Convergence

This module formalizes the $p$-th order relative-error accelerated tensor algorithm, its
specialization to the large-step strongly convex A-HPE framework, its global superlinear
convergence rates, the $p = 2$ accelerated inexact proximal-Newton specialization, a concrete
Hilbert-space counterexample to the literal dual-residual formula in `\eqref{eq:alg_nv}`, and
intended-domain non-vacuity trajectories for M. Marques Alves (`arXiv:2102.02045v2`), proved
under standard Lean axioms.

## Main declarations

* High-order tensor large-step constant and trajectory predicate:
  `tensorTheta`, `tensorTheta_def`, `tensorTheta_pos`,
  `IsAccelTensorSeq`, `isAccelTensorSeq_def`, `isAccelTensorSeq_iff`,
  `IsAccelTensorSeq.two_le_p`, `IsAccelTensorSeq.one_le_p`, `IsAccelTensorSeq.mu_pos`,
  `IsAccelTensorSeq.Lp_pos`, `IsAccelTensorSeq.p_mul_Lp_le_M`, `IsAccelTensorSeq.M_pos`,
  `IsAccelTensorSeq.Lp_add_M_pos`, `IsAccelTensorSeq.sigma_hat_nonneg`,
  `IsAccelTensorSeq.sigma_l_pos`, `IsAccelTensorSeq.sigma_l_lt_sigma_u`,
  `IsAccelTensorSeq.sigma_u_lt_one`, `IsAccelTensorSeq.sigma_lt_one`,
  `IsAccelTensorSeq.sigma_mem_Ico`, `IsAccelTensorSeq.sigma_bracket_lt`,
  `IsAccelTensorSeq.A_zero`, `IsAccelTensorSeq.a_succ_eq`, `IsAccelTensorSeq.A_succ_eq`,
  `IsAccelTensorSeq.approxTensorSol`, `IsAccelTensorSeq.lam_succ_pos`,
  `IsAccelTensorSeq.eps_succ_nonneg`, `IsAccelTensorSeq.step_lower_le`,
  `IsAccelTensorSeq.step_upper_le`, `IsAccelTensorSeq.v_succ_eq`,
  `IsAccelTensorSeq.x_succ_eq`, `IsAccelTensorSeq.theta_pos`.
* Embedding of accelerated tensor trajectories into large-step strongly convex A-HPE:
  `IsAccelTensorSeq.isLargeStepAHPESeq`.
* Superlinear step-size, cumulative-weight, non-asymptotic, and `IsBigO` convergence bounds:
  `accelTensor_lam_ge_div`, `accelTensor_lam_ge`, `accelTensor_A_succ_ge`,
  `accelTensor_convergence_a`, `accelTensor_convergence_b`,
  `accelTensor_isBigO_scaled_a`, `accelTensor_isBigO_scaled_b`,
  `accelTensor_isBigO_literal_of_le`.
* Accelerated inexact proximal-Newton (`p = 2`) specialization:
  `proximalNewton_convergence_a`, `proximalNewton_convergence_b`,
  `proximalNewton_isBigO_scaled_a`, `proximalNewton_isBigO_scaled_b`,
  `proximalNewton_isBigO_literal_of_le`.
* Counterexample to literal `\eqref{eq:alg_nv}` and non-degenerate trajectory witnesses:
  `exists_literal_alg_nv_not_mem_subdifferential`,
  `exists_nontrivial_isAccelTensorSeq`,
  `exists_nontrivial_isAccelTensorSeq_euclideanSpace`.

## Source correspondence

Read against `main.tex` (`arXiv:2102.02045v2`, lines 2024–2290):

* Algorithm 3 (``, `\eqref{eq:sigma10}`, `\eqref{eq:sigma11}`,
  `\eqref{eq:alg_xtil5}`–`\eqref{eq:alg_nv2}`, lines 2035–2098):
  `IsAccelTensorSeq` and its projections.
* Proposition 4.3 (``, `\eqref{eq:theta_tensor}`, lines 2169–2192):
  `tensorTheta`, `tensorTheta_def`, `tensorTheta_pos`, `IsAccelTensorSeq.isLargeStepAHPESeq`.
* Theorem 4.4 (``, lines 2200–2214):
  `accelTensor_lam_ge_div`, `accelTensor_lam_ge`, `accelTensor_A_succ_ge`,
  `accelTensor_convergence_a`, `accelTensor_convergence_b`,
  `accelTensor_isBigO_scaled_a`, `accelTensor_isBigO_scaled_b`,
  `accelTensor_isBigO_literal_of_le`.
* Section 4, Remark (i) (`p = 2` accelerated inexact proximal-Newton specialization,
  lines 2224–2226): `proximalNewton_convergence_a`, `proximalNewton_convergence_b`,
  `proximalNewton_isBigO_scaled_a`, `proximalNewton_isBigO_scaled_b`,
  `proximalNewton_isBigO_literal_of_le`.

## Formalization Notes

1. In step 2 of Algorithm 3 (`\eqref{eq:alg_nv}`, line 2088 of `arXiv:2102.02045v2`), the vector
   `v^{k+1}` is written as `u^{k+1} - ∇g_{z^k,p}(y^{k+1}) + ∇g(y^{k+1})`, whereas Proposition 4.2
   (`\eqref{eq:gulliver}`, line 1947, invoked in the proof of Proposition 4.3 on lines 2185–2188)
   defines `v = u + ∇g(y)` since `u ∈ ∂_ε f(y)` already excludes `∇g_{z,p}(y)`. With the literal
   `- ∇g_{z^k,p}(y^{k+1})` term retained, `v^{k+1}` need not belong to `∂_{ε_{k+1}} f(y^{k+1}) +
   ∂g(y^{k+1})`, as shown on `EuclideanSpace ℝ (Fin 2)` in
   `exists_literal_alg_nv_not_mem_subdifferential`. `IsAccelTensorSeq` uses the Proposition 4.2
   definition `v (k + 1) = u (k + 1) + gradient (fun w ↦ (g w).toReal) (y (k + 1))`.
2. Theorem 4.4 inherits the asymptotic `IsBigO` prefactor distinction from Theorem 3.3
   (`LargeStepAHPE.lean`): the non-asymptotic bounds and scaled superlinear `IsBigO` rates hold
   unconditionally (`accelTensor_convergence_a`, `accelTensor_convergence_b`,
   `accelTensor_isBigO_scaled_a`, `accelTensor_isBigO_scaled_b`), while dropping the inner
   prefactor `2 * μ * C / d₀ ^ (2 * (p - 1) / (p + 1))` inside the `k`-th power requires that
   prefactor to be at least `1` (`accelTensor_isBigO_literal_of_le`).
-/

public section

open Filter Set Topology
open scoped Pointwise InnerProductSpace

namespace Papers.arxiv_2102_02045

open Optimization

/-! ### High-order tensor large-step constant and trajectory predicate -/

section Definitions

/-- High-order tensor large-step constant `(p! * σ_l) / (L_p + M)`. -/
noncomputable def tensorTheta (p : ℕ) (σ_l L_p M : ℝ) : ℝ :=
  (p.factorial : ℝ) * σ_l / (L_p + M)

/-- Explicit defining formula for `tensorTheta`. -/
theorem tensorTheta_def (p : ℕ) (σ_l L_p M : ℝ) :
    tensorTheta p σ_l L_p M = (p.factorial : ℝ) * σ_l / (L_p + M) := by rfl

/-- Strict positivity of `tensorTheta p σ_l L_p M` when `0 < σ_l` and `0 < L_p + M`. -/
theorem tensorTheta_pos (p : ℕ) {σ_l L_p M : ℝ} (hσ_l : 0 < σ_l) (hLM : 0 < L_p + M) :
    0 < tensorTheta p σ_l L_p M := by
  rw [tensorTheta_def]
  have hfac : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  exact div_pos (mul_pos hfac hσ_l) hLM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Predicate asserting that `(x, y, u, v, lam, ε, a, A)` is an iterate and parameter trajectory
generated by the accelerated inexact $p$-th order tensor method for `(f, g)` on `Ω` with strong
convexity modulus `μ`, $p$-th derivative Lipschitz constant `L_p`, regularization parameter `M`,
subproblem relative-error tolerance `σ_hat`, and search-bracket parameters `(σ_l, σ_u)`. -/
def IsAccelTensorSeq (f g : H → EReal) (Ω : Set H) (p : ℕ) (μ L_p M σ_hat σ_l σ_u : ℝ)
    (x y u v : ℕ → H) (lam ε a A : ℕ → ℝ) : Prop :=
  2 ≤ p ∧ 0 < μ ∧ 0 < L_p ∧ (p : ℝ) * L_p ≤ M ∧ 0 ≤ σ_hat ∧ 0 < σ_l ∧ σ_l < σ_u ∧ σ_u < 1 ∧
    σ_u + σ_hat < 1 ∧ σ_l * (1 + σ_hat) ^ (p - 1) < σ_u * (1 - σ_hat) ^ (p - 1) ∧ A 0 = 0 ∧
    ∀ k : ℕ,
      a (k + 1) = strongAHPEStepA μ (A k) (lam (k + 1)) ∧
      A (k + 1) = A k + a (k + 1) ∧
      IsApproxTensorSol f g Ω p μ M σ_hat
        (strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)) (lam (k + 1))
        (y (k + 1)) (u (k + 1)) (ε (k + 1)) ∧
      (p.factorial : ℝ) * σ_l / (L_p + M) ≤
        lam (k + 1) *
          ‖y (k + 1) - strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ (p - 1) ∧
      lam (k + 1) *
          ‖y (k + 1) - strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ (p - 1) ≤
        (p.factorial : ℝ) * σ_u * Real.sqrt (1 + lam (k + 1) * μ) / (L_p + M) ∧
      v (k + 1) = u (k + 1) + gradient (fun w ↦ (g w).toReal) (y (k + 1)) ∧
      x (k + 1) = strongAHPENextX μ (A k) (A (k + 1)) (a (k + 1)) (x k) (y (k + 1)) (v (k + 1))

/-- Explicit defining formula for `IsAccelTensorSeq`. -/
theorem isAccelTensorSeq_def (f g : H → EReal) (Ω : Set H) (p : ℕ)
    (μ L_p M σ_hat σ_l σ_u : ℝ) (x y u v : ℕ → H) (lam ε a A : ℕ → ℝ) :
    IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A ↔
      2 ≤ p ∧ 0 < μ ∧ 0 < L_p ∧ (p : ℝ) * L_p ≤ M ∧ 0 ≤ σ_hat ∧ 0 < σ_l ∧ σ_l < σ_u ∧
        σ_u < 1 ∧ σ_u + σ_hat < 1 ∧
        σ_l * (1 + σ_hat) ^ (p - 1) < σ_u * (1 - σ_hat) ^ (p - 1) ∧ A 0 = 0 ∧
        ∀ k : ℕ,
          a (k + 1) = strongAHPEStepA μ (A k) (lam (k + 1)) ∧
          A (k + 1) = A k + a (k + 1) ∧
          IsApproxTensorSol f g Ω p μ M σ_hat
            (strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)) (lam (k + 1))
            (y (k + 1)) (u (k + 1)) (ε (k + 1)) ∧
          (p.factorial : ℝ) * σ_l / (L_p + M) ≤
            lam (k + 1) *
              ‖y (k + 1) -
                strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ (p - 1) ∧
          lam (k + 1) *
              ‖y (k + 1) -
                strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ (p - 1) ≤
            (p.factorial : ℝ) * σ_u * Real.sqrt (1 + lam (k + 1) * μ) / (L_p + M) ∧
          v (k + 1) = u (k + 1) + gradient (fun w ↦ (g w).toReal) (y (k + 1)) ∧
          x (k + 1) =
            strongAHPENextX μ (A k) (A (k + 1)) (a (k + 1)) (x k) (y (k + 1)) (v (k + 1)) :=
  Iff.rfl

/-- Simplification characterization of `IsAccelTensorSeq`. -/
@[simp, grind =]
theorem isAccelTensorSeq_iff {f g : H → EReal} {Ω : Set H} {p : ℕ}
    {μ L_p M σ_hat σ_l σ_u : ℝ} {x y u v : ℕ → H} {lam ε a A : ℕ → ℝ} :
    IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A ↔
      2 ≤ p ∧ 0 < μ ∧ 0 < L_p ∧ (p : ℝ) * L_p ≤ M ∧ 0 ≤ σ_hat ∧ 0 < σ_l ∧ σ_l < σ_u ∧
        σ_u < 1 ∧ σ_u + σ_hat < 1 ∧
        σ_l * (1 + σ_hat) ^ (p - 1) < σ_u * (1 - σ_hat) ^ (p - 1) ∧ A 0 = 0 ∧
        ∀ k : ℕ,
          a (k + 1) = strongAHPEStepA μ (A k) (lam (k + 1)) ∧
          A (k + 1) = A k + a (k + 1) ∧
          IsApproxTensorSol f g Ω p μ M σ_hat
            (strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)) (lam (k + 1))
            (y (k + 1)) (u (k + 1)) (ε (k + 1)) ∧
          (p.factorial : ℝ) * σ_l / (L_p + M) ≤
            lam (k + 1) *
              ‖y (k + 1) -
                strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ (p - 1) ∧
          lam (k + 1) *
              ‖y (k + 1) -
                strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ (p - 1) ≤
            (p.factorial : ℝ) * σ_u * Real.sqrt (1 + lam (k + 1) * μ) / (L_p + M) ∧
          v (k + 1) = u (k + 1) + gradient (fun w ↦ (g w).toReal) (y (k + 1)) ∧
          x (k + 1) =
            strongAHPENextX μ (A k) (A (k + 1)) (a (k + 1)) (x k) (y (k + 1)) (v (k + 1)) :=
  Iff.rfl

namespace IsAccelTensorSeq

variable {f g : H → EReal} {Ω : Set H} {p : ℕ} {μ L_p M σ_hat σ_l σ_u : ℝ}
  {x y u v : ℕ → H} {lam ε a A : ℕ → ℝ}

/-- Lower bound `2 ≤ p` on the Taylor model order in `IsAccelTensorSeq`. -/
theorem two_le_p (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    2 ≤ p := hT.1
/-- Derived lower bound `1 ≤ p` in `IsAccelTensorSeq`. -/
theorem one_le_p (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    1 ≤ p := le_trans (by decide : 1 ≤ 2) hT.two_le_p
/-- Strict positivity `0 < μ` of the strong convexity modulus in `IsAccelTensorSeq`. -/
theorem mu_pos (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    0 < μ := hT.2.1
/-- Strict positivity `0 < L_p` of the $p$-th derivative Lipschitz constant in
`IsAccelTensorSeq`. -/
theorem Lp_pos (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    0 < L_p := hT.2.2.1
/-- Regularization threshold `(p : ℝ) * L_p ≤ M` in `IsAccelTensorSeq`. -/
theorem p_mul_Lp_le_M (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    (p : ℝ) * L_p ≤ M := hT.2.2.2.1
/-- Strict positivity `0 < M` of the tensor regularization parameter in `IsAccelTensorSeq`. -/
theorem M_pos (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    0 < M := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two hT.two_le_p)
  exact lt_of_lt_of_le (mul_pos hp_pos hT.Lp_pos) hT.p_mul_Lp_le_M
/-- Strict positivity `0 < L_p + M` in `IsAccelTensorSeq`. -/
theorem Lp_add_M_pos (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    0 < L_p + M := add_pos hT.Lp_pos hT.M_pos
/-- Nonnegativity `0 ≤ σ_hat` of the subproblem relative-error tolerance in `IsAccelTensorSeq`. -/
theorem sigma_hat_nonneg
    (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    0 ≤ σ_hat := hT.2.2.2.2.1
/-- Strict positivity `0 < σ_l` of the lower search-bracket parameter in `IsAccelTensorSeq`. -/
theorem sigma_l_pos (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    0 < σ_l := hT.2.2.2.2.2.1
/-- Strict ordering `σ_l < σ_u` of the search-bracket parameters in `IsAccelTensorSeq`. -/
theorem sigma_l_lt_sigma_u
    (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    σ_l < σ_u := hT.2.2.2.2.2.2.1
/-- Upper bound `σ_u < 1` on the upper search-bracket parameter in `IsAccelTensorSeq`. -/
theorem sigma_u_lt_one
    (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    σ_u < 1 := hT.2.2.2.2.2.2.2.1
/-- Combined relative-error bound `σ_u + σ_hat < 1` in `IsAccelTensorSeq`. -/
theorem sigma_lt_one (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    σ_u + σ_hat < 1 := hT.2.2.2.2.2.2.2.2.1
/-- Membership `σ_u + σ_hat ∈ [0, 1)` in `IsAccelTensorSeq`. -/
theorem sigma_mem_Ico (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    σ_u + σ_hat ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨by linarith [hT.sigma_l_pos, hT.sigma_l_lt_sigma_u, hT.sigma_hat_nonneg], hT.sigma_lt_one⟩
/-- Line-search bracket separation `σ_l * (1 + σ_hat) ^ (p - 1) < σ_u * (1 - σ_hat) ^ (p - 1)` in
`IsAccelTensorSeq`. -/
theorem sigma_bracket_lt
    (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    σ_l * (1 + σ_hat) ^ (p - 1) < σ_u * (1 - σ_hat) ^ (p - 1) := hT.2.2.2.2.2.2.2.2.2.1
/-- Initial cumulative weight `A 0 = 0` in `IsAccelTensorSeq`. -/
theorem A_zero (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    A 0 = 0 := hT.2.2.2.2.2.2.2.2.2.2.1
/-- Step-weight recurrence `a (k + 1) = strongAHPEStepA μ (A k) (lam (k + 1))` at step `k`. -/
theorem a_succ_eq (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A)
    (k : ℕ) :
    a (k + 1) = strongAHPEStepA μ (A k) (lam (k + 1)) := (hT.2.2.2.2.2.2.2.2.2.2.2 k).1
/-- Cumulative weight recurrence `A (k + 1) = A k + a (k + 1)` at step `k`. -/
theorem A_succ_eq (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A)
    (k : ℕ) :
    A (k + 1) = A k + a (k + 1) := (hT.2.2.2.2.2.2.2.2.2.2.2 k).2.1
/-- Relative-error approximate tensor subproblem solution at iteration `k`. -/
theorem approxTensorSol (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A)
    (k : ℕ) :
    IsApproxTensorSol f g Ω p μ M σ_hat
      (strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)) (lam (k + 1))
      (y (k + 1)) (u (k + 1)) (ε (k + 1)) :=
  (hT.2.2.2.2.2.2.2.2.2.2.2 k).2.2.1
/-- Strict positivity `0 < lam (k + 1)` of the proximal step size at iteration `k`. -/
theorem lam_succ_pos (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A)
    (k : ℕ) :
    0 < lam (k + 1) := (hT.approxTensorSol k).lam_pos
/-- Nonnegativity `0 ≤ ε (k + 1)` of the approximate subdifferential tolerance at step `k`. -/
theorem eps_succ_nonneg (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A)
    (k : ℕ) :
    0 ≤ ε (k + 1) := (hT.approxTensorSol k).eps_nonneg
/-- Lower search-bracket (large-step) inequality at iteration `k`. -/
theorem step_lower_le (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A)
    (k : ℕ) :
    (p.factorial : ℝ) * σ_l / (L_p + M) ≤
      lam (k + 1) *
        ‖y (k + 1) - strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ (p - 1) :=
  (hT.2.2.2.2.2.2.2.2.2.2.2 k).2.2.2.1
/-- Upper search-bracket inequality at iteration `k`. -/
theorem step_upper_le (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A)
    (k : ℕ) :
    lam (k + 1) *
        ‖y (k + 1) - strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ (p - 1) ≤
      (p.factorial : ℝ) * σ_u * Real.sqrt (1 + lam (k + 1) * μ) / (L_p + M) :=
  (hT.2.2.2.2.2.2.2.2.2.2.2 k).2.2.2.2.1
/-- Composite dual-residual update `v (k + 1) = u (k + 1) + ∇g(y (k + 1))` at iteration `k`. -/
theorem v_succ_eq (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A)
    (k : ℕ) :
    v (k + 1) = u (k + 1) + gradient (fun w ↦ (g w).toReal) (y (k + 1)) :=
  (hT.2.2.2.2.2.2.2.2.2.2.2 k).2.2.2.2.2.1
/-- Primal anchor recurrence `x (k + 1) = strongAHPENextX ...` at iteration `k`. -/
theorem x_succ_eq (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A)
    (k : ℕ) :
    x (k + 1) = strongAHPENextX μ (A k) (A (k + 1)) (a (k + 1)) (x k) (y (k + 1)) (v (k + 1)) :=
  (hT.2.2.2.2.2.2.2.2.2.2.2 k).2.2.2.2.2.2
/-- Strict positivity `0 < tensorTheta p σ_l L_p M` along `IsAccelTensorSeq`. -/
theorem theta_pos (hT : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A) :
    0 < tensorTheta p σ_l L_p M :=
  tensorTheta_pos p hT.sigma_l_pos hT.Lp_add_M_pos

end IsAccelTensorSeq

end Definitions

/-! ### Embedding into large-step strongly convex A-HPE and superlinear convergence -/

section EmbeddingAndConvergence

private lemma p_two_cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
private lemma p_two_exp_23 : 2 * (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) + 1) = 2 / 3 := by norm_num
private lemma p_two_exp_13 : (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) + 1) = 1 / 3 := by norm_num
private lemma p_two_exp_103 : 2 * (3 * ((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) + 1) = 10 / 3 := by
  norm_num
private lemma p_two_exp_83 : 4 * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) = 8 / 3 := by norm_num

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every accelerated inexact $p$-th order tensor trajectory `IsAccelTensorSeq` for a composite
strongly convex problem satisfying the localized $C^p$ and $L_p$-Lipschitz $p$-th derivative
assumptions on `Ω` is a large-step strongly convex A-HPE trajectory with relative-error parameter
`σ_u + σ_hat`, exponent `(p : ℝ)`, and large-step constant `tensorTheta p σ_l L_p M`. -/
theorem IsAccelTensorSeq.isLargeStepAHPESeq {f g : H → EReal} {Ω : Set H} {p : ℕ}
    {μ L_p M σ_hat σ_l σ_u : ℝ} {x y u v : ℕ → H} {lam ε a A : ℕ → ℝ}
    (hseq : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A)
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {q : H × ℝ | f q.1 ≤ ↑q.2})
    (hg_sc : IsStronglyConvexEReal μ g)
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_dom : {w : H | (TauCeti.subdifferential (innerₗ H) f w).Nonempty} ⊆ Ω)
    (hg_fin : ∀ w ∈ Ω, ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤)
    (hg_cd : ∀ w ∈ Ω, ContDiffAt ℝ p (fun w' ↦ (g w').toReal) w)
    (hg_lip : ∀ x' ∈ Ω, ∀ y' ∈ Ω,
      ‖iteratedFDeriv ℝ p (fun w' ↦ (g w').toReal) x' -
        iteratedFDeriv ℝ p (fun w' ↦ (g w').toReal) y'‖ ≤ L_p * ‖x' - y'‖) :
    IsLargeStepAHPESeq f g μ (σ_u + σ_hat) (p : ℝ) (tensorTheta p σ_l L_p M) x y v lam ε a A := by
  have hp1 : 1 ≤ p := hseq.one_le_p
  have hp2_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hseq.two_le_p
  have hσ_Ico := hseq.sigma_mem_Ico
  rw [isLargeStepAHPESeq_def]
  refine ⟨?_, hσ_Ico.2, hp2_real, hseq.theta_pos, fun k ↦ ?_⟩
  · rw [isStrongAHPESeq_def]
    refine ⟨hseq.mu_pos, ⟨hσ_Ico.1, hσ_Ico.2.le⟩, hseq.A_zero, fun k ↦ ?_⟩
    set xTil : H := strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)
    have hsol := hseq.approxTensorSol k
    have hv_red := hsol.v_mem_and_rel_err hf_prop hf_lsc hf_conv hg_sc.ne_bot
      hg_sc.convex_epigraph hΩ_closed hΩ_conv hΩ_dom hp1 hseq.mu_pos.le hseq.Lp_pos.le
      hseq.M_pos.le hg_fin hg_cd hg_lip
    dsimp only at hv_red
    rw [← hseq.v_succ_eq k] at hv_red
    refine ⟨hseq.lam_succ_pos k, hseq.eps_succ_nonneg k, hseq.a_succ_eq k, hseq.A_succ_eq k,
      hv_red.2.1, ?_, hseq.x_succ_eq k⟩
    set s : ℝ := Real.sqrt (1 + lam (k + 1) * μ)
    set σ_k : ℝ := lam (k + 1) * (L_p + M) * ‖y (k + 1) - xTil‖ ^ (p - 1) /
      ((p.factorial : ℝ) * s) + σ_hat
    have hden_pos : 0 < 1 + lam (k + 1) * μ := by
      linarith [mul_pos (hseq.lam_succ_pos k) hseq.mu_pos]
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hden_pos
    have hfac_pos : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    have hLM_pos : 0 < L_p + M := hseq.Lp_add_M_pos
    have hσk_nn : 0 ≤ σ_k := by
      dsimp only [σ_k]
      have hlam_nn := (hseq.lam_succ_pos k).le
      have hLM_nn := hLM_pos.le
      have hhat_nn := hseq.sigma_hat_nonneg
      positivity
    have hfrac_le : lam (k + 1) * (L_p + M) * ‖y (k + 1) - xTil‖ ^ (p - 1) /
        ((p.factorial : ℝ) * s) ≤ σ_u := by
      rw [div_le_iff₀ (mul_pos hfac_pos hs_pos)]
      have hup := hseq.step_upper_le k
      have hmul := (le_div_iff₀ hLM_pos).mp hup
      change lam (k + 1) * (L_p + M) * ‖y (k + 1) - xTil‖ ^ (p - 1) ≤
        σ_u * ((p.factorial : ℝ) * s)
      dsimp only [s] at hmul ⊢
      linarith
    have hσk_le : σ_k ≤ σ_u + σ_hat := add_le_add hfrac_le le_rfl
    exact hv_red.2.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hσk_nn hσk_le 2) (sq_nonneg _))
  · rw [tensorTheta_def]
    have hpow_eq :
        ‖y (k + 1) - strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^
            ((p : ℝ) - 1) =
          ‖y (k + 1) - strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^
            (p - 1) := by
      rw [show (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hp1, Nat.cast_one],
        Real.rpow_natCast]
    rw [hpow_eq]
    exact hseq.step_lower_le k

section MainConvergence

variable {f g : H → EReal} {Ω : Set H} {p : ℕ} {μ L_p M σ_hat σ_l σ_u : ℝ}
  {x y u v : ℕ → H} {lam ε a A : ℕ → ℝ}
  (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
  (hf_conv : Convex ℝ {q : H × ℝ | f q.1 ≤ ↑q.2})
  (hg_lsc : LowerSemicontinuous g) (hg_sc : IsStronglyConvexEReal μ g)
  (hdom : ∃ x₀ : H, f x₀ + g x₀ ≠ ⊤)
  (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
  (hΩ_dom : {w : H | (TauCeti.subdifferential (innerₗ H) f w).Nonempty} ⊆ Ω)
  (hg_fin : ∀ w ∈ Ω, ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤)
  (hg_cd : ∀ w ∈ Ω, ContDiffAt ℝ p (fun w' ↦ (g w').toReal) w)
  (hg_lip : ∀ x' ∈ Ω, ∀ y' ∈ Ω,
    ‖iteratedFDeriv ℝ p (fun w' ↦ (g w').toReal) x' -
      iteratedFDeriv ℝ p (fun w' ↦ (g w').toReal) y'‖ ≤ L_p * ‖x' - y'‖)
  (hseq : IsAccelTensorSeq f g Ω p μ L_p M σ_hat σ_l σ_u x y u v lam ε a A)

include hf_prop hf_lsc hf_conv hg_lsc hg_sc hdom hΩ_closed hΩ_conv hΩ_dom hg_fin hg_cd hg_lip hseq

/-- Uniform positive lower bound on every step size `lam k` (`k ≥ 1`) along an accelerated inexact
high-order tensor trajectory, in division form. -/
theorem accelTensor_lam_ge_div {k : ℕ} (hk : 1 ≤ k) :
    largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
        ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1)) ≤ lam k :=
  largeStepAHPE_lam_ge_div hf_prop.ne_bot hf_lsc hf_conv hg_lsc hg_sc hdom
    (hseq.isLargeStepAHPESeq hf_prop hf_lsc hf_conv hg_sc hΩ_closed hΩ_conv hΩ_dom hg_fin hg_cd
      hg_lip) hk

/-- Uniform positive lower bound on every step size `lam k` (`k ≥ 1`) along an accelerated inexact
high-order tensor trajectory, in negative-power form. -/
theorem accelTensor_lam_ge {k : ℕ} (hk : 1 ≤ k) :
    largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) *
        ‖compositeMinimizer f g - x 0‖ ^ (-(2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) ≤ lam k :=
  largeStepAHPE_lam_ge hf_prop.ne_bot hf_lsc hf_conv hg_lsc hg_sc hdom
    (hseq.isLargeStepAHPESeq hf_prop hf_lsc hf_conv hg_sc hΩ_closed hΩ_conv hΩ_dom hg_fin hg_cd
      hg_lip) hk

/-- Superlinear lower bound on the cumulative weight sequence `A (k + 1)` along an accelerated
inexact high-order tensor trajectory for every `k : ℕ`. -/
theorem accelTensor_A_succ_ge (k : ℕ) :
    lam 1 * (1 + (2 * μ * largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
        ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
        (k : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ k ≤ A (k + 1) :=
  largeStepAHPE_A_succ_ge hf_prop.ne_bot hf_lsc hf_conv hg_lsc hg_sc hdom
    (hseq.isLargeStepAHPESeq hf_prop hf_lsc hf_conv hg_sc hΩ_closed hΩ_conv hΩ_dom hg_fin hg_cd
      hg_lip) k

/-- Non-asymptotic superlinear convergence bounds for objective gap and squared iterate distances
along an accelerated inexact $p$-th order tensor trajectory for all `k : ℕ`. -/
theorem accelTensor_convergence_a (k : ℕ) :
    (f (y (k + 1)) + g (y (k + 1))).toReal -
        (f (compositeMinimizer f g) + g (compositeMinimizer f g)).toReal ≤
      ‖compositeMinimizer f g - x 0‖ ^ 2 /
        (2 * lam 1 *
          (1 + (2 * μ *
              largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
              ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
            (k : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ k) ∧
    max (‖compositeMinimizer f g - x (k + 1)‖ ^ 2)
        (‖compositeMinimizer f g - y (k + 1)‖ ^ 2) ≤
      ‖compositeMinimizer f g - x 0‖ ^ 2 /
        (μ * lam 1 *
          (1 + (2 * μ *
              largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
              ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
            (k : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ k) :=
  largeStepAHPE_convergence_a hf_prop.ne_bot hf_lsc hf_conv hg_lsc hg_sc hdom
    (hseq.isLargeStepAHPESeq hf_prop hf_lsc hf_conv hg_sc hΩ_closed hΩ_conv hΩ_dom hg_fin hg_cd
      hg_lip) k

/-- Non-asymptotic superlinear convergence bounds for approximate composite stationarity residuals
along an accelerated inexact $p$-th order tensor trajectory for all `k ≥ 1`. -/
theorem accelTensor_convergence_b {k : ℕ} (hk : 1 ≤ k) :
    v (k + 1) ∈ TauCeti.epsSubdifferential (innerₗ H) f (ε (k + 1)) (y (k + 1)) +
        TauCeti.subdifferential (innerₗ H) g (y (k + 1)) ∧
      ‖v (k + 1)‖ ^ 2 ≤
        (1 + (σ_u + σ_hat) * Real.sqrt (1 + μ *
          largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) *
          ‖compositeMinimizer f g - x 0‖ ^ (-(2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))))) ^ 2 *
          ((6 * ‖compositeMinimizer f g - x 0‖ ^ (2 * (3 * (p : ℝ) - 1) / ((p : ℝ) + 1))) /
            (μ * largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) ^ 2 *
              lam 1 *
              (1 + (2 * μ *
                  largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
                  ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
                ((k - 1 : ℕ) : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ (k - 1))) ∧
      ε (k + 1) ≤
        (3 * (σ_u + σ_hat) ^ 2 *
            ‖compositeMinimizer f g - x 0‖ ^ (4 * (p : ℝ) / ((p : ℝ) + 1))) /
          (μ * largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) * lam 1 *
            (1 + (2 * μ *
                largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
                ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
              ((k - 1 : ℕ) : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ (k - 1)) :=
  largeStepAHPE_convergence_b hf_prop.ne_bot hf_lsc hf_conv hg_lsc hg_sc hdom
    (hseq.isLargeStepAHPESeq hf_prop hf_lsc hf_conv hg_sc hΩ_closed hΩ_conv hΩ_dom hg_fin hg_cd
      hg_lip) hk

/-- Unconditional superlinear `IsBigO` rates for objective gap, squared iterate distances, and
their explicit non-asymptotic bounds along an accelerated inexact $p$-th order tensor
trajectory. -/
theorem accelTensor_isBigO_scaled_a :
    Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ (f (y (k + 1)) + g (y (k + 1))).toReal -
          (f (compositeMinimizer f g) + g (compositeMinimizer f g)).toReal)
        (fun k : ℕ ↦ 1 / ((2 * μ *
            largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
            ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
          (k : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ k) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ max (‖compositeMinimizer f g - x (k + 1)‖ ^ 2)
          (‖compositeMinimizer f g - y (k + 1)‖ ^ 2))
        (fun k : ℕ ↦ 1 / ((2 * μ *
            largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
            ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
          (k : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ k) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ ‖compositeMinimizer f g - x 0‖ ^ 2 /
          (2 * lam 1 * (1 + (2 * μ *
              largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
              ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
            (k : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ k))
        (fun k : ℕ ↦ 1 / ((2 * μ *
            largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
            ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
          (k : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ k) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ ‖compositeMinimizer f g - x 0‖ ^ 2 /
          (μ * lam 1 * (1 + (2 * μ *
              largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
              ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
            (k : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ k))
        (fun k : ℕ ↦ 1 / ((2 * μ *
            largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
            ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
          (k : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ k) :=
  largeStepAHPE_isBigO_scaled_a hf_prop.ne_bot hf_lsc hf_conv hg_lsc hg_sc hdom
    (hseq.isLargeStepAHPESeq hf_prop hf_lsc hf_conv hg_sc hΩ_closed hΩ_conv hΩ_dom hg_fin hg_cd
      hg_lip)

/-- Unconditional superlinear `IsBigO` rates for squared dual residual `‖v (k + 1)‖ ^ 2`,
approximate subdifferential tolerance `ε (k + 1)`, and their explicit non-asymptotic bounds along
an accelerated inexact $p$-th order tensor trajectory. -/
theorem accelTensor_isBigO_scaled_b :
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ ↦ ‖v (k + 1)‖ ^ 2)
        (fun k : ℕ ↦ 1 / ((2 * μ *
            largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
            ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
          ((k - 1 : ℕ) : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ (k - 1)) ∧
      Asymptotics.IsBigO Filter.atTop (fun k : ℕ ↦ ε (k + 1))
        (fun k : ℕ ↦ 1 / ((2 * μ *
            largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
            ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
          ((k - 1 : ℕ) : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ (k - 1)) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ (1 + (σ_u + σ_hat) * Real.sqrt (1 + μ *
          largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) *
          ‖compositeMinimizer f g - x 0‖ ^ (-(2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))))) ^ 2 *
          ((6 * ‖compositeMinimizer f g - x 0‖ ^ (2 * (3 * (p : ℝ) - 1) / ((p : ℝ) + 1))) /
            (μ * largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) ^ 2 *
              lam 1 *
              (1 + (2 * μ *
                  largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
                  ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
                ((k - 1 : ℕ) : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ (k - 1))))
        (fun k : ℕ ↦ 1 / ((2 * μ *
            largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
            ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
          ((k - 1 : ℕ) : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ (k - 1)) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ (3 * (σ_u + σ_hat) ^ 2 *
            ‖compositeMinimizer f g - x 0‖ ^ (4 * (p : ℝ) / ((p : ℝ) + 1))) /
          (μ * largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) * lam 1 *
            (1 + (2 * μ *
                largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
                ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
              ((k - 1 : ℕ) : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ (k - 1)))
        (fun k : ℕ ↦ 1 / ((2 * μ *
            largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
            ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
          ((k - 1 : ℕ) : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ (k - 1)) :=
  largeStepAHPE_isBigO_scaled_b hf_prop.ne_bot hf_lsc hf_conv hg_lsc hg_sc hdom
    (hseq.isLargeStepAHPESeq hf_prop hf_lsc hf_conv hg_sc hΩ_closed hΩ_conv hΩ_dom hg_fin hg_cd
      hg_lip)

/-- Under the prefactor condition
`‖compositeMinimizer f g - x 0‖ ^ (2 * (p - 1) / (p + 1)) ≤ 2 * μ * C`, an accelerated inexact
$p$-th order tensor trajectory satisfies the literal `O(1 / k ^ (k * (p - 1) / (p + 1)))` (and
shifted `k - 1`) asymptotic rates. -/
theorem accelTensor_isBigO_literal_of_le
    (hα_ge : ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1)) ≤
      2 * μ * largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ)) :
    (Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ (f (y (k + 1)) + g (y (k + 1))).toReal -
          (f (compositeMinimizer f g) + g (compositeMinimizer f g)).toReal)
        (fun k : ℕ ↦ 1 / (k : ℝ) ^ ((k : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) + 1)))) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ max (‖compositeMinimizer f g - x (k + 1)‖ ^ 2)
          (‖compositeMinimizer f g - y (k + 1)‖ ^ 2))
        (fun k : ℕ ↦ 1 / (k : ℝ) ^ ((k : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) + 1)))) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ ‖compositeMinimizer f g - x 0‖ ^ 2 /
          (2 * lam 1 * (1 + (2 * μ *
              largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
              ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
            (k : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ k))
        (fun k : ℕ ↦ 1 / (k : ℝ) ^ ((k : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) + 1)))) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ ‖compositeMinimizer f g - x 0‖ ^ 2 /
          (μ * lam 1 * (1 + (2 * μ *
              largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
              ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
            (k : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ k))
        (fun k : ℕ ↦ 1 / (k : ℝ) ^ ((k : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) + 1))))) ∧
    (Asymptotics.IsBigO Filter.atTop (fun k : ℕ ↦ ‖v (k + 1)‖ ^ 2)
        (fun k : ℕ ↦ 1 / ((k - 1 : ℕ) : ℝ) ^ (((k - 1 : ℕ) : ℝ) *
          (((p : ℝ) - 1) / ((p : ℝ) + 1)))) ∧
      Asymptotics.IsBigO Filter.atTop (fun k : ℕ ↦ ε (k + 1))
        (fun k : ℕ ↦ 1 / ((k - 1 : ℕ) : ℝ) ^ (((k - 1 : ℕ) : ℝ) *
          (((p : ℝ) - 1) / ((p : ℝ) + 1)))) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ (1 + (σ_u + σ_hat) * Real.sqrt (1 + μ *
          largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) *
          ‖compositeMinimizer f g - x 0‖ ^ (-(2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))))) ^ 2 *
          ((6 * ‖compositeMinimizer f g - x 0‖ ^ (2 * (3 * (p : ℝ) - 1) / ((p : ℝ) + 1))) /
            (μ * largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) ^ 2 *
              lam 1 *
              (1 + (2 * μ *
                  largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
                  ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
                ((k - 1 : ℕ) : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ (k - 1))))
        (fun k : ℕ ↦ 1 / ((k - 1 : ℕ) : ℝ) ^ (((k - 1 : ℕ) : ℝ) *
          (((p : ℝ) - 1) / ((p : ℝ) + 1)))) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ (3 * (σ_u + σ_hat) ^ 2 *
            ‖compositeMinimizer f g - x 0‖ ^ (4 * (p : ℝ) / ((p : ℝ) + 1))) /
          (μ * largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) * lam 1 *
            (1 + (2 * μ *
                largeStepConstC (lam 1) (tensorTheta p σ_l L_p M) (σ_u + σ_hat) (p : ℝ) /
                ‖compositeMinimizer f g - x 0‖ ^ (2 * ((p : ℝ) - 1) / ((p : ℝ) + 1))) *
              ((k - 1 : ℕ) : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) ^ (k - 1)))
        (fun k : ℕ ↦ 1 / ((k - 1 : ℕ) : ℝ) ^ (((k - 1 : ℕ) : ℝ) *
          (((p : ℝ) - 1) / ((p : ℝ) + 1))))) :=
  largeStepAHPE_isBigO_literal_of_le hf_prop.ne_bot hf_lsc hf_conv hg_lsc hg_sc hdom
    (hseq.isLargeStepAHPESeq hf_prop hf_lsc hf_conv hg_sc hΩ_closed hΩ_conv hΩ_dom hg_fin hg_cd
      hg_lip) hα_ge

end MainConvergence

/-! ### Accelerated inexact proximal-Newton (`p = 2`) specialization -/

section ProximalNewton

variable {f g : H → EReal} {Ω : Set H} {μ L_2 M σ_hat σ_l σ_u : ℝ}
  {x y u v : ℕ → H} {lam ε a A : ℕ → ℝ}
  (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
  (hf_conv : Convex ℝ {q : H × ℝ | f q.1 ≤ ↑q.2})
  (hg_lsc : LowerSemicontinuous g) (hg_sc : IsStronglyConvexEReal μ g)
  (hdom : ∃ x₀ : H, f x₀ + g x₀ ≠ ⊤)
  (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
  (hΩ_dom : {w : H | (TauCeti.subdifferential (innerₗ H) f w).Nonempty} ⊆ Ω)
  (hg_fin : ∀ w ∈ Ω, ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤)
  (hg_cd : ∀ w ∈ Ω, ContDiffAt ℝ 2 (fun w' ↦ (g w').toReal) w)
  (hg_lip : ∀ x' ∈ Ω, ∀ y' ∈ Ω,
    ‖iteratedFDeriv ℝ 2 (fun w' ↦ (g w').toReal) x' -
      iteratedFDeriv ℝ 2 (fun w' ↦ (g w').toReal) y'‖ ≤ L_2 * ‖x' - y'‖)
  (hseq : IsAccelTensorSeq f g Ω 2 μ L_2 M σ_hat σ_l σ_u x y u v lam ε a A)

include hf_prop hf_lsc hf_conv hg_lsc hg_sc hdom hΩ_closed hΩ_conv hΩ_dom hg_fin hg_cd hg_lip hseq

/-- Non-asymptotic superlinear convergence bounds for objective gap and squared iterate distances
in the `p = 2` accelerated inexact proximal-Newton specialization (`k ^ (1 / 3)` inner factor). -/
theorem proximalNewton_convergence_a (k : ℕ) :
    (f (y (k + 1)) + g (y (k + 1))).toReal -
        (f (compositeMinimizer f g) + g (compositeMinimizer f g)).toReal ≤
      ‖compositeMinimizer f g - x 0‖ ^ 2 /
        (2 * lam 1 *
          (1 + (2 * μ * largeStepConstC (lam 1) (tensorTheta 2 σ_l L_2 M) (σ_u + σ_hat) 2 /
              ‖compositeMinimizer f g - x 0‖ ^ (2 / 3 : ℝ)) * (k : ℝ) ^ (1 / 3 : ℝ)) ^ k) ∧
    max (‖compositeMinimizer f g - x (k + 1)‖ ^ 2)
        (‖compositeMinimizer f g - y (k + 1)‖ ^ 2) ≤
      ‖compositeMinimizer f g - x 0‖ ^ 2 /
        (μ * lam 1 *
          (1 + (2 * μ * largeStepConstC (lam 1) (tensorTheta 2 σ_l L_2 M) (σ_u + σ_hat) 2 /
              ‖compositeMinimizer f g - x 0‖ ^ (2 / 3 : ℝ)) * (k : ℝ) ^ (1 / 3 : ℝ)) ^ k) := by
  have h := accelTensor_convergence_a hf_prop hf_lsc hf_conv hg_lsc hg_sc hdom hΩ_closed hΩ_conv
    hΩ_dom hg_fin hg_cd hg_lip hseq k
  simp_rw [p_two_exp_23, p_two_exp_13, p_two_cast] at h
  exact h

/-- Non-asymptotic superlinear convergence bounds for approximate composite stationarity residuals
in the `p = 2` accelerated inexact proximal-Newton specialization for all `k ≥ 1`. -/
theorem proximalNewton_convergence_b {k : ℕ} (hk : 1 ≤ k) :
    v (k + 1) ∈ TauCeti.epsSubdifferential (innerₗ H) f (ε (k + 1)) (y (k + 1)) +
        TauCeti.subdifferential (innerₗ H) g (y (k + 1)) ∧
      ‖v (k + 1)‖ ^ 2 ≤
        (1 + (σ_u + σ_hat) * Real.sqrt (1 + μ *
          largeStepConstC (lam 1) (tensorTheta 2 σ_l L_2 M) (σ_u + σ_hat) 2 *
          ‖compositeMinimizer f g - x 0‖ ^ (-(2 / 3 : ℝ)))) ^ 2 *
          ((6 * ‖compositeMinimizer f g - x 0‖ ^ (10 / 3 : ℝ)) /
            (μ * largeStepConstC (lam 1) (tensorTheta 2 σ_l L_2 M) (σ_u + σ_hat) 2 ^ 2 * lam 1 *
              (1 + (2 * μ * largeStepConstC (lam 1) (tensorTheta 2 σ_l L_2 M) (σ_u + σ_hat) 2 /
                  ‖compositeMinimizer f g - x 0‖ ^ (2 / 3 : ℝ)) *
                ((k - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ (k - 1))) ∧
      ε (k + 1) ≤
        (3 * (σ_u + σ_hat) ^ 2 * ‖compositeMinimizer f g - x 0‖ ^ (8 / 3 : ℝ)) /
          (μ * largeStepConstC (lam 1) (tensorTheta 2 σ_l L_2 M) (σ_u + σ_hat) 2 * lam 1 *
            (1 + (2 * μ * largeStepConstC (lam 1) (tensorTheta 2 σ_l L_2 M) (σ_u + σ_hat) 2 /
                ‖compositeMinimizer f g - x 0‖ ^ (2 / 3 : ℝ)) *
              ((k - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ (k - 1)) := by
  have h := accelTensor_convergence_b hf_prop hf_lsc hf_conv hg_lsc hg_sc hdom hΩ_closed hΩ_conv
    hΩ_dom hg_fin hg_cd hg_lip hseq hk
  simp_rw [p_two_exp_23, p_two_exp_103, p_two_exp_83, p_two_exp_13, p_two_cast] at h
  exact h

/-- Unconditional superlinear `IsBigO` bounds for objective gap and squared iterate distances in
the `p = 2` accelerated inexact proximal-Newton specialization. -/
theorem proximalNewton_isBigO_scaled_a :
    Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ (f (y (k + 1)) + g (y (k + 1))).toReal -
          (f (compositeMinimizer f g) + g (compositeMinimizer f g)).toReal)
        (fun k : ℕ ↦ 1 / ((2 * μ *
            largeStepConstC (lam 1) (tensorTheta 2 σ_l L_2 M) (σ_u + σ_hat) 2 /
            ‖compositeMinimizer f g - x 0‖ ^ (2 / 3 : ℝ)) * (k : ℝ) ^ (1 / 3 : ℝ)) ^ k) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ max (‖compositeMinimizer f g - x (k + 1)‖ ^ 2)
          (‖compositeMinimizer f g - y (k + 1)‖ ^ 2))
        (fun k : ℕ ↦ 1 / ((2 * μ *
            largeStepConstC (lam 1) (tensorTheta 2 σ_l L_2 M) (σ_u + σ_hat) 2 /
            ‖compositeMinimizer f g - x 0‖ ^ (2 / 3 : ℝ)) * (k : ℝ) ^ (1 / 3 : ℝ)) ^ k) := by
  have h := accelTensor_isBigO_scaled_a hf_prop hf_lsc hf_conv hg_lsc hg_sc hdom hΩ_closed hΩ_conv
    hΩ_dom hg_fin hg_cd hg_lip hseq
  simp_rw [p_two_exp_23, p_two_exp_13, p_two_cast] at h
  exact ⟨h.1, h.2.1⟩

/-- Unconditional superlinear `IsBigO` bounds for squared dual residual and approximate
subdifferential tolerance in the `p = 2` accelerated inexact proximal-Newton specialization. -/
theorem proximalNewton_isBigO_scaled_b :
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ ↦ ‖v (k + 1)‖ ^ 2)
        (fun k : ℕ ↦ 1 / ((2 * μ *
            largeStepConstC (lam 1) (tensorTheta 2 σ_l L_2 M) (σ_u + σ_hat) 2 /
            ‖compositeMinimizer f g - x 0‖ ^ (2 / 3 : ℝ)) *
          ((k - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ (k - 1)) ∧
      Asymptotics.IsBigO Filter.atTop (fun k : ℕ ↦ ε (k + 1))
        (fun k : ℕ ↦ 1 / ((2 * μ *
            largeStepConstC (lam 1) (tensorTheta 2 σ_l L_2 M) (σ_u + σ_hat) 2 /
            ‖compositeMinimizer f g - x 0‖ ^ (2 / 3 : ℝ)) *
          ((k - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ (k - 1)) := by
  have h := accelTensor_isBigO_scaled_b hf_prop hf_lsc hf_conv hg_lsc hg_sc hdom hΩ_closed hΩ_conv
    hΩ_dom hg_fin hg_cd hg_lip hseq
  simp_rw [p_two_exp_23, p_two_exp_103, p_two_exp_83, p_two_exp_13, p_two_cast] at h
  exact ⟨h.1, h.2.1⟩

/-- Literal `O(1 / k ^ (k / 3))` (and shifted `k - 1`) asymptotic rates for the `p = 2`
accelerated inexact proximal-Newton specialization when
`‖compositeMinimizer f g - x 0‖ ^ (2 / 3) ≤ 2 * μ * C`. -/
theorem proximalNewton_isBigO_literal_of_le
    (hα_ge : ‖compositeMinimizer f g - x 0‖ ^ (2 / 3 : ℝ) ≤
      2 * μ * largeStepConstC (lam 1) (tensorTheta 2 σ_l L_2 M) (σ_u + σ_hat) 2) :
    Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ (f (y (k + 1)) + g (y (k + 1))).toReal -
          (f (compositeMinimizer f g) + g (compositeMinimizer f g)).toReal)
        (fun k : ℕ ↦ 1 / (k : ℝ) ^ ((k : ℝ) / 3)) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ max (‖compositeMinimizer f g - x (k + 1)‖ ^ 2)
          (‖compositeMinimizer f g - y (k + 1)‖ ^ 2))
        (fun k : ℕ ↦ 1 / (k : ℝ) ^ ((k : ℝ) / 3)) ∧
      Asymptotics.IsBigO Filter.atTop (fun k : ℕ ↦ ‖v (k + 1)‖ ^ 2)
        (fun k : ℕ ↦ 1 / ((k - 1 : ℕ) : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 3)) ∧
      Asymptotics.IsBigO Filter.atTop (fun k : ℕ ↦ ε (k + 1))
        (fun k : ℕ ↦ 1 / ((k - 1 : ℕ) : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 3)) := by
  have hα_ge' : ‖compositeMinimizer f g - x 0‖ ^ (2 * (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) + 1)) ≤
      2 * μ * largeStepConstC (lam 1) (tensorTheta 2 σ_l L_2 M) (σ_u + σ_hat) ((2 : ℕ) : ℝ) := by
    rw [p_two_exp_23, p_two_cast]
    exact hα_ge
  have h := accelTensor_isBigO_literal_of_le hf_prop hf_lsc hf_conv hg_lsc hg_sc hdom hΩ_closed
    hΩ_conv hΩ_dom hg_fin hg_cd hg_lip hseq hα_ge'
  simp_rw [p_two_exp_23, p_two_exp_103, p_two_exp_83, p_two_exp_13, p_two_cast, mul_one_div] at h
  exact ⟨h.1.1, h.1.2.1, h.2.1, h.2.2.1⟩

end ProximalNewton

end EmbeddingAndConvergence

/-! ### Counterexample to literal `\eqref{eq:alg_nv}` and non-degenerate trajectories -/

section CounterexampleAndNonVacuity

section QuadraticModelHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma nearestPointProj_univ_eq (x : H) :
    Metric.nearestPointProj (Set.univ : Set H) x = x := by
  have hle := norm_sub_nearestPointProj_le ⟨0, Set.mem_univ 0⟩ isClosed_univ convex_univ x
    (Set.mem_univ x)
  rw [sub_self, norm_zero] at hle
  exact eq_comm.mp (sub_eq_zero.mp (norm_le_zero_iff.mp hle))

private lemma hasGradientAt_half_norm_sq (y : H) :
    HasGradientAt (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) y y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd : HasFDerivAt (fun w : H ↦ ‖w‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (id y)).comp (ContinuousLinearMap.id ℝ H)) y :=
    (hasFDerivAt_id (𝕜 := ℝ) (E := H) y).norm_sq
  have hd2 := hd.const_mul (1 / 2 : ℝ)
  convert hd2 using 1
  ext u
  simp

private lemma gradient_half_norm_sq (y : H) :
    gradient (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) y = y :=
  (hasGradientAt_half_norm_sq y).gradient

omit [CompleteSpace H] in
private lemma contDiff_half_norm_sq (p : ℕ) :
    ContDiff ℝ p (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) := by
  have hq : ContDiff ℝ p (fun w : H ↦ ‖w - (0 : H)‖ ^ 2) :=
    ((contDiff_id (𝕜 := ℝ) (E := H)).sub contDiff_const).norm_sq ℝ
  simpa [sub_zero] using contDiff_const.mul hq

omit [CompleteSpace H] in
private lemma hasLipschitzIteratedDeriv_half_norm_sq {p : ℕ} (hp : 2 ≤ p) :
    HasLipschitzIteratedDeriv (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) p 0 := by
  have hp0 : p ≠ 0 := by omega
  have hzero : HasLipschitzIteratedDeriv (fun _ : H ↦ (0 : ℝ)) p 0 := by
    rw [hasLipschitzIteratedDeriv_iff]
    refine ⟨le_rfl, fun x y h _ ↦ ?_⟩
    rw [iteratedDirectionalDeriv_const_of_ne_zero 0 hp0,
      iteratedDirectionalDeriv_const_of_ne_zero 0 hp0]
    simp
  have hadd := hzero.add_quad hp contDiff_const (1 / 2 : ℝ) (0 : H)
  simpa [zero_add, sub_zero] using hadd

omit [CompleteSpace H] in
private lemma hasLipschitzIteratedFDeriv_half_norm_sq {p : ℕ} (hp : 2 ≤ p) :
    HasLipschitzIteratedFDeriv (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) p 0 :=
  (hasLipschitzIteratedDeriv_half_norm_sq hp).hasLipschitzIteratedFDeriv (contDiff_half_norm_sq p)

omit [CompleteSpace H] in
private lemma highOrderTaylorPoly_half_norm_sq {p : ℕ} (hp : 2 ≤ p) (z y : H) :
    highOrderTaylorPoly (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) p z y = (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  have hp1 : 1 ≤ p := le_trans (by decide : 1 ≤ 2) hp
  have habs := (hasLipschitzIteratedDeriv_half_norm_sq hp).abs_sub_highOrderTaylorPoly_le hp1
    (contDiff_half_norm_sq p) z y
  rw [zero_div, zero_mul, abs_nonpos_iff, sub_eq_zero] at habs
  exact habs.symm

private lemma gradient_tensorModel_half_norm_sq {p : ℕ} (hp : 2 ≤ p) (M : ℝ) (z y : H) :
    gradient
        (tensorModel (fun w : H ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)) p M z) y =
      y + (M / (p.factorial : ℝ) * ‖y - z‖ ^ (p - 1)) • (y - z) := by
  have hp1 : 1 ≤ p := le_trans (by decide : 1 ≤ 2) hp
  have htoReal :
      (fun w : H ↦ (((((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)).toReal)) =
        fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
    funext fun _ ↦ EReal.toReal_coe _
  have hcd : ContDiffAt ℝ p
      (fun w : H ↦ (((((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)).toReal)) z := by
    rw [htoReal]
    exact (contDiff_half_norm_sq p).contDiffAt
  rw [gradient_tensorModel_eq hp1 M hcd y, htoReal]
  have hpoly : highOrderTaylorPoly (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) p z =
      fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
    funext fun w ↦ highOrderTaylorPoly_half_norm_sq hp z w
  rw [hpoly, gradient_half_norm_sq]

omit [CompleteSpace H] in
private lemma mem_zero_add_half_norm_sq_subdifferential_iff (y v : H) :
    v ∈ TauCeti.epsSubdifferential (innerₗ H) (fun _ : H ↦ ((0 : ℝ) : EReal)) 0 y +
        TauCeti.subdifferential (innerₗ H)
          (fun w : H ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)) y ↔ v = y := by
  constructor
  · intro hv
    obtain ⟨r, hr, s, hs, rfl⟩ := Set.mem_add.mp hv
    rw [TauCeti.mem_epsSubdifferential_coe_iff] at hr
    rw [TauCeti.mem_subdifferential_coe_iff] at hs
    have hr0 : r = 0 := by
      have h1 := hr (y + r)
      simp only [innerₗ_apply_apply, add_sub_cancel_left, real_inner_self_eq_norm_sq, zero_add,
        sub_zero] at h1
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg ‖r‖)))
    have hs_eq : s = y := by
      have h2 := hs s
      rw [innerₗ_apply_apply, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_comm s y] at h2
      have hsq : ‖s - y‖ ^ 2 ≤ 0 := by linarith [norm_sub_sq_real s y]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
    rw [hr0, hs_eq, zero_add]
  · intro hvy
    subst hvy
    refine Set.mem_add.mpr ⟨0, ?_, v, ?_, zero_add v⟩
    · rw [TauCeti.mem_epsSubdifferential_coe_iff]
      intro z; simp
    · rw [TauCeti.mem_subdifferential_coe_iff]
      intro z
      rw [innerₗ_apply_apply, inner_sub_left, real_inner_self_eq_norm_sq]
      linarith [norm_sub_sq_real z v, sq_nonneg ‖z - v‖]

omit [CompleteSpace H] in
private lemma convex_epigraph_zero_ereal :
    Convex ℝ {q : H × ℝ | ((0 : ℝ) : EReal) ≤ ↑q.2} := by
  rintro ⟨z₁, α₁⟩ h₁ ⟨z₂, α₂⟩ h₂ r₁ r₂ hr₁ hr₂ _
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at h₁ h₂ ⊢
  positivity

omit [CompleteSpace H] in
private lemma isStronglyConvexEReal_half_norm_sq :
    IsStronglyConvexEReal 1 (fun z : H ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) := by
  rw [isStronglyConvexEReal_iff_convex_epigraph_sub_sq]
  refine ⟨one_pos, fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  convert convex_epigraph_zero_ereal (H := H) using 1
  ext ⟨z, α⟩
  simp only [Set.mem_ofPred_eq, ← EReal.coe_sub, sub_self]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma lsc_half_norm_sq :
    LowerSemicontinuous (fun z : H ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp
    (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous

omit [CompleteSpace H] in
private lemma contDiffAt_toReal_half_norm_sq (p : ℕ) :
    ∀ w ∈ (Set.univ : Set H),
      ContDiffAt ℝ p (fun w' : H ↦ ((((1 / 2 : ℝ) * ‖w'‖ ^ 2 : ℝ) : EReal)).toReal) w := by
  have htoReal : (fun w' : H ↦ ((((1 / 2 : ℝ) * ‖w'‖ ^ 2 : ℝ) : EReal)).toReal) =
      fun w' : H ↦ (1 / 2 : ℝ) * ‖w'‖ ^ 2 := funext fun _ ↦ EReal.toReal_coe _
  intro w _; rw [htoReal]; exact (contDiff_half_norm_sq p).contDiffAt

omit [CompleteSpace H] in
private lemma iteratedFDeriv_lip_toReal_half_norm_sq {p : ℕ} (hp : 2 ≤ p) :
    ∀ x' ∈ (Set.univ : Set H), ∀ y' ∈ (Set.univ : Set H),
      ‖iteratedFDeriv ℝ p (fun w' : H ↦ ((((1 / 2 : ℝ) * ‖w'‖ ^ 2 : ℝ) : EReal)).toReal) x' -
        iteratedFDeriv ℝ p (fun w' : H ↦ ((((1 / 2 : ℝ) * ‖w'‖ ^ 2 : ℝ) : EReal)).toReal) y'‖ ≤
        1 * ‖x' - y'‖ := by
  have htoReal : (fun w' : H ↦ ((((1 / 2 : ℝ) * ‖w'‖ ^ 2 : ℝ) : EReal)).toReal) =
      fun w' : H ↦ (1 / 2 : ℝ) * ‖w'‖ ^ 2 := funext fun _ ↦ EReal.toReal_coe _
  intro x' _ y' _; rw [htoReal]
  linarith [(hasLipschitzIteratedFDeriv_half_norm_sq (H := H) hp).norm_sub_le x' y',
    norm_nonneg (x' - y')]

private lemma compositeMinimizer_zero_half_norm_sq :
    compositeMinimizer (fun _ : H ↦ ((0 : ℝ) : EReal))
      (fun z : H ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) = 0 := by
  symm
  rw [eq_compositeMinimizer_iff (fun _ ↦ EReal.coe_ne_bot 0) lowerSemicontinuous_const
    convex_epigraph_zero_ereal lsc_half_norm_sq isStronglyConvexEReal_half_norm_sq ⟨0, by simp⟩,
    isMinOn_univ_iff]
  intro z
  simp only [Pi.add_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
  positivity

end QuadraticModelHelpers

section ExactTensorStepSolver

private noncomputable def tensorTargetC (p : ℕ) : ℝ :=
  (p.factorial : ℝ) * (1 / 4 : ℝ) / (1 + (p : ℝ))

private noncomputable def tensorKappa (p : ℕ) : ℝ :=
  1 + tensorTargetC p * (p : ℝ) / (p.factorial : ℝ)

private noncomputable def tensorGammaCurve (Ak α β w : ℝ) : ℝ :=
  let aw := strongAHPEStepA 1 Ak w
  ((aw - Ak * w) / (Ak + aw)) * α + ((Ak + Ak * w) / (Ak + aw)) * β

private noncomputable def tensorStepPhi (p : ℕ) (d Ak α β w : ℝ) : ℝ :=
  w * ((w / (tensorKappa p + w)) * tensorGammaCurve Ak α β w * d) ^ (p - 1)

private lemma tensorTargetC_pos (p : ℕ) : 0 < tensorTargetC p := by
  dsimp [tensorTargetC]
  have hfac : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  positivity

private lemma tensorKappa_gt_one {p : ℕ} (hp : 2 ≤ p) : 1 < tensorKappa p := by
  dsimp [tensorKappa]
  have hc : 0 < tensorTargetC p := tensorTargetC_pos p
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two hp)
  have hfac : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  linarith [div_pos (mul_pos hc hp_pos) hfac]

private lemma tensorGammaCurve_bounds {Ak α β w : ℝ} (hAk : 0 ≤ Ak) (hw : 0 < w) :
    min α β ≤ tensorGammaCurve Ak α β w ∧ tensorGammaCurve Ak α β w ≤ max α β := by
  dsimp only [tensorGammaCurve]
  set aw : ℝ := strongAHPEStepA 1 Ak w
  have haw_pos : 0 < aw := strongAHPEStepA_pos zero_le_one hAk hw
  have hden_pos : 0 < Ak + aw := by linarith
  set w₁ : ℝ := (aw - Ak * w) / (Ak + aw)
  set w₂ : ℝ := (Ak + Ak * w) / (Ak + aw)
  have hw₁_nn : 0 ≤ w₁ := by
    have hsub := strongAHPEStepA_sub_mu_mul_pos zero_le_one hAk hw
    rw [one_mul] at hsub
    exact div_nonneg hsub.le hden_pos.le
  have hw₂_nn : 0 ≤ w₂ := div_nonneg (by positivity) hden_pos.le
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]; rw [← add_div, div_eq_one_iff_eq hden_pos.ne']; ring
  constructor
  · calc min α β = (w₁ + w₂) * min α β := by rw [hw_sum, one_mul]
      _ = w₁ * min α β + w₂ * min α β := by ring
      _ ≤ w₁ * α + w₂ * β := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left α β) hw₁_nn)
          (mul_le_mul_of_nonneg_left (min_le_right α β) hw₂_nn)
  · calc w₁ * α + w₂ * β
        ≤ w₁ * max α β + w₂ * max α β := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left α β) hw₁_nn)
          (mul_le_mul_of_nonneg_left (le_max_right α β) hw₂_nn)
      _ = (w₁ + w₂) * max α β := by ring
      _ = max α β := by rw [hw_sum, one_mul]

private lemma continuousOn_tensorStepPhi (p : ℕ) (hp : 2 ≤ p) (d : ℝ) {Ak : ℝ} (hAk : 0 ≤ Ak)
    (α β : ℝ) :
    ContinuousOn (tensorStepPhi p d Ak α β) (Set.Ioi 0) := by
  have hcont_aw : Continuous (strongAHPEStepA 1 Ak) := by
    have heq : strongAHPEStepA 1 Ak = fun w : ℝ ↦
        ((1 + 2 * 1 * Ak) * w +
          Real.sqrt ((1 + 2 * 1 * Ak) ^ 2 * w ^ 2 + 4 * (1 + 1 * Ak) * Ak * w)) / 2 := by
      ext w; exact strongAHPEStepA_def 1 Ak w
    rw [heq]
    fun_prop
  have hcont_gamma : ContinuousOn (tensorGammaCurve Ak α β) (Set.Ioi 0) := by
    intro w hw
    have hw_pos : 0 < w := hw
    have hden_ne : Ak + strongAHPEStepA 1 Ak w ≠ 0 :=
      (by linarith [strongAHPEStepA_pos zero_le_one hAk hw_pos] :
        0 < Ak + strongAHPEStepA 1 Ak w).ne'
    refine ContinuousAt.continuousWithinAt ?_
    exact (((hcont_aw.continuousAt.sub (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_const.add hcont_aw.continuousAt) hden_ne).mul continuousAt_const).add
      (((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_const.add hcont_aw.continuousAt) hden_ne).mul continuousAt_const)
  have hκ_pos : 0 < tensorKappa p := lt_trans zero_lt_one (tensorKappa_gt_one hp)
  intro w hw
  have hw_pos : 0 < w := hw
  have hκw_ne : tensorKappa p + w ≠ 0 := (by linarith : 0 < tensorKappa p + w).ne'
  exact continuousWithinAt_id.mul
    ((((continuousWithinAt_id.div (continuousWithinAt_const.add continuousWithinAt_id)
      hκw_ne).mul (hcont_gamma w hw)).mul continuousWithinAt_const).pow (p - 1))

private lemma exists_exact_tensor_step_lam {p : ℕ} (hp : 2 ≤ p) {d Ak α β : ℝ} (hd : 0 < d)
    (hAk : 0 ≤ Ak) (hα : 0 < α) (hβ : 0 < β) :
    ∃ w : ℝ, 0 < w ∧ tensorStepPhi p d Ak α β w = tensorTargetC p := by
  set c : ℝ := tensorTargetC p
  set κ : ℝ := tensorKappa p
  have hc_pos : 0 < c := tensorTargetC_pos p
  have hκ_gt : 1 < κ := tensorKappa_gt_one hp
  have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ_gt
  set Mγ : ℝ := max α β
  set mγ : ℝ := min α β
  have hMγ_pos : 0 < Mγ := lt_of_lt_of_le hα (le_max_left α β)
  have hmγ_pos : 0 < mγ := lt_min hα hβ
  have hupp_pow_pos : 0 < (Mγ * d) ^ (p - 1) := pow_pos (mul_pos hMγ_pos hd) (p - 1)
  have hlow_pow_pos : 0 < ((1 / 2 : ℝ) * mγ * d) ^ (p - 1) :=
    pow_pos (mul_pos (mul_pos (by norm_num) hmγ_pos) hd) (p - 1)
  set wLow : ℝ := c / (2 * (Mγ * d) ^ (p - 1))
  have hwLow_pos : 0 < wLow := div_pos hc_pos (mul_pos zero_lt_two hupp_pow_pos)
  set wHigh : ℝ := max (max κ wLow) (2 * c / ((1 / 2 : ℝ) * mγ * d) ^ (p - 1))
  have hwLow_le : wLow ≤ wHigh := le_trans (le_max_right κ wLow) (le_max_left _ _)
  have hκ_le : κ ≤ wHigh := le_trans (le_max_left κ wLow) (le_max_left _ _)
  have hratio_ge : 2 * c / ((1 / 2 : ℝ) * mγ * d) ^ (p - 1) ≤ wHigh := le_max_right _ _
  have hwHigh_pos : 0 < wHigh := lt_of_lt_of_le hwLow_pos hwLow_le
  have hIcc_sub : Set.Icc wLow wHigh ⊆ Set.Ioi 0 := fun w hw ↦ lt_of_lt_of_le hwLow_pos hw.1
  have hcont : ContinuousOn (tensorStepPhi p d Ak α β) (Set.Icc wLow wHigh) :=
    (continuousOn_tensorStepPhi p hp d hAk α β).mono hIcc_sub
  have hphi_low : tensorStepPhi p d Ak α β wLow ≤ c := by
    dsimp only [tensorStepPhi]
    have hγ_bds := tensorGammaCurve_bounds (α := α) (β := β) hAk hwLow_pos
    have hγ_pos : 0 < tensorGammaCurve Ak α β wLow := lt_of_lt_of_le hmγ_pos hγ_bds.1
    have hfrac_le : wLow / (κ + wLow) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hbase_le : (wLow / (κ + wLow)) * tensorGammaCurve Ak α β wLow * d ≤ Mγ * d := by
      have h1 : (wLow / (κ + wLow)) * tensorGammaCurve Ak α β wLow ≤ 1 * Mγ :=
        mul_le_mul hfrac_le hγ_bds.2 hγ_pos.le zero_le_one
      rw [one_mul] at h1
      exact mul_le_mul_of_nonneg_right h1 hd.le
    have hbase_nn : 0 ≤ (wLow / (κ + wLow)) * tensorGammaCurve Ak α β wLow * d :=
      mul_nonneg (mul_nonneg (div_nonneg hwLow_pos.le (by linarith)) hγ_pos.le) hd.le
    have hpow_le : ((wLow / (κ + wLow)) * tensorGammaCurve Ak α β wLow * d) ^ (p - 1) ≤
        (Mγ * d) ^ (p - 1) := pow_le_pow_left₀ hbase_nn hbase_le (p - 1)
    calc wLow * ((wLow / (κ + wLow)) * tensorGammaCurve Ak α β wLow * d) ^ (p - 1)
        ≤ wLow * (Mγ * d) ^ (p - 1) := mul_le_mul_of_nonneg_left hpow_le hwLow_pos.le
      _ = c / 2 := by dsimp [wLow]; field_simp [hupp_pow_pos.ne']
      _ ≤ c := by linarith
  have hphi_high : c ≤ tensorStepPhi p d Ak α β wHigh := by
    dsimp only [tensorStepPhi]
    have hγ_bds := tensorGammaCurve_bounds (α := α) (β := β) hAk hwHigh_pos
    have hfrac_ge : (1 / 2 : ℝ) ≤ wHigh / (κ + wHigh) := by
      rw [div_le_div_iff₀ zero_lt_two (by linarith)]; linarith
    have hbase_ge : (1 / 2 : ℝ) * mγ * d ≤
        (wHigh / (κ + wHigh)) * tensorGammaCurve Ak α β wHigh * d := by
      have h1 : (1 / 2 : ℝ) * mγ ≤ (wHigh / (κ + wHigh)) * tensorGammaCurve Ak α β wHigh :=
        mul_le_mul hfrac_ge hγ_bds.1 hmγ_pos.le (div_nonneg hwHigh_pos.le (by linarith))
      exact mul_le_mul_of_nonneg_right h1 hd.le
    have hbase_pos : 0 < (1 / 2 : ℝ) * mγ * d := mul_pos (mul_pos (by norm_num) hmγ_pos) hd
    have hpow_ge : ((1 / 2 : ℝ) * mγ * d) ^ (p - 1) ≤
        ((wHigh / (κ + wHigh)) * tensorGammaCurve Ak α β wHigh * d) ^ (p - 1) :=
      pow_le_pow_left₀ hbase_pos.le hbase_ge (p - 1)
    calc c ≤ 2 * c := by linarith
      _ = (2 * c / ((1 / 2 : ℝ) * mγ * d) ^ (p - 1)) * ((1 / 2 : ℝ) * mγ * d) ^ (p - 1) :=
          (div_mul_cancel₀ (2 * c) hlow_pow_pos.ne').symm
      _ ≤ wHigh * ((wHigh / (κ + wHigh)) * tensorGammaCurve Ak α β wHigh * d) ^ (p - 1) :=
          mul_le_mul hratio_ge hpow_ge hlow_pow_pos.le hwHigh_pos.le
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc hwLow_le hcont ⟨hphi_low, hphi_high⟩
  exact ⟨w, lt_of_lt_of_le hwLow_pos hw_mem.1, hw_eq⟩

private lemma exact_tensor_step_props {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {p : ℕ} (hp : 2 ≤ p) {xTil : H} {γ d w : ℝ}
    (hxTil_norm : ‖xTil‖ = γ * d) (hw_pos : 0 < w)
    (hw_phi : w * ((w / (tensorKappa p + w)) * γ * d) ^ (p - 1) = tensorTargetC p) :
    let f : H → EReal := fun _ ↦ ((0 : ℝ) : EReal)
    let g : H → EReal := fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
    let yNext : H := (tensorKappa p / (tensorKappa p + w)) • xTil
    IsApproxTensorSol f g Set.univ p 1 (p : ℝ) 0 xTil w yNext 0 0 ∧
      (p.factorial : ℝ) * (1 / 4 : ℝ) / (1 + (p : ℝ)) ≤ w * ‖yNext - xTil‖ ^ (p - 1) ∧
      w * ‖yNext - xTil‖ ^ (p - 1) ≤
        (p.factorial : ℝ) * (1 / 2 : ℝ) * Real.sqrt (1 + w * 1) / (1 + (p : ℝ)) := by
  dsimp only
  set κ : ℝ := tensorKappa p
  set c : ℝ := tensorTargetC p
  have hκ_pos : 0 < κ := lt_trans zero_lt_one (tensorKappa_gt_one hp)
  have hκw_pos : 0 < κ + w := by linarith
  set yNext : H := (κ / (κ + w)) • xTil
  have hdiff : yNext - xTil = (-(w / (κ + w))) • xTil := by
    dsimp only [yNext]
    nth_rw 2 [← one_smul ℝ xTil]
    rw [← sub_smul]
    congr 1
    field_simp [hκw_pos.ne']
    ring
  have hnorm_diff : ‖yNext - xTil‖ = (w / (κ + w)) * γ * d := by
    rw [hdiff, norm_smul, hxTil_norm, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg hw_pos.le hκw_pos.le), mul_assoc]
  have hstep_eq : w * ‖yNext - xTil‖ ^ (p - 1) = c := by
    rw [hnorm_diff]
    exact hw_phi
  refine ⟨?_, ?_, ?_⟩
  · rw [isApproxTensorSol_zero_iff zero_le_one]
    refine ⟨hw_pos, rfl, ?_, ?_⟩
    · rw [TauCeti.mem_subdifferential_coe_iff]
      intro z; simp
    · rw [nearestPointProj_univ_eq, zero_add,
        gradient_tensorModel_half_norm_sq hp (p : ℝ) xTil yNext]
      have hsmul_c :
          w • ((p : ℝ) / (p.factorial : ℝ) * ‖yNext - xTil‖ ^ (p - 1)) • (yNext - xTil) =
            (c * (p : ℝ) / (p.factorial : ℝ)) • (yNext - xTil) := by
        rw [smul_smul]
        congr 1
        calc w * ((p : ℝ) / (p.factorial : ℝ) * ‖yNext - xTil‖ ^ (p - 1))
            = (w * ‖yNext - xTil‖ ^ (p - 1)) * (p : ℝ) / (p.factorial : ℝ) := by ring
          _ = c * (p : ℝ) / (p.factorial : ℝ) := by rw [hstep_eq]
      rw [add_sub_assoc, smul_add, hsmul_c]
      dsimp only [yNext]
      rw [hdiff, smul_smul, smul_smul, ← add_smul, ← add_smul]
      have hcoeff :
          w * (κ / (κ + w)) +
              (c * (p : ℝ) / (p.factorial : ℝ)) * -(w / (κ + w)) + -(w / (κ + w)) = 0 := by
        have hκ_def : κ = 1 + c * (p : ℝ) / (p.factorial : ℝ) := rfl
        rw [hκ_def]
        field_simp [hκw_pos.ne']
        ring
      rw [hcoeff, zero_smul]
  · rw [hstep_eq]; exact le_rfl
  · rw [hstep_eq]
    dsimp [c, tensorTargetC]
    have hfac_pos : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    have hden_pos : 0 < 1 + (p : ℝ) := by positivity
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + w * 1) := by
      rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    calc (p.factorial : ℝ) * (1 / 4 : ℝ)
        ≤ (p.factorial : ℝ) * (1 / 2 : ℝ) * 1 := by linarith
      _ ≤ (p.factorial : ℝ) * (1 / 2 : ℝ) * Real.sqrt (1 + w * 1) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)

end ExactTensorStepSolver

/-- Compiling counterexample on `EuclideanSpace ℝ (Fin 2)` showing that with `f = 0`,
`g(z) = (1 / 2) * ‖z‖ ^ 2`, `Ω = Set.univ`, `p = 2`, `μ = 1`, `L_2 = 1`, `M = 2`, `σ_hat = 0`,
`σ_l = 1 / 4`, and `σ_u = 1 / 2`, all composite strongly convex and high-order smoothness
hypotheses hold, yet for every `x₀ ≠ 0` there exist `lam₁ > 0`, `y₁`, `u₁`, and `ε₁ ≥ 0`
satisfying `IsApproxTensorSol` and both search-bracket bounds at `(x₀, lam₁)` for which the
literal vector `u₁ - gradient (tensorModel g 2 M (Metric.nearestPointProj Ω x₀)) y₁ +
gradient (fun w ↦ (g w).toReal) y₁` does not belong to `∂_{ε₁} f(y₁) + ∂g(y₁)`. -/
theorem exists_literal_alg_nv_not_mem_subdifferential :
    let f : EuclideanSpace ℝ (Fin 2) → EReal := fun _ ↦ ((0 : ℝ) : EReal)
    let g : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let p : ℕ := 2
    let μ : ℝ := 1
    let L_2 : ℝ := 1
    let M : ℝ := 2
    let σ_hat : ℝ := 0
    let σ_l : ℝ := 1 / 4
    let σ_u : ℝ := 1 / 2
    TauCeti.IsProper f ∧ LowerSemicontinuous f ∧
      Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | f q.1 ≤ ↑q.2} ∧
      LowerSemicontinuous g ∧ IsStronglyConvexEReal μ g ∧
      (∃ z₀, f z₀ + g z₀ ≠ ⊤) ∧ IsClosed Ω ∧ Convex ℝ Ω ∧
      {w | (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f w).Nonempty} ⊆ Ω ∧
      (∀ w ∈ Ω, ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤) ∧
      (∀ w ∈ Ω, ContDiffAt ℝ p (fun w' ↦ (g w').toReal) w) ∧
      (∀ x' ∈ Ω, ∀ y' ∈ Ω,
        ‖iteratedFDeriv ℝ p (fun w' ↦ (g w').toReal) x' -
          iteratedFDeriv ℝ p (fun w' ↦ (g w').toReal) y'‖ ≤ L_2 * ‖x' - y'‖) ∧
      2 ≤ p ∧ 0 < μ ∧ 0 < L_2 ∧ (p : ℝ) * L_2 ≤ M ∧ 0 ≤ σ_hat ∧ 0 < σ_l ∧ σ_l < σ_u ∧
      σ_u < 1 ∧ σ_u + σ_hat < 1 ∧
      σ_l * (1 + σ_hat) ^ (p - 1) < σ_u * (1 - σ_hat) ^ (p - 1) ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin 2)}, x₀ ≠ 0 →
        ∃ (lam₁ : ℝ) (y₁ u₁ : EuclideanSpace ℝ (Fin 2)) (ε₁ : ℝ),
          IsApproxTensorSol f g Ω p μ M σ_hat x₀ lam₁ y₁ u₁ ε₁ ∧
          (p.factorial : ℝ) * σ_l / (L_2 + M) ≤ lam₁ * ‖y₁ - x₀‖ ^ (p - 1) ∧
          lam₁ * ‖y₁ - x₀‖ ^ (p - 1) ≤
            (p.factorial : ℝ) * σ_u * Real.sqrt (1 + lam₁ * μ) / (L_2 + M) ∧
          u₁ - gradient (tensorModel g p M (Metric.nearestPointProj Ω x₀)) y₁ +
              gradient (fun w ↦ (g w).toReal) y₁ ∉
            TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f ε₁ y₁ +
              TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g y₁ := by
  dsimp only
  refine ⟨TauCeti.isProper_coe _, lowerSemicontinuous_const, convex_epigraph_zero_ereal,
    lsc_half_norm_sq, isStronglyConvexEReal_half_norm_sq, ⟨0, by simp⟩, isClosed_univ,
    convex_univ, Set.subset_univ _,
    fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ EReal.coe_ne_top _,
    contDiffAt_toReal_half_norm_sq 2, iteratedFDeriv_lip_toReal_half_norm_sq le_rfl,
    le_rfl, one_pos, one_pos, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  intro x₀ hx₀
  have hd : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  obtain ⟨lam₁, hlam₁_pos, hphi⟩ :=
    exists_exact_tensor_step_lam (p := 2) le_rfl hd (Ak := 0) le_rfl (α := 1) one_pos (β := 1)
      one_pos
  have hγ_one : tensorGammaCurve 0 1 1 lam₁ = 1 := by
    dsimp [tensorGammaCurve]
    rw [strongAHPEStepA_zero_left 1 hlam₁_pos.le]
    field_simp [hlam₁_pos.ne']
    ring
  dsimp [tensorStepPhi] at hphi
  rw [hγ_one] at hphi
  have hstep := exact_tensor_step_props (hp := (le_rfl : 2 ≤ 2)) (xTil := x₀) (γ := 1)
    (d := ‖x₀‖) (w := lam₁) (by simp) hlam₁_pos hphi
  dsimp only at hstep
  set y₁ : EuclideanSpace ℝ (Fin 2) := (tensorKappa 2 / (tensorKappa 2 + lam₁)) • x₀
  have hM_eq : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [hM_eq] at hstep
  refine ⟨lam₁, y₁, 0, 0, hstep.1, hstep.2.1, hstep.2.2, ?_⟩
  intro hmem
  have htoReal :
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
          (((((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)).toReal)) =
        fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
    funext fun _ ↦ EReal.toReal_coe _
  rw [mem_zero_add_half_norm_sq_subdifferential_iff, nearestPointProj_univ_eq, htoReal,
    gradient_half_norm_sq, zero_sub] at hmem
  have hneg :
      -gradient
          (tensorModel (fun z : EuclideanSpace ℝ (Fin 2) ↦
            (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) 2 2 x₀) y₁ = 0 := by
    simpa using congrArg (· - y₁) hmem
  have hgrad_zero := neg_eq_zero.mp hneg
  have hsol0 := (isApproxTensorSol_zero_iff zero_le_one).mp hstep.1
  rw [nearestPointProj_univ_eq, zero_add, hgrad_zero, smul_zero, zero_add] at hsol0
  have hy_eq : y₁ = x₀ := sub_eq_zero.mp hsol0.2.2.2
  have hlow := hstep.2.1
  rw [hy_eq, sub_self, norm_zero] at hlow
  norm_num at hlow

private noncomputable def accelTensorNextLam (p : ℕ) (d Ak α β : ℝ) : ℝ :=
  if h : 0 < d ∧ 0 ≤ Ak ∧ 0 < α ∧ 0 < β then
    Classical.choose (exists_exact_tensor_step_lam (Nat.le_max_left 2 p) h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 1

private noncomputable def accelTensorQuadState (p : ℕ) (d : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 1, 0)
  | k + 1 =>
    let st := accelTensorQuadState p d k
    let α := st.1
    let β := st.2.1
    let Ak := st.2.2
    let lamk := accelTensorNextLam p d Ak α β
    let ak := strongAHPEStepA 1 Ak lamk
    let Ak1 := Ak + ak
    let γ := tensorGammaCurve Ak α β lamk
    (((1 + Ak) / (1 + Ak1)) * α, (tensorKappa p / (tensorKappa p + lamk)) * γ, Ak1)

private lemma accelTensorQuadState_invariants {p : ℕ} (hp : 2 ≤ p) {d : ℝ} (hd : 0 < d) :
    ∀ k : ℕ,
      let st := accelTensorQuadState p d k
      0 < st.1 ∧ 0 < st.2.1 ∧ 0 ≤ st.2.2 ∧
        0 < accelTensorNextLam p d st.2.2 st.1 st.2.1 ∧
        tensorStepPhi p d st.2.2 st.1 st.2.1 (accelTensorNextLam p d st.2.2 st.1 st.2.1) =
          tensorTargetC p := by
  have hp_max : max 2 p = p := max_eq_right hp
  have hstep_lam : ∀ {Ak α β : ℝ}, 0 ≤ Ak → 0 < α → 0 < β →
      0 < accelTensorNextLam p d Ak α β ∧
        tensorStepPhi p d Ak α β (accelTensorNextLam p d Ak α β) = tensorTargetC p := by
    intro Ak α β hAk hα hβ
    have hcond : 0 < d ∧ 0 ≤ Ak ∧ 0 < α ∧ 0 < β := ⟨hd, hAk, hα, hβ⟩
    have hspec := Classical.choose_spec
      (exists_exact_tensor_step_lam (Nat.le_max_left 2 p) hcond.1 hcond.2.1 hcond.2.2.1
        hcond.2.2.2)
    have hlam_eq : accelTensorNextLam p d Ak α β =
        Classical.choose (exists_exact_tensor_step_lam (Nat.le_max_left 2 p) hcond.1 hcond.2.1
          hcond.2.2.1 hcond.2.2.2) := dite_eq_left_of_eq_true (eq_true hcond)
    rw [← hlam_eq, hp_max] at hspec
    exact hspec
  intro k
  induction k with
  | zero =>
    dsimp only [accelTensorQuadState]
    obtain ⟨hw_pos, hw_phi⟩ := hstep_lam le_rfl one_pos one_pos
    exact ⟨one_pos, one_pos, le_rfl, hw_pos, hw_phi⟩
  | succ k ih =>
    rcases ih with ⟨hα, hβ, hAk, hlamk_pos, _⟩
    dsimp only [accelTensorQuadState]
    set st := accelTensorQuadState p d k
    set lamk := accelTensorNextLam p d st.2.2 st.1 st.2.1
    set ak := strongAHPEStepA 1 st.2.2 lamk
    have hak_pos : 0 < ak := strongAHPEStepA_pos zero_le_one hAk hlamk_pos
    set Ak1 := st.2.2 + ak
    have hAk1_nn : 0 ≤ Ak1 := by linarith
    have hα1_pos : 0 < ((1 + st.2.2) / (1 + Ak1)) * st.1 :=
      mul_pos (div_pos (by linarith) (by linarith)) hα
    have hγ_pos : 0 < tensorGammaCurve st.2.2 st.1 st.2.1 lamk :=
      lt_of_lt_of_le (lt_min hα hβ)
        (tensorGammaCurve_bounds (α := st.1) (β := st.2.1) hAk hlamk_pos).1
    have hκ_pos : 0 < tensorKappa p := lt_trans zero_lt_one (tensorKappa_gt_one hp)
    have hβ1_pos : 0 < (tensorKappa p / (tensorKappa p + lamk)) *
        tensorGammaCurve st.2.2 st.1 st.2.1 lamk :=
      mul_pos (div_pos hκ_pos (by linarith)) hγ_pos
    obtain ⟨hw_pos, hw_phi⟩ := hstep_lam hAk1_nn hα1_pos hβ1_pos
    exact ⟨hα1_pos, hβ1_pos, hAk1_nn, hw_pos, hw_phi⟩

/-- Intended-domain non-vacuity on any nontrivial complete real inner product space `H`: for every
order `p ≥ 2`, setting `f = 0`, `g(z) = (1 / 2) * ‖z‖ ^ 2`, `Ω = Set.univ`, `μ = 1`, `L_p = 1`,
`M = p`, `σ_hat = 0`, `σ_l = 1 / 4`, and `σ_u = 1 / 2` yields a full infinite `IsAccelTensorSeq`
trajectory satisfying all composite strongly convex and high-order smoothness assumptions with
`0 < ‖compositeMinimizer f g - x 0‖`. -/
theorem exists_nontrivial_isAccelTensorSeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {p : ℕ} (hp : 2 ≤ p) :
    let f : H → EReal := fun _ ↦ ((0 : ℝ) : EReal)
    let g : H → EReal := fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
    let Ω : Set H := Set.univ
    ∃ (x y u v : ℕ → H) (lam ε a A : ℕ → ℝ),
      TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ Convex ℝ {q : H × ℝ | f q.1 ≤ ↑q.2} ∧
      LowerSemicontinuous g ∧ IsStronglyConvexEReal 1 g ∧ (∃ z₀ : H, f z₀ + g z₀ ≠ ⊤) ∧
      IsClosed Ω ∧ Convex ℝ Ω ∧
      {w : H | (TauCeti.subdifferential (innerₗ H) f w).Nonempty} ⊆ Ω ∧
      (∀ w ∈ Ω, ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤) ∧
      (∀ w ∈ Ω, ContDiffAt ℝ p (fun w' ↦ (g w').toReal) w) ∧
      (∀ x' ∈ Ω, ∀ y' ∈ Ω,
        ‖iteratedFDeriv ℝ p (fun w' ↦ (g w').toReal) x' -
          iteratedFDeriv ℝ p (fun w' ↦ (g w').toReal) y'‖ ≤ 1 * ‖x' - y'‖) ∧
      IsAccelTensorSeq f g Ω p 1 1 (p : ℝ) 0 (1 / 4) (1 / 2) x y u v lam ε a A ∧
      0 < ‖compositeMinimizer f g - x 0‖ := by
  dsimp only
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hd : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let f : H → EReal := fun _ ↦ ((0 : ℝ) : EReal)
  let g : H → EReal := fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
  let st : ℕ → ℝ × ℝ × ℝ := accelTensorQuadState p ‖x₀‖
  let x : ℕ → H := fun k ↦ (st k).1 • x₀
  let y : ℕ → H := fun k ↦ (st k).2.1 • x₀
  let u : ℕ → H := fun _ ↦ 0
  let v : ℕ → H := fun k ↦ if k = 0 then 0 else y k
  let A : ℕ → ℝ := fun k ↦ (st k).2.2
  let lam : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else accelTensorNextLam p ‖x₀‖ (st (k - 1)).2.2 (st (k - 1)).1 (st (k - 1)).2.1
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else strongAHPEStepA 1 (A (k - 1)) (lam k)
  let ε : ℕ → ℝ := fun _ ↦ 0
  have htoReal : (fun w : H ↦ (g w).toReal) = fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
    funext fun _ ↦ EReal.toReal_coe _
  have hseq : IsAccelTensorSeq f g Set.univ p 1 1 (p : ℝ) 0 (1 / 4) (1 / 2) x y u v lam ε a A := by
    rw [isAccelTensorSeq_def]
    have hbr : (1 / 4 : ℝ) * (1 + 0) ^ (p - 1) < (1 / 2 : ℝ) * (1 - 0) ^ (p - 1) := by
      simp only [add_zero, sub_zero, one_pow, mul_one]; norm_num
    refine ⟨hp, one_pos, one_pos, by linarith, le_rfl, by norm_num, by norm_num, by norm_num,
      by norm_num, hbr, rfl, fun k ↦ ?_⟩
    obtain ⟨hα, hβ, hAk, hlamk_pos, hphi⟩ := accelTensorQuadState_invariants hp hd k
    have hlam_eq : lam (k + 1) = accelTensorNextLam p ‖x₀‖ (st k).2.2 (st k).1 (st k).2.1 := by
      simp [lam]
    have ha_eq : a (k + 1) = strongAHPEStepA 1 (A k) (lam (k + 1)) := by
      simp [a]
    have hA_eq : A (k + 1) = A k + a (k + 1) := by
      dsimp only [A, st, accelTensorQuadState]
      rw [ha_eq, hlam_eq]
    set γ : ℝ := tensorGammaCurve (st k).2.2 (st k).1 (st k).2.1 (lam (k + 1))
    have hγ_pos : 0 < γ := by
      dsimp [γ]
      rw [hlam_eq]
      exact lt_of_lt_of_le (lt_min hα hβ)
        (tensorGammaCurve_bounds (α := (st k).1) (β := (st k).2.1) hAk hlamk_pos).1
    set xTil : H := strongAHPETildeX 1 (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)
    have hxTil_eq : xTil = γ • x₀ := by
      dsimp only [xTil]
      rw [strongAHPETildeX_def, ha_eq]
      dsimp only [x, y, A, st, γ, tensorGammaCurve]
      simp only [one_mul, smul_smul, add_smul]
    have hxTil_norm : ‖xTil‖ = γ * ‖x₀‖ := by
      rw [hxTil_eq, norm_smul, Real.norm_of_nonneg hγ_pos.le]
    have hy_eq : y (k + 1) = (tensorKappa p / (tensorKappa p + lam (k + 1))) • xTil := by
      rw [hxTil_eq, smul_smul]
      dsimp only [y, st, accelTensorQuadState, γ]
      rw [hlam_eq]
    have hlamk_pos' : 0 < lam (k + 1) := by rwa [hlam_eq]
    have hphi' : lam (k + 1) * ((lam (k + 1) / (tensorKappa p + lam (k + 1))) * γ * ‖x₀‖) ^
        (p - 1) = tensorTargetC p := by
      dsimp only [γ]
      rw [hlam_eq]
      exact hphi
    have hstep := exact_tensor_step_props hp hxTil_norm hlamk_pos' hphi'
    dsimp only at hstep
    rw [← hy_eq] at hstep
    refine ⟨ha_eq, hA_eq, hstep.1, hstep.2.1, hstep.2.2, ?_, ?_⟩
    · simp only [v, u, Nat.succ_ne_zero, ↓reduceIte, zero_add, htoReal, gradient_half_norm_sq]
    · rw [strongAHPENextX_def]
      have hv_eq : v (k + 1) = y (k + 1) := by simp [v]
      rw [hv_eq, one_mul, one_mul, one_mul, add_sub_cancel_right]
      dsimp only [x, A, st, accelTensorQuadState]
      exact (smul_smul _ _ _).symm
  refine ⟨x, y, u, v, lam, ε, a, A, TauCeti.isProper_coe _, lowerSemicontinuous_const,
    convex_epigraph_zero_ereal, lsc_half_norm_sq, isStronglyConvexEReal_half_norm_sq,
    ⟨0, by simp⟩, isClosed_univ, convex_univ, Set.subset_univ _,
    fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ EReal.coe_ne_top _,
    contDiffAt_toReal_half_norm_sq p, iteratedFDeriv_lip_toReal_half_norm_sq hp, hseq, ?_⟩
  have hx0_eq : x 0 = x₀ := by simp [x, st, accelTensorQuadState]
  rw [compositeMinimizer_zero_half_norm_sq, hx0_eq, zero_sub, norm_neg]
  exact hd

/-- Concrete specialization of `exists_nontrivial_isAccelTensorSeq` on
`EuclideanSpace ℝ (Fin 2)` for every order `p ≥ 2`. -/
theorem exists_nontrivial_isAccelTensorSeq_euclideanSpace {p : ℕ} (hp : 2 ≤ p) :
    let f : EuclideanSpace ℝ (Fin 2) → EReal := fun _ ↦ ((0 : ℝ) : EReal)
    let g : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
    ∃ (x y u v : ℕ → EuclideanSpace ℝ (Fin 2)) (lam ε a A : ℕ → ℝ),
      TauCeti.IsProper f ∧ LowerSemicontinuous f ∧
      Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | f q.1 ≤ ↑q.2} ∧
      LowerSemicontinuous g ∧ IsStronglyConvexEReal 1 g ∧ (∃ z₀, f z₀ + g z₀ ≠ ⊤) ∧
      (∀ w ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), ∀ᶠ w' in 𝓝 w, g w' ≠ ⊤) ∧
      (∀ w ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        ContDiffAt ℝ p (fun w' ↦ (g w').toReal) w) ∧
      (∀ x' ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ y' ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
          ‖iteratedFDeriv ℝ p (fun w' ↦ (g w').toReal) x' -
            iteratedFDeriv ℝ p (fun w' ↦ (g w').toReal) y'‖ ≤ 1 * ‖x' - y'‖) ∧
      IsAccelTensorSeq f g Set.univ p 1 1 (p : ℝ) 0 (1 / 4) (1 / 2) x y u v lam ε a A ∧
      0 < ‖compositeMinimizer f g - x 0‖ := by
  obtain ⟨x, y, u, v, lam, ε, a, A, hf_p, hf_l, hf_c, hg_l, hg_sc, hd, -, -, -, hfin, hcd, hlip,
    hseq, hdist⟩ := exists_nontrivial_isAccelTensorSeq (H := EuclideanSpace ℝ (Fin 2)) hp
  exact ⟨x, y, u, v, lam, ε, a, A, hf_p, hf_l, hf_c, hg_l, hg_sc, hd, hfin, hcd, hlip, hseq,
    hdist⟩

end CounterexampleAndNonVacuity

end Papers.arxiv_2102_02045

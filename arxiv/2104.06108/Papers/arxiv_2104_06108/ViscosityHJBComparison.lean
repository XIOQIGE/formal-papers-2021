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
# HJB Viscosity Comparison Principle and Quadratic-Growth Uniqueness

This module formalizes the Bardi–Da Lio / Crandall–Lions comparison principle and quadratic-growth
uniqueness theorem for terminal-value HJB viscosity solutions (`terminalHJB_comparison`,
`terminalHJB_uniqueness`, `eq_optimalValueFun_of_isTerminalHJBViscositySolution`), together with a
coercive quadratic-cost non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` under standard Lean
axioms for Section 2 of Oster, Sallandt, and Schneider (`arXiv:2104.06108`). The `[ProperSpace E]`
hypothesis matches the finite-dimensional Euclidean state space `ℝ^d` / compact subsets `K ⊂ ℝ^d`
(`main.tex:379, 408`), and the bounded-below quadratic-growth comparison class covers the coercive
quadratic running and terminal costs (`main.tex:388, 1028`). The Section 2 statement
counterexamples (`main.tex:410, 414`) live in `Papers.arxiv_2104_06108.ViscosityHJBNotes`.

## Main declarations

* `Papers.arxiv_2104_06108.terminalHJB_comparison`: Bardi–Da Lio / Crandall–Lions comparison
  principle for bounded-below continuous terminal-value HJB viscosity sub- and supersolutions on
  `[0, T] × E` where the subsolution has quadratic growth.
* `Papers.arxiv_2104_06108.terminalHJB_uniqueness`: uniqueness of bounded-below,
  quadratic-growth continuous terminal-value HJB viscosity solutions.
* `Papers.arxiv_2104_06108.optimalValueFun_quadratic_growth_on_Icc`: quadratic-growth bound
  $0 \le v^*(t, x) \le M_v (1 + \|x\|^2)$ under nonnegative quadratic-growth running and terminal
  costs.
* `Papers.arxiv_2104_06108.eq_optimalValueFun_of_isTerminalHJBViscositySolution`:
  characterization identifying any bounded-below, quadratic-growth viscosity solution with
  `optimalValueFun` under quadratic-growth coercive costs.
* `Papers.arxiv_2104_06108.exists_coercive_terminalHJBViscositySolution_euclidean_fin_two`:
  coercive quadratic-cost non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `main.tex` (`arXiv:2104.06108`):
  - Lines 379, 388, 407–417, 1028 (Theorem 2, citing Bardi–Capuzzo-Dolcetta and Bardi–Da Lio,
    coercive quadratic costs on finite-dimensional Euclidean spaces): `terminalHJB_comparison`,
    `terminalHJB_uniqueness`, `optimalValueFun_quadratic_growth_on_Icc`,
    `eq_optimalValueFun_of_isTerminalHJBViscositySolution`.

## Formalization notes

* See `Papers/arxiv_2104_06108/ViscosityHJBNotes.lean` for the formal refutations and repairs of
  the printed forward HJB time-derivative sign (`main.tex:414`) and control-independent growth
  bound (`main.tex:410`).
-/

public section

namespace Papers.arxiv_2104_06108

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

/-! ### 1. HJB Comparison Principle and Quadratic-Growth Uniqueness -/

section ComparisonHelpers

private theorem sq_sum_four_le {b₁ b₂ b₃ b₄ : ℝ} :
    (b₁ + b₂ + b₃ + b₄) ^ 2 ≤ 4 * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄ ^ 2) := by
  nlinarith [sq_nonneg (b₁ - b₂), sq_nonneg (b₁ - b₃), sq_nonneg (b₁ - b₄),
    sq_nonneg (b₂ - b₃), sq_nonneg (b₂ - b₄), sq_nonneg (b₃ - b₄)]

private theorem sq_sum_two_le {b₁ b₂ : ℝ} : (b₁ + b₂) ^ 2 ≤ 2 * (b₁ ^ 2 + b₂ ^ 2) := by
  nlinarith [sq_nonneg (b₁ - b₂)]

private theorem sqrt_two_mul_lt {d b M : ℝ} (hd : 0 < d) (hM : 0 < M)
    (hb : b ≤ d ^ 2 / (4 * M)) : Real.sqrt (2 * M * b) < d := by
  have h1 : 2 * M * b ≤ d ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp [hM.ne']; ring)
  exact (Real.sqrt_le_sqrt h1).trans_lt ((Real.sqrt_lt' hd).mpr (by nlinarith [sq_pos_of_pos hd]))

private theorem mul_div_add_one_le {ε η K : ℝ} (hη : 0 < η) (hK : 0 ≤ K)
    (hε : ε ≤ η / (16 * (K + 1))) : ε * K ≤ η / 16 := by
  have h1 : 0 < K + 1 := by linarith
  calc ε * K ≤ (η / (16 * (K + 1))) * K := mul_le_mul_of_nonneg_right hε hK
    _ = (η / 16) * (K / (K + 1)) := by field_simp [h1.ne']
    _ ≤ η / 16 := mul_le_of_le_one_right (by positivity) ((div_le_one h1).mpr (by linarith))

private theorem div_mul_add_one_le {a b d c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 < d) (h : a ≤ d * b / (16 * (c + 1))) : a * c / b ≤ d / 16 := by
  have h1 : 0 < c + 1 := by linarith
  calc a * c / b ≤ (d * b / (16 * (c + 1))) * c / b := by gcongr
    _ = (d / 16) * (c / (c + 1)) := by field_simp [hb.ne', h1.ne']
    _ ≤ d / 16 := mul_le_of_le_one_right (by positivity) ((div_le_one h1).mpr (by linarith))

private theorem norm_inv_smul_le_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M) {v : E} (hv : ‖v‖ ≤ Real.sqrt (2 * M * α)) :
    ‖α⁻¹ • v‖ ≤ Real.sqrt (2 * M / α) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα), inv_mul_eq_div,
    ← Real.sqrt_sq (div_nonneg (norm_nonneg _) hα.le), Real.sqrt_le_sqrt_iff (by positivity)]
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq (Real.sq_sqrt (by positivity))
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hα) hα]
  exact (mul_le_mul_of_nonneg_right hsq hα.le).trans_eq (by ring)

private theorem comparison_not_terminal {θ δ₀ a₁ a₁T a₂T a₂ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (ha₁T_nn : 0 ≤ a₁T) (hord : a₁T ≤ a₂T)
    (hd₁ : |a₁ - a₁T| < δ₀ / 8) (hd₂ : |a₂T - a₂| < δ₀ / 8) (hle : δ₀ / 2 ≤ θ * a₁ - a₂) :
    False := by
  have h1 : θ * (a₁ - a₁T) < δ₀ / 8 :=
    (mul_lt_mul_of_pos_left (abs_lt.mp hd₁).2 hθ₀).trans
      (mul_lt_of_lt_one_left (by linarith [(abs_lt.mp hd₁).1, (abs_lt.mp hd₁).2]) hθ₁)
  have h2 := mul_nonneg (sub_pos.mpr hθ₁).le ha₁T_nn
  rw [mul_sub] at h1; rw [sub_mul, one_mul] at h2
  linarith [(abs_lt.mp hd₁).1, (abs_lt.mp hd₁).2, (abs_lt.mp hd₂).2]

private theorem contDiff_prod_snd_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ContDiff ℝ 1 (fun q : ℝ × E ↦ ‖q.2‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp contDiff_snd

private theorem inv_coercive_diff_lower_bound {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {R₁ R₂ : U →L[ℝ] U} {ℓ₀ θ : ℝ} (hℓ₀ : 0 < ℓ₀) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hR₁_symm : ∀ u w : U, ⟪R₁ u, w⟫_ℝ = ⟪u, R₁ w⟫_ℝ)
    (hR₁_coerc : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R₁ u⟫_ℝ)
    (hR₂_coerc : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R₂ u⟫_ℝ) (v₁ v₂ : U) :
    -(1 / ((1 - θ) * ℓ₀)) * ‖v₂ - v₁‖ ^ 2 - ℓ₀⁻¹ ^ 2 * ‖R₁ - R₂‖ * ‖v₂‖ ^ 2 ≤
      (1 / θ) * ⟪v₁, (coerciveOperatorEquiv hℓ₀ hR₁_coerc).symm v₁⟫_ℝ -
        ⟪v₂, (coerciveOperatorEquiv hℓ₀ hR₂_coerc).symm v₂⟫_ℝ := by
  let S₁ := (coerciveOperatorEquiv hℓ₀ hR₁_coerc).symm
  let S₂ := (coerciveOperatorEquiv hℓ₀ hR₂_coerc).symm
  have hS₁_symm : ∀ w z : U, ⟪S₁ w, z⟫_ℝ = ⟪w, S₁ z⟫_ℝ := fun w z ↦ by
    calc ⟪S₁ w, z⟫_ℝ = ⟪S₁ w, R₁ (S₁ z)⟫_ℝ := by rw [apply_coerciveOperatorEquiv_symm]
      _ = ⟪R₁ (S₁ w), S₁ z⟫_ℝ := (hR₁_symm _ _).symm
      _ = ⟪w, S₁ z⟫_ℝ := by rw [apply_coerciveOperatorEquiv_symm]
  have hS₁_nn : ∀ w : U, 0 ≤ ⟪w, S₁ w⟫_ℝ := fun w ↦ by
    have h1 := (mul_nonneg hℓ₀.le (sq_nonneg ‖S₁ w‖)).trans (hR₁_coerc (S₁ w))
    rwa [apply_coerciveOperatorEquiv_symm hℓ₀ hR₁_coerc w, real_inner_comm] at h1
  have hS_diff : ‖S₁ v₂ - S₂ v₂‖ ≤ ℓ₀⁻¹ ^ 2 * ‖R₁ - R₂‖ * ‖v₂‖ := by
    have heq : S₁ v₂ - S₂ v₂ = S₁ ((R₂ - R₁) (S₂ v₂)) := by
      have h1 : S₁ (R₁ (S₂ v₂)) = S₂ v₂ := by
        rw [← coerciveOperatorEquiv_apply hℓ₀ hR₁_coerc (S₂ v₂),
          ContinuousLinearEquiv.symm_apply_apply]
      rw [sub_apply, map_sub, apply_coerciveOperatorEquiv_symm hℓ₀ hR₂_coerc v₂, h1]
    rw [heq]
    calc ‖S₁ ((R₂ - R₁) (S₂ v₂))‖
      _ ≤ ℓ₀⁻¹ * ‖(R₂ - R₁) (S₂ v₂)‖ := norm_coerciveOperatorEquiv_symm_le hℓ₀ hR₁_coerc _
      _ ≤ ℓ₀⁻¹ * (‖R₁ - R₂‖ * (ℓ₀⁻¹ * ‖v₂‖)) := by
          gcongr; rw [norm_sub_rev R₁ R₂]
          exact ((R₂ - R₁).le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (norm_coerciveOperatorEquiv_symm_le hℓ₀ hR₂_coerc v₂) (norm_nonneg _))
      _ = ℓ₀⁻¹ ^ 2 * ‖R₁ - R₂‖ * ‖v₂‖ := by ring
  have hquad_pos : -(1 / (1 - θ)) * ⟪v₂ - v₁, S₁ (v₂ - v₁)⟫_ℝ ≤
      (1 / θ) * ⟪v₁, S₁ v₁⟫_ℝ - ⟪v₂, S₁ v₂⟫_ℝ := by
    have h12 : ⟪v₁, S₁ v₂⟫_ℝ = ⟪v₂, S₁ v₁⟫_ℝ := by rw [← hS₁_symm, real_inner_comm]
    have hid : θ * (1 - θ) *
        ((1 / θ) * ⟪v₁, S₁ v₁⟫_ℝ - ⟪v₂, S₁ v₂⟫_ℝ + (1 / (1 - θ)) * ⟪v₂ - v₁, S₁ (v₂ - v₁)⟫_ℝ) =
        ⟪v₁ - θ • v₂, S₁ (v₁ - θ • v₂)⟫_ℝ := by
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, h12]
      field_simp [hθ₀.ne', (sub_pos.mpr hθ₁).ne']; ring
    linarith [nonneg_of_mul_nonneg_right (hid.symm ▸ hS₁_nn (v₁ - θ • v₂))
      (mul_pos hθ₀ (sub_pos.mpr hθ₁))]
  have hS₁_diff_ub : (1 / (1 - θ)) * ⟪v₂ - v₁, S₁ (v₂ - v₁)⟫_ℝ ≤
      (1 / ((1 - θ) * ℓ₀)) * ‖v₂ - v₁‖ ^ 2 := by
    have hS₁_ub : ⟪v₂ - v₁, S₁ (v₂ - v₁)⟫_ℝ ≤ ℓ₀⁻¹ * ‖v₂ - v₁‖ ^ 2 :=
      (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
        (norm_coerciveOperatorEquiv_symm_le hℓ₀ hR₁_coerc _) (norm_nonneg _)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hS₁_ub
      (div_nonneg zero_le_one (sub_pos.mpr hθ₁).le)).trans_eq
      (by simp only [one_div, mul_inv, mul_assoc])
  have hR_err : |⟪v₂, S₁ v₂⟫_ℝ - ⟪v₂, S₂ v₂⟫_ℝ| ≤ ℓ₀⁻¹ ^ 2 * ‖R₁ - R₂‖ * ‖v₂‖ ^ 2 := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hS_diff (norm_nonneg _)).trans_eq (by ring))
  linarith [abs_le.mp hR_err]

private noncomputable def comparisonBarrier {E : Type*} [NormedAddCommGroup E]
    (γ ε lam T sη α β τ₀ : ℝ) (z₀ : E) (t : ℝ) (x : E) : ℝ :=
  γ / t + ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2) ^ 2 + sη * (T - t) +
    ‖x - z₀‖ ^ 2 / (2 * α) + (t - τ₀) ^ 2 / (2 * β)

private theorem comparisonBarrier_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ ε lam T sη α β τ₀ t : ℝ} (ht : t ≠ 0) (z₀ x : E) :
    ContDiffAt ℝ 1
      (Function.uncurry (comparisonBarrier γ ε lam T sη α β τ₀ z₀)) (t, x) :=
  (((((contDiffAt_const.div contDiffAt_fst ht).add
    (((contDiff_const.mul ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).exp)).mul
      ((contDiff_const.add contDiff_prod_snd_norm_sq).pow 2)).contDiffAt)).add
    ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).contDiffAt)).add
    ((((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)).div_const
      (2 * α)).contDiffAt)).add
    ((((contDiff_fst.sub contDiff_const).pow 2).div_const (2 * β)).contDiffAt))

private theorem comparisonBarrier_hasDerivAt_time {E : Type*} [NormedAddCommGroup E]
    {γ ε lam T sη α β τ₀ t : ℝ} (ht : t ≠ 0) (hβ : β ≠ 0) (z₀ x : E) :
    HasDerivAt (fun τ ↦ comparisonBarrier γ ε lam T sη α β τ₀ z₀ τ x)
      (-γ / t ^ 2 - lam * (ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2) ^ 2) - sη +
        (t - τ₀) / β) t := by
  have hd1 : HasDerivAt (fun τ : ℝ ↦ γ / τ) (-γ / t ^ 2) t :=
    ((hasDerivAt_const t γ).fun_div (hasDerivAt_id t) ht).congr_deriv (by rw [id_eq]; ring)
  have hd : HasDerivAt (fun τ : ℝ ↦ lam * (T - τ)) (-lam) t :=
    (((hasDerivAt_const t T).fun_sub (hasDerivAt_id t)).const_mul lam).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun τ : ℝ ↦ ε * Real.exp (lam * (T - τ)) * (1 + ‖x‖ ^ 2) ^ 2)
      (-lam * (ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2) ^ 2)) t :=
    ((hd.exp.const_mul ε).mul_const ((1 + ‖x‖ ^ 2) ^ 2)).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun τ : ℝ ↦ sη * (T - τ)) (-sη) t :=
    (((hasDerivAt_const t T).fun_sub (hasDerivAt_id t)).const_mul sη).congr_deriv (by ring)
  have hd4 : HasDerivAt (fun _ : ℝ ↦ ‖x - z₀‖ ^ 2 / (2 * α)) 0 t :=
    hasDerivAt_const t _
  have hd5 : HasDerivAt (fun τ : ℝ ↦ (τ - τ₀) ^ 2 / (2 * β)) ((t - τ₀) / β) t :=
    ((((hasDerivAt_id t).sub_const τ₀).pow 2).div_const (2 * β)).congr_deriv (by
      simp only [Nat.add_one_sub_one, pow_one, mul_one, id_eq, Nat.cast_ofNat]
      field_simp [hβ])
  exact ((((hd1.add hd2).add hd3).add hd4).add hd5).congr_deriv (by ring)

private theorem comparisonBarrier_gradient_space {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {γ ε lam T sη α β τ₀ t : ℝ}
    (hα : α ≠ 0) (z₀ x : E) :
    gradient (comparisonBarrier γ ε lam T sη α β τ₀ z₀ t) x =
      α⁻¹ • (x - z₀) + (4 * ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2)) • x := by
  let a : ℝ := ε * Real.exp (lam * (T - t))
  let c₀ : ℝ := γ / t + sη * (T - t) + (t - τ₀) ^ 2 / (2 * β)
  have hq0 : HasGradientAt (fun y : E ↦ 1 + ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    have h := TauCeti.hasGradientAt_mul_norm_sq_add (E := E) 2 1 x
    have heq : (fun y : E ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + 1) = fun y : E ↦ 1 + ‖y‖ ^ 2 := by
      ext y; ring
    rwa [heq] at h
  have hq : HasGradientAt (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ 2) ((4 * (1 + ‖x‖ ^ 2)) • x) x := by
    have hcomp := HasDerivAt.comp_hasGradientAt (E := E) (f := fun s : ℝ ↦ s ^ 2)
      (g := fun y : E ↦ 1 + ‖y‖ ^ 2) (hasDerivAt_pow 2 (1 + ‖x‖ ^ 2)) hq0
    change HasGradientAt (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ 2)
      (((2 : ℕ) * (1 + ‖x‖ ^ 2) ^ (2 - 1)) • ((2 : ℝ) • x)) x at hcomp
    rwa [Nat.cast_ofNat, pow_one, smul_smul,
      show (2 : ℝ) * (1 + ‖x‖ ^ 2) * 2 = 4 * (1 + ‖x‖ ^ 2) by ring] at hcomp
  have hfun : comparisonBarrier γ ε lam T sη α β τ₀ z₀ t =
      ((a • fun y : E ↦ (1 + ‖y‖ ^ 2) ^ 2) + fun _ : E ↦ c₀) +
        (2 * α)⁻¹ • fun y : E ↦ ‖y - z₀‖ ^ 2 := by
    ext y; dsimp only [comparisonBarrier, a, c₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hd1 : DifferentiableAt ℝ (a • fun y : E ↦ (1 + ‖y‖ ^ 2) ^ 2) x :=
    hq.differentiableAt.const_smul a
  have hd1c : DifferentiableAt ℝ ((a • fun y : E ↦ (1 + ‖y‖ ^ 2) ^ 2) + fun _ : E ↦ c₀) x :=
    hd1.add (differentiableAt_const c₀)
  have hd2 : DifferentiableAt ℝ ((2 * α)⁻¹ • fun y : E ↦ ‖y - z₀‖ ^ 2) x :=
    (TauCeti.hasGradientAt_norm_sq_sub z₀ x).differentiableAt.const_smul (2 * α)⁻¹
  rw [hfun, TauCeti.gradient_add hd1c hd2, TauCeti.gradient_add hd1 (differentiableAt_const c₀),
    gradient_fun_const, add_zero, TauCeti.gradient_const_smul, TauCeti.gradient_const_smul,
    starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial, hq.gradient,
    TauCeti.gradient_norm_sq_sub, smul_smul, smul_smul,
    show a * (4 * (1 + ‖x‖ ^ 2)) = 4 * ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2) by
      dsimp only [a]; ring,
    show (2 * α)⁻¹ * 2 = α⁻¹ by field_simp [hα], add_comm]

private theorem comparison_outside_compact_lt {E : Type*} [NormedAddCommGroup E]
    {v₁ v₂ : ℝ → E → ℝ} {T M θ γ ε lam η α β δ₀ t_min R_ε t s : ℝ} {x y : E}
    (hM_pos : 0 < M) (hθ₁ : θ < 1)
    (hv₁ : 0 ≤ v₁ t x ∧ v₁ t x ≤ M * (1 + ‖x‖ ^ 2)) (hv₂ : 0 ≤ v₂ s y)
    (hγ_pos : 0 < γ) (hε_pos : 0 < ε) (hlam_pos : 0 < lam) (hη_pos : 0 < η)
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hδ₀_pos : 0 < δ₀)
    (htmin_γ : t_min ≤ γ / (2 * M * (1 + R_ε ^ 2)))
    (hRε_sq : Real.sqrt (2 * M / ε) ≤ R_ε)
    (ht : t ∈ Ioc 0 T) (hs : s ∈ Ioc 0 T)
    (hmem : ¬((t, x) ∈ Icc t_min T ×ˢ Metric.closedBall (0 : E) R_ε ∧
      (s, y) ∈ Icc t_min T ×ˢ Metric.closedBall (0 : E) R_ε)) :
    θ * v₁ t x - v₂ s y - γ / t - γ / s -
        ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2) ^ 2 -
        ε * Real.exp (lam * (T - s)) * (1 + ‖y‖ ^ 2) ^ 2 -
        η * (T - t) - ‖x - y‖ ^ 2 / (2 * α) - (t - s) ^ 2 / (2 * β) < δ₀ / 2 := by
  have hRε_nn : 0 ≤ R_ε := (Real.sqrt_nonneg _).trans hRε_sq
  have hRε_sq_ge : 2 * M / ε ≤ R_ε ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hRε_sq 2)
  have hθv₁_le : θ * v₁ t x ≤ M * (1 + ‖x‖ ^ 2) :=
    (mul_le_of_le_one_left hv₁.1 hθ₁.le).trans hv₁.2
  have hlt_main : θ * v₁ t x < γ / t + γ / s +
      ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2) ^ 2 +
      ε * Real.exp (lam * (T - s)) * (1 + ‖y‖ ^ 2) ^ 2 := by
    have hγt_nn : 0 ≤ γ / t := div_nonneg hγ_pos.le ht.1.le
    have hγs_nn : 0 ≤ γ / s := div_nonneg hγ_pos.le hs.1.le
    have hψt_nn : 0 ≤ ε * Real.exp (lam * (T - t)) * (1 + ‖x‖ ^ 2) ^ 2 := by positivity
    have hψs_nn : 0 ≤ ε * Real.exp (lam * (T - s)) * (1 + ‖y‖ ^ 2) ^ 2 := by positivity
    have hquad_exp : ∀ {τ : ℝ} {z : E}, τ ∈ Ioc 0 T → R_ε < ‖z‖ →
        2 * M * (1 + ‖z‖ ^ 2) < ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ 2 :=
      fun {τ z} hτ hz ↦ by
        have h1z : 2 * M / ε < 1 + ‖z‖ ^ 2 :=
          hRε_sq_ge.trans_lt ((lt_one_add _).trans
            (add_lt_add_right (pow_lt_pow_left₀ hz hRε_nn two_ne_zero) 1))
        have h2 : 2 * M * (1 + ‖z‖ ^ 2) < ε * (1 + ‖z‖ ^ 2) ^ 2 :=
          (mul_lt_mul_of_pos_right ((div_lt_iff₀ hε_pos).mp h1z) (by positivity)).trans_eq
            (by ring)
        have hexp : 1 ≤ Real.exp (lam * (T - τ)) :=
          Real.one_le_exp (mul_nonneg hlam_pos.le (sub_nonneg.mpr hτ.2))
        have h3 : ε * (1 + ‖z‖ ^ 2) ^ 2 ≤ ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε_pos.le hexp) (sq_nonneg _)
        exact h2.trans_le h3
    by_cases hx_gt : R_ε < ‖x‖
    · have h1 := hquad_exp ht hx_gt
      have h2 : M * (1 + ‖x‖ ^ 2) < 2 * M * (1 + ‖x‖ ^ 2) := by
        nlinarith [hM_pos, sq_nonneg ‖x‖]
      linarith
    · have hx_le : ‖x‖ ≤ R_ε := not_lt.mp hx_gt
      have h1x_le : 1 + ‖x‖ ^ 2 ≤ 1 + R_ε ^ 2 :=
        add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hx_le 2) 1
      have hv₁_R : θ * v₁ t x ≤ M * (1 + R_ε ^ 2) :=
        hθv₁_le.trans (mul_le_mul_of_nonneg_left h1x_le hM_pos.le)
      by_cases hy_gt : R_ε < ‖y‖
      · have h1 := hquad_exp hs hy_gt
        have h2 : M * (1 + R_ε ^ 2) ≤ 2 * M * (1 + ‖y‖ ^ 2) := by
          have : 1 + R_ε ^ 2 ≤ 1 + ‖y‖ ^ 2 :=
            add_le_add_right (pow_le_pow_left₀ hRε_nn hy_gt.le 2) 1
          nlinarith [hM_pos, sq_nonneg R_ε]
        linarith
      · have hy_le : ‖y‖ ≤ R_ε := not_lt.mp hy_gt
        have hts : t < t_min ∨ s < t_min := by
          by_contra! hge
          exact hmem ⟨⟨⟨hge.1, ht.2⟩, mem_closedBall_zero_iff.mpr hx_le⟩,
            ⟨⟨hge.2, hs.2⟩, mem_closedBall_zero_iff.mpr hy_le⟩⟩
        have h2M_lt : ∀ {τ : ℝ}, τ ∈ Ioc 0 T → τ < t_min → 2 * M * (1 + R_ε ^ 2) < γ / τ :=
          fun {τ} hτ hτ_lt ↦ (lt_div_iff₀ hτ.1).mpr
            (((lt_div_iff₀ (by positivity : 0 < 2 * M * (1 + R_ε ^ 2))).mp
              (hτ_lt.trans_le htmin_γ)).trans_eq' (mul_comm _ _))
        have hM_lt_2M : M * (1 + R_ε ^ 2) < 2 * M * (1 + R_ε ^ 2) := by
          nlinarith [hM_pos, sq_nonneg R_ε]
        rcases hts with ht_lt | hs_lt
        · linarith [h2M_lt ht ht_lt]
        · linarith [h2M_lt hs hs_lt]
  linarith [hv₂, hδ₀_pos, mul_nonneg hη_pos.le (sub_nonneg.mpr ht.2),
    show 0 ≤ ‖x - y‖ ^ 2 / (2 * α) by positivity,
    show 0 ≤ (t - s) ^ 2 / (2 * β) by positivity]

private theorem comparison_drift_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → E → E} {T C_f ε lam η α Lf Mε t₁ t₂ : ℝ} {x₁ x₂ : E}
    (hMε_pos : 0 < Mε) (hε_pos : 0 < ε) (hη_pos : 0 < η) (hα_pos : 0 < α) (hLf_nn : 0 ≤ Lf)
    (hdiss₁ : ⟪x₁, f t₁ x₁⟫_ℝ ≤ C_f * (1 + ‖x₁‖ ^ 2))
    (hdiss₂ : ⟪x₂, f t₂ x₂⟫_ℝ ≤ C_f * (1 + ‖x₂‖ ^ 2))
    (hLf_lip : ‖f t₁ x₁ - f t₁ x₂‖ ≤ Lf * ‖x₁ - x₂‖)
    (hdx_le : ‖x₁ - x₂‖ ≤ Real.sqrt (2 * Mε * α))
    (hdx_sp : ‖x₁ - x₂‖ ^ 2 / α ≤ η / (16 * (Lf + 1)))
    (hfd : ‖f t₁ x₂ - f t₂ x₂‖ ≤ η / (16 * (Real.sqrt (2 * Mε / α) + 1))) :
    -(4 * max C_f 0 * (ε * Real.exp (lam * (T - t₁)) * (1 + ‖x₁‖ ^ 2) ^ 2)) -
        4 * max C_f 0 * (ε * Real.exp (lam * (T - t₂)) * (1 + ‖x₂‖ ^ 2) ^ 2) - 2 * (η / 16) ≤
      -⟪α⁻¹ • (x₁ - x₂) + (4 * ε * Real.exp (lam * (T - t₁)) * (1 + ‖x₁‖ ^ 2)) • x₁,
          f t₁ x₁⟫_ℝ +
        ⟪α⁻¹ • (x₁ - x₂) - (4 * ε * Real.exp (lam * (T - t₂)) * (1 + ‖x₂‖ ^ 2)) • x₂,
          f t₂ x₂⟫_ℝ := by
  let p : E := α⁻¹ • (x₁ - x₂)
  let B_p : ℝ := Real.sqrt (2 * Mε / α)
  have hp_norm : ‖p‖ = ‖x₁ - x₂‖ / α := by
    dsimp only [p]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos), inv_mul_eq_div]
  have hBp_pos : 0 < B_p := Real.sqrt_pos.mpr (by positivity)
  have h1a : |⟪p, f t₁ x₁ - f t₁ x₂⟫_ℝ| ≤ η / 16 := by
    have h := (abs_real_inner_le_norm p (f t₁ x₁ - f t₁ x₂)).trans
      (mul_le_mul_of_nonneg_left hLf_lip (norm_nonneg _))
    rw [hp_norm] at h
    exact (h.trans_eq (by ring)).trans (mul_div_add_one_le hη_pos hLf_nn hdx_sp)
  have h1b : |⟪p, f t₁ x₂ - f t₂ x₂⟫_ℝ| ≤ η / 16 :=
    ((abs_real_inner_le_norm _ _).trans ((mul_le_mul
      (norm_inv_smul_le_sqrt hα_pos hMε_pos.le hdx_le) hfd (norm_nonneg _) hBp_pos.le).trans_eq
      (by ring))).trans (mul_div_add_one_le hη_pos hBp_pos.le le_rfl)
  have hdiss_e : ∀ {τ : ℝ} {z : E}, ⟪z, f τ z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2) →
      -(4 * max C_f 0 * (ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ 2)) ≤
        -⟪(4 * ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2)) • z, f τ z⟫_ℝ :=
    fun {τ z} hd ↦ by
      have h1 : (4 * ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2)) * ⟪z, f τ z⟫_ℝ ≤
          4 * max C_f 0 * (ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ 2) :=
        (mul_le_mul_of_nonneg_left
          (hd.trans (mul_le_mul_of_nonneg_right (le_max_left C_f 0) (by positivity)))
          (by positivity : 0 ≤ 4 * ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2))).trans_eq
          (by ring)
      rw [real_inner_smul_left]; linarith
  have hsplit : -⟪p + (4 * ε * Real.exp (lam * (T - t₁)) * (1 + ‖x₁‖ ^ 2)) • x₁, f t₁ x₁⟫_ℝ +
        ⟪p - (4 * ε * Real.exp (lam * (T - t₂)) * (1 + ‖x₂‖ ^ 2)) • x₂, f t₂ x₂⟫_ℝ =
      -⟪p, f t₁ x₁ - f t₁ x₂⟫_ℝ - ⟪p, f t₁ x₂ - f t₂ x₂⟫_ℝ -
        ⟪(4 * ε * Real.exp (lam * (T - t₁)) * (1 + ‖x₁‖ ^ 2)) • x₁, f t₁ x₁⟫_ℝ -
        ⟪(4 * ε * Real.exp (lam * (T - t₂)) * (1 + ‖x₂‖ ^ 2)) • x₂, f t₂ x₂⟫_ℝ := by
    rw [inner_add_left, inner_sub_left, inner_sub_right, inner_sub_right]; ring
  linarith [hsplit, hdiss_e hdiss₁, hdiss_e hdiss₂, (abs_le.mp h1a).2, (abs_le.mp h1b).2]

private theorem comparison_quad_bound {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {g : ℝ → E → (U →L[ℝ] E)} {R : ℝ → (U →L[ℝ] U)}
    {T C_g ℓ₀ M Mε θ ε lam η α Lg t₁ t₂ : ℝ} {x₁ x₂ : E}
    (hM_pos : 0 < M) (hMε_pos : 0 < Mε) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hε_pos : 0 < ε)
    (hη_pos : 0 < η) (hα_pos : 0 < α) (hℓ₀ : 0 < ℓ₀)
    (hg₁_bdd : ‖g t₁ x₁‖ ≤ C_g) (hg₂_bdd : ‖g t₂ x₂‖ ≤ C_g)
    (hR₁_symm : ∀ u w : U, ⟪R t₁ u, w⟫_ℝ = ⟪u, R t₁ w⟫_ℝ)
    (hR₁_coerc : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t₁ u⟫_ℝ)
    (hR₂_coerc : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t₂ u⟫_ℝ)
    (hLg_lip : ‖g t₁ x₂ - g t₁ x₁‖ ≤ Lg * ‖x₁ - x₂‖)
    (hψ₁_ub : ε * Real.exp (lam * (T - t₁)) * (1 + ‖x₁‖ ^ 2) ^ 2 ≤ M * (1 + ‖x₁‖ ^ 2))
    (hψ₂_ub : ε * Real.exp (lam * (T - t₂)) * (1 + ‖x₂‖ ^ 2) ^ 2 ≤ 3 * M * (1 + ‖x₂‖ ^ 2))
    (hψ₂_Mε : ε * Real.exp (lam * (T - t₂)) * (1 + ‖x₂‖ ^ 2) ^ 2 ≤ Mε)
    (hdx_le : ‖x₁ - x₂‖ ≤ Real.sqrt (2 * Mε * α))
    (hdx_g : (‖x₁ - x₂‖ ^ 2 / α) ^ 2 ≤ η * (1 - θ) * ℓ₀ / (16 * (Lg ^ 2 + 1)))
    (hgd : ‖g t₂ x₂ - g t₁ x₂‖ ^ 2 ≤ η * (1 - θ) * ℓ₀ / (16 * (2 * Mε / α + 1)))
    (hRd : ‖R t₁ - R t₂‖ ≤ η * ℓ₀ ^ 2 /
      (4 * (2 * max C_g 0 ^ 2 * (2 * Mε / α + 48 * M * Mε) + 1))) :
    let ψ₁ : ℝ := ε * Real.exp (lam * (T - t₁)) * (1 + ‖x₁‖ ^ 2) ^ 2
    let ψ₂ : ℝ := ε * Real.exp (lam * (T - t₂)) * (1 + ‖x₂‖ ^ 2) ^ 2
    let q₁ : E := α⁻¹ • (x₁ - x₂) + (4 * ε * Real.exp (lam * (T - t₁)) * (1 + ‖x₁‖ ^ 2)) • x₁
    let q₂ : E := α⁻¹ • (x₁ - x₂) - (4 * ε * Real.exp (lam * (T - t₂)) * (1 + ‖x₂‖ ^ 2)) • x₂
    let v₁_adj : U := (g t₁ x₁).adjoint q₁
    let v₂_adj : U := (g t₂ x₂).adjoint q₂;
    -3 * (η / 16) - (48 * M * max C_g 0 ^ 2 / ((1 - θ) * ℓ₀)) * (ψ₁ + ψ₂) ≤ (1 / 4 : ℝ) *
      ((1 / θ) * ⟪v₁_adj, (coerciveOperatorEquiv hℓ₀ hR₁_coerc).symm v₁_adj⟫_ℝ -
        ⟪v₂_adj, (coerciveOperatorEquiv hℓ₀ hR₂_coerc).symm v₂_adj⟫_ℝ) := by
  intro ψ₁ ψ₂ q₁ q₂ v₁_adj v₂_adj
  let p : E := α⁻¹ • (x₁ - x₂)
  let e₁ : E := (4 * ε * Real.exp (lam * (T - t₁)) * (1 + ‖x₁‖ ^ 2)) • x₁
  let e₂ : E := (4 * ε * Real.exp (lam * (T - t₂)) * (1 + ‖x₂‖ ^ 2)) • x₂
  let B_p : ℝ := Real.sqrt (2 * Mε / α)
  let Cg' : ℝ := max C_g 0
  let B_v2sq : ℝ := 2 * Cg' ^ 2 * (2 * Mε / α + 48 * M * Mε)
  have hCg'_nn : 0 ≤ Cg' := le_max_right _ _
  have hp_norm : ‖p‖ = ‖x₁ - x₂‖ / α := by
    dsimp only [p]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos), inv_mul_eq_div]
  have hBp_sq : B_p ^ 2 = 2 * Mε / α := Real.sq_sqrt (by positivity)
  have hp_le_Bp : ‖p‖ ≤ B_p := norm_inv_smul_le_sqrt hα_pos hMε_pos.le hdx_le
  have he_sq_ub : ∀ {t_i M_b : ℝ} {x_i : E}, 0 ≤ M_b →
      ε * Real.exp (lam * (T - t_i)) * (1 + ‖x_i‖ ^ 2) ^ 2 ≤ M_b * (1 + ‖x_i‖ ^ 2) →
      ‖(4 * ε * Real.exp (lam * (T - t_i)) * (1 + ‖x_i‖ ^ 2)) • x_i‖ ^ 2 ≤
        16 * M_b * (ε * Real.exp (lam * (T - t_i)) * (1 + ‖x_i‖ ^ 2) ^ 2) :=
    fun {t_i M_b x_i} _ hψi ↦ by
      let w : ℝ := ε * Real.exp (lam * (T - t_i)) * (1 + ‖x_i‖ ^ 2)
      have hw_nn : 0 ≤ w := by positivity
      have h1x_pos : 0 < 1 + ‖x_i‖ ^ 2 := by positivity
      have hw_mul : w * (1 + ‖x_i‖ ^ 2) ≤ M_b * (1 + ‖x_i‖ ^ 2) := by
        simpa only [w, sq, ← mul_assoc] using hψi
      have hw_le : w ≤ M_b := le_of_mul_le_mul_right hw_mul h1x_pos
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
      calc (4 * ε * Real.exp (lam * (T - t_i)) * (1 + ‖x_i‖ ^ 2)) ^ 2 * ‖x_i‖ ^ 2
        _ = 16 * w * (w * ‖x_i‖ ^ 2) := by dsimp only [w]; ring
        _ ≤ 16 * M_b * (w * (1 + ‖x_i‖ ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw_le (by norm_num))
              (mul_le_mul_of_nonneg_left (by linarith) hw_nn) (by positivity) (by positivity)
        _ = 16 * M_b * (ε * Real.exp (lam * (T - t_i)) * (1 + ‖x_i‖ ^ 2) ^ 2) := by
            dsimp only [w]; ring
  have he₁_sq : ‖e₁‖ ^ 2 ≤ 48 * M * ψ₁ :=
    (he_sq_ub hM_pos.le hψ₁_ub).trans (by nlinarith [show 0 ≤ ψ₁ by positivity])
  have he₂_sq : ‖e₂‖ ^ 2 ≤ 48 * M * ψ₂ :=
    (he_sq_ub (by positivity) hψ₂_ub).trans_eq (by dsimp only [ψ₂]; ring)
  have he₂_sq_Mε : ‖e₂‖ ^ 2 ≤ 48 * M * Mε :=
    he₂_sq.trans (mul_le_mul_of_nonneg_left hψ₂_Mε (by positivity))
  have hna : ∀ (A : U →L[ℝ] E) (z : E), ‖A.adjoint z‖ ≤ ‖A‖ * ‖z‖ := fun A z ↦
    (A.adjoint.le_opNorm z).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])
  have hv₂_sq : ‖v₂_adj‖ ^ 2 ≤ B_v2sq := by
    have hnv : ‖v₂_adj‖ ≤ Cg' * (B_p + ‖e₂‖) := (hna _ _).trans (mul_le_mul
      (hg₂_bdd.trans (le_max_left _ _)) ((norm_sub_le p e₂).trans (add_le_add hp_le_Bp le_rfl))
      (norm_nonneg _) hCg'_nn)
    calc ‖v₂_adj‖ ^ 2 ≤ (Cg' * (B_p + ‖e₂‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnv 2
      _ ≤ Cg' ^ 2 * (2 * (B_p ^ 2 + ‖e₂‖ ^ 2)) :=
          (mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_left sq_sum_two_le (sq_nonneg _))
      _ = 2 * Cg' ^ 2 * (2 * Mε / α + ‖e₂‖ ^ 2) := by rw [hBp_sq]; ring
      _ ≤ B_v2sq := by dsimp only [B_v2sq]; gcongr
  have hR_err : (1 / 4 : ℝ) * (ℓ₀⁻¹ ^ 2 * ‖R t₁ - R t₂‖ * ‖v₂_adj‖ ^ 2) ≤ η / 16 :=
    have hBv2_nn : 0 ≤ B_v2sq := by positivity
    calc (1 / 4 : ℝ) * (ℓ₀⁻¹ ^ 2 * ‖R t₁ - R t₂‖ * ‖v₂_adj‖ ^ 2)
      _ ≤ (1 / 4 : ℝ) * (ℓ₀⁻¹ ^ 2 * (η * ℓ₀ ^ 2 / (4 * (B_v2sq + 1))) * B_v2sq) := by gcongr
      _ = (η / 16) * (B_v2sq / (B_v2sq + 1)) := by field_simp [hℓ₀.ne']; ring
      _ ≤ η / 16 :=
          mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have hnorm_sum : ‖v₂_adj - v₁_adj‖ ≤ ‖g t₂ x₂ - g t₁ x₂‖ * B_p +
      Lg * (‖x₁ - x₂‖ ^ 2 / α) + Cg' * ‖e₂‖ + Cg' * ‖e₁‖ := by
    have hsplit_v : v₂_adj - v₁_adj = (g t₂ x₂ - g t₁ x₂).adjoint p +
        (g t₁ x₂ - g t₁ x₁).adjoint p - (g t₂ x₂).adjoint e₂ - (g t₁ x₁).adjoint e₁ := by
      dsimp only [v₂_adj, v₁_adj, q₂, q₁, p, e₂, e₁]
      simp only [map_sub, map_add, sub_apply]; abel
    have h1 := (hna (g t₂ x₂ - g t₁ x₂) p).trans
      (mul_le_mul_of_nonneg_left hp_le_Bp (norm_nonneg _))
    have h2 : ‖(g t₁ x₂ - g t₁ x₁).adjoint p‖ ≤ Lg * (‖x₁ - x₂‖ ^ 2 / α) :=
      (hna _ _).trans ((mul_le_mul_of_nonneg_right hLg_lip (norm_nonneg _)).trans_eq
        (by rw [hp_norm]; ring))
    have h3 : ‖(g t₂ x₂).adjoint e₂‖ ≤ Cg' * ‖e₂‖ := (hna (g t₂ x₂) e₂).trans
      (mul_le_mul_of_nonneg_right (hg₂_bdd.trans (le_max_left C_g 0)) (norm_nonneg _))
    have h4 : ‖(g t₁ x₁).adjoint e₁‖ ≤ Cg' * ‖e₁‖ := (hna (g t₁ x₁) e₁).trans
      (mul_le_mul_of_nonneg_right (hg₁_bdd.trans (le_max_left C_g 0)) (norm_nonneg _))
    rw [hsplit_v]
    linarith [norm_sub_le ((g t₂ x₂ - g t₁ x₂).adjoint p + (g t₁ x₂ - g t₁ x₁).adjoint p -
      (g t₂ x₂).adjoint e₂) ((g t₁ x₁).adjoint e₁),
      norm_sub_le ((g t₂ x₂ - g t₁ x₂).adjoint p + (g t₁ x₂ - g t₁ x₁).adjoint p)
        ((g t₂ x₂).adjoint e₂),
      norm_add_le ((g t₂ x₂ - g t₁ x₂).adjoint p) ((g t₁ x₂ - g t₁ x₁).adjoint p)]
  have hden_pos : 0 < (1 - θ) * ℓ₀ := mul_pos (sub_pos.mpr hθ₁) hℓ₀
  have h3a : ((Cg' * ‖e₂‖) ^ 2 + (Cg' * ‖e₁‖) ^ 2) / ((1 - θ) * ℓ₀) ≤
      (48 * M * Cg' ^ 2 / ((1 - θ) * ℓ₀)) * (ψ₁ + ψ₂) :=
    calc ((Cg' * ‖e₂‖) ^ 2 + (Cg' * ‖e₁‖) ^ 2) / ((1 - θ) * ℓ₀)
      _ = Cg' ^ 2 * (‖e₂‖ ^ 2 + ‖e₁‖ ^ 2) / ((1 - θ) * ℓ₀) := by ring
      _ ≤ Cg' ^ 2 * (48 * M * ψ₂ + 48 * M * ψ₁) / ((1 - θ) * ℓ₀) := by gcongr
      _ = (48 * M * Cg' ^ 2 / ((1 - θ) * ℓ₀)) * (ψ₁ + ψ₂) := by ring
  have h3b : (Lg * (‖x₁ - x₂‖ ^ 2 / α)) ^ 2 / ((1 - θ) * ℓ₀) ≤ η / 16 :=
    (div_mul_add_one_le (a := (‖x₁ - x₂‖ ^ 2 / α) ^ 2) (b := (1 - θ) * ℓ₀) (d := η)
      (c := Lg ^ 2) hden_pos (sq_nonneg _) hη_pos (hdx_g.trans_eq (by ring))).trans_eq' (by ring)
  have h3c : (‖g t₂ x₂ - g t₁ x₂‖ * B_p) ^ 2 / ((1 - θ) * ℓ₀) ≤ η / 16 := by
    rw [mul_pow, hBp_sq]
    exact div_mul_add_one_le (a := ‖g t₂ x₂ - g t₁ x₂‖ ^ 2) (b := (1 - θ) * ℓ₀) (d := η)
      (c := 2 * Mε / α) hden_pos (by positivity) hη_pos (hgd.trans_eq (by ring))
  have hv_diff_sq : (1 / (4 * (1 - θ) * ℓ₀)) * ‖v₂_adj - v₁_adj‖ ^ 2 ≤
      2 * (η / 16) + (48 * M * Cg' ^ 2 / ((1 - θ) * ℓ₀)) * (ψ₁ + ψ₂) := by
    have h4 := div_le_div_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2).trans sq_sum_four_le)
      (by positivity : 0 ≤ 4 * (1 - θ) * ℓ₀)
    have hsplit : (4 * ((‖g t₂ x₂ - g t₁ x₂‖ * B_p) ^ 2 + (Lg * (‖x₁ - x₂‖ ^ 2 / α)) ^ 2 +
          (Cg' * ‖e₂‖) ^ 2 + (Cg' * ‖e₁‖) ^ 2)) / (4 * (1 - θ) * ℓ₀) =
        (‖g t₂ x₂ - g t₁ x₂‖ * B_p) ^ 2 / ((1 - θ) * ℓ₀) +
        (Lg * (‖x₁ - x₂‖ ^ 2 / α)) ^ 2 / ((1 - θ) * ℓ₀) +
        ((Cg' * ‖e₂‖) ^ 2 + (Cg' * ‖e₁‖) ^ 2) / ((1 - θ) * ℓ₀) := by
      field_simp [(sub_pos.mpr hθ₁).ne', hℓ₀.ne']; ring
    rw [show (1 / (4 * (1 - θ) * ℓ₀)) * ‖v₂_adj - v₁_adj‖ ^ 2 =
      ‖v₂_adj - v₁_adj‖ ^ 2 / (4 * (1 - θ) * ℓ₀) by ring]
    linarith
  have h1 := mul_le_mul_of_nonneg_left (inv_coercive_diff_lower_bound hℓ₀ hθ₀ hθ₁ hR₁_symm
    hR₁_coerc hR₂_coerc v₁_adj v₂_adj) (by positivity : 0 ≤ (1 / 4 : ℝ))
  have h2 : (1 / 4 : ℝ) * (-(1 / ((1 - θ) * ℓ₀)) * ‖v₂_adj - v₁_adj‖ ^ 2 -
      ℓ₀⁻¹ ^ 2 * ‖R t₁ - R t₂‖ * ‖v₂_adj‖ ^ 2) =
      -((1 / (4 * (1 - θ) * ℓ₀)) * ‖v₂_adj - v₁_adj‖ ^ 2) -
      (1 / 4 : ℝ) * (ℓ₀⁻¹ ^ 2 * ‖R t₁ - R t₂‖ * ‖v₂_adj‖ ^ 2) := by
    field_simp [(sub_pos.mpr hθ₁).ne', hℓ₀.ne']
  linarith

private theorem comparison_sub_sup_step {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {T C_f C_g ℓ₀ M Mε θ γ ε lam η α β Lf Lg t₁ t₂ : ℝ} {x₁ x₂ : E}
    (hM_pos : 0 < M) (hMε_pos : 0 < Mε) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hγ_pos : 0 < γ)
    (hε_pos : 0 < ε)
    (hlam_eq : lam = 4 * max C_f 0 + 48 * M * max C_g 0 ^ 2 / ((1 - θ) * ℓ₀) + 1)
    (hη_pos : 0 < η) (hα_pos : 0 < α) (hβ_pos : 0 < β) (hℓ₀ : 0 < ℓ₀) (hLf_nn : 0 ≤ Lf)
    (ht₁_Ioo : t₁ ∈ Ioo 0 T) (ht₂_Ioo : t₂ ∈ Ioo 0 T)
    (hsub_ineq : -deriv (fun τ ↦ θ⁻¹ * comparisonBarrier γ ε lam T η α β t₂ x₂ τ x₁) t₁ +
        hjbHamiltonian f g c R t₁ x₁
          (gradient (fun z ↦ θ⁻¹ * comparisonBarrier γ ε lam T η α β t₂ x₂ t₁ z) x₁) ≤ 0)
    (hsup_ineq : 0 ≤ -deriv (fun τ ↦ -comparisonBarrier γ ε lam T 0 α β t₁ x₁ τ x₂) t₂ +
        hjbHamiltonian f g c R t₂ x₂
          (gradient (fun z ↦ -comparisonBarrier γ ε lam T 0 α β t₁ x₁ t₂ z) x₂))
    (hdiss₁ : ⟪x₁, f t₁ x₁⟫_ℝ ≤ C_f * (1 + ‖x₁‖ ^ 2))
    (hdiss₂ : ⟪x₂, f t₂ x₂⟫_ℝ ≤ C_f * (1 + ‖x₂‖ ^ 2))
    (hg₁_bdd : ‖g t₁ x₁‖ ≤ C_g) (hg₂_bdd : ‖g t₂ x₂‖ ≤ C_g) (hc₁_nn : 0 ≤ c t₁ x₁)
    (hR₁_symm : ∀ u w : U, ⟪R t₁ u, w⟫_ℝ = ⟪u, R t₁ w⟫_ℝ)
    (hR₂_symm : ∀ u w : U, ⟪R t₂ u, w⟫_ℝ = ⟪u, R t₂ w⟫_ℝ)
    (hR₁_coerc : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t₁ u⟫_ℝ)
    (hR₂_coerc : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t₂ u⟫_ℝ)
    (hLf_lip : ‖f t₁ x₁ - f t₁ x₂‖ ≤ Lf * ‖x₁ - x₂‖)
    (hLg_lip : ‖g t₁ x₂ - g t₁ x₁‖ ≤ Lg * ‖x₁ - x₂‖)
    (hψ₁_ub : ε * Real.exp (lam * (T - t₁)) * (1 + ‖x₁‖ ^ 2) ^ 2 ≤ M * (1 + ‖x₁‖ ^ 2))
    (hψ₂_ub : ε * Real.exp (lam * (T - t₂)) * (1 + ‖x₂‖ ^ 2) ^ 2 ≤ 3 * M * (1 + ‖x₂‖ ^ 2))
    (hψ₂_Mε : ε * Real.exp (lam * (T - t₂)) * (1 + ‖x₂‖ ^ 2) ^ 2 ≤ Mε)
    (hdx_le : ‖x₁ - x₂‖ ≤ Real.sqrt (2 * Mε * α))
    (hdx_sp : ‖x₁ - x₂‖ ^ 2 / α ≤ η / (16 * (Lf + 1)))
    (hdx_g : (‖x₁ - x₂‖ ^ 2 / α) ^ 2 ≤ η * (1 - θ) * ℓ₀ / (16 * (Lg ^ 2 + 1)))
    (hfd : ‖f t₁ x₂ - f t₂ x₂‖ ≤ η / (16 * (Real.sqrt (2 * Mε / α) + 1)))
    (hcd : |c t₁ x₁ - c t₂ x₂| ≤ η / 16)
    (hgd : ‖g t₂ x₂ - g t₁ x₂‖ ^ 2 ≤ η * (1 - θ) * ℓ₀ / (16 * (2 * Mε / α + 1)))
    (hRd : ‖R t₁ - R t₂‖ ≤ η * ℓ₀ ^ 2 /
      (4 * (2 * max C_g 0 ^ 2 * (2 * Mε / α + 48 * M * Mε) + 1))) :
    False := by
  let ψ_exp : ℝ → E → ℝ := fun τ z ↦ ε * Real.exp (lam * (T - τ)) * (1 + ‖z‖ ^ 2) ^ 2
  let q₁ : E := α⁻¹ • (x₁ - x₂) + (4 * ε * Real.exp (lam * (T - t₁)) * (1 + ‖x₁‖ ^ 2)) • x₁
  let q₂ : E := α⁻¹ • (x₁ - x₂) - (4 * ε * Real.exp (lam * (T - t₂)) * (1 + ‖x₂‖ ^ 2)) • x₂
  have hgrad_φ₁ : gradient (fun z ↦ θ⁻¹ * comparisonBarrier γ ε lam T η α β t₂ x₂ t₁ z) x₁ =
      θ⁻¹ • q₁ := by
    change gradient (θ⁻¹ • comparisonBarrier γ ε lam T η α β t₂ x₂ t₁) x₁ = θ⁻¹ • q₁
    rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
      comparisonBarrier_gradient_space hα_pos.ne' x₂ x₁]
  have hgrad_φ₂ : gradient (fun z ↦ -comparisonBarrier γ ε lam T 0 α β t₁ x₁ t₂ z) x₂ = q₂ := by
    change gradient (-comparisonBarrier γ ε lam T 0 α β t₁ x₁ t₂) x₂ = q₂
    rw [TauCeti.gradient_neg, comparisonBarrier_gradient_space hα_pos.ne' x₁ x₂]
    dsimp only [q₂]; rw [show x₂ - x₁ = -(x₁ - x₂) by abel, smul_neg, neg_add_rev]; abel
  have hdt_φ₁ : deriv (fun τ ↦ θ⁻¹ * comparisonBarrier γ ε lam T η α β t₂ x₂ τ x₁) t₁ =
      θ⁻¹ * (-γ / t₁ ^ 2 - lam * ψ_exp t₁ x₁ - η + (t₁ - t₂) / β) :=
    ((comparisonBarrier_hasDerivAt_time ht₁_Ioo.1.ne' hβ_pos.ne' x₂ x₁).const_mul θ⁻¹).deriv
  have hdt_φ₂ : deriv (fun τ ↦ -comparisonBarrier γ ε lam T 0 α β t₁ x₁ τ x₂) t₂ =
      -(-γ / t₂ ^ 2 - lam * ψ_exp t₂ x₂ - (t₁ - t₂) / β) := by
    rw [show (fun τ ↦ -comparisonBarrier γ ε lam T 0 α β t₁ x₁ τ x₂) =
        -(fun τ ↦ comparisonBarrier γ ε lam T 0 α β t₁ x₁ τ x₂) from rfl,
      (comparisonBarrier_hasDerivAt_time ht₂_Ioo.1.ne' hβ_pos.ne' x₁ x₂).neg.deriv]
    dsimp only [ψ_exp]; ring
  rw [hdt_φ₁, hgrad_φ₁, hjbHamiltonian_eq_quadratic_closed_form f g c R x₁ (θ⁻¹ • q₁)
    hR₁_symm hℓ₀ hR₁_coerc] at hsub_ineq
  rw [hdt_φ₂, hgrad_φ₂, hjbHamiltonian_eq_quadratic_closed_form f g c R x₂ q₂
    hR₂_symm hℓ₀ hR₂_coerc] at hsup_ineq
  have hsub_θ : -(-γ / t₁ ^ 2 - lam * ψ_exp t₁ x₁ - η + (t₁ - t₂) / β) -
      ⟪q₁, f t₁ x₁⟫_ℝ - θ * c t₁ x₁ +
      (1 / 4 : ℝ) * ((1 / θ) * ⟪(g t₁ x₁).adjoint q₁,
        (coerciveOperatorEquiv hℓ₀ hR₁_coerc).symm ((g t₁ x₁).adjoint q₁)⟫_ℝ) ≤ 0 := by
    have hmul := (mul_le_mul_of_nonneg_left hsub_ineq hθ₀.le).trans_eq (mul_zero _)
    have hinner_f : θ * ⟪θ⁻¹ • q₁, f t₁ x₁⟫_ℝ = ⟪q₁, f t₁ x₁⟫_ℝ := by
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hθ₀.ne', one_mul]
    have hinner_S : θ * ((1 / 4 : ℝ) * ⟪(g t₁ x₁).adjoint (θ⁻¹ • q₁),
        (coerciveOperatorEquiv hℓ₀ hR₁_coerc).symm ((g t₁ x₁).adjoint (θ⁻¹ • q₁))⟫_ℝ) =
        (1 / 4 : ℝ) * ((1 / θ) * ⟪(g t₁ x₁).adjoint q₁,
          (coerciveOperatorEquiv hℓ₀ hR₁_coerc).symm ((g t₁ x₁).adjoint q₁)⟫_ℝ) := by
      rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right]; field_simp [hθ₀.ne']
    have h1 : θ * (-(θ⁻¹ * (-γ / t₁ ^ 2 - lam * ψ_exp t₁ x₁ - η + (t₁ - t₂) / β))) =
        -(-γ / t₁ ^ 2 - lam * ψ_exp t₁ x₁ - η + (t₁ - t₂) / β) := by field_simp [hθ₀.ne']
    linarith [hmul, hinner_f, hinner_S, h1]
  have hcomb : γ / t₁ ^ 2 + γ / t₂ ^ 2 + lam * ψ_exp t₁ x₁ + lam * ψ_exp t₂ x₂ + η +
      (-⟪q₁, f t₁ x₁⟫_ℝ + ⟪q₂, f t₂ x₂⟫_ℝ) + (c t₂ x₂ - θ * c t₁ x₁) +
      (1 / 4 : ℝ) * ((1 / θ) * ⟪(g t₁ x₁).adjoint q₁,
        (coerciveOperatorEquiv hℓ₀ hR₁_coerc).symm ((g t₁ x₁).adjoint q₁)⟫_ℝ -
        ⟪(g t₂ x₂).adjoint q₂,
        (coerciveOperatorEquiv hℓ₀ hR₂_coerc).symm ((g t₂ x₂).adjoint q₂)⟫_ℝ) ≤ 0 :=
    le_of_eq_of_le (by ring)
      ((add_le_add hsub_θ (neg_nonpos.mpr hsup_ineq)).trans_eq (add_zero _))
  have hdrift := comparison_drift_bound (T := T) (lam := lam) hMε_pos hε_pos hη_pos hα_pos hLf_nn
    hdiss₁ hdiss₂ hLf_lip hdx_le hdx_sp hfd
  have hquad := comparison_quad_bound hM_pos hMε_pos hθ₀ hθ₁ hε_pos hη_pos hα_pos hℓ₀
    hg₁_bdd hg₂_bdd hR₁_symm hR₁_coerc hR₂_coerc hLg_lip hψ₁_ub hψ₂_ub hψ₂_Mε hdx_le hdx_g hgd
    hRd
  have hc_diff : -(η / 16) ≤ c t₂ x₂ - θ * c t₁ x₁ := by
    have := mul_nonneg (sub_pos.mpr hθ₁).le hc₁_nn; linarith [(abs_le.mp hcd).2]
  have hlam_split : lam * ψ_exp t₁ x₁ + lam * ψ_exp t₂ x₂ =
      4 * max C_f 0 * ψ_exp t₁ x₁ + 4 * max C_f 0 * ψ_exp t₂ x₂ +
        (48 * M * max C_g 0 ^ 2 / ((1 - θ) * ℓ₀)) * (ψ_exp t₁ x₁ + ψ_exp t₂ x₂) +
        (ψ_exp t₁ x₁ + ψ_exp t₂ x₂) := by
    rw [hlam_eq]; ring
  dsimp only [ψ_exp, q₁, q₂] at hcomb hlam_split
  linarith [hcomb, hdrift, hquad, hc_diff, hlam_split, hη_pos,
    show 0 ≤ γ / t₁ ^ 2 by positivity, show 0 ≤ γ / t₂ ^ 2 by positivity,
    show 0 ≤ ε * Real.exp (lam * (T - t₁)) * (1 + ‖x₁‖ ^ 2) ^ 2 +
      ε * Real.exp (lam * (T - t₂)) * (1 + ‖x₂‖ ^ 2) ^ 2 by positivity]

end ComparisonHelpers

private theorem isCompact_uniformContinuousOn_eps {X F : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace F] {K : Set X} (hK : IsCompact K) {φ : X → F} (hφ : ContinuousOn φ K)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ a ∈ K, ∀ b ∈ K, dist a b < δ → dist (φ a) (φ b) < r :=
  Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hφ) r hr

section ComparisonTheorem

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [ProperSpace E] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private theorem terminalHJB_comparison_core
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {T C_f C_g ℓ₀ M t₀ : ℝ} {x₀ : E} {v₁ v₂ : ℝ → E → ℝ}
    (hT_pos : 0 < T) (hM_pos : 0 < M) (ht₀ : t₀ ∈ Ioo 0 T)
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hlip_f : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip_g : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖g t z₁ - g t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hdiss_f : ∀ t ∈ Icc 0 T, ∀ z : E, ⟪z, f t z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
    (hg_bdd : ∀ t ∈ Icc 0 T, ∀ z : E, ‖g t z‖ ≤ C_g)
    (hc_nn : ∀ t ∈ Icc 0 T, ∀ z : E, 0 ≤ c t z)
    (hR_symm : ∀ t ∈ Icc 0 T, ∀ u w : U, ⟪R t u, w⟫_ℝ = ⟪u, R t w⟫_ℝ)
    (hℓ₀ : 0 < ℓ₀) (hR_coerc : ∀ t ∈ Icc 0 T, ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t u⟫_ℝ)
    (hv₁_cont : ContinuousOn (Function.uncurry v₁) (Icc 0 T ×ˢ Set.univ))
    (hv₁_sub : IsHJBSubsolutionOn (hjbHamiltonian f g c R) (Ioo 0 T) Set.univ v₁)
    (hv₁_bdd : ∀ t ∈ Icc 0 T, ∀ x : E, 0 ≤ v₁ t x ∧ v₁ t x ≤ M * (1 + ‖x‖ ^ 2))
    (hv₂_cont : ContinuousOn (Function.uncurry v₂) (Icc 0 T ×ˢ Set.univ))
    (hv₂_sup : IsHJBSupersolutionOn (hjbHamiltonian f g c R) (Ioo 0 T) Set.univ v₂)
    (hv₂_nn : ∀ t ∈ Icc 0 T, ∀ x : E, 0 ≤ v₂ t x)
    (hterm_v : ∀ x : E, v₁ T x ≤ v₂ T x) (hv_lt₀ : v₂ t₀ x₀ < v₁ t₀ x₀) : False := by
  have hT : 0 ≤ T := hT_pos.le
  have hv₁_0_pos : 0 < v₁ t₀ x₀ :=
    lt_of_le_of_lt (hv₂_nn t₀ (Ioo_subset_Icc_self ht₀) x₀) hv_lt₀
  let gap : ℝ := v₁ t₀ x₀ - v₂ t₀ x₀
  have hgap_pos : 0 < gap := sub_pos.mpr hv_lt₀
  have hgap_le : gap ≤ v₁ t₀ x₀ := sub_le_self _ (hv₂_nn t₀ (Ioo_subset_Icc_self ht₀) x₀)
  let θ : ℝ := 1 - gap / (2 * v₁ t₀ x₀)
  have hθ_pos : 0 < θ := by
    have : gap / (2 * v₁ t₀ x₀) ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      ((mul_le_mul_of_nonneg_right hgap_le zero_le_two).trans_eq (by ring))
    dsimp only [θ]; linarith
  have hθ_lt_one : θ < 1 := by
    have : 0 < gap / (2 * v₁ t₀ x₀) := by positivity
    dsimp only [θ]; linarith
  let δ₀ : ℝ := θ * v₁ t₀ x₀ - v₂ t₀ x₀
  have hδ₀_pos : 0 < δ₀ := by
    rw [show δ₀ = gap / 2 by dsimp only [δ₀, θ, gap]; field_simp [hv₁_0_pos.ne']; ring]
    positivity
  let lam : ℝ := 4 * max C_f 0 + 48 * M * max C_g 0 ^ 2 / ((1 - θ) * ℓ₀) + 1
  have hlam_pos : 0 < lam := by
    have : 0 < (1 - θ) * ℓ₀ := mul_pos (sub_pos.mpr hθ_lt_one) hℓ₀
    dsimp only [lam]; positivity
  let γ : ℝ := δ₀ * t₀ / 16
  have hγ_pos : 0 < γ := div_pos (mul_pos hδ₀_pos ht₀.1) (by norm_num)
  let η : ℝ := δ₀ / (8 * T)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  let ε : ℝ := δ₀ / (8 * Real.exp (lam * T) * (1 + ‖x₀‖ ^ 2) ^ 2)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  let R_ε : ℝ := max ‖x₀‖ (Real.sqrt (2 * M / ε))
  let M_ε : ℝ := M * (1 + R_ε ^ 2)
  have hMε_pos : 0 < M_ε := by dsimp only [M_ε]; positivity
  let t_min : ℝ := min (t₀ / 2) (γ / (2 * M * (1 + R_ε ^ 2)))
  have htmin_pos : 0 < t_min := lt_min (half_pos ht₀.1) (by positivity)
  have htmin_le_t₀ : t_min ≤ t₀ := (min_le_left _ _).trans (half_lt_self ht₀.1).le
  have htmin_le_T : t_min ≤ T := htmin_le_t₀.trans ht₀.2.le
  let K_ε : Set (ℝ × E) := Icc t_min T ×ˢ Metric.closedBall (0 : E) R_ε
  have hK_sub : K_ε ⊆ Icc 0 T ×ˢ Set.univ := fun _ hp ↦
    ⟨⟨htmin_pos.le.trans hp.1.1, hp.1.2⟩, mem_univ _⟩
  have hK_comp : IsCompact K_ε := isCompact_Icc.prod (isCompact_closedBall 0 R_ε)
  have ht₀x₀_K : (t₀, x₀) ∈ K_ε :=
    ⟨⟨htmin_le_t₀, ht₀.2.le⟩, mem_closedBall_zero_iff.mpr (le_max_left _ _)⟩
  obtain ⟨Lf, hLf_nn, hLf_ball⟩ := hlip_f R_ε
  obtain ⟨Lg, _, hLg_ball⟩ := hlip_g R_ε
  let ψ_exp : ℝ × E → ℝ := fun q ↦ ε * Real.exp (lam * (T - q.1)) * (1 + ‖q.2‖ ^ 2) ^ 2
  have hψ_cont : Continuous ψ_exp :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_fst)))).mul
      ((continuous_const.add ((continuous_norm.comp continuous_snd).pow 2)).pow 2)
  have hinv_cont : ContinuousOn (fun q : ℝ × E ↦ γ / q.1) K_ε :=
    continuousOn_const.div continuousOn_fst fun _ hq ↦ (htmin_pos.trans_le hq.1.1).ne'
  let μ_x_target : ℝ := min (η / (16 * (Lf + 1)))
    (Real.sqrt (η * (1 - θ) * ℓ₀ / (16 * (Lg ^ 2 + 1))))
  have hμx_pos : 0 < μ_x_target := lt_min (by positivity)
    (Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos hη_pos (sub_pos.mpr hθ_lt_one)) hℓ₀)
      (by positivity)))
  obtain ⟨δ_u1, hδu1_pos, hδu1⟩ :=
    isCompact_uniformContinuousOn_eps hK_comp (hv₁_cont.mono hK_sub) (by positivity : 0 < δ₀ / 8)
  obtain ⟨δ_u2, hδu2_pos, hδu2⟩ := isCompact_uniformContinuousOn_eps hK_comp (hv₂_cont.mono hK_sub)
    (lt_min (by positivity) (by positivity) : 0 < min (δ₀ / 8) (μ_x_target / 6))
  obtain ⟨δ_inv, hδinv_pos, hδinv⟩ :=
    isCompact_uniformContinuousOn_eps hK_comp hinv_cont (by positivity : 0 < μ_x_target / 6)
  obtain ⟨δ_ψ, hδψ_pos, hδψ⟩ := isCompact_uniformContinuousOn_eps hK_comp hψ_cont.continuousOn
    (by positivity : 0 < μ_x_target / 6)
  obtain ⟨δ_c, hδc_pos, hδc⟩ :=
    isCompact_uniformContinuousOn_eps hK_comp hc_cont.continuousOn (by positivity : 0 < η / 16)
  let δ_α : ℝ := min δ_u1 (min δ_u2 (min δ_inv (min δ_ψ δ_c)))
  have hδα_pos : 0 < δ_α :=
    lt_min hδu1_pos (lt_min hδu2_pos (lt_min hδinv_pos (lt_min hδψ_pos hδc_pos)))
  let α : ℝ := min (1 / (4 * M_ε)) (δ_α ^ 2 / (4 * M_ε))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hsqrt_2Mεα_lt : Real.sqrt (2 * M_ε * α) < δ_α :=
    sqrt_two_mul_lt hδα_pos hMε_pos (min_le_right _ _)
  let B_p : ℝ := Real.sqrt (2 * M_ε / α)
  let B_v2sq : ℝ := 2 * max C_g 0 ^ 2 * (2 * M_ε / α + 48 * M * M_ε)
  have hBp_pos : 0 < B_p := Real.sqrt_pos.mpr (by positivity)
  have hBv2_nn : 0 ≤ B_v2sq := by positivity
  obtain ⟨δ_f, hδf_pos, hδf⟩ := isCompact_uniformContinuousOn_eps hK_comp hf_cont.continuousOn
    (by positivity : 0 < η / (16 * (B_p + 1)))
  obtain ⟨δ_g, hδg_pos, hδg⟩ := isCompact_uniformContinuousOn_eps hK_comp hg_cont.continuousOn
    (Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos hη_pos (sub_pos.mpr hθ_lt_one)) hℓ₀)
      (by positivity : 0 < 16 * (2 * M_ε / α + 1))))
  obtain ⟨δ_R, hδR_pos, hδR⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := t_min) (b := T)).uniformContinuousOn_of_continuous hR_cont.continuousOn)
    (η * ℓ₀ ^ 2 / (4 * (B_v2sq + 1))) (by positivity)
  let δ_β : ℝ := min δ_f (min δ_g δ_R)
  have hδβ_pos : 0 < δ_β := lt_min hδf_pos (lt_min hδg_pos hδR_pos)
  let β : ℝ := min α (δ_β ^ 2 / (4 * M_ε))
  have hβ_pos : 0 < β := lt_min hα_pos (by positivity)
  have hsqrt_2Mεβ_lt : Real.sqrt (2 * M_ε * β) < δ_β :=
    sqrt_two_mul_lt hδβ_pos hMε_pos (min_le_right _ _)
  let Φ : (ℝ × E) × (ℝ × E) → ℝ := fun q ↦
    θ * v₁ q.1.1 q.1.2 - v₂ q.2.1 q.2.2 - γ / q.1.1 - γ / q.2.1 -
      ψ_exp q.1 - ψ_exp q.2 - η * (T - q.1.1) -
      ‖q.1.2 - q.2.2‖ ^ 2 / (2 * α) - (q.1.1 - q.2.1) ^ 2 / (2 * β)
  have hΦ_t₀ : δ₀ / 2 ≤ Φ ((t₀, x₀), (t₀, x₀)) := by
    have hexp_le : Real.exp (lam * (T - t₀)) ≤ Real.exp (lam * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self T ht₀.1.le) hlam_pos.le)
    have hψ₀ : ψ_exp (t₀, x₀) ≤ δ₀ / 8 := by
      have h1 : ψ_exp (t₀, x₀) ≤ ε * Real.exp (lam * T) * (1 + ‖x₀‖ ^ 2) ^ 2 := by
        dsimp only [ψ_exp]; gcongr
      exact h1.trans_eq (by
        dsimp only [ε]
        field_simp [(Real.exp_pos _).ne', (show (0 : ℝ) < 1 + ‖x₀‖ ^ 2 by positivity).ne'])
    have hγ₀ : γ / t₀ = δ₀ / 16 := by dsimp only [γ]; field_simp [ht₀.1.ne']
    have hη₀ : η * (T - t₀) ≤ δ₀ / 8 :=
      (mul_le_mul_of_nonneg_left (sub_le_self T ht₀.1.le) hη_pos.le).trans_eq
        (by dsimp only [η]; field_simp [hT_pos.ne'])
    dsimp only [Φ]
    rw [sub_self, norm_zero, sq, zero_mul, zero_div, sub_self, sq, zero_mul, zero_div, sub_zero,
      sub_zero, show θ * v₁ t₀ x₀ - v₂ t₀ x₀ = δ₀ from rfl, hγ₀]
    linarith only [hψ₀, hη₀]
  have hΦ_cont : ContinuousOn Φ (K_ε ×ˢ K_ε) := by
    have hu1' : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ θ * v₁ q.1.1 q.1.2) (K_ε ×ˢ K_ε) :=
      continuousOn_const.mul ((hv₁_cont.mono hK_sub).comp continuousOn_fst fun _ hq ↦ hq.1)
    have hu2' : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ v₂ q.2.1 q.2.2) (K_ε ×ˢ K_ε) :=
      (hv₂_cont.mono hK_sub).comp continuousOn_snd fun _ hq ↦ hq.2
    have hrest : Continuous (fun q : (ℝ × E) × (ℝ × E) ↦
        ψ_exp q.1 + ψ_exp q.2 + η * (T - q.1.1) +
          ‖q.1.2 - q.2.2‖ ^ 2 / (2 * α) + (q.1.1 - q.2.1) ^ 2 / (2 * β)) :=
      ((((hψ_cont.comp continuous_fst).add (hψ_cont.comp continuous_snd)).add
        (continuous_const.mul (continuous_const.sub (continuous_fst.comp continuous_fst)))).add
        ((((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).norm.pow
          2).div_const _)).add
        ((((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).pow
          2).div_const _)
    exact ((((hu1'.sub hu2').sub (hinv_cont.comp continuousOn_fst fun _ hq ↦ hq.1)).sub
      (hinv_cont.comp continuousOn_snd fun _ hq ↦ hq.2)).sub hrest.continuousOn).congr
      fun _ _ ↦ by dsimp only [Φ, Pi.sub_apply, Function.comp_apply]; ring
  obtain ⟨⟨⟨t₁, x₁⟩, ⟨t₂, x₂⟩⟩, hmax_mem, hmax_on⟩ :=
    (hK_comp.prod hK_comp).exists_isMaxOn ⟨((t₀, x₀), (t₀, x₀)), ⟨ht₀x₀_K, ht₀x₀_K⟩⟩ hΦ_cont
  have hΦ_max_ge : δ₀ / 2 ≤ Φ ((t₁, x₁), (t₂, x₂)) := hΦ_t₀.trans (hmax_on ⟨ht₀x₀_K, ht₀x₀_K⟩)
  have ht₁_Icc : t₁ ∈ Icc 0 T := ⟨htmin_pos.le.trans hmax_mem.1.1.1, hmax_mem.1.1.2⟩
  have ht₂_Icc : t₂ ∈ Icc 0 T := ⟨htmin_pos.le.trans hmax_mem.2.1.1, hmax_mem.2.1.2⟩
  have hΦ_global : ∀ (t s : ℝ) (x y : E), t ∈ Ioc 0 T → s ∈ Ioc 0 T →
      Φ ((t, x), (s, y)) ≤ Φ ((t₁, x₁), (t₂, x₂)) := fun t s x y ht hs ↦ by
    by_cases hmem : ((t, x), (s, y)) ∈ K_ε ×ˢ K_ε
    · exact hmax_on hmem
    · exact (comparison_outside_compact_lt hM_pos hθ_lt_one
        (hv₁_bdd t ⟨ht.1.le, ht.2⟩ x) (hv₂_nn s ⟨hs.1.le, hs.2⟩ y) hγ_pos hε_pos hlam_pos
        hη_pos hα_pos hβ_pos hδ₀_pos (min_le_right _ _) (le_max_right _ _) ht hs hmem).le.trans
        hΦ_max_ge
  have hmax_vv : θ * v₁ t₁ x₁ - v₂ t₂ x₂ ≤ M * (1 + ‖x₁‖ ^ 2) := by
    have := mul_le_of_le_one_left (hv₁_bdd t₁ ht₁_Icc x₁).1 hθ_lt_one.le
    linarith only [this, (hv₁_bdd t₁ ht₁_Icc x₁).2, hv₂_nn t₂ ht₂_Icc x₂]
  have hx₁_le_Rε : ‖x₁‖ ≤ R_ε := mem_closedBall_zero_iff.mp hmax_mem.1.2
  have hM_x₁_le : M * (1 + ‖x₁‖ ^ 2) ≤ M_ε := by
    have h1 : 1 + ‖x₁‖ ^ 2 ≤ 1 + R_ε ^ 2 :=
      add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hx₁_le_Rε 2) 1
    exact mul_le_mul_of_nonneg_left h1 hM_pos.le
  have ht₁_pos : 0 < t₁ := htmin_pos.trans_le hmax_mem.1.1.1
  have ht₂_pos : 0 < t₂ := htmin_pos.trans_le hmax_mem.2.1.1
  have hψ1_nn : 0 ≤ ψ_exp (t₁, x₁) := by dsimp only [ψ_exp]; positivity
  have hψ2_nn : 0 ≤ ψ_exp (t₂, x₂) := by dsimp only [ψ_exp]; positivity
  have hη1_nn : 0 ≤ η * (T - t₁) := mul_nonneg hη_pos.le (sub_nonneg.mpr hmax_mem.1.1.2)
  have hγ1_nn : 0 ≤ γ / t₁ := div_nonneg hγ_pos.le ht₁_pos.le
  have hγ2_nn : 0 ≤ γ / t₂ := div_nonneg hγ_pos.le ht₂_pos.le
  have hdx_nn : 0 ≤ ‖x₁ - x₂‖ ^ 2 / (2 * α) := by positivity
  have hdt_nn : 0 ≤ (t₁ - t₂) ^ 2 / (2 * β) := by positivity
  have hsum_ub_x₁ : γ / t₁ + γ / t₂ + ψ_exp (t₁, x₁) + ψ_exp (t₂, x₂) + η * (T - t₁) +
      ‖x₁ - x₂‖ ^ 2 / (2 * α) + (t₁ - t₂) ^ 2 / (2 * β) ≤ M * (1 + ‖x₁‖ ^ 2) := by
    dsimp only [Φ] at hΦ_max_ge; linarith only [hΦ_max_ge, hδ₀_pos, hmax_vv]
  have hsum_ub : γ / t₁ + γ / t₂ + ψ_exp (t₁, x₁) + ψ_exp (t₂, x₂) + η * (T - t₁) +
      ‖x₁ - x₂‖ ^ 2 / (2 * α) + (t₁ - t₂) ^ 2 / (2 * β) ≤ M_ε := hsum_ub_x₁.trans hM_x₁_le
  have hψ1_ub : ψ_exp (t₁, x₁) ≤ M * (1 + ‖x₁‖ ^ 2) := by
    linarith only [hsum_ub_x₁, hγ1_nn, hγ2_nn, hψ2_nn, hη1_nn, hdx_nn, hdt_nn]
  have hψ2_x1 : ψ_exp (t₂, x₂) ≤ M * (1 + ‖x₁‖ ^ 2) := by
    linarith only [hsum_ub_x₁, hγ1_nn, hγ2_nn, hψ1_nn, hη1_nn, hdx_nn, hdt_nn]
  have hψ2_Mε : ψ_exp (t₂, x₂) ≤ M_ε := hψ2_x1.trans hM_x₁_le
  have hdx_le : ‖x₁ - x₂‖ ≤ Real.sqrt (2 * M_ε * α) := by
    have h1 : ‖x₁ - x₂‖ ^ 2 / (2 * α) ≤ M_ε := by
      linarith only [hsum_ub, hγ1_nn, hγ2_nn, hψ1_nn, hψ2_nn, hη1_nn, hdt_nn]
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith only [(div_le_iff₀ (by positivity : 0 < 2 * α)).mp h1])
  have hdx_le_one : ‖x₁ - x₂‖ ≤ 1 := by
    have h1 : 2 * M_ε * α ≤ 1 := (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      (by field_simp [hMε_pos.ne']; norm_num)
    exact hdx_le.trans ((Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one)
  have hψ2_ub : ψ_exp (t₂, x₂) ≤ 3 * M * (1 + ‖x₂‖ ^ 2) := by
    have hn : ‖x₁‖ ≤ 1 + ‖x₂‖ := by
      calc ‖x₁‖ = ‖(x₁ - x₂) + x₂‖ := by rw [sub_add_cancel]
        _ ≤ ‖x₁ - x₂‖ + ‖x₂‖ := norm_add_le _ _
        _ ≤ 1 + ‖x₂‖ := add_le_add_left hdx_le_one _
    have hsq : ‖x₁‖ ^ 2 ≤ (1 + ‖x₂‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h1x₁_3x₂ : 1 + ‖x₁‖ ^ 2 ≤ 3 * (1 + ‖x₂‖ ^ 2) :=
      calc 1 + ‖x₁‖ ^ 2 ≤ 1 + (1 + ‖x₂‖) ^ 2 := add_le_add_right hsq 1
        _ ≤ 3 * (1 + ‖x₂‖ ^ 2) := by nlinarith only [sq_nonneg (‖x₂‖ - 1)]
    exact hψ2_x1.trans ((mul_le_mul_of_nonneg_left h1x₁_3x₂ hM_pos.le).trans_eq (by ring))
  have hdt_le : |t₁ - t₂| ≤ Real.sqrt (2 * M_ε * β) := by
    have h1 : (t₁ - t₂) ^ 2 / (2 * β) ≤ M_ε := by
      linarith only [hsum_ub, hγ1_nn, hγ2_nn, hψ1_nn, hψ2_nn, hη1_nn, hdx_nn]
    rw [← Real.sqrt_sq (abs_nonneg _)]
    exact Real.sqrt_le_sqrt (by
      rw [sq_abs]; linarith only [(div_le_iff₀ (by positivity : 0 < 2 * β)).mp h1])
  have hdist_12_α : dist (t₁, x₁) (t₂, x₂) < δ_α := by
    have hdt_α := hdt_le.trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_left _ _ : β ≤ α) (by positivity)))
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    exact (max_le hdt_α hdx_le).trans_lt hsqrt_2Mεα_lt
  have hΦ_le_diff : δ₀ / 2 ≤ θ * v₁ t₁ x₁ - v₂ t₂ x₂ := by
    dsimp only [Φ] at hΦ_max_ge
    linarith only [hΦ_max_ge, hγ1_nn, hγ2_nn, hψ1_nn, hψ2_nn, hη1_nn, hdx_nn, hdt_nn]
  have hnot_T : ∀ z : E, (T, z) ∈ K_ε → dist (t₁, x₁) (T, z) ≤ dist (t₁, x₁) (t₂, x₂) →
      dist (T, z) (t₂, x₂) ≤ dist (t₁, x₁) (t₂, x₂) → False := fun z hz hd1 hd2 ↦ by
    have hdu1 := hδu1 (t₁, x₁) hmax_mem.1 (T, z) hz
      (hd1.trans_lt (hdist_12_α.trans_le (min_le_left _ _)))
    have hdu2 := hδu2 (T, z) hz (t₂, x₂) hmax_mem.2
      (hd2.trans_lt (hdist_12_α.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    dsimp only [Function.uncurry] at hdu1 hdu2; rw [Real.dist_eq] at hdu1 hdu2
    exact comparison_not_terminal hθ_pos hθ_lt_one (hv₁_bdd T (right_mem_Icc.mpr hT) z).1
      (hterm_v z) hdu1 (hdu2.trans_le (min_le_left _ _)) hΦ_le_diff
  have ht₁_lt_T : t₁ < T := lt_of_le_of_ne hmax_mem.1.1.2 fun h ↦ hnot_T x₂
    ⟨⟨htmin_le_T, le_rfl⟩, hmax_mem.2.2⟩
    (by
      rw [Prod.dist_eq, Prod.dist_eq, h, dist_self, max_eq_right dist_nonneg]
      exact le_max_right _ _)
    (by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, h, max_eq_left dist_nonneg]
      exact le_max_left _ _)
  have ht₂_lt_T : t₂ < T := lt_of_le_of_ne hmax_mem.2.1.2 fun h ↦ hnot_T x₁
    ⟨⟨htmin_le_T, le_rfl⟩, hmax_mem.1.2⟩
    (by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, h, max_eq_left dist_nonneg]
      exact le_max_left _ _)
    (by
      rw [Prod.dist_eq, Prod.dist_eq, h, dist_self, max_eq_right dist_nonneg]
      exact le_max_right _ _)
  have ht₁_Ioo : t₁ ∈ Ioo 0 T := ⟨ht₁_pos, ht₁_lt_T⟩
  have ht₂_Ioo : t₂ ∈ Ioo 0 T := ⟨ht₂_pos, ht₂_lt_T⟩
  have hdx_alpha : ‖x₁ - x₂‖ ^ 2 / α < μ_x_target := by
    have hcmp := hΦ_global t₁ t₁ x₁ x₁ ⟨ht₁_pos, ht₁_lt_T.le⟩ ⟨ht₁_pos, ht₁_lt_T.le⟩
    have h2 : ‖x₁ - x₂‖ ^ 2 / (2 * α) ≤
        (v₂ t₁ x₁ - v₂ t₂ x₂) + (γ / t₁ - γ / t₂) + (ψ_exp (t₁, x₁) - ψ_exp (t₂, x₂)) := by
      dsimp only [Φ] at hcmp
      rw [sub_self, norm_zero, sq, zero_mul, zero_div, sub_self, sq, zero_mul, zero_div, sub_zero,
        sub_zero] at hcmp
      linarith only [hcmp, hdt_nn]
    have hd_u2 := hδu2 (t₁, x₁) hmax_mem.1 (t₂, x₂) hmax_mem.2
      (hdist_12_α.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hd_inv := hδinv (t₁, x₁) hmax_mem.1 (t₂, x₂) hmax_mem.2
      (hdist_12_α.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
    have hd_ψ := hδψ (t₁, x₁) hmax_mem.1 (t₂, x₂) hmax_mem.2
      (hdist_12_α.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
    dsimp only [Function.uncurry] at hd_u2; rw [Real.dist_eq] at hd_u2 hd_inv hd_ψ
    have h1 : v₂ t₁ x₁ - v₂ t₂ x₂ < μ_x_target / 6 :=
      (abs_lt.mp (hd_u2.trans_le (min_le_right _ _))).2
    have h2' : γ / t₁ - γ / t₂ < μ_x_target / 6 := (abs_lt.mp hd_inv).2
    have h3' : ψ_exp (t₁, x₁) - ψ_exp (t₂, x₂) < μ_x_target / 6 := (abs_lt.mp hd_ψ).2
    calc ‖x₁ - x₂‖ ^ 2 / α = 2 * (‖x₁ - x₂‖ ^ 2 / (2 * α)) := by ring
      _ ≤ 2 * ((v₂ t₁ x₁ - v₂ t₂ x₂) + (γ / t₁ - γ / t₂) +
            (ψ_exp (t₁, x₁) - ψ_exp (t₂, x₂))) := mul_le_mul_of_nonneg_left h2 zero_le_two
      _ < 2 * (μ_x_target / 6 + μ_x_target / 6 + μ_x_target / 6) := by gcongr
      _ = μ_x_target := by ring
  let φ₁ : ℝ → E → ℝ := fun t x ↦ θ⁻¹ * comparisonBarrier γ ε lam T η α β t₂ x₂ t x
  let φ₂ : ℝ → E → ℝ := fun s y ↦ -comparisonBarrier γ ε lam T 0 α β t₁ x₁ s y
  have hφ₁_cd : ContDiffAt ℝ 1 (Function.uncurry φ₁) (t₁, x₁) :=
    contDiffAt_const.mul (comparisonBarrier_contDiffAt ht₁_pos.ne' x₂ x₁)
  have hφ₂_cd : ContDiffAt ℝ 1 (Function.uncurry φ₂) (t₂, x₂) :=
    (comparisonBarrier_contDiffAt ht₂_pos.ne' x₁ x₂).neg
  have hφ₁_max : IsLocalMax (fun q : ℝ × E ↦ v₁ q.1 q.2 - φ₁ q.1 q.2) (t₁, x₁) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₁_Ioo, mem_univ x₁⟩] with q hq
    have hle := hΦ_global q.1 t₂ q.2 x₂ ⟨hq.1.1, hq.1.2.le⟩ ⟨ht₂_pos, ht₂_lt_T.le⟩
    have hid : ∀ t x, Φ ((t, x), (t₂, x₂)) =
        θ * (v₁ t x - φ₁ t x) - v₂ t₂ x₂ - γ / t₂ - ψ_exp (t₂, x₂) := fun t x ↦ by
      dsimp only [Φ, φ₁, comparisonBarrier, ψ_exp]
      rw [mul_sub θ, ← mul_assoc θ θ⁻¹, mul_inv_cancel₀ hθ_pos.ne', one_mul]; ring
    rw [hid q.1 q.2, hid t₁ x₁] at hle
    exact (mul_le_mul_iff_right₀ hθ_pos).mp (by linarith only [hle])
  have hφ₂_min : IsLocalMin (fun q : ℝ × E ↦ v₂ q.1 q.2 - φ₂ q.1 q.2) (t₂, x₂) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₂_Ioo, mem_univ x₂⟩] with q hq
    have hle := hΦ_global t₁ q.1 x₁ q.2 ⟨ht₁_pos, ht₁_lt_T.le⟩ ⟨hq.1.1, hq.1.2.le⟩
    have hid : ∀ s y, Φ ((t₁, x₁), (s, y)) =
        θ * v₁ t₁ x₁ - γ / t₁ - ψ_exp (t₁, x₁) - η * (T - t₁) - (v₂ s y - φ₂ s y) :=
      fun s y ↦ by dsimp only [Φ, φ₂, comparisonBarrier, ψ_exp]; rw [norm_sub_rev x₁ y]; ring
    rw [hid q.1 q.2, hid t₂ x₂] at hle
    linarith only [hle]
  have ht₁x₂_K : (t₁, x₂) ∈ K_ε := ⟨hmax_mem.1.1, hmax_mem.2.2⟩
  have hdist_t_β : dist (t₁, x₂) (t₂, x₂) < δ_β := by
    rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
    exact hdt_le.trans_lt hsqrt_2Mεβ_lt
  have hcd := hδc (t₁, x₁) hmax_mem.1 (t₂, x₂) hmax_mem.2
    (hdist_12_α.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
  have hfd := hδf (t₁, x₂) ht₁x₂_K (t₂, x₂) hmax_mem.2 (hdist_t_β.trans_le (min_le_left _ _))
  have hgd := hδg (t₁, x₂) ht₁x₂_K (t₂, x₂) hmax_mem.2
    (hdist_t_β.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hRd := hδR t₁ hmax_mem.1.1 t₂ hmax_mem.2.1 (by
    rw [Real.dist_eq]
    exact hdt_le.trans_lt (hsqrt_2Mεβ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  dsimp only [Function.uncurry] at hcd hfd hgd
  rw [dist_eq_norm, norm_sub_rev] at hgd
  rw [dist_eq_norm] at hfd hRd; rw [Real.dist_eq] at hcd
  have hsq_le : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ Real.sqrt b → a ^ 2 ≤ b := fun ha hb h ↦
    (pow_le_pow_left₀ ha h 2).trans_eq (Real.sq_sqrt hb)
  have hdx_g_le : (‖x₁ - x₂‖ ^ 2 / α) ^ 2 ≤ η * (1 - θ) * ℓ₀ / (16 * (Lg ^ 2 + 1)) :=
    hsq_le (div_nonneg (sq_nonneg _) hα_pos.le)
      (div_nonneg (mul_nonneg (mul_nonneg hη_pos.le (sub_pos.mpr hθ_lt_one).le) hℓ₀.le)
        (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) zero_le_one)))
      (hdx_alpha.le.trans (min_le_right _ _))
  have hgd_le : ‖g t₂ x₂ - g t₁ x₂‖ ^ 2 ≤ η * (1 - θ) * ℓ₀ / (16 * (2 * M_ε / α + 1)) :=
    hsq_le (norm_nonneg _)
      (div_nonneg (mul_nonneg (mul_nonneg hη_pos.le (sub_pos.mpr hθ_lt_one).le) hℓ₀.le)
        (mul_nonneg (by norm_num)
          (add_nonneg (div_nonneg (mul_nonneg zero_le_two hMε_pos.le) hα_pos.le) zero_le_one)))
      hgd.le
  exact comparison_sub_sup_step hM_pos hMε_pos hθ_pos hθ_lt_one hγ_pos hε_pos rfl hη_pos
    hα_pos hβ_pos hℓ₀ hLf_nn ht₁_Ioo ht₂_Ioo
    (isHJBSubsolutionOn_iff.mp hv₁_sub t₁ ht₁_Ioo x₁ (mem_univ x₁) φ₁ hφ₁_cd hφ₁_max)
    (isHJBSupersolutionOn_iff.mp hv₂_sup t₂ ht₂_Ioo x₂ (mem_univ x₂) φ₂ hφ₂_cd hφ₂_min)
    (hdiss_f t₁ ht₁_Icc x₁) (hdiss_f t₂ ht₂_Icc x₂)
    (hg_bdd t₁ ht₁_Icc x₁) (hg_bdd t₂ ht₂_Icc x₂) (hc_nn t₁ ht₁_Icc x₁)
    (hR_symm t₁ ht₁_Icc) (hR_symm t₂ ht₂_Icc) (hR_coerc t₁ ht₁_Icc) (hR_coerc t₂ ht₂_Icc)
    (hLf_ball t₁ ht₁_Icc x₁ hmax_mem.1.2 x₂ hmax_mem.2.2)
    ((hLg_ball t₁ ht₁_Icc x₂ hmax_mem.2.2 x₁ hmax_mem.1.2).trans_eq (by rw [norm_sub_rev]))
    hψ1_ub hψ2_ub hψ2_Mε hdx_le (hdx_alpha.le.trans (min_le_left _ _)) hdx_g_le
    hfd.le hcd.le hgd_le hRd.le

/-- **Bardi–Da Lio / Crandall–Lions Comparison Principle.**
If `u₁` and `u₂` are bounded-below continuous viscosity sub- and supersolutions of the backward
terminal-value HJB equation $-\partial_t v + H(t, x, \nabla_x v) = 0$ on $[0, T] \times E$ with
quadratic upper growth on `u₁` and $u_1(T, \cdot) \le u_2(T, \cdot)$, then
$u_1(t, x) \le u_2(t, x)$ everywhere on $[0, T] \times E$. -/
theorem terminalHJB_comparison
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {T C_f C_g ℓ₀ : ℝ} {u₁ u₂ : ℝ → E → ℝ}
    (hT : 0 ≤ T)
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hlip_f : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip_g : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖g t z₁ - g t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hdiss_f : ∀ t ∈ Icc 0 T, ∀ z : E, ⟪z, f t z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
    (hg_bdd : ∀ t ∈ Icc 0 T, ∀ z : E, ‖g t z‖ ≤ C_g)
    (hc_nn : ∀ t ∈ Icc 0 T, ∀ z : E, 0 ≤ c t z)
    (hR_symm : ∀ t ∈ Icc 0 T, ∀ u w : U, ⟪R t u, w⟫_ℝ = ⟪u, R t w⟫_ℝ)
    (hℓ₀ : 0 < ℓ₀)
    (hR_coerc : ∀ t ∈ Icc 0 T, ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t u⟫_ℝ)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ Set.univ))
    (hu₁_sub : IsHJBSubsolutionOn (hjbHamiltonian f g c R) (Ioo 0 T) Set.univ u₁)
    (hu₁_lb : ∃ m₁ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, m₁ ≤ u₁ t x)
    (hu₁_quad : ∃ M₁ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, u₁ t x ≤ M₁ * (1 + ‖x‖ ^ 2))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ Set.univ))
    (hu₂_sup : IsHJBSupersolutionOn (hjbHamiltonian f g c R) (Ioo 0 T) Set.univ u₂)
    (hu₂_lb : ∃ m₂ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, m₂ ≤ u₂ t x)
    (hterm : ∀ x : E, u₁ T x ≤ u₂ T x) :
    ∀ t ∈ Icc 0 T, ∀ x : E, u₁ t x ≤ u₂ t x := by
  by_cases hT0 : T = 0
  · subst hT0; intro t ht x; rw [le_antisymm ht.2 ht.1]; exact hterm x
  have hT_pos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
  obtain ⟨m₁, hm₁⟩ := hu₁_lb; obtain ⟨M₁, hM₁⟩ := hu₁_quad; obtain ⟨m₂, hm₂⟩ := hu₂_lb
  let mShift : ℝ := max (max (-m₁) (-m₂)) 0 + 1
  have hmShift_pos : 0 < mShift := by dsimp only [mShift]; positivity
  let M : ℝ := max M₁ 0 + mShift
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let v₁ : ℝ → E → ℝ := fun t x ↦ u₁ t x + mShift
  let v₂ : ℝ → E → ℝ := fun t x ↦ u₂ t x + mShift
  have hv₁_bdd : ∀ t ∈ Icc 0 T, ∀ x : E, 0 ≤ v₁ t x ∧ v₁ t x ≤ M * (1 + ‖x‖ ^ 2) :=
    fun t ht x ↦ by
      have hlo : 0 ≤ u₁ t x + mShift := by
        have := hm₁ t ht x
        have : -m₁ ≤ max (max (-m₁) (-m₂)) 0 := (le_max_left _ _).trans (le_max_left _ _)
        linarith
      have hhi : u₁ t x + mShift ≤ M * (1 + ‖x‖ ^ 2) := by
        have h1 : u₁ t x ≤ max M₁ 0 * (1 + ‖x‖ ^ 2) :=
          (hM₁ t ht x).trans (mul_le_mul_of_nonneg_right (le_max_left M₁ 0) (by positivity))
        have h2 : mShift ≤ mShift * (1 + ‖x‖ ^ 2) :=
          le_mul_of_one_le_right hmShift_pos.le (by linarith [sq_nonneg ‖x‖])
        dsimp only [M]; linarith
      exact ⟨hlo, hhi⟩
  have hv₂_nn : ∀ t ∈ Icc 0 T, ∀ x : E, 0 ≤ v₂ t x := fun t ht x ↦ by
    have := hm₂ t ht x
    have : -m₂ ≤ max (max (-m₁) (-m₂)) 0 := (le_max_right _ _).trans (le_max_left _ _)
    dsimp only [v₂]; linarith
  have hv₁_cont : ContinuousOn (Function.uncurry v₁) (Icc 0 T ×ˢ Set.univ) :=
    hu₁_cont.add continuousOn_const
  have hv₂_cont : ContinuousOn (Function.uncurry v₂) (Icc 0 T ×ˢ Set.univ) :=
    hu₂_cont.add continuousOn_const
  by_contra! hnot
  obtain ⟨t_bad, ht_bad, x₀, hlt_bad⟩ := hnot
  have hv_lt_bad : v₂ t_bad x₀ < v₁ t_bad x₀ := by dsimp only [v₁, v₂]; linarith
  have hterm_v : ∀ x : E, v₁ T x ≤ v₂ T x := fun x ↦ by dsimp only [v₁, v₂]; linarith [hterm x]
  have ht_bad_lt_T : t_bad < T := lt_of_le_of_ne ht_bad.2 fun hteq ↦ by
    rw [hteq] at hv_lt_bad; linarith [hterm_v x₀]
  obtain ⟨t₀, ht₀, hv_lt₀⟩ : ∃ t₀ ∈ Ioo 0 T, v₂ t₀ x₀ < v₁ t₀ x₀ := by
    rcases lt_or_eq_of_le ht_bad.1 with hpos | rfl
    · exact ⟨t_bad, ⟨hpos, ht_bad_lt_T⟩, hv_lt_bad⟩
    · have hpath : ContinuousOn (fun s : ℝ ↦ (s, x₀)) (Icc 0 T) :=
        (continuous_id.prodMk continuous_const).continuousOn
      have hc_diff : ContinuousOn (fun s : ℝ ↦ v₁ s x₀ - v₂ s x₀) (Icc 0 T) :=
        (hv₁_cont.comp hpath fun s hs ↦ ⟨hs, mem_univ x₀⟩).sub
          (hv₂_cont.comp hpath fun s hs ↦ ⟨hs, mem_univ x₀⟩)
      obtain ⟨δ_t, hδt_pos, hδt⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hc_diff 0 ⟨le_rfl, hT⟩).eventually (lt_mem_nhds (sub_pos.mpr hv_lt_bad)))
      let t₀ := min (T / 2) (δ_t / 2)
      have ht₀_pos : 0 < t₀ := lt_min (half_pos hT_pos) (half_pos hδt_pos)
      have hpos : 0 < v₁ t₀ x₀ - v₂ t₀ x₀ := hδt ⟨by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht₀_pos]
          exact (min_le_right _ _).trans_lt (half_lt_self hδt_pos),
        ht₀_pos.le, (min_le_left _ _).trans (half_lt_self hT_pos).le⟩
      exact ⟨t₀, ⟨ht₀_pos, (min_le_left _ _).trans_lt (half_lt_self hT_pos)⟩, by linarith⟩
  exact terminalHJB_comparison_core hT_pos hM_pos ht₀ hf_cont hg_cont hc_cont hR_cont hlip_f
    hlip_g hdiss_f hg_bdd hc_nn hR_symm hℓ₀ hR_coerc hv₁_cont (hu₁_sub.add_const mShift) hv₁_bdd
    hv₂_cont (hu₂_sup.add_const mShift) hv₂_nn hterm_v hv_lt₀

/-- **Viscosity Uniqueness.**
Any two bounded-below, quadratic-growth continuous terminal-value viscosity solutions `v₁, v₂` of
$-\partial_t v + H(t, x, \nabla_x v) = 0$ with $v_1(T, \cdot) = c_T = v_2(T, \cdot)$ agree
everywhere on $[0, T] \times E$. -/
theorem terminalHJB_uniqueness
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {c_T : E → ℝ} {T C_f C_g ℓ₀ : ℝ} {v₁ v₂ : ℝ → E → ℝ}
    (hT : 0 ≤ T)
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hlip_f : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip_g : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖g t z₁ - g t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hdiss_f : ∀ t ∈ Icc 0 T, ∀ z : E, ⟪z, f t z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
    (hg_bdd : ∀ t ∈ Icc 0 T, ∀ z : E, ‖g t z‖ ≤ C_g)
    (hc_nn : ∀ t ∈ Icc 0 T, ∀ z : E, 0 ≤ c t z)
    (hR_symm : ∀ t ∈ Icc 0 T, ∀ u w : U, ⟪R t u, w⟫_ℝ = ⟪u, R t w⟫_ℝ)
    (hℓ₀ : 0 < ℓ₀)
    (hR_coerc : ∀ t ∈ Icc 0 T, ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t u⟫_ℝ)
    (hv₁ : IsTerminalHJBViscositySolution f g c R c_T T v₁)
    (hv₁_lb : ∃ m₁ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, m₁ ≤ v₁ t x)
    (hv₁_quad : ∃ M₁ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, v₁ t x ≤ M₁ * (1 + ‖x‖ ^ 2))
    (hv₂ : IsTerminalHJBViscositySolution f g c R c_T T v₂)
    (hv₂_lb : ∃ m₂ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, m₂ ≤ v₂ t x)
    (hv₂_quad : ∃ M₂ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, v₂ t x ≤ M₂ * (1 + ‖x‖ ^ 2)) :
    ∀ t ∈ Icc 0 T, ∀ x : E, v₁ t x = v₂ t x := by
  have hv₁' := isTerminalHJBViscositySolution_iff.mp hv₁
  have hv₂' := isTerminalHJBViscositySolution_iff.mp hv₂
  exact fun t ht x ↦ le_antisymm
    (terminalHJB_comparison hT hf_cont hg_cont hc_cont hR_cont hlip_f hlip_g hdiss_f hg_bdd hc_nn
      hR_symm hℓ₀ hR_coerc hv₁'.1 hv₁'.2.2.1 hv₁_lb hv₁_quad hv₂'.1 hv₂'.2.2.2 hv₂_lb
      (fun z ↦ by rw [hv₁'.2.1 z, hv₂'.2.1 z]) t ht x)
    (terminalHJB_comparison hT hf_cont hg_cont hc_cont hR_cont hlip_f hlip_g hdiss_f hg_bdd hc_nn
      hR_symm hℓ₀ hR_coerc hv₂'.1 hv₂'.2.2.1 hv₂_lb hv₂_quad hv₁'.1 hv₁'.2.2.2 hv₁_lb
      (fun z ↦ by rw [hv₂'.2.1 z, hv₁'.2.1 z]) t ht x)

omit [ProperSpace E] [CompleteSpace U] in
/-- Quadratic-growth bound $0 \le v^*(t, x) \le M_v (1 + \|x\|^2)$ on $[0, T] \times E$ when
$0 \le c(t, x) \le M_c (1 + \|x\|^2)$ and $0 \le c_T(x) \le M_{c_T} (1 + \|x\|^2)$, proved via the
zero-control trajectory and `IsAdmissibleControlTrajOn.one_add_norm_sq_le_of_dissipative`. -/
theorem optimalValueFun_quadratic_growth_on_Icc
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {c_T : E → ℝ} {T C_f C_g M_c M_cT : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hlip_f : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip_g : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖g t z₁ - g t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hdiss_f : ∀ t ∈ Icc 0 T, ∀ z : E, ⟪z, f t z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
    (hg_bdd : ∀ t ∈ Icc 0 T, ∀ z : E, ‖g t z‖ ≤ C_g)
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hc_nn : ∀ t ∈ Icc 0 T, ∀ z : E, 0 ≤ c t z)
    (hR_psd : ∀ t ∈ Icc 0 T, ∀ u : U, 0 ≤ ⟪u, R t u⟫_ℝ)
    (hcT_nn : ∀ z : E, 0 ≤ c_T z)
    (hc_quad : ∀ t ∈ Icc 0 T, ∀ z : E, c t z ≤ M_c * (1 + ‖z‖ ^ 2))
    (hcT_quad : ∀ z : E, c_T z ≤ M_cT * (1 + ‖z‖ ^ 2)) :
    ∃ M_v : ℝ, 0 ≤ M_v ∧ ∀ t ∈ Icc 0 T, ∀ x : E,
      0 ≤ optimalValueFun f g Set.univ c R c_T T t x ∧
        optimalValueFun f g Set.univ c R c_T T t x ≤ M_v * (1 + ‖x‖ ^ 2) := by
  let Cf' : ℝ := max C_f 0
  let Cg' : ℝ := max C_g 0
  let Mc' : ℝ := max M_c 0
  let McT' : ℝ := max M_cT 0
  let E_T : ℝ := Real.exp (2 * Cf' * max T 0)
  let M_v : ℝ := (max T 0 * Mc' + McT') * E_T
  refine ⟨M_v, by dsimp only [M_v, E_T, Mc', McT']; positivity, fun t ht x ↦ ?_⟩
  have hT_nn : 0 ≤ T := ht.1.trans ht.2
  have hmaxT : max T 0 = T := max_eq_left hT_nn
  obtain ⟨y₀, hy₀⟩ := exists_admissibleControlTrajOn_univ_of_dissipative ht.2 x hf_cont hg_cont
    (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_f R₀; ⟨L, hL0, fun s hs ↦ hL s ⟨ht.1.trans hs.1, hs.2⟩⟩)
    (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_g R₀; ⟨L, hL0, fun s hs ↦ hL s ⟨ht.1.trans hs.1, hs.2⟩⟩)
    (fun s hs ↦ hdiss_f s ⟨ht.1.trans hs.1, hs.2⟩)
    (fun s hs ↦ hg_bdd s ⟨ht.1.trans hs.1, hs.2⟩) (MemLp.zero : MemLp 0 2 _)
  have hbdd : BddBelow (admissibleCostSet f g Set.univ c R c_T t T x) :=
    bddBelow_admissibleCostSet x (fun s hs z _ ↦ hc_nn s ⟨ht.1.trans hs.1, hs.2⟩ z)
      (fun s hs v ↦ hR_psd s ⟨ht.1.trans hs.1, hs.2⟩ v)
      ⟨0, by rintro _ ⟨z, _, rfl⟩; exact hcT_nn z⟩
  refine ⟨optimalValueFun_nonneg ⟨_, bolzaStageCost_mem_admissibleCostSet hy₀⟩
    (fun s hs z _ ↦ hc_nn s ⟨ht.1.trans hs.1, hs.2⟩ z)
    (fun s hs v ↦ hR_psd s ⟨ht.1.trans hs.1, hs.2⟩ v) (fun z _ ↦ hcT_nn z), ?_⟩
  have henergy := hy₀.one_add_norm_sq_le_of_dissipative (le_max_right C_f 0) (le_max_right C_g 0)
    (fun s hs ↦ (hdiss_f s ⟨ht.1.trans hs.1, hs.2⟩ (y₀ s)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C_f 0) (by positivity)))
    (fun s hs ↦ ((hg_bdd s ⟨ht.1.trans hs.1, hs.2⟩ (y₀ s)).trans (le_max_left C_g 0)).trans
      (le_mul_of_one_le_right (le_max_right C_g 0) (by linarith [norm_nonneg (y₀ s)])))
  have hy₀_sq : ∀ s ∈ Icc t T, 1 + ‖y₀ s‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) * E_T := fun s hs ↦ by
    have h1 := henergy s hs
    have hint : (∫ τ in t..s, (2 * Cf' + 4 * Cg' * ‖(0 : ℝ → U) τ‖)) = (s - t) * (2 * Cf') := by
      simp only [Pi.zero_apply, norm_zero, mul_zero, add_zero, intervalIntegral.integral_const,
        smul_eq_mul]
    rw [hint] at h1
    have hexp_le : Real.exp ((s - t) * (2 * Cf')) ≤ E_T := Real.exp_le_exp.mpr (by
      rw [hmaxT]
      nlinarith only [ht.1, hs.1, hs.2, show 0 ≤ Cf' from le_max_right C_f 0])
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  have hv_le := localBellmanValue_le_of_admissible hbdd hy₀
  rw [← optimalValueFun_def, bolzaStageCost_apply] at hv_le
  have hc_int : (∫ s in t..T, quadControlRunningCost c R s (y₀ s) ((0 : ℝ → U) s)) ≤
      T * (Mc' * ((1 + ‖x‖ ^ 2) * E_T)) := by
    have hle := intervalIntegral.integral_mono_on ht.2
      (intervalIntegrable_quadControlRunningCost ht.2 hc_cont hR_cont hy₀.continuousOn
        hy₀.memLp_control) intervalIntegrable_const
      (g := fun _ ↦ Mc' * ((1 + ‖x‖ ^ 2) * E_T)) fun s hs ↦ by
        simp only [Pi.zero_apply, quadControlRunningCost_zero_control]
        exact (hc_quad s ⟨ht.1.trans hs.1, hs.2⟩ (y₀ s)).trans
          ((mul_le_mul_of_nonneg_right (le_max_left M_c 0) (by positivity)).trans
            (mul_le_mul_of_nonneg_left (hy₀_sq s hs) (le_max_right M_c 0)))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith [ht.1])
      (by dsimp only [Mc', E_T]; positivity))
  have hcT_le : c_T (y₀ T) ≤ McT' * ((1 + ‖x‖ ^ 2) * E_T) :=
    (hcT_quad (y₀ T)).trans
      ((mul_le_mul_of_nonneg_right (le_max_left M_cT 0) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (hy₀_sq T (right_mem_Icc.mpr ht.2)) (le_max_right M_cT 0)))
  have hMv_eq : T * (Mc' * ((1 + ‖x‖ ^ 2) * E_T)) + McT' * ((1 + ‖x‖ ^ 2) * E_T) =
      M_v * (1 + ‖x‖ ^ 2) := by
    dsimp only [M_v]; rw [hmaxT]; ring
  linarith

/-- **Quadratic-Growth Characterization of `optimalValueFun`.**
Any bounded-below, quadratic-growth `IsTerminalHJBViscositySolution` coincides with
`optimalValueFun` on $[0, T] \times E$ under nonnegative quadratic-growth running and terminal
costs. -/
theorem eq_optimalValueFun_of_isTerminalHJBViscositySolution
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {c_T : E → ℝ} {T C_f C_g ℓ₀ : ℝ} {v : ℝ → E → ℝ}
    (hT : 0 ≤ T)
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hlip_f : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip_g : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖g t z₁ - g t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip_c : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        |c t z₁ - c t z₂| ≤ L * ‖z₁ - z₂‖)
    (hlip_cT : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        |c_T z₁ - c_T z₂| ≤ L * ‖z₁ - z₂‖)
    (hdiss_f : ∀ t ∈ Icc 0 T, ∀ z : E, ⟪z, f t z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
    (hg_bdd : ∀ t ∈ Icc 0 T, ∀ z : E, ‖g t z‖ ≤ C_g)
    (hc_nn : ∀ t ∈ Icc 0 T, ∀ z : E, 0 ≤ c t z)
    (hR_symm : ∀ t ∈ Icc 0 T, ∀ u w : U, ⟪R t u, w⟫_ℝ = ⟪u, R t w⟫_ℝ)
    (hℓ₀ : 0 < ℓ₀)
    (hR_coerc : ∀ t ∈ Icc 0 T, ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t u⟫_ℝ)
    (hcT_nn : ∀ z : E, 0 ≤ c_T z)
    (hc_quad : ∃ M_c : ℝ, ∀ t ∈ Icc 0 T, ∀ z : E, c t z ≤ M_c * (1 + ‖z‖ ^ 2))
    (hcT_quad : ∃ M_cT : ℝ, ∀ z : E, c_T z ≤ M_cT * (1 + ‖z‖ ^ 2))
    (hv : IsTerminalHJBViscositySolution f g c R c_T T v)
    (hv_lb : ∃ m_v : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, m_v ≤ v t x)
    (hv_quad : ∃ M_v : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E, v t x ≤ M_v * (1 + ‖x‖ ^ 2)) :
    ∀ t ∈ Icc 0 T, ∀ x : E, v t x = optimalValueFun f g Set.univ c R c_T T t x := by
  have hg_lin : ∀ t ∈ Icc 0 T, ∀ z : E, ‖g t z‖ ≤ max C_g 0 * (1 + ‖z‖) := fun t ht z ↦
    ((hg_bdd t ht z).trans (le_max_left C_g 0)).trans
      (le_mul_of_one_le_right (le_max_right C_g 0) (by linarith [norm_nonneg z]))
  have hvStar_sol := isTerminalHJBViscositySolution_optimalValueFun hf_cont hg_cont hlip_f hlip_g
    hdiss_f hg_lin hc_cont hR_cont hlip_c hlip_cT hc_nn hℓ₀ hR_coerc hcT_nn
  have hR_psd : ∀ t ∈ Icc 0 T, ∀ u : U, 0 ≤ ⟪u, R t u⟫_ℝ := fun t ht u ↦
    (mul_nonneg hℓ₀.le (sq_nonneg _)).trans (hR_coerc t ht u)
  obtain ⟨M_c, hc_quad'⟩ := hc_quad
  obtain ⟨M_cT, hcT_quad'⟩ := hcT_quad
  obtain ⟨M_s, _, hM_s⟩ := optimalValueFun_quadratic_growth_on_Icc hf_cont hg_cont hlip_f hlip_g
    hdiss_f hg_bdd hc_cont hR_cont hc_nn hR_psd hcT_nn hc_quad' hcT_quad'
  have hvStar_lb : ∃ m_s : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E,
      m_s ≤ optimalValueFun f g Set.univ c R c_T T t x := ⟨0, fun t ht x ↦ (hM_s t ht x).1⟩
  have hvStar_quad : ∃ M_s' : ℝ, ∀ t ∈ Icc 0 T, ∀ x : E,
      optimalValueFun f g Set.univ c R c_T T t x ≤ M_s' * (1 + ‖x‖ ^ 2) :=
    ⟨M_s, fun t ht x ↦ (hM_s t ht x).2⟩
  exact terminalHJB_uniqueness hT hf_cont hg_cont hc_cont hR_cont hlip_f hlip_g hdiss_f hg_bdd
    hc_nn hR_symm hℓ₀ hR_coerc hv hv_lb hv_quad hvStar_sol hvStar_lb hvStar_quad

/-- **Coercive quadratic-cost non-vacuity witness** on `EuclideanSpace ℝ (Fin 2)` with
$T = 1$, $f = 0$, $g = \mathrm{id}$, $R = \mathrm{id}$, $c(t, x) = \|x\|^2$, and
$c_T(x) = 2 \|x\|^2$: `optimalValueFun` is the unique bounded-below, quadratic-growth continuous
terminal-value viscosity solution. -/
theorem exists_coercive_terminalHJBViscositySolution_euclidean_fin_two :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let f : ℝ → E2 → E2 := 0
    let g : ℝ → E2 → (E2 →L[ℝ] E2) := fun _ _ ↦ ContinuousLinearMap.id ℝ E2
    let c : ℝ → E2 → ℝ := fun _ x ↦ ‖x‖ ^ 2
    let R : ℝ → (E2 →L[ℝ] E2) := fun _ ↦ ContinuousLinearMap.id ℝ E2
    let c_T : E2 → ℝ := fun x ↦ 2 * ‖x‖ ^ 2
    let vStar := optimalValueFun f g Set.univ c R c_T 1
    IsTerminalHJBViscositySolution f g c R c_T 1 vStar ∧
      (∃ M_v : ℝ, 0 ≤ M_v ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, 0 ≤ vStar t x ∧ vStar t x ≤ M_v * (1 + ‖x‖ ^ 2)) ∧
      (∀ v : ℝ → E2 → ℝ, IsTerminalHJBViscositySolution f g c R c_T 1 v →
        (∃ m_v : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, m_v ≤ v t x) →
        (∃ M_v : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, v t x ≤ M_v * (1 + ‖x‖ ^ 2)) →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, v t x = vStar t x) := by
  intro E2 f g c R c_T vStar
  have hnorm_sq_lip : ∀ R₀ : ℝ, ∀ z₁ ∈ Metric.closedBall (0 : E2) R₀,
      ∀ z₂ ∈ Metric.closedBall (0 : E2) R₀,
        |‖z₁‖ ^ 2 - ‖z₂‖ ^ 2| ≤ (2 * max R₀ 0) * ‖z₁ - z₂‖ := fun R₀ z₁ hz₁ z₂ hz₂ ↦ by
    have hz1 : ‖z₁‖ ≤ max R₀ 0 := (mem_closedBall_zero_iff.mp hz₁).trans (le_max_left R₀ 0)
    have hz2 : ‖z₂‖ ≤ max R₀ 0 := (mem_closedBall_zero_iff.mp hz₂).trans (le_max_left R₀ 0)
    rw [show ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 = (‖z₁‖ - ‖z₂‖) * (‖z₁‖ + ‖z₂‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc |‖z₁‖ - ‖z₂‖| * (‖z₁‖ + ‖z₂‖)
      _ ≤ ‖z₁ - z₂‖ * (2 * max R₀ 0) :=
          mul_le_mul (abs_norm_sub_norm_le z₁ z₂) (by linarith) (by positivity) (by positivity)
      _ = 2 * max R₀ 0 * ‖z₁ - z₂‖ := by ring
  have hlip_f : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ z₁ ∈ Metric.closedBall (0 : E2) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E2) R₀,
        ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖ := fun _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp [f]⟩
  have hlip_g : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ z₁ ∈ Metric.closedBall (0 : E2) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E2) R₀,
        ‖g t z₁ - g t z₂‖ ≤ L * ‖z₁ - z₂‖ := fun _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp [g]⟩
  have hlip_c : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ z₁ ∈ Metric.closedBall (0 : E2) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E2) R₀,
        |c t z₁ - c t z₂| ≤ L * ‖z₁ - z₂‖ := fun R₀ ↦
    ⟨2 * max R₀ 0, by positivity, fun _ _ ↦ hnorm_sq_lip R₀⟩
  have hlip_cT : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ z₁ ∈ Metric.closedBall (0 : E2) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E2) R₀,
        |c_T z₁ - c_T z₂| ≤ L * ‖z₁ - z₂‖ := fun R₀ ↦
    ⟨4 * max R₀ 0, by positivity, fun z₁ hz₁ z₂ hz₂ ↦ by
      dsimp only [c_T]
      rw [show 2 * ‖z₁‖ ^ 2 - 2 * ‖z₂‖ ^ 2 = 2 * (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2) by ring,
        abs_mul, abs_of_pos zero_lt_two]
      exact (mul_le_mul_of_nonneg_left (hnorm_sq_lip R₀ z₁ hz₁ z₂ hz₂) zero_le_two).trans_eq
        (by ring)⟩
  have hc_cont : Continuous (Function.uncurry c) :=
    (continuous_norm.comp continuous_snd).pow 2
  have hdiss_f : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : E2, ⟪z, f t z⟫_ℝ ≤ (0 : ℝ) * (1 + ‖z‖ ^ 2) :=
    fun _ _ z ↦ by simp [f]
  have hg_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : E2, ‖g t z‖ ≤ (1 : ℝ) :=
    fun _ _ _ ↦ ContinuousLinearMap.norm_id_le
  have hg_lin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : E2, ‖g t z‖ ≤ (1 : ℝ) * (1 + ‖z‖) :=
    fun t ht z ↦ (hg_bdd t ht z).trans (by linarith [norm_nonneg z])
  have hc_nn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : E2, 0 ≤ c t z := fun _ _ _ ↦ sq_nonneg _
  have hR_coerc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : E2, (1 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, R t u⟫_ℝ :=
    fun _ _ u ↦ by simp [R]
  have hcT_nn : ∀ z : E2, 0 ≤ c_T z := fun z ↦ by dsimp only [c_T]; positivity
  have hc_quad : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : E2, c t z ≤ (1 : ℝ) * (1 + ‖z‖ ^ 2) :=
    fun _ _ z ↦ by dsimp only [c]; linarith
  have hcT_quad : ∀ z : E2, c_T z ≤ (2 : ℝ) * (1 + ‖z‖ ^ 2) :=
    fun z ↦ by dsimp only [c_T]; linarith
  refine ⟨isTerminalHJBViscositySolution_optimalValueFun continuous_const continuous_const hlip_f
    hlip_g hdiss_f hg_lin hc_cont continuous_const hlip_c hlip_cT hc_nn zero_lt_one
    hR_coerc hcT_nn, ?_, fun v hv hv_lb hv_quad ↦ ?_⟩
  · exact optimalValueFun_quadratic_growth_on_Icc (R := R) continuous_const continuous_const
      hlip_f hlip_g hdiss_f hg_bdd hc_cont continuous_const hc_nn
      (fun _ _ u ↦ by
        dsimp only [R]; rw [ContinuousLinearMap.id_apply]; exact real_inner_self_nonneg)
      hcT_nn hc_quad hcT_quad
  · exact eq_optimalValueFun_of_isTerminalHJBViscositySolution zero_le_one continuous_const
      continuous_const hc_cont continuous_const hlip_f hlip_g hlip_c hlip_cT hdiss_f
      hg_bdd hc_nn (fun _ _ _ _ ↦ rfl) zero_lt_one hR_coerc hcT_nn
      ⟨1, hc_quad⟩ ⟨2, hcT_quad⟩ hv hv_lb hv_quad

end ComparisonTheorem

end Papers.arxiv_2104_06108

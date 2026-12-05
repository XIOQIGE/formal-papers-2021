module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akanksha Saxena, J. P. Jaiswal, and K. R. Pardasani,
"Broadening the convergence domain of Seventh-order method satisfying Lipschitz and Hölder
conditions", arXiv:2112.04080v1, https://arxiv.org/abs/2112.04080v1. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2112_04080.Examples
public import Papers.arxiv_2112_04080.HammersteinExample

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Counterexamples for Compiled Paper Discrepancies (`README.md#formalization-notes`)

This module constructs compiling Lean 4 counterexamples on the genuine mathematical carriers of
`main.tex` (`arXiv:2112.04080v1`) establishing every discrepancy
documented in `README.md#formalization-notes`.

## Main declarations

- `holder_uniqueness_endpoint_counterexample`: non-uniqueness at the closed right endpoint
  `ϱ = ((1 + q) / κ₀) ^ (1 / q)` in `\label{thm:41}` (`main.tex:451`).
- `hammerstein_eqn42a_counterexample`: failure of `\label{eqn:42a}` (`main.tex:342`) with
  exponent `3 / 2` even on nonnegative constants `1, 3 / 4 ∈ closedBall 0 1 ⊂ C(unitInterval, ℝ)`.
- `hammerstein_unit_ball_lip_counterexample`: failure of `Example 4.3` (`main.tex:764`) Lipschitz
  constant `κ = (1 / 8) * ((5 / 2) * √2 + 1)` on `ball 0 1 ⊂ C(unitInterval, ℝ)`.
- `hammerstein_table6_rho3_rho4_erratum`: verification that the `ρ₃` and `ρ₄ = ρ` values printed
  in compiled Table 3 (`\label{tab:6}`, `main.tex:767`) strictly exceed `1` for `lipEta3` and
  `lipEta4`.
- `ex1_nonunique_zero_counterexample`, `ex1_lip_const_counterexample`: in `Example 4.1`
  (`main.tex:585, 591`), `x = 0 ∈ [-1/2, 5/2]` is a second root of `\label{eqn:14}`, and the
  Lipschitz bound with `96.6628` fails inside `(-1 / 2, 5 / 2)` near `5 / 2`.
- `planck_domain_kappa0_counterexample`: in `Example 4.2` (`main.tex:741`), no domain containing
  `B(x*, ρ)` (`ρ ≈ 2.45972`) satisfies `\label{eqn:312}` with `κ₀ = 0.0608658`.

## Source correspondence

Corresponds to `README.md#formalization-notes` and `main.tex` (`arXiv:2112.04080v1`).
-/

@[expose] public section

open Set Metric Filter Topology Real
open scoped unitInterval

namespace Papers.arxiv_2112_04080.SeventhOrderConvergence

/-! ### 1. Closed Endpoint Non-Uniqueness in `\label{thm:41}` -/

/-- Counterexample showing that uniqueness in the Hölder convergence theorem fails at the closed
right endpoint `ϱ = ((1 + q) / κ₀) ^ (1 / q)`: `T(x) = x - x²` satisfies every hypothesis with
`q = 1`, `κ₀ = κ = 2`, `x* = 0`, `ϱ = 1`, while `T(1) = 0`. -/
theorem holder_uniqueness_endpoint_counterexample :
    let T : ℝ → ℝ := fun x ↦ x - x ^ 2
    let D : Set ℝ := Set.univ
    let x_star : ℝ := 0
    let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
    let κ₀ : ℝ := 2
    let κ : ℝ := 2
    let q : ℝ := 1
    let ϱ : ℝ := ((q + 1) / κ₀) ^ (1 / q)
    IsOpen D ∧ Convex ℝ D ∧ DifferentiableOn ℝ T D ∧
      x_star ∈ D ∧ T x_star = 0 ∧ fderiv ℝ T x_star = (A : ℝ →L[ℝ] ℝ) ∧
      0 < κ₀ ∧ κ₀ ≤ κ ∧ 0 < q ∧ q ≤ 1 ∧
      (∀ x ∈ D, ‖(A.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ T x - fderiv ℝ T x_star)‖ ≤
        κ₀ * ‖x - x_star‖ ^ q) ∧
      (∀ x ∈ D, ∀ y ∈ D, ‖(A.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ T x - fderiv ℝ T y)‖ ≤
        κ * ‖x - y‖ ^ q) ∧
      ball x_star (holderRho κ₀ κ q) ⊆ D ∧
      holderRho κ₀ κ q ≤ ϱ ∧ closedBall x_star ϱ ⊆ D ∧
      ∃ y_star ∈ D ∩ closedBall x_star ϱ, T y_star = 0 ∧ y_star ≠ x_star := by
  intro T D x_star A κ₀ κ q ϱ
  have hderiv : ∀ x : ℝ, HasDerivAt T (1 - 2 * x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    exact (h1.sub h2).congr_deriv (by ring)
  have hfderiv : ∀ x : ℝ, fderiv ℝ T x = (1 - 2 * x) • ContinuousLinearMap.id ℝ ℝ := by
    intro x
    ext
    rw [(hderiv x).hasFDerivAt.fderiv]
    simp [smul_eq_mul]
  have hnorm_diff : ∀ x y : ℝ,
      ‖(A.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ T x - fderiv ℝ T y)‖ = 2 * |x - y| := by
    intro x y
    rw [hfderiv x, hfderiv y, ← sub_smul]
    have hsub : (1 - 2 * x) - (1 - 2 * y) = (-2 : ℝ) * (x - y) := by ring
    rw [hsub]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp [A, smul_eq_mul]
    · have h1 := ContinuousLinearMap.unit_le_opNorm
        ((A.symm : ℝ →L[ℝ] ℝ).comp ((-2 * (x - y)) • ContinuousLinearMap.id ℝ ℝ))
        (1 : ℝ) (by norm_num)
      simpa [A, smul_eq_mul, abs_mul] using h1
  have hϱ_eq : ϱ = 1 := by norm_num [ϱ, q, κ₀]
  have hrho_le : holderRho κ₀ κ q ≤ ϱ := by
    have hc := holderRho_chain (κ₀ := (2 : ℝ)) (κ := (2 : ℝ)) (q := (1 : ℝ))
      (by norm_num) le_rfl (by norm_num)
    have hr1 : holderRho1 2 2 1 = 1 / 7 := by
      rw [holderRho1_def]; norm_num
    have hrho_lt : holderRho 2 2 1 < 1 / 7 := by
      rw [← hr1]
      exact hc.2.1.trans (hc.2.2.1.trans hc.2.2.2.1)
    linarith [hϱ_eq]
  refine ⟨isOpen_univ, convex_univ, fun z _ ↦ (hderiv z).differentiableAt.differentiableWithinAt,
    mem_univ _, by norm_num [T, x_star], ?_, by norm_num, le_rfl, by norm_num, le_rfl,
    ?_, ?_, subset_univ _, hrho_le, subset_univ _,
    ⟨(1 : ℝ), ⟨mem_univ _, by rw [hϱ_eq]; norm_num [mem_closedBall, x_star]⟩,
      by norm_num [T], by norm_num [x_star]⟩⟩
  · ext
    rw [hfderiv x_star]
    simp [A, x_star]
  · intro x _
    rw [hnorm_diff x x_star, Real.norm_eq_abs, Real.rpow_one]
  · intro x _ y _
    rw [hnorm_diff x y, Real.norm_eq_abs, Real.rpow_one]

/-! ### 2. Hammerstein Equation (`\label{eqn:42a}`) and Example 4.3 (Table 3 / `\label{tab:6}`) -/

private lemma hammerstein_fderiv_const_diff_ge (c₁ c₂ : ℝ) :
    |(hammersteinNonlinDeriv c₁ - hammersteinNonlinDeriv c₂) / 8| ≤
      ‖fderiv ℝ hammersteinOp (ContinuousMap.const unitInterval c₁) -
        fderiv ℝ hammersteinOp (ContinuousMap.const unitInterval c₂)‖ := by
  let x := ContinuousMap.const unitInterval c₁
  let y := ContinuousMap.const unitInterval c₂
  let u := ContinuousMap.const unitInterval (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := by
    apply le_antisymm
    · refine (ContinuousMap.norm_le _ (by norm_num)).2 fun t ↦ ?_
      simp [u]
    · have h0 := u.norm_coe_le_norm ⟨0, by norm_num⟩
      simp [u] at h0 ⊢
  let L := fderiv ℝ hammersteinOp x - fderiv ℝ hammersteinOp y
  have h1 : ‖L u‖ ≤ ‖L‖ := ContinuousLinearMap.unit_le_opNorm L u hu_norm.le
  let s : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 : |(L u) s| ≤ ‖L u‖ := by
    simpa [Real.norm_eq_abs] using (L u).norm_coe_le_norm s
  have hfx : fderiv ℝ hammersteinOp x = hammersteinDeriv x :=
    (hasFDerivAt_hammersteinOp x).fderiv
  have hfy : fderiv ℝ hammersteinOp y = hammersteinDeriv y :=
    (hasFDerivAt_hammersteinOp y).fderiv
  have hmx : continuousMapMulOp (nemytskiiHammersteinDeriv x) u =
      ContinuousMap.const unitInterval (hammersteinNonlinDeriv c₁) := by
    ext t
    simp [continuousMapMulOp_apply, nemytskiiHammersteinDeriv_apply, x, u]
  have hmy : continuousMapMulOp (nemytskiiHammersteinDeriv y) u =
      ContinuousMap.const unitInterval (hammersteinNonlinDeriv c₂) := by
    ext t
    simp [continuousMapMulOp_apply, nemytskiiHammersteinDeriv_apply, y, u]
  have hG_const : ∀ d : ℝ,
      greenLinearOp (ContinuousMap.const unitInterval d) s = d / 8 := by
    intro d
    rw [greenLinearOp_apply, greenIntegral_def]
    have hmul : (∫ t in (0 : ℝ)..1, greenKernel (s : ℝ) t *
          (ContinuousMap.const unitInterval d) (Set.projIcc 0 1 zero_le_one t)) =
        d * ∫ t in (0 : ℝ)..1, greenKernel (s : ℝ) t := by
      have hcongr : ∀ t : ℝ,
          greenKernel (s : ℝ) t *
            (ContinuousMap.const unitInterval d) (Set.projIcc 0 1 zero_le_one t) =
            d * greenKernel (s : ℝ) t := fun t ↦ by
        simp only [ContinuousMap.const_apply]
        ring
      simp_rw [hcongr, intervalIntegral.integral_const_mul]
    rw [hmul, integral_greenKernel_eq s.2]
    change d * ((1 / 2 : ℝ) * (1 - 1 / 2) / 2) = d / 8
    ring
  have hLu_s : (L u) s = (hammersteinNonlinDeriv c₂ - hammersteinNonlinDeriv c₁) / 8 := by
    dsimp only [L]
    simp only [sub_apply, hfx, hfy, hammersteinDeriv_def, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousMap.sub_apply, hmx, hmy, hG_const]
    ring
  have habs_eq : |(hammersteinNonlinDeriv c₁ - hammersteinNonlinDeriv c₂) / 8| = |(L u) s| := by
    rw [hLu_s, ← abs_neg]
    congr 1
    ring
  exact habs_eq.trans_le (h2.trans h1)

/-- Disproof of the claimed exponent `3 / 2` Hammerstein derivative bound on nonnegative
constant functions `x ≡ 1`, `y ≡ 3 / 4` in `closedBall 0 1 ⊂ C(unitInterval, ℝ)`. -/
theorem hammerstein_eqn42a_counterexample :
    let x : C(unitInterval, ℝ) := ContinuousMap.const unitInterval 1
    let y : C(unitInterval, ℝ) := ContinuousMap.const unitInterval (3 / 4)
    x ∈ closedBall (0 : C(unitInterval, ℝ)) 1 ∧
      y ∈ closedBall (0 : C(unitInterval, ℝ)) 1 ∧
      (∀ t : unitInterval, 0 ≤ x t ∧ 0 ≤ y t) ∧
      (1 / 8 : ℝ) * ((5 / 2 : ℝ) * ‖x - y‖ ^ (3 / 2 : ℝ) + ‖x - y‖) <
        ‖fderiv ℝ hammersteinOp x - fderiv ℝ hammersteinOp y‖ := by
  intro x y
  have hx_norm : ‖x‖ ≤ 1 := (ContinuousMap.norm_le _ (by norm_num)).2 fun t ↦ by simp [x]
  have hy_norm : ‖y‖ ≤ 1 := (ContinuousMap.norm_le _ (by norm_num)).2 fun t ↦ by
    simp only [y, ContinuousMap.const_apply, Real.norm_eq_abs]
    norm_num
  have hxy_norm : ‖x - y‖ = 1 / 4 := by
    apply le_antisymm
    · refine (ContinuousMap.norm_le _ (by norm_num)).2 fun t ↦ ?_
      simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, x, y, Real.norm_eq_abs]
      norm_num
    · have h0 := (x - y).norm_coe_le_norm ⟨0, by norm_num⟩
      have hval : ‖(x - y) ⟨0, by norm_num⟩‖ = 1 / 4 := by
        simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, x, y, Real.norm_eq_abs]
        norm_num
      linarith
  have hrpow14 : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
    have hsplit : (3 / 2 : ℝ) = 3 * (1 / 2 : ℝ) := by norm_num
    rw [hsplit, mul_comm, Real.rpow_mul (by norm_num), ← Real.sqrt_eq_rpow]
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    rw [hsqrt]
    norm_num
  have hrpow34_lt : (3 / 4 : ℝ) ^ (3 / 2 : ℝ) < 3 / 4 := by
    have hsplit : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsqrt : Real.sqrt (3 / 4 : ℝ) < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  have hderiv1 : hammersteinNonlinDeriv 1 = 7 / 2 := by
    rw [hammersteinNonlinDeriv_def, max_eq_left (by norm_num), Real.one_rpow]
    norm_num
  have hderiv34 : hammersteinNonlinDeriv (3 / 4) < 21 / 8 := by
    rw [hammersteinNonlinDeriv_def, max_eq_left (by norm_num)]
    linarith
  have hge := hammerstein_fderiv_const_diff_ge 1 (3 / 4)
  have hlt_rhs : (7 / 64 : ℝ) < ‖fderiv ℝ hammersteinOp x - fderiv ℝ hammersteinOp y‖ := by
    have h1 : (7 / 8 : ℝ) < hammersteinNonlinDeriv 1 - hammersteinNonlinDeriv (3 / 4) := by
      linarith
    have h2 : (7 / 64 : ℝ) < (hammersteinNonlinDeriv 1 - hammersteinNonlinDeriv (3 / 4)) / 8 := by
      linarith
    exact h2.trans_le (le_trans (le_abs_self _) hge)
  have hlhs_eq : (1 / 8 : ℝ) * ((5 / 2 : ℝ) * ‖x - y‖ ^ (3 / 2 : ℝ) + ‖x - y‖) = 9 / 128 := by
    rw [hxy_norm, hrpow14]
    norm_num
  refine ⟨by simpa [mem_closedBall, dist_zero_right] using hx_norm,
    by simpa [mem_closedBall, dist_zero_right] using hy_norm,
    fun t ↦ ⟨by simp [x], by simp only [y, ContinuousMap.const_apply]; norm_num⟩, ?_⟩
  linarith

/-- Disproof of the Lipschitz bound with `hammersteinKappa` on `ball 0 1 ⊂ C(unitInterval, ℝ)`
using nonnegative constants `x ≡ (99 / 100)^2` and `y ≡ (98 / 100)^2`. -/
theorem hammerstein_unit_ball_lip_counterexample :
    let x : C(unitInterval, ℝ) := ContinuousMap.const unitInterval ((99 / 100 : ℝ) ^ 2)
    let y : C(unitInterval, ℝ) := ContinuousMap.const unitInterval ((98 / 100 : ℝ) ^ 2)
    x ∈ ball (0 : C(unitInterval, ℝ)) 1 ∧
      y ∈ ball (0 : C(unitInterval, ℝ)) 1 ∧
      (∀ t : unitInterval, 0 ≤ x t ∧ 0 ≤ y t) ∧
      hammersteinKappa * ‖x - y‖ < ‖fderiv ℝ hammersteinOp x - fderiv ℝ hammersteinOp y‖ := by
  intro x y
  have hx_norm : ‖x‖ < 1 := by
    have hle : ‖x‖ ≤ (99 / 100 : ℝ) ^ 2 :=
      (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ by
        simp only [x, ContinuousMap.const_apply, Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity)]
    linarith [show (99 / 100 : ℝ) ^ 2 < 1 by norm_num]
  have hy_norm : ‖y‖ < 1 := by
    have hle : ‖y‖ ≤ (98 / 100 : ℝ) ^ 2 :=
      (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ by
        simp only [y, ContinuousMap.const_apply, Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity)]
    linarith [show (98 / 100 : ℝ) ^ 2 < 1 by norm_num]
  have hxy_norm : ‖x - y‖ = (99 / 100 : ℝ) ^ 2 - (98 / 100 : ℝ) ^ 2 := by
    apply le_antisymm
    · refine (ContinuousMap.norm_le _ (by norm_num)).2 fun t ↦ ?_
      simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, x, y, Real.norm_eq_abs]
      rw [abs_of_nonneg (by norm_num)]
    · have h0 := (x - y).norm_coe_le_norm ⟨0, by norm_num⟩
      have hval : ‖(x - y) ⟨0, by norm_num⟩‖ = (99 / 100 : ℝ) ^ 2 - (98 / 100 : ℝ) ^ 2 := by
        simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, x, y, Real.norm_eq_abs]
        rw [abs_of_nonneg (by norm_num)]
      linarith
  have hrpow_sq : ∀ r : ℝ, 0 ≤ r → (r ^ 2) ^ (3 / 2 : ℝ) = r ^ 3 := by
    intro r hr
    have h2 : r ^ 2 = r ^ (2 : ℝ) := (Real.rpow_natCast r 2).symm
    rw [h2, ← Real.rpow_mul hr]
    norm_num
  have hd1 : hammersteinNonlinDeriv ((99 / 100 : ℝ) ^ 2) =
      (5 / 2 : ℝ) * (99 / 100 : ℝ) ^ 3 + (99 / 100 : ℝ) ^ 2 := by
    rw [hammersteinNonlinDeriv_def, max_eq_left (by positivity), hrpow_sq _ (by norm_num)]
  have hd2 : hammersteinNonlinDeriv ((98 / 100 : ℝ) ^ 2) =
      (5 / 2 : ℝ) * (98 / 100 : ℝ) ^ 3 + (98 / 100 : ℝ) ^ 2 := by
    rw [hammersteinNonlinDeriv_def, max_eq_left (by positivity), hrpow_sq _ (by norm_num)]
  have hge := hammerstein_fderiv_const_diff_ge ((99 / 100 : ℝ) ^ 2) ((98 / 100 : ℝ) ^ 2)
  have hsqrt_hi : Real.sqrt 2 < 1.414214 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.414214)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hκ_hi : hammersteinKappa < (1 / 8 : ℝ) * ((5 / 2 : ℝ) * 1.414214 + 1) := by
    rw [hammersteinKappa_def]
    linarith
  have hlhs_lt : hammersteinKappa * ‖x - y‖ < 0.0112 := by
    rw [hxy_norm]
    have h1 : hammersteinKappa * ((99 / 100 : ℝ) ^ 2 - (98 / 100 : ℝ) ^ 2) ≤
        ((1 / 8 : ℝ) * ((5 / 2 : ℝ) * 1.414214 + 1)) *
          ((99 / 100 : ℝ) ^ 2 - (98 / 100 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hκ_hi.le (by norm_num)
    linarith [show ((1 / 8 : ℝ) * ((5 / 2 : ℝ) * 1.414214 + 1)) *
        ((99 / 100 : ℝ) ^ 2 - (98 / 100 : ℝ) ^ 2) < 0.0112 by norm_num]
  have hrhs_gt : 0.0112 < (hammersteinNonlinDeriv ((99 / 100 : ℝ) ^ 2) -
      hammersteinNonlinDeriv ((98 / 100 : ℝ) ^ 2)) / 8 := by
    rw [hd1, hd2]
    norm_num
  refine ⟨by simpa [mem_ball, dist_zero_right] using hx_norm,
    by simpa [mem_ball, dist_zero_right] using hy_norm,
    fun _ ↦ ⟨by dsimp only [x, ContinuousMap.const_apply]; positivity,
      by dsimp only [y, ContinuousMap.const_apply]; positivity⟩, ?_⟩
  exact hlhs_lt.trans (hrhs_gt.trans_le ((le_abs_self _).trans hge))

/-- Verification that `0.378541` exceeds `lipRho3 hammersteinKappa hammersteinKappa` (with
`1 < lipEta3 ... 0.378541`) and `0.363397` exceeds `lipRho hammersteinKappa hammersteinKappa`
(with `1 < lipEta4 ... 0.363397`). -/
theorem hammerstein_table6_rho3_rho4_erratum :
    lipRho3 hammersteinKappa hammersteinKappa < 0.378541 ∧
      1 < lipEta3 hammersteinKappa hammersteinKappa 0.378541 ∧
      lipRho hammersteinKappa hammersteinKappa < 0.363397 ∧
      1 < lipEta4 hammersteinKappa hammersteinKappa 0.363397 := by
  have htabs := hammerstein_table6_radii
  set kLo : ℝ := (1 / 8 : ℝ) * ((5 / 2 : ℝ) * 1.414213 + 1)
  set kHi : ℝ := (1 / 8 : ℝ) * ((5 / 2 : ℝ) * 1.414214 + 1)
  have hsqrt_lo : (1.414213 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.414213)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_hi : Real.sqrt 2 < 1.414214 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.414214)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hkLo_pos : 0 < kLo := by norm_num [kLo]
  have hk_lo : kLo ≤ hammersteinKappa := by
    rw [hammersteinKappa_def]; dsimp only [kLo]; linarith
  have hk_hi : hammersteinKappa ≤ kHi := by
    rw [hammersteinKappa_def]; dsimp only [kHi]; linarith
  have hk_pos : 0 < hammersteinKappa := hkLo_pos.trans_le hk_lo
  have heta3 : 1 < lipEta3 hammersteinKappa hammersteinKappa 0.378541 := by
    have hden_hi : kHi * (0.378541 : ℝ) < 1 := by dsimp only [kHi]; norm_num
    have hden_κ : hammersteinKappa * (0.378541 : ℝ) < 1 :=
      (mul_le_mul_of_nonneg_right hk_hi (by norm_num)).trans_lt hden_hi
    have hp_hi : lipP kHi kHi 0.378541 < 1 := by
      rw [lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num
    have hp_κ := (lipEta1_mono_param (a := (0.378541 : ℝ)) hk_pos.le hk_hi (by norm_num)
      hden_hi).2.2.trans_lt hp_hi
    have hm2_hi : kHi * lipEta2 kHi kHi 0.378541 * 0.378541 < 1 := by
      rw [lipEta2_def, lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num
    have hm2_κ : hammersteinKappa * lipEta2 hammersteinKappa hammersteinKappa 0.378541 *
        0.378541 < 1 := by
      have hm := lipEta2_mono_param (a := (0.378541 : ℝ)) hk_pos.le hk_hi (by norm_num)
        hden_hi hp_hi
      have h1 : hammersteinKappa * lipEta2 hammersteinKappa hammersteinKappa 0.378541 ≤
          kHi * lipEta2 kHi kHi 0.378541 :=
        mul_le_mul hk_hi hm.2 hm.1 (by linarith)
      nlinarith
    have hmono := (lipEta3_mono_param (a := (0.378541 : ℝ)) hkLo_pos.le hk_lo (by norm_num)
      hden_κ hp_κ hm2_κ).2
    have hlo : 1 < lipEta3 kLo kLo 0.378541 := by
      rw [lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]; dsimp only [kLo]; norm_num
    linarith
  have heta4 : 1 < lipEta4 hammersteinKappa hammersteinKappa 0.363397 := by
    have hden_hi : kHi * (0.363397 : ℝ) < 1 := by dsimp only [kHi]; norm_num
    have hden_κ : hammersteinKappa * (0.363397 : ℝ) < 1 :=
      (mul_le_mul_of_nonneg_right hk_hi (by norm_num)).trans_lt hden_hi
    have hp_hi : lipP kHi kHi 0.363397 < 1 := by
      rw [lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num
    have hp_κ := (lipEta1_mono_param (a := (0.363397 : ℝ)) hk_pos.le hk_hi (by norm_num)
      hden_hi).2.2.trans_lt hp_hi
    have hm2_hi : kHi * lipEta2 kHi kHi 0.363397 * 0.363397 < 1 := by
      rw [lipEta2_def, lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num
    have hm2_κ : hammersteinKappa * lipEta2 hammersteinKappa hammersteinKappa 0.363397 *
        0.363397 < 1 := by
      have hm := lipEta2_mono_param (a := (0.363397 : ℝ)) hk_pos.le hk_hi (by norm_num)
        hden_hi hp_hi
      have h1 : hammersteinKappa * lipEta2 hammersteinKappa hammersteinKappa 0.363397 ≤
          kHi * lipEta2 kHi kHi 0.363397 :=
        mul_le_mul hk_hi hm.2 hm.1 (by linarith)
      nlinarith
    have hm3_hi : kHi * lipEta3 kHi kHi 0.363397 * 0.363397 < 1 := by
      rw [lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num
    have hm3_κ : hammersteinKappa * lipEta3 hammersteinKappa hammersteinKappa 0.363397 *
        0.363397 < 1 := by
      have hm := lipEta3_mono_param (a := (0.363397 : ℝ)) hk_pos.le hk_hi (by norm_num)
        hden_hi hp_hi hm2_hi
      have h1 : hammersteinKappa * lipEta3 hammersteinKappa hammersteinKappa 0.363397 ≤
          kHi * lipEta3 kHi kHi 0.363397 :=
        mul_le_mul hk_hi hm.2 hm.1 (by linarith)
      nlinarith
    have hmono := (lipEta4_mono_param (a := (0.363397 : ℝ)) hkLo_pos.le hk_lo (by norm_num)
      hden_κ hp_κ hm2_κ hm3_κ).2
    have hlo : 1 < lipEta4 kLo kLo 0.363397 := by
      rw [lipEta4_def, lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]
      dsimp only [kLo]; norm_num
    linarith
  exact ⟨htabs.2.2.1.2.trans (by norm_num), heta3, htabs.2.2.2.2.trans (by norm_num), heta4⟩

/-! ### 3. Example 4.1 (`x = 0` Root and Endpoint Lipschitz Bound) and Example 4.2 (Planck) -/

/-- Disproof of uniqueness on `[-1 / 2, 5 / 2]` for `ex1Fun`: `0 ∈ [-1 / 2, 5 / 2]` is a
second root distinct from `x* = 1`. -/
theorem ex1_nonunique_zero_counterexample :
    (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (5 / 2) ∧ ex1Fun 0 = 0 ∧ (0 : ℝ) ≠ 1 :=
  ⟨by norm_num, ex1Fun_zero, by norm_num⟩

private lemma log_five_halves_gt : (0.91629018 : ℝ) < Real.log (5 / 2) := by
  have hlog_54 : (0.223143 : ℝ) < Real.log (5 / 4) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hb := Real.exp_bound (x := (0.223143 : ℝ)) (by norm_num) (n := 6) (by norm_num)
    have hsum : (∑ m ∈ Finset.range 6, (0.223143 : ℝ) ^ m / (m.factorial : ℝ)) =
        1 + 0.223143 + 0.223143 ^ 2 / 2 + 0.223143 ^ 3 / 6 +
          0.223143 ^ 4 / 24 + 0.223143 ^ 5 / 120 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at hb
    have hsub := (abs_sub_le_iff.mp hb).1
    norm_num [Nat.factorial] at hsub
    linarith
  have hsplit : Real.log (5 / 2 : ℝ) = Real.log 2 + Real.log (5 / 4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hsplit]
  linarith [Real.log_two_gt_d9]

/-- Counterexample showing that the Lipschitz constant `96.6628` fails on `(-1 / 2, 5 / 2)`
for `ex1Fun`: near `5 / 2`, `|ex1FirstDeriv x - ex1FirstDeriv y| / 3` strictly exceeds
`96.6628 * |x - y|`. -/
theorem ex1_lip_const_counterexample :
    ∃ x ∈ Ioo (-1 / 2 : ℝ) (5 / 2), ∃ y ∈ Ioo (-1 / 2 : ℝ) (5 / 2),
      96.6628 * |x - y| < |ex1FirstDeriv x - ex1FirstDeriv y| / 3 := by
  let a : ℝ := 2.4999998
  let b : ℝ := 2.4999999
  have ha_mem : a ∈ Ioo (-1 / 2 : ℝ) (5 / 2) := by norm_num [a]
  have hb_mem : b ∈ Ioo (-1 / 2 : ℝ) (5 / 2) := by norm_num [b]
  have hab : a < b := by norm_num [a, b]
  have hcont : ContinuousOn ex1FirstDeriv (Icc a b) :=
    fun z _ ↦ (hasDerivAt_ex1FirstDeriv z).continuousAt.continuousWithinAt
  have hdiff : ∀ z ∈ Ioo a b, HasDerivAt ex1FirstDeriv (ex1SecondDeriv z) z :=
    fun z _ ↦ hasDerivAt_ex1FirstDeriv z
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ex1FirstDeriv ex1SecondDeriv hab
    hcont hdiff
  have hc_ge : a < c := hc_mem.1
  have hc_pos : 0 < c := by dsimp only [a] at hc_ge; linarith
  have hc_le_b : c < 5 / 2 := hc_mem.2.trans (by norm_num [b])
  have hlog_c : (0.9162900 : ℝ) < Real.log c := by
    have hmv : Real.log (5 / 2 : ℝ) - Real.log c ≤ (5 / 2 - c) / c := by
      have hdiff_log : Real.log (5 / 2 : ℝ) - Real.log c = Real.log ((5 / 2 : ℝ) / c) :=
        (Real.log_div (by norm_num) hc_pos.ne').symm
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 5 / 2) hc_pos)
      have hsub : (5 / 2 : ℝ) / c - 1 = (5 / 2 - c) / c := by field_simp
      rw [hdiff_log, ← hsub]
      exact h1
    have ha_pos : (0 : ℝ) < a := by norm_num [a]
    have hc_sub_le : 5 / 2 - c ≤ 5 / 2 - a := sub_le_sub_left hc_ge.le (5 / 2)
    have hstep : (5 / 2 - c) / c ≤ (5 / 2 - a) / a :=
      div_le_div₀ (by norm_num [a]) hc_sub_le ha_pos hc_ge.le
    have hnum : (5 / 2 - a) / a < (0.0000001 : ℝ) := by norm_num [a]
    linarith [log_five_halves_gt]
  have hf2_gt : 3 * 96.6628 < ex1SecondDeriv c := by
    rw [ex1SecondDeriv_eq_of_ne_zero hc_pos.ne']
    have hsq : Real.log (c ^ 2) = 2 * Real.log c := by rw [Real.log_pow]; ring
    rw [hsq]
    have hc_lo : (2.4999998 : ℝ) < c := hc_ge
    have hterm1 : 12 * (2.4999998 : ℝ) * 0.9162900 < 6 * c * (2 * Real.log c) := by
      nlinarith
    have hpoly : 20 * (2.4999998 : ℝ) ^ 3 - 12 * (2.4999998 : ℝ) ^ 2 + 10 * 2.4999998 <
        20 * c ^ 3 - 12 * c ^ 2 + 10 * c := by
      have h1 : (2.4999998 : ℝ) ^ 2 < c ^ 2 := by nlinarith
      have h2 : (2.4999998 : ℝ) ^ 3 < c ^ 3 := by nlinarith
      have h3 : 20 * c ^ 3 - 12 * c ^ 2 - (20 * 2.4999998 ^ 3 - 12 * 2.4999998 ^ 2) =
          (c - 2.4999998) * (20 * (c ^ 2 + 2.4999998 * c + 2.4999998 ^ 2) -
            12 * (c + 2.4999998)) := by ring
      have hpos : 0 < 20 * (c ^ 2 + 2.4999998 * c + 2.4999998 ^ 2) - 12 * (c + 2.4999998) := by
        nlinarith
      nlinarith
    linarith [show (3 * 96.6628 : ℝ) < 12 * 2.4999998 * 0.9162900 +
        (20 * 2.4999998 ^ 3 - 12 * 2.4999998 ^ 2 + 10 * 2.4999998) by norm_num]
  have hslope : 3 * 96.6628 * (b - a) < ex1FirstDeriv b - ex1FirstDeriv a := by
    have hba : 0 < b - a := sub_pos.mpr hab
    rw [hc_eq] at hf2_gt
    exact (lt_div_iff₀ hba).mp hf2_gt
  refine ⟨b, hb_mem, a, ha_mem, ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba_abs : |b - a| = b - a := abs_of_pos hba
  have hf_pos : 0 < ex1FirstDeriv b - ex1FirstDeriv a := (mul_pos (by norm_num) hba).trans hslope
  have hf_abs : |ex1FirstDeriv b - ex1FirstDeriv a| = ex1FirstDeriv b - ex1FirstDeriv a :=
    abs_of_pos hf_pos
  rw [hba_abs, hf_abs]
  linarith

/-- Counterexample showing that for any domain `D` containing
`ball planckRoot (lipRho 0.0608658 0.094888)`, the point `3` lies in `D` and strictly violates
the Lipschitz center condition with `κ₀ = 0.0608658`. -/
theorem planck_domain_kappa0_counterexample {D : Set ℝ}
    (hBall : ball planckRoot (lipRho 0.0608658 0.094888) ⊆ D)
    {A : ℝ ≃L[ℝ] ℝ} (hA : fderiv ℝ planckFun planckRoot = (A : ℝ →L[ℝ] ℝ)) :
    (3 : ℝ) ∈ D ∧
      0.0608658 * ‖(3 : ℝ) - planckRoot‖ <
        ‖(A.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ planckFun 3 - fderiv ℝ planckFun planckRoot)‖ := by
  obtain ⟨hx_Ioo, _, hx_deriv⟩ := planckRoot_spec
  have hrho_gt : (2.45971 : ℝ) < lipRho 0.0608658 0.094888 := planck_table5_radii.2.2.2.1
  have h3_ball : (3 : ℝ) ∈ ball planckRoot (lipRho 0.0608658 0.094888) := by
    rw [mem_ball, Real.dist_eq, abs_of_neg (by linarith [hx_Ioo.1])]
    linarith [hx_Ioo.2]
  have h3_D : (3 : ℝ) ∈ D := hBall h3_ball
  let fp := 1 / 5 - Real.exp (-planckRoot)
  have hfp_pos : 0 < fp := by dsimp only [fp]; linarith [hx_deriv.1]
  have hA1 : (A : ℝ →L[ℝ] ℝ) 1 = fp := by
    rw [← hA, (hasDerivAt_planckFun planckRoot).hasFDerivAt.fderiv]
    simp [fp]
  have hAsymm1 : A.symm 1 = fp⁻¹ := by
    apply A.injective
    rw [A.apply_symm_apply]
    have hsmul : A (fp⁻¹ • (1 : ℝ)) = fp⁻¹ • A 1 := A.map_smul fp⁻¹ 1
    have heq : A fp⁻¹ = 1 := by
      rw [show fp⁻¹ = fp⁻¹ • (1 : ℝ) from (mul_one fp⁻¹).symm.trans (smul_eq_mul fp⁻¹ 1).symm,
        hsmul, show (A 1 : ℝ) = (A : ℝ →L[ℝ] ℝ) 1 from rfl, hA1,
        smul_eq_mul, inv_mul_cancel₀ hfp_pos.ne']
    exact heq.symm
  have hexp3 : Real.exp (-3 : ℝ) ≤ 0.049788 := by
    have h1 : Real.exp (-3 : ℝ) = (Real.exp (-1 : ℝ)) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : (Real.exp (-1 : ℝ)) ^ 3 ≤ (0.3678794412 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_d9.le 3
    linarith [show (0.3678794412 : ℝ) ^ 3 ≤ 0.049788 by norm_num]
  have hexp_root_ge : (0.006977 : ℝ) ≤ Real.exp (-planckRoot) := by
    have h1 : Real.exp (-planckRoot) = (1 / 5 - fp) := by dsimp only [fp]; ring
    linarith [hx_deriv.2]
  have hnum_ge : (0.0428 : ℝ) ≤ Real.exp (-3 : ℝ) - Real.exp (-planckRoot) := by
    have hexp3_ge : (0.049787 : ℝ) ≤ Real.exp (-3 : ℝ) := by
      have hsplit : Real.exp (-3 : ℝ) = ((Real.exp 1) ^ 3)⁻¹ := by
        rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
      have he : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      rw [hsplit]
      have hdiv : ((2.7182818286 : ℝ) ^ 3)⁻¹ ≤ ((Real.exp 1) ^ 3)⁻¹ :=
        inv_anti₀ (by positivity) he.le
      linarith [show (0.049787 : ℝ) ≤ ((2.7182818286 : ℝ) ^ 3)⁻¹ by norm_num]
    have hexp_root_le : Real.exp (-planckRoot) ≤ 0.00698 := by
      dsimp only [fp] at *
      linarith [hx_deriv.1]
    linarith
  have hval_eval : ((A.symm : ℝ →L[ℝ] ℝ).comp
      (fderiv ℝ planckFun 3 - fderiv ℝ planckFun planckRoot)) 1 =
      fp⁻¹ * (Real.exp (-planckRoot) - Real.exp (-3 : ℝ)) := by
    rw [ContinuousLinearMap.comp_apply, sub_apply,
      (hasDerivAt_planckFun 3).hasFDerivAt.fderiv,
      (hasDerivAt_planckFun planckRoot).hasFDerivAt.fderiv]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, one_mul]
    have hdiff : (1 / 5 - Real.exp (-3 : ℝ)) - (1 / 5 - Real.exp (-planckRoot)) =
        (Real.exp (-planckRoot) - Real.exp (-3 : ℝ)) • (1 : ℝ) := by
      rw [smul_eq_mul, mul_one]; ring
    rw [hdiff, map_smul, hAsymm1, smul_eq_mul]
    ring
  have hnorm_ge : (Real.exp (-3 : ℝ) - Real.exp (-planckRoot)) / fp ≤
      ‖(A.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ planckFun 3 - fderiv ℝ planckFun planckRoot)‖ := by
    have h1 := ContinuousLinearMap.unit_le_opNorm
      ((A.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ planckFun 3 - fderiv ℝ planckFun planckRoot))
      (1 : ℝ) (by norm_num)
    rw [hval_eval, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hfp_pos,
      abs_sub_comm, abs_of_nonneg (by linarith)] at h1
    calc (Real.exp (-3 : ℝ) - Real.exp (-planckRoot)) / fp
        = fp⁻¹ * (Real.exp (-3 : ℝ) - Real.exp (-planckRoot)) := by ring
      _ ≤ _ := h1
  have hfp_le : fp ≤ 0.19302286 := hx_deriv.2.le
  have hlhs_lt : 0.0608658 * ‖(3 : ℝ) - planckRoot‖ < 0.12 := by
    rw [Real.norm_eq_abs, abs_of_neg (by linarith [hx_Ioo.1])]
    linarith [hx_Ioo.2]
  have hrhs_gt : 0.12 < (Real.exp (-3 : ℝ) - Real.exp (-planckRoot)) / fp := by
    rw [lt_div_iff₀ hfp_pos]
    linarith
  exact ⟨h3_D, hlhs_lt.trans (hrhs_gt.trans_le hnorm_ge)⟩

end Papers.arxiv_2112_04080.SeventhOrderConvergence

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "Asymptotics of some integrals
   involving modified Bessel and hyper-Bessel functions", arXiv:2102.02663,
   https://arxiv.org/abs/2102.02663. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.HyperBesselAsymptotics

import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Appendix: Large-Argument Asymptotics of the Hyper-Bessel Function and Errata

This module formalizes Section 4 (`main.tex:327–330`) and the Appendix (`main.tex:422–457`) of
R. B. Paris, *Asymptotics of some integrals involving modified Bessel and hyper-Bessel functions*
(`arXiv:2102.02663`):

1. **Repaired leading asymptotics (`\ref{a1}`, `main.tex:328, 449–452`)**:
   `appendix_hyperBessel_asymp` proves both the `O`-remainder and `o`-remainder asymptotic
   relations for `Hypergeometric.hyperBessel σ x` (`m ≥ 2`, `∀ j, -1 < σ j`) with the repaired
   phase parameter `\vartheta = -m / 2 - \sum_{j=1}^m \sigma_j`
   (`Hypergeometric.hyperBesselAsympTheta σ`).
2. **Normalized hyper-Bessel leading formula (`main.tex:436, 445–446`)**:
   `appendix_normHyperBessel_asymp` verifies the algebraic identity between
   `Hypergeometric.normHyperBesselAsympLeading σ x` and the `2 A_0 \prod \Gamma(\sigma_j + 1)
   x^\vartheta e^{x \cos(\pi / \kappa)} \cos(x \sin(\pi / \kappa) + \pi \vartheta / \kappa)` form
   with repaired `\vartheta` and `A_0 = (2\pi)^{-m/2} \kappa^{-1/2 - \vartheta}`, together with
   the `O` and `o` remainder bounds.
3. **Order-`1` specialization (`main.tex:454–455`)**:
   `appendix_hyperBessel_asymp_finOne` recovers the classical Hankel leading behavior of `J_\nu(x)`
   for `-1 < \nu`.
4. **Appendix errata witnesses (`main.tex:328, 432, 436, 446, 450`)**:
   - `erratum_L432_L450_theta_sign`: refutes the printed `(\ref{a0})` formula
     `\vartheta = -m / 2 + \sum \sigma_j` in `(\ref{a1})` at `m = 1, \sigma = ![1]` and
     `m = 2, \sigma = ![1, 0]`.
   - `erratum_L446_normHyperBessel_scale`: refutes the `main.tex:446` asymptotic with printed
     `\vartheta = -m / 2 + \sum \sigma_j` at `m = 2, \sigma = ![1, 0]`, both against the true
     amplitude scale `x^{-2} e^{x \cos(\pi / 3)}` and against the printed scale
     `e^{x \cos(\pi / 3)}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_02663

open Asymptotics Filter
open scoped BigOperators Topology

/-! ### 1. Repaired Large-Argument Asymptotics (`\ref{a1}`, `main.tex:328, 436–455`) -/

/-- **Leading asymptotic behavior of the hyper-Bessel function** (`\ref{a1}`, `main.tex:328,
449–452`) for `m ≥ 2` and `∀ j, -1 < σ j`, using the repaired phase parameter
`\vartheta = -m / 2 - \sum_{j=1}^m \sigma_j` (`Hypergeometric.hyperBesselAsympTheta σ`). -/
theorem appendix_hyperBessel_asymp {m : ℕ} (hm : 2 ≤ m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    (fun x : ℝ ↦ Hypergeometric.hyperBessel σ x -
        (2 * (2 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt ((m : ℝ) + 1)) *
          (x / ((m : ℝ) + 1)) ^ (-(m : ℝ) / 2) *
          Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1))) *
          Real.cos (x * Real.sin (Real.pi / ((m : ℝ) + 1)) +
            Real.pi * Hypergeometric.hyperBesselAsympTheta σ / ((m : ℝ) + 1)))
      =O[atTop]
      (fun x : ℝ ↦ x ^ (-(m : ℝ) / 2 - 1 / 2) *
        Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1)))) ∧
    (fun x : ℝ ↦ Hypergeometric.hyperBessel σ x -
        (2 * (2 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt ((m : ℝ) + 1)) *
          (x / ((m : ℝ) + 1)) ^ (-(m : ℝ) / 2) *
          Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1))) *
          Real.cos (x * Real.sin (Real.pi / ((m : ℝ) + 1)) +
            Real.pi * Hypergeometric.hyperBesselAsympTheta σ / ((m : ℝ) + 1)))
      =o[atTop]
      (fun x : ℝ ↦ x ^ (-(m : ℝ) / 2) *
        Real.exp (x * Real.cos (Real.pi / ((m : ℝ) + 1)))) :=
  ⟨(Hypergeometric.isBigO_hyperBessel_sub_hyperBesselAsympLeading hm hσ).congr_left fun _ ↦ by
      rw [Hypergeometric.hyperBesselAsympLeading_apply],
   (Hypergeometric.isLittleO_hyperBessel_sub_hyperBesselAsympLeading hm hσ).congr_left fun _ ↦ by
      rw [Hypergeometric.hyperBesselAsympLeading_apply]⟩

/-- **Leading asymptotic behavior of `{}_0F_m(-(x / \kappa)^\kappa)`** (`main.tex:436, 445–446`)
for `m ≥ 2` and `∀ j, -1 < σ j` with repaired `\vartheta = -m / 2 - \sum_{j=1}^m \sigma_j` and
`A_0 = (2\pi)^{-m/2} \kappa^{-1/2 - \vartheta}`: proves the exact pointwise algebraic identity with
`Hypergeometric.normHyperBesselAsympLeading σ x` for `0 < x`, together with the `O` and `o`
asymptotic error bounds as `x → +∞`. -/
theorem appendix_normHyperBessel_asymp {m : ℕ} (hm : 2 ≤ m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    let κ : ℝ := (m : ℝ) + 1
    let θ : ℝ := Hypergeometric.hyperBesselAsympTheta σ
    let A₀ : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2) * κ ^ (-(1 / 2 : ℝ) - θ)
    let lead : ℝ → ℝ := fun x ↦
      2 * A₀ * (∏ j : Fin m, Real.Gamma (σ j + 1)) * x ^ θ *
        Real.exp (x * Real.cos (Real.pi / κ)) *
        Real.cos (x * Real.sin (Real.pi / κ) + Real.pi * θ / κ)
    (∀ x : ℝ, 0 < x → Hypergeometric.normHyperBesselAsympLeading σ x = lead x) ∧
      (fun x : ℝ ↦ Hypergeometric.normHyperBessel σ x - lead x) =O[atTop]
        (fun x : ℝ ↦ x ^ (θ - 1 / 2) * Real.exp (x * Real.cos (Real.pi / κ))) ∧
      (fun x : ℝ ↦ Hypergeometric.normHyperBessel σ x - lead x) =o[atTop]
        (fun x : ℝ ↦ x ^ θ * Real.exp (x * Real.cos (Real.pi / κ))) := by
  intro κ θ A₀ lead
  have hκ : 0 < κ := by positivity
  have hlead (x : ℝ) (hx : 0 < x) :
      Hypergeometric.normHyperBesselAsympLeading σ x = lead x := by
    have hθ_eq : -(m : ℝ) / 2 - ∑ j : Fin m, σ j = θ := by
      dsimp only [θ]; rw [Hypergeometric.hyperBesselAsympTheta_apply]; ring
    have hsqrt : (Real.sqrt κ)⁻¹ = κ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hκ.le]
    have hpow : (x / κ) ^ θ = x ^ θ * κ ^ (-θ) := by
      rw [Real.div_rpow hx.le hκ.le, div_eq_mul_inv, ← Real.rpow_neg hκ.le]
    have hκmul : κ ^ (-(1 / 2 : ℝ)) * κ ^ (-θ) = κ ^ (-(1 / 2 : ℝ) - θ) := by
      rw [← Real.rpow_add hκ]; congr 1
    dsimp only [lead, A₀]
    rw [Hypergeometric.normHyperBesselAsympLeading_apply, show (m : ℝ) + 1 = κ from rfl, hθ_eq,
      div_eq_mul_inv _ (Real.sqrt κ), hsqrt, hpow]
    calc (2 * (2 * Real.pi) ^ (-(m : ℝ) / 2) * κ ^ (-(1 / 2 : ℝ))) *
          (∏ j : Fin m, Real.Gamma (σ j + 1)) * (x ^ θ * κ ^ (-θ)) *
          Real.exp (x * Real.cos (Real.pi / κ)) *
          Real.cos (x * Real.sin (Real.pi / κ) + Real.pi * θ / κ)
        = 2 * ((2 * Real.pi) ^ (-(m : ℝ) / 2) * (κ ^ (-(1 / 2 : ℝ)) * κ ^ (-θ))) *
            (∏ j : Fin m, Real.Gamma (σ j + 1)) * x ^ θ *
            Real.exp (x * Real.cos (Real.pi / κ)) *
            Real.cos (x * Real.sin (Real.pi / κ) + Real.pi * θ / κ) := by ring
      _ = _ := by rw [hκmul]
  have hθ_sub : θ - 1 / 2 = -(m : ℝ) / 2 - ∑ j : Fin m, σ j - 1 / 2 := by
    dsimp only [θ]; rw [Hypergeometric.hyperBesselAsympTheta_apply]; ring
  have hθ_eq : θ = -(m : ℝ) / 2 - ∑ j : Fin m, σ j := by
    dsimp only [θ]; rw [Hypergeometric.hyperBesselAsympTheta_apply]; ring
  refine ⟨hlead, ?_, ?_⟩
  · refine (Hypergeometric.isBigO_normHyperBessel_sub_normHyperBesselAsympLeading hm hσ).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by dsimp only; rw [hlead x hx])
      (Eventually.of_forall fun x ↦ by dsimp only [κ]; rw [hθ_sub])
  · refine (Hypergeometric.isLittleO_normHyperBessel_sub_normHyperBesselAsympLeading
        hm hσ).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by dsimp only; rw [hlead x hx])
      (Eventually.of_forall fun x ↦ by dsimp only [κ]; rw [hθ_eq])

/-- **Order-`1` reduction (`m = 1`, `\sigma_1 = \nu`, `-1 < \nu`)** recovering the classical
leading asymptotic behavior of `J_\nu(x)` as `x → +∞` (`main.tex:454–455`). -/
theorem appendix_hyperBessel_asymp_finOne {ν : ℝ} (hν : -1 < ν) :
    (∀ x : ℝ, 0 < x → Hypergeometric.hyperBesselAsympLeading ![ν] x =
      Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi * ν / 2 - Real.pi / 4)) ∧
    (fun x : ℝ ↦ Hypergeometric.hyperBessel ![ν] x -
      Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi * ν / 2 - Real.pi / 4)) =O[atTop]
      (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) ∧
    (fun x : ℝ ↦ Hypergeometric.hyperBessel ![ν] x -
      Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi * ν / 2 - Real.pi / 4)) =o[atTop]
      (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) := by
  have hlead (x : ℝ) (hx : 0 < x) : Hypergeometric.hyperBesselAsympLeading ![ν] x =
      Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi * ν / 2 - Real.pi / 4) := by
    rw [Hypergeometric.hyperBesselAsympLeading_finOne ν hx, Real.hankelPhase_def]
    congr 2; ring
  have hBigO : (fun x : ℝ ↦ Hypergeometric.hyperBessel ![ν] x -
      Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi * ν / 2 - Real.pi / 4)) =O[atTop]
      (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) := by
    have hν_nr (k : ℕ) : ν + 1 + (k : ℝ) ≠ 0 := by
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    obtain ⟨C₁, _, hbd₁⟩ :=
      Real.exists_abs_besselJ_le_rpow_neg_half_of_hankel (by linarith : (-1 / 2 : ℝ) < ν + 1)
    obtain ⟨C₂, hC₂, hbd₂⟩ :=
      Real.exists_abs_besselJ_sub_hankelCosApprox_le (by linarith : (-1 / 2 : ℝ) < ν + 2) 1
    refine isBigO_iff.mpr ⟨|2 * (ν + 1)| * C₁ + C₂ +
      Real.sqrt (2 / Real.pi) * |Real.hankelCoeff (ν + 2) 1|, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    have hrec := Real.two_mul_self_mul_besselJ (ν + 1) x
    rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at hrec
    have hJ : Real.besselJ ν x =
        (2 * (ν + 1) / x) * Real.besselJ (ν + 1) x - Real.besselJ (ν + 2) x := by
      apply mul_left_cancel₀ hx0.ne'
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hx0.ne']
      linarith
    have hsqrt : Real.sqrt (2 / (Real.pi * x)) * x⁻¹ =
        Real.sqrt (2 / Real.pi) * x ^ (-(3 / 2 : ℝ)) := by
      rw [show 2 / (Real.pi * x) = (2 / Real.pi) * x⁻¹ by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_inv, Real.sqrt_eq_rpow x, ← Real.rpow_neg hx0.le, mul_assoc,
        ← Real.rpow_neg_one x, ← Real.rpow_add hx0]; congr 2; norm_num
    have hterm₁ : |(2 * (ν + 1) / x) * Real.besselJ (ν + 1) x| ≤
        (|2 * (ν + 1)| * C₁) * x ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hx0.le)]
      calc |2 * (ν + 1)| * x⁻¹ * |Real.besselJ (ν + 1) x|
          ≤ |2 * (ν + 1)| * x⁻¹ * (C₁ * x ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hbd₁ x hx) (by positivity)
        _ = (|2 * (ν + 1)| * C₁) * (x ^ (-1 : ℝ) * x ^ (-(1 / 2 : ℝ))) := by
            rw [Real.rpow_neg_one x]; ring
        _ = (|2 * (ν + 1)| * C₁) * x ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_add hx0]; congr 2; norm_num
    have hterm₂ : |Real.besselJ (ν + 2) x - Real.hankelCosApprox (ν + 2) 1 x| ≤
        C₂ * x ^ (-(3 / 2 : ℝ)) :=
      (hbd₂ x hx).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) hC₂)
    have hcos : Real.cos (Real.hankelPhase (ν + 2) x) =
        -Real.cos (x - Real.pi * ν / 2 - Real.pi / 4) := by
      rw [show Real.hankelPhase (ν + 2) x = (x - Real.pi * ν / 2 - Real.pi / 4) - Real.pi by
        rw [Real.hankelPhase_def]; ring, Real.cos_sub_pi]
    have heven : Real.hankelEvenPoly (ν + 2) 1 x = 1 := by
      rw [show Real.hankelEvenPoly (ν + 2) 1 x =
          Real.hankelEvenPoly (ν + 2) (0 + 1) x from rfl,
        Real.hankelEvenPoly_succ, Real.hankelEvenPoly_zero, zero_add, pow_zero, Nat.mul_zero,
        Real.hankelCoeff_zero, pow_zero, inv_one, mul_one, mul_one]
    have hodd : Real.hankelOddPoly (ν + 2) 1 x = Real.hankelCoeff (ν + 2) 1 * x⁻¹ := by
      rw [show Real.hankelOddPoly (ν + 2) 1 x =
          Real.hankelOddPoly (ν + 2) (0 + 1) x from rfl,
        Real.hankelOddPoly_succ, Real.hankelOddPoly_zero, zero_add, pow_zero, one_mul,
        Nat.mul_zero, Nat.zero_add, pow_one]
    have hcos_eq : -Real.hankelCosApprox (ν + 2) 1 x -
        Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi * ν / 2 - Real.pi / 4) =
        Real.sqrt (2 / (Real.pi * x)) * Real.sin (Real.hankelPhase (ν + 2) x) *
          Real.hankelCoeff (ν + 2) 1 * x⁻¹ := by
      rw [Real.hankelCosApprox_def, heven, hodd, hcos]; ring
    have hterm₃ : |-Real.hankelCosApprox (ν + 2) 1 x -
        Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi * ν / 2 - Real.pi / 4)| ≤
        (Real.sqrt (2 / Real.pi) * |Real.hankelCoeff (ν + 2) 1|) * x ^ (-(3 / 2 : ℝ)) := by
      rw [hcos_eq, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (inv_nonneg.mpr hx0.le)]
      calc Real.sqrt (2 / (Real.pi * x)) * |Real.sin (Real.hankelPhase (ν + 2) x)| *
              |Real.hankelCoeff (ν + 2) 1| * x⁻¹
          ≤ Real.sqrt (2 / (Real.pi * x)) * 1 * |Real.hankelCoeff (ν + 2) 1| * x⁻¹ := by
            gcongr; exact Real.abs_sin_le_one _
        _ = (Real.sqrt (2 / Real.pi) * |Real.hankelCoeff (ν + 2) 1|) * x ^ (-(3 / 2 : ℝ)) := by
            rw [mul_one, mul_right_comm _ _ x⁻¹, hsqrt]; ring
    have hsplit : Hypergeometric.hyperBessel ![ν] x -
        Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi * ν / 2 - Real.pi / 4) =
        (2 * (ν + 1) / x) * Real.besselJ (ν + 1) x +
          (-(Real.besselJ (ν + 2) x - Real.hankelCosApprox (ν + 2) 1 x)) +
          (-Real.hankelCosApprox (ν + 2) 1 x -
            Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi * ν / 2 - Real.pi / 4)) := by
      rw [Hypergeometric.hyperBessel_finOne hν_nr x, hJ]; ring
    calc |Hypergeometric.hyperBessel ![ν] x -
            Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi * ν / 2 - Real.pi / 4)|
        = |(2 * (ν + 1) / x) * Real.besselJ (ν + 1) x +
            (-(Real.besselJ (ν + 2) x - Real.hankelCosApprox (ν + 2) 1 x)) +
            (-Real.hankelCosApprox (ν + 2) 1 x -
              Real.sqrt (2 / (Real.pi * x)) *
                Real.cos (x - Real.pi * ν / 2 - Real.pi / 4))| := by
          rw [hsplit]
      _ ≤ |(2 * (ν + 1) / x) * Real.besselJ (ν + 1) x| +
            |-(Real.besselJ (ν + 2) x - Real.hankelCosApprox (ν + 2) 1 x)| +
            |-Real.hankelCosApprox (ν + 2) 1 x -
              Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi * ν / 2 - Real.pi / 4)| :=
          abs_add_three _ _ _
      _ = |(2 * (ν + 1) / x) * Real.besselJ (ν + 1) x| +
            |Real.besselJ (ν + 2) x - Real.hankelCosApprox (ν + 2) 1 x| +
            |-Real.hankelCosApprox (ν + 2) 1 x -
              Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi * ν / 2 - Real.pi / 4)| := by
          rw [abs_neg]
      _ ≤ (|2 * (ν + 1)| * C₁) * x ^ (-(3 / 2 : ℝ)) + C₂ * x ^ (-(3 / 2 : ℝ)) +
            (Real.sqrt (2 / Real.pi) * |Real.hankelCoeff (ν + 2) 1|) * x ^ (-(3 / 2 : ℝ)) :=
          add_le_add (add_le_add hterm₁ hterm₂) hterm₃
      _ = (|2 * (ν + 1)| * C₁ + C₂ +
            Real.sqrt (2 / Real.pi) * |Real.hankelCoeff (ν + 2) 1|) * x ^ (-(3 / 2 : ℝ)) := by
          ring
  have ho : (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) =o[atTop] (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) := by
    refine isLittleO_iff.mpr fun ε hε ↦ ?_
    have hlim : Tendsto (fun x : ℝ ↦ x ^ (-1 : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop one_pos
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.mp hlim).2 ε hε] with x hx hεx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _),
      abs_of_pos (Real.rpow_pos_of_pos hx _),
      show x ^ (-(3 / 2 : ℝ)) = x ^ (-1 : ℝ) * x ^ (-(1 / 2 : ℝ)) by
        rw [← Real.rpow_add hx, show (-1 : ℝ) + -(1 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]]
    exact mul_le_mul_of_nonneg_right hεx.le (Real.rpow_pos_of_pos hx _).le
  exact ⟨hlead, hBigO, hBigO.trans_isLittleO ho⟩

/-! ### 2. Appendix Errata Witnesses (`main.tex:328, 432, 436, 446, 450`) -/

/-- Erratum witness (`main.tex:328, 432 (\ref{a0}), 450 (\ref{a1})`): using the printed
`\vartheta = -m / 2 + \sum_{j=1}^m \sigma_j` (instead of `-m / 2 - \sum_{j=1}^m \sigma_j`) in
`(\ref{a1})` produces the wrong cosine phase and violates the leading asymptotic relation both at
`m = 1, \sigma = ![1]` (`main.tex:454`) and at `m = 2, \sigma = ![1, 0]` (`m ≥ 2`). -/
theorem erratum_L432_L450_theta_sign :
    let σ₁ : Fin 1 → ℝ := ![(1 : ℝ)]
    let σ₂ : Fin 2 → ℝ := ![(1 : ℝ), 0]
    (∀ j : Fin 1, -1 < σ₁ j) ∧
      (∀ j : Fin 2, -1 < σ₂ j) ∧
      ¬ ((fun x : ℝ ↦ Hypergeometric.hyperBessel σ₁ x -
          (2 * (2 * Real.pi) ^ (-(1 : ℝ) / 2) / Real.sqrt ((1 : ℝ) + 1)) *
            (x / ((1 : ℝ) + 1)) ^ (-(1 : ℝ) / 2) *
            Real.exp (x * Real.cos (Real.pi / ((1 : ℝ) + 1))) *
            Real.cos (x * Real.sin (Real.pi / ((1 : ℝ) + 1)) +
              Real.pi * (-((1 : ℝ) / 2) + ∑ j : Fin 1, σ₁ j) / ((1 : ℝ) + 1)))
        =o[atTop]
        (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 2) * Real.exp (x * Real.cos (Real.pi / ((1 : ℝ) + 1))))) ∧
      ¬ ((fun x : ℝ ↦ Hypergeometric.hyperBessel σ₂ x -
          (2 * (2 * Real.pi) ^ (-(2 : ℝ) / 2) / Real.sqrt ((2 : ℝ) + 1)) *
            (x / ((2 : ℝ) + 1)) ^ (-(2 : ℝ) / 2) *
            Real.exp (x * Real.cos (Real.pi / ((2 : ℝ) + 1))) *
            Real.cos (x * Real.sin (Real.pi / ((2 : ℝ) + 1)) +
              Real.pi * (-((2 : ℝ) / 2) + ∑ j : Fin 2, σ₂ j) / ((2 : ℝ) + 1)))
        =o[atTop]
        (fun x : ℝ ↦ x ^ (-(2 : ℝ) / 2) * Real.exp (x * Real.cos (Real.pi / ((2 : ℝ) + 1))))) :=
  ⟨Fin.forall_fin_one.mpr (by norm_num),
   Fin.forall_fin_two.mpr (by norm_num),
   Hypergeometric.not_hyperBesselAsymp_sign_plus_sum_finOne,
   Hypergeometric.not_hyperBesselAsymp_sign_plus_sum⟩

/-- Erratum witness (`main.tex:432, 436, 446`): substituting the printed `(\ref{a0})` exponent
`\vartheta = -m / 2 + \sum \sigma_j` and `A_0 = (2\pi)^{-m/2} \kappa^{-1/2 - \vartheta}` into the
`main.tex:446` asymptotic for `{}_0F_m(-(x/\kappa)^\kappa)` fails at `m = 2, \sigma = ![1, 0]`
both relative to the true envelope `x^{-2} e^{x \cos(\pi/3)}` and relative to the printed envelope
`x^{\vartheta} e^{x \cos(\pi/3)} = e^{x \cos(\pi/3)}`. -/
theorem erratum_L446_normHyperBessel_scale :
    let σ : Fin 2 → ℝ := ![(1 : ℝ), 0]
    let κ : ℝ := (2 : ℝ) + 1
    let θ_printed : ℝ := -((2 : ℝ) / 2) + ∑ j : Fin 2, σ j
    let A₀_printed : ℝ := (2 * Real.pi) ^ (-(2 : ℝ) / 2) * κ ^ (-(1 / 2 : ℝ) - θ_printed)
    let printedRHS : ℝ → ℝ := fun x ↦
      2 * A₀_printed * (∏ j : Fin 2, Real.Gamma (σ j + 1)) * x ^ θ_printed *
        Real.exp (x * Real.cos (Real.pi / κ)) *
        Real.cos (x * Real.sin (Real.pi / κ) + Real.pi * θ_printed / κ)
    (∀ j : Fin 2, -1 < σ j) ∧
      ¬ ((fun x : ℝ ↦ Hypergeometric.normHyperBessel σ x - printedRHS x) =o[atTop]
          (fun x : ℝ ↦ x ^ (-(2 : ℝ) / 2 - ∑ j : Fin 2, σ j) *
            Real.exp (x * Real.cos (Real.pi / κ)))) ∧
      ¬ ((fun x : ℝ ↦ Hypergeometric.normHyperBessel σ x - printedRHS x) =o[atTop]
          (fun x : ℝ ↦ x ^ θ_printed * Real.exp (x * Real.cos (Real.pi / κ)))) := by
  intro σ κ θ_printed A₀_printed printedRHS
  have hσ : ∀ j : Fin 2, -1 < σ j := Fin.forall_fin_two.mpr (by norm_num [σ])
  have hθ0 : θ_printed = 0 := by simp [θ_printed, σ]
  have hgam : (∏ j : Fin 2, Real.Gamma (σ j + 1)) = 1 := by
    simp [Fin.prod_univ_two, σ, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_one]
  have hκ3 : κ = 3 := by norm_num [κ]
  let env_small : ℝ → ℝ := fun x ↦ x ^ (-2 : ℝ) * Real.exp (x * Real.cos (Real.pi / κ))
  let env_big : ℝ → ℝ := fun x ↦ x ^ θ_printed * Real.exp (x * Real.cos (Real.pi / κ))
  have hsmall_o_big : env_small =o[atTop] env_big := by
    have hlim : Tendsto (fun x : ℝ ↦ x ^ (-2 : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    refine isLittleO_iff.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.mp hlim).2 ε hε] with x hx hεx
    have hx2 : 0 < x ^ (-2 : ℝ) := Real.rpow_pos_of_pos hx _
    have hexp : 0 < Real.exp (x * Real.cos (Real.pi / κ)) := Real.exp_pos _
    dsimp only [env_small, env_big]
    rw [hθ0, Real.rpow_zero, one_mul, Real.norm_of_nonneg (mul_pos hx2 hexp).le,
      Real.norm_of_nonneg hexp.le]
    exact mul_le_mul_of_nonneg_right hεx.le hexp.le
  have hsmall_O_big : env_small =O[atTop] env_big := hsmall_o_big.isBigO
  have hlead_O : Hypergeometric.normHyperBesselAsympLeading σ =O[atTop] env_small := by
    let C₀ : ℝ := (2 * (2 * Real.pi) ^ (-(2 : ℝ) / 2) / Real.sqrt κ) * 9
    refine isBigO_iff.mpr ⟨|C₀|, (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_⟩
    have hpow : (x / κ) ^ (-2 : ℝ) = 9 * x ^ (-2 : ℝ) := by
      rw [hκ3, Real.div_rpow hx.le (by norm_num : (0 : ℝ) ≤ 3),
        show (3 : ℝ) ^ (-2 : ℝ) = (9 : ℝ)⁻¹ by norm_num, div_inv_eq_mul, mul_comm]
    have hsum : -(2 : ℝ) / 2 - ∑ j : Fin 2, σ j = -2 := by simp [σ]; norm_num
    rw [Hypergeometric.normHyperBesselAsympLeading_apply, Nat.cast_two, show (2 : ℝ) + 1 = κ from
      rfl, hgam, mul_one, hsum, hpow, show (2 * (2 * Real.pi) ^ (-(2 : ℝ) / 2) / Real.sqrt κ) *
      (9 * x ^ (-2 : ℝ)) * Real.exp (x * Real.cos (Real.pi / κ)) *
      Real.cos _ = C₀ * env_small x * Real.cos _ by dsimp [C₀, env_small]; ring,
      Real.norm_eq_abs, abs_mul, abs_mul,
      Real.norm_of_nonneg (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)).le]
    calc |C₀| * |env_small x| * |Real.cos _|
        ≤ |C₀| * |env_small x| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = |C₀| * env_small x := by
          rw [mul_one, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _))]
  have hnorm_o_big : Hypergeometric.normHyperBessel σ =o[atTop] env_big := by
    have hdiff : (fun x : ℝ ↦
        Hypergeometric.normHyperBessel σ x - Hypergeometric.normHyperBesselAsympLeading σ x)
        =o[atTop] env_small := by
      refine (Hypergeometric.isLittleO_normHyperBessel_sub_normHyperBesselAsympLeading (m := 2)
        (by norm_num) hσ).congr_right fun x ↦ ?_
      dsimp only [env_small]; simp [σ]; norm_num
    have hadd := (hdiff.trans_isBigO hsmall_O_big).add (hlead_O.trans_isLittleO hsmall_o_big)
    exact hadd.congr_left fun x ↦ sub_add_cancel _ _
  have hnot_big : ¬ ((fun x : ℝ ↦ Hypergeometric.normHyperBessel σ x - printedRHS x) =o[atTop]
      env_big) := by
    intro hbad
    have hpr_o : printedRHS =o[atTop] env_big :=
      (hnorm_o_big.sub hbad).congr_left fun x ↦ sub_sub_cancel _ _
    have hs3 : 0 < Real.sin (Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    let seq : ℕ → ℝ := fun n ↦ 2 * Real.pi * (n : ℝ) / Real.sin (Real.pi / 3)
    have htend : Tendsto seq atTop atTop := Tendsto.atTop_div_const hs3
      (Tendsto.const_mul_atTop Real.two_pi_pos tendsto_natCast_atTop_atTop)
    let c₀ : ℝ := 2 * A₀_printed
    have hc₀ : 0 < c₀ := by dsimp only [c₀, A₀_printed]; positivity
    obtain ⟨n, hn1, hle⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      (htend.eventually ((isLittleO_iff.mp hpr_o) (half_pos hc₀)))).exists
    have hxn : 0 < seq n := div_pos (mul_pos Real.two_pi_pos (Nat.cast_pos.mpr hn1)) hs3
    have henv_pos : 0 < env_big (seq n) :=
      mul_pos (Real.rpow_pos_of_pos hxn _) (Real.exp_pos _)
    have hcos : Real.cos (seq n * Real.sin (Real.pi / κ) + Real.pi * θ_printed / κ) = 1 := by
      rw [hθ0, mul_zero, zero_div, add_zero, hκ3,
        show seq n * Real.sin (Real.pi / 3) = (n : ℝ) * (2 * Real.pi) by
          dsimp [seq]; field_simp [hs3.ne'], Real.cos_nat_mul_two_pi]
    have hval : printedRHS (seq n) = c₀ * env_big (seq n) := by
      dsimp only [printedRHS, c₀, env_big]; rw [hgam, mul_one, hcos, mul_one]; ring
    rw [hval, Real.norm_of_nonneg (mul_pos hc₀ henv_pos).le,
      Real.norm_of_nonneg henv_pos.le] at hle
    nlinarith [mul_pos hc₀ henv_pos]
  refine ⟨hσ, fun hbad_small ↦ hnot_big ?_, hnot_big⟩
  exact hbad_small.trans_isBigO (hsmall_O_big.congr' (Eventually.of_forall fun x ↦ by
    dsimp only [env_small]; simp [σ]; norm_num) EventuallyEq.rfl)

end Papers.arxiv_2102_02663

end

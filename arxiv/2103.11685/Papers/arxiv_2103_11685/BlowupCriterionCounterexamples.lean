module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11685.FirstRevolutionCounterexamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.ODE.Gronwall

/-!
# Counterexamples to Literal Proposition 2.2 (`\label{utv2.2}`, `\eqref{cond_bl}`)

This module formalizes two explicit counterexamples showing that literal Proposition 2.2
(`\label{utv2.2}`, lines 396–404 and proof line 455) in Olga S. Rozanova and Eugeniy V.
Chizhonkov, *Stabilization and blow-up in the relativistic model of cold collisional plasma*
(`arXiv:2103.11685`) fails as stated because it omits the Quadrant-III initial-sign restriction
($\beta < 0$) and swaps $K_-$ with $K_- - \nu^2 / 4$ in `\eqref{cond_bl}`.

## Main declarations

* `Papers.arxiv_2103_11685.not_prop2_2_full_revolution_before_blowup`: $\nu = 1$,
  $P_0(\rho) = \frac{1}{50}\arctan(10\rho)$, $E_0(\rho) = \frac{3}{50}\arctan(10\rho)$ satisfy
  $0 < \nu < 2\sqrt{K_-}$ globally, $C^\infty$, bounded, non-simple-wave, and `\eqref{cond_bl} > 0`
  at $\rho_0 = 0$ (for both repaired and printed $T_-$), yet yield a global $C^2$ solution and a
  full revolution at $4\pi / \sqrt{3} \ge 2\pi$.
* `Papers.arxiv_2103_11685.not_prop2_2_quadrantIV_beta_neg`: $\nu = 99/50$,
  $P_0(\rho) = -\frac{1}{2000}\arctan(20\rho)$, $E_0(\rho) = -\frac{3}{200}\arctan(20\rho)$
  additionally satisfy $\beta < 0$ everywhere on $\mathbb{R}$ (Quadrant IV start at $\rho_0 = 0$)
  and both `\eqref{cond_bl} > 0` and proof line 455 $> 0$ at $\rho_0 = 0$, yet admit a global $C^2$
  solution on $\mathbb{R} \times [0, \infty)$.

## Source correspondence

* Section 3.1 (literal Proposition 2.2, `\eqref{cond_bl}`, lines 396–404, 455):
  - `Papers.arxiv_2103_11685.not_prop2_2_full_revolution_before_blowup`
  - `Papers.arxiv_2103_11685.not_prop2_2_quadrantIV_beta_neg`

## Formalization Notes

Both counterexamples are proved under standard Lean axioms; the sharp repaired cross-bound
criterion is `Papers.arxiv_2103_11685.first_revolution_blowup_of_cross_bound`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2103_11685

/-! ### Elementary calculus and comparison helpers -/

private lemma prop22_poly4_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma prop22_cos_ge_one_sub_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t - Real.sin t := fun t ht ↦ by
    have hm : MonotoneOn (fun s ↦ s - Real.sin s) (Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (continuous_id.sub Real.continuous_sin).continuousOn
        (fun s _ ↦ ((hasDerivAt_id s).sub (Real.hasDerivAt_sin s)).differentiableAt
          |>.differentiableWithinAt)
        fun s _ ↦ by
          have hd : HasDerivAt (fun r ↦ r - Real.sin r) (1 - Real.cos s) s :=
            (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
          rw [hd.deriv]
          linarith [Real.cos_le_one s]
    simpa using hm (left_mem_Icc.2 zero_le_one) ht ht.1
  have hm2 : MonotoneOn (fun s ↦ Real.cos s - (1 - s ^ 2 / 2)) (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
      (fun s _ ↦ ((Real.hasDerivAt_cos s).sub
        ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2))).differentiableAt
          |>.differentiableWithinAt)
      fun s hs ↦ by
        have hs_icc := interior_subset hs
        have hd : HasDerivAt (fun r ↦ Real.cos r - (1 - r ^ 2 / 2)) (s - Real.sin s) s :=
          ((Real.hasDerivAt_cos s).sub
            ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv (by ring)
        rw [hd.deriv]
        exact h1 s hs_icc
  have hres := hm2 (left_mem_Icc.2 zero_le_one) ⟨hx0, hx1⟩ hx0
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, sub_self] at hres
  linarith

private lemma prop22_arctan_le_self {y : ℝ} (hy : 0 ≤ y) : Real.arctan y ≤ y := by
  rw [← Real.tan_arctan y]
  have hy_hi := Real.arctan_lt_pi_div_two y
  have hy_nn : 0 ≤ Real.arctan y := Real.arctan_nonneg.2 hy
  have hm := (convex_Icc 0 (Real.arctan y)).mul_sub_le_image_sub_of_le_deriv
    (fun t ht ↦ (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, ht.1], by linarith [hy_hi, ht.2]⟩).ne').continuousAt
        |>.continuousWithinAt)
    (fun t ht ↦ (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, (interior_subset ht).1],
        by linarith [hy_hi, (interior_subset ht).2]⟩).ne').differentiableAt
        |>.differentiableWithinAt)
    (fun t ht ↦ show (1 : ℝ) ≤ deriv Real.tan t by
      have ht_icc := interior_subset ht
      have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, ht_icc.1], by linarith [hy_hi, ht_icc.2]⟩
      rw [(Real.hasDerivAt_tan hcos.ne').deriv, one_le_div (sq_pos_of_pos hcos)]
      nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)])
    0 (left_mem_Icc.2 hy_nn) (Real.arctan y) (right_mem_Icc.2 hy_nn) hy_nn
  simpa using hm

private noncomputable def prop22PEx (w θ : ℝ) : ℝ :=
  Real.exp (-(θ / 2)) * ((1 / 5 : ℝ) * Real.cos (w * θ) - (7 / (10 * w)) * Real.sin (w * θ))

private noncomputable def prop22EEx (w θ : ℝ) : ℝ :=
  Real.exp (-(θ / 2)) * ((3 / 5 : ℝ) * Real.cos (w * θ) + (1 / (2 * w)) * Real.sin (w * θ))

private lemma prop22_ex_osc_derivs {w : ℝ} (hw_pos : 0 < w) (hw_sq : w ^ 2 = 3 / 4) (θ : ℝ) :
    HasDerivAt (prop22PEx w) (-prop22EEx w θ - prop22PEx w θ) θ ∧
    HasDerivAt (prop22EEx w) (prop22PEx w θ) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -(t / 2)) (-(1 / 2)) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t) (-(1 / 2)) θ := by
      simpa using (hasDerivAt_id θ).const_mul (-(1 / 2 : ℝ))
    have hfun : (fun t : ℝ ↦ -(1 / 2 : ℝ) * t) = fun t ↦ -(t / 2) := funext fun t ↦ by ring
    exact hfun ▸ h1
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t / 2)))
      (-(1 / 2) * Real.exp (-(θ / 2))) θ :=
    hlin.exp.congr_deriv (by ring)
  have harg : HasDerivAt (fun t : ℝ ↦ w * t) w θ := by
    simpa using (hasDerivAt_id θ).const_mul w
  have htrigP : HasDerivAt
      (fun t : ℝ ↦ (1 / 5 : ℝ) * Real.cos (w * t) - (7 / (10 * w)) * Real.sin (w * t))
      ((1 / 5 : ℝ) * (-Real.sin (w * θ) * w) - (7 / (10 * w)) * (Real.cos (w * θ) * w)) θ :=
    (((Real.hasDerivAt_cos (w * θ)).comp θ harg).const_mul (1 / 5 : ℝ)).sub
      (((Real.hasDerivAt_sin (w * θ)).comp θ harg).const_mul (7 / (10 * w)))
  have htrigE : HasDerivAt
      (fun t : ℝ ↦ (3 / 5 : ℝ) * Real.cos (w * t) + (1 / (2 * w)) * Real.sin (w * t))
      ((3 / 5 : ℝ) * (-Real.sin (w * θ) * w) + (1 / (2 * w)) * (Real.cos (w * θ) * w)) θ :=
    (((Real.hasDerivAt_cos (w * θ)).comp θ harg).const_mul (3 / 5 : ℝ)).add
      (((Real.hasDerivAt_sin (w * θ)).comp θ harg).const_mul (1 / (2 * w)))
  constructor
  · refine (hexp.mul htrigP).congr_deriv ?_
    dsimp only [prop22PEx, prop22EEx]
    have hw_mul : (7 / (10 * w)) * w = 7 / 10 := by field_simp [hw_pos.ne']
    have hw_sin : -(1 / 5 : ℝ) * w + 7 / (20 * w) = 1 / (5 * w) := by
      rw [← sub_eq_zero]
      calc -(1 / 5 : ℝ) * w + 7 / (20 * w) - 1 / (5 * w)
          = -(4 * w ^ 2 - 3) / (20 * w) := by field_simp [hw_pos.ne']; ring
        _ = 0 := by rw [hw_sq]; norm_num
    calc -(1 / 2 : ℝ) * Real.exp (-(θ / 2)) *
            ((1 / 5 : ℝ) * Real.cos (w * θ) - 7 / (10 * w) * Real.sin (w * θ)) +
          Real.exp (-(θ / 2)) *
            ((1 / 5 : ℝ) * (-Real.sin (w * θ) * w) - 7 / (10 * w) * (Real.cos (w * θ) * w))
        = Real.exp (-(θ / 2)) *
            ((-(1 / 10 : ℝ) - (7 / (10 * w)) * w) * Real.cos (w * θ) +
              (-(1 / 5 : ℝ) * w + 7 / (20 * w)) * Real.sin (w * θ)) := by ring
      _ = Real.exp (-(θ / 2)) *
            ((-(1 / 10 : ℝ) - 7 / 10) * Real.cos (w * θ) +
              (1 / (5 * w)) * Real.sin (w * θ)) := by rw [hw_mul, hw_sin]
      _ = -(Real.exp (-(θ / 2)) *
            ((3 / 5 : ℝ) * Real.cos (w * θ) + 1 / (2 * w) * Real.sin (w * θ))) -
          Real.exp (-(θ / 2)) *
            ((1 / 5 : ℝ) * Real.cos (w * θ) - 7 / (10 * w) * Real.sin (w * θ)) := by
          have h2 : (1 / (5 * w) : ℝ) = -(1 / (2 * w)) + 7 / (10 * w) := by
            field_simp [hw_pos.ne']; ring
          calc Real.exp (-(θ / 2)) *
                ((-(1 / 10 : ℝ) - 7 / 10) * Real.cos (w * θ) +
                  (1 / (5 * w)) * Real.sin (w * θ))
              = Real.exp (-(θ / 2)) *
                  ((-(1 / 10 : ℝ) - 7 / 10) * Real.cos (w * θ) +
                    (-(1 / (2 * w)) + 7 / (10 * w)) * Real.sin (w * θ)) := by rw [h2]
            _ = _ := by ring
  · refine (hexp.mul htrigE).congr_deriv ?_
    dsimp only [prop22PEx, prop22EEx]
    have hw_mul : (1 / (2 * w)) * w = 1 / 2 := by field_simp [hw_pos.ne']
    have hw_sin : -(3 / 5 : ℝ) * w - 1 / (4 * w) = -(7 / (10 * w)) := by
      rw [← sub_eq_zero]
      calc -(3 / 5 : ℝ) * w - 1 / (4 * w) - -(7 / (10 * w))
          = -(12 * w ^ 2 - 9) / (20 * w) := by field_simp [hw_pos.ne']; ring
        _ = 0 := by rw [hw_sq]; norm_num
    calc -(1 / 2 : ℝ) * Real.exp (-(θ / 2)) *
            ((3 / 5 : ℝ) * Real.cos (w * θ) + 1 / (2 * w) * Real.sin (w * θ)) +
          Real.exp (-(θ / 2)) *
            ((3 / 5 : ℝ) * (-Real.sin (w * θ) * w) + 1 / (2 * w) * (Real.cos (w * θ) * w))
        = Real.exp (-(θ / 2)) *
            ((-(3 / 10 : ℝ) + (1 / (2 * w)) * w) * Real.cos (w * θ) +
              (-(3 / 5 : ℝ) * w - 1 / (4 * w)) * Real.sin (w * θ)) := by ring
      _ = Real.exp (-(θ / 2)) *
            ((-(3 / 10 : ℝ) + 1 / 2) * Real.cos (w * θ) +
              (-(7 / (10 * w))) * Real.sin (w * θ)) := by rw [hw_mul, hw_sin]
      _ = Real.exp (-(θ / 2)) *
            ((1 / 5 : ℝ) * Real.cos (w * θ) - 7 / (10 * w) * Real.sin (w * θ)) := by ring

private lemma prop22_ex_osc_nonneg {w : ℝ} (hw_pos : 0 < w) (hw_lt : w ≤ 87 / 100)
    (hw_ge : 577 / 1000 ≤ 1 / (2 * w)) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 13 / 5) :
    0 ≤ prop22EEx w θ := by
  dsimp only [prop22EEx]
  refine mul_nonneg (Real.exp_pos _).le ?_
  let φ := w * θ
  have hφ_nn : 0 ≤ φ := mul_nonneg hw_pos.le hθ0
  have hφ_hi : φ ≤ 2262 / 1000 := by
    calc φ = w * θ := rfl
      _ ≤ (87 / 100) * (13 / 5) := mul_le_mul hw_lt hθ1 hθ0 (by norm_num)
      _ = 2262 / 1000 := by norm_num
  rcases le_or_gt φ (Real.pi / 2) with hle | hgt
  · exact add_nonneg (mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], hle⟩))
      (mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi hφ_nn
        (by linarith [Real.pi_pos])))
  · let x := φ - Real.pi / 2
    have hx0 : 0 ≤ x := sub_nonneg.2 hgt.le
    have hx1 : x ≤ 692 / 1000 := by
      change φ - Real.pi / 2 ≤ 692 / 1000
      linarith [Real.pi_gt_d2]
    have hcos_eq : Real.cos φ = -Real.sin x := by
      rw [show φ = x + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    have hsin_eq : Real.sin φ = Real.cos x := by
      rw [show φ = x + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    rw [hcos_eq, hsin_eq]
    have hsin_x : Real.sin x ≤ x := Real.sin_le hx0
    have hcos_x : 1 - x ^ 2 / 2 ≤ Real.cos x :=
      prop22_cos_ge_one_sub_sq_div_two hx0 (hx1.trans (by norm_num))
    have hx_sq : x ^ 2 ≤ (692 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hx0 hx1 2
    have h1 : (0 : ℝ) ≤ -(3 / 5) * x + (577 / 1000) * (1 - x ^ 2 / 2) := by
      calc (0 : ℝ) ≤ -(3 / 5) * (692 / 1000) +
            (577 / 1000) * (1 - (692 / 1000 : ℝ) ^ 2 / 2) := by norm_num
        _ ≤ -(3 / 5) * x + (577 / 1000) * (1 - x ^ 2 / 2) := by linarith only [hx1, hx_sq]
    have h2 : (577 / 1000 : ℝ) * (1 - x ^ 2 / 2) ≤ (1 / (2 * w)) * (1 - x ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hw_ge (by linarith only [hx_sq])
    have h3 : (1 / (2 * w)) * (1 - x ^ 2 / 2) ≤ (1 / (2 * w)) * Real.cos x :=
      mul_le_mul_of_nonneg_left hcos_x (by positivity)
    have h4 : (3 / 5 : ℝ) * Real.sin x ≤ (3 / 5) * x :=
      mul_le_mul_of_nonneg_left hsin_x (by norm_num)
    linarith only [h1, h2, h3, h4]

private lemma prop22_scaled_arctan_smooth_deriv (a b : ℝ) :
    ContDiff ℝ ∞ (fun ρ ↦ a * Real.arctan (b * ρ)) ∧
    ∀ ρ, HasDerivAt (fun r ↦ a * Real.arctan (b * r))
      ((a * b) * (1 + (b * ρ) ^ 2)⁻¹) ρ := by
  refine ⟨contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)),
    fun ρ ↦ ?_⟩
  have h1 : HasDerivAt (fun r : ℝ ↦ b * r) b ρ := by
    simpa using (hasDerivAt_id ρ).const_mul b
  have h2 := ((Real.hasDerivAt_arctan (b * ρ)).comp ρ h1).const_mul a
  exact (h2.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private lemma prop22_ex_km_unif (ρ₀ : ℝ) :
    (98 / 100 : ℝ) ≤
      curvatureLower ((1 / 50 : ℝ) * Real.arctan (10 * ρ₀))
        ((3 / 50 : ℝ) * Real.arctan (10 * ρ₀)) := by
  have harctan : |Real.arctan (10 * ρ₀)| ≤ Real.pi / 2 :=
    abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hP_sq : ((1 / 50 : ℝ) * Real.arctan (10 * ρ₀)) ^ 2 ≤ 1 / 1000 := by
    have habs : |(1 / 50 : ℝ) * Real.arctan (10 * ρ₀)| ≤ 315 / 10000 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 50)]
      linarith [Real.pi_lt_d2]
    rw [← sq_abs]
    nlinarith [abs_nonneg ((1 / 50 : ℝ) * Real.arctan (10 * ρ₀))]
  have hE_sq : ((3 / 50 : ℝ) * Real.arctan (10 * ρ₀)) ^ 2 ≤ 9 / 1000 := by
    have habs : |(3 / 50 : ℝ) * Real.arctan (10 * ρ₀)| ≤ 945 / 10000 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 50)]
      linarith [Real.pi_lt_d2]
    rw [← sq_abs]
    nlinarith [abs_nonneg ((3 / 50 : ℝ) * Real.arctan (10 * ρ₀))]
  have hrt : √(1 + ((1 / 50 : ℝ) * Real.arctan (10 * ρ₀)) ^ 2) ≤
      1 + ((1 / 50 : ℝ) * Real.arctan (10 * ρ₀)) ^ 2 / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity,
      by nlinarith [sq_nonneg ((1 / 50 : ℝ) * Real.arctan (10 * ρ₀))]⟩
  have hEn_le : charEnergy ((1 / 50 : ℝ) * Real.arctan (10 * ρ₀))
      ((3 / 50 : ℝ) * Real.arctan (10 * ρ₀)) ≤ 201 / 100 := by
    rw [charEnergy_apply]
    nlinarith
  rw [curvatureLower_apply]
  have hpow : charEnergy ((1 / 50 : ℝ) * Real.arctan (10 * ρ₀))
      ((3 / 50 : ℝ) * Real.arctan (10 * ρ₀)) ^ 3 ≤ (201 / 100 : ℝ) ^ 3 := by
    have hEn_nn := (charEnergy_pos ((1 / 50 : ℝ) * Real.arctan (10 * ρ₀))
      ((3 / 50 : ℝ) * Real.arctan (10 * ρ₀))).le
    nlinarith [sq_nonneg (charEnergy ((1 / 50 : ℝ) * Real.arctan (10 * ρ₀))
      ((3 / 50 : ℝ) * Real.arctan (10 * ρ₀)))]
  exact (by norm_num : (98 / 100 : ℝ) ≤ 8 / (201 / 100 : ℝ) ^ 3).trans
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos (charEnergy_pos _ _) 3) hpow)

private lemma prop22_ex_charJacobian_pos (ρ₀ : ℝ) :
    ∀ θ ≥ 0,
      0 < charJacobian 1 (fun ρ ↦ (1 / 50 : ℝ) * Real.arctan (10 * ρ))
        (fun ρ ↦ (3 / 50 : ℝ) * Real.arctan (10 * ρ)) ρ₀ θ := by
  let P₀ : ℝ → ℝ := fun ρ ↦ (1 / 50 : ℝ) * Real.arctan (10 * ρ)
  let E₀ : ℝ → ℝ := fun ρ ↦ (3 / 50 : ℝ) * Real.arctan (10 * ρ)
  obtain ⟨hP₀, hP₀_der_raw⟩ := prop22_scaled_arctan_smooth_deriv (1 / 50) 10
  obtain ⟨hE₀, hE₀_der_raw⟩ := prop22_scaled_arctan_smooth_deriv (3 / 50) 10
  have hP₀2 : ContDiff ℝ 2 P₀ := hP₀.of_le (by simp)
  have hE₀2 : ContDiff ℝ 2 E₀ := hE₀.of_le (by simp)
  have hP₀1 : ContDiff ℝ 1 P₀ := hP₀.of_le (by simp)
  have hE₀1 : ContDiff ℝ 1 E₀ := hE₀.of_le (by simp)
  have hP₀_der : ∀ ρ, HasDerivAt P₀ ((1 / 5 : ℝ) * (1 + (10 * ρ) ^ 2)⁻¹) ρ := fun ρ ↦
    (hP₀_der_raw ρ).congr_deriv (by ring)
  have hE₀_der : ∀ ρ, HasDerivAt E₀ ((3 / 5 : ℝ) * (1 + (10 * ρ) ^ 2)⁻¹) ρ := fun ρ ↦
    (hE₀_der_raw ρ).congr_deriv (by ring)
  have hKm_unif : (98 / 100 : ℝ) ≤ curvatureLower (P₀ ρ₀) (E₀ ρ₀) := prop22_ex_km_unif ρ₀
  let s : ℝ := (1 + (10 * ρ₀) ^ 2)⁻¹
  have hs_pos : 0 < s := inv_pos.2 (by positivity)
  have hs_le : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg (10 * ρ₀)])
  let p : ℝ → ℝ := fun θ ↦ charPTilde 1 P₀ E₀ ρ₀ θ / s
  let e : ℝ → ℝ := fun θ ↦ charETilde 1 P₀ E₀ ρ₀ θ / s
  let K : ℝ → ℝ := fun θ ↦ relCurvature (charP 1 P₀ E₀ ρ₀ θ)
  have hK_bounds : ∀ θ ≥ 0, (98 / 100 : ℝ) ≤ K θ ∧ K θ ≤ 1 := fun θ hθ ↦
    ⟨hKm_unif.trans (curvatureLower_le_relCurvature_char (by norm_num) P₀ E₀ ρ₀ hθ),
      relCurvature_char_le_one 1 P₀ E₀ ρ₀ θ⟩
  have hp_der : ∀ θ, HasDerivAt p (-e θ - p θ) θ := fun θ ↦ by
    have h := ((hasDerivAt_charPTilde_charETilde (ν := 1) hP₀2 hE₀2 ρ₀ θ).1).div_const s
    exact h.congr_deriv (by dsimp [p, e]; ring)
  have he_der : ∀ θ, HasDerivAt e (K θ * p θ) θ := fun θ ↦ by
    have h := ((hasDerivAt_charPTilde_charETilde (ν := 1) hP₀2 hE₀2 ρ₀ θ).2).div_const s
    exact h.congr_deriv (by dsimp [p, K]; ring)
  have hp0 : p 0 = 1 / 5 := by
    dsimp [p, s]; rw [charPTilde_zero, (hP₀_der ρ₀).deriv]; field_simp [hs_pos.ne']
  have he0 : e 0 = 3 / 5 := by
    dsimp [e, s]; rw [charETilde_zero, (hE₀_der ρ₀).deriv]; field_simp [hs_pos.ne']
  let L : ℝ → ℝ := fun θ ↦ p θ ^ 2 + p θ * e θ + (3 / 2 : ℝ) * e θ ^ 2
  let L' : ℝ → ℝ := fun θ ↦
    -(2 - K θ) * p θ ^ 2 + (3 * K θ - 3) * p θ * e θ - e θ ^ 2
  have hL_der : ∀ θ ∈ Ici (0 : ℝ), HasDerivAt L (L' θ) θ := fun θ _ ↦
    (((hp_der θ).pow 2).add ((hp_der θ).mul (he_der θ))).add
      (((he_der θ).pow 2).const_mul (3 / 2 : ℝ)) |>.congr_deriv (by dsimp [L']; ring)
  have hL_le : ∀ θ ∈ Ici (0 : ℝ), L' θ ≤ -(13 / 25 : ℝ) * L θ := fun θ hθ ↦ by
    obtain ⟨hK_lo, hK_hi⟩ := hK_bounds θ hθ
    have h1 : L' θ + (13 / 25 : ℝ) * L θ =
        -((2 - K θ - 13 / 25) * p θ ^ 2 + (-(3 * K θ - 3 + 13 / 25)) * p θ * e θ +
          (1 - (3 / 2 : ℝ) * (13 / 25)) * e θ ^ 2) := by
      dsimp [L', L]; ring
    have hA : (12 / 25 : ℝ) ≤ 2 - K θ - 13 / 25 := by linarith
    have hC : (11 / 50 : ℝ) = 1 - (3 / 2 : ℝ) * (13 / 25) := by norm_num
    have hB : |-(3 * K θ - 3 + 13 / 25)| ≤ 52 / 100 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hquad : (12 / 25 : ℝ) * p θ ^ 2 - (52 / 100 : ℝ) * |p θ| * |e θ| +
        (11 / 50 : ℝ) * e θ ^ 2 ≥ 0 := by
      have hsq : (100 * |p θ| - 65 * |e θ|) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [sq_abs (p θ), sq_abs (e θ)]
    have hmul_abs : -((-(3 * K θ - 3 + 13 / 25)) * p θ * e θ) ≤
        (52 / 100 : ℝ) * |p θ| * |e θ| := by
      have h1' : |(-(3 * K θ - 3 + 13 / 25)) * p θ * e θ| ≤ (52 / 100 : ℝ) * |p θ| * |e θ| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB (abs_nonneg _)) (abs_nonneg _)
      linarith [(abs_le.1 h1').1]
    nlinarith [sq_nonneg (p θ)]
  have hL_decay : ∀ θ ≥ 0, L θ ≤ (7 / 10 : ℝ) * Real.exp (-(13 / 25 * θ)) := fun θ hθ ↦ by
    have hd := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hL_der hL_le hθ
    have hL0 : L 0 = 7 / 10 := by dsimp [L]; rw [hp0, he0]; norm_num
    simpa [hL0] using hd
  have h_l_mono : AntitoneOn (fun θ ↦ p θ ^ 2 + p θ * e θ + e θ ^ 2) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun θ _ ↦ (((hp_der θ).pow 2).add ((hp_der θ).mul (he_der θ)) |>.add
        ((he_der θ).pow 2)).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (((hp_der θ).pow 2).add ((hp_der θ).mul (he_der θ)) |>.add
        ((he_der θ).pow 2)).differentiableAt.differentiableWithinAt)
      fun θ hθ ↦ by
        have hθ_n : 0 ≤ θ := interior_subset hθ
        obtain ⟨hK_lo, hK_hi⟩ := hK_bounds θ hθ_n
        have hd : HasDerivAt (fun r ↦ p r ^ 2 + p r * e r + e r ^ 2)
            (-(2 - K θ) * p θ ^ 2 + (2 * K θ - 3) * p θ * e θ - e θ ^ 2) θ :=
          ((((hp_der θ).pow 2).add ((hp_der θ).mul (he_der θ))).add
            ((he_der θ).pow 2)).congr_deriv (by ring)
        rw [hd.deriv]
        have hB : |2 * K θ - 3| ≤ 11 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
        have hquad : (1 : ℝ) * p θ ^ 2 - (11 / 10 : ℝ) * |p θ| * |e θ| + e θ ^ 2 ≥ 0 := by
          nlinarith [sq_nonneg (2 * |p θ| - |e θ|), sq_abs (p θ), sq_abs (e θ)]
        have hmul_abs : (2 * K θ - 3) * p θ * e θ ≤ (11 / 10 : ℝ) * |p θ| * |e θ| := by
          have h1' : |(2 * K θ - 3) * p θ * e θ| ≤ (11 / 10 : ℝ) * |p θ| * |e θ| := by
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hB (abs_nonneg _)) (abs_nonneg _)
          exact (abs_le.1 h1').2
        nlinarith [sq_nonneg (p θ)]
  have hp_sq_le : ∀ θ ≥ 0, p θ ^ 2 ≤ 1 := fun θ hθ ↦ by
    have hm := h_l_mono (mem_Ici.2 le_rfl) hθ hθ
    have h0 : p 0 ^ 2 + p 0 * e 0 + e 0 ^ 2 = 13 / 25 := by rw [hp0, he0]; norm_num
    have hge : (3 / 4 : ℝ) * p θ ^ 2 ≤ p θ ^ 2 + p θ * e θ + e θ ^ 2 := by
      nlinarith [sq_nonneg (p θ / 2 + e θ)]
    linarith
  let w : ℝ := √3 / 2
  have hw_pos : 0 < w := by positivity
  have hw_sq : w ^ 2 = 3 / 4 := by dsimp [w]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hw_lt : w ≤ 87 / 100 := by
    dsimp [w]
    have h3 : √3 ≤ 174 / 100 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have hw_ge : 577 / 1000 ≤ 1 / (2 * w) := by
    dsimp [w]
    rw [show 1 / (2 * (√3 / 2)) = 1 / √3 by ring, le_div_iff₀ (by positivity)]
    have h3 : √3 ≤ 1733 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have hdiff_le : ∀ θ ∈ Icc (0 : ℝ) (13 / 5), |e θ - prop22EEx w θ| < 2 / 5 := fun θ hθ ↦ by
    let dp : ℝ → ℝ := fun t ↦ p t - prop22PEx w t
    let de : ℝ → ℝ := fun t ↦ e t - prop22EEx w t
    let W : ℝ → ℝ := fun t ↦ (dp t ^ 2 + de t ^ 2) * Real.exp (-t)
    have hW_der : ∀ t ∈ Icc (0 : ℝ) (13 / 5),
        HasDerivAt W ((-(dp t ^ 2 + de t ^ 2) - 2 * dp t ^ 2 +
          2 * (K t - 1) * p t * de t) * Real.exp (-t)) t := fun t _ ↦ by
      have hex_d := prop22_ex_osc_derivs hw_pos hw_sq t
      have hdp : HasDerivAt dp (-de t - dp t) t :=
        ((hp_der t).sub hex_d.1).congr_deriv (by dsimp [dp, de]; ring)
      have hde : HasDerivAt de (dp t + (K t - 1) * p t) t :=
        ((he_der t).sub hex_d.2).congr_deriv (by dsimp [dp, K]; ring)
      have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using ((hasDerivAt_id t).neg).exp
      have hsum : HasDerivAt (fun s ↦ dp s ^ 2 + de s ^ 2)
          (2 * dp t * (-de t - dp t) + 2 * de t * (dp t + (K t - 1) * p t)) t :=
        ((hdp.pow 2).add (hde.pow 2)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
          |>.congr_deriv (by ring)
      exact (hsum.mul hexp).congr_deriv (by ring)
    have hW_bd : ∀ t ∈ Icc (0 : ℝ) (13 / 5), deriv W t ≤ (1 / 2500 : ℝ) := fun t ht ↦ by
      rw [(hW_der t ht).deriv]
      obtain ⟨hK_lo, hK_hi⟩ := hK_bounds t ht.1
      have hKm1_sq : (K t - 1) ^ 2 ≤ 1 / 2500 := by
        have habs : |K t - 1| ≤ 1 / 50 := abs_le.2 ⟨by linarith, by linarith⟩
        rw [← sq_abs]; nlinarith [abs_nonneg (K t - 1)]
      have hquad : -(de t ^ 2) + 2 * (K t - 1) * p t * de t ≤ (K t - 1) ^ 2 * p t ^ 2 := by
        nlinarith [sq_nonneg (de t - (K t - 1) * p t)]
      have hnum_le : -(dp t ^ 2 + de t ^ 2) - 2 * dp t ^ 2 + 2 * (K t - 1) * p t * de t ≤
          1 / 2500 := by
        have hp2 := hp_sq_le t ht.1
        have hp_prod : (K t - 1) ^ 2 * p t ^ 2 ≤ 1 / 2500 := by nlinarith [sq_nonneg (K t - 1)]
        linarith [sq_nonneg (dp t)]
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
      rcases le_or_gt (-(dp t ^ 2 + de t ^ 2) - 2 * dp t ^ 2 +
          2 * (K t - 1) * p t * de t) 0 with hle | hgt
      · exact (mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le).trans (by norm_num)
      · nlinarith [(Real.exp_pos (-t)).le]
    have hm := (convex_Icc 0 θ).image_sub_le_mul_sub_of_deriv_le
      (fun s hs ↦ (hW_der s ⟨hs.1, hs.2.trans hθ.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hW_der s ⟨(interior_subset hs).1,
        (interior_subset hs).2.trans hθ.2⟩).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ hW_bd s ⟨(interior_subset hs).1, (interior_subset hs).2.trans hθ.2⟩)
      0 (left_mem_Icc.2 hθ.1) θ (right_mem_Icc.2 hθ.1) hθ.1
    have hW0 : W 0 = 0 := by
      have hdp0 : dp 0 = 0 := by dsimp [dp, prop22PEx]; rw [hp0]; simp
      have hde0 : de 0 = 0 := by dsimp [de, prop22EEx]; rw [he0]; simp
      simp [W, hdp0, hde0]
    have hexp_t : Real.exp θ ≤ 22 := by
      have h3 : Real.exp θ ≤ Real.exp (3 : ℕ) :=
        Real.exp_le_exp.2 (by norm_num; linarith [hθ.2])
      have h3' : Real.exp (3 : ℕ) = Real.exp 1 ^ 3 := by
        rw [Nat.cast_ofNat, show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have h1 : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
      have hpow : Real.exp 1 ^ 3 ≤ (2.8 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 3
      have hcube : (2.8 : ℝ) ^ 3 ≤ 22 := by norm_num
      linarith
    have hde_sq : de θ ^ 2 < 4 / 25 := by
      have hW_le : W θ ≤ (1 / 2500 : ℝ) * (13 / 5) := by linarith [hm, hθ.2]
      have hsq : de θ ^ 2 ≤ (1 / 2500 : ℝ) * (13 / 5) * Real.exp θ := by
        have : dp θ ^ 2 + de θ ^ 2 = W θ * Real.exp θ := by
          dsimp [W]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        have hmul := mul_le_mul_of_nonneg_right hW_le (Real.exp_pos θ).le
        linarith [sq_nonneg (dp θ)]
      have hprod : (1 / 2500 : ℝ) * (13 / 5) * Real.exp θ ≤ (1 / 2500 : ℝ) * (13 / 5) * 22 :=
        mul_le_mul_of_nonneg_left hexp_t (by norm_num)
      linarith
    exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  intro θ hθ
  have hJ_eq : charJacobian 1 P₀ E₀ ρ₀ θ = (1 - s) + s * (2 / 5 + e θ) := by
    rw [charJacobian_eq_one_sub_deriv_add_charETilde hP₀1 hE₀1 ρ₀ θ, (hE₀_der ρ₀).deriv]
    have hse : charETilde 1 P₀ E₀ ρ₀ θ = s * e θ := by
      dsimp [e]; field_simp [hs_pos.ne']
    rw [hse]
    ring
  rw [hJ_eq]
  have hpos_term : 0 < 2 / 5 + e θ := by
    rcases le_or_gt θ (13 / 5) with hle | hgt
    · have he1 := prop22_ex_osc_nonneg hw_pos hw_lt hw_ge hθ hle
      have hd1 := (abs_lt.1 (hdiff_le θ ⟨hθ, hle⟩)).1
      linarith
    · have hL := hL_decay θ hθ
      have htheta_135 : (169 / 125 : ℝ) ≤ 13 / 25 * θ := by linarith
      have hexp_ge : 351 / 100 ≤ Real.exp (13 / 25 * θ) := by
        have h2 := (prop22_poly4_le_exp (by norm_num : (0 : ℝ) ≤ 169 / 125)).trans
          (Real.exp_le_exp.2 htheta_135)
        have hnum : (351 / 100 : ℝ) ≤ 1 + 169 / 125 + (169 / 125 : ℝ) ^ 2 / 2 +
            (169 / 125 : ℝ) ^ 3 / 6 + (169 / 125 : ℝ) ^ 4 / 24 := by norm_num
        exact hnum.trans h2
      have hinv_exp : Real.exp (-(13 / 25 * θ)) ≤ 100 / 351 := by
        rw [Real.exp_neg]
        exact (inv_anti₀ (by norm_num) hexp_ge).trans (by norm_num)
      have he_sq : (5 / 4 : ℝ) * e θ ^ 2 ≤ L θ := by
        dsimp [L]; nlinarith only [sq_nonneg (p θ + e θ / 2)]
      have he_lt : e θ ^ 2 < 4 / 25 := by
        have h1 : (5 / 4 : ℝ) * e θ ^ 2 ≤ (7 / 10 : ℝ) * (100 / 351) :=
          he_sq.trans (hL.trans (mul_le_mul_of_nonneg_left hinv_exp (by norm_num)))
        calc e θ ^ 2 = (4 / 5 : ℝ) * ((5 / 4 : ℝ) * e θ ^ 2) := by ring
          _ ≤ (4 / 5 : ℝ) * ((7 / 10 : ℝ) * (100 / 351)) :=
              mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ < 4 / 25 := by norm_num
      have he_abs : |e θ| < 2 / 5 := by
        have hrt : (2 / 5 : ℝ) = √(4 / 25) := by
          rw [show (4 / 25 : ℝ) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [← Real.sqrt_sq_eq_abs, hrt]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) he_lt
      linarith only [(abs_lt.1 he_abs).1]
  have h1 : 0 < 1 - s + s * (2 / 5 + e θ) := by
    have h2 : 0 ≤ s * (2 / 5 + e θ) := mul_nonneg hs_pos.le hpos_term.le
    rcases eq_or_lt_of_le hs_le with heq | hlt
    · rw [heq]; simp only [sub_self, one_mul, zero_add]; exact hpos_term
    · have : 0 < 1 - s := sub_pos.2 hlt
      linarith only [this, h2]
  exact h1

private lemma prop22_ex_osc_match (θrev : ℝ) (hθrev : 0 ≤ θrev) :
    let P₀ : ℝ → ℝ := fun ρ ↦ (1 / 50 : ℝ) * Real.arctan (10 * ρ)
    let E₀ : ℝ → ℝ := fun ρ ↦ (3 / 50 : ℝ) * Real.arctan (10 * ρ)
    let w : ℝ := √3 / 2
    charPTilde 1 P₀ E₀ 0 θrev = prop22PEx w θrev ∧
    charETilde 1 P₀ E₀ 0 θrev = prop22EEx w θrev := by
  intro P₀ E₀ w
  obtain ⟨hP₀, hP₀_der_raw⟩ := prop22_scaled_arctan_smooth_deriv (1 / 50) 10
  obtain ⟨hE₀, hE₀_der_raw⟩ := prop22_scaled_arctan_smooth_deriv (3 / 50) 10
  have hP₀2 : ContDiff ℝ 2 P₀ := hP₀.of_le (by simp)
  have hE₀2 : ContDiff ℝ 2 E₀ := hE₀.of_le (by simp)
  have hP₀_der : HasDerivAt P₀ (1 / 5 : ℝ) 0 :=
    (hP₀_der_raw 0).congr_deriv (by norm_num)
  have hE₀_der : HasDerivAt E₀ (3 / 5 : ℝ) 0 :=
    (hE₀_der_raw 0).congr_deriv (by norm_num)
  have h0_z : ∀ t, charP 1 P₀ E₀ 0 t = 0 ∧ charE 1 P₀ E₀ 0 t = 0 := fun t ↦ by
    have h := eq_charFlow_of_hasDerivAt (ν := 1) (P₀ := P₀) (E₀ := E₀) (ρ₀ := 0)
      (P := fun _ ↦ 0) (E := fun _ ↦ 0) (ρ := fun _ ↦ 0)
      (by simp [P₀]) (by simp [E₀]) rfl
      (fun _ ↦ by simpa using hasDerivAt_const _ (0 : ℝ))
      (fun _ ↦ by simpa using hasDerivAt_const _ (0 : ℝ))
      (fun _ ↦ by simpa using hasDerivAt_const _ (0 : ℝ)) t
    exact ⟨h.1.symm, h.2.1.symm⟩
  have hw_pos : 0 < w := by positivity
  have hw_sq : w ^ 2 = 3 / 4 := by dsimp [w]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let D : ℝ → ℝ := fun θ ↦
    (charPTilde 1 P₀ E₀ 0 θ - prop22PEx w θ) ^ 2 + (charETilde 1 P₀ E₀ 0 θ - prop22EEx w θ) ^ 2
  have hD_der : ∀ θ, HasDerivAt D (-2 * (charPTilde 1 P₀ E₀ 0 θ - prop22PEx w θ) ^ 2) θ :=
    fun θ ↦ by
      obtain ⟨h1, h2⟩ := hasDerivAt_charPTilde_charETilde (ν := 1) hP₀2 hE₀2 0 θ
      rw [(h0_z θ).1, relCurvature_zero, one_mul] at h2
      have hd1 := (h1.sub (prop22_ex_osc_derivs hw_pos hw_sq θ).1).pow 2
      have hd2 := (h2.sub (prop22_ex_osc_derivs hw_pos hw_sq θ).2).pow 2
      have hd := hd1.add hd2
      change HasDerivAt (fun t ↦ (charPTilde 1 P₀ E₀ 0 t - prop22PEx w t) ^ 2 +
          (charETilde 1 P₀ E₀ 0 t - prop22EEx w t) ^ 2) _ θ at hd
      refine hd.congr_deriv ?_
      dsimp only [Pi.sub_apply, Pi.pow_apply]
      ring
  have hanti : AntitoneOn D (Icc 0 θrev) := antitoneOn_of_deriv_nonpos (convex_Icc 0 θrev)
    (fun θ _ ↦ (hD_der θ).continuousAt.continuousWithinAt)
    (fun θ _ ↦ (hD_der θ).differentiableAt.differentiableWithinAt)
    fun θ _ ↦ by
      rw [(hD_der θ).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have hm := hanti (left_mem_Icc.2 hθrev) (right_mem_Icc.2 hθrev) hθrev
  have hD0 : D 0 = 0 := by
    dsimp [D, prop22PEx, prop22EEx]
    rw [charPTilde_zero, charETilde_zero, hP₀_der.deriv, hE₀_der.deriv]
    norm_num
  have hD_le0 : D θrev ≤ 0 := by linarith
  dsimp [D] at hD_le0
  exact ⟨by nlinarith [sq_nonneg (charETilde 1 P₀ E₀ 0 θrev - prop22EEx w θrev)],
    by nlinarith [sq_nonneg (charPTilde 1 P₀ E₀ 0 θrev - prop22PEx w θrev)]⟩

/-! ### Counterexamples to literal Proposition 2.2 (`\label{utv2.2}`, `\eqref{cond_bl}`) -/

/-- First counterexample refuting literal Proposition 2.2 (`\label{utv2.2}`, lines 396–404):
for $\nu = 1$, $P_0(\rho) = \frac{1}{50}\arctan(10\rho)$, and
$E_0(\rho) = \frac{3}{50}\arctan(10\rho)$, all hypotheses of Proposition 2.2 hold ($0 < \nu <
2\sqrt{K_-}$ globally, $C^\infty$, bounded, non-simple-wave, and `\eqref{cond_bl}` strictly
positive at $\rho_0 = 0$ for **both** the repaired and printed $T_-$), yet the solution stays
classically $C^2$ globally on $\mathbb{R} \times [0, \infty)$ and completes a full revolution at
$\theta_{\mathrm{rev}} = 4\pi / \sqrt{3} \ge 2\pi$ along $\rho_0 = 0$. -/
theorem not_prop2_2_full_revolution_before_blowup :
    let ν : ℝ := 1
    let P₀ : ℝ → ℝ := fun ρ ↦ (1 / 50) * Real.arctan (10 * ρ)
    let E₀ : ℝ → ℝ := fun ρ ↦ (3 / 50) * Real.arctan (10 * ρ)
    (∀ ρ₀, 0 < ν ∧ ν < 2 * √(curvatureLower (P₀ ρ₀) (E₀ ρ₀))) ∧
    ContDiff ℝ ∞ P₀ ∧ ContDiff ℝ ∞ E₀ ∧
    (∃ M, ∀ ρ, |P₀ ρ| ≤ M ∧ |E₀ ρ| ≤ M) ∧
    ¬ IsSimpleWaveData ν P₀ E₀ ∧
    (let Km := curvatureLower (P₀ 0) (E₀ 0)
      let α := deriv E₀ 0
      let β := deriv P₀ 0
      let T_rep := ellipticBlowupAngleTime Km ν (α / β)
      let T_prt := ellipticBlowupAngleTimePrinted Km ν (α / β)
      (0 < β ^ 2 + Real.exp (ν * T_rep) / Km * (2 * α - 1) +
        (1 / (Km - ν ^ 2 / 4) - Real.exp (ν * T_rep) / Km) * α ^ 2) ∧
      (0 < β ^ 2 + Real.exp (ν * T_prt) / Km * (2 * α - 1) +
        (1 / (Km - ν ^ 2 / 4) - Real.exp (ν * T_prt) / Km) * α ^ 2)) ∧
    (∀ ρ₀, ∀ θ ≥ 0, 0 < charJacobian ν P₀ E₀ ρ₀ θ) ∧
    (∃ P E : ℝ × ℝ → ℝ, IsClassicalPlasmaSolution ν P₀ E₀ (Ici 0) P E) ∧
    (∃ θrev ≥ 2 * Real.pi,
      (∀ θ ∈ Icc 0 θrev, 0 < charJacobian ν P₀ E₀ 0 θ) ∧
      ∃ c > 0, charPTilde ν P₀ E₀ 0 θrev = c * deriv P₀ 0 ∧
        charETilde ν P₀ E₀ 0 θrev = c * deriv E₀ 0) := by
  intro ν P₀ E₀
  obtain ⟨hP₀, hP₀_der_raw⟩ := prop22_scaled_arctan_smooth_deriv (1 / 50) 10
  obtain ⟨hE₀, hE₀_der_raw⟩ := prop22_scaled_arctan_smooth_deriv (3 / 50) 10
  have hP₀2 : ContDiff ℝ 2 P₀ := hP₀.of_le (by simp)
  have hE₀2 : ContDiff ℝ 2 E₀ := hE₀.of_le (by simp)
  have hP₀_der : ∀ ρ, HasDerivAt P₀ ((1 / 5 : ℝ) * (1 + (10 * ρ) ^ 2)⁻¹) ρ := fun ρ ↦
    (hP₀_der_raw ρ).congr_deriv (by ring)
  have hE₀_der : ∀ ρ, HasDerivAt E₀ ((3 / 5 : ℝ) * (1 + (10 * ρ) ^ 2)⁻¹) ρ := fun ρ ↦
    (hE₀_der_raw ρ).congr_deriv (by ring)
  have hKm_unif : ∀ ρ₀, (98 / 100 : ℝ) ≤ curvatureLower (P₀ ρ₀) (E₀ ρ₀) := prop22_ex_km_unif
  have hJ_pos : ∀ ρ₀, ∀ θ ≥ 0, 0 < charJacobian ν P₀ E₀ ρ₀ θ :=
    prop22_ex_charJacobian_pos
  obtain ⟨P, E, hsol, -⟩ := exists_classicalPlasmaSolution_Ici_of_charJacobian_pos hP₀2 hE₀2 hJ_pos
  refine ⟨fun ρ₀ ↦ ⟨by norm_num [ν], ?_⟩, hP₀, hE₀, ⟨3 / 25, fun ρ ↦ ?_⟩, ?_, ?_, hJ_pos,
    ⟨P, E, hsol⟩, ?_⟩
  · have hKm := hKm_unif ρ₀
    have hrt : (1 / 2 : ℝ) < √(curvatureLower (P₀ ρ₀) (E₀ ρ₀)) :=
      Real.lt_sqrt_of_sq_lt (by linarith)
    dsimp [ν]; linarith
  · have harctan : |Real.arctan (10 * ρ)| ≤ Real.pi / 2 :=
      abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    have hP_bd : |P₀ ρ| ≤ 3 / 25 := by
      dsimp [P₀]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 50)]
      linarith [Real.pi_lt_four]
    have hE_bd : |E₀ ρ| ≤ 3 / 25 := by
      dsimp [E₀]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 50)]
      linarith [Real.pi_lt_four]
    exact ⟨hP_bd, hE_bd⟩
  · intro hsw
    obtain ⟨w, hw_diff, hw_eq, hw_ode⟩ := (isSimpleWaveData_iff ν P₀ E₀).1 hsw
    have hw_fun : ∀ ρ, w (P₀ ρ) = 3 * P₀ ρ := fun ρ ↦ by
      rw [← hw_eq ρ]; simp [P₀, E₀]; ring
    have hcomp : HasDerivAt (fun r ↦ 3 * P₀ r)
        (deriv w (P₀ 1) * ((1 / 5 : ℝ) * (1 + (10 * 1 : ℝ) ^ 2)⁻¹)) 1 :=
      ((hw_diff (P₀ 1)).hasDerivAt.comp 1 (hP₀_der 1)).congr_of_eventuallyEq
        (.of_forall fun r ↦ (hw_fun r).symm)
    have hlin : HasDerivAt (fun r ↦ 3 * P₀ r) (3 * ((1 / 5 : ℝ) * (1 + (10 * 1) ^ 2)⁻¹)) 1 :=
      (hP₀_der 1).const_mul 3
    have heq := hlin.unique hcomp
    have hP1' : (1 / 5 : ℝ) * (1 + (10 * 1 : ℝ) ^ 2)⁻¹ ≠ 0 := by norm_num
    have hdw : deriv w (P₀ 1) = 3 := mul_right_cancel₀ hP1' (by linarith)
    have hode1 := hw_ode 1
    rw [hw_fun 1, hdw] at hode1
    have hP1_pos : 0 < P₀ 1 := by
      dsimp [P₀]
      exact mul_pos (by norm_num) (Real.arctan_pos.2 (by norm_num))
    have hrel_pos : 0 < relVelocity (P₀ 1) := by
      rw [relVelocity_eq_div_lorentzGamma]; exact div_pos hP1_pos (lorentzGamma_pos _)
    dsimp [ν] at hode1
    linarith
  · have hP0 : P₀ 0 = 0 := by simp [P₀]
    have hE0 : E₀ 0 = 0 := by simp [E₀]
    have hKm0 : curvatureLower (P₀ 0) (E₀ 0) = 1 := by rw [hP0, hE0, curvatureLower_zero]
    have hα0 : deriv E₀ 0 = 3 / 5 := by simp [(hE₀_der 0).deriv]
    have hβ0 : deriv P₀ 0 = 1 / 5 := by simp [(hP₀_der 0).deriv]
    dsimp only []
    rw [hKm0, hα0, hβ0]
    have h_calc : ∀ T : ℝ, 0 ≤ T → T ≤ 1 →
        0 < (1 / 5 : ℝ) ^ 2 + Real.exp (1 * T) / 1 * (2 * (3 / 5) - 1) +
          (1 / (1 - 1 ^ 2 / 4) - Real.exp (1 * T) / 1) * (3 / 5) ^ 2 := fun T hT0 hT1 ↦ by
      have hexp_lo : 1 ≤ Real.exp (1 * T) := Real.one_le_exp (by positivity)
      have hexp_hi : Real.exp (1 * T) ≤ 2.8 :=
        (Real.exp_le_exp.2 (by linarith)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
      norm_num at *
      linarith
    have hω : ellipticFreq 1 1 = √(3 / 4) := by rw [ellipticFreq_apply]; norm_num
    have hω_ge : 1 / 2 ≤ ellipticFreq 1 1 := by
      rw [hω]; exact Real.le_sqrt_of_sq_le (by norm_num)
    have hω_le : ellipticFreq 1 1 ≤ 1 := by
      rw [hω]; exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have htan_lo : (3 / 5 / (1 / 5) + 1 / 2) / ellipticFreq 1 1 ≥ 7 / 2 := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]
      nlinarith
    have hdiff_le : Real.pi / 2 - Real.arctan ((3 / 5 / (1 / 5) + 1 / 2) / ellipticFreq 1 1) ≤
        2 / 7 := by
      have harc : Real.pi / 2 - Real.arctan ((3 / 5 / (1 / 5) + 1 / 2) / ellipticFreq 1 1) =
          Real.arctan (((3 / 5 / (1 / 5) + 1 / 2) / ellipticFreq 1 1)⁻¹) :=
        (Real.arctan_inv_of_pos (by linarith)).symm
      rw [harc]
      have hinv_le : ((3 / 5 / (1 / 5) + 1 / 2) / ellipticFreq 1 1)⁻¹ ≤ 2 / 7 := by
        rw [show (2 / 7 : ℝ) = (7 / 2)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) htan_lo
      exact (prop22_arctan_le_self (by positivity)).trans hinv_le
    refine ⟨h_calc _ (ellipticBlowupAngleTime_pos (by norm_num) _).le ?_, h_calc _ ?_ ?_⟩
    · rw [ellipticBlowupAngleTime_apply, div_le_iff₀ (by positivity)]
      linarith [hdiff_le, hω_ge]
    · rw [ellipticBlowupAngleTimePrinted_apply]
      exact div_nonneg (sub_nonneg.2 (Real.arctan_lt_pi_div_two _).le) (by norm_num)
    · rw [ellipticBlowupAngleTimePrinted_apply, div_le_iff₀ (by norm_num)]
      nlinarith [hdiff_le]
  · let θrev : ℝ := 4 * Real.pi / √3
    have hθrev_nn : 0 ≤ θrev := by positivity
    have hθrev_ge : 2 * Real.pi ≤ θrev := by
      dsimp [θrev]
      rw [le_div_iff₀ (by positivity)]
      have h3 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      nlinarith [Real.pi_pos]
    have h_match := prop22_ex_osc_match θrev hθrev_nn
    have hw_ang : (√3 / 2) * θrev = 2 * Real.pi := by
      dsimp [θrev]; field_simp [(by positivity : √3 ≠ 0)]; ring
    refine ⟨θrev, hθrev_ge, fun θ hθ ↦ hJ_pos 0 θ hθ.1, Real.exp (-(θrev / 2)),
      Real.exp_pos _, ?_, ?_⟩
    · rw [h_match.1, prop22PEx, hw_ang, Real.sin_two_pi, Real.cos_two_pi, (hP₀_der 0).deriv]
      norm_num
    · rw [h_match.2, prop22EEx, hw_ang, Real.sin_two_pi, Real.cos_two_pi, (hE₀_der 0).deriv]
      norm_num

/-- Second counterexample refuting literal Proposition 2.2 (`\label{utv2.2}`, lines 396–404)
even when restricted to $\beta < 0$ everywhere: for $\nu = 99/50$,
$P_0(\rho) = -\frac{1}{2000}\arctan(20\rho)$, and
$E_0(\rho) = -\frac{3}{200}\arctan(20\rho)$, the data satisfy $0 < \nu < 2\sqrt{K_-}$ globally,
$C^\infty$, bounded, non-simple-wave, $\beta < 0$ and $1 - \alpha > 1$ everywhere on $\mathbb{R}$,
and at $\rho_0 = 0$ satisfy **both** `\eqref{cond_bl}` (for both repaired and printed $T_-$) and the
proof inequality on line 455, yet admit a global classical $C^2$ solution on $\mathbb{R} \times [0,
\infty)$ (`J > 0` everywhere). -/
theorem not_prop2_2_quadrantIV_beta_neg :
    let ν : ℝ := 99 / 50
    let P₀ : ℝ → ℝ := fun ρ ↦ -(1 / 2000) * Real.arctan (20 * ρ)
    let E₀ : ℝ → ℝ := fun ρ ↦ -(3 / 200) * Real.arctan (20 * ρ)
    (∀ ρ₀, 0 < ν ∧ ν < 2 * √(curvatureLower (P₀ ρ₀) (E₀ ρ₀))) ∧
    ContDiff ℝ ∞ P₀ ∧ ContDiff ℝ ∞ E₀ ∧
    (∃ M, ∀ ρ, |P₀ ρ| ≤ M ∧ |E₀ ρ| ≤ M) ∧
    ¬ IsSimpleWaveData ν P₀ E₀ ∧
    (∀ ρ, deriv P₀ ρ < 0 ∧ 0 < 1 - deriv E₀ ρ) ∧
    (let Km := curvatureLower (P₀ 0) (E₀ 0)
      let α := deriv E₀ 0
      let β := deriv P₀ 0
      let u₀ := α / β
      let lam₀ := (1 - α) / β
      let T_rep := ellipticBlowupAngleTime Km ν u₀
      let T_prt := ellipticBlowupAngleTimePrinted Km ν u₀
      (0 < β ^ 2 + Real.exp (ν * T_rep) / Km * (2 * α - 1) +
        (1 / (Km - ν ^ 2 / 4) - Real.exp (ν * T_rep) / Km) * α ^ 2) ∧
      (0 < β ^ 2 + Real.exp (ν * T_prt) / Km * (2 * α - 1) +
        (1 / (Km - ν ^ 2 / 4) - Real.exp (ν * T_prt) / Km) * α ^ 2) ∧
      (0 < Km - Real.exp (ν * T_rep) *
        ((Km - ν ^ 2 / 4) / ((u₀ + ν / 2) ^ 2 + (Km - ν ^ 2 / 4))) * lam₀ ^ 2)) ∧
    (∀ ρ₀, ∀ θ ≥ 0, 0 < charJacobian ν P₀ E₀ ρ₀ θ) ∧
    (∃ P E : ℝ × ℝ → ℝ, IsClassicalPlasmaSolution ν P₀ E₀ (Ici 0) P E) := by
  intro ν P₀ E₀
  obtain ⟨hP₀, hP₀_der_raw⟩ := prop22_scaled_arctan_smooth_deriv (-(1 / 2000)) 20
  obtain ⟨hE₀, hE₀_der_raw⟩ := prop22_scaled_arctan_smooth_deriv (-(3 / 200)) 20
  have hP₀2 : ContDiff ℝ 2 P₀ := hP₀.of_le (by simp)
  have hE₀2 : ContDiff ℝ 2 E₀ := hE₀.of_le (by simp)
  have hP₀1 : ContDiff ℝ 1 P₀ := hP₀.of_le (by simp)
  have hE₀1 : ContDiff ℝ 1 E₀ := hE₀.of_le (by simp)
  have hP₀_der : ∀ ρ, HasDerivAt P₀ (-(1 / 100 : ℝ) * (1 + (20 * ρ) ^ 2)⁻¹) ρ := fun ρ ↦
    (hP₀_der_raw ρ).congr_deriv (by ring)
  have hE₀_der : ∀ ρ, HasDerivAt E₀ (-(3 / 10 : ℝ) * (1 + (20 * ρ) ^ 2)⁻¹) ρ := fun ρ ↦
    (hE₀_der_raw ρ).congr_deriv (by ring)
  have hKm_unif : ∀ ρ₀, (99 / 100 : ℝ) ≤ curvatureLower (P₀ ρ₀) (E₀ ρ₀) := fun ρ₀ ↦ by
    have harctan : |Real.arctan (20 * ρ₀)| ≤ Real.pi / 2 :=
      abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    have hP_sq : P₀ ρ₀ ^ 2 ≤ 1 / 1000000 := by
      have habs : |P₀ ρ₀| ≤ 1 / 1000 := by
        dsimp [P₀]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2000)]
        linarith [Real.pi_lt_four]
      rw [← sq_abs]; nlinarith [abs_nonneg (P₀ ρ₀)]
    have hE_sq : E₀ ρ₀ ^ 2 ≤ 9 / 10000 := by
      have habs : |E₀ ρ₀| ≤ 3 / 100 := by
        dsimp [E₀]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 200)]
        linarith [Real.pi_lt_four]
      rw [← sq_abs]; nlinarith [abs_nonneg (E₀ ρ₀)]
    have hrt : √(1 + P₀ ρ₀ ^ 2) ≤ 1 + P₀ ρ₀ ^ 2 / 2 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (P₀ ρ₀)]⟩
    have hEn_le : charEnergy (P₀ ρ₀) (E₀ ρ₀) ≤ 2002 / 1000 := by
      rw [charEnergy_apply]
      nlinarith
    rw [curvatureLower_apply]
    have hpow : charEnergy (P₀ ρ₀) (E₀ ρ₀) ^ 3 ≤ (2002 / 1000 : ℝ) ^ 3 := by
      have hEn_nn := (charEnergy_pos (P₀ ρ₀) (E₀ ρ₀)).le
      nlinarith [sq_nonneg (charEnergy (P₀ ρ₀) (E₀ ρ₀))]
    exact (by norm_num : (99 / 100 : ℝ) ≤ 8 / (2002 / 1000 : ℝ) ^ 3).trans
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos (charEnergy_pos _ _) 3) hpow)
  have hJ_pos : ∀ ρ₀, ∀ θ ≥ 0, 0 < charJacobian ν P₀ E₀ ρ₀ θ := by
    intro ρ₀
    let Pt : ℝ → ℝ := charPTilde ν P₀ E₀ ρ₀
    let Et : ℝ → ℝ := charETilde ν P₀ E₀ ρ₀
    let K : ℝ → ℝ := fun θ ↦ relCurvature (charP ν P₀ E₀ ρ₀ θ)
    let L : ℝ → ℝ := fun θ ↦ Pt θ ^ 2 + (3 / 2 : ℝ) * Pt θ * Et θ + Et θ ^ 2
    have hL_der : ∀ θ, HasDerivAt L
        (-(2 * ν - (3 / 2 : ℝ) * K θ) * Pt θ ^ 2 +
          (2 * K θ - 2 - (3 / 2 : ℝ) * ν) * Pt θ * Et θ - (3 / 2 : ℝ) * Et θ ^ 2) θ :=
      fun θ ↦ by
        obtain ⟨h1, h2⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀2 hE₀2 ρ₀ θ
        have h12 : HasDerivAt (fun t ↦ (3 / 2 : ℝ) * Pt t * Et t)
            ((3 / 2 : ℝ) * ((-Et θ - ν * Pt θ) * Et θ + Pt θ * (K θ * Pt θ))) θ := by
          have hmul := (h1.const_mul (3 / 2 : ℝ)).mul h2
          have hfun : (fun t ↦ (3 / 2 : ℝ) * Pt t * Et t) =
              (fun t ↦ (3 / 2 : ℝ) * Pt t) * Et := funext fun _ ↦ rfl
          rw [hfun]
          exact hmul.congr_deriv (by ring)
        have hd := ((h1.pow 2).add h12).add (h2.pow 2)
        have hLfun : (fun t ↦ Pt t ^ 2 + (3 / 2 : ℝ) * Pt t * Et t + Et t ^ 2) = L := rfl
        change HasDerivAt (Pt ^ 2 + (fun t ↦ (3 / 2 : ℝ) * Pt t * Et t) + Et ^ 2) _ θ at hd
        have hd' : HasDerivAt L _ θ := hd.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
        exact hd'.congr_deriv (by dsimp [Pt, Et, K]; ring)
    have hL_anti : AntitoneOn L (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun θ _ ↦ (hL_der θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hL_der θ).differentiableAt.differentiableWithinAt)
      fun θ hθ ↦ by
        have hθ_n : 0 ≤ θ := interior_subset hθ
        have hK_lo : (99 / 100 : ℝ) ≤ K θ :=
          (hKm_unif ρ₀).trans
            (curvatureLower_le_relCurvature_char (by norm_num [ν]) P₀ E₀ ρ₀ hθ_n)
        have hK_hi : K θ ≤ 1 := relCurvature_char_le_one ν P₀ E₀ ρ₀ θ
        rw [(hL_der θ).deriv]
        have hB : |2 * K θ - 2 - (3 / 2 : ℝ) * ν| ≤ 3 :=
          abs_le.2 ⟨by norm_num [ν]; linarith, by norm_num [ν]; linarith⟩
        have hquad : 2 * Pt θ ^ 2 - 3 * |Pt θ| * |Et θ| + (3 / 2 : ℝ) * Et θ ^ 2 ≥ 0 := by
          nlinarith [sq_nonneg (4 * |Pt θ| - 3 * |Et θ|), sq_abs (Pt θ), sq_abs (Et θ)]
        have hmul_abs : (2 * K θ - 2 - (3 / 2 : ℝ) * ν) * Pt θ * Et θ ≤
            3 * |Pt θ| * |Et θ| := by
          have h1' : |(2 * K θ - 2 - (3 / 2 : ℝ) * ν) * Pt θ * Et θ| ≤
              3 * |Pt θ| * |Et θ| := by
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hB (abs_nonneg _)) (abs_nonneg _)
          exact (abs_le.1 h1').2
        have hA : (2 : ℝ) ≤ 2 * ν - (3 / 2 : ℝ) * K θ := by norm_num [ν]; linarith
        nlinarith [sq_nonneg (Pt θ)]
    intro θ hθ
    have hm := hL_anti (mem_Ici.2 le_rfl) hθ hθ
    have hinv_nn : 0 ≤ (1 + (20 * ρ₀) ^ 2)⁻¹ := inv_nonneg.2 (by positivity)
    have hinv_le : (1 + (20 * ρ₀) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg (20 * ρ₀)])
    have hL0 : L 0 ≤ 946 / 10000 := by
      dsimp [L, Pt, Et]
      rw [charPTilde_zero, charETilde_zero, (hP₀_der ρ₀).deriv, (hE₀_der ρ₀).deriv]
      nlinarith [sq_nonneg (1 + (20 * ρ₀) ^ 2)⁻¹]
    have hEt_sq : (7 / 16 : ℝ) * Et θ ^ 2 ≤ L θ := by
      dsimp [L]; nlinarith [sq_nonneg (Pt θ + (3 / 4 : ℝ) * Et θ)]
    have hEt_gt : -1 < Et θ := by nlinarith
    rw [charJacobian_eq_one_sub_deriv_add_charETilde hP₀1 hE₀1 ρ₀ θ, (hE₀_der ρ₀).deriv]
    nlinarith
  obtain ⟨P, E, hsol, -⟩ := exists_classicalPlasmaSolution_Ici_of_charJacobian_pos hP₀2 hE₀2 hJ_pos
  refine ⟨fun ρ₀ ↦ ⟨by norm_num [ν], ?_⟩, hP₀, hE₀, ⟨3 / 100, fun ρ ↦ ?_⟩, ?_, fun ρ ↦ ?_, ?_,
    hJ_pos, ⟨P, E, hsol⟩⟩
  · have hKm := hKm_unif ρ₀
    have hrt : (99 / 100 : ℝ) < √(curvatureLower (P₀ ρ₀) (E₀ ρ₀)) :=
      Real.lt_sqrt_of_sq_lt (by linarith)
    dsimp [ν]; linarith
  · have harctan : |Real.arctan (20 * ρ)| ≤ Real.pi / 2 :=
      abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    have hP_bd : |P₀ ρ| ≤ 3 / 100 := by
      dsimp [P₀]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2000)]
      linarith [Real.pi_lt_four]
    have hE_bd : |E₀ ρ| ≤ 3 / 100 := by
      dsimp [E₀]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 200)]
      linarith [Real.pi_lt_four]
    exact ⟨hP_bd, hE_bd⟩
  · intro hsw
    obtain ⟨w, hw_diff, hw_eq, hw_ode⟩ := (isSimpleWaveData_iff ν P₀ E₀).1 hsw
    have hw_fun : ∀ ρ, w (P₀ ρ) = 30 * P₀ ρ := fun ρ ↦ by
      rw [← hw_eq ρ]; simp [P₀, E₀]; ring
    have hcomp : HasDerivAt (fun r ↦ 30 * P₀ r)
        (deriv w (P₀ 1) * (-(1 / 100 : ℝ) * (1 + (20 * 1 : ℝ) ^ 2)⁻¹)) 1 :=
      ((hw_diff (P₀ 1)).hasDerivAt.comp 1 (hP₀_der 1)).congr_of_eventuallyEq
        (.of_forall fun r ↦ (hw_fun r).symm)
    have hlin : HasDerivAt (fun r ↦ 30 * P₀ r)
        (30 * (-(1 / 100 : ℝ) * (1 + (20 * 1) ^ 2)⁻¹)) 1 :=
      (hP₀_der 1).const_mul 30
    have heq := hlin.unique hcomp
    have hP1' : -(1 / 100 : ℝ) * (1 + (20 * 1 : ℝ) ^ 2)⁻¹ ≠ 0 := by norm_num
    have hdw : deriv w (P₀ 1) = 30 := mul_right_cancel₀ hP1' (by linarith)
    have hode1 := hw_ode 1
    rw [hw_fun 1, hdw] at hode1
    have hP1_neg : P₀ 1 < 0 := by
      dsimp [P₀]
      exact mul_neg_of_neg_of_pos (by norm_num) (Real.arctan_pos.2 (by norm_num))
    have hrel_neg : relVelocity (P₀ 1) < 0 := by
      rw [relVelocity_eq_div_lorentzGamma]; exact div_neg_of_neg_of_pos hP1_neg (lorentzGamma_pos _)
    dsimp [ν] at hode1
    nlinarith
  · rw [(hP₀_der ρ).deriv, (hE₀_der ρ).deriv]
    have hinv_pos : 0 < (1 + (20 * ρ) ^ 2)⁻¹ := inv_pos.2 (by positivity)
    exact ⟨by nlinarith, by nlinarith⟩
  · have hP0 : P₀ 0 = 0 := by simp [P₀]
    have hE0 : E₀ 0 = 0 := by simp [E₀]
    have hKm0 : curvatureLower (P₀ 0) (E₀ 0) = 1 := by rw [hP0, hE0, curvatureLower_zero]
    have hα0 : deriv E₀ 0 = -(3 / 10) := by simp [(hE₀_der 0).deriv]
    have hβ0 : deriv P₀ 0 = -(1 / 100) := by simp [(hP₀_der 0).deriv]
    dsimp only []
    rw [hKm0, hα0, hβ0]
    have hu_eq : -(3 / 10 : ℝ) / -(1 / 100) = 30 := by norm_num
    have hlam_eq : (1 - -(3 / 10 : ℝ)) / -(1 / 100) = -130 := by norm_num
    rw [hu_eq, hlam_eq]
    have hT_bd : ∀ T : ℝ, 0 ≤ T → T ≤ 1 / 4 →
        (0 < (-(1 / 100 : ℝ)) ^ 2 + Real.exp (99 / 50 * T) / 1 * (2 * -(3 / 10) - 1) +
          (1 / (1 - (99 / 50) ^ 2 / 4) - Real.exp (99 / 50 * T) / 1) * (-(3 / 10)) ^ 2) ∧
        (0 < 1 - Real.exp (99 / 50 * T) *
          ((1 - (99 / 50) ^ 2 / 4) / ((30 + 99 / 50 / 2) ^ 2 +
            (1 - (99 / 50) ^ 2 / 4))) * (-130 : ℝ) ^ 2) := by
      intro T hT0 hT_le
      have hexp_ge : 1 ≤ Real.exp (99 / 50 * T) := Real.one_le_exp (by positivity)
      have hexp_le : Real.exp (99 / 50 * T) ≤ 7 / 4 := by
        have h1 : Real.exp (99 / 50 * T) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
        have h2 : Real.exp (1 / 2) ^ 2 ≤ 3 := by
          rw [← Real.exp_nat_mul]; simp only [Nat.cast_ofNat]
          ring_nf; exact Real.exp_one_lt_d9.le.trans (by norm_num)
        have h3 : Real.exp (1 / 2) ≤ √3 := Real.le_sqrt_of_sq_le h2
        have h4 : √3 ≤ 7 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
        linarith only [h1, h3, h4]
      refine ⟨?_, ?_⟩
      · norm_num at *
        linarith only [hexp_le]
      · norm_num at *
        linarith only [hexp_le]
    have hω : ellipticFreq 1 (99 / 50) = √(199 / 10000) := by
      rw [ellipticFreq_apply]; norm_num
    have hω_gt : 14 / 100 ≤ ellipticFreq 1 (99 / 50) := by
      rw [hω]; exact Real.le_sqrt_of_sq_le (by norm_num)
    have htan_lo : (30 + 99 / 50 / 2) / ellipticFreq 1 (99 / 50) ≥ 205 := by
      have hω_lt : ellipticFreq 1 (99 / 50) ≤ 15 / 100 := by
        rw [hω]; exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have hω_pos : 0 < ellipticFreq 1 (99 / 50) := by positivity
      rw [ge_iff_le, le_div_iff₀ hω_pos]
      nlinarith
    have hdiff_le : Real.pi / 2 - Real.arctan ((30 + 99 / 50 / 2) / ellipticFreq 1 (99 / 50)) ≤
        1 / 205 := by
      have harc : Real.pi / 2 - Real.arctan ((30 + 99 / 50 / 2) / ellipticFreq 1 (99 / 50)) =
          Real.arctan (((30 + 99 / 50 / 2) / ellipticFreq 1 (99 / 50))⁻¹) :=
        (Real.arctan_inv_of_pos (by linarith)).symm
      rw [harc]
      have hinv_le : ((30 + 99 / 50 / 2) / ellipticFreq 1 (99 / 50))⁻¹ ≤ 1 / 205 := by
        rw [show (1 / 205 : ℝ) = (205 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) htan_lo
      exact (prop22_arctan_le_self (by positivity)).trans hinv_le
    have hTrep_pos : 0 ≤ ellipticBlowupAngleTime 1 (99 / 50) 30 :=
      (ellipticBlowupAngleTime_pos (by norm_num) 30).le
    have hTrep_le : ellipticBlowupAngleTime 1 (99 / 50) 30 ≤ 1 / 4 := by
      rw [ellipticBlowupAngleTime_apply, div_le_iff₀ (by positivity)]
      linarith [hdiff_le, hω_gt]
    have hTprt_pos : 0 ≤ ellipticBlowupAngleTimePrinted 1 (99 / 50) 30 := by
      rw [ellipticBlowupAngleTimePrinted_apply]
      exact div_nonneg (sub_nonneg.2 (Real.arctan_lt_pi_div_two _).le) (by norm_num)
    have hTprt_le : ellipticBlowupAngleTimePrinted 1 (99 / 50) 30 ≤ 1 / 4 := by
      rw [ellipticBlowupAngleTimePrinted_apply, div_le_iff₀ (by norm_num)]
      linarith [hdiff_le]
    dsimp [ν]
    refine ⟨(hT_bd _ hTrep_pos hTrep_le).1, (hT_bd _ hTprt_pos hTprt_le).1,
      (hT_bd _ hTrep_pos hTrep_le).2⟩

end Papers.arxiv_2103_11685

end

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Stable Gabor
   phase retrieval in Gaussian shift-invariant spaces via biorthogonality", arXiv:2109.02494v4,
   https://arxiv.org/abs/2109.02494, DOI: https://doi.org/10.1007/s00365-023-09629-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02494.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2109_02494.ThetaReciprocal

/-!
# Explicit Exponential Decay of the Dual Tensor Generator and Stability Constant Bounds

Fourier expansion, inverse Fourier transform, exponential decay, `W(L^\infty, \ell^1)`
membership for `tensorDualLambda` and `dualLambda`, Appendix C (`lma:expl_decay`), and Section 3.2
stability constant bounds (`arXiv:2109.02494v4`).

## Main declarations
`dualLambda_eq_tensorDualLambda`, `continuous_tensorDualLambda`, `continuous_dualLambda`,
`integrable_tensorDualLambda`, `integrable_dualLambda`, `hasSum_tensorDualLambda`,
`fourierInv_tensorDualLambda_eq`, `fourierInv_dualLambda_eq`,
`continuous_fourierInv_tensorDualLambda`, `exists_exp_decay_fourierInv_tensorDualLambda`,
`exists_exp_decay_fourierInv_dualLambda`, `memWienerShiftSpace_fourierInv_tensorDualLambda`,
`bddAbove_stabilityConst`, `stabilityConst_nonneg`, `thetaReciprocalXi_ge_one_fifth`,
`norm_fourierInv_tensorDualLambda_le_of_bounds`, `norm_dualTensorGaussian_le_of_bounds`,
`stabilityConst_le_of_bounds`.

## Source correspondence
Section 2.2 (`subsection:gaussian_generators`), Section 3.2 (`decay_dual_generator`,
`lma:expl_decay`), and Section 5.3 (`appendix:C`, `\label{eq:205_bound}`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2109_02494

open MeasureTheory Complex Filter Set
open scoped Real FourierTransform

private lemma exp_neg_div_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.exp (-a / b) < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hb)

private lemma summable_rpow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℤ ↦ r ^ (n.natAbs : ℝ) := by
  have hN := summable_geometric_of_lt_one hr0 hr1
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa [Int.natAbs_natCast, Real.rpow_natCast] using hN,
    by simpa [Int.natAbs_neg, Real.rpow_natCast] using hN⟩

private lemma tsum_int_split_at (g : ℤ → ℝ) (k0 : ℤ) (hg : Summable g) :
    ∑' n : ℤ, g n = (∑' m : ℕ, g (k0 + 1 + m)) + ∑' m : ℕ, g (k0 - m) := by
  have hs := (Equiv.addLeft (k0 + 1)).summable_iff.mpr hg
  have heq : (∑' n : ℤ, g n) = ∑' k : ℤ, g (k0 + 1 + k) :=
    ((Equiv.addLeft (k0 + 1)).tsum_eq g).symm
  rw [heq, tsum_of_nat_of_neg_add_one (f := fun k : ℤ ↦ g (k0 + 1 + k))
    (hs.comp_injective Nat.cast_injective) (hs.comp_injective fun _ _ h ↦ by omega)]
  congr 1; exact tsum_congr fun m ↦ by congr 1; omega

private lemma sum_exp_neg_sq_le_two :
    Summable (fun m : ℕ ↦ Real.exp (-(m : ℝ) ^ 2)) ∧ (∑' m : ℕ, Real.exp (-(m : ℝ) ^ 2)) ≤ 2 := by
  have hexp1 : Real.exp (-1 : ℝ) < 1 := Real.exp_neg_one_lt_half.trans (by norm_num)
  have hgeom := summable_geometric_of_lt_one (Real.exp_pos (-1 : ℝ)).le hexp1
  have hle (m : ℕ) : Real.exp (-(m : ℝ) ^ 2) ≤ (Real.exp (-1 : ℝ)) ^ m := by
    have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero m
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith)
  have hsum := hgeom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hle
  exact ⟨hsum, ((hsum.tsum_le_tsum hle hgeom).trans_eq
    (tsum_geometric_of_lt_one (Real.exp_pos _).le hexp1)).trans
    ((inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 1 / 2)
      (by linarith [Real.exp_neg_one_lt_half])).trans_eq (by norm_num))⟩

private lemma exp_neg_half_le_two_thirds : Real.exp (-1 / 2) ≤ 2 / 3 := by
  have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_gt_d9,
      show Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 by rw [← Real.exp_nat_mul]; norm_num]
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
  exact (inv_anti₀ (by norm_num) hexp_half).trans_eq (by norm_num)

/-! ### 1. Integrability, Fourier Expansion, and Inverse Fourier Transform -/

/-- `dualLambda σ β` equals the rescaled tensor symbol `tensorDualLambda (√2 * σ) (2 * β)`. -/
theorem dualLambda_eq_tensorDualLambda (σ β t : ℝ) :
    dualLambda σ β t = tensorDualLambda (Real.sqrt 2 * σ) (2 * β) t := by
  rw [dualLambda_def, tensorDualLambda_def,
    show (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 by rw [mul_pow, Real.sq_sqrt zero_le_two],
    show -(2 * β) ^ 2 / (8 * (2 * σ ^ 2)) = -β ^ 2 / (4 * σ ^ 2) by ring,
    show 2 * β / 2 * Real.pi * t = Real.pi * β * t by ring,
    show Real.pi ^ 2 * (2 * σ ^ 2) * t ^ 2 = 2 * Real.pi ^ 2 * σ ^ 2 * t ^ 2 by ring]

private lemma norm_inv_jacobiTheta3_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    ‖(jacobiTheta3 (x : ℂ) c)⁻¹‖ ≤ (jacobiTheta3 ((Real.pi / 2 : ℝ) : ℂ) c).re⁻¹ := by
  rw [norm_inv, show jacobiTheta3 (x : ℂ) c = ((jacobiTheta3 (x : ℂ) c).re : ℂ) from
      Complex.ext rfl (jacobiTheta3_real_im hc0 hc1 x),
    Complex.norm_real, Real.norm_of_nonneg (jacobiTheta3_real_re_pos hc0 hc1 x).le]
  exact inv_anti₀ (jacobiTheta3_real_re_pos hc0 hc1 (Real.pi / 2))
    (jacobiTheta3_real_min_max hc0 hc1 x).1

/-- Continuity of `tensorDualLambda σ β` on `ℝ` for `σ > 0` and `β > 0`. -/
theorem continuous_tensorDualLambda {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    Continuous (tensorDualLambda σ β) := by
  set c : ℝ := Real.exp (-β ^ 2 / (8 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := exp_neg_div_lt_one (sq_pos_of_pos hβ) (by positivity)
  rw [show tensorDualLambda σ β = fun t : ℝ ↦ Complex.exp (-(Real.pi ^ 2 * σ ^ 2 * t ^ 2 : ℝ)) /
      jacobiTheta3 ((β / 2 * Real.pi * t : ℝ) : ℂ) c from funext (tensorDualLambda_def σ β)]
  exact (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-(Real.pi ^ 2 * σ ^ 2 * t ^ 2 : ℝ))).div
    ((continuous_jacobiTheta3_real hc0 hc1).comp (continuous_const.mul continuous_id))
    fun t ↦ jacobiTheta3_real_ne_zero hc0 hc1 (β / 2 * Real.pi * t)

/-- Continuity of `dualLambda σ β` on `ℝ` for `σ > 0` and `β > 0`. -/
theorem continuous_dualLambda {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    Continuous (dualLambda σ β) := by
  simpa only [funext (dualLambda_eq_tensorDualLambda σ β)] using continuous_tensorDualLambda
    (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ) (mul_pos zero_lt_two hβ)

/-- Lebesgue integrability of `tensorDualLambda σ β` on `ℝ` for `σ > 0` and `β > 0`. -/
theorem integrable_tensorDualLambda {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    Integrable (tensorDualLambda σ β) volume := by
  set c : ℝ := Real.exp (-β ^ 2 / (8 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := exp_neg_div_lt_one (sq_pos_of_pos hβ) (by positivity)
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi ^ 2 * σ ^ 2)).const_mul
    (jacobiTheta3 ((Real.pi / 2 : ℝ) : ℂ) c).re⁻¹).mono'
    (continuous_tensorDualLambda hσ hβ).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [tensorDualLambda_def, div_eq_mul_inv, norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, neg_mul]
  exact mul_le_mul_of_nonneg_right (norm_inv_jacobiTheta3_le hc0 hc1 _) (Real.exp_pos _).le

/-- Lebesgue integrability of `dualLambda σ β` on `ℝ` for `σ > 0` and `β > 0`. -/
theorem integrable_dualLambda {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    Integrable (dualLambda σ β) volume := by
  simpa only [funext (dualLambda_eq_tensorDualLambda σ β)] using integrable_tensorDualLambda
    (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ) (mul_pos zero_lt_two hβ)

/-- Pointwise Fourier series expansion of `tensorDualLambda σ β` via reciprocal theta. -/
theorem hasSum_tensorDualLambda {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (t : ℝ) :
    HasSum (fun n : ℤ ↦
        ((thetaReciprocalCoeff (Real.exp (-β ^ 2 / (8 * σ ^ 2))) n : ℝ) : ℂ) *
          (Complex.exp (-(Real.pi ^ 2 * σ ^ 2 * t ^ 2 : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((β / 2 * n : ℝ) : ℂ) * (t : ℂ))))
      (tensorDualLambda σ β t) := by
  set c : ℝ := Real.exp (-β ^ 2 / (8 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := exp_neg_div_lt_one (sq_pos_of_pos hβ) (by positivity)
  have hbase := (hasSum_thetaReciprocalCoeff_mul_exp_pi hc0 hc1 (β / 2) t).mul_left
    (Complex.exp (-(Real.pi ^ 2 * σ ^ 2 * t ^ 2 : ℝ)))
  rw [show Real.pi * (β / 2) * t = β / 2 * Real.pi * t by ring] at hbase
  rw [tensorDualLambda_def, div_eq_mul_inv]
  exact hbase.congr_fun fun n ↦ by
    dsimp only [c]; rw [mul_left_comm (Complex.exp _)]
    congr 3; push_cast; simp only [div_eq_mul_inv]; ring

private lemma fourierInv_gaussian_shift {σ : ℝ} (hσ : 0 < σ) (a t : ℝ) :
    𝓕⁻ (fun s : ℝ ↦ Complex.exp (-(Real.pi ^ 2 * σ ^ 2 * s ^ 2 : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (s : ℂ))) t =
      ((σ * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp (-((t + a) ^ 2 / σ ^ 2) : ℝ) := by
  have hb : (0 : ℝ) < ((Real.pi * σ ^ 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hfun : (fun s : ℝ ↦ Complex.exp (-(Real.pi ^ 2 * σ ^ 2 * s ^ 2 : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (s : ℂ))) = fun s : ℝ ↦
      Complex.exp (-Real.pi * ((Real.pi * σ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 +
        2 * Real.pi * (Complex.I * (a : ℂ)) * (s : ℂ)) :=
    funext fun s ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcpow : ((Real.pi * σ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((σ * Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow
      (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ.le,
      mul_comm]
  rw [Real.fourierInv_eq_fourier_neg, hfun,
    congrFun (fourier_gaussian_pi' hb (Complex.I * a)) (-t), one_div, hcpow]
  congr 2; rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  push_cast; field_simp [Real.pi_ne_zero, hσ.ne']; ring

/-- Inverse Fourier transform of `tensorDualLambda σ β`. -/
theorem fourierInv_tensorDualLambda_eq {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (t : ℝ) :
    𝓕⁻ (tensorDualLambda σ β) t = ((σ * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
      ∑' n : ℤ, ((thetaReciprocalCoeff (Real.exp (-β ^ 2 / (8 * σ ^ 2))) n : ℝ) : ℂ) *
        Complex.exp (-(t + β / 2 * n) ^ 2 / σ ^ 2 : ℝ) := by
  set c : ℝ := Real.exp (-β ^ 2 / (8 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := exp_neg_div_lt_one (sq_pos_of_pos hβ) (by positivity)
  let F : ℤ → ℝ → ℂ := fun n s ↦ Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (t : ℂ)) *
    (((thetaReciprocalCoeff c n : ℝ) : ℂ) * (Complex.exp (-(Real.pi ^ 2 * σ ^ 2 * s ^ 2 : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((β / 2 * n : ℝ) : ℂ) * (s : ℂ))))
  have hnorm_cexp (u v : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (v : ℂ))‖ = 1 :=
    (congrArg (norm ∘ Complex.exp) (by push_cast; ring : 2 * (Real.pi : ℂ) * Complex.I *
      (u : ℂ) * (v : ℂ) = ((2 * Real.pi * u * v : ℝ) : ℂ) * Complex.I)).trans
      (Complex.norm_exp_ofReal_mul_I _)
  have hnorm_F (n : ℤ) (s : ℝ) :
      ‖F n s‖ = ‖thetaReciprocalCoeff c n‖ * Real.exp (-(Real.pi ^ 2 * σ ^ 2) * s ^ 2) := by
    dsimp only [F]; rw [norm_mul, hnorm_cexp s t, one_mul, norm_mul, norm_mul,
      hnorm_cexp (β / 2 * n) s, mul_one, Complex.norm_real, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    congr 2; ring
  have hF_int (n : ℤ) : Integrable (F n) volume :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi ^ 2 * σ ^ 2)).const_mul
      ‖thetaReciprocalCoeff c n‖).mono' (by fun_prop : Continuous (F n)).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ (hnorm_F n s).le)
  have hF_sum : Summable fun n : ℤ ↦ ∫ s : ℝ, ‖F n s‖ := by
    simp_rw [hnorm_F, integral_const_mul, integral_gaussian]
    exact (summable_norm_thetaReciprocalCoeff hc0 hc1).mul_right _
  have hlhs : (∫ s : ℝ, ∑' n : ℤ, F n s) = 𝓕⁻ (tensorDualLambda σ β) t := by
    rw [Real.fourierInv_eq']; refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only [F]; rw [tsum_mul_left, (hasSum_tensorDualLambda hσ hβ s).tsum_eq]
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]; congr 2; push_cast; ring
  rw [← hlhs, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum,
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have heq_int : (∫ s : ℝ, F n s) = ((thetaReciprocalCoeff c n : ℝ) : ℂ) *
      𝓕⁻ (fun s : ℝ ↦ Complex.exp (-(Real.pi ^ 2 * σ ^ 2 * s ^ 2 : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((β / 2 * n : ℝ) : ℂ) * (s : ℂ))) t := by
    rw [Real.fourierInv_eq', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_); dsimp only [F]
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [show ((2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (s : ℂ) * (t : ℂ) by push_cast; ring]; ring
  rw [heq_int, fourierInv_gaussian_shift hσ (β / 2 * n) t, mul_left_comm]; congr 2; rw [neg_div]

/-- Inverse Fourier transform of `dualLambda σ β`. -/
theorem fourierInv_dualLambda_eq {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (t : ℝ) :
    𝓕⁻ (dualLambda σ β) t = ((Real.sqrt 2 * σ * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
      ∑' n : ℤ, ((thetaReciprocalCoeff (Real.exp (-β ^ 2 / (4 * σ ^ 2))) n : ℝ) : ℂ) *
        Complex.exp (-(t + β * n) ^ 2 / (2 * σ ^ 2) : ℝ) := by
  rw [show dualLambda σ β = tensorDualLambda (Real.sqrt 2 * σ) (2 * β) from
      funext (dualLambda_eq_tensorDualLambda σ β),
    fourierInv_tensorDualLambda_eq (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ)
      (mul_pos zero_lt_two hβ) t]
  have hsq : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  congr 1; refine tsum_congr fun n ↦ ?_
  rw [hsq, show -(2 * β) ^ 2 / (8 * (2 * σ ^ 2)) = -β ^ 2 / (4 * σ ^ 2) by ring,
    show 2 * β / 2 * (n : ℝ) = β * (n : ℝ) by ring]

/-- Continuity of `𝓕⁻ (tensorDualLambda σ β)` on `ℝ` for `σ > 0` and `β > 0`. -/
theorem continuous_fourierInv_tensorDualLambda {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    Continuous (𝓕⁻ (tensorDualLambda σ β)) := by
  have h1 := memLp_one_iff_integrable.mpr (integrable_tensorDualLambda hσ hβ)
  simpa only [Real.Lp.fourierTransformInv_toLp h1] using
    (Real.Lp.fourierTransformInv h1.toLp).continuous

/-! ### 2. General Exponential Decay and Wiener Shift Space Membership -/

private lemma exp_neg_div_natAbs_split (β σ : ℝ) (n : ℤ) :
    (Real.exp (-β ^ 2 / (8 * σ ^ 2))) ^ (n.natAbs : ℝ) =
      ((Real.exp (-β ^ 2 / (8 * σ ^ 2))) ^ (1 / 2 : ℝ)) ^ n.natAbs *
        Real.exp (-(β ^ 2 / (16 * σ ^ 2)) * |(n : ℝ)|) := by
  have hn : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [← Real.rpow_natCast ((Real.exp _) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, hn]; congr 1; ring

private lemma norm_fourierInv_tensorDualLambda_le_tsum {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {C : ℝ}
    (hC : 2 / |thetaReciprocalXi (Real.exp (-β ^ 2 / (8 * σ ^ 2)))| *
        ∑' m : ℕ, (Real.exp (-β ^ 2 / (8 * σ ^ 2))) ^ (((m : ℝ) + 1 / 2) ^ 2) ≤ C)
    (t : ℝ) :
    ‖𝓕⁻ (tensorDualLambda σ β) t‖ ≤ (σ * Real.sqrt Real.pi)⁻¹ * C *
      ∑' n : ℤ, (Real.exp (-β ^ 2 / (8 * σ ^ 2))) ^ (n.natAbs : ℝ) *
        Real.exp (-(t + β / 2 * n) ^ 2 / σ ^ 2) := by
  set c : ℝ := Real.exp (-β ^ 2 / (8 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := exp_neg_div_lt_one (sq_pos_of_pos hβ) (by positivity)
  have hmaj : Summable fun n : ℤ ↦ c ^ (n.natAbs : ℝ) * Real.exp (-(t + β / 2 * n) ^ 2 / σ ^ 2) :=
    (summable_rpow_natAbs hc0.le hc1).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_of_le_one_right (Real.rpow_nonneg hc0.le _)
        (Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity)))
  have hterm (n : ℤ) :
      ‖((thetaReciprocalCoeff c n : ℝ) : ℂ) * Complex.exp (-(t + β / 2 * n) ^ 2 / σ ^ 2 : ℝ)‖ ≤
        C * (c ^ (n.natAbs : ℝ) * Real.exp (-(t + β / 2 * n) ^ 2 / σ ^ 2)) := by
    rw [norm_mul, Complex.norm_real, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    have h1 := (thetaReciprocalCoeff_bound hc0 hc1 n).trans_eq (by ring : _ =
      (2 / |thetaReciprocalXi c| * ∑' m : ℕ, c ^ (((m : ℝ) + 1 / 2) ^ 2)) * c ^ (n.natAbs : ℝ))
    exact (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right hC
      (Real.rpow_nonneg hc0.le _))) (Real.exp_pos _).le).trans_eq (by ring)
  have hsum_lhs := (hmaj.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hnorm := (norm_tsum_le_tsum_norm hsum_lhs).trans
    ((hsum_lhs.tsum_le_tsum hterm (hmaj.mul_left C)).trans_eq tsum_mul_left)
  rw [fourierInv_tensorDualLambda_eq hσ hβ t, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (mul_pos hσ (Real.sqrt_pos.mpr Real.pi_pos)).le]
  exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (by ring)

/-- Qualitative exponential decay of `𝓕⁻ (tensorDualLambda σ β)` for all `σ > 0` and `β > 0`. -/
theorem exists_exp_decay_fourierInv_tensorDualLambda {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    ∃ K > 0, ∃ ν > 0, ∀ t : ℝ, ‖𝓕⁻ (tensorDualLambda σ β) t‖ ≤ K * Real.exp (-ν * |t|) := by
  set c : ℝ := Real.exp (-β ^ 2 / (8 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := exp_neg_div_lt_one (sq_pos_of_pos hβ) (by positivity)
  set r : ℝ := c ^ (1 / 2 : ℝ)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hc0 (1 / 2)
  have hr1 : r < 1 := Real.rpow_lt_one hc0.le hc1 (by norm_num)
  have hr_sum : Summable fun n : ℤ ↦ r ^ n.natAbs := by
    simpa only [Real.rpow_natCast] using summable_rpow_natAbs hr0.le hr1
  set M : ℝ := (2 / |thetaReciprocalXi c|) * ∑' m : ℕ, c ^ (((m : ℝ) + 1 / 2) ^ 2)
  set ν : ℝ := min (1 / σ ^ 2) (β / (8 * σ ^ 2))
  have hν : 0 < ν := lt_min (by positivity) (by positivity)
  set S : ℝ := ∑' n : ℤ, r ^ n.natAbs
  set K : ℝ := (σ * Real.sqrt Real.pi)⁻¹ * M * Real.exp (1 / (4 * σ ^ 2)) * S + 1
  refine ⟨K, by positivity, ν, hν, fun t ↦ ?_⟩
  have hterm (n : ℤ) : c ^ (n.natAbs : ℝ) * Real.exp (-(t + β / 2 * n) ^ 2 / σ ^ 2) ≤
      Real.exp (1 / (4 * σ ^ 2)) * Real.exp (-ν * |t|) * r ^ n.natAbs := by
    have hdiv := div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg (|t + β / 2 * n| - 1 / 2), sq_abs (t + β / 2 * n)] :
        |t + β / 2 * n| ≤ (t + β / 2 * n) ^ 2 + 1 / 4) (sq_pos_of_pos hσ).le
    have htri : |t| ≤ |t + β / 2 * n| + β / 2 * |(n : ℝ)| := by
      simpa [add_neg_cancel_right, abs_neg, abs_mul, abs_of_pos (half_pos hβ)] using
        abs_add_le (t + β / 2 * n) (-(β / 2 * (n : ℝ)))
    have hexp_bd : Real.exp (-(β ^ 2 / (16 * σ ^ 2)) * |(n : ℝ)|) *
          Real.exp (-(t + β / 2 * n) ^ 2 / σ ^ 2) ≤
        Real.exp (1 / (4 * σ ^ 2)) * Real.exp (-ν * |t|) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have ha : ν * |t + β / 2 * n| ≤ (1 / σ ^ 2) * |t + β / 2 * n| :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      have hb' : ν * (β / 2 * |(n : ℝ)|) ≤ (β ^ 2 / (16 * σ ^ 2)) * |(n : ℝ)| :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by ring)
      have hdiv' : |t + β / 2 * n| / σ ^ 2 ≤ (t + β / 2 * n) ^ 2 / σ ^ 2 + 1 / (4 * σ ^ 2) := by
        simpa only [add_div, show (1 / 4 : ℝ) / σ ^ 2 = 1 / (4 * σ ^ 2) by ring] using hdiv
      rw [neg_div]; linarith [hdiv',
        (mul_le_mul_of_nonneg_left htri hν.le).trans_eq (mul_add _ _ _), ha, hb',
        show (1 / σ ^ 2) * |t + β / 2 * n| = |t + β / 2 * n| / σ ^ 2 by ring]
    rw [exp_neg_div_natAbs_split β σ n, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hexp_bd (pow_nonneg hr0.le _)).trans_eq (by ring)
  have htsum_bd := ((hr_sum.mul_left _).of_nonneg_of_le (fun _ ↦ by positivity) hterm).tsum_le_tsum
    hterm (hr_sum.mul_left _) |>.trans_eq (tsum_mul_left : (∑' n : ℤ, _ * r ^ n.natAbs) = _ * S)
  refine ((norm_fourierInv_tensorDualLambda_le_tsum hσ hβ le_rfl t).trans
    (mul_le_mul_of_nonneg_left htsum_bd (by positivity))).trans ?_
  have hK_le : (σ * Real.sqrt Real.pi)⁻¹ * M * Real.exp (1 / (4 * σ ^ 2)) * S ≤ K := by
    dsimp only [K]; linarith
  exact (mul_le_mul_of_nonneg_right hK_le (Real.exp_pos _).le).trans_eq' (by ring)

/-- Qualitative exponential decay of `𝓕⁻ (dualLambda σ β)` for all `σ > 0` and `β > 0`. -/
theorem exists_exp_decay_fourierInv_dualLambda {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    ∃ K > 0, ∃ ν > 0, ∀ t : ℝ, ‖𝓕⁻ (dualLambda σ β) t‖ ≤ K * Real.exp (-ν * |t|) := by
  simpa only [funext (dualLambda_eq_tensorDualLambda σ β)] using
    exists_exp_decay_fourierInv_tensorDualLambda
      (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ) (mul_pos zero_lt_two hβ)

/-- `𝓕⁻ (tensorDualLambda σ β)` lies in `W(L^\infty, \ell^1)` for all `σ, β > 0`. -/
theorem memWienerShiftSpace_fourierInv_tensorDualLambda {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    Gabor.MemWienerShiftSpace (𝓕⁻ (tensorDualLambda σ β)) := by
  obtain ⟨K, hK, ν, hν, hbound⟩ := exists_exp_decay_fourierInv_tensorDualLambda hσ hβ
  exact Gabor.memWienerShiftSpace_of_exp_decay
    (continuous_fourierInv_tensorDualLambda hσ hβ).aestronglyMeasurable hν hK.le hbound

/-- The lattice-shift sums defining `stabilityConst σ β` are uniformly bounded above. -/
theorem bddAbove_stabilityConst {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    BddAbove (Set.range fun p : ℝ ↦
      ∑' n : ℤ, ‖Gabor.translateFun (β / 2 * n) (𝓕⁻ (tensorDualLambda σ β)) p‖) := by
  obtain ⟨C, _, hC⟩ :=
    (memWienerShiftSpace_fourierInv_tensorDualLambda hσ hβ).summable_shift_scaled (half_pos hβ)
  refine ⟨C, ?_⟩; rintro _ ⟨p, rfl⟩
  have heq := (Equiv.neg ℤ).tsum_eq
    (fun k : ℤ ↦ ‖𝓕⁻ (tensorDualLambda σ β) (p + β / 2 * (k : ℝ))‖)
  simp only [Equiv.neg_apply, Int.cast_neg, mul_neg, ← sub_eq_add_neg] at heq
  simp only [Gabor.translateFun_apply, heq]; exact (hC p).2

/-- Nonnegativity of `stabilityConst σ β`. -/
theorem stabilityConst_nonneg (σ β : ℝ) : 0 ≤ stabilityConst σ β := by
  rw [stabilityConst_def]; exact Real.iSup_nonneg fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _

/-! ### 3. Quantitative Appendix C Bounds (`lma:expl_decay`) -/

private lemma summable_odd_sq_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun k : ℕ ↦ (2 * (k : ℝ) + 1) * q ^ ((2 * k + 1) ^ 2) :=
  (((hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_of_nonneg hq0.le])).summable.mul_left (2 : ℝ)).add
    (summable_geometric_of_lt_one hq0.le hq1)).congr (fun k ↦ by ring)
    |>.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)) (by positivity)

private lemma thetaReciprocalXi_eq_two_mul_tsum_nat_local {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    thetaReciprocalXi c = 2 * ∑' k : ℕ, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) *
      (c ^ (1 / 4 : ℝ)) ^ ((2 * k + 1) ^ 2) := by
  set q : ℝ := c ^ (1 / 4 : ℝ)
  have hq0 : 0 < q := Real.rpow_pos_of_pos hc0 (1 / 4)
  have hq1 : q < 1 := Real.rpow_lt_one hc0.le hc1 (by norm_num)
  set g : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) * q ^ ((2 * k + 1) ^ 2)
  have hg : Summable g := (summable_odd_sq_mul hq0 hq1).of_norm_bounded fun k ↦ by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (pow_nonneg hq0.le _)]
  have hpow (k : ℕ) : c ^ (((k : ℝ) + 1 / 2) ^ 2) = q ^ ((2 * k + 1) ^ 2) := by
    rw [← Real.rpow_natCast q, show q = c ^ (1 / 4 : ℝ) from rfl, ← Real.rpow_mul hc0.le]
    congr 1; push_cast; ring
  have hnat (k : ℕ) : ((k : ℤ).negOnePow : ℝ) * (2 * ((k : ℤ) : ℝ) + 1) *
      c ^ ((((k : ℤ) : ℝ) + 1 / 2) ^ 2) = g k := by
    rw [Int.coe_negOnePow, Int.natAbs_natCast, Int.cast_natCast, hpow]
  have hneg (k : ℕ) : ((-(k + 1 : ℤ)).negOnePow : ℝ) * (2 * ((-(k + 1 : ℤ) : ℤ) : ℝ) + 1) *
      c ^ ((((-(k + 1 : ℤ) : ℤ) : ℝ) + 1 / 2) ^ 2) = g k := by
    rw [Int.coe_negOnePow, Int.natAbs_neg, show (k + 1 : ℤ).natAbs = k + 1 by omega,
      show (((-(k + 1 : ℤ) : ℤ) : ℝ) + 1 / 2) ^ 2 = ((k : ℝ) + 1 / 2) ^ 2 by push_cast; ring,
      hpow]; dsimp only [g]; push_cast; rw [pow_succ]; ring
  rw [thetaReciprocalXi_def, tsum_of_nat_of_neg_add_one (hg.congr fun k ↦ (hnat k).symm)
    (hg.congr fun k ↦ (hneg k).symm), tsum_congr hnat, tsum_congr hneg, two_mul]

private lemma poly_step_one_fifth {q u v : ℝ} (huq : u ≤ q) (hqv : q ≤ v)
    (hu0 : 0 ≤ u := by norm_num)
    (huv : (1 / 5 : ℝ) ≤ 2 * (u + 5 * u ^ 25 - (3 * v ^ 9 + 7 * v ^ 49)) := by norm_num1) :
    (1 / 5 : ℝ) ≤ 2 * (q - 3 * q ^ 9 + 5 * q ^ 25 - 7 * q ^ 49) :=
  by linarith [pow_le_pow_left₀ hu0 huq 25, pow_le_pow_left₀ (hu0.trans huq) hqv 9,
    pow_le_pow_left₀ (hu0.trans huq) hqv 49]

/-- Uniform lower bound `thetaReciprocalXi c ≥ 1 / 5` on `[exp(-2), exp(-1/2)]`. -/
theorem thetaReciprocalXi_ge_one_fifth {c : ℝ} (hc_lo : Real.exp (-2) ≤ c)
    (hc_hi : c ≤ Real.exp (-1 / 2)) : (1 / 5 : ℝ) ≤ thetaReciprocalXi c := by
  have hc0 : 0 < c := (Real.exp_pos (-2)).trans_le hc_lo
  have hc1 : c < 1 := hc_hi.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  set q : ℝ := c ^ (1 / 4 : ℝ)
  have hq0 : 0 < q := Real.rpow_pos_of_pos hc0 (1 / 4)
  have hq1 : q < 1 := Real.rpow_lt_one hc0.le hc1 (by norm_num)
  have hq_exp_lo : Real.exp (-1 / 2) ≤ q :=
    (by rw [← Real.exp_mul]; congr 1; norm_num : Real.exp (-1 / 2) = Real.exp (-2) ^ (1 / 4 : ℝ))
      |>.trans_le (Real.rpow_le_rpow (Real.exp_pos _).le hc_lo (by norm_num))
  have hq_exp_hi : q ≤ Real.exp (-1 / 8) := (Real.rpow_le_rpow hc0.le hc_hi (by norm_num)).trans_eq
    (by rw [← Real.exp_mul]; congr 1; norm_num)
  have hq_lo : (3 / 5 : ℝ) ≤ q := by
    have hexp_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hexp : Real.exp (1 / 2) ≤ 5 / 3 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9, hexp_sq]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at hq_exp_lo
    exact ((inv_anti₀ (Real.exp_pos _) hexp).trans_eq' (by norm_num)).trans hq_exp_lo
  have hq_hi : q ≤ 53 / 60 := by
    have hexp_8 : (60 / 53 : ℝ) ≤ Real.exp (1 / 8) := le_of_pow_le_pow_left₀ (n := 8)
      (by norm_num) (Real.exp_pos _).le <| by
        rw [← Real.exp_nat_mul, show (8 : ℕ) * (1 / 8 : ℝ) = 1 by norm_num]
        exact ((by norm_num : (60 / 53 : ℝ) ^ 8 < 2.7182818283).trans Real.exp_one_gt_d9).le
    rw [show (-1 / 8 : ℝ) = -(1 / 8) by ring, Real.exp_neg] at hq_exp_hi
    exact hq_exp_hi.trans ((inv_anti₀ (by norm_num) hexp_8).trans_eq (by norm_num))
  have hq8 : q ^ 8 ≤ 1 / 2 := (pow_le_pow_left₀ hq0.le hq_exp_hi 8).trans <| by
    rw [← Real.exp_nat_mul, show (8 : ℕ) * (-1 / 8 : ℝ) = -1 by norm_num]
    exact Real.exp_neg_one_lt_half.le
  let a : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) * q ^ ((2 * k + 1) ^ 2)
  have ha_anti : ∀ {k : ℕ}, 1 ≤ k → a (k + 1) ≤ a k := fun {k} hk ↦ by
    have hq8k : q ^ (8 * (k + 1)) ≤ 1 / 4 := by
      rw [pow_mul]; exact (pow_le_pow_left₀ (pow_nonneg hq0.le 8) hq8 (k + 1)).trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ k + 1)).trans_eq
          (by norm_num))
    have hlin : (2 * ((k + 1 : ℕ) : ℝ) + 1) * (1 / 4) ≤ 2 * (k : ℝ) + 1 := by
      have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast; linarith
    dsimp only [a]; rw [show q ^ ((2 * (k + 1) + 1) ^ 2) = q ^ (8 * (k + 1)) *
      q ^ ((2 * k + 1) ^ 2) by rw [← pow_add]; congr 1; ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hq8k (by positivity)).trans hlin) (pow_nonneg hq0.le _)
  have ha_sum := summable_odd_sq_mul hq0 hq1
  have htail_nn : 0 ≤ ∑' m : ℕ, (-1 : ℝ) ^ (m + 4) * a (m + 4) := by
    have hev : Summable fun m : ℕ ↦ a (2 * m + 4) := ha_sum.comp_injective fun _ _ h ↦ by omega
    have hodd : Summable fun m : ℕ ↦ a (2 * m + 1 + 4) :=
      ha_sum.comp_injective fun _ _ h ↦ by omega
    rw [show (fun m : ℕ ↦ (-1 : ℝ) ^ (m + 4) * a (m + 4)) = fun m ↦ (-1 : ℝ) ^ m * a (m + 4) from
      funext fun m ↦ by rw [pow_add, show (-1 : ℝ) ^ 4 = 1 by norm_num, mul_one],
      ← tsum_even_add_odd (by simpa [pow_mul] using hev)
        (by simpa [pow_add, pow_mul, mul_neg] using hodd.neg),
      show (∑' m : ℕ, (-1 : ℝ) ^ (2 * m) * a (2 * m + 4)) +
          ∑' m : ℕ, (-1 : ℝ) ^ (2 * m + 1) * a (2 * m + 1 + 4) =
        ∑' m : ℕ, (a (2 * m + 4) - a (2 * m + 1 + 4)) by
        rw [hev.tsum_sub hodd]; simp [pow_add, pow_mul, tsum_neg, sub_eq_add_neg]]
    exact tsum_nonneg fun m ↦ sub_nonneg.mpr (by
      simpa only [show 2 * m + 1 + 4 = (2 * m + 4) + 1 by omega] using ha_anti (by omega))
  have hsg_sum : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * a k := ha_sum.of_norm_bounded fun k ↦ by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hq0.le _))]
  have hxi_ge : 2 * (q - 3 * q ^ 9 + 5 * q ^ 25 - 7 * q ^ 49) ≤ thetaReciprocalXi c := by
    have h4 : (∑ k ∈ Finset.range 4, (-1 : ℝ) ^ k * a k) =
        q - 3 * q ^ 9 + 5 * q ^ 25 - 7 * q ^ 49 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, a]
      norm_num; ring
    rw [thetaReciprocalXi_eq_two_mul_tsum_nat_local hc0 hc1, tsum_congr (fun k : ℕ ↦ by
      dsimp only [a]; ring : ∀ k : ℕ, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) * q ^ ((2 * k + 1) ^ 2) =
        (-1 : ℝ) ^ k * a k), ← hsg_sum.sum_add_tsum_nat_add 4, h4]; linarith [htail_nn]
  have hpoly : (1 / 5 : ℝ) ≤ 2 * (q - 3 * q ^ 9 + 5 * q ^ 25 - 7 * q ^ 49) := by
    rcases le_or_gt q (819 / 1000) with h | h; · exact poly_step_one_fifth hq_lo h
    rcases le_or_gt q (857 / 1000) with h' | h'; · exact poly_step_one_fifth h.le h'
    rcases le_or_gt q (869 / 1000) with h | h; · exact poly_step_one_fifth h'.le h
    rcases le_or_gt q (7 / 8) with h' | h'; · exact poly_step_one_fifth h.le h'
    rcases le_or_gt q (879 / 1000) with h | h; · exact poly_step_one_fifth h'.le h
    rcases le_or_gt q (881 / 1000) with h' | h'; · exact poly_step_one_fifth h.le h'
    rcases le_or_gt q (441 / 500) with h | h; · exact poly_step_one_fifth h'.le h
    exact poly_step_one_fifth h.le hq_hi
  exact hpoly.trans hxi_ge

private lemma tsum_c_half_sq_le_three {c : ℝ} (hc0 : 0 < c) (hc_le : c ≤ 2 / 3) :
    (∑' m : ℕ, c ^ (((m : ℝ) + 1 / 2) ^ 2)) ≤ 3 := by
  have hc1 : c < 1 := hc_le.trans_lt (by norm_num)
  have hgeom := summable_geometric_of_lt_one hc0.le hc1
  have hle (m : ℕ) : c ^ (((m : ℝ) + 1 / 2) ^ 2) ≤ c ^ m := by
    rw [← Real.rpow_natCast c]; exact Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le (by nlinarith)
  exact ((hgeom.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg hc0.le _) hle).tsum_le_tsum hle
    hgeom |>.trans_eq (tsum_geometric_of_lt_one hc0.le hc1)).trans
    ((inv_anti₀ (by linarith) (by linarith : 1 - 2 / 3 ≤ 1 - c)).trans_eq (by norm_num))

private lemma tsum_c_mul_exp_sq_le {σ β : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hσ_hi : σ ≤ β / 2)
    (hβ_hi : β / 2 ≤ 1) (t : ℝ) :
    (∑' n : ℤ, (Real.exp (-β ^ 2 / (8 * σ ^ 2))) ^ (n.natAbs : ℝ) *
        Real.exp (-(t + β / 2 * n) ^ 2 / σ ^ 2)) ≤ 7 * Real.exp (-(1 / 4) * |t|) := by
  set c : ℝ := Real.exp (-β ^ 2 / (8 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := exp_neg_div_lt_one (sq_pos_of_pos hβ) (by positivity)
  set K : ℤ := ⌊|t| / β⌋
  have hK0 : 0 ≤ K := Int.floor_nonneg.mpr (div_nonneg (abs_nonneg t) hβ.le)
  have hc_hi : c ≤ Real.exp (-1 / 2) := Real.exp_le_exp.mpr (by
    rw [neg_div, show (-1 / 2 : ℝ) = -(1 / 2) by ring, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith)
  have hK_lt : |t| / 2 ≤ (K : ℝ) + 1 :=
    (div_le_div_of_nonneg_left (abs_nonneg t) hβ (by linarith)).trans
      (Int.lt_floor_add_one (|t| / β)).le
  have hterm_A (m : ℕ) : c ^ ((K + 1 + m).natAbs : ℝ) *
        Real.exp (-(|t| - β / 2 * ((K + 1 + m : ℤ) : ℝ)) ^ 2 / σ ^ 2) ≤
      Real.exp (-(1 / 4) * |t|) * c ^ m := by
    have hnatAbs : ((K + 1 + m).natAbs : ℝ) = (K : ℝ) + 1 + (m : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]; push_cast; ring
    have hle_c : c ^ ((K : ℝ) + 1) ≤ Real.exp (-(1 / 4) * |t|) :=
      (Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le hK_lt).trans <| by
        dsimp only [c]; rw [← Real.exp_mul]; refine Real.exp_le_exp.mpr ?_
        have : (1 / 4 : ℝ) ≤ β ^ 2 / (16 * σ ^ 2) := by rw [le_div_iff₀ (by positivity)]; nlinarith
        nlinarith [abs_nonneg t, show -β ^ 2 / (8 * σ ^ 2) * (|t| / 2) =
          -(β ^ 2 / (16 * σ ^ 2)) * |t| by ring]
    have hexp1 : Real.exp (-(|t| - β / 2 * ((K + 1 + m : ℤ) : ℝ)) ^ 2 / σ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    rw [hnatAbs, Real.rpow_add hc0, Real.rpow_natCast]
    exact (mul_le_of_le_one_right (by positivity) hexp1).trans
      (mul_le_mul_of_nonneg_right hle_c (pow_nonneg hc0.le _))
  have hgeom : Summable fun m : ℕ ↦ Real.exp (-(1 / 4) * |t|) * c ^ m :=
    (summable_geometric_of_lt_one hc0.le hc1).mul_left _
  have h1c : 1 - 2 / 3 ≤ 1 - c := by linarith [hc_hi.trans exp_neg_half_le_two_thirds]
  have hsum_A : (∑' m : ℕ, c ^ ((K + 1 + m).natAbs : ℝ) *
        Real.exp (-(|t| - β / 2 * ((K + 1 + m : ℤ) : ℝ)) ^ 2 / σ ^ 2)) ≤
      3 * Real.exp (-(1 / 4) * |t|) :=
    (((hgeom.of_nonneg_of_le (fun _ ↦ by positivity) hterm_A).tsum_le_tsum hterm_A
      hgeom).trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one hc0.le hc1])).trans <|
      (mul_le_mul_of_nonneg_left ((inv_anti₀ (by linarith) h1c).trans_eq (by norm_num))
        (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hdiff_lo : |t| / 2 ≤ |t| - β / 2 * (K : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (Int.floor_le (|t| / β)) (half_pos hβ).le
    rw [show β / 2 * (|t| / β) = |t| / 2 by field_simp [hβ.ne']] at hmul; linarith
  have hterm_B (m : ℕ) :
      c ^ ((K - m).natAbs : ℝ) * Real.exp (-(|t| - β / 2 * ((K - m : ℤ) : ℝ)) ^ 2 / σ ^ 2) ≤
        Real.exp (1 / 16) * Real.exp (-(1 / 4) * |t|) * Real.exp (-(m : ℝ) ^ 2) := by
    refine (mul_le_of_le_one_left (Real.exp_pos _).le
      (Real.rpow_le_one hc0.le hc1.le (Nat.cast_nonneg _))).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq_gap := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show |t| / 2 + β / 2 * (m : ℝ) ≤ |t| - β / 2 * ((K - m : ℤ) : ℝ) by push_cast; linarith) 2)
      (sq_pos_of_pos hσ).le
    have h_t_term : |t| ^ 2 / 4 ≤ |t| ^ 2 / (4 * σ ^ 2) := div_le_div_of_nonneg_left
      (sq_nonneg _) (by positivity) (by nlinarith [hσ.le, hσ_hi.trans hβ_hi])
    have h_m_term : (m : ℝ) ^ 2 ≤ (β / 2 * (m : ℝ)) ^ 2 / σ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hσ)]
      nlinarith [mul_le_mul_of_nonneg_right hσ_hi (Nat.cast_nonneg m),
        mul_nonneg hσ.le (Nat.cast_nonneg m)]
    rw [neg_div]; nlinarith [sq_nonneg (|t| / 2 - 1 / 4), hsq_gap, h_t_term, h_m_term,
      (by positivity : 0 ≤ 2 * (|t| / 2) * (β / 2 * (m : ℝ)) / σ ^ 2),
      show (|t| / 2 + β / 2 * (m : ℝ)) ^ 2 / σ ^ 2 = |t| ^ 2 / (4 * σ ^ 2) +
        2 * (|t| / 2) * (β / 2 * (m : ℝ)) / σ ^ 2 + (β / 2 * (m : ℝ)) ^ 2 / σ ^ 2 by ring]
  have hsum_B : (∑' m : ℕ, c ^ ((K - m).natAbs : ℝ) *
        Real.exp (-(|t| - β / 2 * ((K - m : ℤ) : ℝ)) ^ 2 / σ ^ 2)) ≤
      4 * Real.exp (-(1 / 4) * |t|) := by
    have h_m_sum := sum_exp_neg_sq_le_two.1.mul_left
      (Real.exp (1 / 16) * Real.exp (-(1 / 4) * |t|))
    have hexp16_lt : Real.exp (1 / 16) < 2 := lt_of_pow_lt_pow_left₀ 16 (by norm_num) <| by
      rw [← Real.exp_nat_mul, show (16 : ℕ) * (1 / 16 : ℝ) = 1 by norm_num]
      exact Real.exp_one_lt_three.trans (by norm_num)
    have htsum := ((h_m_sum.of_nonneg_of_le (fun _ ↦ by positivity) hterm_B).tsum_le_tsum
      hterm_B h_m_sum).trans_eq tsum_mul_left |>.trans
      (mul_le_mul_of_nonneg_left sum_exp_neg_sq_le_two.2 (by positivity))
    nlinarith [htsum, hexp16_lt, Real.exp_pos (-(1 / 4) * |t|)]
  have heven : (∑' n : ℤ, c ^ (n.natAbs : ℝ) * Real.exp (-(t + β / 2 * n) ^ 2 / σ ^ 2)) =
      ∑' n : ℤ, c ^ (n.natAbs : ℝ) * Real.exp (-(|t| - β / 2 * n) ^ 2 / σ ^ 2) := by
    rcases le_or_gt 0 t with ht | ht
    · rw [← (Equiv.neg ℤ).tsum_eq]; refine tsum_congr fun n ↦ ?_
      rw [Equiv.neg_apply, Int.natAbs_neg, Int.cast_neg, abs_of_nonneg ht]; congr 2; ring
    · refine tsum_congr fun n ↦ ?_; rw [abs_of_neg ht]; congr 2; ring
  have hg : Summable fun n : ℤ ↦ c ^ (n.natAbs : ℝ) * Real.exp (-(|t| - β / 2 * n) ^ 2 / σ ^ 2) :=
    (summable_rpow_natAbs hc0.le hc1).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_of_le_one_right (Real.rpow_nonneg hc0.le _)
        (Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity)))
  rw [heven, tsum_int_split_at _ K hg]; linarith [hsum_A, hsum_B]

/-- Explicit pointwise exponential decay bound: if `0 < β`, `β / 4 ≤ σ`, `σ ≤ β / 2`, and
`β / 2 ≤ 1`, then `‖𝓕⁻ (tensorDualLambda σ β) t‖ ≤ (205 / σ) * exp (-|t| / 4)`. -/
theorem norm_fourierInv_tensorDualLambda_le_of_bounds {σ β : ℝ} (hβ : 0 < β) (hσ_lo : β / 4 ≤ σ)
    (hσ_hi : σ ≤ β / 2) (hβ_hi : β / 2 ≤ 1) (t : ℝ) :
    ‖𝓕⁻ (tensorDualLambda σ β) t‖ ≤ (205 / σ) * Real.exp (-(1 / 4) * |t|) := by
  have hσ : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo
  set c : ℝ := Real.exp (-β ^ 2 / (8 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc_lo : Real.exp (-2) ≤ c := Real.exp_le_exp.mpr (by
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]; nlinarith)
  have hc_hi : c ≤ Real.exp (-1 / 2) := Real.exp_le_exp.mpr (by
    rw [neg_div, show (-1 / 2 : ℝ) = -(1 / 2) by ring, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith)
  have hxi_lo := thetaReciprocalXi_ge_one_fifth hc_lo hc_hi
  have hxi_inv : |thetaReciprocalXi c|⁻¹ ≤ 5 := by
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hxi_lo)]
    exact (inv_anti₀ (by norm_num) hxi_lo).trans_eq (by norm_num)
  have hC : 2 / |thetaReciprocalXi c| * ∑' m : ℕ, c ^ (((m : ℝ) + 1 / 2) ^ 2) ≤ 30 :=
    (mul_le_mul (show 2 / |thetaReciprocalXi c| ≤ 10 by rw [div_eq_mul_inv]; linarith)
      (tsum_c_half_sq_le_three hc0 (hc_hi.trans exp_neg_half_le_two_thirds))
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg hc0.le _) (by norm_num)).trans_eq (by norm_num)
  have hmain := (norm_fourierInv_tensorDualLambda_le_tsum hσ hβ hC t).trans
    (mul_le_mul_of_nonneg_left (tsum_c_mul_exp_sq_le hβ hσ hσ_hi hβ_hi t) (by positivity))
  have hconst_le : (210 : ℝ) / Real.sqrt Real.pi ≤ 205 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
    nlinarith [Real.pi_gt_three, Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi]
  refine hmain.trans ?_
  rw [show (σ * Real.sqrt Real.pi)⁻¹ * 30 * (7 * Real.exp (-(1 / 4) * |t|)) =
      ((210 / Real.sqrt Real.pi) / σ) * Real.exp (-(1 / 4) * |t|) by
      field_simp [hσ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; norm_num]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hconst_le hσ.le) (Real.exp_pos _).le

/-- Pointwise exponential bound on `dualTensorGaussian σ β ω t` under
`0 < β`, `β / 4 ≤ σ ≤ β / 2 ≤ 1`. -/
theorem norm_dualTensorGaussian_le_of_bounds {σ β : ℝ} (hβ : 0 < β) (hσ_lo : β / 4 ≤ σ)
    (hσ_hi : σ ≤ β / 2) (hβ_hi : β / 2 ≤ 1) (ω t : ℝ) :
    ‖dualTensorGaussian σ β ω t‖ ≤
      Real.sqrt 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * (205 / σ) *
        Real.exp (-(1 / 4) * |t - ω / 2|) := by
  rw [dualTensorGaussian_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (Real.exp_pos _).le),
    Gabor.translateFun_apply, mul_assoc (Real.sqrt 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)))]
  exact mul_le_mul_of_nonneg_left
    (norm_fourierInv_tensorDualLambda_le_of_bounds hβ hσ_lo hσ_hi hβ_hi (t - ω / 2))
    (by positivity)

private lemma tsum_exp_neg_abs_sub_le {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Summable (fun n : ℤ ↦ Real.exp (-a * |u - n|)) ∧
      (∑' n : ℤ, Real.exp (-a * |u - n|)) ≤ 2 + 2 / a := by
  have hr0 : 0 < Real.exp (-a) := Real.exp_pos _
  have hr1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hgeom_eq : (fun m : ℕ ↦ Real.exp (-a * (m : ℝ))) = fun m ↦ (Real.exp (-a)) ^ m :=
    funext fun m ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
  have hgeom_sum : Summable fun m : ℕ ↦ Real.exp (-a * (m : ℝ)) :=
    hgeom_eq ▸ summable_geometric_of_lt_one hr0.le hr1
  have hgeom_val : (∑' m : ℕ, Real.exp (-a * (m : ℝ))) ≤ 1 + 1 / a := by
    rw [hgeom_eq, tsum_geometric_of_lt_one hr0.le hr1, ← one_div,
      show 1 + 1 / a = (a + 1) / a by field_simp [ha.ne'], div_le_div_iff₀ (sub_pos.mpr hr1) ha]
    have hmul : (a + 1) * Real.exp (-a) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos a)]; exact Real.add_one_le_exp a
    linarith
  let k0 : ℤ := ⌊u⌋
  have hpos_le (m : ℕ) :
      Real.exp (-a * |u - ((k0 + 1 + m : ℤ) : ℝ)|) ≤ Real.exp (-a * (m : ℝ)) := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    refine Real.exp_le_exp.mpr <| mul_le_mul_of_nonpos_left (by
      rw [abs_of_neg (by push_cast; linarith [Int.lt_floor_add_one u])]
      push_cast; linarith [Int.lt_floor_add_one u]) (neg_nonpos.mpr ha.le)
  have hneg_le (m : ℕ) :
      Real.exp (-a * |u - ((k0 - m : ℤ) : ℝ)|) ≤ Real.exp (-a * (m : ℝ)) := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    refine Real.exp_le_exp.mpr <| mul_le_mul_of_nonpos_left (by
      rw [abs_of_nonneg (by push_cast; linarith [Int.floor_le u])]
      push_cast; linarith [Int.floor_le u]) (neg_nonpos.mpr ha.le)
  have hs_pos := hgeom_sum.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hpos_le
  have hs_neg := hgeom_sum.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hneg_le
  have hsum_all : Summable fun n : ℤ ↦ Real.exp (-a * |u - (n : ℝ)|) :=
    (Equiv.addLeft (k0 + 1)).summable_iff.mp (Summable.of_nat_of_neg_add_one
      (f := fun k : ℤ ↦ Real.exp (-a * |u - ((k0 + 1 + k : ℤ) : ℝ)|))
      hs_pos (hs_neg.congr fun m ↦ by congr 4; push_cast; ring))
  refine ⟨hsum_all, ?_⟩
  rw [tsum_int_split_at (fun n : ℤ ↦ Real.exp (-a * |u - (n : ℝ)|)) k0 hsum_all]
  exact (add_le_add ((hs_pos.tsum_le_tsum hpos_le hgeom_sum).trans hgeom_val)
    ((hs_neg.tsum_le_tsum hneg_le hgeom_sum).trans hgeom_val)).trans_eq (by ring)

/-- Quantitative bound on the biorthogonal stability constant: if `0 < β`, `β / 4 ≤ σ`,
`σ ≤ β / 2`, and `β / 2 ≤ 1`, then `stabilityConst σ β ≤ (205 / σ) * (2 + 16 / β)`. -/
theorem stabilityConst_le_of_bounds {σ β : ℝ} (hβ : 0 < β) (hσ_lo : β / 4 ≤ σ)
    (hσ_hi : σ ≤ β / 2) (hβ_hi : β / 2 ≤ 1) :
    stabilityConst σ β ≤ (205 / σ) * (2 + 16 / β) := by
  have hσ : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo
  rw [stabilityConst_def]; refine ciSup_le fun p ↦ ?_
  have hpts := tsum_exp_neg_abs_sub_le (a := β / 8) (by positivity) (2 * p / β)
  have hterm (n : ℤ) : ‖Gabor.translateFun (β / 2 * n) (𝓕⁻ (tensorDualLambda σ β)) p‖ ≤
      (205 / σ) * Real.exp (-(β / 8) * |2 * p / β - n|) := by
    rw [Gabor.translateFun_apply]
    refine (norm_fourierInv_tensorDualLambda_le_of_bounds hβ hσ_lo hσ_hi hβ_hi _).trans_eq ?_
    congr 2; rw [show p - β / 2 * (n : ℝ) = (β / 2) * (2 * p / β - (n : ℝ)) by
      field_simp [hβ.ne'], abs_mul, abs_of_pos (half_pos hβ)]; ring
  have hsum_lhs := (hpts.1.mul_left (205 / σ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact ((hsum_lhs.tsum_le_tsum hterm (hpts.1.mul_left _)).trans_eq tsum_mul_left).trans
    ((mul_le_mul_of_nonneg_left hpts.2 (by positivity)).trans_eq (by ring))

end Papers.arxiv_2109_02494
end

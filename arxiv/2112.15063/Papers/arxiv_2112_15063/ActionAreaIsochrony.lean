module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15063.IsochronousFlow
public import Papers.arxiv_2112_15063.PoissonLieSeries

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2112_15063.ComplexPolarArea
import Papers.arxiv_2112_15063.PolarAreaSeries
import Papers.arxiv_2112_15063.PolarSeriesAnalyticity
import TauCeti.Analysis.Complex.Conformal.NormalFamilies

/-!
# Equivalence of Local Period-1 Isochronicity and Algebraic Conditions

Analytic bridge in §1.2 of D. Treschev, *Isochronicity in 1 DOF* (`arXiv:2112.15063v1`), proving
that a convergent planar Hamiltonian `H(x, y) = π (x ^ 2 + y ^ 2) + ∑_{|β| ≥ 3} c_β z^{β₁} z̄^{β₂}`
is locally isochronous with period `1` around `(0, 0)` if and only if `IsochronicityConditions c`
holds, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_15063.isIsochronousWithPeriod_one_iff_isochronicityConditions`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- §1.2 (`\label{theo:main}`, lines 223–231): flow-to-action-area period identity `T(ρ) = A'(ρ) /
  (4π ρ)` and equivalence `IsIsochronousWithPeriod H 1 ↔ IsochronicityConditions c`.

## Formalization Notes

See `README.md#formalization-notes`: `IsochronicityConditions` sums over `1 ≤ s ≤ 2 * d` as
established in Remark 1.1 (`1 ≤ k ≤ 2d`) rather than `1 ≤ s ≤ d` as printed in `(1.7)`.
-/

public section

namespace Papers.arxiv_2112_15063

open Complex Filter Finset MeasureTheory Set
open scoped NNReal Topology

/-! ### 1. Polar Coordinates, Level-Set Energy, and Radial Monotonicity -/

private noncomputable def polarLevelPt (R θ : ℝ) : ℝ × ℝ :=
  (Real.sqrt 2 * R * Real.cos θ, Real.sqrt 2 * R * Real.sin θ)

private lemma polarLevelPt_add_two_pi (R θ : ℝ) :
    polarLevelPt R (θ + 2 * Real.pi) = polarLevelPt R θ := by
  simp [polarLevelPt, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma norm_polarLevelPt_le (R θ : ℝ) :
    ‖polarLevelPt R θ‖ ≤ Real.sqrt 2 * |R| := by
  rw [Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · rw [Real.norm_eq_abs, polarLevelPt, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one θ)
  · rw [Real.norm_eq_abs, polarLevelPt, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one θ)

private lemma toComplexCoords_polarLevelPt (R θ : ℝ) :
    toComplexCoords (polarLevelPt R θ) =
      ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I),
       (R : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hinv : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [toComplexCoords_def, hinv]
  refine Prod.ext ?_ ?_
  · simp only [polarLevelPt]; rw [Complex.exp_mul_I]; push_cast; field_simp [hs2]
  · simp only [polarLevelPt]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; field_simp [hs2]; ring

private lemma polarPsiSeries_term_norm_le {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ r) (θ : ℝ) (β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2}) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * (Complex.exp ((θ : ℂ) * Complex.I)) ^ β.1.1 *
        (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ β.1.2 * ζ ^ (β.1.1 + β.1.2 - 3)‖ ≤
      (2 * Real.pi)⁻¹ * (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * r⁻¹ ^ 3 := by
  have h3 : 3 ≤ β.1.1 + β.1.2 := β.2
  have hw : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.two_pi_pos.le, norm_pow, norm_pow, norm_inv, hw, one_pow,
    inv_one, one_pow, mul_one, mul_one, norm_pow]
  have hpow : ‖ζ‖ ^ (β.1.1 + β.1.2 - 3) ≤ r ^ (β.1.1 + β.1.2) * r⁻¹ ^ 3 := by
    refine (pow_le_pow_left₀ (norm_nonneg ζ) hζ _).trans_eq ?_
    have hpow_eq : r ^ (β.1.1 + β.1.2 - 3) * r ^ 3 = r ^ (β.1.1 + β.1.2) := by
      rw [← pow_add, show β.1.1 + β.1.2 - 3 + 3 = β.1.1 + β.1.2 by omega]
    calc
      r ^ (β.1.1 + β.1.2 - 3) = (r ^ (β.1.1 + β.1.2 - 3) * r ^ 3) * r⁻¹ ^ 3 := by
        field_simp [hr.ne']
      _ = r ^ (β.1.1 + β.1.2) * r⁻¹ ^ 3 := by rw [hpow_eq]
  calc
    (2 * Real.pi)⁻¹ * ‖c β.1‖ * ‖ζ‖ ^ (β.1.1 + β.1.2 - 3)
      ≤ (2 * Real.pi)⁻¹ * ‖c β.1‖ * (r ^ (β.1.1 + β.1.2) * r⁻¹ ^ 3) := by gcongr
    _ = (2 * Real.pi)⁻¹ * (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * r⁻¹ ^ 3 := by ring

private lemma H_polarLevelPt_eq_polarComplexCoord_sq {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ}
    (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2)
    {R : ℝ} (hR : |R| ≤ r / 4) (θ : ℝ) :
    polarLevelPt R θ ∈ Metric.ball (0 : ℝ × ℝ) r ∧
      ((H (polarLevelPt R θ) : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) *
          polarComplexCoord c (R : ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 ∧
      H (polarLevelPt R θ) = 2 * Real.pi * R ^ 2 *
        (1 + (R : ℂ) * polarPsiSeries c (R : ℂ) (Complex.exp ((θ : ℂ) * Complex.I))).re := by
  have hs2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
  have hp_mem : polarLevelPt R θ ∈ Metric.ball (0 : ℝ × ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_polarLevelPt_le R θ).trans_lt (by nlinarith [abs_nonneg R])
  let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hsumPsi : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
        (R : ℂ) ^ (β.1.1 + β.1.2 - 3) :=
    .of_norm_bounded ((hconv.mul_left _).mul_right _) fun β ↦
      polarPsiSeries_term_norm_le hr
        (by simpa [Complex.norm_real, Real.norm_eq_abs] using hR.trans (by linarith)) θ β
  have hH_eq := hH (polarLevelPt R θ) hp_mem
  rw [H2_real_eq, toComplexCoords_polarLevelPt] at hH_eq
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  have htsum_eq :
      ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * ((R : ℂ) * w) ^ β.1.1 * ((R : ℂ) * w⁻¹) ^ β.1.2 =
        ((2 * Real.pi : ℝ) : ℂ) * (R : ℂ) ^ 2 * ((R : ℂ) * polarPsiSeries c (R : ℂ) w) := by
    rw [polarPsiSeries_apply, ← hsumPsi.tsum_mul_left,
      ← (hsumPsi.mul_left (R : ℂ)).tsum_mul_left]
    refine tsum_congr fun β ↦ ?_
    have h3 : 3 ≤ β.1.1 + β.1.2 := β.2
    have hR_pow : (R : ℂ) ^ 2 * ((R : ℂ) * (R : ℂ) ^ (β.1.1 + β.1.2 - 3)) =
        (R : ℂ) ^ (β.1.1 + β.1.2) := by
      rw [← pow_succ', ← pow_add, show 2 + (β.1.1 + β.1.2 - 3 + 1) = β.1.1 + β.1.2 by omega]
    calc
      c β.1 * ((R : ℂ) * w) ^ β.1.1 * ((R : ℂ) * w⁻¹) ^ β.1.2
        = c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 * ((R : ℂ) ^ β.1.1 * (R : ℂ) ^ β.1.2) := by
          rw [mul_pow, mul_pow]; ring
      _ = c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 * (R : ℂ) ^ (β.1.1 + β.1.2) := by rw [pow_add]
      _ = ((2 * Real.pi : ℝ) : ℂ) * (R : ℂ) ^ 2 * ((R : ℂ) *
            (((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
              (R : ℂ) ^ (β.1.1 + β.1.2 - 3))) := by rw [← hR_pow]; field_simp [hpi]
  have hmain : ((H (polarLevelPt R θ) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) * (R : ℂ) ^ 2 * (1 + (R : ℂ) * polarPsiSeries c (R : ℂ) w) := by
    rw [hH_eq, htsum_eq]
    have hww : ((R : ℂ) * w) * ((R : ℂ) * w⁻¹) = (R : ℂ) ^ 2 := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hw0, mul_one, sq]
    linear_combination ((2 * Real.pi : ℝ) : ℂ) * hww
  have hpc_sq : polarComplexCoord c (R : ℂ) w ^ 2 =
      (R : ℂ) ^ 2 * (1 + (R : ℂ) * polarPsiSeries c (R : ℂ) w) := by
    rw [polarComplexCoord_apply, mul_pow,
      show (2⁻¹ : ℂ) = (((2 : ℕ) : ℂ)⁻¹) by norm_num,
      Complex.cpow_nat_inv_pow _ two_ne_zero]
  refine ⟨hp_mem, by rw [hmain, hpc_sq]; ring, ?_⟩
  have hre := congrArg Complex.re hmain
  rw [Complex.ofReal_re, show (((2 * Real.pi : ℝ) : ℂ) * (R : ℂ) ^ 2) =
    ((2 * Real.pi * R ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul] at hre
  exact hre

private lemma norm_polarPsiSeries_le_of_norm_exp {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ r / 4) (θ : ℝ) :
    ‖polarPsiSeries c ζ (Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
      (2 * Real.pi)⁻¹ *
        (∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2}, ‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * r⁻¹ ^ 3 := by
  let B : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} → ℝ := fun β ↦
    (2 * Real.pi)⁻¹ * (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * r⁻¹ ^ 3
  have hB : Summable B := (hconv.mul_left _).mul_right _
  have hterm : ∀ β, _ ≤ B β := fun β ↦
    polarPsiSeries_term_norm_le hr (hζ.trans (by linarith)) θ β
  have hsum : Summable _ := .of_norm_bounded hB hterm
  rw [polarPsiSeries_apply]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ((hsum.norm.tsum_le_tsum hterm hB).trans_eq ?_)
  dsimp [B]; rw [tsum_mul_right, tsum_mul_left]

private lemma strictMonoOn_H_polarLevelPt {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2) :
    ∃ r_ray > (0 : ℝ), ∀ θ : ℝ, StrictMonoOn (fun R ↦ H (polarLevelPt R θ)) (Ico 0 r_ray) := by
  let S : ℝ := ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2}, ‖c β.1‖ * r ^ (β.1.1 + β.1.2)
  let M : ℝ := (2 * Real.pi)⁻¹ * S * r⁻¹ ^ 3
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  let r_ray : ℝ := min (r / 16) (1 / (8 * (M + 1)))
  have hr_ray : 0 < r_ray := lt_min (by positivity) (by positivity)
  refine ⟨r_ray, hr_ray, fun θ ↦ ?_⟩
  let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw_mem : w ∈ {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
    rw [Set.mem_ofPred_eq, Complex.norm_exp_ofReal_mul_I]; constructor <;> norm_num
  let F : ℂ → ℂ := fun ζ ↦ ζ * polarPsiSeries c ζ w
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) (r / 4)) := fun ζ hζ ↦
    analyticAt_id.mul ((analyticOnNhd_polarPsiSeries hr hconv (ζ, w) ⟨hζ, hw_mem⟩).comp_of_eq
      ((analyticAt_id (𝕜 := ℂ) (z := ζ)).prod (analyticAt_const (v := w))) rfl)
  have hF_bound : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (2 * (r / 16)), ‖F ζ‖ ≤ (r / 8) * M :=
    fun ζ hζ ↦ by
    have hζ_le : ‖ζ‖ ≤ r / 8 := by
      simpa [Metric.mem_closedBall, dist_zero_right, show 2 * (r / 16) = r / 8 by ring] using hζ
    have hPsi := norm_polarPsiSeries_le_of_norm_exp hr hconv (hζ_le.trans (by linarith)) θ
    rw [norm_mul]
    exact mul_le_mul hζ_le hPsi (norm_nonneg _) (by positivity)
  have hsub : Metric.closedBall (0 : ℂ) (2 * (r / 16)) ⊆ Metric.ball (0 : ℂ) (r / 4) := by
    intro ζ hζ
    simp only [Metric.mem_closedBall, dist_zero_right] at hζ
    simp only [Metric.mem_ball, dist_zero_right]; linarith
  have hderiv_bound : ∀ R ∈ Ioo (0 : ℝ) r_ray, ‖deriv F (R : ℂ)‖ ≤ 2 * M := fun R hR ↦ by
    have hR_ball : (R : ℂ) ∈ Metric.ball (0 : ℂ) (r / 16) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR.1.le]
      exact hR.2.trans_le (min_le_left _ _)
    have hle := TauCeti.norm_deriv_le_of_forall_mem_closedBall_two_mul_norm_le
      hF_an.differentiableOn (by positivity : 0 < r / 16) hsub hF_bound hR_ball
    exact hle.trans_eq (by field_simp [hr.ne']; ring)
  let g : ℝ → ℝ := fun R ↦ 2 * Real.pi * R ^ 2 * (1 + (F (R : ℂ)).re)
  have heq_g : EqOn (fun R ↦ H (polarLevelPt R θ)) g (Ico 0 r_ray) := fun R hR ↦ by
    have hR_le : |R| ≤ r / 4 := by
      rw [abs_of_nonneg hR.1]
      exact hR.2.le.trans ((min_le_left _ _).trans (by linarith))
    exact (H_polarLevelPt_eq_polarComplexCoord_sq hr hconv hH hR_le θ).2.2
  have hg_cont : ContinuousOn g (Ico 0 r_ray) := fun R hR ↦ by
    have hR_ball : (R : ℂ) ∈ Metric.ball (0 : ℂ) (r / 4) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR.1]
      exact hR.2.trans_le ((min_le_left _ _).trans (by linarith))
    have hFc : ContinuousAt (fun x : ℝ ↦ (F (x : ℂ)).re) R :=
      Complex.continuous_re.continuousAt.comp
        ((hF_an (R : ℂ) hR_ball).continuousAt.comp Complex.continuous_ofReal.continuousAt)
    exact ((continuous_const.mul (continuous_id.pow 2)).continuousAt.mul
      (continuousAt_const.add hFc)).continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 r_ray) (hg_cont.congr heq_g) fun R hR ↦ ?_
  rw [interior_Ico] at hR
  have hR_ball : (R : ℂ) ∈ Metric.ball (0 : ℂ) (r / 4) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR.1.le]
    exact hR.2.trans_le ((min_le_left _ _).trans (by linarith))
  have hFd : HasDerivAt (fun x : ℝ ↦ (F (x : ℂ)).re) (deriv F (R : ℂ)).re R := by
    have h1 : HasDerivAt F (deriv F (R : ℂ)) (R : ℂ) :=
      (hF_an (R : ℂ) hR_ball).differentiableAt.hasDerivAt
    simpa [Function.comp_def] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt R h1.comp_ofReal
  have hsq : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x ^ 2) (4 * Real.pi * R) R :=
    ((hasDerivAt_pow 2 R).const_mul (2 * Real.pi)).congr_deriv (by ring)
  have hg_d : HasDerivAt g
      (4 * Real.pi * R * (1 + (F (R : ℂ)).re) + 2 * Real.pi * R ^ 2 * (deriv F (R : ℂ)).re) R :=
    hsq.mul (hFd.const_add 1)
  have hH_d := hg_d.congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds hR.1 hR.2) fun x hx ↦ heq_g ⟨hx.1.le, hx.2⟩)
  rw [hH_d.deriv]
  have hR_le_r4 : ‖(R : ℂ)‖ ≤ r / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hR.1.le]
    exact (hR.2.le.trans (min_le_left _ _)).trans (by linarith)
  have hF_re_le : |(F (R : ℂ)).re| ≤ R * M := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have hPsi : ‖polarPsiSeries c (R : ℂ) w‖ ≤ M :=
      norm_polarPsiSeries_le_of_norm_exp hr hconv hR_le_r4 θ
    rw [show ‖F (R : ℂ)‖ = R * ‖polarPsiSeries c (R : ℂ) w‖ by
      simp [F, Complex.norm_real, Real.norm_of_nonneg hR.1.le]]
    exact mul_le_mul_of_nonneg_left hPsi hR.1.le
  have hR_M : R ≤ 1 / (8 * (M + 1)) := hR.2.le.trans (min_le_right _ _)
  have hRM : R * M < 1 / 8 := by
    have h1 : R * (M + 1) ≤ 1 / 8 := by
      have hne : M + 1 ≠ 0 := by linarith
      calc
        R * (M + 1) ≤ (1 / (8 * (M + 1))) * (M + 1) := by gcongr
        _ = 1 / 8 := by field_simp [hne]
    linarith [hR.1]
  have hFd_le : |(deriv F (R : ℂ)).re| ≤ 2 * M :=
    (Complex.abs_re_le_norm _).trans (hderiv_bound R hR)
  have h1_lo : 7 / 8 < 1 + (F (R : ℂ)).re := by linarith [(abs_le.mp hF_re_le).1]
  have h2_lo : -(1 / 4 : ℝ) < R * (deriv F (R : ℂ)).re := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hFd_le).1 hR.1.le
    linarith
  have hfac : 4 * Real.pi * R * (1 + (F (R : ℂ)).re) +
      2 * Real.pi * R ^ 2 * (deriv F (R : ℂ)).re =
      2 * Real.pi * R * (2 * (1 + (F (R : ℂ)).re) + R * (deriv F (R : ℂ)).re) := by ring
  rw [hfac]
  exact mul_pos (mul_pos Real.two_pi_pos hR.1) (by linarith)

private lemma polarLevelPt_arg_eq (p : ℝ × ℝ) :
    let R' : ℝ := Real.sqrt ((p.1 ^ 2 + p.2 ^ 2) / 2)
    let θ₀ : ℝ := Complex.arg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
    0 ≤ R' ∧ R' ≤ ‖p‖ ∧ polarLevelPt R' θ₀ = p := by
  intro R' θ₀
  have hp1_sq : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg p.1) (Real.norm_eq_abs p.1 ▸ norm_fst_le p) 2
  have hp2_sq : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg p.2) (Real.norm_eq_abs p.2 ▸ norm_snd_le p) 2
  have hR'_le : R' ≤ ‖p‖ := (Real.sqrt_le_iff).mpr ⟨norm_nonneg p, by linarith⟩
  let z : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hz_norm : ‖z‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    have hsq : ‖z‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      have hre : z.re = p.1 := by simp [z]
      have him : z.im = p.2 := by simp [z]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg z)]
  have hs2_R' : Real.sqrt 2 * R' = ‖z‖ := by
    dsimp only [R']; rw [← Real.sqrt_mul zero_le_two, hz_norm]; congr 1; ring
  have hpolar : ((‖z‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) = z :=
    Complex.norm_mul_exp_arg_mul_I z
  have hexp_mul : ((‖z‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) =
      ((‖z‖ * Real.cos θ₀ : ℝ) : ℂ) + ((‖z‖ * Real.sin θ₀ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  have hre' : ‖z‖ * Real.cos θ₀ = p.1 := by
    have h := congrArg Complex.re (hexp_mul.symm.trans hpolar)
    have h1 : (((‖z‖ * Real.cos θ₀ : ℝ) : ℂ) +
        ((‖z‖ * Real.sin θ₀ : ℝ) : ℂ) * Complex.I).re = ‖z‖ * Real.cos θ₀ := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have h2 : z.re = p.1 := by
      dsimp only [z]
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    linarith
  have him' : ‖z‖ * Real.sin θ₀ = p.2 := by
    have h := congrArg Complex.im (hexp_mul.symm.trans hpolar)
    have h1 : (((‖z‖ * Real.cos θ₀ : ℝ) : ℂ) +
        ((‖z‖ * Real.sin θ₀ : ℝ) : ℂ) * Complex.I).im = ‖z‖ * Real.sin θ₀ := by
      rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have h2 : z.im = p.2 := by
      dsimp only [z]
      rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    linarith
  refine ⟨Real.sqrt_nonneg _, hR'_le, Prod.ext ?_ ?_⟩
  · dsimp only [polarLevelPt]; rw [hs2_R', hre']
  · dsimp only [polarLevelPt]; rw [hs2_R', him']

private lemma H_bounds_near_zero {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2) :
    ∃ r_H > (0 : ℝ), r_H ≤ r ∧ ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r_H,
      (Real.pi / 2) * (p.1 ^ 2 + p.2 ^ 2) ≤ H p ∧ H p ≤ 3 * Real.pi * ‖p‖ ^ 2 := by
  let S : ℝ := ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2}, ‖c β.1‖ * r ^ (β.1.1 + β.1.2)
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  let r_H : ℝ := min r (Real.pi * r ^ 3 / (2 * (S + 1)))
  have hr_H : 0 < r_H := lt_min hr (by positivity)
  refine ⟨r_H, hr_H, min_le_left _ _, fun p hp ↦ ?_⟩
  have hp_norm : ‖p‖ < r_H := by simpa [Metric.mem_ball, dist_zero_right] using hp
  have hp_r : p ∈ Metric.ball (0 : ℝ × ℝ) r := Metric.ball_subset_ball (min_le_left _ _) hp
  have hpr : ‖p‖ ≤ r := (hp_norm.trans_le (min_le_left _ _)).le
  have hn := norm_toComplexCoords_le p
  have hsum : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
      c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2 := by
    refine .of_norm_bounded hconv fun β ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc, pow_add]
    have hz1 : ‖(toComplexCoords p).1‖ ≤ r := hn.1.trans hpr
    have hz2 : ‖(toComplexCoords p).2‖ ≤ r := hn.2.trans hpr
    gcongr
  have hterm : ∀ β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
      ‖c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2‖ ≤
        (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * (‖p‖ / r) ^ 3 := fun β ↦ by
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have hpow1 : ‖(toComplexCoords p).1‖ ^ β.1.1 * ‖(toComplexCoords p).2‖ ^ β.1.2 ≤
        ‖p‖ ^ (β.1.1 + β.1.2) := by
      rw [pow_add]; exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn.1 _)
        (pow_le_pow_left₀ (norm_nonneg _) hn.2 _) (by positivity) (by positivity)
    obtain ⟨m, hm⟩ : ∃ m, β.1.1 + β.1.2 = m + 3 := ⟨β.1.1 + β.1.2 - 3, by have := β.2; lia⟩
    have hpow2 : ‖p‖ ^ (β.1.1 + β.1.2) ≤ r ^ (β.1.1 + β.1.2) * (‖p‖ / r) ^ 3 := by
      rw [hm, pow_add, pow_add _ m 3]
      have hm_le : ‖p‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg p) hpr m
      calc
        ‖p‖ ^ m * ‖p‖ ^ 3 ≤ r ^ m * ‖p‖ ^ 3 := by gcongr
        _ = r ^ m * r ^ 3 * (‖p‖ / r) ^ 3 := by field_simp [hr.ne']
    calc
      ‖c β.1‖ * ‖(toComplexCoords p).1‖ ^ β.1.1 * ‖(toComplexCoords p).2‖ ^ β.1.2
        = ‖c β.1‖ * (‖(toComplexCoords p).1‖ ^ β.1.1 * ‖(toComplexCoords p).2‖ ^ β.1.2) := by
          ring
      _ ≤ ‖c β.1‖ * ‖p‖ ^ (β.1.1 + β.1.2) := by gcongr
      _ ≤ ‖c β.1‖ * (r ^ (β.1.1 + β.1.2) * (‖p‖ / r) ^ 3) := by gcongr
      _ = (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * (‖p‖ / r) ^ 3 := by ring
  have hrem_le : |(∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
      c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2).re| ≤
      S * (‖p‖ / r) ^ 3 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hsum.norm).trans ?_)
    exact (hsum.norm.tsum_le_tsum hterm (hconv.mul_right _)).trans_eq tsum_mul_right
  have hre := congrArg Complex.re (hH p hp_r)
  rw [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re] at hre
  have hS_cube : S * (‖p‖ / r) ^ 3 ≤ (Real.pi / 2) * ‖p‖ ^ 2 := by
    have hp_lt2 : ‖p‖ ≤ Real.pi * r ^ 3 / (2 * (S + 1)) := hp_norm.le.trans (min_le_right _ _)
    have hmul : S * ‖p‖ ≤ (Real.pi / 2) * r ^ 3 := by
      have h1 : (S + 1) * ‖p‖ ≤ (Real.pi / 2) * r ^ 3 := by
        have hne : (S + 1) ≠ 0 := by linarith
        calc
          (S + 1) * ‖p‖ ≤ (S + 1) * (Real.pi * r ^ 3 / (2 * (S + 1))) := by gcongr
          _ = (Real.pi / 2) * r ^ 3 := by field_simp [hne]
      linarith [norm_nonneg p]
    calc
      S * (‖p‖ / r) ^ 3 = (S * ‖p‖) * (‖p‖ ^ 2 / r ^ 3) := by ring
      _ ≤ ((Real.pi / 2) * r ^ 3) * (‖p‖ ^ 2 / r ^ 3) := by gcongr
      _ = (Real.pi / 2) * ‖p‖ ^ 2 := by field_simp [hr.ne']
  have hnorm_sq : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
    have hmax : ‖p‖ = max |p.1| |p.2| := by simp [Prod.norm_def]
    rcases max_cases |p.1| |p.2| with ⟨h1, _⟩ | ⟨h2, _⟩
    · rw [hmax, h1, sq_abs]; linarith [sq_nonneg p.2]
    · rw [hmax, h2, sq_abs]; linarith [sq_nonneg p.1]
  have hp1_sq : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg p.1) (Real.norm_eq_abs p.1 ▸ norm_fst_le p) 2
  have hp2_sq : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg p.2) (Real.norm_eq_abs p.2 ▸ norm_snd_le p) 2
  have hpi2 : (Real.pi / 2) * ‖p‖ ^ 2 ≤ (Real.pi / 2) * (p.1 ^ 2 + p.2 ^ 2) := by gcongr
  have hrem_abs := abs_le.mp (hrem_le.trans hS_cube)
  constructor <;> nlinarith [Real.pi_pos]

/-! ### 2. Regularity, Derivative Bounds, and Action-Area Derivative for `R(ρ, θ)` -/

private noncomputable def polarRadiusLift (Rc : ℂ → ℂ → ℂ) (ρ θ : ℝ) : ℝ :=
  (Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I))).re

private lemma polarRadiusLift_add_two_pi (Rc : ℂ → ℂ → ℂ) (ρ θ : ℝ) :
    polarRadiusLift Rc ρ (θ + 2 * Real.pi) = polarRadiusLift Rc ρ θ := by
  dsimp only [polarRadiusLift]
  rw [show Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
    Complex.exp ((θ : ℂ) * Complex.I) by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]]

private lemma analyticAt_polarRadiusLift {Rc : ℂ → ℂ → ℂ} {ρ₀ : ℝ}
    (hRc_an : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Rc p.1 p.2) (ζ, w))
    {ρ θ : ℝ} (hρ : |ρ| < ρ₀) :
    AnalyticAt ℝ (fun q : ℝ × ℝ ↦ polarRadiusLift Rc q.1 q.2) (ρ, θ) := by
  have hρ_ball : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) ρ₀ := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hρ
  have hw_mem : Complex.exp ((θ : ℂ) * Complex.I) ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5} := by
    rw [Set.mem_ofPred_eq, Complex.norm_exp_ofReal_mul_I]; constructor <;> norm_num
  have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (q.1 : ℂ)) (ρ, θ) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).analyticAt (ρ, θ)
  have h2 : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ Complex.exp ((q.2 : ℂ) * Complex.I)) (ρ, θ) :=
    (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp_of_eq
      (((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).analyticAt (ρ, θ)).mul
        analyticAt_const) rfl
  exact (Complex.reCLM.analyticAt _).comp
    (((hRc_an (ρ : ℂ) hρ_ball _ hw_mem).restrictScalars (𝕜 := ℝ)).comp_of_eq (h1.prod h2) rfl)

private lemma hasDerivAt_comp_fst_const {f : ℝ × ℝ → ℝ} {x θ : ℝ}
    (hf : AnalyticAt ℝ f (x, θ)) :
    HasDerivAt (fun r' ↦ f (r', θ)) (fderiv ℝ f (x, θ) (1, 0)) x := by
  have hg : HasDerivAt (fun r' : ℝ ↦ (r', θ)) (1, 0) x := by
    have h1 : HasFDerivAt (fun r' : ℝ ↦ (r', θ)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const θ x)
    simpa using h1.hasDerivAt
  exact hf.differentiableAt.hasFDerivAt.comp_hasDerivAt (l := f)
    (f := fun r' : ℝ ↦ (r', θ)) x hg

private lemma exists_radius_deriv_polarRadiusLift_bounds {Rc : ℂ → ℂ → ℂ} {ρ₀ ρ₀' : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₀' : 0 < ρ₀')
    (hRc_an : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Rc p.1 p.2) (ζ, w))
    (hRc0 : ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      Rc 0 w = 0 ∧ deriv (fun ζ ↦ Rc ζ w) 0 = 1) :
    ∃ ρ₂ > (0 : ℝ), ρ₂ ≤ min ρ₀ ρ₀' ∧
      ∀ ρ : ℝ, |ρ| < ρ₂ → ∀ θ : ℝ,
        4 / 5 < deriv (fun r' ↦ polarRadiusLift Rc r' θ) ρ ∧
        deriv (fun r' ↦ polarRadiusLift Rc r' θ) ρ < 6 / 5 := by
  let f : ℝ × ℝ → ℝ := fun q ↦ polarRadiusLift Rc q.1 q.2
  let dR : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ f q (1, 0)
  have hf_an : ∀ q : ℝ × ℝ, |q.1| < ρ₀ → AnalyticAt ℝ f q := fun q hq ↦
    analyticAt_polarRadiusLift hRc_an hq
  have hdR_eq : ∀ ρ θ : ℝ, |ρ| < ρ₀ →
      HasDerivAt (fun r' ↦ polarRadiusLift Rc r' θ) (dR (ρ, θ)) ρ := fun ρ θ hρ ↦
    hasDerivAt_comp_fst_const (hf_an (ρ, θ) hρ)
  have hdR_zero : ∀ θ : ℝ, dR (0, θ) = 1 := fun θ ↦ by
    have hw_mem : Complex.exp ((θ : ℂ) * Complex.I) ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5} := by
      rw [Set.mem_ofPred_eq, Complex.norm_exp_ofReal_mul_I]; constructor <;> norm_num
    have hRc_z_an : AnalyticAt ℂ (fun ζ ↦ Rc ζ (Complex.exp ((θ : ℂ) * Complex.I))) 0 :=
      (hRc_an 0 (Metric.mem_ball_self hρ₀) _ hw_mem).comp_of_eq
        ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).prod
          (analyticAt_const (v := Complex.exp ((θ : ℂ) * Complex.I)))) rfl
    have hc_deriv : HasDerivAt (fun ζ ↦ Rc ζ (Complex.exp ((θ : ℂ) * Complex.I))) 1 0 :=
      (hRc0 _ hw_mem).2 ▸ hRc_z_an.differentiableAt.hasDerivAt
    have hr_deriv : HasDerivAt (fun r' : ℝ ↦ polarRadiusLift Rc r' θ) 1 0 := by
      simpa [polarRadiusLift, Function.comp_def] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc_deriv.comp_ofReal
    exact (hdR_eq 0 θ (by simpa using hρ₀)).unique hr_deriv
  have hdR_cont : ContinuousOn dR (Metric.ball (0 : ℝ) ρ₀ ×ˢ Set.univ) := fun q hq ↦ by
    have hq1 : |q.1| < ρ₀ := by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hq.1
    have hfd_cont : ContinuousAt (fderiv ℝ f) q :=
      (((hf_an q hq1).contDiffAt (n := 2)).fderiv_right (m := 1) (by norm_num)).continuousAt
    exact (hfd_cont.clm_apply continuousAt_const).continuousWithinAt
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1| < ρ₀ ∧ 4 / 5 < dR q ∧ dR q < 6 / 5}
  have hU_open : IsOpen U := by
    have hpre : U =
        (Metric.ball (0 : ℝ) ρ₀ ×ˢ (Set.univ : Set ℝ)) ∩ dR ⁻¹' Ioo (4 / 5) (6 / 5) := by
      ext q; simp [U, Metric.mem_ball]
    rw [hpre]
    exact hdR_cont.isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) isOpen_Ioo
  have hcover : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ∃ δ > (0 : ℝ), Metric.ball (0 : ℝ) δ ×ˢ Metric.ball θ δ ⊆ U := fun θ _ ↦ by
    have hmem : (0, θ) ∈ U := ⟨by simpa using hρ₀, by rw [hdR_zero]; norm_num,
      by rw [hdR_zero]; norm_num⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hU_open (0, θ) hmem
    exact ⟨δ, hδ, fun q hq ↦ hsub (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact hq)⟩
  choose δ hδ_pos hδ_sub using fun θ : Icc (0 : ℝ) (2 * Real.pi) ↦ hcover θ.1 θ.2
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun θ : Icc (0 : ℝ) (2 * Real.pi) ↦ Metric.ball θ.1 (δ θ)) (fun _ ↦ Metric.isOpen_ball)
    fun θ hθ ↦ Set.mem_iUnion.mpr ⟨⟨θ, hθ⟩, Metric.mem_ball_self (hδ_pos ⟨θ, hθ⟩)⟩
  have ht_ne : t.Nonempty := by
    by_contra ht0
    rw [Finset.not_nonempty_iff_eq_empty.mp ht0] at ht_cov
    have := ht_cov (⟨le_rfl, Real.two_pi_pos.le⟩ : (0 : ℝ) ∈ Icc 0 (2 * Real.pi))
    simp at this
  let ρ₂ : ℝ := min (min ρ₀ ρ₀') (t.inf' ht_ne δ)
  have hρ₂ : 0 < ρ₂ :=
    lt_min (lt_min hρ₀ hρ₀') ((Finset.lt_inf'_iff ht_ne).mpr fun θ _ ↦ hδ_pos θ)
  refine ⟨ρ₂, hρ₂, min_le_left _ _, fun ρ hρ θ ↦ ?_⟩
  let θ' : ℝ := θ - 2 * Real.pi * ⌊θ / (2 * Real.pi)⌋
  have hθ'_mem : θ' ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have h2pi := Real.two_pi_pos
    have heq : θ' = 2 * Real.pi * Int.fract (θ / (2 * Real.pi)) := by
      dsimp only [θ']; rw [Int.fract, mul_sub]; field_simp [h2pi.ne']
    rw [heq]
    exact ⟨mul_nonneg h2pi.le (Int.fract_nonneg _),
      (mul_lt_of_lt_one_right h2pi (Int.fract_lt_one _)).le⟩
  have hθ'_cov := ht_cov hθ'_mem
  simp only [Set.mem_iUnion, exists_prop] at hθ'_cov
  obtain ⟨ι, hιt, hθ'_ball⟩ := hθ'_cov
  have hρ_lt_δ : |ρ| < δ ι := hρ.trans_le ((min_le_right _ _).trans (Finset.inf'_le δ hιt))
  have hU_mem : (ρ, θ') ∈ U :=
    hδ_sub ι ⟨by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hρ_lt_δ, hθ'_ball⟩
  have hexp_eq : ∀ r' : ℝ, polarRadiusLift Rc r' θ = polarRadiusLift Rc r' θ' := fun r' ↦ by
    dsimp only [polarRadiusLift]
    have hfl : ((θ' : ℂ) * Complex.I) =
        ((θ : ℂ) * Complex.I) + (-(⌊θ / (2 * Real.pi)⌋ : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp only [θ']; push_cast; ring
    rw [hfl, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hρ_ρ₀ : |ρ| < ρ₀ := hρ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hd_eq : deriv (fun r' ↦ polarRadiusLift Rc r' θ) ρ =
      deriv (fun r' ↦ polarRadiusLift Rc r' θ') ρ := by congr 1; ext r'; exact hexp_eq r'
  rw [hd_eq, (hdR_eq ρ θ' hρ_ρ₀).deriv]
  exact ⟨hU_mem.2.1, hU_mem.2.2⟩

private lemma polarRadiusLift_bounds_of_pos {Rc : ℂ → ℂ → ℂ} {ρ₀ ρ₂ : ℝ} (hρ₂_le : ρ₂ ≤ ρ₀)
    (hRc_an : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Rc p.1 p.2) (ζ, w))
    (hRc0 : ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      Rc 0 w = 0 ∧ deriv (fun ζ ↦ Rc ζ w) 0 = 1)
    (hdR_bd : ∀ ρ : ℝ, |ρ| < ρ₂ → ∀ θ : ℝ,
      4 / 5 < deriv (fun r' ↦ polarRadiusLift Rc r' θ) ρ ∧
      deriv (fun r' ↦ polarRadiusLift Rc r' θ) ρ < 6 / 5)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < ρ₂) (θ : ℝ) :
    (4 / 5) * ρ < polarRadiusLift Rc ρ θ ∧ polarRadiusLift Rc ρ θ < (6 / 5) * ρ ∧
    (32 / 25) * ρ < deriv (fun r' ↦ polarRadiusLift Rc r' θ ^ 2) ρ ∧
    deriv (fun r' ↦ polarRadiusLift Rc r' θ ^ 2) ρ < (72 / 25) * ρ := by
  have hw_mem : Complex.exp ((θ : ℂ) * Complex.I) ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5} := by
    rw [Set.mem_ofPred_eq, Complex.norm_exp_ofReal_mul_I]; constructor <;> norm_num
  have hR0 : polarRadiusLift Rc 0 θ = 0 := by simp [polarRadiusLift, (hRc0 _ hw_mem).1]
  have hdiff_on : ∀ t ∈ Icc (0 : ℝ) ρ,
      HasDerivAt (fun r' ↦ polarRadiusLift Rc r' θ)
        (deriv (fun r' ↦ polarRadiusLift Rc r' θ) t) t := fun t ht ↦ by
    have ht_ρ₀ : |t| < ρ₀ := by
      rw [abs_of_nonneg ht.1]; exact (ht.2.trans_lt hρ_lt).trans_le hρ₂_le
    exact ((analyticAt_polarRadiusLift hRc_an ht_ρ₀ (θ := θ)).comp_of_eq
      (f := fun t' : ℝ ↦ (t', θ)) ((analyticAt_id (𝕜 := ℝ) (z := t)).prod (analyticAt_const))
      rfl).differentiableAt.hasDerivAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun r' ↦ polarRadiusLift Rc r' θ)
    (fun t ↦ deriv (fun r' ↦ polarRadiusLift Rc r' θ) t) hρ_pos
    (fun t ht ↦ (hdiff_on t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ hdiff_on t ⟨ht.1.le, ht.2.le⟩
  have hξ_bd := hdR_bd ξ (by rw [abs_of_pos hξ.1]; exact hξ.2.trans hρ_lt) θ
  rw [hR0, sub_zero, sub_zero, eq_div_iff hρ_pos.ne'] at hslope
  have hR_lo : (4 / 5) * ρ < polarRadiusLift Rc ρ θ := by rw [← hslope]; gcongr; exact hξ_bd.1
  have hR_hi : polarRadiusLift Rc ρ θ < (6 / 5) * ρ := by rw [← hslope]; gcongr; exact hξ_bd.2
  have hρ_bd := hdR_bd ρ (by rw [abs_of_pos hρ_pos]; exact hρ_lt) θ
  have hsq_deriv : HasDerivAt (fun r' ↦ polarRadiusLift Rc r' θ ^ 2)
      (2 * polarRadiusLift Rc ρ θ * deriv (fun r' ↦ polarRadiusLift Rc r' θ) ρ) ρ :=
    ((hdiff_on ρ ⟨hρ_pos.le, le_rfl⟩).pow 2).congr_deriv (by ring)
  rw [hsq_deriv.deriv]
  exact ⟨hR_lo, hR_hi, by nlinarith, by nlinarith⟩

private lemma hasDerivAt_polarActionArea {H : ℝ × ℝ → ℝ} {Rc : ℂ → ℂ → ℂ} {ρ₀ δ₂ ρ₂ : ℝ}
    (hρ₂_le : ρ₂ ≤ ρ₀)
    (hRc_an : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Rc p.1 p.2) (ζ, w))
    (hRc_real : ∀ ρ : ℝ, |ρ| < ρ₀ → ∀ θ : ℝ,
      |(Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I))).re| < δ₂ ∧
      polarRadius H ρ θ = (Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I))).re)
    (hdR_bd : ∀ ρ : ℝ, |ρ| < ρ₂ → ∀ θ : ℝ,
      4 / 5 < deriv (fun r' ↦ polarRadiusLift Rc r' θ) ρ ∧
      deriv (fun r' ↦ polarRadiusLift Rc r' θ) ρ < 6 / 5)
    {ρ : ℝ} (hρ : |ρ| < ρ₂) :
    HasDerivAt (polarActionArea H)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun r' ↦ polarRadiusLift Rc r' θ ^ 2) ρ) ρ := by
  let f : ℝ × ℝ → ℝ := fun q ↦ polarRadiusLift Rc q.1 q.2
  let F : ℝ → ℝ → ℝ := fun x θ ↦ polarRadiusLift Rc x θ ^ 2
  let F' : ℝ → ℝ → ℝ := fun x θ ↦ 2 * f (x, θ) * fderiv ℝ f (x, θ) (1, 0)
  have hf_an : ∀ x ∈ Metric.ball (0 : ℝ) ρ₂, ∀ θ : ℝ, AnalyticAt ℝ f (x, θ) := fun x hx θ ↦ by
    have hx_lt : |x| < ρ₂ := by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hx
    exact analyticAt_polarRadiusLift hRc_an (hx_lt.trans_le hρ₂_le)
  have hF_deriv : ∀ x ∈ Metric.ball (0 : ℝ) ρ₂, ∀ θ : ℝ,
      HasDerivAt (fun y ↦ F y θ) (F' x θ) x := fun x hx θ ↦ by
    have hf_d : HasDerivAt (fun y ↦ f (y, θ)) (fderiv ℝ f (x, θ) (1, 0)) x :=
      hasDerivAt_comp_fst_const (hf_an x hx θ)
    exact (hf_d.pow 2).congr_deriv (by ring)
  have hF_cont : ∀ x ∈ Metric.ball (0 : ℝ) ρ₂, Continuous (F x) := fun x hx ↦
    continuous_iff_continuousAt.mpr fun θ ↦
      ((hf_an x hx θ).continuousAt.comp_of_eq (continuousAt_const.prodMk continuousAt_id)
        rfl).pow 2
  have hF'_cont : ∀ x ∈ Metric.ball (0 : ℝ) ρ₂, Continuous (F' x) := fun x hx ↦
    continuous_iff_continuousAt.mpr fun θ ↦ by
      have hfd_cont : ContinuousAt (fderiv ℝ f) (x, θ) :=
        (((hf_an x hx θ).contDiffAt (n := 2)).fderiv_right (m := 1) (by norm_num)).continuousAt
      exact ((continuousAt_const.mul ((hf_an x hx θ).continuousAt.comp_of_eq
        (continuousAt_const.prodMk continuousAt_id) rfl)).mul
        ((hfd_cont.clm_apply continuousAt_const).comp_of_eq
          (continuousAt_const.prodMk continuousAt_id) rfl))
  have hρ_ball : ρ ∈ Metric.ball (0 : ℝ) ρ₂ := by
    simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hρ
  have hs : Metric.ball (0 : ℝ) ρ₂ ∈ 𝓝 ρ := Metric.isOpen_ball.mem_nhds hρ_ball
  have hbound : ∀ x ∈ Metric.ball (0 : ℝ) ρ₂, ∀ θ : ℝ, ‖F' x θ‖ ≤ 2 * δ₂ * (6 / 5) :=
    fun x hx θ ↦ by
    have hx_lt : |x| < ρ₂ := by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hx
    have hfx : |f (x, θ)| < δ₂ := (hRc_real x (hx_lt.trans_le hρ₂_le) θ).1
    have hdx_eq : fderiv ℝ f (x, θ) (1, 0) = deriv (fun r' ↦ polarRadiusLift Rc r' θ) x := by
      have hf_d : HasDerivAt (fun y ↦ f (y, θ)) (fderiv ℝ f (x, θ) (1, 0)) x :=
        hasDerivAt_comp_fst_const (hf_an x hx θ)
      exact hf_d.deriv.symm
    have hdx := hdR_bd x hx_lt θ
    dsimp only [F']
    rw [hdx_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hfx.le (by positivity))
      (abs_le.mpr ⟨by linarith [hdx.1], hdx.2.le⟩) (abs_nonneg _)
      (mul_nonneg (by positivity) ((abs_nonneg _).trans hfx.le))
  have hint := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) hs
    (eventually_of_mem hs fun x hx ↦ (hF_cont x hx).aestronglyMeasurable)
    ((hF_cont ρ hρ_ball).intervalIntegrable 0 (2 * Real.pi))
    (hF'_cont ρ hρ_ball).aestronglyMeasurable
    (ae_of_all _ fun θ _ x hx ↦ hbound x hx θ)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ x hx ↦ hF_deriv x hx θ)
  have hcongr : polarActionArea H =ᶠ[𝓝 ρ] fun x ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F x θ := by
    filter_upwards [hs] with x hx
    have hx_lt : |x| < ρ₀ :=
      (by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hx : |x| < ρ₂).trans_le hρ₂_le
    rw [polarActionArea_apply]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [(hRc_real x hx_lt θ).2]; rfl
  have hF'_eq : (fun θ ↦ F' ρ θ) = fun θ ↦ deriv (fun r' ↦ polarRadiusLift Rc r' θ ^ 2) ρ :=
    funext fun θ ↦ (hF_deriv ρ hρ_ball θ).deriv.symm
  rw [hF'_eq] at hint
  exact hint.2.congr_of_eventuallyEq hcongr

/-! ### 3. Exact Hamiltonian Tangent Equation and Angle-Time Reparametrization -/

private lemma H_polarLevelPt_polarRadiusLift_eq {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ}
    {Rc : ℂ → ℂ → ℂ} {ρ₀ δ₂ : ℝ} (hr : 0 < r) (h4δ₂ : 4 * δ₂ ≤ r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2)
    (hRc_prop : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      polarComplexCoord c (Rc ζ w) w = ζ)
    (hRc_real : ∀ ρ : ℝ, |ρ| < ρ₀ → ∀ θ : ℝ,
      Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) =
        ((Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I))).re : ℂ) ∧
      |(Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I))).re| < δ₂)
    {ρ : ℝ} (hρ : |ρ| < ρ₀) (θ : ℝ) :
    polarLevelPt (polarRadiusLift Rc ρ θ) θ ∈ Metric.ball (0 : ℝ × ℝ) r ∧
      H (polarLevelPt (polarRadiusLift Rc ρ θ) θ) = 2 * Real.pi * ρ ^ 2 := by
  let R₀ := polarRadiusLift Rc ρ θ
  let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hreal := hRc_real ρ hρ θ
  obtain ⟨hp_mem, hH_c, _⟩ :=
    H_polarLevelPt_eq_polarComplexCoord_sq hr hconv hH (hreal.2.le.trans (by linarith)) θ
  have hρ_ball : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) ρ₀ := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hρ
  have hw_mem : w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5} := by
    rw [Set.mem_ofPred_eq, Complex.norm_exp_ofReal_mul_I]; constructor <;> norm_num
  have hpc : polarComplexCoord c (R₀ : ℂ) w = (ρ : ℂ) := by
    change polarComplexCoord c ((Rc (ρ : ℂ) w).re : ℂ) w = (ρ : ℂ)
    rw [← hreal.1]
    exact hRc_prop (ρ : ℂ) hρ_ball w hw_mem
  dsimp only [R₀, w, polarRadiusLift] at hpc
  rw [hpc] at hH_c
  refine ⟨hp_mem, Complex.ofReal_injective ?_⟩
  dsimp only [polarRadiusLift]
  simpa [Complex.ofReal_mul, Complex.ofReal_pow] using hH_c

private lemma hasDerivAt_polarLevelPt_polarRadiusLift {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ}
    {Rc : ℂ → ℂ → ℂ} {ρ₀ δ₂ ρ₂ : ℝ} (hr : 0 < r) (h4δ₂ : 4 * δ₂ ≤ r)
    (hρ₂_le : ρ₂ ≤ ρ₀)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2)
    (hH_an : AnalyticOnNhd ℝ H (Metric.ball (0 : ℝ × ℝ) r))
    (hRc_prop : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      polarComplexCoord c (Rc ζ w) w = ζ ∧
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Rc p.1 p.2) (ζ, w))
    (hRc_real : ∀ ρ : ℝ, |ρ| < ρ₀ → ∀ θ : ℝ,
      Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) =
        ((Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I))).re : ℂ) ∧
      |(Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I))).re| < δ₂)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < ρ₂) (θ : ℝ) :
    HasDerivAt (fun φ ↦ polarLevelPt (polarRadiusLift Rc ρ φ) φ)
      (-(deriv (fun r' ↦ polarRadiusLift Rc r' θ ^ 2) ρ / (4 * Real.pi * ρ)) •
        ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H
          (polarLevelPt (polarRadiusLift Rc ρ θ) θ))) θ := by
  have hρ_ρ₀ : |ρ| < ρ₀ := by rw [abs_of_pos hρ_pos]; exact hρ_lt.trans_le hρ₂_le
  have hRc_an : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Rc p.1 p.2) (ζ, w) := fun ζ hζ w hw ↦ (hRc_prop ζ hζ w hw).2
  have han := analyticAt_polarRadiusLift hRc_an hρ_ρ₀ (θ := θ)
  have hd_r : HasDerivAt (fun r' ↦ polarRadiusLift Rc r' θ)
      (deriv (fun r' ↦ polarRadiusLift Rc r' θ) ρ) ρ :=
    (han.comp_of_eq (f := fun r' : ℝ ↦ (r', θ))
      ((analyticAt_id (𝕜 := ℝ) (z := ρ)).prod (analyticAt_const)) rfl).differentiableAt.hasDerivAt
  have hd_θ : HasDerivAt (fun φ ↦ polarRadiusLift Rc ρ φ)
      (deriv (fun φ ↦ polarRadiusLift Rc ρ φ) θ) θ :=
    (han.comp_of_eq (f := fun φ : ℝ ↦ (ρ, φ))
      ((analyticAt_const).prod (analyticAt_id (𝕜 := ℝ) (z := θ))) rfl).differentiableAt.hasDerivAt
  let R₀ := polarRadiusLift Rc ρ θ
  let dR := deriv (fun r' ↦ polarRadiusLift Rc r' θ) ρ
  let dRθ := deriv (fun φ ↦ polarRadiusLift Rc ρ φ) θ
  let q_r : ℝ × ℝ := (Real.sqrt 2 * dR * Real.cos θ, Real.sqrt 2 * dR * Real.sin θ)
  let q_θ : ℝ × ℝ :=
    (Real.sqrt 2 * (dRθ * Real.cos θ - R₀ * Real.sin θ),
     Real.sqrt 2 * (dRθ * Real.sin θ + R₀ * Real.cos θ))
  have hq_r : HasDerivAt (fun r' ↦ polarLevelPt (polarRadiusLift Rc r' θ) θ) q_r ρ :=
    ((hd_r.const_mul (Real.sqrt 2)).mul_const (Real.cos θ)).prodMk
      ((hd_r.const_mul (Real.sqrt 2)).mul_const (Real.sin θ))
  have hq_θ : HasDerivAt (fun φ ↦ polarLevelPt (polarRadiusLift Rc ρ φ) φ) q_θ θ :=
    (((hd_θ.const_mul (Real.sqrt 2)).mul (Real.hasDerivAt_cos θ)).congr_deriv
      (by dsimp [q_θ, R₀]; ring)).prodMk
      (((hd_θ.const_mul (Real.sqrt 2)).mul (Real.hasDerivAt_sin θ)).congr_deriv
        (by dsimp [q_θ, R₀]; ring))
  obtain ⟨hp_mem, _⟩ := H_polarLevelPt_polarRadiusLift_eq hr h4δ₂ hconv hH
    (fun ζ hζ w hw ↦ (hRc_prop ζ hζ w hw).1) hRc_real hρ_ρ₀ θ
  have hH_diff : DifferentiableAt ℝ H (polarLevelPt R₀ θ) := (hH_an _ hp_mem).differentiableAt
  let D : (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ H (polarLevelPt R₀ θ)
  let D₁ : ℝ := D (1, 0)
  let D₂ : ℝ := D (0, 1)
  have hD_apply : ∀ u : ℝ × ℝ, D u = ((innerSL ℝ D₁).coprod (innerSL ℝ D₂)) u := fun u ↦ by
    have hu : u = u.1 • (1, 0) + u.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hu, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [D₁, D₂, ContinuousLinearMap.coprod_apply, innerSL_apply_apply]
  have hv_eq : (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H
      (polarLevelPt R₀ θ) = (D₂, -D₁) :=
    TauCeti.stdSymplecticForm_hamiltonianVectorField
      (hH_diff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext hD_apply))
  have hcomp_r : HasDerivAt (fun r' ↦ H (polarLevelPt (polarRadiusLift Rc r' θ) θ))
      (4 * Real.pi * ρ) ρ := by
    have hρ_pos_lt : ρ < ρ₀ := by rw [abs_of_pos hρ_pos] at hρ_ρ₀; exact hρ_ρ₀
    have hev : (fun r' ↦ H (polarLevelPt (polarRadiusLift Rc r' θ) θ)) =ᶠ[𝓝 ρ]
        fun r' ↦ 2 * Real.pi * r' ^ 2 := by
      filter_upwards [Metric.ball_mem_nhds ρ (sub_pos.mpr hρ_pos_lt)] with r' hr'
      have hr'_lt : |r'| < ρ₀ := by
        have hdist : |r' - ρ| < ρ₀ - ρ := by simpa [Real.dist_eq] using hr'
        have h1 : |r'| - |ρ| ≤ |r' - ρ| := abs_sub_abs_le_abs_sub r' ρ
        rw [abs_of_pos hρ_pos] at h1
        linarith
      exact (H_polarLevelPt_polarRadiusLift_eq hr h4δ₂ hconv hH
        (fun ζ hζ w hw ↦ (hRc_prop ζ hζ w hw).1) hRc_real hr'_lt θ).2
    have h2r : HasDerivAt (fun r' : ℝ ↦ 2 * Real.pi * r' ^ 2) (4 * Real.pi * ρ) ρ :=
      ((hasDerivAt_pow 2 ρ).const_mul (2 * Real.pi)).congr_deriv
        (show 2 * Real.pi * ((2 : ℕ) * ρ ^ (2 - 1)) = 4 * Real.pi * ρ by ring)
    exact h2r.congr_of_eventuallyEq hev
  have hcomp_θ : HasDerivAt (fun φ ↦ H (polarLevelPt (polarRadiusLift Rc ρ φ) φ)) 0 θ := by
    have hev : (fun φ ↦ H (polarLevelPt (polarRadiusLift Rc ρ φ) φ)) =
        fun _ ↦ 2 * Real.pi * ρ ^ 2 := funext fun φ ↦
      (H_polarLevelPt_polarRadiusLift_eq hr h4δ₂ hconv hH
        (fun ζ hζ w hw ↦ (hRc_prop ζ hζ w hw).1) hRc_real hρ_ρ₀ φ).2
    rw [hev]; exact hasDerivAt_const θ _
  have hDr : D q_r = 4 * Real.pi * ρ := by
    have hfd : HasFDerivAt H D ((fun r' ↦ polarLevelPt (polarRadiusLift Rc r' θ) θ) ρ) :=
      hH_diff.hasFDerivAt
    have hc : HasDerivAt (fun r' ↦ H (polarLevelPt (polarRadiusLift Rc r' θ) θ)) (D q_r) ρ := by
      simpa [Function.comp_def] using hfd.comp_hasDerivAt (l := H)
        (f := fun r' ↦ polarLevelPt (polarRadiusLift Rc r' θ) θ) ρ hq_r
    exact hc.unique hcomp_r
  have hDθ : D q_θ = 0 := by
    have hfd : HasFDerivAt H D ((fun φ ↦ polarLevelPt (polarRadiusLift Rc ρ φ) φ) θ) :=
      hH_diff.hasFDerivAt
    have hc : HasDerivAt (fun φ ↦ H (polarLevelPt (polarRadiusLift Rc ρ φ) φ)) (D q_θ) θ := by
      simpa [Function.comp_def] using hfd.comp_hasDerivAt (l := H)
        (f := fun φ ↦ polarLevelPt (polarRadiusLift Rc ρ φ) φ) θ hq_θ
    exact hc.unique hcomp_θ
  have hEq1 : q_r.1 * D₁ + q_r.2 * D₂ = 4 * Real.pi * ρ := by
    have := hD_apply q_r; simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
      RCLike.inner_apply, conj_trivial] at this; linarith
  have hEq2 : q_θ.1 * D₁ + q_θ.2 * D₂ = 0 := by
    have := hD_apply q_θ; simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
      RCLike.inner_apply, conj_trivial] at this; linarith
  have hRsq_d : deriv (fun r' ↦ polarRadiusLift Rc r' θ ^ 2) ρ = 2 * R₀ * dR :=
    ((hd_r.pow 2).congr_deriv (by ring)).deriv
  have hdet : q_r.1 * q_θ.2 - q_r.2 * q_θ.1 = 2 * R₀ * dR := by
    dsimp only [q_r, q_θ]
    calc
      Real.sqrt 2 * dR * Real.cos θ * (Real.sqrt 2 * (dRθ * Real.sin θ + R₀ * Real.cos θ)) -
          Real.sqrt 2 * dR * Real.sin θ * (Real.sqrt 2 * (dRθ * Real.cos θ - R₀ * Real.sin θ))
        = Real.sqrt 2 ^ 2 * R₀ * dR * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = 2 * R₀ * dR := by rw [Real.sq_sqrt zero_le_two, Real.cos_sq_add_sin_sq]; ring
  have h4pi : 4 * Real.pi * ρ ≠ 0 := by positivity
  have hvec : q_θ = -(deriv (fun r' ↦ polarRadiusLift Rc r' θ ^ 2) ρ / (4 * Real.pi * ρ)) •
      ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H
        (polarLevelPt (polarRadiusLift Rc ρ θ) θ)) := by
    rw [show polarLevelPt (polarRadiusLift Rc ρ θ) θ = polarLevelPt R₀ θ from rfl, hv_eq, hRsq_d]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, smul_eq_mul]; field_simp [h4pi]
      linear_combination -q_θ.1 * hEq1 + q_r.1 * hEq2 - D₂ * hdet
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp [h4pi]
      linear_combination -q_θ.2 * hEq1 + q_r.2 * hEq2 + D₁ * hdet
  exact hvec ▸ hq_θ

private lemma exists_reparametrized_orbit {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ}
    {Rc : ℂ → ℂ → ℂ} {ρ₀ δ₂ ρ₂ : ℝ} (hr : 0 < r) (h4δ₂ : 4 * δ₂ ≤ r) (hρ₂_le : ρ₂ ≤ ρ₀)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2)
    (hH_an : AnalyticOnNhd ℝ H (Metric.ball (0 : ℝ × ℝ) r))
    (hRc_prop : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      polarComplexCoord c (Rc ζ w) w = ζ ∧
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Rc p.1 p.2) (ζ, w))
    (hRc0 : ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      Rc 0 w = 0 ∧ deriv (fun ζ ↦ Rc ζ w) 0 = 1)
    (hRc_real : ∀ ρ : ℝ, |ρ| < ρ₀ → ∀ θ : ℝ,
      Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) =
        ((Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I))).re : ℂ) ∧
      |(Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I))).re| < δ₂ ∧
      polarRadius H ρ θ = (Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I))).re)
    (hdR_bd : ∀ ρ : ℝ, |ρ| < ρ₂ → ∀ θ : ℝ,
      4 / 5 < deriv (fun r' ↦ polarRadiusLift Rc r' θ) ρ ∧
      deriv (fun r' ↦ polarRadiusLift Rc r' θ) ρ < 6 / 5)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < ρ₂) (θ₀ : ℝ) :
    let T_orb : ℝ := deriv (polarActionArea H) ρ / (4 * Real.pi * ρ)
    (1 / 2 < T_orb ∧ T_orb < 3 / 2) ∧
    ∃ Θ : ℝ → ℝ, StrictAnti Θ ∧ Θ 0 = θ₀ ∧
      (∀ t : ℝ, Θ (t + T_orb) = Θ t - 2 * Real.pi) ∧
      (∀ t : ℝ,
        let η := fun s ↦ polarLevelPt (polarRadiusLift Rc ρ (Θ s)) (Θ s)
        HasDerivAt η ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H (η t)) t ∧
        η (t + T_orb) = η t ∧
        ‖η t‖ < 3 * ρ) := by
  intro T_orb
  have hρ_ρ₀ : |ρ| < ρ₀ := by rw [abs_of_pos hρ_pos]; exact hρ_lt.trans_le hρ₂_le
  have hRc_an : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Rc p.1 p.2) (ζ, w) := fun ζ hζ w hw ↦ (hRc_prop ζ hζ w hw).2
  have hA_deriv := hasDerivAt_polarActionArea hρ₂_le hRc_an
    (fun r' hr' θ ↦ ⟨(hRc_real r' hr' θ).2.1, (hRc_real r' hr' θ).2.2⟩)
    hdR_bd (by rw [abs_of_pos hρ_pos]; exact hρ_lt)
  let g : ℝ → ℝ := fun θ ↦ deriv (fun r' ↦ polarRadiusLift Rc r' θ ^ 2) ρ / (4 * Real.pi * ρ)
  have hT_eq : T_orb = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    dsimp only [T_orb, g]; rw [intervalIntegral.integral_div, hA_deriv.deriv]
  have hg_bounds : ∀ θ : ℝ, 8 / (25 * Real.pi) < g θ ∧ g θ < 18 / (25 * Real.pi) := fun θ ↦ by
    have hb := (polarRadiusLift_bounds_of_pos hρ₂_le hRc_an hRc0 hdR_bd hρ_pos hρ_lt θ).2.2
    have h4pi : 0 < 4 * Real.pi * ρ := by positivity
    dsimp only [g]
    refine ⟨(lt_div_iff₀ h4pi).mpr ?_, (div_lt_iff₀ h4pi).mpr ?_⟩
    · calc
        8 / (25 * Real.pi) * (4 * Real.pi * ρ) = (32 / 25) * ρ := by
          field_simp [Real.pi_pos.ne']; norm_num
        _ < deriv (fun r' ↦ polarRadiusLift Rc r' θ ^ 2) ρ := hb.1
    · calc
        deriv (fun r' ↦ polarRadiusLift Rc r' θ ^ 2) ρ < (72 / 25) * ρ := hb.2
        _ = 18 / (25 * Real.pi) * (4 * Real.pi * ρ) := by field_simp [Real.pi_pos.ne']; norm_num
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ by
    let f : ℝ × ℝ → ℝ := fun q ↦ polarRadiusLift Rc q.1 q.2
    have hf_an : ∀ φ : ℝ, AnalyticAt ℝ f (ρ, φ) := fun φ ↦
      analyticAt_polarRadiusLift hRc_an hρ_ρ₀
    have hg_eq : g = fun φ ↦ 2 * f (ρ, φ) * fderiv ℝ f (ρ, φ) (1, 0) / (4 * Real.pi * ρ) := by
      ext φ
      have hf_d : HasDerivAt (fun r' ↦ f (r', φ)) (fderiv ℝ f (ρ, φ) (1, 0)) ρ :=
        hasDerivAt_comp_fst_const (hf_an φ)
      have hsq : HasDerivAt (fun r' ↦ polarRadiusLift Rc r' φ ^ 2)
          (2 * f (ρ, φ) * fderiv ℝ f (ρ, φ) (1, 0)) ρ :=
        (hf_d.pow 2).congr_deriv (by ring)
      dsimp only [g]; rw [hsq.deriv]
    rw [hg_eq]
    have hfd_cont : ContinuousAt (fderiv ℝ f) (ρ, θ) :=
      (((hf_an θ).contDiffAt (n := 2)).fderiv_right (m := 1) (by norm_num)).continuousAt
    exact ((continuousAt_const.mul ((hf_an θ).continuousAt.comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl)).mul
      ((hfd_cont.clm_apply continuousAt_const).comp_of_eq
        (continuousAt_const.prodMk continuousAt_id) rfl)).div_const _
  have hT_bounds : 1 / 2 < T_orb ∧ T_orb < 3 / 2 := by
    rw [hT_eq]
    have h1 : (16 / 25 : ℝ) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      have hmono := intervalIntegral.integral_mono (μ := volume) (a := 0) (b := 2 * Real.pi)
        Real.two_pi_pos.le intervalIntegrable_const (hg_cont.intervalIntegrable 0 (2 * Real.pi))
        fun θ ↦ (hg_bounds θ).1.le
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      calc
        (16 / 25 : ℝ) = 2 * Real.pi * (8 / (25 * Real.pi)) := by
          field_simp [Real.pi_pos.ne']; norm_num
        _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := hmono
    have h2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) ≤ 36 / 25 := by
      have hmono := intervalIntegral.integral_mono (μ := volume) (a := 0) (b := 2 * Real.pi)
        Real.two_pi_pos.le (hg_cont.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const
        fun θ ↦ (hg_bounds θ).2.le
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      exact hmono.trans_eq (by field_simp [Real.pi_pos.ne']; norm_num)
    constructor <;> linarith
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp only [g]
    have hfun : (fun r' ↦ polarRadiusLift Rc r' (θ + 2 * Real.pi) ^ 2) =
        fun r' ↦ polarRadiusLift Rc r' θ ^ 2 := funext fun r' ↦ by rw [polarRadiusLift_add_two_pi]
    rw [hfun]
  let G : ℝ → ℝ := fun θ ↦ -∫ φ in θ₀..θ, g φ
  have hG_θ₀ : G θ₀ = 0 := by simp [G]
  have hG_deriv : ∀ θ : ℝ, HasDerivAt G (-g θ) θ := fun θ ↦
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable θ₀ θ)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 θ)) hg_cont.continuousAt).neg
  let c_lo : ℝ := 8 / (25 * Real.pi)
  have hc_lo : 0 < c_lo := by positivity
  have hG_diff_ge : ∀ a b : ℝ, a ≤ b → c_lo * (b - a) ≤ G a - G b := fun a b hab ↦ by
    have hsub : G a - G b = ∫ φ in a..b, g φ := by
      dsimp only [G]
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable θ₀ a) (hg_cont.intervalIntegrable a b)
      linarith
    rw [hsub]
    have hmono : (∫ φ in a..b, c_lo) ≤ ∫ φ in a..b, g φ :=
      intervalIntegral.integral_mono (μ := volume) hab intervalIntegrable_const
        (hg_cont.intervalIntegrable a b) fun φ ↦ (hg_bounds φ).1.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hG_strictAnti : StrictAnti G := fun a b hab ↦ by
    have h := hG_diff_ge a b hab.le
    have hpos : 0 < c_lo * (b - a) := mul_pos hc_lo (sub_pos.mpr hab)
    linarith
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun θ ↦ (hG_deriv θ).continuousAt
  have hG_surj : Function.Surjective G := fun t ↦ by
    let L : ℝ := (|t| + 1) / c_lo
    have hhi : t ≤ G (θ₀ - L) := by
      have h1 := hG_diff_ge (θ₀ - L) θ₀ (by linarith [show 0 < L by positivity])
      rw [hG_θ₀, sub_zero, show θ₀ - (θ₀ - L) = L by ring,
        show c_lo * L = |t| + 1 by dsimp [L]; field_simp [hc_lo.ne']] at h1
      linarith [le_abs_self t]
    have hlo : G (θ₀ + L) ≤ t := by
      have h1 := hG_diff_ge θ₀ (θ₀ + L) (by linarith [show 0 < L by positivity])
      rw [hG_θ₀, zero_sub, show θ₀ + L - θ₀ = L by ring,
        show c_lo * L = |t| + 1 by dsimp [L]; field_simp [hc_lo.ne']] at h1
      linarith [neg_le_abs t]
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (f := -G) (a := θ₀ - L) (b := θ₀ + L)
      (by linarith [show 0 < L by positivity]) hG_cont.neg.continuousOn
      (⟨by dsimp; linarith, by dsimp; linarith⟩ : -t ∈ Icc ((-G) (θ₀ - L)) ((-G) (θ₀ + L)))
    exact ⟨θ, by dsimp at hθ; linarith⟩
  have hG_shift : ∀ θ : ℝ, G (θ - 2 * Real.pi) = G θ + T_orb := fun θ ↦ by
    have hsub : G (θ - 2 * Real.pi) - G θ = ∫ φ in (θ - 2 * Real.pi)..θ, g φ := by
      dsimp only [G]
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable θ₀ (θ - 2 * Real.pi))
        (hg_cont.intervalIntegrable (θ - 2 * Real.pi) θ)
      linarith
    have hint : (∫ φ in (θ - 2 * Real.pi)..θ, g φ) = T_orb := by
      rw [hT_eq, show θ = (θ - 2 * Real.pi) + 2 * Real.pi by ring]
      simpa using hg_per.intervalIntegral_add_eq (θ - 2 * Real.pi) 0
    linarith
  let Θ : ℝ → ℝ := Function.invFun G
  have hG_Θ : ∀ t : ℝ, G (Θ t) = t := fun t ↦ Function.invFun_eq (hG_surj t)
  have hΘ_G : ∀ θ : ℝ, Θ (G θ) = θ := fun θ ↦ Function.leftInverse_invFun hG_strictAnti.injective θ
  have hΘ_0 : Θ 0 = θ₀ := by rw [← hG_θ₀, hΘ_G]
  have hΘ_strictAnti : StrictAnti Θ := fun t₁ t₂ ht ↦ by
    by_contra! hle
    have := hG_strictAnti.antitone hle
    rw [hG_Θ t₁, hG_Θ t₂] at this
    linarith
  have hΘ_cont : ∀ t : ℝ, ContinuousAt Θ t := fun t ↦ by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hlt1 : G (Θ t + ε) < t := by
      conv_rhs => rw [← hG_Θ t]
      exact hG_strictAnti (by linarith)
    have hlt2 : t < G (Θ t - ε) := by
      conv_lhs => rw [← hG_Θ t]
      exact hG_strictAnti (by linarith)
    refine ⟨min (t - G (Θ t + ε)) (G (Θ t - ε) - t), lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2),
      fun {y} hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 : G (Θ t + ε) < G (Θ y) := by
      rw [hG_Θ y]; linarith [(abs_lt.mp hy).1, min_le_left (t - G (Θ t + ε)) (G (Θ t - ε) - t)]
    have h2 : G (Θ y) < G (Θ t - ε) := by
      rw [hG_Θ y]; linarith [(abs_lt.mp hy).2, min_le_right (t - G (Θ t + ε)) (G (Θ t - ε) - t)]
    exact abs_lt.mpr ⟨by linarith [hG_strictAnti.lt_iff_gt.mp h2],
      by linarith [hG_strictAnti.lt_iff_gt.mp h1]⟩
  have hΘ_deriv : ∀ t : ℝ, HasDerivAt Θ (-(g (Θ t))⁻¹) t := fun t ↦ by
    have hg_ne : g (Θ t) ≠ 0 := (lt_trans (by positivity) (hg_bounds (Θ t)).1).ne'
    simpa [inv_neg] using HasDerivAt.of_local_left_inverse (hΘ_cont t) (hG_deriv (Θ t))
      (neg_ne_zero.mpr hg_ne) (Eventually.of_forall hG_Θ)
  have hΘ_shift : ∀ t : ℝ, Θ (t + T_orb) = Θ t - 2 * Real.pi := fun t ↦ by
    conv_lhs => rw [← hG_Θ t, ← hG_shift (Θ t), hΘ_G]
  refine ⟨hT_bounds, Θ, hΘ_strictAnti, hΘ_0, hΘ_shift, fun t ↦ ?_⟩
  have hq := hasDerivAt_polarLevelPt_polarRadiusLift hr h4δ₂ hρ₂_le hconv hH hH_an hRc_prop
    (fun r' hr' θ ↦ ⟨(hRc_real r' hr' θ).1, (hRc_real r' hr' θ).2.1⟩) hρ_pos hρ_lt (Θ t)
  have hcomp : HasDerivAt (fun s ↦ polarLevelPt (polarRadiusLift Rc ρ (Θ s)) (Θ s))
      ((-(g (Θ t))⁻¹) • (-(g (Θ t)) •
        (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H
          (polarLevelPt (polarRadiusLift Rc ρ (Θ t)) (Θ t)))) t :=
    hq.scomp t (hΘ_deriv t)
  have hg_ne : g (Θ t) ≠ 0 := (lt_trans (by positivity) (hg_bounds (Θ t)).1).ne'
  rw [smul_smul, neg_mul_neg, inv_mul_cancel₀ hg_ne, one_smul] at hcomp
  refine ⟨hcomp, ?_, ?_⟩
  · dsimp only
    rw [hΘ_shift t]
    conv_rhs => rw [show Θ t = (Θ t - 2 * Real.pi) + 2 * Real.pi by ring,
      polarLevelPt_add_two_pi, polarRadiusLift_add_two_pi]
  · have hR_bd := polarRadiusLift_bounds_of_pos hρ₂_le hRc_an hRc0 hdR_bd hρ_pos hρ_lt (Θ t)
    have hs2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
    refine (norm_polarLevelPt_le (polarRadiusLift Rc ρ (Θ t)) (Θ t)).trans_lt ?_
    rw [abs_of_pos (by linarith [hR_bd.1])]
    nlinarith [hR_bd.2.1]

/-! ### 4. Taylor Coefficient Extraction and Main Equivalence -/

private lemma eq_zero_of_tsum_even_pow_eq_zero {a : ℕ → ℝ} {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hsum₁ : Summable fun d : ℕ ↦ a d * ρ₁ ^ (2 * (d + 2)))
    (hzero : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ → ∑' d : ℕ, a d * ρ ^ (2 * (d + 2)) = 0) :
    ∀ d : ℕ, a d = 0 := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum₁.tendsto_atTop_zero) 1 zero_lt_one
  let M : ℝ := 1 + ∑ d ∈ Finset.range N, |a d * ρ₁ ^ (2 * (d + 2))|
  have hM_pos : 0 < M := by positivity
  have hM_le : ∀ d : ℕ, |a d * ρ₁ ^ (2 * (d + 2))| ≤ M := fun d ↦ by
    by_cases hd : d < N
    · exact le_add_of_nonneg_of_le zero_le_one
        (Finset.single_le_sum (f := fun k ↦ |a k * ρ₁ ^ (2 * (k + 2))|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hd))
    · have h1 := hN d (Nat.le_of_not_lt hd)
      rw [Real.dist_eq, sub_zero] at h1
      linarith [Finset.sum_nonneg (s := Finset.range N)
        (f := fun k ↦ |a k * ρ₁ ^ (2 * (k + 2))|) fun _ _ ↦ abs_nonneg _]
  intro d₀
  induction d₀ using Nat.strong_induction_on with
  | ind d₀ ih =>
    by_contra ha
    have ha_pos : 0 < |a d₀| := abs_pos.mpr ha
    let C : ℝ := M / ρ₁ ^ (2 * (d₀ + 2))
    have hC_pos : 0 < C := by positivity
    let ρ : ℝ := min (ρ₁ / 2) (ρ₁ * Real.sqrt (|a d₀| / (2 * (C * (4 / 3) + 1))))
    have hρ_pos : 0 < ρ := lt_min (half_pos hρ₁) (mul_pos hρ₁ (Real.sqrt_pos.mpr (by positivity)))
    have hρ_lt : ρ < ρ₁ := (min_le_left _ _).trans_lt (half_lt_self hρ₁)
    have hmin_le : ρ ≤ ρ₁ / 2 := min_le_left _ _
    have hratio : ρ / ρ₁ ≤ 1 / 2 := (div_le_iff₀ hρ₁).mpr (by linarith)
    have hratio_sq : (ρ / ρ₁) ^ 2 ≤ 1 / 4 := by
      have : (0 : ℝ) ≤ ρ / ρ₁ := by positivity
      nlinarith
    have hsum_ρ_norm : Summable fun d : ℕ ↦ ‖a d * ρ ^ (2 * (d + 2))‖ := by
      have hgeom : Summable fun d : ℕ ↦ M * (1 / 4 : ℝ) ^ (d + 2) :=
        (((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_right
          ((1 / 4 : ℝ) ^ 2)).mul_left M).congr fun d ↦ by rw [pow_add]
      refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) hgeom
      have hrew : a d * ρ ^ (2 * (d + 2)) =
          (a d * ρ₁ ^ (2 * (d + 2))) * (ρ / ρ₁) ^ (2 * (d + 2)) := by
        rw [div_pow]; field_simp [hρ₁.ne']
      rw [Real.norm_eq_abs, hrew, abs_mul, abs_pow, abs_of_nonneg (div_nonneg hρ_pos.le hρ₁.le)]
      have hpow_le : (ρ / ρ₁) ^ (2 * (d + 2)) ≤ (1 / 4 : ℝ) ^ (d + 2) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hratio_sq (d + 2)
      exact mul_le_mul (hM_le d) hpow_le (by positivity) hM_pos.le
    have hsum_ρ : Summable fun d : ℕ ↦ a d * ρ ^ (2 * (d + 2)) := hsum_ρ_norm.of_norm
    have hsplit := hsum_ρ.sum_add_tsum_nat_add d₀
    have hpref : ∑ d ∈ Finset.range d₀, a d * ρ ^ (2 * (d + 2)) = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by rw [ih d (Finset.mem_range.mp hd), zero_mul]
    rw [hzero ρ hρ_pos hρ_lt, hpref, zero_add] at hsplit
    have hsum_shift : Summable fun m : ℕ ↦ a (m + d₀) * ρ ^ (2 * (m + d₀ + 2)) :=
      (summable_nat_add_iff d₀).mpr hsum_ρ
    have hsplit1 := hsum_shift.sum_add_tsum_nat_add 1
    rw [hsplit, Finset.sum_range_one, zero_add] at hsplit1
    have ha_eq : a d₀ = - ∑' m : ℕ, a (m + 1 + d₀) * ρ ^ (2 * (m + 1)) := by
      have hmul := congrArg (· * (ρ ^ (2 * (d₀ + 2)))⁻¹) hsplit1.symm
      rw [zero_mul, add_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hρ_pos.ne'), mul_one] at hmul
      have htsum_div : (∑' m : ℕ, a (m + 1 + d₀) * ρ ^ (2 * (m + 1 + d₀ + 2))) *
          (ρ ^ (2 * (d₀ + 2)))⁻¹ = ∑' m : ℕ, a (m + 1 + d₀) * ρ ^ (2 * (m + 1)) := by
        rw [← ((summable_nat_add_iff 1).mpr hsum_shift).tsum_mul_right]
        refine tsum_congr fun m ↦ ?_
        rw [show 2 * (m + 1 + d₀ + 2) = 2 * (m + 1) + 2 * (d₀ + 2) by ring, pow_add]
        field_simp [hρ_pos.ne']
      rw [htsum_div] at hmul
      exact eq_neg_of_add_eq_zero_left hmul.symm
    have htail_bound : ∀ m : ℕ,
        ‖a (m + 1 + d₀) * ρ ^ (2 * (m + 1))‖ ≤ C * (ρ / ρ₁) ^ 2 * (1 / 4 : ℝ) ^ m := fun m ↦ by
      have hrew : a (m + 1 + d₀) * ρ ^ (2 * (m + 1)) =
          ((a (m + 1 + d₀) * ρ₁ ^ (2 * (m + 1 + d₀ + 2))) / ρ₁ ^ (2 * (d₀ + 2))) *
            (ρ / ρ₁) ^ (2 * (m + 1)) := by
        rw [show 2 * (m + 1 + d₀ + 2) = 2 * (m + 1) + 2 * (d₀ + 2) by ring, pow_add, div_pow]
        field_simp [hρ₁.ne']
      rw [Real.norm_eq_abs, hrew, abs_mul, abs_div, abs_pow, abs_of_pos hρ₁, abs_pow,
        abs_of_nonneg (div_nonneg hρ_pos.le hρ₁.le)]
      have hc1 : |a (m + 1 + d₀) * ρ₁ ^ (2 * (m + 1 + d₀ + 2))| / ρ₁ ^ (2 * (d₀ + 2)) ≤ C := by
        dsimp only [C]; gcongr; exact hM_le _
      have hp1 : (ρ / ρ₁) ^ (2 * (m + 1)) ≤ (ρ / ρ₁) ^ 2 * (1 / 4 : ℝ) ^ m := by
        rw [show 2 * (m + 1) = 2 + 2 * m by ring, pow_add, pow_mul]; gcongr
      exact (mul_le_mul hc1 hp1 (by positivity) hC_pos.le).trans_eq (by ring)
    have hgeom_m : Summable fun m : ℕ ↦ C * (ρ / ρ₁) ^ 2 * (1 / 4 : ℝ) ^ m :=
      (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left _
    have hdiv_norm : Summable fun m : ℕ ↦ ‖a (m + 1 + d₀) * ρ ^ (2 * (m + 1))‖ :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_bound hgeom_m
    have hle_abs : |a d₀| ≤ C * (ρ / ρ₁) ^ 2 * (4 / 3) := by
      rw [ha_eq, abs_neg]
      calc
        ‖∑' m : ℕ, a (m + 1 + d₀) * ρ ^ (2 * (m + 1))‖
          ≤ ∑' m : ℕ, ‖a (m + 1 + d₀) * ρ ^ (2 * (m + 1))‖ := norm_tsum_le_tsum_norm hdiv_norm
        _ ≤ ∑' m : ℕ, C * (ρ / ρ₁) ^ 2 * (1 / 4 : ℝ) ^ m :=
            hdiv_norm.tsum_le_tsum htail_bound hgeom_m
        _ = C * (ρ / ρ₁) ^ 2 * ∑' m : ℕ, (1 / 4 : ℝ) ^ m := tsum_mul_left
        _ = C * (ρ / ρ₁) ^ 2 * (4 / 3) := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hρ_sq_le : (ρ / ρ₁) ^ 2 ≤ |a d₀| / (2 * (C * (4 / 3) + 1)) := by
      have h1 : ρ / ρ₁ ≤ Real.sqrt (|a d₀| / (2 * (C * (4 / 3) + 1))) :=
        (div_le_iff₀ hρ₁).mpr (by rw [mul_comm]; exact min_le_right _ _)
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (Real.sq_sqrt (by positivity))
    have hlt_abs : C * (ρ / ρ₁) ^ 2 * (4 / 3) < |a d₀| := by
      have hpos_den : 0 < C * (4 / 3) + 1 := by positivity
      calc
        C * (ρ / ρ₁) ^ 2 * (4 / 3)
          = (C * (4 / 3)) * (ρ / ρ₁) ^ 2 := by ring
        _ ≤ (C * (4 / 3)) * (|a d₀| / (2 * (C * (4 / 3) + 1))) := by gcongr
        _ < (C * (4 / 3) + 1) * (|a d₀| / (2 * (C * (4 / 3) + 1))) := by gcongr; linarith
        _ = |a d₀| / 2 := by field_simp [hpos_den.ne']
        _ < |a d₀| := half_lt_self ha_pos
    linarith

/-- **Analytic equivalence between local period-1 isochronicity and algebraic conditions.**
If `H : ℝ × ℝ → ℝ` agrees on `Metric.ball 0 r` (`r > 0`) with
`π (x ^ 2 + y ^ 2) + ∑_{|β| ≥ 3} c_β z^{β₁} z̄^{β₂}` for a convergent series `c`, then `H` is
locally isochronous with period `1` around `(0, 0)` if and only if `IsochronicityConditions c`. -/
theorem isIsochronousWithPeriod_one_iff_isochronicityConditions
    {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2) :
    IsIsochronousWithPeriod H 1 ↔ IsochronicityConditions c := by
  obtain ⟨Rc, ρ₀, δ₂, hρ₀, _, _, h4δ₂, _, hRc_prop, hRc0, hRc_real⟩ :=
    exists_complex_polar_radius_lift hr hconv hH
  obtain ⟨ρ₀', hρ₀', harea_an, _, harea_series⟩ := polar_action_area_series hr hconv hH
  have hconj := conj_coeff_eq_swap_of_real_series hr hconv hH
  obtain ⟨hH_an, hH_cd2, hH_fd0⟩ := exists_contDiffAt_two_of_convergent_series hr hconv hH
  have hRc_an : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Rc p.1 p.2) (ζ, w) := fun ζ hζ w hw ↦ (hRc_prop ζ hζ w hw).2.2.1
  obtain ⟨ρ₂, hρ₂, hρ₂_min, hdR_bd⟩ :=
    exists_radius_deriv_polarRadiusLift_bounds hρ₀ hρ₀' hRc_an hRc0
  have hρ₂_le_ρ₀ : ρ₂ ≤ ρ₀ := hρ₂_min.trans (min_le_left _ _)
  have hρ₂_le_ρ₀' : ρ₂ ≤ ρ₀' := hρ₂_min.trans (min_le_right _ _)
  have hRc_prop' : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      polarComplexCoord c (Rc ζ w) w = ζ ∧ AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Rc p.1 p.2) (ζ, w) :=
    fun ζ hζ w hw ↦ ⟨(hRc_prop ζ hζ w hw).2.1, (hRc_prop ζ hζ w hw).2.2.1⟩
  have hRc_real' : ∀ ρ : ℝ, |ρ| < ρ₀ → ∀ θ : ℝ,
      Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) =
        ((Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I))).re : ℂ) ∧
      |(Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I))).re| < δ₂ ∧
      polarRadius H ρ θ = (Rc (ρ : ℂ) (Complex.exp ((θ : ℂ) * Complex.I))).re :=
    fun r' hr' θ ↦ ⟨(hRc_real r' hr' θ).2.1, (hRc_real r' hr' θ).2.2.2.1,
      (hRc_real r' hr' θ).2.2.2.2⟩
  constructor
  · intro hiso
    obtain ⟨H_cut, K, hLip, δ_flow, hδ_flow, _, hH_cut_eq, hfix⟩ :=
      exists_flowOfLipschitz_eq_self_of_isIsochronousWithPeriod hH_cd2 hH_fd0 zero_le_one hiso
    obtain ⟨r_cut, hr_cut, hcut_ball⟩ := Metric.mem_nhds_iff.mp hH_cut_eq
    let symp := TauCeti.stdSymplecticForm (V := ℝ)
    have hv_eq : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r_cut,
        symp.hamiltonianVectorField H_cut p = symp.hamiltonianVectorField H p := fun p hp ↦
      symp.hamiltonianVectorField_congr_of_eventuallyEq
        (eventually_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq ↦ hcut_ball hq)
    let ρ₁ : ℝ := min ρ₂ (min δ_flow r_cut / 3)
    have hρ₁ : 0 < ρ₁ := lt_min hρ₂ (div_pos (lt_min hδ_flow hr_cut) (by norm_num))
    have hρ₁_le_ρ₂ : ρ₁ ≤ ρ₂ := min_le_left _ _
    have hderiv_eq : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ →
        deriv (polarActionArea H) ρ = 4 * Real.pi * ρ := fun ρ hρ_pos hρ_lt ↦ by
      have hρ_lt_ρ₂ : ρ < ρ₂ := hρ_lt.trans_le hρ₁_le_ρ₂
      obtain ⟨hT_bd, Θ, hΘ_anti, hΘ_0, hΘ_shift, hη_prop⟩ := exists_reparametrized_orbit
        hr h4δ₂ hρ₂_le_ρ₀ hconv hH hH_an hRc_prop' hRc0 hRc_real' hdR_bd hρ_pos hρ_lt_ρ₂ 0
      let T_orb : ℝ := deriv (polarActionArea H) ρ / (4 * Real.pi * ρ)
      let η : ℝ → ℝ × ℝ := fun t ↦ polarLevelPt (polarRadiusLift Rc ρ (Θ t)) (Θ t)
      have h3ρ_lt : 3 * ρ ≤ min δ_flow r_cut := by linarith [hρ_lt.le.trans (min_le_right _ _)]
      have hη_ball : ∀ t : ℝ, η t ∈ Metric.ball (0 : ℝ × ℝ) (min δ_flow r_cut) := fun t ↦ by
        rw [Metric.mem_ball, dist_zero_right]; exact (hη_prop t).2.2.trans_le h3ρ_lt
      have hη_deriv_cut : ∀ t : ℝ, HasDerivAt η (symp.hamiltonianVectorField H_cut (η t)) t :=
        fun t ↦ by
          have hmem := hη_ball t
          rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hmem
          rw [hv_eq (η t) (by simpa [Metric.mem_ball, dist_zero_right] using hmem.2)]
          exact (hη_prop t).1
      have hη1_flow := TauCeti.eq_flowOfLipschitz hLip hη_deriv_cut 1
      have hη0_mem : η 0 ∈ Metric.ball (0 : ℝ × ℝ) δ_flow := by
        have hmem := hη_ball 0
        rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hmem
        simpa [Metric.mem_ball, dist_zero_right] using hmem.1
      have hη1_eq : η 1 = η 0 := hη1_flow.trans (hfix (η 0) hη0_mem)
      let θ₁ : ℝ := Θ 1
      have hθ₁_neg : θ₁ < 0 := by rw [← hΘ_0]; exact hΘ_anti zero_lt_one
      have hR_pos : ∀ θ : ℝ, 0 < polarRadiusLift Rc ρ θ := fun θ ↦ by
        linarith [(polarRadiusLift_bounds_of_pos hρ₂_le_ρ₀ hRc_an hRc0 hdR_bd hρ_pos hρ_lt_ρ₂ θ).1]
      have hpt_eq : polarLevelPt (polarRadiusLift Rc ρ θ₁) θ₁ =
          polarLevelPt (polarRadiusLift Rc ρ 0) 0 := by simpa [η, θ₁, hΘ_0] using hη1_eq
      have hR_sq_eq : polarRadiusLift Rc ρ θ₁ ^ 2 = polarRadiusLift Rc ρ 0 ^ 2 := by
        have hc1 := congrArg Prod.fst hpt_eq
        have hc2 := congrArg Prod.snd hpt_eq
        dsimp only [polarLevelPt] at hc1 hc2
        simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at hc1 hc2
        have hsum : (Real.sqrt 2 * polarRadiusLift Rc ρ θ₁ * Real.cos θ₁) ^ 2 +
            (Real.sqrt 2 * polarRadiusLift Rc ρ θ₁ * Real.sin θ₁) ^ 2 =
            (Real.sqrt 2 * polarRadiusLift Rc ρ 0) ^ 2 + 0 ^ 2 := by rw [hc1, hc2]
        have hLHS : (Real.sqrt 2 * polarRadiusLift Rc ρ θ₁ * Real.cos θ₁) ^ 2 +
            (Real.sqrt 2 * polarRadiusLift Rc ρ θ₁ * Real.sin θ₁) ^ 2 =
            2 * polarRadiusLift Rc ρ θ₁ ^ 2 := by
          calc
            _ = Real.sqrt 2 ^ 2 * polarRadiusLift Rc ρ θ₁ ^ 2 *
                (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) := by ring
            _ = 2 * polarRadiusLift Rc ρ θ₁ ^ 2 := by
              rw [Real.sq_sqrt zero_le_two, Real.cos_sq_add_sin_sq]; ring
        have hRHS : (Real.sqrt 2 * polarRadiusLift Rc ρ 0) ^ 2 + 0 ^ 2 =
            2 * polarRadiusLift Rc ρ 0 ^ 2 := by
          calc
            _ = Real.sqrt 2 ^ 2 * polarRadiusLift Rc ρ 0 ^ 2 := by ring
            _ = 2 * polarRadiusLift Rc ρ 0 ^ 2 := by rw [Real.sq_sqrt zero_le_two]
        linarith
      have hR_eq : polarRadiusLift Rc ρ θ₁ = polarRadiusLift Rc ρ 0 :=
        (sq_eq_sq₀ (hR_pos θ₁).le (hR_pos 0).le).mp hR_sq_eq
      have hcos1 : Real.cos θ₁ = 1 := by
        have hc1 := congrArg Prod.fst hpt_eq
        dsimp only [polarLevelPt] at hc1
        rw [Real.cos_zero, mul_one, hR_eq] at hc1
        exact mul_left_cancel₀ (mul_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne' (hR_pos 0).ne')
          (by linarith)
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff θ₁).mp hcos1
      have hn_neg : n < 0 := by
        by_contra! hn0
        have hn_cast : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
        linarith [mul_nonneg hn_cast Real.two_pi_pos.le]
      let m : ℕ := Int.natAbs n
      have hm_pos : 1 ≤ m := by omega
      have hn_eq : (n : ℝ) = -(m : ℝ) := by
        have : n = -(m : ℤ) := by omega
        rw [this]; push_cast; rfl
      have hΘ_mul : ∀ k : ℕ, Θ ((k : ℝ) * T_orb) = -((k : ℝ) * (2 * Real.pi)) := fun k ↦ by
        induction k with
        | zero => simp [hΘ_0]
        | succ k ihk => rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hΘ_shift, ihk]; ring
      have hΘ_m : Θ ((m : ℝ) * T_orb) = Θ 1 := by
        rw [hΘ_mul m]
        change -((m : ℝ) * (2 * Real.pi)) = θ₁
        rw [← hn, hn_eq]; ring
      have hmT : (m : ℝ) * T_orb = 1 := hΘ_anti.injective hΘ_m
      have hm_eq1 : m = 1 := by
        by_contra hm_ne
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast show 2 ≤ m by omega
        linarith [show 1 < (m : ℝ) * T_orb by nlinarith [hT_bd.1]]
      rw [hm_eq1, Nat.cast_one, one_mul] at hmT
      exact (div_eq_one_iff_eq (by positivity : (4 * Real.pi * ρ) ≠ 0)).mp hmT
    have hA0 : polarActionArea H 0 = 0 := by
      rw [polarActionArea_apply]
      have hz : ∀ θ : ℝ, polarRadius H 0 θ ^ 2 = 0 := fun θ ↦ by
        rw [(hRc_real 0 (by simpa using hρ₀) θ).2.2.2.2]
        have hw_mem : Complex.exp ((θ : ℂ) * Complex.I) ∈
            {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5} := by
          rw [Set.mem_ofPred_eq, Complex.norm_exp_ofReal_mul_I]; constructor <;> norm_num
        simp [(hRc0 _ hw_mem).1]
      simp_rw [hz]
      simp
    have hA_eq : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ → polarActionArea H ρ = 2 * Real.pi * ρ ^ 2 :=
      fun ρ hρ_pos hρ_lt ↦ by
      let f : ℝ → ℝ := fun x ↦ polarActionArea H x - 2 * Real.pi * x ^ 2
      have hf_cont : ContinuousOn f (Icc 0 ρ) := fun x hx ↦ by
        have hx_ball : x ∈ Metric.ball (0 : ℝ) ρ₀' := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
          exact (hx.2.trans_lt hρ_lt).trans_le (hρ₁_le_ρ₂.trans hρ₂_le_ρ₀')
        exact ((harea_an x hx_ball).continuousAt.sub
          ((continuous_const.mul (continuous_id.pow 2)).continuousAt)).continuousWithinAt
      have hf_deriv : ∀ x ∈ Ioo 0 ρ, HasDerivAt f 0 x := fun x hx ↦ by
        have hx_ball : x ∈ Metric.ball (0 : ℝ) ρ₀' := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
          exact (hx.2.trans hρ_lt).trans_le (hρ₁_le_ρ₂.trans hρ₂_le_ρ₀')
        have hAd : HasDerivAt (polarActionArea H) (4 * Real.pi * x) x := by
          have hd := (harea_an x hx_ball).differentiableAt.hasDerivAt
          rwa [hderiv_eq x hx.1 (hx.2.trans hρ_lt)] at hd
        have h2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t ^ 2) (4 * Real.pi * x) x :=
          ((hasDerivAt_pow 2 x).const_mul (2 * Real.pi)).congr_deriv
            (show 2 * Real.pi * ((2 : ℕ) * x ^ (2 - 1)) = 4 * Real.pi * x by ring)
        exact (hAd.sub h2).congr_deriv (sub_self _)
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hρ_pos hf_cont hf_deriv
      have hf0 : f 0 = 0 := by
        change polarActionArea H 0 - 2 * Real.pi * 0 ^ 2 = 0
        rw [hA0]; ring
      rw [hf0, sub_zero, sub_zero, eq_div_iff hρ_pos.ne'] at hslope
      exact sub_eq_zero.mp (by linarith)
    let a : ℕ → ℝ := fun d ↦
      (∑ s ∈ Finset.Icc 1 (2 * (d + 1)),
        isochronicityCoeff (d + 1) s * sigmaSum c (d + 1) s).re
    have hρ₁_half : 0 < ρ₁ / 2 := half_pos hρ₁
    have hρ₁_half_lt : ρ₁ / 2 < ρ₀' :=
      (half_lt_self hρ₁).trans_le (hρ₁_le_ρ₂.trans hρ₂_le_ρ₀')
    have hsum_half := (harea_series (ρ₁ / 2)
      (by rw [abs_of_pos hρ₁_half]; exact hρ₁_half_lt)).1
    have htsum_zero : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ / 2 → ∑' d : ℕ, a d * ρ ^ (2 * (d + 2)) = 0 :=
      fun ρ hρ_pos hρ_lt ↦ by
      have hρ_lt_ρ₁ : ρ < ρ₁ := hρ_lt.trans (half_lt_self hρ₁)
      have hρ_lt_ρ₀' : ρ < ρ₀' := hρ_lt_ρ₁.trans_le (hρ₁_le_ρ₂.trans hρ₂_le_ρ₀')
      have hs := (harea_series ρ (by rw [abs_of_pos hρ_pos]; exact hρ_lt_ρ₀')).2
      rw [hA_eq ρ hρ_pos hρ_lt_ρ₁] at hs
      have h0 : 2 * Real.pi * ∑' d : ℕ, a d * ρ ^ (2 * (d + 2)) = 0 := by
        dsimp only [a]; linarith [hs]
      exact (mul_eq_zero.mp h0).resolve_left Real.two_pi_pos.ne'
    have ha_zero := eq_zero_of_tsum_even_pow_eq_zero hρ₁_half hsum_half htsum_zero
    rw [isochronicityConditions_iff]
    intro d hd
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by lia⟩
    have him0 : (∑ s ∈ Finset.Icc 1 (2 * (d' + 1)),
        isochronicityCoeff (d' + 1) s * sigmaSum c (d' + 1) s).im = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hc_im : (isochronicityCoeff (d' + 1) s).im = 0 := by
        rw [isochronicityCoeff_apply]
        have him1 : ((-1 : ℂ) ^ (s - 1)).im = 0 := by
          rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_im]
        have hnum : (((-1 : ℂ) ^ (s - 1)) * ((Nat.factorial (d' + 1 + s) : ℕ) : ℂ)).im = 0 := by
          rw [← Complex.ofReal_natCast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            him1, mul_zero, zero_mul, add_zero]
        have hden : (((Nat.factorial s * Nat.factorial (d' + 1 + 1) : ℕ) : ℂ)) =
            (((Nat.factorial s * Nat.factorial (d' + 1 + 1) : ℕ) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hden, Complex.div_ofReal_im, hnum, zero_div]
      rw [Complex.mul_im, hc_im, sigmaSum_im_eq_zero hconj (d' + 1) s, mul_zero, zero_mul, add_zero]
    exact Complex.ext (ha_zero d') him0
  · intro hc_iso
    have hA_eq : ∀ ρ : ℝ, |ρ| < ρ₀' → polarActionArea H ρ = 2 * Real.pi * ρ ^ 2 := fun ρ hρ ↦ by
      have hs := (harea_series ρ hρ).2
      have hzero : ∀ d : ℕ, (∑ s ∈ Finset.Icc 1 (2 * (d + 1)),
          isochronicityCoeff (d + 1) s * sigmaSum c (d + 1) s).re * ρ ^ (2 * (d + 2)) = 0 :=
        fun d ↦ by rw [isochronicityConditions_iff.mp hc_iso (d + 1) (by lia), Complex.zero_re,
          zero_mul]
      rw [hs]; simp_rw [hzero]; simp
    have hT_one : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₂ →
        deriv (polarActionArea H) ρ / (4 * Real.pi * ρ) = 1 := fun ρ hρ_pos hρ_lt ↦ by
      have hρ_ρ₀' : ρ < ρ₀' := hρ_lt.trans_le hρ₂_le_ρ₀'
      have hev : polarActionArea H =ᶠ[𝓝 ρ] fun x ↦ 2 * Real.pi * x ^ 2 := by
        filter_upwards [Metric.ball_mem_nhds ρ (sub_pos.mpr hρ_ρ₀')] with x hx
        have hx_lt : |x| < ρ₀' := by
          have hdist : |x - ρ| < ρ₀' - ρ := by simpa [Real.dist_eq] using hx
          have h1 : |x| - |ρ| ≤ |x - ρ| := abs_sub_abs_le_abs_sub x ρ
          rw [abs_of_pos hρ_pos] at h1; linarith
        exact hA_eq x hx_lt
      have h2ρ : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x ^ 2) (4 * Real.pi * ρ) ρ :=
        ((hasDerivAt_pow 2 ρ).const_mul (2 * Real.pi)).congr_deriv
          (show 2 * Real.pi * ((2 : ℕ) * ρ ^ (2 - 1)) = 4 * Real.pi * ρ by ring)
      have hd : HasDerivAt (polarActionArea H) (4 * Real.pi * ρ) ρ :=
        h2ρ.congr_of_eventuallyEq hev
      rw [hd.deriv]
      exact div_self (by positivity)
    obtain ⟨r_ray, hr_ray, hmono⟩ := strictMonoOn_H_polarLevelPt hr hconv hH
    obtain ⟨r_H, hr_H, _, hH_bd⟩ := H_bounds_near_zero hr hconv hH
    let r_iso : ℝ := min r_H (min (ρ₂ / 2) (r_ray / 3))
    refine ⟨r_iso, lt_min hr_H (lt_min (half_pos hρ₂) (by positivity)), fun p hp ↦ ?_⟩
    by_cases hp0 : p = 0
    · subst hp0
      refine ⟨fun _ ↦ 0, rfl, fun t ↦ ?_, fun _ ↦ rfl⟩
      have hv0 : (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H 0 = 0 :=
        (TauCeti.SymplecticForm.hamiltonianVectorField_eq_zero_iff _ H 0).mpr hH_fd0
      rw [hv0]
      exact hasDerivAt_const t (0 : ℝ × ℝ)
    · have hp_norm : ‖p‖ < r_iso := by simpa [Metric.mem_ball, dist_zero_right] using hp
      obtain ⟨hH_lo, hH_hi⟩ := hH_bd p (Metric.ball_subset_ball (min_le_left _ _) hp)
      have hp_sq_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
        by_contra! hle
        exact hp0 (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))
          (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])))
      have hHp_pos : 0 < H p := lt_of_lt_of_le (mul_pos (half_pos Real.pi_pos) hp_sq_pos) hH_lo
      let ρ : ℝ := Real.sqrt (H p / (2 * Real.pi))
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (div_pos hHp_pos Real.two_pi_pos)
      have hρ_sq : 2 * Real.pi * ρ ^ 2 = H p := by
        rw [Real.sq_sqrt (div_nonneg hHp_pos.le Real.two_pi_pos.le)]
        field_simp [Real.two_pi_pos.ne']
      have hρ_lt_2norm : ρ < 2 * ‖p‖ := by
        have hsq : ρ ^ 2 < (2 * ‖p‖) ^ 2 := by
          rw [Real.sq_sqrt (div_nonneg hHp_pos.le Real.two_pi_pos.le)]
          have h1 : H p / (2 * Real.pi) ≤ (3 / 2 : ℝ) * ‖p‖ ^ 2 := by
            rw [div_le_iff₀ Real.two_pi_pos]
            exact hH_hi.trans_eq (by ring)
          nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hp0)]
        exact (sq_lt_sq₀ hρ_pos.le (by positivity)).mp hsq
      have hρ_lt_ρ₂ : ρ < ρ₂ := by
        linarith [hp_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
      let R' : ℝ := Real.sqrt ((p.1 ^ 2 + p.2 ^ 2) / 2)
      let θ₀ : ℝ := Complex.arg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
      obtain ⟨hR'_nn, hR'_le_norm, hpt_p⟩ := polarLevelPt_arg_eq p
      have hp_ray : ‖p‖ < r_ray / 3 :=
        hp_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hR'_lt_ray : R' < r_ray := by linarith [hr_ray]
      have hb := polarRadiusLift_bounds_of_pos hρ₂_le_ρ₀ hRc_an hRc0 hdR_bd hρ_pos hρ_lt_ρ₂ θ₀
      have hR_lt_ray : polarRadiusLift Rc ρ θ₀ < r_ray := by linarith [hb.2.1]
      have hR_nn : 0 ≤ polarRadiusLift Rc ρ θ₀ := by linarith [hb.1]
      have hρ_ρ₀ : |ρ| < ρ₀ := by rw [abs_of_pos hρ_pos]; exact hρ_lt_ρ₂.trans_le hρ₂_le_ρ₀
      have hH_R : H (polarLevelPt (polarRadiusLift Rc ρ θ₀) θ₀) = 2 * Real.pi * ρ ^ 2 :=
        (H_polarLevelPt_polarRadiusLift_eq hr h4δ₂ hconv hH
          (fun ζ hζ w hw ↦ (hRc_prop ζ hζ w hw).2.1)
          (fun r' hr' θ ↦ ⟨(hRc_real r' hr' θ).2.1, (hRc_real r' hr' θ).2.2.2.1⟩)
          hρ_ρ₀ θ₀).2
      have hR_eq : R' = polarRadiusLift Rc ρ θ₀ :=
        (hmono θ₀).injOn ⟨hR'_nn, hR'_lt_ray⟩ ⟨hR_nn, hR_lt_ray⟩ (by rw [hpt_p, hH_R, hρ_sq])
      have hp_eq : polarLevelPt (polarRadiusLift Rc ρ θ₀) θ₀ = p := by rw [← hR_eq, hpt_p]
      obtain ⟨_, Θ, _, hΘ_0, _, hη_prop⟩ := exists_reparametrized_orbit
        hr h4δ₂ hρ₂_le_ρ₀ hconv hH hH_an hRc_prop' hRc0 hRc_real' hdR_bd hρ_pos hρ_lt_ρ₂ θ₀
      let η : ℝ → ℝ × ℝ := fun t ↦ polarLevelPt (polarRadiusLift Rc ρ (Θ t)) (Θ t)
      refine ⟨η, ?_, fun t ↦ (hη_prop t).1, fun t ↦ ?_⟩
      · change polarLevelPt (polarRadiusLift Rc ρ (Θ 0)) (Θ 0) = p; rw [hΘ_0, hp_eq]
      · simpa [η, hT_one ρ hρ_pos hρ_lt_ρ₂] using (hη_prop t).2.1

end Papers.arxiv_2112_15063

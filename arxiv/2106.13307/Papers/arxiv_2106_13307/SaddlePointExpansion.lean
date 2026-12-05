module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13307.SaddlePointJacobian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Principal Eigenfunction Duhamel Saddle-Point Expansion

Formalizes joint continuity of the transition coefficients `γ₁` and `γ₂` (`\label{ga1}`,
`\label{ga2}`) and the uniform saddle-point asymptotic expansion (`\label{AC}`) of the
principal-eigenmode Duhamel integral `A` from Section 2 (`main.tex` lines 673–825) of Koralov and
Vainberg, *Global Limit Theorem for Parabolic Equations with a Potential* (`arXiv:2106.13307`).

## Main declarations
* `continuous_gamma1Coeff`, `continuousOn_gamma2Coeff`: joint continuity of `gamma1Coeff` and
  `gamma2Coeff` across the critical cone `θ = √(2λ₀)`.
* `saddlePoint_duhamel_asymptotic`: uniform two-term asymptotic expansion (`\label{AC}`) in any
  transition sector `0 < eps1 ≤ velocityParam t (x - y) ≤ eps0⁻¹` as `‖x‖ → ∞`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace MeasureTheory Real Set
open scoped ContDiff Nat RealInnerProductSpace Topology

/-! ### Part 1: Joint Continuity of `gamma1Coeff` and `gamma2Coeff` -/

private lemma dslope_hSaddle_lipschitz_Icc (d : ℕ) {lam0 : ℝ} (hlam : 0 < lam0) (K : ℝ)
    (_hK : 0 ≤ K) :
    ∃ L > 0, ∀ l1 ∈ Icc (-K) K, ∀ l2 ∈ Icc (-K) K,
      |dslope (hSaddle d lam0) 0 l1 - dslope (hSaddle d lam0) 0 l2| ≤ L * |l1 - l2| := by
  have hh2 : ContDiff ℝ 2 (hSaddle d lam0) := (contDiff_hSaddle d hlam).of_le (by simp)
  have hd1 : ContDiff ℝ 1 (deriv (hSaddle d lam0)) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hh2 |>.2.2
  have hd2_cont : Continuous (deriv (deriv (hSaddle d lam0))) :=
    (contDiff_succ_iff_deriv (n := 0)).mp hd1 |>.2.2.continuous
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd2_cont.continuousOn (s := Icc (-K) K))
  let L := max M0 0 + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hlip1 : ∀ a ∈ Icc (-K) K, ∀ b ∈ Icc (-K) K,
      |deriv (hSaddle d lam0) a - deriv (hSaddle d lam0) b| ≤ L * |a - b| := fun a ha b hb => by
    simpa [Real.norm_eq_abs] using (convex_Icc (-K) K).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hd1.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt)
      (fun x hx => (hM0 x hx).trans ((le_max_left M0 0).trans (by dsimp [L]; linarith))) hb ha
  have hc : ∀ l, IntervalIntegrable (fun s => deriv (hSaddle d lam0) (s * l)) volume 0 1 :=
    fun l => (hd1.continuous.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  have hds_int : ∀ l, dslope (hSaddle d lam0) 0 l =
      ∫ s in (0 : ℝ)..1, deriv (hSaddle d lam0) (s * l) := fun l => by
    by_cases hl : l = 0
    · subst hl; simp
    · have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt
          (fun u => (hSaddle d lam0 (u * l) - hSaddle d lam0 0) / l)
          (deriv (hSaddle d lam0) (s * l)) s := fun s _ =>
        ((((hh2.differentiable two_ne_zero (s * l)).hasDerivAt.comp s
          ((hasDerivAt_id s).mul_const l)).sub_const _).div_const l).congr_deriv (by field_simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc l), one_mul, zero_mul, sub_self,
        zero_div, sub_zero, dslope_of_ne _ hl, slope_def_field, sub_zero]
  refine ⟨L, hL_pos, fun l1 hl1 l2 hl2 => ?_⟩
  rw [hds_int l1, hds_int l2, ← intervalIntegral.integral_sub (hc l1) (hc l2),
    intervalIntegral.integral_of_le zero_le_one]
  calc |∫ s in Ioc (0 : ℝ) 1,
        (deriv (hSaddle d lam0) (s * l1) - deriv (hSaddle d lam0) (s * l2))|
      ≤ ∫ s in Ioc (0 : ℝ) 1, L * |l1 - l2| := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs]
        calc |deriv (hSaddle d lam0) (s * l1) - deriv (hSaddle d lam0) (s * l2)|
            ≤ L * |s * l1 - s * l2| := hlip1 _ ⟨by nlinarith [hs.1, hs.2, hl1.1],
              by nlinarith [hs.1, hs.2, hl1.2]⟩ _ ⟨by nlinarith [hs.1, hs.2, hl2.1],
              by nlinarith [hs.1, hs.2, hl2.2]⟩
          _ = L * (s * |l1 - l2|) := by rw [← mul_sub, abs_mul, abs_of_pos hs.1]
          _ ≤ L * (1 * |l1 - l2|) := by gcongr; exact hs.2
          _ = L * |l1 - l2| := by ring
    _ = L * |l1 - l2| := by simp [measureReal_def, Real.volume_Ioc]

private lemma aestronglyMeasurable_mul_of_supp {d : ℕ} {R : ℝ}
    {v ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    (hv_supp : ∀ z, R < ‖z‖ → v z = 0) (hψ : ContinuousOn ψ (Metric.closedBall 0 R)) :
    AEStronglyMeasurable (fun z => v z * ψ z) volume := by
  have heq : (fun z => v z * ψ z) =
      (Metric.closedBall 0 R).indicator (fun z => v z * ψ z) := by
    ext z; by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · simp [hz]
    · simp [hz, hv_supp z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)]
  rw [heq, aestronglyMeasurable_indicator_iff measurableSet_closedBall]
  exact hv.aestronglyMeasurable.restrict.mul (hψ.aestronglyMeasurable measurableSet_closedBall)

private lemma continuous_integral_compact_mul {d : ℕ} {P : Type*} [MetricSpace P] [ProperSpace P]
    {R M : ℝ} {v ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hψ : ContinuousOn ψ (Metric.closedBall 0 R))
    {F : P → EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun p => ∫ z, F p z * v z * ψ z) := by
  rw [continuous_iff_continuousAt]; intro p0
  obtain ⟨Mψ0, hMψ0⟩ := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    |>.exists_bound_of_continuousOn hψ
  obtain ⟨KF0, hKF0⟩ := (isCompact_closedBall p0 1 |>.prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R)).exists_bound_of_continuousOn
    hF.continuousOn
  let Mψ := max Mψ0 0; let Mv := max M 0; let KF := max KF0 0
  have hMψ_nn : 0 ≤ Mψ := le_max_right _ _
  have hMv_nn : 0 ≤ Mv := le_max_right _ _
  have hKF_nn : 0 ≤ KF := le_max_right _ _
  let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Metric.closedBall 0 R).indicator fun _ => KF * Mv * Mψ
  have hvψ_aesm := aestronglyMeasurable_mul_of_supp hv hv_supp hψ
  refine (MeasureTheory.continuousOn_of_dominated
    (F := fun p z => F p z * v z * ψ z) (s := Metric.closedBall p0 1) (bound := bound)
    (fun p _ => ((hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
      hvψ_aesm).congr (ae_of_all _ fun z => by dsimp [Function.uncurry]; ring))
    (fun p hp => ae_of_all _ fun z => ?_)
    ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall)
    (ae_of_all _ fun z =>
      (((hF.comp (continuous_id.prodMk continuous_const)).mul continuous_const).mul
        continuous_const).continuousOn)).continuousAt
    (Metric.closedBall_mem_nhds p0 zero_lt_one)
  by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  · dsimp only [bound]
    rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul
      (le_trans (by simpa [Real.norm_eq_abs] using hKF0 (p, z) ⟨hp, hz⟩) (le_max_left _ _))
      ((hvM z).trans (le_max_left _ _)) (abs_nonneg _) hKF_nn)
      (le_trans (by simpa [Real.norm_eq_abs] using hMψ0 z hz) (le_max_left _ _))
      (abs_nonneg _) (mul_nonneg hKF_nn hMv_nn)
  · simp [bound, hz, hv_supp z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)]

/-- Joint continuity of `gamma1Coeff` (`\label{ga1}`). -/
theorem continuous_gamma1Coeff {d : ℕ} {lam0 R M : ℝ}
    {v ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hψ : ContinuousOn ψ (Metric.closedBall 0 R)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      gamma1Coeff d lam0 v ψ p.1 p.2.1 p.2.2) := by
  have hF : Continuous (Function.uncurry
      (fun (p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
           (z : EuclideanSpace ℝ (Fin d)) =>
        Real.exp (Real.sqrt (2 * lam0) * ⟪p.2.1, z⟫_ℝ) *
          bTransition lam0 p.1 p.2.1 p.2.2 z)) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_fst.snd.fst.inner continuous_snd))).mul
      ((continuous_bTransition (d := d) lam0).comp
        (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
          (continuous_fst.snd.snd.prodMk continuous_snd))))
  have hint := continuous_integral_compact_mul hv hvM hv_supp hψ hF
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      gamma1Coeff d lam0 v ψ p.1 p.2.1 p.2.2) = fun p =>
      (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) * hConeZero d lam0 *
        ∫ z, Real.exp (Real.sqrt (2 * lam0) * ⟪p.2.1, z⟫_ℝ) *
          bTransition lam0 p.1 p.2.1 p.2.2 z * v z * ψ z from
    funext fun p => gamma1Coeff_def d lam0 v ψ p.1 p.2.1 p.2.2]
  exact continuous_const.mul hint

/-- Joint continuity of `gamma2Coeff` on `{θ > 0} × E × closedBall 0 R` (`\label{ga2}`). -/
theorem continuousOn_gamma2Coeff {d : ℕ} {lam0 R M : ℝ} (hlam : 0 < lam0)
    {v ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hψ : ContinuousOn ψ (Metric.closedBall 0 R)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      gamma2Coeff d lam0 v ψ p.1 p.2.1 p.2.2)
      {p | 0 < p.1 ∧ p.2.2 ∈ Metric.closedBall 0 R} := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | 0 < p.1 ∧ p.2.2 ∈ Metric.closedBall 0 R}
  have hF : Continuous (Function.uncurry
      (fun (p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
           (z : EuclideanSpace ℝ (Fin d)) =>
        Real.exp (-p.1 * ⟪p.2.1, p.2.2 - z⟫_ℝ))) :=
    Real.continuous_exp.comp ((continuous_fst.fst.neg).mul
      (continuous_fst.snd.fst.inner (continuous_fst.snd.snd.sub continuous_snd)))
  have hint := continuous_integral_compact_mul hv hvM hv_supp hψ hF
  have hh1 : ContDiff ℝ 1 (hSaddle d lam0) := (contDiff_hSaddle d hlam).of_le (by simp)
  have hds_cont : ContinuousOn (dslope (hSaddle d lam0) 0) univ :=
    (continuousOn_dslope univ_mem).mpr
      ⟨hh1.continuous.continuousOn, hh1.differentiable one_ne_zero 0⟩
  have hg_cont : ContinuousOn (gCone lam0) (Ioi 0) :=
    (continuousOn_const.sub continuousOn_id).div
      ((continuous_const.mul continuous_id).sqrt.continuousOn) fun θ hθ =>
        (Real.sqrt_pos.mpr (mul_pos zero_lt_two hθ)).ne'
  have hc1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ψ p.2.2) S := hψ.comp continuous_snd.snd.continuousOn fun _ hp => hp.2
  have hc2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      p.1 ^ (-(d : ℝ) / 2)) S :=
    continuous_fst.continuousOn.rpow_const fun _ hp => Or.inl hp.1.ne'
  have hgS : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      gCone lam0 p.1) S := hg_cont.comp continuous_fst.continuousOn fun _ hp => hp.1
  have hc3 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      -(dslope (hSaddle d lam0) 0 (gCone lam0 p.1)) / 2) S :=
    ((hds_cont.comp hgS (mapsTo_univ _ _)).neg).div_const 2
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      gamma2Coeff d lam0 v ψ p.1 p.2.1 p.2.2) = fun p =>
      ψ p.2.2 * p.1 ^ (-(d : ℝ) / 2) * (-(dslope (hSaddle d lam0) 0 (gCone lam0 p.1)) / 2) *
        ∫ z, Real.exp (-p.1 * ⟪p.2.1, p.2.2 - z⟫_ℝ) * v z * ψ z from
    funext fun p => gamma2Coeff_def d lam0 v ψ p.1 p.2.1 p.2.2]
  exact ((hc1.mul hc2).mul hc3).mul hint.continuousOn

/-! ### Part 2: Perturbation Estimates and Uniform Expansion (`\label{AC}`) -/

private lemma abs_exp_sub_one_le {a K : ℝ} (hK : 0 ≤ K) (ha : |a| ≤ K) :
    |Real.exp a - 1| ≤ Real.exp K * |a| := by
  simpa [Real.exp_zero, Real.norm_eq_abs] using
    (convex_Icc (-K) K).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_of_nonneg (Real.exp_pos x).le]; exact Real.exp_le_exp.mpr hx.2)
      ⟨by linarith, hK⟩ (abs_le.mp ha)

private lemma abs_rpow_sub_one_le {r p : ℝ} (hr : 1 / 2 ≤ r) (hr2 : r ≤ 2) :
    |r ^ p - 1| ≤ |p| * (2 : ℝ) ^ (|p| + 1) * |r - 1| := by
  have h1_mem : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hr_mem : r ∈ Icc (1 / 2 : ℝ) 2 := ⟨hr, hr2⟩
  have hmvt := (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => u ^ p) (f' := fun u : ℝ => p * u ^ (p - 1))
    (fun u hu => (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hu.1]))).hasDerivWithinAt)
    (fun u hu => by
      have hu_pos : 0 < u := by linarith [hu.1]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
      have hbd : u ^ (p - 1) ≤ (2 : ℝ) ^ (|p| + 1) := by
        rcases le_or_gt 0 (p - 1) with hp | hp
        · exact (Real.rpow_le_rpow hu_pos.le hu.2 hp).trans
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [le_abs_self p]))
        · rw [show p - 1 = -(1 - p) by ring, Real.rpow_neg hu_pos.le, ← Real.inv_rpow hu_pos.le]
          exact (Real.rpow_le_rpow (inv_pos.mpr hu_pos).le
            ((inv_le_comm₀ hu_pos zero_lt_two).mpr (by linarith [hu.1])) (by linarith)).trans
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [neg_le_abs p]))
      exact mul_le_mul_of_nonneg_left hbd (abs_nonneg p))
    h1_mem hr_mem
  simpa [Real.one_rpow, Real.norm_eq_abs] using hmvt

private def millsG (w : ℝ) : ℝ :=
  (1 + TauCeti.Real.erf w) * Real.sqrt Real.pi * (-w) * Real.exp (w ^ 2)

private lemma millsG_bounds_and_lip {w1 w2 : ℝ} (hw1 : w1 ≤ -1) (hw2 : w2 ≤ -1) :
    1 / 2 ≤ millsG w1 ∧ millsG w1 ≤ 1 ∧ 1 / 2 ≤ millsG w2 ∧ millsG w2 ≤ 1 ∧
      |millsG w1 - millsG w2| ≤ 4 * millsG w2 * |w1 - w2| := by
  have hbd : ∀ w ≤ (-1 : ℝ),
      1 / 2 ≤ millsG w ∧ millsG w ≤ 1 ∧ 1 - millsG w ≤ 1 / (2 * w ^ 2) := by
    intro w hw; have hw_neg : w < 0 := by linarith
    have hpos : 0 < Real.sqrt Real.pi * (-w) * Real.exp (w ^ 2) := by
      have : 0 < -w := by linarith
      positivity
    have hub := mul_le_mul_of_nonneg_right (one_add_erf_le_tail hw_neg) hpos.le
    have hlb := mul_le_mul_of_nonneg_right (tail_lower_le_one_add_erf hw_neg) hpos.le
    rw [abs_of_neg hw_neg] at hub hlb
    have hcancel : (Real.sqrt Real.pi * -w)⁻¹ * Real.exp (-w ^ 2) *
        (Real.sqrt Real.pi * -w * Real.exp (w ^ 2)) = 1 := by
      have := (Real.sqrt_pos.mpr Real.pi_pos).ne'; have : w ≠ 0 := hw_neg.ne
      rw [Real.exp_neg]; field_simp
    have hmg : (1 + TauCeti.Real.erf w) * (Real.sqrt Real.pi * -w * Real.exp (w ^ 2)) =
        millsG w := by dsimp [millsG]; ring
    rw [hmg, hcancel] at hub
    rw [hmg, mul_assoc, mul_assoc, ← mul_assoc _ (Real.exp (-w ^ 2)), hcancel, mul_one] at hlb
    have hhalf : 1 / (2 * w ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos zero_lt_two (sq_pos_of_neg hw_neg)) zero_lt_two]; nlinarith
    exact ⟨by linarith, hub, by linarith⟩
  have hderiv : ∀ w ∈ Iic (-1 : ℝ),
      HasDerivAt millsG (millsG w / w - 2 * w * (1 - millsG w)) w ∧
      |millsG w / w - 2 * w * (1 - millsG w)| ≤ 2 := fun w hw => by
    have hw_le : w ≤ -1 := hw; obtain ⟨hlb, hub, h1m⟩ := hbd w hw_le
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hd1 : HasDerivAt (fun x => (1 + TauCeti.Real.erf x) * Real.sqrt Real.pi)
        (2 * Real.exp (-w ^ 2)) w :=
      (((TauCeti.Real.hasDerivAt_erf w).const_add 1).mul_const _).congr_deriv (by field_simp)
    have hd2 : HasDerivAt (fun x : ℝ => (-x) * Real.exp (x ^ 2))
        ((-1 + (-w) * (2 * w)) * Real.exp (w ^ 2)) w :=
      ((hasDerivAt_id w).neg.mul (by simpa [mul_comm] using (hasDerivAt_pow 2 w).exp)).congr_deriv
        (by dsimp; ring)
    refine ⟨?_, ?_⟩
    · rw [show millsG = fun x => ((1 + TauCeti.Real.erf x) * Real.sqrt Real.pi) *
          ((-x) * Real.exp (x ^ 2)) from funext fun x => by dsimp [millsG]; ring]
      refine (hd1.mul hd2).congr_deriv ?_
      have hw0 : w ≠ 0 := by linarith
      have hexp0 : Real.exp (-w ^ 2) * Real.exp (w ^ 2) = 1 := by rw [← Real.exp_add]; simp
      dsimp [millsG]
      calc 2 * Real.exp (-w ^ 2) * (-w * Real.exp (w ^ 2)) + _
          = -2 * w * (Real.exp (-w ^ 2) * Real.exp (w ^ 2)) +
              (1 + TauCeti.Real.erf w) * Real.sqrt Real.pi * Real.exp (w ^ 2) *
                (-1 - 2 * w ^ 2) := by ring
        _ = _ := by rw [hexp0]; field_simp; ring
    · have h1 : |millsG w / w| ≤ 1 := by
        rw [abs_div, abs_of_pos (by linarith : 0 < millsG w), abs_of_neg (by linarith)]
        exact div_le_one_of_le₀ (by linarith) (by linarith)
      have h2 : |2 * w * (1 - millsG w)| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_neg (by linarith),
          abs_of_nonneg (by linarith)]
        have hpos_nw : 0 < -w := by linarith
        have hmul : 2 * (-w) * (1 - millsG w) ≤ 2 * (-w) * (1 / (2 * w ^ 2)) :=
          mul_le_mul_of_nonneg_left h1m (by positivity)
        have hinv : 2 * (-w) * (1 / (2 * w ^ 2)) = (-w)⁻¹ := by
          have : w ≠ 0 := by linarith
          field_simp
        exact hmul.trans (hinv.le.trans (inv_le_one_of_one_le₀ (by linarith)))
      linarith [abs_sub (millsG w / w) (2 * w * (1 - millsG w))]
  have hmvt := (convex_Iic (-1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hderiv x hx).1.hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact (hderiv x hx).2) hw2 hw1
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  obtain ⟨hl1, hu1, _⟩ := hbd w1 hw1; obtain ⟨hl2, hu2, _⟩ := hbd w2 hw2
  exact ⟨hl1, hu1, hl2, hu2, by nlinarith [abs_nonneg (w1 - w2)]⟩

private lemma erf_perturbation_tail {d : ℕ} {lam0 R eps0 t : ℝ} {x y z : EuclideanSpace ℝ (Fin d)}
    (_hlam : 0 < lam0) (hR : 0 < R) (heps0 : 0 < eps0) (ht : 0 < t)
    (hθ_ub : velocityParam t (x - y) ≤ eps0⁻¹) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hx1 : 1 ≤ ‖x‖) (hx4R : 4 * R + 2 ≤ ‖x‖)
    (hdu_le : |Real.sqrt t * (Real.sqrt (2 * lam0) - velocityParam t (x - z)) / Real.sqrt 2 -
        Real.sqrt t * (Real.sqrt (2 * lam0) - velocityParam t (x - y)) / Real.sqrt 2| ≤
      (2 * R / Real.sqrt eps0) / Real.sqrt ‖x‖)
    (hdu_le1 : |Real.sqrt t * (Real.sqrt (2 * lam0) - velocityParam t (x - z)) / Real.sqrt 2 -
        Real.sqrt t * (Real.sqrt (2 * lam0) - velocityParam t (x - y)) / Real.sqrt 2| ≤ 1)
    (hu_lt : Real.sqrt t * (Real.sqrt (2 * lam0) - velocityParam t (x - y)) / Real.sqrt 2 < -2) :
    let K_du := 2 * R / Real.sqrt eps0
    let K_dexp := 4 * R ^ 2 * eps0⁻¹ + K_du ^ 2
    let C2 := (6 * K_du + 4 * Real.exp K_dexp * K_dexp) * Real.exp (eps0⁻¹ * (2 * R))
    |(1 + TauCeti.Real.erf
        (Real.sqrt t * (Real.sqrt (2 * lam0) - velocityParam t (x - z)) / Real.sqrt 2)) -
      (1 + TauCeti.Real.erf
        (Real.sqrt t * (Real.sqrt (2 * lam0) - velocityParam t (x - y)) / Real.sqrt 2)) *
        bTransition lam0 (velocityParam t (x - y)) (unitDir x) y z| ≤
      (C2 / Real.sqrt ‖x‖) * (1 + TauCeti.Real.erf
        (Real.sqrt t * (Real.sqrt (2 * lam0) - velocityParam t (x - y)) / Real.sqrt 2)) := by
  intro K_du K_dexp C2
  set θ := velocityParam t (x - y); set θ' := velocityParam t (x - z)
  set u := Real.sqrt t * (Real.sqrt (2 * lam0) - θ) / Real.sqrt 2
  set u' := Real.sqrt t * (Real.sqrt (2 * lam0) - θ') / Real.sqrt 2
  have hx_pos : 0 < ‖x‖ := by linarith
  have hxy_lb : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
  have hxz_lb : ‖x‖ / 2 ≤ ‖x - z‖ := by linarith [norm_sub_norm_le x z]
  have hdu_eq : u' - u = (‖x - y‖ - ‖x - z‖) / Real.sqrt (2 * t) := by
    change Real.sqrt t * (Real.sqrt (2 * lam0) - (‖x - z‖ / t)) / Real.sqrt 2 -
        Real.sqrt t * (Real.sqrt (2 * lam0) - (‖x - y‖ / t)) / Real.sqrt 2 = _
    rw [Real.sqrt_mul zero_le_two t]
    have := (Real.sqrt_pos.mpr ht).ne'; have := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    field_simp; linear_combination (‖x - y‖ - ‖x - z‖) * hst2
  have hzy_le : |⟪unitDir x, z - y⟫_ℝ| ≤ 2 * R := by
    calc |⟪unitDir x, z - y⟫_ℝ| ≤ ‖unitDir x‖ * ‖z - y‖ := abs_real_inner_le_norm _ _
      _ = 1 * ‖z - y‖ := by rw [norm_unitDir (norm_pos_iff.mp hx_pos)]
      _ ≤ 2 * R := by linarith [norm_sub_le z y]
  have hu'_le : u' ≤ -1 := by linarith [(abs_le.mp hdu_le1).2]
  have hu_le : u ≤ -1 := by linarith
  have hθ_gt : Real.sqrt (2 * lam0) < θ := by
    by_contra hle; push Not at hle
    have : 0 ≤ u := div_nonneg (mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr hle))
      (Real.sqrt_nonneg 2)
    linarith
  obtain ⟨_hgu'_lb, _hgu'_ub, hgu_lb, hgu_ub, hgu_lip⟩ := millsG_bounds_and_lip hu'_le hu_le
  set δ := (-u' ^ 2) - (-u ^ 2 + (θ - Real.sqrt (2 * lam0)) * ⟪unitDir x, z - y⟫_ℝ)
  have hKdexp_nn : 0 ≤ K_dexp := by dsimp [K_dexp, K_du]; positivity
  have hδ_le : |δ| ≤ K_dexp / ‖x‖ := by
    have hlin : -2 * u * (u' - u) = (θ - Real.sqrt (2 * lam0)) * (‖x - y‖ - ‖x - z‖) := by
      rw [hdu_eq]; dsimp [u]; rw [Real.sqrt_mul zero_le_two t]
      have := (Real.sqrt_pos.mpr ht).ne'; have := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp; linear_combination
        ((θ - Real.sqrt (2 * lam0)) * (‖x - y‖ - ‖x - z‖)) * (Real.sq_sqrt zero_le_two).symm
    have hrew : δ = (θ - Real.sqrt (2 * lam0)) *
        ((‖x - y‖ - ‖x - z‖) - ⟪unitDir x, z - y⟫_ℝ) - (u' - u) ^ 2 := by
      dsimp [δ]; linarith [show -u' ^ 2 + u ^ 2 = -2 * u * (u' - u) - (u' - u) ^ 2 by ring]
    have hny := norm_sub_norm_sub_inner_unitDir_le hy (by linarith)
      (sub_ne_zero.mp (norm_pos_iff.mp (by linarith)))
    have hnz := norm_sub_norm_sub_inner_unitDir_le hz (by linarith)
      (sub_ne_zero.mp (norm_pos_iff.mp (by linarith)))
    have hgeom : |(‖x - y‖ - ‖x - z‖) - ⟪unitDir x, z - y⟫_ℝ| ≤ 4 * R ^ 2 / ‖x‖ := by
      rw [show (‖x - y‖ - ‖x - z‖) - ⟪unitDir x, z - y⟫_ℝ =
        (‖x‖ - ‖x - z‖ - ⟪unitDir x, z⟫_ℝ) - (‖x‖ - ‖x - y‖ - ⟪unitDir x, y⟫_ℝ) by
          rw [inner_sub_right]; ring]
      have h1 : R ^ 2 / ‖x - z‖ ≤ 2 * R ^ 2 / ‖x‖ := by
        rw [div_le_div_iff₀ (by linarith) hx_pos]; nlinarith
      have h2 : R ^ 2 / ‖x - y‖ ≤ 2 * R ^ 2 / ‖x‖ := by
        rw [div_le_div_iff₀ (by linarith) hx_pos]; nlinarith
      have hsub := abs_sub (‖x‖ - ‖x - z‖ - ⟪unitDir x, z⟫_ℝ) (‖x‖ - ‖x - y‖ - ⟪unitDir x, y⟫_ℝ)
      linarith [show 2 * R ^ 2 / ‖x‖ + 2 * R ^ 2 / ‖x‖ = 4 * R ^ 2 / ‖x‖ by ring]
    have hsq_du : (u' - u) ^ 2 ≤ K_du ^ 2 / ‖x‖ := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hdu_le 2).trans_eq
        (by rw [div_pow, Real.sq_sqrt hx_pos.le])
    rw [hrew]
    have ht_a : |(θ - Real.sqrt (2 * lam0)) * ((‖x - y‖ - ‖x - z‖) - ⟪unitDir x, z - y⟫_ℝ)| ≤
        eps0⁻¹ * (4 * R ^ 2 / ‖x‖) := by
      rw [abs_mul, abs_of_pos (sub_pos.mpr hθ_gt)]
      exact mul_le_mul (by linarith [Real.sqrt_nonneg (2 * lam0)]) hgeom (abs_nonneg _)
        (by positivity)
    have ht_b : |(u' - u) ^ 2| ≤ K_du ^ 2 / ‖x‖ := by rwa [abs_of_nonneg (sq_nonneg (u' - u))]
    calc _ ≤ _ + _ := abs_sub _ _
      _ ≤ eps0⁻¹ * (4 * R ^ 2 / ‖x‖) + K_du ^ 2 / ‖x‖ := add_le_add ht_a ht_b
      _ = K_dexp / ‖x‖ := by dsimp [K_dexp]; ring
  have hsq_le : Real.sqrt ‖x‖ ≤ ‖x‖ :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hx_pos.le)
  have hδ_sqrt : |δ| ≤ K_dexp / Real.sqrt ‖x‖ :=
    hδ_le.trans (div_le_div_of_nonneg_left hKdexp_nn (Real.sqrt_pos.mpr hx_pos) hsq_le)
  have hexp_δ : |Real.exp δ - 1| ≤ Real.exp K_dexp * K_dexp / Real.sqrt ‖x‖ := by
    have h1 := abs_exp_sub_one_le hKdexp_nn
      (hδ_sqrt.trans (div_le_self hKdexp_nn (Real.one_le_sqrt.mpr hx1)))
    calc _ ≤ Real.exp K_dexp * (K_dexp / Real.sqrt ‖x‖) := h1.trans (by gcongr)
      _ = _ := by ring
  set a1 := millsG u' / millsG u; set a2 := (-u) / (-u'); set a3 := Real.exp δ
  have hfactor : 1 + TauCeti.Real.erf u' =
      (1 + TauCeti.Real.erf u) * bTransition lam0 θ (unitDir x) y z * (a1 * a2 * a3) := by
    have herf_eq : ∀ w < 0, 1 + TauCeti.Real.erf w =
        millsG w / (Real.sqrt Real.pi * (-w)) * Real.exp (-w ^ 2) := fun w hw => by
      dsimp [millsG]; have : w ≠ 0 := hw.ne; have := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      rw [Real.exp_neg]; field_simp
    rw [herf_eq u' (by linarith), herf_eq u (by linarith), bTransition_of_gt hθ_gt]
    have hsplit : Real.exp (-u' ^ 2) =
        Real.exp (-u ^ 2) * Real.exp ((θ - Real.sqrt (2 * lam0)) * ⟪unitDir x, z - y⟫_ℝ) *
          Real.exp δ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [δ]; ring
    rw [hsplit]; dsimp [a1, a2, a3]
    have : millsG u ≠ 0 := by linarith
    have := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have : u ≠ 0 := by linarith
    have : u' ≠ 0 := by linarith
    field_simp
  have ha1_ub : |a1| ≤ 2 := by
    obtain ⟨hgu'_lb, hgu'_ub, _, _, _⟩ := millsG_bounds_and_lip hu'_le hu_le
    rw [abs_of_pos (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]; linarith
  have ha2_ub : |a2| ≤ 2 := by
    rw [abs_of_pos (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
    linarith [(abs_le.mp hdu_le1).2]
  have ha1 : |a1 - 1| ≤ 4 * K_du / Real.sqrt ‖x‖ := by
    have h1 : a1 - 1 = (millsG u' - millsG u) / millsG u := by
      dsimp [a1]; have : millsG u ≠ 0 := by linarith
      field_simp
    have hmpos : 0 < millsG u := by linarith
    rw [h1, abs_div, abs_of_pos hmpos, div_le_iff₀ hmpos]
    calc |millsG u' - millsG u| ≤ 4 * millsG u * (K_du / Real.sqrt ‖x‖) := hgu_lip.trans (by gcongr)
      _ = 4 * K_du / Real.sqrt ‖x‖ * millsG u := by ring
  have ha2 : |a2 - 1| ≤ K_du / Real.sqrt ‖x‖ := by
    have h1 : a2 - 1 = (u' - u) / (-u') := by
      dsimp [a2]; have : u' ≠ 0 := by linarith
      field_simp; ring
    have hu'_pos : 0 < -u' := by linarith
    rw [h1, abs_div, abs_of_pos hu'_pos]
    exact (div_le_self (abs_nonneg (u' - u)) (by linarith : 1 ≤ -u')).trans hdu_le
  have hprod : |a1 * a2 * a3 - 1| ≤ (6 * K_du + 4 * Real.exp K_dexp * K_dexp) / Real.sqrt ‖x‖ := by
    rw [show a1 * a2 * a3 - 1 = a1 * a2 * (a3 - 1) + a1 * (a2 - 1) + (a1 - 1) by ring]
    have ha12_ub : |a1| * |a2| ≤ 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num]
      exact mul_le_mul ha1_ub ha2_ub (abs_nonneg _) zero_le_two
    have ht1 : |a1 * a2 * (a3 - 1)| ≤ 4 * (Real.exp K_dexp * K_dexp / Real.sqrt ‖x‖) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul ha12_ub hexp_δ (abs_nonneg _) (by norm_num)
    have ht2 : |a1 * (a2 - 1)| ≤ 2 * (K_du / Real.sqrt ‖x‖) := by
      rw [abs_mul]; exact mul_le_mul ha1_ub ha2 (abs_nonneg _) (by norm_num)
    have hsum := ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add ht1 ht2) ha1)
    have heq_p : 4 * (Real.exp K_dexp * K_dexp / Real.sqrt ‖x‖) + 2 * (K_du / Real.sqrt ‖x‖) +
        4 * K_du / Real.sqrt ‖x‖ =
        (6 * K_du + 4 * Real.exp K_dexp * K_dexp) / Real.sqrt ‖x‖ := by ring
    linarith only [hsum, heq_p]
  have hb_ub : bTransition lam0 θ (unitDir x) y z ≤ Real.exp (eps0⁻¹ * (2 * R)) := by
    rw [bTransition_of_gt hθ_gt]; refine Real.exp_le_exp.mpr <| (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_pos (sub_pos.mpr hθ_gt)]
    exact mul_le_mul (by linarith [Real.sqrt_nonneg (2 * lam0)]) hzy_le (abs_nonneg _)
      (by positivity)
  rw [hfactor, show (1 + TauCeti.Real.erf u) * bTransition lam0 θ (unitDir x) y z *
      (a1 * a2 * a3) - (1 + TauCeti.Real.erf u) * bTransition lam0 θ (unitDir x) y z =
      (1 + TauCeti.Real.erf u) * (bTransition lam0 θ (unitDir x) y z * (a1 * a2 * a3 - 1)) by ring,
    abs_mul, abs_mul, abs_of_pos (by linarith [TauCeti.Real.neg_one_lt_erf u]),
    abs_of_pos (by rw [bTransition_of_gt hθ_gt]; exact Real.exp_pos _)]
  have hmul := mul_le_mul hb_ub hprod (abs_nonneg _) (Real.exp_pos _).le
  rw [show Real.exp (eps0⁻¹ * (2 * R)) *
      ((6 * K_du + 4 * Real.exp K_dexp * K_dexp) / Real.sqrt ‖x‖) = C2 / Real.sqrt ‖x‖ by
    dsimp [C2]; ring] at hmul
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hmul (by linarith [TauCeti.Real.neg_one_lt_erf u])

private lemma erf_perturbation_bound {d : ℕ} {lam0 R eps0 : ℝ} (hlam : 0 < lam0) (hR : 0 < R)
    (heps0 : 0 < eps0) :
    ∃ X_erf > 0, ∃ C_erf > 0, ∀ {t : ℝ} {x y z : EuclideanSpace ℝ (Fin d)},
      0 < t → velocityParam t (x - y) ≤ eps0⁻¹ → ‖y‖ ≤ R → ‖z‖ ≤ R → X_erf ≤ ‖x‖ →
      let θ := velocityParam t (x - y); let θ' := velocityParam t (x - z)
      let u := Real.sqrt t * (Real.sqrt (2 * lam0) - θ) / Real.sqrt 2
      let u' := Real.sqrt t * (Real.sqrt (2 * lam0) - θ') / Real.sqrt 2
      |(1 + TauCeti.Real.erf u') -
          (1 + TauCeti.Real.erf u) * bTransition lam0 θ (unitDir x) y z| ≤
        (C_erf / Real.sqrt ‖x‖) * (1 + TauCeti.Real.erf u) := by
  let K_du := 2 * R / Real.sqrt eps0; let X_erf := max (max (4 * R + 2) (K_du ^ 2 + 1)) 1
  have herf_m2 : 0 < 1 + TauCeti.Real.erf (-2) := by linarith [TauCeti.Real.neg_one_lt_erf (-2)]
  let K_b1 := 8 * R / Real.sqrt eps0
  let C1 := (2 / Real.sqrt Real.pi * K_du + Real.exp K_b1 * K_b1 * 2) /
    (1 + TauCeti.Real.erf (-2))
  let K_dexp := 4 * R ^ 2 * eps0⁻¹ + K_du ^ 2
  let C2 := (6 * K_du + 4 * Real.exp K_dexp * K_dexp) * Real.exp (eps0⁻¹ * (2 * R))
  have hC1_nn : 0 ≤ C1 := by dsimp [C1, K_du, K_b1]; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp [C2, K_dexp, K_du]; positivity
  refine ⟨X_erf, by positivity, C1 + C2 + 1, by positivity, fun {t x y z} ht hθ_ub hy hz hx => ?_⟩
  intro θ θ' u u'
  have hx1 : 1 ≤ ‖x‖ := (le_max_right _ 1).trans hx
  have hx_pos : 0 < ‖x‖ := by linarith
  have hx4R : 4 * R + 2 ≤ ‖x‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_du : K_du ^ 2 + 1 ≤ ‖x‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxy_lb : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
  have h2t_lb : eps0 * ‖x‖ ≤ 2 * t := by
    have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp hθ_ub) heps0.le
    rw [← mul_assoc, mul_inv_cancel₀ heps0.ne', one_mul] at h1
    nlinarith only [h1, hxy_lb, heps0]
  have hden_2t : Real.sqrt eps0 * Real.sqrt ‖x‖ ≤ Real.sqrt (2 * t) :=
    (Real.sqrt_mul heps0.le ‖x‖).symm.trans_le (Real.sqrt_le_sqrt h2t_lb)
  have hdu_eq : u' - u = (‖x - y‖ - ‖x - z‖) / Real.sqrt (2 * t) := by
    change Real.sqrt t * (Real.sqrt (2 * lam0) - (‖x - z‖ / t)) / Real.sqrt 2 -
        Real.sqrt t * (Real.sqrt (2 * lam0) - (‖x - y‖ / t)) / Real.sqrt 2 = _
    rw [Real.sqrt_mul zero_le_two t]
    have := (Real.sqrt_pos.mpr ht).ne'; have := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    field_simp; linear_combination (‖x - y‖ - ‖x - z‖) * hst2
  have hdu_le : |u' - u| ≤ K_du / Real.sqrt ‖x‖ := by
    rw [hdu_eq, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    have hnum : |‖x - y‖ - ‖x - z‖| ≤ 2 * R := by
      calc |‖x - y‖ - ‖x - z‖| ≤ ‖(x - y) - (x - z)‖ := abs_norm_sub_norm_le _ _
        _ = ‖z - y‖ := by rw [sub_sub_sub_cancel_left, norm_sub_rev]
        _ ≤ 2 * R := by linarith [norm_sub_le z y]
    calc _ ≤ (2 * R) / (Real.sqrt eps0 * Real.sqrt ‖x‖) := by gcongr
      _ = K_du / Real.sqrt ‖x‖ := by dsimp [K_du]; ring
  have hdu_le1 : |u' - u| ≤ 1 := hdu_le.trans <| (div_le_one (Real.sqrt_pos.mpr hx_pos)).mpr
    ((Real.sqrt_sq (by dsimp [K_du]; positivity)).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))
  have herf_u_nn : 0 ≤ 1 + TauCeti.Real.erf u := by linarith [TauCeti.Real.neg_one_lt_erf u]
  rcases le_or_gt (-2) u with hu_ge | hu_lt
  · have hzy_le : |⟪unitDir x, z - y⟫_ℝ| ≤ 2 * R := by
      calc |⟪unitDir x, z - y⟫_ℝ| ≤ ‖unitDir x‖ * ‖z - y‖ := abs_real_inner_le_norm _ _
        _ = 1 * ‖z - y‖ := by rw [norm_unitDir (norm_pos_iff.mp hx_pos)]
        _ ≤ 2 * R := by linarith [norm_sub_le z y]
    have herf_lb : 1 + TauCeti.Real.erf (-2) ≤ 1 + TauCeti.Real.erf u := by
      linarith [TauCeti.Real.strictMono_erf.monotone hu_ge]
    have herf_lip : |TauCeti.Real.erf u' - TauCeti.Real.erf u| ≤
        (2 / Real.sqrt Real.pi) * |u' - u| := by
      simpa [Real.norm_eq_abs] using
        (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w _ => (TauCeti.Real.hasDerivAt_erf w).hasDerivWithinAt)
          (fun w _ => by
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith)))
          (mem_univ u) (mem_univ u')
    have hb_sub : |1 - bTransition lam0 θ (unitDir x) y z| ≤
        Real.exp K_b1 * K_b1 / Real.sqrt ‖x‖ := by
      by_cases hle : θ ≤ Real.sqrt (2 * lam0)
      · rw [bTransition_of_le hle, sub_self, abs_zero]; dsimp [K_b1]; positivity
      · push Not at hle; rw [bTransition_of_gt hle, abs_sub_comm]
        have hθ_gap : θ - Real.sqrt (2 * lam0) ≤ 4 / Real.sqrt (2 * t) := by
          have h1 : (θ - Real.sqrt (2 * lam0)) * Real.sqrt t ≤ 2 * Real.sqrt 2 := by
            linarith [(le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mp hu_ge]
          rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), Real.sqrt_mul zero_le_two t]
          calc (θ - Real.sqrt (2 * lam0)) * (Real.sqrt 2 * Real.sqrt t)
              = Real.sqrt 2 * ((θ - Real.sqrt (2 * lam0)) * Real.sqrt t) := by ring
            _ ≤ Real.sqrt 2 * (2 * Real.sqrt 2) :=
                mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
            _ = 4 := by nlinarith [Real.sq_sqrt zero_le_two]
        have ha_le : |(θ - Real.sqrt (2 * lam0)) * ⟪unitDir x, z - y⟫_ℝ| ≤
            K_b1 / Real.sqrt ‖x‖ := by
          rw [abs_mul, abs_of_pos (sub_pos.mpr hle)]
          calc _ ≤ (4 / Real.sqrt (2 * t)) * (2 * R) :=
                mul_le_mul hθ_gap hzy_le (abs_nonneg _) (by positivity)
            _ ≤ (4 / (Real.sqrt eps0 * Real.sqrt ‖x‖)) * (2 * R) := by gcongr
            _ = K_b1 / Real.sqrt ‖x‖ := by dsimp [K_b1]; ring
        calc _ ≤ Real.exp K_b1 * |(θ - Real.sqrt (2 * lam0)) * ⟪unitDir x, z - y⟫_ℝ| :=
              abs_exp_sub_one_le (by dsimp [K_b1]; positivity)
                (ha_le.trans
                  (div_le_self (by dsimp [K_b1]; positivity) (Real.one_le_sqrt.mpr hx1)))
          _ ≤ Real.exp K_b1 * (K_b1 / Real.sqrt ‖x‖) := by gcongr
          _ = Real.exp K_b1 * K_b1 / Real.sqrt ‖x‖ := by ring
    have hraw : |(1 + TauCeti.Real.erf u') -
        (1 + TauCeti.Real.erf u) * bTransition lam0 θ (unitDir x) y z| ≤
        (2 / Real.sqrt Real.pi * K_du + Real.exp K_b1 * K_b1 * 2) / Real.sqrt ‖x‖ := by
      rw [show (1 + TauCeti.Real.erf u') -
          (1 + TauCeti.Real.erf u) * bTransition lam0 θ (unitDir x) y z =
          (TauCeti.Real.erf u' - TauCeti.Real.erf u) +
            (1 + TauCeti.Real.erf u) * (1 - bTransition lam0 θ (unitDir x) y z) by ring]
      have h1 := herf_lip.trans (mul_le_mul_of_nonneg_left hdu_le (by positivity))
      have h2 : |(1 + TauCeti.Real.erf u) * (1 - bTransition lam0 θ (unitDir x) y z)| ≤
          2 * (Real.exp K_b1 * K_b1 / Real.sqrt ‖x‖) := by
        rw [abs_mul, abs_of_pos (by linarith)]
        exact mul_le_mul (by linarith [TauCeti.Real.erf_le_one u]) hb_sub (abs_nonneg _)
          zero_le_two
      have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
      linarith [show (2 / Real.sqrt Real.pi) * (K_du / Real.sqrt ‖x‖) +
          2 * (Real.exp K_b1 * K_b1 / Real.sqrt ‖x‖) =
          (2 / Real.sqrt Real.pi * K_du + Real.exp K_b1 * K_b1 * 2) / Real.sqrt ‖x‖ by ring]
    have h1_erf : 1 ≤ (1 + TauCeti.Real.erf u) / (1 + TauCeti.Real.erf (-2)) :=
      (le_div_iff₀ herf_m2).mpr (by linarith)
    have hraw_nn : 0 ≤ (2 / Real.sqrt Real.pi * K_du + Real.exp K_b1 * K_b1 * 2) /
        Real.sqrt ‖x‖ := by dsimp [K_du, K_b1]; positivity
    calc _ ≤ ((2 / Real.sqrt Real.pi * K_du + Real.exp K_b1 * K_b1 * 2) / Real.sqrt ‖x‖) *
            ((1 + TauCeti.Real.erf u) / (1 + TauCeti.Real.erf (-2))) :=
          hraw.trans (le_mul_of_one_le_right hraw_nn h1_erf)
      _ = (C1 / Real.sqrt ‖x‖) * (1 + TauCeti.Real.erf u) := by dsimp [C1]; ring
      _ ≤ ((C1 + C2 + 1) / Real.sqrt ‖x‖) * (1 + TauCeti.Real.erf u) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) herf_u_nn
  · exact (erf_perturbation_tail hlam hR heps0 ht hθ_ub hy hz hx1 hx4R hdu_le hdu_le1 hu_lt).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) herf_u_nn)

private lemma gCone_lip_bound {lam0 eps1 : ℝ} (_hlam : 0 < lam0) (heps1 : 0 < eps1)
    {θ1 θ2 : ℝ} (h1 : eps1 / 2 ≤ θ1) (h2 : eps1 / 2 ≤ θ2) :
    |gCone lam0 θ1 - gCone lam0 θ2| ≤
      (Real.sqrt (2 * lam0) / Real.sqrt (eps1 ^ 3) + 1 / Real.sqrt eps1) * |θ1 - θ2| := by
  have hderiv : ∀ θ ∈ Ici (eps1 / 2), HasDerivAt (gCone lam0)
      (-(Real.sqrt (2 * lam0) + θ) / (2 * θ * Real.sqrt (2 * θ))) θ := fun θ hθ => by
    have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hθ
    have hr_pos : 0 < Real.sqrt (2 * θ) := Real.sqrt_pos.mpr (by positivity)
    have hnum : HasDerivAt (fun u => Real.sqrt (2 * lam0) - u) (-1) θ :=
      ((hasDerivAt_const θ (Real.sqrt (2 * lam0))).sub (hasDerivAt_id θ)).congr_deriv (by ring)
    have hden : HasDerivAt (fun u => Real.sqrt (2 * u)) (2 / (2 * Real.sqrt (2 * θ))) θ :=
      ((by simpa using (hasDerivAt_id θ).const_mul 2) :
        HasDerivAt (fun u : ℝ => 2 * u) 2 θ).sqrt (by positivity)
    rw [show gCone lam0 = fun u => (Real.sqrt (2 * lam0) - u) / Real.sqrt (2 * u) from rfl]
    refine (hnum.div hden hr_pos.ne').congr_deriv ?_
    have hr2 : Real.sqrt (2 * θ) ^ 2 = 2 * θ := Real.sq_sqrt (by positivity)
    field_simp; rw [hr2]; ring
  have hbd : ∀ θ ∈ Ici (eps1 / 2), ‖-(Real.sqrt (2 * lam0) + θ) / (2 * θ * Real.sqrt (2 * θ))‖ ≤
      Real.sqrt (2 * lam0) / Real.sqrt (eps1 ^ 3) + 1 / Real.sqrt eps1 := fun θ hθ => by
    have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hθ
    have h2θ_lb : eps1 ≤ 2 * θ := by have : eps1 / 2 ≤ θ := hθ; linarith
    have hr_lb : Real.sqrt eps1 ≤ Real.sqrt (2 * θ) := Real.sqrt_le_sqrt h2θ_lb
    have hcube_lb : Real.sqrt (eps1 ^ 3) ≤ (2 * θ) * Real.sqrt (2 * θ) := by
      rw [show eps1 ^ 3 = eps1 ^ 2 * eps1 by ring, Real.sqrt_mul (sq_nonneg eps1),
        Real.sqrt_sq heps1.le]
      exact mul_le_mul h2θ_lb hr_lb (Real.sqrt_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity),
      abs_of_pos (by positivity), add_div]
    have ht1 : Real.sqrt (2 * lam0) / (2 * θ * Real.sqrt (2 * θ)) ≤
        Real.sqrt (2 * lam0) / Real.sqrt (eps1 ^ 3) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by positivity)) hcube_lb
    have ht2 : θ / (2 * θ * Real.sqrt (2 * θ)) ≤ 1 / Real.sqrt eps1 := by
      rw [show θ / (2 * θ * Real.sqrt (2 * θ)) = 1 / (2 * Real.sqrt (2 * θ)) by field_simp]
      exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr heps1)
        (by linarith [Real.sqrt_nonneg (2 * θ)])
    linarith
  simpa [Real.norm_eq_abs] using (convex_Ici (eps1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun θ hθ => (hderiv θ hθ).hasDerivWithinAt) hbd h2 h1

private lemma saddle_fubini_integrable {d : ℕ} {lam0 R M t : ℝ} (hlam : 0 < lam0) (ht : 0 < t)
    {v ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hψ : ContinuousOn ψ (Metric.closedBall 0 R)) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (Function.uncurry fun s z =>
        p0 (t - s) (x - z) * Real.exp (lam0 * s) * (v z * ψ z))
      ((volume.restrict (uIoc 0 t)).prod volume) := by
  obtain ⟨Mψ0, hMψ0⟩ := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    |>.exists_bound_of_continuousOn hψ
  let Mψ := max Mψ0 0; let Mv := max M 0
  have hMψ_nn : 0 ≤ Mψ := le_max_right _ _
  have hMv_nn : 0 ≤ Mv := le_max_right _ _
  have hvψ_aesm := aestronglyMeasurable_mul_of_supp hv hv_supp hψ
  have hp0_m : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      p0 (t - p.1) (x - p.2) * Real.exp (lam0 * p.1) := by
    have : (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        p0 (t - p.1) (x - p.2) * Real.exp (lam0 * p.1)) = fun p =>
        (2 * Real.pi * (t - p.1)) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖x - p.2‖ ^ 2 / (2 * (t - p.1))) * Real.exp (lam0 * p.1) :=
      funext fun p => by rw [p0_eq]
    rw [this]; fun_prop
  have hprod_aesm : AEStronglyMeasurable (Function.uncurry fun s z =>
      p0 (t - s) (x - z) * Real.exp (lam0 * s) * (v z * ψ z))
      ((volume.restrict (Ioc 0 t)).prod volume) :=
    hp0_m.aestronglyMeasurable.mul hvψ_aesm.comp_snd
  rw [Set.uIoc_of_le ht.le, integrable_prod_iff hprod_aesm]
  have hae_s : ∀ᵐ s ∂volume.restrict (Ioc 0 t), 0 < s ∧ s < t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hs hsIoc
    exact ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 (by simpa using hs)⟩
  have hslice_bd : ∀ s, 0 < s → s < t →
      Integrable (fun z => p0 (t - s) (x - z) * Real.exp (lam0 * s) * (v z * ψ z)) ∧
      (∫ z, ‖p0 (t - s) (x - z) * Real.exp (lam0 * s) * (v z * ψ z)‖) ≤
        Real.exp (lam0 * t) * Mv * Mψ := fun s hs0 hst => by
    have hts : 0 < t - s := sub_pos.mpr hst
    have hp0_int : Integrable (fun z => p0 (t - s) (x - z)) := by
      have : (fun z => p0 (t - s) (x - z)) = fun z => TauCeti.heatKernel ((t - s) / 2) (x - z) :=
        funext fun z => p0_def (t - s) (x - z)
      rw [this]; exact (TauCeti.integrable_heatKernel (half_pos hts)).comp_sub_left x
    have hdom : ∀ z, ‖p0 (t - s) (x - z) * Real.exp (lam0 * s) * (v z * ψ z)‖ ≤
        (Real.exp (lam0 * t) * Mv * Mψ) * p0 (t - s) (x - z) := fun z => by
      by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (p0_pos hts _), abs_of_pos (Real.exp_pos _)]
        have h1 : Real.exp (lam0 * s) ≤ Real.exp (lam0 * t) := Real.exp_le_exp.mpr (by nlinarith)
        have h2 : |v z| ≤ Mv := (hvM z).trans (le_max_left _ _)
        have h3 : |ψ z| ≤ Mψ :=
          le_trans (by simpa [Real.norm_eq_abs] using hMψ0 z hz) (le_max_left _ _)
        have hp : 0 ≤ p0 (t - s) (x - z) := (p0_pos hts _).le
        calc p0 (t - s) (x - z) * Real.exp (lam0 * s) * (|v z| * |ψ z|)
            ≤ p0 (t - s) (x - z) * Real.exp (lam0 * t) * (Mv * Mψ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hp)
                (mul_le_mul h2 h3 (abs_nonneg _) hMv_nn) (by positivity) (by positivity)
          _ = _ := by ring
      · rw [hv_supp z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz), zero_mul,
          mul_zero, norm_zero]
        exact mul_nonneg (by positivity) (p0_pos hts _).le
    have hint : Integrable (fun z => p0 (t - s) (x - z) * Real.exp (lam0 * s) * (v z * ψ z)) :=
      (hp0_int.const_mul _).mono'
        ((hp0_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul hvψ_aesm)
        (ae_of_all _ hdom)
    refine ⟨hint, (integral_mono hint.norm (hp0_int.const_mul _) hdom).trans_eq ?_⟩
    rw [integral_const_mul, integral_sub_left_eq_self (μ := volume) (p0 (t - s)) x,
      integral_p0 hts, mul_one]
  refine ⟨hae_s.mono fun s hs => (hslice_bd s hs.1 hs.2).1, ?_⟩
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
    (C := Real.exp (lam0 * t) * Mv * Mψ)).mono' hprod_aesm.norm.integral_prod_right' ?_
  filter_upwards [hae_s] with s hs
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (hslice_bd s hs.1 hs.2).2

private lemma saddle_term1_perturbation {d : ℕ} {lam0 R eps0 C_lap : ℝ}
    (hlam : 0 < lam0) (hR : 0 < R) (heps0 : 0 < eps0) (hC_lap : 0 < C_lap) :
    ∃ X1 > 0, ∃ C1 > 0, ∀ {t r1 : ℝ} {x y z : EuclideanSpace ℝ (Fin d)},
      0 < t → velocityParam t (x - y) ≤ eps0⁻¹ →
      ‖y‖ ≤ R → ‖z‖ ≤ R → X1 ≤ ‖x‖ → |r1| ≤ C_lap / ‖x - z‖ →
      ∃ e1 : ℝ, |e1| ≤ C1 / Real.sqrt ‖x‖ ∧
        (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) *
          ‖x - z‖ ^ ((1 - (d : ℝ)) / 2) *
          Real.exp (lam0 * t - Real.sqrt (2 * lam0) * ‖x - z‖) *
          (1 + TauCeti.Real.erf
            (Real.sqrt t * (Real.sqrt (2 * lam0) - velocityParam t (x - z)) / Real.sqrt 2)) *
          (hConeZero d lam0 + r1) =
        ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (lam0 * t - Real.sqrt (2 * lam0) * ‖x‖) *
          (1 + TauCeti.Real.erf
            (Real.sqrt t * (Real.sqrt (2 * lam0) - velocityParam t (x - y)) / Real.sqrt 2)) *
          ((2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) * hConeZero d lam0 *
            Real.exp (Real.sqrt (2 * lam0) * ⟪unitDir x, z⟫_ℝ) *
            bTransition lam0 (velocityParam t (x - y)) (unitDir x) y z + e1) := by
  obtain ⟨X_erf, hX_erf, C_erf, hC_erf, herf⟩ := erf_perturbation_bound (d := d) hlam hR heps0
  let s_lam := Real.sqrt (2 * lam0)
  let p1 : ℝ := (1 - (d : ℝ)) / 2
  let K1_exp := s_lam * (2 * R ^ 2)
  let K_pow1 := |p1| * (2 : ℝ) ^ (|p1| + 1) * R
  let E_w1 := K_pow1 + Real.exp K1_exp * K1_exp + K_pow1 * Real.exp K1_exp * K1_exp
  let B_w1 := 1 + E_w1
  let B_b := Real.exp (eps0⁻¹ * (2 * R))
  let B_ez1 := Real.exp (s_lam * R)
  let C_pre1 := (2 * Real.pi) ^ p1 * (2 : ℝ) ^ (-(3 : ℝ) / 2)
  let C_f1 := B_w1 * (C_erf * (hConeZero d lam0 + 2 * C_lap) + B_b * (2 * C_lap)) +
    E_w1 * B_b * hConeZero d lam0
  let X1 := max (max X_erf (8 * R + 2)) 1
  have hh0_pos : 0 < hConeZero d lam0 := by rw [← hSaddle_zero d hlam]; exact hSaddle_pos d hlam 0
  have hK1_nn : 0 ≤ K1_exp := by dsimp [K1_exp, s_lam]; positivity
  have hKp1_nn : 0 ≤ K_pow1 := by dsimp [K_pow1]; positivity
  have hEw1_nn : 0 ≤ E_w1 := by dsimp [E_w1]; positivity
  have hBw1_nn : 0 ≤ B_w1 := by dsimp [B_w1]; positivity
  have hBb_pos : 0 < B_b := Real.exp_pos _
  have hBez1_pos : 0 < B_ez1 := Real.exp_pos _
  have hCpre1_pos : 0 < C_pre1 := by dsimp [C_pre1]; positivity
  have hCf1_pos : 0 < C_f1 := by dsimp [C_f1, B_w1]; positivity
  refine ⟨X1, by positivity, C_pre1 * B_ez1 * C_f1, by positivity,
    fun {t r1 x y z} ht hθ_ub hy hz hx hr1 => ?_⟩
  set θ := velocityParam t (x - y)
  set θ' := velocityParam t (x - z)
  set xhat := unitDir x
  set w := ‖x - z‖
  set u := Real.sqrt t * (s_lam - θ) / Real.sqrt 2
  set u' := Real.sqrt t * (s_lam - θ') / Real.sqrt 2
  have hx_erf : X_erf ≤ ‖x‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_8R : 8 * R + 2 ≤ ‖x‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx1 : 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hx_pos : 0 < ‖x‖ := by linarith only [hx1]
  have hxz_lb : ‖x‖ / 2 ≤ w := by linarith [norm_sub_norm_le x z]
  have hw_pos : 0 < w := by linarith only [hx_pos, hxz_lb]
  have hxz_ne : x ≠ z := sub_ne_zero.mp (norm_pos_iff.mp hw_pos)
  have hsq_x : Real.sqrt ‖x‖ ≤ ‖x‖ :=
    (Real.sqrt_le_sqrt (by nlinarith only [hx1])).trans_eq (Real.sqrt_sq hx_pos.le)
  have herf_u_pos : 0 < 1 + TauCeti.Real.erf u := by linarith [TauCeti.Real.neg_one_lt_erf u]
  have hW1_err : |(w / ‖x‖) ^ p1 * Real.exp (s_lam * (‖x‖ - w - ⟪xhat, z⟫_ℝ)) - 1| ≤
      E_w1 / Real.sqrt ‖x‖ := by
    have hr_diff : |w / ‖x‖ - 1| ≤ R / ‖x‖ := by
      rw [show w / ‖x‖ - 1 = (w - ‖x‖) / ‖x‖ by field_simp, abs_div, abs_of_pos hx_pos]
      exact div_le_div_of_nonneg_right
        ((abs_norm_sub_norm_le (x - z) x).trans (by simpa using hz)) hx_pos.le
    have hpow_e : |(w / ‖x‖) ^ p1 - 1| ≤ K_pow1 / ‖x‖ := by
      calc _ ≤ |p1| * (2 : ℝ) ^ (|p1| + 1) * |w / ‖x‖ - 1| := abs_rpow_sub_one_le
            ((le_div_iff₀ hx_pos).mpr (by linarith only [hxz_lb]))
            ((div_le_iff₀ hx_pos).mpr (by linarith [norm_sub_le x z]))
        _ ≤ |p1| * (2 : ℝ) ^ (|p1| + 1) * (R / ‖x‖) := by gcongr
        _ = K_pow1 / ‖x‖ := by dsimp [K_pow1]; ring
    have ha1 : |s_lam * (‖x‖ - w - ⟪xhat, z⟫_ℝ)| ≤ K1_exp / ‖x‖ := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hdiv : R ^ 2 / w ≤ 2 * R ^ 2 / ‖x‖ := by
        rw [div_le_div_iff₀ hw_pos hx_pos]; nlinarith only [hxz_lb, sq_nonneg R]
      have h2R_w : 2 * R ≤ w := by linarith only [hx_8R, hxz_lb, hR]
      calc _ ≤ s_lam * (2 * R ^ 2 / ‖x‖) := mul_le_mul_of_nonneg_left
            ((norm_sub_norm_sub_inner_unitDir_le hz h2R_w hxz_ne).trans hdiv)
            (Real.sqrt_nonneg _)
        _ = K1_exp / ‖x‖ := by dsimp [K1_exp]; ring
    have hexp_e : |Real.exp (s_lam * (‖x‖ - w - ⟪xhat, z⟫_ℝ)) - 1| ≤
        Real.exp K1_exp * K1_exp / ‖x‖ := by
      have h1 := abs_exp_sub_one_le hK1_nn (ha1.trans (div_le_self hK1_nn hx1))
      calc _ ≤ Real.exp K1_exp * (K1_exp / ‖x‖) := h1.trans (by gcongr)
        _ = _ := by ring
    set A := (w / ‖x‖) ^ p1 - 1; set B := Real.exp (s_lam * (‖x‖ - w - ⟪xhat, z⟫_ℝ)) - 1
    rw [show (w / ‖x‖) ^ p1 * Real.exp (s_lam * (‖x‖ - w - ⟪xhat, z⟫_ℝ)) - 1 =
      A + B + A * B by dsimp [A, B]; ring]
    have hmul : |A * B| ≤ K_pow1 * Real.exp K1_exp * K1_exp / ‖x‖ := by
      rw [abs_mul]
      calc _ ≤ K_pow1 * (Real.exp K1_exp * K1_exp / ‖x‖) := mul_le_mul
            (hpow_e.trans (div_le_self hKp1_nn hx1)) hexp_e (abs_nonneg _) hKp1_nn
        _ = _ := by ring
    have hsum : |A + B + A * B| ≤ E_w1 / ‖x‖ := by
      have h := ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add hpow_e hexp_e) hmul)
      have heq_e : K_pow1 / ‖x‖ + Real.exp K1_exp * K1_exp / ‖x‖ +
          K_pow1 * Real.exp K1_exp * K1_exp / ‖x‖ = E_w1 / ‖x‖ := by dsimp [E_w1]; ring
      linarith only [h, heq_e]
    exact hsum.trans (div_le_div_of_nonneg_left hEw1_nn (Real.sqrt_pos.mpr hx_pos) hsq_x)
  have hW1_ub : |(w / ‖x‖) ^ p1 * Real.exp (s_lam * (‖x‖ - w - ⟪xhat, z⟫_ℝ))| ≤ B_w1 := by
    have h1 := hW1_err.trans (div_le_self hEw1_nn (Real.one_le_sqrt.mpr hx1))
    have h2 := abs_sub_abs_le_abs_sub
      ((w / ‖x‖) ^ p1 * Real.exp (s_lam * (‖x‖ - w - ⟪xhat, z⟫_ℝ))) 1
    rw [abs_one] at h2
    dsimp [B_w1]
    linarith only [h1, h2]
  have hr1_sqrt : |r1| ≤ 2 * C_lap / Real.sqrt ‖x‖ := by
    have h1 : C_lap / w ≤ 2 * C_lap / ‖x‖ := by
      rw [div_le_div_iff₀ hw_pos hx_pos]; nlinarith only [hxz_lb, hC_lap]
    exact (hr1.trans h1).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hx_pos) hsq_x)
  have hb_le : |bTransition lam0 θ xhat y z| ≤ B_b := by
    by_cases hle : θ ≤ s_lam
    · rw [bTransition_of_le hle, abs_one]; exact Real.one_le_exp (by positivity)
    · push Not at hle; rw [bTransition_of_gt hle, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_of_pos (sub_pos.mpr hle)]
      have hzy : |⟪xhat, z - y⟫_ℝ| ≤ 2 * R := by
        calc _ ≤ ‖xhat‖ * ‖z - y‖ := abs_real_inner_le_norm _ _
          _ = 1 * ‖z - y‖ := by rw [norm_unitDir (norm_pos_iff.mp hx_pos)]
          _ ≤ 2 * R := by linarith [norm_sub_le z y]
      exact mul_le_mul (by linarith [Real.sqrt_nonneg (2 * lam0)]) hzy (abs_nonneg _)
        (by positivity)
  have hez1_le : Real.exp (s_lam * ⟪xhat, z⟫_ℝ) ≤ B_ez1 := by
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hxz_i : |⟪xhat, z⟫_ℝ| ≤ R := by
      calc _ ≤ ‖xhat‖ * ‖z‖ := abs_real_inner_le_norm _ _
        _ = 1 * ‖z‖ := by rw [norm_unitDir (norm_pos_iff.mp hx_pos)]
        _ ≤ R := by linarith only [hz]
    exact mul_le_mul_of_nonneg_left hxz_i (Real.sqrt_nonneg _)
  set W1 := (w / ‖x‖) ^ p1 * Real.exp (s_lam * (‖x‖ - w - ⟪xhat, z⟫_ℝ))
  set Q1 := (1 + TauCeti.Real.erf u') / (1 + TauCeti.Real.erf u)
  set e1 := C_pre1 * Real.exp (s_lam * ⟪xhat, z⟫_ℝ) *
    (W1 * Q1 * (hConeZero d lam0 + r1) - bTransition lam0 θ xhat y z * hConeZero d lam0)
  have hT1_eq : C_pre1 * w ^ p1 * Real.exp (lam0 * t - s_lam * w) *
      (1 + TauCeti.Real.erf u') * (hConeZero d lam0 + r1) =
      ‖x‖ ^ p1 * Real.exp (lam0 * t - s_lam * ‖x‖) * (1 + TauCeti.Real.erf u) *
        (C_pre1 * hConeZero d lam0 * Real.exp (s_lam * ⟪xhat, z⟫_ℝ) *
          bTransition lam0 θ xhat y z + e1) := by
    have hw_pow : w ^ p1 = ‖x‖ ^ p1 * (w / ‖x‖) ^ p1 := by
      rw [Real.div_rpow hw_pos.le hx_pos.le]; field_simp
    have hexp_s : Real.exp (lam0 * t - s_lam * w) =
        Real.exp (lam0 * t - s_lam * ‖x‖) * Real.exp (s_lam * ⟪xhat, z⟫_ℝ) *
          Real.exp (s_lam * (‖x‖ - w - ⟪xhat, z⟫_ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hw_pow, hexp_s, show 1 + TauCeti.Real.erf u' = (1 + TauCeti.Real.erf u) * Q1 from
      (mul_div_cancel₀ _ herf_u_pos.ne').symm]
    dsimp [e1, W1]; ring
  have he1_bd : |e1| ≤ C_pre1 * B_ez1 * C_f1 / Real.sqrt ‖x‖ := by
    have herf_z := herf ht hθ_ub hy hz hx_erf; dsimp only at herf_z
    have hQ_sub : |Q1 - bTransition lam0 θ xhat y z| ≤ C_erf / Real.sqrt ‖x‖ := by
      rw [show Q1 - bTransition lam0 θ xhat y z =
        ((1 + TauCeti.Real.erf u') -
          (1 + TauCeti.Real.erf u) * bTransition lam0 θ xhat y z) /
          (1 + TauCeti.Real.erf u) by dsimp [Q1]; field_simp,
        abs_div, abs_of_pos herf_u_pos, div_le_iff₀ herf_u_pos]
      exact herf_z
    have hr1_ub : |hConeZero d lam0 + r1| ≤ hConeZero d lam0 + 2 * C_lap := by
      calc _ ≤ |hConeZero d lam0| + |r1| := abs_add_le _ _
        _ ≤ hConeZero d lam0 + 2 * C_lap := by
            rw [abs_of_pos hh0_pos]
            have h1 := hr1_sqrt.trans (div_le_self (by positivity) (Real.one_le_sqrt.mpr hx1))
            linarith only [h1]
    have hbr_bd : |W1 * Q1 * (hConeZero d lam0 + r1) -
        bTransition lam0 θ xhat y z * hConeZero d lam0| ≤ C_f1 / Real.sqrt ‖x‖ := by
      rw [show W1 * Q1 * (hConeZero d lam0 + r1) -
          bTransition lam0 θ xhat y z * hConeZero d lam0 =
        W1 * ((Q1 - bTransition lam0 θ xhat y z) * (hConeZero d lam0 + r1) +
          bTransition lam0 θ xhat y z * r1) +
        (W1 - 1) * (bTransition lam0 θ xhat y z * hConeZero d lam0) by ring]
      have h1 : |(Q1 - bTransition lam0 θ xhat y z) * (hConeZero d lam0 + r1)| ≤
          C_erf * (hConeZero d lam0 + 2 * C_lap) / Real.sqrt ‖x‖ := by
        rw [abs_mul]
        calc _ ≤ (C_erf / Real.sqrt ‖x‖) * (hConeZero d lam0 + 2 * C_lap) :=
              mul_le_mul hQ_sub hr1_ub (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have h2 : |bTransition lam0 θ xhat y z * r1| ≤ B_b * (2 * C_lap) / Real.sqrt ‖x‖ := by
        rw [abs_mul]
        calc _ ≤ B_b * (2 * C_lap / Real.sqrt ‖x‖) :=
              mul_le_mul hb_le hr1_sqrt (abs_nonneg _) hBb_pos.le
          _ = _ := by ring
      have hpa : |W1 * ((Q1 - bTransition lam0 θ xhat y z) * (hConeZero d lam0 + r1) +
          bTransition lam0 θ xhat y z * r1)| ≤
          B_w1 * (C_erf * (hConeZero d lam0 + 2 * C_lap) + B_b * (2 * C_lap)) /
            Real.sqrt ‖x‖ := by
        rw [abs_mul]
        have h3 := (abs_add_le _ _).trans (add_le_add h1 h2); rw [← add_div] at h3
        calc _ ≤ B_w1 * ((C_erf * (hConeZero d lam0 + 2 * C_lap) + B_b * (2 * C_lap)) /
              Real.sqrt ‖x‖) := mul_le_mul hW1_ub h3 (abs_nonneg _) hBw1_nn
          _ = _ := by ring
      have hpb : |(W1 - 1) * (bTransition lam0 θ xhat y z * hConeZero d lam0)| ≤
          E_w1 * B_b * hConeZero d lam0 / Real.sqrt ‖x‖ := by
        rw [abs_mul, abs_mul, abs_of_pos hh0_pos]
        calc _ ≤ (E_w1 / Real.sqrt ‖x‖) * (B_b * hConeZero d lam0) :=
              mul_le_mul hW1_err (mul_le_mul_of_nonneg_right hb_le hh0_pos.le) (by positivity)
                (by positivity)
          _ = _ := by ring
      have hsum := (abs_add_le _ _).trans (add_le_add hpa hpb)
      have heq_f1 : B_w1 * (C_erf * (hConeZero d lam0 + 2 * C_lap) + B_b * (2 * C_lap)) /
          Real.sqrt ‖x‖ + E_w1 * B_b * hConeZero d lam0 / Real.sqrt ‖x‖ =
          C_f1 / Real.sqrt ‖x‖ := by dsimp [C_f1]; ring
      linarith only [hsum, heq_f1]
    dsimp only [e1]
    rw [abs_mul, abs_mul, abs_of_pos hCpre1_pos, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ C_pre1 * B_ez1 * (C_f1 / Real.sqrt ‖x‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hez1_le hCpre1_pos.le) hbr_bd (abs_nonneg _)
            (mul_nonneg hCpre1_pos.le hBez1_pos.le)
      _ = _ := by ring
  exact ⟨e1, he1_bd, hT1_eq⟩

private lemma saddle_term2_perturbation {d : ℕ} {lam0 R eps1 eps0 C_lap : ℝ}
    (hlam : 0 < lam0) (hR : 0 < R) (heps1 : 0 < eps1) (heps0 : 0 < eps0)
    (hC_lap : 0 < C_lap) :
    ∃ X2 > 0, ∃ C2 > 0, ∀ {t r2 : ℝ} {x y z : EuclideanSpace ℝ (Fin d)},
      0 < t → eps1 ≤ velocityParam t (x - y) → velocityParam t (x - y) ≤ eps0⁻¹ →
      ‖y‖ ≤ R → ‖z‖ ≤ R → X2 ≤ ‖x‖ → |r2| ≤ C_lap / ‖x - z‖ →
      ∃ e2 : ℝ, |e2| ≤ C2 / ‖x - y‖ ∧
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖x - z‖ ^ (-(d : ℝ) / 2) *
          Real.exp (-‖x - z‖ ^ 2 / (2 * t)) *
          (-(dslope (hSaddle d lam0) 0 (gCone lam0 (velocityParam t (x - z)))) / 2) *
          (1 + r2) =
        p0 t (x - y) *
          ((velocityParam t (x - y)) ^ (-(d : ℝ) / 2) *
            (-(dslope (hSaddle d lam0) 0 (gCone lam0 (velocityParam t (x - y)))) / 2) *
            Real.exp (-velocityParam t (x - y) * ⟪unitDir (x - y), y - z⟫_ℝ) + e2) := by
  let s_lam := Real.sqrt (2 * lam0)
  let K_g := (s_lam + 2 * eps0⁻¹) / Real.sqrt eps1
  obtain ⟨L_ds, hL_ds, hds_lip⟩ := dslope_hSaddle_lipschitz_Icc d hlam K_g (by positivity)
  have hh1 : ContDiff ℝ 1 (hSaddle d lam0) := (contDiff_hSaddle d hlam).of_le (by simp)
  obtain ⟨M_ds0, hM_ds0⟩ := isCompact_Icc.exists_bound_of_continuousOn <|
    ((continuousOn_dslope univ_mem).mpr ⟨hh1.continuous.continuousOn,
      hh1.differentiable one_ne_zero 0⟩).mono (subset_univ (Icc (-K_g) K_g))
  let M_ds := max M_ds0 0
  let p2 : ℝ := -(d : ℝ) / 2
  let K2_exp := eps0⁻¹ * (6 * R ^ 2)
  let K_pow2 := |p2| * (2 : ℝ) ^ (|p2| + 1) * (2 * R)
  let K_g_lip := (2 * R * eps0⁻¹) * (s_lam / Real.sqrt (eps1 ^ 3) + 1 / Real.sqrt eps1)
  let B_ez2 := Real.exp (eps0⁻¹ * (2 * R))
  let E_w2 := K_pow2 + Real.exp K2_exp * K2_exp + K_pow2 * Real.exp K2_exp * K2_exp
  let B_w2 := 1 + E_w2
  let C_f2 := B_w2 * (L_ds * K_g_lip / 2 + (M_ds / 2 + L_ds * K_g_lip / 2) * (2 * C_lap)) +
    E_w2 * (M_ds / 2)
  let X2 := max (max (8 * R + 2) 1) (8 * R / (eps1 * eps0) + 1)
  have hMds_nn : 0 ≤ M_ds := le_max_right _ _
  have hK2_nn : 0 ≤ K2_exp := by dsimp [K2_exp]; positivity
  have hKp2_nn : 0 ≤ K_pow2 := by dsimp [K_pow2]; positivity
  have hKgl_pos : 0 < K_g_lip := by dsimp [K_g_lip, s_lam]; positivity
  have hBez2_pos : 0 < B_ez2 := Real.exp_pos _
  have hEw2_nn : 0 ≤ E_w2 := by dsimp [E_w2]; positivity
  have hBw2_nn : 0 ≤ B_w2 := by dsimp [B_w2]; positivity
  have hCf2_pos : 0 < C_f2 := by dsimp [C_f2, B_w2]; positivity
  refine ⟨X2, by positivity, eps1 ^ p2 * B_ez2 * C_f2, by positivity,
    fun {t r2 x y z} ht hθ_lb hθ_ub hy hz hx hr2 => ?_⟩
  set θ := velocityParam t (x - y)
  set θ' := velocityParam t (x - z)
  set α := unitDir (x - y)
  set w := ‖x - z‖
  have hx_8R : 8 * R + 2 ≤ ‖x‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx1 : 1 ≤ ‖x‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_ratio : 8 * R / (eps1 * eps0) + 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hxy_lb : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
  have hxz_lb : ‖x‖ / 2 ≤ w := by linarith [norm_sub_norm_le x z]
  have hxy_pos : 0 < ‖x - y‖ := by linarith only [hx1, hxy_lb]
  have hw_pos : 0 < w := by linarith only [hx1, hxz_lb]
  have hxy1 : 1 ≤ ‖x - y‖ := by linarith only [hx_8R, hR, hxy_lb]
  have hθ_pos : 0 < θ := lt_of_lt_of_le heps1 hθ_lb
  have hxy_eq_θt : ‖x - y‖ = θ * t := (velocityParam_mul_self ht.ne' (x - y)).symm
  have hxy_ne : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hxy_pos)
  have hw_xy_diff : |w - ‖x - y‖| ≤ 2 * R := by
    calc |w - ‖x - y‖| ≤ ‖(x - z) - (x - y)‖ := abs_norm_sub_norm_le _ _
      _ = ‖y - z‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ 2 * R := by linarith [norm_sub_le y z]
  have hθ'_diff : |θ' - θ| ≤ 2 * R * eps0⁻¹ / ‖x - y‖ := by
    rw [show θ' - θ = (w - ‖x - y‖) / t by change w / t - ‖x - y‖ / t = _; rw [sub_div],
      abs_div, abs_of_pos ht,
      show t = ‖x - y‖ / θ from (eq_div_iff hθ_pos.ne').mpr ((mul_comm t θ).trans hxy_eq_θt.symm),
      div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hw_xy_diff hθ_ub hθ_pos.le (by positivity)) hxy_pos.le
  have hθ'_lb : eps1 / 2 ≤ θ' := by
    have hsmall : 2 * R * eps0⁻¹ / ‖x - y‖ ≤ eps1 / 2 := by
      rw [div_le_iff₀ hxy_pos]
      have h2 : 8 * R ≤ ‖x‖ * (eps1 * eps0) :=
        (div_le_iff₀ (by positivity)).mp (by linarith only [hx_ratio] : 8 * R / (eps1 * eps0) ≤ ‖x‖)
      have h3 : 4 * R * eps0⁻¹ ≤ (‖x‖ / 2) * eps1 := by
        calc 4 * R * eps0⁻¹ = (8 * R) * (eps0⁻¹ / 2) := by ring
          _ ≤ (‖x‖ * (eps1 * eps0)) * (eps0⁻¹ / 2) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (‖x‖ / 2) * eps1 * (eps0 * eps0⁻¹) := by ring
          _ = (‖x‖ / 2) * eps1 := by rw [mul_inv_cancel₀ heps0.ne', mul_one]
      nlinarith only [h3, hxy_lb, heps1]
    linarith [(abs_le.mp (hθ'_diff.trans hsmall)).1]
  have hθ'_ub : θ' ≤ 2 * eps0⁻¹ := by
    have h1 : 2 * R * eps0⁻¹ / ‖x - y‖ ≤ eps0⁻¹ := by
      rw [div_le_iff₀ hxy_pos]
      have h2R_xy : 2 * R ≤ ‖x - y‖ := by linarith only [hx_8R, hxy_lb, hR]
      nlinarith [inv_pos.mpr heps0, h2R_xy]
    linarith [(abs_le.mp (hθ'_diff.trans h1)).2]
  have hg_mem : ∀ q, eps1 / 2 ≤ q → q ≤ 2 * eps0⁻¹ → gCone lam0 q ∈ Icc (-K_g) K_g := by
    intro q hq1 hq2; refine abs_le.mp ?_
    change |(s_lam - q) / Real.sqrt (2 * q)| ≤ K_g
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith only [heps1, hq1]))]
    have hnum : |s_lam - q| ≤ s_lam + 2 * eps0⁻¹ := by
      calc _ ≤ |s_lam| + |q| := abs_sub _ _
        _ ≤ s_lam + 2 * eps0⁻¹ := by
            rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by linarith only [heps1, hq1])]
            linarith only [hq2]
    exact div_le_div₀ (by dsimp [s_lam]; positivity) hnum (Real.sqrt_pos.mpr heps1)
      (Real.sqrt_le_sqrt (by linarith only [hq1]))
  have hds_diff : |(-(dslope (hSaddle d lam0) 0 (gCone lam0 θ')) / 2) -
      (-(dslope (hSaddle d lam0) 0 (gCone lam0 θ)) / 2)| ≤ L_ds * K_g_lip / 2 / ‖x - y‖ := by
    rw [show -(dslope (hSaddle d lam0) 0 (gCone lam0 θ')) / 2 -
        -(dslope (hSaddle d lam0) 0 (gCone lam0 θ)) / 2 =
        -(dslope (hSaddle d lam0) 0 (gCone lam0 θ') -
          dslope (hSaddle d lam0) 0 (gCone lam0 θ)) / 2 by ring,
      abs_div, abs_neg, abs_two]
    have h1 := hds_lip _ (hg_mem θ' hθ'_lb hθ'_ub) _
      (hg_mem θ (by linarith only [heps1, hθ_lb]) (by linarith [inv_pos.mpr heps0, hθ_ub]))
    have h3 : |dslope (hSaddle d lam0) 0 (gCone lam0 θ') -
        dslope (hSaddle d lam0) 0 (gCone lam0 θ)| ≤ L_ds * K_g_lip / ‖x - y‖ := by
      calc _ ≤ L_ds * ((s_lam / Real.sqrt (eps1 ^ 3) + 1 / Real.sqrt eps1) * |θ' - θ|) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (gCone_lip_bound hlam heps1 hθ'_lb (by linarith only [heps1, hθ_lb])) hL_ds.le)
        _ ≤ L_ds * ((s_lam / Real.sqrt (eps1 ^ 3) + 1 / Real.sqrt eps1) *
              (2 * R * eps0⁻¹ / ‖x - y‖)) := by gcongr
        _ = L_ds * K_g_lip / ‖x - y‖ := by dsimp [K_g_lip]; ring
    calc _ ≤ (L_ds * K_g_lip / ‖x - y‖) / 2 := div_le_div_of_nonneg_right h3 zero_le_two
      _ = _ := by ring
  have hds_θ_ub : |-(dslope (hSaddle d lam0) 0 (gCone lam0 θ)) / 2| ≤ M_ds / 2 := by
    rw [abs_div, abs_neg, abs_two]
    have h := hM_ds0 (gCone lam0 θ)
      (hg_mem θ (by linarith only [heps1, hθ_lb]) (by linarith [inv_pos.mpr heps0, hθ_ub]))
    rw [Real.norm_eq_abs] at h
    exact div_le_div_of_nonneg_right (h.trans (le_max_left _ _)) zero_le_two
  have hW2_err : |(w / ‖x - y‖) ^ p2 * Real.exp (-‖y - z‖ ^ 2 / (2 * t)) - 1| ≤
      E_w2 / ‖x - y‖ := by
    have hr_diff : |w / ‖x - y‖ - 1| ≤ 2 * R / ‖x - y‖ := by
      rw [show w / ‖x - y‖ - 1 = (w - ‖x - y‖) / ‖x - y‖ by field_simp,
        abs_div, abs_of_pos hxy_pos]
      exact div_le_div_of_nonneg_right hw_xy_diff hxy_pos.le
    have h4R_xy : 4 * R ≤ ‖x - y‖ := by linarith only [hx_8R, hxy_lb]
    have hpow_e : |(w / ‖x - y‖) ^ p2 - 1| ≤ K_pow2 / ‖x - y‖ := by
      calc _ ≤ |p2| * (2 : ℝ) ^ (|p2| + 1) * |w / ‖x - y‖ - 1| := abs_rpow_sub_one_le
            ((le_div_iff₀ hxy_pos).mpr (by linarith [(abs_le.mp hw_xy_diff).1, h4R_xy]))
            ((div_le_iff₀ hxy_pos).mpr (by linarith [(abs_le.mp hw_xy_diff).2, h4R_xy, hR]))
        _ ≤ |p2| * (2 : ℝ) ^ (|p2| + 1) * (2 * R / ‖x - y‖) := by gcongr
        _ = K_pow2 / ‖x - y‖ := by dsimp [K_pow2]; ring
    have ha2 : |-‖y - z‖ ^ 2 / (2 * t)| ≤ K2_exp / ‖x - y‖ := by
      rw [neg_div, abs_neg, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity),
        show t = ‖x - y‖ / θ from (eq_div_iff hθ_pos.ne').mpr ((mul_comm t θ).trans hxy_eq_θt.symm)]
      have hyz2 : ‖y - z‖ ^ 2 ≤ 4 * R ^ 2 := by
        have hyz_le : ‖y - z‖ ≤ 2 * R := by linarith [norm_sub_le y z]
        exact (pow_le_pow_left₀ (norm_nonneg _) hyz_le 2).trans_eq (by ring)
      calc ‖y - z‖ ^ 2 / (2 * (‖x - y‖ / θ)) = (‖y - z‖ ^ 2 * θ / 2) / ‖x - y‖ := by field_simp
        _ ≤ (4 * R ^ 2 * eps0⁻¹ / 2) / ‖x - y‖ := by gcongr
        _ ≤ K2_exp / ‖x - y‖ := div_le_div_of_nonneg_right
              (by have hnn : 0 ≤ R ^ 2 * eps0⁻¹ := by positivity
                  change 4 * R ^ 2 * eps0⁻¹ / 2 ≤ eps0⁻¹ * (6 * R ^ 2)
                  linarith only [hnn]) hxy_pos.le
    have hexp_e : |Real.exp (-‖y - z‖ ^ 2 / (2 * t)) - 1| ≤
        Real.exp K2_exp * K2_exp / ‖x - y‖ := by
      have h1 := abs_exp_sub_one_le hK2_nn (ha2.trans (div_le_self hK2_nn hxy1))
      calc _ ≤ Real.exp K2_exp * (K2_exp / ‖x - y‖) := h1.trans (by gcongr)
        _ = _ := by ring
    set A := (w / ‖x - y‖) ^ p2 - 1; set B := Real.exp (-‖y - z‖ ^ 2 / (2 * t)) - 1
    rw [show (w / ‖x - y‖) ^ p2 * Real.exp (-‖y - z‖ ^ 2 / (2 * t)) - 1 = A + B + A * B by
      dsimp [A, B]; ring]
    have hmul : |A * B| ≤ K_pow2 * Real.exp K2_exp * K2_exp / ‖x - y‖ := by
      rw [abs_mul]
      calc _ ≤ K_pow2 * (Real.exp K2_exp * K2_exp / ‖x - y‖) := mul_le_mul
            (hpow_e.trans (div_le_self hKp2_nn hxy1)) hexp_e (abs_nonneg _) hKp2_nn
        _ = _ := by ring
    have hsum := ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hpow_e hexp_e) hmul)
    have heq_e2 : K_pow2 / ‖x - y‖ + Real.exp K2_exp * K2_exp / ‖x - y‖ +
      K_pow2 * Real.exp K2_exp * K2_exp / ‖x - y‖ = E_w2 / ‖x - y‖ := by dsimp [E_w2]; ring
    linarith only [hsum, heq_e2]
  have hW2_ub : |(w / ‖x - y‖) ^ p2 * Real.exp (-‖y - z‖ ^ 2 / (2 * t))| ≤ B_w2 := by
    have h1 := hW2_err.trans (div_le_self hEw2_nn hxy1)
    have h2 := abs_sub_abs_le_abs_sub
      ((w / ‖x - y‖) ^ p2 * Real.exp (-‖y - z‖ ^ 2 / (2 * t))) 1
    rw [abs_one] at h2
    dsimp [B_w2]
    linarith only [h1, h2]
  have hr2_xy : |r2| ≤ 2 * C_lap / ‖x - y‖ := by
    have hw2_xy : ‖x - y‖ ≤ 2 * w := by
      have : 2 * R ≤ w := by linarith only [hx_8R, hxz_lb, hR]
      linarith [(abs_le.mp hw_xy_diff).1]
    exact hr2.trans (by rw [div_le_div_iff₀ hw_pos hxy_pos]; nlinarith only [hw2_xy, hC_lap])
  have hez2_le : Real.exp (-θ * ⟪α, y - z⟫_ℝ) ≤ B_ez2 := by
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_neg, abs_of_pos hθ_pos]
    have hyz : |⟪α, y - z⟫_ℝ| ≤ 2 * R := by
      calc _ ≤ ‖α‖ * ‖y - z‖ := abs_real_inner_le_norm _ _
        _ = 1 * ‖y - z‖ := by rw [norm_unitDir (sub_ne_zero.mpr hxy_ne)]
        _ ≤ 2 * R := by linarith [norm_sub_le y z]
    exact mul_le_mul hθ_ub hyz (abs_nonneg _) (by positivity)
  set W2 := (w / ‖x - y‖) ^ p2 * Real.exp (-‖y - z‖ ^ 2 / (2 * t))
  set D' := -(dslope (hSaddle d lam0) 0 (gCone lam0 θ')) / 2
  set D0 := -(dslope (hSaddle d lam0) 0 (gCone lam0 θ)) / 2
  set e2 := θ ^ p2 * Real.exp (-θ * ⟪α, y - z⟫_ℝ) * (W2 * D' * (1 + r2) - D0)
  have hT2_eq : (2 * Real.pi) ^ p2 * w ^ p2 * Real.exp (-w ^ 2 / (2 * t)) * D' * (1 + r2) =
      p0 t (x - y) * (θ ^ p2 * D0 * Real.exp (-θ * ⟪α, y - z⟫_ℝ) + e2) := by
    rw [p0_eq t (x - y)]
    have hpow2 : (2 * Real.pi * t) ^ p2 * θ ^ p2 * (w / ‖x - y‖) ^ p2 =
        (2 * Real.pi) ^ p2 * w ^ p2 := by
      rw [Real.mul_rpow (by positivity) ht.le, Real.div_rpow hw_pos.le hxy_pos.le]
      have hθt_pow : t ^ p2 * θ ^ p2 = ‖x - y‖ ^ p2 := by
        rw [← Real.mul_rpow ht.le hθ_pos.le, mul_comm, ← hxy_eq_θt]
      calc _ = (2 * Real.pi) ^ p2 * (t ^ p2 * θ ^ p2) * (w ^ p2 / ‖x - y‖ ^ p2) := by ring
        _ = (2 * Real.pi) ^ p2 * ‖x - y‖ ^ p2 * (w ^ p2 / ‖x - y‖ ^ p2) := by rw [hθt_pow]
        _ = (2 * Real.pi) ^ p2 * w ^ p2 := by
            have : ‖x - y‖ ^ p2 ≠ 0 := (Real.rpow_pos_of_pos hxy_pos _).ne'
            field_simp
    have hexp2 : Real.exp (-w ^ 2 / (2 * t)) =
        Real.exp (-‖x - y‖ ^ 2 / (2 * t)) * Real.exp (-θ * ⟪α, y - z⟫_ℝ) *
          Real.exp (-‖y - z‖ ^ 2 / (2 * t)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      have hxz_sq : w ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪x - y, y - z⟫_ℝ + ‖y - z‖ ^ 2 := by
        change ‖x - z‖ ^ 2 = _; rw [show x - z = (x - y) + (y - z) by abel, norm_add_sq_real]
      have hα_in : ⟪α, y - z⟫_ℝ = ‖x - y‖⁻¹ * ⟪x - y, y - z⟫_ℝ := by
        change ⟪‖x - y‖⁻¹ • (x - y), y - z⟫_ℝ = _; rw [real_inner_smul_left]
      rw [hxz_sq, hα_in, show θ = ‖x - y‖ / t from rfl]; field_simp; ring
    dsimp only [e2, W2]; rw [hexp2]
    calc _ = ((2 * Real.pi * t) ^ p2 * θ ^ p2 * (w / ‖x - y‖) ^ p2) *
            (Real.exp (-‖x - y‖ ^ 2 / (2 * t)) * Real.exp (-θ * ⟪α, y - z⟫_ℝ) *
              Real.exp (-‖y - z‖ ^ 2 / (2 * t))) * D' * (1 + r2) := by rw [hpow2]
      _ = _ := by dsimp [p2]; ring
  have he2_bd : |e2| ≤ eps1 ^ p2 * B_ez2 * C_f2 / ‖x - y‖ := by
    have hθp_le : θ ^ p2 ≤ eps1 ^ p2 := by
      dsimp [p2]; rw [neg_div, Real.rpow_neg hθ_pos.le, Real.rpow_neg heps1.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos heps1 _)
        (Real.rpow_le_rpow heps1.le hθ_lb (by positivity))
    have hD'_ub : |D'| ≤ M_ds / 2 + L_ds * K_g_lip / 2 := by
      have h1 := hds_diff.trans (div_le_self (by positivity) hxy1)
      have h2 := abs_sub_abs_le_abs_sub D' D0
      linarith only [h1, h2, hds_θ_ub]
    have hbr2 : |W2 * D' * (1 + r2) - D0| ≤ C_f2 / ‖x - y‖ := by
      rw [show W2 * D' * (1 + r2) - D0 = W2 * ((D' - D0) + D' * r2) + (W2 - 1) * D0 by ring]
      have h1 : |D' * r2| ≤ (M_ds / 2 + L_ds * K_g_lip / 2) * (2 * C_lap) / ‖x - y‖ := by
        rw [abs_mul]
        calc _ ≤ (M_ds / 2 + L_ds * K_g_lip / 2) * (2 * C_lap / ‖x - y‖) :=
              mul_le_mul hD'_ub hr2_xy (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have h2 : |W2 * ((D' - D0) + D' * r2)| ≤
          B_w2 * (L_ds * K_g_lip / 2 + (M_ds / 2 + L_ds * K_g_lip / 2) * (2 * C_lap)) /
            ‖x - y‖ := by
        rw [abs_mul]
        have hsum := (abs_add_le (D' - D0) (D' * r2)).trans (add_le_add hds_diff h1)
        rw [← add_div] at hsum
        calc _ ≤ B_w2 * ((L_ds * K_g_lip / 2 +
              (M_ds / 2 + L_ds * K_g_lip / 2) * (2 * C_lap)) / ‖x - y‖) :=
              mul_le_mul hW2_ub hsum (abs_nonneg _) hBw2_nn
          _ = _ := by ring
      have h3 : |(W2 - 1) * D0| ≤ E_w2 * (M_ds / 2) / ‖x - y‖ := by
        rw [abs_mul]
        calc _ ≤ (E_w2 / ‖x - y‖) * (M_ds / 2) :=
              mul_le_mul hW2_err hds_θ_ub (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have hsum2 := (abs_add_le _ _).trans (add_le_add h2 h3)
      have heq_f2 : B_w2 * (L_ds * K_g_lip / 2 +
          (M_ds / 2 + L_ds * K_g_lip / 2) * (2 * C_lap)) / ‖x - y‖ +
          E_w2 * (M_ds / 2) / ‖x - y‖ = C_f2 / ‖x - y‖ := by dsimp [C_f2]; ring
      linarith only [hsum2, heq_f2]
    dsimp only [e2]
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hθ_pos _), abs_of_pos (Real.exp_pos _)]
    calc _ ≤ eps1 ^ p2 * B_ez2 * (C_f2 / ‖x - y‖) :=
          mul_le_mul (mul_le_mul hθp_le hez2_le (Real.exp_pos _).le (by positivity)) hbr2
            (abs_nonneg _) (by positivity)
      _ = _ := by ring
  exact ⟨e2, he2_bd, hT2_eq⟩

private lemma saddle_pointwise_approx {d : ℕ} [NeZero d] {lam0 R eps1 eps0 : ℝ}
    (hlam : 0 < lam0) (hR : 0 < R) (heps1 : 0 < eps1) (heps0 : 0 < eps0) :
    ∃ X0 > 0, ∃ C1 > 0, ∃ C2 > 0, ∀ {t : ℝ} {x y z : EuclideanSpace ℝ (Fin d)},
      0 < t → eps1 ≤ velocityParam t (x - y) → velocityParam t (x - y) ≤ eps0⁻¹ →
      ‖y‖ ≤ R → ‖z‖ ≤ R → X0 ≤ ‖x‖ →
      ∃ e1 e2 : ℝ, |e1| ≤ C1 / Real.sqrt ‖x‖ ∧ |e2| ≤ C2 / ‖x - y‖ ∧
        ∫ s in (0 : ℝ)..t, p0 (t - s) (x - z) * Real.exp (lam0 * s) =
          ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (lam0 * t - Real.sqrt (2 * lam0) * ‖x‖) *
            (1 + TauCeti.Real.erf
              (Real.sqrt t * (Real.sqrt (2 * lam0) - velocityParam t (x - y)) / Real.sqrt 2)) *
            ((2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) * hConeZero d lam0 *
              Real.exp (Real.sqrt (2 * lam0) * ⟪unitDir x, z⟫_ℝ) *
              bTransition lam0 (velocityParam t (x - y)) (unitDir x) y z + e1) +
          p0 t (x - y) *
            ((velocityParam t (x - y)) ^ (-(d : ℝ) / 2) *
              (-(dslope (hSaddle d lam0) 0 (gCone lam0 (velocityParam t (x - y)))) / 2) *
              Real.exp (-velocityParam t (x - y) * ⟪unitDir (x - y), y - z⟫_ℝ) + e2) := by
  obtain ⟨w0, hw0, C_lap, hC_lap, hlap⟩ := halfLineGaussianIntegral_asymptotic_factored
    ((contDiff_hSaddle d hlam).of_le (by simp)) (exists_hSaddle_subGaussian_growth d hlam)
    (by obtain ⟨c0, hc0, C1, hC1, ht⟩ := exists_hSaddle_neg_tail d hlam
        exact ⟨1, zero_lt_one, c0, hc0, C1, hC1, ht⟩)
  obtain ⟨X1, hX1, C1, hC1, hT1⟩ := saddle_term1_perturbation (d := d) hlam hR heps0 hC_lap
  obtain ⟨X2, hX2, C2, hC2, hT2⟩ := saddle_term2_perturbation (d := d) hlam hR heps1 heps0 hC_lap
  let X0 := max (max X1 X2) (w0 + R + 1)
  refine ⟨X0, by positivity, C1, hC1, C2, hC2, fun {t x y z} ht hθ_lb hθ_ub hy hz hx => ?_⟩
  have hx1 : X1 ≤ ‖x‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx2 : X2 ≤ ‖x‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxw : w0 + R + 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
  set w := ‖x - z‖
  set θ' := velocityParam t (x - z)
  have hw_lb : w0 + 1 ≤ w := by linarith [norm_sub_norm_le x z, hxw, hz]
  have hw_pos : 0 < w := by linarith only [hw0, hw_lb]
  have hxz_ne : x ≠ z := sub_ne_zero.mp (norm_pos_iff.mp hw_pos)
  have hIg := integral_p0_mul_exp_eq_saddle hlam ht hxz_ne
  obtain ⟨r1, r2, hr1, hr2, hF⟩ := hlap w (by linarith only [hw_lb]) (gCone lam0 θ')
  have hu'_arg : gCone lam0 θ' * Real.sqrt w =
      Real.sqrt t * (Real.sqrt (2 * lam0) - θ') / Real.sqrt 2 := by
    change (Real.sqrt (2 * lam0) - w / t) / Real.sqrt (2 * (w / t)) * Real.sqrt w = _
    rw [Real.sqrt_mul zero_le_two (w / t), Real.sqrt_div hw_pos.le, show θ' = w / t from rfl]
    have := (Real.sqrt_pos.mpr hw_pos).ne'; have := (Real.sqrt_pos.mpr ht).ne'
    have := (Real.sqrt_pos.mpr zero_lt_two).ne'; field_simp
  have hexp2_id :
      Real.exp (lam0 * t - Real.sqrt (2 * lam0) * w) * Real.exp (-w * (gCone lam0 θ') ^ 2) =
      Real.exp (-w ^ 2 / (2 * t)) := by
    rw [← Real.exp_add]; congr 1
    change lam0 * t - Real.sqrt (2 * lam0) * w +
      -w * ((Real.sqrt (2 * lam0) - w / t) / Real.sqrt (2 * (w / t))) ^ 2 = _
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (w / t)), sub_sq,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * lam0)]
    field_simp; ring
  have hK_split : ∫ s in (0 : ℝ)..t, p0 (t - s) (x - z) * Real.exp (lam0 * s) =
      (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) *
        w ^ ((1 - (d : ℝ)) / 2) * Real.exp (lam0 * t - Real.sqrt (2 * lam0) * w) *
        (1 + TauCeti.Real.erf (Real.sqrt t * (Real.sqrt (2 * lam0) - θ') / Real.sqrt 2)) *
        (hConeZero d lam0 + r1) +
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * w ^ (-(d : ℝ) / 2) * Real.exp (-w ^ 2 / (2 * t)) *
        (-(dslope (hSaddle d lam0) 0 (gCone lam0 θ')) / 2) * (1 + r2) := by
    rw [hIg, hF, hu'_arg, hSaddle_zero d hlam]
    have hpow_w1 : w ^ (1 - (d : ℝ) / 2) / Real.sqrt w = w ^ ((1 - (d : ℝ)) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hw_pos]; congr 1; ring
    have hpow_w2 : w ^ (1 - (d : ℝ) / 2) / w = w ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_sub_one hw_pos.ne']; congr 1; ring
    have hpi_const : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sqrt Real.pi / 2) =
        (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
      have h2pi : (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) =
          (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sqrt 2 * Real.sqrt Real.pi) := by
        rw [← Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
        congr 1; ring
      have h2_32 : (2 : ℝ) ^ (-(3 : ℝ) / 2) * Real.sqrt 2 = 1 / 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add zero_lt_two,
          show -(3 : ℝ) / 2 + 1 / 2 = -1 by ring, Real.rpow_neg_one]; ring
      rw [h2pi]
      linear_combination (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.sqrt Real.pi * (-h2_32)
    calc _ = ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sqrt Real.pi / 2)) *
            (w ^ (1 - (d : ℝ) / 2) / Real.sqrt w) *
            Real.exp (lam0 * t - Real.sqrt (2 * lam0) * w) *
            (1 + TauCeti.Real.erf (Real.sqrt t * (Real.sqrt (2 * lam0) - θ') / Real.sqrt 2)) *
            (hConeZero d lam0 + r1) +
          (2 * Real.pi) ^ (-(d : ℝ) / 2) * (w ^ (1 - (d : ℝ) / 2) / w) *
            (Real.exp (lam0 * t - Real.sqrt (2 * lam0) * w) *
              Real.exp (-w * (gCone lam0 θ') ^ 2)) *
            (-(dslope (hSaddle d lam0) 0 (gCone lam0 θ')) / 2) * (1 + r2) := by ring
      _ = _ := by rw [hpi_const, hpow_w1, hpow_w2, hexp2_id]
  obtain ⟨e1, he1_bd, hT1_eq⟩ := hT1 ht hθ_ub hy hz hx1 hr1
  obtain ⟨e2, he2_bd, hT2_eq⟩ := hT2 ht hθ_lb hθ_ub hy hz hx2 hr2
  exact ⟨e1, e2, he1_bd, he2_bd, by rw [hK_split, hT1_eq, hT2_eq]⟩

/-- Uniform saddle-point asymptotic expansion (`\label{AC}`) of the principal-eigenmode Duhamel
integral `A(t, x, y) = ∫₀ᵗ ∫ p₀(t - s, x - z) v(z) (exp(λ₀ s) ψ(z) ψ(y)) dz ds` in any
sector `0 < eps1 ≤ velocityParam t (x - y) ≤ eps0⁻¹` for `‖y‖ ≤ R` and large `‖x‖`. -/
theorem saddlePoint_duhamel_asymptotic {d : ℕ} [NeZero d] {lam0 R M eps1 eps0 : ℝ}
    (hlam : 0 < lam0) (hR : 0 < R) (heps1 : 0 < eps1) (heps0 : 0 < eps0)
    {v ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    (hvM : ∀ z, |v z| ≤ M) (hv_supp : ∀ z, R < ‖z‖ → v z = 0)
    (hψ : ContinuousOn ψ (Metric.closedBall 0 R)) :
    ∃ X0 > 0, ∃ C_rem > 0, ∀ {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
      0 < t → eps1 ≤ velocityParam t (x - y) → velocityParam t (x - y) ≤ eps0⁻¹ →
      ‖y‖ ≤ R → X0 ≤ ‖x‖ →
      ∃ err1 err2 : ℝ, |err1| ≤ C_rem / Real.sqrt ‖x‖ ∧ |err2| ≤ C_rem / ‖x - y‖ ∧
        ∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z * (Real.exp (lam0 * s) * ψ z * ψ y) =
          ψ y * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (lam0 * t - Real.sqrt (2 * lam0) * ‖x‖) *
            (1 + TauCeti.Real.erf
              (Real.sqrt t * (Real.sqrt (2 * lam0) - velocityParam t (x - y)) / Real.sqrt 2)) *
            (gamma1Coeff d lam0 v ψ (velocityParam t (x - y)) (unitDir x) y + err1) +
          p0 t (x - y) *
            (gamma2Coeff d lam0 v ψ (velocityParam t (x - y)) (unitDir (x - y)) y + err2) := by
  obtain ⟨X0, hX0, C1, hC1, C2, hC2, hpt⟩ := saddle_pointwise_approx (d := d) hlam hR heps1 heps0
  obtain ⟨Mψ0, hMψ0⟩ := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    |>.exists_bound_of_continuousOn hψ
  let Mψ := max Mψ0 0; let Mv := max M 0
  have hMψ_nn : 0 ≤ Mψ := le_max_right _ _
  have hMv_nn : 0 ≤ Mv := le_max_right _ _
  let Vball := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)).toReal
  let I_mvψ := Mv * Mψ * Vball
  have hI_mvψ_nn : 0 ≤ I_mvψ := by dsimp [I_mvψ, Vball]; positivity
  let C_rem := C1 * I_mvψ + Mψ * C2 * I_mvψ + 1
  have hC_rem_pos : 0 < C_rem := by dsimp [C_rem]; positivity
  refine ⟨max X0 (2 * R + 1), by positivity, C_rem, hC_rem_pos,
    fun {t x y} ht hθ_lb hθ_ub hy hx => ?_⟩
  set θ := velocityParam t (x - y); set α := unitDir (x - y); set xhat := unitDir x
  have hx0 : X0 ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans hx)
  have hxy_pos : 0 < ‖x - y‖ := by
    have : 2 * R + 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
    linarith [norm_sub_norm_le x y]
  have hvψ_aesm := aestronglyMeasurable_mul_of_supp hv hv_supp hψ
  have hy_ball : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hψy_le : |ψ y| ≤ Mψ :=
    le_trans (by simpa [Real.norm_eq_abs] using hMψ0 y hy_ball) (le_max_left _ _)
  let K_int : EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
    ∫ s in (0 : ℝ)..t, p0 (t - s) (x - z) * Real.exp (lam0 * s)
  have hprod_int := saddle_fubini_integrable hlam ht hv hvM hv_supp hψ x
  have hK_meas : AEStronglyMeasurable (fun z => K_int z * (v z * ψ z)) volume := by
    have heq : (fun z => ∫ s in uIoc 0 t,
        p0 (t - s) (x - z) * Real.exp (lam0 * s) * (v z * ψ z)) =
        fun z => K_int z * (v z * ψ z) := funext fun z => by
      dsimp [K_int]; rw [Set.uIoc_of_le ht.le, ← intervalIntegral.integral_of_le ht.le,
        intervalIntegral.integral_mul_const]
    exact heq ▸ hprod_int.integral_prod_right.aestronglyMeasurable
  have hfubini : ∫ s in (0 : ℝ)..t, ∫ z,
        p0 (t - s) (x - z) * v z * (Real.exp (lam0 * s) * ψ z * ψ y) =
      ψ y * ∫ z, K_int z * (v z * ψ z) := by
    have hrew : (∫ s in (0 : ℝ)..t, ∫ z,
          p0 (t - s) (x - z) * v z * (Real.exp (lam0 * s) * ψ z * ψ y)) =
        ψ y * ∫ s in (0 : ℝ)..t, ∫ z,
          p0 (t - s) (x - z) * Real.exp (lam0 * s) * (v z * ψ z) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← integral_const_mul]; congr 1 with z; ring
    rw [hrew, intervalIntegral_integral_swap hprod_int]; congr 1; congr 1 with z
    rw [intervalIntegral.integral_mul_const]
  let P1 := ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (lam0 * t - Real.sqrt (2 * lam0) * ‖x‖) *
    (1 + TauCeti.Real.erf (Real.sqrt t * (Real.sqrt (2 * lam0) - θ) / Real.sqrt 2))
  let G1 : EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
    (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) * hConeZero d lam0 *
      Real.exp (Real.sqrt (2 * lam0) * ⟪xhat, z⟫_ℝ) * bTransition lam0 θ xhat y z
  let G2 : EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
    θ ^ (-(d : ℝ) / 2) * (-(dslope (hSaddle d lam0) 0 (gCone lam0 θ)) / 2) *
      Real.exp (-θ * ⟪α, y - z⟫_ℝ)
  have hP1_pos : 0 < P1 := mul_pos (mul_pos (Real.rpow_pos_of_pos hx_pos _) (Real.exp_pos _))
    (neg_lt_iff_pos_add'.mp (TauCeti.Real.neg_one_lt_erf _))
  have hint_compact : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous f →
      Integrable (fun z => f z * (v z * ψ z)) := fun {f} hf => by
    obtain ⟨Kf0, hKf0⟩ := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R
      |>.exists_bound_of_continuousOn hf.continuousOn
    refine ((integrableOn_const (μ := volume)
      (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (hs := measure_closedBall_lt_top.ne)
      (C := max Kf0 0 * Mv * Mψ)).integrable_indicator measurableSet_closedBall).mono'
      (hf.aestronglyMeasurable.mul hvψ_aesm) (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · rw [indicator_of_mem hz, Real.norm_eq_abs, ← mul_assoc, abs_mul, abs_mul]
      exact mul_le_mul
        (mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using hKf0 z hz) (le_max_left _ _))
          ((hvM z).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
        (le_trans (by simpa [Real.norm_eq_abs] using hMψ0 z hz) (le_max_left _ _))
        (abs_nonneg _) (mul_nonneg (le_max_right _ _) hMv_nn)
    · simp [hz, hv_supp z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)]
  have hG1_int : Integrable (fun z => G1 z * (v z * ψ z)) :=
    hint_compact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.inner continuous_id)))).mul
      ((continuous_bTransition (d := d) lam0).comp (continuous_const.prodMk
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))))
  have hG2_int : Integrable (fun z => G2 z * (v z * ψ z)) :=
    hint_compact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.inner (continuous_const.sub continuous_id)))))
  let R_int : EuclideanSpace ℝ (Fin d) → ℝ := fun z => K_int z - P1 * G1 z - p0 t (x - y) * G2 z
  have hR_bound : ∀ z, ‖R_int z * (v z * ψ z)‖ ≤
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
        (fun _ => (P1 * (C1 / Real.sqrt ‖x‖) + p0 t (x - y) * (C2 / ‖x - y‖)) * (Mv * Mψ)) z := by
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_mul]
      obtain ⟨e1, e2, he1, he2, hKz⟩ := hpt ht hθ_lb hθ_ub hy
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) hx0
      have hRz : R_int z = P1 * e1 + p0 t (x - y) * e2 := by
        dsimp only [R_int, K_int, P1, G1, G2, θ, α, xhat] at hKz ⊢
        linarith only [hKz]
      have hR1 : |R_int z| ≤ P1 * (C1 / Real.sqrt ‖x‖) + p0 t (x - y) * (C2 / ‖x - y‖) := by
        rw [hRz]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos hP1_pos]; exact mul_le_mul_of_nonneg_left he1 hP1_pos.le
        · rw [abs_mul, abs_of_pos (p0_pos ht _)]
          exact mul_le_mul_of_nonneg_left he2 (p0_pos ht _).le
      exact mul_le_mul hR1 (mul_le_mul ((hvM z).trans (le_max_left _ _))
        (le_trans (by simpa [Real.norm_eq_abs] using hMψ0 z hz) (le_max_left _ _))
        (abs_nonneg _) hMv_nn) (by positivity)
        (add_nonneg (mul_nonneg hP1_pos.le (by positivity))
          (mul_nonneg (p0_pos ht _).le (by positivity)))
    · simp [hz, hv_supp z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)]
  have hB_int : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
      (fun _ => (P1 * (C1 / Real.sqrt ‖x‖) + p0 t (x - y) * (C2 / ‖x - y‖)) * (Mv * Mψ))) :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hR_int : Integrable (fun z => R_int z * (v z * ψ z)) := by
    have haesm : AEStronglyMeasurable (fun z => R_int z * (v z * ψ z)) volume := by
      rw [show (fun z => R_int z * (v z * ψ z)) = fun z =>
        K_int z * (v z * ψ z) - P1 * (G1 z * (v z * ψ z)) -
          p0 t (x - y) * (G2 z * (v z * ψ z)) from funext fun z => by dsimp [R_int]; ring]
      exact (hK_meas.sub (hG1_int.aestronglyMeasurable.const_mul _)).sub
        (hG2_int.aestronglyMeasurable.const_mul _)
    exact hB_int.mono' haesm (ae_of_all _ hR_bound)
  set I_R := ∫ z, R_int z * (v z * ψ z)
  have hI_R_le : |I_R| ≤ P1 * (C1 * I_mvψ / Real.sqrt ‖x‖) +
      p0 t (x - y) * (C2 * I_mvψ / ‖x - y‖) := by
    have hnorm := norm_integral_le_of_norm_le hB_int (ae_of_all _ hR_bound)
    rw [Real.norm_eq_abs, integral_indicator measurableSet_closedBall, setIntegral_const,
      smul_eq_mul, measureReal_def] at hnorm
    refine hnorm.trans_eq ?_; dsimp [I_mvψ, Vball]; ring
  have hK_total : ∫ z, K_int z * (v z * ψ z) =
      P1 * (∫ z, G1 z * (v z * ψ z)) + p0 t (x - y) * (∫ z, G2 z * (v z * ψ z)) + I_R := by
    have hG12_int : Integrable (fun z =>
        P1 * (G1 z * (v z * ψ z)) + p0 t (x - y) * (G2 z * (v z * ψ z))) :=
      (hG1_int.const_mul P1).add (hG2_int.const_mul (p0 t (x - y)))
    rw [show (fun z => K_int z * (v z * ψ z)) = fun z =>
      (P1 * (G1 z * (v z * ψ z)) + p0 t (x - y) * (G2 z * (v z * ψ z))) +
        R_int z * (v z * ψ z) from funext fun z => by dsimp [R_int]; ring,
      integral_add hG12_int hR_int,
      integral_add (hG1_int.const_mul P1) (hG2_int.const_mul (p0 t (x - y))),
      integral_const_mul, integral_const_mul]
  have hG1_eq : ∫ z, G1 z * (v z * ψ z) = gamma1Coeff d lam0 v ψ θ xhat y := by
    rw [gamma1Coeff_def, ← integral_const_mul]; congr 1 with z; dsimp [G1]; ring
  have hG2_eq : ψ y * ∫ z, G2 z * (v z * ψ z) = gamma2Coeff d lam0 v ψ θ α y := by
    rw [gamma2Coeff_def, ← integral_const_mul, ← integral_const_mul]; congr 1 with z
    dsimp [G2]; ring
  let W_tot := P1 * (C1 * I_mvψ / Real.sqrt ‖x‖) + p0 t (x - y) * (C2 * I_mvψ / ‖x - y‖)
  by_cases hW0 : W_tot = 0
  · have hIR0 : I_R = 0 := abs_eq_zero.mp (le_antisymm (hI_R_le.trans_eq hW0) (abs_nonneg _))
    refine ⟨0, 0, by rw [abs_zero]; positivity, by rw [abs_zero]; positivity, ?_⟩
    rw [hfubini, hK_total, hIR0, add_zero, mul_add, hG1_eq]
    have h2 : ψ y * (p0 t (x - y) * ∫ z, G2 z * (v z * ψ z)) =
        p0 t (x - y) * gamma2Coeff d lam0 v ψ θ α y := by rw [← hG2_eq]; ring
    rw [h2]; dsimp [P1]; ring
  · have hW_pos : 0 < W_tot := lt_of_le_of_ne (add_nonneg
      (mul_nonneg hP1_pos.le (by positivity))
      (mul_nonneg (p0_pos ht _).le (by positivity))) (Ne.symm hW0)
    set q := I_R / W_tot
    have hq_le1 : |q| ≤ 1 := by rw [abs_div, abs_of_pos hW_pos, div_le_one hW_pos]; exact hI_R_le
    have hc1_nn : 0 ≤ C1 * I_mvψ / Real.sqrt ‖x‖ := by positivity
    have hc2_nn : 0 ≤ C2 * I_mvψ / ‖x - y‖ := by positivity
    refine ⟨q * (C1 * I_mvψ / Real.sqrt ‖x‖), ψ y * q * (C2 * I_mvψ / ‖x - y‖), ?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg hc1_nn]
      exact (mul_le_of_le_one_left hc1_nn hq_le1).trans
        (div_le_div_of_nonneg_right
          (by have hnn : 0 ≤ Mψ * C2 * I_mvψ := by positivity
              change C1 * I_mvψ ≤ C1 * I_mvψ + Mψ * C2 * I_mvψ + 1
              linarith only [hnn])
          (Real.sqrt_nonneg _))
    · rw [abs_mul, abs_mul, abs_of_nonneg hc2_nn]
      have h1 : |ψ y| * |q| ≤ Mψ := (mul_le_of_le_one_right (abs_nonneg _) hq_le1).trans hψy_le
      calc |ψ y| * |q| * (C2 * I_mvψ / ‖x - y‖)
          ≤ Mψ * (C2 * I_mvψ / ‖x - y‖) := mul_le_mul_of_nonneg_right h1 hc2_nn
        _ = Mψ * C2 * I_mvψ / ‖x - y‖ := by ring
        _ ≤ C_rem / ‖x - y‖ := div_le_div_of_nonneg_right
              (by have hnn : 0 ≤ C1 * I_mvψ := by positivity
                  change Mψ * C2 * I_mvψ ≤ C1 * I_mvψ + Mψ * C2 * I_mvψ + 1
                  linarith only [hnn]) hxy_pos.le
    · have hIR_split : ψ y * I_R = ψ y * P1 * (q * (C1 * I_mvψ / Real.sqrt ‖x‖)) +
          p0 t (x - y) * (ψ y * q * (C2 * I_mvψ / ‖x - y‖)) := by
        rw [show I_R = q * W_tot from (div_mul_cancel₀ I_R hW_pos.ne').symm]
        dsimp [W_tot]; ring
      rw [hfubini, hK_total, mul_add, mul_add, hIR_split, hG1_eq]
      have h2 : ψ y * (p0 t (x - y) * ∫ z, G2 z * (v z * ψ z)) =
          p0 t (x - y) * gamma2Coeff d lam0 v ψ θ α y := by rw [← hG2_eq]; ring
      rw [h2]; dsimp [P1]; ring

end Papers.arxiv_2106_13307

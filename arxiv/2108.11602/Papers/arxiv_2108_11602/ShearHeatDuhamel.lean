module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.LinearEstimates
public import Papers.arxiv_2108_11602.NonlinearBridge

import PaperLib.Analysis.Semigroups.Duhamel
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Resolvent.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Zero-Mode Heat Semigroup and Reynolds-Stress Duhamel Operator

Explicit Fourier-multiplier characterization of `modePoiseuilleSemigroup ν hν 0`, band-limited
cutoff `modeFreqCutoff`, the Reynolds-stress Duhamel operator `shearModeForceCLM`, and the
strip-level shear velocity operator `shearVelDuhamel` under standard Lean axioms.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2108_11602

/-! ## Section 1: Elementary Heat-Kernel Bounds and `modeHeatOp` -/

private lemma abs_mul_exp_neg_sq_le (r : ℝ) : |r| * Real.exp (-(r ^ 2)) ≤ 1 / 2 := by
  have h1 : 2 * |r| ≤ 1 + r ^ 2 := by nlinarith [sq_abs r, sq_nonneg (|r| - 1)]
  have h2 : 1 + r ^ 2 ≤ Real.exp (r ^ 2) := by simpa [add_comm] using Real.add_one_le_exp (r ^ 2)
  rw [Real.exp_neg]; exact ((mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr
    (Real.exp_pos _).le)).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2
    zero_le_two) (inv_nonneg.mpr (Real.exp_pos _).le))).trans_eq (by field_simp)

private lemma sq_mul_exp_neg_sq_le (r : ℝ) : r ^ 2 * Real.exp (-(r ^ 2)) ≤ 1 := by
  have h2 : 1 + r ^ 2 ≤ Real.exp (r ^ 2) := by simpa [add_comm] using Real.add_one_le_exp (r ^ 2)
  rw [Real.exp_neg]; exact (mul_le_mul_of_nonneg_right (by linarith)
    (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq (mul_inv_cancel₀ (Real.exp_pos _).ne')

private def modeHeatMultiplier (ν t ξ : ℝ) : ℂ :=
  (Real.exp (-max ν 0 * (2 * Real.pi * ξ) ^ 2 * max t 0) : ℂ)

/-- Explicit Fourier-multiplier heat operator $\exp(\nu t \partial_y^2)$ on `ModeL2`. -/
def modeHeatOp (ν t : ℝ) : ModeL2 →L[ℂ] ModeL2 :=
  modeFourierMultiplier
    (fun ξ : ℝ ↦ (Real.exp (-max ν 0 * (2 * Real.pi * ξ) ^ 2 * max t 0) : ℂ))
    (by fun_prop) 1 zero_le_one (Eventually.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [le_max_right ν 0, le_max_right t 0, sq_nonneg (2 * Real.pi * ξ),
        mul_nonneg (le_max_right ν 0) (sq_nonneg (2 * Real.pi * ξ))])

lemma modeHeatOp_def (ν t : ℝ) :
    modeHeatOp ν t =
      modeFourierMultiplier
        (fun ξ : ℝ ↦ (Real.exp (-max ν 0 * (2 * Real.pi * ξ) ^ 2 * max t 0) : ℂ))
        (by fun_prop) 1 zero_le_one (Eventually.of_forall fun ξ ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          nlinarith [le_max_right ν 0, le_max_right t 0, sq_nonneg (2 * Real.pi * ξ),
            mul_nonneg (le_max_right ν 0) (sq_nonneg (2 * Real.pi * ξ))]) := by rfl

private lemma coeFn_modeFourier_modeHeatOp_raw (ν t : ℝ) (w : ModeL2) :
    (modeFourier (modeHeatOp ν t w) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ modeHeatMultiplier ν t ξ * modeFourier w ξ := by
  rw [modeHeatOp_def]; exact coeFn_modeFourier_modeFourierMultiplier _ _ _ _ _ w

theorem coeFn_modeFourier_modeHeatOp {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (w : ModeL2) :
    (modeFourier (modeHeatOp ν t w) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (Real.exp (-ν * (2 * Real.pi * ξ) ^ 2 * t) : ℂ) * modeFourier w ξ := by
  filter_upwards [coeFn_modeFourier_modeHeatOp_raw ν t w] with ξ hξ
  simpa only [modeHeatMultiplier, max_eq_left hν, max_eq_left ht] using hξ

theorem norm_modeHeatOp_le (ν t : ℝ) : ‖modeHeatOp ν t‖ ≤ 1 := by
  rw [modeHeatOp_def]; exact norm_modeFourierMultiplier_le _ _ _ _ _

theorem norm_modeHeatOp_apply_le (ν t : ℝ) (w : ModeL2) : ‖modeHeatOp ν t w‖ ≤ ‖w‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_modeHeatOp_le ν t))

theorem modeHeatOp_of_nonpos (ν : ℝ) {t : ℝ} (ht : t ≤ 0) :
    modeHeatOp ν t = ContinuousLinearMap.id ℂ ModeL2 := by
  ext1 w; apply modeFourier.injective; refine Lp.ext ?_
  filter_upwards [coeFn_modeFourier_modeHeatOp_raw ν t w] with ξ hξ
  simpa [modeHeatMultiplier, max_eq_right ht] using hξ

theorem modeHeatOp_zero (ν : ℝ) : modeHeatOp ν 0 = ContinuousLinearMap.id ℂ ModeL2 :=
  modeHeatOp_of_nonpos ν le_rfl

theorem modeHeatOp_add {ν s t : ℝ} (hν : 0 ≤ ν) (hs : 0 ≤ s) (ht : 0 ≤ t) (w : ModeL2) :
    modeHeatOp ν (s + t) w = modeHeatOp ν s (modeHeatOp ν t w) := by
  apply modeFourier.injective; refine Lp.ext ?_
  filter_upwards [coeFn_modeFourier_modeHeatOp hν (add_nonneg hs ht) w,
    coeFn_modeFourier_modeHeatOp hν hs (modeHeatOp ν t w),
    coeFn_modeFourier_modeHeatOp hν ht w] with ξ hst h1 h2
  rw [hst, h1, h2, show -ν * (2 * Real.pi * ξ) ^ 2 * (s + t) =
    (-ν * (2 * Real.pi * ξ) ^ 2 * s) + (-ν * (2 * Real.pi * ξ) ^ 2 * t) by ring, Real.exp_add]
  push_cast; ring

theorem modeHeatOp_modeConj (ν t : ℝ) (w : ModeL2) :
    modeHeatOp ν t (modeConj w) = modeConj (modeHeatOp ν t w) := by
  apply modeFourier.injective; refine Lp.ext ?_
  filter_upwards [coeFn_modeFourier_modeHeatOp_raw ν t (modeConj w), coeFn_modeFourier_modeConj w,
    coeFn_modeFourier_modeConj (modeHeatOp ν t w),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      (coeFn_modeFourier_modeHeatOp_raw ν t w)] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_mul]; congr 1
  simp only [modeHeatMultiplier, Complex.conj_ofReal]; congr 2; ring

theorem inner_modeHeatOp_left (ν t : ℝ) (u v : ModeL2) :
    ⟪modeHeatOp ν t u, v⟫_ℂ = ⟪u, modeHeatOp ν t v⟫_ℂ := by
  rw [← modeFourier.inner_map_map, ← modeFourier.inner_map_map u]; simp only [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_modeFourier_modeHeatOp_raw ν t u,
    coeFn_modeFourier_modeHeatOp_raw ν t v] with ξ hξu hξv
  rw [hξu, hξv]; simp only [RCLike.inner_apply, map_mul, modeHeatMultiplier, Complex.conj_ofReal]
  ring

theorem memModeH1_modeHeatOp {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) {w : ModeL2}
    (hw : MemModeH1 w) : MemModeH1 (modeHeatOp ν t w) := by
  rw [memModeH1_iff] at hw ⊢
  refine hw.mono (Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [coeFn_modeFourier_modeHeatOp hν ht w] with ξ hξ
  rw [hξ, ← mul_assoc, mul_comm (ξ : ℂ), mul_assoc, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (by nlinarith [mul_nonneg hν (sq_nonneg (2 * Real.pi * ξ))]))

theorem memModeH1_modeHeatOp_of_pos {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (w : ModeL2) :
    MemModeH1 (modeHeatOp ν t w) := by
  rw [memModeH1_iff]
  refine ((Lp.memLp (modeFourier w)).const_mul ((4 * Real.pi * Real.sqrt (ν * t))⁻¹ : ℂ)).mono
    (Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [coeFn_modeFourier_modeHeatOp hν.le ht.le w] with ξ hξ
  have hsqt : 0 < Real.sqrt (ν * t) := Real.sqrt_pos.mpr (mul_pos hν ht)
  have hr := abs_mul_exp_neg_sq_le (Real.sqrt (ν * t) * (2 * Real.pi * ξ))
  rw [show (Real.sqrt (ν * t) * (2 * Real.pi * ξ)) ^ 2 = ν * (2 * Real.pi * ξ) ^ 2 * t by
    rw [mul_pow, Real.sq_sqrt (mul_pos hν ht).le]; ring, abs_mul, abs_of_pos hsqt, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hr
  have hbound : |ξ| * Real.exp (-ν * (2 * Real.pi * ξ) ^ 2 * t) ≤
      (4 * Real.pi * Real.sqrt (ν * t))⁻¹ := by
    rw [show |ξ| * Real.exp (-ν * (2 * Real.pi * ξ) ^ 2 * t) = (Real.sqrt (ν * t) *
        (2 * Real.pi * |ξ|) * Real.exp (-ν * (2 * Real.pi * ξ) ^ 2 * t)) /
        (2 * Real.pi * Real.sqrt (ν * t)) by field_simp]
    exact (div_le_div_of_nonneg_right (by simpa only [mul_assoc, neg_mul] using hr)
      (by positivity)).trans_eq (by rw [← one_div]; ring)
  rw [hξ, ← mul_assoc]; simp only [norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos Real.pi_pos, abs_of_pos hsqt]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

theorem memModeH2_modeHeatOp {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) {w : ModeL2}
    (hw : MemModeH2 w) : MemModeH2 (modeHeatOp ν t w) := by
  rw [memModeH2_iff] at hw ⊢
  refine hw.mono ((Complex.continuous_ofReal.pow 2).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [coeFn_modeFourier_modeHeatOp hν ht w] with ξ hξ
  rw [hξ, ← mul_assoc, mul_comm ((ξ : ℂ) ^ 2), mul_assoc, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (by nlinarith [mul_nonneg hν (sq_nonneg (2 * Real.pi * ξ))]))

theorem memModeH2_modeHeatOp_of_pos {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (w : ModeL2) :
    MemModeH2 (modeHeatOp ν t w) := by
  rw [memModeH2_iff]
  refine ((Lp.memLp (modeFourier w)).const_mul (((2 * Real.pi) ^ 2 * ν * t)⁻¹ : ℂ)).mono
    ((Complex.continuous_ofReal.pow 2).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [coeFn_modeFourier_modeHeatOp hν.le ht.le w] with ξ hξ
  have hr := sq_mul_exp_neg_sq_le (Real.sqrt (ν * t) * (2 * Real.pi * ξ))
  rw [show (Real.sqrt (ν * t) * (2 * Real.pi * ξ)) ^ 2 = ν * (2 * Real.pi * ξ) ^ 2 * t by
    rw [mul_pow, Real.sq_sqrt (mul_pos hν ht).le]; ring] at hr
  have hbound : |ξ| ^ 2 * Real.exp (-ν * (2 * Real.pi * ξ) ^ 2 * t) ≤
      ((2 * Real.pi) ^ 2 * ν * t)⁻¹ := by
    rw [show |ξ| ^ 2 * Real.exp (-ν * (2 * Real.pi * ξ) ^ 2 * t) =
        (ν * (2 * Real.pi * ξ) ^ 2 * t * Real.exp (-ν * (2 * Real.pi * ξ) ^ 2 * t)) /
          ((2 * Real.pi) ^ 2 * ν * t) by rw [sq_abs]; field_simp, ← one_div]
    exact div_le_div_of_nonneg_right (by simpa only [neg_mul] using hr) (by positivity)
  rw [hξ, ← mul_assoc]; simp only [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos Real.pi_pos,
    abs_of_pos hν, abs_of_pos ht]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

theorem modeDerivY_modeHeatOp {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) {w : ModeL2}
    (hw : MemModeH1 w) : modeDerivY (modeHeatOp ν t w) = modeHeatOp ν t (modeDerivY w) := by
  apply modeFourier.injective; refine Lp.ext ?_
  filter_upwards [coeFn_modeFourier_modeDerivY (memModeH1_modeHeatOp hν ht hw),
    coeFn_modeFourier_modeHeatOp hν ht w, coeFn_modeFourier_modeHeatOp hν ht (modeDerivY w),
    coeFn_modeFourier_modeDerivY hw] with ξ h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring

theorem modeDerivY2_modeHeatOp {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) {w : ModeL2}
    (hw : MemModeH2 w) : modeDerivY2 (modeHeatOp ν t w) = modeHeatOp ν t (modeDerivY2 w) := by
  apply modeFourier.injective; refine Lp.ext ?_
  filter_upwards [coeFn_modeFourier_modeDerivY2 (memModeH2_modeHeatOp hν ht hw),
    coeFn_modeFourier_modeHeatOp hν ht w, coeFn_modeFourier_modeHeatOp hν ht (modeDerivY2 w),
    coeFn_modeFourier_modeDerivY2 hw] with ξ h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring

private lemma tendsto_modeFourierMultiplier_seq {u : ℕ → ℝ → ℂ} {m : ℝ → ℂ}
    {T : ℕ → ModeL2 →L[ℂ] ModeL2} {T₀ : ModeL2 →L[ℂ] ModeL2} (w : ModeL2)
    (hTu : ∀ n, (modeFourier (T n w) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ u n ξ * modeFourier w ξ)
    (hT₀ : (modeFourier (T₀ w) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ m ξ * modeFourier w ξ)
    (hm : ∀ n, AEStronglyMeasurable (u n) volume) (hm₀ : AEStronglyMeasurable m volume)
    {C : ℝ} (_hC : 0 ≤ C) (hub : ∀ n, ∀ᵐ ξ, ‖u n ξ‖ ≤ C) (hmb : ∀ᵐ ξ, ‖m ξ‖ ≤ C)
    (hpt : ∀ᵐ ξ, Tendsto (fun n ↦ u n ξ) atTop (𝓝 (m ξ))) :
    Tendsto (fun n ↦ T n w) atTop (𝓝 (T₀ w)) := by
  have heq : ∀ n : ℕ, ‖T n w - T₀ w‖ ^ 2 = ∫ ξ : ℝ, ‖(u n ξ - m ξ) * modeFourier w ξ‖ ^ 2 :=
    fun n ↦ by
      rw [← modeFourier.norm_map, map_sub, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (modeFourier (T n w)) (modeFourier (T₀ w)), hTu n, hT₀]
        with ξ hsub hn h0
      rw [hsub, Pi.sub_apply, hn, h0, sub_mul]
  have hnorm : Tendsto (fun n ↦ ‖T n w - T₀ w‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [heq]; conv_rhs => rw [← integral_zero (α := ℝ) (G := ℝ) (μ := volume)]
    refine tendsto_integral_of_dominated_convergence (fun ξ ↦ (2 * C) ^ 2 * ‖modeFourier w ξ‖ ^ 2)
      (fun n ↦ (((hm n).sub hm₀).mul (Lp.aestronglyMeasurable _)).norm.pow 2)
      ((Lp.memLp (modeFourier w)).norm.integrable_sq.const_mul _) (fun n ↦ by
        filter_upwards [hub n, hmb] with ξ h1 h2
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul]
        exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
          (by linarith : ‖u n ξ‖ + ‖m ξ‖ ≤ 2 * C)) (norm_nonneg _)) 2).trans_eq
          (by rw [mul_pow]))
      (by filter_upwards [hpt] with ξ hξ
          simpa using (((hξ.sub (tendsto_const_nhds (x := m ξ))).mul
            (tendsto_const_nhds (x := modeFourier w ξ))).norm.pow 2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hnorm

theorem continuous_modeHeatOp (ν : ℝ) (w : ModeL2) : Continuous (fun t : ℝ ↦ modeHeatOp ν t w) := by
  rw [continuous_iff_seqContinuous]; intro u t hu
  have hcont : ∀ s, Continuous (modeHeatMultiplier ν s) := fun s ↦ by
    unfold modeHeatMultiplier; fun_prop
  have hle : ∀ s ξ, ‖modeHeatMultiplier ν s ξ‖ ≤ 1 := fun s ξ ↦ by
    unfold modeHeatMultiplier
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [le_max_right ν 0, le_max_right s 0, sq_nonneg (2 * Real.pi * ξ),
      mul_nonneg (le_max_right ν 0) (sq_nonneg (2 * Real.pi * ξ))]
  exact tendsto_modeFourierMultiplier_seq w (fun n ↦ coeFn_modeFourier_modeHeatOp_raw ν (u n) w)
    (coeFn_modeFourier_modeHeatOp_raw ν t w) (fun n ↦ (hcont (u n)).aestronglyMeasurable)
    (hcont t).aestronglyMeasurable zero_le_one (fun n ↦ Eventually.of_forall (hle (u n)))
    (Eventually.of_forall (hle t)) (Eventually.of_forall fun ξ ↦
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.max continuous_const)))).continuousAt.tendsto.comp hu)

private lemma abs_slope_exp_add_deriv_le {a u t : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hne : u ≠ t) : |(u - t)⁻¹ * (Real.exp (-a * u) - Real.exp (-a * t)) + a * Real.exp (-a * t)| ≤
      2 * a := by
  have hmvt : ∀ {x y : ℝ}, 0 ≤ x → x < y →
      |(y - x)⁻¹ * (Real.exp (-a * y) - Real.exp (-a * x))| ≤ a := fun {x y} hx hxy ↦ by
    obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ Real.exp (-a * s))
      (fun s : ℝ ↦ -a * Real.exp (-a * s)) hxy (by fun_prop)
      (fun s _ ↦ by simpa [mul_comm] using (hasDerivAt_id s |>.const_mul (-a)).exp)
    simp only [div_eq_inv_mul] at hslope
    rw [← hslope, abs_mul, abs_neg, abs_of_nonneg ha, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right ha (Real.exp_le_one_iff.mpr (by nlinarith [hx.trans hτ.1.le]))
  have h1 : |(u - t)⁻¹ * (Real.exp (-a * u) - Real.exp (-a * t))| ≤ a := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [show (u - t)⁻¹ * (Real.exp (-a * u) - Real.exp (-a * t)) =
        (t - u)⁻¹ * (Real.exp (-a * t) - Real.exp (-a * u)) by
        field_simp [sub_ne_zero.mpr hlt.ne, sub_ne_zero.mpr hlt.ne.symm]; ring]; exact hmvt hu hlt
    · exact hmvt ht hgt
  have h2 : |a * Real.exp (-a * t)| ≤ a := by
    rw [abs_mul, abs_of_nonneg ha, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right ha (Real.exp_le_one_iff.mpr (by nlinarith))
  exact (abs_add_le _ _).trans (by linarith)

private lemma hasDerivWithinAt_modeHeatOp {ν : ℝ} (hν : 0 < ν) {w : ModeL2} (hw : MemModeH2 w)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ modeHeatOp ν s w)
      (modeHeatOp ν t ((ν : ℂ) • modeDerivY2 w)) (Set.Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_seq_tendsto]; intro u hu_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_lim self_mem_nhdsWithin)
  let v : ℕ → ℝ := fun n ↦ u (n + N)
  have hv_mem : ∀ n, 0 ≤ v n ∧ v n ≠ t := fun n ↦ by
    simpa only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff] using hN (n + N) (by omega)
  have hv_lim : Tendsto v atTop (𝓝[≠] t) :=
    (hu_lim.mono_right (nhdsWithin_mono t fun _ hx ↦ hx.2)).comp (tendsto_add_atTop_nat N)
  let D := modeHeatOp ν t ((ν : ℂ) • modeDerivY2 w)
  let φ : ℕ → ℝ → ℝ := fun n ξ ↦ (v n - t)⁻¹ * (Real.exp (-ν * (2 * Real.pi * ξ) ^ 2 * v n) -
    Real.exp (-ν * (2 * Real.pi * ξ) ^ 2 * t)) +
    ν * (2 * Real.pi * ξ) ^ 2 * Real.exp (-ν * (2 * Real.pi * ξ) ^ 2 * t)
  have heq : ∀ n, ‖slope (fun s : ℝ ↦ modeHeatOp ν s w) t (v n) - D‖ ^ 2 =
      ∫ ξ : ℝ, ‖(φ n ξ : ℂ) * modeFourier w ξ‖ ^ 2 := fun n ↦ by
    rw [← modeFourier.norm_map, map_sub, slope_def_module, LinearMapClass.map_smul_of_tower,
      map_sub, ← Lp.integral_norm_sq_eq_norm_sq]
    let Fn := modeFourier (modeHeatOp ν (v n) w)
    let Ft := modeFourier (modeHeatOp ν t w); refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((v n - t)⁻¹ • (Fn - Ft)) (modeFourier D),
      Lp.coeFn_smul (v n - t)⁻¹ (Fn - Ft), Lp.coeFn_sub Fn Ft,
      Lp.coeFn_smul (ν : ℂ) (modeFourier (modeDerivY2 w)), coeFn_modeFourier_modeHeatOp hν.le
        (hv_mem n).1 w, coeFn_modeFourier_modeHeatOp hν.le ht w,
      coeFn_modeFourier_modeHeatOp hν.le ht ((ν : ℂ) • modeDerivY2 w),
      coeFn_modeFourier_modeDerivY2 hw] with ξ hs1 hs2 hs3 hsm hfu hft hfd1 hfd2
    rw [hs1, Pi.sub_apply, hs2, Pi.smul_apply, hs3, Pi.sub_apply, hfu, hft, hfd1, map_smul, hsm,
      Pi.smul_apply, hfd2]
    simp only [φ, smul_eq_mul, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_pow]; ring_nf
  have hnorm : Tendsto (fun n ↦ ∫ ξ : ℝ, ‖(φ n ξ : ℂ) * modeFourier w ξ‖ ^ 2) atTop (𝓝 0) := by
    rw [← integral_zero (α := ℝ) (G := ℝ) (μ := volume)]
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ((Complex.continuous_ofReal.comp
        (by fun_prop : Continuous (φ n))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)).norm.pow 2)
      (((memModeH2_iff w).mp hw).norm.integrable_sq.const_mul ((2 * ν * (2 * Real.pi) ^ 2) ^ 2))
      (fun n ↦ Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs]
        set a := ν * (2 * Real.pi * ξ) ^ 2
        have hmul : |φ n ξ| * ‖modeFourier w ξ‖ ≤
            (2 * ν * (2 * Real.pi) ^ 2) * ‖((ξ : ℂ) ^ 2) * modeFourier w ξ‖ := by
          rw [norm_mul, ← mul_assoc, show (2 * ν * (2 * Real.pi) ^ 2) * ‖(ξ : ℂ) ^ 2‖ = 2 * a by
            simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, a]; ring]
          rw [show φ n ξ = (v n - t)⁻¹ * (Real.exp (-a * v n) - Real.exp (-a * t)) +
              a * Real.exp (-a * t) by simp only [φ, a, neg_mul]]
          exact mul_le_mul_of_nonneg_right (abs_slope_exp_add_deriv_le (by positivity)
            (hv_mem n).1 ht (hv_mem n).2) (norm_nonneg _)
        exact (pow_le_pow_left₀ (by positivity) hmul 2).trans_eq (by rw [mul_pow]))
      (Eventually.of_forall fun ξ ↦ by
        set a := ν * (2 * Real.pi * ξ) ^ 2
        have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (-a * Real.exp (-a * t)) t := by
          simpa [mul_comm] using (hasDerivAt_id t |>.const_mul (-a)).exp
        have h1 : Tendsto (fun n ↦ (v n - t)⁻¹ * (Real.exp (-a * v n) - Real.exp (-a * t)))
            atTop (𝓝 (-a * Real.exp (-a * t))) := by
          simpa [Function.comp_def, slope_def_field, div_eq_inv_mul] using
            (hasDerivAt_iff_tendsto_slope.mp hd).comp hv_lim
        simpa [φ, a] using ((Complex.continuous_ofReal.continuousAt.tendsto.comp
          (h1.add (tendsto_const_nhds (x := a * Real.exp (-a * t))))).mul
          (tendsto_const_nhds (x := modeFourier w ξ))).norm.pow 2)
  rw [← tendsto_add_atTop_iff_nat N, tendsto_iff_norm_sub_tendsto_zero]
  dsimp only [Function.comp_apply]
  simp_rw [show ∀ n, ‖slope (fun s : ℝ ↦ modeHeatOp ν s w) t (u (n + N)) -
      modeHeatOp ν t ((ν : ℂ) • modeDerivY2 w)‖ =
      Real.sqrt (∫ ξ : ℝ, ‖(φ n ξ : ℂ) * modeFourier w ξ‖ ^ 2) from fun n ↦ by
    change ‖slope _ t (v n) - D‖ = _; rw [← Real.sqrt_sq (norm_nonneg _), heq n]]
  simpa only [Function.comp_def, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hnorm

theorem modePoiseuilleSemigroup_zero_eq_modeHeatOp (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t)
    (w : ModeL2) :
    (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t w =
      modeHeatOp ν t w := by
  let S := (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup
  have heq_dom : ∀ z ∈ {z : ModeL2 | MemModeH2 z}, S.realOperator t z = modeHeatOp ν t z :=
    fun z hz ↦ (TauCeti.Semigroups.isClassicalSolution_iff
      (u := fun s : ℝ ↦ modeHeatOp ν s z)).mpr
      ⟨by rw [modeHeatOp_zero, ContinuousLinearMap.id_apply],
        fun s ↦ modeHeatOp ν s ((ν : ℂ) • modeDerivY2 z),
        (continuous_modeHeatOp ν _).continuousOn, fun s hs ↦ by
          have hmem : modeHeatOp ν s z ∈ S.generator.domain := by
            rw [S.generator_domain, modePoiseuilleSemigroup_domain,
              mem_modePoiseuilleDomainSubmodule, memModePoiseuilleDomain_iff]
            exact ⟨memModeH2_modeHeatOp hν.le hs hz, fun h0 ↦ (h0 rfl).elim⟩
          have hz' : modeHeatOp ν s z ∈ (modePoiseuillePMap ν 0).domain := by
            rwa [← modePoiseuilleSemigroup_generator ν hν 0]
          refine ⟨hmem, hasDerivWithinAt_modeHeatOp hν hz hs, ?_⟩
          have hgen : S.generator ⟨modeHeatOp ν s z, hmem⟩ =
              modePoiseuillePMap ν 0 ⟨modeHeatOp ν s z, hz'⟩ := by
            have hG : S.generator = modePoiseuillePMap ν 0 :=
              modePoiseuilleSemigroup_generator ν hν 0
            revert hmem; rw [hG]; intro _; rfl
          rw [hgen, modePoiseuillePMap_apply, modePoiseuilleApply_zero_mode,
            modeDerivY2_modeHeatOp hν.le hs hz,
              ← LinearMapClass.map_smul_of_tower]⟩ |>.eq_realOperator ht |>.symm
  have hdense : Dense {z : ModeL2 | MemModeH2 z} :=
    (dense_memModePoiseuilleDomain 0).mono fun z hz ↦ ((memModePoiseuilleDomain_iff 0 z).mp hz).1
  exact (hdense.closure_eq ▸ (isClosed_eq (S.realOperator t).continuous
    (modeHeatOp ν t).continuous).closure_subset_iff.mpr heq_dom) (Set.mem_univ w)

theorem modePoiseuilleSemigroup_zero_selfAdjoint (ν : ℝ) (hν : 0 < ν) (t : ℝ) (u v : ModeL2) :
    ⟪(modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t u, v⟫_ℂ =
      ⟪u, (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t v⟫_ℂ := by
  by_cases ht : 0 ≤ t
  · rw [modePoiseuilleSemigroup_zero_eq_modeHeatOp ν hν ht u,
      modePoiseuilleSemigroup_zero_eq_modeHeatOp ν hν ht v]; exact inner_modeHeatOp_left ν t u v
  · rw [(modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator_of_nonpos
        (not_le.mp ht).le, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

theorem memModeH1_modePoiseuilleSemigroup_zero (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t)
    {w : ModeL2} (hw : MemModeH1 w) :
    MemModeH1
      ((modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t w) := by
  rw [modePoiseuilleSemigroup_zero_eq_modeHeatOp ν hν ht w]; exact memModeH1_modeHeatOp hν.le ht hw

theorem memModeH1_modePoiseuilleSemigroup_zero_of_pos (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : 0 < t)
    (w : ModeL2) :
    MemModeH1
      ((modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t w) := by
  rw [modePoiseuilleSemigroup_zero_eq_modeHeatOp ν hν ht.le w]
  exact memModeH1_modeHeatOp_of_pos hν ht w

theorem memModeH2_modePoiseuilleSemigroup_zero (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t)
    {w : ModeL2} (hw : MemModeH2 w) :
    MemModeH2
      ((modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t w) := by
  rw [modePoiseuilleSemigroup_zero_eq_modeHeatOp ν hν ht w]; exact memModeH2_modeHeatOp hν.le ht hw

theorem modeDerivY_modePoiseuilleSemigroup_zero (ν : ℝ) (hν : 0 < ν) (t : ℝ) {w : ModeL2}
    (hw : MemModeH1 w) :
    modeDerivY ((modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t w) =
      (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t
        (modeDerivY w) := by
  by_cases ht : 0 ≤ t
  · rw [modePoiseuilleSemigroup_zero_eq_modeHeatOp ν hν ht w,
      modePoiseuilleSemigroup_zero_eq_modeHeatOp ν hν ht (modeDerivY w)]
    exact modeDerivY_modeHeatOp hν.le ht hw
  · rw [(modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator_of_nonpos
        (not_le.mp ht).le, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

theorem modeDerivY2_modePoiseuilleSemigroup_zero (ν : ℝ) (hν : 0 < ν) (t : ℝ) {w : ModeL2}
    (hw : MemModeH2 w) :
    modeDerivY2 ((modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t w) =
      (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t
        (modeDerivY2 w) := by
  by_cases ht : 0 ≤ t
  · rw [modePoiseuilleSemigroup_zero_eq_modeHeatOp ν hν ht w,
      modePoiseuilleSemigroup_zero_eq_modeHeatOp ν hν ht (modeDerivY2 w)]
    exact modeDerivY2_modeHeatOp hν.le ht hw
  · rw [(modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator_of_nonpos
        (not_le.mp ht).le, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

/-! ## Section 2: Band-Limited Frequency Cutoff `modeFreqCutoff` -/

private def cutoffMultiplier (M : ℝ) (ξ : ℝ) : ℂ :=
  Set.indicator {ξ : ℝ | |ξ| ≤ M} (fun _ ↦ (1 : ℂ)) ξ

/-- Band-limited frequency projection on `ModeL2` truncating frequencies to $|\xi| \le M$. -/
def modeFreqCutoff (M : ℝ) : ModeL2 →L[ℂ] ModeL2 :=
  modeFourierMultiplier
    (fun ξ : ℝ ↦ Set.indicator {ξ : ℝ | |ξ| ≤ M} (fun _ ↦ (1 : ℂ)) ξ)
    (stronglyMeasurable_const.indicator
      (isClosed_le continuous_abs continuous_const).measurableSet).aestronglyMeasurable
    1 zero_le_one (Eventually.of_forall fun ξ ↦ by by_cases h : |ξ| ≤ M <;> simp [Set.indicator, h])

lemma modeFreqCutoff_def (M : ℝ) :
    modeFreqCutoff M =
      modeFourierMultiplier
        (fun ξ : ℝ ↦ Set.indicator {ξ : ℝ | |ξ| ≤ M} (fun _ ↦ (1 : ℂ)) ξ)
        (stronglyMeasurable_const.indicator
          (isClosed_le continuous_abs continuous_const).measurableSet).aestronglyMeasurable
        1 zero_le_one
        (Eventually.of_forall fun ξ ↦ by by_cases h : |ξ| ≤ M <;> simp [Set.indicator, h]) := by rfl

theorem coeFn_modeFourier_modeFreqCutoff (M : ℝ) (w : ModeL2) :
    (modeFourier (modeFreqCutoff M w) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ Set.indicator {ξ : ℝ | |ξ| ≤ M} (fun _ ↦ (1 : ℂ)) ξ * modeFourier w ξ := by
  rw [modeFreqCutoff_def]; exact coeFn_modeFourier_modeFourierMultiplier _ _ _ _ _ w

theorem norm_modeFreqCutoff_le (M : ℝ) : ‖modeFreqCutoff M‖ ≤ 1 := by
  rw [modeFreqCutoff_def]; exact norm_modeFourierMultiplier_le _ _ _ _ _

theorem memModeH1_modeFreqCutoff (M : ℝ) (w : ModeL2) : MemModeH1 (modeFreqCutoff M w) := by
  rw [memModeH1_iff]
  refine ((Lp.memLp (modeFourier w)).const_mul ((max M 0 : ℝ) : ℂ)).mono
    (Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [coeFn_modeFourier_modeFreqCutoff M w] with ξ hξ
  rw [hξ, ← mul_assoc]; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (le_max_right M 0)]
  by_cases h : |ξ| ≤ M
  · simp only [Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | |ξ| ≤ M} from h), norm_one, mul_one]
    exact mul_le_mul_of_nonneg_right (h.trans (le_max_left M 0)) (norm_nonneg _)
  · simp only [Set.indicator_of_notMem (show ξ ∉ {ξ : ℝ | |ξ| ≤ M} from h), norm_zero, mul_zero,
      zero_mul]; positivity

theorem memModeH2_modeFreqCutoff (M : ℝ) (w : ModeL2) : MemModeH2 (modeFreqCutoff M w) := by
  rw [memModeH2_iff]
  refine ((Lp.memLp (modeFourier w)).const_mul (((max M 0 : ℝ) : ℂ) ^ 2)).mono
    ((Complex.continuous_ofReal.pow 2).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [coeFn_modeFourier_modeFreqCutoff M w] with ξ hξ
  rw [hξ, ← mul_assoc]; simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (le_max_right M 0)]
  by_cases h : |ξ| ≤ M
  · simp only [Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | |ξ| ≤ M} from h), norm_one, mul_one]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (h.trans (le_max_left M 0)) 2) (norm_nonneg _)
  · simp only [Set.indicator_of_notMem (show ξ ∉ {ξ : ℝ | |ξ| ≤ M} from h), norm_zero, mul_zero,
      zero_mul]; positivity

theorem tendsto_modeFreqCutoff (w : ModeL2) :
    Tendsto (fun M : ℝ ↦ modeFreqCutoff M w) atTop (𝓝 w) := by
  have hsub_eq : ∀ M : ℝ, ‖modeFreqCutoff M w - w‖ ^ 2 =
      ∫ ξ : ℝ, ‖(cutoffMultiplier M ξ - 1) * modeFourier w ξ‖ ^ 2 := fun M ↦ by
    rw [← modeFourier.norm_map, map_sub,
      ← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (modeFourier (modeFreqCutoff M w)) (modeFourier w),
      coeFn_modeFourier_modeFreqCutoff M w] with ξ hsub hcut
    rw [hsub, Pi.sub_apply, hcut]; simp only [cutoffMultiplier, sub_mul, one_mul]
  have hcm : ∀ M, AEStronglyMeasurable (cutoffMultiplier M) volume := fun _ ↦
    (stronglyMeasurable_const.indicator
      (isClosed_le continuous_abs continuous_const).measurableSet).aestronglyMeasurable
  have hcb : ∀ M ξ, ‖cutoffMultiplier M ξ‖ ≤ 1 := fun M ξ ↦ by
    by_cases h : |ξ| ≤ M <;> simp [cutoffMultiplier, Set.indicator, h]
  have hseq0 := tendsto_modeFourierMultiplier_seq (T := fun n : ℕ ↦ modeFreqCutoff (n : ℝ))
    (T₀ := ContinuousLinearMap.id ℂ ModeL2) w (fun n ↦ coeFn_modeFourier_modeFreqCutoff (n : ℝ) w)
    (Eventually.of_forall fun _ ↦ (one_mul _).symm) (fun n ↦ hcm (n : ℝ))
    aestronglyMeasurable_const zero_le_one (fun n ↦ Eventually.of_forall (hcb (n : ℝ)))
    (Eventually.of_forall fun _ ↦ norm_one.le) (Eventually.of_forall fun ξ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge |ξ|; exact tendsto_atTop_of_eventually_const (i₀ := N)
        fun n hn ↦ by simp [hN.trans (Nat.cast_le.mpr hn)])
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((tendsto_iff_norm_sub_tendsto_zero.mp hseq0).pow 2)
    (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨(N : ℝ), fun M hM ↦ lt_of_pow_lt_pow_left₀ 2 hε.le (by
    have hint : ∀ R : ℝ, Integrable (fun ξ ↦ ‖(cutoffMultiplier R ξ - 1) * modeFourier w ξ‖ ^ 2)
        volume := fun R ↦ ((Lp.memLp (modeFourier w)).norm.integrable_sq.const_mul 4).mono'
      ((((hcm R).sub aestronglyMeasurable_const).mul (Lp.aestronglyMeasurable _)).norm.pow 2)
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul]
        exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
          (by linarith [hcb R ξ, norm_one (α := ℂ)] : ‖cutoffMultiplier R ξ‖ + ‖(1 : ℂ)‖ ≤ 2))
          (norm_nonneg _)) 2).trans_eq (by ring))
    rw [dist_eq_norm]; refine (?_ : ‖modeFreqCutoff M w - w‖ ^ 2 ≤ _).trans_lt (by
      simpa only [Real.dist_eq, zero_pow two_ne_zero, sub_zero, ContinuousLinearMap.id_apply,
        abs_of_nonneg (sq_nonneg ‖modeFreqCutoff (N : ℝ) w - w‖)] using hN N le_rfl)
    rw [hsub_eq M, hsub_eq (N : ℝ)]; refine integral_mono (hint M) (hint (N : ℝ)) fun ξ ↦ ?_
    by_cases h1 : |ξ| ≤ (N : ℝ)
    · simp [cutoffMultiplier, Set.indicator, h1, h1.trans hM]
    · by_cases h2 : |ξ| ≤ M <;> simp [cutoffMultiplier, Set.indicator, h1, h2])⟩

/-! ## Section 3: Reynolds-Stress Duhamel Operator `shearModeForceCLM` -/

private lemma isFiniteMeasure_inter_Ioc (A : Set ℝ) (t : ℝ) :
    IsFiniteMeasure (volume.restrict (A ∩ Set.Ioc 0 t)) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact (measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top⟩

private lemma isFiniteMeasure_Ioc (t : ℝ) : IsFiniteMeasure (volume.restrict (Set.Ioc 0 t)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

private def shearForceKernel (ν t s ξ : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I * (ξ : ℂ)) * (Real.exp (-ν * (2 * Real.pi * ξ) ^ 2 * (t - s)) : ℂ)

private lemma continuous_shearForceKernel_s (ν t ξ : ℝ) :
    Continuous (fun s : ℝ ↦ shearForceKernel ν t s ξ) := by unfold shearForceKernel; fun_prop

private lemma norm_shearForceKernel_le {ν t s ξ : ℝ} (hν : 0 ≤ ν) (hts : s ≤ t) :
    ‖shearForceKernel ν t s ξ‖ ≤ 2 * Real.pi * |ξ| := by
  simp only [shearForceKernel, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (by nlinarith [sub_nonneg.mpr hts, mul_nonneg hν (sq_nonneg (2 * Real.pi * ξ))]))

private lemma integrableOn_shearForceKernel (ν t : ℝ) (A : Set ℝ) (ξ : ℝ) :
    IntegrableOn (fun s : ℝ ↦ shearForceKernel ν t s ξ) (A ∩ Set.Ioc 0 t) volume :=
  (continuous_shearForceKernel_s ν t ξ).continuousOn.integrableOn_Icc.mono_set
    (Set.inter_subset_right.trans Set.Ioc_subset_Icc_self)

private lemma norm_sq_shearForceKernel_integral_eq {ν : ℝ} (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t)
    (ξ : ℝ) :
    ∫ s in Set.Ioc 0 t, ‖shearForceKernel ν t s ξ‖ ^ 2 =
      if ξ = 0 then 0 else (2 * ν)⁻¹ * (1 - Real.exp (-2 * ν * (2 * Real.pi * ξ) ^ 2 * t)) := by
  rw [← intervalIntegral.integral_of_le ht]
  by_cases hξ : ξ = 0
  · simp [hξ, shearForceKernel]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ,
      show (fun s : ℝ ↦ ‖shearForceKernel ν t s ξ‖ ^ 2) = fun s : ℝ ↦
        (2 * Real.pi * ξ) ^ 2 * Real.exp (-2 * ν * (2 * Real.pi * ξ) ^ 2 * (t - s)) by
        funext s; unfold shearForceKernel
        simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_pow, sq_abs,
          Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, Nat.cast_ofNat]
        congr 1; exact congrArg Real.exp (by ring)]
    have hderiv : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun s : ℝ ↦ (2 * ν)⁻¹ * Real.exp (-2 * ν * (2 * Real.pi * ξ) ^ 2 * (t - s)))
          ((2 * Real.pi * ξ) ^ 2 * Real.exp (-2 * ν * (2 * Real.pi * ξ) ^ 2 * (t - s))) s :=
      fun s _ ↦ by
        have harg : HasDerivAt (fun s : ℝ ↦ -2 * ν * (2 * Real.pi * ξ) ^ 2 * (t - s))
            (2 * ν * (2 * Real.pi * ξ) ^ 2) s := by
          convert (((hasDerivAt_const s t).sub (hasDerivAt_id s) :
            HasDerivAt (fun y ↦ t - y) _ s)).const_mul (-2 * ν * (2 * Real.pi * ξ) ^ 2)
            using 1; ring
        have h2ν : 2 * ν ≠ 0 := by positivity
        convert (harg.exp).const_mul (2 * ν)⁻¹ using 1; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous fun s : ℝ ↦
      (2 * Real.pi * ξ) ^ 2 * Real.exp (-2 * ν * (2 * Real.pi * ξ) ^ 2 * (t -
        s))).intervalIntegrable
      0 t)]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]; ring

private def shearForceMult (ν t : ℝ) (A : Set ℝ) (ξ : ℝ) : ℂ :=
  ∫ s in A ∩ Set.Ioc 0 t, shearForceKernel ν t s ξ

private lemma shearForceMult_of_nonpos (ν : ℝ) {t : ℝ} (ht : t ≤ 0) (A : Set ℝ) (ξ : ℝ) :
    shearForceMult ν t A ξ = 0 := by simp [shearForceMult, Set.Ioc_eq_empty_of_le ht]

private lemma continuous_shearForceMult {ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) : Continuous (shearForceMult ν t A) := by
  by_cases ht : t ≤ 0
  · rw [show shearForceMult ν t A = 0 from funext (shearForceMult_of_nonpos ν ht A)]
    exact continuous_const
  rw [continuous_iff_continuousAt]; intro ξ₀; have := isFiniteMeasure_inter_Ioc A t
  refine continuousAt_of_dominated (bound := fun _ ↦ 2 * Real.pi * (|ξ₀| + 1))
    (Eventually.of_forall fun ξ ↦ (continuous_shearForceKernel_s ν t ξ).aestronglyMeasurable)
    ?_ (integrable_const _) (ae_restrict_of_forall_mem (hA.inter measurableSet_Ioc) fun _ _ ↦ by
      unfold shearForceKernel; exact (by fun_prop : Continuous fun ξ : ℝ ↦ _).continuousAt)
  filter_upwards [Metric.closedBall_mem_nhds ξ₀ zero_lt_one] with ξ hξ
  refine ae_restrict_of_forall_mem (hA.inter measurableSet_Ioc) fun s hs ↦
    (norm_shearForceKernel_le hν hs.2.2).trans ?_
  have h1 := abs_sub_abs_le_abs_sub ξ ξ₀
  have h2 : |ξ - ξ₀| ≤ 1 := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hξ
  gcongr; linarith

private lemma l2_setIntegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hinner : ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_toLp _ hg]; exact integral_congr_ae (by
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm])
  have hba := abs_le.mp (abs_real_inner_le_norm (hf.toLp f) (hg.toLp g))
  have hsq_eq : ∀ {u : α → ℝ} (hu : MemLp u 2 μ), ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := fun hu ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; exact integral_congr_ae (by
      filter_upwards [hu.coeFn_toLp] with x hx; rw [hx, Real.norm_eq_abs, sq_abs])
  exact ((sq_le_sq' hba.1 hba.2).trans_eq' (by rw [hinner])).trans_eq
    (by rw [mul_pow, hsq_eq hf, hsq_eq hg])

private lemma norm_shearForceMult_sq_le {ν : ℝ} (hν : 0 < ν) (t : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) (ξ : ℝ) :
    ‖shearForceMult ν t A ξ‖ ^ 2 ≤ volume.real (A ∩ Set.Ioc 0 t) * (2 * ν)⁻¹ := by
  by_cases ht : t ≤ 0
  · rw [shearForceMult_of_nonpos ν ht A ξ, norm_zero, sq_eq_zero_iff.mpr rfl]; positivity
  have htpos : 0 < t := lt_of_not_ge ht; have := isFiniteMeasure_inter_Ioc A t
  have hcs := l2_setIntegral_mul_sq_le (memLp_const (1 : ℝ)) (MemLp.of_bound
    (continuous_shearForceKernel_s ν t ξ).norm.aestronglyMeasurable (2 * Real.pi * |ξ|)
    (ae_restrict_of_forall_mem (hA.inter measurableSet_Ioc) fun s hs ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_shearForceKernel_le hν.le hs.2.2)
    : MemLp (fun s : ℝ ↦ ‖shearForceKernel ν t s ξ‖) 2 (volume.restrict (A ∩ Set.Ioc 0 t)))
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one, Measure.real_def,
    Measure.restrict_apply_univ] at hcs
  have hint_mono := setIntegral_mono_set
    (((continuous_shearForceKernel_s ν t ξ).norm.pow 2).continuousOn.integrableOn_Icc
      (μ := volume) |>.mono_set Set.Ioc_subset_Icc_self)
    (ae_of_all _ fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun s (h : s ∈ A ∩ Set.Ioc 0 t) ↦ h.2)
  refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
    hcs).trans ?_
  rw [Measure.real_def]; refine mul_le_mul_of_nonneg_left (hint_mono.trans ?_) ENNReal.toReal_nonneg
  dsimp only [Pi.pow_apply]; rw [norm_sq_shearForceKernel_integral_eq hν htpos.le ξ]; split_ifs
  · positivity
  · exact mul_le_of_le_one_right (by positivity)
      (by linarith [Real.exp_pos (-2 * ν * (2 * Real.pi * ξ) ^ 2 * t)])

private lemma norm_shearForceMult_le {ν : ℝ} (hν : 0 < ν) (t : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) (ξ : ℝ) :
    ‖shearForceMult ν t A ξ‖ ≤ Real.sqrt (max t 0 * (2 * ν)⁻¹) := by
  refine Real.le_sqrt_of_sq_le ((norm_shearForceMult_sq_le hν t hA ξ).trans ?_)
  have hm := measureReal_mono (μ := volume) (s₁ := A ∩ Set.Ioc 0 t) (s₂ := Set.Ioc 0 t)
    Set.inter_subset_right measure_Ioc_lt_top.ne
  rw [Real.volume_real_Ioc, sub_zero] at hm; exact mul_le_mul_of_nonneg_right hm (by positivity)

private lemma continuousOn_shearForceMult {ν : ℝ} (hν : 0 ≤ ν) {T : ℝ}
    {A : Set ℝ} (hA : MeasurableSet A) (ξ : ℝ) :
    ContinuousOn (fun t : ℝ ↦ shearForceMult ν t A ξ) (Set.Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]; intro u t hu
  have heq : ∀ t' : Set.Icc 0 T, shearForceMult ν (t' : ℝ) A ξ = ∫ s in Set.Ioc 0 T,
      (A ∩ Set.Ioc 0 (t' : ℝ)).indicator (fun s ↦ shearForceKernel ν (t' : ℝ) s ξ) s := fun t' ↦ by
    rw [shearForceMult, ← integral_indicator (hA.inter measurableSet_Ioc),
      ← integral_indicator measurableSet_Ioc]; congr 1; ext s
    by_cases hs : s ∈ A ∩ Set.Ioc 0 (t' : ℝ)
    · simp [hs, (⟨hs.2.1, hs.2.2.trans t'.2.2⟩ : s ∈ Set.Ioc 0 T)]
    · by_cases hsT : s ∈ Set.Ioc 0 T <;> simp [hs, hsT]
  change Tendsto (fun n : ℕ ↦ shearForceMult ν (u n : ℝ) A ξ) atTop
    (𝓝 (shearForceMult ν (t : ℝ) A ξ))
  simp_rw [heq]; have := isFiniteMeasure_Ioc T
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * Real.pi * |ξ|)
    (fun n ↦ ((continuous_shearForceKernel_s ν (u n : ℝ) ξ).aestronglyMeasurable).indicator
      (hA.inter measurableSet_Ioc)) (integrable_const _)
    (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
      by_cases hs : s ∈ A ∩ Set.Ioc 0 (u n : ℝ)
      · rw [Set.indicator_of_mem hs]; exact norm_shearForceKernel_le hν hs.2.2
      · rw [Set.indicator_of_notMem hs, norm_zero]; positivity) ?_
  filter_upwards [ae_iff.mpr (by simp [measure_singleton] :
      (volume.restrict (Set.Ioc 0 T)) {s | ¬s ≠ (t : ℝ)} = 0)] with s (hst : s ≠ (t : ℝ))
  have ht_tend := continuous_subtype_val.continuousAt.tendsto.comp hu
  by_cases hs0 : s ∈ A ∧ 0 < s
  · rcases lt_or_gt_of_ne hst with hlt | hgt
    · obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_tend (Ioi_mem_nhds hlt))
      refine Tendsto.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (Set.indicator_of_mem
        (⟨hs0.1, hs0.2, (hN n hn).le⟩ : s ∈ A ∩ Set.Ioc 0 (u n : ℝ)) _).symm⟩) ?_
      rw [Set.indicator_of_mem (⟨hs0.1, hs0.2, hlt.le⟩ : s ∈ A ∩ Set.Ioc 0 (t : ℝ))]
      have hcont_r : Continuous (fun r : ℝ ↦ shearForceKernel ν r s ξ) := by
        unfold shearForceKernel; fun_prop
      exact hcont_r.continuousAt.tendsto.comp ht_tend
    · obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_tend (Iio_mem_nhds hgt))
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
        rw [Set.indicator_of_notMem (fun (h : s ∈ A ∩ Set.Ioc 0 (u n : ℝ)) ↦ (hN n hn).not_ge
          h.2.2), Set.indicator_of_notMem (fun (h : s ∈ A ∩ Set.Ioc 0 (t : ℝ)) ↦ hgt.not_ge h.2.2)]
  · have hnot : ∀ r : ℝ,
        (A ∩ Set.Ioc 0 r).indicator (fun s ↦ shearForceKernel ν r s ξ) s = 0 := fun r ↦
      Set.indicator_of_notMem (fun (h : s ∈ A ∩ Set.Ioc 0 r) ↦ hs0 ⟨h.1, h.2.1⟩) _
    simp_rw [hnot]; exact tendsto_const_nhds

private def shearForceMultOp (ν : ℝ) (hν : 0 < ν) (t : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) : ModeL2 →L[ℂ] ModeL2 :=
  modeFourierMultiplier (shearForceMult ν t A)
    (continuous_shearForceMult hν.le t hA).aestronglyMeasurable
    (Real.sqrt (max t 0 * (2 * ν)⁻¹)) (Real.sqrt_nonneg _)
    (Eventually.of_forall (norm_shearForceMult_le hν t hA))

private lemma coeFn_modeFourier_shearForceMultOp (ν : ℝ) (hν : 0 < ν) (t : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) (w : ModeL2) :
    (modeFourier (shearForceMultOp ν hν t hA w) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ shearForceMult ν t A ξ * modeFourier w ξ :=
  coeFn_modeFourier_modeFourierMultiplier _ _ _ _ _ w

private lemma conj_integral {f : ℝ → ℂ} {μ : Measure ℝ} (_hf : Integrable f μ) :
    starRingEnd ℂ (∫ s, f s ∂μ) = ∫ s, starRingEnd ℂ (f s) ∂μ := by
  rw [← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm f]
  simp only [Complex.conjCLE_apply]

private lemma coeFn_sum_modeFourier {ι : Type*} (s : Finset ι) (g : ι → ModeL2) :
    ((∑ i ∈ s, modeFourier (g i) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ ∑ i ∈ s, modeFourier (g i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]; filter_upwards [Lp.coeFn_zero ℂ 2 volume] with ξ hξ
    rw [hξ, Pi.zero_apply, Finset.sum_empty]
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (modeFourier (g a)) (∑ i ∈ s, modeFourier (g i)), ih] with
      ξ hadd hsum; simp only [Finset.sum_insert ha, hadd, Pi.add_apply, hsum]

private lemma integral_simpleFunc_Ioc_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SimpleFunc ℝ ModeL2) (t : ℝ) (φ : ℝ → ModeL2 → E)
    (hφ : ∀ w ∈ f.range, IntegrableOn (fun s ↦ φ s w) (f ⁻¹' {w} ∩ Set.Ioc 0 t) volume) :
    ∫ s in Set.Ioc 0 t, φ s (f s) = ∑ w ∈ f.range, ∫ s in f ⁻¹' {w} ∩ Set.Ioc 0 t, φ s w := by
  conv_lhs => rw [show Set.Ioc 0 t = ⋃ w ∈ f.range, f ⁻¹' {w} ∩ Set.Ioc 0 t from
    Set.Subset.antisymm (fun s hs ↦ Set.mem_biUnion (f.mem_range_self s) ⟨rfl, hs⟩)
      (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)]
  rw [integral_biUnion_finset f.range (fun w _ ↦ (f.measurableSet_fiber w).inter measurableSet_Ioc)
    (fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun s ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (h1.symm.trans h2))
    (fun w hw ↦ (hφ w hw).congr_fun (fun s hs ↦ by rw [hs.1])
      ((f.measurableSet_fiber w).inter measurableSet_Ioc))]
  exact Finset.sum_congr rfl fun w _ ↦ setIntegral_congr_fun
    ((f.measurableSet_fiber w).inter measurableSet_Ioc) fun s hs ↦ by rw [hs.1]

private lemma integral_simpleFunc_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : SimpleFunc ℝ ModeL2) (t : ℝ) (φ : ModeL2 → E) :
    ∫ s in Set.Ioc 0 t, φ (f s) = ∑ w ∈ f.range, volume.real (f ⁻¹' {w} ∩ Set.Ioc 0 t) • φ w := by
  rw [integral_simpleFunc_Ioc_fun f t (fun _ w ↦ φ w) (fun _ _ ↦ integrableOn_const
    (hs := ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne))]
  exact Finset.sum_congr rfl fun w _ ↦ by
    have := isFiniteMeasure_inter_Ioc (f ⁻¹' {w}) t; exact setIntegral_const _

private def shearModeForceSimple (ν : ℝ) (hν : 0 < ν) (t : ℝ) (f : SimpleFunc ℝ ModeL2) : ModeL2 :=
  ∑ w ∈ f.range, shearForceMultOp ν hν t (f.measurableSet_fiber w) w

private lemma coeFn_modeFourier_shearModeForceSimple (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (f : SimpleFunc ℝ ModeL2) :
    (modeFourier (shearModeForceSimple ν hν t f) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ ∫ s in Set.Ioc 0 t, shearForceKernel ν t s ξ * modeFourier (f s) ξ := by
  unfold shearModeForceSimple; rw [map_sum]
  have hall : ∀ᵐ ξ ∂volume, ∀ w ∈ f.range,
      (modeFourier (shearForceMultOp ν hν t (f.measurableSet_fiber w) w) : ℝ → ℂ) ξ =
        shearForceMult ν t (f ⁻¹' {w}) ξ * modeFourier w ξ :=
    (ae_ball_iff f.range.countable_toSet).mpr fun w _ ↦
      coeFn_modeFourier_shearForceMultOp ν hν t (f.measurableSet_fiber w) w
  filter_upwards [coeFn_sum_modeFourier f.range
    (fun w ↦ shearForceMultOp ν hν t (f.measurableSet_fiber w) w), hall] with ξ hξ_sum hξ_all
  rw [hξ_sum, Finset.sum_congr rfl hξ_all,
    integral_simpleFunc_Ioc_fun f t (fun s w ↦ shearForceKernel ν t s ξ * modeFourier w ξ)
      (fun w _ ↦ (integrableOn_shearForceKernel ν t (f ⁻¹' {w}) ξ).mul_const (modeFourier w ξ))]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [shearForceMult, integral_mul_const]

private lemma shearModeForceSimple_congr_ae {ν : ℝ} (hν : 0 < ν) {t : ℝ}
    {f g : SimpleFunc ℝ ModeL2} (hfg : f =ᵐ[volume.restrict (Set.Ioc 0 t)] g) :
    shearModeForceSimple ν hν t f = shearModeForceSimple ν hν t g := by
  apply modeFourier.injective; refine Lp.ext ?_
  filter_upwards [coeFn_modeFourier_shearModeForceSimple ν hν t f,
    coeFn_modeFourier_shearModeForceSimple ν hν t g] with ξ hf hg
  rw [hf, hg]; exact integral_congr_ae (by filter_upwards [hfg] with s hs; rw [hs])

private lemma integrableOn_kernel_simpleFunc (ν t ξ : ℝ) (f : SimpleFunc ℝ ModeL2) :
    IntegrableOn (fun s ↦ shearForceKernel ν t s ξ * modeFourier (f s) ξ) (Set.Ioc 0 t) volume := by
  let g := f.map (fun w ↦ modeFourier w ξ); obtain ⟨C, hC⟩ := g.exists_forall_norm_le
  refine (((continuous_shearForceKernel_s ν t ξ).norm.continuousOn.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self).mul_const C).mono' ((continuous_shearForceKernel_s ν t
      ξ).aestronglyMeasurable.mul g.aestronglyMeasurable) (Eventually.of_forall fun s ↦ ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC s) (norm_nonneg _)

private lemma shearModeForceSimple_add {ν : ℝ} (hν : 0 < ν) (t : ℝ)
    {f₁ f₂ f₁₂ : SimpleFunc ℝ ModeL2} (hadd : f₁₂ =ᵐ[volume.restrict (Set.Ioc 0 t)] ⇑f₁ + ⇑f₂) :
    shearModeForceSimple ν hν t f₁₂ =
      shearModeForceSimple ν hν t f₁ + shearModeForceSimple ν hν t f₂ := by
  apply modeFourier.injective; refine Lp.ext ?_
  have hpair : ∀ᵐ ξ ∂volume, ∀ p ∈ (f₁.range ×ˢ f₂.range : Finset _),
      (modeFourier (p.1 + p.2) : ℝ → ℂ) ξ = modeFourier p.1 ξ + modeFourier p.2 ξ :=
    (ae_ball_iff (f₁.range ×ˢ f₂.range).countable_toSet).mpr fun p _ ↦ by
      filter_upwards [Lp.coeFn_add (modeFourier p.1) (modeFourier p.2)] with ξ hξ
      rw [map_add, hξ, Pi.add_apply]
  filter_upwards [coeFn_modeFourier_shearModeForceSimple ν hν t f₁₂,
    coeFn_modeFourier_shearModeForceSimple ν hν t f₁, coeFn_modeFourier_shearModeForceSimple ν hν t
      f₂, Lp.coeFn_add (modeFourier (shearModeForceSimple ν hν t f₁))
      (modeFourier (shearModeForceSimple ν hν t f₂)), hpair] with ξ h12 h1 h2 hsum hp
  rw [map_add, hsum, Pi.add_apply, h12, h1, h2, ← integral_add
    (integrableOn_kernel_simpleFunc ν t ξ f₁) (integrableOn_kernel_simpleFunc ν t ξ f₂)]
  exact integral_congr_ae (by
    filter_upwards [hadd] with s hs; rw [hs, Pi.add_apply, hp (f₁ s, f₂ s)
      (Finset.mem_product.mpr ⟨f₁.mem_range_self s, f₂.mem_range_self s⟩), mul_add])

private lemma shearModeForceSimple_smul {ν : ℝ} (hν : 0 < ν) (t c : ℝ)
    {f fc : SimpleFunc ℝ ModeL2} (hsmul : fc =ᵐ[volume.restrict (Set.Ioc 0 t)] c • ⇑f) :
    shearModeForceSimple ν hν t fc = c • shearModeForceSimple ν hν t f := by
  apply modeFourier.injective; refine Lp.ext ?_
  have hsc : ∀ᵐ ξ ∂volume, ∀ w ∈ f.range, (modeFourier (c • w) : ℝ → ℂ) ξ =
      (c : ℂ) * modeFourier w ξ := (ae_ball_iff f.range.countable_toSet).mpr fun w _ ↦ by
    filter_upwards [Lp.coeFn_smul c (modeFourier w)] with ξ hξ
    rw [LinearMapClass.map_smul_of_tower, hξ, Pi.smul_apply, Complex.real_smul]
  filter_upwards [coeFn_modeFourier_shearModeForceSimple ν hν t fc,
    coeFn_modeFourier_shearModeForceSimple ν hν t f,
    Lp.coeFn_smul c (modeFourier (shearModeForceSimple ν hν t f)), hsc] with ξ hfc hf hsm hw
  rw [LinearMapClass.map_smul_of_tower, hsm, Pi.smul_apply, Complex.real_smul, hfc, hf,
    ← integral_const_mul]
  exact integral_congr_ae (by
    filter_upwards [hsmul] with s hs; rw [hs, Pi.smul_apply, hw (f s) (f.mem_range_self s)]; ring)

private lemma sq_add_mul_sqrt_one_sub_le {α a b : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hb : 0 ≤ b) :
    (α * a + Real.sqrt (1 - α ^ 2) * Real.sqrt b) ^ 2 ≤ a ^ 2 + b := by
  have hcs : (α * a + Real.sqrt (1 - α ^ 2) * Real.sqrt b) ^ 2 ≤
      (α ^ 2 + (Real.sqrt (1 - α ^ 2)) ^ 2) * (a ^ 2 + (Real.sqrt b) ^ 2) := by
    nlinarith [sq_nonneg (α * Real.sqrt b - Real.sqrt (1 - α ^ 2) * a)]
  rwa [Real.sq_sqrt (by nlinarith), Real.sq_sqrt hb, show α ^ 2 + (1 - α ^ 2) = 1 by ring,
    one_mul] at hcs

private lemma norm_modeHeat_sub_shearModeForceSimple_sq_le {ν : ℝ} (hν : 0 < ν) {t : ℝ}
    (ht : 0 ≤ t) (w₀ : ModeL2) (f : SimpleFunc ℝ ModeL2) :
    ‖modeHeatOp ν t w₀ - shearModeForceSimple ν hν t f‖ ^ 2 ≤
      ‖w₀‖ ^ 2 + (2 * ν)⁻¹ * ∫ s in Set.Ioc 0 t, ‖f s‖ ^ 2 := by
  let μt := volume.restrict (Set.Ioc 0 t); have hfin := isFiniteMeasure_Ioc t
  let S_w : ℝ → ℝ := fun ξ ↦
    ∑ w ∈ f.range, volume.real (f ⁻¹' {w} ∩ Set.Ioc 0 t) * ‖modeFourier w ξ‖ ^ 2
  have hpt : ∀ᵐ ξ ∂volume, ‖modeFourier (modeHeatOp ν t w₀ - shearModeForceSimple ν hν t f) ξ‖ ^ 2 ≤
      ‖modeFourier w₀ ξ‖ ^ 2 + (2 * ν)⁻¹ * S_w ξ := by
    filter_upwards [Lp.coeFn_sub (modeFourier (modeHeatOp ν t w₀))
      (modeFourier (shearModeForceSimple ν hν t f)), coeFn_modeFourier_modeHeatOp hν.le ht w₀,
      coeFn_modeFourier_shearModeForceSimple ν hν t f] with ξ hsub h0 hf
    rw [map_sub, hsub, Pi.sub_apply, h0, hf]
    let gξ : SimpleFunc ℝ ℂ := f.map (fun w ↦ modeFourier w ξ)
    have hgξ_norm : ∫ s, ‖gξ s‖ ^ 2 ∂μt = S_w ξ := by
      change ∫ s in Set.Ioc 0 t, ‖modeFourier (f s) ξ‖ ^ 2 = S_w ξ
      simpa only [S_w, smul_eq_mul] using
        integral_simpleFunc_Ioc f t (fun w ↦ ‖modeFourier w ξ‖ ^ 2)
    by_cases hξ : ξ = 0
    · have hSw_nn : 0 ≤ S_w 0 := Finset.sum_nonneg fun _ _ ↦ by positivity
      simp only [hξ, shearForceKernel, Complex.ofReal_zero, mul_zero, zero_pow two_ne_zero,
        zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul, integral_zero, sub_zero]
      linarith [mul_nonneg (by positivity : 0 ≤ (2 * ν)⁻¹) hSw_nn]
    · set α := Real.exp (-ν * (2 * Real.pi * ξ) ^ 2 * t)
      have hα_le : α ≤ 1 := Real.exp_le_one_iff.mpr (by
        nlinarith [sq_nonneg (2 * Real.pi * ξ), mul_nonneg hν.le (sq_nonneg (2 * Real.pi * ξ))])
      have hg_nn : 0 ≤ ∫ s, ‖gξ s‖ ^ 2 ∂μt := integral_nonneg fun _ ↦ sq_nonneg _
      have hsq : (∫ s, ‖shearForceKernel ν t s ξ‖ * ‖gξ s‖ ∂μt) ^ 2 ≤
          (Real.sqrt (1 - α ^ 2) * Real.sqrt ((2 * ν)⁻¹ * ∫ s, ‖gξ s‖ ^ 2 ∂μt)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith [Real.exp_pos (-ν * (2 * Real.pi * ξ) ^ 2 * t)]),
          Real.sq_sqrt (mul_nonneg (by positivity) hg_nn)]
        refine (l2_setIntegral_mul_sq_le (MemLp.of_bound
          (continuous_shearForceKernel_s ν t ξ).norm.aestronglyMeasurable (2 * Real.pi * |ξ|)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_shearForceKernel_le hν.le hs.2))
          (SimpleFunc.memLp_of_isFiniteMeasure gξ 2 μt).norm).trans_eq ?_
        change (∫ s in Set.Ioc 0 t, ‖shearForceKernel ν t s ξ‖ ^ 2) * _ = _
        rw [norm_sq_shearForceKernel_integral_eq hν ht ξ, ite_eq_right_iff.mpr fun h ↦ absurd h hξ,
          show Real.exp (-2 * ν * (2 * Real.pi * ξ) ^ 2 * t) = α ^ 2 by
            rw [← Real.exp_nat_mul]; congr 1; ring]; ring
      rw [← hgξ_norm]; refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact add_le_add le_rfl (((norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
          (Eventually.of_forall fun s ↦ by simp [gξ]))).trans
          (le_of_sq_le_sq hsq (by positivity))))) 2).trans
        (sq_add_mul_sqrt_one_sub_le (Real.exp_pos _).le hα_le (mul_nonneg (by positivity) hg_nn))
  have hsum_int : ∀ w ∈ f.range, Integrable
      (fun ξ ↦ volume.real (f ⁻¹' {w} ∩ Set.Ioc 0 t) * ‖modeFourier w ξ‖ ^ 2) volume :=
    fun w _ ↦ (Lp.memLp (modeFourier w)).norm.integrable_sq.const_mul _
  have hint_le := integral_mono_ae ((Lp.memLp _).norm.integrable_sq)
    ((Lp.memLp (modeFourier w₀)).norm.integrable_sq.add
      ((integrable_finsetSum f.range hsum_int).const_mul _)) hpt
  rw [Lp.integral_norm_sq_eq_norm_sq, modeFourier.norm_map] at hint_le; refine hint_le.trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (Lp.memLp (modeFourier w₀)).norm.integrable_sq
      ((integrable_finsetSum f.range hsum_int).const_mul _),
    Lp.integral_norm_sq_eq_norm_sq, modeFourier.norm_map, integral_const_mul,
    integral_finsetSum f.range hsum_int]
  congr 2; simp_rw [integral_const_mul, Lp.integral_norm_sq_eq_norm_sq, modeFourier.norm_map]
  simpa only [smul_eq_mul] using (integral_simpleFunc_Ioc f t (fun w ↦ ‖w‖ ^ 2)).symm

private lemma norm_shearModeForceSimple_sq_le {ν : ℝ} (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t)
    (f : SimpleFunc ℝ ModeL2) :
    ‖shearModeForceSimple ν hν t f‖ ^ 2 ≤ (2 * ν)⁻¹ * ∫ s in Set.Ioc 0 t, ‖f s‖ ^ 2 := by
  simpa using norm_modeHeat_sub_shearModeForceSimple_sq_le hν ht 0 f

private lemma inner_shearModeForceSimple_modeDerivY {ν : ℝ} (hν : 0 < ν) {t : ℝ} (_ht : 0 ≤ t)
    (f : SimpleFunc ℝ ModeL2) (φ : SchwartzMap ℝ ℂ) :
    ⟪shearModeForceSimple ν hν t f, φ.toLp 2 volume⟫_ℂ =
      -∫ s in Set.Ioc 0 t, ⟪f s, modeHeatOp ν (t - s) (modeDerivY (φ.toLp 2 volume))⟫_ℂ := by
  let ψ : ModeL2 := φ.toLp 2 volume; have hψ1 := memModeH1_of_memModeH2 (memModeH2_schwartz φ)
  have hterm : ∀ w ∈ f.range, ⟪shearForceMultOp ν hν t (f.measurableSet_fiber w) w, ψ⟫_ℂ =
      -∫ s in f ⁻¹' {w} ∩ Set.Ioc 0 t, ⟪w, modeHeatOp ν (t - s) (modeDerivY ψ)⟫_ℂ := fun w _ ↦ by
    rw [← modeFourier.inner_map_map]; simp only [L2.inner_def]
    let B := f ⁻¹' {w} ∩ Set.Ioc 0 t
    have hB : MeasurableSet B := (f.measurableSet_fiber w).inter measurableSet_Ioc
    let k : ℝ → ℂ := fun ξ ↦ starRingEnd ℂ (modeFourier w ξ) * modeFourier (modeDerivY ψ) ξ
    have h1 : ∫ ξ : ℝ, ⟪modeFourier (shearForceMultOp ν hν t (f.measurableSet_fiber w) w) ξ,
        modeFourier ψ ξ⟫_ℂ = ∫ ξ : ℝ, ∫ s in B,
          -(Real.exp (-ν * (2 * Real.pi * ξ) ^ 2 * max (t - s) 0) : ℂ) * k ξ := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_modeFourier_shearForceMultOp ν hν t (f.measurableSet_fiber w) w,
        coeFn_modeFourier_modeDerivY hψ1] with ξ hmult hdy
      rw [hmult, RCLike.inner_apply', map_mul, shearForceMult,
        conj_integral (integrableOn_shearForceKernel ν t (f ⁻¹' {w}) ξ), ← integral_mul_const,
        ← integral_mul_const]
      refine setIntegral_congr_fun hB fun s hs ↦ ?_
      simp only [k, shearForceKernel, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        max_eq_left (sub_nonneg.mpr hs.2.2)]
      rw [hdy]; ring
    have hint_g : Integrable k volume := by
      simpa only [k, RCLike.inner_apply'] using
        (Lp.memLp (modeFourier w)).integrable_inner (𝕜 := ℂ) (Lp.memLp (modeFourier (modeDerivY ψ)))
    have := isFiniteMeasure_inter_Ioc (f ⁻¹' {w}) t
    have hint_fst : Integrable (fun p : ℝ × ℝ ↦ -k p.1) (volume.prod (volume.restrict B)) :=
      (integrable_prod_iff hint_g.neg.aestronglyMeasurable.comp_fst).mpr
        ⟨Eventually.of_forall fun x ↦ integrable_const (-k x), by
          simpa [norm_neg, integral_const, smul_eq_mul, Measure.restrict_apply_univ] using
            hint_g.norm.const_mul (volume.real B)⟩
    have hint_prod : Integrable (Function.uncurry fun (ξ s : ℝ) ↦
        -(Real.exp (-ν * (2 * Real.pi * ξ) ^ 2 * max (t - s) 0) : ℂ) * k ξ)
        (volume.prod (volume.restrict B)) :=
      (hint_fst.bdd_mul (c := 1) (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          (Real.exp (-ν * (2 * Real.pi * p.1) ^ 2 * max (t - p.2) 0) : ℂ)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          nlinarith [sq_nonneg (2 * Real.pi * p.1), le_max_right (t - p.2) 0,
            mul_nonneg hν.le (sq_nonneg (2 * Real.pi * p.1))])).congr
        (Eventually.of_forall fun p ↦ by dsimp only [Function.uncurry]; ring)
    rw [h1, integral_integral_swap hint_prod, ← integral_neg]
    refine setIntegral_congr_fun hB fun s hs ↦ ?_
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.2
    rw [← L2.inner_def, ← modeFourier.inner_map_map, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_modeFourier_modeHeatOp hν.le hts (modeDerivY ψ)] with ξ hmh
    rw [hmh, RCLike.inner_apply', max_eq_left hts]; simp only [k]; ring
  unfold shearModeForceSimple
  rw [sum_inner, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]; congr 1
  exact (integral_simpleFunc_Ioc_fun f t (fun s w ↦ ⟪w, modeHeatOp ν (t - s) (modeDerivY ψ)⟫_ℂ)
    fun w _ ↦ ((continuous_const.inner ((continuous_modeHeatOp ν _).comp
      (continuous_const.sub continuous_id))).continuousOn.integrableOn_Icc.mono_set
        (Set.inter_subset_right.trans Set.Ioc_subset_Icc_self))).symm

private lemma shearModeForceSimple_modeConj {ν : ℝ} (hν : 0 < ν) (t : ℝ)
    (f : SimpleFunc ℝ ModeL2) :
    modeConj (shearModeForceSimple ν hν t f) = shearModeForceSimple ν hν t (f.map modeConj) := by
  apply modeFourier.injective; refine Lp.ext ?_
  filter_upwards [coeFn_modeFourier_modeConj (shearModeForceSimple ν hν t f),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      (coeFn_modeFourier_shearModeForceSimple ν hν t f),
    coeFn_modeFourier_shearModeForceSimple ν hν t (f.map modeConj),
    (ae_ball_iff f.range.countable_toSet).mpr fun w _ ↦ coeFn_modeFourier_modeConj w] with
    ξ hc hneg hmap hcr
  rw [hc, hneg, hmap, conj_integral (integrableOn_kernel_simpleFunc ν t (-ξ) f)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  rw [map_mul, SimpleFunc.coe_map, Function.comp_apply, hcr (f s) (f.mem_range_self s)]
  congr 1; simp only [shearForceKernel, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring_nf

private lemma continuousOn_shearModeForceSimple {ν : ℝ} (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T)
    (f : SimpleFunc ℝ ModeL2) :
    ContinuousOn (fun t : ℝ ↦ shearModeForceSimple ν hν t f) (Set.Icc 0 T) := by
  have hterm : ∀ w : ModeL2, ContinuousOn
      (fun t : ℝ ↦ shearForceMultOp ν hν t (f.measurableSet_fiber w) w) (Set.Icc 0 T) := fun w ↦ by
    let A := f ⁻¹' {w}; have hA : MeasurableSet A := f.measurableSet_fiber w
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]; intro u t hu
    have hbd : ∀ r ∈ Set.Icc 0 T, ∀ ξ, ‖shearForceMult ν r A ξ‖ ≤ Real.sqrt (T * (2 * ν)⁻¹) :=
      fun r hr ξ ↦ (norm_shearForceMult_le hν r hA ξ).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (max_le hr.2 hT) (by positivity)))
    exact tendsto_modeFourierMultiplier_seq w
      (fun n ↦ coeFn_modeFourier_shearForceMultOp ν hν (u n : ℝ) hA w)
      (coeFn_modeFourier_shearForceMultOp ν hν (t : ℝ) hA w)
      (fun n ↦ (continuous_shearForceMult hν.le (u n : ℝ) hA).aestronglyMeasurable)
      (continuous_shearForceMult hν.le (t : ℝ) hA).aestronglyMeasurable (Real.sqrt_nonneg _)
      (fun n ↦ Eventually.of_forall (hbd _ (u n).2)) (Eventually.of_forall (hbd _ t.2))
      (Eventually.of_forall fun ξ ↦ (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_shearForceMult hν.le hA ξ)).continuousAt.tendsto.comp hu)
  unfold shearModeForceSimple; exact continuousOn_finsetSum _ fun w _ ↦ hterm w

private lemma norm_sq_lp_simpleFunc (t : ℝ)
    (h : Lp.simpleFunc ModeL2 2 (volume.restrict (Set.Ioc 0 t))) :
    ∫ s in Set.Ioc 0 t, ‖Lp.simpleFunc.toSimpleFunc h s‖ ^ 2 =
      ‖(h : Lp ModeL2 2 (volume.restrict (Set.Ioc 0 t)))‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]; exact integral_congr_ae (by
    filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun h] with s hs; rw [hs])

section SimpleFuncExtension

attribute [local instance] MeasureTheory.Lp.simpleFunc.smul MeasureTheory.Lp.simpleFunc.module
  MeasureTheory.Lp.simpleFunc.isBoundedSMul MeasureTheory.Lp.simpleFunc.normedSpace

private lemma rpow_neg_half_sq {ν : ℝ} (hν : 0 < ν) :
    ((2 * ν) ^ (-(1 : ℝ) / 2)) ^ 2 = (2 * ν)⁻¹ := by
  rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; norm_num [Real.rpow_neg_one]

private def shearModeForceSimpleLp (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    Lp.simpleFunc ModeL2 2 (volume.restrict (Set.Ioc 0 t)) →L[ℝ] ModeL2 :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ shearModeForceSimple ν hν t (Lp.simpleFunc.toSimpleFunc h)
      map_add' := fun h₁ h₂ ↦ shearModeForceSimple_add hν t (Lp.simpleFunc.add_toSimpleFunc h₁ h₂)
      map_smul' := fun c h ↦
        shearModeForceSimple_smul hν t c (Lp.simpleFunc.smul_toSimpleFunc c h) }
    ((2 * ν) ^ (-(1 : ℝ) / 2)) fun h ↦ by
      by_cases ht : 0 ≤ t
      · have hsq := norm_shearModeForceSimple_sq_le hν ht (Lp.simpleFunc.toSimpleFunc h)
        rw [norm_sq_lp_simpleFunc t h] at hsq
        exact le_of_sq_le_sq (hsq.trans_eq (by rw [mul_pow, rpow_neg_half_sq hν]; rfl))
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _))
      · have h0 : shearModeForceSimple ν hν t (Lp.simpleFunc.toSimpleFunc h) = 0 := by
          apply modeFourier.injective; refine Lp.ext ?_
          filter_upwards [coeFn_modeFourier_shearModeForceSimple ν hν t _,
            Lp.coeFn_zero ℂ 2 volume] with ξ hξ h0
          simp only [Set.Ioc_eq_empty_of_le (not_le.mp ht).le, setIntegral_empty] at hξ
          rw [hξ, map_zero, h0]; rfl
        change ‖shearModeForceSimple ν hν t (Lp.simpleFunc.toSimpleFunc h)‖ ≤ _
        rw [h0, norm_zero]; positivity

/-- Reynolds-stress Duhamel operator $\int_0^t S_0(t - s) \partial_y h(s)\,ds$ as a bounded
$\mathbb{R}$-linear map $L^2((0,t]; \mathrm{ModeL2}) \to \mathrm{ModeL2}$. -/
def shearModeForceCLM (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    Lp ModeL2 2 (volume.restrict (Set.Ioc 0 t)) →L[ℝ] ModeL2 :=
  (shearModeForceSimpleLp ν hν t).extend
    (Lp.simpleFunc.coeToLp ℝ ModeL2 ℝ (p := 2) (μ := volume.restrict (Set.Ioc 0 t)))

private lemma shearModeForceCLM_coe_simpleFunc (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (h : Lp.simpleFunc ModeL2 2 (volume.restrict (Set.Ioc 0 t))) :
    shearModeForceCLM ν hν t (h : Lp ModeL2 2 (volume.restrict (Set.Ioc 0 t))) =
      shearModeForceSimple ν hν t (Lp.simpleFunc.toSimpleFunc h) :=
  (shearModeForceSimpleLp ν hν t).extend_eq (Lp.simpleFunc.denseRange (by norm_num))
    Lp.simpleFunc.isUniformInducing h

end SimpleFuncExtension

theorem shearModeForceCLM_of_nonpos (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : t ≤ 0)
    (h : Lp ModeL2 2 (volume.restrict (Set.Ioc 0 t))) : shearModeForceCLM ν hν t h = 0 := by
  rw [show h = 0 from Lp.ext (ae_iff.mpr (by simp [Set.Ioc_eq_empty_of_le ht])), map_zero]

theorem shearModeForceCLM_zero (ν : ℝ) (hν : 0 < ν)
    (h : Lp ModeL2 2 (volume.restrict (Set.Ioc 0 0))) : shearModeForceCLM ν hν 0 h = 0 :=
  shearModeForceCLM_of_nonpos ν hν le_rfl h

theorem norm_modeHeat_sub_shearModeForceCLM_sq_le (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t)
    (w₀ : ModeL2) (h : Lp ModeL2 2 (volume.restrict (Set.Ioc 0 t))) :
    ‖(modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t w₀ -
        shearModeForceCLM ν hν t h‖ ^ 2 ≤ ‖w₀‖ ^ 2 + (2 * ν)⁻¹ * ‖h‖ ^ 2 := by
  rw [modePoiseuilleSemigroup_zero_eq_modeHeatOp ν hν ht w₀]
  refine (Lp.simpleFunc.denseRange (E := ModeL2) (p := 2)
      (μ := volume.restrict (Set.Ioc 0 t)) (by norm_num)).induction_on h
    (isClosed_le ((continuous_const.sub (shearModeForceCLM ν hν t).continuous).norm.pow 2)
      (continuous_const.add (continuous_const.mul (continuous_norm.pow 2)))) fun hs ↦ ?_
  rw [shearModeForceCLM_coe_simpleFunc, ← norm_sq_lp_simpleFunc t hs]
  exact norm_modeHeat_sub_shearModeForceSimple_sq_le hν ht w₀ (Lp.simpleFunc.toSimpleFunc hs)

theorem norm_shearModeForceCLM_sq_le (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t)
    (h : Lp ModeL2 2 (volume.restrict (Set.Ioc 0 t))) :
    ‖shearModeForceCLM ν hν t h‖ ^ 2 ≤ (2 * ν)⁻¹ * ‖h‖ ^ 2 := by
  simpa using norm_modeHeat_sub_shearModeForceCLM_sq_le ν hν ht 0 h

theorem norm_shearModeForceCLM_le (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    ‖shearModeForceCLM ν hν t‖ ≤ (2 * ν) ^ (-(1 : ℝ) / 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (by positivity) _) fun h ↦ ?_
  by_cases ht : 0 ≤ t
  · exact le_of_sq_le_sq
      ((norm_shearModeForceCLM_sq_le ν hν ht h).trans_eq (by rw [mul_pow, rpow_neg_half_sq hν]))
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _))
  · rw [shearModeForceCLM_of_nonpos ν hν (not_le.mp ht).le h, norm_zero]; positivity

theorem norm_shearModeForceCLM_sub_le (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (h₁ h₂ : Lp ModeL2 2 (volume.restrict (Set.Ioc 0 t))) :
    ‖shearModeForceCLM ν hν t h₁ - shearModeForceCLM ν hν t h₂‖ ≤
      (2 * ν) ^ (-(1 : ℝ) / 2) * ‖h₁ - h₂‖ := by
  rw [← map_sub]; exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_shearModeForceCLM_le ν hν t) (norm_nonneg _))

theorem shearModeForceCLM_modeConj (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (h : Lp ModeL2 2 (volume.restrict (Set.Ioc 0 t))) :
    modeConj (shearModeForceCLM ν hν t h) =
      shearModeForceCLM ν hν t (modeConj.compLpL 2 (volume.restrict (Set.Ioc 0 t)) h) := by
  refine (Lp.simpleFunc.denseRange (E := ModeL2) (p := 2)
      (μ := volume.restrict (Set.Ioc 0 t)) (by norm_num)).induction_on h
    (isClosed_eq (modeConj.continuous.comp (shearModeForceCLM ν hν t).continuous)
      ((shearModeForceCLM ν hν t).continuous.comp (modeConj.compLpL 2 _).continuous)) fun hs ↦ ?_
  let f := Lp.simpleFunc.toSimpleFunc hs; let g := f.map modeConj; have := isFiniteMeasure_Ioc t
  have hg_mem := SimpleFunc.memLp_of_isFiniteMeasure g 2 (volume.restrict (Set.Ioc 0 t))
  rw [show modeConj.compLpL 2 (volume.restrict (Set.Ioc 0 t))
      (hs : Lp ModeL2 2 (volume.restrict (Set.Ioc 0 t))) = SimpleFunc.toLp g hg_mem from by
        refine Lp.ext ?_; rw [Lp.simpleFunc.toLp_eq_toLp]
        filter_upwards [modeConj.coeFn_compLpL (hs : Lp ModeL2 2 (volume.restrict (Set.Ioc 0 t))),
          hg_mem.coeFn_toLp, Lp.simpleFunc.toSimpleFunc_eq_toFun hs] with s h1 h2 h3
        dsimp only [g, f]; rw [h1, h2, SimpleFunc.coe_map, Function.comp_apply, h3],
    shearModeForceCLM_coe_simpleFunc, shearModeForceCLM_coe_simpleFunc,
    shearModeForceSimple_modeConj]
  exact shearModeForceSimple_congr_ae hν (Lp.simpleFunc.toSimpleFunc_toLp g hg_mem).symm

theorem shearModeForceCLM_modeConj_eq_self (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    {h : Lp ModeL2 2 (volume.restrict (Set.Ioc 0 t))}
    (hconj : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), modeConj (h s) = h s) :
    modeConj (shearModeForceCLM ν hν t h) = shearModeForceCLM ν hν t h := by
  rw [shearModeForceCLM_modeConj]; congr 1; refine Lp.ext ?_
  filter_upwards [modeConj.coeFn_compLpL h, hconj] with s h1 h2; rw [h1, h2]

theorem inner_shearModeForceCLM_modeDerivY (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t)
    (h : Lp ModeL2 2 (volume.restrict (Set.Ioc 0 t))) (φ : SchwartzMap ℝ ℂ) :
    ⟪shearModeForceCLM ν hν t h, φ.toLp 2 volume⟫_ℂ =
      -∫ s in Set.Ioc 0 t, ⟪h s,
        (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator (t - s)
          (modeDerivY (φ.toLp 2 volume))⟫_ℂ := by
  let ψ : ModeL2 := φ.toLp 2 volume; let μt : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  let K : ℝ → ModeL2 := fun s ↦ modeHeatOp ν (t - s) (modeDerivY ψ); have := isFiniteMeasure_Ioc t
  let rhs : Lp ModeL2 2 μt → ℂ := fun h' ↦ -∫ s in Set.Ioc 0 t, ⟪h' s, K s⟫_ℂ
  have hbd : ∀ (g : Lp ModeL2 2 μt) s, ‖⟪g s, K s⟫_ℂ‖ ≤ ‖g s‖ * ‖modeDerivY ψ‖ := fun g s ↦
    (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_modeHeatOp_apply_le ν (t - s) _) (norm_nonneg _))
  have hint_f : ∀ g : Lp ModeL2 2 μt, Integrable (fun s ↦ ⟪g s, K s⟫_ℂ) μt := fun g ↦
    Integrable.mono' ((Lp.memLp g).integrable one_le_two |>.norm.mul_const ‖modeDerivY ψ‖)
      (continuous_inner.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable g).prodMk
        ((continuous_modeHeatOp ν _).comp (continuous_const.sub
          continuous_id)).aestronglyMeasurable)) (Eventually.of_forall (hbd g))
  have hlip : ∀ h₁ h₂ : Lp ModeL2 2 μt,
      ‖rhs h₁ - rhs h₂‖ ≤ (Real.sqrt t * ‖modeDerivY ψ‖) * ‖h₁ - h₂‖ := fun h₁ h₂ ↦ by
    have hdiff : rhs h₁ - rhs h₂ = -∫ s, ⟪(h₁ - h₂) s, K s⟫_ℂ ∂μt := by
      simp only [rhs]; rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub,
        ← integral_sub (hint_f h₁) (hint_f h₂)]
      exact congrArg Neg.neg (integral_congr_ae (by
        filter_upwards [Lp.coeFn_sub h₁ h₂] with s hs; rw [hs, Pi.sub_apply, inner_sub_left]))
    have hcs := l2_setIntegral_mul_sq_le (memLp_const (1 : ℝ) : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μt)
      (Lp.memLp (h₁ - h₂)).norm
    simp only [μt, one_mul, one_pow, integral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.restrict_apply_univ] at hcs
    rw [← Measure.real_def, Lp.integral_norm_sq_eq_norm_sq, Real.volume_real_Ioc, sub_zero,
      max_eq_left ht] at hcs
    rw [hdiff, norm_neg]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((Lp.memLp (h₁ - h₂)).integrable one_le_two |>.norm.mul_const _)
      (Eventually.of_forall (hbd (h₁ - h₂)))).trans ?_)
    rw [integral_mul_const]
    have hcs' : ∫ s in Set.Ioc 0 t, ‖(h₁ - h₂) s‖ ≤ Real.sqrt t * ‖h₁ - h₂‖ :=
      le_of_sq_le_sq (hcs.trans_eq (by rw [mul_pow, Real.sq_sqrt ht])) (by positivity)
    exact (mul_le_mul_of_nonneg_right hcs' (norm_nonneg _)).trans_eq (by ring)
  have heq_rhs : ⟪shearModeForceCLM ν hν t h, ψ⟫_ℂ = rhs h := by
    refine (Lp.simpleFunc.denseRange (by norm_num)).induction_on h (isClosed_eq
      ((shearModeForceCLM ν hν t).continuous.inner continuous_const)
      (LipschitzWith.of_dist_le' fun h₁ h₂ ↦ by
        simpa only [dist_eq_norm] using hlip h₁ h₂).continuous) fun hs ↦ ?_
    rw [shearModeForceCLM_coe_simpleFunc, inner_shearModeForceSimple_modeDerivY hν ht _ φ]
    simp only [rhs]; exact congrArg Neg.neg (integral_congr_ae (by
      filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun hs] with s hs'; rw [hs']))
  rw [heq_rhs]; simp only [rhs]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    rw [modePoiseuilleSemigroup_zero_eq_modeHeatOp ν hν (sub_nonneg.mpr hs.2)]

theorem inner_shearModeForceCLM_derivY (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t)
    (h : Lp ModeL2 2 (volume.restrict (Set.Ioc 0 t))) (φ : SchwartzMap ℝ ℂ) :
    ⟪shearModeForceCLM ν hν t h, modeDerivY (φ.toLp 2 volume)⟫_ℂ =
      -∫ s in Set.Ioc 0 t, ⟪h s,
        (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator (t - s)
          (modeDerivY2 (φ.toLp 2 volume))⟫_ℂ := by
  have h1 := inner_shearModeForceCLM_modeDerivY ν hν ht h (SchwartzMap.derivCLM ℂ ℂ φ)
  rwa [← modeDerivY_schwartz φ, ← modeDerivY2_eq_modeDerivY_modeDerivY (memModeH2_schwartz φ)] at h1

theorem continuousOn_shearModeForceCLM_Icc (ν : ℝ) (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T)
    {h : ℝ → ModeL2} (hh : MemLp h 2 (volume.restrict (Set.Ioc 0 T))) :
    ContinuousOn (fun t : ℝ ↦ if ht : t ∈ Set.Icc 0 T then shearModeForceCLM ν hν t
      ((hh.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)).toLp h)
      else 0) (Set.Icc 0 T) := by
  let F : ℝ → ModeL2 := fun t ↦ if ht : t ∈ Set.Icc 0 T then shearModeForceCLM ν hν t
    ((hh.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)).toLp h)
    else 0
  change ContinuousOn F (Set.Icc 0 T); rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  let δ := (ε / 3) / ((2 * ν) ^ (-(1 : ℝ) / 2) + 1)
  obtain ⟨hs, hhs⟩ := Metric.denseRange_iff.mp (Lp.simpleFunc.denseRange (E := ModeL2) (p := 2)
    (μ := volume.restrict (Set.Ioc 0 T)) (by norm_num)) (hh.toLp h) δ (by positivity)
  let f := Lp.simpleFunc.toSimpleFunc hs; let S := shearModeForceSimple ν hν
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousOn_iff.mp
    (continuousOn_shearModeForceSimple hν hT f) t₀ ht₀ (ε / 3) (by positivity)
  refine ⟨η, hη, fun t ht hdist ↦ ?_⟩
  have happrox : ∀ (r : ℝ) (hr : r ∈ Set.Icc 0 T), ‖F r - S r f‖ < ε / 3 := fun r hr ↦ by
    have hμr : volume.restrict (Set.Ioc 0 r) ≤ volume.restrict (Set.Ioc 0 T) :=
      Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr.2) le_rfl
    let hhr := hh.mono_measure hμr; let fhr := (Lp.simpleFunc.memLp hs).mono_measure hμr
    have hsf_eq : shearModeForceCLM ν hν r (fhr.toLp f) = S r f := by
      rw [← Lp.simpleFunc.toLp_eq_toLp f fhr, shearModeForceCLM_coe_simpleFunc]
      exact shearModeForceSimple_congr_ae hν (Lp.simpleFunc.toSimpleFunc_toLp f fhr)
    have hnorm_sub : ‖hhr.toLp h - fhr.toLp f‖ ≤ ‖hh.toLp h - (hs : Lp ModeL2 2 _)‖ := by
      rw [show (hs : Lp ModeL2 2 _) = (Lp.simpleFunc.memLp hs).toLp f by
        rw [← Lp.simpleFunc.toLp_eq_toLp f (Lp.simpleFunc.memLp hs),
          Lp.simpleFunc.toLp_toSimpleFunc],
        ← MemLp.toLp_sub hhr fhr, ← MemLp.toLp_sub hh (Lp.simpleFunc.memLp hs),
        Lp.norm_toLp, Lp.norm_toLp]
      exact ENNReal.toReal_mono (hh.sub (Lp.simpleFunc.memLp hs)).eLpNorm_ne_top
        (eLpNorm_mono_measure (h - ⇑f) hμr)
    simp only [F, dite_eq_left hr]; rw [← hsf_eq]; rw [dist_eq_norm] at hhs
    have hmul := (mul_lt_mul_of_pos_left hhs (show 0 < (2 * ν) ^ (-(1 : ℝ) / 2) + 1 by
      positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
    exact (norm_shearModeForceCLM_sub_le ν hν r _ _).trans_lt
      ((mul_le_mul_of_nonneg_left hnorm_sub (Real.rpow_nonneg (by positivity) _)).trans_lt
        (by nlinarith [norm_nonneg (hh.toLp h - (hs : Lp ModeL2 2 _))]))
  linarith [dist_triangle (F t) (S t f) (F t₀), dist_triangle (S t f) (S t₀ f) (F t₀),
    dist_comm (S t₀ f) (F t₀), dist_eq_norm (F t) (S t f), dist_eq_norm (F t₀) (S t₀ f),
    happrox t ht, happrox t₀ ht₀, hη_ball t ht hdist]

private lemma Icc_add_one_mem_nhdsWithin_Ici (t₀ : ℝ) : Set.Icc 0 (t₀ + 1) ∈ 𝓝[Set.Ici 0] t₀ :=
  mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Set.Iio (t₀ + 1), Iio_mem_nhds (by linarith), fun _ ⟨ht1, ht2⟩ ↦ ⟨ht2, ht1.le⟩⟩

theorem continuousOn_shearModeForceCLM (ν : ℝ) (hν : 0 < ν) {h : ℝ → ModeL2}
    (hh : ∀ T : ℝ, 0 ≤ T → MemLp h 2 (volume.restrict (Set.Ioc 0 T))) :
    ContinuousOn (fun t : ℝ ↦
      if ht : 0 ≤ t then shearModeForceCLM ν hν t ((hh t ht).toLp h) else 0) (Set.Ici 0) := by
  intro t₀ ht₀; have hT : 0 ≤ t₀ + 1 := by linarith [Set.mem_Ici.mp ht₀]
  have heq : Set.EqOn (fun t : ℝ ↦ if ht : t ∈ Set.Icc 0 (t₀ + 1) then
      shearModeForceCLM ν hν t (((hh (t₀ + 1) hT).mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)).toLp h) else 0)
      (fun t : ℝ ↦ if ht : 0 ≤ t then shearModeForceCLM ν hν t ((hh t ht).toLp h) else 0)
      (Set.Icc 0 (t₀ + 1)) := fun t ht ↦ by
    dsimp only; rw [dite_eq_left ht, dite_eq_left ht.1]
  exact (((continuousOn_shearModeForceCLM_Icc ν hν hT (hh (t₀ + 1) hT)).congr heq.symm t₀
    ⟨ht₀, by linarith⟩).tendsto).mono_left
      (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (Icc_add_one_mem_nhdsWithin_Ici t₀)))

/-! ## Section 4: Strip-Level Shear Velocity Duhamel Operator `shearVelDuhamel` -/

/-- Strip-level shear velocity Duhamel evolution
$$u_s(t) = S_0(t) u_{s,0} - \int_0^t S_0(t - s) \partial_y (\mathbb{P}_0 R(s))\,ds$$
embedded on the zero Fourier mode in `StripL2`. -/
def shearVelDuhamel (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2) (R : ℝ → StripL2) (t : ℝ) : StripL2 :=
  embedModeZeroCLM ((modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t
      (stripModeCLM 0 u_s₀) - @dite ModeL2
      (MemLp (fun s : ℝ ↦ stripModeCLM 0 (R s)) 2 (volume.restrict (Set.Ioc 0 t)))
      (Classical.propDecidable _)
      (fun hR ↦ shearModeForceCLM ν hν t (hR.toLp (fun s ↦ stripModeCLM 0 (R s)))) (fun _ ↦ 0))

lemma shearVelDuhamel_def (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2) (R : ℝ → StripL2) (t : ℝ) :
    shearVelDuhamel ν hν u_s₀ R t =
      embedModeZeroCLM
        ((modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t
            (stripModeCLM 0 u_s₀) - @dite ModeL2
            (MemLp (fun s : ℝ ↦ stripModeCLM 0 (R s)) 2 (volume.restrict (Set.Ioc 0 t)))
            (Classical.propDecidable _)
            (fun hR ↦ shearModeForceCLM ν hν t (hR.toLp (fun s ↦ stripModeCLM 0 (R s))))
            (fun _ ↦ 0)) := by rfl

theorem shearVelDuhamel_eq_embedModeZeroCLM (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2)
    {R : ℝ → StripL2} {t : ℝ}
    (hR : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R s)) 2 (volume.restrict (Set.Ioc 0 t))) :
    shearVelDuhamel ν hν u_s₀ R t = embedModeZeroCLM
      ((modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t
          (stripModeCLM 0 u_s₀) -
        shearModeForceCLM ν hν t (hR.toLp (fun s ↦ stripModeCLM 0 (R s)))) := by
  rw [shearVelDuhamel_def, dite_eq_left hR]

theorem shearVelDuhamel_of_nonpos (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2) (R : ℝ → StripL2)
    {t : ℝ} (ht : t ≤ 0) : shearVelDuhamel ν hν u_s₀ R t = projZeroL2 u_s₀ := by
  have hmem : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R s)) 2 (volume.restrict (Set.Ioc 0 t)) := by
    rw [Set.Ioc_eq_empty_of_le ht, Measure.restrict_empty]; exact memLp_measure_zero
  rw [shearVelDuhamel_eq_embedModeZeroCLM ν hν u_s₀ hmem, shearModeForceCLM_of_nonpos ν hν ht,
    sub_zero,
    (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator_of_nonpos ht,
    ContinuousLinearMap.id_apply, ← ContinuousLinearMap.comp_apply, ← projZeroL2_def]

theorem shearVelDuhamel_zero (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2) (R : ℝ → StripL2) :
    shearVelDuhamel ν hν u_s₀ R 0 = projZeroL2 u_s₀ := shearVelDuhamel_of_nonpos ν hν u_s₀ R le_rfl

private lemma projZeroL2_embedModeZeroCLM (a : ModeL2) :
    projZeroL2 (embedModeZeroCLM a) = embedModeZeroCLM a := by
  refine stripL2_ext_modes fun j ↦ ?_; rw [stripModeCLM_projZeroL2]; split_ifs with hj
  · subst hj; rfl
  · exact (stripModeCLM_embedModeZeroCLM_ne_zero hj a).symm

theorem projZeroL2_shearVelDuhamel (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2) (R : ℝ → StripL2)
    (t : ℝ) : projZeroL2 (shearVelDuhamel ν hν u_s₀ R t) = shearVelDuhamel ν hν u_s₀ R t := by
  rw [shearVelDuhamel_def]; exact projZeroL2_embedModeZeroCLM _

theorem projNonzeroL2_shearVelDuhamel (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2) (R : ℝ → StripL2)
    (t : ℝ) : projNonzeroL2 (shearVelDuhamel ν hν u_s₀ R t) = 0 := by
  rw [projNonzeroL2_def, sub_apply, ContinuousLinearMap.id_apply,
    projZeroL2_shearVelDuhamel, sub_self]

private lemma ae_im_zero_of_modeConj {w : ModeL2} (hw : modeConj w = w) :
    ∀ᵐ y ∂volume, (w y).im = 0 := by
  filter_upwards [coeFn_modeConj w] with y hy
  linarith [show -(w y).im = (w y).im from
    by simpa [Complex.conj_im] using congrArg Complex.im (hy.symm.trans (by rw [hw]))]

private lemma modeConj_stripModeCLM_zero (f : StripL2) :
    modeConj (stripModeCLM 0 f) = stripModeCLM 0 f := by
  simpa using (stripModeCLM_neg_eq_modeConj 0 f).symm

private lemma modeConj_shearVel_mode (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2)
    {R : ℝ → StripL2} {t : ℝ}
    (hR : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R s)) 2 (volume.restrict (Set.Ioc 0 t))) :
    modeConj ((modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t
        (stripModeCLM 0 u_s₀) -
      shearModeForceCLM ν hν t (hR.toLp (fun s ↦ stripModeCLM 0 (R s)))) =
      (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t
          (stripModeCLM 0 u_s₀) -
        shearModeForceCLM ν hν t (hR.toLp (fun s ↦ stripModeCLM 0 (R s))) := by
  rw [map_sub]; congr 1
  · simpa [modeConj_stripModeCLM_zero u_s₀] using
      (modePoiseuilleSemigroup_modeConj ν hν 0 t (stripModeCLM 0 u_s₀)).symm
  · exact shearModeForceCLM_modeConj_eq_self ν hν t (by
      filter_upwards [hR.coeFn_toLp] with s hs; rw [hs, modeConj_stripModeCLM_zero])

theorem stripModeCLM_zero_shearVelDuhamel (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2)
    {R : ℝ → StripL2} {t : ℝ}
    (hR : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R s)) 2 (volume.restrict (Set.Ioc 0 t))) :
    stripModeCLM 0 (shearVelDuhamel ν hν u_s₀ R t) =
      (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t
          (stripModeCLM 0 u_s₀) -
        shearModeForceCLM ν hν t (hR.toLp (fun s ↦ stripModeCLM 0 (R s))) := by
  rw [shearVelDuhamel_eq_embedModeZeroCLM ν hν u_s₀ hR]
  exact stripModeCLM_embedModeZeroCLM_zero_of_im_zero
    (ae_im_zero_of_modeConj (modeConj_shearVel_mode ν hν u_s₀ hR))

theorem shearVelDuhamel_add (ν : ℝ) (hν : 0 < ν) (u_s₁ u_s₂ : StripL2)
    {R₁ R₂ : ℝ → StripL2} {t : ℝ}
    (hR₁ : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R₁ s)) 2 (volume.restrict (Set.Ioc 0 t)))
    (hR₂ : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R₂ s)) 2 (volume.restrict (Set.Ioc 0 t))) :
    shearVelDuhamel ν hν (u_s₁ + u_s₂) (R₁ + R₂) t =
      shearVelDuhamel ν hν u_s₁ R₁ t + shearVelDuhamel ν hν u_s₂ R₂ t := by
  have hR₁₂ : MemLp (fun s : ℝ ↦ stripModeCLM 0 ((R₁ + R₂) s)) 2 (volume.restrict (Set.Ioc 0 t)) :=
    (funext fun s ↦ by simp only [Pi.add_apply, map_add] : (fun s ↦ stripModeCLM 0 ((R₁ + R₂) s))
      = (fun s ↦ stripModeCLM 0 (R₁ s)) + fun s ↦ stripModeCLM 0 (R₂ s)) ▸ hR₁.add hR₂
  rw [shearVelDuhamel_eq_embedModeZeroCLM ν hν _ hR₁₂, shearVelDuhamel_eq_embedModeZeroCLM ν hν _
    hR₁, shearVelDuhamel_eq_embedModeZeroCLM ν hν _ hR₂, ← map_add]; congr 1
  have h_eq : hR₁₂.toLp (fun s ↦ stripModeCLM 0 ((R₁ + R₂) s)) =
      hR₁.toLp (fun s ↦ stripModeCLM 0 (R₁ s)) + hR₂.toLp (fun s ↦ stripModeCLM 0 (R₂ s)) := by
    refine Lp.ext ?_; filter_upwards [hR₁₂.coeFn_toLp, Lp.coeFn_add (hR₁.toLp _) (hR₂.toLp _),
      hR₁.coeFn_toLp, hR₂.coeFn_toLp] with s h12 ha h1 h2
    rw [h12, ha, Pi.add_apply, Pi.add_apply, h1, h2, map_add]
  rw [h_eq, map_add, map_add, map_add]; abel

theorem shearVelDuhamel_smul (ν : ℝ) (hν : 0 < ν) (c : ℝ) (u_s₀ : StripL2)
    {R : ℝ → StripL2} {t : ℝ}
    (hR : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R s)) 2 (volume.restrict (Set.Ioc 0 t))) :
    shearVelDuhamel ν hν (c • u_s₀) (c • R) t = c • shearVelDuhamel ν hν u_s₀ R t := by
  have hcR : MemLp (fun s : ℝ ↦ stripModeCLM 0 ((c • R) s)) 2 (volume.restrict (Set.Ioc 0 t)) :=
    (funext fun s ↦ by simp only [Pi.smul_apply, map_smul] : (fun s ↦ stripModeCLM 0 ((c • R) s))
      = c • fun s ↦ stripModeCLM 0 (R s)) ▸ hR.const_smul c
  rw [shearVelDuhamel_eq_embedModeZeroCLM ν hν _ hcR,
    shearVelDuhamel_eq_embedModeZeroCLM ν hν _ hR, ← map_smul]; congr 1
  have h_eq : hcR.toLp (fun s ↦ stripModeCLM 0 ((c • R) s)) =
      c • hR.toLp (fun s ↦ stripModeCLM 0 (R s)) := by
    refine Lp.ext ?_; filter_upwards [hcR.coeFn_toLp, Lp.coeFn_smul c (hR.toLp _),
      hR.coeFn_toLp] with s h1 h2 h3
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3, map_smul]
  rw [h_eq, map_smul, map_smul, map_smul, smul_sub]

theorem shearVelDuhamel_sub (ν : ℝ) (hν : 0 < ν) (u_s₁ u_s₂ : StripL2)
    {R₁ R₂ : ℝ → StripL2} {t : ℝ}
    (hR₁ : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R₁ s)) 2 (volume.restrict (Set.Ioc 0 t)))
    (hR₂ : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R₂ s)) 2 (volume.restrict (Set.Ioc 0 t))) :
    shearVelDuhamel ν hν u_s₁ R₁ t - shearVelDuhamel ν hν u_s₂ R₂ t =
      shearVelDuhamel ν hν (u_s₁ - u_s₂) (R₁ - R₂) t := by
  have hR₂' : MemLp (fun s : ℝ ↦ stripModeCLM 0 ((-R₂) s)) 2 (volume.restrict (Set.Ioc 0 t)) :=
    (funext fun s ↦ by simp only [Pi.neg_apply, map_neg] :
      (fun s : ℝ ↦ stripModeCLM 0 ((-R₂) s)) = -(fun s ↦ stripModeCLM 0 (R₂ s))) ▸ hR₂.neg
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (shearVelDuhamel ν hν u_s₂ R₂ t),
    ← shearVelDuhamel_smul ν hν (-1) u_s₂ hR₂, neg_one_smul, neg_one_smul,
    ← shearVelDuhamel_add ν hν u_s₁ (-u_s₂) hR₁ hR₂', ← sub_eq_add_neg, ← sub_eq_add_neg]

theorem norm_shearVelDuhamel_sq_le (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2) {R : ℝ → StripL2}
    {t : ℝ} (ht : 0 ≤ t)
    (hR : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R s)) 2 (volume.restrict (Set.Ioc 0 t))) :
    ‖shearVelDuhamel ν hν u_s₀ R t‖ ^ 2 ≤
      ‖projZeroL2 u_s₀‖ ^ 2 + (2 * ν)⁻¹ * ∫ s in (0 : ℝ)..t, ‖projZeroL2 (R s)‖ ^ 2 := by
  rw [shearVelDuhamel_eq_embedModeZeroCLM ν hν u_s₀ hR, norm_embedModeZeroCLM_sq_of_im_zero
    (ae_im_zero_of_modeConj (modeConj_shearVel_mode ν hν u_s₀ hR))]
  refine (mul_le_mul_of_nonneg_left (norm_modeHeat_sub_shearModeForceCLM_sq_le ν hν ht
    (stripModeCLM 0 u_s₀) (hR.toLp _)) (by positivity)).trans_eq ?_
  have hR_norm : 2 * Real.pi * ‖hR.toLp (fun s ↦ stripModeCLM 0 (R s))‖ ^ 2 =
      ∫ s in (0 : ℝ)..t, ‖projZeroL2 (R s)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le ht, ← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
    exact integral_congr_ae (by filter_upwards [hR.coeFn_toLp] with s hs; rw [hs,
      norm_projZeroL2_sq])
  rw [mul_add, norm_projZeroL2_sq u_s₀, ← mul_assoc, mul_right_comm (2 * Real.pi) (2 * ν)⁻¹,
    hR_norm, mul_comm _ (2 * ν)⁻¹]

theorem norm_shearVelDuhamel_sq_le_of_memLp (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2)
    {R : ℝ → StripL2} {t : ℝ} (ht : 0 ≤ t) (hR : MemLp R 2 (volume.restrict (Set.Ioc 0 t))) :
    ‖shearVelDuhamel ν hν u_s₀ R t‖ ^ 2 ≤
      ‖projZeroL2 u_s₀‖ ^ 2 + (2 * ν)⁻¹ * ∫ s in (0 : ℝ)..t, ‖R s‖ ^ 2 := by
  refine (norm_shearVelDuhamel_sq_le ν hν u_s₀ ht ((stripModeCLM 0).comp_memLp' hR)).trans ?_
  gcongr; rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  exact setIntegral_mono_on (projZeroL2.comp_memLp' hR).norm.integrable_sq hR.norm.integrable_sq
    measurableSet_Ioc fun s _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_projZeroL2_apply_le _) 2

theorem norm_shearVelDuhamel_sub_sq_le (ν : ℝ) (hν : 0 < ν) (u_s₁ u_s₂ : StripL2)
    {R₁ R₂ : ℝ → StripL2} {t : ℝ} (ht : 0 ≤ t)
    (hR₁ : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R₁ s)) 2 (volume.restrict (Set.Ioc 0 t)))
    (hR₂ : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R₂ s)) 2 (volume.restrict (Set.Ioc 0 t))) :
    ‖shearVelDuhamel ν hν u_s₁ R₁ t - shearVelDuhamel ν hν u_s₂ R₂ t‖ ^ 2 ≤
      ‖projZeroL2 (u_s₁ - u_s₂)‖ ^ 2 +
        (2 * ν)⁻¹ * ∫ s in (0 : ℝ)..t, ‖projZeroL2 (R₁ s - R₂ s)‖ ^ 2 := by
  have hR₁₂ : MemLp (fun s : ℝ ↦ stripModeCLM 0 ((R₁ - R₂) s)) 2 (volume.restrict (Set.Ioc 0 t)) :=
    (funext fun s ↦ by simp only [Pi.sub_apply, map_sub] : (fun s ↦ stripModeCLM 0 ((R₁ - R₂) s))
      = (fun s ↦ stripModeCLM 0 (R₁ s)) - fun s ↦ stripModeCLM 0 (R₂ s)) ▸ hR₁.sub hR₂
  rw [shearVelDuhamel_sub ν hν u_s₁ u_s₂ hR₁ hR₂]
  exact norm_shearVelDuhamel_sq_le ν hν (u_s₁ - u_s₂) ht hR₁₂

theorem norm_shearVelDuhamel_sub_le (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2)
    {R₁ R₂ : ℝ → StripL2} {t : ℝ} (ht : 0 ≤ t)
    (hR₁ : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R₁ s)) 2 (volume.restrict (Set.Ioc 0 t)))
    (hR₂ : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R₂ s)) 2 (volume.restrict (Set.Ioc 0 t))) :
    ‖shearVelDuhamel ν hν u_s₀ R₁ t - shearVelDuhamel ν hν u_s₀ R₂ t‖ ≤
      (2 * ν) ^ (-(1 : ℝ) / 2) * Real.sqrt (∫ s in (0 : ℝ)..t, ‖projZeroL2 (R₁ s - R₂ s)‖ ^ 2) := by
  have hsq := norm_shearVelDuhamel_sub_sq_le ν hν u_s₀ u_s₀ ht hR₁ hR₂
  rw [sub_self, map_zero, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
  refine le_of_sq_le_sq (hsq.trans_eq ?_) (by positivity)
  rw [mul_pow, rpow_neg_half_sq hν,
    Real.sq_sqrt (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)]

theorem continuousOn_shearVelDuhamel_Icc (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2)
    {R : ℝ → StripL2} {T : ℝ} (hT : 0 ≤ T)
    (hR : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R s)) 2 (volume.restrict (Set.Ioc 0 T))) :
    ContinuousOn (shearVelDuhamel ν hν u_s₀ R) (Set.Icc 0 T) := by
  have hsemi :=
    ((modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator_continuousOn_Ici
      (stripModeCLM 0 u_s₀)).mono (Set.Icc_subset_Ici_self : Set.Icc 0 T ⊆ Set.Ici 0)
  refine embedModeZeroCLM.continuous.comp_continuousOn
    ((hsemi.sub (continuousOn_shearModeForceCLM_Icc ν hν hT hR)).congr fun t ht ↦ ?_)
  have hRt := hR.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
  rw [Pi.sub_apply, dite_eq_left hRt, dite_eq_left ht]

theorem continuousOn_shearVelDuhamel (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2) {R : ℝ → StripL2}
    (hR : ∀ T : ℝ, 0 ≤ T →
      MemLp (fun s : ℝ ↦ stripModeCLM 0 (R s)) 2 (volume.restrict (Set.Ioc 0 T))) :
    ContinuousOn (shearVelDuhamel ν hν u_s₀ R) (Set.Ici 0) := fun t₀ ht₀ ↦ by
  have hT : 0 ≤ t₀ + 1 := by linarith [Set.mem_Ici.mp ht₀]
  exact (((continuousOn_shearVelDuhamel_Icc ν hν u_s₀ hT (hR (t₀ + 1) hT)) t₀
    ⟨ht₀, by linarith⟩).tendsto).mono_left
      (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (Icc_add_one_mem_nhdsWithin_Ici t₀)))

theorem inner_stripModeCLM_zero_shearVelDuhamel_modeDerivY (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2)
    {R : ℝ → StripL2} {t : ℝ} (ht : 0 ≤ t)
    (hR : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R s)) 2 (volume.restrict (Set.Ioc 0 t)))
    (φ : SchwartzMap ℝ ℂ) :
    ⟪stripModeCLM 0 (shearVelDuhamel ν hν u_s₀ R t), φ.toLp 2 volume⟫_ℂ =
      ⟪(modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t
          (stripModeCLM 0 u_s₀), φ.toLp 2 volume⟫_ℂ +
        ∫ s in Set.Ioc 0 t, ⟪stripModeCLM 0 (R s),
          (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator (t - s)
            (modeDerivY (φ.toLp 2 volume))⟫_ℂ := by
  rw [stripModeCLM_zero_shearVelDuhamel ν hν u_s₀ hR, inner_sub_left,
    inner_shearModeForceCLM_modeDerivY ν hν ht _ φ, sub_neg_eq_add]; congr 1
  exact integral_congr_ae (by filter_upwards [hR.coeFn_toLp] with s hs; rw [hs])

theorem inner_stripModeCLM_zero_shearVelDuhamel_derivY (ν : ℝ) (hν : 0 < ν) (u_s₀ : StripL2)
    {R : ℝ → StripL2} {t : ℝ} (ht : 0 ≤ t)
    (hR : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R s)) 2 (volume.restrict (Set.Ioc 0 t)))
    (φ : SchwartzMap ℝ ℂ) :
    ⟪stripModeCLM 0 (shearVelDuhamel ν hν u_s₀ R t), modeDerivY (φ.toLp 2 volume)⟫_ℂ =
      ⟪(modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator t
          (stripModeCLM 0 u_s₀), modeDerivY (φ.toLp 2 volume)⟫_ℂ +
        ∫ s in Set.Ioc 0 t, ⟪stripModeCLM 0 (R s),
          (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator (t - s)
            (modeDerivY2 (φ.toLp 2 volume))⟫_ℂ := by
  have h1 := inner_stripModeCLM_zero_shearVelDuhamel_modeDerivY ν hν u_s₀ ht hR
    (SchwartzMap.derivCLM ℂ ℂ φ)
  rwa [← modeDerivY_schwartz φ, ← modeDerivY2_eq_modeDerivY_modeDerivY (memModeH2_schwartz φ)] at h1

theorem exists_nontrivial_shearVelDuhamel {ν : ℝ} (hν : 0 < ν) :
    ∃ u_s₀ : StripL2, u_s₀ ≠ 0 ∧ projNonzeroL2 u_s₀ = 0 ∧ shearVelDuhamel ν hν u_s₀ 0 0 ≠ 0 := by
  have hgauss : embedModeZeroCLM modeGaussian ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (stripModeCLM 0) h0
    rw [stripModeCLM_embedModeZeroCLM_zero_of_im_zero (by
      filter_upwards [coeFn_modeGaussian] with y hy; simp only [hy, Complex.ofReal_im]),
      map_zero] at h1
    exact modeGaussian_ne_zero h1
  refine ⟨embedModeZeroCLM modeGaussian, hgauss, ?_, ?_⟩
  · rw [projNonzeroL2_def, sub_apply, ContinuousLinearMap.id_apply,
      projZeroL2_embedModeZeroCLM, sub_self]
  · rwa [shearVelDuhamel_zero, projZeroL2_embedModeZeroCLM]

end Papers.arxiv_2108_11602

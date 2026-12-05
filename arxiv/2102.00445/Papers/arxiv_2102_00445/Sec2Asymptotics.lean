module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansour Toufik, Reza Rastegar, Armend
   Shabani, "On column-convex and convex Carlitz polyominoes", arXiv:2102.00445,
   https://arxiv.org/abs/2102.00445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.DeltaTransfer
public import Papers.arxiv_2102_00445.Sec2Diagonal

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Section 2: Asymptotics of Column-Convex Carlitz Polyominoes

Analytic continuation to a Flajolet–Odlyzko $\Delta$-domain around $\rho = 1/4$ and singularity
transfer for the perimeter generating function of column-convex Carlitz polyominoes
(Corollary 2.4(1), `main.tex` line 373), proved in Lean with standard Lean axioms.

This module also provides reusable complex half-power, disc-representation (`RepOnBall`), and
$\sqrt{1 - z / \rho}$ expansion helpers for Section 2 moment asymptotics.

## Main declarations

- Half-power and $\Delta$-domain geometry helpers: `cpow_half_sq_eq`, `cpow_half_mul_neg_half`,
  `cpow_neg_half_mul_half`, `norm_cpow_half_sq`, `norm_cpow_half_eq`, `norm_cpow_half_eq_rpow`,
  `norm_cpow_neg_half_eq_rpow`, `re_cpow_half_pos_of_re_pos`,
  `abs_im_lt_re_cpow_half_of_re_pos`, `re_cpow_half_mul_pos_of_re_pos`,
  `cpow_half_mul_eq_of_re_pos`, `ofReal_sqrt_eq_cpow_half`, `re_pos_of_norm_sub_one_lt_one`,
  `slitPlane_of_re_pos`, `norm_lt_of_mem_rescaledDeltaDomain`,
  `norm_one_sub_div_sq_lt_of_re_nonpos`, `ball_subset_rescaledDeltaDomain`.
- Complex power-series disc representation and uniqueness: `RepOnBall`, `repOnBall_def`,
  `RepOnBall.pos`, `RepOnBall.hasSum`, `RepOnBall.mono`, `RepOnBall.congr`, `repOnBall_C`,
  `repOnBall_zero`, `repOnBall_one`, `repOnBall_ofNat`, `repOnBall_X`, `RepOnBall.const_mul`,
  `RepOnBall.add`, `RepOnBall.sub`, `RepOnBall.neg`, `RepOnBall.mul`, `RepOnBall.pow`,
  `RepOnBall.hasFPowerSeriesOnBall`, `repOnBall_taylor_of_differentiableOn`, `repOnBall_eq`,
  `repOnBall_inv_of_differentiableOn`, `repOnBall_expand_two`, `repOnBall_posSqrt_of_polynomial`,
  `eqOn_ball_of_eqOn_real`, `eventually_hasSum_map_rat_of_repOnBall`.
- Asymptotic $\sqrt{1 - z / \rho}$ expansion algebra: `one_sub_div_isLittleO_rpow_half`,
  `sub_isLittleO_one_sub_div_rpow_half`, `differentiableAt_sub_isLittleO_half`,
  `isLittleO_const_of_tendsto_neg_half`, `isLittleO_sub_mul_cpow_neg_half_of_tendsto`,
  `halfExp_add`, `halfExp_sub`, `halfExp_neg`, `halfExp_const_mul`, `halfExp_mul`,
  `halfExp_inv`, `halfExp_div`.
- Corollary 2.4(1) (`main.tex` line 373): `cor2_4_carl_perim_isEquivalent`.
-/

public section

namespace Papers.arxiv_2102_00445

open Combinatorics.Analytic Combinatorics.Grid Filter Asymptotics
open scoped Nat Topology Asymptotics PowerSeries NNReal

/-! ### 1. Complex Half-Power and $\Delta$-Domain Geometry Helpers -/

lemma cpow_half_sq_eq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [sq, ← Complex.cpow_add _ _ hw]; norm_num

lemma cpow_half_mul_neg_half {w : ℂ} (hw : w ≠ 0) :
    w ^ (1 / 2 : ℂ) * w ^ (-(1 / 2 : ℂ)) = 1 := by
  rw [← Complex.cpow_add _ _ hw, add_neg_cancel, Complex.cpow_zero]

lemma cpow_neg_half_mul_half {w : ℂ} (hw : w ≠ 0) :
    w ^ (-(1 / 2 : ℂ)) * w ^ (1 / 2 : ℂ) = 1 := by
  rw [mul_comm, cpow_half_mul_neg_half hw]

lemma norm_cpow_half_sq (w : ℂ) : ‖w ^ (1 / 2 : ℂ)‖ ^ 2 = ‖w‖ := by
  rw [← norm_pow, cpow_half_sq_eq]

lemma norm_cpow_half_eq (w : ℂ) : ‖w ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖w‖ := by
  rw [← norm_cpow_half_sq w, Real.sqrt_sq (norm_nonneg _)]

lemma norm_cpow_half_eq_rpow (w : ℂ) : ‖w ^ (1 / 2 : ℂ)‖ = ‖w‖ ^ (1 / 2 : ℝ) := by
  rw [norm_cpow_half_eq, Real.sqrt_eq_rpow]

lemma norm_cpow_neg_half_eq_rpow (w : ℂ) : ‖w ^ (-(1 / 2 : ℂ))‖ = ‖w‖ ^ (-(1 / 2 : ℝ)) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [Complex.cpow_neg, norm_inv, norm_cpow_half_eq_rpow, Real.rpow_neg (norm_nonneg _)]

lemma re_cpow_half_pos_of_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < (w ^ (1 / 2 : ℂ)).re := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hmem := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  have hc : 0 < Real.cos (w.arg / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    simp only [Complex.mul_im, Complex.log_im]; norm_num; ring
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.exp_re, him]
  exact mul_pos (Real.exp_pos _) hc

lemma abs_im_lt_re_cpow_half_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    |(w ^ (1 / 2 : ℂ)).im| < (w ^ (1 / 2 : ℂ)).re := by
  have hre := re_cpow_half_pos_of_re_pos hw
  have hsq : (w ^ (1 / 2 : ℂ)).re ^ 2 - (w ^ (1 / 2 : ℂ)).im ^ 2 = w.re := by
    have h := congrArg Complex.re (cpow_half_sq_eq w); rw [sq, Complex.mul_re] at h; linarith
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

lemma re_cpow_half_mul_pos_of_re_pos {w₁ w₂ : ℂ} (h₁ : 0 < w₁.re) (h₂ : 0 < w₂.re) :
    0 < (w₁ ^ (1 / 2 : ℂ) * w₂ ^ (1 / 2 : ℂ)).re := by
  have ha₁ := abs_im_lt_re_cpow_half_of_re_pos h₁
  have ha₂ := abs_im_lt_re_cpow_half_of_re_pos h₂
  have hr₁ := re_cpow_half_pos_of_re_pos h₁
  have hr₂ := re_cpow_half_pos_of_re_pos h₂
  rw [Complex.mul_re]
  have hmul : |(w₁ ^ (1 / 2 : ℂ)).im * (w₂ ^ (1 / 2 : ℂ)).im| <
      (w₁ ^ (1 / 2 : ℂ)).re * (w₂ ^ (1 / 2 : ℂ)).re := by
    rw [abs_mul]; nlinarith [abs_nonneg (w₁ ^ (1 / 2 : ℂ)).im, abs_nonneg (w₂ ^ (1 / 2 : ℂ)).im]
  linarith [le_abs_self ((w₁ ^ (1 / 2 : ℂ)).im * (w₂ ^ (1 / 2 : ℂ)).im)]

lemma cpow_half_mul_eq_of_re_pos {w₁ w₂ : ℂ} (h₁ : 0 < w₁.re) (h₂ : 0 < w₂.re) :
    w₁ ^ (1 / 2 : ℂ) * w₂ ^ (1 / 2 : ℂ) = (w₁ * w₂) ^ (1 / 2 : ℂ) :=
  (TauCeti.mul_cpow_of_re_pos h₁ h₂ (1 / 2 : ℂ)).symm

lemma ofReal_sqrt_eq_cpow_half {x : ℝ} (hx : 0 ≤ x) :
    ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]; norm_num

lemma re_pos_of_norm_sub_one_lt_one {w : ℂ} (hw : ‖w - 1‖ < 1) : 0 < w.re := by
  have h1 : (1 - w).re ≤ ‖1 - w‖ := Complex.re_le_norm (1 - w)
  rw [norm_sub_rev] at h1; simp only [Complex.sub_re, Complex.one_re] at h1; linarith

lemma slitPlane_of_re_pos {w : ℂ} (hw : 0 < w.re) : w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl hw)

lemma norm_lt_of_mem_rescaledDeltaDomain {ρ : ℂ} {ang R : ℝ} {z : ℂ} (hρ : ρ ≠ 0)
    (hz : z ∈ rescaledDeltaDomain ρ ang R) : ‖z‖ < R * ‖ρ‖ := by
  rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff, norm_div] at hz
  exact (div_lt_iff₀ (norm_pos_iff.mpr hρ)).mp hz.1

lemma norm_one_sub_div_sq_lt_of_re_nonpos {ρ : ℂ} {ang : ℝ} {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain ρ ang (33 / 32)) (hre : (1 - z / ρ).re ≤ 0) :
    ‖1 - z / ρ‖ ^ 2 < 65 / 1024 ∧ 1 ≤ (z / ρ).re := by
  rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff] at hz
  have hu : 1 ≤ (z / ρ).re := by simp only [Complex.sub_re, Complex.one_re] at hre; linarith
  have hnsq : ‖z / ρ‖ ^ 2 < (33 / 32 : ℝ) ^ 2 := by nlinarith [norm_nonneg (z / ρ), hz.1]
  have hsub : ‖1 - z / ρ‖ ^ 2 = 1 - 2 * (z / ρ).re + ‖z / ρ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]; ring
  exact ⟨by linarith, hu⟩

lemma ball_subset_rescaledDeltaDomain {ρ : ℝ} (hρ : 0 < ρ) {ang R : ℝ} (hang : ang < Real.pi / 2)
    (hR : 1 ≤ R) : Metric.ball (0 : ℂ) ρ ⊆ rescaledDeltaDomain (ρ : ℂ) ang R := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [mem_rescaledDeltaDomain_iff]
  refine ball_subset_deltaDomain hang hR ?_
  rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  exact (div_lt_one hρ).mpr hz

/-! ### 2. Complex Disc Representation `RepOnBall` and Taylor Uniqueness -/

/-- A formal power series `s : ℂ⟦X⟧` represents `f : ℂ → ℂ` on `Metric.ball 0 r` when `0 < r` and
`∑' n, coeff n s * w ^ n` converges unconditionally to `f w` for `‖w‖ < r`. -/
def RepOnBall (s : ℂ⟦X⟧) (f : ℂ → ℂ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ w : ℂ, ‖w‖ < r → HasSum (fun n : ℕ ↦ PowerSeries.coeff n s * w ^ n) (f w)

lemma repOnBall_def (s : ℂ⟦X⟧) (f : ℂ → ℂ) (r : ℝ) :
    RepOnBall s f r ↔
      0 < r ∧ ∀ w : ℂ, ‖w‖ < r → HasSum (fun n : ℕ ↦ PowerSeries.coeff n s * w ^ n) (f w) :=
  Iff.rfl

lemma RepOnBall.pos {s : ℂ⟦X⟧} {f : ℂ → ℂ} {r : ℝ} (h : RepOnBall s f r) : 0 < r :=
  (repOnBall_def s f r).mp h |>.1

lemma RepOnBall.hasSum {s : ℂ⟦X⟧} {f : ℂ → ℂ} {r : ℝ} (h : RepOnBall s f r)
    {w : ℂ} (hw : ‖w‖ < r) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n s * w ^ n) (f w) :=
  (repOnBall_def s f r).mp h |>.2 w hw

lemma RepOnBall.mono {s : ℂ⟦X⟧} {f : ℂ → ℂ} {r r' : ℝ} (h : RepOnBall s f r)
    (hr' : 0 < r') (hle : r' ≤ r) : RepOnBall s f r' :=
  (repOnBall_def s f r').mpr ⟨hr', fun _ hw ↦ h.hasSum (hw.trans_le hle)⟩

lemma RepOnBall.congr {s : ℂ⟦X⟧} {f g : ℂ → ℂ} {r : ℝ} (h : RepOnBall s f r)
    (hfg : ∀ w : ℂ, ‖w‖ < r → f w = g w) : RepOnBall s g r :=
  (repOnBall_def s g r).mpr ⟨h.pos, fun w hw ↦ hfg w hw ▸ h.hasSum hw⟩

private lemma RepOnBall.onOpenDisc {s : ℂ⟦X⟧} {f : ℂ → ℂ} {r : ℝ} (h : RepOnBall s f r) :
    s.OnOpenDisc r := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r' hr'0 hr'lt
  rw [PowerSeries.isRestricted_iff']
  have hlim := ((h.hasSum (w := (r' : ℂ)) (by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr'0.le] using
      hr'lt)).summable.tendsto_atTop_zero).norm
  rw [norm_zero] at hlim
  exact hlim.congr fun t ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr'0.le]

lemma repOnBall_C (a : ℂ) {r : ℝ} (hr : 0 < r) : RepOnBall (PowerSeries.C a) (fun _ ↦ a) r := by
  refine (repOnBall_def _ _ _).mpr ⟨hr, fun w _ ↦ ?_⟩
  have h0 : (fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.C a) * w ^ n) =
      fun n : ℕ ↦ if n = 0 then a else 0 := by
    ext n; rw [PowerSeries.coeff_C]; split_ifs with hn <;> simp [hn]
  rw [h0]; exact hasSum_ite_eq 0 a

lemma repOnBall_zero {r : ℝ} (hr : 0 < r) : RepOnBall (0 : ℂ⟦X⟧) (fun _ ↦ 0) r := by
  simpa using repOnBall_C 0 hr

lemma repOnBall_one {r : ℝ} (hr : 0 < r) : RepOnBall (1 : ℂ⟦X⟧) (fun _ ↦ 1) r := by
  simpa using repOnBall_C 1 hr

lemma repOnBall_ofNat (k : ℕ) [k.AtLeastTwo] {r : ℝ} (hr : 0 < r) :
    RepOnBall (OfNat.ofNat k : ℂ⟦X⟧) (fun _ ↦ (OfNat.ofNat k : ℂ)) r := by
  simpa [map_ofNat] using repOnBall_C (OfNat.ofNat k : ℂ) hr

lemma repOnBall_X {r : ℝ} (hr : 0 < r) : RepOnBall (PowerSeries.X : ℂ⟦X⟧) (fun w ↦ w) r := by
  refine (repOnBall_def _ _ _).mpr ⟨hr, fun w _ ↦ ?_⟩
  have h1 : (fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.X : ℂ⟦X⟧) * w ^ n) =
      fun n : ℕ ↦ if n = 1 then w else 0 := by
    ext n; rw [PowerSeries.coeff_X]; split_ifs with hn <;> simp [hn]
  rw [h1]; exact hasSum_ite_eq 1 w

lemma RepOnBall.const_mul {s : ℂ⟦X⟧} {f : ℂ → ℂ} {r : ℝ} (c : ℂ) (h : RepOnBall s f r) :
    RepOnBall (PowerSeries.C c * s) (fun w ↦ c * f w) r :=
  (repOnBall_def _ _ _).mpr ⟨h.pos, fun _ hw ↦ by
    simpa [PowerSeries.coeff_C_mul, mul_assoc] using (h.hasSum hw).mul_left c⟩

lemma RepOnBall.add {s₁ s₂ : ℂ⟦X⟧} {f₁ f₂ : ℂ → ℂ} {r : ℝ}
    (h₁ : RepOnBall s₁ f₁ r) (h₂ : RepOnBall s₂ f₂ r) :
    RepOnBall (s₁ + s₂) (fun w ↦ f₁ w + f₂ w) r :=
  (repOnBall_def _ _ _).mpr ⟨h₁.pos, fun _ hw ↦ by
    simp only [map_add, add_mul]; exact (h₁.hasSum hw).add (h₂.hasSum hw)⟩

lemma RepOnBall.sub {s₁ s₂ : ℂ⟦X⟧} {f₁ f₂ : ℂ → ℂ} {r : ℝ}
    (h₁ : RepOnBall s₁ f₁ r) (h₂ : RepOnBall s₂ f₂ r) :
    RepOnBall (s₁ - s₂) (fun w ↦ f₁ w - f₂ w) r :=
  (repOnBall_def _ _ _).mpr ⟨h₁.pos, fun _ hw ↦ by
    simp only [map_sub, sub_mul]; exact (h₁.hasSum hw).sub (h₂.hasSum hw)⟩

lemma RepOnBall.neg {s : ℂ⟦X⟧} {f : ℂ → ℂ} {r : ℝ} (h : RepOnBall s f r) :
    RepOnBall (-s) (fun w ↦ -f w) r :=
  (repOnBall_def _ _ _).mpr ⟨h.pos, fun _ hw ↦ by
    simp only [map_neg, neg_mul]; exact (h.hasSum hw).neg⟩

lemma RepOnBall.mul {s₁ s₂ : ℂ⟦X⟧} {f₁ f₂ : ℂ → ℂ} {r : ℝ}
    (h₁ : RepOnBall s₁ f₁ r) (h₂ : RepOnBall s₂ f₂ r) :
    RepOnBall (s₁ * s₂) (fun w ↦ f₁ w * f₂ w) r := by
  have hd₁ : s₁.OnOpenDisc r := h₁.onOpenDisc
  have hd₂ : s₂.OnOpenDisc r := h₂.onOpenDisc
  refine (repOnBall_def _ _ _).mpr ⟨h₁.pos, fun w hw ↦ ?_⟩
  have hs₁ : s₁.evalAt w = f₁ w :=
    (hd₁.hasSum_evalAt hw).unique (by simpa [smul_eq_mul] using h₁.hasSum hw)
  have hs₂ : s₂.evalAt w = f₂ w :=
    (hd₂.hasSum_evalAt hw).unique (by simpa [smul_eq_mul] using h₂.hasSum hw)
  have hmul := (hd₁.mul hd₂).hasSum_evalAt hw
  rw [hd₁.evalAt_mul hd₂ hw, hs₁, hs₂] at hmul
  simpa [smul_eq_mul] using hmul

lemma RepOnBall.pow {s : ℂ⟦X⟧} {f : ℂ → ℂ} {r : ℝ} (h : RepOnBall s f r) :
    ∀ k : ℕ, RepOnBall (s ^ k) (fun w ↦ f w ^ k) r
  | 0 => (repOnBall_one h.pos).congr (fun _ _ ↦ by simp)
  | k + 1 => ((h.pow k).mul h).congr (fun _ _ ↦ by simp [pow_succ])

lemma RepOnBall.hasFPowerSeriesOnBall {s : ℂ⟦X⟧} {f : ℂ → ℂ} {r : ℝ} (h : RepOnBall s f r) :
    HasFPowerSeriesOnBall f (.ofScalars ℂ fun n ↦ PowerSeries.coeff n s) 0
      (ENNReal.ofReal (r / 2)) := by
  have hr2 : 0 < r / 2 := half_pos h.pos
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_, ENNReal.ofReal_pos.mpr hr2,
    fun {y} hy ↦ ?_⟩
  · have hr'_lt : (r' : ℝ) < r / 2 := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr2] at hr'
    have hs := h.hasSum (w := (r' : ℂ)) (by
      simpa [Complex.norm_real, Real.norm_of_nonneg r'.2] using hr'_lt.trans (half_lt_self h.pos))
    have hbd := tendsto_zero_iff_norm_tendsto_zero.mp hs.summable.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd) 1 zero_lt_one
    let C : ℝ := max 1 ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun n ↦
        ‖PowerSeries.coeff n s * (r' : ℂ) ^ n‖)
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hle : ‖PowerSeries.coeff n s * (r' : ℂ) ^ n‖ ≤ C := by
      rcases lt_or_ge n (N + 1) with hn | hn
      · exact (Finset.le_sup' (fun k ↦ ‖PowerSeries.coeff k s * (r' : ℂ) ^ k‖)
          (Finset.mem_range.mpr hn)).trans (le_max_right (1 : ℝ) _)
      · have hbn := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hbn
        exact hbn.le.trans (le_max_left _ _)
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r'.2] using hle
  · have hy_lt : ‖y‖ < r / 2 := by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff hr2] at hy
    simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      h.hasSum (hy_lt.trans (half_lt_self h.pos))

lemma repOnBall_taylor_of_differentiableOn {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r)) :
    RepOnBall (PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)) f (r / 2) := by
  let R : ℝ≥0 := ⟨r / 2, (half_pos hr).le⟩
  have hR : 0 < R := half_pos hr
  have hfps := (hf.mono (Metric.closedBall_subset_ball (half_lt_self hr))).hasFPowerSeriesOnBall hR
  refine (repOnBall_def _ _ _).mpr ⟨half_pos hr, fun w hw ↦ ?_⟩
  have hy : w ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ‖w‖ < ENNReal.ofReal (r / 2)
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hr)).mpr hw
  have hsum := hfps.hasSum_iteratedFDeriv hy
  rw [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hmap : (iteratedFDeriv ℂ n f 0 fun _ ↦ w) = w ^ n * iteratedDeriv n f 0 := by
    have hfun : (fun _ : Fin n ↦ w) = fun _ : Fin n ↦ w • (1 : ℂ) := by ext _; simp
    rw [hfun, (iteratedFDeriv ℂ n f 0).map_smul_univ (fun _ ↦ w) (fun _ ↦ (1 : ℂ)),
      Finset.prod_const, Finset.card_fin, ← iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul]
  rw [PowerSeries.coeff_mk, hmap, smul_eq_mul]; ring

lemma repOnBall_eq {s₁ s₂ : ℂ⟦X⟧} {f : ℂ → ℂ} {r₁ r₂ : ℝ}
    (h₁ : RepOnBall s₁ f r₁) (h₂ : RepOnBall s₂ f r₂) : s₁ = s₂ := by
  have hfps₁ := h₁.hasFPowerSeriesOnBall
  have hfps₂ := h₂.hasFPowerSeriesOnBall
  ext n
  have hfac₁ := hfps₁.factorial_smul (1 : ℂ) n
  have hfac₂ := hfps₂.factorial_smul (1 : ℂ) n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul] at hfac₁ hfac₂
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero) (hfac₁.trans hfac₂.symm)

lemma repOnBall_inv_of_differentiableOn {s : ℂ⟦X⟧} {f : ℂ → ℂ} {r : ℝ}
    (hs : RepOnBall s f r) (hcc : PowerSeries.constantCoeff s ≠ 0)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r))
    (hf_ne : ∀ w ∈ Metric.ball (0 : ℂ) r, f w ≠ 0) :
    RepOnBall s⁻¹ (fun w ↦ (f w)⁻¹) (r / 2) := by
  let t : ℂ⟦X⟧ :=
    PowerSeries.mk fun n ↦ iteratedDeriv n (fun w ↦ (f w)⁻¹) 0 / (n.factorial : ℂ)
  have ht : RepOnBall t (fun w ↦ (f w)⁻¹) (r / 2) :=
    repOnBall_taylor_of_differentiableOn hs.pos (hf_diff.inv hf_ne)
  have hst : RepOnBall (s * t) (fun _ ↦ 1) (r / 2) :=
    ((hs.mono (half_pos hs.pos) (half_lt_self hs.pos).le).mul ht).congr fun w hw ↦
      mul_inv_cancel₀ (hf_ne w (by
        simpa [Metric.mem_ball, dist_zero_right] using hw.trans (half_lt_self hs.pos)))
  have hst_eq : s * t = 1 := repOnBall_eq hst (repOnBall_one zero_lt_one)
  have ht_eq : t = s⁻¹ := by
    calc t = (s⁻¹ * s) * t := by rw [PowerSeries.inv_mul_cancel s hcc, one_mul]
      _ = s⁻¹ := by rw [mul_assoc, hst_eq, mul_one]
  rwa [← ht_eq]

lemma repOnBall_expand_two {s : ℂ⟦X⟧} {f : ℂ → ℂ} {r : ℝ} (h : RepOnBall s f r) :
    RepOnBall (PowerSeries.expand 2 (by norm_num) s) (fun w ↦ f (w ^ 2)) (min 1 r) := by
  refine (repOnBall_def _ _ _).mpr ⟨lt_min zero_lt_one h.pos, fun w hw ↦ ?_⟩
  have hwr : ‖w ^ 2‖ < r := by
    rw [norm_pow, sq]
    calc ‖w‖ * ‖w‖ ≤ ‖w‖ * 1 :=
          mul_le_mul_of_nonneg_left (lt_of_lt_of_le hw (min_le_left _ _)).le (norm_nonneg _)
      _ < r := by simpa using lt_of_lt_of_le hw (min_le_right _ _)
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b hab ↦ by dsimp at hab; omega
  refine (Function.Injective.hasSum_iff hinj fun m hm ↦ ?_).mp ?_
  · have hm2 : ¬ 2 ∣ m := fun ⟨k, hk⟩ ↦ hm ⟨k, hk.symm⟩
    simp [PowerSeries.coeff_expand, hm2]
  · refine (h.hasSum hwr).congr_fun fun n ↦ ?_
    dsimp only [Function.comp_def]; rw [PowerSeries.coeff_expand_mul, pow_mul]

lemma repOnBall_posSqrt_of_polynomial {p_Q : ℚ⟦X⟧} (hp_cc : PowerSeries.constantCoeff p_Q = 1)
    {f_poly f : ℂ → ℂ} {r₀ r : ℝ}
    (hp_rep : RepOnBall (PowerSeries.map (algebraMap ℚ ℂ) p_Q) f_poly r₀)
    (hr : 0 < r) (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r))
    (hf_sq : ∀ w ∈ Metric.ball (0 : ℂ) r, f w ^ 2 = f_poly w) (hf0 : f 0 = 1) :
    RepOnBall (PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.posSqrt p_Q)) f (r / 2) := by
  let s : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)
  have hs : RepOnBall s f (r / 2) := repOnBall_taylor_of_differentiableOn hr hf_diff
  have hs2 : RepOnBall (s ^ 2) f_poly (r / 2) :=
    (hs.pow 2).congr fun w hw ↦
      hf_sq w (by simpa [Metric.mem_ball, dist_zero_right] using hw.trans (half_lt_self hr))
  have hsq_eq : s ^ 2 = PowerSeries.map (algebraMap ℚ ℂ) p_Q := repOnBall_eq hs2 hp_rep
  have hcc_s : PowerSeries.constantCoeff s = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; simp [hf0]
  let s_Q : ℂ⟦X⟧ := PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.posSqrt p_Q)
  have hsq_sQ : s_Q ^ 2 = s ^ 2 := by rw [hsq_eq, ← map_pow, PowerSeries.posSqrt_sq hp_cc]
  have hcc_sQ : PowerSeries.constantCoeff s_Q = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_posSqrt p_Q, map_one]
  have hs_eq : s = s_Q := PowerSeries.eq_of_sq_eq_of_constantCoeff (hcc_s.trans hcc_sQ.symm)
    (by rw [hcc_s, mul_one]; exact isUnit_of_invertible (2 : ℂ)) hsq_sQ.symm rfl
  simpa only [hs_eq] using hs

lemma eqOn_ball_of_eqOn_real {r : ℝ} (hr : 0 < r) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r))
    (hreal : ∀ x : ℝ, |x| < r → f (x : ℂ) = g (x : ℂ)) :
    Set.EqOn f g (Metric.ball (0 : ℂ) r) := by
  refine (hf.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd Metric.isOpen_ball) (convex_ball (0 : ℂ) r).isPreconnected
    (Metric.mem_ball_self hr) ?_
  rw [Filter.frequently_iff]
  intro U hU
  rw [Metric.mem_nhdsWithin_iff] at hU
  obtain ⟨δ, hδ, hsub⟩ := hU
  let t : ℝ := min (r / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hr) (half_pos hδ)
  refine ⟨(t : ℂ), hsub ⟨?_, ?_⟩, hreal t ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  · simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using Complex.ofReal_ne_zero.mpr ht_pos.ne'
  · rw [abs_of_pos ht_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hr)

lemma eventually_hasSum_map_rat_of_repOnBall {s : ℚ⟦X⟧} {f : ℂ → ℂ} {r : ℝ}
    (h : RepOnBall (PowerSeries.map (algebraMap ℚ ℂ) s) f r) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ ↦ (((PowerSeries.coeff n s : ℚ) : ℝ) : ℂ) * z ^ n) (f z) := by
  rw [Metric.eventually_nhds_iff]
  refine ⟨r, h.pos, fun z hz ↦ ?_⟩
  refine (h.hasSum (by simpa [dist_zero_right] using hz)).congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_map, eq_ratCast, Complex.ofReal_ratCast]

/-! ### 3. Asymptotic $\sqrt{1 - z / \rho}$ Expansion Algebra -/

private lemma tendsto_rpow_half_zero {ρ ang R : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ))
      (𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)) (𝓝 0) := by
  have hc : ContinuousAt (fun z : ℂ ↦ Real.sqrt ‖1 - z / (ρ : ℂ)‖) (ρ : ℂ) := by fun_prop
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  simpa [Real.sqrt_eq_rpow, div_self hρc] using hc.mono_left nhdsWithin_le_nhds

private lemma tendsto_cpow_half_zero {ρ ang R : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun z : ℂ ↦ (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
      (𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [norm_cpow_half_eq_rpow] using tendsto_rpow_half_zero (ang := ang) (R := R) hρ

lemma one_sub_div_isLittleO_rpow_half {ρ ang R : ℝ} (hρ : 0 < ρ) :
    (fun z : ℂ ↦ 1 - z / (ρ : ℂ)) =o[𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) := by
  have htend : Tendsto (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖)
      (𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖) (ρ : ℂ) := by fun_prop
    simpa [div_self (Complex.ofReal_ne_zero.mpr hρ.ne')] using hc.mono_left nhdsWithin_le_nhds
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [htend.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with z hz
  have hsq : Real.sqrt ‖1 - z / (ρ : ℂ)‖ ≤ ε := ((Real.sqrt_lt' hε).mpr hz).le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.sqrt_eq_rpow]
  calc ‖1 - z / (ρ : ℂ)‖ = Real.sqrt ‖1 - z / (ρ : ℂ)‖ * Real.sqrt ‖1 - z / (ρ : ℂ)‖ :=
        (Real.mul_self_sqrt (norm_nonneg _)).symm
    _ ≤ ε * Real.sqrt ‖1 - z / (ρ : ℂ)‖ :=
        mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)

lemma sub_isLittleO_one_sub_div_rpow_half {ρ ang R : ℝ} (hρ : 0 < ρ) :
    (fun z : ℂ ↦ z - (ρ : ℂ)) =o[𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) := by
  have hrw : (fun z : ℂ ↦ z - (ρ : ℂ)) = fun z : ℂ ↦ (-(ρ : ℂ)) * (1 - z / (ρ : ℂ)) := by
    ext z; have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'; field_simp; ring
  rw [hrw]; exact (one_sub_div_isLittleO_rpow_half hρ).const_mul_left (-(ρ : ℂ))

lemma differentiableAt_sub_isLittleO_half {ρ ang R : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ}
    (hg : DifferentiableAt ℂ g (ρ : ℂ)) :
    (fun z : ℂ ↦ g z - g (ρ : ℂ)) =o[𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) :=
  (hg.isBigO_sub.mono nhdsWithin_le_nhds).trans_isLittleO
    (sub_isLittleO_one_sub_div_rpow_half hρ)

lemma isLittleO_const_of_tendsto_neg_half {ρ ang R : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ} {c : ℂ}
    (hg : Tendsto g (𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)) (𝓝 c)) :
    g =o[𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (-(1 / 2 : ℝ))) := by
  refine (hg.isBigO_one ℝ).trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have htend : Tendsto (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖)
      (𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖) (ρ : ℂ) := by fun_prop
    simpa [div_self (Complex.ofReal_ne_zero.mpr hρ.ne')] using hc.mono_left nhdsWithin_le_nhds
  filter_upwards [htend.eventually (gt_mem_nhds (lt_min zero_lt_one (sq_pos_of_pos hε))),
    self_mem_nhdsWithin] with z hz hmem
  have hz_ne : 0 < ‖1 - z / (ρ : ℂ)‖ := by
    rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff] at hmem
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hmem.2.1))
  have hsqrt_lt : Real.sqrt ‖1 - z / (ρ : ℂ)‖ < ε :=
    (Real.sqrt_lt' hε).mpr (hz.trans_le (min_le_right _ _))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hz_ne.le _), Real.rpow_neg hz_ne.le,
    ← Real.sqrt_eq_rpow, norm_one, ← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr hz_ne)]
  exact hsqrt_lt.le

lemma isLittleO_sub_mul_cpow_neg_half_of_tendsto {ρ ang R : ℝ} {g : ℂ → ℂ} {c : ℂ}
    (hg : Tendsto g (𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)) (𝓝 c)) :
    (fun z : ℂ ↦ (g z - c) * (1 - z / (ρ : ℂ)) ^ (-(1 / 2 : ℂ)))
      =o[𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (-(1 / 2 : ℝ))) := by
  have hsub : (fun z : ℂ ↦ g z - c) =o[𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)]
      (fun _ : ℂ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hg.sub_const c) ε hε] with z hz
    simpa [Real.dist_eq, norm_one, mul_one] using hz.le
  have hB : (fun z : ℂ ↦ (1 - z / (ρ : ℂ)) ^ (-(1 / 2 : ℂ)))
      =O[𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (-(1 / 2 : ℝ))) :=
    Asymptotics.isBigO_of_le _ fun z ↦ by
      rw [norm_cpow_neg_half_eq_rpow, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  simpa using hsub.mul_isBigO hB

lemma halfExp_add {L : Filter ℂ} {r : ℂ → ℝ} {f₁ f₂ g : ℂ → ℂ} {a₁ a₂ b₁ b₂ : ℂ}
    (h₁ : (fun z ↦ f₁ z - a₁ - b₁ * g z) =o[L] r)
    (h₂ : (fun z ↦ f₂ z - a₂ - b₂ * g z) =o[L] r) :
    (fun z ↦ (f₁ z + f₂ z) - (a₁ + a₂) - (b₁ + b₂) * g z) =o[L] r :=
  (h₁.add h₂).congr_left fun z ↦ by ring

lemma halfExp_sub {L : Filter ℂ} {r : ℂ → ℝ} {f₁ f₂ g : ℂ → ℂ} {a₁ a₂ b₁ b₂ : ℂ}
    (h₁ : (fun z ↦ f₁ z - a₁ - b₁ * g z) =o[L] r)
    (h₂ : (fun z ↦ f₂ z - a₂ - b₂ * g z) =o[L] r) :
    (fun z ↦ (f₁ z - f₂ z) - (a₁ - a₂) - (b₁ - b₂) * g z) =o[L] r :=
  (h₁.sub h₂).congr_left fun z ↦ by ring

lemma halfExp_neg {L : Filter ℂ} {r : ℂ → ℝ} {f g : ℂ → ℂ} {a b : ℂ}
    (h : (fun z ↦ f z - a - b * g z) =o[L] r) :
    (fun z ↦ (-f z) - (-a) - (-b) * g z) =o[L] r :=
  h.neg_left.congr_left fun z ↦ by ring

lemma halfExp_const_mul {L : Filter ℂ} {r : ℂ → ℝ} (c : ℂ) {f g : ℂ → ℂ} {a b : ℂ}
    (h : (fun z ↦ f z - a - b * g z) =o[L] r) :
    (fun z ↦ c * f z - c * a - (c * b) * g z) =o[L] r :=
  (h.const_mul_left c).congr_left fun z ↦ by ring

lemma halfExp_mul {ρ ang R : ℝ} (hρ : 0 < ρ) {f₁ f₂ : ℂ → ℂ} {a₁ a₂ b₁ b₂ : ℂ}
    (h₁ : (fun z : ℂ ↦ f₁ z - a₁ - b₁ * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
      =o[𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)))
    (h₂ : (fun z : ℂ ↦ f₂ z - a₂ - b₂ * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
      =o[𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ))) :
    (fun z : ℂ ↦ f₁ z * f₂ z - a₁ * a₂ - (a₁ * b₂ + b₁ * a₂) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
      =o[𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) := by
  let L := 𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)
  let s : ℂ → ℂ := fun z ↦ (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)
  have hs_tend : Tendsto s L (𝓝 0) := tendsto_cpow_half_zero hρ
  have hf₂_tend : Tendsto f₂ L (𝓝 a₂) := by
    have hsum := ((h₂.isBigO.trans_tendsto (tendsto_rpow_half_zero hρ)).add
      (tendsto_const_nhds (x := a₂))).add (hs_tend.const_mul b₂)
    simpa [add_zero] using hsum.congr fun z ↦ by dsimp only [s]; ring
  have hsq_o : (fun z ↦ (b₁ * b₂) * s z ^ 2) =o[L]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) :=
    ((one_sub_div_isLittleO_rpow_half (ang := ang) (R := R) hρ).const_mul_left
      (b₁ * b₂)).congr_left fun z ↦ by dsimp only [s]; rw [cpow_half_sq_eq]
  have hB_lin : (fun z ↦ a₁ + b₁ * s z) =O[L] (fun _ : ℂ ↦ (1 : ℝ)) :=
    ((tendsto_const_nhds (x := a₁)).add (hs_tend.const_mul b₁)).isBigO_one ℝ
  exact ((((h₁.mul_isBigO (hf₂_tend.isBigO_one ℝ)).congr_right fun _ ↦ mul_one _).add
    ((hB_lin.mul_isLittleO h₂).congr_right fun _ ↦ one_mul _)).add hsq_o).congr_left
    fun z ↦ by dsimp only [s]; ring

lemma halfExp_inv {ρ ang R : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ} {a b : ℂ} (ha : a ≠ 0)
    (h : (fun z : ℂ ↦ f z - a - b * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
      =o[𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ))) :
    (fun z : ℂ ↦ (f z)⁻¹ - a⁻¹ - (-b / a ^ 2) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
      =o[𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) := by
  let L := 𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)
  let s : ℂ → ℂ := fun z ↦ (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)
  have hs_tend : Tendsto s L (𝓝 0) := tendsto_cpow_half_zero hρ
  have hf_tend : Tendsto f L (𝓝 a) := by
    have hsum := ((h.isBigO.trans_tendsto (tendsto_rpow_half_zero hρ)).add
      (tendsto_const_nhds (x := a))).add (hs_tend.const_mul b)
    simpa [add_zero] using hsum.congr fun z ↦ by dsimp only [s]; ring
  have hB_inv : (fun z ↦ (a ^ 2 * f z)⁻¹) =O[L] (fun _ : ℂ ↦ (1 : ℝ)) :=
    ((tendsto_const_nhds (x := a ^ 2)).mul hf_tend |>.inv₀
      (mul_ne_zero (pow_ne_zero 2 ha) ha)).isBigO_one ℝ
  have hB_lin : (fun z ↦ a - b * s z) =O[L] (fun _ : ℂ ↦ (1 : ℝ)) :=
    ((tendsto_const_nhds (x := a)).sub (hs_tend.const_mul b)).isBigO_one ℝ
  have hsq_o : (fun z ↦ b ^ 2 * s z ^ 2) =o[L]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) :=
    ((one_sub_div_isLittleO_rpow_half (ang := ang) (R := R) hρ).const_mul_left
      (b ^ 2)).congr_left fun z ↦ by dsimp only [s]; rw [cpow_half_sq_eq]
  refine ((hsq_o.sub ((hB_lin.mul_isLittleO h).congr_right fun _ ↦ one_mul _)).mul_isBigO
    hB_inv).congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _)
  filter_upwards [hf_tend.eventually_ne ha] with z hz
  dsimp only [s]; field_simp; ring

lemma halfExp_div {ρ ang R : ℝ} (hρ : 0 < ρ) {f₁ f₂ : ℂ → ℂ} {a₁ a₂ b₁ b₂ : ℂ} (ha₂ : a₂ ≠ 0)
    (h₁ : (fun z : ℂ ↦ f₁ z - a₁ - b₁ * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
      =o[𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)))
    (h₂ : (fun z : ℂ ↦ f₂ z - a₂ - b₂ * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
      =o[𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ))) :
    (fun z : ℂ ↦ f₁ z / f₂ z - a₁ / a₂ -
        ((b₁ * a₂ - a₁ * b₂) / a₂ ^ 2) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
      =o[𝓝[rescaledDeltaDomain (ρ : ℂ) ang R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) := by
  refine (halfExp_mul hρ h₁ (halfExp_inv hρ ha₂ h₂)).congr_left fun z ↦ ?_
  field_simp; ring

/-! ### 4. Analytic Continuation and Corollary 2.4(1) (`main.tex` line 373) -/

private noncomputable def carlPerimU : Set ℂ :=
  rescaledDeltaDomain (1 / 4 : ℂ) (Real.pi / 4) (33 / 32)
private def carlPerimD2 (z : ℂ) : ℂ := 8 * z ^ 3 - 27 * z ^ 2 + 36 * z - 18
private def carlPerimP2 (z : ℂ) : ℂ := 1 + 2 * z + z ^ 2 - 4 * z ^ 3
private noncomputable def carlPerimR1 (z : ℂ) : ℂ := (1 - 4 * z) ^ (1 / 2 : ℂ)
private noncomputable def carlPerimR2 (z : ℂ) : ℂ := (carlPerimP2 z) ^ (1 / 2 : ℂ)
private noncomputable def carlPerimA1 (z : ℂ) : ℂ :=
  (2 * (1 + z + 4 * z ^ 2 + carlPerimR1 z * carlPerimR2 z)) ^ (1 / 2 : ℂ)
private noncomputable def carlPerimNum (z : ℂ) : ℂ :=
  (1 - z) * (20 * z ^ 3 - 45 * z ^ 2 + 42 * z - 21) +
    (1 - z) * ((2 * z ^ 2 - 9 * z + 9) * carlPerimA1 z -
      4 * z * (9 - 7 * z) * (1 + 2 * z) / carlPerimA1 z) +
    3 * (z - 1) ^ 2 * (carlPerimR1 z * carlPerimR2 z)
private noncomputable def carlPerimFun (z : ℂ) : ℂ := carlPerimNum z / (4 * carlPerimD2 z)

private lemma carlPerimU_norm_lt {z : ℂ} (hz : z ∈ carlPerimU) : ‖z‖ < 33 / 128 := by
  have h := norm_lt_of_mem_rescaledDeltaDomain (by norm_num : (1 / 4 : ℂ) ≠ 0) hz
  rw [show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num] at h; linarith

private lemma carlPerimD2_re_neg {z : ℂ} (hz : z ∈ carlPerimU) : (carlPerimD2 z).re < 0 := by
  have hzn : ‖z‖ < 1 / 3 := (carlPerimU_norm_lt hz).trans (by norm_num)
  have hbd : ‖8 * z ^ 3 - 27 * z ^ 2 + 36 * z‖ < 16 := by
    have htri := (norm_add_le _ _).trans (add_le_add (norm_sub_le (8 * z ^ 3) (27 * z ^ 2))
      (le_refl ‖36 * z‖))
    have hpow : ‖8 * z ^ 3‖ + ‖27 * z ^ 2‖ + ‖36 * z‖ = 8 * ‖z‖ ^ 3 + 27 * ‖z‖ ^ 2 + 36 * ‖z‖ := by
      simp only [norm_mul, norm_pow]; norm_num
    nlinarith [sq_nonneg ‖z‖, norm_nonneg z]
  have hre : (8 * z ^ 3 - 27 * z ^ 2 + 36 * z).re ≤ ‖8 * z ^ 3 - 27 * z ^ 2 + 36 * z‖ :=
    Complex.re_le_norm _
  simp only [carlPerimD2, Complex.sub_re]
  have h18 : (18 : ℂ).re = 18 := by norm_num
  linarith

private lemma carlPerimP2_re_pos {z : ℂ} (hz : z ∈ carlPerimU) :
    0 < (carlPerimP2 z).re ∧ ‖carlPerimP2 z‖ < 2 := by
  have hzn : ‖z‖ < 1 / 3 := (carlPerimU_norm_lt hz).trans (by norm_num)
  have hbd : ‖carlPerimP2 z - 1‖ < 25 / 27 := by
    rw [show carlPerimP2 z - 1 = 2 * z + z ^ 2 - 4 * z ^ 3 by dsimp [carlPerimP2]; ring]
    have htri := (norm_sub_le (2 * z + z ^ 2) (4 * z ^ 3)).trans
      (add_le_add (norm_add_le (2 * z) (z ^ 2)) (le_refl ‖4 * z ^ 3‖))
    have hpow : ‖2 * z‖ + ‖z ^ 2‖ + ‖4 * z ^ 3‖ = 2 * ‖z‖ + ‖z‖ ^ 2 + 4 * ‖z‖ ^ 3 := by
      simp only [norm_mul, norm_pow]; norm_num
    nlinarith [sq_nonneg ‖z‖, norm_nonneg z]
  have h1 := norm_add_le (carlPerimP2 z - 1) 1
  simp only [sub_add_cancel, norm_one] at h1
  exact ⟨re_pos_of_norm_sub_one_lt_one (hbd.trans (by norm_num)), by linarith⟩

private lemma carlPerimA1_arg_re_pos {z : ℂ} (hz : z ∈ carlPerimU) :
    0 < (2 * (1 + z + 4 * z ^ 2 + carlPerimR1 z * carlPerimR2 z)).re := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  refine mul_pos two_pos ?_
  rw [Complex.add_re]
  obtain ⟨hP2_re, hP2_norm⟩ := carlPerimP2_re_pos hz
  have hzn : ‖z‖ < 33 / 128 := carlPerimU_norm_lt hz
  rcases le_or_gt (1 - 4 * z).re 0 with hre_le | hre_pos
  · have hdiv : z / (1 / 4 : ℂ) = 4 * z := by ring
    obtain ⟨h14_sq, hre_ge⟩ := norm_one_sub_div_sq_lt_of_re_nonpos hz
      (by rw [hdiv]; exact hre_le)
    rw [hdiv] at h14_sq hre_ge
    have hz_re : 1 / 4 ≤ z.re := by
      have h4 : (4 * z).re = 4 * z.re := by simp
      linarith
    have hnorm_14 : ‖1 - 4 * z‖ < 1 / 3 := by
      nlinarith [norm_nonneg (1 - 4 * z), h14_sq]
    have hprod_norm : ‖carlPerimR1 z * carlPerimR2 z‖ < 1 := by
      have hsq : ‖carlPerimR1 z * carlPerimR2 z‖ ^ 2 < 1 := by
        rw [norm_mul, mul_pow, carlPerimR1, carlPerimR2, norm_cpow_half_sq, norm_cpow_half_sq]
        nlinarith [norm_nonneg (1 - 4 * z), norm_nonneg (carlPerimP2 z)]
      nlinarith [norm_nonneg (carlPerimR1 z * carlPerimR2 z)]
    have hz_sq_re : 0 < (z ^ 2).re := by
      have hnsq : z.re ^ 2 + z.im ^ 2 < (33 / 128 : ℝ) ^ 2 := by
        have := Complex.sq_norm z; rw [Complex.normSq_apply, sq] at this
        nlinarith [norm_nonneg z]
      rw [sq, Complex.mul_re]; nlinarith
    have hB_re : 1 < (1 + z + 4 * z ^ 2).re := by
      have h4 : (4 * z ^ 2).re = 4 * (z ^ 2).re := by simp
      simp only [Complex.add_re, Complex.one_re, h4]; linarith
    linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hprod_norm.le)]
  · have hprod_pos : 0 < (carlPerimR1 z * carlPerimR2 z).re :=
      re_cpow_half_mul_pos_of_re_pos hre_pos hP2_re
    have hB_bd : ‖1 + z + 4 * z ^ 2 - 1‖ < 1 := by
      rw [show 1 + z + 4 * z ^ 2 - 1 = z + 4 * z ^ 2 by ring]
      have hzn' : ‖z‖ < 1 / 3 := hzn.trans (by norm_num)
      have h1 := norm_add_le z (4 * z ^ 2)
      have h2 : ‖4 * z ^ 2‖ = 4 * ‖z‖ ^ 2 := by simp [norm_pow]
      nlinarith [norm_nonneg z]
    linarith [re_pos_of_norm_sub_one_lt_one hB_bd]

private lemma carlPerimA1_ne_zero {z : ℂ} (hz : z ∈ carlPerimU) : carlPerimA1 z ≠ 0 := by
  have hre : 0 < (carlPerimA1 z).re := re_cpow_half_pos_of_re_pos (carlPerimA1_arg_re_pos hz)
  intro h0; rw [h0] at hre; simp at hre

private lemma carlPerimFun_differentiableOn : DifferentiableOn ℂ carlPerimFun carlPerimU := by
  have hR1 : DifferentiableOn ℂ carlPerimR1 carlPerimU := by
    refine ((differentiableOn_const 1).sub (differentiableOn_id.const_mul 4)).cpow_const
      fun z hz ↦ ?_
    change (1 - 4 * z : ℂ) ∈ Complex.slitPlane
    rw [show (1 - 4 * z : ℂ) = 1 - z / (1 / 4 : ℂ) by ring]
    exact one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (by positivity) hz
  have hR2 : DifferentiableOn ℂ carlPerimR2 carlPerimU :=
    (by unfold carlPerimP2; fun_prop : DifferentiableOn ℂ carlPerimP2 _).cpow_const
      fun z hz ↦ slitPlane_of_re_pos (carlPerimP2_re_pos hz).1
  have hA1 : DifferentiableOn ℂ carlPerimA1 carlPerimU :=
    (((((differentiableOn_const 1).add differentiableOn_id).add
      ((differentiableOn_id.pow 2).const_mul 4)).add (hR1.mul hR2)).const_mul 2).cpow_const
      fun z hz ↦ slitPlane_of_re_pos (carlPerimA1_arg_re_pos hz)
  have hNum : DifferentiableOn ℂ carlPerimNum carlPerimU := by
    have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) *
        ((2 * z ^ 2 - 9 * z + 9) * carlPerimA1 z -
          4 * z * (9 - 7 * z) * (1 + 2 * z) / carlPerimA1 z)) carlPerimU :=
      ((differentiableOn_const 1).sub differentiableOn_id).mul
        (((by fun_prop : DifferentiableOn ℂ (fun z : ℂ ↦ 2 * z ^ 2 - 9 * z + 9) _).mul hA1).sub
          ((by fun_prop : DifferentiableOn ℂ (fun z : ℂ ↦ 4 * z * (9 - 7 * z) * (1 + 2 * z)) _)
            |>.div hA1 fun _ hz ↦ carlPerimA1_ne_zero hz))
    exact (((by fun_prop : DifferentiableOn ℂ _ _).add h2).add
      ((by fun_prop : DifferentiableOn ℂ _ _).mul (hR1.mul hR2)))
  refine hNum.div (by unfold carlPerimD2; fun_prop) fun z hz h0 ↦ ?_
  have hre := carlPerimD2_re_neg hz
  rw [show carlPerimD2 z = 0 by simpa using h0] at hre; simp at hre

private lemma ball_eighth_quad_re_pos (ε : ℝ) (hε : |ε| ≤ 1) :
    ∀ w ∈ Metric.ball (0 : ℂ) (1 / 8),
      0 < (4 * w ^ 4 + w ^ 2 + 1 + (2 * (ε : ℂ)) * w * (1 + 2 * w ^ 2)).re := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  refine re_pos_of_norm_sub_one_lt_one ?_
  rw [show 4 * w ^ 4 + w ^ 2 + 1 + 2 * (ε : ℂ) * w * (1 + 2 * w ^ 2) - 1 =
    4 * w ^ 4 + w ^ 2 + (2 * (ε : ℂ) * w) * (1 + 2 * w ^ 2) by ring]
  have h1 : ‖(2 * (ε : ℂ) * w) * (1 + 2 * w ^ 2)‖ ≤ 2 * ‖w‖ * (1 + 2 * ‖w‖ ^ 2) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc 2 * |ε| * ‖w‖ * ‖1 + 2 * w ^ 2‖ ≤ 2 * 1 * ‖w‖ * (1 + 2 * ‖w‖ ^ 2) := by
          gcongr; exact (norm_add_le 1 (2 * w ^ 2)).trans (by simp [norm_pow])
      _ = 2 * ‖w‖ * (1 + 2 * ‖w‖ ^ 2) := by ring
  have h2 : ‖4 * w ^ 4 + w ^ 2‖ ≤ 4 * ‖w‖ ^ 4 + ‖w‖ ^ 2 :=
    (norm_add_le _ _).trans (by simp [norm_pow])
  have htri := norm_add_le (4 * w ^ 4 + w ^ 2) ((2 * (ε : ℂ) * w) * (1 + 2 * w ^ 2))
  have hw2 : ‖w‖ ^ 2 < 1 / 64 := by nlinarith [norm_nonneg w]
  have hw4 : ‖w‖ ^ 4 < 1 / 4096 := by nlinarith [sq_nonneg (‖w‖ ^ 2)]
  nlinarith [norm_nonneg w]

private lemma carlPerimFun_hasSum :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦
      ((Combinatorics.countingSeq (fun ν : CCarlitz ↦ polyominoPerimeter ν.1)
        (2 * n) : ℝ) : ℂ) * z ^ n) (carlPerimFun z) := by
  let ψ : ℚ →+* ℂ := algebraMap ℚ ℂ
  have hU_ball : Metric.ball (0 : ℂ) (1 / 4) ⊆ carlPerimU := by
    rw [carlPerimU, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl]
    exact ball_subset_rescaledDeltaDomain (by norm_num) (by linarith [Real.pi_pos]) (by norm_num)
  let s_half : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ iteratedDeriv n carlPerimFun 0 / (n.factorial : ℂ)
  have hs_half : RepOnBall s_half carlPerimFun (1 / 8) := by
    rw [show (1 / 8 : ℝ) = (1 / 4) / 2 by norm_num]
    exact repOnBall_taylor_of_differentiableOn (by norm_num : (0 : ℝ) < 1 / 4)
      (carlPerimFun_differentiableOn.mono hU_ball)
  have hs_exp : RepOnBall (PowerSeries.expand 2 (by norm_num) s_half)
      (fun w ↦ carlPerimFun (w ^ 2)) (1 / 8) := by
    rw [show (1 / 8 : ℝ) = min 1 (1 / 8) by norm_num]
    exact repOnBall_expand_two hs_half
  let qM_Q : ℚ⟦X⟧ := 4 * PowerSeries.X ^ 4 + PowerSeries.X ^ 2 + 1 -
    2 * PowerSeries.X * (1 + 2 * PowerSeries.X ^ 2)
  let qP_Q : ℚ⟦X⟧ := 4 * PowerSeries.X ^ 4 + PowerSeries.X ^ 2 + 1 +
    2 * PowerSeries.X * (1 + 2 * PowerSeries.X ^ 2)
  let qM_f : ℂ → ℂ := fun w ↦ 4 * w ^ 4 + w ^ 2 + 1 - 2 * w * (1 + 2 * w ^ 2)
  let qP_f : ℂ → ℂ := fun w ↦ 4 * w ^ 4 + w ^ 2 + 1 + 2 * w * (1 + 2 * w ^ 2)
  let fM : ℂ → ℂ := fun w ↦ (qM_f w) ^ (1 / 2 : ℂ)
  let fP : ℂ → ℂ := fun w ↦ (qP_f w) ^ (1 / 2 : ℂ)
  have hqM_re : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 8), 0 < (qM_f w).re := fun w hw ↦ by
    simpa [qM_f, sub_eq_add_neg] using ball_eighth_quad_re_pos (-1) (by norm_num) w hw
  have hqP_re : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 8), 0 < (qP_f w).re := fun w hw ↦ by
    simpa [qP_f] using ball_eighth_quad_re_pos 1 (by norm_num) w hw
  have hr16 : (0 : ℝ) < 1 / 16 := by norm_num
  have hr8 : (0 : ℝ) < 1 / 8 := by norm_num
  have hX8 := repOnBall_X hr8
  have hqM_rep : RepOnBall (PowerSeries.map ψ qM_Q) qM_f (1 / 8) := by
    dsimp [qM_Q, qM_f]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X]
    exact ((((repOnBall_ofNat 4 hr8).mul (hX8.pow 4)).add (hX8.pow 2)).add
      (repOnBall_one hr8)).sub (((repOnBall_ofNat 2 hr8).mul hX8).mul
        ((repOnBall_one hr8).add ((repOnBall_ofNat 2 hr8).mul (hX8.pow 2))))
  have hqP_rep : RepOnBall (PowerSeries.map ψ qP_Q) qP_f (1 / 8) := by
    dsimp [qP_Q, qP_f]
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X]
    exact ((((repOnBall_ofNat 4 hr8).mul (hX8.pow 4)).add (hX8.pow 2)).add
      (repOnBall_one hr8)).add (((repOnBall_ofNat 2 hr8).mul hX8).mul
        ((repOnBall_one hr8).add ((repOnBall_ofNat 2 hr8).mul (hX8.pow 2))))
  have hfM_diff : DifferentiableOn ℂ fM (Metric.ball (0 : ℂ) (1 / 8)) :=
    (by unfold qM_f; fun_prop : DifferentiableOn ℂ qM_f _).cpow_const
      fun w hw ↦ slitPlane_of_re_pos (hqM_re w hw)
  have hfP_diff : DifferentiableOn ℂ fP (Metric.ball (0 : ℂ) (1 / 8)) :=
    (by unfold qP_f; fun_prop : DifferentiableOn ℂ qP_f _).cpow_const
      fun w hw ↦ slitPlane_of_re_pos (hqP_re w hw)
  have hfM_rep : RepOnBall (PowerSeries.map ψ sec2RadMinus) fM (1 / 16) := by
    rw [sec2RadMinus_def, show (1 / 16 : ℝ) = (1 / 8) / 2 by norm_num]
    exact repOnBall_posSqrt_of_polynomial (by simp) hqM_rep hr8 hfM_diff
      (fun w _ ↦ cpow_half_sq_eq _) (by simp [fM, qM_f])
  have hfP_rep : RepOnBall (PowerSeries.map ψ sec2RadPlus) fP (1 / 16) := by
    rw [sec2RadPlus_def, show (1 / 16 : ℝ) = (1 / 8) / 2 by norm_num]
    exact repOnBall_posSqrt_of_polynomial (by simp) hqP_rep hr8 hfP_diff
      (fun w _ ↦ cpow_half_sq_eq _) (by simp [fP, qP_f])
  have hfProd_rep : RepOnBall (PowerSeries.map ψ sec2RadProd) (fun w ↦ fM w * fP w) (1 / 16) := by
    rw [sec2RadProd_eq_mul, map_mul]; exact hfM_rep.mul hfP_rep
  let rhs_Q : ℚ⟦X⟧ :=
    (1 - PowerSeries.X ^ 2) * (20 * PowerSeries.X ^ 6 - 45 * PowerSeries.X ^ 4 +
      42 * PowerSeries.X ^ 2 - 21) +
    (1 - PowerSeries.X) * (2 * PowerSeries.X ^ 3 - 9 * PowerSeries.X ^ 2 + 9) *
      (PowerSeries.X + 1) ^ 2 * sec2RadMinus -
    (1 + PowerSeries.X) * (2 * PowerSeries.X ^ 3 + 9 * PowerSeries.X ^ 2 - 9) *
      (PowerSeries.X - 1) ^ 2 * sec2RadPlus +
    3 * (PowerSeries.X ^ 2 - 1) ^ 2 * sec2RadProd
  let rhs_f : ℂ → ℂ := fun w ↦
    (1 - w ^ 2) * (20 * w ^ 6 - 45 * w ^ 4 + 42 * w ^ 2 - 21) +
    (1 - w) * (2 * w ^ 3 - 9 * w ^ 2 + 9) * (w + 1) ^ 2 * fM w -
    (1 + w) * (2 * w ^ 3 + 9 * w ^ 2 - 9) * (w - 1) ^ 2 * fP w +
    3 * (w ^ 2 - 1) ^ 2 * (fM w * fP w)
  have hX16 := repOnBall_X hr16
  have hrhs_rep : RepOnBall (PowerSeries.map ψ rhs_Q) rhs_f (1 / 16) := by
    dsimp [rhs_Q, rhs_f]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X]
    have h1 := ((repOnBall_one hr16).sub (hX16.pow 2)).mul
      (((((repOnBall_ofNat 20 hr16).mul (hX16.pow 6)).sub
        ((repOnBall_ofNat 45 hr16).mul (hX16.pow 4))).add
        ((repOnBall_ofNat 42 hr16).mul (hX16.pow 2))).sub (repOnBall_ofNat 21 hr16))
    have h2 := (((((repOnBall_one hr16).sub hX16).mul
      ((((repOnBall_ofNat 2 hr16).mul (hX16.pow 3)).sub
        ((repOnBall_ofNat 9 hr16).mul (hX16.pow 2))).add (repOnBall_ofNat 9 hr16))).mul
      ((hX16.add (repOnBall_one hr16)).pow 2))).mul hfM_rep
    have h3 := (((((repOnBall_one hr16).add hX16).mul
      ((((repOnBall_ofNat 2 hr16).mul (hX16.pow 3)).add
        ((repOnBall_ofNat 9 hr16).mul (hX16.pow 2))).sub (repOnBall_ofNat 9 hr16))).mul
      ((hX16.sub (repOnBall_one hr16)).pow 2))).mul hfP_rep
    have h4 := ((repOnBall_ofNat 3 hr16).mul
      (((hX16.pow 2).sub (repOnBall_one hr16)).pow 2)).mul hfProd_rep
    exact ((h1.add h2).sub h3).add h4
  let den_Q : ℚ⟦X⟧ :=
    4 * (8 * PowerSeries.X ^ 6 - 27 * PowerSeries.X ^ 4 + 36 * PowerSeries.X ^ 2 - 18)
  have hden_rep : RepOnBall (PowerSeries.map ψ den_Q) (fun w ↦ 4 * carlPerimD2 (w ^ 2))
      (1 / 16) := by
    dsimp [den_Q, carlPerimD2]
    simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, PowerSeries.map_X]
    exact ((repOnBall_ofNat 4 hr16).mul (((((repOnBall_ofNat 8 hr16).mul (hX16.pow 6)).sub
      ((repOnBall_ofNat 27 hr16).mul (hX16.pow 4))).add
      ((repOnBall_ofNat 36 hr16).mul (hX16.pow 2))).sub (repOnBall_ofNat 18 hr16))).congr
      fun _ _ ↦ by ring
  have hlhs_rep : RepOnBall (PowerSeries.map ψ den_Q * PowerSeries.expand 2 (by norm_num) s_half)
      (fun w ↦ 4 * carlPerimD2 (w ^ 2) * carlPerimFun (w ^ 2)) (1 / 16) :=
    hden_rep.mul (hs_exp.mono hr16 (by norm_num))
  have hsq_in_U : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 16), w ^ 2 ∈ carlPerimU := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    refine hU_ball ?_; rw [Metric.mem_ball, dist_zero_right, norm_pow]; nlinarith [norm_nonneg w]
  have hsq_diff : DifferentiableOn ℂ (fun w ↦ 4 * carlPerimD2 (w ^ 2) * carlPerimFun (w ^ 2))
      (Metric.ball (0 : ℂ) (1 / 16)) :=
    (by unfold carlPerimD2; fun_prop : DifferentiableOn ℂ _ _).mul
      (carlPerimFun_differentiableOn.comp (by fun_prop) hsq_in_U)
  have hrhs_diff : DifferentiableOn ℂ rhs_f (Metric.ball (0 : ℂ) (1 / 16)) := by
    have hsub : Metric.ball (0 : ℂ) (1 / 16) ⊆ Metric.ball (0 : ℂ) (1 / 8) :=
      Metric.ball_subset_ball (by norm_num)
    exact ((((by fun_prop : DifferentiableOn ℂ _ _).add
      ((by fun_prop : DifferentiableOn ℂ _ _).mul (hfM_diff.mono hsub))).sub
      ((by fun_prop : DifferentiableOn ℂ _ _).mul (hfP_diff.mono hsub))).add
      ((by fun_prop : DifferentiableOn ℂ _ _).mul
        ((hfM_diff.mono hsub).mul (hfP_diff.mono hsub))))
  have heq_on : Set.EqOn (fun w ↦ 4 * carlPerimD2 (w ^ 2) * carlPerimFun (w ^ 2)) rhs_f
      (Metric.ball (0 : ℂ) (1 / 16)) := by
    refine eqOn_ball_of_eqOn_real hr16 hsq_diff hrhs_diff fun x hx ↦ ?_
    have hxU : ((x : ℂ) ^ 2) ∈ carlPerimU := hsq_in_U (x : ℂ) (by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hx)
    have hD_ne : 4 * carlPerimD2 ((x : ℂ) ^ 2) ≠ 0 := fun h0 ↦ by
      have hre := carlPerimD2_re_neg hxU
      rw [show carlPerimD2 ((x : ℂ) ^ 2) = 0 by simpa using h0] at hre; simp at hre
    rw [carlPerimFun, mul_div_cancel₀ _ hD_ne]
    have hx2 : x ^ 2 < 1 / 64 := by nlinarith [abs_lt.mp hx]
    have h14x : 0 ≤ 1 - 4 * x ^ 2 := by linarith
    have hP2x : 0 ≤ 1 + 2 * x ^ 2 + x ^ 4 - 4 * x ^ 6 := by nlinarith [sq_nonneg (x ^ 2)]
    have hqMx : 0 < 4 * x ^ 4 + x ^ 2 + 1 - 2 * x * (1 + 2 * x ^ 2) := by
      nlinarith [abs_lt.mp hx, sq_nonneg (x ^ 2)]
    have hqPx : 0 < 4 * x ^ 4 + x ^ 2 + 1 + 2 * x * (1 + 2 * x ^ 2) := by
      nlinarith [abs_lt.mp hx, sq_nonneg (x ^ 2)]
    let rm := Real.sqrt (4 * x ^ 4 + x ^ 2 + 1 - 2 * x * (1 + 2 * x ^ 2))
    let rp := Real.sqrt (4 * x ^ 4 + x ^ 2 + 1 + 2 * x * (1 + 2 * x ^ 2))
    have hrm_sq : rm ^ 2 = 4 * x ^ 4 + x ^ 2 + 1 - 2 * x * (1 + 2 * x ^ 2) :=
      Real.sq_sqrt hqMx.le
    have hrp_sq : rp ^ 2 = 4 * x ^ 4 + x ^ 2 + 1 + 2 * x * (1 + 2 * x ^ 2) :=
      Real.sq_sqrt hqPx.le
    have hprod_real : Real.sqrt (1 - 4 * x ^ 2) *
        Real.sqrt (1 + 2 * x ^ 2 + x ^ 4 - 4 * x ^ 6) = rm * rp := by
      rw [← Real.sqrt_mul h14x, ← Real.sqrt_mul hqMx.le]; congr 1; ring
    have hfM_eq : fM (x : ℂ) = (rm : ℂ) := by
      dsimp [fM, qM_f, rm]; rw [ofReal_sqrt_eq_cpow_half hqMx.le]; push_cast; rfl
    have hfP_eq : fP (x : ℂ) = (rp : ℂ) := by
      dsimp [fP, qP_f, rp]; rw [ofReal_sqrt_eq_cpow_half hqPx.le]; push_cast; rfl
    have hR1_eq : carlPerimR1 ((x : ℂ) ^ 2) = (Real.sqrt (1 - 4 * x ^ 2) : ℂ) := by
      dsimp [carlPerimR1]; rw [ofReal_sqrt_eq_cpow_half h14x]; push_cast; rfl
    have hR2_eq : carlPerimR2 ((x : ℂ) ^ 2) =
        (Real.sqrt (1 + 2 * x ^ 2 + x ^ 4 - 4 * x ^ 6) : ℂ) := by
      dsimp [carlPerimR2, carlPerimP2]; rw [ofReal_sqrt_eq_cpow_half hP2x]; push_cast
      rw [show (1 : ℂ) + 2 * (x : ℂ) ^ 2 + ((x : ℂ) ^ 2) ^ 2 - 4 * ((x : ℂ) ^ 2) ^ 3 =
        1 + 2 * (x : ℂ) ^ 2 + (x : ℂ) ^ 4 - 4 * (x : ℂ) ^ 6 by ring]
    have hA1_eq : carlPerimA1 ((x : ℂ) ^ 2) = ((rm + rp : ℝ) : ℂ) := by
      dsimp [carlPerimA1]
      rw [hR1_eq, hR2_eq, ← Complex.ofReal_mul, hprod_real]
      have harg_real : 2 * (1 + x ^ 2 + 4 * (x ^ 2) ^ 2 + rm * rp) = (rm + rp) ^ 2 := by
        linear_combination -hrm_sq - hrp_sq
      have harg_eq : 2 * (1 + (x : ℂ) ^ 2 + 4 * ((x : ℂ) ^ 2) ^ 2 + ((rm * rp : ℝ) : ℂ)) =
          (((rm + rp) ^ 2 : ℝ) : ℂ) := by exact_mod_cast harg_real
      rw [harg_eq, ← ofReal_sqrt_eq_cpow_half (sq_nonneg _),
        Real.sqrt_sq (add_pos (Real.sqrt_pos.mpr hqMx) (Real.sqrt_pos.mpr hqPx)).le]
    have hA_ne : ((rm : ℂ) + (rp : ℂ)) ≠ 0 := by
      simpa using Complex.ofReal_ne_zero.mpr
        (add_pos (Real.sqrt_pos.mpr hqMx) (Real.sqrt_pos.mpr hqPx)).ne'
    have hdiff_C : ((rp : ℂ) - (rm : ℂ)) * ((rm : ℂ) + (rp : ℂ)) =
        4 * (x : ℂ) * (1 + 2 * (x : ℂ) ^ 2) := by
      exact_mod_cast (by linear_combination hrp_sq - hrm_sq :
        (rp - rm) * (rm + rp) = 4 * x * (1 + 2 * x ^ 2))
    dsimp [carlPerimNum, rhs_f]
    rw [hfM_eq, hfP_eq, hR1_eq, hR2_eq, hA1_eq,
      show (Real.sqrt (1 - 4 * x ^ 2) : ℂ) *
        (Real.sqrt (1 + 2 * x ^ 2 + x ^ 4 - 4 * x ^ 6) : ℂ) = (rm : ℂ) * (rp : ℂ) from by
        exact_mod_cast hprod_real]
    push_cast; field_simp [hA_ne]
    linear_combination (x : ℂ) * (1 - (x : ℂ) ^ 2) * (9 - 7 * (x : ℂ) ^ 2) * hdiff_C
  have hps_eq : PowerSeries.map ψ den_Q * PowerSeries.expand 2 (by norm_num) s_half =
      PowerSeries.map ψ rhs_Q :=
    repOnBall_eq (hlhs_rep.congr fun w hw ↦
      heq_on (by simpa [Metric.mem_ball, dist_zero_right] using hw)) hrhs_rep
  have hrez := congrArg (PowerSeries.map ψ) rez1_carl_perim_ogf_cleared
  rw [map_mul, ← expand_two_diagEval_zero_zero_F_series, PowerSeries.map_expand] at hrez
  have hden_ne : PowerSeries.map ψ den_Q ≠ 0 := fun h0 ↦ by
    have hc := congrArg PowerSeries.constantCoeff h0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, map_zero] at hc
    have hc0 : PowerSeries.constantCoeff den_Q = -72 := by
      dsimp only [den_Q]; simp [map_ofNat]; norm_num
    rw [hc0, map_neg, map_ofNat] at hc; norm_num at hc
  have hs_eq : s_half = PowerSeries.map ψ (diagEval 0 0 F_series) :=
    PowerSeries.expand_injective 2 (by norm_num) (mul_left_cancel₀ hden_ne (hps_eq.trans hrez.symm))
  refine (eventually_hasSum_map_rat_of_repOnBall (hs_eq ▸ hs_half)).mono fun z hz ↦
    hz.congr_fun fun n ↦ ?_
  have h1 := congrArg (PowerSeries.coeff (2 * n)) expand_two_diagEval_zero_zero_F_series
  rw [PowerSeries.coeff_expand_mul, Combinatorics.coeff_ogf] at h1
  rw [h1, Rat.cast_natCast]

private lemma sqrt_three_mul_sqrt_two_div_two :
    Real.sqrt 3 * (Real.sqrt 2 / 2) = Real.sqrt (3 / 2) := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num)]
  norm_num

private lemma carlPerimFun_expansion :
    (fun z : ℂ ↦ carlPerimFun z - ((3 * (4 - Real.sqrt 3) / 52 : ℝ) : ℂ) -
        ((-9 * Real.sqrt 2 * (14 + 3 * Real.sqrt 3) / 1352 : ℝ) : ℂ) *
          (1 - z / ((1 / 4 : ℝ) : ℂ)) ^ (-((-(1 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝[carlPerimU] ((1 / 4 : ℝ) : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / ((1 / 4 : ℝ) : ℂ)‖ ^ (-(-(1 / 2 : ℝ)))) := by
  let a₀ : ℝ := 3 * (4 - Real.sqrt 3) / 52
  let c : ℝ := -9 * Real.sqrt 2 * (14 + 3 * Real.sqrt 3) / 1352
  let ρ : ℝ := 1 / 4
  let U : Set ℂ := rescaledDeltaDomain (ρ : ℂ) (Real.pi / 4) (33 / 32)
  have hU_eq : carlPerimU = U := by dsimp only [carlPerimU, U, ρ]; norm_num
  let L := 𝓝[U] (ρ : ℂ)
  let s : ℂ → ℂ := fun z ↦ (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)
  let r : ℂ → ℝ := fun z ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)
  rw [hU_eq, show (-((-(1 / 2 : ℝ) : ℝ) : ℂ)) = (1 / 2 : ℂ) by push_cast; norm_num,
    show (-(-(1 / 2 : ℝ))) = (1 / 2 : ℝ) by norm_num]
  change (fun z : ℂ ↦ carlPerimFun z - (a₀ : ℂ) - (c : ℂ) * s z) =o[L] r
  have hρ : (0 : ℝ) < ρ := by norm_num
  have hs_eq : ∀ z : ℂ, s z = carlPerimR1 z := fun z ↦ by
    dsimp [s, carlPerimR1, ρ]; congr 1; push_cast; ring
  have hR1_exp : (fun z ↦ carlPerimR1 z - 0 - 1 * s z) =o[L] r := by simp [hs_eq]
  have hP2_diff : DifferentiableAt ℂ carlPerimP2 (ρ : ℂ) := by unfold carlPerimP2; fun_prop
  have hP2_val : carlPerimP2 (ρ : ℂ) = ((3 / 2 : ℝ) : ℂ) := by dsimp [carlPerimP2, ρ]; norm_num
  have hR2_diff : DifferentiableAt ℂ carlPerimR2 (ρ : ℂ) :=
    hP2_diff.cpow_const (by rw [hP2_val]; exact slitPlane_of_re_pos (by norm_num))
  have hR2_exp : (fun z ↦ carlPerimR2 z - (Real.sqrt (3 / 2) : ℂ) - 0 * s z) =o[L] r := by
    have hv : carlPerimR2 (ρ : ℂ) = (Real.sqrt (3 / 2) : ℂ) := by
      dsimp [carlPerimR2]; rw [hP2_val, ofReal_sqrt_eq_cpow_half (by norm_num)]
    have hdiff := differentiableAt_sub_isLittleO_half (ang := Real.pi / 4) (R := 33 / 32)
      hρ hR2_diff
    rw [hv] at hdiff
    exact hdiff.congr_left fun z ↦ by dsimp only [s]; ring
  have hProd_exp : (fun z ↦ carlPerimR1 z * carlPerimR2 z - 0 - (Real.sqrt (3 / 2) : ℂ) * s z)
      =o[L] r :=
    (halfExp_mul hρ hR1_exp hR2_exp).congr_left fun z ↦ by dsimp only [s]; ring
  have hB_exp : (fun z ↦ (1 + z + 4 * z ^ 2) - ((3 / 2 : ℝ) : ℂ) - 0 * s z) =o[L] r := by
    have hBv : 1 + (ρ : ℂ) + 4 * (ρ : ℂ) ^ 2 = ((3 / 2 : ℝ) : ℂ) := by dsimp [ρ]; norm_num
    have hdiff := differentiableAt_sub_isLittleO_half (ang := Real.pi / 4) (R := 33 / 32) hρ
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ 1 + z + 4 * z ^ 2) (ρ : ℂ))
    rw [hBv] at hdiff
    exact hdiff.congr_left fun z ↦ by dsimp only [s]; ring
  have hW_exp : (fun z ↦ 2 * (1 + z + 4 * z ^ 2 + carlPerimR1 z * carlPerimR2 z) - 3 -
      (2 * Real.sqrt (3 / 2) : ℂ) * s z) =o[L] r :=
    (halfExp_const_mul (2 : ℂ) (halfExp_add hB_exp hProd_exp)).congr_left fun z ↦ by
      push_cast; ring
  have hA1_exp : (fun z ↦ carlPerimA1 z - (Real.sqrt 3 : ℂ) -
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * s z) =o[L] r := by
    let bA : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
    have hW_cont : ContinuousAt
        (fun z ↦ 2 * (1 + z + 4 * z ^ 2 + carlPerimR1 z * carlPerimR2 z)) (ρ : ℂ) := by
      have hcR1 : ContinuousAt carlPerimR1 (ρ : ℂ) :=
        (Complex.continuousAt_cpow_const_of_re_pos (by dsimp [ρ]; left; norm_num)
          (by norm_num)).comp (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      have hB_cont : ContinuousAt (fun z : ℂ ↦ 1 + z + 4 * z ^ 2) (ρ : ℂ) := by fun_prop
      exact continuousAt_const.mul (hB_cont.add (hcR1.mul hR2_diff.continuousAt))
    have hW_val : 2 * (1 + (ρ : ℂ) + 4 * (ρ : ℂ) ^ 2 + carlPerimR1 (ρ : ℂ) * carlPerimR2 (ρ : ℂ)) =
        (3 : ℂ) := by
      rw [show carlPerimR1 (ρ : ℂ) = 0 by dsimp [carlPerimR1, ρ]; norm_num, zero_mul, add_zero]
      dsimp [ρ]; norm_num
    have hA_cont : ContinuousAt carlPerimA1 (ρ : ℂ) :=
      (continuousAt_cpow_const (by rw [hW_val]; exact slitPlane_of_re_pos (by norm_num))).comp
        hW_cont
    have hA_val : carlPerimA1 (ρ : ℂ) = (Real.sqrt 3 : ℂ) := by
      dsimp [carlPerimA1]
      rw [hW_val, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
        ← ofReal_sqrt_eq_cpow_half (by norm_num)]
    have hden_tend : Tendsto (fun z ↦ carlPerimA1 z + (Real.sqrt 3 : ℂ) + bA * s z)
        L (𝓝 (2 * (Real.sqrt 3 : ℂ))) := by
      have h1 : Tendsto carlPerimA1 L (𝓝 (Real.sqrt 3 : ℂ)) :=
        hA_val ▸ hA_cont.mono_left nhdsWithin_le_nhds
      have h2 := (h1.add (tendsto_const_nhds (x := (Real.sqrt 3 : ℂ)))).add
        ((tendsto_cpow_half_zero (ang := Real.pi / 4) (R := 33 / 32) hρ).const_mul bA)
      rw [mul_zero, add_zero, ← two_mul] at h2
      exact h2
    have h2s3 : (2 * (Real.sqrt 3 : ℂ)) ≠ 0 := by
      simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    have hsq_id : ∀ z, carlPerimA1 z ^ 2 - ((Real.sqrt 3 : ℂ) + bA * s z) ^ 2 =
        (2 * (1 + z + 4 * z ^ 2 + carlPerimR1 z * carlPerimR2 z) - 3 -
          (2 * Real.sqrt (3 / 2) : ℂ) * s z) - bA ^ 2 * (1 - z / (ρ : ℂ)) := fun z ↦ by
      rw [carlPerimA1, cpow_half_sq_eq]
      have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hmul : 2 * (Real.sqrt 3 : ℂ) * bA = (2 * Real.sqrt (3 / 2) : ℂ) := by
        dsimp [bA]
        rw [mul_assoc, ← Complex.ofReal_mul, sqrt_three_mul_sqrt_two_div_two]
      have hssq : s z ^ 2 = 1 - z / (ρ : ℂ) := cpow_half_sq_eq _
      linear_combination -h3 - s z * hmul - bA ^ 2 * hssq
    have hdiv := ((hW_exp.sub ((one_sub_div_isLittleO_rpow_half (ang := Real.pi / 4) (R := 33 / 32)
      hρ).const_mul_left (bA ^ 2))).mul_isBigO ((hden_tend.inv₀ h2s3).isBigO_one ℝ)).congr'
        EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)
    refine hdiv.congr' ?_ EventuallyEq.rfl
    filter_upwards [hden_tend.eventually_ne h2s3] with z hz
    rw [← hsq_id z, sq_sub_sq]; field_simp [hz]; dsimp only [bA]; ring
  have hpoly1_exp : (fun z : ℂ ↦ (1 - z) * (20 * z ^ 3 - 45 * z ^ 2 + 42 * z - 21) -
      (-39 / 4 : ℂ) - 0 * s z) =o[L] r := by
    have hval : (1 - (ρ : ℂ)) * (20 * (ρ : ℂ) ^ 3 - 45 * (ρ : ℂ) ^ 2 + 42 * (ρ : ℂ) - 21) =
        (-39 / 4 : ℂ) := by dsimp [ρ]; norm_num
    have hdiff := differentiableAt_sub_isLittleO_half (ang := Real.pi / 4) (R := 33 / 32) hρ
      (by fun_prop : DifferentiableAt ℂ
        (fun z : ℂ ↦ (1 - z) * (20 * z ^ 3 - 45 * z ^ 2 + 42 * z - 21)) (ρ : ℂ))
    rw [hval] at hdiff
    exact hdiff.congr_left fun z ↦ by dsimp only [s]; ring
  have hpoly2_exp : (fun z : ℂ ↦ (1 - z) * (2 * z ^ 2 - 9 * z + 9) - (165 / 32 : ℂ) - 0 * s z)
      =o[L] r := by
    have hval : (1 - (ρ : ℂ)) * (2 * (ρ : ℂ) ^ 2 - 9 * (ρ : ℂ) + 9) = (165 / 32 : ℂ) := by
      dsimp [ρ]; norm_num
    have hdiff := differentiableAt_sub_isLittleO_half (ang := Real.pi / 4) (R := 33 / 32) hρ
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ (1 - z) * (2 * z ^ 2 - 9 * z + 9)) (ρ : ℂ))
    rw [hval] at hdiff
    exact hdiff.congr_left fun z ↦ by dsimp only [s]; ring
  have hpoly3_exp : (fun z : ℂ ↦ (1 - z) * (4 * z * (9 - 7 * z) * (1 + 2 * z)) -
      (261 / 32 : ℂ) - 0 * s z) =o[L] r := by
    have hval : (1 - (ρ : ℂ)) * (4 * (ρ : ℂ) * (9 - 7 * (ρ : ℂ)) * (1 + 2 * (ρ : ℂ))) =
        (261 / 32 : ℂ) := by dsimp [ρ]; norm_num
    have hdiff := differentiableAt_sub_isLittleO_half (ang := Real.pi / 4) (R := 33 / 32) hρ
      (by fun_prop : DifferentiableAt ℂ
        (fun z : ℂ ↦ (1 - z) * (4 * z * (9 - 7 * z) * (1 + 2 * z))) (ρ : ℂ))
    rw [hval] at hdiff
    exact hdiff.congr_left fun z ↦ by dsimp only [s]; ring
  have hpoly4_exp : (fun z : ℂ ↦ 3 * (z - 1) ^ 2 - (27 / 16 : ℂ) - 0 * s z) =o[L] r := by
    have hval : 3 * ((ρ : ℂ) - 1) ^ 2 = (27 / 16 : ℂ) := by dsimp [ρ]; norm_num
    have hdiff := differentiableAt_sub_isLittleO_half (ang := Real.pi / 4) (R := 33 / 32) hρ
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ 3 * (z - 1) ^ 2) (ρ : ℂ))
    rw [hval] at hdiff
    exact hdiff.congr_left fun z ↦ by dsimp only [s]; ring
  have hA1inv_exp := halfExp_inv hρ
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne') hA1_exp
  have hNum_exp :
      (fun z : ℂ ↦ carlPerimNum z -
          ((165 / 32 : ℂ) * (Real.sqrt 3 : ℂ) - (261 / 32 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ +
            (-39 / 4 : ℂ)) -
          ((165 / 32 : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) -
            (261 / 32 : ℂ) * (-((Real.sqrt 2 / 2 : ℝ) : ℂ) / (Real.sqrt 3 : ℂ) ^ 2) +
            (27 / 16 : ℂ) * (Real.sqrt (3 / 2) : ℂ)) * s z)
        =o[L] r :=
    ((hpoly1_exp.add ((halfExp_mul hρ hpoly2_exp hA1_exp).sub
      (halfExp_mul hρ hpoly3_exp hA1inv_exp))).add
      (halfExp_mul hρ hpoly4_exp hProd_exp)).congr_left fun z ↦ by
        dsimp [carlPerimNum, div_eq_mul_inv]; ring
  have hDen_exp : (fun z : ℂ ↦ 4 * carlPerimD2 z - (-169 / 4 : ℂ) - 0 * s z) =o[L] r := by
    have hval : 4 * carlPerimD2 (ρ : ℂ) = (-169 / 4 : ℂ) := by dsimp [carlPerimD2, ρ]; norm_num
    have hd : DifferentiableAt ℂ (fun z : ℂ ↦ 4 * carlPerimD2 z) (ρ : ℂ) := by
      unfold carlPerimD2; fun_prop
    have hdiff := differentiableAt_sub_isLittleO_half (ang := Real.pi / 4) (R := 33 / 32) hρ hd
    rw [hval] at hdiff
    exact hdiff.congr_left fun z ↦ by dsimp only [s]; ring
  dsimp only [L, s, r] at hNum_exp hDen_exp
  have hFull := halfExp_div hρ (by norm_num : (-169 / 4 : ℂ) ≠ 0) hNum_exp hDen_exp
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha₀_eq : (((165 / 32 : ℂ) * (Real.sqrt 3 : ℂ) - (261 / 32 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ +
      (-39 / 4 : ℂ)) / (-169 / 4 : ℂ)) = (a₀ : ℂ) := by
    have hne : (Real.sqrt 3 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    dsimp [a₀]; push_cast; field_simp [hne]; ring_nf; rw [hs3]; ring
  have hc_eq : ((((165 / 32 : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) -
      (261 / 32 : ℂ) * (-((Real.sqrt 2 / 2 : ℝ) : ℂ) / (Real.sqrt 3 : ℂ) ^ 2) +
      (27 / 16 : ℂ) * (Real.sqrt (3 / 2) : ℂ)) * (-169 / 4 : ℂ)) / (-169 / 4 : ℂ) ^ 2) =
      (c : ℂ) := by
    have hs32 : (Real.sqrt (3 / 2) : ℂ) = (Real.sqrt 3 : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, sqrt_three_mul_sqrt_two_div_two]
    rw [hs3, hs32]; dsimp [c]; push_cast; ring
  dsimp only [L, s, r]
  refine hFull.congr_left fun z ↦ ?_
  dsimp [carlPerimFun]; rw [← ha₀_eq, ← hc_eq]; ring

/-- **Corollary 2.4(1)** (`main.tex` line 373): as $n \to \infty$, the number of column-convex
Carlitz polyominoes of perimeter $2n$ is asymptotic to
$\frac{9\sqrt{2}(14 + 3\sqrt{3})}{2704\sqrt{\pi n^3}} 4^n$. -/
theorem cor2_4_carl_perim_isEquivalent :
    (fun n : ℕ ↦
        (Combinatorics.countingSeq (fun ν : CCarlitz ↦ polyominoPerimeter ν.1) (2 * n) : ℝ))
      ~[atTop]
      (fun n : ℕ ↦ 9 * Real.sqrt 2 * (14 + 3 * Real.sqrt 3) /
        (2704 * Real.sqrt (Real.pi * (n : ℝ) ^ 3)) * (4 : ℝ) ^ n) := by
  let a₀ : ℝ := 3 * (4 - Real.sqrt 3) / 52
  let c : ℝ := -9 * Real.sqrt 2 * (14 + 3 * Real.sqrt 3) / 1352
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    have h1 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hα : ∀ k : ℕ, -(1 / 2 : ℝ) ≠ -(k : ℝ) := fun k hk ↦ by
    have h1 : (2 : ℝ) * k = 1 := by linarith
    have h2 : (2 : ℕ) * k = 1 := by exact_mod_cast h1
    omega
  have heq := @isEquivalent_coeff_of_deltaDomain_real (Real.pi / 4) (33 / 32)
    (by positivity) (by linarith [Real.pi_pos]) (by norm_num) c (1 / 4) (-(1 / 2 : ℝ)) a₀
    hc_ne (by norm_num : (0 : ℝ) < 1 / 4) hα
    (fun n ↦ (Combinatorics.countingSeq (fun ν : CCarlitz ↦ polyominoPerimeter ν.1)
      (2 * n) : ℝ))
    carlPerimFun carlPerimFun_hasSum
    (by
      rw [show rescaledDeltaDomain ((1 / 4 : ℝ) : ℂ) (Real.pi / 4) (33 / 32) = carlPerimU by
        rw [carlPerimU]; push_cast; rfl]
      exact carlPerimFun_differentiableOn)
    (by
      dsimp only [a₀, c]
      rw [show rescaledDeltaDomain ((1 / 4 : ℝ) : ℂ) (Real.pi / 4) (33 / 32) = carlPerimU by
        rw [carlPerimU]; push_cast; rfl]
      exact carlPerimFun_expansion)
  have hGamma : Real.Gamma (-(1 / 2 : ℝ)) = -2 * Real.sqrt Real.pi := by
    have hadd := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at hadd; linarith
  refine heq.congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow4 : ((1 / 4 : ℝ) ^ n)⁻¹ = (4 : ℝ) ^ n := by rw [← inv_pow, one_div, inv_inv]
  have hsqrt_n3 : Real.sqrt (Real.pi * (n : ℝ) ^ 3) =
      Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow ((n : ℝ) ^ 3),
      ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hrpow_n : (n : ℝ) ^ (-(1 / 2 : ℝ) - 1) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hn_pos.le]
  rw [hGamma, hpow4, hrpow_n, hsqrt_n3]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hn32_ne : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  dsimp [c]; field_simp [hpi_ne, hn32_ne]; ring

end Papers.arxiv_2102_00445

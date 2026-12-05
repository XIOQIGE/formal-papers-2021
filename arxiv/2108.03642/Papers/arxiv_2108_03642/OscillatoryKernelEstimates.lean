module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Toader, Jerome Boulanger, Yury
   Korolev, Martin O. Lenz, James Manton, Carola-Bibiane Schonlieb, Leila Muresan, "Image
   reconstruction in light-sheet microscopy: spatially varying deconvolution and mixed noise",
   arXiv:2108.03642 (v1), https://arxiv.org/abs/2108.03642. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03642.Section3Nonvacuity

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Oscillatory Kernel Estimates and Profile Formulas on the Cube Domain

This module develops the 1D bump, piecewise-linear hat kernel, high-frequency oscillatory integral,
Fubini adjoint pairing, and total-variation bounds on `Ω = rectDomain (1 / 2) (1 / 2) (1 / 2)` used
in `VariationalCounterexamples` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_03642.thm8LBump`, `Papers.arxiv_2108_03642.thm8EtaSmallBump`,
  `Papers.arxiv_2108_03642.hatKernel`, `Papers.arxiv_2108_03642.thm8L`,
  `Papers.arxiv_2108_03642.thm8H`, `Papers.arxiv_2108_03642.thm8K`,
  `Papers.arxiv_2108_03642.thm8Omega`: smooth/continuous nonnegative compactly supported symmetric
  kernels and high-frequency schedules on `Ω`.
* `Papers.arxiv_2108_03642.abs_conv_hat_sin_le`,
  `Papers.arxiv_2108_03642.bump_deriv_bounds`,
  `Papers.arxiv_2108_03642.inner_sin_exact`,
  `Papers.arxiv_2108_03642.integral_sin_sq_window`,
  `Papers.arxiv_2108_03642.lightSheetCLM_thm8_x_profile`,
  `Papers.arxiv_2108_03642.integral_thm8L_mul`,
  `Papers.arxiv_2108_03642.tvExtended_sin_profile_le`: stationary/non-stationary phase and
  total-variation estimates.

## Source correspondence

* `arXiv:2108.03642v1`, Section 3.2 (``): oscillatory forward/adjoint kernel
  estimates supporting the Theorem 8 counterexample
  (`exists_apriori_bigO_not_bregman_bigO_on_rectDomain`).

## Formalization Notes

None (supporting analysis for the Theorem 8 counterexample in `VariationalCounterexamples`).
-/

public section

namespace Papers.arxiv_2108_03642

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

/-- Smooth 1D bump function equal to `1` on `[-1 / 8, 1 / 8]` and supported on `(-3 / 16, 3 / 16)`,
used for the `x`-factor of the excitation PSF `thm8L`. -/
noncomputable def thm8LBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 3 / 16, by norm_num, by norm_num⟩

theorem thm8LBump_rIn : thm8LBump.rIn = 1 / 8 := by rfl

theorem thm8LBump_rOut : thm8LBump.rOut = 3 / 16 := by rfl

theorem thm8LBump_zero_of_le {t : ℝ} (ht : 3 / 16 ≤ |t|) :
    (thm8LBump : ℝ → ℝ) t = 0 :=
  thm8LBump.zero_of_le_dist (by simpa [dist_zero_right, thm8LBump_rOut] using ht)

/-- Smooth 1D bump function equal to `1` on `[-1 / 32, 1 / 32]` and supported on
`(-1 / 16, 1 / 16)`, used for high-frequency test pairings. -/
noncomputable def thm8EtaSmallBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩

theorem thm8EtaSmallBump_rIn : thm8EtaSmallBump.rIn = 1 / 32 := by rfl

theorem thm8EtaSmallBump_rOut : thm8EtaSmallBump.rOut = 1 / 16 := by rfl

theorem thm8EtaSmallBump_one_of_le {t : ℝ} (ht : |t| ≤ 1 / 32) :
    (thm8EtaSmallBump : ℝ → ℝ) t = 1 :=
  thm8EtaSmallBump.one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall, dist_zero_right, thm8EtaSmallBump_rIn] using ht)

theorem thm8EtaSmallBump_zero_of_le {t : ℝ} (ht : 1 / 16 ≤ |t|) :
    (thm8EtaSmallBump : ℝ → ℝ) t = 0 :=
  thm8EtaSmallBump.zero_of_le_dist (by
    simpa [dist_zero_right, thm8EtaSmallBump_rOut] using ht)

/-- Smooth 1D bump function equal to `1` on `[-1 / 2, 1 / 2]` and supported on `(-1, 1)`, used
for the `(y, z)` factors of `thm8L` and `thm8H`. -/
noncomputable def thm8EtaBigBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem thm8EtaBigBump_one {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (thm8EtaBigBump : ℝ → ℝ) x = 1 :=
  thm8EtaBigBump.one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall, dist_zero_right,
      show thm8EtaBigBump.rIn = 1 / 2 from rfl] using hx)

/-- Symmetric piecewise-linear hat kernel `t ↦ max 0 (1 - 32 |t|)` supported on
`(-1 / 32, 1 / 32)`. -/
noncomputable def hatKernel (t : ℝ) : ℝ := max 0 (1 - 32 * |t|)

theorem hatKernel_nonneg (t : ℝ) : 0 ≤ hatKernel t := le_max_left 0 _

theorem hatKernel_le_one (t : ℝ) : hatKernel t ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg t])

theorem hatKernel_neg (t : ℝ) : hatKernel (-t) = hatKernel t := by
  simp [hatKernel, abs_neg]

theorem hatKernel_zero : hatKernel 0 = 1 := by simp [hatKernel]

theorem hatKernel_zero_of_le {t : ℝ} (ht : 1 / 32 ≤ |t|) : hatKernel t = 0 := by
  dsimp [hatKernel]; exact max_eq_left (by linarith)

theorem hatKernel_eq_left {t : ℝ} (h1 : -1 / 32 ≤ t) (h2 : t ≤ 0) :
    hatKernel t = 1 + 32 * t := by
  dsimp [hatKernel]; rw [abs_of_nonpos h2]; exact (max_eq_right (by linarith)).trans (by ring)

theorem hatKernel_eq_right {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 1 / 32) :
    hatKernel t = 1 - 32 * t := by
  dsimp [hatKernel]; rw [abs_of_nonneg h1]; exact max_eq_right (by linarith)

theorem continuous_hatKernel : Continuous hatKernel :=
  continuous_const.max (continuous_const.sub (continuous_const.mul continuous_abs))

/-- Smooth nonnegative compactly supported excitation PSF `q ↦ thm8LBump(q₀) η(q₁) η(q₂)`. -/
noncomputable def thm8L (q : Space3) : ℝ :=
  (thm8LBump : ℝ → ℝ) (q 0) * (thm8EtaBigBump : ℝ → ℝ) (q 1) *
    (thm8EtaBigBump : ℝ → ℝ) (q 2)

/-- Continuous nonnegative compactly supported detection PSF `q ↦ hatKernel(q₀) η(q₁) η(q₂)`. -/
noncomputable def thm8H (q : Space3) : ℝ :=
  hatKernel (q 0) * (thm8EtaBigBump : ℝ → ℝ) (q 1) * (thm8EtaBigBump : ℝ → ℝ) (q 2)

private lemma hasCompactSupport_cube_tensor {f : ℝ → ℝ} (hf_zero : ∀ x, 1 ≤ |x| → f x = 0) :
    HasCompactSupport fun q : Space3 ↦
      f (q 0) * (thm8EtaBigBump : ℝ → ℝ) (q 1) * (thm8EtaBigBump : ℝ → ℝ) (q 2) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 4)
    fun q hq ↦ ?_
  rcases mul_ne_zero_iff.mp (Function.mem_support.mp hq) with ⟨hq01, hq2⟩
  rcases mul_ne_zero_iff.mp hq01 with ⟨hq0, hq1⟩
  have h0 : |q 0| ≤ 1 := by by_contra h; push Not at h; exact hq0 (hf_zero _ h.le)
  have h12 : ∀ t : ℝ, (thm8EtaBigBump : ℝ → ℝ) t ≠ 0 → |t| ≤ 1 := fun t ht ↦ by
    by_contra h; push Not at h
    exact ht (thm8EtaBigBump.zero_of_le_dist (by
      simpa [dist_zero_right, show thm8EtaBigBump.rOut = 1 from rfl] using h.le))
  rw [Metric.mem_closedBall, dist_zero_right]
  refine nonneg_le_nonneg_of_sq_le_sq (by norm_num) ?_
  nlinarith [norm_space3_sq q, abs_le.mp h0, abs_le.mp (h12 (q 1) hq1), abs_le.mp (h12 (q 2) hq2)]

theorem thm8L_props :
    ContDiff ℝ (⊤ : ℕ∞) thm8L ∧ HasCompactSupport thm8L ∧ (∀ q, 0 ≤ thm8L q) ∧
      (∃ C, ∀ q, |thm8L q| ≤ C) ∧ thm8L 0 = 1 ∧
      (∀ x y z, thm8L (mkSpace3 (-x) y (-z)) = thm8L (mkSpace3 x y z)) := by
  refine ⟨(((thm8LBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff).mul
      (thm8EtaBigBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff)).mul
      (thm8EtaBigBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff)),
    hasCompactSupport_cube_tensor fun x hx ↦ thm8LBump.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_eq_abs]; change 3 / 16 ≤ |x|; linarith),
    fun q ↦ mul_nonneg (mul_nonneg (thm8LBump.nonneg' _) (thm8EtaBigBump.nonneg' _))
      (thm8EtaBigBump.nonneg' _),
    ⟨1, fun q ↦ by
      dsimp [thm8L]
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (thm8LBump.nonneg' _) (thm8EtaBigBump.nonneg' _))
        (thm8EtaBigBump.nonneg' _))]
      have h01 := (mul_le_mul (thm8LBump.le_one (x := q 0)) (thm8EtaBigBump.le_one (x := q 1))
        (thm8EtaBigBump.nonneg' _) zero_le_one).trans_eq (mul_one _)
      exact (mul_le_mul h01 (thm8EtaBigBump.le_one (x := q 2)) (thm8EtaBigBump.nonneg' _)
        zero_le_one).trans_eq (mul_one _)⟩,
    by simp [thm8L, thm8LBump.one_of_mem_closedBall (Metric.mem_closedBall_self
        thm8LBump.rIn_pos.le), thm8EtaBigBump_one (by norm_num : |(0 : ℝ)| ≤ 1 / 2)],
    fun x y z ↦ by simp [thm8L, thm8LBump.neg, thm8EtaBigBump.neg]⟩

theorem thm8H_props :
    Continuous thm8H ∧ HasCompactSupport thm8H ∧ (∀ q, 0 ≤ thm8H q) ∧
      (∃ C, ∀ q, |thm8H q| ≤ C) ∧ thm8H 0 = 1 ∧
      (∀ x y z, thm8H (mkSpace3 (-x) (-y) (-z)) = thm8H (mkSpace3 x y z)) := by
  refine ⟨((continuous_hatKernel.comp (PiLp.continuous_apply 2 _ 0)).mul
      (thm8EtaBigBump.continuous.comp (PiLp.continuous_apply 2 _ 1))).mul
      (thm8EtaBigBump.continuous.comp (PiLp.continuous_apply 2 _ 2)),
    hasCompactSupport_cube_tensor fun x hx ↦ hatKernel_zero_of_le (by linarith),
    fun q ↦ mul_nonneg (mul_nonneg (hatKernel_nonneg _) (thm8EtaBigBump.nonneg' _))
      (thm8EtaBigBump.nonneg' _),
    ⟨1, fun q ↦ by
      dsimp [thm8H]
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hatKernel_nonneg _) (thm8EtaBigBump.nonneg' _))
        (thm8EtaBigBump.nonneg' _))]
      have h01 := (mul_le_mul (hatKernel_le_one (q 0)) (thm8EtaBigBump.le_one (x := q 1))
        (thm8EtaBigBump.nonneg' _) zero_le_one).trans_eq (mul_one _)
      exact (mul_le_mul h01 (thm8EtaBigBump.le_one (x := q 2)) (thm8EtaBigBump.nonneg' _)
        zero_le_one).trans_eq (mul_one _)⟩,
    by simp [thm8H, hatKernel_zero, thm8EtaBigBump_one (by norm_num : |(0 : ℝ)| ≤ 1 / 2)],
    fun x y z ↦ by simp [thm8H, hatKernel_neg, thm8EtaBigBump.neg]⟩

theorem shiftedKernel_thm8 {q s : Space3}
    (hq : q ∈ (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3))
    (hs : s ∈ (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3)) :
    thm8L (mkSpace3 (s 0) (s 1) (s 2 + q 2)) *
        thm8H (mkSpace3 (q 0 - s 0) (q 1 - s 1) (s 2 + q 2)) =
      (thm8LBump : ℝ → ℝ) (s 0) * hatKernel (q 0 - s 0) := by
  change q ∈ rectDomain (1 / 2) (1 / 2) (1 / 2) at hq
  change s ∈ rectDomain (1 / 2) (1 / 2) (1 / 2) at hs
  rw [mem_rectDomain_iff, mem_Ioo, mem_Ioo, mem_Ioo,
    show -(1 / 2 : ℝ) / 2 = -1 / 4 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hq hs
  have he1 : (thm8EtaBigBump : ℝ → ℝ) (s 1) = 1 :=
    thm8EtaBigBump_one (abs_le.mpr ⟨by linarith [hs.2.1.1], by linarith [hs.2.1.2]⟩)
  have he2 : (thm8EtaBigBump : ℝ → ℝ) (q 1 - s 1) = 1 :=
    thm8EtaBigBump_one (abs_le.mpr ⟨by linarith [hq.2.1.1, hs.2.1.2],
      by linarith [hq.2.1.2, hs.2.1.1]⟩)
  have he3 : (thm8EtaBigBump : ℝ → ℝ) (s 2 + q 2) = 1 :=
    thm8EtaBigBump_one (abs_le.mpr ⟨by linarith [hs.2.2.1, hq.2.2.1],
      by linarith [hs.2.2.2, hq.2.2.2]⟩)
  simp [thm8L, thm8H, he1, he2, he3]

theorem thm8_L_x_formula (φ : ℝ → ℝ) {q : Space3}
    (hq : q ∈ (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3)) :
    lightSheetDomainIntegral (rectDomain (1 / 2) (1 / 2) (1 / 2)) thm8L thm8H
        (fun s ↦ φ (s 0)) q =
      (1 / 4 : ℝ) *
        ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4), (thm8LBump : ℝ → ℝ) s * hatKernel (q 0 - s) * φ s := by
  rw [lightSheetDomainIntegral_eq_setIntegral,
    setIntegral_congr_fun (rectDomain (1 / 2) (1 / 2) (1 / 2)).isOpen.measurableSet
      fun s hs ↦ by rw [shiftedKernel_thm8 hq hs],
    integral_cube_x_only (fun x ↦ (thm8LBump : ℝ → ℝ) x * hatKernel (q 0 - x) * φ x)]

private lemma abs_integral_mul_cos_le {a b ω B₀ B₁ : ℝ} (hab : a ≤ b) (hω : 0 < ω)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ0 : ∀ t ∈ Icc a b, |φ t| ≤ B₀) (hφ1 : ∀ t ∈ Icc a b, |deriv φ t| ≤ B₁) :
    |∫ t in a..b, φ t * Real.cos (ω * t)| ≤ (2 * B₀ + (b - a) * B₁) / ω := by
  let v : ℝ → ℝ := fun t ↦ Real.sin (ω * t) / ω
  have hv : ∀ t, HasDerivAt v (Real.cos (ω * t)) t := fun t ↦ by
    have h1 := ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).div_const ω
    refine h1.congr_deriv ?_
    simp [mul_comm, hω.ne']
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := φ) (u' := deriv φ) (v := v) (v' := fun t ↦ Real.cos (ω * t))
    (fun t _ ↦ ((hφ.differentiable (by simp)).differentiableAt).hasDerivAt)
    (fun t _ ↦ hv t) ((hφ.continuous_deriv (by simp)).intervalIntegrable a b)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)
  rw [hibp]
  have hb0 : |φ b * v b - φ a * v a| ≤ 2 * B₀ / ω := by
    have hsin : ∀ t, |v t| ≤ 1 / ω := fun t ↦ by
      dsimp [v]; rw [abs_div, abs_of_pos hω]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hω.le
    calc |φ b * v b - φ a * v a| ≤ |φ b * v b| + |φ a * v a| := abs_sub _ _
      _ = |φ b| * |v b| + |φ a| * |v a| := by rw [abs_mul, abs_mul]
      _ ≤ B₀ * (1 / ω) + B₀ * (1 / ω) :=
          add_le_add (mul_le_mul (hφ0 b ⟨hab, le_rfl⟩) (hsin b) (abs_nonneg _) hB₀)
            (mul_le_mul (hφ0 a ⟨le_rfl, hab⟩) (hsin a) (abs_nonneg _) hB₀)
      _ = 2 * B₀ / ω := by ring
  have hint : |∫ t in a..b, deriv φ t * v t| ≤ (b - a) * B₁ / ω := by
    have hcont : Continuous fun t ↦ |deriv φ t * v t| :=
      ((hφ.continuous_deriv (by simp)).mul
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const ω)).abs
    have h1 : |∫ t in a..b, deriv φ t * v t| ≤ ∫ t in a..b, |deriv φ t * v t| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    have h2 : ∫ t in a..b, |deriv φ t * v t| ≤ ∫ _ in a..b, B₁ / ω := by
      refine intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable a b)
        (intervalIntegrable_const) fun t ht ↦ ?_
      rw [abs_mul, show |v t| = |Real.sin (ω * t)| / ω by
        dsimp [v]; rw [abs_div, abs_of_pos hω]]
      have hsin1 : |Real.sin (ω * t)| / ω ≤ 1 / ω :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hω.le
      exact (mul_le_mul (hφ1 t ht) hsin1 (by positivity) hB₁).trans_eq (by ring)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    exact (h1.trans h2).trans_eq (by ring)
  calc |φ b * v b - φ a * v a - ∫ t in a..b, deriv φ t * v t|
      ≤ |φ b * v b - φ a * v a| + |∫ t in a..b, deriv φ t * v t| := abs_sub _ _
    _ ≤ 2 * B₀ / ω + (b - a) * B₁ / ω := add_le_add hb0 hint
    _ = (2 * B₀ + (b - a) * B₁) / ω := by ring

theorem abs_conv_hat_sin_le {g : ℝ → ℝ} (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_supp : ∀ t, 3 / 16 ≤ |t| → g t = 0) {M₀ M₁ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hg0 : ∀ t, |g t| ≤ M₀) (hg1 : ∀ t, |deriv g t| ≤ M₁)
    (hg2 : ∀ t, |deriv (deriv g) t| ≤ M₂) {x ω : ℝ} (hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4))
    (hω : 0 < ω) :
    |∫ s in Ioo (-1 / 4 : ℝ) (1 / 4), hatKernel (x - s) * (g s * Real.sin (ω * s))| ≤
      2 * (2 * (32 * M₀ + M₁) + (1 / 32) * (64 * M₁ + M₂)) / ω ^ 2 := by
  let F : ℝ → ℝ := fun s ↦ hatKernel (x - s) * (g s * Real.sin (ω * s))
  have hF_cont : Continuous F :=
    (continuous_hatKernel.comp (continuous_const.sub continuous_id)).mul
      (hg_cd.continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hIoo_eq : (∫ s in Ioo (-1 / 4 : ℝ) (1 / 4), F s) =
      ∫ s in (x - 1 / 32)..(x + 1 / 32), F s := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)]
    have h0_lo : ∫ s in (-1 : ℝ)..(-1 / 4), F s = 0 :=
      (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 4)] at hs
        have hgs : g s = 0 :=
          hg_supp s (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2])
        simp [F, hgs]).trans intervalIntegral.integral_zero
    have h0_hi : ∫ s in (1 / 4 : ℝ)..1, F s = 0 :=
      (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)] at hs
        have hgs : g s = 0 :=
          hg_supp s (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1])
        simp [F, hgs]).trans intervalIntegral.integral_zero
    have hbig : (∫ s in (-1 / 4 : ℝ)..(1 / 4), F s) = ∫ s in (-1 : ℝ)..1, F s := by
      have hA := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF_cont.intervalIntegrable (-1) (-1 / 4))
        (hF_cont.intervalIntegrable (-1 / 4) (1 / 4))).symm
      have hB := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF_cont.intervalIntegrable (-1) (1 / 4))
        (hF_cont.intervalIntegrable (1 / 4) 1)).symm
      linarith [h0_lo, h0_hi]
    have hx_lo : (-1 : ℝ) ≤ x - 1 / 32 := by linarith [hx.1]
    have hx_hi : x + 1 / 32 ≤ 1 := by linarith [hx.2]
    have h0_left : ∫ s in (-1 : ℝ)..(x - 1 / 32), F s = 0 :=
      (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le hx_lo] at hs
        have hh : hatKernel (x - s) = 0 :=
          hatKernel_zero_of_le (by rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.2])
        simp [F, hh]).trans intervalIntegral.integral_zero
    have h0_right : ∫ s in (x + 1 / 32)..1, F s = 0 :=
      (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le hx_hi] at hs
        have hh : hatKernel (x - s) = 0 :=
          hatKernel_zero_of_le (by rw [abs_of_nonpos (by linarith [hs.1])]; linarith [hs.1])
        simp [F, hh]).trans intervalIntegral.integral_zero
    have hA := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hF_cont.intervalIntegrable (-1) (x - 1 / 32))
      (hF_cont.intervalIntegrable (x - 1 / 32) (x + 1 / 32))).symm
    have hB := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hF_cont.intervalIntegrable (-1) (x + 1 / 32))
      (hF_cont.intervalIntegrable (x + 1 / 32) 1)).symm
    linarith
  let u₁ : ℝ → ℝ := fun s ↦ (1 + 32 * (s - x)) * g s
  let u₂ : ℝ → ℝ := fun s ↦ (1 - 32 * (s - x)) * g s
  have hu₁_cd : ContDiff ℝ (⊤ : ℕ∞) u₁ :=
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul hg_cd
  have hu₂_cd : ContDiff ℝ (⊤ : ℕ∞) u₂ :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul hg_cd
  let v : ℝ → ℝ := fun s ↦ -Real.cos (ω * s) / ω
  have hv : ∀ s, HasDerivAt v (Real.sin (ω * s)) s := fun s ↦ by
    have h1 :=
      ((Real.hasDerivAt_cos (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)).neg.div_const ω
    refine h1.congr_deriv ?_; field_simp [hω.ne']
  have hL : (∫ s in (x - 1 / 32)..x, F s) = -g x * Real.cos (ω * x) / ω +
      (1 / ω) * ∫ s in (x - 1 / 32)..x, deriv u₁ s * Real.cos (ω * s) := by
    have hcongr :
        ∫ s in (x - 1 / 32)..x, F s = ∫ s in (x - 1 / 32)..x, u₁ s * Real.sin (ω * s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hs
      dsimp [F, u₁]
      rw [hatKernel_eq_right (by linarith [hs.2]) (by linarith [hs.1]),
        show 1 - 32 * (x - s) = 1 + 32 * (s - x) by ring, mul_assoc]
    rw [hcongr, intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun s _ ↦ ((hu₁_cd.differentiable (by simp)).differentiableAt).hasDerivAt)
      (fun s _ ↦ hv s) ((hu₁_cd.continuous_deriv (by simp)).intervalIntegrable _ _)
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hu1_lo : u₁ (x - 1 / 32) = 0 := by dsimp [u₁]; ring
    have hu1_hi : u₁ x = g x := by dsimp [u₁]; ring
    rw [hu1_lo, hu1_hi, zero_mul, sub_zero,
      show ∫ s in (x - 1 / 32)..x, deriv u₁ s * v s =
        (-1 / ω) * ∫ s in (x - 1 / 32)..x, deriv u₁ s * Real.cos (ω * s) by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_; dsimp [v]; ring]
    dsimp [v]; ring
  have hR : (∫ s in x..(x + 1 / 32), F s) = g x * Real.cos (ω * x) / ω +
      (1 / ω) * ∫ s in x..(x + 1 / 32), deriv u₂ s * Real.cos (ω * s) := by
    have hcongr :
        ∫ s in x..(x + 1 / 32), F s = ∫ s in x..(x + 1 / 32), u₂ s * Real.sin (ω * s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hs
      dsimp [F, u₂]
      rw [hatKernel_eq_left (by linarith [hs.2]) (by linarith [hs.1]),
        show 1 + 32 * (x - s) = 1 - 32 * (s - x) by ring, mul_assoc]
    rw [hcongr, intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun s _ ↦ ((hu₂_cd.differentiable (by simp)).differentiableAt).hasDerivAt)
      (fun s _ ↦ hv s) ((hu₂_cd.continuous_deriv (by simp)).intervalIntegrable _ _)
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hu2_lo : u₂ x = g x := by dsimp [u₂]; ring
    have hu2_hi : u₂ (x + 1 / 32) = 0 := by dsimp [u₂]; ring
    rw [hu2_lo, hu2_hi, zero_mul, zero_sub,
      show ∫ s in x..(x + 1 / 32), deriv u₂ s * v s =
        (-1 / ω) * ∫ s in x..(x + 1 / 32), deriv u₂ s * Real.cos (ω * s) by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_; dsimp [v]; ring]
    dsimp [v]; ring
  have hsplit : (∫ s in (x - 1 / 32)..(x + 1 / 32), F s) =
      (1 / ω) * ((∫ s in (x - 1 / 32)..x, deriv u₁ s * Real.cos (ω * s)) +
        (∫ s in x..(x + 1 / 32), deriv u₂ s * Real.cos (ω * s))) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (x - 1 / 32) x) (hF_cont.intervalIntegrable x (x + 1 / 32)),
      hL, hR]
    ring
  have hg_d_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := (contDiff_infty_iff_deriv.mp hg_cd).2
  have hdu₁_eq : deriv u₁ = fun s ↦ 32 * g s + (1 + 32 * (s - x)) * deriv g s := by
    ext s
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + 32 * (t - x)) 32 s := by
      simpa using (((hasDerivAt_id s).sub_const x).const_mul 32).const_add 1
    exact (hlin.mul ((hg_cd.differentiable (by simp)).differentiableAt).hasDerivAt).deriv
  have hddu₁_eq : deriv (deriv u₁) =
      fun s ↦ 64 * deriv g s + (1 + 32 * (s - x)) * deriv (deriv g) s := by
    ext s; rw [hdu₁_eq]
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + 32 * (t - x)) 32 s := by
      simpa using (((hasDerivAt_id s).sub_const x).const_mul 32).const_add 1
    have h1 := ((hg_cd.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt.const_mul 32
    have h2 := hlin.mul ((hg_d_cd.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt
    have hder : HasDerivAt (fun t ↦ 32 * g t + (1 + 32 * (t - x)) * deriv g t)
        (32 * deriv g s + (32 * deriv g s + (1 + 32 * (s - x)) * deriv (deriv g) s)) s :=
      h1.add h2
    rw [hder.deriv]; ring
  have hdu₂_eq : deriv u₂ = fun s ↦ -32 * g s + (1 - 32 * (s - x)) * deriv g s := by
    ext s
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 32 * (t - x)) (-32) s := by
      simpa using ((((hasDerivAt_id s).sub_const x).const_mul 32).const_sub 1)
    exact (hlin.mul ((hg_cd.differentiable (by simp)).differentiableAt).hasDerivAt).deriv
  have hddu₂_eq : deriv (deriv u₂) =
      fun s ↦ -64 * deriv g s + (1 - 32 * (s - x)) * deriv (deriv g) s := by
    ext s; rw [hdu₂_eq]
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 32 * (t - x)) (-32) s := by
      simpa using ((((hasDerivAt_id s).sub_const x).const_mul 32).const_sub 1)
    have h1 :=
      ((hg_cd.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt.const_mul (-32)
    have h2 := hlin.mul ((hg_d_cd.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt
    have hder : HasDerivAt (fun t ↦ -32 * g t + (1 - 32 * (t - x)) * deriv g t)
        (-32 * deriv g s + (-32 * deriv g s + (1 - 32 * (s - x)) * deriv (deriv g) s)) s :=
      h1.add h2
    rw [hder.deriv]; ring
  have hdu₁_bnd : ∀ t ∈ Icc (x - 1 / 32) x, |deriv u₁ t| ≤ 32 * M₀ + M₁ := fun t ht ↦ by
    rw [hdu₁_eq]
    have hw : |1 + 32 * (t - x)| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc |32 * g t + (1 + 32 * (t - x)) * deriv g t|
        ≤ |32 * g t| + |(1 + 32 * (t - x)) * deriv g t| := abs_add_le _ _
      _ = 32 * |g t| + |1 + 32 * (t - x)| * |deriv g t| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
      _ ≤ 32 * M₀ + 1 * M₁ := add_le_add (mul_le_mul_of_nonneg_left (hg0 t) (by norm_num))
          (mul_le_mul hw (hg1 t) (abs_nonneg _) zero_le_one)
      _ = 32 * M₀ + M₁ := by ring
  have hddu₁_bnd : ∀ t ∈ Icc (x - 1 / 32) x, |deriv (deriv u₁) t| ≤ 64 * M₁ + M₂ := fun t ht ↦ by
    rw [hddu₁_eq]
    have hw : |1 + 32 * (t - x)| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc |64 * deriv g t + (1 + 32 * (t - x)) * deriv (deriv g) t|
        ≤ |64 * deriv g t| + |(1 + 32 * (t - x)) * deriv (deriv g) t| := abs_add_le _ _
      _ = 64 * |deriv g t| + |1 + 32 * (t - x)| * |deriv (deriv g) t| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
      _ ≤ 64 * M₁ + 1 * M₂ := add_le_add (mul_le_mul_of_nonneg_left (hg1 t) (by norm_num))
          (mul_le_mul hw (hg2 t) (abs_nonneg _) zero_le_one)
      _ = 64 * M₁ + M₂ := by ring
  have hdu₂_bnd : ∀ t ∈ Icc x (x + 1 / 32), |deriv u₂ t| ≤ 32 * M₀ + M₁ := fun t ht ↦ by
    rw [hdu₂_eq]
    have hw : |1 - 32 * (t - x)| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    calc |-32 * g t + (1 - 32 * (t - x)) * deriv g t|
        ≤ |-32 * g t| + |(1 - 32 * (t - x)) * deriv g t| := abs_add_le _ _
      _ = 32 * |g t| + |1 - 32 * (t - x)| * |deriv g t| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
      _ ≤ 32 * M₀ + 1 * M₁ := add_le_add (mul_le_mul_of_nonneg_left (hg0 t) (by norm_num))
          (mul_le_mul hw (hg1 t) (abs_nonneg _) zero_le_one)
      _ = 32 * M₀ + M₁ := by ring
  have hddu₂_bnd : ∀ t ∈ Icc x (x + 1 / 32), |deriv (deriv u₂) t| ≤ 64 * M₁ + M₂ := fun t ht ↦ by
    rw [hddu₂_eq]
    have hw : |1 - 32 * (t - x)| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    calc |-64 * deriv g t + (1 - 32 * (t - x)) * deriv (deriv g) t|
        ≤ |-64 * deriv g t| + |(1 - 32 * (t - x)) * deriv (deriv g) t| := abs_add_le _ _
      _ = 64 * |deriv g t| + |1 - 32 * (t - x)| * |deriv (deriv g) t| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
      _ ≤ 64 * M₁ + 1 * M₂ := add_le_add (mul_le_mul_of_nonneg_left (hg1 t) (by norm_num))
          (mul_le_mul hw (hg2 t) (abs_nonneg _) zero_le_one)
      _ = 64 * M₁ + M₂ := by ring
  have hbL := abs_integral_mul_cos_le (by linarith : x - 1 / 32 ≤ x) hω (by positivity)
    (by positivity) (contDiff_infty_iff_deriv.mp hu₁_cd).2 hdu₁_bnd hddu₁_bnd
  have hbR := abs_integral_mul_cos_le (by linarith : x ≤ x + 1 / 32) hω (by positivity)
    (by positivity) (contDiff_infty_iff_deriv.mp hu₂_cd).2 hdu₂_bnd hddu₂_bnd
  rw [show x - (x - 1 / 32) = (1 / 32 : ℝ) by ring] at hbL
  rw [show x + 1 / 32 - x = (1 / 32 : ℝ) by ring] at hbR
  rw [hIoo_eq, hsplit, abs_mul, abs_div, abs_one, abs_of_pos hω]
  calc (1 / ω) * |(∫ s in (x - 1 / 32)..x, deriv u₁ s * Real.cos (ω * s)) +
          (∫ s in x..(x + 1 / 32), deriv u₂ s * Real.cos (ω * s))|
      ≤ (1 / ω) * (|∫ s in (x - 1 / 32)..x, deriv u₁ s * Real.cos (ω * s)| +
          |∫ s in x..(x + 1 / 32), deriv u₂ s * Real.cos (ω * s)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ (1 / ω) * ((2 * (32 * M₀ + M₁) + (1 / 32) * (64 * M₁ + M₂)) / ω +
          (2 * (32 * M₀ + M₁) + (1 / 32) * (64 * M₁ + M₂)) / ω) :=
        mul_le_mul_of_nonneg_left (add_le_add hbL hbR) (by positivity)
    _ = 2 * (2 * (32 * M₀ + M₁) + (1 / 32) * (64 * M₁ + M₂)) / ω ^ 2 := by ring

theorem bump_deriv_bounds (b : ContDiffBump (0 : ℝ)) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ t, |deriv (b : ℝ → ℝ) t| ≤ M₁) ∧ (∀ t, |deriv (deriv (b : ℝ → ℝ)) t| ≤ M₂) := by
  have h1_supp : HasCompactSupport (deriv (b : ℝ → ℝ)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) b.rOut)
      fun t ht ↦ by
        by_contra hnot
        have hmem : (Metric.closedBall (0 : ℝ) b.rOut)ᶜ ∈ 𝓝 t :=
          (Metric.isClosed_closedBall (x := (0 : ℝ)) (ε := b.rOut)).isOpen_compl.mem_nhds hnot
        have hev : (b : ℝ → ℝ) =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem hmem fun y hy ↦
          b.zero_of_le_dist (le_of_not_ge (by
            simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hy))
        exact ht (by rw [hev.deriv_eq]; simp)
  have h2_supp : HasCompactSupport (deriv (deriv (b : ℝ → ℝ))) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) b.rOut)
      fun t ht ↦ by
        by_contra hnot
        have hmem : (Metric.closedBall (0 : ℝ) b.rOut)ᶜ ∈ 𝓝 t :=
          (Metric.isClosed_closedBall (x := (0 : ℝ)) (ε := b.rOut)).isOpen_compl.mem_nhds hnot
        have hev : deriv (b : ℝ → ℝ) =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem hmem fun y hy ↦ by
          have hymem : (Metric.closedBall (0 : ℝ) b.rOut)ᶜ ∈ 𝓝 y :=
            (Metric.isClosed_closedBall (x := (0 : ℝ)) (ε := b.rOut)).isOpen_compl.mem_nhds hy
          have hev_b : (b : ℝ → ℝ) =ᶠ[𝓝 y] 0 := Filter.eventually_of_mem hymem fun z hz ↦
            b.zero_of_le_dist (le_of_not_ge (by
              simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hz))
          rw [hev_b.deriv_eq]; simp
        exact ht (by rw [hev.deriv_eq]; simp)
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (b : ℝ → ℝ) := b.contDiff
  have h1_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (b : ℝ → ℝ)) := (contDiff_infty_iff_deriv.mp hb_cd).2
  obtain ⟨M₁, hM₁⟩ :=
    (hb_cd.continuous_deriv (by simp)).bounded_above_of_compact_support h1_supp
  obtain ⟨M₂, hM₂⟩ :=
    (h1_cd.continuous_deriv (by simp)).bounded_above_of_compact_support h2_supp
  exact ⟨M₁, M₂, (abs_nonneg _).trans (hM₁ 0), (abs_nonneg _).trans (hM₂ 0), hM₁, hM₂⟩

/-- Integer wavenumber sequence `kₙ = 32(n + 1) + 16` for high-frequency perturbations. -/
noncomputable def thm8K (n : ℕ) : ℕ := 32 * (n + 1) + 16

theorem thm8K_def (n : ℕ) : thm8K n = 32 * (n + 1) + 16 := by rfl

/-- Angular frequency sequence `ωₙ = 2 π kₙ` chosen so `ωₙ / 32` is an odd multiple of `π`. -/
noncomputable def thm8Omega (n : ℕ) : ℝ := 2 * Real.pi * (thm8K n : ℝ)

theorem thm8Omega_def (n : ℕ) : thm8Omega n = 2 * Real.pi * (thm8K n : ℝ) := by rfl

theorem thm8Omega_pos (n : ℕ) : 0 < thm8Omega n := by
  dsimp [thm8Omega, thm8K]; positivity

private lemma cos_thm8Omega_div_32 (n : ℕ) : Real.cos (thm8Omega n / 32) = -1 := by
  have harg : thm8Omega n / 32 = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi + Real.pi := by
    dsimp [thm8Omega, thm8K]; push_cast; ring
  rw [harg, Real.cos_add_pi, show ((2 * (n + 1) : ℕ) : ℝ) * Real.pi =
      ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.cos_nat_mul_two_pi]

private lemma sin_two_thm8Omega_div_32 (n : ℕ) :
    Real.sin (2 * thm8Omega n * (1 / 32)) = 0 ∧ Real.sin (2 * thm8Omega n * (-1 / 32)) = 0 := by
  have h1 : 2 * thm8Omega n * (1 / 32) = ((4 * (n + 1) + 2 : ℕ) : ℝ) * Real.pi := by
    dsimp [thm8Omega, thm8K]; push_cast; ring
  have h2 : 2 * thm8Omega n * (-1 / 32) = -(((4 * (n + 1) + 2 : ℕ) : ℝ) * Real.pi) := by
    dsimp [thm8Omega, thm8K]; push_cast; ring
  rw [h1, h2, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
  exact ⟨rfl, rfl⟩

theorem integral_hatKernel_cos (n : ℕ) :
    ∫ t in (-1 / 32 : ℝ)..(1 / 32), hatKernel t * Real.cos (thm8Omega n * t) =
      128 / (thm8Omega n) ^ 2 := by
  have hω := thm8Omega_pos n
  have hcont : Continuous fun t ↦ hatKernel t * Real.cos (thm8Omega n * t) :=
    continuous_hatKernel.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have heven : ∫ t in (-1 / 32 : ℝ)..0, hatKernel t * Real.cos (thm8Omega n * t) =
      ∫ t in (0 : ℝ)..(1 / 32), hatKernel t * Real.cos (thm8Omega n * t) := by
    have h := intervalIntegral.integral_comp_neg
      (fun t ↦ hatKernel t * Real.cos (thm8Omega n * t)) (a := (0 : ℝ)) (b := 1 / 32)
    rw [neg_zero, show -(1 / 32 : ℝ) = -1 / 32 by ring] at h
    simpa [hatKernel_neg, Real.cos_neg] using h.symm
  have hhalf : ∫ t in (0 : ℝ)..(1 / 32), hatKernel t * Real.cos (thm8Omega n * t) =
      64 / (thm8Omega n) ^ 2 := by
    have hcongr : ∫ t in (0 : ℝ)..(1 / 32), hatKernel t * Real.cos (thm8Omega n * t) =
        ∫ t in (0 : ℝ)..(1 / 32), (1 - 32 * t) * Real.cos (thm8Omega n * t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 32)] at ht
        rw [hatKernel_eq_right ht.1 ht.2]
    let u : ℝ → ℝ := fun t ↦ 1 - 32 * t
    let v : ℝ → ℝ := fun t ↦ Real.sin (thm8Omega n * t) / thm8Omega n
    have hu : ∀ t, HasDerivAt u (-32) t := fun t ↦ by
      simpa using ((hasDerivAt_id t).const_mul 32).const_sub 1
    have hv : ∀ t, HasDerivAt v (Real.cos (thm8Omega n * t)) t := fun t ↦ by
      have h1 := ((Real.hasDerivAt_sin (thm8Omega n * t)).comp t
        ((hasDerivAt_id t).const_mul (thm8Omega n))).div_const (thm8Omega n)
      refine h1.congr_deriv ?_; simp [mul_comm, hω.ne']
    rw [hcongr, intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ ↦ hu t) (fun t _ ↦ hv t)
      (continuous_const.intervalIntegrable 0 (1 / 32))
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hsin : ∫ t in (0 : ℝ)..(1 / 32), (-32 : ℝ) * v t =
        (-32 / (thm8Omega n) ^ 2) * (1 - Real.cos (thm8Omega n / 32)) := by
      rw [show (fun t ↦ (-32 : ℝ) * v t) = fun t ↦ (-32 / thm8Omega n) * Real.sin (thm8Omega n * t)
          by ext t; dsimp [v]; ring,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.sin hω.ne', mul_zero,
        show thm8Omega n * (1 / 32) = thm8Omega n / 32 by ring, integral_sin, Real.cos_zero]
      ring
    have hv0 : v 0 = 0 := by simp [v]
    rw [hsin, cos_thm8Omega_div_32, hv0]
    dsimp [u]; norm_num; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1 / 32) 0) (hcont.intervalIntegrable 0 (1 / 32)), heven, hhalf]
  ring

theorem integral_hatKernel_sin_eq_zero (n : ℕ) :
    ∫ t in (-1 / 32 : ℝ)..(1 / 32), hatKernel t * Real.sin (thm8Omega n * t) = 0 := by
  have h := intervalIntegral.integral_comp_neg
    (fun t ↦ hatKernel t * Real.sin (thm8Omega n * t)) (a := (-1 / 32 : ℝ)) (b := 1 / 32)
  have hneg : ∫ x in (-1 / 32 : ℝ)..(1 / 32), hatKernel (-x) * Real.sin (thm8Omega n * (-x)) =
      -(∫ x in (-1 / 32 : ℝ)..(1 / 32), hatKernel x * Real.sin (thm8Omega n * x)) := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hatKernel_neg, mul_neg, Real.sin_neg]; ring
  rw [show -(1 / 32 : ℝ) = -1 / 32 by ring, show -(-1 / 32 : ℝ) = 1 / 32 by ring, hneg] at h
  linarith

theorem inner_sin_exact (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 / 16 : ℝ) (1 / 16)) :
    ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
        (thm8LBump : ℝ → ℝ) s * hatKernel (x - s) * Real.sin (thm8Omega n * s) =
      (128 / (thm8Omega n) ^ 2) * Real.sin (thm8Omega n * x) := by
  let F : ℝ → ℝ := fun s ↦ (thm8LBump : ℝ → ℝ) s * hatKernel (x - s) * Real.sin (thm8Omega n * s)
  have hF_cont : Continuous F :=
    ((thm8LBump.continuous.mul (continuous_hatKernel.comp (continuous_const.sub continuous_id))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)]
  have h0_lo : ∫ s in (-1 / 4 : ℝ)..(x - 1 / 32), F s = 0 :=
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
      rw [Set.uIcc_of_le (by linarith [hx.1])] at hs
      have hh : hatKernel (x - s) = 0 :=
        hatKernel_zero_of_le (by rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.2])
      simp [F, hh]).trans intervalIntegral.integral_zero
  have h0_hi : ∫ s in (x + 1 / 32)..(1 / 4 : ℝ), F s = 0 :=
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
      rw [Set.uIcc_of_le (by linarith [hx.2])] at hs
      have hh : hatKernel (x - s) = 0 :=
        hatKernel_zero_of_le (by rw [abs_of_nonpos (by linarith [hs.1])]; linarith [hs.1])
      simp [F, hh]).trans intervalIntegral.integral_zero
  have hred : (∫ s in (-1 / 4 : ℝ)..(1 / 4), F s) = ∫ s in (x - 1 / 32)..(x + 1 / 32), F s := by
    have hA := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hF_cont.intervalIntegrable (-1 / 4) (x - 1 / 32))
      (hF_cont.intervalIntegrable (x - 1 / 32) (x + 1 / 32))).symm
    have hB := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hF_cont.intervalIntegrable (-1 / 4) (x + 1 / 32))
      (hF_cont.intervalIntegrable (x + 1 / 32) (1 / 4))).symm
    linarith [h0_lo, h0_hi]
  have hcongr : ∫ s in (x - 1 / 32)..(x + 1 / 32), F s =
      ∫ s in (x - 1 / 32)..(x + 1 / 32), hatKernel (x - s) * Real.sin (thm8Omega n * s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hs
      have hl : (thm8LBump : ℝ → ℝ) s = 1 := thm8LBump.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
          show thm8LBump.rIn = 1 / 8 from rfl]
        exact abs_le.mpr ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hs.2]⟩)
      dsimp [F]; rw [hl, one_mul]
  have hcomp : ∫ s in (x - 1 / 32)..(x + 1 / 32), hatKernel (x - s) * Real.sin (thm8Omega n * s) =
      ∫ t in (-1 / 32 : ℝ)..(1 / 32), hatKernel t * Real.sin (thm8Omega n * (x - t)) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun s ↦ hatKernel (x - s) * Real.sin (thm8Omega n * s)) x (a := (-1 / 32 : ℝ)) (b := 1 / 32)
    simpa [sub_sub_cancel, show x - (-1 / 32 : ℝ) = x + 1 / 32 by ring] using h.symm
  have hexpand : (fun t ↦ hatKernel t * Real.sin (thm8Omega n * (x - t))) =
      fun t ↦ Real.sin (thm8Omega n * x) * (hatKernel t * Real.cos (thm8Omega n * t)) -
        Real.cos (thm8Omega n * x) * (hatKernel t * Real.sin (thm8Omega n * t)) := by
    ext t; rw [mul_sub, Real.sin_sub]; ring
  have hf_ii : IntervalIntegrable (fun t ↦
      Real.sin (thm8Omega n * x) * (hatKernel t * Real.cos (thm8Omega n * t)))
      volume (-1 / 32) (1 / 32) :=
    (Continuous.intervalIntegrable (continuous_const.mul (continuous_hatKernel.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))) (-1 / 32) (1 / 32))
  have hg_ii : IntervalIntegrable (fun t ↦
      Real.cos (thm8Omega n * x) * (hatKernel t * Real.sin (thm8Omega n * t)))
      volume (-1 / 32) (1 / 32) :=
    (Continuous.intervalIntegrable (continuous_const.mul (continuous_hatKernel.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))) (-1 / 32) (1 / 32))
  rw [hred, hcongr, hcomp, hexpand, intervalIntegral.integral_sub hf_ii hg_ii,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_hatKernel_cos, integral_hatKernel_sin_eq_zero, mul_zero, sub_zero, mul_comm]

theorem integral_sin_sq_window (n : ℕ) :
    ∫ x in (-1 / 32 : ℝ)..(1 / 32), Real.sin (thm8Omega n * x) ^ 2 = 1 / 32 := by
  have hω := thm8Omega_pos n
  rw [intervalIntegral.integral_comp_mul_left (fun y ↦ Real.sin y ^ 2) hω.ne', integral_sin_sq]
  obtain ⟨hs1, hs2⟩ := sin_two_thm8Omega_div_32 n
  have hs1' : Real.sin (thm8Omega n * (1 / 32)) * Real.cos (thm8Omega n * (1 / 32)) = 0 := by
    have h := Real.sin_two_mul (thm8Omega n * (1 / 32))
    rw [show 2 * (thm8Omega n * (1 / 32)) = 2 * thm8Omega n * (1 / 32) by ring, hs1] at h
    linarith
  have hs2' : Real.sin (thm8Omega n * (-1 / 32)) * Real.cos (thm8Omega n * (-1 / 32)) = 0 := by
    have h := Real.sin_two_mul (thm8Omega n * (-1 / 32))
    rw [show 2 * (thm8Omega n * (-1 / 32)) = 2 * thm8Omega n * (-1 / 32) by ring, hs2] at h
    linarith
  rw [hs1', hs2']; simp; field_simp [hω.ne']; ring

theorem integral_Ioo_neg_symm_eq_zero {r : ℝ} {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) :
    ∫ x in Ioo (-r) r, f x = 0 := by
  have h := MeasureTheory.integral_neg_eq_self (fun x ↦ (Ioo (-r) r).indicator f x) (μ := volume)
  have heq : (fun x ↦ (Ioo (-r) r).indicator f (-x)) = fun x ↦ -(Ioo (-r) r).indicator f x := by
    ext x
    have hmem : -x ∈ Ioo (-r) r ↔ x ∈ Ioo (-r) r := by
      simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hx : x ∈ Ioo (-r) r
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx, hodd]
    · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx, neg_zero]
  rw [heq, integral_neg, integral_indicator measurableSet_Ioo] at h
  linarith

theorem integral_Ioo_neg_comp {r : ℝ} (f : ℝ → ℝ) :
    ∫ s in Ioo (-r) r, f (-s) = ∫ s in Ioo (-r) r, f s := by
  have h := MeasureTheory.integral_neg_eq_self (fun s ↦ (Ioo (-r) r).indicator f s) (μ := volume)
  have heq :
      (fun s ↦ (Ioo (-r) r).indicator f (-s)) = (Ioo (-r) r).indicator fun s ↦ f (-s) := by
    ext s
    have hmem : -s ∈ Ioo (-r) r ↔ s ∈ Ioo (-r) r := by
      simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hs : s ∈ Ioo (-r) r
    · rw [indicator_of_mem (hmem.mpr hs), indicator_of_mem hs]
    · rw [indicator_of_notMem (mt hmem.mp hs), indicator_of_notMem hs]
  simpa [heq, integral_indicator measurableSet_Ioo] using h

theorem continuous_integral_Ioo_hatKernel_mul {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψ_bnd : ∀ t, |ψ t| ≤ 1) :
    Continuous fun x : ℝ ↦ ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4), hatKernel (x - s) * ψ s := by
  refine MeasureTheory.continuous_of_dominated (μ := volume.restrict (Ioo (-1 / 4 : ℝ) (1 / 4)))
    (bound := fun _ ↦ (1 : ℝ))
    (fun x ↦ ((continuous_hatKernel.comp (continuous_const.sub continuous_id)).mul hψ
      |>.aestronglyMeasurable))
    (fun x ↦ Filter.Eventually.of_forall fun s ↦ ?_)
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne))
    (Filter.Eventually.of_forall fun s ↦
      (continuous_hatKernel.comp (continuous_id.sub continuous_const)).mul continuous_const)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hatKernel_nonneg _)]
  exact (mul_le_mul (hatKernel_le_one _) (hψ_bnd s) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)

theorem abs_integral_Ioo_hatKernel_mul_le {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψ_bnd : ∀ t, |ψ t| ≤ 1) (x : ℝ) :
    |∫ s in Ioo (-1 / 4 : ℝ) (1 / 4), hatKernel (x - s) * ψ s| ≤ 1 / 2 := by
  calc |∫ s in Ioo (-1 / 4 : ℝ) (1 / 4), hatKernel (x - s) * ψ s|
      ≤ ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4), |hatKernel (x - s) * ψ s| :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioo (-1 / 4 : ℝ) (1 / 4), (1 : ℝ) := by
        refine setIntegral_mono_on (((continuous_hatKernel.comp
          (continuous_const.sub continuous_id)).mul hψ).abs.continuousOn.integrableOn_compact
          isCompact_Icc |>.mono_set Ioo_subset_Icc_self)
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun s _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hatKernel_nonneg _)]
        exact (mul_le_mul (hatKernel_le_one _) (hψ_bnd s) (abs_nonneg _) zero_le_one).trans_eq
          (mul_one _)
    _ = 1 / 2 := by
        rw [setIntegral_const, smul_eq_mul, mul_one,
          show volume.real (Ioo (-1 / 4 : ℝ) (1 / 4)) = 1 / 2 by
            simp [Measure.real, Real.volume_Ioo]; norm_num]

theorem lightSheetCLM_thm8_x_profile {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : LpSpace (rectDomain (1 / 2) (1 / 2) (1 / 2)) p) {φ : ℝ → ℝ}
    (hu : (u : Space3 → ℝ)
        =ᵐ[volume.restrict (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3)]
      fun s ↦ φ (s 0)) :
    ∀ᵐ q ∂volume.restrict (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3),
      ((lightSheetCLM (rectDomain (1 / 2) (1 / 2) (1 / 2))
          (isBounded_rectDomain (1 / 2) (1 / 2) (1 / 2)) p thm8L thm8H
          thm8L_props.1.continuous.measurable thm8H_props.1.measurable
          thm8L_props.2.2.2.1 thm8H_props.2.2.2.1 u : Space3 → ℝ) q) =
        (1 / 4 : ℝ) * ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
          (thm8LBump : ℝ → ℝ) s * hatKernel (q 0 - s) * φ s := by
  let Ω := rectDomain (1 / 2) (1 / 2) (1 / 2)
  let hbdd := isBounded_rectDomain (1 / 2) (1 / 2) (1 / 2)
  filter_upwards [coeFn_lightSheetCLM Ω hbdd p thm8L thm8H
    thm8L_props.1.continuous.measurable thm8H_props.1.measurable
    thm8L_props.2.2.2.1 thm8H_props.2.2.2.1 u,
    ae_restrict_mem Ω.isOpen.measurableSet] with q hLq hq
  have hint_eq : ∫ s in (Ω : Set Space3),
      thm8L (mkSpace3 (s 0) (s 1) (s 2 + q 2)) *
        thm8H (mkSpace3 (q 0 - s 0) (q 1 - s 1) (s 2 + q 2)) * (u : Space3 → ℝ) s =
      ∫ s in (Ω : Set Space3),
        thm8L (mkSpace3 (s 0) (s 1) (s 2 + q 2)) *
          thm8H (mkSpace3 (q 0 - s 0) (q 1 - s 1) (s 2 + q 2)) * φ (s 0) :=
    integral_congr_ae (hu.mono fun s hs ↦ by dsimp only; rw [hs])
  rw [hLq, lightSheetDomainIntegral_eq_setIntegral, hint_eq,
    ← lightSheetDomainIntegral_eq_setIntegral, thm8_L_x_formula φ hq]

theorem integral_thm8L_mul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (w : LpSpace (rectDomain (1 / 2) (1 / 2) (1 / 2)) p)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψ_bnd : ∀ x, |ψ x| ≤ 1) :
    ∫ q in (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3),
      (lightSheetCLM (rectDomain (1 / 2) (1 / 2) (1 / 2))
        (isBounded_rectDomain (1 / 2) (1 / 2) (1 / 2)) p thm8L thm8H
        thm8L_props.1.continuous.measurable thm8H_props.1.measurable
        thm8L_props.2.2.2.1 thm8H_props.2.2.2.1 w : Space3 → ℝ) q * ψ (q 0) =
    (1 / 4 : ℝ) * ∫ s in (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3),
      (w : Space3 → ℝ) s * ((thm8LBump : ℝ → ℝ) (s 0) *
        ∫ x in Ioo (-1 / 4 : ℝ) (1 / 4), hatKernel (s 0 - x) * ψ x) := by
  let Ω := rectDomain (1 / 2) (1 / 2) (1 / 2)
  let hbdd := isBounded_rectDomain (1 / 2) (1 / 2) (1 / 2)
  let μ := volume.restrict (Ω : Set Space3)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_of_isBounded hbdd
  let L := lightSheetCLM Ω hbdd p thm8L thm8H thm8L_props.1.continuous.measurable
    thm8H_props.1.measurable thm8L_props.2.2.2.1 thm8H_props.2.2.2.1
  have hstep1 : ∫ q, (L w : Space3 → ℝ) q * ψ (q 0) ∂μ =
      ∫ q, (∫ s, ((thm8LBump : ℝ → ℝ) (s 0) * hatKernel (q 0 - s 0) * (w : Space3 → ℝ) s) *
        ψ (q 0) ∂μ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lightSheetCLM Ω hbdd p thm8L thm8H
      thm8L_props.1.continuous.measurable thm8H_props.1.measurable
      thm8L_props.2.2.2.1 thm8H_props.2.2.2.1 w,
      ae_restrict_mem Ω.isOpen.measurableSet] with q hLq hq
    rw [hLq, lightSheetDomainIntegral_eq_setIntegral, ← integral_mul_const]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun s hs ↦ by
      rw [shiftedKernel_thm8 hq hs]
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  have hint_prod : Integrable (fun qs : Space3 × Space3 ↦
      ((thm8LBump : ℝ → ℝ) (qs.2 0) * hatKernel (qs.1 0 - qs.2 0) *
        (w : Space3 → ℝ) qs.2) * ψ (qs.1 0)) (μ.prod μ) := by
    refine ((integrable_const (1 : ℝ)).mul_prod
      ((Lp.memLp w).integrable (Fact.out : 1 ≤ p)).norm).mono' ?_
      (Filter.Eventually.of_forall fun qs ↦ ?_)
    · exact (((thm8LBump.continuous.comp (p0.continuous.comp continuous_snd)).mul
        (continuous_hatKernel.comp ((p0.continuous.comp continuous_fst).sub
          (p0.continuous.comp continuous_snd)))).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable w).comp_snd)).mul
        ((hψ.comp (p0.continuous.comp continuous_fst)).aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (thm8LBump.nonneg' _), abs_of_nonneg (hatKernel_nonneg _)]
      have h01 := (mul_le_mul (thm8LBump.le_one (x := qs.2 0))
        (hatKernel_le_one (qs.1 0 - qs.2 0)) (hatKernel_nonneg _) zero_le_one).trans_eq
        (mul_one _)
      have h02 := mul_le_mul_of_nonneg_right h01 (abs_nonneg ((w : Space3 → ℝ) qs.2))
      have h03 := mul_le_mul h02 (hψ_bnd (qs.1 0)) (abs_nonneg _)
        (mul_nonneg zero_le_one (abs_nonneg _))
      simpa [Real.norm_eq_abs] using h03
  rw [hstep1, MeasureTheory.integral_integral_swap hint_prod]
  have hinner : ∀ s : Space3,
      ∫ q, ((thm8LBump : ℝ → ℝ) (s 0) * hatKernel (q 0 - s 0) * (w : Space3 → ℝ) s) *
          ψ (q 0) ∂μ =
        (1 / 4 : ℝ) * ((w : Space3 → ℝ) s * ((thm8LBump : ℝ → ℝ) (s 0) *
          ∫ x in Ioo (-1 / 4 : ℝ) (1 / 4), hatKernel (s 0 - x) * ψ x)) := fun s ↦ by
    have hrw : (fun q : Space3 ↦
          ((thm8LBump : ℝ → ℝ) (s 0) * hatKernel (q 0 - s 0) * (w : Space3 → ℝ) s) * ψ (q 0)) =
        fun q ↦ ((w : Space3 → ℝ) s * (thm8LBump : ℝ → ℝ) (s 0)) *
          (hatKernel (s 0 - q 0) * ψ (q 0)) := by
      ext q; rw [show hatKernel (q 0 - s 0) = hatKernel (s 0 - q 0) by
        rw [← hatKernel_neg, neg_sub]]; ring
    rw [hrw, integral_const_mul,
      integral_cube_x_only (fun x ↦ hatKernel (s 0 - x) * ψ x)]; ring
  simp_rw [hinner]
  exact integral_const_mul _ _

theorem tvExtended_sin_profile_le {p : ℝ≥0∞} {c₀ ω : ℝ} (hc₀ : 0 ≤ c₀) (hω : 0 ≤ ω) :
    tvExtended (rectDomain (1 / 2) (1 / 2) (1 / 2)) p
      ((memLp_of_continuous_on_cube (q := p)
        (F := fun s : Space3 ↦ c₀ * (1 + (1 / 2 : ℝ) * Real.sin (ω * s 0)))
        (continuous_const.mul (continuous_const.add (continuous_const.mul
          (Real.continuous_sin.comp (continuous_const.mul
            (PiLp.continuous_apply 2 _ 0))))))).toLp _) ≤
      ((c₀ * ω / 16 : ℝ) : EReal) := by
  let Ω := rectDomain (1 / 2) (1 / 2) (1 / 2)
  let vFun : Space3 → ℝ := fun s ↦ c₀ * (1 + (1 / 2 : ℝ) * Real.sin (ω * s 0))
  have hcont : Continuous vFun :=
    continuous_const.mul (continuous_const.add (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 0)))))
  let u := (memLp_of_continuous_on_cube (q := p) (F := vFun) hcont).toLp vFun
  change tvExtended Ω p u ≤ ((c₀ * ω / 16 : ℝ) : EReal)
  have hv_ae : (u : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)] vFun :=
    (memLp_of_continuous_on_cube (q := p) (F := vFun) hcont).coeFn_toLp
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  have hv_cd1 : ContDiff ℝ 1 vFun :=
    contDiff_const.mul (contDiff_const.add (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul p0.contDiff))))
  have hv_loclip : LocallyLipschitzOn (Ω : Set Space3) vFun := fun x _ ↦
    let ⟨K, t, ht, hlip⟩ := hv_cd1.locallyLipschitz x; ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩
  have hp0_norm : ‖p0‖ ≤ 1 :=
    p0.opNorm_le_bound zero_le_one fun q ↦ by
      simpa [p0, Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le q 0
  have hfd_bnd : ∀ s : Space3, ‖fderiv ℝ vFun s‖ ≤ c₀ * ω / 2 := fun s ↦ by
    have hs1 : HasDerivAt (fun t : ℝ ↦ c₀ * (1 + (1 / 2 : ℝ) * Real.sin (ω * t)))
        ((c₀ / 2) * ω * Real.cos (ω * s 0)) (s 0) := by
      have h := (((Real.hasDerivAt_sin (ω * s 0)).comp (s 0)
        ((hasDerivAt_id (s 0)).const_mul ω)).const_mul (1 / 2 : ℝ)).const_add 1 |>.const_mul c₀
      refine h.congr_deriv ?_; ring
    have hfd : fderiv ℝ vFun s = ((c₀ / 2) * ω * Real.cos (ω * s 0)) • p0 := by
      change fderiv ℝ ((fun t : ℝ ↦ c₀ * (1 + (1 / 2 : ℝ) * Real.sin (ω * t))) ∘ p0) s = _
      exact (hs1.comp_hasFDerivAt s p0.hasFDerivAt).fderiv
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c₀ / 2 * ω)]
    have h1 : (c₀ / 2 * ω) * |Real.cos (ω * s 0)| ≤ c₀ * ω / 2 := by
      calc c₀ / 2 * ω * |Real.cos (ω * s 0)|
          ≤ c₀ / 2 * ω * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ = c₀ * ω / 2 := by ring
    exact (mul_le_mul h1 hp0_norm (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have htv_v : TauCeti.totalVariationOn volume Ω vFun ≤ ENNReal.ofReal (c₀ * ω / 16) := by
    rw [hv_loclip.totalVariationOn_eq_setLIntegral_enorm_fderiv]
    calc ∫⁻ s in (Ω : Set Space3), ‖fderiv ℝ vFun s‖ₑ
        ≤ ∫⁻ _ in (Ω : Set Space3), ENNReal.ofReal (c₀ * ω / 2) :=
          setLIntegral_mono' Ω.isOpen.measurableSet fun s _ ↦ by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hfd_bnd s)
      _ = ENNReal.ofReal (c₀ * ω / 2) * volume (Ω : Set Space3) := setLIntegral_const _ _
      _ = ENNReal.ofReal (c₀ * ω / 16) := by
          rw [volume_rectDomain (by norm_num) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have htv_u :
      TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ) ≤ ENNReal.ofReal (c₀ * ω / 16) := by
    rwa [TauCeti.totalVariationOn_congr_ae hv_ae]
  have hu_bv : TauCeti.MemBV volume Ω (u : Space3 → ℝ) :=
    TauCeti.memBV_iff.mpr ⟨integrableOn_of_continuous_on_cube hcont |>.congr hv_ae.symm,
      htv_u.trans_lt ENNReal.ofReal_lt_top⟩
  rw [tvExtended_of_memBV hu_bv]
  refine (EReal.coe_ennreal_le_coe_ennreal_iff.mpr htv_u).trans_eq ?_
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]

end Papers.arxiv_2108_03642

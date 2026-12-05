module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia E. Kogoj, Ermanno Lanconelli, "On
   the Perron solution of the caloric Dirichlet problem: an elementary approach",
   arXiv:2106.10475, https://arxiv.org/abs/2106.10475, DOI:
   https://doi.org/10.1007/s00028-022-00795-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10475.PiniWatson
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Integration by Parts and Parabolic Kernel Identities

This module provides the radial integration-by-parts identities and parabolic rescaling lemmas on
Euclidean balls used to prove the caloric Mean Value Theorem (`Theorem A2.1`, Appendix B).

## Main declarations

* `Papers.arxiv_2106_10475.radial_ball_ibp`: integration by parts in polar coordinates on an
  open Euclidean ball `ball 0 R` for radial cutoffs vanishing on the boundary sphere.
* `Papers.arxiv_2106_10475.radial_green_ibp`: Green's first identity on `ball 0 R` against a
  radial function `g (‖η‖ ^ 2)` vanishing at `R ^ 2`.
* `Papers.arxiv_2106_10475.setIntegral_ball_smul`: scaling change of variables from `ball 0 R` to
  the unit ball `ball 0 1`.
* `Papers.arxiv_2106_10475.integral_div_radial_eq_zero`: divergence vanishing on `ball 0 R` for
  $C^1$ functions vanishing on the sphere of radius `R`.
* `Papers.arxiv_2106_10475.zero_mem_closure_piniWatsonBall_one`: membership of the origin in
  `closure (piniWatsonBall 0 1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff Interval

theorem radial_ball_ibp {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiff ℝ 1 f)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hhR : h R = 0) :
    ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        h ‖η‖ * inner ℝ (gradient f η) η =
      -∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        ((N : ℝ) * h ‖η‖ + ‖η‖ * deriv h ‖η‖) * f η := by
  have hN_pos : 0 < N := Nat.succ_le_iff.mp hN
  have hE_nontriv : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN_pos)
  have hgrad_cont : Continuous (gradient f) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hderiv_h_cont : Continuous (deriv h) := hh.continuous_deriv le_rfl
  have hint1 : IntegrableOn
      (fun η : EuclideanSpace ℝ (Fin N) ↦ h ‖η‖ * inner ℝ (gradient f η) η)
      (Metric.ball 0 R) volume :=
    (((hh.continuous.comp continuous_norm).mul
      (hgrad_cont.inner continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hint2 : IntegrableOn
      (fun η : EuclideanSpace ℝ (Fin N) ↦ ((N : ℝ) * h ‖η‖ + ‖η‖ * deriv h ‖η‖) * f η)
      (Metric.ball 0 R) volume :=
    ((((continuous_const.mul (hh.continuous.comp continuous_norm)).add
      (continuous_norm.mul (hderiv_h_cont.comp continuous_norm))).mul
        hf.continuous).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint1,
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint2, finrank_euclideanSpace_fin]
  let S := sphere (0 : EuclideanSpace ℝ (Fin N)) 1
  let μS : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere
  let g : ℝ → ℝ := fun s ↦ ∫ θ : S, f (s • (θ : EuclideanSpace ℝ (Fin N))) ∂μS
  let g' : ℝ → ℝ := fun s ↦
    ∫ θ : S, inner ℝ (gradient f (s • (θ : EuclideanSpace ℝ (Fin N))))
      (θ : EuclideanSpace ℝ (Fin N)) ∂μS
  have hg_cont : ContinuousOn g (Icc 0 R) :=
    hf.continuous.continuousOn.integral_toSphere_smul
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (R + 1)).exists_bound_of_continuousOn
      hgrad_cont.continuousOn
  have hB0 : 0 ≤ B :=
    (norm_nonneg (gradient f 0)).trans (hB 0 (mem_closedBall_self (by linarith)))
  have hbound_sphere : ∀ {s : ℝ}, s ∈ closedBall (0 : ℝ) (R + 1) → ∀ θ : S,
      ‖inner ℝ (gradient f (s • (θ : EuclideanSpace ℝ (Fin N))))
        (θ : EuclideanSpace ℝ (Fin N))‖ ≤ B := by
    intro s hs θ
    rw [mem_closedBall, Real.dist_eq, sub_zero] at hs
    have hmem : s • (θ : EuclideanSpace ℝ (Fin N)) ∈ closedBall 0 (R + 1) := by
      rw [mem_closedBall, dist_zero_right, norm_smul, norm_eq_of_mem_sphere θ, mul_one]
      exact hs
    calc ‖inner ℝ (gradient f (s • (θ : EuclideanSpace ℝ (Fin N))))
            (θ : EuclideanSpace ℝ (Fin N))‖
        ≤ ‖gradient f (s • (θ : EuclideanSpace ℝ (Fin N)))‖ *
            ‖(θ : EuclideanSpace ℝ (Fin N))‖ := abs_real_inner_le_norm _ _
      _ = ‖gradient f (s • (θ : EuclideanSpace ℝ (Fin N)))‖ := by
          rw [norm_eq_of_mem_sphere θ, mul_one]
      _ ≤ B := hB _ hmem
  have hB_int : Integrable (fun _ : S ↦ B) μS :=
    (continuous_const : Continuous fun _ : S ↦ B).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmap_θ : ∀ s : ℝ, Continuous fun θ : S ↦ s • (θ : EuclideanSpace ℝ (Fin N)) :=
    fun s ↦ (continuous_const : Continuous fun _ : S ↦ s).smul
      (continuous_subtype_val : Continuous fun θ : S ↦ (θ : EuclideanSpace ℝ (Fin N)))
  have hg'_cont : ContinuousOn g' (Icc 0 R) := by
    intro s₀ hs₀
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_of_dominated (μ := μS) (bound := fun _ : S ↦ B) ?_ ?_ hB_int ?_
    · refine .of_forall fun s ↦ ?_
      have hc : Continuous fun θ : S ↦
          inner ℝ (gradient f (s • (θ : EuclideanSpace ℝ (Fin N))))
            (θ : EuclideanSpace ℝ (Fin N)) :=
        (hgrad_cont.comp (hmap_θ s)).inner continuous_subtype_val
      exact hc.aestronglyMeasurable
    · filter_upwards [closedBall_mem_nhds s₀ zero_lt_one] with s hs
      refine .of_forall fun θ : S ↦ hbound_sphere ?_ θ
      rw [mem_closedBall, Real.dist_eq, abs_le] at hs
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      exact ⟨by linarith [hs.1, hs₀.1], by linarith [hs.2, hs₀.2]⟩
    · refine .of_forall fun θ : S ↦ ?_
      have hc : Continuous fun s : ℝ ↦
          inner ℝ (gradient f (s • (θ : EuclideanSpace ℝ (Fin N))))
            (θ : EuclideanSpace ℝ (Fin N)) :=
        (hgrad_cont.comp (continuous_id.smul continuous_const)).inner continuous_const
      exact hc.continuousAt
  have hg_deriv : ∀ s ∈ Ioo 0 R, HasDerivAt g (g' s) s := by
    intro s hs
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μS)
      (F := fun s' (θ : S) ↦ f (s' • (θ : EuclideanSpace ℝ (Fin N))))
      (F' := fun s' (θ : S) ↦
        inner ℝ (gradient f (s' • (θ : EuclideanSpace ℝ (Fin N)))) (θ : EuclideanSpace ℝ (Fin N)))
      (bound := fun _ : S ↦ B)
      (Ioo_mem_nhds hs.1 hs.2) ?_ ?_ ?_ ?_ hB_int ?_).2
    · refine .of_forall fun s' ↦ (hf.continuous.comp (hmap_θ s')).aestronglyMeasurable
    · exact (hf.continuous.comp (hmap_θ s)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · have hc : Continuous fun θ : S ↦
          inner ℝ (gradient f (s • (θ : EuclideanSpace ℝ (Fin N))))
            (θ : EuclideanSpace ℝ (Fin N)) :=
        (hgrad_cont.comp (hmap_θ s)).inner continuous_subtype_val
      exact hc.aestronglyMeasurable
    · refine .of_forall fun θ s' hs' ↦ hbound_sphere ?_ θ
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hs'.1]
      linarith [hs'.2]
    · refine .of_forall fun θ s' _ ↦ ?_
      have hf1 :=
        ((hf.differentiable one_ne_zero (s' • (θ : EuclideanSpace ℝ (Fin N)))).hasFDerivAt.comp
          s' ((hasDerivAt_id s').smul_const (θ : EuclideanSpace ℝ (Fin N)))).hasDerivAt
      refine hf1.congr_deriv ?_
      simp [inner_gradient_left]
  let u : ℝ → ℝ := fun s ↦ s ^ N * h s
  let u' : ℝ → ℝ := fun s ↦ s ^ (N - 1) * ((N : ℝ) * h s + s * deriv h s)
  have hu_cont : ContinuousOn u (Icc 0 R) :=
    ((continuous_pow N).mul hh.continuous).continuousOn
  have hu'_cont : ContinuousOn u' (Icc 0 R) :=
    ((continuous_pow (N - 1)).mul
      ((continuous_const.mul hh.continuous).add (continuous_id.mul hderiv_h_cont))).continuousOn
  have hu_deriv : ∀ s ∈ Ioo 0 R, HasDerivAt u (u' s) s := by
    intro s _
    have hd := ((hasDerivAt_pow N s).mul (hh.differentiable one_ne_zero s).hasDerivAt)
    refine hd.congr_deriv ?_
    dsimp [u']
    have hpow : (N : ℝ) * s ^ (N - 1) * h s = s ^ (N - 1) * ((N : ℝ) * h s) := by ring
    have hpow2 : s ^ N * deriv h s = s ^ (N - 1) * (s * deriv h s) := by
      have hsn : s ^ N = s ^ (N - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel hN]
      rw [hsn]; ring
    linarith
  have h1 : (∫ s in Ioo 0 R, s ^ (N - 1) •
      ∫ θ : S,
        h ‖s • (θ : EuclideanSpace ℝ (Fin N))‖ *
          inner ℝ (gradient f (s • (θ : EuclideanSpace ℝ (Fin N))))
            (s • (θ : EuclideanSpace ℝ (Fin N))) ∂μS) =
      ∫ s in (0 : ℝ)..R, u s * g' s := by
    rw [intervalIntegral.integral_of_le hR.le, ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs0 := hs.1
    have hnorm : ∀ θ : S, ‖s • (θ : EuclideanSpace ℝ (Fin N))‖ = s := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs0.le]
    simp_rw [hnorm, inner_smul_right]
    have hpull : (∫ θ : S, h s * (s * inner ℝ (gradient f (s • (θ : EuclideanSpace ℝ (Fin N))))
        (θ : EuclideanSpace ℝ (Fin N))) ∂μS) =
        (h s * s) * ∫ θ : S, inner ℝ (gradient f (s • (θ : EuclideanSpace ℝ (Fin N))))
          (θ : EuclideanSpace ℝ (Fin N)) ∂μS := by
      simp_rw [← mul_assoc]
      exact MeasureTheory.integral_const_mul _ _
    rw [hpull, smul_eq_mul]
    have hpow : s ^ (N - 1) * (h s * s) = u s := by
      dsimp [u]; rw [mul_comm (h s) s, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hN]
    rw [← mul_assoc, hpow]
  have h2 : (∫ s in Ioo 0 R, s ^ (N - 1) •
      ∫ θ : S,
        ((N : ℝ) * h ‖s • (θ : EuclideanSpace ℝ (Fin N))‖ +
          ‖s • (θ : EuclideanSpace ℝ (Fin N))‖ * deriv h ‖s • (θ : EuclideanSpace ℝ (Fin N))‖) *
          f (s • (θ : EuclideanSpace ℝ (Fin N))) ∂μS) =
      ∫ s in (0 : ℝ)..R, u' s * g s := by
    rw [intervalIntegral.integral_of_le hR.le, ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs0 := hs.1
    have hnorm : ∀ θ : S, ‖s • (θ : EuclideanSpace ℝ (Fin N))‖ = s := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs0.le]
    simp_rw [hnorm, integral_const_mul, smul_eq_mul, ← mul_assoc]
    rfl
  rw [h1, h2]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by simpa [uIcc_of_le hR.le] using hu_cont)
    (by simpa [uIcc_of_le hR.le] using hg_cont)
    (by simpa [min_eq_left hR.le, max_eq_right hR.le] using hu_deriv)
    (by simpa [min_eq_left hR.le, max_eq_right hR.le] using hg_deriv)
    (hu'_cont.intervalIntegrable_of_Icc hR.le)
    (hg'_cont.intervalIntegrable_of_Icc hR.le)
  have hu0 : u 0 = 0 := by simp [u, zero_pow (Nat.ne_of_gt hN_pos)]
  have huR : u R = 0 := by simp [u, hhR]
  rw [hibp, huR, hu0]
  ring

private lemma radialCutoffSeq {R : ℝ} (hR : 0 < R) :
    let ε : ℕ → ℝ := fun n ↦ (R / 3) / ((n : ℝ) + 1)
    ∃ μ : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (μ n)) ∧ (∀ n r, 0 ≤ μ n r) ∧ (∀ n r, μ n r ≤ 1) ∧
        (∀ n r, R ≤ r → μ n r = 0) ∧ (∀ n, ∀ r ≤ R - ε n, μ n r = 1) ∧
        (∀ n r, |deriv (μ n) r| ≤ 2 / ε n) ∧ (∀ n, ∀ r ∉ Ioo (R - ε n) R, deriv (μ n) r = 0) := by
  intro ε
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hex : ∀ n : ℕ, ∃ μ : ℝ → ℝ,
      ContDiff ℝ ∞ μ ∧ (∀ r, 0 ≤ μ r) ∧ (∀ r, μ r ≤ 1) ∧
        (∀ r, R ≤ r → μ r = 0) ∧ (∀ r ≤ R - ε n, μ r = 1) ∧
        (∀ r, |deriv μ r| ≤ 2 / ε n) ∧ ∀ r ∉ Ioo (R - ε n) R, deriv μ r = 0 := by
    intro n
    have hab : R - ε n < R := sub_lt_self R (hε_pos n)
    have hvτ : (1 : ℝ) < (2 / ε n) * (R - (R - ε n)) := by
      have hne : ε n ≠ 0 := (hε_pos n).ne'
      rw [sub_sub_cancel, show (2 / ε n) * ε n = 2 by field_simp]
      linarith
    obtain ⟨μ, hμc, hμanti, hμ0, hμR, hμ1, hμd, hμd0⟩ :=
      TauCeti.exists_contDiff_antitone_cutoff_abs_deriv_le hab zero_le_one hvτ
    refine ⟨μ, hμc, hμ0, fun r ↦ ?_, hμR, hμ1, hμd, hμd0⟩
    rcases le_or_gt r (R - ε n) with hr | hr
    · exact (hμ1 r hr).le
    · exact (hμanti hr.le).trans (hμ1 (R - ε n) le_rfl).le
  choose μ hμc hμ0 hμle1 hμR hμ1 hμd hμd0 using hex
  exact ⟨μ, hμc, hμ0, hμle1, hμR, hμ1, hμd, hμd0⟩

theorem radial_green_ibp {N : ℕ} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiff ℝ 2 f)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hgR : g (R ^ 2) = 0) :
    ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        g (‖η‖ ^ 2) * Laplacian.laplacian f η =
      -∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        (2 * deriv g (‖η‖ ^ 2)) * inner ℝ (gradient f η) η := by
  have hgrad_f_cont : Continuous (gradient f) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
      ((hf.of_le (by norm_num)).continuous_fderiv one_ne_zero)
  have hlap_f_cont : Continuous (Laplacian.laplacian f) := hf.continuous_laplacian
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ g (‖η‖ ^ 2)
  have hφ_cd : ContDiff ℝ 1 φ := hg.comp (contDiff_norm_sq ℝ)
  have hφ_grad : ∀ η, HasGradientAt φ ((2 * deriv g (‖η‖ ^ 2)) • η) η := by
    intro η
    have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) ((2 : ℝ) • η) η := by
      simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin N)) η
    have h2 : HasDerivAt g (deriv g (‖η‖ ^ 2)) (‖η‖ ^ 2) :=
      (hg.differentiable one_ne_zero (‖η‖ ^ 2)).hasDerivAt
    have hcomp : HasGradientAt (g ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2)
        (deriv g (‖η‖ ^ 2) • ((2 : ℝ) • η)) η :=
      _root_.HasDerivAt.comp_hasGradientAt h2 h1
    rwa [smul_smul, mul_comm] at hcomp
  obtain ⟨Cg, hCg⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := R ^ 2)).exists_bound_of_continuousOn hdg_cont.continuousOn
  have hCg0 : 0 ≤ Cg := (norm_nonneg (deriv g 0)).trans (hCg 0 ⟨le_rfl, sq_nonneg R⟩)
  obtain ⟨Bf, hBf⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).exists_bound_of_continuousOn
      hgrad_f_cont.continuousOn
  have hBf0 : 0 ≤ Bf :=
    (norm_nonneg (gradient f 0)).trans (hBf 0 (mem_closedBall_self hR.le))
  let ε : ℕ → ℝ := fun n ↦ (R / 3) / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_lt : ∀ n, ε n < R / 2 := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : ε n ≤ R / 3 := div_le_self (by positivity) hn1
    linarith
  obtain ⟨μ, hμc, hμ0, hμle1, hμR, hμ1, hμd, hμd0⟩ := radialCutoffSeq hR
  let χ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n η ↦ μ n ‖η‖
  have hχ_cd : ∀ n, ContDiff ℝ 1 (χ n) := by
    intro n
    rw [contDiff_iff_contDiffAt]
    intro η
    rcases eq_or_ne η 0 with rfl | hη0
    · have hev : χ n =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin N))] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin N)) (half_pos hR)] with y hy
        rw [mem_ball, dist_zero_right] at hy
        exact hμ1 n ‖y‖ (by linarith [hε_lt n])
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact ((hμc n).of_le (by simp)).contDiffAt.comp η (contDiffAt_norm ℝ hη0)
  have hχ_supp : ∀ n, HasCompactSupport (χ n) := by
    intro n
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun η hη ↦ ?_
    by_contra hnot
    rw [mem_closedBall, dist_zero_right, not_le] at hnot
    exact hη (hμR n ‖η‖ hnot.le)
  have hnorm_grad : ∀ {η : EuclideanSpace ℝ (Fin N)}, η ≠ 0 →
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖) ((‖η‖)⁻¹ • η) η := by
    intro η hη0
    have hsq_pos : ‖η‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hη0)).ne'
    have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) ((2 : ℝ) • η) η := by
      simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin N)) η
    have h2 : HasDerivAt Real.sqrt ((2 * Real.sqrt (‖η‖ ^ 2))⁻¹) (‖η‖ ^ 2) := by
      simpa [one_div] using Real.hasDerivAt_sqrt hsq_pos
    have hcomp : HasGradientAt (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2)
        (((2 * Real.sqrt (‖η‖ ^ 2))⁻¹ : ℝ) • ((2 : ℝ) • η)) η :=
      _root_.HasDerivAt.comp_hasGradientAt h2 h1
    have heq : Real.sqrt ∘ (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) = fun y ↦ ‖y‖ := by
      ext y; exact Real.sqrt_sq (norm_nonneg y)
    rw [heq] at hcomp
    have hscalar : ((2 * Real.sqrt (‖η‖ ^ 2))⁻¹ : ℝ) • ((2 : ℝ) • η) = (‖η‖)⁻¹ • η := by
      rw [Real.sqrt_sq (norm_nonneg η), smul_smul]
      congr 1
      have hnorm_ne : ‖η‖ ≠ 0 := norm_ne_zero_iff.mpr hη0
      field_simp
    rwa [hscalar] at hcomp
  have hχ_grad : ∀ n η, HasGradientAt (χ n) ((deriv (μ n) ‖η‖ / ‖η‖) • η) η := by
    intro n η
    rcases lt_trichotomy ‖η‖ (R - ε n) with hlt | heq | hgt
    · have hev : χ n =ᶠ[𝓝 η] fun _ ↦ (1 : ℝ) := by
        filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)] with y hy
        exact hμ1 n ‖y‖ hy.le
      have hd0 : deriv (μ n) ‖η‖ = 0 := hμd0 n ‖η‖ fun h ↦ not_lt.mpr hlt.le h.1
      rw [hd0, zero_div, zero_smul]
      exact (hasGradientAt_const η (1 : ℝ)).congr_of_eventuallyEq hev
    · have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by linarith [hε_lt n])
      have hmd : HasDerivAt (μ n) (deriv (μ n) ‖η‖) ‖η‖ :=
        ((hμc n).differentiable (by simp) ‖η‖).hasDerivAt
      have hcomp : HasGradientAt (μ n ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖)
          (deriv (μ n) ‖η‖ • (‖η‖⁻¹ • η)) η :=
        _root_.HasDerivAt.comp_hasGradientAt hmd (hnorm_grad hη0)
      rwa [smul_smul, ← div_eq_mul_inv] at hcomp
    · rcases lt_trichotomy ‖η‖ R with hltR | heqR | hgtR
      · have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by linarith [hε_lt n])
        have hmd : HasDerivAt (μ n) (deriv (μ n) ‖η‖) ‖η‖ :=
          ((hμc n).differentiable (by simp) ‖η‖).hasDerivAt
        have hcomp : HasGradientAt (μ n ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖)
            (deriv (μ n) ‖η‖ • (‖η‖⁻¹ • η)) η :=
          _root_.HasDerivAt.comp_hasGradientAt hmd (hnorm_grad hη0)
        rwa [smul_smul, ← div_eq_mul_inv] at hcomp
      · have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (heqR ▸ hR.ne')
        have hmd : HasDerivAt (μ n) (deriv (μ n) ‖η‖) ‖η‖ :=
          ((hμc n).differentiable (by simp) ‖η‖).hasDerivAt
        have hcomp : HasGradientAt (μ n ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖)
            (deriv (μ n) ‖η‖ • (‖η‖⁻¹ • η)) η :=
          _root_.HasDerivAt.comp_hasGradientAt hmd (hnorm_grad hη0)
        rwa [smul_smul, ← div_eq_mul_inv] at hcomp
      · have hev : χ n =ᶠ[𝓝 η] fun _ ↦ (0 : ℝ) := by
          filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds
            (Ioi_mem_nhds hgtR)] with y hy
          exact hμR n ‖y‖ hy.le
        have hd0 : deriv (μ n) ‖η‖ = 0 := hμd0 n ‖η‖ fun h ↦ not_lt.mpr hgtR.le h.2
        rw [hd0, zero_div, zero_smul]
        exact (hasGradientAt_const η (0 : ℝ)).congr_of_eventuallyEq hev
  have hquot_cont : ∀ n : ℕ, Continuous fun η : EuclideanSpace ℝ (Fin N) ↦
      deriv (μ n) ‖η‖ / ‖η‖ := by
    intro n
    rw [continuous_iff_continuousAt]
    intro η
    rcases lt_or_ge ‖η‖ (R / 2) with hlt | hge
    · have hev : (fun y : EuclideanSpace ℝ (Fin N) ↦ deriv (μ n) ‖y‖ / ‖y‖) =ᶠ[𝓝 η] 0 := by
        filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)] with y hy
        rw [mem_preimage, mem_Iio] at hy
        have hd0 : deriv (μ n) ‖y‖ = 0 := hμd0 n ‖y‖ fun h ↦ by linarith [h.1, hε_lt n]
        simp [hd0]
      exact continuousAt_const.congr_of_eventuallyEq hev
    · have hη0 : ‖η‖ ≠ 0 := by linarith
      exact (((hμc n).continuous_deriv (by simp)).comp continuous_norm).continuousAt.div
        continuous_norm.continuousAt hη0
  have hid : ∀ n : ℕ,
      (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
          χ n η * (g (‖η‖ ^ 2) * Laplacian.laplacian f η)) =
        -(∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
            χ n η * ((2 * deriv g (‖η‖ ^ 2)) * inner ℝ (gradient f η) η)) -
          ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
            g (‖η‖ ^ 2) * (deriv (μ n) ‖η‖ / ‖η‖) * inner ℝ (gradient f η) η := by
    intro n
    let v : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ χ n η * φ η
    have hv_cd : ContDiff ℝ 1 v := (hχ_cd n).mul hφ_cd
    have hv_supp : HasCompactSupport v := (hχ_supp n).mul_right
    have hgreen := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
      hf hv_cd hv_supp
    have hv_grad : ∀ η, gradient v η =
        (χ n η * (2 * deriv g (‖η‖ ^ 2)) + φ η * (deriv (μ n) ‖η‖ / ‖η‖)) • η := by
      intro η
      have h1fd := (hasGradientAt_iff_hasFDerivAt.mp (hχ_grad n η))
      have h2fd := (hasGradientAt_iff_hasFDerivAt.mp (hφ_grad η))
      have hmul_grad : HasGradientAt v
          (χ n η • ((2 * deriv g (‖η‖ ^ 2)) • η) + φ η • ((deriv (μ n) ‖η‖ / ‖η‖) • η)) η := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine (h1fd.mul h2fd).congr_fderiv ?_
        ext w
        simp [add_comm, mul_comm]
      rw [hmul_grad.gradient, smul_smul, smul_smul, ← add_smul]
    have hsupp_ball : ∀ (F : EuclideanSpace ℝ (Fin N) → ℝ),
        (∀ η, R ≤ ‖η‖ → F η = 0) →
        ∫ η, F η = ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, F η := by
      intro F hF0
      rw [← integral_indicator measurableSet_ball]
      congr 1; ext η
      by_cases hη : η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
      · rw [indicator_of_mem hη]
      · rw [indicator_of_notMem hη]
        rw [mem_ball, dist_zero_right, not_lt] at hη
        exact hF0 η hη
    have h1 : ∫ η, inner ℝ (gradient f η) (gradient v η) =
        (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
            χ n η * ((2 * deriv g (‖η‖ ^ 2)) * inner ℝ (gradient f η) η)) +
          ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
            g (‖η‖ ^ 2) * (deriv (μ n) ‖η‖ / ‖η‖) * inner ℝ (gradient f η) η := by
      have heq_fn : (fun η ↦ inner ℝ (gradient f η) (gradient v η)) =
          fun η ↦
            χ n η * ((2 * deriv g (‖η‖ ^ 2)) * inner ℝ (gradient f η) η) +
              g (‖η‖ ^ 2) * (deriv (μ n) ‖η‖ / ‖η‖) * inner ℝ (gradient f η) η := by
        ext η
        rw [hv_grad, inner_smul_right, add_mul]
        dsimp [φ]; ring
      have hint_a : IntegrableOn
          (fun η ↦ χ n η * ((2 * deriv g (‖η‖ ^ 2)) * inner ℝ (gradient f η) η))
          (Metric.ball 0 R) volume :=
        ((((hμc n).continuous.comp continuous_norm).mul
          ((continuous_const.mul (hdg_cont.comp (continuous_norm.pow 2))).mul
            (hgrad_f_cont.inner continuous_id))).continuousOn.integrableOn_compact
              (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
      have hint_b : IntegrableOn
          (fun η ↦ g (‖η‖ ^ 2) * (deriv (μ n) ‖η‖ / ‖η‖) * inner ℝ (gradient f η) η)
          (Metric.ball 0 R) volume :=
        ((((hg.continuous.comp (continuous_norm.pow 2)).mul (hquot_cont n)).mul
          (hgrad_f_cont.inner continuous_id)).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
      have hvanish : ∀ η : EuclideanSpace ℝ (Fin N), R ≤ ‖η‖ →
          χ n η * ((2 * deriv g (‖η‖ ^ 2)) * inner ℝ (gradient f η) η) +
            g (‖η‖ ^ 2) * (deriv (μ n) ‖η‖ / ‖η‖) * inner ℝ (gradient f η) η = 0 := by
        intro η hη
        have h1' : χ n η = 0 := hμR n ‖η‖ hη
        have h2' : deriv (μ n) ‖η‖ = 0 := hμd0 n ‖η‖ fun h ↦ not_lt.mpr hη h.2
        simp [h1', h2']
      rw [heq_fn, hsupp_ball _ hvanish]
      exact integral_add hint_a hint_b
    have h2 : ∫ η, v η * Laplacian.laplacian f η =
        ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
          χ n η * (g (‖η‖ ^ 2) * Laplacian.laplacian f η) := by
      have heq_fn : (fun η ↦ v η * Laplacian.laplacian f η) =
          fun η ↦ χ n η * (g (‖η‖ ^ 2) * Laplacian.laplacian f η) := by
        ext η; dsimp [v, φ]; ring
      have hvanish2 : ∀ η : EuclideanSpace ℝ (Fin N), R ≤ ‖η‖ →
          χ n η * (g (‖η‖ ^ 2) * Laplacian.laplacian f η) = 0 := fun η hη ↦ by
        simp [χ, hμR n ‖η‖ hη]
      rw [heq_fn, hsupp_ball _ hvanish2]
    rw [h1, h2] at hgreen
    linarith
  have hlim1 : Tendsto
      (fun n : ℕ ↦ ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        χ n η * (g (‖η‖ ^ 2) * Laplacian.laplacian f η))
      atTop
      (𝓝 (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        g (‖η‖ ^ 2) * Laplacian.laplacian f η)) := by
    have hbound1 : IntegrableOn (fun η ↦ |g (‖η‖ ^ 2) * Laplacian.laplacian f η|)
        (Metric.ball 0 R) volume :=
      ((((hg.continuous.comp (continuous_norm.pow 2)).mul
        hlap_f_cont).abs).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    refine tendsto_integral_of_dominated_convergence
      (fun η ↦ |g (‖η‖ ^ 2) * Laplacian.laplacian f η|)
      (fun n ↦ ((((hμc n).continuous.comp continuous_norm).mul
        ((hg.continuous.comp (continuous_norm.pow 2)).mul
          hlap_f_cont)).aestronglyMeasurable).restrict)
      hbound1
      (fun n ↦ Filter.eventually_of_mem (ae_restrict_mem measurableSet_ball) fun η _ ↦ ?_)
      (Filter.eventually_of_mem (ae_restrict_mem measurableSet_ball) fun η hη ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ0 n ‖η‖)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hμle1 n ‖η‖)
    · have hη' : ‖η‖ < R := by simpa [mem_ball, dist_zero_right] using hη
      have ht : Tendsto ε atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht (R - ‖η‖) (sub_pos.mpr hη')
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
      have hdist := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at hdist
      have h1 : χ n η = 1 := hμ1 n ‖η‖ (by linarith)
      rw [h1, one_mul]
  have hlim2 : Tendsto
      (fun n : ℕ ↦ ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        χ n η * ((2 * deriv g (‖η‖ ^ 2)) * inner ℝ (gradient f η) η))
      atTop
      (𝓝 (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        (2 * deriv g (‖η‖ ^ 2)) * inner ℝ (gradient f η) η)) := by
    have hbound2 : IntegrableOn
        (fun η ↦ |(2 * deriv g (‖η‖ ^ 2)) * inner ℝ (gradient f η) η|)
        (Metric.ball 0 R) volume :=
      ((((continuous_const.mul (hdg_cont.comp (continuous_norm.pow 2))).mul
        (hgrad_f_cont.inner continuous_id)).abs).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    refine tendsto_integral_of_dominated_convergence
      (fun η ↦ |(2 * deriv g (‖η‖ ^ 2)) * inner ℝ (gradient f η) η|)
      (fun n ↦ (((((hμc n).continuous.comp continuous_norm).mul
        ((continuous_const.mul (hdg_cont.comp (continuous_norm.pow 2))).mul
          (hgrad_f_cont.inner continuous_id))).aestronglyMeasurable).restrict))
      hbound2
      (fun n ↦ Filter.eventually_of_mem (ae_restrict_mem measurableSet_ball) fun η _ ↦ ?_)
      (Filter.eventually_of_mem (ae_restrict_mem measurableSet_ball) fun η hη ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ0 n ‖η‖)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hμle1 n ‖η‖)
    · have hη' : ‖η‖ < R := by simpa [mem_ball, dist_zero_right] using hη
      have ht : Tendsto ε atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht (R - ‖η‖) (sub_pos.mpr hη')
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
      have hdist := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at hdist
      have h1 : χ n η = 1 := hμ1 n ‖η‖ (by linarith)
      rw [h1, one_mul]
  let Cerr : ℝ := (2 * R * Cg) * (4 / R) * (Bf * R)
  have hCerr_nonneg : 0 ≤ Cerr := by dsimp [Cerr]; positivity
  have hlim3 : Tendsto
      (fun n : ℕ ↦ ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        g (‖η‖ ^ 2) * (deriv (μ n) ‖η‖ / ‖η‖) * inner ℝ (gradient f η) η)
      atTop (𝓝 0) := by
    have h0 : (∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, (0 : ℝ)) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Cerr)
      (fun n ↦ (((((hg.continuous.comp (continuous_norm.pow 2)).mul (hquot_cont n)).mul
        (hgrad_f_cont.inner continuous_id)).aestronglyMeasurable).restrict))
      (((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin N) ↦
          Cerr).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall)
      (fun n ↦ Filter.eventually_of_mem (ae_restrict_mem measurableSet_ball) fun η hη ↦ ?_)
      (Filter.eventually_of_mem (ae_restrict_mem measurableSet_ball) fun η hη ↦ ?_)
    · have hη' : ‖η‖ < R := by simpa [mem_ball, dist_zero_right] using hη
      by_cases hmem : ‖η‖ ∈ Ioo (R - ε n) R
      · have hg_lip : |g (‖η‖ ^ 2)| ≤ 2 * R * Cg * ε n := by
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := g) (f' := deriv g) (s := Icc (0 : ℝ) (R ^ 2))
            (fun x _ ↦ ((hg.differentiable one_ne_zero x).hasDerivAt).hasDerivWithinAt)
            (fun x hx ↦ hCg x hx) (convex_Icc 0 (R ^ 2))
            ⟨sq_nonneg R, le_rfl⟩
            ⟨sq_nonneg ‖η‖, by nlinarith [norm_nonneg η, hη']⟩
          rw [hgR, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
          have habs_diff : |‖η‖ ^ 2 - R ^ 2| = (R + ‖η‖) * (R - ‖η‖) := by
            rw [abs_of_nonpos (by nlinarith [norm_nonneg η, hη'])]
            ring
          rw [habs_diff] at hmvt
          calc |g (‖η‖ ^ 2)| ≤ Cg * ((R + ‖η‖) * (R - ‖η‖)) := hmvt
            _ ≤ Cg * ((2 * R) * ε n) := by
                gcongr
                · linarith
                · linarith [hmem.1]
            _ = 2 * R * Cg * ε n := by ring
        have hd_raw : |deriv (μ n) ‖η‖ / ‖η‖| ≤ (4 / R) * (1 / ε n) := by
          have hnorm_ge : R / 2 ≤ ‖η‖ := by linarith [hmem.1, hε_lt n]
          have hnorm_pos : 0 < ‖η‖ := by linarith
          rw [abs_div, abs_of_pos hnorm_pos]
          calc |deriv (μ n) ‖η‖| / ‖η‖ ≤ (2 / ε n) / (R / 2) :=
                div_le_div₀ (by positivity) (hμd n ‖η‖) (by positivity) hnorm_ge
            _ = (4 / R) * (1 / ε n) := by ring
        have hinner_le : |inner ℝ (gradient f η) η| ≤ Bf * R := by
          calc |inner ℝ (gradient f η) η| ≤ ‖gradient f η‖ * ‖η‖ := abs_real_inner_le_norm _ _
            _ ≤ Bf * R := mul_le_mul (hBf η (ball_subset_closedBall hη)) hη'.le
                (norm_nonneg η) hBf0
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |g (‖η‖ ^ 2)| * |deriv (μ n) ‖η‖ / ‖η‖| * |inner ℝ (gradient f η) η|
            ≤ (2 * R * Cg * ε n) * ((4 / R) * (1 / ε n)) * (Bf * R) := by
              gcongr
          _ = Cerr := by
              have hε_ne : ε n ≠ 0 := (hε_pos n).ne'
              dsimp [Cerr]; field_simp
      · have hd0 : deriv (μ n) ‖η‖ = 0 := hμd0 n ‖η‖ hmem
        simp [hd0, hCerr_nonneg]
    · have hη' : ‖η‖ < R := by simpa [mem_ball, dist_zero_right] using hη
      have ht : Tendsto ε atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht (R - ‖η‖) (sub_pos.mpr hη')
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
      have hdist := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at hdist
      have hd0 : deriv (μ n) ‖η‖ = 0 := hμd0 n ‖η‖ fun h ↦ by linarith [h.1]
      simp [hd0]
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦
        -(∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
            χ n η * ((2 * deriv g (‖η‖ ^ 2)) * inner ℝ (gradient f η) η)) -
          ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
            g (‖η‖ ^ 2) * (deriv (μ n) ‖η‖ / ‖η‖) * inner ℝ (gradient f η) η)
      atTop
      (𝓝 (-(∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        (2 * deriv g (‖η‖ ^ 2)) * inner ℝ (gradient f η) η) - 0)) :=
    hlim2.neg.sub hlim3
  have hlim1' : Tendsto
      (fun n : ℕ ↦
        -(∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
            χ n η * ((2 * deriv g (‖η‖ ^ 2)) * inner ℝ (gradient f η) η)) -
          ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
            g (‖η‖ ^ 2) * (deriv (μ n) ‖η‖ / ‖η‖) * inner ℝ (gradient f η) η)
      atTop
      (𝓝 (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        g (‖η‖ ^ 2) * Laplacian.laplacian f η)) := by
    simpa only [hid] using hlim1
  simpa using tendsto_nhds_unique hlim1' hlim_rhs

theorem setIntegral_ball_smul {N : ℕ} {R : ℝ} (hR : 0 < R)
    (g : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, g η =
      R ^ N * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, g (R • y) := by
  have heq_set : (fun y : EuclideanSpace ℝ (Fin N) ↦ R • y) ⁻¹'
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R =
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    ext y
    simp [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
      mul_lt_iff_lt_one_right hR]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have hind : ∀ y : EuclideanSpace ℝ (Fin N),
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1).indicator (fun z ↦ g (R • z)) y =
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R).indicator g) (R • y) := by
    intro y
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
    · have hyR : R • y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R := by
        rw [← heq_set] at hy; exact hy
      simp [hy, hyR]
    · have hyR : R • y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R := by
        rw [← heq_set] at hy; exact hy
      simp [hy, hyR]
  simp_rw [hind]
  rw [Measure.integral_comp_smul_of_nonneg (μ := volume)
    ((Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R).indicator g) R (hR := hR.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero N hR.ne'), one_mul]

theorem integral_div_radial_eq_zero {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {H : EuclideanSpace ℝ (Fin N) → ℝ} (hH : ContDiff ℝ 1 H)
    (hHR : ∀ η : EuclideanSpace ℝ (Fin N), ‖η‖ = R → H η = 0) :
    ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
      ((N : ℝ) * H η + inner ℝ (gradient H η) η) = 0 := by
  have hgrad_cont : Continuous (gradient H) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp (hH.continuous_fderiv one_ne_zero)
  obtain ⟨CH, hCH⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).exists_bound_of_continuousOn
      (hH.continuous_fderiv one_ne_zero).continuousOn
  have hCH0 : 0 ≤ CH :=
    (norm_nonneg (fderiv ℝ H 0)).trans (hCH 0 (mem_closedBall_self hR.le))
  let ε : ℕ → ℝ := fun n ↦ (R / 3) / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_lt : ∀ n, ε n < R / 2 := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : ε n ≤ R / 3 := div_le_self (by positivity) hn1
    linarith
  obtain ⟨μ, hμc, hμ0, hμle1, hμR, hμ1, hμd, hμd0⟩ := radialCutoffSeq hR
  have hid : ∀ n : ℕ,
      (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
          μ n ‖η‖ * ((N : ℝ) * H η + inner ℝ (gradient H η) η)) =
        -∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
          (‖η‖ * deriv (μ n) ‖η‖) * H η := by
    intro n
    have hibp := radial_ball_ibp hN hR hH ((hμc n).of_le (by simp)) (hμR n R le_rfl)
    have hint_a : IntegrableOn (fun η ↦ μ n ‖η‖ * inner ℝ (gradient H η) η)
        (Metric.ball 0 R) volume :=
      ((((hμc n).continuous.comp continuous_norm).mul
        (hgrad_cont.inner continuous_id)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hint_b : IntegrableOn (fun η ↦ ((N : ℝ) * μ n ‖η‖) * H η)
        (Metric.ball 0 R) volume :=
      (((continuous_const.mul ((hμc n).continuous.comp continuous_norm)).mul
        hH.continuous).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hint_c : IntegrableOn (fun η ↦ (‖η‖ * deriv (μ n) ‖η‖) * H η)
        (Metric.ball 0 R) volume :=
      (((continuous_norm.mul (((hμc n).continuous_deriv (by simp)).comp continuous_norm)).mul
        hH.continuous).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hsum :
        (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
            μ n ‖η‖ * ((N : ℝ) * H η + inner ℝ (gradient H η) η)) +
          ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
            (‖η‖ * deriv (μ n) ‖η‖) * H η = 0 := by
      have heq1 : (fun η ↦ μ n ‖η‖ * ((N : ℝ) * H η + inner ℝ (gradient H η) η)) =
          fun η ↦ μ n ‖η‖ * inner ℝ (gradient H η) η + ((N : ℝ) * μ n ‖η‖) * H η := by
        ext η; ring
      rw [heq1, integral_add hint_a hint_b, hibp]
      have heq2 : (fun η ↦ ((N : ℝ) * μ n ‖η‖ + ‖η‖ * deriv (μ n) ‖η‖) * H η) =
          fun η ↦ ((N : ℝ) * μ n ‖η‖) * H η + (‖η‖ * deriv (μ n) ‖η‖) * H η := by
        ext η; ring
      rw [heq2, integral_add hint_b hint_c]
      ring
    linarith
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦ ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        μ n ‖η‖ * ((N : ℝ) * H η + inner ℝ (gradient H η) η))
      atTop
      (𝓝 (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        ((N : ℝ) * H η + inner ℝ (gradient H η) η))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun η ↦ |(N : ℝ) * H η + inner ℝ (gradient H η) η|)
      (fun n ↦ ((((hμc n).continuous.comp continuous_norm).mul
        ((continuous_const.mul hH.continuous).add
          (hgrad_cont.inner continuous_id))).aestronglyMeasurable).restrict)
      ((((continuous_const.mul hH.continuous).add
        (hgrad_cont.inner continuous_id)).norm.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall)
      (fun n ↦ Filter.eventually_of_mem (ae_restrict_mem measurableSet_ball) fun η _ ↦ ?_)
      (Filter.eventually_of_mem (ae_restrict_mem measurableSet_ball) fun η hη ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ0 n ‖η‖)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hμle1 n ‖η‖)
    · have hη' : ‖η‖ < R := by simpa [mem_ball, dist_zero_right] using hη
      have ht : Tendsto ε atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht (R - ‖η‖) (sub_pos.mpr hη')
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
      have hdist := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at hdist
      rw [hμ1 n ‖η‖ (by linarith), one_mul]
  let Cerr : ℝ := 2 * R * CH
  have hCerr_nonneg : 0 ≤ Cerr := by dsimp [Cerr]; positivity
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ -∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        (‖η‖ * deriv (μ n) ‖η‖) * H η)
      atTop (𝓝 0) := by
    have h0 : (∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, (0 : ℝ)) = 0 := by simp
    have hlim_pos : Tendsto
        (fun n : ℕ ↦ ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
          (‖η‖ * deriv (μ n) ‖η‖) * H η)
        atTop (𝓝 0) := by
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ Cerr)
        (fun n ↦ (((continuous_norm.mul
          (((hμc n).continuous_deriv (by simp)).comp continuous_norm)).mul
            hH.continuous).aestronglyMeasurable).restrict)
        (((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin N) ↦
            Cerr).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall)
        (fun n ↦ Filter.eventually_of_mem (ae_restrict_mem measurableSet_ball) fun η hη ↦ ?_)
        (Filter.eventually_of_mem (ae_restrict_mem measurableSet_ball) fun η hη ↦ ?_)
      · have hη' : ‖η‖ < R := by simpa [mem_ball, dist_zero_right] using hη
        by_cases hmem : ‖η‖ ∈ Ioo (R - ε n) R
        · have hnorm_pos : 0 < ‖η‖ := by linarith [hmem.1, hε_lt n]
          let η₀ : EuclideanSpace ℝ (Fin N) := (R / ‖η‖) • η
          have hη₀_norm : ‖η₀‖ = R := by
            dsimp [η₀]
            rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hnorm_pos.ne']
          have hdiff_norm : ‖η - η₀‖ = R - ‖η‖ := by
            have heq : η - η₀ = (1 - R / ‖η‖) • η := by
              dsimp [η₀]; rw [sub_smul, one_smul]
            rw [heq, norm_smul, Real.norm_of_nonpos (by
              have : 1 ≤ R / ‖η‖ := (one_le_div hnorm_pos).mpr hη'.le
              linarith), neg_sub, sub_mul, div_mul_cancel₀ _ hnorm_pos.ne', one_mul]
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun s : ℝ ↦ H (η₀ + s • (η - η₀)))
            (f' := fun s : ℝ ↦ fderiv ℝ H (η₀ + s • (η - η₀)) (η - η₀))
            (s := Icc (0 : ℝ) 1)
            (fun s _ ↦ by
              have h1 := (hH.differentiable one_ne_zero (η₀ + s • (η - η₀))).hasFDerivAt
              have h2 : HasDerivAt (fun x : ℝ ↦ η₀ + x • (η - η₀)) (η - η₀) s := by
                simpa using ((hasDerivAt_id s).smul_const (η - η₀)).const_add η₀
              exact (h1.comp_hasDerivAt s h2).hasDerivWithinAt)
            (fun s hs ↦ by
              have hconv : η₀ + s • (η - η₀) ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R := by
                rw [mem_closedBall, dist_zero_right]
                calc ‖η₀ + s • (η - η₀)‖ = ‖(1 - s) • η₀ + s • η‖ := by
                      congr 1; module
                  _ ≤ ‖(1 - s) • η₀‖ + ‖s • η‖ := norm_add_le _ _
                  _ = (1 - s) * R + s * ‖η‖ := by
                      rw [norm_smul, hη₀_norm, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
                        Real.norm_of_nonneg hs.1]
                  _ ≤ (1 - s) * R + s * R := by gcongr; exact hs.1
                  _ = R := by ring
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hCH _ hconv) (norm_nonneg _)))
            (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
          simp only [zero_smul, add_zero, one_smul, add_sub_cancel, hHR η₀ hη₀_norm, sub_zero,
            Real.norm_eq_abs, abs_one, mul_one] at hmvt
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hnorm_pos]
          calc ‖η‖ * |deriv (μ n) ‖η‖| * |H η|
              ≤ R * (2 / ε n) * (CH * ε n) := by
                have hH_le : |H η| ≤ CH * ε n := hmvt.trans (by
                  rw [hdiff_norm]
                  exact mul_le_mul_of_nonneg_left (by linarith [hmem.1]) hCH0)
                gcongr
                exact hμd n ‖η‖
            _ = Cerr := by
                have hε_ne : ε n ≠ 0 := (hε_pos n).ne'
                dsimp [Cerr]; field_simp
        · have hd0 : deriv (μ n) ‖η‖ = 0 := hμd0 n ‖η‖ hmem
          simp [hd0, hCerr_nonneg]
      · have hη' : ‖η‖ < R := by simpa [mem_ball, dist_zero_right] using hη
        have ht : Tendsto ε atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht (R - ‖η‖) (sub_pos.mpr hη')
        refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
        have hdist := hN₀ n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at hdist
        have hd0 : deriv (μ n) ‖η‖ = 0 := hμd0 n ‖η‖ fun h ↦ by linarith [h.1]
        simp [hd0]
    simpa only [neg_zero] using hlim_pos.neg
  have hlim_lhs' : Tendsto
      (fun n : ℕ ↦ -∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        (‖η‖ * deriv (μ n) ‖η‖) * H η)
      atTop
      (𝓝 (∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        ((N : ℝ) * H η + inner ℝ (gradient H η) η))) := by
    simpa only [hid] using hlim_lhs
  exact tendsto_nhds_unique hlim_lhs' hlim_rhs

theorem zero_mem_closure_piniWatsonBall_one {N : ℕ} (hN : 1 ≤ N) :
    (0 : SpaceTime N) ∈ closure (piniWatsonBall 0 1) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min (1 / 2) (ε / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hε)
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_ltε : t < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  refine ⟨((0 : EuclideanSpace ℝ (Fin N)), -t), ?_, ?_⟩
  · rw [mem_piniWatsonBall_iff_geom hN zero_lt_one]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_sub, neg_neg]
    have hlog : 0 < Real.log (1 / t) := Real.log_pos ((one_lt_div ht_pos).mpr ht_lt1)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
    exact ⟨ht_pos, ht_lt1, by positivity⟩
  · rw [Prod.dist_eq, Real.dist_eq]
    simp only [Prod.fst_zero, dist_self, Prod.snd_zero, zero_sub, abs_neg, abs_of_pos ht_pos]
    exact max_lt hε ht_ltε

end Papers.arxiv_2106_10475

end

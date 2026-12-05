module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guo-Dong Hong, Chun-Yen Shen, "The Group
   Action Method and Radial Projection", arXiv:2111.12327, https://arxiv.org/abs/2111.12327.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12327.PlanarRadialSlice

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Formalization Notes Counterexamples for `arXiv:2111.12327`

Explicit counterexamples demonstrating four discrepancies in Guo-Dong Hong and Chun-Yen Shen,
*The Group Action Method and Radial Projection* (`arXiv:2111.12327`, Section 3; see
`README.md#formalization-notes`).

- `erratum_prop_3_1_real_square_and_reflection`: `main.tex:402-406, 508`
- `erratum_remark_3_2_coord_sum_ratio`: `main.tex:521-528`
- `erratum_remark_3_3_gaussian_vanishing`, `erratum_line_592_missing_t`:
  `main.tex:532-561, 592, 595-600`
- `erratum_holder_young_subunity`, `erratum_line_824_ray_ibp`: `main.tex:795-809, 824-829`
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2111_12327

section Helpers

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def gaussianSchwartz : 𝓢(E2, ℝ) :=
  (SchwartzMap.gaussian (V := E2) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)).postcompCLM
    Complex.reCLM

private lemma gaussianSchwartz_apply (x : E2) :
    gaussianSchwartz x = Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  dsimp only [gaussianSchwartz]
  rw [SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply, neg_mul,
    show -((Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.reCLM_apply, Complex.ofReal_re]

private noncomputable def shiftBumpSchwartz (c : E2) (rIn rOut : ℝ)
    (hrIn : 0 < rIn) (hrOut : rIn < rOut) : 𝓢(E2, ℝ) :=
  let b : ContDiffBump (0 : E2) := ⟨rIn, rOut, hrIn, hrOut⟩
  have hsupp : HasCompactSupport (fun y ↦ b (y - c)) :=
    (isCompact_closedBall c rOut).of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy ↦ by
        rw [Function.mem_support] at hy; rw [mem_closedBall, dist_eq_norm]; by_contra! hgt
        exact hy (b.zero_of_le_dist (by simpa [dist_eq_norm] using hgt.le))) isClosed_closedBall)
  hsupp.toSchwartzMap (b.contDiff.comp (contDiff_id.sub contDiff_const))

private lemma shiftBumpSchwartz_apply (c : E2) {rIn rOut : ℝ} (h1 : 0 < rIn) (h2 : rIn < rOut)
    (y : E2) : shiftBumpSchwartz c rIn rOut h1 h2 y =
      (⟨rIn, rOut, h1, h2⟩ : ContDiffBump (0 : E2)) (y - c) := rfl

private lemma shiftBumpSchwartz_nonneg (c : E2) {rIn rOut : ℝ} (h1 : 0 < rIn) (h2 : rIn < rOut)
    (y : E2) : 0 ≤ shiftBumpSchwartz c rIn rOut h1 h2 y := ContDiffBump.nonneg _

private lemma shiftBumpSchwartz_zero_of_le (c : E2) {rIn rOut : ℝ} (h1 : 0 < rIn) (h2 : rIn < rOut)
    {y : E2} (hy : rOut ≤ ‖y - c‖) : shiftBumpSchwartz c rIn rOut h1 h2 y = 0 :=
  ContDiffBump.zero_of_le_dist _ (by simpa [dist_eq_norm] using hy)

private lemma integral_pos_of_continuous_nonneg {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure] {f : X → ℝ}
    (hc : Continuous f) (hnn : ∀ x, 0 ≤ f x) (hi : Integrable f μ) {x₀ : X} (hx : 0 < f x₀) :
    0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg hnn hi]
  exact (isOpen_compl_singleton.preimage hc).measure_pos μ ⟨x₀, hx.ne'⟩

private lemma setIntegral_Ioi_pos_of_continuous_nonneg {f : ℝ → ℝ} (hc : Continuous f)
    (hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t) (hi : IntegrableOn f (Ioi 0)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hft₀ : 0 < f t₀) : 0 < ∫ t in Ioi (0 : ℝ), f t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hnn)) hi]
  exact ((isOpen_compl_singleton.preimage hc).inter isOpen_Ioi).measure_pos volume
    ⟨t₀, hft₀.ne', ht₀⟩

private lemma setIntegral_Ioi_eq_interval_of_support {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ t : ℝ, R < t → f t = 0) : ∫ t in Ioi (0 : ℝ), f t = ∫ t in (0 : ℝ)..R, f t := by
  rw [← integral_indicator measurableSet_Ioi,
    show (Ioi (0 : ℝ)).indicator f = (Ioc (0 : ℝ) R).indicator f from funext fun t ↦ by
      by_cases ht : 0 < t
      · by_cases htR : t ≤ R
        · simp only [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
            Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) R from ⟨ht, htR⟩)]
        · simp only [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
            Set.indicator_of_notMem (show t ∉ Ioc (0 : ℝ) R from fun h ↦ htR h.2)]
          exact hsupp t (lt_of_not_ge htR)
      · simp only [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
          Set.indicator_of_notMem (show t ∉ Ioc (0 : ℝ) R from fun h ↦ ht h.1)],
    integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hR]

private lemma ray_integrableOn_of_support (g : 𝓢(E2, ℝ)) {R : ℝ}
    (hsupp : ∀ y : E2, R ≤ ‖y‖ → g y = 0) (ω : sphere (0 : E2) 1) :
    IntegrableOn (fun t : ℝ ↦ g (0 - t • (ω : E2))) (Ioi 0) ∧
    IntegrableOn (fun t : ℝ ↦ g (0 - t • (ω : E2)) * t) (Ioi 0) := by
  have hω : ‖(ω : E2)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hcomp : HasCompactSupport (fun t : ℝ ↦ g (0 - t • (ω : E2))) :=
    (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun t ht ↦ by
        rw [Function.mem_support] at ht; by_contra hnot
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        refine ht (hsupp _ ?_)
        rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, hω, mul_one]
        rcases hnot with hlt | hgt <;> linarith [neg_le_abs t, le_abs_self t]) isClosed_Icc)
  have hcont : Continuous (fun t : ℝ ↦ g (0 - t • (ω : E2))) := by fun_prop
  exact ⟨(hcont.integrable_of_hasCompactSupport hcomp).integrableOn,
    ((hcont.mul continuous_id).integrable_of_hasCompactSupport hcomp.mul_right).integrableOn⟩

private lemma continuous_radialRadonTransform_of_support (g : 𝓢(E2, ℝ)) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ y : E2, R ≤ ‖y‖ → g y = 0) :
    Continuous (fun ω : sphere (0 : E2) 1 ↦ radialRadonTransform g 0 ω) := by
  have heq : (fun ω : sphere (0 : E2) 1 ↦ radialRadonTransform g 0 ω) =
      fun ω : sphere (0 : E2) 1 ↦ ∫ t in (0 : ℝ)..R, g (0 - t • (ω : E2)) * t := by
    ext ω; rw [radialRadonTransform_def]; simp only [Nat.reduceSub, pow_one]
    refine setIntegral_Ioi_eq_interval_of_support hR fun t hgt ↦ ?_
    rw [hsupp _ (by rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (hR.trans hgt.le),
      mem_sphere_zero_iff_norm.mp ω.2, mul_one]; exact hgt.le), zero_mul]
  rw [heq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (ω : sphere (0 : E2) 1) (t : ℝ) ↦ g (0 - t • (ω : E2)) * t) (by fun_prop) 0 R

private lemma integral_radialRadonTransform_sq_pos_of_support (g : 𝓢(E2, ℝ)) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ y : E2, R ≤ ‖y‖ → g y = 0) (ω₀ : sphere (0 : E2) 1)
    (hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g (0 - t • (ω₀ : E2))) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hgt₀ : 0 < g (0 - t₀ • (ω₀ : E2))) :
    0 < ∫ ω : sphere (0 : E2) 1, (radialRadonTransform g 0 ω) ^ 2 ∂volume.toSphere := by
  have hcont : Continuous (fun ω : sphere (0 : E2) 1 ↦ (radialRadonTransform g 0 ω) ^ 2) :=
    (continuous_radialRadonTransform_of_support g hR hsupp).pow 2
  have hray_pos : 0 < radialRadonTransform g 0 ω₀ := by
    rw [radialRadonTransform_def]; simp only [Nat.reduceSub, pow_one]
    exact setIntegral_Ioi_pos_of_continuous_nonneg (by fun_prop)
      (fun t ht ↦ mul_nonneg (hnonneg t ht) (Set.mem_Ioi.mp ht).le)
      (ray_integrableOn_of_support g hsupp ω₀).2 ht₀ (mul_pos hgt₀ ht₀)
  exact integral_pos_of_continuous_nonneg hcont (fun _ ↦ sq_nonneg _)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (sq_pos_of_pos hray_pos)

private lemma fourier_ofReal_neg_of_odd {h : E2 → ℝ} (hodd : ∀ y : E2, h (-y) = -h y) (ξ : E2) :
    𝓕 (fun y : E2 ↦ (h y : ℂ)) (-ξ) = -𝓕 (fun y : E2 ↦ (h y : ℂ)) ξ := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_neg, ← integral_neg_eq_self]
  congr 1 with y; simp [inner_neg_left, inner_neg_right, smul_eq_mul, hodd y]

private lemma fourier_ofReal_re_eq_zero_of_odd {h : E2 → ℝ} (hint : Integrable h)
    (hodd : ∀ y : E2, h (-y) = -h y) (ξ : E2) : (𝓕 (fun y : E2 ↦ (h y : ℂ)) ξ).re = 0 := by
  have hintℂ : Integrable (fun y : E2 ↦
      Complex.exp ((↑(-2 * Real.pi * ⟪y, ξ⟫) * Complex.I)) * (h y : ℂ)) :=
    hint.norm.mono' (by fun_prop) (ae_of_all _ fun y ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
  rw [Real.fourier_eq']; simp_rw [smul_eq_mul]; rw [← RCLike.re_to_complex, ← integral_re hintℂ]
  have heven : ∫ y : E2, RCLike.re
      (Complex.exp ((↑(-2 * Real.pi * ⟪y, ξ⟫) * Complex.I)) * (h y : ℂ)) =
      -∫ y : E2, RCLike.re
      (Complex.exp ((↑(-2 * Real.pi * ⟪y, ξ⟫) * Complex.I)) * (h y : ℂ)) := by
    rw [← integral_neg]; nth_rw 1 [← integral_neg_eq_self]; congr 1 with y
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, inner_neg_left, hodd y, mul_neg,
      Real.cos_neg]
  linarith

private lemma lineIntegrable_schwartz (F : 𝓢(E2, ℂ)) (ω : sphere (0 : E2) 1) :
    Integrable (fun t : ℝ ↦ F (t • (ω : E2))) := by
  have hanti : AntilipschitzWith 1 (fun t : ℝ ↦ t • (ω : E2)) := fun t₁ t₂ ↦ by
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
      ← sub_smul, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
  exact (SchwartzMap.compCLMOfAntilipschitz ℝ
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (ω : E2)).hasTemperateGrowth hanti F).integrable

private noncomputable def coordSchwartz (g : 𝓢(E2, ℝ)) (j : Fin 2) : 𝓢(E2, ℝ) :=
  let hanti : AntilipschitzWith 1 (fun y : E2 ↦ (0 : E2) - y) := fun y₁ y₂ ↦ by
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      show (0 - y₁) - (0 - y₂) = -(y₁ - y₂) by abel, norm_neg]
  SchwartzMap.smulLeftCLM ℝ (fun y : E2 ↦ y j) (SchwartzMap.compCLMOfAntilipschitz ℝ
    ((Function.HasTemperateGrowth.const 0).sub (ContinuousLinearMap.id ℝ E2).hasTemperateGrowth)
    hanti g)

private lemma coordSchwartz_apply (g : 𝓢(E2, ℝ)) (j : Fin 2) (y : E2) :
    coordSchwartz g j y = g (0 - y) * y j := by
  have hcoord : Function.HasTemperateGrowth (fun z : E2 ↦ z j) :=
    (EuclideanSpace.proj j).hasTemperateGrowth
  dsimp only [coordSchwartz]
  rw [SchwartzMap.smulLeftCLM_apply_apply hcoord, smul_eq_mul, mul_comm]; rfl

end Helpers

section ErratumProp31

/-- **Erratum 1 (`arXiv:2111.12327`, Proposition 3.1, `main.tex:402-406, 508`)**:
exhibits a smooth compactly supported odd `g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)` supported away from
`0` whose radial Radon transform squared has strictly positive spherical `L²` integral, while the
unnormed complex square in `main.tex:403-405` has nonpositive real part (and fails equality), and
the Fourier reflection `𝓕 (y ↦ g (-y) * ‖y‖) (-e₀) = 𝓕 (y ↦ g (-y) * ‖y‖) e₀` at `main.tex:508`
fails. -/
theorem erratum_prop_3_1_real_square_and_reflection :
    ∃ g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ),
      0 < ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (radialRadonTransform g 0 ω) ^ 2 ∂volume.toSphere ∧
      (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫ t in Ioi (0 : ℝ),
          𝓕 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((g (0 - y) * ‖y‖ : ℝ) : ℂ))
            (t • (ω : EuclideanSpace ℝ (Fin 2)))) ^ 2 ∂volume.toSphere).re ≤ 0 ∧
      ((∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (radialRadonTransform g 0 ω) ^ 2 ∂volume.toSphere : ℝ) : ℂ) ≠
        ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫ t in Ioi (0 : ℝ),
            𝓕 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((g (0 - y) * ‖y‖ : ℝ) : ℂ))
              (t • (ω : EuclideanSpace ℝ (Fin 2)))) ^ 2 ∂volume.toSphere ∧
      𝓕 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((g (0 - y) * ‖y‖ : ℝ) : ℂ))
          (-EuclideanSpace.single 0 1) ≠
        𝓕 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((g (0 - y) * ‖y‖ : ℝ) : ℂ))
          (EuclideanSpace.single 0 1) := by
  let e₀ : E2 := EuclideanSpace.single 0 1
  let c : E2 := (1 / 8 : ℝ) • e₀
  let bpos := shiftBumpSchwartz c (1 / 32) (1 / 16) (by norm_num) (by norm_num)
  let bneg := shiftBumpSchwartz (-c) (1 / 32) (1 / 16) (by norm_num) (by norm_num)
  let g : 𝓢(E2, ℝ) := bpos - bneg
  have hc_norm : ‖c‖ = 1 / 8 := by simp [c, norm_smul, e₀]
  have hbneg_eq : ∀ y : E2, bneg y = bpos (-y) := fun y ↦ by
    rw [shiftBumpSchwartz_apply, shiftBumpSchwartz_apply,
      show y - -c = -(-y - c) by abel, ContDiffBump.neg]
  have hg_odd : ∀ y : E2, g (-y) = -g y := fun y ↦ by
    change bpos (-y) - bneg (-y) = -(bpos y - bneg y)
    rw [hbneg_eq y, hbneg_eq (-y), neg_neg]; ring
  have hg_ball0 : ∀ y ∈ ball (0 : E2) (1 / 16), g y = 0 := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy
    have h1 : 1 / 16 ≤ ‖y - c‖ := by
      have := norm_le_norm_sub_add c y; rw [norm_sub_rev] at this; linarith
    have h2 : 1 / 16 ≤ ‖y - -c‖ := by
      have := norm_le_norm_sub_add (-c) y; rw [norm_neg, norm_sub_rev] at this; linarith
    change bpos y - bneg y = 0
    rw [shiftBumpSchwartz_zero_of_le _ _ _ h1, shiftBumpSchwartz_zero_of_le _ _ _ h2, sub_zero]
  have hg_supp : ∀ y : E2, 1 / 4 ≤ ‖y‖ → g y = 0 := fun y hy ↦ by
    change bpos y - bneg y = 0
    rw [shiftBumpSchwartz_zero_of_le _ _ _ (by linarith [norm_le_norm_sub_add y c]),
      shiftBumpSchwartz_zero_of_le _ _ _ (by linarith [norm_le_norm_sub_add y (-c), norm_neg c]),
      sub_zero]
  let hfun : E2 → ℝ := fun y ↦ g (0 - y) * ‖y‖
  have hh_odd : ∀ y : E2, hfun (-y) = -hfun y := fun y ↦ by
    simp only [hfun, zero_sub, neg_neg, norm_neg, hg_odd y, neg_mul]
  have hh_supp : HasCompactSupport hfun :=
    (isCompact_closedBall (0 : E2) (1 / 4)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy ↦ by
        rw [Function.mem_support] at hy; rw [mem_closedBall_zero_iff]; by_contra! hgt
        exact hy (by simp [hfun, hg_supp (-y) (by simpa [norm_neg] using hgt.le)]))
        isClosed_closedBall)
  have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) hfun := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y ∈ ball (0 : E2) (1 / 16)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (by filter_upwards [isOpen_ball.mem_nhds hy] with z hz
            simp [hfun, hg_ball0 (-z) (by simpa [mem_ball_zero_iff] using hz)])
    · have hy0 : y ≠ 0 := by rintro rfl; exact hy (mem_ball_self (by norm_num))
      exact ((g.smooth ⊤).contDiffAt.comp y (contDiffAt_const.sub contDiffAt_id)).mul
        (contDiffAt_norm ℝ hy0)
  let hSch : 𝓢(E2, ℝ) := hh_supp.toSchwartzMap hh_smooth
  let Fh : 𝓢(E2, ℂ) := 𝓕 (hSch.postcompCLM Complex.ofRealCLM)
  have hbneg_c : bneg c = 0 := shiftBumpSchwartz_zero_of_le _ _ _ (by
    rw [sub_neg_eq_add, ← two_smul ℝ c, norm_smul, Real.norm_of_nonneg (by norm_num), hc_norm]
    norm_num)
  have hLHS_pos :
      0 < ∫ ω : sphere (0 : E2) 1, (radialRadonTransform g 0 ω) ^ 2 ∂volume.toSphere := by
    let ω₀ : sphere (0 : E2) 1 := ⟨-e₀, by simp [e₀]⟩
    refine integral_radialRadonTransform_sq_pos_of_support g (by norm_num) hg_supp ω₀
      (fun t (ht : 0 < t) ↦ ?_) (t₀ := 1 / 8) (by norm_num) ?_
    · have h2 : 1 / 16 ≤ ‖0 - t • (ω₀ : E2) - -c‖ := by
        have h0 : (0 - t • (ω₀ : E2) - -c) 0 = t + 1 / 8 := by simp [ω₀, c, e₀]
        have hle := PiLp.norm_apply_le (0 - t • (ω₀ : E2) - -c) 0
        rw [h0, Real.norm_eq_abs] at hle; linarith [le_abs_self (t + 1 / 8)]
      change 0 ≤ bpos (0 - t • (ω₀ : E2)) - bneg (0 - t • (ω₀ : E2))
      rw [shiftBumpSchwartz_zero_of_le _ _ _ h2, sub_zero]; exact shiftBumpSchwartz_nonneg _ _ _ _
    · change 0 < bpos (0 - (1 / 8 : ℝ) • (ω₀ : E2)) - bneg (0 - (1 / 8 : ℝ) • (ω₀ : E2))
      rw [show 0 - (1 / 8 : ℝ) • (ω₀ : E2) = c by simp [ω₀, c, sub_neg_eq_add],
        show bpos c = 1 from ContDiffBump.one_of_mem_closedBall _ (by simp), hbneg_c]; norm_num
  have hFh_re : ∀ ξ : E2, (Fh ξ).re = 0 := fun ξ ↦
    fourier_ofReal_re_eq_zero_of_odd hSch.integrable hh_odd ξ
  have hRHS_re : (∫ ω : sphere (0 : E2) 1,
      (∫ t in Ioi (0 : ℝ), Fh (t • (ω : E2))) ^ 2 ∂volume.toSphere).re ≤ 0 := by
    have hsq_re : ∀ ω : sphere (0 : E2) 1,
        ((∫ t in Ioi (0 : ℝ), Fh (t • (ω : E2))) ^ 2).re ≤ 0 := fun ω ↦ by
      have hz : (∫ t in Ioi (0 : ℝ), Fh (t • (ω : E2))).re = 0 := by
        rw [← RCLike.re_to_complex, ← integral_re (lineIntegrable_schwartz Fh ω).integrableOn]
        simp [RCLike.re_to_complex, hFh_re]
      rw [sq, Complex.mul_re, hz]; nlinarith [sq_nonneg (∫ t in Ioi (0 : ℝ), Fh (t • (ω : E2))).im]
    obtain ⟨CF, _, hCF⟩ := Fh.decay 2 0
    let C₀ := max CF (SchwartzMap.seminorm ℝ 0 0 Fh)
    have hint_ω : Integrable (fun ω : sphere (0 : E2) 1 ↦
        (∫ t in Ioi (0 : ℝ), Fh (t • (ω : E2))) ^ 2) volume.toSphere := by
      have hcont_p : Continuous (Function.uncurry
          fun (ω : sphere (0 : E2) 1) (t : ℝ) ↦ Fh (t • (ω : E2))) :=
        Fh.continuous.comp (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
      have hmeas : AEStronglyMeasurable (fun ω : sphere (0 : E2) 1 ↦
          (∫ t in Ioi (0 : ℝ), Fh (t • (ω : E2))) ^ 2) volume.toSphere :=
        ((StronglyMeasurable.integral_prod_right hcont_p.stronglyMeasurable).pow
          2).aestronglyMeasurable
      refine (integrable_const (((C₀ + CF) * ∫ t : ℝ, (1 + t ^ 2)⁻¹) ^ 2)).mono'
        hmeas (ae_of_all _ fun ω ↦ ?_)
      rw [norm_pow]
      have hbd : ∀ t : ℝ, ‖Fh (t • (ω : E2))‖ ≤ (C₀ + CF) * (1 + t ^ 2)⁻¹ := fun t ↦ by
        have h0 := (Fh.norm_le_seminorm ℝ (t • (ω : E2))).trans (le_max_right CF _)
        have hdec := hCF (t • (ω : E2))
        rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_eq_abs,
          mem_sphere_zero_iff_norm.mp ω.2, mul_one, sq_abs] at hdec
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith [norm_nonneg (Fh (t • (ω : E2))), le_max_left CF (SchwartzMap.seminorm ℝ 0 0 Fh)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc ‖∫ t in Ioi (0 : ℝ), Fh (t • (ω : E2))‖
          ≤ ∫ t in Ioi (0 : ℝ), ‖Fh (t • (ω : E2))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, ‖Fh (t • (ω : E2))‖ := setIntegral_le_integral
            (lineIntegrable_schwartz Fh ω).norm (ae_of_all _ fun _ ↦ norm_nonneg _)
        _ ≤ ∫ t : ℝ, (C₀ + CF) * (1 + t ^ 2)⁻¹ := integral_mono
            (lineIntegrable_schwartz Fh ω).norm (integrable_inv_one_add_sq.const_mul _) hbd
        _ = (C₀ + CF) * ∫ t : ℝ, (1 + t ^ 2)⁻¹ := integral_const_mul _ _
    rw [← RCLike.re_to_complex, ← integral_re hint_ω]; exact integral_nonpos hsq_re
  have hneq :
      ((∫ ω : sphere (0 : E2) 1, (radialRadonTransform g 0 ω) ^ 2 ∂volume.toSphere : ℝ) : ℂ) ≠
      ∫ ω : sphere (0 : E2) 1, (∫ t in Ioi (0 : ℝ), Fh (t • (ω : E2))) ^ 2 ∂volume.toSphere := by
    intro heq; have hre := congr_arg Complex.re heq; rw [Complex.ofReal_re] at hre; linarith
  have hrefl : Fh (-e₀) ≠ Fh e₀ := by
    have hneg : Fh (-e₀) = -Fh e₀ := fourier_ofReal_neg_of_odd hh_odd e₀
    have him : 0 < (Fh e₀).im := by
      have hintℂ : Integrable (fun y : E2 ↦
          Complex.exp ((↑(-2 * Real.pi * ⟪y, e₀⟫) * Complex.I)) * (hSch y : ℂ)) :=
        hSch.integrable.norm.mono' (by fun_prop) (ae_of_all _ fun y ↦ by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
      have him_eq : (Fh e₀).im = ∫ y : E2, Real.sin (2 * Real.pi * y 0) * (-hSch y) := by
        change (𝓕 (fun y : E2 ↦ (hSch y : ℂ)) e₀).im = _
        rw [Real.fourier_eq']; simp_rw [smul_eq_mul]
        rw [← RCLike.im_to_complex, ← integral_im hintℂ]
        congr 1 with y
        have hinner : ⟪y, e₀⟫ = y 0 := by simp [e₀, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [RCLike.im_to_complex, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
          hinner, show -2 * Real.pi * y 0 = -(2 * Real.pi * y 0) by ring, Real.sin_neg]
        ring
      have hbpos : ∀ y : E2, 0 ≤ Real.sin (2 * Real.pi * y 0) * bpos y := fun y ↦ by
        by_cases h1 : 1 / 16 ≤ ‖y - c‖
        · rw [shiftBumpSchwartz_zero_of_le _ _ _ h1, mul_zero]
        · push Not at h1
          have h0 := (PiLp.norm_apply_le (y - c) 0).trans h1.le
          have hc0 : c 0 = 1 / 8 := by simp [c, e₀]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, abs_le, hc0] at h0
          exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos])) (shiftBumpSchwartz_nonneg _ _ _ _)
      have hnonneg : ∀ y : E2, 0 ≤ Real.sin (2 * Real.pi * y 0) * (-hSch y) := fun y ↦ by
        have hy_eq : Real.sin (2 * Real.pi * y 0) * (-hSch y) =
            (Real.sin (2 * Real.pi * y 0) * bpos y +
             Real.sin (2 * Real.pi * (-y) 0) * bpos (-y)) * ‖y‖ := by
          change _ * -(g (0 - y) * ‖y‖) = _; rw [zero_sub, hg_odd y, PiLp.neg_apply, mul_neg,
            show 2 * Real.pi * -y 0 = -(2 * Real.pi * y 0) by ring, Real.sin_neg, ← hbneg_eq y]
          change -(Real.sin (2 * Real.pi * y 0) * (-(bpos y - bneg y) * ‖y‖)) = _; ring
        rw [hy_eq]; exact mul_nonneg (add_nonneg (hbpos y) (hbpos (-y))) (norm_nonneg _)
      have hpos_c : 0 < Real.sin (2 * Real.pi * c 0) * (-hSch c) := by
        have hc0 : c 0 = 1 / 8 := by simp [c, e₀]
        have hsin : 0 < Real.sin (2 * Real.pi * c 0) := by
          rw [hc0, show 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 by ring]
          exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
        have hcval : -hSch c = 1 / 8 := by
          change -(g (0 - c) * ‖c‖) = 1 / 8; rw [zero_sub, hg_odd c, hc_norm]
          change -(-(bpos c - bneg c) * (1 / 8)) = 1 / 8
          rw [show bpos c = 1 from ContDiffBump.one_of_mem_closedBall _ (by simp), hbneg_c]; ring
        rw [hcval]; positivity
      rw [him_eq]; exact integral_pos_of_continuous_nonneg (by fun_prop) hnonneg
        ((by fun_prop : Continuous _).integrable_of_hasCompactSupport hh_supp.neg.mul_left) hpos_c
    intro heq; rw [hneg] at heq
    have := congr_arg Complex.im heq; rw [Complex.neg_im] at this; linarith
  exact ⟨g, hLHS_pos, hRHS_re, hneq, hrefl⟩

end ErratumProp31

section ErratumRemark32

/-- **Erratum 2 (`arXiv:2111.12327`, Remark 3.2, `main.tex:521-528`)**:
shows both the pointwise failure of `|y| ^ 2 ≍ (y 0 + y 1) ^ 2` at `v = !₂[1, -1]` and that
the `L²` ratio `LHS / RHS` can be made arbitrarily large for nonnegative Schwartz functions `g`
concentrated near `-v`. -/
theorem erratum_remark_3_2_coord_sum_ratio :
    (let v : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -1]
     ‖v‖ ^ 2 = 2 ∧ (v 0 + v 1) ^ 2 = 0) ∧
    ∀ C : ℝ, 0 < C →
      ∃ g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ),
        (∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ g y) ∧
        C * ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖∫ t in Ioi (0 : ℝ),
            𝓕 (fun y : EuclideanSpace ℝ (Fin 2) ↦
              ((g (0 - y) * (y 0 + y 1) : ℝ) : ℂ))
              (t • (ω : EuclideanSpace ℝ (Fin 2)))‖ ^ 2 ∂volume.toSphere <
        ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (radialRadonTransform g 0 ω) ^ 2 ∂volume.toSphere := by
  let v : E2 := !₂[(1 : ℝ), -1]
  have hv_norm_sq : ‖v‖ ^ 2 = 2 := by
    have hsq := EuclideanSpace.norm_sq_eq v
    rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    rw [show v 0 = 1 from rfl, show v 1 = -1 from rfl] at hsq; linarith
  refine ⟨⟨hv_norm_sq, by norm_num⟩, fun C hC ↦ ?_⟩
  have hv_norm : ‖v‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg v), hv_norm_sq]
  let ε : ℝ := min (1 / 8) (1 / (4 * Real.sqrt (C + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le1 : ε ≤ 1 / 8 := min_le_left _ _
  have hCε : C * (4 * ε ^ 2) < 1 := by
    have hsq : ε ^ 2 ≤ 1 / (16 * (C + 1)) := by
      calc ε ^ 2 ≤ (1 / (4 * Real.sqrt (C + 1))) ^ 2 :=
            pow_le_pow_left₀ hε_pos.le (min_le_right _ _) 2
        _ = 1 / (16 * (C + 1)) := by
            rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hmul : C * (4 * ε ^ 2) ≤ C / (4 * (C + 1)) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) hC.le).trans_eq
        (by field_simp; ring)
    exact hmul.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  let g : 𝓢(E2, ℝ) := shiftBumpSchwartz (-v) (ε / 2) ε (by linarith) (by linarith)
  refine ⟨g, shiftBumpSchwartz_nonneg _ _ _, ?_⟩
  have hg_supp_v : ∀ y : E2, ε ≤ ‖y - v‖ → g (0 - y) = 0 := fun y hy ↦ by
    refine shiftBumpSchwartz_zero_of_le _ _ _ ?_
    rw [zero_sub, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]; rwa [norm_sub_rev]
  have hg_supp_0 : ∀ y : E2, 3 ≤ ‖y‖ → g y = 0 := fun y hy ↦ by
    refine shiftBumpSchwartz_zero_of_le _ _ _ ?_
    have hv2 : ‖v‖ ≤ 2 := hv_norm ▸ Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith [norm_le_norm_sub_add y (-v), norm_neg v]
  let I_ray : E2 → ℝ := fun y ↦ ∫ u in Ioi (0 : ℝ), g (0 - u • y) * u
  have hI_nonneg : ∀ y : E2, 0 ≤ I_ray y := fun y ↦ setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    mul_nonneg (shiftBumpSchwartz_nonneg _ _ _ _) hu.out.le
  have hW_int : ∀ (W : E2 → ℝ) (MW : ℝ), Continuous W → 0 ≤ MW →
      (∀ y ∈ closedBall v ε, (W y) ^ 2 ≤ MW) →
      Integrable (fun y : E2 ↦ g (0 - y) * (W y) ^ 2 * I_ray y) := fun W MW hW hMW0 hMW ↦ by
    have hmeas : AEStronglyMeasurable (fun y : E2 ↦ g (0 - y) * (W y) ^ 2 * I_ray y) volume :=
      (((g.continuous.comp (continuous_const.sub continuous_id)).mul
        (hW.pow 2)).stronglyMeasurable.mul
        (StronglyMeasurable.integral_prod_right (by fun_prop))).aestronglyMeasurable
    have hdom : Integrable ((closedBall v ε).indicator (fun _ : E2 ↦ MW * 16)) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (isCompact_closedBall v ε).measure_lt_top.ne)
    refine hdom.mono' hmeas (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ closedBall v ε
    · rw [indicator_of_mem hy]
      have hy_norm : 1 ≤ ‖y‖ := by
        have hv1' : (9 / 8 : ℝ) ≤ ‖v‖ := by
          rw [hv_norm, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have h1 : ‖v‖ ≤ ‖y‖ + ‖y - v‖ := by
          calc ‖v‖ = ‖y - (y - v)‖ := by simp
            _ ≤ ‖y‖ + ‖y - v‖ := norm_sub_le _ _
        linarith [show ‖y - v‖ ≤ ε by simpa [mem_closedBall, dist_eq_norm] using hy]
      have hI_le : I_ray y ≤ 16 := by
        have hzero : ∀ u : ℝ, 4 < u → g (0 - u • y) * u = 0 := fun u hu ↦ by
          rw [hg_supp_0 _ (by rw [zero_sub, norm_neg, norm_smul,
            Real.norm_of_nonneg (by linarith)]; nlinarith), zero_mul]
        rw [show I_ray y = ∫ u in (0 : ℝ)..4, g (0 - u • y) * u from
          setIntegral_Ioi_eq_interval_of_support (by norm_num) hzero]
        calc ∫ u in (0 : ℝ)..4, g (0 - u • y) * u
            ≤ ∫ _ in (0 : ℝ)..4, (1 : ℝ) * 4 := intervalIntegral.integral_mono_on (by norm_num)
              (Continuous.intervalIntegrable (by fun_prop) 0 4) intervalIntegrable_const
              fun u hu ↦ mul_le_mul (ContDiffBump.le_one _) hu.2 (by linarith [hu.1]) zero_le_one
          _ = 16 := by norm_num
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (shiftBumpSchwartz_nonneg _ _ _ _)
        (sq_nonneg _)) (hI_nonneg y))]
      exact mul_le_mul ((mul_le_mul (ContDiffBump.le_one _) (hMW y hy) (sq_nonneg _)
        zero_le_one).trans_eq (one_mul _)) hI_le (hI_nonneg y) hMW0
    · rw [indicator_of_notMem hy,
        hg_supp_v y (by rw [mem_closedBall, dist_eq_norm, not_le] at hy; exact hy.le),
        zero_mul, zero_mul, norm_zero]
  have hW_eq : ∀ (W : E2 → ℝ) (ψ : 𝓢(E2, ℝ)), Continuous W →
      (∀ (u : ℝ) (y : E2), 0 < u → W (u • y) = u ^ ((2 : ℕ) : ℝ) / 2 * 0 + u * W y) →
      (∃ (m : ℕ) (CW : ℝ), ∀ y : E2, |W y| ≤ CW * (1 + ‖y‖) ^ m) →
      (∀ y : E2, g (0 - y) * W y = ψ y) →
      ∫ ω : sphere (0 : E2) 1, ‖∫ t in Ioi (0 : ℝ),
        𝓕 (fun y : E2 ↦ ((g (0 - y) * W y : ℝ) : ℂ)) (t • (ω : E2))‖ ^ 2 ∂volume.toSphere =
      ∫ y : E2, g (0 - y) * (W y) ^ 2 * I_ray y := fun W ψ hWc hWh hWg hψ ↦ by
    have hid := spatial_weight_eq_spherical_plancherel_of_schwartz (d := 2) (by decide) g ψ 0 W
      hWc (fun u y hu ↦ by
        have := hWh u y hu
        rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]; linarith)
      hWg hψ
    simpa [show (((2 : ℕ) : ℝ) / 2 - 1 : ℝ) = 0 by norm_num, I_ray] using hid.symm
  have hRHS_eq : ∫ ω : sphere (0 : E2) 1, ‖∫ t in Ioi (0 : ℝ),
      𝓕 (fun y : E2 ↦ ((g (0 - y) * (y 0 + y 1) : ℝ) : ℂ)) (t • (ω : E2))‖ ^ 2 ∂volume.toSphere =
      ∫ y : E2, g (0 - y) * (y 0 + y 1) ^ 2 * I_ray y :=
    hW_eq (fun y ↦ y 0 + y 1) (coordSchwartz g 0 + coordSchwartz g 1)
      ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1))
      (fun u y _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
      ⟨1, 2, fun y ↦ by
        rw [pow_one]
        have h0 := PiLp.norm_apply_le y 0; have h1 := PiLp.norm_apply_le y 1
        rw [Real.norm_eq_abs] at h0 h1; linarith [abs_add_le (y 0) (y 1)]⟩
      (fun y ↦ by simp only [add_apply, coordSchwartz_apply]; ring)
  have hterm_eq : ∀ j : Fin 2, ∫ ω : sphere (0 : E2) 1, ‖∫ t in Ioi (0 : ℝ),
      𝓕 (fun y : E2 ↦ ((g (0 - y) * y j : ℝ) : ℂ)) (t • (ω : E2))‖ ^ 2 ∂volume.toSphere =
      ∫ y : E2, g (0 - y) * (y j) ^ 2 * I_ray y := fun j ↦
    hW_eq (fun y ↦ y j) (coordSchwartz g j) (PiLp.continuous_apply 2 _ j)
      (fun u y _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
      ⟨1, 1, fun y ↦ by
        rw [one_mul, pow_one]; exact (PiLp.norm_apply_le y j).trans (by linarith [norm_nonneg y])⟩
      (fun y ↦ (coordSchwartz_apply g j y).symm)
  have hy_bd : ∀ j : Fin 2, ∀ y ∈ closedBall v ε, (y j) ^ 2 ≤ 9 := fun j y hy ↦ by
    have hyn : ‖y‖ ≤ 3 := by
      have hv2 : ‖v‖ ≤ 2 := hv_norm ▸ Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have h1 : ‖y - v‖ ≤ ε := by simpa [mem_closedBall, dist_eq_norm] using hy
      linarith [norm_le_norm_sub_add y v]
    have h0 := (PiLp.norm_apply_le y j).trans hyn; rw [Real.norm_eq_abs] at h0
    calc (y j) ^ 2 = |y j| ^ 2 := (sq_abs _).symm
      _ ≤ 3 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
      _ = 9 := by norm_num
  have hint0 := hW_int (fun y : E2 ↦ y 0) 9 (PiLp.continuous_apply 2 _ 0) (by norm_num) (hy_bd 0)
  have hint1 := hW_int (fun y : E2 ↦ y 1) 9 (PiLp.continuous_apply 2 _ 1) (by norm_num) (hy_bd 1)
  have hint_sum := hW_int (fun y : E2 ↦ y 0 + y 1) 36
    ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)) (by norm_num)
    fun y hy ↦ by nlinarith [hy_bd 0 y hy, hy_bd 1 y hy, sq_nonneg (y 0 - y 1)]
  have hLHS_eq :
      ∫ ω : sphere (0 : E2) 1, (radialRadonTransform g 0 ω) ^ 2 ∂volume.toSphere =
      ∫ y : E2, g (0 - y) * ((y 0) ^ 2 + (y 1) ^ 2) * I_ray y := by
    rw [planar_radialRadonTransform_sq_eq_sum_coord g 0, Fin.sum_univ_two, hterm_eq 0, hterm_eq 1,
      ← integral_add hint0 hint1]
    congr 1 with y; dsimp only [Pi.add_apply]; ring
  have hRHS_le :
      ∫ y : E2, g (0 - y) * (y 0 + y 1) ^ 2 * I_ray y ≤
      4 * ε ^ 2 * ∫ y : E2, g (0 - y) * ((y 0) ^ 2 + (y 1) ^ 2) * I_ray y := by
    rw [← integral_const_mul]
    refine integral_mono hint_sum (((hint0.add hint1).congr (ae_of_all _ fun y ↦ by
      dsimp only [Pi.add_apply]; ring)).const_mul (4 * ε ^ 2)) fun y ↦ ?_
    by_cases hy : ‖y - v‖ ≤ ε
    · have h0 : |y 0 - 1| ≤ ε := by
        simpa [show v 0 = 1 from rfl] using (PiLp.norm_apply_le (y - v) 0).trans hy
      have h1 : |y 1 + 1| ≤ ε := by
        simpa [show v 1 = -1 from rfl, sub_neg_eq_add] using
          (PiLp.norm_apply_le (y - v) 1).trans hy
      have hsum_sq : (y 0 + y 1) ^ 2 ≤ 4 * ε ^ 2 := by
        have hab : |y 0 + y 1| ≤ 2 * ε := by
          have := abs_add_le (y 0 - 1) (y 1 + 1)
          rw [show (y 0 - 1) + (y 1 + 1) = y 0 + y 1 by ring] at this; linarith
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2; rw [sq_abs] at hsq; linarith
      have hsq_ge : 1 ≤ (y 0) ^ 2 + (y 1) ^ 2 := by
        have hy0_ge : 7 / 8 ≤ y 0 := by linarith [neg_le_abs (y 0 - 1)]
        have hy1_le : y 1 ≤ -7 / 8 := by linarith [le_abs_self (y 1 + 1)]
        nlinarith
      have hnonneg : 0 ≤ g (0 - y) * I_ray y :=
        mul_nonneg (shiftBumpSchwartz_nonneg _ _ _ _) (hI_nonneg y)
      calc g (0 - y) * (y 0 + y 1) ^ 2 * I_ray y
          = (y 0 + y 1) ^ 2 * (g (0 - y) * I_ray y) := by ring
        _ ≤ (4 * ε ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2)) * (g (0 - y) * I_ray y) :=
            mul_le_mul_of_nonneg_right (hsum_sq.trans (by nlinarith [sq_nonneg ε])) hnonneg
        _ = 4 * ε ^ 2 * (g (0 - y) * ((y 0) ^ 2 + (y 1) ^ 2) * I_ray y) := by ring
    · push Not at hy; rw [hg_supp_v y hy.le]; simp
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let ω₀ : sphere (0 : E2) 1 := ⟨(Real.sqrt 2)⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
      hv_norm, inv_mul_cancel₀ hsqrt_pos.ne']⟩
  have hLHS_pos : 0 < ∫ ω : sphere (0 : E2) 1, (radialRadonTransform g 0 ω) ^ 2
      ∂volume.toSphere :=
    integral_radialRadonTransform_sq_pos_of_support g (by norm_num) hg_supp_0 ω₀
      (fun _ _ ↦ shiftBumpSchwartz_nonneg _ _ _ _) hsqrt_pos (by
        rw [show 0 - Real.sqrt 2 • (ω₀ : E2) = -v by
          simp only [ω₀, zero_sub, smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul],
          show g (-v) = 1 from ContDiffBump.one_of_mem_closedBall _ (by
            simpa [mem_closedBall, dist_self] using (by linarith : 0 ≤ ε / 2))]
        norm_num)
  rw [← hRHS_eq, ← hLHS_eq] at hRHS_le
  calc C * ∫ ω : sphere (0 : E2) 1, ‖∫ t in Ioi (0 : ℝ),
        𝓕 (fun y : E2 ↦ ((g (0 - y) * (y 0 + y 1) : ℝ) : ℂ)) (t • (ω : E2))‖ ^ 2 ∂volume.toSphere
      ≤ (C * (4 * ε ^ 2)) * ∫ ω : sphere (0 : E2) 1, (radialRadonTransform g 0 ω) ^ 2
          ∂volume.toSphere := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hRHS_le hC.le
    _ < 1 * ∫ ω : sphere (0 : E2) 1, (radialRadonTransform g 0 ω) ^ 2 ∂volume.toSphere :=
        mul_lt_mul_of_pos_right hCε hLHS_pos
    _ = ∫ ω : sphere (0 : E2) 1, (radialRadonTransform g 0 ω) ^ 2 ∂volume.toSphere := one_mul _

end ErratumRemark32

section ErratumRemark33AndLine592

/-- **Erratum 3a (`arXiv:2111.12327`, Remark 3.3, `main.tex:532-561, 595-600`)**:
for the positive radial Gaussian `g(y) = exp (-π ‖y‖ ^ 2)`, the two-sided Fourier line integral
of `y ↦ g (-y) * (y 0 + y 1)` vanishes identically for every direction `ω ∈ 𝕊¹`, while
`∫ ω, (radialRadonTransform g 0 ω) ^ 2 ∂volume.toSphere > 0`. -/
theorem erratum_remark_3_3_gaussian_vanishing :
    ∃ g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ),
      (∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ g y) ∧
      (∀ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∫ t : ℝ,
          𝓕 (fun y : EuclideanSpace ℝ (Fin 2) ↦
            ((g (0 - y) * (y 0 + y 1) : ℝ) : ℂ))
            (t • (ω : EuclideanSpace ℝ (Fin 2))) = 0) ∧
      0 < ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (radialRadonTransform g 0 ω) ^ 2 ∂volume.toSphere := by
  let g : 𝓢(E2, ℝ) := gaussianSchwartz
  refine ⟨g, fun y ↦ by rw [gaussianSchwartz_apply]; positivity, fun ω ↦ ?_, ?_⟩
  · let hfun : E2 → ℝ := fun y ↦ g (0 - y) * (y 0 + y 1)
    have hh_odd : ∀ y : E2, hfun (-y) = -hfun y := fun y ↦ by
      simp only [hfun, zero_sub, neg_neg, PiLp.neg_apply]
      rw [gaussianSchwartz_apply, gaussianSchwartz_apply, norm_neg]; ring
    have hint_eq : ∫ t : ℝ, 𝓕 (fun y : E2 ↦ (hfun y : ℂ)) (t • (ω : E2)) =
        -∫ t : ℝ, 𝓕 (fun y : E2 ↦ (hfun y : ℂ)) (t • (ω : E2)) := by
      rw [← integral_neg]; nth_rw 1 [← integral_neg_eq_self]
      congr 1 with t; rw [neg_smul]; exact fourier_ofReal_neg_of_odd hh_odd (t • (ω : E2))
    exact (mul_eq_zero.mp (by linear_combination hint_eq :
      (2 : ℂ) * ∫ t : ℝ, 𝓕 (fun y : E2 ↦ (hfun y : ℂ)) (t • (ω : E2)) = 0)).resolve_left
      (by norm_num)
  · have hconst : ∀ ω : sphere (0 : E2) 1,
        radialRadonTransform g 0 ω = ∫ t in Ioi (0 : ℝ), Real.exp (-Real.pi * t ^ 2) * t := by
      intro ω; rw [radialRadonTransform_def]; simp only [Nat.reduceSub, pow_one]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [gaussianSchwartz_apply, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg ht.le,
        mem_sphere_zero_iff_norm.mp ω.2, mul_one]
    have hc₀_pos : 0 < ∫ t in Ioi (0 : ℝ), Real.exp (-Real.pi * t ^ 2) * t :=
      setIntegral_Ioi_pos_of_continuous_nonneg (by fun_prop)
        (fun t (ht : 0 < t) ↦ mul_nonneg (Real.exp_pos _).le ht.le)
        ((integrable_mul_exp_neg_mul_sq Real.pi_pos).congr
          (ae_of_all _ fun t ↦ mul_comm _ _)).integrableOn
        zero_lt_one (mul_pos (Real.exp_pos _) zero_lt_one)
    simp_rw [hconst]; rw [integral_const, smul_eq_mul]
    have hvol : 0 < (volume : Measure E2).toSphere.real univ := by
      rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
      exact mul_pos (by norm_num) (ENNReal.toReal_pos
        (isOpen_ball.measure_ne_zero volume ⟨0, mem_ball_self zero_lt_one⟩)
        measure_ball_lt_top.ne)
    exact mul_pos hvol (sq_pos_of_pos hc₀_pos)

/-- **Erratum 3b (`arXiv:2111.12327`, `main.tex:592`)**:
omitting the radial weight `t ^ (d - 1) = t` inside `radialRadonTransform` breaks comparability
by an arbitrarily large factor `C > 0` for nonnegative Schwartz bumps supported far from `0`. -/
theorem erratum_line_592_missing_t {C : ℝ} (hC : 0 < C) :
    ∃ g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ),
      (∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ g y) ∧
      C * ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫ t in Ioi (0 : ℝ), g (0 - t • (ω : EuclideanSpace ℝ (Fin 2)))) ^ 2
          ∂volume.toSphere <
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (radialRadonTransform g 0 ω) ^ 2 ∂volume.toSphere := by
  let R : ℝ := 2 * (Real.sqrt (C + 1) + 1)
  have hR_ge2 : 2 ≤ R := by linarith [Real.sqrt_nonneg (C + 1)]
  have hR_pos : 0 < R := by linarith
  have hR_sq : C < (R / 2) ^ 2 := by
    have h1 : R / 2 = Real.sqrt (C + 1) + 1 := by simp [R]
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ C + 1)
    nlinarith [Real.sqrt_nonneg (C + 1)]
  let e₀ : E2 := EuclideanSpace.single 0 1
  let g : 𝓢(E2, ℝ) := shiftBumpSchwartz (-R • e₀) (1 / 2) 1 (by norm_num) (by norm_num)
  refine ⟨g, shiftBumpSchwartz_nonneg _ _ _, ?_⟩
  have hRe₀ : ‖R • e₀‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, show ‖e₀‖ = 1 by simp [e₀], mul_one]
  have hg_supp : ∀ y : E2, R + 1 ≤ ‖y‖ → g y = 0 := fun y hy ↦ shiftBumpSchwartz_zero_of_le _ _ _
    (by linarith [norm_le_norm_sub_add y (-R • e₀),
      show ‖-R • e₀‖ = R by simpa [neg_smul] using hRe₀])
  have hray_le : ∀ ω : sphere (0 : E2) 1,
      (R / 2) ^ 2 * (∫ t in Ioi (0 : ℝ), g (0 - t • (ω : E2))) ^ 2 ≤
      (radialRadonTransform g 0 ω) ^ 2 := fun ω ↦ by
    have hpoint : ∀ t ∈ Ioi (0 : ℝ),
        (R / 2) * g (0 - t • (ω : E2)) ≤ g (0 - t • (ω : E2)) * t := fun t (ht : 0 < t) ↦ by
      by_cases hgt : R - 1 ≤ t
      · rw [mul_comm (R / 2)]
        exact mul_le_mul_of_nonneg_left (by linarith) (shiftBumpSchwartz_nonneg _ _ _ _)
      · push Not at hgt
        have hdist : 1 ≤ ‖(0 - t • (ω : E2)) - (-R • e₀)‖ := by
          have htri := norm_le_norm_sub_add (R • e₀) (t • (ω : E2))
          have h2 : ‖t • (ω : E2)‖ = t := by
            rw [norm_smul, Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
          have heq : 0 - t • (ω : E2) - -R • e₀ = R • e₀ - t • (ω : E2) := by
            simp only [zero_sub, neg_smul, sub_neg_eq_add]; abel
          rw [heq]; linarith
        rw [shiftBumpSchwartz_zero_of_le _ _ _ hdist, mul_zero, zero_mul]
    have hints := ray_integrableOn_of_support g hg_supp ω
    have hI : (R / 2) * ∫ t in Ioi (0 : ℝ), g (0 - t • (ω : E2)) ≤ radialRadonTransform g 0 ω := by
      rw [← integral_const_mul, radialRadonTransform_def]; simp only [Nat.reduceSub, pow_one]
      exact setIntegral_mono_on (hints.1.const_mul (R / 2)) hints.2 measurableSet_Ioi hpoint
    have hnn : 0 ≤ (R / 2) * ∫ t in Ioi (0 : ℝ), g (0 - t • (ω : E2)) := mul_nonneg (by linarith)
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ shiftBumpSchwartz_nonneg _ _ _ _)
    calc (R / 2) ^ 2 * (∫ t in Ioi (0 : ℝ), g (0 - t • (ω : E2))) ^ 2
        = ((R / 2) * ∫ t in Ioi (0 : ℝ), g (0 - t • (ω : E2))) ^ 2 := by ring
      _ ≤ (radialRadonTransform g 0 ω) ^ 2 := pow_le_pow_left₀ hnn hI 2
  have hcont1 : Continuous (fun ω : sphere (0 : E2) 1 ↦
      (∫ t in Ioi (0 : ℝ), g (0 - t • (ω : E2))) ^ 2) := by
    have heq : ∀ ω : sphere (0 : E2) 1, ∫ t in Ioi (0 : ℝ), g (0 - t • (ω : E2)) =
        ∫ t in (0 : ℝ)..(R + 1), g (0 - t • (ω : E2)) := fun ω ↦
      setIntegral_Ioi_eq_interval_of_support (by linarith) fun t ht ↦ hg_supp _ (by
        rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith),
          mem_sphere_zero_iff_norm.mp ω.2, mul_one]; exact ht.le)
    simp_rw [heq]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (ω : sphere (0 : E2) 1) (t : ℝ) ↦ g (0 - t • (ω : E2))) (by fun_prop) 0
      (R + 1)).pow 2
  have hcont2 : Continuous (fun ω : sphere (0 : E2) 1 ↦ (radialRadonTransform g 0 ω) ^ 2) :=
    (continuous_radialRadonTransform_of_support g (by linarith) hg_supp).pow 2
  have hB_pos : 0 < ∫ ω : sphere (0 : E2) 1, (radialRadonTransform g 0 ω) ^ 2 ∂volume.toSphere :=
    integral_radialRadonTransform_sq_pos_of_support g (by linarith) hg_supp ⟨e₀, by simp [e₀]⟩
      (fun _ _ ↦ shiftBumpSchwartz_nonneg _ _ _ _) hR_pos (by
        rw [show 0 - R • e₀ = -R • e₀ by rw [zero_sub, neg_smul],
          show g (-R • e₀) = 1 from ContDiffBump.one_of_mem_closedBall _ (by simp)]
        norm_num)
  have hint_le : (R / 2) ^ 2 * ∫ ω : sphere (0 : E2) 1,
        (∫ t in Ioi (0 : ℝ), g (0 - t • (ω : E2))) ^ 2 ∂volume.toSphere ≤
      ∫ ω : sphere (0 : E2) 1, (radialRadonTransform g 0 ω) ^ 2 ∂volume.toSphere := by
    rw [← integral_const_mul]
    exact integral_mono ((hcont1.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _) (hcont2.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hray_le
  rcases eq_or_lt_of_le (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ ∫ ω : sphere (0 : E2) 1,
      (∫ t in Ioi (0 : ℝ), g (0 - t • (ω : E2))) ^ 2 ∂volume.toSphere) with hA0 | hApos
  · rw [← hA0, mul_zero]; exact hB_pos
  · exact (mul_lt_mul_of_pos_right hR_sq hApos).trans_le hint_le

end ErratumRemark33AndLine592

section ErratumSec32

/-- **Erratum 4a (`arXiv:2111.12327`, Section 3.2, `main.tex:795-809`)**:
at `s = 3 / 4`, for every `δ ∈ (0, 1 / 4)`, both exponents `p = (2 - s - δ)⁻¹` and
`q = (2 - s + δ)⁻¹` satisfy `0 < p, q < 1`, violating `1 ≤ p` needed for Hölder's and Young's
inequalities; moreover no positive Hölder conjugate `p'` exists and disjoint unit indicators violate
the `L^p` triangle inequality. -/
theorem erratum_holder_young_subunity {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 4)) :
    let s : ℝ := 3 / 4
    let p : ℝ := (2 - s - δ)⁻¹
    let q : ℝ := (2 - s + δ)⁻¹
    (0 < p ∧ p < 1) ∧
    (0 < q ∧ q < 1) ∧
    (¬ ∃ p' : ℝ, 0 < p' ∧ p⁻¹ + p'⁻¹ = 1) ∧
    (∃ u v : ℝ → ℝ,
      Integrable (fun t : ℝ ↦ |u t| ^ p) ∧
      Integrable (fun t : ℝ ↦ |v t| ^ p) ∧
      Integrable (fun t : ℝ ↦ |u t + v t| ^ p) ∧
      (∫ t : ℝ, |u t| ^ p) ^ p⁻¹ + (∫ t : ℝ, |v t| ^ p) ^ p⁻¹ <
        (∫ t : ℝ, |u t + v t| ^ p) ^ p⁻¹) := by
  intro s p q
  have hδ0 : 0 < δ := hδ.1; have hδ1 : δ < 1 / 4 := hδ.2
  have hp_inv_gt : 1 < 2 - s - δ := by simp only [s]; linarith
  have hp_pos : 0 < p := inv_pos.mpr (by linarith)
  refine ⟨⟨hp_pos, inv_lt_one_of_one_lt₀ hp_inv_gt⟩,
    ⟨inv_pos.mpr (by simp only [s]; linarith),
      inv_lt_one_of_one_lt₀ (by simp only [s]; linarith)⟩, ?_, ?_⟩
  · rintro ⟨p', hp', hsum⟩
    have : p⁻¹ = 2 - s - δ := inv_inv _; have : 0 < p'⁻¹ := inv_pos.mpr hp'; linarith
  · let u : ℝ → ℝ := Set.indicator (Ico 0 1) (fun _ ↦ 1)
    let v : ℝ → ℝ := Set.indicator (Ico 1 2) (fun _ ↦ 1)
    have hu_pow : (fun t : ℝ ↦ |u t| ^ p) = u := by
      ext t; by_cases ht : t ∈ Ico (0 : ℝ) 1 <;> simp [u, ht, hp_pos.ne']
    have hv_pow : (fun t : ℝ ↦ |v t| ^ p) = v := by
      ext t; by_cases ht : t ∈ Ico (1 : ℝ) 2 <;> simp [v, ht, hp_pos.ne']
    have huv_pow : (fun t : ℝ ↦ |u t + v t| ^ p) = Set.indicator (Ico 0 2) (fun _ ↦ 1) := by
      ext t; by_cases ht1 : t ∈ Ico (0 : ℝ) 1
      · simp [u, v, ht1, show t ∉ Ico (1 : ℝ) 2 from fun h ↦ absurd h.1 (not_le.mpr ht1.2),
          show t ∈ Ico (0 : ℝ) 2 from ⟨ht1.1, by linarith [ht1.2]⟩]
      · by_cases ht2 : t ∈ Ico (1 : ℝ) 2
        · simp [u, v, ht1, ht2, show t ∈ Ico (0 : ℝ) 2 from ⟨by linarith [ht2.1], ht2.2⟩]
        · have hnot : t ∉ Ico (0 : ℝ) 2 :=
            fun h ↦ if hlt : t < 1 then ht1 ⟨h.1, hlt⟩ else ht2 ⟨not_lt.mp hlt, h.2⟩
          simp [u, v, ht1, ht2, hnot, hp_pos.ne']
    have hint_ico : ∀ a b : ℝ, Integrable (Set.indicator (Ico a b) (fun _ : ℝ ↦ (1 : ℝ))) :=
      fun _ _ ↦ (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))
    refine ⟨u, v, by rw [hu_pow]; exact hint_ico 0 1,
      by rw [hv_pow]; exact hint_ico 1 2, by rw [huv_pow]; exact hint_ico 0 2, ?_⟩
    have hint_val : ∀ a b : ℝ, a ≤ b →
        ∫ t : ℝ, Set.indicator (Ico a b) (fun _ : ℝ ↦ (1 : ℝ)) t = b - a := fun a b hab ↦ by
      rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hab)]
    rw [hu_pow, hv_pow, huv_pow, hint_val 0 1 (by norm_num), hint_val 1 2 (by norm_num),
      hint_val 0 2 (by norm_num)]
    norm_num only; rw [Real.one_rpow, inv_inv]
    have hgt := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp_inv_gt
    rw [Real.rpow_one] at hgt; linarith

private lemma fderiv_gaussianSchwartz (ξ v : E2) :
    fderiv ℝ gaussianSchwartz ξ v = -2 * Real.pi * ⟪ξ, v⟫ * gaussianSchwartz ξ := by
  have hexp : HasFDerivAt (fun y : E2 ↦ Real.exp (-Real.pi * ‖y‖ ^ 2))
      (Real.exp (-Real.pi * ‖ξ‖ ^ 2) • (-Real.pi • (2 • innerSL ℝ ξ))) ξ :=
    ((hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.const_smul (-Real.pi)).exp
  rw [show ⇑gaussianSchwartz = fun y : E2 ↦ Real.exp (-Real.pi * ‖y‖ ^ 2) from
    funext gaussianSchwartz_apply, hexp.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, ← gaussianSchwartz_apply]; ring

/-- **Erratum 4b (`arXiv:2111.12327`, Section 3.2, `main.tex:824-829`)**:
along the unit ray `ω = e₀`, the orthogonal ambient partial derivative `∂_{e₁} g (t • ω)` vanishes
identically for the radial Gaussian `g(ξ) = h(ξ) = exp (-π ‖ξ‖ ^ 2)`, giving `0` for the
1D convolution integral at `main.tex:821`, whereas the differentiated integral at `main.tex:828-829`
is strictly negative. -/
theorem erratum_line_824_ray_ibp :
    ∃ (g h : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
      (ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      (∀ ξ : EuclideanSpace ℝ (Fin 2), 0 < g ξ) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 2), 0 < h ξ) ∧
      (∀ t : ℝ,
        fderiv ℝ g (t • (ω : EuclideanSpace ℝ (Fin 2))) (EuclideanSpace.single 1 1) = 0) ∧
      (∫ t : ℝ,
        (∫ u : ℝ,
          fderiv ℝ g (u • (ω : EuclideanSpace ℝ (Fin 2))) (EuclideanSpace.single 1 1) *
          fderiv ℝ g ((t - u) • (ω : EuclideanSpace ℝ (Fin 2))) (EuclideanSpace.single 1 1)) *
        h (t • (ω : EuclideanSpace ℝ (Fin 2))) = 0) ∧
      (∫ t : ℝ,
        (∫ u : ℝ,
          g (u • (ω : EuclideanSpace ℝ (Fin 2))) *
          g ((t - u) • (ω : EuclideanSpace ℝ (Fin 2)))) *
        fderiv ℝ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ h ξ (EuclideanSpace.single 1 1))
          (t • (ω : EuclideanSpace ℝ (Fin 2))) (EuclideanSpace.single 1 1) < 0) := by
  let g := gaussianSchwartz
  let e₀ : E2 := EuclideanSpace.single 0 1
  let e₁ : E2 := EuclideanSpace.single 1 1
  let ω : sphere (0 : E2) 1 := ⟨e₀, by simp [e₀]⟩
  have hinner01 : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_eq_star_dotProduct]
  have hfderiv0 : ∀ t : ℝ, fderiv ℝ g (t • (ω : E2)) e₁ = 0 := fun t ↦ by
    rw [fderiv_gaussianSchwartz, inner_smul_left]
    change -2 * Real.pi * (t * ⟪e₀, e₁⟫) * g (t • e₀) = 0
    rw [hinner01, mul_zero, mul_zero, zero_mul]
  refine ⟨g, g, ω, fun ξ ↦ by rw [gaussianSchwartz_apply]; positivity,
    fun ξ ↦ by rw [gaussianSchwartz_apply]; positivity, hfderiv0,
    by simp only [show EuclideanSpace.single 1 (1 : ℝ) = e₁ from rfl, hfderiv0]; simp, ?_⟩
  have hg_ray : ∀ u : ℝ, g (u • (ω : E2)) = Real.exp (-Real.pi * u ^ 2) := fun u ↦ by
    rw [gaussianSchwartz_apply, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp ω.2,
      mul_one, sq_abs]
  have hsecond : ∀ t : ℝ,
      fderiv ℝ (fun ξ : E2 ↦ fderiv ℝ g ξ (EuclideanSpace.single 1 1))
        (t • (ω : E2)) (EuclideanSpace.single 1 1) =
      -2 * Real.pi * Real.exp (-Real.pi * t ^ 2) := fun t ↦ by
    have heq : (fun ξ : E2 ↦ fderiv ℝ g ξ e₁) =
        fun ξ : E2 ↦ (-2 * Real.pi) * (EuclideanSpace.proj 1 ξ * g ξ) := by
      ext ξ; rw [fderiv_gaussianSchwartz]
      have h1 : ⟪ξ, e₁⟫ = ξ 1 := by simp [e₁, EuclideanSpace.inner_eq_star_dotProduct]
      rw [h1]; change _ = (-2 * Real.pi) * (ξ 1 * g ξ); ring
    change fderiv ℝ (fun ξ : E2 ↦ fderiv ℝ g ξ e₁) (t • (ω : E2)) e₁ = _
    have hprod : HasFDerivAt (fun ξ : E2 ↦ (-2 * Real.pi) * (EuclideanSpace.proj 1 ξ * g ξ))
        ((-2 * Real.pi) • (EuclideanSpace.proj 1 (t • (ω : E2)) • fderiv ℝ g (t • (ω : E2)) +
          g (t • (ω : E2)) • (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ))) (t • (ω : E2)) :=
      (((EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt).mul
        ((g.differentiableAt).hasFDerivAt)).const_mul (-2 * Real.pi)
    rw [heq, hprod.fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul,
      show (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ) (t • (ω : E2)) = 0 by simp [ω, e₀],
      zero_mul, zero_add, show (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ) e₁ = 1 by simp [e₁],
      mul_one, hg_ray t]
  have hbd_pt : ∀ t u : ℝ, g (u • (ω : E2)) * g ((t - u) • (ω : E2)) ≤
      Real.exp (-Real.pi * u ^ 2) := fun t u ↦ by
    rw [hg_ray, hg_ray]
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg (t - u)]))
      (Real.exp_pos _).le).trans_eq (mul_one _)
  have hint_u : ∀ t : ℝ, Integrable (fun u : ℝ ↦ g (u • (ω : E2)) * g ((t - u) • (ω : E2))) :=
    fun t ↦ (integrable_exp_neg_mul_sq Real.pi_pos).mono' (by fun_prop) (ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by rw [hg_ray]; positivity)
        (by rw [hg_ray]; positivity))]
      exact hbd_pt t u)
  let conv : ℝ → ℝ := fun t ↦ ∫ u : ℝ, g (u • (ω : E2)) * g ((t - u) • (ω : E2))
  have hconv_pos : ∀ t : ℝ, 0 < conv t := fun t ↦
    integral_pos_of_continuous_nonneg (by fun_prop)
      (fun u ↦ mul_nonneg (by rw [hg_ray]; positivity) (by rw [hg_ray]; positivity))
      (hint_u t) (x₀ := 0) (mul_pos (by rw [hg_ray]; positivity) (by rw [hg_ray]; positivity))
  have hconv_le : ∀ t : ℝ, conv t ≤ ∫ u : ℝ, Real.exp (-Real.pi * u ^ 2) :=
    fun t ↦ integral_mono (hint_u t) (integrable_exp_neg_mul_sq Real.pi_pos) (hbd_pt t)
  let F : ℝ → ℝ := fun t ↦ conv t * (-2 * Real.pi * Real.exp (-Real.pi * t ^ 2))
  have hF_neg : ∀ t : ℝ, 0 < -F t := fun t ↦ by
    have : 0 < 2 * Real.pi * Real.exp (-Real.pi * t ^ 2) := by positivity
    have := hconv_pos t; simp only [F]; nlinarith
  have hF_int : Integrable (fun t : ℝ ↦ -F t) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ -F t) volume :=
      ((StronglyMeasurable.integral_prod_right (by fun_prop)).mul
        (by fun_prop)).neg.aestronglyMeasurable
    refine ((integrable_exp_neg_mul_sq Real.pi_pos).const_mul
      ((∫ u : ℝ, Real.exp (-Real.pi * u ^ 2)) * (2 * Real.pi))).mono' hmeas
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (hF_neg t).le,
      show -F t = conv t * (2 * Real.pi * Real.exp (-Real.pi * t ^ 2)) by simp only [F]; ring]
    exact (mul_le_mul_of_nonneg_right (hconv_le t) (by positivity)).trans_eq (by ring)
  have hpos : 0 < ∫ t : ℝ, -F t := by
    rw [integral_pos_iff_support_of_nonneg (fun t ↦ (hF_neg t).le) hF_int,
      show Function.support (fun t : ℝ ↦ -F t) = Set.univ from
        Set.eq_univ_iff_forall.mpr fun t ↦ (hF_neg t).ne']
    simp
  simp_rw [hsecond]; change ∫ t : ℝ, F t < 0; rw [← neg_pos, ← integral_neg]; exact hpos

end ErratumSec32

end Papers.arxiv_2111_12327

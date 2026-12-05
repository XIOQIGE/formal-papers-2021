module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07441.HyperbolicTrig

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Orientation
import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer

/-!
# Hyperbolic Disk Area, Volume Packing, and Opposite Quadrants (Lemmas 8 and 9)

This module proves the hyperbolic disk area formula, volume packing bounds, and the opposite
quadrants lemma from Section 5 of David Eppstein's *"Limitations on Realistic Hyperbolic Graph
Drawing"* (`arXiv:2108.07441`):

* **Hyperbolic disk area**: `volume_closedBall_eq` (`4 * π * sinh (r / 2) ^ 2`).
* **Lemma 8 (`lem:perim-area`, `main.tex:260-263`)**: `lemma_perim_area_bounds` (`p - 2π ≤ A ≤ p`)
  and `lemma_perim_area` (`A = p + o(p)`).
* **Hyperbolic ball packing**: `card_le_of_subset_closedBall_of_pairwise_dist`.
* **Lemma 9 (`lem:quadrants`, `main.tex:272-275`)**: `lemma_quadrants` and the bisecting geodesic
  crossing version `exists_bisector_crossing_quadrants`.
-/

public section

noncomputable section

open Asymptotics Filter Matrix.ProjectiveSpecialLinearGroup MeasureTheory Metric Set UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped ENNReal MatrixGroups NNReal Pointwise Real

namespace Papers.arxiv_2108_07441

/-! ### 1. Exact Area of a Hyperbolic Disk and Lemma 8 (`lem:perim-area`) -/

/-- Exact integral identity for the hyperbolic disk area in `ℍ`:
`∫ θ in -π/2..π/2, 2 * sinh r ^ 2 * cos θ ^ 2 / (cosh r + sinh r * sin θ) ^ 2 =
  4 * π * sinh (r / 2) ^ 2` for `r > 0`. -/
private theorem integral_disk_trig {r : ℝ} (hr : 0 < r) :
    ∫ θ in (-(π / 2))..(π / 2),
        2 * Real.sinh r ^ 2 * Real.cos θ ^ 2 / (Real.cosh r + Real.sinh r * Real.sin θ) ^ 2 =
      4 * π * Real.sinh (r / 2) ^ 2 := by
  set c := Real.cosh r
  set s := Real.sinh r
  have hc_pos : 0 < c := Real.cosh_pos r
  have hs_pos : 0 < s := Real.sinh_pos_iff.mpr hr
  have hcs_sq : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
  have hden_pos : ∀ θ : ℝ, 0 < c + s * Real.sin θ := fun θ ↦ by
    have h1 : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
    have h2 : s < c := Real.sinh_lt_cosh r
    nlinarith
  have hcos_half_pos : ∀ θ ∈ Set.uIcc (-(π / 2)) (π / 2), 0 < Real.cos (θ / 2) := by
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  -- Explicit smooth antiderivative on `[-π/2, π/2]`:
  let F : ℝ → ℝ := fun θ ↦
    4 * c * Real.arctan (c * Real.tan (θ / 2) + s) - 2 * θ -
      2 * s * Real.cos θ / (c + s * Real.sin θ)
  have hderiv : ∀ θ ∈ Set.uIcc (-(π / 2)) (π / 2),
      HasDerivAt F
        (2 * s ^ 2 * Real.cos θ ^ 2 / (c + s * Real.sin θ) ^ 2) θ := by
    intro θ hθ
    have hch : Real.cos (θ / 2) ≠ 0 := (hcos_half_pos θ hθ).ne'
    have hden : c + s * Real.sin θ ≠ 0 := (hden_pos θ).ne'
    -- Derivative of `u(θ) = c * tan (θ / 2) + s`
    have htan : HasDerivAt (fun x ↦ Real.tan (x / 2))
        (1 / Real.cos (θ / 2) ^ 2 * (1 / 2)) θ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
      exact (Real.hasDerivAt_tan hch).comp θ h1
    have hu : HasDerivAt (fun x ↦ c * Real.tan (x / 2) + s)
        (c * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2))) θ :=
      (htan.const_mul c).add_const s
    have hterm1 : HasDerivAt (fun x ↦ 4 * c * Real.arctan (c * Real.tan (x / 2) + s))
        (4 * c * (1 / (1 + (c * Real.tan (θ / 2) + s) ^ 2) *
          (c * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2))))) θ :=
      ((Real.hasDerivAt_arctan _).comp θ hu).const_mul (4 * c)
    have hterm2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have hterm3 : HasDerivAt (fun x ↦ 2 * s * Real.cos x / (c + s * Real.sin x))
        ((2 * s * (-Real.sin θ) * (c + s * Real.sin θ) -
          2 * s * Real.cos θ * (s * Real.cos θ)) / (c + s * Real.sin θ) ^ 2) θ := by
      have hnum : HasDerivAt (fun x ↦ 2 * s * Real.cos x) (2 * s * (-Real.sin θ)) θ :=
        (Real.hasDerivAt_cos θ).const_mul (2 * s)
      have hden_d : HasDerivAt (fun x ↦ c + s * Real.sin x) (s * Real.cos θ) θ := by
        simpa using ((Real.hasDerivAt_sin θ).const_mul s).const_add c
      exact hnum.fun_div hden_d hden
    have hF := (hterm1.fun_sub hterm2).fun_sub hterm3
    convert hF using 1
    -- Verify algebra using `sin θ = 2 sin(θ/2) cos(θ/2)` and `cos θ = cos²(θ/2) - sin²(θ/2)`
    have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      exact h
    have hsc_half := Real.sin_sq_add_cos_sq (θ / 2)
    have hden_u : (1 + (c * (Real.sin (θ / 2) / Real.cos (θ / 2)) + s) ^ 2) *
        Real.cos (θ / 2) ^ 2 = c * (c + s * Real.sin θ) := by
      rw [hsin2]
      field_simp [hch]
      linear_combination c ^ 2 * hsc_half - Real.cos (θ / 2) ^ 2 * hcs_sq
    have hu_den : 1 + (c * (Real.sin (θ / 2) / Real.cos (θ / 2)) + s) ^ 2 ≠ 0 := by positivity
    have ht1_eq : 4 * c * (1 / (1 + (c * Real.tan (θ / 2) + s) ^ 2) *
        (c * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2)))) = 2 * c / (c + s * Real.sin θ) := by
      calc 4 * c * (1 / (1 + (c * Real.tan (θ / 2) + s) ^ 2) *
            (c * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2))))
          = 2 * c ^ 2 / ((1 + (c * (Real.sin (θ / 2) / Real.cos (θ / 2)) + s) ^ 2) *
              Real.cos (θ / 2) ^ 2) := by
            rw [Real.tan_eq_sin_div_cos]; field_simp [hu_den, hch]; ring
        _ = 2 * c ^ 2 / (c * (c + s * Real.sin θ)) := by rw [hden_u]
        _ = 2 * c / (c + s * Real.sin θ) := by field_simp [hc_pos.ne', hden]
    rw [ht1_eq]
    field_simp [hden]
    ring
  have hint : IntervalIntegrable
      (fun θ ↦ 2 * s ^ 2 * Real.cos θ ^ 2 / (c + s * Real.sin θ) ^ 2)
      volume (-(π / 2)) (π / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro θ _
    exact pow_ne_zero 2 (hden_pos θ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  -- Evaluate `F (π / 2) - F (-(π / 2))`!
  have htan_pos : Real.tan ((π / 2) / 2) = 1 := by
    have : (π / 2) / 2 = π / 4 := by ring
    rw [this, Real.tan_pi_div_four]
  have htan_neg : Real.tan ((-(π / 2)) / 2) = -1 := by
    have : (-(π / 2)) / 2 = -(π / 4) := by ring
    rw [this, Real.tan_neg, Real.tan_pi_div_four]
  have hcos_p : Real.cos (π / 2) = 0 := Real.cos_pi_div_two
  have hcos_n : Real.cos (-(π / 2)) = 0 := by rw [Real.cos_neg, Real.cos_pi_div_two]
  have hexp_pos : c + s = Real.exp r := by
    simp only [c, s, Real.cosh_eq, Real.sinh_eq]; ring
  have hexp_neg : c * (-1) + s = -(Real.exp r)⁻¹ := by
    simp only [c, s, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]; ring
  have harctan_sum : Real.arctan (Real.exp r) + Real.arctan (Real.exp r)⁻¹ = π / 2 := by
    have htan_eq : Real.tan (π / 2 - Real.arctan (Real.exp r)) =
        Real.tan (Real.arctan (Real.exp r)⁻¹) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
        ← inv_div, ← Real.tan_eq_sin_div_cos, Real.tan_arctan, Real.tan_arctan]
    have h1 : π / 2 - Real.arctan (Real.exp r) ∈ Set.Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith [Real.arctan_lt_pi_div_two (Real.exp r), Real.pi_pos],
        by linarith [Real.arctan_pos.mpr (Real.exp_pos r)]⟩
    have h2 : Real.arctan (Real.exp r)⁻¹ ∈ Set.Ioo (-(π / 2)) (π / 2) :=
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have heq := Real.strictMonoOn_tan.injOn h1 h2 htan_eq
    linarith
  have hcosh_half : c - 1 = 2 * Real.sinh (r / 2) ^ 2 := by
    have h1 := Real.cosh_two_mul (r / 2)
    have h2 := Real.cosh_sq_sub_sinh_sq (r / 2)
    have h3 : 2 * (r / 2) = r := by ring
    rw [h3] at h1
    dsimp only [c]
    linarith
  simp only [F, htan_pos, htan_neg, hcos_p, hcos_n, mul_zero, zero_div, sub_zero, mul_one,
    hexp_pos, hexp_neg, Real.arctan_neg]
  linear_combination 4 * c * harctan_sum + 2 * π * hcosh_half

/-- **Exact hyperbolic area of a closed disk in `ℍ`**: for every center `z : ℍ` and radius `r ≥ 0`,
`volume (closedBall z r) = ENNReal.ofReal (4 * π * sinh (r / 2) ^ 2)`. -/
theorem volume_closedBall_eq (z : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall z r) = ENNReal.ofReal (4 * π * Real.sinh (r / 2) ^ 2) := by
  -- By `PSL(2, ℝ)` transitivity and measure invariance, reduce to `z = I`!
  suffices hI : volume (Metric.closedBall UpperHalfPlane.I r) =
      ENNReal.ofReal (4 * π * Real.sinh (r / 2) ^ 2) by
    obtain ⟨g, hg⟩ : ∃ g : PSL(2, ℝ), g • UpperHalfPlane.I = z := by
      by_cases hz : z = UpperHalfPlane.I
      · exact ⟨1, by simp [hz]⟩
      · exact ⟨geodesicBetween z UpperHalfPlane.I,
          by simpa [geodesicLine_zero] using geodesicLine_geodesicBetween_zero z UpperHalfPlane.I⟩
    have hsmul : Metric.closedBall z r = g • Metric.closedBall UpperHalfPlane.I r := by
      ext u
      simp only [Metric.mem_closedBall, Set.mem_smul_set]
      constructor
      · intro hu
        refine ⟨g⁻¹ • u, ?_, smul_inv_smul g u⟩
        rw [← (isometry_smul ℍ g).dist_eq, smul_inv_smul, hg]
        exact hu
      · rintro ⟨w, hw, rfl⟩
        rwa [← hg, (isometry_smul ℍ g).dist_eq]
    rw [hsmul, MeasureTheory.measure_smul, hI]
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Metric.closedBall_zero]
  set c := Real.cosh r
  set s := Real.sinh r
  have hc_pos : 0 < c := Real.cosh_pos r
  have hs_pos : 0 < s := Real.sinh_pos_iff.mpr hr_pos
  have hcs_sq : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
  have hcs_lt : s < c := Real.sinh_lt_cosh r
  -- `((↑) : ℍ → ℂ) '' closedBall I r = closedBall ⟨0, cosh r⟩ (sinh r)`!
  have himage_disk : ((↑) : ℍ → ℂ) '' Metric.closedBall UpperHalfPlane.I r =
      Metric.closedBall ⟨0, c⟩ s := by
    have h := UpperHalfPlane.image_coe_closedBall UpperHalfPlane.I r
    have hcen : ((UpperHalfPlane.I.center r : ℍ) : ℂ) = ⟨0, c⟩ := by
      apply Complex.ext <;> simp [UpperHalfPlane.center, c]
    simpa [hcen, UpperHalfPlane.I_im, s] using h
  -- Rewrite in real coordinates `(x, y)` via `Complex.measurableEquivRealProd`
  set R : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - c) ^ 2 ≤ s ^ 2} with hR
  have hRm : MeasurableSet R := measurableSet_le (by fun_prop) measurable_const
  have himage : ((↑) : ℍ → ℂ) '' Metric.closedBall UpperHalfPlane.I r =
      Complex.measurableEquivRealProd ⁻¹' R := by
    rw [himage_disk]
    ext w
    simp only [Metric.mem_closedBall, Complex.dist_eq, Set.mem_preimage,
      Complex.measurableEquivRealProd_apply, hR, Set.mem_ofPred_eq]
    rw [← sq_le_sq₀ (norm_nonneg _) hs_pos.le, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, sub_zero]
    constructor <;> intro h <;> nlinarith
  set F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ (((1 / ‖p.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) with hF
  have hFm : Measurable F := by fun_prop
  -- Integrate over `x` FIRST, then `y` (using `lintegral_prod_symm`)!
  have hinner : ∀ y : ℝ, ∫⁻ x, R.indicator F (x, y) =
      (Set.Icc (c - s) (c + s)).indicator
        (fun y ↦ ENNReal.ofReal (2 * Real.sqrt (s ^ 2 - (y - c) ^ 2) / y ^ 2)) y := by
    intro y
    by_cases hy : y ∈ Set.Icc (c - s) (c + s)
    · have hy_pos : 0 < y := by linarith [hy.1, hcs_lt]
      have hrad_nonneg : 0 ≤ s ^ 2 - (y - c) ^ 2 := by nlinarith [hy.1, hy.2]
      set a := Real.sqrt (s ^ 2 - (y - c) ^ 2)
      have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
      have hslice : (fun x ↦ R.indicator F (x, y)) =
          (Set.Icc (-a) a).indicator (fun _ ↦ (((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) := by
        funext x
        simp only [Set.indicator_apply, hR, Set.mem_ofPred_eq, Set.mem_Icc, hF]
        have hiff : x ^ 2 + (y - c) ^ 2 ≤ s ^ 2 ↔ -a ≤ x ∧ x ≤ a := by
          rw [← abs_le, ← sq_le_sq₀ (abs_nonneg x) ha_nonneg, sq_abs, Real.sq_sqrt hrad_nonneg]
          constructor <;> intro h <;> linarith
        by_cases h : x ^ 2 + (y - c) ^ 2 ≤ s ^ 2
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
      rw [hslice, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
        Set.indicator_of_mem hy]
      have hnorm : (((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / y ^ 2) := by
        rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
        congr 1
        apply NNReal.coe_injective
        push_cast
        simp [Real.norm_of_nonneg hy_pos.le]
      rw [hnorm, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · have hslice : (fun x ↦ R.indicator F (x, y)) = fun _ ↦ 0 := by
        funext x
        simp only [Set.indicator_apply, hR, Set.mem_ofPred_eq, ite_eq_right_iff]
        intro h
        exfalso
        apply hy
        have hsq : (y - c) ^ 2 ≤ s ^ 2 := by nlinarith [sq_nonneg x]
        have habs : |y - c| ≤ s := by
          rw [← sq_le_sq₀ (abs_nonneg _) hs_pos.le, sq_abs]; exact hsq
        rw [abs_le] at habs
        exact ⟨by linarith, by linarith⟩
      rw [hslice, lintegral_zero, Set.indicator_of_notMem hy]
  rw [UpperHalfPlane.volume_eq_lintegral, himage]
  refine (Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding F _).trans ?_
  rw [Measure.volume_eq_prod, ← lintegral_indicator hRm,
    lintegral_prod_symm _ (hFm.indicator hRm).aemeasurable]
  simp_rw [hinner]
  have hcont : ContinuousOn (fun y : ℝ ↦ 2 * Real.sqrt (s ^ 2 - (y - c) ^ 2) / y ^ 2)
      (Set.Icc (c - s) (c + s)) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro y hy
    exact pow_ne_zero 2 (by linarith [hy.1, hcs_lt])
  rw [lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc fun y _ ↦ by positivity),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : c - s ≤ c + s)]
  congr 1
  -- Change of variables `y = c + s * sin θ` on `[-π / 2, π / 2]`!
  let φ : ℝ → ℝ := fun θ ↦ c + s * Real.sin θ
  have hφ_deriv : ∀ θ ∈ Set.uIcc (-(π / 2)) (π / 2), HasDerivAt φ (s * Real.cos θ) θ :=
    fun θ _ ↦ ((Real.hasDerivAt_sin θ).const_mul s).const_add c
  have hφ_cont : ContinuousOn (fun θ ↦ s * Real.cos θ) (Set.uIcc (-(π / 2)) (π / 2)) := by
    fun_prop
  have hφ_maps : Set.MapsTo φ (Set.uIcc (-(π / 2)) (π / 2)) (Set.Icc (c - s) (c + s)) := by
    intro θ _
    exact ⟨by nlinarith [Real.neg_one_le_sin θ], by nlinarith [Real.sin_le_one θ]⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ_cont
    (hcont.mono (by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
      intro y hy
      rcases hy with ⟨θ, hθ, rfl⟩
      exact hφ_maps (by rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; exact hθ)))
  --Wait: let's check `φ (-(π / 2)) = c - s` and `φ (π / 2) = c + s`!
  have hφ_lo : φ (-(π / 2)) = c - s := by simp [φ, sub_eq_add_neg]
  have hφ_hi : φ (π / 2) = c + s := by simp [φ]
  rw [hφ_lo, hφ_hi] at hsub
  rw [← hsub, ← integral_disk_trig hr_pos]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
  have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
  have hrad : Real.sqrt (s ^ 2 - (φ θ - c) ^ 2) = s * Real.cos θ := by
    have h1 : s ^ 2 - (φ θ - c) ^ 2 = (s * Real.cos θ) ^ 2 := by
      simp only [φ]
      linear_combination -s ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [h1, Real.sqrt_sq (mul_nonneg hs_pos.le hcos_nonneg)]
  dsimp only [Function.comp_apply]
  rw [hrad]
  simp only [φ]
  ring

/-- **Lemma 8 (`lem:perim-area`, quantitative bounds, `main.tex:260-263`)**: For any hyperbolic
circle of radius `r ≥ 0`, its area `A = (volume (closedBall z r)).toReal` and perimeter
`p = 2 * π * sinh r` satisfy `p - 2 * π ≤ A ∧ A ≤ p`. -/
theorem lemma_perim_area_bounds (z : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    2 * π * Real.sinh r - 2 * π ≤ (volume (Metric.closedBall z r)).toReal ∧
      (volume (Metric.closedBall z r)).toReal ≤ 2 * π * Real.sinh r := by
  rw [volume_closedBall_eq z hr, ENNReal.toReal_ofReal (by positivity)]
  have harea : 4 * π * Real.sinh (r / 2) ^ 2 = 2 * π * (Real.cosh r - 1) := by
    have h1 := Real.cosh_two_mul (r / 2)
    have h2 := Real.cosh_sq_sub_sinh_sq (r / 2)
    have h3 : 2 * (r / 2) = r := by ring
    rw [h3] at h1
    have h4 : 2 * Real.sinh (r / 2) ^ 2 = Real.cosh r - 1 := by linarith
    rw [← h4]; ring
  rw [harea]
  have hlt : Real.sinh r < Real.cosh r := Real.sinh_lt_cosh r
  have hdiff : Real.cosh r - Real.sinh r = Real.exp (-r) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hexp_le1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  constructor <;> nlinarith [Real.pi_pos, hlt, hdiff, hexp_le1]

/-- **Lemma 8 (`lem:perim-area`, asymptotic form, `main.tex:260-263`)**: Every hyperbolic circle
of perimeter `p = 2 * π * sinh r` has area `p + o(p)` as `r → ∞` (equivalently `p → ∞`). -/
theorem lemma_perim_area (z : ℍ) :
    (fun r : ℝ ↦ (volume (Metric.closedBall z r)).toReal - 2 * π * Real.sinh r) =o[atTop]
      (fun r : ℝ ↦ 2 * π * Real.sinh r) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Filter.eventually_ge_atTop (max 1 (Real.log (4 / c + 1)))] with r hr
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr_log : Real.log (4 / c + 1) ≤ r := (le_max_right _ _).trans hr
  have hb := lemma_perim_area_bounds z (by linarith : 0 ≤ r)
  have habs : |(volume (Metric.closedBall z r)).toReal - 2 * π * Real.sinh r| ≤ 2 * π := by
    rw [abs_le]; constructor <;> linarith [hb.1, hb.2, Real.pi_pos]
  have hsh_ge : Real.exp r / 4 ≤ Real.sinh r := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-r) ≤ Real.exp r / 2 := by
      have h2 : 2 ≤ Real.exp (2 * r) := by
        have := Real.add_one_le_exp (2 * r)
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-r)).le
      have h4 : Real.exp (2 * r) * Real.exp (-r) = Real.exp r := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h4] at h3
      linarith
    linarith
  have hexp_ge : 4 / c + 1 ≤ Real.exp r := by
    have hpos : 0 < 4 / c + 1 := by positivity
    exact (Real.log_le_iff_le_exp hpos).mp hr_log
  have hsh_pos : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * π * Real.sinh r)]
  have h1 : 1 ≤ c * Real.sinh r := by
    have hdiv : 1 / c = (4 / c) / 4 := by ring
    have h2 : 1 / c ≤ Real.sinh r := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hc.le
    rwa [mul_one_div_cancel hc.ne'] at h3
  nlinarith [Real.pi_pos]

/-! ### 2. Hyperbolic Volume Packing Bound -/

/-- **Hyperbolic disk packing bound**: If a finite set `S : Finset ℍ` is contained in
`closedBall z R` (`R ≥ 0`) and its points are pairwise at distance at least `c > 0`, then
`S.card * sinh (c / 6) ^ 2 ≤ sinh ((R + c / 3) / 2) ^ 2`. -/
theorem card_le_of_subset_closedBall_of_pairwise_dist {S : Finset ℍ} {z : ℍ} {R c : ℝ}
    (hR : 0 ≤ R) (hc : 0 < c)
    (hsub : ∀ x ∈ S, x ∈ Metric.closedBall z R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c ≤ dist x y) :
    (S.card : ℝ) * Real.sinh (c / 6) ^ 2 ≤ Real.sinh ((R + c / 3) / 2) ^ 2 := by
  have hdisj : Set.PairwiseDisjoint (S : Set ℍ) (fun x ↦ Metric.closedBall x (c / 3)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro w hwx hwy
    have h1 := hsep x hx y hy hxy
    have h2 : dist x y ≤ dist x w + dist w y := dist_triangle x w y
    rw [Metric.mem_closedBall, dist_comm] at hwx
    rw [Metric.mem_closedBall] at hwy
    linarith
  have hunion : (⋃ x ∈ S, Metric.closedBall x (c / 3)) ⊆ Metric.closedBall z (R + c / 3) := by
    intro w hw
    simp only [Set.mem_iUnion, Metric.mem_closedBall] at hw ⊢
    rcases hw with ⟨x, hx, hwx⟩
    have hxz : dist x z ≤ R := Metric.mem_closedBall.mp (hsub x hx)
    linarith [dist_triangle w x z]
  have hmeas : ∀ x ∈ (S : Set ℍ), MeasurableSet (Metric.closedBall x (c / 3)) :=
    fun _ _ ↦ Metric.isClosed_closedBall.measurableSet
  have hvol_sum : ∑ x ∈ S, volume (Metric.closedBall x (c / 3)) ≤
      volume (Metric.closedBall z (R + c / 3)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj hmeas]
    exact MeasureTheory.measure_mono hunion
  have hvol_each : ∀ x ∈ S, volume (Metric.closedBall x (c / 3)) =
      ENNReal.ofReal (4 * π * Real.sinh (c / 6) ^ 2) := fun x _ ↦ by
    rw [volume_closedBall_eq x (by positivity), show (c / 3) / 2 = c / 6 by ring]
  have hvol_big : volume (Metric.closedBall z (R + c / 3)) =
      ENNReal.ofReal (4 * π * Real.sinh ((R + c / 3) / 2) ^ 2) :=
    volume_closedBall_eq z (by positivity)
  rw [Finset.sum_congr rfl hvol_each, Finset.sum_const, nsmul_eq_mul, hvol_big] at hvol_sum
  have hnat : (S.card : ℝ≥0∞) * ENNReal.ofReal (4 * π * Real.sinh (c / 6) ^ 2) =
      ENNReal.ofReal ((S.card : ℝ) * (4 * π * Real.sinh (c / 6) ^ 2)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hnat] at hvol_sum
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_sum
  nlinarith [Real.pi_pos]

/-- Convenient `Finset` cardinality bound inside any hyperbolic closed ball of radius `R ≥ 0`
with separation `c > 0`: `S.card * sinh (c / 6) ^ 2 ≤ exp (R + c / 3) / 2`. -/
theorem card_mul_sinh_sq_le_exp_of_subset_closedBall {S : Finset ℍ} {z : ℍ} {R c : ℝ}
    (hR : 0 ≤ R) (hc : 0 < c)
    (hsub : ∀ x ∈ S, x ∈ Metric.closedBall z R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c ≤ dist x y) :
    (S.card : ℝ) * Real.sinh (c / 6) ^ 2 ≤ Real.exp (R + c / 3) / 2 := by
  have h1 := card_le_of_subset_closedBall_of_pairwise_dist hR hc hsub hsep
  have h2 : Real.sinh ((R + c / 3) / 2) ^ 2 ≤ Real.exp (R + c / 3) / 2 := by
    have hch : 2 * Real.sinh ((R + c / 3) / 2) ^ 2 = Real.cosh (R + c / 3) - 1 := by
      have ha := Real.cosh_two_mul ((R + c / 3) / 2)
      have hb := Real.cosh_sq_sub_sinh_sq ((R + c / 3) / 2)
      have hc' : 2 * ((R + c / 3) / 2) = R + c / 3 := by ring
      rw [hc'] at ha; linarith
    have hcle : Real.cosh (R + c / 3) - 1 ≤ Real.exp (R + c / 3) := by
      rw [Real.cosh_eq]
      have hpos : Real.exp (-(R + c / 3)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith [Real.exp_pos (R + c / 3)]
    linarith
  exact h1.trans h2

/-! ### 3. Lemma 9 (`lem:quadrants`) and Bisector Crossing Geometry -/

/-- Exact formula for `sideForm (↑(rotation θ)) z`:
`sideForm (↑(rotation θ)) z = Real.sin θ * Real.cos θ * (Complex.normSq z - 1) +
  (Real.cos θ ^ 2 - Real.sin θ ^ 2) * z.re`. -/
private theorem sideForm_rotation (θ : ℝ) (z : ℂ) :
    sideForm (↑(Matrix.SpecialLinearGroup.rotation θ) : PSL(2, ℝ)) z =
      Real.sin θ * Real.cos θ * (Complex.normSq z - 1) +
        (Real.cos θ ^ 2 - Real.sin θ ^ 2) * z.re := by
  rw [sideForm_mk]
  have h00 :
      (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = Real.cos θ := by
    rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
  have h01 :
      (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = Real.sin θ := by
    rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
  have h10 :
      (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -Real.sin θ := by
    rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
  have h11 :
      (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = Real.cos θ := by
    rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
  rw [h00, h01, h10, h11]
  ring

/-- `sideForm` of `rotation (π / 4)` is `(Complex.normSq z - 1) / 2`. -/
private theorem sideForm_rotation_pi_div_four (z : ℂ) :
    sideForm (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ)) z =
      (Complex.normSq z - 1) / 2 := by
  rw [sideForm_rotation, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    nlinarith
  rw [h2]; ring

/-- `sideForm` of `rotation (π / 8)` is `(1 / (2 * √2)) * (Complex.normSq z + 2 * z.re - 1)`. -/
private theorem sideForm_rotation_pi_div_eight (z : ℂ) :
    sideForm (↑(Matrix.SpecialLinearGroup.rotation (π / 8)) : PSL(2, ℝ)) z =
      (Real.sqrt 2 / 4) * (Complex.normSq z + 2 * z.re - 1) := by
  rw [sideForm_rotation]
  have hsin2 : Real.sin (π / 8) * Real.cos (π / 8) = Real.sqrt 2 / 4 := by
    have h1 := Real.sin_two_mul (π / 8)
    have h2 : 2 * (π / 8) = π / 4 := by ring
    rw [h2, Real.sin_pi_div_four] at h1
    linarith
  have hcos2 : Real.cos (π / 8) ^ 2 - Real.sin (π / 8) ^ 2 = Real.sqrt 2 / 2 := by
    have h1 := Real.cos_two_mul (π / 8)
    have h2 : 2 * (π / 8) = π / 4 := by ring
    rw [h2, Real.cos_pi_div_four] at h1
    have hsc := Real.sin_sq_add_cos_sq (π / 8)
    linarith
  rw [hsin2, hcos2]
  ring

/-- `rotation (θ + π)` defines the same element of `PSL(2, ℝ)` as `rotation θ`. -/
private theorem pslMk_rotation_add_pi (θ : ℝ) :
    (↑(Matrix.SpecialLinearGroup.rotation (θ + π)) : PSL(2, ℝ)) =
      (↑(Matrix.SpecialLinearGroup.rotation θ) : PSL(2, ℝ)) := by
  rw [QuotientGroup.eq, Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  right
  rw [inv_mul_eq_iff_eq_mul, mul_neg_one]
  ext i j
  change (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) i j =
    -(Matrix.SpecialLinearGroup.rotation (θ + π) : Matrix (Fin 2) (Fin 2) ℝ) i j
  rw [Matrix.SpecialLinearGroup.coe_rotation, Matrix.SpecialLinearGroup.coe_rotation]
  fin_cases i <;> fin_cases j <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Every `PSL(2, ℝ)` element `k` fixing `UpperHalfPlane.I` with `geodesicAngle 1 k = π / 2` is
either `rotation (π / 4)` or `rotation (π / 4) * TauCeti.pslS`. -/
private theorem eq_rotation_pi_div_four_or_mul_pslS {k : PSL(2, ℝ)}
    (hkI : k • UpperHalfPlane.I = UpperHalfPlane.I) (hang : geodesicAngle 1 k = π / 2) :
    k = (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ)) ∨
      k = (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ)) * TauCeti.pslS := by
  obtain ⟨θ, rfl⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I hkI
  -- Shift `θ` by an integer multiple of `π` into `(-π / 2, π / 2]`!
  have hshift : ∀ n : ℤ,
      (↑(Matrix.SpecialLinearGroup.rotation (θ + n * π)) : PSL(2, ℝ)) =
        (↑(Matrix.SpecialLinearGroup.rotation θ) : PSL(2, ℝ)) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show θ + ((m : ℤ) + 1 : ℤ) * π = (θ + (m : ℤ) * π) + π by push_cast; ring,
        pslMk_rotation_add_pi, ih]
    | pred m ih =>
      have h1 := pslMk_rotation_add_pi (θ + (-(m : ℤ) - 1 : ℤ) * π)
      rw [show θ + (-(m : ℤ) - 1 : ℤ) * π + π = θ + (-(m : ℤ) : ℤ) * π by push_cast; ring] at h1
      exact h1.symm.trans ih
  set m : ℤ := ⌊(θ + π / 2) / π⌋
  set φ : ℝ := θ - m * π
  have hφ_eq : (↑(Matrix.SpecialLinearGroup.rotation φ) : PSL(2, ℝ)) =
      (↑(Matrix.SpecialLinearGroup.rotation θ) : PSL(2, ℝ)) := by
    simpa [φ, sub_eq_add_neg, neg_mul] using hshift (-m)
  have hφ_lo : -(π / 2) ≤ φ := by
    have h1 : (m : ℝ) ≤ (θ + π / 2) / π := Int.floor_le _
    have h2 := mul_le_mul_of_nonneg_right h1 Real.pi_pos.le
    rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at h2
    dsimp only [φ]; linarith
  have hφ_hi : φ ≤ π / 2 := by
    have h1 : (θ + π / 2) / π < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 Real.pi_pos
    rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at h2
    dsimp only [φ]; linarith
  have hφ_abs : |φ| ≤ π / 2 := abs_le.mpr ⟨hφ_lo, hφ_hi⟩
  rw [← hφ_eq] at hang ⊢
  rw [geodesicAngle_one_rotation hφ_abs] at hang
  have hcases : φ = π / 4 ∨ φ = -(π / 4) := eq_or_eq_neg_of_abs_eq (by linarith)
  rcases hcases with hφ | hφ
  · left; rw [hφ]
  · right
    rw [hφ, ← Matrix.SpecialLinearGroup.pslMk_rotation_pi_div_two, ← QuotientGroup.mk_mul,
      ← Matrix.SpecialLinearGroup.rotation_add,
      show π / 4 + π / 2 = -(π / 4) + π by ring, pslMk_rotation_add_pi]

/-- Normal-form version of Lemma 9 (`lem:quadrants`) for `g₁ = 1`, `g₂ = rotation (π / 4)`, and
bisector `gD = rotation (π / 8)`: every geodesic segment from
`closure (leftHalfPlane 1) ∩ closure (leftHalfPlane (rotation (π / 4)))` to
`closure (rightHalfPlane 1) ∩ closure (rightHalfPlane (rotation (π / 4)))` crosses
`range (geodesicLine (rotation (π / 8)))` at a point `q` with `dist I q ≤ log (1 + √2)`. -/
private theorem quadrants_bisector_normal_form {z w : ℍ}
    (hz1 : z ∈ closure (leftHalfPlane (1 : PSL(2, ℝ))))
    (hz2 : z ∈ closure (leftHalfPlane (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ))))
    (hw1 : w ∈ closure (rightHalfPlane (1 : PSL(2, ℝ))))
    (hw2 : w ∈ closure
      (rightHalfPlane (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ)))) :
    ∃ q ∈ geodesicSegment z w ∩
        Set.range (geodesicLine (↑(Matrix.SpecialLinearGroup.rotation (π / 8)) : PSL(2, ℝ))),
      dist UpperHalfPlane.I q ≤ Real.log (1 + Real.sqrt 2) := by
  have hz_re : z.re ≤ 0 := by
    rw [mem_closure_leftHalfPlane_iff_sideForm_nonpos, sideForm_one] at hz1
    exact hz1
  have hz_ns : Complex.normSq (z : ℂ) ≤ 1 := by
    rw [mem_closure_leftHalfPlane_iff_sideForm_nonpos, sideForm_rotation_pi_div_four] at hz2
    linarith
  have hw_re : 0 ≤ w.re := by
    rw [mem_closure_rightHalfPlane_iff, inv_one, one_smul] at hw1
    exact hw1
  have hw_ns : 1 ≤ Complex.normSq (w : ℂ) := by
    have hnot : ¬ (w ∈ leftHalfPlane (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ))) :=
      Set.disjoint_left.mp (disjoint_leftHalfPlane_closure_rightHalfPlane _)
        |>.mt (fun h ↦ h hw2)
    rw [mem_leftHalfPlane_iff_sideForm_neg, sideForm_rotation_pi_div_four] at hnot
    linarith
  -- In `parabolaMap` coordinates `(X, Y) = (re, normSq)`, the bisector is `2 * X + Y = 1`!
  set fz : ℝ := 2 * z.re + Complex.normSq (z : ℂ) - 1
  set fw : ℝ := 2 * w.re + Complex.normSq (w : ℂ) - 1
  have hfz : fz ≤ 0 := by dsimp only [fz]; linarith
  have hfw : 0 ≤ fw := by dsimp only [fw]; linarith
  -- Find `t ∈ [0, 1]` with `(1 - t) * fz + t * fw = 0`:
  obtain ⟨t, ht0, ht1, htf⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * fz + t * fw = 0 := by
    rcases eq_or_lt_of_le (show 0 ≤ fw - fz by linarith) with heq | hpos
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · refine ⟨(-fz) / (fw - fz), div_nonneg (by linarith) hpos.le,
        (div_le_one hpos).mpr (by linarith), ?_⟩
      field_simp [hpos.ne']; ring
  have hq_mem_img : (1 - t) • parabolaMap z + t • parabolaMap w ∈
      parabolaMap '' geodesicSegment z w := by
    rw [parabolaMap_image_geodesicSegment]
    exact ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩
  rcases hq_mem_img with ⟨q, hq_seg, hq_eq⟩
  have hq_re : q.re = (1 - t) * z.re + t * w.re := by
    have := congrArg Complex.re hq_eq
    simpa [parabolaMap_re, Complex.add_re, Complex.smul_re] using this
  have hq_ns : Complex.normSq (q : ℂ) =
      (1 - t) * Complex.normSq (z : ℂ) + t * Complex.normSq (w : ℂ) := by
    have := congrArg Complex.im hq_eq
    simpa [parabolaMap_im, Complex.add_im, Complex.smul_im] using this
  have hq_line_eq : 2 * q.re + Complex.normSq (q : ℂ) = 1 := by
    have hcalc : 2 * q.re + Complex.normSq (q : ℂ) - 1 = (1 - t) * fz + t * fw := by
      rw [hq_re, hq_ns]; dsimp only [fz, fw]; ring
    linarith
  have hq_on_D : q ∈
      Set.range (geodesicLine (↑(Matrix.SpecialLinearGroup.rotation (π / 8)) : PSL(2, ℝ))) := by
    rw [mem_range_geodesicLine_iff_sideForm_eq_zero, sideForm_rotation_pi_div_eight,
      UpperHalfPlane.coe_re]
    rw [show Complex.normSq (q : ℂ) + 2 * q.re - 1 = 0 by linarith, mul_zero]
  -- Key bounds `-1 ≤ q.re ≤ 1 / 3`!
  have hz_gt_neg1 : -1 < z.re := by
    have h1 : z.re ^ 2 < Complex.normSq (z : ℂ) := by
      rw [Complex.normSq_apply, coe_re, coe_im]; nlinarith [z.im_pos]
    nlinarith
  have hq_ge : -1 ≤ q.re := by
    rw [hq_re]; nlinarith
  have hz_yx : 0 ≤ Complex.normSq (z : ℂ) - z.re := by
    have : 0 ≤ Complex.normSq (z : ℂ) := Complex.normSq_nonneg _
    linarith
  have hw_yx : 0 ≤ Complex.normSq (w : ℂ) - w.re := by
    have h1 : w.re ^ 2 < Complex.normSq (w : ℂ) := by
      rw [Complex.normSq_apply, coe_re, coe_im]; nlinarith [w.im_pos]
    by_cases hw1' : w.re ≤ 1
    · linarith
    · push Not at hw1'; nlinarith
  have hq_yx : 0 ≤ Complex.normSq (q : ℂ) - q.re := by
    rw [hq_re, hq_ns]
    nlinarith
  have hq_le : q.re ≤ 1 / 3 := by linarith
  -- Deduce `cosh (dist I q) ≤ √2 = cosh (log (1 + √2))`!
  have hcosh_le : Real.cosh (dist UpperHalfPlane.I q) ≤ Real.cosh (Real.log (1 + Real.sqrt 2)) := by
    have hcosh_log : Real.cosh (Real.log (1 + Real.sqrt 2)) = Real.sqrt 2 := by
      have hpos : 0 < 1 + Real.sqrt 2 := by positivity
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hpos]
      have hinv : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 := by
        rw [inv_eq_iff_eq_inv]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        field_simp [hpos.ne', (show Real.sqrt 2 - 1 ≠ 0 by nlinarith [Real.sqrt_nonneg 2])]
        nlinarith
      rw [hinv]; ring
    rw [hcosh_log, UpperHalfPlane.cosh_dist']
    simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, zero_sub, neg_sq, mul_one]
    have hq_im_sq : q.im ^ 2 = 1 - 2 * q.re - q.re ^ 2 := by
      have h1 : q.re ^ 2 + q.im ^ 2 = Complex.normSq (q : ℂ) := by
        rw [Complex.normSq_apply, coe_re, coe_im]; ring
      linarith
    have hnum_eq : q.re ^ 2 + 1 ^ 2 + q.im ^ 2 = 2 * (1 - q.re) := by linarith
    have hlhs_eq : (q.re ^ 2 + 1 ^ 2 + q.im ^ 2) / (2 * q.im) = (1 - q.re) / q.im := by
      rw [hnum_eq]; field_simp [q.im_pos.ne']
    rw [hlhs_eq, div_le_iff₀ q.im_pos]
    have hsq_ineq : (1 - q.re) ^ 2 ≤ (Real.sqrt 2 * q.im) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, hq_im_sq]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q.re + 1 by linarith)
        (show 3 * q.re - 1 ≤ 0 by linarith)]
    exact le_of_sq_le_sq hsq_ineq (mul_nonneg (Real.sqrt_nonneg 2) q.im_pos.le)
  have hdist_le : dist UpperHalfPlane.I q ≤ Real.log (1 + Real.sqrt 2) := by
    by_contra hgt; push Not at hgt
    have hlog_nonneg : 0 ≤ Real.log (1 + Real.sqrt 2) :=
      Real.log_nonneg (by linarith [Real.sqrt_nonneg 2])
    exact (cosh_strictMonoOn_nonneg hlog_nonneg hgt).not_ge hcosh_le
  exact ⟨q, ⟨hq_seg, hq_on_D⟩, hdist_le⟩

/-- **Bisector crossing version of Lemma 9** (used in Theorem 7): given two perpendicular geodesic
lines `g₁, g₂` crossing at `x = geodesicLine g₁ t₁ = geodesicLine g₂ t₂` with
`geodesicAngle (g₁ * dilation t₁) (g₂ * dilation t₂) = π / 2`, there exists a bisecting geodesic
line `gD` through `x` (`geodesicLine gD 0 = x`) separating the opposite quadrants
`closure (leftHalfPlane g₁) ∩ closure (leftHalfPlane g₂)` and
`closure (rightHalfPlane g₁) ∩ closure (rightHalfPlane g₂)` such that every geodesic segment
between them meets `range (geodesicLine gD)` within distance `log (1 + √2)` of `x`. -/
theorem exists_bisector_crossing_quadrants {g₁ g₂ : PSL(2, ℝ)} {t₁ t₂ : ℝ} {x : ℍ}
    (hx1 : geodesicLine g₁ t₁ = x) (hx2 : geodesicLine g₂ t₂ = x)
    (hperp : geodesicAngle (g₁ * ↑(Matrix.SpecialLinearGroup.dilation t₁))
      (g₂ * ↑(Matrix.SpecialLinearGroup.dilation t₂)) = π / 2) :
    ∃ gD : PSL(2, ℝ),
      geodesicLine gD 0 = x ∧
      (∀ z, z ∈ closure (leftHalfPlane g₁) → z ∈ closure (leftHalfPlane g₂) →
        z ∈ closure (leftHalfPlane gD)) ∧
      (∀ w, w ∈ closure (rightHalfPlane g₁) → w ∈ closure (rightHalfPlane g₂) →
        w ∈ closure (rightHalfPlane gD)) ∧
      (∀ z w,
        z ∈ closure (leftHalfPlane g₁) → z ∈ closure (leftHalfPlane g₂) →
        w ∈ closure (rightHalfPlane g₁) → w ∈ closure (rightHalfPlane g₂) →
        ∃ q ∈ geodesicSegment z w ∩ Set.range (geodesicLine gD),
          dist x q ≤ Real.log (1 + Real.sqrt 2)) := by
  set a₁ : PSL(2, ℝ) := g₁ * ↑(Matrix.SpecialLinearGroup.dilation t₁)
  set a₂ : PSL(2, ℝ) := g₂ * ↑(Matrix.SpecialLinearGroup.dilation t₂)
  have ha1_0 : geodesicLine a₁ 0 = x := by
    rw [geodesicLine_mul_dilation, add_zero]; exact hx1
  have ha2_0 : geodesicLine a₂ 0 = x := by
    rw [geodesicLine_mul_dilation, add_zero]; exact hx2
  have ha1_left : leftHalfPlane a₁ = leftHalfPlane g₁ := leftHalfPlane_mul_dilation g₁ t₁
  have ha1_right : rightHalfPlane a₁ = rightHalfPlane g₁ := rightHalfPlane_mul_dilation g₁ t₁
  have ha2_left : leftHalfPlane a₂ = leftHalfPlane g₂ := leftHalfPlane_mul_dilation g₂ t₂
  have ha2_right : rightHalfPlane a₂ = rightHalfPlane g₂ := rightHalfPlane_mul_dilation g₂ t₂
  set k : PSL(2, ℝ) := a₁⁻¹ * a₂
  have hkI : k • UpperHalfPlane.I = UpperHalfPlane.I := by
    have h1 : a₁ • UpperHalfPlane.I = x := by simpa [geodesicLine_zero] using ha1_0
    have h2 : a₂ • UpperHalfPlane.I = x := by simpa [geodesicLine_zero] using ha2_0
    rw [mul_smul, h2, ← h1, inv_smul_smul]
  have hkang : geodesicAngle 1 k = π / 2 := by
    have h0 : geodesicLine (1 : PSL(2, ℝ)) 0 = geodesicLine k 0 := by
      simp [geodesicLine_zero, hkI]
    have hmul := geodesicAngle_mul a₁ 1 k h0
    rw [mul_one, show a₁ * k = a₂ by simp [k]] at hmul
    rw [← hmul, hperp]
  -- Helper: given `h : PSL(2, ℝ)` mapping `(s₁, s₂)`'s half-planes to `(1, rotation (π/4))`,
  -- pull back `rotation (π/8)`!
  have hpull : ∀ (s₁ s₂ h : PSL(2, ℝ)),
      h • x = UpperHalfPlane.I →
      h • leftHalfPlane s₁ = leftHalfPlane (1 : PSL(2, ℝ)) →
      h • rightHalfPlane s₁ = rightHalfPlane (1 : PSL(2, ℝ)) →
      h • leftHalfPlane s₂ =
        leftHalfPlane (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ)) →
      h • rightHalfPlane s₂ =
        rightHalfPlane (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ)) →
      ∃ gD : PSL(2, ℝ),
        geodesicLine gD 0 = x ∧
        (∀ z, z ∈ closure (leftHalfPlane s₁) → z ∈ closure (leftHalfPlane s₂) →
          z ∈ closure (leftHalfPlane gD)) ∧
        (∀ w, w ∈ closure (rightHalfPlane s₁) → w ∈ closure (rightHalfPlane s₂) →
          w ∈ closure (rightHalfPlane gD)) ∧
        (∀ z w,
          z ∈ closure (leftHalfPlane s₁) → z ∈ closure (leftHalfPlane s₂) →
          w ∈ closure (rightHalfPlane s₁) → w ∈ closure (rightHalfPlane s₂) →
          ∃ q ∈ geodesicSegment z w ∩ Set.range (geodesicLine gD),
            dist x q ≤ Real.log (1 + Real.sqrt 2)) := by
    intro s₁ s₂ h hhx hl1 hr1 hl2 hr2
    have hcl_smul : ∀ (a : PSL(2, ℝ)) (S : Set ℍ), a • closure S = closure (a • S) := fun a S ↦ by
      simpa [Set.image_smul] using (Homeomorph.smul a).image_closure S
    set r8 : PSL(2, ℝ) := ↑(Matrix.SpecialLinearGroup.rotation (π / 8))
    refine ⟨h⁻¹ * r8, ?_, ?_, ?_, ?_⟩
    · rw [geodesicLine_zero, mul_smul]
      have hr8I : r8 • UpperHalfPlane.I = UpperHalfPlane.I := by
        simp [r8, UpperHalfPlane.pslMk_smul, rotation_smul_I]
      rw [hr8I, ← hhx, inv_smul_smul]
    · intro z hz1 hz2
      have hhz1 : h • z ∈ closure (leftHalfPlane (1 : PSL(2, ℝ))) := by
        rw [← hl1, ← hcl_smul]; exact Set.smul_mem_smul_set hz1
      have hhz2 : h • z ∈
          closure (leftHalfPlane (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ))) := by
        rw [← hl2, ← hcl_smul]; exact Set.smul_mem_smul_set hz2
      have h1 : (h • z : ℍ).re ≤ 0 := by
        rwa [mem_closure_leftHalfPlane_iff_sideForm_nonpos, sideForm_one] at hhz1
      have h2 : Complex.normSq ((h • z : ℍ) : ℂ) ≤ 1 := by
        rw [mem_closure_leftHalfPlane_iff_sideForm_nonpos, sideForm_rotation_pi_div_four] at hhz2
        linarith
      have h3 : h • z ∈ closure (leftHalfPlane r8) := by
        rw [mem_closure_leftHalfPlane_iff_sideForm_nonpos, sideForm_rotation_pi_div_eight,
          UpperHalfPlane.coe_re]
        have hpos : 0 ≤ Real.sqrt 2 / 4 := by positivity
        nlinarith
      have h4 : z ∈ closure (h⁻¹ • leftHalfPlane r8) := by
        rw [← hcl_smul]
        exact ⟨h • z, h3, inv_smul_smul h z⟩
      rwa [smul_leftHalfPlane] at h4
    · intro w hw1 hw2
      have hhw1 : h • w ∈ closure (rightHalfPlane (1 : PSL(2, ℝ))) := by
        rw [← hr1, ← hcl_smul]; exact Set.smul_mem_smul_set hw1
      have hhw2 : h • w ∈
          closure (rightHalfPlane (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ))) := by
        rw [← hr2, ← hcl_smul]; exact Set.smul_mem_smul_set hw2
      have h1 : 0 ≤ (h • w : ℍ).re := by
        rwa [mem_closure_rightHalfPlane_iff, inv_one, one_smul] at hhw1
      have h2 : 1 ≤ Complex.normSq ((h • w : ℍ) : ℂ) := by
        have hnot : ¬ (h • w ∈
            leftHalfPlane (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ))) :=
          (Set.disjoint_left.mp (disjoint_leftHalfPlane_closure_rightHalfPlane _)).mt
            (fun h ↦ h hhw2)
        rw [mem_leftHalfPlane_iff_sideForm_neg, sideForm_rotation_pi_div_four] at hnot
        linarith
      have h3 : h • w ∈ closure (rightHalfPlane r8) := by
        have hnot : ¬ (h • w ∈ leftHalfPlane r8) := by
          rw [mem_leftHalfPlane_iff_sideForm_neg, sideForm_rotation_pi_div_eight,
            UpperHalfPlane.coe_re]
          have hpos : 0 ≤ Real.sqrt 2 / 4 := by positivity
          nlinarith
        rcases (Set.eq_univ_iff_forall.mp
          (rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane r8) (h • w)) with
          (hm | hm) | hm
        · exact subset_closure hm
        · rw [closure_rightHalfPlane]; exact Or.inr hm
        · exact absurd hm hnot
      have h4 : w ∈ closure (h⁻¹ • rightHalfPlane r8) := by
        rw [← hcl_smul]
        exact ⟨h • w, h3, inv_smul_smul h w⟩
      rwa [smul_rightHalfPlane] at h4
    · intro z w hz1 hz2 hw1 hw2
      have hhz1 : h • z ∈ closure (leftHalfPlane (1 : PSL(2, ℝ))) := by
        rw [← hl1, ← hcl_smul]; exact Set.smul_mem_smul_set hz1
      have hhz2 : h • z ∈
          closure (leftHalfPlane (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ))) := by
        rw [← hl2, ← hcl_smul]; exact Set.smul_mem_smul_set hz2
      have hhw1 : h • w ∈ closure (rightHalfPlane (1 : PSL(2, ℝ))) := by
        rw [← hr1, ← hcl_smul]; exact Set.smul_mem_smul_set hw1
      have hhw2 : h • w ∈
          closure (rightHalfPlane (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ))) := by
        rw [← hr2, ← hcl_smul]; exact Set.smul_mem_smul_set hw2
      obtain ⟨q', ⟨hq'_seg, hq'_D⟩, hq'_dist⟩ :=
        quadrants_bisector_normal_form hhz1 hhz2 hhw1 hhw2
      refine ⟨h⁻¹ • q', ⟨?_, ?_⟩, ?_⟩
      · rw [← smul_geodesicSegment] at hq'_seg
        rcases hq'_seg with ⟨u, hu, heq⟩
        rwa [← heq, inv_smul_smul]
      · rw [← smul_range_geodesicLine]
        exact Set.smul_mem_smul_set hq'_D
      · rw [← (isometry_smul ℍ h).dist_eq, smul_inv_smul, hhx]
        exact hq'_dist
  rcases eq_rotation_pi_div_four_or_mul_pslS hkI hkang with hk | hk
  · refine hpull g₁ g₂ a₁⁻¹ ?_ ?_ ?_ ?_ ?_
    · have h1 : a₁ • UpperHalfPlane.I = x := by simpa [geodesicLine_zero] using ha1_0
      rw [← h1, inv_smul_smul]
    · rw [← ha1_left, smul_leftHalfPlane, inv_mul_cancel]
    · rw [← ha1_right, smul_rightHalfPlane, inv_mul_cancel]
    · rw [← ha2_left, smul_leftHalfPlane, show a₁⁻¹ * a₂ = k from rfl, hk]
    · rw [← ha2_right, smul_rightHalfPlane, show a₁⁻¹ * a₂ = k from rfl, hk]
  · -- `a₁⁻¹ * a₂ = r4 * pslS`: apply `h := r4 * a₁⁻¹`, which sends `g₂ ↦ 1` and `g₁ ↦ r4`!
    set r4 : PSL(2, ℝ) := ↑(Matrix.SpecialLinearGroup.rotation (π / 4))
    have hr4_sq : r4 * r4 = TauCeti.pslS := by
      dsimp only [r4]
      rw [← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.rotation_add,
        show π / 4 + π / 4 = π / 2 by ring, Matrix.SpecialLinearGroup.pslMk_rotation_pi_div_two]
    have hmul2 : (r4 * a₁⁻¹) * a₂ = 1 := by
      rw [mul_assoc, show a₁⁻¹ * a₂ = k from rfl, hk, ← mul_assoc, hr4_sq, TauCeti.pslS_mul_self]
    have hmul1 : (r4 * a₁⁻¹) * a₁ = r4 := by rw [mul_assoc, inv_mul_cancel, mul_one]
    obtain ⟨gD, hgD0, hL, hR, hC⟩ := hpull g₂ g₁ (r4 * a₁⁻¹)
      (by
        have h1 : a₁ • UpperHalfPlane.I = x := by simpa [geodesicLine_zero] using ha1_0
        rw [mul_smul, ← h1, inv_smul_smul]
        simp [r4, UpperHalfPlane.pslMk_smul, rotation_smul_I])
      (by rw [← ha2_left, smul_leftHalfPlane, hmul2])
      (by rw [← ha2_right, smul_rightHalfPlane, hmul2])
      (by rw [← ha1_left, smul_leftHalfPlane, hmul1])
      (by rw [← ha1_right, smul_rightHalfPlane, hmul1])
    exact ⟨gD, hgD0, fun z h1 h2 ↦ hL z h2 h1, fun w h1 h2 ↦ hR w h2 h1,
      fun z w hz1 hz2 hw1 hw2 ↦ hC z w hz2 hz1 hw2 hw1⟩

/-- **Lemma 9 (`lem:quadrants`, `main.tex:272-275`)**: Divide the hyperbolic plane into four
quadrants by two perpendicular geodesic lines crossing at `x`. Then every geodesic segment from a
point in one quadrant to a point in the opposite quadrant passes within distance `log (1 + √2)` of
the crossing `x`. -/
theorem lemma_quadrants {g₁ g₂ : PSL(2, ℝ)} {t₁ t₂ : ℝ} {x z w : ℍ}
    (hx1 : geodesicLine g₁ t₁ = x) (hx2 : geodesicLine g₂ t₂ = x)
    (hperp : geodesicAngle (g₁ * ↑(Matrix.SpecialLinearGroup.dilation t₁))
      (g₂ * ↑(Matrix.SpecialLinearGroup.dilation t₂)) = π / 2)
    (hopp :
      (z ∈ closure (leftHalfPlane g₁) ∧ z ∈ closure (leftHalfPlane g₂) ∧
       w ∈ closure (rightHalfPlane g₁) ∧ w ∈ closure (rightHalfPlane g₂)) ∨
      (z ∈ closure (leftHalfPlane g₁) ∧ z ∈ closure (rightHalfPlane g₂) ∧
       w ∈ closure (rightHalfPlane g₁) ∧ w ∈ closure (leftHalfPlane g₂))) :
    Metric.infDist x (geodesicSegment z w) ≤ Real.log (1 + Real.sqrt 2) := by
  rcases hopp with ⟨hz1, hz2, hw1, hw2⟩ | ⟨hz1, hz2, hw1, hw2⟩
  · obtain ⟨gD, _, _, _, hcross⟩ := exists_bisector_crossing_quadrants hx1 hx2 hperp
    obtain ⟨q, ⟨hq_seg, _⟩, hdist⟩ := hcross z w hz1 hz2 hw1 hw2
    exact (Metric.infDist_le_dist_of_mem hq_seg).trans hdist
  · -- Replace `g₂` by `g₂ * TauCeti.pslS` (with `t₂ ↦ -t₂`), swapping left and right half-planes!
    have hx2' : geodesicLine (g₂ * TauCeti.pslS) (-t₂) = x := by
      rw [geodesicLine_mul_pslS, neg_neg]; exact hx2
    have hmul' : g₂ * TauCeti.pslS * ↑(Matrix.SpecialLinearGroup.dilation (-t₂)) =
        g₂ * ↑(Matrix.SpecialLinearGroup.dilation t₂) * TauCeti.pslS := by
      rw [mul_assoc g₂, ← TauCeti.UpperHalfPlane.pslS_mul_dilation_mul_pslS t₂]
      simp only [← mul_assoc]
      rw [mul_assoc g₂ TauCeti.pslS TauCeti.pslS, TauCeti.pslS_mul_self, mul_one]
    have hperp' : geodesicAngle (g₁ * ↑(Matrix.SpecialLinearGroup.dilation t₁))
        (g₂ * TauCeti.pslS * ↑(Matrix.SpecialLinearGroup.dilation (-t₂))) = π / 2 := by
      rw [hmul', geodesicAngle_comm, geodesicAngle_mul_pslS_left, geodesicAngle_comm, hperp]
      ring
    obtain ⟨gD, _, _, _, hcross⟩ := exists_bisector_crossing_quadrants hx1 hx2' hperp'
    have hz2' : z ∈ closure (leftHalfPlane (g₂ * TauCeti.pslS)) := by
      rwa [leftHalfPlane_mul_pslS]
    have hw2' : w ∈ closure (rightHalfPlane (g₂ * TauCeti.pslS)) := by
      rwa [rightHalfPlane_mul_pslS]
    obtain ⟨q, ⟨hq_seg, _⟩, hdist⟩ := hcross z w hz1 hz2' hw1 hw2'
    exact (Metric.infDist_le_dist_of_mem hq_seg).trans hdist

end Papers.arxiv_2108_07441

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Khalfallah, Bojana Purtić, and Miodrag
   Mateljević, "Schwarz-Pick Lemma for Harmonic and Hyperbolic Harmonic Functions",
   arXiv:2111.02618 (v1), https://arxiv.org/abs/2111.02618. Original paper copyright (c) 2021 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02618.PoincareContraction
public import Papers.arxiv_2111_02618.ThreeDimCapBound
public import Papers.arxiv_2111_02618.ThreeDimHarmonic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball

import PaperLib.Analysis.HyperbolicHarmonic.BoundaryJacobian

/-!
# Three-Dimensional Harmonic Full-Gradient Schwarz-Pick and Hyperbolic Contraction Bounds

Full-gradient Schwarz-Pick inequality and Poincaré hyperbolic-distance contraction for bounded
real-valued harmonic functions on the three-dimensional Euclidean unit ball $\mathbb{B}^3$:

1. **Three-dimensional harmonic full-gradient Schwarz-Pick inequality**:
   * `abs_inner_gradient_genPoissonIntegral_three_le` and
     `norm_gradient_genPoissonIntegral_three_le`: full-gradient bound
     $\|\nabla P[f](x)\| \le 2 (1 - P[f](x)^2) / (1 - \|x\|^2)$ for harmonic Poisson integrals on
     $\mathbb{B}^3$ with $[-1, 1]$-valued boundary data.
   * `norm_gradient_le_two_mul_of_harmonicOnNhd_three`: radial exhaustion yielding
     $\|\nabla u(x)\| \le 2 (1 - u(x)^2) / (1 - \|x\|^2)$ for every harmonic function
     $u : \mathbb{B}^3 \to (-1, 1)$.
2. **Three-dimensional harmonic hyperbolic-distance contraction**:
   * `poincareBallDist_le_two_mul_of_harmonicOnNhd_three`: the $2$-Lipschitz Poincaré-metric
     contraction $d_{h_2}(u(x_1), u(x_2)) \le 2\, d_{h_3}(x_1, x_2)$ for every harmonic function
     $u : \mathbb{B}^3 \to (-1, 1)$.

## Main declarations

* `abs_inner_gradient_genPoissonIntegral_three_le`,
  `norm_gradient_genPoissonIntegral_three_le`,
  `norm_gradient_le_two_mul_of_harmonicOnNhd_three`.
* `poincareBallDist_le_two_mul_of_harmonicOnNhd_three`.

## Source correspondence

* `main.tex` (`arXiv:2111.02618v1`):
  - Section 2, full-gradient Schwarz-Pick corollary (lines 579–582):
    `abs_inner_gradient_genPoissonIntegral_three_le`,
    `norm_gradient_genPoissonIntegral_three_le`, `norm_gradient_le_two_mul_of_harmonicOnNhd_three`.
  - Section 2, hyperbolic-distance Schwarz-Pick corollary (lines 584–588):
    `poincareBallDist_le_two_mul_of_harmonicOnNhd_three`.

## Formalization Notes

None.
-/

public section

open InnerProductSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2111_02618

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "μ₃" => TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))

/-! ### Section 1: Three-Dimensional Harmonic Full-Gradient Schwarz-Pick Inequality -/

section FullGradientThree

/-- Directional gradient bound for harmonic Poisson integrals `genPoissonIntegral 1 (3 / 2) f` on
`𝔹³` with `[-1, 1]`-valued boundary data `f`: for every `x ∈ ball 0 1` and unit vector `w`,
`|⟪gradient (genPoissonIntegral 1 (3 / 2) f) x, w⟫| ≤
  2 * (1 - (genPoissonIntegral 1 (3 / 2) f x) ^ 2) / (1 - ‖x‖ ^ 2)`. -/
theorem abs_inner_gradient_genPoissonIntegral_three_le {f : S² → ℝ}
    (hf : AEStronglyMeasurable f μ₃) (hbdd : ∀ y, f y ∈ Icc (-1 : ℝ) 1)
    {x : E₃} (hx : x ∈ ball 0 1) {w : E₃} (hw : ‖w‖ = 1) :
    |⟪gradient (genPoissonIntegral 1 (3 / 2) f) x, w⟫| ≤
      2 * (1 - (genPoissonIntegral 1 (3 / 2) f x) ^ 2) / (1 - ‖x‖ ^ 2) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h_upper : ∀ {g : S² → ℝ} {v : E₃}, AEStronglyMeasurable g μ₃ →
      (∀ y, g y ∈ Icc (-1 : ℝ) 1) → ‖v‖ = 1 → 0 ≤ ⟪x, -v⟫ →
      (1 - ‖x‖ ^ 2) * ⟪gradient (genPoissonIntegral 1 (3 / 2) g) x, v⟫ ≤
        2 * (1 - (genPoissonIntegral 1 (3 / 2) g x) ^ 2) := by
    intro g v hg hgbdd hv hxv
    have hg_int : Integrable g μ₃ :=
      Integrable.of_bound hg 1 (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr (hgbdd y))
    set b := genPoissonIntegral 1 (3 / 2) g x
    have hb : b ∈ Icc (-1 : ℝ) 1 := genPoissonIntegral_one_three_halves_mem_Icc hg hgbdd hx
    let gMob : S² → ℝ := fun η ↦ g (realBallMobiusSphere hx η)
    have hgMob_bdd : ∀ η : S², gMob η ∈ Icc (-1 : ℝ) 1 := fun η ↦ hgbdd _
    have hgMob_meas : AEStronglyMeasurable gMob μ₃ := by
      have hd : 1 ≤ Module.finrank ℝ E₃ := by simp
      have hm : Integrable (fun η : S² ↦
          gMob η * genPoissonKernel (↑(Module.finrank ℝ E₃) - 1)
            (↑(Module.finrank ℝ E₃) - 1) x (η : E₃)) μ₃ :=
        (integrable_comp_realBallMobiusSphere_mul_genPoissonKernel_iff (f := g) hd hx).mpr hg_int
      have hK_pos : ∀ η : S²,
          0 < genPoissonKernel (↑(Module.finrank ℝ E₃) - 1)
            (↑(Module.finrank ℝ E₃) - 1) x (η : E₃) :=
        fun η ↦ genPoissonKernel_pos _ _ hx η.2
      have hK_cont : Continuous fun η : S² ↦
          (genPoissonKernel (↑(Module.finrank ℝ E₃) - 1)
            (↑(Module.finrank ℝ E₃) - 1) x (η : E₃))⁻¹ := by
        simp_rw [genPoissonKernel_def]
        refine Continuous.inv₀ (Continuous.div continuous_const
          (Continuous.rpow_const (by fun_prop) fun η ↦ Or.inl ?_) fun η ↦ ?_) fun η ↦ ?_
        · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h0 ↦ by
            have hx1' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
            rw [h0, norm_eq_of_mem_sphere η] at hx1'; exact lt_irrefl 1 hx1')
        · exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h0 ↦ by
            have hx1' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
            rw [h0, norm_eq_of_mem_sphere η] at hx1'; exact lt_irrefl 1 hx1')) _).ne'
        · simpa only [genPoissonKernel_def] using (hK_pos η).ne'
      have hrew : gMob = fun η : S² ↦
          (gMob η * genPoissonKernel (↑(Module.finrank ℝ E₃) - 1)
            (↑(Module.finrank ℝ E₃) - 1) x (η : E₃)) *
            (genPoissonKernel (↑(Module.finrank ℝ E₃) - 1)
              (↑(Module.finrank ℝ E₃) - 1) x (η : E₃))⁻¹ := by
        ext η; exact (mul_inv_cancel_right₀ (hK_pos η).ne' _).symm
      rw [hrew]
      exact hm.aestronglyMeasurable.mul hK_cont.aestronglyMeasurable
    have hb_eq : b = ∫ η : S², gMob η * ‖x - (η : E₃)‖⁻¹ ∂μ₃ := by
      dsimp only [b]
      rw [genPoissonIntegral_def]
      simp_rw [mul_comm (genPoissonKernel 1 (3 / 2) x _)]
      exact integral_mul_genPoissonKernel_three_eq_mobius hx g
    have hgrad_eq : (1 - ‖x‖ ^ 2) * ⟪gradient (genPoissonIntegral 1 (3 / 2) g) x, v⟫ =
        ∫ η : S², (-⟪x, -v⟫ + 3 * ⟪(η : E₃), -v⟫) * gMob η * ‖x - (η : E₃)‖⁻¹ ∂μ₃ := by
      rw [one_sub_norm_sq_mul_inner_gradient_genPoissonIntegral_three hg_int hx v,
        integral_poissonGradMultiplier_mul_genPoissonKernel_three_eq_mobius hx v g]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      dsimp only [gMob]
      simp only [inner_neg_right]
      ring
    have he₁ : ‖-v‖ = 1 := by rw [norm_neg, hv]
    obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_map_eq_single_two he₁
    let x' : E₃ := R x
    have hx' : x' ∈ ball 0 1 := by rwa [mem_ball_zero_iff, R.norm_map]
    have hx'2 : 0 ≤ x' 2 := by
      have hc : x' 2 = ⟪x', EuclideanSpace.single (2 : Fin 3) 1⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
      rw [hc, ← hR, R.inner_map_map]
      exact hxv
    have hx'2_eq : x' 2 = ⟪x, -v⟫ := by
      have hc : x' 2 = ⟪x', EuclideanSpace.single (2 : Fin 3) 1⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
      rw [hc, ← hR, R.inner_map_map]
    let rot : S² → S² := Subtype.map R fun u hu ↦ by
      simp [R.norm_map, mem_sphere_zero_iff_norm.mp hu]
    let rotInv : S² → S² := Subtype.map R.symm fun u hu ↦ by
      simp [R.symm.norm_map, mem_sphere_zero_iff_norm.mp hu]
    have hmap_rot : Measure.map rot μ₃ = μ₃ := R.map_uniformSphereMeasure
    have hmap_rotInv : Measure.map rotInv μ₃ = μ₃ := R.symm.map_uniformSphereMeasure
    have hmeas_rot : Measurable rot := Measurable.subtype_mk (by fun_prop)
    have hmeas_rotInv : Measurable rotInv := Measurable.subtype_mk (by fun_prop)
    let h : S² → ℝ := fun η ↦ gMob (rotInv η)
    have hh_bdd : ∀ η : S², h η ∈ Icc (-1 : ℝ) 1 := fun η ↦ hgMob_bdd _
    have hh_meas : AEStronglyMeasurable h μ₃ := by
      have h1 : AEStronglyMeasurable gMob (Measure.map rotInv μ₃) := by rwa [hmap_rotInv]
      exact h1.comp_aemeasurable hmeas_rotInv.aemeasurable
    have hmaps_η : ∀ η : S², (η : E₃) 2 ∈ Icc (-1 : ℝ) 1 := fun η ↦ by
      have h1 : |(η : E₃) 2| ≤ 1 := by
        simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere η] using PiLp.norm_apply_le (η : E₃) 2
      exact abs_le.mp h1
    have hne_x' : ∀ η : S², ‖x' - (η : E₃)‖ ≠ 0 := fun η ↦
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h0 ↦ by
        have hx'1 : ‖x'‖ < 1 := mem_ball_zero_iff.mp hx'
        rw [h0, norm_eq_of_mem_sphere η] at hx'1
        exact lt_irrefl 1 hx'1)
    have hpull_eq : ∀ (W : ℝ → ℝ), ContinuousOn W (Icc (-1 : ℝ) 1) →
        (∫ η : S², W ⟪(η : E₃), -v⟫ * gMob η * ‖x - (η : E₃)‖⁻¹ ∂μ₃) =
          ∫ η : S², W ((η : E₃) 2) * h η * ‖x' - (η : E₃)‖⁻¹ ∂μ₃ := fun W hW ↦ by
      have hint_rhs : AEStronglyMeasurable
          (fun η : S² ↦ W ((η : E₃) 2) * h η * ‖x' - (η : E₃)‖⁻¹) μ₃ :=
        (((hW.comp_continuous (by fun_prop) hmaps_η).aestronglyMeasurable.mul hh_meas).mul
          (Continuous.inv₀ (by fun_prop) hne_x').aestronglyMeasurable)
      have hint_rhs_map : AEStronglyMeasurable
          (fun η : S² ↦ W ((η : E₃) 2) * h η * ‖x' - (η : E₃)‖⁻¹) (Measure.map rot μ₃) := by
        rwa [hmap_rot]
      have hsubst : (fun η : S² ↦ W ((η : E₃) 2) * h η * ‖x' - (η : E₃)‖⁻¹) ∘ rot =
          fun η : S² ↦ W ⟪(η : E₃), -v⟫ * gMob η * ‖x - (η : E₃)‖⁻¹ := by
        ext η
        have hcoord : (R (η : E₃)) 2 = ⟪(η : E₃), -v⟫ := by
          have hc : (R (η : E₃)) 2 = ⟪R (η : E₃), EuclideanSpace.single (2 : Fin 3) 1⟫ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
          rw [hc, ← hR, R.inner_map_map]
        have hrot_inv : rotInv (rot η) = η := Subtype.ext (R.symm_apply_apply (η : E₃))
        change W ((R (η : E₃)) 2) * gMob (rotInv (rot η)) * ‖R x - R (η : E₃)‖⁻¹ =
          W ⟪(η : E₃), -v⟫ * gMob η * ‖x - (η : E₃)‖⁻¹
        rw [hcoord, hrot_inv, ← map_sub, R.norm_map]
      have hmap_int :
          (∫ η : S², W ((η : E₃) 2) * h η * ‖x' - (η : E₃)‖⁻¹ ∂Measure.map rot μ₃) =
            ∫ η : S², ((fun z : S² ↦ W ((z : E₃) 2) * h z * ‖x' - (z : E₃)‖⁻¹) ∘ rot) η ∂μ₃ :=
        MeasureTheory.integral_map hmeas_rot.aemeasurable hint_rhs_map
      rw [← hsubst, ← hmap_int, hmap_rot]
    have hb_eq' : b = ∫ η : S², h η * ‖x' - (η : E₃)‖⁻¹ ∂μ₃ := by
      have hp := hpull_eq (fun _ ↦ 1) continuousOn_const
      simp only [one_mul] at hp
      exact hb_eq.trans hp
    have hgrad_eq' : (1 - ‖x‖ ^ 2) * ⟪gradient (genPoissonIntegral 1 (3 / 2) g) x, v⟫ =
        ∫ η : S², (-x' 2 + 3 * (η : E₃) 2) * h η * ‖x' - (η : E₃)‖⁻¹ ∂μ₃ := by
      have hp := hpull_eq (fun t ↦ -x' 2 + 3 * t) (by fun_prop)
      dsimp only at hp
      have hp' : (∫ η : S², (-⟪x, -v⟫ + 3 * ⟪(η : E₃), -v⟫) * gMob η * ‖x - (η : E₃)‖⁻¹ ∂μ₃) =
          ∫ η : S², (-x' 2 + 3 * (η : E₃) 2) * h η * ‖x' - (η : E₃)‖⁻¹ ∂μ₃ := by
        simpa only [hx'2_eq] using hp
      exact hgrad_eq.trans hp'
    have hmass' : ∫ η : S², (1 : ℝ) * ‖x' - (η : E₃)‖⁻¹ ∂μ₃ = 1 := by
      rw [← integral_mul_genPoissonKernel_three_eq_mobius hx' (fun _ ↦ 1)]
      have h0 := genPoissonIntegral_one_three_halves_const hx' 1
      rw [genPoissonIntegral_def] at h0
      simpa only [one_mul, mul_one] using h0
    have hmom' : ∫ η : S², (-x' 2 + 3 * (η : E₃) 2) * ‖x' - (η : E₃)‖⁻¹ ∂μ₃ = 0 := by
      rw [integral_sphere_coordTwo_mul_inv_norm_eq hx'
        (by fun_prop : ContinuousOn (fun t : ℝ ↦ -x' 2 + 3 * t) (Icc (-1 : ℝ) 1))]
      obtain ⟨hm1, hm2⟩ := integral_phiThree_mass_and_moment hx'
      have hphi_int : IntervalIntegrable (phiThree x') volume (-1 : ℝ) 1 :=
        (continuousOn_phiThree hx').intervalIntegrable_of_Icc (by norm_num)
      have htphi_int : IntervalIntegrable (fun t ↦ t * phiThree x' t) volume (-1 : ℝ) 1 :=
        (continuousOn_id.mul (continuousOn_phiThree hx')).intervalIntegrable_of_Icc (by norm_num)
      have hrew : (fun t : ℝ ↦ (-x' 2 + 3 * t) * phiThree x' t) =
          fun t ↦ (-x' 2 * phiThree x' t) + (3 * (t * phiThree x' t)) := by ext t; ring
      rw [hrew, intervalIntegral.integral_add (hphi_int.const_mul _) (htphi_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      calc
        (1 / 2) * (-x' 2 * (∫ t in (-1 : ℝ)..1, phiThree x' t) +
            3 * (∫ t in (-1 : ℝ)..1, t * phiThree x' t))
            = -x' 2 * ((1 / 2) * ∫ t in (-1 : ℝ)..1, phiThree x' t) +
                3 * ((1 / 2) * ∫ t in (-1 : ℝ)..1, t * phiThree x' t) := by ring
        _ = -x' 2 * 1 + 3 * (x' 2 / 3) := by rw [hm1, hm2]
        _ = 0 := by ring
    have hint_base : ∀ {W : ℝ → ℝ}, ContinuousOn W (Icc (-1 : ℝ) 1) →
        Integrable (fun η : S² ↦ W ((η : E₃) 2) * ‖x' - (η : E₃)‖⁻¹) μ₃ := fun {W} hW ↦ by
      have hcont : Continuous fun η : S² ↦ W ((η : E₃) 2) * ‖x' - (η : E₃)‖⁻¹ :=
        (hW.comp_continuous (by fun_prop) hmaps_η).mul (Continuous.inv₀ (by fun_prop) hne_x')
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
      exact Integrable.of_bound hcont.aestronglyMeasurable B (ae_of_all _ fun η ↦ hB η (mem_univ _))
    have hint_h : ∀ {W : ℝ → ℝ}, ContinuousOn W (Icc (-1 : ℝ) 1) →
        Integrable (fun η : S² ↦ W ((η : E₃) 2) * h η * ‖x' - (η : E₃)‖⁻¹) μ₃ := fun {W} hW ↦ by
      have hcont : Continuous fun η : S² ↦ |W ((η : E₃) 2)| * ‖x' - (η : E₃)‖⁻¹ :=
        (hW.norm.comp_continuous (by fun_prop) hmaps_η).mul (Continuous.inv₀ (by fun_prop) hne_x')
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
      refine Integrable.of_bound
        (((hW.comp_continuous (by fun_prop) hmaps_η).aestronglyMeasurable.mul hh_meas).mul
          (Continuous.inv₀ (by fun_prop) hne_x').aestronglyMeasurable) B (ae_of_all _ fun η ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      have hh1 : |h η| ≤ 1 := abs_le.mpr (hh_bdd η)
      calc
        |W ((η : E₃) 2)| * |h η| * ‖x' - (η : E₃)‖⁻¹
            ≤ |W ((η : E₃) 2)| * 1 * ‖x' - (η : E₃)‖⁻¹ := by
              gcongr
        _ = |W ((η : E₃) 2)| * ‖x' - (η : E₃)‖⁻¹ := by ring
        _ ≤ B := by simpa [Real.norm_eq_abs] using hB η (mem_univ _)
    let h1_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-1 : ℝ) 1) := continuousOn_const
    rcases eq_or_lt_of_le hb.1 with hbm1 | hbm1
    · have hrew : (fun η : S² ↦ (1 + h η) * ‖x' - (η : E₃)‖⁻¹) =
          fun η : S² ↦ (1 : ℝ) * ‖x' - (η : E₃)‖⁻¹ + (1 : ℝ) * h η * ‖x' - (η : E₃)‖⁻¹ := by
        ext η; simp [add_mul]
      have hzero_int : ∫ η : S², (1 + h η) * ‖x' - (η : E₃)‖⁻¹ ∂μ₃ = 0 := by
        rw [hrew, integral_add (hint_base h1_const) (hint_h h1_const)]
        simp only [one_mul] at hb_eq' hmass'
        simp only [one_mul]
        linarith
      have hae0 : (fun η : S² ↦ (1 + h η) * ‖x' - (η : E₃)‖⁻¹) =ᵐ[μ₃] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun η ↦ mul_nonneg (by linarith [(hh_bdd η).1])
            (inv_nonneg.mpr (norm_nonneg _)))
          (hrew ▸ ((hint_base h1_const).add (hint_h h1_const)))).mp
          hzero_int
      have hae_h : ∀ᵐ η : S² ∂μ₃, (-x' 2 + 3 * (η : E₃) 2) * h η * ‖x' - (η : E₃)‖⁻¹ =
          -((-x' 2 + 3 * (η : E₃) 2) * ‖x' - (η : E₃)‖⁻¹) := by
        filter_upwards [hae0] with η hη
        have hh1 : 1 + h η = 0 := (mul_eq_zero.mp hη).resolve_right (inv_ne_zero (hne_x' η))
        have hh_eq : h η = -1 := by linarith
        rw [hh_eq]; ring
      rw [hgrad_eq', integral_congr_ae hae_h, integral_neg, hmom', neg_zero, ← hbm1]
      norm_num
    · rcases eq_or_lt_of_le hb.2 with hb1 | hb1
      · have hrew : (fun η : S² ↦ (1 - h η) * ‖x' - (η : E₃)‖⁻¹) =
            fun η : S² ↦ (1 : ℝ) * ‖x' - (η : E₃)‖⁻¹ - (1 : ℝ) * h η * ‖x' - (η : E₃)‖⁻¹ := by
          ext η; simp [sub_mul]
        have hzero_int : ∫ η : S², (1 - h η) * ‖x' - (η : E₃)‖⁻¹ ∂μ₃ = 0 := by
          rw [hrew, integral_sub (hint_base h1_const) (hint_h h1_const)]
          simp only [one_mul] at hb_eq' hmass'
          simp only [one_mul]
          linarith
        have hae0 : (fun η : S² ↦ (1 - h η) * ‖x' - (η : E₃)‖⁻¹) =ᵐ[μ₃] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae
            (ae_of_all _ fun η ↦ mul_nonneg (by linarith [(hh_bdd η).2])
              (inv_nonneg.mpr (norm_nonneg _)))
            (hrew ▸ ((hint_base h1_const).sub (hint_h h1_const)))).mp
            hzero_int
        have hae_h : ∀ᵐ η : S² ∂μ₃, (-x' 2 + 3 * (η : E₃) 2) * h η * ‖x' - (η : E₃)‖⁻¹ =
            (-x' 2 + 3 * (η : E₃) 2) * ‖x' - (η : E₃)‖⁻¹ := by
          filter_upwards [hae0] with η hη
          have hh1 : 1 - h η = 0 := (mul_eq_zero.mp hη).resolve_right (inv_ne_zero (hne_x' η))
          have hh_eq : h η = 1 := by linarith
          rw [hh_eq]; ring
        rw [hgrad_eq', integral_congr_ae hae_h, hmom', hb1]
        norm_num
      · let Ψ : ℝ → ℝ := fun c ↦ (1 / 2) * ∫ t in c..1, phiThree x' t
        have hΨ_cont : ContinuousOn Ψ (Icc (-1 : ℝ) 1) := by
          have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
            (a := (1 : ℝ)) (b := -1)
            (by rw [uIcc_of_ge (by norm_num)]; exact (continuousOn_phiThree hx').integrableOn_Icc)
          rw [uIcc_of_ge (by norm_num)] at h1
          have hrew : (fun c : ℝ ↦ (1 / 2) * -(∫ t in (1 : ℝ)..c, phiThree x' t)) = Ψ := by
            ext c; dsimp only [Ψ]; rw [intervalIntegral.integral_symm c 1]; ring
          rw [← hrew]
          exact continuousOn_const.mul h1.neg
        have hΨ_m1 : Ψ (-1) = 1 := (integral_phiThree_mass_and_moment hx').1
        have hΨ_1 : Ψ 1 = 0 := by simp [Ψ]
        obtain ⟨c, hc, hΨc⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) hΨ_cont
          (⟨by rw [hΨ_1]; linarith, by rw [hΨ_m1]; linarith⟩ :
            (1 + b) / 2 ∈ Icc (Ψ 1) (Ψ (-1)))
        let S_cap : Set S² := {η : S² | c < (η : E₃) 2}
        let χ : S² → ℝ := S_cap.indicator (fun _ ↦ 1)
        have hmeas_cap : MeasurableSet S_cap :=
          isOpen_lt continuous_const (by fun_prop) |>.measurableSet
        have hint_cap_of : ∀ {W : ℝ → ℝ}, ContinuousOn W (Icc (-1 : ℝ) 1) →
            Integrable (fun η : S² ↦ W ((η : E₃) 2) * χ η * ‖x' - (η : E₃)‖⁻¹) μ₃ := fun {W} hW ↦ by
          have hrew : (fun η : S² ↦ W ((η : E₃) 2) * χ η * ‖x' - (η : E₃)‖⁻¹) =
              S_cap.indicator (fun η : S² ↦ W ((η : E₃) 2) * ‖x' - (η : E₃)‖⁻¹) := by
            ext η; dsimp only [χ]; by_cases hη : η ∈ S_cap <;> simp [hη]
          rw [hrew]
          exact (hint_base hW).indicator hmeas_cap
        have hcap_mass : ∫ η : S², (1 : ℝ) * χ η * ‖x' - (η : E₃)‖⁻¹ ∂μ₃ = (1 + b) / 2 := by
          rw [integral_sphere_coordTwo_cap_mul_inv_norm_eq hx' h1_const hc]
          simp only [one_mul]
          exact hΨc
        have hcap_mom : ∫ η : S², (-x' 2 + 3 * (η : E₃) 2) * χ η * ‖x' - (η : E₃)‖⁻¹ ∂μ₃ =
            (1 / 2) * ∫ t in c..1, (-x' 2 + 3 * t) * phiThree x' t :=
          integral_sphere_coordTwo_cap_mul_inv_norm_eq hx'
            (by fun_prop : ContinuousOn (fun t : ℝ ↦ -x' 2 + 3 * t) (Icc (-1 : ℝ) 1)) hc
        have hnp_nn : 0 ≤ ∫ η : S²,
            (3 * (η : E₃) 2 - 3 * c) * (2 * χ η - (1 + h η)) * ‖x' - (η : E₃)‖⁻¹ ∂μ₃ := by
          refine integral_nonneg fun η ↦ mul_nonneg ?_ (inv_nonneg.mpr (norm_nonneg _))
          by_cases hη : η ∈ S_cap
          · have hχ1 : χ η = 1 := Set.indicator_of_mem hη _
            have hc_lt : c < (η : E₃) 2 := hη
            rw [hχ1]
            exact mul_nonneg (by linarith) (by linarith [(hh_bdd η).2])
          · have hχ0 : χ η = 0 := Set.indicator_of_notMem hη _
            have hc_ge : (η : E₃) 2 ≤ c := not_lt.mp hη
            rw [hχ0]
            exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [(hh_bdd η).1])
        have hnp_rew : (fun η : S² ↦
            (3 * (η : E₃) 2 - 3 * c) * (2 * χ η - (1 + h η)) * ‖x' - (η : E₃)‖⁻¹) =
            (fun η : S² ↦
              (2 * ((-x' 2 + 3 * (η : E₃) 2) * χ η * ‖x' - (η : E₃)‖⁻¹) -
                (-x' 2 + 3 * (η : E₃) 2) * h η * ‖x' - (η : E₃)‖⁻¹) +
              (x' 2 - 3 * c) * (2 * ((1 : ℝ) * χ η * ‖x' - (η : E₃)‖⁻¹) -
                (1 : ℝ) * ‖x' - (η : E₃)‖⁻¹ - (1 : ℝ) * h η * ‖x' - (η : E₃)‖⁻¹) -
              (-x' 2 + 3 * (η : E₃) 2) * ‖x' - (η : E₃)‖⁻¹) := by
          ext η; ring
        have hI1 := (hint_cap_of (by fun_prop : ContinuousOn (fun t : ℝ ↦ -x' 2 + 3 * t)
          (Icc (-1 : ℝ) 1))).const_mul 2
        have hI2 := hint_h (by fun_prop : ContinuousOn (fun t : ℝ ↦ -x' 2 + 3 * t)
          (Icc (-1 : ℝ) 1))
        have hI12 : Integrable (fun η : S² ↦
            2 * ((-x' 2 + 3 * (η : E₃) 2) * χ η * ‖x' - (η : E₃)‖⁻¹) -
              (-x' 2 + 3 * (η : E₃) 2) * h η * ‖x' - (η : E₃)‖⁻¹) μ₃ :=
          hI1.sub hI2
        have hI3a : Integrable (fun η : S² ↦
            2 * ((1 : ℝ) * χ η * ‖x' - (η : E₃)‖⁻¹) -
              (1 : ℝ) * ‖x' - (η : E₃)‖⁻¹) μ₃ :=
          ((hint_cap_of h1_const).const_mul 2).sub (hint_base h1_const)
        have hI3 : Integrable (fun η : S² ↦
            2 * ((1 : ℝ) * χ η * ‖x' - (η : E₃)‖⁻¹) -
              (1 : ℝ) * ‖x' - (η : E₃)‖⁻¹ -
              (1 : ℝ) * h η * ‖x' - (η : E₃)‖⁻¹) μ₃ :=
          hI3a.sub (hint_h h1_const)
        have hI3m : Integrable (fun η : S² ↦
            (x' 2 - 3 * c) * (2 * ((1 : ℝ) * χ η * ‖x' - (η : E₃)‖⁻¹) -
              (1 : ℝ) * ‖x' - (η : E₃)‖⁻¹ -
              (1 : ℝ) * h η * ‖x' - (η : E₃)‖⁻¹)) μ₃ :=
          hI3.const_mul (x' 2 - 3 * c)
        have hI123 : Integrable (fun η : S² ↦
            (2 * ((-x' 2 + 3 * (η : E₃) 2) * χ η * ‖x' - (η : E₃)‖⁻¹) -
              (-x' 2 + 3 * (η : E₃) 2) * h η * ‖x' - (η : E₃)‖⁻¹) +
            (x' 2 - 3 * c) * (2 * ((1 : ℝ) * χ η * ‖x' - (η : E₃)‖⁻¹) -
              (1 : ℝ) * ‖x' - (η : E₃)‖⁻¹ -
              (1 : ℝ) * h η * ‖x' - (η : E₃)‖⁻¹)) μ₃ :=
          hI12.add hI3m
        have hI4 := hint_base (by fun_prop : ContinuousOn (fun t : ℝ ↦ -x' 2 + 3 * t)
          (Icc (-1 : ℝ) 1))
        rw [hnp_rew, integral_sub hI123 hI4, integral_add hI12 hI3m,
          integral_sub hI1 hI2, integral_const_mul, integral_const_mul,
          integral_sub hI3a (hint_h h1_const),
          integral_sub ((hint_cap_of h1_const).const_mul 2) (hint_base h1_const),
          integral_const_mul, hcap_mom, hcap_mass, hmass', hmom'] at hnp_nn
        have hb_eq1 : ∫ η : S², (1 : ℝ) * h η * ‖x' - (η : E₃)‖⁻¹ ∂μ₃ = b := by
          simpa only [one_mul] using hb_eq'.symm
        rw [hb_eq1] at hnp_nn
        have hcap_bd := cap_bound_one_dim_three hx' hx'2 hc
        have hleft_mass : (1 / 2) * ∫ t in (-1 : ℝ)..c, phiThree x' t = (1 - b) / 2 := by
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (((continuousOn_phiThree hx').intervalIntegrable_of_Icc (μ := volume)
              (by norm_num)).mono_set
              (uIcc_subset_uIcc_left (by rwa [uIcc_of_le (by norm_num)])))
            (((continuousOn_phiThree hx').intervalIntegrable_of_Icc (μ := volume)
              (by norm_num)).mono_set
              (uIcc_subset_uIcc_right (by rwa [uIcc_of_le (by norm_num)])))
          have hm1 := (integral_phiThree_mass_and_moment hx').1
          dsimp only [Ψ] at hΨc
          linarith
        rw [hgrad_eq']
        have h1 : ∫ η : S², (-x' 2 + 3 * (η : E₃) 2) * h η * ‖x' - (η : E₃)‖⁻¹ ∂μ₃ ≤
            2 * ((1 / 2) * ∫ t in c..1, (-x' 2 + 3 * t) * phiThree x' t) := by linarith
        have h2 : (1 / 2) * ∫ t in c..1, (-x' 2 + 3 * t) * phiThree x' t ≤
            4 * ((1 - b) / 2) * ((1 + b) / 2) := by
          rw [hleft_mass] at hcap_bd
          exact hcap_bd.trans_eq (by dsimp only [Ψ] at hΨc; rw [hΨc])
        nlinarith
  have hneg_PI : genPoissonIntegral 1 (3 / 2) (-f) x = -genPoissonIntegral 1 (3 / 2) f x := by
    rw [genPoissonIntegral_def, genPoissonIntegral_def, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [mul_neg]
  have hneg_grad : gradient (genPoissonIntegral 1 (3 / 2) (-f)) x =
      -gradient (genPoissonIntegral 1 (3 / 2) f) x := by
    have hfun : genPoissonIntegral 1 (3 / 2) (-f) = -genPoissonIntegral 1 (3 / 2) f := by
      ext z
      rw [Pi.neg_apply, genPoissonIntegral_def, genPoissonIntegral_def, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp [mul_neg]
    rw [hfun]
    simp only [gradient, fderiv_neg, map_neg]
  have hf_neg_bdd : ∀ y, (-f) y ∈ Icc (-1 : ℝ) 1 := fun y ↦
    ⟨by rw [Pi.neg_apply]; linarith [(hbdd y).2], by rw [Pi.neg_apply]; linarith [(hbdd y).1]⟩
  rw [le_div_iff₀' h1x2, ← abs_of_pos h1x2, ← abs_mul, abs_le]
  rcases le_total 0 ⟪x, -w⟫ with hxw | hxw
  · have hpos := h_upper hf hbdd hw hxw
    have hneg := h_upper hf.neg hf_neg_bdd hw hxw
    rw [hneg_PI, hneg_grad, inner_neg_left, neg_sq] at hneg
    exact ⟨by linarith, hpos⟩
  · have hxw' : 0 ≤ ⟪x, -(-w)⟫ := by
      rw [neg_neg, ← neg_nonpos, ← inner_neg_right]
      exact hxw
    have hw' : ‖-w‖ = 1 := by rw [norm_neg, hw]
    have hpos := h_upper hf.neg hf_neg_bdd hw' hxw'
    have hneg := h_upper hf hbdd hw' hxw'
    rw [hneg_PI, hneg_grad, inner_neg_left, inner_neg_right, neg_neg, neg_sq] at hpos
    rw [inner_neg_right] at hneg
    exact ⟨by linarith, hpos⟩

/-- Full-gradient Schwarz-Pick bound for harmonic Poisson integrals `genPoissonIntegral 1 (3 / 2) f`
on `𝔹³` with `[-1, 1]`-valued boundary data `f`:
`‖gradient (genPoissonIntegral 1 (3 / 2) f) x‖ ≤
  2 * (1 - (genPoissonIntegral 1 (3 / 2) f x) ^ 2) / (1 - ‖x‖ ^ 2)`. -/
theorem norm_gradient_genPoissonIntegral_three_le {f : S² → ℝ}
    (hf : AEStronglyMeasurable f μ₃) (hbdd : ∀ y, f y ∈ Icc (-1 : ℝ) 1)
    {x : E₃} (hx : x ∈ ball 0 1) :
    ‖gradient (genPoissonIntegral 1 (3 / 2) f) x‖ ≤
      2 * (1 - (genPoissonIntegral 1 (3 / 2) f x) ^ 2) / (1 - ‖x‖ ^ 2) := by
  set g := gradient (genPoissonIntegral 1 (3 / 2) f) x
  have h1x2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x]
  have ha := genPoissonIntegral_one_three_halves_mem_Icc hf hbdd hx
  by_cases hg0 : g = 0
  · rw [hg0, norm_zero]
    exact div_nonneg (mul_nonneg zero_le_two (by nlinarith [ha.1, ha.2])) h1x2.le
  · have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    set w := ‖g‖⁻¹ • g
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgnorm.ne']
    have hinner : |⟪g, w⟫| = ‖g‖ := by
      dsimp only [w]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hgnorm.ne', one_mul, abs_of_nonneg hgnorm.le]
    rw [← hinner]
    exact abs_inner_gradient_genPoissonIntegral_three_le hf hbdd hx hw

private lemma ballPoissonIntegral_eq_genPoissonIntegral_three
    {g : S² → ℝ} {x : E₃} (hx : x ∈ ball 0 1) :
    TauCeti.ballPoissonIntegral g x = genPoissonIntegral 1 (3 / 2) g x := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have htot_pos : 0 < (3 : ℝ) * volume.real (ball (0 : E₃) 1) :=
    mul_pos three_pos (TauCeti.volume_real_unitBall_pos 3)
  have hmeas_univ :
      (volume : Measure E₃).toSphere univ =
        ENNReal.ofReal ((3 : ℝ) * volume.real (ball (0 : E₃) 1)) := by
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, Measure.real_def,
      ENNReal.ofReal_mul zero_le_three, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    norm_num
  have hinv_toReal :
      (((volume : Measure E₃).toSphere univ)⁻¹).toReal =
        ((3 : ℝ) * volume.real (ball (0 : E₃) 1))⁻¹ := by
    rw [hmeas_univ, ENNReal.toReal_inv, ENNReal.toReal_ofReal htot_pos.le]
  rw [genPoissonIntegral_def, TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
    smul_eq_mul, hinv_toReal, TauCeti.ballPoissonIntegral_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hy : ‖(y : E₃)‖ = 1 := norm_eq_of_mem_sphere y
  have hxy_pos : 0 < ‖x - (y : E₃)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) (by rw [h, hy] at hx1; exact hx1))
  have hrpow : ‖x - (y : E₃)‖ ^ (2 * (3 / 2 : ℝ)) = ‖x - (y : E₃)‖ ^ (3 : ℕ) := by
    rw [show (2 : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [TauCeti.ballPoissonKernel_def, genPoissonKernel_def, Real.rpow_one, hrpow]
  field_simp [htot_pos.ne', (pow_pos hxy_pos 3).ne']
  ring

private lemma exists_genPoissonIntegral_approx_three {u : E₃ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hbdd : ∀ y ∈ ball (0 : E₃) 1, u y ∈ Ioo (-1 : ℝ) 1)
    {x : E₃} (hx : x ∈ ball 0 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρx : ‖x‖ < ρ) (hρ1 : ρ < 1) :
    ∃ g : S² → ℝ, Continuous g ∧ (∀ y, g y ∈ Icc (-1 : ℝ) 1) ∧
      genPoissonIntegral 1 (3 / 2) g (ρ⁻¹ • x) = u x ∧
      gradient (genPoissonIntegral 1 (3 / 2) g) (ρ⁻¹ • x) = ρ • gradient u x := by
  let v : E₃ → ℝ := fun z ↦ u (ρ • z)
  let g : S² → ℝ := fun y ↦ v y
  set z := ρ⁻¹ • x
  have hz : z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le]
    exact (inv_mul_lt_iff₀ hρ0).mpr (by linarith)
  have hv_harm : HarmonicOnNhd v (ball 0 (1 / ρ)) := by
    have hpre : (fun w : E₃ ↦ ρ • w) ⁻¹' ball 0 1 = ball 0 (1 / ρ) := by
      ext w
      simp only [mem_preimage, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
      exact ⟨fun h ↦ (lt_div_iff₀' hρ0).mpr h, fun h ↦ (lt_div_iff₀' hρ0).mp h⟩
    rw [← hpre]
    exact (TauCeti.harmonicOnNhd_comp_smul_right_iff ρ hρ0.ne').mpr hu
  have hsub : closedBall (0 : E₃) 1 ⊆ ball 0 (1 / ρ) :=
    closedBall_subset_ball ((one_lt_div hρ0).mpr hρ1)
  have hv_cont : ContinuousOn v (closedBall 0 1) := fun w hw ↦
    (hv_harm w (hsub hw)).1.continuousAt.continuousWithinAt
  have heq : EqOn v (genPoissonIntegral 1 (3 / 2) g) (ball 0 1) := fun w hw ↦
    (TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd (by decide) hv_cont
      (hv_harm.mono (ball_subset_closedBall.trans hsub)) hw).trans
      (ballPoissonIntegral_eq_genPoissonIntegral_three hw)
  have hg_cont : Continuous g := by
    refine ContinuousOn.comp_continuous (s := ball 0 1)
      (fun y hy ↦ (hu y hy).1.continuousAt.continuousWithinAt) (by fun_prop) fun y ↦ ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_of_mem_sphere, mul_one]
    exact hρ1
  have hg_bdd : ∀ y, g y ∈ Icc (-1 : ℝ) 1 := fun y ↦ by
    refine Ioo_subset_Icc_self (hbdd _ ?_)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_of_mem_sphere, mul_one]
    exact hρ1
  have hrz : ρ • z = x := smul_inv_smul₀ hρ0.ne' x
  have hfev : v =ᶠ[𝓝 z] genPoissonIntegral 1 (3 / 2) g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq
  have hdiff_x : DifferentiableAt ℝ u x := (hu x hx).1.differentiableAt (by decide)
  have hgrad_v : gradient v z = ρ • gradient u (ρ • z) := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdiff_rz : DifferentiableAt ℝ u (ρ • z) := hrz.symm ▸ hdiff_x
    exact (hdiff_rz.hasGradientAt.hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul ρ)).congr_fderiv
      (by ext w; simp)
  refine ⟨g, hg_cont, hg_bdd, ?_, ?_⟩
  · simpa [v, hrz] using (heq hz).symm
  · have hg1 : gradient (genPoissonIntegral 1 (3 / 2) g) z = gradient v z := by
      simp only [gradient, hfev.fderiv_eq]
    rw [hg1, hgrad_v, hrz]

/-- Three-dimensional harmonic full-gradient Schwarz-Pick inequality: for every harmonic function
`u : 𝔹³ → (-1, 1)` on `ball (0 : EuclideanSpace ℝ (Fin 3)) 1` and every `x ∈ ball 0 1`,
`‖gradient u x‖ ≤ 2 * (1 - u x ^ 2) / (1 - ‖x‖ ^ 2)`. -/
theorem norm_gradient_le_two_mul_of_harmonicOnNhd_three {u : E₃ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hbdd : ∀ y ∈ ball (0 : E₃) 1, u y ∈ Ioo (-1 : ℝ) 1)
    {x : E₃} (hx : x ∈ ball 0 1) :
    ‖gradient u x‖ ≤ 2 * (1 - u x ^ 2) / (1 - ‖x‖ ^ 2) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hev : ∀ᶠ ρ : ℝ in 𝓝[<] 1,
      ρ * ‖gradient u x‖ ≤ 2 * (1 - u x ^ 2) / (1 - (‖x‖ / ρ) ^ 2) := by
    filter_upwards [Ioo_mem_nhdsLT hx1] with ρ ⟨hρx, hρ1⟩
    have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg x) hρx
    obtain ⟨g, hg_cont, hg_bdd, hgx, hgrad⟩ :=
      exists_genPoissonIntegral_approx_three hu hbdd hx hρ0 hρx hρ1
    have hz_ball : ρ⁻¹ • x ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le]
      exact (inv_mul_lt_iff₀ hρ0).mpr (by linarith)
    have hzn : ‖ρ⁻¹ • x‖ = ‖x‖ / ρ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le, inv_mul_eq_div]
    have hle := norm_gradient_genPoissonIntegral_three_le hg_cont.aestronglyMeasurable hg_bdd
      hz_ball
    rwa [hgrad, norm_smul, Real.norm_of_nonneg hρ0.le, hgx, hzn] at hle
  have hrhs_cont : ContinuousAt (fun ρ : ℝ ↦ 2 * (1 - u x ^ 2) / (1 - (‖x‖ / ρ) ^ 2)) 1 := by
    refine ContinuousAt.div continuousAt_const ?_ ?_
    · fun_prop (disch := norm_num)
    · rw [div_one]; nlinarith [norm_nonneg x]
  have hlhs_cont : ContinuousAt (fun ρ : ℝ ↦ ρ * ‖gradient u x‖) 1 := by fun_prop
  have hlim := le_of_tendsto_of_tendsto
    (hlhs_cont.tendsto.mono_left nhdsWithin_le_nhds)
    (hrhs_cont.tendsto.mono_left nhdsWithin_le_nhds) hev
  simpa only [one_mul, div_one] using hlim

end FullGradientThree

/-! ### Section 2: Three-Dimensional Harmonic Hyperbolic-Distance Contraction -/

section HyperbolicContractionThree

/-- Three-dimensional harmonic hyperbolic-distance Schwarz-Pick inequality: every harmonic
function `u : 𝔹³ → (-1, 1)` is `2`-Lipschitz from `Metric.PoincareBall (EuclideanSpace ℝ (Fin 3))`
to `Metric.PoincareBall (EuclideanSpace ℝ (Fin 2))`. -/
theorem poincareBallDist_le_two_mul_of_harmonicOnNhd_three {u : E₃ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hbdd : ∀ y ∈ ball (0 : E₃) 1, u y ∈ Ioo (-1 : ℝ) 1)
    (x₁ x₂ : Metric.PoincareBall E₃) :
    dist
      (Metric.PoincareBall.ofBall
        ⟨EuclideanSpace.single (0 : Fin 2) (u x₁.1), by
          rw [mem_ball_zero_iff, norm_euclideanSpace_single_zero]
          exact abs_lt.mpr (hbdd x₁.1 x₁.2)⟩)
      (Metric.PoincareBall.ofBall
        ⟨EuclideanSpace.single (0 : Fin 2) (u x₂.1), by
          rw [mem_ball_zero_iff, norm_euclideanSpace_single_zero]
          exact abs_lt.mpr (hbdd x₂.1 x₂.2)⟩) ≤
    2 * dist x₁ x₂ :=
  poincareBallDist_le_mul_of_gradient_bound zero_le_two
    (fun z hz ↦ ((hu z hz).1.differentiableAt (by decide)).differentiableWithinAt)
    hbdd
    (fun z hz ↦ norm_gradient_le_two_mul_of_harmonicOnNhd_three hu hbdd hz)
    x₁ x₂

end HyperbolicContractionThree

end Papers.arxiv_2111_02618

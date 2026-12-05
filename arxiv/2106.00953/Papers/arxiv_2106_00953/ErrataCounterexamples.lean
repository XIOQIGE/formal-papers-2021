module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.ContinuousCell
public import Papers.arxiv_2106_00953.Schemes

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2106_00953.CellConvergenceTaylor
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Formalization Notes Counterexamples for `arxiv-2106.00953`

Provides compiling witnesses on genuine `VelocityField 2` carriers verifying the discrepancies in
Eqns. `(6)` (`CellProblem_EffectiveDiffusivity2`) and `(25)` (`eqn:rnkernel`) of
`TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).

## Main declarations

* `Papers.«arxiv-2106.00953».erratum_eq6_counterexample`
* `Papers.«arxiv-2106.00953».schemeRnTransitionDensity2D`,
  `Papers.«arxiv-2106.00953».literalEq25Kernel2D`,
  `Papers.«arxiv-2106.00953».schemePath2D_one_eq_withDensity`,
  `Papers.«arxiv-2106.00953».erratum_eq25_rnkernel_counterexample`

## Source correspondence & formalization notes

* Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`),
  Eqn. `(6)` (`CellProblem_EffectiveDiffusivity2`, line 122) and Eqn. `(25)` (`eqn:rnkernel`,
  lines 360–362). See also `DoeblinAndKernel.lean` (`proposition_4_1_boundary_counterexample`)
  and `CellProblems.lean` (`remark_4_1_x1_dependence_counterexample`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

section ErratumEq6

private lemma fourier1_coe_re (r : ℝ) :
    (fourier 1 (r : UnitAddCircle)).re = Real.cos (2 * π * r) := by
  rw [fourier_coe_apply]
  have h : (2 * (π : ℂ) * Complex.I * ↑(1 : ℤ) * ↑r / ↑(1 : ℝ)) =
      ((2 * π * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

private lemma fourier1_coe_im (r : ℝ) :
    (fourier 1 (r : UnitAddCircle)).im = Real.sin (2 * π * r) := by
  rw [fourier_coe_apply]
  have h : (2 * (π : ℂ) * Complex.I * ↑(1 : ℤ) * ↑r / ↑(1 : ℝ)) =
      ((2 * π * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_im]

private lemma hasDerivAt_fourier1_re (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (fourier 1 ((r + s : ℝ) : UnitAddCircle)).re)
      (-2 * π * (fourier 1 (r : UnitAddCircle)).im) 0 := by
  have heq : (fun s : ℝ ↦ (fourier 1 ((r + s : ℝ) : UnitAddCircle)).re) =
      fun s ↦ Real.cos (2 * π * (r + s)) := funext fun s ↦ fourier1_coe_re (r + s)
  rw [heq]
  have hin : HasDerivAt (fun s : ℝ ↦ 2 * π * (r + s)) (2 * π) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add r).const_mul (2 * π)
  have hcos := (Real.hasDerivAt_cos (2 * π * (r + 0))).comp (0 : ℝ) hin
  rw [add_zero] at hcos
  rw [fourier1_coe_im]
  exact hcos.congr_deriv (by ring)

private lemma hasDerivAt_fourier1_im (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (fourier 1 ((r + s : ℝ) : UnitAddCircle)).im)
      (2 * π * (fourier 1 (r : UnitAddCircle)).re) 0 := by
  have heq : (fun s : ℝ ↦ (fourier 1 ((r + s : ℝ) : UnitAddCircle)).im) =
      fun s ↦ Real.sin (2 * π * (r + s)) := funext fun s ↦ fourier1_coe_im (r + s)
  rw [heq]
  have hin : HasDerivAt (fun s : ℝ ↦ 2 * π * (r + s)) (2 * π) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add r).const_mul (2 * π)
  have hsin := (Real.hasDerivAt_sin (2 * π * (r + 0))).comp (0 : ℝ) hin
  rw [add_zero] at hsin
  rw [fourier1_coe_re]
  exact hsin.congr_deriv (by ring)

private lemma integral_fourier1_im :
    (∫ z : UnitAddCircle, (fourier 1 z).im) = 0 := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  have hfn : (fun u : ℝ ↦ (fourier 1 (u : UnitAddCircle)).im) =
      fun u ↦ Real.sin (2 * π * u) := funext fourier1_coe_im
  rw [hfn]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -Real.cos (2 * π * s) / (2 * π)) (Real.sin (2 * π * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * π * s) (2 * π) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * π)
    have h2 := ((Real.hasDerivAt_cos (2 * π * u)).comp u h1).neg.div_const (2 * π)
    refine h2.congr_deriv ?_
    field_simp [Real.pi_ne_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.comp (by fun_prop)).intervalIntegrable 0 1)]
  simp [Real.cos_two_pi]

private lemma isMeanZeroSpace_fourier1_im_coord (k : Fin 2) (c : ℝ) :
    IsMeanZeroSpace 2 (fun p : SpaceTimeTorus 2 ↦ (fourier 1 (p.2 k)).im * c) := by
  rw [isMeanZeroSpace_iff]; intro τ
  let e : UnitAddTorus (Fin 2) ≃ᵐ (UnitAddCircle × UnitAddCircle) :=
    MeasurableEquiv.piFinTwo fun _ ↦ UnitAddCircle
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinTwo fun _ ↦ UnitAddCircle
  fin_cases k
  · have hc : Continuous (fun q : UnitAddCircle × UnitAddCircle ↦ (fourier 1 q.1).im * c) :=
      ((Complex.continuous_im.comp (fourier 1).continuous).comp continuous_fst).mul
        continuous_const
    have hint : Integrable (fun q : UnitAddCircle × UnitAddCircle ↦ (fourier 1 q.1).im * c)
        (volume.prod volume) :=
      hc.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hcomp := (hmp.integral_comp'
      (g := fun q : UnitAddCircle × UnitAddCircle ↦ (fourier 1 q.1).im * c)).symm
    rw [Measure.volume_eq_prod] at hcomp
    change ∫ x : UnitAddTorus (Fin 2), (fun q : UnitAddCircle × UnitAddCircle ↦
      (fourier 1 q.1).im * c) (e x) = 0
    rw [← hcomp, MeasureTheory.integral_prod_symm _ hint]
    simp only [integral_const, probReal_univ, one_smul, integral_mul_const,
      integral_fourier1_im, zero_mul]
  · have hc : Continuous (fun q : UnitAddCircle × UnitAddCircle ↦ (fourier 1 q.2).im * c) :=
      ((Complex.continuous_im.comp (fourier 1).continuous).comp continuous_snd).mul
        continuous_const
    have hint : Integrable (fun q : UnitAddCircle × UnitAddCircle ↦ (fourier 1 q.2).im * c)
        (volume.prod volume) :=
      hc.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hcomp := (hmp.integral_comp'
      (g := fun q : UnitAddCircle × UnitAddCircle ↦ (fourier 1 q.2).im * c)).symm
    rw [Measure.volume_eq_prod] at hcomp
    change ∫ x : UnitAddTorus (Fin 2), (fun q : UnitAddCircle × UnitAddCircle ↦
      (fourier 1 q.2).im * c) (e x) = 0
    rw [← hcomp, MeasureTheory.integral_prod _ hint]
    simp only [integral_const, probReal_univ, one_smul, integral_mul_const,
      integral_fourier1_im, zero_mul]

private def vErr6 : VelocityField 2 where
  val
    | 0 => fun p ↦ (fourier 1 (p.2 1)).im
    | 1 => fun _ ↦ 0
  smooth i := by
    rw [isSmoothSpaceTime_iff]
    fin_cases i
    · have heq : (fun p : ℝ × (Fin 2 → ℝ) ↦ (fourier 1 (p.2 1 : UnitAddCircle)).im) =
          fun p ↦ Real.sin (2 * π * p.2 1) := funext fun p ↦ fourier1_coe_im (p.2 1)
      dsimp only
      simp only [spaceTimeLift_apply]
      simp_rw [heq]
      exact Real.contDiff_sin.comp (contDiff_const.mul
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd))
    · change ContDiff ℝ ∞ fun _ : ℝ × (Fin 2 → ℝ) ↦ (0 : ℝ)
      exact contDiff_const
  indepCoord i τ x y hxy := by
    fin_cases i
    · have hx : x 1 = y 1 := hxy 1 (by decide)
      simp [hx]
    · rfl
  meanZero i := by
    fin_cases i
    · simpa [mul_one] using isMeanZeroSpace_fourier1_im_coord 1 1
    · rw [isMeanZeroSpace_iff]; intro τ; simp

/-- **Counterexample to Eqn. `(6)` (`CellProblem_EffectiveDiffusivity2`)**: exhibits a smooth
separable-Hamiltonian `VelocityField 2` ($v_1 = \sin(2\pi x_2), v_2 = 0$, generated by
$H(x_1, x_2) = \cos(2\pi x_2)/(2\pi)$) and molecular diffusivity `σ = 1` (`D₀ = 1/2`) whose
Eulerian diffusivity diagonal entry `D^E_{00}` differs strictly from the unscaled gradient formula
`D₀ + ∫ |∇ χ_0|^2` written in Eqn. `(6)`. -/
theorem erratum_eq6_counterexample :
    ∃ (v : VelocityField 2) (σ : ℝ) (hσ : σ ≠ 0),
      let χ := continuousCellCorrector v.toGeneralVelocityField σ hσ
      eulerDiffusivity v.toGeneralVelocityField χ σ 0 0 ≠
        (σ ^ 2 / 2) + ∫ p : SpaceTimeTorus 2,
          ∑ k : Fin 2, partialSpace k (χ 0) p * partialSpace k (χ 0) p := by
  refine ⟨vErr6, 1, one_ne_zero, ?_⟩
  let χ₀ : SpaceTimeTorus 2 → ℝ := fun p ↦ (fourier 1 (p.2 1)).im / (2 * π ^ 2)
  have hχ₀_sm : IsSmoothSpaceTime 2 χ₀ := by
    rw [isSmoothSpaceTime_iff]
    have heq : (fun q : ℝ × (Fin 2 → ℝ) ↦ χ₀ (spaceTimeLift q.1 q.2)) =
        fun q ↦ Real.sin (2 * π * q.2 1) / (2 * π ^ 2) := funext fun q ↦ by
      simp only [χ₀, spaceTimeLift_apply, fourier1_coe_im]
    rw [heq]
    exact (Real.contDiff_sin.comp (contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd))).div_const (2 * π ^ 2)
  have hχ₀_mean : IsMeanZeroSpace 2 χ₀ := by
    have hfn : χ₀ = fun p ↦ (fourier 1 (p.2 1)).im * (2 * π ^ 2)⁻¹ :=
      funext fun _ ↦ div_eq_mul_inv _ _
    rw [hfn]
    exact isMeanZeroSpace_fourier1_im_coord 1 (2 * π ^ 2)⁻¹
  have hχ₀_tau : ∀ p : SpaceTimeTorus 2, partialTau χ₀ p = 0 := fun p ↦ by
    have hfn : (fun s : ℝ ↦ χ₀ (p.1 + (s : UnitAddCircle), p.2)) = fun _ ↦ χ₀ p :=
      funext fun _ ↦ rfl
    rw [partialTau_apply, hfn, deriv_const]
  have hχ₀_dx0 : ∀ p : SpaceTimeTorus 2, partialSpace 0 χ₀ p = 0 := fun p ↦ by
    have hfn : (fun s : ℝ ↦
        χ₀ (p.1, fun j ↦ p.2 j + if j = 0 then (s : UnitAddCircle) else 0)) =
        fun _ ↦ χ₀ p := funext fun _ ↦ by simp [χ₀]
    rw [partialSpace_apply, hfn, deriv_const]
  have hχ₀_dx1 : ∀ p : SpaceTimeTorus 2, partialSpace 1 χ₀ p = (fourier 1 (p.2 1)).re / π :=
    fun p ↦ by
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (p.2 1)
      have hfn : (fun s : ℝ ↦
          χ₀ (p.1, fun j ↦ p.2 j + if j = 1 then (s : UnitAddCircle) else 0)) =
          fun s ↦ (fourier 1 ((r + s : ℝ) : UnitAddCircle)).im / (2 * π ^ 2) := funext fun s ↦ by
        simp [χ₀, ← hr, QuotientAddGroup.mk_add]
      rw [partialSpace_apply, hfn, ← hr]
      have hd := (hasDerivAt_fourier1_im r).div_const (2 * π ^ 2)
      have hpi : (2 * π * (fourier 1 (r : UnitAddCircle)).re) / (2 * π ^ 2) =
          (fourier 1 (r : UnitAddCircle)).re / π := by
        field_simp [Real.pi_ne_zero]
      exact (hd.congr_deriv hpi).deriv
  have hχ₀_dxx1 : ∀ p : SpaceTimeTorus 2,
      partialSpace 1 (partialSpace 1 χ₀) p = -2 * (fourier 1 (p.2 1)).im := fun p ↦ by
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (p.2 1)
    have hfn : (fun s : ℝ ↦
        partialSpace 1 χ₀ (p.1, fun j ↦ p.2 j + if j = 1 then (s : UnitAddCircle) else 0)) =
        fun s ↦ (fourier 1 ((r + s : ℝ) : UnitAddCircle)).re / π := funext fun s ↦ by
      rw [hχ₀_dx1]; simp [← hr, QuotientAddGroup.mk_add]
    rw [partialSpace_apply, hfn, ← hr]
    have hd := (hasDerivAt_fourier1_re r).div_const π
    have hpi : (-2 * π * (fourier 1 (r : UnitAddCircle)).im) / π =
        -2 * (fourier 1 (r : UnitAddCircle)).im := by
      field_simp [Real.pi_ne_zero]
    exact (hd.congr_deriv hpi).deriv
  have hχ₀_eq : ∀ p : SpaceTimeTorus 2,
      kolmogorovOp vErr6.toGeneralVelocityField 1 χ₀ p =
        -vErr6.toGeneralVelocityField.val 0 p := fun p ↦ by
    have hlap : laplacianSpace χ₀ p = -2 * (fourier 1 (p.2 1)).im := by
      rw [laplacianSpace_apply, Fin.sum_univ_two]
      have hd00 : partialSpace 0 (partialSpace 0 χ₀) p = 0 := by
        have hfun : partialSpace 0 χ₀ = fun _ ↦ 0 := funext hχ₀_dx0
        rw [hfun, partialSpace_apply]; simp
      rw [hd00, hχ₀_dxx1, zero_add]
    rw [kolmogorovOp_apply, Fin.sum_univ_two]
    simp_rw [VelocityField.toGeneralVelocityField_val]
    have hv0 : vErr6.val 0 p = (fourier 1 (p.2 1)).im := rfl
    have hv1 : vErr6.val 1 p = 0 := rfl
    rw [hχ₀_tau, hχ₀_dx0, mul_zero, zero_add, hv1, zero_mul, add_zero, hlap, hv0]
    ring
  have hcorr0 : continuousCellCorrector vErr6.toGeneralVelocityField 1 one_ne_zero 0 = χ₀ :=
    (continuousCellCorrector_unique vErr6.toGeneralVelocityField 1 one_ne_zero 0
      hχ₀_sm hχ₀_mean hχ₀_eq).symm
  have hdiag := eulerDiffusivity_diag_eq vErr6.toGeneralVelocityField 1
    (continuousCellCorrector_smooth _ 1 one_ne_zero)
    (continuousCellCorrector_eq _ 1 one_ne_zero) 0
  simp only [hdiag, eulerDiffusivitySym_apply, ↓reduceIte]
  let gradSq : SpaceTimeTorus 2 → ℝ := fun p ↦
    ∑ k : Fin 2,
      partialSpace k (continuousCellCorrector vErr6.toGeneralVelocityField 1 one_ne_zero 0) p *
        partialSpace k (continuousCellCorrector vErr6.toGeneralVelocityField 1 one_ne_zero 0) p
  have hcont_gs : Continuous gradSq :=
    continuous_finsetSum _ fun k _ ↦
      (isSmoothSpaceTime_partialSpace k
        (continuousCellCorrector_smooth _ 1 one_ne_zero 0)).continuous.mul
      (isSmoothSpaceTime_partialSpace k
        (continuousCellCorrector_smooth _ 1 one_ne_zero 0)).continuous
  have hgrad0 : gradSq (0, 0) = 1 / π ^ 2 := by
    simp only [gradSq, hcorr0, Fin.sum_univ_two, hχ₀_dx0, hχ₀_dx1]
    have hre0 : (fourier 1 ((0 : ℝ) : UnitAddCircle)).re = 1 := by
      rw [fourier1_coe_re, mul_zero, Real.cos_zero]
    change 0 * 0 + (fourier 1 ((0 : ℝ) : UnitAddCircle)).re / π *
      ((fourier 1 ((0 : ℝ) : UnitAddCircle)).re / π) = 1 / π ^ 2
    rw [hre0]; ring
  have hpos_int : 0 < ∫ p : SpaceTimeTorus 2, gradSq p :=
    integral_pos_of_integrable_nonneg_ne_zero (μ := volume) (x := (0, 0)) hcont_gs
      (hcont_gs.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun p ↦ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _)
      (by rw [hgrad0]; positivity)
  change (1 ^ 2 / 2) + (1 ^ 2 / 2) * ∫ p : SpaceTimeTorus 2, gradSq p ≠
    (1 ^ 2 / 2) + ∫ p : SpaceTimeTorus 2, gradSq p
  linarith

end ErratumEq6

section ErratumEq25

/-- True $\mathbb{R}^2$ transition density of the one-step splitting scheme `(15)` starting at
`(τ, x)` with time step `dt` and diffusivity `σ`. -/
def schemeRnTransitionDensity2D (v : VelocityField 2) (σ dt τ : ℝ) (x y : Fin 2 → ℝ) : ℝ :=
  (2 * π * (σ ^ 2 * dt))⁻¹ * Real.exp
    (-((y 0 - liftStepDet2D v dt τ x 0) ^ 2 + (y 1 - liftStepDet2D v dt τ x 1) ^ 2) /
      (2 * σ ^ 2 * dt))

/-- Literal $\mathbb{R}^2$ kernel expression written in Eqn. `(25)` (`eqn:rnkernel`, line 361)
of `TDFlows-JSCV6.tex`, evaluating `v₂` at `y 0 - x 0 - v₁ Δt` instead of `x 0 + v₁ Δt`. -/
def literalEq25Kernel2D (v : VelocityField 2) (σ dt τ : ℝ) (x y : Fin 2 → ℝ) : ℝ :=
  let v1 := v.val 0 (spaceTimeLift (τ + dt / 2) x)
  let dx1 := y 0 - x 0 - v1 * dt
  let v2 := v.val 1 (spaceTimeLift (τ + dt / 2) ![dx1, x 1])
  (2 * π * (σ ^ 2 * dt))⁻¹ * Real.exp
    (-(dx1 ^ 2 + (y 1 - x 1 - v2 * dt) ^ 2) / (2 * σ ^ 2 * dt))

private lemma measurable_liftStep2D_x (v : VelocityField 2) (σ dt τ : ℝ) (x : Fin 2 → ℝ) :
    Measurable (fun ξ : Fin 2 → ℝ ↦ liftStep2D v σ dt τ ξ x) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp_rw [liftStep2D_apply]
  exact measurable_const.add (measurable_const.mul (measurable_pi_apply i))

/-- Exact $\mathbb{R}^2$ Radon–Nikodym law of one step `liftStep2D v σ dt τ · x` under
`stdGaussian2D`, establishing `schemeRnTransitionDensity2D` as the true transition density of
scheme `(15)`. -/
theorem schemePath2D_one_eq_withDensity (v : VelocityField 2) {σ dt : ℝ} (hσ : σ ≠ 0)
    (hdt : 0 < dt) (τ : ℝ) (x : Fin 2 → ℝ) :
    stdGaussian2D.map (fun ξ : Fin 2 → ℝ ↦ liftStep2D v σ dt τ ξ x) =
      (volume : Measure (Fin 2 → ℝ)).withDensity
        (fun y ↦ ENNReal.ofReal (schemeRnTransitionDensity2D v σ dt τ x y)) := by
  have hv : 0 < σ ^ 2 * dt := mul_pos (sq_pos_of_ne_zero hσ) hdt
  let v₀ : ℝ≥0 := ⟨σ ^ 2 * dt, hv.le⟩
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hv.ne' (congrArg (fun t : ℝ≥0 ↦ (t : ℝ)) h0)
  let f : Fin 2 → ℝ → ℝ := fun i ξ ↦ liftStepDet2D v dt τ x i + σ * Real.sqrt dt * ξ
  have h1d (i : Fin 2) : (gaussianReal 0 1).map (f i) =
      gaussianReal (liftStepDet2D v dt τ x i) v₀ := by
    have h1 : f i = (fun u ↦ liftStepDet2D v dt τ x i + u) ∘
        (fun ξ ↦ (σ * Real.sqrt dt) * ξ) := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      mul_zero, mul_one, gaussianReal_map_const_add, zero_add]
    congr 1
    apply NNReal.coe_injective
    exact (mul_pow _ _ _).trans (by rw [Real.sq_sqrt hdt.le]; rfl)
  have hpi : stdGaussian2D.map (fun ξ : Fin 2 → ℝ ↦ liftStep2D v σ dt τ ξ x) =
      Measure.pi fun i : Fin 2 ↦ gaussianReal (liftStepDet2D v dt τ x i) v₀ := by
    have hfn : (fun ξ : Fin 2 → ℝ ↦ liftStep2D v σ dt τ ξ x) = fun ξ i ↦ f i (ξ i) :=
      funext fun ξ ↦ funext fun i ↦ liftStep2D_apply v σ dt τ ξ x i
    rw [stdGaussian2D_def, hfn, Measure.pi_map_pi fun i ↦ by fun_prop]
    simp_rw [h1d]
  let d₀ : ℝ → ℝ≥0∞ := fun y₀ ↦
    ENNReal.ofReal (gaussianPDFReal (liftStepDet2D v dt τ x 0) v₀ y₀)
  let d₁ : ℝ → ℝ≥0∞ := fun y₁ ↦
    ENNReal.ofReal (gaussianPDFReal (liftStepDet2D v dt τ x 1) v₀ y₁)
  have hd₀ : Measurable d₀ := (measurable_gaussianPDFReal _ _).ennreal_ofReal
  have hd₁ : Measurable d₁ := (measurable_gaussianPDFReal _ _).ennreal_ofReal
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.piFinTwo fun _ ↦ ℝ
  let μ : Fin 2 → Measure ℝ
    | 0 => volume.withDensity d₀
    | 1 => volume.withDensity d₁
  have hμ_eq : (fun i : Fin 2 ↦ gaussianReal (liftStepDet2D v dt τ x i) v₀) = μ := by
    ext i
    fin_cases i
    · rw [gaussianReal_of_var_ne_zero _ hv₀_ne]; rfl
    · rw [gaussianReal_of_var_ne_zero _ hv₀_ne]; rfl
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ by
    rw [← hμ_eq]; infer_instance
  have hμ_sf : ∀ i, SigmaFinite (μ i) := fun i ↦ have := hμ_prob i; inferInstance
  have hmp_prod : Measure.pi μ =
      ((volume.withDensity d₀).prod (volume.withDensity d₁)).map e.symm :=
    (measurePreserving_piFinTwo μ).symm.map_eq.symm
  rw [hpi, hμ_eq, hmp_prod, prod_withDensity hd₀ hd₁, e.symm.map_withDensity,
    ← Measure.volume_eq_prod, (MeasureTheory.volume_preserving_piFinTwo fun _ ↦ ℝ).symm.map_eq]
  refine withDensity_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have he_symm : e.symm.symm y = (y 0, y 1) := by
    simp [e]
  have hv₀_coe : (v₀ : ℝ) = σ ^ 2 * dt := rfl
  simp only [he_symm, d₀, d₁, gaussianPDFReal, hv₀_coe]
  have hsq : (√(2 * π * (σ ^ 2 * dt)))⁻¹ * (√(2 * π * (σ ^ 2 * dt)))⁻¹ =
      (2 * π * (σ ^ 2 * dt))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hexp : Real.exp (-(y 0 - liftStepDet2D v dt τ x 0) ^ 2 / (2 * (σ ^ 2 * dt))) *
      Real.exp (-(y 1 - liftStepDet2D v dt τ x 1) ^ 2 / (2 * (σ ^ 2 * dt))) =
      Real.exp (-((y 0 - liftStepDet2D v dt τ x 0) ^ 2 +
        (y 1 - liftStepDet2D v dt τ x 1) ^ 2) / (2 * σ ^ 2 * dt)) := by
    rw [← Real.exp_add]
    congr 1; ring
  have hprod :
      ((√(2 * π * (σ ^ 2 * dt)))⁻¹ *
        Real.exp (-(y 0 - liftStepDet2D v dt τ x 0) ^ 2 / (2 * (σ ^ 2 * dt)))) *
      ((√(2 * π * (σ ^ 2 * dt)))⁻¹ *
        Real.exp (-(y 1 - liftStepDet2D v dt τ x 1) ^ 2 / (2 * (σ ^ 2 * dt)))) =
      schemeRnTransitionDensity2D v σ dt τ x y := by
    rw [schemeRnTransitionDensity2D, ← hsq, ← hexp]; ring
  rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.exp_pos _).le), hprod]

private def vErr25 : VelocityField 2 where
  val
    | 0 => fun _ ↦ 0
    | 1 => fun p ↦ (fourier 1 (p.2 0)).im / 4
  smooth i := by
    rw [isSmoothSpaceTime_iff]
    fin_cases i
    · change ContDiff ℝ ∞ fun _ : ℝ × (Fin 2 → ℝ) ↦ (0 : ℝ)
      exact contDiff_const
    · have heq : (fun p : ℝ × (Fin 2 → ℝ) ↦
          (fourier 1 (p.2 0 : UnitAddCircle)).im / 4) =
          fun p ↦ Real.sin (2 * π * p.2 0) / 4 := funext fun p ↦ by
        rw [fourier1_coe_im]
      dsimp only
      simp only [spaceTimeLift_apply]
      simp_rw [heq]
      exact (Real.contDiff_sin.comp (contDiff_const.mul
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd))).div_const 4
  indepCoord i τ x y hxy := by
    fin_cases i
    · rfl
    · have hx : x 0 = y 0 := hxy 0 (by decide)
      simp [hx]
  meanZero i := by
    fin_cases i
    · rw [isMeanZeroSpace_iff]; intro τ; simp
    · simpa [div_eq_mul_inv] using isMeanZeroSpace_fourier1_im_coord 0 (1 / 4)

/-- **Counterexample to Eqn. `(25)` (`eqn:rnkernel`)**: exhibits a smooth separable-Hamiltonian
`VelocityField 2` ($v_1 = 0, v_2 = \frac{1}{4}\sin(2\pi x_1)$, generated by
$H(x_1, x_2) = -\cos(2\pi x_1)/(8\pi)$) where the literal formula `literalEq25Kernel2D` written in
Eqn. `(25)` disagrees strictly with the true $\mathbb{R}^2$ transition density
`schemeRnTransitionDensity2D` of scheme `(15)`. -/
theorem erratum_eq25_rnkernel_counterexample :
    ∃ (v : VelocityField 2) (σ dt τ : ℝ) (x y : Fin 2 → ℝ),
      σ ≠ 0 ∧ 0 < dt ∧
      stdGaussian2D.map (fun ξ ↦ liftStep2D v σ dt τ ξ x) =
        (volume : Measure (Fin 2 → ℝ)).withDensity
          (fun z ↦ ENNReal.ofReal (schemeRnTransitionDensity2D v σ dt τ x z)) ∧
      literalEq25Kernel2D v σ dt τ x y ≠ schemeRnTransitionDensity2D v σ dt τ x y := by
  refine ⟨vErr25, 1, 1, 0, 0, ![1 / 4, 0], one_ne_zero, one_pos,
    schemePath2D_one_eq_withDensity vErr25 one_ne_zero one_pos 0 0, ?_⟩
  have hv0 : ∀ p, vErr25.val 0 p = 0 := fun _ ↦ rfl
  have hv1 : ∀ p, vErr25.val 1 p = (fourier 1 (p.2 0)).im / 4 := fun _ ↦ rfl
  have hdet0 : liftStepDet2D vErr25 1 0 0 0 = 0 := by
    rw [liftStepDet2D_zero, hv0]; simp
  have hdet1 : liftStepDet2D vErr25 1 0 0 1 = 0 := by
    rw [liftStepDet2D_one, hv0, hv1]
    simp only [Pi.zero_apply, mul_zero, add_zero, spaceTimeLift_apply, Matrix.cons_val_zero]
    rw [fourier1_coe_im, mul_zero, Real.sin_zero]
    ring
  have htrue : schemeRnTransitionDensity2D vErr25 1 1 0 0 ![1 / 4, 0] =
      (2 * π)⁻¹ * Real.exp (-1 / 32) := by
    rw [schemeRnTransitionDensity2D, hdet0, hdet1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, sub_zero]
    congr 2; norm_num
  have hv1_q : vErr25.val 1 (spaceTimeLift (0 + 1 / 2) ![1 / 4, 0]) = 1 / 4 := by
    rw [hv1]
    simp only [spaceTimeLift_apply, Matrix.cons_val_zero, fourier1_coe_im]
    have harg : 2 * π * (1 / 4 : ℝ) = π / 2 := by ring
    rw [harg, Real.sin_pi_div_two]
  have hlit : literalEq25Kernel2D vErr25 1 1 0 0 ![1 / 4, 0] =
      (2 * π)⁻¹ * Real.exp (-1 / 16) := by
    dsimp only [literalEq25Kernel2D]
    rw [hv0, zero_mul]
    simp only [Matrix.cons_val_zero, Pi.zero_apply, sub_zero, hv1_q, Matrix.cons_val_one,
      one_pow, mul_one]
    congr 2; norm_num
  rw [htrue, hlit]
  intro heq
  have hexp : Real.exp (-1 / 16) = Real.exp (-1 / 32) :=
    mul_left_cancel₀ (inv_ne_zero (by positivity)) heq
  have hinj := Real.exp_injective hexp
  norm_num at hinj

end ErratumEq25

end Papers.arxiv_2106_00953

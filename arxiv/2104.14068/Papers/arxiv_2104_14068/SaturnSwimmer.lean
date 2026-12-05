module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14068.LorentzReciprocity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Saturn Phoretic Swimmers and Appendix D.3 Nondimensionalization

Formalizes Section 6.3 (`phoretic.tex:125-132`, `saturnlabels`) and Appendix D.3
(`Appendix.tex:187-202`) of `arXiv:2104.14068v1` under standard Lean axioms: Saturn surface
activity `A_k(θ) = a (1 - cos² θ)` and mobility `M_k(θ) = m cos θ`, nonzero chemical flux
counterexample to `phoretic.tex:18` (`saturnActivity_nonzero_flux`), exact exterior harmonic
concentration `saturnConcentration`, exact swimming velocity `(4 / 45) * a * m * e_3`
(`andersonVelocity_saturn`), and phoretic Laplace/slip nondimensionalization.

## Source correspondence & errata

* `phoretic.tex:125-132` (``): `saturnActivity`, `saturnMobility`,
  `sphereIntegral_saturnActivity`, `saturnActivity_nonzero_flux`, `saturnConcentration`,
  `saturnSlip`, `andersonVelocity_saturn`.
* `Appendix.tex:187-202`: `phoreticNondimLaplace`, `phoreticNondimSlip`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ContDiff Gradient Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma integrable_toSphere_of_continuous {F : Type*} [NormedAddCommGroup F]
    {f : S² → F} (hf : Continuous f) :
    Integrable f (volume : Measure ℝ³).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma ext_fin3 {v w : ℝ³} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) :
    v = w := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### Exact Saturn Particle Theorem and Appendix D.3 Nondimensionalization -/

section SaturnParticleAndNondim

/-- Saturn surface chemical activity `A_k(θ) = a (1 - cos² θ)` (`saturnlabels`). -/
def saturnActivity (a θ : ℝ) : ℝ := a * (1 - Real.cos θ ^ 2)

theorem saturnActivity_def (a θ : ℝ) : saturnActivity a θ = a * (1 - Real.cos θ ^ 2) := by
  rw [saturnActivity]

/-- Saturn phoretic mobility `M_k(θ) = m cos θ` (`saturnlabels`, `phoretic.tex:127`). -/
def saturnMobility (m θ : ℝ) : ℝ := m * Real.cos θ

theorem saturnMobility_def (m θ : ℝ) : saturnMobility m θ = m * Real.cos θ := by
  rw [saturnMobility]

/-- Explicit exterior harmonic concentration of a centered Saturn sphere
(`phoretic.tex:127-131`). -/
def saturnConcentration (a R : ℝ) (x : ℝ³) : ℝ :=
  (2 / 3 : ℝ) * a * R ^ 2 * ‖x‖⁻¹ -
    (2 / 9 : ℝ) * a * R ^ 4 * ((3 * x 2 ^ 2 - ‖x‖ ^ 2) / 2) * ‖x‖ ^ (-5 : ℝ)

theorem saturnConcentration_def (a R : ℝ) (x : ℝ³) :
    saturnConcentration a R x = (2 / 3 : ℝ) * a * R ^ 2 * ‖x‖⁻¹ -
      (2 / 9 : ℝ) * a * R ^ 4 * ((3 * x 2 ^ 2 - ‖x‖ ^ 2) / 2) * ‖x‖ ^ (-5 : ℝ) := by
  rw [saturnConcentration]

/-- Tangential slip velocity on a centered Saturn sphere (`phoretic.tex:22, 127`). -/
def saturnSlip (a m R : ℝ) (x : ℝ³) : ℝ³ :=
  phoreticSlipVelocity (fun y ↦ m * (y 2 / R)) (fun y ↦ R⁻¹ • y) (saturnConcentration a R) x

theorem saturnSlip_def (a m R : ℝ) (x : ℝ³) :
    saturnSlip a m R x = phoreticSlipVelocity (fun y ↦ m * (y 2 / R)) (fun y ↦ R⁻¹ • y)
      (saturnConcentration a R) x := by rw [saturnSlip]

/-- Total chemical flux of a Saturn particle: `∫_{S(0, R)} A = (8π / 3) R² a`. -/
theorem sphereIntegral_saturnActivity (a : ℝ) {R : ℝ} (hR : 0 < R) :
    sphereIntegral 0 R (fun x ↦ saturnActivity a (Real.arccos (x 2 / R))) =
      (8 * Real.pi / 3) * R ^ 2 * a := by
  rw [sphereIntegral_def, smul_eq_mul]
  have hcos : ∀ z : S²,
      saturnActivity a (Real.arccos ((0 + R • (z : ℝ³)) 2 / R)) = a * (1 - (z : ℝ³) 2 ^ 2) :=
    fun z ↦ by
      rw [saturnActivity_def, zero_add, PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hR.ne']
      have hle : |(z : ℝ³) 2| ≤ 1 := by
        simpa [norm_eq_of_mem_sphere z] using PiLp.norm_apply_le (z : ℝ³) 2
      rw [Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2]
  simp_rw [hcos]
  have hcont : Continuous (fun z : S² ↦ a * (1 - (z : ℝ³) 2 ^ 2)) :=
    continuous_const.mul (continuous_const.sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).pow 2))
  rw [SphericalHarmonic.integral_unitSphere3D_real (integrable_toSphere_of_continuous hcont)]
  have hcoe : ∀ θ φ : ℝ,
      a * (1 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) 2 ^ 2) = a * Real.sin θ ^ 2 :=
    fun θ φ ↦ by
      rw [SphericalHarmonic.coe_colatSpherePoint, SphericalHarmonic.polarPoint3D_two, one_mul]
      congr 1; linarith [Real.sin_sq_add_cos_sq θ]
  simp_rw [hcoe, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hrew : ∀ θ : ℝ, 2 * π * (a * Real.sin θ ^ 2) * Real.sin θ =
      (2 * π * a) * Real.sin θ ^ 3 := fun θ ↦ by ring
  simp_rw [hrew, intervalIntegral.integral_const_mul, integral_sin_pow_three,
    Real.cos_zero, Real.cos_pi]
  ring

/-- Counterexample to `phoretic.tex:18`'s trailing `= 0` compatibility claim. -/
theorem saturnActivity_nonzero_flux {a R : ℝ} (ha : a ≠ 0) (hR : 0 < R) :
    sphereIntegral 0 R (fun x ↦ saturnActivity a (Real.arccos (x 2 / R))) ≠ 0 := by
  rw [sphereIntegral_saturnActivity a hR]
  exact mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero 2 hR.ne')) ha

private def saturnPoly (x : ℝ³) : ℝ := 3 * x 2 ^ 2 - ‖x‖ ^ 2

private lemma contDiff_saturnPoly : ContDiff ℝ ∞ saturnPoly :=
  (contDiff_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.pow 2)).sub
    (contDiff_id.norm_sq ℝ)

private lemma contDiffOn_norm_rpow (p : ℝ) :
    ContDiffOn ℝ ∞ (fun x : ℝ³ ↦ ‖x‖ ^ p) ({0}ᶜ : Set ℝ³) := by
  have hns : ContDiffOn ℝ ∞ (fun x : ℝ³ ↦ ‖x‖ ^ 2) ({0}ᶜ : Set ℝ³) :=
    (contDiff_id.norm_sq ℝ).contDiffOn
  exact (ContDiffOn.rpow_const_of_ne (p := p / 2) hns
    fun x hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)).congr fun x _ ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero]

private lemma hasGradientAt_saturnPoly (x : ℝ³) :
    HasGradientAt saturnPoly ((6 * x 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) - (2 : ℝ) • x)
      x := by
  have h2 : HasFDerivAt (fun y : ℝ³ ↦ y 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).hasFDerivAt
  have hsq : HasFDerivAt (fun y : ℝ³ ↦ 3 * y 2 ^ 2)
      ((6 * x 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) |> toDual ℝ ℝ³) x := by
    refine ((h2.pow 2).const_mul 3).congr_fderiv ?_
    ext w; simp [EuclideanSpace.inner_single_left]; ring
  have hns : HasFDerivAt (fun y : ℝ³ ↦ ‖y‖ ^ 2) (toDual ℝ ℝ³ ((2 : ℝ) • x)) x := by
    simpa using (TauCeti.hasGradientAt_norm_sq_sub (0 : ℝ³) x).hasFDerivAt
  refine hasGradientAt_iff_hasFDerivAt.mpr ((hsq.sub hns).congr_fderiv ?_)
  ext w; simp

private lemma laplacian_saturnPoly (x : ℝ³) : Δ saturnPoly x = 0 := by
  have hg : ∇ saturnPoly =
      fun y ↦ (6 * y 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) - (2 : ℝ) • y :=
    funext fun y ↦ (hasGradientAt_saturnPoly y).gradient
  have hdiv : divVec (∇ saturnPoly) x = 0 := by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have hfd : HasFDerivAt (∇ saturnPoly)
        ((6 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) -
          (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ³) x := by
      rw [hg]
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).hasFDerivAt
        (x := x).const_mul 6).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      exact (h1.sub ((hasFDerivAt_id x).const_smul (2 : ℝ))).congr_fderiv (by ext w; simp)
    rw [divVec_eq_sum_orthonormalBasis b, hfd.fderiv]
    simp [b, Fin.sum_univ_three, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    norm_num
  rw [← divVec_gradient_eq_laplacian (contDiff_saturnPoly.contDiffAt.of_le (by simp)), hdiv]

/-- `saturnConcentration a R` is smooth (`C^∞`) on `{0}ᶜ`. -/
theorem contDiffOn_saturnConcentration (a R : ℝ) :
    ContDiffOn ℝ ∞ (saturnConcentration a R) ({0}ᶜ : Set ℝ³) := by
  have h1 : ContDiffOn ℝ ∞ (fun x : ℝ³ ↦ (2 / 3 : ℝ) * a * R ^ 2 * ‖x‖ ^ (-1 : ℝ)) ({0}ᶜ) :=
    contDiffOn_const.mul (contDiffOn_norm_rpow (-1))
  have h2 : ContDiffOn ℝ ∞
      (fun x : ℝ³ ↦ (2 / 9 : ℝ) * a * R ^ 4 * (saturnPoly x / 2) * ‖x‖ ^ (-5 : ℝ)) ({0}ᶜ) :=
    (contDiffOn_const.mul (contDiff_saturnPoly.contDiffOn.div_const 2)).mul
      (contDiffOn_norm_rpow (-5))
  exact (h1.sub h2).congr fun x _ ↦ by
    rw [saturnConcentration_def, saturnPoly, Real.rpow_neg_one]

/-- `saturnConcentration a R` is harmonic (`Δ C = 0`) on `{0}ᶜ`. -/
theorem laplacian_saturnConcentration_eq_zero (a R : ℝ) {x : ℝ³} (hx : x ≠ 0) :
    Δ (saturnConcentration a R) x = 0 := by
  let c₁ := (2 / 3 : ℝ) * a * R ^ 2; let c₂ := -((1 / 9 : ℝ) * a * R ^ 4)
  have hrew : saturnConcentration a R =
      c₁ • (fun y : ℝ³ ↦ ‖y‖ ^ (-1 : ℝ)) +
        c₂ • (fun y : ℝ³ ↦ saturnPoly y * ‖y‖ ^ (-5 : ℝ)) := by
    ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, saturnConcentration_def,
      saturnPoly, Real.rpow_neg_one, c₁, c₂]; ring
  have h1_cd : ContDiffAt ℝ 2 (fun y : ℝ³ ↦ ‖y‖ ^ (-1 : ℝ)) x :=
    ((contDiffOn_norm_rpow (-1)).contDiffAt (isOpen_ne.mem_nhds hx)).of_le (by simp)
  have h5_cd : ContDiffAt ℝ 2 (fun y : ℝ³ ↦ ‖y‖ ^ (-5 : ℝ)) x :=
    ((contDiffOn_norm_rpow (-5)).contDiffAt (isOpen_ne.mem_nhds hx)).of_le (by simp)
  have h2_cd : ContDiffAt ℝ 2 (fun y : ℝ³ ↦ saturnPoly y * ‖y‖ ^ (-5 : ℝ)) x :=
    (contDiff_saturnPoly.contDiffAt.of_le (by simp)).mul h5_cd
  have hl1 : Δ (fun y : ℝ³ ↦ ‖y‖ ^ (-1 : ℝ)) x = 0 := by
    rw [TauCeti.laplacian_norm_rpow_of_ne (-1 : ℝ) hx, finrank_euclideanSpace_fin]; norm_num
  have hl5 : Δ (fun y : ℝ³ ↦ ‖y‖ ^ (-5 : ℝ)) x = 20 * ‖x‖ ^ (-7 : ℝ) := by
    rw [TauCeti.laplacian_norm_rpow_of_ne (-5 : ℝ) hx, finrank_euclideanSpace_fin]; norm_num
  have hg5 : ∇ (fun y : ℝ³ ↦ ‖y‖ ^ (-5 : ℝ)) x = (-5 * ‖x‖ ^ (-7 : ℝ)) • x :=
    (hasGradientAt_iff_hasFDerivAt.mpr
      ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-5 : ℝ) hx).congr_fderiv (by
        ext w; simp [toDual_apply_apply, show (-5 : ℝ) - 2 = -7 by norm_num]))).gradient
  have hl2 : Δ (fun y : ℝ³ ↦ saturnPoly y * ‖y‖ ^ (-5 : ℝ)) x = 0 := by
    rw [(contDiff_saturnPoly.contDiffAt.of_le (by simp)).laplacian_fun_mul h5_cd, hl5,
      laplacian_saturnPoly x, mul_zero, add_zero, (hasGradientAt_saturnPoly x).gradient, hg5,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one,
      real_inner_self_eq_norm_sq]
    simp only [saturnPoly]; ring
  have hc1_cd : ContDiffAt ℝ 2 (c₁ • fun y : ℝ³ ↦ ‖y‖ ^ (-1 : ℝ)) x := h1_cd.const_smul c₁
  have hc2_cd : ContDiffAt ℝ 2 (c₂ • fun y : ℝ³ ↦ saturnPoly y * ‖y‖ ^ (-5 : ℝ)) x :=
    h2_cd.const_smul c₂
  rw [hrew, hc1_cd.laplacian_add hc2_cd, InnerProductSpace.laplacian_smul c₁ h1_cd,
    InnerProductSpace.laplacian_smul c₂ h2_cd, smul_eq_mul, smul_eq_mul, hl1, hl2,
    mul_zero, mul_zero, add_zero]

/-- Far-field decay `saturnConcentration a R x → 0` as `‖x‖ → ∞`. -/
theorem tendsto_saturnConcentration_cocompact (a R : ℝ) :
    Tendsto (saturnConcentration a R) (Filter.cocompact ℝ³) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ³ ↦ (2 / 3 : ℝ) * a * R ^ 2 * ‖x‖⁻¹)
      (Filter.cocompact ℝ³) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℝ³))).const_mul
      ((2 / 3 : ℝ) * a * R ^ 2)
  have h2 : Tendsto (fun x : ℝ³ ↦ (2 / 9 : ℝ) * a * R ^ 4 * ((3 * x 2 ^ 2 - ‖x‖ ^ 2) / 2) *
      ‖x‖ ^ (-5 : ℝ)) (Filter.cocompact ℝ³) (𝓝 0) := by
    have hbd := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp
      (tendsto_norm_cocompact_atTop (E := ℝ³))).const_mul (|(2 / 9 : ℝ) * a * R ^ 4| * 2)
    rw [mul_zero] at hbd
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
    have hx2 : x 2 ^ 2 ≤ ‖x‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x 2) 2
    have hpoly : |(3 * x 2 ^ 2 - ‖x‖ ^ 2) / 2| ≤ 2 * ‖x‖ ^ 2 := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have hsub := (abs_sub (3 * x 2 ^ 2) (‖x‖ ^ 2)).trans_eq
        (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)])
      linarith
    have hrp : ‖x‖ ^ (-3 : ℝ) = ‖x‖ ^ 2 * ‖x‖ ^ (-5 : ℝ) := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hx]; norm_num
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx (-5 : ℝ)), hrp,
      show |(2 / 9 : ℝ) * a * R ^ 4| * 2 * (‖x‖ ^ 2 * ‖x‖ ^ (-5 : ℝ)) =
        |(2 / 9 : ℝ) * a * R ^ 4| * (2 * ‖x‖ ^ 2) * ‖x‖ ^ (-5 : ℝ) by ring]
    gcongr
  convert h1.sub h2 using 1
  · ext y; rw [saturnConcentration_def]
  · simp

private lemma hasGradientAt_saturnConcentration (a R : ℝ) {x : ℝ³} (hx : x ≠ 0) :
    HasGradientAt (saturnConcentration a R)
      ((-(2 / 3 : ℝ) * a * R ^ 2 * ‖x‖ ^ (-3 : ℝ) +
          (1 / 9 : ℝ) * a * R ^ 4 * (5 * (3 * x 2 ^ 2 - ‖x‖ ^ 2) * ‖x‖ ^ (-7 : ℝ) +
            2 * ‖x‖ ^ (-5 : ℝ))) • x -
        ((2 / 3 : ℝ) * a * R ^ 4 * x 2 * ‖x‖ ^ (-5 : ℝ)) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) x := by
  have h1 := (TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hx).const_mul ((2 / 3 : ℝ) * a * R ^ 2)
  have h2 := ((hasGradientAt_saturnPoly x).hasFDerivAt.mul
    (TauCeti.hasFDerivAt_norm_rpow_of_ne (-5 : ℝ) hx)).const_mul ((1 / 9 : ℝ) * a * R ^ 4)
  refine hasGradientAt_iff_hasFDerivAt.mpr
    (((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_)
  · simp only [Pi.sub_apply, Pi.mul_apply, saturnConcentration_def, saturnPoly, Real.rpow_neg_one]
    ring
  · ext w
    simp only [sub_apply, smul_apply, add_apply, innerSL_apply_apply, toDual_apply_apply,
      smul_eq_mul, inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
      show (-1 : ℝ) - 2 = -3 by norm_num, show (-5 : ℝ) - 2 = -7 by norm_num, saturnPoly]
    ring

/-- Radial normal derivative on `‖x‖ = R`:
`⟪∇ (saturnConcentration a R) x, R⁻¹ • x⟫_ℝ = -A_k(θ)`. -/
theorem saturnConcentration_radial_deriv (a : ℝ) {R : ℝ} (hR : 0 < R) {x : ℝ³} (hx : ‖x‖ = R) :
    ⟪∇ (saturnConcentration a R) x, R⁻¹ • x⟫_ℝ = -(a * (1 - (x 2 / R) ^ 2)) := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hx ▸ hR)
  rw [(hasGradientAt_saturnConcentration a R hx0).gradient, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, hx]
  have hrp : ∀ k : ℕ, R ^ (-(k : ℝ)) = (R ^ k)⁻¹ := fun k ↦ by
    rw [Real.rpow_neg hR.le, Real.rpow_natCast]
  rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, show (-5 : ℝ) = -(5 : ℕ) by norm_num,
    show (-7 : ℝ) = -(7 : ℕ) by norm_num, hrp 3, hrp 5, hrp 7]
  field_simp [hR.ne']; ring

/-- Coordinate-free tangential slip velocity on a Saturn sphere `‖x‖ = R`. -/
theorem saturnSlip_eq (a m : ℝ) {R : ℝ} (hR : 0 < R) (z : S²) :
    saturnSlip a m R (R • (z : ℝ³)) =
      (-(2 / 3 : ℝ) * a * m * (z : ℝ³) 2 ^ 2) •
        (EuclideanSpace.single (2 : Fin 3) 1 - (z : ℝ³) 2 • (z : ℝ³)) := by
  have hx0 : R • (z : ℝ³) ≠ 0 := smul_ne_zero hR.ne' (norm_ne_zero_iff.mp (by
    rw [norm_eq_of_mem_sphere z]; exact one_ne_zero))
  have hx : ‖R • (z : ℝ³)‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, norm_eq_of_mem_sphere z, mul_one]
  rw [saturnSlip_def, phoreticSlipVelocity_def,
    (hasGradientAt_saturnConcentration a R hx0).gradient, inv_smul_smul₀ hR.ne']
  simp only [map_sub, map_smul, Electromagnetism.projPerp_apply_self, smul_zero, zero_sub,
    ← neg_smul]
  rw [PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hR.ne', hx,
    show (-5 : ℝ) = -(5 : ℕ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast,
    Electromagnetism.projPerp_apply, norm_eq_of_mem_sphere z, one_pow, div_one,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul, smul_smul]
  congr 1; field_simp [hR.ne']

/-- Colatitude formula for the Saturn slip velocity (`phoretic.tex:22, 127`). -/
theorem saturnSlip_colatSpherePoint (a m : ℝ) {R : ℝ} (hR : 0 < R) (θ φ : ℝ) :
    saturnSlip a m R (R • (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) =
      ((2 / 3 : ℝ) * a * m * Real.cos θ ^ 2 * Real.sin θ) •
        WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] := by
  rw [saturnSlip_eq a m hR (SphericalHarmonic.colatSpherePoint θ φ),
    SphericalHarmonic.coe_colatSpherePoint]
  have hs0 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = 0 := by simp
  have hs1 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = 0 := by simp
  have hs2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 1 := by simp
  apply ext_fin3
  · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hs0,
      SphericalHarmonic.polarPoint3D_two, SphericalHarmonic.polarPoint3D_zero, one_mul]
    change _ = _ * (Real.cos θ * Real.cos φ); ring
  · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hs1,
      SphericalHarmonic.polarPoint3D_two, SphericalHarmonic.polarPoint3D_one, one_mul]
    change _ = _ * (Real.cos θ * Real.sin φ); ring
  · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hs2,
      SphericalHarmonic.polarPoint3D_two, one_mul]
    change -(2 / 3) * a * m * Real.cos θ ^ 2 * (1 - Real.cos θ * Real.cos θ) =
      2 / 3 * a * m * Real.cos θ ^ 2 * Real.sin θ * -Real.sin θ
    rw [show 1 - Real.cos θ * Real.cos θ = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
    ring

/-- **Exact Saturn swimmer velocity theorem** (`phoretic.tex:131`):
`andersonVelocity R (saturnSlip a m R) = ![0, 0, (4 / 45) * a * m]`. -/
theorem andersonVelocity_saturn (a m : ℝ) {R : ℝ} (hR : 0 < R) :
    andersonVelocity R (saturnSlip a m R) = WithLp.toLp 2 ![0, 0, (4 / 45 : ℝ) * a * m] := by
  have hp2 : Continuous fun z : S² ↦ (z : ℝ³) 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val
  have hint : Integrable (fun z : S² ↦ saturnSlip a m R (R • (z : ℝ³)))
      (volume : Measure ℝ³).toSphere := by
    rw [show (fun z : S² ↦ saturnSlip a m R (R • (z : ℝ³))) = _ from
      funext (saturnSlip_eq a m hR)]
    exact integrable_toSphere_of_continuous ((continuous_const.mul (hp2.pow 2)).smul
      (continuous_const.sub (hp2.smul continuous_subtype_val)))
  have hcoord : ∀ i : Fin 3, andersonVelocity R (saturnSlip a m R) i =
      -(4 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..π,
        (∫ φ in (0 : ℝ)..2 * π,
          (saturnSlip a m R (R • (SphericalHarmonic.colatSpherePoint θ φ : ℝ³))) i) *
          Real.sin θ := fun i ↦ by
    have hi : (∫ z : S², saturnSlip a m R (R • (z : ℝ³)) ∂(volume : Measure ℝ³).toSphere) i =
        ∫ z : S², (EuclideanSpace.proj (𝕜 := ℝ) i) (saturnSlip a m R (R • (z : ℝ³)))
          ∂(volume : Measure ℝ³).toSphere :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
    rw [andersonVelocity_def, PiLp.smul_apply, smul_eq_mul, hi,
      SphericalHarmonic.integral_unitSphere3D_real
        ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint)]
    rfl
  apply ext_fin3
  · rw [hcoord 0]
    have h0 : ∀ θ φ : ℝ,
        (saturnSlip a m R (R • (SphericalHarmonic.colatSpherePoint θ φ : ℝ³))) 0 =
          ((2 / 3 : ℝ) * a * m * Real.cos θ ^ 2 * Real.sin θ * Real.cos θ) * Real.cos φ :=
      fun θ φ ↦ by
        rw [saturnSlip_colatSpherePoint a m hR]
        change (2 / 3 * a * m * Real.cos θ ^ 2 * Real.sin θ) * (Real.cos θ * Real.cos φ) = _
        ring
    simp_rw [h0, intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi,
      Real.sin_zero, sub_self, mul_zero, zero_mul, intervalIntegral.integral_zero, mul_zero]; rfl
  · rw [hcoord 1]
    have h1 : ∀ θ φ : ℝ,
        (saturnSlip a m R (R • (SphericalHarmonic.colatSpherePoint θ φ : ℝ³))) 1 =
          ((2 / 3 : ℝ) * a * m * Real.cos θ ^ 2 * Real.sin θ * Real.cos θ) * Real.sin φ :=
      fun θ φ ↦ by
        rw [saturnSlip_colatSpherePoint a m hR]
        change (2 / 3 * a * m * Real.cos θ ^ 2 * Real.sin θ) * (Real.cos θ * Real.sin φ) = _
        ring
    simp_rw [h1, intervalIntegral.integral_const_mul, integral_sin, Real.cos_two_pi,
      Real.cos_zero, sub_self, mul_zero, zero_mul, intervalIntegral.integral_zero, mul_zero]; rfl
  · rw [hcoord 2]
    have h2 : ∀ θ φ : ℝ,
        (saturnSlip a m R (R • (SphericalHarmonic.colatSpherePoint θ φ : ℝ³))) 2 =
          ((2 / 3 : ℝ) * a * m * Real.cos θ ^ 2 * Real.sin θ) * (-Real.sin θ) :=
      fun θ φ ↦ by rw [saturnSlip_colatSpherePoint a m hR]; rfl
    simp_rw [h2, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hrw : ∀ θ : ℝ,
        2 * π * ((2 / 3 * a * m * Real.cos θ ^ 2 * Real.sin θ) * -Real.sin θ) * Real.sin θ =
          (-(4 * π / 3) * a * m) * (Real.sin θ ^ 3 * Real.cos θ ^ 2) := fun θ ↦ by ring
    simp_rw [hrw, intervalIntegral.integral_const_mul, integral_sin_pow_odd_mul_cos_pow 1 2,
      Real.cos_zero, Real.cos_pi]
    have hi24 : ∫ u in (-1 : ℝ)..1, u ^ 2 * (1 - u ^ 2) ^ 1 = (4 / 15 : ℝ) := by
      simp_rw [show ∀ u : ℝ, u ^ 2 * (1 - u ^ 2) ^ 1 = u ^ 2 - u ^ 4 from fun u ↦ by ring,
        intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable _ _)
          ((continuous_pow 4).intervalIntegrable _ _), integral_pow]; norm_num
    rw [hi24]
    change -(4 * Real.pi)⁻¹ * (-(4 * π / 3) * a * m * (4 / 15)) = (4 / 45 : ℝ) * a * m
    field_simp [Real.pi_ne_zero]; ring

/-- **Appendix D.3 Phoretic Laplace Nondimensionalization** (`Appendix.tex:190-194`). -/
theorem phoreticNondimLaplace {D L C_c : ℝ} (hD : D ≠ 0) (hL : L ≠ 0) (hCc : C_c ≠ 0)
    (C' : ℝ³ → ℝ) (x' : ℝ³) :
    D * Δ (fun y ↦ C_c * C' (L⁻¹ • y)) (L • x') = 0 ↔ Δ C' x' = 0 := by
  let l : ℝ ≃L[ℝ] ℝ :=
    { toFun := (C_c * ·), invFun := (C_c⁻¹ * ·)
      left_inv := fun t ↦ by field_simp [hCc], right_inv := fun t ↦ by field_simp [hCc]
      map_add' := fun _ _ ↦ mul_add _ _ _, map_smul' := fun r t ↦ by simp; ring
      continuous_toFun := continuous_const_mul C_c
      continuous_invFun := continuous_const_mul C_c⁻¹ }
  have hl := congrFun (InnerProductSpace.laplacian_CLE_comp_left (l := l)
    (f := fun y ↦ C' (L⁻¹ • y))) (L • x')
  change Δ (fun y ↦ C_c * C' (L⁻¹ • y)) (L • x') = C_c * Δ (fun y ↦ C' (L⁻¹ • y)) (L • x') at hl
  rw [hl, TauCeti.laplacian_comp_smul_right L⁻¹ C']; dsimp only
  rw [inv_smul_smul₀ hL, smul_eq_mul]; simp [hD, hCc, hL]

/-- **Appendix D.3 Phoretic Slip Nondimensionalization** (`Appendix.tex:199`). -/
theorem phoreticNondimSlip {D L u_c C_c : ℝ} (hL : L ≠ 0) (hu_c : u_c ≠ 0) (hCc : C_c ≠ 0)
    (M_k' : ℝ³ → ℝ) (n' : ℝ³ → ℝ³) {C' : ℝ³ → ℝ} {x' : ℝ³} (hC' : DifferentiableAt ℝ C' x') :
    u_c⁻¹ • phoreticSlipVelocity (fun y ↦ (D / C_c) * M_k' (L⁻¹ • y))
        (fun y ↦ n' (L⁻¹ • y)) (fun y ↦ C_c * C' (L⁻¹ • y)) (L • x') =
      (D / (u_c * L)) • phoreticSlipVelocity M_k' n' C' x' := by
  have hgrad : ∇ (fun y ↦ C_c * C' (L⁻¹ • y)) (L • x') = (C_c * L⁻¹) • ∇ C' x' := by
    have hsm := (hasFDerivAt_id (𝕜 := ℝ) (L • x')).const_smul L⁻¹
    have hC'_inv : HasFDerivAt C' (fderiv ℝ C' x') (L⁻¹ • (L • x')) := by
      rw [inv_smul_smul₀ hL]; exact hC'.hasFDerivAt
    refine (hasGradientAt_iff_hasFDerivAt.mpr
      (((hC'_inv.comp (L • x') hsm).const_mul C_c).congr_fderiv ?_)).gradient
    ext w
    have hfd : fderiv ℝ C' x' w = ⟪∇ C' x', w⟫_ℝ := by
      rw [← toDual_apply_apply]
      exact congrArg (fun M : ℝ³ →L[ℝ] ℝ ↦ M w)
        (hasGradientAt_iff_hasFDerivAt.mp hC'.hasGradientAt).fderiv
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul, toDual_apply_apply, hfd]; ring
  rw [phoreticSlipVelocity_def, phoreticSlipVelocity_def, inv_smul_smul₀ hL, hgrad, map_smul,
    smul_smul, smul_smul, smul_smul]
  congr 1; field_simp [hL, hu_c, hCc]

end SaturnParticleAndNondim

end Papers.arxiv_2104_14068

end

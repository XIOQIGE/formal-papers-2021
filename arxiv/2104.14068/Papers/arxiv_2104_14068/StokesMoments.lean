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
public import Papers.arxiv_2104_14068.StokesPDE

import PaperLib.Analysis.MvPolynomial.ReflectionSubspace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spherical Vector/Tensor Moments and Stokes Double-Layer Self-Flux

Establishes vector/scalar cross-product identities, vanishing of odd unit-sphere integrals, the
second-moment identity `∫_{S²} ⟪z, v⟫ z dσ = (4π / 3) v`, the dipole integral identity
`∫_{S²} ‖z - y‖⁻¹ • (z - y) dσ = -(8π / 3) y`, and the Power–Miranda double-layer self-flux
identity (`-(1/2) ∫ μ · n`) on both the confining shell `Γ_∞` and particle surfaces `Γ_k`
(`arXiv:2104.14068v1`, Section 6.2).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductGeometry InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ContDiff Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma integrable_toSphere_of_continuous_sm {F : Type*} [NormedAddCommGroup F]
    {f : S² → F} (hf : Continuous f) : Integrable f (volume : Measure ℝ³).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma measurableEmbedding_unitSphereEquiv_sm (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    MeasurableEmbedding (LinearIsometryEquiv.unitSphereEquiv U) := by
  have h : ⇑U.unitSphereIsometryEquiv.toHomeomorph = LinearIsometryEquiv.unitSphereEquiv U :=
    funext fun x ↦ Subtype.ext (by simp)
  exact h ▸ U.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding

/-! ### Cross-Product Algebra, Spherical Moments, and Double-Layer Self-Flux -/

section SphericalMoments

/-- Circular scalar triple product identity `⟪v × a, b⟫ = ⟪v, a × b⟫`. -/
theorem inner_cross3_swap (v a b : ℝ³) : ⟪cross3 v a, b⟫_ℝ = ⟪v, cross3 a b⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [star_trivial, InnerProductGeometry.cross3_def, crossProduct]
  norm_num; ring

/-- Vector triple product (BAC-CAB) identity `a × (b × c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c`. -/
theorem cross3_cross3_right (a b c : ℝ³) :
    cross3 a (cross3 b c) = ⟪a, c⟫_ℝ • b - ⟪a, b⟫_ℝ • c := by
  ext i
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;>
    simp [InnerProductGeometry.cross3_def, crossProduct, PiLp.sub_apply, PiLp.smul_apply] <;>
    ring

/-- Integral of any odd function over `S²` vanishes. -/
theorem integral_toSphere_odd_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ³ → F} (hodd : ∀ x : ℝ³, f (-x) = -f x) :
    ∫ z : S², f (z : ℝ³) ∂(volume : Measure ℝ³).toSphere = 0 := by
  let U : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
    { toLinearMap := -LinearMap.id
      invFun := fun x ↦ -x
      left_inv := fun x ↦ neg_neg x
      right_inv := fun x ↦ neg_neg x
      norm_map' := fun x ↦ norm_neg x }
  have hmp := measurePreserving_unitSphereEquiv_toSphere U
  have heq : ∫ z : S², f (z : ℝ³) ∂(volume : Measure ℝ³).toSphere =
      ∫ z : S², f (-(z : ℝ³)) ∂(volume : Measure ℝ³).toSphere := by
    conv_lhs =>
      rw [← hmp.integral_comp (measurableEmbedding_unitSphereEquiv_sm U) (fun z : S² ↦ f (z : ℝ³))]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hUz : (U.unitSphereEquiv z : ℝ³) = -(z : ℝ³) := by
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]; rfl
    dsimp only; rw [hUz]
  have hneg : ∫ z : S², f (z : ℝ³) ∂(volume : Measure ℝ³).toSphere =
      -(∫ z : S², f (z : ℝ³) ∂(volume : Measure ℝ³).toSphere) := by
    calc ∫ z : S², f (z : ℝ³) ∂(volume : Measure ℝ³).toSphere
        = ∫ z : S², f (-(z : ℝ³)) ∂(volume : Measure ℝ³).toSphere := heq
      _ = ∫ z : S², -f (z : ℝ³) ∂(volume : Measure ℝ³).toSphere :=
          integral_congr_ae (Eventually.of_forall fun z ↦ hodd (z : ℝ³))
      _ = -(∫ z : S², f (z : ℝ³) ∂(volume : Measure ℝ³).toSphere) := integral_neg _
  have h2 : (2 : ℝ) • ∫ z : S², f (z : ℝ³) ∂(volume : Measure ℝ³).toSphere = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma integral_trig_linear_sm (a b c d e : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * π),
      (a * Real.cos φ ^ 2 + b * Real.sin φ ^ 2 + c * (Real.sin φ * Real.cos φ) +
        d * Real.cos φ + e * Real.sin φ) = π * (a + b) := by
  have hi1 : IntervalIntegrable (fun φ ↦ a * Real.cos φ ^ 2) volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
  have hi2 : IntervalIntegrable (fun φ ↦ b * Real.sin φ ^ 2) volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
  have hi3 : IntervalIntegrable (fun φ ↦ c * (Real.sin φ * Real.cos φ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
  have hi4 : IntervalIntegrable (fun φ ↦ d * Real.cos φ) volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
  have hi5 : IntervalIntegrable (fun φ ↦ e * Real.sin φ) volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
  rw [intervalIntegral.integral_add (((hi1.add hi2).add hi3).add hi4) hi5,
    intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [show ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ 2 = π by rw [integral_cos_sq]; norm_num,
    show ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ ^ 2 = π by rw [integral_sin_sq]; norm_num,
    show ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ * Real.cos φ = 0 by
      rw [integral_sin_mul_cos₁, Real.sin_two_pi, Real.sin_zero]; norm_num,
    show ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ = 0 by
      rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self],
    show ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ = 0 by
      rw [integral_sin, Real.cos_two_pi, Real.cos_zero, sub_self]]
  ring

/-- Unit-sphere second moment: `∫_{z ∈ S²} ⟪z, v⟫ z dσ(z) = (4π / 3) v`. -/
theorem integral_toSphere_inner_self (v : ℝ³) :
    ∫ z : S², ⟪(z : ℝ³), v⟫_ℝ • (z : ℝ³) ∂(volume : Measure ℝ³).toSphere =
      ((4 * Real.pi / 3 : ℝ)) • v := by
  have hint : Integrable (fun z : S² ↦ ⟪(z : ℝ³), v⟫_ℝ • (z : ℝ³))
      (volume : Measure ℝ³).toSphere :=
    integrable_toSphere_of_continuous_sm (by fun_prop)
  ext i
  have hi : (∫ z : S², ⟪(z : ℝ³), v⟫_ℝ • (z : ℝ³) ∂(volume : Measure ℝ³).toSphere) i =
      ∫ z : S², (⟪(z : ℝ³), v⟫_ℝ * (z : ℝ³) i) ∂(volume : Measure ℝ³).toSphere := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
    simpa [EuclideanSpace.proj] using h
  have hint_i : Integrable (fun z : S² ↦ ⟪(z : ℝ³), v⟫_ℝ * (z : ℝ³) i)
      (volume : Measure ℝ³).toSphere := by
    simpa [EuclideanSpace.proj] using (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint
  rw [hi, SphericalHarmonic.integral_unitSphere3D_real hint_i, PiLp.smul_apply, smul_eq_mul]
  have hin : ∀ θ φ : ℝ,
      ⟪(SphericalHarmonic.colatSpherePoint θ φ : ℝ³), v⟫_ℝ =
        Real.sin θ * Real.cos φ * v 0 + Real.sin θ * Real.sin φ * v 1 +
          Real.cos θ * v 2 := fun θ φ ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [SphericalHarmonic.coe_colatSpherePoint]; ring
  simp_rw [hin]
  fin_cases i
  · have hφ : ∀ θ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * π),
          (Real.sin θ * Real.cos φ * v 0 + Real.sin θ * Real.sin φ * v 1 + Real.cos θ * v 2) *
            (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) ⟨0, by decide⟩) =
          Real.pi * Real.sin θ ^ 2 * v 0 := fun θ ↦ by
      have hid : ∀ φ : ℝ,
          (Real.sin θ * Real.cos φ * v 0 + Real.sin θ * Real.sin φ * v 1 + Real.cos θ * v 2) *
            (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) ⟨0, by decide⟩ =
            (Real.sin θ ^ 2 * v 0) * Real.cos φ ^ 2 + 0 * Real.sin φ ^ 2 +
              (Real.sin θ ^ 2 * v 1) * (Real.sin φ * Real.cos φ) +
              (Real.sin θ * Real.cos θ * v 2) * Real.cos φ + 0 * Real.sin φ := fun φ ↦ by
        rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]
        simp [SphericalHarmonic.coe_colatSpherePoint]; ring
      simp_rw [hid, integral_trig_linear_sm]; ring
    simp_rw [hφ]
    have hrew : (fun θ : ℝ ↦ Real.pi * Real.sin θ ^ 2 * v 0 * Real.sin θ) =
        fun θ ↦ (Real.pi * v 0) * Real.sin θ ^ 3 := funext fun θ ↦ by ring
    simp_rw [hrew, intervalIntegral.integral_const_mul, integral_sin_pow_three,
      Real.cos_zero, Real.cos_pi]
    simp; ring
  · have hφ : ∀ θ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * π),
          (Real.sin θ * Real.cos φ * v 0 + Real.sin θ * Real.sin φ * v 1 + Real.cos θ * v 2) *
            (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) ⟨1, by decide⟩) =
          Real.pi * Real.sin θ ^ 2 * v 1 := fun θ ↦ by
      have hid : ∀ φ : ℝ,
          (Real.sin θ * Real.cos φ * v 0 + Real.sin θ * Real.sin φ * v 1 + Real.cos θ * v 2) *
            (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) ⟨1, by decide⟩ =
            0 * Real.cos φ ^ 2 + (Real.sin θ ^ 2 * v 1) * Real.sin φ ^ 2 +
              (Real.sin θ ^ 2 * v 0) * (Real.sin φ * Real.cos φ) +
              0 * Real.cos φ + (Real.sin θ * Real.cos θ * v 2) * Real.sin φ := fun φ ↦ by
        rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl]
        simp [SphericalHarmonic.coe_colatSpherePoint]; ring
      simp_rw [hid, integral_trig_linear_sm]; ring
    simp_rw [hφ]
    have hrew : (fun θ : ℝ ↦ Real.pi * Real.sin θ ^ 2 * v 1 * Real.sin θ) =
        fun θ ↦ (Real.pi * v 1) * Real.sin θ ^ 3 := funext fun θ ↦ by ring
    simp_rw [hrew, intervalIntegral.integral_const_mul, integral_sin_pow_three,
      Real.cos_zero, Real.cos_pi]
    simp; ring
  · have hφ : ∀ θ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * π),
          (Real.sin θ * Real.cos φ * v 0 + Real.sin θ * Real.sin φ * v 1 + Real.cos θ * v 2) *
            (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) ⟨2, by decide⟩) =
          2 * Real.pi * Real.cos θ ^ 2 * v 2 := fun θ ↦ by
      have hid : ∀ φ : ℝ,
          (Real.sin θ * Real.cos φ * v 0 + Real.sin θ * Real.sin φ * v 1 + Real.cos θ * v 2) *
            (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) ⟨2, by decide⟩ =
            (Real.cos θ ^ 2 * v 2) * Real.cos φ ^ 2 + (Real.cos θ ^ 2 * v 2) * Real.sin φ ^ 2 +
              0 * (Real.sin φ * Real.cos φ) +
              (Real.sin θ * Real.cos θ * v 0) * Real.cos φ +
              (Real.sin θ * Real.cos θ * v 1) * Real.sin φ := fun φ ↦ by
        rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
        simp [SphericalHarmonic.coe_colatSpherePoint]
        linear_combination (Real.cos θ ^ 2 * v 2) * (Real.cos_sq_add_sin_sq φ).symm
      simp_rw [hid, integral_trig_linear_sm]; ring
    simp_rw [hφ]
    let F : ℝ → ℝ := fun θ ↦ -(2 * Real.pi * v 2 / 3) * Real.cos θ ^ 3
    have hder : ∀ θ ∈ Set.uIcc (0 : ℝ) π,
        HasDerivAt F (2 * Real.pi * Real.cos θ ^ 2 * v 2 * Real.sin θ) θ := fun θ _ ↦
      (((Real.hasDerivAt_cos θ).pow 3).const_mul (-(2 * Real.pi * v 2 / 3))).congr_deriv (by
        norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous _).intervalIntegrable 0 π)]
    dsimp [F]; simp [Real.cos_zero, Real.cos_pi]; ring

/-- Average of `⟪v, particleNormal c r x⟫` over a sphere vanishes for constant `v`. -/
theorem sphereIntegral_inner_const_eq_zero (c : ℝ³) (r : ℝ) (v : ℝ³) :
    sphereIntegral c r (fun x ↦ ⟪v, particleNormal c r x⟫_ℝ) = 0 := by
  by_cases hr : r = 0
  · subst hr
    simp only [sphereIntegral_def, sq, mul_zero, zero_smul]
  · rw [sphereIntegral_def]
    have hpt : ∀ z : S², ⟪v, particleNormal c r (c + r • (z : ℝ³))⟫_ℝ = ⟪v, (z : ℝ³)⟫_ℝ :=
      fun z ↦ by rw [particleNormal_def, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr,
        one_smul]
    simp_rw [hpt]
    have h0 : ∫ z : S², ⟪v, (z : ℝ³)⟫_ℝ ∂(volume : Measure ℝ³).toSphere = 0 := by
      simpa [sphereIntegral_def, innerSL_apply_apply] using
        sphereIntegral_linear_eq_zero 1 (innerSL ℝ v)
    rw [h0, smul_zero]

private lemma integrable_unit_dipole (y : ℝ³) :
    Integrable (fun x : S² ↦ ‖(x : ℝ³) - y‖⁻¹ • ((x : ℝ³) - y))
      (volume : Measure ℝ³).toSphere := by
  have hm : Measurable fun x : S² ↦ ‖(x : ℝ³) - y‖⁻¹ • ((x : ℝ³) - y) :=
    ((continuous_subtype_val.sub continuous_const).norm.measurable.inv).smul
      (continuous_subtype_val.sub continuous_const).measurable
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  by_cases h0 : ‖(x : ℝ³) - y‖ = 0
  · simp [h0]
  · rw [inv_mul_cancel₀ h0]

private lemma integral_toSphere_unit_dipole_e2 :
    let e2 : ℝ³ := EuclideanSpace.single (2 : Fin 3) 1
    ∫ x : S², ‖(x : ℝ³) - e2‖⁻¹ • ((x : ℝ³) - e2) ∂(volume : Measure ℝ³).toSphere =
      -(8 * Real.pi / 3 : ℝ) • e2 := by
  intro e2
  have hint := integrable_unit_dipole e2
  ext i
  have hi : (∫ x : S², ‖(x : ℝ³) - e2‖⁻¹ • ((x : ℝ³) - e2) ∂(volume : Measure ℝ³).toSphere) i =
      ∫ x : S², (‖(x : ℝ³) - e2‖⁻¹ * ((x : ℝ³) - e2) i) ∂(volume : Measure ℝ³).toSphere := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
    simpa [EuclideanSpace.proj] using h
  have hint_i : Integrable (fun x : S² ↦ ‖(x : ℝ³) - e2‖⁻¹ * ((x : ℝ³) - e2) i)
      (volume : Measure ℝ³).toSphere := by
    simpa [EuclideanSpace.proj] using (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint
  rw [hi, SphericalHarmonic.integral_unitSphere3D_real hint_i, PiLp.smul_apply, smul_eq_mul]
  have he2 : ‖e2‖ = 1 := by simp [e2]
  have hnorm_eq : ∀ {θ φ : ℝ}, θ ∈ Set.Ioc (0 : ℝ) π →
      ‖(SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - e2‖ = 2 * Real.sin (θ / 2) := by
    intro θ φ hθ
    have hsin : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])
    have hsq : ‖(SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - e2‖ ^ 2 =
        (2 * Real.sin (θ / 2)) ^ 2 := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere (SphericalHarmonic.colatSpherePoint θ φ), he2]
      have hin : ⟪(SphericalHarmonic.colatSpherePoint θ φ : ℝ³), e2⟫_ℝ = Real.cos θ := by
        dsimp only [e2]
        rw [EuclideanSpace.inner_single_right]
        simp [SphericalHarmonic.coe_colatSpherePoint]
      have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
        linarith [Real.cos_sq_add_sin_sq (θ / 2)]
      rw [hin, hc]; ring
    exact sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp hsq
  fin_cases i
  · have hcongr : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) π →
        (∫ φ in (0 : ℝ)..(2 * π),
          ‖(SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - e2‖⁻¹ *
            ((SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - e2) ⟨0, by decide⟩) *
          Real.sin θ = 0 := by
      refine Eventually.of_forall fun θ hθ ↦ ?_
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      have h0 : ∀ φ : ℝ,
          ‖(SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - e2‖⁻¹ *
            ((SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - e2) ⟨0, by decide⟩ =
            ((2 * Real.sin (θ / 2))⁻¹ * Real.sin θ) * Real.cos φ := fun φ ↦ by
        rw [hnorm_eq hθ, show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]
        simp [e2, SphericalHarmonic.coe_colatSpherePoint]; ring
      simp_rw [h0, intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi,
        Real.sin_zero]; ring
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_zero]
    simp [e2]
  · have hcongr : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) π →
        (∫ φ in (0 : ℝ)..(2 * π),
          ‖(SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - e2‖⁻¹ *
            ((SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - e2) ⟨1, by decide⟩) *
          Real.sin θ = 0 := by
      refine Eventually.of_forall fun θ hθ ↦ ?_
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      have h1 : ∀ φ : ℝ,
          ‖(SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - e2‖⁻¹ *
            ((SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - e2) ⟨1, by decide⟩ =
            ((2 * Real.sin (θ / 2))⁻¹ * Real.sin θ) * Real.sin φ := fun φ ↦ by
        rw [hnorm_eq hθ, show (⟨1, by decide⟩ : Fin 3) = 1 from rfl]
        simp [e2, SphericalHarmonic.coe_colatSpherePoint]; ring
      simp_rw [h1, intervalIntegral.integral_const_mul, integral_sin, Real.cos_two_pi,
        Real.cos_zero]; ring
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_zero]
    simp [e2]
  · have hcongr : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) π →
        (∫ φ in (0 : ℝ)..(2 * π),
          ‖(SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - e2‖⁻¹ *
            ((SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - e2) ⟨2, by decide⟩) *
          Real.sin θ = -(4 * Real.pi) * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) := by
      refine Eventually.of_forall fun θ hθ ↦ ?_
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      have hsin_pos : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])
      have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
        linarith [Real.cos_sq_add_sin_sq (θ / 2)]
      have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have h := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at h
      have h2 : ∀ φ : ℝ,
          ‖(SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - e2‖⁻¹ *
            ((SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - e2) ⟨2, by decide⟩ =
            -Real.sin (θ / 2) := fun φ ↦ by
        rw [hnorm_eq hθ, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
        simp only [PiLp.sub_apply, SphericalHarmonic.coe_colatSpherePoint,
          SphericalHarmonic.polarPoint3D_two, one_mul, e2, PiLp.single_apply, Fin.isValue,
          ↓reduceIte, hc]
        have hnz : Real.sin (θ / 2) ≠ 0 := hsin_pos.ne'
        field_simp [hnz]; ring
      simp_rw [h2, intervalIntegral.integral_const, sub_zero, smul_eq_mul, hs]; ring
    rw [intervalIntegral.integral_congr_ae hcongr]
    let F : ℝ → ℝ := fun θ ↦ -(8 * Real.pi / 3) * Real.sin (θ / 2) ^ 3
    have hsh (θ : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.sin (u / 2))
        (Real.cos (θ / 2) * (1 / 2)) θ := by
      have hc := (Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hder : ∀ θ ∈ Set.uIcc (0 : ℝ) π,
        HasDerivAt F (-(4 * Real.pi) * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2)) θ := fun θ _ ↦
      (((hsh θ).pow 3).const_mul (-(8 * Real.pi / 3))).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous _).intervalIntegrable 0 π)]
    dsimp [F, e2]; simp [Real.sin_zero, Real.sin_pi_div_two]

/-- Dipole integral identity on `S²`: `∫ x : S², ‖x - y‖⁻¹ • (x - y) = -(8π / 3) • y`. -/
theorem integral_toSphere_unit_dipole (y : S²) :
    ∫ x : S², ‖(x : ℝ³) - (y : ℝ³)‖⁻¹ • ((x : ℝ³) - (y : ℝ³)) ∂(volume : Measure ℝ³).toSphere =
      -(8 * Real.pi / 3 : ℝ) • (y : ℝ³) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_northPole y
  let f : ℝ³ → ℝ³ := fun v ↦ ‖v‖⁻¹ • v
  have hcomm : U (∫ x : S², f ((x : ℝ³) - (y : ℝ³)) ∂(volume : Measure ℝ³).toSphere) =
      ∫ x : S², U (f ((x : ℝ³) - (y : ℝ³))) ∂(volume : Measure ℝ³).toSphere :=
    (U.toLinearIsometry.integral_comp_comm _).symm
  have hmp := measurePreserving_unitSphereEquiv_toSphere U.symm
  have hchg : ∫ x : S², U (f ((x : ℝ³) - (y : ℝ³))) ∂(volume : Measure ℝ³).toSphere =
      ∫ x : S², ‖(x : ℝ³) - EuclideanSpace.single (2 : Fin 3) 1‖⁻¹ •
          ((x : ℝ³) - EuclideanSpace.single (2 : Fin 3) 1)
        ∂(volume : Measure ℝ³).toSphere := by
    conv_lhs =>
      rw [← hmp.integral_comp (measurableEmbedding_unitSphereEquiv_sm U.symm)
        (fun x : S² ↦ U (f ((x : ℝ³) - (y : ℝ³))))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hcoe : (U.symm.unitSphereEquiv x : ℝ³) = U.symm (x : ℝ³) :=
      LinearIsometryEquiv.coe_unitSphereEquiv_apply U.symm x
    have hsub : U (U.symm (x : ℝ³) - (y : ℝ³)) =
        (x : ℝ³) - EuclideanSpace.single (2 : Fin 3) 1 := by
      rw [map_sub, U.apply_symm_apply, hU]
    dsimp only [f]
    rw [hcoe, map_smul, hsub, show ‖U.symm (x : ℝ³) - (y : ℝ³)‖ =
      ‖U (U.symm (x : ℝ³) - (y : ℝ³))‖ from (U.norm_map _).symm, hsub]
  rw [hchg, integral_toSphere_unit_dipole_e2, ← hU, ← map_smul] at hcomm
  exact U.injective hcomm

private lemma integral_unitStokesDL_inner_normal {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere (0 : ℝ³) 1)) :
    sphereIntegral 0 1 (fun x ↦ ⟪sphereStokesDL 0 1 μ x, x⟫_ℝ) =
      -(1 / 2 : ℝ) * sphereIntegral 0 1 (fun y ↦ ⟪μ y, y⟫_ℝ) := by
  have hμc : Continuous fun y : S² ↦ μ (y : ℝ³) :=
    continuousOn_iff_continuous_domRestrict.mp hμ
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hμc.continuousOn
  let K : S² → S² → ℝ := fun x y ↦
    (3 / (16 * Real.pi)) * (‖(x : ℝ³) - (y : ℝ³)‖⁻¹ * ⟪(x : ℝ³) - (y : ℝ³), μ (y : ℝ³)⟫_ℝ)
  have hker : ∀ x y : S²,
      ⟪stressletKernel (x : ℝ³) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (μ (y : ℝ³)),
          (x : ℝ³)⟫_ℝ = K x y := fun x y ↦ by
    rw [stressletKernel_def, particleNormal_def, sub_zero, inv_one, one_smul, real_inner_smul_left]
    by_cases hxy : (x : ℝ³) = (y : ℝ³)
    · simp [hxy, K]
    · have hdp : 0 < ‖(x : ℝ³) - (y : ℝ³)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hq := norm_sub_sq_real (x : ℝ³) (y : ℝ³)
      rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y] at hq
      have hix : ⟪(x : ℝ³) - (y : ℝ³), (x : ℝ³)⟫_ℝ = (1 / 2 : ℝ) * ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x]
        linarith [real_inner_comm (x : ℝ³) (y : ℝ³)]
      have hiy : ⟪(x : ℝ³) - (y : ℝ³), (y : ℝ³)⟫_ℝ = -(1 / 2 : ℝ) * ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y]
        linarith
      have hrp : ‖(x : ℝ³) - (y : ℝ³)‖ ^ (-5 : ℝ) * ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2 *
          ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2 = ‖(x : ℝ³) - (y : ℝ³)‖⁻¹ := by
        rw [Real.rpow_neg hdp.le, Real.rpow_ofNat]; field_simp [hdp.ne']
      dsimp only [K]
      rw [hiy, hix]
      calc -(3 / (4 * Real.pi)) * ‖(x : ℝ³) - (y : ℝ³)‖ ^ (-5 : ℝ) *
              (-(1 / 2 : ℝ) * ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2) * ⟪(x : ℝ³) - (y : ℝ³), μ (y : ℝ³)⟫_ℝ *
              ((1 / 2 : ℝ) * ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2)
          = (3 / (16 * Real.pi)) * ((‖(x : ℝ³) - (y : ℝ³)‖ ^ (-5 : ℝ) *
              ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2 * ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2) *
              ⟪(x : ℝ³) - (y : ℝ³), μ (y : ℝ³)⟫_ℝ) := by ring
        _ = (3 / (16 * Real.pi)) * (‖(x : ℝ³) - (y : ℝ³)‖⁻¹ *
              ⟪(x : ℝ³) - (y : ℝ³), μ (y : ℝ³)⟫_ℝ) := by rw [hrp]
  have hK_int : Integrable (Function.uncurry K)
      (((volume : Measure ℝ³).toSphere).prod ((volume : Measure ℝ³).toSphere)) := by
    have hm : Measurable (Function.uncurry K) := by
      have hsub : Measurable (fun p : S² × S² ↦ (p.1 : ℝ³) - (p.2 : ℝ³)) :=
        ((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).measurable
      have hinv : Measurable (fun p : S² × S² ↦ ‖(p.1 : ℝ³) - (p.2 : ℝ³)‖⁻¹) :=
        (hsub.norm).inv
      have hin : Measurable (fun p : S² × S² ↦
          ⟪(p.1 : ℝ³) - (p.2 : ℝ³), μ (p.2 : ℝ³)⟫_ℝ) :=
        (((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).inner
          (hμc.comp continuous_snd)).measurable
      exact measurable_const.mul (hinv.mul hin)
    refine Integrable.of_bound hm.aestronglyMeasurable ((3 / (16 * Real.pi)) * max B 0)
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, K]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / (16 * Real.pi)),
      abs_mul, abs_inv, abs_norm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hd : ‖(p.1 : ℝ³) - (p.2 : ℝ³)‖ = 0
    · simp [hd]
    · have hdp : 0 < ‖(p.1 : ℝ³) - (p.2 : ℝ³)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
      have hμ_bd : ‖μ (p.2 : ℝ³)‖ ≤ max B 0 := (hB p.2 (mem_univ _)).trans (le_max_left _ _)
      calc ‖(p.1 : ℝ³) - (p.2 : ℝ³)‖⁻¹ * |⟪(p.1 : ℝ³) - (p.2 : ℝ³), μ (p.2 : ℝ³)⟫_ℝ|
          ≤ ‖(p.1 : ℝ³) - (p.2 : ℝ³)‖⁻¹ * (‖(p.1 : ℝ³) - (p.2 : ℝ³)‖ * max B 0) :=
            mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hμ_bd (norm_nonneg _))) (by positivity)
        _ = max B 0 := by field_simp [hdp.ne']
  have hLHS : sphereIntegral 0 1 (fun x ↦ ⟪sphereStokesDL 0 1 μ x, x⟫_ℝ) =
      ∫ x : S², ∫ y : S², K x y
        ∂(volume : Measure ℝ³).toSphere ∂(volume : Measure ℝ³).toSphere := by
    rw [sphereIntegral_def, one_pow, one_smul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [zero_add, one_smul, sphereStokesDL_def, sphereIntegral_def]
    simp only [zero_add, one_pow, one_smul]
    have hint := integrable_unitStokesDL_of_continuous hμ (x : ℝ³)
    have hcomm := ((innerSL ℝ (x : ℝ³)).integral_comp_comm hint).symm
    simp only [innerSL_apply_apply] at hcomm
    rw [real_inner_comm, hcomm]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [real_inner_comm]; exact hker x y
  rw [hLHS, MeasureTheory.integral_integral_swap hK_int, sphereIntegral_def, one_pow, one_smul,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [K]
  rw [integral_const_mul, zero_add, one_smul]
  have hrew : (fun x : S² ↦ ‖(x : ℝ³) - (y : ℝ³)‖⁻¹ * ⟪(x : ℝ³) - (y : ℝ³), μ (y : ℝ³)⟫_ℝ) =
      fun x : S² ↦ ⟪μ (y : ℝ³), ‖(x : ℝ³) - (y : ℝ³)‖⁻¹ • ((x : ℝ³) - (y : ℝ³))⟫_ℝ :=
    funext fun x ↦ by rw [real_inner_smul_right, real_inner_comm (μ (y : ℝ³))]
  rw [hrew]
  change (3 / (16 * Real.pi)) * (∫ x : S², (innerSL ℝ (μ (y : ℝ³)))
      (‖(x : ℝ³) - (y : ℝ³)‖⁻¹ • ((x : ℝ³) - (y : ℝ³))) ∂(volume : Measure ℝ³).toSphere) = _
  rw [(innerSL ℝ (μ (y : ℝ³))).integral_comp_comm (integrable_unit_dipole (y : ℝ³)),
    integral_toSphere_unit_dipole y, innerSL_apply_apply, real_inner_smul_right]
  field_simp [Real.pi_ne_zero]; ring

/-- Power–Miranda double-layer self-flux identity on the confining shell `Γ_∞`:
`∫_{Γ_∞} D_∞[μ_∞] · n_∞ = -(1/2) ∫_{Γ_∞} μ_∞ · n_∞`. -/
theorem sphereIntegral_shellStokesDL_inner_normal {RInf : ℝ} (hRInf : 0 < RInf) {μInf : ℝ³ → ℝ³}
    (hμInf : ContinuousOn μInf (confiningShell (some RInf))) :
    sphereIntegral 0 RInf (fun x ↦ ⟪shellStokesDL RInf μInf x, RInf⁻¹ • x⟫_ℝ) =
      -(1 / 2 : ℝ) * sphereIntegral 0 RInf (fun y ↦ ⟪μInf y, RInf⁻¹ • y⟫_ℝ) := by
  have hμc : ContinuousOn (fun z : ℝ³ ↦ μInf (RInf • z)) (Metric.sphere (0 : ℝ³) 1) := by
    have hμ' : ContinuousOn μInf (Metric.sphere (0 : ℝ³) RInf) := by
      simpa [confiningShell_some] using hμInf
    exact hμ'.comp (continuous_id.const_smul RInf).continuousOn fun z hz ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hRInf.le, hz, mul_one]
  have hunit := integral_unitStokesDL_inner_normal hμc
  have h1 : sphereIntegral 0 RInf (fun x ↦ ⟪shellStokesDL RInf μInf x, RInf⁻¹ • x⟫_ℝ) =
      RInf ^ 2 * sphereIntegral 0 1
        (fun x ↦ ⟪sphereStokesDL 0 1 (fun z ↦ μInf (RInf • z)) x, x⟫_ℝ) := by
    rw [sphereIntegral_def, sphereIntegral_def, one_pow, one_smul, smul_eq_mul]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [zero_add, zero_add, one_smul, shellStokesDL_eq_sphereStokesDL, sphereStokesDL_scaling hRInf,
      smul_smul, inv_mul_cancel₀ hRInf.ne', one_smul]
  have h2 : sphereIntegral 0 RInf (fun y ↦ ⟪μInf y, RInf⁻¹ • y⟫_ℝ) =
      RInf ^ 2 * sphereIntegral 0 1 (fun y ↦ ⟪μInf (RInf • y), y⟫_ℝ) := by
    rw [sphereIntegral_def, sphereIntegral_def, one_pow, one_smul, smul_eq_mul]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [zero_add, zero_add, one_smul, smul_smul, inv_mul_cancel₀ hRInf.ne', one_smul]
  rw [h1, h2, hunit]; ring

/-- Self-flux identity of `sphereStokesDL c r μ` across `S(c, r)`:
`∫_{S(c,r)} D[μ] · n = -(1/2) ∫_{S(c,r)} μ · n`. -/
theorem sphereIntegral_sphereStokesDL_inner_normal (c : ℝ³) {r : ℝ} (hr : 0 < r) {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere c r)) :
    sphereIntegral c r (fun x ↦ ⟪sphereStokesDL c r μ x, particleNormal c r x⟫_ℝ) =
      -(1 / 2 : ℝ) * sphereIntegral c r (fun y ↦ ⟪μ y, particleNormal c r y⟫_ℝ) := by
  have hμc : ContinuousOn (fun z : ℝ³ ↦ μ (c + r • z)) (Metric.sphere (0 : ℝ³) 1) :=
    hμ.comp (continuous_const.add (continuous_id.const_smul r)).continuousOn fun z hz ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le, hz, mul_one]
  have hunit := integral_unitStokesDL_inner_normal hμc
  have h1 : sphereIntegral c r (fun x ↦ ⟪sphereStokesDL c r μ x, particleNormal c r x⟫_ℝ) =
      r ^ 2 * sphereIntegral 0 1
        (fun x ↦ ⟪sphereStokesDL 0 1 (fun z ↦ μ (c + r • z)) x, x⟫_ℝ) := by
    rw [sphereIntegral_def, sphereIntegral_def, one_pow, one_smul, smul_eq_mul]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [zero_add, one_smul, sphereStokesDL_eq_unit c hr, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul, particleNormal_def, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
  have h2 : sphereIntegral c r (fun y ↦ ⟪μ y, particleNormal c r y⟫_ℝ) =
      r ^ 2 * sphereIntegral 0 1 (fun y ↦ ⟪μ (c + r • y), y⟫_ℝ) := by
    rw [sphereIntegral_def, sphereIntegral_def, one_pow, one_smul, smul_eq_mul]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [zero_add, one_smul, particleNormal_def, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
  rw [h1, h2, hunit]; ring

end SphericalMoments

end Papers.arxiv_2104_14068

end

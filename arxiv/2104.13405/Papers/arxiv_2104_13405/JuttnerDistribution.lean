module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byung-Hoon Hwang, Ho Lee, Seok-Bae Yun,
   "Relativistic BGK model for massless particles in the FLRW spacetime", arXiv:2104.13405,
   https://arxiv.org/abs/2104.13405. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13405.BoseEinsteinAnalytic
public import Papers.arxiv_2104_13405.FLRWSpacetime

/-!
# Relativistic Jüttner Equilibrium Distributions in the FLRW Spacetime

This module formalizes the covariant and contravariant macroscopic moment functionals, the
Landau–Lifshitz equilibrium cancellation conditions (`\eqref{cancellation 2}` and `line 74`), the
index-raising contravariant-to-covariant Jüttner bridge (`\eqref{general J(F) 2}`–`\eqref{general
J(F) 3}`), and the explicit determination of the relativistic Maxwell–Boltzmann and Bose–Einstein
Jüttner equilibrium distributions for massless particles in a flat Friedmann–Lemaître–Robertson–
Walker (FLRW) spacetime (`arXiv:2104.13405`, Sections 1.2 and 2), under standard Lean axioms.

## Main declarations

* **Covariant macroscopic moments**:
  `Papers.arxiv_2104_13405.distDensity`, `Papers.arxiv_2104_13405.distDensity_def`,
  `Papers.arxiv_2104_13405.distTemp`, `Papers.arxiv_2104_13405.distTemp_def`,
  `Papers.arxiv_2104_13405.three_mul_distTemp_eq`,
  `Papers.arxiv_2104_13405.three_mul_distDensity_mul_distTemp`.
* **Covariant and contravariant equilibrium cancellation conditions**:
  `Papers.arxiv_2104_13405.SatisfiesCovariantCancellation`,
  `Papers.arxiv_2104_13405.satisfiesCovariantCancellation_iff`,
  `Papers.arxiv_2104_13405.satisfiesCovariantCancellation_det_iff`,
  `Papers.arxiv_2104_13405.integral_spatial_isotropic_eq_zero`,
  `Papers.arxiv_2104_13405.satisfiesCovariantCancellation_eq_moments_iff`,
  `Papers.arxiv_2104_13405.SatisfiesContravariantCancellation`,
  `Papers.arxiv_2104_13405.satisfiesContravariantCancellation_iff`,
  `Papers.arxiv_2104_13405.satisfiesContravariantCancellation_iff_covariant`.
* **Maxwell–Boltzmann Jüttner distribution and contravariant bridge**:
  `Papers.arxiv_2104_13405.maxwellJuttner`, `Papers.arxiv_2104_13405.maxwellJuttner_def`,
  `Papers.arxiv_2104_13405.maxwellJuttner_apply`,
  `Papers.arxiv_2104_13405.maxwellJuttner_contra_eq_covariant`,
  `Papers.arxiv_2104_13405.maxwellJuttner_landauLifshitz`,
  `Papers.arxiv_2104_13405.mbEquilibrium`, `Papers.arxiv_2104_13405.mbEquilibrium_def`,
  `Papers.arxiv_2104_13405.mbEquilibrium_apply`, `Papers.arxiv_2104_13405.mbEquilibrium_pos`,
  `Papers.arxiv_2104_13405.mbEquilibrium_nonneg`,
  `Papers.arxiv_2104_13405.isIsotropicDist_mbEquilibrium`,
  `Papers.arxiv_2104_13405.integrable_mbEquilibrium`,
  `Papers.arxiv_2104_13405.integrable_norm_mul_mbEquilibrium`,
  `Papers.arxiv_2104_13405.distDensity_mbEquilibrium`,
  `Papers.arxiv_2104_13405.distTemp_mbEquilibrium`,
  `Papers.arxiv_2104_13405.maxwellJuttner_cancellation_iff`,
  `Papers.arxiv_2104_13405.maxwellJuttner_eq_mbEquilibrium_of_cancellation`,
  `Papers.arxiv_2104_13405.existsUnique_maxwellJuttner_of_cancellation`,
  `Papers.arxiv_2104_13405.satisfiesCovariantCancellation_mbEquilibrium`.
* **Bose–Einstein Jüttner distribution and contravariant bridge**:
  `Papers.arxiv_2104_13405.boseJuttner`, `Papers.arxiv_2104_13405.boseJuttner_def`,
  `Papers.arxiv_2104_13405.boseJuttner_apply`,
  `Papers.arxiv_2104_13405.boseJuttner_contra_eq_covariant`,
  `Papers.arxiv_2104_13405.boseJuttner_landauLifshitz`,
  `Papers.arxiv_2104_13405.BoseParamEqs`, `Papers.arxiv_2104_13405.boseParamEqs_iff`,
  `Papers.arxiv_2104_13405.isIsotropicDist_boseProfile`,
  `Papers.arxiv_2104_13405.boseProfile_moments_iff`,
  `Papers.arxiv_2104_13405.boseJuttner_cancellation_iff`,
  `Papers.arxiv_2104_13405.existsUnique_boseProfile_moments`,
  `Papers.arxiv_2104_13405.existsUnique_boseParamEqs`,
  `Papers.arxiv_2104_13405.boseParamC`, `Papers.arxiv_2104_13405.boseParamC_def`,
  `Papers.arxiv_2104_13405.boseParamC_spec`, `Papers.arxiv_2104_13405.boseParamC_pos`,
  `Papers.arxiv_2104_13405.boseBeta_boseParamC`, `Papers.arxiv_2104_13405.boseParamC_eq`,
  `Papers.arxiv_2104_13405.boseParamC_boseBeta`,
  `Papers.arxiv_2104_13405.boseParamGamma`, `Papers.arxiv_2104_13405.boseParamGamma_def`,
  `Papers.arxiv_2104_13405.boseParamGamma_pos`, `Papers.arxiv_2104_13405.boseParamGamma_eq`,
  `Papers.arxiv_2104_13405.boseParamEqs_boseParam`,
  `Papers.arxiv_2104_13405.boseEquilibrium`, `Papers.arxiv_2104_13405.boseEquilibrium_def`,
  `Papers.arxiv_2104_13405.boseEquilibrium_apply`,
  `Papers.arxiv_2104_13405.boseEquilibrium_pos`,
  `Papers.arxiv_2104_13405.isIsotropicDist_boseEquilibrium`,
  `Papers.arxiv_2104_13405.integrable_boseEquilibrium`,
  `Papers.arxiv_2104_13405.integrable_norm_mul_boseEquilibrium`,
  `Papers.arxiv_2104_13405.distDensity_boseEquilibrium`,
  `Papers.arxiv_2104_13405.distTemp_boseEquilibrium`,
  `Papers.arxiv_2104_13405.boseJuttner_eq_boseEquilibrium_of_cancellation`,
  `Papers.arxiv_2104_13405.existsUnique_boseJuttner_of_cancellation`,
  `Papers.arxiv_2104_13405.satisfiesCovariantCancellation_boseEquilibrium`,
  `Papers.arxiv_2104_13405.boseProfile_naive_scaling_ne`.

## Source correspondence

From Byung-Hoon Hwang, Ho Lee, and Seok-Bae Yun, *Relativistic BGK model for massless particles
in the FLRW spacetime* (`arXiv:2104.13405`, Sections 1.2 and 2):

* Contravariant Jüttner distributions and cancellation (lines 64–75):
  `SatisfiesContravariantCancellation`, `satisfiesContravariantCancellation_iff_covariant`,
  `maxwellJuttner_contra_eq_covariant`, `boseJuttner_contra_eq_covariant`.
* `` (lines 153–155): `maxwellJuttner`.
* `` (lines 158–160): `boseJuttner`.
* `` and `` (lines 204–207, 228–231):
  `SatisfiesCovariantCancellation`, `satisfiesCovariantCancellation_det_iff`,
  `integral_spatial_isotropic_eq_zero`, `satisfiesCovariantCancellation_eq_moments_iff`.
* Macroscopic covariant moments (line 218): `distDensity`, `distTemp`, `three_mul_distTemp_eq`,
  `three_mul_distDensity_mul_distTemp`.
* ``, ``, and `` (lines 210–242):
  `maxwellJuttner_landauLifshitz`, `mbEquilibrium`, `maxwellJuttner_cancellation_iff`,
  `maxwellJuttner_eq_mbEquilibrium_of_cancellation`, `existsUnique_maxwellJuttner_of_cancellation`,
  `satisfiesCovariantCancellation_mbEquilibrium`.
* ``, ``, ``, ``, and
  `` (lines 244–334): `boseJuttner_landauLifshitz`, `BoseParamEqs`,
  `boseProfile_moments_iff`, `boseJuttner_cancellation_iff`, `existsUnique_boseParamEqs`,
  `existsUnique_boseProfile_moments`, `boseParamC`, `boseParamGamma`, `boseEquilibrium`,
  `boseJuttner_eq_boseEquilibrium_of_cancellation`, `existsUnique_boseJuttner_of_cancellation`,
  `satisfiesCovariantCancellation_boseEquilibrium`, `boseProfile_naive_scaling_ne`.

## Formalization Notes

* In Section 2 (``, lines 288–291 of `arXiv:2104.13405`), the intermediate
  rescaled moment equations for `J(F)(v) = 1 / (exp(c + γ |v|) - 1)` are printed with positive
  powers `γ³` and `γ⁴` multiplying the unit-scale integrals rather than `γ⁻³` and `γ⁻⁴`. Under
  the substitution `u = γ v` on `ℝ³`, the Jacobian factors are `γ⁻³` and `γ⁻⁴`
  (`integral_boseProfile` and `integral_norm_mul_boseProfile`), which lead directly to the
  displayed parameter equations ``; at `c = 1` and `γ = 2`, the `γ³` and `γ⁴`
  expressions differ strictly from the actual moments (`boseProfile_naive_scaling_ne`).
-/

public section

namespace Papers.arxiv_2104_13405

open MeasureTheory

/-! ### Covariant Macroscopic Moments -/

/-- Covariant particle-number moment `ρ(F) = ∫ v, F(v) dv` of a distribution `F` on
three-momentum space `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def distDensity (F : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), F v

/-- Definitional unfolding of `distDensity`. -/
theorem distDensity_def (F : EuclideanSpace ℝ (Fin 3) → ℝ) :
    distDensity F = ∫ v : EuclideanSpace ℝ (Fin 3), F v := by rfl

/-- Covariant macroscopic temperature moment `T(F) = (∫ v, ‖v‖ * F(v) dv) / (3 * ∫ v, F(v) dv)`
of a distribution `F` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def distTemp (F : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F v) / (3 * ∫ v : EuclideanSpace ℝ (Fin 3), F v)

/-- Definitional unfolding of `distTemp`. -/
theorem distTemp_def (F : EuclideanSpace ℝ (Fin 3) → ℝ) :
    distTemp F =
      (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F v) / (3 * ∫ v : EuclideanSpace ℝ (Fin 3), F v) := by
  rfl

/-- Product identity `3 * ρ(F) * T(F) = ∫ v, ‖v‖ * F(v) dv` when `distDensity F ≠ 0`. -/
theorem three_mul_distDensity_mul_distTemp {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : distDensity F ≠ 0) :
    3 * distDensity F * distTemp F = ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F v := by
  rw [distTemp_def, ← distDensity_def]
  exact mul_div_cancel₀ _ (mul_ne_zero three_ne_zero hρ)

/-- Ratio identity `3 * T(F) = (∫ v, ‖v‖ * F(v) dv) / ρ(F)` when `distDensity F ≠ 0`. -/
theorem three_mul_distTemp_eq {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : distDensity F ≠ 0) :
    3 * distTemp F = (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F v) / distDensity F := by
  rw [eq_div_iff hρ]
  linarith [three_mul_distDensity_mul_distTemp hρ]

/-! ### Covariant and Contravariant Equilibrium Cancellation Conditions -/

/-- Covariant Landau–Lifshitz equilibrium cancellation conditions `\eqref{cancellation 2}` in
covariant three-momentum `v` with FLRW scale factor `R` (`√(-det η)`):
`U^α ∫ v_α (J(v) - F(v)) / (√(-det η) v_0) dv = 0` and
`∀ β, U^α ∫ v_α (η^{μβ} v_μ) (J(v) - F(v)) / (√(-det η) v_0) dv = 0`. -/
def SatisfiesCovariantCancellation (R : ℝ) (J F : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∑ α : Fin 4, landauLifshitzVelocity α *
      ∫ v : EuclideanSpace ℝ (Fin 3),
        covariantFourMomentum R v α * (J v - F v) /
          (Real.sqrt (-(flrwMetricMatrix R).det) * covariantFourMomentum R v 0)) = 0 ∧
    ∀ β : Fin 4,
      (∑ α : Fin 4, landauLifshitzVelocity α *
          ∫ v : EuclideanSpace ℝ (Fin 3),
            covariantFourMomentum R v α *
              (∑ μ : Fin 4, flrwInvMetricMatrix R μ β * covariantFourMomentum R v μ) *
              (J v - F v) /
              (Real.sqrt (-(flrwMetricMatrix R).det) * covariantFourMomentum R v 0)) = 0

/-- Definitional characterization of `SatisfiesCovariantCancellation`. -/
theorem satisfiesCovariantCancellation_iff (R : ℝ) (J F : EuclideanSpace ℝ (Fin 3) → ℝ) :
    SatisfiesCovariantCancellation R J F ↔
      (∑ α : Fin 4, landauLifshitzVelocity α *
          ∫ v : EuclideanSpace ℝ (Fin 3),
            covariantFourMomentum R v α * (J v - F v) /
              (Real.sqrt (-(flrwMetricMatrix R).det) * covariantFourMomentum R v 0)) = 0 ∧
        ∀ β : Fin 4,
          (∑ α : Fin 4, landauLifshitzVelocity α *
              ∫ v : EuclideanSpace ℝ (Fin 3),
                covariantFourMomentum R v α *
                  (∑ μ : Fin 4, flrwInvMetricMatrix R μ β * covariantFourMomentum R v μ) *
                  (J v - F v) /
                  (Real.sqrt (-(flrwMetricMatrix R).det) * covariantFourMomentum R v 0)) = 0 :=
  Iff.rfl

/-- For `0 ≤ R`, `SatisfiesCovariantCancellation R J F` simplifies `√(-det η)` to `R³`. -/
theorem satisfiesCovariantCancellation_det_iff {R : ℝ} (hR : 0 ≤ R)
    (J F : EuclideanSpace ℝ (Fin 3) → ℝ) :
    SatisfiesCovariantCancellation R J F ↔
      (∑ α : Fin 4, landauLifshitzVelocity α *
          ∫ v : EuclideanSpace ℝ (Fin 3),
            covariantFourMomentum R v α * (J v - F v) /
              (R ^ 3 * covariantFourMomentum R v 0)) = 0 ∧
        ∀ β : Fin 4,
          (∑ α : Fin 4, landauLifshitzVelocity α *
              ∫ v : EuclideanSpace ℝ (Fin 3),
                covariantFourMomentum R v α *
                  (∑ μ : Fin 4, flrwInvMetricMatrix R μ β * covariantFourMomentum R v μ) *
                  (J v - F v) / (R ^ 3 * covariantFourMomentum R v 0)) = 0 := by
  rw [satisfiesCovariantCancellation_iff, sqrt_neg_det_flrwMetricMatrix hR]

private theorem succ_ne_succ {i j : Fin 3} (h : i ≠ j) :
    i.succ ≠ j.succ := fun e ↦ h (Fin.succ_inj.mp e)

private theorem IsIsotropicDist.sub {J F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hJ : IsIsotropicDist J) (hF : IsIsotropicDist F) :
    IsIsotropicDist (fun v ↦ J v - F v) := by
  rw [isIsotropicDist_iff] at hJ hF ⊢
  intro U v
  rw [hJ U v, hF U v]

/-- For an isotropic distribution `f` on `EuclideanSpace ℝ (Fin 3)`, every spatial first moment
`∫ v, v i * f v` vanishes by reflection invariance under `LinearIsometryEquiv.neg ℝ`. -/
theorem integral_spatial_isotropic_eq_zero {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsIsotropicDist f) (i : Fin 3) :
    ∫ v : EuclideanSpace ℝ (Fin 3), v i * f v = 0 := by
  let U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.neg ℝ
  have heq : (∫ v : EuclideanSpace ℝ (Fin 3), (U v) i * f (U v)) =
      ∫ v : EuclideanSpace ℝ (Fin 3), v i * f v :=
    U.measurePreserving.integral_comp' (f := U.toMeasurableEquiv) (fun v ↦ v i * f v)
  have hodd : (fun v : EuclideanSpace ℝ (Fin 3) ↦ (U v) i * f (U v)) =
      fun v ↦ -(v i * f v) := by
    ext v
    simp [U, hf.neg_eq v]
  rw [hodd, integral_neg] at heq
  linarith

/-- For `0 < R` and isotropic integrable distributions `J` and `F` with integrable first radial
moments, `SatisfiesCovariantCancellation R J F` holds if and only if `J` and `F` have equal
zeroth and first moments: `(∫ v, J v) = (∫ v, F v)` and `(∫ v, ‖v‖ * J v) = (∫ v, ‖v‖ * F v)`. -/
theorem satisfiesCovariantCancellation_eq_moments_iff {R : ℝ}
    {J F : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R)
    (hJ_iso : IsIsotropicDist J) (hF_iso : IsIsotropicDist F)
    (hJ_int : Integrable J) (hF_int : Integrable F)
    (hJv_int : Integrable (fun v ↦ ‖v‖ * J v))
    (hFv_int : Integrable (fun v ↦ ‖v‖ * F v)) :
    SatisfiesCovariantCancellation R J F ↔
      (∫ v, J v) = (∫ v, F v) ∧ (∫ v, ‖v‖ * J v) = (∫ v, ‖v‖ * F v) := by
  rw [satisfiesCovariantCancellation_det_iff hR.le]
  have hfirst :
      (∑ α : Fin 4, landauLifshitzVelocity α *
          ∫ v : EuclideanSpace ℝ (Fin 3),
            covariantFourMomentum R v α * (J v - F v) /
              (R ^ 3 * covariantFourMomentum R v 0)) =
        (R ^ 3)⁻¹ * ((∫ v, J v) - ∫ v, F v) := by
    rw [Fin.sum_univ_succ]
    simp only [landauLifshitzVelocity_zero, one_mul, landauLifshitzVelocity_succ, zero_mul,
      Finset.sum_const_zero, add_zero]
    have hae : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        covariantFourMomentum R v 0 * (J v - F v) / (R ^ 3 * covariantFourMomentum R v 0)) =ᵐ[
          volume] fun v ↦ (R ^ 3)⁻¹ * (J v - F v) := by
      filter_upwards [ae_ne_zero_three] with v hv
      have hv0 : covariantFourMomentum R v 0 ≠ 0 := by
        rw [covariantFourMomentum_zero]
        exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hR.ne')) (norm_ne_zero_iff.mpr hv)
      field_simp [hR.ne', hv0]
    rw [integral_congr_ae hae, integral_const_mul, integral_sub hJ_int hF_int]
  have hsecond_zero :
      (∑ α : Fin 4, landauLifshitzVelocity α *
          ∫ v : EuclideanSpace ℝ (Fin 3),
            covariantFourMomentum R v α *
              (∑ μ : Fin 4, flrwInvMetricMatrix R μ 0 * covariantFourMomentum R v μ) *
              (J v - F v) / (R ^ 3 * covariantFourMomentum R v 0)) =
        (R ^ 4)⁻¹ * ((∫ v, ‖v‖ * J v) - ∫ v, ‖v‖ * F v) := by
    rw [Fin.sum_univ_succ]
    simp only [landauLifshitzVelocity_zero, one_mul, landauLifshitzVelocity_succ, zero_mul,
      Finset.sum_const_zero, add_zero]
    have hμ0 : ∀ v : EuclideanSpace ℝ (Fin 3),
        (∑ μ : Fin 4, flrwInvMetricMatrix R μ 0 * covariantFourMomentum R v μ) =
          R⁻¹ * ‖v‖ := by
      intro v
      rw [Fin.sum_univ_succ]
      simp
    have hpt : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        covariantFourMomentum R v 0 *
          (∑ μ : Fin 4, flrwInvMetricMatrix R μ 0 * covariantFourMomentum R v μ) *
          (J v - F v) / (R ^ 3 * covariantFourMomentum R v 0)) =
        fun v ↦ (R ^ 4)⁻¹ * (‖v‖ * J v - ‖v‖ * F v) := by
      ext v
      rw [hμ0 v]
      by_cases hv : v = 0
      · simp [hv]
      · have hv0 : covariantFourMomentum R v 0 ≠ 0 := by
          rw [covariantFourMomentum_zero]
          exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hR.ne')) (norm_ne_zero_iff.mpr hv)
        field_simp [hR.ne', hv0]
    rw [hpt, integral_const_mul, integral_sub hJv_int hFv_int]
  have hsecond_succ : ∀ i : Fin 3,
      (∑ α : Fin 4, landauLifshitzVelocity α *
          ∫ v : EuclideanSpace ℝ (Fin 3),
            covariantFourMomentum R v α *
              (∑ μ : Fin 4, flrwInvMetricMatrix R μ i.succ * covariantFourMomentum R v μ) *
              (J v - F v) / (R ^ 3 * covariantFourMomentum R v 0)) = 0 := by
    intro i
    rw [Fin.sum_univ_succ]
    simp only [landauLifshitzVelocity_zero, one_mul, landauLifshitzVelocity_succ, zero_mul,
      Finset.sum_const_zero, add_zero]
    have hμi : ∀ v : EuclideanSpace ℝ (Fin 3),
        (∑ μ : Fin 4, flrwInvMetricMatrix R μ i.succ * covariantFourMomentum R v μ) =
          (R ^ 2)⁻¹ * v i := by
      intro v
      rw [Fin.sum_univ_succ]
      simp only [flrwInvMetricMatrix_apply_ne _ (Fin.succ_ne_zero i).symm, zero_mul, zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [flrwInvMetricMatrix_apply_ne _ (succ_ne_succ hj), zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hpt : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        covariantFourMomentum R v 0 *
          (∑ μ : Fin 4, flrwInvMetricMatrix R μ i.succ * covariantFourMomentum R v μ) *
          (J v - F v) / (R ^ 3 * covariantFourMomentum R v 0)) =
        fun v ↦ (R ^ 5)⁻¹ * (v i * (J v - F v)) := by
      ext v
      rw [hμi v]
      by_cases hv : v = 0
      · simp [hv]
      · have hv0 : covariantFourMomentum R v 0 ≠ 0 := by
          rw [covariantFourMomentum_zero]
          exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hR.ne')) (norm_ne_zero_iff.mpr hv)
        field_simp [hR.ne', hv0]
    rw [hpt, integral_const_mul, integral_spatial_isotropic_eq_zero (hJ_iso.sub hF_iso) i,
      mul_zero]
  rw [hfirst, Fin.forall_fin_succ, hsecond_zero]
  simp only [hsecond_succ, implies_true, and_true]
  have hR3 : (R ^ 3)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 3 hR.ne')
  have hR4 : (R ^ 4)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 4 hR.ne')
  rw [mul_eq_zero_iff_left hR3, sub_eq_zero, mul_eq_zero_iff_left hR4, sub_eq_zero]

/-- Contravariant Landau–Lifshitz equilibrium cancellation conditions (`main.tex:74`) in
contravariant three-momentum `p` with FLRW scale factor `R` (`√(-|η|)`):
`∑ μ, U^μ ∫ p, p_μ (Jc p - Fc p) √(-|η|) / p^0 = 0` and
`∀ ν, ∑ μ, U^μ ∫ p, p_μ p^ν (Jc p - Fc p) √(-|η|) / p^0 = 0`. -/
def SatisfiesContravariantCancellation (R : ℝ) (Jc Fc : EuclideanSpace ℝ (Fin 3) → ℝ) :
    Prop :=
  (∑ μ : Fin 4, landauLifshitzVelocity μ *
      ∫ p : EuclideanSpace ℝ (Fin 3),
        covariantFourMomentumOfContra R p μ * (Jc p - Fc p) *
          Real.sqrt (-(flrwMetricMatrix R).det) / contravariantFourMomentum R p 0) = 0 ∧
    ∀ ν : Fin 4,
      (∑ μ : Fin 4, landauLifshitzVelocity μ *
          ∫ p : EuclideanSpace ℝ (Fin 3),
            covariantFourMomentumOfContra R p μ * contravariantFourMomentum R p ν *
              (Jc p - Fc p) * Real.sqrt (-(flrwMetricMatrix R).det) /
              contravariantFourMomentum R p 0) = 0

/-- Definitional characterization of `SatisfiesContravariantCancellation`. -/
theorem satisfiesContravariantCancellation_iff (R : ℝ)
    (Jc Fc : EuclideanSpace ℝ (Fin 3) → ℝ) :
    SatisfiesContravariantCancellation R Jc Fc ↔
      (∑ μ : Fin 4, landauLifshitzVelocity μ *
          ∫ p : EuclideanSpace ℝ (Fin 3),
            covariantFourMomentumOfContra R p μ * (Jc p - Fc p) *
              Real.sqrt (-(flrwMetricMatrix R).det) / contravariantFourMomentum R p 0) = 0 ∧
        ∀ ν : Fin 4,
          (∑ μ : Fin 4, landauLifshitzVelocity μ *
              ∫ p : EuclideanSpace ℝ (Fin 3),
                covariantFourMomentumOfContra R p μ * contravariantFourMomentum R p ν *
                  (Jc p - Fc p) * Real.sqrt (-(flrwMetricMatrix R).det) /
                  contravariantFourMomentum R p 0) = 0 :=
  Iff.rfl

private theorem invMetric_covariantFourMomentum_eq_contra {R : ℝ} (hR : R ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) (ν : Fin 4) :
    (∑ α : Fin 4, flrwInvMetricMatrix R α ν * covariantFourMomentum R v α) =
      contravariantFourMomentum R ((R ^ 2)⁻¹ • v) ν := by
  refine Fin.cases ?_ (fun i ↦ ?_) ν
  · rw [Fin.sum_univ_succ]
    simp only [flrwInvMetricMatrix_zero_zero, covariantFourMomentum_zero,
      flrwInvMetricMatrix_apply_ne _ (Fin.succ_ne_zero _), zero_mul,
      Finset.sum_const_zero, add_zero, contravariantFourMomentum_zero, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg R))]
    field_simp [hR]
  · rw [Fin.sum_univ_succ]
    simp only [flrwInvMetricMatrix_apply_ne _ (Fin.succ_ne_zero i).symm, zero_mul, zero_add,
      contravariantFourMomentum_succ, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [flrwInvMetricMatrix_apply_ne _ (succ_ne_succ hj), zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- Equivalence between contravariant equilibrium cancellation (`main.tex:74`) and covariant
equilibrium cancellation (`\eqref{cancellation 2}`) under the 3D change of variables
`v = R² p` (`Jc p = J (R² p)`, `Fc p = F (R² p)`) for `0 < R`. -/
theorem satisfiesContravariantCancellation_iff_covariant {R : ℝ}
    {J F Jc Fc : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R)
    (hJc : ∀ p, Jc p = J (R ^ 2 • p)) (hFc : ∀ p, Fc p = F (R ^ 2 • p)) :
    SatisfiesContravariantCancellation R Jc Fc ↔ SatisfiesCovariantCancellation R J F := by
  rw [satisfiesContravariantCancellation_iff, satisfiesCovariantCancellation_iff,
    sqrt_neg_det_flrwMetricMatrix hR.le]
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hR6_ne : (R ^ 2) ^ (3 : ℕ) ≠ 0 := pow_ne_zero 3 hR2.ne'
  have h0_eq :
      (∑ μ : Fin 4, landauLifshitzVelocity μ *
          ∫ p : EuclideanSpace ℝ (Fin 3),
            covariantFourMomentumOfContra R p μ * (Jc p - Fc p) * R ^ 3 /
              contravariantFourMomentum R p 0) =
        -(∑ α : Fin 4, landauLifshitzVelocity α *
            ∫ v : EuclideanSpace ℝ (Fin 3),
              covariantFourMomentum R v α * (J v - F v) /
                (R ^ 3 * covariantFourMomentum R v 0)) := by
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
      covariantFourMomentum R v 0 * (J v - F v) / (R ^ 3 * covariantFourMomentum R v 0)
    have hcomp :
        (fun p : EuclideanSpace ℝ (Fin 3) ↦
          covariantFourMomentumOfContra R p 0 * (Jc p - Fc p) * R ^ 3 /
            contravariantFourMomentum R p 0) =ᵐ[volume]
          fun p ↦ -((R ^ 2) ^ (3 : ℕ) * g (R ^ 2 • p)) := by
      filter_upwards [ae_ne_zero_three] with p hp
      have hp_ne : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
      have hv_ne : ‖R ^ 2 • p‖ ≠ 0 := norm_ne_zero_iff.mpr (smul_ne_zero hR2.ne' hp)
      dsimp only [g]
      rw [hJc p, hFc p, covariantFourMomentumOfContra_zero, contravariantFourMomentum_zero,
        covariantFourMomentum_zero, norm_smul, Real.norm_of_nonneg hR2.le]
      field_simp [hR.ne', hp_ne, hv_ne]
    have hint := MeasureTheory.Measure.integral_comp_smul_of_nonneg
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) g (R ^ 2) (hR := hR2.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hint
    have hlhs :
        (∑ μ : Fin 4, landauLifshitzVelocity μ *
          ∫ p : EuclideanSpace ℝ (Fin 3),
            covariantFourMomentumOfContra R p μ * (Jc p - Fc p) * R ^ 3 /
              contravariantFourMomentum R p 0) =
          -(∫ v : EuclideanSpace ℝ (Fin 3), g v) := by
      rw [Fin.sum_univ_succ]
      simp only [landauLifshitzVelocity_zero, one_mul, landauLifshitzVelocity_succ, zero_mul,
        Finset.sum_const_zero, add_zero]
      rw [integral_congr_ae hcomp, integral_neg, integral_const_mul, hint]
      field_simp [hR6_ne]
    have hrhs :
        (∑ α : Fin 4, landauLifshitzVelocity α *
          ∫ v : EuclideanSpace ℝ (Fin 3),
            covariantFourMomentum R v α * (J v - F v) /
              (R ^ 3 * covariantFourMomentum R v 0)) =
          ∫ v : EuclideanSpace ℝ (Fin 3), g v := by
      rw [Fin.sum_univ_succ]
      simp only [landauLifshitzVelocity_zero, one_mul, landauLifshitzVelocity_succ, zero_mul,
        Finset.sum_const_zero, add_zero]
      rfl
    rw [hlhs, hrhs]
  have h1_eq : ∀ ν : Fin 4,
      (∑ μ : Fin 4, landauLifshitzVelocity μ *
          ∫ p : EuclideanSpace ℝ (Fin 3),
            covariantFourMomentumOfContra R p μ * contravariantFourMomentum R p ν *
              (Jc p - Fc p) * R ^ 3 / contravariantFourMomentum R p 0) =
        -(∑ α : Fin 4, landauLifshitzVelocity α *
            ∫ v : EuclideanSpace ℝ (Fin 3),
              covariantFourMomentum R v α *
                (∑ μ : Fin 4, flrwInvMetricMatrix R μ ν * covariantFourMomentum R v μ) *
                (J v - F v) / (R ^ 3 * covariantFourMomentum R v 0)) := by
    intro ν
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
      covariantFourMomentum R v 0 *
        (∑ μ : Fin 4, flrwInvMetricMatrix R μ ν * covariantFourMomentum R v μ) *
        (J v - F v) / (R ^ 3 * covariantFourMomentum R v 0)
    have hcomp :
        (fun p : EuclideanSpace ℝ (Fin 3) ↦
          covariantFourMomentumOfContra R p 0 * contravariantFourMomentum R p ν *
            (Jc p - Fc p) * R ^ 3 / contravariantFourMomentum R p 0) =ᵐ[volume]
          fun p ↦ -((R ^ 2) ^ (3 : ℕ) * g (R ^ 2 • p)) := by
      filter_upwards [ae_ne_zero_three] with p hp
      have hp_ne : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
      have hv_ne : ‖R ^ 2 • p‖ ≠ 0 := norm_ne_zero_iff.mpr (smul_ne_zero hR2.ne' hp)
      have hsmul_inv : (R ^ 2)⁻¹ • (R ^ 2 • p) = p := by
        rw [smul_smul, inv_mul_cancel₀ hR2.ne', one_smul]
      dsimp only [g]
      rw [invMetric_covariantFourMomentum_eq_contra hR.ne' (R ^ 2 • p) ν, hsmul_inv,
        hJc p, hFc p, covariantFourMomentumOfContra_zero, contravariantFourMomentum_zero,
        covariantFourMomentum_zero, norm_smul, Real.norm_of_nonneg hR2.le]
      field_simp [hR.ne', hp_ne, hv_ne]
    have hint := MeasureTheory.Measure.integral_comp_smul_of_nonneg
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) g (R ^ 2) (hR := hR2.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hint
    have hlhs :
        (∑ μ : Fin 4, landauLifshitzVelocity μ *
          ∫ p : EuclideanSpace ℝ (Fin 3),
            covariantFourMomentumOfContra R p μ * contravariantFourMomentum R p ν *
              (Jc p - Fc p) * R ^ 3 / contravariantFourMomentum R p 0) =
          -(∫ v : EuclideanSpace ℝ (Fin 3), g v) := by
      rw [Fin.sum_univ_succ]
      simp only [landauLifshitzVelocity_zero, one_mul, landauLifshitzVelocity_succ, zero_mul,
        Finset.sum_const_zero, add_zero]
      rw [integral_congr_ae hcomp, integral_neg, integral_const_mul, hint]
      field_simp [hR6_ne]
    have hrhs :
        (∑ α : Fin 4, landauLifshitzVelocity α *
          ∫ v : EuclideanSpace ℝ (Fin 3),
            covariantFourMomentum R v α *
              (∑ μ : Fin 4, flrwInvMetricMatrix R μ ν * covariantFourMomentum R v μ) *
              (J v - F v) / (R ^ 3 * covariantFourMomentum R v 0)) =
          ∫ v : EuclideanSpace ℝ (Fin 3), g v := by
      rw [Fin.sum_univ_succ]
      simp only [landauLifshitzVelocity_zero, one_mul, landauLifshitzVelocity_succ, zero_mul,
        Finset.sum_const_zero, add_zero]
      rfl
    rw [hlhs, hrhs]
  rw [h0_eq, neg_eq_zero]
  refine and_congr_right fun _ ↦ forall_congr' fun ν ↦ ?_
  rw [h1_eq ν, neg_eq_zero]

/-! ### Maxwell–Boltzmann Jüttner Distribution -/

/-- Relativistic Maxwell–Boltzmann Jüttner distribution
`exp(μ_E / T_E + (U_E^α v_α) / T_E)` in covariant three-momentum `v` with FLRW scale factor
`R`. -/
noncomputable def maxwellJuttner (μ_E T_E R : ℝ) (U_E : EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (μ_E / T_E + (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E)

/-- Function-level definitional unfolding of `maxwellJuttner`. -/
theorem maxwellJuttner_def (μ_E T_E R : ℝ) (U_E : EuclideanSpace ℝ (Fin 4)) :
    maxwellJuttner μ_E T_E R U_E = fun v : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (μ_E / T_E + (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) := by
  rfl

/-- Pointwise evaluation of `maxwellJuttner`. -/
@[simp, grind =]
theorem maxwellJuttner_apply (μ_E T_E R : ℝ) (U_E : EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 3)) :
    maxwellJuttner μ_E T_E R U_E v =
      Real.exp (μ_E / T_E + (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) := by
  rfl

/-- Contravariant-to-covariant bridge (`main.tex:66` ↔ `\eqref{general J(F) 2}`) for the
Maxwell–Boltzmann Jüttner distribution: for `0 < R`, substituting `p_α = η_{αβ} p^β` and
`v = R² p` pulls back `maxwellJuttner μ_E T_E R U_E (R² p)` identically to
`exp(μ_E / T_E + (U_E^α p_α) / T_E)`. -/
theorem maxwellJuttner_contra_eq_covariant {μ_E T_E R : ℝ} (hR : 0 < R)
    (U_E : EuclideanSpace ℝ (Fin 4)) (p : EuclideanSpace ℝ (Fin 3)) :
    Real.exp (μ_E / T_E + (∑ α : Fin 4, U_E α * covariantFourMomentumOfContra R p α) / T_E) =
      maxwellJuttner μ_E T_E R U_E (R ^ 2 • p) := by
  rw [maxwellJuttner_apply, covariantFourMomentum_smul_sq hR p]

/-- In the comoving Landau–Lifshitz frame `U_E = (1, 0, 0, 0)` with `R ≠ 0`, `maxwellJuttner`
reduces to `exp(μ_E / T_E - ‖v‖ / (R * T_E))`. -/
theorem maxwellJuttner_landauLifshitz {μ_E T_E R : ℝ} (hR : R ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    maxwellJuttner μ_E T_E R landauLifshitzVelocity v =
      Real.exp (μ_E / T_E - ‖v‖ / (R * T_E)) := by
  rw [maxwellJuttner_apply, Fin.sum_univ_succ]
  simp only [landauLifshitzVelocity_zero, one_mul, covariantFourMomentum_zero,
    landauLifshitzVelocity_succ, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  by_cases hT : T_E = 0
  · simp [hT]
  · field_simp [hR, hT]
    ring

/-- Explicit Maxwell–Boltzmann equilibrium distribution `(ρ / (8 π T³)) * exp(- ‖v‖ / T)`
parametrized by covariant moment density `ρ` and temperature `T`. -/
noncomputable def mbEquilibrium (ρ T : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (ρ / (8 * Real.pi * T ^ 3)) * Real.exp (- ‖v‖ / T)

/-- Function-level definitional unfolding of `mbEquilibrium`. -/
theorem mbEquilibrium_def (ρ T : ℝ) :
    mbEquilibrium ρ T = fun v : EuclideanSpace ℝ (Fin 3) ↦
      (ρ / (8 * Real.pi * T ^ 3)) * Real.exp (- ‖v‖ / T) := by
  rfl

/-- Pointwise evaluation of `mbEquilibrium`. -/
@[simp, grind =]
theorem mbEquilibrium_apply (ρ T : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    mbEquilibrium ρ T v = (ρ / (8 * Real.pi * T ^ 3)) * Real.exp (- ‖v‖ / T) := by
  rfl

/-- Strict positivity of `mbEquilibrium ρ T v` for `0 < ρ` and `0 < T`. -/
theorem mbEquilibrium_pos {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (v : EuclideanSpace ℝ (Fin 3)) : 0 < mbEquilibrium ρ T v := by
  rw [mbEquilibrium_apply]
  positivity

/-- Nonnegativity of `mbEquilibrium ρ T v` for `0 ≤ ρ` and `0 ≤ T`. -/
theorem mbEquilibrium_nonneg {ρ T : ℝ} (hρ : 0 ≤ ρ) (hT : 0 ≤ T)
    (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ mbEquilibrium ρ T v := by
  rw [mbEquilibrium_apply]
  positivity

/-- Radial isotropy of `mbEquilibrium ρ T`. -/
theorem isIsotropicDist_mbEquilibrium (ρ T : ℝ) : IsIsotropicDist (mbEquilibrium ρ T) :=
  IsIsotropicDist.of_radial (fun r ↦ (ρ / (8 * Real.pi * T ^ 3)) * Real.exp (- r / T))

/-- Integrability of `mbEquilibrium ρ T` on `EuclideanSpace ℝ (Fin 3)` for `0 < T`. -/
theorem integrable_mbEquilibrium (ρ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (mbEquilibrium ρ T) := by
  rw [mbEquilibrium_def]
  exact (integrable_exp_neg_norm_div hT).const_mul (ρ / (8 * Real.pi * T ^ 3))

/-- Integrability of `v ↦ ‖v‖ * mbEquilibrium ρ T v` on `EuclideanSpace ℝ (Fin 3)` for
`0 < T`. -/
theorem integrable_norm_mul_mbEquilibrium (ρ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * mbEquilibrium ρ T v) := by
  have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * mbEquilibrium ρ T v) =
      fun v ↦ (ρ / (8 * Real.pi * T ^ 3)) * (‖v‖ * Real.exp (- ‖v‖ / T)) := by
    ext v
    rw [mbEquilibrium_apply]
    ring
  rw [heq]
  exact (integrable_norm_mul_exp_neg_norm_div hT).const_mul (ρ / (8 * Real.pi * T ^ 3))

/-- Zeroth moment identity `distDensity (mbEquilibrium ρ T) = ρ` for `0 < T`. -/
theorem distDensity_mbEquilibrium (ρ : ℝ) {T : ℝ} (hT : 0 < T) :
    distDensity (mbEquilibrium ρ T) = ρ := by
  rw [distDensity_def, mbEquilibrium_def, integral_const_mul, integral_exp_neg_norm_div hT]
  field_simp [Real.pi_ne_zero, hT.ne']

/-- Temperature moment identity `distTemp (mbEquilibrium ρ T) = T` for `0 < ρ` and `0 < T`. -/
theorem distTemp_mbEquilibrium {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) :
    distTemp (mbEquilibrium ρ T) = T := by
  rw [distTemp_def, ← distDensity_def (mbEquilibrium ρ T), distDensity_mbEquilibrium ρ hT]
  have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * mbEquilibrium ρ T v) =
      fun v ↦ (ρ / (8 * Real.pi * T ^ 3)) * (‖v‖ * Real.exp (- ‖v‖ / T)) := by
    ext v
    rw [mbEquilibrium_apply]
    ring
  rw [heq, integral_const_mul, integral_norm_mul_exp_neg_norm_div hT]
  field_simp [Real.pi_ne_zero, hρ.ne', hT.ne']
  ring

/-- Characterization of the covariant cancellation conditions for the Maxwell–Boltzmann Jüttner
distribution in the Landau–Lifshitz frame: for `0 < R`, `0 < T_E`, and an isotropic integrable
distribution `F` with `0 < distDensity F` and `0 < distTemp F`, cancellation holds if and only if
`T_E = R⁻¹ * distTemp F` and `exp(μ_E / T_E) = distDensity F / (8 π (distTemp F)³)`. -/
theorem maxwellJuttner_cancellation_iff {μ_E T_E R : ℝ} {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hTE : 0 < T_E) (hF_iso : IsIsotropicDist F)
    (hF_int : Integrable F) (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hρ : 0 < distDensity F) (hT : 0 < distTemp F) :
    SatisfiesCovariantCancellation R
        (maxwellJuttner μ_E T_E R landauLifshitzVelocity) F ↔
      T_E = R⁻¹ * distTemp F ∧
        Real.exp (μ_E / T_E) = distDensity F / (8 * Real.pi * (distTemp F) ^ 3) := by
  have hRT : 0 < R * T_E := mul_pos hR hTE
  have hJ_eq : maxwellJuttner μ_E T_E R landauLifshitzVelocity =
      fun v : EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (μ_E / T_E) * Real.exp (- ‖v‖ / (R * T_E)) := by
    ext v
    rw [maxwellJuttner_landauLifshitz hR.ne' v, sub_eq_add_neg, ← neg_div, Real.exp_add]
  have hJ_iso : IsIsotropicDist (maxwellJuttner μ_E T_E R landauLifshitzVelocity) := by
    rw [hJ_eq]
    exact IsIsotropicDist.of_radial (fun r ↦ Real.exp (μ_E / T_E) * Real.exp (- r / (R * T_E)))
  have hJ_int : Integrable (maxwellJuttner μ_E T_E R landauLifshitzVelocity) := by
    rw [hJ_eq]
    exact (integrable_exp_neg_norm_div hRT).const_mul _
  have hJv_eq : (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ‖v‖ * maxwellJuttner μ_E T_E R landauLifshitzVelocity v) =
      fun v ↦ Real.exp (μ_E / T_E) * (‖v‖ * Real.exp (- ‖v‖ / (R * T_E))) := by
    ext v
    rw [congrFun hJ_eq v]
    ring
  have hJv_int : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ‖v‖ * maxwellJuttner μ_E T_E R landauLifshitzVelocity v) := by
    rw [hJv_eq]
    exact (integrable_norm_mul_exp_neg_norm_div hRT).const_mul _
  rw [satisfiesCovariantCancellation_eq_moments_iff hR hJ_iso hF_iso hJ_int hF_int hJv_int hFv_int]
  have hint0 : (∫ v, maxwellJuttner μ_E T_E R landauLifshitzVelocity v) =
      Real.exp (μ_E / T_E) * (8 * Real.pi * (R * T_E) ^ 3) := by
    rw [hJ_eq, integral_const_mul, integral_exp_neg_norm_div hRT]
  have hint1 : (∫ v, ‖v‖ * maxwellJuttner μ_E T_E R landauLifshitzVelocity v) =
      Real.exp (μ_E / T_E) * (24 * Real.pi * (R * T_E) ^ 4) := by
    rw [hJv_eq, integral_const_mul, integral_norm_mul_exp_neg_norm_div hRT]
  rw [hint0, hint1, ← distDensity_def, ← three_mul_distDensity_mul_distTemp hρ.ne']
  constructor
  · rintro ⟨hm0, hm1⟩
    have hfac_pos : 0 < 24 * Real.pi * (R * T_E) ^ 3 * Real.exp (μ_E / T_E) := by positivity
    have hRTE : R * T_E = distTemp F := by
      apply mul_left_cancel₀ hfac_pos.ne'
      calc
        24 * Real.pi * (R * T_E) ^ 3 * Real.exp (μ_E / T_E) * (R * T_E)
            = Real.exp (μ_E / T_E) * (24 * Real.pi * (R * T_E) ^ 4) := by ring
        _ = 3 * distDensity F * distTemp F := hm1
        _ = 3 * (Real.exp (μ_E / T_E) * (8 * Real.pi * (R * T_E) ^ 3)) * distTemp F := by
            rw [← hm0]
        _ = 24 * Real.pi * (R * T_E) ^ 3 * Real.exp (μ_E / T_E) * distTemp F := by ring
    have hTE_eq : T_E = R⁻¹ * distTemp F := by
      rw [← hRTE, inv_mul_cancel_left₀ hR.ne']
    have hexp_eq : Real.exp (μ_E / T_E) = distDensity F / (8 * Real.pi * (distTemp F) ^ 3) := by
      rw [eq_div_iff (by positivity : 8 * Real.pi * (distTemp F) ^ 3 ≠ 0)]
      rw [hRTE] at hm0
      exact hm0
    exact ⟨hTE_eq, hexp_eq⟩
  · rintro ⟨hTE_eq, hexp_eq⟩
    have hRTE : R * T_E = distTemp F := by
      rw [hTE_eq, mul_inv_cancel_left₀ hR.ne']
    rw [hRTE, hexp_eq]
    refine ⟨by field_simp [Real.pi_ne_zero, hT.ne'], ?_⟩
    field_simp [Real.pi_ne_zero, hT.ne']
    ring

/-- Any Landau–Lifshitz Maxwell–Boltzmann Jüttner distribution satisfying the covariant
cancellation conditions against `F` coincides with `mbEquilibrium (distDensity F) (distTemp F)`. -/
theorem maxwellJuttner_eq_mbEquilibrium_of_cancellation {μ_E T_E R : ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R) (hTE : 0 < T_E)
    (hF_iso : IsIsotropicDist F) (hF_int : Integrable F)
    (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hρ : 0 < distDensity F) (hT : 0 < distTemp F)
    (hcancel : SatisfiesCovariantCancellation R
      (maxwellJuttner μ_E T_E R landauLifshitzVelocity) F) :
    maxwellJuttner μ_E T_E R landauLifshitzVelocity =
      mbEquilibrium (distDensity F) (distTemp F) := by
  obtain ⟨hTE_eq, hexp_eq⟩ :=
    (maxwellJuttner_cancellation_iff hR hTE hF_iso hF_int hFv_int hρ hT).mp hcancel
  have hRTE : R * T_E = distTemp F := by rw [hTE_eq, mul_inv_cancel_left₀ hR.ne']
  ext v
  rw [maxwellJuttner_landauLifshitz hR.ne' v, mbEquilibrium_apply, hRTE, sub_eq_add_neg,
    ← neg_div, Real.exp_add, hexp_eq]

/-- Existence and uniqueness of equilibrium parameters `(μ_E, T_E)` with `0 < T_E` such that
`maxwellJuttner μ_E T_E R landauLifshitzVelocity` satisfies covariant cancellation against `F`. -/
theorem existsUnique_maxwellJuttner_of_cancellation {R : ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R)
    (hF_iso : IsIsotropicDist F) (hF_int : Integrable F)
    (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hρ : 0 < distDensity F) (hT : 0 < distTemp F) :
    ∃! p : ℝ × ℝ, 0 < p.2 ∧
      SatisfiesCovariantCancellation R
        (maxwellJuttner p.1 p.2 R landauLifshitzVelocity) F := by
  let t0 : ℝ := R⁻¹ * distTemp F
  let q0 : ℝ := distDensity F / (8 * Real.pi * (distTemp F) ^ 3)
  have ht0 : 0 < t0 := mul_pos (inv_pos.mpr hR) hT
  have hq0 : 0 < q0 := by positivity
  refine ⟨(t0 * Real.log q0, t0), ⟨ht0, ?_⟩, ?_⟩
  · rw [maxwellJuttner_cancellation_iff hR ht0 hF_iso hF_int hFv_int hρ hT]
    refine ⟨rfl, ?_⟩
    rw [mul_div_cancel_left₀ _ ht0.ne', Real.exp_log hq0]
  · rintro ⟨μ', T'⟩ ⟨hT', hcanc'⟩
    rw [maxwellJuttner_cancellation_iff hR hT' hF_iso hF_int hFv_int hρ hT] at hcanc'
    obtain ⟨hT'_eq, hexp'⟩ := hcanc'
    have hT'_t0 : T' = t0 := hT'_eq
    subst hT'_t0
    have hlog : μ' / t0 = Real.log q0 := by
      rw [← Real.exp_eq_exp, hexp', Real.exp_log hq0]
    have hμ' : μ' = t0 * Real.log q0 := by
      rw [← hlog, mul_div_cancel₀ _ ht0.ne']
    exact Prod.ext hμ' rfl

/-- The explicit Maxwell–Boltzmann equilibrium `mbEquilibrium ρ T` satisfies covariant
cancellation against every isotropic integrable distribution `F` with `distDensity F = ρ` and
`distTemp F = T` (`0 < R`, `0 < ρ`, `0 < T`). -/
theorem satisfiesCovariantCancellation_mbEquilibrium {R ρ T : ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (hF_iso : IsIsotropicDist F) (hF_int : Integrable F)
    (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hF_ρ : distDensity F = ρ) (hF_T : distTemp F = T) :
    SatisfiesCovariantCancellation R (mbEquilibrium ρ T) F := by
  rw [satisfiesCovariantCancellation_eq_moments_iff hR (isIsotropicDist_mbEquilibrium ρ T) hF_iso
    (integrable_mbEquilibrium ρ hT) hF_int (integrable_norm_mul_mbEquilibrium ρ hT) hFv_int]
  have hmb_ρ : distDensity (mbEquilibrium ρ T) = ρ := distDensity_mbEquilibrium ρ hT
  have hmb_T : distTemp (mbEquilibrium ρ T) = T := distTemp_mbEquilibrium hρ hT
  have hmb_ne : distDensity (mbEquilibrium ρ T) ≠ 0 := by rw [hmb_ρ]; exact hρ.ne'
  have hF_ne : distDensity F ≠ 0 := by rw [hF_ρ]; exact hρ.ne'
  refine ⟨?_, ?_⟩
  · rw [← distDensity_def, ← distDensity_def, hmb_ρ, hF_ρ]
  · rw [← three_mul_distDensity_mul_distTemp hmb_ne, ← three_mul_distDensity_mul_distTemp hF_ne,
      hmb_ρ, hmb_T, hF_ρ, hF_T]

/-! ### Bose–Einstein Jüttner Distribution -/

/-- Relativistic Bose–Einstein Jüttner distribution
`1 / (exp(-μ_E / T_E - (U_E^α v_α) / T_E) - 1)` in covariant three-momentum `v` with FLRW scale
factor `R`. -/
noncomputable def boseJuttner (μ_E T_E R : ℝ) (U_E : EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / (Real.exp (-μ_E / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) - 1)

/-- Function-level definitional unfolding of `boseJuttner`. -/
theorem boseJuttner_def (μ_E T_E R : ℝ) (U_E : EuclideanSpace ℝ (Fin 4)) :
    boseJuttner μ_E T_E R U_E = fun v : EuclideanSpace ℝ (Fin 3) ↦
      1 / (Real.exp (-μ_E / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) -
        1) := by
  rfl

/-- Pointwise evaluation of `boseJuttner`. -/
@[simp, grind =]
theorem boseJuttner_apply (μ_E T_E R : ℝ) (U_E : EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 3)) :
    boseJuttner μ_E T_E R U_E v =
      1 / (Real.exp (-μ_E / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) -
        1) := by
  rfl

/-- Contravariant-to-covariant bridge (`main.tex:67` ↔ `\eqref{general J(F) 3}`) for the
Bose–Einstein Jüttner distribution: for `0 < R`, substituting `p_α = η_{αβ} p^β` and
`v = R² p` pulls back `boseJuttner μ_E T_E R U_E (R² p)` identically to
`1 / (exp(-μ_E / T_E - (U_E^α p_α) / T_E) - 1)`. -/
theorem boseJuttner_contra_eq_covariant {μ_E T_E R : ℝ} (hR : 0 < R)
    (U_E : EuclideanSpace ℝ (Fin 4)) (p : EuclideanSpace ℝ (Fin 3)) :
    1 / (Real.exp
        (-μ_E / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentumOfContra R p α) / T_E) - 1) =
      boseJuttner μ_E T_E R U_E (R ^ 2 • p) := by
  rw [boseJuttner_apply, covariantFourMomentum_smul_sq hR p]

/-- In the comoving Landau–Lifshitz frame `U_E = (1, 0, 0, 0)` with `R ≠ 0`, `boseJuttner`
reduces to `boseProfile (-μ_E / T_E) (R * T_E)⁻¹`. -/
theorem boseJuttner_landauLifshitz {μ_E T_E R : ℝ} (hR : R ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    boseJuttner μ_E T_E R landauLifshitzVelocity v =
      boseProfile (-μ_E / T_E) (R * T_E)⁻¹ v := by
  rw [boseJuttner_apply, boseProfile_apply, Fin.sum_univ_succ]
  simp only [landauLifshitzVelocity_zero, one_mul, covariantFourMomentum_zero,
    landauLifshitzVelocity_succ, zero_mul, Finset.sum_const_zero, add_zero]
  congr 3
  by_cases hT : T_E = 0
  · simp [hT]
  · field_simp [hR, hT]
    ring

/-- Nonlinear equilibrium parameter equations relating `(c, γ)` to macroscopic moments `(ρ, T)` in
relativistic Bose–Einstein statistics:
`boseBeta c = ρ / (3 * T) ^ 3` and `γ = ρ ^ (-1/3) * (boseDensityIntegral c) ^ (1/3)`. -/
def BoseParamEqs (c γ ρ T : ℝ) : Prop :=
  boseBeta c = ρ / (3 * T) ^ 3 ∧
    γ = ρ ^ (-(1 / 3 : ℝ)) * (boseDensityIntegral c) ^ (1 / 3 : ℝ)

/-- Definitional characterization of `BoseParamEqs`. -/
theorem boseParamEqs_iff (c γ ρ T : ℝ) :
    BoseParamEqs c γ ρ T ↔
      boseBeta c = ρ / (3 * T) ^ 3 ∧
        γ = ρ ^ (-(1 / 3 : ℝ)) * (boseDensityIntegral c) ^ (1 / 3 : ℝ) :=
  Iff.rfl

/-- Radial isotropy of `boseProfile c γ`. -/
theorem isIsotropicDist_boseProfile (c γ : ℝ) : IsIsotropicDist (boseProfile c γ) := by
  rw [boseProfile_def]
  exact IsIsotropicDist.of_radial (fun r ↦ 1 / (Real.exp (c + γ * r) - 1))

private lemma pow_three_inj {a b : ℝ} (h : a ^ 3 = b ^ 3) : a = b := by
  have hfac : (a - b) * ((a + b / 2) ^ 2 + 3 / 4 * b ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hab | hsq
  · linarith
  · have hb : b = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (a + b / 2), sq_nonneg b])
    subst hb
    simpa using h

private lemma boseGamma_formula_pow_three {ρ I₀ : ℝ} (hρ : 0 < ρ) (hI₀ : 0 < I₀) :
    (ρ ^ (-(1 / 3 : ℝ)) * I₀ ^ (1 / 3 : ℝ)) ^ 3 = I₀ / ρ := by
  rw [mul_pow, ← Real.rpow_natCast (ρ ^ _), ← Real.rpow_natCast (I₀ ^ _),
    ← Real.rpow_mul hρ.le, ← Real.rpow_mul hI₀.le]
  norm_num
  rw [Real.rpow_neg_one, inv_mul_eq_div]

/-- For `0 < c`, `0 < γ`, `0 < ρ`, and `0 < T`, the 3D Bose–Einstein profile `boseProfile c γ`
has zeroth moment `ρ` and first moment `3 * ρ * T` if and only if `BoseParamEqs c γ ρ T` holds. -/
theorem boseProfile_moments_iff {c γ ρ T : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hρ : 0 < ρ) (hT : 0 < T) :
    ((∫ v, boseProfile c γ v) = ρ ∧ (∫ v, ‖v‖ * boseProfile c γ v) = 3 * ρ * T) ↔
      BoseParamEqs c γ ρ T := by
  rw [integral_boseProfile hc hγ, integral_norm_mul_boseProfile hc hγ, boseParamEqs_iff,
    boseBeta_def]
  have hI0 : 0 < boseDensityIntegral c := boseDensityIntegral_pos hc
  have hI1 : 0 < boseEnergyIntegral c := boseEnergyIntegral_pos hc
  constructor
  · rintro ⟨hm0, hm1⟩
    have hI0_eq : boseDensityIntegral c = γ ^ 3 * ρ := by
      field_simp [hγ.ne'] at hm0 ⊢
      linarith
    have hI1_eq : boseEnergyIntegral c = 3 * γ ^ 4 * ρ * T := by
      field_simp [hγ.ne'] at hm1 ⊢
      linarith
    refine ⟨?_, ?_⟩
    · rw [hI0_eq, hI1_eq]
      field_simp [hγ.ne', hρ.ne', hT.ne']
    · apply pow_three_inj
      rw [boseGamma_formula_pow_three hρ hI0, hI0_eq]
      field_simp [hρ.ne']
  · rintro ⟨hβ, hγ_eq⟩
    have hγ3 : γ ^ 3 = boseDensityIntegral c / ρ := by
      rw [hγ_eq, boseGamma_formula_pow_three hρ hI0]
    have hI0_eq : boseDensityIntegral c = γ ^ 3 * ρ := by
      rw [hγ3, div_mul_cancel₀ _ hρ.ne']
    have hm0 : γ⁻¹ ^ 3 * boseDensityIntegral c = ρ := by
      rw [hI0_eq]
      field_simp [hγ.ne']
    have hI1_cube : (boseEnergyIntegral c) ^ 3 = (3 * γ ^ 4 * ρ * T) ^ 3 := by
      apply mul_right_cancel₀ hρ.ne'
      have hcross : (boseEnergyIntegral c) ^ 3 * ρ =
          (boseDensityIntegral c) ^ 4 * (3 * T) ^ 3 := by
        field_simp [hI1.ne', hT.ne'] at hβ
        linarith
      rw [hcross, hI0_eq]
      ring
    have hI1_eq : boseEnergyIntegral c = 3 * γ ^ 4 * ρ * T := pow_three_inj hI1_cube
    have hm1 : γ⁻¹ ^ 4 * boseEnergyIntegral c = 3 * ρ * T := by
      rw [hI1_eq]
      field_simp [hγ.ne']
    exact ⟨hm0, hm1⟩

/-- Characterization of the covariant cancellation conditions for the Bose–Einstein Jüttner
distribution in the Landau–Lifshitz frame when `μ_E < 0`, `0 < T_E`, and `0 < R`. -/
theorem boseJuttner_cancellation_iff {μ_E T_E R : ℝ} {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hμ : μ_E < 0) (hTE : 0 < T_E) (hR : 0 < R)
    (hF_iso : IsIsotropicDist F) (hF_int : Integrable F)
    (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hρ : 0 < distDensity F) (hT : 0 < distTemp F) :
    SatisfiesCovariantCancellation R
        (boseJuttner μ_E T_E R landauLifshitzVelocity) F ↔
      BoseParamEqs (-μ_E / T_E) (R * T_E)⁻¹ (distDensity F) (distTemp F) := by
  have hc : 0 < -μ_E / T_E := div_pos (neg_pos.mpr hμ) hTE
  have hγ : 0 < (R * T_E)⁻¹ := inv_pos.mpr (mul_pos hR hTE)
  have hJ_eq : boseJuttner μ_E T_E R landauLifshitzVelocity =
      boseProfile (-μ_E / T_E) (R * T_E)⁻¹ :=
    funext (boseJuttner_landauLifshitz hR.ne')
  rw [hJ_eq, satisfiesCovariantCancellation_eq_moments_iff hR
    (isIsotropicDist_boseProfile _ _) hF_iso
    (integrable_boseProfile hc hγ) hF_int
    (integrable_norm_mul_boseProfile hc hγ) hFv_int,
    ← distDensity_def F, ← three_mul_distDensity_mul_distTemp hρ.ne',
    boseProfile_moments_iff hc hγ hρ hT]

/-- Unique determination of `(c, γ)` with `0 < c` and `0 < γ` matching given positive particle
density `ρ` and energy `3 * ρ * T` whenever `0 < ρ / (3 * T) ^ 3 < aperyRatioBound`. -/
theorem existsUnique_boseProfile_moments {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (h_lo : 0 < ρ / (3 * T) ^ 3) (h_hi : ρ / (3 * T) ^ 3 < aperyRatioBound) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      (∫ v, boseProfile p.1 p.2 v) = ρ ∧ (∫ v, ‖v‖ * boseProfile p.1 p.2 v) = 3 * ρ * T := by
  obtain ⟨c, ⟨hc, hβ⟩, hc_uniq⟩ := existsUnique_boseBeta_eq h_lo h_hi
  let γ : ℝ := ρ ^ (-(1 / 3 : ℝ)) * (boseDensityIntegral c) ^ (1 / 3 : ℝ)
  have hγ : 0 < γ :=
    mul_pos (Real.rpow_pos_of_pos hρ _) (Real.rpow_pos_of_pos (boseDensityIntegral_pos hc) _)
  refine ⟨(c, γ), ⟨hc, hγ, (boseProfile_moments_iff hc hγ hρ hT).mpr ⟨hβ, rfl⟩⟩, ?_⟩
  rintro ⟨c', γ'⟩ ⟨hc', hγ', hm0, hm1⟩
  obtain ⟨hβ', hγ'_eq⟩ := (boseProfile_moments_iff hc' hγ' hρ hT).mp ⟨hm0, hm1⟩
  have hc'_eq : c' = c := hc_uniq c' ⟨hc', hβ'⟩
  subst hc'_eq
  exact Prod.ext rfl hγ'_eq

/-- Unique determination of `(c, γ)` with `0 < c` and `0 < γ` solving `BoseParamEqs c γ ρ T`
whenever `0 < ρ`, `0 < T`, and `0 < ρ / (3 * T) ^ 3 < aperyRatioBound`. -/
theorem existsUnique_boseParamEqs {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (h_lo : 0 < ρ / (3 * T) ^ 3) (h_hi : ρ / (3 * T) ^ 3 < aperyRatioBound) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ BoseParamEqs p.1 p.2 ρ T := by
  obtain ⟨p, ⟨hp1, hp2, hm0, hm1⟩, hp_uniq⟩ :=
    existsUnique_boseProfile_moments hρ hT h_lo h_hi
  refine ⟨p, ⟨hp1, hp2, (boseProfile_moments_iff hp1 hp2 hρ hT).mp ⟨hm0, hm1⟩⟩, ?_⟩
  rintro p' ⟨hp1', hp2', hparam'⟩
  obtain ⟨hm0', hm1'⟩ := (boseProfile_moments_iff hp1' hp2' hρ hT).mpr hparam'
  exact hp_uniq p' ⟨hp1', hp2', hm0', hm1'⟩

/-! ### Canonical Bose–Einstein Equilibrium Profile -/

/-- Canonical Bose–Einstein fugacity parameter `c(ρ, T)` inverting `boseBeta` on `(0, ∞)` at
`ρ / (3 * T) ^ 3`. -/
noncomputable def boseParamC (ρ T : ℝ) : ℝ :=
  Function.invFunOn boseBeta (Set.Ioi 0) (ρ / (3 * T) ^ 3)

/-- Definitional unfolding of `boseParamC`. -/
theorem boseParamC_def (ρ T : ℝ) :
    boseParamC ρ T = Function.invFunOn boseBeta (Set.Ioi 0) (ρ / (3 * T) ^ 3) := by rfl

/-- Defining specification of `boseParamC`: when `0 < ρ / (3 * T) ^ 3 < aperyRatioBound`,
`0 < boseParamC ρ T` and `boseBeta (boseParamC ρ T) = ρ / (3 * T) ^ 3`. -/
theorem boseParamC_spec {ρ T : ℝ} (h_lo : 0 < ρ / (3 * T) ^ 3)
    (h_hi : ρ / (3 * T) ^ 3 < aperyRatioBound) :
    0 < boseParamC ρ T ∧ boseBeta (boseParamC ρ T) = ρ / (3 * T) ^ 3 := by
  rw [boseParamC_def]
  have hex : ∃ c ∈ Set.Ioi (0 : ℝ), boseBeta c = ρ / (3 * T) ^ 3 := by
    obtain ⟨c, ⟨hc, hβ⟩, _⟩ := existsUnique_boseBeta_eq h_lo h_hi
    exact ⟨c, Set.mem_Ioi.mpr hc, hβ⟩
  exact ⟨Set.mem_Ioi.mp (Function.invFunOn_mem hex), Function.invFunOn_eq hex⟩

/-- Positivity of `boseParamC ρ T` when `0 < ρ / (3 * T) ^ 3 < aperyRatioBound`. -/
theorem boseParamC_pos {ρ T : ℝ} (h_lo : 0 < ρ / (3 * T) ^ 3)
    (h_hi : ρ / (3 * T) ^ 3 < aperyRatioBound) :
    0 < boseParamC ρ T :=
  (boseParamC_spec h_lo h_hi).1

/-- Right-inverse identity `boseBeta (boseParamC ρ T) = ρ / (3 * T) ^ 3` when
`0 < ρ / (3 * T) ^ 3 < aperyRatioBound`. -/
theorem boseBeta_boseParamC {ρ T : ℝ} (h_lo : 0 < ρ / (3 * T) ^ 3)
    (h_hi : ρ / (3 * T) ^ 3 < aperyRatioBound) :
    boseBeta (boseParamC ρ T) = ρ / (3 * T) ^ 3 :=
  (boseParamC_spec h_lo h_hi).2

/-- Uniqueness characterization of `boseParamC`: if `0 < c` and `boseBeta c = ρ / (3 * T) ^ 3`,
then `boseParamC ρ T = c`. -/
theorem boseParamC_eq {ρ T c : ℝ} (hc : 0 < c) (hβ : boseBeta c = ρ / (3 * T) ^ 3) :
    boseParamC ρ T = c := by
  have hmem := boseBeta_mem_Ioo hc
  rw [hβ] at hmem
  have hspec := boseParamC_spec hmem.1 hmem.2
  exact strictAntiOn_boseBeta.injOn hspec.1 hc (hspec.2.trans hβ.symm)

/-- Left-inverse identity `boseParamC (boseBeta c * (3 * T) ^ 3) T = c` for `0 < c` and
`T ≠ 0`. -/
theorem boseParamC_boseBeta {c T : ℝ} (hc : 0 < c) (hT : T ≠ 0) :
    boseParamC (boseBeta c * (3 * T) ^ 3) T = c :=
  boseParamC_eq hc (by field_simp [hT])

/-- Canonical Bose–Einstein inverse-temperature scale parameter
`γ(ρ, T) = ρ ^ (-1/3) * (boseDensityIntegral (boseParamC ρ T)) ^ (1/3)`. -/
noncomputable def boseParamGamma (ρ T : ℝ) : ℝ :=
  ρ ^ (-(1 / 3 : ℝ)) * (boseDensityIntegral (boseParamC ρ T)) ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `boseParamGamma`. -/
theorem boseParamGamma_def (ρ T : ℝ) :
    boseParamGamma ρ T =
      ρ ^ (-(1 / 3 : ℝ)) * (boseDensityIntegral (boseParamC ρ T)) ^ (1 / 3 : ℝ) := by
  rfl

/-- Strict positivity of `boseParamGamma ρ T` when `0 < ρ`, `0 < T`, and
`ρ / (3 * T) ^ 3 < aperyRatioBound`. -/
theorem boseParamGamma_pos {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (h_hi : ρ / (3 * T) ^ 3 < aperyRatioBound) :
    0 < boseParamGamma ρ T := by
  have h_lo : 0 < ρ / (3 * T) ^ 3 := by positivity
  rw [boseParamGamma_def]
  exact mul_pos (Real.rpow_pos_of_pos hρ _)
    (Real.rpow_pos_of_pos (boseDensityIntegral_pos (boseParamC_pos h_lo h_hi)) _)

/-- Uniqueness characterization of `boseParamGamma`: if `0 < c` and `BoseParamEqs c γ ρ T`,
then `boseParamGamma ρ T = γ`. -/
theorem boseParamGamma_eq {ρ T c γ : ℝ} (hc : 0 < c) (h : BoseParamEqs c γ ρ T) :
    boseParamGamma ρ T = γ := by
  rw [boseParamEqs_iff] at h
  rw [boseParamGamma_def, boseParamC_eq hc h.1, h.2]

/-- The canonical pair `(boseParamC ρ T, boseParamGamma ρ T)` satisfies `BoseParamEqs` whenever
`0 < ρ / (3 * T) ^ 3 < aperyRatioBound`. -/
theorem boseParamEqs_boseParam {ρ T : ℝ} (h_lo : 0 < ρ / (3 * T) ^ 3)
    (h_hi : ρ / (3 * T) ^ 3 < aperyRatioBound) :
    BoseParamEqs (boseParamC ρ T) (boseParamGamma ρ T) ρ T :=
  ⟨boseBeta_boseParamC h_lo h_hi, boseParamGamma_def ρ T⟩

/-- Canonical relativistic Bose–Einstein equilibrium distribution
`boseProfile (boseParamC ρ T) (boseParamGamma ρ T)` determined by covariant moments `(ρ, T)`. -/
noncomputable def boseEquilibrium (ρ T : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  boseProfile (boseParamC ρ T) (boseParamGamma ρ T)

/-- Function-level definitional unfolding of `boseEquilibrium`. -/
theorem boseEquilibrium_def (ρ T : ℝ) :
    boseEquilibrium ρ T = boseProfile (boseParamC ρ T) (boseParamGamma ρ T) := by rfl

/-- Pointwise evaluation of `boseEquilibrium`. -/
@[simp, grind =]
theorem boseEquilibrium_apply (ρ T : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    boseEquilibrium ρ T v = boseProfile (boseParamC ρ T) (boseParamGamma ρ T) v := by rfl

/-- Strict positivity of `boseEquilibrium ρ T v` for `0 < ρ`, `0 < T`, and
`ρ / (3 * T) ^ 3 < aperyRatioBound`. -/
theorem boseEquilibrium_pos {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (h_hi : ρ / (3 * T) ^ 3 < aperyRatioBound) (v : EuclideanSpace ℝ (Fin 3)) :
    0 < boseEquilibrium ρ T v := by
  have h_lo : 0 < ρ / (3 * T) ^ 3 := by positivity
  exact boseProfile_pos (boseParamC_pos h_lo h_hi) (boseParamGamma_pos hρ hT h_hi).le v

/-- Radial isotropy of `boseEquilibrium ρ T`. -/
theorem isIsotropicDist_boseEquilibrium (ρ T : ℝ) : IsIsotropicDist (boseEquilibrium ρ T) :=
  isIsotropicDist_boseProfile (boseParamC ρ T) (boseParamGamma ρ T)

/-- Integrability of `boseEquilibrium ρ T` on `EuclideanSpace ℝ (Fin 3)` when `0 < ρ`, `0 < T`,
and `ρ / (3 * T) ^ 3 < aperyRatioBound`. -/
theorem integrable_boseEquilibrium {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (h_hi : ρ / (3 * T) ^ 3 < aperyRatioBound) :
    Integrable (boseEquilibrium ρ T) := by
  have h_lo : 0 < ρ / (3 * T) ^ 3 := by positivity
  exact integrable_boseProfile (boseParamC_pos h_lo h_hi) (boseParamGamma_pos hρ hT h_hi)

/-- Integrability of `v ↦ ‖v‖ * boseEquilibrium ρ T v` on `EuclideanSpace ℝ (Fin 3)` when
`0 < ρ`, `0 < T`, and `ρ / (3 * T) ^ 3 < aperyRatioBound`. -/
theorem integrable_norm_mul_boseEquilibrium {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (h_hi : ρ / (3 * T) ^ 3 < aperyRatioBound) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * boseEquilibrium ρ T v) := by
  have h_lo : 0 < ρ / (3 * T) ^ 3 := by positivity
  exact integrable_norm_mul_boseProfile (boseParamC_pos h_lo h_hi) (boseParamGamma_pos hρ hT h_hi)

/-- Zeroth moment identity `distDensity (boseEquilibrium ρ T) = ρ` when `0 < ρ`, `0 < T`, and
`ρ / (3 * T) ^ 3 < aperyRatioBound`. -/
theorem distDensity_boseEquilibrium {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (h_hi : ρ / (3 * T) ^ 3 < aperyRatioBound) :
    distDensity (boseEquilibrium ρ T) = ρ := by
  have h_lo : 0 < ρ / (3 * T) ^ 3 := by positivity
  have hc := boseParamC_pos h_lo h_hi
  have hγ := boseParamGamma_pos hρ hT h_hi
  rw [distDensity_def, boseEquilibrium_def]
  exact ((boseProfile_moments_iff hc hγ hρ hT).mpr (boseParamEqs_boseParam h_lo h_hi)).1

/-- Temperature moment identity `distTemp (boseEquilibrium ρ T) = T` when `0 < ρ`, `0 < T`, and
`ρ / (3 * T) ^ 3 < aperyRatioBound`. -/
theorem distTemp_boseEquilibrium {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (h_hi : ρ / (3 * T) ^ 3 < aperyRatioBound) :
    distTemp (boseEquilibrium ρ T) = T := by
  have h_lo : 0 < ρ / (3 * T) ^ 3 := by positivity
  have hc := boseParamC_pos h_lo h_hi
  have hγ := boseParamGamma_pos hρ hT h_hi
  have hm := (boseProfile_moments_iff hc hγ hρ hT).mpr (boseParamEqs_boseParam h_lo h_hi)
  rw [distTemp_def, boseEquilibrium_def, hm.1, hm.2]
  field_simp [hρ.ne']

/-- Any Landau–Lifshitz Bose–Einstein Jüttner distribution with `μ_E < 0` and `0 < T_E`
satisfying covariant cancellation against `F` coincides with
`boseEquilibrium (distDensity F) (distTemp F)`. -/
theorem boseJuttner_eq_boseEquilibrium_of_cancellation {μ_E T_E R : ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hμ : μ_E < 0) (hTE : 0 < T_E) (hR : 0 < R)
    (hF_iso : IsIsotropicDist F) (hF_int : Integrable F)
    (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hρ : 0 < distDensity F) (hT : 0 < distTemp F)
    (hcancel : SatisfiesCovariantCancellation R
      (boseJuttner μ_E T_E R landauLifshitzVelocity) F) :
    boseJuttner μ_E T_E R landauLifshitzVelocity =
      boseEquilibrium (distDensity F) (distTemp F) := by
  have hc : 0 < -μ_E / T_E := div_pos (neg_pos.mpr hμ) hTE
  have hparam :=
    (boseJuttner_cancellation_iff hμ hTE hR hF_iso hF_int hFv_int hρ hT).mp hcancel
  have hc_eq : boseParamC (distDensity F) (distTemp F) = -μ_E / T_E :=
    boseParamC_eq hc hparam.1
  have hγ_eq : boseParamGamma (distDensity F) (distTemp F) = (R * T_E)⁻¹ :=
    boseParamGamma_eq hc hparam
  ext v
  rw [boseJuttner_landauLifshitz hR.ne' v, boseEquilibrium_apply, hc_eq, hγ_eq]

/-- Existence and uniqueness of equilibrium parameters `(μ_E, T_E)` with `μ_E < 0` and `0 < T_E`
such that `boseJuttner μ_E T_E R landauLifshitzVelocity` satisfies covariant cancellation against
`F`, under the Apéry ratio bound `distDensity F / (3 * distTemp F) ^ 3 < aperyRatioBound`. -/
theorem existsUnique_boseJuttner_of_cancellation {R : ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R)
    (hF_iso : IsIsotropicDist F) (hF_int : Integrable F)
    (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hρ : 0 < distDensity F) (hT : 0 < distTemp F)
    (h_hi : distDensity F / (3 * distTemp F) ^ 3 < aperyRatioBound) :
    ∃! p : ℝ × ℝ, p.1 < 0 ∧ 0 < p.2 ∧
      SatisfiesCovariantCancellation R
        (boseJuttner p.1 p.2 R landauLifshitzVelocity) F := by
  have h_lo : 0 < distDensity F / (3 * distTemp F) ^ 3 := by positivity
  let c0 := boseParamC (distDensity F) (distTemp F)
  let γ0 := boseParamGamma (distDensity F) (distTemp F)
  have hc0 : 0 < c0 := boseParamC_pos h_lo h_hi
  have hγ0 : 0 < γ0 := boseParamGamma_pos hρ hT h_hi
  let t0 : ℝ := (R * γ0)⁻¹
  let μ0 : ℝ := -(c0 * t0)
  have ht0 : 0 < t0 := inv_pos.mpr (mul_pos hR hγ0)
  have hμ0 : μ0 < 0 := neg_neg_of_pos (mul_pos hc0 ht0)
  have hc_val : -μ0 / t0 = c0 := by
    dsimp only [μ0]
    rw [neg_neg, mul_div_cancel_right₀ _ ht0.ne']
  have hγ_val : (R * t0)⁻¹ = γ0 := by
    dsimp only [t0]
    field_simp [hR.ne', hγ0.ne']
  refine ⟨(μ0, t0), ⟨hμ0, ht0, ?_⟩, ?_⟩
  · rw [boseJuttner_cancellation_iff hμ0 ht0 hR hF_iso hF_int hFv_int hρ hT, hc_val, hγ_val]
    exact boseParamEqs_boseParam h_lo h_hi
  · rintro ⟨μ', T'⟩ ⟨hμ', hT', hcanc'⟩
    have hc' : 0 < -μ' / T' := div_pos (neg_pos.mpr hμ') hT'
    have hparam' :=
      (boseJuttner_cancellation_iff hμ' hT' hR hF_iso hF_int hFv_int hρ hT).mp hcanc'
    have hc'_eq : -μ' / T' = c0 := (boseParamC_eq hc' hparam'.1).symm
    have hγ'_eq : (R * T')⁻¹ = γ0 := (boseParamGamma_eq hc' hparam').symm
    have hT'_eq : T' = t0 := by
      dsimp only [t0]
      rw [← hγ'_eq]
      field_simp [hR.ne', hT'.ne']
    subst hT'_eq
    have hμ'_eq : μ' = μ0 := by
      dsimp only [μ0]
      rw [← hc'_eq, div_mul_cancel₀ _ ht0.ne', neg_neg]
    exact Prod.ext hμ'_eq rfl

/-- The canonical Bose–Einstein equilibrium `boseEquilibrium ρ T` satisfies covariant
cancellation against every isotropic integrable distribution `F` with `distDensity F = ρ` and
`distTemp F = T` whenever `0 < R`, `0 < ρ`, `0 < T`, and
`ρ / (3 * T) ^ 3 < aperyRatioBound`. -/
theorem satisfiesCovariantCancellation_boseEquilibrium {R ρ T : ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (h_hi : ρ / (3 * T) ^ 3 < aperyRatioBound)
    (hF_iso : IsIsotropicDist F) (hF_int : Integrable F)
    (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hF_ρ : distDensity F = ρ) (hF_T : distTemp F = T) :
    SatisfiesCovariantCancellation R (boseEquilibrium ρ T) F := by
  rw [satisfiesCovariantCancellation_eq_moments_iff hR
    (isIsotropicDist_boseEquilibrium ρ T) hF_iso
    (integrable_boseEquilibrium hρ hT h_hi) hF_int
    (integrable_norm_mul_boseEquilibrium hρ hT h_hi) hFv_int]
  have hb_ρ : distDensity (boseEquilibrium ρ T) = ρ := distDensity_boseEquilibrium hρ hT h_hi
  have hb_T : distTemp (boseEquilibrium ρ T) = T := distTemp_boseEquilibrium hρ hT h_hi
  have hb_ne : distDensity (boseEquilibrium ρ T) ≠ 0 := by rw [hb_ρ]; exact hρ.ne'
  have hF_ne : distDensity F ≠ 0 := by rw [hF_ρ]; exact hρ.ne'
  refine ⟨?_, ?_⟩
  · rw [← distDensity_def, ← distDensity_def, hb_ρ, hF_ρ]
  · rw [← three_mul_distDensity_mul_distTemp hb_ne, ← three_mul_distDensity_mul_distTemp hF_ne,
      hb_ρ, hb_T, hF_ρ, hF_T]

/-- Discrepancy witness for the rescaled Bose–Einstein moment identities at `c = 1` and `γ = 2`:
the zeroth and first moments of `boseProfile 1 2` equal `2⁻³ * boseDensityIntegral 1` and
`2⁻⁴ * boseEnergyIntegral 1`, and strictly differ from `2³ * boseDensityIntegral 1` and
`2⁴ * boseEnergyIntegral 1`. -/
theorem boseProfile_naive_scaling_ne :
    (∫ v, boseProfile 1 2 v) ≠ (2 : ℝ) ^ 3 * boseDensityIntegral 1 ∧
      (∫ v, ‖v‖ * boseProfile 1 2 v) ≠ (2 : ℝ) ^ 4 * boseEnergyIntegral 1 := by
  rw [integral_boseProfile zero_lt_one zero_lt_two,
    integral_norm_mul_boseProfile zero_lt_one zero_lt_two]
  have hd : 0 < boseDensityIntegral 1 := boseDensityIntegral_pos zero_lt_one
  have he : 0 < boseEnergyIntegral 1 := boseEnergyIntegral_pos zero_lt_one
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2104_13405

end

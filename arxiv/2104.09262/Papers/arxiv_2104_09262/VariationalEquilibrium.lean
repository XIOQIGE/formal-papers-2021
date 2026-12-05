module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirásek, Emma La Malfa Ribolla,
   Martin Horák, "Efficient formulation of a geometrically nonlinear beam element",
   arXiv:2104.09262v1, https://arxiv.org/abs/2104.09262. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.EulerLagrange
public import Papers.arxiv_2104_09262.Kinematics

import PaperLib.Analysis.Variational.FourthOrderIBP
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variational Derivation and Closed-Form Integration of Beam Equilibrium Equations

Formalization in Lean under standard Lean axioms of Section 2.2 of Jirásek, La Malfa Ribolla,
and Horák, *"Efficient formulation of a geometrically nonlinear beam element"*
(`arXiv:2104.09262v1`).

## Main declarations

* `Papers.arxiv_2104_09262.centerlineStretchVariation_eq`,
  `Papers.arxiv_2104_09262.rotationVariation_eq_of_isPerpendicularSection`,
  `Papers.arxiv_2104_09262.exists_rotationVariation_hasDerivAt`,
  `Papers.arxiv_2104_09262.beamFirstVariation`,
  `Papers.arxiv_2104_09262.beamIntegratedFirstVariation`,
  `Papers.arxiv_2104_09262.beamFirstVariation_eq_integratedFirstVariation`,
  `Papers.arxiv_2104_09262.eulerLagrange_equilibrium_iff`: exact kinematic first variations,
  twice-iterated integration by parts, and equivalence with strong equilibrium ODEs.
* `Papers.arxiv_2104_09262.exists_leftEndForces_of_strongEquilibrium`,
  `Papers.arxiv_2104_09262.normalForce_shearForce_of_leftEndForces`,
  `Papers.arxiv_2104_09262.bendingMoment_deriv_of_leftEndForces`,
  `Papers.arxiv_2104_09262.bendingMoment_eq_of_leftEndForces`,
  `Papers.arxiv_2104_09262.exists_leftEndMoment_eq_of_deriv`: closed-form first and second
  integrations of the strong equilibrium equations in terms of left-end forces and moment.
* `Papers.arxiv_2104_09262.variationalEquilibrium_nondegenerate_witness`: unconditional
  non-degenerate joint-hypothesis witness for first-variation integration by parts,
  Euler-Lagrange strong equilibrium equivalence, and closed-form left-end force and moment
  integration.

## Source correspondence

Read against `wileyNJD-AMA.tex` (Section 2.2, lines 204–333):

* `\label{eq11}` (lines 204–209): `sectionVirtualWork_eq`, `sectionVirtualWork_linear_eq`,
  `beamFirstVariation`, `beamFirstVariation_eq_double_integral`.
* Unnumbered displays (lines 247–251, 264–266): `hasDerivAt_centerlineStretch_variation`,
  `centerlineStretchVariation_eq`, `rotationVariation_eq_of_isPerpendicularSection`,
  `exists_rotationVariation_hasDerivAt`.
* `\label{eq22}` (lines 254–260): `beamFirstVariation_eq_sub_boundary`.
* `\label{eq22x}` (lines 277–280): `beamIntegratedFirstVariation`,
  `beamFirstVariation_eq_integratedFirstVariation`.
* `\label{eq26}`–`\label{eq27}` (lines 283–288): `eulerLagrange_equilibrium_iff`.
* `\label{eq28}`–`\label{eq29}` (lines 290–294): `exists_leftEndForces_of_strongEquilibrium`.
* `\label{eq30}`–`\label{eq31}` (lines 312–316): `normalForce_shearForce_of_leftEndForces`.
* Unnumbered display (lines 318–320): `bendingMoment_deriv_of_leftEndForces`.
* `\label{eq33}` (lines 322–324): `bendingMoment_eq_of_leftEndForces`,
  `exists_leftEndMoment_eq_of_deriv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09262

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### First variation and strong equilibrium ODEs -/

section FirstVariationAndEquilibrium

/-- Exact first variation of the centerline stretch `λ_s` along displacement variations
`(δu_s, δw_s)` at a point with positive stretch `0 < λ_s`. -/
theorem hasDerivAt_centerlineStretch_variation {u_s w_s δu_s δw_s : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u_s x) (hw : DifferentiableAt ℝ w_s x)
    (hδu : DifferentiableAt ℝ δu_s x) (hδw : DifferentiableAt ℝ δw_s x)
    (hlam : 0 < centerlineStretch u_s w_s x) :
    HasDerivAt
      (fun ε : ℝ ↦ centerlineStretch (fun t ↦ u_s t + ε * δu_s t)
        (fun t ↦ w_s t + ε * δw_s t) x)
      (((1 + deriv u_s x) * deriv δu_s x + deriv w_s x * deriv δw_s x) /
        centerlineStretch u_s w_s x) 0 := by
  have heq : (fun ε : ℝ ↦ centerlineStretch (fun t ↦ u_s t + ε * δu_s t)
      (fun t ↦ w_s t + ε * δw_s t) x) =
      fun ε : ℝ ↦ √((1 + deriv u_s x + ε * deriv δu_s x) ^ 2 +
        (deriv w_s x + ε * deriv δw_s x) ^ 2) := by
    ext ε
    have hdu : HasDerivAt (fun t ↦ u_s t + ε * δu_s t) (deriv u_s x + ε * deriv δu_s x) x :=
      hu.hasDerivAt.add (hδu.hasDerivAt.const_mul ε)
    have hdw : HasDerivAt (fun t ↦ w_s t + ε * δw_s t) (deriv w_s x + ε * deriv δw_s x) x :=
      hw.hasDerivAt.add (hδw.hasDerivAt.const_mul ε)
    simp only [centerlineStretch_def, hdu.deriv, hdw.deriv, add_assoc]
  rw [heq]
  have h1 : HasDerivAt (fun ε : ℝ ↦ (1 + deriv u_s x + ε * deriv δu_s x) ^ 2)
      (2 * (1 + deriv u_s x + 0 * deriv δu_s x) ^ (2 - 1) * deriv δu_s x) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (deriv δu_s x)).const_add
      (1 + deriv u_s x)).congr_deriv (by ring) |>.pow 2
  have h2 : HasDerivAt (fun ε : ℝ ↦ (deriv w_s x + ε * deriv δw_s x) ^ 2)
      (2 * (deriv w_s x + 0 * deriv δw_s x) ^ (2 - 1) * deriv δw_s x) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (deriv δw_s x)).const_add
      (deriv w_s x)).congr_deriv (by ring) |>.pow 2
  have hpos : (1 + deriv u_s x + 0 * deriv δu_s x) ^ 2 +
      (deriv w_s x + 0 * deriv δw_s x) ^ 2 ≠ 0 := by
    have hsq : (1 + deriv u_s x) ^ 2 + deriv w_s x ^ 2 = centerlineStretch u_s w_s x ^ 2 :=
      (centerlineStretch_sq u_s w_s x).symm
    have hne : centerlineStretch u_s w_s x ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
    simpa using hsq ▸ hne
  refine ((h1.add h2).sqrt hpos).congr_deriv ?_
  simp only [Pi.add_apply, zero_mul, add_zero, Nat.add_one_sub_one, pow_one,
    ← centerlineStretch_sq u_s w_s x, Real.sqrt_sq hlam.le]
  have hne : centerlineStretch u_s w_s x ≠ 0 := hlam.ne'
  field_simp

/-- Simplified first variation `δλ_s = cos φ * δu_s' - sin φ * δw_s'` of the centerline stretch
under the perpendicularity constraint. -/
theorem centerlineStretchVariation_eq {u_s w_s φ δu_s δw_s : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u_s x) (hw : DifferentiableAt ℝ w_s x)
    (hδu : DifferentiableAt ℝ δu_s x) (hδw : DifferentiableAt ℝ δw_s x)
    (hlam : 0 < centerlineStretch u_s w_s x) (hperp : IsPerpendicularSection u_s w_s φ x) :
    HasDerivAt
      (fun ε : ℝ ↦ centerlineStretch (fun t ↦ u_s t + ε * δu_s t)
        (fun t ↦ w_s t + ε * δw_s t) x)
      (Real.cos (φ x) * deriv δu_s x - Real.sin (φ x) * deriv δw_s x) 0 := by
  refine (hasDerivAt_centerlineStretch_variation hu hw hδu hδw hlam).congr_deriv ?_
  have hne : centerlineStretch u_s w_s x ≠ 0 := hlam.ne'
  rw [hperp.1, hperp.2]
  field_simp
  ring

/-- Any differentiable family of deformed section slopes and rotations preserving the
perpendicularity constraint near `ε = 0` has rotation variation
`δφ = -(sin φ * δu_s' + cos φ * δw_s') / λ_s`. -/
theorem rotationVariation_eq_of_isPerpendicularSection
    {u_eps' w_eps' φ_eps : ℝ → ℝ} {δu_s' δw_s' δφ lam_s : ℝ}
    (hu' : HasDerivAt u_eps' δu_s' 0) (hw' : HasDerivAt w_eps' δw_s' 0)
    (hφ : HasDerivAt φ_eps δφ 0) (hlam : 0 < lam_s)
    (h0 : 1 + u_eps' 0 = lam_s * Real.cos (φ_eps 0) ∧
      w_eps' 0 = -lam_s * Real.sin (φ_eps 0))
    (hperp : ∀ᶠ ε in 𝓝 0,
      1 + u_eps' ε = √((1 + u_eps' ε) ^ 2 + w_eps' ε ^ 2) * Real.cos (φ_eps ε) ∧
      w_eps' ε = -√((1 + u_eps' ε) ^ 2 + w_eps' ε ^ 2) * Real.sin (φ_eps ε)) :
    δφ = -(Real.sin (φ_eps 0) * δu_s' + Real.cos (φ_eps 0) * δw_s') / lam_s := by
  let lam_eps : ℝ → ℝ := fun ε ↦ √((1 + u_eps' ε) ^ 2 + w_eps' ε ^ 2)
  have hsq0 : (1 + u_eps' 0) ^ 2 + w_eps' 0 ^ 2 = lam_s ^ 2 := by
    rw [h0.1, h0.2]
    linear_combination lam_s ^ 2 * Real.sin_sq_add_cos_sq (φ_eps 0)
  have hlam0 : lam_eps 0 = lam_s := by simp only [lam_eps, hsq0, Real.sqrt_sq hlam.le]
  have hg_pos : (1 + u_eps' 0) ^ 2 + w_eps' 0 ^ 2 ≠ 0 := hsq0 ▸ pow_ne_zero 2 hlam.ne'
  obtain ⟨δlam_s, hlam_deriv⟩ : ∃ δlam_s : ℝ, HasDerivAt lam_eps δlam_s 0 :=
    ⟨_, (((hu'.const_add 1).pow 2).add (hw'.pow 2)).sqrt hg_pos⟩
  have heq1 : (fun ε ↦ 1 + u_eps' ε) =ᶠ[𝓝 0] lam_eps * (fun ε ↦ Real.cos (φ_eps ε)) :=
    hperp.mono fun _ hε ↦ by simpa only [Pi.mul_apply, lam_eps] using hε.1
  have heq2 : w_eps' =ᶠ[𝓝 0] (-lam_eps) * (fun ε ↦ Real.sin (φ_eps ε)) :=
    hperp.mono fun _ hε ↦ by simpa only [Pi.mul_apply, Pi.neg_apply, lam_eps] using hε.2
  have hu_eq : δu_s' = δlam_s * Real.cos (φ_eps 0) - lam_s * Real.sin (φ_eps 0) * δφ := by
    have h := (hu'.const_add 1).unique ((hlam_deriv.mul hφ.cos).congr_of_eventuallyEq heq1)
    rw [hlam0] at h
    linarith
  have hw_eq : δw_s' = -δlam_s * Real.sin (φ_eps 0) - lam_s * Real.cos (φ_eps 0) * δφ := by
    have h := hw'.unique ((hlam_deriv.neg.mul hφ.sin).congr_of_eventuallyEq heq2)
    simp only [Pi.neg_apply] at h
    rw [hlam0] at h
    linarith
  have hcomb : Real.sin (φ_eps 0) * δu_s' + Real.cos (φ_eps 0) * δw_s' = -lam_s * δφ := by
    rw [hu_eq, hw_eq]
    linear_combination -lam_s * δφ * Real.sin_sq_add_cos_sq (φ_eps 0)
  have hne : lam_s ≠ 0 := hlam.ne'
  field_simp
  linarith

/-- Constructive existence of a perpendicularity-preserving perturbed rotation curve `φ_eps`
for arbitrary displacement variations `(δu_s, δw_s)` at a positive-stretch configuration,
realizing `δφ = -(sin φ * δu_s' + cos φ * δw_s') / λ_s`. -/
theorem exists_rotationVariation_hasDerivAt {u_s w_s φ δu_s δw_s : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u_s x) (hw : DifferentiableAt ℝ w_s x)
    (hδu : DifferentiableAt ℝ δu_s x) (hδw : DifferentiableAt ℝ δw_s x)
    (hlam : 0 < centerlineStretch u_s w_s x) (hperp : IsPerpendicularSection u_s w_s φ x) :
    ∃ φ_eps : ℝ → ℝ,
      φ_eps 0 = φ x ∧
      (∀ᶠ ε in 𝓝 0, IsPerpendicularSection (fun t ↦ u_s t + ε * δu_s t)
        (fun t ↦ w_s t + ε * δw_s t) (fun _ ↦ φ_eps ε) x) ∧
      HasDerivAt φ_eps
        (-(Real.sin (φ x) * deriv δu_s x + Real.cos (φ x) * deriv δw_s x) /
          centerlineStretch u_s w_s x) 0 := by
  let a : ℝ → ℝ := fun ε ↦ 1 + deriv u_s x + ε * deriv δu_s x
  let b : ℝ → ℝ := fun ε ↦ deriv w_s x + ε * deriv δw_s x
  let p : ℝ → ℝ := fun ε ↦ a ε * Real.cos (φ x) - b ε * Real.sin (φ x)
  let q : ℝ → ℝ := fun ε ↦ -b ε * Real.cos (φ x) - a ε * Real.sin (φ x)
  let φ_eps : ℝ → ℝ := fun ε ↦ φ x + Real.arctan (q ε / p ε)
  have hp0 : p 0 = centerlineStretch u_s w_s x := by
    simp only [p, a, b, zero_mul, add_zero, hperp.1, hperp.2]
    linear_combination centerlineStretch u_s w_s x * Real.sin_sq_add_cos_sq (φ x)
  have hq0 : q 0 = 0 := by
    simp only [q, a, b, zero_mul, add_zero, hperp.1, hperp.2]
    ring
  have hp_cont : Continuous p := by dsimp only [p, a, b]; fun_prop
  have hp_pos : ∀ᶠ ε in 𝓝 0, 0 < p ε :=
    continuousAt_const.eventually_lt hp_cont.continuousAt (hp0 ▸ hlam)
  refine ⟨φ_eps, by simp [φ_eps, hq0], ?_, ?_⟩
  · filter_upwards [hp_pos] with ε hpε
    have hdu : HasDerivAt (fun t ↦ u_s t + ε * δu_s t) (deriv u_s x + ε * deriv δu_s x) x :=
      hu.hasDerivAt.add (hδu.hasDerivAt.const_mul ε)
    have hdw : HasDerivAt (fun t ↦ w_s t + ε * δw_s t) (b ε) x :=
      hw.hasDerivAt.add (hδw.hasDerivAt.const_mul ε)
    have hpq : p ε ^ 2 + q ε ^ 2 = a ε ^ 2 + b ε ^ 2 := by
      simp only [p, q]
      linear_combination (a ε ^ 2 + b ε ^ 2) * Real.sin_sq_add_cos_sq (φ x)
    have hlam_eq : centerlineStretch (fun t ↦ u_s t + ε * δu_s t)
        (fun t ↦ w_s t + ε * δw_s t) x = √(p ε ^ 2 + q ε ^ 2) := by
      rw [centerlineStretch_def, hdu.deriv, hdw.deriv, ← add_assoc]
      exact congrArg Real.sqrt hpq.symm
    have hp_ne : p ε ≠ 0 := hpε.ne'
    have hsqrt_ne : √(p ε ^ 2 + q ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hsqrt_div : √(1 + (q ε / p ε) ^ 2) = √(p ε ^ 2 + q ε ^ 2) / p ε := by
      have h1 : 1 + (q ε / p ε) ^ 2 = (p ε ^ 2 + q ε ^ 2) / p ε ^ 2 := by field_simp
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hpε.le]
    have hcos_at : Real.cos (Real.arctan (q ε / p ε)) = p ε / √(p ε ^ 2 + q ε ^ 2) := by
      rw [Real.cos_arctan, hsqrt_div]; field_simp
    have hsin_at : Real.sin (Real.arctan (q ε / p ε)) = q ε / √(p ε ^ 2 + q ε ^ 2) := by
      rw [Real.sin_arctan, hsqrt_div]; field_simp
    rw [isPerpendicularSection_iff, hdu.deriv, hdw.deriv, ← add_assoc, hlam_eq]
    change a ε = √(p ε ^ 2 + q ε ^ 2) * Real.cos (φ_eps ε) ∧
      b ε = -√(p ε ^ 2 + q ε ^ 2) * Real.sin (φ_eps ε)
    constructor
    · simp only [φ_eps, Real.cos_add, hcos_at, hsin_at]
      have ha_id : p ε * Real.cos (φ x) - q ε * Real.sin (φ x) = a ε := by
        simp only [p, q]
        linear_combination a ε * Real.sin_sq_add_cos_sq (φ x)
      rw [← ha_id]
      field_simp
    · simp only [φ_eps, Real.sin_add, hcos_at, hsin_at]
      have hb_id : -(p ε * Real.sin (φ x) + q ε * Real.cos (φ x)) = b ε := by
        simp only [p, q]
        linear_combination b ε * Real.sin_sq_add_cos_sq (φ x)
      rw [← hb_id]
      field_simp
  · have ha : HasDerivAt a (deriv δu_s x) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (deriv δu_s x)).const_add
        (1 + deriv u_s x)).congr_deriv (by ring)
    have hb : HasDerivAt b (deriv δw_s x) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (deriv δw_s x)).const_add
        (deriv w_s x)).congr_deriv (by ring)
    have hp : HasDerivAt p (deriv δu_s x * Real.cos (φ x) - deriv δw_s x * Real.sin (φ x)) 0 :=
      (ha.mul_const (Real.cos (φ x))).sub (hb.mul_const (Real.sin (φ x)))
    have hq : HasDerivAt q (-deriv δw_s x * Real.cos (φ x) - deriv δu_s x * Real.sin (φ x)) 0 :=
      (hb.neg.mul_const (Real.cos (φ x))).sub (ha.mul_const (Real.sin (φ x)))
    refine ((hq.div hp (hp0 ▸ hlam.ne')).arctan.const_add (φ x)).congr_deriv ?_
    simp only [Pi.div_apply, hp0, hq0]
    have hne : centerlineStretch u_s w_s x ≠ 0 := hlam.ne'
    field_simp
    ring

/-- Cross-sectional virtual work identity `∫ z, σ(z) * (δλ_s + z * δκ) ∂cs.measure =
N * δλ_s + M * δκ`. -/
theorem sectionVirtualWork_eq (cs : CrossSection) {σ : ℝ → ℝ}
    (hσ1 : Integrable σ cs.measure) (hσ2 : Integrable (fun z : ℝ ↦ z * σ z) cs.measure)
    (δlam_s δκ : ℝ) :
    (∫ z : ℝ, σ z * (δlam_s + z * δκ) ∂cs.measure) =
      normalForce cs σ * δlam_s + bendingMoment cs σ * δκ := by
  rw [normalForce_def, bendingMoment_def]
  have heq : (fun z : ℝ ↦ σ z * (δlam_s + z * δκ)) =
      fun z : ℝ ↦ δlam_s * σ z + δκ * (z * σ z) := by ext z; ring
  rw [heq, integral_add (hσ1.const_mul δlam_s) (hσ2.const_mul δκ),
    integral_const_mul, integral_const_mul]
  ring

/-- Linear elastic cross-sectional virtual work identity
`∫ z, E * (lam_s + z * κ - 1) * (δλ_s + z * δκ) ∂μ = E * A * ε_s * δλ_s + E * I * κ * δκ`. -/
theorem sectionVirtualWork_linear_eq (beam : PlanarBeam) (lam_s κ δlam_s δκ : ℝ) :
    (∫ z : ℝ, piolaKirchhoffStress beam.youngModulus (lam_s + z * κ) * (δlam_s + z * δκ)
        ∂beam.section.measure) =
      (beam.axialStiffness * biotStrain lam_s) * δlam_s +
        (beam.flexuralStiffness * κ) * δκ := by
  have hσ1 : Integrable (fun z : ℝ ↦ piolaKirchhoffStress beam.youngModulus (lam_s + z * κ))
      beam.section.measure := by
    have heq : (fun z : ℝ ↦ piolaKirchhoffStress beam.youngModulus (lam_s + z * κ)) =
        fun z : ℝ ↦ beam.youngModulus * biotStrain lam_s + (beam.youngModulus * κ) * z := by
      ext z; rw [piolaKirchhoffStress_linear]; ring
    rw [heq]
    exact (integrable_const _).add (beam.section.integrable_id.const_mul _)
  have hσ2 : Integrable (fun z : ℝ ↦ z * piolaKirchhoffStress beam.youngModulus (lam_s + z * κ))
      beam.section.measure := by
    have heq : (fun z : ℝ ↦ z * piolaKirchhoffStress beam.youngModulus (lam_s + z * κ)) =
        fun z : ℝ ↦ (beam.youngModulus * biotStrain lam_s) * z +
          (beam.youngModulus * κ) * z ^ 2 := by
      ext z; rw [piolaKirchhoffStress_linear]; ring
    rw [heq]
    exact (beam.section.integrable_id.const_mul _).add (beam.section.integrable_sq.const_mul _)
  rw [sectionVirtualWork_eq beam.section hσ1 hσ2 δlam_s δκ,
    normalForce_eq_mul_strain, bendingMoment_eq_mul_curv]

/-- First variation `δE_int = ∫_0^L (N * (cos φ * δu_s' - sin φ * δw_s') + M * δφ') dx` of
the beam internal strain energy. -/
noncomputable def beamFirstVariation (N M φ δu_s δw_s δφ : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L,
    (N x * (Real.cos (φ x) * deriv δu_s x - Real.sin (φ x) * deriv δw_s x) +
      M x * deriv δφ x)

/-- Defining integral formula for `beamFirstVariation`. -/
theorem beamFirstVariation_def (N M φ δu_s δw_s δφ : ℝ → ℝ) (L : ℝ) :
    beamFirstVariation N M φ δu_s δw_s δφ L =
      ∫ x in (0 : ℝ)..L,
        (N x * (Real.cos (φ x) * deriv δu_s x - Real.sin (φ x) * deriv δw_s x) +
          M x * deriv δφ x) := rfl

/-- First variation vanishes along zero variations `(0, 0, 0)`. -/
@[simp, grind =]
theorem beamFirstVariation_zero_variations (N M φ : ℝ → ℝ) (L : ℝ) :
    beamFirstVariation N M φ 0 0 0 L = 0 := by simp [beamFirstVariation_def]

/-- Double-integral virtual work representation of `beamFirstVariation`: integrating
`σ(x, z) * ((cos φ * δu_s' - sin φ * δw_s') + z * δφ')` over the cross section reduces to
`N * (cos φ * δu_s' - sin φ * δw_s') + M * δφ'`. -/
theorem beamFirstVariation_eq_double_integral (cs : CrossSection) (σ : ℝ → ℝ → ℝ)
    (φ δu_s δw_s δφ : ℝ → ℝ) (L : ℝ)
    (hσ1 : ∀ x ∈ uIcc 0 L, Integrable (σ x) cs.measure)
    (hσ2 : ∀ x ∈ uIcc 0 L, Integrable (fun z : ℝ ↦ z * σ x z) cs.measure) :
    (∫ x in (0 : ℝ)..L, ∫ z : ℝ,
        σ x z * ((Real.cos (φ x) * deriv δu_s x - Real.sin (φ x) * deriv δw_s x) +
          z * deriv δφ x) ∂cs.measure) =
      beamFirstVariation (fun x ↦ normalForce cs (σ x)) (fun x ↦ bendingMoment cs (σ x))
        φ δu_s δw_s δφ L := by
  rw [beamFirstVariation_def]
  exact intervalIntegral.integral_congr fun x hx ↦
    sectionVirtualWork_eq cs (hσ1 x hx) (hσ2 x hx) _ _

/-- Twice-integrated first variation
`-∫_0^L ((N cos φ)' δu_s - (N sin φ)' δw_s + ((M'/λ_s) sin φ)' δu_s +
  ((M'/λ_s) cos φ)' δw_s) dx`. -/
noncomputable def beamIntegratedFirstVariation (N M lam_s φ δu_s δw_s : ℝ → ℝ) (L : ℝ) : ℝ :=
  -∫ x in (0 : ℝ)..L,
    (deriv (fun t ↦ N t * Real.cos (φ t)) x * δu_s x -
      deriv (fun t ↦ N t * Real.sin (φ t)) x * δw_s x +
      deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t)) x * δu_s x +
      deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t)) x * δw_s x)

/-- Defining integral formula for `beamIntegratedFirstVariation`. -/
theorem beamIntegratedFirstVariation_def (N M lam_s φ δu_s δw_s : ℝ → ℝ) (L : ℝ) :
    beamIntegratedFirstVariation N M lam_s φ δu_s δw_s L =
      -∫ x in (0 : ℝ)..L,
        (deriv (fun t ↦ N t * Real.cos (φ t)) x * δu_s x -
          deriv (fun t ↦ N t * Real.sin (φ t)) x * δw_s x +
          deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t)) x * δu_s x +
          deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t)) x * δw_s x) := rfl

/-- First variation along zero displacement variations `(0, 0)` vanishes. -/
@[simp, grind =]
theorem beamIntegratedFirstVariation_zero_variations (N M lam_s φ : ℝ → ℝ) (L : ℝ) :
    beamIntegratedFirstVariation N M lam_s φ 0 0 L = 0 := by
  simp [beamIntegratedFirstVariation_def]

private theorem continuousOn_of_diff {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ f x) : ContinuousOn f (Icc 0 L) :=
  fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt

/-- First integration by parts expressing `beamFirstVariation` with boundary terms at `0` and
`L`. -/
theorem beamFirstVariation_eq_sub_boundary {N M φ δu_s δw_s δφ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hNc : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (fun t ↦ N t * Real.cos (φ t)) x)
    (hNs : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (fun t ↦ N t * Real.sin (φ t)) x)
    (hM : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ M x)
    (hδu : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ δu_s x)
    (hδw : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ δw_s x)
    (hδφ : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ δφ x)
    (hNc' : ContinuousOn (deriv (fun t ↦ N t * Real.cos (φ t))) (Icc 0 L))
    (hNs' : ContinuousOn (deriv (fun t ↦ N t * Real.sin (φ t))) (Icc 0 L))
    (hM' : ContinuousOn (deriv M) (Icc 0 L))
    (hδu' : ContinuousOn (deriv δu_s) (Icc 0 L))
    (hδw' : ContinuousOn (deriv δw_s) (Icc 0 L))
    (hδφ' : ContinuousOn (deriv δφ) (Icc 0 L)) :
    beamFirstVariation N M φ δu_s δw_s δφ L =
      (N L * Real.cos (φ L) * δu_s L - N L * Real.sin (φ L) * δw_s L + M L * δφ L) -
      (N 0 * Real.cos (φ 0) * δu_s 0 - N 0 * Real.sin (φ 0) * δw_s 0 + M 0 * δφ 0) -
      ∫ x in (0 : ℝ)..L,
        (deriv (fun t ↦ N t * Real.cos (φ t)) x * δu_s x -
          deriv (fun t ↦ N t * Real.sin (φ t)) x * δw_s x + deriv M x * δφ x) := by
  have huIcc : uIcc 0 L = Icc 0 L := uIcc_of_le hL.le
  have hibp1 := TauCeti.integral_mul_deriv_eq_sub_integral_deriv_mul
    (huIcc ▸ fun x hx ↦ (hNc x hx).hasDerivAt) (huIcc ▸ fun x hx ↦ (hδu x hx).hasDerivAt)
    (huIcc ▸ hNc') (huIcc ▸ hδu')
  have hibp2 := TauCeti.integral_mul_deriv_eq_sub_integral_deriv_mul
    (huIcc ▸ fun x hx ↦ (hNs x hx).hasDerivAt) (huIcc ▸ fun x hx ↦ (hδw x hx).hasDerivAt)
    (huIcc ▸ hNs') (huIcc ▸ hδw')
  have hibp3 := TauCeti.integral_mul_deriv_eq_sub_integral_deriv_mul
    (huIcc ▸ fun x hx ↦ (hM x hx).hasDerivAt) (huIcc ▸ fun x hx ↦ (hδφ x hx).hasDerivAt)
    (huIcc ▸ hM') (huIcc ▸ hδφ')
  have hl1 : IntervalIntegrable (fun x ↦ N x * Real.cos (φ x) * deriv δu_s x) volume 0 L :=
    ((continuousOn_of_diff hNc).mul hδu').intervalIntegrable_of_Icc hL.le
  have hl2 : IntervalIntegrable (fun x ↦ N x * Real.sin (φ x) * deriv δw_s x) volume 0 L :=
    ((continuousOn_of_diff hNs).mul hδw').intervalIntegrable_of_Icc hL.le
  have hl3 : IntervalIntegrable (fun x ↦ M x * deriv δφ x) volume 0 L :=
    ((continuousOn_of_diff hM).mul hδφ').intervalIntegrable_of_Icc hL.le
  have hr1 : IntervalIntegrable
      (fun x ↦ deriv (fun t ↦ N t * Real.cos (φ t)) x * δu_s x) volume 0 L :=
    (hNc'.mul (continuousOn_of_diff hδu)).intervalIntegrable_of_Icc hL.le
  have hr2 : IntervalIntegrable
      (fun x ↦ deriv (fun t ↦ N t * Real.sin (φ t)) x * δw_s x) volume 0 L :=
    (hNs'.mul (continuousOn_of_diff hδw)).intervalIntegrable_of_Icc hL.le
  have hr3 : IntervalIntegrable (fun x ↦ deriv M x * δφ x) volume 0 L :=
    (hM'.mul (continuousOn_of_diff hδφ)).intervalIntegrable_of_Icc hL.le
  have hlhs_eq : beamFirstVariation N M φ δu_s δw_s δφ L =
      (∫ x in (0 : ℝ)..L, N x * Real.cos (φ x) * deriv δu_s x) -
      (∫ x in (0 : ℝ)..L, N x * Real.sin (φ x) * deriv δw_s x) +
      (∫ x in (0 : ℝ)..L, M x * deriv δφ x) := by
    rw [beamFirstVariation_def, ← intervalIntegral.integral_sub hl1 hl2,
      ← intervalIntegral.integral_add (hl1.sub hl2) hl3]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hrhs_eq : (∫ x in (0 : ℝ)..L,
        (deriv (fun t ↦ N t * Real.cos (φ t)) x * δu_s x -
          deriv (fun t ↦ N t * Real.sin (φ t)) x * δw_s x + deriv M x * δφ x)) =
      (∫ x in (0 : ℝ)..L, deriv (fun t ↦ N t * Real.cos (φ t)) x * δu_s x) -
      (∫ x in (0 : ℝ)..L, deriv (fun t ↦ N t * Real.sin (φ t)) x * δw_s x) +
      (∫ x in (0 : ℝ)..L, deriv M x * δφ x) := by
    rw [← intervalIntegral.integral_sub hr1 hr2, ← intervalIntegral.integral_add (hr1.sub hr2) hr3]
  rw [hlhs_eq, hrhs_eq, hibp1, hibp2, hibp3]
  ring

/-- Twice-iterated integration by parts with vanishing endpoint variations: substituting the
perpendicularity relation `δφ = -(sin φ * δu_s' + cos φ * δw_s') / λ_s` and integrating by parts
a second time yields `beamIntegratedFirstVariation`. -/
theorem beamFirstVariation_eq_integratedFirstVariation {N M lam_s φ δu_s δw_s δφ : ℝ → ℝ}
    {L : ℝ} (hL : 0 < L)
    (hlam : ∀ x ∈ Icc 0 L, lam_s x ≠ 0)
    (hδφ_rel : ∀ x ∈ Icc 0 L,
      δφ x = -(Real.sin (φ x) * deriv δu_s x + Real.cos (φ x) * deriv δw_s x) / lam_s x)
    (hNc : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (fun t ↦ N t * Real.cos (φ t)) x)
    (hNs : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (fun t ↦ N t * Real.sin (φ t)) x)
    (hM : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ M x)
    (hQs : ∀ x ∈ Icc 0 L,
      DifferentiableAt ℝ (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t)) x)
    (hQc : ∀ x ∈ Icc 0 L,
      DifferentiableAt ℝ (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t)) x)
    (hδu : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ δu_s x)
    (hδw : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ δw_s x)
    (hδφ : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ δφ x)
    (hNc' : ContinuousOn (deriv (fun t ↦ N t * Real.cos (φ t))) (Icc 0 L))
    (hNs' : ContinuousOn (deriv (fun t ↦ N t * Real.sin (φ t))) (Icc 0 L))
    (hM' : ContinuousOn (deriv M) (Icc 0 L))
    (hQs' : ContinuousOn (deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t))) (Icc 0 L))
    (hQc' : ContinuousOn (deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t))) (Icc 0 L))
    (hδu' : ContinuousOn (deriv δu_s) (Icc 0 L))
    (hδw' : ContinuousOn (deriv δw_s) (Icc 0 L))
    (hδφ' : ContinuousOn (deriv δφ) (Icc 0 L))
    (hδu0 : δu_s 0 = 0) (hδuL : δu_s L = 0)
    (hδw0 : δw_s 0 = 0) (hδwL : δw_s L = 0)
    (hδφ0 : δφ 0 = 0) (hδφL : δφ L = 0) :
    beamFirstVariation N M φ δu_s δw_s δφ L =
      beamIntegratedFirstVariation N M lam_s φ δu_s δw_s L := by
  have huIcc : uIcc 0 L = Icc 0 L := uIcc_of_le hL.le
  have h1 := beamFirstVariation_eq_sub_boundary hL hNc hNs hM hδu hδw hδφ
    hNc' hNs' hM' hδu' hδw' hδφ'
  rw [hδu0, hδuL, hδw0, hδwL, hδφ0, hδφL] at h1
  simp only [mul_zero, sub_zero] at h1
  have hcQs := continuousOn_of_diff hQs
  have hcQc := continuousOn_of_diff hQc
  have hcδu := continuousOn_of_diff hδu
  have hcδw := continuousOn_of_diff hδw
  have hibp_s := TauCeti.integral_mul_deriv_eq_sub_integral_deriv_mul
    (huIcc ▸ fun x hx ↦ (hQs x hx).hasDerivAt) (huIcc ▸ fun x hx ↦ (hδu x hx).hasDerivAt)
    (huIcc ▸ hQs') (huIcc ▸ hδu')
  have hibp_c := TauCeti.integral_mul_deriv_eq_sub_integral_deriv_mul
    (huIcc ▸ fun x hx ↦ (hQc x hx).hasDerivAt) (huIcc ▸ fun x hx ↦ (hδw x hx).hasDerivAt)
    (huIcc ▸ hQc') (huIcc ▸ hδw')
  rw [hδu0, hδuL, mul_zero, mul_zero, sub_zero, zero_sub] at hibp_s
  rw [hδw0, hδwL, mul_zero, mul_zero, sub_zero, zero_sub] at hibp_c
  have hi_Mδφ : -(∫ x in (0 : ℝ)..L, deriv M x * δφ x) =
      (∫ x in (0 : ℝ)..L, ((deriv M x / lam_s x) * Real.sin (φ x)) * deriv δu_s x) +
      (∫ x in (0 : ℝ)..L, ((deriv M x / lam_s x) * Real.cos (φ x)) * deriv δw_s x) := by
    have hiA : IntervalIntegrable
        (fun x ↦ ((deriv M x / lam_s x) * Real.sin (φ x)) * deriv δu_s x) volume 0 L :=
      (hcQs.mul hδu').intervalIntegrable_of_Icc hL.le
    have hiB : IntervalIntegrable
        (fun x ↦ ((deriv M x / lam_s x) * Real.cos (φ x)) * deriv δw_s x) volume 0 L :=
      (hcQc.mul hδw').intervalIntegrable_of_Icc hL.le
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hiA hiB]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc] at hx
    rw [hδφ_rel x hx]
    have hne : lam_s x ≠ 0 := hlam x hx
    field_simp
  have hi_Nc : IntervalIntegrable
      (fun x ↦ deriv (fun t ↦ N t * Real.cos (φ t)) x * δu_s x) volume 0 L :=
    (hNc'.mul hcδu).intervalIntegrable_of_Icc hL.le
  have hi_Ns : IntervalIntegrable
      (fun x ↦ deriv (fun t ↦ N t * Real.sin (φ t)) x * δw_s x) volume 0 L :=
    (hNs'.mul hcδw).intervalIntegrable_of_Icc hL.le
  have hi_Qs : IntervalIntegrable
      (fun x ↦ deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t)) x * δu_s x) volume 0 L :=
    (hQs'.mul hcδu).intervalIntegrable_of_Icc hL.le
  have hi_Qc : IntervalIntegrable
      (fun x ↦ deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t)) x * δw_s x) volume 0 L :=
    (hQc'.mul hcδw).intervalIntegrable_of_Icc hL.le
  have hi_Mδφ_int : IntervalIntegrable (fun x ↦ deriv M x * δφ x) volume 0 L := by
    refine ((hcQs.mul hδu').add (hcQc.mul hδw')).neg.intervalIntegrable_of_Icc
      hL.le |>.congr fun x hx ↦ ?_
    rw [uIoc_of_le hL.le] at hx
    have hx' := Ioc_subset_Icc_self hx
    rw [hδφ_rel x hx']
    have hne : lam_s x ≠ 0 := hlam x hx'
    simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply]
    field_simp
  have hsplit1 : (∫ x in (0 : ℝ)..L,
        (deriv (fun t ↦ N t * Real.cos (φ t)) x * δu_s x -
          deriv (fun t ↦ N t * Real.sin (φ t)) x * δw_s x + deriv M x * δφ x)) =
      (∫ x in (0 : ℝ)..L, deriv (fun t ↦ N t * Real.cos (φ t)) x * δu_s x) -
      (∫ x in (0 : ℝ)..L, deriv (fun t ↦ N t * Real.sin (φ t)) x * δw_s x) +
      (∫ x in (0 : ℝ)..L, deriv M x * δφ x) := by
    rw [← intervalIntegral.integral_sub hi_Nc hi_Ns,
      ← intervalIntegral.integral_add (hi_Nc.sub hi_Ns) hi_Mδφ_int]
  have hsplit2 : (∫ x in (0 : ℝ)..L,
        (deriv (fun t ↦ N t * Real.cos (φ t)) x * δu_s x -
          deriv (fun t ↦ N t * Real.sin (φ t)) x * δw_s x +
          deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t)) x * δu_s x +
          deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t)) x * δw_s x)) =
      (∫ x in (0 : ℝ)..L, deriv (fun t ↦ N t * Real.cos (φ t)) x * δu_s x) -
      (∫ x in (0 : ℝ)..L, deriv (fun t ↦ N t * Real.sin (φ t)) x * δw_s x) +
      (∫ x in (0 : ℝ)..L, deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t)) x * δu_s x) +
      (∫ x in (0 : ℝ)..L, deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t)) x * δw_s x) := by
    rw [← intervalIntegral.integral_sub hi_Nc hi_Ns,
      ← intervalIntegral.integral_add (hi_Nc.sub hi_Ns) hi_Qs,
      ← intervalIntegral.integral_add ((hi_Nc.sub hi_Ns).add hi_Qs) hi_Qc]
  rw [beamIntegratedFirstVariation_def, h1, hsplit1, hsplit2]
  linarith

/-- Equivalence between vanishing of the integrated first variation for all `C¹` displacement
variations vanishing at `0` and `L` and the strong differential equations of equilibrium
`-(N cos φ)' - ((M'/λ_s) sin φ)' = 0` and `(N sin φ)' - ((M'/λ_s) cos φ)' = 0`. -/
theorem eulerLagrange_equilibrium_iff {N M lam_s φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hNc' : ContinuousOn (deriv (fun t ↦ N t * Real.cos (φ t))) (Icc 0 L))
    (hNs' : ContinuousOn (deriv (fun t ↦ N t * Real.sin (φ t))) (Icc 0 L))
    (hQs' : ContinuousOn (deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t))) (Icc 0 L))
    (hQc' : ContinuousOn (deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t))) (Icc 0 L)) :
    (∀ δu_s δw_s : ℝ → ℝ,
        ContDiffOn ℝ 1 δu_s (Icc 0 L) → ContDiffOn ℝ 1 δw_s (Icc 0 L) →
        δu_s 0 = 0 → δu_s L = 0 → δw_s 0 = 0 → δw_s L = 0 →
        beamIntegratedFirstVariation N M lam_s φ δu_s δw_s L = 0) ↔
      (∀ x ∈ Icc 0 L,
        -deriv (fun t ↦ N t * Real.cos (φ t)) x -
          deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t)) x = 0 ∧
        deriv (fun t ↦ N t * Real.sin (φ t)) x -
          deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t)) x = 0) := by
  let f1 : ℝ → ℝ := fun x ↦
    -deriv (fun t ↦ N t * Real.cos (φ t)) x -
      deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t)) x
  let f2 : ℝ → ℝ := fun x ↦
    deriv (fun t ↦ N t * Real.sin (φ t)) x -
      deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t)) x
  have hf1 : ContinuousOn f1 (Icc 0 L) := hNc'.neg.sub hQs'
  have hf2 : ContinuousOn f2 (Icc 0 L) := hNs'.sub hQc'
  have hsplit : ∀ δu_s δw_s : ℝ → ℝ,
      ContinuousOn δu_s (Icc 0 L) → ContinuousOn δw_s (Icc 0 L) →
      beamIntegratedFirstVariation N M lam_s φ δu_s δw_s L =
        (∫ x in (0 : ℝ)..L, f1 x * δu_s x) + (∫ x in (0 : ℝ)..L, f2 x * δw_s x) := by
    intro δu_s δw_s hδu hδw
    have hi1 : IntervalIntegrable (fun x ↦ f1 x * δu_s x) volume 0 L :=
      (hf1.mul hδu).intervalIntegrable_of_Icc hL.le
    have hi2 : IntervalIntegrable (fun x ↦ f2 x * δw_s x) volume 0 L :=
      (hf2.mul hδw).intervalIntegrable_of_Icc hL.le
    rw [beamIntegratedFirstVariation_def, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [f1, f2]
    ring
  constructor
  · intro hvar
    have h1 : ∀ x ∈ Icc 0 L, f1 x = 0 := by
      refine (TauCeti.fundamental_lemma_calculus_of_variations_iff hL hf1).1
        fun δu_s hδu h0 hL' ↦ ?_
      have hv := hvar δu_s 0 hδu contDiffOn_const h0 hL' rfl rfl
      rw [hsplit δu_s 0 hδu.continuousOn continuousOn_const] at hv
      simp only [Pi.zero_apply, mul_zero, intervalIntegral.integral_zero, add_zero] at hv
      exact (intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _).trans hv
    have h2 : ∀ x ∈ Icc 0 L, f2 x = 0 := by
      refine (TauCeti.fundamental_lemma_calculus_of_variations_iff hL hf2).1
        fun δw_s hδw h0 hL' ↦ ?_
      have hv := hvar 0 δw_s contDiffOn_const hδw rfl rfl h0 hL'
      rw [hsplit 0 δw_s continuousOn_const hδw.continuousOn] at hv
      simp only [Pi.zero_apply, mul_zero, intervalIntegral.integral_zero, zero_add] at hv
      exact (intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _).trans hv
    exact fun x hx ↦ ⟨h1 x hx, h2 x hx⟩
  · intro hode δu_s δw_s _ _ _ _ _ _
    rw [beamIntegratedFirstVariation_def, ← intervalIntegral.integral_neg]
    have hzero : ∀ x ∈ uIcc 0 L,
        -(deriv (fun t ↦ N t * Real.cos (φ t)) x * δu_s x -
          deriv (fun t ↦ N t * Real.sin (φ t)) x * δw_s x +
          deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t)) x * δu_s x +
          deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t)) x * δw_s x) = 0 := by
      intro x hx
      rw [uIcc_of_le hL.le] at hx
      obtain ⟨hx1, hx2⟩ := hode x hx
      linear_combination δu_s x * hx1 + δw_s x * hx2
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

end FirstVariationAndEquilibrium

/-! ### Closed-form first and second integrations of the equilibrium equations -/

section ClosedFormIntegration

/-- First integration of the strong equilibrium equations: there exist constant left-end force
components `(X_ab, Z_ab)` such that `-N cos φ - (M'/λ_s) sin φ = X_ab` and
`N sin φ - (M'/λ_s) cos φ = Z_ab` on `[0, L]`. -/
theorem exists_leftEndForces_of_strongEquilibrium {N M lam_s φ : ℝ → ℝ} {L : ℝ}
    (hNc : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (fun t ↦ N t * Real.cos (φ t)) x)
    (hNs : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (fun t ↦ N t * Real.sin (φ t)) x)
    (hQs : ∀ x ∈ Icc 0 L,
      DifferentiableAt ℝ (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t)) x)
    (hQc : ∀ x ∈ Icc 0 L,
      DifferentiableAt ℝ (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t)) x)
    (hode : ∀ x ∈ Icc 0 L,
      -deriv (fun t ↦ N t * Real.cos (φ t)) x -
        deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t)) x = 0 ∧
      deriv (fun t ↦ N t * Real.sin (φ t)) x -
        deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t)) x = 0) :
    ∃ X_ab Z_ab : ℝ, ∀ x ∈ Icc 0 L,
      -N x * Real.cos (φ x) - (deriv M x / lam_s x) * Real.sin (φ x) = X_ab ∧
      N x * Real.sin (φ x) - (deriv M x / lam_s x) * Real.cos (φ x) = Z_ab := by
  let g1 : ℝ → ℝ := fun t ↦ -N t * Real.cos (φ t) - (deriv M t / lam_s t) * Real.sin (φ t)
  let g2 : ℝ → ℝ := fun t ↦ N t * Real.sin (φ t) - (deriv M t / lam_s t) * Real.cos (φ t)
  refine ⟨g1 0, g2 0, fun x hx ↦ ?_⟩
  have hsub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2
  have hg1_deriv : ∀ t ∈ Icc 0 L, HasDerivAt g1 0 t := by
    intro t ht
    have h : HasDerivAt g1
        (-deriv (fun s ↦ N s * Real.cos (φ s)) t -
          deriv (fun s ↦ (deriv M s / lam_s s) * Real.sin (φ s)) t) t := by
      refine ((hNc t ht).hasDerivAt.neg.sub (hQs t ht).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ ?_)
      simp only [Pi.sub_apply, Pi.neg_apply, g1]
      ring
    exact h.congr_deriv (hode t ht).1
  have hg2_deriv : ∀ t ∈ Icc 0 L, HasDerivAt g2 0 t := by
    intro t ht
    exact ((hNs t ht).hasDerivAt.sub (hQc t ht).hasDerivAt).congr_deriv (hode t ht).2
  have hi1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (continuousOn_of_diff fun t ht ↦ (hg1_deriv t (hsub ht)).differentiableAt)
    (fun t ht ↦ hg1_deriv t (hsub (Ioo_subset_Icc_self ht))) intervalIntegrable_const
  have hi2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (continuousOn_of_diff fun t ht ↦ (hg2_deriv t (hsub ht)).differentiableAt)
    (fun t ht ↦ hg2_deriv t (hsub (Ioo_subset_Icc_self ht))) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hi1 hi2
  exact ⟨sub_eq_zero.1 hi1.symm, sub_eq_zero.1 hi2.symm⟩

/-- Algebraic inversion of the first-integrated equilibrium equations:
`N = -X_ab cos φ + Z_ab sin φ` and `M' / λ_s = -X_ab sin φ - Z_ab cos φ`. -/
theorem normalForce_shearForce_of_leftEndForces {N M lam_s φ : ℝ → ℝ} {X_ab Z_ab x : ℝ}
    (hX : -N x * Real.cos (φ x) - (deriv M x / lam_s x) * Real.sin (φ x) = X_ab)
    (hZ : N x * Real.sin (φ x) - (deriv M x / lam_s x) * Real.cos (φ x) = Z_ab) :
    N x = -X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x) ∧
      deriv M x / lam_s x = -X_ab * Real.sin (φ x) - Z_ab * Real.cos (φ x) := by
  have hsc := Real.sin_sq_add_cos_sq (φ x)
  constructor
  · calc
      N x = N x * (Real.sin (φ x) ^ 2 + Real.cos (φ x) ^ 2) := by rw [hsc, mul_one]
      _ = -(-N x * Real.cos (φ x) - (deriv M x / lam_s x) * Real.sin (φ x)) * Real.cos (φ x) +
            (N x * Real.sin (φ x) - (deriv M x / lam_s x) * Real.cos (φ x)) *
              Real.sin (φ x) := by ring
      _ = -X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x) := by rw [hX, hZ]
  · calc
      deriv M x / lam_s x
        = (deriv M x / lam_s x) * (Real.sin (φ x) ^ 2 + Real.cos (φ x) ^ 2) := by
          rw [hsc, mul_one]
      _ = -(-N x * Real.cos (φ x) - (deriv M x / lam_s x) * Real.sin (φ x)) * Real.sin (φ x) -
            (N x * Real.sin (φ x) - (deriv M x / lam_s x) * Real.cos (φ x)) *
              Real.cos (φ x) := by ring
      _ = -X_ab * Real.sin (φ x) - Z_ab * Real.cos (φ x) := by rw [hX, hZ]

/-- Recasting the shear-force equation using the perpendicularity constraint to obtain
`M' = X_ab * w_s' - Z_ab * (1 + u_s')` when `centerlineStretch u_s w_s x ≠ 0`. -/
theorem bendingMoment_deriv_of_leftEndForces {M u_s w_s φ : ℝ → ℝ} {X_ab Z_ab x : ℝ}
    (hQ : deriv M x / centerlineStretch u_s w_s x =
      -X_ab * Real.sin (φ x) - Z_ab * Real.cos (φ x))
    (hlam : centerlineStretch u_s w_s x ≠ 0)
    (hperp : IsPerpendicularSection u_s w_s φ x) :
    deriv M x = X_ab * deriv w_s x - Z_ab * (1 + deriv u_s x) := by
  have hM' : deriv M x =
      centerlineStretch u_s w_s x * (-X_ab * Real.sin (φ x) - Z_ab * Real.cos (φ x)) := by
    rw [(div_eq_iff hlam).1 hQ, mul_comm]
  rw [hM', hperp.1, hperp.2]
  ring

/-- Closed-form second integration of the bending moment equation:
`M(x) = -M_ab + X_ab * (w_s x - w_s 0) - Z_ab * (x + u_s x - u_s 0)`. -/
theorem bendingMoment_eq_of_leftEndForces {M u_s w_s : ℝ → ℝ} {L M_ab X_ab Z_ab x : ℝ}
    (hx : x ∈ Icc 0 L)
    (hM : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ M t)
    (hu : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ u_s t)
    (hw : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ w_s t)
    (hM' : ∀ t ∈ Icc 0 L, deriv M t = X_ab * deriv w_s t - Z_ab * (1 + deriv u_s t))
    (hM0 : M 0 = -M_ab) :
    M x = -M_ab + X_ab * (w_s x - w_s 0) - Z_ab * (x + u_s x - u_s 0) := by
  let g : ℝ → ℝ := fun t ↦
    M t - (-M_ab + X_ab * (w_s t - w_s 0) - Z_ab * (t + u_s t - u_s 0))
  have hsub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2
  have hg_deriv : ∀ t ∈ Icc 0 L, HasDerivAt g 0 t := by
    intro t ht
    have hw_sub := ((hw t ht).hasDerivAt.sub_const (w_s 0)).const_mul X_ab
    have hu_sub := (((hasDerivAt_id t).add (hu t ht).hasDerivAt).sub_const (u_s 0)).const_mul Z_ab
    have hg_t : HasDerivAt g (deriv M t - (X_ab * deriv w_s t - Z_ab * (1 + deriv u_s t))) t := by
      change HasDerivAt
        (fun s ↦ M s - (-M_ab + X_ab * (w_s s - w_s 0) - Z_ab * (s + u_s s - u_s 0))) _ t
      exact (hM t ht).hasDerivAt.sub ((hw_sub.const_add (-M_ab)).sub hu_sub)
    exact hg_t.congr_deriv (by rw [hM' t ht]; ring)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (continuousOn_of_diff fun t ht ↦ (hg_deriv t (hsub ht)).differentiableAt)
    (fun t ht ↦ hg_deriv t (hsub (Ioo_subset_Icc_self ht))) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hi
  have hg0 : g 0 = 0 := by simp only [g, hM0, sub_self, mul_zero, zero_add]; ring
  have hgx : g x = 0 := by linarith
  simp only [g] at hgx
  linarith

/-- Existence of the left-end moment integration constant `M_ab = -M(0)` satisfying the
integrated bending-moment formula on `[0, L]`. -/
theorem exists_leftEndMoment_eq_of_deriv {M u_s w_s : ℝ → ℝ} {L X_ab Z_ab : ℝ}
    (hM : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ M t)
    (hu : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ u_s t)
    (hw : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ w_s t)
    (hM' : ∀ t ∈ Icc 0 L, deriv M t = X_ab * deriv w_s t - Z_ab * (1 + deriv u_s t)) :
    ∃ M_ab : ℝ, ∀ x ∈ Icc 0 L,
      M x = -M_ab + X_ab * (w_s x - w_s 0) - Z_ab * (x + u_s x - u_s 0) :=
  ⟨-M 0, fun _ hx ↦ bendingMoment_eq_of_leftEndForces hx hM hu hw hM' (neg_neg (M 0)).symm⟩

end ClosedFormIntegration

/-! ### Non-degenerate concrete witness -/

section NondegenerateWitness

/-- Unconditional non-degenerate joint-hypothesis witness for the variational equilibrium and
closed-form integration theorems on a unit-length circular-arc beam with nonzero end forces and
moment (`L = 1`, `u_s(x) = sin x - x`, `w_s(x) = 1 - cos x`, `φ(x) = -x`, `λ_s = 1`,
left-end forces `X_ab = 1 ≠ 0`, `Z_ab = 2 ≠ 0`, left-end moment `M_ab = 3 ≠ 0`,
`N(x) = -cos(φ x) + 2 sin(φ x)`, `M(x) = -3 + (1 - cos x) - 2 sin x`) with nonzero smooth
displacement variations `δu_s(x) = δw_s(x) = x ^ 2 * (1 - x) ^ 2` vanishing with zero slope at `0`
and `1`, and induced rotation variation `δφ` satisfying the perpendicularity variation relation and
vanishing at `0` and `1`. -/
theorem variationalEquilibrium_nondegenerate_witness :
    ∃ (L : ℝ) (N M lam_s u_s w_s φ δu_s δw_s δφ : ℝ → ℝ) (X_ab Z_ab M_ab : ℝ),
      0 < L ∧
      (∀ x ∈ Icc 0 L,
        centerlineStretch u_s w_s x = lam_s x ∧
        lam_s x ≠ 0 ∧
        IsPerpendicularSection u_s w_s φ x) ∧
      φ L ≠ 0 ∧
      δu_s (1 / 2) ≠ 0 ∧
      δw_s (1 / 2) ≠ 0 ∧
      δu_s 0 = 0 ∧ δu_s L = 0 ∧
      δw_s 0 = 0 ∧ δw_s L = 0 ∧
      δφ 0 = 0 ∧ δφ L = 0 ∧
      (∀ x ∈ Icc 0 L,
        δφ x = -(Real.sin (φ x) * deriv δu_s x + Real.cos (φ x) * deriv δw_s x) / lam_s x) ∧
      beamFirstVariation N M φ δu_s δw_s δφ L =
        beamIntegratedFirstVariation N M lam_s φ δu_s δw_s L ∧
      ((∀ δu δw : ℝ → ℝ,
          ContDiffOn ℝ 1 δu (Icc 0 L) → ContDiffOn ℝ 1 δw (Icc 0 L) →
          δu 0 = 0 → δu L = 0 → δw 0 = 0 → δw L = 0 →
          beamIntegratedFirstVariation N M lam_s φ δu δw L = 0) ↔
        (∀ x ∈ Icc 0 L,
          -deriv (fun t ↦ N t * Real.cos (φ t)) x -
            deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t)) x = 0 ∧
          deriv (fun t ↦ N t * Real.sin (φ t)) x -
            deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t)) x = 0)) ∧
      (∀ x ∈ Icc 0 L,
        -N x * Real.cos (φ x) - (deriv M x / lam_s x) * Real.sin (φ x) = X_ab ∧
        N x * Real.sin (φ x) - (deriv M x / lam_s x) * Real.cos (φ x) = Z_ab) ∧
      (∀ x ∈ Icc 0 L,
        N x = -X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x) ∧
        deriv M x / lam_s x = -X_ab * Real.sin (φ x) - Z_ab * Real.cos (φ x)) ∧
      X_ab ≠ 0 ∧ Z_ab ≠ 0 ∧ M_ab ≠ 0 ∧ N 0 ≠ 0 ∧ deriv M 0 ≠ 0 ∧
      (∀ x ∈ Icc 0 L,
        M x = -M_ab + X_ab * (w_s x - w_s 0) - Z_ab * (x + u_s x - u_s 0)) := by
  let L : ℝ := 1
  let lam_s : ℝ → ℝ := fun _ ↦ 1
  let u_s : ℝ → ℝ := fun x ↦ Real.sin x - x
  let w_s : ℝ → ℝ := fun x ↦ 1 - Real.cos x
  let φ : ℝ → ℝ := fun x ↦ -x
  let N : ℝ → ℝ := fun x ↦ -1 * Real.cos (φ x) + 2 * Real.sin (φ x)
  let M : ℝ → ℝ := fun x ↦ -3 + (1 - Real.cos x) - 2 * Real.sin x
  let δu_s : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x) ^ 2
  let δw_s : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x) ^ 2
  let δφ : ℝ → ℝ := fun x ↦
    -(Real.sin (φ x) * (2 * x * (1 - x) ^ 2 - 2 * x ^ 2 * (1 - x)) +
      Real.cos (φ x) * (2 * x * (1 - x) ^ 2 - 2 * x ^ 2 * (1 - x)))
  have hu_d : ∀ x : ℝ, HasDerivAt u_s (Real.cos x - 1) x :=
    fun x ↦ (Real.hasDerivAt_sin x).sub (hasDerivAt_id x)
  have hw_d : ∀ x : ℝ, HasDerivAt w_s (Real.sin x) x := fun x ↦
    ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  have hφ_d : ∀ x : ℝ, HasDerivAt φ (-1) x := fun x ↦ (hasDerivAt_id x).neg
  have hsinφ : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.sin (φ t)) (-Real.cos (φ x)) x := fun x ↦
    ((Real.hasDerivAt_sin (φ x)).comp x (hφ_d x)).congr_deriv (by ring)
  have hcosφ : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.cos (φ t)) (Real.sin (φ x)) x := fun x ↦
    ((Real.hasDerivAt_cos (φ x)).comp x (hφ_d x)).congr_deriv (by ring)
  have hN_d : ∀ x : ℝ, HasDerivAt N (-1 * Real.sin (φ x) + 2 * (-Real.cos (φ x))) x := fun x ↦
    ((hcosφ x).const_mul (-1 : ℝ)).add ((hsinφ x).const_mul (2 : ℝ))
  have hM_d : ∀ x : ℝ, HasDerivAt M (Real.sin x - 2 * Real.cos x) x := by
    intro x
    have h1 := ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).const_add (-3 : ℝ)
    have h2 := (Real.hasDerivAt_sin x).const_mul (2 : ℝ)
    exact (h1.sub h2).congr_deriv (by ring)
  have hM_deriv_eq : deriv M = fun t : ℝ ↦ Real.sin t - 2 * Real.cos t :=
    funext fun t ↦ (hM_d t).deriv
  have hQ_d : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ deriv M t / lam_s t) (Real.cos x + 2 * Real.sin x) x := by
    intro x
    have hfn : (fun t : ℝ ↦ deriv M t / lam_s t) = fun t : ℝ ↦ Real.sin t - 2 * Real.cos t := by
      ext t; simp [hM_deriv_eq, lam_s]
    rw [hfn]
    have hd := (Real.hasDerivAt_sin x).sub ((Real.hasDerivAt_cos x).const_mul (2 : ℝ))
    exact hd.congr_deriv (by ring)
  have hNc_d : ∀ x : ℝ, HasDerivAt (fun t ↦ N t * Real.cos (φ t))
      ((-1 * Real.sin (φ x) + 2 * (-Real.cos (φ x))) * Real.cos (φ x) +
        N x * Real.sin (φ x)) x := fun x ↦ (hN_d x).mul (hcosφ x)
  have hNs_d : ∀ x : ℝ, HasDerivAt (fun t ↦ N t * Real.sin (φ t))
      ((-1 * Real.sin (φ x) + 2 * (-Real.cos (φ x))) * Real.sin (φ x) +
        N x * (-Real.cos (φ x))) x := fun x ↦ (hN_d x).mul (hsinφ x)
  have hQs_d : ∀ x : ℝ, HasDerivAt (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t))
      ((Real.cos x + 2 * Real.sin x) * Real.sin (φ x) +
        (deriv M x / lam_s x) * (-Real.cos (φ x))) x := fun x ↦ (hQ_d x).mul (hsinφ x)
  have hQc_d : ∀ x : ℝ, HasDerivAt (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t))
      ((Real.cos x + 2 * Real.sin x) * Real.cos (φ x) +
        (deriv M x / lam_s x) * Real.sin (φ x)) x := fun x ↦ (hQ_d x).mul (hcosφ x)
  have hpoly_d : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ t ^ 2 * (1 - t) ^ 2)
        (2 * x * (1 - x) ^ 2 - 2 * x ^ 2 * (1 - x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
      (hasDerivAt_pow 2 x).congr_deriv (by ring)
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - x)) x :=
      (hsub.pow 2).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hδu_d : ∀ x : ℝ,
      HasDerivAt δu_s (2 * x * (1 - x) ^ 2 - 2 * x ^ 2 * (1 - x)) x := hpoly_d
  have hδw_d : ∀ x : ℝ,
      HasDerivAt δw_s (2 * x * (1 - x) ^ 2 - 2 * x ^ 2 * (1 - x)) x := hpoly_d
  have hδφ_d : ∀ x : ℝ,
      HasDerivAt δφ
        (-(-Real.cos (φ x) * (2 * x * (1 - x) ^ 2 - 2 * x ^ 2 * (1 - x)) +
            Real.sin (φ x) * (2 - 12 * x + 12 * x ^ 2) +
          (Real.sin (φ x) * (2 * x * (1 - x) ^ 2 - 2 * x ^ 2 * (1 - x)) +
            Real.cos (φ x) * (2 - 12 * x + 12 * x ^ 2)))) x := by
    intro x
    have hp1 : HasDerivAt (fun t : ℝ ↦ 2 * t * (1 - t) ^ 2 - 2 * t ^ 2 * (1 - t))
        (2 - 12 * x + 12 * x ^ 2) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x :=
        ((hasDerivAt_id x).const_mul 2).congr_deriv (by ring)
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hb : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - x)) x :=
        (hsub.pow 2).congr_deriv (by ring)
      have hc : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x :=
        ((hasDerivAt_pow 2 x).const_mul 2).congr_deriv (by ring)
      exact ((ha.mul hb).sub (hc.mul hsub)).congr_deriv (by ring)
    exact (((hsinφ x).mul hp1).add ((hcosφ x).mul hp1)).neg
  have hkin : ∀ x ∈ Icc 0 L,
      centerlineStretch u_s w_s x = lam_s x ∧ lam_s x ≠ 0 ∧ IsPerpendicularSection u_s w_s φ x := by
    intro x _
    have hlam_x : centerlineStretch u_s w_s x = 1 := by
      rw [centerlineStretch_def, (hu_d x).deriv, (hw_d x).deriv]
      have hsq : (1 + (Real.cos x - 1)) ^ 2 + Real.sin x ^ 2 = 1 := by
        have hsc := Real.sin_sq_add_cos_sq x
        linarith
      rw [hsq, Real.sqrt_one]
    refine ⟨hlam_x, one_ne_zero, ?_⟩
    rw [isPerpendicularSection_iff, hlam_x, (hu_d x).deriv, (hw_d x).deriv]
    simp only [φ, Real.cos_neg, Real.sin_neg]
    constructor <;> ring
  have hδφ_rel : ∀ x ∈ Icc 0 L,
      δφ x = -(Real.sin (φ x) * deriv δu_s x + Real.cos (φ x) * deriv δw_s x) / lam_s x := by
    intro x _
    have h1 : deriv δu_s x = 2 * x * (1 - x) ^ 2 - 2 * x ^ 2 * (1 - x) := (hδu_d x).deriv
    rw [h1]
    dsimp only [δφ, lam_s]
    rw [div_one]
  have hNc_cont : ContinuousOn (deriv (fun t ↦ N t * Real.cos (φ t))) (Icc 0 L) := by
    have heq : deriv (fun t ↦ N t * Real.cos (φ t)) = fun x : ℝ ↦
        (-1 * Real.sin (φ x) + 2 * (-Real.cos (φ x))) * Real.cos (φ x) +
          N x * Real.sin (φ x) := funext fun t ↦ (hNc_d t).deriv
    rw [heq]
    exact Continuous.continuousOn (by dsimp only [N, φ]; fun_prop)
  have hNs_cont : ContinuousOn (deriv (fun t ↦ N t * Real.sin (φ t))) (Icc 0 L) := by
    have heq : deriv (fun t ↦ N t * Real.sin (φ t)) = fun x : ℝ ↦
        (-1 * Real.sin (φ x) + 2 * (-Real.cos (φ x))) * Real.sin (φ x) +
          N x * (-Real.cos (φ x)) := funext fun t ↦ (hNs_d t).deriv
    rw [heq]
    exact Continuous.continuousOn (by dsimp only [N, φ]; fun_prop)
  have hM'_cont : ContinuousOn (deriv M) (Icc 0 L) := by
    rw [hM_deriv_eq]
    exact Continuous.continuousOn (by fun_prop)
  have hQs_cont :
      ContinuousOn (deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t))) (Icc 0 L) := by
    have heq : deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t)) = fun x : ℝ ↦
        (Real.cos x + 2 * Real.sin x) * Real.sin (φ x) +
          (deriv M x / lam_s x) * (-Real.cos (φ x)) := funext fun t ↦ (hQs_d t).deriv
    rw [heq, hM_deriv_eq]
    exact Continuous.continuousOn (by dsimp only [lam_s, φ]; fun_prop)
  have hQc_cont :
      ContinuousOn (deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t))) (Icc 0 L) := by
    have heq : deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t)) = fun x : ℝ ↦
        (Real.cos x + 2 * Real.sin x) * Real.cos (φ x) +
          (deriv M x / lam_s x) * Real.sin (φ x) := funext fun t ↦ (hQc_d t).deriv
    rw [heq, hM_deriv_eq]
    exact Continuous.continuousOn (by dsimp only [lam_s, φ]; fun_prop)
  have hibp : beamFirstVariation N M φ δu_s δw_s δφ L =
      beamIntegratedFirstVariation N M lam_s φ δu_s δw_s L := by
    refine beamFirstVariation_eq_integratedFirstVariation zero_lt_one
      (fun x hx ↦ (hkin x hx).2.1) hδφ_rel
      (fun x _ ↦ (hNc_d x).differentiableAt)
      (fun x _ ↦ (hNs_d x).differentiableAt)
      (fun x _ ↦ (hM_d x).differentiableAt)
      (fun x _ ↦ (hQs_d x).differentiableAt)
      (fun x _ ↦ (hQc_d x).differentiableAt)
      (fun x _ ↦ (hδu_d x).differentiableAt)
      (fun x _ ↦ (hδw_d x).differentiableAt)
      (fun x _ ↦ (hδφ_d x).differentiableAt)
      hNc_cont hNs_cont hM'_cont hQs_cont hQc_cont
      (Continuous.continuousOn (by
        have heq : deriv δu_s = fun x : ℝ ↦ 2 * x * (1 - x) ^ 2 - 2 * x ^ 2 * (1 - x) :=
          funext fun t ↦ (hδu_d t).deriv
        rw [heq]; fun_prop))
      (Continuous.continuousOn (by
        have heq : deriv δw_s = fun x : ℝ ↦ 2 * x * (1 - x) ^ 2 - 2 * x ^ 2 * (1 - x) :=
          funext fun t ↦ (hδw_d t).deriv
        rw [heq]; fun_prop))
      (Continuous.continuousOn (by
        have heq : deriv δφ = fun x : ℝ ↦
            -(-Real.cos (φ x) * (2 * x * (1 - x) ^ 2 - 2 * x ^ 2 * (1 - x)) +
                Real.sin (φ x) * (2 - 12 * x + 12 * x ^ 2) +
              (Real.sin (φ x) * (2 * x * (1 - x) ^ 2 - 2 * x ^ 2 * (1 - x)) +
                Real.cos (φ x) * (2 - 12 * x + 12 * x ^ 2))) :=
          funext fun t ↦ (hδφ_d t).deriv
        rw [heq]
        dsimp only [φ]
        fun_prop))
      (by simp [δu_s]) (by simp [δu_s, L])
      (by simp [δw_s]) (by simp [δw_s, L])
      (by simp [δφ]) (by simp [δφ, L])
  have hel : (∀ δu δw : ℝ → ℝ,
        ContDiffOn ℝ 1 δu (Icc 0 L) → ContDiffOn ℝ 1 δw (Icc 0 L) →
        δu 0 = 0 → δu L = 0 → δw 0 = 0 → δw L = 0 →
        beamIntegratedFirstVariation N M lam_s φ δu δw L = 0) ↔
      (∀ x ∈ Icc 0 L,
        -deriv (fun t ↦ N t * Real.cos (φ t)) x -
          deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t)) x = 0 ∧
        deriv (fun t ↦ N t * Real.sin (φ t)) x -
          deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t)) x = 0) :=
    eulerLagrange_equilibrium_iff zero_lt_one hNc_cont hNs_cont hQs_cont hQc_cont
  have hode : ∀ x ∈ Icc 0 L,
      -deriv (fun t ↦ N t * Real.cos (φ t)) x -
        deriv (fun t ↦ (deriv M t / lam_s t) * Real.sin (φ t)) x = 0 ∧
      deriv (fun t ↦ N t * Real.sin (φ t)) x -
        deriv (fun t ↦ (deriv M t / lam_s t) * Real.cos (φ t)) x = 0 := by
    intro x _
    rw [(hNc_d x).deriv, (hNs_d x).deriv, (hQs_d x).deriv, (hQc_d x).deriv, hM_deriv_eq]
    simp only [N, lam_s, φ, div_one, Real.cos_neg, Real.sin_neg]
    constructor <;> ring
  obtain ⟨X_ab, Z_ab, hXZ⟩ := exists_leftEndForces_of_strongEquilibrium
    (fun x _ ↦ (hNc_d x).differentiableAt)
    (fun x _ ↦ (hNs_d x).differentiableAt)
    (fun x _ ↦ (hQs_d x).differentiableAt)
    (fun x _ ↦ (hQc_d x).differentiableAt)
    hode
  have hNQ : ∀ x ∈ Icc 0 L,
      N x = -X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x) ∧
      deriv M x / lam_s x = -X_ab * Real.sin (φ x) - Z_ab * Real.cos (φ x) :=
    fun x hx ↦ normalForce_shearForce_of_leftEndForces (hXZ x hx).1 (hXZ x hx).2
  have hXZ_val : X_ab = 1 ∧ Z_ab = 2 := by
    have h0 := hXZ 0 ⟨le_rfl, zero_le_one⟩
    have hM0 : deriv M 0 = -2 := by rw [hM_deriv_eq]; simp
    simp only [N, φ, lam_s, neg_zero, Real.cos_zero, Real.sin_zero, hM0, div_one] at h0
    constructor <;> linarith [h0.1, h0.2]
  have hM'_eq : ∀ t ∈ Icc 0 L, deriv M t = X_ab * deriv w_s t - Z_ab * (1 + deriv u_s t) := by
    intro t ht
    have hkin_t := hkin t ht
    have hQ_t : deriv M t / centerlineStretch u_s w_s t =
        -X_ab * Real.sin (φ t) - Z_ab * Real.cos (φ t) := by
      rw [hkin_t.1]
      exact (hNQ t ht).2
    have hlam_t : centerlineStretch u_s w_s t ≠ 0 := by
      rw [hkin_t.1]
      exact hkin_t.2.1
    exact bendingMoment_deriv_of_leftEndForces hQ_t hlam_t hkin_t.2.2
  have hM0_val : M 0 = -(3 : ℝ) := by simp [M]
  have hM_eq : ∀ x ∈ Icc 0 L,
      M x = -(3 : ℝ) + X_ab * (w_s x - w_s 0) - Z_ab * (x + u_s x - u_s 0) :=
    fun _ hx ↦ bendingMoment_eq_of_leftEndForces hx
      (fun t _ ↦ (hM_d t).differentiableAt)
      (fun t _ ↦ (hu_d t).differentiableAt)
      (fun t _ ↦ (hw_d t).differentiableAt)
      hM'_eq hM0_val
  have hN0_ne : N 0 ≠ 0 := by simp [N, φ]
  have hM'0_ne : deriv M 0 ≠ 0 := by rw [hM_deriv_eq]; simp
  refine ⟨L, N, M, lam_s, u_s, w_s, φ, δu_s, δw_s, δφ, X_ab, Z_ab, 3,
    zero_lt_one, hkin, ?_, ?_, ?_,
    by simp [δu_s], by simp [δu_s, L],
    by simp [δw_s], by simp [δw_s, L],
    by simp [δφ], by simp [δφ, L],
    hδφ_rel, hibp, hel, hXZ, hNQ,
    by rw [hXZ_val.1]; norm_num, by rw [hXZ_val.2]; norm_num, by norm_num,
    hN0_ne, hM'0_ne, hM_eq⟩
  · simp [φ, L]
  · simp only [δu_s]; norm_num
  · simp only [δw_s]; norm_num

end NondegenerateWitness

end Papers.arxiv_2104_09262

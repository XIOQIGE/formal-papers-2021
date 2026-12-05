module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumendu Roy, Santu Dey, Arindam
   Bhattacharyya, "Conformal Yamabe soliton and $*$-Yamabe soliton with torse forming potential
   vector field", arXiv:2105.13885v1, https://arxiv.org/abs/2105.13885. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.Riemannian.SemiSymmetricConnection
public import PaperLib.Geometry.RobertsonWalker.Concircular
public import Papers.arxiv_2105_13885.Example3D

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Concrete Non-Vacuity Witnesses and Compatibility Bridges (`arXiv:2105.13885v1`)

This module constructs non-degenerate intended-domain witnesses for all custom structures and main
theorems of `arXiv:2105.13885v1`, together with compatibility bridges to existing `PaperLib`
differential-geometry structures:

- **Conformal gradient Yamabe soliton witness** (`example3D_conformalGradient_witness`): verifies
  `IsConformalGradientYamabeSoliton` on `(example3DOpen, example3DMetric)` for `f(p) = -z(p)⁻¹`.
- **Semi-symmetric and projective semi-symmetric witnesses** (`example3D_torseForming_e3`,
  `example3D_semiSymmetric_soliton_witness`, `example3D_projSemiSymmetric_soliton_witness`):
  non-concircular torse-forming field `τ = e₃` (`φ = -2/z ≠ 0`, `α ≠ 0`) solving
  `IsConformalYamabeSoliton` for `semiSymmetricMetricConn` (`ρ = (2/z) e₃ ≠ 0`, Theorem 3.3) and
  `projSemiSymmetricConn` (`ρ = (8/z) e₃ ≠ 0`, Theorem 3.5).
- **`$*$-Yamabe` and `$*$-gradient` Yamabe soliton witness** (`example3DPos_starYamabe_witness`):
  curved open submanifold `{p ∈ ℝ³ | z > 0}` with non-zero `(1, 1)`-tensor `φTensor`, non-zero
  `$*$-scalar` curvature `r* = -2/z³`, and gradient potential `f = -z⁻¹` satisfying Theorem 4.1
  and Corollary 4.2(i).
- **Proper torqued and indefinite Lorentzian witnesses** (`example3DOpen_proper_torqued_witness`,
  `minkowski3_concurrent_soliton_witness`): proper torqued field (`φ > 0, α ≠ 0`) and an
  indefinite-signature conformal Yamabe soliton on Minkowski 3-space (`minkowskiMetric3`).
- **Compatibility bridges**: `semiSymmetricMetricConn_ofRiemannianBundle` and
  `isConcircularVectorField_iff_isConcircular`.

## Main declarations

- `Papers.«arxiv-2105.13885».example3D_conformalGradient_witness`,
  `Papers.«arxiv-2105.13885».example3D_torseForming_e3`,
  `Papers.«arxiv-2105.13885».example3D_semiSymmetric_soliton_witness`,
  `Papers.«arxiv-2105.13885».example3D_projSemiSymmetric_soliton_witness`,
  `Papers.«arxiv-2105.13885».example3DPos_starYamabe_witness`,
  `Papers.«arxiv-2105.13885».example3DOpen_proper_torqued_witness`,
  `Papers.«arxiv-2105.13885».minkowski3_concurrent_soliton_witness`,
  `Papers.«arxiv-2105.13885».semiSymmetricMetricConn_ofRiemannianBundle`,
  `Papers.«arxiv-2105.13885».isConcircularVectorField_iff_isConcircular`.

## Source correspondence

- `main.tex` (`arXiv:2105.13885v1`), Definitions 1.1–1.2 and
  Theorems 3.1, 3.3, 3.5, 4.1.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti

noncomputable section

namespace Papers.arxiv_2105_13885

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

/-! ### 1. Conformal Gradient, Semi-Symmetric, and Projective Soliton Witnesses -/

private lemma mvfderiv_zCoord_apply (p : example3DOpen) (v : TangentSpace I3 p) :
    mvfderiv I3 zCoord p v = (tangentSpaceCastModel I3 p v) 2 := by
  let L : R3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hcomp : zCoord = L ∘ Subtype.val := rfl
  have hsub : MDiffAt (Subtype.val : example3DOpen → R3) p :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  rw [hcomp, L.mvfderiv_comp_apply hsub v, mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.Manifold.mfderiv_subtype_val p, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rfl

/-- **Conformal gradient Yamabe soliton witness**: on `(example3DOpen, example3DMetric)`, the
smooth potential function `f(p) = -z(p)⁻¹` has gradient `grad_g(f) = z⁻² e₃`, yielding an
inhabitant of `IsConformalGradientYamabeSoliton`. -/
theorem example3D_conformalGradient_witness :
    let f : example3DOpen → ℝ := fun p ↦ -(zCoord p)⁻¹
    let pField : example3DOpen → ℝ := fun p ↦ 64 / zCoord p ^ 2 - 4 / zCoord p ^ 3 - 2 / 3
    metricGradient example3DMetric f = (fun p ↦ (zCoord p) ^ (-2 : ℤ) • example3DFrameVec 2 p) ∧
      IsConformalGradientYamabeSoliton example3DMetric example3DCov f 0 pField := by
  intro f pField
  have hf_smooth : ContMDiff I3 𝓘(ℝ) ∞ f := by
    intro p₀
    exact (contMDiff_zCoord.contMDiffAt.inv₀ p₀.2).neg
  have hgrad : metricGradient example3DMetric f =
      fun p ↦ (zCoord p) ^ (-2 : ℤ) • example3DFrameVec 2 p := by
    funext p
    rw [← sub_eq_zero]
    refine (example3DMetric.nondegenerate p).1 _ fun v ↦ ?_
    change example3DMetric p
      (metricGradient example3DMetric f p - (zCoord p) ^ (-2 : ℤ) • example3DFrameVec 2 p) v = 0
    rw [map_sub, sub_apply, sub_eq_zero, apply_metricGradient, ← mvfderiv_apply_eq_mfderiv_apply]
    have hf_comp : f = (fun t : ℝ ↦ -(t⁻¹)) ∘ zCoord := rfl
    have hz_diff : MDiffAt zCoord p := contMDiff_zCoord.mdifferentiableAt (by simp)
    have ht_diff : DifferentiableAt ℝ (fun t : ℝ ↦ -(t⁻¹)) (zCoord p) :=
      (differentiableAt_inv (zCoord_ne_zero p)).neg
    rw [hf_comp, TauCeti.mvfderiv_scalar_comp hz_diff ht_diff, smul_apply, smul_eq_mul,
      mvfderiv_zCoord_apply]
    have hder : deriv (fun t : ℝ ↦ -(t⁻¹)) (zCoord p) = (zCoord p) ^ (-2 : ℤ) := by
      have hid : (fun t : ℝ ↦ -(t⁻¹)) = -Inv.inv := rfl
      rw [hid, deriv.neg, deriv_inv, neg_neg]
      simp [zpow_neg]
    rw [hder, map_smul, smul_apply, smul_eq_mul, example3DMetric_apply]
    have he2 : ∀ k : Fin 3,
        (tangentSpaceCastModel I3 p (example3DFrameVec 2 p)) k = if k = 2 then 1 else 0 := by
      intro k
      fin_cases k <;> simp [example3DFrameVec_coord]
    simp [he2]
  refine ⟨hgrad, hf_smooth, ?_⟩
  rw [hgrad]
  exact example3D_concircular_soliton_witness.2.1

/-- Nonzero `1`-form `α(u) = (2/z) g(e₃, u)` on `example3DOpen`. -/
def example3DAlpha (p : example3DOpen) : TangentSpace I3 p →L[ℝ] ℝ :=
  (2 / zCoord p) • example3DMetric p (example3DFrameVec 2 p)

/-- Evaluation of `example3DAlpha` on the frame `example3DFrameVec`. -/
@[simp]
theorem example3DAlpha_frameVec (p : example3DOpen) (i : Fin 3) :
    example3DAlpha p (example3DFrameVec i p) = if i = 2 then 2 / zCoord p else 0 := by
  simp only [example3DAlpha, smul_apply, smul_eq_mul,
    example3DMetric.apply_comm p (example3DFrameVec 2 p), example3DMetric_frameVec]
  fin_cases i <;> simp

/-- **Genuine non-concircular torse-forming field on `(example3DOpen, example3DMetric)`**:
the frame field `τ = e₃` satisfies `∇_u e₃ = (-2/z) u + example3DAlpha(u) e₃`, with both
`φ(p) = -2/z ≠ 0` and `α ≠ 0`. -/
theorem example3D_torseForming_e3 :
    IsTorseForming example3DCov (example3DFrameVec 2)
      (fun p ↦ -(2 / zCoord p)) example3DAlpha := by
  refine ⟨fun p hzero ↦ ?_, fun p u ↦ ?_⟩
  · have h := congrArg (fun v ↦ example3DMetric p v (example3DFrameVec 2 p)) hzero
    simp only [map_zero, zero_apply, example3DMetric_frameVec, ↓reduceIte] at h
    exact one_ne_zero h
  · have hbasis (i : Fin 3) :
        example3DCov (example3DFrameVec 2) p (example3DFrame p i) =
          (-(2 / zCoord p)) • example3DFrame p i +
            example3DAlpha p (example3DFrame p i) • example3DFrameVec 2 p := by
      rw [example3DFrame_apply, example3DCov_frame_table, example3DAlpha_frameVec]
      fin_cases i <;> simp [neg_smul]
    rw [← (example3DFrame p).sum_repr u, map_sum, map_sum, Finset.smul_sum, Finset.sum_smul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, hbasis i, smul_add, smul_smul, smul_smul, smul_eq_mul,
      mul_comm ((example3DFrame p).repr u i) (-(2 / zCoord p)), ← smul_smul,
      mul_comm ((example3DFrame p).repr u i) (example3DAlpha p (example3DFrame p i)), smul_smul]

/-- **Non-vacuity witness for Theorem 3.3**: on `(example3DOpen, example3DMetric)` with nonzero
generator `ρ = (2/z) e₃`, `τ = e₃` is a non-concircular torse-forming conformal Yamabe soliton
for `semiSymmetricMetricConn example3DMetric example3DCov ρ`, satisfying `theorem_3_3`. -/
theorem example3D_semiSymmetric_soliton_witness :
    let ρ : Π p : example3DOpen, TangentSpace I3 p :=
      fun p ↦ (2 / zCoord p) • example3DFrameVec 2 p
    let covBar := semiSymmetricMetricConn example3DMetric example3DCov ρ
    (∀ p, ρ p ≠ 0) ∧
      ∃ (_ : ContMDiffCovariantDerivative covBar ∞),
        let pField : example3DOpen → ℝ :=
          fun p ↦ -(2 * example3DMetric.scalarCurvature covBar p + 2 / (Module.finrank ℝ R3 : ℝ))
        IsConformalYamabeSoliton example3DMetric covBar (example3DFrameVec 2) 0 pField ∧
        SolitonConstClassification (0 : ℝ) fun p ↦
          example3DMetric.scalarCurvature example3DCov p - (-(2 / zCoord p)) -
            2 * ((Module.finrank ℝ R3 : ℝ) - 1) *
              ssmcScalarA example3DMetric example3DCov ρ p +
            (1 / 2 : ℝ) * (pField p + 2 / (Module.finrank ℝ R3 : ℝ)) -
            (((Module.finrank ℝ R3 : ℝ) - 1) / (Module.finrank ℝ R3 : ℝ)) *
              example3DMetric p (example3DFrameVec 2 p) (ρ p) -
            example3DAlpha p (example3DFrameVec 2 p) / (Module.finrank ℝ R3 : ℝ) := by
  intro ρ covBar
  have hρ_smooth : CMDiff ∞ (T% ρ) := by
    have hzinv : ContMDiff I3 𝓘(ℝ) ∞ (fun p : example3DOpen ↦ 2 / zCoord p) := by
      intro p₀
      exact contMDiffAt_const.mul (contMDiff_zCoord.contMDiffAt.inv₀ p₀.2)
    exact hzinv.smul_section (contMDiff_example3DFrameVec 2)
  have hρ_nz : ∀ p, ρ p ≠ 0 := by
    intro p hp
    have h2 : (2 / zCoord p) ≠ 0 := div_ne_zero two_ne_zero (zCoord_ne_zero p)
    have hzero : example3DFrameVec 2 p = 0 := (smul_eq_zero.mp hp).resolve_left h2
    exact example3D_torseForming_e3.nowhere_vanishing p hzero
  have hinst : ContMDiffCovariantDerivative covBar ∞ :=
    contMDiffCovariantDerivative_semiSymmetricMetricConn example3DMetric example3DCov hρ_smooth
  let pField : example3DOpen → ℝ :=
    fun p ↦ -(2 * example3DMetric.scalarCurvature covBar p + 2 / (Module.finrank ℝ R3 : ℝ))
  have hsol : IsConformalYamabeSoliton example3DMetric covBar (example3DFrameVec 2) 0 pField := by
    refine ⟨contMDiff_example3DFrameVec 2, fun p u v ↦ ?_⟩
    have hcov0 (w : TangentSpace I3 p) : covBar (example3DFrameVec 2) p w = 0 := by
      rw [semiSymmetricMetricConn_apply, example3D_torseForming_e3.cov_eq p w]
      simp only [ρ, example3DAlpha, smul_apply, smul_eq_mul, map_smul, example3DMetric_frameVec,
        ↓reduceIte, mul_one]
      rw [example3DMetric.apply_comm p w (example3DFrameVec 2 p)]
      module
    have hlie : example3DMetric.lieDerivMetric covBar (example3DFrameVec 2) p u v = 0 := by
      rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, hcov0 u, hcov0 v, map_zero,
        zero_apply, map_zero, zero_add]
    rw [hlie, zero_add]
    dsimp only [pField]
    exact mul_eq_zero_of_left (by ring) _
  exact ⟨hρ_nz, hinst, hsol, theorem_3_3 example3D_isLeviCivita hρ_smooth hsol
    example3D_torseForming_e3⟩

/-- **Non-vacuity witness for Theorem 3.5**: on `(example3DOpen, example3DMetric)` with nonzero
generator `ρ = (8/z) e₃`, `τ = e₃` is a non-concircular torse-forming conformal Yamabe soliton
for `projSemiSymmetricConn example3DMetric example3DCov ρ`, satisfying `theorem_3_5`. -/
theorem example3D_projSemiSymmetric_soliton_witness :
    let ρ : Π p : example3DOpen, TangentSpace I3 p :=
      fun p ↦ (8 / zCoord p) • example3DFrameVec 2 p
    let covTilde := projSemiSymmetricConn example3DMetric example3DCov ρ
    (∀ p, ρ p ≠ 0) ∧
      ∃ (_ : ContMDiffCovariantDerivative covTilde ∞),
        let pField : example3DOpen → ℝ :=
          fun p ↦ 8 / zCoord p - 2 * example3DMetric.scalarCurvature covTilde p -
            2 / (Module.finrank ℝ R3 : ℝ)
        IsConformalYamabeSoliton example3DMetric covTilde (example3DFrameVec 2) 0 pField ∧
        SolitonConstClassification (0 : ℝ) fun p ↦
          example3DMetric.scalarCurvature example3DCov p - (-(2 / zCoord p)) +
            (example3DMetric p).toBilinForm.metricTrace (example3DMetric.nondegenerate p)
              (projTheta example3DMetric example3DCov ρ p) -
            ((Module.finrank ℝ R3 : ℝ) - 1) *
              (example3DMetric p).toBilinForm.metricTrace (example3DMetric.nondegenerate p)
                (projOmega example3DMetric example3DCov ρ p) +
            (1 / 2 : ℝ) * (pField p + 2 / (Module.finrank ℝ R3 : ℝ)) -
            (((Module.finrank ℝ R3 : ℝ) - 1) / (Module.finrank ℝ R3 : ℝ)) *
              example3DMetric p (example3DFrameVec 2 p) (ρ p) -
            example3DAlpha p (example3DFrameVec 2 p) / (Module.finrank ℝ R3 : ℝ) := by
  intro ρ covTilde
  have hρ_smooth : CMDiff ∞ (T% ρ) := by
    have hzinv : ContMDiff I3 𝓘(ℝ) ∞ (fun p : example3DOpen ↦ 8 / zCoord p) := by
      intro p₀
      exact contMDiffAt_const.mul (contMDiff_zCoord.contMDiffAt.inv₀ p₀.2)
    exact hzinv.smul_section (contMDiff_example3DFrameVec 2)
  have hρ_nz : ∀ p, ρ p ≠ 0 := by
    intro p hp
    have h8 : (8 / zCoord p) ≠ 0 := div_ne_zero (by norm_num) (zCoord_ne_zero p)
    have hzero : example3DFrameVec 2 p = 0 := (smul_eq_zero.mp hp).resolve_left h8
    exact example3D_torseForming_e3.nowhere_vanishing p hzero
  have hinst : ContMDiffCovariantDerivative covTilde ∞ :=
    contMDiffCovariantDerivative_projSemiSymmetricConn example3DMetric example3DCov hρ_smooth
  let pField : example3DOpen → ℝ :=
    fun p ↦ 8 / zCoord p - 2 * example3DMetric.scalarCurvature covTilde p -
      2 / (Module.finrank ℝ R3 : ℝ)
  have hsol : IsConformalYamabeSoliton example3DMetric covTilde (example3DFrameVec 2) 0 pField := by
    refine ⟨contMDiff_example3DFrameVec 2, fun p u v ↦ ?_⟩
    have hdim : (Module.finrank ℝ R3 : ℝ) = 3 := by simp
    have hcov_u (w : TangentSpace I3 p) :
        covTilde (example3DFrameVec 2) p w = (4 / zCoord p) • w := by
      rw [projSemiSymmetricConn_apply, example3D_torseForming_e3.cov_eq p w, hdim]
      simp only [ρ, example3DAlpha, smul_apply, smul_eq_mul, map_smul, example3DMetric_frameVec,
        ↓reduceIte, mul_one]
      rw [example3DMetric.apply_comm p w (example3DFrameVec 2 p)]
      have h1 : -(2 / zCoord p) + (3 : ℝ) / ((3 : ℝ) + 1) * (8 / zCoord p) = 4 / zCoord p := by
        ring
      have h2 : 2 / zCoord p * example3DMetric p (example3DFrameVec 2 p) w -
          1 / ((3 : ℝ) + 1) * (8 / zCoord p * example3DMetric p (example3DFrameVec 2 p) w) = 0 := by
        ring
      have hcomb :
          (-(2 / zCoord p) + (3 : ℝ) / ((3 : ℝ) + 1) * (8 / zCoord p)) • w +
              (2 / zCoord p * example3DMetric p (example3DFrameVec 2 p) w -
                1 / ((3 : ℝ) + 1) *
                  (8 / zCoord p * example3DMetric p (example3DFrameVec 2 p) w)) •
                example3DFrameVec 2 p =
            (4 / zCoord p) • w := by
        rw [h1, h2, zero_smul, add_zero]
      rw [← hcomb]
      module
    have hlie : example3DMetric.lieDerivMetric covTilde (example3DFrameVec 2) p u v =
        (8 / zCoord p) * example3DMetric p u v := by
      rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, hcov_u u, hcov_u v, map_smul,
        smul_apply, map_smul]
      ring
    rw [hlie]
    dsimp only [pField]
    rw [hdim]
    ring
  exact ⟨hρ_nz, hinst, hsol, theorem_3_5 example3D_isLeviCivita hρ_smooth hsol
    example3D_torseForming_e3⟩

/-! ### 2. Curved `$*$-Yamabe` and `$*$-Gradient` Witness with Nonzero `φTensor` and `r*` -/

/-- Upper half-space `M₊ = {p ∈ example3DOpen | 0 < z(p)}` carrying the restricted metric. -/
def example3DPos : Opens example3DOpen where
  carrier := {p : example3DOpen | 0 < zCoord p}
  is_open' := isOpen_lt continuous_const
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val)

private lemma zCoord_pos (p : example3DPos) : 0 < zCoord p.1 := p.2

/-- Restricted metric `g₊` on `example3DPos`. -/
def example3DPosMetric : ContMDiffNondegenerateMetric (I := I3) (M := example3DPos) :=
  example3DMetric.restrictOpenTangentSpace example3DPos

/-- Levi-Civita connection `∇₊` of `example3DPosMetric`. -/
def example3DPosCov : CovariantDerivative I3 R3 (fun p : example3DPos ↦ TangentSpace I3 p) :=
  example3DPosMetric.leviCivitaConnection

private lemma example3DPos_isLeviCivita :
    example3DPosMetric.IsLeviCivitaConnection example3DPosCov :=
  example3DPosMetric.isLeviCivitaConnection_leviCivitaConnection

/-- Smoothness instance for `example3DPosCov`. -/
scoped instance instContMDiffCovariantDerivativeExample3DPosCov :
    ContMDiffCovariantDerivative example3DPosCov ∞ :=
  example3DPos_isLeviCivita.contMDiffCovariantDerivative le_rfl

/-- Pullback of the Section 5 orthonormal frame `{e₁, e₂, e₃}` to `example3DPos`. -/
def example3DPosFrameVec (i : Fin 3) : Π p : example3DPos, TangentSpace I3 p :=
  mpullback I3 I3 Subtype.val (example3DFrameVec i)

private lemma eqPos_frameVec (p : example3DPos) (i : Fin 3) :
    tangentSpaceOpenEquiv (I := I3) p (example3DPosFrameVec i p) = example3DFrameVec i p.1 := by
  rw [example3DPosFrameVec, mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val p,
    ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

private lemma contMDiff_example3DPosFrameVec (i : Fin 3) :
    CMDiff ∞ (T% (example3DPosFrameVec i)) := by
  refine (contMDiff_example3DFrameVec i).mpullback_vectorField contMDiff_subtype_val (fun p ↦ ?_)
    le_rfl
  rw [TauCeti.Manifold.mfderiv_subtype_val p]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Orthonormality of the pulled-back frame `example3DPosFrameVec` under `example3DPosMetric`. -/
@[simp]
theorem example3DPosMetric_frameVec (p : example3DPos) (i j : Fin 3) :
    example3DPosMetric p (example3DPosFrameVec i p) (example3DPosFrameVec j p) =
      if i = j then 1 else 0 := by
  rw [example3DPosMetric, ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    eqPos_frameVec, eqPos_frameVec, example3DMetric_frameVec]

private def example3DPosFrame (p : example3DPos) : Module.Basis (Fin 3) ℝ (TangentSpace I3 p) :=
  Module.Basis.map (example3DFrame p.1) (tangentSpaceOpenEquiv (I := I3) p).symm.toLinearEquiv

private lemma example3DPosFrame_apply (p : example3DPos) (i : Fin 3) :
    example3DPosFrame p i = example3DPosFrameVec i p := by
  rw [example3DPosFrame, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    example3DFrame_apply, ← eqPos_frameVec, ContinuousLinearEquiv.symm_apply_apply]

private lemma eqPos_cov_mpullback (W : Π q : example3DOpen, TangentSpace I3 q)
    (hW : CMDiff ∞ (T% W)) (p : example3DPos) (v : TangentSpace I3 p) :
    tangentSpaceOpenEquiv (I := I3) p (example3DPosCov (mpullback I3 I3 Subtype.val W) p v) =
      example3DCov W p.1 (tangentSpaceOpenEquiv (I := I3) p v) :=
  ContMDiffNondegenerateMetric.IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback
    example3DMetric example3DPos_isLeviCivita example3D_isLeviCivita
    ((hW.mdifferentiable (by simp)) p.1) v

private lemma eqPos_curvatureTensor (p : example3DPos) (i j k : Fin 3) :
    tangentSpaceOpenEquiv (I := I3) p
        (example3DPosCov.curvatureTensor p
          (example3DPosFrameVec i p) (example3DPosFrameVec j p) (example3DPosFrameVec k p)) =
      example3DCov.curvatureTensor p.1 (example3DFrameVec i p.1)
        (example3DFrameVec j p.1) (example3DFrameVec k p.1) := by
  let Wjk : Π q : example3DOpen, TangentSpace I3 q :=
    fun q ↦ example3DCov (example3DFrameVec k) q (example3DFrameVec j q)
  let Wik : Π q : example3DOpen, TangentSpace I3 q :=
    fun q ↦ example3DCov (example3DFrameVec k) q (example3DFrameVec i q)
  have hWjk_smooth : CMDiff ∞ (T% Wjk) :=
    example3DCov.contMDiff_apply (contMDiff_example3DFrameVec j)
      (by simpa using contMDiff_example3DFrameVec k)
  have hWik_smooth : CMDiff ∞ (T% Wik) :=
    example3DCov.contMDiff_apply (contMDiff_example3DFrameVec i)
      (by simpa using contMDiff_example3DFrameVec k)
  have hpb_jk : (fun q : example3DPos ↦
      example3DPosCov (example3DPosFrameVec k) q (example3DPosFrameVec j q)) =
      mpullback I3 I3 Subtype.val Wjk := by
    funext q
    apply (tangentSpaceOpenEquiv (I := I3) q).injective
    rw [show example3DPosFrameVec k = mpullback I3 I3 Subtype.val (example3DFrameVec k) from rfl,
      eqPos_cov_mpullback (example3DFrameVec k) (contMDiff_example3DFrameVec k) q
        (example3DPosFrameVec j q),
      eqPos_frameVec q j, mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val q,
      ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have hpb_ik : (fun q : example3DPos ↦
      example3DPosCov (example3DPosFrameVec k) q (example3DPosFrameVec i q)) =
      mpullback I3 I3 Subtype.val Wik := by
    funext q
    apply (tangentSpaceOpenEquiv (I := I3) q).injective
    rw [show example3DPosFrameVec k = mpullback I3 I3 Subtype.val (example3DFrameVec k) from rfl,
      eqPos_cov_mpullback (example3DFrameVec k) (contMDiff_example3DFrameVec k) q
        (example3DPosFrameVec i q),
      eqPos_frameVec q i, mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val q,
      ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have hbr : tangentSpaceOpenEquiv (I := I3) p
      (mlieBracket I3 (example3DPosFrameVec i) (example3DPosFrameVec j) p) =
      mlieBracket I3 (example3DFrameVec i) (example3DFrameVec j) p.1 := by
    have h := mpullback_mlieBracket (I := I3) (I' := I3) (f := (Subtype.val : example3DPos → _))
      ((contMDiff_example3DFrameVec i).mdifferentiableAt (by simp))
      ((contMDiff_example3DFrameVec j).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.contMDiffAt (n := ω)) le_top (x₀ := p)
    rw [show example3DPosFrameVec i = mpullback I3 I3 Subtype.val (example3DFrameVec i) from rfl,
      show example3DPosFrameVec j = mpullback I3 I3 Subtype.val (example3DFrameVec j) from rfl,
      ← h, mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val p,
      ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [example3DPosCov.curvatureTensor_apply p (contMDiff_example3DPosFrameVec i)
      (contMDiff_example3DPosFrameVec j) (contMDiff_example3DPosFrameVec k),
    CovariantDerivative.curvatureOperator_apply,
    example3DCov.curvatureTensor_apply p.1 (contMDiff_example3DFrameVec i)
      (contMDiff_example3DFrameVec j) (contMDiff_example3DFrameVec k),
    CovariantDerivative.curvatureOperator_apply,
    map_sub, map_sub, hpb_jk, hpb_ik,
    eqPos_cov_mpullback Wjk hWjk_smooth p (example3DPosFrameVec i p),
    eqPos_cov_mpullback Wik hWik_smooth p (example3DPosFrameVec j p),
    show example3DPosFrameVec k = mpullback I3 I3 Subtype.val (example3DFrameVec k) from rfl,
    eqPos_cov_mpullback (example3DFrameVec k) (contMDiff_example3DFrameVec k) p
      (mlieBracket I3 (example3DPosFrameVec i) (example3DPosFrameVec j) p),
    eqPos_frameVec p i, eqPos_frameVec p j, hbr]

private lemma eqPos_metric_frame0 (p : example3DPos) (w : TangentSpace I3 p) :
    example3DPosMetric p w (example3DPosFrameVec 0 p) =
      example3DMetric p.1 (tangentSpaceOpenEquiv (I := I3) p w) (example3DFrameVec 0 p.1) := by
  rw [example3DPosMetric, ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    eqPos_frameVec]

private def example3DPosPhiTensor (p : example3DPos) :
    TangentSpace I3 p →ₗ[ℝ] TangentSpace I3 p where
  toFun u :=
    (Real.sqrt (zCoord p.1)⁻¹ *
      example3DPosMetric p u (example3DPosFrameVec 0 p)) • example3DPosFrameVec 1 p
  map_add' u₁ u₂ := by simp [map_add, mul_add, add_smul]
  map_smul' c u := by simp [map_smul, smul_eq_mul, smul_smul]; ring_nf

private lemma example3DPosPhiTensor_frame (p : example3DPos) (j : Fin 3) :
    example3DPosPhiTensor p (example3DPosFrameVec j p) =
      if j = 0 then Real.sqrt (zCoord p.1)⁻¹ • example3DPosFrameVec 1 p else 0 := by
  fin_cases j <;> simp [example3DPosPhiTensor, example3DPosMetric_frameVec]

private lemma example3DPos_starRicci_sum (p : example3DPos) (i j : Fin 3) :
    starRicciBilinForm example3DPosCov example3DPosPhiTensor p
        (example3DPosFrameVec i p) (example3DPosFrameVec j p) =
      (1 / 2 : ℝ) * (Real.sqrt (zCoord p.1)⁻¹ *
        example3DPosMetric p
          (example3DPosCov.curvatureTensor p (example3DPosFrameVec i p)
            (example3DPosPhiTensor p (example3DPosFrameVec j p)) (example3DPosFrameVec 1 p))
          (example3DPosFrameVec 0 p)) := by
  rw [starRicciBilinForm_apply, LinearMap.trace_eq_matrix_trace ℝ (example3DPosFrame p)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    example3DPosFrame_apply]
  have hφ_repr (v : TangentSpace I3 p) (k : Fin 3) :
      ((example3DPosFrame p).repr (example3DPosPhiTensor p v)) k =
        if k = 1 then
          Real.sqrt (zCoord p.1)⁻¹ * example3DPosMetric p v (example3DPosFrameVec 0 p)
        else 0 := by
    have h1 : example3DPosPhiTensor p v =
        (Real.sqrt (zCoord p.1)⁻¹ * example3DPosMetric p v (example3DPosFrameVec 0 p)) •
          example3DPosFrame p 1 := by
      rw [example3DPosFrame_apply]; rfl
    rw [h1, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self]
    fin_cases k <;> simp
  rw [Fin.sum_univ_three]
  simp only [hφ_repr, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]

private lemma example3DPos_starRicci_j0 (p : example3DPos) (i : Fin 3) :
    starRicciBilinForm example3DPosCov example3DPosPhiTensor p
        (example3DPosFrameVec i p) (example3DPosFrameVec 0 p) =
      if i = 0 then -(2 / zCoord p.1 ^ 3) else 0 := by
  rw [example3DPos_starRicci_sum, example3DPosPhiTensor_frame p 0]
  simp only [↓reduceIte, map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt (inv_pos.mpr (zCoord_pos p)).le]
  rw [eqPos_metric_frame0, eqPos_curvatureTensor p i 1 1]
  have htab := example3D_curvatureTensor_table p.1
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · simp only [↓reduceIte]
    have hLHS := congrArg
      (fun v ↦ 1 / 2 * (zCoord p.1)⁻¹ * example3DMetric p.1 v (example3DFrameVec 0 p.1))
      htab.2.1
    refine hLHS.trans ?_
    simp only [map_smul, smul_apply, smul_eq_mul, example3DMetric_frameVec, ↓reduceIte, mul_one]
    ring
  · simp only [one_ne_zero, ↓reduceIte]
    have h0 : example3DCov.curvatureTensor p.1 (example3DFrameVec 1 p.1)
        (example3DFrameVec 1 p.1) (example3DFrameVec 1 p.1) = 0 :=
      congrArg (fun L ↦ L (example3DFrameVec 1 p.1))
        (example3DCov.curvatureTensor_self p.1 (example3DFrameVec 1 p.1))
    have hLHS := congrArg
      (fun v ↦ 1 / 2 * (zCoord p.1)⁻¹ * example3DMetric p.1 v (example3DFrameVec 0 p.1)) h0
    refine hLHS.trans ?_
    simp only [map_zero, zero_apply, mul_zero]
  · simp only [Fin.reduceEq, ↓reduceIte]
    have hanti : example3DCov.curvatureTensor p.1 (example3DFrameVec 2 p.1)
        (example3DFrameVec 1 p.1) (example3DFrameVec 1 p.1) =
      -(example3DCov.curvatureTensor p.1 (example3DFrameVec 1 p.1)
        (example3DFrameVec 2 p.1) (example3DFrameVec 1 p.1)) :=
      congrArg (fun L ↦ L (example3DFrameVec 1 p.1))
        (example3DCov.curvatureTensor_antisymm p.1 (example3DFrameVec 2 p.1)
          (example3DFrameVec 1 p.1))
    have hLHS := congrArg
      (fun v ↦ 1 / 2 * (zCoord p.1)⁻¹ * example3DMetric p.1 v (example3DFrameVec 0 p.1))
      (hanti.trans (congrArg Neg.neg htab.2.2.2.2.1))
    refine hLHS.trans ?_
    rw [map_neg, neg_apply, map_smul, smul_apply, smul_eq_mul, example3DMetric_frameVec]
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, neg_zero]

private lemma example3DPos_starRicci_frame (p : example3DPos) (i j : Fin 3) :
    starRicciBilinForm example3DPosCov example3DPosPhiTensor p
        (example3DPosFrameVec i p) (example3DPosFrameVec j p) =
      if i = 0 ∧ j = 0 then -(2 / zCoord p.1 ^ 3) else 0 := by
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simpa using example3DPos_starRicci_j0 p i
  · rw [example3DPos_starRicci_sum, example3DPosPhiTensor_frame p 1]
    simp only [Fin.reduceEq, ↓reduceIte, map_zero, LinearMap.zero_apply, zero_apply, mul_zero,
      and_false]
  · rw [example3DPos_starRicci_sum, example3DPosPhiTensor_frame p 2]
    simp only [Fin.reduceEq, ↓reduceIte, map_zero, LinearMap.zero_apply, zero_apply, mul_zero,
      and_false]

private lemma example3DPos_starScalar (p : example3DPos) :
    starScalarCurvature example3DPosMetric example3DPosCov example3DPosPhiTensor p =
      -(2 / zCoord p.1 ^ 3) := by
  rw [starScalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _
      (example3DPosMetric.nondegenerate p)
      (starRicciBilinForm example3DPosCov example3DPosPhiTensor p)
      (example3DPosFrame p) (fun _ ↦ 1) (fun _ ↦ one_pow 2)
      (fun i j ↦ by simp [example3DPosFrame_apply, example3DPosMetric_frameVec]),
    Fin.sum_univ_three]
  simp only [one_mul, example3DPosFrame_apply, example3DPos_starRicci_frame]
  simp

private lemma example3DPos_base_tau_smooth :
    CMDiff ∞ (T% fun q : example3DOpen ↦ (zCoord q) ^ (-2 : ℤ) • example3DFrameVec 2 q) := by
  have hz2 : ContMDiff I3 𝓘(ℝ) ∞ (fun q : example3DOpen ↦ (zCoord q) ^ (-2 : ℤ)) := by
    intro q₀
    exact ((contMDiff_zCoord.contMDiffAt.pow 2).inv₀
      (pow_ne_zero 2 q₀.2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp [zpow_neg])
  exact hz2.smul_section (contMDiff_example3DFrameVec 2)

private lemma example3DPos_grad_eq :
    metricGradient example3DPosMetric (fun p : example3DPos ↦ -(zCoord p.1)⁻¹) =
      mpullback I3 I3 Subtype.val
        (fun q : example3DOpen ↦ (zCoord q) ^ (-2 : ℤ) • example3DFrameVec 2 q) := by
  funext p
  rw [← sub_eq_zero]
  refine (example3DPosMetric.nondegenerate p).1 _ fun v ↦ ?_
  change example3DPosMetric p
    (metricGradient example3DPosMetric (fun p : example3DPos ↦ -(zCoord p.1)⁻¹) p - _) v = 0
  rw [map_sub, sub_apply, sub_eq_zero, apply_metricGradient, ← mvfderiv_apply_eq_mfderiv_apply]
  have hcomp : (fun p : example3DPos ↦ -(zCoord p.1)⁻¹) =
      (fun t : ℝ ↦ -(t⁻¹)) ∘ (fun q : example3DPos ↦ zCoord q.1) := rfl
  have hz_smooth : ContMDiff I3 𝓘(ℝ) ∞ (fun q : example3DPos ↦ zCoord q.1) :=
    contMDiff_zCoord.comp contMDiff_subtype_val
  have hz_diff : MDiffAt (fun q : example3DPos ↦ zCoord q.1) p :=
    hz_smooth.mdifferentiableAt (by simp)
  have ht_diff : DifferentiableAt ℝ (fun t : ℝ ↦ -(t⁻¹)) (zCoord p.1) :=
    (differentiableAt_inv (zCoord_ne_zero p.1)).neg
  have hdz : mvfderiv I3 (fun q : example3DPos ↦ zCoord q.1) p v =
      (tangentSpaceCastModel I3 p v) 2 := by
    have h1 : (fun q : example3DPos ↦ zCoord q.1) =
        (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ) ∘
          ((Subtype.val : example3DOpen → R3) ∘ (Subtype.val : example3DPos → example3DOpen)) :=
      rfl
    have hs1 : MDiffAt (Subtype.val : example3DPos → example3DOpen) p :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
    have hs2 : MDiffAt (Subtype.val : example3DOpen → R3) p.1 :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
    rw [h1, ContinuousLinearMap.mvfderiv_comp_apply _ (hs2.comp p hs1) v,
      mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp p hs2 hs1,
      ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val p.1,
      TauCeti.Manifold.mfderiv_subtype_val p, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_coe, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    rfl
  have hder : deriv (fun t : ℝ ↦ -(t⁻¹)) (zCoord p.1) = (zCoord p.1) ^ (-2 : ℤ) := by
    have hid : (fun t : ℝ ↦ -(t⁻¹)) = -Inv.inv := rfl
    rw [hid, deriv.neg, deriv_inv, neg_neg]
    simp [zpow_neg]
  rw [hcomp, TauCeti.mvfderiv_scalar_comp hz_diff ht_diff, smul_apply, smul_eq_mul, hdz, hder,
    example3DPosMetric, ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val p,
    ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, map_smul, smul_apply, smul_eq_mul,
    example3DMetric_apply]
  have he2 : ∀ k : Fin 3,
      (tangentSpaceCastModel I3 p.1 (example3DFrameVec 2 p.1)) k = if k = 2 then 1 else 0 := by
    intro k
    fin_cases k <;> simp [example3DFrameVec_coord]
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  simp [he2]
  rfl

private lemma example3DPos_tau_concircular :
    IsConcircular example3DPosCov
      (metricGradient example3DPosMetric fun p : example3DPos ↦ -(zCoord p.1)⁻¹)
      (fun p : example3DPos ↦ -(2 / zCoord p.1 ^ 3)) := by
  have hconc0 := example3D_concircular_soliton_witness.1
  rw [example3DPos_grad_eq]
  refine ⟨fun p hp ↦ ?_, fun p u ↦ ?_⟩
  · have h := congrArg (tangentSpaceOpenEquiv (I := I3) p) hp
    rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val p,
      ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, map_zero] at h
    exact hconc0.nowhere_vanishing p.1 h
  · apply (tangentSpaceOpenEquiv (I := I3) p).injective
    rw [eqPos_cov_mpullback _ example3DPos_base_tau_smooth p u, hconc0.cov_eq p.1]
    simp only [Pi.zero_apply, zero_apply, zero_smul, add_zero, map_neg, map_smul, neg_smul]

/-- **Non-vacuity witness for Theorem 4.1, `IsStarYamabeSoliton`, and
`IsStarGradientYamabeSoliton` with nonzero `φTensor` and nonzero `$*$-scalar` curvature**:
on the curved upper half-space `example3DPos = {p ∈ ℝ³ | z > 0}`, the `(1, 1)`-tensor
`φTensor(e₁) = √(z⁻¹) e₂` (zero on `e₂, e₃`) has `r* = -2/z³`, and `τ = grad_g(-z⁻¹)` is a
concircular `$*$-Yamabe` and `$*$-gradient` Yamabe soliton with `λ = 0` satisfying `theorem_4_1`
and `corollary_4_2_concircular`. -/
theorem example3DPos_starYamabe_witness :
    let φTensor : Π p : example3DPos, TangentSpace I3 p →ₗ[ℝ] TangentSpace I3 p :=
      fun p ↦
        { toFun := fun u ↦
            (Real.sqrt (zCoord p.1)⁻¹ *
              example3DPosMetric p u (example3DPosFrameVec 0 p)) • example3DPosFrameVec 1 p
          map_add' := fun u₁ u₂ ↦ by simp [map_add, mul_add, add_smul]
          map_smul' := fun c u ↦ by simp [map_smul, smul_eq_mul, smul_smul]; ring_nf }
    let f : example3DPos → ℝ := fun p ↦ -(zCoord p.1)⁻¹
    let τ : Π p : example3DPos, TangentSpace I3 p := metricGradient example3DPosMetric f
    let φ : example3DPos → ℝ := fun p ↦ -(2 / zCoord p.1 ^ 3)
    (∀ p, φTensor p ≠ 0) ∧
      (∀ p, starScalarCurvature example3DPosMetric example3DPosCov φTensor p = φ p) ∧
      IsConcircular example3DPosCov τ φ ∧
      IsStarYamabeSoliton example3DPosMetric example3DPosCov φTensor τ 0 ∧
      IsStarGradientYamabeSoliton example3DPosMetric example3DPosCov φTensor f 0 ∧
      SolitonConstClassification (0 : ℝ) fun p ↦
        starScalarCurvature example3DPosMetric example3DPosCov φTensor p - φ p := by
  intro φTensor f τ φ
  have hφ_def : φTensor = example3DPosPhiTensor := rfl
  have hφ_nz : ∀ p, φTensor p ≠ 0 := by
    intro p hp
    have h0 := congrArg
      (fun L ↦ example3DPosMetric p (L (example3DPosFrameVec 0 p)) (example3DPosFrameVec 1 p)) hp
    simp only [φTensor, LinearMap.coe_mk, AddHom.coe_mk, example3DPosMetric_frameVec, ↓reduceIte,
      mul_one, map_smul, smul_apply, smul_eq_mul, LinearMap.zero_apply, map_zero, zero_apply]
      at h0
    have hpos : 0 < Real.sqrt (zCoord p.1)⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr (zCoord_pos p))
    exact hpos.ne' h0
  have hrstar : ∀ p, starScalarCurvature example3DPosMetric example3DPosCov φTensor p = φ p := by
    intro p
    rw [hφ_def]
    exact example3DPos_starScalar p
  have hconc : IsConcircular example3DPosCov τ φ := example3DPos_tau_concircular
  have hf_smooth : ContMDiff I3 𝓘(ℝ) ∞ f := by
    intro p₀
    exact (((contMDiff_zCoord.contMDiffAt (x := p₀.1)).comp p₀
      contMDiff_subtype_val.contMDiffAt).inv₀ p₀.1.2).neg
  have hτ_smooth : CMDiff ∞ (T% τ) := by
    change CMDiff ∞
      (T% (metricGradient example3DPosMetric fun p : example3DPos ↦ -(zCoord p.1)⁻¹))
    rw [example3DPos_grad_eq]
    refine example3DPos_base_tau_smooth.mpullback_vectorField contMDiff_subtype_val
      (fun p ↦ ?_) le_rfl
    rw [TauCeti.Manifold.mfderiv_subtype_val p]
    exact ContinuousLinearMap.isInvertible_equiv
  have hstar : IsStarYamabeSoliton example3DPosMetric example3DPosCov φTensor τ 0 := by
    refine ⟨hτ_smooth, fun p u v ↦ ?_⟩
    rw [example3DPosMetric.lieDerivMetric_apply]
    have hc1 := hconc.cov_eq p u
    have hc2 := hconc.cov_eq p v
    rw [hc1, hc2, hrstar p]
    simp only [Pi.zero_apply, zero_apply, zero_smul, add_zero, map_smul, smul_apply, smul_eq_mul]
    ring
  exact ⟨hφ_nz, hrstar, hconc, hstar, ⟨hf_smooth, hstar⟩,
    corollary_4_2_concircular hstar hconc⟩

/-! ### 3. Proper Torqued and Indefinite Lorentzian Witnesses -/

/-- **Proper torqued vector field witness**: on `example3DOpen` with the flat Euclidean metric,
`τ(p) = (1 + (x/z)²) • p` satisfies `IsTorqued` with everywhere-positive `φ(p) = 1 + (x/z)²`
and nonzero `1`-form `α(u) = (2 (x/z) / (φ(p) z²)) (z u₀ - x u₂)`. -/
theorem example3DOpen_proper_torqued_witness :
    let cov := CovariantDerivative.leviCivitaConnection I3 example3DOpen
    let φ : example3DOpen → ℝ := fun p ↦ 1 + (p.1 0 / p.1 2) ^ 2
    let τ : Π p : example3DOpen, TangentSpace I3 p :=
      fun p ↦ (tangentSpaceCastModel I3 p).symm (φ p • p.1)
    let α : Π p : example3DOpen, TangentSpace I3 p →L[ℝ] ℝ :=
      fun p ↦ (2 * (p.1 0 / p.1 2) / (φ p * p.1 2 ^ 2)) •
        ((p.1 2 • (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ) -
          p.1 0 • (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ)).comp
          (tangentSpaceCastModel I3 p : TangentSpace I3 p →L[ℝ] R3))
    (∀ p, 0 < φ p) ∧ α ≠ 0 ∧ IsTorqued cov τ φ α := by
  intro cov φ τ α
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I3 example3DOpen
  have hφ_pos : ∀ p, 0 < φ p := fun p ↦ add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  have hα_nz : α ≠ 0 := by
    intro hzero
    let p0 : example3DOpen := ⟨EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1, by simp⟩
    let u0 : TangentSpace I3 p0 :=
      (tangentSpaceCastModel I3 p0).symm (EuclideanSpace.single 0 1)
    have hval := congrArg (fun f ↦ f p0 u0) hzero
    simp only [α, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul,
      Pi.zero_apply, zero_apply, u0, p0, φ] at hval
    norm_num at hval
  have hcov : g.IsLeviCivitaConnection cov :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I3 example3DOpen
  let gAmb := ContMDiffNondegenerateMetric.ofRiemannianBundle I3 R3
  let covAmb := CovariantDerivative.leviCivitaConnection I3 R3
  have hcovAmb : gAmb.IsLeviCivitaConnection covAmb :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I3 R3
  have hg_amb : gAmb.restrictOpenTangentSpace example3DOpen = g :=
    ContMDiffNondegenerateMetric.ofRiemannianBundle_restrictOpenTangentSpace example3DOpen
  let τAmb : Π y : R3, TangentSpace I3 y :=
    fun y ↦ (tangentSpaceCastModel I3 y).symm ((1 + (y 0 / y 2) ^ 2) • y)
  have hτ_eq : τ = mpullback I3 I3 Subtype.val τAmb := by
    funext p
    rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val p, ContinuousLinearMap.inverse_equiv]
    apply (tangentSpaceOpenEquiv (I := I3) p).injective
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    rfl
  refine ⟨hφ_pos, hα_nz, ⟨fun p hp ↦ ?_, fun p u ↦ ?_⟩, fun p ↦ ?_⟩
  · have h2 := congrArg (fun v ↦ (tangentSpaceCastModel I3 p v) 2) hp
    simp only [τ, ContinuousLinearEquiv.apply_symm_apply, PiLp.smul_apply, smul_eq_mul,
      map_zero, PiLp.zero_apply] at h2
    exact mul_ne_zero (hφ_pos p).ne' p.2 h2
  · have hz : p.1 2 ≠ 0 := p.2
    have hφAt : HasFDerivAt (fun y : R3 ↦ 1 + (y 0 / y 2) ^ 2)
        ((2 * (p.1 0 / p.1 2) / p.1 2 ^ 2) •
          (p.1 2 • (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ) -
            p.1 0 • (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ))) p.1 := by
      let p0L : R3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
      let p2L : R3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
      have h0 : HasFDerivAt (fun y : R3 ↦ p0L y) p0L p.1 := p0L.hasFDerivAt
      have h2 : HasFDerivAt (fun y : R3 ↦ p2L y) p2L p.1 := p2L.hasFDerivAt
      have hinv := (hasFDerivAt_inv (x := p2L p.1) hz).comp p.1 h2
      have hsq := ((HasFDerivAt.fun_mul h0 hinv).pow 2).const_add (1 : ℝ)
      have hfun : (fun y : R3 ↦ 1 + (y 0 / y 2) ^ 2) =
          fun x : R3 ↦ 1 + (p0L x * ((fun t : ℝ ↦ t⁻¹) ∘ p2L) x) ^ 2 := by
        funext y; simp [div_eq_mul_inv, p0L, p2L]
      rw [hfun]
      refine hsq.congr_fderiv ?_
      ext v
      simp only [p0L, p2L, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, sub_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, Nat.reduceSub, pow_one, Function.comp_apply]
      change 2 * (p.1 0 * (p.1 2)⁻¹) * (p.1 0 * (v 2 * -(p.1 2 ^ 2)⁻¹) + (p.1 2)⁻¹ * v 0) =
        2 * (p.1 0 / p.1 2) / p.1 2 ^ 2 * (p.1 2 * v 0 - p.1 0 * v 2)
      field_simp [hz]
      ring
    let fAmb : R3 → R3 := fun y ↦ (1 + (y 0 / y 2) ^ 2) • y
    have hfAmb_at : HasFDerivAt fAmb
        (φ p • ContinuousLinearMap.id ℝ R3 +
          ((2 * (p.1 0 / p.1 2) / p.1 2 ^ 2) •
            (p.1 2 • (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ) -
              p.1 0 • (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ))).smulRight p.1) p.1 :=
      hφAt.smul (hasFDerivAt_id p.1)
    have hτAmb_eq : (τAmb : R3 → R3) = fAmb := rfl
    have hτAmb_diff : DifferentiableAt ℝ (τAmb : R3 → R3) p.1 := by
      rw [hτAmb_eq]; exact hfAmb_at.differentiableAt
    have hτAmb_mdiff : MDiffAt (T% τAmb) p.1 :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hτAmb_diff
    have hres : (gAmb.restrictOpenTangentSpace example3DOpen).IsLeviCivitaConnection cov := by
      rw [hg_amb]; exact hcov
    have htr :=
      ContMDiffNondegenerateMetric.IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback
        (g := gAmb) (U := example3DOpen) (cov := covAmb) (covU := cov) hres hcovAmb
        hτAmb_mdiff u
    rw [← hτ_eq] at htr
    have hAmb := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
      (V := τAmb) hτAmb_diff
      (tangentSpaceCastModel I3 p.1 (tangentSpaceOpenEquiv (I := I3) p u))
    have hf_τAmb : fderiv ℝ (τAmb : R3 → R3) p.1 =
        (φ p • ContinuousLinearMap.id ℝ R3 +
          ((2 * (p.1 0 / p.1 2) / p.1 2 ^ 2) •
            (p.1 2 • (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ) -
              p.1 0 • (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ))).smulRight p.1) := by
      rw [hτAmb_eq]; exact hfAmb_at.fderiv
    rw [hf_τAmb] at hAmb
    have hL : tangentSpaceCastModel I3 p.1 (tangentSpaceOpenEquiv (I := I3) p (cov τ p u)) =
        tangentSpaceCastModel I3 p (cov τ p u) :=
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply p (cov τ p u)
    have hR : tangentSpaceCastModel I3 p.1 (tangentSpaceOpenEquiv (I := I3) p u) =
        tangentSpaceCastModel I3 p u :=
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply p u
    have hcomb := (congrArg (tangentSpaceCastModel I3 p.1) htr).trans hAmb
    rw [hL, hR] at hcomb
    apply (tangentSpaceCastModel I3 p).injective
    rw [hcomb]
    simp only [map_add, map_smul, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, τ, α]
    change φ p • tangentSpaceCastModel I3 p u +
        (2 * (p.1 0 / p.1 2) / p.1 2 ^ 2 *
          (p.1 2 * (tangentSpaceCastModel I3 p u) 0 -
            p.1 0 * (tangentSpaceCastModel I3 p u) 2)) • p.1 =
      φ p • tangentSpaceCastModel I3 p u +
        (2 * (p.1 0 / p.1 2) / (φ p * p.1 2 ^ 2) *
          (p.1 2 * (tangentSpaceCastModel I3 p u) 0 -
            p.1 0 * (tangentSpaceCastModel I3 p u) 2)) • (φ p • p.1)
    have hscal :
        (2 * (p.1 0 / p.1 2) / p.1 2 ^ 2 *
            (p.1 2 * (tangentSpaceCastModel I3 p u) 0 -
              p.1 0 * (tangentSpaceCastModel I3 p u) 2)) =
          (2 * (p.1 0 / p.1 2) / (φ p * p.1 2 ^ 2) *
            (p.1 2 * (tangentSpaceCastModel I3 p u) 0 -
              p.1 0 * (tangentSpaceCastModel I3 p u) 2)) * φ p := by
      have hφ0 : φ p ≠ 0 := (hφ_pos p).ne'
      field_simp [hφ0]
    rw [hscal, smul_smul]
  · simp only [α, τ, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul]
    change _ * (_ * (φ p * p.1 0) - _ * (φ p * p.1 2)) = 0
    ring

/-- **Indefinite-signature (Lorentzian) conformal Yamabe soliton witness**: on `example3DOpen`
equipped with the indefinite Minkowski 3-metric `minkowskiMetric3` (signature `(1, 1, -1)`), the
radial vector field `τ(p) = p` is concurrent (`IsConcurrent`) and solves
`IsConformalYamabeSoliton` with `λ = 0` and `p = 4/3`, satisfying `corollary_3_2_concurrent`. -/
theorem minkowski3_concurrent_soliton_witness :
    let g := minkowskiMetric3.restrictOpenTangentSpace example3DOpen
    let cov := g.leviCivitaConnection
    let τ : Π p : example3DOpen, TangentSpace I3 p :=
      fun p ↦ (tangentSpaceCastModel I3 p).symm p.1
    IsConcurrent cov τ ∧
      ∃ (_ : ContMDiffCovariantDerivative cov ∞),
        IsConformalYamabeSoliton g cov τ 0 (fun _ ↦ (4 / 3 : ℝ)) ∧
        SolitonConstClassification (0 : ℝ) fun p ↦
          g.scalarCurvature cov p - 1 +
            (1 / 2 : ℝ) * ((4 / 3 : ℝ) + 2 / (Module.finrank ℝ R3 : ℝ)) := by
  intro g cov τ
  let covAmb := CovariantDerivative.leviCivitaConnection I3 R3
  have hcompatAmb : minkowskiMetric3.IsMetricCompatible covAmb := by
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro x Y Z hY hZ v
    have hfY : DifferentiableAt ℝ Y x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
    have hfZ : DifferentiableAt ℝ Z x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
    have hd := (minkowskiBilin3CLM.isBoundedBilinearMap.hasFDerivAt (p := (Y x, Z x))).comp x
      (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
    have hY' := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (x := x) hfY v
    have hZ' := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (x := x) hfZ v
    have hY'' : covAmb Y x v = fderiv ℝ Y x v := hY'
    have hZ'' : covAmb Z x v = fderiv ℝ Z x v := hZ'
    have hfun : (fun y ↦ minkowskiMetric3 y (Y y) (Z y)) =
        (fun q : R3 × R3 ↦ minkowskiBilin3CLM q.1 q.2) ∘ fun y ↦ (Y y, Z y) := by
      funext y; simp only [TauCeti.Manifold.minkowskiMetric3_apply]; rfl
    rw [TauCeti.mvfderiv_eq_fderiv_apply, hfun, hd.fderiv,
      TauCeti.Manifold.minkowskiMetric3_apply, TauCeti.Manifold.minkowskiMetric3_apply,
      hY'', hZ'']
    change (minkowskiBilin3CLM.isBoundedBilinearMap.deriv (Y x, Z x))
        ((fderiv ℝ Y x) v, (fderiv ℝ Z x) v) = _
    rw [IsBoundedBilinearMap.deriv_apply, add_comm]
  have hcovAmb : minkowskiMetric3.IsLeviCivitaConnection covAmb :=
    ⟨hcompatAmb, CovariantDerivative.torsion_leviCivitaConnection_eq_zero I3⟩
  have hcov : g.IsLeviCivitaConnection cov := g.isLeviCivitaConnection_leviCivitaConnection
  have hinst : ContMDiffCovariantDerivative cov ∞ := hcov.contMDiffCovariantDerivative le_rfl
  let τAmb : Π y : R3, TangentSpace I3 y := fun y ↦ (tangentSpaceCastModel I3 y).symm y
  have hτAmb_smooth : CMDiff ∞ (T% τAmb) := by
    rw [contMDiff_vectorSpace_iff_contDiff]; exact contDiff_id
  have hτ_eq : τ = mpullback I3 I3 Subtype.val τAmb := by
    funext p
    rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val p, ContinuousLinearMap.inverse_equiv]
    apply (tangentSpaceOpenEquiv (I := I3) p).injective
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    rfl
  have hτ_smooth : CMDiff ∞ (T% τ) := by
    rw [hτ_eq]
    refine hτAmb_smooth.mpullback_vectorField contMDiff_subtype_val (fun p ↦ ?_) le_rfl
    rw [TauCeti.Manifold.mfderiv_subtype_val p]
    exact ContinuousLinearMap.isInvertible_equiv
  have hconc : IsConcurrent cov τ := by
    refine ⟨fun p hp ↦ ?_, fun p u ↦ ?_⟩
    · have h2 := congrArg (fun v ↦ (tangentSpaceCastModel I3 p v) 2) hp
      simp only [τ, ContinuousLinearEquiv.apply_symm_apply, map_zero, PiLp.zero_apply] at h2
      exact p.2 h2
    · have htr :=
        ContMDiffNondegenerateMetric.IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback
          (g := minkowskiMetric3) (U := example3DOpen) (cov := covAmb) (covU := cov)
          hcov hcovAmb ((hτAmb_smooth.mdifferentiable (by simp)) p.1) u
      rw [← hτ_eq] at htr
      have hAmb : covAmb τAmb p.1 (tangentSpaceOpenEquiv (I := I3) p u) =
          tangentSpaceOpenEquiv (I := I3) p u := by
        have h := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
          (V := τAmb) (differentiableAt_id (x := p.1))
          (tangentSpaceCastModel I3 p.1 (tangentSpaceOpenEquiv (I := I3) p u))
        have hid : (τAmb : R3 → R3) = fun x ↦ x := rfl
        simp only [hid, fderiv_fun_id, ContinuousLinearMap.id_apply,
          ContinuousLinearEquiv.symm_apply_apply] at h
        exact (tangentSpaceCastModel I3 p.1).injective h
      rw [hAmb] at htr
      simp only [one_smul, Pi.zero_apply, zero_apply, zero_smul, add_zero]
      exact (tangentSpaceOpenEquiv (I := I3) p).injective htr
  have hsc : ∀ p : example3DOpen, g.scalarCurvature cov p = 0 := by
    intro p
    have hcurv : cov.curvatureTensor p = 0 := by
      ext u v w
      have hcov_mp (W : Π y : R3, TangentSpace I3 y) (hW : CMDiff ∞ (T% W))
          (q : example3DOpen) (z : TangentSpace I3 q) :
          tangentSpaceOpenEquiv (I := I3) q (cov (mpullback I3 I3 Subtype.val W) q z) =
            covAmb W q.1 (tangentSpaceOpenEquiv (I := I3) q z) :=
        ContMDiffNondegenerateMetric.IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback
          minkowskiMetric3 hcov hcovAmb ((hW.mdifferentiable (by simp)) q.1) z
      let Uf : Π y : R3, TangentSpace I3 y :=
        fun _ ↦ tangentSpaceCastModel I3 p.1 (tangentSpaceOpenEquiv (I := I3) p u)
      let Vf : Π y : R3, TangentSpace I3 y :=
        fun _ ↦ tangentSpaceCastModel I3 p.1 (tangentSpaceOpenEquiv (I := I3) p v)
      let Wf : Π y : R3, TangentSpace I3 y :=
        fun _ ↦ tangentSpaceCastModel I3 p.1 (tangentSpaceOpenEquiv (I := I3) p w)
      have hUf : CMDiff ∞ (T% Uf) := (contMDiff_vectorSpace_iff_contDiff).2 contDiff_const
      have hVf : CMDiff ∞ (T% Vf) := (contMDiff_vectorSpace_iff_contDiff).2 contDiff_const
      have hWf : CMDiff ∞ (T% Wf) := (contMDiff_vectorSpace_iff_contDiff).2 contDiff_const
      have hUpb : mpullback I3 I3 Subtype.val Uf p = u := by
        apply (tangentSpaceOpenEquiv (I := I3) p).injective
        rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val p,
          ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply]
        rfl
      have hVpb : mpullback I3 I3 Subtype.val Vf p = v := by
        apply (tangentSpaceOpenEquiv (I := I3) p).injective
        rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val p,
          ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply]
        rfl
      have hWpb : mpullback I3 I3 Subtype.val Wf p = w := by
        apply (tangentSpaceOpenEquiv (I := I3) p).injective
        rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val p,
          ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply]
        rfl
      have hzero_cov (Z : Π y : R3, TangentSpace I3 y) (hconst : ∀ y, Z y = Z p.1) :
          covAmb Z = 0 := by
        funext y
        have hZ' : Z = fun _ ↦ Z p.1 := funext hconst
        rw [hZ']
        exact TauCeti.Manifold.leviCivitaConnection_const_model_space _ y
      have hcov_zero (q : example3DOpen) (z : TangentSpace I3 q) :
          cov (mpullback I3 I3 Subtype.val Wf) q z = 0 := by
        apply (tangentSpaceOpenEquiv (I := I3) q).injective
        rw [hcov_mp Wf hWf q z, hzero_cov Wf (fun _ ↦ rfl), Pi.zero_apply, zero_apply, map_zero]
      have h1 : cov (fun q ↦ cov (mpullback I3 I3 Subtype.val Wf) q
          (mpullback I3 I3 Subtype.val Vf q)) p (mpullback I3 I3 Subtype.val Uf p) = 0 := by
        have hinner : (fun q : example3DOpen ↦ cov (mpullback I3 I3 Subtype.val Wf) q
            (mpullback I3 I3 Subtype.val Vf q)) = 0 :=
          funext fun q ↦ hcov_zero q _
        rw [hinner, cov.zero]; rfl
      have h2 : cov (fun q ↦ cov (mpullback I3 I3 Subtype.val Wf) q
          (mpullback I3 I3 Subtype.val Uf q)) p (mpullback I3 I3 Subtype.val Vf p) = 0 := by
        have hinner : (fun q : example3DOpen ↦ cov (mpullback I3 I3 Subtype.val Wf) q
            (mpullback I3 I3 Subtype.val Uf q)) = 0 :=
          funext fun q ↦ hcov_zero q _
        rw [hinner, cov.zero]; rfl
      have h3 : cov (mpullback I3 I3 Subtype.val Wf) p
          (mlieBracket I3 (mpullback I3 I3 Subtype.val Uf)
            (mpullback I3 I3 Subtype.val Vf) p) = 0 :=
        hcov_zero p _
      rw [← hUpb, ← hVpb, ← hWpb,
        cov.curvatureTensor_apply p (hUf.mpullback_vectorField contMDiff_subtype_val
          (fun q ↦ by
            rw [TauCeti.Manifold.mfderiv_subtype_val q]
            exact ContinuousLinearMap.isInvertible_equiv) le_rfl)
          (hVf.mpullback_vectorField contMDiff_subtype_val
            (fun q ↦ by
              rw [TauCeti.Manifold.mfderiv_subtype_val q]
              exact ContinuousLinearMap.isInvertible_equiv) le_rfl)
          (hWf.mpullback_vectorField contMDiff_subtype_val
            (fun q ↦ by
              rw [TauCeti.Manifold.mfderiv_subtype_val q]
              exact ContinuousLinearMap.isInvertible_equiv) le_rfl),
        CovariantDerivative.curvatureOperator_apply, h1, h2, h3, sub_zero, sub_zero]
      rfl
    exact g.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero cov p hcurv
  have hsol : IsConformalYamabeSoliton g cov τ 0 (fun _ ↦ (4 / 3 : ℝ)) := by
    refine ⟨hτ_smooth, fun p u v ↦ ?_⟩
    rw [g.lieDerivMetric_apply, hconc.cov_eq p u, hconc.cov_eq p v, hsc p]
    simp only [one_smul, Pi.zero_apply, zero_apply, zero_smul, add_zero]
    have hdim : (Module.finrank ℝ R3 : ℝ) = 3 := by simp
    rw [hdim, g.apply_comm p u v]
    ring
  exact ⟨hconc, hinst, hsol, corollary_3_2_concurrent hsol hconc⟩

/-! ### 4. Compatibility Bridges to `PaperLib` Structures -/

section CompatibilityBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On a smooth Riemannian manifold, `semiSymmetricMetricConn` coincides with
`CovariantDerivative.semiSymmetricMetricConnection` from
`PaperLib.Geometry.Riemannian.SemiSymmetricConnection`. -/
theorem semiSymmetricMetricConn_ofRiemannianBundle
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (ρ : Π x : M, TangentSpace I x) :
    semiSymmetricMetricConn (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
        (CovariantDerivative.leviCivitaConnection I M) ρ =
      CovariantDerivative.semiSymmetricMetricConnection I M ρ := by
  ext Y x v
  simp [semiSymmetricMetricConn_apply,
    CovariantDerivative.semiSymmetricMetricConnection_apply,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]

/-- For a smooth nowhere-vanishing vector field `v` on `(M, g)`, `IsConcircular` from `Section 2`
agrees with `TauCeti.Manifold.IsConcircularVectorField` from
`PaperLib.Geometry.RobertsonWalker.Concircular`. -/
theorem isConcircularVectorField_iff_isConcircular
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {v : Π x : M, TangentSpace I x} (hv_nz : ∀ x : M, v x ≠ 0) (μ : M → ℝ) :
    TauCeti.Manifold.IsConcircularVectorField g v μ ↔
      CMDiff ∞ (T% v) ∧ IsConcircular g.leviCivitaConnection v μ := by
  rw [TauCeti.Manifold.isConcircularVectorField_iff, isConcircular_iff]
  exact ⟨fun ⟨hs, hc⟩ ↦ ⟨hs, hv_nz, hc⟩, fun ⟨hs, _, hc⟩ ↦ ⟨hs, hc⟩⟩

end CompatibilityBridges

end Papers.arxiv_2105_13885

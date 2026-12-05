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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Shared Definitions for the FLRW Massless Relativistic BGK Formalization

Foundational definitions, coordinate basis, FLRW metric and four-momentum maps, isotropy
predicate, Landau–Lifshitz four-velocity, FLRW scale factor, and particle statistics selector for
Byung-Hoon Hwang, Ho Lee, and Seok-Bae Yun, *Relativistic BGK model for massless particles in the
FLRW spacetime* (`arXiv:2104.13405v1`), inside `namespace Papers.arxiv_2104_13405`.
-/

public section

namespace Papers.arxiv_2104_13405

open MeasureTheory
open scoped Matrix

private theorem zero_ne_succ (i : Fin 3) : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm

private theorem succ_ne_succ {i j : Fin 3} (h : i ≠ j) :
    i.succ ≠ j.succ := fun e ↦ h (Fin.succ_inj.mp e)

/-- The singleton `{0}` in `EuclideanSpace ℝ (Fin 3)` has zero Lebesgue measure, so `v ≠ 0`
holds almost everywhere. -/
theorem ae_ne_zero_three : ∀ᵐ v : EuclideanSpace ℝ (Fin 3) ∂volume, v ≠ 0 := by
  have h0 :
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) {(0 : EuclideanSpace ℝ (Fin 3))} = 0 := by
    have hsub : {(0 : EuclideanSpace ℝ (Fin 3))} =
        ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) := by
      ext v; simp
    rw [hsub]
    exact MeasureTheory.Measure.addHaar_submodule volume ⊥ (by simp)
  rw [ae_iff]
  convert h0 using 2
  ext v; simp

/-- Relativistic particle statistics selector for the Anderson–Witting Jüttner equilibrium. -/
inductive RelativisticStatistics : Type
  | maxwellBoltzmann
  | boseEinstein
  deriving DecidableEq

/-- Canonical orthonormal coordinate basis of `EuclideanSpace ℝ (Fin 4)` (`0` time,
`1..3` space). -/
@[expose]
noncomputable def stdBasis4 : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

/-- Definitional unfolding of `stdBasis4`. -/
theorem stdBasis4_def : stdBasis4 = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := rfl

/-- Evaluation of `stdBasis4` on coordinate indices. -/
@[simp, grind =]
theorem stdBasis4_apply (α : Fin 4) : stdBasis4 α = EuclideanSpace.single α 1 := by
  simp [stdBasis4]

/-- Coordinate representation of a 4-vector in `stdBasis4`. -/
@[simp, grind =]
theorem stdBasis4_repr_apply (v : EuclideanSpace ℝ (Fin 4)) (α : Fin 4) :
    stdBasis4.repr v α = v α := rfl

/-- The covariant FLRW metric matrix `η_{αβ} = \mathrm{diag}(-1, R², R², R²)`. -/
@[expose]
def flrwMetricMatrix (R : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (Fin.cons (-1 : ℝ) (fun _ : Fin 3 ↦ R ^ 2))

/-- Definitional unfolding of `flrwMetricMatrix`. -/
theorem flrwMetricMatrix_def (R : ℝ) :
    flrwMetricMatrix R = Matrix.diagonal (Fin.cons (-1 : ℝ) (fun _ : Fin 3 ↦ R ^ 2)) := rfl

/-- Time-time entry `η_{00} = -1` of `flrwMetricMatrix`. -/
@[simp, grind =]
theorem flrwMetricMatrix_zero_zero (R : ℝ) : flrwMetricMatrix R 0 0 = -1 := by
  simp [flrwMetricMatrix]

/-- Spatial diagonal entry `η_{ii} = R²` of `flrwMetricMatrix`. -/
@[simp, grind =]
theorem flrwMetricMatrix_succ_succ (R : ℝ) (i : Fin 3) :
    flrwMetricMatrix R i.succ i.succ = R ^ 2 := by simp [flrwMetricMatrix]

/-- Off-diagonal entries of `flrwMetricMatrix` vanish. -/
@[simp, grind =]
theorem flrwMetricMatrix_apply_ne (R : ℝ) {α β : Fin 4} (h : α ≠ β) :
    flrwMetricMatrix R α β = 0 := by simp [flrwMetricMatrix, h]

/-- Symmetry of `flrwMetricMatrix`. -/
@[simp]
theorem flrwMetricMatrix_transpose (R : ℝ) : (flrwMetricMatrix R)ᵀ = flrwMetricMatrix R := by
  simp [flrwMetricMatrix]

/-- The inverse FLRW metric matrix `η^{αβ} = \mathrm{diag}(-1, R⁻², R⁻², R⁻²)`. -/
@[expose]
noncomputable def flrwInvMetricMatrix (R : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (Fin.cons (-1 : ℝ) (fun _ : Fin 3 ↦ (R ^ 2)⁻¹))

/-- Definitional unfolding of `flrwInvMetricMatrix`. -/
theorem flrwInvMetricMatrix_def (R : ℝ) :
    flrwInvMetricMatrix R = Matrix.diagonal (Fin.cons (-1 : ℝ) (fun _ : Fin 3 ↦ (R ^ 2)⁻¹)) := rfl

/-- Time-time entry `η^{00} = -1` of `flrwInvMetricMatrix`. -/
@[simp, grind =]
theorem flrwInvMetricMatrix_zero_zero (R : ℝ) : flrwInvMetricMatrix R 0 0 = -1 := by
  simp [flrwInvMetricMatrix]

/-- Spatial diagonal entry `η^{ii} = (R²)⁻¹` of `flrwInvMetricMatrix`. -/
@[simp, grind =]
theorem flrwInvMetricMatrix_succ_succ (R : ℝ) (i : Fin 3) :
    flrwInvMetricMatrix R i.succ i.succ = (R ^ 2)⁻¹ := by simp [flrwInvMetricMatrix]

/-- Off-diagonal entries of `flrwInvMetricMatrix` vanish. -/
@[simp, grind =]
theorem flrwInvMetricMatrix_apply_ne (R : ℝ) {α β : Fin 4} (h : α ≠ β) :
    flrwInvMetricMatrix R α β = 0 := by simp [flrwInvMetricMatrix, h]

/-- Symmetry of `flrwInvMetricMatrix`. -/
@[simp]
theorem flrwInvMetricMatrix_transpose (R : ℝ) :
    (flrwInvMetricMatrix R)ᵀ = flrwInvMetricMatrix R := by simp [flrwInvMetricMatrix]

/-- The FLRW metric tensor field on `EuclideanSpace ℝ (Fin 4)` induced by scale factor `R : ℝ → ℝ`:
`g_x(u, v) = - u₀ v₀ + R(x₀)² ∑_{i=1}^3 u_i v_i`. -/
@[expose]
noncomputable def flrwMetric (R : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  -((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))) +
    (R (x 0) ^ 2) • ∑ i : Fin 3,
      (EuclideanSpace.proj (𝕜 := ℝ) i.succ).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i.succ)

/-- Definitional unfolding of `flrwMetric`. -/
theorem flrwMetric_def (R : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    flrwMetric R x =
      -((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))) +
        (R (x 0) ^ 2) • ∑ i : Fin 3,
          (EuclideanSpace.proj (𝕜 := ℝ) i.succ).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) i.succ) := rfl

/-- Evaluation of the FLRW metric tensor field `flrwMetric`. -/
@[simp, grind =]
theorem flrwMetric_apply (R : ℝ → ℝ) (x u v : EuclideanSpace ℝ (Fin 4)) :
    flrwMetric R x u v = -(u 0 * v 0) + R (x 0) ^ 2 * ∑ i : Fin 3, u i.succ * v i.succ := by
  simp [flrwMetric, Finset.mul_sum, smul_eq_mul]

/-- Massless contravariant four-momentum `p^α = (R |p|, p)` on the FLRW light cone. -/
@[expose]
noncomputable def contravariantFourMomentum (R : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Fin.cons (R * ‖p‖) (fun i : Fin 3 ↦ p i))

/-- Definitional unfolding of `contravariantFourMomentum`. -/
theorem contravariantFourMomentum_def (R : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    contravariantFourMomentum R p = WithLp.toLp 2 (Fin.cons (R * ‖p‖) (fun i : Fin 3 ↦ p i)) :=
  rfl

/-- Temporal component `p^0 = R |p|` of `contravariantFourMomentum`. -/
@[simp, grind =]
theorem contravariantFourMomentum_zero (R : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    contravariantFourMomentum R p 0 = R * ‖p‖ := rfl

/-- Spatial components `p^i` of `contravariantFourMomentum`. -/
@[simp, grind =]
theorem contravariantFourMomentum_succ (R : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    contravariantFourMomentum R p i.succ = p i := rfl

/-- Covariant four-momentum `v_α = η_{αβ} p^β` via metric lowering. -/
@[expose]
noncomputable def covariantFourMomentumOfContra (R : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    (fun α : Fin 4 ↦ ∑ β : Fin 4, flrwMetricMatrix R α β * contravariantFourMomentum R p β)

/-- Definitional unfolding of `covariantFourMomentumOfContra`. -/
theorem covariantFourMomentumOfContra_def (R : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    covariantFourMomentumOfContra R p =
      WithLp.toLp 2 (fun α : Fin 4 ↦
        ∑ β : Fin 4, flrwMetricMatrix R α β * contravariantFourMomentum R p β) := rfl

/-- Temporal component `v_0 = -(R |p|)` of metric-lowered four-momentum. -/
@[simp, grind =]
theorem covariantFourMomentumOfContra_zero (R : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    covariantFourMomentumOfContra R p 0 = -(R * ‖p‖) := by
  change (∑ β : Fin 4, flrwMetricMatrix R 0 β * contravariantFourMomentum R p β) = -(R * ‖p‖)
  rw [Fin.sum_univ_succ]; simp [zero_ne_succ]

/-- Spatial components `v_i = R² p^i` of metric-lowered four-momentum. -/
@[simp, grind =]
theorem covariantFourMomentumOfContra_succ (R : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    covariantFourMomentumOfContra R p i.succ = R ^ 2 * p i := by
  change (∑ β : Fin 4, flrwMetricMatrix R i.succ β * contravariantFourMomentum R p β) = R ^ 2 * p i
  rw [Fin.sum_univ_succ]
  simp only [flrwMetricMatrix_apply_ne _ (Fin.succ_ne_zero i), zero_mul, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; rw [flrwMetricMatrix_apply_ne _ (succ_ne_succ hj.symm), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Massless covariant four-momentum `v_α = (-R⁻¹ |v|, v)` in covariant 3-momentum `v`. -/
@[expose]
noncomputable def covariantFourMomentum (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Fin.cons (-R⁻¹ * ‖v‖) (fun i : Fin 3 ↦ v i))

/-- Definitional unfolding of `covariantFourMomentum`. -/
theorem covariantFourMomentum_def (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    covariantFourMomentum R v = WithLp.toLp 2 (Fin.cons (-R⁻¹ * ‖v‖) (fun i : Fin 3 ↦ v i)) := rfl

/-- Temporal component `v_0 = -R⁻¹ |v|` of `covariantFourMomentum`. -/
@[simp, grind =]
theorem covariantFourMomentum_zero (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    covariantFourMomentum R v 0 = -R⁻¹ * ‖v‖ := rfl

/-- Spatial components `v_i` of `covariantFourMomentum`. -/
@[simp, grind =]
theorem covariantFourMomentum_succ (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    covariantFourMomentum R v i.succ = v i := rfl

/-- A distribution `f : EuclideanSpace ℝ (Fin 3) → ℝ` is isotropic if it is invariant under all
linear isometries of `EuclideanSpace ℝ (Fin 3)`. -/
def IsIsotropicDist (f : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), ∀ p, f (U p) = f p

/-- Characterization of `IsIsotropicDist`. -/
@[simp, grind =]
theorem isIsotropicDist_iff (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsIsotropicDist f ↔
      ∀ U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), ∀ p, f (U p) = f p :=
  Iff.rfl

/-- Any radial function `p ↦ g ‖p‖` is isotropic. -/
theorem IsIsotropicDist.of_radial (g : ℝ → ℝ) : IsIsotropicDist (fun p ↦ g ‖p‖) :=
  fun U p ↦ by simp [U.norm_map]

/-- An isotropic distribution is even: `f (-p) = f p`. -/
theorem IsIsotropicDist.neg_eq {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : IsIsotropicDist f)
    (p : EuclideanSpace ℝ (Fin 3)) : f (-p) = f p := hf (LinearIsometryEquiv.neg ℝ) p

/-- The Landau–Lifshitz four-velocity `U^α = (1, 0, 0, 0)` in the comoving frame. -/
@[expose]
noncomputable def landauLifshitzVelocity : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1

/-- Definitional unfolding of `landauLifshitzVelocity`. -/
theorem landauLifshitzVelocity_def : landauLifshitzVelocity = EuclideanSpace.single 0 1 := rfl

/-- Temporal component `U^0 = 1` of `landauLifshitzVelocity`. -/
@[simp, grind =]
theorem landauLifshitzVelocity_zero : landauLifshitzVelocity 0 = 1 := by
  simp [landauLifshitzVelocity]

/-- Spatial components `U^i = 0` of `landauLifshitzVelocity`. -/
@[simp, grind =]
theorem landauLifshitzVelocity_succ (i : Fin 3) : landauLifshitzVelocity i.succ = 0 := by
  simp [landauLifshitzVelocity, Fin.succ_ne_zero]

/-- The flat radiation-dominated FLRW scale factor `R(t) = C √(t + t₀)`. -/
@[expose]
noncomputable def flrwScaleFactor (C t₀ t : ℝ) : ℝ := C * Real.sqrt (t + t₀)

/-- Function-level definitional unfolding of `flrwScaleFactor`. -/
theorem flrwScaleFactor_def (C t₀ : ℝ) :
    flrwScaleFactor C t₀ = fun t ↦ C * Real.sqrt (t + t₀) := rfl

/-- Pointwise evaluation of `flrwScaleFactor`. -/
@[simp, grind =]
theorem flrwScaleFactor_apply (C t₀ t : ℝ) :
    flrwScaleFactor C t₀ t = C * Real.sqrt (t + t₀) := rfl

end Papers.arxiv_2104_13405

end

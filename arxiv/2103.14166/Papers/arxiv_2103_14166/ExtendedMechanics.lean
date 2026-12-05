module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taeyoung Lee, Molei Tao, Melvin Leok,
   "Variational Symplectic Accelerated Optimization on Lie Groups", arXiv:2103.14166,
   https://arxiv.org/abs/2103.14166. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MetricLieGroup.LeftTrivialization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.Geometry.Lie.RightInvariantVectorField

/-!
# Left-Trivialized Lie Group Mechanics and Extended Action Functional

Formalization of the Lie-group mechanical preliminaries and extended-path action definitions in
Section II of Taeyoung Lee, Molei Tao, and Melvin Leok, *Variational Symplectic Accelerated
Optimization on Lie Groups* (`arXiv:2103.14166v1`, `CDC21.1.tex`,
lines 113–167).

## Main declarations

* `Papers.«arxiv-2103.14166».IsKinematicsCurve`, `leftTrivializedDiff`, `IsInertiaOperator`,
  `dualAd`, `dualInfAd`, `inertiaLeftInvariantMetric`: left-trivialized kinematics, differentials,
  coadjoint operators, and left-invariant Riemannian inertia metrics on Lie groups.
* `Papers.«arxiv-2103.14166».associatedCurve`, `extendedAction`, `extendedPathAction`,
  `extendedPathAction_eq_of_associatedCurve_eqOn`: extended paths, associated curves, and
  reparameterization invariance of the extended action integral.
* `Papers.«arxiv-2103.14166».legendreTransform`, `legendreTransform_inertia_quad`,
  `lieAlgCurveDeriv`, `dualCurveModel`, `dualCurveDeriv`, `dualCurveDeriv_smul_clm`: fiber
  derivatives (Legendre transform) and time derivatives of Lie-algebra and dual-space curves.

## Source correspondence

In `CDC21.1.tex` (`arXiv:2103.14166v1`):
* `\label{eqn:g_dot}` and lines 119–135: `IsKinematicsCurve`, `leftTrivializedDiff`,
  `IsInertiaOperator`, `dualAd`, `dualInfAd`, `inertiaLeftInvariantMetric`.
* `\label{eqn:ac}`, `\label{eqn:AI}`, and lines 138–166: `associatedCurve`, `extendedAction`,
  `extendedPathAction`, `extendedPathAction_eq_of_associatedCurve_eqOn`, `legendreTransform`,
  `lieAlgCurveDeriv`, `dualCurveDeriv`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_14166

open Bundle Function Filter Manifold MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff Interval Manifold Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Left-Trivialized Kinematics, Differential, Coadjoint Operators, and Inertia Metric -/

section LieGroupPreliminaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

local instance instLieGroupOne [LieGroup I ∞ G] : LieGroup I 1 G :=
  LieGroup.of_le (m := 1) (n := ∞) (by norm_num)

local instance instLieGroupThree [LieGroup I ∞ G] : LieGroup I 3 G :=
  LieGroup.of_le (m := 3) (n := ∞) (by norm_num)

variable (I G) in
/-- Canonical topological linear equivalence identifying `GroupLieAlgebra I G` with its normed
model space `E`, enabling metric-independent Fréchet and time differentiation without creating
`NormedAddCommGroup` diamonds on `TangentSpace`. -/
def lieAlgEquivModel : GroupLieAlgebra I G ≃L[ℝ] E :=
  ContinuousLinearEquiv.refl ℝ E

theorem lieAlgEquivModel_symm_apply_lieAlgEquivModel (ξ : GroupLieAlgebra I G) :
    (lieAlgEquivModel I G).symm (lieAlgEquivModel I G ξ) = ξ :=
  (lieAlgEquivModel I G).symm_apply_apply ξ

theorem lieAlgEquivModel_apply_symm (v : E) :
    lieAlgEquivModel I G ((lieAlgEquivModel I G).symm v) = v :=
  (lieAlgEquivModel I G).apply_symm_apply v

variable (I) in
/-- Left-trivialized kinematics equation $\dot g(t) = g(t)\xi(t)$ on $S \subseteq \mathbb{R}$
(`\label{eqn:g_dot}`). -/
def IsKinematicsCurve (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, curveVelocity I g t = mulInvariantVectorField (ξ t) (g t)

theorem isKinematicsCurve_def (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G) (S : Set ℝ) :
    IsKinematicsCurve I g ξ S =
      (∀ t ∈ S, curveVelocity I g t = mulInvariantVectorField (ξ t) (g t)) := by rfl

@[simp]
theorem isKinematicsCurve_iff (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G) (S : Set ℝ) :
    IsKinematicsCurve I g ξ S ↔
      ∀ t ∈ S, curveVelocity I g t = mulInvariantVectorField (ξ t) (g t) := by rfl

theorem isKinematicsCurve_leftTrivializedVelocity [LieGroup I ∞ G] (g : ℝ → G) (S : Set ℝ) :
    IsKinematicsCurve I g (leftTrivializedVelocity I g) S :=
  fun t _ ↦ (mulInvariantVectorField_leftTrivializedVelocity (I := I) g t).symm

theorem IsKinematicsCurve.eq_leftTrivializedVelocity [LieGroup I ∞ G]
    {g : ℝ → G} {ξ : ℝ → GroupLieAlgebra I G} {S : Set ℝ}
    (h : IsKinematicsCurve I g ξ S) {t : ℝ} (ht : t ∈ S) :
    ξ t = leftTrivializedVelocity I g t := by
  rw [leftTrivializedVelocity_def, h t ht, TauCeti.mfderiv_inv_mul_mulInvariantVectorField]

theorem isKinematicsCurve_iff_eq_leftTrivializedVelocity [LieGroup I ∞ G]
    (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G) (S : Set ℝ) :
    IsKinematicsCurve I g ξ S ↔ ∀ t ∈ S, ξ t = leftTrivializedVelocity I g t :=
  ⟨fun h _ ht ↦ h.eq_leftTrivializedVelocity ht, fun h t ht ↦ by
    rw [h t ht]; exact isKinematicsCurve_leftTrivializedVelocity g S t ht⟩

variable (I) in
/-- Left-trivialized differential $\mathsf{T}_e^* \mathsf{L}_g (\mathbf{D}_g \varphi) \in
\mathfrak{g}^*$ of $\varphi : G \to \mathbb{R}$ at $g \in G$. -/
def leftTrivializedDiff (φ : G → ℝ) (g : G) : StrongDual ℝ (GroupLieAlgebra I G) :=
  (mfderiv I 𝓘(ℝ, ℝ) φ g).comp (mfderiv I I (g * ·) (1 : G))

theorem leftTrivializedDiff_def (φ : G → ℝ) (g : G) :
    leftTrivializedDiff I φ g = (mfderiv I 𝓘(ℝ, ℝ) φ g).comp (mfderiv I I (g * ·) (1 : G)) := by
  rfl

@[simp]
theorem leftTrivializedDiff_apply (φ : G → ℝ) (g : G) (η : GroupLieAlgebra I G) :
    leftTrivializedDiff I φ g η = mfderiv I 𝓘(ℝ, ℝ) φ g (mulInvariantVectorField η g) := by
  rw [leftTrivializedDiff, GroupLieAlgebra.mulInvariantVectorField_apply]; rfl

@[simp]
theorem leftTrivializedDiff_const (c : ℝ) (g : G) :
    leftTrivializedDiff I (fun _ : G ↦ c) g = 0 := by
  ext η; rw [leftTrivializedDiff_apply, zero_apply, mfderiv_const, zero_apply]; rfl

theorem leftTrivializedDiff_add {φ ψ : G → ℝ} {g : G}
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ g) (hψ : MDifferentiableAt I 𝓘(ℝ, ℝ) ψ g) :
    leftTrivializedDiff I (fun x ↦ φ x + ψ x) g =
      leftTrivializedDiff I φ g + leftTrivializedDiff I ψ g := by
  ext η; simp only [leftTrivializedDiff_apply, add_apply]
  exact DFunLike.congr_fun (hφ.hasMFDerivAt.add hψ.hasMFDerivAt).mfderiv
    (mulInvariantVectorField η g)

theorem leftTrivializedDiff_sub {φ ψ : G → ℝ} {g : G}
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ g) (hψ : MDifferentiableAt I 𝓘(ℝ, ℝ) ψ g) :
    leftTrivializedDiff I (fun x ↦ φ x - ψ x) g =
      leftTrivializedDiff I φ g - leftTrivializedDiff I ψ g := by
  ext η; simp only [leftTrivializedDiff_apply, sub_apply]
  exact DFunLike.congr_fun (hφ.hasMFDerivAt.sub hψ.hasMFDerivAt).mfderiv
    (mulInvariantVectorField η g)

theorem leftTrivializedDiff_neg (φ : G → ℝ) (g : G) :
    leftTrivializedDiff I (fun x ↦ -φ x) g = -leftTrivializedDiff I φ g := by
  ext η; simp only [leftTrivializedDiff_apply, neg_apply]
  by_cases hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ g
  · exact DFunLike.congr_fun hφ.hasMFDerivAt.neg.mfderiv (mulInvariantVectorField η g)
  · have hφ' : ¬MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x ↦ -φ x) g := fun h ↦ by
      have hneg := h.hasMFDerivAt.neg.mdifferentiableAt
      rw [show (-fun x ↦ -φ x) = φ from funext fun x ↦ neg_neg (φ x)] at hneg
      exact hφ hneg
    rw [mfderiv_zero_of_not_mdifferentiableAt hφ, mfderiv_zero_of_not_mdifferentiableAt hφ']
    change (0 : TangentSpace I g →L[ℝ] ℝ) (mulInvariantVectorField η g) =
      -((0 : TangentSpace I g →L[ℝ] ℝ) (mulInvariantVectorField η g))
    simp only [zero_apply, neg_zero]

theorem leftTrivializedDiff_const_mul (c : ℝ) {φ : G → ℝ} {g : G}
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ g) :
    leftTrivializedDiff I (fun x ↦ c * φ x) g = c • leftTrivializedDiff I φ g := by
  ext η; simp only [leftTrivializedDiff_apply, smul_apply]
  exact DFunLike.congr_fun (hφ.hasMFDerivAt.const_smul c).mfderiv (mulInvariantVectorField η g)

/-- Symmetry and strict positive-definiteness of an inertia operator
$\mathbf{J} : \mathfrak{g} \to \mathfrak{g}^*$ (`CDC21.1.tex` lines 130–133). -/
def IsInertiaOperator
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)) : Prop :=
  (∀ ξ ζ : GroupLieAlgebra I G, J ξ ζ = J ζ ξ) ∧
    (∀ ξ : GroupLieAlgebra I G, ξ ≠ 0 → 0 < J ξ ξ)

theorem isInertiaOperator_def
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)) :
    IsInertiaOperator J =
      ((∀ ξ ζ : GroupLieAlgebra I G, J ξ ζ = J ζ ξ) ∧
        (∀ ξ : GroupLieAlgebra I G, ξ ≠ 0 → 0 < J ξ ξ)) := by rfl

@[simp]
theorem isInertiaOperator_iff
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)) :
    IsInertiaOperator J ↔
      (∀ ξ ζ : GroupLieAlgebra I G, J ξ ζ = J ζ ξ) ∧
        (∀ ξ : GroupLieAlgebra I G, ξ ≠ 0 → 0 < J ξ ξ) := by rfl

theorem IsInertiaOperator.symm
    {J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)}
    (hJ : IsInertiaOperator J) (ξ ζ : GroupLieAlgebra I G) : J ξ ζ = J ζ ξ := hJ.1 ξ ζ

theorem IsInertiaOperator.pos
    {J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)}
    (hJ : IsInertiaOperator J) {ξ : GroupLieAlgebra I G} (hξ : ξ ≠ 0) : 0 < J ξ ξ := hJ.2 ξ hξ

theorem IsInertiaOperator.nonneg
    {J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)}
    (hJ : IsInertiaOperator J) (ξ : GroupLieAlgebra I G) : 0 ≤ J ξ ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [map_zero, le_refl]
  · exact (hJ.pos hξ).le

variable (I) in
/-- Dual group adjoint operator $\mathrm{Ad}_g^* : \mathfrak{g}^* \to \mathfrak{g}^*$ defined by
$\langle \mathrm{Ad}_g^* \mu, \eta \rangle = \langle \mu, \mathrm{Ad}_g \eta \rangle$. -/
def dualAd [LieGroup I ∞ G] (g : G)
    (μ : StrongDual ℝ (GroupLieAlgebra I G)) : StrongDual ℝ (GroupLieAlgebra I G) :=
  μ.comp (TauCeti.Lie.adjointContinuousLinearMap (I := I) g)

theorem dualAd_def [LieGroup I ∞ G] (g : G) (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    dualAd I g μ = μ.comp (TauCeti.Lie.adjointContinuousLinearMap (I := I) g) := by rfl

@[simp]
theorem dualAd_apply [LieGroup I ∞ G] (g : G)
    (μ : StrongDual ℝ (GroupLieAlgebra I G)) (η : GroupLieAlgebra I G) :
    dualAd I g μ η = μ (TauCeti.Lie.adjointContinuousLinearMap (I := I) g η) := by rfl

@[simp]
theorem dualAd_one [LieGroup I ∞ G] (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    dualAd I (1 : G) μ = μ := by
  ext η; simp only [dualAd_apply, TauCeti.Lie.adjointContinuousLinearMap_one,
    ContinuousLinearMap.id_apply]

theorem dualAd_mul [LieGroup I ∞ G] (g h : G) (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    dualAd I (g * h) μ = dualAd I h (dualAd I g μ) := by
  ext η; simp only [dualAd_apply, TauCeti.Lie.adjointContinuousLinearMap_mul,
    ContinuousLinearMap.comp_apply]

@[simp]
theorem dualAd_inv_apply_dualAd [LieGroup I ∞ G] (g : G)
    (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    dualAd I g⁻¹ (dualAd I g μ) = μ := by rw [← dualAd_mul, mul_inv_cancel, dualAd_one]

@[simp]
theorem dualAd_apply_dualAd_inv [LieGroup I ∞ G] (g : G)
    (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    dualAd I g (dualAd I g⁻¹ μ) = μ := by rw [← dualAd_mul, inv_mul_cancel, dualAd_one]

@[simp]
theorem dualAd_zero [LieGroup I ∞ G] (g : G) :
    dualAd I g (0 : StrongDual ℝ (GroupLieAlgebra I G)) = 0 := by
  ext η; simp only [dualAd_apply, zero_apply]

theorem dualAd_add [LieGroup I ∞ G] (g : G) (μ ν : StrongDual ℝ (GroupLieAlgebra I G)) :
    dualAd I g (μ + ν) = dualAd I g μ + dualAd I g ν := by
  ext η; simp only [dualAd_apply, add_apply]

theorem dualAd_sub [LieGroup I ∞ G] (g : G) (μ ν : StrongDual ℝ (GroupLieAlgebra I G)) :
    dualAd I g (μ - ν) = dualAd I g μ - dualAd I g ν := by
  ext η; simp only [dualAd_apply, sub_apply]

theorem dualAd_neg [LieGroup I ∞ G] (g : G) (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    dualAd I g (-μ) = -dualAd I g μ := by
  ext η; simp only [dualAd_apply, neg_apply]

theorem dualAd_smul [LieGroup I ∞ G] (g : G) (c : ℝ)
    (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    dualAd I g (c • μ) = c • dualAd I g μ := by
  ext η; simp only [dualAd_apply, smul_apply]

/-- Left-trivialized differential of $\varphi \circ \mathsf{L}_g$ at $f$ equals the
left-trivialized differential of $\varphi$ at $g f$. -/
theorem leftTrivializedDiff_comp_mul_left [LieGroup I ∞ G] {φ : G → ℝ} (g f : G)
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ (g * f)) :
    leftTrivializedDiff I (fun y ↦ φ (g * y)) f = leftTrivializedDiff I φ (g * f) := by
  ext η; simp only [leftTrivializedDiff_apply]
  have hmul : MDifferentiableAt I I (fun y ↦ g * y) f :=
    (contMDiffAt_mul_left (I := I) (n := 1)).mdifferentiableAt one_ne_zero
  change mfderiv I 𝓘(ℝ, ℝ) (φ ∘ fun y ↦ g * y) f (mulInvariantVectorField η f) = _
  rw [mfderiv_comp_apply f hφ hmul (mulInvariantVectorField η f),
    mfderiv_mul_left_mulInvariantVectorField]

/-- Left-trivialized differential of $\varphi \circ \mathsf{R}_f$ at $g$ equals
$\mathrm{Ad}_{f^{-1}}^*$ applied to the left-trivialized differential of $\varphi$ at $g f$. -/
theorem leftTrivializedDiff_comp_mul_right [LieGroup I ∞ G] {φ : G → ℝ} (g f : G)
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ (g * f)) :
    leftTrivializedDiff I (fun x ↦ φ (x * f)) g =
      dualAd I f⁻¹ (leftTrivializedDiff I φ (g * f)) := by
  ext η; simp only [leftTrivializedDiff_apply, dualAd_apply]
  have hmul : MDifferentiableAt I I (fun x ↦ x * f) g :=
    (contMDiffAt_mul_right (I := I) (n := 1)).mdifferentiableAt one_ne_zero
  change mfderiv I 𝓘(ℝ, ℝ) (φ ∘ fun x ↦ x * f) g (mulInvariantVectorField η g) = _
  rw [mfderiv_comp_apply g hφ hmul (mulInvariantVectorField η g),
    TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField]

end LieGroupPreliminaries

section FiniteDimLieGroupPreliminaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable (I) in
/-- Infinitesimal coadjoint operator $\mathrm{ad}_\xi^* : \mathfrak{g}^* \to \mathfrak{g}^*$
defined by $\langle \mathrm{ad}_\xi^* \mu, \eta \rangle = \langle \mu, [\xi, \eta] \rangle$. -/
def dualInfAd (ξ : GroupLieAlgebra I G)
    (μ : StrongDual ℝ (GroupLieAlgebra I G)) : StrongDual ℝ (GroupLieAlgebra I G) :=
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
    (lieAlgEquivModel I G).symm.toLinearEquiv.finiteDimensional
  μ.comp (LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (GroupLieAlgebra I G) ξ))

theorem dualInfAd_def (ξ : GroupLieAlgebra I G) (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    have : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
      (lieAlgEquivModel I G).symm.toLinearEquiv.finiteDimensional
    dualInfAd I ξ μ =
      μ.comp (LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (GroupLieAlgebra I G) ξ)) := by
  rfl

@[simp]
theorem dualInfAd_apply (ξ : GroupLieAlgebra I G)
    (μ : StrongDual ℝ (GroupLieAlgebra I G)) (η : GroupLieAlgebra I G) :
    dualInfAd I ξ μ η = μ ⁅ξ, η⁆ := by rfl

@[simp]
theorem dualInfAd_zero_left (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    dualInfAd I (0 : GroupLieAlgebra I G) μ = 0 := by ext η; simp

@[simp]
theorem dualInfAd_zero_right (ξ : GroupLieAlgebra I G) :
    dualInfAd I ξ (0 : StrongDual ℝ (GroupLieAlgebra I G)) = 0 := by ext η; simp

theorem dualInfAd_add_left (ξ₁ ξ₂ : GroupLieAlgebra I G)
    (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    dualInfAd I (ξ₁ + ξ₂) μ = dualInfAd I ξ₁ μ + dualInfAd I ξ₂ μ := by ext η; simp [add_lie]

theorem dualInfAd_add_right (ξ : GroupLieAlgebra I G)
    (μ₁ μ₂ : StrongDual ℝ (GroupLieAlgebra I G)) :
    dualInfAd I ξ (μ₁ + μ₂) = dualInfAd I ξ μ₁ + dualInfAd I ξ μ₂ := by ext η; simp

theorem dualInfAd_smul_left (c : ℝ) (ξ : GroupLieAlgebra I G)
    (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    dualInfAd I (c • ξ) μ = c • dualInfAd I ξ μ := by ext η; simp

theorem dualInfAd_smul_right (c : ℝ) (ξ : GroupLieAlgebra I G)
    (μ : StrongDual ℝ (GroupLieAlgebra I G)) :
    dualInfAd I ξ (c • μ) = c • dualInfAd I ξ μ := by ext η; simp

variable (I) in
/-- Smooth left-invariant Riemannian metric $\langle\!\langle \cdot, \cdot \rangle\!\rangle$ on $G$
induced by an inertia operator $\mathbf{J} : \mathfrak{g} \to \mathfrak{g}^*$ (`CDC21.1.tex`
lines 131–132). -/
def inertiaLeftInvariantMetric
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G))
    (hJ : IsInertiaOperator J) :
    ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x) :=
  TauCeti.leftInvariantMetric (I := I) (m := ∞) (n := ∞) (by simp) J hJ.symm
    (fun v hv ↦ hJ.pos hv)

@[simp]
theorem inertiaLeftInvariantMetric_inner_mulInvariantVectorField
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G))
    (hJ : IsInertiaOperator J) (x : G) (ξ ζ : GroupLieAlgebra I G) :
    (inertiaLeftInvariantMetric I J hJ).inner x
        (mulInvariantVectorField ξ x) (mulInvariantVectorField ζ x) = J ξ ζ := by
  rw [inertiaLeftInvariantMetric]
  exact TauCeti.leftInvariantMetric_inner_mulInvariantVectorField
    (I := I) (m := ∞) (n := ∞) (by simp) J hJ.symm (fun v hv ↦ hJ.pos hv) x ξ ζ

@[simp]
theorem inertiaLeftInvariantMetric_inner_one
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G))
    (hJ : IsInertiaOperator J) :
    (inertiaLeftInvariantMetric I J hJ).inner 1 = J := by
  rw [inertiaLeftInvariantMetric]
  exact TauCeti.leftInvariantMetric_inner_one
    (I := I) (m := ∞) (n := ∞) (by simp) J hJ.symm (fun v hv ↦ hJ.pos hv)

end FiniteDimLieGroupPreliminaries

/-! ### 2. Extended Paths, Associated Curves, Legendre Transform, and Curve Derivatives -/

section ContinuousExtendedDefs

/-- Associated curve $g(t) = c_g(c_t^{-1}(t))$ on $G$ for an extended path $(c_t, c_g)$ over
$[a_0, a_f]$ (`\label{eqn:ac}`). -/
def associatedCurve {G : Type*} (c_t : ℝ → ℝ) (c_g : ℝ → G) (a₀ a_f : ℝ) (t : ℝ) : G :=
  c_g (invFunOn c_t (Icc a₀ a_f) t)

theorem associatedCurve_def {G : Type*} (c_t : ℝ → ℝ) (c_g : ℝ → G) (a₀ a_f : ℝ) (t : ℝ) :
    associatedCurve c_t c_g a₀ a_f t = c_g (invFunOn c_t (Icc a₀ a_f) t) := by rfl

/-- Evaluating `associatedCurve` at $t = c_t(a)$ recovers $c_g(a)$ for any strictly monotone time
reparameterization on $[a_0, a_f]$. -/
theorem associatedCurve_comp_time {G : Type*} {c_t : ℝ → ℝ} (c_g : ℝ → G) {a₀ a_f : ℝ}
    (hmono : StrictMonoOn c_t (Icc a₀ a_f)) {a : ℝ} (ha : a ∈ Icc a₀ a_f) :
    associatedCurve c_t c_g a₀ a_f (c_t a) = c_g a := by
  rw [associatedCurve_def, hmono.injOn.leftInvOn_invFunOn ha]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

variable (I) in
/-- Action integral $\int_{t_0}^{t_f} L(t, g(t), \xi(t))\, dt$ evaluated along $g : \mathbb{R} \to
G$ with left-trivialized velocity $\xi(t) = g(t)^{-1}\dot g(t)$. -/
def extendedAction (L : ℝ → G → GroupLieAlgebra I G → ℝ) (t₀ t_f : ℝ) (g : ℝ → G) : ℝ :=
  ∫ t in t₀..t_f, L t (g t) (leftTrivializedVelocity I g t)

theorem extendedAction_def (L : ℝ → G → GroupLieAlgebra I G → ℝ) (t₀ t_f : ℝ) (g : ℝ → G) :
    extendedAction I L t₀ t_f g =
      ∫ t in t₀..t_f, L t (g t) (leftTrivializedVelocity I g t) := by rfl

variable (I) in
/-- Extended action integral $\mathfrak{G}(c_t, c_g) = \int_{c_t(a_0)}^{c_t(a_f)}
L(t, g(t), \xi(t))\, dt$ along $g(t) = c_g(c_t^{-1}(t))$ (`\label{eqn:AI}`). -/
def extendedPathAction (L : ℝ → G → GroupLieAlgebra I G → ℝ)
    (a₀ a_f : ℝ) (c_t : ℝ → ℝ) (c_g : ℝ → G) : ℝ :=
  extendedAction I L (c_t a₀) (c_t a_f) (associatedCurve c_t c_g a₀ a_f)

theorem extendedPathAction_def (L : ℝ → G → GroupLieAlgebra I G → ℝ)
    (a₀ a_f : ℝ) (c_t : ℝ → ℝ) (c_g : ℝ → G) :
    extendedPathAction I L a₀ a_f c_t c_g =
      extendedAction I L (c_t a₀) (c_t a_f) (associatedCurve c_t c_g a₀ a_f) := by rfl

/-- **Reparameterization invariance of the extended action integral** (`CDC21.1.tex` lines
154–156): two extended paths sharing time endpoints $t_0 \le t_f$ and the same associated curve on
$(t_0, t_f)$ have identical extended action values. -/
theorem extendedPathAction_eq_of_associatedCurve_eqOn
    (L : ℝ → G → GroupLieAlgebra I G → ℝ)
    {a₀₁ a_f₁ a₀₂ a_f₂ t₀ t_f : ℝ} {c_t₁ c_t₂ : ℝ → ℝ} {c_g₁ c_g₂ : ℝ → G}
    (ht₀₁ : c_t₁ a₀₁ = t₀) (htf₁ : c_t₁ a_f₁ = t_f)
    (ht₀₂ : c_t₂ a₀₂ = t₀) (htf₂ : c_t₂ a_f₂ = t_f) (ht : t₀ ≤ t_f)
    (heq : EqOn (associatedCurve c_t₁ c_g₁ a₀₁ a_f₁)
      (associatedCurve c_t₂ c_g₂ a₀₂ a_f₂) (Ioo t₀ t_f)) :
    extendedPathAction I L a₀₁ a_f₁ c_t₁ c_g₁ =
      extendedPathAction I L a₀₂ a_f₂ c_t₂ c_g₂ := by
  rw [extendedPathAction_def, extendedPathAction_def, ht₀₁, htf₁, ht₀₂, htf₂,
    extendedAction_def, extendedAction_def]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le ht]
  have hae : ∀ᵐ t ∂volume, t ∈ Ioc t₀ t_f → t ≠ t_f := by
    rw [ae_iff]
    refine measure_mono_null (fun t ht_in ↦ ?_) (measure_singleton t_f)
    simp only [mem_ofPred_eq, not_imp, Classical.not_not] at ht_in
    exact mem_singleton_iff.mpr ht_in.2
  filter_upwards [hae] with t ht_ne ht_mem
  have ht_oo : t ∈ Ioo t₀ t_f := ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 (ht_ne ht_mem)⟩
  have hev : associatedCurve c_t₁ c_g₁ a₀₁ a_f₁ =ᶠ[𝓝 t] associatedCurve c_t₂ c_g₂ a₀₂ a_f₂ :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht_oo.1 ht_oo.2) heq
  have hmf : (mfderiv 𝓘(ℝ, ℝ) I (associatedCurve c_t₁ c_g₁ a₀₁ a_f₁) t 1 : E) =
      (mfderiv 𝓘(ℝ, ℝ) I (associatedCurve c_t₂ c_g₂ a₀₂ a_f₂) t 1 : E) :=
    DFunLike.congr_fun hev.mfderiv_eq 1
  have hvel : leftTrivializedVelocity I (associatedCurve c_t₁ c_g₁ a₀₁ a_f₁) t =
      leftTrivializedVelocity I (associatedCurve c_t₂ c_g₂ a₀₂ a_f₂) t := by
    rw [leftTrivializedVelocity_def, leftTrivializedVelocity_def, curveVelocity_apply,
      curveVelocity_apply]
    change mfderiv I I ((associatedCurve c_t₁ c_g₁ a₀₁ a_f₁ t)⁻¹ * ·)
        (associatedCurve c_t₁ c_g₁ a₀₁ a_f₁ t)
        (mfderiv 𝓘(ℝ, ℝ) I (associatedCurve c_t₁ c_g₁ a₀₁ a_f₁) t 1 : E) =
      mfderiv I I ((associatedCurve c_t₂ c_g₂ a₀₂ a_f₂ t)⁻¹ * ·)
        (associatedCurve c_t₂ c_g₂ a₀₂ a_f₂ t)
        (mfderiv 𝓘(ℝ, ℝ) I (associatedCurve c_t₂ c_g₂ a₀₂ a_f₂) t 1 : E)
    rw [hmf, heq ht_oo]
  rw [heq ht_oo, hvel]

variable (I) in
/-- Fiber derivative (Legendre transform) $\mu = \frac{\partial L}{\partial \xi}(t, g, \xi) \in
\mathfrak{g}^*$ (`CDC21.1.tex` line 163). -/
def legendreTransform (L : ℝ → G → GroupLieAlgebra I G → ℝ)
    (t : ℝ) (g : G) (ξ : GroupLieAlgebra I G) : StrongDual ℝ (GroupLieAlgebra I G) :=
  (fderiv ℝ (fun v : E ↦ L t g ((lieAlgEquivModel I G).symm v))
    (lieAlgEquivModel I G ξ)).comp (lieAlgEquivModel I G).toContinuousLinearMap

theorem legendreTransform_def (L : ℝ → G → GroupLieAlgebra I G → ℝ)
    (t : ℝ) (g : G) (ξ : GroupLieAlgebra I G) :
    legendreTransform I L t g ξ =
      (fderiv ℝ (fun v : E ↦ L t g ((lieAlgEquivModel I G).symm v))
        (lieAlgEquivModel I G ξ)).comp (lieAlgEquivModel I G).toContinuousLinearMap := by rfl

/-- Evaluation formula for `legendreTransform` from a model-space `HasFDerivAt`. -/
theorem legendreTransform_eq_of_hasFDerivAt {L : ℝ → G → GroupLieAlgebra I G → ℝ}
    {t : ℝ} {g : G} {ξ : GroupLieAlgebra I G} {μ : StrongDual ℝ (GroupLieAlgebra I G)}
    (h : HasFDerivAt (fun v : E ↦ L t g ((lieAlgEquivModel I G).symm v))
      (μ.comp (lieAlgEquivModel I G).symm.toContinuousLinearMap) (lieAlgEquivModel I G ξ)) :
    legendreTransform I L t g ξ = μ := by
  rw [legendreTransform, h.fderiv]; ext η
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    lieAlgEquivModel_symm_apply_lieAlgEquivModel]

/-- Legendre transform of $\zeta \mapsto a \langle \mathbf{J}(\zeta), \zeta \rangle - b$ for a
symmetric inertia operator $\mathbf{J}$, giving $(2a)\mathbf{J}(\xi)$. -/
theorem legendreTransform_inertia_quad
    {J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)}
    (hsymm : ∀ ξ ζ : GroupLieAlgebra I G, J ξ ζ = J ζ ξ)
    (a b : ℝ) (t : ℝ) (g : G) (ξ : GroupLieAlgebra I G) :
    legendreTransform I (fun _ _ ζ ↦ a * J ζ ζ - b) t g ξ = (2 * a) • J ξ := by
  let e := lieAlgEquivModel I G
  let Je : E →L[ℝ] StrongDual ℝ E :=
    ((ContinuousLinearMap.compSL E E ℝ (RingHom.id ℝ) (RingHom.id ℝ)).flip
      e.symm.toContinuousLinearMap).comp (J.comp e.symm.toContinuousLinearMap)
  have hJe_apply (u w : E) : Je u w = J (e.symm u) (e.symm w) := rfl
  have hquad : HasFDerivAt (fun v : E ↦ Je v v) ((2 : ℝ) • Je (e ξ)) (e ξ) := by
    have hdiag : HasFDerivAt (fun x : E ↦ (x, x))
        ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) (e ξ) :=
      (hasFDerivAt_id (e ξ)).prodMk (hasFDerivAt_id (e ξ))
    have hcomp := HasFDerivAt.comp (f := fun x : E ↦ (x, x)) (e ξ)
      (Je.isBoundedBilinearMap.hasFDerivAt (e ξ, e ξ)) hdiag
    refine hcomp.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply, smul_apply, smul_eq_mul,
      hJe_apply, hsymm (e.symm w) (e.symm (e ξ))]
    ring
  refine legendreTransform_eq_of_hasFDerivAt ?_
  refine ((hquad.const_smul a).sub (hasFDerivAt_const b (e ξ))).congr_fderiv ?_
  ext w
  simp only [sub_zero, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, hJe_apply, smul_eq_mul, e.symm_apply_apply]
  ring

variable (I) in
/-- Time derivative $\dot\xi(t) \in \mathfrak{g}$ of $\xi : \mathbb{R} \to \mathfrak{g}$. -/
def lieAlgCurveDeriv (ξ : ℝ → GroupLieAlgebra I G) (t : ℝ) : GroupLieAlgebra I G :=
  (lieAlgEquivModel I G).symm (deriv (fun τ ↦ lieAlgEquivModel I G (ξ τ)) t)

theorem lieAlgCurveDeriv_def (ξ : ℝ → GroupLieAlgebra I G) (t : ℝ) :
    lieAlgCurveDeriv I ξ t =
      (lieAlgEquivModel I G).symm (deriv (fun τ ↦ lieAlgEquivModel I G (ξ τ)) t) := by rfl

variable (I) in
/-- Model-space dual curve attached to $\mu : \mathbb{R} \to \mathfrak{g}^*$. -/
def dualCurveModel (μ : ℝ → StrongDual ℝ (GroupLieAlgebra I G)) (τ : ℝ) : StrongDual ℝ E :=
  (μ τ).comp (lieAlgEquivModel I G).symm.toContinuousLinearMap

@[simp]
theorem dualCurveModel_apply (μ : ℝ → StrongDual ℝ (GroupLieAlgebra I G)) (τ : ℝ) (v : E) :
    dualCurveModel I μ τ v = μ τ ((lieAlgEquivModel I G).symm v) := by rfl

variable (I) in
/-- Time derivative $\dot\mu(t) \in \mathfrak{g}^*$ of $\mu : \mathbb{R} \to \mathfrak{g}^*$. -/
def dualCurveDeriv (μ : ℝ → StrongDual ℝ (GroupLieAlgebra I G)) (t : ℝ) :
    StrongDual ℝ (GroupLieAlgebra I G) :=
  (deriv (dualCurveModel I μ) t).comp (lieAlgEquivModel I G).toContinuousLinearMap

theorem dualCurveDeriv_def (μ : ℝ → StrongDual ℝ (GroupLieAlgebra I G)) (t : ℝ) :
    dualCurveDeriv I μ t =
      (deriv (dualCurveModel I μ) t).comp (lieAlgEquivModel I G).toContinuousLinearMap := by rfl

/-- Product rule for `dualCurveDeriv` of $\tau \mapsto \alpha(\tau) \cdot \mathbf{J}(\xi(\tau))$. -/
theorem dualCurveDeriv_smul_clm {α : ℝ → ℝ} {α' : ℝ} {t : ℝ} (hα : HasDerivAt α α' t)
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G))
    {ξ : ℝ → GroupLieAlgebra I G}
    (hξ : DifferentiableAt ℝ (fun τ ↦ lieAlgEquivModel I G (ξ τ)) t) :
    dualCurveDeriv I (fun τ ↦ α τ • J (ξ τ)) t =
      α' • J (ξ t) + α t • J (lieAlgCurveDeriv I ξ t) := by
  let Je : E →L[ℝ] StrongDual ℝ E :=
    ((ContinuousLinearMap.compSL E E ℝ (RingHom.id ℝ) (RingHom.id ℝ)).flip
      (lieAlgEquivModel I G).symm.toContinuousLinearMap).comp
      (J.comp (lieAlgEquivModel I G).symm.toContinuousLinearMap)
  have hJe_apply (u w : E) :
      Je u w = J ((lieAlgEquivModel I G).symm u) ((lieAlgEquivModel I G).symm w) := rfl
  have hJe_der : HasDerivAt (fun τ ↦ Je (lieAlgEquivModel I G (ξ τ)))
      (Je (deriv (fun τ ↦ lieAlgEquivModel I G (ξ τ)) t)) t :=
    Je.hasFDerivAt.comp_hasDerivAt t hξ.hasDerivAt
  have hprod : HasDerivAt (dualCurveModel I (fun τ ↦ α τ • J (ξ τ)))
      (α' • Je (lieAlgEquivModel I G (ξ t)) +
        α t • Je (deriv (fun τ ↦ lieAlgEquivModel I G (ξ τ)) t)) t := by
    have heq : dualCurveModel I (fun τ ↦ α τ • J (ξ τ)) =
        fun τ ↦ α τ • Je (lieAlgEquivModel I G (ξ τ)) := by funext τ; ext w; rfl
    rw [heq]; exact (hα.smul hJe_der).congr_deriv (add_comm _ _)
  rw [dualCurveDeriv, hprod.deriv]; ext η
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, add_apply, smul_apply,
    hJe_apply, lieAlgCurveDeriv, lieAlgEquivModel_symm_apply_lieAlgEquivModel]

end ContinuousExtendedDefs

end Papers.arxiv_2103_14166

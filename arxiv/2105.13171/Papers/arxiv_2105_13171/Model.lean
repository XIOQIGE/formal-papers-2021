module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gavhale, Karel Svadlenka,
   "Dewetting dynamics of anisotropic particles -- a level set numerical approach",
   arXiv:2105.13171, https://arxiv.org/abs/2105.13171. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PlanarSupport
public import PaperLib.Geometry.HypersurfaceRigidity.AnisotropicWulff
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Anisotropic Dewetting Model, Wulff Shapes, and Self-Similar Shrinking

Formalization under standard Lean axioms of the mathematical model in Section 2 and the
two-phase / crystalline benchmark geometry of Section 3.3 of Siddharth Gavhale and Karel
Svadlenka, *"Dewetting dynamics of anisotropic particles -- a level set numerical approach"*
(`arXiv:2105.13171`).

## Main declarations

- **Three-phase geometry and total interfacial energy**: `upperDomain`, `interfaceSP`,
  `interfaceSV`, `interfacePV`, `totalInterfacialEnergy`, `totalInterfacialEnergy_const`,
  `integral_substrate_add_eq`, `totalInterfacialEnergy_eq_add_substrate`.
- **2D polar parameterization, equilibrium, and stability**: `polarUnitVec`, `wulffNormalVec`,
  `polarAnisotropy`, `anisotropyStiffness`, `equilibriumCurvatureEq`,
  `anisotropicYoungResidual`, `AnisotropicYoungEq`, `IsStableAnisotropyAt`.
- **1-Homogeneous extension, Frank diagram, Wulff shape, Wulff envelope, and Winterbottom
  construction**: `homogAnisotropy`, `frankDiagram`, `wulffShapeSet`,
  `wulffShapeSet_eq_wulffShape`, `wulffShapeSet_eq_polarBody`, `frankBody`,
  `wulffEnvelope`, `wulffEnvelope_eq_planarSupportCurve`,
  `wulffEnvelope_inner_wulffNormalVec`, `wulffEnvelope_inner_polarUnitVec`,
  `hasDerivAt_wulffEnvelope`, `planarWulffSet`, `frontier_planarWulffSet_eq_range_wulffEnvelope`,
  `winterbottomSet`, `wulffEnvelope_mem_winterbottomSet_iff`.
- **Anisotropy classification, Figure 2, and crystalline benchmarks**:
  `IsIsotropicAnisotropy`, `IsWeaklyAnisotropic`, `IsStronglyAnisotropic`, `mFoldAnisotropy`,
  `anisotropyStiffness_mFoldAnisotropy`, `isIsotropicAnisotropy_mFoldAnisotropy_zero`,
  `isWeaklyAnisotropic_mFoldAnisotropy_four`, `isStronglyAnisotropic_mFoldAnisotropy_four`,
  `isStronglyAnisotropic_mFoldAnisotropy_six`, `wulffEnvelope_mFoldAnisotropy_six_self_intersect`,
  `crystallineL1Anisotropy`, `wulffShapeSet_crystallineL1Anisotropy`,
  `regularizedCrystallineAnisotropy`, `abs_regularizedCrystallineAnisotropy_sub_le`.
- **Weighted mean curvature flow, elliptic anisotropy, and self-similar shrinking**:
  `weightedMCFVelocity`, `ellipticAnisotropy`, `wulffShapeSet_ellipticAnisotropy`,
  `wulffEnvelope_polarAnisotropy_ellipticAnisotropy`, `selfSimilarScale`,
  `shrinkingWulffEnvelope`, `hasDerivAt_selfSimilarScale`,
  `inner_deriv_shrinkingWulffEnvelope_neg_wulffNormalVec`.

## Source correspondence

Source: `main.tex` (`arXiv:2105.13171`, lines 86–182, 372–392,
511–513).

- `\label{sec_model}`: `upperDomain`, `interfaceSP`, `interfaceSV`, `interfacePV`,
  `polarUnitVec`, `wulffNormalVec`, `polarAnisotropy`.
- `\label{eq:energy}`: `totalInterfacialEnergy`, `totalInterfacialEnergy_const`,
  `integral_substrate_add_eq`, `totalInterfacialEnergy_eq_add_substrate`.
- `\label{eq:firstvar}`: `anisotropyStiffness`, `equilibriumCurvatureEq`.
- `\label{eq:aniyoung}`: `anisotropicYoungResidual`, `AnisotropicYoungEq`,
  `anisotropicYoungResidual_const`, `anisotropicYoungEq_const_iff`.
- `\label{eq:stab}`: `IsStableAnisotropyAt`, `winterbottomSet`.
- `\label{eq:wulffshape}`: `homogAnisotropy`, `frankDiagram`, `wulffShapeSet`,
  `wulffShapeSet_eq_wulffShape`, `wulffShapeSet_eq_polarBody`.
- `\label{eq:Wulff}`: `wulffEnvelope`, `wulffEnvelope_eq_planarSupportCurve`,
  `wulffEnvelope_inner_wulffNormalVec`, `wulffEnvelope_inner_neg_wulffNormalVec`,
  `wulffEnvelope_inner_polarUnitVec`, `wulffEnvelope_one_coord_add`,
  `hasDerivAt_wulffEnvelope`, `frontier_planarWulffSet_eq_range_wulffEnvelope`.
- `\label{fig:Wulff}`: `IsIsotropicAnisotropy`, `IsWeaklyAnisotropic`,
  `IsStronglyAnisotropic`, `mFoldAnisotropy`, `isIsotropicAnisotropy_mFoldAnisotropy_zero`,
  `isWeaklyAnisotropic_mFoldAnisotropy_four`, `isStronglyAnisotropic_mFoldAnisotropy_four`,
  `isStronglyAnisotropic_mFoldAnisotropy_six`,
  `wulffEnvelope_mFoldAnisotropy_six_self_intersect`, `crystallineL1Anisotropy`,
  `regularizedCrystallineAnisotropy`.
- `\label{eq:evol1}` and `\label{eq:evol2}`: `weightedMCFVelocity`, `AnisotropicYoungEq`.
- `\label{sec:conv2phase}` and `\label{eq:selfsim}`: `ellipticAnisotropy`,
  `wulffShapeSet_ellipticAnisotropy`, `wulffEnvelope_polarAnisotropy_ellipticAnisotropy`,
  `selfSimilarScale`, `shrinkingWulffEnvelope`, `hasDerivAt_selfSimilarScale`,
  `inner_deriv_shrinkingWulffEnvelope_neg_wulffNormalVec`.

## Formalization notes

In `main.tex` (lines 96–98 and 375–380), the text simultaneously
identifies the normal vector as $(\cos\theta, \sin\theta)$ and describes $\theta$ as the angle
measured clockwise from the positive $y$-axis, whereas the Wulff envelope formula \eqref{eq:Wulff}
and anisotropic Young equation \eqref{eq:aniyoung} satisfy
$\langle W_\gamma(\theta), (-\sin\theta, \cos\theta) \rangle = \gamma(\theta)$ and
$\langle W_\gamma(\theta), (\cos\theta, \sin\theta) \rangle = -\gamma'(\theta)$ (which equals
$0 \neq -1$ for $\gamma \equiv 1$ at $\theta = 0$). In `Model.lean` we reconcile this cleanly by
keeping `polarUnitVec θ = (cos θ, sin θ)` while exposing `wulffNormalVec θ = (-sin θ, cos θ) =
polarUnitVec (θ + π / 2)` for the outward normal of \eqref{eq:Wulff} (and `-wulffNormalVec θ`
for the inward normal of line 379), proving both the dual-body ellipse
`(x / a)² + (y / b)² ≤ 1` for \eqref{eq:wulffshape} and the rotated-polar Wulff envelope ellipse
`(x / b)² + (y / a)² = 1` for \eqref{eq:Wulff} applied to
`polarAnisotropy (ellipticAnisotropy a b)`.
-/

@[expose] public section

namespace Papers.arxiv_2105_13171

open MeasureTheory Set
open scoped Pointwise InnerProductSpace Topology

/-! ### Private Euclidean 2D and diagonal-operator helpers -/

private lemma euc2_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma euc2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma euc2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euc2_inner]; ring

private noncomputable def diagOp (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.single (0 : Fin 2) 1) +
    (b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.single (1 : Fin 2) 1)

private lemma diagOp_apply_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagOp a b x 0 = a * x 0 := by simp [diagOp]

private lemma diagOp_apply_one (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagOp a b x 1 = b * x 1 := by simp [diagOp]

private lemma diagOp_comp_apply (a₁ b₁ a₂ b₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagOp a₁ b₁ (diagOp a₂ b₂ x) = diagOp (a₁ * a₂) (b₁ * b₂) x :=
  euc2_ext (by rw [diagOp_apply_zero, diagOp_apply_zero, diagOp_apply_zero, mul_assoc])
    (by rw [diagOp_apply_one, diagOp_apply_one, diagOp_apply_one, mul_assoc])

private lemma diagOp_one_one (x : EuclideanSpace ℝ (Fin 2)) : diagOp 1 1 x = x :=
  euc2_ext (by simp [diagOp_apply_zero]) (by simp [diagOp_apply_one])

private lemma diagOp_eq_zero_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) : diagOp a b x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ euc2_ext ?_ ?_, fun h ↦ by simp [h]⟩
  · exact (mul_eq_zero.mp (by simpa [diagOp_apply_zero] using congrArg (· 0) h)).resolve_left ha
  · exact (mul_eq_zero.mp (by simpa [diagOp_apply_one] using congrArg (· 1) h)).resolve_left hb

/-! ### 1. Three-phase substrate-particle-vapor geometry & total interfacial energy -/

section ThreePhaseGeometry

variable {d : ℕ}

/-- The upper domain $\Omega^{\mathrm{up}} = \overline{\Omega \setminus S}$ occupied by particle
and vapor above substrate $S$. -/
def upperDomain (Ω S : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  closure (Ω \ S)
theorem upperDomain_def (Ω S : Set (EuclideanSpace ℝ (Fin d))) :
    upperDomain Ω S = closure (Ω \ S) := rfl
theorem isClosed_upperDomain (Ω S : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed (upperDomain Ω S) := isClosed_closure
theorem diff_subset_upperDomain (Ω S : Set (EuclideanSpace ℝ (Fin d))) :
    Ω \ S ⊆ upperDomain Ω S := subset_closure

/-- The substrate--particle interface $\Gamma_{SP} = S \cap P$. -/
def interfaceSP (S P : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) := S ∩ P
@[simp, grind =] theorem interfaceSP_def (S P : Set (EuclideanSpace ℝ (Fin d))) :
    interfaceSP S P = S ∩ P := rfl

/-- The substrate--vapor interface $\Gamma_{SV} = S \cap V$. -/
def interfaceSV (S V : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) := S ∩ V
@[simp, grind =] theorem interfaceSV_def (S V : Set (EuclideanSpace ℝ (Fin d))) :
    interfaceSV S V = S ∩ V := rfl

/-- The particle--vapor interface $\Gamma_{PV} = P \cap V$. -/
def interfacePV (P V : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) := P ∩ V
@[simp, grind =] theorem interfacePV_def (P V : Set (EuclideanSpace ℝ (Fin d))) :
    interfacePV P V = P ∩ V := rfl

/-- The union of `interfaceSP S P` and `interfaceSV S V` equals `S ∩ (P ∪ V)`. -/
theorem interfaceSP_union_interfaceSV (S P V : Set (EuclideanSpace ℝ (Fin d))) :
    interfaceSP S P ∪ interfaceSV S V = S ∩ (P ∪ V) := by
  simp only [interfaceSP_def, interfaceSV_def, inter_union_distrib_left]

/-- When `P ∪ V = upperDomain Ω S`, `interfaceSP S P ∪ interfaceSV S V = S ∩ upperDomain Ω S`. -/
theorem interfaceSP_union_interfaceSV_of_union_eq {Ω S P V : Set (EuclideanSpace ℝ (Fin d))}
    (hPV : P ∪ V = upperDomain Ω S) :
    interfaceSP S P ∪ interfaceSV S V = S ∩ upperDomain Ω S := by
  rw [interfaceSP_union_interfaceSV, hPV]

/-- Total interfacial energy integrated against `(d - 1)`-dimensional Euclidean Hausdorff measure
`μHE[d - 1]`. -/
noncomputable def totalInterfacialEnergy (γPV : EuclideanSpace ℝ (Fin d) → ℝ)
    (γSP γSV : ℝ) (S P V : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (∫ x in interfacePV P V, γPV x ∂(μHE[d - 1])) +
    (∫ _ in interfaceSP S P, γSP ∂(μHE[d - 1])) +
    (∫ _ in interfaceSV S V, γSV ∂(μHE[d - 1]))
theorem totalInterfacialEnergy_def (γPV : EuclideanSpace ℝ (Fin d) → ℝ)
    (γSP γSV : ℝ) (S P V : Set (EuclideanSpace ℝ (Fin d))) :
    totalInterfacialEnergy γPV γSP γSV S P V =
      (∫ x in interfacePV P V, γPV x ∂(μHE[d - 1])) +
        (∫ _ in interfaceSP S P, γSP ∂(μHE[d - 1])) +
        (∫ _ in interfaceSV S V, γSV ∂(μHE[d - 1])) := rfl

/-- Isotropic simplification of `totalInterfacialEnergy` when `γPV ≡ γ₀`. -/
theorem totalInterfacialEnergy_const (γ₀ γSP γSV : ℝ)
    (S P V : Set (EuclideanSpace ℝ (Fin d))) :
    totalInterfacialEnergy (fun _ ↦ γ₀) γSP γSV S P V =
      γ₀ * (μHE[d - 1] (interfacePV P V)).toReal +
        γSP * (μHE[d - 1] (interfaceSP S P)).toReal +
        γSV * (μHE[d - 1] (interfaceSV S V)).toReal := by
  simp only [totalInterfacialEnergy_def, setIntegral_const, smul_eq_mul, Measure.real_def]
  ring

/-- Substrate additivity/difference identity under `μHE[d - 1]`-almost disjointness,
null-measurability, and finite substrate measure `μHE[d - 1] (S ∩ (P ∪ V)) ≠ ⊤`. -/
theorem integral_substrate_add_eq (γSP γSV : ℝ) {S P V : Set (EuclideanSpace ℝ (Fin d))}
    (hdisj : AEDisjoint (μHE[d - 1]) (interfaceSP S P) (interfaceSV S V))
    (hmSV : NullMeasurableSet (interfaceSV S V) (μHE[d - 1]))
    (hfin : μHE[d - 1] (S ∩ (P ∪ V)) ≠ ⊤) :
    (∫ _ in interfaceSP S P, γSP ∂(μHE[d - 1])) +
        (∫ _ in interfaceSV S V, γSV ∂(μHE[d - 1])) =
      γSV * (μHE[d - 1] (S ∩ (P ∪ V))).toReal +
        (γSP - γSV) * (μHE[d - 1] (interfaceSP S P)).toReal := by
  have hunion : μHE[d - 1] (S ∩ (P ∪ V)) =
      μHE[d - 1] (interfaceSP S P) + μHE[d - 1] (interfaceSV S V) := by
    rw [← interfaceSP_union_interfaceSV, measure_union₀ hmSV hdisj]
  have hfin_sum : μHE[d - 1] (interfaceSP S P) + μHE[d - 1] (interfaceSV S V) ≠ ⊤ := by
    rwa [← hunion]
  have htoReal : (μHE[d - 1] (S ∩ (P ∪ V))).toReal =
      (μHE[d - 1] (interfaceSP S P)).toReal + (μHE[d - 1] (interfaceSV S V)).toReal := by
    rw [hunion, ENNReal.toReal_add (ENNReal.add_ne_top.mp hfin_sum).1
      (ENNReal.add_ne_top.mp hfin_sum).2]
  simp only [setIntegral_const, smul_eq_mul, Measure.real_def]
  rw [htoReal]; ring

/-- Substrate difference decomposition of `totalInterfacialEnergy` when `P ∪ V = upperDomain Ω S`
and `S ∩ upperDomain Ω S` has finite `(d - 1)`-Hausdorff measure. -/
theorem totalInterfacialEnergy_eq_add_substrate (γPV : EuclideanSpace ℝ (Fin d) → ℝ)
    (γSP γSV : ℝ) {Ω S P V : Set (EuclideanSpace ℝ (Fin d))}
    (hPV : P ∪ V = upperDomain Ω S)
    (hdisj : AEDisjoint (μHE[d - 1]) (interfaceSP S P) (interfaceSV S V))
    (hmSV : NullMeasurableSet (interfaceSV S V) (μHE[d - 1]))
    (hfin : μHE[d - 1] (S ∩ upperDomain Ω S) ≠ ⊤) :
    totalInterfacialEnergy γPV γSP γSV S P V =
      (∫ x in interfacePV P V, γPV x ∂(μHE[d - 1])) +
        γSV * (μHE[d - 1] (S ∩ upperDomain Ω S)).toReal +
        (γSP - γSV) * (μHE[d - 1] (interfaceSP S P)).toReal := by
  have hsub := integral_substrate_add_eq γSP γSV hdisj hmSV (by rwa [hPV])
  rw [hPV] at hsub
  rw [totalInterfacialEnergy_def, add_assoc, hsub]
  ring

end ThreePhaseGeometry

/-! ### 2. 2D polar parameterization, first-variation equilibrium, and Young's equation -/

section PolarEquilibrium

/-- Standard 2D polar unit vector $(\cos \theta, \sin \theta) \in \mathbb{R}^2$. -/
noncomputable def polarUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := ConvexBody.planarUnitVec θ
theorem polarUnitVec_def (θ : ℝ) : polarUnitVec θ = ConvexBody.planarUnitVec θ := rfl
@[simp, grind =] theorem polarUnitVec_zero_coord (θ : ℝ) : polarUnitVec θ 0 = Real.cos θ :=
  ConvexBody.planarUnitVec_zero_coord θ
@[simp, grind =] theorem polarUnitVec_one_coord (θ : ℝ) : polarUnitVec θ 1 = Real.sin θ :=
  ConvexBody.planarUnitVec_one_coord θ
@[simp, grind =] theorem norm_polarUnitVec (θ : ℝ) : ‖polarUnitVec θ‖ = 1 :=
  ConvexBody.norm_planarUnitVec θ
theorem polarUnitVec_periodic : Function.Periodic polarUnitVec (2 * Real.pi) :=
  ConvexBody.planarUnitVec_periodic
@[simp, grind =] theorem polarUnitVec_add_two_pi (θ : ℝ) :
    polarUnitVec (θ + 2 * Real.pi) = polarUnitVec θ :=
  ConvexBody.planarUnitVec_add_two_pi θ

/-- Counterclockwise rotated unit vector $(-\sin \theta, \cos \theta) = e(\theta + \pi/2)$, the
outward unit normal to the 2D Wulff envelope at parameter $\theta$. -/
noncomputable def wulffNormalVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ConvexBody.planarTangentVec θ
theorem wulffNormalVec_def (θ : ℝ) : wulffNormalVec θ = ConvexBody.planarTangentVec θ := rfl
@[simp, grind =] theorem wulffNormalVec_zero_coord (θ : ℝ) : wulffNormalVec θ 0 = -Real.sin θ :=
  ConvexBody.planarTangentVec_zero_coord θ
@[simp, grind =] theorem wulffNormalVec_one_coord (θ : ℝ) : wulffNormalVec θ 1 = Real.cos θ :=
  ConvexBody.planarTangentVec_one_coord θ

/-- `wulffNormalVec θ` equals `polarUnitVec (θ + π / 2)`. -/
theorem wulffNormalVec_eq_polarUnitVec_add_pi_div_two (θ : ℝ) :
    wulffNormalVec θ = polarUnitVec (θ + Real.pi / 2) :=
  euc2_ext (by simp [Real.cos_add_pi_div_two]) (by simp [Real.sin_add_pi_div_two])

@[simp, grind =] theorem norm_wulffNormalVec (θ : ℝ) : ‖wulffNormalVec θ‖ = 1 :=
  ConvexBody.norm_planarTangentVec θ
@[simp, grind =] theorem inner_polarUnitVec_wulffNormalVec (θ : ℝ) :
    ⟪polarUnitVec θ, wulffNormalVec θ⟫_ℝ = 0 :=
  ConvexBody.inner_planarUnitVec_planarTangentVec θ
@[simp, grind =] theorem inner_wulffNormalVec_polarUnitVec (θ : ℝ) :
    ⟪wulffNormalVec θ, polarUnitVec θ⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_polarUnitVec_wulffNormalVec]
theorem wulffNormalVec_periodic : Function.Periodic wulffNormalVec (2 * Real.pi) :=
  ConvexBody.planarTangentVec_periodic
@[simp, grind =] theorem wulffNormalVec_add_two_pi (θ : ℝ) :
    wulffNormalVec (θ + 2 * Real.pi) = wulffNormalVec θ :=
  ConvexBody.planarTangentVec_add_two_pi θ
theorem hasDerivAt_polarUnitVec (θ : ℝ) : HasDerivAt polarUnitVec (wulffNormalVec θ) θ :=
  ConvexBody.hasDerivAt_planarUnitVec θ
theorem hasDerivAt_wulffNormalVec (θ : ℝ) : HasDerivAt wulffNormalVec (-polarUnitVec θ) θ :=
  ConvexBody.hasDerivAt_planarTangentVec θ

/-- Polar restriction $\widetilde{\gamma}(\theta) = \gamma(\cos \theta, \sin \theta)$. -/
noncomputable def polarAnisotropy (γ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : ℝ) : ℝ :=
  γ (polarUnitVec θ)
theorem polarAnisotropy_def (γ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : ℝ) :
    polarAnisotropy γ θ = γ (polarUnitVec θ) := rfl
theorem polarAnisotropy_periodic (γ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Function.Periodic (polarAnisotropy γ) (2 * Real.pi) := fun θ ↦ by
  rw [polarAnisotropy_def, polarAnisotropy_def, polarUnitVec_add_two_pi]
@[simp, grind =] theorem polarAnisotropy_add_two_pi (γ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : ℝ) :
    polarAnisotropy γ (θ + 2 * Real.pi) = polarAnisotropy γ θ :=
  polarAnisotropy_periodic γ θ

/-- Anisotropy stiffness $\gamma''(\theta) + \gamma(\theta)$. -/
noncomputable def anisotropyStiffness (γ : ℝ → ℝ) (θ : ℝ) : ℝ := deriv (deriv γ) θ + γ θ
theorem anisotropyStiffness_def (γ : ℝ → ℝ) (θ : ℝ) :
    anisotropyStiffness γ θ = deriv (deriv γ) θ + γ θ := rfl
@[simp] theorem anisotropyStiffness_const (γ₀ θ : ℝ) :
    anisotropyStiffness (fun _ ↦ γ₀) θ = γ₀ := by
  simp [anisotropyStiffness_def]

/-- First-variation equilibrium curvature balance
$\kappa(x)(\gamma''(\theta(x)) + \gamma(\theta(x))) = C$. -/
noncomputable def equilibriumCurvatureEq {X : Type*} (γ : ℝ → ℝ) (κ : X → ℝ) (θ : X → ℝ)
    (C : ℝ) (x : X) : Prop :=
  κ x * anisotropyStiffness γ (θ x) = C
theorem equilibriumCurvatureEq_iff {X : Type*} (γ : ℝ → ℝ) (κ : X → ℝ) (θ : X → ℝ)
    (C : ℝ) (x : X) :
    equilibriumCurvatureEq γ κ θ C x ↔ κ x * anisotropyStiffness γ (θ x) = C := Iff.rfl

/-- Residual of the anisotropic Young equation:
$\gamma(\theta)\cos\theta - \gamma'(\theta)\sin\theta + \gamma_{SP} - \gamma_{SV}$. -/
noncomputable def anisotropicYoungResidual (γ : ℝ → ℝ) (γSP γSV θ : ℝ) : ℝ :=
  γ θ * Real.cos θ - deriv γ θ * Real.sin θ + γSP - γSV
theorem anisotropicYoungResidual_def (γ : ℝ → ℝ) (γSP γSV θ : ℝ) :
    anisotropicYoungResidual γ γSP γSV θ =
      γ θ * Real.cos θ - deriv γ θ * Real.sin θ + γSP - γSV := rfl
@[simp] theorem anisotropicYoungResidual_const (γ₀ γSP γSV θ : ℝ) :
    anisotropicYoungResidual (fun _ ↦ γ₀) γSP γSV θ = γ₀ * Real.cos θ + γSP - γSV := by
  simp [anisotropicYoungResidual_def]

/-- The anisotropic Young contact-angle equation
$\gamma(\theta)\cos\theta - \gamma'(\theta)\sin\theta + \gamma_{SP} - \gamma_{SV} = 0$. -/
def AnisotropicYoungEq (γ : ℝ → ℝ) (γSP γSV θ : ℝ) : Prop :=
  anisotropicYoungResidual γ γSP γSV θ = 0
@[simp, grind =] theorem anisotropicYoungEq_iff (γ : ℝ → ℝ) (γSP γSV θ : ℝ) :
    AnisotropicYoungEq γ γSP γSV θ ↔ anisotropicYoungResidual γ γSP γSV θ = 0 := Iff.rfl

/-- Isotropic reduction: for `γ ≡ γ₀`, `AnisotropicYoungEq` reduces to classical Young's equation
`γ₀ * Real.cos θ + γSP - γSV = 0`. -/
theorem anisotropicYoungEq_const_iff (γ₀ γSP γSV θ : ℝ) :
    AnisotropicYoungEq (fun _ ↦ γ₀) γSP γSV θ ↔ γ₀ * Real.cos θ + γSP - γSV = 0 := by
  rw [anisotropicYoungEq_iff, anisotropicYoungResidual_const]

/-- Necessary second-variation stability condition $\gamma''(\theta) + \gamma(\theta) \ge 0$. -/
def IsStableAnisotropyAt (γ : ℝ → ℝ) (θ : ℝ) : Prop := 0 ≤ anisotropyStiffness γ θ
@[simp, grind =] theorem isStableAnisotropyAt_iff (γ : ℝ → ℝ) (θ : ℝ) :
    IsStableAnisotropyAt γ θ ↔ 0 ≤ anisotropyStiffness γ θ := Iff.rfl

end PolarEquilibrium

/-! ### 3. 1-Homogeneous extension, Frank diagram, Wulff shape, and 2D Wulff envelope -/

section WulffGeometry

section Ambient

variable {d : ℕ}

/-- Positive 1-homogeneous extension of $\gamma$ to $\mathbb{R}^d$. -/
noncomputable def homogAnisotropy (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ξ = 0 then 0 else ‖ξ‖ * γ (‖ξ‖⁻¹ • ξ)
theorem homogAnisotropy_def (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    homogAnisotropy γ ξ = if ξ = 0 then 0 else ‖ξ‖ * γ (‖ξ‖⁻¹ • ξ) := rfl
@[simp, grind =] theorem homogAnisotropy_zero (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    homogAnisotropy γ 0 = 0 := by simp [homogAnisotropy_def]

/-- `homogAnisotropy γ` is positively 1-homogeneous for `0 ≤ t`. -/
theorem homogAnisotropy_smul_of_nonneg (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin d)) :
    homogAnisotropy γ (t • ξ) = t * homogAnisotropy γ ξ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hts : t • ξ ≠ 0 := smul_ne_zero ht_pos.ne' hξ
  have hnorm_ξ : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  have hdir : ‖t • ξ‖⁻¹ • (t • ξ) = ‖ξ‖⁻¹ • ξ := by
    rw [norm_smul, Real.norm_of_nonneg ht, mul_inv, smul_smul]
    congr 1; field_simp [ht_pos.ne', hnorm_ξ]
  simp only [homogAnisotropy_def, hts, hξ, ↓reduceIte]
  rw [hdir, norm_smul, Real.norm_of_nonneg ht, mul_assoc]

/-- On `Metric.sphere 0 1`, `homogAnisotropy γ` coincides with `γ`. -/
theorem homogAnisotropy_eq_of_mem_sphere (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    homogAnisotropy γ ξ = γ ξ := by
  rw [mem_sphere_zero_iff_norm] at hξ
  have hne : ξ ≠ 0 := fun h0 ↦ by simp [h0] at hξ
  simp only [homogAnisotropy_def, hne, ↓reduceIte, hξ, inv_one, one_smul, one_mul]

/-- If `γ` is even on `Metric.sphere 0 1`, `homogAnisotropy γ` is even on $\mathbb{R}^d$. -/
theorem homogAnisotropy_neg_of_even_sphere {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (heven : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, γ (-u) = γ u)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    homogAnisotropy γ (-ξ) = homogAnisotropy γ ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hneg : -ξ ≠ 0 := neg_ne_zero.mpr hξ
  have hunit : ‖ξ‖⁻¹ • ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg ξ)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  simp only [homogAnisotropy_def, hneg, hξ, ↓reduceIte, norm_neg, smul_neg, heven _ hunit]

/-- An anisotropic norm coincides with its own 1-homogeneous extension. -/
theorem homogAnisotropy_eq_self_of_isAnisotropicNorm {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ : HypersurfaceRigidity.IsAnisotropicNorm γ) (ξ : EuclideanSpace ℝ (Fin d)) :
    homogAnisotropy γ ξ = γ ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ, hγ.map_zero]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  simp only [homogAnisotropy_def, hξ, ↓reduceIte, hγ.map_smul_of_nonneg (inv_nonneg.mpr hn.le),
    ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

/-- The Frank diagram $B_\gamma = \{ \xi \in \mathbb{R}^d \mid \gamma(\xi) \le 1 \}$. -/
def frankDiagram (γ : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | γ ξ ≤ 1}
theorem frankDiagram_def (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    frankDiagram γ = {ξ | γ ξ ≤ 1} := rfl
@[simp, grind =] theorem mem_frankDiagram {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} : ξ ∈ frankDiagram γ ↔ γ ξ ≤ 1 := Iff.rfl

/-- The Wulff shape $\mathcal{W}_\gamma = \{ \eta \in \mathbb{R}^d \mid \forall \xi \in B_\gamma,\;
\langle \eta, \xi \rangle \le 1 \}$. -/
def wulffShapeSet (γ : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {η | ∀ ξ ∈ frankDiagram γ, ⟪η, ξ⟫_ℝ ≤ 1}
theorem wulffShapeSet_def (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    wulffShapeSet γ = {η | ∀ ξ ∈ frankDiagram γ, ⟪η, ξ⟫_ℝ ≤ 1} := rfl
@[simp, grind =] theorem mem_wulffShapeSet {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η : EuclideanSpace ℝ (Fin d)} :
    η ∈ wulffShapeSet γ ↔ ∀ ξ ∈ frankDiagram γ, ⟪η, ξ⟫_ℝ ≤ 1 := Iff.rfl

theorem wulffShapeSet_eq_oneSidedPolar (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    wulffShapeSet γ = InnerProductSpace.oneSidedPolar (frankDiagram γ) := by
  ext η; simp only [mem_wulffShapeSet, InnerProductSpace.mem_oneSidedPolar, real_inner_comm]

theorem zero_mem_wulffShapeSet (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ wulffShapeSet γ := by
  rw [wulffShapeSet_eq_oneSidedPolar]; exact InnerProductSpace.zero_mem_oneSidedPolar _

theorem convex_wulffShapeSet (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Convex ℝ (wulffShapeSet γ) := by
  rw [wulffShapeSet_eq_oneSidedPolar]; exact InnerProductSpace.convex_oneSidedPolar _

theorem isClosed_wulffShapeSet (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClosed (wulffShapeSet γ) := by
  rw [wulffShapeSet_eq_oneSidedPolar]; exact InnerProductSpace.isClosed_oneSidedPolar _

/-- Origin symmetry of `wulffShapeSet γ` when `frankDiagram γ` is symmetric. -/
theorem neg_mem_wulffShapeSet_of_even {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (heven : ∀ ξ ∈ frankDiagram γ, -ξ ∈ frankDiagram γ)
    {η : EuclideanSpace ℝ (Fin d)} (hη : η ∈ wulffShapeSet γ) :
    -η ∈ wulffShapeSet γ := fun ξ hξ ↦ by
  simpa [inner_neg_left, inner_neg_right] using hη (-ξ) (heven ξ hξ)

/-- Bridge to `HypersurfaceRigidity.wulffShape`: when `γ` is an anisotropic norm,
`wulffShapeSet γ = HypersurfaceRigidity.wulffShape γ 0 1`. -/
theorem wulffShapeSet_eq_wulffShape {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ : HypersurfaceRigidity.IsAnisotropicNorm γ) :
    wulffShapeSet γ = HypersurfaceRigidity.wulffShape γ 0 1 := by
  ext η
  rw [mem_wulffShapeSet, HypersurfaceRigidity.mem_wulffShape, sub_zero,
    HypersurfaceRigidity.dualNorm_def,
    csSup_le_iff (HypersurfaceRigidity.dualNorm_set_bddAbove hγ η)
      (HypersurfaceRigidity.dualNorm_set_nonempty hγ η)]
  simp only [mem_image, mem_ofPred_eq, mem_frankDiagram, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Bridge to `ConvexBody.polarBody`: when `(B : Set _) = frankDiagram γ` and `0 ∈ interior B`,
`wulffShapeSet γ = (B.polarBody h0 : Set _)`. -/
theorem wulffShapeSet_eq_polarBody {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hB : (B : Set (EuclideanSpace ℝ (Fin d))) = frankDiagram γ)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (B : Set (EuclideanSpace ℝ (Fin d)))) :
    wulffShapeSet γ = (B.polarBody h0 : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [ConvexBody.coe_polarBody, hB, wulffShapeSet_eq_oneSidedPolar]

private lemma frankDiagram_props_of_isAnisotropicNorm {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ : HypersurfaceRigidity.IsAnisotropicNorm γ) :
    Convex ℝ (frankDiagram γ) ∧ IsCompact (frankDiagram γ) ∧ (frankDiagram γ).Nonempty ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (frankDiagram γ) := by
  obtain ⟨c, C, hc, hC, hbounds⟩ := hγ.exists_bounds
  have hconv : Convex ℝ (frankDiagram γ) := fun x hx y hy a b ha hb hab ↦ by
    rw [mem_frankDiagram] at hx hy ⊢
    calc γ (a • x + b • y) ≤ γ (a • x) + γ (b • y) := hγ.map_add_le _ _
      _ = a * γ x + b * γ y := by rw [hγ.map_smul_of_nonneg ha, hγ.map_smul_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  have hsub : frankDiagram γ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) c⁻¹ := by
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right]
    have hcx : c * ‖x‖ ≤ 1 := (hbounds x).1.trans hx
    calc ‖x‖ = c⁻¹ * (c * ‖x‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hcx (inv_nonneg.mpr hc.le)
      _ = c⁻¹ := mul_one _
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) C⁻¹ ⊆ frankDiagram γ := by
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right] at hx; rw [mem_frankDiagram]
    calc γ x ≤ C * ‖x‖ := (hbounds x).2
      _ ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left hx hC.le
      _ = 1 := mul_inv_cancel₀ hC.ne'
  have h0int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (frankDiagram γ) :=
    interior_mono hball
      (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (inv_pos.mpr hC)))
  exact ⟨hconv, (isCompact_closedBall 0 c⁻¹).of_isClosed_subset
    (isClosed_Iic.preimage hγ.continuous) hsub, ⟨0, interior_subset h0int⟩, h0int⟩

/-- The Frank diagram $B_\gamma$ bundled as a `ConvexBody` for any anisotropic norm `γ`. -/
noncomputable def frankBody {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ : HypersurfaceRigidity.IsAnisotropicNorm γ) : ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := frankDiagram γ
  convex' := by exact (frankDiagram_props_of_isAnisotropicNorm hγ).1
  isCompact' := by exact (frankDiagram_props_of_isAnisotropicNorm hγ).2.1
  nonempty' := by exact (frankDiagram_props_of_isAnisotropicNorm hγ).2.2.1

@[simp, grind =] theorem coe_frankBody {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ : HypersurfaceRigidity.IsAnisotropicNorm γ) :
    (frankBody hγ : Set (EuclideanSpace ℝ (Fin d))) = frankDiagram γ := rfl
theorem zero_mem_interior_frankBody {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ : HypersurfaceRigidity.IsAnisotropicNorm γ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (frankBody hγ : Set (EuclideanSpace ℝ (Fin d))) :=
  (frankDiagram_props_of_isAnisotropicNorm hγ).2.2.2

/-- For any anisotropic norm `γ`, `wulffShapeSet γ` is the polar body `(frankBody hγ).polarBody`. -/
theorem wulffShapeSet_eq_polarBody_frankBody {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ : HypersurfaceRigidity.IsAnisotropicNorm γ) :
    wulffShapeSet γ =
      ((frankBody hγ).polarBody (zero_mem_interior_frankBody hγ) :
        Set (EuclideanSpace ℝ (Fin d))) :=
  wulffShapeSet_eq_polarBody (coe_frankBody hγ) (zero_mem_interior_frankBody hγ)

end Ambient

section PlanarWulffEnvelope

/-- The 2D Wulff envelope
$W_\gamma(\theta) = (-\gamma(\theta)\sin\theta - \gamma'(\theta)\cos\theta,\;
\gamma(\theta)\cos\theta - \gamma'(\theta)\sin\theta)$. -/
noncomputable def wulffEnvelope (γ : ℝ → ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![-γ θ * Real.sin θ - deriv γ θ * Real.cos θ,
      γ θ * Real.cos θ - deriv γ θ * Real.sin θ]
theorem wulffEnvelope_def (γ : ℝ → ℝ) (θ : ℝ) :
    wulffEnvelope γ θ = (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![-γ θ * Real.sin θ - deriv γ θ * Real.cos θ,
        γ θ * Real.cos θ - deriv γ θ * Real.sin θ] := rfl
@[simp, grind =] theorem wulffEnvelope_zero_coord (γ : ℝ → ℝ) (θ : ℝ) :
    wulffEnvelope γ θ 0 = -γ θ * Real.sin θ - deriv γ θ * Real.cos θ := by
  rw [wulffEnvelope_def]; rfl
@[simp, grind =] theorem wulffEnvelope_one_coord (γ : ℝ → ℝ) (θ : ℝ) :
    wulffEnvelope γ θ 1 = γ θ * Real.cos θ - deriv γ θ * Real.sin θ := by
  rw [wulffEnvelope_def]; rfl

/-- Bridge to `ConvexBody.planarSupportCurve`: setting $u(\varphi) = \gamma(\varphi - \pi/2)$,
`wulffEnvelope γ θ` equals `ConvexBody.planarSupportCurve u (θ + π / 2)`. -/
theorem wulffEnvelope_eq_planarSupportCurve (γ : ℝ → ℝ) (θ : ℝ) :
    wulffEnvelope γ θ =
      ConvexBody.planarSupportCurve (fun φ ↦ γ (φ - Real.pi / 2)) (θ + Real.pi / 2) := by
  have hderiv : deriv (fun φ ↦ γ (φ - Real.pi / 2)) (θ + Real.pi / 2) = deriv γ θ := by
    rw [deriv_comp_sub_const, add_sub_cancel_right]
  refine euc2_ext ?_ ?_
  · rw [wulffEnvelope_zero_coord, ConvexBody.planarSupportCurve_def, PiLp.add_apply,
      PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, add_sub_cancel_right, hderiv,
      ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarTangentVec_zero_coord,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ring
  · rw [wulffEnvelope_one_coord, ConvexBody.planarSupportCurve_def, PiLp.add_apply,
      PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, add_sub_cancel_right, hderiv,
      ConvexBody.planarUnitVec_one_coord, ConvexBody.planarTangentVec_one_coord,
      Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    ring

/-- Inner product of `wulffEnvelope γ θ` with `wulffNormalVec θ` recovers `γ θ`. -/
@[simp, grind =]
theorem wulffEnvelope_inner_wulffNormalVec (γ : ℝ → ℝ) (θ : ℝ) :
    ⟪wulffEnvelope γ θ, wulffNormalVec θ⟫_ℝ = γ θ := by
  rw [euc2_inner, wulffEnvelope_zero_coord, wulffEnvelope_one_coord,
    wulffNormalVec_zero_coord, wulffNormalVec_one_coord]
  linear_combination γ θ * Real.sin_sq_add_cos_sq θ

/-- Inner product of `wulffEnvelope γ θ` with the inward normal `-wulffNormalVec θ` is `-γ θ`. -/
theorem wulffEnvelope_inner_neg_wulffNormalVec (γ : ℝ → ℝ) (θ : ℝ) :
    ⟪wulffEnvelope γ θ, -wulffNormalVec θ⟫_ℝ = -γ θ := by
  rw [inner_neg_right, wulffEnvelope_inner_wulffNormalVec]

/-- Inner product of `wulffEnvelope γ θ` with `polarUnitVec θ` equals `-deriv γ θ`. -/
theorem wulffEnvelope_inner_polarUnitVec (γ : ℝ → ℝ) (θ : ℝ) :
    ⟪wulffEnvelope γ θ, polarUnitVec θ⟫_ℝ = -deriv γ θ := by
  rw [euc2_inner, wulffEnvelope_zero_coord, wulffEnvelope_one_coord,
    polarUnitVec_zero_coord, polarUnitVec_one_coord]
  linear_combination -(deriv γ θ) * Real.cos_sq_add_sin_sq θ

/-- Coordinate-convention check for isotropic `γ ≡ 1` at `θ = 0`:
`⟪wulffEnvelope (fun _ ↦ 1) 0, polarUnitVec 0⟫_ℝ = 0 ≠ -1`. -/
theorem wulffEnvelope_const_one_inner_polarUnitVec_zero :
    ⟪wulffEnvelope (fun _ ↦ (1 : ℝ)) 0, polarUnitVec 0⟫_ℝ = 0 ∧
      ⟪wulffEnvelope (fun _ ↦ (1 : ℝ)) 0, polarUnitVec 0⟫_ℝ ≠ -(1 : ℝ) := by
  rw [wulffEnvelope_inner_polarUnitVec]; simp

/-- Vertical coordinate link to the anisotropic Young residual:
`(wulffEnvelope γ θ) 1 + γSP - γSV = anisotropicYoungResidual γ γSP γSV θ`. -/
theorem wulffEnvelope_one_coord_add (γ : ℝ → ℝ) (γSP γSV θ : ℝ) :
    wulffEnvelope γ θ 1 + γSP - γSV = anisotropicYoungResidual γ γSP γSV θ := by
  rw [wulffEnvelope_one_coord, anisotropicYoungResidual_def]

/-- `wulffEnvelope γ θ` lies on `η 1 = γSV - γSP` iff `AnisotropicYoungEq γ γSP γSV θ`. -/
theorem wulffEnvelope_one_coord_eq_iff_anisotropicYoungEq (γ : ℝ → ℝ) (γSP γSV θ : ℝ) :
    wulffEnvelope γ θ 1 = γSV - γSP ↔ AnisotropicYoungEq γ γSP γSV θ := by
  rw [anisotropicYoungEq_iff, ← wulffEnvelope_one_coord_add]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Derivative of the 2D Wulff envelope: `W_γ'(θ) = -(γ''(θ) + γ(θ)) • polarUnitVec θ`. -/
theorem hasDerivAt_wulffEnvelope {γ : ℝ → ℝ} {θ : ℝ}
    (hγ1 : DifferentiableAt ℝ γ θ) (hγ2 : DifferentiableAt ℝ (deriv γ) θ) :
    HasDerivAt (wulffEnvelope γ) (-(anisotropyStiffness γ θ) • polarUnitVec θ) θ := by
  have hd0 : HasDerivAt (fun t ↦ -γ t * Real.sin t - deriv γ t * Real.cos t)
      (-(anisotropyStiffness γ θ) * Real.cos θ) θ := by
    have hA : HasDerivAt (fun t ↦ -γ t * Real.sin t)
        (-deriv γ θ * Real.sin θ + -γ θ * Real.cos θ) θ :=
      hγ1.hasDerivAt.neg.mul (Real.hasDerivAt_sin θ)
    have hB : HasDerivAt (fun t ↦ deriv γ t * Real.cos t)
        (deriv (deriv γ) θ * Real.cos θ + deriv γ θ * -Real.sin θ) θ :=
      hγ2.hasDerivAt.mul (Real.hasDerivAt_cos θ)
    convert hA.sub hB using 1; rw [anisotropyStiffness_def]; ring
  have hd1 : HasDerivAt (fun t ↦ γ t * Real.cos t - deriv γ t * Real.sin t)
      (-(anisotropyStiffness γ θ) * Real.sin θ) θ := by
    have hA : HasDerivAt (fun t ↦ γ t * Real.cos t)
        (deriv γ θ * Real.cos θ + γ θ * -Real.sin θ) θ :=
      hγ1.hasDerivAt.mul (Real.hasDerivAt_cos θ)
    have hB : HasDerivAt (fun t ↦ deriv γ t * Real.sin t)
        (deriv (deriv γ) θ * Real.sin θ + deriv γ θ * Real.cos θ) θ :=
      hγ2.hasDerivAt.mul (Real.hasDerivAt_sin θ)
    convert hA.sub hB using 1; rw [anisotropyStiffness_def]; ring
  have hpi : HasDerivAt (fun t : ℝ ↦ (![-γ t * Real.sin t - deriv γ t * Real.cos t,
      γ t * Real.cos t - deriv γ t * Real.sin t] : Fin 2 → ℝ))
      (![-(anisotropyStiffness γ θ) * Real.cos θ,
        -(anisotropyStiffness γ θ) * Real.sin θ] : Fin 2 → ℝ) θ :=
    hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hd0; exact hd1]
  have hcomp :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ hpi
  have hvec : (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
      (![-(anisotropyStiffness γ θ) * Real.cos θ,
        -(anisotropyStiffness γ θ) * Real.sin θ] : Fin 2 → ℝ) =
      -(anisotropyStiffness γ θ) • polarUnitVec θ :=
    euc2_ext (by simp) (by simp)
  rwa [hvec] at hcomp

/-- 2D Wulff convex body `{η | ∀ φ, ⟪η, wulffNormalVec φ⟫_ℝ ≤ γ φ}`. -/
def planarWulffSet (γ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {η | ∀ φ, ⟪η, wulffNormalVec φ⟫_ℝ ≤ γ φ}
theorem planarWulffSet_def (γ : ℝ → ℝ) :
    planarWulffSet γ = {η | ∀ φ, ⟪η, wulffNormalVec φ⟫_ℝ ≤ γ φ} := rfl
@[simp, grind =] theorem mem_planarWulffSet {γ : ℝ → ℝ} {η : EuclideanSpace ℝ (Fin 2)} :
    η ∈ planarWulffSet γ ↔ ∀ φ, ⟪η, wulffNormalVec φ⟫_ℝ ≤ γ φ := Iff.rfl

theorem isClosed_planarWulffSet (γ : ℝ → ℝ) : IsClosed (planarWulffSet γ) := by
  have heq : planarWulffSet γ =
      ⋂ φ : ℝ, {η : EuclideanSpace ℝ (Fin 2) | ⟪η, wulffNormalVec φ⟫_ℝ ≤ γ φ} := by
    ext η; simp [planarWulffSet_def]
  rw [heq]
  exact isClosed_iInter fun φ ↦ isClosed_le (continuous_id.inner continuous_const) continuous_const

theorem convex_planarWulffSet (γ : ℝ → ℝ) : Convex ℝ (planarWulffSet γ) := fun η₁ h₁ η₂ h₂ a b ha hb
    hab φ ↦ by
  rw [mem_planarWulffSet] at h₁ h₂
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc a * ⟪η₁, wulffNormalVec φ⟫_ℝ + b * ⟪η₂, wulffNormalVec φ⟫_ℝ
      ≤ a * γ φ + b * γ φ :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁ φ) ha) (mul_le_mul_of_nonneg_left (h₂ φ) hb)
    _ = γ φ := by linear_combination γ φ * hab

/-- The 2D Wulff shape `wulffShapeSet Γ` of a positively 1-homogeneous `Γ` positive on `S¹`
equals `planarWulffSet (fun θ ↦ Γ (wulffNormalVec θ))`. -/
theorem wulffShapeSet_eq_planarWulffSet {Γ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hhom : ∀ {t : ℝ}, 0 ≤ t → ∀ ξ, Γ (t • ξ) = t * Γ ξ)
    (hpos : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 < Γ u) :
    wulffShapeSet Γ = planarWulffSet (fun θ ↦ Γ (wulffNormalVec θ)) := by
  ext η; rw [mem_wulffShapeSet, mem_planarWulffSet]; constructor
  · intro hη φ
    have hΓpos : 0 < Γ (wulffNormalVec φ) :=
      hpos _ (by rw [mem_sphere_zero_iff_norm, norm_wulffNormalVec])
    have hmem : (Γ (wulffNormalVec φ))⁻¹ • wulffNormalVec φ ∈ frankDiagram Γ := by
      rw [mem_frankDiagram, hhom (inv_nonneg.mpr hΓpos.le), inv_mul_cancel₀ hΓpos.ne']
    have hineq := hη _ hmem
    rw [real_inner_smul_right] at hineq
    exact (inv_mul_le_one₀ hΓpos).mp hineq
  · intro hη ξ hξ
    rw [mem_frankDiagram] at hξ
    by_cases hξ0 : ξ = 0
    · simp [hξ0]
    have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have hunit : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξn.le), inv_mul_cancel₀ hξn.ne']
    have hsq : (‖ξ‖⁻¹ • ξ) 0 ^ 2 + (‖ξ‖⁻¹ • ξ) 1 ^ 2 = 1 := by
      rw [← euc2_norm_sq, hunit, one_pow]
    set z : ℂ := ⟨(‖ξ‖⁻¹ • ξ) 1, -((‖ξ‖⁻¹ • ξ) 0)⟩
    have hzn : ‖z‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      change √((‖ξ‖⁻¹ • ξ) 1 ^ 2 + (-((‖ξ‖⁻¹ • ξ) 0)) ^ 2) = 1
      rw [neg_sq, add_comm, hsq, Real.sqrt_one]
    have hz_ne : z ≠ 0 := fun h0' ↦ by rw [h0', norm_zero] at hzn; norm_num at hzn
    have hw : wulffNormalVec z.arg = ‖ξ‖⁻¹ • ξ := by
      refine euc2_ext ?_ ?_
      · rw [wulffNormalVec_zero_coord, Complex.sin_arg, hzn, div_one]
        change -(-((‖ξ‖⁻¹ • ξ) 0)) = _; ring
      · rw [wulffNormalVec_one_coord, Complex.cos_arg hz_ne, hzn, div_one]
    have hξ_eq : ξ = ‖ξ‖ • wulffNormalVec z.arg := by
      rw [hw, smul_smul, mul_inv_cancel₀ hξn.ne', one_smul]
    rw [hξ_eq, real_inner_smul_right]
    calc ‖ξ‖ * ⟪η, wulffNormalVec z.arg⟫_ℝ
        ≤ ‖ξ‖ * Γ (wulffNormalVec z.arg) := mul_le_mul_of_nonneg_left (hη z.arg) hξn.le
      _ = Γ ξ := by rw [← hhom hξn.le (wulffNormalVec z.arg), ← hξ_eq]
      _ ≤ 1 := hξ

end PlanarWulffEnvelope

end WulffGeometry

/-! ### 4. Anisotropy classification, Figure 2 benchmarks, and crystalline regularizations -/

section Classification

/-- Isotropic surface energy: $\gamma \equiv c$ for some constant $c > 0$. -/
def IsIsotropicAnisotropy (γ : ℝ → ℝ) : Prop := ∃ c > 0, ∀ θ, γ θ = c

/-- Weak anisotropy: $\gamma$ is $C^2$, $2\pi$-periodic, strictly positive, and satisfies
$\gamma''(\theta) + \gamma(\theta) > 0$ for all $\theta \in \mathbb{R}$. -/
def IsWeaklyAnisotropic (γ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 γ ∧ Function.Periodic γ (2 * Real.pi) ∧ (∀ θ, 0 < γ θ) ∧
    ∀ θ, 0 < anisotropyStiffness γ θ

/-- Strong anisotropy: $\gamma''(\theta) + \gamma(\theta) < 0$ at some angle $\theta$. -/
def IsStronglyAnisotropic (γ : ℝ → ℝ) : Prop := ∃ θ, anisotropyStiffness γ θ < 0

/-- Every isotropic anisotropy is weakly anisotropic. -/
theorem IsIsotropicAnisotropy.isWeaklyAnisotropic {γ : ℝ → ℝ}
    (hγ : IsIsotropicAnisotropy γ) : IsWeaklyAnisotropic γ := by
  rcases hγ with ⟨c, hc, hconst⟩
  rw [show γ = fun _ ↦ c from funext hconst]
  exact ⟨contDiff_const, fun _ ↦ rfl, fun _ ↦ hc, fun _ ↦ by simpa using hc⟩

/-- A weakly anisotropic surface energy cannot be strongly anisotropic. -/
theorem IsWeaklyAnisotropic.not_isStronglyAnisotropic {γ : ℝ → ℝ}
    (hγ : IsWeaklyAnisotropic γ) : ¬ IsStronglyAnisotropic γ := by
  rintro ⟨θ, hlt⟩; exact absurd (hγ.2.2.2 θ) (not_lt_of_gt hlt)

theorem IsWeaklyAnisotropic.isStableAnisotropyAt {γ : ℝ → ℝ}
    (hγ : IsWeaklyAnisotropic γ) (θ : ℝ) : IsStableAnisotropyAt γ θ := (hγ.2.2.2 θ).le

/-- The $2\pi$-periodic function $u(\varphi) = \gamma(\varphi - \pi/2)$ associated to a weakly
anisotropic $\gamma$ satisfies `ConvexBody.IsPlanarSupportFun`. -/
theorem isPlanarSupportFun_shift {γ : ℝ → ℝ} (hγ : IsWeaklyAnisotropic γ) :
    ConvexBody.IsPlanarSupportFun (fun φ ↦ γ (φ - Real.pi / 2)) := by
  rw [ConvexBody.isPlanarSupportFun_def]
  refine ⟨fun φ ↦ hγ.2.2.1 _, fun φ ↦ ?_, hγ.1.comp (contDiff_id.sub contDiff_const),
    fun φ ↦ ?_⟩
  · simpa [sub_add_eq_add_sub] using hγ.2.1 (φ - Real.pi / 2)
  · have hd1 : deriv (fun s ↦ γ (s - Real.pi / 2)) = fun s ↦ deriv γ (s - Real.pi / 2) :=
      funext fun s ↦ deriv_comp_sub_const γ (Real.pi / 2) s
    rw [hd1, deriv_comp_sub_const]
    exact hγ.2.2.2 (φ - Real.pi / 2)

/-- For weakly anisotropic `γ`, `ConvexBody.planarSupportBody` of `γ (· - π/2)` equals
`planarWulffSet γ`. -/
theorem coe_planarSupportBody_shift {γ : ℝ → ℝ} (hγ : IsWeaklyAnisotropic γ) :
    (ConvexBody.planarSupportBody (fun φ ↦ γ (φ - Real.pi / 2))
      (isPlanarSupportFun_shift hγ) : Set (EuclideanSpace ℝ (Fin 2))) = planarWulffSet γ := by
  ext η; rw [SetLike.mem_coe, ConvexBody.mem_planarSupportBody, mem_planarWulffSet]; constructor
  · intro hη φ
    simpa [wulffNormalVec_eq_polarUnitVec_add_pi_div_two, polarUnitVec_def] using
      hη (φ + Real.pi / 2)
  · intro hη φ
    have hv : ConvexBody.planarUnitVec φ = wulffNormalVec (φ - Real.pi / 2) := by
      rw [← polarUnitVec_def, wulffNormalVec_eq_polarUnitVec_add_pi_div_two, sub_add_cancel]
    rw [hv]; exact hη (φ - Real.pi / 2)

/-- For weakly anisotropic `γ`, `wulffEnvelope γ θ ∈ planarWulffSet γ`. -/
theorem wulffEnvelope_mem_planarWulffSet {γ : ℝ → ℝ} (hγ : IsWeaklyAnisotropic γ) (θ : ℝ) :
    wulffEnvelope γ θ ∈ planarWulffSet γ := by
  rw [← coe_planarSupportBody_shift hγ, wulffEnvelope_eq_planarSupportCurve]
  exact ConvexBody.planarSupportCurve_mem_planarSupportBody (isPlanarSupportFun_shift hγ)
    (θ + Real.pi / 2)

/-- For weakly anisotropic `γ`, `wulffEnvelope γ θ ∈ frontier (planarWulffSet γ)`. -/
theorem wulffEnvelope_mem_frontier_planarWulffSet {γ : ℝ → ℝ} (hγ : IsWeaklyAnisotropic γ)
    (θ : ℝ) : wulffEnvelope γ θ ∈ frontier (planarWulffSet γ) := by
  rw [frontier_eq_closure_inter_closure, (isClosed_planarWulffSet γ).closure_eq]
  refine ⟨wulffEnvelope_mem_planarWulffSet hγ θ, mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let η : EuclideanSpace ℝ (Fin 2) := wulffEnvelope γ θ + (r / 2) • wulffNormalVec θ
  refine ⟨η, hball ?_, fun hmem ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    simpa [η, norm_smul, Real.norm_of_nonneg (half_pos hr).le, norm_wulffNormalVec] using
      half_lt_self hr
  · have hle : ⟪η, wulffNormalVec θ⟫_ℝ ≤ γ θ := hmem θ
    have heq : ⟪η, wulffNormalVec θ⟫_ℝ = γ θ + r / 2 := by
      simp [η, inner_add_left, real_inner_smul_left, wulffEnvelope_inner_wulffNormalVec]
    linarith

private lemma euc2_eq_of_inner_polarUnitVec_wulffNormalVec
    {x y : EuclideanSpace ℝ (Fin 2)} (θ : ℝ)
    (h1 : ⟪x, polarUnitVec θ⟫_ℝ = ⟪y, polarUnitVec θ⟫_ℝ)
    (h2 : ⟪x, wulffNormalVec θ⟫_ℝ = ⟪y, wulffNormalVec θ⟫_ℝ) : x = y := by
  rw [euc2_inner, euc2_inner, polarUnitVec_zero_coord, polarUnitVec_one_coord] at h1
  rw [euc2_inner, euc2_inner, wulffNormalVec_zero_coord, wulffNormalVec_one_coord] at h2
  have hc := Real.cos_sq_add_sin_sq θ
  refine euc2_ext ?_ ?_
  · linear_combination Real.cos θ * h1 - Real.sin θ * h2 - (x 0 - y 0) * hc
  · linear_combination Real.sin θ * h1 + Real.cos θ * h2 - (x 1 - y 1) * hc

private lemma exists_shift_two_pi_Icc (θ : ℝ) :
    ∃ k : ℤ, θ - k * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
  refine ⟨⌊θ / (2 * Real.pi)⌋, ?_, ?_⟩
  · have hle := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))
    linarith
  · have hlt := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
    linarith

/-- For weakly anisotropic `γ`, `wulffEnvelope γ` parameterizes `frontier (planarWulffSet γ)`. -/
theorem frontier_planarWulffSet_eq_range_wulffEnvelope {γ : ℝ → ℝ}
    (hγ : IsWeaklyAnisotropic γ) :
    frontier (planarWulffSet γ) = Set.range (wulffEnvelope γ) := by
  refine Subset.antisymm ?_ (range_subset_iff.mpr (wulffEnvelope_mem_frontier_planarWulffSet hγ))
  intro η hη
  have hη_mem : η ∈ planarWulffSet γ :=
    (isClosed_planarWulffSet γ).closure_eq ▸ frontier_subset_closure hη
  let g : ℝ → ℝ := fun φ ↦ ⟪η, wulffNormalVec φ⟫_ℝ - γ φ
  have hg_deriv : ∀ φ, HasDerivAt g (⟪η, -polarUnitVec φ⟫_ℝ - deriv γ φ) φ := fun φ ↦ by
    have hL : HasDerivAt (fun s ↦ ⟪η, wulffNormalVec s⟫_ℝ) ⟪η, -polarUnitVec φ⟫_ℝ φ := by
      have hd :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) η).hasFDerivAt.comp_hasDerivAt φ
          (hasDerivAt_wulffNormalVec φ)
      convert hd using 1
      · ext s; simp [InnerProductSpace.toDual_apply_apply]
      · simp [InnerProductSpace.toDual_apply_apply]
    exact hL.sub ((hγ.1.differentiable (by norm_num) φ).hasDerivAt)
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun φ ↦ (hg_deriv φ).continuousAt
  obtain ⟨φ₀, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, Real.two_pi_pos.le⟩ hg_cont.continuousOn
  have hg_per : Function.Periodic g (2 * Real.pi) := fun φ ↦ by
    simp only [g, wulffNormalVec_add_two_pi, hγ.2.1 φ]
  have hmax_all : ∀ φ : ℝ, g φ ≤ g φ₀ := fun φ ↦ by
    obtain ⟨k, hk⟩ := exists_shift_two_pi_Icc φ
    have hshift : g φ = g (φ - k * (2 * Real.pi)) := by
      conv_lhs => rw [show φ = (φ - k * (2 * Real.pi)) + k * (2 * Real.pi) by ring]
      simpa [mul_comm] using hg_per.int_mul k (φ - k * (2 * Real.pi))
    rw [hshift]; exact hmax hk
  have hg_eq_zero : g φ₀ = 0 := by
    by_contra hne
    have hr : 0 < -g φ₀ := neg_pos.mpr (lt_of_le_of_ne (sub_nonpos.mpr (hη_mem φ₀)) hne)
    have hball : Metric.ball η (-g φ₀) ⊆ planarWulffSet γ := fun y hy φ ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have h1 : ⟪η, wulffNormalVec φ⟫_ℝ ≤ γ φ - (-g φ₀) := by
        have hle := hmax_all φ; dsimp [g] at hle; linarith
      have h2 : ⟪y - η, wulffNormalVec φ⟫_ℝ < -g φ₀ := by
        calc ⟪y - η, wulffNormalVec φ⟫_ℝ ≤ ‖y - η‖ * ‖wulffNormalVec φ‖ := real_inner_le_norm _ _
          _ = ‖y - η‖ := by rw [norm_wulffNormalVec, mul_one]
          _ < -g φ₀ := hy
      have h3 : ⟪y, wulffNormalVec φ⟫_ℝ =
          ⟪η, wulffNormalVec φ⟫_ℝ + ⟪y - η, wulffNormalVec φ⟫_ℝ := by
        rw [← inner_add_left, add_sub_cancel]
      linarith
    exact hη.2 (mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.ball_mem_nhds η hr) hball))
  have hloc : IsLocalMax g φ₀ := Filter.Eventually.of_forall hmax_all
  have hderiv0 : deriv g φ₀ = 0 := hloc.deriv_eq_zero
  rw [(hg_deriv φ₀).deriv, inner_neg_right] at hderiv0
  refine ⟨φ₀, (euc2_eq_of_inner_polarUnitVec_wulffNormalVec φ₀ ?_ ?_).symm⟩
  · rw [wulffEnvelope_inner_polarUnitVec]; linarith
  · rw [wulffEnvelope_inner_wulffNormalVec]; exact sub_eq_zero.mp hg_eq_zero

/-- Winterbottom construction: truncating `planarWulffSet γ` by `{η | -(γSP - γSV) ≤ η 1}`. -/
def winterbottomSet (γ : ℝ → ℝ) (γSP γSV : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  planarWulffSet γ ∩ {η | -(γSP - γSV) ≤ η 1}
theorem winterbottomSet_def (γ : ℝ → ℝ) (γSP γSV : ℝ) :
    winterbottomSet γ γSP γSV = planarWulffSet γ ∩ {η | -(γSP - γSV) ≤ η 1} := rfl
@[simp, grind =] theorem mem_winterbottomSet {γ : ℝ → ℝ} {γSP γSV : ℝ}
    {η : EuclideanSpace ℝ (Fin 2)} :
    η ∈ winterbottomSet γ γSP γSV ↔
      (∀ θ, ⟪η, wulffNormalVec θ⟫_ℝ ≤ γ θ) ∧ -(γSP - γSV) ≤ η 1 := Iff.rfl

theorem isClosed_winterbottomSet (γ : ℝ → ℝ) (γSP γSV : ℝ) :
    IsClosed (winterbottomSet γ γSP γSV) :=
  (isClosed_planarWulffSet γ).inter
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

theorem convex_winterbottomSet (γ : ℝ → ℝ) (γSP γSV : ℝ) :
    Convex ℝ (winterbottomSet γ γSP γSV) := by
  refine (convex_planarWulffSet γ).inter fun η₁ h₁ η₂ h₂ a b ha hb hab ↦ ?_
  change -(γSP - γSV) ≤ (a • η₁ + b • η₂) 1
  change -(γSP - γSV) ≤ η₁ 1 at h₁
  change -(γSP - γSV) ≤ η₂ 1 at h₂
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  calc -(γSP - γSV) = a * -(γSP - γSV) + b * -(γSP - γSV) := by rw [← add_mul, hab, one_mul]
    _ ≤ a * η₁ 1 + b * η₂ 1 :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

/-- For weakly anisotropic `γ`, `wulffEnvelope γ θ ∈ winterbottomSet γ γSP γSV` iff
`0 ≤ anisotropicYoungResidual γ γSP γSV θ`. -/
theorem wulffEnvelope_mem_winterbottomSet_iff {γ : ℝ → ℝ} (hγ : IsWeaklyAnisotropic γ)
    (γSP γSV θ : ℝ) :
    wulffEnvelope γ θ ∈ winterbottomSet γ γSP γSV ↔
      0 ≤ anisotropicYoungResidual γ γSP γSV θ := by
  rw [mem_winterbottomSet, ← wulffEnvelope_one_coord_add]
  exact ⟨fun h ↦ by linarith [h.2],
    fun h ↦ ⟨fun φ ↦ wulffEnvelope_mem_planarWulffSet hγ θ φ, by linarith⟩⟩

/-- Benchmark $m$-fold anisotropy $\gamma(\theta) = 1 + \beta \cos(m\theta)$. -/
noncomputable def mFoldAnisotropy (β : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  1 + β * Real.cos ((m : ℝ) * θ)
theorem mFoldAnisotropy_def (β : ℝ) (m : ℕ) (θ : ℝ) :
    mFoldAnisotropy β m θ = 1 + β * Real.cos ((m : ℝ) * θ) := rfl
theorem contDiff_mFoldAnisotropy (β : ℝ) (m : ℕ) : ContDiff ℝ 2 (mFoldAnisotropy β m) :=
  contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
theorem periodic_mFoldAnisotropy (β : ℝ) (m : ℕ) :
    Function.Periodic (mFoldAnisotropy β m) (2 * Real.pi) := fun θ ↦ by
  simp only [mFoldAnisotropy_def, mul_add, Real.cos_add_nat_mul_two_pi]

private lemma deriv_mFoldAnisotropy (β : ℝ) (m : ℕ) :
    deriv (mFoldAnisotropy β m) = fun θ ↦ -β * (m : ℝ) * Real.sin ((m : ℝ) * θ) := by
  ext θ
  have hmul : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) θ := by
    simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
  have hcos := ((Real.hasDerivAt_cos ((m : ℝ) * θ)).comp θ hmul).const_mul β
  have hd : HasDerivAt (mFoldAnisotropy β m) (-β * (m : ℝ) * Real.sin ((m : ℝ) * θ)) θ := by
    convert (hasDerivAt_const θ (1 : ℝ)).add hcos using 1
    · ext t; simp [mFoldAnisotropy_def]
    · ring
  exact hd.deriv

/-- Stiffness of `mFoldAnisotropy β m`: `1 + β * (1 - m ^ 2) * cos (m * θ)`. -/
theorem anisotropyStiffness_mFoldAnisotropy (β : ℝ) (m : ℕ) (θ : ℝ) :
    anisotropyStiffness (mFoldAnisotropy β m) θ =
      1 + β * (1 - (m : ℝ) ^ 2) * Real.cos ((m : ℝ) * θ) := by
  have hmul : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) θ := by
    simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
  have hsin := ((Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ hmul).const_mul (-β * (m : ℝ))
  have hd2 : HasDerivAt (deriv (mFoldAnisotropy β m))
      (-β * (m : ℝ) ^ 2 * Real.cos ((m : ℝ) * θ)) θ := by
    rw [deriv_mFoldAnisotropy]
    convert hsin using 1
    · ext t; simp
    · ring
  rw [anisotropyStiffness_def, hd2.deriv, mFoldAnisotropy_def]; ring

/-- Case (A) ($\beta = 0$): isotropic. -/
theorem isIsotropicAnisotropy_mFoldAnisotropy_zero (m : ℕ) :
    IsIsotropicAnisotropy (mFoldAnisotropy 0 m) :=
  ⟨1, zero_lt_one, fun θ ↦ by simp [mFoldAnisotropy_def]⟩

/-- Case (B) ($\beta = 0.05, m = 4$): weakly anisotropic. -/
theorem isWeaklyAnisotropic_mFoldAnisotropy_four :
    IsWeaklyAnisotropic (mFoldAnisotropy (1 / 20) 4) := by
  refine ⟨contDiff_mFoldAnisotropy _ _, periodic_mFoldAnisotropy _ _, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · rw [mFoldAnisotropy_def]; linarith [Real.neg_one_le_cos ((4 : ℝ) * θ)]
  · rw [anisotropyStiffness_mFoldAnisotropy]; norm_num; linarith [Real.cos_le_one ((4 : ℝ) * θ)]

/-- Case (C) ($\beta = 0.25, m = 4$): strongly anisotropic. -/
theorem isStronglyAnisotropic_mFoldAnisotropy_four :
    IsStronglyAnisotropic (mFoldAnisotropy (1 / 4) 4) :=
  ⟨0, by rw [anisotropyStiffness_mFoldAnisotropy]; norm_num⟩

/-- Case (D) ($\beta = 0.25, m = 6$): strongly anisotropic. -/
theorem isStronglyAnisotropic_mFoldAnisotropy_six :
    IsStronglyAnisotropic (mFoldAnisotropy (1 / 4) 6) :=
  ⟨0, by rw [anisotropyStiffness_mFoldAnisotropy]; norm_num⟩

/-- Ear self-intersection witness for Case (D) ($\beta = 0.25, m = 6$): there exists
$\theta_0 \in (\pi / 12, \pi / 6)$ with `wulffEnvelope γ (-θ₀) = wulffEnvelope γ θ₀`. -/
theorem wulffEnvelope_mFoldAnisotropy_six_self_intersect :
    ∃ θ₀ ∈ Ioo (Real.pi / 12) (Real.pi / 6),
      wulffEnvelope (mFoldAnisotropy (1 / 4) 6) (-θ₀) =
        wulffEnvelope (mFoldAnisotropy (1 / 4) 6) θ₀ := by
  let γ := mFoldAnisotropy (1 / 4) 6
  let x : ℝ → ℝ := fun θ ↦ wulffEnvelope γ θ 0
  have hx_eq : ∀ θ, x θ = -(1 + (1 / 4 : ℝ) * Real.cos (6 * θ)) * Real.sin θ +
      (3 / 2 : ℝ) * Real.sin (6 * θ) * Real.cos θ := fun θ ↦ by
    simp only [x, wulffEnvelope_zero_coord, γ, mFoldAnisotropy_def, deriv_mFoldAnisotropy]
    norm_num
  have hx_cont : Continuous x := by
    rw [show x = fun θ ↦ -(1 + (1 / 4 : ℝ) * Real.cos (6 * θ)) * Real.sin θ +
        (3 / 2 : ℝ) * Real.sin (6 * θ) * Real.cos θ from funext hx_eq]
    fun_prop
  have hpi12_lt : Real.sin (Real.pi / 12) < Real.cos (Real.pi / 12) := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hcos_pi12 : 0 < Real.cos (Real.pi / 12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hx_pos : 0 < x (Real.pi / 12) := by
    rw [hx_eq, show (6 : ℝ) * (Real.pi / 12) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; linarith
  have hx_neg : x (Real.pi / 6) < 0 := by
    rw [hx_eq, show (6 : ℝ) * (Real.pi / 6) = Real.pi by ring,
      Real.cos_pi, Real.sin_pi, Real.sin_pi_div_six]; norm_num
  obtain ⟨θ₀, hθ₀, hx₀⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos])
    hx_cont.continuousOn ⟨hx_neg.le, hx_pos.le⟩
  refine ⟨θ₀, ⟨lt_of_le_of_ne hθ₀.1 (fun h ↦ by rw [h, hx₀] at hx_pos; exact lt_irrefl _ hx_pos),
    lt_of_le_of_ne hθ₀.2 (fun h ↦ by rw [← h, hx₀] at hx_neg; exact lt_irrefl _ hx_neg)⟩,
    euc2_ext ?_ ?_⟩
  · have hneg : x (-θ₀) = -x θ₀ := by
      rw [hx_eq, hx_eq]
      simp only [mul_neg, Real.cos_neg, Real.sin_neg]; ring
    change x (-θ₀) = x θ₀; rw [hneg, hx₀, neg_zero]
  · simp only [wulffEnvelope_one_coord, mFoldAnisotropy_def, deriv_mFoldAnisotropy,
      Nat.cast_ofNat, mul_neg, Real.cos_neg, Real.sin_neg]
    ring

/-- Crystalline $\ell^1$ anisotropy $\gamma(x_0, x_1) = |x_0| + |x_1|$ on $\mathbb{R}^2$. -/
def crystallineL1Anisotropy (x : EuclideanSpace ℝ (Fin 2)) : ℝ := |x 0| + |x 1|
theorem crystallineL1Anisotropy_def (x : EuclideanSpace ℝ (Fin 2)) :
    crystallineL1Anisotropy x = |x 0| + |x 1| := rfl

/-- `crystallineL1Anisotropy` is an anisotropic norm on $\mathbb{R}^2$. -/
theorem isAnisotropicNorm_crystallineL1Anisotropy :
    HypersurfaceRigidity.IsAnisotropicNorm crystallineL1Anisotropy := by
  refine ⟨fun x ↦ add_nonneg (abs_nonneg _) (abs_nonneg _), fun x hx ↦ ?_,
    fun t ht x ↦ ?_, fun x y ↦ ?_⟩
  · rw [crystallineL1Anisotropy_def] at hx
    exact euc2_ext (abs_eq_zero.mp (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)]))
      (abs_eq_zero.mp (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)]))
  · simp only [crystallineL1Anisotropy_def, PiLp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg ht]; ring
  · simp only [crystallineL1Anisotropy_def, PiLp.add_apply]
    linarith [abs_add_le (x 0) (y 0), abs_add_le (x 1) (y 1)]

/-- The Wulff shape of `crystallineL1Anisotropy` is the unit square `[-1, 1]^2`. -/
theorem wulffShapeSet_crystallineL1Anisotropy :
    wulffShapeSet crystallineL1Anisotropy =
      {η : EuclideanSpace ℝ (Fin 2) | |η 0| ≤ 1 ∧ |η 1| ≤ 1} := by
  ext η; rw [mem_wulffShapeSet, mem_ofPred_eq]; constructor
  · intro hη
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
    have i0p := hη e0 (by simp [e0, crystallineL1Anisotropy_def])
    have i0n := hη (-e0) (by simp [e0, crystallineL1Anisotropy_def])
    have i1p := hη e1 (by simp [e1, crystallineL1Anisotropy_def])
    have i1n := hη (-e1) (by simp [e1, crystallineL1Anisotropy_def])
    simp only [euc2_inner, e0, e1, PiLp.neg_apply] at i0p i0n i1p i1n
    simp at i0p i0n i1p i1n
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h0, h1⟩ ξ hξ
    rw [mem_frankDiagram, crystallineL1Anisotropy_def] at hξ
    rw [euc2_inner]
    calc η 0 * ξ 0 + η 1 * ξ 1 ≤ |η 0 * ξ 0| + |η 1 * ξ 1| :=
          add_le_add (le_abs_self _) (le_abs_self _)
      _ = |η 0| * |ξ 0| + |η 1| * |ξ 1| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |ξ 0| + 1 * |ξ 1| :=
          add_le_add (mul_le_mul_of_nonneg_right h0 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
      _ ≤ 1 := by linarith

/-- Regularized crystalline anisotropy
$\gamma_\varepsilon(x_0, x_1) = \sqrt{\varepsilon^2 + x_0^2} + \sqrt{\varepsilon^2 + x_1^2}$. -/
noncomputable def regularizedCrystallineAnisotropy (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (ε ^ 2 + x 0 ^ 2) + Real.sqrt (ε ^ 2 + x 1 ^ 2)
theorem regularizedCrystallineAnisotropy_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    regularizedCrystallineAnisotropy ε x =
      Real.sqrt (ε ^ 2 + x 0 ^ 2) + Real.sqrt (ε ^ 2 + x 1 ^ 2) := rfl

theorem contDiff_regularizedCrystallineAnisotropy {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ ⊤ (regularizedCrystallineAnisotropy ε) := by
  have hpos : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)), ε ^ 2 + x i ^ 2 ≠ 0 := fun i x ↦
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hε) (sq_nonneg _))
  exact ((contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2)).sqrt
      (hpos 0)).add
    ((contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).sqrt
      (hpos 1))

theorem regularizedCrystallineAnisotropy_pos {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 < regularizedCrystallineAnisotropy ε x := by
  rw [regularizedCrystallineAnisotropy_def]
  exact add_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))

private lemma abs_sqrt_sq_add_sq_sub_abs_le (ε a : ℝ) :
    abs (Real.sqrt (ε ^ 2 + a ^ 2) - |a|) ≤ |ε| := by
  have hlo : |a| ≤ Real.sqrt (ε ^ 2 + a ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hhi : Real.sqrt (ε ^ 2 + a ^ 2) ≤ |a| + |ε| := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [abs_nonneg a, abs_nonneg ε, sq_abs a, sq_abs ε]⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform convergence bound on $\mathbb{R}^2$:
`|(regularizedCrystallineAnisotropy ε x) - crystallineL1Anisotropy x| ≤ 2 * |ε|`. -/
theorem abs_regularizedCrystallineAnisotropy_sub_le (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    |regularizedCrystallineAnisotropy ε x - crystallineL1Anisotropy x| ≤ 2 * |ε| := by
  rw [regularizedCrystallineAnisotropy_def, crystallineL1Anisotropy_def]
  have hdiff : Real.sqrt (ε ^ 2 + x 0 ^ 2) + Real.sqrt (ε ^ 2 + x 1 ^ 2) - (|x 0| + |x 1|) =
      (Real.sqrt (ε ^ 2 + x 0 ^ 2) - |x 0|) + (Real.sqrt (ε ^ 2 + x 1 ^ 2) - |x 1|) := by ring
  rw [hdiff]
  calc abs ((Real.sqrt (ε ^ 2 + x 0 ^ 2) - |x 0|) + (Real.sqrt (ε ^ 2 + x 1 ^ 2) - |x 1|))
      ≤ abs (Real.sqrt (ε ^ 2 + x 0 ^ 2) - |x 0|) +
          abs (Real.sqrt (ε ^ 2 + x 1 ^ 2) - |x 1|) := abs_add_le _ _
    _ ≤ |ε| + |ε| :=
        add_le_add (abs_sqrt_sq_add_sq_sub_abs_le ε (x 0)) (abs_sqrt_sq_add_sq_sub_abs_le ε (x 1))
    _ = 2 * |ε| := by ring

end Classification

/-! ### 5. Weighted mean curvature flow, elliptic anisotropy, and self-similar shrinking -/

section FlowAndSelfSimilar

/-- Normal velocity law of weighted mean curvature flow:
$V_\perp = -\mu(\theta) \kappa (\gamma''(\theta) + \gamma(\theta)) + C$. -/
noncomputable def weightedMCFVelocity (μ γ : ℝ → ℝ) (κ θ C : ℝ) : ℝ :=
  -μ θ * κ * anisotropyStiffness γ θ + C
theorem weightedMCFVelocity_def (μ γ : ℝ → ℝ) (κ θ C : ℝ) :
    weightedMCFVelocity μ γ κ θ C = -μ θ * κ * anisotropyStiffness γ θ + C := rfl

/-- Stationary condition `weightedMCFVelocity μ γ κ θ (μ θ * C) = 0` matches equilibrium
curvature balance when `μ θ ≠ 0`. -/
theorem weightedMCFVelocity_eq_zero_iff {μ γ : ℝ → ℝ} {κ θ C : ℝ} (hμ : μ θ ≠ 0) :
    weightedMCFVelocity μ γ κ θ (μ θ * C) = 0 ↔ κ * anisotropyStiffness γ θ = C := by
  rw [weightedMCFVelocity_def]; constructor
  · intro h
    have hmul : μ θ * (-(κ * anisotropyStiffness γ θ) + C) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hμ]
  · intro h; linear_combination -μ θ * h

/-- Elliptic anisotropy $\gamma(x_0, x_1) = \sqrt{(a x_0)^2 + (b x_1)^2}$. -/
noncomputable def ellipticAnisotropy (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt ((a * x 0) ^ 2 + (b * x 1) ^ 2)
theorem ellipticAnisotropy_def (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ellipticAnisotropy a b x = Real.sqrt ((a * x 0) ^ 2 + (b * x 1) ^ 2) := rfl
@[simp, grind =] theorem ellipticAnisotropy_sq (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ellipticAnisotropy a b x ^ 2 = (a * x 0) ^ 2 + (b * x 1) ^ 2 := Real.sq_sqrt (by positivity)

private lemma ellipticAnisotropy_eq_norm_diagOp (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ellipticAnisotropy a b x = ‖diagOp a b x‖ := by
  rw [ellipticAnisotropy_def, ← Real.sqrt_sq (norm_nonneg (diagOp a b x)), euc2_norm_sq,
    diagOp_apply_zero, diagOp_apply_one]

/-- For `a > 0` and `b > 0`, `ellipticAnisotropy a b` is an anisotropic norm on $\mathbb{R}^2$. -/
theorem isAnisotropicNorm_ellipticAnisotropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HypersurfaceRigidity.IsAnisotropicNorm (ellipticAnisotropy a b) := by
  refine ⟨fun x ↦ Real.sqrt_nonneg _, fun x hx ↦ ?_, fun t ht x ↦ ?_, fun x y ↦ ?_⟩
  · rwa [ellipticAnisotropy_eq_norm_diagOp, norm_eq_zero,
      diagOp_eq_zero_iff ha.ne' hb.ne'] at hx
  · simp_rw [ellipticAnisotropy_eq_norm_diagOp]
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht]
  · simp_rw [ellipticAnisotropy_eq_norm_diagOp, map_add]; exact norm_add_le _ _

/-- Closed-form dual norm of `ellipticAnisotropy a b` for `a > 0` and `b > 0`. -/
theorem dualNorm_ellipticAnisotropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (η : EuclideanSpace ℝ (Fin 2)) :
    HypersurfaceRigidity.dualNorm (ellipticAnisotropy a b) η =
      Real.sqrt ((η 0 / a) ^ 2 + (η 1 / b) ^ 2) := by
  have himg : ((fun v ↦ ⟪η, v⟫_ℝ) '' {v | ellipticAnisotropy a b v ≤ 1}) =
      ((fun w ↦ ⟪diagOp a⁻¹ b⁻¹ η, w⟫_ℝ) '' {w | ‖w‖ ≤ 1}) := by
    ext r; simp only [mem_image, mem_ofPred_eq, ellipticAnisotropy_eq_norm_diagOp]; constructor
    · rintro ⟨v, hv, rfl⟩; refine ⟨diagOp a b v, hv, ?_⟩
      simp only [euc2_inner, diagOp_apply_zero, diagOp_apply_one]; field_simp [ha.ne', hb.ne']
    · rintro ⟨w, hw, rfl⟩; refine ⟨diagOp a⁻¹ b⁻¹ w, ?_, ?_⟩
      · rwa [diagOp_comp_apply, mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ hb.ne', diagOp_one_one]
      · simp only [euc2_inner, diagOp_apply_zero, diagOp_apply_one]; field_simp [ha.ne', hb.ne']
  rw [HypersurfaceRigidity.dualNorm_def, himg, ← HypersurfaceRigidity.dualNorm_def,
    HypersurfaceRigidity.dualNorm_norm, ← Real.sqrt_sq (norm_nonneg _), euc2_norm_sq,
    diagOp_apply_zero, diagOp_apply_one]
  congr 1; simp only [inv_mul_eq_div]

/-- Exact dual Wulff shape:
`wulffShapeSet (ellipticAnisotropy a b) = {(η 0 / a)^2 + (η 1 / b)^2 ≤ 1}`. -/
theorem wulffShapeSet_ellipticAnisotropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    wulffShapeSet (ellipticAnisotropy a b) =
      {η : EuclideanSpace ℝ (Fin 2) | (η 0 / a) ^ 2 + (η 1 / b) ^ 2 ≤ 1} := by
  rw [wulffShapeSet_eq_wulffShape (isAnisotropicNorm_ellipticAnisotropy ha hb)]
  ext η
  rw [HypersurfaceRigidity.mem_wulffShape, sub_zero, dualNorm_ellipticAnisotropy ha hb,
    mem_ofPred_eq, Real.sqrt_le_one]

/-- Dual-ellipse sanity check at `(a, b) = (2, 1)`:
`(0, 2) ∉ wulffShapeSet (ellipticAnisotropy 2 1)`. -/
theorem not_mem_wulffShapeSet_ellipticAnisotropy_two_one :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 2] ∉
      wulffShapeSet (ellipticAnisotropy 2 1) := by
  rw [wulffShapeSet_ellipticAnisotropy (by norm_num) (by norm_num)]; norm_num

theorem polarAnisotropy_ellipticAnisotropy_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    0 < polarAnisotropy (ellipticAnisotropy a b) θ := by
  rw [polarAnisotropy_def, ellipticAnisotropy_def, polarUnitVec_zero_coord,
    polarUnitVec_one_coord, Real.sqrt_pos]
  have hm : 0 < min (a ^ 2) (b ^ 2) := lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hb)
  have hlo : min (a ^ 2) (b ^ 2) ≤ (a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2 := by
    calc min (a ^ 2) (b ^ 2) = min (a ^ 2) (b ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
      _ ≤ a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
          rw [mul_add]; exact add_le_add
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
      _ = (a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2 := by ring
  exact hm.trans_le hlo

theorem contDiff_polarAnisotropy_ellipticAnisotropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContDiff ℝ 2 (polarAnisotropy (ellipticAnisotropy a b)) := by
  rw [show polarAnisotropy (ellipticAnisotropy a b) =
      fun θ ↦ Real.sqrt ((a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2) from
    funext fun θ ↦ by simp [polarAnisotropy_def, ellipticAnisotropy_def]]
  refine ContDiff.sqrt (((contDiff_const.mul Real.contDiff_cos).pow 2).add
      ((contDiff_const.mul Real.contDiff_sin).pow 2)) fun θ ↦ ?_
  have hp := polarAnisotropy_ellipticAnisotropy_pos ha hb θ
  rw [polarAnisotropy_def, ellipticAnisotropy_def, polarUnitVec_zero_coord,
    polarUnitVec_one_coord, Real.sqrt_pos] at hp
  exact hp.ne'

/-- Derivative of `polarAnisotropy (ellipticAnisotropy a b)`:
`γ'(θ) = (b² - a²) sin θ cos θ / γ(θ)`. -/
theorem deriv_polarAnisotropy_ellipticAnisotropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    deriv (polarAnisotropy (ellipticAnisotropy a b)) θ =
      (b ^ 2 - a ^ 2) * Real.sin θ * Real.cos θ /
        polarAnisotropy (ellipticAnisotropy a b) θ := by
  set g := polarAnisotropy (ellipticAnisotropy a b)
  have hg_eq : g = fun t ↦ Real.sqrt ((a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2) :=
    funext fun t ↦ by simp [g, polarAnisotropy_def, ellipticAnisotropy_def]
  have hsq_pos : 0 < (a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2 := by
    have hp := polarAnisotropy_ellipticAnisotropy_pos ha hb θ
    rwa [polarAnisotropy_def, ellipticAnisotropy_def, polarUnitVec_zero_coord,
      polarUnitVec_one_coord, Real.sqrt_pos] at hp
  have hd_in : HasDerivAt (fun t ↦ (a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2)
      (2 * (b ^ 2 - a ^ 2) * Real.sin θ * Real.cos θ) θ := by
    convert (((Real.hasDerivAt_cos θ).const_mul a).pow 2).add
      (((Real.hasDerivAt_sin θ).const_mul b).pow 2) using 1; ring
  have hd_sqrt := hd_in.sqrt hsq_pos.ne'
  rw [← hg_eq] at hd_sqrt
  rw [hd_sqrt.deriv]
  change 2 * (b ^ 2 - a ^ 2) * Real.sin θ * Real.cos θ /
      (2 * Real.sqrt ((a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2)) = _
  rw [show Real.sqrt ((a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2) = g θ by
    simp [g, polarAnisotropy_def, ellipticAnisotropy_def]]
  ring

/-- Stiffness of `polarAnisotropy (ellipticAnisotropy a b)`: `γ''(θ) + γ(θ) = a² b² / γ(θ)³`. -/
theorem anisotropyStiffness_polarAnisotropy_ellipticAnisotropy {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (θ : ℝ) :
    anisotropyStiffness (polarAnisotropy (ellipticAnisotropy a b)) θ =
      a ^ 2 * b ^ 2 / polarAnisotropy (ellipticAnisotropy a b) θ ^ 3 := by
  set g := polarAnisotropy (ellipticAnisotropy a b)
  have hg_pos : 0 < g θ := polarAnisotropy_ellipticAnisotropy_pos ha hb θ
  have hg_sq : g θ ^ 2 = (a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2 := by
    simp [g, polarAnisotropy_def, ellipticAnisotropy_sq]
  have hd_eq : deriv g = fun t ↦ (b ^ 2 - a ^ 2) * Real.sin t * Real.cos t / g t :=
    funext (deriv_polarAnisotropy_ellipticAnisotropy ha hb)
  have hg_deriv : HasDerivAt g ((b ^ 2 - a ^ 2) * Real.sin θ * Real.cos θ / g θ) θ := by
    rw [← deriv_polarAnisotropy_ellipticAnisotropy ha hb θ]
    exact ((contDiff_polarAnisotropy_ellipticAnisotropy ha hb).differentiable
      (by norm_num) θ).hasDerivAt
  have hnum : HasDerivAt (fun t ↦ (b ^ 2 - a ^ 2) * Real.sin t * Real.cos t)
      ((b ^ 2 - a ^ 2) * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ := by
    convert (((Real.hasDerivAt_sin θ).const_mul (b ^ 2 - a ^ 2)).mul
      (Real.hasDerivAt_cos θ)) using 1; ring
  have hd2 := hnum.div hg_deriv hg_pos.ne'
  change HasDerivAt (fun t ↦ (b ^ 2 - a ^ 2) * Real.sin t * Real.cos t / g t) _ θ at hd2
  rw [anisotropyStiffness_def, hd_eq, hd2.deriv]
  field_simp [hg_pos.ne']
  rw [show g θ ^ 4 = (g θ ^ 2) ^ 2 by ring, hg_sq]
  have hc2 : (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 = 1 := by
    rw [Real.cos_sq_add_sin_sq, one_pow]
  linear_combination (a ^ 2 * b ^ 2) * hc2

/-- `polarAnisotropy (ellipticAnisotropy a b)` is weakly anisotropic for all `a > 0`, `b > 0`. -/
theorem isWeaklyAnisotropic_polarAnisotropy_ellipticAnisotropy {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : IsWeaklyAnisotropic (polarAnisotropy (ellipticAnisotropy a b)) := by
  refine ⟨contDiff_polarAnisotropy_ellipticAnisotropy ha hb, polarAnisotropy_periodic _,
    polarAnisotropy_ellipticAnisotropy_pos ha hb, fun θ ↦ ?_⟩
  rw [anisotropyStiffness_polarAnisotropy_ellipticAnisotropy ha hb]
  exact div_pos (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb))
    (pow_pos (polarAnisotropy_ellipticAnisotropy_pos ha hb θ) 3)

/-- 2D Wulff envelope of `polarAnisotropy (ellipticAnisotropy a b)` satisfies the rotated ellipse
equation `(x(θ) / b)² + (y(θ) / a)² = 1`. -/
theorem wulffEnvelope_polarAnisotropy_ellipticAnisotropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (θ : ℝ) :
    (wulffEnvelope (polarAnisotropy (ellipticAnisotropy a b)) θ 0 / b) ^ 2 +
      (wulffEnvelope (polarAnisotropy (ellipticAnisotropy a b)) θ 1 / a) ^ 2 = 1 := by
  set g := polarAnisotropy (ellipticAnisotropy a b)
  have hg_pos : 0 < g θ := polarAnisotropy_ellipticAnisotropy_pos ha hb θ
  have hg_sq : g θ ^ 2 = (a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2 := by
    simp [g, polarAnisotropy_def, ellipticAnisotropy_sq]
  have hc := Real.cos_sq_add_sin_sq θ
  rw [wulffEnvelope_zero_coord, wulffEnvelope_one_coord,
    deriv_polarAnisotropy_ellipticAnisotropy ha hb]
  have hx : (-g θ * Real.sin θ -
      (b ^ 2 - a ^ 2) * Real.sin θ * Real.cos θ / g θ * Real.cos θ) / b =
      -b * Real.sin θ / g θ := by
    field_simp [hb.ne', hg_pos.ne']; rw [hg_sq]
    linear_combination -b ^ 2 * Real.sin θ * hc
  have hy : (g θ * Real.cos θ -
      (b ^ 2 - a ^ 2) * Real.sin θ * Real.cos θ / g θ * Real.sin θ) / a =
      a * Real.cos θ / g θ := by
    field_simp [ha.ne', hg_pos.ne']; rw [hg_sq]
    linear_combination a ^ 2 * Real.cos θ * hc
  rw [hx, hy]; field_simp [hg_pos.ne']; rw [hg_sq]; ring

/-- Special case `(a, b) = (2, 1)`: `x(θ)² + (y(θ) / 2)² = 1`. -/
theorem wulffEnvelope_polarAnisotropy_ellipticAnisotropy_two_one (θ : ℝ) :
    wulffEnvelope (polarAnisotropy (ellipticAnisotropy 2 1)) θ 0 ^ 2 +
      (wulffEnvelope (polarAnisotropy (ellipticAnisotropy 2 1)) θ 1 / 2) ^ 2 = 1 := by
  simpa using wulffEnvelope_polarAnisotropy_ellipticAnisotropy (a := 2) (b := 1)
    (by norm_num) (by norm_num) θ

/-- Self-similar shrinking factor $\eta(t) = \sqrt{1 - 2t}$ for $t \in (-\infty, 1/2]$. -/
noncomputable def selfSimilarScale (t : ℝ) : ℝ := Real.sqrt (1 - 2 * t)
theorem selfSimilarScale_def (t : ℝ) : selfSimilarScale t = Real.sqrt (1 - 2 * t) := rfl
@[simp, grind =] theorem selfSimilarScale_zero : selfSimilarScale 0 = 1 := by
  simp [selfSimilarScale_def]
theorem selfSimilarScale_half : selfSimilarScale (1 / 2) = 0 := by norm_num [selfSimilarScale_def]
theorem selfSimilarScale_pos {t : ℝ} (ht : t < 1 / 2) : 0 < selfSimilarScale t :=
  Real.sqrt_pos.mpr (by linarith)
theorem strictAntiOn_selfSimilarScale : StrictAntiOn selfSimilarScale (Iic (1 / 2 : ℝ)) := by
  intro t₁ _ t₂ ht₂ hlt
  rw [selfSimilarScale_def, selfSimilarScale_def]
  exact Real.sqrt_lt_sqrt (by linarith [mem_Iic.mp ht₂]) (by linarith)

/-- ODE $\partial_t \eta(t) = -1 / \eta(t)$ satisfied by `selfSimilarScale` on `(-∞, 1 / 2)`. -/
theorem hasDerivAt_selfSimilarScale {t : ℝ} (ht : t < 1 / 2) :
    HasDerivAt selfSimilarScale (-(selfSimilarScale t)⁻¹) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2) using 1
    · ext s; simp
    · ring
  have h2 := h1.sqrt (show (1 - 2 * t) ≠ 0 by linarith)
  change HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - 2 * s)) _ t at h2
  rw [show (fun s : ℝ ↦ Real.sqrt (1 - 2 * s)) = selfSimilarScale from rfl] at h2
  convert h2 using 1; rw [selfSimilarScale_def]; ring

/-- Self-similar shrinking Wulff profile
$W_\gamma(\theta, t) = \sqrt{1 - 2t}\, W_\gamma(\theta)$. -/
noncomputable def shrinkingWulffEnvelope (γ : ℝ → ℝ) (θ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  selfSimilarScale t • wulffEnvelope γ θ
theorem shrinkingWulffEnvelope_def (γ : ℝ → ℝ) (θ t : ℝ) :
    shrinkingWulffEnvelope γ θ t = selfSimilarScale t • wulffEnvelope γ θ := rfl
@[simp, grind =] theorem shrinkingWulffEnvelope_zero (γ : ℝ → ℝ) (θ : ℝ) :
    shrinkingWulffEnvelope γ θ 0 = wulffEnvelope γ θ := by simp [shrinkingWulffEnvelope_def]
theorem shrinkingWulffEnvelope_half (γ : ℝ → ℝ) (θ : ℝ) :
    shrinkingWulffEnvelope γ θ (1 / 2) = 0 := by
  rw [shrinkingWulffEnvelope_def, selfSimilarScale_half, zero_smul]
theorem hasDerivAt_shrinkingWulffEnvelope (γ : ℝ → ℝ) (θ : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    HasDerivAt (fun s ↦ shrinkingWulffEnvelope γ θ s)
      (-(selfSimilarScale t)⁻¹ • wulffEnvelope γ θ) t := by
  simpa only [shrinkingWulffEnvelope_def] using
    (hasDerivAt_selfSimilarScale ht).smul_const (wulffEnvelope γ θ)

/-- Normal-velocity balance along the inward unit normal `-wulffNormalVec θ` on `(-∞, 1 / 2)`:
`⟪∂_t W_γ(θ, t), -wulffNormalVec θ⟫ = γ(θ) / η(t)`. -/
theorem inner_deriv_shrinkingWulffEnvelope_neg_wulffNormalVec (γ : ℝ → ℝ) (θ : ℝ) {t : ℝ}
    (ht : t < 1 / 2) :
    ⟪deriv (fun s ↦ shrinkingWulffEnvelope γ θ s) t, -wulffNormalVec θ⟫_ℝ =
      γ θ / selfSimilarScale t := by
  rw [(hasDerivAt_shrinkingWulffEnvelope γ θ ht).deriv, real_inner_smul_left,
    wulffEnvelope_inner_neg_wulffNormalVec, neg_mul, mul_neg, neg_neg, inv_mul_eq_div]

/-- Outward normal velocity along `wulffNormalVec θ` on `(-∞, 1 / 2)`. -/
theorem inner_deriv_shrinkingWulffEnvelope_wulffNormalVec (γ : ℝ → ℝ) (θ : ℝ) {t : ℝ}
    (ht : t < 1 / 2) :
    ⟪deriv (fun s ↦ shrinkingWulffEnvelope γ θ s) t, wulffNormalVec θ⟫_ℝ =
      -γ θ / selfSimilarScale t := by
  have h := inner_deriv_shrinkingWulffEnvelope_neg_wulffNormalVec γ θ ht
  rw [inner_neg_right] at h
  rw [neg_div, ← h, neg_neg]

/-- Compatibility of `shrinkingWulffEnvelope` with `weightedMCFVelocity` (`μ = γ`, `C = 0`) at
curvature `κ = (selfSimilarScale t * anisotropyStiffness γ θ)⁻¹`. -/
theorem inner_deriv_shrinkingWulffEnvelope_eq_weightedMCFVelocity (γ : ℝ → ℝ) (θ : ℝ) {t : ℝ}
    (ht : t < 1 / 2) (hκ : anisotropyStiffness γ θ ≠ 0) :
    ⟪deriv (fun s ↦ shrinkingWulffEnvelope γ θ s) t, wulffNormalVec θ⟫_ℝ =
      weightedMCFVelocity γ γ ((selfSimilarScale t * anisotropyStiffness γ θ)⁻¹) θ 0 := by
  rw [inner_deriv_shrinkingWulffEnvelope_wulffNormalVec γ θ ht, weightedMCFVelocity_def]
  field_simp [(selfSimilarScale_pos ht).ne', hκ]
  ring

end FlowAndSelfSimilar

end Papers.arxiv_2105_13171

end

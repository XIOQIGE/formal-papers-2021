module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, "Double groupoids in the
   theory of material uniformity", arXiv:2112.13887 (v1), https://arxiv.org/abs/2112.13887.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Frame Fields, Material Connections, Metrics, and the 1-Jet Groupoid

This module formalizes the differential-geometric and constitutive foundations of Sections 2.1 and
4.1 of Marcelo Epstein, *Double groupoids in the theory of material uniformity*
(`arXiv:2112.13887v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_13887.FrameField`: smooth global implant / frame field
  `P : ∀ x : M, E ≃L[ℝ] TangentSpace I x` on a smooth manifold `M`, with constructors on model
  spaces (`ofModelSpace`, `stdModelFrame`).
* `Papers.arxiv_2112_13887.FrameField.materialIso`: the material isomorphism
  `P_{xy} = P(y) ∘ P(x)⁻¹ : TangentSpace I x ≃L[ℝ] TangentSpace I y` and its cocycle laws.
* `Papers.arxiv_2112_13887.FrameField.covariantDerivative`: the material connection `∇^P`
  induced by `P`, with smoothness (`instContMDiffCovariantDerivative`), parallel frame vectors
  (`covariantDerivative_pushforward_const`), vanishing curvature
  (`covariantDerivative_curvatureOperator_eq_zero`, `covariantDerivative_curvatureTensor_eq_zero`),
  coordinate Christoffel formulas (`christoffelSymbol_eq_inv_deriv`, `model_christoffel_eq_pos`,
  `model_christoffel_eq_neg`), and torsion (`covariantDerivative_torsion_pushforward`,
  `model_torsion_eq`).
* `Papers.arxiv_2112_13887.FrameField.metric`: the material Riemannian metric
  `g_P(u, v) = ⟪P(x)⁻¹ u, P(x)⁻¹ v⟫` as a `Bundle.ContMDiffRiemannianMetric`, together with the
  coordinate formula `g_{IJ} = ∑ α, (P⁻¹)^α_I (P⁻¹)^α_J` and matrix identity `(P Pᵀ) g = I`.
* `Papers.arxiv_2112_13887.OneJetObj`: the 1-jet linear isomorphism groupoid `Π¹(M, M)`.
* `Papers.arxiv_2112_13887.ConstitutiveLaw`,
  `Papers.arxiv_2112_13887.ConstitutiveLaw.materialSubgroupoid`: constitutive response maps,
  local symmetry groups, material isomorphisms, material uniformity, and wide subgroupoids induced
  by frames and metrics (`FrameField.materialSubgroupoid`, `metricSubgroupoid`).

## Source correspondence

* `main.tex`, Section 2.1 (`\label{sec:measures}`, lines 96-166):
  `FrameField`, `FrameField.materialIso`, `FrameField.covariantDerivative`,
  `FrameField.covariantDerivative_curvatureTensor_eq_zero`, `FrameField.model_christoffel_eq_pos`,
  `FrameField.model_christoffel_eq_neg`, `FrameField.model_torsion_eq`, `FrameField.metric`,
  `FrameField.metric_matrix_mul_eq_one`.
* `main.tex`, Section 4.1 (`\label{sec:groupoid}`, lines 258-275):
  `OneJetObj`, `ConstitutiveLaw`, `ConstitutiveLaw.IsSymmetryAt`,
  `ConstitutiveLaw.IsMaterialIso`, `ConstitutiveLaw.materialSubgroupoid`,
  `ConstitutiveLaw.IsUniform`, `ConstitutiveLaw.ofFrameField`.

## Formalization Notes

* Equation (1) in `main.tex:155` prints `P^{\alpha}_{J,K}` with a missing minus sign for the
  inverse frame derivative `P^{-\alpha}_{J,K}` (compare `main.tex:157, 237, 835`). The formalization
  proves the corrected identity `FrameField.model_christoffel_eq_pos` using `(P y).symm`.
-/

public section

open Bundle FiberBundle CategoryTheory VectorField Module
open scoped ContDiff InnerProductSpace Manifold Topology Matrix

namespace Papers.arxiv_2112_13887

noncomputable section

section TrivialBundleHelpers

private theorem contMDiffAt_trivial_snd_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω} {f : M → F} {x₀ : M} :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) n
        (fun x ↦ Bundle.TotalSpace.mk' F (E := Bundle.Trivial M F) x (f x)) x₀ ↔
      ContMDiffAt I 𝓘(ℝ, F) n f x₀ := by
  rw [Bundle.contMDiffAt_section_iff]
  simp [Bundle.Trivial.fiberBundle_trivializationAt']

private theorem mdifferentiableAt_trivial_snd_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} {x₀ : M} :
    MDiffAt (fun x ↦ Bundle.TotalSpace.mk' F (E := Bundle.Trivial M F) x (f x)) x₀ ↔
      MDiffAt f x₀ := by
  rw [mdifferentiableAt_section]
  simp [Bundle.Trivial.fiberBundle_trivializationAt']

end TrivialBundleHelpers

section FrameFields

/-- Smooth global frame (implant) field `P(x) : E ≃L[ℝ] TangentSpace I x` on a smooth manifold
`M`, modeling an archetype `E` implanted at every point `x : M`. -/
@[ext]
structure FrameField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- Pointwise invertible linear implant `P(x) : E ≃L[ℝ] T_x M`. -/
  toFun : ∀ x : M, E ≃L[ℝ] TangentSpace I x
  /-- Smoothness of `x ↦ P(x)` as a section of `Hom(M × E, TM)`. -/
  contMDiff_toFun : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ Bundle.Trivial M E y →L[ℝ] TangentSpace I y) x
      (toFun x : E →L[ℝ] TangentSpace I x))

namespace FrameField

/-- Pointwise evaluation `P(x) : E ≃L[ℝ] TangentSpace I x`. -/
instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    CoeFun (FrameField I M) (fun _ ↦ ∀ x : M, E ≃L[ℝ] TangentSpace I x) where
  coe P := P.toFun

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Construct a `FrameField` on the model space `E` from a smooth map `P : E → E ≃L[ℝ] E`. -/
def ofModelSpace (P : E → E ≃L[ℝ] E)
    (hP : ContDiff ℝ ∞ (fun x ↦ (P x : E →L[ℝ] E))) :
    FrameField 𝓘(ℝ, E) E where
  toFun x := (P x).trans (NormedSpace.fromTangentSpace x).symm
  contMDiff_toFun := by
    intro x
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    refine (hP.contMDiff.contMDiffAt (x := x)).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt E (Bundle.Trivial E E) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x),
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy₁ hy₂
    ext v
    rw [ContinuousLinearMap.inCoordinates]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply, Bundle.Trivial.fiberBundle_trivializationAt']
    rw [Bundle.Trivialization.symmL_apply (R := ℝ) _ (Set.mem_univ y),
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (by simp),
      tangentBundleCore_coordChange_model_space]
    simp [Bundle.Trivial.trivialization_symm_apply]
    rfl

@[simp]
theorem ofModelSpace_apply (P : E → E ≃L[ℝ] E)
    (hP : ContDiff ℝ ∞ (fun x ↦ (P x : E →L[ℝ] E))) (x : E) (v : E) :
    ofModelSpace P hP x v = P x v := by
  rfl

@[simp]
theorem ofModelSpace_symm_apply (P : E → E ≃L[ℝ] E)
    (hP : ContDiff ℝ ∞ (fun x ↦ (P x : E →L[ℝ] E))) (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    (ofModelSpace P hP x).symm v = (P x).symm v := by
  rfl

end ModelSpace

/-- The constant (standard) frame field `x ↦ id` on the model space `E`. -/
def stdModelFrame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    FrameField 𝓘(ℝ, E) E :=
  ofModelSpace (fun _ ↦ ContinuousLinearEquiv.refl ℝ E) contDiff_const

@[simp]
theorem stdModelFrame_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    stdModelFrame E x v = v := by
  rfl

@[simp]
theorem stdModelFrame_symm_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    (stdModelFrame E x).symm v = v := by
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### Material isomorphisms (`main.tex:102`, `fig:implants`) -/

/-- The material isomorphism `P_{xy} = P(y) ∘ P(x)⁻¹ : T_x M ≃L[ℝ] T_y M` induced by a frame
field `P`. -/
def materialIso (P : FrameField I M) (x y : M) :
    TangentSpace I x ≃L[ℝ] TangentSpace I y :=
  (P x).symm.trans (P y)

theorem materialIso_def (P : FrameField I M) (x y : M) :
    P.materialIso x y = (P x).symm.trans (P y) := by
  rfl

@[simp]
theorem materialIso_apply (P : FrameField I M) (x y : M) (v : TangentSpace I x) :
    P.materialIso x y v = P y ((P x).symm v) := by
  rfl

@[simp]
theorem materialIso_self (P : FrameField I M) (x : M) :
    P.materialIso x x = ContinuousLinearEquiv.refl ℝ (TangentSpace I x) := by
  ext v; simp

@[simp]
theorem materialIso_symm (P : FrameField I M) (x y : M) :
    (P.materialIso x y).symm = P.materialIso y x := by
  ext v; rfl

@[simp]
theorem materialIso_trans (P : FrameField I M) (x y z : M) :
    (P.materialIso x y).trans (P.materialIso y z) = P.materialIso x z := by
  ext v; simp

/-- Smoothness at `x` of the pushed-forward vector field `y ↦ P(y) (f y)` for `f : M → E` of
class `C^n` (`n ≤ ∞`). -/
theorem contMDiffAt_pushforward {n : ℕ∞ω} (hn : n ≤ ∞) (P : FrameField I M) {f : M → E} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, E) n f x) :
    CMDiffAt n (T% (fun y ↦ P y (f y))) x := by
  have hP := (P.contMDiff_toFun x).of_le hn
  exact hP.clm_bundle_apply (contMDiffAt_trivial_snd_iff.mpr hf)

/-- Smoothness of `y ↦ P(y) (f y)` globally for `f : M → E` of class `C^n` (`n ≤ ∞`). -/
theorem contMDiff_pushforward {n : ℕ∞ω} (hn : n ≤ ∞) (P : FrameField I M) {f : M → E}
    (hf : ContMDiff I 𝓘(ℝ, E) n f) :
    CMDiff n (T% (fun y ↦ P y (f y))) :=
  fun x ↦ P.contMDiffAt_pushforward hn (hf x)

/-- Differentiability at `x` of `y ↦ P(y) (f y)` whenever `f : M → E` is differentiable at `x`. -/
theorem mdifferentiableAt_pushforward (P : FrameField I M) {f : M → E} {x : M}
    (hf : MDiffAt f x) :
    MDiffAt (T% (fun y ↦ P y (f y))) x :=
  ((P.contMDiff_toFun x).mdifferentiableAt (by simp)).clm_bundle_apply
    (mdifferentiableAt_trivial_snd_iff.mpr hf)

section Complete

variable [CompleteSpace E]

/-- Smoothness of the pointwise inverse frame `x ↦ P(x)⁻¹ : T_x M →L[ℝ] E`. -/
theorem contMDiff_inv (P : FrameField I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M E y) x
        ((P x).symm : TangentSpace I x →L[ℝ] E)) := by
  have hinv := P.contMDiff_toFun.clm_bundle_inverse
    (fun x ↦ ContinuousLinearMap.isInvertible_equiv (f := P x))
  refine hinv.congr fun x ↦ ?_
  exact congrArg (Bundle.TotalSpace.mk' (E →L[ℝ] E)
    (E := fun y ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M E y) x)
    (ContinuousLinearMap.inverse_equiv (P x)).symm

/-- Smoothness at `x` of the pulled-back section `y ↦ P(y)⁻¹ (σ y)` for any `C^n` tangent vector
field `σ` (`n ≤ ∞`). -/
theorem contMDiffAt_pullback {n : ℕ∞ω} (hn : n ≤ ∞) (P : FrameField I M)
    {σ : ∀ x : M, TangentSpace I x} {x : M} (hσ : CMDiffAt n (T% σ) x) :
    ContMDiffAt I 𝓘(ℝ, E) n (fun y ↦ (P y).symm (σ y)) x := by
  have hinv := (P.contMDiff_inv x).of_le hn
  exact contMDiffAt_trivial_snd_iff.mp (hinv.clm_bundle_apply hσ)

/-- Smoothness of the pulled-back section `y ↦ P(y)⁻¹ (σ y)` globally when `σ` is `C^n`
(`n ≤ ∞`). -/
theorem contMDiff_pullback {n : ℕ∞ω} (hn : n ≤ ∞) (P : FrameField I M)
    {σ : ∀ x : M, TangentSpace I x} (hσ : CMDiff n (T% σ)) :
    ContMDiff I 𝓘(ℝ, E) n (fun y ↦ (P y).symm (σ y)) :=
  fun x ↦ P.contMDiffAt_pullback hn (hσ x)

/-- Differentiability at `x` of `y ↦ P(y)⁻¹ (σ y)` whenever `σ` is differentiable at `x`. -/
theorem mdifferentiableAt_pullback (P : FrameField I M) {σ : ∀ x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) :
    MDiffAt (fun y ↦ (P y).symm (σ y)) x := by
  have hinv := (P.contMDiff_inv x).mdifferentiableAt (by simp)
  exact mdifferentiableAt_trivial_snd_iff.mp (hinv.clm_bundle_apply hσ)

/-! ### Material connection `∇^P`, zero curvature, Christoffel symbols, and torsion -/

/-- The covariant derivative `∇^P` determined by a smooth frame field `P`, differentiating the
archetype coordinates `y ↦ P(y)⁻¹ (σ y)` and pushing back by `P(x)`. -/
def covariantDerivative (P : FrameField I M) :
    CovariantDerivative I E (TangentSpace I : M → Type _) where
  toFun σ x := (P x).toContinuousLinearMap.comp
    (mvfderiv I (fun y ↦ (P y).symm (σ y)) x)
  isCovariantDerivativeOnUniv :=
    { add := by
        intro σ σ' x hσ hσ' _
        have hf : MDiffAt (fun y ↦ (P y).symm (σ y)) x :=
          P.mdifferentiableAt_pullback hσ
        have hf' : MDiffAt (fun y ↦ (P y).symm (σ' y)) x :=
          P.mdifferentiableAt_pullback hσ'
        have hsum : (fun y ↦ (P y).symm ((σ + σ') y)) =
            (fun y ↦ (P y).symm (σ y)) + (fun y ↦ (P y).symm (σ' y)) := by
          ext y; simp
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          add_apply, hsum, mvfderiv_add hf hf', map_add]
      leibniz := by
        intro σ g x hσ hg _
        have hf : MDiffAt (fun y ↦ (P y).symm (σ y)) x :=
          P.mdifferentiableAt_pullback hσ
        have hsmul : (fun y ↦ (P y).symm ((g • σ) y)) =
            g • (fun y ↦ (P y).symm (σ y)) := by
          ext y; simp
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hsmul,
          mvfderiv_smul hg hf, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply] }

theorem covariantDerivative_def (P : FrameField I M) (σ : ∀ x : M, TangentSpace I x) (x : M) :
    P.covariantDerivative σ x =
      (P x).toContinuousLinearMap.comp (mvfderiv I (fun y ↦ (P y).symm (σ y)) x) := by
  rfl

@[simp]
theorem covariantDerivative_apply (P : FrameField I M) (σ : ∀ x : M, TangentSpace I x)
    (x : M) (v : TangentSpace I x) :
    P.covariantDerivative σ x v =
      P x (mvfderiv I (fun y ↦ (P y).symm (σ y)) x v) := by
  rfl

/-- Applying `P(x)⁻¹` to `(∇^P σ)(x)(v)` yields the differential of archetype coordinates. -/
theorem symm_covariantDerivative_apply (P : FrameField I M) (σ : ∀ x : M, TangentSpace I x)
    (x : M) (v : TangentSpace I x) :
    (P x).symm (P.covariantDerivative σ x v) = mvfderiv I (fun y ↦ (P y).symm (σ y)) x v := by
  simp only [covariantDerivative_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- A constant archetype vector transported by `P` is parallel for `∇^P`. -/
@[simp]
theorem covariantDerivative_pushforward_const (P : FrameField I M) (u : E) (x : M) :
    P.covariantDerivative (fun y ↦ P y u) x = 0 := by
  ext v
  simp [mvfderiv_const]

/-- Evaluating `∇^P` on a pushed-forward field `y ↦ P(y)(f y)` differentiates `f : M → E`. -/
theorem covariantDerivative_pushforward (P : FrameField I M) {f : M → E} (x : M)
    (v : TangentSpace I x) :
    P.covariantDerivative (fun y ↦ P y (f y)) x v = P x (mvfderiv I f x v) := by
  simp

/-- The material connection `∇^P` is `C^∞` smooth on `M`. -/
instance instContMDiffCovariantDerivative (P : FrameField I M) :
    CovariantDerivative.ContMDiffCovariantDerivative P.covariantDerivative ∞ where
  contMDiff.contMDiff {σ} hσ := by
    rw [contMDiffOn_univ] at hσ ⊢
    have hinf : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
    have hf : ContMDiff I 𝓘(ℝ, E) ∞ (fun y ↦ (P y).symm (σ y)) :=
      P.contMDiff_pullback hinf ((by simpa using hσ : CMDiff (∞ + 1) (T% σ)).of_le hinf)
    have hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M E y) x
          (mvfderiv I (fun y ↦ (P y).symm (σ y)) x)) :=
      hf.contMDiff_totalSpaceMk_mvfderiv (n := ∞)
    refine (P.contMDiff_toFun.clm_bundle_comp hT).congr fun x ↦ ?_
    exact congrArg (Bundle.TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x)
      (P.covariantDerivative_def σ x).symm

/-- Curvature operator of a material connection `∇^P` vanishes identically by symmetry of second
derivatives (`TauCeti.mvfderiv_mlieBracket`). -/
theorem covariantDerivative_curvatureOperator_eq_zero (P : FrameField I M)
    {X Y σ : ∀ x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hσ : CMDiffAt 2 (T% σ) x) :
    CovariantDerivative.curvatureOperator P.covariantDerivative X Y σ x = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have h2 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  let f : M → E := fun y ↦ (P y).symm (σ y)
  have hf : CMDiffAt 2 f x := P.contMDiffAt_pullback h2 hσ
  have hYterm : (fun y ↦ P.covariantDerivative σ y (Y y)) =
      fun y ↦ P y (mvfderiv I f y (Y y)) := by
    ext y; simp [f]
  have hXterm : (fun y ↦ P.covariantDerivative σ y (X y)) =
      fun y ↦ P y (mvfderiv I f y (X y)) := by
    ext y; simp [f]
  rw [CovariantDerivative.curvatureOperator_apply, hYterm, hXterm,
    P.covariantDerivative_pushforward x (X x), P.covariantDerivative_pushforward x (Y x),
    P.covariantDerivative_apply σ x (mlieBracket I X Y x)]
  have hm : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp
  rw [mvfderiv_mlieBracket hf hm hX hY, ← map_sub, ← map_sub, sub_self, map_zero]

/-- On a finite-dimensional Hausdorff manifold, the `(1,3)` curvature tensor of `∇^P` is zero. -/
theorem covariantDerivative_curvatureTensor_eq_zero [FiniteDimensional ℝ E] [T2Space M]
    (P : FrameField I M) (x : M) :
    P.covariantDerivative.curvatureTensor x = 0 := by
  symm
  rw [CovariantDerivative.eq_curvatureTensor_iff]
  intro X Y σ hX hY hσ
  have h2 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  exact (P.covariantDerivative_curvatureOperator_eq_zero
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
    ((hσ x).of_le h2)).symm

/-- Intrinsic formula for the torsion of `∇^P` on pushed-forward constant frame fields:
`τ^P(P v, P w) = -[P v, P w]`. -/
theorem covariantDerivative_torsion_pushforward [FiniteDimensional ℝ E] (P : FrameField I M)
    (x : M) (v w : E) :
    P.covariantDerivative.torsion x (P x v) (P x w) =
      -mlieBracket I (fun y ↦ P y v) (fun y ↦ P y w) x := by
  have hv : MDiffAt (T% (fun y ↦ P y v)) x :=
    P.mdifferentiableAt_pushforward mdifferentiableAt_const
  have hw : MDiffAt (T% (fun y ↦ P y w)) x :=
    P.mdifferentiableAt_pushforward mdifferentiableAt_const
  rw [P.covariantDerivative.torsion_apply hv hw,
    P.covariantDerivative_pushforward_const w x,
    P.covariantDerivative_pushforward_const v x]
  simp

section Coordinates

variable [FiniteDimensional ℝ E]

/-- General manifold coordinate formula for the Christoffel symbols of `∇^P` in a local
trivialization `e` and basis `b` of `E` (`TauCeti.Manifold.christoffelSymbol I b e _ k j i x`
gives the `i`-th component of `∇_{e_k} e_j`). -/
theorem christoffelSymbol_eq_inv_deriv {ι : Type*} [Fintype ι] (P : FrameField I M)
    (b : Basis ι ℝ E) (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M))
    [MemTrivializationAtlas e] {x : M} (hx : x ∈ e.baseSet) (k j i : ι) :
    TauCeti.Manifold.christoffelSymbol I b e P.covariantDerivative k j i x =
      ∑ α, e.localFrameCoeff I b i x (P x (b α)) *
        mvfderiv I (fun y ↦ b.coord α ((P y).symm (e.localFrame b j y))) x
          (e.localFrame b k x) := by
  rw [TauCeti.Manifold.christoffelSymbol_apply, P.covariantDerivative_apply]
  have hdecomp :
      mvfderiv I (fun y ↦ (P y).symm (e.localFrame b j y)) x (e.localFrame b k x) =
        ∑ α, b.coord α (mvfderiv I (fun y ↦ (P y).symm (e.localFrame b j y)) x
          (e.localFrame b k x)) • b α :=
    (b.sum_repr _).symm
  rw [hdecomp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  congr 1
  have hcoord : (fun y ↦ b.coord α ((P y).symm (e.localFrame b j y))) =
      ⇑(LinearMap.toContinuousLinearMap (b.coord α)) ∘
        fun y ↦ (P y).symm (e.localFrame b j y) := rfl
  rw [hcoord]
  have hmd : MDiffAt (fun y ↦ (P y).symm (e.localFrame b j y)) x :=
    P.mdifferentiableAt_pullback
      (((e.contMDiffOn_localFrame_baseSet ∞ b j).contMDiffAt
        (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp))
  have hmcomp := mvfderiv_comp x (LinearMap.toContinuousLinearMap (b.coord α)).mdifferentiableAt hmd
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hmcomp
  exact (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (e.localFrame b k x)) hmcomp).symm

/-- Equation (1) (`main.tex:155`, first equality with corrected inverse sign): on the model space
`E` with basis `b`, the Christoffel symbol `Γ^i_{jk}` of `∇^P` along constant coordinate directions
equals `∑ α, P^i_α ∂_k (P⁻¹)^α_j`. -/
theorem model_christoffel_eq_pos {ι : Type*} [Fintype ι] (P : FrameField 𝓘(ℝ, E) E)
    (b : Basis ι ℝ E) (x : E) (i j k : ι) :
    b.coord i (P.covariantDerivative (fun y : E ↦ (b j : TangentSpace 𝓘(ℝ, E) y)) x (b k)) =
      ∑ α, b.coord i (P x (b α)) *
        fderiv ℝ (fun y ↦ b.coord α ((P y).symm (b j))) x (b k) := by
  let bj : ∀ y : E, TangentSpace 𝓘(ℝ, E) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm (b j)
  let bk : TangentSpace 𝓘(ℝ, E) x := (NormedSpace.fromTangentSpace x).symm (b k)
  let ci : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
    (b.coord i).comp (NormedSpace.fromTangentSpace x).toLinearMap
  change ci (P.covariantDerivative bj x bk) = _
  rw [P.covariantDerivative_apply]
  have hdecomp :
      mvfderiv 𝓘(ℝ, E) (fun y : E ↦ (P y).symm (bj y)) x bk =
        ∑ α, b.coord α (mvfderiv 𝓘(ℝ, E) (fun y : E ↦ (P y).symm (bj y)) x bk) • b α :=
    (b.sum_repr _).symm
  rw [hdecomp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  congr 1
  have hbj : MDiffAt (T% bj) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr
      (differentiableAt_const (x := x) (b j))
  have hmd : DifferentiableAt ℝ (fun y : E ↦ (P y).symm (bj y)) x :=
    (P.mdifferentiableAt_pullback hbj).differentiableAt
  have hm := ((LinearMap.toContinuousLinearMap (b.coord α)).hasFDerivAt.comp x
    hmd.hasFDerivAt).fderiv
  have hm' := congrArg (fun L : E →L[ℝ] ℝ ↦ L (b k)) hm
  rw [TauCeti.mvfderiv_eq_fderiv_apply]
  exact hm'.symm

/-- Equation (1) (`main.tex:155`, second equality): `Γ^i_{jk} = - ∑ α, ∂_k P^i_α (P⁻¹)^α_j`. -/
theorem model_christoffel_eq_neg {ι : Type*} [Fintype ι] (P : FrameField 𝓘(ℝ, E) E)
    (b : Basis ι ℝ E) (x : E) (i j k : ι) :
    b.coord i (P.covariantDerivative (fun y : E ↦ (b j : TangentSpace 𝓘(ℝ, E) y)) x (b k)) =
      -∑ α, fderiv ℝ (fun y ↦ b.coord i (P y (b α))) x (b k) *
        b.coord α ((P x).symm (b j)) := by
  rw [model_christoffel_eq_pos]
  let bj : ∀ y : E, TangentSpace 𝓘(ℝ, E) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm (b j)
  have hzero : ∑ α, (b.coord i (P x (b α)) *
      fderiv ℝ (fun y ↦ b.coord α ((P y).symm (bj y))) x (b k) +
      fderiv ℝ (fun y ↦ b.coord i (P y (b α))) x (b k) *
      b.coord α ((P x).symm (bj x))) = 0 := by
    have hconst : (fun y : E ↦ ∑ α, b.coord i (P y (b α)) * b.coord α ((P y).symm (bj y))) =
        fun _ ↦ b.coord i (b j) := by
      ext y
      let ciy : TangentSpace 𝓘(ℝ, E) y →ₗ[ℝ] ℝ :=
        (b.coord i).comp (NormedSpace.fromTangentSpace y).toLinearMap
      have hid : ciy (P y ((P y).symm (bj y))) = ciy (bj y) :=
        congrArg ciy ((P y).apply_symm_apply (bj y))
      rw [← b.sum_repr ((P y).symm (bj y))] at hid
      have hpush : ciy (P y (∑ α, b.repr ((P y).symm (bj y)) α • b α)) =
          ∑ α, b.coord i (P y (b α)) * b.coord α ((P y).symm (bj y)) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [map_smul, map_smul, smul_eq_mul, mul_comm]
        rfl
      exact hpush.symm.trans hid
    have hdiff1 (α : ι) : DifferentiableAt ℝ (fun y ↦ b.coord i (P y (b α))) x := by
      have hmd : MDiffAt (T% (fun y : E ↦ P y (b α))) x :=
        P.mdifferentiableAt_pushforward mdifferentiableAt_const
      exact (LinearMap.toContinuousLinearMap (b.coord i)).differentiableAt.comp x
        (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hmd)
    have hdiff2 (α : ι) :
        DifferentiableAt ℝ (fun y ↦ b.coord α ((P y).symm (bj y))) x := by
      have hbj : MDiffAt (T% bj) x :=
        TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr
          (differentiableAt_const (x := x) (b j))
      have hmd : MDiffAt (fun y : E ↦ (P y).symm (bj y)) x := P.mdifferentiableAt_pullback hbj
      exact (LinearMap.toContinuousLinearMap (b.coord α)).differentiableAt.comp x
        hmd.differentiableAt
    have hdsum := HasFDerivAt.fun_sum (u := Finset.univ) fun α _ ↦
      (hdiff1 α).hasFDerivAt.mul (hdiff2 α).hasFDerivAt
    have hzeroDeriv : fderiv ℝ (fun y ↦ ∑ α, b.coord i (P y (b α)) *
        b.coord α ((P y).symm (bj y))) x = 0 := by
      rw [hconst]
      exact (hasFDerivAt_const (b.coord i (b j)) x).fderiv
    change fderiv ℝ (fun a ↦ ∑ c, ((fun y ↦ b.coord i (P y (b c))) *
        fun y ↦ b.coord c ((P y).symm (bj y))) a) x = 0 at hzeroDeriv
    rw [hdsum.fderiv] at hzeroDeriv
    simpa [sum_apply, add_apply, smul_apply, smul_eq_mul, mul_comm] using
      congrArg (fun L : E →L[ℝ] ℝ ↦ L (b k)) hzeroDeriv
  have hzero' : ∑ α, (b.coord i (P x (b α)) *
      fderiv ℝ (fun y ↦ b.coord α ((P y).symm (b j))) x (b k) +
      fderiv ℝ (fun y ↦ b.coord i (P y (b α))) x (b k) *
      b.coord α ((P x).symm (b j))) = 0 := hzero
  rw [Finset.sum_add_distrib] at hzero'
  linarith

/-- Equation (2) (`main.tex:159`): in a constant coordinate frame on `E`, the torsion components
of `∇^P` satisfy `τ^i_{jk} = Γ^i_{jk} - Γ^i_{kj}`. -/
theorem model_torsion_eq {ι : Type*} (P : FrameField 𝓘(ℝ, E) E)
    (b : Basis ι ℝ E) (x : E) (i j k : ι) :
    b.coord i (P.covariantDerivative.torsion x (b k) (b j)) =
      b.coord i (P.covariantDerivative (fun y : E ↦ (b j : TangentSpace 𝓘(ℝ, E) y)) x (b k)) -
        b.coord i (P.covariantDerivative (fun y : E ↦ (b k : TangentSpace 𝓘(ℝ, E) y)) x (b j)) := by
  let bj : ∀ y : E, TangentSpace 𝓘(ℝ, E) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm (b j)
  let bk : ∀ y : E, TangentSpace 𝓘(ℝ, E) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm (b k)
  let ci : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
    (b.coord i).comp (NormedSpace.fromTangentSpace x).toLinearMap
  change ci (P.covariantDerivative.torsion x (bk x) (bj x)) =
    ci (P.covariantDerivative bj x (bk x)) -
      ci (P.covariantDerivative bk x (bj x))
  have hbj : MDiffAt (T% bj) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr
      (differentiableAt_const (x := x) (b j))
  have hbk : MDiffAt (T% bk) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr
      (differentiableAt_const (x := x) (b k))
  rw [P.covariantDerivative.torsion_apply hbk hbj]
  have hbr : mlieBracket 𝓘(ℝ, E) bk bj x = 0 :=
    VectorField.mlieBracket_const_model_space (b k) (b j) x
  rw [hbr, sub_zero, map_sub]

end Coordinates

end Complete

end FrameField

end FrameFields

/-! ### Material Riemannian metric (`main.tex:162–165`, Equation (3)) -/

section Metric

private def realInnerSL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ where
  toFun := innerSL ℝ
  map_add' x y := map_add (innerSL ℝ) x y
  map_smul' c x := by ext y; simp
  cont := (innerSL ℝ).continuous

private lemma realInnerSL_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : E) : realInnerSL E v w = ⟪v, w⟫_ℝ := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace FrameField

/-- The material Riemannian metric `g_P(u, v) = ⟪P(x)⁻¹ u, P(x)⁻¹ v⟫` induced by a smooth frame
field `P`. -/
def metric [CompleteSpace E] (P : FrameField I M) :
    Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) where
  inner x :=
    (ContinuousLinearMap.precomp ℝ ((P x).symm : TangentSpace I x →L[ℝ] E)).comp
      ((realInnerSL E).comp ((P x).symm : TangentSpace I x →L[ℝ] E))
  symm x v w := by
    change ⟪(P x).symm v, (P x).symm w⟫_ℝ = ⟪(P x).symm w, (P x).symm v⟫_ℝ
    exact real_inner_comm _ _
  pos x v hv := by
    change 0 < ⟪(P x).symm v, (P x).symm v⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr ((P x).symm.map_ne_zero_iff.mpr hv))
  isVonNBounded x := by
    have hsub : {v : TangentSpace I x |
        ((ContinuousLinearMap.precomp ℝ ((P x).symm : TangentSpace I x →L[ℝ] E)).comp
          ((realInnerSL E).comp ((P x).symm : TangentSpace I x →L[ℝ] E))) v v < 1} =
        (P x : E →L[ℝ] TangentSpace I x) '' Metric.ball (0 : E) 1 := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
        ContinuousLinearEquiv.coe_coe, realInnerSL_apply, real_inner_self_eq_norm_sq,
        Set.mem_ofPred_eq, Set.mem_image, Metric.mem_ball, dist_zero_right]
      constructor
      · intro hv
        refine ⟨(P x).symm v, ?_, by simp⟩
        nlinarith [norm_nonneg ((P x).symm v)]
      · rintro ⟨u, hu, rfl⟩
        simpa [sq_lt_one_iff_abs_lt_one, abs_norm] using hu
    rw [hsub]
    exact (NormedSpace.isVonNBounded_ball ℝ E 1).image (P x : E →L[ℝ] TangentSpace I x)
  contMDiff := by
    have : ∀ b : M, ContinuousAdd (TangentSpace I b →L[ℝ] ℝ) := fun _ ↦ inferInstance
    intro x₀
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    let ψ : M → E →L[ℝ] E := fun y ↦
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (Bundle.Trivial M E)
        x₀ y x₀ y ((P y).symm : TangentSpace I y →L[ℝ] E)
    have hψ : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ ψ x₀ :=
      ((contMDiffAt_hom_bundle _).mp (P.contMDiff_inv x₀)).2
    let Φ : (E →L[ℝ] E) → (E →L[ℝ] E →L[ℝ] ℝ) := fun A ↦
      (ContinuousLinearMap.precomp ℝ A).comp ((realInnerSL E).comp A)
    have h1 : ContDiff ℝ ∞ (fun A : E →L[ℝ] E ↦ (realInnerSL E).comp A) :=
      ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) (realInnerSL E)).contDiff
    have h2 : ContDiff ℝ ∞ (fun A : E →L[ℝ] E ↦ ((realInnerSL E).comp A).flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.contDiff.comp h1
    have hΦ : ContDiff ℝ ∞ Φ := by
      have hflip : Φ = fun A ↦ (((realInnerSL E).comp A).flip).comp A := by
        funext A
        ext u v
        exact real_inner_comm (A v) (A u)
      rw [hflip]
      exact h2.clm_comp contDiff_id
    refine (hΦ.contMDiff.contMDiffAt.comp x₀ hψ).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x₀)] with y hy
    have hψ_apply (w : E) :
        ψ y w = (P y).symm ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y w) := by
      simp only [ψ, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        Bundle.Trivial.fiberBundle_trivializationAt']
      rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ (Set.mem_univ y)]
      rfl
    ext u v
    rw [_root_.inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₃ := ℝ)
      (E₃ := Bundle.Trivial M ℝ) hy hy (Set.mem_univ _)]
    simp only [Φ, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precomp_apply, ContinuousLinearEquiv.coe_coe, realInnerSL_apply,
      Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    rw [hψ_apply u, hψ_apply v]
    simp_rw [Bundle.Trivialization.symmL_apply (R := ℝ) _ hy]

@[simp]
theorem metric_inner_apply [CompleteSpace E] (P : FrameField I M) (x : M) (u v : TangentSpace I x) :
    P.metric.inner x u v = ⟪(P x).symm u, (P x).symm v⟫_ℝ := by
  rfl

/-- Two frame fields induce the same material Riemannian metric if and only if their inverse frames
preserve Euclidean norms (equivalently, `P₁(x)⁻¹ ∘ P₂(x)` is pointwise orthogonal). -/
theorem metric_eq_iff_norm [CompleteSpace E] (P₁ P₂ : FrameField I M) :
    P₁.metric = P₂.metric ↔ ∀ x u, ‖(P₁ x).symm u‖ = ‖(P₂ x).symm u‖ := by
  constructor
  · intro h x u
    have hin := congrArg (fun g : Bundle.ContMDiffRiemannianMetric I ∞ E
        (fun y : M ↦ TangentSpace I y) ↦ g.inner x u u) h
    simp only [metric_inner_apply, real_inner_self_eq_norm_sq] at hin
    nlinarith [norm_nonneg ((P₁ x).symm u), norm_nonneg ((P₂ x).symm u)]
  · intro h
    ext x u v
    simp only [metric_inner_apply]
    have hpol (a b : E) : ⟪a, b⟫_ℝ = (‖a + b‖ ^ 2 - ‖a - b‖ ^ 2) / 4 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    rw [hpol ((P₁ x).symm u) ((P₁ x).symm v), hpol ((P₂ x).symm u) ((P₂ x).symm v)]
    simp only [← map_add, ← map_sub, h]

/-- Composing a frame field with a pointwise linear isometry `Q(x) : E ≃ₗᵢ[ℝ] E` preserves the
induced material Riemannian metric (`main.tex:162`). -/
theorem metric_eq_of_comp_isometry [CompleteSpace E] (P₁ P₂ : FrameField I M)
    (hQ : ∀ x : M, ∃ Q : E ≃ₗᵢ[ℝ] E, ∀ v, P₂ x v = P₁ x (Q v)) :
    P₁.metric = P₂.metric := by
  rw [metric_eq_iff_norm]
  intro x u
  obtain ⟨Q, hQx⟩ := hQ x
  have hinv : (P₁ x).symm u = Q ((P₂ x).symm u) := by
    apply (P₁ x).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← hQx, ContinuousLinearEquiv.apply_symm_apply]
  rw [hinv, Q.norm_map]

/-- Equation (3) (`main.tex:164`): in an orthonormal archetype basis `b`, the material metric is
`g_P(u, v) = ∑ α, (P⁻¹ u)_α (P⁻¹ v)_α`. -/
theorem metric_coord_eq [CompleteSpace E] {ι : Type*} [Fintype ι] (P : FrameField I M)
    (b : OrthonormalBasis ι ℝ E) (x : M) (u v : TangentSpace I x) :
    P.metric.inner x u v =
      ∑ α, b.repr ((P x).symm u) α * b.repr ((P x).symm v) α := by
  rw [metric_inner_apply]
  calc
    ⟪(P x).symm u, (P x).symm v⟫_ℝ
      = ⟪b.repr ((P x).symm u), b.repr ((P x).symm v)⟫_ℝ := (b.repr.inner_map_map _ _).symm
    _ = ∑ α, b.repr ((P x).symm u) α * b.repr ((P x).symm v) α := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [mul_comm]

/-- Matrix identity `g = (P Pᵀ)⁻¹` (`main.tex:162`) on the model space `E` with an orthonormal
basis `b`. -/
theorem metric_matrix_mul_eq_one [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : FrameField 𝓘(ℝ, E) E) (b : OrthonormalBasis ι ℝ E) (x : E) :
    let Pe : E ≃ₗ[ℝ] E := (P x).toLinearEquiv.trans (NormedSpace.fromTangentSpace x).toLinearEquiv
    let Pmat : Matrix ι ι ℝ := LinearMap.toMatrix b.toBasis b.toBasis Pe.toLinearMap
    let Gmat : Matrix ι ι ℝ := Matrix.of fun i j ↦ P.metric.inner x (b i) (b j)
    (Pmat * Pmatᵀ) * Gmat = 1 := by
  intro Pe Pmat Gmat
  have hmul : Pmat * LinearMap.toMatrix b.toBasis b.toBasis Pe.symm.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix_comp]
    have hcomp : Pe.toLinearMap.comp Pe.symm.toLinearMap = LinearMap.id := by
      ext v; simp
    rw [hcomp, LinearMap.toMatrix_id]
  have hmul' : LinearMap.toMatrix b.toBasis b.toBasis Pe.symm.toLinearMap * Pmat = 1 := by
    rw [← LinearMap.toMatrix_comp]
    have hcomp : Pe.symm.toLinearMap.comp Pe.toLinearMap = LinearMap.id := by
      ext v; simp
    rw [hcomp, LinearMap.toMatrix_id]
  have hG : Gmat =
      (LinearMap.toMatrix b.toBasis b.toBasis Pe.symm.toLinearMap)ᵀ *
        LinearMap.toMatrix b.toBasis b.toBasis Pe.symm.toLinearMap := by
    ext i j
    simp only [Gmat, P.metric_coord_eq b x (b i) (b j), Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    rfl
  rw [hG]
  calc
    (Pmat * Pmatᵀ) * ((LinearMap.toMatrix b.toBasis b.toBasis Pe.symm.toLinearMap)ᵀ *
        LinearMap.toMatrix b.toBasis b.toBasis Pe.symm.toLinearMap)
      = Pmat * ((Pmatᵀ * (LinearMap.toMatrix b.toBasis b.toBasis Pe.symm.toLinearMap)ᵀ) *
          LinearMap.toMatrix b.toBasis b.toBasis Pe.symm.toLinearMap) := by
        simp only [Matrix.mul_assoc]
    _ = Pmat * ((LinearMap.toMatrix b.toBasis b.toBasis Pe.symm.toLinearMap * Pmat)ᵀ *
          LinearMap.toMatrix b.toBasis b.toBasis Pe.symm.toLinearMap) := by
        rw [← Matrix.transpose_mul]
    _ = 1 := by
        rw [hmul', Matrix.transpose_one, Matrix.one_mul, hmul]

end FrameField

end Metric

/-! ### The 1-jet groupoid `Π¹(M, M)` and constitutive laws (`main.tex` §4.1, lines 258–275) -/

section OneJetAndConstitutive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- Object wrapper for the 1-jet linear isomorphism groupoid `Π¹(M, M)`, preventing orphan
`Groupoid` instances on the bare manifold type `M`. -/
@[ext]
structure OneJetObj (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] where
  /-- Wrap a body point `x : M` as an object of `Π¹(M, M)`. -/
  mk ::
  /-- Underlying point in `M`. -/
  as : M

namespace OneJetObj

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

@[simp]
theorem mk_as (x : OneJetObj I M) : mk x.as = x := by rfl

/-- Category structure on `Π¹(M, M)` whose arrows `x ⟶ y` are continuous linear equivalences
`TangentSpace I x.as ≃L[ℝ] TangentSpace I y.as` (`main.tex:556`). -/
instance instCategory : Category (OneJetObj I M) where
  Hom x y := TangentSpace I x.as ≃L[ℝ] TangentSpace I y.as
  id x := ContinuousLinearEquiv.refl ℝ (TangentSpace I x.as)
  comp f g := ContinuousLinearEquiv.trans f g
  id_comp _ := ContinuousLinearEquiv.ext (funext fun _ ↦ rfl)
  comp_id _ := ContinuousLinearEquiv.ext (funext fun _ ↦ rfl)
  assoc _ _ _ := ContinuousLinearEquiv.ext (funext fun _ ↦ rfl)

/-- Groupoid structure on `Π¹(M, M)` with inversion given by `.symm`. -/
instance instGroupoid : Groupoid (OneJetObj I M) where
  inv f := ContinuousLinearEquiv.symm f
  inv_comp f := ContinuousLinearEquiv.ext (funext fun v ↦
    ContinuousLinearEquiv.apply_symm_apply f v)
  comp_inv f := ContinuousLinearEquiv.ext (funext fun v ↦
    ContinuousLinearEquiv.symm_apply_apply f v)

/-- View a 1-jet arrow `f : x ⟶ y` as a continuous linear equivalence
`TangentSpace I x.as ≃L[ℝ] TangentSpace I y.as`. -/
@[expose]
def toCLE {x y : OneJetObj I M} (f : x ⟶ y) :
    TangentSpace I x.as ≃L[ℝ] TangentSpace I y.as :=
  f

/-- View a continuous linear equivalence `TangentSpace I x.as ≃L[ℝ] TangentSpace I y.as` as a
1-jet arrow `x ⟶ y`. -/
@[expose]
def ofCLE {x y : OneJetObj I M} (f : TangentSpace I x.as ≃L[ℝ] TangentSpace I y.as) :
    x ⟶ y :=
  f

@[simp]
theorem toCLE_ofCLE {x y : OneJetObj I M}
    (f : TangentSpace I x.as ≃L[ℝ] TangentSpace I y.as) :
    toCLE (ofCLE f) = f := by
  rfl

@[simp]
theorem ofCLE_toCLE {x y : OneJetObj I M} (f : x ⟶ y) :
    ofCLE (toCLE f) = f := by
  rfl

@[simp]
theorem toCLE_id (x : OneJetObj I M) :
    toCLE (𝟙 x) = ContinuousLinearEquiv.refl ℝ (TangentSpace I x.as) := by
  rfl

@[simp]
theorem toCLE_comp {x y z : OneJetObj I M} (f : x ⟶ y) (g : y ⟶ z) :
    toCLE (f ≫ g) = (toCLE f).trans (toCLE g) := by
  rfl

@[simp]
theorem toCLE_inv {x y : OneJetObj I M} (f : x ⟶ y) :
    toCLE (CategoryTheory.inv f) = (toCLE f).symm := by
  rw [← Groupoid.inv_eq_inv]
  rfl

end OneJetObj

/-- Simple elastic constitutive law `T = T(F, X)` assigning a response in `Stress` (e.g. Cauchy
stress) to each local deformation gradient `F : T_X M ≃L[ℝ] V` at `X : M` (`main.tex:260`). -/
@[ext]
structure ConstitutiveLaw (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] (V Stress : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- Pointwise constitutive response `T(F, X)`. -/
  response : ∀ x : M, (TangentSpace I x ≃L[ℝ] V) → Stress

namespace ConstitutiveLaw

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V Stress : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A 1-jet arrow `g : T_x M ≃L[ℝ] T_y M` is a material isomorphism from `x` to `y` for `T`
if `T(F ∘ g, x) = T(F, y)` for all invertible deformation gradients `F : T_y M ≃L[ℝ] V`
(`main.tex:270`). -/
def IsMaterialIso (T : ConstitutiveLaw I M V Stress) {x y : OneJetObj I M} (g : x ⟶ y) : Prop :=
  ∀ F : TangentSpace I y.as ≃L[ℝ] V,
    T.response x.as ((OneJetObj.toCLE g).trans F) = T.response y.as F

theorem isMaterialIso_def (T : ConstitutiveLaw I M V Stress) {x y : OneJetObj I M} (g : x ⟶ y) :
    T.IsMaterialIso g =
      ∀ F : TangentSpace I y.as ≃L[ℝ] V,
        T.response x.as ((OneJetObj.toCLE g).trans F) = T.response y.as F := by
  rfl

@[simp]
theorem isMaterialIso_iff (T : ConstitutiveLaw I M V Stress) {x y : OneJetObj I M} (g : x ⟶ y) :
    T.IsMaterialIso g ↔
      ∀ F : TangentSpace I y.as ≃L[ℝ] V,
        T.response x.as ((OneJetObj.toCLE g).trans F) = T.response y.as F := by
  rfl

/-- Local material symmetry at `x : M` (`main.tex:264`): `T(F ∘ g, x) = T(F, x)` for all
`F : T_x M ≃L[ℝ] V`. -/
def IsSymmetryAt (T : ConstitutiveLaw I M V Stress) (x : M)
    (g : TangentSpace I x ≃L[ℝ] TangentSpace I x) : Prop :=
  T.IsMaterialIso (x := OneJetObj.mk x) (y := OneJetObj.mk x) (OneJetObj.ofCLE g)

@[simp]
theorem isSymmetryAt_iff (T : ConstitutiveLaw I M V Stress) (x : M)
    (g : TangentSpace I x ≃L[ℝ] TangentSpace I x) :
    T.IsSymmetryAt x g ↔
      ∀ F : TangentSpace I x ≃L[ℝ] V, T.response x (g.trans F) = T.response x F := by
  simp only [IsSymmetryAt, isMaterialIso_iff, OneJetObj.toCLE_ofCLE]

/-- Unimodular (unit-determinant) local material symmetry at `x : M` (`G ∈ SL(T_x M)`,
`main.tex:262–266`). Uses `Module.finBasis` under `[FiniteDimensional ℝ E]` so the determinant is
the genuine matrix determinant rather than Mathlib's totalized infinite-dimensional default `1`. -/
def IsUnimodularSymmetryAt [FiniteDimensional ℝ E] (T : ConstitutiveLaw I M V Stress) (x : M)
    (g : TangentSpace I x ≃L[ℝ] TangentSpace I x) : Prop :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  T.IsSymmetryAt x g ∧
    (LinearMap.toMatrix b b (g : TangentSpace I x →ₗ[ℝ] TangentSpace I x)).det = 1

@[simp]
theorem isUnimodularSymmetryAt_iff [FiniteDimensional ℝ E] (T : ConstitutiveLaw I M V Stress)
    (x : M) (g : TangentSpace I x ≃L[ℝ] TangentSpace I x) :
    T.IsUnimodularSymmetryAt x g ↔
      T.IsSymmetryAt x g ∧ LinearMap.det (g : TangentSpace I x →ₗ[ℝ] TangentSpace I x) = 1 := by
  dsimp only [IsUnimodularSymmetryAt]
  rw [LinearMap.det_toMatrix]

/-- The identity transformation is always a unimodular symmetry. -/
theorem isUnimodularSymmetryAt_refl [FiniteDimensional ℝ E] (T : ConstitutiveLaw I M V Stress)
    (x : M) : T.IsUnimodularSymmetryAt x (ContinuousLinearEquiv.refl ℝ (TangentSpace I x)) := by
  rw [isUnimodularSymmetryAt_iff]
  refine ⟨?_, ?_⟩
  · rw [isSymmetryAt_iff]; intro F; congr 1
  · change LinearMap.det (LinearMap.id : TangentSpace I x →ₗ[ℝ] TangentSpace I x) = 1
    exact LinearMap.det_id

/-- Non-degeneracy sanity check: in any nonzero finite-dimensional archetype, `2 • id` has
determinant `2 ^ dim ≠ 1` and fails `IsUnimodularSymmetryAt`. -/
theorem not_isUnimodularSymmetryAt_two_smul [FiniteDimensional ℝ E] [Nontrivial E]
    (T : ConstitutiveLaw I M V Stress) (x : M) :
    ¬ T.IsUnimodularSymmetryAt x
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)) := by
  rw [isUnimodularSymmetryAt_iff]
  rintro ⟨_, hdet⟩
  have hmap : ((ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero) :
        TangentSpace I x ≃L[ℝ] TangentSpace I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x) =
      (2 : ℝ) • LinearMap.id := by
    ext v; simp [ContinuousLinearEquiv.smulLeft]
  rw [hmap, LinearMap.det_smul, LinearMap.det_id, mul_one] at hdet
  have hpos : 0 < Module.finrank ℝ (TangentSpace I x) := by
    have : Nontrivial (TangentSpace I x) := ‹Nontrivial E›
    exact Module.finrank_pos
  have hgt : (1 : ℝ) < (2 : ℝ) ^ Module.finrank ℝ (TangentSpace I x) :=
    one_lt_pow₀ one_lt_two hpos.ne'
  exact hgt.ne' hdet

/-- The wide material subgroupoid `G_T ≤ Π¹(M, M)` consisting of all material isomorphisms of
`T` (`main.tex:274`). -/
def materialSubgroupoid (T : ConstitutiveLaw I M V Stress) :
    Subgroupoid (OneJetObj I M) where
  arrows x y := {g | T.IsMaterialIso g}
  inv := fun {x y} {g} hg ↦ by
    rw [Set.mem_ofPred_eq, isMaterialIso_iff] at hg ⊢
    intro F
    have h1 := hg ((OneJetObj.toCLE (Groupoid.inv g)).trans F)
    have hcomp : (OneJetObj.toCLE g).trans ((OneJetObj.toCLE (Groupoid.inv g)).trans F) = F := by
      ext v
      rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
        Groupoid.inv_eq_inv, OneJetObj.toCLE_inv]
      simp
    rw [hcomp] at h1
    exact h1.symm
  mul := fun {x y z} {g} hg {h} hh ↦ by
    rw [Set.mem_ofPred_eq, isMaterialIso_iff] at hg hh ⊢
    intro F
    have h1 : (OneJetObj.toCLE (g ≫ h)).trans F =
        (OneJetObj.toCLE g).trans ((OneJetObj.toCLE h).trans F) := by
      ext v; rfl
    rw [h1, hg ((OneJetObj.toCLE h).trans F), hh F]

@[simp]
theorem mem_materialSubgroupoid_arrows (T : ConstitutiveLaw I M V Stress)
    {x y : OneJetObj I M} (g : x ⟶ y) :
    g ∈ T.materialSubgroupoid.arrows x y ↔ T.IsMaterialIso g := by
  rfl

/-- Every body point carries the identity material isomorphism, so `T.materialSubgroupoid` is
wide. -/
theorem materialSubgroupoid_isWide (T : ConstitutiveLaw I M V Stress) :
    T.materialSubgroupoid.IsWide := by
  refine ⟨fun x ↦ ?_⟩
  rw [mem_materialSubgroupoid_arrows, isMaterialIso_iff]
  intro F
  congr 1

@[simp]
theorem mem_materialSubgroupoid_objs (T : ConstitutiveLaw I M V Stress) (x : OneJetObj I M) :
    x ∈ T.materialSubgroupoid.objs :=
  Subgroupoid.mem_objs_of_src T.materialSubgroupoid (T.materialSubgroupoid_isWide.id_mem x)

/-- Vertex subgroup of `T.materialSubgroupoid` at `x` consists precisely of the local material
symmetries at `x`. -/
theorem mem_vertexSubgroup_iff_isSymmetryAt (T : ConstitutiveLaw I M V Stress) (x : M)
    (g : TangentSpace I x ≃L[ℝ] TangentSpace I x) :
    OneJetObj.ofCLE g ∈
        T.materialSubgroupoid.vertexSubgroup (T.mem_materialSubgroupoid_objs (OneJetObj.mk x)) ↔
      T.IsSymmetryAt x g := by
  rfl

/-- A body is materially uniform if its material groupoid is transitive: every pair of points is
connected by a material isomorphism (`main.tex:274, 365`). -/
def IsUniform (T : ConstitutiveLaw I M V Stress) : Prop :=
  ∀ x y : OneJetObj I M, ∃ g : x ⟶ y, T.IsMaterialIso g

theorem isUniform_iff_nonempty_hom (T : ConstitutiveLaw I M V Stress) :
    T.IsUniform ↔
      ∀ x y : OneJetObj I M, Nonempty
        ((⟨x, T.mem_materialSubgroupoid_objs x⟩ : T.materialSubgroupoid.objs) ⟶
          ⟨y, T.mem_materialSubgroupoid_objs y⟩) := by
  constructor
  · intro h x y
    obtain ⟨g, hg⟩ := h x y
    exact ⟨⟨g, hg⟩⟩
  · intro h x y
    obtain ⟨⟨g, hg⟩⟩ := h x y
    exact ⟨g, hg⟩

/-- Constitutive law induced by an archetype response `T₀` and a smooth implant frame field `P`:
`T(F, x) = T₀(F ∘ P(x))` (`main.tex:102`). -/
def ofFrameField [IsManifold I ∞ M] (P : FrameField I M)
    (T₀ : (E ≃L[ℝ] V) → Stress) : ConstitutiveLaw I M V Stress where
  response x F := T₀ ((P x).trans F)

@[simp]
theorem ofFrameField_response [IsManifold I ∞ M] (P : FrameField I M)
    (T₀ : (E ≃L[ℝ] V) → Stress) (x : M) (F : TangentSpace I x ≃L[ℝ] V) :
    (ofFrameField P T₀).response x F = T₀ ((P x).trans F) := by
  rfl

/-- Every material isomorphism `P_{xy}` of `P` belongs to the material subgroupoid of
`ofFrameField P T₀`. -/
theorem materialIso_mem_ofFrameField [IsManifold I ∞ M] (P : FrameField I M)
    (T₀ : (E ≃L[ℝ] V) → Stress) (x y : M) :
    OneJetObj.ofCLE (P.materialIso x y) ∈
      (ofFrameField P T₀).materialSubgroupoid.arrows (OneJetObj.mk x) (OneJetObj.mk y) := by
  rw [mem_materialSubgroupoid_arrows, isMaterialIso_iff]
  intro F
  simp only [ofFrameField_response, OneJetObj.toCLE_ofCLE, FrameField.materialIso_def]
  congr 1
  ext v
  simp

/-- Any body modeled by a smooth global frame field `P` via an archetype response is materially
uniform. -/
theorem ofFrameField_isUniform [IsManifold I ∞ M] (P : FrameField I M)
    (T₀ : (E ≃L[ℝ] V) → Stress) : (ofFrameField P T₀).IsUniform :=
  fun x y ↦ ⟨OneJetObj.ofCLE (P.materialIso x.as y.as),
    materialIso_mem_ofFrameField P T₀ x.as y.as⟩

end ConstitutiveLaw

section DerivedSubgroupoids

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Wide triclinic subgroupoid of `Π¹(M, M)` generated by a frame field `P`, having the unique
arrow `P_{xy} = P(y) ∘ P(x)⁻¹` between each pair of points `x, y : M`. -/
def FrameField.materialSubgroupoid (P : FrameField I M) :
    Subgroupoid (OneJetObj I M) where
  arrows x y := {g | OneJetObj.toCLE g = P.materialIso x.as y.as}
  inv := fun {x y} {g} hg ↦ by
    rw [Set.mem_ofPred_eq] at hg ⊢
    rw [Groupoid.inv_eq_inv, OneJetObj.toCLE_inv, hg, FrameField.materialIso_symm]
  mul := fun {x y z} {g} hg {h} hh ↦ by
    rw [Set.mem_ofPred_eq] at hg hh ⊢
    rw [OneJetObj.toCLE_comp, hg, hh, FrameField.materialIso_trans]

@[simp]
theorem FrameField.mem_materialSubgroupoid_arrows (P : FrameField I M)
    {x y : OneJetObj I M} (g : x ⟶ y) :
    g ∈ P.materialSubgroupoid.arrows x y ↔ OneJetObj.toCLE g = P.materialIso x.as y.as := by
  rfl

theorem FrameField.materialSubgroupoid_isWide (P : FrameField I M) :
    P.materialSubgroupoid.IsWide := by
  refine ⟨fun x ↦ ?_⟩
  rw [FrameField.mem_materialSubgroupoid_arrows]
  simp

/-- Wide metric-preserving subgroupoid of `Π¹(M, M)` associated with a Riemannian metric `g`,
whose arrows from `x` to `y` are the linear isometries `T_x M ≃L[ℝ] T_y M` preserving `g`. -/
def metricSubgroupoid (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    Subgroupoid (OneJetObj I M) where
  arrows x y :=
    {f | ∀ u v, g.inner y.as (OneJetObj.toCLE f u) (OneJetObj.toCLE f v) = g.inner x.as u v}
  inv := fun {x y} {f} hf ↦ by
    rw [Set.mem_ofPred_eq] at hf ⊢
    intro u v
    have h := hf ((OneJetObj.toCLE f).symm u) ((OneJetObj.toCLE f).symm v)
    simp only [Groupoid.inv_eq_inv, OneJetObj.toCLE_inv,
      ContinuousLinearEquiv.apply_symm_apply] at h ⊢
    exact h.symm
  mul := fun {x y z} {f₁} hf₁ {f₂} hf₂ ↦ by
    rw [Set.mem_ofPred_eq] at hf₁ hf₂ ⊢
    intro u v
    simp only [OneJetObj.toCLE_comp, ContinuousLinearEquiv.trans_apply]
    exact (hf₂ (OneJetObj.toCLE f₁ u) (OneJetObj.toCLE f₁ v)).trans (hf₁ u v)

@[simp]
theorem mem_metricSubgroupoid_arrows
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {x y : OneJetObj I M} (f : x ⟶ y) :
    f ∈ (metricSubgroupoid g).arrows x y ↔
      ∀ u v, g.inner y.as (OneJetObj.toCLE f u) (OneJetObj.toCLE f v) = g.inner x.as u v := by
  rfl

theorem metricSubgroupoid_isWide
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    (metricSubgroupoid g).IsWide := by
  refine ⟨fun x ↦ ?_⟩
  rw [mem_metricSubgroupoid_arrows]
  intro u v
  rfl

/-- Wide subgroupoid of `Π¹(M, M)` generated by a frame field `P` and an archetype symmetry group
`G : Subgroup (E ≃L[ℝ] E)` (`main.tex:100, 173, 182, 186`), whose arrows `x ⟶ y` have the form
`P(y) ∘ g ∘ P(x)⁻¹` for `g ∈ G` (diagrammatically `(P x).symm.trans (g.trans (P y))`). -/
def FrameField.symSubgroupoid (P : FrameField I M) (G : Subgroup (E ≃L[ℝ] E)) :
    Subgroupoid (OneJetObj I M) where
  arrows x y := {f | ∃ g ∈ G, OneJetObj.toCLE f = (P x.as).symm.trans (g.trans (P y.as))}
  inv := fun {x y} {f} ⟨g, hg, hfg⟩ ↦ ⟨g⁻¹, G.inv_mem hg, by
    rw [Groupoid.inv_eq_inv, OneJetObj.toCLE_inv, hfg]
    exact DFunLike.ext _ _ fun _ ↦ rfl⟩
  mul := fun {x y z} {f₁} ⟨g₁, hg₁, hf₁⟩ {f₂} ⟨g₂, hg₂, hf₂⟩ ↦ ⟨g₂ * g₁, G.mul_mem hg₂ hg₁, by
    rw [OneJetObj.toCLE_comp, hf₁, hf₂]
    exact DFunLike.ext _ _ fun v ↦ by simp; rfl⟩

@[simp]
theorem FrameField.mem_symSubgroupoid_arrows (P : FrameField I M) (G : Subgroup (E ≃L[ℝ] E))
    {x y : OneJetObj I M} (f : x ⟶ y) :
    f ∈ (P.symSubgroupoid G).arrows x y ↔
      ∃ g ∈ G, OneJetObj.toCLE f = (P x.as).symm.trans (g.trans (P y.as)) := by
  rfl

theorem FrameField.symSubgroupoid_isWide (P : FrameField I M) (G : Subgroup (E ≃L[ℝ] E)) :
    (P.symSubgroupoid G).IsWide :=
  ⟨fun x ↦ ⟨1, G.one_mem, DFunLike.ext _ _ fun v ↦ by
    change v = (P x.as) ((P x.as).symm v); exact (ContinuousLinearEquiv.apply_symm_apply _ _).symm⟩⟩

/-- When `G = ⊥` (triclinic trivial symmetry), `P.symSubgroupoid ⊥` equals `P.materialSubgroupoid`.
-/
@[simp]
theorem FrameField.symSubgroupoid_bot (P : FrameField I M) :
    P.symSubgroupoid ⊥ = P.materialSubgroupoid := by
  ext x y f
  simp only [FrameField.mem_symSubgroupoid_arrows, Subgroup.mem_bot,
    FrameField.mem_materialSubgroupoid_arrows]
  exact ⟨fun ⟨g, hg, hfg⟩ ↦ hfg.trans (DFunLike.ext _ _ fun v ↦ by
      subst hg; change (P y.as) ((P x.as).symm v) = _; simp [FrameField.materialIso_apply]),
    fun hf ↦ ⟨1, rfl, hf.trans (DFunLike.ext _ _ fun v ↦ by
      change P.materialIso x.as y.as v = (P y.as) ((P x.as).symm v)
      simp [FrameField.materialIso_apply])⟩⟩

theorem FrameField.materialSubgroupoid_le_symSubgroupoid (P : FrameField I M)
    (G : Subgroup (E ≃L[ℝ] E)) : P.materialSubgroupoid ≤ P.symSubgroupoid G := by
  rintro ⟨x, y, f⟩ hf
  change OneJetObj.toCLE f = P.materialIso x.as y.as at hf
  exact ⟨1, G.one_mem, hf.trans (DFunLike.ext _ _ fun v ↦ by
    change P.materialIso x.as y.as v = (P y.as) ((P x.as).symm v)
    simp [FrameField.materialIso_apply])⟩

theorem FrameField.materialIso_mem_symSubgroupoid (P : FrameField I M)
    (G : Subgroup (E ≃L[ℝ] E)) (x y : M) :
    OneJetObj.ofCLE (P.materialIso x y) ∈
      (P.symSubgroupoid G).arrows (OneJetObj.mk x) (OneJetObj.mk y) :=
  ⟨1, G.one_mem, DFunLike.ext _ _ fun v ↦ by
    change P.materialIso x y v = (P y) ((P x).symm v); simp [FrameField.materialIso_apply]⟩

/-- When an archetype symmetry group `G` consists of linear isometries (`main.tex:162`),
`P.symSubgroupoid G` preserves the induced material metric `P.metric`. -/
theorem FrameField.symSubgroupoid_le_metricSubgroupoid {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [CompleteSpace E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] (P : FrameField I' M') (G : Subgroup (E' ≃L[ℝ] E'))
    (hG : ∀ g ∈ G, ∀ u v : E', ⟪g u, g v⟫_ℝ = ⟪u, v⟫_ℝ) :
    P.symSubgroupoid G ≤ metricSubgroupoid P.metric := by
  rintro ⟨x, y, f⟩ ⟨g, hg, hfg⟩
  change ∀ u v,
    P.metric.inner y.as (OneJetObj.toCLE f u) (OneJetObj.toCLE f v) = P.metric.inner x.as u v
  rw [hfg]; intro u v
  simp only [FrameField.metric_inner_apply, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  exact hG g hg _ _

/-- Archetype symmetry subgroup of a constitutive law `T` at `x : M` pulled back by `P x`. -/
def ConstitutiveLaw.archetypeSymmetryGroup {V Stress : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (T : ConstitutiveLaw I M V Stress) (P : FrameField I M) (x : M) :
    Subgroup (E ≃L[ℝ] E) where
  carrier := {g | T.IsSymmetryAt x ((P x).symm.trans (g.trans (P x)))}
  one_mem' := by
    rw [Set.mem_ofPred_eq, ConstitutiveLaw.isSymmetryAt_iff]; intro F
    have hcomp : ((P x).symm.trans ((1 : E ≃L[ℝ] E).trans (P x))).trans F = F :=
      DFunLike.ext _ _ fun v ↦ by change F ((P x) ((P x).symm v)) = F v; simp
    rw [hcomp]
  mul_mem' {g₂ g₁} hg₂ hg₁ := by
    rw [Set.mem_ofPred_eq, ConstitutiveLaw.isSymmetryAt_iff] at hg₁ hg₂ ⊢; intro F
    have hcomp : (((P x).symm.trans ((g₂ * g₁).trans (P x))).trans F) =
        ((P x).symm.trans (g₁.trans (P x))).trans (((P x).symm.trans (g₂.trans (P x))).trans F) :=
      DFunLike.ext _ _ fun v ↦ by simp; rfl
    rw [hcomp, hg₁, hg₂]
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, ConstitutiveLaw.isSymmetryAt_iff] at hg ⊢; intro F
    have hcomp : ((P x).symm.trans (g.trans (P x))).trans
          (((P x).symm.trans (g⁻¹.trans (P x))).trans F) = F :=
      DFunLike.ext _ _ fun v ↦ by
        simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
        have hmul : (g⁻¹ * g) ((P x).symm v) = (P x).symm v := by rw [inv_mul_cancel]; rfl
        change F ((P x) ((g⁻¹ * g) ((P x).symm v))) = F v
        rw [hmul, ContinuousLinearEquiv.apply_symm_apply]
    have h1 := hg (((P x).symm.trans (g⁻¹.trans (P x))).trans F)
    rw [hcomp] at h1; exact h1.symm

@[simp]
theorem ConstitutiveLaw.mem_archetypeSymmetryGroup_iff {V Stress : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (T : ConstitutiveLaw I M V Stress) (P : FrameField I M) (x : M)
    (g : E ≃L[ℝ] E) :
    g ∈ T.archetypeSymmetryGroup P x ↔ T.IsSymmetryAt x ((P x).symm.trans (g.trans (P x))) :=
  Iff.rfl

/-- If every `P_{xy}` is a material isomorphism of `T`, then `T.materialSubgroupoid` coincides
with `P.symSubgroupoid (T.archetypeSymmetryGroup P x₀)` at any basepoint `x₀ : M`. -/
theorem ConstitutiveLaw.materialSubgroupoid_eq_symSubgroupoid {V Stress : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : ConstitutiveLaw I M V Stress)
    (P : FrameField I M) (hP : P.materialSubgroupoid ≤ T.materialSubgroupoid) (x₀ : M) :
    T.materialSubgroupoid = P.symSubgroupoid (T.archetypeSymmetryGroup P x₀) := by
  have hPiso (a b : M) : OneJetObj.ofCLE (P.materialIso a b) ∈
      T.materialSubgroupoid.arrows (OneJetObj.mk a) (OneJetObj.mk b) :=
    @hP ⟨OneJetObj.mk a, OneJetObj.mk b, OneJetObj.ofCLE (P.materialIso a b)⟩
      (by change OneJetObj.toCLE (OneJetObj.ofCLE (P.materialIso a b)) = P.materialIso a b; simp)
  ext x y f
  change T.IsMaterialIso f ↔
    ∃ g ∈ T.archetypeSymmetryGroup P x₀, OneJetObj.toCLE f = (P x.as).symm.trans (g.trans (P y.as))
  constructor
  · intro hf
    let g : E ≃L[ℝ] E := (P x.as).trans ((OneJetObj.toCLE f).trans (P y.as).symm)
    refine ⟨g, ?_, DFunLike.ext _ _ fun v ↦ by simp [g]⟩
    rw [ConstitutiveLaw.mem_archetypeSymmetryGroup_iff, ConstitutiveLaw.isSymmetryAt_iff]; intro F
    have hconj : ((P x₀).symm.trans (g.trans (P x₀))) =
        OneJetObj.toCLE (OneJetObj.ofCLE (P.materialIso x₀ x.as) ≫ f ≫
          OneJetObj.ofCLE (P.materialIso y.as x₀)) :=
      DFunLike.ext _ _ fun v ↦ by simp [g, FrameField.materialIso_apply]
    have hm := T.materialSubgroupoid.mul (hPiso x₀ x.as)
      (T.materialSubgroupoid.mul ((T.mem_materialSubgroupoid_arrows f).mpr hf) (hPiso y.as x₀))
    rw [hconj]; exact (T.isMaterialIso_iff _).mp hm F
  · rintro ⟨g, hg, hfg⟩
    rw [ConstitutiveLaw.mem_archetypeSymmetryGroup_iff, ConstitutiveLaw.isSymmetryAt_iff] at hg
    rw [ConstitutiveLaw.isMaterialIso_iff]; intro F
    have hdecomp : OneJetObj.toCLE f =
        OneJetObj.toCLE (OneJetObj.ofCLE (P.materialIso x.as x₀) ≫
          OneJetObj.ofCLE ((P x₀).symm.trans (g.trans (P x₀))) ≫
          OneJetObj.ofCLE (P.materialIso x₀ y.as)) :=
      hfg.trans (DFunLike.ext _ _ fun v ↦ by simp [FrameField.materialIso_apply])
    have hm := T.materialSubgroupoid.mul (hPiso x.as x₀)
      (T.materialSubgroupoid.mul ((T.mem_materialSubgroupoid_arrows _).mpr hg) (hPiso x₀ y.as))
    rw [hdecomp]; exact (T.isMaterialIso_iff _).mp hm F

end DerivedSubgroupoids

end OneJetAndConstitutive

section DiscreteConnectionUniqueness

/-- Any continuous map from a manifold into a metric space with countable image is locally
constant (since every point has a preconnected chart neighborhood). -/
theorem isLocallyConstant_of_continuous_of_countable_range
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {Y : Type*} [MetricSpace Y] {f : M → Y} (hf : Continuous f)
    (hcnt : (Set.range f).Countable) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro x
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin (I := I) x)
  let SE : Set E := Metric.ball (extChartAt I x x) r ∩ Set.range I
  have hSE_conn : IsPreconnected SE :=
    ((convex_ball (extChartAt I x x) r).inter I.convex_range).isPreconnected
  have hW_conn : IsPreconnected ((extChartAt I x).symm '' SE) :=
    hSE_conn.image _ ((continuousOn_extChartAt_symm (I := I) x).mono hr_sub)
  have hW_mem : (extChartAt I x).symm '' SE ∈ 𝓝 x := by
    refine Filter.mem_of_superset (Filter.inter_mem (extChartAt_source_mem_nhds (I := I) x)
      ((continuousAt_extChartAt (I := I) x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr_pos))) ?_
    rintro y ⟨hy_src, hy_ball⟩
    exact ⟨extChartAt I x y, ⟨hy_ball, ⟨chartAt H x y, rfl⟩⟩, (extChartAt I x).left_inv hy_src⟩
  have hx_mem : x ∈ (extChartAt I x).symm '' SE :=
    ⟨extChartAt I x x, ⟨Metric.mem_ball_self hr_pos, ⟨chartAt H x x, rfl⟩⟩,
      (extChartAt I x).left_inv (mem_extChartAt_source (I := I) x)⟩
  filter_upwards [hW_mem] with y hy_mem
  by_contra hne
  have hpos : 0 < dist (f y) (f x) := dist_pos.mpr hne
  let d : M → ℝ := fun z ↦ dist (f z) (f x)
  have hIcc : Set.Icc (0 : ℝ) (d y) ⊆ Set.range d := by
    have hIVT := hW_conn.intermediate_value (f := d) hx_mem hy_mem
      (hf.dist continuous_const).continuousOn
    rw [show d x = 0 from dist_self (f x)] at hIVT
    exact Set.Subset.trans hIVT (Set.image_subset_range d ((extChartAt I x).symm '' SE))
  have hd_cnt : (Set.range d).Countable := by
    rw [show Set.range d = (fun w : Y ↦ dist w (f x)) '' Set.range f by ext t; simp [d]]
    exact hcnt.image _
  have hle : Cardinal.mk (Set.Icc (0 : ℝ) (d y)) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (hd_cnt.mono hIcc)
  rw [Cardinal.mk_Icc_real hpos] at hle
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hle

/-- If `y ↦ P₁(y) ∘ P₂(y)⁻¹` is locally constant, the induced material connections coincide. -/
theorem FrameField.covariantDerivative_eq_of_isLocallyConstant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {P₁ P₂ : FrameField I M}
    (hloc : IsLocallyConstant (fun y : M ↦ (P₁ y).trans (P₂ y).symm)) :
    P₁.covariantDerivative = P₂.covariantDerivative := by
  ext σ x v
  let C : E ≃L[ℝ] E := (P₁ x).trans (P₂ x).symm
  have hgerms : (fun y ↦ (P₂ y).symm (σ y)) =ᶠ[𝓝 x]
      (C.toContinuousLinearMap ∘ fun y ↦ (P₁ y).symm (σ y)) := by
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hloc x] with y hy
    change (P₂ y).symm (σ y) = ((P₁ x).trans (P₂ x).symm) ((P₁ y).symm (σ y))
    rw [← hy]; simp
  rw [P₁.covariantDerivative_apply, P₂.covariantDerivative_apply,
    Filter.EventuallyEq.mvfderiv_eq hgerms]
  by_cases hg : MDiffAt (fun y ↦ (P₁ y).symm (σ y)) x
  · rw [C.toContinuousLinearMap.mvfderiv_comp_apply hg]
    dsimp only [C]
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  · have hCg : ¬MDiffAt (C.toContinuousLinearMap ∘ fun y ↦ (P₁ y).symm (σ y)) x := fun h ↦
      hg <| by
        simpa [Function.comp_def] using C.symm.toContinuousLinearMap.mdifferentiableAt.comp x h
    rw [TauCeti.mvfderiv_eq_zero_iff.mpr (mfderiv_zero_of_not_mdifferentiableAt hg),
      TauCeti.mvfderiv_eq_zero_iff.mpr (mfderiv_zero_of_not_mdifferentiableAt hCg)]; simp

/-- A subgroup of `E ≃L[ℝ] E` whose image in `E →L[ℝ] E` is discrete in a finite-dimensional
space is countable. -/
theorem countable_of_discreteTopology_cle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Subgroup (E ≃L[ℝ] E))
    (hG : DiscreteTopology ((fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) '' (G : Set (E ≃L[ℝ] E)))) :
    Countable G := by
  let S : Set (E →L[ℝ] E) := (fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) '' (G : Set (E ≃L[ℝ] E))
  have : DiscreteTopology S := hG
  have : Countable S := (TopologicalSpace.separableSpace_iff_countable (α := S)).mp inferInstance
  refine Function.Injective.countable (β := S)
    (f := fun g ↦ ⟨(g.1 : E →L[ℝ] E), ⟨g.1, g.2, rfl⟩⟩) fun g₁ g₂ h ↦ ?_
  exact Subtype.ext (ContinuousLinearEquiv.coe_injective (congrArg Subtype.val h))

/-- Continuity of `y ↦ ((P₁ y).trans (P₂ y).symm : E →L[ℝ] E)` on a finite-dimensional
manifold. -/
theorem FrameField.continuous_comp_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (P₁ P₂ : FrameField I M) :
    Continuous (fun y : M ↦ (((P₁ y).trans (P₂ y).symm : E ≃L[ℝ] E) : E →L[ℝ] E)) := by
  let b := Module.finBasis ℝ E
  let term : Fin (finrank ℝ E) → M → (E →L[ℝ] E) := fun i y ↦
    ContinuousLinearMap.smulRightL ℝ E E
      (LinearMap.toContinuousLinearMap (b.coord i)) ((P₂ y).symm (P₁ y (b i)))
  have hterm_cont (i : Fin (finrank ℝ E)) : Continuous (term i) :=
    (ContinuousLinearMap.smulRightL ℝ E E
      (LinearMap.toContinuousLinearMap (b.coord i))).continuous.comp
      ((P₂.contMDiff_pullback (le_refl ∞)
        (P₁.contMDiff_pushforward (le_refl ∞) contMDiff_const)).continuous)
  have hsum :
      (fun y : M ↦ (((P₁ y).trans (P₂ y).symm : E ≃L[ℝ] E) : E →L[ℝ] E)) =
        fun y : M ↦ ∑ i ∈ Finset.univ, term i y := by
    funext y; ext v; rw [sum_apply]; simp only [term]
    change (P₂ y).symm (P₁ y v) = ∑ i ∈ Finset.univ, b.coord i v • (P₂ y).symm (P₁ y (b i))
    have hv := congrArg (fun u : E ↦ (P₂ y).symm (P₁ y u)) (b.sum_repr v)
    conv_lhs => rw [← hv]
    simp only [map_sum, map_smul, Basis.coord_apply]
  rw [hsum]
  suffices ∀ s : Finset (Fin (finrank ℝ E)), Continuous (fun y : M ↦ ∑ i ∈ s, term i y) from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hterm_cont a).add ih

/-- For two frame fields `P₁, P₂` whose discrete symmetry subgroupoids `P₁.symSubgroupoid G₁`
and `P₂.symSubgroupoid G₂` have transitive intersection, `y ↦ P₁(y) ∘ P₂(y)⁻¹` is locally
constant. -/
theorem FrameField.isLocallyConstant_comp_of_discrete_symSubgroupoid
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (P₁ P₂ : FrameField I M) (G₁ G₂ : Subgroup (E ≃L[ℝ] E))
    (hG₁ : DiscreteTopology ((fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) '' (G₁ : Set (E ≃L[ℝ] E))))
    (hG₂ : DiscreteTopology ((fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) '' (G₂ : Set (E ≃L[ℝ] E))))
    (hunif : ∀ x y : M, ∃ f : OneJetObj.mk x ⟶ OneJetObj.mk y,
      f ∈ (P₁.symSubgroupoid G₁ ⊓ P₂.symSubgroupoid G₂).arrows (OneJetObj.mk x) (OneJetObj.mk y)) :
    IsLocallyConstant (fun y : M ↦ (P₁ y).trans (P₂ y).symm) := by
  have := countable_of_discreteTopology_cle G₁ hG₁
  have := countable_of_discreteTopology_cle G₂ hG₂
  rcases isEmpty_or_nonempty M with hE | hNE
  · rw [IsLocallyConstant.iff_eventually_eq]; intro x; exact (hE.false x).elim
  obtain ⟨x₀⟩ := hNE
  let F : M → (E →L[ℝ] E) := fun y ↦ (((P₁ y).trans (P₂ y).symm : E ≃L[ℝ] E) : E →L[ℝ] E)
  let A₀ : E ≃L[ℝ] E := (P₁ x₀).trans (P₂ x₀).symm
  let Φ : G₁ × G₂ → (E →L[ℝ] E) :=
    fun p ↦ ((p.1.1.symm.trans (A₀.trans p.2.1) : E ≃L[ℝ] E) : E →L[ℝ] E)
  have hsub : Set.range F ⊆ Set.range Φ := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨f, ⟨g₁, hg₁, hf₁⟩, ⟨g₂, hg₂, hf₂⟩⟩ := hunif x₀ y
    refine ⟨⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩, ?_⟩
    change ((g₁.symm.trans (A₀.trans g₂) : E ≃L[ℝ] E) : E →L[ℝ] E) = F y
    congr 1; refine DFunLike.ext _ _ fun v ↦ ?_
    have heq := congrArg (fun L : TangentSpace I x₀ ≃L[ℝ] TangentSpace I y ↦
      (P₂ y).symm (L (P₁ x₀ (g₁.symm v)))) (hf₁.symm.trans hf₂)
    simp at heq; exact heq.symm
  have hlocF : IsLocallyConstant F := isLocallyConstant_of_continuous_of_countable_range (I := I)
    (FrameField.continuous_comp_symm P₁ P₂) ((Set.countable_range Φ).mono hsub)
  rw [IsLocallyConstant.iff_eventually_eq] at hlocF ⊢
  intro x; filter_upwards [hlocF x] with y hy
  exact ContinuousLinearEquiv.coe_injective hy

/-- **Uniqueness of discrete material connection (`main.tex:100`)** via subgroupoids: if `P₁, P₂`
generate transitive intersection of discrete symmetry subgroupoids `P₁.symSubgroupoid G₁` and
`P₂.symSubgroupoid G₂`, their material connections coincide (`∇¹ = ∇²`). -/
theorem FrameField.covariantDerivative_eq_of_discrete_symSubgroupoid
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (P₁ P₂ : FrameField I M) (G₁ G₂ : Subgroup (E ≃L[ℝ] E))
    (hG₁ : DiscreteTopology ((fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) '' (G₁ : Set (E ≃L[ℝ] E))))
    (hG₂ : DiscreteTopology ((fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) '' (G₂ : Set (E ≃L[ℝ] E))))
    (hunif : ∀ x y : M, ∃ f : OneJetObj.mk x ⟶ OneJetObj.mk y,
      f ∈ (P₁.symSubgroupoid G₁ ⊓ P₂.symSubgroupoid G₂).arrows (OneJetObj.mk x) (OneJetObj.mk y)) :
    P₁.covariantDerivative = P₂.covariantDerivative :=
  FrameField.covariantDerivative_eq_of_isLocallyConstant
    (FrameField.isLocallyConstant_comp_of_discrete_symSubgroupoid P₁ P₂ G₁ G₂ hG₁ hG₂ hunif)

/-- **Uniqueness of discrete material connection (`main.tex:100`)** for a constitutive law `T`:
if `P₁, P₂` are any two smooth frame fields compatible with `T` and the symmetry group of `T` at
some basepoint `x₀ : M` is discrete in `E →L[ℝ] E`, then `P₁` and `P₂` determine the exact same
material connection `P₁.covariantDerivative = P₂.covariantDerivative`. -/
theorem FrameField.covariantDerivative_eq_of_discrete_constitutive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {V Stress : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : ConstitutiveLaw I M V Stress) (P₁ P₂ : FrameField I M)
    (hP₁ : P₁.materialSubgroupoid ≤ T.materialSubgroupoid)
    (hP₂ : P₂.materialSubgroupoid ≤ T.materialSubgroupoid) (x₀ : M)
    (hdisc : DiscreteTopology ((fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) ''
      (T.archetypeSymmetryGroup P₁ x₀ : Set (E ≃L[ℝ] E)))) :
    P₁.covariantDerivative = P₂.covariantDerivative := by
  have heq := T.materialSubgroupoid_eq_symSubgroupoid P₁ hP₁ x₀
  refine FrameField.covariantDerivative_eq_of_discrete_symSubgroupoid P₁ P₂
    (T.archetypeSymmetryGroup P₁ x₀) ⊥ hdisc ?_ fun x y ↦ ?_
  · have hbot : ((fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) ''
        ((⊥ : Subgroup (E ≃L[ℝ] E)) : Set (E ≃L[ℝ] E))) = {1} := by ext L; simp
    rw [hbot]; exact inferInstance
  · refine ⟨OneJetObj.ofCLE (P₂.materialIso x y), ?_, ?_⟩
    · rw [← heq]
      exact @hP₂ ⟨OneJetObj.mk x, OneJetObj.mk y, OneJetObj.ofCLE (P₂.materialIso x y)⟩
        (by change OneJetObj.toCLE (OneJetObj.ofCLE (P₂.materialIso x y)) = P₂.materialIso x y
            simp)
    · rw [FrameField.symSubgroupoid_bot, FrameField.mem_materialSubgroupoid_arrows,
        OneJetObj.toCLE_ofCLE]

end DiscreteConnectionUniqueness

end

end Papers.arxiv_2112_13887

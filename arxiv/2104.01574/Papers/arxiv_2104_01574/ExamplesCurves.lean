module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Nishimura, "Hyperplane families
   creating envelopes", arXiv:2104.01574, https://arxiv.org/abs/2104.01574, DOI:
   https://doi.org/10.1088/1361-6544/ac61a0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2104_01574.PlanarRotations
public import Papers.arxiv_2104_01574.Theorem2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Unit-speed plane and space curves (Example 4.2 (1)–(2))

This module formalizes Example 4.2 (1)–(2) from Section 4 of Takashi Nishimura's paper
*Hyperplane families creating envelopes* (`arXiv:2104.01574`, Nonlinearity 2022) in Lean with
standard Lean axioms.

## Main declarations

* Planar curves (`Example 4.2 (1)`): `planeTangent`, `planeNormal`, `planeCurvature`, 2D
  Serret–Frenet formulas (`planeSerretFrenet_tangent`, `planeSerretFrenet_normal`), Legendre
  transform creativity and envelopes (`example4_2_1_isEnvelope_self`,
  `example4_2_1_isCreative_and_createsEnvelope`, `example4_2_1_supportFn_deriv_angleLift`),
  regularity and uniqueness (`example4_2_1_isRegularPoint_iff`,
  `example4_2_1_createsUniqueEnvelope_iff`), inflection-point discriminant
  (`example4_2_1_discriminant_at_inflection`), and explicit non-uniqueness via
  `Real.smoothTransition` bumps (`example4_2_1_envelope_of_vanishing_outside`,
  `example4_2_1_explicit_bump_envelopes_of_not_dense`).
* Space curves (`Example 4.2 (2)`): `spaceTangent`, `spaceCurvature`, `spaceNormal`,
  `spaceBinormal`, `spaceTorsion`, orientation (`det_spaceFrame_eq_one`), 3D Serret–Frenet
  formulas (`spaceSerretFrenet_tangent`, `spaceSerretFrenet_normal`,
  `spaceSerretFrenet_binormal`), osculating-plane creativity and uncountable tangent-developable
  family (`example4_2_2_isCreative_and_createsEnvelope`, `example4_2_2_isEnvelope_add_smul`,
  `example4_2_2_uncountable_envelopes`), repaired classification under dense nonzero torsion
  (`example4_2_2_isEnvelope_iff_of_dense_torsion`), and coupled PDE systems `(b, n)` and `(b, t)`
  (`example4_2_2_pde_binormal_normal_iff`, `example4_2_2_pde_binormal_tangent_iff`,
  `example4_2_2_pde_binormal_tangent_uncountable`).
* Intended-domain non-vacuity witnesses: unit circle (`example4_2_1_unitCircle_witness`), line
  (`example4_2_1_line_witness`), and circular helix (`example4_2_2_helix_witness`).

## Source correspondence

* Unit-speed plane and space curves, Example 4.2 (1)–(2) (`\label{example0}`): Section 4.

## Formalization notes

* In Example 4.2 (1), extending the perturbed envelope outside a flat interval `(a, b)` where
  `κ = 0` requires the tangential perturbation `β = α - ⟪r, t⟫` (rather than `α` itself) to
  vanish outside `(a, b)` (`example4_2_1_envelope_of_vanishing_outside`).
* In Example 4.2 (2), the complete classification of osculating-plane envelopes and the uniqueness
  and solution characterizations of the `(b, n)` and `(b, t)` PDE systems hold under the additional
  assumption `Dense {s : ℝ | spaceTorsion r hr_unit hr_curv s ≠ 0}`.
-/

public section

open Bundle Filter Manifold Metric Set
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2104_01574

/-! ### Private coordinate and derivative helpers -/

section Helpers

private lemma contDiff_coord0 (k : ℕ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (k + 1)) ↦ p 0) :=
  (EuclideanSpace.proj (0 : Fin (k + 1)) : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ).contDiff

private lemma contMDiff_coord0 (k : ℕ) :
    ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, ℝ) ∞ (fun p : EuclideanSpace ℝ (Fin (k + 1)) ↦ p 0) :=
  (contDiff_coord0 k).contMDiff

private lemma contMDiff_inner_amb (k m : ℕ) {f g : EuclideanSpace ℝ (Fin k) → AmbientSpace m}
    (hf : ContMDiff (𝓡 k) 𝓘(ℝ, AmbientSpace m) ∞ f)
    (hg : ContMDiff (𝓡 k) 𝓘(ℝ, AmbientSpace m) ∞ g) :
    ContMDiff (𝓡 k) 𝓘(ℝ, ℝ) ∞ (fun p ↦ ⟪f p, g p⟫_ℝ) :=
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := AmbientSpace m)).contDiff.contMDiff.comp
    (hf.prodMk_space hg)

private lemma diffAt_cd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ ∞ f) (s : ℝ) : DifferentiableAt ℝ f s :=
  (hf.differentiable (by simp)) s

private lemma hasFDerivAt_comp_coord0 {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {s₀ : ℝ} {d : F} (hg : HasDerivAt g d s₀)
    (p : EuclideanSpace ℝ (Fin (k + 1))) (hp : p 0 = s₀) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin (k + 1)) ↦ g (q 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ d).comp
        (EuclideanSpace.proj (0 : Fin (k + 1)))) p :=
  (hp.symm ▸ hg.hasFDerivAt).comp p
    (EuclideanSpace.proj (0 : Fin (k + 1)) : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ).hasFDerivAt

private lemma fderiv_comp_coord0_apply {k : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {s₀ : ℝ} {d : F} (hg : HasDerivAt g d s₀)
    (p : EuclideanSpace ℝ (Fin (k + 1))) (hp : p 0 = s₀) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin (k + 1)) ↦ g (q 0)) p v = (v 0) • d := by
  rw [(hasFDerivAt_comp_coord0 hg p hp).fderiv]; rfl

private lemma mvfderiv_comp_coord0 {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {s₀ : ℝ} {d : F} (hg : HasDerivAt g d s₀)
    (p : EuclideanSpace ℝ (Fin (k + 1))) (hp : p 0 = s₀)
    (v : TangentSpace (𝓡 (k + 1)) p) :
    mvfderiv (𝓡 (k + 1)) (fun q : EuclideanSpace ℝ (Fin (k + 1)) ↦ g (q 0)) p v =
      ((NormedSpace.fromTangentSpace p v : EuclideanSpace ℝ (Fin (k + 1))) 0) • d := by
  rw [TauCeti.mvfderiv_eq_fderiv_apply, (hasFDerivAt_comp_coord0 hg p hp).fderiv]; rfl

private lemma mvfderiv_comp_coord0_sphere {d k : ℕ} {ν₀ : ℝ → UnitSphere k}
    (hν₀ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 k) ∞ ν₀) (p : EuclideanSpace ℝ (Fin (d + 1)))
    (v : TangentSpace (𝓡 (d + 1)) p) :
    mvfderiv (𝓡 (d + 1)) (fun q ↦ (ν₀ (q 0) : AmbientSpace k)) p v =
      ((NormedSpace.fromTangentSpace p v : EuclideanSpace ℝ (Fin (d + 1))) 0) •
        deriv (fun u ↦ (ν₀ u : AmbientSpace k)) (p 0) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace k) = k + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact k
  have hcoe : ContDiff ℝ ∞ (fun u ↦ (ν₀ u : AmbientSpace k)) :=
    contMDiff_iff_contDiff.mp (contMDiff_coe_sphere.comp hν₀)
  exact mvfderiv_comp_coord0 (diffAt_cd hcoe (p 0)).hasDerivAt p rfl v

private lemma inner_deriv_eq_zero_of_const {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f g : ℝ → F} {c s : ℝ} (hconst : ∀ u, ⟪f u, g u⟫_ℝ = c)
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    ⟪f s, deriv g s⟫_ℝ + ⟪deriv f s, g s⟫_ℝ = 0 := by
  have hd := (hf.hasDerivAt.inner ℝ hg.hasDerivAt).deriv
  have hfun : (fun u ↦ ⟪f u, g u⟫_ℝ) = fun _ ↦ c := funext hconst
  rw [hfun, deriv_const] at hd; exact hd.symm

private lemma inner_deriv_self_eq_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f : ℝ → F} {s : ℝ} (hunit : ∀ u, ‖f u‖ = 1)
    (hf : DifferentiableAt ℝ f s) : ⟪deriv f s, f s⟫_ℝ = 0 := by
  have h := inner_deriv_eq_zero_of_const
    (fun u ↦ by rw [real_inner_self_eq_norm_sq, hunit u, one_pow]) hf hf
  linarith [real_inner_comm (deriv f s) (f s)]

private lemma dense_coord0 {k : ℕ} {P : ℝ → Prop} (hP : Dense {s : ℝ | P s}) :
    Dense {p : EuclideanSpace ℝ (Fin (k + 1)) | P (p 0)} := by
  rw [Metric.dense_iff]
  intro p ε hε
  obtain ⟨s, hdist, hs⟩ := Metric.dense_iff.mp hP (p 0) ε hε
  let q : EuclideanSpace ℝ (Fin (k + 1)) :=
    WithLp.toLp 2 (Function.update (p : Fin (k + 1) → ℝ) 0 s)
  refine ⟨q, ?_, by simpa [q] using hs⟩
  rw [Metric.mem_ball, Real.dist_eq] at hdist
  rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  have htail : ∑ i : Fin k, ‖(q - p) i.succ‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [q]
  rw [htail, add_zero]
  simpa [q, Real.norm_eq_abs, sq_abs] using (sq_lt_sq₀ (abs_nonneg _) hε.le).mpr hdist

end Helpers

/-! ### Example 4.2 (1): Unit-speed plane curves and Legendre transformation -/

section Example4_2_1

/-- Unit tangent vector `t(s) = r'(s)` of a plane curve `r : ℝ → ℝ²`. -/
@[expose]
def planeTangent (r : ℝ → AmbientSpace 1) (s : ℝ) : AmbientSpace 1 := deriv r s

/-- Unit normal vector `n(s) = rotQuarter (t(s)) ∈ S¹` of a unit-speed plane curve `r`. -/
@[expose]
def planeNormal (r : ℝ → AmbientSpace 1) (hr_unit : ∀ s, ‖deriv r s‖ = 1) (s : ℝ) :
    UnitSphere 1 :=
  ⟨rotQuarter (planeTangent r s), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, planeTangent, hr_unit s]⟩

/-- Ambient coercion of `planeNormal`. -/
theorem coe_planeNormal (r : ℝ → AmbientSpace 1) (hr_unit : ∀ s, ‖deriv r s‖ = 1) (s : ℝ) :
    (planeNormal r hr_unit s : AmbientSpace 1) = rotQuarter (planeTangent r s) := rfl

/-- Signed curvature `κ(s) = ⟪t'(s), rotQuarter (t(s))⟫` of a plane curve `r`. -/
@[expose]
def planeCurvature (r : ℝ → AmbientSpace 1) (s : ℝ) : ℝ :=
  ⟪deriv (planeTangent r) s, rotQuarter (planeTangent r s)⟫_ℝ

/-- `planeCurvature r s` equals `⟪deriv (planeTangent r) s, planeNormal r hr_unit s⟫`. -/
theorem planeCurvature_eq_inner_planeNormal (r : ℝ → AmbientSpace 1)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (s : ℝ) :
    planeCurvature r s =
      ⟪deriv (planeTangent r) s, (planeNormal r hr_unit s : AmbientSpace 1)⟫_ℝ := rfl

/-- Smoothness of `planeTangent r` for a smooth curve `r`. -/
theorem contDiff_planeTangent {r : ℝ → AmbientSpace 1} (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (planeTangent r) := (contDiff_infty_iff_deriv.mp hr).2

/-- Smoothness of `planeNormal r hr_unit` as a map into `UnitSphere 1`. -/
theorem contMDiff_planeNormal {r : ℝ → AmbientSpace 1} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (planeNormal r hr_unit) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  exact (rotQuarter.toContinuousLinearEquiv.contDiff.comp
    (contDiff_planeTangent hr)).contMDiff.codRestrict_sphere _

/-- Smoothness of `planeCurvature r` for a smooth curve `r`. -/
theorem contDiff_planeCurvature {r : ℝ → AmbientSpace 1} (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (planeCurvature r) :=
  (contDiff_infty_iff_deriv.mp (contDiff_planeTangent hr)).2.inner ℝ
    (rotQuarter.toContinuousLinearEquiv.contDiff.comp (contDiff_planeTangent hr))

/-- `planeTangent r s` has unit norm for a unit-speed plane curve. -/
@[simp]
theorem norm_planeTangent {r : ℝ → AmbientSpace 1} (hr_unit : ∀ s, ‖deriv r s‖ = 1) (s : ℝ) :
    ‖planeTangent r s‖ = 1 := hr_unit s

/-- `planeTangent r s` has unit squared norm. -/
theorem planeTangent_inner_self {r : ℝ → AmbientSpace 1} (hr_unit : ∀ s, ‖deriv r s‖ = 1)
    (s : ℝ) : ⟪planeTangent r s, planeTangent r s⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_planeTangent hr_unit s, one_pow]

/-- `planeTangent r s` and `planeNormal r hr_unit s` are orthogonal. -/
@[simp]
theorem inner_planeTangent_planeNormal {r : ℝ → AmbientSpace 1} (hr_unit : ∀ s, ‖deriv r s‖ = 1)
    (s : ℝ) : ⟪planeTangent r s, (planeNormal r hr_unit s : AmbientSpace 1)⟫_ℝ = 0 := by
  rw [coe_planeNormal, inner_self_rotQuarter]

/-- `planeNormal r hr_unit s` and `planeTangent r s` are orthogonal. -/
@[simp]
theorem inner_planeNormal_planeTangent {r : ℝ → AmbientSpace 1} (hr_unit : ∀ s, ‖deriv r s‖ = 1)
    (s : ℝ) : ⟪(planeNormal r hr_unit s : AmbientSpace 1), planeTangent r s⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_planeTangent_planeNormal]

/-- Orthonormal frame expansion in `AmbientSpace 1` along `{planeTangent r s, planeNormal r s}`. -/
theorem ambientSpace_one_eq_planeFrame {r : ℝ → AmbientSpace 1} (hr_unit : ∀ s, ‖deriv r s‖ = 1)
    (s : ℝ) (w : AmbientSpace 1) :
    w = ⟪w, planeTangent r s⟫_ℝ • planeTangent r s +
      ⟪w, (planeNormal r hr_unit s : AmbientSpace 1)⟫_ℝ •
        (planeNormal r hr_unit s : AmbientSpace 1) := by
  have h1 : planeTangent r s 0 ^ 2 + planeTangent r s 1 ^ 2 = 1 := by
    have hs := planeTangent_inner_self hr_unit s
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hs
    rw [Fin.sum_univ_two] at hs; linarith
  ext i; fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_two, coe_planeNormal]
  · linear_combination w 0 * h1.symm
  · linear_combination w 1 * h1.symm

/-- **2D Serret–Frenet formula for `t'`**: `t'(s) = κ(s) n(s)`. -/
theorem planeSerretFrenet_tangent {r : ℝ → AmbientSpace 1} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (s : ℝ) :
    deriv (planeTangent r) s = planeCurvature r s • (planeNormal r hr_unit s : AmbientSpace 1) := by
  have ht_orth : ⟪deriv (planeTangent r) s, planeTangent r s⟫_ℝ = 0 :=
    inner_deriv_self_eq_zero hr_unit (diffAt_cd (contDiff_planeTangent hr) s)
  have hframe := ambientSpace_one_eq_planeFrame hr_unit s (deriv (planeTangent r) s)
  rwa [ht_orth, zero_smul, zero_add, ← planeCurvature_eq_inner_planeNormal] at hframe

/-- **2D Serret–Frenet formula for `n'`**: `n'(s) = -κ(s) t(s)`. -/
theorem planeSerretFrenet_normal {r : ℝ → AmbientSpace 1} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (s : ℝ) :
    deriv (fun u ↦ (planeNormal r hr_unit u : AmbientSpace 1)) s =
      -(planeCurvature r s) • planeTangent r s := by
  let R := rotQuarter.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp := R.hasFDerivAt.comp_hasDerivAt s (diffAt_cd (contDiff_planeTangent hr) s).hasDerivAt
  rw [show (fun u ↦ (planeNormal r hr_unit u : AmbientSpace 1)) = ⇑R ∘ planeTangent r from rfl,
    hcomp.deriv]
  change rotQuarter (deriv (planeTangent r) s) = _
  rw [planeSerretFrenet_tangent hr hr_unit s, map_smul, coe_planeNormal, rotQuarter_rotQuarter,
    smul_neg, neg_smul]

/-- **Example 4.2 (1), curve as envelope**: `r` itself is an envelope of its affine tangent line
family `H_{(r, n)}`. -/
theorem example4_2_1_isEnvelope_self {r : ℝ → AmbientSpace 1} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) :
    IsEnvelope (fun x : EuclideanSpace ℝ (Fin 1) ↦ r (x 0))
      (fun x ↦ planeNormal r hr_unit (x 0)) (fun x ↦ r (x 0)) := by
  refine ⟨fun x ↦ self_mem_hyperplane (r (x 0)) (planeNormal r hr_unit (x 0)),
    hr.contMDiff.comp (contMDiff_coord0 0),
    (contMDiff_planeNormal hr hr_unit).comp (contMDiff_coord0 0), fun x v ↦ ?_⟩
  rw [mvfderiv_comp_coord0 (diffAt_cd hr (x 0)).hasDerivAt x rfl v,
    real_inner_smul_left, ← planeTangent, inner_planeTangent_planeNormal, mul_zero]

/-- **Example 4.2 (1), creativity and existence**: the affine tangent line family `H_{(r, n)}`
is creative and creates an envelope. -/
theorem example4_2_1_isCreative_and_createsEnvelope {r : ℝ → AmbientSpace 1}
    (hr : ContDiff ℝ ∞ r) (hr_unit : ∀ s, ‖deriv r s‖ = 1) :
    IsCreative (fun x : EuclideanSpace ℝ (Fin 1) ↦ r (x 0))
        (fun x ↦ planeNormal r hr_unit (x 0)) ∧
      CreatesEnvelope (fun x : EuclideanSpace ℝ (Fin 1) ↦ r (x 0))
        (fun x ↦ planeNormal r hr_unit (x 0)) :=
  have henv := createsEnvelope_def.mpr ⟨_, example4_2_1_isEnvelope_self hr hr_unit⟩
  ⟨theorem1_part1.mp henv, henv⟩

/-- Support-function derivative identity: `γ̃'(s) = -(r(s) · t(s)) κ(s)` in 1D and
`dγ̃ = -(r · t) dΘ` along a smooth angle lift `Θ` of `n`. -/
theorem example4_2_1_supportFn_deriv_angleLift {r : ℝ → AmbientSpace 1} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) :
    (∀ s : ℝ,
      deriv (fun u ↦ ⟪r u, (planeNormal r hr_unit u : AmbientSpace 1)⟫_ℝ) s =
        -(⟪r s, planeTangent r s⟫_ℝ) * planeCurvature r s) ∧
      ∃ Θ : EuclideanSpace ℝ (Fin 1) → ℝ,
        ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ ∧
        (∀ x : EuclideanSpace ℝ (Fin 1),
          (planeNormal r hr_unit (x 0) : AmbientSpace 1) = unitVecAngle (Θ x)) ∧
        (∀ x (v : EuclideanSpace ℝ (Fin 1)), fderiv ℝ Θ x v = planeCurvature r (x 0) * v 0) ∧
        ∀ x (v : TangentSpace (𝓡 1) x),
          mvfderiv (𝓡 1)
            (supportFn (fun y : EuclideanSpace ℝ (Fin 1) ↦ r (y 0))
              (fun y ↦ planeNormal r hr_unit (y 0))) x v =
            -(⟪r (x 0), planeTangent r (x 0)⟫_ℝ) * mvfderiv (𝓡 1) Θ x v := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  let φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 := fun x ↦ r (x 0)
  let ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 := fun x ↦ planeNormal r hr_unit (x 0)
  have hn_coe : ContDiff ℝ ∞ (fun u ↦ (planeNormal r hr_unit u : AmbientSpace 1)) :=
    contMDiff_iff_contDiff.mp (contMDiff_coe_sphere.comp (contMDiff_planeNormal hr hr_unit))
  have h1d (s : ℝ) : deriv (fun u ↦ ⟪r u, (planeNormal r hr_unit u : AmbientSpace 1)⟫_ℝ) s =
      -(⟪r s, planeTangent r s⟫_ℝ) * planeCurvature r s := by
    rw [((diffAt_cd hr s).hasDerivAt.inner ℝ (diffAt_cd hn_coe s).hasDerivAt).deriv,
      planeSerretFrenet_normal hr hr_unit s, ← planeTangent, inner_planeTangent_planeNormal,
      add_zero, real_inner_smul_right]; ring
  obtain ⟨Θ, hΘ_sm, hΘ_eq⟩ := exists_global_smooth_angle_lift_euclidean
    ((contMDiff_planeNormal hr hr_unit).comp (contMDiff_coord0 0))
  dsimp only [Function.comp_def] at hΘ_eq
  have hΘ_deriv (x : EuclideanSpace ℝ (Fin 1)) (v : TangentSpace (𝓡 1) x) :
      mvfderiv (𝓡 1) Θ x v =
        planeCurvature r (x 0) *
          (NormedSpace.fromTangentSpace x v : EuclideanSpace ℝ (Fin 1)) 0 := by
    have hν_d := mvfderiv_unitVecAngle_comp isOpen_univ hΘ_sm.contMDiffOn
      (fun y _ ↦ hΘ_eq y) (Set.mem_univ x) v
    rw [mvfderiv_comp_coord0_sphere (contMDiff_planeNormal hr hr_unit) x v,
      planeSerretFrenet_normal hr hr_unit (x 0)] at hν_d
    have htau : tauVecAngle (Θ x) = planeTangent r (x 0) := by
      rw [tauVecAngle_eq_neg_rotQuarter, ← hΘ_eq x, coe_planeNormal, rotQuarter_rotQuarter, neg_neg]
    have hdot := congrArg (fun w : AmbientSpace 1 ↦ ⟪w, planeTangent r (x 0)⟫_ℝ) hν_d
    simp only [htau, real_inner_smul_left, inner_neg_left] at hdot
    rw [planeTangent_inner_self hr_unit] at hdot
    linarith
  refine ⟨h1d, Θ, hΘ_sm, hΘ_eq, fun x v ↦ ?_, fun x v ↦ ?_⟩
  · let v' : TangentSpace (𝓡 1) x := v
    change fderiv ℝ Θ x v' = planeCurvature r (x 0) * v 0
    rw [← TauCeti.mvfderiv_eq_fderiv_apply]
    exact hΘ_deriv x v'
  · have hsupp : supportFn φ ν = fun y ↦ ⟪r (y 0), (planeNormal r hr_unit (y 0) :
        AmbientSpace 1)⟫_ℝ := funext fun y ↦ supportFn_apply φ ν y
    have hd := (diffAt_cd hr (x 0)).hasDerivAt.inner ℝ (diffAt_cd hn_coe (x 0)).hasDerivAt
    rw [hsupp, mvfderiv_comp_coord0 hd x rfl v, hΘ_deriv x v, smul_eq_mul, ← hd.deriv, h1d (x 0)]
    ring

/-- Regularity characterization for `ν x = planeNormal r (x 0)`: `x` is a regular point of `ν`
if and only if `planeCurvature r (x 0) ≠ 0`. -/
theorem example4_2_1_isRegularPoint_iff {r : ℝ → AmbientSpace 1} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.IsRegularPoint (𝓡 1) (𝓡 1) (fun y : EuclideanSpace ℝ (Fin 1) ↦
        planeNormal r hr_unit (y 0)) x ↔ planeCurvature r (x 0) ≠ 0 := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  let ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 := fun y ↦ planeNormal r hr_unit (y 0)
  have hν_sm : ContMDiff (𝓡 1) (𝓡 1) ∞ ν :=
    (contMDiff_planeNormal hr hr_unit).comp (contMDiff_coord0 0)
  have hcomp (v : TangentSpace (𝓡 1) x) :
      (sphereTangentCLE (ν x) (mfderiv (𝓡 1) (𝓡 1) ν x v) : AmbientSpace 1) =
        ((NormedSpace.fromTangentSpace x v : EuclideanSpace ℝ (Fin 1)) 0 *
          -(planeCurvature r (x 0))) • planeTangent r (x 0) := by
    rw [coe_sphereTangentCLE_apply, ← mvfderiv_comp_apply x
        ((contMDiff_coe_sphere (n := 1) (m := ∞) (ν x)).mdifferentiableAt (by simp))
        ((hν_sm x).mdifferentiableAt (by simp)) v]
    change mvfderiv (𝓡 1) (fun q ↦ (planeNormal r hr_unit (q 0) : AmbientSpace 1)) x v = _
    rw [mvfderiv_comp_coord0_sphere (contMDiff_planeNormal hr hr_unit) x v,
      planeSerretFrenet_normal hr hr_unit (x 0), smul_smul]
  rw [TauCeti.isRegularPoint_iff]
  constructor
  · intro hsurj hκ
    obtain ⟨v, hv⟩ := hsurj (unitTangent1 : TangentSpace (𝓡 1) (ν x))
    have h0 : sphereTangentCLE (ν x) (mfderiv (𝓡 1) (𝓡 1) ν x v) = 0 := Subtype.ext <| by
      change (sphereTangentCLE (ν x) (mfderiv (𝓡 1) (𝓡 1) ν x v) : AmbientSpace 1) = 0
      rw [hcomp v, hκ, neg_zero, mul_zero, zero_smul]
    have hmf0 : (unitTangent1 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      rw [← hv]; exact (sphereTangentCLE (ν x)).injective (h0.trans (map_zero _).symm)
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hmf0
    have hut : (unitTangent1 : EuclideanSpace ℝ (Fin 1)) 0 = 1 := rfl
    rw [hut] at h1; simp at h1
  · intro hκ w
    let u₁ : TangentSpace (𝓡 1) x := unitTangent1
    let w₀ : TangentSpace (𝓡 1) (ν x) := mfderiv (𝓡 1) (𝓡 1) ν x u₁
    have hu₁ : (NormedSpace.fromTangentSpace x u₁ : EuclideanSpace ℝ (Fin 1)) 0 = 1 := rfl
    have hnz : (sphereTangentCLE (ν x) w₀ : AmbientSpace 1) ≠ 0 := by
      rw [hcomp u₁, hu₁, one_mul]
      refine smul_ne_zero (neg_ne_zero.mpr hκ) fun h0 ↦ ?_
      have hn := norm_planeTangent hr_unit (x 0); rw [h0, norm_zero] at hn; norm_num at hn
    have hne : w₀ ≠ 0 := fun h0 ↦ hnz (by rw [h0, map_zero, ZeroMemClass.coe_zero])
    let wE : EuclideanSpace ℝ (Fin 1) := w
    let w₀E : EuclideanSpace ℝ (Fin 1) := w₀
    have hw₀_eq : w₀E = w₀E 0 • unitTangent1 := eq_smul_unitTangent1 w₀E
    have hc_ne : w₀E 0 ≠ 0 := fun hc ↦ hne (by change w₀E = 0; rw [hw₀_eq, hc, zero_smul])
    refine ⟨(wE 0 / w₀E 0) • u₁, ?_⟩
    rw [map_smul]; change (wE 0 / w₀E 0) • w₀E = wE
    nth_rw 2 [hw₀_eq]
    rw [smul_smul, div_mul_cancel₀ _ hc_ne, ← eq_smul_unitTangent1 wE]

/-- **Example 4.2 (1), uniqueness criterion and inverse Legendre transform**: `H_{(r, n)}` creates
a unique envelope if and only if `{s : ℝ | planeCurvature r s ≠ 0}` is dense in `ℝ`; when it is
dense, every envelope equals `fun x ↦ r (x 0)`. -/
theorem example4_2_1_createsUniqueEnvelope_iff {r : ℝ → AmbientSpace 1} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) :
    let φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 := fun x ↦ r (x 0)
    let ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 := fun x ↦ planeNormal r hr_unit (x 0)
    (CreatesUniqueEnvelope φ ν ↔ Dense {s : ℝ | planeCurvature r s ≠ 0}) ∧
      (Dense {s : ℝ | planeCurvature r s ≠ 0} →
        ∀ f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1,
          IsEnvelope φ ν f → f = fun x ↦ r (x 0)) := by
  intro φ ν
  have hdense_iff :
      Dense {x : EuclideanSpace ℝ (Fin 1) | TauCeti.IsRegularPoint (𝓡 1) (𝓡 1) ν x} ↔
        Dense {s : ℝ | planeCurvature r s ≠ 0} := by
    rw [show {x : EuclideanSpace ℝ (Fin 1) | TauCeti.IsRegularPoint (𝓡 1) (𝓡 1) ν x} =
      {x : EuclideanSpace ℝ (Fin 1) | planeCurvature r (x 0) ≠ 0} from
      Set.ext fun x ↦ example4_2_1_isRegularPoint_iff hr hr_unit x]
    refine ⟨fun hd ↦ ?_, dense_coord0⟩
    rw [Metric.dense_iff]
    intro s ε hε
    let xs : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ s
    obtain ⟨x, hx_ball, hx_P⟩ := Metric.dense_iff.mp hd xs ε hε
    refine ⟨x 0, ?_, hx_P⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have hnorm : |x 0 - s| ≤ ‖x - xs‖ := by
      simpa [xs, Real.norm_eq_abs] using PiLp.norm_apply_le (x - xs) 0
    exact hnorm.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx_ball)
  have huniq : CreatesUniqueEnvelope φ ν ↔ Dense {s : ℝ | planeCurvature r s ≠ 0} := by
    rw [theorem2, hdense_iff]
    exact and_iff_right (example4_2_1_isCreative_and_createsEnvelope hr hr_unit).1
  refine ⟨huniq, fun hd f hf ↦ ?_⟩
  obtain ⟨_, _, hg_uniq⟩ := createsUniqueEnvelope_def.mp (huniq.mpr hd)
  exact (hg_uniq f hf).trans (hg_uniq _ (example4_2_1_isEnvelope_self hr hr_unit)).symm

/-- **Example 4.2 (1), classical discriminant at an inflection point**: at any `s₀` where
`planeCurvature r s₀ = 0`, every point on `hyperplane (r s₀) (n s₀)` solves both the defining
equation and its `s`-derivative equation (in particular `r s₀ + t s₀ ≠ r s₀` lies in the
discriminant at `s₀`). -/
theorem example4_2_1_discriminant_at_inflection {r : ℝ → AmbientSpace 1} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) {s₀ : ℝ} (hκ : planeCurvature r s₀ = 0) :
    (∀ X : AmbientSpace 1, X ∈ hyperplane (r s₀) (planeNormal r hr_unit s₀) →
      ⟪X - r s₀, (planeNormal r hr_unit s₀ : AmbientSpace 1)⟫_ℝ = 0 ∧
        deriv (fun s ↦ ⟪X - r s, (planeNormal r hr_unit s : AmbientSpace 1)⟫_ℝ) s₀ = 0) ∧
      (r s₀ + planeTangent r s₀ ∈ hyperplane (r s₀) (planeNormal r hr_unit s₀) ∧
        r s₀ + planeTangent r s₀ ≠ r s₀) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  have hn_coe : ContDiff ℝ ∞ (fun u ↦ (planeNormal r hr_unit u : AmbientSpace 1)) :=
    contMDiff_iff_contDiff.mp (contMDiff_coe_sphere.comp (contMDiff_planeNormal hr hr_unit))
  refine ⟨fun X hX ↦ ⟨mem_hyperplane_iff.mp hX, ?_⟩, ?_⟩
  · have hsub : HasDerivAt (fun s ↦ X - r s) (-deriv r s₀) s₀ := by
      simpa [Pi.sub_def] using (hasDerivAt_const s₀ X).sub (diffAt_cd hr s₀).hasDerivAt
    rw [(hsub.inner ℝ (diffAt_cd hn_coe s₀).hasDerivAt).deriv,
      show deriv r s₀ = planeTangent r s₀ from rfl,
      planeSerretFrenet_normal hr hr_unit s₀, hκ, neg_zero, zero_smul, inner_zero_right,
      inner_neg_left, inner_planeTangent_planeNormal, neg_zero, add_zero]
  · refine ⟨by rw [mem_hyperplane_iff, add_sub_cancel_left, inner_planeTangent_planeNormal],
      fun h0 ↦ ?_⟩
    have ht0 : planeTangent r s₀ = 0 := add_left_cancel (h0.trans (add_zero (r s₀)).symm)
    have hn := norm_planeTangent hr_unit s₀
    rw [ht0, norm_zero] at hn; norm_num at hn

/-- When `{s : ℝ | planeCurvature r s ≠ 0}` is not dense in `ℝ`, there exists a nonempty open
interval `(a, b)` on which `planeCurvature r` vanishes identically. -/
theorem example4_2_1_not_dense_exists_interval {r : ℝ → AmbientSpace 1}
    (hnot : ¬ Dense {s : ℝ | planeCurvature r s ≠ 0}) :
    ∃ a b : ℝ, a < b ∧ ∀ s ∈ Set.Ioo a b, planeCurvature r s = 0 := by
  have hU_ne : ((closure {s : ℝ | planeCurvature r s ≠ 0})ᶜ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    exact hnot (dense_iff_closure_eq.mpr h)
  obtain ⟨s₀, hs₀⟩ := hU_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl s₀ hs₀
  refine ⟨s₀ - δ, s₀ + δ, by linarith, fun s hs ↦ ?_⟩
  by_contra hne; exact hball (by rwa [Real.ball_eq_Ioo]) (subset_closure hne)

/-- **Example 4.2 (1), perturbed envelopes on a flat interval**: if `planeCurvature r` vanishes on
`Ioo a b`, then for any smooth `β : ℝ → ℝ` vanishing outside `Ioo a b` (equivalently any smooth
`α : ℝ → ℝ` agreeing with `⟪r, planeTangent r⟫` outside `Ioo a b`), `r + β • t` (i.e.
`r + (α - ⟪r, t⟫) • t`) is an envelope of `H_{(r, n)}`. -/
theorem example4_2_1_envelope_of_vanishing_outside {r : ℝ → AmbientSpace 1}
    (hr : ContDiff ℝ ∞ r) (hr_unit : ∀ s, ‖deriv r s‖ = 1) {a b : ℝ}
    (hκ : ∀ s ∈ Set.Ioo a b, planeCurvature r s = 0) :
    let φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 := fun x ↦ r (x 0)
    let ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 := fun x ↦ planeNormal r hr_unit (x 0)
    (∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → (∀ s, s ∉ Set.Ioo a b → β s = 0) →
      IsEnvelope φ ν (fun x ↦ r (x 0) + β (x 0) • planeTangent r (x 0))) ∧
      (∀ α : ℝ → ℝ, ContDiff ℝ ∞ α →
        (∀ s, s ∉ Set.Ioo a b → α s = ⟪r s, planeTangent r s⟫_ℝ) →
        IsEnvelope φ ν
          (fun x ↦ r (x 0) + (α (x 0) - ⟪r (x 0), planeTangent r (x 0)⟫_ℝ) •
            planeTangent r (x 0))) := by
  intro φ ν
  have hβ_env : ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → (∀ s, s ∉ Set.Ioo a b → β s = 0) →
      IsEnvelope φ ν (fun x ↦ r (x 0) + β (x 0) • planeTangent r (x 0)) := by
    intro β hβ hβ_out
    have ht := contDiff_planeTangent hr
    refine ⟨fun x ↦ by
        rw [mem_hyperplane_iff, add_sub_cancel_left, real_inner_smul_left,
          inner_planeTangent_planeNormal, mul_zero],
      (hr.add (hβ.smul ht)).contMDiff.comp (contMDiff_coord0 0),
      (contMDiff_planeNormal hr hr_unit).comp (contMDiff_coord0 0), fun x v ↦ ?_⟩
    let s := x 0
    have hmul : HasDerivAt (fun u ↦ β u • planeTangent r u)
        (β s • deriv (planeTangent r) s + deriv β s • planeTangent r s) s :=
      (diffAt_cd hβ s).hasDerivAt.smul (diffAt_cd ht s).hasDerivAt
    have hd_f : HasDerivAt (fun u ↦ r u + β u • planeTangent r u)
        (planeTangent r s + (β s • deriv (planeTangent r) s + deriv β s • planeTangent r s)) s :=
      (diffAt_cd hr s).hasDerivAt.add hmul
    dsimp only [ν]
    rw [mvfderiv_comp_coord0 hd_f x rfl v, real_inner_smul_left, inner_add_left,
      inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_planeTangent_planeNormal, planeSerretFrenet_tangent hr hr_unit s,
      real_inner_smul_left, show ⟪(planeNormal r hr_unit s : AmbientSpace 1),
        (planeNormal r hr_unit (x 0) : AmbientSpace 1)⟫_ℝ = 1 from unitSphere_inner_self _]
    have hzero : β s * planeCurvature r s = 0 := by
      by_cases hs : s ∈ Set.Ioo a b
      · rw [hκ s hs, mul_zero]
      · rw [hβ_out s hs, zero_mul]
    simp [hzero]
  exact ⟨hβ_env, fun α hα hα_out ↦ hβ_env (fun s ↦ α s - ⟪r s, planeTangent r s⟫_ℝ)
    (hα.sub (hr.inner ℝ (contDiff_planeTangent hr))) (fun s hs ↦ sub_eq_zero.mpr (hα_out s hs))⟩

/-- **Example 4.2 (1), explicit uncountable envelope family via `Real.smoothTransition`**:
when `{s : ℝ | planeCurvature r s ≠ 0}` is not dense, there exist `a < b` such that
`ψ(s) = smoothTransition (s - a) * smoothTransition (b - s)` generates an injective `ℝ`-family
of distinct envelopes `r + (c * ψ) • t`, witnessing `Uncountable {f | IsEnvelope φ ν f}` and
`¬ CreatesUniqueEnvelope φ ν`. -/
theorem example4_2_1_explicit_bump_envelopes_of_not_dense {r : ℝ → AmbientSpace 1}
    (hr : ContDiff ℝ ∞ r) (hr_unit : ∀ s, ‖deriv r s‖ = 1)
    (hnot : ¬ Dense {s : ℝ | planeCurvature r s ≠ 0}) :
    let φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 := fun x ↦ r (x 0)
    let ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 := fun x ↦ planeNormal r hr_unit (x 0)
    ∃ a b : ℝ, a < b ∧
      let ψ : ℝ → ℝ := fun s ↦ Real.smoothTransition (s - a) * Real.smoothTransition (b - s)
      (∀ c : ℝ, IsEnvelope φ ν (fun x ↦ r (x 0) + (c * ψ (x 0)) • planeTangent r (x 0))) ∧
        Function.Injective (fun c : ℝ ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦
          r (x 0) + (c * ψ (x 0)) • planeTangent r (x 0)) ∧
        Uncountable {f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 | IsEnvelope φ ν f} ∧
        ¬ CreatesUniqueEnvelope φ ν := by
  intro φ ν
  obtain ⟨a, b, hab, hκ⟩ := example4_2_1_not_dense_exists_interval hnot
  let ψ : ℝ → ℝ := fun s ↦ Real.smoothTransition (s - a) * Real.smoothTransition (b - s)
  have hψ_sm : ContDiff ℝ ∞ ψ :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hψ_out : ∀ s, s ∉ Set.Ioo a b → ψ s = 0 := fun s hs ↦ by
    simp only [Set.mem_Ioo, not_and, not_lt] at hs
    rcases le_or_gt s a with hsa | has
    · simp [ψ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hsa)]
    · simp [ψ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hs has))]
  have hc_env (c : ℝ) :
      IsEnvelope φ ν (fun x ↦ r (x 0) + (c * ψ (x 0)) • planeTangent r (x 0)) :=
    (example4_2_1_envelope_of_vanishing_outside hr hr_unit hκ).1 (fun s ↦ c * ψ s)
      (contDiff_const.mul hψ_sm) (fun s hs ↦ by rw [hψ_out s hs, mul_zero])
  let m : ℝ := (a + b) / 2
  have hm_pos : 0 < ψ m := mul_pos (Real.smoothTransition.pos_of_pos (by dsimp only [m]; linarith))
    (Real.smoothTransition.pos_of_pos (by dsimp only [m]; linarith))
  have hinj : Function.Injective (fun c : ℝ ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦
      r (x 0) + (c * ψ (x 0)) • planeTangent r (x 0)) := by
    intro c₁ c₂ heq
    have hpt := add_left_cancel (congrFun heq (WithLp.toLp 2 fun _ ↦ m))
    change (c₁ * ψ m) • planeTangent r m = (c₂ * ψ m) • planeTangent r m at hpt
    have hsub : ((c₁ - c₂) * ψ m) • planeTangent r m = 0 := by rw [sub_mul, sub_smul, hpt, sub_self]
    rcases smul_eq_zero.mp hsub with hc | ht0
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hm_pos.ne')
    · exfalso; have hn := norm_planeTangent hr_unit m; rw [ht0, norm_zero] at hn; norm_num at hn
  exact ⟨a, b, hab, hc_env, hinj,
    Function.Injective.uncountable (f := fun c : ℝ ↦ ⟨_, hc_env c⟩)
      fun _ _ h ↦ hinj (congrArg Subtype.val h),
    fun hu ↦ hnot ((example4_2_1_createsUniqueEnvelope_iff hr hr_unit).1.mp hu)⟩

end Example4_2_1

/-! ### Example 4.2 (2): Unit-speed space curves and osculating plane families -/

section Example4_2_2

/-- Unit tangent vector `t(s) = r'(s)` of a space curve `r : ℝ → ℝ³`. -/
@[expose]
def spaceTangent (r : ℝ → AmbientSpace 2) (s : ℝ) : AmbientSpace 2 := deriv r s

/-- Curvature `κ(s) = ‖t'(s)‖` of a unit-speed space curve `r : ℝ → ℝ³`. -/
@[expose]
def spaceCurvature (r : ℝ → AmbientSpace 2) (s : ℝ) : ℝ := ‖deriv (spaceTangent r) s‖

/-- Strict positivity of `spaceCurvature` when `0 < ‖r''(s)‖`. -/
theorem spaceCurvature_pos {r : ℝ → AmbientSpace 2} (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖)
    (s : ℝ) : 0 < spaceCurvature r s := hr_curv s

/-- Principal unit normal vector `n(s) = κ(s)⁻¹ • t'(s) ∈ S²` of a space curve with `κ > 0`. -/
@[expose]
def spaceNormal (r : ℝ → AmbientSpace 2) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) (s : ℝ) :
    UnitSphere 2 :=
  ⟨(spaceCurvature r s)⁻¹ • deriv (spaceTangent r) s, by
    rw [mem_sphere_zero_iff_norm, spaceCurvature]
    have hpos : 0 < ‖deriv (spaceTangent r) s‖ := hr_curv s
    exact norm_smul_inv_norm (norm_pos_iff.mp hpos)⟩

/-- Ambient coercion of `spaceNormal`. -/
theorem coe_spaceNormal (r : ℝ → AmbientSpace 2) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖)
    (s : ℝ) :
    (spaceNormal r hr_curv s : AmbientSpace 2) =
      (spaceCurvature r s)⁻¹ • deriv (spaceTangent r) s := rfl

/-- `spaceTangent r s` has unit norm for a unit-speed space curve. -/
@[simp]
theorem norm_spaceTangent {r : ℝ → AmbientSpace 2} (hr_unit : ∀ s, ‖deriv r s‖ = 1) (s : ℝ) :
    ‖spaceTangent r s‖ = 1 := hr_unit s

/-- `spaceTangent r s` has unit squared norm. -/
theorem spaceTangent_inner_self {r : ℝ → AmbientSpace 2} (hr_unit : ∀ s, ‖deriv r s‖ = 1)
    (s : ℝ) : ⟪spaceTangent r s, spaceTangent r s⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_spaceTangent hr_unit s, one_pow]

/-- `spaceTangent r s` is orthogonal to `spaceNormal r hr_curv s`. -/
@[simp]
theorem inner_spaceTangent_spaceNormal {r : ℝ → AmbientSpace 2}
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) (s : ℝ) :
    ⟪spaceTangent r s, (spaceNormal r hr_curv s : AmbientSpace 2)⟫_ℝ = 0 := by
  have hd_ne : deriv (spaceTangent r) s ≠ 0 := norm_pos_iff.mp (spaceCurvature_pos hr_curv s)
  have h0 := inner_deriv_self_eq_zero hr_unit (differentiableAt_of_deriv_ne_zero hd_ne)
  rw [coe_spaceNormal, real_inner_smul_right, real_inner_comm]
  change (spaceCurvature r s)⁻¹ * ⟪deriv (deriv r) s, deriv r s⟫_ℝ = 0
  rw [h0, mul_zero]

/-- `spaceNormal r hr_curv s` is orthogonal to `spaceTangent r s`. -/
@[simp]
theorem inner_spaceNormal_spaceTangent {r : ℝ → AmbientSpace 2}
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) (s : ℝ) :
    ⟪(spaceNormal r hr_curv s : AmbientSpace 2), spaceTangent r s⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_spaceTangent_spaceNormal hr_unit hr_curv]

private lemma inner_eq_dotProduct_amb2 (x y : AmbientSpace 2) :
    ⟪x, y⟫_ℝ = (x : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Binormal unit vector `b(s) = t(s) × n(s) ∈ S²` of a unit-speed space curve with `κ > 0`. -/
@[expose]
def spaceBinormal (r : ℝ → AmbientSpace 2) (hr_unit : ∀ s, ‖deriv r s‖ = 1)
    (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) (s : ℝ) : UnitSphere 2 :=
  ⟨WithLp.toLp 2 (spaceTangent r s ⨯₃ (spaceNormal r hr_curv s : AmbientSpace 2)), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      ← real_inner_self_eq_norm_sq, inner_eq_dotProduct_amb2]
    change (spaceTangent r s ⨯₃ (spaceNormal r hr_curv s : AmbientSpace 2)) ⬝ᵥ
        (spaceTangent r s ⨯₃ (spaceNormal r hr_curv s : AmbientSpace 2)) = 1
    rw [cross_dot_cross, ← inner_eq_dotProduct_amb2, ← inner_eq_dotProduct_amb2,
      ← inner_eq_dotProduct_amb2, ← inner_eq_dotProduct_amb2, spaceTangent_inner_self hr_unit s,
      unitSphere_inner_self, inner_spaceTangent_spaceNormal hr_unit hr_curv s,
      inner_spaceNormal_spaceTangent hr_unit hr_curv s]
    norm_num⟩

/-- Ambient coercion of `spaceBinormal`. -/
theorem coe_spaceBinormal (r : ℝ → AmbientSpace 2) (hr_unit : ∀ s, ‖deriv r s‖ = 1)
    (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) (s : ℝ) :
    (spaceBinormal r hr_unit hr_curv s : AmbientSpace 2) =
      WithLp.toLp 2 (spaceTangent r s ⨯₃ (spaceNormal r hr_curv s : AmbientSpace 2)) := rfl

/-- `spaceTangent r s` is orthogonal to `spaceBinormal r hr_unit hr_curv s`. -/
@[simp]
theorem inner_spaceTangent_spaceBinormal {r : ℝ → AmbientSpace 2}
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) (s : ℝ) :
    ⟪spaceTangent r s, (spaceBinormal r hr_unit hr_curv s : AmbientSpace 2)⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct_amb2, coe_spaceBinormal]; exact dot_self_cross _ _

/-- `spaceBinormal r hr_unit hr_curv s` is orthogonal to `spaceTangent r s`. -/
@[simp]
theorem inner_spaceBinormal_spaceTangent {r : ℝ → AmbientSpace 2}
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) (s : ℝ) :
    ⟪(spaceBinormal r hr_unit hr_curv s : AmbientSpace 2), spaceTangent r s⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_spaceTangent_spaceBinormal hr_unit hr_curv]

/-- `spaceNormal r hr_curv s` is orthogonal to `spaceBinormal r hr_unit hr_curv s`. -/
@[simp]
theorem inner_spaceNormal_spaceBinormal {r : ℝ → AmbientSpace 2}
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) (s : ℝ) :
    ⟪(spaceNormal r hr_curv s : AmbientSpace 2),
        (spaceBinormal r hr_unit hr_curv s : AmbientSpace 2)⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct_amb2, coe_spaceBinormal]; exact dot_cross_self _ _

/-- `spaceBinormal r hr_unit hr_curv s` is orthogonal to `spaceNormal r hr_curv s`. -/
@[simp]
theorem inner_spaceBinormal_spaceNormal {r : ℝ → AmbientSpace 2}
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) (s : ℝ) :
    ⟪(spaceBinormal r hr_unit hr_curv s : AmbientSpace 2),
        (spaceNormal r hr_curv s : AmbientSpace 2)⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_spaceNormal_spaceBinormal hr_unit hr_curv]

/-- Positive orientation of the Frenet–Serret frame: `det (t(s), n(s), b(s)) = 1`. -/
theorem det_spaceFrame_eq_one {r : ℝ → AmbientSpace 2}
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) (s : ℝ) :
    Matrix.det ![⇑(spaceTangent r s), ⇑(spaceNormal r hr_curv s : AmbientSpace 2),
        ⇑(spaceBinormal r hr_unit hr_curv s : AmbientSpace 2)] = 1 := by
  rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation]
  have hb : (spaceBinormal r hr_unit hr_curv s : AmbientSpace 2).ofLp =
      (spaceTangent r s : Fin 3 → ℝ) ⨯₃ (spaceNormal r hr_curv s : AmbientSpace 2) := rfl
  rw [← hb, ← inner_eq_dotProduct_amb2, unitSphere_inner_self]

/-- Orthonormal frame expansion in `AmbientSpace 2` along `{t(s), n(s), b(s)}`. -/
theorem ambientSpace_two_eq_spaceFrame {r : ℝ → AmbientSpace 2}
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖)
    (s : ℝ) (w : AmbientSpace 2) :
    w = ⟪w, spaceTangent r s⟫_ℝ • spaceTangent r s +
      ⟪w, (spaceNormal r hr_curv s : AmbientSpace 2)⟫_ℝ •
        (spaceNormal r hr_curv s : AmbientSpace 2) +
      ⟪w, (spaceBinormal r hr_unit hr_curv s : AmbientSpace 2)⟫_ℝ •
        (spaceBinormal r hr_unit hr_curv s : AmbientSpace 2) := by
  let t := spaceTangent r s
  let n := (spaceNormal r hr_curv s : AmbientSpace 2)
  let b := (spaceBinormal r hr_unit hr_curv s : AmbientSpace 2)
  let u := w - (⟪w, t⟫_ℝ • t + ⟪w, n⟫_ℝ • n + ⟪w, b⟫_ℝ • b)
  have hut : ⟪u, t⟫_ℝ = 0 := by
    simp only [u, t, n, b, inner_sub_left, inner_add_left, real_inner_smul_left,
      spaceTangent_inner_self hr_unit s, inner_spaceNormal_spaceTangent hr_unit hr_curv s,
      inner_spaceBinormal_spaceTangent hr_unit hr_curv s]; ring
  have hun : ⟪u, n⟫_ℝ = 0 := by
    simp only [u, t, n, b, inner_sub_left, inner_add_left, real_inner_smul_left,
      inner_spaceTangent_spaceNormal hr_unit hr_curv s, unitSphere_inner_self,
      inner_spaceBinormal_spaceNormal hr_unit hr_curv s]; ring
  have hub : ⟪u, b⟫_ℝ = 0 := by
    simp only [u, t, n, b, inner_sub_left, inner_add_left, real_inner_smul_left,
      inner_spaceTangent_spaceBinormal hr_unit hr_curv s,
      inner_spaceNormal_spaceBinormal hr_unit hr_curv s, unitSphere_inner_self]; ring
  have htu : ⟪t, u⟫_ℝ = 0 := by rw [real_inner_comm, hut]
  have hbu : ⟪b, u⟫_ℝ = 0 := by rw [real_inner_comm, hub]
  have hcross0 : (u : Fin 3 → ℝ) ⨯₃ (b : Fin 3 → ℝ) = 0 := by
    have hb_eq : (b : Fin 3 → ℝ) = (t : Fin 3 → ℝ) ⨯₃ (n : Fin 3 → ℝ) := rfl
    rw [hb_eq, cross_cross_eq_smul_sub_smul', ← inner_eq_dotProduct_amb2,
      ← inner_eq_dotProduct_amb2, hun, htu, zero_smul, zero_smul, sub_zero]
  have hnorm_sq : ‖u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct_amb2]
    have hcd : (u : Fin 3 → ℝ) ⨯₃ (b : Fin 3 → ℝ) ⬝ᵥ (u : Fin 3 → ℝ) ⨯₃ (b : Fin 3 → ℝ) = 0 := by
      rw [hcross0, dotProduct_zero]
    rw [cross_dot_cross, ← inner_eq_dotProduct_amb2, ← inner_eq_dotProduct_amb2,
      ← inner_eq_dotProduct_amb2, ← inner_eq_dotProduct_amb2,
      show ⟪b, b⟫_ℝ = 1 from unitSphere_inner_self _, hbu, mul_one, mul_zero, sub_zero] at hcd
    exact hcd
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))

/-- Torsion `τ(s) = ⟪n'(s), b(s)⟫` of a unit-speed space curve with `κ > 0`. -/
@[expose]
def spaceTorsion (r : ℝ → AmbientSpace 2) (hr_unit : ∀ s, ‖deriv r s‖ = 1)
    (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) (s : ℝ) : ℝ :=
  ⟪deriv (fun u ↦ (spaceNormal r hr_curv u : AmbientSpace 2)) s,
    (spaceBinormal r hr_unit hr_curv s : AmbientSpace 2)⟫_ℝ

/-- Smoothness of `spaceTangent r` for a smooth curve `r`. -/
theorem contDiff_spaceTangent {r : ℝ → AmbientSpace 2} (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (spaceTangent r) := (contDiff_infty_iff_deriv.mp hr).2

/-- Smoothness of `spaceCurvature r` when `r` is smooth and `0 < ‖r''(s)‖`. -/
theorem contDiff_spaceCurvature {r : ℝ → AmbientSpace 2} (hr : ContDiff ℝ ∞ r)
    (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) : ContDiff ℝ ∞ (spaceCurvature r) := by
  have hdt := (contDiff_infty_iff_deriv.mp (contDiff_spaceTangent hr)).2
  have hsq : (fun s ↦ √(⟪deriv (spaceTangent r) s, deriv (spaceTangent r) s⟫_ℝ)) =
      spaceCurvature r := funext fun s ↦ by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), spaceCurvature]
  rw [← hsq]
  exact (hdt.inner ℝ hdt).sqrt fun s ↦ by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (spaceCurvature_pos hr_curv s).ne'

/-- Smoothness of `spaceNormal r hr_curv` as a map into `UnitSphere 2`. -/
theorem contMDiff_spaceNormal {r : ℝ → AmbientSpace 2} (hr : ContDiff ℝ ∞ r)
    (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (spaceNormal r hr_curv) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 2) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hcoe : ContDiff ℝ ∞ (fun s ↦ (spaceNormal r hr_curv s : AmbientSpace 2)) :=
    ((contDiff_spaceCurvature hr hr_curv).inv fun s ↦ (spaceCurvature_pos hr_curv s).ne').smul
      (contDiff_infty_iff_deriv.mp (contDiff_spaceTangent hr)).2
  exact hcoe.contMDiff.codRestrict_sphere _

/-- Smoothness of `spaceBinormal r hr_unit hr_curv` as a map into `UnitSphere 2`. -/
theorem contMDiff_spaceBinormal {r : ℝ → AmbientSpace 2} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (spaceBinormal r hr_unit hr_curv) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 2) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  let e : (Fin 3 → ℝ) ≃L[ℝ] AmbientSpace 2 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have ht := contDiff_spaceTangent hr
  have hn : ContDiff ℝ ∞ (fun s ↦ (spaceNormal r hr_curv s : AmbientSpace 2)) :=
    contMDiff_iff_contDiff.mp (contMDiff_coe_sphere.comp (contMDiff_spaceNormal hr hr_curv))
  have hc1 (i : Fin 3) := (EuclideanSpace.proj i : AmbientSpace 2 →L[ℝ] ℝ).contDiff.comp ht
  have hc2 (i : Fin 3) := (EuclideanSpace.proj i : AmbientSpace 2 →L[ℝ] ℝ).contDiff.comp hn
  have heq : (fun s ↦ (spaceBinormal r hr_unit hr_curv s : AmbientSpace 2)) =
      fun s ↦ e ![spaceTangent r s 1 * (spaceNormal r hr_curv s : AmbientSpace 2) 2 -
          spaceTangent r s 2 * (spaceNormal r hr_curv s : AmbientSpace 2) 1,
        spaceTangent r s 2 * (spaceNormal r hr_curv s : AmbientSpace 2) 0 -
          spaceTangent r s 0 * (spaceNormal r hr_curv s : AmbientSpace 2) 2,
        spaceTangent r s 0 * (spaceNormal r hr_curv s : AmbientSpace 2) 1 -
          spaceTangent r s 1 * (spaceNormal r hr_curv s : AmbientSpace 2) 0] := by
    ext s i; fin_cases i <;> simp [e, coe_spaceBinormal, cross_apply]
  have hcoe : ContDiff ℝ ∞ (fun s ↦ (spaceBinormal r hr_unit hr_curv s : AmbientSpace 2)) := by
    rw [heq]
    refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact ((hc1 1).mul (hc2 2)).sub ((hc1 2).mul (hc2 1))
    · exact ((hc1 2).mul (hc2 0)).sub ((hc1 0).mul (hc2 2))
    · exact ((hc1 0).mul (hc2 1)).sub ((hc1 1).mul (hc2 0))
  exact hcoe.contMDiff.codRestrict_sphere _

private lemma contDiff_coe_spaceNormal {r : ℝ → AmbientSpace 2} (hr : ContDiff ℝ ∞ r)
    (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) :
    ContDiff ℝ ∞ (fun s ↦ (spaceNormal r hr_curv s : AmbientSpace 2)) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 2) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  exact contMDiff_iff_contDiff.mp (contMDiff_coe_sphere.comp (contMDiff_spaceNormal hr hr_curv))

private lemma contDiff_coe_spaceBinormal {r : ℝ → AmbientSpace 2} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) :
    ContDiff ℝ ∞ (fun s ↦ (spaceBinormal r hr_unit hr_curv s : AmbientSpace 2)) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 2) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  exact contMDiff_iff_contDiff.mp
    (contMDiff_coe_sphere.comp (contMDiff_spaceBinormal hr hr_unit hr_curv))

/-- Smoothness of `spaceTorsion r hr_unit hr_curv` for a smooth curve `r`. -/
theorem contDiff_spaceTorsion {r : ℝ → AmbientSpace 2} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) :
    ContDiff ℝ ∞ (spaceTorsion r hr_unit hr_curv) :=
  (contDiff_infty_iff_deriv.mp (contDiff_coe_spaceNormal hr hr_curv)).2.inner ℝ
    (contDiff_coe_spaceBinormal hr hr_unit hr_curv)

/-- **3D Serret–Frenet formula for `t'`**: `t'(s) = κ(s) n(s)`. -/
theorem spaceSerretFrenet_tangent {r : ℝ → AmbientSpace 2}
    (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) (s : ℝ) :
    deriv (spaceTangent r) s = spaceCurvature r s • (spaceNormal r hr_curv s : AmbientSpace 2) := by
  rw [coe_spaceNormal, smul_smul, mul_inv_cancel₀ (spaceCurvature_pos hr_curv s).ne', one_smul]

/-- **3D Serret–Frenet formula for `n'`**: `n'(s) = -κ(s) t(s) + τ(s) b(s)`. -/
theorem spaceSerretFrenet_normal {r : ℝ → AmbientSpace 2} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) (s : ℝ) :
    deriv (fun u ↦ (spaceNormal r hr_curv u : AmbientSpace 2)) s =
      -(spaceCurvature r s) • spaceTangent r s +
        spaceTorsion r hr_unit hr_curv s •
          (spaceBinormal r hr_unit hr_curv s : AmbientSpace 2) := by
  have hn_coe := contDiff_coe_spaceNormal hr hr_curv
  have h_nt : ⟪deriv (fun u ↦ (spaceNormal r hr_curv u : AmbientSpace 2)) s,
      spaceTangent r s⟫_ℝ = -spaceCurvature r s := by
    have h0 := inner_deriv_eq_zero_of_const
      (inner_spaceNormal_spaceTangent hr_unit hr_curv) (diffAt_cd hn_coe s)
      (diffAt_cd (contDiff_spaceTangent hr) s)
    rw [spaceSerretFrenet_tangent hr_curv s, real_inner_smul_right, unitSphere_inner_self,
      mul_one] at h0; linarith
  have h_nn := inner_deriv_self_eq_zero
    (fun u ↦ norm_eq_of_mem_sphere (spaceNormal r hr_curv u)) (diffAt_cd hn_coe s)
  have hframe := ambientSpace_two_eq_spaceFrame hr_unit hr_curv s
    (deriv (fun u ↦ (spaceNormal r hr_curv u : AmbientSpace 2)) s)
  rwa [h_nt, h_nn, zero_smul, add_zero] at hframe

/-- **3D Serret–Frenet formula for `b'`**: `b'(s) = -τ(s) n(s)`. -/
theorem spaceSerretFrenet_binormal {r : ℝ → AmbientSpace 2} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) (s : ℝ) :
    deriv (fun u ↦ (spaceBinormal r hr_unit hr_curv u : AmbientSpace 2)) s =
      -(spaceTorsion r hr_unit hr_curv s) •
        (spaceNormal r hr_curv s : AmbientSpace 2) := by
  have hn_coe := contDiff_coe_spaceNormal hr hr_curv
  have hb_coe := contDiff_coe_spaceBinormal hr hr_unit hr_curv
  have h_bt : ⟪deriv (fun u ↦ (spaceBinormal r hr_unit hr_curv u : AmbientSpace 2)) s,
      spaceTangent r s⟫_ℝ = 0 := by
    have h0 := inner_deriv_eq_zero_of_const
      (inner_spaceBinormal_spaceTangent hr_unit hr_curv) (diffAt_cd hb_coe s)
      (diffAt_cd (contDiff_spaceTangent hr) s)
    rwa [spaceSerretFrenet_tangent hr_curv s, real_inner_smul_right,
      inner_spaceBinormal_spaceNormal hr_unit hr_curv s, mul_zero, zero_add] at h0
  have h_bn : ⟪deriv (fun u ↦ (spaceBinormal r hr_unit hr_curv u : AmbientSpace 2)) s,
      (spaceNormal r hr_curv s : AmbientSpace 2)⟫_ℝ = -spaceTorsion r hr_unit hr_curv s := by
    have h0 := inner_deriv_eq_zero_of_const
      (inner_spaceBinormal_spaceNormal hr_unit hr_curv) (diffAt_cd hb_coe s)
      (diffAt_cd hn_coe s)
    rw [spaceSerretFrenet_normal hr hr_unit hr_curv s, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_spaceBinormal_spaceTangent hr_unit hr_curv s, mul_zero,
      zero_add, unitSphere_inner_self, mul_one] at h0; linarith
  have h_bb := inner_deriv_self_eq_zero
    (fun u ↦ norm_eq_of_mem_sphere (spaceBinormal r hr_unit hr_curv u)) (diffAt_cd hb_coe s)
  have hframe := ambientSpace_two_eq_spaceFrame hr_unit hr_curv s
    (deriv (fun u ↦ (spaceBinormal r hr_unit hr_curv u : AmbientSpace 2)) s)
  rwa [h_bt, h_bn, h_bb, zero_smul, zero_smul, zero_add, add_zero] at hframe

/-- **Example 4.2 (2), creativity and envelope existence**: the osculating plane family
`H_{(r(s), b(s))}` parametrized by `(s, u) ∈ ℝ²` is creative and creates an envelope. -/
theorem example4_2_2_isCreative_and_createsEnvelope {r : ℝ → AmbientSpace 2}
    (hr : ContDiff ℝ ∞ r) (hr_unit : ∀ s, ‖deriv r s‖ = 1)
    (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) :
    let φ : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2 := fun p ↦ r (p 0)
    let ν : EuclideanSpace ℝ (Fin 2) → UnitSphere 2 :=
      fun p ↦ spaceBinormal r hr_unit hr_curv (p 0)
    IsCreative φ ν ∧ CreatesEnvelope φ ν := by
  intro φ ν
  let _ : Fact (Module.finrank ℝ (AmbientSpace 2) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hφ_sm : ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ φ := hr.contMDiff.comp (contMDiff_coord0 1)
  have hν_sm : ContMDiff (𝓡 2) (𝓡 2) ∞ ν :=
    (contMDiff_spaceBinormal hr hr_unit hr_curv).comp (contMDiff_coord0 1)
  have hn_coe := contDiff_coe_spaceNormal hr hr_curv
  have hb_coe := contDiff_coe_spaceBinormal hr hr_unit hr_curv
  let ωv : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2 := fun p ↦
    ⟪r (p 0), (spaceNormal r hr_curv (p 0) : AmbientSpace 2)⟫_ℝ •
      (spaceNormal r hr_curv (p 0) : AmbientSpace 2)
  have hcre : IsCreative φ ν := by
    refine (isCreative_iff_ambient hν_sm (contMDiff_supportFn hφ_sm hν_sm)).mpr
      ⟨ωv, ((hr.inner ℝ hn_coe).smul hn_coe).contMDiff.comp (contMDiff_coord0 1),
        fun p ↦ ?_, fun p v ↦ ?_⟩
    · dsimp only [ωv, ν]
      rw [real_inner_smul_left, inner_spaceNormal_spaceBinormal hr_unit hr_curv, mul_zero]
    · have hd := (diffAt_cd hr (p 0)).hasDerivAt.inner ℝ (diffAt_cd hb_coe (p 0)).hasDerivAt
      have hsupp : supportFn φ ν =
          fun q ↦ ⟪r (q 0), (spaceBinormal r hr_unit hr_curv (q 0) : AmbientSpace 2)⟫_ℝ :=
        funext fun q ↦ supportFn_apply φ ν q
      rw [hsupp, mvfderiv_comp_coord0 hd p rfl v,
        mvfderiv_comp_coord0_sphere (contMDiff_spaceBinormal hr hr_unit hr_curv) p v,
        spaceSerretFrenet_binormal hr hr_unit hr_curv (p 0), ← spaceTangent,
        inner_spaceTangent_spaceBinormal hr_unit hr_curv (p 0), add_zero]
      simp only [ωv, smul_eq_mul, real_inner_smul_left, real_inner_smul_right,
        unitSphere_inner_self, mul_one]
  exact ⟨hcre, theorem1_part1.mpr hcre⟩

private lemma mvfderiv_osculating_perturbed {r : ℝ → AmbientSpace 2} (hr : ContDiff ℝ ∞ r)
    (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) {β : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hβ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ β) (p : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace (𝓡 2) p) :
    mvfderiv (𝓡 2) (fun q ↦ r (q 0) + β q • spaceTangent r (q 0)) p v =
      ((NormedSpace.fromTangentSpace p v : EuclideanSpace ℝ (Fin 2)) 0 +
          mvfderiv (𝓡 2) β p v) • spaceTangent r (p 0) +
        (β p * (NormedSpace.fromTangentSpace p v : EuclideanSpace ℝ (Fin 2)) 0 *
          spaceCurvature r (p 0)) • (spaceNormal r hr_curv (p 0) : AmbientSpace 2) := by
  have ht := contDiff_spaceTangent hr
  have h1 := hasFDerivAt_comp_coord0 (diffAt_cd hr (p 0)).hasDerivAt p rfl
  have h2 := hasFDerivAt_comp_coord0 (diffAt_cd ht (p 0)).hasDerivAt p rfl
  have hβd : DifferentiableAt ℝ β p :=
    mdifferentiableAt_iff_differentiableAt.mp ((hβ p).mdifferentiableAt (by simp))
  have htot := h1.add (hβd.hasFDerivAt.smul h2)
  let vE : EuclideanSpace ℝ (Fin 2) := v
  rw [TauCeti.mvfderiv_eq_fderiv_apply]
  change fderiv ℝ ((fun q : EuclideanSpace ℝ (Fin 2) ↦ r (q 0)) +
      β • fun q ↦ spaceTangent r (q 0)) p vE = _
  rw [htot.fderiv]
  change vE 0 • deriv r (p 0) +
      (β p • (vE 0 • deriv (spaceTangent r) (p 0)) +
        fderiv ℝ β p vE • spaceTangent r (p 0)) = _
  rw [spaceSerretFrenet_tangent hr_curv (p 0), ← spaceTangent, smul_smul, smul_smul,
    ← TauCeti.mvfderiv_eq_fderiv_apply]
  change vE 0 • spaceTangent r (p 0) +
      ((β p * vE 0 * spaceCurvature r (p 0)) • (spaceNormal r hr_curv (p 0) : AmbientSpace 2) +
        mvfderiv (𝓡 2) β p v • spaceTangent r (p 0)) =
    (vE 0 + mvfderiv (𝓡 2) β p v) • spaceTangent r (p 0) +
      (β p * vE 0 * spaceCurvature r (p 0)) • (spaceNormal r hr_curv (p 0) : AmbientSpace 2)
  simp only [add_smul, mul_assoc]; abel

/-- **Example 4.2 (2), parameterized envelope family**: for every smooth `β : ℝ² → ℝ`, the
mapping `(s, u) ↦ r(s) + β(s, u) t(s)` is an envelope of the osculating plane family `H_{(r, b)}`.
-/
theorem example4_2_2_isEnvelope_add_smul {r : ℝ → AmbientSpace 2} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖)
    {β : EuclideanSpace ℝ (Fin 2) → ℝ} (hβ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ β) :
    IsEnvelope (fun p : EuclideanSpace ℝ (Fin 2) ↦ r (p 0))
      (fun p ↦ spaceBinormal r hr_unit hr_curv (p 0))
      (fun p ↦ r (p 0) + β p • spaceTangent r (p 0)) := by
  refine ⟨fun p ↦ by
      rw [mem_hyperplane_iff, add_sub_cancel_left, real_inner_smul_left,
        inner_spaceTangent_spaceBinormal hr_unit hr_curv, mul_zero],
    (hr.contMDiff.comp (contMDiff_coord0 1)).add
      (hβ.smul ((contDiff_spaceTangent hr).contMDiff.comp (contMDiff_coord0 1))),
    (contMDiff_spaceBinormal hr hr_unit hr_curv).comp (contMDiff_coord0 1), fun p v ↦ ?_⟩
  rw [mvfderiv_osculating_perturbed hr hr_curv hβ p v, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_spaceTangent_spaceBinormal hr_unit hr_curv,
    inner_spaceNormal_spaceBinormal hr_unit hr_curv, mul_zero, mul_zero, add_zero]

/-- **Example 4.2 (2), `r` and tangent developable as envelopes**: both `r(s)` (`β = 0`) and
`r(s) + u t(s)` (`β(s, u) = u`) are envelopes of the osculating plane family, and uncountably
many distinct envelopes exist (so `H_{(r, b)}` does not create a unique envelope). -/
theorem example4_2_2_uncountable_envelopes {r : ℝ → AmbientSpace 2} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖) :
    let φ : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2 := fun p ↦ r (p 0)
    let ν : EuclideanSpace ℝ (Fin 2) → UnitSphere 2 :=
      fun p ↦ spaceBinormal r hr_unit hr_curv (p 0)
    IsEnvelope φ ν (fun p ↦ r (p 0)) ∧
      IsEnvelope φ ν (fun p ↦ r (p 0) + p 1 • spaceTangent r (p 0)) ∧
      Function.Injective
        (fun c : ℝ ↦ fun p : EuclideanSpace ℝ (Fin 2) ↦ r (p 0) + c • spaceTangent r (p 0)) ∧
      Uncountable {f : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2 | IsEnvelope φ ν f} ∧
      ¬ CreatesUniqueEnvelope φ ν := by
  intro φ ν
  have h0 : IsEnvelope φ ν (fun p ↦ r (p 0)) := by
    simpa using example4_2_2_isEnvelope_add_smul hr hr_unit hr_curv (β := fun _ ↦ (0 : ℝ))
      contMDiff_const
  have h1 : IsEnvelope φ ν (fun p ↦ r (p 0) + p 1 • spaceTangent r (p 0)) :=
    example4_2_2_isEnvelope_add_smul hr hr_unit hr_curv
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contMDiff
  have hc_env (c : ℝ) : IsEnvelope φ ν (fun p ↦ r (p 0) + c • spaceTangent r (p 0)) :=
    example4_2_2_isEnvelope_add_smul hr hr_unit hr_curv (β := fun _ ↦ c) contMDiff_const
  have hinj : Function.Injective
      (fun c : ℝ ↦ fun p : EuclideanSpace ℝ (Fin 2) ↦ r (p 0) + c • spaceTangent r (p 0)) := by
    intro c₁ c₂ heq
    have hpt := add_left_cancel (congrFun heq 0)
    change c₁ • spaceTangent r 0 = c₂ • spaceTangent r 0 at hpt
    have hsub : (c₁ - c₂) • spaceTangent r 0 = 0 := by rw [sub_smul, hpt, sub_self]
    rcases smul_eq_zero.mp hsub with hc | ht0
    · exact sub_eq_zero.mp hc
    · exfalso; have hn := norm_spaceTangent hr_unit 0; rw [ht0, norm_zero] at hn; norm_num at hn
  refine ⟨h0, h1, hinj,
    Function.Injective.uncountable (f := fun c : ℝ ↦ ⟨_, hc_env c⟩)
      fun _ _ h ↦ hinj (congrArg Subtype.val h), ?_⟩
  rw [createsUniqueEnvelope_def]; rintro ⟨_, _, huniq⟩
  exact zero_ne_one (hinj ((huniq _ (hc_env 0)).trans (huniq _ (hc_env 1)).symm))

/-- **Example 4.2 (2), repaired envelope classification**: when `{s : ℝ | spaceTorsion r s ≠ 0}` is
dense in `ℝ`, every envelope `f` of the osculating plane family satisfies
`f(s, u) = r(s) + ⟪f(s, u) - r(s), t(s)⟫ t(s)`, hence `IsEnvelope φ ν f` holds if and only if
`f(s, u) = r(s) + β(s, u) t(s)` for some smooth `β : ℝ² → ℝ`. -/
theorem example4_2_2_isEnvelope_iff_of_dense_torsion {r : ℝ → AmbientSpace 2}
    (hr : ContDiff ℝ ∞ r) (hr_unit : ∀ s, ‖deriv r s‖ = 1)
    (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖)
    (htau : Dense {s : ℝ | spaceTorsion r hr_unit hr_curv s ≠ 0})
    (f : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2) :
    let φ : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2 := fun p ↦ r (p 0)
    let ν : EuclideanSpace ℝ (Fin 2) → UnitSphere 2 :=
      fun p ↦ spaceBinormal r hr_unit hr_curv (p 0)
    (IsEnvelope φ ν f →
      ∀ p, f p = r (p 0) + ⟪f p - r (p 0), spaceTangent r (p 0)⟫_ℝ • spaceTangent r (p 0)) ∧
      (IsEnvelope φ ν f ↔
        ∃ β : EuclideanSpace ℝ (Fin 2) → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ β ∧
          ∀ p, f p = r (p 0) + β p • spaceTangent r (p 0)) := by
  intro φ ν
  let _ : Fact (Module.finrank ℝ (AmbientSpace 2) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have ht_sm : ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ spaceTangent r (p 0)) :=
    (contDiff_spaceTangent hr).contMDiff.comp (contMDiff_coord0 1)
  have hr_sm : ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ φ := hr.contMDiff.comp (contMDiff_coord0 1)
  have hclass (hf : IsEnvelope φ ν f) :
      ∀ p, f p = r (p 0) + ⟪f p - r (p 0), spaceTangent r (p 0)⟫_ℝ • spaceTangent r (p 0) := by
    have hRHS_sm : ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞
        (fun p ↦ r (p 0) + ⟪f p - r (p 0), spaceTangent r (p 0)⟫_ℝ • spaceTangent r (p 0)) :=
      hr_sm.add ((contMDiff_inner_amb 2 2 (hf.smooth_f.sub hr_sm) ht_sm).smul ht_sm)
    refine congrFun (Continuous.ext_on (dense_coord0 htau) hf.smooth_f.continuous
      hRHS_sm.continuous fun p hp ↦ ?_)
    have hb_coe := contDiff_coe_spaceBinormal hr hr_unit hr_curv
    have hb_diff :
        DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ (ν q : AmbientSpace 2)) p :=
      mdifferentiableAt_iff_differentiableAt.mp
        (((contMDiff_coe_sphere.comp hf.smooth_ν) p).mdifferentiableAt (by simp))
    have hf_diff : DifferentiableAt ℝ f p :=
      mdifferentiableAt_iff_differentiableAt.mp ((hf.smooth_f p).mdifferentiableAt (by simp))
    have hr_diff : DifferentiableAt ℝ φ p :=
      mdifferentiableAt_iff_differentiableAt.mp ((hr_sm p).mdifferentiableAt (by simp))
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e0' : TangentSpace (𝓡 2) p := e0
    have he0 : e0 0 = 1 := by simp [e0]
    have hν_d : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ (ν q : AmbientSpace 2)) p e0 =
        -(spaceTorsion r hr_unit hr_curv (p 0)) •
          (spaceNormal r hr_curv (p 0) : AmbientSpace 2) := by
      change fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦
        (spaceBinormal r hr_unit hr_curv (q 0) : AmbientSpace 2)) p e0 = _
      rw [fderiv_comp_coord0_apply (diffAt_cd hb_coe (p 0)).hasDerivAt p rfl e0, he0, one_smul,
        spaceSerretFrenet_binormal hr hr_unit hr_curv (p 0)]
    have hLHS : fderiv ℝ (fun q ↦ ⟪f q, (ν q : AmbientSpace 2)⟫_ℝ) p e0 =
        -(spaceTorsion r hr_unit hr_curv (p 0)) *
          ⟪f p, (spaceNormal r hr_curv (p 0) : AmbientSpace 2)⟫_ℝ := by
      rw [fderiv_inner_apply ℝ hf_diff hb_diff e0, hν_d]
      have horth : ⟪fderiv ℝ f p e0, (ν p : AmbientSpace 2)⟫_ℝ = 0 := by
        change ⟪fderiv ℝ f p e0', _⟫_ℝ = 0
        rw [← TauCeti.mvfderiv_eq_fderiv_apply]; exact hf.isGaussMap.orthogonal p e0'
      rw [horth, add_zero, real_inner_smul_right, real_inner_comm]
    have hRHS : fderiv ℝ (fun q ↦ ⟪r (q 0), (ν q : AmbientSpace 2)⟫_ℝ) p e0 =
        -(spaceTorsion r hr_unit hr_curv (p 0)) *
          ⟪r (p 0), (spaceNormal r hr_curv (p 0) : AmbientSpace 2)⟫_ℝ := by
      rw [fderiv_inner_apply ℝ hr_diff hb_diff e0, hν_d]; dsimp only [ν]
      change ⟪r (p 0), _⟫_ℝ + ⟪fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ r (q 0)) p e0,
        (spaceBinormal r hr_unit hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = _
      rw [fderiv_comp_coord0_apply (diffAt_cd hr (p 0)).hasDerivAt p rfl e0, he0, one_smul,
        ← spaceTangent, inner_spaceTangent_spaceBinormal hr_unit hr_curv, add_zero,
        real_inner_smul_right]
    have heq_fun : (fun q ↦ ⟪f q, (ν q : AmbientSpace 2)⟫_ℝ) =
        fun q ↦ ⟪r (q 0), (ν q : AmbientSpace 2)⟫_ℝ :=
      funext fun q ↦ by simpa only [supportFn_apply] using hf.inner_eq_supportFn q
    have hn0 : ⟪f p - r (p 0), (spaceNormal r hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = 0 := by
      rw [inner_sub_left, sub_eq_zero]
      exact mul_left_cancel₀ (neg_ne_zero.mpr hp) (by rw [← hLHS, ← hRHS, heq_fun])
    have hb0 : ⟪f p - r (p 0), (spaceBinormal r hr_unit hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = 0 :=
      mem_hyperplane_iff.mp (hf.mem_hyperplane p)
    have hframe := ambientSpace_two_eq_spaceFrame hr_unit hr_curv (p 0) (f p - r (p 0))
    rw [hn0, hb0, zero_smul, zero_smul, add_zero, add_zero] at hframe
    exact eq_add_of_sub_eq' hframe
  refine ⟨hclass, ⟨fun hf ↦ ⟨fun p ↦ ⟪f p - r (p 0), spaceTangent r (p 0)⟫_ℝ,
      contMDiff_inner_amb 2 2 (hf.smooth_f.sub hr_sm) ht_sm, hclass hf⟩,
    fun ⟨β, hβ, heq⟩ ↦ funext heq ▸ example4_2_2_isEnvelope_add_smul hr hr_unit hr_curv hβ⟩⟩

private lemma isEnvelope_and_orth_iff_pde {r : ℝ → AmbientSpace 2} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖)
    (w : ℝ → AmbientSpace 2) (g : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2) :
    (IsEnvelope (fun p : EuclideanSpace ℝ (Fin 2) ↦ r (p 0))
        (fun p ↦ spaceBinormal r hr_unit hr_curv (p 0)) g ∧
      ∀ p (v : TangentSpace (𝓡 2) p), ⟪mvfderiv (𝓡 2) g p v, w (p 0)⟫_ℝ = 0) ↔
      ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ g ∧
        ∀ p : EuclideanSpace ℝ (Fin 2),
          ⟪fderiv ℝ g p (EuclideanSpace.single 0 1),
              (spaceBinormal r hr_unit hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = 0 ∧
            ⟪fderiv ℝ g p (EuclideanSpace.single 1 1),
              (spaceBinormal r hr_unit hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = 0 ∧
            ⟪fderiv ℝ g p (EuclideanSpace.single 0 1), w (p 0)⟫_ℝ = 0 ∧
            ⟪fderiv ℝ g p (EuclideanSpace.single 1 1), w (p 0)⟫_ℝ = 0 ∧
            ⟪g p - r (p 0), (spaceBinormal r hr_unit hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = 0 := by
  have hν_sm : ContMDiff (𝓡 2) (𝓡 2) ∞
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ spaceBinormal r hr_unit hr_curv (p 0)) :=
    (contMDiff_spaceBinormal hr hr_unit hr_curv).comp (contMDiff_coord0 1)
  have hspan (v : EuclideanSpace ℝ (Fin 2)) :
      v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp
  constructor
  · rintro ⟨hg, horth⟩
    refine ⟨hg.smooth_f, fun p ↦ ?_⟩
    let e0 : TangentSpace (𝓡 2) p := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e1 : TangentSpace (𝓡 2) p := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    refine ⟨?_, ?_, ?_, ?_, mem_hyperplane_iff.mp (hg.mem_hyperplane p)⟩
    · change ⟪fderiv ℝ g p e0, _⟫_ℝ = 0; rw [← TauCeti.mvfderiv_eq_fderiv_apply]
      exact hg.isGaussMap.orthogonal p e0
    · change ⟪fderiv ℝ g p e1, _⟫_ℝ = 0; rw [← TauCeti.mvfderiv_eq_fderiv_apply]
      exact hg.isGaussMap.orthogonal p e1
    · change ⟪fderiv ℝ g p e0, w (p 0)⟫_ℝ = 0; rw [← TauCeti.mvfderiv_eq_fderiv_apply]
      exact horth p e0
    · change ⟪fderiv ℝ g p e1, w (p 0)⟫_ℝ = 0; rw [← TauCeti.mvfderiv_eq_fderiv_apply]
      exact horth p e1
  · rintro ⟨hg_sm, hpde⟩
    refine ⟨⟨fun p ↦ mem_hyperplane_iff.mpr (hpde p).2.2.2.2, hg_sm, hν_sm, fun p v ↦ ?_⟩,
        fun p v ↦ ?_⟩
    · let vE : EuclideanSpace ℝ (Fin 2) := v
      rw [TauCeti.mvfderiv_eq_fderiv_apply]
      change ⟪fderiv ℝ g p vE, _⟫_ℝ = 0
      rw [hspan vE, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, (hpde p).1, (hpde p).2.1, mul_zero, mul_zero, add_zero]
    · let vE : EuclideanSpace ℝ (Fin 2) := v
      rw [TauCeti.mvfderiv_eq_fderiv_apply]
      change ⟪fderiv ℝ g p vE, w (p 0)⟫_ℝ = 0
      rw [hspan vE, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, (hpde p).2.2.1, (hpde p).2.2.2.1, mul_zero, mul_zero, add_zero]

/-- **Example 4.2 (2), coupled `(b, n)` PDE system**: under `Dense {s | spaceTorsion r s ≠ 0}`,
the system `⟪∂g/∂s, b⟫ = ⟪∂g/∂u, b⟫ = ⟪∂g/∂s, n⟫ = ⟪∂g/∂u, n⟫ = ⟪g - r, b⟫ = 0` has only the
trivial solution `g(s, u) = r(s)`. -/
theorem example4_2_2_pde_binormal_normal_iff {r : ℝ → AmbientSpace 2} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖)
    (htau : Dense {s : ℝ | spaceTorsion r hr_unit hr_curv s ≠ 0})
    (g : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2) :
    let φ : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2 := fun p ↦ r (p 0)
    let ν : EuclideanSpace ℝ (Fin 2) → UnitSphere 2 :=
      fun p ↦ spaceBinormal r hr_unit hr_curv (p 0)
    ((IsEnvelope φ ν g ∧
        ∀ p (v : TangentSpace (𝓡 2) p),
          ⟪mvfderiv (𝓡 2) g p v, (spaceNormal r hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = 0) ↔
        ∀ p, g p = r (p 0)) ∧
      ((ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ g ∧
        ∀ p : EuclideanSpace ℝ (Fin 2),
          ⟪fderiv ℝ g p (EuclideanSpace.single 0 1),
              (spaceBinormal r hr_unit hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = 0 ∧
            ⟪fderiv ℝ g p (EuclideanSpace.single 1 1),
              (spaceBinormal r hr_unit hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = 0 ∧
            ⟪fderiv ℝ g p (EuclideanSpace.single 0 1),
              (spaceNormal r hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = 0 ∧
            ⟪fderiv ℝ g p (EuclideanSpace.single 1 1),
              (spaceNormal r hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = 0 ∧
            ⟪g p - r (p 0), (spaceBinormal r hr_unit hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = 0) ↔
        ∀ p, g p = r (p 0)) := by
  intro φ ν
  have h1 : (IsEnvelope φ ν g ∧
      ∀ p (v : TangentSpace (𝓡 2) p),
        ⟪mvfderiv (𝓡 2) g p v, (spaceNormal r hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = 0) ↔
      ∀ p, g p = r (p 0) := by
    constructor
    · rintro ⟨hg, horth⟩ p
      obtain ⟨β, hβ, heq⟩ :=
        (example4_2_2_isEnvelope_iff_of_dense_torsion hr hr_unit hr_curv htau g).2.mp hg
      let e0 : TangentSpace (𝓡 2) p := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      have he0 : (NormedSpace.fromTangentSpace p e0 : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
        change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1; simp
      have hd := horth p e0
      rw [show g = fun q ↦ r (q 0) + β q • spaceTangent r (q 0) from funext heq,
        mvfderiv_osculating_perturbed hr hr_curv hβ p e0, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, inner_spaceTangent_spaceNormal hr_unit hr_curv,
        unitSphere_inner_self, mul_zero, zero_add, mul_one, he0, mul_one] at hd
      rw [heq p, (mul_eq_zero.mp hd).resolve_right (spaceCurvature_pos hr_curv (p 0)).ne',
        zero_smul, add_zero]
    · intro hg_eq
      rw [show g = fun p ↦ r (p 0) from funext hg_eq]
      refine ⟨(example4_2_2_uncountable_envelopes hr hr_unit hr_curv).1, fun p v ↦ ?_⟩
      rw [mvfderiv_comp_coord0 (diffAt_cd hr (p 0)).hasDerivAt p rfl v,
        ← spaceTangent, real_inner_smul_left, inner_spaceTangent_spaceNormal hr_unit hr_curv,
        mul_zero]
  exact ⟨h1, (isEnvelope_and_orth_iff_pde hr hr_unit hr_curv
    (fun s ↦ (spaceNormal r hr_curv s : AmbientSpace 2)) g).symm.trans h1⟩

/-- **Example 4.2 (2), coupled `(b, t)` PDE system**: under `Dense {s | spaceTorsion r s ≠ 0}`,
`g` solves `⟪∂g/∂s, b⟫ = ⟪∂g/∂u, b⟫ = ⟪∂g/∂s, t⟫ = ⟪∂g/∂u, t⟫ = ⟪g - r, b⟫ = 0` if and only if
`g(s, u) = r(s) + (-s + c) t(s)` for some constant `c : ℝ`, yielding uncountably many solutions. -/
theorem example4_2_2_pde_binormal_tangent_iff {r : ℝ → AmbientSpace 2} (hr : ContDiff ℝ ∞ r)
    (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖)
    (htau : Dense {s : ℝ | spaceTorsion r hr_unit hr_curv s ≠ 0})
    (g : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2) :
    let φ : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2 := fun p ↦ r (p 0)
    let ν : EuclideanSpace ℝ (Fin 2) → UnitSphere 2 :=
      fun p ↦ spaceBinormal r hr_unit hr_curv (p 0)
    ((IsEnvelope φ ν g ∧
        ∀ p (v : TangentSpace (𝓡 2) p),
          ⟪mvfderiv (𝓡 2) g p v, spaceTangent r (p 0)⟫_ℝ = 0) ↔
        ∃ c : ℝ, ∀ p, g p = r (p 0) + (-(p 0) + c) • spaceTangent r (p 0)) ∧
      ((ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ g ∧
        ∀ p : EuclideanSpace ℝ (Fin 2),
          ⟪fderiv ℝ g p (EuclideanSpace.single 0 1),
              (spaceBinormal r hr_unit hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = 0 ∧
            ⟪fderiv ℝ g p (EuclideanSpace.single 1 1),
              (spaceBinormal r hr_unit hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = 0 ∧
            ⟪fderiv ℝ g p (EuclideanSpace.single 0 1), spaceTangent r (p 0)⟫_ℝ = 0 ∧
            ⟪fderiv ℝ g p (EuclideanSpace.single 1 1), spaceTangent r (p 0)⟫_ℝ = 0 ∧
            ⟪g p - r (p 0), (spaceBinormal r hr_unit hr_curv (p 0) : AmbientSpace 2)⟫_ℝ = 0) ↔
        ∃ c : ℝ, ∀ p, g p = r (p 0) + (-(p 0) + c) • spaceTangent r (p 0)) := by
  intro φ ν
  have h1 : (IsEnvelope φ ν g ∧
      ∀ p (v : TangentSpace (𝓡 2) p), ⟪mvfderiv (𝓡 2) g p v, spaceTangent r (p 0)⟫_ℝ = 0) ↔
      ∃ c : ℝ, ∀ p, g p = r (p 0) + (-(p 0) + c) • spaceTangent r (p 0) := by
    constructor
    · rintro ⟨hg, horth⟩
      obtain ⟨β, hβ, heq⟩ :=
        (example4_2_2_isEnvelope_iff_of_dense_torsion hr hr_unit hr_curv htau g).2.mp hg
      have hg_eq : g = fun q ↦ r (q 0) + β q • spaceTangent r (q 0) := funext heq
      let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ β q + q 0
      have hh_diff : Differentiable ℝ h := mdifferentiable_iff_differentiable.mp
        ((hβ.add (contMDiff_coord0 1)).mdifferentiable (by simp))
      have hh_const : ∀ q : EuclideanSpace ℝ (Fin 2), fderiv ℝ h q = 0 := by
        intro q
        let e0 : TangentSpace (𝓡 2) q := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
        let e1 : TangentSpace (𝓡 2) q := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
        have he0 : (NormedSpace.fromTangentSpace q e0 : EuclideanSpace ℝ (Fin 2)) 0 = 1 :=
          by change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1; simp
        have he1 : (NormedSpace.fromTangentSpace q e1 : EuclideanSpace ℝ (Fin 2)) 0 = 0 :=
          by change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0; simp
        have hβ_e0 : mvfderiv (𝓡 2) β q e0 = -1 := by
          have hd0 := horth q e0
          rw [hg_eq, mvfderiv_osculating_perturbed hr hr_curv hβ q e0, inner_add_left,
            real_inner_smul_left, real_inner_smul_left, spaceTangent_inner_self hr_unit,
            inner_spaceNormal_spaceTangent hr_unit hr_curv, mul_zero, add_zero, mul_one,
            he0] at hd0
          linarith
        have hβ_e1 : mvfderiv (𝓡 2) β q e1 = 0 := by
          have hd1 := horth q e1
          rw [hg_eq, mvfderiv_osculating_perturbed hr hr_curv hβ q e1, inner_add_left,
            real_inner_smul_left, real_inner_smul_left, spaceTangent_inner_self hr_unit,
            inner_spaceNormal_spaceTangent hr_unit hr_curv, mul_zero, add_zero, mul_one,
            he1, zero_add] at hd1
          exact hd1
        have hβ_d := mdifferentiableAt_iff_differentiableAt.mp ((hβ q).mdifferentiableAt (by simp))
        have hp_d : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) q :=
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
        have hfh (w : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ h q w = fderiv ℝ β q w + w 0 := by
          have ha := fderiv_add hβ_d hp_d
          have hp0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) q =
              EuclideanSpace.proj (0 : Fin 2) :=
            (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).fderiv
          change (fderiv ℝ (β + fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) q) w = _
          rw [ha, add_apply, hp0]; rfl
        have hfb0 : fderiv ℝ β q (EuclideanSpace.single 0 1) = mvfderiv (𝓡 2) β q e0 :=
          (TauCeti.mvfderiv_eq_fderiv_apply β q e0).symm
        have hfb1 : fderiv ℝ β q (EuclideanSpace.single 1 1) = mvfderiv (𝓡 2) β q e1 :=
          (TauCeti.mvfderiv_eq_fderiv_apply β q e1).symm
        ext w
        have hspan : w = w 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            w 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp
        rw [hspan, map_add, map_smul, map_smul, hfh, hfh, hfb0, hfb1, hβ_e0, hβ_e1]; simp
      refine ⟨h 0, fun p ↦ ?_⟩
      have hp := is_const_of_fderiv_eq_zero hh_diff hh_const p 0
      have hβp : β p = -(p 0) + h 0 := by change β p + p 0 = h 0 at hp; linarith
      rw [heq p, hβp]
    · rintro ⟨c, hg_eq⟩
      rw [show g = fun p ↦ r (p 0) + (-(p 0) + c) • spaceTangent r (p 0) from funext hg_eq]
      let β : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -(p 0) + c
      have hβ_sm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ β := (contMDiff_coord0 1).neg.add contMDiff_const
      refine ⟨example4_2_2_isEnvelope_add_smul hr hr_unit hr_curv hβ_sm, fun p v ↦ ?_⟩
      have hβ_d : mvfderiv (𝓡 2) β p v =
          -((NormedSpace.fromTangentSpace p v : EuclideanSpace ℝ (Fin 2)) 0) := by
        have hd : HasDerivAt (fun s : ℝ ↦ -s + c) (-1) (p 0) :=
          (hasDerivAt_id (p 0)).neg.add_const c
        rw [mvfderiv_comp_coord0 hd p rfl v, smul_eq_mul, mul_neg_one]
      rw [mvfderiv_osculating_perturbed hr hr_curv hβ_sm p v, hβ_d, add_neg_cancel, zero_smul,
        zero_add, real_inner_smul_left, inner_spaceNormal_spaceTangent hr_unit hr_curv, mul_zero]
  exact ⟨h1, (isEnvelope_and_orth_iff_pde hr hr_unit hr_curv (spaceTangent r) g).symm.trans h1⟩

/-- Uncountability of solutions to the `(b, t)` PDE system under dense nonzero torsion. -/
theorem example4_2_2_pde_binormal_tangent_uncountable {r : ℝ → AmbientSpace 2}
    (hr : ContDiff ℝ ∞ r) (hr_unit : ∀ s, ‖deriv r s‖ = 1)
    (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖)
    (htau : Dense {s : ℝ | spaceTorsion r hr_unit hr_curv s ≠ 0}) :
    let φ : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2 := fun p ↦ r (p 0)
    let ν : EuclideanSpace ℝ (Fin 2) → UnitSphere 2 :=
      fun p ↦ spaceBinormal r hr_unit hr_curv (p 0)
    Uncountable {g : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2 |
      IsEnvelope φ ν g ∧
        ∀ p (v : TangentSpace (𝓡 2) p), ⟪mvfderiv (𝓡 2) g p v, spaceTangent r (p 0)⟫_ℝ = 0} := by
  intro φ ν
  let sol : ℝ → {g : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2 |
      IsEnvelope φ ν g ∧
        ∀ p (v : TangentSpace (𝓡 2) p), ⟪mvfderiv (𝓡 2) g p v, spaceTangent r (p 0)⟫_ℝ = 0} :=
    fun c ↦ ⟨fun p ↦ r (p 0) + (-(p 0) + c) • spaceTangent r (p 0),
      (example4_2_2_pde_binormal_tangent_iff hr hr_unit hr_curv htau _).1.mpr ⟨c, fun _ ↦ rfl⟩⟩
  refine Function.Injective.uncountable (f := sol) fun c₁ c₂ heq ↦ ?_
  have h0 : c₁ • spaceTangent r 0 = c₂ • spaceTangent r 0 := by
    simpa [sol] using add_left_cancel (congrFun (congrArg Subtype.val heq) 0)
  have hsub : (c₁ - c₂) • spaceTangent r 0 = 0 := by rw [sub_smul, h0, sub_self]
  rcases smul_eq_zero.mp hsub with hc | ht0
  · exact sub_eq_zero.mp hc
  · exfalso; have hn := norm_spaceTangent hr_unit 0; rw [ht0, norm_zero] at hn; norm_num at hn

end Example4_2_2

/-! ### Intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

private lemma hasDerivAt_toLp_fin2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ s : ℝ}
    (h₀ : HasDerivAt f₀ d₀ s) (h₁ : HasDerivAt f₁ d₁ s) :
    HasDerivAt (fun u ↦ WithLp.toLp 2 ![f₀ u, f₁ u]) (WithLp.toLp 2 ![d₀, d₁]) s := by
  let e : (Fin 2 → ℝ) →L[ℝ] AmbientSpace 1 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  exact e.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact h₀; exact h₁])

private lemma hasDerivAt_toLp_fin3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ s : ℝ}
    (h₀ : HasDerivAt f₀ d₀ s) (h₁ : HasDerivAt f₁ d₁ s) (h₂ : HasDerivAt f₂ d₂ s) :
    HasDerivAt (fun u ↦ WithLp.toLp 2 ![f₀ u, f₁ u, f₂ u])
      (WithLp.toLp 2 ![d₀, d₁, d₂]) s := by
  let e : (Fin 3 → ℝ) →L[ℝ] AmbientSpace 2 :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  exact e.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact h₀; exact h₁; exact h₂])

/-- Non-vacuity witness for Example 4.2 (1) (dense-curvature regime): the unit circle
`r(s) = (cos s, sin s)` is smooth, unit-speed, has constant curvature `1`, and creates a unique
envelope equal to `r`. -/
theorem example4_2_1_unitCircle_witness :
    let r : ℝ → AmbientSpace 1 := fun s ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s]
    ContDiff ℝ ∞ r ∧ (∃ hr_unit : ∀ s, ‖deriv r s‖ = 1,
      (∀ s, planeCurvature r s = 1) ∧
      CreatesUniqueEnvelope (fun x : EuclideanSpace ℝ (Fin 1) ↦ r (x 0))
        (fun x ↦ planeNormal r hr_unit (x 0)) ∧
      ∀ f, IsEnvelope (fun x : EuclideanSpace ℝ (Fin 1) ↦ r (x 0))
        (fun x ↦ planeNormal r hr_unit (x 0)) f → f = fun x ↦ r (x 0)) := by
  let r : ℝ → AmbientSpace 1 := fun s ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s]
  let e : (Fin 2 → ℝ) ≃L[ℝ] AmbientSpace 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hr : ContDiff ℝ ∞ r := e.contDiff.comp (contDiff_pi.mpr fun i ↦ by
    fin_cases i <;> [exact Real.contDiff_cos; exact Real.contDiff_sin])
  have hr_deriv (s : ℝ) : HasDerivAt r (WithLp.toLp 2 ![-Real.sin s, Real.cos s]) s :=
    hasDerivAt_toLp_fin2 (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s)
  have hr_unit (s : ℝ) : ‖deriv r s‖ = 1 := by
    rw [(hr_deriv s).deriv, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.sin_sq_add_cos_sq]
  have ht_deriv (s : ℝ) :
      HasDerivAt (planeTangent r) (WithLp.toLp 2 ![-Real.cos s, -Real.sin s]) s := by
    rw [show planeTangent r = fun u ↦ WithLp.toLp 2 ![-Real.sin u, Real.cos u] from
      funext fun u ↦ (hr_deriv u).deriv]
    exact hasDerivAt_toLp_fin2 (Real.hasDerivAt_sin s).neg (Real.hasDerivAt_cos s)
  have hκ (s : ℝ) : planeCurvature r s = 1 := by
    rw [planeCurvature, (ht_deriv s).deriv, planeTangent, (hr_deriv s).deriv]
    simp [PiLp.inner_apply, Fin.sum_univ_two]; linarith [Real.sin_sq_add_cos_sq s]
  have hdense : Dense {s : ℝ | planeCurvature r s ≠ 0} :=
    (show {s : ℝ | planeCurvature r s ≠ 0} = Set.univ from Set.ext fun s ↦ by simp [hκ s]) ▸
      dense_univ
  have hres := example4_2_1_createsUniqueEnvelope_iff hr hr_unit
  exact ⟨hr, hr_unit, hκ, hres.1.mpr hdense, hres.2 hdense⟩

/-- Non-vacuity witness for Example 4.2 (1) (non-dense curvature regime): the unit-speed line
`r(s) = (s, 0)` has `planeCurvature r = 0` everywhere and admits uncountably many envelopes. -/
theorem example4_2_1_line_witness :
    let r : ℝ → AmbientSpace 1 := fun s ↦ WithLp.toLp 2 ![s, 0]
    ContDiff ℝ ∞ r ∧ (∃ hr_unit : ∀ s, ‖deriv r s‖ = 1,
      (∀ s, planeCurvature r s = 0) ∧
      ¬ CreatesUniqueEnvelope (fun x : EuclideanSpace ℝ (Fin 1) ↦ r (x 0))
        (fun x ↦ planeNormal r hr_unit (x 0))) := by
  let r : ℝ → AmbientSpace 1 := fun s ↦ WithLp.toLp 2 ![s, 0]
  have hfun : r = fun s ↦ s • (WithLp.toLp 2 ![1, 0] : AmbientSpace 1) := by
    ext s i; fin_cases i <;> simp [r]
  have hr : ContDiff ℝ ∞ r := hfun ▸ contDiff_id.smul contDiff_const
  have hr_deriv (s : ℝ) : HasDerivAt r (WithLp.toLp 2 ![1, 0]) s :=
    hasDerivAt_toLp_fin2 (hasDerivAt_id s) (hasDerivAt_const s 0)
  have hr_unit (s : ℝ) : ‖deriv r s‖ = 1 := by
    rw [(hr_deriv s).deriv, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have ht_const : planeTangent r = fun _ ↦ (WithLp.toLp 2 ![1, 0] : AmbientSpace 1) :=
    funext fun s ↦ (hr_deriv s).deriv
  have hκ (s : ℝ) : planeCurvature r s = 0 := by
    rw [planeCurvature, ht_const, deriv_const, inner_zero_left]
  have hnot : ¬ Dense {s : ℝ | planeCurvature r s ≠ 0} := fun hd ↦ by
    rw [show {s : ℝ | planeCurvature r s ≠ 0} = ∅ from Set.ext fun s ↦ by simp [hκ s]] at hd
    simpa using hd 0
  exact ⟨hr, hr_unit, hκ,
    fun hu ↦ hnot ((example4_2_1_createsUniqueEnvelope_iff hr hr_unit).1.mp hu)⟩

/-- Non-vacuity witness for Example 4.2 (2): the circular helix
`r(s) = ((3/5) cos s, (3/5) sin s, (4/5) s)` is smooth, unit-speed, has constant curvature `3/5 > 0`
and constant torsion `4/5 ≠ 0`, jointly satisfying all hypotheses of the osculating-plane
classification and coupled PDE theorems. -/
theorem example4_2_2_helix_witness :
    let r : ℝ → AmbientSpace 2 :=
      fun s ↦ WithLp.toLp 2 ![(3 / 5 : ℝ) * Real.cos s, (3 / 5 : ℝ) * Real.sin s, (4 / 5 : ℝ) * s]
    ContDiff ℝ ∞ r ∧
      ∃ (hr_unit : ∀ s, ‖deriv r s‖ = 1) (hr_curv : ∀ s, 0 < ‖deriv (deriv r) s‖),
        (∀ s, spaceCurvature r s = 3 / 5) ∧
        (∀ s, spaceTorsion r hr_unit hr_curv s = 4 / 5) ∧
        Dense {s : ℝ | spaceTorsion r hr_unit hr_curv s ≠ 0} := by
  let r : ℝ → AmbientSpace 2 :=
    fun s ↦ WithLp.toLp 2 ![(3 / 5 : ℝ) * Real.cos s, (3 / 5 : ℝ) * Real.sin s, (4 / 5 : ℝ) * s]
  let e : (Fin 3 → ℝ) ≃L[ℝ] AmbientSpace 2 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hr : ContDiff ℝ ∞ r := e.contDiff.comp (contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_const.mul Real.contDiff_cos
    · exact contDiff_const.mul Real.contDiff_sin
    · exact contDiff_const.mul contDiff_id)
  have hr_deriv (s : ℝ) : HasDerivAt r
      (WithLp.toLp 2 ![-(3 / 5 : ℝ) * Real.sin s, (3 / 5 : ℝ) * Real.cos s, 4 / 5]) s := by
    simpa [neg_mul] using hasDerivAt_toLp_fin3 ((Real.hasDerivAt_cos s).const_mul (3 / 5 : ℝ))
      ((Real.hasDerivAt_sin s).const_mul (3 / 5 : ℝ))
      (by simpa using (hasDerivAt_id s).const_mul (4 / 5 : ℝ))
  have hr_unit (s : ℝ) : ‖deriv r s‖ = 1 := by
    rw [(hr_deriv s).deriv, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
    linear_combination (9 / 25 : ℝ) * Real.sin_sq_add_cos_sq s
  have ht_deriv (s : ℝ) : HasDerivAt (deriv r)
      (WithLp.toLp 2 ![-(3 / 5 : ℝ) * Real.cos s, -(3 / 5 : ℝ) * Real.sin s, 0]) s := by
    rw [show deriv r = fun u ↦ WithLp.toLp 2 ![-(3 / 5 : ℝ) * Real.sin u,
        (3 / 5 : ℝ) * Real.cos u, 4 / 5] from funext fun u ↦ (hr_deriv u).deriv]
    simpa [mul_neg] using hasDerivAt_toLp_fin3
      ((Real.hasDerivAt_sin s).const_mul (-(3 / 5 : ℝ)))
      ((Real.hasDerivAt_cos s).const_mul (3 / 5 : ℝ)) (hasDerivAt_const s (4 / 5 : ℝ))
  have hcurv_eq (s : ℝ) : ‖deriv (deriv r) s‖ = 3 / 5 := by
    rw [(ht_deriv s).deriv, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]; linear_combination (9 / 25 : ℝ) * Real.cos_sq_add_sin_sq s
  have hr_curv (s : ℝ) : 0 < ‖deriv (deriv r) s‖ := by rw [hcurv_eq s]; norm_num
  have hn_eq (s : ℝ) : (spaceNormal r hr_curv s : AmbientSpace 2) =
      WithLp.toLp 2 ![-Real.cos s, -Real.sin s, 0] := by
    rw [coe_spaceNormal, show spaceCurvature r s = ‖deriv (deriv r) s‖ from rfl,
      show spaceTangent r = deriv r from rfl, hcurv_eq s, (ht_deriv s).deriv]
    ext i; fin_cases i <;> simp <;> ring
  have hn_deriv (s : ℝ) : HasDerivAt (fun u ↦ (spaceNormal r hr_curv u : AmbientSpace 2))
      (WithLp.toLp 2 ![Real.sin s, -Real.cos s, 0]) s := by
    rw [show (fun u ↦ (spaceNormal r hr_curv u : AmbientSpace 2)) =
      fun u ↦ WithLp.toLp 2 ![-Real.cos u, -Real.sin u, 0] from funext hn_eq]
    simpa using hasDerivAt_toLp_fin3 (Real.hasDerivAt_cos s).neg (Real.hasDerivAt_sin s).neg
      (hasDerivAt_const s (0 : ℝ))
  have hb_eq (s : ℝ) : (spaceBinormal r hr_unit hr_curv s : AmbientSpace 2) =
      WithLp.toLp 2 ![(4 / 5 : ℝ) * Real.sin s, -(4 / 5 : ℝ) * Real.cos s, 3 / 5] := by
    rw [coe_spaceBinormal]; dsimp only [spaceTangent]; rw [(hr_deriv s).deriv, hn_eq s]
    ext i; fin_cases i <;> simp [cross_apply]
    linear_combination (3 / 5 : ℝ) * Real.sin_sq_add_cos_sq s
  have htau_eq (s : ℝ) : spaceTorsion r hr_unit hr_curv s = 4 / 5 := by
    rw [spaceTorsion, (hn_deriv s).deriv, hb_eq s]
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    linear_combination (4 / 5 : ℝ) * Real.sin_sq_add_cos_sq s
  have hdense : Dense {s : ℝ | spaceTorsion r hr_unit hr_curv s ≠ 0} :=
    (show {s : ℝ | spaceTorsion r hr_unit hr_curv s ≠ 0} = Set.univ from
      Set.ext fun s ↦ by simp [htau_eq s]) ▸ dense_univ
  exact ⟨hr, hr_unit, hr_curv, hcurv_eq, htau_eq, hdense⟩

end NonVacuityWitnesses

end Papers.arxiv_2104_01574

end

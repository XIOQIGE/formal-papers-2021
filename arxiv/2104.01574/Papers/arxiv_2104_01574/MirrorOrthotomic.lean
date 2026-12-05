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

public import Papers.arxiv_2104_01574.Defs
public import TauCeti.Geometry.Contact.Contactization
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Contactization, mirror-image maps, orthotomics, and Theorem 1

This module formalizes the contact-geometric interpretation of creativity, the local
coordinate-chart PDE characterization of envelopes, the mirror-image / anti-orthotomic and
orthotomic / pedal constructions from Section 2.1 of Takashi Nishimura's paper
*Hyperplane families creating envelopes* (`arXiv:2104.01574`, Nonlinearity 2022), and the full
proof of Theorem 1 (1) and Theorem 1 (2) under standard Lean axioms.

## Main declarations

* `isCreator_iff_isHorizontalMap_contactization`: contact-geometric interpretation of `IsCreator`
  as a horizontal Legendrian lift into the contactization `T*Sⁿ × ℝ` of the Liouville form
  (Remark 1.1 (3)).
* `isEnvelope_iff_chart_pde`: equivalence of `IsEnvelope φ ν f` with the local coordinate-chart
  first-order PDE system with one algebraic constraint.
* `mirrorDomain`, `isOpen_mirrorDomain`, `exists_point_not_mem_hyperplane`: the open domain where
  a reference point `P` avoids the hyperplanes `H_{(φ x, ν x)}`.
* `mirrorImage`, `mirrorNormalVec`, `mirrorGaussMap`, `antiOrthotomic`: the mirror-image map
  `f_P`, its frontal normal vector `v_P`, normalized Gauss map `ν_P`, and anti-orthotomic `f̃_P`.
* `lemma2_1_deriv_inner_const`, `lemma2_1_orthonormal_basis`, `lemma2_2_perpendicular`,
  `lemma2_3_mirrorImage_frontal`, `lemma2_4_antiOrthotomic_envelope`,
  `lemma2_5_antiOrthotomic_eq`: the Lemmas of Section 2.1.1 establishing the "if" part of
  Theorem 1 (1).
* `creatorVecOfEnvelope`, `pedalMap`, `lemma2_6_creatorVec_orthogonal`,
  `lemma2_7_orthotomic_perpendicular`, `lemma2_8_pedal_perpendicular`,
  `lemma2_9_pedal_decomposition`, `lemma2_10_isCreator`: the Lemmas of Section 2.1.2
  establishing the "only if" part of Theorem 1 (1).
* `IsCreator.envelope_isEnvelope`, `theorem1_part1`, `theorem1_part2`,
  `IsEnvelope.eq_creator_add_supportFn`: Theorem 1 (1) and Theorem 1 (2) (including the
  generalized Cahn-Hoffman vector representation).

## Source correspondence

* Remark 1.1 (3) and coordinate-chart PDE system: Section 1.
* Mirror-image mapping, anti-orthotomic, and Lemmas 2.1–2.5: Section 2.1.1.
* Orthotomic, pedal mapping, and Lemmas 2.6–2.10: Section 2.1.2.
* Theorem 1 (1) and Theorem 1 (2): Section 1 and Sections 2.1–2.2.
-/

public section

open Bundle FiberBundle Manifold Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_01574

/-! ### Contactization and coordinate-chart PDE characterizations -/

section ContactAndPDE

variable {n : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]

/-- A map `Ω : N → T*Sⁿ` is a creator for `hyperplaneFamily φ ν` if and only if `Ω` is smooth,
covers `ν`, and `(Ω, supportFn φ ν)` is horizontal for the contact distribution `ker (dz - λ)` on
the contactization `T*Sⁿ × ℝ` of the cotangent bundle of `Sⁿ`. -/
theorem isCreator_iff_isHorizontalMap_contactization
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)}
    (hν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν)
    (hγ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (supportFn φ ν)) :
    IsCreator φ ν Ω ↔
      ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞ Ω ∧
        (∀ x, (Ω x).proj = ν x) ∧
        TauCeti.IsHorizontalMap (𝓡 n)
          (TauCeti.CotangentBundle.liouvilleForm (𝓡 n)
            (UnitSphere n)).contactization.kerDistribution
          (fun x ↦ (Ω x, supportFn φ ν x)) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  constructor
  · intro hΩ
    refine ⟨hΩ.smooth_Ω, hΩ.proj_eq, ?_⟩
    rw [TauCeti.SmoothForm.isHorizontalMap_contactization_iff _ hΩ.smooth_Ω hγ]
    funext x
    ext v
    have hfin : v = ![v 0] := by
      ext i
      fin_cases i
      rfl
    rw [hfin, TauCeti.SmoothForm.coe_mpullback,
      TauCeti.CotangentBundle.mpullback_liouvilleForm_apply_of_proj_comp_eq hΩ.proj_eq
        ((hΩ.smooth_Ω x).mdifferentiableAt (by simp)),
      TauCeti.mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply]
    exact (hΩ.deriv_eq x (v 0)).symm
  · rintro ⟨hΩs, hproj, hhor⟩
    rw [TauCeti.SmoothForm.isHorizontalMap_contactization_iff _ hΩs hγ] at hhor
    refine ⟨hΩs, hν, hγ, hproj, fun x v ↦ ?_⟩
    have hpt := congrFun hhor x
    have happ := DFunLike.congr_fun hpt ![v]
    rw [TauCeti.SmoothForm.coe_mpullback,
      TauCeti.CotangentBundle.mpullback_liouvilleForm_apply_of_proj_comp_eq hproj
        ((hΩs x).mdifferentiableAt (by simp)),
      TauCeti.mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply] at happ
    exact happ.symm

/-- A map `f : N → AmbientSpace n` is an envelope created by `hyperplaneFamily φ ν` if and only
if `f` and `ν` are smooth, `f x` lies in `hyperplane (φ x) (ν x)` for all `x`, and in every chart
around `x` all partial derivatives `∂_i (f ∘ e.symm)` at `e x` are orthogonal to `ν x`. -/
theorem isEnvelope_iff_chart_pde {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {f : N → AmbientSpace n} :
    IsEnvelope φ ν f ↔
      ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ f ∧
        ContMDiff (𝓡 n) (𝓡 n) ∞ ν ∧
        (∀ x, ⟪f x - φ x, (ν x : AmbientSpace n)⟫_ℝ = 0) ∧
        ∀ (x : N) (e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))),
          e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ N → x ∈ e.source →
            ∀ i : Fin n,
              ⟪fderiv ℝ (f ∘ e.symm) (e x) (EuclideanSpace.single i 1),
                (ν x : AmbientSpace n)⟫_ℝ = 0 := by
  constructor
  · intro hf
    refine ⟨hf.smooth_f, hf.smooth_ν, fun x ↦ mem_hyperplane_iff.mp (hf.mem_hyperplane x), ?_⟩
    intro x e he hx i
    have hfd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, AmbientSpace n) f x :=
      (hf.smooth_f x).mdifferentiableAt (by simp)
    have he1 : e ∈ IsManifold.maximalAtlas (𝓡 n) 1 N :=
      IsManifold.maximalAtlas_subset_of_le (by simp) he
    have he_symm_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm (e x) :=
      mdifferentiableAt_symm_of_mem_maximalAtlas he1 (e.map_source hx)
    have hfderiv : fderiv ℝ (f ∘ e.symm) (e x) (EuclideanSpace.single i 1) =
        mvfderiv (𝓡 n) f x
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm (e x)
            ((NormedSpace.fromTangentSpace (e x)).symm (EuclideanSpace.single i 1))) := by
      have hca := mvfderiv_comp_apply_of_eq (e x) hfd he_symm_diff (e.left_inv hx)
        ((NormedSpace.fromTangentSpace (e x)).symm (EuclideanSpace.single i 1))
      rw [← hca, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    rw [hfderiv]
    exact hf.isGaussMap.orthogonal x _
  · rintro ⟨hf, hν, hmem, hpde⟩
    refine ⟨fun x ↦ mem_hyperplane_iff.mpr (hmem x), hf, hν, fun x v ↦ ?_⟩
    let e := chartAt (EuclideanSpace ℝ (Fin n)) x
    have he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ N :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) x
    have hx : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
    have hext : ((extChartAt (𝓡 n) x).symm : EuclideanSpace ℝ (Fin n) → N) = e.symm := rfl
    have hext_x : extChartAt (𝓡 n) x x = e x := rfl
    rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm, hext, hext_x]
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let vE : EuclideanSpace ℝ (Fin n) := v
    have hv : vE = ∑ i : Fin n, ⟪b i, vE⟫_ℝ • b i := (b.sum_repr' vE).symm
    have hv' : vE = ∑ i : Fin n, ⟪b i, vE⟫_ℝ • EuclideanSpace.single i (1 : ℝ) := by
      simpa [b, EuclideanSpace.basisFun_apply] using hv
    change ⟪fderiv ℝ (f ∘ e.symm) (e x) vE, (ν x : AmbientSpace n)⟫_ℝ = 0
    rw [hv', map_sum, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, real_inner_smul_left, hpde x e he hx i, mul_zero]

end ContactAndPDE

private theorem inner_normal_mvfderiv_eq_zero {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {ν : N → UnitSphere n}
    (hν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν) (x : N) (v : TangentSpace (𝓡 n) x) :
    ⟪(ν x : AmbientSpace n), mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ = 0 := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  have hcomp : mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v =
      mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) (ν x)
        (mfderiv (𝓡 n) (𝓡 n) ν x v) :=
    mvfderiv_comp_apply x
      ((contMDiff_coe_sphere (n := n) (m := ∞) (ν x)).mdifferentiableAt (by simp))
      ((hν x).mdifferentiableAt (by simp)) v
  rw [hcomp]
  exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (n := n) (ν x) _

/-! ### Section 2.1.1: Mirror-image mapping, anti-orthotomic, and Lemmas 2.1–2.5 -/

section MirrorImage

variable {n : ℕ} {N : Type*}

/-- The open subset of `N` where the fixed reference point `P` does not lie in the hyperplane
`hyperplane (φ x) (ν x)`. -/
@[expose]
def mirrorDomain (φ : N → AmbientSpace n) (ν : N → UnitSphere n) (P : AmbientSpace n) : Set N :=
  {x | P ∉ hyperplane (φ x) (ν x)}

/-- Unfolding lemma for `mirrorDomain`. -/
theorem mirrorDomain_def (φ : N → AmbientSpace n) (ν : N → UnitSphere n) (P : AmbientSpace n) :
    mirrorDomain φ ν P = {x | P ∉ hyperplane (φ x) (ν x)} :=
  rfl

/-- Membership in `mirrorDomain φ ν P` in terms of nonvanishing of `⟪φ x - P, ν x⟫`. -/
@[simp]
theorem mem_mirrorDomain_iff {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {P : AmbientSpace n} {x : N} :
    x ∈ mirrorDomain φ ν P ↔ ⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ ≠ 0 := by
  simp only [mirrorDomain, Set.mem_ofPred_eq, mem_hyperplane_iff, ne_eq]
  rw [← neg_sub (φ x) P, inner_neg_left, neg_eq_zero]

/-- For any point `x₀`, there exists a reference point `P` outside `hyperplane (φ x₀) (ν x₀)`
(explicitly `P = φ x₀ + ν x₀`), so that `x₀ ∈ mirrorDomain φ ν P`. -/
theorem exists_point_not_mem_hyperplane (φ : N → AmbientSpace n) (ν : N → UnitSphere n)
    (x₀ : N) :
    ∃ P : AmbientSpace n, P ∉ hyperplane (φ x₀) (ν x₀) := by
  refine ⟨φ x₀ + (ν x₀ : AmbientSpace n), ?_⟩
  rw [mem_hyperplane_iff, add_sub_cancel_left, unitSphere_inner_self]
  exact one_ne_zero

/-- `mirrorDomain φ ν P` is open whenever `supportFn φ ν` and `ν` are continuous. -/
theorem isOpen_mirrorDomain [TopologicalSpace N]
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n} {P : AmbientSpace n}
    (hγ : Continuous (supportFn φ ν)) (hν : Continuous ν) :
    IsOpen (mirrorDomain φ ν P) := by
  have heq : mirrorDomain φ ν P =
      {x : N | supportFn φ ν x - ⟪P, (ν x : AmbientSpace n)⟫_ℝ ≠ 0} := by
    ext x
    rw [mem_mirrorDomain_iff, Set.mem_ofPred_eq, inner_sub_left, supportFn_apply]
  rw [heq]
  have hcont : Continuous (fun x : N ↦ supportFn φ ν x - ⟪P, (ν x : AmbientSpace n)⟫_ℝ) :=
    hγ.sub ((innerSL ℝ P).continuous.comp (continuous_subtype_val.comp hν))
  exact isOpen_ne_fun hcont continuous_const

/-- `mirrorDomain φ ν P` bundled as a `TopologicalSpace.Opens N`. -/
@[expose]
def mirrorDomainOpens [TopologicalSpace N] (φ : N → AmbientSpace n) (ν : N → UnitSphere n)
    (P : AmbientSpace n) (hγ : Continuous (supportFn φ ν)) (hν : Continuous ν) :
    TopologicalSpace.Opens N :=
  ⟨mirrorDomain φ ν P, by exact isOpen_mirrorDomain hγ hν⟩

/-- Underlying point coercion for `mirrorDomainOpens`. -/
@[simp]
theorem coe_mirrorDomainOpens [TopologicalSpace N] {φ : N → AmbientSpace n}
    {ν : N → UnitSphere n} {P : AmbientSpace n}
    (hγ : Continuous (supportFn φ ν)) (hν : Continuous ν) :
    (mirrorDomainOpens φ ν P hγ hν : Set N) = mirrorDomain φ ν P :=
  rfl

/-- The mirror-image mapping `f_P(x) = 2 ⟪φ x - P, ν x⟫ • ν x + P` reflecting `P` across
`hyperplane (φ x) (ν x)`. -/
@[expose]
def mirrorImage (φ : N → AmbientSpace n) (ν : N → UnitSphere n) (P : AmbientSpace n)
    (x : N) : AmbientSpace n :=
  (2 * ⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ) • (ν x : AmbientSpace n) + P

/-- Unfolding lemma for `mirrorImage`. -/
theorem mirrorImage_def (φ : N → AmbientSpace n) (ν : N → UnitSphere n) (P : AmbientSpace n) :
    mirrorImage φ ν P =
      fun x ↦ (2 * ⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ) • (ν x : AmbientSpace n) + P :=
  rfl

/-- Evaluation of `mirrorImage` at `x`. -/
@[simp]
theorem mirrorImage_apply (φ : N → AmbientSpace n) (ν : N → UnitSphere n)
    (P : AmbientSpace n) (x : N) :
    mirrorImage φ ν P x =
      (2 * ⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ) • (ν x : AmbientSpace n) + P :=
  rfl

/-- Alternate expression of `mirrorImage` in terms of `supportFn φ ν`. -/
theorem mirrorImage_eq_supportFn (φ : N → AmbientSpace n) (ν : N → UnitSphere n)
    (P : AmbientSpace n) (x : N) :
    mirrorImage φ ν P x =
      (2 * (supportFn φ ν x - ⟪P, (ν x : AmbientSpace n)⟫_ℝ)) • (ν x : AmbientSpace n) + P := by
  simp only [mirrorImage_apply, inner_sub_left, supportFn_apply]

/-- Smoothness of `mirrorImage φ ν P` when `ν` and `supportFn φ ν` are smooth. -/
theorem contMDiff_mirrorImage [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n} (P : AmbientSpace n)
    (hγ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (supportFn φ ν))
    (hν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν) :
    ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ (mirrorImage φ ν P) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  have heq : mirrorImage φ ν P =
      fun x ↦ (2 * (supportFn φ ν x - ⟪P, (ν x : AmbientSpace n)⟫_ℝ)) •
        (ν x : AmbientSpace n) + P :=
    funext (mirrorImage_eq_supportFn φ ν P)
  rw [heq]
  have hcoe : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ (fun x ↦ (ν x : AmbientSpace n)) :=
    contMDiff_coe_sphere.comp hν
  have hPν : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x ↦ ⟪P, (ν x : AmbientSpace n)⟫_ℝ) :=
    (innerSL ℝ P).contDiff.contMDiff.comp hcoe
  exact ((contMDiff_const.mul (hγ.sub hPν)).smul hcoe).add contMDiff_const

/-- The unnormalized normal vector `v_P(x)` to `mirrorImage φ ν P` associated with a map
`Ω : N → T*Sⁿ`. -/
@[expose]
def mirrorNormalVec (φ : N → AmbientSpace n) (ν : N → UnitSphere n)
    (Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)) (P : AmbientSpace n)
    (x : N) : AmbientSpace n :=
  cotangentToAmbient (Ω x).proj (Ω x).2 -
    (P - ⟪P, (ν x : AmbientSpace n)⟫_ℝ • (ν x : AmbientSpace n)) -
    ⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ • (ν x : AmbientSpace n)

/-- Unfolding lemma for `mirrorNormalVec`. -/
theorem mirrorNormalVec_def (φ : N → AmbientSpace n) (ν : N → UnitSphere n)
    (Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)) (P : AmbientSpace n) (x : N) :
    mirrorNormalVec φ ν Ω P x =
      cotangentToAmbient (Ω x).proj (Ω x).2 -
        (P - ⟪P, (ν x : AmbientSpace n)⟫_ℝ • (ν x : AmbientSpace n)) -
        ⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ • (ν x : AmbientSpace n) :=
  rfl

/-- The inner product of `mirrorNormalVec` with `ν x` equals `-⟪φ x - P, ν x⟫`. -/
theorem mirrorNormalVec_inner_normal {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)} {P : AmbientSpace n} {x : N}
    (hproj : (Ω x).proj = ν x) :
    ⟪mirrorNormalVec φ ν Ω P x, (ν x : AmbientSpace n)⟫_ℝ =
      -⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ := by
  rw [mirrorNormalVec_def, inner_sub_left, inner_sub_left]
  have h1 : ⟪cotangentToAmbient (Ω x).proj (Ω x).2, (ν x : AmbientSpace n)⟫_ℝ = 0 := by
    rw [← hproj]
    exact cotangentToAmbient_orthogonal (Ω x).proj (Ω x).2
  have h2 : ⟪P - ⟪P, (ν x : AmbientSpace n)⟫_ℝ • (ν x : AmbientSpace n),
      (ν x : AmbientSpace n)⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, unitSphere_inner_self, mul_one, sub_self]
  have h3 : ⟪⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ • (ν x : AmbientSpace n),
      (ν x : AmbientSpace n)⟫_ℝ = ⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ := by
    rw [real_inner_smul_left, unitSphere_inner_self, mul_one]
  rw [h1, h2, h3, sub_zero, zero_sub]

/-- `mirrorNormalVec` is nonzero on `mirrorDomain φ ν P` whenever `(Ω x).proj = ν x`. -/
theorem mirrorNormalVec_ne_zero {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)} {P : AmbientSpace n} {x : N}
    (hproj : (Ω x).proj = ν x) (hx : x ∈ mirrorDomain φ ν P) :
    mirrorNormalVec φ ν Ω P x ≠ 0 := by
  intro h0
  have h := mirrorNormalVec_inner_normal hproj (φ := φ) (P := P)
  rw [h0, inner_zero_left, eq_comm, neg_eq_zero] at h
  exact (mem_mirrorDomain_iff.mp hx) h

/-- Smoothness of `mirrorNormalVec` when `Ω`, `ν`, and `supportFn φ ν` are smooth. -/
theorem contMDiff_mirrorNormalVec [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)} (P : AmbientSpace n)
    (hΩ : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞ Ω)
    (hγ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (supportFn φ ν))
    (hν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν) :
    ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ (mirrorNormalVec φ ν Ω P) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  have heq : mirrorNormalVec φ ν Ω P =
      fun x ↦ cotangentToAmbient (Ω x).proj (Ω x).2 -
        (P - ⟪P, (ν x : AmbientSpace n)⟫_ℝ • (ν x : AmbientSpace n)) -
        (supportFn φ ν x - ⟪P, (ν x : AmbientSpace n)⟫_ℝ) • (ν x : AmbientSpace n) := by
    funext x
    simp only [mirrorNormalVec_def, inner_sub_left, supportFn_apply]
  rw [heq]
  have hω : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞
      (fun x ↦ cotangentToAmbient (Ω x).proj (Ω x).2) :=
    (contMDiff_cotangentToAmbient n).comp hΩ
  have hcoe : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ (fun x ↦ (ν x : AmbientSpace n)) :=
    contMDiff_coe_sphere.comp hν
  have hPν : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x ↦ ⟪P, (ν x : AmbientSpace n)⟫_ℝ) :=
    (innerSL ℝ P).contDiff.contMDiff.comp hcoe
  exact (hω.sub (contMDiff_const.sub (hPν.smul hcoe))).sub ((hγ.sub hPν).smul hcoe)

/-- The normalized Gauss mapping `ν_P(x) = ‖v_P(x)‖⁻¹ • v_P(x) ∈ Sⁿ` on `mirrorDomain φ ν P`. -/
@[expose]
def mirrorGaussMap (φ : N → AmbientSpace n) (ν : N → UnitSphere n)
    (Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)) (P : AmbientSpace n)
    (hproj : ∀ x, (Ω x).proj = ν x) (x : mirrorDomain φ ν P) : UnitSphere n :=
  ⟨‖mirrorNormalVec φ ν Ω P x.1‖⁻¹ • mirrorNormalVec φ ν Ω P x.1,
    mem_sphere_zero_iff_norm.mpr
      (norm_smul_inv_norm (mirrorNormalVec_ne_zero (hproj x.1) x.2))⟩

/-- Ambient coercion of `mirrorGaussMap`. -/
@[simp]
theorem coe_mirrorGaussMap {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)} {P : AmbientSpace n}
    (hproj : ∀ x, (Ω x).proj = ν x) (x : mirrorDomain φ ν P) :
    (mirrorGaussMap φ ν Ω P hproj x : AmbientSpace n) =
      ‖mirrorNormalVec φ ν Ω P x.1‖⁻¹ • mirrorNormalVec φ ν Ω P x.1 := by
  rw [mirrorGaussMap]

/-- The anti-orthotomic mapping of `f_P` with Gauss mapping `ν_P` relative to `P`. -/
@[expose]
def antiOrthotomic {M : Type*} (fP : M → AmbientSpace n) (νP : M → UnitSphere n)
    (P : AmbientSpace n) (x : M) : AmbientSpace n :=
  fP x -
    (‖fP x - P‖ ^ 2 / (2 * ⟪fP x - P, (νP x : AmbientSpace n)⟫_ℝ)) • (νP x : AmbientSpace n)

/-- Unfolding lemma for `antiOrthotomic`. -/
theorem antiOrthotomic_def {M : Type*} (fP : M → AmbientSpace n) (νP : M → UnitSphere n)
    (P : AmbientSpace n) (x : M) :
    antiOrthotomic fP νP P x =
      fP x -
        (‖fP x - P‖ ^ 2 / (2 * ⟪fP x - P, (νP x : AmbientSpace n)⟫_ℝ)) •
          (νP x : AmbientSpace n) :=
  rfl

/-- Squared-distance identity for `antiOrthotomic`: `‖f̃_P(x) - f_P(x)‖² = ‖f̃_P(x) - P‖²`
whenever `⟪f_P(x) - P, ν_P(x)⟫ ≠ 0`. -/
theorem norm_sq_antiOrthotomic_sub_eq {M : Type*} (fP : M → AmbientSpace n)
    (νP : M → UnitSphere n) (P : AmbientSpace n) {x : M}
    (hne : ⟪fP x - P, (νP x : AmbientSpace n)⟫_ℝ ≠ 0) :
    ‖antiOrthotomic fP νP P x - fP x‖ ^ 2 = ‖antiOrthotomic fP νP P x - P‖ ^ 2 := by
  let t : ℝ := ‖fP x - P‖ ^ 2 / (2 * ⟪fP x - P, (νP x : AmbientSpace n)⟫_ℝ)
  have ht : antiOrthotomic fP νP P x = fP x - t • (νP x : AmbientSpace n) := rfl
  have h1 : ‖antiOrthotomic fP νP P x - fP x‖ ^ 2 = t ^ 2 := by
    rw [ht, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      norm_eq_of_mem_sphere (νP x), mul_one, sq_abs]
  have h2 : ‖antiOrthotomic fP νP P x - P‖ ^ 2 =
      ‖fP x - P‖ ^ 2 - 2 * t * ⟪fP x - P, (νP x : AmbientSpace n)⟫_ℝ + t ^ 2 := by
    rw [ht, sub_right_comm, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      norm_eq_of_mem_sphere (νP x), mul_one, sq_abs, real_inner_smul_right]
    ring
  rw [h1, h2]
  have hmul : 2 * t * ⟪fP x - P, (νP x : AmbientSpace n)⟫_ℝ = ‖fP x - P‖ ^ 2 := by
    simp only [t]
    field_simp [hne]
  linarith

/-- **Lemma 2.5**: on `mirrorDomain φ ν P`, the anti-orthotomic `f̃_P` equals
`cotangentToAmbient (Ω x).proj (Ω x).2 + supportFn φ ν x • ν x`, independently of `P`. -/
theorem lemma2_5_antiOrthotomic_eq {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)} (P : AmbientSpace n)
    (hproj : ∀ x, (Ω x).proj = ν x) (x : mirrorDomain φ ν P) :
    antiOrthotomic (fun y : mirrorDomain φ ν P ↦ mirrorImage φ ν P y.1)
        (mirrorGaussMap φ ν Ω P hproj) P x =
      cotangentToAmbient (Ω x.1).proj (Ω x.1).2 +
        supportFn φ ν x.1 • (ν x.1 : AmbientSpace n) := by
  let a : ℝ := ⟪φ x.1 - P, (ν x.1 : AmbientSpace n)⟫_ℝ
  have ha : a ≠ 0 := mem_mirrorDomain_iff.mp x.2
  let v := mirrorNormalVec φ ν Ω P x.1
  have hv_ne : v ≠ 0 := mirrorNormalVec_ne_zero (hproj x.1) x.2
  have hnorm_v : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  have hfP_sub : mirrorImage φ ν P x.1 - P = (2 * a) • (ν x.1 : AmbientSpace n) := by
    simp [mirrorImage_apply, a]
  have hnorm_fP : ‖mirrorImage φ ν P x.1 - P‖ ^ 2 = 4 * a ^ 2 := by
    rw [hfP_sub, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere (ν x.1), mul_one,
      sq_abs]
    ring
  have hinner_fP_νP : ⟪mirrorImage φ ν P x.1 - P,
      (mirrorGaussMap φ ν Ω P hproj x : AmbientSpace n)⟫_ℝ = -(2 * a ^ 2 * ‖v‖⁻¹) := by
    rw [hfP_sub, coe_mirrorGaussMap, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm, mirrorNormalVec_inner_normal (hproj x.1)]
    change 2 * a * (‖v‖⁻¹ * (-a)) = -(2 * a ^ 2 * ‖v‖⁻¹)
    ring
  have hcoeff : ‖mirrorImage φ ν P x.1 - P‖ ^ 2 /
      (2 * ⟪mirrorImage φ ν P x.1 - P,
        (mirrorGaussMap φ ν Ω P hproj x : AmbientSpace n)⟫_ℝ) = -‖v‖ := by
    rw [hnorm_fP, hinner_fP_νP]
    field_simp [ha, hnorm_v]
    ring
  have hanti : antiOrthotomic (fun y : mirrorDomain φ ν P ↦ mirrorImage φ ν P y.1)
      (mirrorGaussMap φ ν Ω P hproj) P x = mirrorImage φ ν P x.1 + v := by
    rw [antiOrthotomic_def, hcoeff, coe_mirrorGaussMap, neg_smul, sub_neg_eq_add,
      smul_smul, mul_inv_cancel₀ hnorm_v, one_smul]
  dsimp only [v] at hanti ⊢
  rw [hanti, mirrorImage_apply, mirrorNormalVec_def]
  have hγ_eq : supportFn φ ν x.1 = a + ⟪P, (ν x.1 : AmbientSpace n)⟫_ℝ := by
    simp only [a, inner_sub_left, supportFn_apply, sub_add_cancel]
  rw [hγ_eq, add_smul]
  change (2 * a) • (ν x.1 : AmbientSpace n) + P +
      (cotangentToAmbient (Ω x.1).proj (Ω x.1).2 -
        (P - ⟪P, (ν x.1 : AmbientSpace n)⟫_ℝ • (ν x.1 : AmbientSpace n)) -
        a • (ν x.1 : AmbientSpace n)) =
    cotangentToAmbient (Ω x.1).proj (Ω x.1).2 +
      (a • (ν x.1 : AmbientSpace n) +
        ⟪P, (ν x.1 : AmbientSpace n)⟫_ℝ • (ν x.1 : AmbientSpace n))
  rw [two_mul, add_smul]
  abel

section Lemmas2_1_to_2_5

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- **Lemma 2.1 (coordinate-free form)**: for a smooth normal map `ν : N → Sⁿ` and constant
vector `P ∈ ℝⁿ⁺¹`, `d⟪P, ν⟫_x(v) = ⟪P, dν_x(v)⟫` at every `x : N` and `v ∈ T_x N`. -/
theorem lemma2_1_deriv_inner_const {ν : N → UnitSphere n} (hν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν)
    (P : AmbientSpace n) (x : N) (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y ↦ ⟪P, (ν y : AmbientSpace n)⟫_ℝ) x v =
      ⟪P, mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  have hcoe : MDifferentiableAt (𝓡 n) 𝓘(ℝ, AmbientSpace n)
      (fun y ↦ (ν y : AmbientSpace n)) x :=
    ((contMDiff_coe_sphere.comp hν) x).mdifferentiableAt (by simp)
  exact (innerSL ℝ P).mvfderiv_comp_apply hcoe v

/-- **Lemma 2.1 (orthonormal-basis expansion)**: expanding `dν_x(v) ∈ (ℝ ∙ ν x)ᗮ` in any
orthonormal basis `b` of `(ℝ ∙ ν x)ᗮ` expresses `d⟪P, ν⟫_x(v)` as
`∑ i, ⟪P, b_i⟫ * ⟪b_i, dν_x(v)⟫`. -/
theorem lemma2_1_orthonormal_basis {ν : N → UnitSphere n} (hν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν)
    (P : AmbientSpace n) (x : N) (v : TangentSpace (𝓡 n) x)
    (b : OrthonormalBasis (Fin n) ℝ (ℝ ∙ (ν x : AmbientSpace n))ᗮ) :
    mvfderiv (𝓡 n) (fun y ↦ ⟪P, (ν y : AmbientSpace n)⟫_ℝ) x v =
      ∑ i : Fin n,
        ⟪P, (b i : AmbientSpace n)⟫_ℝ *
          ⟪(b i : AmbientSpace n),
            mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ := by
  rw [lemma2_1_deriv_inner_const hν P x v]
  have horth : mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v ∈
      (ℝ ∙ (ν x : AmbientSpace n))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact inner_normal_mvfderiv_eq_zero hν x v
  let w : (ℝ ∙ (ν x : AmbientSpace n))ᗮ :=
    ⟨mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v, horth⟩
  have hw : (w : AmbientSpace n) = ∑ i : Fin n, ⟪b i, w⟫_ℝ • (b i : AmbientSpace n) := by
    have hsum := congrArg Subtype.val (b.sum_repr' w)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using hsum.symm
  change ⟪P, (w : AmbientSpace n)⟫_ℝ =
    ∑ i : Fin n, ⟪P, (b i : AmbientSpace n)⟫_ℝ * ⟪(b i : AmbientSpace n), (w : AmbientSpace n)⟫_ℝ
  conv_lhs => rw [hw, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, Submodule.coe_inner, mul_comm]

/-- Helper computing the manifold derivative of `mirrorImage φ ν P`. -/
private theorem mvfderiv_mirrorImage_apply {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    (P : AmbientSpace n)
    (hγ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (supportFn φ ν))
    (hν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν) (x : N) (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (mirrorImage φ ν P) x v =
      (2 * mvfderiv (𝓡 n) (fun y ↦ ⟪φ y - P, (ν y : AmbientSpace n)⟫_ℝ) x v) •
          (ν x : AmbientSpace n) +
        (2 * ⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ) •
          mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  let a : N → ℝ := fun y ↦ ⟪φ y - P, (ν y : AmbientSpace n)⟫_ℝ
  have ha_eq : a = fun y ↦ supportFn φ ν y - ⟪P, (ν y : AmbientSpace n)⟫_ℝ := by
    funext y
    simp only [a, inner_sub_left, supportFn_apply]
  have hcoe : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ (fun y ↦ (ν y : AmbientSpace n)) :=
    contMDiff_coe_sphere.comp hν
  have ha_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ a := by
    rw [ha_eq]
    exact hγ.sub ((innerSL ℝ P).contDiff.contMDiff.comp hcoe)
  have h2a_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y ↦ 2 * a y) x :=
    (contMDiff_const.mul ha_smooth x).mdifferentiableAt (by simp)
  have hcoe_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, AmbientSpace n)
      (fun y ↦ (ν y : AmbientSpace n)) x :=
    (hcoe x).mdifferentiableAt (by simp)
  have hsmul_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, AmbientSpace n)
      (fun y ↦ (2 * a y) • (ν y : AmbientSpace n)) x :=
    h2a_diff.smul hcoe_diff
  have hadd : mirrorImage φ ν P =
      (fun y ↦ (2 * a y) • (ν y : AmbientSpace n)) + fun _ ↦ P := rfl
  have h1 : mvfderiv (𝓡 n) (mirrorImage φ ν P) x v =
      mvfderiv (𝓡 n) (fun y ↦ (2 * a y) • (ν y : AmbientSpace n)) x v := by
    rw [hadd, mvfderiv_add hsmul_diff (mdifferentiableAt_const (c := P)),
      mvfderiv_const, add_apply, zero_apply, add_zero]
  rw [h1]
  have hsmul_eq : (fun y ↦ (2 * a y) • (ν y : AmbientSpace n)) =
      (fun y ↦ 2 * a y) • (fun y ↦ (ν y : AmbientSpace n)) := rfl
  rw [hsmul_eq, mvfderiv_smul h2a_diff hcoe_diff, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, add_comm]
  congr 1
  change (mvfderiv (𝓡 n) ((2 : ℝ) • a) x v) • (ν x : AmbientSpace n) = _
  rw [TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]

/-- **Lemma 2.2**: if `Ω` is a creator for `hyperplaneFamily φ ν`, then `mirrorNormalVec φ ν Ω P x`
is orthogonal to `d(mirrorImage φ ν P)_x(v)` at every `x : N` and `v ∈ T_x N`. -/
theorem lemma2_2_perpendicular {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)} (hΩ : IsCreator φ ν Ω)
    (P : AmbientSpace n) (x : N) (v : TangentSpace (𝓡 n) x) :
    ⟪mirrorNormalVec φ ν Ω P x, mvfderiv (𝓡 n) (mirrorImage φ ν P) x v⟫_ℝ = 0 := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  have hamp := (isCreator_iff_ambient.mp hΩ).2.2.2.2 x v
  have hγ_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (supportFn φ ν) x :=
    (hΩ.smooth_supportFn x).mdifferentiableAt (by simp)
  have hP_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y ↦ ⟪P, (ν y : AmbientSpace n)⟫_ℝ) x :=
    ((innerSL ℝ P).contDiff.contMDiff.comp (contMDiff_coe_sphere.comp hΩ.smooth_ν)
      x).mdifferentiableAt (by simp)
  have ha_eq : (fun y ↦ ⟪φ y - P, (ν y : AmbientSpace n)⟫_ℝ) =
      supportFn φ ν - fun y ↦ ⟪P, (ν y : AmbientSpace n)⟫_ℝ := by
    funext y
    simp only [Pi.sub_apply, inner_sub_left, supportFn_apply]
  let dν_v := mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v
  have ha_deriv : mvfderiv (𝓡 n) (fun y ↦ ⟪φ y - P, (ν y : AmbientSpace n)⟫_ℝ) x v =
      ⟪cotangentToAmbient (Ω x).proj (Ω x).2 - P, dν_v⟫_ℝ := by
    rw [ha_eq, mvfderiv_sub hγ_diff hP_diff, sub_apply, hamp,
      lemma2_1_deriv_inner_const hΩ.smooth_ν P x v, inner_sub_left]
  have hdν_orth : ⟪(ν x : AmbientSpace n), dν_v⟫_ℝ = 0 :=
    inner_normal_mvfderiv_eq_zero hΩ.smooth_ν x v
  have hv_inner_dν : ⟪mirrorNormalVec φ ν Ω P x, dν_v⟫_ℝ =
      ⟪cotangentToAmbient (Ω x).proj (Ω x).2 - P, dν_v⟫_ℝ := by
    rw [mirrorNormalVec_def, inner_sub_left, inner_sub_left, real_inner_smul_left,
      hdν_orth, mul_zero, sub_zero, inner_sub_left, real_inner_smul_left, hdν_orth,
      mul_zero, sub_zero, inner_sub_left]
  rw [mvfderiv_mirrorImage_apply P hΩ.smooth_supportFn hΩ.smooth_ν x v, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, mirrorNormalVec_inner_normal (hΩ.proj_eq x),
    ha_deriv, hv_inner_dν]
  ring

/-- **Lemma 2.3**: if `Ω` is a creator for `hyperplaneFamily φ ν`, then on the open submanifold
`mirrorDomain φ ν P`, the mirror-image map `mirrorImage φ ν P` is a frontal with Gauss mapping
`mirrorGaussMap`, and `⟪ν_P x, ν x⟫ ≠ 0` everywhere on `mirrorDomain φ ν P`. -/
theorem lemma2_3_mirrorImage_frontal {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)} (hΩ : IsCreator φ ν Ω)
    (P : AmbientSpace n) :
    let U := mirrorDomainOpens φ ν P hΩ.smooth_supportFn.continuous hΩ.smooth_ν.continuous
    let νP := mirrorGaussMap φ ν Ω P hΩ.proj_eq
    IsGaussMap (fun x : U ↦ mirrorImage φ ν P x.1) νP ∧
      IsFrontal (fun x : U ↦ mirrorImage φ ν P x.1) ∧
      ∀ x : U, ⟪(νP x : AmbientSpace n), (ν x.1 : AmbientSpace n)⟫_ℝ ≠ 0 := by
  let U := mirrorDomainOpens φ ν P hΩ.smooth_supportFn.continuous hΩ.smooth_ν.continuous
  let νP : U → UnitSphere n := mirrorGaussMap φ ν Ω P hΩ.proj_eq
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  have hf_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞
      (fun x : U ↦ mirrorImage φ ν P x.1) :=
    (contMDiff_mirrorImage P hΩ.smooth_supportFn hΩ.smooth_ν).comp contMDiff_subtype_val
  have hv_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞
      (fun x : U ↦ mirrorNormalVec φ ν Ω P x.1) :=
    (contMDiff_mirrorNormalVec P hΩ.smooth_Ω hΩ.smooth_supportFn hΩ.smooth_ν).comp
      contMDiff_subtype_val
  let V : Opens (AmbientSpace n) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hνP_smooth : ContMDiff (𝓡 n) (𝓡 n) ∞ νP := by
    let g : U → V := fun x ↦
      ⟨mirrorNormalVec φ ν Ω P x.1, mirrorNormalVec_ne_zero (hΩ.proj_eq x.1) x.2⟩
    have hg : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ g :=
      (TauCeti.ContMDiff.subtypeVal_comp_iff V g).mp hv_smooth
    have hnorm : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun x : U ↦
        (⟨NormedSpace.normalize (g x : AmbientSpace n),
          mem_sphere_zero_iff_norm.2
            (NormedSpace.norm_normalize_eq_one_iff.2 (g x).2)⟩ : UnitSphere n)) :=
      TauCeti.contMDiff_normalize_sphere.comp hg
    refine hnorm.congr fun x ↦ Subtype.ext ?_
    simp only [NormedSpace.normalize, g]
    rfl
  have hgauss : IsGaussMap (fun x : U ↦ mirrorImage φ ν P x.1) νP := by
    refine ⟨hf_smooth, hνP_smooth, fun x v ↦ ?_⟩
    have hcoe_νP : (νP x : AmbientSpace n) =
        ‖mirrorNormalVec φ ν Ω P x.1‖⁻¹ • mirrorNormalVec φ ν Ω P x.1 :=
      coe_mirrorGaussMap hΩ.proj_eq ⟨x.1, x.2⟩
    rw [hcoe_νP, real_inner_smul_right]
    let vN : TangentSpace (𝓡 n) x.1 := v
    have hmv : mvfderiv (𝓡 n) (fun y : U ↦ mirrorImage φ ν P y.1) x v =
        mvfderiv (𝓡 n) (mirrorImage φ ν P) x.1 vN := by
      rw [mvfderiv_apply_eq_mfderiv_apply]
      change mfderiv (𝓡 n) 𝓘(ℝ, AmbientSpace n)
          (mirrorImage φ ν P ∘ (Subtype.val : U → N)) x v = _
      rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
      exact (mvfderiv_apply_eq_mfderiv_apply (I := 𝓡 n) (mirrorImage φ ν P) x.1 vN).symm
    rw [hmv, real_inner_comm (mirrorNormalVec φ ν Ω P x.1),
      lemma2_2_perpendicular hΩ P x.1 vN, mul_zero]
  refine ⟨hgauss, isFrontal_def.mpr ⟨νP, hgauss⟩, fun x ↦ ?_⟩
  have hcoe_νP : (νP x : AmbientSpace n) =
      ‖mirrorNormalVec φ ν Ω P x.1‖⁻¹ • mirrorNormalVec φ ν Ω P x.1 :=
    coe_mirrorGaussMap hΩ.proj_eq ⟨x.1, x.2⟩
  rw [hcoe_νP, real_inner_smul_left,
    mirrorNormalVec_inner_normal (hΩ.proj_eq x.1)]
  exact mul_ne_zero
    (inv_ne_zero (norm_ne_zero_iff.mpr (mirrorNormalVec_ne_zero (hΩ.proj_eq x.1) x.2)))
    (neg_ne_zero.mpr (mem_mirrorDomain_iff.mp x.2))

/-- **Lemma 2.4**: on the open submanifold `mirrorDomain φ ν P`, the anti-orthotomic `f̃_P` is an
envelope created by `(φ, ν)` restricted to `mirrorDomain φ ν P`, proved directly from
`‖f̃_P - f_P‖² = ‖f̃_P - P‖²` and `lemma2_2_perpendicular`. -/
theorem lemma2_4_antiOrthotomic_envelope {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)} (hΩ : IsCreator φ ν Ω)
    (P : AmbientSpace n) :
    let U := mirrorDomainOpens φ ν P hΩ.smooth_supportFn.continuous hΩ.smooth_ν.continuous
    let fTildeP := antiOrthotomic (fun y : U ↦ mirrorImage φ ν P y.1)
      (mirrorGaussMap φ ν Ω P hΩ.proj_eq) P
    IsEnvelope (fun y : U ↦ φ y.1) (fun y : U ↦ ν y.1) fTildeP := by
  let U := mirrorDomainOpens φ ν P hΩ.smooth_supportFn.continuous hΩ.smooth_ν.continuous
  let fP : U → AmbientSpace n := fun y ↦ mirrorImage φ ν P y.1
  let νP : U → UnitSphere n := mirrorGaussMap φ ν Ω P hΩ.proj_eq
  let fTildeP : U → AmbientSpace n := antiOrthotomic fP νP P
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  have hfront := lemma2_3_mirrorImage_frontal hΩ P
  have hfP_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ fP := hfront.1.smooth_f
  have hfTilde_eq (x : U) : fTildeP x = cotangentToAmbient (Ω x.1).proj (Ω x.1).2 +
      supportFn φ ν x.1 • (ν x.1 : AmbientSpace n) :=
    lemma2_5_antiOrthotomic_eq P hΩ.proj_eq x
  have hfTilde_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ fTildeP := by
    have heq : fTildeP = fun x : U ↦ cotangentToAmbient (Ω x.1).proj (Ω x.1).2 +
        supportFn φ ν x.1 • (ν x.1 : AmbientSpace n) := funext hfTilde_eq
    rw [heq]
    have hω : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞
        (fun x : U ↦ cotangentToAmbient (Ω x.1).proj (Ω x.1).2) :=
      ((contMDiff_cotangentToAmbient n).comp hΩ.smooth_Ω).comp contMDiff_subtype_val
    have hγ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x : U ↦ supportFn φ ν x.1) :=
      hΩ.smooth_supportFn.comp contMDiff_subtype_val
    have hcoe : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞
        (fun x : U ↦ (ν x.1 : AmbientSpace n)) :=
      (contMDiff_coe_sphere.comp hΩ.smooth_ν).comp contMDiff_subtype_val
    exact hω.add (hγ.smul hcoe)
  have hinner_ne (x : U) : ⟪fP x - P, (νP x : AmbientSpace n)⟫_ℝ ≠ 0 := by
    have hfP_sub : fP x - P = (2 * ⟪φ x.1 - P, (ν x.1 : AmbientSpace n)⟫_ℝ) •
        (ν x.1 : AmbientSpace n) := by
      simp [fP, mirrorImage_apply]
    rw [hfP_sub, real_inner_smul_left,
      real_inner_comm (νP x : AmbientSpace n) (ν x.1 : AmbientSpace n)]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (mem_mirrorDomain_iff.mp x.2)) (hfront.2.2 x)
  have hsq_eq : (fun y : U ↦ ‖fTildeP y - fP y‖ ^ 2) = fun y : U ↦ ‖fTildeP y - P‖ ^ 2 :=
    funext fun y ↦ norm_sq_antiOrthotomic_sub_eq fP νP P (hinner_ne y)
  refine ⟨fun x ↦ ?_, hfTilde_smooth, hΩ.smooth_ν.comp contMDiff_subtype_val, fun x w ↦ ?_⟩
  · have hsq := congrFun hsq_eq x
    have hdiff_sq : ‖fTildeP x - fP x‖ ^ 2 - ‖fTildeP x - P‖ ^ 2 =
        ⟪P - fP x, (2 : ℝ) • fTildeP x - fP x - P⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [two_smul, inner_sub_left, inner_sub_right, inner_add_right]
      rw [real_inner_comm (fP x) (fTildeP x), real_inner_comm P (fTildeP x),
        real_inner_comm P (fP x)]
      ring
    have hfP_sub : P - fP x = (-2 * ⟪φ x.1 - P, (ν x.1 : AmbientSpace n)⟫_ℝ) •
        (ν x.1 : AmbientSpace n) := by
      simp [fP, mirrorImage_apply, neg_mul]
    have hmid : (2 : ℝ) • fTildeP x - fP x - P =
        (2 : ℝ) • (fTildeP x - φ x.1) + (2 : ℝ) • (φ x.1 - P) -
          (2 * ⟪φ x.1 - P, (ν x.1 : AmbientSpace n)⟫_ℝ) • (ν x.1 : AmbientSpace n) := by
      simp only [fP, mirrorImage_apply]
      module
    have hzero : ⟪P - fP x, (2 : ℝ) • fTildeP x - fP x - P⟫_ℝ = 0 := by linarith
    rw [hfP_sub, real_inner_smul_left, hmid, inner_sub_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      unitSphere_inner_self, mul_one] at hzero
    have ha : ⟪φ x.1 - P, (ν x.1 : AmbientSpace n)⟫_ℝ ≠ 0 := mem_mirrorDomain_iff.mp x.2
    rw [real_inner_comm (fTildeP x - φ x.1) (ν x.1 : AmbientSpace n),
      real_inner_comm (φ x.1 - P) (ν x.1 : AmbientSpace n)] at hzero
    have hmul0 : -4 * ⟪φ x.1 - P, (ν x.1 : AmbientSpace n)⟫_ℝ *
        ⟪fTildeP x - φ x.1, (ν x.1 : AmbientSpace n)⟫_ℝ = 0 := by linarith
    have hmem : ⟪fTildeP x - φ x.1, (ν x.1 : AmbientSpace n)⟫_ℝ = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero (by norm_num) ha)
    exact mem_hyperplane_iff.mpr hmem
  · have hd_sq := congrArg (fun ξ : U → ℝ ↦ mvfderiv (𝓡 n) ξ x w) hsq_eq
    have hfTilde_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, AmbientSpace n) fTildeP x :=
      (hfTilde_smooth x).mdifferentiableAt (by simp)
    have hfP_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, AmbientSpace n) fP x :=
      (hfP_smooth x).mdifferentiableAt (by simp)
    have hlhs : mvfderiv (𝓡 n) (fun y : U ↦ ‖fTildeP y - fP y‖ ^ 2) x w =
        2 * ⟪fTildeP x - fP x, mvfderiv (𝓡 n) fTildeP x w - mvfderiv (𝓡 n) fP x w⟫_ℝ := by
      have heq : (fun y : U ↦ ‖fTildeP y - fP y‖ ^ 2) =
          fun y : U ↦ ⟪fTildeP y - fP y, fTildeP y - fP y⟫_ℝ :=
        funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
      have hdiff1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, AmbientSpace n)
          (fun y : U ↦ fTildeP y - fP y) x := hfTilde_diff.sub hfP_diff
      have hsub_eq : (fun y : U ↦ fTildeP y - fP y) = fTildeP - fP := rfl
      rw [heq, TauCeti.mvfderiv_inner_apply hdiff1 hdiff1, hsub_eq,
        mvfderiv_sub hfTilde_diff hfP_diff, sub_apply, real_inner_comm]
      ring
    have hrhs : mvfderiv (𝓡 n) (fun y : U ↦ ‖fTildeP y - P‖ ^ 2) x w =
        2 * ⟪fTildeP x - P, mvfderiv (𝓡 n) fTildeP x w⟫_ℝ := by
      have heq : (fun y : U ↦ ‖fTildeP y - P‖ ^ 2) =
          fun y : U ↦ ⟪fTildeP y - P, fTildeP y - P⟫_ℝ :=
        funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
      have hdiff2 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, AmbientSpace n)
          (fun y : U ↦ fTildeP y - P) x := hfTilde_diff.sub mdifferentiableAt_const
      have hsub_eq : (fun y : U ↦ fTildeP y - P) = fTildeP - fun _ ↦ P := rfl
      rw [heq, TauCeti.mvfderiv_inner_apply hdiff2 hdiff2,
        hsub_eq, mvfderiv_sub hfTilde_diff mdifferentiableAt_const, mvfderiv_const,
        sub_apply, zero_apply, sub_zero, real_inner_comm]
      ring
    rw [hlhs, hrhs] at hd_sq
    have hperp : ⟪fTildeP x - fP x, mvfderiv (𝓡 n) fP x w⟫_ℝ = 0 := by
      have hdiff : fTildeP x - fP x =
          (-(‖fP x - P‖ ^ 2 / (2 * ⟪fP x - P, (νP x : AmbientSpace n)⟫_ℝ))) •
            (νP x : AmbientSpace n) := by
        simp [fTildeP, antiOrthotomic_def, neg_smul]
      have horth_w : ⟪(νP x : AmbientSpace n), mvfderiv (𝓡 n) fP x w⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hfront.1.orthogonal x w
      rw [hdiff, real_inner_smul_left, horth_w, mul_zero]
    have hsub_inner : ⟪(fTildeP x - P) - (fTildeP x - fP x), mvfderiv (𝓡 n) fTildeP x w⟫_ℝ = 0 := by
      rw [inner_sub_left]
      rw [inner_sub_right, hperp, sub_zero] at hd_sq
      linarith
    have hfp : (fTildeP x - P) - (fTildeP x - fP x) =
        (2 * ⟪φ x.1 - P, (ν x.1 : AmbientSpace n)⟫_ℝ) • (ν x.1 : AmbientSpace n) := by
      simp [fP, mirrorImage_apply]
    rw [hfp, real_inner_smul_left] at hsub_inner
    have hne : 2 * ⟪φ x.1 - P, (ν x.1 : AmbientSpace n)⟫_ℝ ≠ 0 :=
      mul_ne_zero two_ne_zero (mem_mirrorDomain_iff.mp x.2)
    rw [real_inner_comm]
    exact (mul_eq_zero.mp hsub_inner).resolve_left hne

end Lemmas2_1_to_2_5

end MirrorImage

/-! ### Section 2.1.2: Orthotomic, pedal mapping, and Lemmas 2.6–2.10 -/

section OrthotomicPedal

variable {n : ℕ} {N : Type*}

/-- The candidate creator vector field `ω_f(x) = f x - supportFn φ ν x • ν x` associated with an
envelope `f` of `hyperplaneFamily φ ν`. -/
@[expose]
def creatorVecOfEnvelope (φ : N → AmbientSpace n) (ν : N → UnitSphere n)
    (f : N → AmbientSpace n) (x : N) : AmbientSpace n :=
  f x - supportFn φ ν x • (ν x : AmbientSpace n)

/-- Unfolding lemma for `creatorVecOfEnvelope`. -/
theorem creatorVecOfEnvelope_def (φ : N → AmbientSpace n) (ν : N → UnitSphere n)
    (f : N → AmbientSpace n) (x : N) :
    creatorVecOfEnvelope φ ν f x = f x - supportFn φ ν x • (ν x : AmbientSpace n) :=
  rfl

/-- The pedal mapping `g_P(x) = ⟪φ x - P, ν x⟫ • ν x + P` of `hyperplaneFamily φ ν` relative to
a reference point `P`. -/
@[expose]
def pedalMap (φ : N → AmbientSpace n) (ν : N → UnitSphere n) (P : AmbientSpace n)
    (x : N) : AmbientSpace n :=
  ⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ • (ν x : AmbientSpace n) + P

/-- Unfolding lemma for `pedalMap`. -/
theorem pedalMap_def (φ : N → AmbientSpace n) (ν : N → UnitSphere n) (P : AmbientSpace n)
    (x : N) :
    pedalMap φ ν P x = ⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ • (ν x : AmbientSpace n) + P :=
  rfl

/-- **Lemma 2.6**: for any envelope `f` of `hyperplaneFamily φ ν`, `creatorVecOfEnvelope φ ν f x`
is orthogonal to `ν x`. -/
theorem lemma2_6_creatorVec_orthogonal [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n} {f : N → AmbientSpace n}
    (hf : IsEnvelope φ ν f) (x : N) :
    ⟪creatorVecOfEnvelope φ ν f x, (ν x : AmbientSpace n)⟫_ℝ = 0 := by
  rw [creatorVecOfEnvelope_def, inner_sub_left, real_inner_smul_left, unitSphere_inner_self,
    mul_one, hf.inner_eq_supportFn x, sub_self]

/-- **Lemma 2.8**: for any envelope `f` of `hyperplaneFamily φ ν`, `f x - g_P x` is orthogonal to
`g_P x - f_P x`. -/
theorem lemma2_8_pedal_perpendicular [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n} {f : N → AmbientSpace n}
    (hf : IsEnvelope φ ν f) (P : AmbientSpace n) (x : N) :
    ⟪f x - pedalMap φ ν P x, pedalMap φ ν P x - mirrorImage φ ν P x⟫_ℝ = 0 := by
  have h1 : pedalMap φ ν P x - mirrorImage φ ν P x =
      (-⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ) • (ν x : AmbientSpace n) := by
    simp only [pedalMap_def, mirrorImage_apply, neg_smul]
    rw [two_mul, add_smul]
    abel
  have h2 : ⟪f x - pedalMap φ ν P x, (ν x : AmbientSpace n)⟫_ℝ = 0 := by
    rw [pedalMap_def, inner_sub_left, inner_add_left, real_inner_smul_left,
      unitSphere_inner_self, mul_one, inner_sub_left, hf.inner_eq_supportFn x,
      supportFn_apply]
    ring
  rw [h1, real_inner_smul_right, h2, mul_zero]

/-- **Lemma 2.9**: decomposition of `f x - pedalMap φ ν P x` as
`creatorVecOfEnvelope φ ν f x - (P - ⟪P, ν x⟫ • ν x)`. -/
theorem lemma2_9_pedal_decomposition (φ : N → AmbientSpace n) (ν : N → UnitSphere n)
    (f : N → AmbientSpace n) (P : AmbientSpace n) (x : N) :
    f x - pedalMap φ ν P x =
      creatorVecOfEnvelope φ ν f x -
        (P - ⟪P, (ν x : AmbientSpace n)⟫_ℝ • (ν x : AmbientSpace n)) := by
  rw [pedalMap_def, creatorVecOfEnvelope_def, inner_sub_left, supportFn_apply, sub_smul]
  abel

section Lemmas2_7_and_2_10

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- **Lemma 2.7**: for any envelope `f` of `hyperplaneFamily φ ν`, `f x - mirrorImage φ ν P x` is
orthogonal to `d(mirrorImage φ ν P)_x(v)` at every `x : N` and `v ∈ T_x N`. -/
theorem lemma2_7_orthotomic_perpendicular {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {f : N → AmbientSpace n} (hf : IsEnvelope φ ν f) (P : AmbientSpace n)
    (x : N) (v : TangentSpace (𝓡 n) x) :
    ⟪f x - mirrorImage φ ν P x, mvfderiv (𝓡 n) (mirrorImage φ ν P) x v⟫_ℝ = 0 := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  have ha_eq : (fun y ↦ ⟪φ y - P, (ν y : AmbientSpace n)⟫_ℝ) =
      fun y ↦ ⟪f y - P, (ν y : AmbientSpace n)⟫_ℝ := by
    funext y
    rw [inner_sub_left, inner_sub_left, hf.inner_eq_supportFn y, supportFn_apply]
  have hf_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, AmbientSpace n) (fun y ↦ f y - P) x :=
    ((hf.smooth_f x).mdifferentiableAt (by simp)).sub mdifferentiableAt_const
  have hcoe_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, AmbientSpace n)
      (fun y ↦ (ν y : AmbientSpace n)) x :=
    ((contMDiff_coe_sphere.comp hf.smooth_ν) x).mdifferentiableAt (by simp)
  let dν_v := mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v
  have ha_deriv : mvfderiv (𝓡 n) (fun y ↦ ⟪φ y - P, (ν y : AmbientSpace n)⟫_ℝ) x v =
      ⟪f x - P, dν_v⟫_ℝ := by
    have hf_sub : (fun y ↦ f y - P) = f - fun _ ↦ P := rfl
    rw [ha_eq, TauCeti.mvfderiv_inner_apply hf_diff hcoe_diff v, hf_sub,
      mvfderiv_sub ((hf.smooth_f x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const, sub_apply, zero_apply, sub_zero,
      hf.isGaussMap.orthogonal x v, zero_add]
  have hdν_orth : ⟪(ν x : AmbientSpace n), dν_v⟫_ℝ = 0 :=
    inner_normal_mvfderiv_eq_zero hf.smooth_ν x v
  have hdiff_inner_ν : ⟪f x - mirrorImage φ ν P x, (ν x : AmbientSpace n)⟫_ℝ =
      -⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ := by
    simp only [mirrorImage_apply, inner_sub_left, inner_add_left, real_inner_smul_left,
      unitSphere_inner_self, mul_one, hf.inner_eq_supportFn x, supportFn_apply]
    ring
  have hdiff_inner_dν : ⟪f x - mirrorImage φ ν P x, dν_v⟫_ℝ = ⟪f x - P, dν_v⟫_ℝ := by
    rw [mirrorImage_apply, sub_add_eq_sub_sub, sub_right_comm, inner_sub_left,
      real_inner_smul_left, hdν_orth, mul_zero, sub_zero]
  rw [mvfderiv_mirrorImage_apply P hf.smooth_supportFn hf.smooth_ν x v, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, ha_deriv, hdiff_inner_ν, hdiff_inner_dν]
  ring

/-- **Lemma 2.10**: for any envelope `f` of `hyperplaneFamily φ ν`, the canonical section
`Ω_f x = TotalSpace.mk' _ (ν x) (ambientToCotangent (ν x) (creatorVecOfEnvelope φ ν f x))` is a
creator for `hyperplaneFamily φ ν`. -/
theorem lemma2_10_isCreator {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {f : N → AmbientSpace n} (hf : IsEnvelope φ ν f) :
    IsCreator φ ν (fun x ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (ν x)
        (ambientToCotangent (ν x) (creatorVecOfEnvelope φ ν f x))) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  let ωv := creatorVecOfEnvelope φ ν f
  have hωv_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ ωv :=
    hf.smooth_f.sub (hf.smooth_supportFn.smul (contMDiff_coe_sphere.comp hf.smooth_ν))
  have hΩ_smooth : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun x ↦ (TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (ν x)
        (ambientToCotangent (ν x) (ωv x)) :
          TauCeti.CotangentBundle (𝓡 n) (UnitSphere n))) :=
    (contMDiff_ambientToCotangent n).comp (hf.smooth_ν.prodMk hωv_smooth)
  refine isCreator_iff_ambient.mpr ⟨hΩ_smooth, hf.smooth_ν, hf.smooth_supportFn, fun _ ↦ rfl,
    fun x v ↦ ?_⟩
  change mvfderiv (𝓡 n) (supportFn φ ν) x v =
    ⟪cotangentToAmbient (ν x) (ambientToCotangent (ν x) (ωv x)),
      mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ
  rw [cotangentToAmbient_ambientToCotangent (lemma2_6_creatorVec_orthogonal hf x)]
  obtain ⟨P, hP⟩ := exists_point_not_mem_hyperplane φ ν x
  have hx_dom : x ∈ mirrorDomain φ ν P := by rwa [mirrorDomain_def]
  have ha : ⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ ≠ 0 := mem_mirrorDomain_iff.mp hx_dom
  have h7 := lemma2_7_orthotomic_perpendicular hf P x v
  have hdecomp : f x - mirrorImage φ ν P x =
      ωv x - P + (⟪P, (ν x : AmbientSpace n)⟫_ℝ - ⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ) •
        (ν x : AmbientSpace n) := by
    have h9 := lemma2_9_pedal_decomposition φ ν f P x
    have hsplit : f x - mirrorImage φ ν P x =
        (f x - pedalMap φ ν P x) + (pedalMap φ ν P x - mirrorImage φ ν P x) := by abel
    have hpm : pedalMap φ ν P x - mirrorImage φ ν P x =
        (-⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ) • (ν x : AmbientSpace n) := by
      simp only [pedalMap_def, mirrorImage_apply, neg_smul]
      rw [two_mul, add_smul]
      abel
    rw [hsplit, h9, hpm, neg_smul, sub_smul]
    abel
  let dν_v := mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v
  have hdν_orth : ⟪(ν x : AmbientSpace n), dν_v⟫_ℝ = 0 :=
    inner_normal_mvfderiv_eq_zero hf.smooth_ν x v
  have hleft_ν : ⟪f x - mirrorImage φ ν P x, (ν x : AmbientSpace n)⟫_ℝ =
      -⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ := by
    rw [hdecomp, inner_add_left, inner_sub_left, lemma2_6_creatorVec_orthogonal hf x,
      zero_sub, real_inner_smul_left, unitSphere_inner_self, mul_one]
    ring
  have hleft_dν : ⟪f x - mirrorImage φ ν P x, dν_v⟫_ℝ = ⟪ωv x - P, dν_v⟫_ℝ := by
    rw [hdecomp, inner_add_left, real_inner_smul_left, hdν_orth, mul_zero, add_zero]
  rw [mvfderiv_mirrorImage_apply P hf.smooth_supportFn hf.smooth_ν x v, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, hleft_ν, hleft_dν] at h7
  have hcalc : 2 * ⟪φ x - P, (ν x : AmbientSpace n)⟫_ℝ *
      (⟪ωv x - P, dν_v⟫_ℝ -
        mvfderiv (𝓡 n) (fun y ↦ ⟪φ y - P, (ν y : AmbientSpace n)⟫_ℝ) x v) = 0 := by
    linarith
  have ha_deriv : mvfderiv (𝓡 n) (fun y ↦ ⟪φ y - P, (ν y : AmbientSpace n)⟫_ℝ) x v =
      ⟪ωv x - P, dν_v⟫_ℝ := by
    have hsub := (mul_eq_zero.mp hcalc).resolve_left (mul_ne_zero two_ne_zero ha)
    linarith
  have hγ_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (supportFn φ ν) x :=
    (hf.smooth_supportFn x).mdifferentiableAt (by simp)
  have hP_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y ↦ ⟪P, (ν y : AmbientSpace n)⟫_ℝ) x :=
    ((innerSL ℝ P).contDiff.contMDiff.comp (contMDiff_coe_sphere.comp hf.smooth_ν)
      x).mdifferentiableAt (by simp)
  have ha_eq : (fun y ↦ ⟪φ y - P, (ν y : AmbientSpace n)⟫_ℝ) =
      supportFn φ ν - fun y ↦ ⟪P, (ν y : AmbientSpace n)⟫_ℝ := by
    funext y
    simp only [Pi.sub_apply, inner_sub_left, supportFn_apply]
  rw [ha_eq, mvfderiv_sub hγ_diff hP_diff, sub_apply,
    lemma2_1_deriv_inner_const hf.smooth_ν P x v, inner_sub_left] at ha_deriv
  linarith

end Lemmas2_7_and_2_10

end OrthotomicPedal

/-! ### Theorem 1 (1) and Theorem 1 (2) -/

section Theorem1

variable {n : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- **Theorem 1 (1), "if" part**: any creator `Ω` for `hyperplaneFamily φ ν` constructs an envelope
`f x = cotangentToAmbient (Ω x).proj (Ω x).2 + supportFn φ ν x • ν x`. -/
theorem IsCreator.envelope_isEnvelope {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)} (hΩ : IsCreator φ ν Ω) :
    IsEnvelope φ ν (fun x ↦ cotangentToAmbient (Ω x).proj (Ω x).2 +
      supportFn φ ν x • (ν x : AmbientSpace n)) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  let f : N → AmbientSpace n :=
    fun x ↦ cotangentToAmbient (Ω x).proj (Ω x).2 + supportFn φ ν x • (ν x : AmbientSpace n)
  have hf_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ f :=
    ((contMDiff_cotangentToAmbient n).comp hΩ.smooth_Ω).add
      (hΩ.smooth_supportFn.smul (contMDiff_coe_sphere.comp hΩ.smooth_ν))
  refine ⟨fun x ↦ ?_, hf_smooth, hΩ.smooth_ν, fun x v ↦ ?_⟩
  · rw [mem_hyperplane_iff, add_sub_assoc, inner_add_left,
      show ⟪cotangentToAmbient (Ω x).proj (Ω x).2, (ν x : AmbientSpace n)⟫_ℝ = 0 from by
        rw [← hΩ.proj_eq x]; exact cotangentToAmbient_orthogonal (Ω x).proj (Ω x).2,
      zero_add, inner_sub_left, real_inner_smul_left, unitSphere_inner_self, mul_one,
      supportFn_apply, sub_self]
  · obtain ⟨P, hP⟩ := exists_point_not_mem_hyperplane φ ν x
    let U := mirrorDomainOpens φ ν P hΩ.smooth_supportFn.continuous hΩ.smooth_ν.continuous
    let xU : U := ⟨x, by change x ∈ mirrorDomain φ ν P; rwa [mirrorDomain_def]⟩
    let vU : TangentSpace (𝓡 n) xU := v
    have henv := lemma2_4_antiOrthotomic_envelope hΩ P
    have heq : (antiOrthotomic (fun y : U ↦ mirrorImage φ ν P y.1)
        (mirrorGaussMap φ ν Ω P hΩ.proj_eq) P) = f ∘ (Subtype.val : U → N) := by
      funext y
      exact lemma2_5_antiOrthotomic_eq P hΩ.proj_eq y
    have hcomp : mvfderiv (𝓡 n) (f ∘ (Subtype.val : U → N)) xU vU =
        mvfderiv (𝓡 n) f x v := by
      rw [mvfderiv_apply_eq_mfderiv_apply]
      change mfderiv (𝓡 n) 𝓘(ℝ, AmbientSpace n) (f ∘ (Subtype.val : U → N)) xU vU = _
      rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
      exact (mvfderiv_apply_eq_mfderiv_apply (I := 𝓡 n) f x v).symm
    have horth := henv.isGaussMap.orthogonal xU vU
    rw [heq, hcomp] at horth
    exact horth

/-- **Theorem 1 (1)**: a hyperplane family `hyperplaneFamily φ ν` creates an envelope if and only
if it is creative. -/
theorem theorem1_part1 {φ : N → AmbientSpace n} {ν : N → UnitSphere n} :
    CreatesEnvelope φ ν ↔ IsCreative φ ν := by
  rw [createsEnvelope_def, isCreative_def]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, lemma2_10_isCreator hf⟩
  · rintro ⟨Ω, hΩ⟩
    exact ⟨_, hΩ.envelope_isEnvelope⟩

/-- **Theorem 1 (2)**: every envelope `f` created by `hyperplaneFamily φ ν` admits a creator `Ω`
such that `f x = cotangentToAmbient (Ω x).proj (Ω x).2 + supportFn φ ν x • ν x` for all `x`. -/
theorem theorem1_part2 {φ : N → AmbientSpace n} {ν : N → UnitSphere n} {f : N → AmbientSpace n}
    (hf : IsEnvelope φ ν f) :
    ∃ Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n),
      IsCreator φ ν Ω ∧
        ∀ x, f x = cotangentToAmbient (Ω x).proj (Ω x).2 +
          supportFn φ ν x • (ν x : AmbientSpace n) := by
  let Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n) :=
    fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (ν x)
      (ambientToCotangent (ν x) (creatorVecOfEnvelope φ ν f x))
  refine ⟨Ω, lemma2_10_isCreator hf, fun x ↦ ?_⟩
  change f x = cotangentToAmbient (ν x)
      (ambientToCotangent (ν x) (creatorVecOfEnvelope φ ν f x)) +
    supportFn φ ν x • (ν x : AmbientSpace n)
  rw [cotangentToAmbient_ambientToCotangent (lemma2_6_creatorVec_orthogonal hf x),
    creatorVecOfEnvelope_def, sub_add_cancel]

/-- For an envelope `f` and *any* creator `Ω` of `(φ, ν)`, `f x` equals
`cotangentToAmbient (Ω x).proj (Ω x).2 + supportFn φ ν x • ν x` if and only if the ambient
creator vector `creatorVecOfEnvelope φ ν f x` projects to `(Ω x).2` under `ambientToCotangent`. -/
theorem IsEnvelope.eq_creator_add_supportFn {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {f : N → AmbientSpace n} (hf : IsEnvelope φ ν f)
    {Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)} (hΩ : IsCreator φ ν Ω) (x : N) :
    f x = cotangentToAmbient (Ω x).proj (Ω x).2 + supportFn φ ν x • (ν x : AmbientSpace n) ↔
      ambientToCotangent (Ω x).proj (creatorVecOfEnvelope φ ν f x) = (Ω x).2 := by
  rw [← sub_eq_iff_eq_add, ← creatorVecOfEnvelope_def, eq_cotangentToAmbient_iff]
  have horth : ⟪creatorVecOfEnvelope φ ν f x, ((Ω x).proj : AmbientSpace n)⟫_ℝ = 0 := by
    rw [hΩ.proj_eq x]
    exact lemma2_6_creatorVec_orthogonal hf x
  constructor
  · rintro ⟨_, hpair⟩
    ext w
    rw [ambientToCotangent_apply, hpair w]
  · intro hcot
    refine ⟨horth, fun w ↦ ?_⟩
    rw [← ambientToCotangent_apply, hcot]

/-- For any envelope `f` and any creator `Ω` of `(φ, ν)`, `creatorVecOfEnvelope φ ν f x` and
`cotangentToAmbient (Ω x).proj (Ω x).2` have the exact same inner product with every directional
derivative `dν_x(v)`. -/
theorem IsEnvelope.inner_creatorVec_mvfderiv_eq {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {f : N → AmbientSpace n} (hf : IsEnvelope φ ν f)
    {Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)} (hΩ : IsCreator φ ν Ω)
    (x : N) (v : TangentSpace (𝓡 n) x) :
    ⟪creatorVecOfEnvelope φ ν f x, mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ =
      ⟪cotangentToAmbient (Ω x).proj (Ω x).2,
        mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ := by
  have h1 := (isCreator_iff_ambient.mp (lemma2_10_isCreator hf)).2.2.2.2 x v
  have h2 := (isCreator_iff_ambient.mp hΩ).2.2.2.2 x v
  change mvfderiv (𝓡 n) (supportFn φ ν) x v =
    ⟪cotangentToAmbient (ν x) (ambientToCotangent (ν x) (creatorVecOfEnvelope φ ν f x)),
      mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ at h1
  rw [cotangentToAmbient_ambientToCotangent (lemma2_6_creatorVec_orthogonal hf x)] at h1
  exact h1.symm.trans h2

private theorem ambientToCotangent_cast {X Y : UnitSphere n} (hXY : X = Y)
    (u : AmbientSpace n) (w : TangentSpace (𝓡 n) X) :
    ⟪u, mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) Y
        (tangentSpaceCast (𝓡 n) X Y w)⟫_ℝ =
      ambientToCotangent X u w := by
  subst hXY
  exact (ambientToCotangent_apply X u w).symm

private theorem inner_cotangentToAmbient_cast {X Y : UnitSphere n} (hXY : X = Y)
    (η : TangentSpace (𝓡 n) X →L[ℝ] ℝ) (w : TangentSpace (𝓡 n) X) :
    ⟪cotangentToAmbient X η, mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) Y
        (tangentSpaceCast (𝓡 n) X Y w)⟫_ℝ =
      η w := by
  subst hXY
  exact inner_cotangentToAmbient_mfderiv X η w

/-- At a regular point `x` of `ν` (where `mfderiv (𝓡 n) (𝓡 n) ν x` is surjective), every creator
`Ω` realizes `f x = cotangentToAmbient (Ω x).proj (Ω x).2 + supportFn φ ν x • ν x`. -/
theorem IsEnvelope.eq_creator_add_supportFn_of_surjective {φ : N → AmbientSpace n}
    {ν : N → UnitSphere n} {f : N → AmbientSpace n} (hf : IsEnvelope φ ν f)
    {Ω : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)} (hΩ : IsCreator φ ν Ω)
    {x : N} (hsurj : Function.Surjective (mfderiv (𝓡 n) (𝓡 n) ν x)) :
    f x = cotangentToAmbient (Ω x).proj (Ω x).2 + supportFn φ ν x • (ν x : AmbientSpace n) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  rw [hf.eq_creator_add_supportFn hΩ x]
  ext w
  have hproj : (Ω x).proj = ν x := hΩ.proj_eq x
  let w' : TangentSpace (𝓡 n) (ν x) := tangentSpaceCast (𝓡 n) (Ω x).proj (ν x) w
  obtain ⟨v, hv⟩ := hsurj w'
  have heq := hf.inner_creatorVec_mvfderiv_eq hΩ x v
  have hcomp : mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v =
      mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) (ν x) w' := by
    rw [← hv]
    exact mvfderiv_comp_apply x
      ((contMDiff_coe_sphere (n := n) (m := ∞) (ν x)).mdifferentiableAt (by simp))
      ((hf.smooth_ν x).mdifferentiableAt (by simp)) v
  rw [hcomp] at heq
  have hlhs := ambientToCotangent_cast hproj (creatorVecOfEnvelope φ ν f x) w
  have hrhs := inner_cotangentToAmbient_cast hproj (Ω x).2 w
  exact hlhs.symm.trans (heq.trans hrhs)

end Theorem1

end Papers.arxiv_2104_01574

end

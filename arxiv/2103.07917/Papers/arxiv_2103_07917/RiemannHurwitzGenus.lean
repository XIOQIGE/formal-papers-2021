module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Ding, Michael E. Zieve, "Shared
   values of meromorphic functions on a compact Riemann surface", arXiv:2103.07917 (v1),
   https://arxiv.org/abs/2103.07917, DOI: https://doi.org/10.1080/17476933.2021.1882439.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Surface.EulerGenus
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Analysis.Complex.RiemannSurface.Ramification
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

import PaperLib.Topology.Surface.SphereRecognition
import PaperLib.Topology.SurfaceMappingClass.CellularComplex
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Product
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Torus
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.Analysis.Complex.RiemannSurface.Branch.EulerCharacteristic
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.Triangulation.Puncture
import TauCeti.Topology.CWComplex.Classical.Circle

/-!
# Genus Form of Riemann--Hurwitz on Compact Connected Riemann Surfaces

This module derives the genus form of the Riemann--Hurwitz formula for finite holomorphic maps
`f : FiniteHolomorphicMap X (OnePoint ℂ)` from a compact connected Hausdorff Riemann surface
`X : Type` to the Riemann sphere `OnePoint ℂ`, and its finite-subset preimage lower bound:

`2 * (TauCeti.surfaceGenus X : ℤ) - 2 = -2 * (degree f : ℤ) + (ramificationDegree f : ℤ)`

and

`((T.ncard : ℤ) - 2) * (degree f : ℤ) - ((⇑f ⁻¹' T).ncard : ℤ) ≤`
`2 * (TauCeti.surfaceGenus X : ℤ) - 2`.

## Main declarations

- `Papers.arxiv_2103_07917.two_mul_surfaceGenus_sub_two_eq`: the genus form
  of the Riemann--Hurwitz identity for `f : FiniteHolomorphicMap X (OnePoint ℂ)`.
- `Papers.arxiv_2103_07917.ncard_sub_two_mul_degree_sub_ncard_preimage_le`:
  the finite-subset inequality `(|T| - 2) * deg f - |f⁻¹(T)| ≤ 2g - 2`.

## Source correspondence

- `main.tex` (`arXiv:2103.07917v1`, Proof of Theorem 1.2,
  lines 150–165, (2.2) and (2.3)):
  `Papers.arxiv_2103_07917.two_mul_surfaceGenus_sub_two_eq`,
  `Papers.arxiv_2103_07917.ncard_sub_two_mul_degree_sub_ncard_preimage_le`.
-/

public section

noncomputable section

open AlgebraicTopology Filter Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Papers.arxiv_2103_07917

open TauCeti.RiemannSurface TauCeti.RiemannSurface.FiniteHolomorphicMap

section GenusRiemannHurwitz

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- **Genus form of the Riemann--Hurwitz formula** for a finite holomorphic map
`f : FiniteHolomorphicMap X (OnePoint ℂ)` on a compact connected Hausdorff Riemann surface
`X : Type`: `2 * g - 2 = -2 * deg f + deg R_f`. -/
theorem two_mul_surfaceGenus_sub_two_eq (f : FiniteHolomorphicMap X (OnePoint ℂ)) :
    2 * (TauCeti.surfaceGenus X : ℤ) - 2 =
      -2 * (degree f : ℤ) + (ramificationDegree f : ℤ) := by
  have instManX : IsManifold 𝓘(ℝ, ℂ) (∞ : ℕ∞ω) X :=
    (inferInstance : IsManifold 𝓘(ℂ) 1 X).restrictScalars_of_ne_zero (∞ : ℕ∞ω) one_ne_zero
  have instCWX : TauCeti.FiniteCWType X := TauCeti.FiniteCWType.of_isManifold X 𝓘(ℝ, ℂ)
  have instManP : IsManifold 𝓘(ℝ, ℂ) (∞ : ℕ∞ω) (OnePoint ℂ) :=
    (inferInstance : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ)).restrictScalars_of_ne_zero
      (∞ : ℕ∞ω) one_ne_zero
  have instCWP : TauCeti.FiniteCWType (OnePoint ℂ) :=
    TauCeti.FiniteCWType.of_isManifold (OnePoint ℂ) 𝓘(ℝ, ℂ)
  have instManP2 : IsManifold 𝓘(ℝ, ℂ) 2 (OnePoint ℂ) :=
    (inferInstance : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ)).restrictScalars_of_ne_zero 2 (by norm_num)
  have hTri : TauCeti.IsTriangulable.{0} (OnePoint ℂ) :=
    (((AbstractSimplicialComplex.realizationStandardSuccSimplexBoundaryHomeomorphSphere 2).trans
      (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ)
        (by rw [Complex.finrank_real_complex, Fintype.card_fin])).symm).isTriangulable_iff).mp
      (AbstractSimplicialComplex.isTriangulable_realization _)
  have instCWCompl : TauCeti.FiniteCWType ↥f.branchValuesᶜ :=
    f.finite_branchValues.finiteCWType_compl_of_isTriangulable (E := ℂ)
      (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num) hTri
  have hrh := f.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree
  have hχY : TauCeti.eulerChar (OnePoint ℂ) = 2 := by
    rw [TauCeti.eulerChar_onePoint, Complex.finrank_real_complex]
    norm_num
  let oM : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) X (Fin 2) :=
    (TauCeti.complexManifoldOrientation ℂ X).reindex (finCongr (by rw [Module.finrank_self]))
  have ho : TauCeti.HomologicalOrientation X ℂ 2 :=
    oM.toHomologicalOrientation Complex.finrank_real_complex
  have hχ_even : ∃ g' : ℕ, TauCeti.eulerChar X = 2 - 2 * (g' : ℤ) := by
    rcases closed_orientable_surface_classification Complex.finrank_real_complex ⟨ho⟩ with
        ⟨⟨eS⟩⟩ | ⟨⟨eT⟩⟩ | ⟨g, hg2, ⟨eH⟩⟩
    · refine ⟨0, ?_⟩
      have hS : TauCeti.eulerChar (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 := by
        rw [TauCeti.eulerChar_sphere (n := 2) (by simp)]
        norm_num
      have := eS.eulerChar_eq.trans hS
      omega
    · refine ⟨1, ?_⟩
      have hT : TauCeti.eulerChar (Circle × Circle) = 0 := by
        rw [TauCeti.eulerChar_prod, TauCeti.eulerChar_circle, zero_mul]
      have := eT.eulerChar_eq.trans hT
      omega
    · refine ⟨g, ?_⟩
      exact eH.eulerChar_eq.trans (eulerChar_hyperbolicSurface g hg2)
  rcases hχ_even with ⟨g', hg'⟩
  have heven : Even (Module.finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) := by
    have h2 := ho.eulerChar_eq_two_sub_finrank_singularHomology_one Complex.finrank_real_complex
    exact ⟨g', by omega⟩
  have hχg := (ho.eulerChar_eq_two_sub_two_mul_surfaceGenus_iff
    Complex.finrank_real_complex).2 heven
  rw [hχY] at hrh
  omega

/-- **Finite-target Riemann--Hurwitz lower bound**: for any finite holomorphic map
`f : FiniteHolomorphicMap X (OnePoint ℂ)` and finite `T ⊆ OnePoint ℂ`,
`(|T| - 2) * deg f - |f⁻¹(T)| ≤ 2g - 2`. -/
theorem ncard_sub_two_mul_degree_sub_ncard_preimage_le
    (f : FiniteHolomorphicMap X (OnePoint ℂ)) {T : Set (OnePoint ℂ)} (hT : T.Finite) :
    ((T.ncard : ℤ) - 2) * (degree f : ℤ) - ((⇑f ⁻¹' T).ncard : ℤ) ≤
      2 * (TauCeti.surfaceGenus X : ℤ) - 2 := by
  classical
  have hrh := two_mul_surfaceGenus_sub_two_eq f
  have hpreFin : (⇑f ⁻¹' T).Finite := hT.preimage' fun y _ ↦ f.finite_fiber y
  have hcount :
      (∑ᶠ x ∈ ⇑f ⁻¹' T, (localMultiplicity (⇑f) x - 1)) ≤ ramificationDegree f := by
    rw [ramificationDegree_def, finsum_mem_eq_finite_toFinset_sum _ hpreFin,
      finsum_eq_sum_of_support_subset _
        (s := hpreFin.toFinset ∪ f.finite_support_localMultiplicity_sub_one.toFinset)
        (fun x hx ↦ Finset.mem_coe.2 (Finset.mem_union_right _
          (f.finite_support_localMultiplicity_sub_one.mem_toFinset.2 hx)))]
    exact Finset.sum_le_sum_of_subset Finset.subset_union_left
  have hfib := f.ncard_preimage_add_finsum_localMultiplicity_sub_one hT
  have hle : (T.ncard : ℤ) * (degree f : ℤ) - ((⇑f ⁻¹' T).ncard : ℤ) ≤
      (ramificationDegree f : ℤ) := by
    have hmul : (T.ncard : ℤ) * (degree f : ℤ) = ((degree f * T.ncard : ℕ) : ℤ) := by
      push_cast
      ring
    omega
  linarith

end GenusRiemannHurwitz

end Papers.arxiv_2103_07917

end

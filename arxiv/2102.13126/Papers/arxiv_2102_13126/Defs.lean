module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Hu, Thomas Machon, "Stability of
   highly-twisted Skyrmions from contact topology", arXiv:2102.13126 (v1),
   https://arxiv.org/abs/2102.13126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.CylindricalLift
public import PaperLib.Geometry.Contact.LevelSetIsotopy
public import PaperLib.Geometry.Contact.MetricDualForm
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Geometry.Euclidean.Volume.Measure

import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Core Definitions for Highly-Twisted Chiral Skyrmions and Cylindrical Contact Geometry

This module defines the shared geometric and energetic carriers for the formalization of Yichen Hu
and Thomas Machon, *"Stability of highly-twisted Skyrmions from contact topology"*
(`arXiv:2102.13126v1`), under standard Lean axioms:

- **Vertical background poles and open cylinders**: `unitVertical`, `verticalPole`,
  `openCylinder`, and the vertical identity diffeomorphism lift `planarLiftDiffeomorph`
  ($F_t(x, y, z) = (f_t(x, y), z)$).
- **Thin-film and bulk Dzyaloshinskii–Moriya energies**: `kineticDensity`, `kineticEnergy`,
  `bulkDMDensity`, `neelDMTerm`, `thinFilmDMDensity`, `dmEnergy`, and `totalSkyrmionEnergy`
  (`\eqref{eq:energy}`).
- **Isolated chiral Skyrmions and nodal curve sets**: `IsIsolatedChiralSkyrmionPole`,
  `IsIsolatedChiralSkyrmion`, `nodalZeroSet`, `skyrmionCurveSet` ($\Gamma$), and the smooth
  rational-stereographic chiral profile `stereographicBlochField` together with the explicit
  compactly supported $1\pi$ chiral Skyrmion `isolatedPiSkyrmion`.

## Main declarations

- `Papers.arxiv_2102_13126.unitVertical`, `Papers.arxiv_2102_13126.verticalPole`.
- `Papers.arxiv_2102_13126.openCylinder`, `Papers.arxiv_2102_13126.planarLiftDiffeomorph`.
- `Papers.arxiv_2102_13126.kineticDensity`, `Papers.arxiv_2102_13126.kineticEnergy`,
  `Papers.arxiv_2102_13126.bulkDMDensity`, `Papers.arxiv_2102_13126.neelDMTerm`,
  `Papers.arxiv_2102_13126.thinFilmDMDensity`, `Papers.arxiv_2102_13126.dmEnergy`,
  `Papers.arxiv_2102_13126.totalSkyrmionEnergy`.
- `Papers.arxiv_2102_13126.IsIsolatedChiralSkyrmionPole`,
  `Papers.arxiv_2102_13126.IsIsolatedChiralSkyrmion`,
  `Papers.arxiv_2102_13126.nodalZeroSet`, `Papers.arxiv_2102_13126.skyrmionCurveSet`.
- `Papers.arxiv_2102_13126.stereographicBlochField`,
  `Papers.arxiv_2102_13126.isolatedPiSkyrmion`.

## Source correspondence

Read against `main.tex` (`arXiv:2102.13126v1`):
- `main.tex:180-198`, ``: `kineticDensity`, `kineticEnergy`, `bulkDMDensity`,
  `neelDMTerm`, `thinFilmDMDensity`, `dmEnergy`, `totalSkyrmionEnergy`.
- `main.tex:204-219`, ``: `unitVertical`, `verticalPole`, `openCylinder`,
  `planarLiftDiffeomorph`, `IsIsolatedChiralSkyrmionPole`, `IsIsolatedChiralSkyrmion`.
- `main.tex:240-243`, ``: `nodalZeroSet`, `skyrmionCurveSet`,
  `stereographicBlochField`, `isolatedPiSkyrmion`.

## Formalization notes

None in this module; see `Papers/arxiv_2102_13126/README.md` (`## Formalization Notes`) for
statement discrepancies analyzed in downstream modules.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_13126

open MeasureTheory Metric Set TopologicalSpace WithLp
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### 1. Vertical poles, open cylinders, and cylindrical lifts of planar diffeomorphisms -/

/-- The upward unit vertical vector $\mathbf{e}_z = (0, 0, 1)$ in `EuclideanSpace ℝ (Fin 3)`. -/
def unitVertical : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.basisFun (Fin 3) ℝ 2

/-- Definitional unfolding of `unitVertical`. -/
theorem unitVertical_def : unitVertical = EuclideanSpace.basisFun (Fin 3) ℝ 2 := by rfl

@[simp]
theorem unitVertical_apply_zero : unitVertical 0 = 0 := by
  simp [unitVertical_def, EuclideanSpace.basisFun_apply]

@[simp]
theorem unitVertical_apply_one : unitVertical 1 = 0 := by
  simp [unitVertical_def, EuclideanSpace.basisFun_apply]

@[simp]
theorem unitVertical_apply_two : unitVertical 2 = 1 := by
  simp [unitVertical_def, EuclideanSpace.basisFun_apply]

@[simp]
theorem norm_unitVertical : ‖unitVertical‖ = 1 := by
  rw [unitVertical_def]
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2

/-- The signed vertical background vector $\sigma \mathbf{e}_z = (0, 0, \sigma)$ in
`EuclideanSpace ℝ (Fin 3)`. -/
def verticalPole (σ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  σ • unitVertical

/-- Definitional unfolding of `verticalPole`. -/
theorem verticalPole_def (σ : ℝ) : verticalPole σ = σ • unitVertical := by rfl

@[simp]
theorem verticalPole_one : verticalPole 1 = unitVertical := by
  rw [verticalPole_def, one_smul]

@[simp]
theorem verticalPole_apply_zero (σ : ℝ) : verticalPole σ 0 = 0 := by
  simp [verticalPole_def]

@[simp]
theorem verticalPole_apply_one (σ : ℝ) : verticalPole σ 1 = 0 := by
  simp [verticalPole_def]

@[simp]
theorem verticalPole_apply_two (σ : ℝ) : verticalPole σ 2 = σ := by
  simp [verticalPole_def]

/-- When $\sigma^2 = 1$, `verticalPole σ` has unit Euclidean norm. -/
theorem norm_verticalPole_of_sq_eq_one {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ‖verticalPole σ‖ = 1 := by
  rw [verticalPole_def, norm_smul, norm_unitVertical, mul_one, Real.norm_eq_abs]
  exact sq_eq_one_iff.mp hσ |>.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])

private def projFin3ToFin2CLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun x ↦ toLp 2 ![x 0, x 1]
       map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
       map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp } :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))

private lemma projFin3ToFin2CLM_apply (x : EuclideanSpace ℝ (Fin 3)) :
    projFin3ToFin2CLM x = toLp 2 ![x 0, x 1] := rfl

private def embedFin2ToFin3CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun p ↦ toLp 2 ![p 0, p 1, 0]
       map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
       map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp } :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))

private lemma embedFin2ToFin3CLM_apply (p : EuclideanSpace ℝ (Fin 2)) :
    embedFin2ToFin3CLM p = toLp 2 ![p 0, p 1, 0] := rfl

/-- The open three-dimensional cylinder $M \times \mathbb{R} \subseteq \mathbb{R}^3$ over an open
planar domain `M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))`. -/
def openCylinder (M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x | toLp 2 ![x 0, x 1] ∈ M}
  is_open' := M.isOpen.preimage projFin3ToFin2CLM.continuous

@[simp]
theorem mem_openCylinder_iff (M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ openCylinder M ↔ toLp 2 ![x 0, x 1] ∈ M := by rfl

private lemma liftPt_mem_openCylinder {M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (q : M) (z : ℝ) :
    embedFin2ToFin3CLM q.1 + z • unitVertical ∈ openCylinder M := by
  rw [mem_openCylinder_iff]
  have hq : toLp 2 ![(embedFin2ToFin3CLM q.1 + z • unitVertical) 0,
      (embedFin2ToFin3CLM q.1 + z • unitVertical) 1] = q.1 := by
    ext i; fin_cases i <;> simp [embedFin2ToFin3CLM_apply]
  exact hq.symm ▸ q.2

private def planarLiftFun {M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (g : M → M) (x : openCylinder M) : openCylinder M :=
  ⟨embedFin2ToFin3CLM (g (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)).1 +
      x.1 2 • unitVertical,
    liftPt_mem_openCylinder _ _⟩

private lemma proj_planarLiftFun {M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (g : M → M) (x : openCylinder M) :
    EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) (planarLiftFun g x) =
      g (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x) := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [planarLiftFun, embedFin2ToFin3CLM_apply]

private lemma contMDiff_planarLiftFun {M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {g : M → M}
    (hg : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ g) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (planarLiftFun g) := by
  have hproj_eq : Subtype.val ∘ EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) =
      projFin3ToFin2CLM ∘ Subtype.val := by
    ext x i; fin_cases i <;> simp [projFin3ToFin2CLM_apply]
  have hproj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M)) := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff, hproj_eq]
    exact (projFin3ToFin2CLM.contDiff.contMDiff (n := ∞)).comp contMDiff_subtype_val
  have hfst : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun x : openCylinder M ↦
        embedFin2ToFin3CLM (g (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)).1) :=
    embedFin2ToFin3CLM.contDiff.contMDiff.comp
      (contMDiff_subtype_val.comp (hg.comp hproj))
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  have hsnd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun x : openCylinder M ↦ x.1 2 • unitVertical) :=
    (p2.contDiff.contMDiff.comp contMDiff_subtype_val).smul contMDiff_const
  exact (TauCeti.ContMDiff.subtypeVal_comp_iff (openCylinder M) _).1 (hfst.add hsnd)

/-- Extending a smooth planar diffeomorphism `f : M ≃ₘ M` as the identity in the third coordinate
yields a smooth diffeomorphism `F : openCylinder M ≃ₘ openCylinder M` sending
`(x, y, z) ↦ (f(x, y)_0, f(x, y)_1, z)`. -/
def planarLiftDiffeomorph {M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (f : M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ M) :
    openCylinder M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯
      openCylinder M where
  toFun := planarLiftFun f
  invFun := planarLiftFun f.symm
  left_inv x := by
    apply Subtype.ext
    have hp := proj_planarLiftFun f x
    have hz : (planarLiftFun f x).1 2 = x.1 2 := by
      simp [planarLiftFun, embedFin2ToFin3CLM_apply]
    change embedFin2ToFin3CLM
        (f.symm (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) (planarLiftFun f x))).1 +
        (planarLiftFun f x).1 2 • unitVertical = x.1
    rw [hp, Diffeomorph.symm_apply_apply, hz]
    ext i; fin_cases i <;> simp [embedFin2ToFin3CLM_apply]
  right_inv x := by
    apply Subtype.ext
    have hp := proj_planarLiftFun f.symm x
    have hz : (planarLiftFun f.symm x).1 2 = x.1 2 := by
      simp [planarLiftFun, embedFin2ToFin3CLM_apply]
    change embedFin2ToFin3CLM
        (f (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) (planarLiftFun f.symm x))).1 +
        (planarLiftFun f.symm x).1 2 • unitVertical = x.1
    rw [hp, Diffeomorph.apply_symm_apply, hz]
    ext i; fin_cases i <;> simp [embedFin2ToFin3CLM_apply]
  contMDiff_toFun := contMDiff_planarLiftFun f.contMDiff
  contMDiff_invFun := contMDiff_planarLiftFun f.symm.contMDiff

@[simp]
theorem planarLiftDiffeomorph_coe_apply {M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (f : M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ M)
    (x : openCylinder M) :
    (planarLiftDiffeomorph f x : EuclideanSpace ℝ (Fin 3)) =
      toLp 2 ![(f (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)).1 0,
        (f (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)).1 1,
        x.1 2] := by
  change (planarLiftFun f x).1 = _
  ext i
  fin_cases i <;> simp [planarLiftFun, embedFin2ToFin3CLM_apply]

@[simp]
theorem planarLiftDiffeomorph_refl (M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) :
    planarLiftDiffeomorph (Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M ∞) =
      Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (openCylinder M) ∞ := by
  ext x : 1
  apply Subtype.ext
  rw [planarLiftDiffeomorph_coe_apply]
  ext i
  fin_cases i <;> simp

@[simp]
theorem planarLiftDiffeomorph_symm {M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (f : M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ M) :
    (planarLiftDiffeomorph f).symm = planarLiftDiffeomorph f.symm := by rfl

/-! ### 2. Kinetic and Dzyaloshinskii–Moriya energy densities and functionals -/

/-- The pointwise kinetic (Dirichlet) energy density $|\nabla \mathbf{v}(p)|^2 =
\|\partial_0 \mathbf{v}(p)\|^2 + \|\partial_1 \mathbf{v}(p)\|^2$ of a planar spin field. -/
def kineticDensity (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖EuclideanSpace.partialDeriv2 v 0 p‖ ^ 2 + ‖EuclideanSpace.partialDeriv2 v 1 p‖ ^ 2

/-- Definitional unfolding of `kineticDensity`. -/
theorem kineticDensity_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    kineticDensity v = fun p ↦
      ‖EuclideanSpace.partialDeriv2 v 0 p‖ ^ 2 + ‖EuclideanSpace.partialDeriv2 v 1 p‖ ^ 2 := by
  rfl

@[simp]
theorem kineticDensity_apply (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    kineticDensity v p =
      ‖EuclideanSpace.partialDeriv2 v 0 p‖ ^ 2 + ‖EuclideanSpace.partialDeriv2 v 1 p‖ ^ 2 := by
  rfl

/-- The integrated kinetic energy $E_{ke} = \int_M |\nabla \mathbf{v}|^2$ over a planar set `M`. -/
def kineticEnergy (M : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ p in M, kineticDensity v p

/-- Definitional unfolding of `kineticEnergy`. -/
theorem kineticEnergy_def (M : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    kineticEnergy M v = ∫ p in M, kineticDensity v p := by rfl

/-- The 3D bulk Dzyaloshinskii–Moriya twisting energy density
$e_{DM}(x) = d \, \mathbf{m}(x) \cdot (\nabla \times \mathbf{m}(x))$. -/
def bulkDMDensity (d : ℝ) (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  d * ⟪m x, EuclideanSpace.euclideanCurl m x⟫

/-- Definitional unfolding of `bulkDMDensity`. -/
theorem bulkDMDensity_def (d : ℝ) (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    bulkDMDensity d m = fun x ↦ d * ⟪m x, EuclideanSpace.euclideanCurl m x⟫ := by rfl

@[simp]
theorem bulkDMDensity_apply (d : ℝ) (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    bulkDMDensity d m x = d * ⟪m x, EuclideanSpace.euclideanCurl m x⟫ := by rfl

/-- The thin-film Néel DM density bracket
$(\mathbf{v} \cdot \nabla') v^z - v^z (\nabla' \cdot \mathbf{v})$. -/
def neelDMTerm (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (v p 0 * EuclideanSpace.partialDeriv2 v 0 p 2 +
      v p 1 * EuclideanSpace.partialDeriv2 v 1 p 2) -
    v p 2 * EuclideanSpace.planarDiv v p

/-- Definitional unfolding of `neelDMTerm`. -/
theorem neelDMTerm_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    neelDMTerm v = fun p ↦
      (v p 0 * EuclideanSpace.partialDeriv2 v 0 p 2 +
          v p 1 * EuclideanSpace.partialDeriv2 v 1 p 2) -
        v p 2 * EuclideanSpace.planarDiv v p := by rfl

@[simp]
theorem neelDMTerm_eq_neg_neelHelicity
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    neelDMTerm v p = -EuclideanSpace.neelHelicity v p := by
  change (v p 0 * EuclideanSpace.partialDeriv2 v 0 p 2 +
      v p 1 * EuclideanSpace.partialDeriv2 v 1 p 2) -
      v p 2 * EuclideanSpace.planarDiv v p = -EuclideanSpace.neelHelicity v p
  rw [EuclideanSpace.neelHelicity_apply, EuclideanSpace.planarDiv_apply]
  ring

/-- The generic thin-film Dzyaloshinskii–Moriya twisting energy density
$e_{DM}(x, y) = d_b \, \mathbf{v} \cdot (\nabla' \times \mathbf{v}) +
d_n [(\mathbf{v} \cdot \nabla') v^z - v^z (\nabla' \cdot \mathbf{v})]$. -/
def thinFilmDMDensity (d_b d_n : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  d_b * EuclideanSpace.blochHelicity v p + d_n * neelDMTerm v p

/-- Definitional unfolding of `thinFilmDMDensity`. -/
theorem thinFilmDMDensity_def (d_b d_n : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    thinFilmDMDensity d_b d_n v = fun p ↦
      d_b * EuclideanSpace.blochHelicity v p + d_n * neelDMTerm v p := by rfl

@[simp]
theorem thinFilmDMDensity_apply (d_b d_n : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    thinFilmDMDensity d_b d_n v p =
      d_b * EuclideanSpace.blochHelicity v p - d_n * EuclideanSpace.neelHelicity v p := by
  change d_b * EuclideanSpace.blochHelicity v p + d_n * neelDMTerm v p = _
  rw [neelDMTerm_eq_neg_neelHelicity]
  ring

/-- Setting $d_n = 0$ reduces `thinFilmDMDensity` to pure chiral Bloch twisting energy density. -/
theorem thinFilmDMDensity_zero_neel (d_b : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    thinFilmDMDensity d_b 0 v p = d_b * EuclideanSpace.blochHelicity v p := by
  simp

/-- The integrated thin-film DM energy $E_{DM} = \int_M e_{DM}$ over a planar set `M`. -/
def dmEnergy (M : Set (EuclideanSpace ℝ (Fin 2))) (d_b d_n : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ p in M, thinFilmDMDensity d_b d_n v p

/-- Definitional unfolding of `dmEnergy`. -/
theorem dmEnergy_def (M : Set (EuclideanSpace ℝ (Fin 2))) (d_b d_n : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    dmEnergy M d_b d_n v = ∫ p in M, thinFilmDMDensity d_b d_n v p := by rfl

/-- Total thin-film Skyrmion energy $E = k E_{ke} + E_{DM} + a E_f$. -/
def totalSkyrmionEnergy (M : Set (EuclideanSpace ℝ (Fin 2)))
    (k d_b d_n a fieldEnergy : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  k * kineticEnergy M v + dmEnergy M d_b d_n v + a * fieldEnergy

/-- Definitional unfolding of `totalSkyrmionEnergy`. -/
theorem totalSkyrmionEnergy_def (M : Set (EuclideanSpace ℝ (Fin 2)))
    (k d_b d_n a fieldEnergy : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    totalSkyrmionEnergy M k d_b d_n a fieldEnergy v =
      k * kineticEnergy M v + dmEnergy M d_b d_n v + a * fieldEnergy := by rfl

/-! ### 3. Isolated chiral Skyrmions, nodal curve sets, and canonical smooth witnesses -/

/-- An isolated chiral Skyrmion on an open planar domain `M` with interior region `S` and vertical
background sign `σ` ($\sigma^2 = 1$): `S` is relatively compact in `M` (away from $\partial M$),
`v` is smooth and unit-norm on `M`, `blochHelicity v` vanishes nowhere on `S`, and
`v = verticalPole σ` on `M \ S`. -/
def IsIsolatedChiralSkyrmionPole
    (M S : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  σ ^ 2 = 1 ∧
    closure (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ M ∧
    IsCompact (closure (S : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    ContDiffOn ℝ ∞ v M ∧
    (∀ p ∈ M, ‖v p‖ = 1) ∧
    (∀ p ∈ S, EuclideanSpace.blochHelicity v p ≠ 0) ∧
    (∀ p ∈ M, p ∉ S → v p = verticalPole σ)

@[simp]
theorem isIsolatedChiralSkyrmionPole_iff
    (M S : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    IsIsolatedChiralSkyrmionPole M S σ v ↔
      σ ^ 2 = 1 ∧
        closure (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ M ∧
        IsCompact (closure (S : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        ContDiffOn ℝ ∞ v M ∧
        (∀ p ∈ M, ‖v p‖ = 1) ∧
        (∀ p ∈ S, EuclideanSpace.blochHelicity v p ≠ 0) ∧
        (∀ p ∈ M, p ∉ S → v p = verticalPole σ) := by rfl

/-- An isolated chiral Skyrmion in an upward vertical background ($\mathbf{v} = \mathbf{e}_z$
outside `S`), corresponding to `IsIsolatedChiralSkyrmionPole M S 1 v`. -/
def IsIsolatedChiralSkyrmion
    (M S : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsIsolatedChiralSkyrmionPole M S 1 v

theorem isIsolatedChiralSkyrmion_def
    (M S : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    IsIsolatedChiralSkyrmion M S v = IsIsolatedChiralSkyrmionPole M S 1 v := by rfl

@[simp]
theorem isIsolatedChiralSkyrmion_iff
    (M S : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    IsIsolatedChiralSkyrmion M S v ↔
      closure (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ M ∧
        IsCompact (closure (S : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        ContDiffOn ℝ ∞ v M ∧
        (∀ p ∈ M, ‖v p‖ = 1) ∧
        (∀ p ∈ S, EuclideanSpace.blochHelicity v p ≠ 0) ∧
        (∀ p ∈ M, p ∉ S → v p = unitVertical) := by
  simp [isIsolatedChiralSkyrmion_def]

/-- The interior nodal set $\{p \in S \mid v_z(p) = 0\}$ of a planar spin field. -/
def nodalZeroSet (S : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ S | v p 2 = 0}

@[simp]
theorem mem_nodalZeroSet_iff (S : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ nodalZeroSet S v ↔ p ∈ S ∧ v p 2 = 0 := by rfl

/-- The full Skyrmion curve set $\Gamma = \{p \in S \mid v_z(p) = 0\} \cup \partial S$ uniting the
interior equatorial nodal curves and the Skyrmion boundary. -/
def skyrmionCurveSet (S : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  nodalZeroSet S v ∪ frontier S

@[simp]
theorem mem_skyrmionCurveSet_iff (S : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ skyrmionCurveSet S v ↔ (p ∈ S ∧ v p 2 = 0) ∨ p ∈ frontier S := by rfl

/-- The stereographic Bloch spin field associated to a radial profile `b : ℝ → ℝ` of
$s = x^2 + y^2$:
$$\mathbf{v}_b(x, y) = \frac{1}{s + b(s)^2}\bigl(2 b(s) y,\; -2 b(s) x,\; s - b(s)^2\bigr).$$ -/
def stereographicBlochField (b : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  let s := p 0 ^ 2 + p 1 ^ 2
  let d := s + b s ^ 2
  toLp 2 ![2 * b s * p 1 / d, -(2 * b s * p 0) / d, (s - b s ^ 2) / d]

/-- Definitional unfolding of `stereographicBlochField`. -/
theorem stereographicBlochField_def (b : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    stereographicBlochField b p =
      toLp 2 ![2 * b (p 0 ^ 2 + p 1 ^ 2) * p 1 / (p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2),
        -(2 * b (p 0 ^ 2 + p 1 ^ 2) * p 0) / (p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2),
        (p 0 ^ 2 + p 1 ^ 2 - b (p 0 ^ 2 + p 1 ^ 2) ^ 2) /
          (p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2)] := by rfl

@[simp]
theorem stereographicBlochField_apply_zero (b : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    stereographicBlochField b p 0 =
      2 * b (p 0 ^ 2 + p 1 ^ 2) * p 1 / (p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2) := by
  rfl

@[simp]
theorem stereographicBlochField_apply_one (b : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    stereographicBlochField b p 1 =
      -(2 * b (p 0 ^ 2 + p 1 ^ 2) * p 0) / (p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2) := by
  rfl

@[simp]
theorem stereographicBlochField_apply_two (b : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    stereographicBlochField b p 2 =
      (p 0 ^ 2 + p 1 ^ 2 - b (p 0 ^ 2 + p 1 ^ 2) ^ 2) /
        (p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2) := by
  rfl

/-- Whenever $x^2 + y^2 + b(x^2 + y^2)^2 > 0$, `stereographicBlochField b p` has unit norm. -/
theorem norm_stereographicBlochField {b : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hd : 0 < p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2) :
    ‖stereographicBlochField b p‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp only [stereographicBlochField_apply_zero, stereographicBlochField_apply_one,
    stereographicBlochField_apply_two, one_pow]
  have hne : p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2 ≠ 0 := hd.ne'
  field_simp
  ring

/-- Canonical smooth compactly supported $1\pi$ chiral Bloch Skyrmion on $\mathbb{R}^2$, equal to
`unitVertical` outside `Metric.ball 0 1` and taking $-\mathbf{e}_z$ at the origin. -/
def isolatedPiSkyrmion : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  stereographicBlochField (fun s ↦ expNegInvGlue (1 - s))

/-- Definitional unfolding of `isolatedPiSkyrmion`. -/
theorem isolatedPiSkyrmion_def :
    isolatedPiSkyrmion = stereographicBlochField (fun s ↦ expNegInvGlue (1 - s)) := by rfl

end Papers.arxiv_2102_13126

end

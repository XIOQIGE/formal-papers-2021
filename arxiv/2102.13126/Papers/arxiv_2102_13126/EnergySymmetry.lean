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

public import Papers.arxiv_2102_13126.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Dzyaloshinskii–Moriya Energy Symmetries, Cylindrical Contact Lift, and Chiral Skyrmions

This module formalizes the symmetry analysis of bulk and thin-film Dzyaloshinskii–Moriya (DM)
twisting energy densities, the cylindrical extension contact reformulation, and the concrete
rational-stereographic isolated chiral Skyrmion witness from Yichen Hu and Thomas Machon,
*"Stability of highly-twisted Skyrmions from contact topology"* (`arXiv:2102.13126v1`), under
standard Lean axioms:

- **3D bulk DM symmetries and unit-sphere counterexamples**: simultaneous $\mathrm{SO}(3)$
  invariance of `bulkDMDensity`, negation under spatial inversion for both axial
  ($\mathbf{m}_P(x) = \mathbf{m}(-x)$) and polar ($\mathbf{m}_{PT}(x) = -\mathbf{m}(-x)$) spin
  transformations, evenness under pure spin reversal $\mathbf{m} \mapsto -\mathbf{m}$, and
  explicit smooth unit-sphere-valued witnesses (`unitHelixBulkField`) demonstrating spatial
  inversion breaking, pure spin-reversal invariance, spin-only $\mathrm{SO}(3)$ non-invariance,
  and space-only $\mathrm{SO}(3)$ non-invariance.
- **Thin-film $\mathrm{SO}(2)$ invariance and Bloch–Néel quarter-turn duality**: pointwise and
  integrated simultaneous planar $\mathrm{SO}(2)$ invariance of `thinFilmDMDensity`,
  `kineticDensity`, `kineticEnergy`, `dmEnergy`, and `totalSkyrmionEnergy`, together with the
  in-plane quarter-turn spin identity exchanging Bloch and Néel DM couplings.
- **Cylindrical contact reformulation and stereographic chiral Skyrmions**: preservation of unit
  norm under `EuclideanSpace.cylindricalLift`, reduction of 3D bulk twisting density to thin-film
  Bloch twisting density, equivalence between non-vanishing twisting density on an open domain
  `S` and `IsContactForm` for the metric-dual one-form on `openCylinder S`, the exact rational
  helicity formula for `stereographicBlochField`, and
  `isIsolatedChiralSkyrmion_isolatedPiSkyrmion`.

## Main declarations

- `Papers.arxiv_2102_13126.bulkDMDensity_simultaneous_so3`,
  `Papers.arxiv_2102_13126.bulkDMDensity_simultaneous_so3_apply`.
- `Papers.arxiv_2102_13126.euclideanCurl_spatial_inversion`,
  `Papers.arxiv_2102_13126.bulkDMDensity_spatial_inversion_axial`,
  `Papers.arxiv_2102_13126.bulkDMDensity_spatial_inversion_polar`.
- `Papers.arxiv_2102_13126.bulkDMDensity_neg`,
  `Papers.arxiv_2102_13126.thinFilmDMDensity_neg`,
  `Papers.arxiv_2102_13126.zeemanVerticalCoupling_neg`.
- `Papers.arxiv_2102_13126.unitHelixBulkField`,
  `Papers.arxiv_2102_13126.exists_unitSphere_bulkDMDensity_inversion_breaking`,
  `Papers.arxiv_2102_13126.exists_unitSphere_bulkDMDensity_timeReversal_invariant`,
  `Papers.arxiv_2102_13126.exists_unitSphere_spinOnly_so3_not_invariant`,
  `Papers.arxiv_2102_13126.exists_unitSphere_spaceOnly_so3_not_invariant`.
- `Papers.arxiv_2102_13126.thinFilmDMDensity_simultaneous_so2`,
  `Papers.arxiv_2102_13126.kineticDensity_simultaneous_orthogonal`,
  `Papers.arxiv_2102_13126.kineticEnergy_simultaneous_orthogonal`,
  `Papers.arxiv_2102_13126.dmEnergy_simultaneous_so2`,
  `Papers.arxiv_2102_13126.totalSkyrmionEnergy_simultaneous_so2`,
  `Papers.arxiv_2102_13126.thinFilmDMDensity_quarterTurn`.
- `Papers.arxiv_2102_13126.norm_cylindricalLift_eq_one_iff`,
  `Papers.arxiv_2102_13126.bulkDMDensity_cylindricalLift`,
  `Papers.arxiv_2102_13126.isContactForm_cylindricalLift_iff_thinFilmDMDensity_ne_zero`.
- `Papers.arxiv_2102_13126.blochHelicity_stereographicBlochField`,
  `Papers.arxiv_2102_13126.isIsolatedChiralSkyrmion_stereographicBlochField`,
  `Papers.arxiv_2102_13126.isIsolatedChiralSkyrmion_isolatedPiSkyrmion`.

## Source correspondence

Read against `main.tex` (`arXiv:2102.13126v1`):
- `main.tex:180-196`, ``: `bulkDMDensity_simultaneous_so3`,
  `bulkDMDensity_spatial_inversion_axial`, `bulkDMDensity_spatial_inversion_polar`,
  `bulkDMDensity_neg`, `thinFilmDMDensity_neg`, `exists_unitSphere_spinOnly_so3_not_invariant`,
  `exists_unitSphere_spaceOnly_so3_not_invariant`, `thinFilmDMDensity_simultaneous_so2`,
  `kineticDensity_simultaneous_orthogonal`, `totalSkyrmionEnergy_simultaneous_so2`,
  `thinFilmDMDensity_quarterTurn`.
- `main.tex:204-212`, ``: `norm_cylindricalLift_eq_one_iff`,
  `bulkDMDensity_cylindricalLift`, `isContactForm_metricDualOneFormOn_iff_bulkDMDensity_ne_zero`,
  `isContactForm_cylindricalLift_iff_thinFilmDMDensity_ne_zero`.
- `main.tex:204-205, 240-243`, ``: `blochHelicity_stereographicBlochField`,
  `isIsolatedChiralSkyrmion_stereographicBlochField`,
  `isIsolatedChiralSkyrmion_isolatedPiSkyrmion`.

## Formalization notes

In `main.tex:188-189` (`arXiv:2102.13126v1`), the local quadratic twisting energy density
$e_{DM}(x, y, z) = d\,\mathbf{v}\cdot(\nabla\times\mathbf{v})$ is described as breaking both
time-reversal and spatial inversion symmetry. Because $e_{DM}$ is quadratic in $\mathbf{v}$, pure
spin time-reversal $\mathbf{v} \mapsto -\mathbf{v}$ actually leaves `bulkDMDensity` and
`thinFilmDMDensity` unchanged (`bulkDMDensity_neg`, `thinFilmDMDensity_neg`, and the smooth
unit-sphere counterexample `exists_unitSphere_bulkDMDensity_timeReversal_invariant`); negation
occurs under spatial inversion (`bulkDMDensity_spatial_inversion_axial`), combined space-and-spin
inversion (`bulkDMDensity_spatial_inversion_polar`), or linear Zeeman coupling
(`zeemanVerticalCoupling_neg`). See `Papers/arxiv_2102_13126/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_13126

open MeasureTheory Metric Set TopologicalSpace WithLp
open scoped ContDiff Manifold RealInnerProductSpace Topology

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

private lemma inner_fin2_eq (u v : Euc2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_fin3_eq (u v : Euc3) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma fderiv_postcomp_cle {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F ≃L[ℝ] G) (f : E → F) (x : E) :
    fderiv ℝ (fun y ↦ L (f y)) x = L.toContinuousLinearMap.comp (fderiv ℝ f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (L.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ L (f y)) x := by
      intro hdiff
      have hback : f = L.symm.toContinuousLinearMap ∘ fun y ↦ L (f y) := by
        funext y
        simp
      rw [hback] at hf
      exact hf (L.symm.toContinuousLinearMap.differentiableAt.comp x hdiff)
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hf,
      ContinuousLinearMap.comp_zero]

private lemma fderiv_precomp_cle {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : E₁ ≃L[ℝ] E₂) (f : E₂ → F) (x : E₁) :
    fderiv ℝ (fun y ↦ f (R y)) x = (fderiv ℝ f (R x)).comp R.toContinuousLinearMap := by
  by_cases hf : DifferentiableAt ℝ f (R x)
  · exact (hf.hasFDerivAt.comp x R.toContinuousLinearMap.hasFDerivAt).fderiv
  · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ f (R y)) x := by
      intro hdiff
      have hback : f = (fun y ↦ f (R y)) ∘ R.symm.toContinuousLinearMap := by
        funext z
        simp
      have hx : R.symm (R x) = x := R.symm_apply_apply x
      have hf' : DifferentiableAt ℝ f (R x) := by
        rw [hback]
        exact (hx ▸ hdiff).comp (R x) R.symm.toContinuousLinearMap.differentiableAt
      exact hf hf'
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hf,
      ContinuousLinearMap.zero_comp]

/-! ### 1. 3D bulk DM twisting energy density and symmetry analysis -/

/-- **Simultaneous $\mathrm{SO}(3)$ invariance of the 3D bulk DM twisting energy density**: for
any orientation-preserving linear isometry `T` of `EuclideanSpace ℝ (Fin 3)` (`det T = 1`),
transforming spin and spatial coordinates simultaneously preserves `bulkDMDensity`. -/
theorem bulkDMDensity_simultaneous_so3 (d : ℝ)
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hT : LinearMap.det T.toLinearMap = 1)
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    bulkDMDensity d (fun y ↦ T (m (T.symm y))) x = bulkDMDensity d m (T.symm x) := by
  rw [bulkDMDensity_apply, bulkDMDensity_apply,
    EuclideanSpace.inner_curl_simultaneous_orthogonal T hT m x]

/-- Simultaneous $\mathrm{SO}(3)$ invariance of `bulkDMDensity` evaluated at `T x`. -/
theorem bulkDMDensity_simultaneous_so3_apply (d : ℝ)
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hT : LinearMap.det T.toLinearMap = 1)
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    bulkDMDensity d (fun y ↦ T (m (T.symm y))) (T x) = bulkDMDensity d m x := by
  simpa using bulkDMDensity_simultaneous_so3 d T hT m (T x)

private lemma partialDeriv3_comp_neg (m : Euc3 → Euc3) (i : Fin 3) (x : Euc3) :
    EuclideanSpace.partialDeriv3 (fun y ↦ m (-y)) i x =
      -EuclideanSpace.partialDeriv3 m i (-x) := by
  have hf := fderiv_precomp_cle (ContinuousLinearEquiv.neg ℝ (M := Euc3)) m x
  rw [EuclideanSpace.partialDeriv3_def, EuclideanSpace.partialDeriv3_def]
  simpa using DFunLike.congr_fun hf (EuclideanSpace.basisFun (Fin 3) ℝ i)

private lemma partialDeriv3_neg (m : Euc3 → Euc3) (i : Fin 3) (x : Euc3) :
    EuclideanSpace.partialDeriv3 (-m) i x = -EuclideanSpace.partialDeriv3 m i x := by
  have hf := fderiv_postcomp_cle (ContinuousLinearEquiv.neg ℝ (M := Euc3)) m x
  rw [EuclideanSpace.partialDeriv3_def, EuclideanSpace.partialDeriv3_def]
  exact DFunLike.congr_fun hf (EuclideanSpace.basisFun (Fin 3) ℝ i)

private lemma partialDeriv2_neg (v : Euc2 → Euc3) (i : Fin 2) (p : Euc2) :
    EuclideanSpace.partialDeriv2 (-v) i p = -EuclideanSpace.partialDeriv2 v i p := by
  have hf := fderiv_postcomp_cle (ContinuousLinearEquiv.neg ℝ (M := Euc3)) v p
  rw [EuclideanSpace.partialDeriv2_def, EuclideanSpace.partialDeriv2_def]
  exact DFunLike.congr_fun hf (EuclideanSpace.basisFun (Fin 2) ℝ i)

/-- Under spatial inversion $x \mapsto -x$ of an axial spin field $\mathbf{m}_P(y) =
\mathbf{m}(-y)$, the 3D Euclidean curl negates:
$\nabla \times \mathbf{m}_P(x) = -(\nabla \times \mathbf{m})(-x)$. -/
theorem euclideanCurl_spatial_inversion
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace.euclideanCurl (fun y ↦ m (-y)) x =
      -EuclideanSpace.euclideanCurl m (-x) := by
  ext i
  fin_cases i
  · change EuclideanSpace.euclideanCurl (fun y ↦ m (-y)) x 0 =
      -(EuclideanSpace.euclideanCurl m (-x) 0)
    rw [EuclideanSpace.euclideanCurl_apply_zero, EuclideanSpace.euclideanCurl_apply_zero,
      partialDeriv3_comp_neg, partialDeriv3_comp_neg]
    simp only [PiLp.neg_apply]; ring
  · change EuclideanSpace.euclideanCurl (fun y ↦ m (-y)) x 1 =
      -(EuclideanSpace.euclideanCurl m (-x) 1)
    rw [EuclideanSpace.euclideanCurl_apply_one, EuclideanSpace.euclideanCurl_apply_one,
      partialDeriv3_comp_neg, partialDeriv3_comp_neg]
    simp only [PiLp.neg_apply]; ring
  · change EuclideanSpace.euclideanCurl (fun y ↦ m (-y)) x 2 =
      -(EuclideanSpace.euclideanCurl m (-x) 2)
    rw [EuclideanSpace.euclideanCurl_apply_two, EuclideanSpace.euclideanCurl_apply_two,
      partialDeriv3_comp_neg, partialDeriv3_comp_neg]
    simp only [PiLp.neg_apply]; ring

/-- **Spatial parity breaking (axial magnetization)**: under spatial inversion
$\mathbf{m}_P(y) = \mathbf{m}(-y)$, the 3D bulk DM twisting energy density negates. -/
theorem bulkDMDensity_spatial_inversion_axial (d : ℝ)
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    bulkDMDensity d (fun y ↦ m (-y)) x = -bulkDMDensity d m (-x) := by
  rw [bulkDMDensity_apply, bulkDMDensity_apply, euclideanCurl_spatial_inversion, inner_neg_right]
  ring

/-- Under spin negation $\mathbf{m} \mapsto -\mathbf{m}$, the 3D Euclidean curl negates. -/
theorem euclideanCurl_neg
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace.euclideanCurl (-m) x = -EuclideanSpace.euclideanCurl m x := by
  ext i
  fin_cases i
  · change EuclideanSpace.euclideanCurl (-m) x 0 = -(EuclideanSpace.euclideanCurl m x 0)
    rw [EuclideanSpace.euclideanCurl_apply_zero, EuclideanSpace.euclideanCurl_apply_zero,
      partialDeriv3_neg, partialDeriv3_neg]
    simp only [PiLp.neg_apply]; ring
  · change EuclideanSpace.euclideanCurl (-m) x 1 = -(EuclideanSpace.euclideanCurl m x 1)
    rw [EuclideanSpace.euclideanCurl_apply_one, EuclideanSpace.euclideanCurl_apply_one,
      partialDeriv3_neg, partialDeriv3_neg]
    simp only [PiLp.neg_apply]; ring
  · change EuclideanSpace.euclideanCurl (-m) x 2 = -(EuclideanSpace.euclideanCurl m x 2)
    rw [EuclideanSpace.euclideanCurl_apply_two, EuclideanSpace.euclideanCurl_apply_two,
      partialDeriv3_neg, partialDeriv3_neg]
    simp only [PiLp.neg_apply]; ring

/-- **Spin-reversal invariance of 3D bulk DM density**: because $e_{DM}$ is quadratic in
$\mathbf{m}$, pure spin negation $\mathbf{m} \mapsto -\mathbf{m}$ leaves `bulkDMDensity`
invariant everywhere. -/
theorem bulkDMDensity_neg (d : ℝ)
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    bulkDMDensity d (-m) x = bulkDMDensity d m x := by
  rw [bulkDMDensity_apply, bulkDMDensity_apply, euclideanCurl_neg, Pi.neg_apply, inner_neg_left,
    inner_neg_right, neg_neg]

/-- **Combined space-and-spin inversion ($\mathcal{P}\mathcal{T}$ / polar parity) breaking**:
under $\mathbf{m}_{PT}(y) = -\mathbf{m}(-y)$, the 3D bulk DM twisting energy density negates. -/
theorem bulkDMDensity_spatial_inversion_polar (d : ℝ)
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    bulkDMDensity d (fun y ↦ -m (-y)) x = -bulkDMDensity d m (-x) := by
  change bulkDMDensity d (-(fun y ↦ m (-y))) x = -bulkDMDensity d m (-x)
  rw [bulkDMDensity_neg, bulkDMDensity_spatial_inversion_axial]

/-- **Spin-reversal invariance of thin-film DM density**: pure spin negation
$\mathbf{v} \mapsto -\mathbf{v}$ leaves both Bloch and Néel terms of `thinFilmDMDensity`
invariant everywhere. -/
theorem thinFilmDMDensity_neg (d_b d_n : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    thinFilmDMDensity d_b d_n (-v) p = thinFilmDMDensity d_b d_n v p := by
  rw [thinFilmDMDensity_apply, thinFilmDMDensity_apply, EuclideanSpace.blochHelicity_apply,
    EuclideanSpace.blochHelicity_apply, EuclideanSpace.neelHelicity_apply,
    EuclideanSpace.neelHelicity_apply, partialDeriv2_neg, partialDeriv2_neg]
  simp only [Pi.neg_apply, PiLp.neg_apply]
  ring

/-- Unlike the quadratic DM twisting density, a linear vertical Zeeman coupling
$-h_z \langle \mathbf{v}(p), \mathbf{e}_z \rangle$ is odd under spin reversal
$\mathbf{v} \mapsto -\mathbf{v}$. -/
theorem zeemanVerticalCoupling_neg (h_z : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    -(h_z * ⟪(-v) p, unitVertical⟫) = -(-(h_z * ⟪v p, unitVertical⟫)) := by
  simp only [Pi.neg_apply, inner_neg_left]
  ring

/-- Smooth unit-sphere-valued 3D helical Beltrami magnetization field
$\mathbf{m}(x) = (0, \sin x_0, \cos x_0)$ satisfying $\nabla \times \mathbf{m} = \mathbf{m}$. -/
def unitHelixBulkField (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![0, Real.sin (x 0), Real.cos (x 0)]

/-- Definitional unfolding of `unitHelixBulkField`. -/
theorem unitHelixBulkField_def (x : EuclideanSpace ℝ (Fin 3)) :
    unitHelixBulkField x = toLp 2 ![0, Real.sin (x 0), Real.cos (x 0)] := by rfl

@[simp]
theorem unitHelixBulkField_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    unitHelixBulkField x 0 = 0 := by rfl

@[simp]
theorem unitHelixBulkField_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    unitHelixBulkField x 1 = Real.sin (x 0) := by rfl

@[simp]
theorem unitHelixBulkField_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    unitHelixBulkField x 2 = Real.cos (x 0) := by rfl

private lemma unitHelixBulkField_eq_smul_basis :
    unitHelixBulkField = fun x : Euc3 ↦
      Real.sin (x 0) • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
        Real.cos (x 0) • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  funext x
  ext i
  fin_cases i <;> simp [unitHelixBulkField_def, EuclideanSpace.basisFun_apply]

/-- `unitHelixBulkField` is $C^\infty$-smooth on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_unitHelixBulkField : ContDiff ℝ ∞ unitHelixBulkField := by
  rw [unitHelixBulkField_eq_smul_basis]
  let p0 : Euc3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact ((Real.contDiff_sin.comp p0.contDiff).smul contDiff_const).add
    ((Real.contDiff_cos.comp p0.contDiff).smul contDiff_const)

/-- `unitHelixBulkField` takes values in the unit sphere $S^2 \subseteq \mathbb{R}^3$. -/
@[simp]
theorem norm_unitHelixBulkField (x : EuclideanSpace ℝ (Fin 3)) :
    ‖unitHelixBulkField x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp [Real.sin_sq_add_cos_sq]

private lemma hasFDerivAt_unitHelixBulkField (x : Euc3) :
    HasFDerivAt unitHelixBulkField
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).smulRight
        (Real.cos (x 0) • EuclideanSpace.basisFun (Fin 3) ℝ 1 -
          Real.sin (x 0) • EuclideanSpace.basisFun (Fin 3) ℝ 2)) x := by
  rw [unitHelixBulkField_eq_smul_basis]
  let p0 : Euc3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hsin : HasFDerivAt (Real.sin ∘ p0) (Real.cos (p0 x) • p0) x :=
    HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_sin (p0 x)) p0.hasFDerivAt
  have hcos : HasFDerivAt (Real.cos ∘ p0) ((-Real.sin (p0 x)) • p0) x :=
    HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_cos (p0 x)) p0.hasFDerivAt
  have hsum := (hsin.smul_const (EuclideanSpace.basisFun (Fin 3) ℝ 1)).add
    (hcos.smul_const (EuclideanSpace.basisFun (Fin 3) ℝ 2))
  have hfn : (fun y : Euc3 ↦
      Real.sin (y 0) • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
        Real.cos (y 0) • EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      ((fun y : Euc3 ↦ (Real.sin ∘ p0) y • EuclideanSpace.basisFun (Fin 3) ℝ 1) +
        fun y : Euc3 ↦ (Real.cos ∘ p0) y • EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
    funext y
    simp [p0]
  rw [hfn]
  refine hsum.congr_fderiv ?_
  ext w i
  fin_cases i <;> simp [p0, EuclideanSpace.basisFun_apply, sub_eq_add_neg, mul_comm]

/-- `unitHelixBulkField` is a Beltrami field satisfying
$\nabla \times \mathbf{m} = \mathbf{m}$. -/
theorem euclideanCurl_unitHelixBulkField (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace.euclideanCurl unitHelixBulkField x = unitHelixBulkField x := by
  have hf := (hasFDerivAt_unitHelixBulkField x).fderiv
  ext i
  fin_cases i <;>
    simp [EuclideanSpace.euclideanCurl_apply_zero, EuclideanSpace.euclideanCurl_apply_one,
      EuclideanSpace.euclideanCurl_apply_two, EuclideanSpace.partialDeriv3_def, hf,
      EuclideanSpace.basisFun_apply]

/-- `unitHelixBulkField` has constant bulk DM twisting density `d` at every point of
$\mathbb{R}^3$. -/
theorem bulkDMDensity_unitHelixBulkField (d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    bulkDMDensity d unitHelixBulkField x = d := by
  rw [bulkDMDensity_apply, euclideanCurl_unitHelixBulkField, real_inner_self_eq_norm_sq,
    norm_unitHelixBulkField, one_pow, mul_one]

/-- **Unit-sphere spatial inversion breaking witness**: for $d \neq 0$, there exists a smooth
unit-sphere-valued field `m` whose bulk DM density at the origin changes under spatial inversion
$y \mapsto \mathbf{m}(-y)$. -/
theorem exists_unitSphere_bulkDMDensity_inversion_breaking {d : ℝ} (hd : d ≠ 0) :
    ∃ m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ m ∧ (∀ x, ‖m x‖ = 1) ∧
        bulkDMDensity d (fun y ↦ m (-y)) 0 ≠ bulkDMDensity d m 0 := by
  refine ⟨unitHelixBulkField, contDiff_unitHelixBulkField, norm_unitHelixBulkField, ?_⟩
  rw [bulkDMDensity_spatial_inversion_axial, neg_zero, bulkDMDensity_unitHelixBulkField]
  intro heq
  exact hd (by linarith)

/-- **Unit-sphere spin time-reversal invariance witness**: for $d \neq 0$, there exists a smooth
unit-sphere-valued field `m` with non-zero bulk DM density at the origin such that pure spin
negation $\mathbf{m} \mapsto -\mathbf{m}$ preserves `bulkDMDensity` everywhere. -/
theorem exists_unitSphere_bulkDMDensity_timeReversal_invariant {d : ℝ} (hd : d ≠ 0) :
    ∃ m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ m ∧ (∀ x, ‖m x‖ = 1) ∧
        bulkDMDensity d m 0 ≠ 0 ∧
        ∀ x, bulkDMDensity d (-m) x = bulkDMDensity d m x := by
  refine ⟨unitHelixBulkField, contDiff_unitHelixBulkField, norm_unitHelixBulkField, ?_,
    bulkDMDensity_neg d unitHelixBulkField⟩
  rwa [bulkDMDensity_unitHelixBulkField]

private def quarterTurnPlaneLIE : Euc2 ≃ₗᵢ[ℝ] Euc2 where
  toFun p := toLp 2 ![-(p 1), p 0]
  invFun p := toLp 2 ![p 1, -(p 0)]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
    ring

private lemma det_quarterTurnPlaneLIE :
    LinearMap.det quarterTurnPlaneLIE.toLinearMap = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hentry : ∀ i j : Fin 2,
      LinearMap.toMatrix b b quarterTurnPlaneLIE.toLinearMap i j =
        (quarterTurnPlaneLIE (EuclideanSpace.basisFun (Fin 2) ℝ j)) i := fun i j ↦ by
    simp [b, LinearMap.toMatrix_apply]
  rw [hentry, hentry, hentry, hentry]
  simp [quarterTurnPlaneLIE, EuclideanSpace.basisFun_apply]

/-- **Spin-only $\mathrm{SO}(3)$ non-invariance on unit-sphere fields**: for $d \neq 0$, rotating
only the spin vector by the $90^\circ$ $z$-axis rotation $T(u_0, u_1, u_2) = (-u_1, u_0, u_2)$
without rotating spatial coordinates changes `bulkDMDensity` of `unitHelixBulkField` from `d` to
`0` at the origin. -/
theorem exists_unitSphere_spinOnly_so3_not_invariant {d : ℝ} (hd : d ≠ 0) :
    ∃ (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      LinearMap.det T.toLinearMap = 1 ∧ ContDiff ℝ ∞ m ∧ (∀ x, ‖m x‖ = 1) ∧
        bulkDMDensity d (T ∘ m) 0 ≠ bulkDMDensity d m 0 := by
  let T : Euc3 ≃ₗᵢ[ℝ] Euc3 := EuclideanSpace.liftSO2 quarterTurnPlaneLIE
  have hT : LinearMap.det T.toLinearMap = 1 :=
    (EuclideanSpace.det_liftSO2 quarterTurnPlaneLIE).trans det_quarterTurnPlaneLIE
  refine ⟨T, unitHelixBulkField, hT, contDiff_unitHelixBulkField, norm_unitHelixBulkField, ?_⟩
  have hcomp_fderiv : fderiv ℝ (T ∘ unitHelixBulkField) 0 =
      T.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ unitHelixBulkField 0) :=
    fderiv_postcomp_cle T.toContinuousLinearEquiv unitHelixBulkField 0
  have hf0 := (hasFDerivAt_unitHelixBulkField 0).fderiv
  have hzero : bulkDMDensity d (T ∘ unitHelixBulkField) 0 = 0 := by
    rw [bulkDMDensity_apply, inner_fin3_eq, EuclideanSpace.euclideanCurl_apply_zero,
      EuclideanSpace.euclideanCurl_apply_one, EuclideanSpace.euclideanCurl_apply_two,
      EuclideanSpace.partialDeriv3_def, EuclideanSpace.partialDeriv3_def,
      EuclideanSpace.partialDeriv3_def, hcomp_fderiv, hf0]
    simp [T, quarterTurnPlaneLIE, EuclideanSpace.basisFun_apply]
  rw [hzero, bulkDMDensity_unitHelixBulkField]
  exact hd.symm

/-- **Space-only $\mathrm{SO}(3)$ non-invariance on unit-sphere fields**: for $d \neq 0$, rotating
only the spatial coordinates without rotating the spin vector fails to preserve `bulkDMDensity`
on smooth unit-sphere-valued fields. -/
theorem exists_unitSphere_spaceOnly_so3_not_invariant {d : ℝ} (hd : d ≠ 0) :
    ∃ (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      LinearMap.det T.toLinearMap = 1 ∧ ContDiff ℝ ∞ m ∧ (∀ x, ‖m x‖ = 1) ∧
        bulkDMDensity d (fun y ↦ m (T.symm y)) 0 ≠ bulkDMDensity d m 0 := by
  obtain ⟨T, m, hT, hm_smooth, hm_norm, hne⟩ := exists_unitSphere_spinOnly_so3_not_invariant hd
  have hTsymm : LinearMap.det T.symm.toLinearMap = 1 := by
    have hmul : LinearMap.det T.toLinearMap * LinearMap.det T.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hid : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id := by
        ext u; simp
      rw [hid, LinearMap.det_id]
    rwa [hT, one_mul] at hmul
  refine ⟨T.symm, m, hTsymm, hm_smooth, hm_norm, ?_⟩
  have hsim := bulkDMDensity_simultaneous_so3 d T.symm hTsymm (T ∘ m) 0
  have hfun : (fun y ↦ T.symm ((T ∘ m) (T.symm.symm y))) = fun y ↦ m (T.symm.symm y) := by
    funext y
    simp
  rw [hfun, LinearIsometryEquiv.symm_symm, map_zero] at hsim
  change bulkDMDensity d (fun y ↦ m (T y)) 0 ≠ bulkDMDensity d m 0
  rwa [hsim]

/-! ### 2. Thin-film DM density, kinetic energy, and planar $\mathrm{SO}(2)$ invariance -/

/-- **Simultaneous planar $\mathrm{SO}(2)$ invariance of `thinFilmDMDensity`**: rotating planar
coordinates and the horizontal spin components simultaneously by `T ∈ SO(2)` preserves both Bloch
and Néel thin-film DM densities. -/
theorem thinFilmDMDensity_simultaneous_so2 (d_b d_n : ℝ)
    (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hT : LinearMap.det T.toLinearMap = 1)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    thinFilmDMDensity d_b d_n (fun q ↦ EuclideanSpace.liftSO2 T (v (T.symm q))) p =
      thinFilmDMDensity d_b d_n v (T.symm p) := by
  rw [thinFilmDMDensity_apply, thinFilmDMDensity_apply,
    EuclideanSpace.blochHelicity_simultaneous_so2 T hT v p,
    EuclideanSpace.neelHelicity_simultaneous_orthogonal T v p]

/-- Simultaneous planar $\mathrm{SO}(2)$ invariance of `thinFilmDMDensity` evaluated at `T p`. -/
theorem thinFilmDMDensity_simultaneous_so2_apply (d_b d_n : ℝ)
    (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hT : LinearMap.det T.toLinearMap = 1)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    thinFilmDMDensity d_b d_n (fun q ↦ EuclideanSpace.liftSO2 T (v (T.symm q))) (T p) =
      thinFilmDMDensity d_b d_n v p := by
  simpa using thinFilmDMDensity_simultaneous_so2 d_b d_n T hT v (T p)

private lemma symm_basisFun_coord (T : Euc2 ≃ₗᵢ[ℝ] Euc2) (i j : Fin 2) :
    (T.symm (EuclideanSpace.basisFun (Fin 2) ℝ i)) j =
      (T (EuclideanSpace.basisFun (Fin 2) ℝ j)) i := by
  have h := T.inner_map_map (T.symm (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (EuclideanSpace.basisFun (Fin 2) ℝ j)
  rw [T.apply_symm_apply, inner_fin2_eq, inner_fin2_eq] at h
  fin_cases i <;> fin_cases j <;> simpa [EuclideanSpace.basisFun_apply] using h.symm

/-- **Simultaneous $\mathrm{O}(2)$ invariance of `kineticDensity`**: for any planar linear
isometry `T`, transforming planar coordinates and lifted spin components preserves the Dirichlet
kinetic energy density unconditionally. -/
theorem kineticDensity_simultaneous_orthogonal
    (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    kineticDensity (fun q ↦ EuclideanSpace.liftSO2 T (v (T.symm q))) p =
      kineticDensity v (T.symm p) := by
  let S := EuclideanSpace.liftSO2 T
  have hpd : ∀ i : Fin 2,
      EuclideanSpace.partialDeriv2 (fun q ↦ S (v (T.symm q))) i p =
        S ((T.symm (EuclideanSpace.basisFun (Fin 2) ℝ i) 0) •
            EuclideanSpace.partialDeriv2 v 0 (T.symm p) +
          (T.symm (EuclideanSpace.basisFun (Fin 2) ℝ i) 1) •
            EuclideanSpace.partialDeriv2 v 1 (T.symm p)) := fun i ↦ by
    have hf1 := DFunLike.congr_fun
      (fderiv_postcomp_cle S.toContinuousLinearEquiv (fun q ↦ v (T.symm q)) p)
      (EuclideanSpace.basisFun (Fin 2) ℝ i)
    have hf2 := DFunLike.congr_fun
      (fderiv_precomp_cle T.symm.toContinuousLinearEquiv v p)
      (EuclideanSpace.basisFun (Fin 2) ℝ i)
    rw [EuclideanSpace.partialDeriv2_def]
    change (fderiv ℝ (fun y ↦ S.toContinuousLinearEquiv (v (T.symm y))) p)
        (EuclideanSpace.basisFun (Fin 2) ℝ i) = _
    rw [hf1, ContinuousLinearMap.comp_apply]
    change S ((fderiv ℝ (fun y ↦ v (T.symm.toContinuousLinearEquiv y)) p)
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) = _
    rw [hf2, ContinuousLinearMap.comp_apply]
    change S (fderiv ℝ v (T.symm p) (T.symm (EuclideanSpace.basisFun (Fin 2) ℝ i))) = _
    rw [EuclideanSpace.fderiv_apply_fin2]
  let e0 : Euc2 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e1 : Euc2 := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let u : Euc2 := T.symm e0
  let w : Euc2 := T.symm e1
  let a : Euc3 := EuclideanSpace.partialDeriv2 v 0 (T.symm p)
  let b : Euc3 := EuclideanSpace.partialDeriv2 v 1 (T.symm p)
  have hrow0 : u 0 ^ 2 + w 0 ^ 2 = 1 := by
    rw [symm_basisFun_coord T 0 0, symm_basisFun_coord T 1 0]
    have hnorm : ‖T e0‖ ^ 2 = 1 := by
      rw [T.norm_map, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hnorm
  have hrow1 : u 1 ^ 2 + w 1 ^ 2 = 1 := by
    rw [symm_basisFun_coord T 0 1, symm_basisFun_coord T 1 1]
    have hnorm : ‖T e1‖ ^ 2 = 1 := by
      rw [T.norm_map, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 1, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hnorm
  have horth : u 0 * u 1 + w 0 * w 1 = 0 := by
    rw [symm_basisFun_coord T 0 0, symm_basisFun_coord T 1 0,
      symm_basisFun_coord T 0 1, symm_basisFun_coord T 1 1,
      ← inner_fin2_eq (T e0) (T e1), T.inner_map_map, inner_fin2_eq]
    simp [e0, e1, EuclideanSpace.basisFun_apply]
  rw [kineticDensity_apply, kineticDensity_apply, hpd 0, hpd 1, S.norm_map, S.norm_map,
    norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, RCLike.conj_to_real]
  change (u 0 ^ 2 * ‖a‖ ^ 2 + 2 * (u 0 * (u 1 * ⟪a, b⟫)) + u 1 ^ 2 * ‖b‖ ^ 2) +
      (w 0 ^ 2 * ‖a‖ ^ 2 + 2 * (w 0 * (w 1 * ⟪a, b⟫)) + w 1 ^ 2 * ‖b‖ ^ 2) =
    ‖a‖ ^ 2 + ‖b‖ ^ 2
  linear_combination ‖a‖ ^ 2 * hrow0 + ‖b‖ ^ 2 * hrow1 + 2 * ⟪a, b⟫ * horth

/-- **Integrated $\mathrm{O}(2)$ invariance of `kineticEnergy`** over the rotated planar region
`T '' M`. -/
theorem kineticEnergy_simultaneous_orthogonal
    (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (M : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    kineticEnergy (T '' M) (fun q ↦ EuclideanSpace.liftSO2 T (v (T.symm q))) =
      kineticEnergy M v := by
  rw [kineticEnergy_def, kineticEnergy_def,
    T.measurePreserving.setIntegral_image_emb T.toHomeomorph.measurableEmbedding]
  congr 1
  funext p
  rw [kineticDensity_simultaneous_orthogonal, T.symm_apply_apply]

/-- **Integrated $\mathrm{SO}(2)$ invariance of `dmEnergy`** over `T '' M`. -/
theorem dmEnergy_simultaneous_so2
    (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hT : LinearMap.det T.toLinearMap = 1)
    (M : Set (EuclideanSpace ℝ (Fin 2))) (d_b d_n : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    dmEnergy (T '' M) d_b d_n (fun q ↦ EuclideanSpace.liftSO2 T (v (T.symm q))) =
      dmEnergy M d_b d_n v := by
  rw [dmEnergy_def, dmEnergy_def,
    T.measurePreserving.setIntegral_image_emb T.toHomeomorph.measurableEmbedding]
  congr 1
  funext p
  exact thinFilmDMDensity_simultaneous_so2_apply d_b d_n T hT v p

/-- **Integrated $\mathrm{SO}(2)$ invariance of `totalSkyrmionEnergy`** over `T '' M`. -/
theorem totalSkyrmionEnergy_simultaneous_so2
    (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hT : LinearMap.det T.toLinearMap = 1)
    (M : Set (EuclideanSpace ℝ (Fin 2)))
    (k d_b d_n a fieldEnergy : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    totalSkyrmionEnergy (T '' M) k d_b d_n a fieldEnergy
      (fun q ↦ EuclideanSpace.liftSO2 T (v (T.symm q))) =
      totalSkyrmionEnergy M k d_b d_n a fieldEnergy v := by
  rw [totalSkyrmionEnergy_def, totalSkyrmionEnergy_def,
    kineticEnergy_simultaneous_orthogonal T M v, dmEnergy_simultaneous_so2 T hT M d_b d_n v]

/-- Integrated $\mathrm{SO}(2)$ invariance of `totalSkyrmionEnergy` on an
$\mathrm{SO}(2)$-invariant planar domain `M` (`T '' M = M`). -/
theorem totalSkyrmionEnergy_simultaneous_so2_of_image_eq
    (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hT : LinearMap.det T.toLinearMap = 1)
    {M : Set (EuclideanSpace ℝ (Fin 2))} (hM : T '' M = M)
    (k d_b d_n a fieldEnergy : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    totalSkyrmionEnergy M k d_b d_n a fieldEnergy
      (fun q ↦ EuclideanSpace.liftSO2 T (v (T.symm q))) =
      totalSkyrmionEnergy M k d_b d_n a fieldEnergy v := by
  nth_rw 1 [← hM]
  exact totalSkyrmionEnergy_simultaneous_so2 T hT M k d_b d_n a fieldEnergy v

/-- **Bloch–Néel quarter-turn spin duality**: rotating the in-plane spin components by $90^\circ$
via $(v_0, v_1, v_2) \mapsto (-v_1, v_0, v_2)$ exchanges Bloch and Néel couplings via
$(d_b, d_n) \mapsto (d_n, -d_b)$. -/
theorem thinFilmDMDensity_quarterTurn (d_b d_n : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    thinFilmDMDensity d_b d_n (fun q ↦ toLp 2 ![-(v q 1), v q 0, v q 2]) p =
      thinFilmDMDensity d_n (-d_b) v p := by
  let J : Euc3 ≃ₗᵢ[ℝ] Euc3 := EuclideanSpace.liftSO2 quarterTurnPlaneLIE
  have hJ : (fun q ↦ toLp 2 ![-(v q 1), v q 0, v q 2]) = fun q ↦ J (v q) := by
    funext q; ext i; fin_cases i <;> rfl
  have hpd : ∀ i : Fin 2,
      EuclideanSpace.partialDeriv2 (fun q ↦ J (v q)) i p =
        J (EuclideanSpace.partialDeriv2 v i p) := fun i ↦ by
    have hf := fderiv_postcomp_cle J.toContinuousLinearEquiv v p
    rw [EuclideanSpace.partialDeriv2_def, EuclideanSpace.partialDeriv2_def]
    exact DFunLike.congr_fun hf (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hneel : EuclideanSpace.neelHelicity (fun q ↦ J (v q)) p =
      -EuclideanSpace.blochHelicity v p := by
    rw [EuclideanSpace.neelHelicity_apply, EuclideanSpace.blochHelicity_apply, hpd 0, hpd 1]
    simp only [J, quarterTurnPlaneLIE, EuclideanSpace.liftSO2_apply_zero,
      EuclideanSpace.liftSO2_apply_one, EuclideanSpace.liftSO2_apply_two,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [thinFilmDMDensity_apply, thinFilmDMDensity_apply,
    EuclideanSpace.blochHelicity_quarterTurn_eq_neelHelicity, hJ, hneel]
  ring

/-- Specializing `thinFilmDMDensity_quarterTurn` to $d_n = 0$ maps pure chiral Bloch DM density
into pure Néel DM density. -/
theorem thinFilmDMDensity_bloch_quarterTurn (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    thinFilmDMDensity d 0 (fun q ↦ toLp 2 ![-(v q 1), v q 0, v q 2]) p =
      -thinFilmDMDensity 0 d v p := by
  rw [thinFilmDMDensity_quarterTurn, thinFilmDMDensity_apply, thinFilmDMDensity_apply]
  ring

/-! ### 3. Cylindrical extension, contact reformulation, and stereographic chiral Skyrmions -/

/-- Extending a planar vector field `v` constantly along the vertical coordinate via
`EuclideanSpace.cylindricalLift` preserves the unit-sphere constraint between `M` and
`openCylinder M`. -/
theorem norm_cylindricalLift_eq_one_iff
    (M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    (∀ p ∈ M, ‖v p‖ = 1) ↔
      ∀ x ∈ openCylinder M, ‖EuclideanSpace.cylindricalLift v x‖ = 1 := by
  constructor
  · intro hv x hx
    rw [EuclideanSpace.cylindricalLift_apply]
    exact hv _ ((mem_openCylinder_iff M x).mp hx)
  · intro hlift p hp
    let x : Euc3 := toLp 2 ![p 0, p 1, 0]
    have hproj : toLp 2 ![x 0, x 1] = p := by ext i; fin_cases i <;> rfl
    have hx : x ∈ openCylinder M := (mem_openCylinder_iff M x).mpr (hproj ▸ hp)
    have h := hlift x hx
    rwa [EuclideanSpace.cylindricalLift_apply, hproj] at h

/-- Smoothness of `v` on an open planar domain `S` lifts to smoothness of
`EuclideanSpace.cylindricalLift v` on `openCylinder S`. -/
theorem contDiffOn_openCylinder_cylindricalLift
    {S : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hv : ContDiffOn ℝ ∞ v S) :
    ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift v) (openCylinder S) :=
  EuclideanSpace.contDiffOn_cylindricalLift (fun x hx ↦ (mem_openCylinder_iff S x).mp hx) hv

/-- Extending a planar spin field `v` via `EuclideanSpace.cylindricalLift` identifies the 3D bulk
DM twisting density with the thin-film chiral Bloch DM density ($d_n = 0$). -/
theorem bulkDMDensity_cylindricalLift (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    bulkDMDensity d (EuclideanSpace.cylindricalLift v) x =
      thinFilmDMDensity d 0 v (toLp 2 ![x 0, x 1]) := by
  rw [bulkDMDensity_apply, EuclideanSpace.inner_cylindricalLift_curl, thinFilmDMDensity_zero_neel]

/-- **3D bulk contact condition equivalence**: for $d \neq 0$, the metric-dual one-form of a
smooth vector field `m` on `U` is a contact form ($\alpha \wedge d\alpha \neq 0$) if and only if
`bulkDMDensity d m` vanishes nowhere on `U`. -/
theorem isContactForm_metricDualOneFormOn_iff_bulkDMDensity_ne_zero
    {d : ℝ} (hd : d ≠ 0)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hm : ContDiffOn ℝ ∞ m U) :
    (EuclideanSpace.metricDualOneFormOn U m hm).IsContactForm ↔
      ∀ x ∈ U, bulkDMDensity d m x ≠ 0 := by
  rw [EuclideanSpace.isContactForm_metricDualOneFormOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [bulkDMDensity_apply, mul_ne_zero_iff, and_iff_right hd]

/-- **Cylindrical contact reformulation of thin-film twisting energy density**: for $d_b \neq 0$,
the metric-dual one-form of `EuclideanSpace.cylindricalLift v` on `openCylinder S` is a contact
form if and only if the chiral thin-film DM twisting energy density `thinFilmDMDensity d_b 0 v`
vanishes nowhere on `S`. -/
theorem isContactForm_cylindricalLift_iff_thinFilmDMDensity_ne_zero
    {d_b : ℝ} (hd : d_b ≠ 0)
    (S : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hlift : ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift v) (openCylinder S)) :
    (EuclideanSpace.metricDualOneFormOn (openCylinder S)
      (EuclideanSpace.cylindricalLift v) hlift).IsContactForm ↔
      ∀ p ∈ S, thinFilmDMDensity d_b 0 v p ≠ 0 := by
  rw [EuclideanSpace.isContactForm_metricDualOneFormOn_cylindricalLift_iff S (openCylinder S)
    (mem_openCylinder_iff S) v hlift]
  refine forall₂_congr fun p _ ↦ ?_
  rw [thinFilmDMDensity_zero_neel, mul_ne_zero_iff, and_iff_right hd]

private lemma norm_sq_euc2_eq (p : Euc2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma mem_ball_zero_iff_sum_sq_lt {r : ℝ} (hr : 0 ≤ r) (p : Euc2) :
    p ∈ Metric.ball (0 : Euc2) r ↔ p 0 ^ 2 + p 1 ^ 2 < r ^ 2 := by
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg p) hr, norm_sq_euc2_eq]

private lemma stereoDenom_pos {b : ℝ → ℝ} (hb0 : b 0 ≠ 0) (p : Euc2) :
    0 < p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2 := by
  have hs : 0 ≤ p 0 ^ 2 + p 1 ^ 2 := by positivity
  rcases eq_or_lt_of_le hs with h0 | hpos
  · rw [← h0, zero_add]
    exact sq_pos_of_ne_zero hb0
  · exact add_pos_of_pos_of_nonneg hpos (sq_nonneg _)

private lemma stereographicBlochField_eq_smul_basis (b : ℝ → ℝ) :
    stereographicBlochField b = fun p : Euc2 ↦
      (stereographicBlochField b p 0) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        (stereographicBlochField b p 1) • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
        (stereographicBlochField b p 2) • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  funext p
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- When `b` is $C^\infty$-smooth and $b(0) \neq 0$, `stereographicBlochField b` is globally
$C^\infty$-smooth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_stereographicBlochField {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hb0 : b 0 ≠ 0) :
    ContDiff ℝ ∞ (stereographicBlochField b) := by
  rw [stereographicBlochField_eq_smul_basis]
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hs : ContDiff ℝ ∞ (fun p : Euc2 ↦ p 0 ^ 2 + p 1 ^ 2) :=
    (p0.contDiff.pow 2).add (p1.contDiff.pow 2)
  have hbs : ContDiff ℝ ∞ (fun p : Euc2 ↦ b (p 0 ^ 2 + p 1 ^ 2)) := hb.comp hs
  have hd : ContDiff ℝ ∞ (fun p : Euc2 ↦ p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2) :=
    hs.add (hbs.pow 2)
  have hd_ne : ∀ p : Euc2, p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2 ≠ 0 :=
    fun p ↦ (stereoDenom_pos hb0 p).ne'
  have hc0 : ContDiff ℝ ∞ (fun p : Euc2 ↦ stereographicBlochField b p 0) := by
    simp only [stereographicBlochField_apply_zero]
    exact (((contDiff_const.mul hbs).mul p1.contDiff).div hd hd_ne)
  have hc1 : ContDiff ℝ ∞ (fun p : Euc2 ↦ stereographicBlochField b p 1) := by
    simp only [stereographicBlochField_apply_one]
    exact (((contDiff_const.mul hbs).mul p0.contDiff).neg.div hd hd_ne)
  have hc2 : ContDiff ℝ ∞ (fun p : Euc2 ↦ stereographicBlochField b p 2) := by
    simp only [stereographicBlochField_apply_two]
    exact ((hs.sub (hbs.pow 2)).div hd hd_ne)
  exact ((hc0.smul contDiff_const).add (hc1.smul contDiff_const)).add (hc2.smul contDiff_const)

/-- When $b(0) \neq 0$, `stereographicBlochField b` has unit Euclidean norm everywhere on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_stereographicBlochField_eq_one {b : ℝ → ℝ} (hb0 : b 0 ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖stereographicBlochField b p‖ = 1 :=
  norm_stereographicBlochField (stereoDenom_pos hb0 p)

/-- When $b(0) \neq 0$, `stereographicBlochField b` takes the downward pole $-\mathbf{e}_z$ at the
origin. -/
theorem stereographicBlochField_zero {b : ℝ → ℝ} (hb0 : b 0 ≠ 0) :
    stereographicBlochField b 0 = -unitVertical := by
  have hb2 : b 0 ^ 2 ≠ 0 := pow_ne_zero 2 hb0
  ext i
  fin_cases i
  · simp
  · simp
  · simp [neg_div, div_self hb2]

/-- If $b(s) = 0$ for all $s \ge 1$, then `stereographicBlochField b` equals `unitVertical` at
every point outside `Metric.ball 0 1`. -/
theorem stereographicBlochField_eq_unitVertical_of_not_mem_ball {b : ℝ → ℝ}
    (hb_zero : ∀ s ≥ 1, b s = 0) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    stereographicBlochField b p = unitVertical := by
  have hs1 : 1 ≤ p 0 ^ 2 + p 1 ^ 2 := by
    have hnot := mt (mem_ball_zero_iff_sum_sq_lt zero_le_one p).mpr hp
    linarith
  have hbs : b (p 0 ^ 2 + p 1 ^ 2) = 0 := hb_zero _ hs1
  have hs_ne : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by linarith
  ext i
  fin_cases i
  · simp [hbs]
  · simp [hbs]
  · simp [hbs, div_self hs_ne]

private def coordLine2 (i : Fin 2) (p : Euc2) (t : ℝ) : Euc2 :=
  p + t • EuclideanSpace.basisFun (Fin 2) ℝ i

private lemma hasDerivAt_coordLine2 (i : Fin 2) (p : Euc2) :
    HasDerivAt (coordLine2 i p) (EuclideanSpace.basisFun (Fin 2) ℝ i) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t • EuclideanSpace.basisFun (Fin 2) ℝ i)
      ((1 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ i) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have h2 := (hasDerivAt_const (0 : ℝ) p).add h1
  rw [one_smul, zero_add] at h2
  exact h2

private lemma partialDeriv2_scalar_of_hasDerivAt {g : Euc2 → ℝ} {p : Euc2}
    (hg : DifferentiableAt ℝ g p) {i : Fin 2} {d : ℝ}
    (hd : HasDerivAt (fun t ↦ g (coordLine2 i p t)) d 0) :
    EuclideanSpace.partialDeriv2 g i p = d := by
  have hp0 : coordLine2 i p 0 = p := by simp [coordLine2]
  have hg' : HasFDerivAt g (fderiv ℝ g p) (coordLine2 i p 0) := by
    rw [hp0]
    exact hg.hasFDerivAt
  have hcomp : HasDerivAt (g ∘ coordLine2 i p)
      (fderiv ℝ g p (EuclideanSpace.basisFun (Fin 2) ℝ i)) 0 :=
    hg'.comp_hasDerivAt 0 (hasDerivAt_coordLine2 i p)
  rw [EuclideanSpace.partialDeriv2_def]
  exact hcomp.unique hd

private lemma differentiableAt_stereographicBlochField {b : ℝ → ℝ} {p : Euc2}
    (hb : DifferentiableAt ℝ b (p 0 ^ 2 + p 1 ^ 2))
    (hd : p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2 ≠ 0) :
    DifferentiableAt ℝ (stereographicBlochField b) p := by
  rw [stereographicBlochField_eq_smul_basis]
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : DifferentiableAt ℝ (fun q : Euc2 ↦ q 0) p := p0.differentiableAt
  have hp1 : DifferentiableAt ℝ (fun q : Euc2 ↦ q 1) p := p1.differentiableAt
  have hs : DifferentiableAt ℝ (fun q : Euc2 ↦ q 0 ^ 2 + q 1 ^ 2) p :=
    (hp0.pow 2).add (hp1.pow 2)
  have hbs : DifferentiableAt ℝ (fun q : Euc2 ↦ b (q 0 ^ 2 + q 1 ^ 2)) p := hb.comp p hs
  have hden : DifferentiableAt ℝ
      (fun q : Euc2 ↦ q 0 ^ 2 + q 1 ^ 2 + b (q 0 ^ 2 + q 1 ^ 2) ^ 2) p :=
    hs.add (hbs.pow 2)
  have hd_inv : DifferentiableAt ℝ
      (fun q : Euc2 ↦ (q 0 ^ 2 + q 1 ^ 2 + b (q 0 ^ 2 + q 1 ^ 2) ^ 2)⁻¹) p :=
    (hasDerivAt_inv hd).differentiableAt.comp p hden
  have hc0 : DifferentiableAt ℝ (fun q : Euc2 ↦ stereographicBlochField b q 0) p := by
    simp only [stereographicBlochField_apply_zero, div_eq_mul_inv]
    exact (((differentiableAt_const (2 : ℝ)).mul hbs).mul hp1).mul hd_inv
  have hc1 : DifferentiableAt ℝ (fun q : Euc2 ↦ stereographicBlochField b q 1) p := by
    simp only [stereographicBlochField_apply_one, div_eq_mul_inv]
    exact (((differentiableAt_const (2 : ℝ)).mul hbs).mul hp0).neg.mul hd_inv
  have hc2 : DifferentiableAt ℝ (fun q : Euc2 ↦ stereographicBlochField b q 2) p := by
    simp only [stereographicBlochField_apply_two, div_eq_mul_inv]
    exact (hs.sub (hbs.pow 2)).mul hd_inv
  exact (((hc0.smul_const _).add (hc1.smul_const _)).add (hc2.smul_const _))

private lemma partialDeriv2_stereographicBlochField_coords {b : ℝ → ℝ} {p : Euc2}
    (hb : DifferentiableAt ℝ b (p 0 ^ 2 + p 1 ^ 2))
    (hd : p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2 ≠ 0) (i : Fin 2) :
    let dx := (EuclideanSpace.basisFun (Fin 2) ℝ i) 0
    let dy := (EuclideanSpace.basisFun (Fin 2) ℝ i) 1
    let s := p 0 ^ 2 + p 1 ^ 2
    let B := b s
    let B' := deriv b s
    let D := s + B ^ 2
    let ds := 2 * p 0 * dx + 2 * p 1 * dy
    let dD := ds + 2 * B * (B' * ds)
    EuclideanSpace.partialDeriv2 (stereographicBlochField b) i p 0 =
      (((2 * (B' * ds) * p 1 + 2 * B * dy) * D - 2 * B * p 1 * dD) / D ^ 2) ∧
    EuclideanSpace.partialDeriv2 (stereographicBlochField b) i p 1 =
      (((-(2 * (B' * ds) * p 0 + 2 * B * dx)) * D - -(2 * B * p 0) * dD) / D ^ 2) ∧
    EuclideanSpace.partialDeriv2 (stereographicBlochField b) i p 2 =
      (((ds - 2 * B * (B' * ds)) * D - (s - B ^ 2) * dD) / D ^ 2) := by
  intro dx dy s B B' D ds dD
  have hv_diff := differentiableAt_stereographicBlochField hb hd
  have hc_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun q ↦ stereographicBlochField b q j) p := fun j ↦
    (EuclideanSpace.proj j : Euc3 →L[ℝ] ℝ).differentiableAt.comp p hv_diff
  let x : ℝ → ℝ := fun t ↦ coordLine2 i p t 0
  let y : ℝ → ℝ := fun t ↦ coordLine2 i p t 1
  have hx0 : x 0 = p 0 := by simp [x, coordLine2]
  have hy0 : y 0 = p 1 := by simp [y, coordLine2]
  have hx_d : HasDerivAt x dx 0 :=
    ((EuclideanSpace.proj 0 : Euc2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_coordLine2 i p))
  have hy_d : HasDerivAt y dy 0 :=
    ((EuclideanSpace.proj 1 : Euc2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_coordLine2 i p))
  have hs0 : x 0 ^ 2 + y 0 ^ 2 = s := by rw [hx0, hy0]
  have hs_d : HasDerivAt (fun t ↦ x t ^ 2 + y t ^ 2) ds 0 := by
    have h := (hx_d.pow 2).add (hy_d.pow 2)
    rw [hx0, hy0] at h
    convert h using 1; ring
  have hb_at : HasDerivAt b B' (x 0 ^ 2 + y 0 ^ 2) := by
    rw [hs0]; exact hb.hasDerivAt
  have hb_d : HasDerivAt (fun t ↦ b (x t ^ 2 + y t ^ 2)) (B' * ds) 0 := hb_at.comp 0 hs_d
  have hb2_d : HasDerivAt (fun t ↦ b (x t ^ 2 + y t ^ 2) ^ 2) (2 * B * (B' * ds)) 0 := by
    have h := hb_d.pow 2
    rw [hs0] at h
    convert h using 1; ring
  have hD_d : HasDerivAt (fun t ↦ x t ^ 2 + y t ^ 2 + b (x t ^ 2 + y t ^ 2) ^ 2) dD 0 :=
    hs_d.add hb2_d
  have hD0 : x 0 ^ 2 + y 0 ^ 2 + b (x 0 ^ 2 + y 0 ^ 2) ^ 2 ≠ 0 := by rwa [hs0]
  have h2b : HasDerivAt (fun t ↦ 2 * b (x t ^ 2 + y t ^ 2)) (2 * (B' * ds)) 0 :=
    hb_d.const_mul 2
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanSpace.partialDeriv2_apply_coord hv_diff i 0]
    refine partialDeriv2_scalar_of_hasDerivAt (hc_diff 0) ?_
    simp only [stereographicBlochField_apply_zero]
    have hq := (h2b.mul hy_d).div hD_d hD0
    dsimp only [Pi.mul_apply] at hq
    rw [hs0, hy0] at hq
    exact hq
  · rw [EuclideanSpace.partialDeriv2_apply_coord hv_diff i 1]
    refine partialDeriv2_scalar_of_hasDerivAt (hc_diff 1) ?_
    simp only [stereographicBlochField_apply_one]
    have hq := (h2b.mul hx_d).neg.div hD_d hD0
    dsimp only [Pi.neg_apply, Pi.mul_apply] at hq
    rw [hs0, hx0] at hq
    exact hq
  · rw [EuclideanSpace.partialDeriv2_apply_coord hv_diff i 2]
    refine partialDeriv2_scalar_of_hasDerivAt (hc_diff 2) ?_
    simp only [stereographicBlochField_apply_two]
    have hq := (hs_d.sub hb2_d).div hD_d hD0
    dsimp only [Pi.sub_apply] at hq
    rw [hs0] at hq
    exact hq

/-- **Rational Bloch helicity identity for `stereographicBlochField`**: at any point `p` where
`b` is differentiable at $s = p_0^2 + p_1^2$ and $s + b(s)^2 \neq 0$,
$$\mathrm{blochHelicity}(\mathbf{v}_b)(p) =
  \frac{4 b(s)^3 - 4 s b'(s)(s + b(s)^2)}{(s + b(s)^2)^2}.$$ -/
theorem blochHelicity_stereographicBlochField {b : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hb : DifferentiableAt ℝ b (p 0 ^ 2 + p 1 ^ 2))
    (hd : p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2 ≠ 0) :
    EuclideanSpace.blochHelicity (stereographicBlochField b) p =
      (4 * b (p 0 ^ 2 + p 1 ^ 2) ^ 3 -
          4 * (p 0 ^ 2 + p 1 ^ 2) * deriv b (p 0 ^ 2 + p 1 ^ 2) *
            (p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2)) /
        (p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2) ^ 2 := by
  obtain ⟨_, hd0_1, hd0_2⟩ := partialDeriv2_stereographicBlochField_coords hb hd 0
  obtain ⟨hd1_0, _, hd1_2⟩ := partialDeriv2_stereographicBlochField_coords hb hd 1
  have he00 : (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 = 1 := by
    simp [EuclideanSpace.basisFun_apply]
  have he01 : (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 = 0 := by
    simp [EuclideanSpace.basisFun_apply]
  have he10 : (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 = 0 := by
    simp [EuclideanSpace.basisFun_apply]
  have he11 : (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 = 1 := by
    simp [EuclideanSpace.basisFun_apply]
  rw [EuclideanSpace.blochHelicity_apply, hd0_1, hd0_2, hd1_0, hd1_2,
    stereographicBlochField_apply_zero, stereographicBlochField_apply_one,
    stereographicBlochField_apply_two, he00, he01, he10, he11]
  field_simp
  ring

/-- When $b(s) > 0$ and $b'(s) \le 0$ at $s = p_0^2 + p_1^2$, `stereographicBlochField b` has
strictly positive Bloch helicity density at `p`. -/
theorem blochHelicity_stereographicBlochField_pos {b : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hb : DifferentiableAt ℝ b (p 0 ^ 2 + p 1 ^ 2))
    (hb_pos : 0 < b (p 0 ^ 2 + p 1 ^ 2))
    (hb_deriv : deriv b (p 0 ^ 2 + p 1 ^ 2) ≤ 0) :
    0 < EuclideanSpace.blochHelicity (stereographicBlochField b) p := by
  let s := p 0 ^ 2 + p 1 ^ 2
  have hs : 0 ≤ s := by positivity
  have hd_pos : 0 < s + b s ^ 2 := add_pos_of_nonneg_of_pos hs (pow_pos hb_pos 2)
  rw [blochHelicity_stereographicBlochField hb hd_pos.ne']
  change 0 < (4 * b s ^ 3 - 4 * s * deriv b s * (s + b s ^ 2)) / (s + b s ^ 2) ^ 2
  refine div_pos ?_ (pow_pos hd_pos 2)
  have h1 : 0 < 4 * b s ^ 3 := by positivity
  have h2 : 4 * s * deriv b s * (s + b s ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hb_deriv) hd_pos.le
  linarith

/-- Any smooth radial profile `b` that is positive and non-increasing on $(-\infty, 1)$ and
vanishes on $[1, \infty)$ defines an isolated chiral Skyrmion on `Metric.ball 0 2` supported in
`Metric.ball 0 1`. -/
theorem isIsolatedChiralSkyrmion_stereographicBlochField {b : ℝ → ℝ}
    (hb_smooth : ContDiff ℝ ∞ b)
    (hb_in : ∀ s < 1, 0 < b s ∧ deriv b s ≤ 0)
    (hb_zero : ∀ s ≥ 1, b s = 0) :
    IsIsolatedChiralSkyrmion
      (TopologicalSpace.Opens.mk (Metric.ball 0 2) Metric.isOpen_ball)
      (TopologicalSpace.Opens.mk (Metric.ball 0 1) Metric.isOpen_ball)
      (stereographicBlochField b) := by
  have hb0 : b 0 ≠ 0 := (hb_in 0 zero_lt_one).1.ne'
  rw [isIsolatedChiralSkyrmion_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by norm_num))
  · exact (isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  · exact (contDiff_stereographicBlochField hb_smooth hb0).contDiffOn
  · intro p _
    exact norm_stereographicBlochField_eq_one hb0 p
  · intro p hp
    have hs1 : p 0 ^ 2 + p 1 ^ 2 < 1 := by
      have h := (mem_ball_zero_iff_sum_sq_lt zero_le_one p).mp hp
      linarith
    obtain ⟨hpos, hder⟩ := hb_in _ hs1
    exact (blochHelicity_stereographicBlochField_pos
      (hb_smooth.differentiable (by simp) _) hpos hder).ne'
  · intro p _ hp_not
    exact stereographicBlochField_eq_unitVertical_of_not_mem_ball hb_zero hp_not

/-- **Concrete $1\pi$ isolated chiral Skyrmion witness**: `isolatedPiSkyrmion` satisfies all
axioms of `IsIsolatedChiralSkyrmion` on the ambient disc `Metric.ball 0 2` with chiral core
`Metric.ball 0 1`. -/
theorem isIsolatedChiralSkyrmion_isolatedPiSkyrmion :
    IsIsolatedChiralSkyrmion
      (TopologicalSpace.Opens.mk (Metric.ball 0 2) Metric.isOpen_ball)
      (TopologicalSpace.Opens.mk (Metric.ball 0 1) Metric.isOpen_ball)
      isolatedPiSkyrmion := by
  rw [isolatedPiSkyrmion_def]
  refine isIsolatedChiralSkyrmion_stereographicBlochField ?_ ?_ ?_
  · exact expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  · intro s hs
    refine ⟨expNegInvGlue.pos_of_pos (sub_pos.mpr hs), ?_⟩
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) s :=
      (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    have hd : HasDerivAt (fun t : ℝ ↦ expNegInvGlue (1 - t))
        ((1 - s)⁻¹ ^ 2 * expNegInvGlue (1 - s) * (0 - 1)) s :=
      (expNegInvGlue.hasDerivAt (1 - s)).comp s hsub
    rw [hd.deriv]
    have hnn : 0 ≤ (1 - s)⁻¹ ^ 2 * expNegInvGlue (1 - s) :=
      mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
    linarith
  · intro s hs
    exact expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs)

end Papers.arxiv_2102_13126

end

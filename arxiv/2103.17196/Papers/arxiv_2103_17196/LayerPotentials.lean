module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nail A. Gumerov, Ramani Duraiswami,
   "Analytical computation of boundary integrals for the Helmholtz equation in three
   dimensions", arXiv:2103.17196v1, https://arxiv.org/abs/2103.17196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.BoundaryElement.FlatPolygonIntegral
public import Papers.arxiv_2103_17196.GeometryAndReduction

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Surface Layer Potentials and Gauss Divergence Reduction on Flat Polygons

Formalizes Eqs. `(int1)`, `(i1)`, `(1)`, and the 2D Gauss surface divergence reduction
`(2) -> (3) -> (4)` on `BoundaryElement.FlatPolygonPatch` from Nail A. Gumerov and
Ramani Duraiswami, *Analytical computation of boundary integrals for the Helmholtz equation in
three dimensions*, `arXiv:2103.17196v1`
(`BEM_Helmholtz_integrals.tex`, lines 35–168).

## Main declarations

* `singleLayerPotential`, `doubleLayerPotential`, `gradSingleLayerPotential`,
  `gradDoubleLayerPotential`: 3D Helmholtz layer potentials and gradients over a surface `S`
  (Eq. `(int1)`).
* `integrableOn_helmholtzGreen_surface3D`: unconditional surface integrability of the 3D
  Helmholtz kernel over any `FlatPolygonPatch` (including self-panel evaluation `r ∈ P.surface3D`).
* `patchSingleLayer`, `patchDoubleLayer`, `patchGradSingleLayer`, `patchGradDoubleLayer`:
  unit-density single-patch Helmholtz layer potentials and spatial gradients over
  `BoundaryElement.FlatPolygonPatch` (Eq. `(1)`).
* `patchSingleLayer_eq_sum_exactPrimitiveH`, `unitSquare_selfPanel_patchSingleLayer_eq_sum`:
  unconditional 2D planar divergence reduction of `patchSingleLayer` to edge primitive differences
  (Eqs. `(2)`–`(4)`), including on-patch evaluation `r ∈ P.surface3D`.
* `contDiffAt_patchSingleLayer`, `contDiffAt_patchDoubleLayer`,
  `patchDoubleLayer_eq_neg_gradSingleLayer_normal`: $C^\infty$ smoothness off the patch closure
  and the normal-derivative identity $M_{k\Delta}(\mathbf{r}) = -\mathbf{n} \cdot \nabla
  L_{k\Delta}(\mathbf{r})$.

## Source correspondence

* `BEM_Helmholtz_integrals.tex`: Eqs. `(int1)`, `(i1)`, `(1)`,
  `(2)`, `(3)`, and `(4)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_17196

open Real InnerProductSpace MeasureTheory Set
open MeasureTheory.Measure (euclideanHausdorffMeasure)
open scoped RealInnerProductSpace Topology ContDiff ENNReal

private theorem toCVec3_apply (v : Vec3) (i : Fin 3) : toCVec3 v i = (v i : ℂ) := rfl
private theorem localH_eq (n v₁ r : Vec3) : localH n v₁ r = inner ℝ n (r - v₁) := rfl
private theorem inPlaneVec_eq (n r r' : Vec3) :
    inPlaneVec n r r' = (r' - r) + inner ℝ n (r - r') • n := rfl
private theorem edgeTangent_eq (v₁ v₂ : Vec3) :
    edgeTangent v₁ v₂ = (1 / ‖v₂ - v₁‖) • (v₂ - v₁) := rfl
private theorem segmentIntegralI_eq (k l x' y' z' : ℝ) : segmentIntegralI k l x' y' z' =
    ∫ s in (0 : ℝ)..l, (-(z' : ℂ)) * radialDivergenceKernel k (Real.sqrt ((s - x') ^ 2 +
      z' ^ 2)) y' := rfl
private theorem exactPrimitiveH_eq (k x y' z' : ℝ) : exactPrimitiveH k x y' z' =
    (-(z' : ℂ) / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) * ∫ t in (0 : ℝ)..x,
      (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2) := rfl

/-! ### Orthonormal frame expansion and 3D complex gradient (Eq. `(int1)`) -/

private theorem inner_eq_coords (u v : Vec3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]; ring

private theorem norm_sq_eq_sum_frame_inner_sq (F : BoundaryElement.RightHandedFrame3D) (w : Vec3) :
    inner ℝ w w = inner ℝ F.e₁ w ^ 2 + inner ℝ F.e₂ w ^ 2 + inner ℝ F.normal w ^ 2 := by
  have he₁ : inner ℝ F.e₁ F.e₁ = 1 := by rw [real_inner_self_eq_norm_sq, F.norm_e₁, one_pow]
  have he₂ : inner ℝ F.e₂ F.e₂ = 1 := by rw [real_inner_self_eq_norm_sq, F.norm_e₂, one_pow]
  have he₁₂ := F.inner_e₁_e₂
  rw [← F.cross_e₁_e₂]
  simp only [inner_eq_coords, crossProduct, LinearMap.mk₂_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one] at he₁ he₂ he₁₂ ⊢
  set a₀ := F.e₁.ofLp 0; set a₁ := F.e₁.ofLp 1; set a₂ := F.e₁.ofLp 2
  set b₀ := F.e₂.ofLp 0; set b₁ := F.e₂.ofLp 1; set b₂ := F.e₂.ofLp 2
  set x₀ := w.ofLp 0; set x₁ := w.ofLp 1; set x₂ := w.ofLp 2
  linear_combination -(((b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2) * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) -
      (b₀ * x₀ + b₁ * x₁ + b₂ * x₂) ^ 2) * he₁ +
    (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 - (a₀ * x₀ + a₁ * x₁ + a₂ * x₂) ^ 2) * he₂ +
    (2 * (a₀ * x₀ + a₁ * x₁ + a₂ * x₂) * (b₀ * x₀ + b₁ * x₁ + b₂ * x₂) -
      (a₀ * b₀ + a₁ * b₁ + a₂ * b₂) * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2)) * he₁₂)

/-- Orthonormal basis expansion of `v : Vec3` in a `RightHandedFrame3D`. -/
theorem frame_orthonormal_decomp (F : BoundaryElement.RightHandedFrame3D) (v : Vec3) :
    v = inner ℝ F.e₁ v • F.e₁ + inner ℝ F.e₂ v • F.e₂ + inner ℝ F.normal v • F.normal := by
  let w := v - (inner ℝ F.e₁ v • F.e₁ + inner ℝ F.e₂ v • F.e₂ + inner ℝ F.normal v • F.normal)
  have hw : inner ℝ F.e₁ w = 0 ∧ inner ℝ F.e₂ w = 0 ∧ inner ℝ F.normal w = 0 := by
    simp [w, inner_sub_right, inner_add_right, inner_smul_right]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (by rw [norm_sq_eq_sum_frame_inner_sq F w, hw.1, hw.2.1, hw.2.2]; ring))

/-- 3D Cartesian gradient $\nabla F(\mathbf{r}) \in \mathbb{C}^3$ (Eq. `(int1)`). -/
noncomputable def gradVec3 (F : Vec3 → ℂ) (r : Vec3) : CVec3 :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ fderiv ℝ F r (EuclideanSpace.single i 1))
theorem gradVec3_def (F : Vec3 → ℂ) (r : Vec3) : gradVec3 F r =
    WithLp.toLp 2 (fun i : Fin 3 ↦ fderiv ℝ F r (EuclideanSpace.single i 1)) := by
  unfold gradVec3; rfl
@[simp] theorem gradVec3_apply (F : Vec3 → ℂ) (r : Vec3) (i : Fin 3) :
    gradVec3 F r i = fderiv ℝ F r (EuclideanSpace.single i 1) := by unfold gradVec3; rfl

/-- Expansion of `gradVec3 G r` in any `RightHandedFrame3D`. -/
theorem gradVec3_eq_frame_comb (F : BoundaryElement.RightHandedFrame3D) (G : Vec3 → ℂ) (r : Vec3) :
    gradVec3 G r = fderiv ℝ G r F.e₁ • toCVec3 F.e₁ + fderiv ℝ G r F.e₂ • toCVec3 F.e₂ +
      fderiv ℝ G r F.normal • toCVec3 F.normal := by
  ext i
  have hsingle := frame_orthonormal_decomp F (EuclideanSpace.single i (1 : ℝ))
  simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at hsingle
  rw [gradVec3_apply, hsingle]
  simp only [map_add, map_smul, Complex.real_smul, mul_comm, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, toCVec3_apply]

/-- Single-layer potential $L_k[\sigma](\mathbf{r})$ of Eq. `(int1)`. -/
noncomputable def singleLayerPotential (S : Set Vec3) (k : ℝ) (σ : Vec3 → ℂ) (r : Vec3) : ℂ :=
  ∫ r' in S, σ r' * helmholtzGreen k r r' ∂euclideanHausdorffMeasure 2
theorem singleLayerPotential_def (S : Set Vec3) (k : ℝ) (σ : Vec3 → ℂ) (r : Vec3) :
    singleLayerPotential S k σ r = ∫ r' in S, σ r' * helmholtzGreen k r r'
      ∂euclideanHausdorffMeasure 2 := by unfold singleLayerPotential; rfl

/-- Double-layer potential $M_k[\mu](\mathbf{r})$ of Eq. `(int1)` for normal field `n`. -/
noncomputable def doubleLayerPotential (S : Set Vec3) (n : Vec3 → Vec3) (k : ℝ) (μ : Vec3 → ℂ)
    (r : Vec3) : ℂ :=
  ∫ r' in S, μ r' * fderiv ℝ (fun x ↦ helmholtzGreen k r x) r' (n r') ∂euclideanHausdorffMeasure 2
theorem doubleLayerPotential_def (S : Set Vec3) (n : Vec3 → Vec3) (k : ℝ) (μ : Vec3 → ℂ)
    (r : Vec3) : doubleLayerPotential S n k μ r = ∫ r' in S, μ r' *
      fderiv ℝ (fun x ↦ helmholtzGreen k r x) r' (n r') ∂euclideanHausdorffMeasure 2 := by
  unfold doubleLayerPotential; rfl

/-- Gradient of single-layer potential $\mathbf{L}_k'[\sigma](\mathbf{r})$ (`(int1)`). -/
noncomputable def gradSingleLayerPotential (S : Set Vec3) (k : ℝ) (σ : Vec3 → ℂ) (r : Vec3) :
    CVec3 := gradVec3 (fun x ↦ singleLayerPotential S k σ x) r
theorem gradSingleLayerPotential_def (S : Set Vec3) (k : ℝ) (σ : Vec3 → ℂ) (r : Vec3) :
    gradSingleLayerPotential S k σ r =
      gradVec3 (fun x ↦ singleLayerPotential S k σ x) r := by unfold gradSingleLayerPotential; rfl

/-- Gradient of double-layer potential $\mathbf{M}_k'[\mu](\mathbf{r})$ (`(int1)`). -/
noncomputable def gradDoubleLayerPotential (S : Set Vec3) (n : Vec3 → Vec3) (k : ℝ) (μ : Vec3 → ℂ)
    (r : Vec3) : CVec3 := gradVec3 (fun x ↦ doubleLayerPotential S n k μ x) r
theorem gradDoubleLayerPotential_def (S : Set Vec3) (n : Vec3 → Vec3) (k : ℝ) (μ : Vec3 → ℂ)
    (r : Vec3) : gradDoubleLayerPotential S n k μ r =
      gradVec3 (fun x ↦ doubleLayerPotential S n k μ x) r := by unfold gradDoubleLayerPotential; rfl

/-! ### Planar projection coordinates and surface integrability -/

/-- Planar complex projection of `r` onto the plane of `P` relative to `P.origin`. -/
noncomputable def patchOriginW {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) (r : Vec3) : ℂ :=
  ⟨inner ℝ P.frame.e₁ (r - P.origin), inner ℝ P.frame.e₂ (r - P.origin)⟩
theorem patchOriginW_def {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) (r : Vec3) :
    patchOriginW P r =
      ⟨inner ℝ P.frame.e₁ (r - P.origin), inner ℝ P.frame.e₂ (r - P.origin)⟩ := by
  unfold patchOriginW; rfl

/-- Signed normal height $h = \mathbf{n} \cdot (\mathbf{r} - \mathbf{r}_0)$ relative to `P`. -/
noncomputable def patchHeight {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) (r : Vec3) : ℝ :=
  localH P.frame.normal P.origin r
theorem patchHeight_def {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) (r : Vec3) :
    patchHeight P r = localH P.frame.normal P.origin r := by unfold patchHeight; rfl

/-- `localH` relative to any vertex of `P` equals `patchHeight P r`. -/
theorem patchLocalH_eq {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) (j : Fin n) (r : Vec3) :
    localH P.frame.normal (P.vertex3D j) r = patchHeight P r := by
  rw [localH_eq, patchHeight_def, localH_eq, show r - P.vertex3D j =
    (r - P.origin) - ((P.vertices2D j).re • P.frame.e₁ + (P.vertices2D j).im • P.frame.e₂) by
      rw [P.vertex3D_apply, P.embed_apply]; abel]
  simp [inner_sub_right, inner_add_right, inner_smul_right]

private theorem patch_embed_sub_eq {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (r : Vec3) (w : ℂ) : P.embed w - r = (w - patchOriginW P r).re • P.frame.e₁ +
      (w - patchOriginW P r).im • P.frame.e₂ - patchHeight P r • P.frame.normal := by
  rw [show P.embed w - r = (P.embed w - P.origin) - (r - P.origin) by abel, P.embed_apply,
    frame_orthonormal_decomp P.frame (r - P.origin)]
  simp only [patchOriginW_def, patchHeight_def, localH_eq, Complex.sub_re,
    Complex.sub_im, sub_smul]; abel
private theorem inner_normal_sub_patch_embed {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (r : Vec3) (w : ℂ) : inner ℝ P.frame.normal (r - P.embed w) = patchHeight P r := by
  rw [show r - P.embed w = -(P.embed w - r) by abel, patch_embed_sub_eq]
  simp [inner_sub_right, inner_add_right, inner_smul_right]
private theorem inPlaneVec_patch_embed {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (r : Vec3) (w : ℂ) : inPlaneVec P.frame.normal r (P.embed w) =
      (w - patchOriginW P r).re • P.frame.e₁ + (w - patchOriginW P r).im • P.frame.e₂ := by
  rw [inPlaneVec_eq, patch_embed_sub_eq, inner_normal_sub_patch_embed]; abel
private theorem norm_inPlaneVec_patch_embed {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (r : Vec3) (w : ℂ) : ‖inPlaneVec P.frame.normal r (P.embed w)‖ = ‖w - patchOriginW P r‖ := by
  rw [inPlaneVec_patch_embed, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
    norm_smul, norm_smul, P.frame.norm_e₁, P.frame.norm_e₂, real_inner_smul_left,
    real_inner_smul_right, P.frame.inner_e₁_e₂, Complex.sq_norm, Complex.normSq_apply]
  simp [Real.norm_eq_abs, sq_abs]; ring
private theorem norm_sub_patch_embed {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (r : Vec3) (w : ℂ) : ‖r - P.embed w‖ = Real.sqrt ((w.re - (patchOriginW P r).re) ^ 2 +
      (w.im - (patchOriginW P r).im) ^ 2 + patchHeight P r ^ 2) := by
  rw [norm_sub_eq_sqrt_inPlane_height P.frame.norm_normal, norm_inPlaneVec_patch_embed,
    inner_normal_sub_patch_embed, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]; ring_nf

private theorem isCompact_patchLoop {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) :
    IsCompact (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)) := by
  simpa [Set.uIcc_of_le (Nat.cast_nonneg n)] using isCompact_uIcc.image_of_continuousOn
    (BoundaryElement.absolutelyContinuousOnInterval_polygonalLoop n P.hn P.vertices2D).continuousOn
private noncomputable def patchHull {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) : Set ℂ :=
  TauCeti.filledHull (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ))
private theorem isCompact_patchHull {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) :
    IsCompact (patchHull P) :=
  Metric.isCompact_of_isClosed_isBounded (isCompact_patchLoop P).isClosed.isClosed_filledHull
    (TauCeti.isBounded_filledHull.mpr (isCompact_patchLoop P).isBounded)
private theorem measurableSet_flatPolygonPatch_interior2D {n : ℕ}
    (P : BoundaryElement.FlatPolygonPatch n) : MeasurableSet P.interior2D :=
  (isCompact_patchLoop P).isClosed.isOpen_filledHull_sdiff.measurableSet
private theorem measurableSet_flatPolygonPatch_surface3D {n : ℕ}
    (P : BoundaryElement.FlatPolygonPatch n) : MeasurableSet P.surface3D :=
  P.isometry_embed.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_flatPolygonPatch_interior2D P)

private theorem integrableOn_inv_norm_ball (r : ℝ) :
    IntegrableOn (fun u : ℂ ↦ ‖u‖⁻¹) (Metric.ball (0 : ℂ) r) := by
  refine ⟨continuous_norm.measurable.inv.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_ball,
    ← Complex.lintegral_comp_polarCoord_symm]
  have hpt : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
        (Metric.ball (0 : ℂ) r).indicator (fun z : ℂ ↦ ‖‖z‖⁻¹‖ₑ) (Complex.polarCoord.symm p))
      (fun p : ℝ × ℝ ↦ (Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) p)
      polarCoord.target := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    have hρ_pos : 0 < ρ := hρ
    have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hρ_pos]
    by_cases hlt : ρ < r
    · have hmem1 : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, hnorm]; exact hlt
      have hmem2 : (ρ, θ) ∈ Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hρ_pos, hlt⟩, hθ⟩
      simp only [indicator_of_mem hmem1, indicator_of_mem hmem2, smul_eq_mul, hnorm]
      rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hρ_pos.le),
        ← ENNReal.ofReal_mul hρ_pos.le, mul_inv_cancel₀ hρ_pos.ne', ENNReal.ofReal_one]
    · have hnot1 : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, hnorm]; exact hlt
      have hnot2 : (ρ, θ) ∉ Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hlt h.1.2
      simp only [indicator_of_notMem hnot1, indicator_of_notMem hnot2, smul_zero]
  have hmeas_t : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  rw [setLIntegral_congr_fun hmeas_t hpt,
    lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hinter : (Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi) ∩ polarCoord.target =
      Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi := by
    rw [polarCoord_target, inter_eq_left]
    rintro ⟨ρ, θ⟩ ⟨⟨hρ0, _⟩, hθ⟩; exact ⟨hρ0, hθ⟩
  rw [hinter, setLIntegral_one, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem integrableOn_inv_norm_sub_interior2D {n : ℕ}
    (P : BoundaryElement.FlatPolygonPatch n) (w₀ : ℂ) :
    IntegrableOn (fun w : ℂ ↦ (4 * Real.pi * ‖w - w₀‖)⁻¹) P.interior2D := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball w₀).mp (isCompact_patchHull P).isBounded
  have hball : IntegrableOn (fun w : ℂ ↦ ‖w - w₀‖⁻¹) (Metric.ball w₀ R) := by
    have hmp := (measurePreserving_add_right (volume : Measure ℂ) w₀).integrableOn_comp_preimage
      (Homeomorph.addRight w₀).measurableEmbedding (f := fun w : ℂ ↦ ‖w - w₀‖⁻¹)
      (s := Metric.ball w₀ R)
    have hpre : (fun u : ℂ ↦ u + w₀) ⁻¹' Metric.ball w₀ R = Metric.ball (0 : ℂ) R := by
      ext u; simp [Metric.mem_ball, dist_eq_norm]
    have hfun : (fun w : ℂ ↦ ‖w - w₀‖⁻¹) ∘ (fun u : ℂ ↦ u + w₀) = fun u : ℂ ↦ ‖u‖⁻¹ := by
      ext u; simp
    rw [hpre, hfun] at hmp
    exact hmp.mp (integrableOn_inv_norm_ball R)
  have hmul : IntegrableOn (fun w : ℂ ↦ (4 * Real.pi)⁻¹ * ‖w - w₀‖⁻¹) (Metric.ball w₀ R) :=
    hball.const_mul (4 * Real.pi)⁻¹
  refine (hmul.mono_set (Set.sdiff_subset.trans hR)).congr_fun (fun w _ ↦ ?_)
    (measurableSet_flatPolygonPatch_interior2D P)
  simp only [mul_inv]

private theorem measurable_helmholtzGreen_embed {n : ℕ}
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) :
    Measurable fun w : ℂ ↦ helmholtzGreen k r (P.embed w) := by
  have hcont_norm : Continuous fun w : ℂ ↦ (‖r - P.embed w‖ : ℂ) :=
    Complex.continuous_ofReal.comp
      ((continuous_const.sub P.isometry_embed.continuous).norm)
  have hexp : Measurable fun w : ℂ ↦ Complex.exp (Complex.I * (k : ℂ) * (‖r - P.embed w‖ : ℂ)) :=
    (Continuous.cexp (continuous_const.fun_mul hcont_norm)).measurable
  have hden : Measurable fun w : ℂ ↦ (4 * (Real.pi : ℂ) * (‖r - P.embed w‖ : ℂ))⁻¹ :=
    (continuous_const.fun_mul hcont_norm).measurable.inv
  simpa only [helmholtzGreen_def, div_eq_mul_inv] using hexp.fun_mul hden

private theorem norm_helmholtzGreen_embed_le {n : ℕ}
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) {w : ℂ}
    (hw : w ≠ patchOriginW P r) :
    ‖helmholtzGreen k r (P.embed w)‖ ≤ (4 * Real.pi * ‖w - patchOriginW P r‖)⁻¹ := by
  have hw_pos : 0 < ‖w - patchOriginW P r‖ := norm_sub_pos_iff.mpr hw
  have hR_ge : ‖w - patchOriginW P r‖ ≤ ‖r - P.embed w‖ := by
    rw [norm_sub_patch_embed, ← Real.sqrt_sq hw_pos.le, Real.sqrt_le_sqrt_iff (by positivity)]
    have hn : ‖w - patchOriginW P r‖ ^ 2 =
        (w.re - (patchOriginW P r).re) ^ 2 + (w.im - (patchOriginW P r).im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]; ring
    linarith [sq_nonneg (patchHeight P r)]
  have hne : r ≠ P.embed w := sub_ne_zero.mp (norm_pos_iff.mp (hw_pos.trans_le hR_ge))
  rw [norm_helmholtzGreen k hne, one_div]
  exact inv_anti₀ (mul_pos (by positivity) hw_pos)
    (mul_le_mul_of_nonneg_left hR_ge (by positivity))

/-- Surface integrability of the Helmholtz Green's function over any `FlatPolygonPatch`,
for all wavenumbers `k : ℝ` and all evaluation points `r : Vec3` (including `r ∈ P.surface3D`). -/
theorem integrableOn_helmholtzGreen_surface3D {n : ℕ}
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) :
    IntegrableOn (fun r' ↦ helmholtzGreen k r r') P.surface3D (euclideanHausdorffMeasure 2) := by
  rw [BoundaryElement.integrableOn_flatPolygonPatch_surface3D_iff]
  refine (integrableOn_inv_norm_sub_interior2D P (patchOriginW P r)).mono'
    (measurable_helmholtzGreen_embed P k r).aestronglyMeasurable ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [(by rw [ae_iff]; simp [measure_singleton] :
    ∀ᵐ w ∂(volume : Measure ℂ), w ≠ patchOriginW P r)] with w hw
  exact norm_helmholtzGreen_embed_le P k r hw

/-! ### Center-panel collocation decomposition and error bound (Eq. `(i1)`) -/

private theorem setIntegral_biUnion_finset_ae {X ι E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {f : X → E} (t : Finset ι)
    {s : ι → Set X} (hs : ∀ i ∈ t, MeasurableSet (s i))
    (h's : Set.Pairwise (↑t) (fun i j ↦ AEDisjoint μ (s i) (s j)))
    (hf : ∀ i ∈ t, IntegrableOn f (s i) μ) :
    ∫ x in ⋃ i ∈ t, s i, f x ∂μ = ∑ i ∈ t, ∫ x in s i, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat IH =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwise_insert,
      Finset.set_biUnion_insert] at hs hf h's ⊢
    rw [setIntegral_union₀ (by
        change AEDisjoint μ (s a) (⋃ i ∈ (t : Set ι), s i)
        rw [Set.biUnion_eq_iUnion, AEDisjoint.iUnion_right_iff]
        exact fun ⟨i, hi⟩ ↦ (h's.2 i hi (ne_of_mem_of_not_mem hi hat).symm).1)
      (Finset.measurableSet_biUnion t hs.2).nullMeasurableSet hf.1
      (integrableOn_finset_iUnion.2 hf.2), Finset.sum_insert hat, IH hs.2 h's.1 hf.2]

/-- Single-layer collocation matrix entry $L_{ll'}$ on panel `P` (Eq. `(i1)`). -/
noncomputable def patchCollocationEntry {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (k : ℝ) (r : Vec3) : ℂ :=
  ∫ r' in P.surface3D, helmholtzGreen k r r' ∂euclideanHausdorffMeasure 2
theorem patchCollocationEntry_def {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ)
    (r : Vec3) : patchCollocationEntry P k r = ∫ r' in P.surface3D, helmholtzGreen k r r'
      ∂euclideanHausdorffMeasure 2 := by unfold patchCollocationEntry; rfl

/-- Exact decomposition of `singleLayerPotential` over a finite patch partition (Eq. `(i1)`). -/
theorem singleLayerPotential_eq_sum_patches (S : Set Vec3) (k : ℝ) (σ : Vec3 → ℂ) (r : Vec3)
    {N : ℕ} {n : Fin N → ℕ} (P : ∀ l' : Fin N, BoundaryElement.FlatPolygonPatch (n l'))
    (hpart : S =ᵐ[euclideanHausdorffMeasure 2] ⋃ l' : Fin N, (P l').surface3D)
    (hdisj : Pairwise fun i j ↦
      AEDisjoint (euclideanHausdorffMeasure 2) (P i).surface3D (P j).surface3D)
    (hint : ∀ l' : Fin N, IntegrableOn (fun r' ↦ σ r' * helmholtzGreen k r r')
      (P l').surface3D (euclideanHausdorffMeasure 2)) :
    singleLayerPotential S k σ r = ∑ l' : Fin N, singleLayerPotential (P l').surface3D k σ r := by
  simp_rw [singleLayerPotential_def]; rw [setIntegral_congr_set hpart]
  simpa only [Finset.mem_univ, Set.iUnion_true] using setIntegral_biUnion_finset_ae
    (μ := euclideanHausdorffMeasure 2) (Finset.univ : Finset (Fin N))
    (fun l' _ ↦ measurableSet_flatPolygonPatch_surface3D (P l'))
    (fun i _ j _ hij ↦ hdisj hij) (fun l' _ ↦ hint l')

/-- Exactness of center-panel collocation (Eq. `(i1)`) for piecewise-constant densities. -/
theorem singleLayerPotential_const_panels_eq_panelApprox (S : Set Vec3) (k : ℝ) (σ : Vec3 → ℂ)
    (r : Vec3) {N : ℕ} {n : Fin N → ℕ} (P : ∀ l' : Fin N, BoundaryElement.FlatPolygonPatch (n l'))
    (σ_el : Fin N → ℂ) (hpart : S =ᵐ[euclideanHausdorffMeasure 2] ⋃ l' : Fin N, (P l').surface3D)
    (hdisj : Pairwise fun i j ↦
      AEDisjoint (euclideanHausdorffMeasure 2) (P i).surface3D (P j).surface3D)
    (hσ : ∀ l' : Fin N, ∀ r' ∈ (P l').surface3D, σ r' = σ_el l') :
    singleLayerPotential S k σ r =
      singleLayerPanelApprox (fun l' ↦ patchCollocationEntry (P l') k r) σ_el := by
  have hS := fun l' ↦ measurableSet_flatPolygonPatch_surface3D (P l')
  rw [singleLayerPotential_eq_sum_patches S k σ r P hpart hdisj fun l' ↦
      IntegrableOn.congr_fun ((integrableOn_helmholtzGreen_surface3D (P l') k r).const_mul
        (σ_el l')) (fun r' hr' ↦ by rw [hσ l' r' hr']) (hS l'), singleLayerPanelApprox_def]
  exact Finset.sum_congr rfl fun l' _ ↦ by
    rw [singleLayerPotential_def, patchCollocationEntry_def, setIntegral_congr_fun (hS l')
      (fun r' hr' ↦ by rw [hσ l' r' hr']), integral_const_mul, mul_comm]

/-- Panel-wise error estimate for center-panel collocation (Eq. `(i1)`). -/
theorem norm_singleLayerPotential_sub_panelApprox_le (S : Set Vec3) (k : ℝ) (σ : Vec3 → ℂ)
    (r : Vec3) {N : ℕ} {n : Fin N → ℕ} (P : ∀ l' : Fin N, BoundaryElement.FlatPolygonPatch (n l'))
    (σ_el : Fin N → ℂ) (ε : Fin N → ℝ)
    (hpart : S =ᵐ[euclideanHausdorffMeasure 2] ⋃ l' : Fin N, (P l').surface3D)
    (hdisj : Pairwise fun i j ↦
      AEDisjoint (euclideanHausdorffMeasure 2) (P i).surface3D (P j).surface3D)
    (hε : ∀ l' : Fin N, ∀ r' ∈ (P l').surface3D, ‖σ r' - σ_el l'‖ ≤ ε l')
    (hintσ : ∀ l' : Fin N, IntegrableOn (fun r' ↦ σ r' * helmholtzGreen k r r')
      (P l').surface3D (euclideanHausdorffMeasure 2)) :
    ‖singleLayerPotential S k σ r -
        singleLayerPanelApprox (fun l' ↦ patchCollocationEntry (P l') k r) σ_el‖ ≤
      ∑ l' : Fin N, ε l' * ∫ r' in (P l').surface3D, ‖helmholtzGreen k r r'‖
        ∂euclideanHausdorffMeasure 2 := by
  rw [singleLayerPotential_eq_sum_patches S k σ r P hpart hdisj hintσ, singleLayerPanelApprox_def,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l' _ ↦ ?_)
  have hS := measurableSet_flatPolygonPatch_surface3D (P l')
  have hintG := fun l' ↦ integrableOn_helmholtzGreen_surface3D (P l') k r
  rw [singleLayerPotential_def, patchCollocationEntry_def, mul_comm _ (σ_el l'),
    ← integral_const_mul, ← integral_sub (hintσ l') ((hintG l').const_mul (σ_el l')),
    show (fun r' ↦ σ r' * helmholtzGreen k r r' - σ_el l' * helmholtzGreen k r r') =
      fun r' ↦ (σ r' - σ_el l') * helmholtzGreen k r r' by ext r'; ring]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [integral_const_mul] using setIntegral_mono_on
    (IntegrableOn.congr_fun ((hintσ l').sub ((hintG l').const_mul (σ_el l'))).norm
      (fun r' _ ↦ by simp [sub_mul]) hS) ((hintG l').norm.const_mul (ε l')) hS
    fun r' hr' ↦ (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hε l' r' hr') (norm_nonneg _))

/-! ### Single-patch layer potentials (Eq. `(1)`) -/

/-- Single-patch single-layer potential $L_{k\Delta}(\mathbf{r})$ of Eq. `(1)`. -/
noncomputable def patchSingleLayer {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ)
    (r : Vec3) : ℂ := ∫ r' in P.surface3D, helmholtzGreen k r r' ∂euclideanHausdorffMeasure 2
theorem patchSingleLayer_def {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) :
    patchSingleLayer P k r =
      ∫ r' in P.surface3D, helmholtzGreen k r r' ∂euclideanHausdorffMeasure 2 := by
  unfold patchSingleLayer; rfl

/-- Single-patch double-layer potential $M_{k\Delta}(\mathbf{r})$ of Eq. `(1)`. -/
noncomputable def patchDoubleLayer {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ)
    (r : Vec3) : ℂ := ∫ r' in P.surface3D,
      fderiv ℝ (fun x ↦ helmholtzGreen k x r) r' P.frame.normal ∂euclideanHausdorffMeasure 2
theorem patchDoubleLayer_def {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) :
    patchDoubleLayer P k r = ∫ r' in P.surface3D, fderiv ℝ (fun x ↦ helmholtzGreen k x r) r'
      P.frame.normal ∂euclideanHausdorffMeasure 2 := by unfold patchDoubleLayer; rfl

/-- Gradient of single-patch single-layer potential $\mathbf{L}_{k\Delta}'(\mathbf{r})$ (`(1)`). -/
noncomputable def patchGradSingleLayer {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ)
    (r : Vec3) : CVec3 := gradVec3 (fun x ↦ patchSingleLayer P k x) r
theorem patchGradSingleLayer_def {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ)
    (r : Vec3) : patchGradSingleLayer P k r = gradVec3 (fun x ↦ patchSingleLayer P k x) r := by
  unfold patchGradSingleLayer; rfl

/-- Gradient of single-patch double-layer potential $\mathbf{M}_{k\Delta}'(\mathbf{r})$ (`(1)`). -/
noncomputable def patchGradDoubleLayer {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ)
    (r : Vec3) : CVec3 := gradVec3 (fun x ↦ patchDoubleLayer P k x) r
theorem patchGradDoubleLayer_def {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ)
    (r : Vec3) : patchGradDoubleLayer P k r = gradVec3 (fun x ↦ patchDoubleLayer P k x) r := by
  unfold patchGradDoubleLayer; rfl

/-! ### Gauss divergence reduction (Eqs. `(2)`–`(4)`) -/

private lemma contDiff_normSq_sub (w₀ : ℂ) :
    ContDiff ℝ 1 (fun w : ℂ ↦ (w.re - w₀.re) ^ 2 + (w.im - w₀.im) ^ 2) :=
  ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
    ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
private lemma contDiffOn_rad3D (w₀ : ℂ) (h : ℝ) {U : Set ℂ}
    (hne : ∀ w ∈ U, (w.re - w₀.re) ^ 2 + (w.im - w₀.im) ^ 2 + h ^ 2 ≠ 0) : ContDiffOn ℝ 1
      (fun w : ℂ ↦ (Real.sqrt ((w.re - w₀.re) ^ 2 + (w.im - w₀.im) ^ 2 + h ^ 2) : ℂ)) U :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn
    (((contDiff_normSq_sub w₀).add contDiff_const).contDiffOn.sqrt hne)

private noncomputable def smoothKernelCofactor (k : ℝ) (w₀ : ℂ) (h : ℝ) (w : ℂ) : ℂ :=
  let R := Real.sqrt ((w.re - w₀.re) ^ 2 + (w.im - w₀.im) ^ 2 + h ^ 2)
  (Complex.exp (Complex.I * (k : ℂ) * ((|h| : ℝ) : ℂ)) /
    (4 * (Real.pi : ℂ) * ((R : ℂ) + ((|h| : ℝ) : ℂ)))) *
    dslope Complex.exp 0 (Complex.I * (k : ℂ) * ((R : ℂ) - ((|h| : ℝ) : ℂ)))

private theorem contDiffOn_smoothKernelCofactor (k : ℝ) (w₀ : ℂ) {h : ℝ} (hh : h ≠ 0) :
    ContDiffOn ℝ 1 (smoothKernelCofactor k w₀ h) Set.univ := by
  have hradC := contDiffOn_rad3D w₀ h (U := Set.univ) fun w _ ↦ by
    have := sq_pos_of_ne_zero hh; linarith [sq_nonneg (w.re - w₀.re), sq_nonneg (w.im - w₀.im)]
  have hdslope : ContDiff ℝ 1 (dslope Complex.exp 0) :=
    (AnalyticOnNhd.contDiff (fun _ _ ↦ analyticAt_cexp.dslope 0) (n := 1)).restrict_scalars ℝ
  have ha : ContDiffOn ℝ 1 (fun _ : ℂ ↦ ((|h| : ℝ) : ℂ)) Set.univ := contDiffOn_const
  have hinv := ((contDiffOn_const (c := 4 * (Real.pi : ℂ))).mul (hradC.add ha)).inv fun w _ ↦
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (by exact_mod_cast (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (abs_pos.mpr hh)).ne')
  refine (((contDiffOn_const (c := Complex.exp (Complex.I * (k : ℂ) * ((|h| : ℝ) : ℂ)))).mul
    hinv).mul (hdslope.comp_contDiffOn
      ((contDiffOn_const (c := Complex.I * (k : ℂ))).mul (hradC.sub ha)))).congr fun w _ ↦ ?_
  dsimp only [Function.comp_apply, Pi.inv_apply, smoothKernelCofactor]; rw [div_eq_mul_inv]

private theorem smoothKernelCofactor_eq_radialDivergenceKernel {k : ℝ} (hk : k ≠ 0) (w₀ : ℂ)
    {h : ℝ} (hh : h ≠ 0) {w : ℂ} (hw : w ≠ w₀) :
    smoothKernelCofactor k w₀ h w = radialDivergenceKernel k ‖w - w₀‖ h := by
  let u := (w - w₀).re; let v := (w - w₀).im; let R := Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2)
  have hR_gt : |h| < R := by
    rw [← Real.sqrt_sq_eq_abs h, Real.sqrt_lt_sqrt_iff (sq_nonneg h)]
    linarith [show 0 < u ^ 2 + v ^ 2 by
      simpa [u, v, Complex.normSq_apply, sq] using Complex.normSq_pos.mpr (sub_ne_zero.mpr hw)]
  have h2 : ‖w - w₀‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [u, v, sq]
  have hdiff_sq : ((R : ℂ) + ((|h| : ℝ) : ℂ)) * ((R : ℂ) - ((|h| : ℝ) : ℂ)) =
      (‖w - w₀‖ : ℂ) ^ 2 := by
    exact_mod_cast show (R + |h|) * (R - |h|) = ‖w - w₀‖ ^ 2 by
      rw [← sq_sub_sq, Real.sq_sqrt (by positivity), sq_abs, h2]; ring
  rw [smoothKernelCofactor, radialDivergenceKernel_def,
    show Real.sqrt ((w.re - w₀.re) ^ 2 + (w.im - w₀.im) ^ 2 + h ^ 2) = R from rfl,
    show ‖w - w₀‖ ^ 2 + h ^ 2 = u ^ 2 + v ^ 2 + h ^ 2 by rw [h2], dslope_of_ne _ (mul_ne_zero
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk))
      (by exact_mod_cast (sub_pos.mpr hR_gt).ne')), slope_def_field, sub_zero, Complex.exp_zero,
    ← hdiff_sq, show Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) = Complex.exp (Complex.I *
      (k : ℂ) * ((|h| : ℝ) : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * ((R : ℂ) -
      ((|h| : ℝ) : ℂ))) by rw [← Complex.exp_add]; congr 1; ring]
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hk,
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    (by exact_mod_cast (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (abs_pos.mpr hh)).ne' :
      (R : ℂ) + ((|h| : ℝ) : ℂ) ≠ 0),
    (by exact_mod_cast (sub_pos.mpr hR_gt).ne' : (R : ℂ) - ((|h| : ℝ) : ℂ) ≠ 0)]

private theorem contDiffOn_radialDivergenceKernel (k : ℝ) (hk : k ≠ 0) (w₀ : ℂ) (h : ℝ) :
    ContDiffOn ℝ 1 (fun w : ℂ ↦ radialDivergenceKernel k ‖w - w₀‖ h) {w₀}ᶜ := by
  have hsq_pos : ∀ w ∈ ({w₀}ᶜ : Set ℂ), (w.re - w₀.re) ^ 2 + (w.im - w₀.im) ^ 2 ≠ 0 := fun w hw ↦
    by simpa [Complex.normSq_apply, sq] using (Complex.normSq_pos.mpr (sub_ne_zero.mpr hw)).ne'
  have hradC := contDiffOn_rad3D w₀ h (U := {w₀}ᶜ) fun w hw ↦ by
    have := lt_of_le_of_ne (by positivity) (hsq_pos w hw).symm; linarith [sq_nonneg h]
  have hnormC : ContDiffOn ℝ 1
      (fun w : ℂ ↦ (((w.re - w₀.re) ^ 2 + (w.im - w₀.im) ^ 2 : ℝ) : ℂ)) {w₀}ᶜ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiff_normSq_sub w₀).contDiffOn
  have hinv := ((contDiffOn_const (c := 4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))).mul hnormC).inv
    fun w hw ↦ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hk)) (by exact_mod_cast hsq_pos w hw)
  refine ((((AnalyticOnNhd.contDiff (fun _ _ ↦ analyticAt_cexp) (n := 1)).restrict_scalars
    ℝ).comp_contDiffOn ((contDiffOn_const (c := Complex.I * (k : ℂ))).mul hradC)).sub
    (contDiffOn_const (c := Complex.exp (Complex.I * (k : ℂ) * ((|h| : ℝ) : ℂ))))).mul
    hinv |>.congr fun w _ ↦ ?_
  have hn : ‖w - w₀‖ ^ 2 = (w.re - w₀.re) ^ 2 + (w.im - w₀.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]; ring
  rw [radialDivergenceKernel_def, ← Complex.ofReal_pow, hn, div_eq_mul_inv, Function.comp_apply,
    Pi.inv_apply]

private lemma contDiffOn_proj_mul (L : ℂ →L[ℝ] ℝ) {U : Set ℂ} {g : ℂ → ℂ} (w₀ : ℂ)
    (hg : ContDiffOn ℝ 1 g U) : ContDiffOn ℝ 1 (fun w : ℂ ↦ (L (w - w₀) : ℂ) * g w) U :=
  (Complex.ofRealCLM.contDiff.comp (L.contDiff.comp
    (contDiff_id.sub contDiff_const))).contDiffOn.mul hg
private lemma deriv_cofactor_slice {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {w₀ w : ℂ}
    (hwU : w ∈ U) (hwne : w ≠ w₀) (k h : ℝ)
    (hge : ∀ z ∈ U \ {w₀}, g z = radialDivergenceKernel k ‖z - w₀‖ h)
    {F : ℂ → ℂ} (hdF : DifferentiableAt ℝ F w) {γ : ℝ → ℂ} {t₀ : ℝ} (hγt : γ t₀ = w)
    {e : ℂ} (hdγ : HasDerivAt γ e t₀) (hval : ∀ t, F (γ t) = (t : ℂ) * g (γ t))
    (r2 : ℝ → ℝ) (hr2 : ∀ t, ‖γ t - w₀‖ = Real.sqrt (r2 t)) :
    fderiv ℝ F w e =
      deriv (fun t : ℝ ↦ (t : ℂ) * radialDivergenceKernel k (Real.sqrt (r2 t)) h) t₀ := by
  have hev : (F ∘ γ) =ᶠ[𝓝 t₀] fun t : ℝ ↦
      (t : ℂ) * radialDivergenceKernel k (Real.sqrt (r2 t)) h := by
    filter_upwards [hdγ.continuousAt.preimage_mem_nhds
      ((hU.sdiff isClosed_singleton).mem_nhds (by rw [hγt]; exact ⟨hwU, hwne⟩))] with t ht
    simp only [Function.comp_apply, hval, hge _ ht, hr2]
  have hdFγ : DifferentiableAt ℝ F (γ t₀) := by rwa [hγt]
  have h1 := (hdFγ.hasFDerivAt.comp_hasDerivAt t₀ hdγ).deriv
  rw [hγt, hev.deriv_eq] at h1; exact h1.symm

private theorem surfaceDiv_of_cofactor_ne {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    {k : ℝ} (hk : k ≠ 0) (r : Vec3) {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : ContDiffOn ℝ 1 g U) (hge : ∀ w ∈ U \ {patchOriginW P r},
      g w = radialDivergenceKernel k ‖w - patchOriginW P r‖ (patchHeight P r))
    {w : ℂ} (hwU : w ∈ U) (hwne : w ≠ patchOriginW P r) :
    fderiv ℝ (fun z : ℂ ↦ ((z - patchOriginW P r).re : ℂ) * g z) w 1 +
      fderiv ℝ (fun z : ℂ ↦ ((z - patchOriginW P r).im : ℂ) * g z) w Complex.I =
      helmholtzGreen k r (P.embed w) := by
  let w₀ := patchOriginW P r; let h := patchHeight P r
  let u := (w - w₀).re; let v := (w - w₀).im
  let F₁ : ℂ → ℂ := fun z ↦ ((z - w₀).re : ℂ) * g z
  let F₂ : ℂ → ℂ := fun z ↦ ((z - w₀).im : ℂ) * g z
  let γ₁ : ℝ → ℂ := fun t ↦ (⟨w₀.re, w.im⟩ : ℂ) + (t : ℂ)
  let γ₂ : ℝ → ℂ := fun t ↦ (⟨w.re, w₀.im⟩ : ℂ) + (t : ℂ) * Complex.I
  have h1 := deriv_cofactor_slice hU hwU hwne k h hge (F := F₁)
    (((contDiffOn_proj_mul Complex.reCLM w₀ hg).contDiffAt (hU.mem_nhds hwU)).differentiableAt
      (by simp)) (by apply Complex.ext <;> simp [γ₁, u] : γ₁ u = w)
    (by simpa [γ₁] using (hasDerivAt_id u).ofReal_comp.const_add (⟨w₀.re, w.im⟩ : ℂ))
    (fun t ↦ by simp [F₁, γ₁]) (fun t ↦ t ^ 2 + v ^ 2) fun t ↦ by
      rw [Complex.norm_def, Complex.normSq_apply, show (γ₁ t - w₀).re = t by simp [γ₁],
        show (γ₁ t - w₀).im = v by simp [γ₁, v], ← sq, ← sq]
  have h2 := deriv_cofactor_slice hU hwU hwne k h hge (F := F₂)
    (((contDiffOn_proj_mul Complex.imCLM w₀ hg).contDiffAt (hU.mem_nhds hwU)).differentiableAt
      (by simp)) (by apply Complex.ext <;> simp [γ₂, v] : γ₂ v = w)
    (by simpa [γ₂] using
      ((hasDerivAt_id v).ofReal_comp.mul_const Complex.I).const_add (⟨w.re, w₀.im⟩ : ℂ))
    (fun t ↦ by simp [F₂, γ₂]) (fun t ↦ u ^ 2 + t ^ 2) fun t ↦ by
      rw [Complex.norm_def, Complex.normSq_apply, show (γ₂ t - w₀).re = u by simp [γ₂, u],
        show (γ₂ t - w₀).im = t by simp [γ₂], ← sq, ← sq]
  have huv : u ^ 2 + v ^ 2 ≠ 0 := by
    simpa [u, v, Complex.normSq_apply, sq] using (Complex.normSq_pos.mpr (sub_ne_zero.mpr hwne)).ne'
  rw [h1, h2, (planar_radial_divergence k u v h (hk := hk) huv).2.2, helmholtzGreen_def,
    norm_sub_patch_embed]; rfl

private theorem surfaceFlux_integrand_eq {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) (g : ℂ → ℂ) (j : Fin n) (s : ℝ)
    (hge : ∀ w, w ≠ patchOriginW P r →
      g w = radialDivergenceKernel k ‖w - patchOriginW P r‖ (patchHeight P r)) :
    let w₀ := patchOriginW P r
    let segS : ℝ → ℂ := fun t ↦
      P.vertices2D j + ((t / P.edgeLength j : ℝ) : ℂ) * (P.vertices2D (j + 1) - P.vertices2D j)
    ((segS s - w₀).re : ℂ) * g (segS s) * (inner ℝ (P.edgeOutNormal j) P.frame.e₁ : ℂ) +
      ((segS s - w₀).im : ℂ) * g (segS s) * (inner ℝ (P.edgeOutNormal j) P.frame.e₂ : ℂ) =
      (-(localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r : ℂ)) *
        radialDivergenceKernel k (Real.sqrt ((s - localX (P.vertex3D j) (P.vertex3D (j + 1)) r) ^ 2
          + localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ^ 2))
          |patchHeight P r| := by
  intro w₀ segS; let Δw := P.vertices2D (j + 1) - P.vertices2D j
  let x' := localX (P.vertex3D j) (P.vertex3D (j + 1)) r
  let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
  have hsub_frame : P.vertex3D (j + 1) - P.vertex3D j =
      Δw.re • P.frame.e₁ + Δw.im • P.frame.e₂ := by
    simp only [P.vertex3D_apply, P.embed_apply, Δw, Complex.sub_re, Complex.sub_im, sub_smul]; abel
  have hembed : P.embed (segS s) =
      P.vertex3D j + s • edgeTangent (P.vertex3D j) (P.vertex3D (j + 1)) := by
    rw [edgeTangent_eq, ← P.edgeLength_def j, hsub_frame, P.embed_apply, P.vertex3D_apply,
      P.embed_apply]
    simp only [segS, Δw, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, add_smul, smul_add,
      smul_smul, div_eq_mul_inv, one_mul, mul_assoc]; abel
  have hρ_sq : ‖segS s - w₀‖ ^ 2 = (s - x') ^ 2 + z' ^ 2 := by
    rw [← norm_inPlaneVec_patch_embed, hembed, norm_inPlaneVec_segment_sq P.frame.norm_normal
      (P.vertex3D_ne_succ j) (by rw [hsub_frame, inner_add_right, inner_smul_right,
        inner_smul_right, P.frame.inner_normal_e₁, P.frame.inner_normal_e₂]; simp)]
  have hc : ((segS s - w₀).re : ℂ) * (inner ℝ (P.edgeOutNormal j) P.frame.e₁ : ℂ) +
      ((segS s - w₀).im : ℂ) * (inner ℝ (P.edgeOutNormal j) P.frame.e₂ : ℂ) = -(z' : ℂ) := by
    exact_mod_cast (by rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      ← inPlaneVec_patch_embed, show P.edgeOutNormal j = edgeOutNormal P.frame.normal
        (P.vertex3D j) (P.vertex3D (j + 1)) from rfl, hembed, inner_edgeOutNormal_inPlaneVec] :
      (segS s - w₀).re * inner ℝ (P.edgeOutNormal j) P.frame.e₁ +
        (segS s - w₀).im * inner ℝ (P.edgeOutNormal j) P.frame.e₂ = -z')
  rw [show ((segS s - w₀).re : ℂ) * g (segS s) * (inner ℝ (P.edgeOutNormal j) P.frame.e₁ : ℂ) +
      ((segS s - w₀).im : ℂ) * g (segS s) * (inner ℝ (P.edgeOutNormal j) P.frame.e₂ : ℂ) =
      (-(z' : ℂ)) * g (segS s) by linear_combination g (segS s) * hc]
  by_cases hne : segS s = w₀
  · rw [show ‖segS s - w₀‖ ^ 2 = 0 by simp [hne]] at hρ_sq
    have hz' : localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r = 0 := by
      nlinarith [sq_nonneg (s - x'), sq_nonneg z']
    dsimp only [z']; rw [hz']; simp
  · rw [hge _ hne, ← hρ_sq, Real.sqrt_sq (norm_nonneg _), radialDivergenceKernel_def,
      radialDivergenceKernel_def, sq_abs, abs_abs]

private theorem patchSingleLayer_eq_sum_segmentIntegralI_of_offSet {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hdom : patchHeight P r ≠ 0 ∨ patchOriginW P r ∉ patchHull P) :
    patchSingleLayer P k r = ∑ j : Fin n, segmentIntegralI k (P.edgeLength j)
      (localX (P.vertex3D j) (P.vertex3D (j + 1)) r) |patchHeight P r|
      (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) := by
  rw [patchSingleLayer_def, BoundaryElement.setIntegral_flatPolygonPatch_surface3D]
  let w₀ := patchOriginW P r; let h := patchHeight P r
  have hreduce : ∀ {U : Set ℂ} (hU : IsOpen U) (hreg : patchHull P ⊆ U)
      (g : ℂ → ℂ) (_ : ContDiffOn ℝ 1 g U)
      (_ : ∀ w ∈ U \ {w₀}, g w = radialDivergenceKernel k ‖w - w₀‖ h)
      (_ : ∀ w, w ≠ w₀ → g w = radialDivergenceKernel k ‖w - w₀‖ h),
      (∫ w in P.interior2D, helmholtzGreen k r (P.embed w)) = ∑ j : Fin n, segmentIntegralI k
        (P.edgeLength j) (localX (P.vertex3D j) (P.vertex3D (j + 1)) r) |h|
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) := by
    intro U hU hreg g hg hgeU hgeAll
    have hdiv := BoundaryElement.integral_surfaceDiv_complex_flatPolygonPatch P hU hreg
      (contDiffOn_proj_mul Complex.reCLM w₀ hg) (contDiffOn_proj_mul Complex.imCLM w₀ hg)
    dsimp only [Complex.reCLM_apply, Complex.imCLM_apply] at hdiv
    rw [setIntegral_congr_ae (measurableSet_flatPolygonPatch_interior2D P)
      ((by rw [ae_iff]; simp [measure_singleton] : ∀ᵐ w ∂(volume : Measure ℂ), w ≠ w₀).mono
        fun w hwne hwD ↦
          (surfaceDiv_of_cofactor_ne P hk r hU hg hgeU (hreg hwD.1) hwne).symm), hdiv.2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [segmentIntegralI_eq]
    exact intervalIntegral.integral_congr fun s _ ↦ surfaceFlux_integrand_eq P k r g j s hgeAll
  rcases hdom with hh | hw_out
  · exact hreduce isOpen_univ (Set.subset_univ _) (smoothKernelCofactor k w₀ h)
      (contDiffOn_smoothKernelCofactor k w₀ hh)
      (fun _ hw ↦ smoothKernelCofactor_eq_radialDivergenceKernel hk w₀ hh hw.2)
      (fun _ hne ↦ smoothKernelCofactor_eq_radialDivergenceKernel hk w₀ hh hne)
  · exact hreduce isOpen_compl_singleton (fun w hw hweq ↦
        hw_out ((Set.mem_singleton_iff.mp hweq : w = patchOriginW P r) ▸ hw))
      (fun w ↦ radialDivergenceKernel k ‖w - w₀‖ h)
      (contDiffOn_radialDivergenceKernel k hk w₀ h) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private theorem patchHeight_add_smul_normal {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (r : Vec3) (c : ℝ) : patchHeight P (r + c • P.frame.normal) = patchHeight P r + c := by
  rw [patchHeight_def, localH_eq, show r + c • P.frame.normal - P.origin =
    (r - P.origin) + c • P.frame.normal by abel, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, P.frame.norm_normal, one_pow, mul_one, patchHeight_def, localH_eq]

private theorem patchOriginW_add_smul_normal {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (r : Vec3) (c : ℝ) : patchOriginW P (r + c • P.frame.normal) = patchOriginW P r := by
  rw [patchOriginW_def, patchOriginW_def, show r + c • P.frame.normal - P.origin =
    (r - P.origin) + c • P.frame.normal by abel]
  apply Complex.ext <;> simp [inner_add_right, inner_smul_right]

private theorem localX_add_smul_normal {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (j : Fin n) (r : Vec3) (c : ℝ) :
    localX (P.vertex3D j) (P.vertex3D (j + 1)) (r + c • P.frame.normal) =
      localX (P.vertex3D j) (P.vertex3D (j + 1)) r := by
  have horth : inner ℝ (edgeTangent (P.vertex3D j) (P.vertex3D (j + 1))) P.frame.normal = 0 := by
    rw [real_inner_comm]
    exact P.inner_normal_edgeUnitTangent j
  rw [localX_def, localX_def, show r + c • P.frame.normal - P.vertex3D j =
    (r - P.vertex3D j) + c • P.frame.normal by abel, inner_add_right, inner_smul_right, horth,
    mul_zero, add_zero]

private theorem localZ'_add_smul_normal {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (j : Fin n) (r : Vec3) (c : ℝ) :
    localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) (r + c • P.frame.normal) =
      localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r := by
  rw [localZ'_def, localZ'_def, show r + c • P.frame.normal - P.vertex3D j =
    (r - P.vertex3D j) + c • P.frame.normal by abel, inner_add_right, inner_smul_right,
    inner_edgeOutNormal_normal, mul_zero, add_zero]

private theorem continuous_segmentIntegralI_y' {k : ℝ} (hk : k ≠ 0) (l x' z' : ℝ) :
    Continuous fun y' : ℝ ↦ segmentIntegralI k l x' y' z' := by
  by_cases hz : z' = 0
  · subst hz
    simp only [segmentIntegralI_eq, Complex.ofReal_zero, neg_zero, zero_mul,
      intervalIntegral.integral_zero]
    exact continuous_const
  · simp only [segmentIntegralI_eq, radialDivergenceKernel_def]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 l
    have hρ2 : Continuous fun q : ℝ × ℝ ↦ ((q.2 - x') ^ 2 + z' ^ 2 : ℝ) :=
      ((continuous_snd.sub continuous_const).pow 2).add continuous_const
    have hρ : Continuous fun q : ℝ × ℝ ↦ Real.sqrt ((q.2 - x') ^ 2 + z' ^ 2) := hρ2.sqrt
    have hR : Continuous fun q : ℝ × ℝ ↦
        (Real.sqrt (Real.sqrt ((q.2 - x') ^ 2 + z' ^ 2) ^ 2 + q.1 ^ 2) : ℂ) :=
      Complex.continuous_ofReal.comp (((hρ.pow 2).add (continuous_fst.pow 2)).sqrt)
    have hnum : Continuous fun q : ℝ × ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) *
          (Real.sqrt (Real.sqrt ((q.2 - x') ^ 2 + z' ^ 2) ^ 2 + q.1 ^ 2) : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * ((|q.1| : ℝ) : ℂ)) :=
      ((continuous_const.mul hR).cexp).sub
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst.abs)).cexp)
    have hden : Continuous fun q : ℝ × ℝ ↦
        4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
          (Real.sqrt ((q.2 - x') ^ 2 + z' ^ 2) : ℂ) ^ 2 :=
      continuous_const.mul ((Complex.continuous_ofReal.comp hρ).pow 2)
    have hden_ne : ∀ q : ℝ × ℝ,
        4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
          (Real.sqrt ((q.2 - x') ^ 2 + z' ^ 2) : ℂ) ^ 2 ≠ 0 := fun q ↦ by
      have hpos : 0 < (q.2 - x') ^ 2 + z' ^ 2 := by
        linarith [sq_nonneg (q.2 - x'), sq_pos_of_ne_zero hz]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hk))
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)))
    exact continuous_const.mul (hnum.div hden hden_ne)

private theorem continuousAt_helmholtzGreen_embed {n : ℕ}
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) {r : Vec3} {w : ℂ}
    (hw : w ≠ patchOriginW P r) :
    ContinuousAt (fun x : Vec3 ↦ helmholtzGreen k x (P.embed w)) r := by
  have hw_pos : 0 < ‖w - patchOriginW P r‖ := norm_sub_pos_iff.mpr hw
  have hR_ge : ‖w - patchOriginW P r‖ ≤ ‖r - P.embed w‖ := by
    rw [norm_sub_patch_embed, ← Real.sqrt_sq hw_pos.le, Real.sqrt_le_sqrt_iff (by positivity)]
    have hn : ‖w - patchOriginW P r‖ ^ 2 =
        (w.re - (patchOriginW P r).re) ^ 2 + (w.im - (patchOriginW P r).im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]; ring
    linarith [sq_nonneg (patchHeight P r)]
  have hne : r ≠ P.embed w := sub_ne_zero.mp (norm_pos_iff.mp (hw_pos.trans_le hR_ge))
  have hnorm : Continuous fun x : Vec3 ↦ (‖x - P.embed w‖ : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_id.sub continuous_const).norm
  have hden_ne : 4 * (Real.pi : ℂ) * (‖r - P.embed w‖ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  simpa only [helmholtzGreen_def] using
    ((Continuous.cexp (continuous_const.fun_mul hnorm)).continuousAt.div₀
      (continuous_const.fun_mul hnorm).continuousAt hden_ne)

private theorem tendsto_finset_sum_loc {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ}
    {l : ι → ℂ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (l i))) :
    Filter.Tendsto (fun m : ℕ ↦ ∑ i ∈ s, f i m) Filter.atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- **Eq. `(3)`**: Reduction of `patchSingleLayer P k r` via Gauss divergence (`(2) -> (3)`),
valid for all `r : Vec3` (including `r ∈ P.surface3D`). -/
theorem patchSingleLayer_eq_sum_segmentIntegralI {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3) :
    patchSingleLayer P k r = ∑ j : Fin n, segmentIntegralI k (P.edgeLength j)
      (localX (P.vertex3D j) (P.vertex3D (j + 1)) r) |patchHeight P r|
      (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) := by
  by_cases hh : patchHeight P r = 0
  · let rSeq : ℕ → Vec3 := fun m ↦ r + (((m : ℝ) + 1)⁻¹) • P.frame.normal
    have hc : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hrSeq : Filter.Tendsto rSeq Filter.atTop (𝓝 r) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := r)).add (hc.smul (tendsto_const_nhds (x := P.frame.normal)))
    have hLHS : Filter.Tendsto (fun m : ℕ ↦ patchSingleLayer P k (rSeq m)) Filter.atTop
        (𝓝 (patchSingleLayer P k r)) := by
      simp_rw [patchSingleLayer_def, BoundaryElement.setIntegral_flatPolygonPatch_surface3D]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun w : ℂ ↦ (4 * Real.pi * ‖w - patchOriginW P r‖)⁻¹)
        (fun m ↦ (measurable_helmholtzGreen_embed P k (rSeq m)).aestronglyMeasurable)
        (integrableOn_inv_norm_sub_interior2D P (patchOriginW P r)) ?_ ?_
      · intro m
        refine ae_restrict_of_ae ?_
        filter_upwards [(by rw [ae_iff]; simp [measure_singleton] :
          ∀ᵐ w ∂(volume : Measure ℂ), w ≠ patchOriginW P r)] with w hw
        have hne : w ≠ patchOriginW P (rSeq m) := by rwa [patchOriginW_add_smul_normal]
        have hle := norm_helmholtzGreen_embed_le P k (rSeq m) hne
        rwa [patchOriginW_add_smul_normal] at hle
      · refine ae_restrict_of_ae ?_
        filter_upwards [(by rw [ae_iff]; simp [measure_singleton] :
          ∀ᵐ w ∂(volume : Measure ℂ), w ≠ patchOriginW P r)] with w hw
        exact (continuousAt_helmholtzGreen_embed P k hw).tendsto.comp hrSeq
    have hEq : ∀ m : ℕ, patchSingleLayer P k (rSeq m) = ∑ j : Fin n, segmentIntegralI k
        (P.edgeLength j) (localX (P.vertex3D j) (P.vertex3D (j + 1)) r) (((m : ℝ) + 1)⁻¹)
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) := fun m ↦ by
      have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      have hm_h : patchHeight P (rSeq m) = ((m : ℝ) + 1)⁻¹ := by
        rw [patchHeight_add_smul_normal, hh, zero_add]
      have hm_ne : patchHeight P (rSeq m) ≠ 0 := hm_h ▸ hm_pos.ne'
      have h0 := patchSingleLayer_eq_sum_segmentIntegralI_of_offSet P hk (rSeq m) (Or.inl hm_ne)
      rw [hm_h, abs_of_pos hm_pos] at h0
      dsimp only [rSeq] at h0
      simp_rw [localX_add_smul_normal, localZ'_add_smul_normal] at h0
      exact h0
    have hRHS : Filter.Tendsto (fun m : ℕ ↦ ∑ j : Fin n, segmentIntegralI k (P.edgeLength j)
        (localX (P.vertex3D j) (P.vertex3D (j + 1)) r) (((m : ℝ) + 1)⁻¹)
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) Filter.atTop
        (𝓝 (∑ j : Fin n, segmentIntegralI k (P.edgeLength j)
          (localX (P.vertex3D j) (P.vertex3D (j + 1)) r) |patchHeight P r|
          (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))) := by
      rw [hh, abs_zero]
      exact tendsto_finset_sum_loc Finset.univ fun j _ ↦
        (continuous_segmentIntegralI_y' hk _ _ _).continuousAt.tendsto.comp hc
    exact tendsto_nhds_unique (hLHS.congr fun m ↦ hEq m) hRHS
  · exact patchSingleLayer_eq_sum_segmentIntegralI_of_offSet P hk r (Or.inl hh)

/-- Extension of `segmentIntegralI_eq_sub` to all $z' \in \mathbb{R}$, including $z' = 0$. -/
theorem segmentIntegralI_eq_sub_all (k l x' y' z' : ℝ) (hy : 0 ≤ y') :
    segmentIntegralI k l x' y' z' =
      exactPrimitiveH k (l - x') y' z' - exactPrimitiveH k (-x') y' z' := by
  by_cases hz : z' = 0
  · subst hz; simp [segmentIntegralI_eq, exactPrimitiveH_eq]
  · exact segmentIntegralI_eq_sub k l x' y' z' hy (hz := hz)

/-- **Eq. `(4)`**: Exact primitive difference expansion of `patchSingleLayer P k r`,
valid for all `r : Vec3` (including `r ∈ P.surface3D`). -/
theorem patchSingleLayer_eq_sum_exactPrimitiveH {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3) :
    patchSingleLayer P k r = ∑ j : Fin n, (exactPrimitiveH k
      (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r) |patchHeight P r|
      (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) -
      exactPrimitiveH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) |patchHeight P r|
      (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  rw [patchSingleLayer_eq_sum_segmentIntegralI P hk r]
  exact Finset.sum_congr rfl fun j _ ↦ segmentIntegralI_eq_sub_all k _ _ _ _ (abs_nonneg _)

/-- Non-vacuity witness for Eqs. `(3)` and `(4)` on `[0, 1] × [0, 1]` at `r = (2, 3, 1)`. -/
theorem unitSquare_patchSingleLayer_eq_sum {k : ℝ} (hk : k ≠ 0) :
    ∃ P : BoundaryElement.FlatPolygonPatch 4,
      let r : Vec3 := WithLp.toLp 2 ![2, 3, 1]
      patchHeight P r = 1 ∧
      patchSingleLayer P k r = ∑ j : Fin 4, segmentIntegralI k (P.edgeLength j)
        (localX (P.vertex3D j) (P.vertex3D (j + 1)) r) (1 : ℝ)
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) ∧
      patchSingleLayer P k r = ∑ j : Fin 4, (exactPrimitiveH k
        (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r) (1 : ℝ)
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) -
        exactPrimitiveH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) (1 : ℝ)
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  obtain ⟨P, horig, hnorm, _⟩ := BoundaryElement.exists_flatPolygonPatch_unitSquare
  let r : Vec3 := WithLp.toLp 2 ![2, 3, 1]
  have hh : patchHeight P r = 1 := by
    rw [patchHeight_def, localH_eq, horig, hnorm, sub_zero, inner_eq_coords]; simp [r]
  have habs : |patchHeight P r| = 1 := by rw [hh, abs_one]
  have h1 := patchSingleLayer_eq_sum_segmentIntegralI P hk r
  have h2 := patchSingleLayer_eq_sum_exactPrimitiveH P hk r
  exact ⟨P, hh, by simpa only [habs] using h1, by simpa only [habs] using h2⟩

/-- Non-vacuity self-panel witness for Eqs. `(3)` and `(4)` on `[0, 1] × [0, 1]` at the center
point `r = (1/2, 1/2, 0) ∈ P.surface3D` where `patchHeight P r = 0`. -/
theorem unitSquare_selfPanel_patchSingleLayer_eq_sum {k : ℝ} (hk : k ≠ 0) :
    ∃ P : BoundaryElement.FlatPolygonPatch 4,
      let r : Vec3 := WithLp.toLp 2 ![1 / 2, 1 / 2, 0]
      r ∈ P.surface3D ∧
      patchHeight P r = 0 ∧
      IntegrableOn (fun r' ↦ helmholtzGreen k r r') P.surface3D
        (euclideanHausdorffMeasure 2) ∧
      patchSingleLayer P k r = ∑ j : Fin 4, segmentIntegralI k (P.edgeLength j)
        (localX (P.vertex3D j) (P.vertex3D (j + 1)) r) (0 : ℝ)
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) ∧
      patchSingleLayer P k r = ∑ j : Fin 4, (exactPrimitiveH k
        (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r) (0 : ℝ)
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) -
        exactPrimitiveH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) (0 : ℝ)
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  obtain ⟨P₀, _, _, hv0, hv1, hv2, hv3⟩ := BoundaryElement.exists_flatPolygonPatch_unitSquare
  let F : BoundaryElement.RightHandedFrame3D :=
    { e₁ := WithLp.toLp 2 ![1, 0, 0]
      e₂ := WithLp.toLp 2 ![0, 1, 0]
      normal := WithLp.toLp 2 ![0, 0, 1]
      norm_e₁ := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
      norm_e₂ := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
      norm_normal := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
      inner_e₁_e₂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]
      inner_e₁_normal := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]
      inner_e₂_normal := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]
      cross_e₁_e₂ := by ext i; fin_cases i <;> simp [crossProduct] }
  let P : BoundaryElement.FlatPolygonPatch 4 :=
    { hn := P₀.hn, frame := F, origin := 0, vertices2D := P₀.vertices2D,
      simple := P₀.simple, positivelyOriented := P₀.positivelyOriented }
  let γ := BoundaryElement.polygonalLoop 4 P.hn P.vertices2D
  have hseg0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = (t : ℂ) := fun t ht ↦ by
    have h := BoundaryElement.polygonalLoop_eq_on_segment 4 P.hn P.vertices2D 0 (by simpa using ht)
    change γ t = P.vertices2D 0 + ((t - ((0 : Fin 4).1 : ℝ) : ℝ) : ℂ) *
      (P.vertices2D (0 + 1) - P.vertices2D 0) at h
    have h0 : P.vertices2D 0 = 0 := hv0; have h1 : P.vertices2D (0 + 1) = 1 := hv1
    rw [h, h0, h1]; simp
  have hseg1 : ∀ t ∈ Set.Icc (1 : ℝ) 2, γ t = 1 + ((t - 1 : ℝ) : ℂ) * Complex.I := fun t ht ↦ by
    have ht' : t ∈ Set.Icc ((1 : Fin 4).1 : ℝ) (((1 : Fin 4).1 : ℝ) + 1) := by
      simpa using (show t ∈ Set.Icc (1 : ℝ) (1 + 1) by norm_num; exact ht)
    have h := BoundaryElement.polygonalLoop_eq_on_segment 4 P.hn P.vertices2D 1 ht'
    change γ t = P.vertices2D 1 + ((t - ((1 : Fin 4).1 : ℝ) : ℝ) : ℂ) *
      (P.vertices2D (1 + 1) - P.vertices2D 1) at h
    have h1 : P.vertices2D 1 = 1 := hv1; have h2 : P.vertices2D (1 + 1) = 1 + Complex.I := hv2
    rw [h, h1, h2]; simp
  have hseg2 : ∀ t ∈ Set.Icc (2 : ℝ) 3, γ t = (1 + Complex.I) - ((t - 2 : ℝ) : ℂ) :=
    fun t ht ↦ by
      have ht' : t ∈ Set.Icc ((2 : Fin 4).1 : ℝ) (((2 : Fin 4).1 : ℝ) + 1) := by
        simpa using (show t ∈ Set.Icc (2 : ℝ) (2 + 1) by norm_num; exact ht)
      have h := BoundaryElement.polygonalLoop_eq_on_segment 4 P.hn P.vertices2D 2 ht'
      change γ t = P.vertices2D 2 + ((t - ((2 : Fin 4).1 : ℝ) : ℝ) : ℂ) *
        (P.vertices2D (2 + 1) - P.vertices2D 2) at h
      have h2 : P.vertices2D 2 = 1 + Complex.I := hv2; have h3 : P.vertices2D (2 + 1) = Complex.I :=
        hv3
      rw [h, h2, h3]; norm_num; ring
  have hseg3 : ∀ t ∈ Set.Icc (3 : ℝ) 4, γ t = Complex.I - ((t - 3 : ℝ) : ℂ) * Complex.I :=
    fun t ht ↦ by
      have ht' : t ∈ Set.Icc ((3 : Fin 4).1 : ℝ) (((3 : Fin 4).1 : ℝ) + 1) := by
        simpa using (show t ∈ Set.Icc (3 : ℝ) (3 + 1) by norm_num; exact ht)
      have h := BoundaryElement.polygonalLoop_eq_on_segment 4 P.hn P.vertices2D 3 ht'
      change γ t = P.vertices2D 3 + ((t - ((3 : Fin 4).1 : ℝ) : ℝ) : ℂ) *
        (P.vertices2D (3 + 1) - P.vertices2D 3) at h
      have h3 : P.vertices2D 3 = Complex.I := hv3; have h0 : P.vertices2D (3 + 1) = 0 := hv0
      rw [h, h3, h0]; norm_num; ring
  let S : Set ℂ := (Complex.re ⁻¹' Set.Ioo 0 1) ∩ (Complex.im ⁻¹' Set.Ioo 0 1)
  let S_cl : Set ℂ := (Complex.re ⁻¹' Set.Icc 0 1) ∩ (Complex.im ⁻¹' Set.Icc 0 1)
  have hS_open : IsOpen S :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hS_cl_closed : IsClosed S_cl :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  have hS_bd : Bornology.IsBounded S := (Metric.isBounded_iff_subset_ball 0).mpr ⟨2, fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg z) (by positivity),
      Complex.sq_norm, Complex.normSq_apply]
    nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]⟩
  have hS_sub : S ⊆ S_cl := fun w hw ↦ ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩
  have hfr : frontier S ⊆ γ '' Set.Icc 0 (4 : ℝ) := fun z hz ↦ by
    rw [frontier, hS_open.interior_eq] at hz
    have hz_cl : z ∈ S_cl := closure_minimal hS_sub hS_cl_closed hz.1
    have hnot : ¬ ((0 < z.re ∧ z.re < 1) ∧ (0 < z.im ∧ z.im < 1)) := hz.2
    rcases eq_or_lt_of_le hz_cl.1.1 with hre0 | hre0
    · refine ⟨4 - z.im, ⟨by linarith [hz_cl.2.2], by linarith [hz_cl.2.1]⟩, ?_⟩
      rw [hseg3 _ ⟨by linarith [hz_cl.2.2], by linarith [hz_cl.2.1]⟩]
      apply Complex.ext <;> simp [← hre0]; ring
    · rcases eq_or_lt_of_le hz_cl.1.2 with hre1 | hre1
      · refine ⟨1 + z.im, ⟨by linarith [hz_cl.2.1], by linarith [hz_cl.2.2]⟩, ?_⟩
        rw [hseg1 _ ⟨by linarith [hz_cl.2.1], by linarith [hz_cl.2.2]⟩]
        apply Complex.ext <;> simp [hre1]
      · rcases eq_or_lt_of_le hz_cl.2.1 with him0 | him0
        · refine ⟨z.re, ⟨hz_cl.1.1, by linarith [hz_cl.1.2]⟩, ?_⟩
          rw [hseg0 _ ⟨hz_cl.1.1, hz_cl.1.2⟩]
          apply Complex.ext <;> simp [← him0]
        · have him1 : z.im = 1 := by
            by_contra hne
            exact hnot ⟨⟨hre0, hre1⟩, ⟨him0, lt_of_le_of_ne hz_cl.2.2 hne⟩⟩
          refine ⟨3 - z.re, ⟨by linarith [hz_cl.1.2], by linarith [hz_cl.1.1]⟩, ?_⟩
          rw [hseg2 _ ⟨by linarith [hz_cl.1.2], by linarith [hz_cl.1.1]⟩]
          apply Complex.ext <;> simp [him1]; ring
  let w₀ : ℂ := (1 / 2 : ℝ) + (1 / 2 : ℝ) * Complex.I
  have hw₀_S : w₀ ∈ S := by dsimp [S, w₀]; constructor <;> constructor <;> norm_num
  have hw₀_hull : w₀ ∈ TauCeti.filledHull (γ '' Set.Icc 0 (4 : ℝ)) :=
    TauCeti.subset_filledHull_of_frontier_subset hS_bd hfr hw₀_S
  have hw₀_not : w₀ ∉ γ '' Set.Icc 0 (4 : ℝ) := by
    rintro ⟨t, ht, hγt⟩
    have hre := congrArg Complex.re hγt
    have him := congrArg Complex.im hγt
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [hseg0 t ⟨ht.1, ht1⟩] at him; simp [w₀] at him
    · rcases le_or_gt t 2 with ht2 | ht2
      · rw [hseg1 t ⟨ht1.le, ht2⟩] at hre; simp [w₀] at hre
      · rcases le_or_gt t 3 with ht3 | ht3
        · rw [hseg2 t ⟨ht2.le, ht3⟩] at him; simp [w₀] at him
        · rw [hseg3 t ⟨ht3.le, ht.2⟩] at hre; simp [w₀] at hre
  let r : Vec3 := WithLp.toLp 2 ![1 / 2, 1 / 2, 0]
  have hembed : P.embed w₀ = r := by
    ext i; fin_cases i <;> simp [P, F, w₀, r]
  have hr_surf : r ∈ P.surface3D := ⟨w₀, ⟨hw₀_hull, hw₀_not⟩, hembed⟩
  have hh : patchHeight P r = 0 := by
    rw [patchHeight_def, localH_eq, sub_zero, inner_eq_coords]; simp [P, F, r]
  have habs : |patchHeight P r| = 0 := by rw [hh, abs_zero]
  have hint := integrableOn_helmholtzGreen_surface3D P k r
  have h1 := patchSingleLayer_eq_sum_segmentIntegralI P hk r
  have h2 := patchSingleLayer_eq_sum_exactPrimitiveH P hk r
  exact ⟨P, hr_surf, hh, hint, by simpa only [habs] using h1, by simpa only [habs] using h2⟩

/-! ### Smoothness, differentiability, and normal-derivative relations -/

private theorem contDiffAt_norm_sub_complex {m : ℕ∞ω} {p : Vec3 × Vec3} (hp : p.1 ≠ p.2) :
    ContDiffAt ℝ m (fun q : Vec3 × Vec3 ↦ (‖q.1 - q.2‖ : ℂ)) p :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp p
    ((((ContDiff.inner (𝕜 := ℝ) contDiff_id contDiff_id).contDiffAt.sqrt
      (inner_self_ne_zero.mpr (sub_ne_zero.mpr hp))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        change ‖y‖ = √(inner ℝ y y)
        rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)])).comp
      p (contDiff_fst.sub contDiff_snd).contDiffAt)

/-- Smoothness of $G_k(\mathbf{r}, \mathbf{r}')$ away from $\mathbf{r} = \mathbf{r}'$. -/
theorem contDiffAt_helmholtzGreen (k : ℝ) {m : ℕ∞ω} {p : Vec3 × Vec3} (hp : p.1 ≠ p.2) :
    ContDiffAt ℝ m (fun q : Vec3 × Vec3 ↦ helmholtzGreen k q.1 q.2) p := by
  have hnC := contDiffAt_norm_sub_complex (m := m) hp
  let ik : ℂ := Complex.I * (k : ℂ)
  have hexp : ContDiffAt ℝ m (fun q : Vec3 × Vec3 ↦ Complex.exp (ik * (‖q.1 - q.2‖ : ℂ))) p :=
    ((AnalyticOnNhd.contDiff (fun _ _ ↦ analyticAt_cexp) (n := m)).restrict_scalars
      ℝ).contDiffAt.comp p ((contDiffAt_const (c := ik)).mul hnC)
  have hinv : ContDiffAt ℝ m
      (fun q : Vec3 × Vec3 ↦ (4 * (Real.pi : ℂ) * (‖q.1 - q.2‖ : ℂ))⁻¹) p :=
    ((contDiffAt_const (c := 4 * (Real.pi : ℂ))).mul hnC).inv (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp))))
  exact (hexp.mul hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by simp [helmholtzGreen_def, ik, div_eq_mul_inv])

private noncomputable def patchOffSet {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) :
    Set Vec3 := {r : Vec3 | patchHeight P r ≠ 0 ∨ patchOriginW P r ∉ patchHull P}
private theorem isOpen_patchOffSet {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) :
    IsOpen (patchOffSet P) := by
  have horig : Continuous (patchOriginW P) := by
    rw [show patchOriginW P = fun r : Vec3 ↦ (inner ℝ P.frame.e₁ (r - P.origin) : ℂ) +
        (inner ℝ P.frame.e₂ (r - P.origin) : ℂ) * Complex.I from
      funext fun r ↦ by apply Complex.ext <;> simp [patchOriginW_def]]
    have hc : ∀ v : Vec3, Continuous fun r : Vec3 ↦ (inner ℝ v (r - P.origin) : ℂ) := fun v ↦
      Complex.continuous_ofReal.comp (continuous_const.inner (continuous_id.sub continuous_const))
    exact (hc P.frame.e₁).add ((hc P.frame.e₂).mul continuous_const)
  exact (isOpen_ne.preimage (continuous_const.inner (continuous_id.sub continuous_const))).union
    ((isCompact_patchHull P).isClosed.isOpen_compl.preimage horig)
private theorem ne_embed_of_mem_patchOffSet {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    {r : Vec3} (hr : r ∈ patchOffSet P) {w : ℂ} (hw : w ∈ patchHull P) : r ≠ P.embed w := by
  rintro rfl
  have hsub : P.embed w - P.origin = w.re • P.frame.e₁ + w.im • P.frame.e₂ := by
    rw [P.embed_apply]; abel
  rcases hr with hh | hout
  · exact hh (by rw [patchHeight_def, localH_eq, hsub]; simp [inner_add_right, inner_smul_right])
  · exact hout (by rwa [show patchOriginW P (P.embed w) = w by
      rw [patchOriginW_def, hsub]; apply Complex.ext <;> simp [inner_add_right, inner_smul_right]])
private theorem volume_interior2D_ne_top {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) :
    (volume : Measure ℂ) P.interior2D ≠ ⊤ :=
  ((measure_mono Set.sdiff_subset).trans_lt (isCompact_patchHull P).measure_lt_top).ne
private theorem contDiff_embed {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) {m : ℕ∞ω} :
    ContDiff ℝ m P.embed := by
  rw [show P.embed = fun w : ℂ ↦ P.origin + w.re • P.frame.e₁ + w.im • P.frame.e₂ from
    funext P.embed_apply]
  exact (contDiff_const.add (Complex.reCLM.contDiff.smul contDiff_const)).add
    (Complex.imCLM.contDiff.smul contDiff_const)

/-- Planar Lebesgue integral representation of `patchSingleLayer P k r` over `P.interior2D`. -/
theorem patchSingleLayer_eq_integral_interior2D {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (k : ℝ) (r : Vec3) :
    patchSingleLayer P k r = ∫ w in P.interior2D, helmholtzGreen k r (P.embed w) := by
  rw [patchSingleLayer_def, BoundaryElement.setIntegral_flatPolygonPatch_surface3D]

/-- Unit-density `doubleLayerPotential` on `P.surface3D` equals `patchDoubleLayer P k r`. -/
theorem doubleLayerPotential_flatPolygonPatch_eq {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (k : ℝ) (r : Vec3) :
    doubleLayerPotential P.surface3D (fun _ ↦ P.frame.normal) k (fun _ ↦ 1) r =
      patchDoubleLayer P k r := by
  rw [doubleLayerPotential_def, patchDoubleLayer_def]
  exact setIntegral_congr_fun (measurableSet_flatPolygonPatch_surface3D P)
    fun r' _ ↦ by simp_rw [helmholtzGreen_symm k r, one_mul]

private theorem contDiffOn_helmholtzGreen_embed {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (k : ℝ) {m : ℕ∞} : ContDiffOn ℝ m
      (Function.uncurry fun (x : Vec3) (w : ℂ) ↦ helmholtzGreen k x (P.embed w))
      (patchOffSet P ×ˢ patchHull P) := fun q hq ↦
  ((contDiffAt_helmholtzGreen k (ne_embed_of_mem_patchOffSet P hq.1 hq.2)).comp q
    (contDiff_fst.prodMk ((contDiff_embed P).comp contDiff_snd)).contDiffAt).contDiffWithinAt

/-- Fréchet differentiability of `patchSingleLayer P k` away from $\overline{\Delta}$. -/
theorem hasFDerivAt_patchSingleLayer {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (k : ℝ) (r : Vec3)
    (hdom : patchHeight P r ≠ 0 ∨ patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ))) :
    HasFDerivAt (patchSingleLayer P k)
      (∫ w in P.interior2D, fderiv ℝ (fun x ↦ helmholtzGreen k x (P.embed w)) r) r :=
  (funext (patchSingleLayer_eq_integral_interior2D P k)) ▸
    hasFDerivAt_integral_of_contDiffOn ((isOpen_patchOffSet P).mem_nhds hdom)
      (isCompact_patchHull P) (volume_interior2D_ne_top P) Set.sdiff_subset
      (contDiffOn_helmholtzGreen_embed P k)

/-- Smoothness (`C^m` for any `m : ℕ∞`) of `patchSingleLayer P k` away from $\overline{\Delta}$. -/
theorem contDiffAt_patchSingleLayer {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (k : ℝ) {m : ℕ∞} (r : Vec3)
    (hdom : patchHeight P r ≠ 0 ∨ patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ))) :
    ContDiffAt ℝ m (patchSingleLayer P k) r :=
  ((funext (patchSingleLayer_eq_integral_interior2D P k) ▸
    (contDiffOn_helmholtzGreen_embed P k (m := m)).parametric_integral (isOpen_patchOffSet P)
      (isCompact_patchHull P) Set.sdiff_subset (volume_interior2D_ne_top P))).contDiffAt
    ((isOpen_patchOffSet P).mem_nhds hdom)

private theorem integrableOn_fderiv_helmholtzGreen {n : ℕ}
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) {r : Vec3} (hdom : r ∈ patchOffSet P) :
    IntegrableOn (fun w ↦ fderiv ℝ (fun x ↦ helmholtzGreen k x (P.embed w)) r) P.interior2D :=
  ((((contDiffOn_helmholtzGreen_embed P k (m := 1)).fderiv_left (isOpen_patchOffSet P)
    (n := 0)).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hw ↦ ⟨hdom, hw⟩).integrableOn_compact (isCompact_patchHull P)).mono_set Set.sdiff_subset

/-- Integral formula for $\mathbf{L}_{k\Delta}'(\mathbf{r})$ away from $\overline{\Delta}$. -/
theorem patchGradSingleLayer_eq_integral {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (k : ℝ) (r : Vec3)
    (hdom : patchHeight P r ≠ 0 ∨ patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ))) :
    patchGradSingleLayer P k r = WithLp.toLp 2 (fun i : Fin 3 ↦ ∫ w in P.interior2D,
      fderiv ℝ (fun x ↦ helmholtzGreen k x (P.embed w)) r (EuclideanSpace.single i 1)) := by
  ext i
  rw [patchGradSingleLayer_def, gradVec3_apply, (hasFDerivAt_patchSingleLayer P k r hdom).fderiv]
  exact ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ))).integral_comp_comm
    (integrableOn_fderiv_helmholtzGreen P k hdom)).symm

private theorem hasFDerivAt_norm_vec3 {u : Vec3} (hu : u ≠ 0) :
    HasFDerivAt (fun y : Vec3 ↦ ‖y‖) ((1 / ‖u‖) • innerSL ℝ u) u := by
  have h1 : HasFDerivAt (fun y : Vec3 ↦ inner ℝ y y) ((2 : ℝ) • innerSL ℝ u) u := by
    rw [← show (fderivInnerCLM ℝ (u, u)).comp ((ContinuousLinearMap.id ℝ Vec3).prod
        (ContinuousLinearMap.id ℝ Vec3)) = (2 : ℝ) • innerSL ℝ u from
      by ext v; simp [real_inner_comm, two_mul]]
    exact (hasFDerivAt_id u).inner (𝕜 := ℝ) (hasFDerivAt_id u)
  have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have h2 : (1 / (2 * √(inner ℝ u u))) • ((2 : ℝ) • innerSL ℝ u) = (1 / ‖u‖) • innerSL ℝ u := by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg u), smul_smul]; congr 1; field_simp
  rw [← h2]
  exact (h1.sqrt (inner_self_ne_zero.mpr hu)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by
      change ‖y‖ = √(inner ℝ y y)
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)])
private theorem fderiv_helmholtzGreen_fst_apply (k : ℝ) {x r' : Vec3} (hxr : x ≠ r') (v : Vec3) :
    fderiv ℝ (fun y ↦ helmholtzGreen k y r') x v =
      ((Complex.I * (k : ℂ) * (‖x - r'‖ : ℂ) - 1) *
        Complex.exp (Complex.I * (k : ℂ) * (‖x - r'‖ : ℂ)) /
        (4 * (Real.pi : ℂ) * (‖x - r'‖ : ℂ) ^ 3)) * (inner ℝ (x - r') v : ℂ) := by
  have hR : ‖x - r'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxr)
  have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ‖x - r'‖ := by
    simpa using (hasDerivAt_id ‖x - r'‖).ofReal_comp
  let ik : ℂ := Complex.I * (k : ℂ)
  have hnorm : HasFDerivAt (fun y : Vec3 ↦ ‖y - r'‖) ((1 / ‖x - r'‖) • innerSL ℝ (x - r')) x :=
    ((hasFDerivAt_norm_vec3 (sub_ne_zero.mpr hxr)).comp x
      ((hasFDerivAt_id x).sub_const r')).congr_fderiv (by ext v; simp)
  have hcomp := ((ht.const_mul ik).cexp.fun_div (ht.const_mul (4 * (Real.pi : ℂ)))
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hR))).hasFDerivAt.comp x hnorm
  rw [show (fun t : ℝ ↦ Complex.exp (ik * (t : ℂ)) / (4 * (Real.pi : ℂ) * (t : ℂ))) ∘
      (fun y : Vec3 ↦ ‖y - r'‖) = fun y ↦ helmholtzGreen k y r' from
      by ext y; simp [helmholtzGreen_def, ik]] at hcomp
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul, Complex.real_smul]
  push_cast [ik]; field_simp [Complex.ofReal_ne_zero.mpr hR,
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
private theorem fderiv_helmholtzGreen_fst_symm (k : ℝ) {r r' : Vec3} (hrr : r ≠ r') :
    fderiv ℝ (fun x ↦ helmholtzGreen k x r) r' = -fderiv ℝ (fun x ↦ helmholtzGreen k x r') r := by
  ext v; rw [neg_apply, fderiv_helmholtzGreen_fst_apply k hrr.symm,
    fderiv_helmholtzGreen_fst_apply k hrr, norm_sub_rev r' r, show r' - r = -(r - r') by abel,
    inner_neg_left]; push_cast; ring

/-- Relation $M_{k\Delta}(\mathbf{r}) = -\mathbf{n} \cdot \nabla L_{k\Delta}(\mathbf{r})$. -/
theorem patchDoubleLayer_eq_neg_fderiv_patchSingleLayer {n : ℕ}
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3)
    (hdom : patchHeight P r ≠ 0 ∨ patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ))) :
    patchDoubleLayer P k r = -fderiv ℝ (fun x ↦ patchSingleLayer P k x) r P.frame.normal := by
  have hcongr : (∫ w in P.interior2D,
        fderiv ℝ (fun x ↦ helmholtzGreen k x r) (P.embed w) P.frame.normal) =
      ∫ w in P.interior2D, -fderiv ℝ (fun x ↦ helmholtzGreen k x (P.embed w)) r P.frame.normal :=
    setIntegral_congr_fun (measurableSet_flatPolygonPatch_interior2D P) fun w hw ↦ by
      rw [fderiv_helmholtzGreen_fst_symm k (ne_embed_of_mem_patchOffSet P hdom hw.1), neg_apply]
  rw [patchDoubleLayer_def, BoundaryElement.setIntegral_flatPolygonPatch_surface3D, hcongr,
    integral_neg, (hasFDerivAt_patchSingleLayer P k r hdom).fderiv]
  congr 1; exact (ContinuousLinearMap.apply ℝ ℂ P.frame.normal).integral_comp_comm
    (integrableOn_fderiv_helmholtzGreen P k hdom)

/-- Coordinate expansion of $M_{k\Delta}(\mathbf{r})$ via $\mathbf{L}_{k\Delta}'(\mathbf{r})$. -/
theorem patchDoubleLayer_eq_neg_gradSingleLayer_normal {n : ℕ}
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3)
    (hdom : patchHeight P r ≠ 0 ∨ patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ))) :
    patchDoubleLayer P k r =
      -∑ i : Fin 3, patchGradSingleLayer P k r i * (P.frame.normal i : ℂ) := by
  rw [patchDoubleLayer_eq_neg_fderiv_patchSingleLayer P k r hdom]
  congr 1; conv_lhs =>
    rw [show P.frame.normal = ∑ i : Fin 3, P.frame.normal i • EuclideanSpace.single i (1 : ℝ) by
      ext j; fin_cases j <;> simp [Fin.sum_univ_three]]
  simp only [map_sum, map_smul, Complex.real_smul, patchGradSingleLayer_def, gradVec3_apply,
    mul_comm]

private theorem contDiffOn_doubleLayer_integrand {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (k : ℝ) {m : ℕ∞} : ContDiffOn ℝ m (Function.uncurry fun (x : Vec3) (w : ℂ) ↦
        fderiv ℝ (fun y ↦ helmholtzGreen k y x) (P.embed w) P.frame.normal)
      (patchOffSet P ×ˢ patchHull P) := by
  let S := patchOffSet P ×ˢ patchHull P; let ik : ℂ := Complex.I * (k : ℂ)
  have hnC : ContDiffOn ℝ m (fun q : Vec3 × ℂ ↦ (‖q.1 - P.embed q.2‖ : ℂ)) S := fun q hq ↦
    ((contDiffAt_norm_sub_complex (ne_embed_of_mem_patchOffSet P hq.1 hq.2)).comp q
      (contDiff_fst.prodMk ((contDiff_embed P).comp contDiff_snd)).contDiffAt).contDiffWithinAt
  have hhC : ContDiffOn ℝ m (fun q : Vec3 × ℂ ↦ (patchHeight P q.1 : ℂ)) S :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := P.frame.normal)).inner (𝕜 := ℝ)
      (contDiff_fst.sub (contDiff_const (c := P.origin))))).contDiffOn
  have hexp : ContDiffOn ℝ m (fun q : Vec3 × ℂ ↦ Complex.exp (ik * (‖q.1 - P.embed q.2‖ : ℂ))) S :=
    ((AnalyticOnNhd.contDiff (fun _ _ ↦ analyticAt_cexp) (n := m)).restrict_scalars
      ℝ).comp_contDiffOn ((contDiffOn_const (c := ik)).mul hnC)
  have hinv : ContDiffOn ℝ m
      (fun q : Vec3 × ℂ ↦ (4 * (Real.pi : ℂ) * (‖q.1 - P.embed q.2‖ : ℂ) ^ 3)⁻¹) S :=
    ((contDiffOn_const (c := 4 * (Real.pi : ℂ))).mul (hnC.pow 3)).inv fun q hq ↦ mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_embed_of_mem_patchOffSet P hq.1 hq.2)))))
  refine ((((((contDiffOn_const (c := ik)).mul hnC).sub
    (contDiffOn_const (c := (1 : ℂ)))).mul hexp).neg.mul hinv).mul hhC).congr fun q hq ↦ ?_
  rw [Function.uncurry_apply_pair, fderiv_helmholtzGreen_fst_apply k
    (ne_embed_of_mem_patchOffSet P hq.1 hq.2).symm, norm_sub_rev (P.embed q.2) q.1,
    show P.embed q.2 - q.1 = -(q.1 - P.embed q.2) by abel, inner_neg_left, real_inner_comm,
    inner_normal_sub_patch_embed, div_eq_mul_inv]; push_cast [ik]; ring

/-- Fréchet differentiability of `patchDoubleLayer P k` away from $\overline{\Delta}$. -/
theorem hasFDerivAt_patchDoubleLayer {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (k : ℝ) (r : Vec3)
    (hdom : patchHeight P r ≠ 0 ∨ patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ))) :
    HasFDerivAt (patchDoubleLayer P k) (∫ w in P.interior2D,
      fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ helmholtzGreen k y x) (P.embed w) P.frame.normal) r) r :=
  (funext fun x ↦ by rw [patchDoubleLayer_def,
      BoundaryElement.setIntegral_flatPolygonPatch_surface3D] :
      patchDoubleLayer P k = fun x ↦ ∫ w in P.interior2D,
        fderiv ℝ (fun y ↦ helmholtzGreen k y x) (P.embed w) P.frame.normal) ▸
    hasFDerivAt_integral_of_contDiffOn ((isOpen_patchOffSet P).mem_nhds hdom)
      (isCompact_patchHull P) (volume_interior2D_ne_top P) Set.sdiff_subset
      (contDiffOn_doubleLayer_integrand P k)

/-- Smoothness (`C^m` for any `m : ℕ∞`) of `patchDoubleLayer P k` away from $\overline{\Delta}$. -/
theorem contDiffAt_patchDoubleLayer {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (k : ℝ) {m : ℕ∞} (r : Vec3)
    (hdom : patchHeight P r ≠ 0 ∨ patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ))) :
    ContDiffAt ℝ m (patchDoubleLayer P k) r := by
  refine (((ContinuousLinearMap.apply ℝ ℂ P.frame.normal).contDiff.contDiffAt.comp r
    ((contDiffAt_patchSingleLayer P k (m := m + 1) r hdom).fderiv_right (m := m) (by simp))).neg
    ).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_patchOffSet P).mem_nhds hdom] with x hx
  exact patchDoubleLayer_eq_neg_fderiv_patchSingleLayer P k x hx

end Papers.arxiv_2103_17196

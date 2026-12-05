module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, "Quantum confinement in
   $\alpha$-Grushin planes", arXiv:2101.04412 (v1), https://arxiv.org/abs/2101.04412. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.EllipsoidGeometry
public import PaperLib.Geometry.Riemannian.WarpedLaplacian
public import Papers.arxiv_2101_04412.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Riemannian Geometry of the $\alpha$-Grushin Plane $M_\alpha$

This module formalizes the Riemannian manifold structure of the $\alpha$-Grushin plane
$M_\alpha = (M, g_\alpha)$ from Section 1 of Eugenio Pozzoli, *Quantum confinement in
$\alpha$-Grushin planes* (`arXiv:2101.04412v1`, `Quantum_confinement.tex:293-309`).

## Main definitions

* `Papers.«arxiv-2101.04412».grushinOpenPosReal`: the open positive half-line
  $\mathbb{R}^+ = (0, \infty)$ as a smooth `1`-dimensional open submanifold of $\mathbb{R}$.
* `Papers.«arxiv-2101.04412».grushinWarpFun`: the smooth warping function $x \mapsto x^{-\alpha}$
  on $\mathbb{R}^+$.
* `Papers.«arxiv-2101.04412».grushinPlaneMetric`: the warped-product Riemannian metric
  $g_\alpha = \mathrm{d}x^2 + x^{-2\alpha}\,\mathrm{d}y^2$ on $\mathbb{R}^+ \times \mathbb{R}$.
* `Papers.«arxiv-2101.04412».GrushinPlane`: the Riemannian manifold
  $M_\alpha = (\mathbb{R}^+ \times \mathbb{R}, g_\alpha)$ via `TauCeti.WithMetric`.
* `Papers.«arxiv-2101.04412».grushinPlaneToHalfPlane`: the canonical diffeomorphism and measurable
  embedding from `GrushinPlane α` onto `grushinHalfPlane` in $\mathbb{R}^2$.
* `Papers.«arxiv-2101.04412».grushinMeasure`: the weighted Lebesgue measure
  $x^{-\alpha}\,\mathrm{d}x\,\mathrm{d}y$ on `grushinHalfPlane`.

## Main results

* `Papers.«arxiv-2101.04412».scalarCurvature_grushinPlane` and
  `Papers.«arxiv-2101.04412».gaussianCurvature_grushinPlane`: exact scalar curvature
  $\mathrm{Scal}_\alpha(x, y) = -2\alpha(\alpha + 1)/x^2$ and Gaussian curvature
  $K_\alpha(x, y) = -\alpha(\alpha + 1)/x^2$ (`Quantum_confinement.tex:301`).
* `Papers.«arxiv-2101.04412».map_grushinPlaneToHalfPlane_riemannianVolume`,
  `Papers.«arxiv-2101.04412».grushinMeasure_eq_prod`, and
  `Papers.«arxiv-2101.04412».integral_grushinPlane`: identification of the Riemannian volume
  measure of `GrushinPlane α` with `grushinMeasure α` (`Quantum_confinement.tex:302-303`).
* `Papers.«arxiv-2101.04412».laplaceBeltrami_grushinPlane`: exact formula
  $\Delta_\alpha u = \partial_x^2 u + x^{2\alpha} \partial_y^2 u - \frac{\alpha}{x}\partial_x u$
  for the Laplace–Beltrami operator of `GrushinPlane α` (`\eqref{laplace}`,
  `Quantum_confinement.tex:304-307`).
-/

public section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Set TauCeti.Manifold Topology
open VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix

noncomputable section

namespace Papers.arxiv_2101_04412

/-! ### 1. Open Half-Line Base Manifold and Warping Function -/

/-- The open positive half-line $\mathbb{R}^+ = (0, \infty)$ as an open submanifold of $\mathbb{R}$
(`Quantum_confinement.tex:295`). -/
def grushinOpenPosReal : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioi 0, isOpen_Ioi⟩

theorem grushinOpenPosReal_def :
    grushinOpenPosReal = ⟨Set.Ioi 0, isOpen_Ioi⟩ := by
  rfl

@[simp]
theorem coe_grushinOpenPosReal :
    (grushinOpenPosReal : Set ℝ) = Set.Ioi 0 := by
  rfl

@[simp]
theorem mem_grushinOpenPosReal_iff {x : ℝ} :
    x ∈ grushinOpenPosReal ↔ 0 < x := by
  rfl

instance instNonemptyGrushinOpenPosReal : Nonempty grushinOpenPosReal :=
  ⟨⟨1, one_pos⟩⟩

instance instConnectedSpaceGrushinOpenPosReal : ConnectedSpace grushinOpenPosReal :=
  Subtype.connectedSpace ⟨⟨1, one_pos⟩, isPreconnected_Ioi⟩

/-- The warping function $f_\alpha(x) = x^{-\alpha}$ on $\mathbb{R}^+$
(`Quantum_confinement.tex:295`). -/
def grushinWarpFun (α : ℝ) (x : grushinOpenPosReal) : ℝ :=
  (x : ℝ) ^ (-α)

theorem grushinWarpFun_def (α : ℝ) (x : grushinOpenPosReal) :
    grushinWarpFun α x = (x : ℝ) ^ (-α) := by
  rfl

@[simp]
theorem grushinWarpFun_apply (α : ℝ) (x : grushinOpenPosReal) :
    grushinWarpFun α x = (x : ℝ) ^ (-α) := by
  rfl

theorem grushinWarpFun_pos (α : ℝ) (x : grushinOpenPosReal) :
    0 < grushinWarpFun α x :=
  Real.rpow_pos_of_pos (mem_grushinOpenPosReal_iff.mp x.2) (-α)

theorem grushinWarpFun_ne_zero (α : ℝ) (x : grushinOpenPosReal) :
    grushinWarpFun α x ≠ 0 :=
  (grushinWarpFun_pos α x).ne'

theorem contMDiff_grushinWarpFun (α : ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (grushinWarpFun α) := by
  intro x
  have hx : 0 < (x : ℝ) := mem_grushinOpenPosReal_iff.mp x.2
  have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ t ^ (-α)) (x : ℝ) :=
    (Real.contDiffAt_rpow_const_of_ne (n := (∞ : ℕ∞ω)) hx.ne').contMDiffAt
  exact h1.comp x (contMDiff_subtype_val x)

/-! ### 2. Warped-Product Riemannian Metric and `GrushinPlane α` -/

/-- The warped-product Riemannian metric $g_\alpha = \mathrm{d}x^2 + x^{-2\alpha}\,\mathrm{d}y^2$
on `grushinOpenPosReal × ℝ` (`Quantum_confinement.tex:295-299`). -/
def grushinPlaneMetric (α : ℝ) :
    Bundle.ContMDiffRiemannianMetric (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (ℝ × ℝ)
      (fun q : grushinOpenPosReal × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  (contMDiffRiemannianMetricOpen (I := 𝓘(ℝ)) (n := ∞)
    grushinOpenPosReal).warpedProdTangentSpace (grushinWarpFun α)
    (contMDiff_grushinWarpFun α) (grushinWarpFun_ne_zero α)
    ((riemannianMetricVectorSpace ℝ).ofLE le_top)

theorem grushinPlaneMetric_def (α : ℝ) :
    grushinPlaneMetric α =
      (let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
        IsContMDiffRiemannianBundle.of_le le_top
      (contMDiffRiemannianMetricOpen (I := 𝓘(ℝ)) (n := ∞)
        grushinOpenPosReal).warpedProdTangentSpace (grushinWarpFun α)
        (contMDiff_grushinWarpFun α) (grushinWarpFun_ne_zero α)
        ((riemannianMetricVectorSpace ℝ).ofLE le_top)) := by
  rfl

/-- Evaluation of `grushinPlaneMetric α` on tangent vectors `(v₁, v₂)` and `(w₁, w₂)` at
`q = (x, y)` matches `dx² + x^{-2α} dy²`. -/
@[simp]
theorem grushinPlaneMetric_inner (α : ℝ) (q : grushinOpenPosReal × ℝ)
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :
    (grushinPlaneMetric α).inner q v w =
      v.1 * w.1 + (q.1 : ℝ) ^ (-2 * α) * v.2 * w.2 := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  rw [grushinPlaneMetric_def, Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    contMDiffRiemannianMetricOpen_inner, Bundle.ContMDiffRiemannianMetric.ofLE_inner,
    grushinWarpFun_apply, tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_apply,
    tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply]
  have hx : 0 < (q.1 : ℝ) := mem_grushinOpenPosReal_iff.mp q.1.2
  have hpow : ((q.1 : ℝ) ^ (-α)) ^ 2 = (q.1 : ℝ) ^ (-2 * α) := by
    rw [← Real.rpow_natCast ((q.1 : ℝ) ^ (-α)) 2, ← Real.rpow_mul hx.le]
    ring_nf
  rw [hpow]
  have h1 : RiemannianBundle.g.inner (q.1 : ℝ)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (q.1 : ℝ)).symm v.1)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (q.1 : ℝ)).symm w.1) = v.1 * w.1 := by
    change inner ℝ (v.1 : ℝ) (w.1 : ℝ) = v.1 * w.1
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have h2 : (riemannianMetricVectorSpace ℝ).inner q.2
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) q.2).symm v.2)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) q.2).symm w.2) = v.2 * w.2 := by
    change inner ℝ (v.2 : ℝ) (w.2 : ℝ) = v.2 * w.2
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [show (v.1 : TangentSpace 𝓘(ℝ) (q.1 : ℝ)) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (q.1 : ℝ)).symm v.1 from rfl,
    show (w.1 : TangentSpace 𝓘(ℝ) (q.1 : ℝ)) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (q.1 : ℝ)).symm w.1 from rfl,
    show (v.2 : TangentSpace 𝓘(ℝ) q.2) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) q.2).symm v.2 from rfl,
    show (w.2 : TangentSpace 𝓘(ℝ) q.2) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) q.2).symm w.2 from rfl,
    h1, h2]
  simp only [NormedSpace.fromTangentSpace_symm_apply]
  ring

/-- Bilinear-form compatibility of `grushinPlaneMetric α` with `grushinMetricMatrix α`. -/
theorem grushinPlaneMetric_inner_eq_matrix (α : ℝ) (q : grushinOpenPosReal × ℝ)
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :
    (grushinPlaneMetric α).inner q v w =
      dotProduct ![v.1, v.2] ((grushinMetricMatrix α (q.1 : ℝ)).mulVec ![w.1, w.2]) := by
  rw [grushinPlaneMetric_inner]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- The Riemannian manifold $M_\alpha = (\mathbb{R}^+ \times \mathbb{R}, g_\alpha)$
(`Quantum_confinement.tex:294`). -/
abbrev GrushinPlane (α : ℝ) : Type :=
  TauCeti.WithMetric (grushinPlaneMetric α)

instance instNonemptyGrushinPlane (α : ℝ) : Nonempty (GrushinPlane α) :=
  ⟨TauCeti.WithMetric.toWithMetric (grushinPlaneMetric α) (⟨1, one_pos⟩, 0)⟩

instance instConnectedSpaceGrushinPlane (α : ℝ) : ConnectedSpace (GrushinPlane α) :=
  (TauCeti.WithMetric.homeomorph (grushinPlaneMetric α)).symm.connectedSpace_iff.mp
    inferInstance

instance instT2SpaceGrushinPlane (α : ℝ) : T2Space (GrushinPlane α) :=
  (TauCeti.WithMetric.homeomorph (grushinPlaneMetric α)).symm.t2Space

instance instSecondCountableTopologyGrushinPlane (α : ℝ) :
    SecondCountableTopology (GrushinPlane α) :=
  (TauCeti.WithMetric.homeomorph
    (grushinPlaneMetric α)).isInducing.secondCountableTopology

/-- Canonical embedding of `GrushinPlane α` into $\mathbb{R}^2$ with image `grushinHalfPlane`. -/
def grushinPlaneToHalfPlane (α : ℝ) (q : GrushinPlane α) : ℝ × ℝ :=
  ((q.ofWithMetric.1 : ℝ), q.ofWithMetric.2)

theorem grushinPlaneToHalfPlane_def (α : ℝ) (q : GrushinPlane α) :
    grushinPlaneToHalfPlane α q = ((q.ofWithMetric.1 : ℝ), q.ofWithMetric.2) := by
  rfl

@[simp]
theorem grushinPlaneToHalfPlane_apply (α : ℝ) (q : GrushinPlane α) :
    grushinPlaneToHalfPlane α q = ((q.ofWithMetric.1 : ℝ), q.ofWithMetric.2) := by
  rfl

theorem grushinPlaneToHalfPlane_mem_grushinHalfPlane (α : ℝ) (q : GrushinPlane α) :
    grushinPlaneToHalfPlane α q ∈ grushinHalfPlane := by
  rw [mem_grushinHalfPlane_iff, grushinPlaneToHalfPlane_apply]
  exact mem_grushinOpenPosReal_iff.mp q.ofWithMetric.1.2

theorem continuous_grushinPlaneToHalfPlane (α : ℝ) :
    Continuous (grushinPlaneToHalfPlane α) :=
  ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).comp
    TauCeti.WithMetric.continuous_ofWithMetric

theorem injective_grushinPlaneToHalfPlane (α : ℝ) :
    Function.Injective (grushinPlaneToHalfPlane α) := by
  intro q₁ q₂ h
  apply TauCeti.WithMetric.ofWithMetric_injective
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [grushinPlaneToHalfPlane_apply] at h1 h2
  exact Prod.ext (Subtype.ext h1) h2

theorem range_grushinPlaneToHalfPlane (α : ℝ) :
    Set.range (grushinPlaneToHalfPlane α) = grushinHalfPlane := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨q, hq⟩
    rw [← hq]
    exact grushinPlaneToHalfPlane_mem_grushinHalfPlane α q
  · intro h
    exact ⟨TauCeti.WithMetric.toWithMetric (grushinPlaneMetric α)
      (⟨x, mem_grushinHalfPlane_iff.mp h⟩, y), rfl⟩

theorem isOpenEmbedding_grushinPlaneToHalfPlane (α : ℝ) :
    Topology.IsOpenEmbedding (grushinPlaneToHalfPlane α) := by
  have hsub : Topology.IsOpenEmbedding
      (fun p : grushinOpenPosReal × ℝ ↦ ((p.1 : ℝ), p.2)) :=
    (isOpen_Ioi.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id
  have hcomp : grushinPlaneToHalfPlane α =
      (fun p : grushinOpenPosReal × ℝ ↦ ((p.1 : ℝ), p.2)) ∘
        TauCeti.WithMetric.homeomorph (grushinPlaneMetric α) := by
    ext q <;> simp [grushinPlaneToHalfPlane_apply, TauCeti.WithMetric.coe_homeomorph]
  rw [hcomp]
  exact hsub.comp (TauCeti.WithMetric.homeomorph (grushinPlaneMetric α)).isOpenEmbedding

theorem measurableEmbedding_grushinPlaneToHalfPlane (α : ℝ) :
    MeasurableEmbedding (grushinPlaneToHalfPlane α) :=
  (isOpenEmbedding_grushinPlaneToHalfPlane α).measurableEmbedding

/-! ### 3. Scalar and Gaussian Curvature (`Quantum_confinement.tex:301`) -/

private lemma isLocalRiemannianIsometry_ofWithMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry I I
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → M) :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  ⟨TauCeti.WithMetric.contMDiff_ofWithMetric, fun q ↦ by
      rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
      exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
    fun q a b ↦ (TauCeti.WithMetric.inner_def q a b).symm⟩

private lemma isLocalRiemannianIsometry_openPosReal_val :
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
      IsContMDiffRiemannianBundle.of_le le_top
    let g₁ := contMDiffRiemannianMetricOpen (I := 𝓘(ℝ)) (n := ∞) grushinOpenPosReal
    let _ : RiemannianBundle (fun x : grushinOpenPosReal ↦ TangentSpace 𝓘(ℝ) x) :=
      ⟨g₁.toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : grushinOpenPosReal → ℝ) := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  let g₁ := contMDiffRiemannianMetricOpen (I := 𝓘(ℝ)) (n := ∞) grushinOpenPosReal
  let _ : RiemannianBundle (fun x : grushinOpenPosReal ↦ TangentSpace 𝓘(ℝ) x) :=
    ⟨g₁.toRiemannianMetric⟩
  exact
    { contMDiff := contMDiff_subtype_val
      isInvertible_mfderiv := fun x ↦
        ⟨tangentSpaceOpenEquiv (I := 𝓘(ℝ)) x, (mfderiv_subtype_val x).symm⟩
      inner_mfderiv := fun x v w ↦ by
        rw [mfderiv_subtype_val]
        exact (contMDiffRiemannianMetricOpen_inner (I := 𝓘(ℝ)) (n := ∞)
          grushinOpenPosReal x v w).symm }

private lemma mgradient_real_eq_deriv (g : ℝ → ℝ) (t : ℝ) :
    NormedSpace.fromTangentSpace t (mgradient 𝓘(ℝ) g t) = deriv g t := by
  have hi := inner_mgradient (I := 𝓘(ℝ)) (f := g) (x := t) ((NormedSpace.fromTangentSpace t).symm 1)
  rwa [inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
    RCLike.inner_apply, conj_trivial, one_mul, mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] at hi

private lemma hessian_real_eq_deriv_deriv {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t) :
    hessian 𝓘(ℝ) g t ((NormedSpace.fromTangentSpace t).symm 1)
      ((NormedSpace.fromTangentSpace t).symm 1) = deriv (deriv g) t := by
  have hgrad_eq : gradient g = deriv g := funext fun y ↦ by
    have h1 : inner ℝ (gradient g y) (1 : ℝ) = fderiv ℝ g y 1 := inner_gradient_left
    change (1 : ℝ) * gradient g y = deriv g y at h1
    simpa using h1
  rw [hessian_eq_iteratedFDeriv_model_space
      (hgrad_eq ▸ (hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    ContinuousLinearEquiv.apply_symm_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hfd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa only [fderiv_apply_one_eq_deriv] using
    (show deriv (fun y ↦ fderiv ℝ g y 1) t = fderiv ℝ (fderiv ℝ g) t 1 1 by
      simpa using (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℝ) t)).hasDerivAt.deriv).symm

private lemma laplaceBeltrami_real_eq_deriv_deriv {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t) :
    laplaceBeltrami 𝓘(ℝ) g t = deriv (deriv g) t := by
  let b : OrthonormalBasis (Fin 1) ℝ (TangentSpace 𝓘(ℝ) t) :=
    OrthonormalBasis.mkOfOrthogonalEqBot (v := fun _ ↦ (NormedSpace.fromTangentSpace t).symm 1)
      (by
        rw [orthonormal_iff_ite]
        intro i j
        rw [Fin.eq_zero i, Fin.eq_zero j, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
          real_inner_self_eq_norm_sq, norm_one, one_pow])
      (by
        rw [Submodule.eq_bot_iff]
        intro x hx
        have h0 := hx ((NormedSpace.fromTangentSpace t).symm 1) (Submodule.subset_span ⟨0, rfl⟩)
        rw [inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply] at h0
        exact (NormedSpace.fromTangentSpace t).injective (by simpa [RCLike.inner_apply] using h0))
  rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ) g t b, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, show b 0 = (NormedSpace.fromTangentSpace t).symm 1 by simp [b],
    hessian_real_eq_deriv_deriv hg]

private lemma deriv_deriv_rpow_neg (α : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun t : ℝ ↦ t ^ (-α))) x = α * (α + 1) * x ^ (-α - 2) := by
  have h1 : deriv (fun t : ℝ ↦ t ^ (-α)) =ᶠ[nhds x] fun t : ℝ ↦ (-α) * t ^ (-α - 1) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).deriv
  have hd : HasDerivAt (fun t : ℝ ↦ (-α) * t ^ (-α - 1))
      ((-α) * ((-α - 1) * x ^ (-α - 1 - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (-α)
  rw [Filter.EventuallyEq.deriv_eq h1, hd.deriv]
  have hexp : -α - 1 - 1 = -α - 2 := by ring
  rw [hexp]
  ring

/-- Scalar curvature of `GrushinPlane α` (`Quantum_confinement.tex:301`):
$\mathrm{Scal}_\alpha(x, y) = -2\alpha(\alpha + 1)/x^2$. -/
theorem scalarCurvature_grushinPlane (α : ℝ) (q : GrushinPlane α) :
    (CovariantDerivative.leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinPlane α)).scalarCurvature
        q =
      -2 * (α * (α + 1)) / (q.ofWithMetric.1 : ℝ) ^ 2 := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  let g₁ := contMDiffRiemannianMetricOpen (I := 𝓘(ℝ)) (n := ∞) grushinOpenPosReal
  let g₂ := (riemannianMetricVectorSpace ℝ).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
  let _ : RiemannianBundle (fun p : grushinOpenPosReal × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :=
    ⟨(grushinPlaneMetric α).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (ℝ × ℝ)
      (fun p : grushinOpenPosReal × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :=
    Bundle.instIsContMDiffRiemannianBundle (grushinPlaneMetric α)
  have hiso := isLocalRiemannianIsometry_ofWithMetric (grushinPlaneMetric α)
  rw [← hiso.scalarCurvature_map q,
    ← (grushinPlaneMetric α).scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl]
  suffices h : ∀ z : grushinOpenPosReal × ℝ,
      (grushinPlaneMetric α).scalarCurvature z = -2 * (α * (α + 1)) / (z.1 : ℝ) ^ 2 from
    h q.ofWithMetric
  intro z
  rw [grushinPlaneMetric_def,
    Bundle.ContMDiffRiemannianMetric.scalarCurvature_warpedProdTangentSpace]
  have hg₁_scal : g₁.scalarCurvature z.1 = 0 := by
    let _ : RiemannianBundle (fun x : grushinOpenPosReal ↦ TangentSpace 𝓘(ℝ) x) :=
      ⟨g₁.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ
        (fun x : grushinOpenPosReal ↦ TangentSpace 𝓘(ℝ) x) :=
      Bundle.instIsContMDiffRiemannianBundle g₁
    rw [g₁.scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl,
      ← isLocalRiemannianIsometry_openPosReal_val.scalarCurvature_map z.1,
      scalarCurvature_leviCivitaConnection_model_space]
  have hg₂_scal : g₂.scalarCurvature z.2 = 0 := by
    rw [g₂.scalarCurvature_eq_scalarCurvature_leviCivitaConnection
        (Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE
          (riemannianMetricVectorSpace ℝ) (le_top : (∞ : ℕ∞ω) ≤ ω)).symm,
      scalarCurvature_leviCivitaConnection_model_space]
  have hdim : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have hlap :
      (let _ : RiemannianBundle (fun x : grushinOpenPosReal ↦ TangentSpace 𝓘(ℝ) x) :=
        ⟨g₁.toRiemannianMetric⟩
      laplaceBeltrami 𝓘(ℝ) (grushinWarpFun α) z.1) =
        α * (α + 1) * (z.1 : ℝ) ^ (-α - 2) := by
    let _ : RiemannianBundle (fun x : grushinOpenPosReal ↦ TangentSpace 𝓘(ℝ) x) :=
      ⟨g₁.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ
        (fun x : grushinOpenPosReal ↦ TangentSpace 𝓘(ℝ) x) :=
      Bundle.instIsContMDiffRiemannianBundle g₁
    have hiso_open := isLocalRiemannianIsometry_openPosReal_val
    have hx : 0 < (z.1 : ℝ) := mem_grushinOpenPosReal_iff.mp z.1.2
    have hrpow_c2 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (fun t : ℝ ↦ t ^ (-α)) (z.1 : ℝ) :=
      (Real.contDiffAt_rpow_const_of_ne (n := (2 : ℕ∞ω)) hx.ne').contMDiffAt
    have hcomp := hiso_open.laplaceBeltrami_comp (x := z.1) hrpow_c2
    change laplaceBeltrami 𝓘(ℝ) (grushinWarpFun α) z.1 = _ at hcomp
    rw [hcomp, laplaceBeltrami_real_eq_deriv_deriv
      (Real.contDiffAt_rpow_const_of_ne (n := 2) hx.ne'), deriv_deriv_rpow_neg α hx]
  rw [hg₁_scal, hg₂_scal, hdim, hlap, grushinWarpFun_apply]
  have hx : 0 < (z.1 : ℝ) := mem_grushinOpenPosReal_iff.mp z.1.2
  have hwarp_ne : (z.1 : ℝ) ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hx (-α)).ne'
  have hx_ne : (z.1 : ℝ) ≠ 0 := hx.ne'
  have hpow_ratio :
      (z.1 : ℝ) ^ (-α - 2) =
        (z.1 : ℝ) ^ (-α) * ((z.1 : ℝ) ^ 2)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg hx.le]
    norm_num
  rw [hpow_ratio]
  field_simp [hwarp_ne, hx_ne]
  ring

/-- Gaussian curvature of `GrushinPlane α` (`Quantum_confinement.tex:301`):
$K_\alpha(x, y) = -\frac{\alpha(\alpha + 1)}{x^2}$. -/
theorem gaussianCurvature_grushinPlane (α : ℝ) (q : GrushinPlane α) :
    gaussianCurvature (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinPlane α) q =
      grushinCurvature α (q.ofWithMetric.1 : ℝ) := by
  rw [gaussianCurvature_def, scalarCurvature_grushinPlane, grushinCurvature_def]
  ring

/-! ### 4. Riemannian Volume Measure and Integration (`Quantum_confinement.tex:302-303`) -/

/-- The weighted Lebesgue measure $\omega_\alpha = x^{-\alpha}\,\mathrm{d}x\,\mathrm{d}y$ on
`grushinHalfPlane` in $\mathbb{R}^2$ (`Quantum_confinement.tex:302-303`). -/
noncomputable def grushinMeasure (α : ℝ) : Measure (ℝ × ℝ) :=
  ((volume : Measure (ℝ × ℝ)).restrict grushinHalfPlane).withDensity
    (fun p ↦ ENNReal.ofReal (grushinVolumeDensity α p.1))

theorem grushinMeasure_def (α : ℝ) :
    grushinMeasure α =
      ((volume : Measure (ℝ × ℝ)).restrict grushinHalfPlane).withDensity
        (fun p ↦ ENNReal.ofReal (grushinVolumeDensity α p.1)) := by
  rfl

/-- Product-measure (Fubini) decomposition of `grushinMeasure α`. -/
theorem grushinMeasure_eq_prod (α : ℝ) :
    grushinMeasure α =
      ((volume.restrict (Set.Ioi 0)).withDensity
        (fun x ↦ ENNReal.ofReal (grushinVolumeDensity α x))).prod volume := by
  have hmeas_1d : Measurable (fun x : ℝ ↦ ENNReal.ofReal (grushinVolumeDensity α x)) := by
    simp_rw [grushinVolumeDensity_def]
    exact ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (-α))
  have hmeas_2d : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (grushinVolumeDensity α p.1)) :=
    hmeas_1d.comp measurable_fst
  ext s hs
  rw [grushinMeasure_def, withDensity_apply _ hs, grushinHalfPlane_eq_prod,
    Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    ← lintegral_indicator hs,
    lintegral_prod _ (hmeas_2d.indicator hs).aemeasurable, Measure.prod_apply hs,
    lintegral_withDensity_eq_lintegral_mul _ hmeas_1d (measurable_measure_prodMk_left hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [Pi.mul_apply, ← lintegral_indicator_one (hs.preimage measurable_prodMk_left),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  by_cases hxy : (x, y) ∈ s
  · simp [hxy]
  · simp [hxy]

private lemma sigmaFinite_posHalfLine_withDensity (α : ℝ) :
    SigmaFinite ((volume.restrict (Set.Ioi 0)).withDensity
      (fun x ↦ ENNReal.ofReal (grushinVolumeDensity α x))) := by
  refine ⟨⟨{
    set := fun n : ℕ ↦ Set.Iic 0 ∪ Set.Icc (1 / (n + 1 : ℝ)) (n + 1)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      have hmeas : MeasurableSet (Set.Iic (0 : ℝ) ∪ Set.Icc (1 / (n + 1 : ℝ)) (n + 1)) :=
        measurableSet_Iic.union measurableSet_Icc
      rw [withDensity_apply _ hmeas, Measure.restrict_restrict hmeas,
        Set.union_inter_distrib_right,
        show Set.Iic (0 : ℝ) ∩ Set.Ioi 0 = ∅ by ext x; simp, Set.empty_union]
      have hsub : Set.Icc (1 / (n + 1 : ℝ)) (n + 1) ∩ Set.Ioi 0 =
          Set.Icc (1 / (n + 1 : ℝ)) (n + 1) := by
        rw [Set.inter_eq_left]
        intro x hx
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        exact hpos.trans_le hx.1
      rw [hsub]
      have hne : (Set.Icc (1 / (n + 1 : ℝ)) (n + 1)).Nonempty := by
        refine ⟨1, ?_, ?_⟩
        · exact div_le_self zero_le_one (by exact_mod_cast Nat.succ_pos n)
        · exact_mod_cast Nat.succ_pos n
      have hcont' : ContinuousOn (fun x : ℝ ↦ x ^ (-α))
          (Set.Icc (1 / (n + 1 : ℝ)) (n + 1)) := by
        intro x hx
        have hx0 : x ≠ 0 := ((by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)).trans_le hx.1).ne'
        exact (ContinuousAt.rpow_const (continuousAt_id (x := x)) (Or.inl hx0)).continuousWithinAt
      have hcont : ContinuousOn (grushinVolumeDensity α)
          (Set.Icc (1 / (n + 1 : ℝ)) (n + 1)) := by
        rw [show grushinVolumeDensity α = fun x : ℝ ↦ x ^ (-α) from
          funext (grushinVolumeDensity_def α)]
        exact hcont'
      obtain ⟨xm, -, hxm⟩ := isCompact_Icc.exists_isMaxOn hne hcont
      refine (setLIntegral_mono_ae' measurableSet_Icc
        (Eventually.of_forall fun _ hx ↦ ENNReal.ofReal_le_ofReal (hxm hx))).trans_lt ?_
      rw [setLIntegral_const, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_univ, iff_true]
      by_cases hx : x ≤ 0
      · exact ⟨0, Or.inl hx⟩
      · have hx_pos : 0 < x := lt_of_not_ge hx
        obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hx_pos
        obtain ⟨n₂, hn₂⟩ := exists_nat_ge x
        refine ⟨max n₁ n₂, Or.inr ⟨?_, ?_⟩⟩
        · have h1 : (n₁ : ℝ) + 1 ≤ (max n₁ n₂ : ℕ) + 1 := by
            exact_mod_cast Nat.succ_le_succ (le_max_left n₁ n₂)
          exact le_trans (one_div_le_one_div_of_le (by positivity) h1) hn₁.le
        · have h2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) + 1 := by
            exact_mod_cast le_trans (le_max_right n₁ n₂) (Nat.le_succ _)
          exact hn₂.trans h2
  }⟩⟩

instance instSigmaFiniteGrushinMeasure (α : ℝ) : SigmaFinite (grushinMeasure α) := by
  have _ := sigmaFinite_posHalfLine_withDensity α
  rw [grushinMeasure_eq_prod]
  infer_instance

theorem grushinMeasure_lt_top_of_isCompact_subset {α : ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hK_sub : K ⊆ grushinHalfPlane) :
    grushinMeasure α K < ⊤ := by
  rw [grushinMeasure_def, withDensity_apply _ hK.measurableSet]
  by_cases hne : K.Nonempty
  · have hcont' : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-α)) K := by
      intro p hp
      have hp0 : p.1 ≠ 0 := (mem_grushinHalfPlane_iff.mp (hK_sub hp)).ne'
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ (-α)) p.1 :=
        ContinuousAt.rpow_const continuousAt_id (Or.inl hp0)
      exact (hc.comp continuous_fst.continuousAt).continuousWithinAt
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ grushinVolumeDensity α p.1) K := by
      rw [show (fun p : ℝ × ℝ ↦ grushinVolumeDensity α p.1) = fun p : ℝ × ℝ ↦ p.1 ^ (-α) from
        funext fun p ↦ grushinVolumeDensity_def α p.1]
      exact hcont'
    obtain ⟨pm, -, hpm⟩ := hK.exists_isMaxOn hne hcont
    refine (setLIntegral_mono_ae' hK.measurableSet
      (Eventually.of_forall fun _ hp ↦ ENNReal.ofReal_le_ofReal (hpm hp))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

theorem isFiniteMeasureOnCompacts_grushinMeasure_of_lt_one {α : ℝ} (hα : α < 1) :
    IsFiniteMeasureOnCompacts (grushinMeasure α) := by
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨a, b, ha, hK_sub⟩ : ∃ a b : ℝ, 0 < a ∧
      K ⊆ (Set.Icc (-a) a) ×ˢ (Set.Icc (-b) b) := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine ⟨max r 1, max r 1, by positivity, fun p hp ↦ ?_⟩
    have hnorm : ‖p‖ ≤ max r 1 := (mem_closedBall_zero_iff.mp (hr hp)).trans (le_max_left r 1)
    have h1 : |p.1| ≤ max r 1 := (Real.norm_eq_abs p.1) ▸ (norm_fst_le p).trans hnorm
    have h2 : |p.2| ≤ max r 1 := (Real.norm_eq_abs p.2) ▸ (norm_snd_le p).trans hnorm
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  refine lt_of_le_of_lt (measure_mono hK_sub) ?_
  rw [grushinMeasure_eq_prod, Measure.prod_prod]
  refine ENNReal.mul_lt_top ?_ isCompact_Icc.measure_lt_top
  rw [withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (-α)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_ioc : IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Set.Ioc 0 a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp hint
  have hsub : Set.Icc (-a) a ∩ Set.Ioi 0 ⊆ Set.Ioc 0 a := fun x hx ↦ ⟨hx.2, hx.1.2⟩
  refine lt_of_le_of_lt
    (MeasureTheory.lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl) ?_
  have hnn : ∀ x ∈ Set.Ioc (0 : ℝ) a, 0 ≤ x ^ (-α) := fun x hx ↦
    Real.rpow_nonneg hx.1.le (-α)
  have hof : ∫⁻ x in Set.Ioc 0 a, ENNReal.ofReal (grushinVolumeDensity α x) =
      ENNReal.ofReal (∫ x in Set.Ioc 0 a, x ^ (-α)) := by
    simp_rw [grushinVolumeDensity_def]
    exact (ofReal_integral_eq_lintegral_ofReal hint_ioc
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hnn))).symm
  rw [hof]
  exact ENNReal.ofReal_lt_top

private lemma mem_chartAt_source_openPosReal (x₀ x : grushinOpenPosReal) :
    x ∈ (chartAt ℝ x₀).source := by
  change x ∈ ((chartAt ℝ (x₀ : ℝ)).subtypeRestr ⟨x₀⟩).source
  simp

private lemma openPosReal_symmL_apply (x₀ x : grushinOpenPosReal) (v : ℝ) :
    ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) x₀).symmL ℝ x v : ℝ) = v := by
  have hx : x ∈ (chartAt ℝ x₀).source := mem_chartAt_source_openPosReal x₀ x
  have h1 := congrArg (fun L ↦ L v) (TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ)) hx)
  simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h1
  have hx_tgt : extChartAt 𝓘(ℝ) x₀ x ∈ (extChartAt 𝓘(ℝ) x₀).target :=
    (extChartAt 𝓘(ℝ) x₀).map_source (by simpa [extChartAt_source] using hx)
  have hcomp : (Subtype.val : grushinOpenPosReal → ℝ) ∘ (extChartAt 𝓘(ℝ) x₀).symm =ᶠ[
      nhds (extChartAt 𝓘(ℝ) x₀ x)] id := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hx_tgt] with t ht
    have ht' : t ∈ (chartAt ℝ x₀).target := by simpa [extChartAt] using ht
    change ((chartAt ℝ x₀).symm t : ℝ) = t
    rw [TopologicalSpace.Opens.chartAt_eq]
    simpa using (chartAt ℝ (x₀ : ℝ)).subtypeRestr_symm_apply ⟨x₀⟩ ht'
  have hmd_symm : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) x₀).symm
      (extChartAt 𝓘(ℝ) x₀ x) :=
    ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hx_tgt)).mdifferentiableAt one_ne_zero
  have hmd_val : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : grushinOpenPosReal → ℝ)
      ((extChartAt 𝓘(ℝ) x₀).symm (extChartAt 𝓘(ℝ) x₀ x)) :=
    (contMDiff_subtype_val _).mdifferentiableAt one_ne_zero
  have h_chain := mfderiv_comp_apply (extChartAt 𝓘(ℝ) x₀ x) hmd_val hmd_symm
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (extChartAt 𝓘(ℝ) x₀ x)).symm v)
  rw [(extChartAt 𝓘(ℝ) x₀).left_inv (by simpa [extChartAt_source] using hx),
    mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply,
    ← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply, hcomp.fderiv_eq,
    fderiv_id, NormedSpace.fromTangentSpace_symm_apply, ContinuousLinearMap.id_apply] at h_chain
  have h_chain' :
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) x₀).symm (extChartAt 𝓘(ℝ) x₀ x)) v = v :=
    h_chain.symm
  exact h1.trans h_chain'

private lemma grushin_symmL_eq (α₀ q : grushinOpenPosReal × ℝ) (v : ℝ × ℝ) :
    ((trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))) α₀).symmL ℝ q v : ℝ × ℝ) = v := by
  have hq : q ∈ (chartAt (ModelProd ℝ ℝ) α₀).source :=
    ⟨mem_chartAt_source_openPosReal α₀.1 q.1, mem_chart_source ℝ α₀.2⟩
  have h := tangentSpaceProdEquiv_symmL_trivializationAt (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) hq v
  rw [tangentSpaceProdEquiv_apply] at h
  rw [h]
  exact Prod.ext (openPosReal_symmL_apply α₀.1 q.1 v.1)
    (by rw [TangentBundle.symmL_model_space]; rfl)

private lemma grushin_symmL_fst (α₀ q : grushinOpenPosReal × ℝ) (v : ℝ × ℝ) :
    ((trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))) α₀).symmL ℝ q v).1 = v.1 :=
  congrArg Prod.fst (grushin_symmL_eq α₀ q v)

private lemma grushin_symmL_snd (α₀ q : grushinOpenPosReal × ℝ) (v : ℝ × ℝ) :
    ((trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))) α₀).symmL ℝ q v).2 = v.2 :=
  congrArg Prod.snd (grushin_symmL_eq α₀ q v)

private lemma chartVolumeDensity_grushin_eq (α : ℝ)
    (α₀ q : grushinOpenPosReal × ℝ) :
    let _ : RiemannianBundle (fun q : grushinOpenPosReal × ℝ ↦
        TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
      ⟨(grushinPlaneMetric α).toRiemannianMetric⟩
    TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ q =
      grushinVolumeDensity α q.1 / grushinVolumeDensity α α₀.1 *
        TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀ := by
  let _ : RiemannianBundle (fun q : grushinOpenPosReal × ℝ ↦
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
    ⟨(grushinPlaneMetric α).toRiemannianMetric⟩
  let r : ℝ := grushinVolumeDensity α q.1 / grushinVolumeDensity α α₀.1
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.prodMap LinearMap.id (r • LinearMap.id)
  have hL_det : L.det = r := by
    rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self,
      pow_one, one_mul, mul_one]
  let b := Module.finBasis ℝ (ℝ × ℝ)
  let M := LinearMap.toMatrix b b L
  have hgram_eq : Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ q =
      M.transpose * Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀ * M := by
    have hform (v w : ℝ × ℝ) :
        inner ℝ ((trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))) α₀).symmL ℝ q v)
            ((trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))) α₀).symmL ℝ q w) =
          inner ℝ ((trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))) α₀).symmL ℝ α₀
              (L v))
            ((trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))) α₀).symmL ℝ α₀ (L w)) := by
      change (grushinPlaneMetric α).inner q _ _ = (grushinPlaneMetric α).inner α₀ _ _
      rw [grushinPlaneMetric_inner, grushinPlaneMetric_inner,
        grushin_symmL_fst, grushin_symmL_snd, grushin_symmL_fst, grushin_symmL_snd,
        grushin_symmL_fst, grushin_symmL_snd, grushin_symmL_fst, grushin_symmL_snd]
      simp only [L, LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.smul_apply, smul_eq_mul,
        r, grushinVolumeDensity_def]
      have hsq (x : ℝ) (hx : 0 < x) : x ^ (-2 * α) = (x ^ (-α)) ^ 2 := by
        rw [← Real.rpow_natCast (x ^ (-α)) 2, ← Real.rpow_mul hx.le]
        ring_nf
      rw [hsq (q.1 : ℝ) (mem_grushinOpenPosReal_iff.mp q.1.2),
        hsq (α₀.1 : ℝ) (mem_grushinOpenPosReal_iff.mp α₀.1.2)]
      have hα_ne : (α₀.1 : ℝ) ^ (-α) ≠ 0 :=
        (Real.rpow_pos_of_pos (mem_grushinOpenPosReal_iff.mp α₀.1.2) (-α)).ne'
      field_simp [hα_ne]
    ext i j
    rw [Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL,
      Riemannian.Tensor.chartLocalFrame_eq_symmL, hform]
    have hL_exp (k : Fin (Module.finrank ℝ (ℝ × ℝ))) : L (b k) = ∑ l, M l k • b l := by
      simp [M, LinearMap.toMatrix_apply, b.sum_repr]
    rw [hL_exp i, hL_exp j, map_sum, map_sum, sum_inner]
    simp_rw [inner_sum, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Riemannian.Tensor.chartGramMatrix_apply,
      Riemannian.Tensor.chartLocalFrame_eq_symmL, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only
  rw [TauCeti.chartVolumeDensity_def, hgram_eq, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix, hL_det,
    show r * (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀).det * r =
      r ^ 2 * (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀).det by ring,
    Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq (div_pos (grushinVolumeDensity_pos α (mem_grushinOpenPosReal_iff.mp q.1.2))
      (grushinVolumeDensity_pos α (mem_grushinOpenPosReal_iff.mp α₀.1.2))).le,
    ← TauCeti.chartVolumeDensity_def]

private lemma finBasis_prod_addHaar_grushin (α : ℝ) (α₀ : grushinOpenPosReal × ℝ) :
    let _ : RiemannianBundle (fun q : grushinOpenPosReal × ℝ ↦
        TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
      ⟨(grushinPlaneMetric α).toRiemannianMetric⟩
    (Module.finBasis ℝ (ℝ × ℝ)).addHaar =
      (Real.toNNReal (grushinVolumeDensity α α₀.1 /
          TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀)) •
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  let _ : RiemannianBundle (fun q : grushinOpenPosReal × ℝ ↦
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
    ⟨(grushinPlaneMetric α).toRiemannianMetric⟩
  have hx₀_pos : 0 < (α₀.1 : ℝ) ^ (-α) :=
    Real.rpow_pos_of_pos (mem_grushinOpenPosReal_iff.mp α₀.1.2) (-α)
  let D : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 ((α₀.1 : ℝ) ^ (-α)) hx₀_pos.ne'))
  let Φ : (ℝ × ℝ) ≃L[ℝ] ℂ := D.trans Complex.equivRealProdCLM.symm
  have hmap_ext := TauCeti.map_addHaar_eq_chartVolumeDensity_inv_smul_volume
    (I := 𝓘(ℝ).prod 𝓘(ℝ)) (F := ℂ) α₀ Φ fun v w ↦ by
      symm
      change (grushinPlaneMetric α).inner α₀ _ _ = _
      rw [grushinPlaneMetric_inner, grushin_symmL_fst, grushin_symmL_snd,
        grushin_symmL_fst, grushin_symmL_snd]
      simp only [Φ, D, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply,
        ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0,
        Complex.inner, Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im, Complex.add_im, Complex.mul_im]
      have hsq : (α₀.1 : ℝ) ^ (-2 * α) = ((α₀.1 : ℝ) ^ (-α)) ^ 2 := by
        rw [← Real.rpow_natCast ((α₀.1 : ℝ) ^ (-α)) 2,
          ← Real.rpow_mul (mem_grushinOpenPosReal_iff.mp α₀.1.2).le]
        ring_nf
      rw [hsq]
      ring
  have hmap : Measure.map Φ (Module.finBasis ℝ (ℝ × ℝ)).addHaar =
      (TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀)⁻¹.toNNReal • volume := by
    have hcast : ∀ (m : MeasurableSpace (ℝ × ℝ)) (hb : @BorelSpace (ℝ × ℝ) _ m),
        m = Prod.instMeasurableSpace →
        @Measure.map (ℝ × ℝ) ℂ m _ Φ
            (@Module.Basis.addHaar _ _ _ _ _ m hb (Module.finBasis ℝ (ℝ × ℝ))) =
          (TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀)⁻¹.toNNReal • volume →
        @Measure.map (ℝ × ℝ) ℂ Prod.instMeasurableSpace _ Φ
            (@Module.Basis.addHaar _ _ _ _ _ Prod.instMeasurableSpace inferInstance
              (Module.finBasis ℝ (ℝ × ℝ))) =
          (TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀)⁻¹.toNNReal • volume := by
      rintro _ _ rfl h
      exact h
    exact hcast TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE
      (BorelSpace.measurable_eq (α := ℝ × ℝ)).symm hmap_ext
  have hD_map : Measure.map D.symm ((volume : Measure ℝ).prod (volume : Measure ℝ)) =
      ENNReal.ofReal ((α₀.1 : ℝ) ^ (-α)) • ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [show (D.symm : ℝ × ℝ → ℝ × ℝ) = Prod.map id (fun y : ℝ ↦ ((α₀.1 : ℝ) ^ (-α))⁻¹ • y) by
        ext ⟨x, y⟩ <;> simp [D, mul_comm],
      ← Measure.map_prod_map volume volume measurable_id (measurable_const_smul _),
      Measure.map_id, Measure.map_addHaar_smul volume (inv_ne_zero hx₀_pos.ne'),
      Measure.prod_smul_right, Module.finrank_self, pow_one, inv_inv, abs_of_pos hx₀_pos]
  have hΦ_symm_vol : Measure.map Φ.symm (volume : Measure ℂ) =
      ENNReal.ofReal ((α₀.1 : ℝ) ^ (-α)) • ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [show (Φ.symm : ℂ → ℝ × ℝ) =
        (D.symm : ℝ × ℝ → ℝ × ℝ) ∘ Complex.measurableEquivRealProd from rfl,
      ← Measure.map_map D.symm.continuous.measurable Complex.measurableEquivRealProd.measurable,
      Complex.volume_preserving_equiv_real_prod.map_eq,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, hD_map]
  have hρ_pos := TauCeti.chartVolumeDensity_pos (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀
    (mem_baseSet_trivializationAt _ _ α₀)
  have hpull : (Module.finBasis ℝ (ℝ × ℝ)).addHaar =
      Measure.map Φ.symm
        ((TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀)⁻¹.toNNReal • volume) := by
    rw [← hmap, Measure.map_map Φ.symm.continuous.measurable Φ.continuous.measurable,
      show (Φ.symm : ℂ → ℝ × ℝ) ∘ (Φ : ℝ × ℝ → ℂ) = id from funext fun _ ↦ Φ.symm_apply_apply _,
      Measure.map_id]
  rw [hpull, Measure.map_smul _ Φ.symm.continuous.measurable.aemeasurable, hΦ_symm_vol]
  ext s _
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
  congr 1
  change ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀)⁻¹ *
      ENNReal.ofReal ((α₀.1 : ℝ) ^ (-α)) =
    ENNReal.ofReal (grushinVolumeDensity α α₀.1 /
      TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀)
  rw [grushinVolumeDensity_def, ← ENNReal.ofReal_mul (inv_nonneg.mpr hρ_pos.le), div_eq_inv_mul]

/-- Pushforward of the Riemannian volume measure of `GrushinPlane α` along
`grushinPlaneToHalfPlane α`: it equals `grushinMeasure α` (`Quantum_confinement.tex:302-303`). -/
theorem map_grushinPlaneToHalfPlane_riemannianVolume (α : ℝ) :
    Measure.map (grushinPlaneToHalfPlane α)
        (TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinPlane α)) =
      grushinMeasure α := by
  let _ : RiemannianBundle (fun q : grushinOpenPosReal × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
    ⟨(grushinPlaneMetric α).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (ℝ × ℝ)
      (fun q : grushinOpenPosReal × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
    Bundle.instIsContinuousRiemannianBundle (grushinPlaneMetric α).toContinuousRiemannianMetric
  let toHalf : grushinOpenPosReal × ℝ → ℝ × ℝ := fun q ↦ ((q.1 : ℝ), q.2)
  have htoHalf_meas : Measurable toHalf :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).measurable
  have hcomp : grushinPlaneToHalfPlane α = toHalf ∘ TauCeti.WithMetric.ofWithMetric := by
    ext q <;> rfl
  rw [hcomp, ← Measure.map_map htoHalf_meas TauCeti.WithMetric.continuous_ofWithMetric.measurable,
    (TauCeti.WithMetric.measurePreserving_ofWithMetric (grushinPlaneMetric α)).map_eq]
  let α₀ : grushinOpenPosReal × ℝ := (⟨1, one_pos⟩, 0)
  have hsrc : (chartAt (ModelProd ℝ ℝ) α₀).source = Set.univ := by
    ext q
    exact ⟨fun _ ↦ trivial, fun _ ↦
      ⟨mem_chartAt_source_openPosReal α₀.1 q.1, mem_chart_source ℝ α₀.2⟩⟩
  have hext_eq (q : grushinOpenPosReal × ℝ) :
      extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) α₀ q = toHalf q := by
    simp only [extChartAt, OpenPartialHomeomorph.extend_coe]
    change ((chartAt ℝ α₀.1 q.1 : ℝ), chartAt ℝ α₀.2 q.2) = ((q.1 : ℝ), q.2)
    rw [TopologicalSpace.Opens.chartAt_eq]
    rfl
  have hρ_pos := TauCeti.chartVolumeDensity_pos (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀
    (mem_baseSet_trivializationAt _ _ α₀)
  have hms_eq : (Prod.instMeasurableSpace : MeasurableSpace (ℝ × ℝ)) =
      TauCeti.extChartAtMeasurableSpaceE := BorelSpace.measurable_eq
  ext s hs
  rw [Measure.map_apply htoHalf_meas hs,
    TauCeti.riemannianVolume_apply_of_subset (I := 𝓘(ℝ).prod 𝓘(ℝ)) (α := α₀)
      (by rw [hsrc]; exact Set.subset_univ _),
    TauCeti.chartRiemannianVolume_apply (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ (hs.preimage htoHalf_meas),
    grushinMeasure_def, withDensity_apply _ hs, Measure.restrict_restrict hs]
  have himg : (extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) α₀) ''
      ((toHalf ⁻¹' s) ∩ (extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) α₀).source) = s ∩ grushinHalfPlane := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨q, ⟨hq_s, _⟩, hq_eq⟩
      rw [hext_eq q] at hq_eq
      rw [← hq_eq]
      exact ⟨hq_s, mem_grushinHalfPlane_iff.mpr (mem_grushinOpenPosReal_iff.mp q.1.2)⟩
    · rintro ⟨hxs, hx_half⟩
      refine ⟨(⟨x, mem_grushinHalfPlane_iff.mp hx_half⟩, y), ⟨hxs, ?_⟩, ?_⟩
      · rw [extChartAt_source, hsrc]; trivial
      · exact hext_eq _
  rw [himg]
  have hcast : ∀ (m : MeasurableSpace (ℝ × ℝ)) (hb : @BorelSpace (ℝ × ℝ) _ m),
      m = Prod.instMeasurableSpace →
      @MeasureTheory.lintegral (ℝ × ℝ) m
        ((@Module.Basis.addHaar _ _ _ _ _ m hb (Module.finBasis ℝ (ℝ × ℝ))).restrict
          (s ∩ grushinHalfPlane))
        (fun y ↦ ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀
          ((extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) α₀).symm y))) =
      ∫⁻ y in s ∩ grushinHalfPlane, ENNReal.ofReal (grushinVolumeDensity α y.1) ∂volume := by
    rintro m hb rfl
    rw [finBasis_prod_addHaar_grushin α α₀, Measure.restrict_smul, lintegral_smul_measure,
      ENNReal.smul_def, smul_eq_mul,
      show (Real.toNNReal (grushinVolumeDensity α α₀.1 /
          TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀) : ENNReal) =
        ENNReal.ofReal (grushinVolumeDensity α α₀.1 /
          TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀) from rfl,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hhalf_meas : MeasurableSet grushinHalfPlane := by
      rw [grushinHalfPlane_eq_prod]
      exact measurableSet_Ioi.prod MeasurableSet.univ
    refine setLIntegral_congr_fun (hs.inter hhalf_meas) fun y hy ↦ ?_
    have hy_half : y ∈ grushinHalfPlane := hy.2
    have hy_tgt : y ∈ (extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) α₀).target := by
      rw [← (extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) α₀).image_source_eq_target]
      refine ⟨(⟨y.1, mem_grushinHalfPlane_iff.mp hy_half⟩, y.2), ?_, ?_⟩
      · rw [extChartAt_source, hsrc]; trivial
      · exact hext_eq _
    have hsymm_eq : toHalf ((extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) α₀).symm y) = y := by
      rw [← hext_eq ((extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) α₀).symm y),
        (extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) α₀).right_inv hy_tgt]
    have hfst_eq : (((extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) α₀).symm y).1 : ℝ) = y.1 :=
      congrArg Prod.fst hsymm_eq
    rw [chartVolumeDensity_grushin_eq α α₀ ((extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) α₀).symm y), hfst_eq,
      ← ENNReal.ofReal_mul (div_nonneg (grushinVolumeDensity_pos α
        (mem_grushinOpenPosReal_iff.mp α₀.1.2)).le hρ_pos.le)]
    congr 1
    have hα₀_ne : grushinVolumeDensity α α₀.1 ≠ 0 :=
      (grushinVolumeDensity_pos α (mem_grushinOpenPosReal_iff.mp α₀.1.2)).ne'
    field_simp [hα₀_ne, hρ_pos.ne']
  rw [hcast TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE hms_eq.symm]

/-- Exact integration formula on `GrushinPlane α` (`Quantum_confinement.tex:302-303`). -/
theorem integral_grushinPlane (α : ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : Integrable (fun q : GrushinPlane α ↦ φ (grushinPlaneToHalfPlane α q))
      (TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinPlane α))) :
    ∫ q : GrushinPlane α, φ (grushinPlaneToHalfPlane α q)
        ∂TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinPlane α) =
      ∫ p in grushinHalfPlane, φ p * grushinVolumeDensity α p.1 ∂volume := by
  have hemb := measurableEmbedding_grushinPlaneToHalfPlane α
  have hφ_int : Integrable φ (grushinMeasure α) := by
    rw [← map_grushinPlaneToHalfPlane_riemannianVolume α]
    exact hemb.integrable_map_iff.mpr hφ
  have hmeas_w : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (grushinVolumeDensity α p.1)) := by
    simp_rw [grushinVolumeDensity_def]
    exact ENNReal.continuous_ofReal.measurable.comp
      ((measurable_id.pow_const (-α)).comp measurable_fst)
  rw [← hemb.integral_map φ, map_grushinPlaneToHalfPlane_riemannianVolume α, grushinMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas_w
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun
    (by rw [grushinHalfPlane_eq_prod]; exact measurableSet_Ioi.prod MeasurableSet.univ)
    fun p hp ↦ ?_
  rw [smul_eq_mul, mul_comm, ENNReal.toReal_ofReal
    (grushinVolumeDensity_pos α (mem_grushinHalfPlane_iff.mp hp)).le]

/-! ### 5. Laplace–Beltrami Operator (`\eqref{laplace}`, `Quantum_confinement.tex:304-307`) -/

private def grushinPartialX :
    (q : grushinOpenPosReal × ℝ) → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q :=
  prodVectorField
    (fun x : grushinOpenPosReal ↦
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) x).symm
        ((NormedSpace.fromTangentSpace (E := ℝ) (x : ℝ)).symm 1))
    (0 : (y : ℝ) → TangentSpace 𝓘(ℝ) y)

private lemma grushinPartialX_fst (q : grushinOpenPosReal × ℝ) :
    (grushinPartialX q).1 = 1 := by
  rw [grushinPartialX, prodVectorField_fst, tangentSpaceOpenEquiv_symm_apply,
    NormedSpace.fromTangentSpace_symm_apply]

private lemma grushinPartialX_snd (q : grushinOpenPosReal × ℝ) :
    (grushinPartialX q).2 = 0 := by
  rw [grushinPartialX, prodVectorField_snd]; rfl

private def grushinPartialY :
    (q : grushinOpenPosReal × ℝ) → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q :=
  prodVectorField (0 : (x : grushinOpenPosReal) → TangentSpace 𝓘(ℝ) x)
    (fun y : ℝ ↦ (NormedSpace.fromTangentSpace (E := ℝ) y).symm 1)

private lemma grushinPartialY_fst (q : grushinOpenPosReal × ℝ) :
    (grushinPartialY q).1 = 0 := by
  rw [grushinPartialY, prodVectorField_fst]; rfl

private lemma grushinPartialY_snd (q : grushinOpenPosReal × ℝ) :
    (grushinPartialY q).2 = 1 := by
  rw [grushinPartialY, prodVectorField_snd, NormedSpace.fromTangentSpace_symm_apply]

private lemma contMDiff_unitOpenPosRealField :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun x : grushinOpenPosReal ↦
        (⟨x, (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) x).symm
          ((NormedSpace.fromTangentSpace (E := ℝ) (x : ℝ)).symm 1)⟩ :
          TangentBundle 𝓘(ℝ) grushinOpenPosReal)) :=
  fun x₀ ↦ by
    rw [contMDiffAt_section_iff]
    refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℝ x₀).open_source.mem_nhds (mem_chart_source ℝ x₀)] with x hx
    have hb : x ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) x₀).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hx
    have hsymm' : ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) x₀).linearEquivAt ℝ x hb).symm 1 =
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) x).symm
          ((NormedSpace.fromTangentSpace (E := ℝ) (x : ℝ)).symm 1) := by
      rw [Trivialization.linearEquivAt_symm_apply _ x hb,
        ← Trivialization.symmL_apply (R := ℝ) _ hb]
      apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) x).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, NormedSpace.fromTangentSpace_symm_apply,
        tangentSpaceOpenEquiv_apply]
      exact openPosReal_symmL_apply x₀ x 1
    simpa only [Trivialization.linearEquivAt_apply _ _ hb] using
      (hsymm' ▸ LinearEquiv.apply_symm_apply
        ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) x₀).linearEquivAt ℝ x hb) 1)

private lemma contMDiff_unitRealField :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun y : ℝ ↦
        (⟨y, (NormedSpace.fromTangentSpace (E := ℝ) y).symm 1⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
  fun y₀ ↦ (contMDiffAt_section_iff ..).mpr <| (contMDiffAt_const (c :=
    (1 : ℝ))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by
      change ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) y₀) ⟨y, (1 : ℝ)⟩).2 = 1
      rw [trivializationAt_model_space_apply])

private lemma leviCivita_real_unitField (y : ℝ) (v : TangentSpace 𝓘(ℝ) y) :
    leviCivitaConnection 𝓘(ℝ) ℝ
      (fun s : ℝ ↦ (NormedSpace.fromTangentSpace (E := ℝ) s).symm 1) y v = 0 := by
  apply (tangentSpaceCastModel 𝓘(ℝ) y).injective
  rw [map_zero]
  have heq := leviCivitaConnection_eq_fderiv_model_space (F := ℝ) (x := y)
    (V := fun s : ℝ ↦ (NormedSpace.fromTangentSpace (E := ℝ) s).symm 1)
    (differentiableAt_const (x := y) (1 : ℝ)) (tangentSpaceCastModel 𝓘(ℝ) y v)
  rw [ContinuousLinearEquiv.symm_apply_apply] at heq
  rw [heq]
  change fderiv ℝ (Function.const ℝ (1 : ℝ)) y (tangentSpaceCastModel 𝓘(ℝ) y v) = 0
  rw [fderiv_const]
  rfl

private lemma leviCivita_openPosReal_unitField (x : grushinOpenPosReal) (v : TangentSpace 𝓘(ℝ) x) :
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t) :=
      IsContMDiffRiemannianBundle.of_le le_top
    let g₁ := contMDiffRiemannianMetricOpen (I := 𝓘(ℝ)) (n := ∞) grushinOpenPosReal
    let _ : RiemannianBundle (fun t : grushinOpenPosReal ↦ TangentSpace 𝓘(ℝ) t) :=
      ⟨g₁.toRiemannianMetric⟩
    leviCivitaConnection 𝓘(ℝ) grushinOpenPosReal
      (fun t : grushinOpenPosReal ↦
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t).symm
          ((NormedSpace.fromTangentSpace (E := ℝ) (t : ℝ)).symm 1)) x v = 0 := by
  dsimp only
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t) :=
    IsContMDiffRiemannianBundle.of_le le_top
  let g₁ := contMDiffRiemannianMetricOpen (I := 𝓘(ℝ)) (n := ∞) grushinOpenPosReal
  let _ : RiemannianBundle (fun t : grushinOpenPosReal ↦ TangentSpace 𝓘(ℝ) t) :=
    ⟨g₁.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) 1 ℝ
      (fun t : grushinOpenPosReal ↦ TangentSpace 𝓘(ℝ) t) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hiso := isLocalRiemannianIsometry_openPosReal_val
  let X : (y : ℝ) → TangentSpace 𝓘(ℝ) y :=
    fun y ↦ (NormedSpace.fromTangentSpace (E := ℝ) y).symm 1
  have hpull : VectorField.mpullback 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : grushinOpenPosReal → ℝ) X =
      fun t : grushinOpenPosReal ↦
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t).symm
          ((NormedSpace.fromTangentSpace (E := ℝ) (t : ℝ)).symm 1) := funext fun t ↦ by
    have h1 := hiso.mfderiv_apply_mpullback X t
    rw [mfderiv_subtype_val] at h1
    apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t).injective
    have hX : X (t : ℝ) =
        tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t
          ((tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t).symm
            ((NormedSpace.fromTangentSpace (E := ℝ) (t : ℝ)).symm 1)) :=
      (ContinuousLinearEquiv.apply_symm_apply _ _).symm
    exact h1.trans hX
  have hlc := hiso.mfderiv_leviCivitaConnection_mpullback (Y := X) (x := x)
    (contMDiff_unitRealField.mdifferentiable (by simp) _) v
  rw [hpull, leviCivita_real_unitField (x : ℝ) (mfderiv 𝓘(ℝ) 𝓘(ℝ) Subtype.val x v),
    mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hlc
  apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) x).injective
  rw [map_zero]
  exact hlc

private lemma mvfderiv_comp_toHalf_grushinPartialX {φ : ℝ × ℝ → ℝ}
    {q : grushinOpenPosReal × ℝ} (hφ : DifferentiableAt ℝ φ ((q.1 : ℝ), q.2)) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (fun w : grushinOpenPosReal × ℝ ↦ φ ((w.1 : ℝ), w.2)) q
        (grushinPartialX q) =
      deriv (fun s : ℝ ↦ φ (s, q.2)) (q.1 : ℝ) := by
  rcases q with ⟨x₀, y₀⟩
  have hmd : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun w : grushinOpenPosReal × ℝ ↦ φ ((w.1 : ℝ), w.2)) (x₀, y₀) := by
    have hto : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ)
        (fun w : grushinOpenPosReal × ℝ ↦ ((w.1 : ℝ), w.2)) (x₀, y₀) :=
      ((contMDiff_subtype_val.comp contMDiff_fst).prodMk_space contMDiff_snd).mdifferentiable
        one_ne_zero (x₀, y₀)
    exact hφ.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp (x₀, y₀) hto
  let v₀ : TangentSpace 𝓘(ℝ) x₀ :=
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) x₀).symm
      ((NormedSpace.fromTangentSpace (E := ℝ) (x₀ : ℝ)).symm 1)
  have hcomp := mvfderiv_comp_apply (I := 𝓘(ℝ).prod 𝓘(ℝ)) (I' := 𝓘(ℝ))
    (f := fun s : grushinOpenPosReal ↦ (s, y₀))
    (g := fun w : grushinOpenPosReal × ℝ ↦ φ ((w.1 : ℝ), w.2)) x₀ hmd
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const) v₀
  rw [show mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun s : grushinOpenPosReal ↦ (s, y₀)) x₀ v₀ =
        grushinPartialX (x₀, y₀) by
      rw [mfderiv_prod_left]
      apply (tangentSpaceProdEquiv (x₀, y₀)).injective
      rw [grushinPartialX, tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_apply]
      rfl] at hcomp
  have hslice_diff : DifferentiableAt ℝ (fun s : ℝ ↦ φ (s, y₀)) (x₀ : ℝ) :=
    hφ.comp (x₀ : ℝ) (differentiableAt_id.prodMk (differentiableAt_const y₀))
  have hcomp2 := mvfderiv_comp_apply (I := 𝓘(ℝ)) (I' := 𝓘(ℝ))
    (f := (Subtype.val : grushinOpenPosReal → ℝ)) (g := fun s : ℝ ↦ φ (s, y₀)) x₀
    hslice_diff.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) v₀
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hcomp2
  rw [← hcomp]
  change mvfderiv 𝓘(ℝ) ((fun s : ℝ ↦ φ (s, y₀)) ∘ Subtype.val) x₀ v₀ = _
  rw [hcomp2, TauCeti.mvfderiv_eq_fderiv_apply, NormedSpace.fromTangentSpace_symm_apply,
    fderiv_apply_one_eq_deriv]

private lemma mvfderiv_comp_toHalf_grushinPartialY {φ : ℝ × ℝ → ℝ}
    {q : grushinOpenPosReal × ℝ} (hφ : DifferentiableAt ℝ φ ((q.1 : ℝ), q.2)) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (fun w : grushinOpenPosReal × ℝ ↦ φ ((w.1 : ℝ), w.2)) q
        (grushinPartialY q) =
      deriv (fun t : ℝ ↦ φ ((q.1 : ℝ), t)) q.2 := by
  rcases q with ⟨x₀, y₀⟩
  have hmd : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun w : grushinOpenPosReal × ℝ ↦ φ ((w.1 : ℝ), w.2)) (x₀, y₀) := by
    have hto : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ)
        (fun w : grushinOpenPosReal × ℝ ↦ ((w.1 : ℝ), w.2)) (x₀, y₀) :=
      ((contMDiff_subtype_val.comp contMDiff_fst).prodMk_space contMDiff_snd).mdifferentiable
        one_ne_zero (x₀, y₀)
    exact hφ.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp (x₀, y₀) hto
  have hcomp := mvfderiv_comp_apply (I := 𝓘(ℝ).prod 𝓘(ℝ)) (I' := 𝓘(ℝ))
    (f := fun t : ℝ ↦ (x₀, t))
    (g := fun w : grushinOpenPosReal × ℝ ↦ φ ((w.1 : ℝ), w.2)) y₀ hmd
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    ((NormedSpace.fromTangentSpace (E := ℝ) y₀).symm 1)
  rw [show mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun t : ℝ ↦ (x₀, t)) y₀
        ((NormedSpace.fromTangentSpace (E := ℝ) y₀).symm 1) = grushinPartialY (x₀, y₀) by
      rw [mfderiv_prod_right]
      apply (tangentSpaceProdEquiv (x₀, y₀)).injective
      rw [grushinPartialY, tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_apply]
      rfl] at hcomp
  rw [← hcomp]
  change mvfderiv 𝓘(ℝ) (fun t : ℝ ↦ φ ((x₀ : ℝ), t)) y₀
    ((NormedSpace.fromTangentSpace (E := ℝ) y₀).symm 1) = _
  rw [TauCeti.mvfderiv_eq_fderiv_apply, NormedSpace.fromTangentSpace_symm_apply,
    fderiv_apply_one_eq_deriv]

/-- Exact Laplace–Beltrami operator on `GrushinPlane α` (`Quantum_confinement.tex:306`, Equation
`\eqref{laplace}`). -/
theorem laplaceBeltrami_grushinPlane (α : ℝ) {u : ℝ × ℝ → ℝ} (q : GrushinPlane α)
    (hu : ContDiffAt ℝ 2 u (grushinPlaneToHalfPlane α q)) :
    laplaceBeltrami (𝓘(ℝ).prod 𝓘(ℝ))
        (fun r ↦ u (grushinPlaneToHalfPlane α r)) q =
      grushinLaplaceBeltramiExpr α (fun x y ↦ u (x, y))
        (grushinPlaneToHalfPlane α q).1 (grushinPlaneToHalfPlane α q).2 := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  let g₁ := contMDiffRiemannianMetricOpen (I := 𝓘(ℝ)) (n := ∞) grushinOpenPosReal
  let _ : RiemannianBundle (fun x : grushinOpenPosReal ↦ TangentSpace 𝓘(ℝ) x) :=
    ⟨g₁.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) 1 ℝ
      (fun x : grushinOpenPosReal ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  let _ : RiemannianBundle (fun p : grushinOpenPosReal × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :=
    ⟨(grushinPlaneMetric α).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (ℝ × ℝ)
      (fun p : grushinOpenPosReal × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :=
    Bundle.instIsContMDiffRiemannianBundle (grushinPlaneMetric α)
  let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) 1 (ℝ × ℝ)
      (fun p : grushinOpenPosReal × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) 1 ℝ (fun y : ℝ ↦ TangentSpace 𝓘(ℝ) y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (ω : ℕ∞ω) by simp)
  let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) 1 (ℝ × ℝ)
      (fun p : GrushinPlane α ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  let toHalf : grushinOpenPosReal × ℝ → ℝ × ℝ := fun p ↦ ((p.1 : ℝ), p.2)
  have htoHalf_md : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) 2 toHalf :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hu_m : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 2 (u ∘ toHalf) q.ofWithMetric :=
    hu.contMDiffAt.comp q.ofWithMetric (htoHalf_md q.ofWithMetric)
  have hiso := isLocalRiemannianIsometry_ofWithMetric (grushinPlaneMetric α)
  rw [show (fun r : GrushinPlane α ↦ u (grushinPlaneToHalfPlane α r)) =
      (u ∘ toHalf) ∘ TauCeti.WithMetric.ofWithMetric from rfl,
    hiso.laplaceBeltrami_comp hu_m]
  set z := q.ofWithMetric
  have hx₀ : 0 < (z.1 : ℝ) := mem_grushinOpenPosReal_iff.mp z.1.2
  have hwarp_ne : grushinWarpFun α z.1 ≠ 0 := grushinWarpFun_ne_zero α z.1
  have hwarp : IsWarpedProduct 𝓘(ℝ) 𝓘(ℝ) ℝ (grushinWarpFun α) := by
    refine ⟨fun p v w ↦ ?_⟩
    change (grushinPlaneMetric α).inner p v w = _
    rw [grushinPlaneMetric_def, Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
      Bundle.ContMDiffRiemannianMetric.ofLE_inner]
    rfl
  let e₀ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z := grushinPartialX z
  let e₁ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z := (grushinWarpFun α z.1)⁻¹ • grushinPartialY z
  have he₀ : inner ℝ e₀ e₀ = 1 := by
    change (grushinPlaneMetric α).inner z (grushinPartialX z) (grushinPartialX z) = 1
    rw [grushinPlaneMetric_inner, grushinPartialX_fst, grushinPartialX_snd]
    norm_num
  have he₀₁ : inner ℝ e₀ e₁ = 0 := by
    rw [inner_smul_right]
    change _ * (grushinPlaneMetric α).inner z (grushinPartialX z) (grushinPartialY z) = 0
    rw [grushinPlaneMetric_inner, grushinPartialX_fst, grushinPartialX_snd,
      grushinPartialY_fst, grushinPartialY_snd]
    norm_num
  have he₁ : inner ℝ e₁ e₁ = 1 := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    change _ * (_ * (grushinPlaneMetric α).inner z (grushinPartialY z) (grushinPartialY z)) = 1
    rw [grushinPlaneMetric_inner, grushinPartialY_fst, grushinPartialY_snd, grushinWarpFun_apply]
    have hsq : (z.1 : ℝ) ^ (-2 * α) = ((z.1 : ℝ) ^ (-α)) ^ 2 := by
      rw [← Real.rpow_natCast ((z.1 : ℝ) ^ (-α)) 2, ← Real.rpow_mul hx₀.le]
      ring_nf
    rw [hsq]
    field_simp [hwarp_ne]
    ring
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) :=
    OrthonormalBasis.mkOfOrthogonalEqBot (v := ![e₀, e₁])
      (by
        rw [orthonormal_iff_ite]
        intro i j
        fin_cases i <;> fin_cases j
        · exact he₀
        · exact he₀₁
        · rw [real_inner_comm]; exact he₀₁
        · exact he₁)
      (by
        rw [Submodule.eq_bot_iff]
        intro w hw
        have h0 := hw e₀ (Submodule.subset_span ⟨0, rfl⟩)
        have h1 := hw e₁ (Submodule.subset_span ⟨1, rfl⟩)
        change (grushinPlaneMetric α).inner z (grushinPartialX z) w = 0 at h0
        rw [inner_smul_left, RCLike.conj_to_real] at h1
        change (grushinWarpFun α z.1)⁻¹ *
          (grushinPlaneMetric α).inner z (grushinPartialY z) w = 0 at h1
        rw [grushinPlaneMetric_inner, grushinPartialX_fst, grushinPartialX_snd] at h0
        rw [grushinPlaneMetric_inner, grushinPartialY_fst, grushinPartialY_snd] at h1
        have hw1 : w.1 = 0 := by linarith
        have hw2 : w.2 = 0 := by
          have hpow_ne : (z.1 : ℝ) ^ (-2 * α) ≠ 0 := (Real.rpow_pos_of_pos hx₀ (-2 * α)).ne'
          have h1' : (z.1 : ℝ) ^ (-2 * α) * w.2 = 0 := by
            have h2 := (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hwarp_ne)
            linarith
          exact (mul_eq_zero.mp h1').resolve_left hpow_ne
        exact Prod.ext hw1 hw2)
  rw [laplaceBeltrami_eq_sum_hessian (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ toHalf) z b, Fin.sum_univ_two,
    show b 0 = e₀ by simp [b], show b 1 = e₁ by simp [b], hessian_smul_left, hessian_smul_right]
  have h1_md := (contMDiff_unitOpenPosRealField.mdifferentiable (by simp)) z.1
  have h0R_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (fun x : grushinOpenPosReal ↦
        (⟨x, (0 : (x : grushinOpenPosReal) → TangentSpace 𝓘(ℝ) x) x⟩ :
          TangentBundle 𝓘(ℝ) grushinOpenPosReal)) z.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt (n := 1) one_ne_zero
  have h0Y_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (fun y : ℝ ↦ (⟨y, (0 : (y : ℝ) → TangentSpace 𝓘(ℝ) y) y⟩ : TangentBundle 𝓘(ℝ) ℝ)) z.2 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt (n := 1) one_ne_zero
  have h2_md := (contMDiff_unitRealField.mdifferentiable (by simp)) z.2
  have hX_md : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)).tangent
      (fun w ↦ (⟨w, grushinPartialX w⟩ :
        TangentBundle (𝓘(ℝ).prod 𝓘(ℝ)) (grushinOpenPosReal × ℝ))) z :=
    mdifferentiableAt_prodVectorField (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) h1_md h0Y_md
  have hY_md : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)).tangent
      (fun w ↦ (⟨w, grushinPartialY w⟩ :
        TangentBundle (𝓘(ℝ).prod 𝓘(ℝ)) (grushinOpenPosReal × ℝ))) z :=
    mdifferentiableAt_prodVectorField (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) h0R_md h2_md
  have hwarp_md := (contMDiff_grushinWarpFun α).mdifferentiable (by simp) z.1
  have hlcX : leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) (grushinOpenPosReal × ℝ)
      grushinPartialX z (grushinPartialX z) = 0 := by
    apply (tangentSpaceProdEquiv z).injective
    rw [map_zero, grushinPartialX,
      hwarp.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero hwarp_md h1_md]
    exact Prod.ext (leviCivita_openPosReal_unitField z.1 _)
      (by rw [tangentSpaceProdEquiv_prodVectorField]; simp)
  have hgrad_warp : mgradient 𝓘(ℝ) (grushinWarpFun α) z.1 =
      ((-α) * (z.1 : ℝ) ^ (-α - 1)) •
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) z.1).symm
          ((NormedSpace.fromTangentSpace (E := ℝ) (z.1 : ℝ)).symm 1) := by
    have hiso_open := isLocalRiemannianIsometry_openPosReal_val
    have hmd_rpow : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ t ^ (-α)) (z.1 : ℝ) :=
      (Real.differentiableAt_rpow_const_of_ne (-α) hx₀.ne').mdifferentiableAt
    have hm := hiso_open.mfderiv_mgradient_comp (x := z.1) hmd_rpow
    change mfderiv 𝓘(ℝ) 𝓘(ℝ) Subtype.val z.1 (mgradient 𝓘(ℝ) (grushinWarpFun α) z.1) =
      mgradient 𝓘(ℝ) (fun t : ℝ ↦ t ^ (-α)) (z.1 : ℝ) at hm
    rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hm
    have hm' := congrArg (NormedSpace.fromTangentSpace (E := ℝ) (z.1 : ℝ)) hm
    rw [mgradient_real_eq_deriv, (Real.hasDerivAt_rpow_const (Or.inl hx₀.ne')).deriv] at hm'
    apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) z.1).injective
    apply (NormedSpace.fromTangentSpace (E := ℝ) (z.1 : ℝ)).injective
    rw [map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    exact hm'
  have hlcY : leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) (grushinOpenPosReal × ℝ)
      grushinPartialY z (grushinPartialY z) =
      -(grushinWarpFun α z.1 * ((-α) * (z.1 : ℝ) ^ (-α - 1))) • grushinPartialX z := by
    apply (tangentSpaceProdEquiv z).injective
    rw [map_smul, grushinPartialY, grushinPartialX,
      hwarp.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hwarp_md h0R_md h2_md,
      tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField, hgrad_warp]
    ext
    · simp only [Prod.smul_mk,
        (leviCivitaConnection 𝓘(ℝ) grushinOpenPosReal).isCovariantDerivativeOnUniv.zero,
        zero_apply, zero_sub]
      have h1 : inner ℝ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) z.2).symm 1)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) z.2).symm 1) = (1 : ℝ) := by
        rw [inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]
        simp
      rw [h1, mul_one, neg_smul, smul_smul]
    · simp only [Prod.smul_mk, smul_zero, Pi.zero_apply, map_zero, zero_div, zero_smul, add_zero,
        leviCivita_real_unitField z.2]
  have hu_nhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (toHalf z), ContDiffAt ℝ 2 u p :=
    hu.eventually (by decide : (2 : ℕ∞ω) ≠ (∞ : ℕ∞ω))
  have hu_ev : ∀ᶠ w in 𝓝 z,
      mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ toHalf) w (grushinPartialX w) =
        deriv (fun s : ℝ ↦ u (s, w.2)) (w.1 : ℝ) := by
    filter_upwards [htoHalf_md.continuous.continuousAt.preimage_mem_nhds hu_nhds] with w hw
    have hw' : ContDiffAt ℝ 2 u (toHalf w) := hw
    exact mvfderiv_comp_toHalf_grushinPartialX (hw'.differentiableAt (by decide))
  have hu_evY : ∀ᶠ w in 𝓝 z,
      mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ toHalf) w (grushinPartialY w) =
        deriv (fun t : ℝ ↦ u ((w.1 : ℝ), t)) w.2 := by
    filter_upwards [htoHalf_md.continuous.continuousAt.preimage_mem_nhds hu_nhds] with w hw
    have hw' : ContDiffAt ℝ 2 u (toHalf w) := hw
    exact mvfderiv_comp_toHalf_grushinPartialY (hw'.differentiableAt (by decide))
  have hdx_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ deriv (fun s : ℝ ↦ u (s, p.2)) p.1)
      (toHalf z) := by
    have hfd_c1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ u p (1, 0)) (toHalf z) :=
      ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
    have hfd_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ u p (1, 0)) (toHalf z) :=
      hfd_c1.differentiableAt one_ne_zero
    refine hfd_diff.congr_of_eventuallyEq ?_
    filter_upwards [hu_nhds] with p hp
    have hp' : ContDiffAt ℝ 2 u p := hp
    have hp_diff := hp'.differentiableAt (by decide)
    have h1 : HasFDerivAt (fun s : ℝ ↦ (s, p.2)) (ContinuousLinearMap.inl ℝ ℝ ℝ) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have hd := (hp_diff.hasFDerivAt.comp p.1 h1).hasDerivAt.deriv
    simpa [Function.comp_def] using hd
  have hdy_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ deriv (fun t : ℝ ↦ u (p.1, t)) p.2)
      (toHalf z) := by
    have hfd_c1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ u p (0, 1)) (toHalf z) :=
      ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
    have hfd_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ u p (0, 1)) (toHalf z) :=
      hfd_c1.differentiableAt one_ne_zero
    refine hfd_diff.congr_of_eventuallyEq ?_
    filter_upwards [hu_nhds] with p hp
    have hp' : ContDiffAt ℝ 2 u p := hp
    have hp_diff := hp'.differentiableAt (by decide)
    have h1 : HasFDerivAt (fun t : ℝ ↦ (p.1, t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hd := (hp_diff.hasFDerivAt.comp p.2 h1).hasDerivAt.deriv
    simpa [Function.comp_def] using hd
  have hXX : mvfderiv (𝓘(ℝ).prod 𝓘(ℝ))
      (fun w ↦ mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ toHalf) w (grushinPartialX w)) z
      (grushinPartialX z) = deriv (deriv (fun s : ℝ ↦ u (s, z.2))) (z.1 : ℝ) := by
    rw [Filter.EventuallyEq.mvfderiv_eq hu_ev, mvfderiv_comp_toHalf_grushinPartialX hdx_diff]
  have hYY : mvfderiv (𝓘(ℝ).prod 𝓘(ℝ))
      (fun w ↦ mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ toHalf) w (grushinPartialY w)) z
      (grushinPartialY z) = deriv (deriv (fun t : ℝ ↦ u ((z.1 : ℝ), t))) z.2 := by
    rw [Filter.EventuallyEq.mvfderiv_eq hu_evY, mvfderiv_comp_toHalf_grushinPartialY hdy_diff]
  have hX0 : mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ toHalf) z (grushinPartialX z) =
      deriv (fun s : ℝ ↦ u (s, z.2)) (z.1 : ℝ) :=
    mvfderiv_comp_toHalf_grushinPartialX (q := z) (hu.differentiableAt (by decide))
  change hessian (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ toHalf) z (grushinPartialX z) (grushinPartialX z) +
      (grushinWarpFun α z.1)⁻¹ * ((grushinWarpFun α z.1)⁻¹ *
        hessian (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ toHalf) z (grushinPartialY z) (grushinPartialY z)) = _
  rw [hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ).prod 𝓘(ℝ)) z hu_m grushinPartialX
      grushinPartialX hX_md,
    hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ).prod 𝓘(ℝ)) z hu_m grushinPartialY
      grushinPartialY hY_md,
    hlcX, hlcY, map_zero, sub_zero, map_smul, smul_eq_mul, hX0, hXX, hYY,
    grushinLaplaceBeltramiExpr_def, grushinPlaneToHalfPlane_apply, grushinWarpFun_apply]
  have hpow2a : ((z.1 : ℝ) ^ (-α)) ^ 2 = ((z.1 : ℝ) ^ (2 * α))⁻¹ := by
    rw [← Real.rpow_natCast ((z.1 : ℝ) ^ (-α)) 2, ← Real.rpow_mul hx₀.le, ← Real.rpow_neg hx₀.le]
    ring_nf
  have hpow_step : (z.1 : ℝ) ^ (-α) * ((z.1 : ℝ) ^ (-α - 1)) =
      ((z.1 : ℝ) ^ (2 * α))⁻¹ * (z.1 : ℝ)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hx₀, Real.rpow_neg_one, ← mul_assoc,
      ← Real.rpow_add hx₀, ← Real.rpow_neg hx₀.le]
    ring_nf
  have h2a_ne : (z.1 : ℝ) ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hx₀ (2 * α)).ne'
  have hx_ne : (z.1 : ℝ) ≠ 0 := hx₀.ne'
  calc
    deriv (deriv (fun s ↦ u (s, z.2))) ↑z.1 +
        ((z.1 : ℝ) ^ (-α))⁻¹ * (((z.1 : ℝ) ^ (-α))⁻¹ *
          (deriv (deriv (fun t ↦ u (↑z.1, t))) z.2 -
            -((z.1 : ℝ) ^ (-α) * (-α * (z.1 : ℝ) ^ (-α - 1))) *
              deriv (fun s ↦ u (s, z.2)) ↑z.1))
      = deriv (deriv (fun s ↦ u (s, z.2))) ↑z.1 +
          (((z.1 : ℝ) ^ (-α)) ^ 2)⁻¹ * deriv (deriv (fun t ↦ u (↑z.1, t))) z.2 +
          (((z.1 : ℝ) ^ (-α)) ^ 2)⁻¹ * (-α * ((z.1 : ℝ) ^ (-α) * (z.1 : ℝ) ^ (-α - 1))) *
            deriv (fun s ↦ u (s, z.2)) ↑z.1 := by ring
    _ = deriv (deriv (fun s ↦ u (s, z.2))) ↑z.1 +
          (z.1 : ℝ) ^ (2 * α) * deriv (deriv (fun t ↦ u (↑z.1, t))) z.2 -
          α / ↑z.1 * deriv (fun s ↦ u (s, z.2)) ↑z.1 := by
        rw [hpow2a, inv_inv, hpow_step]
        field_simp [h2a_ne, hx_ne]
        ring

end Papers.arxiv_2101_04412

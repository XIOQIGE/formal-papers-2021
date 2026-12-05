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

public import PaperLib.Geometry.Riemannian.WarpedSurface
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2101_04412.GrushinManifold
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Riemannian Geometry of the Compactified $\alpha$-Grushin Cylinder $\widetilde{M}_\alpha$

This module formalizes the compactified $\alpha$-Grushin cylinder
$\widetilde{M}_\alpha = (\mathbb{R}^+ \times S^1, g_\alpha)$ with
$S^1 = \mathbb{R} / 2\pi\mathbb{Z}$
and warped-product metric $g_\alpha = \mathrm{d}x^2 + x^{-2\alpha}\,\mathrm{d}\theta^2$, together
with its Riemannian volume measure, its Laplace–Beltrami operator, and the smooth compactly
supported test-function space $C_c^\infty(\mathbb{R}^+ \times S^1; \mathbb{C})$ from Section 3 of
Eugenio Pozzoli, *Quantum confinement in $\alpha$-Grushin planes* (`arXiv:2101.04412v1`,
`Quantum_confinement.tex:368-379`).

## Main definitions

* `Papers.«arxiv-2101.04412».CylCircle`: the flat circle $S^1 = \mathbb{R} / 2\pi\mathbb{Z}$
  equipped with `TauCeti.Manifold.flatAddCircleMetric (2 * Real.pi)`.
* `Papers.«arxiv-2101.04412».cylGrushinMetric` and `Papers.«arxiv-2101.04412».GrushinCylinder`:
  the warped-product Riemannian metric $g_\alpha = \mathrm{d}x^2 + x^{-2\alpha}\,\mathrm{d}\theta^2$
  and Riemannian manifold $\widetilde{M}_\alpha = (\mathbb{R}^+ \times S^1, g_\alpha)$.
* `Papers.«arxiv-2101.04412».grushinCylinderToProd` and `Papers.«arxiv-2101.04412».cylMeasure`:
  the canonical open embedding into $\mathbb{R} \times S^1$ and weighted product measure
  $x^{-\alpha}\,\mathrm{d}x\,\mathrm{d}\theta$.
* `Papers.«arxiv-2101.04412».CylTestFun`: smooth compactly supported complex test functions
  $C_c^\infty(\mathbb{R}^+ \times S^1; \mathbb{C})$, with differential operators
  `Papers.«arxiv-2101.04412».cylDerivX`, `Papers.«arxiv-2101.04412».cylDerivTheta`,
  `Papers.«arxiv-2101.04412».cylLaplaceTestFun`, gauge multiplier
  `Papers.«arxiv-2101.04412».cylGaugeTestFun`, and Fourier mode test functions
  `Papers.«arxiv-2101.04412».cylModeTestFun`.

## Main results

* `Papers.«arxiv-2101.04412».cylGrushinMetric_inner`: explicit formula
  $\mathrm{d}x^2 + x^{-2\alpha}\,\mathrm{d}\theta^2$ for the cylinder metric.
* `Papers.«arxiv-2101.04412».map_grushinCylinderToProd_riemannianVolume`: identification of the
  Riemannian volume measure of `GrushinCylinder α` with `cylMeasure α`.
* `Papers.«arxiv-2101.04412».isLocalRiemannianIsometry_grushinPlaneToCylinder` and
  `Papers.«arxiv-2101.04412».laplaceBeltrami_grushinCylinder`: covering local Riemannian isometry
  $M_\alpha \to \widetilde{M}_\alpha$ and exact Laplace–Beltrami formula
  $\Delta_\alpha u = \partial_x^2 u + x^{2\alpha}\,\partial_\theta^2 u - \frac{\alpha}{x}
  \partial_x u$ (`Quantum_confinement.tex:374`).
-/

public section

open Bundle Complex Filter Manifold MeasureTheory Set TauCeti.Manifold Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace Manifold Matrix

noncomputable section

namespace Papers.arxiv_2101_04412

/-! ### 1. Flat Circle $S^1 = \mathbb{R} / 2\pi\mathbb{Z}$ and Warped Cylinder -/

private lemma two_pi_pos : 0 < 2 * Real.pi := by positivity

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩

/-- The flat circle $S^1 = \mathbb{R} / 2\pi\mathbb{Z}$ equipped with its canonical unit-speed
flat Riemannian metric (`Quantum_confinement.tex:370`). -/
abbrev CylCircle : Type :=
  TauCeti.WithMetric (TauCeti.Manifold.flatAddCircleMetric (2 * Real.pi))

/-- The warped-product Riemannian metric
$g_\alpha = \mathrm{d}x^2 + x^{-2\alpha}\,\mathrm{d}\theta^2$
on `grushinOpenPosReal × CylCircle` (`Quantum_confinement.tex:370`). -/
def cylGrushinMetric (α : ℝ) :
    Bundle.ContMDiffRiemannianMetric (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (ℝ × ℝ)
      (fun q : grushinOpenPosReal × CylCircle ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  (contMDiffRiemannianMetricOpen (I := 𝓘(ℝ)) (n := ∞)
    grushinOpenPosReal).warpedProdTangentSpace (grushinWarpFun α)
    (contMDiff_grushinWarpFun α) (grushinWarpFun_ne_zero α)
    (TauCeti.WithMetric.metric (TauCeti.Manifold.flatAddCircleMetric (2 * Real.pi)))

theorem cylGrushinMetric_def (α : ℝ) :
    cylGrushinMetric α =
      (let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
        IsContMDiffRiemannianBundle.of_le le_top
      (contMDiffRiemannianMetricOpen (I := 𝓘(ℝ)) (n := ∞)
        grushinOpenPosReal).warpedProdTangentSpace (grushinWarpFun α)
        (contMDiff_grushinWarpFun α) (grushinWarpFun_ne_zero α)
        (TauCeti.WithMetric.metric (TauCeti.Manifold.flatAddCircleMetric (2 * Real.pi)))) := by
  rfl

private lemma inner_cylCircle_cast (θ : CylCircle) (v w : TangentSpace 𝓘(ℝ) θ) :
    inner ℝ v w = tangentSpaceCastModel 𝓘(ℝ) θ v * tangentSpaceCastModel 𝓘(ℝ) θ w := by
  rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  change (flatAddCircleMetric (2 * Real.pi)).inner θ.ofWithMetric
      ((tangentSpaceCastModel 𝓘(ℝ) θ.ofWithMetric).symm (tangentSpaceCastModel 𝓘(ℝ) θ v))
      ((tangentSpaceCastModel 𝓘(ℝ) θ.ofWithMetric).symm (tangentSpaceCastModel 𝓘(ℝ) θ w)) = _
  rw [flatAddCircleMetric_inner, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Evaluation of `cylGrushinMetric α` on tangent vectors `(v₁, v₂)` and `(w₁, w₂)` at
`q = (x, θ)` matches `dx² + x^{-2α} dθ²`. -/
@[simp]
theorem cylGrushinMetric_inner (α : ℝ) (q : grushinOpenPosReal × CylCircle)
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :
    (cylGrushinMetric α).inner q v w =
      v.1 * w.1 + (q.1 : ℝ) ^ (-2 * α) * v.2 * w.2 := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  rw [cylGrushinMetric_def, Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    contMDiffRiemannianMetricOpen_inner, grushinWarpFun_apply, tangentSpaceOpenEquiv_apply,
    tangentSpaceOpenEquiv_apply, tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply]
  have hx : 0 < (q.1 : ℝ) := mem_grushinOpenPosReal_iff.mp q.1.2
  have hpow : ((q.1 : ℝ) ^ (-α)) ^ 2 = (q.1 : ℝ) ^ (-2 * α) := by
    rw [← Real.rpow_natCast ((q.1 : ℝ) ^ (-α)) 2, ← Real.rpow_mul hx.le]
    ring_nf
  rw [hpow]
  have h1 : (RiemannianBundle.g (E := fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x)).inner (q.1 : ℝ)
      (v.1 : TangentSpace 𝓘(ℝ) (q.1 : ℝ)) (w.1 : TangentSpace 𝓘(ℝ) (q.1 : ℝ)) = v.1 * w.1 := by
    change inner ℝ (v.1 : ℝ) (w.1 : ℝ) = v.1 * w.1
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have h2 : (TauCeti.WithMetric.metric (flatAddCircleMetric (2 * Real.pi))).inner q.2
      (v.2 : TangentSpace 𝓘(ℝ) q.2) (w.2 : TangentSpace 𝓘(ℝ) q.2) = v.2 * w.2 := by
    let v₂ : TangentSpace 𝓘(ℝ) q.2 := v.2
    let w₂ : TangentSpace 𝓘(ℝ) q.2 := w.2
    change inner ℝ v₂ w₂ = v.2 * w.2
    rw [inner_cylCircle_cast]
    rfl
  rw [h1, h2]
  ring

/-- The compactified $\alpha$-Grushin cylinder $\widetilde{M}_\alpha = (\mathbb{R}^+ \times S^1,
g_\alpha)$ (`Quantum_confinement.tex:370`). -/
abbrev GrushinCylinder (α : ℝ) : Type :=
  TauCeti.WithMetric (cylGrushinMetric α)

scoped instance instNonemptyGrushinCylinder (α : ℝ) : Nonempty (GrushinCylinder α) :=
  ⟨TauCeti.WithMetric.toWithMetric (cylGrushinMetric α)
    (⟨1, mem_grushinOpenPosReal_iff.mpr one_pos⟩,
      TauCeti.WithMetric.toWithMetric (flatAddCircleMetric (2 * Real.pi)) 0)⟩

scoped instance instConnectedSpaceGrushinCylinder (α : ℝ) : ConnectedSpace (GrushinCylinder α) :=
  (TauCeti.WithMetric.homeomorph (cylGrushinMetric α)).symm.connectedSpace_iff.mp inferInstance

scoped instance instT2SpaceGrushinCylinder (α : ℝ) : T2Space (GrushinCylinder α) :=
  (TauCeti.WithMetric.homeomorph (cylGrushinMetric α)).symm.t2Space

scoped instance instSecondCountableTopologyGrushinCylinder (α : ℝ) :
    SecondCountableTopology (GrushinCylinder α) :=
  (TauCeti.WithMetric.homeomorph (cylGrushinMetric α)).isInducing.secondCountableTopology

/-- Canonical embedding of `GrushinCylinder α` into $\mathbb{R} \times S^1$. -/
def grushinCylinderToProd (α : ℝ) (q : GrushinCylinder α) : ℝ × AddCircle (2 * Real.pi) :=
  ((q.ofWithMetric.1 : ℝ), q.ofWithMetric.2.ofWithMetric)

theorem grushinCylinderToProd_def (α : ℝ) (q : GrushinCylinder α) :
    grushinCylinderToProd α q = ((q.ofWithMetric.1 : ℝ), q.ofWithMetric.2.ofWithMetric) := by
  rfl

@[simp]
theorem grushinCylinderToProd_apply (α : ℝ) (q : GrushinCylinder α) :
    grushinCylinderToProd α q = ((q.ofWithMetric.1 : ℝ), q.ofWithMetric.2.ofWithMetric) := by
  rfl

theorem continuous_grushinCylinderToProd (α : ℝ) :
    Continuous (grushinCylinderToProd α) :=
  ((continuous_subtype_val.comp continuous_fst).prodMk
    (TauCeti.WithMetric.continuous_ofWithMetric.comp continuous_snd)).comp
    TauCeti.WithMetric.continuous_ofWithMetric

theorem injective_grushinCylinderToProd (α : ℝ) :
    Function.Injective (grushinCylinderToProd α) := by
  intro q₁ q₂ h
  apply TauCeti.WithMetric.ofWithMetric_injective
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [grushinCylinderToProd_apply] at h1 h2
  exact Prod.ext (Subtype.ext h1) (TauCeti.WithMetric.ofWithMetric_injective h2)

theorem range_grushinCylinderToProd (α : ℝ) :
    Set.range (grushinCylinderToProd α) = Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
  ext ⟨x, θ⟩
  constructor
  · rintro ⟨q, hq⟩
    rw [← hq, grushinCylinderToProd_apply]
    exact ⟨mem_grushinOpenPosReal_iff.mp q.ofWithMetric.1.2, trivial⟩
  · rintro ⟨hx, -⟩
    exact ⟨TauCeti.WithMetric.toWithMetric (cylGrushinMetric α)
      (⟨x, mem_grushinOpenPosReal_iff.mpr hx⟩,
        TauCeti.WithMetric.toWithMetric (flatAddCircleMetric (2 * Real.pi)) θ), rfl⟩

theorem isOpenEmbedding_grushinCylinderToProd (α : ℝ) :
    Topology.IsOpenEmbedding (grushinCylinderToProd α) := by
  have hsub : Topology.IsOpenEmbedding
      (Prod.map (Subtype.val : grushinOpenPosReal → ℝ)
        (TauCeti.WithMetric.homeomorph (flatAddCircleMetric (2 * Real.pi)))) :=
    (grushinOpenPosReal.isOpen.isOpenEmbedding_subtypeVal).prodMap
      (TauCeti.WithMetric.homeomorph (flatAddCircleMetric (2 * Real.pi))).isOpenEmbedding
  have hcomp : grushinCylinderToProd α =
      Prod.map (Subtype.val : grushinOpenPosReal → ℝ)
        (TauCeti.WithMetric.homeomorph (flatAddCircleMetric (2 * Real.pi))) ∘
        TauCeti.WithMetric.homeomorph (cylGrushinMetric α) := by
    ext q <;> simp [grushinCylinderToProd_apply, TauCeti.WithMetric.coe_homeomorph]
  rw [hcomp]
  exact hsub.comp (TauCeti.WithMetric.homeomorph (cylGrushinMetric α)).isOpenEmbedding

theorem measurableEmbedding_grushinCylinderToProd (α : ℝ) :
    MeasurableEmbedding (grushinCylinderToProd α) :=
  (isOpenEmbedding_grushinCylinderToProd α).measurableEmbedding

/-! ### 2. Weighted Product Measure and Riemannian Volume Identification -/

/-- The weighted product measure $x^{-\alpha}\,\mathrm{d}x\,\mathrm{d}\theta$ on
$\mathbb{R} \times S^1$ supported on $\mathbb{R}^+ \times S^1$. -/
def cylMeasure (α : ℝ) : Measure (ℝ × AddCircle (2 * Real.pi)) :=
  ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun x ↦ ENNReal.ofReal (grushinVolumeDensity α x))).prod
    (volume : Measure (AddCircle (2 * Real.pi)))

theorem cylMeasure_def (α : ℝ) :
    cylMeasure α =
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (grushinVolumeDensity α x))).prod
        (volume : Measure (AddCircle (2 * Real.pi))) := by
  rfl

private lemma sigmaFinite_posReal_withDensity (α : ℝ) :
    SigmaFinite ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      (fun x ↦ ENNReal.ofReal (grushinVolumeDensity α x))) := by
  refine ⟨⟨{
    set := fun n : ℕ ↦ Set.Iic 0 ∪ Set.Icc (1 / (n + 1 : ℝ)) (n + 1)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      have hsub : Set.Icc (1 / (n + 1 : ℝ)) (n + 1) ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦
        (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)).trans_le hx.1
      have hfin : ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun x ↦ ENNReal.ofReal (grushinVolumeDensity α x)))
          (Set.Icc (1 / (n + 1 : ℝ)) (n + 1)) < ⊤ := by
        have hlt :
            grushinMeasure α (Set.Icc (1 / (n + 1 : ℝ)) (n + 1) ×ˢ Set.Icc (0 : ℝ) 1) < ⊤ :=
          grushinMeasure_lt_top_of_isCompact_subset (isCompact_Icc.prod isCompact_Icc)
            (fun p hp ↦ mem_grushinHalfPlane_iff.mpr (hsub hp.1))
        rw [grushinMeasure_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
          ENNReal.ofReal_one, mul_one] at hlt
        exact hlt
      have hzero : ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun x ↦ ENNReal.ofReal (grushinVolumeDensity α x))) (Set.Iic (0 : ℝ)) = 0 := by
        rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          show Set.Iic (0 : ℝ) ∩ Set.Ioi 0 = ∅ by ext x; simp, Measure.restrict_empty,
          lintegral_zero_measure]
      exact (measure_union_le _ _).trans_lt (by rw [hzero, zero_add]; exact hfin)
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_univ, iff_true]
      by_cases hx : x ≤ 0
      · exact ⟨0, Or.inl hx⟩
      · obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (lt_of_not_ge hx)
        obtain ⟨n₂, hn₂⟩ := exists_nat_ge x
        refine ⟨max n₁ n₂, Or.inr ⟨?_, ?_⟩⟩
        · have h1 : (n₁ : ℝ) + 1 ≤ (max n₁ n₂ : ℕ) + 1 := by
            exact_mod_cast Nat.succ_le_succ (le_max_left n₁ n₂)
          exact le_trans (one_div_le_one_div_of_le (by positivity) h1) hn₁.le
        · have h2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) + 1 := by
            exact_mod_cast le_trans (le_max_right n₁ n₂) (Nat.le_succ _)
          exact hn₂.trans h2
  }⟩⟩

scoped instance instSigmaFiniteCylMeasure (α : ℝ) : SigmaFinite (cylMeasure α) := by
  have _ := sigmaFinite_posReal_withDensity α
  rw [cylMeasure_def]
  infer_instance

theorem cylMeasure_lt_top_of_isCompact_subset {α : ℝ} {K : Set (ℝ × AddCircle (2 * Real.pi))}
    (hK : IsCompact K) (hK_sub : K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ) :
    cylMeasure α K < ⊤ := by
  let K₁ : Set ℝ := Prod.fst '' K
  have hK₁ : IsCompact K₁ := hK.image continuous_fst
  have hK₁_sub : K₁ ⊆ Set.Ioi (0 : ℝ) := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hK_sub hp).1
  have hsub : K ⊆ K₁ ×ˢ Set.univ := fun p hp ↦ ⟨⟨p, hp, rfl⟩, trivial⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [cylMeasure_def, Measure.prod_prod]
  refine ENNReal.mul_lt_top ?_ (by rw [AddCircle.measure_univ]; exact ENNReal.ofReal_lt_top)
  rw [withDensity_apply _ hK₁.measurableSet]
  by_cases hne : K₁.Nonempty
  · have hcont : ContinuousOn (grushinVolumeDensity α) K₁ := by
      intro x hx
      rw [show grushinVolumeDensity α = fun t : ℝ ↦ t ^ (-α) from
        funext (grushinVolumeDensity_def α)]
      exact (ContinuousAt.rpow_const continuousAt_id (Or.inl (hK₁_sub hx).ne')).continuousWithinAt
    obtain ⟨xm, -, hxm⟩ := hK₁.exists_isMaxOn hne hcont
    refine (setLIntegral_mono_ae' hK₁.measurableSet
      (Eventually.of_forall fun _ hx ↦ ENNReal.ofReal_le_ofReal (hxm hx))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((Measure.restrict_apply_le _ _).trans_lt hK₁.measure_lt_top)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma mem_chartAt_source_openPosReal' (x₀ x : grushinOpenPosReal) :
    x ∈ (chartAt ℝ x₀).source := by
  change x ∈ ((chartAt ℝ (x₀ : ℝ)).subtypeRestr ⟨x₀⟩).source
  simp

private lemma openPosReal_symmL_apply' (x₀ x : grushinOpenPosReal) (v : ℝ) :
    ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) x₀).symmL ℝ x v : ℝ) = v := by
  have hx : x ∈ (chartAt ℝ x₀).source := mem_chartAt_source_openPosReal' x₀ x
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
  exact h1.trans h_chain.symm

private lemma cylCircle_symmL_apply (θ₀ θ : CylCircle) (hθ : θ ∈ (chartAt ℝ θ₀).source) (v : ℝ) :
    ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀).symmL ℝ θ v : ℝ) = v := by
  have hθ' := (TauCeti.WithMetric.mem_chartAt_source_iff θ₀ θ).mp hθ
  have hb : θ ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hθ
  have hb' : θ.ofWithMetric ∈
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀.ofWithMetric).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hθ'
  have h1 : (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀).symmL ℝ θ v =
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀.ofWithMetric).symmL ℝ θ.ofWithMetric v := by
    rw [Trivialization.symmL_apply _ hb, Trivialization.symmL_apply _ hb']
    exact TauCeti.WithMetric.trivializationAt_linearEquivAt_symm_apply θ₀ θ hb hb' v
  have hz := (extChartAt 𝓘(ℝ) θ₀.ofWithMetric).map_source
    (by simpa only [extChartAt_source] using hθ')
  have h2 := congrArg (fun L ↦ L v) (TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ)) hθ')
  simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h2
  change ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀).symmL ℝ θ v : ℝ) = v
  rw [h1, h2]
  exact congrArg (fun L ↦ L v) (AddCircle.mfderiv_extChartAt_symm θ₀.ofWithMetric hz)

private lemma cyl_symmL_eq (α₀ q : grushinOpenPosReal × CylCircle)
    (hq : q ∈ (chartAt (ModelProd ℝ ℝ) α₀).source) (v : ℝ × ℝ) :
    ((trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))) α₀).symmL ℝ q v : ℝ × ℝ) = v := by
  have h := tangentSpaceProdEquiv_symmL_trivializationAt (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) hq v
  rw [tangentSpaceProdEquiv_apply] at h
  rw [h]
  exact Prod.ext (openPosReal_symmL_apply' α₀.1 q.1 v.1) (cylCircle_symmL_apply α₀.2 q.2 hq.2 v.2)

private lemma chartVolumeDensity_cyl_eq (α : ℝ) (α₀ q : grushinOpenPosReal × CylCircle)
    (hq : q ∈ (chartAt (ModelProd ℝ ℝ) α₀).source) :
    let _ : RiemannianBundle (fun p : grushinOpenPosReal × CylCircle ↦
        TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :=
      ⟨(cylGrushinMetric α).toRiemannianMetric⟩
    TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ q =
      grushinVolumeDensity α q.1 / grushinVolumeDensity α α₀.1 *
        TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀ := by
  let _ : RiemannianBundle (fun p : grushinOpenPosReal × CylCircle ↦
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :=
    ⟨(cylGrushinMetric α).toRiemannianMetric⟩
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
      change (cylGrushinMetric α).inner q _ _ = (cylGrushinMetric α).inner α₀ _ _
      rw [cylGrushinMetric_inner, cylGrushinMetric_inner,
        congrArg Prod.fst (cyl_symmL_eq α₀ q hq v), congrArg Prod.snd (cyl_symmL_eq α₀ q hq v),
        congrArg Prod.fst (cyl_symmL_eq α₀ q hq w), congrArg Prod.snd (cyl_symmL_eq α₀ q hq w),
        congrArg Prod.fst (cyl_symmL_eq α₀ α₀ (mem_chart_source _ α₀) (L v)),
        congrArg Prod.snd (cyl_symmL_eq α₀ α₀ (mem_chart_source _ α₀) (L v)),
        congrArg Prod.fst (cyl_symmL_eq α₀ α₀ (mem_chart_source _ α₀) (L w)),
        congrArg Prod.snd (cyl_symmL_eq α₀ α₀ (mem_chart_source _ α₀) (L w))]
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

private lemma finBasis_prod_addHaar_cyl (α : ℝ) (α₀ : grushinOpenPosReal × CylCircle) :
    let _ : RiemannianBundle (fun p : grushinOpenPosReal × CylCircle ↦
        TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :=
      ⟨(cylGrushinMetric α).toRiemannianMetric⟩
    (Module.finBasis ℝ (ℝ × ℝ)).addHaar =
      (Real.toNNReal (grushinVolumeDensity α α₀.1 /
          TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀)) •
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  let _ : RiemannianBundle (fun p : grushinOpenPosReal × CylCircle ↦
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :=
    ⟨(cylGrushinMetric α).toRiemannianMetric⟩
  have hx₀_pos : 0 < (α₀.1 : ℝ) ^ (-α) :=
    Real.rpow_pos_of_pos (mem_grushinOpenPosReal_iff.mp α₀.1.2) (-α)
  let D : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 ((α₀.1 : ℝ) ^ (-α)) hx₀_pos.ne'))
  let Φ : (ℝ × ℝ) ≃L[ℝ] ℂ := D.trans Complex.equivRealProdCLM.symm
  have hmap_ext := TauCeti.map_addHaar_eq_chartVolumeDensity_inv_smul_volume
    (I := 𝓘(ℝ).prod 𝓘(ℝ)) (F := ℂ) α₀ Φ fun v w ↦ by
      symm
      change (cylGrushinMetric α).inner α₀ _ _ = _
      rw [cylGrushinMetric_inner,
        congrArg Prod.fst (cyl_symmL_eq α₀ α₀ (mem_chart_source _ α₀) v),
        congrArg Prod.snd (cyl_symmL_eq α₀ α₀ (mem_chart_source _ α₀) v),
        congrArg Prod.fst (cyl_symmL_eq α₀ α₀ (mem_chart_source _ α₀) w),
        congrArg Prod.snd (cyl_symmL_eq α₀ α₀ (mem_chart_source _ α₀) w)]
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

private lemma volume_cylCircle_extChartAt_image (θ₀ : CylCircle) {A : Set CylCircle}
    (hA : MeasurableSet A) :
    (volume : Measure ℝ) ((extChartAt 𝓘(ℝ) θ₀) '' (A ∩ (extChartAt 𝓘(ℝ) θ₀).source)) =
      TauCeti.riemannianVolume 𝓘(ℝ) CylCircle (A ∩ (chartAt ℝ θ₀).source) := by
  have hchart := congrArg (fun μ : Measure CylCircle ↦ μ A)
    ((TauCeti.eq_riemannianVolume_iff (I := 𝓘(ℝ)) (M := CylCircle)).mp rfl θ₀)
  rw [Measure.restrict_apply hA, TauCeti.chartRiemannianVolume_apply (I := 𝓘(ℝ)) θ₀ hA] at hchart
  have hρ_pos := TauCeti.chartVolumeDensity_pos (I := 𝓘(ℝ)) θ₀ (mem_baseSet_trivializationAt _ _ θ₀)
  have hhaar : (Module.finBasis ℝ ℝ).addHaar =
      (TauCeti.chartVolumeDensity (I := 𝓘(ℝ)) θ₀ θ₀)⁻¹.toNNReal • (volume : Measure ℝ) :=
    Measure.map_id.symm.trans <| TauCeti.map_addHaar_eq_chartVolumeDensity_inv_smul_volume
      (I := 𝓘(ℝ)) (F := ℝ) θ₀ (ContinuousLinearEquiv.refl ℝ ℝ) fun v w ↦ by
        rw [inner_cylCircle_cast]
        have hcast (x : ℝ) :
            tangentSpaceCastModel 𝓘(ℝ) θ₀
              ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀).symmL ℝ θ₀ x) = x :=
          cylCircle_symmL_apply θ₀ θ₀ (mem_chart_source ℝ θ₀) x
        rw [hcast v, hcast w, ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.refl_apply,
          RCLike.inner_apply, conj_trivial, mul_comm]
  have hdens (θ : CylCircle) (hθ : θ ∈ (chartAt ℝ θ₀).source) :
      TauCeti.chartVolumeDensity (I := 𝓘(ℝ)) θ₀ θ =
        TauCeti.chartVolumeDensity (I := 𝓘(ℝ)) θ₀ θ₀ := by
    simp only [TauCeti.chartVolumeDensity_def]
    congr 2; ext i j
    simp only [Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL,
      inner_cylCircle_cast]
    have hcast (θ' : CylCircle) (hθ' : θ' ∈ (chartAt ℝ θ₀).source) (x : ℝ) :
        tangentSpaceCastModel 𝓘(ℝ) θ'
          ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) θ₀).symmL ℝ θ' x) = x :=
      cylCircle_symmL_apply θ₀ θ' hθ' x
    rw [hcast θ hθ, hcast θ hθ, hcast θ₀ (mem_chart_source ℝ θ₀),
      hcast θ₀ (mem_chart_source ℝ θ₀)]
  have hmeas_img : MeasurableSet ((extChartAt 𝓘(ℝ) θ₀) '' (A ∩ (extChartAt 𝓘(ℝ) θ₀).source)) := by
    rw [← Set.image_domRestrict]
    exact (TauCeti.measurableEmbedding_extChartAt_restrict (I := 𝓘(ℝ)) θ₀).measurableSet_image.mpr
      (hA.preimage measurable_subtype_coe)
  rw [hchart, setLIntegral_congr_fun hmeas_img (fun y hy ↦ congrArg ENNReal.ofReal <| hdens _ (by
        simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ) θ₀).map_target
          ((Set.image_mono inter_subset_right).trans
            (extChartAt 𝓘(ℝ) θ₀).image_source_eq_target.subset hy))),
    setLIntegral_const, hhaar, smul_apply, ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
  change _ = ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ)) θ₀ θ₀) *
      ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ)) θ₀ θ₀)⁻¹ * _
  rw [← ENNReal.ofReal_mul hρ_pos.le, mul_inv_cancel₀ hρ_pos.ne', ENNReal.ofReal_one, one_mul]

/-- Pushforward of the Riemannian volume measure of `GrushinCylinder α` along
`grushinCylinderToProd α`: it equals `cylMeasure α`. -/
theorem map_grushinCylinderToProd_riemannianVolume (α : ℝ) :
    Measure.map (grushinCylinderToProd α)
        (TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinCylinder α)) =
      cylMeasure α := by
  let _ : RiemannianBundle (fun q : grushinOpenPosReal × CylCircle ↦
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
    ⟨(cylGrushinMetric α).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (ℝ × ℝ)
      (fun q : grushinOpenPosReal × CylCircle ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
    Bundle.instIsContinuousRiemannianBundle (cylGrushinMetric α).toContinuousRiemannianMetric
  let μpos : Measure ℝ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun x ↦ ENNReal.ofReal (grushinVolumeDensity α x))
  let μsub : Measure grushinOpenPosReal := Measure.comap (Subtype.val : grushinOpenPosReal → ℝ) μpos
  have _ : SigmaFinite μpos := sigmaFinite_posReal_withDensity α
  have hval_emb : MeasurableEmbedding (Subtype.val : grushinOpenPosReal → ℝ) :=
    grushinOpenPosReal.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hmap_sub : Measure.map (Subtype.val : grushinOpenPosReal → ℝ) μsub = μpos := by
    have hrng : Set.range (Subtype.val : grushinOpenPosReal → ℝ) = Set.Ioi (0 : ℝ) := by
      rw [Subtype.range_coe_subtype]; exact coe_grushinOpenPosReal
    rw [hval_emb.map_comap, hrng, restrict_withDensity measurableSet_Ioi,
      Measure.restrict_restrict_of_subset Set.Subset.rfl]
  have _ : SigmaFinite μsub := by
    refine ⟨⟨{
      set := fun n ↦ Subtype.val ⁻¹' (spanningSets μpos n)
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ by
        rw [← Measure.map_apply hval_emb.measurable (measurableSet_spanningSets μpos n), hmap_sub]
        exact measure_spanningSets_lt_top μpos n
      spanning := by
        rw [← Set.preimage_iUnion, iUnion_spanningSets]
        rfl }⟩⟩
  have _ : IsFiniteMeasure (TauCeti.riemannianVolume 𝓘(ℝ) CylCircle) :=
    ⟨by rw [volume_flatAddCircleMetric]; exact ENNReal.ofReal_lt_top⟩
  have hvol_prod : TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (grushinOpenPosReal × CylCircle) =
      μsub.prod (TauCeti.riemannianVolume 𝓘(ℝ) CylCircle) := by
    symm
    rw [TauCeti.eq_riemannianVolume_iff]
    intro α₀
    have hρ_pos := TauCeti.chartVolumeDensity_pos (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀
      (mem_baseSet_trivializationAt _ _ α₀)
    let e2 := extChartAt 𝓘(ℝ) α₀.2
    let e12 := extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) α₀
    have hms_eq : (Prod.instMeasurableSpace : MeasurableSpace (ℝ × ℝ)) =
        TauCeti.extChartAtMeasurableSpaceE := BorelSpace.measurable_eq
    ext s hs
    have hsrc : (chartAt (ModelProd ℝ ℝ) α₀).source =
        (Set.univ : Set grushinOpenPosReal) ×ˢ (chartAt ℝ α₀.2).source := by
      ext q
      exact ⟨fun h ↦ ⟨trivial, h.2⟩, fun h ↦ ⟨mem_chartAt_source_openPosReal' α₀.1 q.1, h.2⟩⟩
    rw [hsrc, ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_apply hs,
      TauCeti.chartRiemannianVolume_apply (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ hs]
    have himg_meas : MeasurableSet (e12 '' (s ∩ e12.source)) := by
      have hm : @MeasurableSet (ℝ × ℝ) TauCeti.extChartAtMeasurableSpaceE
          (e12 '' (s ∩ e12.source)) := by
        let _ : MeasurableSpace (ℝ × ℝ) := TauCeti.extChartAtMeasurableSpaceE
        rw [← Set.image_domRestrict]
        exact (TauCeti.measurableEmbedding_extChartAt_restrict (I := 𝓘(ℝ).prod 𝓘(ℝ))
          α₀).measurableSet_image.mpr (hs.preimage measurable_subtype_coe)
      exact hms_eq ▸ hm
    have hcast : ∀ (m : MeasurableSpace (ℝ × ℝ)) (hb : @BorelSpace (ℝ × ℝ) _ m),
        m = Prod.instMeasurableSpace →
        @MeasureTheory.lintegral (ℝ × ℝ) m
          ((@Module.Basis.addHaar _ _ _ _ _ m hb (Module.finBasis ℝ (ℝ × ℝ))).restrict
            (e12 '' (s ∩ e12.source)))
          (fun y ↦ ENNReal.ofReal
            (TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ (e12.symm y))) =
        ∫⁻ y, (e12 '' (s ∩ e12.source)).indicator
          (fun w ↦ ENNReal.ofReal (grushinVolumeDensity α w.1)) y
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rintro m hb rfl
      rw [finBasis_prod_addHaar_cyl α α₀, Measure.restrict_smul, lintegral_smul_measure,
        ENNReal.smul_def, smul_eq_mul]
      change ENNReal.ofReal (grushinVolumeDensity α α₀.1 /
          TauCeti.chartVolumeDensity (I := 𝓘(ℝ).prod 𝓘(ℝ)) α₀ α₀) * _ = _
      rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_indicator himg_meas]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ e12 '' (s ∩ e12.source)
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        have hmem_src : e12.symm y ∈ (chartAt (ModelProd ℝ ℝ) α₀).source := by
          simpa only [e12, extChartAt_source] using e12.map_target
            ((Set.image_mono inter_subset_right |>.trans e12.image_source_eq_target.subset) hy)
        have hfst : ((e12.symm y).1 : ℝ) = y.1 := by
          have hy_tgt : y ∈ e12.target :=
            (Set.image_mono inter_subset_right |>.trans e12.image_source_eq_target.subset) hy
          have hri := congrArg Prod.fst (e12.right_inv hy_tgt)
          exact hri
        rw [chartVolumeDensity_cyl_eq α α₀ (e12.symm y) hmem_src, hfst,
          ← ENNReal.ofReal_mul (div_nonneg
            (grushinVolumeDensity_pos α (mem_grushinOpenPosReal_iff.mp α₀.1.2)).le hρ_pos.le)]
        congr 1
        have hα₀_ne : grushinVolumeDensity α α₀.1 ≠ 0 :=
          (grushinVolumeDensity_pos α (mem_grushinOpenPosReal_iff.mp α₀.1.2)).ne'
        field_simp [hα₀_ne, hρ_pos.ne']
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
    have hw_meas : Measurable (fun w : ℝ × ℝ ↦ ENNReal.ofReal (grushinVolumeDensity α w.1)) := by
      simp_rw [grushinVolumeDensity_def]
      exact ENNReal.continuous_ofReal.measurable.comp
        ((measurable_id.pow_const (-α)).comp measurable_fst)
    rw [hcast TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE hms_eq.symm,
      lintegral_prod _ (hw_meas.indicator himg_meas).aemeasurable]
    have hlhs : ∫⁻ x : grushinOpenPosReal,
        ((TauCeti.riemannianVolume 𝓘(ℝ) CylCircle).restrict (chartAt ℝ α₀.2).source)
          (Prod.mk x ⁻¹' s) ∂μsub =
        ∫⁻ x : ℝ, (if h : 0 < x then
          ENNReal.ofReal (grushinVolumeDensity α x) *
            ((TauCeti.riemannianVolume 𝓘(ℝ) CylCircle).restrict (chartAt ℝ α₀.2).source)
              (Prod.mk ⟨x, mem_grushinOpenPosReal_iff.mpr h⟩ ⁻¹' s)
          else 0) ∂volume := by
      let g : ℝ → ℝ≥0∞ := fun x ↦
        if h : 0 < x then
          ((TauCeti.riemannianVolume 𝓘(ℝ) CylCircle).restrict (chartAt ℝ α₀.2).source)
            (Prod.mk ⟨x, mem_grushinOpenPosReal_iff.mpr h⟩ ⁻¹' s)
        else 0
      have hg_meas : Measurable g := by
        have h1 : Measurable (fun x : grushinOpenPosReal ↦
            ((TauCeti.riemannianVolume 𝓘(ℝ) CylCircle).restrict (chartAt ℝ α₀.2).source)
              (Prod.mk x ⁻¹' s)) := measurable_measure_prodMk_left hs
        let onePos : grushinOpenPosReal := ⟨1, mem_grushinOpenPosReal_iff.mpr one_pos⟩
        have hsub_meas : Measurable (fun x : ℝ ↦
            if h : 0 < x then (⟨x, mem_grushinOpenPosReal_iff.mpr h⟩ : grushinOpenPosReal)
            else onePos) := by
          rw [← hval_emb.measurable_comp_iff]
          have hcomp : ((Subtype.val : grushinOpenPosReal → ℝ) ∘ fun x : ℝ ↦
              if h : 0 < x then (⟨x, mem_grushinOpenPosReal_iff.mpr h⟩ : grushinOpenPosReal)
              else onePos) = fun x : ℝ ↦ if 0 < x then x else 1 := by
            funext x; dsimp only [Function.comp_apply]; split_ifs <;> rfl
          rw [hcomp]
          exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
            measurable_id measurable_const
        have hg_eq : g = (Set.Ioi (0 : ℝ)).indicator
            (fun x ↦ ((TauCeti.riemannianVolume 𝓘(ℝ) CylCircle).restrict (chartAt ℝ α₀.2).source)
              (Prod.mk (if h : 0 < x then
                  (⟨x, mem_grushinOpenPosReal_iff.mpr h⟩ : grushinOpenPosReal)
                else onePos) ⁻¹' s)) := by
          funext x
          by_cases hx : 0 < x <;> simp [g, hx]
        rw [hg_eq]
        exact (h1.comp hsub_meas).indicator measurableSet_Ioi
      have hcomp_g : (fun x : grushinOpenPosReal ↦
          ((TauCeti.riemannianVolume 𝓘(ℝ) CylCircle).restrict (chartAt ℝ α₀.2).source)
            (Prod.mk x ⁻¹' s)) = fun x : grushinOpenPosReal ↦ g (x : ℝ) := by
        funext x
        simp only [g, mem_grushinOpenPosReal_iff.mp x.2, ↓reduceDIte]
      rw [hcomp_g, ← lintegral_map hg_meas hval_emb.measurable, hmap_sub,
        lintegral_withDensity_eq_lintegral_mul _
          (by
            simp_rw [grushinVolumeDensity_def]
            exact ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (-α)))
          hg_meas,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : 0 < x <;> simp [g, hx]
    rw [hlhs]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceDIte, Measure.restrict_apply (hs.preimage measurable_prodMk_left)]
      let x₀ : grushinOpenPosReal := ⟨x, mem_grushinOpenPosReal_iff.mpr hx⟩
      have hslice (y : ℝ) :
          (e12 '' (s ∩ e12.source)).indicator
            (fun w ↦ ENNReal.ofReal (grushinVolumeDensity α w.1)) (x, y) =
          ENNReal.ofReal (grushinVolumeDensity α x) *
            (e2 '' ((Prod.mk x₀ ⁻¹' s) ∩ e2.source)).indicator (1 : ℝ → ℝ≥0∞) y := by
        have hiff : (x, y) ∈ e12 '' (s ∩ e12.source) ↔
            y ∈ e2 '' ((Prod.mk x₀ ⁻¹' s) ∩ e2.source) := by
          rw [show e12.source = (Set.univ : Set grushinOpenPosReal) ×ˢ e2.source by
            simp only [e12, e2, extChartAt_source]; exact hsrc]
          constructor
          · rintro ⟨⟨x', θ'⟩, ⟨hs', -, hθsrc⟩, hxy⟩
            have hx' : x' = x₀ := Subtype.ext (congrArg Prod.fst hxy)
            subst hx'
            exact ⟨θ', ⟨hs', hθsrc⟩, congrArg Prod.snd hxy⟩
          · rintro ⟨θ', ⟨hs', hθsrc⟩, hy'⟩
            exact ⟨(x₀, θ'), ⟨hs', trivial, hθsrc⟩, Prod.ext rfl hy'⟩
        by_cases hy : y ∈ e2 '' ((Prod.mk x₀ ⁻¹' s) ∩ e2.source)
        · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy, Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem (mt hiff.mp hy), Set.indicator_of_notMem hy, mul_zero]
      simp_rw [hslice]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have hA_meas : MeasurableSet (Prod.mk x₀ ⁻¹' s) := hs.preimage measurable_prodMk_left
      have hA_img : MeasurableSet (e2 '' ((Prod.mk x₀ ⁻¹' s) ∩ e2.source)) := by
        rw [← Set.image_domRestrict]
        exact (TauCeti.measurableEmbedding_extChartAt_restrict (I := 𝓘(ℝ))
          α₀.2).measurableSet_image.mpr (hA_meas.preimage measurable_subtype_coe)
      rw [lintegral_indicator_one hA_img, volume_cylCircle_extChartAt_image α₀.2 hA_meas]
    · simp only [hx, ↓reduceDIte]
      have hzero (y : ℝ) :
          (e12 '' (s ∩ e12.source)).indicator
            (fun w ↦ ENNReal.ofReal (grushinVolumeDensity α w.1)) (x, y) = 0 := by
        apply Set.indicator_of_notMem
        rintro ⟨⟨x', θ'⟩, -, hxy⟩
        have hx' : (x' : ℝ) = x := congrArg Prod.fst hxy
        exact hx (hx' ▸ mem_grushinOpenPosReal_iff.mp x'.2)
      simp_rw [hzero]
      simp
  let toProd : grushinOpenPosReal × CylCircle → ℝ × AddCircle (2 * Real.pi) :=
    Prod.map Subtype.val TauCeti.WithMetric.ofWithMetric
  have hcomp : grushinCylinderToProd α = toProd ∘ TauCeti.WithMetric.ofWithMetric := by
    ext q <;> rfl
  rw [hcomp, ← Measure.map_map (hval_emb.measurable.prodMap
      TauCeti.WithMetric.continuous_ofWithMetric.measurable)
      TauCeti.WithMetric.continuous_ofWithMetric.measurable,
    (TauCeti.WithMetric.measurePreserving_ofWithMetric (cylGrushinMetric α)).map_eq,
    hvol_prod, ← Measure.map_prod_map μsub (TauCeti.riemannianVolume 𝓘(ℝ) CylCircle)
      hval_emb.measurable TauCeti.WithMetric.continuous_ofWithMetric.measurable,
    hmap_sub, map_ofWithMetric_riemannianVolume_flatAddCircle (2 * Real.pi), cylMeasure_def]

/-! ### 3. Universal Covering Isometry $M_\alpha \to \widetilde{M}_\alpha$ and Laplace–Beltrami -/

/-- The universal covering map $M_\alpha \to \widetilde{M}_\alpha$ sending $(x, t)$ to
$(x, [t] \in S^1)$. -/
def grushinPlaneToCylinder (α : ℝ) (p : GrushinPlane α) : GrushinCylinder α :=
  TauCeti.WithMetric.toWithMetric (cylGrushinMetric α)
    (p.ofWithMetric.1,
      TauCeti.WithMetric.toWithMetric (flatAddCircleMetric (2 * Real.pi))
        (p.ofWithMetric.2 : AddCircle (2 * Real.pi)))

theorem grushinCylinderToProd_grushinPlaneToCylinder (α : ℝ) (p : GrushinPlane α) :
    grushinCylinderToProd α (grushinPlaneToCylinder α p) =
      ((p.ofWithMetric.1 : ℝ), (p.ofWithMetric.2 : AddCircle (2 * Real.pi))) := by
  rfl

private lemma mfderiv_grushinPlaneToCylinder (α : ℝ) (p : GrushinPlane α) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) (grushinPlaneToCylinder α) p =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  let f₁ : grushinOpenPosReal × ℝ → grushinOpenPosReal × CylCircle :=
    fun z ↦ (z.1, TauCeti.WithMetric.toWithMetric (flatAddCircleMetric (2 * Real.pi))
      (z.2 : AddCircle (2 * Real.pi)))
  have hcoe_md : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞
      (fun t : ℝ ↦ TauCeti.WithMetric.toWithMetric (flatAddCircleMetric (2 * Real.pi))
        (t : AddCircle (2 * Real.pi))) :=
    (isLocalRiemannianIsometry_coe_flatAddCircle (2 * Real.pi)).contMDiff
  have hf₁_md : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) f₁ p.ofWithMetric :=
    mdifferentiableAt_fst.prodMk
      ((hcoe_md.mdifferentiable (by simp) _).comp _ mdifferentiableAt_snd)
  have hdecomp : grushinPlaneToCylinder α =
      TauCeti.WithMetric.toWithMetric (cylGrushinMetric α) ∘ f₁ ∘
        TauCeti.WithMetric.ofWithMetric := rfl
  have hto_md : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (TauCeti.WithMetric.toWithMetric (cylGrushinMetric α)) :=
    TauCeti.WithMetric.contMDiff_toWithMetric
  have hof_md : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (TauCeti.WithMetric.ofWithMetric (g := grushinPlaneMetric α)) :=
    TauCeti.WithMetric.contMDiff_ofWithMetric
  have hmd_to := hto_md.mdifferentiable (by simp) (f₁ p.ofWithMetric)
  have hmd_of := hof_md.mdifferentiable (by simp) p
  rw [hdecomp, mfderiv_comp p hmd_to (hf₁_md.comp p hmd_of), mfderiv_comp p hf₁_md hmd_of,
    TauCeti.WithMetric.mfderiv_toWithMetric, TauCeti.WithMetric.mfderiv_ofWithMetric]
  have hf₁_eq : mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) f₁ p.ofWithMetric =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have hcoe_deriv : mfderiv 𝓘(ℝ) 𝓘(ℝ)
        (fun t : ℝ ↦ TauCeti.WithMetric.toWithMetric (flatAddCircleMetric (2 * Real.pi))
          (t : AddCircle (2 * Real.pi))) p.ofWithMetric.2 = ContinuousLinearMap.id ℝ ℝ := by
      have hto_c : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞
          (TauCeti.WithMetric.toWithMetric (flatAddCircleMetric (2 * Real.pi))) :=
        TauCeti.WithMetric.contMDiff_toWithMetric
      have hc := mfderiv_comp p.ofWithMetric.2 (hto_c.mdifferentiable (by simp) _)
        (AddCircle.hasMFDerivAt_coe (2 * Real.pi) p.ofWithMetric.2).mdifferentiableAt
      change mfderiv 𝓘(ℝ) 𝓘(ℝ)
          (TauCeti.WithMetric.toWithMetric (flatAddCircleMetric (2 * Real.pi)) ∘
            ((↑) : ℝ → AddCircle (2 * Real.pi))) p.ofWithMetric.2 = _
      rw [hc, TauCeti.WithMetric.mfderiv_toWithMetric, AddCircle.mfderiv_coe]
      rfl
    have hpm := mfderiv_prodMap (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (J := 𝓘(ℝ)) (J' := 𝓘(ℝ))
      (f := (id : grushinOpenPosReal → grushinOpenPosReal))
      (g := fun t : ℝ ↦ TauCeti.WithMetric.toWithMetric (flatAddCircleMetric (2 * Real.pi))
        (t : AddCircle (2 * Real.pi)))
      (p := p.ofWithMetric)
      (mdifferentiableAt_id (x := p.ofWithMetric.1))
      (hcoe_md.mdifferentiable (by simp) p.ofWithMetric.2)
    change mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ))
        (Prod.map id
          (fun t : ℝ ↦ TauCeti.WithMetric.toWithMetric (flatAddCircleMetric (2 * Real.pi))
            (t : AddCircle (2 * Real.pi)))) p.ofWithMetric = _
    rw [hpm, mfderiv_id, hcoe_deriv]
    ext ⟨v₁, v₂⟩ <;> rfl
  rw [hf₁_eq]
  ext ⟨v₁, v₂⟩; rfl

/-- The covering map `grushinPlaneToCylinder α : GrushinPlane α → GrushinCylinder α` is a
$C^\infty$ local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_grushinPlaneToCylinder (α : ℝ) :
    TauCeti.IsLocalRiemannianIsometry (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ))
      (grushinPlaneToCylinder α) where
  contMDiff := by
    have hcoe_md : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞
        (fun t : ℝ ↦ TauCeti.WithMetric.toWithMetric (flatAddCircleMetric (2 * Real.pi))
          (t : AddCircle (2 * Real.pi))) :=
      (isLocalRiemannianIsometry_coe_flatAddCircle (2 * Real.pi)).contMDiff
    exact TauCeti.WithMetric.contMDiff_toWithMetric.comp
      ((contMDiff_fst.prodMk (hcoe_md.comp contMDiff_snd)).comp
        TauCeti.WithMetric.contMDiff_ofWithMetric)
  isInvertible_mfderiv p := by
    rw [mfderiv_grushinPlaneToCylinder α p]
    exact ⟨ContinuousLinearEquiv.refl ℝ (ℝ × ℝ), rfl⟩
  inner_mfderiv p v w := by
    rw [mfderiv_grushinPlaneToCylinder α p, TauCeti.WithMetric.inner_def,
      TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    let v₁ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) (grushinPlaneToCylinder α p).ofWithMetric := v
    let w₁ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) (grushinPlaneToCylinder α p).ofWithMetric := w
    let v₂ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p.ofWithMetric := v
    let w₂ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p.ofWithMetric := w
    change (cylGrushinMetric α).inner (grushinPlaneToCylinder α p).ofWithMetric v₁ w₁ =
      (grushinPlaneMetric α).inner p.ofWithMetric v₂ w₂
    rw [cylGrushinMetric_inner, grushinPlaneMetric_inner]
    rfl

/-- Exact Laplace–Beltrami operator on `GrushinCylinder α` (`Quantum_confinement.tex:374`):
$\Delta_\alpha u(x, \theta) = \partial_x^2 u + x^{2\alpha}\,\partial_\theta^2 u -
\frac{\alpha}{x}\,\partial_x u$. -/
theorem laplaceBeltrami_grushinCylinder (α : ℝ) {u : ℝ × AddCircle (2 * Real.pi) → ℝ}
    (q : GrushinCylinder α) {t₀ : ℝ}
    (ht₀ : (t₀ : AddCircle (2 * Real.pi)) = (grushinCylinderToProd α q).2)
    (hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ u (p.1, (p.2 : AddCircle (2 * Real.pi))))
      ((grushinCylinderToProd α q).1, t₀)) :
    laplaceBeltrami (𝓘(ℝ).prod 𝓘(ℝ)) (fun r ↦ u (grushinCylinderToProd α r)) q =
      grushinLaplaceBeltramiExpr α (fun x t ↦ u (x, (t : AddCircle (2 * Real.pi))))
        (grushinCylinderToProd α q).1 t₀ := by
  let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) 1 (ℝ × ℝ)
      (fun r : GrushinPlane α ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) r) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) 1 (ℝ × ℝ)
      (fun r : GrushinCylinder α ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) r) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hq2 : (t₀ : AddCircle (2 * Real.pi)) = q.ofWithMetric.2.ofWithMetric := by
    simpa only [grushinCylinderToProd_apply] using ht₀
  let p : GrushinPlane α :=
    TauCeti.WithMetric.toWithMetric (grushinPlaneMetric α) (q.ofWithMetric.1, t₀)
  have hp : grushinPlaneToCylinder α p = q := by
    apply TauCeti.WithMetric.ofWithMetric_injective
    exact Prod.ext rfl (TauCeti.WithMetric.ofWithMetric_injective hq2)
  have hfun_eq : (fun r ↦ u (grushinCylinderToProd α r)) ∘ grushinPlaneToCylinder α =
      fun r ↦ u ((grushinPlaneToHalfPlane α r).1,
        ((grushinPlaneToHalfPlane α r).2 : AddCircle (2 * Real.pi))) := by
    funext r
    simp only [Function.comp_apply, grushinCylinderToProd_grushinPlaneToCylinder,
      grushinPlaneToHalfPlane_apply]
  have hmd : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 2 (fun r ↦ u (grushinCylinderToProd α r)) q := by
    have hsymm : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) 2
        (fun r : GrushinCylinder α ↦
          TauCeti.WithMetric.toWithMetric (grushinPlaneMetric α)
            (r.ofWithMetric.1, extChartAt 𝓘(ℝ) (t₀ : AddCircle (2 * Real.pi))
              r.ofWithMetric.2.ofWithMetric)) q := by
      have hext : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2
          (extChartAt 𝓘(ℝ) (t₀ : AddCircle (2 * Real.pi))) q.ofWithMetric.2.ofWithMetric :=
        Eq.mp (congrArg (ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2
            (extChartAt 𝓘(ℝ) (t₀ : AddCircle (2 * Real.pi)))) hq2)
          (contMDiffAt_extChartAt (I := 𝓘(ℝ)))
      have h2 : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 2
          (fun r : GrushinCylinder α ↦
            extChartAt 𝓘(ℝ) (t₀ : AddCircle (2 * Real.pi)) r.ofWithMetric.2.ofWithMetric) q :=
        hext.comp q ((TauCeti.WithMetric.contMDiff_ofWithMetric.comp
            (contMDiff_snd.comp TauCeti.WithMetric.contMDiff_ofWithMetric)) q)
      exact (TauCeti.WithMetric.contMDiff_toWithMetric _).comp q
        (((contMDiff_fst.comp TauCeti.WithMetric.contMDiff_ofWithMetric) q).prodMk h2)
    have hright : ((fun r ↦ u (grushinCylinderToProd α r)) ∘ grushinPlaneToCylinder α) ∘
        (fun r : GrushinCylinder α ↦
          TauCeti.WithMetric.toWithMetric (grushinPlaneMetric α)
            (r.ofWithMetric.1, extChartAt 𝓘(ℝ) (t₀ : AddCircle (2 * Real.pi))
              r.ofWithMetric.2.ofWithMetric)) =ᶠ[𝓝 q]
        (fun r ↦ u (grushinCylinderToProd α r)) := by
      have hcont2 : ContinuousAt (fun r : GrushinCylinder α ↦ r.ofWithMetric.2.ofWithMetric) q :=
        (TauCeti.WithMetric.continuous_ofWithMetric.comp
          (continuous_snd.comp TauCeti.WithMetric.continuous_ofWithMetric)).continuousAt
      have hmem : q.ofWithMetric.2.ofWithMetric ∈
          (extChartAt 𝓘(ℝ) (t₀ : AddCircle (2 * Real.pi))).source := by
        rw [← hq2]; exact mem_extChartAt_source _
      filter_upwards [hcont2.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds hmem)]
        with r hr
      rw [Function.comp_apply, Function.comp_apply, grushinCylinderToProd_grushinPlaneToCylinder,
        TauCeti.WithMetric.ofWithMetric_toWithMetric, grushinCylinderToProd_apply]
      dsimp only
      rw [AddCircle.coe_extChartAt_apply (t₀ : AddCircle (2 * Real.pi)) hr]
    have hshift : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 2
        ((fun r ↦ u (grushinCylinderToProd α r)) ∘ grushinPlaneToCylinder α)
        (TauCeti.WithMetric.toWithMetric (grushinPlaneMetric α)
          (q.ofWithMetric.1, extChartAt 𝓘(ℝ) (t₀ : AddCircle (2 * Real.pi))
            q.ofWithMetric.2.ofWithMetric)) := by
      let t₁ := extChartAt 𝓘(ℝ) (t₀ : AddCircle (2 * Real.pi)) q.ofWithMetric.2.ofWithMetric
      have ht₁ : (t₁ : AddCircle (2 * Real.pi)) = (t₀ : AddCircle (2 * Real.pi)) := by
        rw [AddCircle.coe_extChartAt_apply (t₀ : AddCircle (2 * Real.pi))
          (hq2 ▸ mem_extChartAt_source _), ← hq2]
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp ht₁.symm)
      have hper : (fun z : ℝ × ℝ ↦ u (z.1, (z.2 : AddCircle (2 * Real.pi)))) ∘
          (fun z : ℝ × ℝ ↦ (z.1, z.2 - m • (2 * Real.pi))) =
          (fun z : ℝ × ℝ ↦ u (z.1, (z.2 : AddCircle (2 * Real.pi)))) := by
        funext ⟨x, t⟩
        dsimp only [Function.comp_apply]
        rw [QuotientAddGroup.mk_sub,
          (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mpr ⟨m, rfl⟩, sub_zero]
      have hu₁ : ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ u (z.1, (z.2 : AddCircle (2 * Real.pi))))
          ((grushinCylinderToProd α q).1, t₁) := by
        rw [← hper]
        refine ContDiffAt.comp ((grushinCylinderToProd α q).1, t₁) ?_
          (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const))
        have hsub : t₁ - m • (2 * Real.pi) = t₀ := by linarith
        dsimp only
        rw [hsub]
        exact hu
      have hto_eq : grushinPlaneToHalfPlane α =
          (fun z : grushinOpenPosReal × ℝ ↦ ((z.1 : ℝ), z.2)) ∘
            TauCeti.WithMetric.ofWithMetric := funext (grushinPlaneToHalfPlane_apply α)
      have hto : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) 2 (grushinPlaneToHalfPlane α) := by
        rw [hto_eq]
        exact ((contMDiff_subtype_val.comp contMDiff_fst).prodMk_space contMDiff_snd).comp
          TauCeti.WithMetric.contMDiff_ofWithMetric
      have hpt : grushinPlaneToHalfPlane α (TauCeti.WithMetric.toWithMetric (grushinPlaneMetric α)
          (q.ofWithMetric.1, t₁)) = ((grushinCylinderToProd α q).1, t₁) := by
        rw [grushinPlaneToHalfPlane_apply, grushinCylinderToProd_apply]
      rw [hfun_eq]
      exact (hpt.symm ▸ hu₁).contMDiffAt.comp _ (hto _)
    exact (hshift.comp q hsymm).congr_of_eventuallyEq hright.symm
  have hp_eq : grushinPlaneToHalfPlane α p = ((grushinCylinderToProd α q).1, t₀) := by
    rw [grushinPlaneToHalfPlane_apply, grushinCylinderToProd_apply]
  conv_lhs => rw [← hp]
  rw [← (isLocalRiemannianIsometry_grushinPlaneToCylinder α).laplaceBeltrami_comp (hp ▸ hmd),
    hfun_eq]
  have hres := laplaceBeltrami_grushinPlane α
    (u := fun z : ℝ × ℝ ↦ u (z.1, (z.2 : AddCircle (2 * Real.pi)))) p (hp_eq.symm ▸ hu)
  simpa only [hp_eq] using hres

/-! ### 4. Smooth Compactly Supported Test Functions on $\mathbb{R}^+ \times S^1$ -/

/-- Smoothness on $\mathbb{R} \times S^1$ is equivalent to smoothness of the $2\pi$-periodic lift
to $\mathbb{R} \times \mathbb{R}$. -/
theorem contMDiff_cyl_iff_contDiff_lift {n : ℕ∞ω} {f : ℝ × AddCircle (2 * Real.pi) → ℂ} :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) n f ↔
      ContDiff ℝ n (fun p : ℝ × ℝ ↦ f (p.1, (p.2 : AddCircle (2 * Real.pi)))) := by
  constructor
  · intro hf
    rw [← contMDiff_iff_contDiff]
    have hcoe : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) n
        (fun p : ℝ × ℝ ↦ (p.1, (p.2 : AddCircle (2 * Real.pi)))) :=
      contDiff_fst.contMDiff.prodMk
        ((AddCircle.contMDiff_coe (2 * Real.pi) n).comp contDiff_snd.contMDiff)
    exact hf.comp hcoe
  · intro hf ⟨x₀, θ₀⟩
    have hsrc : (x₀, θ₀) ∈ (extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) (x₀, θ₀)).source :=
      mem_extChartAt_source (x₀, θ₀)
    have htgt : extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) (x₀, θ₀) (x₀, θ₀) ∈
        (extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) (x₀, θ₀)).target :=
      (extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) (x₀, θ₀)).map_source hsrc
    have hev : f ∘ (extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) (x₀, θ₀)).symm =ᶠ[
        𝓝 (extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) (x₀, θ₀) (x₀, θ₀))]
        (fun p : ℝ × ℝ ↦ f (p.1, (p.2 : AddCircle (2 * Real.pi)))) := by
      filter_upwards [(isOpen_extChartAt_target (x₀, θ₀)).mem_nhds htgt] with p hp
      have hp2 : p.2 ∈ (extChartAt 𝓘(ℝ) θ₀).target := hp.2
      simp only [Function.comp_apply]
      change f (p.1, (extChartAt 𝓘(ℝ) θ₀).symm p.2) = f (p.1, (p.2 : AddCircle (2 * Real.pi)))
      rw [AddCircle.extChartAt_symm_apply θ₀ hp2]
    have hmd_ext : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) n
        (extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) (x₀, θ₀)) (x₀, θ₀) :=
      contMDiffAt_extChartAt (I := 𝓘(ℝ).prod 𝓘(ℝ))
    have hlift_md : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) n
        (f ∘ (extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) (x₀, θ₀)).symm)
        (extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) (x₀, θ₀) (x₀, θ₀)) :=
      (hf.contDiffAt.contMDiffAt).congr_of_eventuallyEq hev
    have hcomp := hlift_md.comp (x₀, θ₀) hmd_ext
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source (x₀, θ₀)).mem_nhds hsrc] with z hz
    simp only [Function.comp_apply, (extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) (x₀, θ₀)).left_inv hz]

/-- Smooth compactly supported complex test functions $C_c^\infty(\mathbb{R}^+ \times S^1;
\mathbb{C})$ extended by zero to $\mathbb{R} \times S^1$ (`Quantum_confinement.tex:376`). -/
structure CylTestFun where
  /-- Underlying complex-valued function on $\mathbb{R} \times S^1$. -/
  toFun : ℝ × AddCircle (2 * Real.pi) → ℂ
  contMDiff' : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ toFun
  hasCompactSupport' : HasCompactSupport toFun
  tsupport_subset' : tsupport toFun ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ

/-- Function-like coercion for `CylTestFun`. -/
scoped instance instFunLikeCylTestFun :
    FunLike CylTestFun (ℝ × AddCircle (2 * Real.pi)) ℂ where
  coe ψ := ψ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[ext]
theorem CylTestFun.ext {φ ψ : CylTestFun} (h : ∀ p, φ p = ψ p) : φ = ψ :=
  DFunLike.ext φ ψ h

theorem CylTestFun.contMDiff (ψ : CylTestFun) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ (ψ : ℝ × AddCircle (2 * Real.pi) → ℂ) :=
  ψ.contMDiff'

theorem CylTestFun.contDiff_lift (ψ : CylTestFun) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ψ (p.1, (p.2 : AddCircle (2 * Real.pi)))) :=
  contMDiff_cyl_iff_contDiff_lift.mp ψ.contMDiff'

theorem CylTestFun.continuous (ψ : CylTestFun) :
    Continuous (ψ : ℝ × AddCircle (2 * Real.pi) → ℂ) :=
  ψ.contMDiff'.continuous

theorem CylTestFun.hasCompactSupport (ψ : CylTestFun) :
    HasCompactSupport (ψ : ℝ × AddCircle (2 * Real.pi) → ℂ) :=
  ψ.hasCompactSupport'

theorem CylTestFun.tsupport_subset (ψ : CylTestFun) :
    tsupport (ψ : ℝ × AddCircle (2 * Real.pi) → ℂ) ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
  ψ.tsupport_subset'

theorem CylTestFun.eq_zero_of_le_zero (ψ : CylTestFun) {x : ℝ} (hx : x ≤ 0)
    (θ : AddCircle (2 * Real.pi)) : ψ (x, θ) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  exact not_lt_of_ge hx (ψ.tsupport_subset hmem).1

/-- Pointwise additive commutative group structure on `CylTestFun`. -/
scoped instance instAddCommGroupCylTestFun : AddCommGroup CylTestFun where
  zero := ⟨0, contMDiff_const, HasCompactSupport.zero, by simp⟩
  add φ ψ := ⟨fun p ↦ φ p + ψ p,
    contMDiff_cyl_iff_contDiff_lift.mpr (φ.contDiff_lift.add ψ.contDiff_lift),
    φ.hasCompactSupport.add ψ.hasCompactSupport,
    (tsupport_add (f := φ) (g := ψ)).trans (Set.union_subset φ.tsupport_subset ψ.tsupport_subset)⟩
  neg φ := ⟨fun p ↦ -φ p,
    contMDiff_cyl_iff_contDiff_lift.mpr φ.contDiff_lift.neg,
    φ.hasCompactSupport.neg, by
      change tsupport (-(φ : ℝ × AddCircle (2 * Real.pi) → ℂ)) ⊆ _
      rw [tsupport_neg]
      exact φ.tsupport_subset⟩
  sub φ ψ := ⟨fun p ↦ φ p - ψ p,
    contMDiff_cyl_iff_contDiff_lift.mpr (φ.contDiff_lift.sub ψ.contDiff_lift),
    φ.hasCompactSupport.sub ψ.hasCompactSupport,
    (tsupport_sub (f := φ) (g := ψ)).trans (Set.union_subset φ.tsupport_subset ψ.tsupport_subset)⟩
  nsmul n φ := ⟨fun p ↦ n • φ p,
    contMDiff_cyl_iff_contDiff_lift.mpr (by
      simpa only [nsmul_eq_mul] using contDiff_const.mul φ.contDiff_lift),
    by
      have h : (fun p ↦ (n : ℂ) * φ p) = fun p ↦ n • φ p := funext fun p ↦ (nsmul_eq_mul n _).symm
      rw [← h]; exact φ.hasCompactSupport.mul_left,
    by
      have h : (fun p ↦ (n : ℂ) * φ p) = fun p ↦ n • φ p := funext fun p ↦ (nsmul_eq_mul n _).symm
      rw [← h]
      exact (tsupport_mul_subset_right
        (f := fun _ : ℝ × AddCircle (2 * Real.pi) ↦ (n : ℂ))).trans φ.tsupport_subset⟩
  zsmul z φ := ⟨fun p ↦ z • φ p,
    contMDiff_cyl_iff_contDiff_lift.mpr (by
      simpa only [zsmul_eq_mul] using contDiff_const.mul φ.contDiff_lift),
    by
      have h : (fun p ↦ (z : ℂ) * φ p) = fun p ↦ z • φ p := by funext p; rw [zsmul_eq_mul]
      rw [← h]; exact φ.hasCompactSupport.mul_left,
    by
      have h : (fun p ↦ (z : ℂ) * φ p) = fun p ↦ z • φ p := by funext p; rw [zsmul_eq_mul]
      rw [← h]
      exact (tsupport_mul_subset_right
        (f := fun _ : ℝ × AddCircle (2 * Real.pi) ↦ (z : ℂ))).trans φ.tsupport_subset⟩
  nsmul_zero a := CylTestFun.ext fun p ↦ by change 0 • a p = 0; simp
  nsmul_succ n a := CylTestFun.ext fun p ↦ by
    change (n + 1) • a p = n • a p + a p; simp [add_smul]
  zsmul_zero' a := CylTestFun.ext fun p ↦ by change (0 : ℤ) • a p = 0; simp
  zsmul_succ' n a := CylTestFun.ext fun p ↦ by
    change (↑(n + 1) : ℤ) • a p = (↑n : ℤ) • a p + a p; simp [add_smul]
  zsmul_neg' n a := CylTestFun.ext fun p ↦ by
    change (Int.negSucc n) • a p = -((↑n.succ : ℤ) • a p); simp [zsmul_eq_mul]; ring
  add_assoc a b c := CylTestFun.ext fun p ↦ by change a p + b p + c p = a p + (b p + c p); ring
  zero_add a := CylTestFun.ext fun p ↦ by change 0 + a p = a p; simp
  add_zero a := CylTestFun.ext fun p ↦ by change a p + 0 = a p; simp
  add_comm a b := CylTestFun.ext fun p ↦ by change a p + b p = b p + a p; ring
  neg_add_cancel a := CylTestFun.ext fun p ↦ by change -a p + a p = 0; simp
  sub_eq_add_neg a b := CylTestFun.ext fun p ↦ by change a p - b p = a p + -b p; ring

/-- Complex vector space structure on `CylTestFun`. -/
scoped instance instModuleComplexCylTestFun : Module ℂ CylTestFun where
  smul c φ := ⟨fun p ↦ c * φ p,
    contMDiff_cyl_iff_contDiff_lift.mpr (contDiff_const.mul φ.contDiff_lift),
    φ.hasCompactSupport.mul_left,
    (tsupport_mul_subset_right (f := fun _ : ℝ × AddCircle (2 * Real.pi) ↦ c)).trans
      φ.tsupport_subset⟩
  one_smul a := CylTestFun.ext fun p ↦ by change 1 * a p = a p; exact one_mul (a p)
  mul_smul c d a := CylTestFun.ext fun p ↦ by
    change c * d * a p = c * (d * a p); exact mul_assoc c d (a p)
  smul_zero c := CylTestFun.ext fun _ ↦ by change c * 0 = 0; exact mul_zero c
  smul_add c a b := CylTestFun.ext fun p ↦ by
    change c * (a p + b p) = c * a p + c * b p; exact mul_add c (a p) (b p)
  add_smul c d a := CylTestFun.ext fun p ↦ by
    change (c + d) * a p = c * a p + d * a p; exact add_mul c d (a p)
  zero_smul a := CylTestFun.ext fun p ↦ by change 0 * a p = 0; exact zero_mul (a p)

@[simp]
theorem CylTestFun.zero_apply (p : ℝ × AddCircle (2 * Real.pi)) : (0 : CylTestFun) p = 0 := by
  rfl

@[simp]
theorem CylTestFun.add_apply (φ ψ : CylTestFun) (p : ℝ × AddCircle (2 * Real.pi)) :
    (φ + ψ) p = φ p + ψ p := by
  rfl

@[simp]
theorem CylTestFun.sub_apply (φ ψ : CylTestFun) (p : ℝ × AddCircle (2 * Real.pi)) :
    (φ - ψ) p = φ p - ψ p := by
  rfl

@[simp]
theorem CylTestFun.neg_apply (φ : CylTestFun) (p : ℝ × AddCircle (2 * Real.pi)) :
    (-φ) p = -(φ p) := by
  rfl

@[simp]
theorem CylTestFun.smul_apply (c : ℂ) (φ : CylTestFun) (p : ℝ × AddCircle (2 * Real.pi)) :
    (c • φ) p = c * φ p := by
  rfl

private lemma deriv_lift_fst_contDiff {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F (s, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F (s, p.2)) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ F p (1, 0) := by
    funext ⟨x, t⟩
    have h1 : HasFDerivAt (fun s : ℝ ↦ (s, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    exact (((hF.differentiable (by simp)).differentiableAt).hasFDerivAt.comp x h1).hasDerivAt.deriv
  rw [heq]
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

private lemma deriv_lift_snd_contDiff {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun t ↦ F (p.1, t)) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ F (p.1, t)) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ F p (0, 1) := by
    funext ⟨x, t⟩
    have h1 : HasFDerivAt (fun s : ℝ ↦ (x, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
      (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
    exact (((hF.differentiable (by simp)).differentiableAt).hasFDerivAt.comp t h1).hasDerivAt.deriv
  rw [heq]
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

private lemma support_cylDerivX_subset (ψ : CylTestFun) :
    Function.support (fun p : ℝ × AddCircle (2 * Real.pi) ↦ deriv (fun s ↦ ψ (s, p.2)) p.1) ⊆
      tsupport (ψ : ℝ × AddCircle (2 * Real.pi) → ℂ) := by
  intro ⟨x, θ⟩ hx
  by_contra hnot
  have hnhds : (tsupport (ψ : ℝ × AddCircle (2 * Real.pi) → ℂ))ᶜ ∈ 𝓝 (x, θ) :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
  have hev : (fun s : ℝ ↦ ψ (s, θ)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hnhds] with s hs
    exact image_eq_zero_of_notMem_tsupport hs
  exact hx (by simp [hev.deriv_eq])

/-- Radial partial derivative $\partial_x$ on `CylTestFun`. -/
def cylDerivX : CylTestFun →ₗ[ℂ] CylTestFun where
  toFun ψ :=
    { toFun := fun p ↦ deriv (fun s ↦ ψ (s, p.2)) p.1
      contMDiff' := contMDiff_cyl_iff_contDiff_lift.mpr (deriv_lift_fst_contDiff ψ.contDiff_lift)
      hasCompactSupport' :=
        HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport
          (support_cylDerivX_subset ψ)
      tsupport_subset' :=
        (closure_minimal (support_cylDerivX_subset ψ) (isClosed_tsupport _)).trans
          ψ.tsupport_subset }
  map_add' φ ψ := CylTestFun.ext fun ⟨x, θ⟩ ↦ by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hφ : DifferentiableAt ℝ (fun s ↦ φ (s, (t : AddCircle (2 * Real.pi)))) x :=
      ((φ.contDiff_lift.differentiable (by simp)).differentiableAt).comp x
        (differentiableAt_id.prodMk (differentiableAt_const t))
    have hψ : DifferentiableAt ℝ (fun s ↦ ψ (s, (t : AddCircle (2 * Real.pi)))) x :=
      ((ψ.contDiff_lift.differentiable (by simp)).differentiableAt).comp x
        (differentiableAt_id.prodMk (differentiableAt_const t))
    change deriv (fun s ↦ (φ + ψ) (s, (t : AddCircle (2 * Real.pi)))) x =
      deriv (fun s ↦ φ (s, (t : AddCircle (2 * Real.pi)))) x +
      deriv (fun s ↦ ψ (s, (t : AddCircle (2 * Real.pi)))) x
    simp only [CylTestFun.add_apply]
    exact deriv_add hφ hψ
  map_smul' c ψ := CylTestFun.ext fun ⟨x, θ⟩ ↦ by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hψ : DifferentiableAt ℝ (fun s ↦ ψ (s, (t : AddCircle (2 * Real.pi)))) x :=
      ((ψ.contDiff_lift.differentiable (by simp)).differentiableAt).comp x
        (differentiableAt_id.prodMk (differentiableAt_const t))
    change deriv (fun s ↦ (c • ψ) (s, (t : AddCircle (2 * Real.pi)))) x =
      c * deriv (fun s ↦ ψ (s, (t : AddCircle (2 * Real.pi)))) x
    simp only [CylTestFun.smul_apply]
    exact deriv_const_mul c hψ

@[simp]
theorem cylDerivX_apply (ψ : CylTestFun) (p : ℝ × AddCircle (2 * Real.pi)) :
    cylDerivX ψ p = deriv (fun s ↦ ψ (s, p.2)) p.1 := by
  rfl

private lemma deriv_addCircle_indep (f : AddCircle (2 * Real.pi) → ℂ) {t₁ t₂ : ℝ}
    (h : (t₁ : AddCircle (2 * Real.pi)) = (t₂ : AddCircle (2 * Real.pi))) :
    deriv (fun s : ℝ ↦ f (s : AddCircle (2 * Real.pi))) t₁ =
      deriv (fun s : ℝ ↦ f (s : AddCircle (2 * Real.pi))) t₂ := by
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h.symm)
  have hshift : (fun s : ℝ ↦ f (s : AddCircle (2 * Real.pi))) =
      fun s : ℝ ↦ f ((s + m • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) := by
    funext s
    rw [QuotientAddGroup.mk_add, (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mpr ⟨m, rfl⟩, add_zero]
  have heq : t₂ + m • (2 * Real.pi) = t₁ := by linarith
  conv_rhs => rw [hshift]
  rw [deriv_comp_add_const (f := fun u : ℝ ↦ f (u : AddCircle (2 * Real.pi)))
    (m • (2 * Real.pi)) t₂, heq]

private lemma support_cylDerivTheta_subset (ψ : CylTestFun) :
    Function.support (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        deriv (fun s : ℝ ↦ ψ (p.1, (s : AddCircle (2 * Real.pi))))
          (QuotientAddGroup.mk_surjective p.2).choose) ⊆
      tsupport (ψ : ℝ × AddCircle (2 * Real.pi) → ℂ) := by
  intro ⟨x, θ⟩ hx
  by_contra hnot
  have hnhds : (tsupport (ψ : ℝ × AddCircle (2 * Real.pi) → ℂ))ᶜ ∈ 𝓝 (x, θ) :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
  let t₀ : ℝ := (QuotientAddGroup.mk_surjective θ).choose
  have ht₀ : (t₀ : AddCircle (2 * Real.pi)) = θ := (QuotientAddGroup.mk_surjective θ).choose_spec
  have hcont : ContinuousAt (fun s : ℝ ↦ (x, (s : AddCircle (2 * Real.pi)))) t₀ :=
    continuousAt_const.prodMk (QuotientAddGroup.continuous_mk.continuousAt)
  have hev : (fun s : ℝ ↦ ψ (x, (s : AddCircle (2 * Real.pi)))) =ᶠ[𝓝 t₀] 0 := by
    filter_upwards [hcont.preimage_mem_nhds (ht₀.symm ▸ hnhds)] with s hs
    exact image_eq_zero_of_notMem_tsupport hs
  exact hx (by
    change deriv (fun s : ℝ ↦ ψ (x, (s : AddCircle (2 * Real.pi)))) t₀ = 0
    simp [hev.deriv_eq])

/-- Angular partial derivative $\partial_\theta$ on `CylTestFun`. -/
def cylDerivTheta : CylTestFun →ₗ[ℂ] CylTestFun where
  toFun ψ :=
    { toFun := fun p ↦
        deriv (fun s : ℝ ↦ ψ (p.1, (s : AddCircle (2 * Real.pi))))
          (QuotientAddGroup.mk_surjective p.2).choose
      contMDiff' := by
        rw [contMDiff_cyl_iff_contDiff_lift]
        have hlift : (fun p : ℝ × ℝ ↦
            deriv (fun s : ℝ ↦ ψ (p.1, (s : AddCircle (2 * Real.pi))))
              (QuotientAddGroup.mk_surjective (p.2 : AddCircle (2 * Real.pi))).choose) =
            fun p : ℝ × ℝ ↦ deriv (fun s : ℝ ↦ ψ (p.1, (s : AddCircle (2 * Real.pi)))) p.2 := by
          funext ⟨x, t⟩
          exact deriv_addCircle_indep (fun θ ↦ ψ (x, θ))
            (QuotientAddGroup.mk_surjective (t : AddCircle (2 * Real.pi))).choose_spec
        rw [hlift]
        exact deriv_lift_snd_contDiff ψ.contDiff_lift
      hasCompactSupport' :=
        HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport
          (support_cylDerivTheta_subset ψ)
      tsupport_subset' :=
        (closure_minimal (support_cylDerivTheta_subset ψ) (isClosed_tsupport _)).trans
          ψ.tsupport_subset }
  map_add' φ ψ := CylTestFun.ext fun ⟨x, θ⟩ ↦ by
    let t₀ : ℝ := (QuotientAddGroup.mk_surjective θ).choose
    have hφ : DifferentiableAt ℝ (fun s : ℝ ↦ φ (x, (s : AddCircle (2 * Real.pi)))) t₀ :=
      ((φ.contDiff_lift.differentiable (by simp)).differentiableAt).comp t₀
        ((differentiableAt_const x).prodMk differentiableAt_id)
    have hψ : DifferentiableAt ℝ (fun s : ℝ ↦ ψ (x, (s : AddCircle (2 * Real.pi)))) t₀ :=
      ((ψ.contDiff_lift.differentiable (by simp)).differentiableAt).comp t₀
        ((differentiableAt_const x).prodMk differentiableAt_id)
    change deriv (fun s : ℝ ↦ (φ + ψ) (x, (s : AddCircle (2 * Real.pi)))) t₀ =
      deriv (fun s : ℝ ↦ φ (x, (s : AddCircle (2 * Real.pi)))) t₀ +
      deriv (fun s : ℝ ↦ ψ (x, (s : AddCircle (2 * Real.pi)))) t₀
    simp only [CylTestFun.add_apply]
    exact deriv_add hφ hψ
  map_smul' c ψ := CylTestFun.ext fun ⟨x, θ⟩ ↦ by
    let t₀ : ℝ := (QuotientAddGroup.mk_surjective θ).choose
    have hψ : DifferentiableAt ℝ (fun s : ℝ ↦ ψ (x, (s : AddCircle (2 * Real.pi)))) t₀ :=
      ((ψ.contDiff_lift.differentiable (by simp)).differentiableAt).comp t₀
        ((differentiableAt_const x).prodMk differentiableAt_id)
    change deriv (fun s : ℝ ↦ (c • ψ) (x, (s : AddCircle (2 * Real.pi)))) t₀ =
      c * deriv (fun s : ℝ ↦ ψ (x, (s : AddCircle (2 * Real.pi)))) t₀
    simp only [CylTestFun.smul_apply]
    exact deriv_const_mul c hψ

theorem cylDerivTheta_apply_coe (ψ : CylTestFun) (x t : ℝ) :
    cylDerivTheta ψ (x, (t : AddCircle (2 * Real.pi))) =
      deriv (fun s : ℝ ↦ ψ (x, (s : AddCircle (2 * Real.pi)))) t := by
  exact deriv_addCircle_indep (fun θ ↦ ψ (x, θ))
    (QuotientAddGroup.mk_surjective (t : AddCircle (2 * Real.pi))).choose_spec

/-- Multiplication of `CylTestFun` by a radial real-valued function smooth on `(0, ∞)`. -/
def cylMulSmoothRadial {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Set.Ioi (0 : ℝ))) :
    CylTestFun →ₗ[ℂ] CylTestFun where
  toFun ψ :=
    { toFun := fun p ↦ ((g p.1 : ℝ) : ℂ) * ψ p
      contMDiff' := by
        rw [contMDiff_cyl_iff_contDiff_lift]
        rw [contDiff_iff_contDiffAt]
        intro ⟨x, t⟩
        by_cases hx : 0 < x
        · have hg_at : ContDiffAt ℝ ∞ g x := hg.contDiffAt (isOpen_Ioi.mem_nhds hx)
          exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hg_at).comp (x, t)
            contDiffAt_fst).mul ψ.contDiff_lift.contDiffAt
        · have hnot : (x, (t : AddCircle (2 * Real.pi))) ∉
              tsupport (ψ : ℝ × AddCircle (2 * Real.pi) → ℂ) :=
            fun hmem ↦ hx (ψ.tsupport_subset hmem).1
          have hnhds : (tsupport (ψ : ℝ × AddCircle (2 * Real.pi) → ℂ))ᶜ ∈
              𝓝 (x, (t : AddCircle (2 * Real.pi))) :=
            (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
          have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1, (p.2 : AddCircle (2 * Real.pi))))
              (x, t) :=
            continuousAt_fst.prodMk (QuotientAddGroup.continuous_mk.continuousAt.comp
              continuousAt_snd)
          refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
          filter_upwards [hcont.preimage_mem_nhds hnhds] with p hp
          simp [image_eq_zero_of_notMem_tsupport hp]
      hasCompactSupport' := ψ.hasCompactSupport.mul_left
      tsupport_subset' :=
        (tsupport_mul_subset_right
          (f := fun p : ℝ × AddCircle (2 * Real.pi) ↦ ((g p.1 : ℝ) : ℂ))).trans
          ψ.tsupport_subset }
  map_add' φ ψ := CylTestFun.ext fun p ↦ by
    change ((g p.1 : ℝ) : ℂ) * (φ + ψ) p =
      ((g p.1 : ℝ) : ℂ) * φ p + ((g p.1 : ℝ) : ℂ) * ψ p
    simp only [CylTestFun.add_apply]
    ring
  map_smul' c ψ := CylTestFun.ext fun p ↦ by
    change ((g p.1 : ℝ) : ℂ) * (c • ψ) p = c * (((g p.1 : ℝ) : ℂ) * ψ p)
    simp only [CylTestFun.smul_apply]
    ring

@[simp]
theorem cylMulSmoothRadial_apply {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Set.Ioi (0 : ℝ)))
    (ψ : CylTestFun) (p : ℝ × AddCircle (2 * Real.pi)) :
    cylMulSmoothRadial hg ψ p = ((g p.1 : ℝ) : ℂ) * ψ p := by
  rfl

private lemma contDiffOn_rpow_half_pos (β : ℝ) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ (β / 2)) (Set.Ioi (0 : ℝ)) := fun _ hx ↦
  (Real.contDiffAt_rpow_const_of_ne (n := (∞ : ℕ∞ω)) hx.ne').contDiffWithinAt

private lemma contDiffOn_rpow_two_pos (α : ℝ) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ (2 * α)) (Set.Ioi (0 : ℝ)) := fun _ hx ↦
  (Real.contDiffAt_rpow_const_of_ne (n := (∞ : ℕ∞ω)) hx.ne').contDiffWithinAt

private lemma contDiffOn_div_pos (α : ℝ) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ α / x) (Set.Ioi (0 : ℝ)) := fun _ hx ↦
  (contDiffAt_const.div contDiffAt_id hx.ne').contDiffWithinAt

/-- Multiplication by the gauge factor $x^{\beta/2}$ on `CylTestFun`. -/
def cylGaugeTestFun (β : ℝ) : CylTestFun →ₗ[ℂ] CylTestFun :=
  cylMulSmoothRadial (contDiffOn_rpow_half_pos β)

@[simp]
theorem cylGaugeTestFun_apply (β : ℝ) (ψ : CylTestFun) (p : ℝ × AddCircle (2 * Real.pi)) :
    cylGaugeTestFun β ψ p = ((p.1 ^ (β / 2) : ℝ) : ℂ) * ψ p := by
  rfl

theorem cylGaugeTestFun_neg_cancel (α : ℝ) (ψ : CylTestFun) :
    cylGaugeTestFun α (cylGaugeTestFun (-α) ψ) = ψ := by
  ext ⟨x, θ⟩
  simp only [cylGaugeTestFun_apply, ← mul_assoc]
  by_cases hx : 0 < x
  · rw [← Complex.ofReal_mul, ← Real.rpow_add hx, show α / 2 + -α / 2 = 0 by ring,
      Real.rpow_zero, Complex.ofReal_one, one_mul]
  · simp [ψ.eq_zero_of_le_zero (not_lt.mp hx) θ]

theorem cylGaugeTestFun_cancel_neg (α : ℝ) (ψ : CylTestFun) :
    cylGaugeTestFun (-α) (cylGaugeTestFun α ψ) = ψ := by
  have h := cylGaugeTestFun_neg_cancel (-α) ψ
  rwa [neg_neg] at h

/-- Action of the Laplace–Beltrami operator $\Delta_\alpha$ on `CylTestFun`
(`Quantum_confinement.tex:374`). -/
def cylLaplaceTestFun (α : ℝ) : CylTestFun →ₗ[ℂ] CylTestFun :=
  cylDerivX.comp cylDerivX +
    (cylMulSmoothRadial (contDiffOn_rpow_two_pos α)).comp (cylDerivTheta.comp cylDerivTheta) -
    (cylMulSmoothRadial (contDiffOn_div_pos α)).comp cylDerivX

theorem cylLaplaceTestFun_apply_coe (α : ℝ) (ψ : CylTestFun) (x t : ℝ) :
    cylLaplaceTestFun α ψ (x, (t : AddCircle (2 * Real.pi))) =
      deriv (deriv (fun s : ℝ ↦ ψ (s, (t : AddCircle (2 * Real.pi))))) x +
        ((x ^ (2 * α) : ℝ) : ℂ) *
          deriv (deriv (fun s : ℝ ↦ ψ (x, (s : AddCircle (2 * Real.pi))))) t -
        ((α / x : ℝ) : ℂ) * deriv (fun s : ℝ ↦ ψ (s, (t : AddCircle (2 * Real.pi)))) x := by
  simp only [cylLaplaceTestFun, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    CylTestFun.sub_apply, CylTestFun.add_apply, cylMulSmoothRadial_apply, cylDerivX_apply,
    cylDerivTheta_apply_coe]

/-- Single Fourier mode test function $(x, \theta) \mapsto (2\pi)^{-1/2}\,\varphi(x)\,e^{ik\theta}$
in `CylTestFun` for $\varphi \in C_c^\infty(\mathbb{R}^+)$ and $k \in \mathbb{Z}$. -/
def cylModeTestFun (φ : 𝓓(grushinOpenPosReal, ℂ)) (k : ℤ) : CylTestFun where
  toFun p := (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * φ p.1 * fourier k p.2
  contMDiff' := by
    rw [contMDiff_cyl_iff_contDiff_lift]
    have hfourier : ContDiff ℝ ∞ (fun t : ℝ ↦ fourier k (t : AddCircle (2 * Real.pi))) := by
      have hfun : (fun t : ℝ ↦ fourier k (t : AddCircle (2 * Real.pi))) =
          fun t : ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * k * t / ((2 * Real.pi : ℝ) : ℂ)) := by
        funext t
        exact fourier_coe_apply
      rw [hfun]
      exact Complex.contDiff_exp.comp
        ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _)
    exact (contDiff_const.mul (φ.contDiff.comp contDiff_fst)).mul (hfourier.comp contDiff_snd)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (φ.hasCompactSupport.prod isCompact_univ) ?_
    rintro ⟨x, θ⟩ hx
    refine ⟨subset_tsupport (φ : ℝ → ℂ) ?_, trivial⟩
    intro hφ0
    exact hx (by simp [hφ0])
  tsupport_subset' := by
    refine (closure_minimal ?_ (φ.hasCompactSupport.isClosed.prod isClosed_univ)).trans ?_
    · rintro ⟨x, θ⟩ hx
      refine ⟨subset_tsupport (φ : ℝ → ℂ) ?_, trivial⟩
      intro hφ0
      exact hx (by simp [hφ0])
    · exact Set.prod_mono (by simpa only [coe_grushinOpenPosReal] using φ.tsupport_subset)
        Set.Subset.rfl

@[simp]
theorem cylModeTestFun_apply (φ : 𝓓(grushinOpenPosReal, ℂ)) (k : ℤ)
    (p : ℝ × AddCircle (2 * Real.pi)) :
    cylModeTestFun φ k p = (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * φ p.1 * fourier k p.2 := by
  rfl

end Papers.arxiv_2101_04412

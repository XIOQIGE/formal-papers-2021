module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Hu, Runhong Zong, "$U(1)$-Gauge Field
   Theories on $G_2$-Manifolds", arXiv:2102.05578 (v1), https://arxiv.org/abs/2102.05578.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05578.FrameKoszul
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Curved Gibbons–Hawking $G_2$-Manifold `GHDomain`

Constructs an explicit smooth curved parallel $G_2$-manifold under standard Lean axioms for the
analysis of Section 2 (`main.tex` L308–310, L912–915) of Hu–Zong (`arXiv:2102.05578v1`):

- **`GHDomain`**: the open half-space `{-1 < x₄} ⊂ ℝ⁷` with harmonic potential `V(x) = 1 + x₄ > 0`,
  equipped with the smooth Riemannian metric `ghMetric` induced by the Gibbons–Hawking orthonormal
  coframe `ghCoframeForm` and the $G_2$ $3$-form `ghG2Form`.
- We prove `isG2Structure_ghG2Form`, `isParallelG2_ghG2Form` (`∇φ = 0`),
  `isClosedG2Structure_ghG2Form` (`dφ = 0`), `isTorsionFreeG2_ghG2Form` (`dφ = 0` and `d(⋆φ) = 0`),
  Ricci-flatness (`ricciTensor_ghDomain_eq_zero`), scalar-flatness
  (`scalarCurvature_ghDomain_eq_zero`), non-vanishing frame Lie brackets
  (`mlieBracket_ghFrame_five_six_ne_zero`, `mlieBracket_ghFrame_three_four_ne_zero`), and
  non-vanishing Riemann curvature at `0` (`inner_curvatureTensor_ghFrame_three_four_zero`:
  `⟪R(E₃, E₄)E₃, E₄⟫ = 1 ≠ 0`), establishing that `GHDomain` is a genuinely curved parallel
  $G_2$-manifold.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Bundle FiberBundle Module exteriorPower TauCeti SpecialHolonomy Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

local notation "V₇" => EuclideanSpace ℝ (Fin 7)

private lemma stdBasis7_ofLp_local (m n : Fin 7) :
    (stdBasis7 m).ofLp n = if n = m then 1 else 0 := by
  rw [stdBasis7_def]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

/-! ### Non-flat Gibbons–Hawking $G_2$-manifold `GHDomain` -/

section GibbonsHawkingG2

/-- Matrix unit continuous linear map `v ↦ vⱼ • eᵢ` on `EuclideanSpace ℝ (Fin 7)`. -/
private def basisMat7 (i j : Fin 7) : V₇ →L[ℝ] V₇ :=
  (EuclideanSpace.proj j).smulRight (stdBasis7 i)

@[simp]
private lemma basisMat7_apply_ofLp (i j k : Fin 7) (v : V₇) :
    (basisMat7 i j v).ofLp k = if k = i then v.ofLp j else 0 := by
  simp [basisMat7, stdBasis7_def, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

/-- Open half-space `{-1 < x₄} ⊂ ℝ⁷` supporting `V(x) = 1 + x₄ > 0`. -/
def ghOpens : Opens V₇ :=
  ⟨{x : V₇ | -1 < x.ofLp 4}, isOpen_lt continuous_const (EuclideanSpace.proj 4).continuous⟩

/-- Smooth $7$-manifold underlying the Gibbons–Hawking $G_2$-manifold example. -/
@[expose] def GHDomain : Type := ghOpens

instance instTopologicalSpaceGHDomain : TopologicalSpace GHDomain :=
  (inferInstance : TopologicalSpace ghOpens)

instance instT2SpaceGHDomain : T2Space GHDomain :=
  (inferInstance : T2Space ghOpens)

instance instChartedSpaceGHDomain : ChartedSpace V₇ GHDomain :=
  (inferInstance : ChartedSpace V₇ ghOpens)

instance instIsManifoldGHDomain : IsManifold 𝓘(ℝ, V₇) ∞ GHDomain :=
  (inferInstance : IsManifold 𝓘(ℝ, V₇) ∞ ghOpens)

private lemma inner_stdBasis7_left_local (k : Fin 7) (v : V₇) :
    inner ℝ (stdBasis7 k) v = v.ofLp k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  simp [stdBasis7_ofLp_local]

/-- Inclusion of `GHDomain` into `EuclideanSpace ℝ (Fin 7)`. -/
@[expose] def GHDomain.val (x : GHDomain) : V₇ := x.1

/-- Origin basepoint in `GHDomain` (`-1 < 0`). -/
@[expose] def ghOrigin : GHDomain := ⟨0, by simp [ghOpens]⟩

instance instZeroGHDomain : Zero GHDomain := ⟨ghOrigin⟩

@[simp]
theorem ghDomain_val_zero : GHDomain.val (0 : GHDomain) = 0 := rfl

theorem contMDiff_ghDomain_val : ContMDiff 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) ∞ GHDomain.val :=
  contMDiff_subtype_val (U := ghOpens)

/-- Harmonic Gibbons–Hawking potential `V(x) = 1 + x₄` on `GHDomain`. -/
def ghPotential (x : GHDomain) : ℝ := 1 + (GHDomain.val x).ofLp 4

theorem ghPotential_def (x : GHDomain) : ghPotential x = 1 + (GHDomain.val x).ofLp 4 :=
  ghPotential.eq_def x

theorem ghPotential_pos (x : GHDomain) : 0 < ghPotential x := by
  rw [ghPotential_def, GHDomain.val.eq_def]
  unfold GHDomain at x
  have hx : -1 < x.1.ofLp 4 := by simpa [ghOpens] using x.2
  linarith

@[simp]
theorem ghPotential_zero : ghPotential (0 : GHDomain) = 1 := by
  simp [ghPotential_def]

/-- Ambient coframe map on `V₇` agreeing with the Gibbons–Hawking coframe on `ghOpens`. -/
def ghCoframeCLM (y : V₇) : V₇ →L[ℝ] V₇ :=
  let s := Real.sqrt (1 + y.ofLp 4)
  basisMat7 0 0 + basisMat7 1 1 + basisMat7 2 2 +
    s⁻¹ • basisMat7 3 3 + (s⁻¹ * y.ofLp 5) • basisMat7 3 6 +
    s • basisMat7 4 4 + s • basisMat7 5 5 + s • basisMat7 6 6

/-- Ambient dual frame map on `V₇` agreeing with the Gibbons–Hawking frame on `ghOpens`. -/
def ghFrameCLM (y : V₇) : V₇ →L[ℝ] V₇ :=
  let s := Real.sqrt (1 + y.ofLp 4)
  basisMat7 0 0 + basisMat7 1 1 + basisMat7 2 2 +
    s • basisMat7 3 3 - (y.ofLp 5 * s⁻¹) • basisMat7 3 6 +
    s⁻¹ • basisMat7 4 4 + s⁻¹ • basisMat7 5 5 + s⁻¹ • basisMat7 6 6

private lemma contDiffAt_sqrt_one_add_coord4 {y : V₇} (hy : 0 < 1 + y.ofLp 4) :
    ContDiffAt ℝ ∞ (fun z : V₇ ↦ Real.sqrt (1 + z.ofLp 4)) y := by
  have hc4 : ContDiffAt ℝ ∞ (fun z : V₇ ↦ z.ofLp 4) y :=
    ((EuclideanSpace.proj 4 : V₇ →L[ℝ] ℝ).contDiff (𝕜 := ℝ) (n := ∞)).contDiffAt
  exact (contDiffAt_const.add hc4).sqrt hy.ne'

private lemma contDiffAt_ghCoframeCLM {y : V₇} (hy : 0 < 1 + y.ofLp 4) :
    ContDiffAt ℝ ∞ ghCoframeCLM y := by
  have hs := contDiffAt_sqrt_one_add_coord4 hy
  have hne : Real.sqrt (1 + y.ofLp 4) ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  have hinv : ContDiffAt ℝ ∞ (fun z : V₇ ↦ (Real.sqrt (1 + z.ofLp 4))⁻¹) y := hs.inv hne
  have hc5 : ContDiffAt ℝ ∞ (fun z : V₇ ↦ z.ofLp 5) y :=
    ((EuclideanSpace.proj 5 : V₇ →L[ℝ] ℝ).contDiff (𝕜 := ℝ) (n := ∞)).contDiffAt
  unfold ghCoframeCLM
  exact (((((((contDiffAt_const.add contDiffAt_const).add contDiffAt_const).add
    (hinv.smul contDiffAt_const)).add ((hinv.mul hc5).smul contDiffAt_const)).add
    (hs.smul contDiffAt_const)).add (hs.smul contDiffAt_const)).add (hs.smul contDiffAt_const))

private lemma contDiffAt_ghFrameCLM {y : V₇} (hy : 0 < 1 + y.ofLp 4) :
    ContDiffAt ℝ ∞ ghFrameCLM y := by
  have hs := contDiffAt_sqrt_one_add_coord4 hy
  have hne : Real.sqrt (1 + y.ofLp 4) ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  have hinv : ContDiffAt ℝ ∞ (fun z : V₇ ↦ (Real.sqrt (1 + z.ofLp 4))⁻¹) y := hs.inv hne
  have hc5 : ContDiffAt ℝ ∞ (fun z : V₇ ↦ z.ofLp 5) y :=
    ((EuclideanSpace.proj 5 : V₇ →L[ℝ] ℝ).contDiff (𝕜 := ℝ) (n := ∞)).contDiffAt
  unfold ghFrameCLM
  exact (((((((contDiffAt_const.add contDiffAt_const).add contDiffAt_const).add
    (hs.smul contDiffAt_const)).sub ((hc5.mul hinv).smul contDiffAt_const)).add
    (hinv.smul contDiffAt_const)).add (hinv.smul contDiffAt_const)).add
    (hinv.smul contDiffAt_const))

private lemma ghCoframeCLM_ghFrameCLM_raw {y : V₇} (hy : 0 < 1 + y.ofLp 4) (u : V₇) :
    ghCoframeCLM y (ghFrameCLM y u) = u := by
  have hne : Real.sqrt (1 + y.ofLp 4) ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  ext k
  fin_cases k <;>
    simp only [ghCoframeCLM, ghFrameCLM, add_apply, sub_apply, smul_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, basisMat7_apply_ofLp,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      ite_true, ite_false, add_zero, zero_add, mul_zero, sub_zero]
  all_goals field_simp [hne]
  ring

private lemma ghFrameCLM_ghCoframeCLM_raw {y : V₇} (hy : 0 < 1 + y.ofLp 4) (v : V₇) :
    ghFrameCLM y (ghCoframeCLM y v) = v := by
  have hne : Real.sqrt (1 + y.ofLp 4) ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  ext k
  fin_cases k <;>
    simp only [ghCoframeCLM, ghFrameCLM, add_apply, sub_apply, smul_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, basisMat7_apply_ofLp,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      ite_true, ite_false, add_zero, zero_add, mul_zero]
  all_goals (field_simp [hne]; ring)

private lemma ghCoframeCLM_ghFrameCLM (x : GHDomain) (u : V₇) :
    ghCoframeCLM (GHDomain.val x) (ghFrameCLM (GHDomain.val x) u) = u :=
  ghCoframeCLM_ghFrameCLM_raw (ghPotential_pos x) u

private lemma ghFrameCLM_ghCoframeCLM (x : GHDomain) (v : V₇) :
    ghFrameCLM (GHDomain.val x) (ghCoframeCLM (GHDomain.val x) v) = v :=
  ghFrameCLM_ghCoframeCLM_raw (ghPotential_pos x) v

private def ghBilinRaw (y : V₇) : V₇ →L[ℝ] V₇ →L[ℝ] ℝ :=
  ∑ i : Fin 7,
    ((EuclideanSpace.proj i).comp (ghCoframeCLM y)).smulRight
      ((EuclideanSpace.proj i).comp (ghCoframeCLM y))

private lemma ghBilinRaw_apply (y v w : V₇) :
    ghBilinRaw y v w = inner ℝ (ghCoframeCLM y v) (ghCoframeCLM y w) := by
  simp only [ghBilinRaw, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, mul_comm]
  rfl

private lemma contDiffAt_ghBilinRaw {y : V₇} (hy : 0 < 1 + y.ofLp 4) :
    ContDiffAt ℝ ∞ ghBilinRaw y := by
  have hc := contDiffAt_ghCoframeCLM hy
  unfold ghBilinRaw
  refine ContDiffAt.sum fun i _ ↦ ?_
  have hi : ContDiffAt ℝ ∞ (fun z : V₇ ↦ (EuclideanSpace.proj i).comp (ghCoframeCLM z)) y :=
    (((ContinuousLinearMap.compL ℝ V₇ V₇ ℝ (EuclideanSpace.proj i)).contDiff
      (𝕜 := ℝ) (n := ∞)).contDiffAt).comp y hc
  exact hi.smulRight hi

private lemma trivializationAt_symm_v7 (x y : V₇) (v : V₇) :
    (trivializationAt V₇ (TangentSpace 𝓘(ℝ, V₇) : V₇ → Type _) x).symm y v =
      (tangentSpaceCastModel 𝓘(ℝ, V₇) y).symm v := by
  rw [← Trivialization.symmL_apply (R := ℝ) _ (by simp),
    TangentBundle.symmL_trivializationAt_eq_core (by simp)]
  exact tangentCoordChange_self (x := y) (I := 𝓘(ℝ, V₇)) (by simp)

private def ghBilinAmb (y : V₇) :
    TangentSpace 𝓘(ℝ, V₇) y →L[ℝ] TangentSpace 𝓘(ℝ, V₇) y →L[ℝ] ℝ :=
  let e := tangentSpaceCastModel 𝓘(ℝ, V₇) y
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (ghBilinRaw y)

private lemma contMDiff_ghBilinOpens (x : ghOpens) :
    ContMDiffAt 𝓘(ℝ, V₇) (𝓘(ℝ, V₇).prod 𝓘(ℝ, V₇ →L[ℝ] V₇ →L[ℝ] ℝ)) ∞
      (fun z : ghOpens ↦ TotalSpace.mk' (V₇ →L[ℝ] V₇ →L[ℝ] ℝ) z
        (TauCeti.Manifold.restrictOpenTangentSpaceBilinear ghBilinAmb ghOpens z)) x := by
  have hx : -1 < x.1.ofLp 4 := by simpa [ghOpens] using x.2
  have hy : 0 < 1 + x.1.ofLp 4 := by linarith
  have hbAmb : ContMDiffAt 𝓘(ℝ, V₇) (𝓘(ℝ, V₇).prod 𝓘(ℝ, V₇ →L[ℝ] V₇ →L[ℝ] ℝ)) ∞
      (fun y : V₇ ↦ TotalSpace.mk' (V₇ →L[ℝ] V₇ →L[ℝ] ℝ) y (ghBilinAmb y)) x.1 := by
    rw [contMDiffAt_section_iff]
    convert (contDiffAt_ghBilinRaw hy).contMDiffAt using 1
    ext y v w
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
    simp [ghBilinAmb, Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      trivializationAt_symm_v7, ContinuousLinearEquiv.arrowCongr_apply]
  exact TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear (U := ghOpens) hbAmb

private def ghBilinSectionOpens :
    TauCeti.Manifold.BilinearSection 𝓘(ℝ, V₇) V₇
      (fun x : ghOpens ↦ TangentSpace 𝓘(ℝ, V₇) x) ℝ ∞ :=
  ⟨TauCeti.Manifold.restrictOpenTangentSpaceBilinear ghBilinAmb ghOpens, contMDiff_ghBilinOpens⟩

private lemma mem_posDef_ghBilinSectionOpens :
    ghBilinSectionOpens ∈
      TauCeti.Manifold.positiveDefiniteBilinearSections 𝓘(ℝ, V₇) ∞ V₇
        (fun x : ghOpens ↦ TangentSpace 𝓘(ℝ, V₇) x) := by
  rw [TauCeti.Manifold.mem_positiveDefiniteBilinearSections,
    TauCeti.Manifold.mem_symmetricBilinearSections]
  refine ⟨fun x v w ↦ ?_, fun x v hv ↦ ?_⟩
  · change TauCeti.Manifold.restrictOpenTangentSpaceBilinear ghBilinAmb ghOpens x v w =
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear ghBilinAmb ghOpens x w v
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    simp only [ghBilinAmb, ContinuousLinearEquiv.arrowCongr_apply,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.refl_apply, ghBilinRaw_apply,
      real_inner_comm]
  · change 0 < TauCeti.Manifold.restrictOpenTangentSpaceBilinear ghBilinAmb ghOpens x v v
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    simp only [ghBilinAmb, ContinuousLinearEquiv.arrowCongr_apply,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.refl_apply, ghBilinRaw_apply,
      real_inner_self_pos]
    intro h0
    apply hv
    have hx : -1 < x.1.ofLp 4 := by simpa [ghOpens] using x.2
    have hy : 0 < 1 + x.1.ofLp 4 := by linarith
    have hinj := congrArg (ghFrameCLM x.1) h0
    rw [map_zero, ghFrameCLM_ghCoframeCLM_raw hy,
      ← map_zero (tangentSpaceCastModel 𝓘(ℝ, V₇) x.1),
      ← map_zero (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, V₇)) x)] at hinj
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, V₇)) x).injective
      ((tangentSpaceCastModel 𝓘(ℝ, V₇) x.1).injective hinj)

private def ghMetricOpens :
    ContMDiffRiemannianMetric 𝓘(ℝ, V₇) ∞ V₇ (fun x : ghOpens ↦ TangentSpace 𝓘(ℝ, V₇) x) :=
  Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    ghBilinSectionOpens mem_posDef_ghBilinSectionOpens

/-- Smooth Gibbons–Hawking Riemannian metric on `GHDomain` defined by the orthonormal coframe
`e⁰, …, e⁶`. -/
def ghMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, V₇) ∞ V₇ (fun x : GHDomain ↦ TangentSpace 𝓘(ℝ, V₇) x) :=
  ghMetricOpens

instance instRiemannianBundleGHDomain :
    RiemannianBundle (fun x : GHDomain ↦ TangentSpace 𝓘(ℝ, V₇) x) :=
  ⟨ghMetric.toRiemannianMetric⟩

instance instIsContMDiffRiemannianBundleGHDomain :
    IsContMDiffRiemannianBundle 𝓘(ℝ, V₇) ∞ V₇ (fun x : GHDomain ↦ TangentSpace 𝓘(ℝ, V₇) x) :=
  Bundle.instIsContMDiffRiemannianBundle ghMetric

instance instIsContinuousRiemannianBundleGHDomain :
    IsContinuousRiemannianBundle V₇ (fun x : GHDomain ↦ TangentSpace 𝓘(ℝ, V₇) x) :=
  Bundle.instIsContinuousRiemannianBundle ghMetric.toContinuousRiemannianMetric

/-- Unfolding formula for the Gibbons–Hawking Riemannian inner product on `GHDomain`. -/
theorem gh_inner_def (x : GHDomain) (v w : TangentSpace 𝓘(ℝ, V₇) x) :
    inner ℝ v w =
      inner ℝ (ghCoframeCLM (GHDomain.val x) (tangentSpaceCastModel 𝓘(ℝ, V₇) x v))
        (ghCoframeCLM (GHDomain.val x) (tangentSpaceCastModel 𝓘(ℝ, V₇) x w)) := by
  let x' : ghOpens := x
  let v' : TangentSpace 𝓘(ℝ, V₇) x' := v
  let w' : TangentSpace 𝓘(ℝ, V₇) x' := w
  change ghMetricOpens.inner x' v' w' = _
  rw [ghMetricOpens.eq_def,
    Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  change TauCeti.Manifold.restrictOpenTangentSpaceBilinear ghBilinAmb ghOpens x' v' w' = _
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
  dsimp only [ghBilinAmb]
  rw [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.arrowCongr_apply]
  simp only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.refl_apply, ghBilinRaw_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rfl

/-- Pointwise linear isometry equivalence `TangentSpace 𝓘(ℝ, V₇) x ≃ₗᵢ[ℝ] V₇` induced by the
Gibbons–Hawking coframe at `x : GHDomain`. -/
def ghCoframeIso (x : GHDomain) : TangentSpace 𝓘(ℝ, V₇) x ≃ₗᵢ[ℝ] V₇ where
  toFun v := ghCoframeCLM (GHDomain.val x) (tangentSpaceCastModel 𝓘(ℝ, V₇) x v)
  invFun u := (tangentSpaceCastModel 𝓘(ℝ, V₇) x).symm (ghFrameCLM (GHDomain.val x) u)
  left_inv v := by
    simp only [ghFrameCLM_ghCoframeCLM, ContinuousLinearEquiv.symm_apply_apply]
  right_inv u := by
    simp only [ContinuousLinearEquiv.apply_symm_apply, ghCoframeCLM_ghFrameCLM]
  map_add' u v := by simp
  map_smul' c v := by simp
  norm_map' v := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, gh_inner_def]
    rfl

@[simp]
theorem ghCoframeIso_apply (x : GHDomain) (v : TangentSpace 𝓘(ℝ, V₇) x) :
    ghCoframeIso x v = ghCoframeCLM (GHDomain.val x) (tangentSpaceCastModel 𝓘(ℝ, V₇) x v) := by
  rw [ghCoframeIso.eq_def]
  rfl

/-- Orthonormal Gibbons–Hawking frame fields `E₀, …, E₆` on `GHDomain`. -/
def ghFrame (i : Fin 7) (x : GHDomain) : TangentSpace 𝓘(ℝ, V₇) x :=
  (ghCoframeIso x).symm (stdBasis7 i)

theorem ghFrame_def (i : Fin 7) (x : GHDomain) :
    ghFrame i x =
      (tangentSpaceCastModel 𝓘(ℝ, V₇) x).symm (ghFrameCLM (GHDomain.val x) (stdBasis7 i)) := by
  rw [ghFrame.eq_def, ghCoframeIso.eq_def]
  rfl

@[simp]
theorem inner_ghFrame (x : GHDomain) (i j : Fin 7) :
    inner ℝ (ghFrame i x) (ghFrame j x) = if i = j then 1 else 0 := by
  rw [ghFrame, ghFrame, LinearIsometryEquiv.inner_map_map]
  exact orthonormal_iff_ite.1 stdBasis7.orthonormal i j

private def ghTangentValEquiv (x : GHDomain) :
    TangentSpace 𝓘(ℝ, V₇) x ≃L[ℝ] TangentSpace 𝓘(ℝ, V₇) (GHDomain.val x) :=
  TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, V₇)) (x : ghOpens)

private lemma mfderiv_ghDomain_val (x : GHDomain) :
    mfderiv 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) GHDomain.val x =
      (ghTangentValEquiv x).toContinuousLinearMap := by
  rw [ghTangentValEquiv.eq_def]
  exact TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, V₇)) (x : ghOpens)

private lemma ghTangentValEquiv_apply_cast (x : GHDomain) (v : TangentSpace 𝓘(ℝ, V₇) x) :
    tangentSpaceCastModel 𝓘(ℝ, V₇) (GHDomain.val x) (ghTangentValEquiv x v) =
      tangentSpaceCastModel 𝓘(ℝ, V₇) x v := by
  let x' : ghOpens := x
  rw [ghTangentValEquiv.eq_def]
  change tangentSpaceCastModel 𝓘(ℝ, V₇) x'.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, V₇)) x' v) = _
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, V₇)) x' v]
  rfl

private lemma ghTangentValEquiv_symm_apply (x : GHDomain) (u : V₇) :
    (ghTangentValEquiv x).symm ((NormedSpace.fromTangentSpace (GHDomain.val x)).symm u) =
      (tangentSpaceCastModel 𝓘(ℝ, V₇) x).symm u := by
  rw [ghTangentValEquiv.eq_def]
  exact TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply (I := 𝓘(ℝ, V₇)) (x : ghOpens) _

private lemma mpullback_ghFrameCLM (i : Fin 7) :
    VectorField.mpullback 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) GHDomain.val
      (fun y : V₇ ↦ (NormedSpace.fromTangentSpace y).symm (ghFrameCLM y (stdBasis7 i))) =
      ghFrame i := by
  let A : Π y : V₇, TangentSpace 𝓘(ℝ, V₇) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm (ghFrameCLM y (stdBasis7 i))
  change VectorField.mpullback 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) GHDomain.val A = ghFrame i
  funext x
  rw [VectorField.mpullback_apply, mfderiv_ghDomain_val x, ContinuousLinearMap.inverse_equiv,
    ghFrame_def]
  exact ghTangentValEquiv_symm_apply x (ghFrameCLM (GHDomain.val x) (stdBasis7 i))

/-- Each Gibbons–Hawking frame vector field `ghFrame i` is `C^∞` on `GHDomain`. -/
theorem contMDiff_ghFrame (i : Fin 7) :
    ContMDiff 𝓘(ℝ, V₇) (𝓘(ℝ, V₇).tangent) ∞
      (fun x : GHDomain ↦ (⟨x, ghFrame i x⟩ : TangentBundle 𝓘(ℝ, V₇) GHDomain)) := by
  intro x
  rw [← mpullback_ghFrameCLM i]
  let A : Π y : V₇, TangentSpace 𝓘(ℝ, V₇) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm (ghFrameCLM y (stdBasis7 i))
  have hA : CMDiffAt ∞ (T% A) (GHDomain.val x) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt (n := ∞)).2
      ((contDiffAt_ghFrameCLM (ghPotential_pos x)).clm_apply contDiffAt_const)
  have hinv : (mfderiv 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) GHDomain.val x).IsInvertible := by
    rw [mfderiv_ghDomain_val x]
    exact ContinuousLinearMap.isInvertible_equiv
  exact ContMDiffAt.mpullback_vectorField_preimage hA (contMDiff_ghDomain_val x) hinv (by simp)

private lemma isInvertible_mfderiv_ghDomain_val (x : GHDomain) :
    (mfderiv 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) GHDomain.val x).IsInvertible := by
  rw [mfderiv_ghDomain_val x]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Standard manifold orientation on `GHDomain`, pulled back from the model orientation on `V₇`. -/
def ghOrientation : Manifold.Orientation 𝓘(ℝ, V₇) GHDomain (Fin 7) :=
  (Manifold.Orientation.model stdOrientation7
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).pullback
    (contMDiff_ghDomain_val.of_le (by simp))
    isInvertible_mfderiv_ghDomain_val
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])

private lemma det_ghCoframeCLM (x : GHDomain) :
    0 < LinearMap.det (ghCoframeCLM (GHDomain.val x)).toLinearMap := by
  let b := stdBasis7.toBasis
  rw [← LinearMap.det_toMatrix b]
  let M := LinearMap.toMatrix b b (ghCoframeCLM (GHDomain.val x)).toLinearMap
  have hentry (p q : Fin 7) :
      M p q = (ghCoframeCLM (GHDomain.val x) (stdBasis7 q)).ofLp p := by
    dsimp [M]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, stdBasis7.repr_apply_apply,
      inner_stdBasis7_left_local]
    rfl
  have htri : M.IsUpperTriangular := by
    intro p q hpq
    rw [hentry]
    fin_cases p <;> fin_cases q <;>
      simp only [id_eq, Fin.lt_def] at hpq <;>
      try omega
    all_goals
      simp [ghCoframeCLM, basisMat7_apply_ofLp, stdBasis7_ofLp_local]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_seven,
    hentry 0 0, hentry 1 1, hentry 2 2, hentry 3 3, hentry 4 4, hentry 5 5, hentry 6 6]
  simp only [ghCoframeCLM, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    basisMat7_apply_ofLp, stdBasis7_ofLp_local, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    add_zero, zero_add, mul_zero, mul_one, one_mul]
  have hpos : 0 < Real.sqrt (1 + (GHDomain.val x).ofLp 4) := Real.sqrt_pos.2 (ghPotential_pos x)
  have hne : Real.sqrt (1 + (GHDomain.val x).ofLp 4) ≠ 0 := hpos.ne'
  have heq : (Real.sqrt (1 + (GHDomain.val x).ofLp 4))⁻¹ *
      Real.sqrt (1 + (GHDomain.val x).ofLp 4) *
      Real.sqrt (1 + (GHDomain.val x).ofLp 4) *
      Real.sqrt (1 + (GHDomain.val x).ofLp 4) =
      Real.sqrt (1 + (GHDomain.val x).ofLp 4) ^ 2 := by
    field_simp [hne]
  rw [heq]
  exact pow_pos hpos 2

theorem ghCoframeIso_map_orientation (x : GHDomain) :
    let _ := ghOrientation.fact_finrank_tangentSpace x
    _root_.Orientation.map (Fin 7) (ghCoframeIso x).toLinearEquiv
      (ghOrientation.orientationAt x) = stdOrientation7 := by
  dsimp only
  let _ := ghOrientation.fact_finrank_tangentSpace x
  let D := ghTangentValEquiv x
  have hD : (D : TangentSpace 𝓘(ℝ, V₇) x →L[ℝ] TangentSpace 𝓘(ℝ, V₇) (GHDomain.val x)) =
      mfderiv 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) GHDomain.val x :=
    (mfderiv_ghDomain_val x).symm
  have hp := Manifold.Orientation.map_orientationAt_pullback
    (Manifold.Orientation.model stdOrientation7
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin]))
    (contMDiff_ghDomain_val.of_le (by simp)) isInvertible_mfderiv_ghDomain_val
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin]) x D hD
  rw [Manifold.Orientation.orientationAt_model] at hp
  have hgh : ghOrientation.orientationAt x =
      ((Manifold.Orientation.model stdOrientation7
        (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).pullback
        (contMDiff_ghDomain_val.of_le (by simp)) isInvertible_mfderiv_ghDomain_val
        (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).orientationAt x :=
    congrArg (fun o ↦ o.orientationAt x) ghOrientation.eq_def
  rw [hgh]
  have hfact : (ghCoframeIso x).toLinearEquiv =
      D.toLinearEquiv.trans
        (LinearEquiv.ofBijective
          ((ghCoframeCLM (GHDomain.val x)).comp
            (tangentSpaceCastModel 𝓘(ℝ, V₇) (GHDomain.val x)).toContinuousLinearMap).toLinearMap
          ⟨fun a b hab ↦ by
            have h1 := congrArg (ghFrameCLM (GHDomain.val x)) hab
            simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
              ghFrameCLM_ghCoframeCLM] at h1
            exact (tangentSpaceCastModel 𝓘(ℝ, V₇) (GHDomain.val x)).injective h1,
           fun u ↦ ⟨(tangentSpaceCastModel 𝓘(ℝ, V₇) (GHDomain.val x)).symm
              (ghFrameCLM (GHDomain.val x) u), by
            simp [ghCoframeCLM_ghFrameCLM]⟩⟩) := by
    refine LinearEquiv.ext fun v ↦ ?_
    rw [ghCoframeIso.eq_def]
    change ghCoframeCLM (GHDomain.val x) (tangentSpaceCastModel 𝓘(ℝ, V₇) x v) =
      ghCoframeCLM (GHDomain.val x)
        (tangentSpaceCastModel 𝓘(ℝ, V₇) (GHDomain.val x) (ghTangentValEquiv x v))
    rw [ghTangentValEquiv_apply_cast]
  rw [hfact, _root_.Orientation.map_trans, hp]
  refine (_root_.Orientation.map_eq_iff_det_pos stdOrientation7 _
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).2 ?_
  exact det_ghCoframeCLM x

private lemma stdBasisForm_apply_one_local (k : Fin 7) (v : Fin 1 → V₇) :
    stdBasisForm ![k] v = (v 0).ofLp k := by
  rw [stdBasisForm_def, alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_one]
  simp [inner_stdBasis7_left_local]

/-- Smooth coordinate $1$-form `dx_k` on `GHDomain`. -/
private def ghCoordOneForm (k : Fin 7) : SmoothForm 𝓘(ℝ, V₇) GHDomain ℝ 1 :=
  SmoothForm.mpullback GHDomain.val contMDiff_ghDomain_val
    (SmoothForm.const (stdBasisForm ![k]))

private def ghSqrtMap : C^∞⟮𝓘(ℝ, V₇), GHDomain; ℝ⟯ :=
  ⟨fun x ↦ Real.sqrt (ghPotential x), fun x ↦
    (contDiffAt_sqrt_one_add_coord4 (ghPotential_pos x)).contMDiffAt.comp x
      (contMDiff_ghDomain_val x)⟩

private def ghSqrtInvMap : C^∞⟮𝓘(ℝ, V₇), GHDomain; ℝ⟯ :=
  ⟨fun x ↦ (Real.sqrt (ghPotential x))⁻¹, fun x ↦
    ((contDiffAt_sqrt_one_add_coord4 (ghPotential_pos x)).inv
      (Real.sqrt_pos.2 (ghPotential_pos x)).ne').contMDiffAt.comp x
      (contMDiff_ghDomain_val x)⟩

private def ghCoord5Map : C^∞⟮𝓘(ℝ, V₇), GHDomain; ℝ⟯ :=
  ⟨fun x ↦ (GHDomain.val x).ofLp 5, fun x ↦
    (((EuclideanSpace.proj 5 : V₇ →L[ℝ] ℝ).contDiff (𝕜 := ℝ) (n := ∞)).contDiffAt
      ).contMDiffAt.comp x (contMDiff_ghDomain_val x)⟩

/-- Smooth Gibbons–Hawking orthonormal coframe $1$-forms `e⁰, …, e⁶` on `GHDomain`. -/
def ghCoframeForm (i : Fin 7) : SmoothForm 𝓘(ℝ, V₇) GHDomain ℝ 1 :=
  match i with
  | 0 => ghCoordOneForm 0
  | 1 => ghCoordOneForm 1
  | 2 => ghCoordOneForm 2
  | 3 =>
    SmoothForm.funSMulₗ ghSqrtInvMap
      (ghCoordOneForm 3 + SmoothForm.funSMulₗ ghCoord5Map (ghCoordOneForm 6))
  | 4 => SmoothForm.funSMulₗ ghSqrtMap (ghCoordOneForm 4)
  | 5 => SmoothForm.funSMulₗ ghSqrtMap (ghCoordOneForm 5)
  | 6 => SmoothForm.funSMulₗ ghSqrtMap (ghCoordOneForm 6)

private lemma ghCoframeForm_eq_comp (i : Fin 7) (x : GHDomain) :
    (ghCoframeForm i).1 x =
      (stdBasisForm ![i]).compContinuousLinearMap
        (ghCoframeIso x).toLinearIsometry.toContinuousLinearMap := by
  ext v
  have hcoord (k : Fin 7) : (ghCoordOneForm k).1 x v =
      (tangentSpaceCastModel 𝓘(ℝ, V₇) x (v 0)).ofLp k := by
    rw [ghCoordOneForm.eq_def, SmoothForm.coe_mpullback, mpullback_apply, SmoothForm.const_apply,
      mfderiv_ghDomain_val x]
    have hv0 : (fun r : Fin 1 ↦ NormedSpace.fromTangentSpace (GHDomain.val x)
        ((ghTangentValEquiv x).toContinuousLinearMap (v r))) =
        ![tangentSpaceCastModel 𝓘(ℝ, V₇) x (v 0)] := by
      funext r; fin_cases r
      exact ghTangentValEquiv_apply_cast x (v 0)
    rw [hv0, stdBasisForm_apply_one_local]
    rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, stdBasisForm_apply_one_local]
  change (ghCoframeForm i).1 x v = (ghCoframeIso x (v 0)).ofLp i
  rw [ghCoframeIso_apply, ghCoframeForm.eq_def]
  have hsmul (f : C^∞⟮𝓘(ℝ, V₇), GHDomain; ℝ⟯) (η : SmoothForm 𝓘(ℝ, V₇) GHDomain ℝ 1) :
      (SmoothForm.funSMulₗ f η).1 x v = f x * η.1 x v := by
    rw [SmoothForm.coe_funSMulₗ]; rfl
  have hadd (η₁ η₂ : SmoothForm 𝓘(ℝ, V₇) GHDomain ℝ 1) :
      (η₁ + η₂).1 x v = η₁.1 x v + η₂.1 x v := rfl
  have hs1 : ghSqrtMap x = Real.sqrt (1 + (GHDomain.val x).ofLp 4) := by
    change Real.sqrt (ghPotential x) = _
    rw [ghPotential_def]
  have hs2 : ghSqrtInvMap x = (Real.sqrt (1 + (GHDomain.val x).ofLp 4))⁻¹ := by
    change (Real.sqrt (ghPotential x))⁻¹ = _
    rw [ghPotential_def]
  have hs3 : ghCoord5Map x = (GHDomain.val x).ofLp 5 := rfl
  fin_cases i
  · simp [hcoord, ghCoframeCLM, basisMat7_apply_ofLp]
  · simp [hcoord, ghCoframeCLM, basisMat7_apply_ofLp]
  · simp [hcoord, ghCoframeCLM, basisMat7_apply_ofLp]
  · dsimp only
    rw [hsmul, hadd, hsmul, hs2, hs3, hcoord, hcoord]
    simp [ghCoframeCLM, basisMat7_apply_ofLp]
    ring
  · dsimp only
    rw [hsmul, hs1, hcoord]
    simp [ghCoframeCLM, basisMat7_apply_ofLp]
  · dsimp only
    rw [hsmul, hs1, hcoord]
    simp [ghCoframeCLM, basisMat7_apply_ofLp]
  · dsimp only
    rw [hsmul, hs1, hcoord]
    simp [ghCoframeCLM, basisMat7_apply_ofLp]

private def ghTripleForm (i j k : Fin 7) : SmoothForm 𝓘(ℝ, V₇) GHDomain ℝ 3 :=
  SmoothForm.wedge (ghCoframeForm i) (SmoothForm.wedge (ghCoframeForm j) (ghCoframeForm k))

/-- Smooth Gibbons–Hawking $G_2$ $3$-form `e⁰¹² + e⁰³⁴ + e¹³⁵ + e²³⁶ - e⁰⁵⁶ + e¹⁴⁶ - e²⁴⁵` on
`GHDomain`. -/
def ghG2Form : SmoothForm 𝓘(ℝ, V₇) GHDomain ℝ 3 :=
  ghTripleForm 0 1 2 + ghTripleForm 0 3 4 + ghTripleForm 1 3 5 +
    ghTripleForm 2 3 6 - ghTripleForm 0 5 6 + ghTripleForm 1 4 6 - ghTripleForm 2 4 5

private lemma stdBasisForm_triple_eq_wedge (i j k : Fin 7) :
    stdBasisForm ![i, j, k] =
      (stdBasisForm ![i]).wedge ((stdBasisForm ![j]).wedge (stdBasisForm ![k])) := by
  rw [stdBasisForm_wedge, stdBasisForm_wedge]
  congr 1
  funext r
  fin_cases r <;> rfl

theorem ghG2Form_apply_eq_comp (x : GHDomain) :
    ghG2Form.1 x =
      paperStdG2Form.compContinuousLinearMap
        (ghCoframeIso x).toLinearIsometry.toContinuousLinearMap := by
  let L := (ghCoframeIso x).toLinearIsometry.toContinuousLinearMap
  have hcf (k : Fin 7) :
      (ghCoframeForm k).1 x = (stdBasisForm ![k]).compContinuousLinearMap L :=
    ghCoframeForm_eq_comp k x
  have htriple (i j k : Fin 7) :
      (ghTripleForm i j k).1 x = (stdBasisForm ![i, j, k]).compContinuousLinearMap L := by
    rw [ghTripleForm, SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
      SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
      ← ContinuousAlternatingMap.wedge_def, ← ContinuousAlternatingMap.wedge_def,
      hcf i, hcf j, hcf k,
      ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      ← stdBasisForm_triple_eq_wedge]
  rw [ghG2Form.eq_def, paperStdG2Form_eq]
  simp only [Submodule.coe_add, Submodule.coe_sub, Pi.add_apply, Pi.sub_apply, htriple,
    compCLM_add, compCLM_sub, L]

/-- `ghG2Form` defines a smooth $G_2$-structure on `GHDomain`. -/
theorem isG2Structure_ghG2Form : IsG2Structure ghOrientation ghG2Form := by
  rw [isG2Structure_def]
  intro x
  rw [isG2Form_def]
  exact ⟨ghCoframeIso x, ghCoframeIso_map_orientation x, ghG2Form_apply_eq_comp x⟩

private lemma mvfderiv_ghDomain_val_apply (y : GHDomain) (w : TangentSpace 𝓘(ℝ, V₇) y) :
    mvfderiv 𝓘(ℝ, V₇) GHDomain.val y w = tangentSpaceCastModel 𝓘(ℝ, V₇) y w := by
  rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_ghDomain_val y]
  exact ghTangentValEquiv_apply_cast y w

private lemma mlieBracket_gh_of_ambient {V W : Π y : GHDomain, TangentSpace 𝓘(ℝ, V₇) y}
    {A B : V₇ → V₇} {x : GHDomain}
    (hV : ContMDiff 𝓘(ℝ, V₇) 𝓘(ℝ, V₇).tangent ∞
      (fun y : GHDomain ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, V₇) GHDomain)))
    (hW : ContMDiff 𝓘(ℝ, V₇) 𝓘(ℝ, V₇).tangent ∞
      (fun y : GHDomain ↦ (⟨y, W y⟩ : TangentBundle 𝓘(ℝ, V₇) GHDomain)))
    (hVA : ∀ y, tangentSpaceCastModel 𝓘(ℝ, V₇) y (V y) = A (GHDomain.val y))
    (hWB : ∀ y, tangentSpaceCastModel 𝓘(ℝ, V₇) y (W y) = B (GHDomain.val y))
    (hA : DifferentiableAt ℝ A (GHDomain.val x))
    (hB : DifferentiableAt ℝ B (GHDomain.val x)) :
    tangentSpaceCastModel 𝓘(ℝ, V₇) x (VectorField.mlieBracket 𝓘(ℝ, V₇) V W x) =
      fderiv ℝ B (GHDomain.val x) (A (GHDomain.val x)) -
        fderiv ℝ A (GHDomain.val x) (B (GHDomain.val x)) := by
  let _ : IsManifold 𝓘(ℝ, V₇) (minSmoothness ℝ 2) GHDomain :=
    IsManifold.of_le (n := ∞) (by simp)
  have hval_md : MDifferentiableAt 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) GHDomain.val x :=
    (contMDiff_ghDomain_val x).mdifferentiableAt (by simp)
  have hcomm := mvfderiv_mlieBracket (I := 𝓘(ℝ, V₇)) (f := GHDomain.val)
    (V := V) (W := W) (x := x) (contMDiff_ghDomain_val x) (by simp)
    ((hV x).mdifferentiableAt (by simp)) ((hW x).mdifferentiableAt (by simp))
  have hfW : (fun y ↦ mvfderiv 𝓘(ℝ, V₇) GHDomain.val y (W y)) = B ∘ GHDomain.val := by
    funext y; rw [mvfderiv_ghDomain_val_apply, hWB]; rfl
  have hfV : (fun y ↦ mvfderiv 𝓘(ℝ, V₇) GHDomain.val y (V y)) = A ∘ GHDomain.val := by
    funext y; rw [mvfderiv_ghDomain_val_apply, hVA]; rfl
  rw [mvfderiv_ghDomain_val_apply, hfW, hfV,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hB hval_md,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hA hval_md,
    mvfderiv_ghDomain_val_apply, mvfderiv_ghDomain_val_apply, hVA, hWB] at hcomm
  exact hcomm

private lemma hasFDerivAt_ghSqrt {y : V₇} (hy : 0 < 1 + y.ofLp 4) :
    HasFDerivAt (fun z : V₇ ↦ Real.sqrt (1 + z.ofLp 4))
      ((1 / (2 * Real.sqrt (1 + y.ofLp 4))) •
        (EuclideanSpace.proj (4 : Fin 7) : V₇ →L[ℝ] ℝ)) y := by
  have h1 : HasFDerivAt (fun z : V₇ ↦ (1 : ℝ) + z.ofLp 4)
      (EuclideanSpace.proj (4 : Fin 7) : V₇ →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (4 : Fin 7) : V₇ →L[ℝ] ℝ).hasFDerivAt.const_add (1 : ℝ)
  exact h1.sqrt hy.ne'

private lemma hasFDerivAt_ghSqrtInv {y : V₇} (hy : 0 < 1 + y.ofLp 4) :
    HasFDerivAt (fun z : V₇ ↦ (Real.sqrt (1 + z.ofLp 4))⁻¹)
      ((-((Real.sqrt (1 + y.ofLp 4)) ^ 2)⁻¹ * (1 / (2 * Real.sqrt (1 + y.ofLp 4)))) •
        (EuclideanSpace.proj (4 : Fin 7) : V₇ →L[ℝ] ℝ)) y := by
  have hs := hasFDerivAt_ghSqrt hy
  have hne : Real.sqrt (1 + y.ofLp 4) ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  have hc := (hasDerivAt_inv hne).comp_hasFDerivAt y hs
  simpa only [Function.comp_def, smul_smul, neg_mul] using hc

private lemma ghCoframeCLM_apply_stdBasis7 (y : V₇) (k : Fin 7) :
    let s := Real.sqrt (1 + y.ofLp 4)
    ghCoframeCLM y (stdBasis7 k) =
      match k with
      | 0 => stdBasis7 0
      | 1 => stdBasis7 1
      | 2 => stdBasis7 2
      | 3 => s⁻¹ • stdBasis7 3
      | 4 => s • stdBasis7 4
      | 5 => s • stdBasis7 5
      | 6 => (s⁻¹ * y.ofLp 5) • stdBasis7 3 + s • stdBasis7 6 := by
  ext r
  fin_cases k <;>
    simp [ghCoframeCLM, basisMat7_apply_ofLp, stdBasis7_ofLp_local]

private lemma ghCoframeCLM_fderiv_ghFrameCLM {y : V₇} (hy : 0 < 1 + y.ofLp 4) (i j : Fin 7) :
    ghCoframeCLM y (fderiv ℝ (fun z : V₇ ↦ ghFrameCLM z (stdBasis7 i)) y
      (ghFrameCLM y (stdBasis7 j))) =
    let s := Real.sqrt (1 + y.ofLp 4)
    if i = 3 ∧ j = 4 then ((1 / 2 : ℝ) * s⁻¹ ^ 3) • stdBasis7 3
    else if i = 4 ∧ j = 4 then (-(1 / 2 : ℝ) * s⁻¹ ^ 3) • stdBasis7 4
    else if i = 5 ∧ j = 4 then (-(1 / 2 : ℝ) * s⁻¹ ^ 3) • stdBasis7 5
    else if i = 6 ∧ j = 4 then (-(1 / 2 : ℝ) * s⁻¹ ^ 3) • stdBasis7 6
    else if i = 6 ∧ j = 5 then (-s⁻¹ ^ 3) • stdBasis7 3
    else 0 := by
  set s := Real.sqrt (1 + y.ofLp 4) with hs_def
  have hne : s ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  have hs := hasFDerivAt_ghSqrt hy
  have hi := hasFDerivAt_ghSqrtInv hy
  have hu4 : (EuclideanSpace.proj (4 : Fin 7) : V₇ →L[ℝ] ℝ) (ghFrameCLM y (stdBasis7 j)) =
      if j = 4 then s⁻¹ else 0 := by
    change (ghFrameCLM y (stdBasis7 j)).ofLp 4 = _
    simp [ghFrameCLM, basisMat7_apply_ofLp, stdBasis7_ofLp_local, hs_def, eq_comm]
  have hu5 : (EuclideanSpace.proj (5 : Fin 7) : V₇ →L[ℝ] ℝ) (ghFrameCLM y (stdBasis7 j)) =
      if j = 5 then s⁻¹ else 0 := by
    change (ghFrameCLM y (stdBasis7 j)).ofLp 5 = _
    simp [ghFrameCLM, basisMat7_apply_ofLp, stdBasis7_ofLp_local, hs_def, eq_comm]
  have hfn (k : Fin 7) : (fun z : V₇ ↦ ghFrameCLM z (stdBasis7 k)) =
      match k with
      | 0 => fun _ ↦ stdBasis7 0
      | 1 => fun _ ↦ stdBasis7 1
      | 2 => fun _ ↦ stdBasis7 2
      | 3 => fun z ↦ Real.sqrt (1 + z.ofLp 4) • stdBasis7 3
      | 4 => fun z ↦ (Real.sqrt (1 + z.ofLp 4))⁻¹ • stdBasis7 4
      | 5 => fun z ↦ (Real.sqrt (1 + z.ofLp 4))⁻¹ • stdBasis7 5
      | 6 => fun z ↦ -((z.ofLp 5 * (Real.sqrt (1 + z.ofLp 4))⁻¹) • stdBasis7 3) +
          (Real.sqrt (1 + z.ofLp 4))⁻¹ • stdBasis7 6 := by
    funext z; ext r
    fin_cases k <;>
      simp [ghFrameCLM, basisMat7_apply_ofLp, stdBasis7_ofLp_local, sub_eq_add_neg]
  have hc3 : ghCoframeCLM y (stdBasis7 3) = s⁻¹ • stdBasis7 3 := ghCoframeCLM_apply_stdBasis7 y 3
  have hc4 : ghCoframeCLM y (stdBasis7 4) = s • stdBasis7 4 := ghCoframeCLM_apply_stdBasis7 y 4
  have hc5 : ghCoframeCLM y (stdBasis7 5) = s • stdBasis7 5 := ghCoframeCLM_apply_stdBasis7 y 5
  have hc6 : ghCoframeCLM y (stdBasis7 6) = (s⁻¹ * y.ofLp 5) • stdBasis7 3 + s • stdBasis7 6 :=
    ghCoframeCLM_apply_stdBasis7 y 6
  rw [hfn i]
  fin_cases i
  · simp
  · simp
  · simp
  · dsimp only
    rw [(hs.smul_const (stdBasis7 3)).fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, hu4, map_smul, hc3, smul_smul,
      smul_eq_mul, ← hs_def]
    by_cases hj : j = 4
    · subst hj
      simp only [ite_true]
      congr 1
      field_simp [hne]
    · simp [hj]
  · dsimp only
    rw [(hi.smul_const (stdBasis7 4)).fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, hu4, map_smul, hc4, smul_smul,
      smul_eq_mul, ← hs_def]
    by_cases hj : j = 4
    · subst hj
      simp only [Fin.reduceEq, ite_true]
      congr 1
      field_simp [hne]
    · simp [hj]
  · dsimp only
    rw [(hi.smul_const (stdBasis7 5)).fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, hu4, map_smul, hc5, smul_smul,
      smul_eq_mul, ← hs_def]
    by_cases hj : j = 4
    · subst hj
      simp only [Fin.reduceEq, ite_true]
      congr 1
      field_simp [hne]
    · simp [hj]
  · dsimp only
    have hm := (EuclideanSpace.proj (5 : Fin 7) : V₇ →L[ℝ] ℝ).hasFDerivAt.mul hi
    have h6' := (hm.smul_const (stdBasis7 3)).neg.add (hi.smul_const (stdBasis7 6))
    have h6_eq : (fun z : V₇ ↦ -((z.ofLp 5 * (Real.sqrt (1 + z.ofLp 4))⁻¹) • stdBasis7 3) +
        (Real.sqrt (1 + z.ofLp 4))⁻¹ • stdBasis7 6) =
        ((-fun z : V₇ ↦ ((EuclideanSpace.proj (5 : Fin 7) : V₇ →L[ℝ] ℝ) *
          fun w : V₇ ↦ (Real.sqrt (1 + w.ofLp 4))⁻¹) z • stdBasis7 3) +
          fun z : V₇ ↦ (Real.sqrt (1 + z.ofLp 4))⁻¹ • stdBasis7 6) := rfl
    rw [h6_eq, h6'.fderiv]
    simp only [add_apply, neg_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      hu4, hu5, map_add, map_neg, map_smul, hc3, hc6, smul_add, smul_smul, smul_eq_mul, ← hs_def]
    change _ = if (6 : Fin 7) = 3 ∧ j = 4 then ((1 / 2 : ℝ) * s⁻¹ ^ 3) • stdBasis7 3
      else if (6 : Fin 7) = 4 ∧ j = 4 then (-(1 / 2 : ℝ) * s⁻¹ ^ 3) • stdBasis7 4
      else if (6 : Fin 7) = 5 ∧ j = 4 then (-(1 / 2 : ℝ) * s⁻¹ ^ 3) • stdBasis7 5
      else if (6 : Fin 7) = 6 ∧ j = 4 then (-(1 / 2 : ℝ) * s⁻¹ ^ 3) • stdBasis7 6
      else if (6 : Fin 7) = 6 ∧ j = 5 then (-s⁻¹ ^ 3) • stdBasis7 3
      else 0
    have hy5 : (EuclideanSpace.proj (5 : Fin 7) : V₇ →L[ℝ] ℝ) y = y.ofLp 5 := rfl
    rw [hy5]
    by_cases hj4 : j = 4
    · subst hj4
      simp only [Fin.reduceEq, false_and, ite_false, ite_true, and_self, mul_zero, add_zero]
      rw [← add_assoc, ← neg_smul, ← add_smul]
      have hc0 : -(y.ofLp 5 * (-(s ^ 2)⁻¹ * (1 / (2 * s))) * s⁻¹ * s⁻¹) +
          -(s ^ 2)⁻¹ * (1 / (2 * s)) * s⁻¹ * (s⁻¹ * y.ofLp 5) = 0 := by
        field_simp [hne]; ring
      have hc1 : -(s ^ 2)⁻¹ * (1 / (2 * s)) * s⁻¹ * s = -(1 / 2 : ℝ) * s⁻¹ ^ 3 := by
        field_simp [hne]
      rw [hc0, zero_smul, zero_add, hc1]
    · by_cases hj5 : j = 5
      · subst hj5
        simp only [Fin.reduceEq, and_false, ite_false, ite_true, and_self, mul_zero,
          zero_add, zero_mul, zero_smul, add_zero]
        rw [← neg_smul]
        congr 1
        field_simp [hne]
      · simp [hj4, hj5]

/-- Scaled integer structure constants `2 V^{3/2} ⟪[Eᵢ, Eⱼ], Eₖ⟫` of the Gibbons–Hawking frame. -/
def ghBracketZ (i j k : Fin 7) : ℤ :=
  if i = 3 ∧ j = 4 ∧ k = 3 then -1
  else if i = 4 ∧ j = 3 ∧ k = 3 then 1
  else if i = 4 ∧ j = 5 ∧ k = 5 then -1
  else if i = 5 ∧ j = 4 ∧ k = 5 then 1
  else if i = 4 ∧ j = 6 ∧ k = 6 then -1
  else if i = 6 ∧ j = 4 ∧ k = 6 then 1
  else if i = 5 ∧ j = 6 ∧ k = 3 then -2
  else if i = 6 ∧ j = 5 ∧ k = 3 then 2
  else 0

/-- Unfolding formula for `ghBracketZ`. -/
theorem ghBracketZ_def (i j k : Fin 7) :
    ghBracketZ i j k =
      if i = 3 ∧ j = 4 ∧ k = 3 then -1
      else if i = 4 ∧ j = 3 ∧ k = 3 then 1
      else if i = 4 ∧ j = 5 ∧ k = 5 then -1
      else if i = 5 ∧ j = 4 ∧ k = 5 then 1
      else if i = 4 ∧ j = 6 ∧ k = 6 then -1
      else if i = 6 ∧ j = 4 ∧ k = 6 then 1
      else if i = 5 ∧ j = 6 ∧ k = 3 then -2
      else if i = 6 ∧ j = 5 ∧ k = 3 then 2
      else 0 :=
  ghBracketZ.eq_def i j k

/-- Exact Lie-bracket structure functions of the Gibbons–Hawking orthonormal frame on `GHDomain`. -/
theorem inner_mlieBracket_ghFrame (x : GHDomain) (i j k : Fin 7) :
    inner ℝ (VectorField.mlieBracket 𝓘(ℝ, V₇) (ghFrame i) (ghFrame j) x) (ghFrame k x) =
      (1 / 2 : ℝ) * (Real.sqrt (ghPotential x))⁻¹ ^ 3 * (ghBracketZ i j k : ℝ) := by
  have hcast (a : Fin 7) (y : GHDomain) :
      tangentSpaceCastModel 𝓘(ℝ, V₇) y (ghFrame a y) =
        ghFrameCLM (GHDomain.val y) (stdBasis7 a) := by
    rw [ghFrame_def, ContinuousLinearEquiv.apply_symm_apply]
  have hdiff (a : Fin 7) :
      DifferentiableAt ℝ (fun z : V₇ ↦ ghFrameCLM z (stdBasis7 a)) (GHDomain.val x) :=
    ((contDiffAt_ghFrameCLM (ghPotential_pos x)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have hbr := mlieBracket_gh_of_ambient (contMDiff_ghFrame i) (contMDiff_ghFrame j)
    (hcast i) (hcast j) (hdiff i) (hdiff j)
  rw [gh_inner_def, hbr, hcast k, ghCoframeCLM_ghFrameCLM, map_sub,
    ghCoframeCLM_fderiv_ghFrameCLM (ghPotential_pos x) j i,
    ghCoframeCLM_fderiv_ghFrameCLM (ghPotential_pos x) i j,
    real_inner_comm, inner_stdBasis7_left_local, PiLp.sub_apply]
  set c : ℝ := (Real.sqrt (1 + (GHDomain.val x).ofLp 4))⁻¹ ^ 3
  have hc : (Real.sqrt (ghPotential x))⁻¹ ^ 3 = c := by rw [ghPotential_def]
  rw [hc]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [ghBracketZ, stdBasis7_ofLp_local] <;> ring

/-- Non-vanishing Lie bracket `[E₅, E₆] ≠ 0` of the Gibbons–Hawking frame on `GHDomain`. -/
theorem mlieBracket_ghFrame_five_six_ne_zero (x : GHDomain) :
    VectorField.mlieBracket 𝓘(ℝ, V₇) (ghFrame 5) (ghFrame 6) x ≠ 0 := by
  intro h0
  have h := inner_mlieBracket_ghFrame x 5 6 3
  rw [h0, inner_zero_left] at h
  have hpos : 0 < (Real.sqrt (ghPotential x))⁻¹ ^ 3 :=
    pow_pos (inv_pos.2 (Real.sqrt_pos.2 (ghPotential_pos x))) 3
  have hbr : (ghBracketZ 5 6 3 : ℝ) = -2 := by norm_num [ghBracketZ]
  rw [hbr] at h
  linarith

/-- Non-vanishing Lie bracket `[E₃, E₄] ≠ 0` of the Gibbons–Hawking frame on `GHDomain`. -/
theorem mlieBracket_ghFrame_three_four_ne_zero (x : GHDomain) :
    VectorField.mlieBracket 𝓘(ℝ, V₇) (ghFrame 3) (ghFrame 4) x ≠ 0 := by
  intro h0
  have h := inner_mlieBracket_ghFrame x 3 4 3
  rw [h0, inner_zero_left] at h
  have hpos : 0 < (Real.sqrt (ghPotential x))⁻¹ ^ 3 :=
    pow_pos (inv_pos.2 (Real.sqrt_pos.2 (ghPotential_pos x))) 3
  have hbr : (ghBracketZ 3 4 3 : ℝ) = -1 := by norm_num [ghBracketZ]
  rw [hbr] at h
  linarith

/-- Scaled integer Levi-Civita connection coefficients `4 V^{3/2} ⟪∇_{Eᵢ} Eₐ, Eₖ⟫` on `GHDomain`. -/
def ghOmegaZ (i a k : Fin 7) : ℤ :=
  ghBracketZ i a k - ghBracketZ i k a - ghBracketZ a k i

/-- Unfolding formula for `ghOmegaZ`. -/
theorem ghOmegaZ_def (i a k : Fin 7) :
    ghOmegaZ i a k = ghBracketZ i a k - ghBracketZ i k a - ghBracketZ a k i :=
  ghOmegaZ.eq_def i a k

/-- Exact Levi-Civita connection coefficients of the Gibbons–Hawking frame on `GHDomain`. -/
theorem inner_leviCivita_ghFrame (x : GHDomain) (i a k : Fin 7) :
    inner ℝ ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) GHDomain)
      (ghFrame a) x (ghFrame i x)) (ghFrame k x) =
      (1 / 4 : ℝ) * (Real.sqrt (ghPotential x))⁻¹ ^ 3 * (ghOmegaZ i a k : ℝ) := by
  have hk := two_inner_leviCivitaConnection_localOrthonormalFrame
    (I := 𝓘(ℝ, V₇)) (M := GHDomain) isOpen_univ (Set.mem_univ x) ghFrame
    (fun r ↦ (contMDiff_ghFrame r x).mdifferentiableAt (by simp))
    (fun y _ r s ↦ inner_ghFrame y r s) i a k
  rw [inner_mlieBracket_ghFrame, inner_mlieBracket_ghFrame, inner_mlieBracket_ghFrame] at hk
  simp only [ghOmegaZ, Int.cast_sub]
  linarith

private lemma leviCivita_ghFrame_eq_sum (x : GHDomain) (i a : Fin 7) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) GHDomain) (ghFrame a) x (ghFrame i x) =
      ∑ k : Fin 7, ((1 / 4 : ℝ) * (Real.sqrt (ghPotential x))⁻¹ ^ 3 * (ghOmegaZ i a k : ℝ)) •
        ghFrame k x := by
  have h := tangent_eq_sum_orthonormal (fun k ↦ ghFrame k x) (by simp) (inner_ghFrame x)
    ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) GHDomain) (ghFrame a) x (ghFrame i x))
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [inner_leviCivita_ghFrame]

private def ghPhiZ (a b c : Fin 7) : ℤ :=
  det3Int 0 1 2 a b c + det3Int 0 3 4 a b c + det3Int 1 3 5 a b c +
    det3Int 2 3 6 a b c - det3Int 0 5 6 a b c + det3Int 1 4 6 a b c -
    det3Int 2 4 5 a b c

private lemma ghG2Form_apply_ghFrame (x : GHDomain) (a b c : Fin 7) :
    ghG2Form.1 x ![ghFrame a x, ghFrame b x, ghFrame c x] = (ghPhiZ a b c : ℝ) := by
  rw [ghG2Form_apply_eq_comp, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have harg : (ghCoframeIso x).toLinearIsometry.toContinuousLinearMap ∘
      ![ghFrame a x, ghFrame b x, ghFrame c x] = ![stdBasis7 a, stdBasis7 b, stdBasis7 c] := by
    funext r
    fin_cases r <;> exact (ghCoframeIso x).apply_symm_apply _
  rw [harg, paperStdG2Form_eq]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    stdBasisForm_apply_three, ghPhiZ, Int.cast_add, Int.cast_sub]

private lemma ghOmegaZ_derivation_ghPhiZ (i a b c : Fin 7) :
    ∑ k : Fin 7, (ghOmegaZ i a k * ghPhiZ k b c + ghOmegaZ i b k * ghPhiZ a k c +
      ghOmegaZ i c k * ghPhiZ a b k) = 0 := by
  decide +revert

/-- The Gibbons–Hawking $G_2$ $3$-form `ghG2Form` on `GHDomain` is parallel (`∇φ = 0`). -/
theorem isParallelG2_ghG2Form : IsParallelG2 ghOrientation ghG2Form := by
  rw [isParallelG2_def]
  refine ⟨isG2Structure_ghG2Form, fun x ↦ ?_⟩
  rw [covariantDerivForm3_eq_zero_iff_orthonormalFrame (by simp) ghFrame contMDiff_ghFrame
    inner_ghFrame ghG2Form x (fun y a b c ↦ by rw [ghG2Form_apply_ghFrame, ghG2Form_apply_ghFrame])]
  intro v a b c
  dsimp only
  have hv := tangent_eq_sum_orthonormal (fun i ↦ ghFrame i x) (by simp) (inner_ghFrame x) v
  have hterm (d k : Fin 7) :
      inner ℝ ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) GHDomain) (ghFrame d) x v)
          (ghFrame k x) =
        ∑ i : Fin 7, inner ℝ v (ghFrame i x) *
          ((1 / 4 : ℝ) * (Real.sqrt (ghPotential x))⁻¹ ^ 3 * (ghOmegaZ i d k : ℝ)) := by
    conv_lhs => rw [hv]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, real_inner_smul_left, inner_leviCivita_ghFrame]
  simp_rw [hterm, ghG2Form_apply_ghFrame, Finset.sum_mul]
  have hswap (f : Fin 7 → Fin 7 → ℝ) :
      ∑ k : Fin 7, ∑ i : Fin 7, f i k = ∑ i : Fin 7, ∑ k : Fin 7, f i k :=
    Finset.sum_comm
  rw [hswap (fun i k ↦ inner ℝ v (ghFrame i x) *
      ((1 / 4 : ℝ) * (Real.sqrt (ghPotential x))⁻¹ ^ 3 * (ghOmegaZ i a k : ℝ)) *
        (ghPhiZ k b c : ℝ)),
    hswap (fun i k ↦ inner ℝ v (ghFrame i x) *
      ((1 / 4 : ℝ) * (Real.sqrt (ghPotential x))⁻¹ ^ 3 * (ghOmegaZ i b k : ℝ)) *
        (ghPhiZ a k c : ℝ)),
    hswap (fun i k ↦ inner ℝ v (ghFrame i x) *
      ((1 / 4 : ℝ) * (Real.sqrt (ghPotential x))⁻¹ ^ 3 * (ghOmegaZ i c k : ℝ)) *
        (ghPhiZ a b k : ℝ)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hz : ((∑ k : Fin 7, (ghOmegaZ i a k * ghPhiZ k b c + ghOmegaZ i b k * ghPhiZ a k c +
      ghOmegaZ i c k * ghPhiZ a b k) : ℤ) : ℝ) = 0 := by
    exact_mod_cast ghOmegaZ_derivation_ghPhiZ i a b c
  push_cast at hz
  have hfac : (∑ k : Fin 7, inner ℝ v (ghFrame i x) *
      ((1 / 4 : ℝ) * (Real.sqrt (ghPotential x))⁻¹ ^ 3 * (ghOmegaZ i a k : ℝ)) *
        (ghPhiZ k b c : ℝ)) +
      (∑ k : Fin 7, inner ℝ v (ghFrame i x) *
        ((1 / 4 : ℝ) * (Real.sqrt (ghPotential x))⁻¹ ^ 3 * (ghOmegaZ i b k : ℝ)) *
          (ghPhiZ a k c : ℝ)) +
      (∑ k : Fin 7, inner ℝ v (ghFrame i x) *
        ((1 / 4 : ℝ) * (Real.sqrt (ghPotential x))⁻¹ ^ 3 * (ghOmegaZ i c k : ℝ)) *
          (ghPhiZ a b k : ℝ)) =
      inner ℝ v (ghFrame i x) * ((1 / 4 : ℝ) * (Real.sqrt (ghPotential x))⁻¹ ^ 3) *
        ∑ k : Fin 7, ((ghOmegaZ i a k : ℝ) * (ghPhiZ k b c : ℝ) +
          (ghOmegaZ i b k : ℝ) * (ghPhiZ a k c : ℝ) +
          (ghOmegaZ i c k : ℝ) * (ghPhiZ a b k : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfac, hz, mul_zero]

/-- `ghG2Form` is a closed $G_2$-structure on `GHDomain`. -/
theorem isClosedG2Structure_ghG2Form : IsClosedG2Structure ghOrientation ghG2Form :=
  isParallelG2_implies_isClosedG2Structure isParallelG2_ghG2Form

/-- `GHDomain` is Ricci-flat (by Bonan's theorem applied to `isParallelG2_ghG2Form`). -/
theorem ricciTensor_ghDomain_eq_zero (x : GHDomain) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) GHDomain).ricciTensor x = 0 :=
  ricciTensor_eq_zero_of_isParallelG2 isParallelG2_ghG2Form x

/-- `GHDomain` has zero scalar curvature. -/
theorem scalarCurvature_ghDomain_eq_zero (x : GHDomain) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) GHDomain).scalarCurvature x = 0 :=
  scalarCurvature_eq_zero_of_isParallelG2 isParallelG2_ghG2Form x

private def ghSign6Z (i : Fin 7) : ℤ := if i = 6 then -1 else 1

private def ghDualPhiZ (a b c d : Fin 7) : ℤ :=
  -(ghSign6Z a * ghSign6Z b * ghSign6Z c * ghSign6Z d * g2QuadSign a b c d)

private lemma paperStdG2DualForm_apply_basis (a b c d : Fin 7) :
    paperStdG2DualForm ![stdBasis7 a, stdBasis7 b, stdBasis7 c, stdBasis7 d] =
      (ghDualPhiZ a b c d : ℝ) := by
  rw [paperStdG2DualForm_eq_neg_comp_flip, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  let s : Fin 7 → ℝ := fun k ↦ (ghSign6Z k : ℝ)
  have hflip (k : Fin 7) : paperFlip7.toLinearIsometry.toContinuousLinearMap (stdBasis7 k) =
      s k • stdBasis7 k := by
    change paperFlip7 (stdBasis7 k) = s k • stdBasis7 k
    rw [paperFlip7_stdBasis7]
    dsimp only [s, ghSign6Z]
    split_ifs <;> simp
  have hcomp : paperFlip7.toLinearIsometry.toContinuousLinearMap ∘
      ![stdBasis7 a, stdBasis7 b, stdBasis7 c, stdBasis7 d] =
      ![s a • stdBasis7 a, s b • stdBasis7 b, s c • stdBasis7 c, s d • stdBasis7 d] := by
    funext r; fin_cases r <;> exact hflip _
  rw [hcomp]
  have h0 : stdG2DualForm ![s a • stdBasis7 a, s b • stdBasis7 b, s c • stdBasis7 c,
      s d • stdBasis7 d] = s a * stdG2DualForm ![stdBasis7 a, s b • stdBasis7 b,
      s c • stdBasis7 c, s d • stdBasis7 d] :=
    stdG2DualForm.toAlternatingMap.map_vecCons_smul _ _ _
  have h1 : stdG2DualForm ![stdBasis7 a, s b • stdBasis7 b, s c • stdBasis7 c, s d • stdBasis7 d] =
      s b * stdG2DualForm ![stdBasis7 a, stdBasis7 b, s c • stdBasis7 c, s d • stdBasis7 d] := by
    have hu := stdG2DualForm.map_update_smul
      ![stdBasis7 a, stdBasis7 b, s c • stdBasis7 c, s d • stdBasis7 d] 1 (s b) (stdBasis7 b)
    have hL : Function.update ![stdBasis7 a, stdBasis7 b, s c • stdBasis7 c, s d • stdBasis7 d] 1
        (s b • stdBasis7 b) = ![stdBasis7 a, s b • stdBasis7 b, s c • stdBasis7 c,
          s d • stdBasis7 d] := by funext r; fin_cases r <;> rfl
    have hR : Function.update ![stdBasis7 a, stdBasis7 b, s c • stdBasis7 c, s d • stdBasis7 d] 1
        (stdBasis7 b) = ![stdBasis7 a, stdBasis7 b, s c • stdBasis7 c, s d • stdBasis7 d] := by
      funext r; fin_cases r <;> rfl
    rw [hL, hR, smul_eq_mul] at hu; exact hu
  have h2 : stdG2DualForm ![stdBasis7 a, stdBasis7 b, s c • stdBasis7 c, s d • stdBasis7 d] =
      s c * stdG2DualForm ![stdBasis7 a, stdBasis7 b, stdBasis7 c, s d • stdBasis7 d] := by
    have hu := stdG2DualForm.map_update_smul
      ![stdBasis7 a, stdBasis7 b, stdBasis7 c, s d • stdBasis7 d] 2 (s c) (stdBasis7 c)
    have hL : Function.update ![stdBasis7 a, stdBasis7 b, stdBasis7 c, s d • stdBasis7 d] 2
        (s c • stdBasis7 c) = ![stdBasis7 a, stdBasis7 b, s c • stdBasis7 c,
          s d • stdBasis7 d] := by funext r; fin_cases r <;> rfl
    have hR : Function.update ![stdBasis7 a, stdBasis7 b, stdBasis7 c, s d • stdBasis7 d] 2
        (stdBasis7 c) = ![stdBasis7 a, stdBasis7 b, stdBasis7 c, s d • stdBasis7 d] := by
      funext r; fin_cases r <;> rfl
    rw [hL, hR, smul_eq_mul] at hu; exact hu
  have h3 : stdG2DualForm ![stdBasis7 a, stdBasis7 b, stdBasis7 c, s d • stdBasis7 d] =
      s d * stdG2DualForm ![stdBasis7 a, stdBasis7 b, stdBasis7 c, stdBasis7 d] := by
    have hu := stdG2DualForm.map_update_smul
      ![stdBasis7 a, stdBasis7 b, stdBasis7 c, stdBasis7 d] 3 (s d) (stdBasis7 d)
    have hL : Function.update ![stdBasis7 a, stdBasis7 b, stdBasis7 c, stdBasis7 d] 3
        (s d • stdBasis7 d) = ![stdBasis7 a, stdBasis7 b, stdBasis7 c, s d • stdBasis7 d] := by
      funext r; fin_cases r <;> rfl
    have hR : Function.update ![stdBasis7 a, stdBasis7 b, stdBasis7 c, stdBasis7 d] 3
        (stdBasis7 d) = ![stdBasis7 a, stdBasis7 b, stdBasis7 c, stdBasis7 d] := by
      funext r; fin_cases r <;> rfl
    rw [hL, hR, smul_eq_mul] at hu; exact hu
  rw [h0, h1, h2, h3, stdG2DualForm_apply_basis]
  simp only [ghDualPhiZ, s, Int.cast_neg, Int.cast_mul]
  ring

private lemma ghDual_extDeriv_int_zero (a₀ a₁ a₂ a₃ a₄ : Fin 7)
    (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h34 : a₃ < a₄) :
    let a : Fin 5 → Fin 7 := ![a₀, a₁, a₂, a₃, a₄]
    ∑ i : Fin 4, ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + j.val) *
      ∑ m : Fin 7, ghBracketZ (a i.castSucc) (a j.succ) m *
        ghDualPhiZ m ((j.removeNth (i.castSucc.removeNth a)) 0)
          ((j.removeNth (i.castSucc.removeNth a)) 1)
          ((j.removeNth (i.castSucc.removeNth a)) 2) = 0 := by
  decide +revert

/-- `ghG2Form` is a torsion-free $G_2$-structure (`dφ = 0` and `d(⋆φ) = 0`) on `GHDomain`. -/
theorem isTorsionFreeG2_ghG2Form : IsTorsionFreeG2 ghOrientation ghG2Form := by
  rw [isTorsionFreeG2_def]
  refine ⟨isG2Structure_ghG2Form,
    ((isClosedG2Structure_def ghOrientation ghG2Form).1 isClosedG2Structure_ghG2Form).2, ?_⟩
  let ψ := SmoothForm.hodgeStar ghOrientation (by norm_num : 3 + 4 = 7) ghG2Form
  have hψ_comp (y : GHDomain) :
      ψ.1 y = paperStdG2DualForm.compContinuousLinearMap
        (ghCoframeIso y).toLinearIsometry.toContinuousLinearMap := by
    let _ := ghOrientation.fact_finrank_tangentSpace y
    rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, ghG2Form_apply_eq_comp,
      formHodgeStar_compLinearIsometryEquiv (ghOrientation.orientationAt y) stdOrientation7
        (ghCoframeIso y) (ghCoframeIso_map_orientation y)
        (by rw [ghOrientation.finrank_tangentSpace_eq]; norm_num)
        (by simp : 3 + 4 = finrank ℝ V₇), paperStdG2DualForm_def]
  have hψ_frame (y : GHDomain) (f : Fin 4 → Fin 7) :
      ψ.1 y (fun r ↦ ghFrame (f r) y) = (ghDualPhiZ (f 0) (f 1) (f 2) (f 3) : ℝ) := by
    rw [hψ_comp, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have harg : (ghCoframeIso y).toLinearIsometry.toContinuousLinearMap ∘
        (fun r ↦ ghFrame (f r) y) = ![stdBasis7 (f 0), stdBasis7 (f 1), stdBasis7 (f 2),
          stdBasis7 (f 3)] := by
      funext r; fin_cases r <;> exact (ghCoframeIso y).apply_symm_apply _
    rw [harg, paperStdG2DualForm_apply_basis]
  apply Subtype.ext; funext x
  rw [mextDerivₗ_apply]
  let b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, V₇) x) :=
    stdBasis7.map (ghCoframeIso x).symm
  apply (alternatingFormEquiv (TangentSpace 𝓘(ℝ, V₇) x) 5).symm.injective
  refine InnerProductSpace.ext_inner_right_basis (b.toBasis.exteriorPower 5) fun s ↦ ?_
  have hs : b.toBasis.exteriorPower 5 s =
      ιMulti ℝ 5 (b ∘ powersetCard.ofFinEmbEquiv.symm s) := by
    rw [basis_apply, ιMulti_family, OrthonormalBasis.coe_toBasis]
  rw [hs, inner_alternatingFormEquiv_symm_ιMulti, inner_alternatingFormEquiv_symm_ιMulti]
  change mextDeriv ψ.1 x (b ∘ powersetCard.ofFinEmbEquiv.symm s) = 0
  let aEmb : Fin 5 ↪o Fin 7 := powersetCard.ofFinEmbEquiv.symm s
  let a : Fin 5 → Fin 7 := aEmb
  have hba : (b ∘ powersetCard.ofFinEmbEquiv.symm s) = fun r : Fin 5 ↦ ghFrame (a r) x :=
    funext fun _ ↦ rfl
  rw [hba, SmoothForm.mextDeriv_apply_vectorField (n := 3) (φ := ψ)
    (V := fun r y ↦ ghFrame (a r) y) (fun r ↦ (contMDiff_ghFrame (a r) x).mdifferentiableAt
      (by simp))]
  have hd0 : (∑ i : Fin 5, (-1 : ℤ) ^ i.val •
      mvfderiv 𝓘(ℝ, V₇) (fun y ↦ ψ.1 y (i.removeNth (fun r ↦ ghFrame (a r) y))) x
        (ghFrame (a i) x)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hconst : (fun y ↦ ψ.1 y (i.removeNth (fun r ↦ ghFrame (a r) y))) =
        fun _ ↦ (ghDualPhiZ ((i.removeNth a) 0) ((i.removeNth a) 1) ((i.removeNth a) 2)
          ((i.removeNth a) 3) : ℝ) := by
      funext y
      have hr : i.removeNth (fun r ↦ ghFrame (a r) y) =
          fun r ↦ ghFrame ((i.removeNth a) r) y := funext fun r ↦ by
        simp [Fin.removeNth]
      rw [hr, hψ_frame]
    rw [hconst, mvfderiv_const, zero_apply, smul_zero]
  rw [hd0, zero_sub, neg_eq_zero]
  have hbr_term (i : Fin 4) (j : Fin 4) :
      ψ.1 x (Matrix.vecCons (VectorField.mlieBracket 𝓘(ℝ, V₇) (ghFrame (a i.castSucc))
        (ghFrame (a j.succ)) x) (j.removeNth (i.castSucc.removeNth (fun r ↦ ghFrame (a r) x)))) =
        (1 / 2 : ℝ) * (Real.sqrt (ghPotential x))⁻¹ ^ 3 *
          ∑ m : Fin 7, (ghBracketZ (a i.castSucc) (a j.succ) m : ℝ) *
            (ghDualPhiZ m ((j.removeNth (i.castSucc.removeNth a)) 0)
              ((j.removeNth (i.castSucc.removeNth a)) 1)
              ((j.removeNth (i.castSucc.removeNth a)) 2) : ℝ) := by
    let tail := j.removeNth (i.castSucc.removeNth (fun r ↦ ghFrame (a r) x))
    have hexp := tangent_eq_sum_orthonormal (fun m ↦ ghFrame m x) (by simp) (inner_ghFrame x)
      (VectorField.mlieBracket 𝓘(ℝ, V₇) (ghFrame (a i.castSucc)) (ghFrame (a j.succ)) x)
    conv_lhs => rw [hexp]
    change (ψ.1 x).toAlternatingMap (Matrix.vecCons _ tail) = _
    have hup (w : TangentSpace 𝓘(ℝ, V₇) x) :
        Matrix.vecCons w tail = Function.update (Matrix.vecCons (ghFrame 0 x) tail) 0 w := by
      funext r; cases r using Fin.cases with | zero => rfl | succ _ => rfl
    rw [hup, (ψ.1 x).toAlternatingMap.map_update_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [(ψ.1 x).toAlternatingMap.map_update_smul, ← hup, smul_eq_mul, inner_mlieBracket_ghFrame]
    have hvec : Matrix.vecCons (ghFrame m x) tail =
        fun r ↦ ghFrame (Matrix.vecCons m (j.removeNth (i.castSucc.removeNth a)) r) x := by
      funext r; cases r using Fin.cases with
      | zero => rfl
      | succ r' => simp [tail, Fin.removeNth]
    change _ * ψ.1 x (Matrix.vecCons (ghFrame m x) tail) = _
    rw [hvec, hψ_frame]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  simp_rw [hbr_term, zsmul_eq_mul]
  have hpull : (∑ i : Fin 4, ∑ j ∈ Finset.Ici i,
      (((-1 : ℤ) ^ (i.val + j.val) : ℤ) : ℝ) * ((1 / 2 : ℝ) * (Real.sqrt (ghPotential x))⁻¹ ^ 3 *
        ∑ m : Fin 7, (ghBracketZ (a i.castSucc) (a j.succ) m : ℝ) *
          (ghDualPhiZ m ((j.removeNth (i.castSucc.removeNth a)) 0)
            ((j.removeNth (i.castSucc.removeNth a)) 1)
            ((j.removeNth (i.castSucc.removeNth a)) 2) : ℝ))) =
      (1 / 2 : ℝ) * (Real.sqrt (ghPotential x))⁻¹ ^ 3 *
        ((∑ i : Fin 4, ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + j.val) *
          ∑ m : Fin 7, ghBracketZ (a i.castSucc) (a j.succ) m *
            ghDualPhiZ m ((j.removeNth (i.castSucc.removeNth a)) 0)
              ((j.removeNth (i.castSucc.removeNth a)) 1)
              ((j.removeNth (i.castSucc.removeNth a)) 2) : ℤ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hpull]
  have ha_eq : a = ![a 0, a 1, a 2, a 3, a 4] := by
    funext r; fin_cases r <;> rfl
  have hz : ((∑ i : Fin 4, ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + j.val) *
      ∑ m : Fin 7, ghBracketZ (a i.castSucc) (a j.succ) m *
        ghDualPhiZ m ((j.removeNth (i.castSucc.removeNth a)) 0)
          ((j.removeNth (i.castSucc.removeNth a)) 1)
          ((j.removeNth (i.castSucc.removeNth a)) 2) : ℤ) : ℝ) = 0 := by
    have hmono := aEmb.strictMono
    rw [ha_eq]
    exact_mod_cast ghDual_extDeriv_int_zero (a 0) (a 1) (a 2) (a 3) (a 4)
      (hmono (by decide)) (hmono (by decide)) (hmono (by decide)) (hmono (by decide))
  rw [hz, mul_zero]

/-- Explicit non-zero Riemann curvature component on `GHDomain`:
`⟪R(E₃, E₄) E₃, E₄⟫ = V(x)⁻³`, equalling `1 ≠ 0` at `0 : GHDomain`. -/
theorem inner_curvatureTensor_ghFrame_three_four (x : GHDomain) :
    inner ℝ ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) GHDomain).curvatureTensor x
      (ghFrame 3 x) (ghFrame 4 x) (ghFrame 3 x)) (ghFrame 4 x) = (ghPotential x)⁻¹ ^ 3 := by
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) GHDomain
  let _ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := inferInstance
  let f : GHDomain → ℝ := fun y ↦ (1 / 2 : ℝ) * (Real.sqrt (ghPotential y))⁻¹ ^ 3
  have hf_md : MDifferentiableAt 𝓘(ℝ, V₇) 𝓘(ℝ) f x := by
    have h1 : ContMDiffAt 𝓘(ℝ, V₇) 𝓘(ℝ) ∞ f x :=
      contMDiffAt_const.mul ((((contDiffAt_sqrt_one_add_coord4 (ghPotential_pos x)).inv
        (Real.sqrt_pos.2 (ghPotential_pos x)).ne').pow 3).contMDiffAt.comp x
        (contMDiff_ghDomain_val x))
    exact h1.mdifferentiableAt (by simp)
  have h43 : (fun y ↦ cov (ghFrame 3) y (ghFrame 4 y)) = 0 := by
    funext y
    rw [leviCivita_ghFrame_eq_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hz : ghOmegaZ 4 3 k = 0 := by revert k; decide
    simp [hz]
  have h33 : (fun y ↦ cov (ghFrame 3) y (ghFrame 3 y)) = f • ghFrame 4 := by
    funext y
    rw [leviCivita_ghFrame_eq_sum, Finset.sum_eq_single 4]
    · have h2 : (ghOmegaZ 3 3 4 : ℝ) = 2 := by norm_num [ghOmegaZ, ghBracketZ]
      rw [h2]; change _ = f y • ghFrame 4 y; simp only [f]; congr 1; ring
    · intro k _ hk
      have hz : ghOmegaZ 3 3 k = 0 := by revert k hk; decide
      simp [hz]
    · intro h4; exact (h4 (Finset.mem_univ 4)).elim
  have h44 : cov (ghFrame 4) x (ghFrame 4 x) = 0 := by
    rw [leviCivita_ghFrame_eq_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hz : ghOmegaZ 4 4 k = 0 := by revert k; decide
    simp [hz]
  have hbr34 : VectorField.mlieBracket 𝓘(ℝ, V₇) (ghFrame 3) (ghFrame 4) x =
      (-f x) • ghFrame 3 x := by
    have hexp := tangent_eq_sum_orthonormal (fun k ↦ ghFrame k x) (by simp) (inner_ghFrame x)
      (VectorField.mlieBracket 𝓘(ℝ, V₇) (ghFrame 3) (ghFrame 4) x)
    rw [hexp, Finset.sum_eq_single 3]
    · rw [inner_mlieBracket_ghFrame]
      have h1 : (ghBracketZ 3 4 3 : ℝ) = -1 := by norm_num [ghBracketZ]
      rw [h1]; simp only [f]; congr 1; ring
    · intro k _ hk
      rw [inner_mlieBracket_ghFrame]
      have hz : ghBracketZ 3 4 k = 0 := by revert k hk; decide
      simp [hz]
    · intro h3; exact (h3 (Finset.mem_univ 3)).elim
  have hcurv := cov.curvatureTensor_apply x (contMDiff_ghFrame 3) (contMDiff_ghFrame 4)
    (contMDiff_ghFrame 3)
  rw [cov.curvatureOperator_apply, h43, h33, hbr34,
    (cov.isCovariantDerivativeOn (s := Set.univ)).leibniz
      ((contMDiff_ghFrame 4 x).mdifferentiableAt (by simp)) hf_md] at hcurv
  have hzero : cov (0 : Π y : GHDomain, TangentSpace 𝓘(ℝ, V₇) y) x (ghFrame 3 x) = 0 := by
    have hz := congrArg (fun L ↦ L (ghFrame 3 x))
      ((cov.isCovariantDerivativeOn (s := Set.univ)).leibniz
        ((contMDiff_ghFrame 4 x).mdifferentiableAt (by simp))
        (mdifferentiableAt_const (c := (0 : ℝ))))
    have h0eq : (fun _ : GHDomain ↦ (0 : ℝ)) • ghFrame 4 = 0 := by funext y; simp
    rw [h0eq] at hz
    simp only [mvfderiv_const, ContinuousLinearMap.smulRight_apply, zero_apply, zero_smul,
      zero_add] at hz
    exact hz
  have hdf : mvfderiv 𝓘(ℝ, V₇) f x (ghFrame 4 x) = -(3 / 4 : ℝ) * (ghPotential x)⁻¹ ^ 3 := by
    let g : V₇ → ℝ := fun z ↦ (1 / 2 : ℝ) * (Real.sqrt (1 + z.ofLp 4))⁻¹ ^ 3
    have hfg : f = g ∘ GHDomain.val := by funext y; simp [f, g, ghPotential_def]
    set s := Real.sqrt (1 + (GHDomain.val x).ofLp 4)
    have hpos : 0 < 1 + (GHDomain.val x).ofLp 4 := ghPotential_pos x
    have hs_pos : 0 < s := Real.sqrt_pos.2 hpos
    have hsq : s ^ 2 = ghPotential x := by rw [ghPotential_def]; exact Real.sq_sqrt hpos.le
    have hg_deriv : HasFDerivAt g
        (((1 / 2 : ℝ) * (3 * (s⁻¹) ^ 2) * (-((s ^ 2)⁻¹ * (1 / (2 * s))))) •
          (EuclideanSpace.proj (4 : Fin 7) : V₇ →L[ℝ] ℝ)) (GHDomain.val x) := by
      have hp := (hasDerivAt_pow 3 (s⁻¹)).comp_hasFDerivAt (GHDomain.val x)
        (hasFDerivAt_ghSqrtInv hpos)
      simpa [g, smul_smul, mul_assoc] using hp.const_mul (1 / 2 : ℝ)
    rw [hfg, TauCeti.mvfderiv_comp_apply_of_differentiableAt hg_deriv.differentiableAt
      ((contMDiff_ghDomain_val x).mdifferentiableAt (by simp)), hg_deriv.fderiv,
      mvfderiv_ghDomain_val_apply, ghFrame_def, ContinuousLinearEquiv.apply_symm_apply]
    have h4 : (EuclideanSpace.proj (4 : Fin 7) : V₇ →L[ℝ] ℝ)
        (ghFrameCLM (GHDomain.val x) (stdBasis7 4)) = s⁻¹ := by
      change (ghFrameCLM (GHDomain.val x) (stdBasis7 4)).ofLp 4 = s⁻¹
      simp [ghFrameCLM, basisMat7_apply_ofLp, stdBasis7_ofLp_local, s]
    simp only [smul_apply, h4, smul_eq_mul]
    rw [← hsq]
    have hne : s ≠ 0 := hs_pos.ne'
    field_simp [hne]
    ring
  have h33x : cov (ghFrame 3) x (ghFrame 3 x) = f x • ghFrame 4 x := congrFun h33 x
  rw [hcurv, hzero, zero_sub, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, h44, smul_zero, zero_add, hdf, map_smul, h33x,
    smul_smul, inner_sub_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
    inner_ghFrame]
  simp only [ite_true, mul_one, f]
  have hpos : 0 < ghPotential x := ghPotential_pos x
  set r := Real.sqrt (ghPotential x)
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : ghPotential x = r ^ 2 := (Real.sq_sqrt hpos.le).symm
  rw [hsq]
  field_simp [hr_ne]
  ring

/-- At `0 : GHDomain`, `⟪R(E₃, E₄) E₃, E₄⟫ = 1 ≠ 0`, proving `GHDomain` is a genuinely curved
(non-flat) parallel $G_2$-manifold. -/
theorem inner_curvatureTensor_ghFrame_three_four_zero :
    inner ℝ ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) GHDomain).curvatureTensor
      (0 : GHDomain) (ghFrame 3 0) (ghFrame 4 0) (ghFrame 3 0)) (ghFrame 4 0) = 1 := by
  rw [inner_curvatureTensor_ghFrame_three_four]
  simp

/-- The Levi-Civita curvature tensor of `GHDomain` is nonzero at `0 : GHDomain`. -/
theorem curvatureTensor_ghDomain_ne_zero :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) GHDomain).curvatureTensor (0 : GHDomain) ≠
      0 := by
  intro h0
  have h1 := inner_curvatureTensor_ghFrame_three_four_zero
  rw [h0] at h1
  simp at h1

end GibbonsHawkingG2

end Papers.arxiv_2102_05578
end
end

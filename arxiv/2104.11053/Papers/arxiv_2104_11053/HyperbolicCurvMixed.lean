module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, Veselina Tavkova, "Almost
   paracontact almost paracomplex Riemannian manifolds as extensions of 2-dimensional
   space-forms", arXiv:2104.11053, https://arxiv.org/abs/2104.11053. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11053.HyperbolicExtension

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Smoothness of `θ'♯` and Mixed Curvature Identities on `𝒮(𝒩)` (Section 3)

This module establishes smoothness of the base Lee vector field `θ'♯` (`contMDiff_leeSharp`) and
derives the complete `(1, 3)`- and `(0, 4)`-curvature tensor formulas (`\eqref{S-Rxyz}` and
`\eqref{S-Rxyzw}`) on the 3-dimensional hyperbolic extension `(𝒮(𝒩), φ, ξ, η, g)` over a
2-dimensional almost paracomplex Riemannian space-form `(𝒩, P, h)` of pointwise sectional
curvature `k' : N → ℝ`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2104_11053

section HyperbolicCurv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-! ### Smoothness of the Base Lee Vector Field `θ'♯` -/

omit [T2Space N] in
/-- In a chart domain around `α : N`, the Lee form `θ'(w)` contracts `∇' P` against the dual and
local chart frames: `θ'(w) = ∑ i, ⟪(∇'_{e^i} P) e_i, w⟫`. -/
private theorem leeFormTheta_eq_sum_chartDualFrame (Q : AlmostParacomplexMetricStructure J N)
    (α : N) {y : N} (hy : y ∈ (chartAt G α).source) (w : TangentSpace J y) :
    let _ : IsManifold J 1 N := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    Q.leeFormTheta y w =
      ∑ i, inner ℝ (Q.covDerivPOp y (Riemannian.Tensor.chartDualFrame (I := J) α i y)
        (Riemannian.Tensor.chartLocalFrame (I := J) α i y)) w := by
  let _ : IsManifold J 1 N := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace J y)
  let e := fun i ↦ Riemannian.Tensor.chartLocalFrame (I := J) α i y
  let d := fun i ↦ Riemannian.Tensor.chartDualFrame (I := J) α i y
  change ∑ k, inner ℝ (Q.covDerivPOp y (b₀ k) (b₀ k)) w =
    ∑ i, inner ℝ (Q.covDerivPOp y (d i) (e i)) w
  have expand_b0 : ∀ k, Q.covDerivPOp y (b₀ k) (b₀ k) =
      ∑ i, ∑ l, (inner ℝ (e i) (b₀ k) * inner ℝ (d l) (b₀ k)) •
        Q.covDerivPOp y (d i) (e l) := by
    intro k
    have h1 := (Riemannian.Tensor.sum_inner_chartDualFrame_smul (I := J) α hy (b₀ k)).2.symm
    have h2 := (Riemannian.Tensor.sum_inner_chartDualFrame_smul (I := J) α hy (b₀ k)).1.symm
    rw [congrArg₂ (Q.covDerivPOp y) h1 h2, Q.covDerivPOp_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Q.covDerivPOp_smul_left, Q.covDerivPOp_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Q.covDerivPOp_smul_right, smul_smul]
  simp_rw [expand_b0, sum_inner, real_inner_smul_left]
  calc ∑ k, ∑ i, ∑ l,
        inner ℝ (e i) (b₀ k) * inner ℝ (d l) (b₀ k) *
          inner ℝ (Q.covDerivPOp y (d i) (e l)) w
      = ∑ i, ∑ l,
          (∑ k, inner ℝ (e i) (b₀ k) * inner ℝ (b₀ k) (d l)) *
            inner ℝ (Q.covDerivPOp y (d i) (e l)) w := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_comm (d l) (b₀ k)]
    _ = ∑ i, ∑ l,
          (if l = i then (1 : ℝ) else 0) * inner ℝ (Q.covDerivPOp y (d i) (e l)) w := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [b₀.sum_inner_mul_inner (e i) (d l), real_inner_comm (d l) (e i)]
        congr 1
        exact Riemannian.Tensor.inner_chartDualFrame (I := J) α hy l i
    _ = ∑ i, inner ℝ (Q.covDerivPOp y (d i) (e i)) w := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp

/-- The metric-dual Lee vector field `θ'♯` on `(𝒩, P, h)` is smooth (`C^∞`). -/
theorem contMDiff_leeSharp (Q : AlmostParacomplexMetricStructure J N) :
    ContMDiff J J.tangent ∞ (T% (leeSharp Q)) := by
  let _ : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  let _ : IsManifold J 1 N := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hHom := CovariantDerivative.contMDiff_hom
    (leviCivitaConnection J N) (leviCivitaConnection J N) Q.contMDiff_PCont
  obtain ⟨gN, hgN, hgN_eq⟩ :=
    (inferInstance : IsContMDiffRiemannianBundle J ∞ F
      (fun y : N ↦ TangentSpace J y)).exists_contMDiff
  intro α
  have hα_base : α ∈ (trivializationAt F (TangentSpace J) α).baseSet :=
    mem_baseSet_trivializationAt F (TangentSpace J) α
  have hU_base : (trivializationAt F (TangentSpace J) α).baseSet ∈ 𝓝 α :=
    (trivializationAt F (TangentSpace J) α).open_baseSet.mem_nhds hα_base
  have hU_chart : (chartAt G α).source ∈ 𝓝 α :=
    (chartAt G α).open_source.mem_nhds (mem_chart_source G α)
  have hd_at : ∀ i, ContMDiffAt J J.tangent ∞
      (T% (fun y ↦ Riemannian.Tensor.chartDualFrame (I := J) α i y)) α :=
    fun i ↦ Riemannian.Tensor.contMDiffAt_chartDualFrame (I := J) (n := ∞) α hα_base i
  have he_at : ∀ i, ContMDiffAt J J.tangent ∞
      (T% (fun y ↦ Riemannian.Tensor.chartLocalFrame (I := J) α i y)) α :=
    fun i ↦ (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := J) (n := ∞) α i).contMDiffAt
      hU_base
  have hcov_at : ∀ i, ContMDiffAt J J.tangent ∞
      (T% (fun y ↦ Q.covDerivPOp y (Riemannian.Tensor.chartDualFrame (I := J) α i y)
        (Riemannian.Tensor.chartLocalFrame (I := J) α i y))) α :=
    fun i ↦ ((hHom.contMDiffAt (x := α)).clm_bundle_apply (hd_at i)).clm_bundle_apply (he_at i)
  have hcoeff_at : ∀ j, ContMDiffAt J 𝓘(ℝ) ∞
      (fun y ↦ ∑ i, inner ℝ (Q.covDerivPOp y (Riemannian.Tensor.chartDualFrame (I := J) α i y)
        (Riemannian.Tensor.chartLocalFrame (I := J) α i y))
        (Riemannian.Tensor.chartLocalFrame (I := J) α j y)) α := by
    intro j
    refine ContMDiffAt.sum fun i _ ↦ ?_
    have h1 := ((hgN α).clm_bundle_apply (F₁ := F) (F₂ := F →L[ℝ] ℝ) (hcov_at i)).clm_bundle_apply
      (F₁ := F) (F₂ := ℝ) (E₂ := Bundle.Trivial N ℝ) (he_at j)
    have h2 := ((contMDiffAt_totalSpace_iff (F := ℝ) (E := Bundle.Trivial N ℝ)).1 h1).2
    simpa [funext fun y ↦ (hgN_eq y _ _).symm] using h2
  have hloc_at : ContMDiffAt J J.tangent ∞
      (T% (fun y ↦ ∑ j,
        (∑ i, inner ℝ (Q.covDerivPOp y (Riemannian.Tensor.chartDualFrame (I := J) α i y)
          (Riemannian.Tensor.chartLocalFrame (I := J) α i y))
          (Riemannian.Tensor.chartLocalFrame (I := J) α j y)) •
          Riemannian.Tensor.chartDualFrame (I := J) α j y)) α :=
    ContMDiffAt.sum_section fun j _ ↦ (hcoeff_at j).smul_section (hd_at j)
  refine hloc_at.congr_of_eventuallyEq ?_
  filter_upwards [hU_chart] with y hy
  apply congrArg (TotalSpace.mk' F y)
  have hsum := (Riemannian.Tensor.sum_inner_chartDualFrame_smul (I := J) α hy (leeSharp Q y)).2
  rw [← hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (leeSharp Q y), inner_leeSharp,
    leeFormTheta_eq_sum_chartDualFrame Q α hy]

/-- Smoothness of `P θ'♯` on `(𝒩, P, h)`. -/
theorem contMDiff_P_leeSharp (Q : AlmostParacomplexMetricStructure J N) :
    ContMDiff J J.tangent ∞ (T% (fun y ↦ Q.P y (leeSharp Q y))) :=
  Q.contMDiff_P_apply (contMDiff_leeSharp Q)

/-! ### Horizontal Projection of `θ♯` and Directional Derivatives on `𝒮(𝒩)` -/

/-- Horizontal projection `θ♯|_ℋ` of the 3D Lee vector `θ♯` on `𝒮(𝒩)` (`\eqref{ta-ta'}`). -/
@[expose] def hypLeeSharpHor (Q : AlmostParacomplexMetricStructure J N) (p : HypManifold Q) :
    TangentSpace (𝓘(ℝ).prod J) p :=
  ofHyp p (0, (toHyp (leeSharp3 Q p)).2)

theorem hypLeeSharpHor_def (Q : AlmostParacomplexMetricStructure J N) (p : HypManifold Q) :
    hypLeeSharpHor Q p = ofHyp p (0, (toHyp (leeSharp3 Q p)).2) := rfl

theorem hypLeeSharpHor_eq (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : HypManifold Q) :
    hypLeeSharpHor Q p =
      Real.cosh (2 * tCoord p.ofWithMetric.1) • hypHorLift (leeSharp Q) p -
        Real.sinh (2 * tCoord p.ofWithMetric.1) •
          hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p := by
  rw [hypLeeSharpHor_def, hyp_leeSharp3_hor_eq]
  apply hyp_ext_tan <;> simp

theorem inner_hypLeeSharpHor_hor (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : HypManifold Q)
    (z' : TangentSpace J p.ofWithMetric.2) :
    inner ℝ (hypLeeSharpHor Q p) (ofHyp p (0, z')) = Q.leeFormTheta p.ofWithMetric.2 z' := by
  rw [hypLeeSharpHor_def, hyp_leeSharp3_hor_eq]
  exact hyp_leeSharp_hor_inner Q p z'

omit [T2Space N] in
theorem contMDiff_leviCivita_apply_hyp {X Y : Π y : N, TangentSpace J y}
    (hX : ContMDiff J J.tangent ∞ (T% X)) (hY : ContMDiff J J.tangent ∞ (T% Y)) :
    ContMDiff J J.tangent ∞ (T% (fun y : N ↦ leviCivitaConnection J N Y y (X y))) :=
  fun y ↦ (((TauCeti.contMDiff_hom_bundle_iff (fun z : N ↦ leviCivitaConnection J N Y z)).1
    (contMDiffOn_univ.mp ((ContMDiffCovariantDerivative.contMDiff
      (cov := leviCivitaConnection J N) (k := ∞)).contMDiff
      (by simpa using hY.contMDiffOn)))) (X y)).comp y (hX y)

theorem contMDiff_sinhHalf_hyp {Q : AlmostParacomplexMetricStructure J N} :
    ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ) ∞
      (fun q : HypManifold Q ↦ (1 / 2 : ℝ) * Real.sinh (2 * tCoord q.ofWithMetric.1)) :=
  contMDiff_const.mul (Real.contDiff_sinh.contMDiff.comp
    (contMDiff_const.mul ((contMDiff_tCoord.comp contMDiff_fst).comp
      TauCeti.WithMetric.contMDiff_ofWithMetric)))

private theorem mvfderiv_tCoord_hyp_apply {Q : AlmostParacomplexMetricStructure J N}
    (p : HypManifold Q) (v : TangentSpace (𝓘(ℝ).prod J) p) :
    mvfderiv (𝓘(ℝ).prod J) (fun q : HypManifold Q ↦ tCoord q.ofWithMetric.1) p v =
      (toHyp v).1 := by
  change mvfderiv (𝓘(ℝ).prod J) ((tCoord ∘ Prod.fst) ∘ TauCeti.WithMetric.ofWithMetric) p v = _
  have h1 := TauCeti.mvfderiv_comp_fst_apply (I := 𝓘(ℝ)) (J := J) tCoord p.ofWithMetric
    (mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p v)
  have h2 := mvfderiv_tCoord_apply p.ofWithMetric.1
    ((mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p v).1)
  rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
  exact (h1.trans h2).trans (congrArg (toRealTan ∘ Prod.fst)
    (TauCeti.Manifold.tangentSpaceProdEquiv_apply p.ofWithMetric _).symm)

theorem mvfderiv_sinhHalf_hyp_apply {Q : AlmostParacomplexMetricStructure J N}
    (p : HypManifold Q) (v : TangentSpace (𝓘(ℝ).prod J) p) :
    mvfderiv (𝓘(ℝ).prod J)
        (fun q : HypManifold Q ↦ (1 / 2 : ℝ) * Real.sinh (2 * tCoord q.ofWithMetric.1)) p v =
      Real.cosh (2 * tCoord p.ofWithMetric.1) * (toHyp v).1 := by
  have hreal := (((Real.hasDerivAt_sinh (2 * tCoord p.ofWithMetric.1)).comp
    (tCoord p.ofWithMetric.1) ((hasDerivAt_id (tCoord p.ofWithMetric.1)).const_mul
      (2 : ℝ))).const_mul (1 / 2 : ℝ))
  have ht : ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ) ∞ (fun q : HypManifold Q ↦ tCoord q.ofWithMetric.1) :=
    (contMDiff_tCoord.comp contMDiff_fst).comp TauCeti.WithMetric.contMDiff_ofWithMetric
  have hd := hreal.hasFDerivAt.hasMFDerivAt.comp p (ht.mdifferentiableAt (by simp)).hasMFDerivAt
  have h := DFunLike.congr_fun hd.mfderiv v
  change mvfderiv (𝓘(ℝ).prod J)
      (fun q : HypManifold Q ↦ (1 / 2 : ℝ) * Real.sinh (2 * tCoord q.ofWithMetric.1)) p v =
    (ContinuousLinearMap.toSpanSingleton ℝ
      ((1 / 2 : ℝ) * (Real.cosh (2 * tCoord p.ofWithMetric.1) * (2 * 1))))
      (mvfderiv (𝓘(ℝ).prod J) (fun q : HypManifold Q ↦ tCoord q.ofWithMetric.1) p v) at h
  rw [h, mvfderiv_tCoord_hyp_apply, ContinuousLinearMap.toSpanSingleton_apply]
  ring

theorem mdifferentiableAt_hypHorInner {Q : AlmostParacomplexMetricStructure J N}
    {A' B' : Π y : N, TangentSpace J y}
    (hA' : ContMDiff J J.tangent ∞ (T% A')) (hB' : ContMDiff J J.tangent ∞ (T% B'))
    (p : HypManifold Q) :
    MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ)
      (fun q : HypManifold Q ↦ inner ℝ (hypHorLift A' q) (hypHorLift B' q)) p :=
  TauCeti.Manifold.mdifferentiableAt_inner
    (mdifferentiableAt_hypHorLift hA' p) (mdifferentiableAt_hypHorLift hB' p)

theorem mvfderiv_mul_hyp {Q : AlmostParacomplexMetricStructure J N}
    {f g : HypManifold Q → ℝ} {p : HypManifold Q}
    (hf : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) f p)
    (hg : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) g p)
    (v : TangentSpace (𝓘(ℝ).prod J) p) :
    mvfderiv (𝓘(ℝ).prod J) (f * g) p v =
      f p * mvfderiv (𝓘(ℝ).prod J) g p v + g p * mvfderiv (𝓘(ℝ).prod J) f p v :=
  DFunLike.congr_fun (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv v

/-! ### `(1, 3)`-Curvature Tensor Formulas (`\eqref{S-Rxyz}`) -/

/-- Conformal invariance of `π₁ - π₂` on horizontal vectors:
`{π₁ - π₂}(x', y', z', w') = h(y', z') h(x', w') - h(x', z') h(y', w')
  - h(y', P z') h(P x', w') + h(x', P z') h(P y', w')`. -/
theorem hyp_pi1_sub_pi2_hor_eq (Q : AlmostParacomplexMetricStructure J N)
    (p : HypManifold Q) (u' v' w' z' : TangentSpace J p.ofWithMetric.2) :
    pi1Bilin p (ofHyp p (0, u')) (ofHyp p (0, v')) (ofHyp p (0, w')) (ofHyp p (0, z')) -
      pi2Bilin (hypApapR Q) p (ofHyp p (0, u')) (ofHyp p (0, v'))
        (ofHyp p (0, w')) (ofHyp p (0, z')) =
    inner ℝ v' w' * inner ℝ u' z' - inner ℝ u' w' * inner ℝ v' z' -
      inner ℝ v' (Q.P p.ofWithMetric.2 w') * inner ℝ (Q.P p.ofWithMetric.2 u') z' +
      inner ℝ u' (Q.P p.ofWithMetric.2 w') * inner ℝ (Q.P p.ofWithMetric.2 v') z' := by
  have hφ : ∀ a : TangentSpace J p.ofWithMetric.2,
      (hypApapR Q).φ p (ofHyp p (0, a)) = ofHyp p (0, Q.P p.ofWithMetric.2 a) := by
    intro a; rw [hypApapR_φ]; apply hyp_ext_tan <;> simp
  have hcs : Real.cosh (2 * tCoord p.ofWithMetric.1) ^ 2 -
      Real.sinh (2 * tCoord p.ofWithMetric.1) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (2 * tCoord p.ofWithMetric.1)
  rw [pi1Bilin_apply, pi2Bilin_apply, hφ, hφ, hφ]
  simp only [hypManifold_inner, toHyp_ofHyp, zero_mul, zero_add, Q.P_apply_P, Q.inner_P_left]
  linear_combination
    (inner ℝ v' w' * inner ℝ u' z' - inner ℝ u' w' * inner ℝ v' z' -
      inner ℝ v' (Q.P p.ofWithMetric.2 w') * inner ℝ u' (Q.P p.ofWithMetric.2 z') +
      inner ℝ u' (Q.P p.ofWithMetric.2 w') * inner ℝ v' (Q.P p.ofWithMetric.2 z')) * hcs

/-- Formula `\eqref{S-Rxyz}` (eq. 2):
`R(x', y') ξ = (1/2) {π₁ - π₂}(x', y') (θ♯|_ℋ)` on `𝒮(𝒩)`. -/
theorem hyp_curvature_hor_hor_xi (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : HypManifold Q)
    (u' v' : TangentSpace J p.ofWithMetric.2) :
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).curvatureTensor p
        (ofHyp p (0, u')) (ofHyp p (0, v')) (hypXi p) =
      (1 / 2 : ℝ) •
        (pi1 p (ofHyp p (0, u')) (ofHyp p (0, v')) (hypLeeSharpHor Q p) -
          pi2 (hypApapR Q) p (ofHyp p (0, u')) (ofHyp p (0, v')) (hypLeeSharpHor Q p)) := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  obtain ⟨X', hX', hX'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u'
  obtain ⟨Y', hY', hY'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ v'
  have hU : hypHorLift (Q := Q) X' p = ofHyp p (0, u') := by
    apply hyp_ext_tan <;> simp [hX'p]
  have hV : hypHorLift (Q := Q) Y' p = ofHyp p (0, v') := by
    apply hyp_ext_tan <;> simp [hY'p]
  rw [← hU, ← hV]
  have hcurv := (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).curvatureTensor_apply p
    (contMDiff_hypHorLift hX') (contMDiff_hypHorLift hY') contMDiff_hypXi
  have hN_Y : (fun q : HypManifold Q ↦
      leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) hypXi q (hypHorLift Y' q)) =
      hypHorLift (fun y ↦ Q.P y (Y' y)) := funext fun q ↦ hyp_leviCivita_hor_xi hY' q
  have hN_X : (fun q : HypManifold Q ↦
      leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) hypXi q (hypHorLift X' q)) =
      hypHorLift (fun y ↦ Q.P y (X' y)) := funext fun q ↦ hyp_leviCivita_hor_xi hX' q
  have hbrXY : ContMDiff J J.tangent ∞ (T% (mlieBracket J X' Y')) :=
    VectorField.contMDiff_mlieBracket hX' hY'
  rw [hcurv, CovariantDerivative.curvatureOperator_apply,
    mlieBracket_hypHorLift_hypHorLift hX' hY', hN_Y, hN_X,
    hyp_leviCivita_hor_hor Q hX' (Q.contMDiff_P_apply hY'),
    hyp_leviCivita_hor_hor Q hY' (Q.contMDiff_P_apply hX'),
    hyp_leviCivita_hor_xi hbrXY]
  have htorsN := (CovariantDerivative.torsion_eq_zero_iff (leviCivitaConnection J N)).mp
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := J) (M := N)).torsion
    (hX'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
    (hY'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
  have hsym1 : inner ℝ (hypHorLift (Q := Q) X' p) (hypHorLift (fun y ↦ Q.P y (Y' y)) p) =
      inner ℝ (hypHorLift (Q := Q) Y' p) (hypHorLift (fun y ↦ Q.P y (X' y)) p) := by
    simp only [hypManifold_inner, toHyp_hypHorLift, zero_mul, zero_add, Q.P_apply_P]
    rw [Q.inner_P_right, real_inner_comm (Y' p.ofWithMetric.2)
      (Q.P p.ofWithMetric.2 (X' p.ofWithMetric.2)),
      real_inner_comm (Y' p.ofWithMetric.2) (X' p.ofWithMetric.2)]
  have hsym2 : inner ℝ (hypHorLift (Q := Q) X' p)
        (hypHorLift (fun z ↦ Q.P z (Q.P z (Y' z))) p) =
      inner ℝ (hypHorLift (Q := Q) Y' p)
        (hypHorLift (fun z ↦ Q.P z (Q.P z (X' z))) p) := by
    have hPPY : (fun z ↦ Q.P z (Q.P z (Y' z))) = Y' := funext fun z ↦ Q.P_apply_P z (Y' z)
    have hPPX : (fun z ↦ Q.P z (Q.P z (X' z))) = X' := funext fun z ↦ Q.P_apply_P z (X' z)
    rw [hPPY, hPPX, real_inner_comm]
  have hred :
      hypHorLift (fun y ↦ leviCivitaConnection J N (fun z ↦ Q.P z (Y' z)) y (X' y)) p +
          (1 / 2 * Real.sinh (2 * tCoord p.ofWithMetric.1)) •
            hypHorLift (fun y ↦
              inner ℝ (hypHorLift X' p) (hypHorLift (fun z ↦ Q.P z (Y' z)) p) • leeSharp Q y -
                inner ℝ (hypHorLift X' p) (hypHorLift (fun z ↦ Q.P z (Q.P z (Y' z))) p) •
                  Q.P y (leeSharp Q y)) p -
          inner ℝ (hypHorLift X' p) (hypHorLift (fun z ↦ Q.P z (Q.P z (Y' z))) p) • hypXi p -
        (hypHorLift (fun y ↦ leviCivitaConnection J N (fun z ↦ Q.P z (X' z)) y (Y' y)) p +
          (1 / 2 * Real.sinh (2 * tCoord p.ofWithMetric.1)) •
            hypHorLift (fun y ↦
              inner ℝ (hypHorLift Y' p) (hypHorLift (fun z ↦ Q.P z (X' z)) p) • leeSharp Q y -
                inner ℝ (hypHorLift Y' p) (hypHorLift (fun z ↦ Q.P z (Q.P z (X' z))) p) •
                  Q.P y (leeSharp Q y)) p -
          inner ℝ (hypHorLift Y' p) (hypHorLift (fun z ↦ Q.P z (Q.P z (X' z))) p) • hypXi p) -
        hypHorLift (fun y ↦ Q.P y (mlieBracket J X' Y' y)) p =
      ofHyp p (0, Q.covDerivPOp p.ofWithMetric.2 (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) -
        Q.covDerivPOp p.ofWithMetric.2 (Y' p.ofWithMetric.2) (X' p.ofWithMetric.2)) := by
    rw [hsym1, hsym2]
    apply hyp_ext_tan
    · simp
    · simp only [toHyp_sub, toHyp_add, toHyp_smul, toHyp_hypHorLift, toHyp_hypXi, toHyp_ofHyp,
        Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_zero, sub_zero, ← htorsN, map_sub,
        Q.covDerivPOp_eq_covDerivP X' hY', Q.covDerivPOp_eq_covDerivP Y' hX',
        AlmostParacomplexMetricStructure.covDerivP_def]
      abel
  rw [hred]
  -- Compare inner products in `(T_{p.2} N, h)` for the horizontal vectors
  have hφ : ∀ a : TangentSpace J p.ofWithMetric.2,
      (hypApapR Q).φ p (ofHyp p (0, a)) = ofHyp p (0, Q.P p.ofWithMetric.2 a) := by
    intro a; rw [hypApapR_φ]; apply hyp_ext_tan <;> simp
  have hφ_lift : ∀ W : Π y : N, TangentSpace J y,
      (hypApapR Q).φ p (hypHorLift W p) = hypHorLift (fun y ↦ Q.P y (W y)) p := by
    intro W; rw [hypApapR_φ]; apply hyp_ext_tan <;> simp
  have hθY : inner ℝ (hypHorLift Y' p) (hypLeeSharpHor Q p) =
      Q.leeFormTheta p.ofWithMetric.2 (Y' p.ofWithMetric.2) := by
    rw [real_inner_comm]; exact inner_hypLeeSharpHor_hor Q p (Y' p.ofWithMetric.2)
  have hθX : inner ℝ (hypHorLift X' p) (hypLeeSharpHor Q p) =
      Q.leeFormTheta p.ofWithMetric.2 (X' p.ofWithMetric.2) := by
    rw [real_inner_comm]; exact inner_hypLeeSharpHor_hor Q p (X' p.ofWithMetric.2)
  have hθPY : inner ℝ (hypHorLift Y' p) ((hypApapR Q).φ p (hypLeeSharpHor Q p)) =
      Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) := by
    rw [← (hypApapR Q).inner_φ_left p]
    change inner ℝ ((hypApapR Q).φ p (ofHyp p (0, Y' p.ofWithMetric.2))) (hypLeeSharpHor Q p) = _
    rw [hφ, real_inner_comm]
    exact inner_hypLeeSharpHor_hor Q p (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2))
  have hθPX : inner ℝ (hypHorLift X' p) ((hypApapR Q).φ p (hypLeeSharpHor Q p)) =
      Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (X' p.ofWithMetric.2)) := by
    rw [← (hypApapR Q).inner_φ_left p]
    change inner ℝ ((hypApapR Q).φ p (ofHyp p (0, X' p.ofWithMetric.2))) (hypLeeSharpHor Q p) = _
    rw [hφ, real_inner_comm]
    exact inner_hypLeeSharpHor_hor Q p (Q.P p.ofWithMetric.2 (X' p.ofWithMetric.2))
  apply hyp_ext_tan
  · simp [pi1_def, pi2_def]
  · simp only [pi1_def, pi2_def, hθY, hθX, hθPY, hθPX, hφ_lift, toHyp_smul, toHyp_sub,
      toHyp_ofHyp, toHyp_hypHorLift, Prod.smul_snd, Prod.snd_sub]
    refine ext_inner_right ℝ fun z' ↦ ?_
    have hW1 := Q.tensorF_eq_W1_of_dim_two hdim2 p.ofWithMetric.2
    simp only [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      ← Q.tensorF_def, hW1, Q.leeFormThetaStar_eq_neg_leeFormTheta_P, Q.inner_P_left]
    rw [real_inner_comm (Y' p.ofWithMetric.2) (X' p.ofWithMetric.2),
      (Q.inner_P_right p.ofWithMetric.2 (Y' p.ofWithMetric.2) (X' p.ofWithMetric.2)).trans
        (real_inner_comm _ _)]
    ring

omit [T2Space N] in
private theorem inner_P_leeSharp (Q : AlmostParacomplexMetricStructure J N)
    (y : N) (z : TangentSpace J y) :
    inner ℝ (Q.P y (leeSharp Q y)) z = Q.leeFormTheta y (Q.P y z) := by
  rw [Q.inner_P_left, inner_leeSharp]

private theorem inner_covDerivPOp_eq_W1 (Q : AlmostParacomplexMetricStructure J N)
    (hdim2 : Module.finrank ℝ F = 2) (y : N) (u v w : TangentSpace J y) :
    inner ℝ (Q.covDerivPOp y u v) w =
      (1 / 2 : ℝ) * (inner ℝ u v * Q.leeFormTheta y w +
        inner ℝ u w * Q.leeFormTheta y v -
        inner ℝ u (Q.P y v) * Q.leeFormTheta y (Q.P y w) -
        inner ℝ u (Q.P y w) * Q.leeFormTheta y (Q.P y v)) := by
  rw [← Q.tensorF_def, Q.tensorF_eq_W1_of_dim_two hdim2 y,
    Q.leeFormThetaStar_eq_neg_leeFormTheta_P, Q.leeFormThetaStar_eq_neg_leeFormTheta_P]
  ring

end HyperbolicCurv

private theorem hyp_xi_hor_hor_vec_id
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : V → V) (θ : V → ℝ)
    (lSh : V) (nZ nPZ covYZ : V) (Y Z P_Z : V)
    (c s aYZ aYPZ : ℝ) (hcs : c ^ 2 - s ^ 2 = 1)
    (hcov : P nZ = nPZ - covYZ)
    (hPsymm : ∀ z, inner ℝ (P Y) z = inner ℝ Y (P z))
    (hθ1 : ∀ z, inner ℝ lSh z = θ z)
    (hθ2 : ∀ z, inner ℝ (P lSh) z = θ (P z))
    (hF : ∀ z, inner ℝ covYZ z = (1 / 2 : ℝ) * (aYZ * θ z + inner ℝ Y z * θ Z -
      aYPZ * θ (P z) - inner ℝ Y (P z) * θ P_Z)) :
    P nZ + ((1 / 2 * s * (c * aYZ + s * aYPZ)) • P lSh +
        (1 / 2 * s * ((c * aYPZ + s * aYZ) + (c * aYPZ + s * aYZ)) +
          (c * aYZ + s * aYPZ) * c) • lSh) -
      ((1 / 2 * s * (c * aYPZ + s * aYZ)) • lSh +
        (1 / 2 * s * ((c * aYZ + s * aYPZ) + (c * aYZ + s * aYPZ)) +
          (c * aYPZ + s * aYZ) * c) • P lSh) -
    (nPZ + (1 / 2 * s) • ((c * aYPZ + s * aYZ) • lSh -
      (c * aYZ + s * aYPZ) • P lSh)) =
    (1 / 2 : ℝ) • ((c * aYZ + s * aYPZ) • (c • lSh - s • P lSh) - θ Z • Y -
      ((c * aYPZ + s * aYZ) • (c • P lSh - s • lSh) - θ P_Z • P Y)) := by
  rw [hcov]
  refine ext_inner_right ℝ fun z ↦ ?_
  simp only [inner_sub_left, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
    hθ1, hθ2, hF, hPsymm]
  linear_combination (1 / 2 : ℝ) * (aYZ * θ z - aYPZ * θ (P z)) * hcs

section HyperbolicCurv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Formula `\eqref{S-Rxyz}` (eq. 3):
`R(ξ, y') z' = (1/2) {π₁ - π₂}(θ♯|_ℋ, y') z' - g(y', z') ξ` on `𝒮(𝒩)`. -/
theorem hyp_curvature_xi_hor_hor (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : HypManifold Q)
    (v' w' : TangentSpace J p.ofWithMetric.2) :
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).curvatureTensor p
        (hypXi p) (ofHyp p (0, v')) (ofHyp p (0, w')) =
      (1 / 2 : ℝ) •
        (pi1 p (hypLeeSharpHor Q p) (ofHyp p (0, v')) (ofHyp p (0, w')) -
          pi2 (hypApapR Q) p (hypLeeSharpHor Q p) (ofHyp p (0, v')) (ofHyp p (0, w'))) -
        inner ℝ (ofHyp p (0, v')) (ofHyp p (0, w')) • hypXi p := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  obtain ⟨Y', hY', hY'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ v'
  obtain ⟨Z', hZ', hZ'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ w'
  have hV : hypHorLift (Q := Q) Y' p = ofHyp p (0, v') := by
    apply hyp_ext_tan <;> simp [hY'p]
  have hW : hypHorLift (Q := Q) Z' p = ofHyp p (0, w') := by
    apply hyp_ext_tan <;> simp [hZ'p]
  rw [← hV, ← hW]
  have hcurv := (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).curvatureTensor_apply p
    contMDiff_hypXi (contMDiff_hypHorLift hY') (contMDiff_hypHorLift hZ')
  rw [hcurv, CovariantDerivative.curvatureOperator_apply, mlieBracket_hypXi_hypHorLift hY',
    map_zero, sub_zero]
  have hPZ' : ContMDiff J J.tangent ∞ (T% (fun y ↦ Q.P y (Z' y))) := Q.contMDiff_P_apply hZ'
  have hN_xiZ : (fun q : HypManifold Q ↦
      leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) (hypHorLift Z') q (hypXi q)) =
      hypHorLift (fun y ↦ Q.P y (Z' y)) := funext fun q ↦ hyp_leviCivita_xi_hor hZ' q
  let sHalf : HypManifold Q → ℝ :=
    fun q ↦ (1 / 2 : ℝ) * Real.sinh (2 * tCoord q.ofWithMetric.1)
  let gYZ : HypManifold Q → ℝ := fun q ↦ inner ℝ (hypHorLift Y' q) (hypHorLift Z' q)
  let gYPZ : HypManifold Q → ℝ :=
    fun q ↦ inner ℝ (hypHorLift Y' q) (hypHorLift (fun y ↦ Q.P y (Z' y)) q)
  have hN_YZ : (fun q : HypManifold Q ↦
      leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) (hypHorLift Z') q (hypHorLift Y' q)) =
      hypHorLift (fun y ↦ leviCivitaConnection J N Z' y (Y' y)) +
        (sHalf * gYZ) • hypHorLift (leeSharp Q) -
        (sHalf * gYPZ) • hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) -
        gYPZ • hypXi := by
    funext q
    rw [hyp_leviCivita_hor_hor Q hY' hZ']
    apply hyp_ext_tan
    · simp [gYPZ]
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply', Pi.mul_apply, toHyp_sub, toHyp_add,
        toHyp_smul, toHyp_hypHorLift, toHyp_hypXi, Prod.snd_sub, Prod.snd_add, Prod.smul_snd,
        smul_zero, sub_zero, sHalf, gYZ, gYPZ, smul_sub, smul_smul]
      abel
  have hNabla'YZ : ContMDiff J J.tangent ∞ (T% (fun y ↦ leviCivitaConnection J N Z' y (Y' y))) :=
    contMDiff_leviCivita_apply_hyp hY' hZ'
  have hsHalf_md : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) sHalf p :=
    contMDiff_sinhHalf_hyp.mdifferentiableAt (by simp)
  have hgYZ_md : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) gYZ p :=
    mdifferentiableAt_hypHorInner hY' hZ' p
  have hgYPZ_md : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) gYPZ p :=
    mdifferentiableAt_hypHorInner hY' hPZ' p
  have hθ_md : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (hypHorLift (Q := Q) (leeSharp Q))) p :=
    mdifferentiableAt_hypHorLift (contMDiff_leeSharp Q) p
  have hPθ_md : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (hypHorLift (Q := Q) (fun y ↦ Q.P y (leeSharp Q y)))) p :=
    mdifferentiableAt_hypHorLift (contMDiff_P_leeSharp Q) p
  have hXi_md : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (hypXi (Q := Q))) p := contMDiff_hypXi.mdifferentiableAt (by simp)
  have hc := (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).isCovariantDerivativeOnUniv
  have hs1_md : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (hypHorLift (Q := Q) (fun y ↦ leviCivitaConnection J N Z' y (Y' y)))) p :=
    mdifferentiableAt_hypHorLift hNabla'YZ p
  have hs2_md := (hsHalf_md.mul hgYZ_md).smul_section hθ_md
  have hs3_md := (hsHalf_md.mul hgYPZ_md).smul_section hPθ_md
  have hs4_md := hgYPZ_md.smul_section hXi_md
  rw [hN_xiZ, hN_YZ,
    hc.sub (mdifferentiableAt_sub_section (mdifferentiableAt_add_section hs1_md hs2_md) hs3_md)
      hs4_md (Set.mem_univ p),
    hc.sub (mdifferentiableAt_add_section hs1_md hs2_md) hs3_md (Set.mem_univ p),
    hc.add hs1_md hs2_md (Set.mem_univ p),
    sub_apply, sub_apply, add_apply,
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).covariantDerivative_smul_section_apply
      (hsHalf_md.mul hgYZ_md) hθ_md (hypXi p),
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).covariantDerivative_smul_section_apply
      (hsHalf_md.mul hgYPZ_md) hPθ_md (hypXi p),
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).covariantDerivative_smul_section_apply
      hgYPZ_md hXi_md (hypXi p),
    Pi.mul_apply, Pi.mul_apply,
    mvfderiv_mul_hyp hsHalf_md hgYZ_md, mvfderiv_mul_hyp hsHalf_md hgYPZ_md,
    hyp_leviCivita_xi_hor hNabla'YZ, hyp_leviCivita_xi_hor (contMDiff_leeSharp Q),
    hyp_leviCivita_xi_hor (contMDiff_P_leeSharp Q), hyp_leviCivita_xi_xi Q,
    hyp_leviCivita_hor_hor Q hY' hPZ']
  have hmcH := isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ).prod J) (M := HypManifold Q)
  have hd_gYZ := hmcH.mvfderiv_inner_eq hypXi
    (mdifferentiableAt_hypHorLift hY' p) (mdifferentiableAt_hypHorLift hZ' p)
  have hd_gYPZ := hmcH.mvfderiv_inner_eq hypXi
    (mdifferentiableAt_hypHorLift hY' p) (mdifferentiableAt_hypHorLift hPZ' p)
  dsimp only at hd_gYZ hd_gYPZ
  rw [hyp_leviCivita_xi_hor hY', hyp_leviCivita_xi_hor hZ'] at hd_gYZ
  rw [hyp_leviCivita_xi_hor hY', hyp_leviCivita_xi_hor hPZ'] at hd_gYPZ
  have hd_sHalf : mvfderiv (𝓘(ℝ).prod J) sHalf p (hypXi p) =
      Real.cosh (2 * tCoord p.ofWithMetric.1) := by
    simpa [sHalf] using mvfderiv_sinhHalf_hyp_apply p (hypXi p)
  change _ = _
  rw [show mvfderiv (𝓘(ℝ).prod J) gYZ p (hypXi p) = _ from hd_gYZ,
    show mvfderiv (𝓘(ℝ).prod J) gYPZ p (hypXi p) = _ from hd_gYPZ, hd_sHalf]
  have hφ : ∀ a : TangentSpace J p.ofWithMetric.2,
      (hypApapR Q).φ p (ofHyp p (0, a)) = ofHyp p (0, Q.P p.ofWithMetric.2 a) := by
    intro a; rw [hypApapR_φ]; apply hyp_ext_tan <;> simp
  have hφ_lift : ∀ W : Π y : N, TangentSpace J y,
      (hypApapR Q).φ p (hypHorLift W p) = hypHorLift (fun y ↦ Q.P y (W y)) p := by
    intro W; rw [hypApapR_φ]; apply hyp_ext_tan <;> simp
  have hPY_Z : inner ℝ (hypHorLift (fun y ↦ Q.P y (Y' y)) p) (hypHorLift Z' p) =
      inner ℝ (hypHorLift Y' p) (hypHorLift (fun y ↦ Q.P y (Z' y)) p) := by
    simp only [hypManifold_inner, toHyp_hypHorLift, zero_mul, zero_add,
      Q.inner_P_left, Q.P_apply_P]
  have hPPZ : (fun y ↦ Q.P y (Q.P y (Z' y))) = Z' := funext fun y ↦ Q.P_apply_P y (Z' y)
  have hPY_PZ : inner ℝ (hypHorLift (fun y ↦ Q.P y (Y' y)) p)
        (hypHorLift (fun y ↦ Q.P y (Z' y)) p) =
      inner ℝ (hypHorLift Y' p) (hypHorLift Z' p) := by
    simp only [hypManifold_inner, toHyp_hypHorLift, zero_mul, zero_add,
      Q.inner_P_P, Q.inner_P_left, Q.P_apply_P]
  have hθZ : inner ℝ (hypLeeSharpHor Q p) (hypHorLift Z' p) =
      Q.leeFormTheta p.ofWithMetric.2 (Z' p.ofWithMetric.2) :=
    inner_hypLeeSharpHor_hor Q p (Z' p.ofWithMetric.2)
  have hθPZ : inner ℝ (hypLeeSharpHor Q p) ((hypApapR Q).φ p (hypHorLift Z' p)) =
      Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2)) := by
    change inner ℝ (hypLeeSharpHor Q p) ((hypApapR Q).φ p (ofHyp p (0, Z' p.ofWithMetric.2))) = _
    rw [hφ]; exact inner_hypLeeSharpHor_hor Q p (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2))
  apply hyp_ext_tan
  · rw [hPPZ, hPY_PZ]
    simp only [pi1_def, pi2_def, hypLeeSharpHor_eq, map_sub, map_smul, hφ_lift,
      toHyp_sub, toHyp_add, toHyp_smul, toHyp_hypHorLift, toHyp_hypXi, toHyp_zero,
      Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, sHalf, gYZ, gYPZ]
    ring
  · rw [hPPZ, hPY_Z, hPY_PZ]
    let aYZ := inner ℝ (Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2)
    let aYPZ := inner ℝ (Y' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2))
    have hgYZ_eq : inner ℝ (hypHorLift (Q := Q) Y' p) (hypHorLift Z' p) =
        Real.cosh (2 * tCoord p.ofWithMetric.1) * aYZ +
          Real.sinh (2 * tCoord p.ofWithMetric.1) * aYPZ := by
      rw [hypManifold_inner]; simp [aYZ, aYPZ]
    have hgYPZ_eq : inner ℝ (hypHorLift (Q := Q) Y' p)
          (hypHorLift (fun y ↦ Q.P y (Z' y)) p) =
        Real.cosh (2 * tCoord p.ofWithMetric.1) * aYPZ +
          Real.sinh (2 * tCoord p.ofWithMetric.1) * aYZ := by
      rw [hypManifold_inner]; simp [aYZ, aYPZ, Q.P_apply_P]
    simp only [pi1_def, pi2_def, hθZ, hθPZ]
    simp only [hypLeeSharpHor_eq, map_sub, map_smul, hφ_lift,
      toHyp_sub, toHyp_add, toHyp_smul, toHyp_hypHorLift, toHyp_hypXi,
      Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_zero, sub_zero, zero_add,
      sHalf, gYZ, gYPZ, Q.P_apply_P, hgYZ_eq, hgYPZ_eq]
    have hcov' : Q.P p.ofWithMetric.2
          (leviCivitaConnection J N Z' p.ofWithMetric.2 (Y' p.ofWithMetric.2)) =
        leviCivitaConnection J N (fun y ↦ Q.P y (Z' y)) p.ofWithMetric.2 (Y' p.ofWithMetric.2) -
          Q.covDerivPOp p.ofWithMetric.2 (Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2) := by
      rw [Q.covDerivPOp_eq_covDerivP Y' hZ', AlmostParacomplexMetricStructure.covDerivP_def]
      abel
    let y := p.ofWithMetric.2
    let c := Real.cosh (2 * tCoord p.ofWithMetric.1)
    let s := Real.sinh (2 * tCoord p.ofWithMetric.1)
    have ht := @hyp_xi_hor_hor_vec_id (TangentSpace J y) _ _
      (fun z ↦ Q.P y z) (Q.leeFormTheta y)
      (leeSharp Q y)
      (leviCivitaConnection J N Z' y (Y' y))
      (leviCivitaConnection J N (fun w ↦ Q.P w (Z' w)) y (Y' y))
      (Q.covDerivPOp y (Y' y) (Z' y))
      (Y' y) (Z' y) (Q.P y (Z' y))
      c s aYZ aYPZ (Real.cosh_sq_sub_sinh_sq _) hcov'
      (fun z ↦ Q.inner_P_left y (Y' y) z)
      (fun z ↦ inner_leeSharp Q y z)
      (fun z ↦ inner_P_leeSharp Q y z)
      (inner_covDerivPOp_eq_W1 Q hdim2 y (Y' y) (Z' y))
    dsimp only [y, c, s] at ht
    exact ht

/-- Formula `\eqref{S-Rxyz}` (eq. 4):
`R(x', ξ) z' = (1/2) {π₁ - π₂}(x', θ♯|_ℋ) z' + g(x', z') ξ` on `𝒮(𝒩)`. -/
theorem hyp_curvature_hor_xi_hor (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : HypManifold Q)
    (u' w' : TangentSpace J p.ofWithMetric.2) :
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).curvatureTensor p
        (ofHyp p (0, u')) (hypXi p) (ofHyp p (0, w')) =
      (1 / 2 : ℝ) •
        (pi1 p (ofHyp p (0, u')) (hypLeeSharpHor Q p) (ofHyp p (0, w')) -
          pi2 (hypApapR Q) p (ofHyp p (0, u')) (hypLeeSharpHor Q p) (ofHyp p (0, w'))) +
        inner ℝ (ofHyp p (0, u')) (ofHyp p (0, w')) • hypXi p := by
  rw [(leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).curvatureTensor_antisymm,
    LinearMap.neg_apply, hyp_curvature_xi_hor_hor Q]
  simp only [pi1_def, pi2_def]
  module

/-- Vertical-vertical-horizontal curvature identity `R(ξ, y') ξ = y'` on `𝒮(𝒩)`. -/
theorem hyp_curvature_xi_hor_xi (Q : AlmostParacomplexMetricStructure J N)
    (p : HypManifold Q) (v' : TangentSpace J p.ofWithMetric.2) :
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).curvatureTensor p
      (hypXi p) (ofHyp p (0, v')) (hypXi p) = ofHyp p (0, v') := by
  obtain ⟨Y', hY', hY'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ v'
  have hV : hypHorLift (Q := Q) Y' p = ofHyp p (0, v') := by
    apply hyp_ext_tan <;> simp [hY'p]
  rw [← hV]
  have hcurv := (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).curvatureTensor_apply p
    contMDiff_hypXi (contMDiff_hypHorLift hY') contMDiff_hypXi
  have hN_Y : (fun q : HypManifold Q ↦
      leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) hypXi q (hypHorLift Y' q)) =
      hypHorLift (fun y ↦ Q.P y (Y' y)) := funext fun q ↦ hyp_leviCivita_hor_xi hY' q
  have hN_xi : (fun q : HypManifold Q ↦
      leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) hypXi q (hypXi q)) = 0 :=
    funext fun q ↦ hyp_leviCivita_xi_xi Q q
  rw [hcurv, CovariantDerivative.curvatureOperator_apply, mlieBracket_hypXi_hypHorLift hY',
    hN_Y, hN_xi, hyp_leviCivita_xi_hor (Q.contMDiff_P_apply hY'),
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).isCovariantDerivativeOnUniv.zero]
  apply hyp_ext_tan <;> simp [Q.P_apply_P]

/-- Horizontal-vertical-vertical curvature identity `R(x', ξ) ξ = -x'` on `𝒮(𝒩)`. -/
theorem hyp_curvature_hor_xi_xi (Q : AlmostParacomplexMetricStructure J N)
    (p : HypManifold Q) (u' : TangentSpace J p.ofWithMetric.2) :
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).curvatureTensor p
      (ofHyp p (0, u')) (hypXi p) (hypXi p) = -ofHyp p (0, u') := by
  rw [(leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).curvatureTensor_antisymm,
    LinearMap.neg_apply, hyp_curvature_xi_hor_xi]


end HyperbolicCurv

end Papers.arxiv_2104_11053

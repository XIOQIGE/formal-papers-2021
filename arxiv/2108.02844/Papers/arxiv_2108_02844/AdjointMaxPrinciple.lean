module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Aiolfi, Leonardo Bonorino, Jaime
   Ripoll, Marc Soret, Marina Ville, "A Moser/Bernstein type theorem in a Lie group with a left
   invariant metric under a gradient decay condition", arXiv:2108.02844,
   https://arxiv.org/abs/2108.02844, DOI: https://doi.org/10.1007/s00013-022-01728-y. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_02844.Defs
public import TauCeti.Geometry.Lie.RightInvariantVectorField
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import PaperLib.Geometry.Lie.BiInvariant
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Convexity

/-!
# Strong Maximum Principle for the Adjoint Norm under Negative Sectional Curvature

This module formalizes Proposition 1 of `arXiv:2108.02844v1`: on a smooth
finite-dimensional Lie group `G` of dimension at least `2` equipped with a left-invariant
Riemannian metric of strictly negative sectional curvature, the operator norm
`g ↦ ‖Ad_g‖` (`adjointNorm I`) satisfies the strong maximum principle on every bounded open subset
`Λ ⊆ G`.

## Proof outline

Following `main.tex` (lines 519–617):
1. For every `x ∈ T₁G`, the right-invariant vector field `X = mulRightInvariantVectorField x`
   satisfies `X(g) = mulInvariantVectorField (Ad_{g⁻¹} x) g`, hence
   `‖X(g)‖ = ‖Ad_{g⁻¹}(x)‖` by left invariance of the metric.
2. Since `X` is a Killing vector field
   (`TauCeti.Manifold.isKillingField_mulRightInvariantVectorField`),
   its restriction `J(t) = X(γ(t))` along any geodesic `γ` is a Jacobi vector field. Choosing a
   unit vector `x ∈ T₁G` attaining `‖Ad_{k⁻¹}‖` and a unit vector `u ∈ T_k G` orthogonal to
   `X(k) ≠ 0` (using `2 ≤ dim G`), the radial geodesic `γ(t) = exp_k(t • u)` is defined for all
   `t ∈ ℝ` by completeness of left-invariant metrics, and the Jacobi equation yields
   `(d²/dt²)|_{t=0} ‖J(t)‖² = 2 ‖D_t J(0)‖² - 2 K(X(k), u) det(Gram(X(k), u)) > 0`.
   Thus `g ↦ ‖Ad_{g⁻¹}‖` has no local maximum at any `k ∈ G`.
3. Because group inversion `g ↦ g⁻¹` is a homeomorphism of `G`, `g ↦ ‖Ad_g‖` likewise admits no
   local maximum at any `h ∈ G`. Compactness of `closure Λ` in the proper metric space `G` then
   yields nonemptiness of `frontier Λ` (for nonempty `Λ`), the strict interior bound
   `‖Ad_h‖ < sup_{g ∈ ∂Λ} ‖Ad_g‖` for all `h ∈ Λ`, and equality
   `sup_{g ∈ Λ} ‖Ad_g‖ = sup_{g ∈ ∂Λ} ‖Ad_g‖`.

## Main declarations

* `Papers.arxiv_2108_02844.contMDiff_adjointMap`: smoothness of `g ↦ Ad_g`.
* `Papers.arxiv_2108_02844.mulRightInvariantVectorField_eq_mulInvariantVectorField`,
  `Papers.arxiv_2108_02844.inner_mulRightInvariantVectorField`,
  `Papers.arxiv_2108_02844.norm_mulRightInvariantVectorField`: transport and norm identities
  relating right-invariant vector fields to `Ad_{g⁻¹}`.
* `Papers.arxiv_2108_02844.isKillingField_mulRightInvariantVectorField`,
  `Papers.arxiv_2108_02844.isJacobiFieldOn_mulRightInvariantVectorField`: right-invariant vector
  fields are Killing fields and restrict to Jacobi fields along geodesics.
* `Papers.arxiv_2108_02844.not_isLocalMax_adjointNorm_inv`,
  `Papers.arxiv_2108_02844.not_isLocalMax_adjointNorm`: neither `g ↦ ‖Ad_{g⁻¹}‖` nor
  `g ↦ ‖Ad_g‖` admits a local maximum under negative sectional curvature (`dim G ≥ 2`).
* `Papers.arxiv_2108_02844.nonempty_frontier_of_isOpen_of_isBounded`,
  `Papers.arxiv_2108_02844.noncompactSpace_of_sectionalCurvature_lt_zero`,
  `Papers.arxiv_2108_02844.not_isCompact_connectedComponent_of_sectionalCurvature_lt_zero`:
  topological noncompactness consequences.
* `Papers.arxiv_2108_02844.adjointNorm_lt_supAdjointNorm_frontier`,
  `Papers.arxiv_2108_02844.supAdjointNorm_closure_eq`,
  `Papers.arxiv_2108_02844.supAdjointNorm_eq_supAdjointNorm_frontier`,
  `Papers.arxiv_2108_02844.supAdjointNorm_closure_eq_supAdjointNorm_frontier`:
  Proposition 1.

## Source correspondence

* `main.tex` (`arXiv:2108.02844`):
  * Proposition 1 (`\label{ad}`, lines 503–517): `adjointNorm_lt_supAdjointNorm_frontier`,
    `supAdjointNorm_eq_supAdjointNorm_frontier`.
  * Equations (lines 544–566): `mulRightInvariantVectorField_eq_mulInvariantVectorField`,
    `inner_mulRightInvariantVectorField`, `norm_mulRightInvariantVectorField`.
  * Equations `\label{d}`–`\label{d2}` and Jacobi second variation (lines 525–617):
    `isKillingField_mulRightInvariantVectorField`, `isJacobiFieldOn_mulRightInvariantVectorField`,
    `not_isLocalMax_adjointNorm_inv`, `not_isLocalMax_adjointNorm`.

## Formalization notes

* Proposition 1 (`\label{ad}`, lines 503–517) requires `Λ` to be bounded
  (`Bornology.IsBounded Λ`, in addition to `2 ≤ Module.finrank ℝ E` so 2-planes exist); for
  unbounded `Λ = ℍ² \ closedBall e 1`, `∂Λ = sphere e 1` is nonempty and compact while `‖Ad_g‖` is
  unbounded on `Λ`. Moreover, in lines 549–556, `L_{g⁻¹} ∘ R_g = C_{g⁻¹}` identifies `‖X(g)‖` with
  `‖Ad_{g⁻¹}(x)‖`, which transfers to `‖Ad_g‖` via the homeomorphism `g ↦ g⁻¹`
  (see `Papers/arxiv_2108_02844/README.md`, `## Formalization Notes`).
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2108_02844

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Algebraic invertibility and smoothness of the adjoint operator norm -/

section AdjointRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- Group inversion inverts `adjointMap I g` on the left. -/
@[simp]
theorem adjointMap_inv_comp_self {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I 1 G] (g : G) :
    (adjointMap I g⁻¹).comp (adjointMap I g) =
      ContinuousLinearMap.id ℝ (TangentSpace I (1 : G)) := by
  rw [← adjointMap_mul, inv_mul_cancel, adjointMap_one]

/-- Group inversion inverts `adjointMap I g` on the right. -/
@[simp]
theorem adjointMap_comp_inv_self {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I 1 G] (g : G) :
    (adjointMap I g).comp (adjointMap I g⁻¹) =
      ContinuousLinearMap.id ℝ (TangentSpace I (1 : G)) := by
  rw [← adjointMap_mul, mul_inv_cancel, adjointMap_one]

/-- Pointwise left-inverse identity `Ad_{g⁻¹}(Ad_g(x)) = x`. -/
theorem adjointMap_inv_apply_self {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I 1 G] (g : G) (x : TangentSpace I (1 : G)) :
    adjointMap I g⁻¹ (adjointMap I g x) = x := by
  have h := DFunLike.congr_fun (adjointMap_inv_comp_self I g) x
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h

/-- Since `Ad_g` is invertible with inverse `Ad_{g⁻¹}`, it maps nonzero Lie algebra vectors to
nonzero vectors. -/
theorem adjointMap_ne_zero_of_ne_zero {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I 1 G] (g : G) {x : TangentSpace I (1 : G)} (hx : x ≠ 0) :
    adjointMap I g x ≠ 0 := by
  intro hzero
  apply hx
  calc
    x = adjointMap I g⁻¹ (adjointMap I g x) := (adjointMap_inv_apply_self I g x).symm
    _ = adjointMap I g⁻¹ 0 := by rw [hzero]
    _ = 0 := map_zero _

/-- The adjoint map `g ↦ Ad_g` on `TangentSpace I (1 : G)` (equipped with the Riemannian fiber
norm at `1 : G`) is smooth (`C^∞`). -/
theorem contMDiff_adjointMap {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [RiemannianBundle (fun x : G ↦ TangentSpace I x)] :
    ContMDiff I 𝓘(ℝ, TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G)) ∞
      (adjointMap I : G → TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G)) := by
  let e : TangentSpace I (1 : G) ≃L[ℝ] E := tangentSpaceCastModel I (1 : G)
  have hraw : ContMDiff I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun g : G ↦ show E →L[ℝ] E from TauCeti.Lie.adjointContinuousLinearMap (I := I) g) :=
    TauCeti.Lie.contMDiff_adjointContinuousLinearMap (I := I) (G := G)
  have hcast :
      (adjointMap I : G → TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G)) = fun g ↦
        (e.symm : E →L[ℝ] TangentSpace I (1 : G)).comp
          ((show E →L[ℝ] E from TauCeti.Lie.adjointContinuousLinearMap (I := I) g).comp
            (e : TangentSpace I (1 : G) →L[ℝ] E)) := by
    funext g
    ext x
    rw [adjointMap_apply]
    rfl
  rw [hcast]
  exact contMDiff_const.clm_comp (hraw.clm_comp contMDiff_const)

private theorem continuous_adjointMap {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [RiemannianBundle (fun x : G ↦ TangentSpace I x)] :
    Continuous (adjointMap I : G → TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G)) :=
  (contMDiff_adjointMap I).continuous

private theorem continuous_adjointNorm [FiniteDimensional ℝ E] {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] :
    Continuous (adjointNorm I : G → ℝ) := by
  let b := (stdOrthonormalBasis ℝ (TangentSpace I (1 : G))).repr
  let φ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I (1 : G)))) :=
    ((tangentSpaceCastModel I (1 : G)).symm.toLinearEquiv.trans
      b.toLinearEquiv).toContinuousLinearEquiv
  let A : G →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I (1 : G)))) →L[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I (1 : G)))) :=
    fun g ↦ (φ : E →L[ℝ] _).comp
      ((show E →L[ℝ] E from TauCeti.Lie.adjointContinuousLinearMap (I := I) g).comp
        (φ.symm : _ →L[ℝ] E))
  have hA_cont : Continuous A :=
    (contMDiff_const.clm_comp
      ((TauCeti.Lie.contMDiff_adjointContinuousLinearMap (I := I) (G := G)).clm_comp
        contMDiff_const)).continuous
  have hA_apply (g : G) (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I (1 : G))))) :
      A g u = b (adjointMap I g (b.symm u)) := by
    change φ (TauCeti.Lie.adjointContinuousLinearMap (I := I) g (φ.symm u)) =
      b (adjointMap I g (b.symm u))
    rw [adjointMap_apply]
    rfl
  have heq : (adjointNorm I : G → ℝ) = fun g ↦ ‖A g‖ := by
    funext g
    rw [adjointNorm_def]
    apply le_antisymm
    · refine (adjointMap I g).opNorm_le_bound (norm_nonneg (A g)) fun v ↦ ?_
      have hv : ‖adjointMap I g v‖ = ‖A g (b v)‖ := by
        rw [hA_apply, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map]
      rw [hv, ← b.norm_map v]
      exact (A g).le_opNorm (b v)
    · refine (A g).opNorm_le_bound (norm_nonneg (adjointMap I g)) fun u ↦ ?_
      rw [hA_apply, LinearIsometryEquiv.norm_map, ← b.symm.norm_map u]
      exact (adjointMap I g).le_opNorm (b.symm u)
  rw [heq]
  exact hA_cont.norm

end AdjointRegularity

/-! ### 2. Right-invariant vector fields and `Ad_{g⁻¹}` (`main.tex` lines 544–566) -/

section RightInvariantAdjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]

/-- Evaluating the right-invariant vector field generated by `x ∈ T₁G` at `g ∈ G` agrees with
evaluating the left-invariant vector field generated by `Ad_{g⁻¹}(x)` at `g`. -/
theorem mulRightInvariantVectorField_eq_mulInvariantVectorField
    (x : TangentSpace I (1 : G)) (g : G) :
    mulRightInvariantVectorField x g = mulInvariantVectorField (adjointMap I g⁻¹ x) g := by
  have h := TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField (I := I) g (1 : G) x
  rw [mulInvariantVectorField_one, one_mul] at h
  rw [mulRightInvariantVectorField_apply, adjointMap_apply]
  exact h

/-- Under a left-invariant Riemannian metric on `G`, the Riemannian inner product at `g` of two
right-invariant vector fields equals the Lie-algebra inner product of their `Ad_{g⁻¹}`-images. -/
theorem inner_mulRightInvariantVectorField [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    (hL : IsLeftInvariantMetric I G) (x y : TangentSpace I (1 : G)) (g : G) :
    ⟪mulRightInvariantVectorField x g, mulRightInvariantVectorField y g⟫_ℝ =
      ⟪adjointMap I g⁻¹ x, adjointMap I g⁻¹ y⟫_ℝ := by
  rw [mulRightInvariantVectorField_eq_mulInvariantVectorField,
    mulRightInvariantVectorField_eq_mulInvariantVectorField]
  exact (isLeftInvariantMetric_iff I).mp hL g (adjointMap I g⁻¹ x) (adjointMap I g⁻¹ y)

/-- Under a left-invariant Riemannian metric on `G`, the norm of `mulRightInvariantVectorField x`
at `g` equals `‖Ad_{g⁻¹}(x)‖`. -/
theorem norm_mulRightInvariantVectorField [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    (hL : IsLeftInvariantMetric I G) (x : TangentSpace I (1 : G)) (g : G) :
    ‖mulRightInvariantVectorField x g‖ = ‖adjointMap I g⁻¹ x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_mulRightInvariantVectorField hL]

/-- Squared-norm form `‖X(g)‖² = ‖Ad_{g⁻¹}(x)‖²` for a right-invariant vector field `X` under a
left-invariant Riemannian metric. -/
theorem norm_sq_mulRightInvariantVectorField [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    (hL : IsLeftInvariantMetric I G) (x : TangentSpace I (1 : G)) (g : G) :
    ‖mulRightInvariantVectorField x g‖ ^ 2 = ‖adjointMap I g⁻¹ x‖ ^ 2 := by
  rw [norm_mulRightInvariantVectorField hL]

end RightInvariantAdjoint

/-! ### 3. Killing/Jacobi second variation and absence of local maxima (`main.tex` lines 525–616) -/

section SecondVariation

/-- Elementary second-derivative test: if `f : ℝ → ℝ` has derivative `f'` everywhere on `ℝ`, and
`f'` is differentiable at `0` with `f''(0) > 0`, then `f` cannot have a local maximum at `0`. -/
private theorem not_isLocalMax_of_hasDerivAt_two_pos {f f' : ℝ → ℝ} {a : ℝ}
    (hf' : ∀ t : ℝ, HasDerivAt f (f' t) t) (hf'' : HasDerivAt f' a 0) (ha : 0 < a)
    (hmax : IsLocalMax f 0) : False := by
  have hf'0 : f' 0 = 0 := hmax.hasDerivAt_eq_zero (hf' 0)
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f' t - f' 0)) (𝓝[≠] 0) (𝓝 a) := by
    simpa [sub_zero, smul_eq_mul] using hf''.tendsto_slope_zero
  have hpos_nhds : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (f' t - f' 0) :=
    (hslope.mono_left (nhdsGT_le_nhdsNE 0)).eventually (lt_mem_nhds ha)
  rw [eventually_nhdsWithin_iff] at hpos_nhds
  obtain ⟨δ₁, hδ₁, hδ₁_pos⟩ := Metric.eventually_nhds_iff.mp hpos_nhds
  obtain ⟨δ₂, hδ₂, hδ₂_max⟩ := Metric.eventually_nhds_iff.mp hmax
  set r : ℝ := min δ₁ δ₂ / 2 with hr_def
  have hr_pos : 0 < r := by positivity
  have hr_lt₁ : r < δ₁ := by
    have hle : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
    linarith [hr_def, hle, lt_min hδ₁ hδ₂]
  have hr_lt₂ : dist r 0 < δ₂ := by
    rw [Real.dist_0_eq_abs, abs_of_pos hr_pos]
    have hle : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
    linarith [hr_def, hle, lt_min hδ₁ hδ₂]
  have hfr_le : f r ≤ f 0 := hδ₂_max hr_lt₂
  have hf_cont : ContinuousOn f (Icc 0 r) := fun t _ ↦ (hf' t).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    exists_hasDerivAt_eq_slope f f' hr_pos hf_cont (fun t _ ↦ hf' t)
  have hc_pos : 0 < c := hc_mem.1
  have hc_dist : dist c 0 < δ₁ := by
    rw [Real.dist_0_eq_abs, abs_of_pos hc_pos]
    exact hc_mem.2.trans hr_lt₁
  have hfc_prod : 0 < c⁻¹ * (f' c - f' 0) := hδ₁_pos hc_dist hc_pos
  rw [hf'0, sub_zero] at hfc_prod
  have hfc_pos : 0 < f' c := by
    have hmul := mul_pos hc_pos hfc_prod
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
  rw [sub_zero, eq_div_iff hr_pos.ne'] at hc_eq
  have hdiff_pos : 0 < f r - f 0 := by
    rw [← hc_eq]
    exact mul_pos hfc_pos hr_pos
  linarith

/-- On a finite-dimensional real normed space of positive dimension, every continuous linear
endomorphism `L` attains its operator norm `‖L x‖ = ‖L‖` at some unit vector `‖x‖ = 1`. -/
private theorem exists_unit_norm_apply_eq_opNorm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hdim : 1 ≤ Module.finrank ℝ V) (L : V →L[ℝ] V) :
    ∃ x : V, ‖x‖ = 1 ∧ ‖L x‖ = ‖L‖ := by
  have _ : ProperSpace V := FiniteDimensional.proper ℝ V
  have hpos : 0 < Module.finrank ℝ V := lt_of_lt_of_le Nat.zero_lt_one hdim
  have _ : Nontrivial V := (Module.finrank_pos_iff (R := ℝ) (M := V)).mp hpos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hS_ne : (Metric.sphere (0 : V) 1).Nonempty :=
    ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩
  have hS_cpt : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
  obtain ⟨x, hxS, hxmax⟩ := hS_cpt.exists_isMaxOn hS_ne L.continuous.norm.continuousOn
  have hx_norm : ‖x‖ = 1 := by simpa using hxS
  refine ⟨x, hx_norm, le_antisymm ?_ ?_⟩
  · simpa [hx_norm] using L.le_opNorm x
  · refine L.opNorm_le_bound (norm_nonneg (L x)) fun y ↦ ?_
    by_cases hy : y = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hyS : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : V) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hy_pos.ne']
      have hle : ‖L (‖y‖⁻¹ • y)‖ ≤ ‖L x‖ := hxmax hyS
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le)] at hle
      have hmul : ‖L y‖ ≤ ‖y‖ * ‖L x‖ := (inv_mul_le_iff₀ hy_pos).mp hle
      linarith

/-- In a real inner product space of dimension at least `2`, any nonzero vector `w` admits a unit
orthogonal partner `u` (`‖u‖ = 1`, `⟪u, w⟫_ℝ = 0`), giving `det(Gram(w, u)) = ‖w‖² > 0` and
`LinearIndependent ℝ ![w, u]`. -/
private theorem exists_unit_orthogonal_linearIndependent {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (hdim : 2 ≤ Module.finrank ℝ W) {w : W} (hw : w ≠ 0) :
    ∃ u : W, ‖u‖ = 1 ∧ ⟪u, w⟫_ℝ = 0 ∧ (Matrix.gram ℝ ![w, u]).det = ‖w‖ ^ 2 ∧
      LinearIndependent ℝ ![w, u] := by
  have hspan_ne_top : Submodule.span ℝ ({w} : Set W) ≠ ⊤ := by
    intro htop
    have heq : Module.finrank ℝ (Submodule.span ℝ ({w} : Set W)) = 1 :=
      finrank_span_singleton (K := ℝ) hw
    rw [htop, finrank_top] at heq
    omega
  obtain ⟨z, hz⟩ : ∃ z : W, z ∉ Submodule.span ℝ ({w} : Set W) := by
    by_contra! hall
    exact hspan_ne_top (eq_top_iff.mpr fun z _ ↦ hall z)
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  set w₀ : W := z - (⟪w, z⟫_ℝ / ‖w‖ ^ 2) • w
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have hzw : z = (⟪w, z⟫_ℝ / ‖w‖ ^ 2) • w := sub_eq_zero.mp h0
    exact hz (hzw ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w)))
  have hw₀_orth : ⟪w₀, w⟫_ℝ = 0 := by
    simp only [w₀, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm w z, div_mul_cancel₀ _ hw_sq_pos.ne', sub_self]
  set u : W := ‖w₀‖⁻¹ • w₀
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hw₀_pos.ne']
  have hu_orth : ⟪u, w⟫_ℝ = 0 := by
    simp [u, real_inner_smul_left, hw₀_orth]
  have hgram : (Matrix.gram ℝ ![w, u]).det = ‖w‖ ^ 2 := by
    rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm u w, hu_orth, hu_norm]
    ring
  have hlin : LinearIndependent ℝ ![w, u] :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mp (hgram.trans_gt hw_sq_pos).ne'
  exact ⟨u, hu_norm, hu_orth, hgram, hlin⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- Basepoint evaluation of the curvature pairing along a geodesic with initial data `(k, u)` at
`t = 0`, avoiding dependent tangent-fiber casts. -/
private theorem inner_curvatureTensor_at_zero {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {γ : ℝ → M} {k : M}
    {u : TangentSpace I k} (hγ : IsGeodesicCurveOnFrom I γ univ k u)
    (X : ∀ p : M, TangentSpace I p) :
    ⟪(leviCivitaConnection I M).curvatureTensor (γ 0) (X (γ 0))
        (curveVelocityWithin I γ univ 0) (curveVelocityWithin I γ univ 0), X (γ 0)⟫_ℝ =
      ⟪(leviCivitaConnection I M).curvatureTensor k (X k) u u, X k⟫_ℝ := by
  have hk : γ 0 = k := hγ.base_eq
  subst k
  have hv : curveVelocityWithin I γ univ 0 = u := by simpa using hγ.velocity_eq
  rw [hv]

/-- On a smooth Lie group with a `C¹` left-invariant Riemannian metric, every right-invariant
vector field `mulRightInvariantVectorField x` is a Killing vector field. -/
theorem isKillingField_mulRightInvariantVectorField {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]
    (hL : IsLeftInvariantMetric I G) (x : TangentSpace I (1 : G)) :
    IsKillingField I (mulRightInvariantVectorField x) :=
  TauCeti.Manifold.isKillingField_mulRightInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
    x

/-- On a smooth Lie group with a smooth left-invariant Riemannian metric, restricting any
right-invariant vector field `mulRightInvariantVectorField x` to a geodesic `γ` yields a Jacobi
vector field. -/
theorem isJacobiFieldOn_mulRightInvariantVectorField {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    (hL : IsLeftInvariantMetric I G) (x : TangentSpace I (1 : G)) {γ : ℝ → G} {s : Set ℝ}
    (hγ : IsGeodesicCurveOn I γ s) :
    IsJacobiFieldOn I γ (fun t ↦ mulRightInvariantVectorField x (γ t)) s :=
  (isKillingField_mulRightInvariantVectorField hL x).isJacobiFieldOn hγ

/-- On a Lie group of dimension at least `2` equipped with a left-invariant Riemannian metric of
strictly negative sectional curvature, the function `g ↦ ‖Ad_{g⁻¹}‖` has no local maximum at any
point `k ∈ G`. -/
theorem not_isLocalMax_adjointNorm_inv [I.Boundaryless] {G : Type*} [MetricSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    [IsRiemannianManifold I G] (hdim : 2 ≤ Module.finrank ℝ E) (hL : IsLeftInvariantMetric I G)
    (hcurv : ∀ (g : G) (u v : TangentSpace I g), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I G).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) g u v < 0)
    (k : G) :
    ¬ IsLocalMax (fun g : G ↦ adjointNorm I g⁻¹) k := by
  intro hk_max
  have _ : CompleteSpace G :=
    TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
  have hdim_one : 1 ≤ Module.finrank ℝ (TangentSpace I (1 : G)) := by
    rw [(tangentSpaceCastModel I (1 : G)).toLinearEquiv.finrank_eq]
    omega
  obtain ⟨x, hx_norm, hx_att⟩ :=
    exists_unit_norm_apply_eq_opNorm hdim_one (adjointMap I k⁻¹)
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, norm_zero] at hx_norm
    norm_num at hx_norm
  set X : ∀ g : G, TangentSpace I g := mulRightInvariantVectorField x
  have hXk_ne : X k ≠ 0 := by
    intro hXk0
    have hnorm0 : ‖adjointMap I k⁻¹ x‖ = 0 := by
      rw [← norm_mulRightInvariantVectorField hL x k]
      exact norm_eq_zero.mpr hXk0
    exact adjointMap_ne_zero_of_ne_zero I k⁻¹ hx_ne (norm_eq_zero.mp hnorm0)
  have hdim_k : 2 ≤ Module.finrank ℝ (TangentSpace I k) := by
    rwa [(tangentSpaceCastModel I k).toLinearEquiv.finrank_eq]
  obtain ⟨u, -, -, hgram_det, hlin⟩ :=
    exists_unit_orthogonal_linearIndependent hdim_k hXk_ne
  set γ : ℝ → G := fun t ↦ riemannianExp I G k (t • u)
  have hγ_eq : γ = maximalGeodesic I G k u := funext (riemannianExp_smul k u)
  have hγ_from : IsGeodesicCurveOnFrom I γ univ k u := by
    rw [hγ_eq]
    exact isGeodesicCurveOnFrom_maximalGeodesic_univ k u
  have hγ : IsGeodesicCurveOn I γ univ := hγ_from.isGeodesicCurveOn
  have hJ : IsJacobiFieldOn I γ (fun t ↦ X (γ t)) univ :=
    isJacobiFieldOn_mulRightInvariantVectorField hL x hγ
  set f : ℝ → ℝ := fun t ↦ ‖X (γ t)‖ ^ 2
  set DJ : ∀ t : ℝ, TangentSpace I (γ t) :=
    alongCurveWithin (leviCivitaConnection I G) γ (fun t ↦ X (γ t)) univ
  set f' : ℝ → ℝ := fun t ↦ 2 * ⟪DJ t, X (γ t)⟫_ℝ
  -- Local optimality of `g ↦ ‖Ad_{g⁻¹}‖` at `k` transfers to `f(t) = ‖X(γ(t))‖²` at `t = 0`.
  have hf_max : IsLocalMax f 0 := by
    have hγ_cont : ContinuousAt γ 0 :=
      (continuousOn_univ.mp hγ.continuousOn).continuousAt
    have hγ0 : γ 0 = k := hγ_from.base_eq
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), adjointNorm I (γ t)⁻¹ ≤ adjointNorm I k⁻¹ := by
      have htend : Tendsto γ (𝓝 0) (𝓝 k) := hγ0 ▸ hγ_cont.tendsto
      exact htend.eventually hk_max
    refine hev.mono fun t ht ↦ ?_
    have hbound_t : ‖X (γ t)‖ ≤ adjointNorm I (γ t)⁻¹ := by
      rw [norm_mulRightInvariantVectorField hL, adjointNorm_def]
      simpa [hx_norm] using (adjointMap I (γ t)⁻¹).le_opNorm x
    have hatt_k : adjointNorm I k⁻¹ = ‖X k‖ := by
      rw [adjointNorm_def, ← hx_att, norm_mulRightInvariantVectorField hL]
    have hle : ‖X (γ t)‖ ≤ ‖X (γ 0)‖ := by
      rw [hγ0, ← hatt_k]
      exact hbound_t.trans ht
    exact sq_le_sq' (by linarith [norm_nonneg (X (γ t)), norm_nonneg (X (γ 0))]) hle
  -- First and second derivatives of `f(t) = ‖J(t)‖²` via the Jacobi equation.
  have hf' : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦
    hasDerivWithinAt_univ.mp (hJ.hasDerivWithinAt_norm_sq (mem_univ t))
  set a : ℝ :=
    2 * (‖DJ 0‖ ^ 2 -
      ⟪(leviCivitaConnection I G).curvatureTensor (γ 0) (X (γ 0))
        (curveVelocityWithin I γ univ 0) (curveVelocityWithin I γ univ 0), X (γ 0)⟫_ℝ)
  have hf'' : HasDerivAt f' a 0 :=
    hasDerivWithinAt_univ.mp
      ((hJ.hasDerivWithinAt_inner_alongCurveWithin_self (mem_univ (0 : ℝ))).const_mul 2)
  -- Negative sectional curvature makes the curvature pairing strictly negative, so `f''(0) > 0`.
  have hcurv_val :
      ⟪(leviCivitaConnection I G).curvatureTensor (γ 0) (X (γ 0))
          (curveVelocityWithin I γ univ 0) (curveVelocityWithin I γ univ 0), X (γ 0)⟫_ℝ =
        (leviCivitaConnection I G).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I) k (X k) u *
          (Matrix.gram ℝ ![X k, u]).det := by
    rw [inner_curvatureTensor_at_zero hγ_from X, sectionalCurvature_apply]
    have hdet_ne : (Matrix.gram ℝ ![X k, u]).det ≠ 0 := by
      rw [hgram_det]
      exact (sq_pos_of_pos (norm_pos_iff.mpr hXk_ne)).ne'
    exact (div_mul_cancel₀ _ hdet_ne).symm
  have hcurv_neg :
      ⟪(leviCivitaConnection I G).curvatureTensor (γ 0) (X (γ 0))
        (curveVelocityWithin I γ univ 0) (curveVelocityWithin I γ univ 0), X (γ 0)⟫_ℝ < 0 := by
    rw [hcurv_val]
    have hdet_pos : 0 < (Matrix.gram ℝ ![X k, u]).det := by
      rw [hgram_det]
      exact sq_pos_of_pos (norm_pos_iff.mpr hXk_ne)
    exact mul_neg_of_neg_of_pos (hcurv k (X k) u hlin) hdet_pos
  have ha_pos : 0 < a := by
    have hsq_nonneg : 0 ≤ ‖DJ 0‖ ^ 2 := sq_nonneg _
    dsimp only [a]
    linarith
  exact not_isLocalMax_of_hasDerivAt_two_pos hf' hf'' ha_pos hf_max

/-- On a Lie group of dimension at least `2` equipped with a left-invariant Riemannian metric of
strictly negative sectional curvature, `adjointNorm I` (`g ↦ ‖Ad_g‖`) has no local maximum at any
point `h ∈ G` (by inversion continuity). -/
theorem not_isLocalMax_adjointNorm [I.Boundaryless] {G : Type*} [MetricSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    [IsRiemannianManifold I G] (hdim : 2 ≤ Module.finrank ℝ E) (hL : IsLeftInvariantMetric I G)
    (hcurv : ∀ (g : G) (u v : TangentSpace I g), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I G).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) g u v < 0)
    (h : G) :
    ¬ IsLocalMax (adjointNorm I) h := by
  intro hh_max
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hinv_max : IsLocalMax (fun g : G ↦ adjointNorm I g⁻¹) h⁻¹ := by
    have htend : Tendsto (fun g : G ↦ g⁻¹) (𝓝 h⁻¹) (𝓝 h) := by
      have h0 := ((continuous_inv (G := G)).continuousAt (x := h⁻¹)).tendsto
      rwa [inv_inv] at h0
    simpa only [IsLocalMax, IsMaxFilter, inv_inv] using htend.eventually hh_max
  exact not_isLocalMax_adjointNorm_inv hdim hL hcurv h⁻¹ hinv_max

end SecondVariation

/-! ### 4. Topological consequences and Proposition 1 (`\label{ad}`, `main.tex` lines 503–517) -/

section AdjointMaximumPrinciple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [MetricSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
  [IsRiemannianManifold I G]

/-- Under negative sectional curvature (`dim G ≥ 2`), every nonempty bounded open subset
`Λ ⊆ G` has nonempty topological frontier `∂Λ`. -/
theorem nonempty_frontier_of_isOpen_of_isBounded (hdim : 2 ≤ Module.finrank ℝ E)
    (hL : IsLeftInvariantMetric I G)
    (hcurv : ∀ (g : G) (u v : TangentSpace I g), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I G).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) g u v < 0)
    {Λ : Set G} (hΛ_open : IsOpen Λ) (hΛ_bdd : Bornology.IsBounded Λ) (hΛ_ne : Λ.Nonempty) :
    (frontier Λ).Nonempty := by
  have _ : CompleteSpace G :=
    TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
  have _ : ProperSpace G := properSpace_of_completeSpace (I := I)
  by_contra hfr_empty
  rw [Set.not_nonempty_iff_eq_empty] at hfr_empty
  have hclos_sub : closure Λ ⊆ Λ := by
    intro p hp
    by_contra hpΛ
    have hp_fr : p ∈ frontier Λ := ⟨hp, by rwa [hΛ_open.interior_eq]⟩
    rw [hfr_empty] at hp_fr
    exact hp_fr
  have hΛ_cpt : IsCompact Λ :=
    hΛ_bdd.isCompact_closure.of_isClosed_subset
      (isClosed_of_closure_subset hclos_sub) subset_closure
  obtain ⟨m, hmΛ, hm_max⟩ :=
    hΛ_cpt.exists_isMaxOn hΛ_ne (continuous_adjointNorm I).continuousOn
  have hm_loc : IsLocalMax (adjointNorm I) m :=
    Filter.eventually_of_mem (hΛ_open.mem_nhds hmΛ) hm_max
  exact not_isLocalMax_adjointNorm hdim hL hcurv m hm_loc

/-- No Lie group of dimension at least `2` admits a left-invariant Riemannian metric of strictly
negative sectional curvature while being compact. -/
theorem noncompactSpace_of_sectionalCurvature_lt_zero (hdim : 2 ≤ Module.finrank ℝ E)
    (hL : IsLeftInvariantMetric I G)
    (hcurv : ∀ (g : G) (u v : TangentSpace I g), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I G).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) g u v < 0) :
    NoncompactSpace G := by
  refine ⟨fun hcpt ↦ ?_⟩
  have hbdd : Bornology.IsBounded (univ : Set G) := hcpt.isBounded
  obtain ⟨p, hp⟩ :=
    nonempty_frontier_of_isOpen_of_isBounded hdim hL hcurv isOpen_univ hbdd ⟨1, mem_univ 1⟩
  rw [frontier_univ] at hp
  exact hp

/-- No connected component of `G` is compact when `G` has dimension at least `2` and carries a
left-invariant Riemannian metric of strictly negative sectional curvature. -/
theorem not_isCompact_connectedComponent_of_sectionalCurvature_lt_zero
    (hdim : 2 ≤ Module.finrank ℝ E) (hL : IsLeftInvariantMetric I G)
    (hcurv : ∀ (g : G) (u v : TangentSpace I g), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I G).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) g u v < 0)
    (p : G) :
    ¬ IsCompact (connectedComponent p) := by
  intro hcpt
  have hopen : IsOpen (connectedComponent p) := by
    rw [← connectedComponentIn_univ]
    exact isOpen_connectedComponentIn_of_isOpen (I := I) isOpen_univ p
  obtain ⟨q, hq_clos, hq_int⟩ :=
    nonempty_frontier_of_isOpen_of_isBounded hdim hL hcurv hopen hcpt.isBounded
      ⟨p, mem_connectedComponent⟩
  have hclosed : IsClosed (connectedComponent p) := isClosed_connectedComponent
  rw [hclosed.closure_eq] at hq_clos
  rw [hopen.interior_eq] at hq_int
  exact hq_int hq_clos

/-- Strong interior bound for the adjoint norm: on a Lie group `G` of dimension at least `2` with
a left-invariant Riemannian metric of strictly negative sectional curvature, for every bounded open
subset `Λ ⊆ G` and every `h ∈ Λ`, `‖Ad_h‖ < sup_{g ∈ ∂Λ} ‖Ad_g‖`. -/
theorem adjointNorm_lt_supAdjointNorm_frontier (hdim : 2 ≤ Module.finrank ℝ E)
    (hL : IsLeftInvariantMetric I G)
    (hcurv : ∀ (g : G) (u v : TangentSpace I g), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I G).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) g u v < 0)
    {Λ : Set G} (hΛ_open : IsOpen Λ) (hΛ_bdd : Bornology.IsBounded Λ) {h : G} (hh : h ∈ Λ) :
    adjointNorm I h < supAdjointNorm I (frontier Λ) := by
  have _ : CompleteSpace G :=
    TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
  have _ : ProperSpace G := properSpace_of_completeSpace (I := I)
  have hK_clos : IsCompact (closure Λ) := hΛ_bdd.isCompact_closure
  have hK_fr : IsCompact (frontier Λ) :=
    hK_clos.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨g₀, hg₀_clos, hg₀_max⟩ :=
    hK_clos.exists_isMaxOn ⟨h, subset_closure hh⟩ (continuous_adjointNorm I).continuousOn
  have hg₀_not_Λ : g₀ ∉ Λ := by
    intro hg₀Λ
    have hloc : IsLocalMax (adjointNorm I) g₀ :=
      Filter.eventually_of_mem (hΛ_open.mem_nhds hg₀Λ) fun g hg ↦ hg₀_max (subset_closure hg)
    exact not_isLocalMax_adjointNorm hdim hL hcurv g₀ hloc
  have hg₀_fr : g₀ ∈ frontier Λ := ⟨hg₀_clos, by rwa [hΛ_open.interior_eq]⟩
  have hh_le : adjointNorm I h ≤ adjointNorm I g₀ := hg₀_max (subset_closure hh)
  have hh_ne : adjointNorm I h ≠ adjointNorm I g₀ := by
    intro heq
    have hloc : IsLocalMax (adjointNorm I) h :=
      Filter.eventually_of_mem (hΛ_open.mem_nhds hh) fun g hg ↦ by
        rw [heq]
        exact hg₀_max (subset_closure hg)
    exact not_isLocalMax_adjointNorm hdim hL hcurv h hloc
  have hh_lt : adjointNorm I h < adjointNorm I g₀ := lt_of_le_of_ne hh_le hh_ne
  have hbdd_fr : BddAbove (adjointNorm I '' frontier Λ) :=
    (hK_fr.image (continuous_adjointNorm I)).bddAbove
  rw [supAdjointNorm_def]
  exact lt_of_lt_of_le hh_lt (le_csSup hbdd_fr (mem_image_of_mem _ hg₀_fr))

/-- By continuity of `adjointNorm I` and properness of left-invariant Riemannian metrics, taking
the closure of any bounded subset `S ⊆ G` leaves `supAdjointNorm I` unchanged. -/
theorem supAdjointNorm_closure_eq (hL : IsLeftInvariantMetric I G) {S : Set G}
    (hS_bdd : Bornology.IsBounded S) :
    supAdjointNorm I (closure S) = supAdjointNorm I S := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · rw [closure_empty]
  · have _ : CompleteSpace G :=
      TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
    have _ : ProperSpace G := properSpace_of_completeSpace (I := I)
    have hbdd_clos : BddAbove (adjointNorm I '' closure S) :=
      (hS_bdd.isCompact_closure.image (continuous_adjointNorm I)).bddAbove
    have hbdd_S : BddAbove (adjointNorm I '' S) := hbdd_clos.mono (image_mono subset_closure)
    rw [supAdjointNorm_def, supAdjointNorm_def]
    apply le_antisymm
    · have hclos_le : closure S ⊆ {g : G | adjointNorm I g ≤ sSup (adjointNorm I '' S)} :=
        closure_minimal (fun g hg ↦ le_csSup hbdd_S (mem_image_of_mem _ hg))
          (isClosed_le (continuous_adjointNorm I) continuous_const)
      refine csSup_le (hS_ne.closure.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hclos_le hp
    · exact csSup_le_csSup hbdd_clos (hS_ne.image _) (image_mono subset_closure)

/-- Boundary maximum identity for the adjoint norm: on a Lie group `G` of dimension at least `2`
with a left-invariant Riemannian metric of strictly negative sectional curvature, for every bounded
open subset `Λ ⊆ G`, `sup_{g ∈ Λ} ‖Ad_g‖ = sup_{g ∈ ∂Λ} ‖Ad_g‖`. -/
theorem supAdjointNorm_eq_supAdjointNorm_frontier (hdim : 2 ≤ Module.finrank ℝ E)
    (hL : IsLeftInvariantMetric I G)
    (hcurv : ∀ (g : G) (u v : TangentSpace I g), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I G).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) g u v < 0)
    {Λ : Set G} (hΛ_open : IsOpen Λ) (hΛ_bdd : Bornology.IsBounded Λ) :
    supAdjointNorm I Λ = supAdjointNorm I (frontier Λ) := by
  rcases Λ.eq_empty_or_nonempty with rfl | hΛ_ne
  · rw [frontier_empty]
  · have _ : CompleteSpace G :=
      TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
    have _ : ProperSpace G := properSpace_of_completeSpace (I := I)
    have hfr_ne : (frontier Λ).Nonempty :=
      nonempty_frontier_of_isOpen_of_isBounded hdim hL hcurv hΛ_open hΛ_bdd hΛ_ne
    have hbdd_clos : BddAbove (adjointNorm I '' closure Λ) :=
      (hΛ_bdd.isCompact_closure.image (continuous_adjointNorm I)).bddAbove
    apply le_antisymm
    · rw [supAdjointNorm_def]
      refine csSup_le (hΛ_ne.image _) ?_
      rintro _ ⟨h, hh, rfl⟩
      exact (adjointNorm_lt_supAdjointNorm_frontier hdim hL hcurv hΛ_open hΛ_bdd hh).le
    · rw [← supAdjointNorm_closure_eq hL hΛ_bdd, supAdjointNorm_def, supAdjointNorm_def]
      exact csSup_le_csSup hbdd_clos (hfr_ne.image _) (image_mono frontier_subset_closure)

/-- Companion identity on `closure Λ`: for every bounded open subset `Λ ⊆ G` under negative
sectional curvature (`dim G ≥ 2`), `sup_{g ∈ closure Λ} ‖Ad_g‖ = sup_{g ∈ ∂Λ} ‖Ad_g‖`. -/
theorem supAdjointNorm_closure_eq_supAdjointNorm_frontier (hdim : 2 ≤ Module.finrank ℝ E)
    (hL : IsLeftInvariantMetric I G)
    (hcurv : ∀ (g : G) (u v : TangentSpace I g), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I G).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) g u v < 0)
    {Λ : Set G} (hΛ_open : IsOpen Λ) (hΛ_bdd : Bornology.IsBounded Λ) :
    supAdjointNorm I (closure Λ) = supAdjointNorm I (frontier Λ) := by
  rw [supAdjointNorm_closure_eq hL hΛ_bdd,
    supAdjointNorm_eq_supAdjointNorm_frontier hdim hL hcurv hΛ_open hΛ_bdd]

end AdjointMaximumPrinciple

end Papers.arxiv_2108_02844

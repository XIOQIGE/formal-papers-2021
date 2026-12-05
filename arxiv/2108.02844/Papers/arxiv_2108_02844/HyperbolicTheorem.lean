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

public import PaperLib.Geometry.Hyperbolic.PolarCalculus
public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Papers.arxiv_2108_02844.Defs
public import Papers.arxiv_2108_02844.GradientEstimate
public import Papers.arxiv_2108_02844.HyperbolicGroup
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Theorem 1 on Hyperbolic Space

This module formalizes both parts of Theorem 1 (`\label{hyp}`, `main.tex` lines 166–183 &
824–891, `arXiv:2108.02844v1`) on hyperbolic space `ℍⁿ` (`n ≥ 2`), on both the hyperboloid model
`HypSpace m` (`1 ≤ m`) and the upper-half-space model `UpperHalfSpace E` (`1 ≤ Module.finrank ℝ E`):

1. **Part 1 (Liouville / Moser–Bernstein constancy):** Any `C¹` entire solution `u` on `ℍⁿ` of a
   local geometric PDE satisfying additive-constant invariance and the comparison principle with
   `limsup_{R → ∞} (e^R * sup_{S_R(o)} ‖∇ u‖) = 0` is constant.
2. **Part 2 (Sharpness via a bounded non-constant harmonic function):** For every `C > 0` and
   basepoint `o ∈ ℍⁿ`, there exists a bounded, non-constant `v ∈ C^∞(ℍⁿ)` solving
   `laplaceBeltramiPDE` (`Δ v = 0`) such that `lim_{R → ∞} (e^R * sup_{S_R(o)} ‖∇ v‖) = C`,
   constructed explicitly in polar coordinates via
   `v(r, θ) = (C * m / 2) * (∫₀ʳ sinh(s)^m ds / sinh(r)^m) * θ₀`, together with the exact
   gradient norm `‖∇ v(r, θ)‖ = C / (2 (1 + cosh r))` in dimension `n = 2` (`m = 1`).

## Main declarations

* `Papers.arxiv_2108_02844.eq_const_of_isGeometricPDE_upperHalfSpace`,
  `Papers.arxiv_2108_02844.exists_eq_const_of_isGeometricPDE_upperHalfSpace`,
  `Papers.arxiv_2108_02844.eq_const_of_isGeometricPDE_hypSpace`,
  `Papers.arxiv_2108_02844.exists_eq_const_of_isGeometricPDE_hypSpace`: Part 1 of Theorem 1.
* `Papers.arxiv_2108_02844.polarHarmonicAmbient`,
  `Papers.arxiv_2108_02844.polarHarmonicOrigin`,
  `Papers.arxiv_2108_02844.polarHarmonicAt`: explicit global smooth polar harmonic function.
* `Papers.arxiv_2108_02844.norm_mgradient_polarHarmonicAt_dim_two`,
  `Papers.arxiv_2108_02844.tendsto_exp_mul_supNormGrad_polarHarmonicAt`,
  `Papers.arxiv_2108_02844.exists_bounded_nonconst_harmonic_hypSpace`,
  `Papers.arxiv_2108_02844.exists_bounded_nonconst_harmonic_upperHalfSpace`: Part 2 of Theorem 1.
* `Papers.arxiv_2108_02844.theorem1_hypSpace`,
  `Papers.arxiv_2108_02844.theorem1_upperHalfSpace`: combined Theorem 1.

## Source correspondence

* `main.tex` (`arXiv:2108.02844`, lines 166–183,
  824–891): Part 1 (`eq_const_of_isGeometricPDE_upperHalfSpace`,
  `eq_const_of_isGeometricPDE_hypSpace`), Part 2 (`polarHarmonicAt`, `polarHarmonicAt_hypPolarAt`,
  `norm_sq_mgradient_polarHarmonicAt_hypPolarAt`, `norm_mgradient_polarHarmonicAt_dim_two`,
  `tendsto_exp_mul_supNormGrad_polarHarmonicAt`, `exists_bounded_nonconst_harmonic_hypSpace`,
  `exists_bounded_nonconst_harmonic_upperHalfSpace`), combined (`theorem1_hypSpace`,
  `theorem1_upperHalfSpace`).
-/

public section

open Bundle Filter Function Manifold Metric Module Set Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2108_02844

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Isometric Pullback of PDEs, Gradient Norms, and Part 1 of Theorem 1 -/

section IsometricTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

private theorem norm_mgradient_comp_riemannianIsometry (Φ : RiemannianIsometry I J M N)
    {u : N → ℝ} {x : M} (hu : MDifferentiableAt J 𝓘(ℝ) u (Φ x)) :
    ‖mgradient I (u ∘ Φ) x‖ = ‖mgradient J u (Φ x)‖ := by
  rw [← Φ.mpullback_mgradient_comp hu, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    Φ.isLocalRiemannianIsometry.inner_mpullback]

private theorem supNormGrad_comp_riemannianIsometry (Φ : RiemannianIsometry I J M N)
    {S : Set M} {u : N → ℝ} (hu : ∀ x ∈ S, MDifferentiableAt J 𝓘(ℝ) u (Φ x)) :
    supNormGrad I S (u ∘ Φ) = supNormGrad J (Φ '' S) u := by
  rw [supNormGrad_def, supNormGrad_def]
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Φ x, ⟨x, hx, rfl⟩, (norm_mgradient_comp_riemannianIsometry Φ (hu x hx)).symm⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, norm_mgradient_comp_riemannianIsometry Φ (hu x hx)⟩

private theorem supNormGrad_sphere_comp_isom [IsRiemannianManifold I M] (φ : Isom I M) (o : M)
    (R : ℝ) {u : M → ℝ} (hu : MDifferentiable I 𝓘(ℝ) u) :
    supNormGrad I (Metric.sphere o R) (u ∘ φ) = supNormGrad I (Metric.sphere (φ o) R) u := by
  have heq : (φ : M ≃ᵢ M) '' Metric.sphere o R = Metric.sphere (φ o) R :=
    (φ : M ≃ᵢ M).image_sphere o R
  rw [← heq]
  exact supNormGrad_comp_riemannianIsometry φ fun x _ ↦ hu (φ x)

end IsometricTransfer

section GeometricPDERiemannianTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [MetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

private def isomPullbackPDE (Φ : RiemannianIsometry I J M N) (P : ScalarPDE N) : ScalarPDE M where
  IsSolution Ω u := P.IsSolution (Φ '' Ω) (u ∘ Φ.symm)

private theorem isomPullbackPDE_isSolution_comp (Φ : RiemannianIsometry I J M N)
    {P : ScalarPDE N} {Ω : Set N} {u : N → ℝ} :
    (isomPullbackPDE Φ P).IsSolution (Φ ⁻¹' Ω) (u ∘ Φ) ↔ P.IsSolution Ω u := by
  have him : Φ '' (Φ ⁻¹' Ω) = Ω := Φ.toDiffeomorph.toEquiv.image_preimage Ω
  have hcomp : (u ∘ Φ) ∘ Φ.symm = u := funext fun y ↦ by simp
  change P.IsSolution (Φ '' (Φ ⁻¹' Ω)) ((u ∘ Φ) ∘ Φ.symm) ↔ P.IsSolution Ω u
  rw [him, hcomp]

private theorem isLocalScalarPDE_isomPullbackPDE (Φ : RiemannianIsometry I J M N)
    {P : ScalarPDE N} (hloc : IsLocalScalarPDE P) :
    IsLocalScalarPDE (isomPullbackPDE Φ P) := by
  rw [isLocalScalarPDE_iff] at hloc ⊢
  intro U V u hU hUV hu
  change P.IsSolution (Φ '' U) (u ∘ Φ.symm)
  exact hloc (Φ.toDiffeomorph.toHomeomorph.isOpenMap U hU) (Set.image_mono hUV) hu

private theorem isAddConstInvariantPDE_isomPullbackPDE (Φ : RiemannianIsometry I J M N)
    {P : ScalarPDE N} (hadd : IsAddConstInvariantPDE P) :
    IsAddConstInvariantPDE (isomPullbackPDE Φ P) := by
  rw [isAddConstInvariantPDE_iff] at hadd ⊢
  intro Ω u c hu
  change P.IsSolution (Φ '' Ω) (fun y ↦ (u ∘ Φ.symm) y + c)
  exact hadd c hu

private theorem isGeometricPDE_isomPullbackPDE (Φ : RiemannianIsometry I J M N)
    {P : ScalarPDE N} (hgeom : IsGeometricPDE J P) :
    IsGeometricPDE I (isomPullbackPDE Φ P) := by
  rw [isGeometricPDE_iff] at hgeom ⊢
  intro Ω u hu ψ
  change P.IsSolution (Φ '' (ψ ⁻¹' Ω)) ((u ∘ ψ) ∘ Φ.symm)
  let χ : Isom J N := (Φ.symm.trans ψ).trans Φ
  have hχ_eq : ∀ y : N, χ y = Φ (ψ (Φ.symm y)) := fun y ↦ by simp [χ]
  have him : Φ '' (ψ ⁻¹' Ω) = χ ⁻¹' (Φ '' Ω) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨ψ x, hx, by simp [hχ_eq]⟩
    · rintro ⟨w, hw, hweq⟩
      refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
      have hψ : ψ (Φ.symm y) = w := Φ.toDiffeomorph.injective (by simpa [hχ_eq] using hweq.symm)
      change ψ (Φ.symm y) ∈ Ω; exact hψ ▸ hw
  have hcomp : (u ∘ ψ) ∘ Φ.symm = (u ∘ Φ.symm) ∘ χ := funext fun y ↦ by simp [hχ_eq]
  rw [him, hcomp]
  exact hgeom hu χ

private theorem hasComparisonPrinciple_isomPullbackPDE
    [IsRiemannianManifold I M] [IsRiemannianManifold J N]
    (Φ : RiemannianIsometry I J M N) {P : ScalarPDE N} (hcomp : HasComparisonPrinciple P) :
    HasComparisonPrinciple (isomPullbackPDE Φ P) := by
  rw [hasComparisonPrinciple_iff] at hcomp ⊢
  intro Ω hΩ_open hΩ_bdd u v hu hv hbdry y hy
  have hΩ'_open : IsOpen (Φ '' Ω) := Φ.toDiffeomorph.toHomeomorph.isOpenMap Ω hΩ_open
  have hΩ'_bdd : Bornology.IsBounded (Φ '' Ω) :=
    (IsometryClass.isometry Φ).lipschitzWith.isBounded_image hΩ_bdd
  have hbdry' : ∀ seq : ℕ → N, LeavesCompactSubsets (Φ '' Ω) seq →
      Filter.limsup (fun k ↦ (((u ∘ Φ.symm) (seq k) - (v ∘ Φ.symm) (seq k) : ℝ) : EReal))
        atTop ≤ 0 := by
    intro seq hseq
    rw [leavesCompactSubsets_iff] at hseq
    have hseqM : LeavesCompactSubsets Ω (fun k ↦ Φ.symm (seq k)) := by
      rw [leavesCompactSubsets_iff]
      refine ⟨fun k ↦ ?_, fun K hK hKΩ ↦ ?_⟩
      · obtain ⟨x, hx, hxeq⟩ := hseq.1 k
        rwa [← hxeq, Φ.symm_apply_apply]
      · filter_upwards [hseq.2 (Φ '' K) (hK.image Φ.toDiffeomorph.continuous)
          (Set.image_mono hKΩ)] with k hk hmem
        exact hk ⟨Φ.symm (seq k), hmem, Φ.apply_symm_apply (seq k)⟩
    simpa [Function.comp_apply] using hbdry (fun k ↦ Φ.symm (seq k)) hseqM
  simpa [Function.comp_apply, Φ.symm_apply_apply] using
    hcomp hΩ'_open hΩ'_bdd hu hv hbdry' (Φ y) ⟨y, hy, rfl⟩

end GeometricPDERiemannianTransfer

section PartOne

/-- On `UpperHalfSpace E` (`finrank ℝ E ≥ 1`), any `C¹` entire solution `u` of a local geometric
PDE with additive-constant invariance and comparison principle satisfying
`limsup_{R → ∞} (e^R * sup_{S_R(o)} ‖∇ u‖) = 0` is constant. -/
theorem eq_const_of_isGeometricPDE_upperHalfSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E)
    {P : ScalarPDE (UpperHalfSpace E)}
    (hloc : IsLocalScalarPDE P)
    (hgeom : IsGeometricPDE 𝓘(ℝ, WithLp 2 (E × ℝ)) P)
    (hadd : IsAddConstInvariantPDE P)
    (hcomp : HasComparisonPrinciple P)
    (o : UpperHalfSpace E) {u : UpperHalfSpace E → ℝ}
    (hu_reg : ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ) 1 u)
    (hu_sol : P.IsSolution univ u)
    (hlim : Filter.limsup (fun R : ℝ ↦
      ((Real.exp R * supNormGrad 𝓘(ℝ, WithLp 2 (E × ℝ)) (Metric.sphere o R) u : ℝ) : EReal))
      atTop = 0) :
    ∀ x y : UpperHalfSpace E, u x = u y := by
  let J := 𝓘(ℝ, WithLp 2 (E × ℝ))
  have hLI : ∀ (x : UpperHalfSpace E) (a c : TangentSpace J 1),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField c x⟫_ℝ = ⟪a, c⟫_ℝ :=
    (isLeftInvariantMetric_iff J).mp isLeftInvariantMetric_upperHalfSpace
  let φ : Isom J (UpperHalfSpace E) := TauCeti.mulLeftIsom hLI o
  have hφ_one : φ 1 = o := by rw [TauCeti.mulLeftIsom_apply hLI o, mul_one]
  set v : UpperHalfSpace E → ℝ := u ∘ φ
  have hv_reg : ContMDiff J 𝓘(ℝ) 1 v :=
    hu_reg.comp (φ.toDiffeomorph.contMDiff.of_le (by simp))
  have hv_sol : P.IsSolution univ v := by
    rw [← Set.preimage_univ (f := φ)]; exact (isGeometricPDE_iff J).mp hgeom hu_sol φ
  have hleft : IsLeftInvariantPDE P :=
    hgeom.isLeftInvariantPDE isLeftInvariantMetric_upperHalfSpace
  have hv_lim : Filter.limsup (fun R : ℝ ↦
      ((supAdjointNorm J (Metric.ball (1 : UpperHalfSpace E) R) *
        supNormGrad J (Metric.sphere (1 : UpperHalfSpace E) R) v : ℝ) : EReal))
      atTop = 0 := by
    have hev : (fun R : ℝ ↦
        ((supAdjointNorm J (Metric.ball (1 : UpperHalfSpace E) R) *
          supNormGrad J (Metric.sphere (1 : UpperHalfSpace E) R) v : ℝ) : EReal)) =ᶠ[atTop]
        fun R : ℝ ↦ ((Real.exp R * supNormGrad J (Metric.sphere o R) u : ℝ) : EReal) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      rw [supAdjointNorm_ball_upperHalfSpace hdim hR, Real.cosh_add_sinh]
      have hs : supNormGrad J (Metric.sphere (1 : UpperHalfSpace E) R) v =
          supNormGrad J (Metric.sphere o R) u := by
        simpa [v, hφ_one] using supNormGrad_sphere_comp_isom φ (1 : UpperHalfSpace E) R
          (hu_reg.mdifferentiable one_ne_zero)
      rw [hs]
    rwa [Filter.limsup_congr hev]
  have hv_const := eq_const_of_limsup_supAdjointNorm_mul_supNormGrad_eq_zero
    isLeftInvariantMetric_upperHalfSpace hloc hleft hadd hcomp hv_reg hv_sol hv_lim
  intro x y; simpa [v] using hv_const (φ.symm x) (φ.symm y)

/-- Existential constancy form for entire solutions on `UpperHalfSpace E`. -/
theorem exists_eq_const_of_isGeometricPDE_upperHalfSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E)
    {P : ScalarPDE (UpperHalfSpace E)}
    (hloc : IsLocalScalarPDE P)
    (hgeom : IsGeometricPDE 𝓘(ℝ, WithLp 2 (E × ℝ)) P)
    (hadd : IsAddConstInvariantPDE P)
    (hcomp : HasComparisonPrinciple P)
    (o : UpperHalfSpace E) {u : UpperHalfSpace E → ℝ}
    (hu_reg : ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ) 1 u)
    (hu_sol : P.IsSolution univ u)
    (hlim : Filter.limsup (fun R : ℝ ↦
      ((Real.exp R * supNormGrad 𝓘(ℝ, WithLp 2 (E × ℝ)) (Metric.sphere o R) u : ℝ) : EReal))
      atTop = 0) :
    ∃ c : ℝ, ∀ x : UpperHalfSpace E, u x = c :=
  ⟨u o, fun x ↦ eq_const_of_isGeometricPDE_upperHalfSpace hdim hloc hgeom hadd hcomp o hu_reg hu_sol
    hlim x o⟩

/-- On `HypSpace m` (`1 ≤ m`, `n = m + 1 ≥ 2`), any `C¹` entire solution `u` of a local geometric
PDE with additive-constant invariance and comparison principle satisfying
`limsup_{R → ∞} (e^R * sup_{S_R(o)} ‖∇ u‖) = 0` is constant. -/
theorem eq_const_of_isGeometricPDE_hypSpace {m : ℕ} (hm : 1 ≤ m)
    {P : ScalarPDE (HypSpace m)}
    (hloc : IsLocalScalarPDE P)
    (hgeom : IsGeometricPDE (𝓡 (m + 1)) P)
    (hadd : IsAddConstInvariantPDE P)
    (hcomp : let _ : MetricSpace (HypSpace m) :=
        MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
      HasComparisonPrinciple P)
    (o : HypSpace m) {u : HypSpace m → ℝ}
    (hu_reg : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 1 u)
    (hu_sol : P.IsSolution univ u)
    (hlim : let _ : MetricSpace (HypSpace m) :=
        MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
      Filter.limsup (fun R : ℝ ↦
        ((Real.exp R * supNormGrad (𝓡 (m + 1)) (Metric.sphere o R) u : ℝ) : EReal))
        atTop = 0) :
    ∀ x y : HypSpace m, u x = u y := by
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  let Φ := hypToUpperIso m
  let P' : ScalarPDE (UpperHalfSpace (EuclideanSpace ℝ (Fin m))) := isomPullbackPDE Φ.symm P
  set w : UpperHalfSpace (EuclideanSpace ℝ (Fin m)) → ℝ := u ∘ Φ.symm
  have hw_reg : ContMDiff 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) 𝓘(ℝ) 1 w :=
    hu_reg.comp (Φ.symm.toDiffeomorph.contMDiff.of_le (by simp))
  have hw_sol : P'.IsSolution univ w := by
    rw [← Set.preimage_univ (f := Φ.symm)]
    exact (isomPullbackPDE_isSolution_comp Φ.symm).mpr hu_sol
  have hlim' : Filter.limsup (fun R : ℝ ↦
      ((Real.exp R * supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))
        (Metric.sphere (Φ o) R) w : ℝ) : EReal)) atTop = 0 := by
    have heq : (fun R : ℝ ↦
        ((Real.exp R * supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))
          (Metric.sphere (Φ o) R) w : ℝ) : EReal)) =
        fun R : ℝ ↦ ((Real.exp R * supNormGrad (𝓡 (m + 1)) (Metric.sphere o R) u : ℝ) : EReal) := by
      ext R
      have him : (Φ.symm : UpperHalfSpace (EuclideanSpace ℝ (Fin m)) → HypSpace m) ''
          Metric.sphere (Φ o) R = Metric.sphere o R := by
        change (Φ.symm : UpperHalfSpace (EuclideanSpace ℝ (Fin m)) ≃ᵢ HypSpace m) ''
            Metric.sphere (Φ o) R = Metric.sphere o R
        rw [IsometryEquiv.image_sphere, RiemannianIsometry.toIsometryEquiv_symm]
        congr 1
        exact (Φ : HypSpace m ≃ᵢ UpperHalfSpace (EuclideanSpace ℝ (Fin m))).symm_apply_apply o
      have hsup := supNormGrad_comp_riemannianIsometry Φ.symm (S := Metric.sphere (Φ o) R)
        (u := u) fun x _ ↦ hu_reg.mdifferentiable one_ne_zero (Φ.symm x)
      change ((Real.exp R * supNormGrad _ (Metric.sphere (Φ o) R) (u ∘ Φ.symm) : ℝ) : EReal) = _
      rw [hsup, him]
    rwa [heq]
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    simpa [finrank_euclideanSpace_fin] using hm
  have hw_const := eq_const_of_isGeometricPDE_upperHalfSpace hdim
    (isLocalScalarPDE_isomPullbackPDE Φ.symm hloc) (isGeometricPDE_isomPullbackPDE Φ.symm hgeom)
    (isAddConstInvariantPDE_isomPullbackPDE Φ.symm hadd)
    (hasComparisonPrinciple_isomPullbackPDE Φ.symm hcomp) (Φ o) hw_reg hw_sol hlim'
  intro x y; simpa [w] using hw_const (Φ x) (Φ y)

/-- Existential constancy form for entire solutions on `HypSpace m`. -/
theorem exists_eq_const_of_isGeometricPDE_hypSpace {m : ℕ} (hm : 1 ≤ m)
    {P : ScalarPDE (HypSpace m)}
    (hloc : IsLocalScalarPDE P)
    (hgeom : IsGeometricPDE (𝓡 (m + 1)) P)
    (hadd : IsAddConstInvariantPDE P)
    (hcomp : let _ : MetricSpace (HypSpace m) :=
        MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
      HasComparisonPrinciple P)
    (o : HypSpace m) {u : HypSpace m → ℝ}
    (hu_reg : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 1 u)
    (hu_sol : P.IsSolution univ u)
    (hlim : let _ : MetricSpace (HypSpace m) :=
        MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
      Filter.limsup (fun R : ℝ ↦
        ((Real.exp R * supNormGrad (𝓡 (m + 1)) (Metric.sphere o R) u : ℝ) : EReal))
        atTop = 0) :
    ∃ c : ℝ, ∀ x : HypSpace m, u x = c :=
  ⟨u o, fun x ↦ eq_const_of_isGeometricPDE_hypSpace hm hloc hgeom hadd hcomp o hu_reg hu_sol hlim
    x o⟩

end PartOne

/-! ### 2. Part 2 on `HypSpace m`: Explicit Polar Harmonic Function and Gradient Limit -/

section PolarHarmonicDefinition

/-- Ambient smooth Euclidean profile on `ℝ^{m+1}` generating the polar harmonic function:
`v(x) = (C * m / 2) * x₀ * ∫₀¹ t^m / √(1 + t² ‖x‖²) dt`.
For `x = hypPolarOrigin r θ = sinh r • θ`, substituting `t = sinh s / sinh r` gives
`(C * m / 2) * (∫₀ʳ sinh(s)^m ds / sinh(r)^m) * θ₀`. -/
def polarHarmonicAmbient (m : ℕ) (C : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  (C * (m : ℝ) / 2) * x 0 * ∫ t in (0 : ℝ)..1, t ^ m / Real.sqrt (1 + t ^ 2 * ‖x‖ ^ 2)

/-- Polar harmonic function centered at `hypOrigin m`. -/
def polarHarmonicOrigin (m : ℕ) (C : ℝ) (p : HypSpace m) : ℝ :=
  polarHarmonicAmbient m C p.ofWithMetric

/-- Polar harmonic function centered at an arbitrary basepoint `o : HypSpace m`. -/
def polarHarmonicAt (m : ℕ) (C : ℝ) (o p : HypSpace m) : ℝ :=
  polarHarmonicOrigin m C ((TauCeti.Mostow.hypCenterIsom o).symm p)

/-- Smoothness (`C^∞`) of the ambient profile `polarHarmonicAmbient m C` on `ℝ^{m+1}`. -/
theorem contDiff_polarHarmonicAmbient (m : ℕ) (C : ℝ) :
    ContDiff ℝ ∞ (polarHarmonicAmbient m C) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let F : E × ℝ → ℝ := fun xt ↦ xt.2 ^ m / Real.sqrt (1 + xt.2 ^ 2 * ‖xt.1‖ ^ 2)
  have hF_smooth : ContDiff ℝ ∞ F :=
    (contDiff_snd.pow m).div
      (ContDiff.sqrt (contDiff_const.add ((contDiff_snd.pow 2).mul
        ((contDiff_norm_sq ℝ).comp contDiff_fst))) fun _ ↦ by positivity)
      fun _ ↦ Real.sqrt_ne_zero'.mpr (by positivity)
  exact ((contDiff_const.mul (EuclideanSpace.proj 0 : E →L[ℝ] ℝ).contDiff).mul
    hF_smooth.parametric_intervalIntegral)

/-- Smoothness (`C^∞`) of `polarHarmonicOrigin m C` on `HypSpace m`. -/
theorem contMDiff_polarHarmonicOrigin (m : ℕ) (C : ℝ) :
    ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ (polarHarmonicOrigin m C) :=
  (contDiff_polarHarmonicAmbient m C).contMDiff.comp WithMetric.contMDiff_ofWithMetric

/-- Smoothness (`C^∞`) of `polarHarmonicAt m C o` on `HypSpace m`. -/
theorem contMDiff_polarHarmonicAt (m : ℕ) (C : ℝ) (o : HypSpace m) :
    ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ (polarHarmonicAt m C o) :=
  (contMDiff_polarHarmonicOrigin m C).comp (hypCenterIsom o).symm.toDiffeomorph.contMDiff

/-- Radial profile `f_m(r) = (∫₀ʳ sinh(s)^m ds) / sinh(r)^m`. -/
private def radialProfile (m : ℕ) (r : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..r, Real.sinh s ^ m) / Real.sinh r ^ m

/-- Exact polar coordinate evaluation formula for `polarHarmonicOrigin` (`r > 0`). -/
theorem polarHarmonicOrigin_hypPolarOrigin (m : ℕ) (C : ℝ) {r : ℝ} (hr : 0 < r)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    polarHarmonicOrigin m C (hypPolarOrigin r θ) =
      (C * (m : ℝ) / 2) * ((∫ s in (0 : ℝ)..r, Real.sinh s ^ m) / Real.sinh r ^ m) *
        (θ : EuclideanSpace ℝ (Fin (m + 1))) 0 := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hs_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hnorm_x : ‖(hypPolarOrigin r θ).ofWithMetric‖ = Real.sinh r := by
    rw [ofWithMetric_hypPolarOrigin, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos,
      norm_eq_of_mem_sphere θ, mul_one]
  have hx0 : (hypPolarOrigin r θ).ofWithMetric 0 = Real.sinh r * (θ : E) 0 := by
    simp [ofWithMetric_hypPolarOrigin]
  let φ : ℝ → ℝ := fun s ↦ Real.sinh s / Real.sinh r
  let φ' : ℝ → ℝ := fun s ↦ Real.cosh s / Real.sinh r
  let g : ℝ → ℝ := fun t ↦ t ^ m / Real.sqrt (1 + t ^ 2 * Real.sinh r ^ 2)
  have hg_cont : Continuous g := (continuous_pow m).div
    (Continuous.sqrt (continuous_const.add ((continuous_pow 2).mul continuous_const)))
    fun t ↦ Real.sqrt_ne_zero'.mpr (by positivity)
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := r)
    (f := φ) (f' := φ') (g := g)
    (fun s _ ↦ (Real.hasDerivAt_sinh s).div_const (Real.sinh r))
    (Real.continuous_cosh.div_const (Real.sinh r)).continuousOn hg_cont.continuousOn
  rw [show φ 0 = 0 by simp [φ], show φ r = 1 by simp [φ, hs_pos.ne']] at hsub
  have hint_eq : (∫ s in (0 : ℝ)..r, Real.sinh s ^ m) / Real.sinh r ^ (m + 1) =
      ∫ t in (0 : ℝ)..1, g t := by
    rw [← hsub, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr.le] at hs
    have hch_pos : 0 < Real.cosh s := Real.cosh_pos s
    have hsq : Real.sqrt (1 + φ s ^ 2 * Real.sinh r ^ 2) = Real.cosh s := by
      have hid : 1 + φ s ^ 2 * Real.sinh r ^ 2 = Real.cosh s ^ 2 := by
        dsimp only [φ]; field_simp [hs_pos.ne']; linarith [Real.cosh_sq_sub_sinh_sq s]
      rw [hid, Real.sqrt_sq hch_pos.le]
    dsimp only [Function.comp_apply, g, φ, φ']
    rw [hsq, div_pow, pow_succ]; field_simp [hs_pos.ne', hch_pos.ne']
  rw [polarHarmonicOrigin, polarHarmonicAmbient, hnorm_x, hx0]
  change (C * (m : ℝ) / 2) * (Real.sinh r * (θ : E) 0) * (∫ t in (0 : ℝ)..1, g t) =
    (C * (m : ℝ) / 2) * ((∫ s in (0 : ℝ)..r, Real.sinh s ^ m) / Real.sinh r ^ m) * (θ : E) 0
  rw [← hint_eq, pow_succ]; field_simp [hs_pos.ne']

/-- Exact polar coordinate formula for `polarHarmonicAt`:
`v(r, θ) = (C * m / 2) * (∫₀ʳ sinh(s)^m ds / sinh(r)^m) * θ₀`. -/
theorem polarHarmonicAt_hypPolarAt (m : ℕ) (C : ℝ) (o : HypSpace m) {r : ℝ} (hr : 0 < r)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    polarHarmonicAt m C o (hypPolarAt o r θ) =
      (C * (m : ℝ) / 2) * ((∫ s in (0 : ℝ)..r, Real.sinh s ^ m) / Real.sinh r ^ m) *
        (θ : EuclideanSpace ℝ (Fin (m + 1))) 0 := by
  rw [polarHarmonicAt, hypPolarAt_eq_hypCenterIsom, (hypCenterIsom o).symm_apply_apply]
  exact polarHarmonicOrigin_hypPolarOrigin m C hr θ

/-- Value at the pole `o`: `polarHarmonicAt m C o o = 0`. -/
@[simp]
theorem polarHarmonicAt_self (m : ℕ) (C : ℝ) (o : HypSpace m) :
    polarHarmonicAt m C o o = 0 := by
  have h : ((hypCenterIsom o).symm o).ofWithMetric = 0 := by
    have := (hypCenterIsom o).symm_apply_apply (hypOrigin m)
    rw [hypCenterIsom_hypOrigin_apply] at this; rw [this, ofWithMetric_hypOrigin]
  rw [polarHarmonicAt, polarHarmonicOrigin, polarHarmonicAmbient, h]; simp

end PolarHarmonicDefinition

/-! ### 3. Radial ODE, Harmonicity, Boundedness, and Non-Constancy -/

section RadialODEAndHarmonicity

private theorem radialProfile_deriv {m : ℕ} {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialProfile m)
      (1 - (m : ℝ) * (Real.cosh r / Real.sinh r) * radialProfile m r) r := by
  have hs_ne : Real.sinh r ≠ 0 := (Real.sinh_pos_iff.mpr hr).ne'
  have hI_cont : Continuous (fun s : ℝ ↦ Real.sinh s ^ m) := Real.continuous_sinh.pow m
  have hI_deriv : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, Real.sinh s ^ m) (Real.sinh r ^ m) r :=
    intervalIntegral.integral_hasDerivAt_right (hI_cont.intervalIntegrable 0 r)
      (hI_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 r)) hI_cont.continuousAt
  have hden_deriv : HasDerivAt (fun t : ℝ ↦ Real.sinh t ^ m)
      ((m : ℝ) * Real.sinh r ^ (m - 1) * Real.cosh r) r := (Real.hasDerivAt_sinh r).pow m
  have hquot := hI_deriv.div hden_deriv (pow_ne_zero m hs_ne)
  change HasDerivAt (radialProfile m) _ r at hquot
  convert hquot using 1
  dsimp only [radialProfile]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    rw [Nat.succ_sub_one, pow_succ]; field_simp [hs_ne]

private theorem deriv_radialProfile {m : ℕ} {r : ℝ} (hr : 0 < r) :
    deriv (radialProfile m) r = 1 - (m : ℝ) * (Real.cosh r / Real.sinh r) * radialProfile m r :=
  (radialProfile_deriv hr).deriv

private theorem radialProfile_second_deriv {m : ℕ} {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t ↦ 1 - (m : ℝ) * (Real.cosh t / Real.sinh t) * radialProfile m t)
      (-((m : ℝ) * (Real.cosh r / Real.sinh r) *
          (1 - (m : ℝ) * (Real.cosh r / Real.sinh r) * radialProfile m r) -
        (m : ℝ) * (Real.sinh r)⁻¹ ^ 2 * radialProfile m r)) r := by
  have hs_ne : Real.sinh r ≠ 0 := (Real.sinh_pos_iff.mpr hr).ne'
  have hcoth_deriv : HasDerivAt (fun t ↦ Real.cosh t / Real.sinh t) (-(Real.sinh r)⁻¹ ^ 2) r := by
    convert (Real.hasDerivAt_cosh r).div (Real.hasDerivAt_sinh r) hs_ne using 1
    field_simp [hs_ne]
    linarith [Real.cosh_sq_sub_sinh_sq r]
  have hsub := (hasDerivAt_const r (1 : ℝ)).sub
    ((hcoth_deriv.const_mul (m : ℝ)).mul (radialProfile_deriv (m := m) hr))
  convert hsub using 1
  ring

private theorem radialProfile_ode {m : ℕ} {r : ℝ} (hr : 0 < r) :
    deriv (deriv (radialProfile m)) r +
      (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv (radialProfile m) r -
      (m : ℝ) * (Real.sinh r)⁻¹ ^ 2 * radialProfile m r = 0 := by
  have hev : deriv (radialProfile m) =ᶠ[𝓝 r]
      fun t ↦ 1 - (m : ℝ) * (Real.cosh t / Real.sinh t) * radialProfile m t :=
    Eventually.mono (isOpen_Ioi.mem_nhds hr) fun _ ht ↦ deriv_radialProfile ht
  rw [hev.deriv_eq, (radialProfile_second_deriv (m := m) hr).deriv, deriv_radialProfile hr]
  ring

/-- `polarHarmonicOrigin m C` is harmonic everywhere on `HypSpace m`. -/
theorem laplaceBeltrami_polarHarmonicOrigin (m : ℕ) (C : ℝ) (p : HypSpace m) :
    laplaceBeltrami (𝓡 (m + 1)) (polarHarmonicOrigin m C) p = 0 := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S := Metric.sphere (0 : E) 1
  by_cases hp : p = hypOrigin m
  · subst hp
    have hodd : ∀ x : E, polarHarmonicAmbient m C (-x) = -polarHarmonicAmbient m C x := fun x ↦ by
      change (C * (m : ℝ) / 2) * (-x) 0 *
          ∫ t in (0 : ℝ)..1, t ^ m / Real.sqrt (1 + t ^ 2 * ‖-x‖ ^ 2) =
        -((C * (m : ℝ) / 2) * x 0 * ∫ t in (0 : ℝ)..1, t ^ m / Real.sqrt (1 + t ^ 2 * ‖x‖ ^ 2))
      rw [PiLp.neg_apply, norm_neg]; ring
    have hg_smooth : ContDiffAt ℝ 2 (polarHarmonicAmbient m C) 0 :=
      (contDiff_polarHarmonicAmbient m C).contDiffAt.of_le (by simp)
    have hfderiv2_zero : fderiv ℝ (fderiv ℝ (polarHarmonicAmbient m C)) 0 = 0 := by
      have hfg_even : ∀ x : E, fderiv ℝ (polarHarmonicAmbient m C) (-x) =
          fderiv ℝ (polarHarmonicAmbient m C) x := fun x ↦ by
        have hcomp : HasFDerivAt (fun y : E ↦ polarHarmonicAmbient m C (-y))
            ((fderiv ℝ (polarHarmonicAmbient m C) (-x)).comp (-ContinuousLinearMap.id ℝ E)) x :=
          ((contDiff_polarHarmonicAmbient m C).differentiable (by simp) (-x)).hasFDerivAt.comp
            x (hasFDerivAt_id x).neg
        have hneg_comp : HasFDerivAt (fun y : E ↦ -polarHarmonicAmbient m C y)
            (-fderiv ℝ (polarHarmonicAmbient m C) x) x :=
          ((contDiff_polarHarmonicAmbient m C).differentiable (by simp) x).hasFDerivAt.neg
        rw [show (fun y : E ↦ polarHarmonicAmbient m C (-y)) =
          fun y : E ↦ -polarHarmonicAmbient m C y from funext hodd] at hcomp
        ext v
        have hvv := DFunLike.congr_fun (hcomp.unique hneg_comp) v
        simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg] at hvv
        change -(fderiv ℝ (polarHarmonicAmbient m C) (-x) v) =
          -(fderiv ℝ (polarHarmonicAmbient m C) x v) at hvv
        linarith
      have hDF0 : DifferentiableAt ℝ (fderiv ℝ (polarHarmonicAmbient m C)) (0 : E) :=
        ((contDiff_polarHarmonicAmbient m C).fderiv_right (m := 1) (by simp)
          ).differentiable one_ne_zero 0
      have hDF_neg : DifferentiableAt ℝ (fderiv ℝ (polarHarmonicAmbient m C)) (-(0 : E)) := by
        simpa using hDF0
      have hD2 : HasFDerivAt (fun x : E ↦ fderiv ℝ (polarHarmonicAmbient m C) (-x))
          ((fderiv ℝ (fderiv ℝ (polarHarmonicAmbient m C)) 0).comp
            (-ContinuousLinearMap.id ℝ E)) 0 := by
        simpa [Function.comp_def, neg_zero] using hDF_neg.hasFDerivAt.comp 0 (hasFDerivAt_id 0).neg
      rw [show (fun x : E ↦ fderiv ℝ (polarHarmonicAmbient m C) (-x)) =
        fderiv ℝ (polarHarmonicAmbient m C) from funext hfg_even] at hD2
      ext v w
      have hvw := DFunLike.congr_fun (DFunLike.congr_fun (hD2.unique hDF0.hasFDerivAt) v) w
      simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg] at hvw
      change -(fderiv ℝ (fderiv ℝ (polarHarmonicAmbient m C)) 0 v w) =
        fderiv ℝ (fderiv ℝ (polarHarmonicAmbient m C)) 0 v w at hvw
      have hzero : (0 : E →L[ℝ] E →L[ℝ] ℝ) v w = 0 := rfl
      rw [hzero]; linarith
    have hΔ0 : Δ (polarHarmonicAmbient m C) 0 = 0 := by
      rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)) 0]
      simp [iteratedFDeriv_two_apply, hfderiv2_zero]
    rw [show polarHarmonicOrigin m C = polarHarmonicAmbient m C ∘ WithMetric.ofWithMetric from rfl,
      hypSpace_laplaceBeltrami_comp_ofWithMetric_hypOrigin hg_smooth, hΔ0]
  · have hr : 0 < hypDist (hypOrigin m) p := hypDist_pos_iff.mpr (Ne.symm hp)
    set r : ℝ := hypDist (hypOrigin m) p
    set θ : S := hypPolarDir (hypOrigin m) p
    have hu : ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ) 2 (polarHarmonicOrigin m C)
        (hypPolarAt (hypOrigin m) r θ) :=
      (contMDiff_polarHarmonicOrigin m C).contMDiffAt.of_le (by simp)
    conv_lhs => rw [← hypPolarAt_hypDist_hypPolarDir hp]
    rw [laplaceBeltrami_hypPolarAt hr θ hu]
    have hrad_ev : (fun t : ℝ ↦ polarHarmonicOrigin m C (hypPolarAt (hypOrigin m) t θ)) =ᶠ[𝓝 r]
        fun t : ℝ ↦ (C * (m : ℝ) / 2) * (θ : E) 0 * radialProfile m t := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
      rw [hypPolarAt_hypOrigin, polarHarmonicOrigin_hypPolarOrigin m C ht θ]
      change (C * (m : ℝ) / 2) * radialProfile m t * (θ : E) 0 = _
      ring
    have hrad1 : deriv (fun t : ℝ ↦ polarHarmonicOrigin m C (hypPolarAt (hypOrigin m) t θ)) r =
        (C * (m : ℝ) / 2) * (θ : E) 0 * deriv (radialProfile m) r := by
      rw [hrad_ev.deriv_eq, deriv_const_mul _ (radialProfile_deriv hr).differentiableAt]
    have hrad2_ev :
        deriv (fun t : ℝ ↦ polarHarmonicOrigin m C (hypPolarAt (hypOrigin m) t θ)) =ᶠ[𝓝 r]
          fun t : ℝ ↦ (C * (m : ℝ) / 2) * (θ : E) 0 * deriv (radialProfile m) t := by
      filter_upwards [hrad_ev.eventuallyEq_nhds, isOpen_Ioi.mem_nhds hr] with t ht ht_pos
      rw [ht.deriv_eq, deriv_const_mul _ (radialProfile_deriv ht_pos).differentiableAt]
    have hrad2 :
        deriv (deriv (fun t : ℝ ↦ polarHarmonicOrigin m C (hypPolarAt (hypOrigin m) t θ))) r =
          (C * (m : ℝ) / 2) * (θ : E) 0 * deriv (deriv (radialProfile m)) r := by
      rw [hrad2_ev.deriv_eq]
      have hev : deriv (radialProfile m) =ᶠ[𝓝 r]
          fun t ↦ 1 - (m : ℝ) * (Real.cosh t / Real.sinh t) * radialProfile m t :=
        Eventually.mono (isOpen_Ioi.mem_nhds hr) fun _ ht ↦ deriv_radialProfile ht
      exact deriv_const_mul _
        ((radialProfile_second_deriv (m := m) hr).congr_of_eventuallyEq hev).differentiableAt
    have hsph_fn : (fun q : S ↦ polarHarmonicOrigin m C (hypPolarAt (hypOrigin m) r q)) =
        (fun x : E ↦ (C * (m : ℝ) / 2) * radialProfile m r * x 0) ∘ Subtype.val := by
      ext q
      rw [Function.comp_apply, hypPolarAt_hypOrigin, polarHarmonicOrigin_hypPolarOrigin m C hr q]
      rfl
    have hsph_lap : laplaceBeltrami (𝓡 m)
        (fun q : S ↦ polarHarmonicOrigin m C (hypPolarAt (hypOrigin m) r q)) θ =
        -(m : ℝ) * ((C * (m : ℝ) / 2) * radialProfile m r * (θ : E) 0) := by
      let L : E → ℝ := fun x ↦ (C * (m : ℝ) / 2) * radialProfile m r * x 0
      have hL_cd : ContDiffAt ℝ 2 L (θ : E) :=
        (contDiff_const.mul (EuclideanSpace.proj 0 : E →L[ℝ] ℝ).contDiff).contDiffAt
      have hL_hom : ∀ t : ℝ, 0 < t → L (t • (θ : E)) = t ^ 1 * L (θ : E) := fun t _ ↦ by
        change (C * (m : ℝ) / 2) * radialProfile m r * (t * (θ : E) 0) =
          t ^ 1 * ((C * (m : ℝ) / 2) * radialProfile m r * (θ : E) 0)
        ring
      have hL_Δ : Δ L (θ : E) = 0 := by
        have hLin : L = ((C * (m : ℝ) / 2) * radialProfile m r) •
            ((EuclideanSpace.proj 0 : E →L[ℝ] ℝ) : E → ℝ) := funext fun x ↦ by simp [L]
        have hfderiv2 : fderiv ℝ (fderiv ℝ L) (θ : E) = 0 := by
          have h1 : ∀ y : E, fderiv ℝ L y =
              ((C * (m : ℝ) / 2) * radialProfile m r) • (EuclideanSpace.proj 0 : E →L[ℝ] ℝ) :=
            fun y ↦ HasFDerivAt.fderiv <| by
              simpa [hLin] using ((EuclideanSpace.proj 0 : E →L[ℝ] ℝ).hasFDerivAt.const_smul
                ((C * (m : ℝ) / 2) * radialProfile m r))
          rw [funext h1]
          exact (hasFDerivAt_const _ _).fderiv
        rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis L
          (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)) (θ : E)]
        simp [iteratedFDeriv_two_apply, hfderiv2]
      rw [hsph_fn, TauCeti.laplaceBeltrami_comp_coe_sphere_of_homogeneous_of_laplacian_eq_zero
        hL_cd hL_hom hL_Δ]
      push_cast; ring
    rw [hrad1, hrad2, hsph_lap]
    linear_combination ((C * (m : ℝ) / 2) * (θ : E) 0) * radialProfile_ode (m := m) hr

/-- `polarHarmonicAt m C o` solves `laplaceBeltramiPDE` on `univ` for every `m`, `C`, `o`. -/
theorem laplaceBeltramiPDE_isSolution_polarHarmonicAt (m : ℕ) (C : ℝ) (o : HypSpace m) :
    (laplaceBeltramiPDE (𝓡 (m + 1)) (HypSpace m)).IsSolution univ (polarHarmonicAt m C o) := by
  rw [laplaceBeltramiPDE_isSolution_iff]
  intro p _
  refine ⟨(contMDiff_polarHarmonicAt m C o p).of_le (by simp), ?_⟩
  have hcomp := (hypCenterIsom o).symm.laplaceBeltrami_comp
    (φ := polarHarmonicOrigin m C) (x := p)
    ((contMDiff_polarHarmonicOrigin m C).contMDiffAt.of_le (by simp))
  change laplaceBeltrami (𝓡 (m + 1)) (polarHarmonicOrigin m C ∘ ⇑(hypCenterIsom o).symm) p = 0
  rw [hcomp]
  exact laplaceBeltrami_polarHarmonicOrigin m C ((hypCenterIsom o).symm p)

end RadialODEAndHarmonicity

/-! ### 4. Boundedness and Non-Constancy of `polarHarmonicAt` -/

section BoundednessAndNonConstancy

/-- Pointwise bound `|polarHarmonicAmbient m C x| ≤ C / 2` for `1 ≤ m` and `0 ≤ C`. -/
theorem abs_polarHarmonicAmbient_le {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : 0 ≤ C)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    |polarHarmonicAmbient m C x| ≤ C / 2 := by
  by_cases hx : x = 0
  · subst hx
    simp only [polarHarmonicAmbient, PiLp.zero_apply, mul_zero, zero_mul, abs_zero]
    positivity
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hx0_le : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin (m + 1))
    let f : ℝ → ℝ := fun t ↦ t ^ m / Real.sqrt (1 + t ^ 2 * ‖x‖ ^ 2)
    let g : ℝ → ℝ := fun t ↦ t ^ (m - 1) / ‖x‖
    have hf_cont : Continuous f :=
      (continuous_pow m).div
        (Continuous.sqrt (continuous_const.add ((continuous_pow 2).mul continuous_const)))
        fun _ ↦ Real.sqrt_ne_zero'.mpr (by positivity)
    have hg_cont : Continuous g := (continuous_pow (m - 1)).div_const ‖x‖
    have hf_le_g : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ g t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with h0 | ht_pos
      · rw [← h0]
        rcases eq_or_lt_of_le hm with h1 | hm_gt
        · subst h1; simp [f, g]
        · simp [f, g, zero_pow (by omega : m ≠ 0), zero_pow (by omega : m - 1 ≠ 0)]
      · have hmul_le : t * ‖x‖ ≤ Real.sqrt (1 + t ^ 2 * ‖x‖ ^ 2) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          linarith [show (t * ‖x‖) ^ 2 = t ^ 2 * ‖x‖ ^ 2 by ring]
        have htm : t ^ m = t ^ (m - 1) * t := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          rw [Nat.succ_sub_one, pow_succ]
        change t ^ m / Real.sqrt (1 + t ^ 2 * ‖x‖ ^ 2) ≤ t ^ (m - 1) / ‖x‖
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) hx_pos]
        calc t ^ m * ‖x‖ = t ^ (m - 1) * (t * ‖x‖) := by rw [htm]; ring
          _ ≤ t ^ (m - 1) * Real.sqrt (1 + t ^ 2 * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hmul_le (pow_nonneg ht_pos.le _)
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, f t :=
      intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
        div_nonneg (pow_nonneg ht.1 m) (Real.sqrt_nonneg _)
    have hint_le : (∫ t in (0 : ℝ)..1, f t) ≤ 1 / ((m : ℝ) * ‖x‖) := by
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1) hf_le_g
      have hg_eval : (∫ t in (0 : ℝ)..1, g t) = 1 / ((m : ℝ) * ‖x‖) := by
        rw [intervalIntegral.integral_div, integral_pow, one_pow, zero_pow (by omega), sub_zero,
          show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) from by exact_mod_cast Nat.sub_add_cancel hm,
          div_div]
      exact hmono.trans_eq hg_eval
    rw [polarHarmonicAmbient, abs_mul, abs_mul, abs_div,
      abs_of_nonneg (mul_nonneg hC (by positivity)), abs_of_pos two_pos, abs_of_nonneg hint_nn]
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hx0_le (by positivity)) hint_le hint_nn
      (by positivity : 0 ≤ (C * (m : ℝ) / 2) * ‖x‖)
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    exact hprod.trans_eq (by field_simp [hm_ne, hx_pos.ne'])

/-- Pointwise bound `|polarHarmonicAt m C o p| ≤ C / 2` for `1 ≤ m` and `0 ≤ C`. -/
theorem abs_polarHarmonicAt_le {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : 0 ≤ C) (o p : HypSpace m) :
    |polarHarmonicAt m C o p| ≤ C / 2 :=
  abs_polarHarmonicAmbient_le hm hC _

/-- Global boundedness of `polarHarmonicAt m C o` for `1 ≤ m` and `0 ≤ C`. -/
theorem isBounded_range_polarHarmonicAt {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : 0 ≤ C) (o : HypSpace m) :
    Bornology.IsBounded (Set.range (polarHarmonicAt m C o)) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨C / 2, fun _ ⟨p, hp⟩ ↦ ?_⟩
  subst hp; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact abs_polarHarmonicAt_le hm hC o p

/-- Non-constancy of `polarHarmonicAt m C o` for `1 ≤ m` and `0 < C`. -/
theorem exists_ne_polarHarmonicAt {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : 0 < C)
    (o : HypSpace m) :
    ∃ p q : HypSpace m, polarHarmonicAt m C o p ≠ polarHarmonicAt m C o q := by
  let θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨o, hypPolarAt o 1 θ₀, ne_of_lt ?_⟩
  rw [polarHarmonicAt_self, polarHarmonicAt_hypPolarAt m C o one_pos θ₀]
  have hθ0 : (θ₀ : EuclideanSpace ℝ (Fin (m + 1))) 0 = 1 := by simp [θ₀]
  have hint_pos : 0 < ∫ s in (0 : ℝ)..1, Real.sinh s ^ m :=
    intervalIntegral.integral_pos zero_lt_one (Real.continuous_sinh.pow m).continuousOn
      (fun s hs ↦ pow_nonneg (Real.sinh_nonneg_iff.mpr hs.1.le) m)
      ⟨1, right_mem_Icc.mpr zero_le_one, pow_pos (Real.sinh_pos_iff.mpr one_pos) m⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [hθ0, mul_one]
  exact mul_pos (by positivity) (div_pos hint_pos (pow_pos (Real.sinh_pos_iff.mpr one_pos) m))

end BoundednessAndNonConstancy

/-! ### 5. Exact Polar Gradient Formula and Dimension `n = 2` Identity -/

section PolarGradient

/-- Exact polar gradient norm formula:
`‖∇ v(r, θ)‖² = (C * m / 2)² * ((1 - m * coth r * f_m r)² θ₀² + (f_m r / sinh r)² (1 - θ₀²))`. -/
theorem norm_sq_mgradient_polarHarmonicAt_hypPolarAt (m : ℕ) (C : ℝ) (o : HypSpace m)
    {r : ℝ} (hr : 0 < r) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    let fm := (∫ s in (0 : ℝ)..r, Real.sinh s ^ m) / Real.sinh r ^ m
    ‖mgradient (𝓡 (m + 1)) (polarHarmonicAt m C o) (hypPolarAt o r θ)‖ ^ 2 =
      (C * (m : ℝ) / 2) ^ 2 *
        ((1 - (m : ℝ) * (Real.cosh r / Real.sinh r) * fm) ^ 2 *
            (θ : EuclideanSpace ℝ (Fin (m + 1))) 0 ^ 2 +
          (fm / Real.sinh r) ^ 2 *
            (1 - (θ : EuclideanSpace ℝ (Fin (m + 1))) 0 ^ 2)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S := Metric.sphere (0 : E) 1
  rw [norm_sq_mgradient_hypPolarAt hr θ
    ((contMDiff_polarHarmonicAt m C o).mdifferentiableAt (by simp))]
  have hrad_ev : (fun t : ℝ ↦ polarHarmonicAt m C o (hypPolarAt o t θ)) =ᶠ[𝓝 r]
      fun t : ℝ ↦ (C * (m : ℝ) / 2) * (θ : E) 0 * radialProfile m t := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    rw [polarHarmonicAt_hypPolarAt m C o ht θ]
    change (C * (m : ℝ) / 2) * radialProfile m t * (θ : E) 0 = _; ring
  have hrad : deriv (fun t : ℝ ↦ polarHarmonicAt m C o (hypPolarAt o t θ)) r =
      (C * (m : ℝ) / 2) * (θ : E) 0 *
        (1 - (m : ℝ) * (Real.cosh r / Real.sinh r) * radialProfile m r) := by
    rw [hrad_ev.deriv_eq, deriv_const_mul _ (radialProfile_deriv hr).differentiableAt,
      deriv_radialProfile hr]
  let c : ℝ := (C * (m : ℝ) / 2) * radialProfile m r
  have hsph_fn : (fun q : S ↦ polarHarmonicAt m C o (hypPolarAt o r q)) =
      c • fun q : S ↦ ⟪EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), (q : E)⟫_ℝ := by
    ext q
    rw [Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_left, conj_trivial, one_mul,
      polarHarmonicAt_hypPolarAt m C o hr q]; rfl
  have hsph_sq : ‖mgradient (𝓡 m) (fun q : S ↦ polarHarmonicAt m C o (hypPolarAt o r q)) θ‖ ^ 2 =
      c ^ 2 * (1 - (θ : E) 0 ^ 2) := by
    rw [hsph_fn, mgradient_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      TauCeti.norm_mgradient_inner_coe_sphere_sq (n := m) (EuclideanSpace.single 0 (1 : ℝ)) θ]
    simp only [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    rw [EuclideanSpace.norm_eq]
    simp [Finset.sum_eq_single (0 : Fin (m + 1))]
  rw [hrad, hsph_sq]
  dsimp only [c, div_eq_mul_inv, radialProfile]
  ring

private theorem radialProfile_one (r : ℝ) :
    radialProfile 1 r = (Real.cosh r - 1) / Real.sinh r := by
  have hI : (∫ s in (0 : ℝ)..r, Real.sinh s ^ 1) = Real.cosh r - 1 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) r, HasDerivAt Real.cosh (Real.sinh s ^ 1) s := fun s _ ↦
      by simpa only [pow_one] using Real.hasDerivAt_cosh s
    simpa [Real.cosh_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sinh.pow 1).continuousOn.intervalIntegrable)
  simp only [radialProfile, pow_one] at hI ⊢
  exact congrArg (· / Real.sinh r) hI

private theorem one_sub_coth_mul_radialProfile_one {r : ℝ} (hs : Real.sinh r ≠ 0) :
    1 - (1 : ℝ) * (Real.cosh r / Real.sinh r) * radialProfile 1 r = 1 / (1 + Real.cosh r) := by
  have h1ch : 1 + Real.cosh r ≠ 0 := by linarith [Real.cosh_pos r]
  have hhid : Real.cosh r ^ 2 - 1 = Real.sinh r ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq r]
  rw [radialProfile_one]
  field_simp [hs, h1ch]
  calc (Real.sinh r ^ 2 - Real.cosh r * (Real.cosh r - 1)) * (1 + Real.cosh r)
      = (Real.sinh r ^ 2 - (Real.cosh r ^ 2 - 1) + (Real.cosh r - 1)) * (1 + Real.cosh r) := by
          ring
    _ = (Real.cosh r - 1) * (1 + Real.cosh r) := by rw [hhid]; ring
    _ = Real.cosh r ^ 2 - 1 := by ring
    _ = Real.sinh r ^ 2 := hhid

private theorem radialProfile_one_div_sinh {r : ℝ} (hs : Real.sinh r ≠ 0) :
    radialProfile 1 r / Real.sinh r = 1 / (1 + Real.cosh r) := by
  have h1ch : 1 + Real.cosh r ≠ 0 := by linarith [Real.cosh_pos r]
  rw [radialProfile_one]
  field_simp [hs, h1ch]
  linarith [Real.cosh_sq_sub_sinh_sq r]

/-- Exact polar gradient norm in dimension `n = 2` (`m = 1`): for `r > 0` and `0 ≤ C`,
`‖∇ v(r, θ)‖ = C / (2 * (1 + cosh r))`. -/
theorem norm_mgradient_polarHarmonicAt_dim_two_polar {C : ℝ} (hC : 0 ≤ C) (o : HypSpace 1)
    {r : ℝ} (hr : 0 < r) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖mgradient (𝓡 2) (polarHarmonicAt 1 C o) (hypPolarAt o r θ)‖ =
      C / (2 * (1 + Real.cosh r)) := by
  have hs_ne : Real.sinh r ≠ 0 := (Real.sinh_pos_iff.mpr hr).ne'
  have hsq : ‖mgradient (𝓡 2) (polarHarmonicAt 1 C o) (hypPolarAt o r θ)‖ ^ 2 =
      (C / (2 * (1 + Real.cosh r))) ^ 2 := by
    have hg := norm_sq_mgradient_polarHarmonicAt_hypPolarAt 1 C o hr θ
    dsimp only at hg
    change _ = (C * ((1 : ℕ) : ℝ) / 2) ^ 2 *
      ((1 - ((1 : ℕ) : ℝ) * (Real.cosh r / Real.sinh r) * radialProfile 1 r) ^ 2 *
          (θ : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
        (radialProfile 1 r / Real.sinh r) ^ 2 *
          (1 - (θ : EuclideanSpace ℝ (Fin 2)) 0 ^ 2)) at hg
    have h1ch : 1 + Real.cosh r ≠ 0 := by linarith [Real.cosh_pos r]
    rw [hg, Nat.cast_one, one_sub_coth_mul_radialProfile_one hs_ne,
      radialProfile_one_div_sinh hs_ne]
    field_simp [h1ch]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Exact gradient norm at the pole `o` in dimension `n = 2` (`m = 1`): `‖∇ v(o)‖ = C / 4`. -/
theorem norm_mgradient_polarHarmonicAt_dim_two_self {C : ℝ} (hC : 0 ≤ C) (o : HypSpace 1) :
    ‖mgradient (𝓡 2) (polarHarmonicAt 1 C o) o‖ = C / 4 := by
  let θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hγ_cont : ContinuousAt (fun r ↦ hypPolarAt o r θ₀) 0 :=
    ((contMDiff_hypPolarAt o).continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hgrad_cont : Continuous (fun p : HypSpace 1 ↦ ‖mgradient (𝓡 2) (polarHarmonicAt 1 C o) p‖) :=
    TauCeti.Manifold.continuous_norm_mgradient ((contMDiff_polarHarmonicAt 1 C o).of_le (by simp))
  have hlhs : Tendsto (fun r : ℝ ↦ ‖mgradient (𝓡 2) (polarHarmonicAt 1 C o) (hypPolarAt o r θ₀)‖)
      (𝓝[>] 0) (𝓝 ‖mgradient (𝓡 2) (polarHarmonicAt 1 C o) o‖) := by
    have hcomp := (hgrad_cont.continuousAt (x := o)).tendsto.comp
      (show Tendsto (fun r ↦ hypPolarAt o r θ₀) (𝓝 0) (𝓝 o) from by
        convert hγ_cont.tendsto using 2
        exact (hypPolarAt_zero o θ₀).symm)
    exact hcomp.mono_left nhdsWithin_le_nhds
  have hrhs : Tendsto (fun r : ℝ ↦ C / (2 * (1 + Real.cosh r))) (𝓝[>] 0)
      (𝓝 (C / (2 * (1 + Real.cosh 0)))) :=
    (tendsto_const_nhds.div
      (tendsto_const_nhds.mul (tendsto_const_nhds.add Real.continuous_cosh.continuousAt.tendsto))
      (by norm_num [Real.cosh_zero])).mono_left nhdsWithin_le_nhds
  have hev : (fun r : ℝ ↦ ‖mgradient (𝓡 2) (polarHarmonicAt 1 C o) (hypPolarAt o r θ₀)‖) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ C / (2 * (1 + Real.cosh r)) :=
    Eventually.mono self_mem_nhdsWithin fun _ (hr : 0 < _) ↦
      norm_mgradient_polarHarmonicAt_dim_two_polar hC o hr θ₀
  have heq := tendsto_nhds_unique (hlhs.congr' hev) hrhs
  rw [Real.cosh_zero] at heq; linarith

/-- Exact dimension `n = 2` (`m = 1`) gradient norm everywhere:
`‖∇ v(p)‖ = C / (2 * (1 + cosh(dist o p)))` for all `p : HypSpace 1`. -/
theorem norm_mgradient_polarHarmonicAt_dim_two {C : ℝ} (hC : 0 ≤ C) (o p : HypSpace 1) :
    ‖mgradient (𝓡 2) (polarHarmonicAt 1 C o) p‖ = C / (2 * (1 + Real.cosh (hypDist o p))) := by
  by_cases hp : p = o
  · subst hp
    rw [hypDist_self, Real.cosh_zero, norm_mgradient_polarHarmonicAt_dim_two_self hC p]
    ring
  · have hr : 0 < hypDist o p := hypDist_pos_iff.mpr (Ne.symm hp)
    conv_lhs => rw [← hypPolarAt_hypDist_hypPolarDir hp]
    exact norm_mgradient_polarHarmonicAt_dim_two_polar hC o hr (hypPolarDir o p)

end PolarGradient

/-! ### 6. Spherical Supremum `supNormGrad` and Exact Limit `C` for All `m ≥ 1` -/

section SphereSupAndLimit

/-- Exact value of `supNormGrad` on `Metric.sphere o R` (`0 < R`, `1 ≤ m`, `0 ≤ C`). -/
theorem supNormGrad_sphere_polarHarmonicAt {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : 0 ≤ C)
    (o : HypSpace m) {R : ℝ} (hR : 0 < R) :
    let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
    let fm := (∫ s in (0 : ℝ)..R, Real.sinh s ^ m) / Real.sinh R ^ m
    supNormGrad (𝓡 (m + 1)) (Metric.sphere o R) (polarHarmonicAt m C o) =
      (C * (m : ℝ) / 2) *
        max |1 - (m : ℝ) * (Real.cosh R / Real.sinh R) * fm| (fm / Real.sinh R) := by
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  dsimp only
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S := Metric.sphere (0 : E) 1
  set A : ℝ := 1 - (m : ℝ) * (Real.cosh R / Real.sinh R) * radialProfile m R
  set B : ℝ := radialProfile m R / Real.sinh R
  have hS_pos : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
  have hB_nonneg : 0 ≤ B := div_nonneg (div_nonneg (intervalIntegral.integral_nonneg hR.le
    fun s hs ↦ pow_nonneg (Real.sinh_nonneg_iff.mpr hs.1) m) (pow_nonneg hS_pos.le m)) hS_pos.le
  set K : ℝ := (C * (m : ℝ) / 2) * max |A| B
  have hK_nonneg : 0 ≤ K := by positivity
  have hsingle_mem : ∀ i : Fin (m + 1), EuclideanSpace.single i (1 : ℝ) ∈ S := fun i ↦ by
    change EuclideanSpace.single i (1 : ℝ) ∈ Metric.sphere (0 : E) 1
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]
  let θ₀ : S := ⟨EuclideanSpace.single 0 1, hsingle_mem 0⟩
  let θ₁ : S := ⟨EuclideanSpace.single ⟨1, by omega⟩ 1, hsingle_mem ⟨1, by omega⟩⟩
  have hp₀_mem : hypPolarAt o R θ₀ ∈ Metric.sphere o R := by
    rw [Metric.mem_sphere, dist_comm, hypDist_eq_dist, hypDist_hypPolarAt hR.le]
  have hp₁_mem : hypPolarAt o R θ₁ ∈ Metric.sphere o R := by
    rw [Metric.mem_sphere, dist_comm, hypDist_eq_dist, hypDist_hypPolarAt hR.le]
  have hp₀_norm : ‖mgradient (𝓡 (m + 1)) (polarHarmonicAt m C o) (hypPolarAt o R θ₀)‖ =
      (C * (m : ℝ) / 2) * |A| := by
    have hsq := norm_sq_mgradient_polarHarmonicAt_hypPolarAt m C o hR θ₀
    rw [show (θ₀ : E) 0 = 1 from by simp [θ₀]] at hsq
    have hsq' : ‖mgradient (𝓡 (m + 1)) (polarHarmonicAt m C o) (hypPolarAt o R θ₀)‖ ^ 2 =
        ((C * (m : ℝ) / 2) * |A|) ^ 2 := by
      rw [hsq]; change (C * (m : ℝ) / 2) ^ 2 * (A ^ 2 * 1 ^ 2 + B ^ 2 * (1 - 1 ^ 2)) = _
      rw [mul_pow, sq_abs]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq'
  have hp₁_norm : ‖mgradient (𝓡 (m + 1)) (polarHarmonicAt m C o) (hypPolarAt o R θ₁)‖ =
      (C * (m : ℝ) / 2) * B := by
    have hsq := norm_sq_mgradient_polarHarmonicAt_hypPolarAt m C o hR θ₁
    rw [show (θ₁ : E) 0 = 0 from by simp [θ₁]] at hsq
    have hsq' : ‖mgradient (𝓡 (m + 1)) (polarHarmonicAt m C o) (hypPolarAt o R θ₁)‖ ^ 2 =
        ((C * (m : ℝ) / 2) * B) ^ 2 := by
      rw [hsq]; change (C * (m : ℝ) / 2) ^ 2 * (A ^ 2 * 0 ^ 2 + B ^ 2 * (1 - 0 ^ 2)) = _
      rw [mul_pow]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq'
  have hpt_le : ∀ p ∈ Metric.sphere o R,
      ‖mgradient (𝓡 (m + 1)) (polarHarmonicAt m C o) p‖ ≤ K := fun p hp ↦ by
    have hp_dist : hypDist o p = R := by
      simpa [Metric.mem_sphere, dist_comm, hypDist_eq_dist] using hp
    have hp_ne : p ≠ o := (hypDist_pos_iff (x := o) (y := p)).mp (by rw [hp_dist]; exact hR) |>.symm
    set θ : S := hypPolarDir o p
    have hp_pol : hypPolarAt o R θ = p := by
      rw [← hp_dist]; exact hypPolarAt_hypDist_hypPolarDir hp_ne
    have hθ_le : |(θ : E) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere θ] using
        PiLp.norm_apply_le (θ : E) (0 : Fin (m + 1))
    have hθ_sq_le : (θ : E) 0 ^ 2 ≤ 1 := by
      rw [← sq_abs ((θ : E) 0)]; nlinarith [abs_nonneg ((θ : E) 0)]
    have hsq_le : ‖mgradient (𝓡 (m + 1)) (polarHarmonicAt m C o) p‖ ^ 2 ≤ K ^ 2 := by
      rw [← hp_pol, norm_sq_mgradient_polarHarmonicAt_hypPolarAt m C o hR θ]
      change (C * (m : ℝ) / 2) ^ 2 * (A ^ 2 * (θ : E) 0 ^ 2 + B ^ 2 * (1 - (θ : E) 0 ^ 2)) ≤ _
      have hM_A : A ^ 2 ≤ (max |A| B) ^ 2 :=
        (sq_abs A).symm ▸ pow_le_pow_left₀ (abs_nonneg A) (le_max_left _ _) 2
      have hM_B : B ^ 2 ≤ (max |A| B) ^ 2 := pow_le_pow_left₀ hB_nonneg (le_max_right _ _) 2
      have hcomb : A ^ 2 * (θ : E) 0 ^ 2 + B ^ 2 * (1 - (θ : E) 0 ^ 2) ≤ (max |A| B) ^ 2 := by
        calc A ^ 2 * (θ : E) 0 ^ 2 + B ^ 2 * (1 - (θ : E) 0 ^ 2)
            ≤ (max |A| B) ^ 2 * (θ : E) 0 ^ 2 + (max |A| B) ^ 2 * (1 - (θ : E) 0 ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_right hM_A (sq_nonneg _))
                (mul_le_mul_of_nonneg_right hM_B (sub_nonneg.mpr hθ_sq_le))
          _ = (max |A| B) ^ 2 := by ring
      rw [show K ^ 2 = (C * (m : ℝ) / 2) ^ 2 * (max |A| B) ^ 2 by dsimp only [K]; ring]
      exact mul_le_mul_of_nonneg_left hcomb (sq_nonneg _)
    exact (abs_le_of_sq_le_sq' hsq_le hK_nonneg).2
  have hbdd : BddAbove ((fun p ↦ ‖mgradient (𝓡 (m + 1)) (polarHarmonicAt m C o) p‖) ''
      Metric.sphere o R) := ⟨K, by rintro _ ⟨p, hp, rfl⟩; exact hpt_le p hp⟩
  rw [supNormGrad_def]
  apply le_antisymm
  · exact csSup_le ⟨_, Set.mem_image_of_mem _ hp₀_mem⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hpt_le p hp)
  · have hmax : (C * (m : ℝ) / 2) * max |A| B =
        max ((C * (m : ℝ) / 2) * |A|) ((C * (m : ℝ) / 2) * B) :=
      mul_max_of_nonneg |A| B (by positivity)
    change K ≤ _
    dsimp only [K]
    rw [hmax]
    exact max_le (hp₀_norm ▸ le_csSup hbdd (Set.mem_image_of_mem _ hp₀_mem))
      (hp₁_norm ▸ le_csSup hbdd (Set.mem_image_of_mem _ hp₁_mem))

private def radialG (m : ℕ) (r : ℝ) : ℝ :=
  Real.sinh r ^ (m - 1) * Real.cosh r - (m : ℝ) * ∫ s in (0 : ℝ)..r, Real.sinh s ^ m

private theorem radialG_zero {m : ℕ} (hm : 2 ≤ m) : radialG m 0 = 0 := by
  simp [radialG, Real.sinh_zero, zero_pow (by omega : m - 1 ≠ 0)]

private theorem radialG_hasDerivAt {m : ℕ} (hm : 2 ≤ m) (r : ℝ) :
    HasDerivAt (radialG m) ((m - 1 : ℝ) * Real.sinh r ^ (m - 2)) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sinh t ^ (m - 1))
      (((m - 1 : ℕ) : ℝ) * Real.sinh r ^ (m - 2) * Real.cosh r) r := by
    have hp := (Real.hasDerivAt_sinh r).pow (m - 1)
    rwa [show m - 1 - 1 = m - 2 by omega] at hp
  have hI_cont : Continuous (fun s : ℝ ↦ Real.sinh s ^ m) := Real.continuous_sinh.pow m
  have hI : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * ∫ s in (0 : ℝ)..t, Real.sinh s ^ m)
      ((m : ℝ) * Real.sinh r ^ m) r :=
    (intervalIntegral.integral_hasDerivAt_right (hI_cont.intervalIntegrable 0 r)
      (hI_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 r))
      hI_cont.continuousAt).const_mul (m : ℝ)
  have hsub := (h1.mul (Real.hasDerivAt_cosh r)).sub hI
  change HasDerivAt (radialG m) _ r at hsub
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    have h := congrArg (Nat.cast (R := ℝ)) (by omega : m - 1 + 1 = m)
    push_cast at h; linarith
  have hm_pow : Real.sinh r ^ m = Real.sinh r ^ (m - 2) * Real.sinh r ^ 2 := by
    rw [← pow_add, show m - 2 + 2 = m by omega]
  have hm1_pow : Real.sinh r ^ (m - 1) * Real.sinh r = Real.sinh r ^ (m - 2) * Real.sinh r ^ 2 := by
    rw [← pow_succ, ← pow_add, show m - 1 + 1 = m - 2 + 2 by omega]
  have hch_sq : Real.cosh r ^ 2 = 1 + Real.sinh r ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq r]
  convert hsub using 1
  rw [hm1_cast, hm_pow, hm1_pow]
  calc ((m : ℝ) - 1) * Real.sinh r ^ (m - 2)
      = ((m : ℝ) - 1) * Real.sinh r ^ (m - 2) * (1 + Real.sinh r ^ 2) +
          Real.sinh r ^ (m - 2) * Real.sinh r ^ 2 -
          (m : ℝ) * (Real.sinh r ^ (m - 2) * Real.sinh r ^ 2) := by ring
    _ = ((m : ℝ) - 1) * Real.sinh r ^ (m - 2) * Real.cosh r * Real.cosh r +
          Real.sinh r ^ (m - 2) * Real.sinh r ^ 2 -
          (m : ℝ) * (Real.sinh r ^ (m - 2) * Real.sinh r ^ 2) := by
          rw [mul_assoc _ (Real.cosh r) (Real.cosh r), ← sq, hch_sq]

private theorem radialG_bounds {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ radialG m r ∧ radialG m r ≤ ((m : ℝ) - 1) * r * Real.sinh r ^ (m - 2) := by
  have hcont : Continuous (fun s : ℝ ↦ ((m : ℝ) - 1) * Real.sinh s ^ (m - 2)) :=
    continuous_const.mul (Real.continuous_sinh.pow (m - 2))
  have hftc : radialG m r = ∫ s in (0 : ℝ)..r, ((m : ℝ) - 1) * Real.sinh s ^ (m - 2) := by
    simpa [radialG_zero hm] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ radialG_hasDerivAt hm s) (hcont.intervalIntegrable 0 r)).symm
  rw [hftc]
  have hm1_nonneg : 0 ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  refine ⟨intervalIntegral.integral_nonneg hr fun s hs ↦
      mul_nonneg hm1_nonneg (pow_nonneg (Real.sinh_nonneg_iff.mpr hs.1) (m - 2)), ?_⟩
  have hle := intervalIntegral.integral_mono_on hr (hcont.intervalIntegrable 0 r)
    (intervalIntegrable_const (μ := MeasureTheory.volume)) fun s hs ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr hs.1)
        (Real.sinh_strictMono.monotone hs.2) (m - 2)) hm1_nonneg
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  exact hle.trans_eq (by ring)

private def radialH (m : ℕ) (r : ℝ) : ℝ :=
  Real.sinh r ^ (m + 1) - (m : ℝ) * Real.cosh r * ∫ s in (0 : ℝ)..r, Real.sinh s ^ m

private theorem radialH_zero (m : ℕ) : radialH m 0 = 0 := by simp [radialH, Real.sinh_zero]

private theorem radialH_hasDerivAt {m : ℕ} (hm : 1 ≤ m) (r : ℝ) :
    HasDerivAt (radialH m) (Real.sinh r * radialG m r) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sinh t ^ (m + 1))
      ((m + 1 : ℝ) * Real.sinh r ^ m * Real.cosh r) r := by
    convert (Real.hasDerivAt_sinh r).pow (m + 1) using 1
    simp [Nat.cast_add, Nat.cast_one]
  have hI_cont : Continuous (fun s : ℝ ↦ Real.sinh s ^ m) := Real.continuous_sinh.pow m
  have hI : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.sinh s ^ m) (Real.sinh r ^ m) r :=
    intervalIntegral.integral_hasDerivAt_right (hI_cont.intervalIntegrable 0 r)
      (hI_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 r)) hI_cont.continuousAt
  have hsub := h1.sub (((Real.hasDerivAt_cosh r).const_mul (m : ℝ)).mul hI)
  change HasDerivAt (radialH m) _ r at hsub
  convert hsub using 1
  have hm_pow : Real.sinh r * Real.sinh r ^ (m - 1) = Real.sinh r ^ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Nat.succ_sub_one, ← pow_succ']
  dsimp only [radialG]; rw [mul_sub, ← mul_assoc, hm_pow]; ring

private theorem radialH_bounds {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ radialH m r ∧ radialH m r ≤ ((m : ℝ) - 1) * r ^ 2 * Real.sinh r ^ (m - 1) := by
  have hG_cont : Continuous (radialG m) :=
    ((Real.continuous_sinh.pow (m - 1)).mul Real.continuous_cosh).sub
      (continuous_const.mul (intervalIntegral.continuous_primitive
        (fun _ _ ↦ (Real.continuous_sinh.pow m).continuousOn.intervalIntegrable) 0))
  have hcont : Continuous (fun s : ℝ ↦ Real.sinh s * radialG m s) :=
    Real.continuous_sinh.mul hG_cont
  have hftc : radialH m r = ∫ s in (0 : ℝ)..r, Real.sinh s * radialG m s := by
    simpa [radialH_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ radialH_hasDerivAt (by omega : 1 ≤ m) s) (hcont.intervalIntegrable 0 r)).symm
  rw [hftc]
  refine ⟨intervalIntegral.integral_nonneg hr fun s hs ↦
      mul_nonneg (Real.sinh_nonneg_iff.mpr hs.1) (radialG_bounds hm hs.1).1, ?_⟩
  have hm1_nonneg : 0 ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm1_pow : Real.sinh r * Real.sinh r ^ (m - 2) = Real.sinh r ^ (m - 1) := by
    rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
  have hmono : ∀ s ∈ Icc (0 : ℝ) r,
      Real.sinh s * radialG m s ≤ ((m : ℝ) - 1) * r * Real.sinh r ^ (m - 1) := fun s hs ↦ by
    have hs_sinh : Real.sinh s ≤ Real.sinh r := Real.sinh_strictMono.monotone hs.2
    calc Real.sinh s * radialG m s
        ≤ Real.sinh s * (((m : ℝ) - 1) * s * Real.sinh s ^ (m - 2)) :=
          mul_le_mul_of_nonneg_left (radialG_bounds hm hs.1).2 (Real.sinh_nonneg_iff.mpr hs.1)
      _ ≤ Real.sinh r * (((m : ℝ) - 1) * r * Real.sinh r ^ (m - 2)) :=
          mul_le_mul hs_sinh
            (mul_le_mul (mul_le_mul_of_nonneg_left hs.2 hm1_nonneg)
              (pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr hs.1) hs_sinh (m - 2))
              (pow_nonneg (Real.sinh_nonneg_iff.mpr hs.1) _) (mul_nonneg hm1_nonneg hr))
            (mul_nonneg (mul_nonneg hm1_nonneg hs.1) (pow_nonneg (Real.sinh_nonneg_iff.mpr hs.1) _))
            (Real.sinh_nonneg_iff.mpr hr)
      _ = ((m : ℝ) - 1) * r * Real.sinh r ^ (m - 1) := by rw [← hm1_pow]; ring
  have hle := intervalIntegral.integral_mono_on hr (hcont.intervalIntegrable 0 r)
    (intervalIntegrable_const (μ := MeasureTheory.volume)) hmono
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  exact hle.trans_eq (by ring)

private theorem tendsto_exp_neg_two_mul :
    Tendsto (fun R : ℝ ↦ Real.exp (-2 * R)) atTop (𝓝 0) := by
  simpa [Function.comp_def, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)

private theorem tendsto_exp_div_sinh_atTop :
    Tendsto (fun R : ℝ ↦ Real.exp R / Real.sinh R) atTop (𝓝 2) := by
  have hev : (fun R : ℝ ↦ Real.exp R / Real.sinh R) =ᶠ[atTop]
      fun R : ℝ ↦ 2 / (1 - Real.exp (-2 * R)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R _
    have hden : 1 - Real.exp (-2 * R) ≠ 0 := by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * R < 0)]
    rw [Real.sinh_eq, Real.exp_neg,
      show Real.exp (-2 * R) = (Real.exp R)⁻¹ ^ 2 by
        rw [show (-2 * R : ℝ) = -(R + R) by ring, Real.exp_neg, Real.exp_add]; ring]
    field_simp [(Real.exp_pos R).ne', hden]
  have hden_lim : Tendsto (fun R : ℝ ↦ 1 - Real.exp (-2 * R)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_two_mul
  have hlim : Tendsto (fun R : ℝ ↦ 2 / (1 - Real.exp (-2 * R))) atTop (𝓝 2) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul (hden_lim.inv₀ one_ne_zero)
  exact hlim.congr' hev.symm

private theorem tendsto_exp_div_one_add_cosh_atTop :
    Tendsto (fun R : ℝ ↦ Real.exp R / (2 * (1 + Real.cosh R))) atTop (𝓝 1) := by
  have hev : (fun R : ℝ ↦ Real.exp R / (2 * (1 + Real.cosh R))) =ᶠ[atTop]
      fun R : ℝ ↦ 1 / (1 + 2 * Real.exp (-R) + Real.exp (-2 * R)) := by
    filter_upwards with R
    rw [Real.cosh_eq, Real.exp_neg,
      show Real.exp (-2 * R) = (Real.exp R)⁻¹ ^ 2 by
        rw [show (-2 * R : ℝ) = -(R + R) by ring, Real.exp_neg, Real.exp_add]; ring]
    field_simp [(Real.exp_pos R).ne']; ring
  have hden : Tendsto (fun R : ℝ ↦ 1 + 2 * Real.exp (-R) + Real.exp (-2 * R)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul Real.tendsto_exp_neg_atTop_nhds_zero)).add
      tendsto_exp_neg_two_mul
  have hlim :
      Tendsto (fun R : ℝ ↦ 1 / (1 + 2 * Real.exp (-R) + Real.exp (-2 * R))) atTop (𝓝 1) := by
    simpa [one_div] using hden.inv₀ one_ne_zero
  exact hlim.congr' hev.symm

private theorem tendsto_pow_mul_exp_div_sinh_sq {k : ℕ} :
    Tendsto (fun R : ℝ ↦ R ^ k * Real.exp R / Real.sinh R ^ 2) atTop (𝓝 0) := by
  have hev : (fun R : ℝ ↦ R ^ k * Real.exp R / Real.sinh R ^ 2) =ᶠ[atTop]
      fun R : ℝ ↦ (R ^ k * Real.exp (-R)) * (Real.exp R / Real.sinh R) ^ 2 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.exp_neg]; field_simp [(Real.exp_pos R).ne', (Real.sinh_pos_iff.mpr hR).ne']
  have hprod := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).mul
    (tendsto_exp_div_sinh_atTop.pow 2)
  rw [zero_mul] at hprod; exact hprod.congr' hev.symm

private theorem tendsto_exp_mul_radialProfile_div_sinh {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun R : ℝ ↦ (m : ℝ) / 2 * Real.exp R * (radialProfile m R / Real.sinh R))
      atTop (𝓝 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm_gt
  · have hev :
        (fun R : ℝ ↦ ((1 : ℕ) : ℝ) / 2 * Real.exp R * (radialProfile 1 R / Real.sinh R)) =ᶠ[atTop]
          fun R : ℝ ↦ Real.exp R / (2 * (1 + Real.cosh R)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      have h1ch : 1 + Real.cosh R ≠ 0 := by linarith [Real.cosh_pos R]
      rw [radialProfile_one_div_sinh (Real.sinh_pos_iff.mpr hR).ne']
      push_cast; field_simp [h1ch]
    exact tendsto_exp_div_one_add_cosh_atTop.congr' hev.symm
  · have hm2 : 2 ≤ m := hm_gt
    have hcosh_div_exp : Tendsto (fun R : ℝ ↦ Real.exp R / (2 * Real.cosh R)) atTop (𝓝 1) := by
      have hev : (fun R : ℝ ↦ Real.exp R / (2 * Real.cosh R)) =ᶠ[atTop]
          fun R : ℝ ↦ 1 / (1 + Real.exp (-2 * R)) := by
        filter_upwards with R
        rw [Real.cosh_eq, Real.exp_neg,
          show Real.exp (-2 * R) = (Real.exp R)⁻¹ ^ 2 by
            rw [show (-2 * R : ℝ) = -(R + R) by ring, Real.exp_neg, Real.exp_add]; ring]
        field_simp [(Real.exp_pos R).ne']
      have hden : Tendsto (fun R : ℝ ↦ 1 + Real.exp (-2 * R)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_exp_neg_two_mul
      have hlim : Tendsto (fun R : ℝ ↦ 1 / (1 + Real.exp (-2 * R))) atTop (𝓝 1) := by
        simpa [one_div] using hden.inv₀ one_ne_zero
      exact hlim.congr' hev.symm
    have hH_div_sinh : Tendsto (fun R : ℝ ↦ radialH m R / Real.sinh R ^ (m + 1)) atTop (𝓝 0) := by
      have hup : Tendsto (fun R : ℝ ↦ ((m : ℝ) - 1) * (R ^ 2 * Real.exp R / Real.sinh R ^ 2) *
          Real.exp (-R)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (m : ℝ) - 1)).mul
          (tendsto_pow_mul_exp_div_sinh_sq (k := 2))).mul Real.tendsto_exp_neg_atTop_nhds_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
        exact div_nonneg (radialH_bounds hm2 hR.le).1 (pow_nonneg (Real.sinh_pos_iff.mpr hR).le _)
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
        have hs_pos : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
        have hm_pow : Real.sinh R ^ (m + 1) = Real.sinh R ^ (m - 1) * Real.sinh R ^ 2 := by
          rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
        have hexp_inv : Real.exp R * Real.exp (-R) = 1 := by
          rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos R).ne']
        rw [hm_pow, div_le_iff₀ (mul_pos (pow_pos hs_pos (m - 1)) (pow_pos hs_pos 2))]
        calc radialH m R
            ≤ ((m : ℝ) - 1) * R ^ 2 * Real.sinh R ^ (m - 1) := (radialH_bounds hm2 hR.le).2
          _ = (((m : ℝ) - 1) * (R ^ 2 * Real.exp R / Real.sinh R ^ 2) * Real.exp (-R)) *
                (Real.sinh R ^ (m - 1) * Real.sinh R ^ 2) := by
              field_simp [hs_pos.ne']
              rw [mul_assoc _ (Real.exp R) (Real.exp (-R)), hexp_inv, mul_one]
    have hev_prod :
        (fun R : ℝ ↦ (m : ℝ) / 2 * Real.exp R * (radialProfile m R / Real.sinh R)) =ᶠ[atTop]
          fun R : ℝ ↦
            (Real.exp R / (2 * Real.cosh R)) * (1 - radialH m R / Real.sinh R ^ (m + 1)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      dsimp only [radialH, radialProfile]
      rw [pow_succ]; field_simp [(Real.sinh_pos_iff.mpr hR).ne', (Real.cosh_pos R).ne']; ring
    have hsub_lim : Tendsto (fun R : ℝ ↦ 1 - radialH m R / Real.sinh R ^ (m + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hH_div_sinh
    simpa using (hcosh_div_exp.mul hsub_lim).congr' hev_prod.symm

/-- Exact gradient-decay limit for `polarHarmonicAt m C o`: for all `1 ≤ m` and `0 < C`,
`lim_{R → ∞} (e^R * sup_{S_R(o)} ‖∇ v‖) = C`. -/
theorem tendsto_exp_mul_supNormGrad_polarHarmonicAt {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : 0 < C)
    (o : HypSpace m) :
    let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
    Tendsto (fun R : ℝ ↦ Real.exp R * supNormGrad (𝓡 (m + 1)) (Metric.sphere o R)
      (polarHarmonicAt m C o)) atTop (𝓝 C) := by
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  rcases eq_or_lt_of_le hm with rfl | hm_gt
  · have hev : (fun R : ℝ ↦ Real.exp R * supNormGrad (𝓡 2) (Metric.sphere o R)
        (polarHarmonicAt 1 C o)) =ᶠ[atTop]
        fun R : ℝ ↦ C * (Real.exp R / (2 * (1 + Real.cosh R))) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      have hs_ne : Real.sinh R ≠ 0 := (Real.sinh_pos_iff.mpr hR).ne'
      have h1ch : 1 + Real.cosh R ≠ 0 := by linarith [Real.cosh_pos R]
      have hsup := supNormGrad_sphere_polarHarmonicAt le_rfl hC.le o hR
      dsimp only at hsup
      change _ = C * (Real.exp R / (2 * (1 + Real.cosh R)))
      rw [hsup]
      change Real.exp R * ((C * ((1 : ℕ) : ℝ) / 2) *
          max |1 - ((1 : ℕ) : ℝ) * (Real.cosh R / Real.sinh R) * radialProfile 1 R|
            (radialProfile 1 R / Real.sinh R)) = _
      rw [Nat.cast_one, one_sub_coth_mul_radialProfile_one hs_ne, radialProfile_one_div_sinh hs_ne,
        abs_of_pos (one_div_pos.mpr (by linarith [Real.cosh_pos R])), max_self]
      field_simp [h1ch]
    simpa using ((tendsto_const_nhds (x := C)).mul tendsto_exp_div_one_add_cosh_atTop).congr'
      hev.symm
  · have hm2 : 2 ≤ m := hm_gt
    have hA_lim : Tendsto (fun R : ℝ ↦ (m : ℝ) / 2 * Real.exp R *
        |1 - (m : ℝ) * (Real.cosh R / Real.sinh R) * radialProfile m R|) atTop (𝓝 0) := by
      have hup' : Tendsto (fun R : ℝ ↦ ((m : ℝ) / 2 * ((m : ℝ) - 1)) *
          (R ^ 2 * Real.exp R / Real.sinh R ^ 2)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (m : ℝ) / 2 * ((m : ℝ) - 1))).mul
          (tendsto_pow_mul_exp_div_sinh_sq (k := 2))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup' ?_ ?_
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R _; positivity
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
        have hs_pos : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
        have hHb := radialH_bounds hm2 hR.le
        have hm_pow : Real.sinh R ^ (m + 1) = Real.sinh R ^ (m - 1) * Real.sinh R ^ 2 := by
          rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
        have hrel : 1 - (m : ℝ) * (Real.cosh R / Real.sinh R) * radialProfile m R =
            radialH m R / Real.sinh R ^ (m + 1) := by
          dsimp only [radialH, radialProfile]; rw [pow_succ]; field_simp [hs_pos.ne']
        rw [abs_of_nonneg (hrel ▸ div_nonneg hHb.1 (pow_nonneg hs_pos.le _)), hrel, hm_pow]
        have hdiv : radialH m R / (Real.sinh R ^ (m - 1) * Real.sinh R ^ 2) ≤
            ((m : ℝ) - 1) * R ^ 2 / Real.sinh R ^ 2 := by
          rw [div_le_div_iff₀ (mul_pos (pow_pos hs_pos (m - 1)) (pow_pos hs_pos 2))
            (pow_pos hs_pos 2)]
          calc radialH m R * Real.sinh R ^ 2
              ≤ (((m : ℝ) - 1) * R ^ 2 * Real.sinh R ^ (m - 1)) * Real.sinh R ^ 2 :=
                mul_le_mul_of_nonneg_right hHb.2 (sq_nonneg _)
            _ = ((m : ℝ) - 1) * R ^ 2 * (Real.sinh R ^ (m - 1) * Real.sinh R ^ 2) := by ring
        calc (m : ℝ) / 2 * Real.exp R * (radialH m R / (Real.sinh R ^ (m - 1) * Real.sinh R ^ 2))
            ≤ (m : ℝ) / 2 * Real.exp R * (((m : ℝ) - 1) * R ^ 2 / Real.sinh R ^ 2) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = ((m : ℝ) / 2 * ((m : ℝ) - 1)) * (R ^ 2 * Real.exp R / Real.sinh R ^ 2) := by ring
    have hmax_lim := hA_lim.max (tendsto_exp_mul_radialProfile_div_sinh hm)
    rw [max_eq_right zero_le_one] at hmax_lim
    have hev : (fun R : ℝ ↦ Real.exp R * supNormGrad (𝓡 (m + 1)) (Metric.sphere o R)
        (polarHarmonicAt m C o)) =ᶠ[atTop]
        fun R : ℝ ↦ C * max
          ((m : ℝ) / 2 * Real.exp R *
            |1 - (m : ℝ) * (Real.cosh R / Real.sinh R) * radialProfile m R|)
          ((m : ℝ) / 2 * Real.exp R * (radialProfile m R / Real.sinh R)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      have hsup := supNormGrad_sphere_polarHarmonicAt hm hC.le o hR
      dsimp only at hsup; rw [hsup]
      change Real.exp R * ((C * (m : ℝ) / 2) *
          max |1 - (m : ℝ) * (Real.cosh R / Real.sinh R) * radialProfile m R|
            (radialProfile m R / Real.sinh R)) = _
      have hfac : Real.exp R * ((C * (m : ℝ) / 2) *
          max |1 - (m : ℝ) * (Real.cosh R / Real.sinh R) * radialProfile m R|
            (radialProfile m R / Real.sinh R)) =
          C * (((m : ℝ) / 2 * Real.exp R) *
            max |1 - (m : ℝ) * (Real.cosh R / Real.sinh R) * radialProfile m R|
              (radialProfile m R / Real.sinh R)) := by ring
      rw [hfac, mul_max_of_nonneg _ _ (by positivity)]
    simpa using ((tendsto_const_nhds (x := C)).mul hmax_lim).congr' hev.symm

end SphereSupAndLimit

/-! ### 7. Transfer to `UpperHalfSpace E` and Combined Theorem 1 -/

section TheoremOneCombined

private theorem upperHalfSpace_linearIsometry_mfderiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : WithLp 2 (E × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (F × ℝ))
    (f : UpperHalfSpace E → UpperHalfSpace F)
    (hf_coe : UpperHalfSpace.coe ∘ f = L ∘ UpperHalfSpace.coe) (x : UpperHalfSpace E)
    (hf_md : MDifferentiableAt 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (F × ℝ)) f x)
    (u : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (F × ℝ)) (f x)
        (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (F × ℝ)) f x u) =
      L (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x u) := by
  let J := 𝓘(ℝ, WithLp 2 (E × ℝ))
  let J' := 𝓘(ℝ, WithLp 2 (F × ℝ))
  have hcast := MDifferentiableAt.tangentSpaceCastModel_mfderiv_apply (I := J) (I' := J') hf_md u
  have hev : writtenInExtChartAt J J' x f =ᶠ[𝓝 (extChartAt J x x)]
      L.toContinuousLinearEquiv.toContinuousLinearMap := by
    filter_upwards [extChartAt_target_mem_nhds x] with z hz
    have hr := (extChartAt J x).right_inv hz
    have h1 : (UpperHalfSpace.coe ((extChartAt J x).symm z) : WithLp 2 (E × ℝ)) = z := by
      change J (chartAt (WithLp 2 (E × ℝ)) x ((extChartAt J x).symm z)) = z at hr
      change chartAt (WithLp 2 (E × ℝ)) x ((extChartAt J x).symm z) = z at hr
      simpa only [UpperHalfSpace.chartAt_apply] using hr
    have h2 : extChartAt J' (f x) (f ((extChartAt J x).symm z)) =
        (UpperHalfSpace.coe (f ((extChartAt J x).symm z)) : WithLp 2 (F × ℝ)) := by
      change chartAt (WithLp 2 (F × ℝ)) (f x) (f ((extChartAt J x).symm z)) = _
      rw [UpperHalfSpace.chartAt_apply]
    dsimp only [writtenInExtChartAt, Function.comp_apply]
    rw [h2, ← Function.comp_apply (f := UpperHalfSpace.coe) (g := f), hf_coe,
      Function.comp_apply, h1]
    rfl
  rw [hcast, hev.fderiv_eq, ContinuousLinearMap.fderiv]
  rfl

private def upperHalfSpaceLinearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) :
    RiemannianIsometry 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (F × ℝ))
      (UpperHalfSpace E) (UpperHalfSpace F) :=
  let L : WithLp 2 (E × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (F × ℝ) :=
    LinearIsometryEquiv.withLpProdCongr 2 e (.refl ℝ ℝ)
  let hLsnd : ∀ z : WithLp 2 (E × ℝ), (L z).snd = z.snd := fun _ ↦ rfl
  let hLsy_snd : ∀ z : WithLp 2 (F × ℝ), (L.symm z).snd = z.snd := fun _ ↦ rfl
  let f : UpperHalfSpace E → UpperHalfSpace F := fun x ↦
    UpperHalfSpace.mk (L (x : WithLp 2 (E × ℝ)))
      (by rw [hLsnd, UpperHalfSpace.snd_coe]; exact UpperHalfSpace.height_pos x)
  let g : UpperHalfSpace F → UpperHalfSpace E := fun y ↦
    UpperHalfSpace.mk (L.symm (y : WithLp 2 (F × ℝ)))
      (by rw [hLsy_snd, UpperHalfSpace.snd_coe]; exact UpperHalfSpace.height_pos y)
  have hf_coe : UpperHalfSpace.coe ∘ f = L ∘ UpperHalfSpace.coe :=
    funext fun x ↦ UpperHalfSpace.coe_mk _ _
  have hg_coe : UpperHalfSpace.coe ∘ g = L.symm ∘ UpperHalfSpace.coe :=
    funext fun y ↦ UpperHalfSpace.coe_mk _ _
  have hf_cont : ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (F × ℝ)) ∞ f := by
    rw [← UpperHalfSpace.contMDiff_coe_comp_iff, hf_coe]
    exact L.contDiff.contMDiff.comp (UpperHalfSpace.contMDiff_coe.of_le le_top)
  have hg_cont : ContMDiff 𝓘(ℝ, WithLp 2 (F × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) ∞ g := by
    rw [← UpperHalfSpace.contMDiff_coe_comp_iff, hg_coe]
    exact L.symm.contDiff.contMDiff.comp (UpperHalfSpace.contMDiff_coe.of_le le_top)
  { toFun := f
    invFun := g
    left_inv := fun x ↦ UpperHalfSpace.ext (by simp [f, g])
    right_inv := fun y ↦ UpperHalfSpace.ext (by simp [f, g])
    contMDiff_toFun := hf_cont
    contMDiff_invFun := hg_cont
    inner_mfderiv' := fun x v w ↦ by
      have hcast := fun u ↦ upperHalfSpace_linearIsometry_mfderiv L f hf_coe x
        (hf_cont.mdifferentiableAt (by simp)) u
      have hh : UpperHalfSpace.height (f x) = UpperHalfSpace.height x := by
        dsimp only [f]; rw [UpperHalfSpace.height_mk, hLsnd, UpperHalfSpace.snd_coe]
      change ⟪mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (F × ℝ)) f x v,
          mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (F × ℝ)) f x w⟫_ℝ = ⟪v, w⟫_ℝ
      rw [UpperHalfSpace.inner_def, UpperHalfSpace.inner_def, hcast v, hcast w, L.inner_map_map,
        hh] }

/-- For every `1 ≤ m`, `C > 0`, and `o : HypSpace m`, there exists a bounded, non-constant
`v ∈ C^∞(HypSpace m)` solving `laplaceBeltramiPDE` on `univ` such that
`lim_{R → ∞} (e^R * sup_{S_R(o)} ‖∇ v‖) = C`. -/
theorem exists_bounded_nonconst_harmonic_hypSpace {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : 0 < C)
    (o : HypSpace m) :
    let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
    ∃ v : HypSpace m → ℝ,
      ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ v ∧
      Bornology.IsBounded (Set.range v) ∧
      (∃ p q : HypSpace m, v p ≠ v q) ∧
      (laplaceBeltramiPDE (𝓡 (m + 1)) (HypSpace m)).IsSolution univ v ∧
      Tendsto (fun R : ℝ ↦ Real.exp R * supNormGrad (𝓡 (m + 1)) (Metric.sphere o R) v)
        atTop (𝓝 C) :=
  ⟨polarHarmonicAt m C o, contMDiff_polarHarmonicAt m C o,
    isBounded_range_polarHarmonicAt hm hC.le o, exists_ne_polarHarmonicAt hm hC o,
    laplaceBeltramiPDE_isSolution_polarHarmonicAt m C o,
    tendsto_exp_mul_supNormGrad_polarHarmonicAt hm hC o⟩

/-- For every `1 ≤ finrank ℝ E`, `C > 0`, and `o : UpperHalfSpace E`, there exists a bounded,
non-constant `v ∈ C^∞(UpperHalfSpace E)` solving `laplaceBeltramiPDE` on `univ` with
`lim_{R → ∞} (e^R * sup_{S_R(o)} ‖∇ v‖) = C`. -/
theorem exists_bounded_nonconst_harmonic_upperHalfSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {C : ℝ} (hC : 0 < C) (o : UpperHalfSpace E) :
    ∃ v : UpperHalfSpace E → ℝ,
      ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ) ∞ v ∧
      Bornology.IsBounded (Set.range v) ∧
      (∃ p q : UpperHalfSpace E, v p ≠ v q) ∧
      (laplaceBeltramiPDE 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)).IsSolution univ v ∧
      Tendsto (fun R : ℝ ↦ Real.exp R * supNormGrad 𝓘(ℝ, WithLp 2 (E × ℝ)) (Metric.sphere o R) v)
        atTop (𝓝 C) := by
  let _ : MetricSpace (HypSpace (Module.finrank ℝ E)) :=
    MetricSpace.ofRiemannianMetric (𝓡 (Module.finrank ℝ E + 1)) (HypSpace (Module.finrank ℝ E))
  let J := 𝓘(ℝ, WithLp 2 (E × ℝ))
  let m := Module.finrank ℝ E
  let Ψ : RiemannianIsometry J (𝓡 (m + 1)) (UpperHalfSpace E) (HypSpace m) :=
    (upperHalfSpaceLinearIsometryEquiv (stdOrthonormalBasis ℝ E).repr).trans (hypToUpperIso m).symm
  obtain ⟨w, hw_reg, hw_bdd, ⟨p₀, q₀, hw_ne⟩, hw_sol, hw_lim⟩ :=
    exists_bounded_nonconst_harmonic_hypSpace (m := m) hdim hC (Ψ o)
  refine ⟨w ∘ Ψ, hw_reg.comp Ψ.toDiffeomorph.contMDiff,
    hw_bdd.subset (Set.range_comp_subset_range Ψ w), ⟨Ψ.symm p₀, Ψ.symm q₀, by simpa using hw_ne⟩,
    ?_, ?_⟩
  · rw [laplaceBeltramiPDE_isSolution_iff] at hw_sol ⊢
    intro x _
    have hhw := hw_sol (Ψ x) (mem_univ _)
    refine ⟨(hw_reg.comp Ψ.toDiffeomorph.contMDiff x).of_le (by simp), ?_⟩
    rw [Ψ.laplaceBeltrami_comp hhw.1]; exact hhw.2
  · have heq : (fun R : ℝ ↦ Real.exp R * supNormGrad J (Metric.sphere o R) (w ∘ Ψ)) =
        fun R : ℝ ↦ Real.exp R * supNormGrad (𝓡 (m + 1)) (Metric.sphere (Ψ o) R) w := by
      ext R
      have him : (Ψ : UpperHalfSpace E → HypSpace m) '' Metric.sphere o R =
          Metric.sphere (Ψ o) R := by
        change (Ψ : UpperHalfSpace E ≃ᵢ HypSpace m) '' Metric.sphere o R = Metric.sphere (Ψ o) R
        exact (Ψ : UpperHalfSpace E ≃ᵢ HypSpace m).image_sphere o R
      rw [supNormGrad_comp_riemannianIsometry Ψ (S := Metric.sphere o R) (u := w)
        (fun x _ ↦ hw_reg.mdifferentiable (by simp) (Ψ x)), him]
    rwa [heq]

/-- Combined Liouville constancy and sharpness via a bounded non-constant smooth harmonic function
with `e^R * sup_{S_R(o)} ‖∇ v‖ → C` on `HypSpace m` (`1 ≤ m`, `n = m + 1 ≥ 2`). -/
theorem theorem1_hypSpace {m : ℕ} (hm : 1 ≤ m) :
    (let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
    ∀ {P : ScalarPDE (HypSpace m)},
      IsLocalScalarPDE P →
      IsGeometricPDE (𝓡 (m + 1)) P →
      IsAddConstInvariantPDE P →
      HasComparisonPrinciple P →
      ∀ (o : HypSpace m) {u : HypSpace m → ℝ},
        ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 1 u →
        P.IsSolution univ u →
        Filter.limsup (fun R : ℝ ↦
          ((Real.exp R * supNormGrad (𝓡 (m + 1)) (Metric.sphere o R) u : ℝ) : EReal))
          atTop = 0 →
        ∃ c : ℝ, ∀ x : HypSpace m, u x = c) ∧
    (let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
    ∀ {C : ℝ}, 0 < C → ∀ (o : HypSpace m),
      ∃ v : HypSpace m → ℝ,
        ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ v ∧
        Bornology.IsBounded (Set.range v) ∧
        (∃ p q : HypSpace m, v p ≠ v q) ∧
        (laplaceBeltramiPDE (𝓡 (m + 1)) (HypSpace m)).IsSolution univ v ∧
        Tendsto (fun R : ℝ ↦ Real.exp R * supNormGrad (𝓡 (m + 1)) (Metric.sphere o R) v)
          atTop (𝓝 C)) :=
  ⟨fun hloc hgeom hadd hcomp o _ hu_reg hu_sol hlim ↦
      exists_eq_const_of_isGeometricPDE_hypSpace hm hloc hgeom hadd hcomp o hu_reg hu_sol hlim,
    fun hC o ↦ exists_bounded_nonconst_harmonic_hypSpace hm hC o⟩

/-- Combined Liouville constancy and sharpness via a bounded non-constant smooth harmonic function
with `e^R * sup_{S_R(o)} ‖∇ v‖ → C` on `UpperHalfSpace E` (`1 ≤ finrank ℝ E`). -/
theorem theorem1_upperHalfSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    (∀ {P : ScalarPDE (UpperHalfSpace E)},
      IsLocalScalarPDE P →
      IsGeometricPDE 𝓘(ℝ, WithLp 2 (E × ℝ)) P →
      IsAddConstInvariantPDE P →
      HasComparisonPrinciple P →
      ∀ (o : UpperHalfSpace E) {u : UpperHalfSpace E → ℝ},
        ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ) 1 u →
        P.IsSolution univ u →
        Filter.limsup (fun R : ℝ ↦
          ((Real.exp R * supNormGrad 𝓘(ℝ, WithLp 2 (E × ℝ)) (Metric.sphere o R) u : ℝ) : EReal))
          atTop = 0 →
        ∃ c : ℝ, ∀ x : UpperHalfSpace E, u x = c) ∧
    (∀ {C : ℝ}, 0 < C → ∀ (o : UpperHalfSpace E),
      ∃ v : UpperHalfSpace E → ℝ,
        ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ) ∞ v ∧
        Bornology.IsBounded (Set.range v) ∧
        (∃ p q : UpperHalfSpace E, v p ≠ v q) ∧
        (laplaceBeltramiPDE 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)).IsSolution univ v ∧
        Tendsto (fun R : ℝ ↦ Real.exp R * supNormGrad 𝓘(ℝ, WithLp 2 (E × ℝ)) (Metric.sphere o R) v)
          atTop (𝓝 C)) :=
  ⟨fun hloc hgeom hadd hcomp o _ hu_reg hu_sol hlim ↦
      exists_eq_const_of_isGeometricPDE_upperHalfSpace hdim hloc hgeom hadd hcomp o hu_reg hu_sol
        hlim,
    fun hC o ↦ exists_bounded_nonconst_harmonic_upperHalfSpace hdim hC o⟩

end TheoremOneCombined
end Papers.arxiv_2108_02844
end

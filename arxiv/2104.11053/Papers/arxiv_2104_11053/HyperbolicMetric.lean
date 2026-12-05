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

public import Papers.arxiv_2104_11053.ConeExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Hyperbolic Extension Metric and ApapR Structure (Section 3, Proposition 3.1)

This module constructs the hyperbolic-extension Riemannian manifold
`𝒮(𝒩) = ℝ⁺ × 𝒩` with metric `g = dt² + cosh(2t) h + sinh(2t) h̃` and induced almost
paracontact almost paracomplex structure `(φ, ξ, η)` (`\eqref{S-str}`), establishes the Lie
brackets of lifted vector fields, and proves **Proposition 3.1**: `(𝒮(𝒩), φ, ξ, η, g)` is a
3-dimensional almost paracontact almost paracomplex Riemannian manifold.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2104_11053

private lemma triv_snd_symmL {B F : Type*} {Z : B → Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F Z)]
    [∀ x, AddCommGroup (Z x)] [∀ x, Module ℝ (Z x)] [∀ x, TopologicalSpace (Z x)]
    [FiberBundle F Z] (e : Trivialization F (TotalSpace.proj : TotalSpace F Z → B)) [e.IsLinear ℝ]
    {x : B} (hx : x ∈ e.baseSet) (v : F) : (e ⟨x, e.symmL ℝ x v⟩).2 = v := by
  rw [Trivialization.symmL_apply _ hx, e.apply_mk_symm hx v]

private lemma triv_symmL_snd {B F : Type*} {Z : B → Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F Z)]
    [∀ x, AddCommGroup (Z x)] [∀ x, Module ℝ (Z x)] [∀ x, TopologicalSpace (Z x)]
    [FiberBundle F Z] (e : Trivialization F (TotalSpace.proj : TotalSpace F Z → B)) [e.IsLinear ℝ]
    {x : B} (hx : x ∈ e.baseSet) (w : Z x) : e.symmL ℝ x (e ⟨x, w⟩).2 = w := by
  rw [Trivialization.symmL_apply _ hx, e.symm_apply_apply_mk hx w]

private lemma hyp_quad_decomp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (Q : AlmostParacomplexMetricStructure J N) (t : RPos) (y : N)
    (x' : TangentSpace J y) :
    Real.cosh (2 * tCoord t) * inner ℝ x' x' +
        Real.sinh (2 * tCoord t) * inner ℝ x' (Q.P y x') =
      (Real.exp (2 * tCoord t) / 4) * inner ℝ (x' + Q.P y x') (x' + Q.P y x') +
        (Real.exp (-(2 * tCoord t)) / 4) * inner ℝ (x' - Q.P y x') (x' - Q.P y x') := by
  have hp : inner ℝ (x' + Q.P y x') (x' + Q.P y x') =
      2 * inner ℝ x' x' + 2 * inner ℝ x' (Q.P y x') := by
    rw [inner_add_left, inner_add_right, inner_add_right, Q.inner_P_P, Q.inner_P_left]
    ring
  have hm : inner ℝ (x' - Q.P y x') (x' - Q.P y x') =
      2 * inner ℝ x' x' - 2 * inner ℝ x' (Q.P y x') := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, Q.inner_P_P, Q.inner_P_left]
    ring
  rw [hp, hm, Real.cosh_eq, Real.sinh_eq]
  ring

section HyperbolicMetric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-! ### Hyperbolic Extension Metric `g = dt² + cosh(2t) h + sinh(2t) h̃` (`\eqref{S-str}`) -/

/-- Pointwise bilinear metric tensor `dt² + cosh(2t) h + sinh(2t) h̃` on `RPos × N`. -/
@[expose] def hypInner (Q : AlmostParacomplexMetricStructure J N) (p : RPos × N) :
    TangentSpace (𝓘(ℝ).prod J) p →L[ℝ] TangentSpace (𝓘(ℝ).prod J) p →L[ℝ] ℝ :=
  let g₁ := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ) (V := fun t : RPos ↦ TangentSpace 𝓘(ℝ) t)
  let g₂ := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := J) (n := ∞) (F := F) (V := fun y : N ↦ TangentSpace J y)
  let e := TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := J) p
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    ((ContinuousLinearMap.coprodEquivL (S := ℝ)).toContinuousLinearMap.comp
      ((g₁.inner p.1).prodMap
        (Real.cosh (2 * tCoord p.1) • g₂.inner p.2 +
          Real.sinh (2 * tCoord p.1) • ((g₂.inner p.2).flip.comp (Q.PCont p.2)).flip)))

omit [T2Space N] in
theorem hypInner_apply (Q : AlmostParacomplexMetricStructure J N) (p : RPos × N)
    (u v : TangentSpace (𝓘(ℝ).prod J) p) :
    hypInner Q p u v =
      inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 +
        Real.cosh (2 * tCoord p.1) *
          inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 +
        Real.sinh (2 * tCoord p.1) *
          inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
            (Q.P p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p v).2) := by
  simp only [hypInner, ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.refl_apply,
    ContinuousLinearEquiv.symm_symm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_prodMap', ContinuousLinearEquiv.coe_coe, Prod.map_fst, Prod.map_snd,
    ContinuousLinearMap.coprodEquivL_apply_apply, add_apply, smul_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, AlmostParacomplexMetricStructure.PCont_apply]
  rw [Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  change inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
      (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 +
    (Real.cosh (2 * tCoord p.1) *
      inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
        (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 +
    Real.sinh (2 * tCoord p.1) *
      inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
        (Q.P p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p v).2)) = _
  ring

/-- Hyperbolic-extension Riemannian metric `g = dt² + cosh(2t) h + sinh(2t) h̃` on `ℝ⁺ × 𝒩`
(`\eqref{S-str}`). -/
@[expose] def HypMetric (Q : AlmostParacomplexMetricStructure J N) :
    ContMDiffRiemannianMetric (𝓘(ℝ).prod J) ∞ (ℝ × F)
      (fun p : RPos × N ↦ TangentSpace (𝓘(ℝ).prod J) p) where
  inner := hypInner Q
  symm p u v := by
    simp only [hypInner_apply, real_inner_comm (TauCeti.Manifold.tangentSpaceProdEquiv p u).1,
      real_inner_comm (TauCeti.Manifold.tangentSpaceProdEquiv p u).2, Q.inner_P_right]
  pos p v hv := by
    set e := TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := J) p
    have hv_eq : hypInner Q p v v = toRealTan (e v).1 * toRealTan (e v).1 +
        ((Real.exp (2 * tCoord p.1) / 4) *
          inner ℝ ((e v).2 + Q.P p.2 (e v).2) ((e v).2 + Q.P p.2 (e v).2) +
        (Real.exp (-(2 * tCoord p.1)) / 4) *
          inner ℝ ((e v).2 - Q.P p.2 (e v).2) ((e v).2 - Q.P p.2 (e v).2)) := by
      rw [hypInner_apply, rpos_inner_eq, add_assoc, hyp_quad_decomp Q]
    rw [hv_eq]
    have hev : e v ≠ 0 := e.toLinearEquiv.map_ne_zero_iff.mpr hv
    have ha : 0 ≤ toRealTan (e v).1 ^ 2 := sq_nonneg _
    have hp : 0 ≤ (Real.exp (2 * tCoord p.1) / 4) *
        inner ℝ ((e v).2 + Q.P p.2 (e v).2) ((e v).2 + Q.P p.2 (e v).2) :=
      mul_nonneg (by positivity) real_inner_self_nonneg
    have hm : 0 ≤ (Real.exp (-(2 * tCoord p.1)) / 4) *
        inner ℝ ((e v).2 - Q.P p.2 (e v).2) ((e v).2 - Q.P p.2 (e v).2) :=
      mul_nonneg (by positivity) real_inner_self_nonneg
    by_contra hle
    rw [not_lt] at hle
    have ha0 : toRealTan (e v).1 = 0 := by nlinarith
    have hp0 : inner ℝ ((e v).2 + Q.P p.2 (e v).2) ((e v).2 + Q.P p.2 (e v).2) = 0 := by
      have h1 : (Real.exp (2 * tCoord p.1) / 4) *
          inner ℝ ((e v).2 + Q.P p.2 (e v).2) ((e v).2 + Q.P p.2 (e v).2) ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 (by positivity)) real_inner_self_nonneg
    have hm0 : inner ℝ ((e v).2 - Q.P p.2 (e v).2) ((e v).2 - Q.P p.2 (e v).2) = 0 := by
      have h1 : (Real.exp (-(2 * tCoord p.1)) / 4) *
          inner ℝ ((e v).2 - Q.P p.2 (e v).2) ((e v).2 - Q.P p.2 (e v).2) ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 (by positivity)) real_inner_self_nonneg
    have hsum : (e v).2 + Q.P p.2 (e v).2 = 0 := inner_self_eq_zero.mp hp0
    have hdiff : (e v).2 - Q.P p.2 (e v).2 = 0 := inner_self_eq_zero.mp hm0
    have h2x : (2 : ℝ) • (e v).2 = 0 := by
      rw [two_smul]
      calc (e v).2 + (e v).2 = ((e v).2 + Q.P p.2 (e v).2) + ((e v).2 - Q.P p.2 (e v).2) := by
            abel
        _ = 0 := by rw [hsum, hdiff, add_zero]
    have hx0 : (e v).2 = 0 := (smul_eq_zero.mp h2x).resolve_left two_ne_zero
    have ht0 : (e v).1 = 0 := by
      rw [← ofRealTan_toRealTan (e v).1, ha0, ofRealTan_def]; exact map_zero _
    exact hev (Prod.ext ht0 hx0)
  isVonNBounded p := by
    let g₁ := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ) (V := fun t : RPos ↦ TangentSpace 𝓘(ℝ) t)
    let g₂ := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := J) (n := ∞) (F := F) (V := fun y : N ↦ TangentSpace J y)
    let e := TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := J) p
    set c : ℝ := min (Real.exp (2 * tCoord p.1) / 2) (Real.exp (-(2 * tCoord p.1)) / 2)
    have hc : 0 < c := lt_min (by positivity) (by positivity)
    set s := Real.sqrt c
    have hs : 0 < s := Real.sqrt_pos.mpr hc
    refine (((g₁.isVonNBounded p.1).prod (g₂.isVonNBounded p.2)).image
      (e.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ _).prodMap (s⁻¹ • ContinuousLinearMap.id ℝ _)))).subset ?_
    intro v hv
    rw [mem_ofPred_eq, hypInner_apply, rpos_inner_eq, add_assoc, hyp_quad_decomp Q] at hv
    change toRealTan (e v).1 * toRealTan (e v).1 +
      ((Real.exp (2 * tCoord p.1) / 4) *
          inner ℝ ((e v).2 + Q.P p.2 (e v).2) ((e v).2 + Q.P p.2 (e v).2) +
        (Real.exp (-(2 * tCoord p.1)) / 4) *
          inner ℝ ((e v).2 - Q.P p.2 (e v).2) ((e v).2 - Q.P p.2 (e v).2)) < 1 at hv
    have hc1 : c ≤ Real.exp (2 * tCoord p.1) / 2 := min_le_left _ _
    have hc2 : c ≤ Real.exp (-(2 * tCoord p.1)) / 2 := min_le_right _ _
    have hnorm_sum : 2 * inner ℝ (e v).2 (e v).2 ≤
        (1 / 2) * inner ℝ ((e v).2 + Q.P p.2 (e v).2) ((e v).2 + Q.P p.2 (e v).2) +
          (1 / 2) * inner ℝ ((e v).2 - Q.P p.2 (e v).2) ((e v).2 - Q.P p.2 (e v).2) := by
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_sub_left, inner_sub_right, inner_sub_right, Q.inner_P_P, Q.inner_P_left]
      linarith
    have hp0 : 0 ≤ inner ℝ ((e v).2 + Q.P p.2 (e v).2) ((e v).2 + Q.P p.2 (e v).2) :=
      real_inner_self_nonneg
    have hm0 : 0 ≤ inner ℝ ((e v).2 - Q.P p.2 (e v).2) ((e v).2 - Q.P p.2 (e v).2) :=
      real_inner_self_nonneg
    have hlow : c * inner ℝ (e v).2 (e v).2 ≤
        (Real.exp (2 * tCoord p.1) / 4) *
          inner ℝ ((e v).2 + Q.P p.2 (e v).2) ((e v).2 + Q.P p.2 (e v).2) +
        (Real.exp (-(2 * tCoord p.1)) / 4) *
          inner ℝ ((e v).2 - Q.P p.2 (e v).2) ((e v).2 - Q.P p.2 (e v).2) := by
      nlinarith
    refine ⟨((e v).1, s • (e v).2), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ofPred_eq]
      dsimp only [g₁]
      rw [Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
      change inner ℝ (e v).1 (e v).1 < 1
      rw [rpos_inner_eq]
      have hp1 : 0 ≤ (Real.exp (2 * tCoord p.1) / 4) *
          inner ℝ ((e v).2 + Q.P p.2 (e v).2) ((e v).2 + Q.P p.2 (e v).2) :=
        mul_nonneg (by positivity) hp0
      have hm1 : 0 ≤ (Real.exp (-(2 * tCoord p.1)) / 4) *
          inner ℝ ((e v).2 - Q.P p.2 (e v).2) ((e v).2 - Q.P p.2 (e v).2) :=
        mul_nonneg (by positivity) hm0
      linarith
    · rw [mem_ofPred_eq]
      dsimp only [g₂]
      rw [Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
      change inner ℝ (s • (e v).2) (s • (e v).2) < 1
      rw [real_inner_smul_left, real_inner_smul_right]
      have hs2 : s * s = c := Real.mul_self_sqrt hc.le
      nlinarith [sq_nonneg (toRealTan (e v).1)]
    · simp [smul_smul, inv_mul_cancel₀ hs.ne']
  contMDiff p₀ := by
    let g₁ := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ) (V := fun t : RPos ↦ TangentSpace 𝓘(ℝ) t)
    let g₂ := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := J) (n := ∞) (F := F) (V := fun y : N ↦ TangentSpace J y)
    rw [contMDiffAt_section_iff]
    have h₁ := g₁.contMDiff p₀.1
    have h₂ := g₂.contMDiff p₀.2
    have hP := Q.contMDiff_PCont p₀.2
    rw [contMDiffAt_section_iff] at h₁ h₂ hP
    have hcosh : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ) ∞
        (fun q : RPos × N ↦ Real.cosh (2 * tCoord q.1)) p₀ :=
      Real.contDiff_cosh.contMDiff.contMDiffAt.comp p₀
        (contMDiffAt_const.mul ((contMDiff_tCoord p₀.1).comp p₀ contMDiffAt_fst))
    have hsinh : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ) ∞
        (fun q : RPos × N ↦ Real.sinh (2 * tCoord q.1)) p₀ :=
      Real.contDiff_sinh.contMDiff.contMDiffAt.comp p₀
        (contMDiffAt_const.mul ((contMDiff_tCoord p₀.1).comp p₀ contMDiffAt_fst))
    let flipLM : (F →L[ℝ] F →L[ℝ] ℝ) →ₗ[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) :=
      { toFun := fun B ↦ B.flip
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
    let flipL : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) :=
      { toLinearMap := flipLM
        cont := flipLM.continuous_of_finiteDimensional }
    have hflipL : ∀ B, flipL B = B.flip := fun _ ↦ rfl
    let compR : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ F F (F →L[ℝ] ℝ)
    have h₁_fst : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ) ∞ _ p₀ :=
      h₁.comp p₀ contMDiffAt_fst
    have h₂_snd : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ _ p₀ :=
      h₂.comp p₀ contMDiffAt_snd
    have hP_snd : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, F →L[ℝ] F) ∞ _ p₀ :=
      hP.comp p₀ contMDiffAt_snd
    have hterm2 : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞
        (fun q : RPos × N ↦
          flipL
            ((compR (flipL
              ((trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
                (fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) p₀.2
                ⟨q.2, g₂.inner q.2⟩).2)))
              ((trivializationAt (F →L[ℝ] F)
                (fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y) p₀.2
                ⟨q.2, Q.PCont q.2⟩).2))) p₀ :=
      flipL.contDiff.contMDiff.contMDiffAt.comp p₀
        ((compR.contDiff.contMDiff.contMDiffAt.comp p₀
          (flipL.contDiff.contMDiff.contMDiffAt.comp p₀ h₂_snd)).clm_apply hP_snd)
    have h := (contMDiffAt_const (I := (𝓘(ℝ).prod J)) (x := p₀) (n := ∞)
      (c := (ContinuousLinearMap.coprodEquivL ℝ :
        ((ℝ →L[ℝ] ℝ) × (F →L[ℝ] ℝ)) ≃L[ℝ] (ℝ × F →L[ℝ] ℝ)).toContinuousLinearMap)).clm_comp
      (h₁_fst.clm_prodMap ((hcosh.smul h₂_snd).add (hsinh.smul hterm2)))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J) : RPos × N → Type _)
      p₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt (ℝ × F)
        (TangentSpace (𝓘(ℝ).prod J) : RPos × N → Type _) p₀)] with q hq
    have hq₁ : q.1 ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ) : RPos → Type _) p₀.1).baseSet := by
      simp only [TangentBundle.trivializationAt_baseSet] at hq ⊢
      exact hq.1
    have hq₂ : q.2 ∈ (trivializationAt F (TangentSpace J : N → Type _) p₀.2).baseSet := by
      simp only [TangentBundle.trivializationAt_baseSet] at hq ⊢
      exact hq.2
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ hq hq (by simp)]
    dsimp only [compR]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap',
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coprodEquivL_apply_apply,
      Prod.map_fst, Prod.map_snd]
    change _ = _ + ((Real.cosh (2 * tCoord q.1) •
        ContinuousLinearMap.inCoordinates F (TangentSpace J) (F →L[ℝ] ℝ)
          (fun x ↦ TangentSpace J x →L[ℝ] ℝ) p₀.2 q.2 p₀.2 q.2 (g₂.inner q.2) +
      Real.sinh (2 * tCoord q.1) •
        flipL ((ContinuousLinearMap.compL ℝ F F (F →L[ℝ] ℝ)
          (flipL (ContinuousLinearMap.inCoordinates F (TangentSpace J) (F →L[ℝ] ℝ)
            (fun x ↦ TangentSpace J x →L[ℝ] ℝ) p₀.2 q.2 p₀.2 q.2 (g₂.inner q.2))))
          (ContinuousLinearMap.inCoordinates F (TangentSpace J) F (TangentSpace J)
            p₀.2 q.2 p₀.2 q.2 (Q.PCont q.2)))) v.2) w.2
    simp only [hflipL, Function.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    rw [inCoordinates_apply_eq₂ hq₁ hq₁ (by simp), inCoordinates_apply_eq₂ hq₂ hq₂ (by simp),
      inCoordinates_apply_eq₂ hq₂ hq₂ (by simp),
      ContinuousLinearMap.inCoordinates_eq hq₂ hq₂]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_apply, hypInner_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Trivialization.continuousLinearEquivAt_apply,
      Trivialization.continuousLinearEquivAt_symm_apply]
    rw [← Trivialization.symmL_apply (R := ℝ) _ hq, ← Trivialization.symmL_apply (R := ℝ) _ hq,
      ← Trivialization.symmL_apply (R := ℝ) _ hq₁, ← Trivialization.symmL_apply (R := ℝ) _ hq₁,
      ← Trivialization.symmL_apply (R := ℝ) _ hq₂, ← Trivialization.symmL_apply (R := ℝ) _ hq₂,
      ← Trivialization.symmL_apply (R := ℝ) _ hq₂,
      triv_symmL_snd _ hq₂]
    have hq' : q ∈ (chartAt (ModelProd ℝ G) p₀).source := by simpa using hq
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hq',
      TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hq']
    dsimp only [g₁, g₂]
    rw [Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
      Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
      Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
      AlmostParacomplexMetricStructure.PCont_apply]
    exact add_assoc _ _ _

/-- The hyperbolic-extension manifold `𝒮(𝒩) = ℝ⁺ × 𝒩` with metric
`g = dt² + cosh(2t) h + sinh(2t) h̃`. -/
abbrev HypManifold (Q : AlmostParacomplexMetricStructure J N) :=
  TauCeti.WithMetric (HypMetric Q)

instance (Q : AlmostParacomplexMetricStructure J N) : T2Space (HypManifold Q) where
  t2 p q h := by
    obtain ⟨U, V, hU, hV, hp, hq, hUV⟩ :=
      t2_separation (TauCeti.WithMetric.ofWithMetric_injective.ne h)
    exact ⟨TauCeti.WithMetric.ofWithMetric ⁻¹' U, TauCeti.WithMetric.ofWithMetric ⁻¹' V,
      hU.preimage TauCeti.WithMetric.continuous_ofWithMetric,
      hV.preimage TauCeti.WithMetric.continuous_ofWithMetric, hp, hq,
      hUV.preimage TauCeti.WithMetric.ofWithMetric⟩

/-- Split a tangent vector of `HypManifold Q` at `p = (t, y)` into `(a, x') ∈ ℝ × T_y 𝒩`. -/
@[expose] def toHyp {Q : AlmostParacomplexMetricStructure J N} {p : HypManifold Q}
    (v : TangentSpace (𝓘(ℝ).prod J) p) : ℝ × TangentSpace J p.ofWithMetric.2 :=
  let w := TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric
    (mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p v)
  (toRealTan w.1, w.2)

theorem toHyp_def {Q : AlmostParacomplexMetricStructure J N} {p : HypManifold Q}
    (v : TangentSpace (𝓘(ℝ).prod J) p) :
    toHyp v =
      let w := TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric
        (mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p v)
      (toRealTan w.1, w.2) := rfl

/-- Assemble `(a, x') ∈ ℝ × T_y 𝒩` into a tangent vector of `HypManifold Q` at `p = (t, y)`. -/
@[expose] def ofHyp {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q)
    (v : ℝ × TangentSpace J p.ofWithMetric.2) : TangentSpace (𝓘(ℝ).prod J) p :=
  mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J)
    (TauCeti.WithMetric.toWithMetric (HypMetric Q)) p.ofWithMetric
    ((TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).symm
      (ofRealTan p.ofWithMetric.1 v.1, v.2))

theorem ofHyp_def {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q)
    (v : ℝ × TangentSpace J p.ofWithMetric.2) :
    ofHyp p v =
      mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J)
        (TauCeti.WithMetric.toWithMetric (HypMetric Q)) p.ofWithMetric
        ((TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).symm
          (ofRealTan p.ofWithMetric.1 v.1, v.2)) := rfl

@[simp] theorem toHyp_ofHyp {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q)
    (v : ℝ × TangentSpace J p.ofWithMetric.2) : toHyp (ofHyp p v) = v := by
  rcases v with ⟨a, x'⟩
  simp only [toHyp, ofHyp]
  have hmf : mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p
      (mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) (TauCeti.WithMetric.toWithMetric (HypMetric Q))
        p.ofWithMetric
        ((TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).symm
          (ofRealTan p.ofWithMetric.1 a, x'))) =
      (TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).symm
        (ofRealTan p.ofWithMetric.1 a, x') := by
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    exact TauCeti.WithMetric.mfderiv_toWithMetric_apply p.ofWithMetric _
  rw [hmf, ContinuousLinearEquiv.apply_symm_apply, toRealTan_ofRealTan]

@[simp] theorem ofHyp_toHyp {Q : AlmostParacomplexMetricStructure J N} {p : HypManifold Q}
    (v : TangentSpace (𝓘(ℝ).prod J) p) : ofHyp p (toHyp v) = v := by
  simp only [ofHyp, toHyp, ofRealTan_toRealTan, Prod.mk.eta,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [TauCeti.WithMetric.mfderiv_toWithMetric_apply]
  exact TauCeti.WithMetric.mfderiv_ofWithMetric_apply p v

theorem hyp_ext_tan {Q : AlmostParacomplexMetricStructure J N} {p : HypManifold Q}
    {u v : TangentSpace (𝓘(ℝ).prod J) p} (h1 : (toHyp u).1 = (toHyp v).1)
    (h2 : (toHyp u).2 = (toHyp v).2) : u = v := by
  rw [← ofHyp_toHyp u, ← ofHyp_toHyp v, Prod.ext h1 h2]
@[simp] theorem toHyp_zero {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q) :
    toHyp (0 : TangentSpace (𝓘(ℝ).prod J) p) = (0, 0) :=
  Prod.ext (by simp only [toHyp, map_zero, Prod.fst_zero, toRealTan_zero])
    (by simp only [toHyp, map_zero]; rfl)
@[simp] theorem toHyp_add {Q : AlmostParacomplexMetricStructure J N} {p : HypManifold Q}
    (u v : TangentSpace (𝓘(ℝ).prod J) p) :
    toHyp (u + v) = (toHyp u + toHyp v) :=
  Prod.ext (by simp only [toHyp, map_add, Prod.fst_add, toRealTan_add])
    (by simp only [toHyp, map_add]; rfl)
@[simp] theorem toHyp_sub {Q : AlmostParacomplexMetricStructure J N} {p : HypManifold Q}
    (u v : TangentSpace (𝓘(ℝ).prod J) p) :
    toHyp (u - v) = (toHyp u - toHyp v) :=
  Prod.ext (by simp only [toHyp, map_sub, Prod.fst_sub, toRealTan_sub])
    (by simp only [toHyp, map_sub]; rfl)
@[simp] theorem toHyp_neg {Q : AlmostParacomplexMetricStructure J N} {p : HypManifold Q}
    (u : TangentSpace (𝓘(ℝ).prod J) p) :
    toHyp (-u) = -toHyp u :=
  Prod.ext (by simp only [toHyp, map_neg, Prod.fst_neg, toRealTan_neg])
    (by simp only [toHyp, map_neg]; rfl)
@[simp] theorem toHyp_smul {Q : AlmostParacomplexMetricStructure J N} {p : HypManifold Q}
    (c : ℝ) (u : TangentSpace (𝓘(ℝ).prod J) p) :
    toHyp (c • u) = c • toHyp u :=
  Prod.ext (by simp only [toHyp, map_smul, Prod.smul_fst, toRealTan_smul, smul_eq_mul])
    (by simp only [toHyp, map_smul]; rfl)
theorem ofHyp_add {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q)
    (u v : ℝ × TangentSpace J p.ofWithMetric.2) :
    ofHyp p (u + v) = ofHyp p u + ofHyp p v := by
  apply hyp_ext_tan <;> simp
theorem ofHyp_smul {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q)
    (c : ℝ) (u : ℝ × TangentSpace J p.ofWithMetric.2) :
    ofHyp p (c • u) = c • ofHyp p u := by
  apply hyp_ext_tan <;> simp

/-- Formula `\eqref{S-str}` (metric):
`g((x', a ∂/∂t), (y', b ∂/∂t)) = a b + cosh(2t) h(x', y') + sinh(2t) h(x', P y')`. -/
theorem hypManifold_inner {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q)
    (u v : TangentSpace (𝓘(ℝ).prod J) p) :
    inner ℝ u v = (toHyp u).1 * (toHyp v).1 +
      Real.cosh (2 * tCoord p.ofWithMetric.1) * inner ℝ (toHyp u).2 (toHyp v).2 +
      Real.sinh (2 * tCoord p.ofWithMetric.1) *
        inner ℝ (toHyp u).2 (Q.P p.ofWithMetric.2 (toHyp v).2) := by
  rw [TauCeti.WithMetric.inner_def]
  change hypInner Q p.ofWithMetric _ _ = _
  rw [hypInner_apply, rpos_inner_eq]
  rfl

/-! ### Induced ApapR Structure (`\eqref{S-str}` & Proposition 3.1) -/

/-- Reeb vector field `ξ = ∂/∂t` on `𝒮(𝒩)` (`\eqref{S-str}`). -/
@[expose] def hypXi {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q) :
    TangentSpace (𝓘(ℝ).prod J) p :=
  ofHyp p (1, 0)

/-- Contact 1-form `η = dt` on `𝒮(𝒩)` (`\eqref{S-str}`). -/
@[expose] def hypEta {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q) :
    TangentSpace (𝓘(ℝ).prod J) p →ₗ[ℝ] ℝ where
  toFun v := (toHyp v).1
  map_add' u v := by simp
  map_smul' c u := by simp

/-- Structural endomorphism `φ` on `𝒮(𝒩)` defined by `φ|_ℋ = P` and `φ ξ = 0` (`\eqref{S-str}`). -/
@[expose] def hypPhi {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q) :
    TangentSpace (𝓘(ℝ).prod J) p →ₗ[ℝ] TangentSpace (𝓘(ℝ).prod J) p where
  toFun v := ofHyp p (0, Q.P p.ofWithMetric.2 (toHyp v).2)
  map_add' u v := by
    rw [← ofHyp_add]
    congr 1
    apply Prod.ext <;> simp
  map_smul' c u := by
    rw [← ofHyp_smul]
    congr 1
    apply Prod.ext <;> simp

@[simp] theorem toHyp_hypXi {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q) :
    toHyp (hypXi p) = (1, 0) := toHyp_ofHyp p (1, 0)

@[simp] theorem hypEta_apply {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q)
    (v : TangentSpace (𝓘(ℝ).prod J) p) : hypEta p v = (toHyp v).1 := rfl

@[simp] theorem toHyp_hypPhi {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q)
    (v : TangentSpace (𝓘(ℝ).prod J) p) :
    toHyp (hypPhi p v) = (0, Q.P p.ofWithMetric.2 (toHyp v).2) :=
  toHyp_ofHyp p (0, Q.P p.ofWithMetric.2 (toHyp v).2)

/-- Horizontal lift of a vector field `Y'` on `𝒩` to `𝒮(𝒩)`. -/
@[expose] def hypHorLift {Q : AlmostParacomplexMetricStructure J N}
    (Y' : Π y : N, TangentSpace J y) (p : HypManifold Q) :
    TangentSpace (𝓘(ℝ).prod J) p :=
  ofHyp p (0, Y' p.ofWithMetric.2)

@[simp] theorem toHyp_hypHorLift {Q : AlmostParacomplexMetricStructure J N}
    (Y' : Π y : N, TangentSpace J y) (p : HypManifold Q) :
    toHyp (hypHorLift Y' p) = (0, Y' p.ofWithMetric.2) :=
  toHyp_ofHyp p (0, Y' p.ofWithMetric.2)

/-- Product field `(W₁, W₂)` lifted to `HypManifold Q`. -/
@[expose] def hypProdField {Q : AlmostParacomplexMetricStructure J N}
    (W₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t) (W₂ : Π y : N, TangentSpace J y)
    (p : HypManifold Q) : TangentSpace (𝓘(ℝ).prod J) p :=
  ofHyp p (toRealTan (W₁ p.ofWithMetric.1), W₂ p.ofWithMetric.2)

theorem hypProdField_def {Q : AlmostParacomplexMetricStructure J N}
    (W₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t) (W₂ : Π y : N, TangentSpace J y)
    (p : HypManifold Q) :
    hypProdField W₁ W₂ p = ofHyp p (toRealTan (W₁ p.ofWithMetric.1), W₂ p.ofWithMetric.2) := rfl

@[simp] theorem toHyp_hypProdField {Q : AlmostParacomplexMetricStructure J N}
    (W₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t) (W₂ : Π y : N, TangentSpace J y)
    (p : HypManifold Q) :
    toHyp (hypProdField W₁ W₂ p) = (toRealTan (W₁ p.ofWithMetric.1), W₂ p.ofWithMetric.2) :=
  toHyp_ofHyp p _

private lemma mfderiv_ofWithMetric_hypProdField {Q : AlmostParacomplexMetricStructure J N}
    (W₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t) (W₂ : Π y : N, TangentSpace J y)
    (p : HypManifold Q) :
    mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p
      (hypProdField (Q := Q) W₁ W₂ p) =
    TauCeti.Manifold.prodVectorField W₁ W₂ p.ofWithMetric := by
  simp only [hypProdField, ofHyp, ofRealTan_toRealTan]
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_toWithMetric_apply]
  apply (TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,
    TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]

theorem mdifferentiableAt_hypProdField {Q : AlmostParacomplexMetricStructure J N}
    {W₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t} {W₂ : Π y : N, TangentSpace J y}
    {p₀ : HypManifold Q}
    (hW₁ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% W₁) p₀.ofWithMetric.1)
    (hW₂ : MDifferentiableAt J J.tangent (T% W₂) p₀.ofWithMetric.2) :
    MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (hypProdField (Q := Q) W₁ W₂)) p₀ := by
  rw [mdifferentiableAt_section (E := TangentSpace (𝓘(ℝ).prod J))]
  have hp := (mdifferentiableAt_section (IB := 𝓘(ℝ).prod J)
    (E := TangentSpace (𝓘(ℝ).prod J))
    (s := TauCeti.Manifold.prodVectorField W₁ W₂)).mp
    (TauCeti.Manifold.mdifferentiableAt_prodVectorField hW₁ hW₂)
  have hcomp : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ, ℝ × F)
      (fun q : HypManifold Q ↦
        (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric
          ⟨q.ofWithMetric, TauCeti.Manifold.prodVectorField W₁ W₂ q.ofWithMetric⟩).2) p₀ :=
    hp.comp p₀ ((TauCeti.WithMetric.contMDiff_ofWithMetric (g := HypMetric Q)).mdifferentiableAt
      one_ne_zero)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards with q
  simp only [TauCeti.WithMetric.trivializationAt_apply_snd]
  have harg : (hypProdField (Q := Q) W₁ W₂ q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric) =
      TauCeti.Manifold.prodVectorField W₁ W₂ q.ofWithMetric := by
    have h := mfderiv_ofWithMetric_hypProdField W₁ W₂ q
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h
    exact h
  rw [harg]

theorem contMDiff_hypProdField {Q : AlmostParacomplexMetricStructure J N}
    {W₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t} {W₂ : Π y : N, TangentSpace J y}
    (hW₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ (T% W₁))
    (hW₂ : ContMDiff J J.tangent ∞ (T% W₂)) :
    ContMDiff (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent ∞
      (T% (hypProdField (Q := Q) W₁ W₂)) := by
  intro p₀
  rw [contMDiffAt_section_iff (E := TangentSpace (𝓘(ℝ).prod J))]
  have hp := (contMDiffAt_section_iff (E := TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric).mp
    (TauCeti.Manifold.contMDiff_prodVectorField hW₁ hW₂ p₀.ofWithMetric)
  have hcomp : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, ℝ × F) ∞
      (fun q : HypManifold Q ↦
        (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric
          ⟨q.ofWithMetric, TauCeti.Manifold.prodVectorField W₁ W₂ q.ofWithMetric⟩).2) p₀ :=
    hp.comp p₀ (TauCeti.WithMetric.contMDiff_ofWithMetric (g := HypMetric Q)).contMDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards with q
  simp only [TauCeti.WithMetric.trivializationAt_apply_snd]
  have harg : (hypProdField (Q := Q) W₁ W₂ q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric) =
      TauCeti.Manifold.prodVectorField W₁ W₂ q.ofWithMetric := by
    have h := mfderiv_ofWithMetric_hypProdField W₁ W₂ q
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h
    exact h
  rw [harg]

theorem contMDiff_hypXi {Q : AlmostParacomplexMetricStructure J N} :
    ContMDiff (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent ∞ (T% (hypXi (Q := Q))) := by
  have heq : (hypXi (Q := Q)) = hypProdField (Q := Q) ddtField 0 := by
    funext p; apply hyp_ext_tan <;> simp [hypXi, hypProdField]
  rw [heq]
  exact contMDiff_hypProdField contMDiff_ddtField (contMDiff_zeroSection ℝ (TangentSpace J))

theorem contMDiff_hypHorLift {Q : AlmostParacomplexMetricStructure J N}
    {Y' : Π y : N, TangentSpace J y} (hY' : ContMDiff J J.tangent ∞ (T% Y')) :
    ContMDiff (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent ∞ (T% (hypHorLift (Q := Q) Y')) := by
  have heq : (hypHorLift (Q := Q) Y') = hypProdField (Q := Q) 0 Y' := by
    funext p; apply hyp_ext_tan
    · simp [hypHorLift, hypProdField]
    · simp only [toHyp_hypHorLift, hypProdField, toHyp_ofHyp]
  rw [heq]
  exact contMDiff_hypProdField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))) hY'

theorem mdifferentiableAt_hypHorLift {Q : AlmostParacomplexMetricStructure J N}
    {Y' : Π y : N, TangentSpace J y} (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : HypManifold Q) :
    MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (hypHorLift (Q := Q) Y')) p :=
  (contMDiff_hypHorLift hY').mdifferentiableAt (by simp)

/-- **Proposition 3.1**: `(𝒮(𝒩), φ, ξ, η, g)` is an almost paracontact metric manifold. -/
@[expose] def hypApapR (Q : AlmostParacomplexMetricStructure J N) :
    TauCeti.Manifold.AlmostParacontactMetricStructure (𝓘(ℝ).prod J) (HypManifold Q) where
  toParacontact p :=
    { φ := hypPhi p
      ξ := hypXi p
      η := hypEta p
      φ_apply_φ v := by
        apply hyp_ext_tan
        · simp
        · simp [Q.P_apply_P]
      η_ξ := by simp }
  contMDiff_ξ := contMDiff_hypXi
  contMDiff_φ_apply {s} hs := by
    intro p₀
    rw [contMDiffAt_section_iff (E := TangentSpace (𝓘(ℝ).prod J))]
    have hq_chart : ∀ᶠ q : HypManifold Q in 𝓝 p₀,
        q.ofWithMetric ∈ (chartAt (ModelProd ℝ G) p₀.ofWithMetric).source :=
      TauCeti.WithMetric.continuous_ofWithMetric.continuousAt.eventually
        ((chartAt (ModelProd ℝ G) p₀.ofWithMetric).open_source.mem_nhds
          (mem_chart_source (ModelProd ℝ G) p₀.ofWithMetric))
    have hq_sec : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, ℝ × F) ∞
        (fun q : HypManifold Q ↦
          (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀ ⟨q, s q⟩).2) p₀ :=
      (contMDiffAt_section_iff (E := TangentSpace (𝓘(ℝ).prod J)) p₀).mp (hs p₀)
    have hq_snd : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, F) ∞
        (fun q : HypManifold Q ↦
          (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀ ⟨q, s q⟩).2.2) p₀ :=
      (ContinuousLinearMap.snd ℝ ℝ F).contMDiff.contMDiffAt.comp p₀ hq_sec
    have hq_N : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, F) ∞
        (fun q : HypManifold Q ↦
          (trivializationAt F (TangentSpace J) p₀.ofWithMetric.2
            ⟨q.ofWithMetric.2, (toHyp (s q)).2⟩).2) p₀ := by
      refine hq_snd.congr_of_eventuallyEq ?_
      filter_upwards [hq_chart] with q hqmem
      have hqmem₂ : q.ofWithMetric.2 ∈ (chartAt G p₀.ofWithMetric.2).source := hqmem.2
      have hqbase₂ : q.ofWithMetric.2 ∈
          (trivializationAt F (TangentSpace J) p₀.ofWithMetric.2).baseSet := by
        simpa [TangentBundle.trivializationAt_baseSet] using hqmem₂
      set c := (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀ ⟨q, s q⟩).2
      have hsymm := TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
        (I := 𝓘(ℝ)) (J := J) hqmem c
      have hsq : (s q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric) =
          (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric).symmL
            ℝ q.ofWithMetric c := by
        have hqbase : q.ofWithMetric ∈
            (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric).baseSet := by
          simpa [TangentBundle.trivializationAt_baseSet] using hqmem
        have hc : c = (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric
            ⟨q.ofWithMetric, (s q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric)⟩).2 := by
          simp [c, TauCeti.WithMetric.trivializationAt_apply_snd]
        rw [hc]
        exact (triv_symmL_snd _ hqbase (s q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric)).symm
      have hs₂ : (toHyp (s q)).2 =
          (trivializationAt F (TangentSpace J) p₀.ofWithMetric.2).symmL
            ℝ q.ofWithMetric.2 c.2 := by
        have h2 := congrArg Prod.snd hsymm
        dsimp only at h2
        rw [← h2, ← hsq]
        simp only [toHyp, TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
      rw [hs₂]
      exact triv_snd_symmL _ hqbase₂ c.2
    let f₂ : HypManifold Q → TangentBundle J N := fun q ↦ ⟨q.ofWithMetric.2, (toHyp (s q)).2⟩
    have hf₂ : ContMDiffAt (𝓘(ℝ).prod J) J.tangent ∞ f₂ p₀ := by
      rw [Bundle.contMDiffAt_totalSpace_iff]
      exact ⟨contMDiffAt_snd.comp p₀ TauCeti.WithMetric.contMDiff_ofWithMetric.contMDiffAt, hq_N⟩
    have hPf₂ : ContMDiffAt (𝓘(ℝ).prod J) J.tangent ∞
        (fun q : HypManifold Q ↦
          TotalSpace.mk' F q.ofWithMetric.2 (Q.P q.ofWithMetric.2 (toHyp (s q)).2)) p₀ :=
      ContMDiffAt.comp (I' := J.tangent) p₀
        (((TauCeti.contMDiff_hom_bundle_iff Q.PCont).1 Q.contMDiff_PCont) (f₂ p₀)) hf₂
    have hPf₂_at : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, F) ∞
        (fun q : HypManifold Q ↦
          (trivializationAt F (TangentSpace J) p₀.ofWithMetric.2
            ⟨q.ofWithMetric.2, Q.P q.ofWithMetric.2 (toHyp (s q)).2⟩).2) p₀ :=
      (Bundle.contMDiffAt_totalSpace_iff.mp hPf₂).2
    have hpair : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, ℝ × F) ∞
        (fun q : HypManifold Q ↦
          ((0 : ℝ), (trivializationAt F (TangentSpace J) p₀.ofWithMetric.2
            ⟨q.ofWithMetric.2, Q.P q.ofWithMetric.2 (toHyp (s q)).2⟩).2)) p₀ :=
      (ContinuousLinearMap.inr ℝ ℝ F).contMDiff.contMDiffAt.comp p₀ hPf₂_at
    refine hpair.congr_of_eventuallyEq ?_
    filter_upwards [hq_chart] with q hqmem
    have hqmem₂ : q.ofWithMetric.2 ∈ (chartAt G p₀.ofWithMetric.2).source := hqmem.2
    have hqbase : q.ofWithMetric ∈
        (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hqmem
    have hqbase₂ : q.ofWithMetric.2 ∈
        (trivializationAt F (TangentSpace J) p₀.ofWithMetric.2).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hqmem₂
    set z := (trivializationAt F (TangentSpace J) p₀.ofWithMetric.2
      ⟨q.ofWithMetric.2, Q.P q.ofWithMetric.2 (toHyp (s q)).2⟩).2
    have hsymm := TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
      (I := 𝓘(ℝ)) (J := J) hqmem (0, z)
    let v_q : TangentSpace (𝓘(ℝ).prod J) q := hypPhi q (s q)
    have hphi_eq : (v_q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric) =
        (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric).symmL
          ℝ q.ofWithMetric (0, z) := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv q.ofWithMetric).injective
      rw [hsymm]
      ext
      · simp only [map_zero]
        have h1 : (toHyp v_q).1 = 0 := congrArg Prod.fst (toHyp_hypPhi q (s q))
        have h1' : toRealTan
            ((TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := J) q.ofWithMetric)
              (v_q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric)).1 = 0 := by
          simpa [toHyp, TauCeti.WithMetric.mfderiv_ofWithMetric_apply] using h1
        exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) (U := RPos)
          q.ofWithMetric.1).injective (h1'.trans (map_zero _).symm)
      · have h2 : ((TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := J) q.ofWithMetric)
            (v_q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric)).2 =
            Q.P q.ofWithMetric.2 (toHyp (s q)).2 := by
          have h2' := congrArg Prod.snd (toHyp_hypPhi q (s q))
          simpa [toHyp, TauCeti.WithMetric.mfderiv_ofWithMetric_apply] using h2'
        rw [h2]
        exact (triv_symmL_snd _ hqbase₂ (Q.P q.ofWithMetric.2 (toHyp (s q)).2)).symm
    simp only [TauCeti.WithMetric.trivializationAt_apply_snd]
    change ((trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric)
      ⟨q.ofWithMetric, (v_q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric)⟩).2 = (0, z)
    rw [hphi_eq]
    exact triv_snd_symmL _ hqbase (0, z)
  inner_φ_φ p u v := by
    rw [hypManifold_inner, hypManifold_inner]
    simp only [toHyp_hypPhi, hypEta_apply, zero_mul, zero_add, Q.inner_P_P, Q.P_apply_P,
      Q.inner_P_left]
    ring

@[simp] theorem hypApapR_ξ (Q : AlmostParacomplexMetricStructure J N) (p : HypManifold Q) :
    (hypApapR Q).ξ p = hypXi p := by
  rw [TauCeti.Manifold.AlmostParacontactMetricStructure.ξ_def]; simp [hypApapR]

@[simp] theorem hypApapR_φ (Q : AlmostParacomplexMetricStructure J N) (p : HypManifold Q) :
    (hypApapR Q).φ p = hypPhi p := by
  rw [TauCeti.Manifold.AlmostParacontactMetricStructure.φ_def]; simp [hypApapR]

@[simp] theorem hypApapR_η (Q : AlmostParacomplexMetricStructure J N) (p : HypManifold Q) :
    (hypApapR Q).η p = hypEta p := by
  rw [TauCeti.Manifold.AlmostParacontactMetricStructure.η_def]; simp [hypApapR]

/-- **Proposition 3.1**: `(𝒮(𝒩), φ, ξ, η, g)` is a 3-dimensional apapR manifold when `dim 𝒩 = 2`. -/
theorem hypApapR3 (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] :
    IsApapR3 (hypApapR Q) := by
  refine ⟨by simp [Module.finrank_prod, Fact.out (p := Module.finrank ℝ F = 2)], fun p ↦ ?_⟩
  have htr := Q.trace_P p.ofWithMetric.2
  let e : TangentSpace (𝓘(ℝ).prod J) p ≃ₗ[ℝ] ℝ × TangentSpace J p.ofWithMetric.2 :=
    { toFun := toHyp
      map_add' := toHyp_add
      map_smul' := toHyp_smul
      invFun := ofHyp p
      left_inv := ofHyp_toHyp
      right_inv := toHyp_ofHyp p }
  let L : (ℝ × TangentSpace J p.ofWithMetric.2) →ₗ[ℝ]
      (ℝ × TangentSpace J p.ofWithMetric.2) :=
    (0 : ℝ →ₗ[ℝ] ℝ).prodMap (Q.P p.ofWithMetric.2)
  have hconj : hypPhi p = e.symm.comp (L.comp e.toLinearMap) := LinearMap.ext fun v ↦ by
    dsimp only [hypPhi, e, L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rfl
  rw [hypApapR_φ]
  change LinearMap.trace ℝ (TangentSpace (𝓘(ℝ).prod J) p) (hypPhi p) = 0
  rw [hconj]
  have hcomm := LinearMap.congr_fun (LinearMap.congr_fun
    (LinearMap.trace_comp_comm ℝ (TangentSpace (𝓘(ℝ).prod J) p)
      (ℝ × TangentSpace J p.ofWithMetric.2)) e.symm.toLinearMap) (L.comp e.toLinearMap)
  simp only [LinearMap.compr₂_apply, LinearMap.llcomp_apply', LinearMap.flip_apply] at hcomm
  rw [hcomm, LinearMap.comp_assoc]
  have heid : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    ext v <;> simp [e]
  rw [heid, LinearMap.comp_id]
  have htrp := LinearMap.congr_fun
    (LinearMap.trace_prodMap ℝ ℝ (TangentSpace J p.ofWithMetric.2))
    ((0 : ℝ →ₗ[ℝ] ℝ), Q.P p.ofWithMetric.2)
  simpa [htr] using htrp

/-! ### Lie Brackets of Lifted Vector Fields on `𝒮(𝒩)` -/

theorem hypProdField_mlieBracket {Q : AlmostParacomplexMetricStructure J N}
    {X₁ Y₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t} {X₂ Y₂ : Π y : N, TangentSpace J y}
    (p : HypManifold Q)
    (hX₁ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% X₁) p.ofWithMetric.1)
    (hY₁ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% Y₁) p.ofWithMetric.1)
    (hX₂ : MDifferentiableAt J J.tangent (T% X₂) p.ofWithMetric.2)
    (hY₂ : MDifferentiableAt J J.tangent (T% Y₂) p.ofWithMetric.2) :
    mlieBracket (𝓘(ℝ).prod J)
        (hypProdField (Q := Q) X₁ X₂) (hypProdField (Q := Q) Y₁ Y₂) p =
      hypProdField (Q := Q) (mlieBracket 𝓘(ℝ) X₁ Y₁) (mlieBracket J X₂ Y₂) p := by
  have hle : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]; simp
  have : IsManifold 𝓘(ℝ) (minSmoothness ℝ 2) RPos := IsManifold.of_le (n := ∞) hle
  have : IsManifold J (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) hle
  have : IsManifold (𝓘(ℝ).prod J) (minSmoothness ℝ 2) (RPos × N) := IsManifold.of_le (n := ∞) hle
  have : IsManifold (𝓘(ℝ).prod J) (minSmoothness ℝ 2) (HypManifold Q) :=
    IsManifold.of_le (n := ∞) hle
  let φ := extChartAt (𝓘(ℝ).prod J) p
  let ψ := extChartAt (𝓘(ℝ).prod J) p.ofWithMetric
  have hφψ : (φ : HypManifold Q → ℝ × F) = ψ ∘ TauCeti.WithMetric.ofWithMetric :=
    funext fun q ↦ TauCeti.WithMetric.extChartAt_apply p q
  have hdir (V₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t) (V₂ : Π y : N, TangentSpace J y)
      (q : HypManifold Q) :
      mvfderiv (𝓘(ℝ).prod J) φ q (hypProdField (Q := Q) V₁ V₂ q) =
        mvfderiv (𝓘(ℝ).prod J) ψ q.ofWithMetric
          (TauCeti.Manifold.prodVectorField V₁ V₂ q.ofWithMetric) := by
    rw [hφψ, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      mfderiv_ofWithMetric_hypProdField]
  have hcomm (U₁ V₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t) (U₂ V₂ : Π y : N, TangentSpace J y) :
      mvfderiv (𝓘(ℝ).prod J)
          (fun q ↦ mvfderiv (𝓘(ℝ).prod J) φ q (hypProdField (Q := Q) V₁ V₂ q))
          p (hypProdField (Q := Q) U₁ U₂ p) =
        mvfderiv (𝓘(ℝ).prod J)
          (fun y ↦ mvfderiv (𝓘(ℝ).prod J) ψ y (TauCeti.Manifold.prodVectorField V₁ V₂ y))
          p.ofWithMetric (TauCeti.Manifold.prodVectorField U₁ U₂ p.ofWithMetric) := by
    have hfun : (fun q ↦ mvfderiv (𝓘(ℝ).prod J) φ q (hypProdField (Q := Q) V₁ V₂ q)) =
        (fun y ↦ mvfderiv (𝓘(ℝ).prod J) ψ y (TauCeti.Manifold.prodVectorField V₁ V₂ y)) ∘
          TauCeti.WithMetric.ofWithMetric :=
      funext fun q ↦ hdir V₁ V₂ q
    rw [hfun, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      mfderiv_ofWithMetric_hypProdField]
  refine (TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt
    (mdifferentiableAt_hypProdField hX₁ hX₂)
    (mdifferentiableAt_hypProdField hY₁ hY₂) ?_).symm
  rw [hdir (mlieBracket 𝓘(ℝ) X₁ Y₁) (mlieBracket J X₂ Y₂) p,
    ← TauCeti.Manifold.mlieBracket_prodVectorField hX₁ hY₁ hX₂ hY₂,
    mvfderiv_mlieBracket contMDiffAt_extChartAt le_rfl
      (TauCeti.Manifold.mdifferentiableAt_prodVectorField hX₁ hX₂)
      (TauCeti.Manifold.mdifferentiableAt_prodVectorField hY₁ hY₂),
    hcomm X₁ Y₁ X₂ Y₂, hcomm Y₁ X₁ Y₂ X₂]

theorem mlieBracket_hypXi_hypHorLift {Q : AlmostParacomplexMetricStructure J N}
    {Y' : Π y : N, TangentSpace J y} (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : HypManifold Q) :
    mlieBracket (𝓘(ℝ).prod J) (hypXi (Q := Q)) (hypHorLift (Q := Q) Y') p = 0 := by
  have h1 : (hypXi (Q := Q)) = hypProdField (Q := Q) ddtField 0 := by
    funext q; apply hyp_ext_tan <;> simp [hypXi, hypProdField]
  have h2 : hypHorLift (Q := Q) Y' = hypProdField (Q := Q) 0 Y' := by
    funext q; apply hyp_ext_tan
    · simp [hypHorLift, hypProdField]
    · simp only [toHyp_hypHorLift, hypProdField, toHyp_ofHyp]
  rw [h1, h2, hypProdField_mlieBracket (X₁ := ddtField) (Y₁ := 0) (X₂ := 0) (Y₂ := Y') p
    (contMDiff_ddtField.mdifferentiableAt (by simp))
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt (by simp))
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace J)).mdifferentiableAt (by simp))
    (hY'.mdifferentiableAt (by simp))]
  apply hyp_ext_tan
  · simp [hypProdField, VectorField.mlieBracket_zero_right]
  · simp [hypProdField, VectorField.mlieBracket_zero_left]

theorem mlieBracket_hypHorLift_hypXi {Q : AlmostParacomplexMetricStructure J N}
    {X' : Π y : N, TangentSpace J y} (hX' : ContMDiff J J.tangent ∞ (T% X'))
    (p : HypManifold Q) :
    mlieBracket (𝓘(ℝ).prod J) (hypHorLift (Q := Q) X') (hypXi (Q := Q)) p = 0 := by
  have h1 : hypHorLift (Q := Q) X' = hypProdField (Q := Q) 0 X' := by
    funext q; apply hyp_ext_tan
    · simp [hypHorLift, hypProdField]
    · simp only [toHyp_hypHorLift, hypProdField, toHyp_ofHyp]
  have h2 : (hypXi (Q := Q)) = hypProdField (Q := Q) ddtField 0 := by
    funext q; apply hyp_ext_tan <;> simp [hypXi, hypProdField]
  rw [h1, h2, hypProdField_mlieBracket (X₁ := 0) (Y₁ := ddtField) (X₂ := X') (Y₂ := 0) p
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt (by simp))
    (contMDiff_ddtField.mdifferentiableAt (by simp))
    (hX'.mdifferentiableAt (by simp))
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace J)).mdifferentiableAt (by simp))]
  apply hyp_ext_tan
  · simp [hypProdField, VectorField.mlieBracket_zero_left]
  · simp [hypProdField, VectorField.mlieBracket_zero_right]

theorem mlieBracket_hypHorLift_hypHorLift {Q : AlmostParacomplexMetricStructure J N}
    {X' Y' : Π y : N, TangentSpace J y}
    (hX' : ContMDiff J J.tangent ∞ (T% X')) (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : HypManifold Q) :
    mlieBracket (𝓘(ℝ).prod J) (hypHorLift (Q := Q) X') (hypHorLift (Q := Q) Y') p =
      hypHorLift (Q := Q) (mlieBracket J X' Y') p := by
  have h1 : hypHorLift (Q := Q) X' = hypProdField (Q := Q) 0 X' := by
    funext q; apply hyp_ext_tan
    · simp [hypHorLift, hypProdField]
    · simp only [toHyp_hypHorLift, hypProdField, toHyp_ofHyp]
  have h2 : hypHorLift (Q := Q) Y' = hypProdField (Q := Q) 0 Y' := by
    funext q; apply hyp_ext_tan
    · simp [hypHorLift, hypProdField]
    · simp only [toHyp_hypHorLift, hypProdField, toHyp_ofHyp]
  rw [h1, h2, hypProdField_mlieBracket (X₁ := 0) (Y₁ := 0) (X₂ := X') (Y₂ := Y') p
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt (by simp))
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt (by simp))
    (hX'.mdifferentiableAt (by simp))
    (hY'.mdifferentiableAt (by simp))]
  apply hyp_ext_tan
  · simp [hypProdField]
  · simp [hypProdField, hypHorLift]

end HyperbolicMetric

end Papers.arxiv_2104_11053

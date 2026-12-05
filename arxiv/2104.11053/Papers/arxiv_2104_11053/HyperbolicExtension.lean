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

public import Papers.arxiv_2104_11053.HyperbolicMetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Levi-Civita Connection and Classification of `𝒮(𝒩)` (Section 3, Theorem 3.2)

This module formalizes the Levi-Civita connection (`\eqref{S-nn}`), the Lee vector relation
(`\eqref{ta-ta'}`), the adapted `φ`-basis components (`\eqref{S-hijgij}`–`\eqref{Fijk14}`), and
**Theorem 3.2** (``, classifying `(𝒮(𝒩), φ, ξ, η, g)` in `ℱ₁ ⊕ ℱ₄`, in `ℱ₄` iff
`(𝒩, P, h)` is a `𝒲₀`-manifold, and never in `ℱ₁`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2104_11053

section Hyperbolic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-! ### Levi-Civita Connection on `𝒮(𝒩)` (`\eqref{S-nn}`) -/

theorem hyp_ext_tan_inner {Q : AlmostParacomplexMetricStructure J N} {p : HypManifold Q}
    {u v : TangentSpace (𝓘(ℝ).prod J) p}
    (hxi : inner ℝ u (hypXi p) = inner ℝ v (hypXi p))
    (hhor : ∀ (Z' : Π y : N, TangentSpace J y),
      ContMDiff J J.tangent ∞ (T% Z') →
      inner ℝ u (hypHorLift Z' p) = inner ℝ v (hypHorLift Z' p)) :
    u = v := by
  apply hyp_ext_tan
  · simpa [hypManifold_inner] using hxi
  · have hpt : ∀ z' : TangentSpace J p.ofWithMetric.2,
        inner ℝ (Real.cosh (2 * tCoord p.ofWithMetric.1) • (toHyp u).2 +
            Real.sinh (2 * tCoord p.ofWithMetric.1) • Q.P p.ofWithMetric.2 (toHyp u).2) z' =
          inner ℝ (Real.cosh (2 * tCoord p.ofWithMetric.1) • (toHyp v).2 +
            Real.sinh (2 * tCoord p.ofWithMetric.1) • Q.P p.ofWithMetric.2 (toHyp v).2) z' := by
      intro z'
      obtain ⟨Z', hZ', hZ'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ z'
      have h := hhor Z' hZ'
      rw [hypManifold_inner, hypManifold_inner] at h
      simp only [toHyp_hypHorLift, hZ'p, mul_zero, zero_add] at h
      simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
        Q.inner_P_left]
      exact h
    have heq := ext_inner_right ℝ hpt
    set c := Real.cosh (2 * tCoord p.ofWithMetric.1)
    set s := Real.sinh (2 * tCoord p.ofWithMetric.1)
    have hP : c • Q.P p.ofWithMetric.2 (toHyp u).2 + s • (toHyp u).2 =
        c • Q.P p.ofWithMetric.2 (toHyp v).2 + s • (toHyp v).2 := by
      have h := congrArg (Q.P p.ofWithMetric.2) heq
      simp only [map_add, map_smul, Q.P_apply_P] at h
      exact h
    have h1 : (c ^ 2 - s ^ 2) • (toHyp u).2 = (c ^ 2 - s ^ 2) • (toHyp v).2 := by
      calc (c ^ 2 - s ^ 2) • (toHyp u).2
          = c • (c • (toHyp u).2 + s • Q.P p.ofWithMetric.2 (toHyp u).2) -
              s • (c • Q.P p.ofWithMetric.2 (toHyp u).2 + s • (toHyp u).2) := by
            module
        _ = c • (c • (toHyp v).2 + s • Q.P p.ofWithMetric.2 (toHyp v).2) -
              s • (c • Q.P p.ofWithMetric.2 (toHyp v).2 + s • (toHyp v).2) := by
            rw [heq, hP]
        _ = (c ^ 2 - s ^ 2) • (toHyp v).2 := by module
    have hcs : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (2 * tCoord p.ofWithMetric.1)
    simpa [hcs] using h1

omit [FiniteDimensional ℝ F] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
private lemma mvfderiv_add_prod {f g : RPos × N → ℝ} {q : RPos × N}
    (hf : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) f q)
    (hg : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) g q)
    (v : TangentSpace (𝓘(ℝ).prod J) q) :
    mvfderiv (𝓘(ℝ).prod J) (fun x ↦ f x + g x) q v =
      mvfderiv (𝓘(ℝ).prod J) f q v + mvfderiv (𝓘(ℝ).prod J) g q v :=
  DFunLike.congr_fun (hf.hasMFDerivAt.add hg.hasMFDerivAt).mfderiv v

private theorem mvfderiv_hyp_inner_hor_hor_hypXi {Q : AlmostParacomplexMetricStructure J N}
    {A' B' : Π y : N, TangentSpace J y}
    (hA' : ContMDiff J J.tangent ∞ (T% A')) (hB' : ContMDiff J J.tangent ∞ (T% B'))
    (p : HypManifold Q) :
    mvfderiv (𝓘(ℝ).prod J)
        (fun q : HypManifold Q ↦ inner ℝ (hypHorLift A' q) (hypHorLift B' q)) p (hypXi p) =
      2 * inner ℝ (hypHorLift A' p) (hypHorLift (fun y ↦ Q.P y (B' y)) p) := by
  let f₁ : RPos → ℝ := fun t ↦ Real.cosh (2 * tCoord t)
  let f₂ : RPos → ℝ := fun t ↦ Real.sinh (2 * tCoord t)
  let g₁ : N → ℝ := fun y ↦ inner ℝ (A' y) (B' y)
  let g₂ : N → ℝ := fun y ↦ inner ℝ (A' y) (Q.P y (B' y))
  have hf₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f₁ :=
    Real.contDiff_cosh.contMDiff.comp (contMDiff_const.mul contMDiff_tCoord)
  have hf₂ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f₂ :=
    Real.contDiff_sinh.contMDiff.comp (contMDiff_const.mul contMDiff_tCoord)
  have hg₁ : MDifferentiableAt J 𝓘(ℝ) g₁ p.ofWithMetric.2 :=
    TauCeti.Manifold.mdifferentiableAt_inner
      (hA'.mdifferentiableAt (by simp)) (hB'.mdifferentiableAt (by simp))
  have hg₂ : MDifferentiableAt J 𝓘(ℝ) g₂ p.ofWithMetric.2 :=
    TauCeti.Manifold.mdifferentiableAt_inner
      (hA'.mdifferentiableAt (by simp)) ((Q.contMDiff_P_apply hB').mdifferentiableAt (by simp))
  have hfun : (fun q : HypManifold Q ↦ inner ℝ (hypHorLift A' q) (hypHorLift B' q)) =
      (fun q : RPos × N ↦ f₁ q.1 * g₁ q.2 + f₂ q.1 * g₂ q.2) ∘ TauCeti.WithMetric.ofWithMetric := by
    funext q
    simp [f₁, f₂, g₁, g₂, hypManifold_inner]
  rw [hfun, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
  have hv : mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p
      (hypXi (Q := Q) p) =
      TauCeti.Manifold.prodVectorField ddtField (0 : Π y : N, TangentSpace J y)
        p.ofWithMetric := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    ext
    · have h1 := congrArg Prod.fst (toHyp_hypXi (Q := Q) p)
      simp only [toHyp_def, toRealTan_def] at h1
      exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.ofWithMetric.1).injective
        (h1.trans (toRealTan_ofRealTan p.ofWithMetric.1 1).symm)
    · have h2 := congrArg Prod.snd (toHyp_hypXi (Q := Q) p)
      simpa only [toHyp_def, Pi.zero_apply] using h2
  rw [hv]
  have hprod1 : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ)
      (fun q : RPos × N ↦ f₁ q.1 * g₁ q.2) p.ofWithMetric :=
    ((hf₁.mdifferentiableAt (by simp)).comp p.ofWithMetric mdifferentiableAt_fst).mul
      (hg₁.comp p.ofWithMetric mdifferentiableAt_snd)
  have hprod2 : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ)
      (fun q : RPos × N ↦ f₂ q.1 * g₂ q.2) p.ofWithMetric :=
    ((hf₂.mdifferentiableAt (by simp)).comp p.ofWithMetric mdifferentiableAt_fst).mul
      (hg₂.comp p.ofWithMetric mdifferentiableAt_snd)
  rw [mvfderiv_add_prod hprod1 hprod2,
    TauCeti.mvfderiv_comp_fst_mul_comp_snd_apply (I := 𝓘(ℝ)) (J := J)
      (hf₁.mdifferentiableAt (by simp)) hg₁,
    TauCeti.mvfderiv_comp_fst_mul_comp_snd_apply (I := 𝓘(ℝ)) (J := J)
      (hf₂.mdifferentiableAt (by simp)) hg₂]
  have hdf₁ : mvfderiv 𝓘(ℝ) f₁ p.ofWithMetric.1 (ddtField p.ofWithMetric.1) =
      2 * Real.sinh (2 * tCoord p.ofWithMetric.1) := by
    have hreal := (Real.hasDerivAt_cosh (2 * tCoord p.ofWithMetric.1)).comp
      (tCoord p.ofWithMetric.1) ((hasDerivAt_id (tCoord p.ofWithMetric.1)).const_mul (2 : ℝ))
    have hd := hreal.hasFDerivAt.hasMFDerivAt.comp p.ofWithMetric.1
      ((contMDiff_tCoord.mdifferentiableAt (by simp)).hasMFDerivAt)
    have h := DFunLike.congr_fun hd.mfderiv (ddtField p.ofWithMetric.1)
    change mvfderiv 𝓘(ℝ) f₁ p.ofWithMetric.1 (ddtField p.ofWithMetric.1) =
      (ContinuousLinearMap.toSpanSingleton ℝ (Real.sinh (2 * tCoord p.ofWithMetric.1) * (2 * 1)))
        (mvfderiv 𝓘(ℝ) tCoord p.ofWithMetric.1 (ddtField p.ofWithMetric.1)) at h
    rw [h, mvfderiv_tCoord_apply, toRealTan_ddtField,
      ContinuousLinearMap.toSpanSingleton_apply]
    ring
  have hdf₂ : mvfderiv 𝓘(ℝ) f₂ p.ofWithMetric.1 (ddtField p.ofWithMetric.1) =
      2 * Real.cosh (2 * tCoord p.ofWithMetric.1) := by
    have hreal := (Real.hasDerivAt_sinh (2 * tCoord p.ofWithMetric.1)).comp
      (tCoord p.ofWithMetric.1) ((hasDerivAt_id (tCoord p.ofWithMetric.1)).const_mul (2 : ℝ))
    have hd := hreal.hasFDerivAt.hasMFDerivAt.comp p.ofWithMetric.1
      ((contMDiff_tCoord.mdifferentiableAt (by simp)).hasMFDerivAt)
    have h := DFunLike.congr_fun hd.mfderiv (ddtField p.ofWithMetric.1)
    change mvfderiv 𝓘(ℝ) f₂ p.ofWithMetric.1 (ddtField p.ofWithMetric.1) =
      (ContinuousLinearMap.toSpanSingleton ℝ (Real.cosh (2 * tCoord p.ofWithMetric.1) * (2 * 1)))
        (mvfderiv 𝓘(ℝ) tCoord p.ofWithMetric.1 (ddtField p.ofWithMetric.1)) at h
    rw [h, mvfderiv_tCoord_apply, toRealTan_ddtField,
      ContinuousLinearMap.toSpanSingleton_apply]
    ring
  simp only [TauCeti.Manifold.prodVectorField_fst, TauCeti.Manifold.prodVectorField_snd,
    Pi.zero_apply, hdf₁, hdf₂, map_zero, mul_zero, add_zero]
  dsimp only [f₁, f₂, g₁, g₂]
  simp only [hypManifold_inner, toHyp_hypHorLift, zero_mul, zero_add, Q.P_apply_P]
  ring

private theorem mvfderiv_hyp_inner_hor_hor_hor {Q : AlmostParacomplexMetricStructure J N}
    {A' B' Z' : Π y : N, TangentSpace J y}
    (hA' : ContMDiff J J.tangent ∞ (T% A')) (hB' : ContMDiff J J.tangent ∞ (T% B'))
    (_hZ' : ContMDiff J J.tangent ∞ (T% Z')) (p : HypManifold Q) :
    mvfderiv (𝓘(ℝ).prod J)
        (fun q : HypManifold Q ↦ inner ℝ (hypHorLift A' q) (hypHorLift B' q))
        p (hypHorLift Z' p) =
      inner ℝ (hypHorLift (fun y ↦ leviCivitaConnection J N A' y (Z' y)) p)
          (hypHorLift B' p) +
        inner ℝ (hypHorLift A' p)
          (hypHorLift (fun y ↦ leviCivitaConnection J N B' y (Z' y)) p) +
        Real.sinh (2 * tCoord p.ofWithMetric.1) *
          inner ℝ (A' p.ofWithMetric.2) (Q.covDerivPOp p.ofWithMetric.2 (Z' p.ofWithMetric.2)
            (B' p.ofWithMetric.2)) := by
  let f₁ : RPos → ℝ := fun t ↦ Real.cosh (2 * tCoord t)
  let f₂ : RPos → ℝ := fun t ↦ Real.sinh (2 * tCoord t)
  let g₁ : N → ℝ := fun y ↦ inner ℝ (A' y) (B' y)
  let g₂ : N → ℝ := fun y ↦ inner ℝ (A' y) (Q.P y (B' y))
  have hf₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f₁ :=
    Real.contDiff_cosh.contMDiff.comp (contMDiff_const.mul contMDiff_tCoord)
  have hf₂ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f₂ :=
    Real.contDiff_sinh.contMDiff.comp (contMDiff_const.mul contMDiff_tCoord)
  have hg₁ : MDifferentiableAt J 𝓘(ℝ) g₁ p.ofWithMetric.2 :=
    TauCeti.Manifold.mdifferentiableAt_inner
      (hA'.mdifferentiableAt (by simp)) (hB'.mdifferentiableAt (by simp))
  have hg₂ : MDifferentiableAt J 𝓘(ℝ) g₂ p.ofWithMetric.2 :=
    TauCeti.Manifold.mdifferentiableAt_inner
      (hA'.mdifferentiableAt (by simp)) ((Q.contMDiff_P_apply hB').mdifferentiableAt (by simp))
  have hfun : (fun q : HypManifold Q ↦ inner ℝ (hypHorLift A' q) (hypHorLift B' q)) =
      (fun q : RPos × N ↦ f₁ q.1 * g₁ q.2 + f₂ q.1 * g₂ q.2) ∘ TauCeti.WithMetric.ofWithMetric := by
    funext q
    simp [f₁, f₂, g₁, g₂, hypManifold_inner]
  rw [hfun, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
  have hv : mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p
      (hypHorLift (Q := Q) Z' p) =
      TauCeti.Manifold.prodVectorField (0 : Π t : RPos, TangentSpace 𝓘(ℝ) t) Z'
        p.ofWithMetric := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    ext
    · have h1 := congrArg Prod.fst (toHyp_hypHorLift (Q := Q) Z' p)
      simp only [toHyp_def, toRealTan_def] at h1
      exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.ofWithMetric.1).injective
        (h1.trans (map_zero _).symm)
    · have h2 := congrArg Prod.snd (toHyp_hypHorLift (Q := Q) Z' p)
      simpa only [toHyp_def] using h2
  rw [hv]
  have hprod1 : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ)
      (fun q : RPos × N ↦ f₁ q.1 * g₁ q.2) p.ofWithMetric :=
    ((hf₁.mdifferentiableAt (by simp)).comp p.ofWithMetric mdifferentiableAt_fst).mul
      (hg₁.comp p.ofWithMetric mdifferentiableAt_snd)
  have hprod2 : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ)
      (fun q : RPos × N ↦ f₂ q.1 * g₂ q.2) p.ofWithMetric :=
    ((hf₂.mdifferentiableAt (by simp)).comp p.ofWithMetric mdifferentiableAt_fst).mul
      (hg₂.comp p.ofWithMetric mdifferentiableAt_snd)
  rw [mvfderiv_add_prod hprod1 hprod2,
    TauCeti.mvfderiv_comp_fst_mul_comp_snd_apply (I := 𝓘(ℝ)) (J := J)
      (hf₁.mdifferentiableAt (by simp)) hg₁,
    TauCeti.mvfderiv_comp_fst_mul_comp_snd_apply (I := 𝓘(ℝ)) (J := J)
      (hf₂.mdifferentiableAt (by simp)) hg₂]
  simp only [TauCeti.Manifold.prodVectorField_fst, TauCeti.Manifold.prodVectorField_snd,
    Pi.zero_apply, map_zero, zero_mul, zero_add]
  have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := J) (M := N)
  have hmc1 := hmc.mvfderiv_inner_eq Z'
    (hA'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
    (hB'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
  have hmc2 := hmc.mvfderiv_inner_eq Z'
    (hA'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
    ((Q.contMDiff_P_apply hB').mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
  have hcovP : leviCivitaConnection J N (fun y ↦ Q.P y (B' y)) p.ofWithMetric.2
      (Z' p.ofWithMetric.2) =
      Q.covDerivPOp p.ofWithMetric.2 (Z' p.ofWithMetric.2) (B' p.ofWithMetric.2) +
        Q.P p.ofWithMetric.2
          (leviCivitaConnection J N B' p.ofWithMetric.2 (Z' p.ofWithMetric.2)) := by
    rw [Q.covDerivPOp_eq_covDerivP Z' hB', AlmostParacomplexMetricStructure.covDerivP_def]
    abel
  dsimp only [f₁, f₂, g₁, g₂] at hmc1 hmc2 ⊢
  rw [hmc1, hmc2, hcovP, inner_add_right]
  simp only [hypManifold_inner, toHyp_hypHorLift, zero_mul, zero_add]
  ring

/-- The metric dual vector field `θ'♯` of the Lee form `θ'` on `(𝒩, P, h)` (`\eqref{S-nn}`). -/
@[expose] def leeSharp (Q : AlmostParacomplexMetricStructure J N) (y : N) : TangentSpace J y :=
  (InnerProductSpace.toDual ℝ (TangentSpace J y)).symm
    (LinearMap.toContinuousLinearMap
      { toFun := Q.leeFormTheta y
        map_add' := Q.leeFormTheta_add y
        map_smul' := Q.leeFormTheta_smul y })

omit [T2Space N] in
@[simp] theorem inner_leeSharp (Q : AlmostParacomplexMetricStructure J N) (y : N)
    (z' : TangentSpace J y) :
    inner ℝ (leeSharp Q y) z' = Q.leeFormTheta y z' :=
  InnerProductSpace.toDual_symm_apply

/-- Formula `\eqref{S-nn}` (eq. 1): on `𝒮(𝒩)` over a 2-dimensional paracomplex space-form
`(𝒩, P, h)`,
`∇_{x'} y' = ∇'_{x'} y' + (1/2) sinh(2t) {g(x', y') θ'♯ - g(x', P y') P θ'♯} - g(x', P y') ξ`. -/
theorem hyp_leviCivita_hor_hor (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)]
    {X' Y' : Π y : N, TangentSpace J y}
    (hX' : ContMDiff J J.tangent ∞ (T% X')) (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : HypManifold Q) :
    leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
        (hypHorLift Y') p (hypHorLift X' p) =
      hypHorLift (fun y ↦ leviCivitaConnection J N Y' y (X' y)) p +
        ((1 / 2) * Real.sinh (2 * tCoord p.ofWithMetric.1)) •
          hypHorLift (fun y ↦
            inner ℝ (hypHorLift X' p) (hypHorLift Y' p) • leeSharp Q y -
              inner ℝ (hypHorLift X' p) (hypHorLift (fun z ↦ Q.P z (Y' z)) p) •
                Q.P y (leeSharp Q y)) p -
        inner ℝ (hypHorLift X' p) (hypHorLift (fun z ↦ Q.P z (Y' z)) p) • hypXi p := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  have hXi : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (hypXi (Q := Q))) p := contMDiff_hypXi.mdifferentiableAt (by simp)
  have hinner_xi : ∀ (A' : Π y : N, TangentSpace J y),
      (fun q : HypManifold Q ↦ inner ℝ (hypHorLift A' q) (hypXi q)) = fun _ ↦ 0 :=
    fun A' ↦ funext fun q ↦ by simp [hypManifold_inner]
  have hinner_xi' : ∀ (A' : Π y : N, TangentSpace J y),
      (fun q : HypManifold Q ↦ inner ℝ (hypXi q) (hypHorLift A' q)) = fun _ ↦ 0 :=
    fun A' ↦ funext fun q ↦ by simp [hypManifold_inner]
  apply hyp_ext_tan_inner
  · have hkXi := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
      (I := 𝓘(ℝ).prod J) (M := HypManifold Q)
      (mdifferentiableAt_hypHorLift hX' p) (mdifferentiableAt_hypHorLift hY' p) hXi
    rw [TauCeti.Manifold.koszul_apply, mlieBracket_hypHorLift_hypHorLift hX' hY',
      mlieBracket_hypHorLift_hypXi hX', mlieBracket_hypHorLift_hypXi hY',
      hinner_xi Y', hinner_xi' X', mvfderiv_hyp_inner_hor_hor_hypXi hX' hY'] at hkXi
    simp only [mvfderiv_const, zero_apply, hypManifold_inner,
      toHyp_hypHorLift, toHyp_hypXi, zero_mul, mul_zero,
      map_zero, inner_zero_left, inner_zero_right, add_zero, zero_sub, Q.P_apply_P] at hkXi
    simp only [inner_sub_left, inner_add_left, inner_smul_left, hypManifold_inner,
      toHyp_hypHorLift, toHyp_hypXi, zero_mul, one_mul, mul_zero,
      map_zero, inner_zero_right, add_zero, starRingEnd_apply, star_trivial, Q.P_apply_P]
    linarith
  · intro Z' hZ'
    have hkZ := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
      (I := 𝓘(ℝ).prod J) (M := HypManifold Q)
      (mdifferentiableAt_hypHorLift hX' p) (mdifferentiableAt_hypHorLift hY' p)
      (mdifferentiableAt_hypHorLift hZ' p)
    rw [TauCeti.Manifold.koszul_apply, mlieBracket_hypHorLift_hypHorLift hX' hY',
      mlieBracket_hypHorLift_hypHorLift hX' hZ',
      mlieBracket_hypHorLift_hypHorLift hY' hZ',
      mvfderiv_hyp_inner_hor_hor_hor hY' hZ' hX',
      mvfderiv_hyp_inner_hor_hor_hor hZ' hX' hY',
      mvfderiv_hyp_inner_hor_hor_hor hX' hY' hZ'] at hkZ
    have htor_XY : leviCivitaConnection J N Y' p.ofWithMetric.2 (X' p.ofWithMetric.2) -
        leviCivitaConnection J N X' p.ofWithMetric.2 (Y' p.ofWithMetric.2) =
        mlieBracket J X' Y' p.ofWithMetric.2 :=
      (CovariantDerivative.torsion_eq_zero_iff (leviCivitaConnection J N)).mp
        (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := J) (M := N)).torsion
        (hX'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
        (hY'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
    have htor_XZ : leviCivitaConnection J N Z' p.ofWithMetric.2 (X' p.ofWithMetric.2) -
        leviCivitaConnection J N X' p.ofWithMetric.2 (Z' p.ofWithMetric.2) =
        mlieBracket J X' Z' p.ofWithMetric.2 :=
      (CovariantDerivative.torsion_eq_zero_iff (leviCivitaConnection J N)).mp
        (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := J) (M := N)).torsion
        (hX'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
        (hZ'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
    have htor_YZ : leviCivitaConnection J N Z' p.ofWithMetric.2 (Y' p.ofWithMetric.2) -
        leviCivitaConnection J N Y' p.ofWithMetric.2 (Z' p.ofWithMetric.2) =
        mlieBracket J Y' Z' p.ofWithMetric.2 :=
      (CovariantDerivative.torsion_eq_zero_iff (leviCivitaConnection J N)).mp
        (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := J) (M := N)).torsion
        (hY'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
        (hZ'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
    have hW1 := Q.tensorF_eq_W1_of_dim_two hdim2 p.ofWithMetric.2
    have hF_eval : ∀ (U V W : TangentSpace J p.ofWithMetric.2),
        inner ℝ U (Q.covDerivPOp p.ofWithMetric.2 V W) =
          (1 / 2) * (inner ℝ V W * Q.leeFormTheta p.ofWithMetric.2 U +
            inner ℝ V U * Q.leeFormTheta p.ofWithMetric.2 W -
            inner ℝ V (Q.P p.ofWithMetric.2 W) *
              Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 U) -
            inner ℝ V (Q.P p.ofWithMetric.2 U) *
              Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 W)) := by
      intro U V W
      conv_lhs => rw [real_inner_comm, ← Q.tensorF_def]
      rw [hW1, Q.leeFormThetaStar_eq_neg_leeFormTheta_P, Q.leeFormThetaStar_eq_neg_leeFormTheta_P]
      ring
    have hW1_comb :
        inner ℝ (Y' p.ofWithMetric.2)
            (Q.covDerivPOp p.ofWithMetric.2 (X' p.ofWithMetric.2) (Z' p.ofWithMetric.2)) +
          inner ℝ (Z' p.ofWithMetric.2)
            (Q.covDerivPOp p.ofWithMetric.2 (Y' p.ofWithMetric.2) (X' p.ofWithMetric.2)) -
          inner ℝ (X' p.ofWithMetric.2)
            (Q.covDerivPOp p.ofWithMetric.2 (Z' p.ofWithMetric.2) (Y' p.ofWithMetric.2)) =
        inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) *
            Q.leeFormTheta p.ofWithMetric.2 (Z' p.ofWithMetric.2) -
          inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) *
            Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2)) := by
      rw [hF_eval, hF_eval, hF_eval]
      have h1 : inner ℝ (Z' p.ofWithMetric.2) (X' p.ofWithMetric.2) =
          inner ℝ (X' p.ofWithMetric.2) (Z' p.ofWithMetric.2) := real_inner_comm _ _
      have h2 : inner ℝ (Z' p.ofWithMetric.2) (Y' p.ofWithMetric.2) =
          inner ℝ (Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2) := real_inner_comm _ _
      have h3 : inner ℝ (Y' p.ofWithMetric.2) (X' p.ofWithMetric.2) =
          inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) := real_inner_comm _ _
      have h4 : inner ℝ (Z' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (X' p.ofWithMetric.2)) =
          inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2)) :=
        (Q.inner_P_right _ _ _).trans (real_inner_comm _ _)
      have h5 : inner ℝ (Z' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) =
          inner ℝ (Y' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2)) :=
        (Q.inner_P_right _ _ _).trans (real_inner_comm _ _)
      have h6 : inner ℝ (Y' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (X' p.ofWithMetric.2)) =
          inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) :=
        (Q.inner_P_right _ _ _).trans (real_inner_comm _ _)
      rw [h1, h2, h3, h4, h5, h6]
      ring
    simp only [inner_sub_left, inner_add_left, inner_smul_left, hypManifold_inner,
      toHyp_hypHorLift, toHyp_hypXi, mul_zero, zero_add,
      inner_zero_left, sub_zero, starRingEnd_apply, star_trivial,
      inner_leeSharp, Q.inner_P_left, Q.P_apply_P] at hkZ ⊢
    have hsub1 : inner ℝ (mlieBracket J X' Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2) =
        inner ℝ (leviCivitaConnection J N Y' p.ofWithMetric.2 (X' p.ofWithMetric.2))
            (Z' p.ofWithMetric.2) -
          inner ℝ (leviCivitaConnection J N X' p.ofWithMetric.2 (Y' p.ofWithMetric.2))
            (Z' p.ofWithMetric.2) := by
      rw [← htor_XY, inner_sub_left]
    have hsub1P : inner ℝ (mlieBracket J X' Y' p.ofWithMetric.2)
          (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2)) =
        inner ℝ (leviCivitaConnection J N Y' p.ofWithMetric.2 (X' p.ofWithMetric.2))
            (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2)) -
          inner ℝ (leviCivitaConnection J N X' p.ofWithMetric.2 (Y' p.ofWithMetric.2))
            (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2)) := by
      rw [← htor_XY, inner_sub_left]
    have hsub2 : inner ℝ (mlieBracket J X' Z' p.ofWithMetric.2) (Y' p.ofWithMetric.2) =
        inner ℝ (leviCivitaConnection J N Z' p.ofWithMetric.2 (X' p.ofWithMetric.2))
            (Y' p.ofWithMetric.2) -
          inner ℝ (leviCivitaConnection J N X' p.ofWithMetric.2 (Z' p.ofWithMetric.2))
            (Y' p.ofWithMetric.2) := by
      rw [← htor_XZ, inner_sub_left]
    have hsub2P : inner ℝ (mlieBracket J X' Z' p.ofWithMetric.2)
          (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) =
        inner ℝ (leviCivitaConnection J N Z' p.ofWithMetric.2 (X' p.ofWithMetric.2))
            (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) -
          inner ℝ (leviCivitaConnection J N X' p.ofWithMetric.2 (Z' p.ofWithMetric.2))
            (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) := by
      rw [← htor_XZ, inner_sub_left]
    have hsub3 : inner ℝ (mlieBracket J Y' Z' p.ofWithMetric.2) (X' p.ofWithMetric.2) =
        inner ℝ (leviCivitaConnection J N Z' p.ofWithMetric.2 (Y' p.ofWithMetric.2))
            (X' p.ofWithMetric.2) -
          inner ℝ (leviCivitaConnection J N Y' p.ofWithMetric.2 (Z' p.ofWithMetric.2))
            (X' p.ofWithMetric.2) := by
      rw [← htor_YZ, inner_sub_left]
    have hsub3P : inner ℝ (mlieBracket J Y' Z' p.ofWithMetric.2)
          (Q.P p.ofWithMetric.2 (X' p.ofWithMetric.2)) =
        inner ℝ (leviCivitaConnection J N Z' p.ofWithMetric.2 (Y' p.ofWithMetric.2))
            (Q.P p.ofWithMetric.2 (X' p.ofWithMetric.2)) -
          inner ℝ (leviCivitaConnection J N Y' p.ofWithMetric.2 (Z' p.ofWithMetric.2))
            (Q.P p.ofWithMetric.2 (X' p.ofWithMetric.2)) := by
      rw [← htor_YZ, inner_sub_left]
    rw [hsub1, hsub1P, hsub2, hsub2P, hsub3, hsub3P] at hkZ
    have hs2 := real_inner_comm
      (leviCivitaConnection J N Y' p.ofWithMetric.2 (X' p.ofWithMetric.2)) (Z' p.ofWithMetric.2)
    have hs1 := real_inner_comm (Z' p.ofWithMetric.2)
      (leviCivitaConnection J N X' p.ofWithMetric.2 (Y' p.ofWithMetric.2))
    have hs3 := real_inner_comm (Y' p.ofWithMetric.2)
      (leviCivitaConnection J N X' p.ofWithMetric.2 (Z' p.ofWithMetric.2))
    have hs4 := real_inner_comm (Y' p.ofWithMetric.2)
      (leviCivitaConnection J N Z' p.ofWithMetric.2 (X' p.ofWithMetric.2))
    have hs5 := real_inner_comm (X' p.ofWithMetric.2)
      (leviCivitaConnection J N Y' p.ofWithMetric.2 (Z' p.ofWithMetric.2))
    have hs6 := real_inner_comm (X' p.ofWithMetric.2)
      (leviCivitaConnection J N Z' p.ofWithMetric.2 (Y' p.ofWithMetric.2))
    have hsP1 := (Q.inner_P_right p.ofWithMetric.2 (Z' p.ofWithMetric.2)
      (leviCivitaConnection J N X' p.ofWithMetric.2 (Y' p.ofWithMetric.2))).trans
      (real_inner_comm _ _)
    have hsP4 := (Q.inner_P_right p.ofWithMetric.2 (Y' p.ofWithMetric.2)
      (leviCivitaConnection J N Z' p.ofWithMetric.2 (X' p.ofWithMetric.2))).trans
      (real_inner_comm _ _)
    have hsP5 := (Q.inner_P_right p.ofWithMetric.2 (X' p.ofWithMetric.2)
      (leviCivitaConnection J N Y' p.ofWithMetric.2 (Z' p.ofWithMetric.2))).trans
      (real_inner_comm _ _)
    rw [hs1, hs3, hs4, hs5, hs6, hsP1, hsP4, hsP5] at hkZ
    have hcs : Real.cosh (2 * tCoord p.ofWithMetric.1) ^ 2 -
        Real.sinh (2 * tCoord p.ofWithMetric.1) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (2 * tCoord p.ofWithMetric.1)
    have hrhs_cs :
        Real.cosh (2 * tCoord p.ofWithMetric.1) *
            ((Real.cosh (2 * tCoord p.ofWithMetric.1) *
                  inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) +
                Real.sinh (2 * tCoord p.ofWithMetric.1) *
                  inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2))) *
              Q.leeFormTheta p.ofWithMetric.2 (Z' p.ofWithMetric.2) -
              (Real.cosh (2 * tCoord p.ofWithMetric.1) *
                  inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) +
                Real.sinh (2 * tCoord p.ofWithMetric.1) *
                  inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2)) *
              Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2))) +
          Real.sinh (2 * tCoord p.ofWithMetric.1) *
            ((Real.cosh (2 * tCoord p.ofWithMetric.1) *
                  inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) +
                Real.sinh (2 * tCoord p.ofWithMetric.1) *
                  inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2))) *
              Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2)) -
              (Real.cosh (2 * tCoord p.ofWithMetric.1) *
                  inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) +
                Real.sinh (2 * tCoord p.ofWithMetric.1) *
                  inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2)) *
              Q.leeFormTheta p.ofWithMetric.2 (Z' p.ofWithMetric.2)) =
        inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) *
            Q.leeFormTheta p.ofWithMetric.2 (Z' p.ofWithMetric.2) -
          inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) *
            Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2)) := by
      calc _ = (Real.cosh (2 * tCoord p.ofWithMetric.1) ^ 2 -
            Real.sinh (2 * tCoord p.ofWithMetric.1) ^ 2) *
          (inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) *
              Q.leeFormTheta p.ofWithMetric.2 (Z' p.ofWithMetric.2) -
            inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) *
              Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2))) := by
            ring
        _ = _ := by rw [hcs]; ring
    rw [hrhs_cs, ← hW1_comb]
    linarith

/-- Formula `\eqref{S-nn}` (eq. 2): `∇_ξ y' = P y'` on `𝒮(𝒩)`. -/
theorem hyp_leviCivita_xi_hor {Q : AlmostParacomplexMetricStructure J N}
    {Y' : Π y : N, TangentSpace J y} (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : HypManifold Q) :
    leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
        (hypHorLift Y') p (hypXi p) =
      hypHorLift (fun y ↦ Q.P y (Y' y)) p := by
  have hXi : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (hypXi (Q := Q))) p := contMDiff_hypXi.mdifferentiableAt (by simp)
  have hinner_xi : ∀ (A' : Π y : N, TangentSpace J y),
      (fun q : HypManifold Q ↦ inner ℝ (hypHorLift A' q) (hypXi q)) = fun _ ↦ 0 :=
    fun A' ↦ funext fun q ↦ by simp [hypManifold_inner]
  have hinner_xi' : ∀ (A' : Π y : N, TangentSpace J y),
      (fun q : HypManifold Q ↦ inner ℝ (hypXi q) (hypHorLift A' q)) = fun _ ↦ 0 :=
    fun A' ↦ funext fun q ↦ by simp [hypManifold_inner]
  have hinner_xixi : (fun q : HypManifold Q ↦ inner ℝ (hypXi q) (hypXi q)) = fun _ ↦ 1 :=
    funext fun q ↦ by rw [hypManifold_inner]; simp
  apply hyp_ext_tan_inner
  · have hkXi := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
      (I := 𝓘(ℝ).prod J) (M := HypManifold Q) hXi (mdifferentiableAt_hypHorLift hY' p) hXi
    rw [TauCeti.Manifold.koszul_apply, mlieBracket_self,
      mlieBracket_hypXi_hypHorLift hY', hinner_xi Y', hinner_xi' Y', hinner_xixi] at hkXi
    simp only [mvfderiv_const, zero_apply, Pi.zero_apply,
      inner_zero_left, add_zero, sub_self] at hkXi
    have hbr : inner ℝ (mlieBracket (𝓘(ℝ).prod J) (hypHorLift Y') hypXi p) (hypXi p) = 0 := by
      rw [mlieBracket_hypHorLift_hypXi hY', inner_zero_left]
    rw [hbr] at hkXi
    simp only [hypManifold_inner, toHyp_hypHorLift, toHyp_hypXi, zero_mul, mul_zero,
      map_zero, inner_zero_right, add_zero] at hkXi ⊢
    linarith
  · intro Z' hZ'
    have hkZ := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
      (I := 𝓘(ℝ).prod J) (M := HypManifold Q) hXi (mdifferentiableAt_hypHorLift hY' p)
      (mdifferentiableAt_hypHorLift hZ' p)
    rw [TauCeti.Manifold.koszul_apply, mlieBracket_hypXi_hypHorLift hY',
      mlieBracket_hypXi_hypHorLift hZ',
      mlieBracket_hypHorLift_hypHorLift hY' hZ',
      hinner_xi' Y', hinner_xi Z',
      mvfderiv_hyp_inner_hor_hor_hypXi hY' hZ'] at hkZ
    simp only [mvfderiv_const, zero_apply, hypManifold_inner,
      toHyp_hypHorLift, toHyp_hypXi, zero_mul, mul_zero,
      map_zero, inner_zero_left, inner_zero_right, zero_add, add_zero, sub_zero,
      Q.P_apply_P, Q.inner_P_left] at hkZ ⊢
    linarith

/-- Formula `\eqref{S-nn}` (eq. 3): `∇_{x'} ξ = P x'` on `𝒮(𝒩)`. -/
theorem hyp_leviCivita_hor_xi {Q : AlmostParacomplexMetricStructure J N}
    {X' : Π y : N, TangentSpace J y} (hX' : ContMDiff J J.tangent ∞ (T% X'))
    (p : HypManifold Q) :
    leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
        (hypXi (Q := Q)) p (hypHorLift X' p) =
      hypHorLift (fun y ↦ Q.P y (X' y)) p := by
  have h2 : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (hypXi (Q := Q))) p := contMDiff_hypXi.mdifferentiableAt (by simp)
  have htors := (CovariantDerivative.torsion_eq_zero_iff
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q))).mp
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection
      (I := 𝓘(ℝ).prod J) (M := HypManifold Q)).torsion (mdifferentiableAt_hypHorLift hX' p) h2
  rw [mlieBracket_hypHorLift_hypXi hX'] at htors
  exact (sub_eq_zero.mp htors).trans (hyp_leviCivita_xi_hor hX' p)

/-- Formula `\eqref{S-nn}` (eq. 4): `∇_ξ ξ = 0` on `𝒮(𝒩)`. -/
theorem hyp_leviCivita_xi_xi (Q : AlmostParacomplexMetricStructure J N)
    (p : HypManifold Q) :
    leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
      (hypXi (Q := Q)) p (hypXi p) = 0 := by
  have hXi : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (hypXi (Q := Q))) p := contMDiff_hypXi.mdifferentiableAt (by simp)
  have hinner_xi : ∀ (Z' : Π y : N, TangentSpace J y),
      (fun q : HypManifold Q ↦ inner ℝ (hypHorLift Z' q) (hypXi q)) = fun _ ↦ 0 :=
    fun Z' ↦ funext fun q ↦ by simp [hypManifold_inner]
  have hinner_xi' : ∀ (Z' : Π y : N, TangentSpace J y),
      (fun q : HypManifold Q ↦ inner ℝ (hypXi q) (hypHorLift Z' q)) = fun _ ↦ 0 :=
    fun Z' ↦ funext fun q ↦ by simp [hypManifold_inner]
  have hinner_xixi : (fun q : HypManifold Q ↦ inner ℝ (hypXi q) (hypXi q)) = fun _ ↦ 1 :=
    funext fun q ↦ by rw [hypManifold_inner]; simp
  apply hyp_ext_tan_inner
  · have hkXi := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
      (I := 𝓘(ℝ).prod J) (M := HypManifold Q) hXi hXi hXi
    rw [TauCeti.Manifold.koszul_apply, mlieBracket_self, hinner_xixi] at hkXi
    simp only [mvfderiv_const, zero_apply, Pi.zero_apply, add_zero, sub_self,
      inner_zero_left] at hkXi ⊢
    linarith
  · intro Z' hZ'
    have hkZ := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
      (I := 𝓘(ℝ).prod J) (M := HypManifold Q) hXi hXi (mdifferentiableAt_hypHorLift hZ' p)
    rw [TauCeti.Manifold.koszul_apply, mlieBracket_self,
      mlieBracket_hypXi_hypHorLift hZ', hinner_xi Z', hinner_xi' Z', hinner_xixi] at hkZ
    simp only [mvfderiv_const, zero_apply, Pi.zero_apply,
      inner_zero_left, add_zero, sub_self] at hkZ ⊢
    linarith

/-! ### Adapted `φ`-Basis Components (`\eqref{S-hijgij}`–`\eqref{Fijk14}`) & Theorem 3.2 -/

/-- Formula `\eqref{ta-ta'}` (horizontal dual relation): for `u = cosh(2t) θ'♯ - sinh(2t) P θ'♯`
and any horizontal vector `z'`, `g(u, z') = θ'(z')`. -/
theorem hyp_leeSharp_hor_inner (Q : AlmostParacomplexMetricStructure J N) (p : HypManifold Q)
    (z' : TangentSpace J p.ofWithMetric.2) :
    inner ℝ (ofHyp p (0, Real.cosh (2 * tCoord p.ofWithMetric.1) • leeSharp Q p.ofWithMetric.2 -
        Real.sinh (2 * tCoord p.ofWithMetric.1) •
          Q.P p.ofWithMetric.2 (leeSharp Q p.ofWithMetric.2)))
      (ofHyp p (0, z')) =
      Q.leeFormTheta p.ofWithMetric.2 z' := by
  rw [hypManifold_inner]
  simp only [toHyp_ofHyp, zero_mul, zero_add, inner_sub_left, inner_smul_left,
    starRingEnd_apply, star_trivial, inner_leeSharp, Q.inner_P_left, Q.P_apply_P]
  have hcs : Real.cosh (2 * tCoord p.ofWithMetric.1) ^ 2 -
      Real.sinh (2 * tCoord p.ofWithMetric.1) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (2 * tCoord p.ofWithMetric.1)
  calc _ = (Real.cosh (2 * tCoord p.ofWithMetric.1) ^ 2 -
        Real.sinh (2 * tCoord p.ofWithMetric.1) ^ 2) * Q.leeFormTheta p.ofWithMetric.2 z' := by
        ring
    _ = Q.leeFormTheta p.ofWithMetric.2 z' := by rw [hcs, one_mul]

/-- Construct the adapted `φ`-basis `{e₀, e₁, e₂}` at `p = (t, y) ∈ 𝒮(𝒩)` from an `h`-orthonormal
`P`-basis `{e'₁, e'₂}` of `T_y 𝒩` (`\eqref{S-hijgij}`):
`e₀ = ξ = ∂/∂t`, `e₁ = cosh(t) e'₁ - sinh(t) e'₂`, `e₂ = -sinh(t) e'₁ + cosh(t) e'₂`. -/
@[expose] def hypPhiBasis {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q)
    (e'₁ e'₂ : TangentSpace J p.ofWithMetric.2)
    (hPe₁ : Q.P p.ofWithMetric.2 e'₁ = e'₂) (hPe₂ : Q.P p.ofWithMetric.2 e'₂ = e'₁)
    (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
    (he₁₂ : inner ℝ e'₁ e'₂ = 0) :
    PhiBasis3 (hypApapR Q) p where
  e
    | 0 => hypXi p
    | 1 => ofHyp p (0, Real.cosh (tCoord p.ofWithMetric.1) • e'₁ -
        Real.sinh (tCoord p.ofWithMetric.1) • e'₂)
    | 2 => ofHyp p (0, -Real.sinh (tCoord p.ofWithMetric.1) • e'₁ +
        Real.cosh (tCoord p.ofWithMetric.1) • e'₂)
  e0_eq_ξ := (hypApapR_ξ Q p).symm
  φ_e1 := by
    dsimp only
    rw [hypApapR_φ]
    apply hyp_ext_tan
    · simp
    · simp only [toHyp_hypPhi, toHyp_ofHyp, map_sub, map_smul, hPe₁, hPe₂]
      module
  φ_e2 := by
    dsimp only
    rw [hypApapR_φ]
    apply hyp_ext_tan
    · simp
    · simp only [toHyp_hypPhi, toHyp_ofHyp, map_add, map_smul, hPe₁, hPe₂]
      module
  orthonormal := by
    have he₂₁ : inner ℝ e'₂ e'₁ = 0 := by rw [real_inner_comm]; exact he₁₂
    have hch : Real.cosh (2 * tCoord p.ofWithMetric.1) =
        Real.cosh (tCoord p.ofWithMetric.1) ^ 2 + Real.sinh (tCoord p.ofWithMetric.1) ^ 2 :=
      Real.cosh_two_mul _
    have hsh : Real.sinh (2 * tCoord p.ofWithMetric.1) =
        2 * Real.sinh (tCoord p.ofWithMetric.1) * Real.cosh (tCoord p.ofWithMetric.1) :=
      Real.sinh_two_mul _
    have hcs : Real.cosh (tCoord p.ofWithMetric.1) ^ 2 -
        Real.sinh (tCoord p.ofWithMetric.1) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    have hsq : -(Real.cosh (tCoord p.ofWithMetric.1) ^ 2 *
          Real.sinh (tCoord p.ofWithMetric.1) ^ 2 * 2) +
        Real.cosh (tCoord p.ofWithMetric.1) ^ 4 +
        Real.sinh (tCoord p.ofWithMetric.1) ^ 4 = 1 := by
      calc -(Real.cosh (tCoord p.ofWithMetric.1) ^ 2 *
              Real.sinh (tCoord p.ofWithMetric.1) ^ 2 * 2) +
            Real.cosh (tCoord p.ofWithMetric.1) ^ 4 +
            Real.sinh (tCoord p.ofWithMetric.1) ^ 4
          = (Real.cosh (tCoord p.ofWithMetric.1) ^ 2 -
              Real.sinh (tCoord p.ofWithMetric.1) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hcs]; norm_num
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
        hypManifold_inner, toHyp_hypXi, toHyp_ofHyp, zero_mul, one_mul,
        mul_zero, zero_add, add_zero, map_zero, inner_zero_left, inner_zero_right,
        map_add, map_sub, map_smul, map_neg, hPe₁, hPe₂,
        inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, he₁₁, he₂₂, he₁₂, he₂₁, hch, hsh] <;>
      first | ring1 | (ring_nf; exact hsq)

theorem hypPhiBasis_e1_toHyp {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q)
    (e'₁ e'₂ : TangentSpace J p.ofWithMetric.2)
    (hPe₁ : Q.P p.ofWithMetric.2 e'₁ = e'₂) (hPe₂ : Q.P p.ofWithMetric.2 e'₂ = e'₁)
    (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
    (he₁₂ : inner ℝ e'₁ e'₂ = 0) :
    (toHyp ((hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂).e 1)).2 =
      Real.cosh (tCoord p.ofWithMetric.1) • e'₁ - Real.sinh (tCoord p.ofWithMetric.1) • e'₂ := by
  dsimp only [hypPhiBasis]; rw [toHyp_ofHyp]

theorem hypPhiBasis_e2_toHyp {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q)
    (e'₁ e'₂ : TangentSpace J p.ofWithMetric.2)
    (hPe₁ : Q.P p.ofWithMetric.2 e'₁ = e'₂) (hPe₂ : Q.P p.ofWithMetric.2 e'₂ = e'₁)
    (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
    (he₁₂ : inner ℝ e'₁ e'₂ = 0) :
    (toHyp ((hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂).e 2)).2 =
      -Real.sinh (tCoord p.ofWithMetric.1) • e'₁ + Real.cosh (tCoord p.ofWithMetric.1) • e'₂ := by
  dsimp only [hypPhiBasis]; rw [toHyp_ofHyp]

@[simp] theorem hypPhiBasis_e1_eq {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q)
    (e'₁ e'₂ : TangentSpace J p.ofWithMetric.2)
    (hPe₁ : Q.P p.ofWithMetric.2 e'₁ = e'₂) (hPe₂ : Q.P p.ofWithMetric.2 e'₂ = e'₁)
    (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
    (he₁₂ : inner ℝ e'₁ e'₂ = 0) :
    (hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂).e 1 =
      ofHyp p (0, Real.cosh (tCoord p.ofWithMetric.1) • e'₁ -
        Real.sinh (tCoord p.ofWithMetric.1) • e'₂) := rfl

@[simp] theorem hypPhiBasis_e2_eq {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q)
    (e'₁ e'₂ : TangentSpace J p.ofWithMetric.2)
    (hPe₁ : Q.P p.ofWithMetric.2 e'₁ = e'₂) (hPe₂ : Q.P p.ofWithMetric.2 e'₂ = e'₁)
    (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
    (he₁₂ : inner ℝ e'₁ e'₂ = 0) :
    (hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂).e 2 =
      ofHyp p (0, -Real.sinh (tCoord p.ofWithMetric.1) • e'₁ +
        Real.cosh (tCoord p.ofWithMetric.1) • e'₂) := rfl

/-- Formula `\eqref{S-hijgij}`: `h(e₁, e₁) = h(e₂, e₂) = cosh(2t)` and
`h(e₁, e₂) = h(e₂, e₁) = -sinh(2t)` for the base metric `h` evaluated on `hypPhiBasis`. -/
theorem hypPhiBasis_h_components {Q : AlmostParacomplexMetricStructure J N} (p : HypManifold Q)
    (e'₁ e'₂ : TangentSpace J p.ofWithMetric.2)
    (hPe₁ : Q.P p.ofWithMetric.2 e'₁ = e'₂) (hPe₂ : Q.P p.ofWithMetric.2 e'₂ = e'₁)
    (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
    (he₁₂ : inner ℝ e'₁ e'₂ = 0) :
    let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    inner ℝ (toHyp (B.e 1)).2 (toHyp (B.e 1)).2 = Real.cosh (2 * tCoord p.ofWithMetric.1) ∧
    inner ℝ (toHyp (B.e 2)).2 (toHyp (B.e 2)).2 = Real.cosh (2 * tCoord p.ofWithMetric.1) ∧
    inner ℝ (toHyp (B.e 1)).2 (toHyp (B.e 2)).2 = -Real.sinh (2 * tCoord p.ofWithMetric.1) := by
  dsimp only [hypPhiBasis]
  have he₂₁ : inner ℝ e'₂ e'₁ = 0 := by rw [real_inner_comm]; exact he₁₂
  have hch : Real.cosh (2 * tCoord p.ofWithMetric.1) =
      Real.cosh (tCoord p.ofWithMetric.1) ^ 2 + Real.sinh (tCoord p.ofWithMetric.1) ^ 2 :=
    Real.cosh_two_mul _
  have hsh : Real.sinh (2 * tCoord p.ofWithMetric.1) =
      2 * Real.sinh (tCoord p.ofWithMetric.1) * Real.cosh (tCoord p.ofWithMetric.1) :=
    Real.sinh_two_mul _
  simp only [toHyp_ofHyp, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, he₁₁, he₂₂, he₁₂, he₂₁, hch, hsh]
  refine ⟨by ring, by ring, by ring⟩

/-- Formula `\eqref{S-Fijk}` (tensor evaluation): horizontal and vertical evaluations of the
fundamental tensor `F` on `𝒮(𝒩)`. -/
theorem hyp_tensorF_components (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)]
    {X' Y' : Π y : N, TangentSpace J y}
    (hX' : ContMDiff J J.tangent ∞ (T% X')) (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : HypManifold Q) (z' : TangentSpace J p.ofWithMetric.2) :
    let M3 := hypApapR Q
    tensorF M3 (hypHorLift X') (hypHorLift Y') p (ofHyp p (0, z')) =
      (1 / 2) *
        (inner ℝ (hypHorLift X' p) (hypHorLift Y' p) * Q.leeFormTheta p.ofWithMetric.2 z' +
          inner ℝ (hypHorLift X' p) (ofHyp p (0, z')) *
            Q.leeFormTheta p.ofWithMetric.2 (Y' p.ofWithMetric.2) -
          inner ℝ (hypHorLift X' p) (hypHorLift (fun z ↦ Q.P z (Y' z)) p) *
            Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 z') -
          inner ℝ (hypHorLift X' p) (ofHyp p (0, Q.P p.ofWithMetric.2 z')) *
            Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2))) ∧
    tensorF M3 (hypHorLift X') (hypHorLift Y') p (hypXi p) =
      -inner ℝ (hypHorLift X' p) (hypHorLift Y' p) ∧
    tensorF M3 (hypHorLift X') (hypXi (Q := Q)) p (ofHyp p (0, z')) =
      -inner ℝ (hypHorLift X' p) (ofHyp p (0, z')) ∧
    tensorF M3 (hypXi (Q := Q)) (hypHorLift Y') p (ofHyp p (0, z')) = 0 ∧
    tensorF M3 (hypXi (Q := Q)) (hypXi (Q := Q)) p (ofHyp p (0, z')) = 0 ∧
    tensorF M3 (hypHorLift X') (hypXi (Q := Q)) p (hypXi p) = 0 ∧
    tensorF M3 (hypXi (Q := Q)) (hypHorLift Y') p (hypXi p) = 0 ∧
    tensorF M3 (hypXi (Q := Q)) (hypXi (Q := Q)) p (hypXi p) = 0 := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  dsimp only
  have hPY' : ContMDiff J J.tangent ∞ (T% (fun y : N ↦ Q.P y (Y' y))) :=
    Q.contMDiff_P_apply hY'
  have hφY : (fun q : HypManifold Q ↦ (hypApapR Q).φ q (hypHorLift Y' q)) =
      hypHorLift (fun y : N ↦ Q.P y (Y' y)) := by
    funext q; rw [hypApapR_φ]; apply hyp_ext_tan <;> simp
  have hφXi : (fun q : HypManifold Q ↦ (hypApapR Q).φ q (hypXi q)) = 0 := by
    funext q; rw [hypApapR_φ]; apply hyp_ext_tan <;> simp
  have hcov_hor_hor :
      (hypApapR Q).covDerivPhi (hypHorLift X') (hypHorLift Y') p =
        hypHorLift (fun y ↦ Q.covDerivPOp y (X' y) (Y' y)) p +
          ((1 / 2) * Real.sinh (2 * tCoord p.ofWithMetric.1)) •
            hypHorLift (fun y ↦
              inner ℝ (hypHorLift X' p) (hypHorLift (fun z ↦ Q.P z (Y' z)) p) • leeSharp Q y -
                inner ℝ (hypHorLift X' p) (hypHorLift Y' p) • Q.P y (leeSharp Q y) -
                (inner ℝ (hypHorLift X' p) (hypHorLift Y' p) • Q.P y (leeSharp Q y) -
                  inner ℝ (hypHorLift X' p) (hypHorLift (fun z ↦ Q.P z (Y' z)) p) •
                    leeSharp Q y)) p -
          inner ℝ (hypHorLift X' p) (hypHorLift Y' p) • hypXi p := by
    rw [TauCeti.Manifold.AlmostParacontactMetricStructure.covDerivPhi_def, hφY,
      hyp_leviCivita_hor_hor Q hX' hPY', hyp_leviCivita_hor_hor Q hX' hY',
      map_sub, map_add, map_smul, map_smul]
    have hφξ : (hypApapR Q).φ p (hypXi p) = 0 := by
      rw [← hypApapR_ξ]; exact (hypApapR Q).φ_ξ p
    rw [hφξ, smul_zero, sub_zero]
    have hφ_lift : ∀ W : Π y : N, TangentSpace J y,
        (hypApapR Q).φ p (hypHorLift W p) = hypHorLift (fun y ↦ Q.P y (W y)) p := by
      intro W; rw [hypApapR_φ]; apply hyp_ext_tan <;> simp
    rw [hφ_lift, hφ_lift]
    have hPP : (fun z ↦ Q.P z (Q.P z (Y' z))) = Y' := funext fun z ↦ Q.P_apply_P z (Y' z)
    rw [hPP]
    apply hyp_ext_tan
    · simp
    · simp only [toHyp_sub, toHyp_add, toHyp_smul, toHyp_hypHorLift, toHyp_hypXi, Prod.snd_sub,
        Prod.snd_add, Prod.smul_snd, smul_zero, sub_zero, map_sub, map_smul, Q.P_apply_P,
        Q.covDerivPOp_eq_covDerivP X' hY', AlmostParacomplexMetricStructure.covDerivP_def]
      module
  have hcov_hor_xi :
      (hypApapR Q).covDerivPhi (hypHorLift X') (hypXi (Q := Q)) p =
        -hypHorLift X' p := by
    rw [TauCeti.Manifold.AlmostParacontactMetricStructure.covDerivPhi_def, hφXi,
      (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).isCovariantDerivativeOnUniv.zero,
      hyp_leviCivita_hor_xi hX', hypApapR_φ]
    apply hyp_ext_tan <;> simp [Q.P_apply_P]
  have hcov_xi_hor :
      (hypApapR Q).covDerivPhi (hypXi (Q := Q)) (hypHorLift Y') p = 0 := by
    rw [TauCeti.Manifold.AlmostParacontactMetricStructure.covDerivPhi_def, hφY,
      hyp_leviCivita_xi_hor hPY', hyp_leviCivita_xi_hor hY', hypApapR_φ]
    apply hyp_ext_tan <;> simp
  have hcov_xi_xi :
      (hypApapR Q).covDerivPhi (hypXi (Q := Q)) (hypXi (Q := Q)) p = 0 := by
    rw [TauCeti.Manifold.AlmostParacontactMetricStructure.covDerivPhi_def, hφXi,
      (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).isCovariantDerivativeOnUniv.zero,
      hyp_leviCivita_xi_xi, map_zero]
    change (0 : TangentSpace (𝓘(ℝ).prod J) p) - 0 = 0
    exact sub_self 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tensorF_def, hcov_hor_hor]
    have hW1 := Q.tensorF_eq_W1_of_dim_two hdim2 p.ofWithMetric.2
    have hF_eval : inner ℝ
          (Q.covDerivPOp p.ofWithMetric.2 (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2)) z' =
        (1 / 2) * (inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) *
            Q.leeFormTheta p.ofWithMetric.2 z' +
          inner ℝ (X' p.ofWithMetric.2) z' *
            Q.leeFormTheta p.ofWithMetric.2 (Y' p.ofWithMetric.2) -
          inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) *
            Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 z') -
          inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 z') *
            Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2))) := by
      rw [← Q.tensorF_def, hW1,
        Q.leeFormThetaStar_eq_neg_leeFormTheta_P, Q.leeFormThetaStar_eq_neg_leeFormTheta_P]
      ring
    have hF_evalP : inner ℝ
          (Q.covDerivPOp p.ofWithMetric.2 (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2))
          (Q.P p.ofWithMetric.2 z') =
        (1 / 2) * (inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) *
            Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 z') +
          inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 z') *
            Q.leeFormTheta p.ofWithMetric.2 (Y' p.ofWithMetric.2) -
          inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) *
            Q.leeFormTheta p.ofWithMetric.2 z' -
          inner ℝ (X' p.ofWithMetric.2) z' *
            Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2))) := by
      rw [← Q.tensorF_def, hW1,
        Q.leeFormThetaStar_eq_neg_leeFormTheta_P, Q.leeFormThetaStar_eq_neg_leeFormTheta_P,
        Q.P_apply_P]
      ring
    have hcs : Real.cosh (2 * tCoord p.ofWithMetric.1) ^ 2 -
        Real.sinh (2 * tCoord p.ofWithMetric.1) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (2 * tCoord p.ofWithMetric.1)
    simp only [inner_sub_left, inner_add_left, inner_smul_left, hypManifold_inner,
      toHyp_hypHorLift, toHyp_ofHyp, toHyp_hypXi, mul_zero, zero_add,
      inner_zero_left, sub_zero, starRingEnd_apply, star_trivial,
      inner_leeSharp, Q.inner_P_left, Q.P_apply_P, hF_eval, hF_evalP]
    linear_combination
      Real.sinh (2 * tCoord p.ofWithMetric.1) *
        (inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) *
            Q.leeFormTheta p.ofWithMetric.2 z' -
          inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) *
            Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 z')) * hcs
  · rw [tensorF_def, hcov_hor_hor]
    simp only [inner_sub_left, inner_add_left, inner_smul_left, hypManifold_inner,
      toHyp_hypHorLift, toHyp_hypXi, zero_mul, one_mul, mul_zero,
      map_zero, inner_zero_right, add_zero, starRingEnd_apply, star_trivial]
    ring
  · rw [tensorF_def, hcov_hor_xi, inner_neg_left]
  · rw [tensorF_def, hcov_xi_hor, inner_zero_left]
  · rw [tensorF_def, hcov_xi_xi, inner_zero_left]
  · rw [tensorF_def, hcov_hor_xi, inner_neg_left]
    simp [hypManifold_inner]
  · rw [tensorF_def, hcov_xi_hor, inner_zero_left]
  · rw [tensorF_def, hcov_xi_xi, inner_zero_left]

/-- Formula `\eqref{S-Fijk}` and `\eqref{ta-14}`: in any adapted `φ`-basis `{e₀, e₁, e₂}` on
`𝒮(𝒩)`, the non-zero components of `F` are `F_{111} = -F_{122} = θ'(e₁)`,
`F_{222} = -F_{211} = θ'(e₂)`, `F_{101} = F_{110} = F_{202} = F_{220} = -1`, and the non-zero
components of the Lee forms are `θ₀ = -2`, `θ₁ = -θ^*_2 = θ'(e₁)`, `θ₂ = -θ^*_1 = θ'(e₂)`. -/
theorem hyp_fComp_and_leeForms (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : HypManifold Q) (B : PhiBasis3 (hypApapR Q) p) :
    (∀ i j k : Fin 3,
      fComp (hypApapR Q) B i j k =
        (if (i, j, k) = (1, 1, 1) then Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2
        else if (i, j, k) = (1, 2, 2) then -Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2
        else if (i, j, k) = (2, 2, 2) then Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2
        else if (i, j, k) = (2, 1, 1) then -Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2
        else if (i, j, k) = (1, 0, 1) ∨ (i, j, k) = (1, 1, 0) ∨
            (i, j, k) = (2, 0, 2) ∨ (i, j, k) = (2, 2, 0) then -1
        else 0)) ∧
    leeFormTheta3 (hypApapR Q) p (B.e 0) = -2 ∧
    leeFormTheta3 (hypApapR Q) p (B.e 1) = Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2 ∧
    leeFormTheta3 (hypApapR Q) p (B.e 2) = Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2 ∧
    leeFormThetaStar3 (hypApapR Q) p (B.e 0) = 0 ∧
    leeFormThetaStar3 (hypApapR Q) p (B.e 1) = -Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2 ∧
    leeFormThetaStar3 (hypApapR Q) p (B.e 2) = -Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2 ∧
    leeFormOmega (hypApapR Q) p (B.e 0) = 0 ∧
    leeFormOmega (hypApapR Q) p (B.e 1) = 0 ∧
    leeFormOmega (hypApapR Q) p (B.e 2) = 0 := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  have hdim3 : Module.finrank ℝ (ℝ × F) = 3 := by simp [Module.finrank_prod, hdim2]
  have hf : ∀ i j k : Fin 3,
      fComp (hypApapR Q) B i j k =
        (if (i, j, k) = (1, 1, 1) then Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2
        else if (i, j, k) = (1, 2, 2) then -Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2
        else if (i, j, k) = (2, 2, 2) then Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2
        else if (i, j, k) = (2, 1, 1) then -Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2
        else if (i, j, k) = (1, 0, 1) ∨ (i, j, k) = (1, 1, 0) ∨
            (i, j, k) = (2, 0, 2) ∨ (i, j, k) = (2, 2, 0) then -1
        else 0) := by
    intro i j k
    rw [fComp_def]
    let u₁ : TangentSpace J p.ofWithMetric.2 := (toHyp (B.e 1)).2
    let u₂ : TangentSpace J p.ofWithMetric.2 := (toHyp (B.e 2)).2
    have hBe0 : B.e 0 = hypXi p := B.e0_eq_ξ.trans (hypApapR_ξ Q p)
    have hη1 : (toHyp (B.e 1)).1 = 0 := by have h := B.η_e1; rwa [hypApapR_η] at h
    have hη2 : (toHyp (B.e 2)).1 = 0 := by have h := B.η_e2; rwa [hypApapR_η] at h
    have hBe1 : B.e 1 = ofHyp p (0, u₁) :=
      hyp_ext_tan (hη1.trans (congrArg Prod.fst (toHyp_ofHyp p (0, u₁))).symm)
        (congrArg Prod.snd (toHyp_ofHyp p (0, u₁))).symm
    have hBe2 : B.e 2 = ofHyp p (0, u₂) :=
      hyp_ext_tan (hη2.trans (congrArg Prod.fst (toHyp_ofHyp p (0, u₂))).symm)
        (congrArg Prod.snd (toHyp_ofHyp p (0, u₂))).symm
    have hPu₁ : Q.P p.ofWithMetric.2 u₁ = u₂ := by
      have h1 := congrArg (fun v ↦ (toHyp v).2) B.φ_e1
      rw [hypApapR_φ] at h1; simpa [u₁, u₂] using h1
    have hPu₂ : Q.P p.ofWithMetric.2 u₂ = u₁ := by
      have h2 := congrArg (fun v ↦ (toHyp v).2) B.φ_e2
      rw [hypApapR_φ] at h2; simpa [u₁, u₂] using h2
    obtain ⟨X₁, hX₁, hX₁p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u₁
    obtain ⟨X₂, hX₂, hX₂p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u₂
    have hLift1 : hypHorLift X₁ p = B.e 1 := by
      rw [hBe1]; apply hyp_ext_tan <;> simp [hX₁p]
    have hLift2 : hypHorLift X₂ p = B.e 2 := by
      rw [hBe2]; apply hyp_ext_tan <;> simp [hX₂p]
    have hLiftP1 : hypHorLift (fun z ↦ Q.P z (X₁ z)) p = B.e 2 := by
      rw [hBe2]; apply hyp_ext_tan <;> simp [hX₁p, hPu₁]
    have hLiftP2 : hypHorLift (fun z ↦ Q.P z (X₂ z)) p = B.e 1 := by
      rw [hBe1]; apply hyp_ext_tan <;> simp [hX₂p, hPu₂]
    have c11 := hyp_tensorF_components Q hX₁ hX₁ p
    have c12 := hyp_tensorF_components Q hX₁ hX₂ p
    have c21 := hyp_tensorF_components Q hX₂ hX₁ p
    have c22 := hyp_tensorF_components Q hX₂ hX₂ p
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals
      simp only [Prod.mk.injEq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        zero_ne_one, one_ne_zero, Fin.reduceEq, and_false, or_self, ↓reduceIte,
        and_true, true_or, or_true]
      conv_lhs =>
        try rw [hBe0]
        try rw [← hLift1]
        try rw [← hLift2]
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypXi (Q := Q)) p]
      exact (c11 0).2.2.2.2.2.2.2
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypXi (Q := Q)) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      exact (c11 u₁).2.2.2.2.1
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypXi (Q := Q)) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      exact (c11 u₂).2.2.2.2.1
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₁) p]
      exact (c11 0).2.2.2.2.2.2.1
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₁) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      exact (c11 u₁).2.2.2.1
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₁) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      exact (c11 u₂).2.2.2.1
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₂) p]
      exact (c22 0).2.2.2.2.2.2.1
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₂) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      exact (c22 u₁).2.2.2.1
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₂) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      exact (c22 u₂).2.2.2.1
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypXi (Q := Q)) p]
      exact (c11 0).2.2.2.2.2.1
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypXi (Q := Q)) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      rw [(c11 u₁).2.2.1, hLift1, ← hBe1, B.inner_self 1]
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypXi (Q := Q)) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      rw [(c11 u₂).2.2.1, hLift1, ← hBe2, B.inner_ne (by decide : (1 : Fin 3) ≠ 2), neg_zero]
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₁) p,
        (c11 0).2.1, hLift1, B.inner_self 1]
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₁) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      rw [(c11 u₁).1, hLift1, hLiftP1, hX₁p, hPu₁, ← hBe1, ← hBe2, B.inner_self 1,
        B.inner_ne (by decide : (1 : Fin 3) ≠ 2)]
      dsimp only [u₁]; ring
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₁) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      rw [(c11 u₂).1, hLift1, hLiftP1, hX₁p, hPu₁, hPu₂, ← hBe1, ← hBe2, B.inner_self 1,
        B.inner_ne (by decide : (1 : Fin 3) ≠ 2)]
      ring
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₂) p,
        (c12 0).2.1, hLift1, hLift2, B.inner_ne (by decide : (1 : Fin 3) ≠ 2), neg_zero]
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₂) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      rw [(c12 u₁).1, hLift1, hLift2, hLiftP2, hX₂p, hPu₁, hPu₂, ← hBe1, ← hBe2, B.inner_self 1,
        B.inner_ne (by decide : (1 : Fin 3) ≠ 2)]
      ring
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₂) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      rw [(c12 u₂).1, hLift1, hLift2, hLiftP2, hX₂p, hPu₂, ← hBe1, ← hBe2, B.inner_self 1,
        B.inner_ne (by decide : (1 : Fin 3) ≠ 2)]
      dsimp only [u₁]; ring
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypXi (Q := Q)) p]
      exact (c22 0).2.2.2.2.2.1
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypXi (Q := Q)) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      rw [(c22 u₁).2.2.1, hLift2, ← hBe1, B.inner_ne (by decide : (2 : Fin 3) ≠ 1), neg_zero]
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypXi (Q := Q)) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      rw [(c22 u₂).2.2.1, hLift2, ← hBe2, B.inner_self 2]
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₁) p,
        (c21 0).2.1, hLift2, hLift1, B.inner_ne (by decide : (2 : Fin 3) ≠ 1), neg_zero]
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₁) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      rw [(c21 u₁).1, hLift2, hLift1, hLiftP1, hX₁p, hPu₁, ← hBe1, ← hBe2, B.inner_self 2,
        B.inner_ne (by decide : (2 : Fin 3) ≠ 1)]
      dsimp only [u₂]; ring
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₁) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      rw [(c21 u₂).1, hLift2, hLift1, hLiftP1, hX₁p, hPu₁, hPu₂, ← hBe1, ← hBe2, B.inner_self 2,
        B.inner_ne (by decide : (2 : Fin 3) ≠ 1)]
      ring
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₂) p,
        (c22 0).2.1, hLift2, B.inner_self 2]
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₂) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      rw [(c22 u₁).1, hLift2, hLiftP2, hX₂p, hPu₁, hPu₂, ← hBe1, ← hBe2, B.inner_self 2,
        B.inner_ne (by decide : (2 : Fin 3) ≠ 1)]
      ring
    · rw [tensorFPt_eq_tensorF (hypApapR Q) _ (contMDiff_hypHorLift hX₂) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      rw [(c22 u₂).1, hLift2, hLiftP2, hX₂p, hPu₂, ← hBe1, ← hBe2, B.inner_self 2,
        B.inner_ne (by decide : (2 : Fin 3) ≠ 1)]
      dsimp only [u₂]; ring
  have hl := leeForms_phiBasis3 (hypApapR Q) hdim3 B
  refine ⟨hf, ?_, ?_, ?_, ?_, ?_, ?_, hl.2.2.2.2.2.2.1, ?_, ?_⟩
  · rw [hl.1]; simp [hf]; norm_num
  · rw [hl.2.1]; simp [hf]
  · rw [hl.2.2.1]; simp [hf]
  · rw [hl.2.2.2.1]; simp [hf]
  · rw [hl.2.2.2.2.1, hl.2.2.1]; simp [hf]
  · rw [hl.2.2.2.2.2.1, hl.2.1]; simp [hf]
  · rw [hl.2.2.2.2.2.2.2.1]; simp [hf]
  · rw [hl.2.2.2.2.2.2.2.2]; simp [hf]

/-- Continuous linear map packaging the Lee 1-form `θ` on `(𝒮(𝒩), φ, ξ, η, g)`. -/
@[expose] def leeFormTheta3CLM (Q : AlmostParacomplexMetricStructure J N) (p : HypManifold Q) :
    TangentSpace (𝓘(ℝ).prod J) p →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := leeFormTheta3 (hypApapR Q) p
      map_add' := fun u v ↦ by
        simp only [leeFormTheta3_def, tensorFPt_eq_inner_hom, inner_add_right,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun c u ↦ by
        simp only [leeFormTheta3_def, tensorFPt_eq_inner_hom, real_inner_smul_right,
          ← Finset.mul_sum, RingHom.id_apply]
        ring }

/-- The metric dual Lee vector `θ♯` of `θ` with respect to `g` on `𝒮(𝒩)` (`\eqref{ta-ta'}`). -/
@[expose] def leeSharp3 (Q : AlmostParacomplexMetricStructure J N) (p : HypManifold Q) :
    TangentSpace (𝓘(ℝ).prod J) p :=
  (InnerProductSpace.toDual ℝ (TangentSpace (𝓘(ℝ).prod J) p)).symm (leeFormTheta3CLM Q p)

@[simp] theorem inner_leeSharp3 (Q : AlmostParacomplexMetricStructure J N) (p : HypManifold Q)
    (w : TangentSpace (𝓘(ℝ).prod J) p) :
    inner ℝ (leeSharp3 Q p) w = leeFormTheta3 (hypApapR Q) p w :=
  InnerProductSpace.toDual_symm_apply

/-- Formula `\eqref{ta-ta'}` (Lee 1-form on horizontal vectors): `θ(z') = θ'(z')`. -/
theorem hyp_leeFormTheta3_hor (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : HypManifold Q) (z' : TangentSpace J p.ofWithMetric.2) :
    leeFormTheta3 (hypApapR Q) p (ofHyp p (0, z')) = Q.leeFormTheta p.ofWithMetric.2 z' := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  have hdim3 : Module.finrank ℝ (ℝ × F) = 3 := by simp [Module.finrank_prod, hdim2]
  obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
    Q.exists_orthonormalPBasis_of_dim_two hdim2 p.ofWithMetric.2
  let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  let ob := B.toOrthonormalBasis hdim3
  let v := ofHyp p (0, z')
  have hv0 : inner ℝ (B.e 0) v = 0 := by
    have h0 : B.e 0 = hypXi p := B.e0_eq_ξ.trans (hypApapR_ξ Q p)
    rw [h0, hypManifold_inner]; simp [v]
  have hv_decomp : v = inner ℝ (B.e 1) v • B.e 1 + inner ℝ (B.e 2) v • B.e 2 := by
    have h := (ob.sum_repr' v).symm
    rw [Fin.sum_univ_three] at h
    simpa [ob, hv0] using h
  have hz'_decomp : z' =
      inner ℝ (B.e 1) v • (toHyp (B.e 1)).2 + inner ℝ (B.e 2) v • (toHyp (B.e 2)).2 := by
    have h := congrArg (fun u ↦ (toHyp u).2) hv_decomp
    simpa [v] using h
  have hl := hyp_fComp_and_leeForms Q p B
  change leeFormTheta3CLM Q p v = Q.leeFormTheta p.ofWithMetric.2 z'
  rw [hv_decomp, map_add, map_smul, map_smul]
  conv_rhs => rw [hz'_decomp]
  rw [Q.leeFormTheta_add, Q.leeFormTheta_smul, Q.leeFormTheta_smul]
  simp only [leeFormTheta3CLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, smul_eq_mul, hl.2.2.1, hl.2.2.2.1]

/-- Formula `\eqref{ta-ta'}` (horizontal projection of the Lee vector):
`θ♯|_ℋ = cosh(2t) θ'♯ - sinh(2t) P θ'♯`. -/
theorem hyp_leeSharp3_hor_eq (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : HypManifold Q) :
    (toHyp (leeSharp3 Q p)).2 =
      Real.cosh (2 * tCoord p.ofWithMetric.1) • leeSharp Q p.ofWithMetric.2 -
        Real.sinh (2 * tCoord p.ofWithMetric.1) •
          Q.P p.ofWithMetric.2 (leeSharp Q p.ofWithMetric.2) := by
  let wHor : TangentSpace J p.ofWithMetric.2 :=
    Real.cosh (2 * tCoord p.ofWithMetric.1) • leeSharp Q p.ofWithMetric.2 -
      Real.sinh (2 * tCoord p.ofWithMetric.1) •
        Q.P p.ofWithMetric.2 (leeSharp Q p.ofWithMetric.2)
  have heq : leeSharp3 Q p = (toHyp (leeSharp3 Q p)).1 • hypXi p + ofHyp p (0, wHor) := by
    apply hyp_ext_tan_inner
    · simp [hypManifold_inner]
    · intro Z' _
      have hl := hyp_leeFormTheta3_hor Q p (Z' p.ofWithMetric.2)
      have hh := hyp_leeSharp_hor_inner Q p (Z' p.ofWithMetric.2)
      have hZ : hypHorLift Z' p = ofHyp p (0, Z' p.ofWithMetric.2) := rfl
      rw [inner_leeSharp3, hZ, hl, inner_add_left, inner_smul_left, hh]
      simp [hypManifold_inner]
  have h2 := congrArg (fun u ↦ (toHyp u).2) heq
  simpa [wHor] using h2

/-- **Theorem 3.2** (``): For the hyperbolic extension `𝒮(𝒩)` over a 2-dimensional
almost paracomplex Riemannian manifold `(𝒩, P, h)`:
1. `(𝒮(𝒩), φ, ξ, η, g)` belongs to the class `ℱ₁ ⊕ ℱ₄` (`IsInClassSet ... {0, 3}`);
2. `(𝒮(𝒩), φ, ξ, η, g)` belongs to `ℱ₄` (`IsInClassSet ... {3}`) if and only if `(𝒩, P, h)` is a
   `𝒲₀`-manifold (`Q.IsW0`);
3. `(𝒮(𝒩), φ, ξ, η, g)` cannot belong to `ℱ₁` (`¬ IsInClassSet ... {0}`). -/
theorem hyp_classification_F1_F4 (Q : AlmostParacomplexMetricStructure J N)
    [Nonempty N] [Fact (Module.finrank ℝ F = 2)] :
    IsInClassSet (hypApapR Q) {0, 3} ∧
      (IsInClassSet (hypApapR Q) {3} ↔ Q.IsW0) ∧
      ¬ IsInClassSet (hypApapR Q) {0} := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  have hdim3 : Module.finrank ℝ (ℝ × F) = 3 := by simp [Module.finrank_prod, hdim2]
  have huniv11 : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by
    decide
  have hF14 : IsInClassSet (hypApapR Q) {0, 3} := by
    intro p B u v w
    rw [← sum_gmgComponent3D_eq_tensorF (hypApapR Q) hdim3 B u v w, huniv11]
    simp [gmgComponent3D_def, (hyp_fComp_and_leeForms Q p B).1]
  have hF4_iff : IsInClassSet (hypApapR Q) {3} ↔ Q.IsW0 := by
    constructor
    · intro hF4
      rw [Q.isW0_iff_tensorF_eq_zero]
      intro y u v w
      let t₀ : RPos := ⟨1, zero_lt_one⟩
      let p : HypManifold Q := TauCeti.WithMetric.toWithMetric (HypMetric Q) (t₀, y)
      obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
        Q.exists_orthonormalPBasis_of_dim_two hdim2 y
      let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
      have hc1 := hF4 p B (B.e 1) (B.e 1) (B.e 1)
      have hc2 := hF4 p B (B.e 2) (B.e 2) (B.e 2)
      have h111 : tensorFPt (hypApapR Q) p (B.e 1) (B.e 1) (B.e 1) =
          Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2 := by
        simpa [fComp_def] using (hyp_fComp_and_leeForms Q p B).1 1 1 1
      have h222 : tensorFPt (hypApapR Q) p (B.e 2) (B.e 2) (B.e 2) =
          Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2 := by
        simpa [fComp_def] using (hyp_fComp_and_leeForms Q p B).1 2 2 2
      simp only [Finset.sum_singleton, gmgComponent3D_def, PhiBasis3.coord_def, B.inner_self,
        B.inner_ne (by decide : (1 : Fin 3) ≠ 0), B.inner_ne (by decide : (1 : Fin 3) ≠ 2),
        B.inner_ne (by decide : (2 : Fin 3) ≠ 0), B.inner_ne (by decide : (2 : Fin 3) ≠ 1),
        zero_mul, mul_zero, add_zero] at hc1 hc2
      rw [h111] at hc1; rw [h222] at hc2
      have hth_e1 : Q.leeFormTheta y (toHyp (B.e 1)).2 = 0 := hc1
      have hth_e2 : Q.leeFormTheta y (toHyp (B.e 2)).2 = 0 := hc2
      have hθ_zero : ∀ z : TangentSpace J y, Q.leeFormTheta y z = 0 := by
        intro z
        let f₁ : TangentSpace J y := (toHyp (B.e 1)).2
        let f₂ : TangentSpace J y := (toHyp (B.e 2)).2
        let bVec : Fin 2 → TangentSpace J y := ![f₁, f₂]
        have hf1_eq : f₁ = Real.cosh (tCoord t₀) • e'₁ - Real.sinh (tCoord t₀) • e'₂ := by
          dsimp only [f₁, B, hypPhiBasis]; rw [toHyp_ofHyp]
        have hf2_eq : f₂ = -Real.sinh (tCoord t₀) • e'₁ + Real.cosh (tCoord t₀) • e'₂ := by
          dsimp only [f₂, B, hypPhiBasis]; rw [toHyp_ofHyp]
        have hcs : Real.cosh (tCoord t₀) ^ 2 - Real.sinh (tCoord t₀) ^ 2 = 1 :=
          Real.cosh_sq_sub_sinh_sq _
        have he₂₁ : inner ℝ e'₂ e'₁ = 0 := by rw [real_inner_comm]; exact he₁₂
        have hli : LinearIndependent ℝ bVec := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [Fin.sum_univ_two] at hc
          simp only [bVec, Matrix.cons_val_zero, Matrix.cons_val_one, hf1_eq, hf2_eq] at hc
          have h1 := congrArg (fun v ↦ inner ℝ e'₁ v) hc
          have h2 := congrArg (fun v ↦ inner ℝ e'₂ v) hc
          simp only [inner_add_right, inner_sub_right, inner_smul_right,
            he₁₁, he₂₂, he₁₂, he₂₁, mul_one, mul_zero, add_zero, zero_add,
            sub_zero, zero_sub, inner_zero_right] at h1 h2
          intro i
          fin_cases i
          · change c 0 = 0
            linear_combination -c 0 * hcs + Real.cosh (tCoord t₀) * h1 +
              Real.sinh (tCoord t₀) * h2
          · change c 1 = 0
            linear_combination -c 1 * hcs + Real.sinh (tCoord t₀) * h1 +
              Real.cosh (tCoord t₀) * h2
        have htop : ⊤ ≤ Submodule.span ℝ (Set.range bVec) :=
          le_of_eq (hli.span_eq_top_of_card_eq_finrank (by
            rw [Fintype.card_fin]; exact hdim2.symm)).symm
        let bN := Module.Basis.mk hli htop
        rw [← bN.sum_repr z, Fin.sum_univ_two, Q.leeFormTheta_add, Q.leeFormTheta_smul,
          Q.leeFormTheta_smul]
        simp [bN, bVec, f₁, f₂, hth_e1, hth_e2]
      rw [Q.tensorF_eq_W1_of_dim_two hdim2 y, hθ_zero, hθ_zero,
        Q.leeFormThetaStar_eq_neg_leeFormTheta_P, Q.leeFormThetaStar_eq_neg_leeFormTheta_P,
        hθ_zero, hθ_zero]
      ring
    · intro hW0 p B u v w
      have hth_zero : ∀ z : TangentSpace J p.ofWithMetric.2,
          Q.leeFormTheta p.ofWithMetric.2 z = 0 := by
        intro z
        let b₀ := stdOrthonormalBasis ℝ (TangentSpace J p.ofWithMetric.2)
        rw [Q.leeFormTheta_eq_sum_of_orthonormalBasis p.ofWithMetric.2 b₀ z]
        simp [(Q.isW0_iff_tensorF_eq_zero.mp hW0)]
      rw [← sum_gmgComponent3D_eq_tensorF (hypApapR Q) hdim3 B u v w, huniv11]
      simp [gmgComponent3D_def, (hyp_fComp_and_leeForms Q p B).1, hth_zero]
  have hnotF1 : ¬ IsInClassSet (hypApapR Q) {0} := by
    intro hF1
    let y₀ : N := Classical.arbitrary N
    let t₀ : RPos := ⟨1, zero_lt_one⟩
    let p : HypManifold Q := TauCeti.WithMetric.toWithMetric (HypMetric Q) (t₀, y₀)
    obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
      Q.exists_orthonormalPBasis_of_dim_two hdim2 y₀
    let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    have hc := hF1 p B (B.e 1) (B.e 0) (B.e 1)
    have h101 : tensorFPt (hypApapR Q) p (B.e 1) (B.e 0) (B.e 1) = -1 := by
      have h := (hyp_fComp_and_leeForms Q p B).1 1 0 1
      rw [fComp_def] at h
      exact h.trans (by simp)
    simp only [Finset.sum_singleton, h101, gmgComponent3D_def, PhiBasis3.coord_def, B.inner_self,
      B.inner_ne (by decide : (1 : Fin 3) ≠ 0), B.inner_ne (by decide : (1 : Fin 3) ≠ 2),
      B.inner_ne (by decide : (0 : Fin 3) ≠ 1), B.inner_ne (by decide : (0 : Fin 3) ≠ 2),
      zero_mul, mul_zero, add_zero, sub_self] at hc
    norm_num at hc
  exact ⟨hF14, hF4_iff, hnotF1⟩

end Hyperbolic

end Papers.arxiv_2104_11053

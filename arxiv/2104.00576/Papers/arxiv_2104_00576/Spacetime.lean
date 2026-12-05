module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipen Ganguly, Nirabhra Basu, Arindam
   Bhattacharyya, "Characteristics of conformal Ricci soliton on warped product spaces",
   arXiv:2104.00576, https://arxiv.org/abs/2104.00576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_00576.SpacetimeCurvature

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Conformal Ricci Solitons on Generalized Robertson–Walker Spacetimes

This module formalizes Section 5 of Dipen Ganguly, Nirabhra Basu, and Arindam Bhattacharyya,
*Characteristics of conformal Ricci soliton on warped product spaces* (`arXiv:2104.00576v1`),
building on the pseudo-Riemannian soliton foundations and GRW Ricci tensor decomposition in
`Papers.arxiv_2104_00576.SpacetimeCurvature`:

1. The integral potential `φ(t, y) = ∫_{c}^{t} f(z) dz` (`grwPotential`) on a generalized
   Robertson–Walker (GRW) spacetime `(U ×_f F, -dt² ⊕ f² g_F)`, with `C^∞` smoothness,
   Lorentzian gradient `lorentzGrad g φ = -grwCanonicalField U F f`, Hessian `H^φ = -f' g`, and
   metric Lie derivative `𝓛_{grad_g φ} g = -2 f' g`.
2. Repaired conformal gradient Ricci soliton identities on GRW spacetimes, repaired Ricci-flatness
   characterizations, the global fiber-dimension `n ≥ 2` coincidence theorem, the affine-warping
   Einstein theorem, and explicit GRW counterexamples and witnesses.

## Main declarations

- `Papers.arxiv_2104_00576.openRealExtend`,
  `Papers.arxiv_2104_00576.grwPotential`,
  `Papers.arxiv_2104_00576.contMDiff_grwPotential`,
  `Papers.arxiv_2104_00576.mvfderiv_grwPotential`,
  `Papers.arxiv_2104_00576.lorentzGrad_grwPotential`,
  `Papers.arxiv_2104_00576.lorentzHessian_grwPotential`,
  `Papers.arxiv_2104_00576.lieDerivMetric_lorentzGrad_grwPotential`.
- `Papers.arxiv_2104_00576.eq_5_9_repaired_withFactor`,
  `Papers.arxiv_2104_00576.eq_5_9_repaired`,
  `Papers.arxiv_2104_00576.theorem_5_1_part1_withFactor_repaired`,
  `Papers.arxiv_2104_00576.theorem_5_1_part1_repaired`,
  `Papers.arxiv_2104_00576.theorem_5_1_part1_of_two_le_finrank`,
  `Papers.arxiv_2104_00576.theorem_5_1_part2_withFactor`,
  `Papers.arxiv_2104_00576.theorem_5_1_part2`,
  `Papers.arxiv_2104_00576.eq_5_9_counterexample`,
  `Papers.arxiv_2104_00576.theorem_5_1_part1_counterexample`,
  `Papers.arxiv_2104_00576.theorem_5_1_part2_witness`.

## Source correspondence

- Definition 5.1, eq. (5.1): `TauCeti.Manifold.grwWarpedMetric`,
  `TauCeti.Manifold.isLorentzianMetric_grwWarpedMetric`.
- Eq. (5.4)–(5.8) (repaired signs): `grwPotential`, `lorentzGrad_grwPotential`,
  `lorentzHessian_grwPotential`, `lieDerivMetric_lorentzGrad_grwPotential`.
- Eq. (5.9) (repaired): `eq_5_9_repaired_withFactor`, `eq_5_9_repaired`, `eq_5_9_counterexample`.
- Theorem 5.1(1): `theorem_5_1_part1_withFactor_repaired`, `theorem_5_1_part1_repaired`,
  `theorem_5_1_part1_of_two_le_finrank`, `theorem_5_1_part1_counterexample`.
- Theorem 5.1(2): `theorem_5_1_part2_withFactor`, `theorem_5_1_part2`,
  `theorem_5_1_part2_witness`.

## Formalization Notes

- In `arXiv:2104.00576v1`, Section 5, eq. (5.4) states `grad φ = f(t) ∂_t` for
  `φ(t, y) = ∫_{c}^{t} f(z) dz` under `g = -dt² ⊕ f² g_F`, omitting the sign from
  `g(∂_t, ∂_t) = -1`. The Lorentzian gradient is `-f(t) ∂_t`, so `H^φ = -f' g` and
  `𝓛_{grad φ} g = -2 f' g`, reversing `∓f'` to `±f'` in eq. (5.9) and Theorem 5.1(1).
- In eq. (5.2), (5.9), and Theorem 5.1(1), the conformal soliton factor uses fiber dimension
  `n = dim F` in `1 / n` instead of total spacetime dimension `1 + n = dim M`.
- Consequently, Theorem 5.1(1) fails in fiber dimension `n = 1` (`U = (0, 1)`, `f(t) = (1 - t)⁻¹`,
  `F = ℝ`) under both `1 / n` and `1 / (1 + n)` (`theorem_5_1_part1_counterexample`), while for
  `n ≥ 2` globally the warped Ricci equations force `f' = 0`
  (`theorem_5_1_part1_of_two_le_finrank`). Theorem 5.1(2) holds verbatim (`Ric = 0`, hence
  Einstein, in all dimensions).
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Manifold MeasureTheory Set TauCeti.Manifold
  VectorField
open scoped ContDiff Interval Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_00576

/-! ### 1. Integral Potential `φ(t, y) = ∫_{c}^{t} f(z) dz`, Gradient, and Hessian on GRW -/

section GRWPotential

/-- Zero-extension of a function `f : U → ℝ` on an open subset `U : Opens ℝ` to `ℝ → ℝ`. -/
def openRealExtend (U : TopologicalSpace.Opens ℝ) (f : U → ℝ) : ℝ → ℝ :=
  Subtype.val.extend f 0

/-- On `U`, `openRealExtend U f` evaluates to `f`. -/
@[simp]
lemma openRealExtend_val (U : TopologicalSpace.Opens ℝ) (f : U → ℝ) (t : U) :
    openRealExtend U f t.1 = f t :=
  Subtype.val_injective.extend_apply f 0 t

/-- If `f : U → ℝ` is `C^∞` on `U : Opens ℝ`, then `openRealExtend U f` is `C^∞` at every point
of `U`. -/
theorem contDiffAt_openRealExtend (U : TopologicalSpace.Opens ℝ) {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (t : U) :
    ContDiffAt ℝ ∞ (openRealExtend U f) t.1 :=
  ((hf t).extend_subtypeVal 0).contDiffAt

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]

/-- The integral potential `φ(t, y) = ∫ z in c..t, f(z)` on a GRW spacetime `U × F`. -/
def grwPotential (U : TopologicalSpace.Opens ℝ) (f : U → ℝ) (c : U) : U × F → ℝ :=
  fun p ↦ ∫ z in (c : ℝ)..(p.1 : ℝ), openRealExtend U f z

omit [TopologicalSpace F] in
/-- Propositional unfolding of `grwPotential`. -/
theorem grwPotential_def (U : TopologicalSpace.Opens ℝ) (f : U → ℝ) (c : U) (p : U × F) :
    grwPotential (F := F) U f c p = ∫ z in (c : ℝ)..(p.1 : ℝ), openRealExtend U f z := rfl

private theorem hasDerivAt_integral_openRealExtend (U : TopologicalSpace.Opens ℝ)
    (hU : (U : Set ℝ).OrdConnected) {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f)
    (c t : U) :
    HasDerivAt (fun r : ℝ ↦ ∫ z in (c : ℝ)..r, openRealExtend U f z) (f t) t.1 := by
  have hcont_on : ContinuousOn (openRealExtend U f) (U : Set ℝ) := fun z hz ↦
    ((contDiffAt_openRealExtend U hf ⟨z, hz⟩).continuousAt).continuousWithinAt
  have hint : IntervalIntegrable (openRealExtend U f) volume c.1 t.1 :=
    (hcont_on.mono (hU.uIcc_subset c.2 t.2)).intervalIntegrable
  simpa only [openRealExtend_val] using intervalIntegral.integral_hasDerivAt_right hint
    (hcont_on.stronglyMeasurableAtFilter U.isOpen t.1 t.2)
    (contDiffAt_openRealExtend U hf t).continuousAt

private theorem contDiffAt_integral_openRealExtend (U : TopologicalSpace.Opens ℝ)
    (hU : (U : Set ℝ).OrdConnected) {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f)
    (c t : U) :
    ContDiffAt ℝ ∞ (fun r : ℝ ↦ ∫ z in (c : ℝ)..r, openRealExtend U f z) t.1 := by
  rw [contDiffAt_infty]
  intro n
  induction n generalizing t with
  | zero =>
    exact contDiffAt_zero.mpr ⟨(U : Set ℝ), U.isOpen.mem_nhds t.2, fun r hr ↦
      (hasDerivAt_integral_openRealExtend U hU hf c ⟨r, hr⟩).continuousAt.continuousWithinAt⟩
  | succ n _ =>
    rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun r ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (openRealExtend U f r),
      ⟨(U : Set ℝ), U.isOpen.mem_nhds t.2, fun r hr ↦ ?_⟩, ?_⟩
    · have hd := hasDerivAt_integral_openRealExtend U hU hf c ⟨r, hr⟩
      rw [← openRealExtend_val U f ⟨r, hr⟩] at hd; exact hd.hasFDerivAt
    · exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt.comp t.1
        (contDiffAt_openRealExtend U hf t)).of_le (by simp)

omit [IsManifold JF ∞ F] in
/-- Smoothness (`C^∞`) of the integral potential `grwPotential U f c` on an open interval `U`. -/
theorem contMDiff_grwPotential (U : TopologicalSpace.Opens ℝ) (hU : (U : Set ℝ).OrdConnected)
    {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (c : U) :
    ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ (grwPotential (F := F) U f c) := by
  let gR : ℝ → ℝ := fun r ↦ ∫ z in (c : ℝ)..r, openRealExtend U f z
  have hgU : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (gR ∘ Subtype.val : U → ℝ) := fun t ↦
    (contDiffAt_integral_openRealExtend U hU hf c t).contMDiffAt.comp t (contMDiff_subtype_val t)
  exact hgU.comp contMDiff_fst

omit [IsManifold JF ∞ F] in
/-- Differential of `grwPotential U f c` along any tangent vector `v` at `p = (t, y)`:
`dφ_p(v) = f(t) * v₁`. -/
theorem mvfderiv_grwPotential (U : TopologicalSpace.Opens ℝ) (hU : (U : Set ℝ).OrdConnected)
    {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (c : U) (p : U × F)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    mvfderiv (𝓘(ℝ, ℝ).prod JF) (grwPotential (F := F) U f c) p v =
      f p.1 * NormedSpace.fromTangentSpace p.1.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p v).1) := by
  let gR : ℝ → ℝ := fun r ↦ ∫ z in (c : ℝ)..r, openRealExtend U f z
  let gU : U → ℝ := gR ∘ Subtype.val
  have hgR := hasDerivAt_integral_openRealExtend U hU hf c p.1
  have htd : timeDeriv U gU p.1 = f p.1 := by
    rw [timeDeriv_comp_subtypeVal U hgR.differentiableAt, hgR.deriv]
  have hfst : grwPotential (F := F) U f c = gU ∘ Prod.fst := rfl
  rw [hfst, TauCeti.mvfderiv_comp_fst_apply]
  have hv1 : (v.1 : TangentSpace 𝓘(ℝ, ℝ) p.1) = (tangentSpaceProdEquiv p v).1 := by
    rw [tangentSpaceProdEquiv_apply]
  rw [hv1, mvfderiv_openReal_eq_mul_timeDeriv, htd, mul_comm]

variable [FiniteDimensional ℝ EF]

/-- **Corrected gradient formula on GRW spacetimes**: for `φ(t, y) = ∫_{c}^{t} f(z) dz` with
`g = -dt² ⊕ f² g_F`, the Lorentzian gradient is `grad_g φ = -f(t) ∂_t = -grwCanonicalField U F f`
(opposite in sign to `+f(t) ∂_t`). -/
theorem lorentzGrad_grwPotential (U : TopologicalSpace.Opens ℝ) (hU : (U : Set ℝ).OrdConnected)
    {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (c : U) :
    lorentzGrad (grwWarpedMetric U f hf hf_pos gF) (grwPotential (F := F) U f c) =
      -grwCanonicalField (JF := JF) U F f := by
  funext p; symm; rw [eq_lorentzGrad_iff]; intro v
  change grwWarpedMetric U f hf hf_pos gF p (-(grwCanonicalField (JF := JF) U F f p)) v = _
  rw [map_neg, neg_apply, grwWarpedMetric_apply, grwCanonicalField_eq_smul_grwUnitTimeField,
    map_smul, tangentSpaceProdEquiv_grwUnitTimeField]
  simp only [Prod.smul_mk, smul_zero, map_zero, zero_apply, map_smul, smul_eq_mul,
    fromTangentSpace_openRealUnitField, mul_one, mul_zero, add_zero, neg_neg,
    mvfderiv_grwPotential U hU hf c p v]

/-- **Corrected Hessian formula on GRW spacetimes**: for `φ(t, y) = ∫_{c}^{t} f(z) dz`,
`H^φ(u, v) = -f'(t) g(u, v)` everywhere on `U × F`. -/
theorem lorentzHessian_grwPotential (U : TopologicalSpace.Opens ℝ) (hU : (U : Set ℝ).OrdConnected)
    {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (c : U)
    (p : U × F) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    lorentzHessian (grwWarpedMetric U f hf hf_pos gF) (grwPotential (F := F) U f c) p u v =
      -(timeDeriv U f p.1) * grwWarpedMetric U f hf hf_pos gF p u v := by
  set g := grwWarpedMetric U f hf hf_pos gF
  have hcan_d : MDiffAt (T% (grwCanonicalField (JF := JF) U F f)) p :=
    ((contMDiff_grwCanonicalField U hf) p).mdifferentiableAt (by simp)
  have hcov_neg : g.leviCivitaConnection (-grwCanonicalField (JF := JF) U F f) p u =
      -g.leviCivitaConnection (grwCanonicalField (JF := JF) U F f) p u := by
    have h0 : (-grwCanonicalField (JF := JF) U F f) =
        (0 : Π q : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) q) -
          grwCanonicalField (JF := JF) U F f := by ext q; simp
    have h0d : MDiffAt (T% (0 : Π q : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) q)) p :=
      (contMDiff_zeroSection ℝ (TangentSpace (𝓘(ℝ, ℝ).prod JF)) (n := ∞) p).mdifferentiableAt
        (by simp)
    rw [h0, g.leviCivitaConnection.isCovariantDerivativeOnUniv.sub h0d hcan_d,
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.zero trivial]; simp
  rw [lorentzHessian_def, lorentzGrad_grwPotential U hU hf hf_pos gF c, hcov_neg,
    leviCivitaConnection_grwCanonicalField]
  simp only [map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul]; ring

/-- **Corrected Lie-derivative identity on GRW spacetimes**:
`(𝓛_{grad_g φ} g)(u, v) = -2 f'(t) g(u, v)` everywhere on `U × F`. -/
theorem lieDerivMetric_lorentzGrad_grwPotential (U : TopologicalSpace.Opens ℝ)
    (hU : (U : Set ℝ).OrdConnected) {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (c : U)
    (p : U × F) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwWarpedMetric U f hf hf_pos gF).lieDerivMetric
        (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
        (lorentzGrad (grwWarpedMetric U f hf hf_pos gF) (grwPotential (F := F) U f c)) p u v =
      -2 * timeDeriv U f p.1 * grwWarpedMetric U f hf hf_pos gF p u v := by
  rw [lieDerivMetric_lorentzGrad_eq_two_mul_lorentzHessian _
      (contMDiff_grwPotential U hU hf c) p u v,
    lorentzHessian_grwPotential U hU hf hf_pos gF c p u v]
  ring

end GRWPotential

/-! ### 2. Conformal Gradient Ricci Solitons on GRW Spacetimes -/

section GRWSolitons

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F] [T2Space F]

/-- **Repaired Ricci proportionality on GRW conformal gradient Ricci solitons** with arbitrary
factor `μ`: `Ric = (μ / 2 + f') g`. -/
theorem eq_5_9_repaired_withFactor (U : TopologicalSpace.Opens ℝ) (hU : (U : Set ℝ).OrdConnected)
    {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (c : U)
    {μ : U × F → ℝ}
    (hsol : IsPseudoConformalGradientRicciSolitonWithFactor
      (grwWarpedMetric U f hf hf_pos gF) (grwPotential (F := F) U f c) μ)
    (p : U × F) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    nondegenerateRicci (grwWarpedMetric U f hf hf_pos gF) p u v =
      (μ p / 2 + timeDeriv U f p.1) * grwWarpedMetric U f hf hf_pos gF p u v := by
  have h := hsol.soliton_eq p u v
  rw [lorentzHessian_grwPotential U hU hf hf_pos gF c p u v] at h
  linarith

/-- **Repaired conformal gradient Ricci identity on GRW spacetimes** using total spacetime
dimension `1 + dim F`: `Ric = (λ + f' - p / 2 - 1 / (1 + dim F)) g`. -/
theorem eq_5_9_repaired (U : TopologicalSpace.Opens ℝ) (hU : (U : Set ℝ).OrdConnected)
    {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (c : U)
    {lam : ℝ} {p : U × F → ℝ}
    (hsol : IsPseudoConformalGradientRicciSoliton
      (grwWarpedMetric U f hf hf_pos gF) (grwPotential (F := F) U f c) lam p)
    (q : U × F) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) q) :
    nondegenerateRicci (grwWarpedMetric U f hf hf_pos gF) q u v =
      (lam + timeDeriv U f q.1 - p q / 2 - 1 / ((1 + Module.finrank ℝ EF : ℕ) : ℝ)) *
        grwWarpedMetric U f hf hf_pos gF q u v := by
  rw [isPseudoConformalGradientRicciSoliton_def] at hsol
  have h := eq_5_9_repaired_withFactor U hU hf hf_pos gF c hsol q u v
  have hdim : Module.finrank ℝ (ℝ × EF) = 1 + Module.finrank ℝ EF := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [conformalSolitonFactor_def, hdim] at h
  rw [h]; ring

/-- **Repaired Ricci-flatness characterization on GRW conformal gradient Ricci solitons** for any
dimension parameter `d : ℕ`: `(M, g)` is Ricci flat iff `λ = -f' + p / 2 + 1 / d`. -/
theorem theorem_5_1_part1_withFactor_repaired (U : TopologicalSpace.Opens ℝ)
    (hU : (U : Set ℝ).OrdConnected) {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (c : U) (d : ℕ)
    {lam : ℝ} {p : U × F → ℝ}
    (hsol : IsPseudoConformalGradientRicciSolitonWithFactor
      (grwWarpedMetric U f hf hf_pos gF) (grwPotential (F := F) U f c)
      (conformalSolitonFactor d lam p)) :
    IsPseudoRicciFlat (grwWarpedMetric U f hf hf_pos gF) ↔
      ∀ q : U × F, lam = -timeDeriv U f q.1 + p q / 2 + 1 / (d : ℝ) := by
  rw [isPseudoRicciFlat_iff]
  refine ⟨fun hrf q ↦ ?_, fun hlam q u v ↦ ?_⟩
  · have h := eq_5_9_repaired_withFactor U hU hf hf_pos gF c hsol q
      (grwUnitTimeField (JF := JF) U F q) (grwUnitTimeField (JF := JF) U F q)
    rw [hrf q _ _, grwWarpedMetric_grwUnitTimeField_self, conformalSolitonFactor_def] at h
    have hdiv : (2 : ℝ) / (d : ℝ) = 2 * (1 / (d : ℝ)) := by ring
    rw [hdiv] at h
    linarith
  · rw [eq_5_9_repaired_withFactor U hU hf hf_pos gF c hsol q u v, conformalSolitonFactor_def,
      hlam q]
    ring

/-- **Repaired Ricci-flatness characterization on GRW conformal gradient Ricci solitons** with
total dimension `1 + dim F`: `(M, g)` is Ricci flat iff `λ = -f' + p / 2 + 1 / (1 + dim F)`. -/
theorem theorem_5_1_part1_repaired (U : TopologicalSpace.Opens ℝ) (hU : (U : Set ℝ).OrdConnected)
    {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (c : U)
    {lam : ℝ} {p : U × F → ℝ}
    (hsol : IsPseudoConformalGradientRicciSoliton
      (grwWarpedMetric U f hf hf_pos gF) (grwPotential (F := F) U f c) lam p) :
    IsPseudoRicciFlat (grwWarpedMetric U f hf hf_pos gF) ↔
      ∀ q : U × F,
        lam = -timeDeriv U f q.1 + p q / 2 + 1 / ((1 + Module.finrank ℝ EF : ℕ) : ℝ) := by
  rw [isPseudoConformalGradientRicciSoliton_def] at hsol
  have hdim : Module.finrank ℝ (ℝ × EF) = 1 + Module.finrank ℝ EF := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [hdim] at hsol
  exact theorem_5_1_part1_withFactor_repaired U hU hf hf_pos gF c (1 + Module.finrank ℝ EF) hsol

/-- **Global coincidence for fiber dimension `n ≥ 2`**: if `(M, g)` has fiber dimension
`n ≥ 2`, admits a conformal gradient Ricci soliton with integral potential `φ`, and satisfies
`λ = f' + p / 2 + 1 / d` everywhere on `U × F`, then the warped Ricci identities force `f' = 0`
everywhere on `U` and `(M, g)` is Ricci flat. -/
theorem theorem_5_1_part1_of_two_le_finrank (U : TopologicalSpace.Opens ℝ)
    (hU : (U : Set ℝ).OrdConnected) {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    [Nonempty F] (hn : 2 ≤ Module.finrank ℝ EF) (c : U) (d : ℕ) {lam : ℝ} {p : U × F → ℝ}
    (hsol : IsPseudoConformalGradientRicciSolitonWithFactor
      (grwWarpedMetric U f hf hf_pos gF) (grwPotential (F := F) U f c)
      (conformalSolitonFactor d lam p))
    (hlam : ∀ q : U × F, lam = timeDeriv U f q.1 + p q / 2 + 1 / (d : ℝ)) :
    (∀ t : U, timeDeriv U f t = 0) ∧ IsPseudoRicciFlat (grwWarpedMetric U f hf hf_pos gF) := by
  set g := grwWarpedMetric U f hf hf_pos gF
  let y₀ : F := Classical.arbitrary F
  let _ : RiemannianBundle (fun y : F ↦ TangentSpace JF y) := ⟨gF.toRiemannianMetric⟩
  let v₀ : TangentSpace JF y₀ := stdOrthonormalBasis ℝ (TangentSpace JF y₀)
    ⟨0, by rw [show Module.finrank ℝ (TangentSpace JF y₀) = Module.finrank ℝ EF from rfl]; omega⟩
  have hv₀ : gF.inner y₀ v₀ v₀ = 1 :=
    (stdOrthonormalBasis ℝ (TangentSpace JF y₀)).inner_eq_one _
  set nR : ℝ := (Module.finrank ℝ EF : ℝ)
  have hn2 : (2 : ℝ) ≤ nR := Nat.ofNat_le_cast.mpr hn
  have hn0 : nR ≠ 0 := by linarith
  have hn1 : nR - 1 ≠ 0 := by linarith
  have hric : ∀ (t : U) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) (t, y₀)),
      nondegenerateRicci g (t, y₀) u v = 2 * timeDeriv U f t * g (t, y₀) u v := fun t u v ↦ by
    rw [eq_5_9_repaired_withFactor U hU hf hf_pos gF c hsol (t, y₀) u v,
      conformalSolitonFactor_def, hlam (t, y₀)]
    congr 1; ring
  have hf2 : ∀ t : U, timeDeriv U (timeDeriv U f) t = (2 / nR) * f t * timeDeriv U f t := fun t ↦ by
    have h := hric t (grwUnitTimeField (JF := JF) U F (t, y₀))
      (grwUnitTimeField (JF := JF) U F (t, y₀))
    rw [ricciTensor_grwWarpedMetric_unitTime, grwWarpedMetric_grwUnitTimeField_self] at h
    have hf0 : f t ≠ 0 := (hf_pos t).ne'
    change -nR * (timeDeriv U (timeDeriv U f) t / f t) = 2 * timeDeriv U f t * (-1) at h
    field_simp [hn0, hf0] at h ⊢; linarith
  set K : ℝ := nondegenerateRicci gF.toNondegenerateMetric y₀ v₀ v₀
  have halg : ∀ t : U, K + (nR - 1) * timeDeriv U f t ^ 2 -
      (2 * (nR - 1) / nR) * (f t ^ 2 * timeDeriv U f t) = 0 := fun t ↦ by
    have h := hric t ((tangentSpaceProdEquiv (t, y₀)).symm (0, v₀))
      ((tangentSpaceProdEquiv (t, y₀)).symm (0, v₀))
    rw [ricciTensor_grwWarpedMetric_vertical, grwWarpedMetric_apply,
      ContinuousLinearEquiv.apply_symm_apply] at h
    simp only [map_zero, zero_mul, neg_zero, zero_add, hv₀, mul_one] at h
    change K + (f t * timeDeriv U (timeDeriv U f) t + (nR - 1) * timeDeriv U f t ^ 2) =
      2 * timeDeriv U f t * f t ^ 2 at h
    rw [hf2 t] at h
    field_simp [hn0] at h ⊢; linarith
  let f' := timeDeriv U f
  have hf' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f' := contMDiff_timeDeriv hf
  have hf'_zero : ∀ t : U, f' t = 0 := fun t ↦ by
    let Φ : U → ℝ := fun s ↦ K + (nR - 1) * (f' s * f' s) -
      (2 * (nR - 1) / nR) * (f s * f s * f' s)
    have hΦ : Φ = 0 := funext fun s ↦ by dsimp [Φ]; rw [← sq, ← sq]; exact halg s
    have hdΦ : timeDeriv U Φ t = 0 := by
      rw [hΦ, timeDeriv_def]; change mvfderiv 𝓘(ℝ, ℝ) (fun _ : U ↦ (0 : ℝ)) t _ = 0
      rw [mvfderiv_const, zero_apply]
    have df : MDiffAt f t := (hf t).mdifferentiableAt (by simp)
    have df' : MDiffAt f' t := (hf' t).mdifferentiableAt (by simp)
    have df2 : MDiffAt (fun s ↦ f s * f s) t := ((hf.mul hf) t).mdifferentiableAt (by simp)
    have df'2 : MDiffAt (fun s ↦ f' s * f' s) t := ((hf'.mul hf') t).mdifferentiableAt (by simp)
    have dK : MDiffAt (fun _ : U ↦ K) t := mdifferentiableAt_const
    have dc1 : MDiffAt (fun s ↦ (nR - 1) * (f' s * f' s)) t :=
      mdifferentiableAt_const.mul df'2
    have dterm1 : MDiffAt (fun s ↦ K + (nR - 1) * (f' s * f' s)) t := dK.add dc1
    have dterm2 : MDiffAt (fun s ↦ (2 * (nR - 1) / nR) * (f s * f s * f' s)) t :=
      mdifferentiableAt_const.mul (df2.mul df')
    rw [timeDeriv_def, mvfderiv_fun_sub dterm1 dterm2, mvfderiv_fun_add dK dc1,
      mvfderiv_const] at hdΦ
    change 0 + mvfderiv 𝓘(ℝ, ℝ) ((nR - 1) • fun s ↦ f' s * f' s) t (openRealUnitField U t) -
        mvfderiv 𝓘(ℝ, ℝ) ((2 * (nR - 1) / nR) • fun s ↦ f s * f s * f' s) t
          (openRealUnitField U t) = 0 at hdΦ
    rw [TauCeti.mvfderiv_const_smul_field (fun s ↦ f' s * f' s) t (nR - 1),
      TauCeti.mvfderiv_const_smul_field (fun s ↦ f s * f s * f' s) t (2 * (nR - 1) / nR)] at hdΦ
    simp only [smul_apply, smul_eq_mul, mvfderiv_fun_mul df' df', mvfderiv_fun_mul df2 df',
      mvfderiv_fun_mul df df, add_apply, ← timeDeriv_def] at hdΦ
    rw [show timeDeriv U f' t = (2 / nR) * f t * f' t from hf2 t] at hdΦ
    have hpow : (nR - 1) * (4 / (nR ^ 2) * f t ^ 3 * f' t) = 0 := by
      field_simp [hn0] at hdΦ ⊢; linarith
    rcases mul_eq_zero.mp hpow with h0 | h0
    · exact absurd h0 hn1
    · have hf3 : f t ^ 3 ≠ 0 := pow_ne_zero 3 (hf_pos t).ne'
      have h4 : (4 : ℝ) / nR ^ 2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hn0)
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd (mul_eq_zero.mp h1 |>.resolve_left h4) hf3
      · exact h1
  refine ⟨hf'_zero, (isPseudoRicciFlat_iff _).mpr fun q u v ↦ ?_⟩
  rw [eq_5_9_repaired_withFactor U hU hf hf_pos gF c hsol q u v,
    conformalSolitonFactor_def, hlam q]
  have hf'q : timeDeriv U f q.1 = 0 := hf'_zero q.1
  rw [hf'q]; ring

/-- **Affine warping function on GRW conformal gradient Ricci solitons**: if `f(t) = a t + b`
on `U` and `(M, g)` admits a conformal gradient Ricci soliton with integral potential `φ` and any
scalar factor `μ`, then `(M, g)` is Ricci flat (hence Einstein with constant `0`). -/
theorem theorem_5_1_part2_withFactor (U : TopologicalSpace.Opens ℝ) (hU : (U : Set ℝ).OrdConnected)
    {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (c : U)
    {μ : U × F → ℝ}
    (hsol : IsPseudoConformalGradientRicciSolitonWithFactor
      (grwWarpedMetric U f hf hf_pos gF) (grwPotential (F := F) U f c) μ)
    (haff : ∃ a b : ℝ, ∀ t : U, f t = a * t.1 + b) :
    IsPseudoRicciFlat (grwWarpedMetric U f hf hf_pos gF) ∧
      IsPseudoEinsteinWith (grwWarpedMetric U f hf hf_pos gF) 0 ∧
      IsPseudoEinstein (grwWarpedMetric U f hf hf_pos gF) := by
  obtain ⟨a, b, hab⟩ := haff
  have hf_eq : f = (fun r : ℝ ↦ a * r + b) ∘ Subtype.val := funext hab
  have hf'_eq : timeDeriv U f = fun _ ↦ a := funext fun t ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ a * r + b) a t.1 := by
      simpa using ((hasDerivAt_id t.1).const_mul a).add_const b
    rw [hf_eq, timeDeriv_comp_subtypeVal U hd.differentiableAt, hd.deriv]
  have hf''_eq : ∀ t : U, timeDeriv U (timeDeriv U f) t = 0 := fun t ↦ by
    rw [hf'_eq, timeDeriv_def]; change mvfderiv 𝓘(ℝ, ℝ) (fun _ : U ↦ a) t _ = 0
    rw [mvfderiv_const, zero_apply]
  have hrf : IsPseudoRicciFlat (grwWarpedMetric U f hf hf_pos gF) :=
    (isPseudoRicciFlat_iff _).mpr fun q u v ↦ by
      have hunit := eq_5_9_repaired_withFactor U hU hf hf_pos gF c hsol q
        (grwUnitTimeField (JF := JF) U F q) (grwUnitTimeField (JF := JF) U F q)
      rw [ricciTensor_grwWarpedMetric_unitTime, grwWarpedMetric_grwUnitTimeField_self, hf''_eq,
        hf'_eq, zero_div, mul_zero] at hunit
      have hμ : μ q / 2 + a = 0 := by linarith
      rw [eq_5_9_repaired_withFactor U hU hf hf_pos gF c hsol q u v, hf'_eq, hμ, zero_mul]
  exact ⟨hrf,
    (isPseudoEinsteinWith_iff _ _).mpr fun q u v ↦ by
      rw [(isPseudoRicciFlat_iff _).mp hrf q u v, zero_mul],
    hrf.isPseudoEinstein⟩

/-- **Affine warping function on GRW conformal gradient Ricci solitons** (total dimension
`1 + dim F`): if `f(t) = a t + b`, then `(M, g)` is Ricci flat and Einstein. -/
theorem theorem_5_1_part2 (U : TopologicalSpace.Opens ℝ) (hU : (U : Set ℝ).OrdConnected)
    {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (c : U)
    {lam : ℝ} {p : U × F → ℝ}
    (hsol : IsPseudoConformalGradientRicciSoliton
      (grwWarpedMetric U f hf hf_pos gF) (grwPotential (F := F) U f c) lam p)
    (haff : ∃ a b : ℝ, ∀ t : U, f t = a * t.1 + b) :
    IsPseudoRicciFlat (grwWarpedMetric U f hf hf_pos gF) ∧
      IsPseudoEinsteinWith (grwWarpedMetric U f hf hf_pos gF) 0 ∧
      IsPseudoEinstein (grwWarpedMetric U f hf hf_pos gF) := by
  rw [isPseudoConformalGradientRicciSoliton_def] at hsol
  exact theorem_5_1_part2_withFactor U hU hf hf_pos gF c hsol haff

end GRWSolitons

/-! ### 3. GRW Counterexamples and Non-Vacuity Witnesses -/

section GRWCounterexamples

private lemma nondegenerateRicci_flatMetric {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x : F) (u v : TangentSpace 𝓘(ℝ, F) x) :
    nondegenerateRicci
        ((riemannianMetricVectorSpace F).ofLE (m := ∞) le_top).toNondegenerateMetric x u v =
      0 := by
  let _ : RiemannianBundle (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) :=
    ⟨(riemannianMetricVectorSpace F).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) 1 F (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) :=
    IsContMDiffRiemannianBundle.of_le le_top
  let gR := (riemannianMetricVectorSpace F).ofLE (m := ∞) le_top
  let gF := gR.toNondegenerateMetric
  let _ : ContMDiffCovariantDerivative gF.leviCivitaConnection ∞ :=
    gF.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have hg : ∀ y (a b : TangentSpace 𝓘(ℝ, F) y), gF y a b = inner ℝ a b := fun y a b ↦ by
    dsimp [gF, gR]
    rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      Bundle.ContMDiffRiemannianMetric.ofLE_inner]
    rfl
  let X (a : F) (y : F) : TangentSpace 𝓘(ℝ, F) y := (tangentSpaceCastModel 𝓘(ℝ, F) y).symm a
  have hX (a : F) : CMDiff ∞ (T% (X a)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hpar (a : F) : gF.leviCivitaConnection (X a) = 0 := by
    funext y; ext w
    rw [gF.leviCivitaConnection_apply_eq_of_apply_eq_inner hg ((hX a y).mdifferentiableAt (by simp))
      w]
    have hc : leviCivitaConnection 𝓘(ℝ, F) F (X a) y = 0 :=
      leviCivitaConnection_const_model_space a y
    rw [hc]; rfl
  have h0 : (fun y : F ↦ (0 : TangentSpace 𝓘(ℝ, F) y)) = X 0 := by
    funext y; simp only [X, map_zero]
  have hcurv : gF.leviCivitaConnection.curvatureTensor x = 0 := by
    ext a b c
    rw [← show X (tangentSpaceCastModel 𝓘(ℝ, F) x a) x = a by simp [X],
      ← show X (tangentSpaceCastModel 𝓘(ℝ, F) x b) x = b by simp [X],
      ← show X (tangentSpaceCastModel 𝓘(ℝ, F) x c) x = c by simp [X],
      gF.leviCivitaConnection.curvatureTensor_apply x (hX _) (hX _) (hX _), curvatureOperator_apply]
    simp only [hpar, Pi.zero_apply, zero_apply]
    rw [h0, hpar]; simp
  exact (nondegenerateRicci_def gF x u v).trans
    (by rw [ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ x hcurv]; simp)

/-- **4D de Sitter counterexample to the un-negated GRW gradient, Hessian, and Ricci identity**:
on `ℝ ×_{exp} ℝ³`, `φ(t, y) = ∫_{0}^{t} exp(z) dz` solves the conformal gradient Ricci soliton
equation with `λ = 0`, `p(t, y) = 2 exp t - 13 / 2`, while `grad φ ≠ f ∂_t`, `H^φ ≠ f' g`, and
`Ric = 3 g ≠ (λ - f' - p / 2 - 1 / 4) g` at `(0, 0)`. -/
theorem eq_5_9_counterexample :
    let U : TopologicalSpace.Opens ℝ := ⊤
    let f : U → ℝ := fun t ↦ Real.exp t.1
    have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f :=
      (Real.contDiff_exp (n := ∞)).contMDiff.comp contMDiff_subtype_val
    have hf_pos : ∀ t : U, 0 < f t := fun t ↦ Real.exp_pos t.1
    let g := grwWarpedMetric U f hf hf_pos
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE (m := ∞) le_top)
    let c : U := ⟨0, trivial⟩
    let q₀ : U × EuclideanSpace ℝ (Fin 3) := (c, 0)
    let p : U × EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦ 2 * Real.exp q.1.1 - 13 / 2
    let φ := grwPotential (F := EuclideanSpace ℝ (Fin 3)) U f c
    IsPseudoConformalGradientRicciSoliton g φ 0 p ∧
      lorentzGrad g φ q₀ ≠ grwCanonicalField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) U
        (EuclideanSpace ℝ (Fin 3)) f q₀ ∧
      lorentzHessian g φ q₀ (grwUnitTimeField U _ q₀) (grwUnitTimeField U _ q₀) ≠
        timeDeriv U f q₀.1 * g q₀ (grwUnitTimeField U _ q₀) (grwUnitTimeField U _ q₀) ∧
      nondegenerateRicci g q₀ (grwUnitTimeField U _ q₀) (grwUnitTimeField U _ q₀) ≠
        (0 - timeDeriv U f q₀.1 - p q₀ / 2 - 1 / (4 : ℝ)) *
          g q₀ (grwUnitTimeField U _ q₀) (grwUnitTimeField U _ q₀) := by
  intro U f hf hf_pos g c q₀ p φ
  have hf'_eq : timeDeriv U f = f := funext fun t ↦ by
    change timeDeriv U (Real.exp ∘ Subtype.val) t = Real.exp t.1
    rw [timeDeriv_comp_subtypeVal U Real.differentiableAt_exp, Real.deriv_exp]
  have hric : ∀ q u v, nondegenerateRicci g q u v = 3 * g q u v := fun q u v ↦ by
    rw [ricciTensor_grwWarpedMetric_eq, nondegenerateRicci_flatMetric, hf'_eq, hf'_eq]
    have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by
      rw [finrank_euclideanSpace_fin]; norm_num
    have hdiv : f q.1 / f q.1 = 1 := div_self (hf_pos q.1).ne'
    have hg : g q u v = g q ((tangentSpaceProdEquiv q).symm ((tangentSpaceProdEquiv q u).1, 0))
          ((tangentSpaceProdEquiv q).symm ((tangentSpaceProdEquiv q v).1, 0)) +
        f q.1 ^ 2 *
          ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE (m := ∞) le_top).inner q.2
            (tangentSpaceProdEquiv q u).2 (tangentSpaceProdEquiv q v).2 := by
      dsimp only [g]; rw [grwWarpedMetric_apply, grwWarpedMetric_apply,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      simp [map_zero]
    rw [hfr, hdiv, hg]; ring
  have hsol : IsPseudoConformalGradientRicciSoliton g φ 0 p := by
    rw [isPseudoConformalGradientRicciSoliton_iff]
    refine ⟨contMDiff_grwPotential U ordConnected_univ hf c, fun q u v ↦ ?_⟩
    rw [lorentzHessian_grwPotential U ordConnected_univ hf hf_pos _ c q u v, hf'_eq, hric q u v]
    have hdim : (Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ) = 4 := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; norm_num
    rw [hdim]; dsimp [f, p]; ring
  refine ⟨hsol, ?_, ?_, ?_⟩
  · intro hgrad
    have hval := congrArg (fun v ↦ g q₀ v (grwUnitTimeField U _ q₀)) hgrad
    rw [lorentzGrad_grwPotential U ordConnected_univ hf hf_pos _ c, Pi.neg_apply, map_neg,
      neg_apply, grwCanonicalField_eq_smul_grwUnitTimeField, map_smul, smul_apply, smul_eq_mul,
      grwWarpedMetric_grwUnitTimeField_self] at hval
    have : 0 < f q₀.1 := hf_pos q₀.1
    linarith
  · rw [lorentzHessian_grwPotential U ordConnected_univ hf hf_pos _ c, hf'_eq,
      grwWarpedMetric_grwUnitTimeField_self]
    have : 0 < f q₀.1 := hf_pos q₀.1
    linarith
  · rw [hric, grwWarpedMetric_grwUnitTimeField_self, hf'_eq]
    have hf0 : f q₀.1 = 1 := Real.exp_zero
    have hp0 : p q₀ = -9 / 2 := by dsimp [p, q₀, c]; rw [Real.exp_zero]; norm_num
    rw [hf0, hp0]; norm_num

/-- **2D counterexample to unguarded Ricci flatness in `n = 1`**: on `(0, 1) ×_{(1 - t)⁻¹} ℝ`,
`φ(t, y) = ∫_{1/2}^{t} (1 - z)⁻¹ dz` gives a conformal gradient Ricci soliton (`λ = 0`)
satisfying `λ = f' + p / 2 + 1 / (1 + dim F)` (and likewise with `1 / dim F` for `p - 1`),
yet `(M, g)` is not Ricci flat (`Ric = 2 (1 - t)⁻² g ≠ 0`). -/
theorem theorem_5_1_part1_counterexample :
    let U : TopologicalSpace.Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩
    let f : U → ℝ := fun t ↦ (1 - t.1)⁻¹
    have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f := fun t ↦
      ((contDiffAt_const.sub contDiffAt_id).inv (sub_pos.mpr t.2.2).ne').contMDiffAt.comp t
        (contMDiff_subtype_val t)
    have hf_pos : ∀ t : U, 0 < f t := fun t ↦ inv_pos.mpr (sub_pos.mpr t.2.2)
    let g := grwWarpedMetric U f hf hf_pos ((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top)
    let c : U := ⟨1 / 2, by dsimp [U]; norm_num⟩
    let φ := grwPotential (F := ℝ) U f c
    let p : U × ℝ → ℝ := fun q ↦ -2 * (1 - q.1.1)⁻¹ ^ 2 - 1
    IsPseudoConformalGradientRicciSoliton g φ 0 p ∧
      (∀ q : U × ℝ, (0 : ℝ) = timeDeriv U f q.1 + p q / 2 + 1 / (2 : ℝ)) ∧
      IsPseudoConformalGradientRicciSolitonWithFactor g φ
        (conformalSolitonFactor 1 0 (fun q ↦ p q - 1)) ∧
      (∀ q : U × ℝ, (0 : ℝ) = timeDeriv U f q.1 + (p q - 1) / 2 + 1 / (1 : ℝ)) ∧
      ¬ IsPseudoRicciFlat g := by
  intro U f hf hf_pos g c φ p
  have hd1 : ∀ t : U, HasDerivAt (fun r : ℝ ↦ (1 - r)⁻¹) ((1 - t.1)⁻¹ ^ 2) t.1 := fun t ↦ by
    have hne : 1 - t.1 ≠ 0 := (sub_pos.mpr t.2.2).ne'
    convert ((hasDerivAt_id t.1).const_sub 1).inv hne using 1
    · rfl
    · dsimp only [id]; field_simp [hne]
  have hf'_eq : timeDeriv U f = fun t : U ↦ (1 - t.1)⁻¹ ^ 2 := funext fun t ↦ by
    change timeDeriv U ((fun r : ℝ ↦ (1 - r)⁻¹) ∘ Subtype.val) t = _
    rw [timeDeriv_comp_subtypeVal U (hd1 t).differentiableAt, (hd1 t).deriv]
  have hf''_eq : ∀ t : U, timeDeriv U (timeDeriv U f) t = 2 * (1 - t.1)⁻¹ ^ 3 := fun t ↦ by
    have hd2 : HasDerivAt (fun r : ℝ ↦ (1 - r)⁻¹ ^ 2) (2 * (1 - t.1)⁻¹ ^ 3) t.1 := by
      convert (hd1 t).pow 2 using 1; ring
    rw [hf'_eq]
    change timeDeriv U ((fun r : ℝ ↦ (1 - r)⁻¹ ^ 2) ∘ Subtype.val) t = _
    rw [timeDeriv_comp_subtypeVal U hd2.differentiableAt, hd2.deriv]
  have hric : ∀ q u v, nondegenerateRicci g q u v = 2 * (1 - q.1.1)⁻¹ ^ 2 * g q u v :=
    fun q u v ↦ by
      rw [ricciTensor_grwWarpedMetric_eq, nondegenerateRicci_flatMetric, hf''_eq, hf'_eq]
      have hfr : (Module.finrank ℝ ℝ : ℝ) = 1 := by rw [Module.finrank_self]; norm_num
      have h1t : 1 - q.1.1 ≠ 0 := (sub_pos.mpr q.1.2.2).ne'
      have hg : g q u v = g q ((tangentSpaceProdEquiv q).symm ((tangentSpaceProdEquiv q u).1, 0))
            ((tangentSpaceProdEquiv q).symm ((tangentSpaceProdEquiv q v).1, 0)) +
          f q.1 ^ 2 * ((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).inner q.2
            (tangentSpaceProdEquiv q u).2 (tangentSpaceProdEquiv q v).2 := by
        dsimp only [g]; rw [grwWarpedMetric_apply, grwWarpedMetric_apply,
          ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
        simp [map_zero]
      have hfq : f q.1 = (1 - q.1.1)⁻¹ := rfl
      rw [hfr, hg, hfq]; field_simp [h1t]; ring
  have hsol : IsPseudoConformalGradientRicciSoliton g φ 0 p := by
    rw [isPseudoConformalGradientRicciSoliton_iff]
    refine ⟨contMDiff_grwPotential U ordConnected_Ioo hf c, fun q u v ↦ ?_⟩
    rw [lorentzHessian_grwPotential U ordConnected_Ioo hf hf_pos _ c q u v, hf'_eq, hric q u v]
    have hdim : (Module.finrank ℝ (ℝ × ℝ) : ℝ) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]; norm_num
    rw [hdim]; dsimp [p]; ring
  have hsol_fac : IsPseudoConformalGradientRicciSolitonWithFactor g φ
      (conformalSolitonFactor 1 0 (fun q ↦ p q - 1)) := by
    have hsol' := hsol
    rw [isPseudoConformalGradientRicciSoliton_def] at hsol'
    refine hsol'.congr fun q ↦ ?_
    have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
    rw [conformalSolitonFactor_def, conformalSolitonFactor_def, hdim]; ring
  refine ⟨hsol, fun q ↦ by rw [hf'_eq]; dsimp [p]; ring, hsol_fac,
    fun q ↦ by rw [hf'_eq]; dsimp [p]; ring, fun hrf ↦ ?_⟩
  have h := (isPseudoRicciFlat_iff _).mp hrf (c, 0) (grwUnitTimeField U ℝ (c, 0))
    (grwUnitTimeField U ℝ (c, 0))
  rw [hric, grwWarpedMetric_grwUnitTimeField_self] at h
  dsimp [c] at h; norm_num at h

/-- **2D Milne non-vacuity witness for affine GRW solitons**: on `(0, ∞) ×_t ℝ`, the potential
`φ = ∫_{1}^{t} z dz` satisfies `IsPseudoConformalGradientRicciSoliton g φ 0 (fun _ ↦ 1)`,
`λ = -f' + p / 2 + 1 / 2`, `f(t) = 1 * t + 0`, and `(M, g)` is Ricci flat and Einstein. -/
theorem theorem_5_1_part2_witness :
    let U : TopologicalSpace.Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩
    let f : U → ℝ := fun t ↦ t.1
    have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f := contMDiff_subtype_val
    have hf_pos : ∀ t : U, 0 < f t := fun t ↦ t.2
    let g := grwWarpedMetric U f hf hf_pos ((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top)
    let c : U := ⟨1, by dsimp [U]; norm_num⟩
    let φ := grwPotential (F := ℝ) U f c
    IsPseudoConformalGradientRicciSoliton g φ 0 (fun _ ↦ 1) ∧
      (∀ q : U × ℝ, (0 : ℝ) = -timeDeriv U f q.1 + (1 : ℝ) / 2 + 1 / (2 : ℝ)) ∧
      (∀ t : U, f t = 1 * t.1 + 0) ∧
      IsPseudoRicciFlat g ∧ IsPseudoEinsteinWith g 0 ∧ IsPseudoEinstein g := by
  intro U f hf hf_pos g c φ
  have hf'_eq : timeDeriv U f = fun _ ↦ (1 : ℝ) := funext fun t ↦ by
    change timeDeriv U (_root_.id ∘ Subtype.val) t = 1
    rw [timeDeriv_comp_subtypeVal U differentiableAt_id, deriv_id t.1]
  have hf''_eq : ∀ t : U, timeDeriv U (timeDeriv U f) t = 0 := fun t ↦ by
    rw [hf'_eq, timeDeriv_def]; change mvfderiv 𝓘(ℝ, ℝ) (fun _ : U ↦ (1 : ℝ)) t _ = 0
    rw [mvfderiv_const, zero_apply]
  have hric : ∀ q u v, nondegenerateRicci g q u v = 0 := fun q u v ↦ by
    rw [ricciTensor_grwWarpedMetric_eq, nondegenerateRicci_flatMetric, hf''_eq, hf'_eq]
    have hfr : (Module.finrank ℝ ℝ : ℝ) = 1 := by rw [Module.finrank_self]; norm_num
    rw [hfr]; ring
  have hsol : IsPseudoConformalGradientRicciSoliton g φ 0 (fun _ ↦ 1) := by
    rw [isPseudoConformalGradientRicciSoliton_iff]
    refine ⟨contMDiff_grwPotential U ordConnected_Ioi hf c, fun q u v ↦ ?_⟩
    rw [lorentzHessian_grwPotential U ordConnected_Ioi hf hf_pos _ c q u v, hf'_eq, hric]
    have hdim : (Module.finrank ℝ (ℝ × ℝ) : ℝ) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]; norm_num
    rw [hdim]; ring
  exact ⟨hsol, fun q ↦ by rw [hf'_eq]; norm_num, fun t ↦ by ring,
    (isPseudoRicciFlat_iff _).mpr hric,
    (isPseudoEinsteinWith_iff _ _).mpr fun q u v ↦ by rw [hric, zero_mul],
    (isPseudoEinstein_iff _).mpr ⟨0, fun q u v ↦ by rw [hric, zero_mul]⟩⟩

end GRWCounterexamples

end Papers.arxiv_2104_00576

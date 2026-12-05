module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tee-How Loo, Avik De, "A classification of
   conformally flat generalized Ricci recurrent pseudo-Riemannian manifolds", arXiv:2107.05389
   (v1), https://arxiv.org/abs/2107.05389, DOI: https://doi.org/10.1142/S0219887822500232.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2107_05389.Section2Conformal
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Spacetime Witnesses, Round 3-Sphere Counterexample, and Two-Dimensional Sharpness

Explicit non-degenerate geometric models under standard Lean axioms illustrating the hypotheses
and conclusions of the conformally flat generalized Ricci recurrent `(GR)_n` classification:

1. **Riemannian round 3-sphere counterexample (`n = 3`, index `q = 0`)**: the canonical round
   metric on the compact, connected, geodesically complete unit 3-sphere `S³ ⊂ ℝ⁴` is locally
   conformally flat, generalized Ricci recurrent `(GR)_3`, Einstein with constant `2`, and of
   constant sectional curvature `1`, with positive-definite signature `(3, 0)` everywhere, so it is
   neither a locally de Sitter spacetime nor a locally anti-de Sitter spacetime.
2. **4-dimensional locally de Sitter `(GR)_4` spacetime witness**: a globally smooth Lorentzian
   metric of signature `(3, 1)` on connected `ℝ⁴` (planar de Sitter coordinates) that is
   simultaneously locally conformally flat, generalized Ricci recurrent, Einstein with constant `3`,
   and of constant sectional curvature `1 > 0`.
3. **4-dimensional locally anti-de Sitter `(GR)_4` spacetime witness**: a globally smooth
   Lorentzian metric of signature `(3, 1)` on connected `ℝ⁴` (horospherical anti-de Sitter
   coordinates) that is simultaneously locally conformally flat, generalized Ricci recurrent,
   Einstein with constant `-3`, and of constant sectional curvature `-1 < 0`.
4. **2-dimensional Lorentzian sharpness witness (`n = 2`)**: a locally conformally flat Lorentzian
   metric on `ℝ²` of signature `(1, 1)` that is generalized Ricci recurrent `(GR)_2` yet not
   Einstein, showing that the standing dimension hypothesis `n ≥ 3` is sharp.

## Main declarations

- `Papers.arxiv_2107_05389.roundSphere3Metric`,
  `Papers.arxiv_2107_05389.isGeodesicallyCompleteAt_roundSphere3`,
  `exists_roundSphere3_conformallyFlat_generalizedRicciRecurrent_not_deSitter`
- `Papers.arxiv_2107_05389.exists_deSitter4_conformallyFlat_generalizedRicciRecurrent`
- `Papers.arxiv_2107_05389.exists_antiDeSitter4_conformallyFlat_generalizedRicciRecurrent`
- `Papers.arxiv_2107_05389.exists_dim2_conformallyFlat_generalizedRicciRecurrent_not_isEinstein`

## Source correspondence

- `main.tex` (`arXiv:2107.05389v1`):
  - Introduction (Theorem 1.1, Corollary 1.1) and Section 2 (line 97, lines 303--305):
    intended-domain witnesses for both branches of the spacetime classification (`dS_4` and
    `AdS_4`), sharpness of `n ≥ 3`, and signature counterexample for index `q = 0`.

## Formalization notes

- `main.tex` (`arXiv:2107.05389v1`), Section 1, Theorem 1.1
  (lines 80--86) and Section 2, line 97: Section 2 allows arbitrary pseudo-Riemannian index
  `0 ≤ q ≤ n` (`n ≥ 3`), and the proof establishes that any connected conformally flat `(GR)_n`
  pseudo-Riemannian manifold is Einstein and hence of constant non-zero sectional curvature.
  However, Theorem 1.1 states without a Lorentzian restriction that the manifold is either a de
  Sitter space or an anti-de Sitter space. For `q = 0`, the canonical round metric on `S³`
  (`exists_roundSphere3_conformallyFlat_generalizedRicciRecurrent_not_deSitter`) is compact,
  connected, geodesically complete, locally conformally flat, and `(GR)_3`, with signature
  `(3, 0)` everywhere rather than Lorentzian signature; see `Papers/arxiv_2107_05389/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology Papers.arxiv_2107_05389

namespace Papers.arxiv_2107_05389

private lemma curvatureTensor_eq_zero_of_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (h : ∀ u v w : TangentSpace I x, g.leviCivitaConnection.curvatureTensor x u v w = 0) :
    g.leviCivitaConnection.curvatureTensor x = 0 := by
  let _ : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
    g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  ext u v w
  simpa using h u v w

/-! ### 1. Compact Riemannian Round 3-Sphere Counterexample (`S³`, `n = 3`, `q = 0`) -/

section RoundSphere3

/-- Ambient dimension witness `finrank ℝ ℝ⁴ = 3 + 1` for the unit 3-sphere `S³ ⊂ ℝ⁴`. -/
theorem roundSphere3Fact :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨by simp [finrank_euclideanSpace]⟩

attribute [local instance] roundSphere3Fact

/-- The canonical smooth round Riemannian metric on the unit 3-sphere `S³ ⊂ ℝ⁴`, viewed as a
`ContMDiffNondegenerateMetric`. -/
def roundSphere3Metric :
    ContMDiffNondegenerateMetric (I := 𝓡 3)
      (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 3)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- Explicit definition of `roundSphere3Metric` from the Riemannian bundle on `S³ ⊂ ℝ⁴`. -/
theorem roundSphere3Metric_def :
    roundSphere3Metric =
      ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rfl

/-- Evaluation of `roundSphere3Metric` on tangent vectors via the ambient `ℝ⁴` inner product. -/
@[simp, grind =]
theorem roundSphere3Metric_apply
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u v : TangentSpace (𝓡 3) p) :
    roundSphere3Metric p u v =
      inner ℝ
        (mvfderiv (𝓡 3) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
          EuclideanSpace ℝ (Fin 4)) p u)
        (mvfderiv (𝓡 3) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
          EuclideanSpace ℝ (Fin 4)) p v) := by
  rw [roundSphere3Metric_def, ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
    TauCeti.inner_tangentSpace_sphere]

private theorem roundSphere3Metric_eq_inner
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u v : TangentSpace (𝓡 3) p) :
    roundSphere3Metric p u v = inner ℝ u v :=
  ContMDiffNondegenerateMetric.ofRiemannianBundle_apply (𝓡 3)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) p u v

/-- The compact round unit 3-sphere `S³` is geodesically complete at every point. -/
theorem isGeodesicallyCompleteAt_roundSphere3
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsGeodesicallyCompleteAt (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) p := by
  let _ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  exact isGeodesicallyCompleteAt_of_compactSpace p

private theorem leviCivitaConnection_roundSphere3_eq
    {Y : Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) q}
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hY : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun z ↦ (⟨z, Y z⟩ : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
      q)
    (u : TangentSpace (𝓡 3) q) :
    roundSphere3Metric.leviCivitaConnection Y q u =
      CovariantDerivative.leviCivitaConnection (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Y q u := by
  have hlc :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      (E := EuclideanSpace ℝ (Fin 3)) (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  exact roundSphere3Metric.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc hY u

private theorem leviCivitaConnection_mgradient_height_sphere3
    (a : EuclideanSpace ℝ (Fin 4))
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u : TangentSpace (𝓡 3) q) :
    CovariantDerivative.leviCivitaConnection (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.mgradient (𝓡 3)
        (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
          inner ℝ a (z : EuclideanSpace ℝ (Fin 4)))) q u =
      -inner ℝ a (q : EuclideanSpace ℝ (Fin 4)) • u := by
  let ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ :=
    fun z ↦ inner ℝ a (z : EuclideanSpace ℝ (Fin 4))
  let ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4) := Subtype.val
  let X := Manifold.mgradient (𝓡 3) ξ
  have hξ_ω : ContMDiff (𝓡 3) 𝓘(ℝ) ω ξ :=
    (innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hξ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ξ := hξ_ω.of_le le_top
  have hX_smooth : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
    Manifold.contMDiff_mgradient (hξ_ω.of_le le_top)
  have hX : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
      q := (hX_smooth q).mdifferentiableAt (by simp)
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ u
  have hUq : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun z ↦ (⟨z, U z⟩ : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
      q := (hU q).mdifferentiableAt (by simp)
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ι q :=
    (contMDiff_coe_sphere (m := 1) q).mdifferentiableAt one_ne_zero
  have hξq : MDifferentiableAt (𝓡 3) 𝓘(ℝ) ξ q := (hξ q).mdifferentiableAt (by simp)
  have hξi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun z ↦ ξ z • ι z) q := hξq.smul hι
  have hamb : (fun z ↦ mvfderiv (𝓡 3) ι z (X z)) = fun z ↦ a - ξ z • ι z :=
    funext fun z ↦ TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere a z
  have hderiv : mvfderiv (𝓡 3) (fun z ↦ mvfderiv (𝓡 3) ι z (X z)) q (U q) =
      -(mvfderiv (𝓡 3) ξ q (U q) • ι q + ξ q • mvfderiv (𝓡 3) ι q (U q)) := by
    rw [hamb, mvfderiv_fun_sub mdifferentiableAt_const hξi, mvfderiv_const,
      mvfderiv_fun_smul hξq hι]
    simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [add_comm]
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [(isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 3)).inner_apply_eq_inner_mvfderiv
      (contMDiff_coe_sphere (m := 2) q) TauCeti.inner_tangentSpace_sphere hUq hX, hderiv]
  simp only [ι, ξ, inner_neg_left, inner_add_left, real_inner_smul_left,
    TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, ← TauCeti.inner_tangentSpace_sphere]
  ring

private theorem curvatureTensor_roundSphere3Metric
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (w u v : TangentSpace (𝓡 3) p) :
    roundSphere3Metric.leviCivitaConnection.curvatureTensor p w u v =
      roundSphere3Metric p u v • w - roundSphere3Metric p w v • u := by
  have huniq : ∀ (Y : Π z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) z),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun z ↦ (⟨z, Y z⟩ :
          TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) →
      ∀ z, roundSphere3Metric.leviCivitaConnection Y z =
        CovariantDerivative.leviCivitaConnection (𝓡 3)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Y z :=
    fun Y hY z ↦ ContinuousLinearMap.ext fun v₀ ↦
      leviCivitaConnection_roundSphere3_eq ((hY z).mdifferentiableAt (by simp)) v₀
  have hcongr := CovariantDerivative.curvatureTensor_congr
    (cov := roundSphere3Metric.leviCivitaConnection)
    (cov' := CovariantDerivative.leviCivitaConnection (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) huniq p
  rw [hcongr, TauCeti.curvatureTensor_sphere, roundSphere3Metric_eq_inner,
    roundSphere3Metric_eq_inner]

private lemma sphere_conformal_curvature_cancel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {x : M} (guw gvw du dv dw c : ℝ) (u v G : TangentSpace I x) :
    (gvw • u - guw • v) +
        ((1 - c) * guw + du * dw) • v -
        ((1 - c) * gvw + dv * dw) • u +
        guw • ((1 - c) • v + dv • G) -
        gvw • ((1 - c) • u + du • G) +
        (dv * dw) • u -
        (du * dw) • v +
        (du * gvw - dv * guw) • G -
        (2 * c - 1) • (gvw • u - guw • v) = 0 := by
  module

private def sphere3Height (a : EuclideanSpace ℝ (Fin 4))
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  inner ℝ a (z : EuclideanSpace ℝ (Fin 4))

private theorem contMDiff_sphere3Height (a : EuclideanSpace ℝ (Fin 4)) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (sphere3Height a) :=
  ((innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top

private theorem contMDiff_mgradient_sphere3Height (a : EuclideanSpace ℝ (Fin 4)) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun z ↦ (⟨z, Manifold.mgradient (𝓡 3) (sphere3Height a) z⟩ :
        TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  Manifold.contMDiff_mgradient
    (((innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top)

private theorem cov_metricGrad_sphere3_at
    {a : EuclideanSpace ℝ (Fin 4)}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ)
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hsq : 0 < 1 + sphere3Height a q)
    (hdq : ∀ v : TangentSpace (𝓡 3) q,
      mvfderiv (𝓡 3) φ q v =
        -(1 + sphere3Height a q)⁻¹ *
          inner ℝ (Manifold.mgradient (𝓡 3) (sphere3Height a) q) v)
    (hgradq : metricGrad roundSphere3Metric φ =ᶠ[𝓝 q]
      fun z ↦ -(1 + sphere3Height a z)⁻¹ • Manifold.mgradient (𝓡 3) (sphere3Height a) z)
    (u : TangentSpace (𝓡 3) q) :
    roundSphere3Metric.leviCivitaConnection (metricGrad roundSphere3Metric φ) q u =
      (1 - (1 + sphere3Height a q)⁻¹) • u +
        mvfderiv (𝓡 3) φ q u • metricGrad roundSphere3Metric φ q := by
  let s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun z ↦ 1 + sphere3Height a z
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ s := contMDiff_const.add (contMDiff_sphere3Height a)
  let X := Manifold.mgradient (𝓡 3) (sphere3Height a)
  have hX_smooth := contMDiff_mgradient_sphere3Height a
  have hgrad_at : metricGrad roundSphere3Metric φ q = -(s q)⁻¹ • X q := hgradq.self_of_nhds
  let c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun z ↦ -(s z)⁻¹
  have hc_at : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ c q := ((hs q).inv₀ hsq.ne').neg
  have hRHS_mdiff : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun z ↦ (⟨z, (c • X) z⟩ :
        TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) q :=
    (hc_at.mdifferentiableAt (by simp)).smul_section ((hX_smooth q).mdifferentiableAt (by simp))
  have hG_mdiff : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun z ↦ (⟨z, metricGrad roundSphere3Metric φ z⟩ :
        TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) q :=
    (contMDiff_metricGrad roundSphere3Metric hφ q).mdifferentiableAt (by simp)
  rw [roundSphere3Metric.leviCivitaConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hG_mdiff hRHS_mdiff univ_mem hgradq,
    leviCivitaConnection_roundSphere3_eq hRHS_mdiff u,
    (CovariantDerivative.leviCivitaConnection (𝓡 3) _).isCovariantDerivativeOnUniv.leibniz
      ((hX_smooth q).mdifferentiableAt (by simp)) (hc_at.mdifferentiableAt (by simp))]
  have hdc : mvfderiv (𝓡 3) c q u = (s q)⁻¹ ^ 2 * inner ℝ (X q) u := by
    have hinv : DifferentiableAt ℝ (fun t : ℝ ↦ -t⁻¹) (s q) :=
      (differentiableAt_inv hsq.ne').neg
    have hd_inv : deriv (fun t : ℝ ↦ -t⁻¹) (s q) = (s q)⁻¹ ^ 2 := by
      have hh : HasDerivAt (fun t : ℝ ↦ -t⁻¹) (- -((s q) ^ 2)⁻¹) (s q) :=
        (hasDerivAt_inv hsq.ne').neg
      rw [hh.deriv, neg_neg, inv_pow]
    have hcomp := TauCeti.mvfderiv_scalar_comp (I := 𝓡 3) (g := s)
      (φ := fun t : ℝ ↦ -t⁻¹) ((hs q).mdifferentiableAt (by simp)) hinv
    have hds' : mvfderiv (𝓡 3) s q u = inner ℝ (X q) u := by
      change mvfderiv (𝓡 3) (fun z ↦ 1 + sphere3Height a z) q u = inner ℝ (X q) u
      rw [mvfderiv_fun_add mdifferentiableAt_const
          ((contMDiff_sphere3Height a q).mdifferentiableAt (by simp)),
        mvfderiv_const, zero_add, Manifold.inner_mgradient]
    simpa only [Function.comp_def, hd_inv, smul_apply, smul_eq_mul, hds'] using
      congrArg (fun L ↦ L u) hcomp
  have hXcov : CovariantDerivative.leviCivitaConnection (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) X q u = -sphere3Height a q • u :=
    leviCivitaConnection_mgradient_height_sphere3 a q u
  have hdqu : mvfderiv (𝓡 3) φ q u = -(s q)⁻¹ * inner ℝ (X q) u := hdq u
  rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hXcov, hdc, hdqu, hgrad_at]
  simp only [c, smul_smul]
  have hs_ne : s q ≠ 0 := hsq.ne'
  have hcoeff1 : -(s q)⁻¹ * -sphere3Height a q = 1 - (s q)⁻¹ := by
    have hsdef : sphere3Height a q = s q - 1 := by simp [s]
    rw [hsdef]
    linear_combination mul_inv_cancel₀ hs_ne
  have hcoeff2 : (s q)⁻¹ ^ 2 * inner ℝ (X q) u =
      (-(s q)⁻¹ * inner ℝ (X q) u) * -(s q)⁻¹ := by ring
  rw [hcoeff1, hcoeff2]

private theorem metricHessian_sphere3_at
    {a : EuclideanSpace ℝ (Fin 4)}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ)
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hsq : 0 < 1 + sphere3Height a q)
    (hdq : ∀ v : TangentSpace (𝓡 3) q,
      mvfderiv (𝓡 3) φ q v =
        -(1 + sphere3Height a q)⁻¹ *
          inner ℝ (Manifold.mgradient (𝓡 3) (sphere3Height a) q) v)
    (hgradq : metricGrad roundSphere3Metric φ =ᶠ[𝓝 q]
      fun z ↦ -(1 + sphere3Height a z)⁻¹ • Manifold.mgradient (𝓡 3) (sphere3Height a) z)
    (u v : TangentSpace (𝓡 3) q) :
    metricHessian roundSphere3Metric φ q u v =
      (1 - (1 + sphere3Height a q)⁻¹) * roundSphere3Metric q u v +
        mvfderiv (𝓡 3) φ q u * mvfderiv (𝓡 3) φ q v := by
  rw [metricHessian_def, cov_metricGrad_sphere3_at hφ hsq hdq hgradq u, map_add, map_smul,
    map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, apply_metricGrad_left]

private theorem metricGradNormSq_sphere3_at
    {a : EuclideanSpace ℝ (Fin 4)} (ha_norm : ‖a‖ = 1)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hsq : 0 < 1 + sphere3Height a q)
    (hgrad_at : metricGrad roundSphere3Metric φ q =
      -(1 + sphere3Height a q)⁻¹ • Manifold.mgradient (𝓡 3) (sphere3Height a) q) :
    metricGradNormSq roundSphere3Metric φ q = 2 * (1 + sphere3Height a q)⁻¹ - 1 := by
  let s : ℝ := 1 + sphere3Height a q
  have hs_ne : s ≠ 0 := hsq.ne'
  rw [metricGradNormSq_eq_apply, hgrad_at, roundSphere3Metric_eq_inner, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hXnorm := TauCeti.norm_mgradient_inner_coe_sphere_sq (n := 3) a q
  change ‖Manifold.mgradient (𝓡 3) (sphere3Height a) q‖ ^ 2 =
    ‖a‖ ^ 2 - sphere3Height a q ^ 2 at hXnorm
  rw [ha_norm, one_pow] at hXnorm
  have hξs : 1 - sphere3Height a q ^ 2 = (2 - s) * s := by simp only [s]; ring
  rw [hXnorm, hξs]
  change -s⁻¹ * (-s⁻¹ * ((2 - s) * s)) = 2 * s⁻¹ - 1
  linear_combination (2 * s⁻¹ - s * s⁻¹ - 1) * mul_inv_cancel₀ hs_ne

private theorem curvatureTensor_rescale_sphere3_eq_zero_at
    {a : EuclideanSpace ℝ (Fin 4)} (ha_norm : ‖a‖ = 1)
    {φ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ z, 0 < f z)
    (hf_exp : ∀ z, f z = Real.exp (2 * φ z))
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hsq : 0 < 1 + sphere3Height a q)
    (hdq : ∀ v : TangentSpace (𝓡 3) q,
      mvfderiv (𝓡 3) φ q v =
        -(1 + sphere3Height a q)⁻¹ *
          inner ℝ (Manifold.mgradient (𝓡 3) (sphere3Height a) q) v)
    (hgradq : metricGrad roundSphere3Metric φ =ᶠ[𝓝 q]
      fun z ↦ -(1 + sphere3Height a z)⁻¹ • Manifold.mgradient (𝓡 3) (sphere3Height a) z) :
    (rescale roundSphere3Metric f hf hf_pos).leviCivitaConnection.curvatureTensor q = 0 := by
  refine curvatureTensor_eq_zero_of_apply (rescale roundSphere3Metric f hf hf_pos) q fun u v w ↦ ?_
  rw [curvatureTensor_rescale roundSphere3Metric hf hf_pos hf_exp q u v w,
    curvatureTensor_roundSphere3Metric q u v w,
    metricHessian_sphere3_at hφ hsq hdq hgradq u w,
    metricHessian_sphere3_at hφ hsq hdq hgradq v w,
    cov_metricGrad_sphere3_at hφ hsq hdq hgradq v,
    cov_metricGrad_sphere3_at hφ hsq hdq hgradq u,
    metricGradNormSq_sphere3_at ha_norm hsq hgradq.self_of_nhds]
  exact sphere_conformal_curvature_cancel (roundSphere3Metric q u w) (roundSphere3Metric q v w)
    (mvfderiv (𝓡 3) φ q u) (mvfderiv (𝓡 3) φ q v) (mvfderiv (𝓡 3) φ q w)
    (1 + sphere3Height a q)⁻¹ u v (metricGrad roundSphere3Metric φ q)

private theorem isLocallyConformallyFlat_roundSphere3Metric :
    IsLocallyConformallyFlat roundSphere3Metric := by
  rw [isLocallyConformallyFlat_iff]
  intro p
  let a : EuclideanSpace ℝ (Fin 4) := (p : EuclideanSpace ℝ (Fin 4))
  have ha_norm : ‖a‖ = 1 := norm_eq_of_mem_sphere p
  have ha_self : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha_norm, one_pow]
  let ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ :=
    fun q ↦ inner ℝ a (q : EuclideanSpace ℝ (Fin 4))
  have hξ_ω : ContMDiff (𝓡 3) 𝓘(ℝ) ω ξ :=
    (innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hξ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ξ := hξ_ω.of_le le_top
  let s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun q ↦ 1 + ξ q
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ s := contMDiff_const.add hξ
  let Uset : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {q | 0 < s q}
  have hUopen : IsOpen Uset := isOpen_lt continuous_const hs.continuous
  have hpU : p ∈ Uset := by change (0 : ℝ) < 1 + inner ℝ a a; rw [ha_self]; norm_num
  have hU : Uset ∈ 𝓝 p := hUopen.mem_nhds hpU
  have hUint : interior Uset ∈ 𝓝 p := by rwa [hUopen.interior_eq]
  obtain ⟨β, hβ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓡 3) hUint).mem_iff.mp hUint
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ :=
    fun q ↦ -(β q * Real.log (s q))
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ := by
    refine ContMDiff.neg <| contMDiff_of_tsupport fun q hq ↦ ?_
    have hqU : q ∈ Uset := interior_subset (hβ (tsupport_mul_subset_left hq))
    exact β.contMDiffAt.mul ((hs q).log (ne_of_gt hqU))
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun q ↦ Real.exp (2 * φ q)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f := Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφ)
  have hf_pos (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : 0 < f q := Real.exp_pos _
  refine ⟨f, hf, hf_pos, ?_⟩
  let φ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun q ↦ -Real.log (s q)
  have hφ_eq : φ =ᶠ[𝓝 p] φ₀ := by
    filter_upwards [β.eventuallyEq_one] with q hβq
    simp [φ, φ₀, hβq]
  let X := Manifold.mgradient (𝓡 3) ξ
  have hdφ_near : ∀ᶠ q in 𝓝 p, 0 < s q ∧
      ∀ v : TangentSpace (𝓡 3) q, mvfderiv (𝓡 3) φ q v = -(s q)⁻¹ * inner ℝ (X q) v := by
    filter_upwards [hU, eventually_eventually_nhds.mpr hφ_eq] with q hsq hφq
    refine ⟨hsq, fun v ↦ ?_⟩
    rw [Filter.EventuallyEq.mvfderiv_eq hφq]
    have hlog : DifferentiableAt ℝ (fun t : ℝ ↦ -Real.log t) (s q) :=
      (Real.differentiableAt_log hsq.ne').neg
    have hd : deriv (fun t : ℝ ↦ -Real.log t) (s q) = -(s q)⁻¹ :=
      ((Real.hasDerivAt_log hsq.ne').neg).deriv
    have hcomp := TauCeti.mvfderiv_scalar_comp (I := 𝓡 3) (g := s)
      (φ := fun t : ℝ ↦ -Real.log t) ((hs q).mdifferentiableAt (by simp)) hlog
    have hds : mvfderiv (𝓡 3) s q v = inner ℝ (X q) v := by
      change mvfderiv (𝓡 3) (fun z ↦ 1 + ξ z) q v = inner ℝ (X q) v
      rw [mvfderiv_fun_add mdifferentiableAt_const ((hξ q).mdifferentiableAt (by simp)),
        mvfderiv_const, zero_add, Manifold.inner_mgradient]
    simpa only [Function.comp_def, hd, smul_apply, smul_eq_mul, hds] using
      congrArg (fun L ↦ L v) hcomp
  have hgrad_near : metricGrad roundSphere3Metric φ =ᶠ[𝓝 p] fun q ↦ -(s q)⁻¹ • X q := by
    filter_upwards [hdφ_near] with q ⟨_, hdq⟩
    refine sub_eq_zero.mp ((roundSphere3Metric.nondegenerate q).1 _ fun v ↦ ?_)
    change roundSphere3Metric q (metricGrad roundSphere3Metric φ q - -(s q)⁻¹ • X q) v = 0
    rw [map_sub, sub_apply, sub_eq_zero, apply_metricGrad_left, hdq v,
      roundSphere3Metric_eq_inner, real_inner_smul_left]
  filter_upwards [eventually_eventually_nhds.mpr hgrad_near, hdφ_near] with q hgradq ⟨hsq, hdq⟩
  exact curvatureTensor_rescale_sphere3_eq_zero_at ha_norm hφ hf hf_pos (fun _ ↦ rfl)
    hsq hdq hgradq

/-- **Compact, geodesically complete Riemannian round 3-sphere counterexample**: on the unit
3-sphere `S³ ⊂ ℝ⁴` (`n = 3`, index `q = 0`), the canonical round metric `roundSphere3Metric` is
locally conformally flat, generalized Ricci recurrent `(GR)_3`, Einstein with constant `2`, and of
constant sectional curvature `1`, with positive-definite signature `(3, 0)` everywhere, so it is
neither a locally de Sitter spacetime nor a locally anti-de Sitter spacetime. -/
theorem exists_roundSphere3_conformallyFlat_generalizedRicciRecurrent_not_deSitter :
    ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        IsGeodesicallyCompleteAt (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) p) ∧
      3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      ∃ g : ContMDiffNondegenerateMetric (I := 𝓡 3)
          (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        g = roundSphere3Metric ∧
          IsLocallyConformallyFlat g ∧
          IsGeneralizedRicciRecurrent g ∧
          IsEinsteinWith g 2 ∧
          HasConstantSectionalCurvature g 1 ∧
          (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, g.signature p = (3, 0)) ∧
          (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
            (g.signature p).2 = 0 ∧ (g.signature p).1 = 3) ∧
          ∀ m : ℕ, ¬ IsLocallyDeSitterSpacetime m g ∧ ¬ IsLocallyAntiDeSitterSpacetime m g := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have hconn : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace (isConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one)
  have hcomp : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hdim3 : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [finrank_euclideanSpace]
  have hsec1 : HasConstantSectionalCurvature roundSphere3Metric 1 :=
    (hasConstantSectionalCurvature_iff_curvatureTensor_eq roundSphere3Metric 1).mpr
      fun p w u v ↦ by rw [curvatureTensor_roundSphere3Metric, one_smul]
  have heinst2 : IsEinsteinWith roundSphere3Metric 2 := by
    have h := isEinsteinWith_of_hasConstantSectionalCurvature hsec1
    have hdim : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) * 1 = 2 := by
      norm_num [finrank_euclideanSpace]
    rwa [hdim] at h
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
  let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 1
  let p0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨e0, by simp [e0]⟩
  let _ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨p0⟩
  let hfun : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ :=
    fun q ↦ EuclideanSpace.proj 1 (q : EuclideanSpace ℝ (Fin 4))
  have hhfun : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ hfun :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contMDiff.comp
      (contMDiff_coe_sphere (n := 3))).of_le le_top
  let A := diffOneForm hfun hhfun
  have hA_ne : A ≠ 0 := by
    intro hA0
    have he1_ortho : e1 ∈ (ℝ ∙ (p0 : EuclideanSpace ℝ (Fin 4)))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply]
      simp [p0, e0, e1]
    let v0 : TangentSpace (𝓡 3) p0 :=
      (TauCeti.sphereTangentEquiv (n := 3) p0).symm ⟨e1, he1_ortho⟩
    have hv := DFunLike.congr_fun (DFunLike.congr_fun hA0 p0) v0
    simp only [A, diffOneForm_apply, ContMDiffSection.coe_zero, Pi.zero_apply, zero_apply] at hv
    have hcoe_mdiff : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p0 :=
      (contMDiff_coe_sphere (n := 3) (m := 1) p0).mdifferentiableAt one_ne_zero
    have hmv : mvfderiv (𝓡 3) hfun p0 v0 =
        EuclideanSpace.proj 1 (mvfderiv (𝓡 3) Subtype.val p0 v0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).mvfderiv_comp_apply hcoe_mdiff v0
    have htan : mvfderiv (𝓡 3) Subtype.val p0 v0 = e1 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hmv, htan] at hv
    simp [e1] at hv
  have hgr : IsGeneralizedRicciRecurrent roundSphere3Metric :=
    (isGeneralizedRicciRecurrent_iff roundSphere3Metric).mpr
      ⟨A, -(2 : ℝ) • A,
        isGeneralizedRicciRecurrentWith_of_isEinsteinWith (by omega) heinst2 two_ne_zero hA_ne⟩
  have hsig (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      roundSphere3Metric.signature p = (3, 0) := by
    let B := (roundSphere3Metric p).toBilinForm
    have hneg0 : _root_.sigNeg B.toQuadraticMap = 0 := by
      refine (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero B.toQuadraticMap).mp fun v ↦ ?_
      change 0 ≤ roundSphere3Metric p v v
      rw [roundSphere3Metric_eq_inner]
      exact real_inner_self_nonneg
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap
      ((roundSphere3Metric.nondegenerate p).toQuadraticMap
        (LinearMap.BilinForm.isSymm_iff_flip.mp (roundSphere3Metric.symm p)))
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace, Fintype.card_fin,
      hneg0, add_zero] at hsum
    ext
    · rw [ContMDiffNondegenerateMetric.signature_fst]; exact hsum
    · rw [ContMDiffNondegenerateMetric.signature_snd]; exact hneg0
  have hsig_parts (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      (roundSphere3Metric.signature p).2 = 0 ∧ (roundSphere3Metric.signature p).1 = 3 := by
    rw [hsig p]; exact ⟨rfl, rfl⟩
  have hnot_lor (m : ℕ) : ¬ IsLorentzianMetric m roundSphere3Metric := by
    intro hlor
    have hp0 := (isLorentzianMetric_iff m roundSphere3Metric).mp hlor p0
    rw [hsig p0] at hp0
    exact zero_ne_one (congrArg Prod.snd hp0)
  refine ⟨hconn, hcomp, isGeodesicallyCompleteAt_roundSphere3, hdim3, roundSphere3Metric, rfl,
    isLocallyConformallyFlat_roundSphere3Metric, hgr, heinst2, hsec1, hsig, hsig_parts, fun m ↦
      ⟨fun h ↦ hnot_lor m ((isLocallyDeSitterSpacetime_iff _ _).mp h).1,
        fun h ↦ hnot_lor m ((isLocallyAntiDeSitterSpacetime_iff _ _).mp h).1⟩⟩

end RoundSphere3

/-! ### 2. Constant Bilinear Sections and Diagonal Pseudo-Euclidean Metrics -/

section DiagonalPseudoEuclidean

private def constBilinSection {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n));
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      fun x : EuclideanSpace ℝ (Fin n) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ⟯ :=
  ⟨fun _ ↦ B, by
    refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
      (F₁ := EuclideanSpace ℝ (Fin n)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (F₂ := EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (W := fun x ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ)
      (c := fun _ ↦ B) fun a x _ hx₂ ↦ ?_
    ext u v
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      TangentBundle.symmL_model_space]
    let L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ := B u
    change ((trivializationAt (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y →L[ℝ] ℝ) a).continuousLinearMapAt
      ℝ x L) v = _
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
    dsimp only; rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
    rfl⟩

@[simp]
private theorem constBilinSection_apply {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    constBilinSection B x u v = B u v := rfl

private def diagBilinCLM {n : ℕ} (ε : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ i : Fin n, ε i •
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

@[simp]
private theorem diagBilinCLM_apply {n : ℕ} (ε : Fin n → ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    diagBilinCLM ε u v = ∑ i : Fin n, ε i * (u i * v i) := by
  simp [diagBilinCLM, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.proj]

private theorem diagBilinCLM_isSymm {n : ℕ} (ε : Fin n → ℝ) :
    (diagBilinCLM ε).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    change diagBilinCLM ε u v = diagBilinCLM ε v u
    simp only [diagBilinCLM_apply, mul_comm (u _)]⟩

private theorem diagBilinCLM_nondegenerate {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ i, ε i ^ 2 = 1) :
    (diagBilinCLM ε).toBilinForm.Nondegenerate := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hsep : ∀ u : EuclideanSpace ℝ (Fin n),
      (∀ v, (diagBilinCLM ε).toBilinForm u v = 0) → u = 0 := by
    intro u hu; ext i
    have hi : ∑ j : Fin n, ε j * (u j * b i j) = 0 := by
      simpa [ContinuousLinearMap.toBilinForm_apply, diagBilinCLM_apply] using hu (b i)
    simp only [b, EuclideanSpace.basisFun_apply, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
    have hεi : ε i ≠ 0 := fun h0 ↦ by
      have h1 := hε i; rw [h0, zero_pow two_ne_zero] at h1; norm_num at h1
    exact (mul_eq_zero.mp hi).resolve_left hεi
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [(diagBilinCLM_isSymm ε).eq]; exact hv u⟩

private def diagMetric {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ i, ε i ^ 2 = 1) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := EuclideanSpace ℝ (Fin n)) where
  toContMDiffSection := constBilinSection (diagBilinCLM ε)
  symm _ := diagBilinCLM_isSymm ε
  nondegenerate _ := diagBilinCLM_nondegenerate hε

@[simp]
private theorem diagMetric_apply {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin n)) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    diagMetric ε hε x u v = diagBilinCLM ε u v := rfl

private theorem isLeviCivitaConnection_diagMetric {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ i, ε i ^ 2 = 1) :
    (diagMetric ε hε).IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))) := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n))
  refine ⟨?_, torsion_leviCivitaConnection_eq_zero _⟩
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro x Y Z hY hZ v
  have hfY : DifferentiableAt ℝ Y x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
  have hfZ : DifferentiableAt ℝ Z x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
  have hd := ((diagBilinCLM ε).isBoundedBilinearMap.hasFDerivAt (p := (Y x, Z x))).comp x
    (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
  have hY' := leviCivitaConnection_eq_fderiv_model_space (x := x) hfY v
  have hZ' := leviCivitaConnection_eq_fderiv_model_space (x := x) hfZ v
  have hfun : (fun y ↦ diagMetric ε hε y (Y y) (Z y)) =
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        diagBilinCLM ε p.1 p.2) ∘ fun y ↦ (Y y, Z y) := rfl
  rw [mvfderiv_eq_fderiv, hfun, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    IsBoundedBilinearMap.deriv_apply]
  change diagBilinCLM ε (Y x) (fderiv ℝ Z x v) + diagBilinCLM ε (fderiv ℝ Y x v) (Z x) =
    diagBilinCLM ε (cov0 Y x v) (Z x) + diagBilinCLM ε (Y x) (cov0 Z x v)
  change cov0 Y x v = fderiv ℝ Y x v at hY'
  change cov0 Z x v = fderiv ℝ Z x v at hZ'
  rw [hY', hZ', add_comm]

private theorem leviCivitaConnection_diagMetric_eq_fderiv {n : ℕ} (ε : Fin n → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1)
    {Y : Π y : EuclideanSpace ℝ (Fin n), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y}
    {x : EuclideanSpace ℝ (Fin n)} (hY : DifferentiableAt ℝ Y x)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    (diagMetric ε hε).leviCivitaConnection Y x v = fderiv ℝ Y x v := by
  have hY' : MDiffAt (T% Y) x := mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hY
  have h1 := (diagMetric ε hε).isLeviCivitaConnection_leviCivitaConnection.uniqueness
    (isLeviCivitaConnection_diagMetric ε hε) hY' v
  exact h1.trans (leviCivitaConnection_eq_fderiv_model_space (x := x) hY v)

private theorem curvatureTensor_diagMetric_eq_zero {n : ℕ} (ε : Fin n → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (x : EuclideanSpace ℝ (Fin n)) :
    (diagMetric ε hε).leviCivitaConnection.curvatureTensor x = 0 := by
  have hLC := isLeviCivitaConnection_diagMetric ε hε
  exact (CovariantDerivative.curvatureTensor_congr
    (cov := (diagMetric ε hε).leviCivitaConnection)
    (fun σ hσ y ↦ ContinuousLinearMap.ext fun v ↦
      (diagMetric ε hε).isLeviCivitaConnection_leviCivitaConnection.uniqueness hLC
        (hσ.mdifferentiable (by simp) y) v) x).trans
    (curvatureTensor_leviCivitaConnection_model_space x)

end DiagonalPseudoEuclidean

/-! ### 3. Four-Dimensional Locally de Sitter and Locally anti-de Sitter `(GR)_4` Spacetimes -/

section PlanarSpacetimes

private def coord0Bilin4 (s : ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  s • (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).smulRight
    (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)

@[simp]
private theorem coord0Bilin4_apply (s : ℝ) (u v : EuclideanSpace ℝ (Fin 4)) :
    coord0Bilin4 s u v = s * (u 0 * v 0) := by
  simp [coord0Bilin4, smul_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj]

/-- The flat metric `(e^{2 y₀} ε₀ dy₀²) + ε₁ dy₁² + ε₂ dy₂² + ε₃ dy₃²` on `ℝ⁴`, obtained by
pulling back `diagMetric ε` along `(y₀, y₁, y₂, y₃) ↦ (e^{y₀}, y₁, y₂, y₃)`. -/
private def pulledBackFlatMetric4 (ε : Fin 4 → ℝ) (hε : ∀ i, ε i ^ 2 = 1) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)) where
  toContMDiffSection :=
    let w : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ Real.exp (2 * EuclideanSpace.proj 0 y) - 1
    have hw : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ w :=
      (Real.contDiff_exp.comp_contMDiff
        (contMDiff_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contMDiff))).sub contMDiff_const
    let wSec : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4));
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ,
        fun x : EuclideanSpace ℝ (Fin 4) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ]
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ⟯ :=
      ⟨fun y ↦ w y • constBilinSection (coord0Bilin4 (ε 0)) y,
        hw.smul_section (constBilinSection (coord0Bilin4 (ε 0))).contMDiff⟩
    wSec + constBilinSection (diagBilinCLM ε)
  symm y := ⟨fun u v ↦ by
    let u' : EuclideanSpace ℝ (Fin 4) := u
    let v' : EuclideanSpace ℝ (Fin 4) := v
    change (Real.exp (2 * y 0) - 1) * (ε 0 * (u' 0 * v' 0)) + diagBilinCLM ε u' v' =
      (Real.exp (2 * y 0) - 1) * (ε 0 * (v' 0 * u' 0)) + diagBilinCLM ε v' u'
    have hsymm : diagBilinCLM ε u' v' = diagBilinCLM ε v' u' := (diagBilinCLM_isSymm ε).eq u' v'
    rw [hsymm, mul_comm (u' 0) (v' 0)]⟩
  nondegenerate y := by
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    have hεi (i : Fin 4) : ε i ≠ 0 := fun h0 ↦ by
      have h1 := hε i; rw [h0, zero_pow two_ne_zero] at h1; norm_num at h1
    have hsep : ∀ u : EuclideanSpace ℝ (Fin 4),
        (∀ v : EuclideanSpace ℝ (Fin 4),
          (Real.exp (2 * y 0) - 1) * (ε 0 * (u 0 * v 0)) + diagBilinCLM ε u v = 0) →
          u = 0 := by
      intro u hu; ext i
      have hi := hu (b i)
      fin_cases i
      · simp only [b, Fin.sum_univ_four, diagBilinCLM_apply, EuclideanSpace.basisFun_apply,
          PiLp.single_apply, Fin.isValue] at hi
        norm_num at hi
        have hi' : Real.exp (2 * y 0) * ε 0 * u 0 = 0 := by linarith
        exact (mul_eq_zero.mp hi').resolve_left
          (mul_ne_zero (Real.exp_pos _).ne' (hεi 0))
      · simp only [b, Fin.sum_univ_four, diagBilinCLM_apply, EuclideanSpace.basisFun_apply,
          PiLp.single_apply, Fin.isValue] at hi
        norm_num at hi
        exact hi.resolve_left (hεi 1)
      · simp only [b, Fin.sum_univ_four, diagBilinCLM_apply, EuclideanSpace.basisFun_apply,
          PiLp.single_apply, Fin.isValue] at hi
        norm_num at hi
        exact hi.resolve_left (hεi 2)
      · simp only [b, Fin.sum_univ_four, diagBilinCLM_apply, EuclideanSpace.basisFun_apply,
          PiLp.single_apply, Fin.isValue] at hi
        norm_num at hi
        exact hi.resolve_left (hεi 3)
    refine ⟨hsep, fun v hv ↦ hsep v fun u ↦ ?_⟩
    let u' : EuclideanSpace ℝ (Fin 4) := u
    let v' : EuclideanSpace ℝ (Fin 4) := v
    have hvu := hv u'
    change (Real.exp (2 * y 0) - 1) * (ε 0 * (u' 0 * v' 0)) + diagBilinCLM ε u' v' = 0 at hvu
    have hsymm : diagBilinCLM ε u' v' = diagBilinCLM ε v' u' := (diagBilinCLM_isSymm ε).eq u' v'
    rw [hsymm, mul_comm (u' 0) (v' 0)] at hvu
    exact hvu

private theorem pulledBackFlatMetric4_apply (ε : Fin 4 → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (y : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y) :
    let u' : EuclideanSpace ℝ (Fin 4) := u
    let v' : EuclideanSpace ℝ (Fin 4) := v
    pulledBackFlatMetric4 ε hε y u v =
      Real.exp (2 * y 0) * ε 0 * u' 0 * v' 0 + ε 1 * u' 1 * v' 1 +
        ε 2 * u' 2 * v' 2 + ε 3 * u' 3 * v' 3 := by
  intro u' v'
  change (Real.exp (2 * y 0) - 1) * (ε 0 * (u' 0 * v' 0)) + diagBilinCLM ε u' v' = _
  rw [diagBilinCLM_apply, Fin.sum_univ_four]
  ring

private def planarFrame0 :
    Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
  fun y ↦ Real.exp (-EuclideanSpace.proj 0 y) • EuclideanSpace.basisFun (Fin 4) ℝ 0

private def planarFrameConst (i : Fin 4) :
    Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
  fun _ ↦ EuclideanSpace.basisFun (Fin 4) ℝ i

private def planarFrame (i : Fin 4) :
    Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
  if i = 0 then planarFrame0 else planarFrameConst i

private theorem contMDiff_planarFrame (i : Fin 4) : CMDiff ∞ (T% (planarFrame i)) := by
  fin_cases i <;> rw [contMDiff_vectorSpace_iff_contDiff]
  · change ContDiff ℝ ∞ planarFrame0
    exact (Real.contDiff_exp.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.neg).smul contDiff_const
  all_goals exact contDiff_const

private theorem pulledBackFlatMetric4_planarFrame (ε : Fin 4 → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (i j : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) :
    pulledBackFlatMetric4 ε hε y (planarFrame i y) (planarFrame j y) =
      if i = j then ε i else 0 := by
  rw [pulledBackFlatMetric4_apply]
  have hexp : Real.exp (2 * y 0) * Real.exp (-y 0) * Real.exp (-y 0) = 1 := by
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    have h0 : 2 * y 0 + (-y 0 + -y 0) = 0 := by ring
    rw [h0, Real.exp_zero]
  fin_cases i <;> fin_cases j
  · change Real.exp (2 * y 0) * ε 0 * (Real.exp (-y 0) * (EuclideanSpace.basisFun (Fin 4) ℝ 0) 0) *
          (Real.exp (-y 0) * (EuclideanSpace.basisFun (Fin 4) ℝ 0) 0) +
        ε 1 * (Real.exp (-y 0) * (EuclideanSpace.basisFun (Fin 4) ℝ 0) 1) *
          (Real.exp (-y 0) * (EuclideanSpace.basisFun (Fin 4) ℝ 0) 1) +
        ε 2 * (Real.exp (-y 0) * (EuclideanSpace.basisFun (Fin 4) ℝ 0) 2) *
          (Real.exp (-y 0) * (EuclideanSpace.basisFun (Fin 4) ℝ 0) 2) +
        ε 3 * (Real.exp (-y 0) * (EuclideanSpace.basisFun (Fin 4) ℝ 0) 3) *
          (Real.exp (-y 0) * (EuclideanSpace.basisFun (Fin 4) ℝ 0) 3) =
      if (0 : Fin 4) = 0 then ε 0 else 0
    simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, mul_one, mul_zero, add_zero]
    linear_combination ε 0 * hexp
  all_goals
    simp [planarFrame, planarFrame0, planarFrameConst, EuclideanSpace.proj,
      EuclideanSpace.basisFun_apply]

private theorem mlieBracket_planarFrame (i j : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (planarFrame i) (planarFrame j) y = 0 := by
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ
  have hf0 (k : Fin 4) (hk0 : k ≠ 0) : fderiv ℝ planarFrame0 y (e k) = 0 := by
    let p0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
    let g_exp : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ Real.exp (-t) • e 0
    have hg_exp : HasDerivAt g_exp ((-Real.exp (-p0 y)) • e 0) (p0 y) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-p0 y) * -1) (p0 y) :=
        (Real.hasDerivAt_exp (-p0 y)).comp (p0 y) (hasDerivAt_id (p0 y)).neg
      convert h1.smul_const (e 0) using 1
      simp [neg_smul]
    have hh : HasFDerivAt planarFrame0
        ((ContinuousLinearMap.toSpanSingleton ℝ ((-Real.exp (-p0 y)) • e 0)).comp p0) y :=
      hg_exp.hasFDerivAt.comp y p0.hasFDerivAt
    rw [hh.fderiv, ContinuousLinearMap.comp_apply]
    have hk : p0 (e k) = 0 := by
      simp [p0, e, EuclideanSpace.proj, EuclideanSpace.basisFun_apply, hk0.symm]
    rw [hk, map_zero]
  fin_cases i <;> fin_cases j
  · exact congrFun mlieBracket_self y
  · change mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) planarFrame0 (fun _ ↦ e 1) y = 0
    rw [mlieBracket_const_right_model_space, hf0 1 (by decide), neg_zero]; rfl
  · change mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) planarFrame0 (fun _ ↦ e 2) y = 0
    rw [mlieBracket_const_right_model_space, hf0 2 (by decide), neg_zero]; rfl
  · change mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) planarFrame0 (fun _ ↦ e 3) y = 0
    rw [mlieBracket_const_right_model_space, hf0 3 (by decide), neg_zero]; rfl
  · change mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun _ ↦ e 1) planarFrame0 y = 0
    rw [mlieBracket_const_left_model_space, hf0 1 (by decide)]; rfl
  · exact congrFun mlieBracket_self y
  · exact mlieBracket_const_model_space _ _ _
  · exact mlieBracket_const_model_space _ _ _
  · change mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun _ ↦ e 2) planarFrame0 y = 0
    rw [mlieBracket_const_left_model_space, hf0 2 (by decide)]; rfl
  · exact mlieBracket_const_model_space _ _ _
  · exact congrFun mlieBracket_self y
  · exact mlieBracket_const_model_space _ _ _
  · change mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun _ ↦ e 3) planarFrame0 y = 0
    rw [mlieBracket_const_left_model_space, hf0 3 (by decide)]; rfl
  · exact mlieBracket_const_model_space _ _ _
  · exact mlieBracket_const_model_space _ _ _
  · exact congrFun mlieBracket_self y

private theorem planarFrame_span (y : EuclideanSpace ℝ (Fin 4))
    (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y) :
    let w' : EuclideanSpace ℝ (Fin 4) := w
    w = (Real.exp (y 0) * w' 0) • planarFrame 0 y + w' 1 • planarFrame 1 y +
        w' 2 • planarFrame 2 y + w' 3 • planarFrame 3 y := by
  intro w'
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ
  change w' =
    (Real.exp (y 0) * w' 0) • (Real.exp (-EuclideanSpace.proj 0 y) • e 0) +
      w' 1 • e 1 + w' 2 • e 2 + w' 3 • e 3
  ext k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, EuclideanSpace.proj, PiLp.proj_apply]
  have hexp : Real.exp (y 0) * w' 0 * Real.exp (-y 0) = w' 0 := by
    calc Real.exp (y 0) * w' 0 * Real.exp (-y 0)
        = (Real.exp (y 0) * Real.exp (-y 0)) * w' 0 := by ring
      _ = w' 0 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  fin_cases k
  · simpa using hexp.symm
  · simp
  · simp
  · simp

private theorem leviCivitaConnection_planarFrame (ε : Fin 4 → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (j : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) :
    (pulledBackFlatMetric4 ε hε).leviCivitaConnection (planarFrame j) y = 0 := by
  let η := pulledBackFlatMetric4 ε hε
  have hbasis (i : Fin 4) : η.leviCivitaConnection (planarFrame j) y (planarFrame i y) = 0 := by
    refine (η.nondegenerate y).1 _ fun w ↦ ?_
    have hk (k : Fin 4) :
        η y (η.leviCivitaConnection (planarFrame j) y (planarFrame i y)) (planarFrame k y) = 0 := by
      have h2 := η.two_apply_leviCivitaConnection_eq_koszul
        ((contMDiff_planarFrame i y).mdifferentiableAt (by simp))
        ((contMDiff_planarFrame j y).mdifferentiableAt (by simp))
        ((contMDiff_planarFrame k y).mdifferentiableAt (by simp))
      have hpair (a b : Fin 4) : (fun z ↦ η z (planarFrame a z) (planarFrame b z)) =
          fun _ ↦ if a = b then ε a else 0 := funext (pulledBackFlatMetric4_planarFrame ε hε a b)
      rw [ContMDiffNondegenerateMetric.koszul_apply, hpair, hpair, hpair,
        mvfderiv_const, mvfderiv_const, mvfderiv_const, mlieBracket_planarFrame,
        mlieBracket_planarFrame, mlieBracket_planarFrame] at h2
      simp only [zero_apply, map_zero] at h2
      linarith
    change η y (η.leviCivitaConnection (planarFrame j) y (planarFrame i y)) w = 0
    rw [planarFrame_span y w]
    simp [map_add, map_smul, hk]
  ext v
  change η.leviCivitaConnection (planarFrame j) y v = 0
  rw [planarFrame_span y v]
  simp [map_add, map_smul, hbasis]

private theorem curvatureTensor_pulledBackFlatMetric4 (ε : Fin 4 → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (y : EuclideanSpace ℝ (Fin 4)) :
    (pulledBackFlatMetric4 ε hε).leviCivitaConnection.curvatureTensor y = 0 := by
  let η := pulledBackFlatMetric4 ε hε
  ext u v w
  let u' : EuclideanSpace ℝ (Fin 4) := u
  let v' : EuclideanSpace ℝ (Fin 4) := v
  let w' : EuclideanSpace ℝ (Fin 4) := w
  let cX (k : Fin 4) : ℝ := if k = 0 then Real.exp (y 0) * u' 0 else u' k
  let cY (k : Fin 4) : ℝ := if k = 0 then Real.exp (y 0) * v' 0 else v' k
  let cZ (k : Fin 4) : ℝ := if k = 0 then Real.exp (y 0) * w' 0 else w' k
  have hu : u = ∑ k : Fin 4, cX k • planarFrame k y := by
    rw [Fin.sum_univ_four]; simpa [cX, u'] using planarFrame_span y u
  have hv : v = ∑ k : Fin 4, cY k • planarFrame k y := by
    rw [Fin.sum_univ_four]; simpa [cY, v'] using planarFrame_span y v
  have hw : w = ∑ k : Fin 4, cZ k • planarFrame k y := by
    rw [Fin.sum_univ_four]; simpa [cZ, w'] using planarFrame_span y w
  have hEijk (i j k : Fin 4) :
      η.leviCivitaConnection.curvatureTensor y (planarFrame i y) (planarFrame j y)
        (planarFrame k y) = 0 := by
    rw [η.leviCivitaConnection.curvatureTensor_apply y (contMDiff_planarFrame i)
      (contMDiff_planarFrame j) (contMDiff_planarFrame k), curvatureOperator_apply]
    have h0 : (fun z : EuclideanSpace ℝ (Fin 4) ↦
        η.leviCivitaConnection (planarFrame k) z (planarFrame j z)) = 0 :=
      funext fun z ↦ by simp [η, leviCivitaConnection_planarFrame]
    have h1 : (fun z : EuclideanSpace ℝ (Fin 4) ↦
        η.leviCivitaConnection (planarFrame k) z (planarFrame i z)) = 0 :=
      funext fun z ↦ by simp [η, leviCivitaConnection_planarFrame]
    rw [h0, h1, η.leviCivitaConnection.zero, mlieBracket_planarFrame i j y]
    simp
  change η.leviCivitaConnection.curvatureTensor y u v w = 0
  rw [hu, hv, hw]
  simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hEijk]

private lemma planar_conformal_curvature_cancel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (guw gvw du dv dw ε0 fy : ℝ) (u v G : V) :
    (0 : V) +
        (du * dw) • v -
        (dv * dw) • u +
        guw • (dv • G) -
        gvw • (du • G) +
        (dv * dw) • u -
        (du * dw) • v +
        (du * gvw - dv * guw) • G -
        (ε0 * fy) • (gvw • u - guw • v) =
      (-ε0) • ((fy * gvw) • u - (fy * guw) • v) := by
  module

private theorem exists_planar4_metric_of_signs
    (ε : Fin 4 → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hsig_pos : ∃ p : Fin 3 → Fin 4, Function.Injective p ∧ ∀ j, 0 < ε (p j))
    (hsig_neg : ∃ i₀ : Fin 4, ε i₀ < 0) :
    ∃ g : ContMDiffNondegenerateMetric
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)),
      IsLocallyConformallyFlat g ∧
        IsGeneralizedRicciRecurrent g ∧
        IsLorentzianMetric 3 g ∧
        HasConstantSectionalCurvature g (-ε 0) ∧
        IsEinsteinWith g (3 * (-ε 0)) := by
  let η := pulledBackFlatMetric4 ε hε
  let p0 : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ EuclideanSpace.proj 0 y
  have hp0 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ p0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff (n := ∞)).contMDiff
  let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ -p0 y
  have hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ φ := hp0.neg
  let f : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ Real.exp (2 * φ y)
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ f :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφ)
  have hf_pos (y : EuclideanSpace ℝ (Fin 4)) : 0 < f y := Real.exp_pos _
  let g := rescale η f hf hf_pos
  have hcf : IsLocallyConformallyFlat g :=
    (isLocallyConformallyFlat_of_curvatureTensor_eq_zero η
      (curvatureTensor_pulledBackFlatMetric4 ε hε)).rescale hf hf_pos
  have hlor : IsLorentzianMetric 3 g := by
    rw [isLorentzianMetric_iff]
    intro y
    rw [signature_rescale]
    let B := (η y).toBilinForm
    obtain ⟨p, hp_inj, hp_pos⟩ := hsig_pos
    obtain ⟨i₀, hi₀_neg⟩ := hsig_neg
    have hpos : 3 ≤ _root_.sigPos B.toQuadraticMap := by
      let b3 : Fin 3 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y := fun j ↦ planarFrame (p j) y
      have horth : B.iIsOrtho b3 := LinearMap.BilinForm.iIsOrtho_def.mpr fun j k hjk ↦ by
        change η y (planarFrame (p j) y) (planarFrame (p k) y) = 0
        have hpjk : p j ≠ p k := fun h ↦ hjk (hp_inj h)
        simp [η, pulledBackFlatMetric4_planarFrame ε hε, hpjk]
      simpa using LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho B horth fun j ↦ by
        change 0 < η y (planarFrame (p j) y) (planarFrame (p j) y)
        simpa [η, pulledBackFlatMetric4_planarFrame ε hε] using hp_pos j
    have hneg : 1 ≤ _root_.sigNeg B.toQuadraticMap := by
      let b1 : Fin 1 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y := fun _ ↦ planarFrame i₀ y
      have horth : B.iIsOrtho b1 := LinearMap.BilinForm.iIsOrtho_def.mpr fun j k hjk ↦ by
        fin_cases j; fin_cases k; exact absurd rfl hjk
      simpa using LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho B horth fun _ ↦ by
        change η y (planarFrame i₀ y) (planarFrame i₀ y) < 0
        simpa [η, pulledBackFlatMetric4_planarFrame ε hε] using hi₀_neg
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap
      ((η.nondegenerate y).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (η.symm y)))
    have hfin : Module.finrank ℝ (TangentSpace (𝓡 4) y) = 4 := by
      rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace, Fintype.card_fin]
    change _root_.sigPos B.toQuadraticMap + _root_.sigNeg B.toQuadraticMap =
      Module.finrank ℝ (TangentSpace (𝓡 4) y) at hsum
    rw [hfin] at hsum
    have hpos_eq : _root_.sigPos B.toQuadraticMap = 3 := by omega
    have hneg_eq : _root_.sigNeg B.toQuadraticMap = 1 := by omega
    ext
    · rw [ContMDiffNondegenerateMetric.signature_fst]; exact hpos_eq
    · rw [ContMDiffNondegenerateMetric.signature_snd]; exact hneg_eq
  have hdp0 (y : EuclideanSpace ℝ (Fin 4))
      (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p0 y u =
        EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace y u) := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).fderiv]
    rfl
  have hdφ (y : EuclideanSpace ℝ (Fin 4))
      (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ y u =
        -EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace y u) := by
    change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun z ↦ -p0 z) y u = _
    rw [mvfderiv_fun_neg, neg_apply, hdp0 y u]
  let α : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ -ε 0 * Real.exp (-p0 y)
  have hα : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ α :=
    contMDiff_const.mul (Real.contDiff_exp.comp_contMDiff hp0.neg)
  have hgrad : metricGrad η φ = α • planarFrame 0 := by
    funext y
    refine sub_eq_zero.mp ((η.nondegenerate y).1 _ fun u ↦ ?_)
    let u' : EuclideanSpace ℝ (Fin 4) := u
    let v0 : EuclideanSpace ℝ (Fin 4) := planarFrame 0 y
    have hv0_eq : v0 = Real.exp (-y 0) • EuclideanSpace.basisFun (Fin 4) ℝ 0 := rfl
    change η y (metricGrad η φ y - α y • planarFrame 0 y) u = 0
    rw [map_sub, sub_apply, sub_eq_zero, apply_metricGrad_left, hdφ y u, map_smul, smul_apply,
      smul_eq_mul, pulledBackFlatMetric4_apply]
    change -(EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace y u)) =
      α y * (Real.exp (2 * y 0) * ε 0 * v0 0 * u' 0 + ε 1 * v0 1 * u' 1 +
        ε 2 * v0 2 * u' 2 + ε 3 * v0 3 * u' 3)
    have hF0 (k : Fin 4) : v0 k = if k = 0 then Real.exp (-y 0) else 0 := by
      rw [hv0_eq]
      fin_cases k <;> simp [EuclideanSpace.basisFun_apply]
    rw [hF0 0, hF0 1, hF0 2, hF0 3]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_mul, add_zero]
    have hε0 := hε 0
    have hexp : Real.exp (2 * y 0) * Real.exp (-p0 y) * Real.exp (-y 0) = 1 := by
      change Real.exp (2 * y 0) * Real.exp (-y 0) * Real.exp (-y 0) = 1
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
      have h0 : 2 * y 0 + (-y 0 + -y 0) = 0 := by ring
      rw [h0, Real.exp_zero]
    have hu0 : EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace y u) = u' 0 := rfl
    rw [hu0]
    calc -u' 0 = -(1 * (1 * u' 0)) := by ring
      _ = -(ε 0 ^ 2 * ((Real.exp (2 * y 0) * Real.exp (-p0 y) * Real.exp (-y 0)) * u' 0)) := by
        rw [hε0, hexp]
      _ = α y * (Real.exp (2 * y 0) * ε 0 * Real.exp (-y 0) * u' 0) := by simp only [α]; ring
  have hnorm (y : EuclideanSpace ℝ (Fin 4)) : metricGradNormSq η φ y = ε 0 * f y := by
    have hgrad_y : metricGrad η φ y = α y • planarFrame 0 y := congrFun hgrad y
    rw [metricGradNormSq_eq_apply, hgrad_y, map_smul, map_smul, smul_apply,
      smul_eq_mul, smul_eq_mul]
    have hE00 : η y (planarFrame 0 y) (planarFrame 0 y) = ε 0 := by
      simpa using pulledBackFlatMetric4_planarFrame ε hε 0 0 y
    rw [hE00]
    have hε0 := hε 0
    have hexp : Real.exp (-p0 y) * Real.exp (-p0 y) = f y := by
      rw [← Real.exp_add]
      congr 1; simp only [φ]; ring
    calc α y * (α y * ε 0)
        = (ε 0 ^ 2 * ε 0) * (Real.exp (-p0 y) * Real.exp (-p0 y)) := by simp only [α]; ring
      _ = ε 0 * f y := by rw [hε0, one_mul, hexp]
  have hcov_grad (y : EuclideanSpace ℝ (Fin 4))
      (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y) :
      η.leviCivitaConnection (metricGrad η φ) y u =
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ y u • metricGrad η φ y := by
    have hgrad_y : metricGrad η φ y = α y • planarFrame 0 y := congrFun hgrad y
    rw [hgrad_y, hgrad, η.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
      ((contMDiff_planarFrame 0 y).mdifferentiableAt (by simp))
      ((hα y).mdifferentiableAt (by simp))]
    have hdα : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) α y u =
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ y u * α y := by
      have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ -ε 0 * Real.exp (-t)) (p0 y) :=
        (Real.differentiable_exp.comp differentiable_id.neg).differentiableAt.const_mul (-ε 0)
      have hd : deriv (fun t : ℝ ↦ -ε 0 * Real.exp (-t)) (p0 y) = -α y := by
        have hh : HasDerivAt (fun t : ℝ ↦ -ε 0 * Real.exp (-t))
            (-ε 0 * (Real.exp (-p0 y) * -1)) (p0 y) :=
          ((Real.hasDerivAt_exp (-p0 y)).comp (p0 y) (hasDerivAt_id (p0 y)).neg).const_mul (-ε 0)
        rw [hh.deriv]; simp only [α]; ring
      have hcomp := TauCeti.mvfderiv_scalar_comp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (g := p0)
        (φ := fun t : ℝ ↦ -ε 0 * Real.exp (-t)) ((hp0 y).mdifferentiableAt (by simp)) hdiff
      have hval : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) α y u =
          -α y * EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace y u) := by
        simpa only [α, Function.comp_def, hd, smul_apply, smul_eq_mul, hdp0 y u] using
          congrArg (fun L ↦ L u) hcomp
      rw [hval, hdφ y u]; ring
    have hcov0 : η.leviCivitaConnection (planarFrame 0) y = 0 :=
      leviCivitaConnection_planarFrame ε hε 0 y
    rw [add_apply, hcov0, smul_zero, zero_apply, zero_add,
      ContinuousLinearMap.smulRight_apply, hdα, mul_smul]
  have hHess (y : EuclideanSpace ℝ (Fin 4))
      (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y) :
      metricHessian η φ y u v =
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ y u *
          mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ y v := by
    rw [metricHessian_def, hcov_grad y u, map_smul, smul_apply, smul_eq_mul, apply_metricGrad_left]
  have hsec : HasConstantSectionalCurvature g (-ε 0) := by
    rw [hasConstantSectionalCurvature_iff_curvatureTensor_eq]
    intro y u v w
    have hflat_y : η.leviCivitaConnection.curvatureTensor y = 0 :=
      curvatureTensor_pulledBackFlatMetric4 ε hε y
    rw [curvatureTensor_rescale η hf hf_pos (fun _ ↦ rfl) y u v w, hflat_y,
      LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
      hHess y u w, hHess y v w, hcov_grad y v, hcov_grad y u, hnorm y,
      rescale_apply, rescale_apply]
    exact planar_conformal_curvature_cancel (η y u w) (η y v w)
      (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ y u)
      (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ y v)
      (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ y w) (ε 0) (f y) u v (metricGrad η φ y)
  have heinst : IsEinsteinWith g (3 * (-ε 0)) := by
    have h := isEinsteinWith_of_hasConstantSectionalCurvature hsec
    have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) - 1 = 3 := by
      norm_num [finrank_euclideanSpace]
    rwa [hdim] at h
  let A := diffOneForm p0 hp0
  have hA_ne : A ≠ 0 := by
    intro hA0
    have hv := DFunLike.congr_fun (DFunLike.congr_fun hA0 0) (planarFrame 0 0)
    simp only [A, diffOneForm_apply, ContMDiffSection.coe_zero, Pi.zero_apply, zero_apply,
      hdp0] at hv
    rw [NormedSpace.fromTangentSpace_apply] at hv
    simp [planarFrame, planarFrame0, EuclideanSpace.proj] at hv
  have hε0_ne : ε 0 ≠ 0 := fun h0 ↦ by
    have h1 := hε 0; rw [h0, zero_pow two_ne_zero] at h1; norm_num at h1
  have hc_ne : 3 * (-ε 0) ≠ 0 := mul_ne_zero (by norm_num) (neg_ne_zero.mpr hε0_ne)
  have hdim1 : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [finrank_euclideanSpace]
  have hgr : IsGeneralizedRicciRecurrent g :=
    (isGeneralizedRicciRecurrent_iff g).mpr
      ⟨A, -(3 * (-ε 0)) • A,
        isGeneralizedRicciRecurrentWith_of_isEinsteinWith hdim1 heinst hc_ne hA_ne⟩
  exact ⟨g, hcf, hgr, hlor, hsec, heinst⟩

/-- **Four-dimensional locally de Sitter `(GR)_4` spacetime witness**: on the connected
4-dimensional smooth manifold `ℝ⁴` (`I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))`), there exists a smooth
Lorentzian metric `g` of signature `(3, 1)` that is simultaneously locally conformally flat,
generalized Ricci recurrent, Einstein with constant `3`, and a locally de Sitter spacetime of
constant sectional curvature `1`. -/
theorem exists_deSitter4_conformallyFlat_generalizedRicciRecurrent :
    ∃ g : ContMDiffNondegenerateMetric
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)),
      IsLocallyConformallyFlat g ∧
        IsGeneralizedRicciRecurrent g ∧
        IsLorentzianMetric 3 g ∧
        IsLocallyDeSitterSpacetime 3 g ∧
        IsEinsteinWith g 3 ∧
        HasConstantSectionalCurvature g 1 := by
  let ε : Fin 4 → ℝ := ![-1, 1, 1, 1]
  have hε : ∀ i, ε i ^ 2 = 1 := fun i ↦ by fin_cases i <;> norm_num [ε]
  have hpos : ∃ p : Fin 3 → Fin 4, Function.Injective p ∧ ∀ j, 0 < ε (p j) :=
    ⟨![1, 2, 3], fun j k hjk ↦ by fin_cases j <;> fin_cases k <;> simp_all,
      fun j ↦ by fin_cases j <;> norm_num [ε]⟩
  have hneg : ∃ i₀ : Fin 4, ε i₀ < 0 := ⟨0, by norm_num [ε]⟩
  obtain ⟨g, hcf, hgr, hlor, hsec, heinst⟩ := exists_planar4_metric_of_signs ε hε hpos hneg
  have hε0 : -ε 0 = 1 := by norm_num [ε]
  have h3ε0 : 3 * (-ε 0) = 3 := by norm_num [ε]
  rw [hε0] at hsec
  rw [h3ε0] at heinst
  exact ⟨g, hcf, hgr, hlor,
    (isLocallyDeSitterSpacetime_iff 3 g).mpr ⟨hlor, 1, zero_lt_one, hsec⟩, heinst, hsec⟩

/-- **Four-dimensional locally anti-de Sitter `(GR)_4` spacetime witness**: on the connected
4-dimensional smooth manifold `ℝ⁴` (`I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))`), there exists a smooth
Lorentzian metric `g` of signature `(3, 1)` that is simultaneously locally conformally flat,
generalized Ricci recurrent, Einstein with constant `-3`, and a locally anti-de Sitter spacetime of
constant sectional curvature `-1`. -/
theorem exists_antiDeSitter4_conformallyFlat_generalizedRicciRecurrent :
    ∃ g : ContMDiffNondegenerateMetric
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)),
      IsLocallyConformallyFlat g ∧
        IsGeneralizedRicciRecurrent g ∧
        IsLorentzianMetric 3 g ∧
        IsLocallyAntiDeSitterSpacetime 3 g ∧
        IsEinsteinWith g (-3) ∧
        HasConstantSectionalCurvature g (-1) := by
  let ε : Fin 4 → ℝ := ![1, 1, 1, -1]
  have hε : ∀ i, ε i ^ 2 = 1 := fun i ↦ by fin_cases i <;> norm_num [ε]
  have hpos : ∃ p : Fin 3 → Fin 4, Function.Injective p ∧ ∀ j, 0 < ε (p j) :=
    ⟨![0, 1, 2], fun j k hjk ↦ by fin_cases j <;> fin_cases k <;> simp_all,
      fun j ↦ by fin_cases j <;> norm_num [ε]⟩
  have hneg : ∃ i₀ : Fin 4, ε i₀ < 0 := ⟨3, by norm_num [ε]⟩
  obtain ⟨g, hcf, hgr, hlor, hsec, heinst⟩ := exists_planar4_metric_of_signs ε hε hpos hneg
  have hε0 : -ε 0 = -1 := by norm_num [ε]
  have h3ε0 : 3 * (-ε 0) = -3 := by norm_num [ε]
  rw [hε0] at hsec
  rw [h3ε0] at heinst
  exact ⟨g, hcf, hgr, hlor,
    (isLocallyAntiDeSitterSpacetime_iff 3 g).mpr ⟨hlor, -1, neg_one_lt_zero, hsec⟩, heinst, hsec⟩

end PlanarSpacetimes

/-! ### 4. Two-Dimensional Lorentzian Sharpness Witness (`n = 2`) -/

section Dim2Sharpness

/-- **Two-dimensional sharpness witness**: on `ℝ²` (`n = 2`), there exists a Lorentzian metric `g`
of signature `(1, 1)` that is locally conformally flat and generalized Ricci recurrent `(GR)_2`
yet not Einstein, establishing that the dimension hypothesis `n ≥ 3` is sharp. -/
theorem exists_dim2_conformallyFlat_generalizedRicciRecurrent_not_isEinstein :
    ∃ g : ContMDiffNondegenerateMetric
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)),
      IsLorentzianMetric 1 g ∧
        IsLocallyConformallyFlat g ∧
        IsGeneralizedRicciRecurrent g ∧
        ¬ IsEinstein g := by
  let ε : Fin 2 → ℝ := ![1, -1]
  have hε : ∀ i, ε i ^ 2 = 1 := fun i ↦ by fin_cases i <;> norm_num [ε]
  let η₂ := diagMetric ε hε
  let p0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ EuclideanSpace.proj 0 x
  have hp0 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ p0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ∞)).contMDiff
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * p0 x ^ 2
  have hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ φ := contMDiff_const.mul (hp0.pow 2)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (2 * φ x)
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ f :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφ)
  have hf_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < f x := Real.exp_pos _
  let g := rescale η₂ f hf hf_pos
  have hflat : ∀ x : EuclideanSpace ℝ (Fin 2), η₂.leviCivitaConnection.curvatureTensor x = 0 :=
    curvatureTensor_diagMetric_eq_zero ε hε
  have hcf : IsLocallyConformallyFlat g :=
    (isLocallyConformallyFlat_of_curvatureTensor_eq_zero η₂ hflat).rescale hf hf_pos
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  let constTan (v : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
    (NormedSpace.fromTangentSpace x).symm v
  have hlor : IsLorentzianMetric 1 g := by
    rw [isLorentzianMetric_iff]
    intro x
    rw [signature_rescale]
    let B := (η₂ x).toBilinForm
    have hpos : 1 ≤ _root_.sigPos B.toQuadraticMap := by
      let b1 : Fin 1 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x := fun _ ↦ constTan (e 0) x
      have horth : B.iIsOrtho b1 := LinearMap.BilinForm.iIsOrtho_def.mpr fun j k hjk ↦ by
        fin_cases j; fin_cases k; exact absurd rfl hjk
      simpa using LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho B horth fun _ ↦ by
        change 0 < diagBilinCLM ε (e 0) (e 0); simp [e, ε]
    have hneg : 1 ≤ _root_.sigNeg B.toQuadraticMap := by
      let b1 : Fin 1 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x := fun _ ↦ constTan (e 1) x
      have horth : B.iIsOrtho b1 := LinearMap.BilinForm.iIsOrtho_def.mpr fun j k hjk ↦ by
        fin_cases j; fin_cases k; exact absurd rfl hjk
      simpa using LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho B horth fun _ ↦ by
        change diagBilinCLM ε (e 1) (e 1) < 0; simp [e, ε]
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap
      ((η₂.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (η₂.symm x)))
    have hfin : Module.finrank ℝ (TangentSpace (𝓡 2) x) = 2 := by
      rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace, Fintype.card_fin]
    change _root_.sigPos B.toQuadraticMap + _root_.sigNeg B.toQuadraticMap =
      Module.finrank ℝ (TangentSpace (𝓡 2) x) at hsum
    rw [hfin] at hsum
    have hpos_eq : _root_.sigPos B.toQuadraticMap = 1 := by omega
    have hneg_eq : _root_.sigNeg B.toQuadraticMap = 1 := by omega
    ext
    · rw [ContMDiffNondegenerateMetric.signature_fst]; exact hpos_eq
    · rw [ContMDiffNondegenerateMetric.signature_snd]; exact hneg_eq
  have hdp0 (x : EuclideanSpace ℝ (Fin 2))
      (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p0 x u =
        EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace x u) := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).fderiv]
    rfl
  have hdφ (x : EuclideanSpace ℝ (Fin 2))
      (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ x u =
        p0 x * EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace x u) := by
    have hq : DifferentiableAt ℝ (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (p0 x) :=
      (differentiableAt_id.pow 2).const_mul (1 / 2 : ℝ)
    have hd : deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (p0 x) = p0 x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2)
          ((1 / 2 : ℝ) * (2 * (p0 x) ^ 1)) (p0 x) :=
        (hasDerivAt_pow 2 (p0 x)).const_mul (1 / 2 : ℝ)
      rw [h1.deriv]; ring
    have hcomp := TauCeti.mvfderiv_scalar_comp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (g := p0)
      (φ := fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) ((hp0 x).mdifferentiableAt (by simp)) hq
    simpa only [φ, Function.comp_def, hd, smul_apply, smul_eq_mul, hdp0 x u] using
      congrArg (fun L ↦ L u) hcomp
  have hgrad : metricGrad η₂ φ = fun x ↦ p0 x • constTan (e 0) x := by
    funext x
    refine sub_eq_zero.mp ((η₂.nondegenerate x).1 _ fun u ↦ ?_)
    have hη_e0 : η₂ x (constTan (e 0) x) u =
        diagBilinCLM ε (e 0) (NormedSpace.fromTangentSpace x u) := rfl
    change η₂ x (metricGrad η₂ φ x - p0 x • constTan (e 0) x) u = 0
    rw [map_sub, sub_apply, sub_eq_zero, apply_metricGrad_left, hdφ x u, map_smul, smul_apply,
      smul_eq_mul, hη_e0, diagBilinCLM_apply, Fin.sum_univ_two]
    simp [e, ε, EuclideanSpace.proj]
  have hlap (x : EuclideanSpace ℝ (Fin 2)) : metricLaplacian η₂ φ x = 1 := by
    let b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hb : ∀ i j, η₂ x (b i) (b j) = if i = j then ε i else 0 := fun i j ↦ by
      change diagBilinCLM ε (e i) (e j) = if i = j then ε i else 0
      fin_cases i <;> fin_cases j <;> simp [e, ε]
    rw [metricLaplacian_def,
      divVec_eq_sum_pseudoOrthonormal η₂.leviCivitaConnection η₂ (metricGrad η₂ φ) x b ε hε hb]
    have hdiff_grad : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ p0 y • e 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.smul (differentiableAt_const _)
    have hcov_grad (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
        η₂.leviCivitaConnection (metricGrad η₂ φ) x v =
          (EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace x v)) • constTan (e 0) x := by
      rw [hgrad]
      have hval := leviCivitaConnection_diagMetric_eq_fderiv ε hε (x := x) hdiff_grad v
      have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ p0 y • e 0) x v =
          (EuclideanSpace.proj 0 v) • e 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.smul_const (e 0)).fderiv ▸ rfl
      exact hval.trans hfd
    have hb_from (i : Fin 2) : NormedSpace.fromTangentSpace x (b i) = e i := rfl
    have hterm0 : η₂ x (constTan (e 0) x) (b 0) = 1 := by
      change diagBilinCLM ε (e 0) (e 0) = 1; simp [e, ε]
    have hterm1 : η₂ x (constTan (e 0) x) (b 1) = 0 := by
      change diagBilinCLM ε (e 0) (e 1) = 0; simp [e, ε]
    rw [Fin.sum_univ_two, hcov_grad (b 0), hcov_grad (b 1), hb_from 0, hb_from 1,
      map_smul, map_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hterm0, hterm1]
    simp [e, ε, EuclideanSpace.proj]
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -Real.exp (-(p0 x ^ 2))
  have hc : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ c :=
    (Real.contDiff_exp.comp_contMDiff (hp0.pow 2).neg).neg
  have hRic (x : EuclideanSpace ℝ (Fin 2))
      (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
      g.leviCivitaConnection.ricciTensor x u v = c x * g x u v := by
    rw [ricciTensor_rescale η₂ hf hf_pos (fun _ ↦ rfl) x u v,
      η₂.leviCivitaConnection.ricciTensor_eq_zero_of_curvatureTensor_eq_zero x (hflat x),
      hlap x]
    have hdim2 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 2 = 0 := by
      norm_num [finrank_euclideanSpace]
    rw [hdim2]
    simp only [LinearMap.zero_apply, zero_mul, sub_zero, g, rescale_apply]
    have hcf_prod : c x * f x = -1 := by
      have hexp : -(p0 x ^ 2) + 2 * φ x = 0 := by simp only [φ]; ring
      calc c x * f x = -(Real.exp (-(p0 x ^ 2)) * Real.exp (2 * φ x)) := by simp [c, f]
        _ = -Real.exp (-(p0 x ^ 2) + 2 * φ x) := by rw [← Real.exp_add]
        _ = -1 := by rw [hexp, Real.exp_zero]
    linear_combination -η₂ x u v * hcf_prod
  have hnot_einst : ¬ IsEinstein g := by
    rw [isEinstein_iff]
    rintro ⟨k, hk⟩
    rw [isEinsteinWith_iff] at hk
    have hg00 (x : EuclideanSpace ℝ (Fin 2)) :
        g x (constTan (e 0) x) (constTan (e 0) x) = f x := by
      rw [rescale_apply]
      have hη0 : η₂ x (constTan (e 0) x) (constTan (e 0) x) = 1 := by
        change diagBilinCLM ε (e 0) (e 0) = 1; simp [e, ε]
      rw [hη0, mul_one]
    have hk0 := hk 0 (constTan (e 0) 0) (constTan (e 0) 0)
    rw [hRic, hg00] at hk0
    have hkc0 : k = c 0 := mul_right_cancel₀ (hf_pos 0).ne' hk0.symm
    have hke0 := hk (e 0) (constTan (e 0) (e 0)) (constTan (e 0) (e 0))
    rw [hRic, hg00] at hke0
    have hkce0 : k = c (e 0) := mul_right_cancel₀ (hf_pos (e 0)).ne' hke0.symm
    have heq : c 0 = c (e 0) := hkc0.symm.trans hkce0
    have hc0 : c 0 = -1 := by simp [c, p0]
    have hce0 : c (e 0) = -Real.exp (-1) := by simp [c, p0, e]
    rw [hc0, hce0, neg_inj] at heq
    have hexp0 : Real.exp 0 = Real.exp (-1) := by simpa using heq
    linarith [Real.exp_injective hexp0]
  have hnonflat : ∃ x : EuclideanSpace ℝ (Fin 2), g.leviCivitaConnection.curvatureTensor x ≠ 0 := by
    refine ⟨0, fun hR0 ↦ ?_⟩
    have hRic0 := g.leviCivitaConnection.ricciTensor_eq_zero_of_curvatureTensor_eq_zero 0 hR0
    have hval := congrArg (fun L ↦ L (constTan (e 0) 0) (constTan (e 0) 0)) hRic0
    simp only [LinearMap.zero_apply, hRic, g, rescale_apply] at hval
    have hf0 : f 0 = 1 := by simp [f, φ, p0]
    have hc0 : c 0 = -1 := by simp [c, p0]
    have hη0 : η₂ 0 (constTan (e 0) 0) (constTan (e 0) 0) = 1 := by
      change diagBilinCLM ε (e 0) (e 0) = 1; simp [e, ε]
    rw [hc0, hf0, hη0] at hval
    norm_num at hval
  have hderivRic (x : EuclideanSpace ℝ (Fin 2))
      (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
      g.leviCivitaConnection.derivRicciTensor x v w u =
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) c x u * g x v w := by
    let σ := extend (EuclideanSpace ℝ (Fin 2)) v
    let τ := extend (EuclideanSpace ℝ (Fin 2)) w
    have hσ : MDiffAt (T% σ) x :=
      mdifferentiableAt_extend 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) v
    have hτ : MDiffAt (T% τ) x :=
      mdifferentiableAt_extend 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) w
    have hfun : (fun y ↦ g.leviCivitaConnection.ricciTensor y (σ y) (τ y)) =
        fun y ↦ c y * g y (σ y) (τ y) := funext fun y ↦ hRic y (σ y) (τ y)
    have hval := g.leviCivitaConnection.derivRicciTensor_apply hσ hτ u
    simp only [σ, τ, extend_apply_self] at hval
    rw [hval, hfun,
      mvfderiv_fun_mul ((hc x).mdifferentiableAt (by simp)) (g.mdifferentiableAt_apply hσ hτ)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hσ hτ u,
      hRic x]
    dsimp only [σ, τ]
    rw [extend_apply_self, extend_apply_self]
    ring
  let A := diffOneForm p0 hp0
  let dc := diffOneForm c hc
  let cA : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)); EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ⟯ :=
    ⟨fun x ↦ c x • A x, hc.smul_section A.contMDiff⟩
  have hcA_apply (x : EuclideanSpace ℝ (Fin 2))
      (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
      cA x u = c x * A x u := rfl
  let B := dc - cA
  have hA_ne : A ≠ 0 := by
    intro hA0
    have hv := DFunLike.congr_fun (DFunLike.congr_fun hA0 0) (constTan (e 0) 0)
    simp only [A, diffOneForm_apply, ContMDiffSection.coe_zero, Pi.zero_apply, zero_apply,
      hdp0, constTan, ContinuousLinearEquiv.apply_symm_apply] at hv
    simp [e, EuclideanSpace.proj] at hv
  have hB_ne : B ≠ 0 := by
    intro hB0
    have hv := DFunLike.congr_fun (DFunLike.congr_fun hB0 0) (constTan (e 0) 0)
    have hdc0 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) c 0 (constTan (e 0) 0) = 0 := by
      have hp0_zero : p0 0 = 0 := by simp [p0]
      have hdiff_outer : DifferentiableAt ℝ (fun t : ℝ ↦ -Real.exp (-(t ^ 2))) (p0 0) :=
        (Real.differentiable_exp.comp ((differentiable_id.pow 2).neg)).neg.differentiableAt
      have hderiv_outer : deriv (fun t : ℝ ↦ -Real.exp (-(t ^ 2))) (p0 0) = 0 := by
        rw [hp0_zero]
        have hh : HasDerivAt (fun t : ℝ ↦ -Real.exp (-(t ^ 2)))
            (-(Real.exp (-(0 ^ 2)) * -(2 * 0 ^ 1))) 0 :=
          (((hasDerivAt_pow 2 (0 : ℝ)).neg).exp).neg
        rw [hh.deriv]; ring
      have hcomp := TauCeti.mvfderiv_scalar_comp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (g := p0)
        (φ := fun t : ℝ ↦ -Real.exp (-(t ^ 2))) ((hp0 0).mdifferentiableAt (by simp)) hdiff_outer
      simpa only [c, Function.comp_def, hderiv_outer, zero_smul, zero_apply] using
        congrArg (fun L ↦ L (constTan (e 0) 0)) hcomp
    have hc0 : c 0 = -1 := by simp [c, p0]
    have hA0 : A 0 (constTan (e 0) 0) = 1 := by
      rw [diffOneForm_apply, hdp0]
      simp [constTan, e, EuclideanSpace.proj]
    simp only [B, dc, ContMDiffSection.coe_sub, ContMDiffSection.coe_zero, Pi.sub_apply,
      Pi.zero_apply, sub_apply, hcA_apply, diffOneForm_apply, hdc0, hc0, hA0] at hv
    norm_num at hv
  have hgr_eq : IsGeneralizedRicciRecurrentEq g A B := by
    rw [isGeneralizedRicciRecurrentEq_iff]
    intro x u v w
    rw [hderivRic x u v w, hRic x v w]
    simp only [B, dc, ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply, hcA_apply,
      diffOneForm_apply]
    ring
  have hgr : IsGeneralizedRicciRecurrent g :=
    (isGeneralizedRicciRecurrent_iff g).mpr
      ⟨A, B, (isGeneralizedRicciRecurrentWith_iff g A B).mpr ⟨hnonflat, hA_ne, hB_ne, hgr_eq⟩⟩
  exact ⟨g, hlor, hcf, hgr, hnot_einst⟩

end Dim2Sharpness

end Papers.arxiv_2107_05389

end

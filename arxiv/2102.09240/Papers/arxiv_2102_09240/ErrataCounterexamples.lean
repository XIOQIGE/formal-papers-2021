/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Pigazzini, Cenap Ozel, Patrick
   Linker, Saeid Jafari, "On PNDP-manifold", arXiv:2102.09240, https://arxiv.org/abs/2102.09240,
   DOI: https://doi.org/10.33786/pjaa.2021.v08i01(i).011. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2102_09240.PNDPManifold
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Source Discrepancy Counterexamples

Compiling Lean 4 counterexamples on genuine canonical Riemannian manifolds for the source
discrepancies documented in `Papers/arxiv_2102_09240/README.md` (`## Formalization Notes`,
`arXiv:2102.09240v1`):

1. `Papers.arxiv_2102_09240.errata_prop_hessian_snd_counterexample`:
   Section 1.1, `Proposition` items `(vi)` and `(viii)` (`main.tex` lines 268 and 272) claim
   that because the factor `B̃` is Einstein, any positive smooth warping component
   `f₂ : B̃ → ℝ_{>0}` automatically satisfies `∇₂² f₂ = 0` and `Δ₂ f₂ = 0`. On the genuine
   Einstein manifold `B̃ = ℝ` (`λ = 0`), the positive smooth function `f₂(y) = y² + 1` has
   `∇₂² f₂(0)(1, 1) = 2 ≠ 0` and `Δ₂ f₂(0) = 2 ≠ 0`.
2. `Papers.arxiv_2102_09240.errata_thm_scalar_converse_counterexample`:
   Section 1.1, `Theorem`, lines 303 and 312 write two-way equivalences `R̄ = lam n̄ ↔ (1**)`
   and `R̄ = lam n̄ ↔ (1*)`. On the 6-dimensional base `B = B' × B̃ = (S² × ℍ²) × ℝ²` with
   `n' = 4`, `ñ = 2`, `F = ℝ⁴ + E` (`d = 4 = n'`, `n - d = 2 > 0`), `f₁ ≡ 1 / 2 > 0`,
   `f₂ ≡ 1 / 2 > 0`, and `lam = 0`, both `(1*)` (`IsPNDPScalarPositiveDimSystem`) and `(1**)`
   (`IsPNDPScalarSystem`) hold because `R_{S² × ℍ²} = 2 + (-2) = 0`, whereas `B' = S² × ℍ²` is
   not Ricci-flat (`Ric_{S²} = +g_{S²}`), so `(1***)` and `IsPNDPManifold` fail.
3. `Papers.arxiv_2102_09240.errata_thm_scalar_total_converse_counterexample` and
   `Papers.arxiv_2102_09240.errata_thm_scalar_zero_vdim_converse_counterexample`:
   The literal scalar-curvature converse `R̄ = lam n̄ ⇏ (1**)` / `(1*)` also fails in both
   `n - d > 0` (`(S² × ℝ) ×_{cosh y} (ℝ¹ + E)`, `f₁ ≡ 1 / 2`, `f₂(y) = cosh y - 1 / 2 > 0`)
   and `n - d = 0` (`(S² × ℝ) ×_{√(cosh(√(2/3) y))} (ℝ³ + E)`), where `R̄ = 0 = n̄ * 0`
   everywhere yet `R' f - Δ' f₁ d = 2 f ≠ 0` and `Δ̃ f₂ ≠ 0`.
4. `Papers.arxiv_2102_09240.errata_schwarzschild_redshift_sign`:
   Section 4 (`main.tex` line 485) writes `Φ(r) = (1 / 2) ln((2M / r) - 1)` for the
   Schwarzschild black-hole redshift function; on the exterior domain `M > 0`, `r > 2M`, the
   logarithm argument `2M / r - 1` is strictly negative (`-(2M / r - 1) = 1 - 2M / r > 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_09240

open Bundle CovariantDerivative FiberBundle Manifold Metric TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold

section RealCalculusHelpers

private lemma mgradient_real_eq {φ φ' : ℝ → ℝ}
    (hφ' : ∀ y : ℝ, HasDerivAt φ (φ' y) y) (y : ℝ) :
    mgradient 𝓘(ℝ, ℝ) φ y = (tangentSpaceCastModel 𝓘(ℝ, ℝ) y).symm (φ' y) := by
  symm
  rw [eq_mgradient_iff]
  intro v
  have hcast : (NormedSpace.fromTangentSpace (𝕜 := ℝ) y)
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ) y).symm (φ' y)) = φ' y := rfl
  rw [inner_tangentSpace_vectorSpace, hcast, mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, (hφ' y).hasFDerivAt.fderiv]
  simp [RCLike.inner_apply]

private lemma norm_mgradient_sq_real_eq {φ φ' : ℝ → ℝ}
    (hφ' : ∀ y : ℝ, HasDerivAt φ (φ' y) y) (y : ℝ) :
    ‖mgradient 𝓘(ℝ, ℝ) φ y‖ ^ 2 = (φ' y) ^ 2 := by
  rw [mgradient_real_eq hφ' y, ← real_inner_self_eq_norm_sq]
  change (φ' y : ℝ) * (φ' y : ℝ) = (φ' y) ^ 2
  ring

private lemma leviCivita_mgradient_real_eq {φ φ' φ'' : ℝ → ℝ}
    (hφ' : ∀ y : ℝ, HasDerivAt φ (φ' y) y)
    (hφ'' : ∀ y : ℝ, HasDerivAt φ' (φ'' y) y)
    (y : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) y) :
    (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) (mgradient 𝓘(ℝ, ℝ) φ) y u = φ'' y • u := by
  have hgrad_eq : mgradient 𝓘(ℝ, ℝ) φ =
      fun z : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) z).symm (φ' z) :=
    funext (mgradient_real_eq hφ')
  have hV : DifferentiableAt ℝ (mgradient 𝓘(ℝ, ℝ) φ) y := by
    rw [hgrad_eq]
    exact (hφ'' y).differentiableAt
  have heq := leviCivitaConnection_eq_fderiv_model_space (F := ℝ) hV
    (tangentSpaceCastModel 𝓘(ℝ, ℝ) y u)
  rw [ContinuousLinearEquiv.symm_apply_apply] at heq
  have hfd : fderiv ℝ (mgradient 𝓘(ℝ, ℝ) φ) y
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) y u) =
      tangentSpaceCastModel 𝓘(ℝ, ℝ) y (φ'' y • u) := by
    rw [hgrad_eq]
    change fderiv ℝ φ' y (tangentSpaceCastModel 𝓘(ℝ, ℝ) y u) =
      φ'' y * (tangentSpaceCastModel 𝓘(ℝ, ℝ) y u)
    rw [(hφ'' y).hasFDerivAt.fderiv]
    change (tangentSpaceCastModel 𝓘(ℝ, ℝ) y u) * φ'' y =
      φ'' y * (tangentSpaceCastModel 𝓘(ℝ, ℝ) y u)
    exact mul_comm _ _
  rw [hfd] at heq
  exact (tangentSpaceCastModel 𝓘(ℝ, ℝ) y).injective heq

private lemma hessian_real_eq {φ φ' φ'' : ℝ → ℝ}
    (hφ' : ∀ y : ℝ, HasDerivAt φ (φ' y) y)
    (hφ'' : ∀ y : ℝ, HasDerivAt φ' (φ'' y) y)
    (y : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) y) :
    hessian 𝓘(ℝ, ℝ) φ y u v = φ'' y * inner ℝ u v := by
  rw [hessian_def, leviCivita_mgradient_real_eq hφ' hφ'', real_inner_smul_left]

private lemma laplaceBeltrami_real_eq {φ φ' φ'' : ℝ → ℝ}
    (hφ' : ∀ y : ℝ, HasDerivAt φ (φ' y) y)
    (hφ'' : ∀ y : ℝ, HasDerivAt φ' (φ'' y) y) (y : ℝ) :
    laplaceBeltrami 𝓘(ℝ, ℝ) φ y = φ'' y := by
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, ℝ) y)
  rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, ℝ) φ y b]
  have hterm : ∀ i, hessian 𝓘(ℝ, ℝ) φ y (b i) (b i) = φ'' y := by
    intro i
    rw [hessian_real_eq hφ' hφ'', b.inner_eq_one, mul_one]
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) y) = 1 := by
    rw [(tangentSpaceCastModel 𝓘(ℝ, ℝ) y).finrank_eq, Module.finrank_self]
  simp [hterm, hdim]

end RealCalculusHelpers

section PropositionCounterexample

private def quadWarping : ℝ → ℝ := fun y ↦ y ^ 2 + 1

private lemma hasDerivAt_quadWarping (y : ℝ) :
    HasDerivAt quadWarping (2 * y) y := by
  have h0 : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℝ) * y) y := by
    simpa using hasDerivAt_pow 2 y
  exact h0.add_const (1 : ℝ)

private lemma hasDerivAt_quadWarping' (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 2 * z) 2 y := by
  simpa using (hasDerivAt_id y).const_mul (2 : ℝ)

/-- Counterexample to `Proposition` `(vi)` and `(viii)` (`main.tex` lines 268, 272):
`B̃ = ℝ` is a genuine 1-dimensional Einstein manifold (`IsEinsteinWithConst 𝓘(ℝ, ℝ) ℝ 0`), and
`f₂(y) = y² + 1 > 0` is smooth, yet `∇₂² f₂(0)(1, 1) = 2 ≠ 0` and `Δ₂ f₂(0) = 2 ≠ 0`. -/
theorem errata_prop_hessian_snd_counterexample :
    IsEinsteinWithConst 𝓘(ℝ, ℝ) ℝ 0 ∧
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun y : ℝ ↦ y ^ 2 + 1) ∧
    (∀ y : ℝ, 0 < y ^ 2 + 1) ∧
    hessian 𝓘(ℝ, ℝ) (fun y : ℝ ↦ y ^ 2 + 1) 0
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ) 0).symm (1 : ℝ))
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ) 0).symm (1 : ℝ)) = 2 ∧
    laplaceBeltrami 𝓘(ℝ, ℝ) (fun y : ℝ ↦ y ^ 2 + 1) 0 = 2 := by
  have hein : IsEinsteinWithConst 𝓘(ℝ, ℝ) ℝ 0 := by
    rw [isEinsteinWithConst_iff]
    intro x u v
    rw [ricciTensor_leviCivitaConnection_model_space]
    simp
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ quadWarping := by
    rw [contMDiff_iff_contDiff]
    exact (contDiff_id.pow 2).add contDiff_const
  change IsEinsteinWithConst 𝓘(ℝ, ℝ) ℝ 0 ∧
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ quadWarping ∧
    (∀ y : ℝ, 0 < quadWarping y) ∧
    hessian 𝓘(ℝ, ℝ) quadWarping 0
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ) 0).symm (1 : ℝ))
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ) 0).symm (1 : ℝ)) = 2 ∧
    laplaceBeltrami 𝓘(ℝ, ℝ) quadWarping 0 = 2
  refine ⟨hein, hsmooth, fun y ↦ by dsimp [quadWarping]; linarith [sq_nonneg y], ?_, ?_⟩
  · rw [hessian_real_eq hasDerivAt_quadWarping hasDerivAt_quadWarping']
    have hnorm :
        inner ℝ ((tangentSpaceCastModel 𝓘(ℝ, ℝ) (0 : ℝ)).symm (1 : ℝ))
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ) (0 : ℝ)).symm (1 : ℝ)) = 1 := by
      change (1 : ℝ) * (1 : ℝ) = 1
      norm_num
    rw [hnorm, mul_one]
  · exact laplaceBeltrami_real_eq hasDerivAt_quadWarping hasDerivAt_quadWarping' 0

end PropositionCounterexample

section ScalarConverseCounterexample

open scoped TauCeti

local instance instFactFinrankEuclid3 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

private abbrev Sphere2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev Hyperbolic2 := UpperHalfSpace (EuclideanSpace ℝ (Fin 1))
private abbrev ModelH2 := WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)
private abbrev BasePrime := Sphere2 × Hyperbolic2
private abbrev BaseTilde := EuclideanSpace ℝ (Fin 2)

private lemma scalarCurvature_hyperbolic2 (q : Hyperbolic2) :
    (leviCivitaConnection 𝓘(ℝ, ModelH2) Hyperbolic2).scalarCurvature q = -2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, ModelH2) q)
  rw [scalarCurvature_eq_sum (leviCivitaConnection 𝓘(ℝ, ModelH2) Hyperbolic2) q b]
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ModelH2) q) = 2 := by
    rw [(tangentSpaceCastModel 𝓘(ℝ, ModelH2) q).finrank_eq,
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  have hterm : ∀ i, (leviCivitaConnection 𝓘(ℝ, ModelH2) Hyperbolic2).ricciTensor q (b i) (b i) =
      -1 := by
    intro i
    rw [TauCeti.UpperHalfSpace.ricciTensor_eq, finrank_euclideanSpace_fin, b.inner_eq_one]
    norm_num
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
  norm_num

private lemma scalarCurvature_basePrime (x : BasePrime) :
    (leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ, ModelH2)) BasePrime).scalarCurvature x = 0 := by
  rw [scalarCurvature_leviCivitaConnection_prod (I := 𝓡 2) (J := 𝓘(ℝ, ModelH2)),
    TauCeti.scalarCurvature_sphere (n := 2) x.1, scalarCurvature_hyperbolic2]
  norm_num

private lemma ricciTensor_basePrime_fst (p : Sphere2) (q : Hyperbolic2)
    (u v : TangentSpace (𝓡 2) p) :
    (leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ, ModelH2)) BasePrime).ricciTensor (p, q)
      ((tangentSpaceProdEquiv (p, q)).symm (u, 0))
      ((tangentSpaceProdEquiv (p, q)).symm (v, 0)) =
      (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor p u v := by
  rw [ricciTensor_leviCivitaConnection_prod (I := 𝓡 2) (J := 𝓘(ℝ, ModelH2))]
  simp

private lemma inner_basePrime_fst (p : Sphere2) (q : Hyperbolic2)
    (u v : TangentSpace (𝓡 2) p) :
    @inner ℝ (TangentSpace ((𝓡 2).prod 𝓘(ℝ, ModelH2)) (p, q)) _
      ((tangentSpaceProdEquiv (p, q)).symm (u, 0))
      ((tangentSpaceProdEquiv (p, q)).symm (v, 0)) = inner ℝ u v := by
  rw [inner_tangentSpace_prod (I := 𝓡 2) (J := 𝓘(ℝ, ModelH2))]
  simp

private lemma laplaceBeltrami_const_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (c : ℝ) (x : M) :
    laplaceBeltrami I (fun _ : M ↦ c) x = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [laplaceBeltrami_eq_sum_hessian I (fun _ : M ↦ c) x b]
  simp only [TauCeti.Manifold.hessian_const, Finset.sum_const_zero]

private lemma scalarConverse_posDim (F : DerivedFlatFiber) :
    let I₁ := (𝓡 2).prod 𝓘(ℝ, ModelH2)
    let I₂ := 𝓘(ℝ, BaseTilde)
    IsPNDPScalarPositiveDimSystem I₁ I₂ BasePrime BaseTilde F
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) 0 := by
  intro I₁ I₂
  rw [isPNDPScalarPositiveDimSystem_iff]
  have hein₂ : IsEinsteinWithConst I₂ BaseTilde 0 := by
    rw [isEinsteinWithConst_iff]
    intro y u v
    rw [ricciTensor_leviCivitaConnection_model_space]
    simp
  refine ⟨?_, fun y ↦ laplaceBeltrami_const_zero I₂ BaseTilde (1 / 2) y, ?_,
    F.isEinsteinWithConst_zero, ?_⟩
  · intro p
    rw [scalarCurvature_basePrime p.1, laplaceBeltrami_const_zero I₁ BasePrime]
    ring
  · intro y
    rw [hein₂.scalarCurvature_eq y]
    ring
  · intro p
    have hconst : (fun _ : BasePrime × BaseTilde ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ)) =
        fun _ ↦ (1 : ℝ) := by
      ext
      norm_num
    rw [laplaceBeltrami_const_zero I₁ BasePrime, hconst, mgradient_const]
    simp

private lemma scalarConverse_scalar (F : DerivedFlatFiber) (hF : F.baseDim = 4) :
    let I₁ := (𝓡 2).prod 𝓘(ℝ, ModelH2)
    let I₂ := 𝓘(ℝ, BaseTilde)
    IsPNDPScalarSystem I₁ I₂ BasePrime BaseTilde F
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) 0 := by
  intro I₁ I₂
  have hpos := scalarConverse_posDim F
  rw [isPNDPScalarPositiveDimSystem_iff] at hpos
  rw [isPNDPScalarSystem_iff]
  have hdim₁ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ModelH2) = 4 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin,
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  rcases hpos with ⟨hs1, hs2, hs3, hs4, hs5⟩
  refine ⟨?_, hs2, hs3, hs4, ?_⟩ <;> intro p
  · simpa only [hF, hdim₁] using hs1 p
  · simpa only [hF, hdim₁] using hs5 p

private lemma scalarConverse_not_sys (F : DerivedFlatFiber) :
    let I₁ := (𝓡 2).prod 𝓘(ℝ, ModelH2)
    let I₂ := 𝓘(ℝ, BaseTilde)
    ¬ IsPNDPSystem I₁ I₂ BasePrime BaseTilde F
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) 0 := by
  intro I₁ I₂ hsys
  rw [isPNDPSystem_iff] at hsys
  rcases hsys with ⟨h1, _, _, _, _⟩
  let hp₀ : Sphere2 := ⟨EuclideanSpace.single 2 1, by simp [PiLp.norm_single]⟩
  let hq₀ : Hyperbolic2 := UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp)
  let bS := stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) hp₀)
  have hdimS : Module.finrank ℝ (TangentSpace (𝓡 2) hp₀) = 2 := by
    rw [(tangentSpaceCastModel (𝓡 2) hp₀).finrank_eq, finrank_euclideanSpace_fin]
  let wS : TangentSpace (𝓡 2) hp₀ := bS ⟨0, by simp [hdimS]⟩
  let u₁ : TangentSpace I₁ (hp₀, hq₀) := (tangentSpaceProdEquiv (hp₀, hq₀)).symm (wS, 0)
  have heq := h1 ((hp₀, hq₀), 0) u₁ u₁
  rw [TauCeti.Manifold.hessian_const, mul_zero, sub_zero] at heq
  dsimp [u₁] at heq
  rw [ricciTensor_basePrime_fst, inner_basePrime_fst,
    TauCeti.ricciTensor_sphere (n := 2) hp₀ wS wS, bS.inner_eq_one] at heq
  norm_num at heq

private lemma scalarConverse_not_mfld (F : DerivedFlatFiber) (hd : 0 < F.baseDim)
    (hw : IsWarpedProduct ((𝓡 2).prod 𝓘(ℝ, ModelH2) |>.prod 𝓘(ℝ, BaseTilde))
      𝓘(ℝ, F.Carrier) F.Carrier
      (fun _ : BasePrime × BaseTilde ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ))) :
    ¬ IsPNDPManifold ((𝓡 2).prod 𝓘(ℝ, ModelH2)) 𝓘(ℝ, BaseTilde) BasePrime BaseTilde F
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) 0 := by
  have _ : Nonempty BasePrime :=
    ⟨(⟨EuclideanSpace.single 2 1, by simp [PiLp.norm_single]⟩,
      UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp))⟩
  intro hmfld
  have hsys := (isPNDPManifold_iff_system ((𝓡 2).prod 𝓘(ℝ, ModelH2)) 𝓘(ℝ, BaseTilde)
    BasePrime BaseTilde F contMDiff_const contMDiff_const (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) hw hd).mp hmfld
  exact scalarConverse_not_sys F hsys

/-- Counterexample to the reverse direction of `(1*)` and `(1**)` (`Theorem`, lines 303, 312):
on `B' = S² × ℍ²` (`dim B' = 4`, scalar curvature `R' = 2 + (-2) = 0`), `B̃ = ℝ²` (`dim B̃ = 2`,
`lam = 0`), `F = ℝ⁴ + E` (`d = 4 = n'`, `n - d = 2 > 0`), and strictly positive warping
components `f₁ ≡ 1 / 2 > 0`, `f₂ ≡ 1 / 2 > 0` (`f = f₁ + f₂ ≡ 1`), both scalar curvature
systems `(1*)` (`IsPNDPScalarPositiveDimSystem`) and `(1**)` (`IsPNDPScalarSystem`) hold while
the tensorial system `(1***)` (`IsPNDPSystem`) and `IsPNDPManifold` fail because
`Ric_{S²} = +g_{S²} ≠ 0`. -/
theorem errata_thm_scalar_converse_counterexample :
    let F := DerivedFlatFiber.symmetric 4 (by omega)
    let I₁ := (𝓡 2).prod 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
    let I₂ := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    let B' :=
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × UpperHalfSpace (EuclideanSpace ℝ (Fin 1))
    let Btilde := EuclideanSpace ℝ (Fin 2)
    let f₁ : B' → ℝ := fun _ ↦ 1 / 2
    let f₂ : Btilde → ℝ := fun _ ↦ 1 / 2
    ((∀ x : B', 0 < f₁ x) ∧ (∀ y : Btilde, 0 < f₂ y)) ∧
    IsPNDPScalarPositiveDimSystem I₁ I₂ B' Btilde F f₁ f₂ 0 ∧
    IsPNDPScalarSystem I₁ I₂ B' Btilde F f₁ f₂ 0 ∧
    ¬ IsPNDPSystem I₁ I₂ B' Btilde F f₁ f₂ 0 ∧
    ¬ IsPNDPManifold I₁ I₂ B' Btilde F f₁ f₂ 0 := by
  intro F I₁ I₂ B' Btilde f₁ f₂
  have hw : IsWarpedProduct (I₁.prod I₂) 𝓘(ℝ, F.Carrier) F.Carrier
      (fun q : B' × Btilde ↦ f₁ q.1 + f₂ q.2) := by
    have hsum : (fun q : B' × Btilde ↦ f₁ q.1 + f₂ q.2) = fun _ ↦ (1 : ℝ) := by
      ext
      norm_num [f₁, f₂]
    rw [hsum]
    exact TauCeti.Manifold.isWarpedProduct_one
  exact ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩,
    scalarConverse_posDim F,
    scalarConverse_scalar F (DerivedFlatFiber.baseDim_symmetric 4 (by omega)),
    scalarConverse_not_sys F,
    scalarConverse_not_mfld F (by simp [F]) hw⟩

end ScalarConverseCounterexample

section ScalarTotalConverseCounterexample

private lemma toRiemannianMetric_ofIsContMDiffRiemannianBundle
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ b, TopologicalSpace (V b)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
    [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousConstSMul ℝ (V b)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [RiemannianBundle V] [IsContMDiffRiemannianBundle IB ∞ F V] :
    (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := IB) (n := ∞) (F := F) (V := V)).toRiemannianMetric =
      RiemannianBundle.g := by
  rcases h₁ : (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := IB) (n := ∞) (F := F) (V := V)).toRiemannianMetric with ⟨i₁, _, _, _, _⟩
  rcases h₂ : (RiemannianBundle.g : RiemannianMetric V) with ⟨i₂, _, _, _, _⟩
  have hi : i₁ = i₂ := by
    funext b
    ext v w
    exact (congrArg (fun m ↦ m.inner b v w) h₁.symm).trans
      ((Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
        (IB := IB) (n := ∞) (F := F) b v w).trans
        (congrArg (fun m ↦ m.inner b v w) h₂))
  subst hi
  rfl

open scoped TauCeti in
private lemma scalarCurvature_sphere_prod_real (k : ℕ)
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1)]
    (q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) :
    (leviCivitaConnection ((𝓡 k).prod 𝓘(ℝ, ℝ))
        (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ)).scalarCurvature q =
      (k : ℝ) * ((k : ℝ) - 1) := by
  rw [scalarCurvature_leviCivitaConnection_prod (I := 𝓡 k) (J := 𝓘(ℝ, ℝ)),
    TauCeti.scalarCurvature_sphere (n := k) q.1,
    scalarCurvature_leviCivitaConnection_model_space, add_zero]

open scoped TauCeti in
private lemma laplaceBeltrami_sphere_prod_real (k : ℕ)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ φ)
    (hφ' : ∀ y : ℝ, HasDerivAt φ (φ' y) y)
    (hφ'' : ∀ y : ℝ, HasDerivAt φ' (φ'' y) y)
    (q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) :
    laplaceBeltrami ((𝓡 k).prod 𝓘(ℝ, ℝ))
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ ↦ (1 / 2 : ℝ) + φ p.2) q =
      φ'' q.2 := by
  rw [laplaceBeltrami_add_prod (𝓡 k) 𝓘(ℝ, ℝ) contMDiff_const hφ q]
  have h1 : laplaceBeltrami (𝓡 k)
      (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦ (1 / 2 : ℝ)) q.1 = 0 := by
    let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 k) q.1)
    rw [laplaceBeltrami_eq_sum_hessian (𝓡 k) _ q.1 b]
    have h0 : ∀ i, hessian (𝓡 k)
        (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦ (1 / 2 : ℝ))
        q.1 (b i) (b i) = 0 := by
      intro i
      rw [hessian_def, mgradient_const]
      simp
    simp only [h0, Finset.sum_const_zero]
  rw [h1, zero_add, laplaceBeltrami_real_eq hφ' hφ'']

open scoped TauCeti in
private lemma norm_mgradient_sq_sphere_prod_real (k : ℕ)
    {φ φ' : ℝ → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ φ)
    (hφ' : ∀ y : ℝ, HasDerivAt φ (φ' y) y)
    (q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) :
    ‖mgradient ((𝓡 k).prod 𝓘(ℝ, ℝ))
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ ↦ (1 / 2 : ℝ) + φ p.2) q‖ ^ 2 =
      (φ' q.2) ^ 2 := by
  have hc_md : MDifferentiable (𝓡 k) 𝓘(ℝ)
      (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦ (1 / 2 : ℝ)) :=
    (contMDiff_const (n := ∞)).mdifferentiable (by simp)
  have hφ_md : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ) φ :=
    hφ.mdifferentiable (by simp)
  rw [norm_mgradient_sq_add_prod (𝓡 k) 𝓘(ℝ, ℝ) hc_md hφ_md q,
    mgradient_const (I := 𝓡 k) (c := (1 / 2 : ℝ))]
  have h0 : ‖(0 : Π x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      TangentSpace (𝓡 k) x) q.1‖ ^ 2 = 0 := by
    simp
  rw [h0, zero_add, norm_mgradient_sq_real_eq hφ']

private def sphereProdRealMetric (k : ℕ) :
    ContMDiffRiemannianMetric ((𝓡 k).prod 𝓘(ℝ, ℝ)) ∞
      (EuclideanSpace ℝ (Fin k) × ℝ)
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ ↦
        TangentSpace ((𝓡 k).prod 𝓘(ℝ, ℝ)) q) :=
  let _ := TauCeti.Manifold.instRiemannianBundleProd (I := 𝓡 k) (J := 𝓘(ℝ, ℝ))
    (M := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (N := ℝ)
  let _ := TauCeti.Manifold.instIsContMDiffRiemannianBundleProd (n := ∞)
    (I := 𝓡 k) (J := 𝓘(ℝ, ℝ))
    (M := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (N := ℝ)
  Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle

private lemma sphereProdRealMetric_toRiemannianMetric (k : ℕ) :
    let _ := TauCeti.Manifold.instRiemannianBundleProd (I := 𝓡 k) (J := 𝓘(ℝ, ℝ))
      (M := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (N := ℝ)
    (sphereProdRealMetric k).toRiemannianMetric = RiemannianBundle.g := by
  let _ := TauCeti.Manifold.instRiemannianBundleProd (I := 𝓡 k) (J := 𝓘(ℝ, ℝ))
    (M := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (N := ℝ)
  let _ := TauCeti.Manifold.instIsContMDiffRiemannianBundleProd (n := ∞)
    (I := 𝓡 k) (J := 𝓘(ℝ, ℝ))
    (M := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (N := ℝ)
  exact toRiemannianMetric_ofIsContMDiffRiemannianBundle

private lemma isWarpedProduct_sphere_prod_real (k : ℕ)
    (F : DerivedFlatFiber) {φ : ℝ → ℝ}
    (gF : ContMDiffRiemannianMetric 𝓘(ℝ, F.Carrier) ∞ F.Carrier
      (fun z : F.Carrier ↦ TangentSpace 𝓘(ℝ, F.Carrier) z))
    (hgF : gF.toRiemannianMetric = RiemannianBundle.g)
    (hf_smooth : ContMDiff ((𝓡 k).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ ↦ (1 / 2 : ℝ) + φ q.2))
    (hf_ne : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ,
      (1 / 2 : ℝ) + φ q.2 ≠ 0)
    (gTot : ContMDiffRiemannianMetric
      (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) ∞
      ((EuclideanSpace ℝ (Fin k) × ℝ) × F.Carrier)
      (fun r : (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) × F.Carrier ↦
        TangentSpace (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r))
    (hgTot : gTot.toRiemannianMetric =
      ((sphereProdRealMetric k).warpedProdTangentSpace
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ ↦ (1 / 2 : ℝ) + φ q.2)
        hf_smooth hf_ne gF).toRiemannianMetric) :
    let _ : RiemannianBundle
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ ↦
          TangentSpace ((𝓡 k).prod 𝓘(ℝ, ℝ)) q) :=
      TauCeti.Manifold.instRiemannianBundleProd
    let _ : RiemannianBundle
        (fun r : (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) × F.Carrier ↦
          TangentSpace (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r) :=
      ⟨gTot.toRiemannianMetric⟩
    IsWarpedProduct ((𝓡 k).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F.Carrier) F.Carrier
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ ↦ (1 / 2 : ℝ) + φ q.2) := by
  let _ : RiemannianBundle
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ ↦
        TangentSpace ((𝓡 k).prod 𝓘(ℝ, ℝ)) q) :=
    TauCeti.Manifold.instRiemannianBundleProd
  let _ : RiemannianBundle
      (fun r : (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) × F.Carrier ↦
        TangentSpace (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r) :=
    ⟨gTot.toRiemannianMetric⟩
  have hg_eq : (RiemannianBundle.g : RiemannianMetric
      (fun q : (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) × F.Carrier ↦
        TangentSpace (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) q)) =
      RiemannianBundle.g.warpedProdTangentSpace
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ ↦ (1 / 2 : ℝ) + φ q.2)
        hf_ne RiemannianBundle.g := by
    change gTot.toRiemannianMetric = _
    rw [hgTot, Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_toRiemannianMetric,
      sphereProdRealMetric_toRiemannianMetric, hgF]
  exact TauCeti.Manifold.isWarpedProduct_of_eq hf_ne hg_eq

private lemma scalarCurvature_warped_prod_aux (k : ℕ)
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1)]
    (F : DerivedFlatFiber) (d : ℕ) (hd : F.baseDim = d) {φ φ' φ'' : ℝ → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ φ)
    (hφ' : ∀ y : ℝ, HasDerivAt φ (φ' y) y)
    (hφ'' : ∀ y : ℝ, HasDerivAt φ' (φ'' y) y)
    (gF : ContMDiffRiemannianMetric 𝓘(ℝ, F.Carrier) ∞ F.Carrier
      (fun z : F.Carrier ↦ TangentSpace 𝓘(ℝ, F.Carrier) z))
    (hgF : gF.toRiemannianMetric = RiemannianBundle.g)
    (hf_smooth : ContMDiff ((𝓡 k).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ ↦ (1 / 2 : ℝ) + φ q.2))
    (hf_ne : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ,
      (1 / 2 : ℝ) + φ q.2 ≠ 0)
    (gTot : ContMDiffRiemannianMetric
      (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) ∞
      ((EuclideanSpace ℝ (Fin k) × ℝ) × F.Carrier)
      (fun r : (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) × F.Carrier ↦
        TangentSpace (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r))
    (hgTot : gTot.toRiemannianMetric =
      ((sphereProdRealMetric k).warpedProdTangentSpace
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ ↦ (1 / 2 : ℝ) + φ q.2)
        hf_smooth hf_ne gF).toRiemannianMetric)
    (r : (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) × F.Carrier) :
    let _ : RiemannianBundle
        (fun r : (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) × F.Carrier ↦
          TangentSpace (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r) :=
      ⟨gTot.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle
        (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) 1
        ((EuclideanSpace ℝ (Fin k) × ℝ) × F.Carrier)
        (fun r : (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) × F.Carrier ↦
          TangentSpace (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r) :=
      (Bundle.instIsContMDiffRiemannianBundle gTot).of_le (by simp)
    let _ : IsContMDiffRiemannianBundle
        (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) ∞
        ((EuclideanSpace ℝ (Fin k) × ℝ) × F.Carrier)
        (fun r : (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) × F.Carrier ↦
          TangentSpace (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r) :=
      Bundle.instIsContMDiffRiemannianBundle gTot
    (leviCivitaConnection (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier))
        ((sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) × F.Carrier)).scalarCurvature r =
      (k : ℝ) * ((k : ℝ) - 1) - 2 * (d : ℝ) * φ'' r.1.2 / ((1 / 2 : ℝ) + φ r.1.2) -
        (d : ℝ) * ((d : ℝ) - 1) * (φ' r.1.2) ^ 2 / ((1 / 2 : ℝ) + φ r.1.2) ^ 2 := by
  dsimp only
  let _ : RiemannianBundle
      (fun r : (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) × F.Carrier ↦
        TangentSpace (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r) :=
    ⟨gTot.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle
      (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) 1
      ((EuclideanSpace ℝ (Fin k) × ℝ) × F.Carrier)
      (fun r : (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) × F.Carrier ↦
        TangentSpace (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r) :=
    (Bundle.instIsContMDiffRiemannianBundle gTot).of_le (by simp)
  let _ : IsContMDiffRiemannianBundle
      (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) ∞
      ((EuclideanSpace ℝ (Fin k) × ℝ) × F.Carrier)
      (fun r : (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) × F.Carrier ↦
        TangentSpace (((𝓡 k).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r) :=
    Bundle.instIsContMDiffRiemannianBundle gTot
  let _ := TauCeti.Manifold.instRiemannianBundleProd (I := 𝓡 k) (J := 𝓘(ℝ, ℝ))
    (M := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (N := ℝ)
  have : IsContMDiffRiemannianBundle ((𝓡 k).prod 𝓘(ℝ, ℝ)) ∞
      (EuclideanSpace ℝ (Fin k) × ℝ)
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ ↦
        TangentSpace ((𝓡 k).prod 𝓘(ℝ, ℝ)) q) :=
    TauCeti.Manifold.instIsContMDiffRiemannianBundleProd
  have hw := isWarpedProduct_sphere_prod_real k F gF hgF hf_smooth hf_ne gTot hgTot
  rw [hw.scalarCurvature hf_smooth r (hf_ne r.1),
    scalarCurvature_sphere_prod_real k r.1,
    scalarCurvature_leviCivitaConnection_model_space,
    laplaceBeltrami_sphere_prod_real k hφ hφ' hφ'' r.1,
    norm_mgradient_sq_sphere_prod_real k hφ hφ' r.1,
    finrank_euclideanSpace_fin, hd]
  ring

private noncomputable def sqrtCoshSubHalf (a : ℝ) (y : ℝ) : ℝ :=
  Real.sqrt (Real.cosh (Real.sqrt a * y)) - 1 / 2

private noncomputable def sqrtCoshSubHalf' (a : ℝ) (y : ℝ) : ℝ :=
  Real.sqrt a * Real.sinh (Real.sqrt a * y) /
    (2 * Real.sqrt (Real.cosh (Real.sqrt a * y)))

private noncomputable def sqrtCoshSubHalf'' (a : ℝ) (y : ℝ) : ℝ :=
  a * (Real.cosh (Real.sqrt a * y) ^ 2 + 1) /
    (4 * Real.cosh (Real.sqrt a * y) * Real.sqrt (Real.cosh (Real.sqrt a * y)))

private lemma cosh_sqrt_pos (a y : ℝ) : 0 < Real.cosh (Real.sqrt a * y) :=
  lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _)

private lemma sqrt_cosh_sqrt_pos (a y : ℝ) :
    0 < Real.sqrt (Real.cosh (Real.sqrt a * y)) :=
  Real.sqrt_pos.mpr (cosh_sqrt_pos a y)

private lemma sqrtCoshSubHalf_pos (a y : ℝ) : 0 < sqrtCoshSubHalf a y := by
  have hle : (1 : ℝ) ≤ Real.sqrt (Real.cosh (Real.sqrt a * y)) :=
    Real.one_le_sqrt.mpr (Real.one_le_cosh _)
  dsimp [sqrtCoshSubHalf]
  linarith

private lemma sqrtCoshSubHalf_smooth (a : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (sqrtCoshSubHalf a) :=
  ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).sqrt
    (fun y ↦ (cosh_sqrt_pos a y).ne')).contMDiff.sub contMDiff_const

private lemma hasDerivAt_sqrtCoshSubHalf (a y : ℝ) :
    HasDerivAt (sqrtCoshSubHalf a) (sqrtCoshSubHalf' a y) y := by
  let α : ℝ := Real.sqrt a
  have h1 : HasDerivAt (fun t : ℝ ↦ α * t) α y := by
    simpa using (hasDerivAt_id y).const_mul α
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.cosh (α * t)) (Real.sinh (α * y) * α) y :=
    (Real.hasDerivAt_cosh (α * y)).comp y h1
  have h3 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (Real.cosh (α * t)))
      ((Real.sinh (α * y) * α) / (2 * Real.sqrt (Real.cosh (α * y)))) y :=
    h2.sqrt (cosh_sqrt_pos a y).ne'
  have h4 := h3.sub_const (1 / 2 : ℝ)
  have hfn : sqrtCoshSubHalf a = fun x : ℝ ↦ Real.sqrt (Real.cosh (α * x)) - 1 / 2 := rfl
  rw [hfn]
  refine h4.congr_deriv ?_
  dsimp [sqrtCoshSubHalf', α]
  ring

private lemma hasDerivAt_sqrtCoshSubHalf' {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    HasDerivAt (sqrtCoshSubHalf' a) (sqrtCoshSubHalf'' a y) y := by
  let α : ℝ := Real.sqrt a
  have hc_pos : 0 < Real.cosh (α * y) := cosh_sqrt_pos a y
  have hs_pos : 0 < Real.sqrt (Real.cosh (α * y)) := sqrt_cosh_sqrt_pos a y
  have hden_ne : 2 * Real.sqrt (Real.cosh (α * y)) ≠ 0 := by positivity
  have hmul : HasDerivAt (fun t : ℝ ↦ α * t) α y := by
    simpa using (hasDerivAt_id y).const_mul α
  have hnum : HasDerivAt (fun t : ℝ ↦ α * Real.sinh (α * t))
      (α * (Real.cosh (α * y) * α)) y :=
    ((Real.hasDerivAt_sinh (α * y)).comp y hmul).const_mul α
  have hcosh : HasDerivAt (fun t : ℝ ↦ Real.cosh (α * t)) (Real.sinh (α * y) * α) y :=
    (Real.hasDerivAt_cosh (α * y)).comp y hmul
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (Real.cosh (α * t)))
      ((Real.sinh (α * y) * α) / (2 * Real.sqrt (Real.cosh (α * y)))) y :=
    hcosh.sqrt hc_pos.ne'
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt (Real.cosh (α * t)))
      (2 * ((Real.sinh (α * y) * α) / (2 * Real.sqrt (Real.cosh (α * y))))) y :=
    hsqrt.const_mul 2
  have hdiv := hnum.fun_div hden hden_ne
  have hfn : sqrtCoshSubHalf' a =
      fun t : ℝ ↦ α * Real.sinh (α * t) / (2 * Real.sqrt (Real.cosh (α * t))) := rfl
  rw [hfn]
  refine hdiv.congr_deriv ?_
  have hsq_sqrt : Real.sqrt (Real.cosh (α * y)) ^ 2 = Real.cosh (α * y) :=
    Real.sq_sqrt hc_pos.le
  have hsq_alpha : α ^ 2 = a := Real.sq_sqrt ha
  have hid : Real.cosh (α * y) ^ 2 - Real.sinh (α * y) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (α * y)
  dsimp [sqrtCoshSubHalf'']
  change (α * (Real.cosh (α * y) * α) * (2 * Real.sqrt (Real.cosh (α * y))) -
      α * Real.sinh (α * y) * (2 * (Real.sinh (α * y) * α / (2 * Real.sqrt (Real.cosh (α * y)))))) /
      (2 * Real.sqrt (Real.cosh (α * y))) ^ 2 =
    a * (Real.cosh (α * y) ^ 2 + 1) /
      (4 * Real.cosh (α * y) * Real.sqrt (Real.cosh (α * y)))
  field_simp
  rw [hsq_sqrt, hsq_alpha]
  have hid2 : Real.sinh (α * y) ^ 2 = Real.cosh (α * y) ^ 2 - 1 := by linarith
  rw [hid2]
  ring

private lemma isEinsteinWithConst_real_zero :
    IsEinsteinWithConst 𝓘(ℝ, ℝ) ℝ 0 := by
  rw [isEinsteinWithConst_iff]
  intro y u v
  rw [ricciTensor_leviCivitaConnection_model_space]
  simp

section PositiveVdimConverse

local instance instFactFinrankEuclid4Total :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

private lemma positiveVdimConverse_warped_and_scalar
    (F : DerivedFlatFiber) (hF : F.baseDim = 3)
    (gS3 : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x))
    (gReal : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun y : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) y))
    (gF : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F.Carrier) ∞ F.Carrier
      (fun z : F.Carrier ↦ TangentSpace 𝓘(ℝ, F.Carrier) z))
    (hgS3 : gS3.toRiemannianMetric = RiemannianBundle.g)
    (hgReal : gReal.toRiemannianMetric = RiemannianBundle.g)
    (hgF : gF.toRiemannianMetric = RiemannianBundle.g)
    (hf_smooth : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ ↦ (1 / 2 : ℝ) + sqrtCoshSubHalf 2 q.2))
    (hf_ne : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ,
      (1 / 2 : ℝ) + sqrtCoshSubHalf 2 q.2 ≠ 0)
    (gTot : Bundle.ContMDiffRiemannianMetric
      (((𝓡 3).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) ∞
      ((EuclideanSpace ℝ (Fin 3) × ℝ) × F.Carrier)
      (fun r : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) × F.Carrier ↦
        TangentSpace (((𝓡 3).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r))
    (hgTot : gTot = (gS3.prodTangentSpace gReal).warpedProdTangentSpace
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ ↦ (1 / 2 : ℝ) + sqrtCoshSubHalf 2 q.2)
      hf_smooth hf_ne gF) :
    let _ : RiemannianBundle
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ ↦
          TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) q) :=
      TauCeti.Manifold.instRiemannianBundleProd
    let _ : RiemannianBundle
        (fun r : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) × F.Carrier ↦
          TangentSpace (((𝓡 3).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r) :=
      ⟨gTot.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle
        (((𝓡 3).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) 1
        ((EuclideanSpace ℝ (Fin 3) × ℝ) × F.Carrier)
        (fun r : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) × F.Carrier ↦
          TangentSpace (((𝓡 3).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r) :=
      (Bundle.instIsContMDiffRiemannianBundle gTot).of_le (by simp)
    let _ : IsContMDiffRiemannianBundle
        (((𝓡 3).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) ∞
        ((EuclideanSpace ℝ (Fin 3) × ℝ) × F.Carrier)
        (fun r : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) × F.Carrier ↦
          TangentSpace (((𝓡 3).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r) :=
      Bundle.instIsContMDiffRiemannianBundle gTot
    IsWarpedProduct ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F.Carrier) F.Carrier
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ ↦
        (1 / 2 : ℝ) + sqrtCoshSubHalf 2 q.2) ∧
    ∀ r : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) × F.Carrier,
      (leviCivitaConnection (((𝓡 3).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier))
        ((sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) × F.Carrier)).scalarCurvature r =
        (Module.finrank ℝ ((EuclideanSpace ℝ (Fin 3) × ℝ) × F.Carrier) : ℝ) * 0 := by
  intro _ _ _ _
  let B' := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let _ := TauCeti.Manifold.instRiemannianBundleProd (I := 𝓡 3) (J := 𝓘(ℝ, ℝ)) (M := B') (N := ℝ)
  let _ := TauCeti.Manifold.instIsContMDiffRiemannianBundleProd (n := ∞)
    (I := 𝓡 3) (J := 𝓘(ℝ, ℝ)) (M := B') (N := ℝ)
  have hgBase : (gS3.prodTangentSpace gReal).toRiemannianMetric =
      (sphereProdRealMetric 3).toRiemannianMetric := by
    rw [Bundle.ContMDiffRiemannianMetric.prodTangentSpace_toRiemannianMetric,
      hgS3, hgReal, ← TauCeti.Manifold.riemannianBundleProd_g,
      ← sphereProdRealMetric_toRiemannianMetric]
  have hgTot_eq : gTot.toRiemannianMetric =
      ((sphereProdRealMetric 3).warpedProdTangentSpace
        (fun q : B' × ℝ ↦ (1 / 2 : ℝ) + sqrtCoshSubHalf 2 q.2)
        hf_smooth hf_ne gF).toRiemannianMetric := by
    rw [hgTot, Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_toRiemannianMetric,
      Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_toRiemannianMetric, hgBase]
  refine ⟨isWarpedProduct_sphere_prod_real 3 F gF hgF hf_smooth hf_ne gTot hgTot_eq,
    fun r ↦ ?_⟩
  have hsc := scalarCurvature_warped_prod_aux 3 F 3 hF
    (sqrtCoshSubHalf_smooth 2) (hasDerivAt_sqrtCoshSubHalf 2)
    (hasDerivAt_sqrtCoshSubHalf' (by norm_num))
    gF hgF hf_smooth hf_ne gTot hgTot_eq r
  have hc_ne : Real.cosh (Real.sqrt 2 * r.1.2) ≠ 0 := (cosh_sqrt_pos 2 r.1.2).ne'
  have hs_ne : Real.sqrt (Real.cosh (Real.sqrt 2 * r.1.2)) ≠ 0 :=
    (sqrt_cosh_sqrt_pos 2 r.1.2).ne'
  have hsq_sqrt : Real.sqrt (Real.cosh (Real.sqrt 2 * r.1.2)) ^ 2 =
      Real.cosh (Real.sqrt 2 * r.1.2) :=
    Real.sq_sqrt (cosh_sqrt_pos 2 r.1.2).le
  have hsq_alpha : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hid : Real.cosh (Real.sqrt 2 * r.1.2) ^ 2 -
      Real.sinh (Real.sqrt 2 * r.1.2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  have hsum_eq : (1 / 2 : ℝ) + sqrtCoshSubHalf 2 r.1.2 =
      Real.sqrt (Real.cosh (Real.sqrt 2 * r.1.2)) := by
    dsimp [sqrtCoshSubHalf]
    ring
  have hsc' : ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) -
      2 * ((3 : ℕ) : ℝ) * sqrtCoshSubHalf'' 2 r.1.2 /
        ((1 / 2 : ℝ) + sqrtCoshSubHalf 2 r.1.2) -
      ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) * sqrtCoshSubHalf' 2 r.1.2 ^ 2 /
        ((1 / 2 : ℝ) + sqrtCoshSubHalf 2 r.1.2) ^ 2 =
      (Module.finrank ℝ ((EuclideanSpace ℝ (Fin 3) × ℝ) × F.Carrier) : ℝ) * 0 := by
    rw [hsum_eq]
    dsimp [sqrtCoshSubHalf', sqrtCoshSubHalf'']
    field_simp
    rw [hsq_sqrt, hsq_alpha]
    have hid2 : Real.sinh (Real.sqrt 2 * r.1.2) ^ 2 =
        Real.cosh (Real.sqrt 2 * r.1.2) ^ 2 - 1 := by
      linarith
    rw [hid2]
    ring
  exact hsc.trans hsc'

private lemma not_isPNDPScalar_of_sqrtCoshSubHalf
    (k : ℕ) (F : DerivedFlatFiber) {a : ℝ} (ha : 0 < a) :
    ¬ IsPNDPScalarSystem (𝓡 k) 𝓘(ℝ, ℝ) (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ℝ F
      (fun _ ↦ 1 / 2) (sqrtCoshSubHalf a) 0 := by
  intro hsys
  rw [isPNDPScalarSystem_iff] at hsys
  rcases hsys with ⟨_, hlap₂, _, _, _⟩
  have h0 := hlap₂ (0 : ℝ)
  rw [laplaceBeltrami_real_eq (hasDerivAt_sqrtCoshSubHalf a)
    (hasDerivAt_sqrtCoshSubHalf' ha.le) 0] at h0
  dsimp [sqrtCoshSubHalf''] at h0
  simp only [mul_zero, Real.cosh_zero, one_pow, mul_one, Real.sqrt_one] at h0
  linarith

private lemma not_isPNDPScalarPositiveDim_of_sqrtCoshSubHalf
    (k : ℕ) (F : DerivedFlatFiber) {a : ℝ} (ha : 0 < a) :
    ¬ IsPNDPScalarPositiveDimSystem (𝓡 k) 𝓘(ℝ, ℝ)
      (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ℝ F
      (fun _ ↦ 1 / 2) (sqrtCoshSubHalf a) 0 := by
  intro hsys
  rw [isPNDPScalarPositiveDimSystem_iff] at hsys
  rcases hsys with ⟨_, hlap₂, _, _, _⟩
  have h0 := hlap₂ (0 : ℝ)
  rw [laplaceBeltrami_real_eq (hasDerivAt_sqrtCoshSubHalf a)
    (hasDerivAt_sqrtCoshSubHalf' ha.le) 0] at h0
  dsimp [sqrtCoshSubHalf''] at h0
  simp only [mul_zero, Real.cosh_zero, one_pow, mul_one, Real.sqrt_one] at h0
  linarith

/-- Counterexample to the literal scalar-curvature converse `R̄ = lam n̄ ⇏ (1*)` / `(1**)`
(`Theorem`, `main.tex` lines 247, 303, 308, and 312) in the positive-virtual-dimension regime
`n - d > 0` with `d = n'`: on `(S³ × ℝ) ×_f (ℝ³ + E)` (`B' = S³`, `n' = 3 = d`, `R' = 6`,
`B̃ = ℝ`, `ñ = 1`, `n - d = 4 - 3 = 1 > 0`, `lam = 0`, `f₁ ≡ 1 / 2 > 0`,
`f₂(y) = √(cosh(√2 y)) - 1 / 2 > 0`, `f(x, y) = √(cosh(√2 y))`), all standing hypotheses of `(1*)`
and `(1**)` hold and the total warped product has `R̄ = 0 = n̄ * 0` everywhere, yet both
`IsPNDPScalarPositiveDimSystem` (`(1*)`) and `IsPNDPScalarSystem` (`(1**)`) fail since
`R' f - Δ' f₁ d = 6 f ≠ 0` and `Δ̃ f₂(0) = 1 ≠ 0`. -/
theorem errata_thm_scalar_total_converse_counterexample :
    let F := DerivedFlatFiber.symmetric 3 (by omega)
    let I₁ := 𝓡 3
    let I₂ := 𝓘(ℝ, ℝ)
    let B' := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    let f₁ : B' → ℝ := fun _ ↦ 1 / 2
    let f₂ : ℝ → ℝ := fun y ↦ Real.sqrt (Real.cosh (Real.sqrt 2 * y)) - 1 / 2
    let gS3 := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I₁) (n := ∞) (F := EuclideanSpace ℝ (Fin 3)) (V := fun x : B' ↦ TangentSpace I₁ x)
    let gReal := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I₂) (n := ∞) (F := ℝ) (V := fun y : ℝ ↦ TangentSpace I₂ y)
    let gF := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := 𝓘(ℝ, F.Carrier)) (n := ∞) (F := F.Carrier)
      (V := fun z : F.Carrier ↦ TangentSpace 𝓘(ℝ, F.Carrier) z)
    let hf_smooth : ContMDiff (I₁.prod I₂) 𝓘(ℝ) ∞ (fun q : B' × ℝ ↦ f₁ q.1 + f₂ q.2) :=
      (contMDiff_const.comp contMDiff_fst).add
        ((((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).sqrt
          (fun y ↦ (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _)).ne')).contMDiff.sub
          contMDiff_const).comp contMDiff_snd)
    let hf_ne : ∀ q : B' × ℝ, f₁ q.1 + f₂ q.2 ≠ 0 := fun q ↦ by
      have hle : (1 : ℝ) ≤ Real.sqrt (Real.cosh (Real.sqrt 2 * q.2)) :=
        Real.one_le_sqrt.mpr (Real.one_le_cosh _)
      dsimp [f₁, f₂]
      linarith
    let gTot := (gS3.prodTangentSpace gReal).warpedProdTangentSpace
      (fun q : B' × ℝ ↦ f₁ q.1 + f₂ q.2) hf_smooth hf_ne gF
    F.baseDim = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
    (F.totalVirtualDim 4 = 1 ∧ (0 : ℤ) < F.totalVirtualDim 4) ∧
    IsEinsteinWithConst I₂ ℝ 0 ∧
    ((∀ x : B', 0 < f₁ x) ∧ (∀ y : ℝ, 0 < f₂ y)) ∧
    (let _ : RiemannianBundle (fun q : B' × ℝ ↦ TangentSpace (I₁.prod I₂) q) :=
        TauCeti.Manifold.instRiemannianBundleProd
     let _ : RiemannianBundle (fun r : (B' × ℝ) × F.Carrier ↦
        TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r) :=
      ⟨gTot.toRiemannianMetric⟩
     let _ : IsContMDiffRiemannianBundle ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) 1
        ((EuclideanSpace ℝ (Fin 3) × ℝ) × F.Carrier)
        (fun r : (B' × ℝ) × F.Carrier ↦
          TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r) :=
      (Bundle.instIsContMDiffRiemannianBundle gTot).of_le (by simp)
     let _ : IsContMDiffRiemannianBundle ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) ∞
        ((EuclideanSpace ℝ (Fin 3) × ℝ) × F.Carrier)
        (fun r : (B' × ℝ) × F.Carrier ↦
          TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r) :=
      Bundle.instIsContMDiffRiemannianBundle gTot
     IsWarpedProduct (I₁.prod I₂) 𝓘(ℝ, F.Carrier) F.Carrier
       (fun q : B' × ℝ ↦ f₁ q.1 + f₂ q.2) ∧
     ∀ r : (B' × ℝ) × F.Carrier,
       (leviCivitaConnection ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier))
         ((B' × ℝ) × F.Carrier)).scalarCurvature r =
         (Module.finrank ℝ ((EuclideanSpace ℝ (Fin 3) × ℝ) × F.Carrier) : ℝ) * 0) ∧
    ¬ IsPNDPScalarPositiveDimSystem I₁ I₂ B' ℝ F f₁ f₂ 0 ∧
    ¬ IsPNDPScalarSystem I₁ I₂ B' ℝ F f₁ f₂ 0 := by
  intro F I₁ I₂ B' f₁ f₂ gS3 gReal gF hf_smooth hf_ne gTot
  refine ⟨by simp [F], ⟨by simp [F], by simp [F]⟩, isEinsteinWithConst_real_zero,
    ⟨fun _ ↦ by norm_num, fun y ↦ sqrtCoshSubHalf_pos 2 y⟩,
    positiveVdimConverse_warped_and_scalar F (DerivedFlatFiber.baseDim_symmetric 3 (by omega))
      gS3 gReal gF toRiemannianMetric_ofIsContMDiffRiemannianBundle
      toRiemannianMetric_ofIsContMDiffRiemannianBundle
      toRiemannianMetric_ofIsContMDiffRiemannianBundle hf_smooth hf_ne gTot rfl,
    not_isPNDPScalarPositiveDim_of_sqrtCoshSubHalf 3 F (by norm_num),
    not_isPNDPScalar_of_sqrtCoshSubHalf 3 F (by norm_num)⟩

end PositiveVdimConverse

section ZeroVdimConverse

local instance instFactFinrankEuclid3Total :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

private lemma zeroVdimConverse_warped_and_scalar
    (F : DerivedFlatFiber) (hF : F.baseDim = 3)
    (gS2 : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x))
    (gReal : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun y : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) y))
    (gF : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F.Carrier) ∞ F.Carrier
      (fun z : F.Carrier ↦ TangentSpace 𝓘(ℝ, F.Carrier) z))
    (hgS2 : gS2.toRiemannianMetric = RiemannianBundle.g)
    (hgReal : gReal.toRiemannianMetric = RiemannianBundle.g)
    (hgF : gF.toRiemannianMetric = RiemannianBundle.g)
    (hf_smooth : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ ↦
        (1 / 2 : ℝ) + sqrtCoshSubHalf (2 / 3) q.2))
    (hf_ne : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
      (1 / 2 : ℝ) + sqrtCoshSubHalf (2 / 3) q.2 ≠ 0)
    (gTot : Bundle.ContMDiffRiemannianMetric
      (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) ∞
      ((EuclideanSpace ℝ (Fin 2) × ℝ) × F.Carrier)
      (fun r : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) × F.Carrier ↦
        TangentSpace (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r))
    (hgTot : gTot = (gS2.prodTangentSpace gReal).warpedProdTangentSpace
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ ↦
        (1 / 2 : ℝ) + sqrtCoshSubHalf (2 / 3) q.2)
      hf_smooth hf_ne gF) :
    let _ : RiemannianBundle
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ ↦
          TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q) :=
      TauCeti.Manifold.instRiemannianBundleProd
    let _ : RiemannianBundle
        (fun r : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) × F.Carrier ↦
          TangentSpace (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r) :=
      ⟨gTot.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle
        (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) 1
        ((EuclideanSpace ℝ (Fin 2) × ℝ) × F.Carrier)
        (fun r : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) × F.Carrier ↦
          TangentSpace (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r) :=
      (Bundle.instIsContMDiffRiemannianBundle gTot).of_le (by simp)
    let _ : IsContMDiffRiemannianBundle
        (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) ∞
        ((EuclideanSpace ℝ (Fin 2) × ℝ) × F.Carrier)
        (fun r : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) × F.Carrier ↦
          TangentSpace (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier)) r) :=
      Bundle.instIsContMDiffRiemannianBundle gTot
    IsWarpedProduct ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F.Carrier) F.Carrier
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ ↦
        (1 / 2 : ℝ) + sqrtCoshSubHalf (2 / 3) q.2) ∧
    ∀ r : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) × F.Carrier,
      (leviCivitaConnection (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F.Carrier))
        ((sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) × F.Carrier)).scalarCurvature r =
        (Module.finrank ℝ ((EuclideanSpace ℝ (Fin 2) × ℝ) × F.Carrier) : ℝ) * 0 := by
  intro _ _ _ _
  let B' := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let _ := TauCeti.Manifold.instRiemannianBundleProd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (M := B') (N := ℝ)
  let _ := TauCeti.Manifold.instIsContMDiffRiemannianBundleProd (n := ∞)
    (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (M := B') (N := ℝ)
  have hgBase : (gS2.prodTangentSpace gReal).toRiemannianMetric =
      (sphereProdRealMetric 2).toRiemannianMetric := by
    rw [Bundle.ContMDiffRiemannianMetric.prodTangentSpace_toRiemannianMetric,
      hgS2, hgReal, ← TauCeti.Manifold.riemannianBundleProd_g,
      ← sphereProdRealMetric_toRiemannianMetric]
  have hgTot_eq : gTot.toRiemannianMetric =
      ((sphereProdRealMetric 2).warpedProdTangentSpace
        (fun q : B' × ℝ ↦ (1 / 2 : ℝ) + sqrtCoshSubHalf (2 / 3) q.2)
        hf_smooth hf_ne gF).toRiemannianMetric := by
    rw [hgTot, Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_toRiemannianMetric,
      Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_toRiemannianMetric, hgBase]
  refine ⟨isWarpedProduct_sphere_prod_real 2 F gF hgF hf_smooth hf_ne gTot hgTot_eq,
    fun r ↦ ?_⟩
  have hsc := scalarCurvature_warped_prod_aux 2 F 3 hF
    (sqrtCoshSubHalf_smooth (2 / 3)) (hasDerivAt_sqrtCoshSubHalf (2 / 3))
    (hasDerivAt_sqrtCoshSubHalf' (by norm_num))
    gF hgF hf_smooth hf_ne gTot hgTot_eq r
  have hc_ne : Real.cosh (Real.sqrt (2 / 3) * r.1.2) ≠ 0 := (cosh_sqrt_pos (2 / 3) r.1.2).ne'
  have hs_ne : Real.sqrt (Real.cosh (Real.sqrt (2 / 3) * r.1.2)) ≠ 0 :=
    (sqrt_cosh_sqrt_pos (2 / 3) r.1.2).ne'
  have hsq_sqrt : Real.sqrt (Real.cosh (Real.sqrt (2 / 3) * r.1.2)) ^ 2 =
      Real.cosh (Real.sqrt (2 / 3) * r.1.2) :=
    Real.sq_sqrt (cosh_sqrt_pos (2 / 3) r.1.2).le
  have hsq_alpha : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hid : Real.cosh (Real.sqrt (2 / 3) * r.1.2) ^ 2 -
      Real.sinh (Real.sqrt (2 / 3) * r.1.2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  have hsum_eq : (1 / 2 : ℝ) + sqrtCoshSubHalf (2 / 3) r.1.2 =
      Real.sqrt (Real.cosh (Real.sqrt (2 / 3) * r.1.2)) := by
    dsimp [sqrtCoshSubHalf]
    ring
  have hsc' : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) -
      2 * ((3 : ℕ) : ℝ) * sqrtCoshSubHalf'' (2 / 3) r.1.2 /
        ((1 / 2 : ℝ) + sqrtCoshSubHalf (2 / 3) r.1.2) -
      ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) * sqrtCoshSubHalf' (2 / 3) r.1.2 ^ 2 /
        ((1 / 2 : ℝ) + sqrtCoshSubHalf (2 / 3) r.1.2) ^ 2 =
      (Module.finrank ℝ ((EuclideanSpace ℝ (Fin 2) × ℝ) × F.Carrier) : ℝ) * 0 := by
    rw [hsum_eq]
    dsimp [sqrtCoshSubHalf', sqrtCoshSubHalf'']
    field_simp
    rw [hsq_sqrt, hsq_alpha]
    have hid2 : Real.sinh (Real.sqrt (2 / 3) * r.1.2) ^ 2 =
        Real.cosh (Real.sqrt (2 / 3) * r.1.2) ^ 2 - 1 := by
      linarith
    rw [hid2]
    ring
  exact hsc.trans hsc'

/-- Counterexample to the literal scalar-curvature converse `R̄ = lam n̄ ⇏ (1**)`
(`Theorem`, `main.tex` lines 298 and 303) in the exact `n - d = 0` regime: on
`(S² × ℝ) ×_f (ℝ³ + E)` (`n' = 2`, `ñ = 1`, `d = 3`, `n - d = 0`, `lam = 0`) with
`f₁ ≡ 1 / 2 > 0` and `f₂(y) = √(cosh(√(2/3) y)) - 1 / 2 > 0`
(`f(x, y) = √(cosh(√(2/3) y)) ≥ 1`), all standing hypotheses of `(1**)` hold and the total
warped product has `R̄ = 0 = n̄ * 0` everywhere, while `IsPNDPScalarSystem` (`(1**)`) fails
since `R' f - Δ' f₁ d = 2 f ≠ 0` and `Δ̃ f₂(0) = 1 / 3 ≠ 0`. -/
theorem errata_thm_scalar_zero_vdim_converse_counterexample :
    let F := DerivedFlatFiber.symmetric 3 (by omega)
    let I₁ := 𝓡 2
    let I₂ := 𝓘(ℝ, ℝ)
    let B' := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let f₁ : B' → ℝ := fun _ ↦ 1 / 2
    let f₂ : ℝ → ℝ := fun y ↦ Real.sqrt (Real.cosh (Real.sqrt (2 / 3) * y)) - 1 / 2
    let gS2 := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I₁) (n := ∞) (F := EuclideanSpace ℝ (Fin 2)) (V := fun x : B' ↦ TangentSpace I₁ x)
    let gReal := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I₂) (n := ∞) (F := ℝ) (V := fun y : ℝ ↦ TangentSpace I₂ y)
    let gF := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := 𝓘(ℝ, F.Carrier)) (n := ∞) (F := F.Carrier)
      (V := fun z : F.Carrier ↦ TangentSpace 𝓘(ℝ, F.Carrier) z)
    let hf_smooth : ContMDiff (I₁.prod I₂) 𝓘(ℝ) ∞ (fun q : B' × ℝ ↦ f₁ q.1 + f₂ q.2) :=
      (contMDiff_const.comp contMDiff_fst).add
        ((((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).sqrt
          (fun y ↦ (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _)).ne')).contMDiff.sub
          contMDiff_const).comp contMDiff_snd)
    let hf_ne : ∀ q : B' × ℝ, f₁ q.1 + f₂ q.2 ≠ 0 := fun q ↦ by
      have hle : (1 : ℝ) ≤ Real.sqrt (Real.cosh (Real.sqrt (2 / 3) * q.2)) :=
        Real.one_le_sqrt.mpr (Real.one_le_cosh _)
      dsimp [f₁, f₂]
      linarith
    let gTot := (gS2.prodTangentSpace gReal).warpedProdTangentSpace
      (fun q : B' × ℝ ↦ f₁ q.1 + f₂ q.2) hf_smooth hf_ne gF
    F.totalVirtualDim 3 = 0 ∧
    IsEinsteinWithConst I₂ ℝ 0 ∧
    ((∀ x : B', 0 < f₁ x) ∧ (∀ y : ℝ, 0 < f₂ y)) ∧
    (let _ : RiemannianBundle (fun q : B' × ℝ ↦ TangentSpace (I₁.prod I₂) q) :=
        TauCeti.Manifold.instRiemannianBundleProd
     let _ : RiemannianBundle (fun r : (B' × ℝ) × F.Carrier ↦
        TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r) :=
      ⟨gTot.toRiemannianMetric⟩
     let _ : IsContMDiffRiemannianBundle ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) 1
        ((EuclideanSpace ℝ (Fin 2) × ℝ) × F.Carrier)
        (fun r : (B' × ℝ) × F.Carrier ↦
          TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r) :=
      (Bundle.instIsContMDiffRiemannianBundle gTot).of_le (by simp)
     let _ : IsContMDiffRiemannianBundle ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) ∞
        ((EuclideanSpace ℝ (Fin 2) × ℝ) × F.Carrier)
        (fun r : (B' × ℝ) × F.Carrier ↦
          TangentSpace ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier)) r) :=
      Bundle.instIsContMDiffRiemannianBundle gTot
     IsWarpedProduct (I₁.prod I₂) 𝓘(ℝ, F.Carrier) F.Carrier
       (fun q : B' × ℝ ↦ f₁ q.1 + f₂ q.2) ∧
     ∀ r : (B' × ℝ) × F.Carrier,
       (leviCivitaConnection ((I₁.prod I₂).prod 𝓘(ℝ, F.Carrier))
         ((B' × ℝ) × F.Carrier)).scalarCurvature r =
         (Module.finrank ℝ ((EuclideanSpace ℝ (Fin 2) × ℝ) × F.Carrier) : ℝ) * 0) ∧
    ¬ IsPNDPScalarSystem I₁ I₂ B' ℝ F f₁ f₂ 0 := by
  intro F I₁ I₂ B' f₁ f₂ gS2 gReal gF hf_smooth hf_ne gTot
  refine ⟨by simp [F], isEinsteinWithConst_real_zero,
    ⟨fun _ ↦ by norm_num, fun y ↦ sqrtCoshSubHalf_pos (2 / 3) y⟩,
    zeroVdimConverse_warped_and_scalar F (DerivedFlatFiber.baseDim_symmetric 3 (by omega))
      gS2 gReal gF toRiemannianMetric_ofIsContMDiffRiemannianBundle
      toRiemannianMetric_ofIsContMDiffRiemannianBundle
      toRiemannianMetric_ofIsContMDiffRiemannianBundle hf_smooth hf_ne gTot rfl,
    not_isPNDPScalar_of_sqrtCoshSubHalf 2 F (by norm_num)⟩

end ZeroVdimConverse

end ScalarTotalConverseCounterexample

section SchwarzschildRedshiftSign

/-- Refutation of the Schwarzschild redshift sign (`Section 4`, `main.tex` line 485): on the
exterior domain `M > 0` and `r > 2M` (where `b(r) = 2M` in `Applications.lean`), the logarithm
argument `2M / r - 1` in `Φ(r) = (1 / 2) ln((2M / r) - 1)` is strictly negative
(`2M / r - 1 < 0`), while its negation `-(2M / r - 1) = 1 - 2M / r` is strictly positive,
reversing the Lorentzian time-component sign `-e^{2Φ(r)}`. -/
theorem errata_schwarzschild_redshift_sign {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    2 * M / r - 1 < 0 ∧ -(2 * M / r - 1) = 1 - 2 * M / r ∧ 0 < 1 - 2 * M / r := by
  have hr_pos : 0 < r := by linarith
  have hlt : 2 * M / r < 1 := (div_lt_one hr_pos).mpr hr
  refine ⟨by linarith, by ring, by linarith⟩

end SchwarzschildRedshiftSign

end Papers.arxiv_2102_09240

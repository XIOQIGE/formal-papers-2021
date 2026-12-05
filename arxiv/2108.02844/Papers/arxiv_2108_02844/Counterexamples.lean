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
public import Papers.arxiv_2108_02844.GradientEstimate
public import Papers.arxiv_2108_02844.AdjointMaxPrinciple
public import Papers.arxiv_2108_02844.HyperbolicGroup
import Papers.arxiv_2108_02844.HyperbolicTheorem

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.UnitInterval
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Counterexamples and Non-Vacuity Witnesses on Hyperbolic Space `ℍ²`

This module formalizes four genuine-carrier counterexamples on
`UpperHalfSpace (EuclideanSpace ℝ (Fin 1))` (`ℍ²`, equipped with its Iwasawa `AN` Lie group
structure and left-invariant metric) establishing necessity of each side condition documented in
`Papers/arxiv_2108_02844/README.md` (`## Formalization Notes`), together with joint intended-domain
non-vacuity witnesses for all main theorems and propositions.

## Main declarations

* `counterexample_lemma2_rightTransNorm_ne_adjointNorm`: `R(g) = 1 ≠ 2 = ‖Ad_g‖` at
  `g = (0, 2) ∈ ℍ²`.
* `counterexample_theorem2_without_addConstInvariant`: geometric left-invariant comparison PDE
  failing `IsAddConstInvariantPDE` and violating the boundary gradient estimates on `B_{1/20}(1)`.
* `counterexample_theorem2_single_factor_without_one_mem`: bounded `C¹` ellipse `Ω` (`1 ∉ Ω`)
  violating `sup_{Ω ∪ Ω⁻¹} ‖Ad_g‖ * sup_{∂Ω} ‖∇ u‖ < sup_Ω ‖∇ u‖`.
* `counterexample_prop1_unbounded_domain`: unbounded open exterior `Λ = (closedBall 1 1)ᶜ ⊂ ℍ²`.
* `nonvacuous_theorem2_upperHalfSpace`, `nonvacuous_proposition1_upperHalfSpace`,
  `nonvacuous_proposition2_upperHalfSpace`, `nonvacuous_corollary1_upperHalfSpace`,
  `nonvacuous_theorem1_part1_upperHalfSpace`: joint intended-domain witnesses on `ℍ²`.

## Source correspondence

* `Papers/arxiv_2108_02844/README.md` (`## Formalization Notes`) and
  `main.tex` (`arXiv:2108.02844v1`): `\label{RAd}` (331–350),
  `\label{mpg}`/`\label{max}` (219–230, 435–481), `\label{ad}` (503–524),
  `\label{norad}`/`\label{nad}`, `\label{hyp}`.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Manifold Pointwise
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Papers.arxiv_2108_02844
open scoped Papers.arxiv_2108_02844

/-! ### 1. Private Hyperbolic–Euclidean Calculus Bridge on `ℍ²` -/

private abbrev E₁ := EuclideanSpace ℝ (Fin 1)
private abbrev P₂ := WithLp 2 (E₁ × ℝ)
private abbrev J₂ := 𝓘(ℝ, P₂)
private abbrev H₂ := UpperHalfSpace E₁

private def xCoordCLM : P₂ →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1)).comp (WithLp.fstL 2 ℝ E₁ ℝ)
private def yCoordCLM : P₂ →L[ℝ] ℝ := WithLp.sndL 2 ℝ E₁ ℝ
@[simp] private theorem xCoordCLM_apply (p : P₂) : xCoordCLM p = p.fst 0 := rfl
@[simp] private theorem yCoordCLM_apply (p : P₂) : yCoordCLM p = p.snd := rfl
private def e₀ : P₂ := WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) 1, (0 : ℝ))
private def e₁ : P₂ := WithLp.toLp 2 ((0 : E₁), (1 : ℝ))
private theorem inner_e₀_apply (v : P₂) : ⟪e₀, v⟫_ℝ = v.fst 0 := by
  simp [e₀, WithLp.prod_inner_apply, EuclideanSpace.inner_single_left]
private theorem inner_e₁_apply (v : P₂) : ⟪e₁, v⟫_ℝ = v.snd := by
  simp [e₁, WithLp.prod_inner_apply]
private theorem decomp_P₂ (v : P₂) : v = (v.fst 0) • e₀ + v.snd • e₁ := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ ℝ).injective; ext i
  · rw [Fin.eq_zero i]; simp [e₀, e₁]
  · simp [e₀, e₁]
private def b₂ : OrthonormalBasis (Fin 2) ℝ P₂ :=
  OrthonormalBasis.mk (v := ![e₀, e₁])
    (orthonormal_iff_ite.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [WithLp.prod_inner_apply, e₀, e₁])
    fun v _ ↦ decomp_P₂ v ▸ Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
@[simp] private theorem b₂_zero : b₂ 0 = e₀ := by simp [b₂]
@[simp] private theorem b₂_one : b₂ 1 = e₁ := by simp [b₂]
private theorem finrank_P₂ : Module.finrank ℝ P₂ = 2 := by
  rw [(WithLp.linearEquiv 2 ℝ (E₁ × ℝ)).finrank_eq, Module.finrank_prod,
    finrank_euclideanSpace_fin, Module.finrank_self]

private theorem gradient_eq_smul_add_of_hasFDerivAt {f : P₂ → ℝ} {p : P₂} {fx fy : ℝ}
    (hf : HasFDerivAt f (fx • xCoordCLM + fy • yCoordCLM) p) : ∇ f p = fx • e₀ + fy • e₁ := by
  apply ext_inner_right ℝ; intro v
  simp only [inner_gradient_left, hf.fderiv, add_apply, smul_apply, smul_eq_mul, xCoordCLM_apply,
    yCoordCLM_apply, inner_add_left, real_inner_smul_left, inner_e₀_apply, inner_e₁_apply]

private theorem norm_smul_e₀_add_smul_e₁ (a b : ℝ) : ‖a • e₀ + b • e₁‖ = √(a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
  congr 1; simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_e₀_apply, inner_e₁_apply]
  change a * (a * e₀.fst 0) + a * (b * e₁.fst 0) + (b * (a * e₀.snd) + b * (b * e₁.snd)) = _
  simp [e₀, e₁]; ring

private theorem uhs_mfderiv_coe (p : H₂) (v : TangentSpace J₂ p) :
    tangentSpaceCastModel J₂ (p : P₂) (mfderiv J₂ J₂ (UpperHalfSpace.coe : H₂ → P₂) p v) =
      tangentSpaceCastModel J₂ p v := by
  have hev : (writtenInExtChartAt J₂ J₂ p (UpperHalfSpace.coe : H₂ → P₂) : P₂ → P₂) =ᶠ[𝓝
      (extChartAt J₂ p p)] fun z : P₂ ↦ z := by
    filter_upwards [extChartAt_target_mem_nhds p] with z hz
    dsimp only [writtenInExtChartAt, Function.comp_apply]
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    have hxt : (((extChartAt J₂ p).symm z : H₂) : P₂) =
        extChartAt J₂ p ((extChartAt J₂ p).symm z) := by
      simp [extChartAt, OpenPartialHomeomorph.extend]
    exact hxt.trans ((extChartAt J₂ p).right_inv hz)
  rw [((UpperHalfSpace.contMDiff_coe (E := E₁)).mdifferentiableAt (by simp)
    ).tangentSpaceCastModel_mfderiv_apply v, hev.fderiv_eq, fderiv_fun_id,
    ContinuousLinearMap.id_apply]

private theorem uhs_isInvertible_mfderiv_coe (p : H₂) :
    (mfderiv J₂ J₂ (UpperHalfSpace.coe : H₂ → P₂) p).IsInvertible :=
  ⟨(tangentSpaceCastModel J₂ p).trans (tangentSpaceCastModel J₂ (p : P₂)).symm, by
    ext v; exact (tangentSpaceCastModel J₂ (p : P₂)).injective
      (by simpa using (uhs_mfderiv_coe p v).symm)⟩

private theorem uhs_gradient_comp_coe {f : P₂ → ℝ} {p : H₂} (hf : DifferentiableAt ℝ f (p : P₂)) :
    tangentSpaceCastModel J₂ p (mgradient J₂ (f ∘ UpperHalfSpace.coe) p) =
      (UpperHalfSpace.height p ^ 2) • ∇ f (p : P₂) := by
  apply (tangentSpaceCastModel J₂ p).symm.injective; rw [ContinuousLinearEquiv.symm_apply_apply]
  refine (eq_mgradient_iff.mpr fun v ↦ ?_).symm
  rw [UpperHalfSpace.inner_def, ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_left,
    inner_gradient_left, mul_div_cancel_left₀ _ (pow_ne_zero 2 (UpperHalfSpace.height_pos p).ne'),
    mvfderiv_comp_apply p hf.mdifferentiableAt
      ((UpperHalfSpace.contMDiff_coe (E := E₁)).mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
  congr 1; exact (uhs_mfderiv_coe p v).symm

private theorem uhs_norm_mgradient_eq {f : P₂ → ℝ} {p : H₂} {fx fy : ℝ}
    (hf : HasFDerivAt f (fx • xCoordCLM + fy • yCoordCLM) (p : P₂)) :
    ‖mgradient J₂ (f ∘ UpperHalfSpace.coe) p‖ = UpperHalfSpace.height p * √(fx ^ 2 + fy ^ 2) := by
  rw [UpperHalfSpace.norm_def, uhs_gradient_comp_coe hf.differentiableAt, norm_smul,
    Real.norm_of_nonneg (sq_nonneg _), sq, mul_assoc,
    mul_div_cancel_left₀ _ (UpperHalfSpace.height_pos p).ne',
    gradient_eq_smul_add_of_hasFDerivAt hf, norm_smul_e₀_add_smul_e₁]

private def eucUHS : ContMDiffRiemannianMetric J₂ ∞ P₂ (fun x : H₂ ↦ TangentSpace J₂ x) :=
  ((riemannianMetricVectorSpace P₂).ofLE (m := (∞ : ℕ∞ω)) le_top).pullback UpperHalfSpace.coe
    ((UpperHalfSpace.contMDiff_coe (E := E₁)).of_le le_top)
    fun x ↦ (uhs_isInvertible_mfderiv_coe x).injective

private def rescaledEucUHS : ContMDiffRiemannianMetric J₂ ∞ P₂ (fun x : H₂ ↦ TangentSpace J₂ x) :=
  eucUHS.rescale (fun x : H₂ ↦ (UpperHalfSpace.height x ^ 2)⁻¹)
    ((UpperHalfSpace.contMDiff_inv_height_sq (E := E₁)).of_le le_top)
    fun x ↦ inv_pos.mpr (pow_pos (UpperHalfSpace.height_pos x) 2)

private theorem uhs_laplaceBeltrami_comp_coe {f : P₂ → ℝ} {p : H₂}
    (hf : ContDiffAt ℝ 2 f (p : P₂)) :
    laplaceBeltrami J₂ (f ∘ UpperHalfSpace.coe) p = UpperHalfSpace.height p ^ 2 * Δ f (p : P₂) := by
  have hcoe_cd : ContMDiff J₂ J₂ ((∞ : ℕ∞ω) + 1) (UpperHalfSpace.coe : H₂ → P₂) :=
    (UpperHalfSpace.contMDiff_coe (E := E₁)).of_le le_top
  have hres := eucUHS.laplaceBeltrami_rescale (n := (∞ : ℕ∞ω)) (by norm_num)
    ((UpperHalfSpace.contMDiff_inv_height_sq (E := E₁)).of_le le_top)
    (fun x ↦ inv_pos.mpr (pow_pos (UpperHalfSpace.height_pos x) 2))
    ((contMDiffAt_iff_contDiffAt.mpr hf).comp p ((hcoe_cd p).of_le (by simp)))
  have hisom := ((riemannianMetricVectorSpace P₂).ofLE (m := (∞ : ℕ∞ω))
    le_top).isLocalRiemannianIsometry_pullback_of_isInvertible hcoe_cd uhs_isInvertible_mfderiv_coe
  have hcomp_euc :
      (let _ : RiemannianBundle (fun x : H₂ ↦ TangentSpace J₂ x) := ⟨eucUHS.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle J₂ 1 P₂ (fun x : H₂ ↦ TangentSpace J₂ x) :=
         IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by norm_num)
       laplaceBeltrami J₂ (f ∘ UpperHalfSpace.coe) p) = Δ f (p : P₂) := by
    let _ : RiemannianBundle (fun x : H₂ ↦ TangentSpace J₂ x) := ⟨eucUHS.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle J₂ 1 P₂ (fun x : H₂ ↦ TangentSpace J₂ x) :=
      IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by norm_num)
    let _ : RiemannianBundle (fun x : P₂ ↦ TangentSpace J₂ x) :=
      ⟨((riemannianMetricVectorSpace P₂).ofLE (m := (∞ : ℕ∞ω)) le_top).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle J₂ 1 P₂ (fun x : P₂ ↦ TangentSpace J₂ x) :=
      IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by norm_num)
    exact (hisom.laplaceBeltrami_comp (contMDiffAt_iff_contDiffAt.mpr hf)).trans
      (TauCeti.Manifold.laplaceBeltrami_eq_laplacian_of_eq
        (Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ le_top)
        ((hf.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
  have hg : rescaledEucUHS = (UpperHalfSpace.riemannianMetric (E := E₁)).ofLE le_top := by
    ext x v w
    rw [Bundle.ContMDiffRiemannianMetric.ofLE_inner, UpperHalfSpace.riemannianMetric_inner,
      rescaledEucUHS, Bundle.ContMDiffRiemannianMetric.rescale_inner, eucUHS,
      Bundle.ContMDiffRiemannianMetric.pullback_inner,
      Bundle.ContMDiffRiemannianMetric.ofLE_inner, div_eq_inv_mul]
    congr 1; exact congrArg₂ (inner ℝ) (uhs_mfderiv_coe x v) (uhs_mfderiv_coe x w)
  have hsub : ∀ g₁ g₂ : RiemannianMetric (fun x : H₂ ↦ TangentSpace J₂ x), g₁ = g₂ →
      ∀ (c₁ : let _ : RiemannianBundle (fun x : H₂ ↦ TangentSpace J₂ x) := ⟨g₁⟩
              IsContMDiffRiemannianBundle J₂ 1 P₂ (fun x : H₂ ↦ TangentSpace J₂ x))
        (c₂ : let _ : RiemannianBundle (fun x : H₂ ↦ TangentSpace J₂ x) := ⟨g₂⟩
              IsContMDiffRiemannianBundle J₂ 1 P₂ (fun x : H₂ ↦ TangentSpace J₂ x)),
        (let _ : RiemannianBundle (fun x : H₂ ↦ TangentSpace J₂ x) := ⟨g₁⟩
         let _ := c₁; laplaceBeltrami J₂ (f ∘ UpperHalfSpace.coe) p) =
        (let _ : RiemannianBundle (fun x : H₂ ↦ TangentSpace J₂ x) := ⟨g₂⟩
         let _ := c₂; laplaceBeltrami J₂ (f ∘ UpperHalfSpace.coe) p) := by rintro g₁ _ rfl _ _; rfl
  refine (hsub _ _ (UpperHalfSpace.riemannianBundle_g.trans
    ((congrArg Bundle.ContMDiffRiemannianMetric.toRiemannianMetric hg).trans
      (Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ le_top)).symm) _ _).trans
    (hres.trans ?_)
  rw [show (Module.finrank ℝ P₂ : ℝ) - 2 = 0 by rw [finrank_P₂]; norm_num, hcomp_euc, zero_div,
    zero_mul, add_zero, inv_inv]

private theorem uhs_adjointNorm_le (p : H₂) :
    adjointNorm J₂ p ≤ √(UpperHalfSpace.height p ^ 2 + (p : P₂).fst 0 ^ 2 + 1) := by
  rw [adjointNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun X ↦ ?_
  set v := tangentSpaceCastModel J₂ (1 : H₂) X; set a := v.fst 0; set b := v.snd
  have hX_sq : ‖X‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [UpperHalfSpace.norm_def, height_one_upperHalfSpace, div_one, WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq]; simp [a, b, v, Real.norm_eq_abs, sq_abs]
  have hAd_sq : ‖adjointMap J₂ p X‖ ^ 2 =
      (UpperHalfSpace.height p * a - b * (p : P₂).fst 0) ^ 2 + b ^ 2 := by
    rw [norm_sq_adjointMap_upperHalfSpace, EuclideanSpace.norm_sq_eq]
    simp [a, b, v, Real.norm_eq_abs, sq_abs]
  exact (abs_le_of_sq_le_sq' (by
    rw [mul_pow, Real.sq_sqrt (by positivity), hX_sq, hAd_sq]
    nlinarith [sq_nonneg ((p : P₂).fst 0 * a + UpperHalfSpace.height p * b),
      sq_nonneg ((p : P₂).fst 0), sq_nonneg (UpperHalfSpace.height p), sq_nonneg a])
    (by positivity)).2

private theorem uhs_bounded_of_height_fst_bounds {S : Set H₂} {ymin ymax M : ℝ} (hymin : 0 < ymin)
    (hS : ∀ p ∈ S, ymin ≤ UpperHalfSpace.height p ∧ UpperHalfSpace.height p ≤ ymax ∧
      |(p : P₂).fst 0| ≤ M) : Bornology.IsBounded S := by
  set R : ℝ := max ((M ^ 2 + ymax ^ 2 + 1) / (2 * ymin)) 1
  refine (Metric.isBounded_closedBall (x := (1 : H₂)) (r := 2 * R)).subset fun p hp ↦ ?_
  obtain ⟨hlo, hhi, hx⟩ := hS p hp; have hp_pos := UpperHalfSpace.height_pos p
  have hfst_sq : ‖(p : P₂).fst‖ ^ 2 ≤ M ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simpa [Real.norm_eq_abs, sq_abs] using sq_le_sq' (by linarith [abs_nonneg ((p : P₂).fst 0)]) hx
  have hy_sq : UpperHalfSpace.height p ^ 2 ≤ ymax ^ 2 := sq_le_sq' (by linarith) hhi
  have hcosh_le : Real.cosh (dist (1 : H₂) p) ≤ R := by
    rw [cosh_dist_one_upperHalfSpace]
    exact (div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)).trans
      (le_max_left _ _)
  have := Real.cosh_eq (dist (1 : H₂) p); have := Real.exp_pos (-dist (1 : H₂) p)
  rw [Metric.mem_closedBall, dist_comm]; linarith [Real.add_one_le_exp (dist (1 : H₂) p)]

private theorem uhs_isBoundedC1Domain_ellipse {cx cy rx ry : ℝ} (hrx : 0 < rx) (hry : 0 < ry)
    (hpos : ry < cy) :
    IsBoundedC1Domain J₂ {p : H₂ | (((p : P₂).fst 0 - cx) / rx) ^ 2 +
      ((UpperHalfSpace.height p - cy) / ry) ^ 2 < 1} := by
  set Ω : Set H₂ := {p : H₂ | (((p : P₂).fst 0 - cx) / rx) ^ 2 +
    ((UpperHalfSpace.height p - cy) / ry) ^ 2 < 1}
  set ρ_amb : P₂ → ℝ := fun q ↦ ((q.fst 0 - cx) / rx) ^ 2 + ((q.snd - cy) / ry) ^ 2 - 1
  set ρ : H₂ → ℝ := ρ_amb ∘ UpperHalfSpace.coe
  have hρ_cd : ContDiff ℝ 1 ρ_amb :=
    ((((xCoordCLM.contDiff.sub contDiff_const).div_const rx).of_le le_top).pow 2).add
      ((((yCoordCLM.contDiff.sub contDiff_const).div_const ry).of_le le_top).pow 2) |>.sub
      contDiff_const
  have hρ_cmd : ContMDiff J₂ 𝓘(ℝ) 1 ρ :=
    (contMDiff_iff_contDiff.mpr hρ_cd).comp ((UpperHalfSpace.contMDiff_coe (E := E₁)).of_le le_top)
  have hΩ_eq : Ω = {p : H₂ | ρ p < 0} := by ext p; simp [Ω, ρ, ρ_amb, UpperHalfSpace.snd_coe]
  have hΩ_open : IsOpen Ω := hΩ_eq ▸ isOpen_lt hρ_cmd.continuous continuous_const
  have hρ_fderiv : ∀ q : P₂, HasFDerivAt ρ_amb ((2 * (q.fst 0 - cx) / rx ^ 2) • xCoordCLM +
      (2 * (q.snd - cy) / ry ^ 2) • yCoordCLM) q := fun q ↦ by
    have hx1 : HasFDerivAt (fun p : P₂ ↦ (p.fst 0 - cx) / rx) (rx⁻¹ • xCoordCLM) q := by
      simpa [div_eq_mul_inv] using (xCoordCLM.hasFDerivAt.sub_const cx).mul_const rx⁻¹
    have hy1 : HasFDerivAt (fun p : P₂ ↦ (p.snd - cy) / ry) (ry⁻¹ • yCoordCLM) q := by
      simpa [div_eq_mul_inv] using (yCoordCLM.hasFDerivAt.sub_const cy).mul_const ry⁻¹
    refine (((hx1.pow 2).add (hy1.pow 2)).sub_const (1 : ℝ)).congr_fderiv ?_
    ext v; simp [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul]; ring
  have hC1 : IsC1OpenSubset J₂ Ω := by
    refine (isC1OpenSubset_iff J₂).mpr ⟨hΩ_open, fun p₀ hp₀ ↦
      ⟨univ, ρ, isOpen_univ, mem_univ p₀, hρ_cmd.contMDiffOn, ?_,
        by ext p; simp [Ω, ρ, ρ_amb, hΩ_eq]⟩⟩
    have hzero : ρ p₀ = 0 := le_antisymm
      ((closure_minimal (fun p hp ↦ le_of_lt (show p ∈ {p | ρ p < 0} from hΩ_eq ▸ hp))
        (isClosed_le hρ_cmd.continuous continuous_const)) hp₀.1)
      (by by_contra hlt; push Not at hlt
          exact (hΩ_open.interior_eq ▸ hp₀.2) (hΩ_eq ▸ (hlt : p₀ ∈ {p | ρ p < 0})))
    intro hmf0
    have heval : ∀ v : P₂, (2 * ((p₀ : P₂).fst 0 - cx) / rx ^ 2) * v.fst 0 +
        (2 * (UpperHalfSpace.height p₀ - cy) / ry ^ 2) * v.snd = 0 := fun v ↦ by
      set w := (tangentSpaceCastModel J₂ p₀).symm v
      have hcomp := mvfderiv_comp_apply p₀ (hρ_fderiv (p₀ : P₂)).differentiableAt.mdifferentiableAt
        ((UpperHalfSpace.contMDiff_coe (E := E₁)).mdifferentiableAt (by simp)) w
      rw [show mvfderiv J₂ (ρ_amb ∘ UpperHalfSpace.coe) p₀ w = 0 by
            rw [mvfderiv_apply_eq_mfderiv_apply, hmf0]; rfl,
          mvfderiv_eq_fderiv, (hρ_fderiv (p₀ : P₂)).fderiv] at hcomp
      change 0 = ((2 * ((p₀ : P₂).fst 0 - cx) / rx ^ 2) • xCoordCLM +
          (2 * ((p₀ : P₂).snd - cy) / ry ^ 2) • yCoordCLM) (tangentSpaceCastModel J₂ (p₀ : P₂)
            (mfderiv J₂ J₂ (UpperHalfSpace.coe : H₂ → P₂) p₀ w)) at hcomp
      rw [uhs_mfderiv_coe p₀ w, (tangentSpaceCastModel J₂ p₀).apply_symm_apply v,
        UpperHalfSpace.snd_coe] at hcomp
      simpa [add_apply, smul_apply, smul_eq_mul] using hcomp.symm
    have hx0 : ((p₀ : P₂).fst 0 - cx) / rx = 0 := by
      have h := heval e₀; simp [e₀, hrx.ne'] at h; simp [h]
    have hy0 : (UpperHalfSpace.height p₀ - cy) / ry = 0 := by
      have h := heval e₁; simp [e₁, hry.ne'] at h; simp [h]
    dsimp only [ρ, ρ_amb, Function.comp_apply] at hzero
    rw [UpperHalfSpace.snd_coe, hx0, hy0] at hzero; norm_num at hzero
  have hconn : IsConnected Ω := by
    let p_c : H₂ := UpperHalfSpace.mk (WithLp.toLp 2 (EuclideanSpace.single 0 cx, cy))
      (by simp only [WithLp.toLp_snd]; linarith)
    refine (isPathConnected_iff.mpr ⟨⟨p_c, by
      change (((p_c : P₂).fst 0 - cx) / rx) ^ 2 + ((UpperHalfSpace.height p_c - cy) / ry) ^ 2 < 1
      rw [UpperHalfSpace.coe_mk, UpperHalfSpace.height_mk]; simp⟩,
      fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩).isConnected
    let seg : ℝ → P₂ := fun t ↦ (1 - t) • (p₁ : P₂) + t • (p₂ : P₂)
    have hseg_ht : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (seg t).snd := fun t ht ↦ by
      have h1 := UpperHalfSpace.snd_coe p₁ ▸ UpperHalfSpace.height_pos p₁
      have h2 := UpperHalfSpace.snd_coe p₂ ▸ UpperHalfSpace.height_pos p₂
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa [seg] using h1
      · change 0 < (1 - t) * (p₁ : P₂).snd + t * (p₂ : P₂).snd
        linarith [mul_nonneg (sub_nonneg.mpr ht.2) h1.le, mul_pos ht0 h2]
    let γ_fn : unitInterval → H₂ := fun t ↦ UpperHalfSpace.mk (seg t.1) (hseg_ht t.1 t.2)
    have hγ_cont : Continuous γ_fn := TauCeti.continuous_upperHalfSpace_of_coe <| by
      rw [show (UpperHalfSpace.coe ∘ γ_fn) = fun t : unitInterval ↦ seg t.1 from
        funext fun _ ↦ UpperHalfSpace.coe_mk _ _]
      exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    refine ⟨⟨⟨γ_fn, hγ_cont⟩, UpperHalfSpace.ext (by rw [UpperHalfSpace.coe_mk]; simp [seg]),
      UpperHalfSpace.ext (by rw [UpperHalfSpace.coe_mk]; simp [seg])⟩, fun t ↦ ?_⟩
    set a₁ := ((p₁ : P₂).fst 0 - cx) / rx; set b₁ := (UpperHalfSpace.height p₁ - cy) / ry
    set a₂ := ((p₂ : P₂).fst 0 - cx) / rx; set b₂' := (UpperHalfSpace.height p₂ - cy) / ry
    change (((γ_fn t : P₂).fst 0 - cx) / rx) ^ 2 +
        ((UpperHalfSpace.height (γ_fn t) - cy) / ry) ^ 2 < 1
    rw [UpperHalfSpace.coe_mk, UpperHalfSpace.height_mk,
      show ((seg t).fst 0 - cx) / rx = (1 - (t : ℝ)) * a₁ + (t : ℝ) * a₂ by
        change (((1 - (t : ℝ)) * (p₁ : P₂).fst 0 + (t : ℝ) * (p₂ : P₂).fst 0) - cx) / rx = _
        simp only [a₁, a₂]; ring,
      show ((seg t).snd - cy) / ry = (1 - (t : ℝ)) * b₁ + (t : ℝ) * b₂' by
        change (((1 - (t : ℝ)) * (p₁ : P₂).snd + (t : ℝ) * (p₂ : P₂).snd) - cy) / ry = _
        rw [UpperHalfSpace.snd_coe, UpperHalfSpace.snd_coe]; simp only [b₁, b₂']; ring]
    have h1 : a₁ ^ 2 + b₁ ^ 2 < 1 := hp₁; have h2 : a₂ ^ 2 + b₂' ^ 2 < 1 := hp₂
    have ht0 : 0 ≤ (t : ℝ) := t.2.1; have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hconv : (1 - (t : ℝ)) * (a₁ ^ 2 + b₁ ^ 2) + (t : ℝ) * (a₂ ^ 2 + b₂' ^ 2) < 1 := by
      have hm : max (a₁ ^ 2 + b₁ ^ 2) (a₂ ^ 2 + b₂' ^ 2) < 1 := max_lt h1 h2
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left (a₁ ^ 2 + b₁ ^ 2) (a₂ ^ 2 + b₂' ^ 2)) ht1,
        mul_le_mul_of_nonneg_left (le_max_right (a₁ ^ 2 + b₁ ^ 2) (a₂ ^ 2 + b₂' ^ 2)) ht0]
    nlinarith [show ((1 - (t : ℝ)) * a₁ + (t : ℝ) * a₂) ^ 2 +
        ((1 - (t : ℝ)) * b₁ + (t : ℝ) * b₂') ^ 2 =
        (1 - (t : ℝ)) * (a₁ ^ 2 + b₁ ^ 2) + (t : ℝ) * (a₂ ^ 2 + b₂' ^ 2) -
          (1 - (t : ℝ)) * (t : ℝ) * ((a₁ - a₂) ^ 2 + (b₁ - b₂') ^ 2) by ring,
      mul_nonneg (mul_nonneg ht1 ht0) (add_nonneg (sq_nonneg (a₁ - a₂)) (sq_nonneg (b₁ - b₂')))]
  have hbdd : Bornology.IsBounded Ω := by
    refine uhs_bounded_of_height_fst_bounds (ymin := cy - ry) (ymax := cy + ry) (M := |cx| + rx)
      (by linarith) fun p (hp : _ < 1) ↦ ?_
    have ab : ∀ {u r : ℝ}, 0 < r → (u / r) ^ 2 < 1 → -r < u ∧ u < r := fun {u r} hr hu ↦ by
      rw [div_pow, div_lt_one (sq_pos_of_pos hr)] at hu; exact abs_lt_of_sq_lt_sq' hu hr.le
    have := ab hrx (by linarith [sq_nonneg ((UpperHalfSpace.height p - cy) / ry)])
    have := ab hry (by linarith [sq_nonneg (((p : P₂).fst 0 - cx) / rx)])
    exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith [neg_le_abs cx],
      by linarith [le_abs_self cx]⟩⟩
  exact (isBoundedC1Domain_iff J₂).mpr ⟨hC1, hconn, hbdd⟩

private theorem uhs_isBoundedC1Domain_ball_one {R : ℝ} (hR : 0 < R) :
    IsBoundedC1Domain J₂ (Metric.ball (1 : H₂) R) := by
  have hsinh_pos := Real.sinh_pos_iff.mpr hR
  have hlt : Real.sinh R < Real.cosh R := by
    have := Real.exp_pos (-R); rw [Real.sinh_eq, Real.cosh_eq]; linarith
  have heq : Metric.ball (1 : H₂) R = {p : H₂ | (((p : P₂).fst 0 - 0) / Real.sinh R) ^ 2 +
      ((UpperHalfSpace.height p - Real.cosh R) / Real.sinh R) ^ 2 < 1} := by
    ext p; rw [mem_ball_one_upperHalfSpace_iff hR, Set.mem_ofPred_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one]
    simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, sub_zero, div_pow, ← add_div,
      div_lt_one (sq_pos_of_pos hsinh_pos)]
  rw [heq]; exact uhs_isBoundedC1Domain_ellipse hsinh_pos hsinh_pos hlt

private theorem uhs_verticalPoint_mem_frontier_ball_one {R : ℝ} (hR : 0 < R) :
    verticalPoint (E := E₁) R ∈ frontier (Metric.ball (1 : H₂) R) := by
  have _ : CompleteSpace H₂ := instCompleteSpaceUpperHalfSpace
  obtain ⟨v, hv_eq, hv_norm⟩ := exists_riemannianExp_eq_and_norm_eq_dist
    (expDomain_eq_univ_of_completeSpace (I := J₂) (1 : H₂)) (verticalPoint (E := E₁) R)
  have hy_dist : dist (1 : H₂) (verticalPoint (E := E₁) R) = R := by
    rw [dist_one_verticalPoint, abs_of_pos hR]
  set s : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hs_Icc : ∀ n, s n ∈ Icc (0 : ℝ) 1 := fun n ↦
    ⟨by have h : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity); linarith,
      sub_le_self 1 (by positivity)⟩
  have hs_tend : Tendsto s atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  have hexp_cont : Continuous (riemannianExp J₂ H₂ (1 : H₂)) := by
    rw [← continuousOn_univ, ← expDomain_eq_univ_of_completeSpace (I := J₂) (1 : H₂)]
    exact continuousOn_riemannianExp (1 : H₂)
  have htend : Tendsto (fun n ↦ riemannianExp J₂ H₂ (1 : H₂) (s n • v)) atTop
      (𝓝 (verticalPoint (E := E₁) R)) := by
    rw [← hv_eq]; exact hexp_cont.continuousAt.tendsto.comp
      (by simpa only [one_smul] using hs_tend.smul (tendsto_const_nhds (x := v)))
  refine ⟨mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ?_), ?_⟩
  · rw [Metric.mem_ball, dist_comm, dist_riemannianExp_smul_eq_norm (hv_eq ▸ hv_norm.symm)
        (hs_Icc n), norm_smul, hv_norm, hy_dist, Real.norm_of_nonneg (hs_Icc n).1]
    exact mul_lt_of_lt_one_left hR (sub_lt_self 1 (by positivity))
  · rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_comm, dist_one_verticalPoint,
      abs_of_pos hR]; exact lt_irrefl _

/-! ### 2. Counterexample 1: Repaired Lemma 2 (`\label{RAd}`, `R(g) ≠ ‖Ad_g‖`) -/

/-- Counterexample to `R(g) = ‖Ad_g‖` on `ℍ² = UpperHalfSpace (EuclideanSpace ℝ (Fin 1))`: at
`g = (0, 2) = verticalPoint (log 2)`, one has `R(g) = 1` while `‖Ad_g‖ = 2`, confirming the
repaired identity `R(g) = ‖Ad_{g⁻¹}‖`. -/
theorem counterexample_lemma2_rightTransNorm_ne_adjointNorm :
    ∃ g : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)),
      rightTransNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) g = 1 ∧
        adjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) g = 2 ∧
        rightTransNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) g ≠
          adjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) g := by
  have h1 : rightTransNorm J₂ (verticalPoint (E := E₁) (Real.log 2)) = 1 :=
    rightTransNorm_verticalPoint_of_nonneg (Real.log_nonneg one_le_two)
  have h2 : adjointNorm J₂ (verticalPoint (E := E₁) (Real.log 2)) = 2 := by
    rw [adjointNorm_verticalPoint_of_nonneg (by rw [finrank_euclideanSpace_fin])
      (Real.log_nonneg one_le_two), Real.exp_log zero_lt_two]
  exact ⟨verticalPoint (Real.log 2), h1, h2, by rw [h1, h2]; norm_num⟩

/-! ### 3. Counterexample 2: Necessity of `IsAddConstInvariantPDE` in Theorem 2 -/

private def phiCE2 (t : ℝ) : ℝ := t - (9 / 100000 : ℝ) * Real.arctan (10000 * t)
private def phiDerivCE2 (t : ℝ) : ℝ := 1 - (9 / 10 : ℝ) / (1 + (10000 * t) ^ 2)
private theorem hasDerivAt_phiCE2 (t : ℝ) : HasDerivAt phiCE2 (phiDerivCE2 t) t :=
  ((hasDerivAt_id t).sub (((Real.hasDerivAt_arctan (10000 * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul (10000 : ℝ))).const_mul
    (9 / 100000 : ℝ))).congr_deriv (by dsimp only [phiDerivCE2]; ring)
private theorem phiDerivCE2_bounds (t : ℝ) : (1 / 10 : ℝ) ≤ phiDerivCE2 t ∧ phiDerivCE2 t ≤ 1 := by
  dsimp only [phiDerivCE2]
  have h1 : (9 / 10 : ℝ) / (1 + (10000 * t) ^ 2) ≤ 9 / 10 :=
    div_le_self (by norm_num) (by linarith [sq_nonneg (10000 * t)])
  exact ⟨by linarith, by linarith [(by positivity : 0 ≤ (9 / 10 : ℝ) / (1 + (10000 * t) ^ 2))]⟩
private theorem contDiff_phiCE2 : ContDiff ℝ ∞ phiCE2 :=
  contDiff_id.sub (contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)))
private theorem strictMono_phiCE2 : StrictMono phiCE2 :=
  strictMono_of_hasDerivAt_pos hasDerivAt_phiCE2 fun t ↦ by linarith [(phiDerivCE2_bounds t).1]
private theorem abs_phiCE2_sub_lt (t : ℝ) : |phiCE2 t - t| < (18 / 100000 : ℝ) := by
  rw [show phiCE2 t - t = -((9 / 100000 : ℝ) * Real.arctan (10000 * t)) by dsimp [phiCE2]; ring,
    abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 100000)]
  have := abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan (10000 * t), Real.arctan_lt_pi_div_two _⟩
  nlinarith [Real.pi_lt_four]
private def phiIsoCE2 : ℝ ≃o ℝ :=
  strictMono_phiCE2.orderIsoOfSurjective phiCE2 <| contDiff_phiCE2.continuous.surjective
    (Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b + 1, fun t ht ↦ by linarith [(abs_lt.mp (abs_phiCE2_sub_lt t)).1]⟩)
    (Filter.tendsto_atBot_atBot.mpr fun b ↦
      ⟨b - 1, fun t ht ↦ by linarith [(abs_lt.mp (abs_phiCE2_sub_lt t)).2]⟩)
private def phiInvCE2 : ℝ → ℝ := phiIsoCE2.symm
@[simp] private theorem phiCE2_phiInvCE2 (y : ℝ) : phiCE2 (phiInvCE2 y) = y :=
  phiIsoCE2.apply_symm_apply y
@[simp] private theorem phiInvCE2_phiCE2 (t : ℝ) : phiInvCE2 (phiCE2 t) = t :=
  phiIsoCE2.symm_apply_apply t
@[simp] private theorem phiInvCE2_zero : phiInvCE2 0 = 0 := by
  have h0 : phiCE2 0 = 0 := by simp [phiCE2]
  conv_lhs => rw [← h0]; exact phiInvCE2_phiCE2 0
private theorem hasDerivAt_phiInvCE2 (y : ℝ) :
    HasDerivAt phiInvCE2 (phiDerivCE2 (phiInvCE2 y))⁻¹ y :=
  HasDerivAt.of_local_left_inverse phiIsoCE2.symm.continuous.continuousAt
    (hasDerivAt_phiCE2 (phiInvCE2 y)) (by linarith [(phiDerivCE2_bounds (phiInvCE2 y)).1])
    (Eventually.of_forall phiCE2_phiInvCE2)
private theorem contDiff_phiInvCE2 : ContDiff ℝ 2 phiInvCE2 := by
  have hd : Differentiable ℝ phiInvCE2 := fun y ↦ (hasDerivAt_phiInvCE2 y).differentiableAt
  have he : deriv phiInvCE2 = fun y ↦ (phiDerivCE2 (phiInvCE2 y))⁻¹ :=
    funext fun y ↦ (hasDerivAt_phiInvCE2 y).deriv
  have hp1 : ContDiff ℝ 1 phiDerivCE2 := contDiff_const.sub (contDiff_const.div
    (contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)) fun t ↦ by positivity)
  have hne : ∀ y : ℝ, phiDerivCE2 (phiInvCE2 y) ≠ 0 := fun y ↦
    ne_of_gt (lt_of_lt_of_le (by norm_num) (phiDerivCE2_bounds _).1)
  have hi1 : ContDiff ℝ 1 phiInvCE2 := by
    rw [show (1 : ℕ∞ω) = ((0 : ℕ∞) : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨hd, fun h ↦ by simp at h, ?_⟩
    rw [he]; change ContDiff ℝ 0 (fun y ↦ (phiDerivCE2 (phiInvCE2 y))⁻¹); rw [contDiff_zero]
    exact (hp1.continuous.comp phiIsoCE2.symm.continuous).inv₀ hne
  rw [show (2 : ℕ∞ω) = ((1 : ℕ∞) : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨hd, fun h ↦ by simp at h, by rw [he]; exact (hp1.comp hi1).inv hne⟩

private def pdeCE2 : ScalarPDE H₂ where
  IsSolution U u := (laplaceBeltramiPDE J₂ H₂).IsSolution U (phiCE2 ∘ u)

private theorem hasComparisonPrinciple_pdeCE2 : HasComparisonPrinciple pdeCE2 := by
  rw [hasComparisonPrinciple_iff]; intro Ω hΩ_open hΩ_bdd u v hu hv hbdry y hy
  have hlim : ∀ x : ℕ → H₂, LeavesCompactSubsets Ω x →
      Filter.limsup (fun k ↦ (((phiCE2 ∘ u) (x k) - (phiCE2 ∘ v) (x k) : ℝ) : EReal))
        atTop ≤ 0 := fun x hx ↦ by
    rw [limsup_coe_ereal_nonpos_iff]; intro ε hε
    filter_upwards [(limsup_coe_ereal_nonpos_iff.mp (hbdry x hx)) (ε / 2) (half_pos hε)] with k hk
    dsimp only [Function.comp_apply]
    rcases le_or_gt (u (x k)) (v (x k)) with huv | huv
    · linarith [strictMono_phiCE2.monotone huv]
    · obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope phiCE2 phiDerivCE2 huv
        contDiff_phiCE2.continuous.continuousOn fun t _ ↦ hasDerivAt_phiCE2 t
      have hs : phiCE2 (u (x k)) - phiCE2 (v (x k)) = phiDerivCE2 c * (u (x k) - v (x k)) := by
        rw [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')]
      linarith [show phiCE2 (u (x k)) - phiCE2 (v (x k)) ≤ u (x k) - v (x k) from
        hs ▸ mul_le_of_le_one_left (sub_nonneg.mpr huv.le) (phiDerivCE2_bounds c).2]
  exact strictMono_phiCE2.le_iff_le.mp <| hasComparisonPrinciple_iff.mp
    (hasComparisonPrinciple_laplaceBeltramiPDE J₂ (M := H₂) (by rw [finrank_P₂]; omega))
    hΩ_open hΩ_bdd hu hv hlim y hy

private theorem laplacian_xCoord (q : P₂) : Δ (fun p : P₂ ↦ p.fst 0) q = 0 := by
  have hfd : fderiv ℝ (fun p : P₂ ↦ p.fst 0) = fun _ ↦ xCoordCLM :=
    funext fun _ ↦ xCoordCLM.hasFDerivAt.fderiv
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b₂ (by rw [hfd]; exact differentiableAt_const _),
    Fin.sum_univ_two, hfd]; simp only [Fin.isValue, fderiv_const_apply, zero_apply, add_zero]

private theorem not_isAddConstInvariant_pdeCE2 : ¬ IsAddConstInvariantPDE pdeCE2 := by
  intro hadd; set u₀ : H₂ → ℝ := fun p ↦ (p : P₂).fst 0
  have hu₀_amb : ContDiff ℝ 2 (fun q : P₂ ↦ q.fst 0) := xCoordCLM.contDiff.of_le le_top
  have hu_sol : pdeCE2.IsSolution univ (phiInvCE2 ∘ u₀) := by
    change (laplaceBeltramiPDE J₂ H₂).IsSolution univ (phiCE2 ∘ (phiInvCE2 ∘ u₀))
    rw [laplaceBeltramiPDE_isSolution_iff]; intro p _
    rw [show phiCE2 ∘ (phiInvCE2 ∘ u₀) = (fun q : P₂ ↦ q.fst 0) ∘ UpperHalfSpace.coe by
      ext q; simp [u₀]]
    exact ⟨(contMDiffAt_iff_contDiffAt.mpr hu₀_amb.contDiffAt).comp p
      ((UpperHalfSpace.contMDiff_coe (E := E₁)).of_le le_top p),
      by rw [uhs_laplaceBeltrami_comp_coe hu₀_amb.contDiffAt, laplacian_xCoord, mul_zero]⟩
  have hlap0 := ((laplaceBeltramiPDE_isSolution_iff (I := J₂) (M := H₂)).mp
    (isAddConstInvariantPDE_iff.mp hadd 1 hu_sol) 1 (mem_univ 1)).2
  set F : ℝ → ℝ := fun t ↦ phiCE2 (phiInvCE2 t + 1)
  have hF_cd : ContDiff ℝ 2 F :=
    (contDiff_phiCE2.of_le (by simp)).comp (contDiff_phiInvCE2.add contDiff_const)
  rw [show (phiCE2 ∘ fun x : H₂ ↦ (phiInvCE2 ∘ u₀) x + 1) =
        (F ∘ fun q : P₂ ↦ q.fst 0) ∘ UpperHalfSpace.coe from rfl,
      uhs_laplaceBeltrami_comp_coe (hF_cd.contDiffAt.comp _ hu₀_amb.contDiffAt)] at hlap0
  have h0_pt : ((1 : H₂) : P₂).fst 0 = 0 := by rw [coe_one_upperHalfSpace]; rfl
  have hF_lap := ContDiffAt.laplacian_comp (F := F) (q := fun q : P₂ ↦ q.fst 0)
    (x := ((1 : H₂) : P₂))
    (by change ContDiffAt ℝ 2 F (((1 : H₂) : P₂).fst 0); rw [h0_pt]; exact hF_cd.contDiffAt)
    hu₀_amb.contDiffAt
  have hgrad1 : ‖∇ (fun q : P₂ ↦ q.fst 0) ((1 : H₂) : P₂)‖ ^ 2 = 1 := by
    have hfd : HasFDerivAt (fun q : P₂ ↦ q.fst 0) ((1 : ℝ) • xCoordCLM + (0 : ℝ) • yCoordCLM)
        ((1 : H₂) : P₂) := xCoordCLM.hasFDerivAt.congr_fderiv (by ext v; simp)
    rw [gradient_eq_smul_add_of_hasFDerivAt hfd, norm_smul_e₀_add_smul_e₁]; norm_num
  dsimp only [Function.comp_apply] at hF_lap; rw [h0_pt] at hF_lap
  rw [hF_lap, laplacian_xCoord, mul_zero, add_zero, hgrad1, mul_one, height_one_upperHalfSpace,
    one_pow, one_mul] at hlap0
  have hF'_eq : deriv F = fun t ↦ phiDerivCE2 (phiInvCE2 t + 1) / phiDerivCE2 (phiInvCE2 t) :=
    funext fun t ↦ by
      rw [show F = (phiCE2 ∘ fun x ↦ phiInvCE2 x + 1) from rfl,
        ((hasDerivAt_phiCE2 (phiInvCE2 t + 1)).comp t
          ((hasDerivAt_phiInvCE2 t).add_const (1 : ℝ))).deriv, div_eq_mul_inv]
  have hpd : ∀ s : ℝ, HasDerivAt phiDerivCE2
      ((180000000 : ℝ) * s / (1 + (10000 * s) ^ 2) ^ 2) s := fun s ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ 1 + (10000 * t) ^ 2) (2 * (10000 * s) * 10000) s := by
      simpa using (((by simpa using (hasDerivAt_id s).const_mul (10000 : ℝ) :
        HasDerivAt (fun t : ℝ ↦ (10000 : ℝ) * t) 10000 s).pow 2).const_add (1 : ℝ))
    exact ((hasDerivAt_const s (1 : ℝ)).sub
      ((hsq.inv (by positivity)).const_mul (9 / 10 : ℝ))).congr_deriv (by ring)
  have hnum : HasDerivAt (fun t : ℝ ↦ phiDerivCE2 (phiInvCE2 t + 1))
      ((180000000 : ℝ) / (1 + (10000 : ℝ) ^ 2) ^ 2 * (phiDerivCE2 0)⁻¹) 0 := by
    have hpd1 : HasDerivAt phiDerivCE2 ((180000000 : ℝ) / (1 + (10000 : ℝ) ^ 2) ^ 2)
        (phiInvCE2 0 + 1) := by rw [phiInvCE2_zero, zero_add]; simpa using hpd 1
    simpa [phiInvCE2_zero, Function.comp_def] using
      hpd1.comp (0 : ℝ) ((hasDerivAt_phiInvCE2 0).add_const (1 : ℝ))
  have hden : HasDerivAt (fun t : ℝ ↦ phiDerivCE2 (phiInvCE2 t)) 0 0 := by
    have hpd0 : HasDerivAt phiDerivCE2 0 (phiInvCE2 0) := by
      rw [phiInvCE2_zero]; simpa using hpd 0
    have hc := hpd0.comp (0 : ℝ) (hasDerivAt_phiInvCE2 0); rw [zero_mul] at hc; exact hc
  rw [hF'_eq, (hnum.fun_div hden (by norm_num [phiDerivCE2])).deriv] at hlap0
  exact (by norm_num [phiDerivCE2] : ((180000000 : ℝ) / (1 + (10000 : ℝ) ^ 2) ^ 2 *
    (phiDerivCE2 0)⁻¹ * phiDerivCE2 (phiInvCE2 0) - phiDerivCE2 (phiInvCE2 0 + 1) * 0) /
    phiDerivCE2 (phiInvCE2 0) ^ 2 ≠ 0) hlap0

private def wCE2 (q : P₂) : ℝ :=
  q.fst 0 + 100 * (q.fst 0 ^ 3 - 3 * q.fst 0 * (q.snd - 1) ^ 2)

private theorem contDiff_wCE2 : ContDiff ℝ ∞ wCE2 :=
  xCoordCLM.contDiff.add (contDiff_const.mul ((xCoordCLM.contDiff.pow 3).sub
    ((contDiff_const.mul xCoordCLM.contDiff).mul ((yCoordCLM.contDiff.sub contDiff_const).pow 2))))

private theorem hasFDerivAt_wCE2 (q : P₂) :
    HasFDerivAt wCE2 ((1 + 300 * (q.fst 0 ^ 2 - (q.snd - 1) ^ 2)) • xCoordCLM +
        (-600 * q.fst 0 * (q.snd - 1)) • yCoordCLM) q := by
  have hx := xCoordCLM.hasFDerivAt (x := q); have hy1 := yCoordCLM.hasFDerivAt (x := q)
  have h1 : HasFDerivAt (fun p : P₂ ↦ p.fst 0 ^ 3) ((3 * q.fst 0 ^ 2) • xCoordCLM) q :=
    (hx.pow 3).congr_fderiv (by ext v; simp only [smul_apply, smul_eq_mul, xCoordCLM_apply]; ring)
  have h2 : HasFDerivAt (fun p : P₂ ↦ 3 * p.fst 0 * (p.snd - 1) ^ 2)
      ((3 * (q.snd - 1) ^ 2) • xCoordCLM + (6 * q.fst 0 * (q.snd - 1)) • yCoordCLM) q :=
    ((hx.const_mul (3 : ℝ)).mul ((hy1.sub_const 1).pow 2)).congr_fderiv
      (by ext v; simp [xCoordCLM_apply, yCoordCLM_apply]; ring)
  refine (hx.add ((h1.sub h2).const_mul (100 : ℝ))).congr_fderiv ?_
  ext v; simp [xCoordCLM_apply, yCoordCLM_apply]; ring

private theorem laplacian_wCE2 (q : P₂) : Δ wCE2 q = 0 := by
  have hgx : (fun p : P₂ ↦ fderiv ℝ wCE2 p e₀) =
      fun p ↦ 1 + 300 * (p.fst 0 ^ 2 - (p.snd - 1) ^ 2) := funext fun p ↦ by
    rw [(hasFDerivAt_wCE2 p).fderiv]; simp [e₀]
  have hgy : (fun p : P₂ ↦ fderiv ℝ wCE2 p e₁) = fun p ↦ -600 * p.fst 0 * (p.snd - 1) :=
    funext fun p ↦ by rw [(hasFDerivAt_wCE2 p).fderiv]; simp [e₁]
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b₂
    ((contDiff_wCE2.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable one_ne_zero q),
    Fin.sum_univ_two, b₂_zero, b₂_one, hgx, hgy]
  have hx := xCoordCLM.hasFDerivAt (x := q)
  have hy1 := (yCoordCLM.hasFDerivAt (x := q)).sub_const 1
  have hxf : HasFDerivAt (fun p : P₂ ↦ 1 + 300 * (p.fst 0 ^ 2 - (p.snd - 1) ^ 2))
      ((600 * q.fst 0) • xCoordCLM + (-600 * (q.snd - 1)) • yCoordCLM) q :=
    (((hx.pow 2).sub (hy1.pow 2)).const_mul 300 |>.const_add 1).congr_fderiv
      (by ext v; simp [xCoordCLM_apply, yCoordCLM_apply]; ring)
  have hyf : HasFDerivAt (fun p : P₂ ↦ -600 * p.fst 0 * (p.snd - 1))
      ((-600 * (q.snd - 1)) • xCoordCLM + (-600 * q.fst 0) • yCoordCLM) q :=
    ((hx.const_mul (-600 : ℝ)).mul hy1).congr_fderiv
      (by ext v; simp [xCoordCLM_apply, yCoordCLM_apply]; ring)
  rw [hxf.fderiv, hyf.fderiv]; simp [e₀, e₁]

private theorem exp_bounds_one_twentieth :
    (21 / 20 : ℝ) ≤ Real.exp (1 / 20) ∧ Real.exp (1 / 20) ≤ 20 / 19 ∧
      (19 / 20 : ℝ) ≤ Real.exp (-1 / 20) ∧ Real.exp (-1 / 20) ≤ 20 / 21 := by
  have h1 : (21 / 20 : ℝ) ≤ Real.exp (1 / 20) := by linarith [Real.add_one_le_exp (1 / 20 : ℝ)]
  have h3 : (19 / 20 : ℝ) ≤ Real.exp (-1 / 20) := by linarith [Real.add_one_le_exp (-1 / 20 : ℝ)]
  have hmul : Real.exp (1 / 20) * Real.exp (-1 / 20) = 1 := by
    rw [← Real.exp_add, show (1 / 20 : ℝ) + -1 / 20 = 0 by norm_num, Real.exp_zero]
  exact ⟨h1, (eq_inv_of_mul_eq_one_left hmul).symm ▸ inv_le_of_inv_le₀ (by norm_num) (by linarith),
    h3, (eq_inv_of_mul_eq_one_right hmul).symm ▸ inv_le_of_inv_le₀ (by norm_num) (by linarith)⟩

private theorem norm_mgradient_uCE2_frontier_lt {p : H₂}
    (hp : p ∈ frontier (Metric.ball (1 : H₂) (1 / 20))) :
    ‖mgradient J₂ (phiInvCE2 ∘ wCE2 ∘ UpperHalfSpace.coe) p‖ < 7 := by
  have hsph := (mem_sphere_one_upperHalfSpace_iff (by norm_num : (0 : ℝ) ≤ 1 / 20)).mp
    (frontier_ball_subset_sphere hp)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at hsph
  simp only [Fin.isValue, Real.norm_eq_abs, sq_abs] at hsph
  set x : ℝ := (p : P₂).fst 0; set y : ℝ := UpperHalfSpace.height p
  have hy_pos := UpperHalfSpace.height_pos p
  obtain ⟨he1, he2, he3, he4⟩ := exp_bounds_one_twentieth
  have hsh : (-(1 / 20) : ℝ) = -1 / 20 := by ring
  have hs_lo : (41 / 840 : ℝ) ≤ Real.sinh (1 / 20) := by rw [Real.sinh_eq, hsh]; linarith
  have hs_hi : Real.sinh (1 / 20) ≤ 39 / 760 := by rw [Real.sinh_eq, hsh]; linarith
  have hyc_abs : |y - Real.cosh (1 / 20)| ≤ Real.sinh (1 / 20) := abs_le.mpr
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg x]) (Real.sinh_nonneg_iff.mpr (by norm_num)))
  have hy_hi : y ≤ 20 / 19 := by linarith [(abs_le.mp hyc_abs).2, Real.cosh_add_sinh (1 / 20 : ℝ)]
  have hy_sub : |y - 1| ≤ 1 / 19 := abs_le.mpr ⟨by
    have := Real.cosh_sub_sinh (1 / 20 : ℝ); linarith [(abs_le.mp hyc_abs).1], by linarith⟩
  have hx_abs : |x| ≤ 39 / 760 := abs_le.mpr (abs_le_of_sq_le_sq'
    ((by linarith [sq_nonneg (y - Real.cosh (1 / 20))] : x ^ 2 ≤ Real.sinh (1 / 20) ^ 2).trans
      (sq_le_sq' (by linarith [Real.sinh_nonneg_iff.mpr (by norm_num : (0 : ℝ) ≤ 1 / 20)]) hs_hi))
    (by norm_num))
  set d := phiDerivCE2 (phiInvCE2 (wCE2 (p : P₂)))
  have hd_lo : (1 / 10 : ℝ) ≤ d := (phiDerivCE2_bounds _).1
  have hcomp_fd := (((hasDerivAt_phiInvCE2 (wCE2 (p : P₂))).comp_hasFDerivAt (p : P₂)
    (hasFDerivAt_wCE2 (p : P₂))).congr_fderiv (by
      ext v; simp [UpperHalfSpace.snd_coe, xCoordCLM_apply, yCoordCLM_apply]; ring : _ =
        (d⁻¹ * (1 + 300 * (x ^ 2 - (y - 1) ^ 2))) • xCoordCLM +
          (d⁻¹ * (-600 * x * (y - 1))) • yCoordCLM))
  rw [show (phiInvCE2 ∘ wCE2 ∘ UpperHalfSpace.coe) = (phiInvCE2 ∘ wCE2) ∘ UpperHalfSpace.coe
      from rfl, uhs_norm_mgradient_eq hcomp_fd,
    show (d⁻¹ * (1 + 300 * (x ^ 2 - (y - 1) ^ 2))) ^ 2 + (d⁻¹ * (-600 * x * (y - 1))) ^ 2 =
      d⁻¹ ^ 2 * ((1 + 300 * (x ^ 2 - (y - 1) ^ 2)) ^ 2 + (-600 * x * (y - 1)) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (by linarith)), ← mul_assoc]
  have hy1_sq_le : (y - 1) ^ 2 ≤ (1 / 19 : ℝ) ^ 2 :=
    (sq_abs (y - 1)).symm ▸ sq_le_sq' (by linarith [abs_nonneg (y - 1)]) hy_sub
  by_cases hx_small : |x| < 1 / 100
  · have hx_sq_sm : x ^ 2 < 1 / 10000 := by
      have h := sq_lt_sq' (by linarith [abs_nonneg x]) hx_small; rw [sq_abs] at h; linarith
    have hyc_gt : (47 / 1000 : ℝ) < |y - Real.cosh (1 / 20)| := by
      have h1 : (41 / 840 : ℝ) ^ 2 ≤ Real.sinh (1 / 20) ^ 2 := sq_le_sq' (by linarith) hs_lo
      have h2 : (47 / 1000 : ℝ) ^ 2 < (y - Real.cosh (1 / 20)) ^ 2 := by linarith
      rw [← sq_abs (y - Real.cosh (1 / 20))] at h2; exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) h2
    have hy1_gt : (44 / 1000 : ℝ) < |y - 1| := by
      have := Real.one_le_cosh (1 / 20 : ℝ)
      have hcosh_hi : Real.cosh (1 / 20) ≤ 400 / 399 := by rw [Real.cosh_eq, hsh]; linarith
      rcases le_or_gt 0 (y - Real.cosh (1 / 20)) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hyc_gt; rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg hneg] at hyc_gt; rw [abs_of_neg (by linarith)]; linarith
    have hy1_sq_gt : (44 / 1000 : ℝ) ^ 2 < (y - 1) ^ 2 :=
      (sq_abs (y - 1)).symm ▸ sq_lt_sq' (by linarith) hy1_gt
    have hwx_sq : (1 + 300 * (x ^ 2 - (y - 1) ^ 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [sq_nonneg x]) (by linarith)
    have hwy_sq : (-600 * x * (y - 1)) ^ 2 ≤ 1 / 9 := by
      have hwy_le : |-600 * x * (y - 1)| ≤ 1 / 3 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 600)]
        nlinarith [mul_le_mul hx_small.le hy_sub (abs_nonneg _) (by norm_num)]
      rw [← sq_abs (-600 * x * (y - 1))]
      linarith [sq_le_sq' (by linarith [abs_nonneg (-600 * x * (y - 1))]) hwy_le]
    have hrad := (Real.sqrt_lt' (by norm_num)).mpr (by linarith :
      (1 + 300 * (x ^ 2 - (y - 1) ^ 2)) ^ 2 + (-600 * x * (y - 1)) ^ 2 < (5 / 8 : ℝ) ^ 2)
    have hyd : y * d⁻¹ ≤ (20 / 19) * 10 := mul_le_mul hy_hi
      ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)) (inv_nonneg.mpr (by linarith))
      (by norm_num)
    exact (mul_lt_mul_of_pos_left hrad (mul_pos hy_pos (inv_pos.mpr (by linarith)))).trans_le
      ((mul_le_mul_of_nonneg_right hyd (by norm_num : (0 : ℝ) ≤ 5 / 8)).trans (by norm_num))
  · push Not at hx_small; set u_val : ℝ := phiInvCE2 (wCE2 (p : P₂))
    have hphi_close : |x * (1 + 100 * (x ^ 2 - 3 * (y - 1) ^ 2)) - u_val| < 18 / 100000 := by
      have h := abs_phiCE2_sub_lt u_val
      rwa [phiCE2_phiInvCE2, show wCE2 (p : P₂) = x * (1 + 100 * (x ^ 2 - 3 * (y - 1) ^ 2)) by
        dsimp [wCE2, x, y]; rw [UpperHalfSpace.snd_coe]; ring] at h
    have hx_sq_sm : x ^ 2 ≤ (39 / 760 : ℝ) ^ 2 :=
      (sq_abs x).symm ▸ sq_le_sq' (by linarith [abs_nonneg x]) hx_abs
    have hw_abs : (1 / 100 : ℝ) * (61 / 361) ≤ |x * (1 + 100 * (x ^ 2 - 3 * (y - 1) ^ 2))| := by
      rw [abs_mul, abs_of_pos (by linarith [sq_nonneg x] : 0 < 1 + 100 * (x ^ 2 - 3 * (y - 1) ^ 2))]
      exact mul_le_mul hx_small (by linarith [sq_nonneg x]) (by norm_num) (abs_nonneg x)
    have htri := abs_add_le (x * (1 + 100 * (x ^ 2 - 3 * (y - 1) ^ 2)) - u_val) u_val
    simp only [sub_add_cancel] at htri
    have hu_sq : (100 : ℝ) < (10000 * u_val) ^ 2 := by
      have h10 : (10 : ℝ) < |10000 * u_val| := by
        rw [abs_mul, abs_of_pos (by norm_num)]; linarith [hw_abs, htri, (abs_lt.mp hphi_close).2]
      rw [← sq_abs (10000 * u_val), show (100 : ℝ) = 10 ^ 2 by norm_num]
      exact sq_lt_sq' (by linarith [abs_nonneg (10000 * u_val)]) h10
    have hd_gt : (9 / 10 : ℝ) < d := by
      have : (9 / 10 : ℝ) / (1 + (10000 * u_val) ^ 2) < 9 / 1000 :=
        (div_lt_iff₀ (by positivity)).mpr (by linarith)
      change (9 / 10 : ℝ) < 1 - (9 / 10 : ℝ) / (1 + (10000 * u_val) ^ 2); linarith
    have hwx_sq : (1 + 300 * (x ^ 2 - (y - 1) ^ 2)) ^ 2 ≤ 4 :=
      (sq_le_sq' (a := 1 + 300 * (x ^ 2 - (y - 1) ^ 2)) (b := (2 : ℝ))
        (by linarith [sq_nonneg x]) (by linarith [sq_nonneg (y - 1)])).trans (by norm_num)
    have hwy_sq : (-600 * x * (y - 1)) ^ 2 ≤ 4 := by
      have hwy_le : |-600 * x * (y - 1)| ≤ 2 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 600)]
        nlinarith [mul_le_mul hx_abs hy_sub (abs_nonneg _) (by norm_num)]
      rw [← sq_abs (-600 * x * (y - 1))]
      linarith [sq_le_sq' (by linarith [abs_nonneg (-600 * x * (y - 1))]) hwy_le]
    have hrad := (Real.sqrt_lt' (by norm_num)).mpr (by linarith :
      (1 + 300 * (x ^ 2 - (y - 1) ^ 2)) ^ 2 + (-600 * x * (y - 1)) ^ 2 < 3 ^ 2)
    have hyd : y * d⁻¹ < (20 / 19) * (10 / 9) := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hy_hi
      ((inv_lt_iff_one_lt_mul₀ (by linarith)).mpr (by linarith)) (inv_nonneg.mpr (by linarith))
      (by norm_num)
    exact (mul_lt_mul_of_pos_left hrad (mul_pos hy_pos (inv_pos.mpr (by linarith)))).trans
      ((mul_lt_mul_of_pos_right hyd (by norm_num : (0 : ℝ) < 3)).trans (by norm_num))

/-- Counterexample showing necessity of `IsAddConstInvariantPDE`: on `ℍ²`, a local, geometric,
left-invariant PDE with comparison principle (`phiCE2 ∘ Δ_{ℍ²}`), `Ω = Metric.ball 1 (1 / 20)`,
and a `C²` solution `u` violate `(sup ‖Ad‖)² sup_{∂Ω} ‖∇ u‖ < sup_Ω ‖∇ u‖` and its single-factor
analog. -/
theorem counterexample_theorem2_without_addConstInvariant :
    ∃ (P : ScalarPDE (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))))
      (Ω : Set (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))))
      (u : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → ℝ),
      IsLocalScalarPDE P ∧
      IsGeometricPDE 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) P ∧
      IsLeftInvariantPDE P ∧ HasComparisonPrinciple P ∧ ¬ IsAddConstInvariantPDE P ∧
      IsBoundedC1Domain 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) Ω ∧
      (∀ x ∈ closure Ω,
        ContMDiffAt 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) 𝓘(ℝ) 1 u x) ∧
      P.IsSolution Ω u ∧
      supAdjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) (Ω ∪ Ω⁻¹) ^ 2 *
          supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) (frontier Ω) u <
        supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) Ω u ∧
      supAdjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) (Ω ∪ Ω⁻¹) *
          supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) (frontier Ω) u <
        supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) Ω u := by
  have _ : CompleteSpace H₂ := instCompleteSpaceUpperHalfSpace
  have _ : ProperSpace H₂ := properSpace_of_completeSpace (I := J₂)
  set Ω : Set H₂ := Metric.ball (1 : H₂) (1 / 20)
  set u : H₂ → ℝ := phiInvCE2 ∘ wCE2 ∘ UpperHalfSpace.coe
  have hu_cmd : ContMDiff J₂ 𝓘(ℝ) 1 u := (contMDiff_iff_contDiff.mpr
    ((contDiff_phiInvCE2.of_le (by norm_num)).comp (contDiff_wCE2.of_le (by norm_num)))).comp
      ((UpperHalfSpace.contMDiff_coe (E := E₁)).of_le (by norm_num))
  have hsup_fr : supNormGrad J₂ (frontier Ω) u ≤ 7 := by
    rw [supNormGrad_def]; exact csSup_le (Set.Nonempty.image _ ⟨verticalPoint (1 / 20),
      uhs_verticalPoint_mem_frontier_ball_one (by norm_num)⟩)
      (by rintro _ ⟨p, hp, rfl⟩; exact (norm_mgradient_uCE2_frontier_lt hp).le)
  have hsup_adj : supAdjointNorm J₂ (Ω ∪ Ω⁻¹) ≤ 20 / 19 := by
    rw [inv_ball_one_eq isLeftInvariantMetric_upperHalfSpace (1 / 20), union_self,
      supAdjointNorm_ball_upperHalfSpace (by rw [finrank_euclideanSpace_fin]) (by norm_num),
      Real.cosh_add_sinh]; exact exp_bounds_one_twentieth.2.1
  have hsup_fr_nn : 0 ≤ supNormGrad J₂ (frontier Ω) u :=
    supNormGrad_def J₂ (frontier Ω) u ▸
      Real.sSup_nonneg (by rintro _ ⟨p, _, rfl⟩; exact norm_nonneg _)
  have h10_le : 10 ≤ supNormGrad J₂ Ω u := by
    have hgrad_1 : ‖mgradient J₂ u 1‖ = 10 := by
      have hw0 : wCE2 ((1 : H₂) : P₂) = 0 := by rw [coe_one_upperHalfSpace]; simp [wCE2]
      have hw1 : HasFDerivAt wCE2 (1 • xCoordCLM + 0 • yCoordCLM) ((1 : H₂) : P₂) :=
        (hasFDerivAt_wCE2 ((1 : H₂) : P₂)).congr_fderiv (by rw [coe_one_upperHalfSpace]; simp)
      have hfd : HasFDerivAt (phiInvCE2 ∘ wCE2)
          ((phiDerivCE2 0)⁻¹ • xCoordCLM + (0 : ℝ) • yCoordCLM) ((1 : H₂) : P₂) := by
        have h0 := (hasDerivAt_phiInvCE2 (wCE2 ((1 : H₂) : P₂))).comp_hasFDerivAt
          ((1 : H₂) : P₂) hw1
        rw [hw0, phiInvCE2_zero] at h0; exact h0.congr_fderiv (by ext v; simp [smul_apply])
      rw [show u = (phiInvCE2 ∘ wCE2) ∘ UpperHalfSpace.coe from rfl,
        uhs_norm_mgradient_eq hfd, height_one_upperHalfSpace, one_mul,
        show phiDerivCE2 0 = 1 / 10 by norm_num [phiDerivCE2]]
      norm_num; rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [supNormGrad_def, ← hgrad_1]
    exact le_csSup ((Metric.isBounded_ball.isCompact_closure.image
      (TauCeti.Manifold.continuous_norm_mgradient hu_cmd)).bddAbove.mono
      (image_mono subset_closure)) ⟨1, Metric.mem_ball_self (by norm_num), rfl⟩
  have hloc : IsLocalScalarPDE pdeCE2 := isLocalScalarPDE_iff.mpr fun U V v hU hUV hv ↦
    (isLocalScalarPDE_iff.mp (isLocalScalarPDE_laplaceBeltramiPDE J₂ (M := H₂))) hU hUV hv
  have hgeom : IsGeometricPDE J₂ pdeCE2 := (isGeometricPDE_iff J₂).mpr fun U v hv φ ↦ by
    simpa only [pdeCE2, Function.comp_assoc] using
      (isGeometricPDE_iff J₂).mp (isGeometricPDE_laplaceBeltramiPDE J₂ (M := H₂)) hv φ
  refine ⟨pdeCE2, Ω, u, hloc, hgeom, hgeom.isLeftInvariantPDE isLeftInvariantMetric_upperHalfSpace,
    hasComparisonPrinciple_pdeCE2, not_isAddConstInvariant_pdeCE2,
    uhs_isBoundedC1Domain_ball_one (by norm_num), fun x _ ↦ hu_cmd x, ?_, ?_, ?_⟩
  · rw [show pdeCE2.IsSolution Ω u = (laplaceBeltramiPDE J₂ H₂).IsSolution Ω (phiCE2 ∘ u) from rfl,
      laplaceBeltramiPDE_isSolution_iff]; intro p _
    rw [show phiCE2 ∘ u = wCE2 ∘ UpperHalfSpace.coe by ext q; simp [u]]
    exact ⟨(contMDiffAt_iff_contDiffAt.mpr (contDiff_wCE2.of_le (by simp)).contDiffAt).comp p
      ((UpperHalfSpace.contMDiff_coe (E := E₁)).of_le le_top p),
      by rw [uhs_laplaceBeltrami_comp_coe (contDiff_wCE2.of_le (by simp)).contDiffAt,
        laplacian_wCE2, mul_zero]⟩
  · have hnn : 0 ≤ supAdjointNorm J₂ (Ω ∪ Ω⁻¹) := supAdjointNorm_def J₂ (Ω ∪ Ω⁻¹) ▸
      Real.sSup_nonneg (by rintro _ ⟨g, _, rfl⟩; exact adjointNorm_nonneg g)
    linarith [mul_le_mul (pow_le_pow_left₀ hnn hsup_adj 2) hsup_fr hsup_fr_nn (by positivity)]
  · linarith [mul_le_mul hsup_adj hsup_fr hsup_fr_nn (by positivity)]

/-! ### 4. Counterexample 3: Failure of Single-Factor `sup_{Ω ∪ Ω⁻¹} ‖Ad_g‖` Without `1 ∈ Ω` -/

private def ptCE3 (x₀ t : ℝ) : H₂ :=
  if ht : 0 < t then UpperHalfSpace.mk (WithLp.toLp 2 (EuclideanSpace.single 0 x₀, t)) ht else 1

private theorem fst_ptCE3_of_pos {x₀ t : ℝ} (ht : 0 < t) : ((ptCE3 x₀ t : H₂) : P₂).fst 0 = x₀ := by
  have ht' : (WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) x₀, t)).snd > 0 := by simpa using ht
  rw [show ptCE3 x₀ t = UpperHalfSpace.mk (WithLp.toLp 2 (EuclideanSpace.single 0 x₀, t)) ht'
    from dite_eq_left ht, UpperHalfSpace.coe_mk]; simp

private theorem height_ptCE3_of_pos {x₀ t : ℝ} (ht : 0 < t) :
    UpperHalfSpace.height (ptCE3 x₀ t) = t := by
  have ht' : (WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) x₀, t)).snd > 0 := by simpa using ht
  rw [show ptCE3 x₀ t = UpperHalfSpace.mk (WithLp.toLp 2 (EuclideanSpace.single 0 x₀, t)) ht'
    from dite_eq_left ht, UpperHalfSpace.height_mk]; rfl

private noncomputable def logLineCE3 (x₀ s : ℝ) : H₂ :=
  UpperHalfSpace.mk (WithLp.toLp 2 (EuclideanSpace.single 0 x₀, Real.exp s)) (Real.exp_pos s)

private theorem contMDiff_logLineCE3 (x₀ : ℝ) : ContMDiff 𝓘(ℝ, ℝ) J₂ ∞ (logLineCE3 x₀) := by
  rw [← UpperHalfSpace.contMDiff_coe_comp_iff, show (UpperHalfSpace.coe ∘ logLineCE3 x₀) =
      fun s : ℝ ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ ℝ).symm
        (EuclideanSpace.single 0 x₀, Real.exp s) from funext fun _ ↦ UpperHalfSpace.coe_mk _ _]
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ ℝ).symm.contDiff.comp
    (contDiff_const.prodMk Real.contDiff_exp)).contMDiff

private theorem logLineCE3_log_eq {x₀ s : ℝ} (hs : 0 < s) :
    logLineCE3 x₀ (Real.log s) = ptCE3 x₀ s := by
  refine UpperHalfSpace.ext_fst_height ?_ (by
    rw [show UpperHalfSpace.height (logLineCE3 x₀ (Real.log s)) = Real.exp (Real.log s) from
      UpperHalfSpace.height_mk _ _, height_ptCE3_of_pos hs, Real.exp_log hs])
  have hc : ((logLineCE3 x₀ (Real.log s) : H₂) : P₂) =
      WithLp.toLp 2 (EuclideanSpace.single 0 x₀, Real.exp (Real.log s)) := UpperHalfSpace.coe_mk _ _
  have h2 : ((ptCE3 x₀ s : H₂) : P₂).fst = EuclideanSpace.single 0 x₀ := by
    ext i; rw [Fin.eq_zero i, fst_ptCE3_of_pos hs]; simp
  exact ((congrArg WithLp.fst hc).trans rfl).trans h2.symm

private theorem continuousAt_ptCE3 {x₀ t : ℝ} (ht : 0 < t) : ContinuousAt (ptCE3 x₀) t := by
  refine ((contMDiff_logLineCE3 x₀).continuous.continuousAt.comp
    (Real.continuousAt_log ht.ne')).congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; exact logLineCE3_log_eq hs

private def verticalSlice (u : H₂ → ℝ) (x₀ t : ℝ) : ℝ := u (ptCE3 x₀ t)

private def pdeVertCE3 : ScalarPDE H₂ where
  IsSolution U u := ∀ p ∈ U, ContMDiffAt J₂ 𝓘(ℝ) 2 u p ∧
    deriv (deriv (verticalSlice u ((p : P₂).fst 0))) (UpperHalfSpace.height p) = 0

private theorem isLocal_pdeVertCE3 : IsLocalScalarPDE pdeVertCE3 :=
  isLocalScalarPDE_iff.mpr fun _ _ _ _ hUV hu p hp ↦ hu p (hUV hp)

private theorem isAddConstInvariant_pdeVertCE3 : IsAddConstInvariantPDE pdeVertCE3 :=
  (isAddConstInvariantPDE_iff (P := pdeVertCE3)).mpr fun _ u c hu p hp ↦ by
    obtain ⟨hcd, hdd⟩ := hu p hp; refine ⟨hcd.add contMDiffAt_const, ?_⟩
    have hev : verticalSlice (fun y ↦ u y + c) ((p : P₂).fst 0) =ᶠ[𝓝 (UpperHalfSpace.height p)]
        fun t ↦ verticalSlice u ((p : P₂).fst 0) t + c := Eventually.of_forall fun _ ↦ rfl
    have hde : deriv (verticalSlice (fun y ↦ u y + c) ((p : P₂).fst 0)) =ᶠ[𝓝
        (UpperHalfSpace.height p)] deriv (verticalSlice u ((p : P₂).fst 0)) := by
      filter_upwards [hev.deriv] with t ht; simpa only [deriv_add_const] using ht
    rw [hde.deriv_eq]; exact hdd

private theorem isLeftInvariant_pdeVertCE3 : IsLeftInvariantPDE pdeVertCE3 :=
  (isLeftInvariantPDE_iff (P := pdeVertCE3)).mpr fun _ u hu g p hp ↦ by
    obtain ⟨hcd, hdd⟩ := hu (g * p) hp
    refine ⟨hcd.comp p ((contMDiff_mul_left (I := J₂) (a := g)).contMDiffAt.of_le le_top), ?_⟩
    set b : ℝ := UpperHalfSpace.height g; have hb : 0 < b := UpperHalfSpace.height_pos g
    have hev : verticalSlice (fun x ↦ u (g * x)) ((p : P₂).fst 0) =ᶠ[𝓝 (UpperHalfSpace.height p)]
        fun t ↦ verticalSlice u ((g * p : P₂).fst 0) (b * t) := by
      filter_upwards [isOpen_Ioi.mem_nhds (UpperHalfSpace.height_pos p)] with t ht
      dsimp only [verticalSlice]; congr 1; apply UpperHalfSpace.ext_fst_height
      · ext i; rw [Fin.eq_zero i, fst_mul_upperHalfSpace, fst_ptCE3_of_pos (mul_pos hb ht)]
        simp [fst_ptCE3_of_pos ht]
      · rw [height_mul_upperHalfSpace, height_ptCE3_of_pos ht, height_ptCE3_of_pos (mul_pos hb ht)]
    rw [hev.deriv.deriv_eq, TauCeti.deriv_deriv_comp_mul_left]
    change b ^ 2 * deriv (deriv (verticalSlice u ((g * p : P₂).fst 0)))
        (UpperHalfSpace.height g * UpperHalfSpace.height p) = 0
    rw [← height_mul_upperHalfSpace g p, hdd, mul_zero]

private theorem verticalSlice_contDiffAt {u : H₂ → ℝ} {x₀ t : ℝ} (ht : 0 < t)
    (hu : ContMDiffAt J₂ 𝓘(ℝ) 2 u (ptCE3 x₀ t)) : ContDiffAt ℝ 2 (verticalSlice u x₀) t := by
  have hc : ContDiffAt ℝ 2 (fun s ↦ u (logLineCE3 x₀ (Real.log s))) t := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (logLineCE3_log_eq ht ▸ hu).comp t ((((contMDiff_logLineCE3 x₀) (Real.log t)).of_le
      (by simp)).comp t (contMDiffAt_iff_contDiffAt.mpr
        (((Real.contDiffAt_log (n := (2 : ℕ∞))).mpr ht.ne').of_le (by simp))))
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; exact (congrArg u (logLineCE3_log_eq hs)).symm

private theorem hasComparisonPrinciple_pdeVertCE3 : HasComparisonPrinciple pdeVertCE3 := by
  rw [hasComparisonPrinciple_iff]; intro Ω hΩ_open hΩ_bdd u v hu hv hbdry y₀ hy₀
  set x₀ : ℝ := (y₀ : P₂).fst 0; set y_ht : ℝ := UpperHalfSpace.height y₀
  set S : Set ℝ := {t : ℝ | 0 < t ∧ ptCE3 x₀ t ∈ Ω}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ⟨ht_pos, htΩ⟩ ↦
    Filter.inter_mem (isOpen_Ioi.mem_nhds ht_pos)
      ((continuousAt_ptCE3 ht_pos).preimage_mem_nhds (hΩ_open.mem_nhds htΩ))
  have hy_eq : ptCE3 x₀ y_ht = y₀ := UpperHalfSpace.ext_fst_height
    (by ext i; rw [Fin.eq_zero i]; exact fst_ptCE3_of_pos (UpperHalfSpace.height_pos y₀))
    (height_ptCE3_of_pos (UpperHalfSpace.height_pos y₀))
  set J : Set ℝ := connectedComponentIn S y_ht
  have hJ_open : IsOpen J := hS_open.connectedComponentIn
  have hJ_pre : IsPreconnected J := isPreconnected_connectedComponentIn
  have hJ_sub : J ⊆ S := connectedComponentIn_subset S y_ht
  have hy_J : y_ht ∈ J := mem_connectedComponentIn ⟨UpperHalfSpace.height_pos y₀, hy_eq ▸ hy₀⟩
  have _ : CompleteSpace H₂ := instCompleteSpaceUpperHalfSpace
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (1 : H₂)
  set R0 : ℝ := max R 0; set c_lo : ℝ := (2 * Real.cosh R0)⁻¹; set c_hi : ℝ := 2 * Real.cosh R0
  have hJ_bounds : ∀ t ∈ J, c_lo ≤ t ∧ t ≤ c_hi := fun t ht ↦ by
    obtain ⟨ht_pos, htΩ⟩ := hJ_sub ht
    have hcd : Real.cosh (dist (1 : H₂) (ptCE3 x₀ t)) ≤ Real.cosh R0 := Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (le_max_right R 0), dist_comm,
        ← Metric.mem_closedBall]; exact (hR htΩ).trans (le_max_left R 0))
    rw [cosh_dist_one_upperHalfSpace, height_ptCE3_of_pos ht_pos,
      div_le_iff₀ (by positivity : 0 < 2 * t)] at hcd
    have : t ^ 2 + 1 ≤ 2 * t * Real.cosh R0 := by nlinarith [sq_nonneg ‖(ptCE3 x₀ t : P₂).fst‖]
    exact ⟨(inv_le_iff_one_le_mul₀ (by positivity)).mpr (by nlinarith [sq_nonneg t]),
      by nlinarith [sq_nonneg t]⟩
  have hJ_bdd : Bornology.IsBounded J := (Metric.isBounded_Icc c_lo c_hi).subset hJ_bounds
  set w : ℝ → ℝ := fun t ↦ verticalSlice u x₀ t - verticalSlice v x₀ t
  have hw_cd : ∀ t ∈ J, ContDiffAt ℝ 2 w t := fun t ht ↦
    (verticalSlice_contDiffAt (hJ_sub ht).1 (hu _ (hJ_sub ht).2).1).sub
      (verticalSlice_contDiffAt (hJ_sub ht).1 (hv _ (hJ_sub ht).2).1)
  have hw_dd0 : ∀ t ∈ J, deriv (deriv w) t = 0 := fun t ht ↦ by
    obtain ⟨ht_pos, htΩ⟩ := hJ_sub ht
    have hua := hu (ptCE3 x₀ t) htΩ; have hva := hv (ptCE3 x₀ t) htΩ
    rw [fst_ptCE3_of_pos ht_pos, height_ptCE3_of_pos ht_pos] at hua hva
    have huc := verticalSlice_contDiffAt ht_pos hua.1
    have hvc := verticalSlice_contDiffAt ht_pos hva.1
    have hev : deriv w =ᶠ[𝓝 t]
        fun s ↦ deriv (verticalSlice u x₀) s - deriv (verticalSlice v x₀) s := by
      filter_upwards [(huc.eventually_differentiableAt (by norm_num)).and
        (hvc.eventually_differentiableAt (by norm_num))] with s hs; exact deriv_fun_sub hs.1 hs.2
    rw [hev.deriv_eq, deriv_fun_sub huc.differentiableAt_deriv_two hvc.differentiableAt_deriv_two,
      hua.2, hva.2, sub_zero]
  obtain ⟨a, ha⟩ := hJ_open.exists_is_const_of_deriv_eq_zero hJ_pre
    (fun t ht ↦ (hw_cd t ht).differentiableAt_deriv_two.differentiableWithinAt) hw_dd0
  have hJ_conv : Convex ℝ J := Real.convex_iff_isPreconnected.mpr hJ_pre
  have hJ_ne : J.Nonempty := ⟨y_ht, hy_J⟩
  have hclos_S : ∀ b ∈ closure J, b ∈ S → b ∈ J := fun b hbc hbS ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS_open b hbS
    obtain ⟨t, htJ, htb⟩ := Metric.mem_closure_iff.mp hbc δ hδ
    change b ∈ connectedComponentIn S y_ht; rw [connectedComponentIn_eq htJ]
    exact (convex_ball b δ).isPreconnected.subset_connectedComponentIn
      (by simpa [Metric.mem_ball, dist_comm] using htb) hball (Metric.mem_ball_self hδ)
  have hclos_pos : ∀ b ∈ closure J, 0 < b := fun b hb ↦ (by positivity : 0 < c_lo).trans_le
    ((closure_minimal (fun t ht ↦ (hJ_bounds t ht).1) isClosed_Ici) hb)
  have hcw : ContinuousOn w J := fun t ht ↦ (hw_cd t ht).continuousWithinAt.mono (subset_univ J)
  have hdw : DifferentiableOn ℝ w (interior J) := fun t ht ↦
    ((hw_cd t (interior_subset ht)).differentiableAt (by norm_num)).differentiableWithinAt
  have hnot_open : ∀ b ∈ closure J, (∀ x ∈ J, x ≤ b) ∨ (∀ x ∈ J, b ≤ x) → b ∉ S := by
    rintro b hbc (hub | hlb) hbS <;>
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hJ_open b (hclos_S b hbc hbS)
    · linarith [hub (b + δ / 2) (hb (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ))]
    · linarith [hlb (b - δ / 2) (hb (by
        rw [Metric.mem_ball, Real.dist_eq, show b - δ / 2 - b = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ)]; exact half_lt_self hδ))]
  have hex_end : ∃ (b_end : ℝ) (s : ℕ → ℝ), 0 < b_end ∧ b_end ∉ S ∧ (∀ k, s k ∈ J) ∧
      Tendsto s atTop (𝓝 b_end) ∧ ∀ k, w y_ht ≤ w (s k) := by
    rcases le_or_gt 0 a with ha_nn | ha_neg
    · have hmono := monotoneOn_of_deriv_nonneg hJ_conv hcw hdw
        fun t ht ↦ (ha t (interior_subset ht)).symm ▸ ha_nn
      set b_end := sSup J; have hbc := csSup_mem_closure hJ_ne hJ_bdd.bddAbove
      obtain ⟨s0, _, hs0_t, hs0_m⟩ := exists_seq_tendsto_sSup hJ_ne hJ_bdd.bddAbove
      have hm : ∀ k, max y_ht (s0 k) ∈ J := fun k ↦ by
        rcases le_total y_ht (s0 k) with h | h
        · exact (max_eq_right h).symm ▸ hs0_m k
        · exact (max_eq_left h).symm ▸ hy_J
      exact ⟨b_end, fun k ↦ max y_ht (s0 k), hclos_pos b_end hbc,
        hnot_open b_end hbc (Or.inl fun x hx ↦ le_csSup hJ_bdd.bddAbove hx), hm,
        by simpa [max_eq_right (le_csSup hJ_bdd.bddAbove hy_J)] using
          (tendsto_const_nhds (x := y_ht)).max hs0_t, fun k ↦ hmono hy_J (hm k) (le_max_left _ _)⟩
    · have hanti := antitoneOn_of_deriv_nonpos hJ_conv hcw hdw
        fun t ht ↦ (ha t (interior_subset ht)).symm ▸ ha_neg.le
      set b_end := sInf J; have hbc := csInf_mem_closure hJ_ne hJ_bdd.bddBelow
      obtain ⟨s0, _, hs0_t, hs0_m⟩ := exists_seq_tendsto_sInf hJ_ne hJ_bdd.bddBelow
      have hm : ∀ k, min y_ht (s0 k) ∈ J := fun k ↦ by
        rcases le_total y_ht (s0 k) with h | h
        · exact (min_eq_left h).symm ▸ hy_J
        · exact (min_eq_right h).symm ▸ hs0_m k
      exact ⟨b_end, fun k ↦ min y_ht (s0 k), hclos_pos b_end hbc,
        hnot_open b_end hbc (Or.inr fun x hx ↦ csInf_le hJ_bdd.bddBelow hx), hm,
        by simpa [min_eq_right (csInf_le hJ_bdd.bddBelow hy_J)] using
          (tendsto_const_nhds (x := y_ht)).min hs0_t, fun k ↦ hanti (hm k) hy_J (min_le_left _ _)⟩
  obtain ⟨b_end, s, hb_pos, hb_not_S, hs_J, hs_tend, hw_mono⟩ := hex_end
  have hleaves := leavesCompactSubsets_of_tendsto_notMem (fun k ↦ (hJ_sub (hs_J k)).2)
    (fun hmem ↦ hb_not_S ⟨hb_pos, hmem⟩) ((continuousAt_ptCE3 hb_pos).tendsto.comp hs_tend)
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := ((limsup_coe_ereal_nonpos_iff.mp
    (hbdry (fun k ↦ ptCE3 x₀ (s k)) hleaves)) ((u y₀ - v y₀) / 2)
    (half_pos (sub_pos.mpr hlt))).exists
  have hwk : u y₀ - v y₀ ≤ u (ptCE3 x₀ (s k)) - v (ptCE3 x₀ (s k)) := by
    have h := hw_mono k; dsimp only [w, verticalSlice] at h; rwa [hy_eq] at h
  linarith

private def hCE3 (z : ℝ) : ℝ := z / (1 + (1000000 * z) ^ 2)
private def hDerivCE3 (z : ℝ) : ℝ := (1 - (1000000 * z) ^ 2) / (1 + (1000000 * z) ^ 2) ^ 2

private theorem hasDerivAt_hCE3 (z : ℝ) : HasDerivAt hCE3 (hDerivCE3 z) z := by
  have hden : 1 + (1000000 * z) ^ 2 ≠ 0 := by positivity
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + (1000000 * s) ^ 2) (2 * (1000000 * z) * 1000000) z := by
    simpa using ((by simpa using (hasDerivAt_id z).const_mul (1000000 : ℝ) :
      HasDerivAt (fun s : ℝ ↦ (1000000 : ℝ) * s) 1000000 z).pow 2).const_add (1 : ℝ)
  refine ((hasDerivAt_id z).fun_div hd hden).congr_deriv ?_
  dsimp only [hDerivCE3]; field_simp [hden]; simp only [id_eq]; ring

private def uCE3_amb (q : P₂) : ℝ := hCE3 (q.fst 0 - 1 / 10) * (8 - q.snd)
private theorem contDiff_uCE3_amb : ContDiff ℝ ∞ uCE3_amb :=
  ((contDiff_id.div (contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2))
    fun _ ↦ by positivity).comp (xCoordCLM.contDiff.sub contDiff_const)).mul
    (contDiff_const.sub yCoordCLM.contDiff)

private theorem norm_mgradient_uCE3 (p : H₂) :
    ‖mgradient J₂ (uCE3_amb ∘ UpperHalfSpace.coe) p‖ =
      UpperHalfSpace.height p * √((hDerivCE3 ((p : P₂).fst 0 - 1 / 10) *
        (8 - UpperHalfSpace.height p)) ^ 2 + (-hCE3 ((p : P₂).fst 0 - 1 / 10)) ^ 2) := by
  have hx := (hasDerivAt_hCE3 ((p : P₂).fst 0 - 1 / 10)).comp_hasFDerivAt (p : P₂)
    (xCoordCLM.hasFDerivAt.sub_const (1 / 10 : ℝ))
  have hy := (hasDerivAt_const (p : P₂).snd (8 : ℝ) |>.sub
    (hasDerivAt_id (p : P₂).snd)).comp_hasFDerivAt (p : P₂) yCoordCLM.hasFDerivAt
    |>.congr_fderiv (by ext v; simp : _ = (-1 : ℝ) • yCoordCLM)
  refine uhs_norm_mgradient_eq ((hx.mul hy).congr_fderiv ?_)
  ext v; simp [UpperHalfSpace.snd_coe, xCoordCLM_apply, yCoordCLM_apply]; ring

private theorem uhs_adjointNorm_le_9 {q : H₂} (hy : UpperHalfSpace.height q ≤ 8)
    (hx : |(q : P₂).fst 0| ≤ 1) : adjointNorm J₂ q ≤ 9 :=
  (uhs_adjointNorm_le q).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by
    rw [← sq_abs ((q : P₂).fst 0)]
    nlinarith [UpperHalfSpace.height_pos q, abs_nonneg ((q : P₂).fst 0)]⟩)

private theorem ce3_frontier_arith {x y : ℝ}
    (hell : ((x - 1 / 10) / (1 / 1000)) ^ 2 + ((y - 65 / 16) / (63 / 16)) ^ 2 = 1)
    (hy_pos : 0 < y) :
    y * √((hDerivCE3 (x - 1 / 10) * (8 - y)) ^ 2 + (-hCE3 (x - 1 / 10)) ^ 2) < 5 / 4 := by
  set z : ℝ := x - 1 / 10
  have hz_abs : |z| ≤ 1 / 1000 := abs_le.mpr (abs_le_of_sq_le_sq' ((div_le_one (by norm_num)).mp
    (by rw [← div_pow]; linarith [sq_nonneg ((y - 65 / 16) / (63 / 16))])) (by norm_num))
  have hy_abs : |y - 65 / 16| ≤ 63 / 16 := abs_le.mpr (abs_le_of_sq_le_sq'
    ((div_le_one (by norm_num)).mp
      (by rw [← div_pow]; linarith [sq_nonneg (z / (1 / 1000 : ℝ))])) (by norm_num))
  have hy_bounds : (1 / 8 : ℝ) ≤ y ∧ y ≤ 8 :=
    ⟨by linarith [(abs_le.mp hy_abs).1], by linarith [(abs_le.mp hy_abs).2]⟩
  have hz_bound : |hCE3 z| ≤ 1 / 1000 := by
    dsimp only [hCE3]; rw [abs_div, abs_of_pos (by positivity : 0 < 1 + (1000000 * z) ^ 2)]
    exact (div_le_self (abs_nonneg z) (by linarith [sq_nonneg (1000000 * z)])).trans hz_abs
  have hd_le : |hDerivCE3 z| ≤ 1 := by
    have hdp : (0 : ℝ) < (1 + (1000000 * z) ^ 2) ^ 2 := by positivity
    dsimp only [hDerivCE3]; rw [abs_div, abs_of_pos hdp, div_le_one hdp, abs_le]
    constructor <;> nlinarith [sq_nonneg (1000000 * z)]
  have hsqrt_le := Real.sqrt_add_le_add_sqrt ((hDerivCE3 z * (8 - y)) ^ 2) ((-hCE3 z) ^ 2)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_neg] at hsqrt_le
  have hy_h : y * |hCE3 z| ≤ 8 / 1000 := by
    linarith [mul_le_mul hy_bounds.2 hz_bound (abs_nonneg _) (by norm_num)]
  suffices hmain : y * |hDerivCE3 z * (8 - y)| < 12 / 10 by
    linarith [mul_le_mul_of_nonneg_left hsqrt_le hy_pos.le]
  by_cases hz_big : (1 / 100000 : ℝ) ≤ |z|
  · have hs : (100 : ℝ) ≤ (1000000 * z) ^ 2 := by
      have : (10 : ℝ) ≤ |1000000 * z| := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      nlinarith [sq_abs (1000000 * z)]
    have hds : |hDerivCE3 z| ≤ 1 / 101 := by
      have hdp : (0 : ℝ) < (1 + (1000000 * z) ^ 2) ^ 2 := by positivity
      dsimp only [hDerivCE3]; rw [abs_div, abs_of_pos hdp, div_le_iff₀ hdp, abs_le]
      constructor <;> nlinarith [sq_nonneg (1000000 * z)]
    have hm1 : |hDerivCE3 z * (8 - y)| ≤ (1 / 101 : ℝ) * 8 := by
      rw [abs_mul]
      exact mul_le_mul hds (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
    nlinarith [mul_le_mul hy_bounds.2 hm1 (abs_nonneg _) (by positivity)]
  · push Not at hz_big
    have hz_sq : (z / (1 / 1000 : ℝ)) ^ 2 < 1 / 10000 := by
      rw [div_pow]; linarith [div_lt_div_of_pos_right (by nlinarith [sq_abs z, abs_nonneg z] :
        z ^ 2 < (1 / 100000 : ℝ) ^ 2) (by norm_num : (0 : ℝ) < (1 / 1000 : ℝ) ^ 2)]
    have hyc_gt : (63 / 16 * (999 / 1000) : ℝ) < |y - 65 / 16| := by
      have h1 : (9999 / 10000 : ℝ) < ((y - 65 / 16) / (63 / 16)) ^ 2 := by linarith
      rw [div_pow, lt_div_iff₀ (by norm_num)] at h1
      nlinarith [sq_abs (y - 65 / 16), abs_nonneg (y - 65 / 16)]
    rcases lt_or_ge (65 / 16 : ℝ) y with hy_hi | hy_lo
    · have : |8 - y| < 1 / 250 := by
        rw [abs_of_pos (by linarith)] at hyc_gt; rw [abs_of_nonneg (by linarith)]; linarith
      have hm1 : |hDerivCE3 z * (8 - y)| ≤ 1 / 250 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hd_le (abs_nonneg (8 - y))).trans (by linarith)
      nlinarith [mul_le_mul hy_bounds.2 hm1 (abs_nonneg _) (by positivity)]
    · have hy_sm : y < 1 / 8 + 1 / 250 := by rw [abs_of_nonpos (by linarith)] at hyc_gt; linarith
      have hm1 : |hDerivCE3 z * (8 - y)| ≤ 8 := by
        rw [abs_mul]; simpa using mul_le_mul hd_le (abs_le.mpr ⟨by linarith, by linarith⟩)
          (abs_nonneg _) (by positivity)
      nlinarith [mul_le_mul hy_sm.le hm1 (abs_nonneg _) (by positivity)]

/-- Counterexample showing necessity of `1 ∈ Ω` for the single-factor gradient bound: on `ℍ²`, a
local, left-invariant, additive-constant-invariant PDE with comparison principle, a bounded `C¹`
ellipse `Ω` (`1 ∉ Ω`), and a smooth solution `u` violate `sup_{Ω ∪ Ω⁻¹} ‖Ad‖ sup_{∂Ω} ‖∇ u‖`. -/
theorem counterexample_theorem2_single_factor_without_one_mem :
    ∃ (P : ScalarPDE (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))))
      (Ω : Set (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))))
      (u : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → ℝ),
      IsLocalScalarPDE P ∧ IsLeftInvariantPDE P ∧ IsAddConstInvariantPDE P ∧
      HasComparisonPrinciple P ∧
      IsBoundedC1Domain 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) Ω ∧
      (1 : UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) ∉ Ω ∧
      (∀ x ∈ closure Ω,
        ContMDiffAt 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) 𝓘(ℝ) 1 u x) ∧
      P.IsSolution Ω u ∧
      supAdjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) (Ω ∪ Ω⁻¹) *
          supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) (frontier Ω) u <
        supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) Ω u := by
  have _ : CompleteSpace H₂ := instCompleteSpaceUpperHalfSpace
  have _ : ProperSpace H₂ := properSpace_of_completeSpace (I := J₂)
  set Ω : Set H₂ := {p : H₂ | (((p : P₂).fst 0 - 1 / 10) / (1 / 1000)) ^ 2 +
    ((UpperHalfSpace.height p - 65 / 16) / (63 / 16)) ^ 2 < 1}
  set u : H₂ → ℝ := uCE3_amb ∘ UpperHalfSpace.coe
  have hΩ_dom : IsBoundedC1Domain J₂ Ω :=
    uhs_isBoundedC1Domain_ellipse (by norm_num) (by norm_num) (by norm_num)
  have h1_not_Ω : (1 : H₂) ∉ Ω := fun hmem ↦ by
    change (((((1 : H₂) : P₂).fst 0 - 1 / 10) / (1 / 1000)) ^ 2 +
      ((UpperHalfSpace.height (1 : H₂) - 65 / 16) / (63 / 16)) ^ 2 < 1) at hmem
    rw [fst_one_upperHalfSpace, height_one_upperHalfSpace] at hmem
    simp only [PiLp.zero_apply] at hmem; nlinarith [sq_nonneg ((1 - 65 / 16 : ℝ) / (63 / 16))]
  have hu_cmd : ContMDiff J₂ 𝓘(ℝ) 1 u := (contMDiff_iff_contDiff.mpr
    (contDiff_uCE3_amb.of_le (by simp))).comp
      ((UpperHalfSpace.contMDiff_coe (E := E₁)).of_le (by simp))
  have hu_sol : pdeVertCE3.IsSolution Ω u := fun p _ ↦ by
    refine ⟨(contMDiffAt_iff_contDiffAt.mpr (contDiff_uCE3_amb.of_le (by simp)).contDiffAt).comp p
      ((UpperHalfSpace.contMDiff_coe (E := E₁)).of_le (by simp) p), ?_⟩
    set x₀ : ℝ := (p : P₂).fst 0
    have hev : verticalSlice u x₀ =ᶠ[𝓝 (UpperHalfSpace.height p)]
        fun t ↦ hCE3 (x₀ - 1 / 10) * (8 - t) := by
      filter_upwards [isOpen_Ioi.mem_nhds (UpperHalfSpace.height_pos p)] with t ht
      dsimp only [verticalSlice, u, Function.comp_apply, uCE3_amb]
      rw [fst_ptCE3_of_pos ht, UpperHalfSpace.snd_coe, height_ptCE3_of_pos ht]
    have hde : deriv (verticalSlice u x₀) =ᶠ[𝓝 (UpperHalfSpace.height p)]
        fun _ ↦ -hCE3 (x₀ - 1 / 10) := by
      filter_upwards [hev.deriv] with t ht
      rw [ht, (by simpa [mul_neg] using
        ((hasDerivAt_const t (8 : ℝ)).sub (hasDerivAt_id t)).const_mul _ :
        HasDerivAt (fun s : ℝ ↦ hCE3 (x₀ - 1 / 10) * (8 - s)) (-hCE3 (x₀ - 1 / 10)) t).deriv]
    rw [hde.deriv_eq, deriv_const]
  have hΩ_bounds : ∀ p ∈ Ω, (1 / 8 : ℝ) < UpperHalfSpace.height p ∧
      UpperHalfSpace.height p < 8 ∧ |(p : P₂).fst 0 - 1 / 10| < 1 / 1000 := fun p (hp : _ < 1) ↦ by
    have hx_sq : ((p : P₂).fst 0 - 1 / 10) ^ 2 < (1 / 1000 : ℝ) ^ 2 := (div_lt_one (by norm_num)).mp
      (by rw [← div_pow]; linarith [sq_nonneg ((UpperHalfSpace.height p - 65 / 16) / (63 / 16))])
    have hy_sq : (UpperHalfSpace.height p - 65 / 16) ^ 2 < (63 / 16 : ℝ) ^ 2 :=
      (div_lt_one (by norm_num)).mp (by
        rw [← div_pow]; linarith [sq_nonneg (((p : P₂).fst 0 - 1 / 10) / (1 / 1000 : ℝ))])
    have := abs_lt_of_sq_lt_sq' hy_sq (by norm_num)
    exact ⟨by linarith, by linarith, abs_lt.mpr (abs_lt_of_sq_lt_sq' hx_sq (by norm_num))⟩
  set p₀ : H₂ := UpperHalfSpace.mk
    (WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (1 / 10 : ℝ), (4 : ℝ))) (by norm_num)
  have hp₀_mem : p₀ ∈ Ω := by
    change (((p₀ : P₂).fst 0 - 1 / 10) / (1 / 1000)) ^ 2 +
        ((UpperHalfSpace.height p₀ - 65 / 16) / (63 / 16)) ^ 2 < 1
    rw [UpperHalfSpace.coe_mk, UpperHalfSpace.height_mk]; norm_num
  have hsup_adj : supAdjointNorm J₂ (Ω ∪ Ω⁻¹) ≤ 9 := by
    rw [supAdjointNorm_def]; refine csSup_le ⟨_, ⟨p₀, Or.inl hp₀_mem, rfl⟩⟩ ?_
    rintro _ ⟨q, hq | hq, rfl⟩
    · obtain ⟨_, hhi, hx⟩ := hΩ_bounds q hq
      exact uhs_adjointNorm_le_9 hhi.le
        (abs_le.mpr ⟨by linarith [abs_lt.mp hx], by linarith [abs_lt.mp hx]⟩)
    · obtain ⟨hlo, _, hx⟩ := hΩ_bounds q⁻¹ (Set.mem_inv.mp hq)
      have hp := UpperHalfSpace.height_pos q
      rw [height_inv_upperHalfSpace, lt_inv_comm₀ (by norm_num) hp] at hlo
      rw [show ((q⁻¹ : H₂) : P₂).fst 0 = -(UpperHalfSpace.height q)⁻¹ * (q : P₂).fst 0 by
        rw [fst_inv_upperHalfSpace]; simp [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]] at hx
      have hx_abs : |-(UpperHalfSpace.height q)⁻¹ * (q : P₂).fst 0| < 1 / 1000 + 1 / 10 := by
        have := abs_add_le (-(UpperHalfSpace.height q)⁻¹ * (q : P₂).fst 0 - 1 / 10) (1 / 10)
        simp only [sub_add_cancel] at this
        linarith [show |(1 / 10 : ℝ)| = 1 / 10 by norm_num, abs_lt.mp hx]
      rw [abs_mul, abs_neg, abs_inv, abs_of_pos hp, inv_mul_lt_iff₀ hp] at hx_abs
      exact uhs_adjointNorm_le_9 (by linarith : UpperHalfSpace.height q ≤ 8) (by nlinarith)
  have hsup_fr : supNormGrad J₂ (frontier Ω) u ≤ 5 / 4 := by
    have hfr_ne : (frontier Ω).Nonempty := ⟨ptCE3 (1 / 10) 8, by
      have h0 : Tendsto (fun k : ℕ ↦ (8 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 8) := by
        simpa using (tendsto_const_nhds (x := (8 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      refine mem_closure_of_tendsto ((continuousAt_ptCE3 (by norm_num : (0 : ℝ) < 8)).tendsto.comp
        h0) (Eventually.of_forall fun k ↦ ?_)
      have hk : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      have hh : (0 : ℝ) < 8 - 1 / ((k : ℝ) + 2) := by linarith
      change (((ptCE3 (1 / 10) (8 - 1 / ((k : ℝ) + 2)) : P₂).fst 0 - 1 / 10) / (1 / 1000)) ^ 2 +
        ((UpperHalfSpace.height (ptCE3 (1 / 10) (8 - 1 / ((k : ℝ) + 2))) - 65 / 16) /
          (63 / 16)) ^ 2 < 1
      rw [fst_ptCE3_of_pos hh, height_ptCE3_of_pos hh, sub_self, zero_div, zero_pow two_ne_zero,
        zero_add, ← sq_abs]
      exact (sq_lt_one_iff₀ (abs_nonneg _)).mpr
        (abs_lt.mpr ⟨by linarith [(by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2))],
          by linarith [(by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2))]⟩), by
      rw [((isC1OpenSubset_iff J₂).mp ((isBoundedC1Domain_iff J₂).mp hΩ_dom).1).1.interior_eq]
      intro hmem; change (((ptCE3 (1 / 10) 8 : P₂).fst 0 - 1 / 10) / (1 / 1000)) ^ 2 +
        ((UpperHalfSpace.height (ptCE3 (1 / 10) 8) - 65 / 16) / (63 / 16)) ^ 2 < 1 at hmem
      rw [fst_ptCE3_of_pos (by norm_num), height_ptCE3_of_pos (by norm_num)] at hmem
      norm_num at hmem⟩
    rw [supNormGrad_def]; refine csSup_le (hfr_ne.image _) ?_; rintro _ ⟨p, hp, rfl⟩
    have hell : (((p : P₂).fst 0 - 1 / 10) / (1 / 1000)) ^ 2 +
        ((UpperHalfSpace.height p - 65 / 16) / (63 / 16)) ^ 2 = 1 := by
      have hcoe := (UpperHalfSpace.contMDiff_coe (E := E₁)).continuous
      have hy : Continuous fun q : H₂ ↦ UpperHalfSpace.height q := by
        rw [show (fun q : H₂ ↦ UpperHalfSpace.height q) = yCoordCLM ∘ UpperHalfSpace.coe from
          funext fun q ↦ (UpperHalfSpace.snd_coe q).symm]; exact yCoordCLM.continuous.comp hcoe
      exact frontier_lt_subset_eq
        ((((xCoordCLM.continuous.comp hcoe |>.sub continuous_const).div_const _).pow 2).add
          (((hy.sub continuous_const).div_const _).pow 2)) continuous_const hp
    change ‖mgradient J₂ (uCE3_amb ∘ UpperHalfSpace.coe) p‖ ≤ 5 / 4
    rw [norm_mgradient_uCE3 p]; exact (ce3_frontier_arith hell (UpperHalfSpace.height_pos p)).le
  have hsup_fr_nn : 0 ≤ supNormGrad J₂ (frontier Ω) u :=
    supNormGrad_def J₂ (frontier Ω) u ▸
      Real.sSup_nonneg (by rintro _ ⟨p, _, rfl⟩; exact norm_nonneg _)
  have h16_le : 16 ≤ supNormGrad J₂ Ω u := by
    have hgrad_p₀ : ‖mgradient J₂ u p₀‖ = 16 := by
      rw [show u = uCE3_amb ∘ UpperHalfSpace.coe from rfl, norm_mgradient_uCE3 p₀,
        show (p₀ : P₂).fst 0 = 1 / 10 by rw [UpperHalfSpace.coe_mk]; simp, UpperHalfSpace.height_mk]
      norm_num [hCE3, hDerivCE3]
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rw [supNormGrad_def, ← hgrad_p₀]
    exact le_csSup ((((isBoundedC1Domain_iff J₂).mp hΩ_dom).2.2.isCompact_closure.image
      (TauCeti.Manifold.continuous_norm_mgradient hu_cmd)).bddAbove.mono
      (image_mono subset_closure)) ⟨p₀, hp₀_mem, rfl⟩
  refine ⟨pdeVertCE3, Ω, u, isLocal_pdeVertCE3, isLeftInvariant_pdeVertCE3,
    isAddConstInvariant_pdeVertCE3, hasComparisonPrinciple_pdeVertCE3, hΩ_dom, h1_not_Ω,
    fun x _ ↦ hu_cmd x, hu_sol, by
      linarith [mul_le_mul hsup_adj hsup_fr hsup_fr_nn (by positivity)]⟩

/-! ### 5. Counterexample 4: Necessity of Boundedness in Proposition 1 -/

/-- Counterexample showing necessity of `Bornology.IsBounded Λ` for the adjoint maximum
principle: on `ℍ²`, `Λ = (closedBall 1 1)ᶜ` has nonempty frontier `∂Λ` with
`sup_{∂Λ} ‖Ad_g‖ ≤ cosh 1 + sinh 1 = e`, yet contains `h = (0, e²)` with `‖Ad_h‖ = e² > e`. -/
theorem counterexample_prop1_unbounded_domain :
    ∃ (Λ : Set (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))))
      (h : UpperHalfSpace (EuclideanSpace ℝ (Fin 1))),
      IsOpen Λ ∧ ¬ Bornology.IsBounded Λ ∧ (frontier Λ).Nonempty ∧
        Bornology.IsBounded (frontier Λ) ∧
        BddAbove (adjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) '' frontier Λ) ∧
        h ∈ Λ ∧
        supAdjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) (frontier Λ) <
          adjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) h := by
  set Λ : Set H₂ := (Metric.closedBall (1 : H₂) 1)ᶜ; set h : H₂ := verticalPoint (E := E₁) 2
  have hfr_pt : verticalPoint (E := E₁) 1 ∈ frontier Λ := by
    rw [frontier_compl]
    refine ⟨subset_closure (verticalPoint_mem_closedBall_one zero_le_one), fun hint ↦ ?_⟩
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp isOpen_interior (verticalPoint (E := E₁) 1) hint
    have hd := (IsometryClass.isometry (TauCeti.mulLeftIsom
      ((isLeftInvariantMetric_iff J₂).mp isLeftInvariantMetric_upperHalfSpace)
      (verticalPoint (E := E₁) 1))).dist_eq (verticalPoint (E := E₁) (r / 2)) (1 : H₂)
    simp only [TauCeti.mulLeftIsom_apply, mul_one, ← verticalPoint_add] at hd
    have hcb : verticalPoint (E := E₁) (1 + r / 2) ∈ Metric.closedBall (1 : H₂) 1 := interior_subset
      (hr_sub (by rw [Metric.mem_ball, hd, dist_comm, dist_one_verticalPoint,
        abs_of_pos (half_pos hr_pos)]; exact half_lt_self hr_pos))
    rw [Metric.mem_closedBall, dist_comm, dist_one_verticalPoint, abs_of_pos (by linarith)] at hcb
    linarith
  have hfr_sub : frontier Λ ⊆ Metric.sphere (1 : H₂) 1 :=
    frontier_compl (Metric.closedBall (1 : H₂) 1) ▸ Metric.frontier_closedBall_subset_sphere
  have hfr_ub : Real.exp 1 ∈ upperBounds (adjointNorm J₂ '' frontier Λ) := by
    rintro _ ⟨g, hg, rfl⟩
    exact (Real.cosh_add_sinh 1).symm ▸ adjointNorm_le_of_mem_closedBall zero_le_one
      (Metric.sphere_subset_closedBall (hfr_sub hg))
  refine ⟨Λ, h, Metric.isClosed_closedBall.isOpen_compl, ?_, ⟨verticalPoint 1, hfr_pt⟩,
    Metric.isBounded_sphere.subset hfr_sub, ⟨Real.exp 1, hfr_ub⟩, ?_, ?_⟩
  · intro hbdd; obtain ⟨C, hC⟩ := hbdd.subset_closedBall (1 : H₂)
    have hmc := hC (show verticalPoint (E := E₁) (max C 1 + 1) ∉ Metric.closedBall (1 : H₂) 1 by
      rw [Metric.mem_closedBall, dist_comm, dist_one_verticalPoint,
        abs_of_pos (by linarith [le_max_right C 1])]; linarith [le_max_right C 1])
    rw [Metric.mem_closedBall, dist_comm, dist_one_verticalPoint,
      abs_of_pos (by linarith [le_max_right C 1])] at hmc; linarith [le_max_left C 1]
  · change h ∉ Metric.closedBall (1 : H₂) 1
    rw [Metric.mem_closedBall, dist_comm, dist_one_verticalPoint, abs_of_pos zero_lt_two]; norm_num
  · rw [adjointNorm_verticalPoint_of_nonneg (by rw [finrank_euclideanSpace_fin]) zero_le_two]
    exact (supAdjointNorm_def J₂ (frontier Λ) ▸ csSup_le (Set.Nonempty.image _
      ⟨verticalPoint 1, hfr_pt⟩) hfr_ub).trans_lt (Real.exp_lt_exp.mpr one_lt_two)

/-! ### 6. Joint Intended-Domain Non-Vacuity Witnesses on `ℍ²` -/

private theorem laplaceBeltramiPDE_isSolution_one_uhs :
    (laplaceBeltramiPDE J₂ H₂).IsSolution univ (fun _ : H₂ ↦ (1 : ℝ)) :=
  (laplaceBeltramiPDE_isSolution_iff _).mpr
    fun x _ ↦ ⟨contMDiffAt_const, laplaceBeltrami_const J₂ 1 x⟩

private theorem limsup_sphere_one_uhs (w : ℝ → ℝ) (o : H₂) :
    Filter.limsup (fun R : ℝ ↦ ((w R *
      supNormGrad J₂ (Metric.sphere o R) (fun _ : H₂ ↦ (1 : ℝ)) : ℝ) : EReal)) atTop = 0 := by
  have hsup : ∀ R, supNormGrad J₂ (Metric.sphere o R) (fun _ : H₂ ↦ (1 : ℝ)) = 0 := fun R ↦ by
    rw [supNormGrad_def]; rcases (Metric.sphere o R).eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · refine le_antisymm (csSup_le (hne.image _) (by
        rintro _ ⟨p, _, rfl⟩
        have hmg : mgradient J₂ (fun _ : H₂ ↦ (1 : ℝ)) p = 0 := by
          rw [mgradient_eq_zero_iff]; ext v
          rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
        simp [hmg])) (Real.sSup_nonneg (by rintro _ ⟨p, _, rfl⟩; exact norm_nonneg _))
  rw [show (fun R : ℝ ↦ ((w R * supNormGrad J₂ (Metric.sphere o R)
      (fun _ : H₂ ↦ (1 : ℝ)) : ℝ) : EReal)) = fun _ ↦ (0 : EReal) from
    funext fun R ↦ by rw [hsup]; simp]; exact limsup_const 0

private theorem uhs_laplaceBeltrami_props :
    IsLocalScalarPDE (laplaceBeltramiPDE J₂ H₂) ∧
      IsGeometricPDE J₂ (laplaceBeltramiPDE J₂ H₂) ∧
      IsLeftInvariantPDE (laplaceBeltramiPDE J₂ H₂) ∧
      IsAddConstInvariantPDE (laplaceBeltramiPDE J₂ H₂) ∧
      HasComparisonPrinciple (laplaceBeltramiPDE J₂ H₂) :=
  have _ : CompleteSpace H₂ := instCompleteSpaceUpperHalfSpace
  have h1 : 1 ≤ Module.finrank ℝ P₂ := by rw [finrank_P₂]; omega
  ⟨isLocalScalarPDE_laplaceBeltramiPDE J₂, isGeometricPDE_laplaceBeltramiPDE J₂,
    isLeftInvariantPDE_laplaceBeltramiPDE J₂ isLeftInvariantMetric_upperHalfSpace,
    isAddConstInvariantPDE_laplaceBeltramiPDE J₂ h1,
    hasComparisonPrinciple_laplaceBeltramiPDE J₂ h1⟩

/-- Joint intended-domain witness on `ℍ²` (`Ω = Metric.ball 1 1`, `u(x, y) = x`) satisfying every
hypothesis and all three boundary gradient estimates for `laplaceBeltramiPDE`. -/
theorem nonvacuous_theorem2_upperHalfSpace :
    ∃ (Ω : Set (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))))
      (u : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → ℝ),
      IsLeftInvariantMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) ∧
      IsLocalScalarPDE (laplaceBeltramiPDE 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))) ∧
      IsLeftInvariantPDE (laplaceBeltramiPDE 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))) ∧
      IsAddConstInvariantPDE (laplaceBeltramiPDE 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))) ∧
      HasComparisonPrinciple (laplaceBeltramiPDE 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))) ∧
      IsBoundedC1Domain 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) Ω ∧
      (1 : UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) ∈ Ω ∧
      (∀ x ∈ closure Ω,
        ContMDiffAt 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) 𝓘(ℝ) 1 u x) ∧
      (laplaceBeltramiPDE 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))).IsSolution Ω u ∧
      (∃ a b : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)), a ∈ Ω ∧ b ∈ Ω ∧ u a ≠ u b) ∧
      supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) Ω u ≤
        supAdjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) (Ω⁻¹ * Ω) *
          supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) (frontier Ω) u ∧
      supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) Ω u ≤
        supAdjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) (Ω ∪ Ω⁻¹) ^ 2 *
          supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) (frontier Ω) u ∧
      ‖mgradient 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) u
          (1 : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))‖ ≤
        supAdjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) (Ω ∪ Ω⁻¹) *
          supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) (frontier Ω) u := by
  have _ : CompleteSpace H₂ := instCompleteSpaceUpperHalfSpace
  set Ω : Set H₂ := Metric.ball (1 : H₂) 1; set u : H₂ → ℝ := fun p ↦ (p : P₂).fst 0
  obtain ⟨hloc, _, hleft, hadd, hcomp⟩ := uhs_laplaceBeltrami_props
  have hL := isLeftInvariantMetric_upperHalfSpace (E := E₁)
  have hΩ := uhs_isBoundedC1Domain_ball_one zero_lt_one
  have hone : (1 : H₂) ∈ Ω := mem_ball_self zero_lt_one
  have hu₀_cd : ContDiff ℝ 2 (fun q : P₂ ↦ q.fst 0) := xCoordCLM.contDiff.of_le le_top
  have hu_reg : ∀ x ∈ closure Ω, ContMDiffAt J₂ 𝓘(ℝ) 1 u x := fun x _ ↦
    (contMDiffAt_iff_contDiffAt.mpr (hu₀_cd.of_le (by simp)).contDiffAt).comp x
      ((UpperHalfSpace.contMDiff_coe (E := E₁)).of_le (by simp) x)
  have hu_sol : (laplaceBeltramiPDE J₂ H₂).IsSolution Ω u :=
    (laplaceBeltramiPDE_isSolution_iff _).mpr fun p _ ↦
      ⟨(contMDiffAt_iff_contDiffAt.mpr hu₀_cd.contDiffAt).comp p
        ((UpperHalfSpace.contMDiff_coe (E := E₁)).of_le (by simp) p), by
        change laplaceBeltrami J₂ ((fun q : P₂ ↦ q.fst 0) ∘ UpperHalfSpace.coe) p = 0
        rw [uhs_laplaceBeltrami_comp_coe hu₀_cd.contDiffAt, laplacian_xCoord, mul_zero]⟩
  refine ⟨Ω, u, hL, hloc, hleft, hadd, hcomp, hΩ, hone, hu_reg, hu_sol, ?_,
    supNormGrad_le_supAdjointNorm_inv_mul_of_isBoundedC1Domain hL hloc hleft hadd hcomp hΩ hu_reg
      hu_sol,
    supNormGrad_le_sq_supAdjointNorm_union_inv hL hloc hleft hadd hcomp hΩ hu_reg hu_sol,
    norm_mgradient_one_le_supAdjointNorm_union_inv hL hloc hleft hadd hcomp hΩ hone hu_reg hu_sol⟩
  set b : H₂ := UpperHalfSpace.mk (WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (1 / 10 : ℝ),
    (1 : ℝ))) (by norm_num)
  have hb_mem : b ∈ Ω := by
    rw [mem_ball_one_upperHalfSpace_iff zero_lt_one,
      show ‖(b : P₂).fst‖ ^ 2 = (1 / 10 : ℝ) ^ 2 by
        rw [UpperHalfSpace.coe_mk, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp,
      UpperHalfSpace.height_mk]
    have hch : (201 / 200 : ℝ) < Real.cosh 1 := by
      rw [Real.cosh_eq]; linarith [Real.exp_one_gt_d9, Real.exp_pos (-1 : ℝ)]
    have := Real.cosh_sq_sub_sinh_sq 1; simp only [WithLp.toLp_snd]
    linarith [show (1 - Real.cosh 1) ^ 2 = 1 - 2 * Real.cosh 1 + Real.cosh 1 ^ 2 by ring]
  exact ⟨1, b, hone, hb_mem, by
    change ((1 : H₂) : P₂).fst 0 ≠ (b : P₂).fst 0
    rw [fst_one_upperHalfSpace, UpperHalfSpace.coe_mk]; simp⟩

/-- Joint intended-domain witness on `ℍ²` (`Λ = Metric.ball 1 1`, `h = 1 ∈ Λ`) satisfying the
strong interior bound and boundary identity for `adjointNorm`. -/
theorem nonvacuous_proposition1_upperHalfSpace :
    ∃ (Λ : Set (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))))
      (h : UpperHalfSpace (EuclideanSpace ℝ (Fin 1))),
      2 ≤ Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) ∧
      IsLeftInvariantMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) ∧
      (∀ (g : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))
        (u v : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) g),
        LinearIndependent ℝ ![u, v] →
        (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
          (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection
            𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))) g u v < 0) ∧
      IsOpen Λ ∧ Bornology.IsBounded Λ ∧ h ∈ Λ ∧
      adjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) h <
        supAdjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) (frontier Λ) ∧
      supAdjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) Λ =
        supAdjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) (frontier Λ) :=
  ⟨Metric.ball (1 : H₂) 1, 1, by rw [finrank_P₂], isLeftInvariantMetric_upperHalfSpace,
    sectionalCurvature_upperHalfSpace_neg, Metric.isOpen_ball, Metric.isBounded_ball,
    Metric.mem_ball_self zero_lt_one,
    adjointNorm_lt_supAdjointNorm_frontier (by rw [finrank_P₂]) isLeftInvariantMetric_upperHalfSpace
      sectionalCurvature_upperHalfSpace_neg Metric.isOpen_ball Metric.isBounded_ball
      (Metric.mem_ball_self zero_lt_one),
    supAdjointNorm_eq_supAdjointNorm_frontier (by rw [finrank_P₂])
      isLeftInvariantMetric_upperHalfSpace sectionalCurvature_upperHalfSpace_neg
      Metric.isOpen_ball Metric.isBounded_ball⟩

/-- Joint intended-domain witness on `ℍ²` (`R = 1 > 0`) verifying
`sup_{B_R} ‖Ad_g‖ = cosh R + sinh R` on closed balls, spheres, and open balls. -/
theorem nonvacuous_proposition2_upperHalfSpace :
    ∃ R : ℝ, 0 < R ∧
      supAdjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (Metric.closedBall (1 : UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) R) =
        Real.cosh R + Real.sinh R ∧
      supAdjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (Metric.sphere (1 : UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) R) =
        Real.cosh R + Real.sinh R ∧
      supAdjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (Metric.ball (1 : UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) R) =
        Real.cosh R + Real.sinh R :=
  ⟨1, zero_lt_one,
    supAdjointNorm_closedBall_upperHalfSpace (by rw [finrank_euclideanSpace_fin]) zero_le_one,
    supAdjointNorm_sphere_upperHalfSpace (by rw [finrank_euclideanSpace_fin]) zero_le_one,
    supAdjointNorm_ball_upperHalfSpace (by rw [finrank_euclideanSpace_fin]) zero_lt_one⟩

/-- Joint intended-domain witness on `ℍ²` (`laplaceBeltramiPDE`, `u = 1`) satisfying the
hypotheses of the Lie-group Moser/Bernstein constancy theorem. -/
theorem nonvacuous_corollary1_upperHalfSpace :
    ∃ (P : ScalarPDE (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))))
      (u : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → ℝ),
      IsLeftInvariantMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) ∧
      IsLocalScalarPDE P ∧ IsLeftInvariantPDE P ∧ IsAddConstInvariantPDE P ∧
      HasComparisonPrinciple P ∧
      ContMDiff 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) 𝓘(ℝ) 1 u ∧ P.IsSolution univ u ∧
      Filter.limsup (fun R : ℝ ↦ ((supAdjointNorm 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (Metric.ball (1 : UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) R) *
          supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
            (Metric.sphere (1 : UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) R) u : ℝ) : EReal))
        atTop = 0 ∧
      ∀ x y : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)), u x = u y :=
  have _ : CompleteSpace H₂ := instCompleteSpaceUpperHalfSpace
  let ⟨hloc, _, hleft, hadd, hcomp⟩ := uhs_laplaceBeltrami_props
  have hlim := limsup_sphere_one_uhs (fun R ↦ supAdjointNorm J₂ (Metric.ball (1 : H₂) R)) 1
  ⟨laplaceBeltramiPDE J₂ H₂, fun _ ↦ 1, isLeftInvariantMetric_upperHalfSpace, hloc, hleft, hadd,
    hcomp, contMDiff_const, laplaceBeltramiPDE_isSolution_one_uhs, hlim,
    eq_const_of_limsup_supAdjointNorm_mul_supNormGrad_eq_zero isLeftInvariantMetric_upperHalfSpace
      hloc hleft hadd hcomp contMDiff_const laplaceBeltramiPDE_isSolution_one_uhs hlim⟩

/-- Joint intended-domain witness on `ℍ²` (`laplaceBeltramiPDE`, `o = 1`, `u = 1`) satisfying
the hypotheses of the hyperbolic Moser/Bernstein constancy theorem. -/
theorem nonvacuous_theorem1_part1_upperHalfSpace :
    ∃ (P : ScalarPDE (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))))
      (o : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))
      (u : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → ℝ),
      1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) ∧ IsLocalScalarPDE P ∧
      IsGeometricPDE 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) P ∧
      IsAddConstInvariantPDE P ∧ HasComparisonPrinciple P ∧
      ContMDiff 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) 𝓘(ℝ) 1 u ∧ P.IsSolution univ u ∧
      Filter.limsup (fun R : ℝ ↦ ((Real.exp R *
        supNormGrad 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
          (Metric.sphere o R) u : ℝ) : EReal)) atTop = 0 ∧
      ∀ x y : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)), u x = u y :=
  let ⟨hloc, hgeom, _, hadd, hcomp⟩ := uhs_laplaceBeltrami_props
  have hdim : 1 ≤ Module.finrank ℝ E₁ := by rw [finrank_euclideanSpace_fin]
  have hlim := limsup_sphere_one_uhs Real.exp 1
  ⟨laplaceBeltramiPDE J₂ H₂, 1, fun _ ↦ 1, hdim, hloc, hgeom, hadd, hcomp, contMDiff_const,
    laplaceBeltramiPDE_isSolution_one_uhs, hlim,
    eq_const_of_isGeometricPDE_upperHalfSpace hdim hloc hgeom hadd hcomp 1 contMDiff_const
      laplaceBeltramiPDE_isSolution_one_uhs hlim⟩

end Papers.arxiv_2108_02844

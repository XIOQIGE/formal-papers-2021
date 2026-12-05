module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics
public import Papers.arxiv_2104_14068.PhoreticBIE

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Lorentz Reciprocal Identity and Anderson's Phoretic Swimming Velocity Theorem

Formalizes the Lorentz reciprocal identity (`pointwise_lorentz_reciprocity`), uniform far-field
bounds for the translating-sphere Stokes solution (`stokesSphereVel`, `stokesSpherePress`), and
the unconditional derivation of Anderson's swimming velocity formula
(`andersonVelocity`, `anderson_swimming_velocity`) for `arXiv:2104.14068v1` Section 6.3 under
standard Lean axioms.

## Source correspondence

* `phoretic.tex:131`: Anderson's swimming velocity formula `v = -(4π)⁻¹ ∫_{S²} u_slip dσ`
  for a force-free phoretic sphere in unbounded Stokes flow.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductGeometry InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
open TauCeti.PDE
open scoped ContDiff Gradient Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma integrable_toSphere_of_continuous {F : Type*} [NormedAddCommGroup F]
    {f : S² → F} (hf : Continuous f) :
    Integrable f (volume : Measure ℝ³).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_on_sphere_param {F : Type*} [TopologicalSpace F] {r : ℝ} (hr : 0 ≤ r)
    {f : ℝ³ → F} (hf : ContinuousOn f (Metric.sphere (0 : ℝ³) r)) :
    Continuous (fun z : S² ↦ f (0 + r • (z : ℝ³))) :=
  hf.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r))
    fun z ↦ by simp [norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere z]

private lemma setIntegral_eq_zero_of_forall {s : Set ℝ³} (hs : MeasurableSet s) {f : ℝ³ → ℝ}
    (hf : ∀ x ∈ s, f x = 0) : ∫ x in s, f x = 0 := by
  rw [setIntegral_congr_fun hs hf, integral_zero]

private lemma sphereIntegral_congr_sphere {r : ℝ} (hr : 0 ≤ r) {f g : ℝ³ → ℝ}
    (hfg : ∀ x ∈ Metric.sphere (0 : ℝ³) r, f x = g x) :
    sphereIntegral 0 r f = sphereIntegral 0 r g := by
  simp only [sphereIntegral_def]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ hfg _ ?_)
  simp [norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere z]

private lemma sphereIntegral_const_mul (c r : ℝ) (f : ℝ³ → ℝ) :
    sphereIntegral 0 r (fun x ↦ c * f x) = c * sphereIntegral 0 r f := by
  simp only [sphereIntegral_def, integral_const_mul, smul_eq_mul]; ring

private lemma sphereIntegral_add_of_continuousOn {r : ℝ} (hr : 0 ≤ r) {f g : ℝ³ → ℝ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℝ³) r))
    (hg : ContinuousOn g (Metric.sphere (0 : ℝ³) r)) :
    sphereIntegral 0 r (fun x ↦ f x + g x) = sphereIntegral 0 r f + sphereIntegral 0 r g := by
  simp only [sphereIntegral_def, ← smul_add]; congr 1
  exact MeasureTheory.integral_add
    (integrable_toSphere_of_continuous (continuous_on_sphere_param hr hf))
    (integrable_toSphere_of_continuous (continuous_on_sphere_param hr hg))

/-! ### Lorentz Reciprocity and Anderson's Swimming Velocity Formula -/

section LorentzAndAnderson

private def adjointCLM : (ℝ³ →L[ℝ] ℝ³) →L[ℝ] (ℝ³ →L[ℝ] ℝ³) :=
  { toFun := fun A ↦ ContinuousLinearMap.adjoint A
    map_add' := fun _ _ ↦ map_add _ _ _
    map_smul' := fun _ _ ↦ by simp
    cont := ContinuousLinearMap.adjoint.continuous }

/-- `C^1` smoothness of `cauchyStress 1 u p` on any open set where `(u, p)` solves homogeneous
Stokes equations. -/
theorem contDiffOn_cauchyStress_op {U : Set ℝ³} (hU : IsOpen U) {u : ℝ³ → ℝ³} {p : ℝ³ → ℝ}
    (hst : IsHomogeneousStokesOn U 1 u p) : ContDiffOn ℝ 1 (cauchyStress 1 u p) U := by
  rw [isHomogeneousStokesOn_iff] at hst
  have hu := hst.contDiffOn_vel
  have hp_cd : ContDiffOn ℝ 1 p U := fun x hx ↦
    (contDiffAt_one_iff.mpr ⟨_, U, hU.mem_nhds hx,
      (InnerProductSpace.toDual ℝ ℝ³).continuous.comp_continuousOn
        (hu.continuousOn_laplacian hU), fun y hy ↦ by
      have hd := (hst.differentiableOn_press.differentiableAt (hU.mem_nhds hy)).hasFDerivAt
      have hres := hst.stokesResidual_eq hy; rw [stokesResidual_def, one_smul] at hres
      have hgp : ∇ p y = Δ u y := eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hres)
      rwa [← toDual_gradient, hgp] at hd⟩).contDiffWithinAt
  have hfd := hu.fderiv_of_isOpen hU (m := 1) (by norm_num)
  exact (((hp_cd.smul contDiffOn_const).neg).add
    (hfd.add (adjointCLM.contDiff.comp_contDiffOn hfd))).congr fun y _ ↦ by
      rw [cauchyStress_def, one_smul]; rfl

private lemma differentiableAt_cauchyStress_apply {u₁ u₂ : ℝ³ → ℝ³} {p₁ : ℝ³ → ℝ} {x : ℝ³}
    (hu₁ : ContDiffAt ℝ 2 u₁ x) (hu₂ : ContDiffAt ℝ 1 u₂ x) (hp₁ : DifferentiableAt ℝ p₁ x) :
    DifferentiableAt ℝ (fun y ↦ cauchyStress 1 u₁ p₁ y (u₂ y)) x := by
  have ha1 := (hu₁.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hb1 := hu₂.differentiableAt one_ne_zero
  exact ((hp₁.smul hb1).neg.add ((ha1.clm_apply hb1).add
    ((adjointCLM.differentiableAt.comp x ha1).clm_apply hb1))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by
      simp only [Pi.add_apply, Pi.neg_apply, Function.comp_apply]
      rw [cauchyStress_apply, one_smul]; rfl)

private lemma trace_eq_sum_inner (L : ℝ³ →ₗ[ℝ] ℝ³) :
    LinearMap.trace ℝ ℝ³ L =
      ∑ i : Fin 3, ⟪L (EuclideanSpace.basisFun (Fin 3) ℝ i),
        EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [b.coe_toBasis_repr_apply, b.repr_apply_apply, real_inner_comm]

private lemma divVec_neg {F : ℝ³ → ℝ³} {x : ℝ³} (hF : DifferentiableAt ℝ F x) :
    divVec (fun y ↦ -F y) x = -divVec F x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [divVec_eq_sum_orthonormalBasis b, divVec_eq_sum_orthonormalBasis b,
    show (fun y ↦ -F y) = -F from rfl, hF.hasFDerivAt.neg.fderiv]
  simp [inner_neg_left]

private lemma divVec_eq_pointwiseDiv (F : ℝ³ → ℝ³) (x : ℝ³) :
    divVec F x = pointwiseDiv F x := by
  rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ),
    pointwiseDiv_apply, trace_eq_sum_inner]; rfl

private lemma divVec_cauchyStress_apply {u₁ u₂ : ℝ³ → ℝ³} {p₁ : ℝ³ → ℝ} {x : ℝ³}
    (hu₁ : ContDiffAt ℝ 2 u₁ x) (hu₂ : ContDiffAt ℝ 1 u₂ x) (hp₁ : DifferentiableAt ℝ p₁ x)
    (hdiv₁ : ∀ᶠ y in 𝓝 x, pointwiseDiv u₁ y = 0) (hdiv₂ : pointwiseDiv u₂ x = 0)
    (hst₁ : stokesResidual 1 u₁ p₁ x = 0) :
    divVec (fun y ↦ cauchyStress 1 u₁ p₁ y (u₂ y)) x =
      LinearMap.trace ℝ ℝ³ (((fderiv ℝ u₁ x).comp (fderiv ℝ u₂ x) : ℝ³ →L[ℝ] ℝ³) :
        ℝ³ →ₗ[ℝ] ℝ³) +
        ∑ i : Fin 3, ⟪fderiv ℝ u₂ x (EuclideanSpace.basisFun (Fin 3) ℝ i),
          fderiv ℝ u₁ x (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hfd1_diff := (hu₁.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hu₂_diff := hu₂.differentiableAt one_ne_zero
  have hpu : DifferentiableAt ℝ (fun y ↦ -(p₁ y • u₂ y)) x := (hp₁.smul hu₂_diff).neg
  have hvisc : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u₁ y (u₂ y) +
      (fderiv ℝ u₁ y).adjoint (u₂ y)) x :=
    (hfd1_diff.clm_apply hu₂_diff).add
      ((adjointCLM.differentiableAt.comp x hfd1_diff).clm_apply hu₂_diff)
  have hadd : divVec (fun y ↦ cauchyStress 1 u₁ p₁ y (u₂ y)) x =
      divVec (fun y ↦ -(p₁ y • u₂ y)) x +
        divVec (fun y ↦ fderiv ℝ u₁ y (u₂ y) + (fderiv ℝ u₁ y).adjoint (u₂ y)) x := by
    rw [show (fun y ↦ cauchyStress 1 u₁ p₁ y (u₂ y)) = fun y ↦ -(p₁ y • u₂ y) +
        (fderiv ℝ u₁ y (u₂ y) + (fderiv ℝ u₁ y).adjoint (u₂ y)) from
      funext fun y ↦ by rw [cauchyStress_apply, one_smul], divVec_add hpu hvisc]
  have hdiv_pu : divVec (fun y ↦ -(p₁ y • u₂ y)) x = -⟪∇ p₁ x, u₂ x⟫_ℝ := by
    have hsm := divVec_smul_fun hp₁ hu₂_diff
    rw [divVec_eq_pointwiseDiv u₂ x, hdiv₂, mul_zero, add_zero] at hsm
    rw [divVec_neg (F := fun y ↦ p₁ y • u₂ y) (hp₁.smul hu₂_diff), hsm]
  have hcoord : ∀ i : Fin 3,
      ⟪fderiv ℝ (fun y ↦ fderiv ℝ u₁ y (u₂ y) + (fderiv ℝ u₁ y).adjoint (u₂ y)) x (b i), b i⟫_ℝ =
        (⟪fderiv ℝ (fderiv ℝ u₁) x (b i) (u₂ x), b i⟫_ℝ +
          ⟪fderiv ℝ u₁ x (fderiv ℝ u₂ x (b i)), b i⟫_ℝ) +
        (⟪u₂ x, fderiv ℝ (fun y ↦ fderiv ℝ u₁ y (b i)) x (b i)⟫_ℝ +
          ⟪fderiv ℝ u₂ x (b i), fderiv ℝ u₁ x (b i)⟫_ℝ) := fun i ↦ by
    have hc1 : (innerSL ℝ (b i) ∘ fun y ↦ fderiv ℝ u₁ y (u₂ y) +
        (fderiv ℝ u₁ y).adjoint (u₂ y)) =
        fun y ↦ ⟪fderiv ℝ u₁ y (u₂ y) + (fderiv ℝ u₁ y).adjoint (u₂ y), b i⟫_ℝ :=
      funext fun y ↦ by rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
    have hci : ⟪fderiv ℝ (fun y ↦ fderiv ℝ u₁ y (u₂ y) + (fderiv ℝ u₁ y).adjoint (u₂ y)) x (b i),
        b i⟫_ℝ = fderiv ℝ (fun y ↦ ⟪fderiv ℝ u₁ y (u₂ y) + (fderiv ℝ u₁ y).adjoint (u₂ y), b i⟫_ℝ)
          x (b i) := by
      rw [← hc1, ((innerSL ℝ (b i)).hasFDerivAt.comp x hvisc.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm (b i)]
    have hd0 := hfd1_diff.hasFDerivAt.clm_apply hu₂_diff.hasFDerivAt
    have hd_left : HasFDerivAt (fun y ↦ ⟪fderiv ℝ u₁ y (u₂ y), b i⟫_ℝ)
        ((innerSL ℝ (b i)).comp
          (fderiv ℝ u₁ x ∘SL fderiv ℝ u₂ x + (fderiv ℝ (fderiv ℝ u₁) x).flip (u₂ x))) x :=
      ((innerSL ℝ (b i)).hasFDerivAt.comp x hd0).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by
          dsimp only [Function.comp_apply]; rw [innerSL_apply_apply, real_inner_comm])
    have hfd_app := hfd1_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (b i) x)
    have hd_right : HasFDerivAt (fun y ↦ ⟪u₂ y, fderiv ℝ u₁ y (b i)⟫_ℝ)
        (fderiv ℝ (fun y ↦ ⟪u₂ y, fderiv ℝ u₁ y (b i)⟫_ℝ) x) x :=
      (hu₂_diff.inner ℝ hfd_app.differentiableAt).hasFDerivAt
    have hfun : (fun y ↦ ⟪fderiv ℝ u₁ y (u₂ y) + (fderiv ℝ u₁ y).adjoint (u₂ y), b i⟫_ℝ) =
        (fun y ↦ ⟪fderiv ℝ u₁ y (u₂ y), b i⟫_ℝ) + fun y ↦ ⟪u₂ y, fderiv ℝ u₁ y (b i)⟫_ℝ :=
      funext fun y ↦ by rw [Pi.add_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left]
    rw [hci, hfun, (hd_left.add hd_right).fderiv, add_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, fderiv_inner_apply (𝕜 := ℝ) hu₂_diff hfd_app.differentiableAt (b i)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      inner_add_right, real_inner_comm (b i)]
    ring
  have hsym_div : ∑ i : Fin 3, ⟪fderiv ℝ (fderiv ℝ u₁) x (b i) (u₂ x), b i⟫_ℝ = 0 := by
    have hsym_i : ∀ i : Fin 3,
        ⟪fderiv ℝ (fderiv ℝ u₁) x (b i) (u₂ x), b i⟫_ℝ =
          ⟪fderiv ℝ (fderiv ℝ u₁) x (u₂ x) (b i), b i⟫_ℝ := fun i ↦ by
      rw [(hu₁.isSymmSndFDerivAt (by simp)).eq (b i) (u₂ x)]
    simp_rw [hsym_i]
    have hsum_ev : (fun y ↦ ∑ i : Fin 3, ⟪fderiv ℝ u₁ y (b i), b i⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hdiv₁] with y hy
      rw [← divVec_eq_sum_orthonormalBasis b, divVec_eq_pointwiseDiv, hy]
    have hder : fderiv ℝ (fun y ↦ ∑ i : Fin 3, ⟪fderiv ℝ u₁ y (b i), b i⟫_ℝ) x (u₂ x) = 0 := by
      rw [hsum_ev.fderiv_eq]; simp
    have hds_i : ∀ i : Fin 3, HasFDerivAt (fun y ↦ ⟪fderiv ℝ u₁ y (b i), b i⟫_ℝ)
        ((innerSL ℝ (b i)).comp ((ContinuousLinearMap.apply ℝ ℝ³ (b i)).comp
          (fderiv ℝ (fderiv ℝ u₁) x))) x := fun i ↦
      ((innerSL ℝ (b i)).hasFDerivAt.comp x
        ((hfd1_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (b i) x)).congr_fderiv
          (by ext w; simp))).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
            dsimp only [Function.comp_apply]; rw [innerSL_apply_apply, real_inner_comm])
    have hds : HasFDerivAt (fun y ↦ ∑ i : Fin 3, ⟪fderiv ℝ u₁ y (b i), b i⟫_ℝ)
        (∑ i : Fin 3, ((innerSL ℝ (b i)).comp ((ContinuousLinearMap.apply ℝ ℝ³ (b i)).comp
          (fderiv ℝ (fderiv ℝ u₁) x)))) x :=
      (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hds_i i).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp)
    have hder_eq : fderiv ℝ (fun y ↦ ∑ i : Fin 3, ⟪fderiv ℝ u₁ y (b i), b i⟫_ℝ) x (u₂ x) =
        ∑ i : Fin 3, ⟪fderiv ℝ (fderiv ℝ u₁) x (u₂ x) (b i), b i⟫_ℝ := by
      rw [hds.fderiv, sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [real_inner_comm]
    linarith
  have hlap : ∑ i : Fin 3, ⟪u₂ x, fderiv ℝ (fun y ↦ fderiv ℝ u₁ y (b i)) x (b i)⟫_ℝ =
      ⟪u₂ x, Δ u₁ x⟫_ℝ := by
    rw [← inner_sum, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd1_diff]
  have hres : ⟪u₂ x, Δ u₁ x⟫_ℝ - ⟪∇ p₁ x, u₂ x⟫_ℝ = 0 := by
    rw [stokesResidual_def, one_smul] at hst₁
    have hpi : ⟪∇ p₁ x, u₂ x⟫_ℝ = ⟪u₂ x, ∇ p₁ x⟫_ℝ := real_inner_comm _ _
    rw [hpi, ← inner_sub_right,
      show Δ u₁ x - ∇ p₁ x = -(-Δ u₁ x + ∇ p₁ x) by abel, hst₁, neg_zero, inner_zero_right]
  rw [hadd, hdiv_pu, divVec_eq_sum_orthonormalBasis b]
  simp_rw [hcoord, Finset.sum_add_distrib, hsym_div, hlap]
  have htr_comp : ∑ i : Fin 3, ⟪fderiv ℝ u₁ x (fderiv ℝ u₂ x (b i)), b i⟫_ℝ =
      LinearMap.trace ℝ ℝ³ (((fderiv ℝ u₁ x).comp (fderiv ℝ u₂ x) : ℝ³ →L[ℝ] ℝ³) :
        ℝ³ →ₗ[ℝ] ℝ³) := by rw [trace_eq_sum_inner]; rfl
  rw [htr_comp]; linarith

/-- Pointwise Lorentz reciprocal identity (`phoretic.tex:131`). -/
theorem pointwise_lorentz_reciprocity {u₁ u₂ : ℝ³ → ℝ³} {p₁ p₂ : ℝ³ → ℝ} {x : ℝ³}
    (hu₁ : ContDiffAt ℝ 2 u₁ x) (hu₂ : ContDiffAt ℝ 2 u₂ x)
    (hp₁ : DifferentiableAt ℝ p₁ x) (hp₂ : DifferentiableAt ℝ p₂ x)
    (hdiv₁ : ∀ᶠ y in 𝓝 x, pointwiseDiv u₁ y = 0)
    (hdiv₂ : ∀ᶠ y in 𝓝 x, pointwiseDiv u₂ y = 0)
    (hst₁ : stokesResidual 1 u₁ p₁ x = 0) (hst₂ : stokesResidual 1 u₂ p₂ x = 0) :
    divVec (fun y ↦ cauchyStress 1 u₁ p₁ y (u₂ y) - cauchyStress 1 u₂ p₂ y (u₁ y)) x = 0 := by
  have hd₁ := differentiableAt_cauchyStress_apply hu₁ (hu₂.of_le (by norm_num)) hp₁
  have hd₂ := differentiableAt_cauchyStress_apply hu₂ (hu₁.of_le (by norm_num)) hp₂
  have h12 := divVec_cauchyStress_apply hu₁ (hu₂.of_le (by norm_num)) hp₁
    hdiv₁ hdiv₂.self_of_nhds hst₁
  have h21 := divVec_cauchyStress_apply hu₂ (hu₁.of_le (by norm_num)) hp₂
    hdiv₂ hdiv₁.self_of_nhds hst₂
  have hsub := divVec_add (hd₁.sub hd₂) hd₂
  have heq : (fun y ↦ ((fun y ↦ cauchyStress 1 u₁ p₁ y (u₂ y)) -
      fun y ↦ cauchyStress 1 u₂ p₂ y (u₁ y)) y + cauchyStress 1 u₂ p₂ y (u₁ y)) =
      fun y ↦ cauchyStress 1 u₁ p₁ y (u₂ y) :=
    funext fun y ↦ sub_add_cancel _ _
  rw [heq] at hsub
  have hsub' : divVec (fun y ↦ cauchyStress 1 u₁ p₁ y (u₂ y) - cauchyStress 1 u₂ p₂ y (u₁ y)) x +
      divVec (fun y ↦ cauchyStress 1 u₂ p₂ y (u₁ y)) x =
      divVec (fun y ↦ cauchyStress 1 u₁ p₁ y (u₂ y)) x := hsub.symm
  have htr : LinearMap.trace ℝ ℝ³ (((fderiv ℝ u₁ x).comp (fderiv ℝ u₂ x) : ℝ³ →L[ℝ] ℝ³) :
        ℝ³ →ₗ[ℝ] ℝ³) =
      LinearMap.trace ℝ ℝ³ (((fderiv ℝ u₂ x).comp (fderiv ℝ u₁ x) : ℝ³ →L[ℝ] ℝ³) :
        ℝ³ →ₗ[ℝ] ℝ³) :=
    LinearMap.trace_mul_comm (R := ℝ) (M := ℝ³)
      (fderiv ℝ u₁ x : ℝ³ →ₗ[ℝ] ℝ³) (fderiv ℝ u₂ x : ℝ³ →ₗ[ℝ] ℝ³)
  have hin : ∑ i : Fin 3, ⟪fderiv ℝ u₂ x (EuclideanSpace.basisFun (Fin 3) ℝ i),
        fderiv ℝ u₁ x (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫_ℝ =
      ∑ i : Fin 3, ⟪fderiv ℝ u₁ x (EuclideanSpace.basisFun (Fin 3) ℝ i),
        fderiv ℝ u₂ x (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
  linarith [hsub', h12, h21, htr, hin]

/-- Divergence-free property of `y ↦ cauchyStress 1 u₁ p₁ y U` for any constant direction `U`. -/
theorem divVec_cauchyStress_const_eq_zero {u₁ : ℝ³ → ℝ³} {p₁ : ℝ³ → ℝ} (U : ℝ³) {x : ℝ³}
    (hu₁ : ContDiffAt ℝ 2 u₁ x) (hp₁ : DifferentiableAt ℝ p₁ x)
    (hdiv₁ : ∀ᶠ y in 𝓝 x, pointwiseDiv u₁ y = 0) (hst₁ : stokesResidual 1 u₁ p₁ x = 0) :
    divVec (fun y ↦ cauchyStress 1 u₁ p₁ y U) x = 0 := by
  have h := divVec_cauchyStress_apply hu₁ contDiffAt_const hp₁ hdiv₁ (pointwiseDiv_const U x) hst₁
  have h0 : fderiv ℝ (fun _ : ℝ³ ↦ U) x = 0 := by simp
  rw [h0] at h
  simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.toLinearMap_zero, map_zero,
    zero_apply, inner_zero_left, Finset.sum_const_zero, add_zero] at h
  exact h

/-- Surface integral of a continuous linear map over a centered sphere vanishes. -/
lemma sphereIntegral_linear_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (R : ℝ) (L : ℝ³ →L[ℝ] F) :
    sphereIntegral (0 : ℝ³) R (fun x ↦ L x) = 0 := by
  rw [sphereIntegral_def]
  have h0 : ∫ z : S², (z : ℝ³) ∂(volume : Measure ℝ³).toSphere = 0 := by
    have hc : ∀ i : Fin 3,
        (∫ z : S², (z : ℝ³) ∂(volume : Measure ℝ³).toSphere) i = (0 : ℝ³) i := fun i ↦ by
      have hi : (∫ z : S², (z : ℝ³) ∂(volume : Measure ℝ³).toSphere) i =
          ∫ z : S², ((z : ℝ³) i) ∂(volume : Measure ℝ³).toSphere :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
          (integrable_toSphere_of_continuous continuous_subtype_val)).symm
      have hint_i : Integrable (fun z : S² ↦ (z : ℝ³) i) (volume : Measure ℝ³).toSphere :=
        integrable_toSphere_of_continuous
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val)
      rw [hi, SphericalHarmonic.integral_unitSphere3D_real hint_i, PiLp.zero_apply]
      fin_cases i
      · simp [Fin.isValue, SphericalHarmonic.coe_colatSpherePoint]
      · simp [Fin.isValue, SphericalHarmonic.coe_colatSpherePoint]
      · have h2 : ∀ θ φ : ℝ,
            (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) ⟨2, by decide⟩ = Real.cos θ :=
          fun θ φ ↦ by
            change (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) 2 = Real.cos θ
            rw [SphericalHarmonic.coe_colatSpherePoint, SphericalHarmonic.polarPoint3D_two,
              one_mul]
        simp_rw [h2, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        rw [show (fun θ ↦ 2 * π * Real.cos θ * Real.sin θ) =
            fun θ ↦ (2 * π) * (Real.sin θ * Real.cos θ) from funext fun θ ↦ by ring,
          intervalIntegral.integral_const_mul, integral_sin_mul_cos₂, Real.cos_zero, Real.cos_pi]
        norm_num
    exact PiLp.ext hc
  have hRs : Integrable (fun z : S² ↦ R • (z : ℝ³)) (volume : Measure ℝ³).toSphere :=
    integrable_toSphere_of_continuous (continuous_subtype_val.const_smul R)
  have h1 : ∫ z : S², L (0 + R • (z : ℝ³)) ∂(volume : Measure ℝ³).toSphere =
      L (R • ∫ z : S², (z : ℝ³) ∂(volume : Measure ℝ³).toSphere) := by
    simp_rw [zero_add]; rw [L.integral_comp_comm hRs, integral_smul]
  rw [h1, h0, smul_zero, map_zero, smul_zero]

private lemma norm_stokesSphereVel_sub_le {R : ℝ} (hR : 0 < R) (U : ℝ³) {x : ℝ³} (hx : R ≤ ‖x‖) :
    ‖stokesSphereVel R U x - U‖ ≤ 2 * R * ‖U‖ * ‖x‖⁻¹ := by
  have hx_pos : 0 < ‖x‖ := hR.trans_le hx
  rw [stokesSphereVel_of_ne_zero R U (norm_pos_iff.mp hx_pos),
    show (1 - 3 * R / (4 * ‖x‖) - R ^ 3 / (4 * ‖x‖ ^ 3)) • U -
        ((3 * R / (4 * ‖x‖ ^ 3)) * (1 - R ^ 2 / ‖x‖ ^ 2) * ⟪x, U⟫_ℝ) • x - U =
      (-(3 * R / (4 * ‖x‖) + R ^ 3 / (4 * ‖x‖ ^ 3))) • U -
        ((3 * R / (4 * ‖x‖ ^ 3)) * (1 - R ^ 2 / ‖x‖ ^ 2) * ⟪x, U⟫_ℝ) • x by
      ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
  have hR2 : R ^ 2 / ‖x‖ ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have h1 : ‖(-(3 * R / (4 * ‖x‖) + R ^ 3 / (4 * ‖x‖ ^ 3))) • U‖ ≤ R * ‖U‖ * ‖x‖⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have hR3 : R ^ 3 / (4 * ‖x‖ ^ 3) ≤ R / (4 * ‖x‖) := by
      have : R ^ 3 / (4 * ‖x‖ ^ 3) = (R ^ 2 / ‖x‖ ^ 2) * (R / (4 * ‖x‖)) := by
        field_simp [hx_pos.ne']
      nlinarith [show 0 ≤ R / (4 * ‖x‖) by positivity]
    nlinarith [norm_nonneg U, show 3 * R / (4 * ‖x‖) + R / (4 * ‖x‖) = R * ‖x‖⁻¹ by ring]
  have h2 : ‖((3 * R / (4 * ‖x‖ ^ 3)) * (1 - R ^ 2 / ‖x‖ ^ 2) * ⟪x, U⟫_ℝ) • x‖ ≤
      (3 * R / 4) * ‖U‖ * ‖x‖⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (sub_nonneg.mpr hR2)]
    have hbd : (1 - R ^ 2 / ‖x‖ ^ 2) * |⟪x, U⟫_ℝ| ≤ 1 * (‖x‖ * ‖U‖) :=
      mul_le_mul (by linarith [show 0 ≤ R ^ 2 / ‖x‖ ^ 2 by positivity])
        (abs_real_inner_le_norm x U) (abs_nonneg _) zero_le_one
    calc 3 * R / (4 * ‖x‖ ^ 3) * (1 - R ^ 2 / ‖x‖ ^ 2) * |⟪x, U⟫_ℝ| * ‖x‖
        = 3 * R / (4 * ‖x‖ ^ 3) * ((1 - R ^ 2 / ‖x‖ ^ 2) * |⟪x, U⟫_ℝ| * ‖x‖) := by ring
      _ ≤ 3 * R / (4 * ‖x‖ ^ 3) * (1 * (‖x‖ * ‖U‖) * ‖x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbd (norm_nonneg x))
            (by positivity)
      _ = (3 * R / 4) * ‖U‖ * ‖x‖⁻¹ := by have hxn : ‖x‖ ≠ 0 := hx_pos.ne'; field_simp
  have htri := (norm_sub_le _ _).trans (add_le_add h1 h2)
  linarith [show 0 ≤ R * ‖U‖ * ‖x‖⁻¹ by positivity]

private lemma norm_cauchyStress_stokesSphere_le {R : ℝ} (hR : 0 < R) (U : ℝ³) {x : ℝ³}
    (hx : R ≤ ‖x‖) :
    ‖cauchyStress 1 (stokesSphereVel R U) (stokesSpherePress R 1 U) x‖ ≤
      (23 * R * ‖U‖) * (‖x‖ ^ 2)⁻¹ := by
  have hx_pos : 0 < ‖x‖ := hR.trans_le hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hrp : ∀ k : ℕ, ‖x‖ ^ (-(k : ℝ)) = (‖x‖ ^ k)⁻¹ := fun k ↦ by
    rw [Real.rpow_neg hx_pos.le, Real.rpow_natCast]
  have hpow : ∀ k : ℕ, R ^ 3 * (‖x‖ ^ (k + 2))⁻¹ ≤ R * (‖x‖ ^ k)⁻¹ := fun k ↦ by
    rw [show R ^ 3 * (‖x‖ ^ (k + 2))⁻¹ = (R ^ 2 / ‖x‖ ^ 2) * (R * (‖x‖ ^ k)⁻¹) by
      field_simp [hx_pos.ne']; ring]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by nlinarith))
  let f : ℝ³ → ℝ := fun y ↦ 1 - (3 * R / 4) * ‖y‖ ^ (-1 : ℝ) - (R ^ 3 / 4) * ‖y‖ ^ (-3 : ℝ)
  let h : ℝ³ → ℝ := fun y ↦ (3 * R / 4) * ‖y‖ ^ (-3 : ℝ) - (3 * R ^ 3 / 4) * ‖y‖ ^ (-5 : ℝ)
  let c₁ : ℝ := (3 * R / 4) * ‖x‖ ^ (-3 : ℝ) + (3 * R ^ 3 / 4) * ‖x‖ ^ (-5 : ℝ)
  let c₂ : ℝ := -(9 * R / 4) * ‖x‖ ^ (-5 : ℝ) + (15 * R ^ 3 / 4) * ‖x‖ ^ (-7 : ℝ)
  have hev : stokesSphereVel R U =ᶠ[𝓝 x] fun y ↦ f y • U - (h y * ⟪y, U⟫_ℝ) • y := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
    have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    rw [stokesSphereVel_of_ne_zero R U hy]; dsimp only [f, h]
    rw [Real.rpow_neg_one, Real.rpow_neg (norm_nonneg y), Real.rpow_ofNat,
      Real.rpow_neg (norm_nonneg y), Real.rpow_ofNat]
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp
  have hdf : HasFDerivAt f (c₁ • innerSL ℝ x) x := by
    refine (((hasFDerivAt_const (1 : ℝ) x).sub
      ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hx0).const_mul (3 * R / 4))).sub
      ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hx0).const_mul (R ^ 3 / 4))).congr_fderiv ?_
    ext w; simp only [sub_apply, zero_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, c₁,
      show (-1 : ℝ) - 2 = -3 by norm_num, show (-3 : ℝ) - 2 = -5 by norm_num]; ring
  have hdh : HasFDerivAt h (c₂ • innerSL ℝ x) x := by
    refine (((TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hx0).const_mul (3 * R / 4)).sub
      ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-5 : ℝ) hx0).const_mul
        (3 * R ^ 3 / 4))).congr_fderiv ?_
    ext w; simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, c₂,
      show (-3 : ℝ) - 2 = -5 by norm_num, show (-5 : ℝ) - 2 = -7 by norm_num]; ring
  have hd_in : HasFDerivAt (fun y : ℝ³ ↦ ⟪y, U⟫_ℝ) (innerSL ℝ U) x :=
    ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_const U x)).congr_fderiv
      (by ext w; simp [real_inner_comm])
  have hfd_eq : fderiv ℝ (stokesSphereVel R U) x =
      (c₁ • innerSL ℝ x).smulRight U -
        ((h x * ⟪x, U⟫_ℝ) • ContinuousLinearMap.id ℝ ℝ³ +
          (h x • innerSL ℝ U + ⟪x, U⟫_ℝ • (c₂ • innerSL ℝ x)).smulRight x) := by
    simpa [Pi.mul_apply, id_eq] using
      (((hdf.smul_const U).sub ((hdh.mul hd_in).smul (hasFDerivAt_id x))).congr_of_eventuallyEq
        hev).fderiv
  have hc₁ : |c₁| ≤ 3 * R / 2 * (‖x‖ ^ 3)⁻¹ := by
    dsimp only [c₁]; rw [abs_of_nonneg (by positivity), show (-3 : ℝ) = -(3 : ℕ) by norm_num,
      show (-5 : ℝ) = -(5 : ℕ) by norm_num, hrp 3, hrp 5]; linarith [hpow 3]
  have hc₂ : |c₂| ≤ 6 * R * (‖x‖ ^ 5)⁻¹ := by
    dsimp only [c₂]; rw [show (-5 : ℝ) = -(5 : ℕ) by norm_num,
      show (-7 : ℝ) = -(7 : ℕ) by norm_num, hrp 5, hrp 7]
    have htr : |-(9 * R / 4) * (‖x‖ ^ 5)⁻¹ + 15 * R ^ 3 / 4 * (‖x‖ ^ 7)⁻¹| ≤
        9 * R / 4 * (‖x‖ ^ 5)⁻¹ + 15 * R ^ 3 / 4 * (‖x‖ ^ 7)⁻¹ := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
    linarith [htr, hpow 5]
  have hhx : |h x| ≤ 3 * R / 2 * (‖x‖ ^ 3)⁻¹ := by
    dsimp only [h]; rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num,
      show (-5 : ℝ) = -(5 : ℕ) by norm_num, hrp 3, hrp 5]
    have htr : |3 * R / 4 * (‖x‖ ^ 3)⁻¹ - 3 * R ^ 3 / 4 * (‖x‖ ^ 5)⁻¹| ≤
        3 * R / 4 * (‖x‖ ^ 3)⁻¹ + 3 * R ^ 3 / 4 * (‖x‖ ^ 5)⁻¹ := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    linarith [htr, hpow 3]
  have hn₁ : ‖(c₁ • innerSL ℝ x).smulRight U‖ ≤ (3 * R / 2 * ‖U‖) * (‖x‖ ^ 2)⁻¹ := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₁ (norm_nonneg x))
      (norm_nonneg U)).trans_eq (by field_simp [hx_pos.ne'])
  have hn₂ : ‖(h x * ⟪x, U⟫_ℝ) • ContinuousLinearMap.id ℝ ℝ³‖ ≤
      (3 * R / 2 * ‖U‖) * (‖x‖ ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hmul : |h x| * |⟪x, U⟫_ℝ| * ‖ContinuousLinearMap.id ℝ ℝ³‖ ≤
        (3 * R / 2 * (‖x‖ ^ 3)⁻¹) * (‖x‖ * ‖U‖) * 1 :=
      mul_le_mul (mul_le_mul hhx (abs_real_inner_le_norm x U) (abs_nonneg _) (by positivity))
        (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ³)) (norm_nonneg _) (by positivity)
    exact hmul.trans_eq (by field_simp [hx_pos.ne'])
  have hn₃ : ‖(h x • innerSL ℝ U + ⟪x, U⟫_ℝ • (c₂ • innerSL ℝ x)).smulRight x‖ ≤
      (15 / 2 * R * ‖U‖) * (‖x‖ ^ 2)⁻¹ := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have hsum : ‖h x • innerSL ℝ U + ⟪x, U⟫_ℝ • (c₂ • innerSL ℝ x)‖ ≤
        (15 / 2 * R * ‖U‖) * (‖x‖ ^ 3)⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_right hhx (norm_nonneg U)
      have h2 := mul_le_mul (abs_real_inner_le_norm x U)
        (mul_le_mul_of_nonneg_right hc₂ (norm_nonneg x)) (by positivity) (by positivity)
      have h3 : (3 * R / 2 * (‖x‖ ^ 3)⁻¹) * ‖U‖ +
          (‖x‖ * ‖U‖) * ((6 * R * (‖x‖ ^ 5)⁻¹) * ‖x‖) = (15 / 2 * R * ‖U‖) * (‖x‖ ^ 3)⁻¹ := by
        field_simp [hx_pos.ne']; ring
      have hadd : ‖h x • innerSL ℝ U + ⟪x, U⟫_ℝ • (c₂ • innerSL ℝ x)‖ ≤
          |h x| * ‖U‖ + |⟪x, U⟫_ℝ| * (|c₂| * ‖x‖) := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          innerSL_apply_norm, innerSL_apply_norm]
      linarith [hadd, h1, h2, h3]
    exact (mul_le_mul_of_nonneg_right hsum (norm_nonneg x)).trans_eq (by field_simp [hx_pos.ne'])
  have hfd_bd : ‖fderiv ℝ (stokesSphereVel R U) x‖ ≤ (21 / 2 * R * ‖U‖) * (‖x‖ ^ 2)⁻¹ := by
    rw [hfd_eq]
    have hn23 : ‖(h x * ⟪x, U⟫_ℝ) • ContinuousLinearMap.id ℝ ℝ³ +
        (h x • innerSL ℝ U + ⟪x, U⟫_ℝ • (c₂ • innerSL ℝ x)).smulRight x‖ ≤
        (9 * R * ‖U‖) * (‖x‖ ^ 2)⁻¹ :=
      (norm_add_le _ _).trans ((add_le_add hn₂ hn₃).trans_eq (by ring))
    exact (norm_sub_le _ _).trans ((add_le_add hn₁ hn23).trans_eq (by ring))
  have hp_bd : |stokesSpherePress R 1 U x| ≤ (3 * R / 2 * ‖U‖) * (‖x‖ ^ 2)⁻¹ := by
    rw [stokesSpherePress_def, mul_one, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x U) (by positivity)).trans_eq
      (by field_simp [hx_pos.ne'])
  rw [cauchyStress_def, one_smul]
  have hp_op : ‖-(stokesSpherePress R 1 U x • ContinuousLinearMap.id ℝ ℝ³)‖ ≤
      |stokesSpherePress R 1 U x| := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ³))
      (abs_nonneg _)).trans_eq (mul_one _)
  have hadj : ‖(fderiv ℝ (stokesSphereVel R U) x).adjoint‖ =
      ‖fderiv ℝ (stokesSphereVel R U) x‖ :=
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint _
  have hv2 : ‖fderiv ℝ (stokesSphereVel R U) x + (fderiv ℝ (stokesSphereVel R U) x).adjoint‖ ≤
      (21 * R * ‖U‖) * (‖x‖ ^ 2)⁻¹ :=
    calc _ ≤ ‖fderiv ℝ (stokesSphereVel R U) x‖ +
          ‖(fderiv ℝ (stokesSphereVel R U) x).adjoint‖ := norm_add_le _ _
      _ = 2 * ‖fderiv ℝ (stokesSphereVel R U) x‖ := by rw [hadj, two_mul]
      _ ≤ 2 * ((21 / 2 * R * ‖U‖) * (‖x‖ ^ 2)⁻¹) := by gcongr
      _ = (21 * R * ‖U‖) * (‖x‖ ^ 2)⁻¹ := by ring
  refine (norm_add_le _ _).trans ((add_le_add (hp_op.trans hp_bd) hv2).trans ?_)
  linarith [show 0 ≤ R * ‖U‖ * (‖x‖ ^ 2)⁻¹ by positivity]

/-- Anderson's swimming velocity formula `-(4π)⁻¹ ∫_{z ∈ S²} u_slip(R z) dσ(z)`
(`phoretic.tex:131`). -/
def andersonVelocity (R : ℝ) (u_slip : ℝ³ → ℝ³) : ℝ³ :=
  -(4 * Real.pi)⁻¹ • ∫ z : S², u_slip (R • (z : ℝ³)) ∂(volume : Measure ℝ³).toSphere

theorem andersonVelocity_def (R : ℝ) (u_slip : ℝ³ → ℝ³) : andersonVelocity R u_slip =
    -(4 * Real.pi)⁻¹ • ∫ z : S², u_slip (R • (z : ℝ³)) ∂(volume : Measure ℝ³).toSphere := by
  rw [andersonVelocity]

private def cross3CLM (angVel : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := cross3 angVel
      map_add' := fun a b ↦ InnerProductGeometry.cross3_add_right angVel a b
      map_smul' := fun c a ↦ InnerProductGeometry.cross3_smul_right c angVel a }

private lemma eventually_abs_lt_of_tendsto_cocompact {f : ℝ³ → ℝ}
    (hf : Tendsto f (Filter.cocompact ℝ³) (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ x : ℝ³, R₁ < ‖x‖ → |f x| < δ := by
  have hmem : {x : ℝ³ | |f x| < δ} ∈ Filter.cocompact ℝ³ := by
    simpa [Set.preimage, Metric.mem_ball, Real.dist_eq] using hf (Metric.ball_mem_nhds 0 hδ)
  rw [Filter.mem_cocompact] at hmem; rcases hmem with ⟨K, hKc, hKsub⟩
  obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_closedBall (0 : ℝ³)
  refine ⟨max R₀ 1, by positivity, fun x hx ↦ hKsub fun hxK ↦ ?_⟩
  have hle : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hxK
  linarith [le_max_left R₀ 1]

/-- **Anderson's swimming velocity theorem** (`phoretic.tex:131`). -/
theorem anderson_swimming_velocity {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R)
    {u_slip : ℝ³ → ℝ³} {v angVel : ℝ³} {u : ℝ³ → ℝ³} {p : ℝ³ → ℝ}
    (hst : IsHomogeneousStokesOn {x : ℝ³ | r₀ < ‖x‖} 1 u p)
    (hdec_u : Tendsto u (Filter.cocompact ℝ³) (𝓝 0))
    (hdec_s : Tendsto (fun x ↦ ‖x‖ * ‖cauchyStress 1 u p x‖) (Filter.cocompact ℝ³) (𝓝 0))
    (hbc : ∀ x, ‖x‖ = R → u x = u_slip x + v + cross3 angVel x)
    (hf : netForce (cauchyStress 1 u p) 0 R = 0) :
    v = andersonVelocity R u_slip := by
  have hR : 0 < R := hr₀.trans hr
  have hΩ_open : IsOpen {x : ℝ³ | r₀ < ‖x‖} := isOpen_lt continuous_const continuous_norm
  refine ext_inner_right ℝ fun U ↦ ?_
  let u₂ := stokesSphereVel R U; let p₂ := stokesSpherePress R 1 U
  let σ₁ := cauchyStress 1 u p; let σ₂ := cauchyStress 1 u₂ p₂
  have hst' := isHomogeneousStokesOn_iff.mp hst
  have hst₂ := isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_stokesSphere R zero_lt_one U)
  have hσ₁_cd := contDiffOn_cauchyStress_op hΩ_open hst
  have hσ₂_cd := contDiffOn_cauchyStress_op isOpen_ne
    (isHomogeneousStokesOn_stokesSphere R zero_lt_one U)
  have hus_cont : ContinuousOn u_slip (Metric.sphere (0 : ℝ³) R) :=
    (((hst'.contDiffOn_vel.continuousOn.mono fun x hx ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hx; simpa [hx] using hr).sub
      continuousOn_const).sub (cross3CLM angVel).continuous.continuousOn).congr fun x hx ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hx
      change u_slip x = u x - v - cross3CLM angVel x
      rw [hbc x hx]; change u_slip x = _ - cross3 angVel x; abel
  have hus_int := integrable_toSphere_of_continuous (continuous_on_sphere_param hR.le hus_cont)
  let innerVal : ℝ := (3 / (2 * R)) *
    (R ^ 2 * ⟪∫ z : S², u_slip (R • (z : ℝ³)) ∂(volume : Measure ℝ³).toSphere, U⟫_ℝ +
      (4 * Real.pi * R ^ 2) * ⟪v, U⟫_ℝ)
  have hinnerVal_zero : innerVal = 0 := by
    by_contra hne
    have hε : 0 < |innerVal| := abs_pos.mpr hne
    let δ : ℝ := (|innerVal| / 2) / (4 * Real.pi * (2 * R * ‖U‖ + 23 * R * ‖U‖ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨R₁, _, hR₁⟩ :=
      eventually_abs_lt_of_tendsto_cocompact (by simpa only [norm_zero] using hdec_u.norm) hδ
    obtain ⟨R₂, _, hR₂⟩ := eventually_abs_lt_of_tendsto_cocompact hdec_s hδ
    let R_big : ℝ := max (R + 1) (max R₁ R₂) + 1
    have hRb : R < R_big := by dsimp [R_big]; linarith [le_max_left (R + 1) (max R₁ R₂)]
    have hRb_pos : 0 < R_big := hR.trans hRb
    have hRb₁ : R₁ < R_big := by
      dsimp [R_big]; linarith [le_trans (le_max_left R₁ R₂) (le_max_right (R + 1) (max R₁ R₂))]
    have hRb₂ : R₂ < R_big := by
      dsimp [R_big]; linarith [le_trans (le_max_right R₁ R₂) (le_max_right (R + 1) (max R₁ R₂))]
    have hsub₁ : closure (annulusDomain R R_big) ⊆ {x : ℝ³ | r₀ < ‖x‖} := fun x hx ↦ by
      rw [closure_annulusDomain hR hRb, mem_ofPred_eq] at hx; exact hr.trans_le hx.1
    have hsub₂ : closure (annulusDomain R R_big) ⊆ ({0}ᶜ : Set ℝ³) := fun x hx ↦ by
      rw [closure_annulusDomain hR hRb, mem_ofPred_eq] at hx
      exact norm_pos_iff.mp (hR.trans_le hx.1)
    have hF₁_cd : ContDiffOn ℝ 1 (fun y ↦ σ₁ y (u₂ y) - σ₂ y (u y)) {x : ℝ³ | r₀ < ‖x‖} :=
      (hσ₁_cd.clm_apply ((hst₂.contDiffOn_vel.mono fun x hx ↦
        norm_pos_iff.mp (hr₀.trans hx)).of_le (by norm_num))).sub
        ((hσ₂_cd.mono fun x hx ↦ mem_compl_singleton_iff.mpr
          (norm_pos_iff.mp (hr₀.trans hx))).clm_apply (hst'.contDiffOn_vel.of_le (by norm_num)))
    have hdiv₁ :
        ∫ x in annulusDomain R R_big, divVec (fun y ↦ σ₁ y (u₂ y) - σ₂ y (u y)) x = 0 :=
      setIntegral_eq_zero_of_forall (isOpen_annulusDomain R R_big).measurableSet fun x hx ↦ by
        have hx₁ := hsub₁ (subset_closure hx); have hx₂ := hsub₂ (subset_closure hx)
        exact pointwise_lorentz_reciprocity
          ((hst'.contDiffOn_vel x hx₁).contDiffAt (hΩ_open.mem_nhds hx₁))
          ((hst₂.contDiffOn_vel x hx₂).contDiffAt (isOpen_ne.mem_nhds hx₂))
          (hst'.differentiableOn_press.differentiableAt (hΩ_open.mem_nhds hx₁))
          (hst₂.differentiableOn_press.differentiableAt (isOpen_ne.mem_nhds hx₂))
          (Filter.eventually_of_mem (hΩ_open.mem_nhds hx₁) fun y hy ↦
            hst'.pointwiseDiv_eq_zero hy)
          (Filter.eventually_of_mem (isOpen_ne.mem_nhds hx₂) fun y hy ↦
            hst₂.pointwiseDiv_eq_zero hy)
          (hst'.stokesResidual_eq hx₁) (hst₂.stokesResidual_eq hx₂)
    have hgg₁ := (annulus_divVec_eq_sphereIntegrals hR hRb hΩ_open hsub₁ hF₁_cd).symm.trans hdiv₁
    have hF₂_cd : ContDiffOn ℝ 1 (fun y ↦ σ₁ y U) {x : ℝ³ | r₀ < ‖x‖} :=
      hσ₁_cd.clm_apply contDiffOn_const
    have hdiv₂ : ∫ x in annulusDomain R R_big, divVec (fun y ↦ σ₁ y U) x = 0 :=
      setIntegral_eq_zero_of_forall (isOpen_annulusDomain R R_big).measurableSet fun x hx ↦ by
        have hx₁ := hsub₁ (subset_closure hx)
        exact divVec_cauchyStress_const_eq_zero U
          ((hst'.contDiffOn_vel x hx₁).contDiffAt (hΩ_open.mem_nhds hx₁))
          (hst'.differentiableOn_press.differentiableAt (hΩ_open.mem_nhds hx₁))
          (Filter.eventually_of_mem (hΩ_open.mem_nhds hx₁) fun y hy ↦
            hst'.pointwiseDiv_eq_zero hy)
          (hst'.stokesResidual_eq hx₁)
    have hgg₂ := (annulus_divVec_eq_sphereIntegrals hR hRb hΩ_open hsub₁ hF₂_cd).symm.trans hdiv₂
    have hF₂_inner : sphereIntegral 0 R (fun x ↦ -⟪σ₁ x U, R⁻¹ • x⟫_ℝ) = 0 := by
      have hpt : ∀ z : S², -⟪σ₁ (0 + R • (z : ℝ³)) U, R⁻¹ • (0 + R • (z : ℝ³))⟫_ℝ =
          -((innerSL ℝ U) (σ₁ (0 + R • (z : ℝ³)) (particleNormal 0 R (0 + R • (z : ℝ³))))) :=
        fun z ↦ by rw [inner_cauchyStress_eq, particleNormal_def, sub_zero, innerSL_apply_apply]
      have hσ_int : Integrable (fun z : S² ↦
          σ₁ (0 + R • (z : ℝ³)) (particleNormal 0 R (0 + R • (z : ℝ³))))
          (volume : Measure ℝ³).toSphere :=
        integrable_toSphere_of_continuous ((continuous_on_sphere_param hR.le
          (hσ₁_cd.continuousOn.mono fun x hx ↦ by
            rw [Metric.mem_sphere, dist_zero_right] at hx; simpa [hx] using hr)).clm_apply
          (by simp_rw [particleNormal_def, add_sub_cancel_left]
              exact (continuous_subtype_val.const_smul R).const_smul R⁻¹))
      rw [sphereIntegral_def]; simp_rw [hpt, integral_neg, smul_neg]
      rw [(innerSL ℝ U).integral_comp_comm hσ_int, innerSL_apply_apply, smul_eq_mul,
        ← real_inner_smul_right,
        ← sphereIntegral_def (0 : ℝ³) R (fun y ↦ σ₁ y (particleNormal 0 R y)),
        ← netForce_def σ₁ 0 R, hf, inner_zero_right, neg_zero]
    have hF₂_outer : sphereIntegral 0 R_big (fun x ↦ ⟪σ₁ x U, R_big⁻¹ • x⟫_ℝ) = 0 := by
      linarith [hgg₂, hF₂_inner]
    have hinner_eq : sphereIntegral 0 R (fun x ↦ -⟪σ₁ x (u₂ x) - σ₂ x (u x), R⁻¹ • x⟫_ℝ) =
        innerVal := by
      let L : ℝ³ →L[ℝ] ℝ := (innerSL ℝ U).comp (cross3CLM angVel)
      have hpt : ∀ x ∈ Metric.sphere (0 : ℝ³) R,
          -⟪σ₁ x (u₂ x) - σ₂ x (u x), R⁻¹ • x⟫_ℝ =
            (3 / (2 * R)) * ((⟪u_slip x, U⟫_ℝ + ⟪v, U⟫_ℝ) + L x) := fun x hx ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hx
        have hσ₂_n : σ₂ x (R⁻¹ • x) = (3 / (2 * R)) • U := by
          dsimp only [σ₂, u₂, p₂]
          simpa only [mul_one] using cauchyStress_stokesSphere_normal hR 1 U hx
        dsimp only [u₂]
        rw [stokesSphereVel_eq_zero_of_norm_eq hR U hx, map_zero, zero_sub, inner_neg_left,
          neg_neg, inner_cauchyStress_eq, hσ₂_n, real_inner_smul_right, hbc x hx, inner_add_left,
          inner_add_left]
        have hLx : ⟪cross3 angVel x, U⟫_ℝ = L x := by
          change ⟪cross3 angVel x, U⟫_ℝ = ⟪U, cross3 angVel x⟫_ℝ
          exact real_inner_comm _ _
        rw [hLx]
      have hc1 : ContinuousOn (fun x ↦ ⟪u_slip x, U⟫_ℝ) (Metric.sphere (0 : ℝ³) R) :=
        hus_cont.inner (𝕜 := ℝ) continuousOn_const
      have hc2 : ContinuousOn (fun _ : ℝ³ ↦ ⟪v, U⟫_ℝ) (Metric.sphere (0 : ℝ³) R) :=
        continuousOn_const
      rw [sphereIntegral_congr_sphere hR.le hpt, sphereIntegral_const_mul,
        sphereIntegral_add_of_continuousOn hR.le (f := fun x ↦ ⟪u_slip x, U⟫_ℝ + ⟪v, U⟫_ℝ)
          (g := fun x ↦ L x) (hc1.add hc2) L.continuous.continuousOn,
        sphereIntegral_linear_eq_zero R L, add_zero,
        sphereIntegral_add_of_continuousOn hR.le hc1 hc2, sphereIntegral_const, smul_eq_mul]
      have hus_int0 : Integrable (fun z : S² ↦ u_slip (0 + R • (z : ℝ³)))
          (volume : Measure ℝ³).toSphere := by simpa [zero_add] using hus_int
      have hcomm := ((innerSL ℝ U).integral_comp_comm hus_int0).symm
      simp only [zero_add, innerSL_apply_apply] at hcomm
      rw [sphereIntegral_def]
      simp only [zero_add, smul_eq_mul]
      rw [show (fun z : S² ↦ ⟪u_slip (R • (z : ℝ³)), U⟫_ℝ) =
          fun z : S² ↦ ⟪U, u_slip (R • (z : ℝ³))⟫_ℝ from
        funext fun z ↦ real_inner_comm _ _]
      rw [← hcomm, real_inner_comm]
    have houter_bd :
        |sphereIntegral 0 R_big (fun x ↦ ⟪σ₁ x (u₂ x) - σ₂ x (u x), R_big⁻¹ • x⟫_ℝ)| ≤
          |innerVal| / 2 := by
      have hsplit : sphereIntegral 0 R_big (fun x ↦ ⟪σ₁ x (u₂ x) - σ₂ x (u x), R_big⁻¹ • x⟫_ℝ) =
          sphereIntegral 0 R_big (fun x ↦ ⟪σ₁ x (u₂ x - U) - σ₂ x (u x), R_big⁻¹ • x⟫_ℝ) := by
        have hsR : Metric.sphere (0 : ℝ³) R_big ⊆ {x : ℝ³ | r₀ < ‖x‖} := fun x hx ↦
          hsub₁ (frontier_subset_closure (by rw [frontier_annulusDomain hR hRb]; exact Or.inr hx))
        have hdiff_cd :
            ContDiffOn ℝ 1 (fun y ↦ σ₁ y (u₂ y - U) - σ₂ y (u y)) {x : ℝ³ | r₀ < ‖x‖} :=
          (hF₁_cd.sub hF₂_cd).congr fun y _ ↦ by rw [map_sub]; abel
        rw [show (fun x : ℝ³ ↦ ⟪σ₁ x (u₂ x) - σ₂ x (u x), R_big⁻¹ • x⟫_ℝ) = fun x ↦
            ⟪σ₁ x (u₂ x - U) - σ₂ x (u x), R_big⁻¹ • x⟫_ℝ + ⟪σ₁ x U, R_big⁻¹ • x⟫_ℝ from
          funext fun x ↦ by rw [map_sub]; simp only [inner_sub_left]; ring]
        rw [sphereIntegral_add_of_continuousOn hRb_pos.le
          (f := fun x ↦ ⟪σ₁ x (u₂ x - U) - σ₂ x (u x), R_big⁻¹ • x⟫_ℝ)
          (g := fun x ↦ ⟪σ₁ x U, R_big⁻¹ • x⟫_ℝ)
          ((hdiff_cd.continuousOn.mono hsR).inner (𝕜 := ℝ)
            (continuous_id.const_smul R_big⁻¹).continuousOn)
          ((hF₂_cd.continuousOn.mono hsR).inner (𝕜 := ℝ)
            (continuous_id.const_smul R_big⁻¹).continuousOn), hF₂_outer, add_zero]
      rw [hsplit, sphereIntegral_def, smul_eq_mul, abs_mul, abs_of_pos (pow_pos hRb_pos 2)]
      have hpt_bd : ∀ z : S², ‖⟪σ₁ (0 + R_big • (z : ℝ³)) (u₂ (0 + R_big • (z : ℝ³)) - U) -
          σ₂ (0 + R_big • (z : ℝ³)) (u (0 + R_big • (z : ℝ³))),
          R_big⁻¹ • (0 + R_big • (z : ℝ³))⟫_ℝ‖ ≤
          (2 * R * ‖U‖ + 23 * R * ‖U‖ + 1) * δ / R_big ^ 2 := fun z ↦ by
        let x := R_big • (z : ℝ³)
        have hnorm : ‖x‖ = R_big := by
          rw [norm_smul, Real.norm_of_nonneg hRb_pos.le, norm_eq_of_mem_sphere z, mul_one]
        have hRx : R ≤ ‖x‖ := hnorm.symm ▸ hRb.le
        have hxu : ‖u x‖ < δ := by simpa [abs_norm] using hR₁ x (hnorm ▸ hRb₁)
        have hxs : R_big * ‖σ₁ x‖ < δ := by
          simpa [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            abs_of_pos hRb_pos, hnorm] using hR₂ x (hnorm ▸ hRb₂)
        have h1 := (abs_real_inner_le_norm (σ₁ x (u₂ x - U) - σ₂ x (u x)) (z : ℝ³)).trans_eq
          (by rw [norm_eq_of_mem_sphere z, mul_one])
        have h2 : ‖σ₁ x (u₂ x - U)‖ ≤ (2 * R * ‖U‖) * δ / R_big ^ 2 :=
          calc _ ≤ ‖σ₁ x‖ * ‖u₂ x - U‖ := (σ₁ x).le_opNorm _
            _ ≤ ‖σ₁ x‖ * (2 * R * ‖U‖ * R_big⁻¹) := by
                gcongr; simpa [hnorm] using norm_stokesSphereVel_sub_le hR U hRx
            _ = 2 * R * ‖U‖ * (R_big * ‖σ₁ x‖) / R_big ^ 2 := by field_simp [hRb_pos.ne']
            _ ≤ _ := by gcongr
        have h3 : ‖σ₂ x (u x)‖ ≤ (23 * R * ‖U‖) * δ / R_big ^ 2 :=
          calc _ ≤ ‖σ₂ x‖ * ‖u x‖ := (σ₂ x).le_opNorm _
            _ ≤ ((23 * R * ‖U‖) * (R_big ^ 2)⁻¹) * δ := by
                gcongr; simpa [hnorm] using norm_cauchyStress_stokesSphere_le hR U hRx
            _ = _ := by ring
        rw [zero_add, inv_smul_smul₀ hRb_pos.ne']
        calc ‖⟪σ₁ x (u₂ x - U) - σ₂ x (u x), (z : ℝ³)⟫_ℝ‖
            ≤ ‖σ₁ x (u₂ x - U) - σ₂ x (u x)‖ := by simpa [Real.norm_eq_abs] using h1
          _ ≤ ‖σ₁ x (u₂ x - U)‖ + ‖σ₂ x (u x)‖ := norm_sub_le _ _
          _ ≤ (2 * R * ‖U‖) * δ / R_big ^ 2 + (23 * R * ‖U‖) * δ / R_big ^ 2 := add_le_add h2 h3
          _ ≤ (2 * R * ‖U‖ + 23 * R * ‖U‖ + 1) * δ / R_big ^ 2 := by
              rw [show (2 * R * ‖U‖) * δ / R_big ^ 2 + (23 * R * ‖U‖) * δ / R_big ^ 2 =
                (2 * R * ‖U‖ + 23 * R * ‖U‖) * (δ / R_big ^ 2) by ring, mul_div_assoc]
              exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      calc R_big ^ 2 * |∫ z : S², _ ∂(volume : Measure ℝ³).toSphere|
          ≤ R_big ^ 2 * ((volume : Measure ℝ³).toSphere.real univ *
              ((2 * R * ‖U‖ + 23 * R * ‖U‖ + 1) * δ / R_big ^ 2)) := by
            gcongr
            exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hpt_bd)).trans_eq
              (mul_comm _ _)
        _ = 4 * Real.pi * (2 * R * ‖U‖ + 23 * R * ‖U‖ + 1) * δ := by
            rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
              ← TauCeti.PDE.unitSphereArea_def, TauCeti.PDE.unitSphereArea_three]
            field_simp [hRb_pos.ne']
        _ = |innerVal| / 2 := by dsimp [δ]; field_simp
    have hval_eq : innerVal =
        -sphereIntegral 0 R_big (fun x ↦ ⟪σ₁ x (u₂ x) - σ₂ x (u x), R_big⁻¹ • x⟫_ℝ) := by
      linarith [hgg₁, hinner_eq]
    have habs : |innerVal| ≤ |innerVal| / 2 :=
      calc |innerVal|
          = |sphereIntegral 0 R_big (fun x ↦ ⟪σ₁ x (u₂ x) - σ₂ x (u x), R_big⁻¹ • x⟫_ℝ)| := by
            rw [hval_eq, abs_neg]
        _ ≤ |innerVal| / 2 := houter_bd
    linarith
  have hpref : (3 / (2 * R)) ≠ 0 := by positivity
  have hdot : R ^ 2 * ⟪∫ z : S², u_slip (R • (z : ℝ³)) ∂(volume : Measure ℝ³).toSphere, U⟫_ℝ +
      4 * Real.pi * R ^ 2 * ⟪v, U⟫_ℝ = 0 := (mul_eq_zero.mp hinnerVal_zero).resolve_left hpref
  have hdot2 : ⟪∫ z : S², u_slip (R • (z : ℝ³)) ∂(volume : Measure ℝ³).toSphere, U⟫_ℝ +
      4 * Real.pi * ⟪v, U⟫_ℝ = 0 :=
    (mul_eq_zero.mp (by linear_combination hdot : R ^ 2 * _ = 0)).resolve_left
      (pow_ne_zero 2 hR.ne')
  rw [andersonVelocity_def, real_inner_smul_left]; field_simp [Real.pi_ne_zero]; linarith

end LorentzAndAnderson

end Papers.arxiv_2104_14068

end

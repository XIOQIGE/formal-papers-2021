module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Alexander Zuyev, "Asymptotic
   Stabilization of a Flexible Beam with an Attached Mass", arXiv:2105.08439,
   https://arxiv.org/abs/2105.08439, DOI: https://doi.org/10.1007/s11253-022-02012-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2105_08439.CompactnessAndSemigroup
public import Papers.arxiv_2105_08439.Defs
public import Papers.arxiv_2105_08439.IntegrationByParts
public import Papers.arxiv_2105_08439.InverseOperator
public import Papers.arxiv_2105_08439.Operators
public import Papers.arxiv_2105_08439.StateSpace
public import TauCeti.Analysis.Semigroups.Complexification

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

/-!
# Complexified Open-Loop Spectral Decomposition (Corollary 2)

This module constructs the complexified open-loop operator `A_ℂ : D(A_ℂ) → X_{0,ℂ}`, proves that
`(A⁻¹)_ℂ` is compact and skew-adjoint (hence normal), and deduces the existence of an orthonormal
Hilbert eigenbasis `{e_n}_{n ∈ ℕ}` of `X_{0,ℂ}` consisting of eigenvectors of `A_ℂ` with purely
imaginary nonzero eigenvalues `λ_n = i ω_n` (`arXiv:2105.08439`, Corollary 2, ``,
lines 343–348), together with the unitary modal evolution `S_ℂ(t) e_n = exp(i ω_n t) • e_n`.

## Main declarations

* `Papers.arxiv_2105_08439.undampedBeamComplexInvCLM`,
  `Papers.arxiv_2105_08439.beamFeedbackComplexCLM`: complexifications of `A⁻¹` and `K`.
* `Papers.arxiv_2105_08439.beamComplexDomain`,
  `Papers.arxiv_2105_08439.undampedBeamComplexOp`: complexified domain `D(A_ℂ)` and operator
  `A_ℂ : D(A_ℂ) → X_{0,ℂ}`.
* `Papers.arxiv_2105_08439.exists_hilbertBasis_undampedBeamComplexOp`: Corollary 2
  (``), orthonormal Hilbert eigenbasis of `A_ℂ` in `X_{0,ℂ}`.
* `Papers.arxiv_2105_08439.undampedBeamSemigroup_complexify_eigenvector`: modal evolution
  `S_ℂ(t) z = exp(i ω t) • z` on eigenvectors of `A_ℂ`.

## Source correspondence

* `Asymptotic.tex`:
  * Corollary 2 (``, `lines 343–348`): `undampedBeamComplexInvCLM`,
    `undampedBeamComplexOp`, `exists_hilbertBasis_undampedBeamComplexOp`.
  * Section 5 (`lines 491–506`): `undampedBeamSemigroup_complexify_eigenvector`.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2105_08439

open TauCeti

public section

/-! ### Section 5: Complexified Eigenbasis of `A_ℂ` (Corollary 2) -/

section ComplexEigenbasis

variable {k : ℕ} (P : BeamShaker k)

/-- Complexified inverse operator `(A⁻¹)_ℂ : X_{0,ℂ} →L[ℂ] X_{0,ℂ}`. -/
def undampedBeamComplexInvCLM : BeamStateComplex P →L[ℂ] BeamStateComplex P :=
  (undampedBeamInvCLM P).complexifyL2

@[simp]
theorem undampedBeamComplexInvCLM_ofLp_re (z : BeamStateComplex P) :
    (undampedBeamComplexInvCLM P z).ofLp.re = undampedBeamInvCLM P z.ofLp.re := by
  rw [undampedBeamComplexInvCLM, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re]

@[simp]
theorem undampedBeamComplexInvCLM_ofLp_im (z : BeamStateComplex P) :
    (undampedBeamComplexInvCLM P z).ofLp.im = undampedBeamInvCLM P z.ofLp.im := by
  rw [undampedBeamComplexInvCLM, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im]

/-- Complexified feedback operator `K_ℂ : X_{0,ℂ} →L[ℂ] X_{0,ℂ}`. -/
def beamFeedbackComplexCLM : BeamStateComplex P →L[ℂ] BeamStateComplex P :=
  (beamFeedbackCLM P).complexifyL2

@[simp]
theorem beamFeedbackComplexCLM_apply_toLp_ofReal (x : BeamStateSpace P) :
    beamFeedbackComplexCLM P (WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal (beamFeedbackCLM P x)) :=
  (beamFeedbackCLM P).complexifyL2_toLp_ofReal x

theorem beamFeedbackComplexCLM_ofLp_re (z : BeamStateComplex P) :
    (beamFeedbackComplexCLM P z).ofLp.re = beamFeedbackCLM P z.ofLp.re := by
  rw [beamFeedbackComplexCLM, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re]

theorem beamFeedbackComplexCLM_ofLp_im (z : BeamStateComplex P) :
    (beamFeedbackComplexCLM P z).ofLp.im = beamFeedbackCLM P z.ofLp.im := by
  rw [beamFeedbackComplexCLM, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im]

/-- Complexified operator domain `D(A_ℂ) = D(\tilde{A}_ℂ) ⊂ X_{0,ℂ}`. -/
def beamComplexDomain : Submodule ℂ (BeamStateComplex P) :=
  (beamDomain P).complexifyL2

@[simp]
theorem mem_beamComplexDomain_iff (z : BeamStateComplex P) :
    z ∈ beamComplexDomain P ↔ z.ofLp.re ∈ beamDomain P ∧ z.ofLp.im ∈ beamDomain P :=
  (beamDomain P).mem_complexifyL2 z

/-- Complexified open-loop operator `A_ℂ : D(A_ℂ) → X_{0,ℂ}` acting componentwise on `.re` and
`.im`. -/
def undampedBeamComplexOp : BeamStateComplex P →ₗ.[ℂ] BeamStateComplex P where
  domain := beamComplexDomain P
  toFun :=
    { toFun := fun z ↦ WithLp.toLp 2
        ⟨undampedBeamOp P ⟨z.1.ofLp.re,
            (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P z.1).mp z.2).1⟩,
          undampedBeamOp P ⟨z.1.ofLp.im,
            (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P z.1).mp z.2).2⟩⟩
      map_add' := fun z₁ z₂ ↦ by
        apply WithLp.ofLp_injective 2
        have hre : (z₁ + z₂ : (beamComplexDomain P)).1.ofLp.re =
            z₁.1.ofLp.re + z₂.1.ofLp.re := rfl
        have him : (z₁ + z₂ : (beamComplexDomain P)).1.ofLp.im =
            z₁.1.ofLp.im + z₂.1.ofLp.im := rfl
        have hre_op : undampedBeamOp P ⟨(z₁ + z₂ : (beamComplexDomain P)).1.ofLp.re,
              (undampedBeamOp_domain P).symm ▸
                ((mem_beamComplexDomain_iff P (z₁ + z₂).1).mp (z₁ + z₂).2).1⟩ =
            undampedBeamOp P ⟨z₁.1.ofLp.re,
                (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P z₁.1).mp z₁.2).1⟩ +
              undampedBeamOp P ⟨z₂.1.ofLp.re,
                (undampedBeamOp_domain P).symm ▸
                  ((mem_beamComplexDomain_iff P z₂.1).mp z₂.2).1⟩ := by
          have hd : (⟨(z₁ + z₂ : (beamComplexDomain P)).1.ofLp.re,
              (undampedBeamOp_domain P).symm ▸
                ((mem_beamComplexDomain_iff P (z₁ + z₂).1).mp (z₁ + z₂).2).1⟩ :
              (undampedBeamOp P).domain) =
              ⟨z₁.1.ofLp.re,
                (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P z₁.1).mp z₁.2).1⟩ +
              ⟨z₂.1.ofLp.re,
                (undampedBeamOp_domain P).symm ▸
                  ((mem_beamComplexDomain_iff P z₂.1).mp z₂.2).1⟩ := Subtype.ext hre
          rw [hd, (undampedBeamOp P).map_add]
        have him_op : undampedBeamOp P ⟨(z₁ + z₂ : (beamComplexDomain P)).1.ofLp.im,
              (undampedBeamOp_domain P).symm ▸
                ((mem_beamComplexDomain_iff P (z₁ + z₂).1).mp (z₁ + z₂).2).2⟩ =
            undampedBeamOp P ⟨z₁.1.ofLp.im,
                (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P z₁.1).mp z₁.2).2⟩ +
              undampedBeamOp P ⟨z₂.1.ofLp.im,
                (undampedBeamOp_domain P).symm ▸
                  ((mem_beamComplexDomain_iff P z₂.1).mp z₂.2).2⟩ := by
          have hd : (⟨(z₁ + z₂ : (beamComplexDomain P)).1.ofLp.im,
              (undampedBeamOp_domain P).symm ▸
                ((mem_beamComplexDomain_iff P (z₁ + z₂).1).mp (z₁ + z₂).2).2⟩ :
              (undampedBeamOp P).domain) =
              ⟨z₁.1.ofLp.im,
                (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P z₁.1).mp z₁.2).2⟩ +
              ⟨z₂.1.ofLp.im,
                (undampedBeamOp_domain P).symm ▸
                  ((mem_beamComplexDomain_iff P z₂.1).mp z₂.2).2⟩ := Subtype.ext him
          rw [hd, (undampedBeamOp P).map_add]
        apply TauCeti.Complexification.ext
        · exact hre_op
        · exact him_op
      map_smul' := fun c z ↦ by
        apply WithLp.ofLp_injective 2
        have hre : (c • z.1).ofLp.re = c.re • z.1.ofLp.re - c.im • z.1.ofLp.im :=
          TauCeti.Complexification.smul_re c z.1.ofLp
        have him : (c • z.1).ofLp.im = c.im • z.1.ofLp.re + c.re • z.1.ofLp.im :=
          TauCeti.Complexification.smul_im c z.1.ofLp
        have hre_op : undampedBeamOp P ⟨(c • z.1).ofLp.re,
              (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P (c • z.1)).mp
                ((beamComplexDomain P).smul_mem c z.2)).1⟩ =
            c.re • undampedBeamOp P ⟨z.1.ofLp.re,
                (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P z.1).mp z.2).1⟩ -
              c.im • undampedBeamOp P ⟨z.1.ofLp.im,
                (undampedBeamOp_domain P).symm ▸
                  ((mem_beamComplexDomain_iff P z.1).mp z.2).2⟩ := by
          have hd : (⟨(c • z.1).ofLp.re,
              (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P (c • z.1)).mp
                ((beamComplexDomain P).smul_mem c z.2)).1⟩ : (undampedBeamOp P).domain) =
              c.re • ⟨z.1.ofLp.re,
                (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P z.1).mp z.2).1⟩ -
              c.im • ⟨z.1.ofLp.im,
                (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P z.1).mp z.2).2⟩ :=
            Subtype.ext hre
          rw [hd, (undampedBeamOp P).map_sub, (undampedBeamOp P).map_smul,
            (undampedBeamOp P).map_smul]
        have him_op : undampedBeamOp P ⟨(c • z.1).ofLp.im,
              (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P (c • z.1)).mp
                ((beamComplexDomain P).smul_mem c z.2)).2⟩ =
            c.im • undampedBeamOp P ⟨z.1.ofLp.re,
                (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P z.1).mp z.2).1⟩ +
              c.re • undampedBeamOp P ⟨z.1.ofLp.im,
                (undampedBeamOp_domain P).symm ▸
                  ((mem_beamComplexDomain_iff P z.1).mp z.2).2⟩ := by
          have hd : (⟨(c • z.1).ofLp.im,
              (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P (c • z.1)).mp
                ((beamComplexDomain P).smul_mem c z.2)).2⟩ : (undampedBeamOp P).domain) =
              c.im • ⟨z.1.ofLp.re,
                (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P z.1).mp z.2).1⟩ +
              c.re • ⟨z.1.ofLp.im,
                (undampedBeamOp_domain P).symm ▸ ((mem_beamComplexDomain_iff P z.1).mp z.2).2⟩ :=
            Subtype.ext him
          rw [hd, (undampedBeamOp P).map_add, (undampedBeamOp P).map_smul,
            (undampedBeamOp P).map_smul]
        apply TauCeti.Complexification.ext
        · exact hre_op
        · exact him_op }

@[simp]
theorem undampedBeamComplexOp_domain : (undampedBeamComplexOp P).domain = beamComplexDomain P :=
  (rfl)

theorem undampedBeamComplexOp_apply_re (z : (undampedBeamComplexOp P).domain) :
    (undampedBeamComplexOp P z).ofLp.re =
      undampedBeamOp P ⟨z.1.ofLp.re, (undampedBeamOp_domain P).symm ▸
        ((mem_beamComplexDomain_iff P z.1).mp
          (undampedBeamComplexOp_domain P ▸ z.2)).1⟩ := (rfl)

theorem undampedBeamComplexOp_apply_im (z : (undampedBeamComplexOp P).domain) :
    (undampedBeamComplexOp P z).ofLp.im =
      undampedBeamOp P ⟨z.1.ofLp.im, (undampedBeamOp_domain P).symm ▸
        ((mem_beamComplexDomain_iff P z.1).mp
          (undampedBeamComplexOp_domain P ▸ z.2)).2⟩ := (rfl)

private lemma adjoint_undampedBeamInvCLM :
    ContinuousLinearMap.adjoint (undampedBeamInvCLM P) = -(undampedBeamInvCLM P) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right, neg_apply, inner_neg_right]
  let ξ₁ : (undampedBeamOp P).domain :=
    ⟨undampedBeamInvCLM P x, (undampedBeamOp_domain P).symm ▸ undampedBeamInvCLM_mem_domain P x⟩
  let ξ₂ : (undampedBeamOp P).domain :=
    ⟨undampedBeamInvCLM P y, (undampedBeamOp_domain P).symm ▸ undampedBeamInvCLM_mem_domain P y⟩
  have h1 : undampedBeamOp P ξ₁ = x := undampedBeamOp_undampedBeamInvCLM P x
  have h2 : undampedBeamOp P ξ₂ = y := undampedBeamOp_undampedBeamInvCLM P y
  have hskew := inner_undampedBeamOp_skew P ξ₁ ξ₂
  rw [h1, h2] at hskew
  have hskew' : ⟪(ξ₁ : BeamStateSpace P), y⟫_ℝ = -⟪x, (ξ₂ : BeamStateSpace P)⟫_ℝ := by
    linarith [hskew]
  exact hskew'

private lemma adjoint_undampedBeamComplexInvCLM :
    ContinuousLinearMap.adjoint (undampedBeamComplexInvCLM P) =
      -(undampedBeamComplexInvCLM P) := by
  change ContinuousLinearMap.adjoint (undampedBeamInvCLM P).complexifyL2 =
    -((undampedBeamInvCLM P).complexifyL2)
  rw [ContinuousLinearMap.adjoint_complexifyL2, adjoint_undampedBeamInvCLM]
  ext z
  apply WithLp.ofLp_injective 2
  ext <;> simp [ContinuousLinearMap.ofLp_complexifyL2_apply]

private lemma isStarNormal_undampedBeamComplexInvCLM :
    IsStarNormal (undampedBeamComplexInvCLM P) := by
  rw [isStarNormal_iff]
  have hadj : star (undampedBeamComplexInvCLM P) = -(undampedBeamComplexInvCLM P) :=
    adjoint_undampedBeamComplexInvCLM P
  rw [hadj]
  ext z
  simp [mul_neg, neg_mul]

/-- The complexified inverse operator `(A⁻¹)_ℂ : X_{0,ℂ} →L[ℂ] X_{0,ℂ}` is compact. -/
theorem isCompactOperator_undampedBeamComplexInvCLM :
    IsCompactOperator (undampedBeamComplexInvCLM P) := by
  let e : BeamStateComplex P ≃L[ℝ] BeamStateSpace P × BeamStateSpace P :=
    (WithLp.complexificationEquivProd (BeamStateSpace P)).toContinuousLinearEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (BeamStateSpace P) (BeamStateSpace P))
  have hprod : IsCompactOperator
      (((undampedBeamInvCLM P).prodMap (undampedBeamInvCLM P) :
        BeamStateSpace P × BeamStateSpace P → BeamStateSpace P × BeamStateSpace P)) := by
    let p1 : BeamStateSpace P × BeamStateSpace P →L[ℝ] BeamStateSpace P :=
      (undampedBeamInvCLM P).comp (ContinuousLinearMap.fst ℝ (BeamStateSpace P) (BeamStateSpace P))
    let p2 : BeamStateSpace P × BeamStateSpace P →L[ℝ] BeamStateSpace P :=
      (undampedBeamInvCLM P).comp (ContinuousLinearMap.snd ℝ (BeamStateSpace P) (BeamStateSpace P))
    have hp1 : IsCompactOperator (p1 : BeamStateSpace P × BeamStateSpace P → BeamStateSpace P) :=
      (isCompactOperator_undampedBeamInvCLM P).comp_clm _
    have hp2 : IsCompactOperator (p2 : BeamStateSpace P × BeamStateSpace P → BeamStateSpace P) :=
      (isCompactOperator_undampedBeamInvCLM P).comp_clm _
    have heq : ((undampedBeamInvCLM P).prodMap (undampedBeamInvCLM P) :
        BeamStateSpace P × BeamStateSpace P → BeamStateSpace P × BeamStateSpace P) =
        ((p1.prod p2).toLinearMap :
          BeamStateSpace P × BeamStateSpace P → BeamStateSpace P × BeamStateSpace P) := by
      ext1 ⟨x, y⟩; rfl
    rw [heq]
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall
      (p1.prod p2).toLinearMap zero_lt_one]
    have hsub : closure (((p1.prod p2).toLinearMap : _ → _) '' Metric.closedBall 0 1) ⊆
        closure ((p1 : _ → _) '' Metric.closedBall 0 1) ×ˢ
          closure ((p2 : _ → _) '' Metric.closedBall 0 1) := by
      refine closure_minimal ?_ (isClosed_closure.prod isClosed_closure)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨subset_closure ⟨x, hx, rfl⟩, subset_closure ⟨x, hx, rfl⟩⟩
    exact ((hp1.isCompact_closure_image_closedBall 1).prod
      (hp2.isCompact_closure_image_closedBall 1)).of_isClosed_subset isClosed_closure hsub
  have hconj : IsCompactOperator (e.symm.toContinuousLinearMap.comp
      (((undampedBeamInvCLM P).prodMap (undampedBeamInvCLM P)).comp e.toContinuousLinearMap) :
        BeamStateComplex P → BeamStateComplex P) :=
    (hprod.comp_clm e.toContinuousLinearMap).clm_comp e.symm.toContinuousLinearMap
  have hfac : (undampedBeamComplexInvCLM P : BeamStateComplex P → BeamStateComplex P) =
      (e.symm.toContinuousLinearMap.comp
        (((undampedBeamInvCLM P).prodMap (undampedBeamInvCLM P)).comp
          e.toContinuousLinearMap)) := by
    ext1 z
    apply WithLp.ofLp_injective 2
    apply TauCeti.Complexification.ext <;>
      simp [e, undampedBeamComplexInvCLM, ContinuousLinearMap.ofLp_complexifyL2_apply,
        WithLp.complexificationEquivProd_apply, WithLp.complexificationEquivProd_symm_apply]
  rw [hfac]
  exact hconj

private lemma undampedBeamComplexInvCLM_injective :
    Function.Injective (undampedBeamComplexInvCLM P) := by
  intro z₁ z₂ h
  have hre : undampedBeamInvCLM P z₁.ofLp.re = undampedBeamInvCLM P z₂.ofLp.re := by
    have := congrArg (fun w : BeamStateComplex P ↦ w.ofLp.re) h
    simpa [undampedBeamComplexInvCLM, ContinuousLinearMap.ofLp_complexifyL2_apply] using this
  have him : undampedBeamInvCLM P z₁.ofLp.im = undampedBeamInvCLM P z₂.ofLp.im := by
    have := congrArg (fun w : BeamStateComplex P ↦ w.ofLp.im) h
    simpa [undampedBeamComplexInvCLM, ContinuousLinearMap.ofLp_complexifyL2_apply] using this
  have hinj : Function.Injective (undampedBeamInvCLM P) := fun x₁ x₂ hx ↦ by
    have h1 := congrArg (undampedBeamOp P)
      (Subtype.ext hx : (⟨undampedBeamInvCLM P x₁, (undampedBeamOp_domain P).symm ▸
        undampedBeamInvCLM_mem_domain P x₁⟩ : (undampedBeamOp P).domain) =
        ⟨undampedBeamInvCLM P x₂, (undampedBeamOp_domain P).symm ▸
          undampedBeamInvCLM_mem_domain P x₂⟩)
    rwa [undampedBeamOp_undampedBeamInvCLM, undampedBeamOp_undampedBeamInvCLM] at h1
  apply WithLp.ofLp_injective 2
  exact TauCeti.Complexification.ext (hinj hre) (hinj him)

private lemma countable_of_orthonormal_secondCountable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [SecondCountableTopology E] {s : Set E}
    (hs : Orthonormal ℂ ((↑) : s → E)) : Countable s := by
  have hdisj : Pairwise fun x y : s ↦ Disjoint (Metric.ball (x : E) (1 / 2))
      (Metric.ball (y : E) (1 / 2)) := fun x y hxy ↦ by
    have hsq : ‖(x : E) - (y : E)‖ ^ 2 = 2 := by
      have hx := hs.1 x
      have hy := hs.1 y
      have hxy0 : ⟪(x : E), (y : E)⟫_ℂ = 0 := hs.2 hxy
      have hyx0 : ⟪(y : E), (x : E)⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hxy0, map_zero]
      have h1 : (‖(x : E) - (y : E)‖ ^ 2 : ℂ) =
          ⟪(x : E) - (y : E), (x : E) - (y : E)⟫_ℂ :=
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((x : E) - (y : E))).symm
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hxy0, hyx0,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x : E),
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (y : E), hx, hy] at h1
      norm_num at h1
      exact Complex.ofReal_inj.mp (by exact_mod_cast h1)
    have hnorm : ‖(x : E) - (y : E)‖ = Real.sqrt 2 := by
      calc ‖(x : E) - (y : E)‖ = Real.sqrt (‖(x : E) - (y : E)‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ = Real.sqrt 2 := by rw [hsq]
    have h12 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
    rw [Metric.mem_ball] at hzx hzy
    have htri : dist (x : E) (y : E) ≤ dist (x : E) z + dist z (y : E) :=
      dist_triangle (x : E) z (y : E)
    rw [dist_comm (x : E) z] at htri
    rw [dist_eq_norm, hnorm] at htri
    linarith
  exact hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun x ↦ ⟨(x : E), Metric.mem_ball_self (by norm_num)⟩)

private def reindexHilbertBasis {ι ι' 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (b : HilbertBasis ι 𝕜 E) (e : ι ≃ ι') :
    HilbertBasis ι' 𝕜 E := by
  classical
  refine HilbertBasis.mkOfOrthogonalEqBot (b.orthonormal.comp e.symm e.symm.injective) ?_
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply b.repr.injective
  ext i
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, b.repr_apply_apply]
  refine Submodule.inner_right_of_mem_orthogonal ?_ hx
  exact Submodule.subset_span ⟨e i, by simp⟩

private theorem reindexHilbertBasis_apply {ι ι' 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (b : HilbertBasis ι 𝕜 E) (e : ι ≃ ι') (j : ι') :
    reindexHilbertBasis b e j = b (e.symm j) := by
  classical
  dsimp only [reindexHilbertBasis]
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

private noncomputable def complexStateReCLM : BeamStateComplex P →L[ℝ] BeamStateSpace P :=
  (ContinuousLinearMap.fst ℝ (BeamStateSpace P) (BeamStateSpace P)).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (BeamStateSpace P)
        (BeamStateSpace P)).toContinuousLinearMap.comp
      (WithLp.complexificationEquivProd
        (BeamStateSpace P)).toContinuousLinearEquiv.toContinuousLinearMap)

private noncomputable def complexStateImCLM : BeamStateComplex P →L[ℝ] BeamStateSpace P :=
  (ContinuousLinearMap.snd ℝ (BeamStateSpace P) (BeamStateSpace P)).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (BeamStateSpace P)
        (BeamStateSpace P)).toContinuousLinearMap.comp
      (WithLp.complexificationEquivProd
        (BeamStateSpace P)).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem complexStateReCLM_apply (w : BeamStateComplex P) :
    complexStateReCLM P w = w.ofLp.re := by
  simp [complexStateReCLM, WithLp.complexificationEquivProd_apply]

private theorem complexStateImCLM_apply (w : BeamStateComplex P) :
    complexStateImCLM P w = w.ofLp.im := by
  simp [complexStateImCLM, WithLp.complexificationEquivProd_apply]

/-- **Corollary 2 (`Asymptotic.tex`, ``, lines 346–348):** The complexified open-loop
operator `A_ℂ` possesses an orthonormal Hilbert eigenbasis `{e_n}_{n ∈ ℕ}` of `X_{0,ℂ}` with
purely imaginary nonzero eigenvalues `λ_n = i ω_n` (`ω_n ∈ ℝ \ {0}`). -/
theorem exists_hilbertBasis_undampedBeamComplexOp :
    ∃ e : HilbertBasis ℕ ℂ (BeamStateComplex P), ∃ ω : ℕ → ℝ,
      (∀ n : ℕ, ω n ≠ 0) ∧
      ∃ hdom : ∀ n : ℕ, e n ∈ beamComplexDomain P,
        ∀ n : ℕ, undampedBeamComplexOp P ⟨e n, (undampedBeamComplexOp_domain P).symm ▸ hdom n⟩ =
          (Complex.I * (ω n : ℂ)) • e n := by
  obtain ⟨s, b, nu, hb_coe, heig⟩ :=
    (isStarNormal_undampedBeamComplexInvCLM P).exists_hilbertBasis_forall_hasEigenvector
      (isCompactOperator_undampedBeamComplexInvCLM P)
  have hnu_ne : ∀ x : s, nu x ≠ 0 := by
    intro x h0
    have happ : undampedBeamComplexInvCLM P (x : BeamStateComplex P) = 0 := by
      have := (heig x).apply_eq_smul
      simpa [h0] using this
    have hx0 : (x : BeamStateComplex P) = 0 :=
      undampedBeamComplexInvCLM_injective P (happ.trans (undampedBeamComplexInvCLM P).map_zero.symm)
    exact (heig x).2 hx0
  have hadj : ContinuousLinearMap.adjoint (undampedBeamComplexInvCLM P) =
      -(undampedBeamComplexInvCLM P) := adjoint_undampedBeamComplexInvCLM P
  have hnu_re : ∀ x : s, (nu x).re = 0 := by
    intro x
    have happ : undampedBeamComplexInvCLM P (x : BeamStateComplex P) =
        nu x • (x : BeamStateComplex P) := (heig x).apply_eq_smul
    have hnorm : ‖(x : BeamStateComplex P)‖ = 1 := by
      rw [← hb_coe]; exact b.orthonormal.1 x
    have h1 : ⟪undampedBeamComplexInvCLM P (x : BeamStateComplex P),
        (x : BeamStateComplex P)⟫_ℂ = starRingEnd ℂ (nu x) := by
      rw [happ, inner_smul_left, inner_self_eq_norm_sq_to_K, hnorm]
      simp
    have h2 : ⟪undampedBeamComplexInvCLM P (x : BeamStateComplex P),
        (x : BeamStateComplex P)⟫_ℂ = -nu x := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj, neg_apply,
        inner_neg_right, happ, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
      simp
    have hconj : starRingEnd ℂ (nu x) = -nu x := h1.symm.trans h2
    have hre_eq : (starRingEnd ℂ (nu x)).re = (-nu x).re := congrArg Complex.re hconj
    simp only [Complex.conj_re, Complex.neg_re] at hre_eq
    linarith
  have hcount : Countable s := by
    have hortho : Orthonormal ℂ ((↑) : s → BeamStateComplex P) := by
      rw [← hb_coe]; exact b.orthonormal
    exact countable_of_orthonormal_secondCountable hortho
  have hinf : Infinite s := by
    refine not_finite_iff_infinite.mp fun hfin ↦ ?_
    let _inst : Fintype s := Fintype.ofFinite s
    let f : BeamStateComplex P →ₗ[ℂ] (s → ℂ) :=
      { toFun := fun x i ↦ b.repr x i
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun c x ↦ by ext i; simp }
    have hinj : Function.Injective f := fun x y h ↦
      b.repr.injective (lp.ext (funext fun i ↦ congrFun h i))
    have hfd : FiniteDimensional ℂ (BeamStateComplex P) := Module.Finite.of_injective f hinj
    exact BeamStateComplex.not_finiteDimensional P hfd
  obtain ⟨hden⟩ := nonempty_denumerable s
  let σ : ℕ ≃ s := Denumerable.eqv s |>.symm
  let e : HilbertBasis ℕ ℂ (BeamStateComplex P) := reindexHilbertBasis b σ.symm
  let ω : ℕ → ℝ := fun n ↦ -((nu (σ n)).im)⁻¹
  have hω_ne : ∀ n : ℕ, ω n ≠ 0 := by
    intro n
    dsimp only [ω]
    rw [neg_ne_zero]
    exact inv_ne_zero fun him0 ↦
      hnu_ne (σ n) (Complex.ext (hnu_re (σ n)) him0)
  have hinv_eq : ∀ n : ℕ, (nu (σ n))⁻¹ = Complex.I * (ω n : ℂ) := by
    intro n
    have hdecomp : nu (σ n) = Complex.I * ((nu (σ n)).im : ℂ) := by
      apply Complex.ext
      · simp [hnu_re (σ n)]
      · simp
    rw [hdecomp]
    dsimp only [ω]
    push_cast
    have him : ((nu (σ n)).im : ℂ) ≠ 0 := by
      intro h0
      exact hnu_ne (σ n) (Complex.ext (hnu_re (σ n)) (Complex.ofReal_eq_zero.mp h0))
    field_simp [Complex.I_ne_zero, him]
    simp [Complex.I_sq]
  have hvec : ∀ n : ℕ, e n =
      (Complex.I * (ω n : ℂ)) • undampedBeamComplexInvCLM P (e n) := by
    intro n
    have he_eq : e n = ((σ n : s) : BeamStateComplex P) := by
      dsimp only [e]
      rw [reindexHilbertBasis_apply, Equiv.symm_symm, hb_coe]
    have happ : undampedBeamComplexInvCLM P ((σ n : s) : BeamStateComplex P) =
        nu (σ n) • ((σ n : s) : BeamStateComplex P) := (heig (σ n)).apply_eq_smul
    rw [he_eq, happ, smul_smul, ← hinv_eq n, inv_mul_cancel₀ (hnu_ne (σ n)), one_smul]
  have hinv_mem : ∀ n : ℕ, undampedBeamComplexInvCLM P (e n) ∈ beamComplexDomain P := by
    intro n
    rw [mem_beamComplexDomain_iff]
    refine ⟨?_, ?_⟩
    · rw [undampedBeamComplexInvCLM, ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_re]
      exact undampedBeamInvCLM_mem_domain P _
    · rw [undampedBeamComplexInvCLM, ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_im]
      exact undampedBeamInvCLM_mem_domain P _
  have hdom : ∀ n : ℕ, e n ∈ beamComplexDomain P := by
    intro n
    rw [hvec n]
    exact (beamComplexDomain P).smul_mem _ (hinv_mem n)
  refine ⟨e, ω, hω_ne, hdom, fun n ↦ ?_⟩
  let z_inv : (undampedBeamComplexOp P).domain :=
    ⟨undampedBeamComplexInvCLM P (e n),
      (undampedBeamComplexOp_domain P).symm ▸ hinv_mem n⟩
  have hstep : undampedBeamComplexOp P ⟨e n, (undampedBeamComplexOp_domain P).symm ▸ hdom n⟩ =
      (Complex.I * (ω n : ℂ)) • undampedBeamComplexOp P z_inv := by
    have hsub : (⟨e n, (undampedBeamComplexOp_domain P).symm ▸ hdom n⟩ :
        (undampedBeamComplexOp P).domain) = (Complex.I * (ω n : ℂ)) • z_inv :=
      Subtype.ext (hvec n)
    rw [hsub, (undampedBeamComplexOp P).map_smul]
  rw [hstep]
  congr 1
  apply WithLp.ofLp_injective 2
  apply TauCeti.Complexification.ext
  · rw [undampedBeamComplexOp_apply_re]
    have hre_eq : (undampedBeamComplexInvCLM P (e n)).ofLp.re =
        undampedBeamInvCLM P (e n).ofLp.re := by
      rw [undampedBeamComplexInvCLM, ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_re]
    have hsub_re : (⟨(undampedBeamComplexInvCLM P (e n)).ofLp.re,
        (undampedBeamOp_domain P).symm ▸
          ((mem_beamComplexDomain_iff P (undampedBeamComplexInvCLM P (e n))).mp
            (hinv_mem n)).1⟩ :
        (undampedBeamOp P).domain) =
        ⟨undampedBeamInvCLM P (e n).ofLp.re,
          (undampedBeamOp_domain P).symm ▸ undampedBeamInvCLM_mem_domain P (e n).ofLp.re⟩ :=
      Subtype.ext hre_eq
    rw [hsub_re, undampedBeamOp_undampedBeamInvCLM]
  · rw [undampedBeamComplexOp_apply_im]
    have him_eq : (undampedBeamComplexInvCLM P (e n)).ofLp.im =
        undampedBeamInvCLM P (e n).ofLp.im := by
      rw [undampedBeamComplexInvCLM, ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_im]
    have hsub_im : (⟨(undampedBeamComplexInvCLM P (e n)).ofLp.im,
        (undampedBeamOp_domain P).symm ▸
          ((mem_beamComplexDomain_iff P (undampedBeamComplexInvCLM P (e n))).mp
            (hinv_mem n)).2⟩ :
        (undampedBeamOp P).domain) =
        ⟨undampedBeamInvCLM P (e n).ofLp.im,
          (undampedBeamOp_domain P).symm ▸ undampedBeamInvCLM_mem_domain P (e n).ofLp.im⟩ :=
      Subtype.ext him_eq
    rw [hsub_im, undampedBeamOp_undampedBeamInvCLM]

/-- Action of the complexified open-loop semigroup `S_ℂ(t)` on an eigenvector of `A_ℂ` with
eigenvalue `i ω`: `S_ℂ(t) z = exp(i ω t) • z` for all `t ≥ 0`. -/
theorem undampedBeamSemigroup_complexify_eigenvector {z : BeamStateComplex P}
    (hz : z ∈ beamComplexDomain P) {ω : ℝ}
    (heig : undampedBeamComplexOp P ⟨z, (undampedBeamComplexOp_domain P).symm ▸ hz⟩ =
      (Complex.I * (ω : ℂ)) • z) (t : ℝ≥0) :
    WithLp.toLp 2 ((undampedBeamSemigroup P).complexify t z.ofLp) =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • z := by
  let S := (undampedBeamSemigroup P).toStronglyContinuousSemigroup
  let γ : ℝ → BeamStateComplex P := fun s ↦ Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) • z
  have hγ_dom : ∀ s : ℝ, γ s ∈ beamComplexDomain P := fun s ↦
    (beamComplexDomain P).smul_mem _ hz
  have hγ_op : ∀ s : ℝ,
      undampedBeamComplexOp P ⟨γ s, (undampedBeamComplexOp_domain P).symm ▸ hγ_dom s⟩ =
        (Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) * (Complex.I * (ω : ℂ))) • z := by
    intro s
    have hsub : (⟨γ s, (undampedBeamComplexOp_domain P).symm ▸ hγ_dom s⟩ :
        (undampedBeamComplexOp P).domain) =
        Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) •
          ⟨z, (undampedBeamComplexOp_domain P).symm ▸ hz⟩ := Subtype.ext rfl
    rw [hsub, (undampedBeamComplexOp P).map_smul, heig, smul_smul, mul_comm]
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ
      (undampedBeamComplexOp P ⟨γ s, (undampedBeamComplexOp_domain P).symm ▸ hγ_dom s⟩) s := by
    intro s
    have hcexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (r : ℂ)))
        (Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) * (Complex.I * (ω : ℂ))) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * (ω : ℂ) * (r : ℂ))
          (Complex.I * (ω : ℂ)) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * (ω : ℂ))
      exact hlin.cexp
    rw [hγ_op s]
    exact hcexp.smul_const z
  have hcont_op : Continuous (fun r : ℝ ↦
      undampedBeamComplexOp P ⟨γ r, (undampedBeamComplexOp_domain P).symm ▸ hγ_dom r⟩) := by
    have heq_op : (fun r : ℝ ↦
        undampedBeamComplexOp P ⟨γ r, (undampedBeamComplexOp_domain P).symm ▸ hγ_dom r⟩) =
        fun r : ℝ ↦
          (Complex.exp (Complex.I * (ω : ℂ) * (r : ℂ)) * (Complex.I * (ω : ℂ))) • z :=
      funext hγ_op
    rw [heq_op]
    fun_prop
  have hre_sol : TauCeti.Semigroups.IsClassicalSolution S.generator z.ofLp.re
      (fun s : ℝ ↦ (γ s).ofLp.re) := by
    rw [TauCeti.Semigroups.isClassicalSolution_iff]
    refine ⟨by simp [γ], fun s : ℝ ↦ ((undampedBeamComplexOp P
        ⟨γ s, (undampedBeamComplexOp_domain P).symm ▸ hγ_dom s⟩).ofLp.re), ?_, fun s _ ↦ ?_⟩
    · refine ((complexStateReCLM P).continuous.comp hcont_op).continuousOn.congr fun r _ ↦ ?_
      exact (complexStateReCLM_apply P _).symm
    · have hmem : (γ s).ofLp.re ∈ S.generator.domain := by
        dsimp only [S]
        rw [undampedBeamSemigroup_generator, undampedBeamOp_domain]
        exact ((mem_beamComplexDomain_iff P (γ s)).mp (hγ_dom s)).1
      refine ⟨hmem, ?_, ?_⟩
      · have hproj : HasDerivAt (complexStateReCLM P ∘ γ) (complexStateReCLM P
            (undampedBeamComplexOp P
              ⟨γ s, (undampedBeamComplexOp_domain P).symm ▸ hγ_dom s⟩)) s :=
          HasFDerivAt.comp_hasDerivAt s (complexStateReCLM P).hasFDerivAt (hγ_deriv s)
        have hproj' : HasDerivAt (fun r : ℝ ↦ (γ r).ofLp.re) ((undampedBeamComplexOp P
            ⟨γ s, (undampedBeamComplexOp_domain P).symm ▸ hγ_dom s⟩).ofLp.re) s :=
          (hproj.congr_of_eventuallyEq
            (Eventually.of_forall fun r ↦ (complexStateReCLM_apply P (γ r)).symm)).congr_deriv
            (complexStateReCLM_apply P _)
        exact hproj'.hasDerivWithinAt
      · dsimp only
        rw [undampedBeamComplexOp_apply_re]
        have heq_gen : S.generator ⟨(γ s).ofLp.re, hmem⟩ =
            undampedBeamOp P ⟨(γ s).ofLp.re, (undampedBeamOp_domain P).symm ▸
              ((mem_beamComplexDomain_iff P (γ s)).mp (hγ_dom s)).1⟩ := by
          revert hmem; rw [undampedBeamSemigroup_generator]; intro _; rfl
        exact heq_gen.symm
  have him_sol : TauCeti.Semigroups.IsClassicalSolution S.generator z.ofLp.im
      (fun s : ℝ ↦ (γ s).ofLp.im) := by
    rw [TauCeti.Semigroups.isClassicalSolution_iff]
    refine ⟨by simp [γ], fun s : ℝ ↦ ((undampedBeamComplexOp P
        ⟨γ s, (undampedBeamComplexOp_domain P).symm ▸ hγ_dom s⟩).ofLp.im), ?_, fun s _ ↦ ?_⟩
    · refine ((complexStateImCLM P).continuous.comp hcont_op).continuousOn.congr fun r _ ↦ ?_
      exact (complexStateImCLM_apply P _).symm
    · have hmem : (γ s).ofLp.im ∈ S.generator.domain := by
        dsimp only [S]
        rw [undampedBeamSemigroup_generator, undampedBeamOp_domain]
        exact ((mem_beamComplexDomain_iff P (γ s)).mp (hγ_dom s)).2
      refine ⟨hmem, ?_, ?_⟩
      · have hproj : HasDerivAt (complexStateImCLM P ∘ γ) (complexStateImCLM P
            (undampedBeamComplexOp P
              ⟨γ s, (undampedBeamComplexOp_domain P).symm ▸ hγ_dom s⟩)) s :=
          HasFDerivAt.comp_hasDerivAt s (complexStateImCLM P).hasFDerivAt (hγ_deriv s)
        have hproj' : HasDerivAt (fun r : ℝ ↦ (γ r).ofLp.im) ((undampedBeamComplexOp P
            ⟨γ s, (undampedBeamComplexOp_domain P).symm ▸ hγ_dom s⟩).ofLp.im) s :=
          (hproj.congr_of_eventuallyEq
            (Eventually.of_forall fun r ↦ (complexStateImCLM_apply P (γ r)).symm)).congr_deriv
            (complexStateImCLM_apply P _)
        exact hproj'.hasDerivWithinAt
      · dsimp only
        rw [undampedBeamComplexOp_apply_im]
        have heq_gen : S.generator ⟨(γ s).ofLp.im, hmem⟩ =
            undampedBeamOp P ⟨(γ s).ofLp.im, (undampedBeamOp_domain P).symm ▸
              ((mem_beamComplexDomain_iff P (γ s)).mp (hγ_dom s)).2⟩ := by
          revert hmem; rw [undampedBeamSemigroup_generator]; intro _; rfl
        exact heq_gen.symm
  apply WithLp.ofLp_injective 2
  apply TauCeti.Complexification.ext
  · have h1 := hre_sol.eq_realOperator t.prop
    change (γ ↑t).ofLp.re =
      (undampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator (t : ℝ) z.ofLp.re at h1
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_coe,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply] at h1
    rw [TauCeti.Semigroups.ContractionSemigroup.complexify_apply_re]
    exact h1.symm
  · have h2 := him_sol.eq_realOperator t.prop
    change (γ ↑t).ofLp.im =
      (undampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator (t : ℝ) z.ofLp.im at h2
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_coe,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply] at h2
    rw [TauCeti.Semigroups.ContractionSemigroup.complexify_apply_im]
    exact h2.symm

end ComplexEigenbasis

end

end Papers.arxiv_2105_08439

end
